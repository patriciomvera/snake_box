import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 118211594469526) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 119859250970779) (lf 876647) (lf 119859250970779) (lf 119859250970779)) (node (lf 1433647) (lf 3187075) (lf 1433647) (lf 1433647)) (node (lf 12953559217) (lf 133052584837166) (lf 12953559217) (lf 12953559217))) (node (node (lf 11745239183) (lf 120960977617050) (lf 11745239183) (lf 11745239183)) (node (lf 10671571094) (lf 134156727894194) (lf 10671571094) (lf 10671571094)) (node (lf 32439284441139) (lf 126453501706256) (lf 32439284441139) (lf 32439284441139)) (node (lf 15638012103) (lf 15369453626) (lf 15638012103) (lf 15638012103))) (node (node (lf 936845489248239752) (lf 1859683) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1417385) (lf 2072701) (lf 1417385) (lf 1417385)) (node (lf 101717107957927) (lf 100066027552796) (lf 101717107957927) (lf 101717107957927)) (node (lf 15906611405) (lf 128656685744206) (lf 15906611405) (lf 15906611405))) (node (node (lf 101715094462613) (lf 130307900137643) (lf 101715094462613) (lf 101715094462613)) (node (lf 15637749927) (lf 3383707) (lf 15637749927) (lf 15637749927)) (node (lf 1414163272302936090) (lf 15369224222) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 133605361361107) (lf 16913309820) (lf 133605361361107) (lf 133605361361107)))) (node (node (node (lf 1368207) (lf 119311441666201) (lf 1368207) (lf 1368207)) (node (lf 103914386186381) (lf 843823) (lf 103914386186381) (lf 103914386186381)) (node (lf 96768768655502) (lf 3539325) (lf 96768768655502) (lf 96768768655502)) (node (lf 1745097) (lf 113261912113206) (lf 1745097) (lf 1745097))) (node (node (lf 113811198713999) (lf 8389369947) (lf 113811198713999) (lf 113811198713999)) (node (lf 253981) (lf 136905641320661) (lf 253981) (lf 253981)) (node (lf 133602945179827) (lf 86871619387416) (lf 133602945179827) (lf 133602945179827)) (node (lf 8560262142083443769480) (lf 14362869824) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 1237015) (lf 133056612303075) (lf 1237015) (lf 1237015)) (node (lf 1876141) (lf 16980549821) (lf 1876141) (lf 1876141)) (node (lf 100617260679318) (lf 15369207836) (lf 100617260679318) (lf 100617260679318)) (node (lf 114363102445710) (lf 15436791910) (lf 114363102445710) (lf 114363102445710))) (node (node (lf 119309428007061) (lf 129758144315562) (lf 119309428007061) (lf 119309428007061)) (node (lf 1400875) (lf 3506491) (lf 1400875) (lf 1400875)) (node (lf 68723570860061) (lf 133051511095326) (lf 68723570860061) (lf 68723570860061)) (node (lf 133055538430163) (lf 133057014022256) (lf 133055538430163) (lf 133055538430163)))) (node (node (node (lf 1630375) (lf 1117012018962530504) (lf 1630375) (lf 1630375)) (node (lf 121508719730829) (lf 7584161873) (lf 121508719730829) (lf 121508719730829)) (node (lf 106114751783081) (lf 86871082516496) (lf 106114751783081) (lf 106114751783081)) (node (lf 125358554317000) (lf 126456051843126) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 113811198828687) (lf 121510733389981) (lf 113811198828687) (lf 113811198828687)) (node (lf 237593) (lf 134706483601589) (lf 237593) (lf 237593)) (node (lf 133053390684339) (lf 105563317338136) (lf 133053390684339) (lf 133053390684339)) (node (lf 129207314800843) (lf 128655746220096) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 14429659287) (lf 2007269) (lf 14429659287) (lf 14429659287)) (node (lf 127005338443943) (lf 2072769) (lf 127005338443943) (lf 127005338443943)) (node (lf 136902151184567) (lf 138548935098396) (lf 136902151184567) (lf 136902151184567)) (node (lf 114912858316945) (lf 15369715802) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 972878684850667668) (lf 132507057873101) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 129205167055019) (lf 3375457) (lf 129205167055019) (lf 129205167055019)) (node (lf 139100906021021) (lf 105564793733166) (lf 139100906021021) (lf 139100906021021)) (lf 14832836821))) (node (node (node (lf 5033287691) (lf 1558296054712582170) (lf 5033287691) (lf 5033287691)) (node (lf 990895282651873420) (lf 1666395641519816754) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106114751766673) (lf 105562780467216) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430101703) (lf 136351656640566) (lf 14430101703) (lf 14430101703))) (node (node (lf 114910844559497) (lf 995415378645057692) (lf 114910844559497) (lf 114910844559497)) (node (lf 532505) (lf 1693419988130267224) (lf 532505) (lf 532505)) (node (lf 12685090997) (lf 131951596797976) (lf 12685090997) (lf 12685090997)) (node (lf 15906480331) (lf 16241279043) (lf 15906480331) (lf 15906480331))) (node (node (lf 118209782210711) (lf 127008761233574) (lf 118209782210711) (lf 118209782210711)) (node (lf 15503581351) (lf 138555110064320) (lf 15503581351) (lf 15503581351)) (node (lf 136902151184537) (lf 105563719991326) (lf 136902151184537) (lf 136902151184537)) (node (lf 132505178546321) (lf 16108003440) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 50031738740763) (lf 925803) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992683) (lf 3359091) (lf 12684992683) (lf 12684992683)) (node (lf 139101174472861) (lf 15369355310) (lf 139101174472861) (lf 139101174472861)) (lf 119311441748167)))) (node (node (node (node (lf 1171593) (lf 1777753) (lf 1171593) (lf 1171593)) (node (lf 86322065875085) (lf 876623) (lf 86322065875085) (lf 86322065875085)) (node (lf 97318524510375) (lf 3375485) (lf 97318524510375) (lf 97318524510375)) (node (lf 12953526449) (lf 136351119769646) (lf 12953526449) (lf 12953526449))) (node (node (lf 13892722831) (lf 120960977551514) (lf 13892722831) (lf 13892722831)) (node (lf 10671571086) (lf 134156727763122) (lf 10671571086) (lf 10671571086)) (node (lf 32439284424723) (lf 131951059927056) (lf 32439284424723) (lf 32439284424723)) (node (lf 14564335817) (lf 131953878499386) (lf 14564335817) (lf 14564335817))) (node (node (lf 99516339658901) (lf 133606435250403) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482921) (lf 1711436585663037532) (lf 1482921) (lf 1482921)) (node (lf 101167352135846) (lf 102265050841116) (lf 101167352135846) (lf 101167352135846)) (node (lf 114912858300615) (lf 131955220676686) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 119309428007063) (lf 129207851638955) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416589993) (lf 3522847) (lf 12416589993) (lf 12416589993)) (node (lf 103366643826858) (lf 126454441230366) (lf 103366643826858) (lf 103366643826858)) (node (lf 133605361377491) (lf 128658296356966) (lf 133605361377491) (lf 133605361377491)))) (node (node (node (lf 1630351) (lf 136903762043033) (lf 1630351) (lf 1630351)) (node (lf 103914386137229) (lf 647215) (lf 103914386137229) (lf 103914386137229)) (node (lf 96218677297294) (lf 3383707) (lf 96218677297294) (lf 96218677297294)) (node (lf 1876169) (lf 14362787894) (lf 1876169) (lf 1876169))) (node (node (lf 11745353871) (lf 68725718605853) (lf 11745353871) (lf 11745353871)) (node (lf 253977) (lf 136905641320629) (lf 253977) (lf 253977)) (node (lf 133603213615283) (lf 95667712540696) (lf 133603213615283) (lf 133603213615283)) (node (lf 120410416455883) (lf 119859653066816) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 10671562903) (lf 1876195) (lf 10671562903) (lf 10671562903)) (node (lf 1876149) (lf 16980484317) (lf 1876149) (lf 1876149)) (node (lf 106115288719541) (lf 126454307012636) (lf 106115288719541) (lf 106115288719541)) (node (lf 113813011087502) (lf 15705227370) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 119309428007049) (lf 129207784521898) (lf 119309428007049) (lf 119309428007049)) (node (lf 102816082665643) (lf 3522875) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115557187765) (lf 136350046027806) (lf 106115557187765) (lf 106115557187765)) (node (lf 14564368595) (lf 138554706460786) (lf 14564368595) (lf 14564368595)))) (node (node (node (lf 10268844169) (lf 1117012018828214424) (lf 10268844169) (lf 10268844169)) (node (lf 846763051944411276) (lf 16175177905) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106114751783057) (lf 95667175669776) (lf 106114751783057) (lf 106114751783057)) (node (lf 13893181639) (lf 128655075131446) (lf 13893181639) (lf 13893181639))) (node (node (lf 97316511015049) (lf 139103053717661) (lf 97316511015049) (lf 97316511015049)) (node (lf 237585) (lf 9150688575524852891828) (lf 237585) (lf 237585)) (node (lf 12416622771) (lf 113259898847256) (lf 12416622771) (lf 12416622771)) (node (lf 119860593524939) (lf 131954281152576) (lf 119860593524939) (lf 119860593524939))) (node (node (lf 118209782161559) (lf 127558852821190) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282306727) (lf 2040049) (lf 12282306727) (lf 12282306727)) (node (lf 101717107875993) (lf 95668115193886) (lf 101717107875993) (lf 101717107875993)) (node (lf 114912858284177) (lf 133055537627226) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 972878684850667656) (lf 132507057873069) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 102266259734699) (lf 3408225) (lf 102266259734699) (lf 102266259734699)) (node (lf 106115557138589) (lf 113261375242286) (lf 106115557138589) (lf 106115557138589)) (lf 16443449557))) (node (node (node (lf 95118293082253) (lf 121510733439131) (lf 95118293082253) (lf 95118293082253)) (node (lf 8117414155484147122316) (lf 134706483716307) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106114751733905) (lf 113259361976336) (lf 106114751733905) (lf 106114751733905)) (node (lf 15503843527) (lf 138550679928886) (lf 15503843527) (lf 15503843527))) (node (node (lf 792713258540826760) (lf 1135028616763703452) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 532497) (lf 16712114393) (lf 532497) (lf 532497)) (node (lf 12416622741) (lf 133051108442136) (lf 12416622741) (lf 12416622741)) (node (lf 14832771277) (lf 14362984526) (lf 14832771277) (lf 14832771277))) (node (node (lf 14429905047) (lf 132506789404873) (lf 14429905047) (lf 14429905047)) (node (lf 15503646887) (lf 3162371) (lf 15503646887) (lf 15503646887)) (node (lf 9150449853405433594024) (lf 113260301500446) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 1080978823225868432) (lf 16241279077) (lf 1080978823225868432) (lf 1080978823225868432))) (node (node (lf 102815008792731) (lf 925799) (lf 102815008792731) (lf 102815008792731)) (node (lf 15906218155) (lf 3408249) (lf 15906218155) (lf 15906218155)) (node (lf 139100905906333) (lf 126455514972206) (lf 139100905906333) (lf 139100905906333)) (lf 118761685926086)))) (node (node (node (node (lf 1237129) (lf 8120901657) (lf 1237129) (lf 1237129)) (node (lf 103914386186389) (lf 876591) (lf 103914386186389) (lf 103914386186389)) (node (lf 96768768688294) (lf 3391869) (lf 96768768688294) (lf 96768768688294)) (node (lf 106115490054320) (lf 138550143057966) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 96217938927759) (lf 120410617757850) (lf 96217938927759) (lf 96217938927759)) (node (lf 10671538318) (lf 133605831098546) (lf 10671538318) (lf 10671538318)) (node (lf 63225878470707) (lf 133050571571216) (lf 63225878470707) (lf 63225878470707)) (node (lf 15638077641) (lf 133053390143546) (lf 15638077641) (lf 15638077641))) (node (node (lf 117108525703317) (lf 128658297356515) (lf 117108525703317) (lf 117108525703317)) (node (lf 1876137) (lf 1711436585662906428) (lf 1876137) (lf 1876137)) (node (lf 101167352135830) (lf 105563585773596) (lf 101167352135830) (lf 101167352135830)) (node (lf 114363102478534) (lf 133054732320846) (lf 114363102478534) (lf 114363102478534))) (node (node (lf 101715094446217) (lf 129758144512202) (lf 101715094446217) (lf 101715094446217)) (node (lf 15637815465) (lf 3178789) (lf 15637815465) (lf 15637815465)) (node (lf 1548349) (lf 128653464518686) (lf 1548349) (lf 1548349)) (node (lf 119861130461395) (lf 131956831289446) (lf 119861130461395) (lf 119861130461395)))) (node (node (node (lf 1368215) (lf 136903762026649) (lf 1368215) (lf 1368215)) (node (lf 121506572181645) (lf 7584194665) (lf 121506572181645) (lf 121506572181645)) (node (lf 106114751783085) (lf 83572547584016) (lf 106114751783085) (lf 106114751783085)) (node (lf 1745101) (lf 119858981978166) (lf 1745101) (lf 1745101))) (node (node (lf 13892837519) (lf 8389369885) (lf 13892837519) (lf 13892837519)) (node (lf 253969) (lf 139104664576213) (lf 253969) (lf 253969)) (node (lf 133603213631667) (lf 100065759117336) (lf 133603213631667) (lf 133603213631667)) (node (lf 129206509478091) (lf 15369502784) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 118208171548823) (lf 1908965) (lf 118208171548823) (lf 118208171548823)) (node (lf 125356406571176) (lf 1139544861982818492) (lf 125356406571176) (lf 125356406571176)) (node (lf 106115288719529) (lf 131951865233436) (lf 106115288719529) (lf 106115288719529)) (node (lf 1712209) (lf 16107880560) (lf 1712209) (lf 1712209))) (node (node (lf 828746454143238280) (lf 1941613) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 129204361732267) (lf 3359067) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115557187757) (lf 138549069316126) (lf 106115557187757) (lf 106115557187757)) (lf 14832804051))) (node (node (node (lf 92919001391241) (lf 1794139) (lf 92919001391241) (lf 92919001391241)) (node (lf 990878240020267148) (lf 16175145169) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 132504104607919) (lf 100065222246416) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430052551) (lf 131953610063926) (lf 14430052551) (lf 14430052551))) (node (node (lf 97316510998665) (lf 139103053652125) (lf 97316510998665) (lf 97316510998665)) (node (lf 532509) (lf 9298276040562678857908) (lf 532509) (lf 532509)) (node (lf 12685058227) (lf 14362542104) (lf 12685058227) (lf 12685058227)) (node (lf 14027432139) (lf 133053792796736) (lf 14027432139) (lf 14027432139))) (node (node (lf 12282224791) (lf 127558852821158) (lf 12282224791) (lf 12282224791)) (node (lf 12282355879) (lf 2040001) (lf 12282355879) (lf 12282355879)) (node (lf 106115288703129) (lf 100066161770526) (lf 106115288703129) (lf 106115288703129)) (node (lf 132505178595473) (lf 15436914790) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 972878684850651272) (lf 130307900154029) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 7315234859) (lf 3440993) (lf 7315234859) (lf 7315234859)) (node (lf 106115557073053) (lf 14362722350) (lf 106115557073053) (lf 106115557073053)) (lf 16443482325))) (node (node (node (lf 112710479126669) (lf 120410684874907) (lf 112710479126669) (lf 112710479126669)) (node (lf 990895282651824268) (lf 133605898215603) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 132504104607889) (lf 14362476560) (lf 132504104607889) (lf 132504104607889)) (node (lf 15503909063) (lf 105565599039546) (lf 15503909063) (lf 15503909063))) (node (node (lf 936828446616682632) (lf 1135028616763637916) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 417827) (lf 136905641238745) (lf 417827) (lf 417827)) (node (lf 16443187381) (lf 86871887822876) (lf 16443187381) (lf 16443187381)) (node (lf 15906513101) (lf 15369617486) (lf 15906513101) (lf 15906513101))) (node (node (lf 1253401) (lf 136904835915977) (lf 1253401) (lf 1253401)) (node (lf 1384489) (lf 3514795) (lf 1384489) (lf 1384489)) (node (lf 1531963) (lf 14362591262) (lf 1531963) (lf 1531963)) (node (lf 1728595) (lf 16242221170) (lf 1728595) (lf 1728595))) (node (node (lf 120407194837147) (lf 925775) (lf 120407194837147) (lf 120407194837147)) (node (lf 15906250925) (lf 3424633) (lf 15906250925) (lf 15906250925)) (node (lf 9298010295745849426076) (lf 128654538260526) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 118761685926038)))) (node (node (node (node (lf 1237135) (lf 119311441764505) (lf 1237135) (lf 1237135)) (node (lf 121506572230805) (lf 843855) (lf 121506572230805) (lf 121506572230805)) (node (lf 96768768688270) (lf 3416479) (lf 96768768688270) (lf 96768768688270)) (node (lf 1679561) (lf 105565330604086) (lf 1679561) (lf 1679561))) (node (node (lf 113810124972175) (lf 1810525) (lf 113810124972175) (lf 113810124972175)) (node (lf 87421510402190) (lf 68727597867123) (lf 87421510402190) (lf 87421510402190)) (node (lf 102816619602099) (lf 85772107743256) (lf 102816619602099) (lf 102816619602099)) (node (lf 15638143177) (lf 113262583201856) (lf 15638143177) (lf 15638143177))) (node (node (lf 116560313417877) (lf 133056343867619) (lf 116560313417877) (lf 116560313417877)) (node (lf 1482925) (lf 1711436585126035516) (lf 1482925) (lf 1482925)) (node (lf 101167352037526) (lf 113260167282716) (lf 101167352037526) (lf 101167352037526)) (node (lf 114363102478478) (lf 1876182) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 119307280490633) (lf 129758144512170) (lf 119307280490633) (lf 119307280490633)) (node (lf 15637881001) (lf 3359035) (lf 15637881001) (lf 15637881001)) (node (lf 68723839311931) (lf 131951999451166) (lf 68723839311931) (lf 68723839311931)) (node (lf 133055269994707) (lf 131957099724906) (lf 133055269994707) (lf 133055269994707)))) (node (node (node (lf 1630359) (lf 136903761928345) (lf 1630359) (lf 1630359)) (node (lf 121508719730837) (lf 7584194641) (lf 121508719730837) (lf 121508719730837)) (node (lf 97318524526737) (lf 85771570872336) (lf 97318524526737) (lf 97318524526737)) (node (lf 1876181) (lf 15369420854) (lf 1876181) (lf 1876181))) (node (node (lf 13892968591) (lf 121510733455517) (lf 13892968591) (lf 13892968591)) (node (lf 532511) (lf 139104664576181) (lf 532511) (lf 532511)) (node (lf 102266796671155) (lf 102264782405656) (lf 102266796671155) (lf 102266796671155)) (node (lf 129207314784459) (lf 126456722931776) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 12282175639) (lf 1941733) (lf 12282175639) (lf 12282175639)) (node (lf 11745435815) (lf 2072817) (lf 11745435815) (lf 11745435815)) (node (lf 106115288719513) (lf 133051376877596) (lf 106115288719513) (lf 106115288719513)) (node (lf 132505178595533) (lf 16242098290) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 972861642219094152) (lf 139104396091627) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 129205167038635) (lf 3490139) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115557187741) (lf 100067235512366) (lf 106115557187741) (lf 106115557187741)) (lf 16443416787))) (node (node (node (lf 110511187435657) (lf 1558296054712647706) (lf 110511187435657) (lf 110511187435657)) (node (lf 990895282651873428) (lf 1990771) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 132503030849681) (lf 102264245534736) (lf 132503030849681) (lf 132503030849681)) (node (lf 127008023109831) (lf 133053121708086) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 114910844559501) (lf 1135028616763703500) (lf 114910844559501) (lf 114910844559501)) (node (lf 204817) (lf 2039929) (lf 204817) (lf 204817)) (node (lf 12148170901) (lf 126454038577176) (lf 12148170901) (lf 12148170901)) (node (lf 14832738507) (lf 138551351017536) (lf 14832738507) (lf 14832738507))) (node (node (lf 14429708439) (lf 127558852591782) (lf 14429708439) (lf 14429708439)) (node (lf 127005875364007) (lf 1974465) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115288604825) (lf 102265185058846) (lf 106115288604825) (lf 106115288604825)) (node (lf 132505178579089) (lf 15705350250) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 50031738724379) (lf 9298240007367613317292) (lf 50031738724379) (lf 50031738724379)) (node (lf 11879686315) (lf 3539297) (lf 11879686315) (lf 11879686315)) (node (lf 139101174472877) (lf 119858445107246) (lf 139101174472877) (lf 139101174472877)) (lf 14832803989))) (node (node (node (lf 10671497359) (lf 120960977617098) (lf 10671497359) (lf 10671497359)) (node (lf 1288046537603203086) (lf 134156727894226) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1466419) (lf 15369109520) (lf 1466419) (lf 1466419)) (node (lf 14027399367) (lf 113262180548666) (lf 14027399367) (lf 14027399367))) (node (node (lf 936845489248256136) (lf 193520221225040) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 10773348927599370633250) (lf 136904835801273) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 12685058197) (lf 95667980976156) (lf 12685058197) (lf 12685058197)) (node (lf 14027432077) (lf 126457662455886) (lf 14027432077) (lf 14027432077))) (node (node (lf 84122774184073) (lf 9150666052578913616040) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416524455) (lf 3547567) (lf 12416524455) (lf 12416524455)) (node (lf 1414163272303001626) (lf 119857371365406) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 133605092925651) (lf 16644874360) (lf 133605092925651) (lf 133605092925651))) (node (node (lf 120409073885339) (lf 925743) (lf 120409073885339) (lf 120409073885339)) (node (lf 15906349229) (lf 3449251) (lf 15906349229) (lf 15906349229)) (node (lf 12953559225) (lf 131953073193006) (lf 12953559225) (lf 12953559225)) (lf 118761685827734)))))
set_option maxRecDepth 65536 in
private def p2242575 : Prog := (q (q (q (q (q (q (q (q (w 0xfb613d827d077d 0x7fa1f7c1a30321 0x9fc1bd43f180a2 0xa241bf43f387ca) (w 0xd8a1f9c3f304f6 0x7440e343f5815e 0xbf21fcc02907ef 0x90c12942fd85fe)) (q (w 0xfee00381fe85ff 0x8240c843fd8392 0xb9e18582e687ff 0x722200c04d0149) (w 0x2bc1ae44038012 0x101e0d8821e880b 0xfba204c0e104bd 0x10360e4840b836a))) (q (q (w 0x103e0e881d30321 0xd5a171c2df05c5 0xf92208c35301e2 0x72a209c2790502) (w 0x36412b440d881a 0x4f609e82b4882b 0x67e0cf81a303fd 0x95220bc133025d)) (q (w 0x554066441981ae 0x107602680a08837 0xbb2170c2e10605 0xb7417442ed8616) (w 0x65c0e242dd85de 0xbbe0ab841a85d3 0x57a185c20707fd 0xc1c182411f823e)))) (q (q (q (w 0xc1e08680cc860b 0x3321e3c3c70199 0x9f41ad43e187c2 0x3c413443ff86ce) (w 0x7dc04780468837 0x9e41b24047827e 0xa1c1ad408f86ce 0xa0c1b2413f86c6)) (q (w 0xa2c1d3441f86b6 0x9ec1f3442186e2 0xa141bf44238502 0x9e41be428587ce) (w 0x76a142c28504fe 0x7220edc189031a 0x31c0ad44258336 0xb8417c415b8182))) (q (q (w 0x6a607381a885c3 0xb6a17cc30505f5 0x2fc00082e50602 0xdb4153836a8003) (w 0xb6e03e80a2817f 0x29216fc2df05d5 0x92c12342e580ae 0xb9e1738302848f)) (q (w 0xea175c02d0149 0x7c40c842fb8236 0xc0e0cc82008603 0x2213c00b0149) (w 0x912000c1210246 0x63411e41218496 0x2ec18941238476 0x8f618583f08477))))) (q (q (q (q (w 0x292122c1f5053d 0x2bc1b843f1804e 0x10ae05683128853 0x34e0698153028d) (w 0xd4a0a9c01300d9 0x7f2216c32b0156 0x7120fdc1fb001e 0x57a217c1c70016)) (q (w 0x10ac1a9443182d2 0x50c00681448857 0x10a621483528867 0x13421ac01f0149) (w 0x2ec1a9832b0626 0xdc421bc0af0172 0x10ee1ba82d50873 0x1026129840904b1))) (q (q (w 0x10d211dc23b06e1 0xb5c21c443d80ae 0x6ce0d98264887f 0xaca220c1f103f5) (w 0x94409e42b384a2 0x94612882b4827b 0x9da12fc24d04bd 0x13c0694277849e)) (q (w 0x926125824881a7 0x10c215ac0db025d 0x7b4122407780ee 0xa840f782a4848b) (w 0x110e07d82768863 0x111e132844584d6 0x111a10ec21d085d 0x2c100442f8362)))) (q (q (q (w 0x8cc11a8190888f 0x109e21381fe8467 0xb441b8843706e9 0x10de21f837486e3) (w 0x992224c27d06fe 0xb4421c444b8486 0x77c14f4439870a 0x14421642ad855a)) (q (w 0x68412a442d80ae 0x6dc0d941a184b2 0x7fa226c2430896 0x8bc0c8444f833a) (w 0x704221422f8462 0x282118c26504d6 0x1f41ba8353085a 0x4cc0984443867e))) (q (q (w 0x15406d8149028e 0x4ce21681fe8263 0x994135827501e5 0x83c106819084eb) (w 0x7c40dd83ee841f 0x79e0f3821e87df 0xea228c1bb0321 0x79414f44538036)) (q (w 0x10ce096843288ab 0x79a22bc0270145 0x6362178231031a 0x2ac058844306a5) (w 0x110e0cb82528463 0xc4c013842d0149 0xcac05580b706a6 0xc4c03e8456804f)))))) (q (q (q (q (q (w 0x2c405b8353067e 0x7ac20340b18156 0xff60cc83fc885b 0x9a0c6c1b10319) (w 0xde417481ad0616 0xb0a013c44906e6 0xa3615382b9051a 0xa32174c1f10859)) (q (w 0xbcc17a830505fa 0x9c1fe428d847e 0x10e2013c44906e6 0x14419542f5851a) (w 0xbd4101820503fe 0xdcc0cb8027039a 0xe0421d83830892 0x81621f83f306fe))) (q (q (w 0x6c4203821d0445 0x8161028374843b 0x962162c2a70589 0x102217ac1970806) (w 0xbd414a82fd834a 0xdd41bc81970886 0x92421d844906e6 0xc2c0994249840a)) (q (w 0xcac1bc81c50356 0xa041bd41338462 0x6ae102837d0492 0xa4416182f90571) (w 0x816153828d051e 0xc02118c43b0705 0xbf40134249836e 0x65c1bc824305fe)))) (q (q (q (w 0xadc142844906e6 0xfcc1ba81ab0462 0x77c154829e804f 0x74c0c981c88357) (w 0x6b41fb41938046 0xde40c980230322 0x7160d681c48327 0x8c601680230855)) (q (w 0x9a09ac135025d 0x9d42174027886e 0x72c003844f048e 0x6c4111807f0332) (w 0x8c0cd81ca80ff 0x6340f3824703b6 0xdf20c6c21d0362 0x1f411181b10502))) (q (q (w 0xddc113822d067e 0x11241b980270452 0x79e0f581e883b7 0x9d612981a70811) (w 0x4ce1ba81970265 0xa3605682db06a5 0x1fe0c682e900fd 0x9c114813306ed)) (q (w 0x10a2099c44906e6 0xdec14281db05ae 0xddc113821d0266 0x11241b980270452) (w 0x1f40c9842a8267 0xa140d8807f0446 0x75416b823a80fb 0x11241b9813300fa))))) (q (q (q (q (w 0xcfc1148377044e 0x1f60138385045a 0xdd203fc23d06e9 0xdcc11881c90332) (w 0xde403f41338892 0x6440f0821f0386 0xde418981d103a6 0xdcc03e80b10656)) (q (w 0xe1411483770892 0xa340998027044e 0xddc116833f0462 0xdcc01383850452) (w 0x292013c3710892 0x1fe00f807d8096 0x2e418a8355065a 0xe1c058c0bb015e))) (q (q (w 0xe540c6c2d70267 0xe6c16881328327 0x6c600380a08267 0xe1c16b827d0729) (w 0x74e1c481c38162 0x15c1c541db805a 0x7fc0f5840c83c3 0x29210ec3030332)) (q (w 0x42a0edc1db03c2 0x78606c825904c6 0xd5210fc1ad07f1 0x8c619681db0156) (w 0xe2c0c3838f0616 0xd5405783868477 0xa16056831484c7 0xa360f981eb053d)))) (q (q (q (w 0xa3e0ed80ad06a9 0xa41b7827f0325 0x74c0e4828f062a 0xa4601081088327) (w 0xa1214ac0af06a9 0x90c14642a783aa 0x6440e88284851b 0xe240c9823b071e)) (q (w 0xa160ed83550386 0xe64055820d0659 0xe5c1018229040a 0x4cc13d8391051a) (w 0x64c14282a7072a 0x76c1aa81c30712 0xbc13f836e8267 0x10340c881cf072a))) (q (q (w 0xe3c0c9823b05d2 0xe320e1c1c30712 0xc52099c1c30266 0xe240ea81c3851e) (w 0xe4c13c83950506 0xe2a099c1930266 0xa040c9c391032e 0xaec22a41db8726)) (q (w 0x83614682430422 0xe641cd82290409 0x2c41c382d505a2 0xe440cb820d072e) (w 0x8540c6839504f6 0x2c6099823b0406 0xb4c1ca827b0325 0xe3417481990422))))))) (q (q (q (q (q (q (w 0x76c099823b0162 0x332058c1d30266 0x5d40b98133871e 0x112c1218444831b) (w 0x4ac15582a08327 0x3460688104832f 0x66608380090209 0x74e0aa81570265)) (q (w 0x7fa0edc00d03fd 0x7b422841e783ce 0x51a102c2250446 0x2e4199420d81ae) (w 0x88e0168424842b 0x6e613381b904d5 0x8961ad80af074d 0xc6211dc01d0081))) (q (q (w 0x99a142c359015a 0xf74066427384e6 0xa3e0888306851b 0x292153c3a10199) (w 0x662154c04b0056 0xaae1b080cd01d6 0x86e10d81ed03d1 0x33215bc3610199)) (q (w 0x10c409e42b9875a 0xb84162413d8542 0x7b40f242998532 0xb0e00680a48577) (w 0x79e00581e7088d 0x42216dc16f0309 0x33c14842e181b2 0x1c0068108819f)))) (q (q (q (w 0x30406382aa801b 0x5c03740c181fa 0xca405c83588523 0xba605c83288557) (w 0x64217ac0b70651 0x69c12f41d983b2 0x7120d3c2bf01ce 0x9fc1ad8367039e)) (q (w 0x6741ae41c58516 0x9c412d8190839f 0x97c0c3819284e3 0x3ca0c9c2af04e2) (w 0x65e0cb82af81b2 0x4ae150812b055d 0x65c09582b10325 0xd8407d8261056e))) (q (q (w 0xbfc121825901c2 0x9fc1a94193839e 0x642130c0d9032f 0x7161b0825b038a) (w 0x71412dc26106cd 0x4ac15882ff06a6 0x90c0e78259018e 0x73c121825901b2)) (q (w 0x76c0f781e48257 0x97415e8191035e 0xad4150843104a2 0x3bc0c9844b06c2) (w 0x38409582b70582 0x73c17f824304b2 0x6be15a82588327 0xb3c0e2c27f06cd))))) (q (q (q (q (w 0x6bc152819306da 0xadc07680ef06a6 0x90c12c80e10256 0x96a095c1cf05fe) (w 0x99c0e7825904de 0x4ba0c9c2430256 0x65c06380d70182 0x97c0c482510542)) (q (w 0x73c17f825901c2 0x6e413b80c706ce 0x90c09582670326 0x6440d5835c8183) (w 0xbfc1b080c104ba 0x90c09581b9039e 0xa7c0ef835c8183 0x9cc13882b70562))) (q (q (w 0x96407083610182 0x4ac13381cf05fe 0x69412f40c18486 0x2940048146818f) (w 0x4640ba818481c3 0x5d40b982b68257 0x28e0d880a28327 0x65e05780bb0621)) (q (w 0x4ce08c811b0265 0x74a0d2c04300e9 0x65c14241ab829e 0x6be0548350832f) (w 0x6c621882510541 0x73e0a6814b0199 0x6ca0e9c0d50211 0x68412f41b3849e)))) (q (q (q (w 0x1c0a341a184aa 0x77e0b482c483b7 0x6e613381b904ed 0x5120f2c3df0199) (w 0x4b409e405380a6 0x51612581ce827b 0x3320e7c24b0199 0x3c40cc41ef824e)) (q (w 0x95609681628333 0x99a0edc00903b5 0x61407ec1b901fa 0xd8c068835284b3) (w 0x23c13d827f0822 0x3460c082d706ce 0x34212dc27b06c5 0x5b40b582b702ba))) (q (q (w 0x5340e781b081a3 0x3bc12a414d82a2 0x99c14980fc81df 0x24c00e823681fb) (w 0x5040824151812e 0x1fc202410582c6 0xcd418e82d70752 0xb5c1d480b90176)) (q (w 0x1ec0514141879a 0x36c02781468147 0x836006820c81b7 0x35c0d080e501ce) (w 0x9fc1ba40e78832 0x87e10f842e8343 0x72a12ac2790795 0xeec017819b03c2)))))) (q (q (q (q (q (w 0xf220e5c25504fa 0x5040d081cb04f6 0x6860ed81d28283 0xf8a0e5c1d703b1) (w 0xb820e9c4130846 0x30412d41d7805e 0x4fa0ecc08f06ce 0xf0a060c41f0182)) (q (w 0xefa09fc28304f2 0x41a0edc28b0512 0x9fc1e14107821e 0x6c04c410f8516) (w 0x95600a803a83c3 0x96e05a80bb061d 0x33212ec0a90689 0x2a41ab40f781ee))) (q (q (w 0x6bc1b6425f8686 0xce405c83b2835f 0x2bc055833084c3 0x9c605782e884df) (w 0x332139c3d90199 0x2b417a427787a2 0xc44055830c850b 0xb540f24285850a)) (q (w 0xa4e0b9828c83cb 0x9de0ba817304ed 0x53210ec0230439 0x31c0e4414b8296) (w 0x5361268252818f 0x71605582d70389 0x94e16b827b06cd 0x3be07781210279)))) (q (q (q (w 0x48616b827f0671 0xfca09ec0db038a 0x40609e810105ae 0xd9a09ec2d70671) (w 0x53c090429f85ae 0x332080c1c50202 0x16407041218692 0x38616b810e80b3)) (q (w 0x156080805505d6 0x2080c3d5051d 0x3ec0664001817a 0x3ee0b98184817b) (w 0xfb41f282870785 0x5b407881b8838b 0x77e11581de8373 0x9a115c283077d))) (q (q (w 0x46c0c2405580aa 0x6e40788258854b 0x50c081816281e3 0x60c0cc81d282c7) (w 0x5fc077814a8333 0x3be168812d0866 0x7bc1ec827907ad 0x434088816301e2)) (q (w 0x3bc12382d705a2 0x6040d040ef830a 0x3be02a80ef01e3 0x15407782d70331) (w 0x834093828e81df 0x412093c0d70286 0x60c0bf814501d6 0x3bc073824b024e))))) (q (q (q (q (w 0x51a075c05505ae 0x74c07e810300b6 0xb5c1688141048e 0x2dc19b405b80aa) (w 0x9ec13940ef8642 0x44408681290202 0x3f4029828481fb 0x44c02d814100b2)) (q (w 0x3c40c2805505ae 0x36c142405380aa 0x4a408980eb0262 0x50c106824b051e) (w 0xb5c02a80d701ce 0xac142405380a6 0x35408480598042 0x14c0a780550306))) (q (q (w 0x15613782aa80a7 0xcba02dc0b70631 0xcc206ac39d0172 0x9741ac405b80b6) (w 0x2d4057833c81af 0xfd41d740d781ae 0x26e09b809a81b7 0xf02073c22b07c5)) (q (w 0x39e0738281050e 0x3ae05d80b90619 0xeb2078c245046d 0x9d207ec361015e) (w 0x15c2134101829a 0x4161ec81908207 0x43609f827d07cd 0x85a005c00b07f5)))) (q (q (q (w 0x2ec1d3411180f2 0x2bc1d841278636 0x4b605783aa8253 0xd7a098c0af076d) (w 0x2bc1ab412d825a 0x2ec03f8316826f 0x6ca06ac39d01aa 0x62411b41438496)) (q (w 0xaa40134145830e 0x90c0e080f0828f 0x47c15140f1889a 0xc240f681f505be) (w 0x9b40e082c7046e 0xa1c1d7411f844e 0xb740b0414b874e 0x4a2088c0790222))) (q (q (w 0x30411281298506 0x3a40db8268829b 0x59c0888237023e 0x7ec0a581dd03da) (w 0x30403c814d01e2 0x40c0968103044e 0x4c41b640c185ae 0x30616b80c10206)) (q (w 0x3a609f810d0781 0x3c40e241038182 0x49a060c1030182 0x89402680a5003e) (w 0xa2c0a3814c8207 0x7c410980f10206 0xe9a081c0c1028a 0xb4c074410d842a)))))))) (q (q (q (q (q (q (q (w 0x51a081c0f10206 0x56a088c22503b6 0x24079806d0292 0x111c14e802b0006) (w 0x9a405080a5010e 0x84c0ae804d04ca 0xa1c06d400383e2 0x6dc0e081110006)) (q (w 0x48c07381f10426 0x3040f88237028a 0x9f413040038206 0xc105810d05a6) (w 0xb5c07440038182 0xb5c0e240098006 0xe001800901e2 0xa004c1950479))) (q (q (w 0x1132043c0e9059e 0xab411c40c18596 0x39e22682430382 0x304079c2cf0389) (w 0x16a001c003010e 0x2d41a6405b81d6 0x2bc06a8356810f 0x4a420f40c1873a)) (q (w 0xc06080a3044a 0x1ec20e40c18246 0x30616b80c080f7 0x3a2081c15705b5) (w 0xc06a40c18182 0xb5c001839d026e 0x35413e83a281ab 0x1102001c003073e)))) (q (q (q (w 0xa2c01340d583da 0x7040db841a821b 0x44406a82368223 0x9a06ac0030182) (w 0x30407880d503b6 0x35607482cf0183 0xc9a073c0e70181 0x2e405a825b00fe)) (q (w 0x3cc06040b581ae 0x107a06ac0d501ce 0x2402a40e7815e 0x39c0a1823301e3) (w 0x35400182350146 0x28c07840e78182 0x8d407383ad0466 0xb4406080d50006))) (q (q (w 0xb9c03b40038182 0xb9c162407783be 0x1c0f340a382be 0xcec03f83248183) (w 0x2bc05c80bb06d2 0x22417d828c81ab 0xf3a073c17502e6 0x2dc192801f05ca)) (q (w 0xa32078c04b0676 0x10c01d812b0236 0xa3202fc05f00c2 0x46c03a806182aa) (w 0xec04e83ef0232 0x3ce1ee805f007a 0x724088c27d0789 0x47608e803707d2))))) (q (q (q (q (w 0x614030c15700c1 0x39c079801b023a 0xed40038005001e 0x3e1a783250676) (w 0xb1c00c80f50001 0x27c0af81610432 0xb8c16f82ed060a 0x8fc17b82f105e6)) (q (w 0x8841e980790452 0x83c0d1821103d6 0xfc0e680750406 0x13c0028051072e) (w 0x1241dc83db07ba 0x24414683eb01ba 0x5940b9808b02f2 0x7416d8185074a))) (q (q (w 0xf3a000c01b00c2 0xd414681a50616 0x7403080010236 0xd3c1b483dd0036) (w 0xa3408d82548003 0x17c049817502e6 0x3c003834f0002 0x2b4054833b064a)) (q (w 0xed407883690156 0x67c1e7400181aa 0x19402081bb0322 0x4ac04c809303ee) (w 0xf7408c801b02ea 0xfa40e88110800b 0x1040d181cb0322 0xa3408d801500e6)))) (q (q (q (w 0x1841ee80450086 0x54149400f800a 0x184007806d0126 0xa94146400f800a) (w 0x184021808b0033 0xd407d828c8093 0x3c024806d002a 0xc941a7800500c2)) (q (w 0x2841b480ad0152 0x1600080d5076a 0x20c0c2803500d9 0x71c088400f8112) (w 0x27401980390492 0x5c1468173030a 0xf740368071002a 0x5e03082d707d2))) (q (q (w 0x5c04280430031 0xf3a007c061001e 0x194034803b0016 0x1bc1f78040802f) (w 0x1ac0fe83ce8033 0x5c04e821b0032 0x46400d81750256 0xc941a783dd001e)) (q (w 0x3541da80ad0152 0xf12002c0050002 0xac01683810516 0x40028369014a) (w 0xda421a8324800b 0x1419d80ab016e 0xdc04e40018002 0x2540338040800b)))))) (q (q (q (q (q (w 0xeb405d831e801f 0x3a412181c4802f 0xd607681068067 0x14a01cc0570281) (w 0x12c053404985aa 0xd8c0558336809f 0x17e12780bc80a7 0x18608d81570309)) (q (w 0x260c581870011 0x75c072802f018d 0x942017c19b082a 0x20404b406783e6) (w 0x99402f826a80e3 0x29402b83a880bf 0x4c22940898062 0x1de09280768123))) (q (q (w 0x1ba049c27b07a9 0xd2a04ac0730276 0x13a04bc34d04f6 0x2d41a2409f803e) (w 0xd1a053c2d50143 0x9fc13e833f005e 0xb5c0538097069a 0xb940a040978142)) (q (w 0x4bc09a809a8143 0x9c421e83348137 0x2d619880a781d6 0x205dc1e30001) (w 0xa5c15940bd8542 0x35614d8000818f 0x206ec29703d1 0x76400040e58362)))) (q (q (q (w 0x30614b80c081cf 0x2001c0030001 0x24c0c840018066 0x71402f81ad020a) (w 0x20404c403383a6 0xae405c80a680bf 0xd5421e83148127 0x5041a080a90166)) (q (w 0x1d418581408133 0x98a059c38f014f 0x10c0418133009e 0xf401f801d0166) (w 0x27c14a403f8132 0x22c0418185070e 0x6fc1c780a70132 0x5cc0994037806e))) (q (q (w 0xe1c0258294809f 0xfbc002804f014f 0x2641c7807500da 0xe1c03f8294800b) (w 0xec00280430266 0x1604c803f006e 0x1400380b100e5 0x63400c809c800b)) (q (w 0xe3c0aa81570266 0x6603480630132 0x1403184350529 0x6c00c4037870e) (w 0x1404c80370356 0x1bc041809e8033 0xa5404c80190096 0x26400d81ab070e))))) (q (q (q (q (w 0x1c01d4037800a 0x1405381550266 0x29414a4005806e 0x7c14a4007800a) (w 0x2c0a04007800e 0x1c1c381330076 0x640028037012a 0x1611881c30026)) (q (w 0x5c049807f01f9 0x1e06580c9018a 0x63c0c584430065 0x32c062824b049a) (w 0x31406580c9078e 0x5c13e83bc802f 0x1e00382d707b2 0xa00bc0ad0645))) (q (q (w 0x1c0c8401981ba 0xde003840a8067 0x33201fc0070615 0x1c1f7404b800e) (w 0x18e003822e809f 0x81203ac0070465 0x1c0e5407f800e 0x24e00380f68107)) (q (w 0x87204cc007081d 0x1c177409f800e 0x5e00b8366800f 0xd9a053c1130765) (w 0xd9a058c34d0152 0x21c13080af00f6 0x6415d407b8766 0x21e13e813c8033)))) (q (q (q (w 0x9ec02940af816a 0x42400680d9014a 0x2d416b833900b2 0x94018831a801b) (w 0xc8a02cc2c30063 0x164059c27d05ae 0x16605b805d00b6 0x16602c80250585)) (q (w 0xe9a053c117014d 0x44c053827d0112 0x3ba012c0250212 0xc8c16a827b005e) (w 0xc418d8109022a 0x164012805b016e 0x16c059805d0172 0x2dc02e8059004a))) (q (q (w 0xb5c1ff40258172 0xc608981090052 0xc406c825300a5 0x1740128055050a) (w 0xa7c02a40258156 0xc6013827f00ba 0xb5c1e1803907e1 0xc4013827f0516)) (q (w 0x88a01cc0ab004a 0x10841d983af03aa 0xa2413f80b90072 0x2ac0128031004e) (w 0x14e01680a08073 0xa2c01880390636 0x2dc0558025004e 0x1f40438332804b))))))) (q (q (q (q (q (q (w 0xac07080268063 0xc601280530062 0x2b4191827d0635 0xe601882d707fe) (w 0xc84017c2d5005d 0x9c13d8039015a 0xc416b801704fe 0x14c017836280a7)) (q (w 0x5c13f827b004e 0x5e018803905ae 0xbe00d817b0139 0xc602880130129) (w 0x614089827f004d 0x9c089800c8073 0x4f4012828504fe 0x2bc199400d804a))) (q (q (w 0x9400682e5005a 0x96168817c801b 0x542029c077012d 0x1fc06040598102) (w 0x7401d8041036a 0xee00a8209007e 0x19c000c0010179 0xfc0e880830076)) (q (w 0x11c045800f0416 0x1b40428073008a 0x40c0bc812f00a2 0x46c030801502ae) (w 0x3e024800d0186 0x560b9817507c1 0x6c04e80690015 0x11e0c280070077)))) (q (q (q (w 0x11c04880070019 0x1e0068185044e 0x11e0b981750095 0x11a003c00f000e) (w 0x3c0254047801e 0x34023818502aa 0x114c031803a80bb 0x174004c0130012)) (q (w 0x11e0238185001a 0xa440f6807500b1 0x8ea02cc07103fa 0x16401f806b009e) (w 0x264020405980e2 0x73a00cc08d0032 0xb44072808103c2 0x1940fe80dd0032))) (q (q (w 0x56402c804500d2 0x1240c28155082e 0x11c007800d00a2 0x49405181e48033) (w 0xb54072404180f2 0x5415381cf0082 0x5d40c98277026a 0x640b2817902e6)) (q (w 0x1240028007008e 0x3042294007801e 0xc01d40158026 0x144009809f08a6) (w 0x240b782db002a 0xb6c0b781550096 0xe007800d000e 0x54a003c1190095))))) (q (q (q (q (w 0x1c0aa804300a2 0xe0068003001e 0x1e09080a9056d 0x25a004c0290069) (w 0x9a007c0a90006 0xffc047827f0012 0x1c00782d706ce 0x1e001800d00c2)) (q (w 0x261b580bf0531 0x9e4120826706c9 0xb5c16a83670012 0xb5c0734015824a) (w 0x6bc12f822d002a 0x5dc0b680f901fe 0x1c0b28049000a 0x9200ac003067a))) (q (q (w 0x54003800301a2 0x87c0134007801e 0x9fc1ff835f0482 0xdac09280530012) (w 0x5a4116827906ca 0x124002835701ce 0xb5404b82d70162 0x2a400182d1035e)) (q (w 0xe2002c003012e 0x1416b80b102d6 0xc006800702aa 0x43c0134003802e) (w 0x100416b802b05d6 0xe0068003009a 0x9c001828b024d 0x294016801f0552)))) (q (q (q (w 0x7c02d400580ae 0x15c0028003014a 0x9c1458224800b 0x7401e80210046) (w 0x65c00980d7007e 0x1e001800500aa 0xcc02581950351 0xf2004c01d0036)) (q (w 0x1cc02280090016 0x4c003803100de 0x15406b819700a2 0x65a003c0050006) (w 0x152004c0050006 0x1400180090026 0x42c07180928013 0x7fc008810d0212))) (q (q (w 0x11404c82250016 0x1c018807300de 0x1440cb80d70012 0x2e001800500aa) (w 0x37c067825707e5 0x27409c804b01c6 0x35c03481a7005e 0xb6401f81bf009e)) (q (w 0x1c0cb82070106 0x1402a800b0416 0x26c000400d8006 0x1fc02580dd01a6) (w 0x214164817102f6 0x20c16c81bf0132 0x35c0368043032e 0x9ec03d400180aa)))))) (q (q (w 0x2ec080805f01b6 0x416680c701aa 0x7e4006806d0086 0x13c02880d70012) (w 0x6f40df80370346 0x81c04182d9007e 0x2c1058007032e 0x6001800500aa)) (w 0x4100819d0389 0x81c041809900a2 0x140cb80550016 0xa080070006)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2242575 : (runProg 5 (evenMask 217) (s2242575,get4 s2242575 0) p2242575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h16 h43 h48 h55 h67 h95 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z2222 u111 111) u123 123),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R (R Z670 u69 69) u73 73),(R u63 (R u55 Z2817 55) 63),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1129,Z3866,Z1129,Z1129⟩,⟨(R u128 Z1647 128),Z4031,(R u128 Z1647 128),(R u128 Z1647 128)⟩⟩,⟨⟨(R u67 Z332 67),(R (R Z2325 u111 111) u125 125),(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z2960 u123 123) u125 125),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1236,Z3912,Z1236,Z1236⟩,⟨(R u98 Z1828 98),Z4058,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R Z405 u80 80),Z2488,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u82 Z906 82),Z3177,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1369,Z3944,Z1369,Z1369⟩,⟨(R u98 Z1948 98),Z4109,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z594,Z2736,Z594,Z594⟩,⟨(R u82 Z1000 82),Z3341,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3974,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2096,Z4152,Z2096,Z2096⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z2258,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z705,(R u63 (R u55 Z2824 55) 63),Z705,Z705⟩,⟨(R (R Z1180 u95 95) u119 119),Z3879,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 Z1736 98),Z4038,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z336,(R u48 Z2332 48),Z336,Z336⟩,⟨(R u48 (R u16 Z781 16) 48),Z2994,(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨Z1265,Z3919,Z1265,Z1265⟩,⟨Z1850,(R Z4068 u43 43),Z1850,Z1850⟩⟩,⟨⟨Z512,(R (R Z2539 u81 81) u97 97),Z512,Z512⟩,⟨(R u82 Z912 82),(R u128 Z3216 128),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3954,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z2009 u111 111) u119 119),(R Z4118 u43 43),(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩,⟨⟨Z607,(R (R Z2750 u119 119) u125 125),Z607,Z607⟩,⟨Z1023,Z3595,Z1023,Z1023⟩,⟨Z1510,Z3978,Z1510,Z1510⟩,⟨(R (R Z2115 u73 73) u97 97),Z4162,(R (R Z2115 u73 73) u97 97),(R (R Z2115 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z2270 u112 112),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z717,(R u55 Z2865 55),Z717,Z717⟩,⟨Z1213,Z3897,Z1213,Z1213⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z4044,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z346,Z2364,Z346,Z346⟩,⟨(R u48 (R u16 Z790 16) 48),Z3001,(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨(R (R Z1286 u73 73) u81 81),Z3925,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨Z1892,Z4074,Z1892,Z1892⟩⟩,⟨⟨(R u67 Z547 67),(R u98 (R u82 Z2587 82) 98),(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z950,(R u128 (R u127 Z3294 127) 128),Z950,Z950⟩,⟨Z1427,Z3960,Z1427,Z1427⟩,⟨Z2041,Z4126,Z2041,Z2041⟩⟩,⟨⟨(R Z614 u80 80),Z2782,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1064,Z3758,Z1064,Z1064⟩,⟨Z1536,Z4019,Z1536,Z1536⟩,(R u98 Z2154 98)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z2300 u47 47) u61 61),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z721 u80 80),(R (R Z2934 u59 59) u61 61),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1222,Z3903,Z1222,Z1222⟩,⟨(R u67 Z1790 67),Z4048,(R u67 Z1790 67),(R u67 Z1790 67)⟩⟩,⟨⟨Z398,(R Z2377 u112 112),Z398,Z398⟩,⟨(R u48 (R u16 Z796 16) 48),(R (R Z3092 u59 59) u64 64),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨(R u82 Z1325 82),Z3936,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1937 98),Z4097,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z557,(R (R Z2646 u119 119) u123 123),Z557,Z557⟩,⟨(R u67 Z962 67),(R u128 (R Z3316 u112 112) 128),(R u67 Z962 67),(R u67 Z962 67)⟩,⟨Z1439,Z3966,Z1439,Z1439⟩,⟨Z2056,Z4146,Z2056,Z2056⟩⟩,⟨⟨Z634,(R u63 (R u55 Z2808 55) 63),Z634,Z634⟩,⟨(R u82 Z1107 82),Z3833,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1542,Z4027,Z1542,Z1542⟩,Z2198⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z2223,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z702,(R u63 (R u55 Z2820 55) 63),Z702,Z702⟩,⟨Z1156,Z3873,Z1156,Z1156⟩,⟨(R u128 Z1650 128),Z4032,(R u128 Z1650 128),(R u128 Z1650 128)⟩⟩,⟨⟨(R u67 Z333 67),(R (R Z2326 u111 111) u125 125),(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R Z2961 u123 123) u125 125),(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1247,Z3914,Z1247,Z1247⟩,⟨(R u98 Z1836 98),Z4061,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z497,Z2525,Z497,Z497⟩,⟨(R u82 Z907 82),(R (R Z3198 u61 61) u64 64),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3945,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1985,Z4110,Z1985,Z1985⟩⟩,⟨⟨Z601,Z2745,Z601,Z601⟩,⟨(R u82 Z1007 82),Z3467,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3975,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2102,Z4153,Z2102,Z2102⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z2259,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z714,(R u63 (R u55 Z2826 55) 63),Z714,Z714⟩,⟨(R (R Z1181 u95 95) u119 119),Z3881,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 Z1737 98),(R Z4039 u43 43),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u67 Z343 67),Z2339,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u48 (R u16 Z784 16) 48),Z2995,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1268,Z3922,Z1268,Z1268⟩,⟨Z1880,Z4069,Z1880,Z1880⟩⟩,⟨⟨(R u67 Z543 67),(R u98 (R u82 Z2577 82) 98),(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u82 Z914 82),(R u128 Z3217 128),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1421,Z3955,Z1421,Z1421⟩,⟨(R (R Z2010 u111 111) u119 119),(R Z4119 u43 43),(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨Z611,(R (R Z2752 u119 119) u125 125),Z611,Z611⟩,⟨Z1051,Z3596,Z1051,Z1051⟩,⟨Z1527,Z3979,Z1527,Z1527⟩,⟨(R u98 Z2145 98),Z4166,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R Z2275 u112 112),(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R Z718 u80 80),(R u128 Z2900 128),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1216,Z3900,Z1216,Z1216⟩,⟨(R u67 Z1779 67),Z4045,(R u67 Z1779 67),(R u67 Z1779 67)⟩⟩,⟨⟨Z385,Z2374,Z385,Z385⟩,⟨(R u48 (R u16 Z792 16) 48),Z3015,(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨(R u82 Z1316 82),Z3928,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R Z1900 u69 69) u97 97),Z4075,(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩⟩,⟨⟨Z548,(R (R Z2641 u119 119) u123 123),Z548,Z548⟩,⟨(R u67 Z951 67),(R u128 (R u127 Z3295 127) 128),(R u67 Z951 67),(R u67 Z951 67)⟩,⟨Z1428,Z3963,Z1428,Z1428⟩,⟨Z2044,Z4130,Z2044,Z2044⟩⟩,⟨⟨(R Z616 u80 80),Z2783,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1070 u69 69) u81 81),Z3759,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1538,Z4022,Z1538,Z1538⟩,(R u98 Z2157 98)⟩⟩,⟨⟨⟨Z287,Z2309,Z287,Z287⟩,⟨Z722,Z2946,Z722,Z722⟩,⟨Z1225,Z3906,Z1225,Z1225⟩,⟨(R u67 Z1791 67),Z4049,(R u67 Z1791 67),(R u67 Z1791 67)⟩⟩,⟨⟨(R Z400 u80 80),(R Z2378 u112 112),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u48 (R u16 Z797 16) 48),(R u128 Z3109 128),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨(R u82 Z1328 82),Z3937,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u98 Z1942 98),(R Z4103 u43 43),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u67 Z558 67),Z2679,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u67 Z963 67),Z3317,(R u67 Z963 67),(R u67 Z963 67)⟩,⟨Z1442,Z3969,Z1442,Z1442⟩,⟨(R Z2063 u112 112),Z4147,(R Z2063 u112 112),(R Z2063 u112 112)⟩⟩,⟨⟨Z647,(R u63 (R u55 Z2811 55) 63),Z647,Z647⟩,⟨(R u82 Z1109 82),Z3859,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1546,Z4028,Z1546,Z1546⟩,(R (R Z2217 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u48 Z2242 48),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z703,(R u63 (R u55 Z2821 55) 63),Z703,Z703⟩,⟨(R (R Z1177 u95 95) u119 119),Z3874,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1653 u80 80) u95 95),Z4033,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩⟩,⟨⟨Z334,(R (R Z2328 u111 111) u125 125),Z334,Z334⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R Z2964 u123 123) u125 125),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1248,Z3915,Z1248,Z1248⟩,⟨(R u98 Z1837 98),Z4062,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z498,(R (R Z2537 u81 81) u97 97),Z498,Z498⟩,⟨(R u82 Z909 82),(R (R Z3200 u61 61) u64 64),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3946,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R Z2005 u111 111) u119 119),Z4111,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩,⟨⟨Z605,(R (R Z2747 u119 119) u125 125),Z605,Z605⟩,⟨(R u82 Z1009 82),Z3488,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1500,Z3976,Z1500,Z1500⟩,⟨(R (R Z2112 u73 73) u97 97),Z4154,(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z2265,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z715,(R u55 Z2860 55),Z715,Z715⟩,⟨Z1210,Z3895,Z1210,Z1210⟩,⟨(R u98 Z1739 98),Z4040,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u67 Z344 67),(R u48 Z2345 48),(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u48 (R u16 Z786 16) 48),Z2997,(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1274,Z3923,Z1274,Z1274⟩,⟨Z1881,Z4072,Z1881,Z1881⟩⟩,⟨⟨Z545,(R u98 (R u82 Z2583 82) 98),Z545,Z545⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z3228 u125 125),(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1425,Z3957,Z1425,Z1425⟩,⟨Z2011,(R Z4120 u43 43),Z2011,Z2011⟩⟩,⟨⟨(R Z612 u80 80),Z2753,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1053,Z3733,Z1053,Z1053⟩,⟨Z1528,Z3980,Z1528,Z1528⟩,(R u98 Z2148 98)⟩⟩,⟨⟨⟨Z184,Z2276,Z184,Z184⟩,⟨(R Z719 u80 80),(R u128 Z2902 128),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1217,Z3901,Z1217,Z1217⟩,⟨(R u67 Z1781 67),Z4046,(R u67 Z1781 67),(R u67 Z1781 67)⟩⟩,⟨⟨Z391,Z2375,Z391,Z391⟩,⟨(R u48 (R u16 Z793 16) 48),Z3017,(R u48 (R u16 Z793 16) 48),(R u48 (R u16 Z793 16) 48)⟩,⟨(R u82 Z1319 82),(R Z3929 u43 43),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1932 98),Z4076,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u67 Z555 67),(R (R Z2642 u119 119) u123 123),(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u67 Z960 67),(R u128 (R u127 Z3297 127) 128),(R u67 Z960 67),(R u67 Z960 67)⟩,⟨Z1432,Z3964,Z1432,Z1432⟩,⟨Z2047,Z4142,Z2047,Z2047⟩⟩,⟨⟨(R Z617 u80 80),Z2789,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u18 Z1083 18),Z3760,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1540,(R Z4023 u43 43),Z1540,Z1540⟩,(R u98 Z2160 98)⟩⟩,⟨⟨⟨Z288,Z2320,Z288,Z288⟩,⟨(R Z723 u80 80),Z2958,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1228,(R Z3907 u43 43),Z1228,Z1228⟩,⟨(R u67 Z1792 67),Z4050,(R u67 Z1792 67),(R u67 Z1792 67)⟩⟩,⟨⟨(R Z401 u80 80),(R Z2379 u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u18 (R u1 Z838 1) 18),Z3111,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1329 82),Z3940,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1943 98),Z4107,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨Z565,Z2681,Z565,Z565⟩,⟨Z970,Z3337,Z970,Z970⟩,⟨Z1447,(R Z3970 u43 43),Z1447,Z1447⟩,⟨Z2064,Z4148,Z2064,Z2064⟩⟩,⟨⟨Z648,(R u63 (R u55 Z2814 55) 63),Z648,Z648⟩,⟨(R u82 Z1115 82),Z3860,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1551,Z4029,Z1551,Z1551⟩,(R (R Z2219 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z2253,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z704,(R u63 (R u55 Z2823 55) 63),Z704,Z704⟩,⟨(R (R Z1179 u95 95) u119 119),Z3875,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u98 Z1735 98),Z4035,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z335,Z2329,Z335,Z335⟩,⟨(R (R Z776 u95 95) u111 111),Z2966,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1262,Z3918,Z1262,Z1262⟩,⟨(R u98 Z1839 98),Z4067,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z2538 u81 81) u97 97),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u82 Z910 82),(R (R Z3201 u61 61) u64 64),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3949,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z2008 u111 111) u119 119),(R Z4117 u43 43),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨Z606,(R (R Z2748 u119 119) u125 125),Z606,Z606⟩,⟨(R u82 Z1011 82),Z3589,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1504,Z3977,Z1504,Z1504⟩,⟨(R (R Z2114 u73 73) u97 97),Z4158,(R (R Z2114 u73 73) u97 97),(R (R Z2114 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z2269,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z716,(R u55 Z2862 55),Z716,Z716⟩,⟨Z1211,Z3896,Z1211,Z1211⟩,⟨(R u98 Z1742 98),Z4043,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R u67 Z345 67),Z2362,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u48 (R u16 Z787 16) 48),Z2998,(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨(R (R Z1282 u73 73) u81 81),Z3924,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z1886,Z4073,Z1886,Z1886⟩⟩,⟨⟨(R u67 Z546 67),(R u98 (R u82 Z2586 82) 98),(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u67 Z949 67),(R u128 (R u127 Z3292 127) 128),(R u67 Z949 67),(R u67 Z949 67)⟩,⟨Z1426,Z3958,Z1426,Z1426⟩,⟨Z2040,(R Z4121 u43 43),Z2040,Z2040⟩⟩,⟨⟨(R Z613 u80 80),Z2781,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1058,Z3739,Z1058,Z1058⟩,⟨Z1529,Z4017,Z1529,Z1529⟩,(R u98 Z2151 98)⟩⟩,⟨⟨⟨Z185,(R (R Z2299 u47 47) u61 61),Z185,Z185⟩,⟨(R Z720 u80 80),Z2912,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1218,Z3902,Z1218,Z1218⟩,⟨Z1789,Z4047,Z1789,Z1789⟩⟩,⟨⟨Z395,(R Z2376 u112 112),Z395,Z395⟩,⟨(R u48 (R u16 Z795 16) 48),Z3071,(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨(R u82 Z1322 82),Z3934,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u98 Z1936 98),Z4078,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u67 Z556 67),(R (R Z2645 u119 119) u123 123),(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z961,(R u128 (R u127 Z3299 127) 128),Z961,Z961⟩,⟨Z1437,Z3965,Z1437,Z1437⟩,⟨Z2053,Z4144,Z2053,Z2053⟩⟩,⟨⟨Z628,Z2805,Z628,Z628⟩,⟨(R u82 Z1103 82),Z3764,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1541,Z4024,Z1541,Z1541⟩,(R u98 Z2161 98)⟩⟩,⟨⟨⟨(R u67 Z331 67),(R (R Z2323 u111 111) u125 125),(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z2959 u123 123) u125 125),(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨Z1235,Z3911,Z1235,Z1235⟩,⟨(R u98 Z1826 98),Z4053,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R Z404 u80 80),(R (R u48 (R Z2456 u47 47) 48) u64 64),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u18 (R Z900 u2 2) 18),Z3117,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1331 82),Z3943,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u98 Z1944 98),Z4108,(R u98 Z1944 98),(R u98 Z1944 98)⟩⟩,⟨⟨Z593,Z2699,Z593,Z593⟩,⟨(R u82 Z998 82),Z3339,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3971,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2093,Z4150,Z2093,Z2093⟩⟩,⟨⟨Z654,(R u63 (R u55 Z2815 55) 63),Z654,Z654⟩,⟨(R u82 Z1120 82),Z3861,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u128 Z1645 128),Z4030,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R (R Z2221 u111 111) u123 123)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2242575 ok2242575)
