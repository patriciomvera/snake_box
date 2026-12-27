import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2577880 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 963883583378350274) (lf 86871082516496) (lf 9518817198302440800262)) (node (lf 119859250970779) (lf 16443449557) (lf 1597603) (lf 119859250970779)) (node (lf 12416524455) (lf 63229100089443) (lf 1597552) (lf 12416524455)) (node (lf 100617260679318) (lf 8121147479) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 43432789794823) (lf 129207314784459) (lf 95667712540696) (lf 43432789794823)) (node (lf 87971601760398) (lf 1777753) (lf 113261375242286) (lf 87971601760398)) (node (lf 4094009387) (lf 127558852821158) (lf 128657222615126) (lf 4094009387)) (node (lf 4501284810151336230938) (lf 8255266875) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 47832447000599) (lf 4058707078566841466894) (lf 10469507100) (lf 47832447000599)) (node (lf 53330676293649) (lf 4501428942383386017818) (lf 128655075131446) (lf 53330676293649)) (node (lf 35737416622121) (lf 15906726061) (lf 15436914790) (lf 35737416622121)) (node (lf 4362592315) (lf 974911) (lf 4362592315) (lf 4362592315))) (node (node (lf 7969822190145161560200) (lf 102158438002440724053245970) (lf 113260301500446) (lf 7969822190145161560200)) (node (lf 1417385) (lf 995415378645057692) (lf 14362001472) (lf 1417385)) (node (lf 1089971177462849698) (lf 1990771) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1630403) (lf 3309875) (lf 1630403) (lf 1630403)))) (node (node (node (lf 110511187435657) (lf 7047094345) (lf 102264245534736) (lf 110511187435657)) (node (lf 121506572181645) (lf 4353854988144777773126) (lf 14630469667) (lf 121506572181645)) (node (lf 15637881001) (lf 8929260084949279064226) (lf 13825212494) (lf 15637881001)) (node (lf 35737953558553) (lf 7986896951) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 113811198713999) (lf 1053962173263995074) (lf 13087473688) (lf 113811198713999)) (node (lf 53328528793629) (lf 66526963769417) (lf 126455514972206) (lf 53328528793629)) (node (lf 12685025453) (lf 66528037642343) (lf 14630518874) (lf 12685025453)) (node (lf 103366643826858) (lf 2007261) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 47832447049751) (lf 113813011087502) (lf 10469769244) (lf 47832447049751)) (node (lf 88521223381137) (lf 990912328639266970) (lf 13087752250) (lf 88521223381137)) (node (lf 62126769446929) (lf 7584210991) (lf 1876088) (lf 62126769446929)) (node (lf 4228341791) (lf 3162371) (lf 4228341791) (lf 4228341791))) (node (node (lf 32437673631771) (lf 133605361377491) (lf 10604027934) (lf 32437673631771)) (node (lf 1026919682631073954) (lf 6510338079) (lf 15435874368) (lf 1026919682631073954)) (node (lf 16443154611) (lf 134156727894226) (lf 16443154611) (lf 16443154611)) (node (lf 11953940565911115726914) (lf 3293509) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 112161730035853) (lf 13490512009) (lf 119856431841296) (lf 112161730035853)) (node (lf 3468267126628559306774) (lf 119311441748167) (lf 15436374118) (lf 3468267126628559306774)) (node (lf 90068884532266470469812234) (lf 1876195) (lf 128656685744206) (lf 90068884532266470469812234)) (node (lf 66524816023577) (lf 66528440295513) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 7674638256168252850312) (lf 15906480331) (lf 10201333784) (lf 7674638256168252850312)) (node (lf 53328528793617) (lf 119311240331416) (lf 102266795671606) (lf 53328528793617)) (node (lf 4058562945784431853582) (lf 4501501008774590709802) (lf 128657491050586) (lf 4058562945784431853582)) (node (lf 1548349) (lf 16443613405) (lf 1548349) (lf 1548349))) (node (node (lf 118209782210711) (lf 62127843434513) (lf 10469965852) (lf 118209782210711)) (node (lf 1368227) (lf 53332555817037) (lf 12483035194) (lf 1368227)) (node (lf 1466419) (lf 7449927759) (lf 15436021862) (lf 1466419)) (node (lf 292768064666533936) (lf 3293443) (lf 292768064666533936) (lf 292768064666533936))) (node (node (lf 50029859659787) (lf 1089990970954113218) (lf 10604118046) (lf 50029859659787)) (node (lf 127005338443943) (lf 6376054863) (lf 983104) (lf 127005338443943)) (node (lf 65424767508503) (lf 2007157) (lf 65424767508503) (lf 65424767508503)) (node (lf 1745097) (lf 3318163) (lf 1745097) (lf 1745097)))) (node (node (node (lf 43432789811215) (lf 1663051) (lf 9664659472) (lf 43432789811215)) (node (lf 88521357582479) (lf 972895731106496662) (lf 16241680498) (lf 88521357582479)) (node (lf 129205167055019) (lf 1892455) (lf 119861129461846) (lf 129205167055019)) (node (lf 101716906541208) (lf 8255332459) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 116560313417877) (lf 1695823) (lf 10940022812) (lf 116560313417877)) (node (lf 35736342732817) (lf 67626206978075) (lf 117659958689846) (lf 35736342732817)) (node (lf 96768768688270) (lf 129758144315562) (lf 15435874400) (lf 96768768688270)) (node (lf 35738221977629) (lf 1007711) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 1253401) (lf 114912858284177) (lf 102265185058846) (lf 1253401)) (node (lf 10773348927599370633250) (lf 14832853197) (lf 12483166266) (lf 10773348927599370633250)) (node (lf 133602945179827) (lf 508967238281003088) (lf 16241328242) (lf 133602945179827)) (node (lf 1597507) (lf 3260709) (lf 1597507) (lf 1597507))) (node (node (lf 120409073885339) (lf 14832804051) (lf 12482723875) (lf 120409073885339)) (node (lf 1035923583082487970) (lf 436900847076180000) (lf 1597536) (lf 1035923583082487970)) (node (lf 101717107957927) (lf 16443662517) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211393167559) (lf 3252619) (lf 118211393167559) (lf 118211393167559))))) (node (node (node (node (lf 1589410) (lf 1035941177416278210) (lf 10939924496) (lf 1589410)) (node (lf 1286173) (lf 14832803989) (lf 13825064995) (lf 1286173)) (node (lf 15637749927) (lf 106993846205060452603936802) (lf 16241942642) (lf 15637749927)) (node (lf 1515577) (lf 8121147447) (lf 1515577) (lf 1515577))) (node (node (lf 43433863667727) (lf 129207314800843) (lf 100065759117336) (lf 43433863667727)) (node (lf 87421510402190) (lf 66526963769431) (lf 117659421818926) (lf 87421510402190)) (node (lf 11879686315) (lf 127558852591782) (lf 14362214486) (lf 11879686315)) (node (lf 4501284809600976371738) (lf 8255135803) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 30238650327059) (lf 114363102478534) (lf 13087506460) (lf 30238650327059)) (node (lf 88521357631641) (lf 120960977617098) (lf 12214730806) (lf 88521357631641)) (node (lf 35737416622097) (lf 7584211051) (lf 15705350250) (lf 35737416622097)) (node (lf 4362592311) (lf 909375) (lf 4362592311) (lf 4362592311))) (node (node (lf 1269787) (lf 120410953392339) (lf 117658348077086) (lf 1269787)) (node (lf 1482921) (lf 6510338139) (lf 14630469696) (lf 1482921)) (node (lf 1089973376486105250) (lf 4501537042520553046066) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1663171) (lf 3350935) (lf 1663171) (lf 1663171)))) (node (node (node (lf 109962438312073) (lf 14027399367) (lf 9664200720) (lf 109962438312073)) (node (lf 8117414157133615939732) (lf 4353854988144777773078) (lf 14631067738) (lf 8117414157133615939732)) (node (lf 15637749897) (lf 8929278099347788546210) (lf 13825253454) (lf 15637749897)) (node (lf 66524816023607) (lf 7986798679) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 113811198828687) (lf 6241787981) (lf 113259898847256) (lf 113811198828687)) (node (lf 35736342749209) (lf 66526963769369) (lf 128654538260526) (lf 35736342749209)) (node (lf 1433647) (lf 62129453998121) (lf 14630559834) (lf 1433647)) (node (lf 103366643826842) (lf 2007229) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 100615985504407) (lf 1712209) (lf 126454307012636) (lf 100615985504407)) (node (lf 352291) (lf 120410617757850) (lf 113262180548666) (lf 352291)) (node (lf 97318524526737) (lf 7449960551) (lf 128658296356966) (lf 97318524526737)) (node (lf 4228309039) (lf 3187075) (lf 4228309039) (lf 4228309039))) (node (node (lf 50029859676187) (lf 981902380739748034) (lf 15369224222) (lf 50029859676187)) (node (lf 1368103) (lf 6376087639) (lf 15704342592) (lf 1368103)) (node (lf 16443154581) (lf 134156727894194) (lf 16443154581) (lf 16443154581)) (node (lf 1646787) (lf 3342667) (lf 1646787) (lf 1646787)))) (node (node (node (lf 1171471) (lf 14564335817) (lf 9664462864) (lf 1171471)) (node (lf 3468267126628559306766) (lf 119311441649815) (lf 15704809578) (lf 3468267126628559306766)) (node (lf 102816082665643) (lf 1908965) (lf 13825343566) (lf 102816082665643)) (node (lf 101717107974297) (lf 545000433883349080) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 7674638256168252833928) (lf 13758980237) (lf 10201464856) (lf 7674638256168252833928)) (node (lf 53330676293663) (lf 1794139) (lf 12214337590) (lf 53330676293663)) (node (lf 4058562945784431820814) (lf 130307900334251) (lf 14630649946) (lf 4058562945784431820814)) (node (lf 35738222026805) (lf 134156258083004) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 117658348617879) (lf 62128917192777) (lf 10603487262) (lf 117658348617879)) (node (lf 1400995) (lf 53332555816989) (lf 12483076154) (lf 1400995)) (node (lf 63225878470707) (lf 7449927727) (lf 15704391786) (lf 63225878470707)) (node (lf 292768064666533920) (lf 3326211) (lf 292768064666533920) (lf 292768064666533920))) (node (node (lf 50031738740763) (lf 7852433491) (lf 10604183582) (lf 50031738740763)) (node (lf 127005875314855) (lf 6376054815) (lf 13826023502) (lf 127005875314855)) (node (lf 4353710855362368126998) (lf 13724904574675183108148) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 1026937276964864194) (lf 3162467) (lf 1026937276964864194) (lf 1026937276964864194)))) (node (node (node (lf 25840603750411) (lf 58829979639883) (lf 85772107743256) (lf 25840603750411)) (node (lf 87421577519247) (lf 118761685926038) (lf 983075) (lf 87421577519247)) (node (lf 837765199746654370) (lf 4353927054535982596134) (lf 14362083414) (lf 837765199746654370)) (node (lf 1531963) (lf 8255332443) (lf 1531963) (lf 1531963))) (node (node (lf 1237015) (lf 61028331806795) (lf 95667980976156) (lf 1237015)) (node (lf 53328528777233) (lf 4501428942933745877066) (lf 119858981978166) (lf 53328528777233)) (node (lf 96768768655502) (lf 129207784521898) (lf 15704342624) (lf 96768768655502)) (node (lf 35738221912093) (lf 1007679) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 119309428072601) (lf 114912656949392) (lf 10603724830) (lf 119309428072601)) (node (lf 1384611) (lf 14832853149) (lf 12483231802) (lf 1384611)) (node (lf 133603213615283) (lf 508967238281003056) (lf 133603213615283) (lf 133603213615283)) (node (lf 614467) (lf 3326245) (lf 614467) (lf 614467))) (node (node (lf 120409073901723) (lf 16443416787) (lf 12483584058) (lf 120409073901723)) (node (lf 1035927981128999074) (lf 436900847076114464) (lf 1876163) (lf 1035927981128999074)) (node (lf 101167352135846) (lf 1103514964915290292) (lf 101167352135846) (lf 101167352135846)) (node (lf 127007486189767) (lf 3187075) (lf 127007486189767) (lf 127007486189767))))) (node (node (node (node (lf 1543626759) (lf 1035945575462789314) (lf 95667175669776) (lf 1543626759)) (node (lf 121506840682651) (lf 1761367) (lf 13825761358) (lf 121506840682651)) (node (lf 12416589993) (lf 133606435250403) (lf 1597560) (lf 12416589993)) (node (lf 35737953558581) (lf 7986896999) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 96217938927759) (lf 981897982156300482) (lf 102264782405656) (lf 96217938927759)) (node (lf 1318945) (lf 53332287348761) (lf 119858445107246) (lf 1318945)) (node (lf 12684992683) (lf 127008761233574) (lf 133055269191766) (lf 12684992683)) (node (lf 103916399648923) (lf 13946292525157864652858) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 47830836371475) (lf 114363102478478) (lf 113260167282716) (lf 47830836371475)) (node (lf 88521357631633) (lf 120960977617050) (lf 12214796342) (lf 88521357631633)) (node (lf 62126769446959) (lf 7584211047) (lf 1876080) (lf 62126769446959)) (node (lf 4362592303) (lf 778303) (lf 4362592303) (lf 4362592303))) (node (node (lf 17044376608787) (lf 133605092925651) (lf 119857371365406) (lf 17044376608787)) (node (lf 1482925) (lf 6510338135) (lf 786496) (lf 1482925)) (node (lf 12416622771) (lf 4501537041969656250418) (lf 12416622771) (lf 12416622771)) (node (lf 1728707) (lf 3178821) (lf 1728707) (lf 1728707)))) (node (node (node (lf 2885804043) (lf 14564270279) (lf 13087408144) (lf 2885804043)) (node (lf 8117414157133615890572) (lf 4353854988144777674774) (lf 1335392) (lf 8117414157133615890572)) (node (lf 1400875) (lf 827491) (lf 15369617486) (lf 1400875)) (node (lf 66524279136281) (lf 7986798647) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 95668115996815) (lf 14027432139) (lf 117657945423896) (lf 95668115996815)) (node (lf 53328528793625) (lf 119311441764505) (lf 11677859886) (lf 53328528793625)) (node (lf 61026184060943) (lf 128108407095464) (lf 15369715802) (lf 61026184060943)) (node (lf 103366643761306) (lf 1941725) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 118208171548823) (lf 62128917192783) (lf 128653330300956) (lf 118208171548823)) (node (lf 417827) (lf 1810525) (lf 117660227125306) (lf 417827)) (node (lf 97318524493969) (lf 7449960527) (lf 15435956326) (lf 97318524493969)) (node (lf 4228309023) (lf 3227907) (lf 4228309023) (lf 4228309023))) (node (node (lf 50031738724379) (lf 1089988771796639938) (lf 126454441230366) (lf 50031738724379)) (node (lf 56628540203047) (lf 6376087631) (lf 917568) (lf 56628540203047)) (node (lf 1499191) (lf 134156727763122) (lf 1499191) (lf 1499191)) (node (lf 1745091) (lf 3342675) (lf 1745091) (lf 1745091)))) (node (node (node (lf 17043571204107) (lf 15638143177) (lf 126453501706256) (lf 17043571204107)) (node (lf 3468267126628559273998) (lf 118211661586583) (lf 917539) (lf 3468267126628559273998)) (node (lf 129204361732267) (lf 1941733) (lf 133054732320846) (lf 129204361732267)) (node (lf 101717107875993) (lf 545000433883217976) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 3422740499) (lf 14832771277) (lf 10201530392) (lf 3422740499)) (node (lf 35736342732825) (lf 67626206978123) (lf 13087719478) (lf 35736342732825)) (node (lf 4058562945234340462606) (lf 129758144512202) (lf 14630715482) (lf 4058562945234340462606)) (node (lf 35738222026797) (lf 1007735) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 117659959230615) (lf 62128917192721) (lf 10940039198) (lf 117659959230615)) (node (lf 1466531) (lf 12839352759550854397980) (lf 126456320278586) (lf 1466531)) (node (lf 92487031301390908245950482) (lf 7449731119) (lf 15704457322) (lf 92487031301390908245950482)) (node (lf 292768064666468384) (lf 3350935) (lf 292768064666468384) (lf 292768064666468384))) (node (node (lf 102815008792731) (lf 7852499029) (lf 11678277678) (lf 102815008792731)) (node (lf 127005875364007) (lf 6375989279) (lf 14362894422) (lf 127005875364007)) (node (lf 4353710855362368028694) (lf 13724918087123332661300) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 1630279) (lf 3309941) (lf 1630279) (lf 1630279)))) (node (node (node (lf 43432789794827) (lf 99740291179273090748661770) (lf 86871619387416) (lf 43432789794827)) (node (lf 87971601793174) (lf 118761685827734) (lf 1335416) (lf 87971601793174)) (node (lf 1053944578930204834) (lf 4353927054535982366758) (lf 15369683030) (lf 1053944578930204834)) (node (lf 67624059232299) (lf 8255332411) (lf 67624059232299) (lf 67624059232299))) (node (node (lf 30238650343447) (lf 4058707078566841499718) (lf 100066027552796) (lf 30238650343447)) (node (lf 53330676293661) (lf 4501428942933745877018) (lf 12214599734) (lf 53330676293661)) (node (lf 96218677297294) (lf 1941613) (lf 917600) (lf 96218677297294)) (node (lf 12685107381) (lf 974959) (lf 12685107381) (lf 12685107381))) (node (node (lf 7969714099905612644488) (lf 1728595) (lf 10603749406) (lf 7969714099905612644488)) (node (lf 1417379) (lf 14832803997) (lf 1597504) (lf 1417379)) (node (lf 133603213631667) (lf 508967238280806448) (lf 133603213631667) (lf 133603213631667)) (node (lf 680003) (lf 3162411) (lf 680003) (lf 680003))) (node (node (lf 102265185861787) (lf 14295916693) (lf 1335360) (lf 102265185861787)) (node (lf 1384489) (lf 436900846807679008) (lf 15436636262) (lf 1384489)) (node (lf 101167352135830) (lf 8121147507) (lf 101167352135830) (lf 101167352135830)) (node (lf 127008023060679) (lf 3244411) (lf 127008023060679) (lf 127008023060679))))) (node (node (node (node (lf 4764852231) (lf 5973286983) (lf 100065222246416) (lf 4764852231)) (node (lf 121506572230805) (lf 65426915254295) (lf 14362632278) (lf 121506572230805)) (node (lf 15637815465) (lf 8634112179769926238370) (lf 119860592590926) (lf 15637815465)) (node (lf 35737953558569) (lf 7986896983) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 113810124972175) (lf 1053955576194228418) (lf 10201071640) (lf 113810124972175)) (node (lf 35736342749213) (lf 66526426882073) (lf 11677728814) (lf 35736342749213)) (node (lf 15906218155) (lf 1908841) (lf 14362280022) (lf 15906218155)) (node (lf 102816351084699) (lf 2007277) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 30238650327047) (lf 114363102445710) (lf 119857237147676) (lf 30238650327047)) (node (lf 88521357598865) (lf 120960977551514) (lf 12482773050) (lf 88521357598865)) (node (lf 62126769446953) (lf 7584211023) (lf 983141) (lf 62126769446953)) (node (lf 4362592287) (lf 549504033107984446) (lf 4362592287) (lf 4362592287))) (node (node (lf 17044376608779) (lf 133605361361107) (lf 10603986974) (lf 17044376608779)) (node (lf 1876149) (lf 6510338127) (lf 1876032) (lf 1876149)) (node (lf 12685058227) (lf 133605898215603) (lf 12685058227) (lf 12685058227)) (node (lf 1859779) (lf 3227973) (lf 1859779) (lf 1859779)))) (node (node (node (lf 112710479126669) (lf 15638012103) (lf 113259361976336) (lf 112710479126669)) (node (lf 1302559) (lf 4353854987594686316566) (lf 1876131) (lf 1302559)) (node (lf 58827831894059) (lf 958565) (lf 126457662455886) (lf 58827831894059)) (node (lf 66524816023605) (lf 7986667575) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 7674638247921714299016) (lf 14832738507) (lf 119856968712216) (lf 7674638247921714299016)) (node (lf 35736342749201) (lf 119311441666201) (lf 11677925422) (lf 35736342749201)) (node (lf 4058562945784431853606) (lf 1925227) (lf 126458467762266) (lf 4058562945784431853606)) (node (lf 102816283967642) (lf 1941693) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 118209782161559) (lf 53331750412305) (lf 10469900316) (lf 118209782161559)) (node (lf 811043) (lf 53332555817045) (lf 119859250413626) (lf 811043)) (node (lf 97318457409704) (lf 7449960495) (lf 133056342933606) (lf 97318457409704)) (node (lf 4228243487) (lf 3285391) (lf 4228243487) (lf 4228243487))) (node (node (lf 50029859659795) (lf 1089990970819895490) (lf 128653464518686) (lf 50029859659795)) (node (lf 100617059377319) (lf 6376087583) (lf 16241279040) (lf 100617059377319)) (node (lf 65424767508519) (lf 133605831098546) (lf 65424767508519) (lf 65424767508519)) (node (lf 1679561) (lf 3244381) (lf 1679561) (lf 1679561)))) (node (node (node (lf 25840603766799) (lf 15638012041) (lf 9664593936) (lf 25840603766799)) (node (lf 88521357615255) (lf 118761685926086) (lf 1335408) (lf 88521357615255)) (node (lf 129205167038635) (lf 2007269) (lf 13825409102) (lf 129205167038635)) (node (lf 101717040857256) (lf 545000433077911608) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 117108525703317) (lf 15906611405) (lf 86871887822876) (lf 117108525703317)) (node (lf 53328528777241) (lf 51133398212635) (lf 113261912113206) (lf 53328528777241)) (node (lf 96768768688294) (lf 129758144512170) (lf 1876064) (lf 96768768688294)) (node (lf 35738222026781) (lf 1007727) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 117659959279767) (lf 114912858316945) (lf 100066161770526) (lf 117659959279767)) (node (lf 1859747) (lf 14832853205) (lf 128655343566906) (lf 1859747)) (node (lf 92487031319405306755432466) (lf 62129856716849) (lf 983152) (lf 92487031319405306755432466)) (node (lf 292768064398032928) (lf 3178789) (lf 292768064398032928) (lf 292768064398032928))) (node (node (lf 120407194837147) (lf 14564368595) (lf 12215148598) (lf 120407194837147)) (node (lf 819750800968704162) (lf 436900847076180048) (lf 14631329882) (lf 819750800968704162)) (node (lf 4353710854812276670486) (lf 16443662549) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 56630687948871) (lf 3342709) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 25840603750407) (lf 129206509478091) (lf 10939990040) (lf 25840603750407)) (node (lf 87971601793166) (lf 118211594469526) (lf 13087653934) (lf 87971601793166)) (node (lf 1053944579064422562) (lf 127558852821190) (lf 126458199326806) (lf 1053944579064422562)) (node (lf 67624059232283) (lf 8255266907) (lf 67624059232283) (lf 67624059232283))) (node (node (lf 47830836387863) (lf 4058707078566841499662) (lf 102265050841116) (lf 47830836387863)) (node (lf 53330676293657) (lf 4501428942933745811482) (lf 126456051843126) (lf 53330676293657)) (node (lf 1450033) (lf 15906726093) (lf 983136) (lf 1450033)) (node (lf 12685107357) (lf 974943) (lf 12685107357) (lf 12685107357))) (node (node (lf 7969822190145161576584) (lf 63228026216531) (lf 13087522846) (lf 7969822190145161576584)) (node (lf 1482915) (lf 14832738461) (lf 13825065024) (lf 1482915)) (node (lf 837769598330101922) (lf 508967238012370992) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 811075) (lf 3277107) (lf 811075) (lf 811075))) (node (node (lf 119857371906203) (lf 14832836821) (lf 1335363) (lf 119857371906203)) (node (lf 11879653543) (lf 1859683) (lf 15705071722) (lf 11879653543)) (node (lf 101167352037526) (lf 8121147495) (lf 101167352037526) (lf 101167352037526)) (node (lf 127008023109831) (lf 85771570872336) (lf 127008023109831) (lf 127008023109831))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8f22adc269052d 0x1576126834705ce 0x157e1a283470a1d 0x9122b0c21303e5) (w 0xa2b1c2490416 0x12a223ec4dd08fa 0x12b2254c54d0692 0x12a6254834506a6)) (q (w 0x14fa0a1c14303ad 0x2422b2c5390652 0xb8c05981c700e6 0x159e29a847309b6) (w 0x155c29e82ab0865 0x15ae12b82448ad3 0xc1418f456d8052 0x15c615781f28adf))) (q (q (w 0xe4e194837f0725 0x2522b9c3a3078d 0x4040be4575838e 0x34c06b83368203) (w 0x15e61a283c68aef 0x15dc001457b86fe 0x79c19a4577874e 0xe9c2bb857d83c6)) (q (w 0x15fe081832c8aef 0x91c2c0c22d0ac1 0x13fc24980028b07 0x7ca2bbc5770927) (w 0x4f22c2c25704b2 0x5140eb45878232 0x162e0db844e8b13 0x5f22c6c2a30729)))) (q (q (q (w 0xe84267458f8076 0xe0428f4591873e 0xd2c2a6459386fe 0xe2c29345958686) (w 0x24a2cbc5930aa2 0x166e059859980e6 0x16761c0838f0989 0x167429383830971)) (q (w 0x160e2c182488b3f 0x16861bf8383097d 0x1684262838d0aa1 0x2cc05784128b43) (w 0x169615182fc8b47 0x169e26684d109b6 0x28a2d4c0d50005 0x51409745ab80a2))) (q (q (w 0x82c109829c8b5b 0x16c619483968b5f 0x3d419045b386fe 0x13d424380028b6b) (w 0x11de23b80028b6f 0xabc02e45b9896a 0x7040ea42af809a 0x132423d80028b77)) (q (w 0x13dc245800288f7 0x16f623d80790917 0x16fe24684f90005 0x15c22e0c1ff0485) (w 0xb942db4571855a 0x171602685c38b7e 0x7cc247c48f0005 0x78c0f282c28b8f))))) (q (q (q (q (w 0x145c1c184b68b93 0x13841c784b28b97 0x173e07a81808b9b 0x13122e8c2d903e5) (w 0x174e25e84b90546 0x12f4272818b0a7d 0x146c1c0853e8bab 0x55c1e783de8baf)) (q (w 0x121c074415787b2 0xf940f443cf8a3a 0x13341c084da87b3 0x3641ea83da87bf) (w 0x16fc171848a87ab 0xf9603d80a287b7 0x121e26882e50999 0x147606880d50301))) (q (q (w 0xa7a2ecc07b0915 0x16e22edc1e103ca 0x28a2eec47d0386 0xdf427745df8056) (w 0xe0c27844ef89e2 0xe0c29f45e18966 0x78410245e3897a 0x135c1d18530840b)) (q (w 0xd1428045918b22 0x3d419145e589fa 0x13540db844a8647 0x7840f383248bcf) (w 0x11d424f80028bd3 0x147628e800288eb 0x21c01c45eb8bb6 0x121400140398506)))) (q (q (q (w 0xba422a408789e6 0xc5c1b44283891a 0x73c09944858622 0x3e606880f8891b) (w 0x17b61a583450aa5 0x135423680690895 0x84c116825a8bdf 0x12b212dc2470492)) (q (w 0x12aa256c553069e 0x12ae25683490686 0x128e25182a3095d 0x6820a1c3c50285) (w 0x30c04e44ad82a6 0x3940cb45f1809a 0x79414c40e181c2 0x92c12340e583c2))) (q (q (w 0xa660878134832f 0xf261e583c90001 0x5d21e5c20b0409 0xf2c12245f3831a) (w 0x48c08e43cb8492 0x17d60d881d2823b 0x17de0c4818b0869 0x17e626d810f095d)) (q (w 0xc2209ac0ed0269 0x75a184c0d70622 0x9541af45fb8316 0x62c22d45fd8652) (w 0x13740c585048bff 0x180e19e835c8c03 0xb0c16bc2d70ba1 0x16fc174845e8587)))))) (q (q (q (q (q (w 0x5ca141c2830006 0x4e22e8c18d007a 0x4e2092c1250252 0xb9c043412981fe) (w 0x6c40ea46058b7e 0x78c0f282ca8c0f 0x182e28280028c13 0x6aa306c02b08e9)) (q (w 0x63427845f58bea 0x183e13482ca831b 0x92207cc10101f1 0x9fc0f9410183fe) (w 0x184e106829a8c23 0xd6a30ac22f0589 0xac124435b8652 0x10a420f80028c2f))) (q (q (w 0x36e06d8002883f 0x5da30cc15d0301 0xefe07683bf078a 0xbf2183c311060d) (w 0x9a414d461b84aa 0xb6411082c68c3b 0x187e1dd81d285b3 0xa7a310c2230485)) (q (w 0x55c06c46138c26 0x188e1dc809082af 0xdba30ac6150595 0xdf41e3462582ba) (w 0xd1c126823e8c4f 0x2e108800a8c53 0x18ae03981c90121 0xcc2316c073057d)))) (q (q (q (w 0x6404943318436 0xca415583968033 0x18c60ff829e8c5f 0xfaa094c1290279) (w 0x410e83d307c6 0xfae1bf83c6843b 0x282319c33f0669 0x18de0138635818e)) (q (w 0x27a31cc15d06d5 0x9341ac463b80ee 0xdc40a8836c86b3 0x18fe03580908c7b) (w 0x242320c0490519 0xbe2321c1cd0092 0x7dc1464645859a 0xd6619483588c8f))) (q (q (w 0x2fc17c464986a2 0x193605e82f88c97 0xaf2327c203052d 0x93417b465180e6) (w 0x194e079832085ef 0xc921f3c3e703d1 0x68a2bfc31f0afe 0x13c15841a380e6)) (q (w 0x7a232ac297053e 0xe8c31641e987d2 0x18b6112833487d3 0x157232bc1ff052d) (w 0x6440e9455d83ea 0x196e0fa82408cb3 0xc2232ec18903ad 0x35c183430983ce))))) (q (q (q (q (w 0x58e06a8162860f 0x9aa07bc0d101ed 0xc5c1bd426b83ca 0xc2e06b830a86f7) (w 0x582100c1e10401 0x794137416181aa 0x46e069811a84df 0x9b2112c1e30449)) (q (w 0x794138426d83ca 0x3ee06880fa84e3 0x57a101c1e10405 0x34c08f40d581aa) (w 0x57e0f18228823f 0x1602113c1e3044d 0xc4c196422983c6 0x476069811c865b))) (q (q (w 0x4421b9c30f06e5 0xc3c1ba40cb8196 0x33606681548223 0xc0a0aac1dd04c1) (w 0xbbc31540cf819e 0x98624e860a83bb 0xa181c2e90b35 0x76c10e40d381a6)) (q (w 0x8760e685d083b7 0x62187c1cd02e5 0xba4048401985ea 0xbd617182bc85d3) (w 0xa1bac38f0c81 0xf4400040dd81ba 0xf4e1e9800087a3 0x362000c3cd0001)))) (q (q (q (w 0xff41d240d987ae 0xf361fd83f2874b 0x21ebc3fb07b9 0xfe41f3400187f2) (w 0xf461f883d087bb 0xf4a0f4c3f103d1 0x34400143d387c6 0x37e06f800281a3)) (q (w 0xa06bc0d70005 0x115400143e388fe 0xfc6248800287cf 0xa1f9c4990005) (w 0x10e400143f9892e 0xe201800287f7 0x33a074c48101d1 0x123a067c30d03be))) (q (q (w 0x79c18341df89f6 0xc2e188830a860f 0xf8a06bc1e701ad 0x13ec07441d983b2) (w 0xc3622f83e681d3 0xfca1f1c4fd07e1 0x14041fc43e78a06 0xfce22183fa87e3)) (q (w 0x190a001c40d0005 0x72418143f985e6 0xfee17386288607 0x621f4c2ef07d1) (w 0xbcc1ba40198162 0xff61bf862e86eb 0xf1a201c4870b4d 0x86c15d440d873e))))))) (q (q (q (q (q (q (w 0x10e610d82c08577 0xdba035c06b07f1 0xc3a13dc36b04f6 0xd3420644558092) (w 0x11fe03a81aa881b 0x252240c383078d 0x1b415e44878092 0x12461a383c6891f)) (q (w 0x189a24bc03b0539 0x6442d844998736 0x13ee1cc83c6893b 0xb122c0c39d078d) (w 0x18c1fc459b80c6 0x174612e829a8b4f 0x7ca305c04d0535 0xa5a313c2dd05be))) (q (q (w 0x13414e462984de 0x18be18283348c57 0x19061bb826506d1 0xb52251c4a305f9) (w 0xa5a16ac3dd07de 0x83c19043dd83fa 0xea41b4420f864a 0x190e12682fc87df)) (q (w 0x18b232fc0790355 0x18b6182862f045e 0x6bc0d6816702c1 0xde40ad836a82c3) (w 0x7c40fe862882b7 0x18a612682fa86f3 0x6040bf816502c5 0xa74009865a8c5f)))) (q (q (q (w 0x9dc114465b8146 0x9742cd83f88453 0x9fc11a85608b37 0x18ce11086328ac3) (w 0xc7a11ac23503e5 0x87c0f9466183fe 0x46e093811a8cc7 0xaf2093c1f105c1)) (q (w 0x87c2b542bd8ba2 0x174610f82428ad7 0x15fa332c04903b9 0xa2a333c31f042a) (w 0x15c4315466984be 0x19ae2d481aa8c57 0xafa2adc1f90ab5 0xbfc18d466d85a6))) (q (q (w 0xc6e1cf84c085ff 0x1682322c645058d 0x1312337c59f03fe 0xa8417e46718322) (w 0x6ba339c2e70536 0xc1419d46758232 0x19e60a281d48cef 0x160233dc2d30c99)) (q (w 0x87c2b64581870a 0x15b603d82ca843f 0x59e0d68167035d 0x130a33ec0790359) (w 0xda233fc4c10686 0x6b2140c28104ee 0xc1414046818232 0x4a407d813c8503))))) (q (q (q (q (w 0x4ec08e813c81f7 0x4a60788320823b 0x892116c22d02bd 0x89619d83370462) (w 0x19a2341c0f1026d 0x86c15f4669870e 0x1a1e16b82c48d0b 0x6dc1e2818903a5)) (q (w 0xb1c13c82348d13 0x352105c20b0596 0x8d61b7836902d2 0x185c116c22d048d) (w 0x91c114829c8d17 0xa6c10682028453 0x9a41b7468d853e 0xda40b4836e8d1f))) (q (q (w 0x3541b7416984d2 0x5fa0b4c26902d2 0x1442db469181ea 0x34c068813c8d27) (w 0x7840f186168d2b 0x1a5c01586948d2f 0x1a6e14186050d33 0xc7c192810301ed)) (q (w 0x1a7605f842e81ef 0x46e19d811b0669 0x170a34fc16907cd 0xc92350c28300a2) (w 0x50c00146a383fe 0x50e14180270c1a 0x16fc23e80bf0312 0x1a8630286a10b72)))) (q (q (q (w 0xa0c35085c5083d 0x50c0c582608b8b 0x9c00185bf0182 0x18142dc847d0506) (w 0x17162e285c30bd6 0x1a862e280a10505 0x82e124820b0489 0x11ec05b868908f9)) (q (w 0x27c31d807b07e6 0x144026841f0b72 0x7840f182488c77 0x1a8431d85c28d13) (w 0x17142df83db0506 0x17160ff80f68b87 0xcea31dc1b708f9 0x18ec0d046a18446))) (q (q (w 0xf9c0a983b9078a 0x11ec2f585b902d2 0x1ec03b83f301ae 0x170c04b83db00c6) (w 0xf5c06c40978506 0xf5e0a2865c8773 0xa0c04b85ab0b71 0xf9c0a983be8c77)) (q (w 0x16a40d7816908f6 0x35c1ed860901a6 0x16ac34d803b08ea 0x28c31d8283012e) (w 0x15020b4c0970506 0xefe18883130cc2 0xf8c0ff80d701ed 0xa0c0b4869b0b56)))))) (q (q (q (q (q (w 0x8a43184097812e 0x160a0b4c1ff0202 0xc72114c2770522 0x25c30243db81da) (w 0x18ee0fe829c812f 0x50a32ec1450261 0x17ac13085b90316 0x18142e18099014a)) (q (w 0x25e23e8283012e 0xb1a04cc6a10925 0x16da0a1c07705b6 0x5ea04bc2e5012e) (w 0x25c2df42838b52 0xb960768538812f 0x99e0f982670d0d 0xcea2e1c0410be5))) (q (q (w 0x12f2118c3370462 0xe3c14542e585ca 0x2c420545f38092 0x116a302c4e508b6) (w 0x19b2343c4df0046 0x6ba336c3c50776 0x34409b469b80f6 0xbd612f82f48d43)) (q (w 0x11f2336c21b0cd9 0x1a9e18686a5838e 0x1382100c20f0401 0xc82354c4e903ee) (w 0x93c2d246ab860a 0x1ab61dd82f48b4b 0x6b21a0c341066d 0x16fa357c113024a)))) (q (q (q (w 0x17ac05285b70b4a 0x21c1308003013a 0xf1405180250c1a 0x169623e81c50d4e) (w 0xf0c32d83c50945 0x129c12780a5078a 0x31c202860d0942 0x1a9c04e805b013a)) (q (w 0x28c2d2847d038a 0x11f40e185b90d4e 0x16c02585b880b7 0x16e23e81c30d4e) (w 0x28e12782550a25 0xfcc23d866d0bb1 0x93e0318493010e 0x136426a85fd0811))) (q (q (w 0x6a40e083c309b6 0x52c0bc80f50b7e 0x4e409e8125027e 0x93a092c5dd08fa) (w 0x11ec0f180750676 0xac0e080d701ba 0x16c23e81250b7e 0x71423a405b8d4e)) (q (w 0x16e02d812588fa 0x14720bcc2d30d59 0x6540c9805b01d2 0x16e35385dd0096) (w 0x11ea127c0e901a5 0x11d21e1c47d0382 0x71412783c30226 0x17740ca819308fa))))) (q (q (q (q (w 0x1442f5405b80b6 0x14d4155842e832b 0x10260128002880b 0x1772250c0510bb9) (w 0x128625084a38bd6 0x89e1658615044d 0x12da28ec60901a5 0x46411245a583ee)) (q (w 0x17f608c833a844b 0xd6a1afc34906bd 0x19f232dc353028a 0xe8c247466d837e) (w 0x19f604b864a891f 0x15be10a820d0add 0x982356c12b01ed 0x10b2358c41f054e))) (q (q (w 0x1ac4293851b0556 0x1ac62f585b68a37 0x11f20b1c16302f5 0x57c2b1417b8382) (w 0xeec21c415f83de 0x89427f41c1878a 0x1894281825f0382 0x79434b84f30b72)) (q (w 0x34406b85b70386 0x1ec2ec847d0946 0x30423341c180c6 0x12da200c5a30802) (w 0x2f40ea44398046 0x79c18544a3836e 0x168e0f280d08617 0x17ca200c4010c09)))) (q (q (q (w 0xbac33445f385e6 0xbbe17785988c0b 0x188a179c2f3090d 0x70c1eb44878776) (w 0x16660e2865c87af 0xb02114c1e50451 0x71409842eb85d6 0x19760e285888c47)) (q (w 0x16a2334c2e305f1 0x72417746b381d2 0xbbe0e682f28393 0x19ea179c2e70c51) (w 0xb9c321462985c6 0x1ad61a485988cf7 0x1242198c34d0661 0xbb420642e785ce))) (q (q (w 0x124605f8658881b 0x127232cc02b0d15 0x88c105449d86fe 0x80e101829c8417) (w 0x57e32c815f0409 0xcb205bc0b70881 0x16c2102c321041e 0xf0432346598782)) (q (w 0x8cc00843c5878a 0x8ce025809c8023 0x1422323c0d10505 0xbaa128c41304a2) (w 0x3a434a42eb84be 0x1ade1fe84e48d17 0x5f2100c2010649 0xa9c1e246b9809e)))))))) (q (q (q (q (q (q (q (w 0x3a607480d0878b 0xb1a35dc30106c9 0x2f417d46bd80f2 0x1b060ae81a88d7f) (w 0xa7c2ed820d0c21 0x7dc23046118536 0x1b1608482828d87 0x152a0dec1bd0355)) (q (w 0x14a2363c353069e 0x12b2364c5090436 0x86c1f444ad873a 0x12401e842c8d97) (w 0x3b41c6831c885b 0x16fc169848a863b 0x1cc21b46cd87e6 0xfc25c46cf80da))) (q (q (w 0x1542216c42d0846 0xf1a368c4c501da 0x184416246d3812e 0x5d2308c2690c2a) (w 0x5ec0d041758092 0x45e08b83408343 0x12321a0c0ed0b85 0x15d2246c3550046)) (q (w 0x73c1864615802e 0x1b5e082814e8dab 0x1b660fb83510481 0x74236dc3a3057d) (w 0x63e1e081b3031e 0x19aa0e8c0130391 0x3406546dd80ea 0x32e07a8282801b)))) (q (q (q (w 0x36097800d0265 0x16d407a86c50409 0x18941bb826a825f 0xec30c41338c72) (w 0xdde10c83fa8507 0xce22dac17b078d 0x9ec13546c58442 0x11c1e446df86de)) (q (w 0x15ce0bd85728dc3 0x12b2088c2730221 0xe84290427382f6 0xd761a3835c895b) (w 0x1b82290c3a10b69 0x4441b246e18086 0xf341fb80cf06c6 0x118a067c0d907aa))) (q (q (w 0xec0ee4111885a 0xd960bd858086c7 0x194a1e6c37d0a49 0x8c0e443d58212) (w 0x16542f6854a87ef 0x16060c581d28a4b 0x1562329c18b0879 0x242371c381070e)) (q (w 0x1152372c2f9050e 0x1ba60a886e7871e 0xbba375c3430a65 0xd0c28946ed8026) (w 0x93420b46ef869a 0x12fa051c0a3081e 0x4e2378c38f0716 0x10e422b414b8296))))) (q (q (q (q (w 0x17dc33884228873 0x17dc0c684268ce3 0x10b4020841c831b 0x71421046f3850a) (w 0x3bc09d4421884e 0x78c33140ef829a 0xe6c1f3414d866a 0x11560c584548cc7)) (q (w 0xf1a2c4c18b0b11 0xe7c29d46e58dca 0x141c1cf85108deb 0xd541a485128def) (w 0x13ee27d84928df3 0x129e27281c5094d 0x11ba37dc1c508f9 0x93c0d746fd881a))) (q (q (w 0x6e40e946ff8d66 0x1cc1d186e48373 0xf6e0fb83da8dcb 0x1142079c0f302c5) (w 0xfe20b1c43d0706 0x12425d443d8166 0x43431147018a32 0x79c0f0831e8c47)) (q (w 0xbe415c84868e07 0x4b609681d68e0b 0x1c1e245849907cd 0x12322fcc5f90aa9) (w 0xdf428a416f82de 0x64c0ac86b8891b 0x11561c0845482b3 0x14fa28ac5a70355)))) (q (q (q (w 0xfac29c46b98902 0x2f406083fe8e13 0x1b8c1e6852687ff 0x62c1518396879b) (w 0x154c1cf85328a4f 0x194e32984508e17 0x1c3625b818b0a2d 0x1bc428f838d0971)) (q (w 0xb4e16982f28973 0x147e239837f08d9 0x1aea387c0bd0889 0xcfc0a646bb870e) (w 0x2a4220414d83e6 0x68e08781a28e23 0xf9a091c123049d 0x12fa127c5b90712))) (q (q (w 0x124a389c389070a 0x1c5e23d87158742 0x144238cc5a1078d 0x12ea38dc4cb0742) (w 0x155238ec5350706 0x116238fc4db0742 0x14d2390c46f0742 0x1b7a391c555073e)) (q (w 0xe8426046b38d66 0x8c22c46df8962 0xe8c23247258996 0x120428b472788b2) (w 0xe0c26d4729896e 0xfe4233472b8962 0x10cc05f84ec8e5b 0x2cc05684268e5f)))))) (q (q (q (q (q (w 0x2cc05f841c8e63 0x10bc1d18424883b 0x130c1c185568e67 0xf1c15287048e6b) (w 0x35c359403f807e 0x1c160fb854c8d67 0x1cde21582ab0a2d 0x136a342c39f0d09)) (q (w 0xf3a39cc4250556 0xbcc29943cf8702 0x1cdc12685688e77 0x14622b4c2f905f6) (w 0x155a28cc5350702 0x46a39ec5230702 0xe8426c473f8446 0xdfc26d47418aa6))) (q (q (w 0x3440bf474389aa 0xdf41bf854e8e8b 0x15661c285588a9f 0xefc33385a30cad) (w 0xefe102831903fe 0x1542071c0e301e5 0xc7a079c54f0ab2 0x123428b43138626)) (q (w 0x12360ff829c863f 0x141a256c4ad0999 0x160a2a7c4cb0746 0x7f424b455983c6) (w 0x15662ac8248892f 0x15022c1c0d30675 0xdfc2aa454186fe 0x1d1e026841e8caf)))) (q (q (q (w 0x1bca3a4c04b083d 0xbc436c46f382da 0xcc61cf833085e3 0xc320bac38f02e9) (w 0xe0c29346d980a2 0x170e1c185c28a4f 0xf6a057c0af0c29 0x72c2c443db86a2)) (q (w 0x68e1cf81a28b13 0x18fa30ac3550261 0xd3c14c42e385c6 0x18fe1cc86ba8533) (w 0xd6a0bac1cd02e9 0xbb434241cd868a 0xd6e1c583da85db 0x128a0d1c17b0345))) (q (q (w 0x2a417143db82f6 0x16dc17a83e68153 0xb8e03185d90d9a 0x11b217ac3cf04c1) (w 0x7941b443cf8d86 0x1a1607a82048947 0x133626682a309a1 0x157c2a683510a25)) (q (w 0x3d42f480ca8abf 0x14e41a885088d77 0x7840f686548d87 0x15ee2bd85388d9b) (w 0x19843518103077d 0xefe1ee81f28207 0x14ba1eec34d0a1d 0x13523a5c4d50746))))) (q (q (q (q (w 0x14e23a6c4d9068a 0xf9a3a7c53d068a 0x13623a8c47b073a 0xa8c29e4753873a) (w 0x136a291c5570a46 0xe8429d44cd899a 0x14fa3abc4d10eab 0xbb23acc53906fe)) (q (w 0x186c00142ed80da 0x7ac0f286cc8eb7 0x155c1a285508d9b 0x1d7e12682f08ebb) (w 0x107c3b0c1910cb9 0x107a3b1c47d07e2 0x116a3b2c47d0322 0x10223b3c731083a))) (q (q (w 0x107a3b4c47d0182 0x1db623e876b817e 0x109626380bf0849 0x3e60ae80f90c31) (w 0x18661f8834507c5 0x29402587690141 0x1dc602786b08edf 0x1dce23e80b30619)) (q (w 0xf8a31ac0250c69 0x1d9620f876507fa 0x1d9402586350eb5 0x16da3b2c1c7061a) (w 0x1db23bac4a10546 0x1dd43b2876f8ede 0x49423e81c7061a 0xe7c27141c787e2)))) (q (q (q (w 0x1dd60df866a8ecb 0x1b723b1c76308e9 0x1d9c20d8429037e 0x11f43b180bd017e) (w 0x10a631181ae8837 0x188e11980c70eb5 0x34c0ae84990a05 0xfcc0df81ad0356)) (q (w 0x16a40d740a98152 0x122c0d6c60901a6 0x2a601d830d0152 0x2a605480f90e0d) (w 0x2a430486070cd5 0x11f40a284a90c46 0x2a620d81c708ea 0xf1c303c1330cc5))) (q (q (w 0x13c2cb80d70916 0xf9c1cd82e28c47 0xb8e2ec80750bd6 0xf1c03f86630b79) (w 0x188c07c80f30336 0xb8e31180f905c6 0xcec009810d0d69 0x21c27d82230796)) (q (w 0x3e42f583e70c86 0xc341bf80910076 0xb8c03d80d707c6 0x11f425480a900c6) (w 0x2a620d81c708ea 0x1ac407cc04f0b6d 0x2a605482a30836 0x8cc21b845f0ee9))))))) (q (q (q (q (q (q (w 0x2cc05e80a50836 0xc32171c47d0152 0x1d41f943cb8096 0x2cc171830d0837) (w 0xfc423e80a9017a 0xf1c1c8835e8153 0xe8c24542e3828a 0x88c249439188f6)) (q (w 0x11ec04386450742 0x5141af824d0722 0x13ee23a83eb0652 0x77c07c86110ea1) (w 0xaac2db8391083e 0xf8c1f584fb0546 0x71c23e80a90952 0xc341e5809c89f7))) (q (q (w 0x29405980bf083e 0x16da1e5c47d09f6 0x13ee15082a30536 0xf8a2f5c71108b5) (w 0x71c254862387d6 0x1d24243830c8c87 0x21a322c0630076 0x18de001841f0c6e)) (q (w 0x1f416d85c90e89 0x64412686450c6e 0x197430d835f0306 0x11d41f181450652) (w 0x186e07c841e8323 0x186c27d82690ea1 0x64415182ab0b6e 0xf2c23e86430722)))) (q (q (q (w 0x1dc1f941918152 0x2cc321830d0722 0xf2c23e8191017a 0x107a054c3f10152) (w 0x71c31141918ee2 0xbf41ab81d6838f 0x71e30c81c68557 0xd5e06b86070915)) (q (w 0xe9c19b41ad835a 0xf9c2d480d306d6 0xe7430483a78926 0x35c23d83910742) (w 0x37c02c81988797 0x1b340c8864701b6 0xf2c0d68059850a 0x131c1d184e28323))) (q (q (w 0x6460c881c6835b 0x121a155c2ab078d 0x18940f280d10506 0x88c043428381ae) (w 0x124c08c867b0676 0xc3414183e70732 0x16dc1ab82a300f6 0x16a2141c0d700c6)) (q (w 0x15dc1b4836b03ca 0x11ec1d0839d07ce 0x71c06b80590506 0x10da02cc0a90322) (w 0x6462f580bd0166 0x71e26f80b308c1 0x6b2141c2db0589 0x1dbc3b943578166))))) (q (q (q (q (w 0x14ca02cc0a900b2 0xfc2054c4d90746 0x80a02cc26100b2 0x1a3413781f104ee) (w 0x9de03982bc83e3 0x152a1e5c6a909bd 0x17242c143dd87ba 0xd2c1a88510886f)) (q (w 0x2f420d434b87ba 0xd5c39343dd88fa 0x106e05e83f286af 0xffc22080bb0815) (w 0x11ac05984e68177 0x7940f0829687ff 0x6040258198852f 0x36c06885a90c8e))) (q (q (w 0xc4c333419981be 0x7ac0f0857e8627 0x110606b81df0332 0x11ae06880d70d45) (w 0x442071c3d501c5 0xa5c23541118de6 0x121e06d820487ab 0x75a273c0d701a2)) (q (w 0x79411a45eb8ce2 0x1a5c08d460783ce 0x188e1c184c08c37 0x12ca240c0970901) (w 0xd1c2a9418d831a 0x1bf423046378dde 0x25c328464388ca 0x145c1bf850e8c8b)))) (q (q (q (w 0x10bc202867c8ca3 0x199e294866389c6 0x12f2101c0510405 0xfa423346a98d72) (w 0x1422358c53b0d92 0x2cc27541c7838e 0x2cc27146b58a76 0x137c060840e8d73)) (q (w 0x30427146c98a12 0x1ae423244118822 0x1ad635a846e8d73 0xbe234ec69d09c5) (w 0x188c2aa46cd812e 0x1b7605982f28c47 0x13aa379c6510b69 0x14a237ec4df069a))) (q (q (w 0x25c2da47078d72 0x1d16365853a8e23 0xefa3a8c38d0da5 0xdfc27443bf890a) (w 0x18dc288475b89e2 0x5ec1e386378dde 0x191432146ef812e 0x1d8e04b82fa8c87)) (q (w 0x119a3b7c3670301 0xdfc2a647458e8a 0x192e325842a8ee3 0xaec237477589be) (w 0x9601286948eef 0x1442d580850141 0x141c1268532810b 0xa6c02882348143)))))) (q (q (q (q (q (w 0x66c2c885b48b57 0x11823bdc0970ef3 0x152a3bec50703ba 0xfdc23a454b8cae) (w 0x178405e81628caf 0xaec311477f8bc6 0x1b4c15d854a8c47 0xb343338097059a)) (q (w 0xbb617684488577 0x1cd40b182d30bc5 0x3d43b7812e82c7 0x1bbc0ca816285a7) (w 0x199e043819b0b22 0x182c02682d308e9 0xf1c21781450e3a 0x14cc0db849107b6))) (q (q (w 0x14d427184470a52 0x66c2c8817b0cce 0x1c42169c0970c6e 0x164416981950efe) (w 0x1c62169c6370336 0x190417081ef0406 0x16440bd82d3060e 0xb4e04b86370336)) (q (w 0x7f431587370c95 0x142428684df0c4e 0xf1e04b82df059a 0xf6e39a82f30bc5) (w 0xb3436981950c45 0xb7c16e83bf04ba 0x25c0bd8637078e 0x7f43158662878f)))) (q (q (q (w 0xf1c29685290c4e 0xb7c0cd8591059a 0x25c37943c785a6 0x8cc01c82ae885f) (w 0x168410181590422 0x30c026829d0da6 0x16440bd842f0576 0x16ac12e82d30c6e)) (q (w 0xe60cd83c7060e 0x172c215804f04ed 0x11840db85b50922 0x142426f8517088a) (w 0x15a2061c09702f6 0x13c15e4159812e 0x58c3a2809702b2 0x1dec367819b0b22))) (q (q (w 0x29c23341598c6e 0x58e0c884e50892 0x66c2c881590185 0x14a2061c1630c6e) (w 0x58c06185070e76 0x152a061c039059a 0x8d20acc51f0d96 0x84612e829b009e)) (q (w 0x66c2c8817b0c85 0x25c31b877884ef 0x1df424b8626855f 0x19143bb42bb8a1a) (w 0x97415d82bd812e 0xb740cd8591077e 0x194215dc2cd05be 0xb3415782bb02b2))))) (q (q (q (q (w 0xefc12e82bc82b3 0xabe16e82df059a 0x1ac413b82110ecd 0x2cc3ac42118336) (w 0xc1c108851f0eb6 0xb340ac81c7055e 0x30c01c819b0b22 0x14cc35c82f28187)) (q (w 0xe406185070a52 0x25c0484039859a 0x30e3b885568123 0x15ca0acc3ad0c59) (w 0x1b0c3844211812e 0x14fc01c817b02b2 0xb8213bc3a3012e 0x18b418282370c82))) (q (q (w 0x9de13b8528846f 0xdaa093c1ef024d 0x39c188831701aa 0xca06ac2030c4e) (w 0x17c04480e10dae 0x17e04b80588067 0x1b4c1d1873b0a9d 0x5642af805f0b42)) (q (w 0xe40cd817b059a 0x15042a4408984ee 0x25c247844881c3 0x138c05e844681cf) (w 0x80c2d0821103df 0x6440ac81270abe 0x64613b80390112 0xc541ff862d01a9)))) (q (q (q (w 0x17c38c40d58c4e 0x9dc0ac855f0746 0x80e04b803902f6 0x17c2d7803300b9) (w 0x1ae40268009004a 0x564101869d0822 0x66c13b819101aa 0x2604480a50072)) (q (w 0x137a012c2ed0a11 0x1dfc17c40338e1e 0x58c17c4039812e 0x14240bd840c80bb) (w 0x19f421540898a76 0x10342a140d589be 0x15c433141598a1a 0x14ea0c8c52d0a52))) (q (q (w 0x113a012c2cd004a 0xcc17384ed017a 0xbe2101c09705f2 0x1132019c0970066) (w 0x13b213bc4eb0c52 0x18c36d42af8b16 0x86c36680a50466 0xcc13b805d012e)) (q (w 0xb3401282030072 0x49c15882a102f6 0x25c1d1800904fe 0xe4c31e81a0804b) (w 0x14e403681b704ba 0x1394224853d01ce 0x1942019c3a30a7e 0x80c01cc0c305ee))))))))) (q (q (q (q (q (q (q (q (w 0xe8c01282370066 0x24150817b059a 0x19342234025812e 0xb3401284e30a52) (w 0x9604b80090542 0x142404280130c29 0x119c05583f68067 0x11d40a2810f0066)) (q (w 0x178c1bf85390646 0x14240bd853b0112 0x15ea019c53f0862 0x85410680330ade) (w 0x139429e86270ae2 0x240bd85370a7e 0x25c1d1802505be 0x1cbc17387748067))) (q (q (w 0x56417c857100bb 0x1cd2036c0970542 0x22604b85cb05ee 0x16604b832300b1) (w 0xb340ca841d05f1 0x21434340c3812e 0x13b410d83fb0026 0x16423a80c309d6)) (q (w 0x854106808901aa 0x9fc15082cd0562 0x384148831280b3 0x1642b88311090a) (w 0x240bd82cd00da 0xcc1d1802505be 0xa8402e82f880b3 0xb9c2a2405d812e)))) (q (q (q (w 0x17602e85710a1a 0xb34158856f0071 0xe604b827f0542 0x15c418a862d01c1) (w 0xcc02c805d0072 0x240bd82cd0746 0xb7c0c8802505be 0x2600482cd004a)) (q (w 0x7840f686550c0d 0x66c00481eb03ca 0x960e286788013 0x24a019c0970d51) (w 0x1d42f84039812e 0x17606981a880b3 0x18c01c406d8b52 0x22609f86a0810b))) (q (q (w 0x24e13c827f0c9d 0x30e2a680ed0985 0x13aa004c00908f5 0x1ca206ac4e3081a) (w 0x38604b86370dee 0x10342a982f30a75 0x2f429d40e7859a 0x39e073840d089a)) (q (w 0x14cc294824d0d7d 0x25c16680e7088e 0x1dfc1ed40d581aa 0x35616680e101aa) (w 0x38622680bd09d5 0x144a06ac5dd01a9 0x75a073c70d0cba 0x2f429e40898112))))) (q (q (q (q (w 0x34c19c410f889e 0x49c04982e1045e 0x24e06a83ad046e 0x1b206ac5890a79) (w 0x24c004806d837e 0x49e18d84ba8127 0x25c26f857508c1 0xea406b863882b3)) (q (w 0xfba004c0930012 0x2600481e703ca 0xafc04b823b05f5 0x25c04a4093812e) (w 0x64604b8288812b 0xa320d0c09705f9 0x25c14741ed812e 0x85604b828a8407))) (q (q (w 0x8fa117c0970581 0x25c1204233812e 0x8ee04b823c846f 0x126211ec0970ae9) (w 0x25c1b2423f812e 0x9de04b85208483 0x2ba13cc0970dc9 0x25c01f40af812e)) (q (w 0x9fe04b83ea807f 0xaaa144c0970af1 0x25c171428b812e 0xa360f384a2812f) (w 0x446216811108ad 0x852020c04103d9 0x7dc10141ed84ba 0x1f603e8608851f)))) (q (q (q (w 0x25210cc2190465 0x1fc37f4291802e 0xaae01e823c80ff 0x5be0a2816f0cb9) (w 0x252158c3c103ad 0x4c11e42bb8026 0xafe01d823c857b 0x682160c24b0341)) (q (w 0xed41de83c1012e 0xb4e1a486d2812f 0x1b4a16ec3550da5 0x71436942df868e) (w 0x84c106862085c3 0xd2436a803e841b 0x84e12f8202807f 0xc92171c11901f5))) (q (q (w 0x6341fe42e781ea 0xe6c36942ed89e2 0xbe610d822e85ef 0x63217dc1530dcd) (w 0x15f427f418d8ce2 0xc4608c808885fb 0x157a18ac70d09bd 0x52a18bc637060a)) (q (w 0xb343664115822a 0x5c60b882b08297 0x222158c2550ec5 0x6c430f40898226) (w 0xc6e1a686d28227 0x1b4a191c34f0da5 0x16a433a433986a6 0x136c0c584c686cb)))))) (q (q (q (q (q (w 0x37406d814e8727 0xea61c086d2829f 0xefe299807309b1 0x1021e3c73109c9) (w 0x9741174041854e 0xf6e15186cc845f 0x16ea098c3b70261 0x4c60118131033a)) (q (w 0x4c20cec6030669 0x19ea098c17b028a 0xb6c35e43eb8546 0xfee1ce847a87df) (w 0x122a1fec2230ac5 0x10361f383ff8736 0x161a15ac2b50465 0x3fe08c813901fe))) (q (q (w 0xedc1dd80850851 0x6fc23f4139828a 0xc76194831c8823 0x6820e7c1cf0129) (w 0x15b4206441d817e 0x10b620686d28853 0xf1a217c4a90da5 0x1d9c21884670156)) (q (w 0x113e37186d2878f 0x1b4a109c1f70425 0x12161a4847f8df6 0x28e05182510a79) (w 0x1b4a128c119066d 0xe8c294433786fa 0x124607a8200891f 0xc320e1c1c308f9)))) (q (q (q (w 0x1a9404381250d32 0x126615181a0892f 0x128e0ae83ab06d5 0x34c06b81e50c49) (w 0x128a28fc6c10a1b 0x102a251c51f01ae 0xeec2fd42918522 0x147e01181388817)) (q (w 0xf9c290c3990925 0x14de1dd85808a5b 0x122a2a0c4a30a59 0x13aa2a1c493073e) (w 0x13322a2c4c70742 0x15262db82a30eaa 0x1a3a2a5c3b50429 0xed41ca455381ae))) (q (q (w 0x15241b8858f0306 0x35c347871f06d6 0x158e2a0852d0b22 0x1c7c1da85490429) (w 0x1a3c256836f04ba 0x1504296859101ae 0x6fc32f44ad8ac6 0x1ec28e81ae8a83)) (q (w 0x1c5c2a081630ac7 0x7bc1cf80e08a83 0x7be37a852881c3 0x104435c839f0d69) (w 0x150438b81ef01c2 0x7be0bd829881c3 0x16b214cc0ab0555 0x70435341c5838a))))) (q (q (q (q (w 0xaae1e284968383 0x57a09ac3530269 0x5ec13c415f8056 0xfe047803e84f3) (w 0x4d20e2c3490389 0x2b401f41358396 0x2b60118474807f 0x17620e5c76509d5)) (q (w 0x72a1e2c493073e 0xeec0d581b10b02 0x1c8c256812701c2 0x152a0d5c3c50ac6) (w 0x6ac38b44118546 0x13dc1cf84fe8357 0x974208875689ff 0x1b7c0d587210092))) (q (q (w 0xa142a44411895a 0x10441b68371072a 0x151429683b50316 0xa1638f84ad0dbe) (w 0xdba1b6c5f30965 0x1506296841181ae 0x13922a2c5ff08ad 0xed410a85498546)) (q (w 0x18c2fa454b8092 0x3842a583bb07f2 0x150412e8261050a 0x12cc070859a8a83) (w 0xf6c272454b895a 0x152c13080e1059a 0x152c256836c8a97 0x16e21b6c2610a92)))) (q (q (q (w 0x16e22a0c4ad0a82 0x12b42a085498316 0xdca1b6c36d04c2 0x7a416a83f50372) (w 0xe5411582750412 0xeec1ed81a1072e 0x3842968361076a 0x11a422e845b0566)) (q (w 0x12b40d5836d0a8a 0xdb423382610546 0xe7c23241e98356 0x6fc28a420988de) (w 0x384035844d0457 0x8242568127050a 0x1ae1cf81ab03d2 0x14ac24481b902ad))) (q (q (w 0x14b41b0819b0316 0x62c1da830f0776 0x6f403f41578092 0x3f40a084750112) (w 0x62c14280e10776 0x49c0d582610396 0x7a403584f7095a 0xeec0dd81d280ff)) (q (w 0x102c03f81568113 0xfe403180650112 0x62c14280e10106 0x9840e584ad024e) (w 0x7a403581ab0412 0x1fc115844680ff 0x6ac104828501c2 0x7a403584ad024e))))))) (q (q (q (q (q (q (w 0x1ac2a985b680d7 0xeac02e407f8a5a 0xdbc0f2836b0b22 0x17603f80d70a5a) (w 0x134203fc03b039d 0x41c3414083884a 0x1cc26540898252 0xbe2070c4610a0e)) (q (w 0x1ce433d40fd80e6 0x4a62a28472820f 0x155a0a0c3930961 0x55e26184ed0316) (w 0x116c353812903ad 0x20404541ab828a 0x1c2c2c487228103 0x13b41a284e88373))) (q (q (w 0x6f638285128377 0x73e25f804908d9 0x7a6264839d0a05 0x112427280b90825) (w 0x93426f40b98176 0x16a420840bb89da 0x123c041420984d2 0x20e0d68733017e)) (q (w 0x6442f985a5039d 0x6460c883cf042a 0x135a0e7c52d066d 0x10b210ac4d90686) (w 0x6dc26f422b8dc6 0x183c00441b7888a 0x79c0f1833a8013 0xc44142c11904eb)))) (q (q (q (w 0x2d605a844885ab 0x3ea17cc72d0979 0x15bc0f9430f8056 0x126427041f38502) (w 0xcde2d4805c8503 0x11c21b6c12b085d 0xd7a00bc417002e 0xc9e193835f828a)) (q (w 0xcea1b9c48f09a1 0x88c28e839381ae 0xe56251852d081a 0x29c009813907e1) (w 0x34c18684430d12 0x17642de81a708fa 0xe4c08c8475072a 0x14b420682b30446))) (q (q (w 0x34a09cc19b0946 0xdca0f4c13903d2 0xec417e439580be 0x11ec14685c90742) (w 0x4e40f4839101a6 0x11ec1d0809883d3 0x7a404cc39101ae 0x29c1f941398272)) (q (w 0x7a637c847e814f 0x1d42053c0a708f9 0x25c17042fd868a 0xc840848204872f) (w 0x85c085832c8643 0x85e19485268217 0x5a21cfc38304c1 0x74412343b1804e))))) (q (q (q (q (w 0xf3e0b685a08777 0x14fa0c0c1c10301 0xfce25e84310b86 0xb2a1fac05f0a7d) (w 0x173a042c0850432 0xd1c388416582ca 0x73e0e783e68433 0x1b4a0f7c0ed03dd)) (q (w 0xd0c13b440b8712 0xb3c16883d884ef 0x103634783e687b3 0xf9a1f9c2e507e5) (w 0x1c0c27e436f86de 0x10961fc85b68823 0x42c196810900c1 0x117c01184f280c3))) (q (q (w 0x42e13483e68213 0xf9a134c36b07cd 0xc141f3436986d2 0xdae1b0837a860b) (w 0xf9a185c3610615 0xd84137436786ce 0x99613283e684df 0x9c2136c36104d9)) (q (w 0x5741f3427186c2 0xdee1b084ee82bb 0xc22217c60f07cd 0x18941f3430986c2) (w 0x110e32083e68863 0xde213dc27b07cd 0x156c1f3437986c2 0x111e1b0862e888b)))) (q (q (q (w 0xf9a133c26707cd 0x8d41f344498d82 0x113630e83e6846b 0xf9a22ec61107cd) (w 0x19dc1f3415b82b6 0xf361b083cc88c3 0x3ca127c361049d 0xd8418f40f386c2)) (q (w 0x7c61b081f0863f 0xf9a071c36101c5 0x1acc1f344658c0e 0xa3614683e688df) (w 0x113a244c6ab07cd 0x128c1f3444f86c2 0x10a61b08428891f 0x582251c50d07cd))) (q (q (w 0x8241f3416186c2 0x2600483e68413 0xf9a115c3610455 0x4cc1f341f383e6) (w 0x10b61b0842c8267 0xf9a0e7c361039d 0xeac1344317862e 0x8bc1b7436181ae)) (q (w 0x21c10d83c500c6 0x1a6411284930bb2 0x8be2d480d700f6 0x1b642dc85dd05f9) (w 0xf1404783e303e2 0x35c03d8699044a 0x35c10283f1045e 0x176a0f8c0d101b6)))))) (q (q (q (q (q (w 0xc4c14b422f8136 0x78406b822f01f6 0x1d441f1422f83e2 0x8be0ca822e852f) (w 0x8bc0d3840b06dd 0x124c043834d078a 0x35c03d8699044a 0x16e40e181f103ca)) (q (w 0x70c18d41f1832a 0x89a117c699010e 0xa141b242fd8216 0x7c411784930637) (w 0xeae0e18580845f 0x16e2117c39f045d 0xbf2117c22f032a 0x1a6418d85430a42))) (q (q (w 0x135a0f8c1f1045e 0x1b4a117c4cb069a 0xa8c29a42fd849e 0xd3c23a431b8a52) (w 0xf9e3758530869f 0x1a9a0cbc013032d 0x1dac2df44ad8942 0xa840a544d788fa)) (q (w 0x137e17785b68297 0x13e2270c34f0da5 0x2c400144ef8ee6 0x2fc05a40b18b7e) (w 0x2d405b84e4816b 0x2f422540b5883e 0x16fa05bc53909d2 0xb7c26c40bd8ed2)))) (q (q (q (w 0xcb420840bf8996 0x106c23e432d83d6 0x16fc060847c8823 0x35c100441b8006) (w 0x112e06b812e8403 0x802281c0f50bd2 0x121a100c5870c1a 0x11d42f482010616)) (q (w 0x121e14280d08403 0x804078832d01a1 0x21a078c4750632 0x176417584930436) (w 0xa2a100c52100c6 0x16fa196c18b0546 0x2bc001450d8ee6 0x100411c84970522))) (q (q (w 0x11d2057c03b061a 0x79405782918d2a 0x145611e847c815f 0xec20080af0026) (w 0xe1416940af861a 0x161423a826507e2 0x8e424b82470d2a 0x79423583e30272)) (q (w 0x107c05582bd03be 0x13c186803b08fa 0xce2029c053015e 0xe2c09c8239092e) (w 0xaec34a40ab87c6 0x11d2057c239092e 0x14c07c80af0156 0x14e18681e50076))))) (q (q (q (q (w 0x168c02980d70649 0x2ae05985be80a7 0x14e186847d00a6 0x80a057c0b309d9) (w 0x3742db80db05ea 0x7d412e81e501be 0x14e01d8053052a 0x3e629983450a5d)) (q (w 0x15a132c56709e1 0x35c1d3405780a6 0x1b4a15dc32f03ca 0xffc11c84970c32) (w 0x14c0f2846b049e 0xe4a15dc0570576 0xaec11182d381a6 0x149436942bb83ca))) (q (q (w 0x1c4c2908239092e 0xaec18585a30d46 0xbd602b810b00a6 0xa5a192c1e508d5) (w 0x8e424b85b90a4a 0xaec17a854300a6 0x1a52029c057064a 0xae029802b03ca)) (q (w 0x107202bc69300a5 0x1d2423e85bf054a 0x92c02bc05700a6 0xc40628010852f) (w 0x91c122800b005e 0x15c12a8003004e 0x37406d83f1029e 0x79401582970b7e)))) (q (q (q (w 0x11d2001c0530096 0x1d1c34c85b907ae 0x14c00183f108fa 0x11ba005c00300aa) (w 0x9c406e80db01be 0x2c02681e50446 0x174270401180a6 0x16e42d48493071e)) (q (w 0x1342db80110d32 0x79411c84970016 0x1b4a005c00300a6 0xc07b40118132) (w 0xa5410185b68057 0x167412e803b03ea 0xbe00182950b6e 0xbc30b80d70055))) (q (q (w 0x11ea015c0530016 0xcec0d7849303de 0x16a412480130136 0x16e40f280d301ae) (w 0x11d401583e30006 0x14c005802f0c2e 0x16fc1ee81ae8017 0x2c1a980110057)) (q (w 0x11d40f280d30b52 0x8e424b80530d32 0xae01580988023 0xbe138827b04d5) (w 0x12ac36940318d36 0xbe06b802e8097 0xc4017873f0095 0x2c11c84970056)))))))) (q (q (q (q (q (q (q (w 0x17140f280d30b52 0x14c34c801107c6 0xf8a005c00301ae 0xe3c1c685b70b8a) (w 0x14c34c80d70016 0x1562001c0030b72 0x2e0ef8293055a 0x15c2008c3fb0da5)) (q (w 0x77c16b402b83be 0xc60ef857e805f 0x189a025c1df0ac1 0x77c0b4405383be) (w 0x15e0ef826680ab 0x8a204cc1df0585 0x77c22e409b83be 0x36e0ef814c818b))) (q (q (w 0x7ca06ec1df0415 0x77c1d840f783be 0xd0c3ab86d2829b 0x53e268817b0a76) (w 0x5a63ab871109a1 0x17120a7c14f0a79 0x834222417b860a 0x77e08582230132)) (q (w 0x45c04480e90409 0x1a7c182811902b6 0x12c2e04089860a 0x1c401c404b87aa) (w 0xf9423d4071803a 0x3a6009839d07fe 0x2b208bc4fb0cf5 0x4c043830d0d2a)))) (q (q (q (w 0x14841ff81e30446 0xa1434a415b81d2 0x21c344858283df 0x11d406b830d0046) (w 0x3a41fd815b03de 0x2b2074c0130a42 0xc3406880870b0e 0xffc16982230026)) (q (w 0x8c04340ad8a42 0x117c1428689093e 0x2b60098521015a 0x176430480d302c1) (w 0xe6c1ff80ad00a2 0x1b12028c3fb01d2 0x2b629083ff067e 0x3fc35781670d15))) (q (q (w 0x110c2e340e98232 0x10ba07fc33f0666 0xffc17e415b8446 0x7be06082b082cf) (w 0x7d40ff83750b6d 0x7d62ed833683e7 0x176c2e380f70c75 0x80c06982308407)) (q (w 0x80e18285db0886 0xb0429e41f583ea 0x7fc150802b0ba2 0x12421985b7091a) (w 0x130c280803b007a 0x1b4c255812d012a 0x2561b681570256 0x1812096c2b90d99))))) (q (q (q (q (w 0x1aec09242058092 0x7c60f884748417 0x89c31f825f09ed 0x5440ae84930382) (w 0x79427a84fd050a 0x8e4323817f02fa 0x494256820b092e 0xaac1f1417d8786)) (q (w 0x82c13086930e92 0x5f6353817d0076 0x35c2ec82130265 0x128424b83c10076) (w 0x5fe35383c300f6 0x1a9c1e182390401 0x8e41848225092e 0xc6435383c300f6))) (q (q (w 0x5740c041c1892e 0x5fe1e1817f0382 0x12bc1f882a70939 0x5f402d842108fa) (w 0x129a0bfc17f0df6 0x1bec252843b02f2 0xf0c03a807b00c6 0x12441f141798d4e)) (q (w 0x128424b823901ae 0x5e60bf81790d4e 0x12840bc80d70265 0x16dc35383c300f6) (w 0x16da099c6a70942 0xf0a0bcc6a70942 0xcc4245417f8946 0xf8c0f28301044e)))) (q (q (q (w 0x125c11c80d30926 0x1bec078810d0266 0xf0c08c86a70942 0x60c32c40f182fe) (w 0x5e60bc82a702fa 0x1412078c0f10249 0x35c24883e302f2 0x6bc1f885a9083e)) (q (w 0x1a9c25084970472 0xf0c078817d00b6 0x70c2dc81250266 0x1bf4078c6d300b7) (w 0x4ce1a580f0824b 0xfe4009806301d1 0x16c0b940e985de 0x1740ae874082e7))) (q (q (w 0x8b408041798a42 0x5f6059853c8203 0x11c20bfc05b089d 0x1bb406e40af815e) (w 0x2be057853c81bb 0xd020c0c52501e1 0x16c11541c180b6 0x11d400b80388387)) (q (w 0x5ca00bc05b08e2 0xe2426c820182a6 0x130c21e84ec8417 0x24602d8090841b) (w 0x7520ebc05b03ad 0x16c01c41d580b6 0x74e02d81d28073 0x620bbc05b02ed)))))) (q (q (q (q (q (w 0x16c174401980b6 0x60ec80008427 0xf4a113c1d907a1 0x7641e4422983b2) (w 0x8b602d823e8457 0x32118c05b0b85 0x764370400d80b6 0x91602d827e847f)) (q (w 0x17aa123c05b0515 0x16c1d4425580b6 0x99e02d82f684bf 0xa22135c05b0621) (w 0x16c16a427180b6 0xa2602d848084ff 0xc8a019c05b0065 0x16c216428b80b6))) (q (q (w 0x21602d80848527 0xb7214ac05b05bd 0x7641ec429780b6 0xa9602d83f283b3) (w 0xbf20e7c05b039d 0x16c19642a780b6 0x2fe02d80be8557 0x102a008c05b0021)) (q (w 0x16c03842b180b6 0x59e02d816680e3 0x25215cc05b06d9 0x18dc078405b80b6) (w 0xaee01d8090812b 0x1dca160c15102e5 0xe0402042c387ba 0xb4e1c0858c8083)))) (q (q (q (w 0xc720e0c37f0381 0x1bc40c842d5868a 0x8de1a382368323 0x3c2155c3810555) (w 0x5fc2db42d7869a 0xb761a180f082ff 0x1b1c16fc52101e1 0x130c13b84b085d3)) (q (w 0x35c21b42778982 0xb1608582c485eb 0x84a17bc0630071 0x4c01c42fd80c6) (w 0xc462cb80f08603 0x5da18ec35101e1 0x17b407843238076 0xf410543258712))) (q (q (w 0x1542db41898312 0x82c1fc832d8076 0xc942a64331877e 0xc940818094864b) (w 0x16dc3a9830b0712 0xbd2192c3bf07f2 0x78401843338446 0xd1c1f8403183d6)) (q (w 0xc1411a41eb810e 0xce61a483f0846b 0xd0626380b308b1 0x176a08dc11b023d) (w 0x35c018411f8646 0x212191c0d30063 0x10a4078436d849a 0xd4c0f181e50212))))) (q (q (q (q (w 0x11d409a838508ea 0xe16009824886eb 0x4342dc8375026a 0x11d419183e303c2) (w 0x35c06981e30236 0xdd602f85be826b 0x137209ac323026a 0x3b408683f1038a)) (q (w 0x78c08d84a30b72 0xf8c09a80d701a6 0x1412086c4750646 0xb6c03e411b86fe) (w 0x84427b807d8b92 0x1a5c19183e30236 0xe2e23d810d01a6 0x17427f81a70595))) (q (q (w 0xe2c142811b01e2 0xc8c1f181e303ca 0x186408680d309e6 0xf8c18e838b8646) (w 0xa1427f431d8646 0x43418e838d8722 0x1804169438f81a6 0x46c1f142d386e2)) (q (w 0x34c191831d06e3 0xcf41ac83f0863b 0xd4438b857d0a0a 0x15b41b885bf01e2) (w 0xd4406981e303ca 0x1f419183e30716 0xb4c2db435181a6 0x16fc164800906d2)))) (q (q (q (w 0x128c0d385b90a0a 0x124c18e839900ba 0x79406b8351050a 0x8e408680d303c6) (w 0x34c08d838f0716 0x14ca004c32307c6 0x1a42086c507068e 0x54c10e416582ca)) (q (w 0x8fe11f81d8843b 0x762010c0210a29 0x8cc00382070456 0x1c403782b70476) (w 0xde01b85c6800f 0x3c2037c48508e9 0x150c0784071873e 0x15400583d4840f))) (q (q (w 0x2c6058845e8017 0x3c20fec1fd0b8d 0x30429c423b8e86 0x1342060c4e9082a) (w 0x41409142b78682 0xdca082c13b027a 0x10442df412386ae 0x1c42dc413b80ee)) (q (w 0x4f615083d480e3 0x1c42164c04d0ed9 0xf3c23d847506a6 0x16e40a6869907c6) (w 0x1c20a6c2c9032a 0x18d423a808706aa 0xb243b6814d032a 0x8b2038c41b0b7e))))))) (q (q (q (q (q (q (w 0x1c4286414d868e 0xb26014847480e3 0xb12169c295038d 0x2d403b83fb05b6) (w 0x1de03883c70106 0x1c41c8813b0189 0x1c41fd8077009a 0xb0c04e40718a1a)) (q (w 0x29405a804d0b7e 0x135a026c0710a1a 0x1c4286804d00b2 0xfec34f8390809b) (w 0x26c14f405981ae 0x7440054071853a 0x20e29082b080ef 0xc3204dc0e908e9))) (q (q (w 0x9ac23a409d841a 0x4ee374805c81d3 0x16da106c27f08e9 0x17f423a41c38386) (w 0xa8c1a1855484d7 0x38c342427f8a46 0x174c332831a81c7 0xf9c078431b8b6e)) (q (w 0x130c1a284be863b 0xd0610a80f08647 0x16e21a8c1050d21 0xa1c0d043558092) (w 0x3d40b28350850f 0x8b611684da82cb 0x16da0bfc04d02fd 0xd4601d80490406)))) (q (q (q (w 0xd6603983578122 0x59209ec13d0b6d 0xf421a436386c6 0x14fc28282130056) (w 0xbe615182f886d3 0xb9a196c0130659 0x7fc1dd437181ae 0xdc60ff8370871f)) (q (w 0x13621c9c28b09d5 0x133c26584db029a 0xe5e37c83968733 0x38a1d3c5030cad) (w 0xc7c03783a981ae 0xa5218fc3a70a26 0x3d422343a786fa 0x101423a85b7009e))) (q (q (w 0x93433d83970932 0x141c29a85330a52 0xffc1cc831f07fe 0x2fe12780be863f) (w 0x86612782190aad 0xa6c137827d0101 0x5ac1b540818192 0xcfc00783b3011a)) (q (w 0x324040802b055a 0x24c1668019082e 0xabc01d85b701e2 0x82c1fc84330362) (w 0x55c0c48273064a 0x93c04785010986 0x8640a683ff00e6 0x5411f400f87fe))))) (q (q (q (q (w 0x204207803903de 0xaa401d837900a6 0x6c40db85b70542 0xaac12381730856) (w 0xc540a9821d04e6 0x142c2418517096e 0x23c007851309e6 0xc7c05f8073049e)) (q (w 0xa5429e400f87fe 0x93c1ff800f0a12 0x434078400f863e 0xc7c127800f002b) (w 0xf54266400f87fe 0x60c06540198542 0xd2423a8019048e 0x136426484d1045a))) (q (q (w 0xffc26784db06fa 0xc0412d4081801e 0x24e06b8102811b 0x11d205fc00f079a) (w 0x155c10883490752 0x23c1d480168193 0xa41b1401780e6 0x1140ed82ea829b)) (q (w 0x181400d801f05a2 0x16dc29181c90cd2 0x53423a834f0126 0x14f424a8211002e) (w 0x5e1ff80730472 0xa8415183d50b6d 0x75c0a48413048e 0x7c0c186ba803f)))) (q (q (q (w 0x3bc06f868a803f 0xc2c00f8029022a 0x11d407a80e30bd2 0x32400b82930692) (w 0x2fc040800f07fe 0x74419840178916 0x3c26184d902ae 0x91c268401f802e)) (q (w 0xa8410880818282 0x3c1ff81c307aa 0x24e00f8017049e 0x33a040c0190101) (w 0xcb401c40bf82a6 0x2fc0c383f902e6 0x5240ea81b50366 0x2fe0a980730632))) (q (q (w 0x13142db831b0409 0x3241b483d48193 0x2fc20c80290ad6 0x151c24d84c50aaa) (w 0x24c1a484750686 0x93c00f808100e6 0x2fe1ff800f002e 0xaac064c13d048d)) (q (w 0x75a067c4070826 0x152406780df8292 0xec10040cf849e 0x12f2077c0550b72) (w 0x16dc17c8205048e 0x33c014854901de 0x11d40408073017e 0x23c00f80930692)))))) (q (q (q (q (q (w 0x5c127800f07fe 0xaac0c580c8803f 0x14d429985290976 0x93c00783ff003e) (w 0x5e0be800f802e 0xf341ff808f05a5 0x5e00b800f009a 0xa406581930209)) (q (w 0x5fc1a4847501ea 0x23c20084ef078e 0xbea00fc0b30a7a 0xadc00f85b90baa) (w 0x2cc2db83ff011e 0x3e00b800f009a 0x11f2005c0130015 0xc5c097400f801e))) (q (q (w 0x5e14b847501e2 0x173c1908367022d 0x7e07a84db0d22 0x11d400f804f020d) (w 0x13441ef824d072e 0x7e1da84cb09b6 0x8cc23a801302c9 0x16da049c21b07ee)) (q (w 0x24c2aa8203050e 0x14fc12681dd0076 0x7a049c3bd0a2e 0x16a42e740bf83ba) (w 0xec2ed83f708ea 0x24c1c085b7017e 0x89c1f040bf803e 0x68c0c78035019a)))) (q (q (q (w 0x59423a81450036 0x1401d82030a22 0x120c0e481dd0026 0x24c1c085b7017e) (w 0x1caa00fc16d003e 0x55407e403583ba 0xb3c00e822907da 0x155410d83e90466)) (q (w 0xd41a880470086 0xed41de849b098a 0x172c2f1824d0b3a 0x157414e401d8e56) (w 0x19ec0ee803b0542 0xec10184c10436 0x1cac00e838303ba 0x7c2f185cb0b3e))) (q (q (w 0x7e182812e803b 0x59201ac4050cf5 0xd601a804f057a 0x173c19083670ce5) (w 0x3d401a803b0d22 0x1c74050839708ea 0x141c29a85290a32 0x1b7200ec3b5003a)) (q (w 0x7c23a8725056a 0x134412680170b22 0xd1c00e808f0992 0x5e00e83470422) (w 0x18dc01ac01f08e9 0x13cc2a780f10692 0xd200bc01d002e 0x133c00a85910262))))) (q (q (q (q (w 0x7400b84f70a0e 0xbcc003867a802b 0xa542c883510122 0x11e425884d1049a) (w 0x8441a3800f09a6 0xfc400a801d068e 0x8442654007801e 0x5c1ab8636802f)) (q (w 0x23c00380e1096e 0x3c1f88015003a 0xeac0cf8090800f 0x3c42c88351002f) (w 0x43426785350976 0x3c00e8015000e 0xec038400787e2 0x7fc0e482130026))) (q (q (w 0x13641df873d0a7a 0xe0408185b6802b 0x1c007830504c2 0x94c195835e803b) (w 0x6d40d981d901b2 0x51400d85bb0456 0x16dc23a8279008a 0x4c002805502ca)) (q (w 0x14fc13283030076 0x11ec1de85470936 0x160478007002a 0x7fc0e480130201) (w 0x7400283810b6e 0x16245800708f6 0x5607a85e9003d 0xd0200dc13900de)))) (q (q (q (w 0xaec348401d8272 0x14ec13f82470306 0x3c41b883430b6e 0x74039806f0272) (w 0x4e400783f10036 0x14ca00ec005000e 0x4e4007831d0036 0x1600e8005000e)) (q (w 0x23200dc0290201 0xda4262401d8cde 0xe3c1258257012e 0x178c00e801b08ea) (w 0x167c1ea866f0e6a 0xc4c182871d00e6 0x167c395866f07aa 0x6e0028007001e))) (q (q (w 0x2041a8812d0121 0x12c426c84d10032 0x3c00d8005000e 0x141ac84c28033) (w 0x131200ec019001e 0x64007800506b2 0xa400285488053 0x12f42e982468053)) (q (w 0x1cc1d18357006b 0x6400e81030052 0x14003800f060a 0x6c1a040198036) (w 0x84200ec0190b22 0x10e2aa80298686 0x14ea022c0770ce1 0xa84022824705ba)))))))))) (q (q (q (q (q (q (w 0x19fc108404587aa 0xa429d40478316 0x16dc02380350556 0x1c1f88043008a) (w 0x642c8801b000a 0x5c1554019803a 0xd4429481030b6e 0x14d429984cf060a)) (q (w 0x5c2c8831c802f 0x1400d80190976 0x1623e800f000e 0x1e002808f056d) (w 0x71c29e85d70529 0x5e059804d011e 0x5a00cc0f50239 0x1c1c00280070746))) (q (q (w 0x182003c005011e 0xc14244820f006e 0x175c037401781ee 0x3c02680150a7a) (w 0x1c09c80050166 0x7616e86b48037 0x23c026853d0bae 0x1c09c80050166)) (q (w 0x3ac0ba401b8036 0xd2423a821f002e 0x100429e85d501e2 0x2941e384ef0246) (w 0x2cc007808f02c6 0x6c2dc859f000e 0x1e002804d0b6e 0x2cc047801d0a79)))) (q (q (q (w 0x1c2c8804d0b3e 0x1392003c0050036 0x1c007c08f0ee6 0xe9c26d4005800a) (w 0x1e1fd84d90996 0x9841be829507e1 0x1e0438007073a 0x1c940a283770339)) (q (w 0x5e1a3824d011e 0x7c04484cd0341 0x1364126801708ea 0xc1400284c909a2) (w 0x67c1fc4017800e 0x344107401b8756 0x18cc03e806300ae 0x140478039060a))) (q (q (w 0x1c00a84750046 0x167c0f68234803b 0xc1434f85b70546 0x16dc1aa8261000a) (w 0xc14002801d0d3e 0xafc101401d800e 0x8c09884850bae 0x5629e801508ea)) (q (w 0x1a7c14a801b0b6d 0x14f400a85e3097a 0x1400b801d0a7e 0x1032003c007060a) (w 0x1c04340158b52 0x5e24283f0800f 0x11d4130837d0272 0x16da00ec0070752))))) (q (q (q (q (w 0x79c025401f85f6 0xf6c2db40298206 0xccc11182cd0052 0xbd4014801e806b) (w 0xd426884bd0baa 0x1c111801d04c2 0xe2c230401d800a 0x1c11c8223003a)) (q (w 0x3c2003c47d000a 0x964121401b8036 0x2ac003401d83f6 0x7c0078006803f) (w 0x3e1738474800f 0x155c2fc80230b31 0x38c0e784750a2e 0x148415380070616))) (q (q (w 0x7e0038637000e 0x148400f837b0249 0x73c130401f800e 0x38c2554029800e) (w 0xbec26040358616 0x15541a18556806f 0xdc1a183f08087 0x8542db80430316)) (q (w 0xa401a867f0206 0x7e00f80070616 0x13ac2768343039d 0x7e003801f09e2) (w 0xec0a582fd0589 0xa61ea810b0c62 0x4c392801908e9 0x132c047810b010a)))) (q (q (q (w 0x13641268403045e 0x7c00384cb09a2 0x1f42254019800a 0x1f41044035811e) (w 0xe0404a4037811e 0x1c6c09881788087 0x11d401b85b70086 0x7c0038005006a)) (q (w 0x5a200cc01904c2 0x71c05985d7069a 0x23c00c804d0d6a 0xec0b94019800e) (w 0xa2402e81f502a2 0x100c2328208806b 0x1426584d9049a 0xd201bc019003e))) (q (q (w 0xd62dc83830316 0x16dc2cf801b0b71 0x98400f8037006a 0x6e00386370032) (w 0x18dc00d87570065 0xb5a00dc019000e 0x1ad40e3859f0742 0x6400d804d056e)) (q (w 0x16da00cc007011e 0x6e09c846b04be 0x1c00d844b0955 0x1400c808f00fa) (w 0xb7429e401b84c2 0xd61c185b88067 0x6c01a800704ed 0x4ec078403784c2)))))) (q (q (w 0xaac1f840438316 0x16dc01b8043076e 0xd400c80070052 0x1400f82610036) (w 0x6c01a8007029e 0xe84019400584c2 0x1415b86b50166 0x1c130801b006a)) (w 0x42002c47d011e 0x1430c800501e6 0xf 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787947744971800582),(1,14161666199),(2,15503671327),(3,12483190815),(4,171),(5,1040449725315358735),(6,737845512785097024938428432422),(7,1040455772025577518),(8,102262501171310),(10,1017933926738968690),(11,8188248111),(14,1040445326933696657),(16,355801964828868615),(18,508942496047685664),(20,571994494771501847447356047391),(21,977399330331181209),(23,121510733349058),(24,1892547),(26,12214804599),(28,17594266632206),(31,292188005004832083848032673817),(32,544983388365709337),(38,1761313),(40,118205755318287),(41,121509458231453),(44,118209983725691),(45,4198909435006787090463625127919647),(46,15704932475),(47,15436537953),(53,128654806835287),(54,13020651677),(56,968387732626915470),(62,120409610993822),(63,680069384403935246),(65,128650578870327),(67,1687630),(72,17594266632214),(76,986403780672684226),(77,71031291376486438624559135),(78,6715326473150562754586),(81,13825605713),(83,10469253151),(84,119859250684016),(85,4362346527),(86,112711351361651),(87,10604118049),(88,107212988088353),(90,10470228001),(91,126454307012641),(92,10470162465),(93,113256207884352),(94,96217938911265),(96,126453501706273),(97,1035927977369919527),(98,986406526230118514),(105,1589419),(106,4464544447139758333984),(107,227),(109,8670987644721400709314),(110,4766908537164418741547844027809823),(111,508942495779127313),(114,118761685803158),(115,7600878256385832640544),(116,71031550081268931524673568),(120,8188248174),(121,15436013683),(124,126458467835994),(125,1035927981598785678),(127,71637525750265306158555250),(132,927848736225615887),(133,120410953375858),(135,85769423691809),(136,963870386419859479),(137,851247953900666912),(141,13087203431),(143,7932978218497321877542),(147,1053962171786944566),(148,100066161795102),(153,1053968770467315830),(154,11678343283),(156,13893034107),(161,120410080534685),(171,12214730809),(172,7600770169992560951310),(173,8670956121173276180594),(174,102816619585650),(175,70730646931632093517963423),(176,842273197286178931),(177,10604478497),(179,119858982183022),(183,294663884419202946561789394975),(184,4390617853758443618327),(187,531454995955236886),(189,71032915266509249380204658),(192,128658296488054),(198,12215058489),(200,69520835506141545387188306),(202,14429905055),(203,113812741693455),(204,13020618911),(208,53332220182560),(213,55011954472535414842589214),(214,119859250683968),(220,70730203781850436070662176),(221,15435948096),(222,1035941171509780551),(224,4464575984431777832985),(226,508942495175229478),(229,128657491189824),(230,544997684567400496),(233,35738154893344),(235,35737886392352),(239,8670956121173276508274),(244,113257885909039),(245,1687663),(248,118210050646062),(249,8523328116583991533599),(254,8523364152535621886146),(259,128657491148910),(260,120410953236594),(262,8670811923511693918240),(265,436866758121570326),(267,36574175471427284665638967),(274,8670987648019868377263),(280,544983387358937113),(283,508950743660150798),(285,1035930177064779834),(286,292751570045681678),(288,63229301415995),(290,67078330368103),(295,12214788211),(296,1062978719843836079),(298,819738699427610656),(304,120),(307,64878904459355),(308,134155586650226),(309,1058470170803527726),(310,117661972979827),(312,67078129066087),(314,15772180650),(317,124259109585010),(320,7895751452434283102240),(321,120410617389210),(322,129205704024239),(325,67078129016879),(326,16376160370),(327,4353895519991332724758),(328,13020282926),(332,292764214429425678),(338,8486322012607902048303),(341,302093943761077187263253110816),(343,85769423659067),(344,67077927714871),(348,126452025442351),(352,806209208243904534),(353,102814739865633),(354,990912328974418034),(356,113809185431598),(362,4464621029225151258671),(364,129207314784410),(366,67078129066091),(367,128650780237934),(368,549504033107746863),(369,8671005645374336917646),(370,1035927976296177703),(372,1053968764561678383),(374,55011733111627424404602905),(375,391843406298734606),(376,463918595744325646),(378,129207382008010),(379,85214298890254),(383,8375353294700285845542),(386,129208120270962),(387,15705358563),(388,15436898419),(390,1294366),(391,8486434619096563007647),(392,126458199490670),(401,126456051916854),(403,1049400840953536559),(409,129207382008015),(411,15705063547),(412,909359),(421,128658297176175),(426,100061396852759),(429,3837386685927263756335),(430,508966136890122288),(432,12685033586),(434,1058452577610752154),(438,4442367672172428807261992662589454),(439,124258908258418),(441,119859250684000),(442,1884343),(450,113813011087375),(454,119859855089787),(456,14631256187),(457,1053909390933360687),(458,1035947773546389627),(463,974903),(466,14610375311811408511034),(469,544971293066715168),(476,11031603344631304355874),(482,1053945127813472379),(483,10604445729),(485,1035945575864393792),(487,15436013623),(490,127008090284239),(493,544988887400505376),(497,1884262),(501,4464621025927757422624),(503,120410080764061),(504,112),(506,15436537976),(508,391843406298734618),(510,1058466322848489614),(511,14630740083),(516,96217938911248),(518,1017933926738837618),(525,1179681),(530,963800558974787610),(536,1017928977057505394),(540,7600878300365559554063),(544,15503646879),(548,846779546565165170),(550,986407080079573106),(554,4464503914743112024095),(570,1425454),(571,13020610614),(573,1523770),(574,64),(575,67078129041455),(578,67078129066031),(579,129205167055015),(583,12550856818),(585,1917034),(596,15436464239),(597,15704899695),(604,126458199982199),(623,963800558974787598),(627,1892546),(639,128657491779707),(650,17594266599438),(653,14362542169),(655,3793251339715486237786613404139551),(656,15704481907),(658,15705358447),(659,4464580493531110973495),(667,4538444013425616412704),(673,15705260155),(687,15436726383),(690,126451421356128),(694,986403780672577695),(699,2007146),(702,15839617219),(708,4464621008333423632416),(713,126458199482487),(714,15435948139),(715,15436791927),(719,14362787959),(720,15436529783),(723,698105774689484831),(724,1589427),(728,4464643552723061112888),(729,544997684231733304),(731,1753174),(732,1490998),(735,96),(736,1040449725382910154),(738,8523413693780991590574),(741,113261912449102),(742,117659958960192),(746,12214599737),(751,932341340804694166),(752,12214788160),(754,15436636271),(755,8486340029205837258813),(759,8486340030308973068315),(763,83567246254135),(774,113810124955694),(777,118211594494102),(780,1884271),(781,71032730763036967359168671),(783,553978492321464352),(804,4464621031976145264719),(809,819740898450939932),(813,4464621031976145002543),(814,508942495779250208),(816,1044962122311327951),(821,106665245892762),(822,120409073991837),(832,1058449279075868826),(835,927828388952268815),(838,1035946125889749142),(843,113812541137055),(844,13892968607),(847,8338914727845095194738),(854,1040455772025569327),(859,4464621029224748613657),(867,128658296397871),(868,113259361976353),(872,1035927977906790439),(879,1053944579600900150),(892,13825335343),(896,8043744286519219970071),(902,927841584031473721),(905,126456051982451),(906,15704481851),(911,128655343706232),(913,128657491189880),(915,981886983952359454),(922,12214788208),(927,8670987648569691291822),(933,1035947773545898086),(934,126456320352314),(935,15435948128),(942,15436021871),(943,4169428084752130891790),(944,4464621008332886638617),(949,83569393803297),(953,10603995169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2577880,get4 s2577880 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2577880 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x8ea00cc52505bd 0x914297401b800a 0x1400d80730a6a 0xb6c1628310803f) (w 0xce034806308a2 0xdfc08582830bdd 0xcc07880630b26 0x14047801f0036)) (q (w 0x7e1c8801b800e 0xe9426580210001 0x1a7c183832f02b6 0x10fc033806500be) (w 0x314141803b09a2 0x11e403182b30216 0x13641f584d08003 0x42db81390996))) (q (q (w 0x1c00d801f09b6 0x149c2684021800a 0x8425884d90652 0x136c26a80010b6e) (w 0x6c00f8007000a 0x8600283748003 0x145a019c6530c3d 0x13141118049051e)) (q (w 0xde1da85510e3e 0x1302021c2a30321 0x10e02182230756 0xdc02185370979) (w 0xb1c162825d0b6e 0x8401982db0506 0x41d08069033e 0x23c031801b003e)))) (q (q (q (w 0x3c2000c007000a 0x141fa801b8b42 0xdfc02f8538803f 0x6c00f800501e2) (w 0xe5402c401f800a 0xe8c1ca80910e02 0x4002847b003e 0xac11080988067)) (q (w 0x24401d868c806f 0x242021c2390216 0x10c022c5b706aa 0xcc0108001000a) (w 0xdc2154043800e 0xec01e844d0c26 0x42c2dc81df0122 0xcca01bc08f00fa))) (q (q (w 0x112023c3db059a 0x840008043006e 0x109201bc0070066 0xdc18386df0d3e) (w 0x4019801f0042 0x1d32000c007000a 0x1d3a00fc001000a 0xd142f3402180be)) (q (w 0x14c1d94033855e 0x1c407d81f901fe 0x24401c803b0026 0x74c0d880330aee) (w 0x17942ca84a90abe 0xc8c0c580730a4a 0x16dc155809c8067 0xedc047874f0066))))) (q (q (q (q (w 0x1419180070eba 0x3e400f80730002 0x7e00280010042 0x77c2db80470e9d) (w 0x23c03e855f0a4a 0x7c00280010eba 0x11f4055847d000e 0x61c0a381d68003)) (q (w 0xa7413181fc800b 0x65c0d040078536 0x860f9801f8a2a 0xdba003c02b000d) (w 0x16da001c0030b52 0x2413a402b808e 0x79c0f1861a8067 0x10e009809e806f))) (q (q (w 0xb2022c11908e9 0x4dc23a402d8256 0x13e09584a88097 0x1712029c12b0955) (w 0x1a5c23a40558256 0x166112847480af 0x11d2030c40908e9 0x57c23a40658bbe)) (q (w 0x1a6095873e80cf 0x11d2037c68108e9 0x1a6423a407184a2 0x1de187847480e7) (w 0x11d203ec36508e9 0x2f423a4081850a 0x226095817a810b 0x11d2046c48708e9)))) (q (q (q (w 0x4ac09a408f85c6 0x24e1c684748123 0x1a204ac04d0b6d 0x90422c406985fe) (w 0x8242314097868a 0x9c439385b10546 0x117c1e78471012e 0x4a4236847308ce)) (q (w 0xbd204bc16d0002 0xc241118335075a 0xf3c30c80f08133 0x4204cc09907fe) (w 0x4604c855f079e 0x25a015c1df0055 0xf3c15c407380e6 0x162401580a88133))) (q (q (w 0x25c01b80110132 0x11f406a807308fa 0x16cc05b402b80e6 0x1d2a01bc2230286) (w 0xde0c580370b66 0x2a408782230285 0xf3c15182b9006e 0x1a41b94037812a)) (q (w 0x14f4172856501e2 0x13c01580370a72 0x25c1e7816d00e6 0xa42015c26108fa) (w 0x11f40c580df00c2 0xde1f880970066 0x25c01b80850521 0xa0201bc2610066)))))) (q (q (q (q (q (w 0x2ec07881ad0412 0x157c1e784dd09ca 0xfc432e8036809f 0xac008804f0316) (w 0x13b41e582d48023 0x85c1f8404f89d2 0x13404a804f07c6 0x13e01580370022)) (q (w 0x14f4284856506b5 0x4404a804f0a72 0x4613080370056 0x372015c5a70b6d) (w 0x4201bc3f900c6 0x46008803109ce 0x9b2027c1fb0d59 0xb6c141808b04fa))) (q (q (w 0x124c1cf82dc80c3 0x4438a83f10022 0x3cc0c0401188f6 0x6000830c80d3) (w 0xb2039c38104c1 0xbd401783fd003a 0x9a200ec0330446 0xb614680d70b52)) (q (w 0x442dc81990001 0x13e4220805e805f 0x442dc802f0002 0x832008c19b0003) (w 0xe2017c0010e1a 0x18c2db808b80a2 0x130c23881610136 0x83204bc001008a)))) (q (q (q (w 0x40b186490baa 0x3c404b802f04c2 0x1c419e833b0446 0xc2433681630b42) (w 0xbe000847d008a 0x154404bc18b0419 0x19b40b1802f097e 0xbe000847d008a)) (q (w 0x411180d704d5 0x404b85b88133 0x82404d85b6812f 0x404b84c508e6) (w 0x11f4022866d02c6 0xfc2017c001005e 0xc24038833d039a 0x9341ae40978002))) (q (q (w 0x4fc04b85390a1e 0xcf4025822304c2 0xc24038808d0676 0x12e00083f1008a) (w 0x12c224815d06c1 0x157c0008045005e 0x1f4000402f8132 0x6638980188097)) (q (w 0x2022c0450001 0x1ec000407980f2 0x1f60d3800080f7 0x2046c1a50001) (w 0x6a4000407580ea 0x2660df8000812f 0x204dc1af0001 0x10c4000409d82ba))))) (q (q (q (q (w 0x16602c80008143 0x2006c0110019 0x1bc00040118cd6 0x1c6038800080df) (w 0x2054c0e90001 0x123c00040ab8ada 0x2de0b080008167 0x205dc3c50001)) (q (w 0x83400040bd8a3e 0x2060408000817f 0x2062c2c30001 0x7c4000406d80da) (w 0x23e04780008193 0x62000c3ef0001 0x16840c04019805e 0x33619b80f08197))) (q (q (w 0xc1c29280150972 0x17200cc019005e 0x1a4067c521013a 0x274206831080d3) (w 0x33c183852500d2 0x1c200cc02f0032 0x32a017c06f075e 0x58a034c0450a86)) (q (w 0x64034406d80da 0x1a42d4809a80d3 0x6ec0c580be80df 0x604130801b0646) (w 0x16a404b401b8b42 0xe4009808e80e3 0x2a422d409b80c6 0x26e037809b0252)))) (q (q (q (w 0x26c038808d00b9 0x1dcc034806f0036 0xc2402c401b8b7e 0x14a43a7826680d3) (w 0x6c079805f0032 0x16606b80588033 0x6600d80190165 0x60200dc07b005d)) (q (w 0x32400d85210b2e 0x23a00dc0190612 0x19c017c0690c1a 0x4cc00c80c90036) (w 0x6c01783ff0b2e 0x19a00dc0190192 0xc032402f8192 0x6c03d804b060e))) (q (q (w 0xd2c18840038032 0x1ec02580c90006 0x1ec02583370032 0x32418840038032) (w 0x11403b80188037 0xbc022c00300b2 0x6a017c0190006 0x64022802f0696)) (q (w 0x2ec08980108037 0x72c09387230316 0x6402280030036 0x4606285be8007) (w 0xc0528085013e 0x11f2001c3750032 0x16a404b81b10756 0x6606982610b72))))))) (q (q (q (q (q (q (w 0xae4001c4e70005 0xbe04880028037 0x2da00dc7130035 0xee4006402f805e) (w 0x264030400d8242 0x11c40d5845a808b 0x22c015802e8097 0xae017801b00c6)) (q (w 0x140e2800d0049 0x11c432e8185028a 0x11b41a980ed08b6 0xc015845308d2) (w 0x11c2624005865e 0x14421c85b7097a 0x115c00d83ff0072 0xbc0318003000a))) (q (q (w 0x16001871305d2 0x3600180530105 0x1304127828b0005 0xac2006c00d0a42) (w 0x12c001401b8692 0xae16c8006804b 0xb62023c1e90005 0x10cc025c00705ee)) (q (w 0xec01e865d07fe 0x2f2028c5150006 0xffc16c80ad00fa 0x16403f800680b3) (w 0xc02881570bee 0x1e1c4804707fe 0x10ac031803b0055 0x1c14c803902b2)))) (q (q (q (w 0xe24012804707fe 0x9426f8005001a 0xf40258426800f 0xac41ff85150076) (w 0x1c00186f9004a 0x9426f8005001a 0x8c0738686800f 0x1e0018025000e)) (q (w 0x741ff801b00b5 0xe24002800d0006 0x16e423e8007004a 0x1e2738374800b) (w 0x1e40224005800a 0x1402680a502c6 0xc24280ae801b 0xffc0028095070e))) (q (q (w 0x9c20d4005801a 0x6e0a28254801b 0x14017807b02cd 0x740cc8004803b) (w 0x27a002c0030672 0x44006c0a5001a 0x8e32e83f0803b 0x634001847d009a)) (q (w 0x6f40208556804f 0xc32e84c30866 0xc27382a50ed6 0x9c2db818d08fa) (w 0x1392013c0050166 0xae21384e905da 0xc00280b30112 0xc1f8801b004e))))) (q (q (q (q (w 0x138a00dc0050166 0x13942e6803f006e 0x116c21384b309da 0x9c05985b70006) (w 0x13c06d402f800a 0x2cc001830504f6 0x30c1184037800a 0xfe26184330aae)) (q (w 0xda020c5b70cba 0x63402040378b52 0x140598003005e 0x6e00d8027006e) (w 0x12cc27481c109e1 0x16dc0c6865d084e 0x139401e801e805f 0x2cc22d84270966))) (q (q (w 0x19741ea82a103fe 0x2cc0c6800307e2 0xaa00fc005004e 0xc32e80050166) (w 0x7c00280b3031a 0x84272401f87e2 0x86059845b0966 0x14c17082c100d5)) (q (w 0x1d84262402b8006 0xac00184230986 0x4442db851b0042 0x7c2cf818d0036) (w 0x6e00280270166 0xc00d802f007d 0x14059801f0b6e 0x1400a401b878e)))) (q (q (q (w 0xd4014853e802b 0x7e00280b30b3e 0x3c40138037066d 0x1405985b9073e) (w 0x9c001803700a6 0x63435b84ec8043 0x13c421380050166 0xa010c02109d2)) (q (w 0x14059818d0046 0x1d405a40218042 0x9c00d8021001a 0xc3688176801b) (w 0x5440bb401b8b42 0x142bb802c8043 0x11fc0014005865e 0x9e17080028047))) (q (q (w 0x332014c1710479 0xae00180530bc2 0x1cd400f816f0b95 0x14c0158337004e) (w 0x72c011401f8006 0x1400180530bc2 0x172c00580288047 0x167c39a816f028a)) (q (w 0x7c01181b9004e 0x140018053001a 0xe4c001400b88ee 0x2c1838014803f) (w 0x8402e4015800a 0xc274801f01da 0x12400d401f8092 0x54422a805d02a2)))))) (q (q (q (q (q (w 0xc36380f100ba 0x542db801f0b42 0x5600585a1000a 0x12fc1228005066d) (w 0xc3638015098a 0x81a00ac00b000a 0x168400280030d8e 0x1c01280150016)) (q (w 0x4c3af400380da 0x31c04f83e3010e 0x442df85b7001a 0x7402684e707e2) (w 0x10a002c0030032 0x1b2405182f100ea 0x7400280c10172 0xc00c80a5012a))) (q (q (w 0xe001819909ce 0x784001400583ca 0x2e0f18002800f 0x1e427c80a706d9) (w 0x2c00180050596 0x460188002801b 0x13d200ac0330005 0x54411b81f7023e)) (q (w 0x28425a836f01da 0xfc427983b50736 0xc27b801109fa 0xa00cc00501ae) (w 0x64078401b8236 0x13cc27c800d049a 0x13f400d81eb07e2 0x13fa006c0030022)))) (q (q (q (w 0x2c00180090676 0x424006400981ae 0x13d2006c00308be 0x84c01d8049053e) (w 0x425a8063014e 0x20404980cf0596 0xc003800509f2 0x7ac07880018016)) (q (w 0x117c00884fd0036 0x1372006c003001a 0x15f419e85050cb6 0x4427e83f109fe) (w 0x14001800d0156 0x6c0f580f10016 0x66001801109fa 0x2ac00c809301e1))) (q (q (w 0x4427e801b001a 0x14005800303d6 0x4603980f0801b 0x18c03c80a70071) (w 0x66002800b0596 0x13fa008c01109e9 0x660018019002a 0x1984125832708f9)) (q (w 0x121400d84fd0b82 0x13d41f8845f0032 0xc00580d7001a 0x18c06283f88033) (w 0x5425a84ff0596 0x2c00280030272 0x117c27c80f1001a 0x6403983f10692))))) (q (q (q (w 0x1c00683850006 0x2407840198016 0x6c002800b0156 0x65402a84fd06a6) (w 0xc006801909ea 0x1cc00b401b81ae 0x6405580090036 0x32002c0050016)) (q (w 0x26002800300ae 0x2c00382490019 0x340038242802f 0x24186400b8016) (w 0x4e00980168033 0x5c00680050591 0x2e125800a801b 0x600c80050001))) (q (q (w 0x1454150803b01c9 0xc05884f90342 0x2400580130032 0xc008800b801a) (w 0xbbc25a40018002 0x13d40008525001e 0x4c00c80b10016 0x35c00280070006)) (w 0x4800d002a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h67 h69 h73 h95 h126 h128 h136
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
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
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577880 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1794 u67 67),Z3897,(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z670 u69 69) u73 73),(R u98 Z2157 98),Z3992,(R (R Z670 u69 69) u73 73)⟩,⟨(R u82 Z998 82),Z2499,(R Z4096 u120 120),(R u82 Z998 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3024 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z318,Z1886,Z3922,Z318⟩,⟨(R (R Z775 u95 95) u111 111),Z2223,Z4022,(R (R Z775 u95 95) u111 111)⟩,⟨(R u18 Z1081 18),(R (R Z2642 u119 119) u123 123),Z4119,(R u18 Z1081 18)⟩,⟨(R Z1470 u157 157),(R u63 Z3139 63),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨Z522,(R Z1983 u167 167),(R Z3946 u96 96),Z522⟩,⟨Z797,(R Z2302 u173 173),Z4045,Z797⟩,⟨Z1187,(R u126 Z2788 126),Z4142,Z1187⟩,⟨(R u63 Z1557 63),(R u63 Z3243 63),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨Z617,Z2088,Z3969,Z617⟩,⟨(R u82 Z906 82),(R Z2377 u112 112),(R Z4068 u96 96),(R u82 Z906 82)⟩,⟨(R Z1285 u73 73),Z2912,(R Z1285 u73 73),(R Z1285 u73 73)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3560,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨Z185,(R u34 Z1811 34),Z3902,Z185⟩,⟨Z715,(R Z2191 u171 171),Z3997,Z715⟩,⟨(R u82 Z1011 82),Z2538,(R Z4105 u112 112),(R u82 Z1011 82)⟩,⟨Z1400,(R u63 Z3031 63),Z1400,Z1400⟩⟩,⟨⟨Z336,(R Z1903 u69 69),Z3927,Z336⟩,⟨Z781,Z2240,Z4028,Z781⟩,⟨(R u82 Z1113 82),Z2652,(R Z4124 u112 112),(R u82 Z1113 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u128 (R u126 Z3215 126) 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z531,(R (R Z2010 u111 111) u119 119),(R Z3952 u112 112),Z531⟩,⟨Z814,(R Z2327 u125 125),Z4052,Z814⟩,⟨Z1202,(R u63 Z2815 63),(R Z4150 u124 124),Z1202⟩,⟨(R u63 Z1569 63),Z3317,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨Z621,Z2102,Z3973,Z621⟩,⟨(R u82 (R Z916 u66 66) 82),(R u63 Z2392 63),(R Z4073 u96 96),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1323 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3639,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R u98 Z1829 98),Z3908,(R (R Z298 u66 66) u69 69)⟩,⟨(R Z747 u143 143),Z2198,Z4006,(R Z747 u143 143)⟩,⟨Z1048,(R u98 (R u82 Z2577 82) 98),Z4109,Z1048⟩,⟨Z1413,Z3079,Z1413,Z1413⟩⟩,⟨⟨Z404,(R u98 Z1937 98),(R Z3931 u112 112),Z404⟩,⟨Z786,(R (R Z2275 u112 112) u124 124),Z4034,Z786⟩,⟨(R Z1153 u151 151),(R Z2726 u181 181),Z4128,(R Z1153 u151 151)⟩,⟨Z1500,(R u126 Z3220 126),Z1500,Z1500⟩⟩,⟨⟨Z557,Z2021,(R Z3959 u124 124),Z557⟩,⟨(R u82 (R u65 Z859 65) 82),Z2331,(R Z4056 u112 112),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1235,(R u63 Z2823 63),(R Z4156 u124 124),Z1235⟩,⟨(R (R Z1628 u64 64) u160 160),Z3325,(R (R Z1628 u64 64) u160 160),(R (R Z1628 u64 64) u160 160)⟩⟩,⟨⟨Z633,(R Z2116 u73 73),(R Z3977 u120 120),Z633⟩,⟨Z950,(R u63 Z2399 63),(R (R Z4077 u96 96) u124 124),Z950⟩,⟨Z1351,Z2965,Z1351,Z1351⟩,⟨(R u98 Z1736 98),Z3756,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨Z309,Z1852,(R Z3916 u124 124),Z309⟩,⟨Z755,(R Z2218 u111 111),Z4012,Z755⟩,⟨Z1064,Z2594,Z4114,Z1064⟩,⟨(R (R Z1446 u96 96) u124 124),(R u63 Z3135 63),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1958,Z3942,(R (R Z510 u66 66) u73 73)⟩,⟨Z791,Z2286,Z4039,Z791⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2750 u119 119) u125 125),(R Z4135 u112 112),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1512,(R u63 Z3239 63),Z1512,Z1512⟩⟩,⟨⟨Z565,Z2044,Z3965,Z565⟩,⟨(R u18 (R Z900 u2 2) 18),(R u126 Z2363 126),(R Z4061 u120 120),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1265,(R (R Z2880 u64 64) u184 184),(R Z4165 u124 124),Z1265⟩,⟨Z1659,Z3493,Z1659,Z1659⟩⟩,⟨⟨Z654,(R u98 Z2148 98),Z3985,Z654⟩,⟨(R Z966 u67 67),(R (R Z2458 u64 64) u176 176),(R Z4086 u112 112),(R Z966 u67 67)⟩,⟨Z1369,(R u126 Z2998 126),Z1369,Z1369⟩,⟨Z1777,Z3854,Z1777,Z1777⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R Z1795 u67 67),Z3899,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨Z671,(R u98 Z2161 98),Z3993,Z671⟩,⟨(R u82 Z1000 82),Z2511,Z4098,(R u82 Z1000 82)⟩,⟨Z1394,(R u63 Z3025 63),Z1394,Z1394⟩⟩,⟨⟨Z320,Z1892,Z3923,Z320⟩,⟨(R (R Z776 u95 95) u111 111),Z2229,Z4023,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R (R Z2645 u119 119) u123 123),(R Z4120 u120 120),(R u82 Z1103 82)⟩,⟨(R Z1473 u157 157),(R u63 Z3140 63),(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨Z524,(R (R Z2005 u111 111) u119 119),Z3948,Z524⟩,⟨Z804,(R (R Z2323 u111 111) u125 125),(R Z4046 u120 120),Z804⟩,⟨Z1190,(R u63 Z2808 63),Z4144,Z1190⟩,⟨(R u63 Z1560 63),(R u63 Z3245 63),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z618,Z2091,Z3970,Z618⟩,⟨(R u82 Z907 82),(R u63 Z2385 63),(R Z4069 u96 96),(R u82 Z907 82)⟩,⟨(R Z1286 u73 73),(R Z2934 u185 185),(R Z1286 u73 73),(R Z1286 u73 73)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3613,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u98 Z1826 98),(R Z3903 u96 96),(R (R Z191 u66 66) u67 67)⟩,⟨Z720,(R Z2193 u171 171),Z3998,Z720⟩,⟨(R u82 Z1012 82),Z2539,Z4106,(R u82 Z1012 82)⟩,⟨Z1401,(R u63 Z3035 63),Z1401,Z1401⟩⟩,⟨⟨Z346,(R u34 Z1916 34),Z3928,Z346⟩,⟨Z783,Z2242,Z4029,Z783⟩,⟨Z1129,Z2666,Z4125,Z1129⟩,⟨(R (R Z1496 u95 95) u125 125),(R u128 (R u126 Z3216 126) 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z544,Z2011,Z3955,Z544⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2328 u111 111) u125 125),Z4053,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1211,(R u63 Z2817 63),Z4153,Z1211⟩,⟨(R u63 Z1571 63),Z3318,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z622,(R Z2112 u73 73),Z3974,Z622⟩,⟨Z917,(R u63 Z2394 63),(R Z4074 u96 96),Z917⟩,⟨(R u82 Z1334 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u98 Z1730 98),Z3670,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩⟩,⟨⟨⟨Z300,(R u98 Z1836 98),(R Z3909 u112 112),Z300⟩,⟨(R Z748 u143 143),Z2205,Z4008,(R Z748 u143 143)⟩,⟨Z1051,(R u98 (R u82 Z2583 82) 98),(R Z4110 u120 120),Z1051⟩,⟨Z1423,(R (R Z3092 u64 64) u188 188),Z1423,Z1423⟩⟩,⟨⟨Z405,(R u98 Z1938 98),(R Z3936 u120 120),Z405⟩,⟨Z787,Z2276,(R Z4035 u96 96),Z787⟩,⟨(R Z1154 u151 151),Z2733,(R Z4129 u120 120),(R Z1154 u151 151)⟩,⟨Z1501,(R u126 (R Z3228 u125 125) 126),Z1501,Z1501⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z2028,Z3961,(R (R Z560 u67 67) u73 73)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2333,Z4057,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1248,(R u63 Z2824 63),(R Z4158 u120 120),Z1248⟩,⟨(R (R Z1629 u64 64) u160 160),Z3327,(R (R Z1629 u64 64) u160 160),(R (R Z1629 u64 64) u160 160)⟩⟩,⟨⟨Z634,(R u34 Z2125 34),(R Z3979 u124 124),Z634⟩,⟨Z952,(R u63 Z2401 63),Z4080,Z952⟩,⟨(R Z1364 u155 155),(R Z2990 u62 62),(R Z1364 u155 155),(R Z1364 u155 155)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3765,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨Z314,Z1866,Z3918,Z314⟩,⟨Z761,(R (R Z2219 u111 111) u123 123),(R Z4013 u124 124),Z761⟩,⟨(R Z1070 u69 69),(R Z2616 u179 179),(R Z4115 u112 112),(R Z1070 u69 69)⟩,⟨Z1447,(R u63 Z3136 63),Z1447,Z1447⟩⟩,⟨⟨Z512,Z1961,Z3943,Z512⟩,⟨Z792,(R Z2297 u173 173),Z4040,Z792⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2752 u119 119) u125 125),(R Z4136 u112 112),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1514,(R u63 Z3240 63),Z1514,Z1514⟩⟩,⟨⟨Z610,(R (R Z2063 u112 112) u120 120),(R Z3966 u96 96),Z610⟩,⟨(R u82 Z901 82),(R u126 Z2365 126),(R Z4063 u124 124),(R u82 Z901 82)⟩,⟨Z1268,(R (R Z2881 u64 64) u184 184),Z1268,Z1268⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3496,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z660,(R u98 Z2151 98),Z3986,Z660⟩,⟨(R Z967 u67 67),(R (R Z2459 u64 64) u176 176),Z4090,(R Z967 u67 67)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z3015 u124 124),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1778,Z3866,Z1778,Z1778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z1796 u67 67),Z3900,(R u1 Z99 1)⟩,⟨Z701,Z2170,Z3994,Z701⟩,⟨(R u82 Z1007 82),Z2525,(R Z4100 u124 124),(R u82 Z1007 82)⟩,⟨Z1395,(R u63 Z3029 63),Z1395,Z1395⟩⟩,⟨⟨Z334,(R Z1900 u69 69),Z3924,Z334⟩,⟨Z777,Z2230,Z4024,Z777⟩,⟨(R u82 Z1107 82),(R (R Z2646 u119 119) u123 123),Z4121,(R u82 Z1107 82)⟩,⟨Z1479,(R Z3149 u62 62),Z1479,Z1479⟩⟩,⟨⟨Z525,(R (R Z2008 u111 111) u119 119),Z3949,Z525⟩,⟨Z805,(R (R Z2325 u111 111) u125 125),(R Z4048 u124 124),Z805⟩,⟨Z1191,(R u63 Z2811 63),(R Z4146 u120 120),Z1191⟩,⟨(R u63 Z1562 63),(R u63 Z3246 63),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨Z619,Z2093,Z3971,Z619⟩,⟨(R u82 Z910 82),(R u63 Z2388 63),(R (R Z4070 u96 96) u112 112),(R u82 Z910 82)⟩,⟨(R u82 Z1316 82),(R Z2938 u185 185),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3632,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u98 Z1827 98),Z3905,(R u1 Z206 1)⟩,⟨Z723,(R Z2195 u171 171),(R Z4000 u112 112),Z723⟩,⟨Z1023,(R u34 (R u18 Z2551 18) 34),Z4107,Z1023⟩,⟨Z1404,(R u63 Z3036 63),Z1404,Z1404⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u98 Z1932 98),Z3929,(R (R Z347 u67 67) u69 69)⟩,⟨Z784,Z2253,(R Z4030 u120 120),Z784⟩,⟨Z1139,(R (R Z2699 u120 120) u124 124),Z4126,Z1139⟩,⟨(R (R Z1497 u95 95) u125 125),(R u128 (R u126 Z3217 126) 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z545,Z2019,Z3956,Z545⟩,⟨(R u18 (R u1 Z838 1) 18),Z2329,Z4054,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1214,(R u63 Z2820 63),(R Z4154 u120 120),Z1214⟩,⟨(R u63 Z1572 63),Z3321,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨Z628,(R Z2114 u73 73),Z3975,Z628⟩,⟨Z935,(R u63 Z2396 63),(R (R Z4075 u96 96) u120 120),Z935⟩,⟨Z1341,(R (R Z2961 u123 123) u125 125),Z1341,Z1341⟩,⟨(R u98 Z1732 98),Z3706,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨Z302,(R u98 Z1839 98),Z3912,Z302⟩,⟨(R Z749 u143 143),Z2211,(R Z4009 u120 120),(R Z749 u143 143)⟩,⟨Z1053,(R u98 (R u82 Z2586 82) 98),Z4111,Z1053⟩,⟨Z1428,(R (R Z3094 u64 64) u188 188),Z1428,Z1428⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1942 98),(R Z3938 u124 124),(R u1 Z420 1)⟩,⟨Z789,Z2284,Z4037,Z789⟩,⟨(R Z1155 u151 151),(R (R Z2747 u119 119) u125 125),(R Z4131 u124 124),(R Z1155 u151 151)⟩,⟨Z1502,(R u63 Z3237 63),Z1502,Z1502⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z2031,Z3962,(R (R Z562 u67 67) u73 73)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2354 u62 62),Z4059,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1259,(R u63 Z2826 63),(R Z4160 u124 124),Z1259⟩,⟨(R (R Z1630 u64 64) u160 160),Z3328,(R (R Z1630 u64 64) u160 160),(R (R Z1630 u64 64) u160 160)⟩⟩,⟨⟨Z647,(R u34 Z2134 34),Z3982,Z647⟩,⟨Z961,(R u63 Z2402 63),Z4082,Z961⟩,⟨(R Z1366 u155 155),(R Z2991 u62 62),(R Z1366 u155 155),(R Z1366 u155 155)⟩,⟨Z1746,Z3848,Z1746,Z1746⟩⟩⟩,⟨⟨⟨Z315,Z1875,Z3919,Z315⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2221 u111 111) u123 123),(R Z4014 u124 124),(R (R Z773 u95 95) u111 111)⟩,⟨(R Z1074 u69 69),(R Z2619 u179 179),Z4117,(R Z1074 u69 69)⟩,⟨Z1456,(R u63 Z3137 63),Z1456,Z1456⟩⟩,⟨⟨Z518,(R Z1979 u167 167),Z3944,Z518⟩,⟨Z793,(R Z2299 u173 173),(R Z4041 u112 112),Z793⟩,⟨(R (R Z1181 u95 95) u119 119),Z2753,(R (R Z4137 u112 112) u120 120),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u126 Z1533 126),(R u63 Z3241 63),(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩,⟨⟨Z613,Z2064,Z3967,Z613⟩,⟨(R u82 Z902 82),(R u126 Z2374 126),(R Z4066 u96 96),(R u82 Z902 82)⟩,⟨Z1274,(R (R Z2883 u64 64) u184 184),Z1274,Z1274⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3517,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R u98 Z2152 98),(R Z3988 u96 96),(R (R Z665 u69 69) u73 73)⟩,⟨Z970,(R (R Z2460 u64 64) u176 176),Z4092,Z970⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3019 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1780,Z3869,Z1780,Z1780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u34 Z1801 34),Z3901,(R u1 Z101 1)⟩,⟨Z704,Z2180,Z3996,Z704⟩,⟨(R u82 Z1009 82),Z2537,Z4104,(R u82 Z1009 82)⟩,⟨Z1399,(R u63 Z3030 63),Z1399,Z1399⟩⟩,⟨⟨Z335,(R Z1901 u69 69),(R Z3925 u96 96),Z335⟩,⟨Z780,Z2233,(R Z4025 u112 112),Z780⟩,⟨(R u82 Z1109 82),Z2647,(R Z4122 u124 124),(R u82 Z1109 82)⟩,⟨Z1490,(R u128 (R u126 Z3214 126) 128),Z1490,Z1490⟩⟩,⟨⟨Z529,(R (R Z2009 u111 111) u119 119),Z3951,Z529⟩,⟨Z808,(R (R Z2326 u111 111) u125 125),(R Z4050 u96 96),Z808⟩,⟨Z1200,(R u63 Z2814 63),(R Z4149 u124 124),Z1200⟩,⟨(R u63 Z1563 63),(R (R (R u63 Z3247 63) u64 64) u191 191),(R u63 Z1563 63),(R u63 Z1563 63)⟩⟩,⟨⟨Z620,Z2096,(R Z3972 u112 112),Z620⟩,⟨(R u82 Z914 82),(R u63 Z2390 63),(R Z4072 u96 96),(R u82 Z914 82)⟩,⟨(R u82 Z1319 82),Z2958,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3635,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨Z288,(R u98 Z1828 98),Z3906,Z288⟩,⟨Z724,(R Z2196 u171 171),Z4004,Z724⟩,⟨Z1038,(R u34 (R u18 Z2561 18) 34),Z4108,Z1038⟩,⟨Z1407,(R u63 Z3037 63),Z1407,Z1407⟩⟩,⟨⟨Z402,(R u98 Z1936 98),Z3930,Z402⟩,⟨Z785,Z2258,(R Z4032 u124 124),Z785⟩,⟨(R Z1151 u151 151),Z2700,Z4127,(R Z1151 u151 151)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u128 (R u126 Z3218 126) 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z548,Z2020,(R Z3957 u120 120),Z548⟩,⟨(R u18 (R u1 Z840 1) 18),Z2330,Z4055,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1230 u96 96) u120 120),(R u63 Z2821 63),Z4155,(R (R Z1230 u96 96) u120 120)⟩,⟨(R u63 Z1573 63),Z3324,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩,⟨⟨Z631,(R Z2115 u73 73),Z3976,Z631⟩,⟨Z948,(R u63 Z2398 63),(R Z4076 u96 96),Z948⟩,⟨Z1350,(R (R Z2964 u123 123) u125 125),Z1350,Z1350⟩,⟨(R u98 Z1735 98),Z3745,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨Z308,(R u98 Z1841 98),(R Z3914 u120 120),Z308⟩,⟨Z751,(R (R Z2217 u111 111) u123 123),(R Z4010 u120 120),Z751⟩,⟨Z1058,(R u98 (R u82 Z2587 82) 98),(R Z4112 u124 124),Z1058⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z3096 u64 64) u188 188),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩⟩,⟨⟨Z498,(R u98 Z1948 98),Z3940,Z498⟩,⟨Z790,Z2285,Z4038,Z790⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2748 u119 119) u125 125),(R Z4134 u112 112),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1503,(R u63 Z3238 63),Z1503,Z1503⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z2041,Z3964,(R (R Z564 u67 67) u73 73)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u126 Z2361 126),Z4060,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1260,Z2869,(R (R Z4163 u120 120) u124 124),Z1260⟩,⟨(R (R Z1631 u64 64) u160 160),Z3488,(R (R Z1631 u64 64) u160 160),(R (R Z1631 u64 64) u160 160)⟩⟩,⟨⟨Z648,(R u98 Z2145 98),Z3984,Z648⟩,⟨(R Z964 u67 67),(R (R Z2456 u64 64) u176 176),Z4084,(R Z964 u67 67)⟩,⟨(R Z1367 u155 155),(R u126 Z2997 126),(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨Z1763,Z3849,Z1763,Z1763⟩⟩⟩,⟨⟨⟨Z317,Z1881,Z3921,Z317⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2222 u111 111) u123 123),Z4021,(R (R Z774 u95 95) u111 111)⟩,⟨(R Z1075 u69 69),(R (R Z2641 u119 119) u123 123),Z4118,(R Z1075 u69 69)⟩,⟨Z1457,(R u63 Z3138 63),Z1457,Z1457⟩⟩,⟨⟨Z519,(R Z1982 u167 167),Z3945,Z519⟩,⟨Z796,(R Z2300 u173 173),Z4044,Z796⟩,⟨Z1182,(R u126 Z2787 126),(R (R Z4139 u112 112) u124 124),Z1182⟩,⟨(R u126 Z1536 126),(R u63 Z3242 63),(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨Z616,Z2076,Z3968,Z616⟩,⟨(R u82 Z903 82),(R u126 Z2375 126),(R Z4067 u96 96),(R u82 Z903 82)⟩,⟨(R Z1282 u73 73),(R (R Z2884 u64 64) u184 184),(R Z1282 u73 73),(R Z1282 u73 73)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3559,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R u98 Z2154 98),Z3991,(R (R Z666 u69 69) u73 73)⟩,⟨(R u82 Z997 82),Z2488,Z4094,(R u82 Z997 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3023 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1789,Z3896,Z1789,Z1789⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
