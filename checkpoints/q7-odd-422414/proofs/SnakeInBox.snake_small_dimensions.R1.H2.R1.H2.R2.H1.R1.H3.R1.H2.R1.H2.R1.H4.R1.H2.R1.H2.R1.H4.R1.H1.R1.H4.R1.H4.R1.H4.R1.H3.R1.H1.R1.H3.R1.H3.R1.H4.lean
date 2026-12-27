import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2253970 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 117659421818926) (lf 155659) (lf 155659)) (lf 16174686377) (lf 12617996332616565440534) (lf 1139544861982818492)) (node (node (lf 11745222791) (lf 128657222615126) (lf 11745222791) (lf 11745222791)) (lf 16711622839) (lf 12913153249393756520526) (lf 3547567)) (node (lf 14698111123) (lf 8486466154191170060422) (lf 1925227) (lf 3285391)) (node (lf 15637749927) (lf 1712209) (lf 134706483716307) (lf 548888))) (node (node (node (lf 4764852231) (lf 12214599734) (lf 4764852231) (lf 4764852231)) (lf 1089971177462849698) (lf 53332287332377) (lf 3449251)) (node (node (lf 3422773267) (lf 15435874400) (lf 3422773267) (lf 3422773267)) (lf 8389107757) (lf 8634112179769926238370) (lf 3440975)) (node (lf 352291) (lf 50033081294923) (lf 68727060930667) (lf 3342709)) (node (lf 1053937981860438178) (lf 1728595) (lf 112434676543674628493180980) (lf 11677319196))) (node (node (node (lf 2885804043) (lf 1597536) (lf 2885804043) (lf 2885804043)) (lf 16443187381) (lf 12765570287955624935450) (lf 3490077)) (node (node (lf 46731190542357) (lf 16912449637) (lf 46731190542357) (lf 46731190542357)) (lf 1630403) (lf 1612345848116297798) (lf 3490139)) (node (lf 1026919682631073954) (lf 8634004080183119200394) (lf 139104127393965) (lf 3506557)) (node (lf 12684992653) (lf 8929188018558074372242) (lf 13872528070710125199448) (lf 11677319203))) (node (node (node (lf 42333143965709) (lf 117661569302606) (lf 42333143965709) (lf 42333143965709)) (lf 101167352135846) (lf 68725987057741) (lf 3162419)) (node (node (lf 118209782145159) (lf 138555109113976) (lf 118209782145159) (lf 118209782145159)) (lf 1630279) (lf 66527500755017) (lf 3424615)) (node (lf 127005338427527) (lf 15906611405) (lf 132506990739664) (lf 1597456)) (node (lf 96768768655502) (lf 16443449557) (lf 1990891) (lf 15435874339)))) (node (node (node (node (lf 1335431) (lf 15369355310) (lf 1335431) (lf 1335431)) (lf 63225610018867) (lf 118211661586583) (lf 8658067569)) (node (node (lf 927837190347636870) (lf 138552827412566) (lf 927837190347636870) (lf 927837190347636870)) (lf 1116994424628740264) (lf 106390194929471084095537232) (lf 3260741)) (node (lf 51129237069845) (lf 4899528713) (lf 58830516477995) (lf 3457393)) (node (lf 1400875) (lf 62127843434513) (lf 16309182643) (lf 14630469656))) (node (node (node (lf 10134610055) (lf 128655075131446) (lf 10134610055) (lf 10134610055)) (lf 3825639475) (lf 66526963769369) (lf 3383707)) (node (node (lf 12013707411) (lf 16643981408) (lf 12013707411) (lf 12013707411)) (lf 16980091061) (lf 827491) (lf 3162451)) (node (lf 1400995) (lf 58829174300683) (lf 68726792478765) (lf 3424633)) (node (lf 4094009387) (lf 50033618214931) (lf 136905641320629) (lf 13825064988))) (node (node (node (lf 9597722763) (lf 15435874371) (lf 9597722763) (lf 9597722763)) (lf 9002857885867424759956) (lf 14698569931) (lf 3227941)) (node (node (lf 1237015) (lf 133056342933606) (lf 1237015) (lf 1237015)) (lf 630857) (lf 128108608643239) (lf 3375457)) (node (lf 56628540153895) (lf 6241755211) (lf 70926084186217) (lf 3408255)) (node (lf 1433647) (lf 5973385299) (lf 136905641238745) (lf 1335363))) (node (node (node (lf 13691617421) (lf 15369617486) (lf 13691617421) (lf 13691617421)) (lf 1515577) (lf 139103053766869) (lf 3473719)) (node (lf 48929945346057) (lf 98530627489893313900199942) (lf 108807751456828358694338600) (lf 3309929)) (node (lf 8486285992611741450374) (lf 12322785372643846045710) (lf 132506722107568) (lf 786448)) (node (lf 62125695688749) (lf 1761367) (lf 2072701) (lf 16107044899)))) (node (node (node (node (lf 1597579) (lf 133052584837166) (lf 1597579) (lf 1597579)) (lf 7717969971) (lf 118211594469526) (lf 8657969249)) (node (node (lf 10035244958226898321416) (lf 126458467762266) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 172627352502314) (lf 12987084341976450662480) (lf 3211591)) (node (lf 10478164980977407000588) (lf 14027399367) (lf 1630361895557480490) (lf 3359091)) (node (lf 3154468875) (lf 62128917192777) (lf 68727597867123) (lf 15435874328))) (node (node (node (lf 13355901063) (lf 138550679928886) (lf 13355901063) (lf 13355901063)) (lf 7852204085) (lf 136354006221012) (lf 3457297)) (node (node (lf 14161207443) (lf 15704342629) (lf 14161207443) (lf 14161207443)) (lf 1548465) (lf 1876195) (lf 3408215)) (node (lf 1417379) (lf 120410416455883) (lf 110016824868412175078228012) (lf 3539321)) (node (lf 7315365933) (lf 120410953392339) (lf 139104664330421) (lf 827420))) (node (node (node (lf 11476787339) (lf 16107044931) (lf 11476787339) (lf 11476787339)) (lf 1396146674501828630) (lf 990912328639266970) (lf 3211559)) (node (node (lf 47832447000599) (lf 133056611369066) (lf 47832447000599) (lf 47832447000599)) (lf 1745091) (lf 127558852821158) (lf 3490145)) (node (lf 56628540137479) (lf 5436448781) (lf 13577380161132188991536) (lf 3539327)) (node (lf 1360113478899384334) (lf 6241853525) (lf 136905574121688) (lf 14362632278))) (node (node (node (lf 25839664226311) (lf 133054732320846) (lf 25839664226311) (lf 25839664226311)) (lf 66524279136297) (lf 138553297944780) (lf 3359035)) (node (lf 10330573028832560971784) (lf 127007486189767) (lf 132506789404841) (lf 3441003)) (node (lf 3288670247) (lf 114912858300615) (lf 64329148424243) (lf 16107044880)) (node (lf 62125695672337) (lf 52232775720983) (lf 14020102025498824900668) (lf 16643981347)))) (node (node (node (node (lf 2617319431) (lf 13087719478) (lf 2617319431) (lf 2617319431)) (lf 100617462112403) (lf 66526963769431) (lf 3293443)) (node (node (lf 10035389090457605734408) (lf 136354072559706) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1548349) (lf 106993846205060452603936802) (lf 3244363)) (node (lf 1269903) (lf 15638077641) (lf 15772442795) (lf 3506547)) (node (lf 96218878664843) (lf 132505178595533) (lf 68727329415221) (lf 16643981336))) (node (node (node (lf 40133852274697) (lf 14362894422) (lf 40133852274697) (lf 40133852274697)) (lf 12685058227) (lf 52232909840411) (lf 3293463)) (node (node (lf 7748434236364146507923) (lf 16241279077) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 581699) (lf 1892455) (lf 3539287)) (node (lf 1876137) (lf 120410282221707) (lf 132507057873069) (lf 3391869)) (node (lf 12684992683) (lf 120410953375891) (lf 9298276040562678857908) (lf 16107044892))) (node (node (node (lf 13624500363) (lf 16643981379) (lf 13624500363) (lf 13624500363)) (lf 101717107957911) (lf 68725987057755) (lf 3440943)) (node (node (lf 118209782145171) (lf 136355548954736) (lf 118209782145171) (lf 118209782145171)) (lf 1745101) (lf 1908841) (lf 3309923)) (node (lf 100616656707719) (lf 15906480331) (lf 132507057856721) (lf 1335312)) (node (lf 96218744414351) (lf 14564368595) (lf 1121530463204868280) (lf 1335392))) (node (node (node (lf 9961593089371192508422) (lf 14362083414) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 11511308765289616048152) (lf 6510338127) (lf 3506491)) (node (lf 1946378251) (lf 127007486173319) (lf 136905372803241) (lf 3178861)) (node (lf 7046832169) (lf 936862535504150670) (lf 1666395090623021106) (lf 229400)) (node (lf 11879702697) (lf 47834326425623) (lf 16980549821) (lf 100067235512366))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119858445107246) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1080961229026328744) (lf 119311441748167) (lf 1056863)) (node (node (lf 13892706439) (lf 131955757547606) (lf 13892706439) (lf 13892706439)) (lf 136901614297257) (lf 53332690051161) (lf 3178821)) (node (lf 14698111115) (lf 5436416071) (lf 59930565173323) (lf 3375473)) (node (lf 12416589993) (lf 53331750412361) (lf 134706483585203) (lf 1597464))) (node (node (node (lf 2617434119) (lf 12214640694) (lf 2617434119) (lf 2617434119)) (lf 1089970077883973778) (lf 66526426865689) (lf 3482023)) (node (node (lf 5570453523) (lf 15704342624) (lf 5570453523) (lf 5570453523)) (lf 8389107741) (lf 8929260084949279064226) (lf 3457359)) (node (lf 417827) (lf 58829979623499) (lf 62129722712141) (lf 3252619)) (node (lf 1053936882281627786) (lf 63228026200147) (lf 112434676557187076642734132) (lf 12214255644))) (node (node (node (lf 5033287691) (lf 1876035) (lf 5033287691) (lf 5033287691)) (lf 12685058197) (lf 12765570287405265141786) (lf 3522845)) (node (node (lf 12080816274) (lf 16913309820) (lf 12080816274) (lf 12080816274)) (lf 1663171) (lf 1612345848116297766) (lf 3539291)) (node (lf 1368103) (lf 8634058123378647646346) (lf 9298226494919463764140) (lf 3539325)) (node (lf 15906349229) (lf 8929206032956583854226) (lf 13872528070710125199416) (lf 11678277678))) (node (node (node (lf 9887797121271134789642) (lf 119860592590926) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 101167352135830) (lf 53332555702301) (lf 3359031)) (node (lf 963870385950048390) (lf 56630151028807) (lf 66527500754985) (lf 3457383)) (node (lf 127005875298439) (lf 8707854109071898132620) (lf 132506990739632) (lf 13825064976)) (node (lf 96218677297294) (lf 14564368533) (lf 1990875) (lf 15436374118)))) (node (node (node (node (lf 1597575) (lf 126455514972206) (lf 1597575) (lf 1597575)) (lf 7717953587) (lf 118761685926086) (lf 8658067553)) (node (node (lf 44531361898509) (lf 14630518874) (lf 44531361898509) (lf 44531361898509)) (lf 4094058523) (lf 12986944728738600517712) (lf 3293509)) (node (lf 51129237069837) (lf 5973352521) (lf 1630362445917470794) (lf 3482023)) (node (lf 3154485291) (lf 62128917192781) (lf 133605898215603) (lf 786456))) (node (node (node (lf 11208351879) (lf 131953610063926) (lf 11208351879) (lf 11208351879)) (lf 4094074931) (lf 136903762043093) (lf 3326221)) (node (node (lf 14161191059) (lf 16912449632) (lf 14161191059) (lf 14161191059)) (lf 16980091053) (lf 860261) (lf 3277139)) (node (lf 1466531) (lf 58829979607051) (lf 68727060930637) (lf 3449251)) (node (lf 7315234859) (lf 63228026183699) (lf 139104933028053) (lf 14362001436))) (node (node (node (lf 10403029131) (lf 15436636262) (lf 10403029131) (lf 10403029131)) (lf 1499191) (lf 120410684874907) (lf 3260709)) (node (node (lf 30238247673875) (lf 136354877866086) (lf 30238247673875) (lf 30238247673875)) (lf 11953940565911115726914) (lf 128108608413863) (lf 3408225)) (node (lf 30239724199943) (lf 7315497035) (lf 62129722695761) (lf 3441023)) (node (lf 26941189316623) (lf 6241820755) (lf 136905641238713) (lf 1597603))) (node (node (node (lf 1171471) (lf 126457662455886) (lf 1171471) (lf 1171471)) (lf 31339772813337) (lf 139103053766861) (lf 3506487)) (node (lf 48932092846103) (lf 98531217785703672605851654) (lf 108807751488355205353373736) (lf 3342697)) (node (lf 8486322021408760414342) (lf 12322848423588720623630) (lf 1085497268139327664) (lf 827408)) (node (lf 26941189333009) (lf 52232775721043) (lf 70926889492541) (lf 16107462768)))) (node (node (node (node (lf 1335443) (lf 136351119769646) (lf 1335443) (lf 1335443)) (lf 63225610002451) (lf 1777753) (lf 3162371)) (node (node (lf 10035389073414974177288) (lf 128657491050586) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 172627352502298) (lf 12987084341976316444752) (lf 3342663)) (node (lf 10478164998020038606868) (lf 14564270279) (lf 15906726115) (lf 3391859)) (node (lf 7181033515) (lf 53331750363153) (lf 66528306159701) (lf 15704342552))) (node (node (node (lf 13356032135) (lf 13825065027) (lf 13356032135) (lf 13356032135)) (lf 7852236853) (lf 136354006221000) (lf 3490065)) (node (node (lf 12013756563) (lf 15705350250) (lf 12013756563) (lf 12013756563)) (lf 1515697) (lf 1908965) (lf 3424599)) (node (lf 1482915) (lf 129206509478091) (lf 110016824881924623227781164) (lf 3187075)) (node (lf 7315234829) (lf 133605092925651) (lf 9298276040563618513076) (lf 1875996))) (node (node (node (lf 13624270987) (lf 16107724912) (lf 13624270987) (lf 13624270987)) (lf 1396146674501730326) (lf 1810525) (lf 3375405)) (node (node (lf 10256777027746147745798) (lf 136355146301546) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1679561) (lf 1044962122311188646) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 13577312604388730732592) (lf 196624)) (node (lf 1360112928808026126) (lf 7852466261) (lf 136905574121656) (lf 14630469667))) (node (node (node (lf 43431850270727) (lf 136353267253326) (lf 43431850270727) (lf 43431850270727)) (lf 66524279136281) (lf 138553297895628) (lf 3391803)) (node (lf 1269787) (lf 127008023060679) (lf 136904835915977) (lf 3457387)) (node (lf 3825541159) (lf 114912858267791) (lf 1666395641519816786) (lf 16241278992)) (node (lf 62125695639569) (lf 48934106488855) (lf 14020102025498824769596) (lf 16644333688)))) (node (node (node (node (lf 4764803079) (lf 113261912113206) (lf 4764803079) (lf 4764803079)) (lf 133602945179827) (lf 53332287348761) (lf 3326211)) (node (node (lf 1204243) (lf 138553095848026) (lf 1204243) (lf 1204243)) (lf 4094074909) (lf 106994141352965631956762658) (lf 3342667)) (node (lf 1237135) (lf 15638143177) (lf 15772246187) (lf 3539315)) (node (lf 129204361732267) (lf 132505178595529) (lf 68727597867093) (lf 16912449560))) (node (node (node (lf 11275411590) (lf 14630469699) (lf 11275411590) (lf 11275411590)) (lf 16443154611) (lf 50033349713947) (lf 3490073)) (node (node (lf 1220629) (lf 16242221170) (lf 1220629) (lf 1220629)) (lf 614467) (lf 57731273482279) (lf 3359067)) (node (lf 1482925) (lf 129207314800843) (lf 139104396091597) (lf 3416479)) (node (lf 15906218155) (lf 133605092909203) (lf 2039929) (lf 16241279004))) (node (node (node (lf 7453250302387237781643) (lf 16644595832) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 101717107859607) (lf 53332555816989) (lf 3457327)) (node (node (lf 12282159239) (lf 138554572243056) (lf 12282159239) (lf 12282159239)) (lf 1876173) (lf 66528037642343) (lf 3342691)) (node (lf 127005875314855) (lf 14832771277) (lf 132507057856689) (lf 11677319184)) (node (lf 792729753094504590) (lf 14832804051) (lf 2072819) (lf 1876003))) (node (node (node (lf 11745222795) (lf 14362124374) (lf 11745222795) (lf 11745222795)) (lf 12416639157) (lf 6376087639) (lf 3522875)) (node (lf 6107144219) (lf 127008023044231) (lf 8855486620552901755048) (lf 3244397)) (node (lf 7046897705) (lf 114363102478478) (lf 16443662563) (lf 1335320)) (node (lf 132503030849705) (lf 12617996333166656897094) (lf 16980484317) (lf 11677491246))))) (node (node (node (node (node (lf 1138823) (lf 11677728814) (lf 1138823) (lf 1138823)) (lf 1466419) (lf 119311441748119) (lf 25636634718)) (node (node (lf 113811198697607) (lf 133055269191766) (lf 113811198697607) (lf 113811198697607)) (lf 16711622837) (lf 53332555800657) (lf 3195205)) (node (lf 119857170497674) (lf 5973286983) (lf 59930565173291) (lf 3408241)) (node (lf 15637815465) (lf 62128917192783) (lf 16309313747) (lf 13825064984))) (node (node (node (lf 4764917767) (lf 15369420854) (lf 4764917767) (lf 4764917767)) (lf 1089971177395601554) (lf 66526963769417) (lf 3514795)) (node (node (lf 10134659219) (lf 16107044960) (lf 10134659219) (lf 10134659219)) (lf 68723570745373) (lf 8929278099347788546210) (lf 3490127)) (node (lf 811043) (lf 58829979639883) (lf 62129722712109) (lf 3375481)) (node (lf 1053937981793255562) (lf 63227623530515) (lf 139104933028083) (lf 548892))) (node (node (node (lf 2885902347) (lf 1597541) (lf 2885902347) (lf 2885902347)) (lf 16443220149) (lf 14832853195) (lf 3178789)) (node (node (lf 14228299922) (lf 128658296356966) (lf 14228299922) (lf 14228299922)) (lf 1728707) (lf 1612345848116068390) (lf 3318163)) (node (lf 30239724216359) (lf 1679437) (lf 9298240007367613317292) (lf 3359103)) (node (lf 15906218125) (lf 8929206034056095482002) (lf 13872528070710125068344) (lf 12214255651))) (node (node (node (lf 11543879818) (lf 13825212494) (lf 11543879818) (lf 11543879818)) (lf 101167352037526) (lf 68725987057693) (lf 3408183)) (node (lf 31337759301653) (lf 56630687948871) (lf 66528037642313) (lf 3506535)) (node (lf 6715398561535624495238) (lf 1695823) (lf 1085497268139327664) (lf 14362001424)) (node (lf 1450033) (lf 16443482325) (lf 1925339) (lf 15704342563)))) (node (node (node (node (lf 1204363) (lf 128654538260526) (lf 1204363) (lf 1204363)) (lf 63225475784723) (lf 118761685926038) (lf 8658034801)) (node (node (lf 26939175854089) (lf 14630559834) (lf 26939175854089) (lf 26939175854089)) (lf 4093992987) (lf 12987084341976450695256) (lf 3342661)) (node (lf 51131384569883) (lf 7047094345) (lf 1630362445917470762) (lf 3506545)) (node (lf 58827026571307) (lf 53331750395921) (lf 1099011914909499570) (lf 827416))) (node (node (node (lf 13355835527) (lf 133053121708086) (lf 13355835527) (lf 13355835527)) (lf 7852171315) (lf 136903762043081) (lf 3326223)) (node (node (lf 10403111059) (lf 15435874405) (lf 10403111059) (lf 10403111059)) (lf 138551150149804) (lf 893029) (lf 3293523)) (node (lf 1859747) (lf 99739700883462732043010058) (lf 68727060930605) (lf 3473785)) (node (lf 4094042157) (lf 102157552558725185994768402) (lf 139104933028021) (lf 14630469660))) (node (node (node (lf 13624254603) (lf 15704342595) (lf 13624254603) (lf 13624254603)) (lf 31339772698647) (lf 14698569883) (lf 3309861)) (node (node (lf 30238247673863) (lf 138553901154406) (lf 30238247673863) (lf 30238247673863)) (lf 1646787) (lf 127008828350631) (lf 3440993)) (node (lf 56628540203047) (lf 6241787981) (lf 62129722695729) (lf 3473791)) (node (lf 1360113478899417126) (lf 7852433491) (lf 136905641107641) (lf 13825761358))) (node (node (node (lf 25839664226315) (lf 128656685744206) (lf 25839664226315) (lf 25839664226315)) (lf 66524279136309) (lf 121510666338508) (lf 3522871)) (node (lf 10330573028832560988180) (lf 98531217821732469624815622) (lf 136905372803303) (lf 3359083)) (node (lf 8486322024707295297670) (lf 12322848423588720590862) (lf 1990771) (lf 15435874320)) (node (lf 62125695688745) (lf 48934106587207) (lf 68727329366077) (lf 16241279011)))) (node (node (node (node (lf 1597587) (lf 138550143057966) (lf 1597587) (lf 1597587)) (lf 7717937171) (lf 53332287348821) (lf 3187075)) (node (node (lf 10035389090457605750796) (lf 131956025983066) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 172627352436762) (lf 1859683) (lf 3539273)) (node (lf 10478164998020038606860) (lf 15638012103) (lf 15906726059) (lf 3424627)) (node (lf 58827026554891) (lf 62127843385361) (lf 66528306159669) (lf 16107044888))) (node (node (node (lf 13745036271623) (lf 13826023502) (lf 13745036271623) (lf 13745036271623)) (lf 7852171285) (lf 136354006204616) (lf 3522833)) (node (node (lf 14161240211) (lf 16107044965) (lf 14161240211) (lf 14161240211)) (lf 12617973936) (lf 1941733) (lf 3473751)) (node (lf 1417385) (lf 113813212455051) (lf 139104396091627) (lf 3219847)) (node (lf 90673421238059478307651596) (lf 118211795902611) (lf 9150688575524852891828) (lf 15435874332))) (node (node (node (lf 11476885643) (lf 16241279043) (lf 11476885643) (lf 11476885643)) (lf 1396146124410372118) (lf 53332555817045) (lf 3359023)) (node (node (lf 12282159251) (lf 138554169589866) (lf 12282159251) (lf 12282159251)) (lf 1745097) (lf 127558852591782) (lf 3539297)) (node (lf 100617059377319) (lf 14027432139) (lf 13577380161132188794928) (lf 229392)) (node (lf 97318524510375) (lf 7852499029) (lf 136905573990584) (lf 14631067738))) (node (node (node (lf 43433863553039) (lf 138552290541646) (lf 43433863553039) (lf 43433863553039)) (lf 66524279119897) (lf 6510338139) (lf 3440955)) (node (lf 1946378259) (lf 127008023109831) (lf 136904835915945) (lf 3506539)) (node (lf 7046766631) (lf 113813078204559) (lf 1666395641519816754) (lf 16643981328)) (node (lf 11879702701) (lf 52232641470535) (lf 14020102025498287898684) (lf 16912449571)))) (node (node (node (node (lf 1543626759) (lf 117659958689846) (lf 1543626759) (lf 1543626759)) (lf 133602945163411) (lf 66526426882073) (lf 3350935)) (node (node (lf 1812127763) (lf 827488) (lf 1812127763) (lf 1812127763)) (lf 8389107765) (lf 106994141370980030466244642) (lf 3359055)) (node (lf 10335993998) (lf 8560262142083443769480) (lf 1062978719843958954) (lf 3277173)) (node (lf 129204361715851) (lf 114912791199944) (lf 68727597867061) (lf 286748))) (node (node (node (lf 1138699) (lf 14631329882) (lf 1138699) (lf 1138699)) (lf 12685090997) (lf 12765570287955625001034) (lf 3522841)) (node (node (lf 15944596496403) (lf 16643981413) (lf 15944596496403) (lf 15944596496403)) (lf 680003) (lf 57731273252903) (lf 3391835)) (node (lf 1876141) (lf 120410416439435) (lf 139104396091565) (lf 3441021)) (node (lf 12685025453) (lf 8929206034056162730178) (lf 66528306077753) (lf 16643981340))) (node (node (node (lf 15944059559947) (lf 16912449603) (lf 15944059559947) (lf 15944059559947)) (lf 100617327796375) (lf 68725718605853) (lf 3506479)) (node (node (lf 14429642887) (lf 136355683172466) (lf 14429642887) (lf 14429642887)) (lf 1876181) (lf 62129454243913) (lf 3359079)) (node (lf 100617059360903) (lf 15906513101) (lf 132507057660081) (lf 12214255632)) (node (lf 96768768688294) (lf 16443416787) (lf 2072811) (lf 1335397))) (node (node (node (lf 13892706443) (lf 15369683030) (lf 13892706443) (lf 13892706443)) (lf 136901614297269) (lf 6376087631) (lf 3277117)) (node (lf 6107127827) (lf 7896134315035445444742) (lf 9150634525732254580904) (lf 3309933)) (node (lf 11879653543) (lf 114363102445710) (lf 16443662547) (lf 11677319192)) (node (lf 16174686383) (lf 12617996333166656897046) (lf 16980484285) (lf 13087653934))))) (node (node (node (node (node (lf 1204359) (lf 11677769774) (lf 1204359) (lf 1204359)) (lf 3691421747) (lf 119311441649815) (lf 8658067577)) (node (node (lf 13892968591) (lf 136353804124246) (lf 13892968591) (lf 13892968591)) (lf 16711622825) (lf 70925010313297) (lf 3227973)) (node (lf 33537051025429) (lf 7047028807) (lf 59930564976683) (lf 3441009)) (node (lf 15637881001) (lf 53331750412305) (lf 16309313715) (lf 14362001432))) (node (node (node (lf 4765048839) (lf 126456051843126) (lf 4765048839) (lf 4765048839)) (lf 1482805) (lf 53332287234073) (lf 3547567)) (node (node (lf 10403094675) (lf 16241279072) (lf 10403094675) (lf 10403094675)) (lf 11658900734476825231388) (lf 1876069) (lf 3539279)) (node (lf 1368227) (lf 50033081278475) (lf 68726792478797) (lf 3408249)) (node (lf 1417261) (lf 63228026216531) (lf 136905641320661) (lf 1597468))) (node (node (node (lf 5033385995) (lf 1876163) (lf 5033385995) (lf 5033385995)) (lf 16443154581) (lf 121510733373595) (lf 3195173)) (node (node (lf 14228553877) (lf 131956831289446) (lf 14228553877) (lf 14228553877)) (lf 1859779) (lf 1612345298024710182) (lf 3342687)) (node (lf 56628003282983) (lf 5436448843) (lf 1974385) (lf 3383707)) (node (lf 8707709976289488486540) (lf 1744981) (lf 13872528070709319761976) (lf 12215148598))) (node (node (node (lf 13691363466) (lf 13825253454) (lf 13691363466) (lf 13691363466)) (lf 100617260679318) (lf 68725718556701) (lf 3424567)) (node (lf 31337759301641) (lf 56630151012359) (lf 66528037642281) (lf 3539303)) (node (lf 8486322024707362447522) (lf 12322848423588720623686) (lf 132506990543024) (lf 14630469648)) (node (lf 26941189365777) (lf 9003002018649834406036) (lf 138554707362010) (lf 15704809578)))) (node (node (node (node (lf 1335435) (lf 131953073193006) (lf 1335435) (lf 1335435)) (lf 3691405331) (lf 118761685827734) (lf 8658034785)) (node (node (lf 44533509398543) (lf 15369715802) (lf 44533509398543) (lf 44533509398543)) (lf 3422904347) (lf 12987084341976450695248) (lf 3162439)) (node (lf 51131384569869) (lf 99135754527527676485877768) (lf 1630362445917274154) (lf 3539313)) (node (lf 7181017131) (lf 62127843418129) (lf 2007157) (lf 1875992))) (node (node (node (lf 11208417415) (lf 136351656640566) (lf 11208417415) (lf 11208417415)) (lf 4094107701) (lf 119311374647496) (lf 3375377)) (node (node (lf 12013723795) (lf 15436914790) (lf 12013723795) (lf 12013723795)) (lf 1548473) (lf 958565) (lf 3359063)) (node (lf 10773348927599370633250) (lf 99740291179273090748661770) (lf 110016382146554406048989228) (lf 3506553)) (node (lf 7315267629) (lf 102158438002440724053245970) (lf 136905641074869) (lf 786460))) (node (node (node (lf 10403045515) (lf 15705071722) (lf 10403045515) (lf 10403045515)) (lf 1396146674501828646) (lf 14698504347) (lf 3326245)) (node (node (lf 47830433718279) (lf 131957099724906) (lf 47830433718279) (lf 47830433718279)) (lf 1679555) (lf 127558852821190) (lf 3473761)) (node (lf 56628003266567) (lf 7315529805) (lf 13577380161132188991568) (lf 3506559)) (node (lf 1360113478899417102) (lf 5704933397) (lf 136904835801273) (lf 14362001443))) (node (node (node (lf 43431850270731) (lf 131955220676686) (lf 43431850270731) (lf 43431850270731)) (lf 31339772715033) (lf 138553297944788) (lf 3277113)) (node (lf 10330573028832560988168) (lf 118211393167559) (lf 132506789404873) (lf 3391851)) (node (lf 1384489) (lf 12322848423038629232654) (lf 64329148555347) (lf 15704342544)) (node (lf 62125695688721) (lf 48934106587159) (lf 14020102025498824900700) (lf 16241680498)))) (node (node (node (node (lf 873787397950750854) (lf 12214362166) (lf 873787397950750854) (lf 873787397950750854)) (lf 92487031301390908245950482) (lf 53332287348809) (lf 3260675)) (node (node (lf 10035389090457605750792) (lf 133055537627226) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 172626681348122) (lf 63229100089443) (lf 3162443)) (node (lf 1269911) (lf 14564335817) (lf 130307900137643) (lf 3473779)) (node (lf 7181000715) (lf 62128917192721) (lf 68727329415253) (lf 16241279000))) (node (node (node (lf 22541666230281) (lf 14362001475) (lf 22541666230281) (lf 22541666230281)) (lf 12416622771) (lf 1794139) (lf 3277079)) (node (node (lf 14161436819) (lf 16108003440) (lf 14161436819) (lf 14161436819)) (lf 1597507) (lf 2007269) (lf 3490135)) (node (lf 1482921) (lf 129207314784459) (lf 132507057873101) (lf 3375485)) (node (lf 11879686315) (lf 133605361377491) (lf 9298262528114529304756) (lf 15704342556))) (node (node (node (lf 13624369291) (lf 16241942642) (lf 13624369291) (lf 13624369291)) (lf 101717107957927) (lf 53332555817037) (lf 3408175)) (node (node (lf 14429642899) (lf 133057014022256) (lf 14429642899) (lf 14429642899)) (lf 1876169) (lf 127008761233574) (lf 3162467)) (node (lf 127005338443943) (lf 14832738507) (lf 13577380161131920359472) (lf 286736)) (node (lf 97318524477583) (lf 7852433429) (lf 136904768684216) (lf 786467))) (node (node (node (lf 43433863536651) (lf 119861129461846) (lf 43433863536651) (lf 43433863536651)) (lf 66524279021593) (lf 6510338135) (lf 3473723)) (node (lf 50029725442067) (lf 118211393151111) (lf 136905372803273) (lf 3539307)) (node (lf 3825606697) (lf 114363102478534) (lf 1666395641519685682) (lf 16912449552)) (node (lf 132503030849709) (lf 52232641470487) (lf 16980549869) (lf 16912769148)))) (node (node (node (node (lf 2617368583) (lf 119858981978166) (lf 2617368583) (lf 2617368583)) (lf 819754100241744018) (lf 66526963769429) (lf 3416479)) (node (node (lf 5570224147) (lf 1876064) (lf 5570224147) (lf 5570224147)) (lf 4094009373) (lf 133606435250403) (lf 3408207)) (node (lf 319523) (lf 1663051) (lf 1941613) (lf 3309941)) (node (lf 783720904639398026) (lf 131955422757064) (lf 112434528969722038816768052) (lf 1335324))) (node (node (node (lf 1812062219) (lf 786499) (lf 1812062219) (lf 1812062219)) (lf 12416622741) (lf 12765570287955625000986) (lf 3391773)) (node (node (lf 29139004497941) (lf 16644874360) (lf 29139004497941) (lf 29139004497941)) (lf 811075) (lf 56631493189671) (lf 3473755)) (node (lf 1876149) (lf 129206509461643) (lf 132507057627309) (lf 3473789)) (node (lf 15906250925) (lf 8043744303020015894674) (lf 70926621024313) (lf 16912449564))) (node (node (node (lf 24740957921293) (lf 16913031292) (lf 24740957921293) (lf 24740957921293)) (lf 828762948696850582) (lf 68725987057749) (lf 3522863)) (node (node (lf 14429905047) (lf 138554706460786) (lf 14429905047) (lf 14429905047)) (lf 1026937276964864194) (lf 62129454243881) (lf 3408231)) (node (lf 127005875364007) (lf 14027432077) (lf 132506789224625) (lf 548880)) (node (lf 96768768688270) (lf 14832836821) (lf 2072795) (lf 1876131))) (node (node (node (lf 113811198697611) (lf 126458199326806) (lf 113811198697611) (lf 113811198697611)) (lf 12416639145) (lf 6376054863) (lf 3350935)) (node (lf 6107127819) (lf 8486430125394151096454) (lf 9150666052578913616040) (lf 3342701)) (node (lf 12416524455) (lf 113813011087502) (lf 16443662515) (lf 12214255640)) (node (lf 16174686381) (lf 12617996333166656798742) (lf 16980353213) (lf 113261375242286))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238e3b481ef1009 0xd9a298c4ad0a61 0x1302472c38508f2 0x130a473c2b9057e) (w 0xb7a474c11f024a 0xe041bd48eb862e 0xdfc188837a91db 0x1304170840a91df)) (q (w 0x23ce3a386dc91e3 0x1b8447ac72b0cb1 0x22a247cc1cd11ef 0x1e4247dc8a109b6) (w 0x10a43ca48fd8852 0x228247fc8d9114a 0x1ca247ec8cb11fa 0x1cac38349018e56))) (q (q (w 0xc5c21a47078e52 0x241624f84ce9207 0x1b3232ac7470ca9 0x1ca639489078e56) (w 0x1812484c4db0b81 0x1c92485c6290e8a 0x1d1c364490d8e8e 0x24463a38744921f)) (q (w 0x1244489c6050d92 0x245e3a38670922b 0xe5c3b649198d92 0x1b14326491b918e) (w 0x2476165812f0d16 0x131c48fc6230dc5 0x244648887249243 0x249648489238c0a)))) (q (q (q (w 0x98a486c90d0cc5 0x60427f492784d2 0x24ae014837c9253 0xdf4496c35511d5) (w 0x24c63a38702925f 0xcd416f49338e8a 0x18ce3698632926b 0x1c0a49bc14d0399)) (q (w 0x116c3dc46558caa 0x1d3c3024939912a 0x24f61cb84909277 0x21da49fc08703c1) (w 0x222a4a0c47508ee 0x25064a0887908f6 0x73a497c92f06fd 0xbd444849438326))) (q (q (w 0x1ccc330494590ee 0x85e09782170c8a 0x13f2330c0df0239 0xdda4a3c3150996) (w 0x16e24a4c399066a 0xa742f845b98482 0x158a4a5c6070b3a 0x15424a6c56906ba)) (q (w 0x103a4a7c1ed09ce 0x1b724a8c311062e 0xe6416f46dd9262 0x87a4a9c31105fe) (w 0x13b42b14955846e 0x1ce439d86ca92af 0x5a4adc48f12b3 0x206a4aec8390fa2))))) (q (q (q (q (w 0x1cda4afc7f9010e 0x1b4c36849618c52 0x1a8e38586a292c7 0x1974352c6d30d49) (w 0x259e310866692cb 0x1b2435dc7470d75 0x25ae312867892d3 0x1b024b6c73b0ce5)) (q (w 0x1f5400b496b92d6 0x1aec39b47d5907a 0x1fdc42f801692df 0x1f64420801692e3) (w 0x25ce17a83768fb3 0x218a3a5c74b0c09 0x218a4bac803010e 0x196a4bbc7d500fa))) (q (q (w 0x1f443249798c46 0x11fc43c497b8fb2 0x21c402497d88f2 0x9a4129497f90ca) (w 0x218404388009303 0x16a4c1c97f08ee 0x261643287d9067a 0x261e40084771009)) (q (w 0x223a3efc7df002d 0x226a4c4c89f08ea 0x198a4c5c8ab08ea 0x2434129498d8e8e) (w 0x1896312866a931f 0x1aba4c8c72b0d65 0x189c38746af8e8e 0x1f1c00b49938aae)))) (q (q (q (w 0x1c2c3a647c79032 0x197a32dc6050cb6 0x264435048198c4e 0x11ae23582de932b) (w 0x1ce24cbc6af0d91 0x6040a049998e76 0x26760fa81409337 0x267e46187f7102a)) (q (w 0x20524d0c08703bd 0x5024cfc99f03f2 0xb2a3e8c87d0fa2 0x1fdc0a0487d8d06) (w 0x187432747f79186 0x16942ea461d825e 0x26760fc899c8c9f 0x175c25b85a91335))) (q (q (w 0xdfa4cdc1270baa 0x11d43ea49a38812 0x4ac13349a58fb2 0x1ec08e49a7824e) (w 0xb0416284109353 0x26b6043811c9357 0x19924d7c1fd0569 0x95414989b192da)) (q (w 0x26d64ac84929367 0x26de0fe815f03c1 0x1b244dcc7470d39 0x26f639d86bc9377) (w 0x26fe21f86b18d62 0x270646684ed11b5 0x236a4e1c6e10989 0x17424e2c81503fa)))))) (q (q (q (q (q (w 0x18844e149c78b4a 0x220c276887e9387 0x182c30388a89393 0x183430888a89397) (w 0x2084307882e939b 0x23d647a8666939f 0xc024e8c2690ba9 0x57c0f149d38582)) (q (w 0x23241d3889093ab 0xb0416384d693af 0x1f0c3fe801693b3 0x26ac4d380168f87) (w 0x20d43e68016934f 0x276e24b88a28f9b 0x2776450860f1195 0x15961cc853f0ac9))) (q (q (w 0x13f20b4c12702d1 0x277e2b385630632 0x278611d857f0445 0x23623a7c6d30e9d) (w 0x278e4e688a50c1e 0x279625984b70ba5 0x279e18b831b0ad1 0xdfc18b8355073d)) (q (w 0x188c38449e986fa 0x200420c88128e13 0x22ac22e888a93d7 0x13bc18e49ed8f5e) (w 0xb641cf431d8736 0x16442e249ef85aa 0x1bb63a386ec93e3 0xbe41be49f38e4a)))) (q (q (q (w 0xa8c0c9829485f3 0x27de07987af13eb 0x27e609a813b0511 0x19d438ac72b0e29) (w 0x27f63a3871093f7 0x150a4ffc51f0ac5 0x61c2b4856306ba 0x189c38d4a018272)) (q (w 0x207c0a688909407 0x281e4fe8702940b 0x1c4c504c73b0cc9 0x17cc4b087109417) (w 0x180c10882a30aea 0x283639285c692c3 0x233a507c38106f9 0x12d42a14a118ace))) (q (q (w 0x246648c84929427 0x1cda50ac9990e4d 0x23d41274a17931a 0x23d40e94a1983a6) (w 0x219423e888a9437 0x287e3998612943b 0x288609780030c8a 0x17120c6c18d032a)) (q (w 0x1cec38941958852 0x15d450582509447 0x17141f88250944b 0x18a430f87250cca) (w 0xfc630187110e26 0xfac128890d0b89 0x180c1f8857707ee 0xfc60f2856687d7))))) (q (q (q (q (w 0x1e2a388c19303a5 0x282c12a4a2784e6 0x1cec36f4a0b8aea 0x289c4544a298e26) (w 0x18543098002944f 0x185618889d28c27 0x1b7a515c4290925 0x26643824a2d92da)) (q (w 0x28c62c785f0945f 0x952519c5910aed 0x28d610882911362 0x94c486c90d0b8d) (w 0xdfc30a837a946f 0x28e60db81a28c2b 0x19cc51dc73b0cad 0x59e0938166947b))) (q (q (w 0x80451fc2ad0569 0x290e09a81371483 0x21c2522c1931025 0x206a523c8a708f2) (w 0x21ca524c82108f2 0x22aa525c8a908f2 0x218a526c87508f2 0x287650e847508f2)) (q (w 0xb7a527c2a30f5d 0x84414b4a518736 0x29560a681d294a7 0x17ca313c6270cf5) (w 0x19ee30184650546 0x4720cac2730329 0x12c42514a578192 0x245c39b44a3825a)))) (q (q (q (w 0x19a252dc29314b3 0x296c2f94a5d8c46 0x8444f687af0546 0x296e07988ab0c06) (w 0xe7252fc51f0be1 0x29862b185670632 0x21821f5c59107d5 0xcec531c86508ee)) (q (w 0x171a532c97d1282 0x299e24987298e52 0x29a61cb81ef0aad 0x136c2e34a6b8c06) (w 0x1a76498869c94db 0x15e2498c2110af1 0x11a42354a07940e 0x210423c883488d3))) (q (q (w 0x298e4be8a6288d7 0x1c4a537c3e10b69 0x26c414847139476 0x29ce38586f294e3) (w 0x29de2888a758cee 0x29e60dc81bd03bd 0x1b8a53dc17d03bd 0x28b45294a5d94ba)) (q (w 0x8441494a7d898e 0x2a060c9850e94ff 0x1994541c73b0ddd 0x1f6423c87cc950b) (w 0x2a261398786950f 0xa42545c27f0569 0x13bc2b04a8d8c4e 0x195632a81ce951f))))))) (q (q (q (q (q (q (w 0x25da377ca3b0ddd 0xd94041897b08ea 0x5341274977943a 0x228423a88909477) (w 0x228c23a88929523 0x228423c886a9527 0x9cc23c8784952b 0x1aa254bca4b144e)) (q (w 0x2a6634186a98e66 0x299a54dc2cb075a 0x1302533c39709b6 0x1ccc34b4a9d89b2) (w 0x20c04387c28d2f 0x29b63018a6c953f 0x17d2550c14304a5 0x8141314aa38a42))) (q (q (w 0x2a9e017811c954b 0x14842aa4aa98106 0x1b8639586e09557 0x98a395c8f7098d) (w 0xdfa556c16902fe 0x13c1bd4aaf85ea 0x263e4c785c29563 0x2ace01780330821)) (q (w 0x103455ac3df05bd 0xdea55bc35b12a2 0x280c2bc4ab9810e 0x280e12a84970cda) (w 0x15e255dc2ef06ed 0x14142a84abd8e26 0x13f255fc1cd0986 0x2b062b08567030a)))) (q (q (q (w 0x732561c2f70821 0x2b1e1298ac591ea 0x1af2564c31305bd 0x147c1f846bd9412) (w 0x2b2e10282669413 0x17442eb82410b6d 0x73425d850c959b 0x1c0c32b86f30aa2)) (q (w 0x19dc314861f0c46 0x148414a86710ce6 0x12ee0c986030546 0x114230fc59112c1) (w 0x26c412846719346 0x268e1b8840a8de7 0x2b3e2628a5d04a5 0x17bc26c858f0ba1))) (q (q (w 0x180c38187370aa2 0x19643718abe95a3 0x18a431086230e06 0x94c33186670cd2) (w 0x534301827309b6 0x17540c384fa8c43 0x1b7426246238ba2 0x1882314c6030aae)) (q (w 0x6740f1466383de 0x1b76043837e8ccf 0x5a232fc9930cbd 0x2ab413346e382fe) (w 0x1e0c3bd80169327 0x294c10886f28ef7 0xc50f86828de7 0xe401a86838596))))) (q (q (q (q (w 0x3b407780c1017a 0x81c1078a20943f 0x174425b8acc955b 0x2b4e26c85d2957f) (w 0x188444c4ad584d2 0x1e2444888951126 0x3ec3d54ad79006 0x2b1412a4ad990ee)) (q (w 0x148422e85f4958b 0x12c42504adb8c06 0x21b423c88a28943 0x1ffc23c880495bb) (w 0x2b8618982fc95bf 0x11be23782d908e1 0x1752238c6d30e19 0x128a386c5d1030e))) (q (q (w 0x9ec4ce4ae3899a 0x2b9e10c826295cb 0x17124cec99d15ca 0x1644488c6051222) (w 0x2ba6489848c95cb 0x10f4575c9bd0e91 0x182c22c8aed8c0a 0x1af41284aef88ea)) (q (w 0x1af61d38211087e 0xc8619083270d05 0xc9e18c831109a9 0x15e22a1c3610a85) (w 0x158a578c511051e 0x14842854af38402 0x2bde276856895eb 0x150a57cc4d90ad1)))) (q (q (q (w 0x150e2b48561037e 0x55c00b81990281 0xd7428e4afb82c2 0x2bf618b892d05be) (w 0x2bfe2f285e10785 0x1102580c2f50821 0x29ec0f14b0388b2 0x2ac602b8ab094f7)) (q (w 0x2c1621f89690919 0xcbc30d867f0d35 0x11c43684b078006 0x13741c8854e88e3) (w 0x94431286b68da3 0x1acc483848c8c4b 0x241e1c2854e8d67 0x2c260ad84f109a1))) (q (q (w 0x1ada585c17d02d1 0x12323a7c6050e9e 0x2c3639c873b0d96 0x2ba2587c7490c09) (w 0x11645744b1188ca 0x1ce439d87489627 0x17bc3a4c6050e73 0x1a3634682ca962b)) (q (w 0x123a58bc07d06fd 0x1b242474b198702 0x1d1e30287450e8e 0x1d163a2890f0911) (w 0x17d235bc6d30d6d 0x1d4239cc6050e72 0x243e30282970c4e 0xa4c58dca590be9)))))) (q (q (q (q (q (w 0x1a043364b1d8546 0x181412887510cdb 0x2c860688273163f 0x2c8e20580310819) (w 0x2c961bd802d06ed 0x952593c2a30525 0xbfc2054b298cda 0xe142474b2b9646)) (q (w 0xddc5928300965b 0x98c01781688603 0xe5c2474b2f84c2 0x256e4ad85f49663) (w 0x1302499c9330c09 0x2c41314b3389b6 0x13440bf85d6966b 0x56c2684b3789ea))) (q (q (w 0x1a1c1654b3989ea 0x153c51785ee8d0f 0x134401982fc9677 0x24a426b4b3d899e) (w 0x1cec5874929899e 0x2cfe14a86738ce6 0xc025a0c4ed0ba1 0x60427d4b438666)) (q (w 0x2d1e2c785f2968b 0xb2a5a4c2470171 0x1d14302468b8d16 0x2a6654c82ca8e8b) (w 0xa4a360c6d30d81 0xcfc58b46738ce6 0x2d2e14c82b4962f 0x2bae3028aeb087d)))) (q (q (q (w 0x17ca5a6c2f50815 0x13b42b04a5994b2 0x2d460a184c2969f 0x17525a9c2e106d9) (w 0xb1c2514b558502 0x2b8e1608ae28947 0x88a250c12d0941 0x49c0b242238256)) (q (w 0x5b6093816c82cb 0x16d21dfc2c5077d 0x12dc2db45b5896e 0x129609684a48b6f) (w 0xf0a17ec2c105f9 0x4a40cf43c3858a 0x68609481a0833f 0xef20d1c1290345))) (q (q (w 0xb141e043bd858a 0xf1616283c48783 0x8920b5c12702d5 0x12cc4a342258256) (w 0xbfe16082fe928f 0x8822d9c4b70b65 0x4ac10f42218256 0x16e625b85b8843f)) (q (w 0xd0a0d2c1290349 0xb0c1a043438586 0x24b6161892c8683 0x13fa27dc4b309f5) (w 0x12d42a244ff8966 0x13f625984fc8a8b 0x27824aac12b12a9 0x1f454f49e18256))))) (q (q (q (q (w 0x29be25b8a6e953f 0x2b8251cc1291471 0xb1457f4ae18582 0x2426306890895ff) (w 0xbb22d0c4af0b41 0xaec19742ed8572 0xcb615d832c865f 0x13aa274c4ab09d1)) (q (w 0x12bc2d144eb8956 0x167e257859e8b47 0x14ba299c4ad0a65 0xaf41d6452f895a) (w 0xebe15e83ae875b 0xbaa0a9c11f02a5 0xae417442eb8572 0x126e092849a85d3))) (q (q (w 0x127224cc1250931 0xbc418e449d824a 0x6563078194863b 0x2c0a333c07b0ccd) (w 0x184449e4b0388ea 0x253e306894e927b 0x221a4a9c2c112a5 0x48c10b4b579512)) (q (w 0x2ade4d58ab6842f 0x2bea4cec0131339 0xaec5834afb8252 0x636090818c960f) (w 0x2c4a190c2bb0641 0x11d45824b1388ea 0x299e3088a66960b 0xa30cc6190005)))) (q (q (q (w 0x185c001461b8c36 0x185e322812e8007 0x4ba322c647025d 0x192c09746478c92) (w 0x4be326812e8c93 0xb2a0dac6530369 0x1a24165464b8d0a 0xc3e34a830e8597)) (q (w 0x1812240c6c70901 0x1d34302464d8ea2 0x18fe39d863e8c0b 0x18ea318c70b0c61) (w 0x1b4c320463b8da6 0x18d634086348c83 0x190a31ec6810c79 0x1ccc36b46438d02))) (q (q (w 0x1a06399868e8ca7 0x192a322c7350c89 0x1c8c323464b8e6a 0x1a1639186868c8f) (w 0x1922001c7010005 0x1c0416546498e02 0x18e636286388597 0x1862343c6c50d59)) (q (w 0x1b1434546198d8a 0x18ae33f862a8d13 0x186a316c67f0c59 0x49c00b461b8cfe) (w 0x4ce0998016824f 0x5a096c12d002d 0x4ac00b41298252 0x4c609880168257)))))))) (q (q (q (q (q (q (q (w 0x5a33fc7c9002d 0x1f8c00b468b8fba 0x1a563f780168d1f 0x5a356c7eb002d) (w 0x1fcc00b46c58f3e 0x1b4e3f380168d8f 0x50200bc759002d 0x3c0a040098012)) (q (w 0x4e0098140801f 0x126a0a0c7cb0281 0xafc24c449b857e 0x127615f849c8933) (w 0x126224dc4a90935 0x12a424e44998952 0x1b5e42387de893b 0x1292380c2c70941))) (q (q (w 0x6044a344a58962 0x4b6163812c8e17 0x1a2a15bc2b70cfd 0x211c0a0467f908a) (w 0x1a2e4be89828283 0x1a52347c84b0d1d 0x214c356469590ae 0x1b163d386c48d5b)) (q (w 0x1b4a363c85b0d8d 0x1d8400b46d3909e 0x1c8e3058b12802f 0x4a35ec47b0d79) (w 0x26f458747338492 0x1cee4de869e8e6b 0x2c9a3a6c2a30ce5 0x24095475181f6)))) (q (q (q (w 0xc945764759801e 0x1e7e1b085668ec3 0x138627084e31239 0x1e9e00380b11325) (w 0x143a3e4c9330aa9 0x101413147cb851a 0x1f7e19883008fbb 0xd0a3f1c6b10885)) (q (w 0x1f9e1be837700a6 0x15842b481bf1425 0x1fbe53986048fd7 0x1fce406880f15ea) (w 0x1cd607d87350881 0x3ec2fa896f0881 0x2d02422c2a308ba 0x148439c48478b4e))) (q (q (w 0x24cc2a74739901e 0x215e05883be9097 0x1f0a4a3ca2f0be1 0x260e00780130012) (w 0x412576c0df081d 0x1ce44064b13800e 0x87406a82628e73 0x2d662768542964f)) (q (w 0x203a493c205124d 0x9a45a54b5b8a42 0x1f2629087c89697 0x10425aec17d04c1) (w 0x26642f94b5f85f6 0x1cc173836c96c3 0x2d961d5832096c7 0x10fa5b3c2e106cd))))) (q (q (q (q (w 0xa1c4c1496f92de 0x17ca5b4c809050a 0x25be15180fb12de 0xa8c5b0cb61161d) (w 0x144e9837c96d7 0x15c421f4b6d80a6 0x26f45b7c5f30ea2 0x242c587873712da)) (q (w 0x17ca5b8c0fb0546 0x3441fe4b738ae2 0x2dde015812696eb 0x1ba25bcc58f0ae5) (w 0x1a2437e46e98d12 0x1ad2297c52f16f7 0x14c3e146b594e6 0x2dfe0108a2096fb))) (q (q (w 0x24724b7c45d12dd 0x1f0a5c0c52d0a56 0x10325c1c1030202 0x14e42b14b858742) (w 0x9a42c785d4970f 0x96c2064b898be6 0x117407d8b6e9717 0x2e3614085d696df)) (q (w 0x287a3d3c0b70f4d 0x2e463988b8f8c7a 0x10425c9c2e10821 0x20244c14b95805a) (w 0xebe54c83ae9307 0x2394176c02105d9 0x134254cc38506d6 0xe143a24b978286)))) (q (q (q (w 0x8430d86928e8b 0xdac54c83ab007e 0xe1421e844111ca 0x2e6624a85789533) (w 0x110a37fc61d0dfd 0x116c3d04af195e2 0x2e761d0840a9737 0x2c41e14b9f85c2)) (q (w 0x133a5d0c40f0816 0x1df25d1c2f309de 0x2ba44098ba58852 0x2ea62ee8814974f) (w 0x2e9a5d5c0c90819 0xbcc2674bad9736 0x159c18c8562975f 0xdac17683669763))) (q (q (w 0x2ece4b1848c85db 0x17042e382310b41 0x2ed623287a08b43 0x200c2ef8bb7902a) (w 0x177c4014bad975a 0x2eee2ef88149773 0xeb25dec3851229 0x2efe2ba85730146)) (q (w 0x2d7a5e0c3850921 0xd242854b5f81c2 0x2c342f9434986a6 0x2c365d68ba686a7) (w 0x2eb626b831509a1 0x103a5e1c4650919 0x2cc1314bc585f6 0x2c365868804978f)))))) (q (q (q (q (q (w 0x15aa3e5c7cb0881 0xb941fd4bc98a3e 0xb541888ba09797 0xb541798ba0979b) (w 0xb4c27787ea85e7 0x2f460f289fe979f 0x2f125e9c58f0ba5 0x3742074bd581ba)) (q (w 0x2f6637484e897af 0x17d25edc2810569 0xa8c4ad4bdd92b2 0xe1c3ad495b88ca) (w 0x2f7c5da848e97bf 0x2054402893b12c6 0x133c0198164976b 0x8dc1114bdf89a2))) (q (q (w 0x58c5f0c26704ca 0x2ee45da4be381b6 0x103406b87c29773 0x1ac5a94be59646) (w 0x24b25a9c11d081e 0xe742b04be787b2 0x2fae27b82de97d3 0x2fb6216842b05bd)) (q (w 0x2eba5f7c4f3099d 0x3845e24baf89e6 0x133c1898b3c978b 0x2fce1f28acc97e3) (w 0x23ae1ef835b11d5 0x2fd616a84f71599 0x13445ef83b11715 0x2cdc5668b3d0bae)))) (q (q (q (w 0x2f625c5c4ed17ea 0x9f42e94bd982f2 0xc645664bf78b5a 0x186c34d4bf985aa) (w 0x1d2c38a85728d37 0x102c17088e497f7 0x131221dc3a10876 0x9f42ea4bfd89b2)) (q (w 0x300659b898297ff 0x2dc64088b710f41 0x2ee440a8c0388b2 0x175a602c5dd100a) (w 0x4dc2db4c078506 0x15bc59d4c0989f6 0x203c3f983850a42 0x2ee422c8761064a))) (q (q (w 0x1a0a2b7c80d1022 0xb9c17180450a4e 0x125c26085110a16 0x2c0c2b784ed1016) (w 0xeac36086e11506 0x24ec3a58b0f0746 0x1f043fd88070ec2 0x20341928811161a)) (q (w 0x15be26c8bb908b2 0x147c2908be9101d 0xb5416c858f0bde 0x242c39b8acd0ba2) (w 0x203458683651012 0x20542b78bb908b2 0x2a622b7cc05100a 0x1d843a283a7060a))))) (q (q (q (q (w 0x13b440788e51736 0x2c343e087fb0972 0x1b043528805064a 0x2ee4602880d1276) (w 0xeac30d46839022 0x11543468af1032e 0x1f043fd880708ae 0x2e743b043ab8a22)) (q (w 0xb9c17188010756 0x125c26082e105ca 0x1c5454186831016 0x1d2c58786c10dc2) (w 0x203419288111276 0x13644028bb9180a 0x110421d843c8d07 0x2a6629e8c008877))) (q (q (w 0x15542a7830717b1 0x2a64407838511ca 0x16ec3fd88070a3e 0xe045b34a998972) (w 0x2ee2578c561099e 0x203a581c8051736 0x2a6421d8af195e2 0x200417982df068a)) (q (w 0x1a9436083a70746 0x242c49d87610e06 0x129440884371012 0x301440683250ffa) (w 0x16ac58188051772 0x2c3434185d10b5a 0xa3c2ba443b8ade 0x110428885d10b1e)))) (q (q (q (w 0x2c3c36087151506 0x202c24b893b0e96 0x2c343418b030876 0x301440683251022) (w 0xe8c5b2443b9772 0x1a0e20987228adf 0x1d1254ccc031771 0x2ee4276880f1736)) (q (w 0x1d16586843b0826 0x2bc2581ca991751 0xb844c188e50a82 0x2fb45fb84cf1672) (w 0x10ec58688090ffa 0x1a943a28a99102a 0xd945f84a999276 0x1ff425287450876))) (q (q (w 0xe042b44af19606 0x5f44728367101e 0x133c2688bdf05c2 0x24ec3528af11532) (w 0x1d143fe8b03094a 0xc94581880c8e8b 0x1d164028bb90e8a 0x2012472c3a71795)) (q (w 0x2a6648586c9091a 0x10ee21d8af18826 0xc9417382e30755 0x7c1d54b03892e) (w 0xd9c1b784c70706 0xc9424b843b1606 0x1c545418c05101a 0x2c3c35286c10dc2))))))) (q (q (q (q (q (q (w 0x1d14405893b0e96 0xeae4088bb9100a 0x159a21dc74f11c9 0x16a45ff47458702) (w 0x2c0e59b8bde8e9f 0x260a586c317179d 0x176c5da4b378a7e 0x127c5d743ab8756)) (q (w 0x2ce61518b6e893f 0xb7a5b2c18509f5 0xbd42674b678a6e 0xddc189830096df) (w 0x1a4c16482ea973b 0x11c04e861b160e 0xfec21e843f004a 0xe845f242c987fa))) (q (q (w 0x125c2604693887a 0x2ea6170880b160f 0x2c1a5dac37712e6 0x2ea42054b0785c2) (w 0x17525d4c3a1169a 0x2da44c18bb98b5e 0x24ac2074bcb83fe 0x2dc440a492b85ee)) (q (w 0x2f3e2d5862296e3 0x2ed418f8ba90879 0x260c0d3861c9753 0x1fe426e82830d1a) (w 0x15841058211101e 0x1f043fd88070bee 0xe8c1a285ad09b2 0x15cc2ba82df02ea)))) (q (q (q (w 0x125c17082ef098e 0x163c2d5880b1742 0x13642e885d716de 0x177440684a51752) (w 0xeac3ff88090ffa 0x24ec3608b71086e 0x20443a587150dc2 0x2dc616a8bce8507)) (q (w 0xa0c5d4c3810e8d 0xcba141c80515e2 0x5a2197c87d0d2e 0x168a34bc4f909da) (w 0x2f3e2b98579045a 0x2ba45ecc41b0ef9 0x2014141880117cb 0xcc458c8bb48507))) (q (q (w 0xb7c26c86c90dc2 0x2ebc5b7890b0e96 0xec42f2880d094a 0x20243fe8801169a) (w 0x2ebe1d587ff1022 0x2eba5bac41b16e9 0x200c578880517ca 0x1fac5ad4baf8506)) (q (w 0x2b342c782d90bde 0x205440688090ba2 0xb7c5e5856696b7 0x142c5fa84f90a3e) (w 0xddc18f83310fe6 0x2d6c26c84c105c2 0x1ffc40487fd102a 0x242c39b84970756))))) (q (q (q (q (w 0x2c3c541874b0dc2 0x17942ef8811101a 0x1b2458c88031016 0x20141418baf1216) (w 0x2df41be428395e2 0x1fce17a89731256 0xbaa5adc4710aa9 0xbae1fe83fb004a)) (q (w 0xbd43f980b1081d 0xe9c16447f3969a 0x2df64f78ba08593 0x2e824f5c9eb15d1) (w 0x1f0a5d7c2d505de 0x25642f94bcb9256 0x2f9606c8b0092b3 0x2ba25f4c5910be5))) (q (q (w 0x192c3484ba5974a 0xa0c5d388048c97 0xaac15489828507 0x2e9e16a846c8d23) (w 0x138e27181490985 0x5925ffc31f06f5 0x7942a84c018056 0x300e2e982b509b2)) (q (w 0x167e344871f0b3d 0x1fca602c3571569 0x2f644004b199632 0x1ffc20989131632) (w 0xc8c2cf4b198756 0x1b442f787cb07a6 0x1c0c39b86c11506 0x242c49d8b0f053a)))) (q (q (q (w 0x200c40685210e72 0x1fec40385e30bc2 0x202c40a880f0ada 0xf4c2cf47399632) (w 0xcfc1bd43d38466 0xeec06c840c8f97 0x17d41e985ee9633 0xa0c39c8a9887a7)) (q (w 0x1ce614185db100a 0x1ce639c8ba51009 0x2e9619a807d06f5 0xdda5ecc3d9085d) (w 0xe645284c0b8666 0x2d342c08b6e981b 0x1632607c4ed1682 0x169c20685d504b2))) (q (q (w 0x2e945e542598766 0x13dc3f54bcb8732 0x2aea608c2df0736 0xeec2064abb8736) (w 0x2d0e1698b429827 0x1fac2d48183166d 0x2d042eb85610ad2 0x178c1a14b3789da)) (q (w 0x304416a830116da 0x1f0c5d28c1096db 0x12844048b1904b2 0x204c2f08c0f0ffa) (w 0xeac3ff84131256 0xeec28188f09257 0x200c5d28bcb0d26 0x147c2b084d90bc6)))))) (q (q (q (q (q (w 0x201c247830b07a6 0x1cdc364856d0ff6 0x1b8449d86c11216 0x2034607880b0e96) (w 0x1ffc40984130bc2 0x2552281c3450756 0x10342ea858d015e 0x30441d985a70d27)) (q (w 0x2054404892b0a06 0x303c3fe85e10942 0xeac3ff88130826 0x169c12c86928a07) (w 0x140c1cc8c110766 0x1ff460785e10942 0x204c1d587ff1012 0x6404842598826))) (q (q (w 0x1d6c30d8063003e 0x1f043fd80ff01f6 0x13640f284c50c56 0x15842b383a907da) (w 0xd64294843d0882 0x1a341e98803063e 0xb4c1a287df0602 0x15b43fd88070ffa)) (q (w 0x202c4008415082e 0x1cdc36086e116da 0x242c49d874b0c5e 0x1ff42f0880d166e) (w 0x104c12c88151012 0x2ea41d587ff1026 0x1ce414188051532 0x303200cc2830bb6)))) (q (q (q (w 0x1ff45a687f30766 0xa8c3d040639012 0xe04560851f0bea 0x9662dd8809091e) (w 0xb4c180c2ef0fcd 0x1cdc24782590702 0x178c2f0890b0d92 0x20541d587ff00c6)) (q (w 0x87e11c821e80c7 0x18e03185bb13d5 0x17843f383150fd5 0x9661cd82d30bc6) (w 0xa0c4028af100c5 0xa0c2ed80190e72 0x1abc35d82c88033 0x1c7a031c48d0d92))) (q (q (w 0x106424842838d12 0x10441ba84508593 0x20145db80188757 0x10561ec83c287a7) (w 0xbd420780b11699 0x2d40568b00882f 0x20145cd88028a07 0xc6c49440198032)) (q (w 0x1c942e0462b899e 0x1a4e35b87188c5f 0x59238cc2f117dd 0x177c00c473982fa) (w 0xd641bb401987a6 0x24f4238855687a7 0xe9c1fe47c1872e 0x1fce1d383fa8fbf))))) (q (q (q (q (w 0x23c621e86b10801 0x982495c96b0529 0x3ec21f49eb840a 0xe9c49d86c11533) (w 0xac42e4860095e3 0xad259bc5670ac2 0x17f45b485d30ab6 0x11022fbc5f70a7a)) (q (w 0x1e8436480fb0d76 0x104c59b84530916 0x204c30588150bee 0x2db6308880f0c1e) (w 0x2da45cdc5ad0ba9 0x260c3ad838716da 0x159c2b0818503fe 0x177440683250bee))) (q (q (w 0x1844407860f1026 0x17625b6c60b102a 0x8045b489830b5a 0x17662b085690a7a) (w 0x173c27c86910569 0x16b43004ba58abe 0x2bcc0ff86911306 0x1ff44758ba50ac6)) (q (w 0xe725d2c5f71012 0xad42e5860106b6 0xc642af84f90d22 0x7fc5b44bb78bee) (w 0x2e945db85630bae 0x204c3ff8b6d0bee 0x2054308880f0c1e 0x174a3ffc8050c16)))) (q (q (q (w 0x2da44c18b6d8b5a 0x200a5dbc1ff0402 0x2cda3ffc0190ffe 0x1c742d14b378bee) (w 0xe8c1c985750596 0x1fe421f848b0422 0x99436089631446 0x101c37286df01f6)) (q (w 0x2e745da87a102d2 0xd141ab8b2506ee 0x202c16f8227092e 0x13b427b89830eb6) (w 0x61415981ff09b2 0x17dc40885670ac2 0xf7c2ee880d0bb6 0x20243fe8b3708a6))) (q (q (w 0x204c40187fb100e 0x203c30588150c1e 0x204c5d284130c22 0x203c30588150c1e) (w 0x2e6c4c14b258c22 0x13e42b381ff16d2 0x18022ecc5d90bee 0x17de2fb870d0d22)) (q (w 0xb841288a5d0981 0x1a4655b840b0192 0x2004386c0d10d79 0x1fe43be82110d22) (w 0x9a4140849701f6 0x1754408880d09b2 0x20242ed85dd0ba2 0x17dc1ed87a108a6))))))))) (q (q (q (q (q (q (q (q (w 0xb7c2d58b411016 0x2c942ec83990736 0x182c409880f102a 0x20243fe860f0c22) (w 0x20143ff88030032 0x643058bba8bb3 0x13b426740198bb2 0x6600c88048bb3)) (q (w 0x175a348c5e31599 0x186438f47ff850e 0x2c960f282b48e3f 0x2f742464b378532) (w 0x2eee1f085b6974b 0x2d6c49e4bcb8ba6 0x9142e94b5b872e 0x2fbe2db85d297bb))) (q (q (w 0x17d21a9c46506a5 0x2c40934c0f8546 0x1b2449e4c11805e 0x112c1bf4c159216) (w 0x306656182f7182f 0xbdc20783d9125d 0x139c5c04c1b9586 0x10a457444e589ca)) (q (w 0x4c00787c6983b 0x75c39c4c1f904a 0x2460f47398056 0x30862af81e0983f) (w 0x7dc0ef4c238992 0x133c2f184a4984b 0x30a62f28828984f 0x30ae53d816b03c5)))) (q (q (q (w 0x26fe3f983a7137d 0x30b60f08a3903c5 0x7724acc59112b1 0x14542b34c2f8346) (w 0x124c28f87449863 0x1cbc4cc89630bde 0x21c1be45ef8e4e 0x1d161ec88568e5f)) (q (w 0x239242bc3550685 0xfea3f1c3a70fc6 0xdaa619c4430d62 0xb5421949bb9376) (w 0xa0c2d044318862 0x10ce4128c1e8507 0x7722d0c18102d5 0x7bc0e74c1f82ae))) (q (q (w 0x30de07d89f4986b 0x2aaa61cc14303c5 0x1cdc33d4c3b8e12 0x13c2284c3d922e) (w 0xcf41bb837f11d6 0xe5c4da8aa2987f 0x2fce5f985d0936b 0x30265668c090c45)) (q (w 0x26d2620c51f0a19 0x103a621c2a308ca 0x942622c40b1822 0x177c4554c478422) (w 0x297652e84c69893 0x312e09a81f713bd 0x31362c882731449 0x19a42e8891f1539))))) (q (q (q (q (w 0x289651282510b1e 0x2a762298a4f0be5 0x73a627c55f03bd 0x197c0e84c519032) (w 0x1952629c6030cbf 0x288232acaab0326 0x95412780cd04d6 0x57c524878b0422)) (q (w 0x7cc0f884d10286 0x153c555832909b2 0x19b44dc870906d2 0x2a8c3a187370e7e) (w 0x20fc30183890a42 0x25fc03587d7113a 0xbfc170809b0ed2 0x129456e8a4708a6))) (q (q (w 0x293415185e30bca 0x40422887af0bbe 0x35c20684110626 0x20403d8a870772) (w 0x21c50e81c90d16 0x7f42b343299082 0xb7c1b08329114a 0x4042288ab707be)) (q (w 0x1034189889f1082 0x2a1c1dc80d70822 0x1a2c0438a1d00f6 0xe72194c0810392) (w 0x7f439fc569129a 0x35c20684110626 0x20403d8a870772 0x7243458087143a)))) (q (q (q (w 0x315e1aa839c98ab 0x10d262cc5e50681 0xb6462b82ff169e 0x10441898c5906b2) (w 0x2a1c1dc80d7081a 0x28740e4868b0102 0x316e194807b010e 0x17d4073810b0125)) (q (w 0xa8c12a824f0526 0x29243c587af0422 0x7940ee814302be 0x1c0c2878aab0312) (w 0x19b43138a831332 0x1a9c34f89b90c6a 0x22941c4852106d2 0x178c56e8a4718b6))) (q (q (w 0xca418f8c59066e 0xc4c2ef82ff149a 0xee4208840d05c2 0x2a1c3b48a1d01ae) (w 0x25fc04080870d16 0x724301806b00f6 0x35c080811c8127 0x30b42258ab28217)) (q (w 0xcdc54380dd023a 0x2874531810b0672 0xcde2f28c2c8653 0x42c0818a871566) (w 0x11340498a63143a 0x293c5264339943a 0x2aaa1b4ca1d0bbe 0x7940fe88a50712)))))) (q (q (q (q (q (w 0x25b4148818903be 0x180c33486650e12 0x30ec33b444b8126 0x62445282910712) (w 0x7840f181e503fa 0x2b7422582550286 0x180c2ef85e5149a 0x32450e88650126)) (q (w 0x1da453180df1492 0x178c523821106d2 0x47406f8a49143a 0xce653180930672) (w 0x1f6220ac415081d 0x2bc095444b81ba 0x38c4db89ee8c6b 0x7840af80e28d17))) (q (q (w 0x274a4dbc31113a6 0x24c20483c10d16 0x7f44f7468b8622 0x174462688a89877) (w 0x22842d08211092e 0x37c17a878b1042 0xf9461d81e1136e 0x11441ad88eb08e6)) (q (w 0x228c45388ab0d16 0x2ae42f285e30bbe 0x1f6419e81030dba 0xce40498841113e) (w 0x2994616468b8192 0x374018802f0dba 0x157c61349b7800a 0xdf451c8c2b13de)))) (q (q (q (w 0x9541518a709473 0x178c45382110f5e 0x22ac51c81df0312 0x208406488410bbe) (w 0x2994616814301aa 0x26dc345800d01ae 0x68a51cc0930672 0x30b4615816b026a)) (q (w 0xb7c18c8c2694e3 0x210444f837d1472 0x35c5328a710662 0x26dc345800d01aa) (w 0x92251cc0930672 0x1ebc00982a31462 0x77c15882b303ea 0x2294290850f0312))) (q (q (w 0x199453989990fd6 0x229c10882550cd2 0xdc42ef85e31156 0x29c40ab8a390996) (w 0xcc44518c2d0286 0x227c301831f14ca 0x2bc06b800d0192 0x1a2c06a8821014a)) (q (w 0x28e60498339136e 0x2fcc4548a2707d5 0x229c45584cb0422 0x177c47589d3185a) (w 0x114418885e50bc6 0x208451c86dd1572 0x2b405880d510f2 0x26dc345800d01ae))))) (q (q (q (q (w 0xce40498841113e 0xcc22786dc815b 0x4043ec83eb866e 0x24c056811d0206) (w 0x15453840ad8672 0x215c1be468b9856 0x10d251cc6dd10af 0x309e16c8a658502)) (q (w 0x31662b181bb0025 0x22940fe827b03be 0x131c479872514da 0x1c2c2c688a7092e) (w 0xb7c5f683e11152 0x24c420889f184e 0x2a4417782e10286 0x2b44a0833905ea))) (q (q (w 0x1034209826902aa 0x1a2c05980b504c6 0xbdc17a81270942 0x250419c88411472) (w 0x228c049811d015a 0x98c4f085d298b7 0x13ec31488fb0566 0x7f462ec1e5114a)) (q (w 0xb8417a816b1522 0x254436e81df14f6 0x2ac402b80550702 0x50c62d8005001a) (w 0x47405689410672 0x1546164c5b8126 0x47462d8c5f83c6 0x157428e4c5b8126)))) (q (q (q (w 0xe042f08c5d15c6 0x5ac54882e10286 0x1b740ef8a7b05ea 0x15c02a866712a2) (w 0xce4002800d1562 0x24c08e80ad1282 0xacc131455d98b6 0x140c0598c2b15c7)) (q (w 0x250419c8841024e 0x77c2ae811d015a 0x2f9c2074c5d8126 0x1b74630c37d17cf) (w 0x2bca631c2f71586 0x277a632c9ef0a2a 0x1c2c4f78c650a2a 0x2e02632c89f0856))) (q (q (w 0x137c26e82350182 0x131408985f30bea 0x245c48f86410e6e 0xa8c14a86770cf2) (w 0x1e2c2ee898b13da 0x1f5c44e883f0c06 0x31944a988a50f5e 0x6240a18c5b01e6)) (q (w 0x140c5488c5d03aa 0x2d420882e1081a 0x157444f8c63024e 0xce4049811d1082) (w 0xdea060c0ad1282 0x316c62e80c10a36 0xce4056894118c6 0x1cca060c89f0126))))))) (q (q (q (q (q (q (w 0x163c0fc82b10566 0x17842ee88a714b6 0x29c0db82671042 0x1f640f081e30166) (w 0x316c2ae8c630182 0xce4049889f023a 0x262a060c0ad1282 0x189c2ed82950546)) (q (w 0x155c379870f114e 0x22942eb88fb144e 0x7e40fe82b309f6 0x222c30187af01f6) (w 0x79406f88210192 0x101c17782f50312 0x16455c83810dba 0x35c3ec81e303c2))) (q (q (w 0x3044db80ad1282 0x262a0dbc0930672 0x229445185db15b6 0x6240ef81fd0bc2) (w 0x24c4b68999052a 0x3244d98211114e 0x1ebc07d81b70286 0x30406f88211116)) (q (w 0x27a22aec0ad1282 0x7d4615899b05ea 0x1b72379c1d503fa 0x66402c899b080e) (w 0x9a451386f303be 0x229c2ae866504a6 0x35c3ec89b30422 0x3ec0498339136e)))) (q (q (q (w 0x6dc0a187af1116 0x2b44a080df1042 0x2df22aec0c10192 0x7f417a837d13d2) (w 0x294c0c481df1856 0x84412a866512da 0xa8c45585db114e 0xce44db80c90aba)) (q (w 0x30406f88210126 0x3ec0db81431282 0x24e056888b0f5e 0x1034056c31305fd) (w 0x6de1dc80c18822 0x2aca0d4c1a91441 0x4740028337089a 0x20423b886101ba))) (q (q (w 0xcde0498479143a 0x2aac2328a2f1545 0x177c52683398546 0x1ea43b1886f072e) (w 0x7940ce8add03fa 0x42c0f081e30f9a 0x11dc23c88610c06 0x157619b8a1d0126)) (q (w 0x21bc2f289b515b9 0x119450e860303fa 0x1bce04984790f52 0x21bc52584ed18a9) (w 0x124c33d83970b22 0x19e448b89630e6e 0x1bcc0ee81890522 0x29343d482a308ca))))) (q (q (q (q (w 0x104c18982ff0bbe 0x1d8c1dc8411081a 0x157403d811b150e 0x11e443086030422) (w 0xcdc50e809308ee 0x157650e85e3148e 0x28740818101150d 0x180c62187a88de7)) (q (w 0x1cfc437473388f2 0x29342f28add0e66 0x1d8c17f85df0996 0x10340eb84130626) (w 0x35c1dc810b0822 0x11dc23c8861024e 0x15742358a1d0126 0x2a5c4f8473f866e))) (q (q (w 0x15824cdc6031496 0xd841ad8b590b42 0x266c5f6832908a2 0x84412a898d0e4a) (w 0x287443485e3148e 0x15740a1824b08d6 0x101420985e90192 0x24c23b847910c2)) (q (w 0x1bcc39f807b023a 0x10a44cd4329866e 0x132c595499b9496 0xe741d887eb0816) (w 0x27c62358a1d05be 0xb6434884ed0b41 0x1c944cd8bf513e2 0x291c1088255131a)))) (q (q (q (w 0x287443483290bc6 0x3242ae81430496 0x1cfc03d811d0f0a 0x11dc43083370de6) (w 0xca62f4809308f2 0xa8c12a8a171545 0x178c52387a90422 0xca443787330906)) (q (w 0x50c50e86030ec6 0x1ec08e80c90aba 0x11e419b86f30e7e 0x299a194cadd0126) (w 0x177c43a43378852 0x24c23c8a1d0652 0x1142194ca1d0bca 0x10d416c83df0682))) (q (q (w 0x57c13284d10b9e 0x1044206831305fe 0x1ec04089a70772 0xca452480df023a) (w 0x24c23b847910c2 0x28742f285e3094a 0x574616448388d6 0x292408181190de6)) (q (w 0xca650e85e50652 0x120a2aec15f04c9 0xd6c22843298652 0x157c4f7839f0782) (w 0x178c0f084a509a2 0xc444e9815f0bca 0x257419e86dd1572 0x37c06a80db1072)))))) (q (q (q (q (q (w 0x21c08e809308ee 0x38c08e43c18652 0x21c00683c10907 0x7f41cf46918652) (w 0x1a44204845106b6 0xc44043811d03c2 0xca419e86dd1572 0x5fc2ef8a3e8d23)) (q (w 0x5ac0cc81d5026e 0x1b7404382f51856 0x3434880e3067a 0xf041948087023a) (w 0x220c0fe81de8d23 0x26641488aa30312 0x50c12a866512da 0x30b444082110546))) (q (q (w 0x177c44484650bca 0x32430188850f56 0x47434883c1103a 0x24c23b8329010e) (w 0x49c0f143c18bc6 0xb0c36e47338252 0x42c399473f8582 0x1cfc04386910782)) (q (w 0x21c08e89b70652 0xfac39943c18652 0xf04081873f0202 0x318a1e0c329010e) (w 0x98a1f5c08701ba 0x146c5388343184e 0x26740ef469185de 0x1034348899d9856)))) (q (q (q (w 0x140c05980b50822 0x21c08e80570faa 0x223c23b887707d6 0xca404984750782) (w 0x9ec62c839e8d23 0x7546138bed09fa 0x1cfc133826302aa 0x2d4206899d05de)) (q (w 0xbd43ea811d0166 0xfac3488ab90dba 0xf04447847710ee 0xca4043809308ea) (w 0x294c2328918936f 0x17842ee88971316 0x6244db881f0d16 0xbd40798603133a))) (q (q (w 0x1a4455c83810dba 0x2d420684130f5a 0x47444783eb0faa 0xf0443b8329010e) (w 0x1a2e049847708ea 0x27bc27d85d30869 0x98c4f082b303fa 0x29ec00682ef0566)) (q (w 0xfac36e82f51856 0xf04447847710ee 0x1540ef809308ea 0x1a4455c811d0d16) (w 0xf0a48cc329010e 0x77c00685891876 0x1a2c02a86911572 0x10341948087023a))))) (q (q (q (q (w 0x11d41e088771232 0x77c571809308ee 0xbd434580551856 0x21c08e86910dba) (w 0x223c23b887707d6 0xca404984750782 0x5ac17a86dc8d17 0x7840ef817f00b2)) (q (w 0x1646154691810e 0x24661be837b05ea 0x9cc2148b9114d9 0x13ec1a285d71132) (w 0x7f43d6839f112a 0xbbc20382b303f2 0x2a4461580590dba 0x32441d87d3111a))) (q (q (w 0x1d9c01e881f0f12 0x37c06b87d51232 0x21dc44783eb0d16 0xf04194808708ee) (w 0x2dba4cec09308ea 0x2f3418c840b0b0a 0x24640fe839f13d2 0x1b7419a808701be)) (q (w 0x35c3ea899d05ea 0x11dc43b83eb0d16 0x24c23a83c1111e 0x176c4c5499d8652) (w 0x27c62ed8a3e936f 0x84424b8a5d04a9 0x5ac09b89f1112e 0x1b74170894505ea)))) (q (q (q (w 0x6740cc80591126 0x7840ef86910286 0x207c0648087133a 0x1a2c06b87d501be) (w 0x223c23b887707d6 0xca404984750782 0x37406b87d48127 0x135c0c08164833b)) (q (w 0x64c0e64165899e 0xf060c988a28653 0x229c1f5c5e11145 0xa5410881930d17) (w 0x1a4604988050526 0x29221e0c5e50781 0x1b76102821104ce 0x73c4ceca3d0521))) (q (q (w 0x285e17a84d693e3 0x25c252dc2f502c9 0x1b4a52ec2a30bbe 0x247c26384970bca) (w 0x297652e82930cee 0x29f2533ca2d098d 0x2972538c193092e 0x104252ec14d0422)) (q (w 0x29743474a7d982e 0x1a5453e82e105ea 0x1b144d387c70bc6 0x3cc08181011706) (w 0x29c60a68a7094bb 0x147c4c584651639 0x29c4449851d0bba 0x11d440186030422)))))))) (q (q (q (q (q (q (q (w 0x88c1314a7d8126 0x2f840b4813702fe 0x128c53e881f150f 0xdfc170894505ea) (w 0x15c02a80f307d2 0x29744d284750f5a 0x29f62b68093022e 0x303a571c1ef0ecd)) (q (w 0x147c2ed898b08ca 0x1d9c0f788950ac6 0x73426281e509b2 0x245c4bc891f0e6e) (w 0x24c40186030cee 0xfa423a894505c2 0x2c744fa89b6963b 0x200c07988930326))) (q (q (w 0x17844dbc09308ea 0xfa41bf8945029a 0x11d43d6880300ae 0x2c76049811714ba) (w 0x176c24984651315 0xa043c488990852 0x81414b867912c6 0x64c0a1826704ca)) (q (w 0xe042f08893136e 0x3cc3018ab106fe 0x207c3d6880300ae 0x24c08b8a5d163a) (w 0x11d453e889708ea 0x24c08b8a5d134a 0x29f61518ada936f 0x29f456dc5db1155)))) (q (q (q (w 0x81414b89170e6e 0x222c0798a871326 0x64c25c88a50f5e 0x45c52e89b7100a) (w 0x24c4714a7d8126 0x229c25d8ada963b 0x73432b896d14a6 0x64c53e8821029a)) (q (w 0x24c3d7880501e6 0x12ee4db88a5163a 0xd7448b8bed15a1 0x84428e87510a3e) (w 0x23ec2f088a70946 0x45c4d5814d0c52 0x12e458e8093100a 0x17845434a538702))) (q (q (w 0x262c4f68a531042 0x1544c481170126 0x12e43d7888b00ae 0xb842ee89a51562) (w 0x15c25d88a306fe 0x24c08b8a5d134a 0x1a4225dc9b7114a 0x1474410851f1636)) (q (w 0xa8c2f084a3150e 0x180c2ee898b13da 0x15408b80f30126 0x1a464d287af00ae) (w 0x30dc22e82a31635 0x29c44104a538c06 0x45c07988a7150e 0x288253ec093100a))))) (q (q (q (q (w 0x131456dc14f028e 0x44c05f80bd09c2 0x22a43c5891f0c82 0x19dc33c85290a4e) (w 0x30dc1518a530856 0xecc4c589ed081a 0x1a444518a7d0bb6 0xdfc4a982e1078e)) (q (w 0x2abc54884bb1562 0x1f5c402888b0f5e 0x15c4db883f113a 0x262407989a5007a) (w 0x12ee049811714ba 0x163c61b82a314b1 0x176c2c6898b13da 0x140453884a1114e))) (q (q (w 0x24c4028a910c06 0x93a348c7af1116 0x259c3c5811301ca 0x26cc33c86750c82) (w 0x178445382110ea2 0x222c079845d0546 0x26de0498805029a 0x228c4db85dd1155)) (q (w 0x3cc3d788210d22 0x24c4c98a911356 0x1a4608b841105c2 0x24724dbc5dd1125) (w 0xd440d9830d02f6 0x17cc2fa823507ae 0x44c08a8493049e 0x258c4b38737098a)))) (q (q (q (w 0x19d448b891f0c82 0x84414986770cf2 0x119415185e1112e 0x180c44989b71316) (w 0x20ec3e9888d01e6 0x24c23a8803029a 0x262c61e89f48367 0x225c2c6858f0bb6)) (q (w 0x6cc2808a710942 0x11d440187ad103e 0x103417084130d22 0x2d454889930822) (w 0x297425d85030166 0x45c4d580f30126 0x2aac23884928367 0x26ac4c48c1a846b))) (q (q (w 0x15da1a8c1170366 0x30641a844a18422 0x294a0d9c1170366 0x20142f088a30a42) (w 0x16444c743518126 0x180c4548a2711f6 0x12ec310868a8977 0x53458e84b91152)) (q (w 0xde225dc093100a 0x2bd41c08407063e 0x148424b8aab15a2 0x71403443798c06) (w 0xdec02d851d06be 0x128c1bc88a3067e 0x7340c48351114e 0x2634384897914e6)))))) (q (q (q (q (q (w 0x1ebc58e84b90cd2 0x12ec0498805029a 0x32406f88210f16 0x1c40c6435f8366) (w 0x20821bcc1cd03a2 0x24ba25dc0df0422 0x229a281c4070856 0xd7c12a84bb06a2)) (q (w 0x3744d28821029a 0x201406480d701be 0x47444587af0126 0xd4645581b313da) (w 0x15421afc1b30239 0x175426c858f128e 0xa9429685030bae 0x1e2c137826b0c3a))) (q (q (w 0x180c1348a2706be 0x1f5c44e8841113e 0x10dc24088ab163a 0x2b1a152c3e906ca) (w 0x228a240c0c90782 0x120408e44bb8bca 0x20140d9814d054a 0xd443d78b1d0126)) (q (w 0xa960d986611042 0x155a1a8c9e5117d 0x163c26c867b145e 0x120630185d50bae) (w 0x1204345c83d0a05 0x11d43d68767072e 0x1784251851c8903 0x147c449833f0d23)))) (q (q (q (w 0x26343848ad11556 0x94c34581890cd2 0x6742408269158e 0x1d9c1cb87ad08ca) (w 0x11d430180c915c6 0xcde13983368903 0x119419b84811131 0x1e240a687ad0ece)) (q (w 0x24c4c488031136 0x47415284750972 0x163c33d43378366 0x136420985d10903) (w 0x258c4cc8a6b0926 0x19a433586650e12 0x5341cb860304a6 0xae432582e88d17))) (q (q (w 0x14ac4a3c0710c97 0x2cec6298629095a 0x17542eb858f09b2 0x180c20984270842) (w 0x12042e9498f872e 0x1c244cc8a6b09b2 0x263c24986cf0d96 0x180c0a6868b04d2)) (q (w 0x26646074481872e 0x148455587058e0a 0xfa43018481101a 0x12062f2839706ca) (w 0x26d42c784130ba1 0x136430182a312c2 0x204424b87050a9e 0x7bc40685210bc6))))) (q (q (q (q (w 0x24c30185e50902 0x2602240c3970192 0x8d4387898f0cda 0x7bc2f287b71556) (w 0xe5c24087a1029a 0xd941f480930c06 0x84c5bf44818192 0x131c0f481ed0452)) (q (w 0x7340e9825504a6 0x2a0c32b86650dbe 0x1dcc24b81930a1a 0xf43b785e30a42) (w 0x1dac3ab80170bca 0x1d6c0f6c14d0ebe 0x35c06480930902 0x1364261422981ba))) (q (q (w 0x104c13488f30bae 0x8d434584970e06 0xe5c0f787931556 0x1e5c0f687790bca) (w 0x8a43be814d0bc6 0x35c06480930c06 0xcf436241ed81ba 0x7b422984650ce2)) (q (w 0x47406e80d7054a 0xe7a0f6c3370366 0xdec177822986b6 0x1206338823586fe) (w 0x151c4b8868b867a 0x6cc08e80dd01ae 0x1a2c3634705866e 0x47406e80d70a8e)))) (q (q (q (w 0x1c140f683370366 0x1b4c331801683db 0xcec19e87c30ef6 0x3242a380930902) (w 0x6cc08e80dd01ae 0x1f1a0f6c1ed066e 0x151c06b80dd0d16 0x7b41528475103e)) (q (w 0x6cc08e81b30cc2 0x11d42ef881e83db 0x7b40d986611042 0xcde5118576854b) (w 0x22a2331c5df03d9 0x2b5a310cb1d0c42 0x24c310847515c6 0x188628084b90a8e))) (q (q (w 0x1a2e2028b710785 0x824109881906f1 0x131c50584df0dce 0x188c170858f0c52) (w 0x12e42a38baf0816 0x140a109c497029a 0x1a2c10943798022 0x32425c8547112e)) (q (w 0x229a281c83b111a 0x11d4255883f0426 0x53406485030c52 0x2e8417080d70d16) (w 0x262425c854716e2 0x140e40c81cc8427 0x7b415288ed0425 0x1da423a87668427))))))) (q (q (q (q (q (w 0xb7c19a82128c53 0xde45b885db175e 0x4425c85470c42 0x18a40f781ed1312) (w 0x84e33182a50192 0x7b410985dd1525 0x11d43c442138cc6 0x11d440142a58f16)) (q (w 0xa941098379900a 0x2692109c0930cc6 0x35c06e82130bbe 0x84412741ed83da) (w 0x6cc0f6811c8427 0x12cc5b788ae83db 0xcf409646218962 0x198e17a8aaf02ca))) (q (q (w 0xcf433885470469 0x24c33086630d1e 0x7b408e810b01ba 0x16145a642358366) (w 0xcfc252854713d2 0x3740b280d7134a 0x24c17a81b30cc2 0x8d45488aaf0586)) (q (w 0x11d440f468b83da 0x24c1bc47059042 0x1a2c5f38b0086f3 0x2a4417a8aaf06fa) (w 0x7b60f68621046a 0xbd45578c611601 0xf64201892e846b 0x229423a88948d17)))) (q (q (q (w 0x229c23a88968eaf 0x289c23a88988ebf 0xdf44a48a508ed7 0xcd41bd48038022) (w 0xbd4177895305be 0x143a19ac0111006 0x2a4c0c981cd1412 0xde41bd831f067e)) (q (w 0xafc2548a209007 0xd2c34d832c91db 0x144428682bb0872 0x295414a807111da) (w 0x79c0e644398326 0x178454981930872 0x157c15a82990ebe 0x83c10886291006))) (q (q (w 0x9a4137826b0246 0x189c541825304aa 0x1b9c36f88190cda 0xbd4548814d098a) (w 0x1984382836505c2 0x7b43ab83790366 0x269401e82a50192 0x13641af80dd01ae)) (q (w 0xa4424b8a768873 0x18041088a910532 0x179c3af819302ca 0xf741ed8a93094a) (w 0xc7c19f85590766 0x10e41bf837d0816 0x6cc33087050126 0x269419a801106f2))))) (q (q (q (q (w 0x1d5c1af80dd01ae 0x1daa21cc98903da 0x1a6e13482730bae 0x1dae44c84751151) (w 0x176c4c58c370f5d 0xde454984970ebe 0x1d443d748039116 0x17743af898b0422)) (q (w 0x23ce44588030bc2 0x16ac4c5867b0f59 0x23cc23a81951132 0x25b44cc8725098e) (w 0x19a4332898d123e 0x2a44170814d04a6 0x163c1ee8b4d0816 0x269419a80c906f2))) (q (q (w 0x26240f6875701ae 0x37415284390d36 0x6cc330870506be 0x1d7c2c8898a9293) (w 0x14424c0c5e10bba 0xb840c9837f063e 0x2dbc5488497098e 0x441bc84a50ebe)) (q (w 0xd7c06e80d7134a 0xe04249498b9526 0xf9c3f58453131f 0x26044c583b30bb6) (w 0x1c9407681950176 0x247c539863b12c6 0x94c334866b131a 0xcd416c80c90c06)))) (q (w 0x7b43ab80d7134a 0x1c1406e869b1312 0x1dac21481b30cc2 0xa9421c89490ba2) (w 0xbb86be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948624),(12,11677712430),(49,11693295535792812055510775241630536066174116446242),(73,1433695),(86,1035947225132884102),(93,539807147055717264721261092902),(96,8486470663288824971398),(133,120410952851598),(147,873790146729820294),(148,873792345753075846),(149,873796743799586950),(150,124804368777350),(151,14905419600110310195234),(152,873793445264703622),(153,873797843311214726),(160,107214464712872),(169,10847144907794660253702),(178,8523413684433464967302),(179,1035927981531660455),(180,1035923583082487942),(181,1035927981128999046),(182,1035927981531652230),(198,2170465435547780508135207559380998),(202,13872496542762679066649),(206,981902926401323098),(207,95669055742090),(208,128654538801323),(209,128654404575370),(210,128654538793098),(212,16616688737389691836617105506075492358),(217,968387729741168735),(218,124523344187269095199424524),(219,69521315270132641979064454),(246,968387728868515935),(265,1396179110161997862),(267,282280554095039643588122443794),(271,103916064104594),(272,133053122248883),(273,133052988022930),(274,133053122240658),(276,131956228104392),(282,8523422700980246069390),(300,1135040712935071945),(321,4192714342501109059612010883309064809450373186),(338,14630510616),(347,80273610948675),(356,106390195037559124554080336),(357,14794739153262386675778),(372,12027664488512367419398),(373,6937391252185562137352696987500616),(374,6775131975356348764950071230414920),(377,8929264583050610270409),(380,1040445877024571527),(382,963883583378350214),(383,1035941177416278150),(384,70730204196260227071967433),(391,130567825837508035028238344),(398,8892371093803075444872),(400,2028466290842674116885172300431366),(403,127007620407462),(404,1360145914559586342),(406,12175256455500821782538),(407,2150183031385254387290908018622474),(410,596756015640326154989429940358),(411,1878064824006098994),(412,316950433158366406686055727133),(416,1053955576194228362),(417,1053962173263995018),(420,1630361895557636173),(424,15369437304),(425,316950433269001833483308859421),(431,968387729405624415),(436,113256140890173),(444,14630510638),(469,544759813907237043329574289551),(470,12470404365078758055954),(471,2312442308819152052944432278290450),(478,1089990970954121427),(479,981902380739747986),(480,120402966077483),(481,1089990970819895442),(482,1089990970954113170),(489,1067467474789310662),(501,16308322400),(504,132506990542897),(522,73148055835491134084399250),(523,1040450275608486035),(536,16644776150),(537,819754099772031030),(540,70427972745864017695850591),(541,316947410474823938545774420047),(549,968356942811578464),(564,9335079443522806939842),(565,13826023519),(567,16913244378),(568,3023201),(576,594277415478638740777878085774),(577,7896026203352063918214),(588,194620672491619),(589,194621209362531),(590,194621209395299),(591,9187573052624927908041),(592,1666395641519685687),(593,16242229475),(594,133056612294850),(605,14697709664),(624,20106703344301110340738612848971055138),(625,13208413748962376736809),(626,20771641885508748347590385332159676450),(628,13282196222757367775272),(629,13282196226605859799080),(637,1080992019110232232),(638,1117020816129196200),(639,1117024664621220008),(641,1950085030084952102),(663,2271899778577775247328590166507564),(664,13429788191944845393964),(665,13429788193594314162220),(673,76171219020335037466517712),(674,1135039063399170220),(686,1040432681274695830),(690,8892375592454766067885),(695,2332724719933924086383570313297926),(719,2434178864865468816033824912195636),(720,1049465169229701254),(721,13724936103172250435636),(729,1135043461982863540),(730,1117027414004367540),(731,1135041812513849524),(732,1135043461982617785),(748,1121528813870399686),(759,7647065160873074295660900051026008),(763,626472924513770026206315790382),(770,28455207006),(777,14351864145614343323654),(778,8486466158039661658246),(779,14315123789751604543522),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,309521584070580953206971883549),(784,125908511481958),(785,75264635363109006095352008),(786,1544765462205054998),(787,3547451),(788,14630510608),(789,74962256293719262833090758),(790,3350799),(791,15200693644017212915800),(792,3481873),(793,3514641),(794,873796744135131270),(796,3318039),(797,3514649),(798,3547417),(799,3416349),(800,3514653),(801,3547421),(802,14499591230488700059682),(803,14647165183078376472610),(804,14794739135668052885538),(805,247614002861602096447494873094),(806,28992077918),(807,1139547611231617208),(809,3187043),(810,316950433158366397338059399182),(813,20335034462),(815,316946806048744545341571121166),(816,118209782169742),(817,4685778901168143440575854250410118),(819,129204361674891),(822,3547447),(824,544759813907223529781913116814),(825,576512433376870426),(829,14020088509750865289245),(831,80273610948709),(832,3187015),(833,119305401016411),(834,14647165200672710262850),(835,3318099),(836,14942313105852063088706),(837,68916778573351785158164622),(838,15052993570294320398402),(839,1035908187906162790),(840,1062978720112394410),(841,3039575),(842,1089951383434608754),(843,9187564044322335940742),(845,70125741290894379637465113),(846,3023183),(849,3481935),(850,3514703),(852,3187027),(854,1080944184179867760),(855,3383639),(856,2842967),(857,12655042948649678766168),(858,2974039),(859,3514711),(861,3383643),(862,284754017687187865070553219094),(864,3514715),(866,80273610948636),(867,1116972981198831736),(872,111225898279994892151955529),(873,1053922586415644778),(875,125903880405126),(878,7600806238377569148979),(880,3449191),(881,1035929630799093894),(884,13318999627365622546498),(886,3383659),(887,2973999),(889,113260100632671),(895,13466573562360965169186),(896,15705358563),(898,119858982019126),(899,3088753),(900,3481969),(901,136355079839911),(902,284754017687187865070553219097),(904,1360145914492403726),(905,3039535),(906,3449203),(908,1121523315976560841),(911,13761568335255637671942),(913,68725987041368),(916,13023977843318680387640),(917,1364647318519332902),(919,114363102445743),(921,7158124910807975280774),(922,4722789871818260430877),(924,100067437764751),(925,2842959),(927,13893132463),(930,981904030141407383),(931,576514084926357584),(932,25569525854),(933,28186771550),(934,4722929484503468711962),(935,1121529912375042229),(936,1414199008578387997),(939,131956025983071),(940,68915929865480813025755282),(943,133055537627231),(944,38689574254288856049926223),(949,136354072559711),(957,80273610948632),(975,1085489020191482032),(979,1035943925054292115),(992,316946806048821131826755403793),(993,783706608773414958),(995,819735405792378934),(996,38690238422652149052342320),(997,1058460275534053515),(998,927821796849270862),(1000,963869287847886934),(1002,981864992377716826),(1004,80273610948704),(1006,8006855317920656318642),(1007,103367400751576146292432918),(1009,2332732148481149351820365128089626),(1011,8634058125577939419334),(1013,9298244509318241714380),(1015,24361566302),(1017,103367400751576146292432966),(1019,1135006073687965820),(1023,136904768684201),(1025,94909310897816236544753759),(1036,3547439),(1058,38690238400127003888533533),(1059,9187573055923462799573),(1061,4722875449008146071632),(1067,70730204160228680669446282),(1086,14315123807345938333762),(1137,95665095704625),(1138,846785747288966696202599587919),(1139,196819561537603),(1140,196819561537571),(1141,1026942225639678146),(1142,245127845437653925773738852358),(1143,113813011112078),(1144,232760536037201907819716591638),(1145,94908720084089721466904631),(1146,2548015),(1147,2941231),(1148,1616818657659535398),(1149,1117019159009239136),(1150,136354877718617),(1151,136355548889177),(1152,3449209),(1153,136354006204625),(1154,1094503917638443206),(1155,111225898279994892219064399),(1156,13872496542763753201752),(1157,27717009502),(1158,11474451341127078051896),(1159,576512432705716250),(1160,4722911482202540408888),(1161,23690477662),(1162,576514084926324816),(1163,3383611),(1164,532377088673105276788441964678),(1165,1080990361252012113),(1166,2028448957264014187371642338213922),(1167,3481959),(1168,1914086473058533414),(1169,25301090398),(1170,38690090862213657397018712),(1171,100615380738099),(1172,74962256293719262832951494),(1173,190769294295066),(1174,1026940026280878283),(1175,68916778559838786648817806),(1176,1666395090623021111),(1177,24764219486),(1178,68916594069877852527411339),(1179,11142297321521979711530),(1180,1080983764853334109),(1181,28723642462),(1182,12987016787982040104977),(1183,113811266068646),(1184,14631485535),(1185,1360145914559586318),(1186,8043712770668483002454),(1187,16617094442534865912609816581914107919),(1188,74054750204707905219969119),(1189,1711436585998581813),(1190,132506722082992),(1191,13577348635934796931113),(1192,118211527385238),(1193,72846267160992591470190726),(1194,101717040849042),(1195,1121528814205984944),(1196,106692426510490375906099260),(1197,38690238400128653357350941),(1198,963850593868234838),(1199,819733752497750062),(1200,309520072913306434920503500829),(1201,3514721),(1202,2744623),(1203,3449143),(1204,2892123),(1205,2842939),(1206,3416379),(1207,38690238436155800907563037),(1208,1134987379708313724),(1209,1040449725382910154),(1210,981863339888590894),(1211,119856566493279),(1212,3481903),(1213,657604169670852686),(1214,14362075215),(1215,78621524475950),(1216,1058465767320625247),(1217,810743601982406702),(1218,4442268649362103996158782043062350),(1219,117659421892654),(1220,15369715807),(1221,492788355163252820228109963943393882791974),(1222,3383607),(1223,12987449150588899262552),(1224,3449175),(1225,8486326530506415587462),(1226,2810191),(1227,2892119),(1228,3416445),(1229,7626800091496805542159636171776025),(1230,166580038549546),(1231,1135006074023149614),(1232,113811266068650),(1233,7969961829225159319755),(1234,981864992377716831),(1235,7932924192900087103622),(1236,96217603424395),(1237,14430003350),(1238,113811198787734),(1239,132503769120943),(1240,2580791),(1241,2213857014314992615446),(1242,2596457948433337603578768271048721),(1244,3383631),(1245,13023824698389683585038),(1246,3416411),(1247,284754622187009192525403045914),(1248,9298280537558256320614),(1249,1896072624640409638),(1250,1135004421198839854),(1251,1139547611231748312),(1252,9187528005075795230806),(1253,16644055165),(1254,16644055153),(1255,136351656714294),(1256,136905573990457),(1257,1035945575462789254),(1258,1040432130981970062),(1259,8929260079443331440723),(1260,15503745190),(1261,1053905541636317280),(1262,136354877939814),(1263,74962293209726508034556072),(1264,16443138194),(1265,16644964481),(1266,16711983288),(1267,132505715417264),(1268,1080983221473689742),(1269,101167352037427),(1270,138553095618653),(1271,16107872465),(1272,2213834495217948246030),(1273,3088747),(1274,11585118287070046167066),(1275,11585253404958499012655),(1276,136351858475181),(1277,3039547),(1278,3383667),(1279,132506721845357),(1280,76171219020309195453202601),(1281,284758551601710759150759493654),(1282,8486484158686758821927),(1283,1661891490995650610),(1285,35063091961344202671177750),(1286,15200693644016407478328),(1287,113812742193233),(1288,8707917159464734425194),(1289,1135037413930401964),(1290,3121529),(1291,1040455773166624934),(1292,16926990841658739207225358),(1293,1400645325454360590),(1294,14631419999),(1295,3122240455364105195389349438561857214248787978),(1296,2028404384168011861222355525255174),(1297,3416435),(1298,41376602654037237796312228496555786262),(1299,136345884762167),(1300,3039591),(1301,106390195037559124419805209),(1302,2941243),(1304,14020628948305098670140),(1305,13651153631026661179442),(1306,4243021383170227748886),(1307,316949223900419807795522879510),(1308,70730204160225930346872970),(1309,11437445227251558137903),(1310,2580783),(1311,1135008273248157868),(1312,9298244481826961064105),(1313,138554639843497),(1314,1116988373153439787),(1315,133054732320863),(1316,113261912252470),(1317,136353267253343),(1318,138552290541663),(1319,8389394493),(1322,11142297321521912561678),(1323,10335928343),(1325,69823804979453883109982342),(1327,14020592919508079771708),(1328,1085497266394464432),(1329,14362984543),(1330,977397680795230391),(1331,1418690514047778854),(1332,111225898279992692725637137),(1334,113643491664804369251631160),(1335,1117027414004408500),(1336,34760565381061610834354202),(1337,3481963),(1338,2974011),(1340,103915594293390),(1341,96218677321870),(1343,1414193508939915290),(1344,1630362445917274159),(1345,3416427),(1346,2974007),(1347,73148498413213370851410054),(1348,963836846482595895),(1349,103366375375017),(1350,238048294354986),(1351,1085497268072218825),(1352,126458467762271),(1353,128657491050591),(1354,126457662455903),(1355,1117005963661353015),(1356,12765570287955625000989),(1357,2028463815567242959403672777801746),(1358,14020520861914041843808),(1359,113809252540462),(1360,1396207697464320022),(1361,114852675792884724251983932),(1362,101167351906355),(1363,91819556847751),(1364,113810661916807),(1365,111225898334040836727767088),(1366,2028404385074964498368057458114566),(1367,1040449725315760270),(1368,114363102093451),(1369,118211594215559),(1370,8412710712439907877058),(1371,8412710711340798976150),(1372,114363102478511),(1373,1085485721589465289),(1374,1364653915589197874),(1375,9298280542513307254996),(1376,74962293209726508034818248),(1377,968389382498336903),(1378,16624574910307145563291670),(1380,8412692695292619317442),(1381,100616455241779),(1382,76171514204269013838266580),(1383,31435871654542306642804758),(1385,136905573728361),(1386,136905573081145),(1388,119861129429019),(1389,17115838850114959986196219847254360074),(1390,128656685744223),(1391,113261375381550),(1392,977398780709625990),(1393,981846847213936687),(1394,38690238458685344117882936),(1395,828762948898046099),(1396,576514084926357592),(1397,4722789871818260496410),(1398,118761685827767),(1399,563003285842837578),(1400,38689869402194035402792989),(1401,132506990739625),(1402,13356005721448725102666),(1403,1121528813870252208),(1404,132505111232617),(1405,571997214079711165617330774162),(1406,581900735574752482063663251626),(1407,129206845071506),(1408,1040449725517127830),(1409,75264192600716640590938286),(1410,38689205310399632647012378),(1411,13208765036330985783399),(1412,1085494518957400233),(1413,1035925232752582790),(1414,9298244509318174679241),(1415,27918336094),(1416,4722929486155689426973),(1417,119857170432135),(1418,4722929496601989464156),(1419,129206509420683),(1420,1094493471136735379),(1422,62128850198577),(1423,4722789852024635015190),(1424,38690090763120168722120729),(1425,118761685926023),(1426,12617973809),(1427,133603012305043),(1428,1950088878576943126),(1429,69521204589670402503540930),(1430,106390195001530327535157327),(1431,8486331036855090659496),(1432,106390195001530327535157265),(1433,13208413754460270772294),(1434,950360688727310483),(1435,12348530737),(1436,7708172398800220013494627191185437),(1438,70126220951341723301773506),(1439,576512433376804890),(1440,1121530463808970968),(1441,71032878368518053767520450),(1442,8855486620552901755047),(1443,14020628948305098539068),(1444,74054454899156394387357843),(1445,11811659833),(1446,1040450275608510671),(1447,1121528814205984976),(1448,1612380482799722594),(1449,827009236169686802115452338255),(1450,136905573990583),(1451,1117010361103884343),(1453,316946806196395084416431816721),(1454,828762948696940713),(1455,1040449725516931207),(1456,4722929496601049923644),(1457,100949106390483070995275783),(1458,1080992019110232241),(1459,72846525446943617089863874),(1460,1121498023719174190),(1461,4722929496601049923613),(1462,1139547610493157557),(1463,1044962122311327951),(1464,76473745650164372365574357),(1465,940873120095320660024565923891),(1466,103366736668787293322403865),(1467,873790146729861258),(1468,1666466560019808338),(1469,13466573579955298959426),(1472,20771479616325677961960456857401491490),(1474,118761685434451),(1475,1085496718383251629),(1476,940909693458729988909940834361),(1477,2810232856466347275748510491853479714479423662),(1478,136904768684215),(1479,4828247463051697865716831886419456869456289802),(1481,118211594076231),(1482,968389378673074311),(1483,127558852821031),(1484,1666456664415027250),(1485,1139547609419415733),(1486,69521241478653850850771138),(1487,118761684885575),(1488,8929206035155875692742),(1489,1085494518957662409),(1490,316950432973853928304224698428),(1491,121510666272969),(1492,941322697374941276),(1493,118761685925911),(1494,127008761258150),(1495,8929206035155875651785),(1496,132506990485680),(1497,15827882929327721644120),(1498,59487314044485396128738061367320051758),(1499,76473745654669068081676334),(1500,1121515068766748853),(1501,1135041812513890484),(1502,4722875442960160981071),(1503,916177787583101432530488442964),(1504,106390195001530327535124559),(1505,106390195055573523063570461),(1506,1040450275608289415),(1507,828762947153215635),(1508,1085495067505197165),(1509,76171514204269013099806900),(1511,921139219441970303187357958226),(1512,132506721296433),(1513,136904768422005),(1514,127008090284167),(1515,118761685827719),(1516,119311374639304),(1517,136901815623856),(1518,1121523863249158325),(1519,8560329705972183711912),(1520,1089971726278901906),(1521,1089998115698786439),(1522,8523364151436311453843),(1524,114852675792889122835365948),(1525,75264524651118265860980930),(1526,9187505488733838868674),(1527,76171514204269012764262580),(1528,70126220951343373106135234),(1529,76171514204269013838307544),(1530,76171514204273961640591561),(1531,1139547610493149365),(1532,76171514204266814009647305),(1533,4722888963654916227154),(1534,1612416766616059942),(1535,114363101986891),(1536,819750800968704143),(1537,911199133549168778855748345964),(1538,8412710712439840768194),(1539,1121523865061089449),(1540,5111783787408652626005325860470984),(1541,1058460275534569670),(1542,8892357580805304344770),(1543,14020102025498287898653),(1544,950366185211486346),(1545,1094493471136465043),(1546,4722875442960160981009),(1549,68916704750337343626526855),(1550,4722911471757179977753),(1551,1040428282691272873),(1552,8892380097151891718286),(1553,72846377854976078946623630),(1554,1085463729074946190),(1556,120408737923126),(1557,8486322025257252274310),(1558,1053938531213361290),(1559,8633868956249298878602),(1560,1085496716772638891),(1561,232760233695066539720165605402),(1562,11142342353119804006414),(1563,11585118287072999104541),(1564,96218677100583),(1567,564566854609590104025751634059),(1568,1630433364417462314),(1570,7969961822627082592394),(1571,1396179110161997846),(1572,14697857120),(1573,74962293209726508034547885),(1574,309521584070580931213920509974),(1575,8892380097151891751054),(1576,1950085030084952078),(1579,114912791191752),(1583,1053938531213467790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2253970,get4 s2253970 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2253970 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x534548894509a9 0xfa444580bb0286 0xde40d986610e0a 0xbd426a40bb8872) (w 0xde40a1814d1522 0xcfc1d984a4928b 0x445578b4d14b6 0x102c1d9898a936f)) (q (w 0x11d440184c705c2 0x19a4539891f0176 0x2514129866512da 0xa9421c869b0192) (w 0xcd44db8a910e0a 0x37406b89a51312 0x19840f6875706be 0x282a401c0930366))) (q (q (w 0x26043af821111e6 0x26dc54888030bc2 0x2514129866512da 0x17443b580bb08ea) (w 0x24c21c869b1292 0x3240d986610e0a 0x35c4d28335054a 0x7b43ab835f01ba)) (q (w 0x2340e640bb9312 0x18ec077819314aa 0x94c334866b12f2 0x104c0648379029a) (w 0xcd4215876b04e6 0x198438282a51312 0xdfc19f8a930366 0x18a406e80d7134a)))) (q (q (q (w 0x1d5c1af80bb080e 0x13644a2408d83da 0x19b448082530b8e 0x64c28886f70de2) (w 0x2345488a5b092a 0x9cc18f833f1526 0x104c203876b06fe 0x180c19a80bb0856)) (q (w 0x198438289890126 0x7b43ab83790366 0x35c4d282a50192 0x1204046c35f01ba) (w 0x299c14840bb8366 0x291415184970422 0x7b647088d311ba 0x22ac45385911539))) (q (q (w 0x19944b189991456 0x180c13982530cd6 0x7b4465433588a6 0x64c108829086bf) (w 0x233446288c90546 0x247c4b684c51016 0x136412986690cca 0xd7c2ea85d104d2)) (q (w 0x17541348a2486bf 0x1ef424b82110873 0xd7c3da87bb0f6e 0x254c1f28093066a) (w 0x11ca19ac38105c2 0x187c1af447385ba 0x1e6c3c98779092e 0x2ec19a87910f2e))))) (q (q (q (q (w 0x35c06e86630192 0x178c04985e50cc2 0x101c17084530bbe 0xdec1ad82df07ca) (w 0x19c41bf82c105de 0x288205dc1b3011a 0x7ac03880a10416 0x74c4fa829103ce)) (q (w 0x1b9c40c8627039a 0x125c151875d098e 0x20b441887a30326 0x208c3fc88271052) (w 0x198c05d87c5102e 0x178c33080d701ba 0xd6c239803d05c2 0x24c2f285df06f6))) (q (q (w 0xdfc04681b30ce2 0x82c2948a20866b 0x27d4148850d0142 0x1b9c36f86271506) (w 0x28aa1afc2a30326 0x13645f9882f12b2 0x125c151835f0982 0x20c43d1814f028e)) (q (w 0x209c3bf8829105a 0x208440b88230ff2 0x47c22980930c06 0x313421c881286bf) (w 0x204440a84970422 0x10e60a6877d101a 0x28ac12889d11195 0x19e433a896312ce)))) (q (q (q (w 0x64c10882a30522 0x233446288c90f6a 0x10e4450880b0f22 0xcd41af80930c06) (w 0xf423982df07ca 0x35c06e86630192 0x178c04985e50cc2 0xb0417084530bbe)) (q (w 0xe041bf840705de 0x234338837b06b6 0x53405d43358366 0x1f0c3e386d70d1e) (w 0x35c06e8663066a 0x24c0d98661011a 0x144454282548177 0x64c0a684970422))) (q (q (w 0x1f1c369868f0d2a 0x2ec18f833d0f86 0x37433185e50bc6 0x23433080c901ae) (w 0x6cc08e80930366 0x21a423c889e811b 0xc6c18a840e8177 0x11345598be08367)) (q (w 0x2a0c36f43358bc6 0xf9603a81d086bf 0x287408e83350de5 0x29c454a4335811a) (w 0x291c20882e105f6 0x17942f1844d15ba 0x3cc0498adf143a 0x47419a8a490de6)))))) (q (q (q (q (q (w 0x23450e810b011a 0x1e1423c878a866b 0x113615187b88873 0x16a239c14d1405) (w 0x1ea20e2c1bb038a 0xda61b482a308f2 0x102423981651529 0x3240498adf0742)) (q (w 0x17942528add01ba 0x178c523821108d6 0xcd406f8a49143a 0x2e241284473811a) (w 0x19d448b89670e6e 0x114422983690522 0x21ba240ca1d0c06 0x2cda30fc8a508f2))) (q (q (w 0x944148855104d2 0x1bb433686270e06 0x187c290850f0dee 0x2c0c26c8481063e) (w 0x11ac50e86031716 0x24c56f81930176 0x29245238211149a 0xa444cd8a4e8903)) (q (w 0x19944c6896d0e4a 0x198e1088a9704a2 0x3740b284070901 0x11cc23584a5022e) (w 0x179456e81930cc6 0x177c526809315be 0x10e450e85e3148e 0xcd406480df1492)))) (q (q (q (w 0x17b41484439811a 0x1994539896d0a1a 0x125c12a8a0b0cd2 0x64c21c8a95029a) (w 0x2b745238a4d0422 0x29242f285e30bbe 0x2b7c19a80c901be 0x236049808d143a)) (q (w 0x292c2e78ab70ad5 0x994228861f081a 0x147c29083a10b22 0x15d40f28143063e) (w 0x74c288850d0af2 0x25e45398715039e 0x1ac14886770cea 0x2874046811b0232))) (q (q (w 0x24c56f81930176 0xac4c9433586d2 0x24c19a82050dba 0x2a5424b808d0236) (w 0x2954108899c866b 0x64c1b483351492 0x24c56f808d00d6 0xb40564335952a)) (q (w 0x291a056c411081a 0x2b7219aca4d066a 0x2b41db83350bca 0x2b650e808d0236) (w 0xcd6543802b17c1 0x2b221cc99d03a5 0x692056ca1d0bbe 0xb426b446b80a2))))) (q (q (q (q (w 0x16442e144738056 0x2a5c33a8a4b1202 0x292414884d909da 0x180c5f086dd09a2) (w 0x12061b48a470236 0x3c2c88a5f038d 0xacc13d82af1496 0x29240ad82630502)) (q (w 0x266414882050422 0x50c0e9865712da 0x22400680490902 0xda40c9846b08e6) (w 0x178c56e8a47094a 0x180c2ef8a4d0bca 0x23408d89ab00d6 0x2ec0498adf143a))) (q (q (w 0x11e43b140bb815a 0xedc25243698ed2 0x26ac01684730822 0xe5c1c4897a88d7) (w 0x2b7432a8a4c8903 0x7bc24085e50bbe 0x180c002800d06d2 0x2b7c50e808d00d6)) (q (w 0x2ee05d861f0126 0x46c2f2846b0111 0x2b40498a1d011a 0x314437340ad8176) (w 0x1b1415182908177 0x64c52a865712da 0x1b4c34a89710422 0x1a3c2f285e30bbe)))) (q (q (q (w 0x25dc4d38a9f0f8e 0x20c03e811b00d6 0x235a1b4c08d015a 0x150c249846b872e) (w 0x136445d88a70ee6 0x258c26384c5092e 0x295432c865d0dc2 0x23403586030326)) (q (w 0x7b2240c14d08a6 0x93c262858f15aa 0x259c370867b17d2 0x180c32b86591332) (w 0x28420f6c2a30422 0x7b40e881e503de 0x235416f83610f6e 0x22cc46888a30ede))) (q (q (w 0x26ac03580930902 0x177c2f1808d0236 0x2a6a0f6c14d08a6 0x288c24985790726) (w 0x2ed437286df12c6 0x26d4407854309b2 0x1e844b082a30b2e 0xb7c24b8211068a)) (q (w 0x203440888150eb6 0x201c3fd88051012 0xfa4049860303da 0x234056811b1356) (w 0x114c2ef85e3086e 0xfc446341ed888a 0x1ed415189b513e2 0xb7c0c9821106c2))))))) (q (q (q (q (q (q (w 0x1db446288cd1192 0x7b431088a11016 0x26ac03580930c06 0x114c2ef85e30136) (w 0xb8408c83ab07be 0x2b4208837305de 0xda41dc840d0826 0x13020f6c08d0236)) (q (w 0x159c26c81e50176 0xa8c4da882b0a86 0x64c24b83610f46 0x20c4416882105be) (w 0x1fe43ae88271052 0x1ac0498603104a 0x114c2ef85e31356 0xb8408c83ab07be))) (q (q (w 0x2b4208837305de 0xda41dc840d0826 0x2ee0f6808d0236 0xbbc05d8a6504c9) (w 0xeac208840d07be 0x2b408d81190772 0x103205dc369011a 0x2dc14081ed886a)) (q (w 0x46c049899304ca 0xda404680ad0106 0x5343958a5486c3 0xeac1b087048757) (w 0xd5c1ad837705c2 0x46c4d5806b05be 0xde44c4808d015a 0xf7c20643579522)))) (q (q (q (w 0x46c1b48357076a 0x25441804357811a 0x2b41ab830185a6 0xde40c9808d0236) (w 0x264a1abc0bb1526 0xb841d58705043a 0x1ac04983bb0822 0x23405680830236)) (q (w 0x29b21f8ca9106f2 0x147c3ab850d13e6 0xabc27e86010ad2 0x9a454882b304fe) (w 0x2fb4537876b0826 0xc0454989891356 0x103410c837307e2 0x2b40418993016e))) (q (q (w 0x1c1413283690126 0xde454882e10756 0x23408d80bb00d6 0x111416c8360888b) (w 0x1ac17083ab0e0a 0x2ec1808a9106f2 0xeae046811b015a 0x1c1452a82111579)) (q (w 0x10441d080b71326 0xfc43af85e70756 0x46c035809306ae 0xda404680ad0106) (w 0x2a4c1bc81931522 0x91c06343578176 0x91e2c680b907c2 0x9a413985d30ed5))))) (q (q (q (q (w 0x1b8426284d9049e 0x53452a865912ce 0x87438243ab86f2 0x91c102857f0756) (w 0x104420682e1054a 0xd5c24b875f0776 0x46c08c806b0326 0x2341bc870106d2)) (q (w 0x2ee05d8a931522 0x1d5c1cc83d30acd 0x91e1bc81e503de 0x91c3ab89e705bd) (w 0x26244d581e503de 0xf64056862906f2 0x23408d840f0822 0x39c1c08096848f))) (q (q (w 0x1dac5f682a51816 0x15dc12782551302 0x197451189670c66 0x91c0e886570cb2) (w 0x264c382814d0422 0x104420783a1016e 0x46c4d5806b0126 0xde44c483690106)) (q (w 0x2a4404680ad0c52 0xd5e2f285e10ebe 0x174c2db823b1691 0x1c14108824f04d2) (w 0x46c08c8361086a 0x1d7c2ee8369011a 0x2b417785e50bc2 0xeae05d83570806)))) (q (q (q (w 0x9a413982650e09 0x10ac3b589810b8a 0x46c30184130756 0x13644b38901011a) (w 0xd5c17086e1098a 0x2ec2f282a51522 0x844139824e8757 0xd8456687050ed6)) (q (w 0xa941d5840d076a 0x17741b4808d0236 0xbbc2f0875f1312 0x131426c8967015a) (w 0x2a441ab82e10dc2 0x1d5a1d5c0bb0bca 0x15a420985c709b6 0x16cc1f3876b09fa))) (q (q (w 0x9a4140827f0566 0x8641b080a9016e 0x1c141b0c99304ca 0x24041d5846f029a) (w 0x46c04986030cb2 0xde42f083690106 0xbbc2f285dd1522 0x23405d835706e6)) (q (w 0x180c1b043ab815a 0xda4041811b0126 0xdcc1778a910bc2 0x11bc056808d06ae) (w 0xd8605d85dd0bca 0x2fb412782730ed5 0xed4373840d0cda 0x14dc26c82df098a)))))) (q (q (q (q (q (w 0x7bc28e87570ad2 0x29540e8818903ca 0x26ac035814d0422 0x18a41bc89890236) (w 0x1472152c2a5011a 0x15440e7851f0312 0x15a43ab81ef09b6 0x1cb43b584fd0e12)) (q (w 0xd84140827f0566 0x180c152870504ca 0xde41b4811b00d6 0x1d7c2518a910c52) (w 0xbbc17085e50bc2 0x2ec1ab837506e6 0x2ee1d5808d015a 0x1d5c1088a070aad))) (q (q (w 0x1d7c1c083990e0a 0xee46058267048e 0x6cc16f84a5016e 0x161424a812d09b2) (w 0x188420783a107b2 0xbd458084d709aa 0x26ac30180bb0972 0x2b4041807d0236)) (q (w 0xbd412340bb811a 0x12544984247815a 0xbd4049824b02ca 0x2c041dd875f0742) (w 0x2b4041807d024e 0x195c511811b1356 0x2ec0a1824703a2 0xa96046806b06f2)))) (q (q (q (w 0x10d42e289810601 0x98c13482810ed6 0x196448082a50e0a 0x2dc209824703a2) (w 0x180c580841707b2 0x2ec093814300d6 0x46c4d5808300fa 0x91e04680ad06f2)) (q (w 0x136c16c8bef0ed5 0x17742b487570a8a 0x131424b8a930a3a 0x8645488143098e) (w 0x67c0be818102fe 0x1d7c2518169026a 0xdd41b982e1043a 0x5b44c980b70822))) (q (q (w 0x2ec0938093048e 0x46c4d5808300fa 0x1d5a152c08d015a 0x20640e881ef0ad2) (w 0x10441b982a50dce 0x264c0c0817d016e 0x18a4123816d02d2 0x50c035809306f2)) (q (w 0x20c03e80bb024e 0x23408d89ab015a 0xa960be8a3e848f 0x264c10c813502fe) (w 0x177c580816d02d2 0x2ec09382470772 0x26ac056807d0106 0x236049808d0236))))) (q (q (q (q (w 0x2b60468093130d 0x2ee06d80d512b9 0x38e002800d01c5 0x22220b6c1ef0ec9) (w 0x17942ef88810672 0x180c3d58765072e 0x2b423b816d1282 0x2ec08e4247811a)) (q (w 0x1ebc1518c488673 0x23412383579282 0x2342ef894086c3 0x2342f1894086d3) (w 0x143c1c08bfe86eb 0x19dc3848a731556 0x180c4f8829100d6 0x91c58e808d14c6))) (q (q (w 0x1484056819306c2 0x8441ba88a686f3 0x25042f288a306f2 0x91c1b488ab011a) (w 0x26121b4c2471042 0x25f404981a100d2 0x27aa1bac08d1282 0x189c0e682910286)) (q (w 0x36c31a43799032 0x17c21d5c26504c2 0x10742c885c5142a 0x180c13482811152) (w 0xf4e3c5808d10f2 0x163c2c885d31151 0x1d0c2a885f109b2 0x14841e983790e1e)))) (q (q (q (w 0xf0445188a71156 0xda42f285e30bbe 0x2344a0860306c2 0x91e1238b1d015a) (w 0x23444184771149 0x5344504361848e 0x1fac18a837c86d3 0x2341ab43f18736)) (q (w 0x111627684d086af 0x50c0a68a271142 0xd84068825504a2 0x179442084a510f2) (w 0xa4433a89670bc6 0x250405683c106ae 0xf842174481811a 0x13b438c85d30bae))) (q (q (w 0x150e1b0808d14c6 0x7942a2c1430399 0x147c26c856309a2 0x164420e85f10b82) (w 0x19d4480867712f2 0x150a30fc9170e6e 0x187c45486298502 0x229c43c83610c06)) (q (w 0x210425285df1156 0xd5c14885e30bca 0x2344a080ad0782 0x198e3c584811042) (w 0x22a426c82810ba5 0xfd42c785910982 0x228424b85790aea 0x1c5424088210cc6)))))))) (q (q (q (q (q (q (q (w 0xa4433b8675123e 0x228c05683c110f2 0x22ac2f188a70bca 0xd5c04689410bbe) (w 0x4d415243f58f16 0x36c0b48137054b 0x277a240c26304c2 0xacc1e982810a3e)) (q (w 0xd84049848104fe 0xd5c2ef88ab113e 0xfd41088821040a 0x2344a085e3114e) (w 0x3c401b88ec8cc7 0xfdc06781090ae6 0x27f44cc8a1f17d2 0x1cc439287270c7a))) (q (q (w 0xf4c2e285270a52 0x1f5c44e883f04d2 0x82c10a87691146 0x16441fa82111042) (w 0x187c14a80f9083a 0x2104252878b0cc6 0x229c2ef88ab0bca 0x180c1b088790bc6)) (q (w 0x25041ab80ad0782 0x158a067c7af011a 0x1c2c1ba81ff038a 0xcf41bd837f0732) (w 0x46c06d80d50fb2 0x27dc067826304c2 0xd8430188a90c3e 0x2b41e0887914c6)))) (q (q (q (w 0x12942ef88ab1146 0x1e2c1ab85e51082 0xfd41088821040a 0x2344a085e3114e) (w 0x208433186290cc6 0x129445383f50422 0x25042f185e51082 0x17bc2e240cf811a)) (q (w 0xa0444385910852 0x2e72078c2690566 0x163c2ea8413131e 0x1c542888575063e) (w 0x19e433a8a7312c6 0x125c10282910cee 0x24c2a1887f0902 0x22040c98839094a))) (q (q (w 0x3c415180ad0bca 0x22243c387ab08ca 0x25042f188850bbe 0xd8453180cf08ee) (w 0x2be2049c603011a 0x28ac2e081098702 0xde44b1890103ca 0x2fa43a187410e7a)) (q (w 0x24c44385910852 0x22141b0860301e2 0x179444081930bc6 0x11941518787015a) (w 0x33c23b88890f56 0x24e04689410bbe 0x15840f289371391 0x28ec43f40f18ace))))) (q (q (q (q (w 0x124c2098b4113a2 0x221c28f80f10702 0x19ec5f485f50b1e 0x25e44b189670e6e) (w 0x19dc33c8675122e 0x24c40e82110522 0x64c3d582a308ca 0x11dc44088851112)) (q (w 0x17942f185df019e 0x2504056824706c2 0xa42046c603011a 0xbe2049c207053a) (w 0x125c28640ad8106 0x3c64f38b66819f 0x3a0e2c31513a5 0x14842f84247838e))) (q (q (w 0xbe618989d2853b 0x17e02e805f1441 0x3de07b80bd0225 0x15821abc4970ae9) (w 0x135c27d436189ee 0xf06172836c86eb 0x20821e9c3890aad 0x28ec00c436986d2)) (q (w 0xfde3088bc087eb 0x241a249c38506d5 0x270c35045438c22 0x180e546864c8bdf) (w 0x22ec00780090d29 0x7e40fa80088c3f 0x7e40fa87588c53 0x19c60dc81a28cc7)))) (q (q (q (w 0x77233dc73b06d5 0x3c0048129024e 0x13c5bb469b8282 0x2c12027c1df03ba) (w 0x4c34d46d7874e 0x15a41ae8a128d37 0x20409946dd8ac6 0x20409446f380f6)) (q (w 0x7dc0ee81e10332 0xac04381688e0b 0x1cae5d682fc8e4f 0x772396c3a712dd) (w 0x4ba398c18302fe 0x30b20f9c68903e6 0x312a39ec1e30336 0x20408e47578a7a))) (q (q (w 0xe1c1cb886e8eb7 0x116422d87be8ebf 0x1df60ae81e28ed7 0x1de23d0c3d90869) (w 0x1e223fcc7bd0852 0x302401c8990852 0x6cc27e48079572 0x202e22885e69013)) (q (w 0x14d42b143418682 0x2040bf816a901b 0x126a407c1df03ba 0xd9a24dc61d0db6) (w 0x3743ad48f3864a 0x25064ff850c920f 0x224a2c0df134d 0x184a4a4c285050e)))))) (q (q (q (q (q (w 0x4724acc617019a 0x22408e4961805a 0x25824bbc63512df 0xf0c0f6496181ba) (w 0x226a0f6c2d305b2 0x25f63b587ad08ca 0x26063bb85910ee5 0x1f7a4c2c3df08d9)) (q (w 0x125c41346b38d66 0x26260fc8140930f 0x7824c5c97d13d9 0x2636239816182c2) (w 0x263e014802f03c1 0x174c2ea831b1689 0xb545a285d69337 0x26764cd85b707c2))) (q (q (w 0x68a4d2c2d90739 0x4d439881e100a2 0x1542398c18302fe 0xc9422049b589b6) (w 0x2e8400382fe936f 0x148442549c38786 0xc6c27f484b8c12 0x14324e4c5cf030e)) (q (w 0x13d426849d18326 0xe401b891c93d7 0x27b619d837a8073 0x272c455860f11c1) (w 0x27ce140826093e3 0x248624b89210c09 0x3112478c3a711e1 0xc6427f49f78066)))) (q (q (q (w 0x4f40e189de93fb 0x106420e878a9407 0x1e6420d88a8940f 0x10a43c34a09940e) (w 0x2dc1114a0b90f2 0x160e11d85831423 0x285618c8c4f09f5 0x28760808103024d)) (q (w 0x287e5048a0b110d 0x2182512c32511a9 0x982515c7850836 0x269c4ae4a2f8476) (w 0x102c18a8b2a9477 0x228c20d8792947f 0x1e5c20d88a6948f 0x1ec05b89a69493))) (q (q (w 0x1984483840d04c6 0x3c0934a4b81be 0x7d415582b4949b 0x294602881dc949f) (w 0x99413080af0445 0x29561b982fe94a7 0x78248cc07f1231 0xf840784a5194a2)) (q (w 0x3c62eb86dd0ba6 0xe9c3ef86930af1 0x6140c081e08d27 0x71450a837c94b3) (w 0xfc616983f0838b 0x1b4a52ec4f90db9 0x22cc4a4800f0026 0x287a4a4c287050a))))) (q (q (q (q (w 0x10ca52fc4130bae 0x1292531c20103fe 0xb1460844a5858e 0x1d16202874494cb) (w 0x2ea533c4b31689 0x281c50540bb81be 0x282e1618c04940f 0x1d62535c6091555)) (q (w 0xe6c1b047598026 0x29c63038be894db 0x1f7a53bc6091545 0x4f43ab47df88f6) (w 0x239623e88e48eaf 0x6253ec2d717e9 0x198419c4a8d811a 0x23b609288ec8673))) (q (q (w 0xeba548c6111659 0xb745b843af857a 0x2a560038be29527 0xcba2cfc4af0b3d) (w 0x11f421d432f8576 0x246600289188877 0x266a345c2c50d15 0x4d452e499b93ca)) (q (w 0x2496306892494bb 0x2e0254bc60715c9 0x11f43f14a9b895a 0x2a7623d8c328fc7) (w 0x139254fc61116b5 0x182c1a944e58956 0x2a8e0088c3e86a7 0x2b6a555c00b1835)))) (q (q (q (w 0x12ac2704abd823e 0xfde23c83f689c3 0x1d62031c47500c5 0x184436847598282) (w 0x2b1e23b8b748da3 0x2eba3f9c47b0fe5 0x11e42494acd885a 0x11e623c8a908927)) (q (w 0x1d82548c13d1895 0x182c4ad476188fa 0x26fe23d89be92b7 0x28e2568c1fd176d) (w 0x11ec4784a39810e 0x1956304865488f7 0xdb20e2ca7b0389 0x11dc172838700ea))) (q (q (w 0x15c223834291e3 0x111e0148b9480af 0x76a56ac5cf0ac5 0x1ac52b46718ce2) (w 0x116c07d86d695af 0x2b6e24b84c28daf 0x2b7608e80051625 0x16824fcc9f90569)) (q (w 0x2b960198adf8996 0x2c0e13d82a90569 0xe1c3bb4b058d36 0xe1c3d44b1390ea) (w 0x6ec0d14b1b8eaa 0x145e28b8059163b 0x2cb60438ab903be 0x2cde0ee8a511639))))))) (q (q (q (q (q (q (w 0x1a6a59dc27b0569 0x284a5a2c27f04f6 0xb942624b4985a6 0x2b9e06a8ae696b3) (w 0x260a5adc6db0939 0x294a5b3c27f04f6 0x1c0b44b718bb6 0x8e45baca530446)) (q (w 0x12cc25a856296ef 0x2dfe2c384a496fb 0x2e0643a82e51199 0x135a2fec5fd0ac5) (w 0xbfc2074b8386e6 0x2e2e01482649713 0x266a5a4cb4909f9 0x8741334b9182be))) (q (q (w 0x2e7602c8614972b 0xd0a5d7cb9104c9 0x1540274bb58a36 0x2f0628c84a4976f) (w 0x13fe2688bad09fd 0x23825d6cae70025 0x1d9a5e6c8cd09b6 0x28743304be388b6)) (q (w 0x1ce039809697cf 0x133a5f4c2e109a9 0x13b42e94bef894a 0x97e10c825e97e7) (w 0x2fd61d5815d024d 0x2ffe06a80db0e65 0x30163b4838910c9 0x98a605c21904c1)))) (q (q (q (w 0x2372608c5d30476 0x1cca60bc8c909b6 0x504314800f0026 0x1a3a60cc1f503f2) (w 0x7d4314800f0026 0x4c3634c1b83f2 0x22fc613c009001e 0x1cae39584d69867)) (q (w 0x18525e3c0d5178d 0x26b261dc005067e 0x21c5fa8bff178e 0x148454f4c3d8e7e) (w 0x257405d89aa987f 0x1f7c43c4c438016 0x10ba625c8a71116 0xf742064c4d93de))) (q (q (w 0x31462158b54989f 0x314e0f0870b06f9 0x15ca545c2011515 0x6045294573874e) (w 0x31661ca8a9a98ab 0x22fc45d85911185 0x19e03381c69187 0x2400780130259)) (q (w 0x57c27f4c5b8962 0x3186009812698bb 0x235a631c141001e 0x2262632c8db0b22) (w 0xad2633c7bd08ba 0x170a634c28703f2 0xcc1be4c6b89b6 0x2f405f805e98db))))) (q (q (q (q (w 0x29aa05ec1150226 0xc4c55a447188e2 0x2ad620684111356 0x1f7a637c04b038d) (w 0xf7c2ea4c71883a 0xac5c54c738b56 0xc6418b85d69717 0x2d265a486dc8633)) (q (w 0x98263ac0d904c5 0x1641bd4c7782be 0x1d245384c7980a2 0x2f2c5c64a718c0e) (w 0x175a63ec4f918f7 0x13d463fc5d31776 0x34451b4c81850e 0x157220ec273083a))) (q (q (w 0x15b42f34a3781be 0x35406d877a9907 0x314e0438c52990b 0x1e3c00780130ef5) (w 0x1b4a3c7c78f0012 0x22cc009800f0012 0x4c0048128990f 0x3c00487cc9913)) (q (w 0xad2645c8690026 0xd7c4e84c8d8402 0x174a1afc14d0986 0x26ec2454c8f8ab6) (w 0x1f341c38075064a 0x104c1bb808d0fb2 0x175442787d50abe 0x17742ef84530ba6)))) (q (q (q (w 0x1ff400b8c8f0c02 0xb0400880150586 0x28b426147fd8016 0x1f1c108814d052e) (w 0x294c24b80fb0326 0x1b1436987d50d1e 0x1f0e09987c30d2a 0xddc245838710e1)) (q (w 0x125c1708773114e 0x26ee04684c3098a 0x64c10880fb052d 0x258c4dd87b51192) (w 0x196432e896d0dc2 0x130a4ddc3290cae 0x209c24b832911ee 0x2af2194c9bb105a))) (q (q (w 0x250c08a806d053e 0x53c02f88190c86 0x192a321c11f028e 0xe9c1d183250726) (w 0x2a64220848b0982 0x190c36186d50dce 0x209c07d8497029e 0x20b440b88230eba)) (q (w 0x190e04688210f46 0x1ac03a837b10d5 0xa5c33b89791286 0x22b40c6821101f6) (w 0x1ed4424876d1192 0x190c0a6814b028a 0x23e4261418d8652 0x207c24b8193029a)))))) (q (q (q (q (q (w 0x6360c688971122 0xe8c1c38393065d 0x2a64220848b0322 0x25b44de8963052e) (w 0xca607d86570cba 0x1ac03a837b10d9 0x8440a6832903a2 0x20a445188d11126)) (q (w 0x1edc3b788c51162 0x9220c6c08d031a 0x8940048329818a 0x6320b3c1670f86) (w 0x59c04d8013044e 0x59e04680190826 0x1c00986971815 0x2e2c55383aa831b))) (q (q (w 0x190c34b87c28c87 0x7940b3818d020a 0x114c2ef85dd0bb6 0x282c276855f09b2) (w 0x174c27b82df068a 0x1ff463985bb06a2 0x18042ea8c8d03fe 0x10ba0b3c9af056a)) (q (w 0xca20c6ca8701be 0x34007818d044a 0x13dc2768167000a 0x31cc1a885d30baa) (w 0x7fc2dd85db0c02 0x323c4d78c8d056a 0x9845314167856a 0xca62768bde831b)))) (q (q (q (w 0x190e2ba87130399 0xca43478497029a 0x7940c6824b0422 0x64c0a0812718b6) (w 0x177464381ff1306 0x4c00780090c3e 0x12dc2d285ad0eb2 0x32344d781670b1e)) (q (w 0x2f4a0b3c2b503fe 0x130c2ba818d89b2 0x125c0a6891f0e2a 0xa4434786770cea) (w 0x92c0e481930652 0x7f40ee46c38422 0x177464386c31306 0x176c30f81290532))) (q (q (w 0x3c004812718b6 0x5042dd83510026 0x1b0e0b382a90556 0x49c36182610865) (w 0x3c3ac80130012 0xaac0a085bb06a2 0x174a361c1670552 0x1b0c0b384f90bf2)) (q (w 0x1b0e2d285d282cf 0x222a389c0d11365 0x158a3e1c865064a 0xd7c2fb47fd8566) (w 0xa04219851f0d36 0x173c2e5855b09b2 0x1a54276868f092e 0x176c00780130012))))) (q (q (q (q (w 0x14d429e8c87096a 0xd7e0b38287050a 0x5344e88a85049d 0x274453a82968bef) (w 0x3ec34d8b690326 0xd7c23487d50d8a 0x13b434784970422 0x10cc28f855b09ee)) (q (w 0x14d464381410502 0x3c00980090d2a 0xa1c29e84b50bb6 0x7721afc167050a) (w 0x4a4093898315a2 0x4c0a0800f0012 0xa1c14284b50a7a 0x17da234c35f02ce))) (q (q (w 0x1a3c2fbc211092e 0xd7c23481c917be 0x2464385db0d2a 0x10cc62d800f0026) (w 0x12d428f85350a7a 0xa1c140828504d2 0xf34374435f82ce 0xc1c0bc84eb0696)) (q (w 0x131c28885790aea 0x64c2fb81cd0986 0x29cc48f8979092e 0x93c3328a230cd2) (w 0x2522234c14d0422 0x176c30f84690bba 0x19fc15b868f09d7 0x10cc13485bb0a8e)))) (q (q (q (w 0x59c14282870502 0x16ec2a384ea856f 0xa1c140843304d2 0x210c4578167050a) (w 0xa1415b8009094e 0x22ba15bc167050e 0x3c253884309d6 0x9a42dd8547056e)) (q (w 0xa1414382810866 0x11a464342b782ce 0x22bc2ed88bb0bba 0xadc00984a71086) (w 0x10cc13485bb0a8e 0x59c1408287050a 0x316c14081c90652 0xade0b38285050e))) (q (q (w 0x260c0fe8b7d0d35 0x59c1438285056e 0x784043839c856f 0x2942219c00702d6) (w 0x14d609884eb82d6 0x14d4591870d10fd 0x11b407d82d107b6 0x224441384530f6a)) (q (w 0x1a4a168c8c90f22 0x125c4ae841b01a2 0x1f643e3840b0422 0x213c3c187d50d2a) (w 0x14d452882c50582 0x1eba33fc08d02d6 0x19ac07d86b7158e 0x3441d38c470d7a))))))))) (q (q (q (q (q (q (q (q (w 0x50c0c481dc8d7b 0x263c082875a8dd3 0xd6c168867f000a 0x641ad84330ace) (w 0x173c30085dd0bbe 0x2ec42b385cb09da 0xa1c14082690ac6 0x176c0ff808d02ce)) (q (w 0xb461af82b70556 0x11a2033c1a500cd 0x220443f883710f6 0x1e443c68468834b) (w 0x2242219c7810f26 0x224c41d888d08d2 0x6960d284330d7a 0x2324219c14d159d))) (q (q (w 0x2dec299467f905a 0x122c2868323084e 0x1b044b18a830882 0x3ec26086e50dbe) (w 0x1e8c410877f092e 0x20a440f88171046 0xa5a35ec08d0866 0x84407d82511362)) (q (w 0x1af441388910f6a 0x324170867f8cfe 0x6940c9840d0816 0x69641388c9118a) (w 0x10cc35ec1931051 0x15c24144338cfe 0x10ca02bc37f0816 0x15c17089d31756)))) (q (q (q (w 0x19c002800d00fa 0x114c0e481a7073a 0x11b41ed83c70702 0xf1c1ed81a506b6) (w 0x173c1c0835b08da 0x2ec42b384d909da 0x114c2ee85df0ac6 0x9a42dd85470bd2)) (q (w 0x7fc0d381670502 0xd7c15b82ab0bb6 0x172c2b1405785a2 0x7fc15580570c02) (w 0x15e0b3835f056e 0x232a0b3c60f0e8d 0x2f7c0d2c82f08d2 0x234c45e8c2704f6))) (q (q (w 0x12942a388dd10b2 0x273c3f742b784d2 0x125c04685f713a2 0xd7e3078c1c85a3) (w 0x228447e89dd15d1 0xd7c3cb43c7811a 0x1e4a1edc08d114e 0xf6c16888a306be)) (q (w 0x12945ef808d078e 0x23400c82b704d2 0x241af87d88867 0x9ec3c7800f0026) (w 0x23400c82b70866 0x1f6422d87d4856f 0x3c00980090d8a 0x1edc16887b486bf))))) (q (q (q (q (w 0x207a219c45b0f76 0x224c44b88910bee 0x20842fb88a088db 0x11b421988a3114e) (w 0x12941af827b17be 0xd7e046801904d2 0x3c00980090fb1 0x11b630789148867)) (q (w 0x228c45382d11141 0x1e5c2fb877e85a3 0xd7c15b44838f26 0x22f4234882e856f) (w 0x10a446e885911a6 0x6921afc8fd0906 0x237442c88d3117a 0x1344168835f08da))) (q (q (w 0x6415b827f02fe 0x23413484a50a8e 0x122c22d87bc82ff 0x844127866b12c6) (w 0x11b446e8899105e 0x19320d2c08d04d2 0x1e5c3bf82130cda 0x21ca15bc60f0852)) (q (w 0x133c5b782e111e6 0x1400589f686bf 0x1a8c1af816b0907 0x234c41782130cd2) (w 0x287c15b88dd1132 0x9a425281a50826 0xd9a0d2c143011a 0x2dbc17088650f86)))) (q (q (q (w 0x120c0b582b7899e 0xd7e0468413143e 0x77a15bc08d056d 0x19fe002802b0346) (w 0xadc17087f310f1 0xd7c33f816b099e 0x19a433586a30d6e 0x229c44588210426)) (q (w 0x2cdc0a181a51146 0x12940bf8b450e62 0x5fe28f84b504d2 0x5fa0d2c67f02d5) (w 0x14f415985690702 0x177c2ee80570ffa 0x227c219417f8bb6 0x4c004868e856f))) (q (q (w 0x84a1afc8af001e 0x64c0a681cd11ea 0x229c41088a31142 0xb461688bd10867) (w 0x17f60bf85fd0569 0x1b8430285bf0985 0xb440e6865912f2 0x2344508497029a)) (q (w 0x64c45488a71042 0x12940e48bdf1146 0x130a168c08d0032 0x1b842ba82130b7a) (w 0x195c32c8a2312ce 0x84424b814d039a 0x207c44c88910326 0x187a2dec893112e)))))) (q (q (q (q (q (w 0x25941b545bf8026 0x15c168461f839e 0x8040f285db0bba 0x21e2168c5fd03fa) (w 0x98c06480df18e2 0x25b44c88297040a 0x21e2347c6570cb2 0x37c24b8a5f0d26)) (q (w 0x99410288a10192 0x7340a1826109a2 0x1ebc3c580fb0d1e 0x228c45488050326) (w 0xb4404688a71116 0x177425285df00ae 0x7f40f2817f0bb6 0x1f7c43042d18bfa))) (q (q (w 0x37c30a8a5f10e2 0x134413280c901b6 0x1ac0a1831f064a 0x1b044a181cd0882) (w 0x19dc33c89790d6e 0x221a349c193011a 0x258c246860f07fe 0xb8432c865d1322)) (q (w 0x50c2678a5f039a 0x98459780c901be 0x1a4c14b820504c6 0x982349c193011a) (w 0x193410288190a8a 0x116c3de860f121e 0x15160c9808d0d26 0x1eac0648c710ef1)))) (q (q (q (w 0x250c0358661023a 0x1d2c32689911032 0x3ec3de87bb0c1e 0x1516046854501e6) (w 0x534281c5030c99 0x1ef43d187b50c1e 0x84446e4693811a 0x181414b89cf0c1e)) (q (w 0x23432b897912da 0x20bc0a688ca8dbf 0xf1c06783da8dcb 0xa7c30c86fd0a66) (w 0xcac21f82950146 0x25b454182bb0646 0x2c3c39a890f0d82 0x7c372860f1276))) (q (q (w 0x1b7c4a181cd023e 0x2f7c349845b01f6 0x2342a381930a8a 0x116c60e8792803f) (w 0x7c46987b70c1e 0x177425280570bd2 0x6410081e50bb6 0x17f40fe82d1011a)) (q (w 0x3d455e401f82fe 0x81414f829b121e 0x16f4597889106f2 0x734036814309a2) (w 0x183c32688191286 0x1d9c44c87ad0326 0x7c449883b111a 0x177425285df00ae))))) (q (q (q (q (w 0x8040f2817f0bb6 0x7f4168808d0032 0x1824302401f8bfa 0x73402081a88147) (w 0xf842dc404183a2 0x2741078254819f 0x6a61d384a0823f 0x4ba168c5df10ed)) (q (w 0x12cc2e843c78b32 0x12412343db896e 0x534462404980a2 0x91e0e889431052) (w 0xeaa250c52113a1 0xe243e4454594a2 0x24ac22045b98c12 0x1a4e49185c28b7b))) (q (q (w 0x138236fc45f0d11 0x117c34646fd88c2 0x118436f470d88c2 0x1d6e2b68a528dbf) (w 0x15441c581ab0a61 0x9b430e438b8aae 0x116c0b3453184e2 0x1e0e539850c8f03)) (q (w 0x29923c6c459091d 0x19b4127478f867a 0x55e0ab89ea8fdf 0x1ff64ab81bb0db9) (w 0x208e29087830145 0x27fa427c4e10985 0x104c42348ad89b2 0x23e657285d291eb)))) (q (q (q (w 0x248e18f83811571 0x30ac00280331471 0xe1c3a3492b83c6 0x11024a4c7ab08ca) (w 0x167a283c5f50a0e 0x17cc1a7830b07ae 0x12342fa848f0226 0x50c0ee411388ca)) (q (w 0xf5e38480a2869f 0x16a42cfc2850ba9 0x18241cb878c92bb 0xe5c23287468f1b) (w 0x2596304808d10f2 0x7f444187650f56 0x26ce50f8ae89307 0x220c4308b2d0acd))) (q (q (w 0x1d1c4b28381070e 0x1d943d5860b08ca 0x260e4c1808d10f2 0x2b624ddc453168d) (w 0x8dc4d749eb8bc6 0xac2d049f78472 0xa2e1458b1e93ff 0x168a531c45b1531)) (q (w 0x17744404a65879a 0x2a1603581de94eb 0x844553c5db1109 0x2b4607f890e959f) (w 0xa4c591c5df15b1 0x2cb62ed88850422 0x21da591cb230ce5 0x185a3c0c5df0f02))))))) (q (q (q (q (q (q (w 0x1e043d54b45853e 0x23bc114837a968f 0x2345a388868453 0x23be3b28879072e) (w 0xe5c046845302cd 0x59e43c88830eca 0x22240fe88ef1105 0x20343984b479306)) (q (w 0x24341094b69830e 0x17f4442814309b2 0x220c2ed85dd166e 0x9044778a1f0c02) (w 0x183c15482b516ae 0x2eca2fec88710f2 0x2cb443b867908b6 0xa643d58a1f0bbe))) (q (q (w 0x221c43c860f011a 0x21de40e89831112 0x2da444183970f01 0xad43b287ab0512) (w 0x23443c85fd10ee 0x221c4c18889103a 0x183463545fd968e 0x13640bf81668f03)) (q (w 0x123436689010b8e 0x17fc15a8b57143e 0x207404688790c1e 0x2d1c44389831112) (w 0x21e20b3c5fd08a6 0x1754209808d153e 0x16b414286010a3e 0x7d43b287d10552)))) (q (q (q (w 0x15c44181e503f2 0x17f622d874682ff 0x33443f815104a9 0x3d40c4861b183e) (w 0x84453f829101f2 0x118c327868d110a 0x259c20984270842 0x1d2c48a874712da)) (q (w 0x1f3c43d8837161e 0xa1c3c38765072e 0xaa415587d10f56 0x15c44186110532) (w 0xa6c0f9809882a3 0x109c2108463021e 0x1d1c59180e90c62 0x20dc58f8605122a))) (q (q (w 0x1eac30887cf10f6 0x84402b8883072e 0x1e1c0d385db110a 0x9a414287650fa2) (w 0x21e40a882b518d2 0x59c0bf881d011a 0x167a074c9831112 0xe5c3a3410f8b5a)) (q (w 0x21e4308876502a3 0x114c02b8883011a 0x260c444816701d2 0x83c08f867281d3) (w 0x93a08fc64d0cda 0x2c420b3c271028a 0x182c04687ab143e 0x1eaa0bfc88910f2))))) (q (q (q (q (w 0x8b42f941f38546 0xa8c23281130ce6 0x258c32088370f56 0x182c58789991276) (w 0x222443c808d13d6 0x44e2b6817f0b76 0x180a0bfc4590be5 0x179456c42718326)) (q (w 0x21e430582711102 0x19cc4428211011a 0x84443c860b011a 0x207408981f3110a) (w 0x44e44480e91002 0x2ab430d8b5b09c5 0x203444141f3841e 0x167e2ed811289c7))) (q (q (w 0x180e2ba8a650af1 0x194c318c7210932 0x29d2329c6170c3a 0x167c442821104e2) (w 0x6445684787903a 0x164c04f83ad0c32 0x2c3c51185750af2 0x3fc16846878d0e)) (q (w 0x7cc0f3876485a3 0x1f3c43d8837003a 0x2a241294877807e 0x7340e9887710ff) (w 0x138a43bc14d052a 0x13140f284d909b6 0x9600e802503a2 0x220c0e881e51019)))) (q (q (q (w 0x131c26c84db0042 0x14c436d849d0986 0x62c0f9802504a6 0x20dc44088770322) (w 0x7ce0a687cf10f6 0x127603580f314ad 0x64c14a81d310fe 0x9b40128a2089c7)) (q (w 0x93c12a81910316 0x21ec41b829102ce 0x7ca012c14d0f9e 0x138c44080250422) (w 0x25b440c866d0dc2 0x2c3c326874b023e 0x2a241094025829a 0x12642ca8574823f))) (q (q (w 0x1eaa0f9c6d9025e 0x52c0f9861901ea 0x59c0c8818b023e 0x84453f82710522) (w 0x288c33685db110a 0x94587864d12da 0x20743e7887b106e 0x23408980e91002)) (q (w 0x9643c88870c1e 0x1e1a08fc1e503a1 0x18440748801011a 0x44c01280571106) (w 0x62c0e6402590f2 0x12740e94167835a 0x138e3268819121e 0x19343368b570425)))))) (q (q (q (q (q (w 0xba23c3c8870c1e 0xe141c886f90d02 0x184426285570716 0x19bc065827885d3) (w 0xba426f86490082 0x8bc0a681d1003a 0x9a42718193164a 0x1c0c0b3821304aa)) (q (w 0x242c40c866d0dc2 0x220c308864d0e96 0x8443c385bb00ae 0x20dc0a6859f110a) (w 0x200440e87cf10f6 0x23408985e901d2 0x106012829910f2 0x23443c8787154d))) (q (q (w 0xa9a13cc113103a 0x652153c67d01ea 0x1b6c069861d0466 0x7cc31c86870932) (w 0x127404e81cf035a 0x288c3e7887b106e 0x24043268819161e 0x183c108890f0e96)) (q (w 0xba4544828a85d3 0x183c108890f0a02 0x8cc0ca80d285d3 0x184c0d686370c2e) (w 0x127404e89430006 0x1f3c43d8837188e 0x2404326866d1032 0xb44544860f0e96)))) (q (q (q (w 0x183c48782e91102 0x1872001c8850422 0x12642bb86db0b2a 0x288c0f98687013e) (w 0x2d5c58f409d961e 0x62c0f98619013a 0x84400181930322 0x52c0a285db110a)) (q (w 0x183c5878a2304f2 0x1f3c43d8837110e 0x44c0748801103a 0x1040128879011a) (w 0x276567881c8007 0x1e2069c6db0c61 0x155c1c28397003a 0x18740bb817b03a2))) (q (q (w 0x64c0c880d30c5a 0x93c12a822f09c6 0x288c3e7887b02ce 0x19343368819161e) (w 0x1e6308890b0e06 0x34e24e816d039d 0x21ec30e829f0f55 0xc3427441678f9e)) (q (w 0x6b40d885550aa2 0x192415388ec82db 0x1c8430182d102da 0xa2c11781670dd6) (w 0x1f3c43d890f01a6 0x220c2dd85e9103a 0x193440c8a2300ae 0x2c3c04e890b0e06))))) (q (q (q (q (w 0x8bc04f8c4681a7 0x15dc24c86db0c36 0x62c32982330aea 0x51406981930322) (w 0x167c44280790296 0x1934511866d013a 0x1f3c43d8837161e 0x9404685e9103a)) (q (w 0x3a440080410b76 0xc02b88830c22 0x2faa001c8790226 0x962b385690a7e) (w 0x18d2020c1930521 0x15741308a51131e 0x125c411407982be 0x266c11d899c813b))) (q (q (w 0x3a60fd8b6881a7 0x30ba089c4970af1 0xc6c5b2416794a2 0x17520b6c64f0d86) (w 0x2fdc2d684fb0636 0x5ee03a836a82ef 0x14420cac6ff0a65 0x6c624b8b0f1506)) (q (w 0x9e611c823d04c1 0x294a145c3251501 0x3c42b142a782aa 0x13b40fe8b2e81e3) (w 0x11c19742d18502 0x10641c38872808f 0x234a174c48d091e 0x62186c2e51242)))) (q (q (q (w 0x1ac0a181cb03c2 0x2140b041cb83ca 0x5861cb88da810b 0x6f60e181bd12ad) (w 0xba424684190ee9 0x1ef458d82c885d3 0x238458982c88717 0xb26174838b08ca)) (q (w 0x1d7c3b183850ee1 0xe5c20c88d885d3 0x22921c5c48f091a 0xe1c43144e38c12) (w 0x1234248845909d3 0x180e22c8b608b3f 0x3222316c14317d1 0x2f7a318c141001e))) (q (q (w 0x116c031463782fa 0x23443db884d0fca 0x16fe45d85be80c7 0x232a31cc12704c1) (w 0x1d82186c8dd061a 0x11643b3464988b2 0x3ec3d4466f8eee 0x56c529467d90c6)) (q (w 0x12bc25585c08d0f 0x1bae27685d68db7 0xb1e16382c1099d 0x234c449841900c5) (w 0x18e6095863880c7 0x11a37fca4511a5 0x286c12a4047868e 0x1c861088672868f)))))))) (q (q (q (q (q (q (w 0x140a3afc7c31145 0x15bc21f47618286 0x5345ac47878882 0x2400986c48f9f) (w 0x4c3564801801e 0x15e2406c00f0012 0x1b7240ec211074e 0x224a43bc5630386)) (q (w 0x186243fc8d508b2 0x174a07ec0fd01fe 0x28f40e948bb8b52 0x24360e1856291df) (w 0x2b6a186c30d10e5 0x25244444921829a 0x15c46949498eca 0xa5a4c1c8d5119e))) (q (q (w 0x7fc62d49eb8c4e 0xaac1548c329437 0x1ef461b8898947b 0x236a522c8d311c2) (w 0x233a532c6110c16 0x1d432a4a758326 0x2a064328769180a 0x2a2609b813b0405)) (q (w 0x274221cc1930871 0x2ab63da8aa7892e 0x1f52567c1ff0569 0x1f56009800f0012) (w 0x21ca406c8b71019 0x1f52568c7850852 0x10a43a947d5911e 0x123c56883870eea)))) (q (q (q (w 0x2b641494b23891a 0x1e6c21488e095b3 0x2d1e23287bc965b 0x2d5e3d4846510e9) (w 0x124424684591625 0x236c23287b896b3 0x2c8c22c8b2c96b7 0x1e6c20d888896c3)) (q (w 0x2d1e5a388e096cb 0x23fa5accb6116b1 0x12342478ad1070a 0x2da64c58ae896c3) (w 0x1d625bdc27914a5 0x7bc61f4bab86a2 0x1164337887f112a 0xf541414bb38bd2))) (q (q (w 0x24941c8834d1202 0x11b4574874b09b6 0x2f4e1f0840c8507 0x99420880330181) (w 0x19560f7865497d3 0x364551812d0c55 0x2d7c58082f5169a 0x321c32487f69547)) (q (w 0x167a324c7d51916 0x2d64337889b1006 0x1f745aa459f9646 0x16323eec57d0b12) (w 0x133a5acc5d30992 0x2e325f5c40b0b92 0x15ec5f584070996 0x1f7413189f316b2))))) (q (q (q (q (w 0x97420384d696b3 0x307e2658410983b 0x2d542e98c1d04ca 0x1f745ac85870afe) (w 0x7fc48682b48fbb 0x103c265894c921b 0x2e8c0ff843505be 0xf842c64b59827a)) (q (w 0x309e1008a5c983b 0x12343378bb302c1 0x18ac20741618922 0xc042c289288cdf) (w 0x12e458082f50c42 0x38409643018bc2 0xc7c22840e181b2 0xa046088c7a825b))) (q (q (w 0x21c41c387729767 0x30fe0c98502985f 0x157c5b74c719102 0x58c51d833d12e6) (w 0x5a419a8aaa98e7 0x2cec0f28c7118e6 0x72409f82390432 0xd02639c4a50286)) (q (w 0x11421a0c4a5142e 0x20242b485e706e2 0x1d640ff83410182 0x10d41ef82dd05b2) (w 0x2dc208840d0626 0x99c003800d0166 0x2a5c46b434197c2 0x1884337437191b6)))) (q (q (q (w 0x64c46a43df85ea 0xbcc3c789728cdf 0x18ac49489fd169a 0x12e417a862116de) (w 0x27446c42f389fe 0x237446588d30dfe 0x58c51d409d91c2 0x12e41ef462b97c2)) (q (w 0xcd46368a8687bf 0xcc543433597c2 0x1a1a3c7c7a717c2 0x16442f84687826e) (w 0x1ddc2908aa68f4f 0x24a63b787710ee6 0x236208fc11f0569 0x2604484497386e2))) (q (q (w 0x28ee3ba891b0ee2 0x31f2636c27f0d0d 0x103a63ec27f026e 0xaac5674c8985ea) (w 0x1d640048992959f 0x5040048c60991b 0x31865298009801e 0x7a506c90b1419)) (q (w 0x2cec11d86010ab6 0xc4c21a4c8f8552 0x266a21ac40d0822 0x136c5064c918b4a) (w 0x2abc161892e9927 0x31441e14c9585ea 0x2f6a628c0b70b06 0x266c64bc17d0bf2)))))) (q (q (q (q (w 0x313c2da4c9994a6 0xa043ee4a6f94de 0x80427886dc989f 0xedc5514c9b826a) (w 0xc42038ae09547 0x32760df820295c3 0x103264fc4ed1719 0x9145ed4ca18b12)) (q (w 0x5443ba4ca39512 0x294a0a8c8d9168e 0x29a2652c9e5133a 0x2dd45974a6989b6) (w 0x233c632835696eb 0x164414e4ca791ae 0x233446488c5053b 0x7bc3e04ca9918e))) (q (q (w 0x32ae2908b148f83 0x1b24164894910c1 0x1ecc40042c99216 0x28ec1cb8b5a9003) (w 0x242c3928ae9122a 0x1eac4b288889293 0x252420c87651106 0x169c21747658b76)) (q (w 0x327c5f98c4f161a 0xb7421a49658bc2 0x98c10d85890eb2 0x262c4d9475981be) (w 0x24342c48c1e989f 0x37c3ac826304ca 0x32be2f18c4e995b 0x25942f08c9b195a)))) (q (q (q (w 0x159c4c58ba892cb 0x7fc5ed81c30bc6 0x120410d85bb1756 0xce25d4c9650392) (w 0xce60028b8b020a 0x2fa413283b702d2 0xb2459383e901be 0x313c4868758995b)) (q (w 0x32b412c85e309fa 0x9664b281c91752 0x9643acc1351481 0x7244b284810436) (w 0x2a3c28985d884b3 0x37c21783190626 0x13b45f98bb307c2 0x17946274313993e))) (w 0x2f1c4bb49658626 0x2bfa520c223001a 0x2c0420783d9016e 0xa8f85ea))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14362787926),(4,1026919682631073959),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948624),(12,11677712430),(15,16980517096),(18,616566985757421333402327842989),(28,16617053857904990317674203731435069449),(32,1414189110893363247),(35,262473514573408822846990909467),(36,584376614251204040031361687691),(39,7158129430352400441490),(43,16980582641),(47,16616688715103144019930474951534026758),(49,41210976791878305329831500558063296590),(51,584378428230265301131251261578),(57,82209907568657337390530567),(60,8523269561548874842287),(66,1040445325188653191),(70,95),(73,1414199006162493482),(78,5111781311528574073260271264006238),(81,233104854622302),(86,127007553347719),(93,100615448510550),(94,3166841946425577600608726120151796729356886022),(96,8486470663288824971398),(103,1135043461982658745),(105,5111783787408652626005323712716967),(112,1022435325195247754),(113,117659959222411),(116,1139543209292456105),(120,5111783787106126014170596113776812),(123,85837127803408787347546131),(126,14942272563556993163270),(132,132502963167313),(133,120410952851598),(135,139104932790453),(137,13651108587333000773682),(143,11142680198408739012622),(147,873790146729820294),(148,873792345753075846),(149,873796743799586950),(150,990912328638873675),(151,14905419600110310195234),(152,873793445264703622),(153,873797843311214726),(160,107214464712872),(168,76171477301716485311045726),(169,10847144907794660253702),(171,1121523315976298665),(176,58491143576038367689501263340250005551),(178,8523413684433464967302),(179,1053939081573400742),(180,1035923583082487942),(181,1035927981128999046),(182,76473745663680668939780273),(187,626472924366146514227314466984),(189,100948774286038799349047313),(191,114852675792886372848328764),(198,136901546647657),(202,2515296122368525333366585419956258),(206,981902926401323098),(207,95669055742090),(208,128654538801323),(209,128654404575370),(210,579425458335593382413841268903),(212,13651113095329869389879),(216,38689869460746878073782314),(217,128107534688406),(218,124523344187269095199424524),(219,69521315270132641979064454),(222,1121528813870096557),(226,576949579437753854169768378502),(229,51680335159311),(246,74962330022141614280065170),(249,549957784193497929607120731413282958934050),(265,1396179110161997862),(267,282280554095039643588122443794),(271,103916064104594),(272,133053122248883),(273,133052988022930),(274,133053122240658),(276,1080985420496978062),(282,8523422700980246069390),(291,91282533493058971835424782),(300,5111768931823883499477948252799023),(303,6789226077373867409555),(312,4722848419710847303727),(316,103916131229862),(321,174245177351909006016041879820547788570690),(325,13355929156955451023407),(334,940873120095347694268727517244),(338,1135008273248100519),(339,8929052894624254124201),(347,98967590600800),(355,15571148995),(356,76171477184665776489767006),(357,14794739153262386675778),(360,75264524651093524567433384),(372,131955220553809),(373,6937391252185562137352696987500616),(374,6775131975356348764950071230414920),(377,5030636817228700979763500968902807),(380,1035947225669755014),(382,963883583378350214),(383,1035941177416278150),(384,614091710584567811828033904790),(390,41210976791881934985081509031482941478),(391,130567825837508035028238344),(393,623997044361412297609023258807),(396,136903225057464),(398,8892371093803075444872),(400,2028466290842674116885172300431366),(403,127007620407462),(404,75264524642109965081100456),(406,12175256455500821782538),(407,262473514573395310948597170186),(410,599232499923529774631753007250),(411,1878064824006098994),(412,8043609179083913617494),(416,343045836833115185475874789863028195377302),(417,1053962173263995018),(419,16624574905800796888285198),(420,1630361895557636173),(423,96768768688167),(424,15369437304),(425,37783211944483109133058077),(427,13651113095330943262770),(431,1035926881885814886),(432,1121528814205796553),(436,1035927976296177703),(440,623994928666900496128685047864),(442,72544146377539579370864806),(444,130873009199294453656182826),(453,7140022271285145518107249622048785),(469,873799495061913738),(470,12470404365078758055954),(471,282280555275775397087943393298),(478,1089990970954121427),(479,981902380739747986),(480,100949106390486919353589774),(481,1089990970819895442),(482,1089990970954113170),(483,1000293334991506301463919132706),(489,111225898279992691517685777),(491,202868284858462),(493,16711983320),(495,74962256293718162583183510),(498,11142189231282564939793),(501,16308322400),(504,9298244509316563935374),(506,93698170950993854387904562),(507,1585329197751664719),(522,73148055835491134084399250),(523,1040450275608486035),(526,38690090808156164995727385),(536,16644776150),(537,599233709660893490676788232239),(538,1117010919316668566),(540,3947873475242431397902),(541,38689869442725882091987023),(546,1121528813870399654),(547,118211594018951),(549,968356942811578464),(550,131949784858685),(564,19940752691209069401735408180477222959),(565,8929305058264664907793),(566,544988887534731344),(567,16913244378),(568,13023964328121953026096),(569,127008760782983),(572,1585329197751697487),(573,34760011924705551143452694),(576,9298194942231261364398),(577,118761685573767),(585,12322934001327489499150),(588,194620672491619),(589,282281160255261575416230772770),(590,1812127759),(591,9187573052624927908041),(592,13356005721448725102639),(593,16242229475),(594,16242262243),(605,14697709664),(624,2454431560583041301546289728946210),(625,131950053400672),(626,2535600816102142132265419658395682),(628,8043708210992957235217),(629,69519950035413760782459014),(637,1080992019110232232),(638,1117020816129196200),(639,9150666051479267508390),(641,4722789847626051567654),(643,517286689427102108695301729244003095109658),(651,15906463915),(663,2271899778577775247328590166507564),(664,123617129618052973334986786),(665,13429788193594314162220),(666,4665434584587745759659155688407174),(673,13577312604388730871887),(674,7158165463547868733606),(686,1040432681274695830),(690,8892375592454766067885),(695,2332724719933924086383570313297926),(697,13651113095330339184727),(705,16443400371),(719,871585959134110393703982702686),(720,1049465169229701254),(721,13724936103172250435636),(729,1135043461982863540),(730,1117027414004367540),(731,1135041812513849524),(732,37783101309054662545375249),(734,28413151371721600210911258),(735,1089970077414260850),(748,1121528813870399686),(759,1508763056686546982),(763,34760602292582298771972143),(766,4722803383716654219293),(769,38690238436157450376405052),(770,28455207006),(777,14351864145614343323654),(778,8486466158039661658246),(779,14315123789751604543522),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,232756908816962640674497576974),(784,125908511481958),(785,75264635363109006095352008),(786,1544765462205054998),(787,3547451),(788,1026919682966675591),(789,73148535306688323862478934),(790,127558851551271),(791,15200693644017212915800),(792,1026919682631098536),(793,3514641),(794,873796744135131270),(795,70126220951324129169359015),(796,7158165463545855164550),(797,3514649),(798,3547417),(799,3416349),(800,3514653),(801,287236849347309189185243791398),(802,14499591230488700059682),(803,14647165183078376472610),(804,41875428490876227937087657353061081170),(805,247614002861602096447494873094),(806,28992077918),(807,1139547611231617208),(809,4125806661722910743014263376384913609589063714),(810,37783101309046963816243214),(813,20335034462),(815,316946806048744545341571121166),(816,118209782169742),(817,68915929865480813361356946),(819,129204361674891),(822,3547447),(823,1135035757279698987),(824,70729134109445421756694666),(825,576512433376870426),(829,12802463769505168965646),(830,119860592492571),(831,8633868956249298886791),(832,3187015),(833,119305401016411),(834,14647165200672710262850),(835,1089998115766198441),(836,14942313105852063088706),(837,8412692696942356586638),(838,15052993570294320398402),(839,50348242756843389221265754395991293977),(840,1062978720112394410),(841,4722911482203211546680),(842,1089951383434608754),(843,9187564044322335940742),(845,8412526042313250930856),(846,3023183),(849,3481935),(850,3514703),(852,3187027),(854,1080944184179867760),(855,3383639),(856,2842967),(857,2596433184796368979650289248952342),(858,2974039),(859,3514711),(861,3383643),(862,1053942371987087403),(864,3514715),(865,1139547611231748280),(866,80273610948636),(867,1116972981198831736),(872,13577312604388663763017),(873,1053922586415644778),(875,38689869415704284327763997),(877,1693423836756484184),(878,9298244509318241452204),(879,122408351372412926619615298),(880,3449191),(881,1035929630799093894),(882,9150620988537844391975),(884,96768767647783),(885,1121528813870317752),(886,3383659),(887,2973999),(889,873797845257437327),(894,170161290163813531935665755039884986646562),(895,1117021362126258219),(896,15705358563),(898,8892204438074592379026),(899,3088753),(900,3481969),(901,136355079839911),(902,123315045737123898500644930),(904,1360145914492403726),(905,26296350433632499542474777),(906,3449203),(908,1121523315976560841),(911,13761568335255637671942),(912,4722884448507866308634),(913,68725987041368),(915,1035941725024346255),(916,13023977843318680387640),(917,8523413693231168536710),(918,316950433269082898276803076125),(919,114363102445743),(920,128655277023401),(921,7158124910807975280774),(922,4722789871818260430877),(924,100067437764751),(925,2842959),(926,788225053686874250),(927,13893132463),(930,119861331779735),(931,576514084926357584),(932,25569525854),(933,28186771550),(934,4722929484503468711962),(935,1121529912375042229),(936,1414199008578387997),(939,9335169526511208620205),(940,1135039609598017705),(941,828762948831068275),(943,1053962173397336139),(944,6161789033051561779242),(946,5111766455643270713880112498745438),(949,138544975421531),(957,80273610948632),(958,824254950485901447),(960,13872496542763753201720),(961,1914089222441812010),(963,470969905499491962500187657180306317983750),(966,106390084321065885277839377),(967,73148498539327906527953046),(975,1085489020191482032),(976,136354006196424),(979,114852675792889122835497020),(992,316946806048821131826755395601),(993,981897975645864011),(995,819735405792378934),(996,38690238422652149052342320),(997,1058460275534053515),(998,927821796849270862),(999,108202698242195238399959087),(1000,963869287847886934),(1002,981883686357368922),(1004,80273610948704),(1006,9187573050424830656695),(1007,12618090910408166268950),(1009,284757342233196325944452268058),(1011,8634058125577939419334),(1013,9298244509318241714380),(1015,1950089428668399654),(1017,12618090910408166268998),(1019,1135006073687965820),(1020,136345952133148),(1022,623997044324487282614945054891),(1023,136904768684201),(1024,98967590600732),(1025,1117012560865607769),(1027,569517405582648583514662027398),(1028,9150634525731381903510),(1029,76171255913816586607739034),(1030,1080962878159519856),(1031,8486335539904828006570),(1036,3547439),(1038,13651108582384393183287),(1041,4612194984015730294826),(1058,38690238400127003888533533),(1059,9187573055923462799573),(1061,4612194984016132948048),(1063,487304456093550977346198510397108112375842),(1067,70730204160228680669446282),(1083,9298244509318241558704),(1086,14315123807345938333762),(1087,9298212975316300472413),(1110,132502963200105),(1117,1121529913448792245),(1121,1135043461781430389),(1137,95665095704625),(1138,103367400792108542938767439),(1139,196819561537603),(1140,196819561537571),(1141,1026942225639678146),(1142,29922832695026112912244742),(1143,1418659723963842574),(1144,100949106403997718168330257),(1145,100949253964441708053258310),(1146,9187573055923462774873),(1147,2941231),(1148,9187577536430191591591),(1149,1117019159009239136),(1150,136354877718617),(1151,136355548889177),(1152,3449209),(1153,136354006204625),(1154,1094503917638443206),(1155,118209245298823),(1156,13872496542763753201752),(1157,27717009502),(1158,132506721910957),(1159,576512432705716250),(1160,4722911482202540408888),(1161,23690477662),(1162,576514084926324816),(1163,3383611),(1164,7933036814229268979851),(1165,1080990361252012113),(1166,2028448957264014187371642338213922),(1167,3481959),(1168,108203104088588605979025455),(1169,113811198189643),(1170,4464634545523806421080),(1171,100615380738099),(1172,896344759698556164900737376272),(1173,579425459663898571157869510798),(1174,1026940026280878283),(1175,68916778559838786648817806),(1176,1666395090623021111),(1177,24764219486),(1178,68916594069877852527411339),(1179,11142297321521979711530),(1180,1080983764853334109),(1181,28723642462),(1182,12987016787982040104977),(1183,113811266068646),(1184,109416679050699346069438506),(1185,1360145914559586318),(1186,968374534997622918),(1187,16617094442534865912609816581914107919),(1188,5111781311528574055189792493912152),(1189,1711436585998581813),(1190,132506722082992),(1191,13577348635934796931113),(1192,118211527385238),(1193,72846267160992591470190726),(1194,101717040849042),(1195,1121528814205984944),(1196,136123914015001898205888760669593382567946),(1197,4612172460519766753309),(1198,136905506881717),(1199,819733752497750062),(1200,118210855911559),(1201,3514721),(1202,343044839891821080998115763326613854101598),(1203,3449143),(1204,2892123),(1205,2842939),(1206,3416379),(1207,7600842269375960531078),(1208,1134987379708313724),(1209,623996742129952822722942402616),(1210,981863339888590894),(1211,62266837853094002950226054),(1212,3481903),(1213,657604169670852686),(1214,138553095626845),(1215,78621524475950),(1216,1135040155125456912),(1217,1053910490579599466),(1218,121510666379468),(1219,8486321992267675230262),(1220,878300895263449260),(1221,16913219677),(1222,1040455770549117063),(1223,96768768532615),(1224,3449175),(1225,8486326530506415587462),(1226,2810191),(1227,2892119),(1228,3416445),(1229,9187577558973266985127),(1230,5111783787408652626005323712725159),(1231,1135006074023149614),(1232,113811266068650),(1233,7969961829225159319755),(1234,117112015798472),(1235,7932924192900087103622),(1236,96217603424395),(1237,14430003350),(1238,113811198787734),(1239,132503769120943),(1240,2580791),(1241,9150548901255449395292),(1242,111225898316026438285582384),(1243,104576031423286146071388186),(1244,3383631),(1245,14020628999432590827580),(1246,3416411),(1247,34760011924706101771681818),(1248,9298280537558256320614),(1249,4908912642396202648349303235002568),(1250,1135004421198839854),(1251,1139547611231748312),(1252,131957033476281),(1253,16644055165),(1254,16644055153),(1255,136351656714294),(1256,1630362445917470767),(1257,1035945575462789254),(1258,1040432130981970062),(1259,8929260079443331440723),(1260,15503745190),(1261,1053905541636317280),(1262,136354877939814),(1263,74962293209726508034556072),(1264,16443138194),(1265,16644964481),(1266,16711983288),(1267,132505715417264),(1268,1080983221473689742),(1269,238047623200794),(1270,1058466322915647630),(1271,16107872465),(1272,16913465473),(1273,136901480038566),(1274,11585118287070046167066),(1275,132503299317935),(1276,1116996073896149165),(1277,3039547),(1278,1117024664621293736),(1279,1049465169229701263),(1280,76171219020309195453202601),(1281,74962293182682366792278184),(1282,8486484158686758821927),(1283,14362288217),(1284,16643727447),(1285,1026942225639629000),(1286,4722911475605470642232),(1287,113812742193233),(1288,133055068405939),(1289,1135037413930401964),(1290,70428415436174596618125454),(1291,1040455773166624934),(1292,16926990841658739207225358),(1293,1085492316847087784),(1294,986394982230483078),(1295,16644751449),(1296,2028404384168011861222355525255174),(1297,3416435),(1298,9298212923638247186507),(1299,136345884762167),(1300,3039591),(1301,963883576465236046),(1302,2941243),(1303,1103483076057931942),(1304,14020628948305098670140),(1305,13651153631026661179442),(1306,4243021383170227748886),(1307,1040449723772100783),(1308,8634058125027579388042),(1309,62478827583202574600534104582635790352),(1310,1139547057851531384),(1311,70428415467721786926940354),(1312,4908853214019581296654833207853190),(1313,138554639843497),(1314,94909975115782904907497519),(1315,128649974718551),(1316,133048558100567),(1317,7969961814929763066010),(1318,564559297457987292910505312390),(1319,139100570378413),(1320,96768768655499),(1321,1089972277175812262),(1322,8486443636193032790150),(1323,10335928343),(1324,128104850071694),(1325,69823804979453883109982342),(1326,9298280541963685331113),(1327,127557711626329),(1328,1085497266394464432),(1329,12765583799854018740253),(1330,138554572284001),(1331,1080992019110232231),(1332,911162559004888579686309158929),(1333,13577366650333239574576),(1334,1121528814205788361),(1335,9150688575523980214422),(1336,4612231017210527318076),(1337,3481963),(1338,1080992560945946667),(1339,14020088508102268911676),(1340,103915594293390),(1341,96218677321870),(1342,9298280542513911234761),(1343,1414193508939915290),(1344,62264291905137418093068335),(1345,3416427),(1346,96768768688143),(1347,73148498413213370851410054),(1348,131953543487662),(1349,132503769112745),(1350,1425454),(1351,8671010164368804831382),(1352,9150670557827942441133),(1353,9335174029561080512725),(1354,133056410607751),(1355,4612231017210527285304),(1356,12765570287955625000989),(1357,2535581007851665260734022372622370),(1358,27506309415048039130251290),(1359,34156139337734042256015377),(1360,1396207697464320022),(1361,5030639293108779559533449582338231),(1362,101167351906355),(1363,13355960682703672369199),(1364,113810661916807),(1365,8412683685340961161351),(1366,109416272695371184661192732),(1367,1040449725315760270),(1368,114363102093451),(1369,118211594215559),(1370,8412710711340798935190),(1371,8412710711340798976150),(1372,114363102478511),(1373,1085485721589465289),(1374,2089335797133173826439968242941962),(1375,9298280542513307254996),(1376,74962293209726508034818248),(1377,968389382498336903),(1378,16624574910307145563291670),(1379,12618009843415447429145),(1380,8412692695292619317442),(1381,100616455241779),(1382,9187568539678377894089),(1383,139104395657389),(1384,1117005963795832910),(1385,136905573728361),(1386,9187564045974489211056),(1387,10334953487),(1388,11585537180661881208882),(1389,13208386729564038815782),(1390,119856834920583),(1391,1049448126799470726),(1392,119310837670039),(1393,981846847213936687),(1394,128106460790951),(1395,101167352160403),(1396,576514084926357592),(1397,4722789871818260496410),(1398,118761685827767),(1399,563003285842837578),(1400,38689869402194035402792989),(1401,132506990739625),(1402,13356005721448725102666),(1403,1121528813870252208),(1404,132505111232617),(1405,571997214079711165617330774162),(1406,581900735574752482063663251626),(1408,1040449725517127830),(1409,139100503318704),(1410,76472970630178407433207976),(1411,13208765036330985783399),(1412,1085494518957400233),(1413,1035925232752582790),(1414,9298244509318174679241),(1415,27918336094),(1416,4722929486155689426973),(1417,1135020364117319761),(1418,4722929496601989464156),(1419,129206509420683),(1420,1094493471136735379),(1421,113256207884316),(1422,130307832766602),(1423,4722789852024635015190),(1424,38690090763120168722120729),(1425,106394622638959825804574812),(1426,12617973809),(1427,133603012305043),(1428,1950088878576943126),(1429,69521204589670402503540930),(1430,1135043453861503065),(1431,8486331036855090659496),(1432,106390195001530327535157265),(1433,13208413754460270772294),(1434,950360688727310483),(1435,1067481766359851174),(1436,7708172398800220013494627191185437),(1437,103366375415984),(1438,70126220951341723301773506),(1439,576512433376804890),(1440,1121530463808970968),(1441,71032878368518053767520450),(1442,117269494126181939113377821),(1443,1135043453593067613),(1444,5111781311226231937892171847663784),(1445,11811659833),(1446,1040450275608510671),(1447,1121528814205984976),(1448,1612380482799722594),(1449,827009236169686802115452338255),(1450,136905573990583),(1451,1135020362305347662),(1452,41210956502043482504298925188365738134),(1453,1135039055009685597),(1454,828762948696940713),(1455,1040449725516931207),(1456,871584749913088787816892842076),(1457,100949106390483070995275783),(1458,1135024762163830873),(1459,833266548055834670),(1460,9298140868243635290200),(1461,4722929496601049923613),(1462,1139547610493157557),(1463,1044962122311327951),(1464,1139511873076887718),(1465,940873120095320660024565923891),(1466,73148498417721920294600872),(1467,599232499222449917039696265384),(1468,1666466560019808338),(1469,1089975026022015142),(1470,16175112368),(1471,15705333939),(1472,9298194954321929101383),(1473,8523413690482456576143),(1474,118761685434451),(1475,1085496718383251629),(1476,69521204589668203077222534),(1477,101167351849095),(1478,136904768684215),(1479,4828247463051697865716831886419456869456289802),(1480,75264635363083714307678375),(1481,118211594076231),(1482,1094475325906272403),(1483,127558852821031),(1484,1666456664415027250),(1485,1139547609419415733),(1486,69521130766643865874161798),(1487,118761684885575),(1488,8929206035155875692742),(1489,1085494518957662409),(1490,316950432973853928304224698428),(1491,121510666272969),(1493,6789212565475876470904),(1494,8412544060559849750675),(1495,75264635363083714307678358),(1496,132506990485680),(1497,9298280542513306984598),(1498,981896882577301642),(1499,7158129430351393734795),(1500,1121515068766748853),(1501,1135041812513890484),(1502,4722875442960160981071),(1503,916177787583101432530488442964),(1504,16242204843),(1505,106390195055573523063570461),(1506,1040450275608289415),(1508,1085495067505197165),(1509,76171514204269013099806900),(1510,9298276032309361516649),(1511,921139219441970303187357958226),(1512,132506721296433),(1513,1103500120501665942),(1514,127008090284167),(1515,118761685827719),(1516,119311374639304),(1517,136901815623856),(1518,1121523863249158325),(1519,8560329705972183711912),(1520,1089971726278901906),(1521,981838051322077200),(1522,8523364151436311453843),(1523,66196621597651586654519430),(1524,69521167673662056447795350),(1525,75264672216062556972400838),(1526,9187505488733838868674),(1527,1089999768255258822),(1528,70126220951343373106135234),(1529,1121530463808970936),(1530,7158165463547801387146),(1531,1139547610493149365),(1532,76171514204266814009647305),(1533,4722888963654916227154),(1534,1612416766616059942),(1535,7158160955548516860042),(1536,819750800968704143),(1537,911199133549168778855748345964),(1538,113257281749073),(1539,1121523865061089449),(1540,5111783787408652626005325860470984),(1541,828762948898177171),(1542,8892357580805304344770),(1543,14020102025498287898653),(1544,9187523484988258820246),(1545,1094493471136465043),(1546,4722875442960160981009),(1547,9150675058121249792105),(1548,1026919682966675598),(1549,8486529193589360418918),(1550,8966135552649935339698),(1551,8597223188074167853206),(1552,8892380097151891718286),(1553,72846377854976078946623630),(1554,1085463729074946190),(1555,1135044011470176425),(1556,120408737923126),(1557,8486322025257252274310),(1558,1053938531213361290),(1559,1089984367172526161),(1560,1085496716772638891),(1561,1116991675178483832),(1562,11142342353119804006414),(1563,11585118287072999104541),(1564,96218677100583),(1565,8671005660219421343883),(1566,932346290217803914),(1567,4722848419710041972774),(1568,1630433364417462314),(1569,878302542450212950),(1570,7969961822627082592394),(1571,1396179110161997846),(1572,14697857120),(1573,103372086783084842814472214),(1574,1080983221943541960),(1575,76171477202684573045760094),(1576,75264561477045271976665267),(1577,9150634513636217192623),(1578,8929273571555952459945),(1579,114912791191752),(1580,20771479616320842147974504603294384145),(1581,124806650757288),(1582,74962256293718160435437736),(1583,1053938531213467790),(1584,73148424630745625456378024),(1585,8412526040113757872262),(1586,9298249016208954138736),(1587,1117012562744901725),(1588,136901815558313),(1589,113643749955257346237980728),(1590,133056410607785),(1591,71333560125763489681858699),(1592,579420620639697219830476562470),(1593,1483636042545117609011666765823265931293469371392835895343),(1594,968375087236792467),(1595,1040432681274720431),(1596,114363102224523),(1597,76171514204269010885206196),(1598,9298280542513910964393),(1599,9298280542513306992820),(1600,9298280542513239851177),(1601,138554170359923),(1602,100615448510488),(1603,1053941280395296874),(1604,1040450275608486038),(1605,927840490828922958),(1606,569521333595312034896233693334),(1607,9335137989765790867635),(1608,76473745663680668939780263),(1609,38690090848697360352739384),(1610,69823878775441777262977166),(1611,9335174032306705080487),(1612,5132066197012304296405081641091241),(1613,1135039612953878697),(1614,1080994214576505000),(1615,1121528813870317751),(1616,1094493471136702614),(1617,9187582062569740214446),(1618,623997044361407791257462694068),(1619,7505115548279785466268318564147250),(1620,63143441566239147381290725659529494588),(1621,38690238436166247341867100),(1623,76171477315274563730022494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2253970 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98c54789131645 0x17944c5896501be 0x10ba189c2590626 0x2c345d983e1080e) (w 0x327c2768bf30bb2 0xcf431c45d9894a 0xb0431c49138586 0x244c1bd837700fa)) (q (w 0xcc45be82de9227 0x7441f3845103ca 0x50c03580a9016e 0xeac08e82630b66) (w 0x3408080d515ce 0xe042298913002a 0x24545748819063a 0x287c218864d0592))) (q (q (w 0x31b42f38a950076 0xee12c83130bb2 0x2a640c8239023d 0x2c8c00686d50446) (w 0x47e03581c90112 0x2c0463983b90445 0x193218ec3e918da 0x22400682230152)) (q (w 0x287408e806b063a 0x98c13289ab0286 0x2a540e4803b01be 0xee12c83130bce) (w 0x27845aa841316d1 0x31f45ba8b2f15ce 0x179401d82590392 0x5a457383388153)))) (q (q (q (w 0x37c13283e916ea 0x17940548a43189e 0x2a601d82590392 0xc4e58984651635) (w 0xc7619a80db1225 0xce657483131229 0x104c2af85e7063a 0x8ec5738b550ba6)) (q (w 0x290c5ba8239056a 0x1fe22d9c1c90902 0x2c8c489cb2d08ca 0x259648586c90672) (w 0xe043a389131229 0x16cc4b285e7063a 0x7245218b7515ce 0xee01d80a904b2))) (q (q (w 0x7bc2ab818d06a5 0x233c3b787b70546 0x1d432a40a991aa 0x11945ab87550f72) (w 0x29ac226425985d2 0x85a18ec19306f2 0x2843b8852903d6 0x29dc2fa84af045a)) (q (w 0xa642f98041052a 0x96418e81e5056a 0xba42b6824b0326 0x1d461a40a18c4e) (w 0x1ddc337887511b6 0x1c244cc80a90142 0x1b5436786cb1032 0x220a050c2e90922))))) (q (q (q (q (w 0x2a2116c7950836 0x2a6467876f072e 0x9663aa83970f71 0x30dc1518a771129) (w 0x1ee2226c25906a7 0xc741a9875503de 0xc76313844d0c4e 0x14940ba822b042d)) (q (w 0xea414b8295039a 0x7bc1cb85550aae 0x222446d8a6301f6 0x1ddc337889b0f7e) (w 0x2664054831d1182 0x206431386bb0e12 0x1b5436486cf0d96 0x262c2b6824b02c2))) (q (q (w 0xe041be82e88153 0x85e523888082c3 0x1b2c3848999063a 0x58424786d50d9e) (w 0x98c130811b0996 0x2d9452f85d50afe 0x1f744c580a90826 0x2a601d85e10bc6)) (q (w 0x178c62780df0601 0x37c6508262863b 0xc7419c8413143e 0x1752054c03b0152) (w 0x120405084130afe 0x2c4412c40a18392 0x305446d4353922a 0x11361a983a98eee)))) (q (q (q (w 0x16ce2428b6b04b1 0x19563bc841b0f55 0x16ce2d9874708ca 0x104c5b285d50b1e) (w 0xa940b446cf889a 0x9944cd85831586 0xec05086cf01be 0x2a40e484810436)) (q (w 0x287c22640a18bc2 0x236c0f78502854b 0x1d42367c7770cde 0xedc4018a6312d6) (w 0x104c3fc840d0742 0x9940a186cf06a6 0xec05082a501be 0x2a40e48481040a))) (q (q (w 0x314460f40a18bc2 0x37c13182651766 0x2b6420d87888153 0x46c13182050ea2) (w 0x189c4b1848f02c2 0xa8c2f987430e82 0x328c52984cb0caa 0x2d9452f85d50b1e)) (q (w 0x2840548b690826 0x2a64c581c90076 0x37c1318a8f12c9 0x2a44d985e50152) (w 0xad2054c5e51316 0x32942408a890472 0x10a4534875282c3 0x54447e88ff0e12)))))) (q (q (q (q (q (w 0x5844a481518c0a 0x28401d81c90152 0x31ec65185d28153 0x1d543e087b8876f) (w 0x1ddc3e088da8d9f 0x2d92367c6cf1622 0x132c1ee8beb0b66 0x163c6518a530b6e)) (q (w 0x136436784130baa 0x2a425281c9076e 0x11b21dbc0a10076 0x1ddc47088db072e) (w 0x47c5f3435386a6 0x103c0a182f50bce 0x37c13182651356 0x2cb43fc8a1f08ca))) (q (q (w 0x2a541db83530826 0x47e01d80a10152 0x1c245398a691251 0x27430288fd11fe) (w 0x2a408f81611292 0xee0e4803b0142 0xeaa050c3df12c9 0x2492054c63902c6)) (q (w 0xf9c16f411f8b22 0x25342b48585064e 0x171426c858f09a2 0x189c4808a450b8e) (w 0x11bc24686d50d9a 0x9a42f18b7d1316 0xa042188a1f0566 0x32ba0b0c5e10076)))) (q (q (q (w 0xa921a9c03b0502 0xd4a1dbc03b0502 0x256c3db43e781be 0x133460e443191aa) (w 0x2c641338411086a 0x313c4d3821d0776 0xf9c01d82810bc6 0x13362148b1088db)) (q (w 0x1dec36389710d8a 0x11b40b48267043a 0xec13f82810392 0xa2c3d4446d87ce) (w 0x21d22d9c7ad0f6e 0x303c46a889b0516 0x266436486ed0b66 0xb645ac428b8d96))) (q (q (w 0x2ec42b1839d0992 0x262c145851f0ace 0x171603e82348b67 0x16241ce82d90869) (w 0x147c13385671762 0xacc140828b0b66 0x167c2f1898b0bc2 0x178c5be800f0b8a)) (q (w 0xacc13f828104f6 0x11b400883e70076 0x240c20745b386a6 0x19242b5813d12a6) (w 0xa2c1d083b30a3e 0x262c40480c10b3e 0x1b540c989ea8c93 0x3cc28f848f0862))))) (q (q (q (q (w 0x19845be89df0702 0x9ec324807d0ad2 0x9fc40485e10566 0xf9c0e48993040a) (w 0xd4c2d985e31316 0xd4e01d828108da 0x1f546438c370f65 0x31ba218c00f0fee)) (q (w 0x4f4024866100aa 0xa2c313851f0862 0x178c4c5859f0daa 0x9ec2f083b7063a) (w 0xacc157827f0502 0xc761a9846d0076 0x1fe2218c5890181 0x3cc2268b2d0e9a))) (q (q (w 0xa94218807d0cc2 0xc740b48267040a 0x7241f3846d06a6 0xc7601d827f0502) (w 0x2c0b0858916bd 0xec13d80070186 0xc7406d816304ce 0x27242c584d28017)) (q (w 0xedc5e282fb16be 0xec0b182670016 0x412005c31d01b6 0x14041811d0bc6) (w 0x2f2414540c3800e 0x103c20883b31206 0x262c082859f12c2 0x30c16485e31012)))) (q (q (q (w 0x30e00380050bc2 0x1044015858904cd 0x178c0828961023a 0x36c00580c3054a) (w 0xacc18e8005000e 0x2e01d827f0502 0x2d1c1c08af90b8d 0x242c57489150e4a)) (q (w 0x237459c88988187 0x30a0b0c8e10f7a 0x9a414082b3143e 0x14c044428b8076) (w 0xec455a8b0108a2 0xee452642c985b2 0x474164843516b2 0x17942528341143a))) (q (q (w 0xb2606f89ab152a 0x1b2c4cc872902c1 0x1b5431386c90d76 0x1e5a18ec98b091e) (w 0x1fe440184291672 0x26640b0831d165a 0x1b2436586270d76 0xe0426c848f0daa)) (q (w 0x4c29c85670ac6 0x2982009c98b16fa 0x7b400785c50a72 0x179c0098be1024e) (w 0xa2c06f89ab0592 0x9ec13481c916fa 0xec159827f0502 0x282009c00b152a))))))) (q (q (q (q (q (q (w 0xa9406f85e5094a 0xec140800b0026 0x105c05a896e8143 0x10341f48a950c56) (w 0x1b242cf40b581be 0xe8454c82f50d76 0x1fe4401840d081e 0x2844c5844d0826)) (q (w 0xa0400982a501be 0x1a2c24140138076 0x25943718ab30e4e 0x9fc13d81c90682) (w 0x4c1458b7d01be 0xec15982810016 0x2c29c8c8c8017 0xa2c06f8b7d13be))) (q (q (w 0xacc13f827b0392 0x2e01d82810026 0x4c00581510899 0x4c2005c03b0502) (w 0x4e06a825b13b2 0xee3ba807510e5 0x310a050c07d0239 0x22bc60d41518022)) (q (w 0xa9623f83c08517 0x298a18ec47d11e5 0xb3c5a1435388ea 0xede13e8c108763) (w 0xb421e0c1371901 0x18344da42d189f2 0x105e23a878c87cf 0x277a218c05718f9)))) (q (q (q (w 0xb5c5fc446d96fa 0x11fe256852e85af 0x4a0cac4ad0329 0x4f4012401381b6) (w 0x134e3058602804b 0x1aca1c5c4770715 0x27944ce447788ea 0x14d609a85348a5f)) (q (w 0x3c2069c9e501a5 0x540a840f196fa 0x546305817e802b 0xb5a0bfc47d136d) (w 0x18243e442d7862e 0x11d623a84d2862f 0xdaa23ec47d0f0d 0xb544d244d3870e))) (q (q (w 0x36c06a81288b17 0x236465388c68b67 0x18ae1cb8a3a8c07 0x15441cb85210edd) (w 0x27bc3f346498aae 0x21543f988368d17 0x3c05446b38572 0x111c0168414801f)) (q (w 0x1d9c22d87548153 0x111e0dd8630882b 0x24e412c839717c5 0x2002366cae9122a) (w 0x1f543e885bf0dae 0x1eec55687b68d9f 0x225c55388928daf 0x1b5e36b845b1122))))) (q (q (q (q (w 0x31c41c2819300c5 0x2ba449c89150a06 0x50c0be8b750972 0x7940e48a8914a6) (w 0x7442e0803a80c7 0x50c40c890106fa 0x19343a584cb0236 0x2cbc13182610b1e)) (q (w 0x2ba42298c8f0c02 0x1b3c26c855b0abe 0x18c5678201003e 0x79450f81c90bbe) (w 0x2c2ee800b056a 0x1b362ef86cc80c7 0xe042b3851f0dad 0x2ba458789151506))) (q (q (w 0x177c2528b09143e 0x287c03186cd0562 0x177c36746d78016 0xaa450f86d70d9f) (w 0x18e00580630556 0x159a36bc5dd0015 0xe0436786e38a7a 0x9ec15986cd122a)) (q (w 0x2c36b806304fe 0x1a1c64c4063943e 0x1a1e02b8281026e 0x3e0a08bad001d) (w 0x2c03180570d99 0x50461f82168283 0x3c15582b503ca 0x27945298b750286)))) (q (q (q (w 0x2c03186870502 0x2a2459d41418392 0x17740a046878552 0x18c02b81c90d0e) (w 0x18e00585db0016 0x25da0a0c6cd0015 0x3405980b71602 0x25a45b046cf8446)) (q (w 0x177c401845b06a6 0x10341d0878f05ea 0x50420987f9081e 0x724005806301be) (w 0x31520a0c00b0bb6 0x1b5e404813704fe 0x1bb61318a1117d1 0x1ca62ed86d7003d))) (q (q (w 0x2c03180df0282 0x2c043d080b48e83 0x103a05ac0df0b8a 0x323c38581ed130a) (w 0x2b3c1328bad001e 0x31b42ef80df04c6 0x3e00f84b30bb6 0x1c2c20787a10821)) (q (w 0x3c13d86cf04ce 0x176c00f8a950366 0x2c0e481410e82 0x18c1f4801501be) (w 0x266c64b8b748283 0x5411180070d9e 0xa04132826307d2 0x176c02b868701be)))))) (q (q (q (q (q (w 0x18c00581c90282 0x5629088a28017 0x119c2e084e50be1 0x29c413a89011332) (w 0xa8c54b874b161e 0x22ac45380638b22 0x1e2c3eb88791412 0x2c3d7883f1152)) (q (w 0x31620a0c00b114a 0x155c2ce859b04ee 0x7b62e085c70aa2 0x189c61b85e31115) (w 0x17161f584678c9a 0x2c45587af0282 0x79448686dc8283 0x9a42e0837909b2))) (q (q (w 0x242c54b864d0e4a 0x22ac2c888a30326 0x1cb444545c78016 0x1ebc15185c70bca) (w 0x22ac453859110f2 0x21e450488a90016 0x228a0a0c1410016 0x17140a045c788ce)) (q (w 0x50600587af1156 0x1a244518525025d 0x9d413b85930bba 0x28342e0838f072a) (w 0x1f5c41f85510aae 0x1c243a58901113a 0x2e5c28142758c0a 0x177445184a50326)))) (q (q (q (w 0x238c13a84d911f6 0x22a43b481c9114a 0x2c4538a090f16 0x283449382968b83) (w 0x312c26c80fb0192 0x26442ef801f1116 0x64c326874b0c4e 0x1ebc2e085dd1146)) (q (w 0x50443c8a091152 0x5060a085db0016 0x228a0b0c5e502c1 0x176445245c18bba) (w 0xde410288e30902 0xa8c0c9864d04e2 0x22ac0a082810f5e 0x120600588a30392))) (q (q (w 0x1794445898b15e1 0x120400588a70f5e 0x1d82240c00b10f2 0xa044518a530326) (w 0x15c45288e30d0e 0x2c0e481410902 0x50428085c08283 0x1eba0a0c00b0902)) (q (w 0x228c00588ab08ce 0x176c00581410bc2 0x24cc1f341418282 0x2ce444544678a42) (w 0x171607d87be8903 0x17665068a971799 0x229c455898b14e1 0x14841f346cf9152))))) (q (q (q (q (w 0x252c254849a8e5b 0x126e29084a1129e 0x228a250c3890549 0x23ec506474184e2) (w 0x3ec448474d940e 0xa9c54647618f6a 0x1dee13f8141026e 0x1c1e1f387071211)) (q (w 0x1dd41c5839708e1 0x221c47088d911a6 0x1644383438b9152 0x229445188a10a42) (w 0x7943b288ab114e 0xe2a238c2b5143e 0x79423888a9168e 0x1c94315438b856a))) (q (q (w 0x9a4485891506e2 0x2a5c4534371943e 0x9a41b884719156 0x2d1c5744371943e) (w 0x287c1b887079152 0x1dec2528c5d0716 0x22521b8c141151a 0x245439284590c56)) (q (w 0x287c4858ae90752 0x229408f88a08717 0x287c1c588ab114e 0x282448a411f8bca) (w 0x221c46c8775072e 0x47e1b8811f1152 0x774159811b0ab9 0x57c27f851913aa)))) (q (q (q (w 0x5045468371023e 0x176460b411f8ef6 0x18c3d74371941a 0x22ac45388a50f16) (w 0x287c3b2883f0fae 0x18c4a488a880c7 0x57c5bd4063943e 0x50454680630717)) (q (w 0x2252031c11f055e 0x276403c411f8bca 0x30c23843a982be 0x11c4186888688e3) (w 0x77c0a18a1f0e4e 0x1a6c0dd853903ba 0x9a413d846d16fa 0x2a2c00c89af03fa))) (q (q (w 0x1caa186c14100c6 0x11cc2b384d706e6 0x2df434d81bb1782 0x7f413d81dd03c2) (w 0xc3400c89af02be 0xc3603181411516 0x229a238cb4908d9 0xce439b88ab0f4e)) (q (w 0x14540ef80871216 0xce628f81410032 0x22a44708b471749 0x70c238851f0672) (w 0x287c158829908da 0x18c18682af1486 0xabc0a080190716 0x1fc61d4063861a)))))))) (q (q (q (q (q (q (q (w 0xce61b88972861b 0x1c0c39288fb03d9 0x22ac45287690f16 0x2ba4485883f0fae) (w 0x18c50f85e31316 0x30543ba437183ca 0x287c1b888a911b2 0x57c2c3826086e3)) (q (w 0xacc0fc837118ba 0xdc60a080630032 0x1d341c5c91b1229 0x176650f8a0d09b6) (w 0x166c0d386fd15d1 0x231c40688a50b3a 0x17643f4885111b6 0x1c1c50f8a0d1222))) (q (q (w 0x2cec134827f143e 0x22aa2cec371056a 0xe5434442838506 0x212c0f8812f069a) (w 0x228c0f6827714ee 0x1c0c22687690f16 0x242c39286db0e6e 0x23a411882830b36)) (q (w 0x136c2ec892511ce 0x1b6c3a586e10532 0x7b650f890b0e4a 0x229439185e31129) (w 0xe2c450423191b6 0x9dc0f6870684ef 0x17842b68a1f0462 0x99a0f6c59d00c6)))) (q (q (q (w 0x9fc62e85870026 0x77452880790346 0xdc40f6815f13b2 0x18c0a080190bc2) (w 0x290c50184708027 0x1eba0f6c1fd135e 0x262c06188ab181e 0x7f44858737143e)) (q (w 0x9a413f846d0a3e 0x59a061c1fd03da 0x1b7423882318302 0x642f180c286e3) (w 0x18c00985e10282 0x16cc5ca87048187 0x276452881a30717 0x640fe815f03ba))) (q (q (w 0x4c2f081410186 0x7b400c401380c6 0x119c45140638bc2 0x229445088a91156) (w 0x2d4413040c38016 0xe5647188a483db 0x2294455829d1145 0xe54061429d914e)) (q (w 0x9c32540c38016 0x1a4a013cb330986 0x22a4455859111f6 0x2032226c8a7114a) (w 0x7941458c870e5a 0x62233c1f503f2 0x5f45ba40c38186 0xf5c233459b94a6))))) (q (q (q (q (w 0x7e40e4899f101a 0x23f413b43d783ea 0xf9c324801484ef 0x242c381827709b6) (w 0x23345e68ada84ef 0x50c13b88df11aa 0x86430180df17c2 0xf5c0f28013040a)) (q (w 0x1d2c3708b0f1446 0xf5e06f826284ef 0x9de00980c304ee 0x179c34c84370659) (w 0x63c0cb84df0c8e 0x29cc2a8850b071e 0x16e411388230e06 0x242c0518521062e))) (q (q (w 0x234c6198775092e 0x22f447088d91196 0x7d413b88dd0fe2 0x30e06181e503f2) (w 0x97405b8b930989 0x8e452982230286 0x1b8426d83d704ef 0x50c427432d8e96)) (q (w 0x82c5fd82610796 0x149c2948497040a 0x233c3018a710be2 0x235c3f4885118ca) (w 0x288c3708ca9065a 0x242c587874b0e6e 0x9dc0f6432d8532 0x2f3424b874b0dc2)))) (q (q (q (w 0x237c46d88d5119a 0x137c26e891c83db 0x63c5bd81430986 0x14342cc85970692) (w 0x247c53985f10bea 0x28c29084970e6e 0x236446588d31216 0x23743f88859117a)) (q (w 0xad414c81ed065a 0xacc061c0c30026 0x1e5c214844c83db 0x1c942e183390b22) (w 0xb8457642779216 0x235424b8b33065b 0x4c26d827711be 0xce4209874b0dc2))) (q (q (w 0x23f447f80c304d2 0x9de06182690672 0xd241ea85991239 0x1ef41518c0f0be2) (w 0x21643f884df09ba 0x69c24b8521117a 0x28c539890b0e6e 0xce41a784c28673)) (q (w 0x247c539850d0312 0x30cc0518521092e 0x236446588d3013a 0x7b413b88dd11c2) (w 0x276061827b04fe 0x178c14c898b14ed 0x14841f381e5056a 0x7b610d83d68187)))))) (q (q (q (q (q (w 0x23044558b2d0505 0x136c3a586e111ce 0x133445142778ada 0x9dc06187b70f26) (w 0x27448587030e6e 0x126c15083788187 0x7b414542778326 0x15b40f282770032)) (q (w 0x116445041ed8fc2 0xa6453b85e31122 0x29cc39b81ed056a 0x28c326890b0e12) (w 0x4c06188cd118a 0x178c44840c3813a 0x2c420f6cc0f08ba 0x1ee446d88a511fe))) (q (q (w 0x1fe43d740c38186 0x14844c58c0f04ef 0x242c64987370bc6 0xa0e0618269013a) (w 0x1e4c64984291145 0xa0e06182690506 0xa0c6498b2d1155 0x1ed2061c0c304d2)) (q (w 0x1484485873703da 0x27406188cd118a 0x3ec2838b3e8187 0xa8c2f1889508ba) (w 0x242c39b88cf11b6 0x30c3dc8b0f137a 0x178c63340c3813a 0x242c39b87bd181e)))) (q (q (q (w 0x238446c88d30a42 0x1d9a04ec09d0186 0xe5c151898108ea 0x12043d740c384b2) (w 0x30c24741ed914e 0x2742f2898b03da 0x1cdc364864d0c4e 0x30e58789bd1216)) (q (w 0x47a0f6ca890b35 0xa8c3dc8a7108ba 0x27406188d70f72 0x2cc2061c09d0bc2) (w 0x17943bb88ab1316 0x30c46d890b0d92 0x4dc15340c3813a 0x189c0b0809c823f))) (q (q (w 0x26f448587370c9a 0x2742f080c3161e 0xf7c0c082f2813b 0xa72061cb6f142e) (w 0x22ac3d782a30e92 0xa8c36741618016 0x1794141c8ab0f5e 0x58600c800b02c2)) (q (w 0x14640ee82b3146d 0xa2e0af8c5d094a 0x274636801302c2 0xa762e387ae82c3) (w 0x228c5408aa30601 0x37c1ca88a5113e 0x58400c800b0bc2 0x2c4558013013a))))) (q (q (q (q (w 0x7e427f42a78032 0x276413080790b0e 0x38413342f382be 0xacc62e8a510b0e) (w 0xa9c0af82f304fe 0x58604e801302c2 0x1e2153ca811145 0x382180c27f03f2)) (q (w 0xbcc13382b314a2 0x2c45440e18b0e 0xce60b082f39026 0x58442d83010515) (w 0x38404e83390026 0xce40af830109fe 0x4c04e816110b6 0x3862098b84813b))) (q (q (w 0x58640a800b1155 0x144407983a10259 0x125c0c989f517f6 0x2c3c541864d0c4e) (w 0xa0c53884530976 0x229c3d785910546 0x6400581611142 0x2a943a0412d85e6)) (q (w 0x31b416485e504f6 0x4c06f809d025a 0x1b3c00c800b113e 0x2c0b087af0546) (w 0xa740b0412d8032 0x1d620b0c0190016 0x582141c13704fe 0x2c72096c12d0bc2)))) (q (q (q (w 0x21c0ef80550a2a 0x25344a8839d135a 0x7f406f86d70ad2 0x4b40fe828308da) (w 0x47a0b0c013013a 0x2f4c2c6428b84fe 0x15a44a882df0766 0x96c12b89ab1012)) (q (w 0x9fc548853f166e 0x1784031870106e2 0x2df40e4801302c2 0x18e04e812d03fa) (w 0x2f920b0c0df0681 0xe2c0b042578776 0x1e413d869b0336 0x7744ec8a510602))) (q (q (w 0x7f45be806302be 0x4e009809d025a 0x2cca031c2b303d9 0x148c1858423128e) (w 0x125c4a1855707a6 0x1da447d83e71926 0x22a444e878b1146 0xe5445288a71142)) (q (w 0x206437087090032 0x9a4326874b0c0a 0x5041f4800b056a 0x2b6a031c0630032) (w 0x229c45088a311f6 0x50c3708079914a 0x18c1578b7b0e96 0x4c2ee80190016))))))) (q (q (q (q (q (q (w 0x2765ae8b2e80c7 0x18e00985db00c5 0x2cec47d81e504e9 0x22a43c587690552) (w 0x1b3415b88a5114e 0xa2c0098a4f143e 0x624148412d80c6 0x176c09641618532)) (q (w 0x1d34454412d8026 0x9a400986cd114a 0x293a096c12d143e 0x228415b8c9304d2) (w 0x125c2c9802683db 0x16fc64384db1212 0x212448e402786be 0x305c2ca85930fc2))) (q (q (w 0x28344888c9309ce 0x9c0d38a4f04d2 0x24541a683850722 0x240436d81ed15d2) (w 0x1dd2013c74b0dc2 0x24ec4b188a9127a 0x9940a1807883db 0x4b400980df0d9a)) (q (w 0x9c13d874b0dc2 0x18c1f4828b03da 0x2292013c013025a 0x4c2ee80270d9a) (w 0x1e4a013c0130bb6 0x37c2078797160e 0x1b84214841309b6 0x177401388fd0e96)))) (q (q (q (w 0x1302031c013025a 0x125c3a586e1065a 0x228445188fb114e 0x1774013841300c6) (w 0xb2a031c013025a 0x2f3c3a3871d08c6 0xe841cb8421084e 0x10343ba87bd0f32)) (q (w 0x22f442c841301be 0x200a03ccb0f1446 0x125c03c41ed8bbe 0x232c46e88d31152) (w 0x4b42ee85e900c6 0x5fa031c0270026 0x3ec22d847912d2 0x4c2ed806280f3))) (q (q (w 0x1ca2013c02711fe 0x9c009814101be 0xa2c34d40638032 0x1d5c5be8b030bb6) (w 0x4c013806303fa 0x1da403a8942804f 0x21943268819072a 0x6400584a50186)) (q (w 0x2c0a085c10bb6 0x4c01385dd0032 0x12941458c5c80c7 0x9c2ee80630bb6) (w 0x15c448740638026 0x1f0c07d85c30886 0x3c05a87af04d2 0x7c27784b309b2))))) (q (q (q (q (w 0x1b042e081930282 0x24042ef888b1276 0x22a42ed88a70e96 0x9c03180190016) (w 0x162c21a400f8026 0xbf406c8267016e 0x1b8c016813106e6 0x276426b8a5103c2)) (q (w 0x7f40af8b030d36 0x129425984ef001e 0x18c2ed801f18da 0x3e00980270bba) (w 0x31d2009c05903bd 0xe1418e4027843a 0x2d639f873280c7 0x110421f83cd065d))) (q (q (w 0x3662ef88988187 0x26b2096c5df11c1 0x176c067414181aa 0xf645c440cf8b1a) (w 0x1a212dc3c305aa 0xe9c08940698732 0x96e12d80c08227 0xb4c16d83591581)) (q (w 0x2ffa133c7e706ee 0x2dc59a42758236 0xa7628f846c816f 0x1d9a164cc0d06ed) (w 0x33c63a42db89d2 0xbce2ee86fe819f 0x2a217ec4a509ad 0x40c05040a9800e)))) (q (q (q (w 0x2d604380b4865b 0x102a029c05306f9 0x68a19cc2c50582 0xbfa1a0c37b0a36) (w 0x1f43e54349862a 0xdc64fd8a7e86b3 0xe2e08d85851601 0xe21c7c0d71825)) (q (w 0xe607680ef017e 0x297205fc2f717ad 0xca427684d102fa 0xe460a1821281df) (w 0xdfa104c2091441 0x214c16f43c38686 0x171444d43cb916e 0xb4014840e87ab))) (q (q (w 0xf7e046893a87af 0x23407d82a30b79 0x29da211c32507cf 0x1cdc287817f051a) (w 0x24ec4858a730d82 0x23429086090146 0x10d60c98422851b 0x21d4589817b0eed)) (q (w 0x196c0e9417b811a 0x1e7a226c08d029a 0x13e4603435b86b6 0xa36192828c88cf) (w 0x1d1a23ac3db0c45 0x544524479811a 0x218c1c28894802b 0x126e0468ae88903)))))) (q (q (q (q (q (w 0x234445880315d1 0x4e42598bde8977 0xb4c5d344cd8962 0x2194307887289b7) (w 0xadc3078c3289bf 0x1bfc30788a289d3 0x6604680190326 0x145644c860f1115)) (q (w 0x2264445860f0975 0x1236046848c8977 0x21d228dc08d0cb5 0x22aa293c8650c16) (w 0x5344154529802a 0x138c455453f918e 0x23457544e394ca 0x60e0c1816c8b0b))) (q (q (w 0x234192867b0879 0x164e3a282628b0f 0x12421fdc08d07f5 0x23449e4491811a) (w 0x110604684408b2b 0x10f221fc08d087d 0x234247443d811a 0x122e046848a891f)) (q (w 0xffa244c08d0911 0x23420043ff811a 0xff604683fc8803 0xdaa221c08d0885) (w 0x2341b6436b811a 0xd9e046836686db 0x2a5a1b7c08d06dd 0x23458f4597811a)))) (q (q (q (w 0x16760468b208b37 0x24422d9c08d1215 0x23432645bf811a 0x1716046874a8b83) (w 0x18122e3c08d161d 0x23417645d9811a 0x180e046890e85db 0x2112302c08d1671)) (q (w 0x2345b14623811a 0x191e0468b528c57 0x2a7a324c08d12b5 0x234175464b811a) (w 0x1936046891485d7 0x1cd21fac08d07e9 0x23454c465b811a 0x1a4e046884a8cf7))) (q (q (w 0x187a34cc08d17f5 0x23458a461f811a 0x1b3e0468a708d9b 0x16f2339c08d0ce5) (w 0x2342dc45bd811a 0x28e04680a28b73 0x141a36bc08d1045 0x2341384507811a)) (q (w 0xc5e046831684e3 0x6c22fec08d0bf9 0x23428141b1811a 0x72e04681ca8a07) (w 0x2c8a37ec08d167d 0x2343904707811a 0x2e046800a8e43 0x32aa393c08d1925))))) (q (q (q (q (w 0x2342694729811a 0x1cb60468bc289a7 0x28322cfc08d0b3d 0x2345884735811a) (w 0x3e046800e8e83 0x30a3a2c08d1779 0xa43be408d811a 0x1d1e36083de8187)) (q (w 0x182c46b805711bd 0x77c54647498c22 0x1ffa3a5c06b00ea 0xa145dc474d89f2) (w 0xa1c5e5874c8eb3 0x1d9602b813709f2 0xffa3bdcb290dcd 0x18941fe477d8d6e))) (q (q (w 0x1e1e10d8baa8c4b 0xf9a2c9c5930b19 0x64c49b43e788ba 0xd1e0a683468f1b) (w 0x16f21f3c19307cd 0xa8c3da478f81f6 0x1e865bb8b2e8f3f 0x27423d3c02b02d5)) (q (w 0x25b454182910bd6 0x125c0c989430cae 0x2cbc11d8b748bd7 0x1eae1408c9f16aa) (w 0x1a6a3e0c96b0cf5 0x77a3e4c287050a 0x2a23e5c1dd13fe 0x109c34640a98052)))) (q (q (q (w 0x18b41b647dd8842 0x119c3d5462d83a2 0x9f451785d488cf 0x6ce0d984fa8f57) (w 0x1f8613e8a2f17e5 0x6fe5a781bf15ed 0x3a400c53912ad 0x1ec6124809971a)) (q (w 0x20564cc85c69027 0x180a411c00d176d 0x1d2446e48458326 0x1fc09547498c1e) (w 0x1cee39d836a8257 0x16a425c85706fd 0x2392034c37b00d2 0x2e2427c2a5132a))) (q (q (w 0xe9c2c24857818e 0x232e1d384429103 0x2e721b8c3710351 0x6840d1800500fe) (w 0xb7c5a783b080ff 0xa5a1d8ca6d181a 0x3ec54e48e1840a 0x84432148e5874e)) (q (w 0x13b41634643829a 0x135c170836e91cf 0x1896108862491e7 0xdc247dc5dd05f9) (w 0x1d430f490181f6 0x20e619c88388c3f 0x15a21dec9c30779 0xc7c1b7490989ee))))))))) (q (q (q (q (q (q (q (q (w 0x243e059811c9217 0x3400380891326 0x1cc4546408981aa 0x282488c26908d2) (w 0x245609989139562 0xf0a48ec0070c29 0xf0e34b8033000a 0x249600380db17c1)) (q (w 0x133a493c41b0c99 0x1762494cb3d0622 0x1adc20049338e12 0x17c640a85f09277) (w 0x77219bc3370b8d 0x2f72264c55f0992 0xa1445d423d847a 0x22ee53985d8902b))) (q (q (w 0x17c629086090be1 0x1e9e0ef87a703b9 0x110249ec397091d 0x1c2c0f0494788b6) (w 0xf7a4a4c0871472 0x3034012494b8d4a 0x253e22c8478929b 0x11e23f7c7ef0b81)) (q (w 0x251a4a9c60b08ca 0x1df41ef494781f6 0x1644366477d85ca 0x256e5c2843e8d9b) (w 0x14424b0c34b0329 0x157c00948bb9176 0x37c48c8b6f155e 0x14f4236401380f6)))) (q (q (q (w 0x844301446d826a 0x1d4c13987748c07 0x2ac402a8a1492cb 0x1fc0e2496b810e) (w 0x144b58661061a 0x4dc043827d187a 0x1684610407f8276 0x716043800518f2)) (q (w 0x16840f0855f0681 0xd02186c1c5010e 0x113c5da4341810e 0x7845728aa906fe) (w 0xc341a083990abe 0x1cba0e2c087038a 0x7140f18a1515ca 0x4dc04384ed00fe))) (q (q (w 0x38c4d641c58276 0xc6c27d430d80aa 0x32942e981370683 0x1cbe0c98502889f) (w 0x44c430496b91a2 0x218c438886d10d6 0x25be4ed88a090d7 0x1d4a4b9c41b0e81)) (q (w 0xd5c44947538836 0x22924c0c89706af 0xe9c4c04985845a 0x301445249818aee) (w 0x101c4e9499385d2 0x2656307800a880f 0x2d9a4cec1fd16f9 0x9ec15b8c33132a))))) (q (q (q (q (w 0x11dc44a499584fe 0x267e13888a288ef 0x60e0be818314a5 0x10e24cfc00b133d) (w 0x26963b488a300ea 0x22ac43284350f5d 0x10d64c5888b1146 0x137e26f80570a4d)) (q (w 0x2fca1c4c38906d9 0x1d3a4d3c27d0b52 0x9f410d85a90b26 0x14239873c8b27) (w 0x214a39ec15f0e56 0x279c217474f91ce 0x26ae5f986eb07c2 0x26ce20d80d107fd))) (q (q (w 0x174c17c83e1125d 0x21c39f807f1012 0xa0461e800513ca 0x15fc06942f9801e) (w 0x55411d8bab149e 0x9941318baf0aba 0x24be00782810b76 0x26d612e811b03b5)) (q (w 0x27cc5c8858f0be1 0x6e42f0886d136a 0xad465288750532 0x4ec0fa8a4f0752) (w 0x21bc497800f0502 0x21944b987a8936b 0x21d406f88610f0a 0x5545c88c8b0b5a)))) (q (q (q (w 0x26d4497800f0502 0x2f0408d89d490c3 0x174c18d84fb09ae 0x1e1c3d5823b15c2) (w 0x27942dd81f90cc6 0x27cc05788350502 0x176c1564973801e 0x25cc15a827916f6)) (q (w 0x3c14089b510c2 0x5540b34861925e 0x6e44d049738d36 0x1c042c98973136b) (w 0xea44f285e10bc6 0x26de0078281056a 0x2e442fc82451949 0xea415a89b716f6))) (q (q (w 0xbe24dbc00f0502 0xa040af8ca501be 0x313463c42f9801e 0x27a401882f50252) (w 0xa4095412983c6 0x113c18d89d90252 0x2bc3d5823b0ba6 0xa0417c89f314a6)) (q (w 0x21c0944029801e 0xc6c27d89d90253 0x294c05787ab17ee 0x4ae007828113e6) (w 0x2e440eb85ad1831 0xa044f280290256 0x3062014c1f9001e 0x27cc5c881d70b52)))))) (q (q (q (q (q (w 0x7e40fa80290f0e 0x16ec4978861136e 0xa6007828113ca 0x4ae16082c306fd) (w 0xb061bf835506f9 0x2d542e984cb13d1 0x10ba161c00f0502 0xf844f48c9505e2)) (q (w 0xdf4160839e85e3 0xbc440484f30996 0xa044f2809d0586 0x155a17cc25d001e) (w 0x16cc38188a511c6 0x1364265837d0702 0xe7e546800b1012 0x27941cf82f10585))) (q (q (w 0xab2178c00f0502 0x2cbc4cd81350bf2 0xa0417c82b505e2 0xb0a178c25d001e) (w 0x4dc0b4800f1946 0x5a608d802f05e2 0x1c3c3a18a311805 0x22ac29482a306f2)) (q (w 0x229445181930f5e 0x2f6c0f2800b0502 0x2a2452985e10bb6 0x5a4007828117b6) (w 0x17844cf42c3951a 0xa04161829916f6 0x5a400789f3040a 0x3ec3394169951a)))) (q (q (q (w 0x1794455888b0546 0x222a161c7af0bba 0xa5c15180fb1892 0x73432b896d0522) (w 0x1ebc16188a30326 0x50c39742c38016 0x50c47182c285e3 0x5a4131820504ca)) (q (w 0x2c452800f0502 0x17845294169951a 0x5a400588648587 0x312014c029151a) (w 0x2e6c12483e3014a 0x266a052c5ad0552 0x5f40ad82b50bf2 0x9fc09b8b7104fe))) (q (q (w 0x56c271802882b7 0x9fc2ed811e82b7 0xa40ad89e2823f 0x5a617089be82b7) (w 0x13ea17cc9e30051 0x2e4418d8c0b0252 0x16b45fb8b9b175e 0x220a094c2810d0e)) (q (w 0x8141d3826301be 0x26f407d829706a6 0x73432b87b912da 0x2f6c54681e514ea) (w 0x294c1558a4f0286 0x235c4528129101a 0x17742ef85db112a 0x21bc27188530502))))) (q (q (q (q (w 0xde617c815b0052 0x282c1bb884111d5 0x23821bbc5c90c02 0x195c07d826312da) (w 0xb040e687af0236 0x228c44582df0326 0x2a3414089e51082 0xddc5aa85ab0286)) (q (w 0x294c2ef89e50996 0x129438c82810d0e 0x2f6c0f285dd0bb6 0x2dbc2d5842e86ef) (w 0x32741bb85d3171a 0x1c6463182ab17b6 0x294c5ba84a502c6 0x1a1c4f285dd0bb6))) (q (q (w 0xbe40ad88650502 0x58e01483790c22 0xc6c57084a506e9 0x2e6c5d78b910bb6) (w 0x293c64585ad17ee 0x4a452943758502 0x176c140815f13b2 0x4a40bb8c608253)) (q (w 0x177452783750bb6 0xa044f2815b02c6 0xc6c533412985f2 0x86c4ae881513e6) (w 0xa409484e282b7 0x46c203837c8053 0x86c5ed855f124a 0x2d545f9812984f2)))) (q (q (q (w 0x2bc4f085d309ee 0xa414089f304ca 0x222c1f387ae82c7 0x16f213cc60b1146) (w 0x9e4337889b07aa 0x36c06f8615063e 0xad414c898b0236 0x294c0ff85e10bc6)) (q (w 0x27845f981631756 0xa044f98265015e 0x58e4f880290b76 0x267a13cc0df10f1) (w 0x7fc2f08bdb0532 0x8142dd8bab0446 0x4a400780af0502 0x2fcc5aa85d309ee))) (q (q (w 0x27cc13280af13c2 0xa40b1800f0502 0x2fcc2af83348253 0x86410d823b076e) (w 0x10ba0b1c28104ba 0x46c06f835907e2 0xa044f28c0d0c72 0x327c5f985af01aa)) (q (w 0x98c04e802f0e9e 0x356140854702c6 0x8e41228bf3165d 0x35614080d517b6) (w 0x2cbc01781bd18c5 0xe641e1416384c6 0x159c5c585e10bc6 0x6f40e186970f42))))))) (q (q (q (q (q (q (w 0x2f6c0b18bab121a 0x86614089e50b76 0x279410c81ff0011 0x3a06ac0d50502) (w 0x4a406a821993e2 0xa41418029151a 0x1da4307877481ab 0x88e02b82f28253)) (q (w 0x46c385855f06f9 0x15c1318261003e 0x3ec06c4283856a 0x25b41418205052e) (w 0xad40f281cf0cae 0x221a141c057147a 0x99406480df08f6 0xdec170870b063e))) (q (q (w 0x22642af845b06fa 0xa0c03585df003e 0x1d243078a3d056a 0xa0e02b800f0bb6) (w 0xbce09b8c55003d 0x183c3de82230506 0x265400785db151a 0x176c179422380ae)) (q (w 0x97c4bd42838052 0x1ad4625425f8236 0x287c18f833d0a22 0x32408b80df00d2) (w 0x97c605813304ca 0x2b72034c8411616 0x4ce04180db0bbe 0x228c453896f00d1)))) (q (q (q (w 0x21e450f88e480d3 0xdec17082f5063e 0x222c4bd855f06fa 0x1a42ef8ae7003e) (w 0xa0c15b8b030266 0x68411188a70f5e 0x177400c85db132a 0xa406a8057001e)) (q (w 0x1ae41918b8e80d3 0x32417087f311ca 0x4741bf8879143e 0x12c02686610267) (w 0x20fc3eb889d007a 0x2abc099404b8f16 0x12c0e3805900aa 0x1ebc3c5888b0ed2))) (q (q (w 0x1f5c41f88a71146 0x4ec024803d113a 0x5a201ec135027a 0x2abc1bf8887143e) (w 0x13402c81c68097 0x226407d845b0096 0xf430787490f7a 0x177c1cc80670092)) (q (w 0x11b415586e304d2 0x4f456781ff0a7a 0x176c034813b026a 0x3542ee8057001e) (w 0x137c005403d8052 0xa4546803d10ca 0x12608d8262807b 0xa4c0c4820503be))))) (q (q (q (q (w 0x109c046404b852a 0x1cb40a8805d00c2 0x1b044b18737022a 0x12c33c89170c82) (w 0x1d8c3c287a90cfa 0x1794431845910ce 0x21d414088650a02 0x3c5ed829900ae)) (q (w 0x28aa025c1fd09be 0x1d0450e84131496 0x57443a88350bce 0x2fd40dc8812809b) (w 0x178c2c98b270d36 0x1c042a287a9009a 0x219441a8b7d0096 0xa041d48bdb00ae))) (q (q (w 0x137c007803d03fa 0x13e4078404b8052 0xa0402b804b026a 0xf40fe84df001e) (w 0x782025c8350052 0x1b8c0af84a51706 0x27c42ed846d0bba 0xa0413f800f0d36)) (q (w 0x1360fe8b7d04f6 0x8f202aca4f1609 0x1341d489af00fe 0x1a6a02ec21903fa) (w 0x2df402a805d136a 0x1760fe804d135e 0x4d40aa82c312e5 0x1345be805d026e)))) (q (q (q (w 0xa401e804b03fa 0xf620c848c8053 0x208a025c4b5088d 0x664409404d8022) (w 0x186308893c80bb 0x3112033c2811329 0x117421140698672 0x23619c8b2a80ff)) (q (w 0x28fa06ac2c717e1 0xb1c49441158672 0x54630487288267 0x30220b4c60b0e81) (w 0xa1405241a187b6 0x71e21887a0814b 0x1b32111c60d0e4d 0x9f40bb425f8c0e))) (q (q (w 0x9f6308874482ef 0x3c20e3c281038d 0x3254034427f89da 0x285c23982f5000a) (w 0x1604205406994b6 0x143c37781d28507 0xbd607d87ae858f 0x1d407d868f039d)) (q (w 0x7943b487af0f16 0x222c014827b1606 0xbcc15b427b951a 0x1b8a179c5db159e) (w 0x18042da82b30b16 0xbcc03382af0a7a 0x176c453801904f6 0x3c30785dd13c6)))))) (q (q (q (q (q (w 0xa41b282190bbe 0x294413a8a6e80cf 0x14f40af873d0c02 0x25cc15782f98eae) (w 0xa2c0fe8b0300aa 0x227c42084a500ce 0x176c4f1860f0bba 0xa41b2800f0432)) (q (w 0x7f41ad8a6080ab 0x3c4f1802906ca 0xe72033c2190bf6 0xacc371835b1762) (w 0x6413d82f3056e 0x17ec2ff8a8b00ce 0xd9445488a700aa 0x17742ef85db0052))) (q (q (w 0x6610c800f13c6 0x1a7c4de89470f79 0x183c269877480ab 0x15401d827b864a) (w 0xee192860f06ca 0x28f458182f90d35 0x2a3414581fd00ce 0x22644c1885b0076)) (q (w 0x129425980190c1e 0x272c4f185dd003e 0x8642ed85df139a 0x3e0148365001e) (w 0x6644587c30f1d 0x1560f289431389 0x1102033c51f0aa5 0x184445542198e76)))) (q (q (q (w 0x5b45ba42f38c12 0xbcc1558a4f056a 0x3c140813b026a 0xa040c142f98972) (w 0xffa0c1c137001e 0x294c064864f0826 0xcd6007828104ca 0x74219cc177056d)) (q (w 0x50c0aa8a8d11c6 0x1a8440c8991066a 0xd9460282a50d4e 0xce409b802905ca) (w 0xbcc00786110972 0xa045b842f985f2 0xd946024335801e 0x13d43618c6c86eb))) (q (q (w 0xa0415b88a106ef 0xa041bb4379801e 0x18441bc4377801e 0x2eac004826086f3) (w 0x3c14085bb06a2 0x2b8410d88fa84c3 0x1a1c5d78b9118ee 0x4dc2d68b9b02ee)) (q (w 0xa04014836506f2 0xddc0c14379801e 0xbe41bc82f28307 0x228c2ef87c285e7) (w 0xd9460285dd06d6 0x197435286110052 0x176c529814303a2 0x293c15a8a8d03ca))))) (q (q (q (q (w 0xa04179813b0556 0x182430888ab001e 0x1bb454a8a4085e7 0xd9409d8a4f0bb6) (w 0xa0406f82630052 0x57c19c42f9801e 0x21040be82f90406 0x3c14080df04ca)) (q (w 0x32440448a8682fb 0x2eac1bb815902aa 0x5f45ed8b030556 0xd9406f826304ca) (w 0x3c14085bb0052 0x22630884e310f2 0x1d43b4415985e6 0xa040148a4f151a))) (q (q (w 0x2f0426b417d801e 0xbce08f82608407 0x176c5e080db0e55 0xce40af855d13aa) (w 0x1da403a8805023e 0xa41b288ab02fa 0xfa4035800f0502 0x56430486110112)) (q (w 0x176c10189d48113 0x5dc5c88baf15c2 0x47c40685ad1736 0xd9403a8a8d149e) (w 0x1ac00782810052 0x293c17940db8ee2 0x86208fc00f0502 0x24e407d832505d2)))) (q (q (q (w 0x17742ef8983112a 0x16ec0148365114a 0x22406d85e9001e 0x2243dc40db89c6) (w 0x2b8417e408981b6 0x4dc5cd81770436 0x9944f9802906ca 0x30b206dc00f0502)) (q (w 0x30e06184d70a32 0x5dc1308a4f16e9 0x3c140816d0306 0x9842ee80da82b3) (w 0xf9206dca4f02be 0x25e40b6c76911c6 0x50c45285d902fb 0x22454683350016))) (q (q (w 0x2c0c08f80291606 0x3c14080da823f 0x36e08f81590306 0xbc445141598d0e) (w 0x2c0ac85dd066a 0x79404480db151a 0x5f405140db823e 0x22ac45280290286)) (q (w 0x22406d8a8d0016 0x210400782810756 0x28e0448a8d0016 0x18d45c580310185) (w 0x57c63b855d13b2 0x1eaa018c00f0502 0x263c60c89e1089e 0x36c2dd83510bc2)))))))) (q (q (q (q (q (q (w 0x99405780a30062 0x3c1408b8b13e6 0x1eac1a085d28187 0xa04652828b0476) (w 0x27cc051803101b6 0x19c45ed411f801e 0x2e2c061862902b3 0x56c14085bb06a2)) (q (w 0x3c0518031023e 0x5660ac800e8187 0x5620bec1f51311 0x178431c817d0236) (w 0x2bc08f815b0186 0x3c14089f304ca 0x122061c0a30062 0x2f6c122852f0afe))) (q (q (w 0x30c4cd80db03ae 0x3c05180310502 0x47e29086488093 0x9840fa8a7917b5) (w 0x30c0aa800f02b6 0x12602480a30062 0x148432584130341 0x1ab43698017059a)) (q (w 0x2b9c09387d912e2 0x9142d782b503ca 0x266c06d80490a5e 0x57400780310502) (w 0x9d200bc0a30186 0x249c64240499082 0x98c02482e90176 0x30c00b85e101a6)))) (q (q (q (w 0xa41b280a30062 0x36c044800f0502 0xc61748478802f 0x262c044802906ca) (w 0x26f4302404981b6 0x16cc2e3873712da 0x22ac453888b0f5e 0x12606d80890092)) (q (w 0x99406085831335 0xa41b280df04c6 0x5c002800f0502 0x222c14683ea8147) (w 0x2ee4c588a51156 0x224024898b0062 0xc6014836501b6 0x19345b289530ca9))) (q (q (w 0x36c04482e90093 0x306051802906ca 0xe845aa89bb08a1 0x3243be84010826) (w 0xd9c035831f023a 0x1a8c39b8991054a 0xb942ec85b30b8a 0x30143d788790546)) (q (w 0x30445288ab1142 0xd9406d8089001e 0x28c00b81030052 0xb0c15340318062) (w 0xa41b281e51512 0x22ac452800f0502 0x22406d8a8d0016 0x2f6c2f08b7a8147))))) (q (q (q (q (w 0x22ac05188e3054e 0xd94546800b114a 0x36c04482810052 0x199c25240a3801e) (w 0x1e1c3d58ae109ae 0xea418081f50cc6 0xd944f982650146 0xa042dd83510052)) (q (w 0x5c0068011001e 0x24145dd40118062 0x174c5c682e11946 0x197c35284d906da) (w 0xa9c0b680750cba 0xd944718769180a 0xa40a1800f0502 0x2a3400588ab114a))) (q (q (w 0x36c018801102be 0x1d43bb40118112 0x2cbc06f89aa802f 0x3c140801104c6) (w 0x6f42f081c68063 0x8e421c82ad1306 0x16ec5218031040a 0x2f6c14c81c90a8e)) (q (w 0x4402b8281002e 0x9fa018c029001e 0x17840e38089837a 0x2f6c00880570502) (w 0x29740b140a3801e 0x98c0178697047a 0x4402b85bb06a2 0x306007828117b6)))) (q (q (q (w 0x2692061c60b0015 0x72401480c1040a 0x30c0078bdb0532 0x28a060c1430062) (w 0xc406180c11082 0x98a018c1430392 0x19ec10283a704f2 0x222c3d7898b0ea2)) (q (w 0xa042f085e5114e 0x3c00880571156 0x269c5708bee8183 0x98c04e82d1193e) (w 0x3c140802906ca 0x440ff820104c2 0x22844b784c2813b 0xedc4538bf309b2))) (q (q (w 0x27412e87870476 0x25b44de86e10182 0x1d40e886570cb2 0x72414085bb0ed2) (w 0x9840f281430052 0xc400881ff0402 0x2b6c4e040d3801e 0x1e1c1db874909b2)) (q (w 0x16ec46a809d04ba 0x1b840e485470502 0x30c00b81d10cb2 0x15c0ff820104c2) (w 0x50c0f2800f0022 0x1efa04ec0290016 0x1d2444d856f06a6 0xc2404e85e10bca)))))) (q (q (q (q (w 0x25c269836d0036 0x19744de86330d4a 0x1ddc58981d10cae 0x30c3fa88c1002e) (w 0xc40f280d30016 0x3c02b83650286 0x222200dc0290022 0x233400b884f01be)) (q (w 0x226c5f984131626 0x17944f084670e92 0xa40e483650bc2 0x27cc1408265015e) (w 0x15c061800b0036 0x2222005c00f0022 0x197406f86a511e2 0x5c02a88cd0eee))) (q (q (w 0x2dec52982b50fc2 0xa0413280290a8e 0x4402b80c311aa 0x8043c34031801e) (w 0x3c14085bb03fe 0x2e041b640558022 0x37c58989ab1112 0x5c02086770d46)) (q (w 0xc402a8bdb0532 0xd94061800b11aa 0x814014801100ae 0xa0400d826513e6) (w 0xb94485400b801e 0x6e40e088a100b6 0x46c15688791356 0x1a8c1d5811701be)))) (q (w 0x2f6c14c80410cee 0x27cc102821b00aa 0x1d4420828104ca 0x3c00880570ed2) (w 0x5e014800b0036 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14362787926),(4,1026919682631073959),(5,12281716783),(7,2031799),(8,1966263),(9,596756922740532746384017907851),(10,1080992561818869856),(11,133602944573487),(12,539804120756171581178148896797),(13,12282290223),(15,16980517096),(18,75264524556531677361733805),(19,1094492919300546707),(20,1499214),(28,25577393810344079191474197003519500690074068238353),(29,74958160558016518446243887),(30,12987084355170791555159),(32,1414189110893363247),(35,262473514573408822846990909467),(36,1135024762432266320),(37,130304208887976),(38,96768768565387),(39,7158129430352400441490),(41,936862535571259531),(43,16980582641),(46,132502896615563),(47,16616688715103144019930474951534026758),(48,1585329197751697425),(49,100949475383920686996774982),(51,13577871053491303743536),(52,571997215260460432665081200814),(57,82209907568657337390530567),(60,4169446099150908809245),(63,4612167953620597555229),(66,1040445325188653191),(68,623997044324473750922523508912),(70,8486475169637500305608),(73,1414199006162493482),(80,113809789468811),(81,1058452577342324910),(82,1139547607070556311),(84,1089990971020664967),(86,127007553347719),(90,932341339932147846),(91,116010826260627),(93,9298253519815090896975),(94,3166841946425577600608726120151796729356886022),(95,118761685901447),(96,1558418110167834720),(103,5030639288877022623496438497558675),(106,8560329705974532849870),(108,139104864895066),(112,118207567044691),(113,117659959222411),(116,1139543209292456105),(119,623997044324487282064853745838),(120,623997044324478254521815269548),(123,85837127803408787347546131),(126,14942272563556993163270),(132,132502963167313),(133,120410952851598),(135,139104932790453),(137,111829881547431942942285874),(138,8597218685024632193230),(143,4612194984015663071261),(147,873790146729820294),(148,16644055056),(149,13893132430),(150,136354139701368),(151,14905419600110310195234),(152,873793445264703622),(153,8560329705974331482318),(160,932345739924947091),(168,563013732679901276),(169,10847144907794660253702),(171,1121523315976298665),(176,172636010537010),(178,8523413684433464967302),(179,1053939081573400742),(180,68725987016733),(181,1035927981128999046),(187,76473745650164369345388712),(189,100954604024644385171390511),(191,12765628834750780792858),(198,136901546647657),(202,307042983687456028022492430370),(206,981902926401323098),(207,95669055742090),(209,128654404575370),(210,579425458335593382413841268903),(212,13651113095329869389879),(216,4722884455657577725994),(217,8855486620552029077654),(218,124523344187269095199424524),(219,69521315270132641979064454),(222,1121528813870096557),(223,1121528813870252205),(226,9187564044324550647983),(229,3288653839),(246,1139547051676876889),(249,549957784193497929607120731413282958934050),(260,156546505472354227302322950545310788698118),(265,1396179110161997862),(267,128657222615129),(268,27808651518889292021841934),(271,103916064104594),(272,133053122248883),(273,544997684231733304),(274,133053122240658),(276,1080985420496978062),(278,1080981565830078553),(280,8634125661978016186537),(282,8523422700980246069390),(286,136904768463029),(291,91282533493058971835424782),(299,8966158069548157690003),(300,131947905556508),(301,599232500292500697545736077446),(303,563016481593196636),(304,100617394946216),(307,614091105900292572028834799814),(312,576519580202450991),(315,16643727388),(316,100615448166486),(317,827018904403192040151061225486),(318,62128917250127),(321,9039999095636198351046),(334,9150670554525783621741),(338,12322888959833724805134),(347,98967590600800),(352,113813212414094),(355,32644945066118975328665614),(356,72846193301955953345216706),(357,14794739153262386675778),(363,1135044011537080521),(365,981897974974726225),(373,846849518089030855946956030024),(374,827042477460455760500823244872),(378,6443196443),(383,1035941177416278150),(390,7896138808737857364107),(391,130567825837508035028238344),(393,1135020362305347665),(395,563012083009585200),(396,136903225057464),(398,12322906976431257542726),(400,2028466290842674116885172300431366),(403,127007620407462),(404,75264524642109965081100456),(406,120410416005259),(407,262473514573395310948597170186),(411,576524531696025650),(417,1053962173263995018),(419,31131869222130632009891854),(420,1049465170840576134),(423,96768768688167),(424,15369437304),(425,1558298803491717149),(427,916146359274931756155043266610),(428,129206576603275),(429,132505983885488),(431,1035926881885814886),(432,1121528814205796553),(436,1035927976296177703),(437,1504246261309063182),(439,1504245711217672206),(440,35063091929836598136856602),(442,62128850083919),(452,12322933991431280402446),(453,8966158076145764524175),(455,133605160050835),(456,1396207701423751223),(458,131953073061937),(468,1040432681274704047),(470,12470404365078758055954),(471,282280555275775397087943393298),(472,5050916749743495842771508758438082),(478,599232500292505204447992463560),(479,981902380739747986),(480,1135044011537260713),(482,1089990970954113170),(483,1000293334991506301463919132706),(485,1080980472493310064),(489,111225898279992691517685777),(490,138553095847963),(491,118761685377159),(493,16711983320),(495,3506304),(504,9298244509316563935374),(506,11437765008663691845682),(507,1585329197751664719),(509,1540279456911474758),(510,1540279456911474710),(511,1540279456911376406),(522,119853277749264),(523,12987070839973862924305),(526,38690090808156164995727385),(537,599233709660893490676788232239),(538,9298212975323011350575),(540,3947873475242431397902),(541,38689869442725882091987023),(542,1558296054712647754),(543,1558296054712647706),(544,1558296054712582170),(545,1558295504352788506),(546,1121528813870399654),(549,968356942811578464),(550,4722830383870988599310),(563,9187568552322828525742),(564,19940752691209069401735408180477222959),(565,8929305058264664907793),(567,16913244378),(568,623996742093032377854448730280),(569,127008760782983),(570,9187577558973267247304),(571,39881261755788483058145475530374963222),(572,70375254491216),(573,34760011924705551143452694),(574,57491443542417847953778846112267059206),(575,277331515939597768003812868140),(576,8855419053355559501905),(577,118761685573767),(580,12987084341976316444752),(581,1585320401323098192),(582,1585337444088905816),(583,1585337444088905808),(584,1585337444088873040),(585,12322934001327489499150),(588,194620672491619),(589,70375254491224),(590,1812127759),(591,9187573052624927908041),(592,100949475365900790123339790),(593,16242229475),(594,16242262243),(605,136354072330330),(612,72846377854976078946623658),(614,127008962429102),(617,12322861933837510909966),(621,14832845001),(623,132504976629838),(624,2454431560583041301546289728946210),(625,16913399937),(626,2535600816102142132265419658395682),(628,1116991675178483841),(629,69519950035413760782459014),(637,1080992019110232232),(638,1117020816129196200),(639,9150666051479267508390),(641,576487143736950822),(643,63145347830456800377835441619514777626),(650,136354072633434),(651,15906463915),(653,2482304),(659,138552290582606),(660,1135039063197065312),(664,123617129618052973334986786),(665,13429788193594314162220),(666,569511057688933808552142848134),(671,8855473083357954695207),(673,13577312604388730871887),(690,8892375592454766067885),(697,13651113095330339184727),(706,576511335945879578),(707,32342160285473544417697806),(709,14295900366),(714,1585329197751664657),(715,563016481593032760),(717,576491542320398358),(718,4722911466257004249113),(719,106394770402113085168943201),(720,1049465169229701254),(721,13724936103172250435636),(729,3383424),(731,1135041812513849524),(732,4612194984014454849553),(735,576527280542253112),(736,3539072),(738,3440768),(739,3408000),(748,3473536),(757,2616740358641452210808535445266446),(759,1508763056686546982),(760,563013732679901244),(763,34760602292582298771972143),(766,576514084724932637),(769,576523977913352218),(770,940939013525417482116043333661),(777,14351864145614343323654),(779,14315123789751604543522),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,24181431311148993462222865),(784,125908511481958),(785,4722929492202801938461),(786,34759864332735812970405910),(787,3547451),(789,12322888955985366491143),(790,6775072593529606585026371066912782),(791,15200693644017212915800),(792,1026919682631098536),(793,3514641),(795,70126220951324129169359015),(797,3514649),(798,3547417),(799,3416349),(800,3514653),(801,287236849531992806552810938410),(802,14499591230488700059682),(803,100953275899619970961244239),(806,70375254458448),(809,4125806661722910743014263376384913609589063714),(810,117654254460956),(813,576511335945814045),(822,3547447),(825,70372771119130),(829,1558296054712647709),(830,119860592492571),(831,8633868956249298886791),(832,3187015),(833,119305401016411),(834,14647165200672710262850),(836,14942313105852063088706),(837,72544183235006077200859334),(838,15052993570294320398402),(840,1062978720112394410),(841,563012083009781840),(842,1089951383434608754),(844,576524531696156754),(845,8412526042313250930856),(846,3023183),(849,3481935),(850,3514703),(852,3187027),(854,1080944184179867760),(855,3383639),(856,2842967),(857,12618662935181008764995),(859,3514711),(861,3383643),(862,1053942371987087403),(864,3514715),(866,80273610948636),(867,1116972981198831736),(871,563016481593065532),(872,13577312604388663763017),(873,1053922586415644778),(875,563012083009732650),(877,1693423836756484184),(878,9298244509318241452204),(879,122408351372412926619615298),(880,3449191),(882,9150620988537844391975),(884,96768767647783),(885,1121528813870317752),(887,2973999),(889,873797845257437327),(894,70372771053594),(895,1117021362126258219),(896,15705358563),(898,8892204438074592379026),(899,12987624833857400610908),(900,3481969),(902,123315045737123898500644930),(904,1360145914492403726),(905,26296350433632499542474777),(906,3449203),(911,13761568335255637671942),(912,576523978249003034),(913,68725987041368),(920,128655277023401),(921,7158124910807975280774),(922,576527279736946744),(924,100067437764751),(927,13893132463),(931,2842752),(932,133049564938337),(933,792726998207307791),(934,136905372663977),(936,1414199008578387997),(937,53332287348752),(940,136903694917813),(941,828762948831068275),(943,1053962173397336139),(944,126458467762203),(946,136905439977641),(949,138544975421531),(957,1616822506151526422),(960,13872496542763753201720),(961,1914089222441812010),(966,11142315362309238030383),(967,3394610777814605316125),(975,126452226637885),(979,8486322025807343861928),(992,1418684466264162333),(993,981897975645864011),(995,819735405792378934),(996,9187505471139035340972),(997,8597218666330316988586),(998,927821796849270862),(999,108202698242195238399959087),(1000,963869287847886934),(1002,981883686357368922),(1004,80273610948704),(1006,123314123386405014953541657),(1007,12618090910408166268950),(1008,9187564043223428407462),(1009,284757342233196325944452268058),(1011,8634058125577939419334),(1013,9298244509318241714380),(1015,576491542320398374),(1017,12618090910408166268998),(1019,1135006073687965820),(1020,136345952133148),(1022,623997044324487282614945054891),(1023,136904768684201),(1024,9187564045425672847533),(1025,1117012560865607769),(1027,569517405582648583514662027398),(1029,76171255913816586607739034),(1030,1080962878159519856),(1031,8486335539904828006570),(1034,136905507012789),(1036,3547439),(1038,13651108582384393183287),(1052,14497112150),(1058,576519579531337754),(1059,9187573055923462799573),(1061,8634058125027579117706),(1067,64080816882832104068661395),(1077,7505090787060779112545627602010162),(1083,9298244509318241558704),(1086,14315123807345938333762),(1087,9298212975316300472413),(1088,4722884447410435317786),(1110,132502963200105),(1117,576519582752784426),(1121,1135043461781430389),(1125,12765664862997775466522),(1137,95665095704625),(1139,136905372786883),(1140,196819561537571),(1141,1026942225639678146),(1142,29922832695026112912244742),(1143,1418659723963842574),(1145,100953829351488370453856270),(1146,9187573055923462774873),(1147,2941231),(1148,9187577536430191591591),(1150,136354877718617),(1151,136355548889177),(1152,35063091929836598136856605),(1153,136354006204625),(1155,118209245298823),(1156,1121528812326690992),(1159,98416358219918),(1160,318535037263425291368590192542356687306807),(1161,114363102052491),(1162,62871780445805076418805894),(1164,7933036814229268979851),(1165,1080990361252012113),(1166,8486466158039661699214),(1167,3481959),(1168,108203104088588605979025455),(1169,113811198189643),(1173,579425459663898571157869510798),(1174,1026940026280878283),(1176,1666395090623021111),(1177,3022976),(1178,68916594069877852527411339),(1179,11142297321521979711530),(1180,1080983764853334109),(1181,1932092074401251350),(1183,113811266068646),(1184,109416679050699346069438506),(1185,1360145914559586318),(1186,968374534997622918),(1187,1558298803491651613),(1188,614088990243160709035369816202),(1189,2744448),(1190,616566985757421332852572029101),(1191,576529478290464848),(1192,118211527385238),(1193,68725986951197),(1194,101717040849042),(1195,1121528814205984944),(1196,136123914015001898205888760669593382567946),(1197,104580053358461655569883162),(1198,136905506881717),(1199,819733752497750062),(1200,307042983687451524422865059874),(1201,3514721),(1202,136343267500048),(1203,3449143),(1204,2892123),(1205,73148645739434988827697190),(1206,3416379),(1207,1053968764360220768),(1208,1134987379708313724),(1210,981863339888590894),(1211,62266837853094002950226054),(1212,3481903),(1214,138553095626845),(1215,78621524475950),(1216,7505090787060335931266263843266610),(1217,1053910490579599466),(1218,131955757547609),(1219,8486321992267675230262),(1221,16913219677),(1222,1040455770549117063),(1223,96768768532615),(1224,3449175),(1225,16107814993),(1227,2892119),(1228,3416445),(1230,16175112367),(1232,113811266068650),(1233,7969961829225159319755),(1236,96217603424395),(1237,9187564043225508806832),(1238,113811198787734),(1239,132503769120943),(1240,2580791),(1241,12618009843414642122777),(1244,3383631),(1246,3416411),(1247,34760011924706101771681818),(1251,1139547611231748312),(1252,131957033476281),(1255,136351656714294),(1256,1630362445917470767),(1259,8929260079443331440723),(1260,15503745190),(1262,136354877939814),(1264,16443138194),(1265,16644964481),(1266,16711983288),(1267,132505715417264),(1268,1080983221473689742),(1270,1058466322915647630),(1272,16913465473),(1273,136901480038566),(1275,132503299317935),(1276,1116996073896149165),(1278,1117024664621293736),(1280,76171219020309195453202601),(1282,8486484158686758821927),(1285,1026942225639629000),(1287,113812742193233),(1289,1135037413930401964),(1291,1040455773166624934),(1292,16926990841658739207225358),(1293,1085492316847087784),(1295,16644751449),(1296,2028404384168011861222355525255174),(1297,3416435),(1298,9298212923638247186507),(1299,136345884762167),(1300,3039591),(1301,963883576465236046),(1302,2941243),(1305,13651153631026661179442),(1306,4243021383170227748886),(1308,8634058125027579388042),(1310,1139547057851531384),(1313,138554639843497),(1316,133048558100567),(1319,139100570378413),(1320,96768768655499),(1321,1089972277175812262),(1322,8486443636193032790150),(1323,10335928343),(1324,128104850071694),(1325,69823804979453883109982342),(1326,9298280541963685331113),(1337,3481963),(1339,14020088508102268911676),(1340,103915594293390),(1341,96218677321870),(1342,9298280542513911234761),(1343,1414193508939915290),(1345,3416427),(1346,96768768688143),(1348,131953543487662),(1350,1425454),(1353,9335174029561080512725),(1357,2535581007851665260734022372622370),(1360,1396207697464320022),(1365,8412683685340961161351),(1367,1040449725315760270),(1371,8412710711340798976150),(1372,114363102478511),(1373,1085485721589465289),(1374,2089335797133173826439968242941962),(1375,9298280542513307254996),(1378,16624574910307145563291670),(1379,12618009843415447429145),(1380,8412692695292619317442),(1381,100616455241779),(1382,9187568539678377894089),(1383,139104395657389),(1384,1117005963795832910),(1385,136905573728361),(1386,9187564045974489211056),(1387,10334953487),(1389,13208386729564038815782),(1390,119856834920583),(1391,1049448126799470726),(1393,981846847213936687),(1394,128106460790951),(1399,563003285842837578),(1401,132506990739625),(1402,13356005721448725102666),(1403,1121528813870252208),(1405,571997214079711165617330774162),(1406,581900735574752482063663251626),(1408,1040449725517127830),(1417,1135020364117319761),(1419,129206509420683),(1420,1094493471136735379),(1421,113256207884316),(1426,12617973809),(1430,1135043453861503065),(1433,13208413754460270772294),(1435,1067481766359851174),(1440,1121530463808970968),(1442,117269494126181939113377821),(1443,1135043453593067613),(1445,11811659833),(1446,1040450275608510671),(1447,1121528814205984976),(1450,136905573990583),(1451,1135020362305347662),(1453,1135039055009685597),(1458,1135024762163830873),(1462,1139547610493157557),(1463,1044962122311327951),(1465,940873120095320660024565923891),(1468,1666466560019808338),(1469,1089975026022015142),(1470,16175112368),(1471,15705333939),(1475,1085496718383251629),(1477,101167351849095),(1484,1666456664415027250),(1487,118761684885575),(1488,8929206035155875692742),(1489,1085494518957662409),(1496,132506990485680),(1503,916177787583101432530488442964),(1504,16242204843),(1511,921139219441970303187357958226),(1512,132506721296433),(1514,127008090284167),(1516,119311374639304),(1519,8560329705972183711912),(1526,9187505488733838868674),(1529,1121530463808970936),(1534,1612416766616059942),(1536,819750800968704143),(1538,113257281749073),(1542,8892357580805304344770),(1543,14020102025498287898653),(1548,1026919682966675598),(1553,72846377854976078946623630),(1555,1135044011470176425),(1556,120408737923126),(1557,8486322025257252274310),(1558,1053938531213361290),(1559,1089984367172526161),(1560,1085496716772638891),(1563,11585118287072999104541),(1564,96218677100583),(1568,1630433364417462314),(1571,1396179110161997846),(1572,14697857120),(1577,9150634513636217192623),(1579,114912791191752),(1581,124806650757288),(1583,1053938531213467790),(1588,136901815558313),(1589,113643749955257346237980728),(1596,114363102224523),(1599,9298280542513306992820),(1601,138554170359923),(1604,1040450275608486038),(1610,69823878775441777262977166),(1613,1135039612953878697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2253970 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22844a185eb0a35 0x229c15a87e103ca 0xa0400b8b7b14a6 0x1da403a89f3040a) (w 0x3c00880571156 0x5e014800b0036 0x228c33b86bf0181 0x9e2018c00b002e)) (q (w 0x147407e831f0fc6 0x51c0c4818b025e 0x25e40e881cf029e 0x2284251855b0062) (w 0x2fcc2e98413044e 0x294c45381e51116 0x28c2f289e108ce 0x1d400b88a30bc2))) (q (q (w 0x20fc3eb88410ed2 0x994057800b113a 0xa40e4801b13e6 0x2e008800f0502) (w 0x66c2b38c570a39 0x31fc13084f70a72 0x1d9402b802906ca 0x7f41d485e10946)) (q (w 0xa040058a8d0022 0x8744054017801e 0xa9200dc127016e 0x159a018c2e50bde) (w 0xb642c58c311426 0x13dc5aa80df085e 0x27dc11e824504c6 0xd940ef8a790c62)))) (q (q (q (w 0x26bc2dd83510052 0x2c54681fd1486 0x44007828100ae 0xb3c1ad801a80ab) (w 0x159c5d88c57073a 0x27dc13080170386 0x46403d826304ca 0x290c02a8b8b0236)) (q (w 0x2c54681fd135e 0x15c140802906ca 0x222005c00f0022 0xc4c24d400f91ce) (w 0x26044eb40118c9a 0x16fa00bc3371446 0x289444d401b84e6 0xa4305875e8053))) (q (q (w 0x11e2014c4e309be 0x5343f74055870e 0x6fa02dc7910efe 0x124c60240898702) (w 0xb941fd409786d6 0x28e0058002813b 0xff441380d10f21 0xe0c386409d813a)) (q (w 0x2aea05bc48d0922 0x14e1778c0d00a6 0x1632057c0af0449 0x2c6410e80270b9a) (w 0xeec12b8701019e 0x5fa013cb19043a 0xc941b540c18e8e 0x33e1a282ca8187))))) (q (q (q (q (w 0x22544678113118d 0x2072069c88311ae 0x2c3d140db8a12 0x1ac433d40df84e6) (w 0xb6a07ec3a70fbe 0x126c3268b1b08b6 0x37e06f8778822f 0x1132093c56d14f9)) (q (w 0x2bda03bc19100ee 0x24220a3c95706ba 0x286a0a7c2df181a 0x33447641559936) (w 0x56e4c3882882b3 0xb220aec0871255 0xb8c190415f8666 0x5b61c3864c82c7))) (q (q (w 0x21ea0bec9330aad 0x12a444688b90ae6 0x5c2e34183895e 0x1db4089876e802f) (w 0x70635b83fc8343 0x260a0e3cc0d04cd 0x29420ebc60f0c16 0x68c07880050b42)) (q (w 0x7f452e87a70372 0x61c27f4203935e 0x152c12f421b89a2 0x8762d986c90912) (w 0xa8400585310f45 0x1ef212bc79d0f62 0x27c1d6425d8b2e 0x8ac3d18a3304a2)))) (q (q (q (w 0xc5c0d6861d0016 0x1c545df84990be2 0x139c2e085c50cda 0x16cc39285c318d6) (w 0x1b7c43e86d90d52 0x106421284850e1a 0x117c23080df04ba 0x1e943ce87b10ed6)) (q (w 0x1ef42c885e90c1a 0x8ac0f940df8f5e 0x170c63584e709ca 0x95c29685910c1a) (w 0x1c54295868d0d12 0x1ec42e286cf04be 0x54430687a50f3a 0x10942d987250b22))) (q (q (w 0x1ebc3de860d083e 0x87431741ad81be 0x1ebc06f81ad0b66 0x37e3de85910c1a) (w 0x27f20d6c3a70c49 0x296c48c8a590026 0x2e8a009c0dd16de 0x1fac16f83110506)) (q (w 0x2d044e382df093e 0x2df40a38bed108e 0x11120f9c4ed11ce 0x2aaa004c00918b6) (w 0x285c52d8c01005e 0x30044d48130805f 0x325210ec11908e6 0x3252115c4b10716)))))) (q (q (q (q (q (w 0x2b7212bc621010e 0x1a741e9425d81ba 0x6e40de87ca84bf 0xd601a807284c3) (w 0x68c238818114a1 0x22a2039c7cb0372 0x11e4410878b083a 0x162c481840f0006)) (q (w 0x50c26c89490236 0x2b9421b898b00ba 0x70c2b3838103ba 0x27c40058a790372) (w 0x1762f489af10ee 0x123c2cf838118a5 0xc3400980a08303 0x26844a48c23009a))) (q (q (w 0x9dc0b64013810e 0x10dc07d867d0eaa 0x13242c688d08143 0x62428383a10ae2) (w 0x2841498295087e 0x17d428f85670026 0x189c35d89990be6 0x60436a86c90d96)) (q (w 0x10dc2f4898b13e2 0x228c06088648143 0x4e0098c528183 0x2843d780fb0181) (w 0x27dc122898b0026 0x1cc64d805d0d36 0x2df4005843713e2 0x17a44d788770532)))) (q (q (q (w 0x68c00284ea80bb 0x297427682610f4e 0x17a44d7887700ba 0x182c024405d8016) (w 0xa8c00c40738bd2 0x262c03988a30f5e 0x10dc2f48a3904ba 0x286305894e8033)) (q (w 0x2b940b581d90031 0xe040c481990e62 0x13b43e581bb0ace 0x1745be87c90016) (w 0x219403f87ae8033 0xd2420780731146 0x30b404080870236 0x6ec2b383810032))) (q (q (w 0x173c3e581990312 0x2df400584ed0f92 0x9ec06c401980ba 0x1a8c2e088a913e2) (w 0x21cc46986690cda 0x9ac137895880bb 0x17412782550f32 0x65c45e88590fe2)) (q (w 0x20bc14788d3031e 0x50c4d088730e96 0xac03d86c70136 0x1bfc0c481dd03be) (w 0x47c096402b8016 0xac0fe88d9072e 0x22a43de80fb1132 0xae3ba86ff11a6))))) (q (q (q (q (w 0x17609081250a19 0xe601c83cf01d9 0x1eea039c749114d 0x15c46e803d08b6) (w 0x1eea01ec3df12c6 0x229c1cb807f8bfa 0x225c01e88d70ee6 0x1c8a01ec8a700e6)) (q (w 0xf446f88a71492 0x4197403d912e 0xe4c24d83c9075e 0x196c2fe8353071a) (w 0x22e43dd877308b6 0xeba000c3df0d82 0x211424d83c9041e 0x17f41a9838d0726))) (q (q (w 0x1eec3b980fb08b6 0x1b04005882d1172 0x644b800107be 0x2041c08304b9) (w 0x229c0398811007a 0x1eec61785fc8003 0x1cc453800106ca 0x177c46f4001912e)) (q (w 0xd943dd8c2f12a6 0x201ec8a70002 0xe343ee40c18bca 0x18743dd895302d2) (w 0x21543f681eb03ce 0x171c4b680931172 0x177c46f88a70e92 0x64c005882d0002)))) (q (q (q (w 0x640880c111a2 0x285c17089b31109 0x1e340a188c909ae 0x26444bc800112d6) (w 0x229c3a485c50bb2 0x2344252800b105a 0x204401e88710182 0x782000c7970ee6)) (q (w 0x9cc129403d83fa 0xe044a988a68127 0x3cc0a08ade8183 0xcc37e86950ad6) (w 0x7840c48c790a2e 0xdec1be807303be 0x3040fe8001010e 0x1eec151800111ae))) (q (q (w 0x119403040c191be 0x16cc3648773114e 0x30446f87bb00e6 0x229c617895280c3) (w 0xe144a9407391be 0x1eec03080728183 0x1ce2ef889680c3 0x11aa06cc1350461)) (q (w 0x47e000877303fa 0x4b60df84ed0265 0x4ce1bf80591095 0x1ce039874900fd) (w 0x1cc46f89530f75 0x1fe27687fc80e7 0x1dca030c5e900c1 0x237c02b88d7072e))))))) (q (q (q (q (q (q (w 0x1ca030c07300c2 0x2b941be4181985e 0x314c2b441bf83c2 0x6043b9839711ae) (w 0x1cc1c0811f00c2 0x6fc2b440018002 0x13b41b984ce80c3 0x4453407395ee)) (q (w 0x47e12f83888003 0x1a1410683a50af1 0x65437c86fb0c26 0x6bc0bc854d0a66) (w 0x140c18380430042 0x170440c8adb03a6 0x171c51185d9123e 0x8624b88bb0696))) (q (q (w 0x2021c5e10001 0xa8c36741798bc6 0x21dc4fc86dc8303 0x14a0cac00b03fa) (w 0x252c18e405385aa 0x18241518672835f 0x84c3748290837f 0x836108866d0c4e)) (q (w 0x8c622a845710f9 0x1e5212fc5db0001 0x183c308879900ae 0x2082130c60b0f36) (w 0x1e2a131c82b0c22 0x1f0c30f426184c2 0x1da4452886511c6 0x9d654689931146)))) (q (q (q (w 0x222a124c2850491 0x20aa13cc8950c22 0x124213fc79501a2 0x105424642818c1e) (w 0x24e423b42838b2a 0x1e2a13fc8a504fe 0x75a145c8a90b3a 0x34400141d78c22)) (q (w 0x75e0eb88a2851b 0x182c3fb428f8326 0x182c46642a5856e 0x182c41f42a79142) (w 0x2272156c05710ba 0x1da2161c8c10c16 0x952166c7770c16 0x23dc49042cf95ae))) (q (q (w 0x182c41842d1926e 0xb4216dc00b1042 0x34413042e995a6 0x1042179c2db05e3) (w 0xb8417980030b12 0x440a84d9098a 0x1b8412a80c905d2 0x24dc0a6865912ce)) (q (w 0x8ec5f982a705b6 0x2c4f882a5050a 0x7fc10081e5040a 0x295c07981108477) (w 0x24404c806b090e 0x39c072826f00be 0x1fc43de80cb019a 0x9844b28859117a))))) (q (q (q (q (w 0x18cc1278a270c1e 0x196432e863f12ce 0x273c0f281cd0cae 0x246113800b00ae) (w 0x89400680b312ed 0x129450b84d705f6 0x27744ec80998bb6 0x7240488143029a)) (q (w 0x8ec02b89cf040a 0x396005828f03ae 0xc00582f1139d 0x15c274800b01ca) (w 0x7fc14781d70476 0x2bc48740e58402 0x2c03585db044a 0x3e407a8a2081cf))) (q (q (w 0x25b40208297053e 0x52c07381cf0cae 0x22f442c8205028a 0x75c3de80570fe2) (w 0x15c4e78ac5044e 0x39e14782050016 0x3b40208107052d 0x19ac332863b12da)) (q (w 0x1ebc1308a1f04a2 0x814073860f144e 0x13a400589cf03ca 0xa3c0eb823b00ae) (w 0x39e072820103fe 0x39c4ec800b0131 0x2b140a1814d13ba 0x8ec02b89cf01ca)))) (q (q (q (w 0xa3c0e4800b03ae 0x138c04cc1e5040a 0x176c544822081cb 0x39404c81c90016) (w 0x8dc00582208133 0x39604c82b50bb6 0xdfc1a1800d12a9 0xb8400085e30582)) (q (w 0x2c26c84c51242 0x5341278669123e 0x2552073c269040a 0x169c2e88bed123a) (w 0x143418f84970002 0x158c0a7851f0a1e 0x19a453980e70aca 0x2c153814d049e))) (q (q (w 0xa1c152813d05b6 0x149c271812b046e 0x75c4f882cd00ea 0x81404c82b504d2) (w 0x39e03580e5051e 0x39c076cb7f01dd 0x27c427181c90016 0x3b415340e781ca)) (q (w 0xb6c0738a19029a 0xad413484e313e2 0x81414781c90016 0x88204cc0e50132) (w 0x8e400580e58bb6 0x2c07284e281cf 0xb3c21c40e58472 0x326c0de82a481db)))))) (q (q (q (q (q (w 0x26c4076410793e2 0x2c10f80b30522 0x53416d8299040a 0x39c16d8107054e) (w 0x26411c81d701ca 0x309c4f84099851e 0x2c4c2c3889a81cb 0x149c21a80750c16)) (q (w 0x15f45ec85d481cf 0x149c095894c81db 0x4464f8806b00ea 0x30341ea860b1081) (w 0xc44b68527052a 0x159c0e983810cae 0x169c15281c30222 0xc076858d0b52))) (q (q (w 0xa6404c828f0016 0x12e438082db029a 0x13dc26c85e313ca 0x232018c9f110ee) (w 0x17241528839129a 0x13dc2d485a70afa 0x5ea076c3e913e2 0x10d401486a50c16)) (q (w 0x940e98c0d0cba 0xb344f8828f0222 0xb3407381d6804b 0x303448a40299316) (w 0x9415280290106 0xf6416283a10776 0x3b42ea858d080a 0x27942f188770062)))) (q (q (q (w 0xb6c0a689f10132 0xac407284b90e02 0x21da014c2cd055e 0x19dc48f892109b2) (w 0xa400082110522 0xa640eb828f0562 0x8f4083402985b6 0x27c401482a709da)) (q (w 0x3bc40a84a48053 0x190a018c00b09da 0x424b85d30b1e 0xc415381d7102a) (w 0xa1415a81e50392 0xa3c16d802913e2 0xf6405580c481cf 0x16a44ae82490b1a))) (q (q (w 0x39c26c82d10002 0x7940188701054e 0xa3c0e48285056a 0xb6c4f881d70132) (w 0x30dc44540318052 0x25b456388ab0f5e 0x94c33586650d6e 0x941d9800301a2)) (q (w 0x16342f182c50742 0xb6c0eb80990016 0x48c104402583fe 0x266038806d0196) (w 0x19b40e98253049e 0x24840f586e71032 0x984012800105a2 0xb3415682690b96))))) (q (q (q (q (w 0x5340d381ff056a 0x13e438082a7054a 0xa3c26c84b309da 0xb6c16189f103ae) (w 0x75a073c0310052 0x7ac04c40ed9282 0x24dc0e98253049e 0x3b437b88190cda)) (q (w 0xb34156826904c2 0x7fc0a68497056a 0x3bc15282a7034e 0x2c2b684a50eca) (w 0xb0c0eb828f0392 0xc401489f105b6 0x15f4206409981ce 0x2c06480d10006))) (q (q (w 0x4440e9410785b6 0x41c129866912f2 0x98401285a70b9a 0x7fc15a82cd04d2) (w 0x39438082a5027a 0x27c414784b9029a 0x4018802905b6 0x23d41ff40258132)) (q (w 0x135419382e105be 0x19b44c882530286 0x98437b86f101a2 0xad400180ed04d2) (w 0x2df42b48495028e 0x3bc473815503e6 0x2640008025054e 0x27c414781c90016)))) (q (q (q (w 0x39c018802905b6 0x1efc30587ae804b 0xc6259801e8053 0x84456d8a2d0521) (w 0x2104307885a8133 0xa6404c825e81cb 0x13c415a89dd06d2 0x15c4e784d9030e)) (q (w 0x183c00f82010016 0x39e01281d7051e 0x3102076c4f1003d 0x136433b856314e6) (w 0xad414c80990522 0x151c24b82111222 0x273c0eb825f0402 0x15c45e88590016))) (q (q (w 0x39c07689dd0dca 0x9402b828f0016 0xc541cd82668133 0x137c2ef801f09fa) (w 0x39e01280570132 0x116c07d8a1f137d 0x15c44c88a90f7a 0x594170800b0006)) (q (w 0x177c2ed8001015a 0x3b60058031005e 0xad430085b10511 0x3b42af8c0d0ab2) (w 0xc4072800b003e 0x176c2528057147a 0x137c01281c901ce 0xc540e340e78132)))))))) (q (q (q (q (q (q (q (w 0x6b2076c4fd05aa 0x98450f80d104e6 0x41e0058003139e 0x44615582a909d1) (w 0x1294076802f020d 0x176c00f888b0002 0x264073860f0bbe 0x137c0e4800b0062)) (q (w 0xc6012805701ca 0x10cc2fb80ed17a1 0x75c3078273113e 0x137c072800b139e) (w 0x15c4ee856d04c2 0x2445624099804a 0x2b3c15a84e903ca 0x216445e846904d2))) (q (q (w 0x296c4ee814d0132 0x151c14781c90106 0x84408884df03ae 0x2c0128057139e) (w 0x942ef856d094a 0x41c07e87bc8123 0x98400180d1143e 0x145204cc00b139e)) (q (w 0x24404c80e78bbe 0x9402b803108a6 0x2662ed80248123 0x24604c80910001) (w 0x26601285fb0061 0x2bcc0c385ff0569 0xc404882010132 0x1d40944031804a)))) (q (q (q (w 0x74c377850c8123 0x277412f814d092e 0x2c4e781d7051e 0x23ca04cc02500ae) (w 0xb1c37a81430d4a 0x129407383250a1e 0x75c018828f0ada 0x97c04c802500ae)) (q (w 0x9740834099804a 0x22a426b81650e72 0xc941b784d305c2 0x75c00585df0a2a) (w 0x176c25280010252 0x136400f40e780ae 0x72407389dd05a2 0x1a9400589cf03ae))) (q (q (w 0xa3c0f281cf0cba 0xc404885db0002 0xa5a073c02500ae 0x30c353862705ea) (w 0x14541c0803b0422 0x2c4e785df0ace 0x39c12f80570122 0x75c04880990a3e)) (q (w 0xc40128057051e 0xad40c3801e804b 0x18443d740318402 0x184415b403b8f72) (w 0x163c1744091901a 0x1524234864304d2 0x2a0c288850d0576 0x125c16886570956))))) (q (q (q (q (w 0x231a04cc5bb126e 0x1342073c8a10c22 0x184443740ed8c6e 0x9e2091c86501fb) (w 0xec0a7c0fb0bbe 0x24e42454155804a 0xbc13a89930c22 0x175420987f30006)) (q (w 0xa3c2ef82790566 0x129407684f50002 0x2c0e484cd0bb6 0xc7407e4165804a) (w 0xc017899304ea 0x42ef82790352 0x163c00584cd094a 0x50c26b82e102ca))) (q (q (w 0x1adc4b18715039a 0x19e433a89790d46 0x13d40aa82970cee 0x84404c80e701da) (w 0x40f2828f0016 0x72401285db094a 0x256c308893881db 0x2f7c01785cf04ea)) (q (w 0x84c064814d01ce 0x19d43608967188e 0xec0a782970cf2 0x129410885df04f2) (w 0x72400585db0002 0x24409e8269051e 0xbe0128285050e 0x19944b6814f052d)))) (q (q (q (w 0x5560688211188e 0xc0b2c03b04be 0xad41348261005e 0x94147800b01da) (w 0x94005826303ae 0x940058262805f 0x214c308884081db 0x32c03688ec82f7)) (q (w 0x15d40f3826b003a 0x734109825503a6 0x13442e981430b1e 0x5bc108828f09ea) (w 0x9ac4b0401d850e 0x11a4288850d03ce 0x7407384970132 0x1fa445a88510ee2))) (q (q (w 0x75c2dd8025051e 0x74073416f82de 0x184447187690132 0x9414781c902de) (w 0x259c38a826103ae 0x19dc33a897914e6 0x129404882110522 0x9414785db0002)) (q (w 0xaa415582990bd2 0x944f180ed005e 0x7401284e2803b 0x961088254803b) (w 0x29f416f402f92ce 0x26602b895d0eb2 0x1352076c2850121 0xa9c47386eb1592)))))) (q (q (q (q (q (w 0x15c16d8143029a 0x15c01782da82df 0x222a017c5a90002 0x11ec0c3c89b0c16) (w 0xc7c17082ef0006 0xdec1be82df1316 0x1d426f812b13da 0xbc32c81d100d6)) (q (w 0x14dc25b80570016 0x16a400085af003a 0x2104305885e805f 0x1a444d1808c8257) (w 0x172c1ee82b50372 0x255c2b3856305be 0xa940ff85391762 0x745f6874d0132))) (q (q (w 0x6a625b80570256 0x6b644d83d506e1 0x6b430589011115 0xad414c85e50052) (w 0xa942d381ff0002 0x172c27c809905be 0x4ac16d801d09ee 0xc25b858f00ae)) (q (w 0x2e1a04cc00b0352 0xa1415241ad83fe 0x6b42eb81bd850e 0x26602b801d0132) (w 0xb34152816f005d 0x79410080d106c2 0x6b407882610632 0x17341f085c9085e)))) (q (q (q (w 0x2c0d480030132 0x15c09582db003a 0xb4c217402f896e 0x1f3a04cc02f05b2) (w 0xec43348527123e 0x12dc095821104aa 0x74017853705b2 0xb6c0a6800b0006)) (q (w 0xa9c2eb84d900ae 0x2c00182f30dd6 0x404c8057037a 0x1a8c31640998b52) (w 0x15d438d87171032 0x7457e8691092a 0xa9a0b7c92d0702 0x6245e083470652))) (q (q (w 0x149c03a821102de 0x2c2b085d70732 0x163c09582db0392 0xbc29b82d9096e) (w 0x7942d48001003a 0x6f412282b5059a 0x13120d4c057054a 0x2e8417082110ef6)) (q (w 0x13b4153814d0bca 0x740d484d90b92 0x401782d905b6 0x15c15280990b52) (w 0x131451485768353 0x2e8420682e10742 0x5342f282110002 0x13642e484ed054e))))) (q (q (q (q (w 0x163c02b82db003a 0x70e000802f05b2 0xca4002800d04b5 0x8440b78bc1033e) (w 0xe6429380750bca 0x3240e185610bae 0x79416680990352 0x16a41228001056a)) (q (w 0x72400581bd054a 0x163c02b812b05b6 0xbc29b82d9096e 0x17842db4099803a) (w 0x5be16c80570276 0x5bc04c84f915e5 0xbe00e802f0a6e 0x15c01781bd0ba5))) (q (q (w 0x1ae433680248133 0x2fcc153814d0fbe 0x15c16d802f037a 0x178400e40258826) (w 0x942f2818682df 0x15c00e816f0002 0x262c07d847c804b 0xb0c17382e30052)) (q (w 0x95433586c1030e 0x5be16d814d0422 0xb840b7815f09bd 0x19a448f84c511d2) (w 0x4ac2f2821104aa 0xb6c5f982a7029a 0x6f404c84b309b2 0x10c00e802f00ae)))) (q (q (q (w 0x940018bed0856 0x15c095801d0016 0xb32012c0990966 0x23bc149415f80ea) (w 0xad457e82990312 0x58a0b7c01d0ace 0x110426288e90746 0x19644de86e10cf6)) (q (w 0x5bc0f281d10cae 0x53409582c302be 0x57e07d82db0422 0xe64489806506c5) (w 0x262c0af84df0666 0x334065802908de 0x128c2f2818704c2 0xb6429b85e10002))) (q (q (w 0x2fcc15382db003a 0x12cc26c802f037a 0x94064809900ae 0x2fb4178800280cb) (w 0xb6c005802500ca 0x26425980570256 0xbc02b81bd0baa 0xc3898260804b)) (q (w 0x17540c38bed01f6 0x178400085e50422 0x4f4017812b0016 0xa6416d82a7029a) (w 0x1a441aa80570052 0x159c4ab82b50372 0x940ff801d0a72 0x22ac3a88028805f))))))) (q (q (q (q (q (q (w 0x17940c383a7158e 0x25b433586b70422 0x178400082130cca 0x255c153814d04c2) (w 0x7416d853903fe 0xbc1348057004a 0x20c58b813080cb 0x1794207840b0162)) (q (w 0x2e82041c01d0256 0x61c04184370b16 0xb8403280030bca 0x84c334891f098a) (w 0x9a42e785e10002 0x1364153814d005e 0x14e40d689570ace 0x15c16d802503fe))) (q (q (w 0x3b2012c01d0016 0x1774271402f850e 0x27c2012c01d004a 0x76012801d0bba) (w 0xd6c16f80130b15 0x26bc00582410c02 0x13f42b38b7d0bba 0x177c01885631762)) (q (w 0x2a344f181fd01ca 0x2c0188289003a 0x7454689e3135e 0x22a41da81068027) (w 0x464379827b0172 0x6240ef874b0236 0x29cc19281290a1e 0x1f9c33484df0d46)))) (q (q (q (w 0x50c57282df0426 0x427785590a2a 0x176c00f85df166e 0x9a4072800b139e) (w 0x7f45be85dd03ae 0x8fc4fb853b0a3e 0x4c29e84e9135e 0x964f1801d151a)) (q (w 0x2a3400581a5166d 0x7f42ee8025003a 0x4c29e801d151a 0x4e4f1803113c6) (w 0x46432380fd12fd 0x3440a1800303b6 0x1a8c62382130192 0x98c38d87170cda))) (q (q (w 0x2a344d082610016 0x2e40984025803a 0x77c03d81190236 0x125c1d080e7131a) (w 0x31c01285750aee 0x5ec2c785ab0b9a 0x264c52782690276 0x7454681f51342)) (q (w 0x2c02b82630422 0x19b41a78212804b 0x293c13482630e36 0x7454681f50016) (w 0x215a018c01300ae 0x46c10e842b0806 0x77c06a84cf0232 0x5ec2e781dd0f4e))))) (q (q (q (q (w 0x2684527813b00ae 0x7d4009800b18d2 0x232a032c01d151a 0x9e4360815501b6) (w 0x103c2ef866b0006 0x50c572811b0426 0x98c0a781dd03be 0x293c134803b03ae)) (q (w 0x174402b803104c2 0x7454681f50016 0x88401280650026 0x4ec0eb8001094a) (w 0x962ed80130016 0x264c220848b0f85 0x19e455c86c112c6 0x9e426d82971416))) (q (q (w 0x177c0a7845311d6 0x5ec20985cd0c02 0x293c09e803b03ae 0x176c00082110312) (w 0x745468c690096 0x4c02b82630276 0x1f0c22140318016 0x7841d0845b010e)) (q (w 0x3240a1840d12b6 0x1b044b38c470426 0xa5c13c86790cea 0x594001814f0bbe) (w 0x9a40fa803b03ae 0x745468261149e 0x4c02b82630422 0x176c00080310016)))) (q (q (q (w 0x2292012c0250312 0x116c381860100ce 0xc610c89b908a6 0xb840918325063a) (w 0x264c08e841100d6 0x31412b80a70156 0x92405283e3085e 0x7454680570076)) (q (w 0x19625c80130b5a 0x48c19280310185 0x4744d6806b1326 0x19405782250166) (w 0x9e426c831b09f6 0x7942ef814f0ba6 0xad42d685db021e 0x2c012802f0122))) (q (q (w 0x75c00e8a8d18d2 0x177400980570076 0x7a012c2b10027 0x2a344f1811101b2) (w 0x17740128013003a 0x163c06c85d28063 0x84433a87150aea 0x12940ab80e7092e)) (q (w 0x176c0008a7f03ae 0x7454682990bba 0xc402b8091005e 0x9400982a90556) (w 0xc402b803b029e 0x273c02b82628027 0x27c4009c0130016 0xbe0fe84e2804b)))))) (q (q (q (q (q (w 0xc6009801d151a 0x4b201dc01309c5 0x25442e881bd0af6 0xe7416b89e70632) (w 0x4c276814715ee 0x203c5214065804a 0x46c4d080650f4e 0x2c018803b03be)) (q (w 0x196009801d151a 0x17543a682450549 0x9400981bd056a 0x74546803b03fa) (w 0xe2033c0650372 0x14342bc83ed0696 0x288c47484c10a22 0x199448f8a730c76))) (q (q (w 0x34412886690cd6 0x98416182ad0312 0x69c13482cd0052 0xb6c108856309b2) (w 0x12c4ab82a7092e 0x75c0fe8c69050a 0x19c4d781bd0336 0x19400e8a8d0026)) (q (w 0x15e2041c0250076 0x247c51184c1173e 0x158c26c86690cca 0xa9c24b82db0422) (w 0x31a4142804b12ae 0x6f40cd81d703fa 0x745468067135e 0x2c041800300ca)))) (q (q (q (w 0x24600980250076 0x103c0f0802d14a9 0x311c12780c90286 0x84404180030122) (w 0x159c13482db0016 0x12c00989571762 0x7f40328c69050a 0x2a3401d8067135e)) (q (w 0x14d2016c025003a 0x4ac1c787050906 0x6f4005802d0002 0xa1402589570026) (w 0x1940338c69135e 0xec00e8a8d03fa 0xc8c01c4083804a 0x1abc35d8ac7128e))) (q (q (w 0x122c36a86c90c7a 0x20c0018b6501a2 0x262c00c87f51156 0xb400085e3030e) (w 0x159c2b181d70702 0x6f402581a70336 0x26bc6348269050a 0x98401482cd00ce)) (q (w 0x7f415682c305b6 0x74546800b0076 0xb603280250026 0x6e40dd8ad5135d) (w 0x194012801d151a 0x17841014039805a 0x4ac01c81bd1356 0x4c00e8a8d0016))))) (q (q (q (q (w 0xc400984e3004a 0x7cc0de82028063 0x4ac2f081fd0072 0x2a34005803109c6) (w 0xc60128013003a 0xc8401b82e3061d 0x137c166862b017a 0x7141c080fb0746)) (q (w 0x61c07b878f0cf6 0x1794014898b0ace 0xa9c10188e90a6e 0x3c13082a509b2) (w 0x2c5f6876501e2 0xab45be802d0826 0x1a8c313812b0586 0x1b043208677123e))) (q (q (w 0x410882910cf2 0x1940c482db0062 0xe40de82b50532 0x94009801d151a) (w 0x50c49f84de8053 0xa9c1ff8a3505ca 0xc13089ab01a2 0xa4433c86b70052)) (q (w 0xb6c15a82990422 0x2a340058039037a 0x6240128013003a 0x4016841300ca) (w 0x2a34017803b0062 0x2dca009c013003a 0x16cc33985850e6e 0x4c0be401d8026)))) (q (q (q (w 0xa65fe85d6804b 0x1292016c58d0001 0x4c248402f8ada 0xde009848c8063) (w 0x201cc5a50001 0x15b41e2403b8766 0x19e1dd800080cb 0x153a041c0130aa9)) (q (w 0x4c2a840918026 0x296009848e8133 0x126a053c56d157d 0x4c2cd40ab8026) (w 0x2f62b68ba0815f 0x1702061c0130b65 0x4c2e240c58026 0x36e00985c681ab))) (q (q (w 0x1762072c01307bd 0x4c30240e78026 0x3c6009862281db 0x2b3207bc0130875) (w 0x4c32640fd8ada 0x4460098698820f 0x230a091c01308f1 0x15b41e041298ada)) (q (w 0x4b600985068257 0x17f20a3c01304e1 0x4c0d8414f8026 0x57e009850282ab) (w 0x1bf20b1c0130db5 0x4c38341658026 0x5ee009872082df 0x1cd20bec56d0d65))))))))) (q (q (q (q (q (q (q (q (w 0x4c60741878026 0x2a62b680a88337 0x16120cfc0130899 0xe3c00041a58026) (w 0x6b600988808353 0x20d8c56d0779 0x4c30141bb92ba 0x70e40a8000837b)) (q (w 0x21aa0e2c0131175 0x4c02441c78ada 0x2ee05d80008093 0xcda008c0130021) (w 0x15b406941cd8026 0x45e009811681a7 0x211202dc01300b5 0x4c00d41d18026))) (q (q (w 0x2de00980b68037 0x1da013c0270001 0x8ac00040778026 0x156009805483a7) (w 0x5e2b68013002d 0x20c1c56d0305 0x4c0b6400183e6 0x47e009811e82db)) (q (w 0x6ba010c0130041 0x4c4a541af8026 0x76e009828283af 0xa2a0f3c01304fd) (w 0x21c11a40138026 0x7f400789ae83d7 0x75c04b400f80ae 0x2ea0ebc8650f86)))) (q (q (q (w 0x26644de896d01da 0x2ee455888b01b6 0x3520f9c08104b9 0x6fc62441ff92ce) (w 0x3cc45281790422 0x2c41089070f5e 0x80e0c481bc8403 0x8040fe804f02f2)) (q (w 0x3cc00588211082 0x4d4500404f920e 0x82606187368403 0x2e41f18243018d) (w 0x1f1a063c067081a 0x7fc12a4219928a 0xa8c096829483ff 0x1d42096c0fb08ba))) (q (q (w 0x311c0bc421d8f82 0x42c399810314ae 0x2d402c89a0843f 0x1e0a02cc087155e) (w 0x23205ac0e7092e 0x206406241b18362 0x11140ea807e8443 0x89620780a283ab)) (q (w 0x1c0a115c2730f11 0x8cc0e642358186 0x314313820b0082 0x8de2ee8166839b) (w 0x13fc26881850569 0xbc0208a050532 0x177406286271126 0x177c12f881f0422))))) (q (q (q (q (w 0x8ac05742398286 0x97c44c881f0422 0x324005823b8bbe 0x15e4565823a847b) (w 0x103c05183ed07e6 0x88c599841305c2 0xbc10d8891092e 0x39c48f88951126)) (q (w 0x97c44c80db1446 0x9a411e85df0bba 0x90e005881e8437 0x9a410d81430426) (w 0x177c12f80c50cda 0x8ae11582128437 0x19b40a1800b103e 0x177c12f8899018a))) (q (q (w 0x314336822a848b 0x914132881f1132 0x177c12f821b047a 0xfbc17082248457) (w 0x88c59985790826 0x2a32111c25f092e 0x13440c280d90472 0x934111889109fe)) (q (w 0x207c11d82110456 0x8f410d824504ca 0x39c06d891f1446 0x224c12f802f1132) (w 0x86e2ef85dd112a 0x74424e8ae31285 0x1eb2111c0c51032 0x194414886450536)))) (q (q (q (w 0x7740a981a70312 0x1f4c0f28171046e 0x3143138211111a 0x2a340a184b904be) (w 0x47c3b341538bbe 0x3cc24e811d12ea 0x177c44a82e10192 0x27c38f85a2823f)) (q (w 0x15d42bc83cd0466 0x6f40bd8505032e 0x88c0a98099023e 0x8c26884d709b2) (w 0x17a410982510286 0x224c3e9883b005e 0x84410d85bb112a 0x39c38480c50cda))) (q (q (w 0x177412f80db1446 0x76c445411f8bbe 0x293c3ea810f0826 0x97c01781570bbe) (w 0x3944b181538bba 0x12740e8417184d2 0x9340b88a8d0e22 0x206410885dd1126)) (q (w 0x5c62ef825f018a 0x185c30980f50f59 0x72c01f80990a4a 0x1c2444687d31076) (w 0x2c944a1403f81ce 0x10414c822f007e 0x189c40c814b03a2 0x19b412a817304d2)))))) (q (q (q (q (q (w 0x54c546403f818a 0x50c26884d9007e 0x47c134817104aa 0x86c44a8893005e) (w 0x258c062866d0422 0x177c2ee825f01ca 0x1060c280d8807f 0xc6c49084fb151a)) (q (w 0x224c2e985d509b2 0x163c073891f0436 0x84401f889106ae 0x177c2ee80db1446) (w 0xfe4051409984be 0x32426c81b30982 0xfe420880a281b3 0x47e06483a105c2))) (q (q (w 0xeb45f680cf0d55 0x3443c440cf8146 0x47c26084dd019e 0x2a3439880d90ba2) (w 0x84c1288a05013e 0x163c1e6809904d2 0x224424b83570af2 0x19b448f8a23007e)) (q (w 0x84406280e701b6 0x20ec447825f0496 0x2254449883d111a 0xfe10d85df0bba) (w 0x90a04cc13702ed 0x39201fc5df007e 0x135c17087f30d6e 0x97c20985dd005e)))) (q (q (q (w 0x13ea067c03f0146 0x1062ee831b0082 0x44400b821102b5 0x17742c785ad0eb6) (w 0x5e12f83a70bbe 0x39435b83a70139 0x1ac507409d8826 0x3662ee8247004a)) (q (w 0x71c06c81ef0341 0x56c10880d3013a 0x206406a87150bbe 0x1adc3f982e1018a) (w 0x97c01f85dd01ca 0x2af204ec0a30826 0x55429280d38656 0x8541058adb13a2))) (q (q (w 0x20a441588270d7a 0xe9c04e881d0af2 0x5f40738a730dc2 0x104c01f80e50d6e) (w 0x177406a87150306 0x1d6c2ef825f0146 0x10427d8a8d026e 0x5c2e984d90636)) (q (w 0x97c051803f019e 0x844068805a802f 0x39435b83fd04d2 0x16e546841304be) (w 0x554292821501a5 0x73456d89d10226 0x20ac413815b0d7a 0x1b841d3805b1052))))) (q (q (q (q (w 0x1adc0be80e714e6 0x60c209803f01ca 0x28c2ee80d50e2a 0x27654685df04be) (w 0x1af44e884bd0041 0x20a43e2882702b6 0x29cc2ee85e900b6 0x274546825f01ce)) (q (w 0x35438a818302fa 0x39435b87f30bbe 0x104c12f803f074e 0x12fc3c840218146) (w 0x9a440e80d10426 0x1fcc06a871512ce 0xe9c07286b707fa 0x16e051841304be))) (q (q (w 0x17744af813302b9 0x3dc40d81c90bbe 0x1adc3f982e1104e 0x8402d825f01ca) (w 0x2c0518413007e 0xbc00b89c909a2 0x1db200bc5dd04be 0x104c46388a10b2a)) (q (w 0x76a010c0e512c6 0x3944b184130bbe 0x180422980aa80b7 0x20341558541013b) (w 0x16c1e58287050a 0x1734215842d0826 0x282c403405b802e 0x18041d081f3156e)))) (q (q (q (w 0x15042bc83f50192 0xadc1088c470556 0x2c14382851042 0x210444f896f05be) (w 0x10b42ef825f00b6 0x259c2e682690856 0x5c2ee80d50e2a 0x2643ad40218042)) (q (w 0xe5c3ae405b84be 0x2664158821020e 0x41c055845b04b1 0x74454640cf807e) (w 0x1ebc2e980fb0082 0x228c4b785750b1e 0x26401f8211019e 0x177406a87150826))) (q (q (w 0x86010805b04be 0x228c4328c05035d 0x177401f80cf114a 0x8426b8a1705c2) (w 0x97c0178413002e 0x8440e840178bba 0x10607d81ac8043 0x2b3a02dc4650301)) (q (w 0x4ec12580570512 0xbd44454099826a 0x34e06b844a819f 0x1eba06cc3a705d5) (w 0x10205dc8650176 0x1de43c5878908b6 0x3de38a80d48083 0x292088c9970501))))))) (q (q (q (q (q (q (w 0x28ac43240a592d2 0x47e3a987688227 0x1bac5a082410011 0x392099c1fb03ee) (w 0x82453b41379276 0x55629080b482a7 0x1eca0adc3810245 0x36c1d389bd06a6)) (q (w 0x1f4400f803f04be 0x4e409f813d0966 0x21a4170806282bb 0x12c44578621099e) (w 0x2ccc45f40638966 0xb7405e83db05c2 0x12d425b809c82e3 0x18c24b81710826))) (q (q (w 0x177445980e70d46 0x22dc06a86e1007e 0x177c12f84b3003e 0x3ec3d9406382ba) (w 0x97c031829902f6 0x2094259801f007e 0x4b43d9401f8016 0x36c4de80c30e6e)) (q (w 0x5e444780c50c4e 0x7c3fb80431166 0x18e09f813d0272 0x9a41a8805b0f65) (w 0x4f4031801f0fee 0xf1a02dc139027e 0x1b440c785750dbe 0x22cc2908155092e)))) (q (q (q (w 0x129c22c888f0bca 0x7c3fb88430fb6 0x18c06187030422 0xd7c0a480d50e2a) (w 0x12c4259814309a2 0x209409f8139027a 0x27c30c409d8016 0xa840cb8579025e)) (q (w 0x54c0aa84970b32 0x210c3ed84a702a2 0x1c5400588250422 0x1a0c1ed409f81aa) (w 0x27c45985e5111e 0x13441af8149013a 0x8c25884b30286 0x209402d8c470426))) (q (q (w 0x2c03180c50cda 0x4f409c801f0fee 0x4a43c04023827e 0x13441af8023117e) (w 0x12c402d82130286 0x1c9400f88250966 0x31433680630186 0x4e409f800b027a)) (q (w 0x1794050888e8047 0x2f7c1af878d1166 0x26741c081e5151a 0x8c45b856116fa) (w 0x12cc25880c51032 0x1fdc0058825096a 0x4fc09e8139003e 0x24d4164401f913e))))) (q (q (q (q (w 0x28a011c01f00a6 0xb841d080c9026e 0x11241a140538812 0x2c4032804280b7) (w 0x2bbc4b840638676 0xefa032c19d0bba 0x16a04ec2d90662 0x2c4071809d00c6)) (q (w 0x3ec221405b8016 0x1eba031c88b0f5e 0x22ac011801501e2 0x97c162888b01a6) (w 0x562028409017a 0x102408d815b06f9 0xc7c12f80151316 0x11242028409017a))) (q (q (w 0x15c641401580b6 0x27621e84ba8047 0x41c401845b04ed 0xe04011809d00c6) (w 0x1a2c07286c106fa 0xb6401d834300fa 0xc7c1d08449002a 0x34a00ac05b0812)) (q (w 0x5419d833f00ca 0x2c41d0805b01ba 0x46c1bf4015863e 0xb200ac01500a6) (w 0x2bea011c0430e02 0x7c555402d803e 0x14e00f8c0c8077 0x306202dc01f0d35)))) (q (q (q (w 0x7c3e44063803e 0x1a600f806880cb 0x7aa004c01f0011 0x7c099409d803e) (w 0x27e1068178803f 0x222c0a3821102f1 0x2c410812d0546 0x285c00980028163)) (q (w 0x15c12f802f0422 0x21943d780b11156 0x50c1b481cf00ea 0x1b0439b88190c4e) (w 0x39406180c502be 0x7f454687690326 0x2c41088a303ca 0x184c14d8b448027))) (q (q (w 0x84407c80f5028e 0x34e0a2814b0042 0x1f5c05888ab04be 0x2c410889d107e) (w 0x97c45540b1951a 0x24a071c88b186e 0x5e4071409381a2 0x2d2c0a340e39146)) (q (w 0x2c407182110426 0x3943608a8d1146 0x30c39b80d512ce 0x2c41080c50c4e) (w 0x4b444540b18f5e 0x1b0439b8627013e 0x208407280c3018a 0x22ac04fc2a30016)))))) (q (q (q (q (q (w 0x2c41088a30132 0x2a82071c2690162 0x134528805114ae 0x19c00140f18346) (w 0x46410980930172 0x77c0a186f30236 0x3544b380f103ba 0x1944fb823f1152)) (q (w 0x1cc43c580e300b6 0x2c410884104d2 0x16e00980b10f5e 0x34410280c70005) (w 0xa641068253049e 0x1b7427687a68127 0x24c513805714ba 0x1f6406a80c512ce))) (q (q (w 0x19fc03d811b0232 0x20840ee81df0286 0x16c3c582b50016 0x5aa049c0130162) (w 0x2c02b8a5d00fe 0x8440bc80ce80ff 0x19944b68291052a 0x50c03f8a2704a6)) (q (w 0x134528805114ae 0x24c0c481a3000a 0xa64058800b1042 0x136009805b056a) (w 0x22ac0078a27013d 0x4d415581b90f4e 0x1ebc02d82b5009a 0x208445180130162)))) (q (q (q (w 0x5e40eb40138016 0x77c0a1806b0426 0x3544b381dd1342 0x136451800b1042) (w 0x295c080825f0175 0x76401682530426 0x2c41088410286 0x22ac24a86d6805b)) (q (w 0x75c17085df09ae 0xb40f0806b0712 0x394352876910ca 0x62445280d512ce) (w 0x34404e8002805b 0x7840a182530192 0x259c3c5802d010e 0xb6005882101aa))) (q (q (w 0x94c4c7803b0519 0x21c0f0814302d6 0x295c0bc81048077 0x5ac1298213000e) (w 0xa028c14303b2 0x75c2508131036e 0x78403580810236 0x228401d886500a2)) (q (w 0x21040268199005a 0x39435287690f16 0x2c41080d512ce 0x4ec4518013114a) (w 0x5e43e1402d826a 0x21940358213012e 0x7744d081df0286 0x1a944b3802d01e2))))) (q (q (q (q (w 0x2c41080e501aa 0xb64518013114a 0x222c085804f043d 0x2c4108841025a) (w 0x248c287403b810e 0x78c0f28189062e 0x344129814303c2 0x1cdc541803b0006)) (q (w 0x36c36089670c4e 0x39406a80c50186 0x2c41088ab0a52 0x2294043878b0f5e) (w 0xe4462f403b9146 0x2bc06a8a5712ce 0x2c410825f0422 0x4c01d404d810e))) (q (q (w 0x7942dc403b809a 0x228c00988a5005a 0x22ac01d88650ed2 0x18640378094809b) (w 0x14940ba812f00be 0x311c04182130196 0x1c0c113825f006a 0x9415b863312ce)) (q (w 0x7d407280d50186 0x22944c981e503f2 0x21940268013005a 0x1ebc3c587690076) (w 0x228c44e883f0fae 0x2db2016c00b1042 0x7e401282b709b2 0x289c1348a4f03ca)))) (q (q (q (w 0xdd4016800b1042 0x186201ac013114a 0x55c09788a10c56 0xadc02280f5031e) (w 0xa64154817b0522 0x9bc1358035056a 0x289c1ba878b0ed2 0x293c44e883f0fae)) (q (w 0x1a9401682690f5e 0x2294062862701ca 0x84401788a30026 0x29ea01ac00b1042) (w 0x27a201dcc6902c2 0x43c2d6801711f2 0x21944bf803b056e 0x289c12f8211006a))) (q (q (w 0x293c00980c50c4e 0x9a400588210392 0x30e412a4017805a 0x3cc1488a570312) (w 0x3140bd89670c4e 0x2084151821101aa 0x1ebc00b88ab0016 0x229201ac1c912fe)) (q (w 0x262c00982a302a6 0x22ac451803502f2 0x1a4a01ac7af002e 0x22944c985f1031a) (w 0xd9445180130546 0x5c4558269006a 0x2c41087af144e 0x64c0e24017805a)))))))) (q (q (q (q (w 0xb615f82bb151a 0x20fc20c811107f5 0x18403f838110b2 0xae404389a103c2) (w 0xd612581fd057a 0xee5a680151911 0x20dc04e80d700b1 0xd60fe8085006a)) (q (w 0x1a940c48a8506dd 0xd441980e5038a 0xaec15c802d03fa 0x192016c501057e) (w 0xd60fe800f1002 0x11615e82bf1261 0x13601680431099 0x217441d87510f49))) (q (q (w 0x1c6c31385dd0bca 0xb44268211008a 0x3dc022402d809a 0x39a026c043008b) (w 0x534263804f923e 0x147c0fe856280a3 0x29cc260850b09b2 0xae406a80e70dc2)) (q (w 0x13442682bf0576 0x1fea02cc02d1092 0xb4424805900a2 0x2172016c2bf0572) (w 0x39c5398af504be 0xaec022804d109a 0xb60168851057e 0xb6016800b102d)))) (q (q (w 0x25c2013c043004d 0x1202022c0dd01ae 0x136055810708b6 0x1240088387023d) (w 0x2bdc2c580a680a3 0x16e20d803080b3 0x12141188305035d 0x24e401b405f805a)) (q (w 0x254c2ef88da80cb 0x250a037c8a51326 0xb3c38840818442 0x20ac10887b901a6) (w 0x3544bc89670016 0x22d43f48a8d01ce 0x4042f288cf02f2 0x83805a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9187564043225575850098),(1,14362787926),(4,9187564043223227007144),(5,183),(7,1121528813870055599),(8,138552290320472),(9,16175153248),(10,14161666199),(11,15704907872),(12,616566985978876820285555712091),(13,544999332492271641),(14,4612203982968177786906),(15,9187564043225642967215),(16,517972784711065626),(17,1099004767009914994),(18,62129386946608),(19,968387731620257906),(20,108208048306936699987476518),(21,1117021358501748763),(22,67),(23,15705333875),(24,193520556769360),(26,1121528814138876079),(27,193520556802136),(28,139104933027954),(29,127008090284239),(30,132502896558222),(31,16980508762),(32,119854485659672),(33,1925234),(34,1135025313731919996),(35,262473514573408822846990909467),(36,138552827191376),(37,130304208887976),(38,8855419053355559485469),(39,359),(40,9298122896726079234127),(41,1085484072456282306),(42,53332488609809),(43,16980582641),(44,5111783787106126027693491100188787),(45,1585320400987488281),(46,199018853261347),(47,960673812940915499691307376719),(48,72845455409661261185933454),(49,98967926202510),(50,12987588811656377671768),(51,118211661160562),(52,69823804979456633566838958),(55,1080984320917504029),(57,75264524642109966758838415),(59,463914196019830795),(60,4169446099150908809245),(63,75264524655593275434262662),(64,58827093696526),(65,1080984318770307184),(68,1121528813869965393),(70,8486475169637500305608),(72,1657386792527921232),(76,139104395567159),(78,1040449725315539094),(80,68725987041360),(81,1753174),(82,190771777732688),(83,9298280537014675341427),(84,981902925864427635),(85,6510313560),(86,127007553347719),(87,30790016974870),(90,517973337956999210),(91,1010265462141132823407404638274),(94,8043753311868605218931),(95,118761685901447),(96,563012082338488349),(97,413),(98,432),(103,14630518811),(105,2332742053813929878440041985097757),(106,420),(108,6937391256114866212516770131591240),(109,416),(111,1116961434783064092),(112,118207567044691),(114,428),(115,424),(116,1139543209292456105),(118,114860719424487788796141597),(119,623997044324487282064853745838),(126,9187460451637516640371),(131,6510280784),(132,132502963167313),(135,139104932790453),(137,117661569327182),(138,8597218685024632193230),(139,119860592648280),(145,6510313552),(147,9298280541962477576307),(149,1135044010798555251),(150,114860719424487788259270685),(160,932345739924947091),(163,58827899027503),(167,53332421509149),(169,563012083009683516),(172,2008094739883495912427413026521098),(173,14026547292),(175,26391433527334),(177,206716307021912),(178,4026875930),(179,1053939081573400742),(180,68725987016733),(181,1035927981128999046),(182,53332220174353),(183,1585403422101479516),(188,1794162),(189,63225945579546),(191,12765628834750780792858),(195,66527433523256),(202,9298276038364058419375),(205,1711436585126035485),(207,463901001343385614),(210,50583642456090),(212,118761685409906),(216,569518312498405754068088193139),(218,124523344187269095199424524),(221,136903694655602),(222,63225609928730),(223,563012079183962138),(224,1932092624492707862),(225,136904768397426),(233,69823841881953629843873906),(234,623997044324487282064853688491),(237,1585386923185938520),(243,72543592777012249463816279),(246,1139547051676876889),(255,30239925518358),(256,9298244509315087335593),(257,94015962144794),(265,1396179110161997862),(267,128657222615129),(268,968354193495605302),(270,4612100399626388389917),(276,1080985420496978062),(278,1080981565830078553),(280,117269494288334069109948482),(282,369),(300,131947905556508),(302,119861196996743),(303,2072690),(315,16643727388),(318,62128917250127),(334,9150670554525783621741),(357,14794739153262386675778),(374,827042477460455760500823244872),(383,1035941177416278150),(395,563012083009585200),(398,12322906976431257542726),(406,120410416005259),(407,262473514573395310948597170186),(425,1558298803491717149),(427,916146359274931756155043266610),(428,129206576603275),(458,131953073061937),(490,138553095847963),(491,118761685377159),(504,9298244509316563935374),(506,11437765008663691845682),(507,1585329197751664719),(522,119853277749264),(523,12987070839973862924305),(546,1121528813870399654),(570,9187577558973267247304),(575,277331515939597768003812868140),(577,118761685573767),(605,136354072330330),(624,2454431560583041301546289728946210),(638,1117020816129196200),(660,1135039063197065312),(671,8855473083357954695207),(673,13577312604388730871887),(714,1585329197751664657),(720,1049465169229701254),(781,15089733908562725388294),(782,15089887040847405711394),(787,3547451),(803,100953275899619970961244239),(809,4125806661722910743014263376384913609589063714),(810,117654254460956),(822,3547447),(831,8633868956249298886791),(832,3187015),(841,563012083009781840),(850,3514703),(854,1080944184179867760),(859,3514711),(862,1053942371987087403),(864,3514715),(866,80273610948636),(873,1053922586415644778),(875,563012083009732650),(880,3449191),(906,3449203),(913,68725987041368),(927,13893132463),(936,1414199008578387997),(944,126458467762203),(966,11142315362309238030383),(975,126452226637885),(979,8486322025807343861928),(998,927821796849270862),(1006,123314123386405014953541657),(1017,12618090910408166268998),(1020,136345952133148),(1023,136904768684201),(1025,1117012560865607769),(1036,3547439),(1087,9298212975316300472413),(1110,132502963200105),(1142,29922832695026112912244742),(1150,136354877718617),(1151,136355548889177),(1165,1080990361252012113),(1167,3481959),(1168,108203104088588605979025455),(1179,11142297321521979711530),(1180,1080983764853334109),(1187,1558298803491651613),(1193,68725986951197),(1197,104580053358461655569883162),(1201,3514721),(1202,136343267500048),(1206,3416379),(1208,1134987379708313724),(1214,138553095626845),(1217,1053910490579599466),(1218,131955757547609),(1221,16913219677),(1223,96768768532615),(1225,16107814993),(1228,3416445),(1232,113811266068650),(1238,113811198787734),(1239,132503769120943),(1246,3416411),(1295,16644751449),(1297,3416435),(1313,138554639843497),(1325,69823804979453883109982342),(1326,9298280541963685331113),(1345,3416427),(1350,1425454),(1353,9335174029561080512725),(1357,2535581007851665260734022372622370),(1372,114363102478511),(1384,1117005963795832910),(1389,13208386729564038815782),(1399,563003285842837578),(1401,132506990739625),(1408,1040449725517127830),(1417,1135020364117319761),(1430,1135043453861503065),(1443,1135043453593067613),(1447,1121528814205984976),(1451,1135020362305347662),(1453,1135039055009685597),(1458,1135024762163830873),(1468,1666466560019808338),(1484,1666456664415027250),(1511,921139219441970303187357958226),(1514,127008090284167),(1519,8560329705972183711912),(1556,120408737923126),(1557,8486322025257252274310),(1558,1053938531213361290),(1571,1396179110161997846),(1601,138554170359923),(1613,1135039612953878697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2253970 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x324616814303fd 0x179400689ad010e 0x5e410880830202 0x4040a08082801b) (w 0x1ee4037800d1056 0x1be1d3821c801b 0x220c4c2800b03cd 0xe845cc4083801a)) (q (w 0x2292042cb0114b6 0x84c12a80eb00ca 0x1c54680850a7e 0x30c36482110f2a) (w 0x36c51180c50cda 0x30aa042c00d1056 0x21c04e80f30406 0x1c4158085135a))) (q (q (w 0x6440ac40078016 0x67c12a84c70316 0x1ac29f826f04d6 0x26b408e8a8d07ea) (w 0x1e5404d82050166 0x20ac20882e1118e 0x39c48f80c50cda 0x1c0338b01004e)) (q (w 0x229439188da80d7 0x163c00d88d90072 0x104c3ca806b0046 0x2c04013882b0352) (w 0x3444a800700ce 0x236c09688ce800f 0x1cdc041825f0086 0x39436080c50c4e)))) (q (q (q (w 0x225400380c30f72 0x26140324007801a 0x30c3648023914a 0x1e006800701ae) (w 0x8c03280e106a5 0x8e3dc8895114a 0x9e45289850099 0x39436486c10045)) (q (w 0x1ee401380d70186 0x186a003c00d000e 0xb4165400d805a 0x9e0168a9a8047) (w 0x11fa01cc02d09c1 0xb43ee404d805a 0x1ae01680b680cf 0x34a041c02d0461))) (q (q (w 0x19fc0b3402d805a 0x8a40918012810b 0xcb400a845108a6 0x179419e837b0702) (w 0x804521407d80fa 0x1f6081807c8127 0x1e8c41882a302c9 0x13c56d40958d7a)) (q (w 0x3942b881c0809f 0x9cc068801b015e 0x13b400f80588037 0x9a40a1824e803f) (w 0x1efc06f87b880b3 0x20604088a2812f 0x103204dc14f1125 0x30b204ec3b901ae))))) (q (q (q (q (w 0x16002848307ae 0x24c00f816b0079 0x1edc06088cf03fa 0x1b4c03e807b10da) (w 0x177c46a8005013a 0x85c21488d302f2 0x163c9800b0826 0x7f40ea807303bd)) (q (w 0x1ce0b487b6803f 0x1600285df11aa 0x1ee0838109030d 0x224c055845b0f6d) (w 0x12c3d3409f800a 0x6400081bb0ac6 0x15c52e89831906 0x224c005854703fa))) (q (q (w 0x26c3db400191a6 0x4467886d070a 0x104c10b87930852 0x5aa00cc005013e) (w 0x2c24185a10ffe 0x43c20b88d48097 0x12c0f080630ede 0xec06186c9010e)) (q (w 0x234c00088cf0032 0x27c20982170852 0x600288930f26 0x10ac034802f03a5) (w 0x16000800b0076 0x84412a80eb03b5 0x17a44c1825f0426 0x23140a685bb0f26)))) (q (q (q (w 0x19b406186c91052 0x140008a8d018a 0xb8401440198016 0x54129840b04d2) (w 0x11c57740158192 0x5420683a1034a 0x2842098421084e 0x6446a887f0e46)) (q (w 0x31406a866d0dc2 0xd943c988b11126 0x2a3400288c5029a 0x6600588290002) (w 0x103c1dc82f70da5 0x52014c07d081a 0x31406a866d0dc2 0x104c03940158052))) (q (q (w 0x14462814d002a 0x2c4148001151a 0x177c46a40058032 0x1600c8005002b) (w 0x1dbc1cb80731305 0x6610b85bb020e 0xe1c3b74005800a 0x9f403589828053)) (q (w 0x33406580eb001a 0x1dc108821304aa 0x1f944628179029a 0x1e4c00588291162) (w 0x30c364886d0b76 0x2a3400280c50cda 0xbc0bc400d8002 0x11e005805701de)))))) (q (q (q (q (q (w 0x9401381e90ca5 0x9ac2eb84d90a86 0x844623826904de 0x40c32381790192) (w 0x109c04e8bd50da6 0xfdc1c284130842 0x3425c8047119e 0x1c0c3528a230cda)) (q (w 0x39406d80c50d92 0x20a445887e50186 0x21b42dd87930016 0x640008a8d000a) (w 0x1edc014809a8003 0x6002886d0002 0x10a4449845b0155 0x1e4c3db800111a6))) (q (q (w 0x140b48014800b 0x1edc00088d30852 0x1a0404140018f26 0x1adc3f9830301b2) (w 0x1607280ab020e 0x22f2006c1e500f5 0x12b42a1401582c6 0xd3404840198956)) (q (w 0x8d400c40278a46 0x11e54980bc8053 0x1742025c42d024d 0xe845bc4063822a) (w 0x1fd2034c08d08ea 0x48409287e50dae 0x21b409687a880d7 0x1ce4cc89bd12da)))) (q (q (q (w 0x2c017801f01dd 0x4451401f80ae 0x1de3cf88cc8003 0x1ce431807310e9) (w 0x64c3c6808f033d 0x20e054825c80f7 0x1ab43e680c10d89 0x1a4c5e7408f92e2)) (q (w 0x18c2e883a109b2 0x1a0417640918b76 0x1da403a80808137 0x19203aca8d072a) (w 0x106c020406583b6 0x1d4425d40418146 0x1d443b3409f965a 0x1d4444a40a18eee))) (q (q (w 0x844050839711b6 0x314091862704b2 0xec47e40a992fa 0x1bc3c440af8826) (w 0x25f432a841b16ca 0x17942ee80a880df 0x17740df88aa8163 0x1ebc10885e5019e)) (q (w 0x66a058c0b1114a 0x2ae454640b388ca 0x251c1c08021063e 0x200c3fc814f01f6) (w 0x53a05bc0e50d82 0x125c44887b51236 0xec23a858f0aea 0x10406a871501fa))))) (q (q (q (q (w 0x19420980b70422 0x407289630bbe 0x1484059403b8162 0x2fc4b886c50083) (w 0x1dda032c07d013a 0x2ac2ca825908ca 0x258c0328413020e 0x196061873701ca)) (q (w 0x1ab40b48413017d 0x19400387b911b6 0x1043bb400780fa 0x8b40b44065872e) (w 0x12412c806511b6 0xec39b80a9000e 0x1e05880010186 0xe540c9802d02bd))) (q (q (w 0x1f5c3d78017151a 0x2c40008007113a 0x25c0608b2c800f 0xee2f280ce805b) (w 0x23fc04bc079007d 0x41c00087f915a2 0x2e600389930162 0x264c3d4814f007d)) (q (w 0xb84023403f800e 0x104c3d68655063a 0x163c1d08062808f 0x125c1ab80a30af2) (w 0x1e43c4889100b6 0x1a9410885df008e 0x35438a80e512c6 0x26a023c1070826)))) (q (q (q (w 0xc9402f805b084e 0x258c35287ad0ef2 0x25c083812301ca 0x6402384b90bbe) (w 0x2c406187030002 0xfc05c80071326 0x642ef89388033 0x6600389930246)) (q (w 0x136403482d5014d 0x1efc3da8693092e 0x1c742c78090807f 0x109c24b80230aea) (w 0x254c231879b119a 0xf4406a8715007e 0x2d6c01680490826 0x8e0918b57020e))) (q (q (w 0x7c4033826b0c39 0x94013879b0eee 0x5cc2eb84d90d26 0x324623825504d2) (w 0x2f5404781030c8e 0x1ac016809d0046 0x2d5c5ad82110052 0x104c00c80490152)) (q (w 0x44c98123020e 0x31433680e50d4a 0x2c400380c30e06 0x5c03a88648033) (w 0x1e00380b10032 0x1c12f40198086 0x105c0bc87ac8047 0x226a012c7bf0eaa))))))) (q (q (q (q (q (q (w 0x1940a7804102f2 0x258c01280c30e6e 0x5e444a402581ca 0x943dc88db025a) (w 0x30c36086270e6e 0x1c01180e5018a 0x23b2003c0190002 0x514103820f036a)) (q (w 0x51c045807100da 0x20418b815f0dae 0x14a415181930186 0x1da43d780231156) (w 0x229400b8a8d072a 0x1e00c8001000e 0x1fe423285e5013d 0x3143138211165a))) (q (q (w 0xdc2f2898a802f 0x5c00cc0e512c6 0x256a00bc5dd0086 0x8e44d83d5008a) (w 0x963bc80ed0f11 0xe8407f832f15dd 0xe3406b840d12b6 0x1ec43aa87ad0d8a)) (q (w 0xa440d5804c804f 0x28415180b3071a 0x8c0128421004e 0x48c1c0830b06b2) (w 0x151c2f280bf12fa 0x39436083650a02 0x30c39b80c50c4e 0x179403740238826)))) (q (q (q (w 0x6410880230146 0xf200cc5dd000e 0x9a46234023810e 0x103c1ee80c90baa) (w 0x19b4209808d0362 0x20c17f80c50022 0x1c00b804b0bca 0x44a012c0190bba)) (q (w 0x94051801100a2 0x6602185dd0032 0x25f4289815b169d 0xd409585e517be) (w 0x10c2ee801709da 0x5e003800b0032 0x18200cc1fd1341 0x9600581fd010e))) (q (q (w 0x2a34010807b0ec1 0xc420a8381004a 0x20642ef80b7006e 0x407280c512c6) (w 0x9e00b800700ae 0x24dc4b2800d0ee9 0x2064083819300f6 0x9c12f400d818a)) (q (w 0xa60128a8c804f 0x65404983f109f9 0x2cb2016c1fd010e 0x3405a85750bda) (w 0x64c06a8715092e 0x51c03b8211028e 0xc6108802d151a 0xcc024842b081d))))) (q (q (q (q (w 0x1fc1c08053131e 0x1cfc0118019004a 0x794456401983fa 0x64c3c68921016a) (w 0x2a340a380770047 0x410880310032 0x1b840628819000e 0xc600b802701aa)) (q (w 0x24c232829d0335 0x340f28b2d0ff2 0x1cdc06288190f1a 0x5a4466400d8186) (w 0x2a3400687b511fa 0x9c0038001005a 0x4b43b3400d802e 0x2242016c7770eaa))) (q (q (w 0x1ec3da88cd025a 0x25f45468123005a 0xc400681790032 0x1b0440c86270e6e) (w 0x407280c50186 0x3600b8027000e 0x13c231826d0071 0x1fe41e8818f0056)) (q (w 0x41c0bd829111fa 0x147c1c0829900ba 0x3a45798569135e 0x50c0b585a10426) (w 0x2c0fe8167010a 0x189c33680990002 0x5bc06d8a83018a 0x15c10880e512c6)))) (q (q (q (w 0x660068017000e 0x51c011810d0f69 0x400c8a8d0042 0x35437080c51032) (w 0x844072896302de 0x3400b800700ae 0x9dc0b687a88033 0x6412f40238eaa)) (q (w 0x2cb4232816e8033 0x232013c0110046 0x125c02585790742 0xae20987b50caa) (w 0xa8c0868b130245 0x31431381bd0522 0x24c3d340318422 0x64c54681fd0016))) (q (q (w 0xc401540338312 0x35438a80110422 0xb402a80728023 0x31431380db12fa) (w 0x5e4015c0c30e6e 0x258c01380330022 0x3400c80e50d82 0x3600b8001000e)) (q (w 0x1eb2008c0af143d 0x28c08680050bbe 0x2a3452d8021028e 0x41c1c080ad004a) (w 0xd9400880150156 0xbc25c80010016 0x8440618725002e 0x1c006825f00ae)))))) (q (q (q (q (w 0x7b42ef8116800b 0x14011816f08b6 0x1c02b80e512c6 0x111402c800e800b) (w 0x2c017821101de 0x43400d8778801f 0x296c01081470146 0x940178211151a)) (q (w 0x2d1c1c08179015a 0x4405581071316 0x1425c80010016 0x460038017001a) (w 0x25f400480890245 0x7c27681790386 0x1c0028c9b0022 0x9a004c017001a))) (q (q (w 0x5e2008c0e512c6 0x1b04336802b001e 0x2400880e5018a 0x3400380050002) (w 0x17740094001802e 0x10c01d817a800b 0x1445582a30026 0x600380010f5e)) (q (w 0x16000800b1851 0x116c07d801d0085 0x207c2ee88310546 0x1e8c4108829000a) (w 0x20ba002c0010016 0xe5c214882b00ae 0x116c005814f0156 0x1e8c41085df103e)))) (q (q (q (w 0x2c000877f0eba 0x27405f8218800f 0x5a4209841b0006 0x1e8c003883100fa) (w 0x2c00088210efe 0xe04014882a8007 0x14044a98153012a 0x20c423282a3000a)) (q (w 0x207c07d8821000e 0x2c00087a30006 0x177c4a988308007 0xc40d83870f46) (w 0x2c00088210eba 0x116c052817e800f 0xe1c003881f01f6 0x1d7400280031036))) (w 0x2c00088210f46 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h29 h31 h55 h59 h79 h80 h96 h125
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2253970 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4023,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u96 Z1226 96),(R Z2196 u59 59),(R Z3229 u128 128)⟩,⟨⟨(R u79 Z343 79),Z4119,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u96 Z1427 96),(R Z2404 u15 15),Z3620⟩,⟨(R u79 Z657 79),Z1796,Z2700,Z3823⟩,⟨(R u82 Z1000 82),Z2011,Z2946,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4041 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1283 u93 93),Z2236,Z3333⟩,⟨⟨(R u1 Z423 1),(R Z4135 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u29 Z1509 29),Z2537,Z3683⟩,⟨(R u18 (R u1 Z836 1) 18),Z1854,Z2755,Z3849⟩,⟨(R Z1071 u93 93),Z2064,Z2990,(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4086 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1329 82),(R Z2300 u61 61),Z3456⟩,⟨⟨Z472,Z4151,Z472,Z472⟩,(R u98 (R u65 Z1689 65) 98),(R (R Z2615 u55 55) u59 59),Z3739⟩,⟨(R u82 (R Z916 u66 66) 82),Z1901,Z2799,Z3878⟩,⟨(R u82 Z1119 82),Z2114,(R Z3092 u59 59),Z3981⟩⟩,⟨⟨⟨Z262,Z4103,Z262,Z262⟩,(R (R Z1389 u95 95) u123 123),Z2343,Z3553⟩,⟨⟨Z558,Z4167,Z558,Z558⟩,Z1746,Z2655,Z3787⟩,⟨Z962,(R u98 Z1948 98),(R (R Z2906 u119 119) u128 128),(R Z3905 u72 72)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),(R u127 (R u125 Z3161 125) 127),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4027,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1239,Z2211,(R u63 Z3266 63)⟩,⟨⟨(R Z349 u72 72),Z4123,(R Z349 u72 72),(R Z349 u72 72)⟩,(R Z1444 u76 76),Z2456,Z3637⟩,⟨Z678,(R u34 Z1803 34),Z2719,Z3829⟩,⟨Z1023,Z2021,(R u125 Z2957 125),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4045,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1290 18),Z2242,Z3341⟩,⟨⟨(R u65 Z440 65),(R Z4139 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1539 96),(R u34 (R u18 Z2551 18) 34),Z3697⟩,⟨(R u82 (R u65 Z862 65) 82),Z1868,Z2762,Z3860⟩,⟨(R u18 Z1081 18),Z2077,Z2995,(R Z3949 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4091,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1337,(R u125 Z2319 125),Z3491⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,(R u34 Z1719 34),Z2624,Z3758⟩,⟨Z926,(R u34 Z1910 34),Z2870,Z3882⟩,⟨Z1129,(R u34 Z2119 34),Z3111,Z3991⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z4107,(R (R (R Z299 u66 66) u72 72) u78 78),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,Z1394,Z2361,Z3577⟩,⟨Z574,Z1768,Z2671,Z3799⟩,⟨Z966,(R Z1981 u55 55),(R (R Z2910 u119 119) u128 128),(R (R Z3909 u72 72) u112 112)⟩,⟨Z1186,Z2170,Z3177,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4031,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u29 Z1248 29),(R (R Z2222 u111 111) u123 123),(R u63 Z3272 63)⟩,⟨⟨(R Z374 u16 16),Z4127,(R Z374 u16 16),(R Z374 u16 16)⟩,(R (R (R u29 Z1469 29) u31 31) u61 61),(R Z2460 u16 16),Z3644⟩,⟨(R Z693 u16 16),(R u98 Z1826 98),(R (R Z2726 u55 55) u61 61),Z3833⟩,⟨(R u29 Z1037 29),Z2028,Z2966,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4049,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1303 18),(R (R Z2272 u76 76) u112 112),Z3395⟩,⟨⟨(R u65 Z447 65),Z4143,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 (R u80 Z1646 80) 96),(R u98 (R u82 Z2577 82) 98),Z3718⟩,⟨(R u82 Z902 82),Z1880,Z2778,Z3864⟩,⟨(R u18 Z1094 18),Z2091,Z3010,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4095,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1364 u31 31) u59 59),(R Z2324 u111 111),Z3500⟩,⟨⟨Z522,Z4159,Z522,Z522⟩,(R u98 Z1732 98),(R (R Z2642 u119 119) u123 123),Z3762⟩,⟨Z937,(R u34 Z1918 34),(R Z2881 u55 55),Z3886⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2128 34),(R (R Z3118 u123 123) u128 128),Z3996⟩⟩,⟨⟨⟨Z306,Z4111,Z306,Z306⟩,Z1403,(R (R Z2379 u78 78) u112 112),Z3589⟩,⟨(R Z591 u16 16),Z1778,Z2680,Z3805⟩,⟨(R u18 Z971 18),Z1985,Z2922,(R Z3914 u72 72)⟩,⟨Z1198,Z2177,(R Z3199 u61 61),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4037,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1264,Z2229,Z3325⟩,⟨⟨(R Z379 u16 16),Z4131,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1500,Z2511,Z3665⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1837 98),(R u125 Z2744 125),Z3840⟩,⟨Z1052,Z2040,Z2972,(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z159,Z4082,Z159,Z159⟩,(R u82 Z1319 82),Z2291,Z3428⟩,⟨⟨Z455,Z4147,Z455,Z455⟩,(R u34 (R u1 Z1663 1) 34),Z2594,Z3724⟩,⟨(R u82 Z909 82),Z1887,Z2783,Z3874⟩,⟨(R u82 Z1107 82),Z2103,Z3017,(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4099,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1370,Z2332,Z3539⟩,⟨⟨Z554,Z4163,Z554,Z554⟩,(R u98 Z1739 98),Z2647,Z3773⟩,⟨Z951,(R u98 Z1937 98),Z2897,(R Z3899 u72 72)⟩,⟨Z1167,(R u98 Z2145 98),(R Z3123 u128 128),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R Z322 u15 15),(R Z4115 u112 112),(R Z322 u15 15),(R Z322 u15 15)⟩,(R Z1420 u32 32),(R u63 Z2390 63),Z3595⟩,⟨(R u29 Z626 29),Z1791,Z2691,Z3810⟩,⟨(R u18 Z983 18),(R Z2006 u111 111),(R (R Z2938 u59 59) u61 61),(R (R Z3918 u76 76) u78 78)⟩,⟨(R u96 Z1213 96),Z2185,(R u125 Z3210 125),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4024,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1231 u72 72),Z2198,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z344 79),Z4120,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1429,Z2436,Z3632⟩,⟨(R u79 Z659 79),(R u34 Z1800 34),Z2706,Z3826⟩,⟨(R u82 Z1007 82),Z2016,Z2948,(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4042,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1286 u93 93),Z2239,Z3335⟩,⟨⟨(R u1 Z426 1),(R Z4136 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u29 Z1510 29),Z2538,Z3684⟩,⟨(R u18 (R u1 Z838 1) 18),Z1860,Z2756,Z3854⟩,⟨(R Z1074 u93 93),Z2070,Z2991,(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4088,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1331 82),(R Z2302 u61 61),Z3458⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z4152,(R (R (R Z506 u66 66) u76 76) u78 78),(R (R (R Z506 u66 66) u76 76) u78 78)⟩,(R u98 (R u65 Z1692 65) 98),(R (R Z2616 u55 55) u59 59),Z3741⟩,⟨Z917,Z1903,Z2804,Z3879⟩,⟨(R u82 Z1120 82),Z2115,(R Z3093 u59 59),Z3982⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4104,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1390 u95 95) u123 123),Z2344,Z3572⟩,⟨(R Z562 u76 76),Z1752,Z2656,Z3789⟩,⟨Z963,Z1955,(R (R Z2907 u119 119) u128 128),(R Z3906 u72 72)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2158 98),(R u127 (R u125 Z3162 125) 127),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4028,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u29 Z1242 29),(R (R Z2217 u111 111) u123 123),(R u63 Z3267 63)⟩,⟨⟨Z357,(R Z4124 u112 112),Z357,Z357⟩,(R u29 Z1453 29),(R Z2457 u16 16),Z3639⟩,⟨Z680,(R u34 Z1810 34),(R (R Z2721 u55 55) u61 61),Z3830⟩,⟨(R u29 Z1025 29),Z2025,Z2958,(R (R Z3931 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4046,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1293 18),Z2252,Z3380⟩,⟨⟨(R u65 Z441 65),(R Z4140 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 Z1541 96),(R u34 (R u18 Z2557 18) 34),Z3703⟩,⟨(R u82 (R u65 Z864 65) 82),Z1872,Z2767,Z3861⟩,⟨(R u18 Z1083 18),Z2083,Z3003,(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4092,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1341,Z2320,Z3493⟩,⟨⟨Z515,Z4156,Z515,Z515⟩,(R u34 (R Z1729 u2 2) 34),Z2630,Z3759⟩,⟨Z934,(R u34 Z1911 34),Z2871,Z3883⟩,⟨Z1135,(R u34 Z2122 34),Z3112,Z3992⟩⟩,⟨⟨⟨Z300,Z4108,Z300,Z300⟩,Z1397,Z2363,Z3578⟩,⟨Z575,Z1769,Z2673,Z3800⟩,⟨Z967,(R Z1982 u55 55),(R Z2911 u128 128),(R Z3910 u72 72)⟩,⟨Z1188,Z2171,Z3192,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1251,Z2223,Z3317⟩,⟨⟨(R Z375 u16 16),Z4128,(R Z375 u16 16),(R Z375 u16 16)⟩,(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z2461 u16 16),Z3651⟩,⟨(R Z694 u16 16),(R u98 Z1827 98),(R u125 Z2731 125),Z3835⟩,⟨(R u29 Z1038 29),Z2029,Z2968,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4079,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1306 18),(R (R Z2274 u76 76) u112 112),Z3397⟩,⟨⟨(R u65 Z449 65),Z4144,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 (R u80 Z1649 80) 96),(R u98 (R u82 Z2583 82) 98),Z3719⟩,⟨(R u82 Z903 82),Z1881,Z2779,Z3866⟩,⟨(R u18 Z1095 18),Z2093,Z3013,(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4096,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1366 u31 31) u59 59),Z2329,Z3527⟩,⟨⟨(R Z534 u15 15),Z4160,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u98 Z1735 98),(R Z2644 u123 123),Z3763⟩,⟨Z940,(R u34 Z1922 34),(R Z2882 u55 55),(R (R Z3895 u72 72) u76 76)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2131 34),(R (R Z3119 u123 123) u128 128),Z3997⟩⟩,⟨⟨⟨Z307,Z4112,Z307,Z307⟩,Z1404,(R (R Z2381 u78 78) u112 112),Z3591⟩,⟨Z618,Z1780,Z2681,Z3806⟩,⟨(R u18 Z972 18),Z1991,(R (R Z2933 u59 59) u61 61),(R Z3915 u72 72)⟩,⟨Z1201,Z2179,(R Z3200 u61 61),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4038,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1265,Z2230,Z3327⟩,⟨⟨Z406,Z4132,Z406,Z406⟩,(R u29 Z1506 29),Z2512,Z3670⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1839 98),(R u125 Z2746 125),Z3841⟩,⟨Z1053,Z2043,Z2977,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z4083,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,(R u82 Z1323 82),Z2294,Z3437⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,(R u34 (R u1 Z1666 1) 34),Z2598,Z3733⟩,⟨(R u82 Z910 82),Z1892,Z2793,Z3875⟩,⟨(R u82 Z1109 82),Z2106,Z3071,(R Z3958 u78 78)⟩⟩,⟨⟨⟨Z244,Z4100,Z244,Z244⟩,Z1375,Z2333,Z3540⟩,⟨⟨(R u79 Z555 79),Z4164,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u98 Z1740 98),Z2652,Z3774⟩,⟨Z952,(R u98 Z1942 98),Z2898,(R Z3900 u72 72)⟩,⟨(R Z1176 u95 95),(R u98 Z2148 98),(R u127 (R u125 Z3151 125) 127),Z4002⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4116,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u96 Z1421 96),(R u63 Z2394 63),Z3596⟩,⟨(R u29 Z628 29),Z1792,Z2696,Z3813⟩,⟨(R u18 Z985 18),(R (R Z2008 u111 111) u119 119),(R u125 Z2943 125),(R Z3921 u76 76)⟩,⟨Z1215,(R Z2191 u59 59),(R u125 Z3211 125),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4025 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1235,Z2200,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z345,Z4121,Z345,Z345⟩,(R u96 Z1433 96),Z2446,Z3633⟩,⟨(R (R Z669 u78 78) u93 93),(R u34 Z1801 34),Z2707,Z3827⟩,⟨(R u82 Z1009 82),Z2019,(R u125 Z2955 125),(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4043,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1287 u93 93),Z2240,Z3337⟩,⟨⟨(R u65 Z434 65),(R Z4137 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1520,Z2539,Z3686⟩,⟨(R u18 (R u1 Z840 1) 18),Z1866,Z2757,Z3858⟩,⟨(R Z1075 u93 93),Z2074,Z2992,(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4089,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1332 82),(R u125 Z2310 125),Z3488⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z4153,(R (R (R Z507 u66 66) u76 76) u78 78),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,(R u98 (R u65 Z1694 65) 98),(R (R Z2619 u55 55) u59 59),Z3756⟩,⟨Z922,Z1905,Z2805,Z3880⟩,⟨(R u82 Z1121 82),Z2116,(R Z3094 u59 59),Z3983⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R Z4105 u112 112),(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,(R (R Z1392 u95 95) u123 123),Z2345,Z3574⟩,⟨Z568,Z1763,Z2664,Z3791⟩,⟨Z964,Z1958,(R Z2908 u119 119),(R Z3907 u72 72)⟩,⟨Z1182,(R u98 Z2160 98),(R u127 (R u125 Z3164 125) 127),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4029,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1245,(R (R Z2219 u111 111) u123 123),(R u63 Z3269 63)⟩,⟨⟨Z359,Z4125,Z359,Z359⟩,(R u29 Z1455 29),(R Z2458 u16 16),Z3641⟩,⟨Z681,(R u34 Z1811 34),(R (R Z2722 u55 55) u61 61),Z3831⟩,⟨Z1027,Z2026,(R Z2962 u123 123),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4047,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1297 18),Z2257,Z3390⟩,⟨⟨(R u65 Z443 65),Z4141,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1551 u78 78) u93 93),(R u34 (R u18 Z2560 18) 34),Z3704⟩,⟨(R u82 (R u65 Z866 65) 82),Z1874,Z2768,Z3862⟩,⟨(R u18 Z1087 18),Z2086,Z3004,(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4093,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1349,(R u125 Z2321 125),Z3495⟩,⟨⟨Z520,Z4157,Z520,Z520⟩,(R u98 Z1730 98),Z2636,Z3760⟩,⟨Z935,(R u34 Z1916 34),Z2872,Z3884⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2125 34),Z3113,Z3994⟩⟩,⟨⟨⟨Z303,Z4109,Z303,Z303⟩,Z1398,(R (R Z2377 u78 78) u112 112),Z3579⟩,⟨(R Z588 u16 16),Z1770,Z2678,Z3801⟩,⟨Z969,(R Z1983 u55 55),Z2912,(R Z3912 u72 72)⟩,⟨Z1189,Z2172,Z3195,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4033,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u29 Z1254 29),Z2224,Z3318⟩,⟨⟨(R Z377 u16 16),Z4129,(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2488,Z3660⟩,⟨(R Z695 u16 16),(R u98 Z1828 98),(R u125 Z2735 125),Z3837⟩,⟨Z1039,Z2030,Z2969,(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z146,Z4080,Z146,Z146⟩,(R u18 Z1308 18),(R (R Z2275 u76 76) u112 112),Z3399⟩,⟨⟨(R u65 Z450 65),Z4145,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u98 (R u82 Z2586 82) 98),Z3721⟩,⟨(R u82 Z906 82),Z1882,Z2781,Z3868⟩,⟨Z1100,Z2094,Z3015,(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4097,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1367 u31 31) u59 59),Z2330,Z3536⟩,⟨⟨(R u79 Z550 79),Z4161,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),Z3764⟩,⟨Z948,(R u98 Z1932 98),(R Z2883 u55 55),(R (R Z3896 u72 72) u78 78)⟩,⟨Z1156,(R u34 Z2134 34),(R (R Z3120 u123 123) u128 128),Z3998⟩⟩,⟨⟨⟨Z310,Z4113,Z310,Z310⟩,Z1410,(R u63 Z2385 63),Z3593⟩,⟨(R u29 Z624 29),Z1789,Z2682,Z3808⟩,⟨(R u18 Z974 18),Z1997,(R (R Z2934 u59 59) u61 61),(R Z3916 u72 72)⟩,⟨(R u96 Z1210 96),Z2181,(R Z3201 u61 61),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4039,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1277,Z2233,Z3328⟩,⟨⟨(R u1 Z417 1),(R Z4133 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u29 Z1507 29),Z2513,Z3680⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1850,(R Z2749 u119 119),Z3847⟩,⟨Z1065,(R (R Z2059 u72 72) u112 112),Z2978,(R Z3941 u78 78)⟩⟩,⟨⟨⟨Z194,Z4084,Z194,Z194⟩,(R u82 Z1325 82),(R Z2297 u61 61),Z3439⟩,⟨⟨Z460,Z4149,Z460,Z460⟩,(R u34 (R u1 Z1668 1) 34),Z2604,Z3735⟩,⟨(R u82 Z912 82),Z1893,Z2794,Z3876⟩,⟨(R u82 Z1113 82),Z2111,Z3086,(R Z3959 u78 78)⟩⟩,⟨⟨⟨Z249,Z4101,Z249,Z249⟩,Z1381,Z2339,Z3542⟩,⟨⟨(R u79 Z556 79),Z4165,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u98 Z1742 98),Z2653,Z3784⟩,⟨Z960,(R u98 Z1943 98),Z2901,(R Z3901 u72 72)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),(R u127 (R u125 Z3152 125) 127),Z4003⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4117,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1424,(R u63 Z2396 63),Z3602⟩,⟨(R u29 Z637 29),Z1794,Z2697,Z3816⟩,⟨(R u82 Z997 82),(R (R Z2009 u111 111) u119 119),(R u125 Z2944 125),(R Z3922 u76 76)⟩,⟨(R u96 Z1217 96),(R Z2193 u59 59),(R u125 Z3212 125),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4026,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u29 Z1236 29),Z2205,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z346 79),Z4122,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u96 Z1438 96),Z2449,Z3635⟩,⟨Z677,(R u34 Z1802 34),Z2710,Z3828⟩,⟨(R u82 Z1011 82),Z2020,(R u125 Z2956 125),(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4044,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1288,Z2241,Z3339⟩,⟨⟨(R u65 Z437 65),(R Z4138 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1526 u32 32),Z2541,Z3688⟩,⟨(R u82 (R u65 Z859 65) 82),Z1867,Z2761,Z3859⟩,⟨Z1076,Z2076,Z2994,(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4090,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1334 82),Z2311,Z3489⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z4154,(R (R (R Z511 u66 66) u76 76) u78 78),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,(R u98 (R u65 Z1695 65) 98),(R (R Z2620 u55 55) u59 59),Z3757⟩,⟨Z924,(R u34 Z1906 34),Z2859,Z3881⟩,⟨Z1126,Z2117,(R Z3096 u59 59),Z3984⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4106,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R (R Z1393 u95 95) u123 123),Z2348,Z3575⟩,⟨Z573,Z1765,Z2665,Z3792⟩,⟨Z965,(R Z1979 u55 55),(R (R Z2909 u119 119) u128 128),(R Z3908 u72 72)⟩,⟨Z1185,Z2166,(R u125 (R Z3175 u93 93) 125),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4030,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u29 Z1247 29),(R (R Z2221 u111 111) u123 123),(R u63 Z3270 63)⟩,⟨⟨Z363,Z4126,Z363,Z363⟩,(R u29 Z1464 29),(R Z2459 u16 16),Z3642⟩,⟨Z691,Z1824,(R (R Z2724 u55 55) u61 61),Z3832⟩,⟨(R u29 Z1032 29),Z2027,Z2965,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1299 18),(R (R Z2271 u76 76) u112 112),Z3392⟩,⟨⟨(R u65 Z446 65),Z4142,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 (R u80 Z1644 80) 96),(R u34 (R u18 Z2561 18) 34),Z3716⟩,⟨(R u18 (R Z900 u2 2) 18),Z1875,Z2776,Z3863⟩,⟨(R u18 Z1089 18),Z2088,Z3007,(R (R Z3952 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4094,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1363 u31 31) u59 59),(R u125 Z2322 125),Z3496⟩,⟨⟨Z521,Z4158,Z521,Z521⟩,(R u98 Z1731 98),(R (R Z2641 u119 119) u123 123),Z3761⟩,⟨Z936,(R u34 Z1917 34),(R Z2880 u55 55),Z3885⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2126 34),Z3117,Z3995⟩⟩,⟨⟨⟨Z304,Z4110,Z304,Z304⟩,Z1402,(R (R Z2378 u78 78) u112 112),Z3585⟩,⟨(R Z590 u16 16),Z1777,Z2679,Z3803⟩,⟨Z970,(R Z1984 u55 55),Z2920,(R Z3913 u72 72)⟩,⟨Z1192,Z2174,(R Z3198 u61 61),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4036,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1259,Z2228,Z3323⟩,⟨⟨(R Z378 u16 16),Z4130,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2499,Z3661⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1836 98),Z2736,Z3839⟩,⟨(R u29 Z1043 29),Z2031,Z2971,(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z158,Z4081,Z158,Z158⟩,(R u82 Z1316 82),Z2276,Z3427⟩,⟨⟨(R u65 Z452 65),Z4146,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1659,(R u98 (R u82 Z2587 82) 98),Z3722⟩,⟨(R u82 Z907 82),Z1886,Z2782,Z3873⟩,⟨(R u82 Z1103 82),Z2102,Z3016,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4098,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1369,Z2331,Z3538⟩,⟨⟨(R u79 Z551 79),Z4162,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u98 Z1737 98),(R (R Z2646 u119 119) u123 123),Z3765⟩,⟨Z950,(R u98 Z1936 98),(R Z2884 u55 55),(R Z3898 u72 72)⟩,⟨Z1161,(R u34 Z2137 34),(R (R Z3122 u123 123) u128 128),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z316,Z4114,Z316,Z316⟩,Z1414,(R u63 Z2388 63),Z3594⟩,⟨Z625,Z1790,Z2690,Z3809⟩,⟨(R u18 Z981 18),(R (R Z2005 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),(R Z3917 u72 72)⟩,⟨Z1212,Z2183,(R u125 Z3208 125),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4040,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1282 u93 93),Z2235,Z3331⟩,⟨⟨(R u1 Z421 1),(R Z4134 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u29 Z1508 29),Z2525,Z3682⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z2753,Z3848⟩,⟨(R Z1070 u93 93),(R (R Z2063 u72 72) u112 112),Z2989,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4085 u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1328 82),(R Z2299 u61 61),Z3452⟩,⟨⟨Z471,Z4150,Z471,Z471⟩,(R u34 (R u1 Z1669 1) 34),Z2610,Z3738⟩,⟨(R u82 Z914 82),Z1894,Z2795,Z3877⟩,⟨(R u82 Z1115 82),Z2112,Z3089,(R Z3960 u78 78)⟩⟩,⟨⟨⟨Z261,Z4102,Z261,Z261⟩,(R Z1388 u95 95),Z2341,Z3543⟩,⟨⟨(R u79 Z557 79),Z4166,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u98 (R Z1745 u66 66) 98),Z2654,Z3786⟩,⟨Z961,(R u98 Z1944 98),Z2904,(R Z3904 u72 72)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),(R u127 (R u125 Z3153 125) 127),Z4004⟩⟩,⟨⟨⟨Z342,Z4118,Z342,Z342⟩,(R u96 Z1425 96),(R u63 Z2399 63),Z3613⟩,⟨(R u29 Z638 29),Z1795,Z2699,Z3817⟩,⟨(R u82 Z998 82),(R (R Z2010 u111 111) u119 119),(R u125 Z2945 125),(R Z3923 u76 76)⟩,⟨(R u96 Z1223 96),(R Z2195 u59 59),(R u125 Z3213 125),Z4022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
