import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s1302394 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1646787) (lf 15369109520) (lf 9518817198302440800262)) (node (lf 10268893331) (lf 63228026183699) (lf 13825761358) (lf 10268893331)) (node (lf 783718705347707014) (lf 1908965) (lf 15704342614) (lf 783718705347707014)) (node (lf 16443187381) (lf 134705476960436) (lf 16443187381) (lf 16443187381))) (node (node (lf 13355835527) (lf 5973352521) (lf 10201251864) (lf 13355835527)) (node (lf 102814874558603) (lf 66526963769369) (lf 11677679662) (lf 102814874558603)) (node (lf 129205167022219) (lf 130307900137643) (lf 131956428636256) (lf 129205167022219)) (node (lf 1515701) (lf 4722929499901061333052) (lf 1515701) (lf 1515701))) (node (node (lf 918828892453732493) (lf 5436448843) (lf 10469687324) (lf 918828892453732493)) (node (lf 10671546511) (lf 68725718491165) (lf 12483084346) (lf 10671546511)) (node (lf 97318524510375) (lf 139104127393965) (lf 15704408170) (lf 97318524510375)) (node (lf 68723570860061) (lf 8658067569) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 113811198828687) (lf 113813011087502) (lf 113260301500446) (lf 113811198828687)) (node (lf 1368227) (lf 6376054815) (lf 1597560) (lf 1368227)) (node (lf 16174686383) (lf 132507057856721) (lf 16174686383) (lf 16174686383)) (node (lf 9298010295745849426076) (lf 3342661) (lf 9298010295745849426076) (lf 9298010295745849426076)))) (node (node (node (lf 1597575) (lf 1876169) (lf 9664610320) (lf 1597575)) (node (lf 10671546503) (lf 16443482325) (lf 15033720928) (lf 10671546503)) (node (lf 15637749927) (lf 495453140528414758) (lf 16912449622) (lf 15637749927)) (node (lf 1515699) (lf 576527279736946744) (lf 1515699) (lf 1515699))) (node (node (lf 900803498022609030) (lf 13490512009) (lf 10201382936) (lf 900803498022609030)) (node (lf 837756402579759250) (lf 4501428942933745877066) (lf 11677777966) (lf 837756402579759250)) (node (lf 8633913990596238000266) (lf 129207784521898) (lf 1876070) (lf 8633913990596238000266)) (node (lf 4501284810151336230954) (lf 139104597409980) (lf 4501284810151336230954) (lf 4501284810151336230954))) (node (node (lf 43433863553039) (lf 14832771277) (lf 10469818396) (lf 43433863553039)) (node (lf 10671562897) (lf 139103053717661) (lf 12483231802) (lf 10671562897)) (node (lf 96768768688294) (lf 9298240007367613317292) (lf 16107110512) (lf 96768768688294)) (node (lf 12685107373) (lf 8657969249) (lf 12685107373) (lf 12685107373))) (node (node (lf 14026940559) (lf 62127843434513) (lf 10604027934) (lf 14026940559)) (node (lf 10773348927599370633250) (lf 4722803383716721393744) (lf 123159127523406) (lf 10773348927599370633250)) (node (lf 16174686377) (lf 132506990543024) (lf 16174686377) (lf 16174686377)) (node (lf 1432179320012783646) (lf 3219847) (lf 1432179320012783646) (lf 1432179320012783646)))) (node (node (node (lf 1335443) (lf 1630279) (lf 86871619387416) (lf 1335443)) (node (lf 1269787) (lf 423386749323591702) (lf 1335410) (lf 1269787)) (node (lf 1400875) (lf 132506789159081) (lf 15704342618) (lf 1400875)) (node (lf 12013854871) (lf 8389615675) (lf 12013854871) (lf 12013854871))) (node (node (lf 13624270987) (lf 1663051) (lf 10201530392) (lf 13624270987)) (node (lf 14832345243) (lf 1810525) (lf 11677925422) (lf 14832345243)) (node (lf 15906218155) (lf 68727060930605) (lf 1876088) (lf 15906218155)) (node (lf 103916399648923) (lf 1056879) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 96217938927759) (lf 4058707078566841499718) (lf 10469965852) (lf 96217938927759)) (node (lf 10537345169) (lf 6510338139) (lf 1597526) (lf 10537345169)) (node (lf 1450033) (lf 7584210991) (lf 16912449656) (lf 1450033)) (node (lf 139100906021037) (lf 3350935) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 10403111059) (lf 132505178595529) (lf 131951999451166) (lf 10403111059)) (node (lf 1482925) (lf 576514084792107088) (lf 13825359950) (lf 1482925)) (node (lf 12550840499) (lf 549502933931933746) (lf 12550840499) (lf 12550840499)) (node (lf 12617973936) (lf 10939924496) (lf 12617973936) (lf 12617973936)))) (node (node (node (lf 1543626759) (lf 47834057990151) (lf 102264782405656) (lf 1543626759)) (node (lf 50031738740763) (lf 66526426882073) (lf 11677491246) (lf 50031738740763)) (node (lf 102815948431499) (lf 4501501009324950700106) (lf 16912449626) (lf 102815948431499)) (node (lf 101167016493206) (lf 8255266907) (lf 101167016493206) (lf 101167016493206))) (node (node (lf 7453250302387237781643) (lf 129206509478091) (lf 95667980976156) (lf 7453250302387237781643)) (node (lf 423372451913875470) (lf 53332555816989) (lf 12482953274) (lf 423372451913875470)) (node (lf 8707709976289488486540) (lf 139104127639725) (lf 933990) (lf 8707709976289488486540)) (node (lf 103366643826842) (lf 909375) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 113811198697611) (lf 113813078204559) (lf 95668115193886) (lf 113811198697611)) (node (lf 1253521) (lf 6376087639) (lf 1597542) (lf 1253521)) (node (lf 11879702697) (lf 7449927759) (lf 11879702697) (lf 11879702697)) (node (lf 12684992669) (lf 3162431) (lf 12684992669) (lf 12684992669))) (node (node (lf 7748434236364146507923) (lf 132506252353737) (lf 11677319203) (lf 7748434236364146507923)) (node (lf 1368103) (lf 63229100089443) (lf 15033172054) (lf 1368103)) (node (lf 12416622771) (lf 68727597867093) (lf 12416622771) (lf 12416622771)) (node (lf 1663171) (lf 113259361976336) (lf 1663171) (lf 1663171))))) (node (node (node (node (lf 1138823) (lf 1679555) (lf 9664512016) (lf 1138823)) (node (lf 10671562903) (lf 14228807874) (lf 704547) (lf 10671562903)) (node (lf 1384489) (lf 1941733) (lf 16107044950) (lf 1384489)) (node (lf 12685058197) (lf 576527280542384216) (lf 12685058197) (lf 12685058197))) (node (node (lf 11208417415) (lf 14027399367) (lf 10201284632) (lf 11208417415)) (node (lf 102815008776339) (lf 66526426767385) (lf 123156980039726) (lf 102815008776339)) (node (lf 6862972516324592599178) (lf 129758144512202) (lf 15033319520) (lf 6862972516324592599178)) (node (lf 1515689) (lf 4722929499901061201980) (lf 1515689) (lf 1515689))) (node (node (lf 1171471) (lf 14027432139) (lf 10469720092) (lf 1171471)) (node (lf 87421510402190) (lf 139103322218709) (lf 128655343566906) (lf 87421510402190)) (node (lf 97318524510351) (lf 9298240007368016167116) (lf 15704457322) (lf 97318524510351)) (node (lf 68723570810909) (lf 8658067553) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 6420178585566483398790) (lf 1712209) (lf 10603905054) (lf 6420178585566483398790)) (node (lf 1400995) (lf 6375989279) (lf 16913031292) (lf 1400995)) (node (lf 11879686289) (lf 132507057660081) (lf 11879686289) (lf 11879686289)) (node (lf 4228341807) (lf 3211591) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 1204363) (lf 1745101) (lf 9664659472) (lf 1204363)) (node (lf 711652314142883974) (lf 9003002018649834406036) (lf 1335398) (lf 711652314142883974)) (node (lf 12416589993) (lf 495453140528185382) (lf 15033172058) (lf 12416589993)) (node (lf 12416508055) (lf 8389615731) (lf 12416508055) (lf 12416508055))) (node (node (lf 2885902347) (lf 14564335817) (lf 128653061865496) (lf 2885902347)) (node (lf 837756402579759242) (lf 4501428942933745877018) (lf 128654538260526) (lf 837756402579759242)) (node (lf 8633913991695749628042) (lf 1941613) (lf 15705350250) (lf 8633913991695749628042)) (node (lf 4501284810151336230938) (lf 139104597278908) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 25840603750411) (lf 15906513101) (lf 128653330300956) (lf 25840603750411)) (node (lf 1302681) (lf 139103053652125) (lf 138550948364346) (lf 1302681)) (node (lf 96768768688270) (lf 7584211051) (lf 138554572243056) (lf 96768768688270)) (node (lf 12685107357) (lf 3162371) (lf 12685107357) (lf 12685107357))) (node (node (lf 14027202705) (lf 62128917192721) (lf 15369224222) (lf 14027202705)) (node (lf 1482915) (lf 576514084926357592) (lf 15369617486) (lf 1482915)) (node (lf 16174686353) (lf 132506722107568) (lf 16174686353) (lf 16174686353)) (node (lf 1548473) (lf 83572547584016) (lf 1548473) (lf 1548473)))) (node (node (node (lf 1597587) (lf 47834058006599) (lf 10200834072) (lf 1597587)) (node (lf 32437673631771) (lf 423386749323493398) (lf 1335416) (lf 32437673631771)) (node (lf 58827831894059) (lf 131957033566408) (lf 16107044954) (lf 58827831894059)) (node (lf 1466535) (lf 8255332459) (lf 1466535) (lf 1466535))) (node (node (lf 11476885643) (lf 50033081294923) (lf 138548666662936) (lf 11476885643)) (node (lf 1302559) (lf 53332555817045) (lf 138550143057966) (lf 1302559)) (node (lf 12685025453) (lf 139104396091627) (lf 16913309820) (lf 12685025453)) (node (lf 102816351084699) (lf 1056831) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 113811198713999) (lf 4058707078566841499662) (lf 138548935098396) (lf 113811198713999)) (node (lf 1286297) (lf 6510338135) (lf 1597530) (lf 1286297)) (node (lf 11879702701) (lf 7449960551) (lf 11879702701) (lf 11879702701)) (node (lf 139100906021021) (lf 3244315) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 12013723795) (lf 132506252353743) (lf 10604134430) (lf 12013723795)) (node (lf 1876141) (lf 15101305041) (lf 13825409102) (lf 1876141)) (node (lf 12148170899) (lf 2007157) (lf 12148170899) (lf 12148170899)) (node (lf 581699) (lf 95667175669776) (lf 581699) (lf 581699)))) (node (node (node (lf 4764852231) (lf 98531217821732469624815622) (lf 10201096216) (lf 4764852231)) (node (lf 85232590957988797898440714) (lf 66526963769429) (lf 13087653934) (lf 85232590957988797898440714)) (node (lf 129205167038635) (lf 4501501009324950700074) (lf 15369764960) (lf 129205167038635)) (node (lf 1515577) (lf 8255266875) (lf 1515577) (lf 1515577))) (node (node (lf 15944059559947) (lf 129206509461643) (lf 102265050841116) (lf 15944059559947)) (node (lf 423372451913842702) (lf 68725718605853) (lf 12482986042) (lf 423372451913842702)) (node (lf 1433647) (lf 139104396091597) (lf 983142) (lf 1433647)) (node (lf 103366643761306) (lf 778303) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 96217938911367) (lf 114363102478534) (lf 102265185058846) (lf 96217938911367)) (node (lf 1843353) (lf 6376087631) (lf 15705071722) (lf 1843353)) (node (lf 97318524493969) (lf 7449927727) (lf 97318524493969) (lf 97318524493969)) (node (lf 16980091053) (lf 3350935) (lf 16980091053) (lf 16980091053))) (node (node (lf 1237015) (lf 8265082710607389065360) (lf 11678277678) (lf 1237015)) (node (lf 56628003266567) (lf 125359560868002) (lf 827478) (lf 56628003266567)) (node (lf 12685058227) (lf 68727597867061) (lf 12685058227) (lf 12685058227)) (node (lf 1728707) (lf 9664380944) (lf 1728707) (lf 1728707))))) (node (node (node (node (lf 1204359) (lf 1679561) (lf 128652524994576) (lf 1204359)) (node (lf 10268893319) (lf 5973385299) (lf 1335382) (lf 10268893319)) (node (lf 11879653543) (lf 2007269) (lf 933974) (lf 11879653543)) (node (lf 16443220149) (lf 576527280542384184) (lf 16443220149) (lf 16443220149))) (node (node (lf 13355901063) (lf 14564270279) (lf 123155503644696) (lf 13355901063)) (node (lf 102815008776331) (lf 119311240331416) (lf 11677769774) (lf 102815008776331)) (node (lf 8633913991695816810658) (lf 129758144512170) (lf 15033368672) (lf 8633913991695816810658)) (node (lf 1515673) (lf 4722929499900524331068) (lf 1515673) (lf 1515673))) (node (node (lf 25840603766799) (lf 14832738507) (lf 123155772080156) (lf 25840603766799)) (node (lf 10671595673) (lf 139103322218701) (lf 131953878499386) (lf 10671595673)) (node (lf 97318524477583) (lf 8855504637150434525356) (lf 138554169589866) (lf 97318524477583)) (node (lf 68723570745373) (lf 8658034801) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 7600770206283894702214) (lf 62128917192783) (lf 10603937822) (lf 7600770206283894702214)) (node (lf 1466531) (lf 1843297) (lf 13825130574) (lf 1466531)) (node (lf 16174686381) (lf 132506990739664) (lf 16174686381) (lf 16174686381)) (node (lf 4228341791) (lf 3252619) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 1335435) (lf 1876173) (lf 138548129792016) (lf 1335435)) (node (lf 1253401) (lf 48934106587159) (lf 15704809578) (lf 1253401)) (node (lf 15637815465) (lf 1908841) (lf 1876058) (lf 15637815465)) (node (lf 1515687) (lf 8389615723) (lf 1515687) (lf 1515687))) (node (node (lf 10403045515) (lf 15638077641) (lf 131951596797976) (lf 10403045515)) (node (lf 837755303000948874) (lf 4501428942933745811482) (lf 131953073193006) (lf 837755303000948874)) (node (lf 11879686315) (lf 68727060930667) (lf 16108003440) (lf 11879686315)) (node (lf 4501284810151336165402) (lf 139104060407996) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 25840603750407) (lf 15906611405) (lf 131951865233436) (lf 25840603750407)) (node (lf 1302673) (lf 1008927826794610844) (lf 13826023502) (lf 1302673)) (node (lf 96768768655502) (lf 7584211047) (lf 983154) (lf 96768768655502)) (node (lf 16980091067) (lf 3227907) (lf 16980091067) (lf 16980091067))) (node (node (lf 1812127763) (lf 132505178595533) (lf 10604036126) (lf 1812127763)) (node (lf 1417385) (lf 576514084926357584) (lf 13825261646) (lf 1417385)) (node (lf 8855234388183685070992) (lf 64329148555347) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1548465) (lf 85771570872336) (lf 1548465) (lf 1548465)))) (node (node (node (lf 873787397950750854) (lf 56630687899719) (lf 10939990040) (lf 873787397950750854)) (node (lf 50029859676187) (lf 66526963769431) (lf 16912769148) (lf 50029859676187)) (node (lf 102816082665643) (lf 128108407095464) (lf 933978) (lf 102816082665643)) (node (lf 1466519) (lf 8255332443) (lf 1466519) (lf 1466519))) (node (node (lf 13624369291) (lf 58829979639883) (lf 86871887822876) (lf 13624369291)) (node (lf 423355409148067854) (lf 53332555817037) (lf 13087752250) (lf 423355409148067854)) (node (lf 15906250925) (lf 132507057873101) (lf 15704342630) (lf 15906250925)) (node (lf 846779546229620890) (lf 1007727) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 96217938911371) (lf 4058707078566841466894) (lf 10603487262) (lf 96217938911371)) (node (lf 1286289) (lf 6510338127) (lf 15033983072) (lf 1286289)) (node (lf 97318524526737) (lf 7449960527) (lf 97318524526737) (lf 97318524526737)) (node (lf 12685058205) (lf 3178789) (lf 12685058205) (lf 12685058205))) (node (node (lf 14161207443) (lf 132505178595473) (lf 10604183582) (lf 14161207443)) (node (lf 1876149) (lf 15101272273) (lf 138552290541646) (lf 1876149)) (node (lf 12550824083) (lf 68727597867123) (lf 12550824083) (lf 12550824083)) (node (lf 614467) (lf 102264245534736) (lf 614467) (lf 614467)))) (node (node (node (lf 10134610055) (lf 113812943986823) (lf 13087473688) (lf 10134610055)) (node (lf 102815008792731) (lf 66526426865689) (lf 113261375242286) (lf 102815008792731)) (node (lf 102816082649227) (lf 4501501009324950503466) (lf 15033221216) (lf 102816082649227)) (node (lf 66524279119897) (lf 8255135803) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 24740957921293) (lf 927853687049044106) (lf 13087506460) (lf 24740957921293)) (node (lf 10671579287) (lf 68725987057693) (lf 123157785346106) (lf 10671579287)) (node (lf 4058562945784431853582) (lf 139104396091565) (lf 16912449638) (lf 4058562945784431853582)) (node (lf 102816283967642) (lf 576527829895462974) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 113810124955783) (lf 114363102478478) (lf 10603749406) (lf 113810124955783)) (node (lf 1843345) (lf 6376087583) (lf 16107724912) (lf 1843345)) (node (lf 132503030849705) (lf 1974385) (lf 132503030849705) (lf 132503030849705)) (node (lf 16980091037) (lf 3178821) (lf 16980091037) (lf 16980091037))) (node (node (lf 47830433718291) (lf 8855446076609772716176) (lf 12483584058) (lf 47830433718291)) (node (lf 11745435815) (lf 893029) (lf 1876054) (lf 11745435815)) (node (lf 16443154611) (lf 139104664330421) (lf 16443154611) (lf 16443154611)) (node (lf 1859779) (lf 9664413712) (lf 1859779) (lf 1859779))))) (node (node (node (node (lf 1335431) (lf 1745097) (lf 131951059927056) (lf 1335431)) (node (lf 10671546515) (lf 16443449557) (lf 1335386) (lf 10671546515)) (node (lf 12416524455) (lf 495453140528414790) (lf 983126) (lf 12416524455)) (node (lf 12416606375) (lf 576527280542253112) (lf 12416606375) (lf 12416606375))) (node (node (lf 13356032135) (lf 15638012103) (lf 15369175064) (lf 13356032135)) (node (lf 711654513434574986) (lf 51133398278171) (lf 15369355310) (lf 711654513434574986)) (node (lf 8633859947400709554314) (lf 129758144315562) (lf 138553498501216) (lf 8633859947400709554314)) (node (lf 1531963) (lf 139104597410012) (lf 1531963) (lf 1531963))) (node (node (lf 43432789811215) (lf 15906480331) (lf 15369207836) (lf 43432789811215)) (node (lf 1302685) (lf 139103322218653) (lf 12483182650) (lf 1302685)) (node (lf 96218744414351) (lf 9298226494919463764140) (lf 16107061360) (lf 96218744414351)) (node (lf 12685107381) (lf 8658034785) (lf 12685107381) (lf 12685107381))) (node (node (lf 360314359609655304) (lf 53331750412305) (lf 123155906297886) (lf 360314359609655304)) (node (lf 1859747) (lf 53332555800657) (lf 13825163342) (lf 1859747)) (node (lf 11879653521) (lf 132506990739632) (lf 11879653521) (lf 11879653521)) (node (lf 4228243487) (lf 3187075) (lf 4228243487) (lf 4228243487)))) (node (node (node (lf 1597579) (lf 1026937276964864194) (lf 85772107743256) (lf 1597579)) (node (lf 31337759301641) (lf 423386749323591750) (lf 16107462768) (lf 31337759301641)) (node (lf 8560118009301034123400) (lf 66528037642343) (lf 835674) (lf 8560118009301034123400)) (node (lf 1515671) (lf 8389615707) (lf 1515671) (lf 1515671))) (node (node (lf 11476787339) (lf 15638143177) (lf 10201481240) (lf 11476787339)) (node (lf 1286173) (lf 4501428942383386017818) (lf 11677876270) (lf 1286173)) (node (lf 12684992683) (lf 68727060930637) (lf 1876082) (lf 12684992683)) (node (lf 103916399648939) (lf 1056891) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 43433863667727) (lf 1695823) (lf 10469916700) (lf 43433863667727)) (node (lf 1843359) (lf 1135028616360984732) (lf 704579) (lf 1843359)) (node (lf 96218677297294) (lf 7584211023) (lf 16912449650) (lf 96218677297294)) (node (lf 139100906021045) (lf 3326211) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 10134659219) (lf 123709085573321) (lf 128653464518686) (lf 10134659219)) (node (lf 1482921) (lf 576514084926324816) (lf 131955220676686) (lf 1482921)) (node (lf 1466419) (lf 549502933931933778) (lf 1466419) (lf 1466419)) (node (lf 1515697) (lf 86871082516496) (lf 1515697) (lf 1515697)))) (node (node (node (lf 1105927) (lf 56630687948871) (lf 95667712540696) (lf 1105927)) (node (lf 50031738724379) (lf 53332287348761) (lf 102266258800686) (lf 50031738724379)) (node (lf 129204361732267) (lf 59930565173323) (lf 983130) (lf 129204361732267)) (node (lf 1368215) (lf 8255332411) (lf 1368215) (lf 1368215))) (node (node (lf 13624500363) (lf 50033081278475) (lf 10940022812) (lf 13624500363)) (node (lf 423372451913875478) (lf 68725987057755) (lf 113262180548666) (lf 423372451913875478)) (node (lf 15906349229) (lf 132507057873069) (lf 16107044966) (lf 15906349229)) (node (lf 103366643826858) (lf 1007679) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 113810124955787) (lf 114912858300559) (lf 10940039198) (lf 113810124955787)) (node (lf 1843357) (lf 6510338079) (lf 1876163) (lf 1843357)) (node (lf 132503030849709) (lf 7449960495) (lf 132503030849709) (lf 132503030849709)) (node (lf 16980091061) (lf 3326245) (lf 16980091061) (lf 16980091061))) (node (node (lf 12013756563) (lf 132506252353741) (lf 138549069316126) (lf 12013756563)) (node (lf 1026919682631073954) (lf 123709823844560) (lf 737366) (lf 1026919682631073954)) (node (lf 837768498751226002) (lf 66528306159669) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1630403) (lf 13087408144) (lf 1630403) (lf 1630403)))) (node (node (node (lf 11208351879) (lf 109964519030918) (lf 113259898847256) (lf 11208351879)) (node (lf 102814874558611) (lf 66526963769417) (lf 11677646894) (lf 102814874558611)) (node (lf 129205167055019) (lf 4501501008774590709802) (lf 128657893703776) (lf 129205167055019)) (node (lf 66524279021593) (lf 4722929499901061333084) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 918820095555379338) (lf 1053954476615417994) (lf 113260167282716) (lf 918820095555379338)) (node (lf 10671579279) (lf 68725718556701) (lf 15369453626) (lf 10671579279)) (node (lf 4058562945784431820814) (lf 132507057627309) (lf 131957099724906) (lf 4058562945784431820814)) (node (lf 1548349) (lf 8658067577) (lf 1548349) (lf 1548349))) (node (node (lf 113811198697607) (lf 114363102445710) (lf 13087522846) (lf 113811198697607)) (node (lf 1008893188419813520) (lf 6376054863) (lf 1597554) (lf 1008893188419813520)) (node (lf 11879702673) (lf 62129722695761) (lf 11879702673) (lf 11879702673)) (node (lf 139100905906333) (lf 3195205) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 47830836387863) (lf 63228026216531) (lf 1597603) (lf 47830836387863)) (node (lf 11745419399) (lf 1876195) (lf 835670) (lf 11745419399)) (node (lf 12685090997) (lf 138554908639412) (lf 12685090997) (lf 12685090997)) (node (lf 11953940565911115726914) (lf 123154966773776) (lf 11953940565911115726914) (lf 11953940565911115726914))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154e1a6834f09d9 0x1556130822304b9 0x155e29b83510951 0x155c1a6835b0959) (w 0x1566022813c8aaf 0x156e28e830f0a49 0x152429082a10859 0x14dc13584028abb)) (q (w 0x15861a683bc8abf 0xbba2b1c11f029d 0xae4226456584c6 0x84412f45678a26) (w 0x15ae13582ee8ad3 0xd2e1a583530a6d 0x15b616882d309ed 0x15b427c82d90a15))) (q (q (w 0x15be04c80b88adb 0x116422d81130279 0x15ce11383148ae3 0xe222bac30f0615) (w 0xccc1b24577861e 0x7740e584ca8af3 0x134424280148af7 0x2d616b80b489a3)) (q (w 0x522bec2d908c9 0x284243c4d3090e 0x52269c4bb013e 0x522bfc49509c6) (w 0x52244c48909aa 0xf8223ec4b508fa 0xf461eb81ff07a2 0xb0e16282c3041d)))) (q (q (q (w 0x15e244805709d1 0xb1627480610945 0x2a6055800b0151 0x2ae1818305074d) (w 0x83c1c0824b074d 0x12cc0a980f687af 0xe8a25ac533092a 0x56425945818716)) (q (w 0x121407b44b5896a 0xc141d4448589fa 0x125407b45838606 0x65c0a744958a66) (w 0x7c409681b68b0b 0x47424445878392 0x28c24345898946 0x47c0a4458b814a))) (q (q (w 0x163e03080c28b1b 0x11da2c8c16103e1 0x9fc1554593877e 0xf0c1df85248b2b) (w 0x119c1e384748b2f 0xf141e485248b33 0x96c01880628b37 0x7dc10f459d84be)) (q (w 0x13641a684dc8b3f 0x11640f284968b43 0x79c0f1845a8b47 0x15f423145a38b46) (w 0xb8416e84f68afb 0x9fc287457d8afa 0xe2c1de45a58a72 0xda409881488b4f))))) (q (q (q (q (w 0x522d4c27302ae 0x5223dc47b0936 0x11ba240c4cd0902 0x147a24dc47305f2) (w 0x25428545ab85f2 0xf1c29d45ad888a 0x38408045af8a3a 0xd9c11683148203)) (q (w 0xd3429f45b186d2 0x5640a645b386a6 0x24c22445b581fa 0x15222dbc4c108da) (w 0x166e2cd8521078e 0x16e60e38171036d 0x16ee115822f06d5 0x16f624f82950961))) (q (q (w 0x111429382bb0a15 0x81c105827c8b7f 0x17061ba838684fb 0x4f2056c0050159) (w 0xc0c1a345c382a2 0xf2e1f383ca868f 0x1716074800107aa 0x171e23b837508e9)) (q (w 0x167a2e4c1c10b01 0x4b40f842238446 0x4ae09581270392 0x97a2e5c2f90635) (w 0x88c12e45cd804a 0xbe418f422384c2 0x5a40f081f08b9f 0x174e07680ef0ba3)))) (q (q (q (w 0x175626481130961 0xbfe07382ff05f5 0xe822ebc2bd073d 0x8b413d45d98656) (w 0xca22edc36706d2 0xc922eec02f0062 0xa2416645df8666 0x178e0e681b68bc3)) (q (w 0x11c22f2c333074d 0xcac18c45e782c2 0x17ae0d181f08bd3 0xbc21b1c3630689) (w 0x7340dd42f184d6 0x17be14483ac8bdb 0xe222f8c27305ed 0x89c08745f3861a))) (q (q (w 0xa641c442298452 0xe1618783848beb 0xc522fbc06104b9 0x17e61b28369021a) (w 0x96a2fdc06104c1 0x105400a45fd84e6 0xf2c1ee4415883a 0x83a1e5c1ff0002)) (q (w 0xf44074427984f2 0x8a6114821e87a3 0xcb41eec2bb0749 0xb8403f80b68bff) (w 0x8cc11b83ca8c03 0x8de04986008467 0xf2e04c81e5016d 0xc7a13bc27704f1)))))) (q (q (q (q (q (w 0x11c05c4279846a 0x79404980b68c07 0xc3c15083888c0b 0xd4016825c8c0f) (w 0x182e2ab83bc8c13 0xbaa306c26704a5 0xa84175460f8572 0x184e15b82ea8c23)) (q (w 0x40230ac26705dd 0xaf41754617820a 0x12cc0e984388c33 0x7fa0e9c2b70572) (w 0xc3c18343e187c2 0x187613182ec8c37 0x43a30fc38f0779 0x33c22c40298052))) (q (q (w 0x188613282ee821f 0x6ae0e080970355 0x8612e802104b5 0x87a311c16903e1) (w 0x168a10fc25b0042 0x85c1474625819e 0x18a60e685a28c4f 0x1282315c01f04bd)) (q (w 0xf141c1462d856e 0x25c156462f861e 0xa641c14631873a 0x5bc0d44633861e) (w 0x18de04a86028c6b 0x5da17fc1fd05fd 0xc141c0417781ca 0x48e07181228703)))) (q (q (q (w 0x4a2092c0e30249 0x38c093412981c6 0x8f60fc823c824f 0x15ca0fdc1fb0505) (w 0xc141bf42838602 0x8fe0fc823e860b 0xc4a1a2c3030689 0xc0c1a443138602)) (q (w 0xd0e18183428693 0xbea18ac3010629 0x7cc10d42fb81ce 0x86e181836283e7) (w 0x15aa1b1c2dd0795 0x38c095437f8792 0xf2e16b856e8257 0x15c2114c1f70451))) (q (q (w 0xb4c14945718b46 0x7d60fa823285a7 0x180a119c1e5046d 0xb44309423785c6) (w 0xb5e16b80b685c7 0x181a2b9c2d10555 0x2ac1eb4603878e 0xbc61e482f08157)) (q (w 0x21e7c3cf0001 0xf540744001879a 0x7a61ec81e881d3 0x7a20ffc3df03fd) (w 0xfa40ff41e987ce 0x61f2800083ff 0x521e6c3db079d 0x3ac00a40e181c2))))) (q (q (q (q (w 0x39e073801481d7 0x52071c0e30029 0x115c00a40e581ca 0xf562458014879f) (w 0x521ebc4910029 0x10dc00a43d9891e 0xf7e249801487b7 0x521f2c48d0029)) (q (w 0x1c07b401587e2 0x3600680f6800f 0x3da008c01101ed 0x42414140f788fe) (w 0xbee0fe82fa87cf 0x3da073c1fd01cd 0x92c10d40f789ae 0xf3e22f83ce8437))) (q (q (w 0xf5a1eac4d907a9 0x13741ec43d789be 0xf6e21e83da87b3 0xf921efc4e107bd) (w 0xfdc00a43e589b6 0xf2e0f283ca802b 0x96a1f4c3c305c5 0xd4c1de43f18422)) (q (w 0x3b418a836a87ef 0x39221bc347026a 0x49a21ec00d000e 0xcc05344578066) (w 0x6e2245c1b908ff 0xc411f448d814e 0x1812247c25f04b6 0x7041ee449180fe)))) (q (q (q (w 0x44003847a87bb 0x254300447b801a 0x36c06b84170872 0x135e0e683ac8927) (w 0x7d2249c49308b1 0xe5415582ad0502 0xe542ca41f585b6 0xdbc18b839e89b3)) (q (w 0x167c12f43178552 0xdbe11f80310006 0xa4226dc3950779 0xd3c1de460780fe) (w 0x33c3038458869f 0x9fc06d84170532 0x124e06784928c0f 0x127a303c607093d))) (q (q (w 0x181c25744938926 0x7c07046078962 0x116431b84388c27 0x189a31bc0d7019e) (w 0xdd4317462784fe 0xa4c02185688c73 0xc6617c83188ad3 0xef231dc3930779)) (q (w 0x181c250463d872e 0x128416e810e8c0f 0x18fe19683a0821f 0x1722087c10f0c0d) (w 0xcbc1e845c98576 0x1fc05d432f8662 0x181e0c283ac8663 0xaa2320c1850701))))))) (q (q (q (q (q (q (w 0x19041d64643872a 0x129c23d43a7874e 0xac40e983ac88f7 0xac03683cc83a7) (w 0x129e11a831d055e 0xc6200dc01b03e5 0xcac19984ab046a 0xb24165820e83e7)) (q (w 0x7ce1ca81f2841f 0x94c12883e30035 0x6e14f82e703fe 0x2dc05c801903e9) (w 0x32421c8459012a 0xbb413383f301a2 0xa8420b8479094a 0xbac258829f0536))) (q (q (w 0x12ac11a801a8033 0x1264252833303e6 0xadc25982b3056a 0x11c1e5401b852a) (w 0x31424b83f308b2 0xadc25981d301a2 0xa8420b82b90872 0x64258801b0962)) (q (w 0x12a200dc34f095a 0x6e00d80c586b2 0xda2064c207074d 0x98c13383f302d6) (w 0x129c25540d185de 0x11e424c832b0666 0x86410983e101a2 0x127c13f8291051e)))) (q (q (q (w 0xacc15a8499094a 0x12b400c82b70966 0x12bc062801b069e 0xda411683668033) (w 0x6600c84a08037 0x642508395095d 0x8ac11785788033 0xc8c08d8348818b)) (q (w 0x46c0dd40d18652 0x18dc25041f38392 0x6425180dd07e6 0x7d603d80ba8033) (w 0x94a0ffc33b074d 0xaf41764213846a 0x8b619a83228433 0x8be19c81d10759))) (q (q (w 0x10e419c81df0759 0xea20efc2b10572 0x7240f84251867a 0xaa411883f084a7) (w 0x9fc147429b851e 0xaa619c83a8853f 0xfda159c26b05d9 0x155c26d42b58726)) (q (w 0xa6e13f829a8593 0xa6a116c2390459 0xdd42c04239872a 0xb9e1ca84a08597) (w 0x128218cc2070599 0x127417482630536 0x16f424f84af0032 0xa6e25782e70946))))) (q (q (q (q (w 0xb9e1de83530955 0x10da19ac16908f5 0x2ea19dc5f9048e 0xdd41c1434f8ad2) (w 0x128c31684b28797 0x8ec09143e38536 0x77c0e98323064a 0xbfc16482e70666)) (q (w 0x128425783950952 0x127414d83e30946 0x82c0ff40198032 0x77e105834483a7) (w 0x1fc0ffc27f0521 0x894062848e8537 0x124c25040c5840a 0x12c200cc0190593))) (q (q (w 0xae415642e7878e 0x8de04a823687c7 0xcd21f8c27f0c85 0xb9c00c433582ca) (w 0x6416484a28033 0xb2609a83a88033 0xb9e06381cb0b45 0xe8a21bc3b305dd)) (q (w 0xecc1d04493857a 0x7141e844a7876e 0x12ae1d985c087a3 0xcba26dc3b30595) (w 0xfca1bcc37b06f2 0xecc17542b38566 0x15a6251801906f7 0xa8420b80d90565)))) (q (q (q (w 0x15a400c83b30962 0x12cc31684a3095a 0x4740dd42b38946 0x18b6088813c8ad3) (w 0x15ca31bc2a106fd 0xbfc19446418572 0x191609481488c87 0x8fa323c06104bd)) (q (w 0x192632382610486 0xca419282470479 0x1936029814c8c97 0x6da327c227043d) (w 0xab2328c1bb00ee 0xb7405c4653846a 0x18c12e4655812a 0x1966089831a8caf))) (q (q (w 0x196e07681570b61 0x53a32ec24304f5 0x17ea32fc0e301c2 0xc2a330c1f703f2) (w 0x8c418f46638422 0xea412682cc8ccb 0x59412946678756 0xc2617c83088cd3)) (q (w 0xd220d4c1130351 0x21c268466b826e 0x19be061866d8112 0x167a338c2710b3d) (w 0x5ec0bb4673844e 0x896112859e82ef 0xee01d803d0b89 0xca201ec2f906e1)))))) (q (q (q (q (q (w 0xfba2e2c325048e 0xfe233ac049009e 0x19d633a8461008a 0xfe233bc21704a9) (w 0xf24310467984ca 0x19ee02780ba8793 0x12dc2308093087d 0x11c4049844c8cfb)) (q (w 0xcdc192467f898a 0xc9433581ba8d03 0xedc1f1466b8b8a 0x1c1eb43e38776) (w 0x1a341c52f001a 0x10f2342c15902a6 0x4a2343c15902a6 0x1a260f88149025e))) (q (q (w 0x3400380e30291 0x3400380e101ee 0x34003847c8d17 0x1c243468d897e) (w 0xdd42e4468f801a 0x1a2e07b868a8d23 0x7c0168651079d 0xbb2349c14b0292)) (q (w 0x6ea34ac3bb0766 0x184a349c1150d26 0x184e0a58149005a 0x1a3234bc27f0ae5) (w 0x8d41f1468d8022 0x1a66328861287c7 0x6ea345c0110d15 0x1a2c08a86998d32)))) (q (q (q (w 0xf3a34dc45f08d6 0x442358007001a 0xa241c0469d88d6 0x1a861d6869f8752) (w 0x522351c189036d 0xecc1c246a5831a 0x5240c381b48d4f 0x1aae15e84da8d53)) (q (w 0xd9c1b5824b068d 0x1ab605180c28497 0x1abe00f80610201 0xeec1dc82670425) (w 0xc9409b81b68427 0x1ac608d82fb0312 0x192a26dc2bb09b5 0x5fc0db46b385f6))) (q (q (w 0x42c08381488d6b 0xce434f822e820f 0x4c4351422f83a2 0x1ade1db86968d3f) (w 0x196a2f7c5ef0701 0xae425046b9867a 0x10de1dd84368d77 0xc1235ac1790d69)) (q (w 0x9ac27743058bde 0xae422945ef84ce 0x3fc0a746bd856e 0x10ec1f184ba8d7f) (w 0x294360c4c3096e 0x28c36046c38122 0xf8c2c540a38122 0xf9424083db08fa))))) (q (q (q (q (w 0x28e04886c30146 0xecc1bf867905dd 0xeec1bf43e38776 0x19e61fa84c50b17) (w 0x1852360c26904a9 0x131230ac3bb0766 0xae421d46c386fe 0x15400a46c5897a)) (q (w 0x183a363c05b00a2 0x1462307c3bb0766 0x1af635e8443057a 0x1b2620683750811) (w 0xe1a365c3750a29 0xa8425546cd8766 0x9a402482548957 0x1b3e1dd83b9042e))) (q (q (w 0xd121bdc3bb06f5 0x47c32546d1849a 0xedc11a831c8c97 0x81c167431d8772) (w 0x1af42df42cf840a 0xeec1d986108b7f 0x129e19684a68c23 0x1af61d486d10755)) (q (w 0x47c12541818302 0x8423046d18292 0x532369c26304d2 0x1a72011c01d0046) (w 0xb320abc15d02ae 0xa2410782490586 0x4dc09a8692841f 0xbee23582fa8d27)))) (q (q (q (w 0xcba340c1170d01 0xcbe0cf819d0546 0x1b560a6802f0251 0x119236bc1cd03e1) (w 0x181c2f246d9872a 0x92416645e58666 0xea410783ac8c0f 0xbde13b82f6841f)) (q (w 0x1b5a36dc49b06e1 0xccc1d446dd82d2 0x168c0eb85908dbf 0x1b8e33a813c8dc3) (w 0x1542370c1a10dc1 0x165e2cb8527078e 0x10622dec5bd0945 0x127a372c4c90532))) (q (q (w 0x1b9e20b84b10532 0x141c15080cf09f1 0x11d2374c42108c6 0xa5c14c8525019e) (w 0x1092375c1e50dd2 0x10442188295019e 0x1ba60f286e90dd6 0x1bae14a82990849)) (q (w 0x1bac21882970a49 0x13e415084208dd7 0xc2e10b830a8843 0x108637584210a0d) (w 0x1bb60a981db03e1 0x1a72017c02f0291 0x32c37446ef81fa 0x11d414a84628de3)))))))) (q (q (q (q (q (q (q (w 0x1ba406d84670de7 0x1a72374c6f103ca 0x532378c1d903aa 0x59434e402f805e) (w 0x8fc2aa46f582d2 0x45435446f7840a 0x7c40d181a10d16 0x1be605280c28d53)) (q (w 0x30c04e864b0145 0x38424480e70cc2 0x33c0d386ad0df2 0x28e10b82d2813b) (w 0x39e07086610901 0xf32010c0210cad 0x86a025c3e10096 0x4421e421b826a))) (q (q (w 0xb2e1df82ca85a7 0x1ae21e6c2d903fd 0xe3c0d543e181e6 0x10f616e856e8357) (w 0x3122b7c2db0c4d 0x15b415940c58456 0xace16a83c88457 0x1ac216ac1f70c9d)) (q (w 0x3c411743c981e6 0x189e1cd8658845f 0xf7226cc2d909b1 0xefc1de43dd8722) (w 0x193e16c82ae8c97 0xde232bc3c30925 0xb7414d42fd85fa 0xb7617083308537)))) (q (q (q (w 0xc8c19280370479 0xb4e07b82d2847b 0xa7a170c1e50879 0xd5c313429f85b2) (w 0x10f6079865a86f3 0x9e2313c38b0c95 0xf0c10c427986aa 0x192603086488433)) (q (w 0x8e21f8c2d907e1 0x4c41a242d985b2 0x8fe01a823e868b 0x186a25fc4bf0d19) (w 0x2ac0f0461b869a 0x3bc10582030492 0x10f42ed801b06d2 0x25c34b40ab8b62))) (q (q (w 0x82a2edc2b90417 0xc056420b876e 0x1a2c23d40ad8186 0xdac1b48301026e) (w 0xeec1d986188c97 0x1aec374837a8cb3 0x33c06384a30872 0x154322465b83c6)) (q (w 0x7c2322c5b501fa 0x1a2c346c1a103ae 0xcf419986450d2f 0x13d4133840c8c8b) (w 0xfb4133843e8d5b 0x1ba435686590d63 0x1aee09881288d73 0x17dc0a58321006e))))) (q (q (q (q (w 0xf7428546f980c2 0xcac29384450766 0x1be435c826306d2 0xda4180865b0c8a) (w 0x33406780c706d6 0x196235cc263034e 0xbc35d46f98dd2 0xe2423a46bb8292)) (q (w 0x3f437881f10336 0x168c37483b30d76 0x1be421a830d034e 0x7c2186c1e508ee) (w 0x1bf634586fb8342 0x87a37fc46b0de2 0x5241e783210026 0x3f4188805f00b2))) (q (q (w 0xcdc23086ff0b6a 0x3541f7830d04ce 0xda41b586f9086a 0x11dc13181a70b46) (w 0x96a133c1e50d72 0x66400e80650ce6 0xc360f881e102f6 0x19ce0d181a10d15)) (q (w 0x52401783210619 0xb3c17b430d829a 0xd1e102834685ef 0x6340f88315026e) (w 0xf761ee84648dff 0x35c21a81e50766 0x79423b826708ce 0x98c35c83690656)))) (q (q (q (w 0x1aec07e868a84cf 0x99c19e83330dc2 0x1ae42d1846b06d2 0x99e13181e5034e) (w 0x1ae61dd83b305d1 0x17ea380c2b70d6d 0x5322fdc5f70ce2 0x16c2338c0c3032e)) (q (w 0x16d40a580f30262 0xfcc30a84a28e07 0x78c33880cd019e 0x1be421f46718dd2) (w 0x33c06384f509d2 0x19cc34581f103ae 0x127427585b50e06 0x148a24ec1e30ce2))) (q (q (w 0x1422338c27f0d72 0x1ae622084f90432 0xeec1db86710555 0x142c10c85188ce3) (w 0xeec2df86710886 0x75c35c80910dd2 0x7c413383bb0d16 0x9ec3254219831a)) (q (w 0x86407a8209041a 0x3340f1818d03e2 0x16d438180c7019e 0x11ea104c49d029a) (w 0x10da10cc1a30342 0x128c133849d8dd2 0x824338c0cf03c6 0xf9c1b086468413)))))) (q (q (q (q (q (w 0x1c14190824a8e0b 0x78407a85b10bf6 0x3fc38185b50296 0xd9a382c14d018e) (w 0x1c12383c3010606 0x19cc34581f103ae 0x19c42da87030e0e 0x1aca104c1a70412)) (q (w 0x92a359c05500c2 0x51c2d886b30dfe 0x3040eb817b0332 0x82407881a103e2) (w 0x6c18a46b38e0e 0x19dc28e46ff86ce 0x191435c849d058a 0x1a2c06780c7087a))) (q (q (w 0x69c1dd83b90d66 0x1c1c021826703c6 0x191405542678412 0x7c406780c703c2) (w 0x99c07780ed0346 0x8240d3806100a2 0x16c2055c6710e0e 0xbfc0c686810d76)) (q (w 0x99e2f983668413 0x8260d182090ce5 0x2ac2d181e508d6 0x4dc21e4645834e) (w 0x19de07e85b08ce3 0x19412b82ff0645 0x662340c02f029a 0x5de002801d02ee)))) (q (q (q (w 0xbc03481290d02 0xda433b814d0292 0xe82340c67108d6 0x1ace23b84730b8e) (w 0xedc1d986bb0666 0x7c4340832b037e 0x79405585a30c8a 0xd1c18a46b9834e)) (q (w 0x1a2c37086b2868f 0x1a0419586b901fa 0x19140f881bf0ce2 0x79423583b70766) (w 0x2ae0d380ab0b46 0x124e1db83b30925 0x82a322c2170d81 0x17bc203420b8572))) (q (q (w 0xeec1d982ef07c6 0xfcc1bf84a287c7 0x11d42bb846c8d03 0x1ba40f283b308e2) (w 0xecc2bb46b38156 0xdb418345778dd2 0x191427c428f851e 0xeec1dc83ff058a)) (q (w 0xf8c183c04303c6 0x14721b6c0ab0dd2 0x1ba41b684ed0566 0x13bc30a85208567) (w 0x18406782b3080e 0x2ac374805180a2 0x1ba42c542b3829a 0xdb60f280ab08e2))))) (q (q (q (q (w 0x96c13783130051 0x9fc04b82af0462 0xeec1db822908ca 0x119c06b843501b6) (w 0x5340bb806506da 0x11cc23180ab07de 0x7940f8802f034e 0x1724232426f8566)) (q (w 0x1a740eb84770b8e 0x119c06b843504de 0x4bc1d983ef06da 0xacc239814903e2) (w 0x1884233426f83ca 0x9bc32680dd08c2 0xeec1d982b308e2 0x9be05586e903ca))) (q (q (w 0x9bc0cd80510d65 0x14605586e9029a 0x9a423380dd07dd 0xc2c274426f84ca) (w 0xabe2ad851d09f2 0x13a4159c6630c8d 0x156c28e83ff04d2 0x33c02880f90772)) (q (w 0xaca185c263019a 0x9ac20583f9061e 0xee4185855f04ca 0x33402880f90156) (w 0x82c2a342b384c6 0x113429085030a26 0x31c06780ab0566 0x33c17785208567)))) (q (q (q (w 0xeec1d986e90156 0xdc111430b8566 0x142c14f85228627 0xecc10882ef09f2) (w 0xacc06786e90776 0x10dc156850a86db 0xc8416683a70b7e 0x191c324824304fa)) (q (w 0x244111823106da 0xc4c07080870186 0xedc03086610296 0x3fc05586e90776) (w 0x33406380cf00a2 0xee415740e18566 0xc4e1dc8574855f 0x7041b6c3750cad))) (q (q (w 0xecc17782ae8383 0x14407c86e90776 0x38418582b3019e 0x148c2b7850a81c3) (w 0x1a72157c51d09d2 0x1bb40f882b383ae 0xace37682b28617 0xc4e0f2831308e9)) (q (w 0x11741d982fd07b9 0x79423b847508aa 0xacc18982150c5e 0x1ba40cd819f03e2) (w 0x2ac23880fd01f2 0x1044028846d08ea 0x79406b843501b6 0x1ba41d9838901c2))))))) (q (q (q (q (q (q (w 0x11c42368475061e 0x8560f280ab01c2 0x10d406a837f07dd 0x66c18584770df2) (w 0xeec10a84670aee 0x11b423a80fd0dd2 0x2ac070847100a2 0x794070846303ca)) (q (w 0x386374862e80a3 0xeec31280cd0d01 0x12b40d385a30dd2 0x1460f180510156) (w 0x48a01dc03b00cd 0x19e1928323006e 0x168a055c1730331 0x197a091c1a70cb6))) (q (q (w 0x163a0f1c0870112 0x18430480370b0a 0x82c1fe40378bee 0x10241fd80c707da) (w 0x794028815f07de 0x13a210ac26b0246 0x33c159c3ff04d2 0x48c028803702be)) (q (w 0x193a01bc21504c6 0x142c17ec3b704fe 0x78c118858f0122 0x13e415986610bee) (w 0x33c28e8523060e 0x98c091805102be 0x97a01bc037042a 0x66407c81450cc6)))) (q (q (q (w 0x68413183b902e6 0x11840ac81530d3a 0x1440af83ef04d2 0x11b423a830f0246) (w 0xf3a159c1e5006e 0xeaa183c05f00b2 0x171c21a81d7058e 0xbf4317809706e6)) (q (w 0xc1c12e823108ca 0x54c34e82630dd2 0xfbc134846102b2 0x119c091805102be) (w 0x11d4239846d042a 0x8560f2803708c6 0x1ec134c3cd08c9 0x11cc23182150566))) (q (q (w 0xde0f280370dd2 0x173210ac5c70c5d 0xc3c23a42b380be 0x9a423942c788da) (w 0x1ec0f286e908c6 0x118c14f846485fb 0x1ba412f821108e6 0x2ac183421183ca)) (q (w 0x68417e8211028a 0x48c0ac81530d3a 0x11b20a2c1e500a2 0x7941634211842e) (w 0x18bc108828e853f 0x11b4239847508c6 0x51423086e90776 0x5161dc829f03ca))))) (q (q (q (q (w 0x8460eb82f30755 0x171c108837f08cd 0x11cc23a862f06e6 0xfbc34e814508da) (w 0xeec0af815302b2 0x48c02886e903ca 0x9f430383aa828b 0x148c1e585268423)) (q (w 0xecc14fc55b0a4a 0x84417782c78dd2 0xd7437483bb0766 0xdc24e4211806e) (w 0x8e611c850a806f 0x8e42748217051d 0xb1c1d582b10706 0x149428e852309f2))) (q (q (w 0x7b410880370ab6 0x1ba41dd83b90766 0xde091805102be 0x84619285c50691) (w 0x33c0a280c7006d 0x4432f4037828a 0x56407b8685001a 0x2240cc423982a6)) (q (w 0xdfc28e428f81fe 0x38420180cf058f 0x57c0a286e90776 0x144091803706e6) (w 0x14941058516806f 0x141c0638451019e 0xde0a280370a9a 0x1c006801107bd)))) (q (q (q (w 0x54c0d080e18a62 0x8ec111410b8216 0xb1c20141458006 0x14141ba85088417) (w 0x113430785128477 0x1ba406780c70a42 0x1440918161006e 0x14409180370bce)) (q (w 0x68c34d403783ca 0x116c0b081a103d6 0x6bc0cc4051806e 0x1a2c07e81490247) (w 0x1442c88253038e 0xdc22d81610e0e 0x9cc19d821e83cb 0x58438380dd00ca))) (q (q (w 0x1b32163c013000a 0x171c24942fd8542 0xc44163846708e6 0xbc368811f079e) (w 0x8c2da80fd0292 0x72c23b869d086a 0x94c36b81bf038e 0x116c0f280510b22)) (q (w 0xe92028c161006e 0x14620f2c3b70766 0x14f428484f50ade 0xda419581e50a9e) (w 0x10842df805300d2 0x1b4418882c701be 0x6f42da80fd023e 0x7340e381cb0022)))))) (q (q (q (q (q (w 0x1c1c35481bf0392 0x12fa0f2c00b02c2 0x7540ec868901fa 0x99a163c03703d6) (w 0x13240cd818b0d76 0x5841d982c70b22 0x106425c82970016 0x522133c0370102)) (q (w 0x1c1c339818b022e 0xadc2bd42c782c2 0xb1c2c884bb06f6 0x106425c829704ce) (w 0x204038807303ca 0x19642654267806e 0x1302185c0370666 0xdc13a84b70146))) (q (q (w 0x19640eb84ca8627 0x3f40c585910c96 0xd260b0813b006e 0xda41a4830b0d75) (w 0x99c21d80df0626 0x12e40b084bd052e 0x1c403981e50832 0x99e01b808100f6)) (q (w 0x45c16383330619 0xda41b581490d76 0x164208bc19702c2 0x16d433984bf030a) (w 0x9dc032828b0e06 0xdc13982f305ea 0x45c06e81610e0e 0x79413380d701ba)))) (q (q (q (w 0x4c0b080230102 0x1d403980710016 0x45423e401380de 0x19cc0c58149005e) (w 0x5840118707006e 0x1bc338859080df 0xa5432c40758026 0x11f40cb802e822f)) (q (w 0x4c0b08023006e 0x25405a8588830b 0xf6c045848701b6 0x3f40218149005e) (w 0x71c0e5868b0b6a 0x1bc2c88075030a 0x8c03d87070276 0x4e028801302c2))) (q (q (w 0x14613a827301bd 0x6da037c02d00c9 0x5840a48591030e 0x7240e3868a80eb) (w 0x52407e8075016b 0x66203ac1610e0e 0x16440d780b501fa 0x1c1c03a81150ce6)) (q (w 0x176203ac01302c2 0x131c264867706ea 0xecc25f81d70996 0x3f40b08707076e) (w 0x19c40df8075006e 0x8220c2c18d0b22 0xa20c5c1610e0e 0x7841b0827101a6))))) (q (q (q (q (w 0x4bc190833304b6 0xda412b8322831b 0x12fc114818d032f 0x4bc17f81730252) (w 0x11f40c585910332 0x52401b805f00a6 0x17e0b0802f029a 0x10ec25e830b06d1)) (q (w 0x35406e80690dca 0x4a403284b901b2 0xdc2c8812f02ee 0x584017814d0292) (w 0x4c03a818500be 0x58403a87070412 0x1bd40f3847a8027 0x1d603881b880bf))) (q (q (w 0x3c42dc84570371 0x25435b4173838e 0x1c40808198830b 0x1c042314005800a) (w 0x11cc23b846508ce 0x127c38084b28317 0x79c25784a10946 0x35c05885e50316)) (q (w 0x2440198005014e 0x5c42dc81b902e6 0x168c07781c70342 0xcd40f8418d8026) (w 0xa841ba86cd0336 0x105c25884a30966 0x66c36641e5895e 0x119c0f885c70542)))) (q (q (q (w 0x1bd4239841108ea 0x63400981e503ce 0x82619984d683cb 0x17a133c1690bd5) (w 0x634009816502d2 0x128c35584b280bf 0xaec16542778872 0x1a72163c4730517)) (q (w 0x4c10c82f383ce 0x79c08742f5831a 0xc362f9836a8617 0x128c15085650766) (w 0x66c1dd83b30616 0x6940f384170962 0x16c2185c05f0026 0x171c1cf40f381e6))) (q (q (w 0xcf423b82bb08e6 0x35c21a80f30656 0xbd402f83b70766 0x792079c30b08ca) (w 0xa84366837304a2 0x3cc208847508ce 0x6940f582f50616 0xbcc23d40f38336)) (q (w 0x4c2d180f304a6 0x12ba079c05f031a 0x1284259843909b6 0x16020c6c1e70962) (w 0x10d415d84730b8e 0xb9c0c6846508ee 0x68c0f886d7037e 0x4c2d183b301e6))))))))) (q (q (q (q (q (q (q (q (w 0x36c2de401380be 0x79c254405f8dce 0x79c25940f388da 0x36c233418d88ee) (w 0x79614c82950822 0x94619e830504a1 0x36c1d986e7070d 0xbce02f862e85cf)) (q (w 0xe8217ac2bb09b1 0x18bc19782a307a2 0xedc1d982bf0582 0xa74197419d833a) (w 0xedc1d9839f0c5e 0x10e420b819f033a 0x129423c80d701b6 0x12c417380f30932))) (q (q (w 0x3ce00984ad031a 0x3cc2588375095d 0xdd429940f3831a 0x1a0a0c6c5310a5e) (w 0x441ef857f06ea 0x6760c68007001a 0xfe1a1803f0271 0x4e60a981150d49)) (q (w 0x3cc0d081a3033a 0x3ce09c80f2853b 0x14a2085c10b0ce5 0x4e61d9852d070a) (w 0xf7c1ea86a707b1 0xa8e003800d0022 0x4c15181390a61 0xa740d181a10336)))) (q (q (q (w 0x5c416940f381e6 0xa760a982528273 0xa8e2a583750a8d 0x71c2dc814103e1) (w 0xf61db803c857f 0x11ca160c26b0d29 0xd405342e78b8e 0x342185c6510376)) (q (w 0x3460fe81f90406 0x4e20fec4a708dd 0x6d2189c16302ce 0xbaa197c1cb013e) (w 0xbec19243358842 0xdc22d811f0d26 0xd0e01683ce85f7 0xee41db849b0635))) (q (q (w 0xd2623b846f065a 0xd22134c29904d1 0x46c09883050752 0x684238869d025e) (w 0x116c23681a30026 0x6021bdc111006e 0x72434e418181e2 0xdec0db86b50346)) (q (w 0xdee01b845b0312 0xe16208829908c5 0x1a721c3c2990799 0x77c1c043a783a2) (w 0xf3a0efc6bd0d42 0x522004c009001e 0x8440fe400f82ae 0x11dc0e783a682af))))) (q (q (q (q (w 0x119407e84730516 0x1c404f8199086a 0xdec32881bd037e 0xdc22d817508ea) (w 0xe9e31486508703 0x19440df82c708c9 0xcbc21a83a708ee 0xdc22d81750702)) (q (w 0x72c22d42c788ea 0xa2c2324381806e 0x6fc23a8477074f 0xe061c0843508e6) (w 0x18a40e781d10ddd 0xe0601b845b0702 0x56c183801d00dd 0x744309814f0d3a))) (q (q (w 0xdc22d8629039e 0xd0a004c2c70012 0x55c238406f803a 0x11dc17380130392) (w 0xbfc1c081990012 0x116c0de81bf06f6 0x19141f74009806e 0x10c183815b08c2)) (q (w 0x53c0a4846d08c6 0x4e407e800f08e2 0xeec1dc846b03a2 0x116c0048171058e) (w 0x19ac0fe4157806e 0x11dc0d881bf05fe 0x11c423981570b8e 0x116c0048171001e)))) (q (q (q (w 0xbec36d41b1806e 0x6c407e813908da 0xedc23581570b8e 0x116c004847302de) (w 0xe9c23a4009806e 0x72c21a847708e6 0xdc22d80090c52 0x129c2384009837e)) (q (w 0x55e1ba81bf0026 0x6c60ef81350d41 0x7f631781e508c5 0xb1e009847108ea) (w 0xb9e10881350649 0x7c2163c2c708d9 0xc2c32142fb86f6 0x6ec1b983ab0162))) (q (q (w 0x2423982c70b8e 0x1b5c0d8803708b6 0x171c0db817106f6 0x116c0048473058e) (w 0x11c2004c35d006e 0xd22004c0090026 0x454088847103be 0x2401b845b023e)) (q (w 0x98423042c788da 0xa4c18f82170462 0x4441dd83b9076e 0xd1c12542938012) (w 0xc7e00280a6860f 0x4140b680d50372 0x116c0f8812d0282 0x4c004837b006e)))))) (q (q (q (q (q (w 0x171c0fe846c820b 0x116c23a8105039a 0x11cc0098471006e 0x7f61c2862e820b) (w 0x11b400984710102 0x7f21a1c5c708ea 0x171c1a183cf010a 0x11cc0098471039a)) (q (w 0x11b401b845b0332 0x7f61bd810508ea 0x29c35080d70315 0x1b3c23082610642) (w 0x59c22c812707de 0x11c400480ef02b2 0x7c423685870026 0xf3c012806f0122))) (q (q (w 0x116c0fe81b900e2 0x4142318199006e 0x28c230418b86f6 0x374035846704be) (w 0xa4a035c01302da 0x1ac08f846f0936 0x21420882990316 0x1c403783cf004a)) (q (w 0x118c0fe81b903e2 0x1ec2c3846d08ea 0xdc22d81050332 0x4aa035c00906f6) (w 0x11ac09c811503e6 0x1ac00481b306f6 0xb1a037c03708b6 0x240d781710026)))) (q (q (q (w 0x41601b845b00d6 0x116c03581af05f5 0x11ca0c5c009006e 0x119c06d841104d2) (w 0x4c23883bb06fe 0x11ac0c5831307de 0xdc22d806b03ca 0xea0fec47508c6)) (q (w 0xe0c1c48377011e 0xc8435082148077 0x7f403e803b0da6 0x35c06d84350822) (w 0x794187837f08ce 0xfbc236847508c6 0x49c0c581510626 0x1bc0768103020a))) (q (q (w 0x6bc23983cf002e 0x11ac035817102ea 0xecc234845508ba 0x2401b845b0776) (w 0x11ca00bc01308e2 0x6e40e6847702ae 0x5c090846f0066 0xee004803708b6)) (q (w 0x4440ef834908d9 0x464090801308e2 0x240d78171002e 0x11d401d803708b6) (w 0x5e1f484648013 0x11b201dc2990c5d 0x3a035c471069a 0xd4c22c846f023e))))) (q (q (q (q (w 0x3e084846d06b6 0x5a4007861d06d5 0x7240e3869d00d6 0x119c15e83c30ada) (w 0x72c21a81cd08ee 0x2430f8464801f 0x73423b83c30ada 0x6e2007c467001e)) (q (w 0x22420a406b839e 0x4420a406f810e 0x109c0038427001a 0x3400383e480fb) (w 0x38a047c52b0022 0x1202081c011000e 0x13ac008800d000e 0x46601b81ac820b))) (q (q (w 0x55e1ad83570a69 0x62e00c8037092d 0xb840d6c0930885 0xbe41bc41e58172) (w 0x6a601b81a883fb 0x85627482350a15 0x130a0d6c0990359 0x1122134c3970726)) (q (w 0xa4e227844b03fa 0x3400880070911 0x25c04c8434858f 0x116c03f84b885c3) (w 0xdc09e42fb8832 0xb1e28d82c68687 0x34008800707a9 0x4434143478a52)))) (q (q (q (w 0xd7602286548693 0x44c1a1c0450685 0x1024239837786ae 0x9d41b5437b8a82) (w 0xe062d680b684eb 0xef20f3c1e70011 0xa1c1524385806e 0x85c1ac8254850f)) (q (w 0xa96022846284ab 0x121204fc09f09a1 0x16421c4c1d503b2 0x13fa0bcc17b02f2) (w 0xe5c1c2417b869a 0xee61cb8504874f 0xef21ddc1db0909 0xcac1bc43cb86b6))) (q (q (w 0x9d60b5827486f3 0x18d21ddc1d70775 0xccc1b443cf806e 0xf56139836a87a3) (w 0x15821eec2b70595 0xdd422943e3806e 0x16cc29a4427889e 0xd54278434b8696)) (q (w 0xe2c28a43558a82 0x15441f48516886f 0x113e2df82ea8887 0x26a22ac2950c31) (w 0x150a000c00107a6 0xe3c21b409b856a 0xe341c58540871f 0x153c1ca8518871b))))))) (q (q (q (q (q (q (w 0xfe4132840687a7 0xe3c1e943f98bde 0xb0615e82c0871f 0x55608a81550295) (w 0x5321e9c04305b9 0x40a0adc15b01fa 0xaaa07bc0f7001a 0x340534103851a)) (q (w 0xe642a0428d8022 0x1340254437872a 0x195414082850482 0xbac11082ab055a) (w 0xe5404a82b905da 0x13614a837e8097 0x2da04ac37f0a8d 0xa42081c2eb0206))) (q (q (w 0x88617580b7054e 0xbba120c52f0691 0x18ec239428187f2 0x153404d853a850b) (w 0x152c15b85128137 0x103415b83fc8523 0xb4c07b81bc854f 0x2641ce81028557)) (q (w 0x13dc1ae84408133 0xe4c28a410387f6 0x11021a4c4370a22 0x13ec24184f70096) (w 0x27a025c505099e 0xe3c1de409f8142 0x10341c584088143 0x154415b8098886f)))) (q (q (q (w 0x17542a140998a2e 0x1c00883da856f 0x441ec4459801a 0x84a006c00d000e) (w 0xe6c2a042138086 0xb4a134c269098e 0x7342c181df02d2 0x11a60ed825088bb)) (q (w 0x7c223ec3930a89 0x24c16b44838b86 0x76c0eb80e085af 0x3c40eb86bc892f) (w 0x1ab430c86b08933 0x25c285449b85de 0x3bc078816c893b 0x129e009822a8943))) (q (q (w 0x130e1cb83910a9d 0x130c265838b098d 0x24431685ec8987 0x13423144cf8172) (w 0x1366238847507de 0x136e203835d0899 0x13ae289837f07f9 0x620b2c16503e1)) (q (w 0xe7426344a7894e 0xe5c28a439d872a 0x10ba1cec39d0976 0x882276c423072a) (w 0x1a3a110c29700fe 0x5ac06f40118022 0x14b400644f183e2 0x13943108502801b))))) (q (q (q (q (w 0x107c15084f289cb 0x14ce1cc865289f7 0x178a008c50d0021 0x14362c1813901ee) (w 0x107e20f867d0c01 0xa4229ac2bd08a1 0x1542148c2a706fe 0x189c28a42a78a6a)) (q (w 0x157e02883688a6b 0x13da2b2c5bf0595 0x15722bac42305ba 0xbac17684fb04ca) (w 0x189c12044fb85ca 0x141c11d83a28abb 0x11416e43a38a12 0x10160f384050aef))) (q (q (w 0xd7e1cf835f0705 0xe7e03f867b09e9 0xbbc1a7c263069d 0x12dc1b184e68b03) (w 0x1fc0f385808b0b 0x1fc0f3867b0b0a 0x19ec2734585852e 0x162e14d851889cf)) (q (w 0x19a234c0f108d1 0x11a417f80678666 0x5162ee81448b47 0xa5c1cf83e909cd) (w 0x11f42a7439f80fe 0xb8c29e438d871a 0x7fc2a342e38a1e 0x16041cf447d8a26)))) (q (q (q (w 0xe7e03f829703ce 0x160c09c817303bd 0x2c427844e7839a 0x3dc0d081730bca) (w 0x11a409c81b70372 0x29a2d6c1cd0b06 0x484002816d01aa 0x6dc0dc81a10df6)) (q (w 0x160c11781390022 0xd041a245b1839a 0x17b40dc84d70272 0x2dc17580910562) (w 0x160c2d682210b62 0x4ec2c2839f039a 0xa5c04681e705ca 0x884275434180fe))) (q (q (w 0xe7c36b816702d2 0xa5c1a081a30b0a 0x1574070422183ce 0x8ec3174341892a) (w 0x141c210850309fe 0x152c31385468477 0xe7e1c583ca868b 0x13ae282850909fe)) (q (w 0x141a2aec22103ce 0x5c40b942a18542 0x4e4189825282e7 0x3431081048b0b) (w 0xd161a285488b63 0x4e40ce862f0a51 0x16ce0b8800d01c2 0x5922dec13b0c15)))))) (q (q (q (q (q (w 0xd0c205416583b6 0x170e0ab83bc8687 0x16b42e2c1a30db9 0xcac06485f88b5b) (w 0xbe415882630636 0x140417582ef0226 0x19c1ad82690972 0x11a427e84ff0b5a)) (q (w 0xb9409d850505fe 0xa842ae8221011a 0xb2435e40c98442 0xaa60ed82a88593) (w 0x19fc2b385730a25 0xce418282a88637 0x1b1425d41db83b6 0xfec06a804a8553))) (q (q (w 0xa840f3850306fe 0xba2025c2210192 0x18f423940c986be 0x11b40f3835b08b6) (w 0x1bcc00b42218096 0xa860258477002f 0x6e4174c121063d 0x161427385e3060b)) (q (w 0xfbc06a816302ce 0x73436b846b06fe 0x88415085ad08e2 0x12c09d82e5011a) (w 0xa12046c04b0de6 0x1a74117846f06ae 0xa8404681a10346 0x12e0f3804b0442)))) (q (q (q (w 0xbaa046c13502d9 0xdfc2054221854e 0xe441e542858a92 0x79c20c84330852) (w 0x9c08042a18096 0xc7e0f383bc804f 0x14e422481c10a75 0xc7c1ad84c10a7a)) (q (w 0x70615080d30986 0x3540a8855907d5 0x102a150c1dd03e2 0x16f219cc04501b2) (w 0x4ec2d1839d03ce 0x9a42e141c18382 0x10ba0e0c1e70382 0xe7c29d435f8b4e))) (q (q (w 0xe460f385510a9a 0xd6c21981e706bd 0x12521afc04b0852 0x10da1f7c2410716) (w 0x4440a8813d008a 0xfbc0e385b90df6 0x70433481e7077a 0x10de1af81a501b2)) (q (w 0x14f4224845509fd 0x34c1c8843706b6 0x111c22c443786be 0x10dc2ab831e888f) (w 0x71c0f844558276 0xb9a1f7c16d07de 0xfba08dc2530236 0x11541c6811b01b2))))) (q (q (q (q (w 0x6940e0813b086e 0x1122173c2ff06be 0xf2c29e853906da 0x6fc1c880d303ce) (w 0x694173816903e2 0x282173c38f06be 0x79c09d82e70aae 0x135c05885ec8143)) (q (w 0x16b40b6808d025a 0x2173c0df0dae 0xe5407d802b00da 0x4fc15080b90176) (w 0x10bc1a88429077a 0x1141738169085a 0x106c06f83eb015e 0x79c172813b0826))) (q (q (w 0x1b5c0a881a70096 0x11fa000c1c10142 0x4e42f181b9000a 0xae0e685830cd2) (w 0xac250808d0d41 0x34c0e686d70276 0x1b60e080a10002 0x2360e6830b0651)) (q (w 0x102c022813d0222 0x2be36b815103ce 0xfea07dc1e70dc5 0x4f41778045052a) (w 0x4fc1318020827f 0x444190812101f6 0x1a840d880af011a 0x3bc0b482ff0aae)))) (q (q (q (w 0x4ec00080d300da 0x73436b815103ce 0x5ca000c1c10142 0x1f42f181b905d2) (w 0x3640b181670626 0x4ec36b800101aa 0x7040e685830096 0x18ec21740018142)) (q (w 0x8bc215835703ce 0x7040d181a100fa 0x12c00081a50142 0x423b80170003) (w 0x1b5c0b4802a802f 0x5c06984d90043 0x420881a501b2 0x609d804b0382))) (q (q (w 0xfe200bc0ed0ba1 0x152a025c26304be 0xb2a036c40d0ad6 0x15fc1ed83df057a) (w 0x12ac264408d87ae 0xdc20c84cb098e 0x19b40ff84868143 0x2be043807b07ae)) (q (w 0x3ee205804909e5 0x1f4070819d05f9 0x16fc0658334827f 0x58e00080c705ca) (w 0x1ba0e0c245047d 0xdc0f4406f8106 0x6ae01b81aa8107 0x6020f4c2df04a9)))))))) (q (q (q (q (q (q (q (w 0x3c40ed418182fe 0x8fe1cc827883b7 0x1d200fc01f02ed 0xf0c2eb407380e6) (w 0x3ce0f380f280eb 0x12078c0f104a1 0xdc0f2400580ee 0x5de1cd81a880ef)) (q (w 0x14ca0d4c2d103fd 0x68415f41e585b6 0x6dc18182d283ff 0x6da128c5b9064a) (w 0x1c1c0c483c901ee 0x19bc14b80ae84ab 0x1d2037c08900de 0x12540ce8447065a))) (q (q (w 0x1d61c6808f001a 0x2be044808701c5 0x541ef863707b1 0x1741404279882a) (w 0x5a40ca80c304f2 0x5d422e81390242 0x17b40dc812d02e2 0x3340b181cd0b06)) (q (w 0xb9400080cb0842 0x49c22e81b6825b 0x7340b986a1026a 0xff415c83ec824f) (w 0x4d6175856706fe 0xb3213cc2e50842 0xc8c1d4824506fa 0x5a4199820901ee)))) (q (q (q (w 0x8bc17f82790bbe 0x4ec09680a5024e 0x31c0e6858305ca 0x1b5c00080cb019a) (w 0x4c407b412782c6 0x4e419e8134825b 0x1a84210812d036e 0x32c09381a30342)) (q (w 0x417280c7019a 0x49e0b181cd0b06 0x1902117c4a10361 0x176c25f4279812e) (w 0x442428241088e 0x81412485f88023 0xeb41d48289059a 0x7f428840f581ea))) (q (q (w 0xa4c15c850f0a2a 0xcac17582a903fb 0x9a4172801101ea 0x2aa140c13b045e) (w 0x5a41404087810e 0x31c09d822f02ca 0x40658421019a 0x49c0b181f105ca)) (q (w 0x8be2d1813482cb 0x49c0b1813b02ca 0x32c21080cd018e 0x18420b2c2e50002) (w 0xdc26484190552 0xcac0fe428185ca 0xbbc154826306d2 0x7b4172842105d6))))) (q (q (q (q (w 0x32c2108165026a 0x406380cd05ca 0x4ec1174165824e 0xdc33c41fd82c6) (w 0x4d40788010845f 0x5940d181a103d6 0x49c0b181fd04d2 0x32c21080cd018e)) (q (w 0xef2000c2e50002 0x31c09a4011845e 0x13e4375829e824f 0x148406780010196) (w 0x12f20b1c0cf0002 0xe2c18b4165874e 0x13e428585bf04fe 0x147c291852706ea))) (q (q (w 0x624311813883fb 0x7cc16581bf0372 0x142c2df85950122 0x7f4293838b0a36) (w 0x149429184f9018e 0x14741ad8165019e 0x58c00080cf0a46 0x46624e811882c7)) (q (w 0xb1a0f9c1a30dad 0x73407881730b8a 0x9f416c84e883fb 0xac428586670ade) (w 0x73431783730756 0x32c3758525018e 0x33428e852309f2 0x148c0b280cf0a42)))) (q (q (q (w 0x3d4350422f819e 0x5940e681fd0666 0x148c28e835b045e 0x406780c70276) (w 0x34c22240f582c6 0x58e03f8093084a 0x1474000839f0a4d 0x3d40f380010a46)) (q (w 0x10242bb842e82cb 0xbd422441fd88e6 0x8be2db850f0a7a 0x11b420185770851) (w 0x10ca131c1e706b6 0xe2c23b840d0aee 0x7f40f38263063e 0x36c0f384eb03ce))) (q (q (w 0x59607a816501ba 0x68c0d081ef04a9 0xef2010c1cd0042 0x3d423981e70db2) (w 0x7f41ad846c83fb 0x11740f941fd81ea 0x17b40dc812d0262 0x7ce0e686a10b06)) (q (w 0x1084212829b0a15 0x133a12ac52309f2 0x9540d286d702a2 0x79c00083ff008a) (w 0xe0212ac16501ea 0x36406a842500fe 0x3d40f3825504c7 0x95600084f903fa)))))) (q (q (q (q (q (w 0x58e05d81630171 0x58c022826307fd 0x427c8255097a 0x58e0fe80f503ce) (w 0x114204839507f9 0x79c18f84ed0662 0x7f407a81e70206 0x58c06d80dd01ae)) (q (w 0x10241cb83f48207 0x155c010815682c7 0x101428040218276 0x155a0abc3570856) (w 0x36c01081570b46 0xd6c28e80d701ba 0x3d4000813b0206 0x144a010c1fd02ca))) (q (q (w 0x12e207ac44d0516 0x5d419741038dca 0x148c2b2852682af 0x76407041658a4a) (w 0x71c07041e783aa 0x6841a041fd8392 0x140414c842a84ab 0x12a41ba82f284c7)) (q (w 0x12d425784ad0962 0xa26077827d82b2 0x13ec149c2af09f1 0x37c21080530b7e) (w 0x23424442978182 0xa5c14fc081011b 0x6bc0e581990046 0x16d401781490252)))) (q (q (q (w 0x6fc076822b01fa 0x68c010828903e2 0x12a43738638852f 0x12bc25684b10966) (w 0xdd41e685188543 0x153c2ff85148553 0xc3c1c184270552 0x151c07a854a8553)) (q (w 0x1124145850e81eb 0x1442157c53d0a72 0x15042a2844b0516 0x10cc1458422857f) (w 0xaa414c840f085e 0xe3407a82af057e 0xa2e19685ca81eb 0x1414281850109fe))) (q (q (w 0x3d41a5838d0a12 0x150c145853a81eb 0x3d42a685510a92 0x4440d7819900f6) (w 0x78415080fd0292 0x6fc14b80db01ae 0xe341a5828903e2 0x68c07680ef0042)) (q (w 0x3bc010827c81eb 0x12f41ee84ba84fb 0x6fc01b857b098e 0x11940d484668513) (w 0x6620d4c0bb08e6 0x6a403d82fb079e 0x130c0df82890476 0xdc04c41a98842))))) (q (q (q (q (w 0x149428384750992 0x78406980c70352 0x5240218111023e 0x3bc11580fd029a) (w 0x2660d181f101da 0x18ca0d4c0fd0b19 0x127c254841706ea 0x12bc25684b10966)) (q (w 0x36c06b81e10352 0x3b407780210132 0x68c13e81f101ea 0x6640d9858e8133) (w 0x19840a0811d015e 0x9f60c881b481eb 0x3fc073809d014a 0x18407a814f0ca2))) (q (q (w 0x1bc26a40a5849e 0x30a037c0bd03c6 0x50c03781990366 0x9f2037c141023a) (w 0x53c07f809d017a 0xf941098488813b 0x1b1c02d84870902 0x1bc328809d00aa)) (q (w 0x12f2037c1ef014a 0xdc037809d8502 0xe341de80cb018e 0x5d4072406f8696) (w 0x16c01f81b50406 0x4540a58055017e 0xb1c09f8254807f 0xdc04e40558336)))) (q (q (q (w 0xfc04ec3bd00b7 0x1bc37d81f100aa 0xe34010822b0132 0x32c06380cd0696) (w 0x1be0a98074807f 0x1d60cc80810919 0x4e40b8806f0a35 0x47403a406f82a6)) (q (w 0x1be03781b70282 0x12ec25c8185098d 0x2403784bd0876 0x37c1de85bf006e) (w 0x57c0f7834b071a 0x14bc01e85288013 0xf60b78139031a 0x22c012804b05dd))) (q (q (w 0x50c0cc81b900e2 0x1472025c1b70282 0x149c29185210c72 0x1bc2d9804a80df) (w 0xe3403780110842 0x1492008c4210696 0x34c2108011050a 0x54c0f7815f0012)) (q (w 0x14c17582928013 0x2742df81150296 0x154210834b071a 0x460d2834b01be) (w 0x1b3436482f10545 0x67417e807c8097 0x12e148804a80ab 0x12c03683e90a69))))))) (q (q (q (q (q (q (w 0x1492025c34b00de 0x354025806d8886 0x66c0d284210022 0xfc00486fb03e2) (w 0x26010822b0132 0x4609c803d0a55 0x12f201ec11f04a1 0xdc26283f506fe)) (q (w 0x12e1a682e2807f 0x11c4216807f08f9 0x113c06383bd0096 0x12e11d84210986) (w 0x1be210803f00de 0x1d625c82950979 0x140a01fc037007e 0xef4227829502f6))) (q (q (w 0x1a44222409d8986 0x149c291850b097a 0x1bc069809d813a 0xd64277406f807e) (w 0xa9a052c5530a6e 0xbbc17686eb01a6 0x141c2a4840b04d6 0x57c01e806f0a4a)) (q (w 0x1be17f81f102a6 0x34608f80d10d31 0x39e16383c90979 0x39c02a83c90141) (w 0x6940d0819b006e 0x14741a6862680ab 0x12c29385230a42 0x7bc06881a500aa)))) (q (q (q (w 0x8ac004809900de 0x694210806d0042 0x84115809900de 0xdd401d40098012) (w 0x29c03881988077 0x6dc0dc8141023a 0x7c414e801100ab 0x4601082a101e6)) (q (w 0x1b627f82990851 0x35c04c80110779 0x36c067834b071a 0xec26040118012) (w 0x12e426584c7098a 0xe341c2803b8832 0x1244228406f8696 0x141c21884c908ea))) (q (q (w 0x36c06b801100de 0x5b2008c009019e 0xa7401e40e78236 0x39e07981f101ce) (w 0x34601e815301a1 0x34606880e70031 0x13fa01dc03b0991 0x130c2b08539045e)) (q (w 0x19fc300847081cf 0xdc0738503085a 0x4406880e78076 0x35c04c802105fe) (w 0x2406e80cf01b6 0x125424983bc8013 0x7241638447033a 0xd2c1c681bf038e))))) (q (q (q (q (w 0xfd4160843a8023 0xdc26584c5097a 0xd2c1c68011077a 0x322008c0c7019a) (w 0x125400682bd052a 0xb1c2238485033a 0x3260e581c70392 0x132c25e81170875)) (q (w 0xe341de80370972 0x1fc2c040d18696 0x12fc03e85b1006e 0x7540ec8421058e) (w 0x34406983890de2 0x46008838d0192 0x154429282a70749 0x15242a1832d03ce))) (q (q (w 0x6fc1c680110aa2 0x12f4355843a8023 0xedc06484cb098e 0x842064c1bf006e) (w 0x272068c1c9023e 0xdc025409d8192 0x7540ec803b058e 0x132201dc09d01a6)) (q (w 0x14ec1a684c3070a 0x44068803b0a92 0x264010822b05fe 0x18fc00640118012) (w 0x724047819d092a 0xee1c681bf038e 0x10b423884910899 0xee01d806e8097)))) (q (q (q (w 0x1fc0fe86050991 0x141c228843108ea 0x34423d403b8076 0xec07381c70392) (w 0x35c06d80cf05fe 0x8404c80090022 0x3a40cf82fc8013 0x129423c84a306ea)) (q (w 0x460e181c5095e 0x52c0c380bf0369 0x1c1c34581310292 0x16440b081a10dfe) (w 0x20c008403b84ce 0x10e41ba86570032 0x12bc25984a3082e 0xc32008c0b30076))) (q (q (w 0x1c1c345815500d2 0x13c40b0819b0342 0x8400884a701be 0x10841c6800904ce) (w 0x20e110852480df 0x129a037c42100de 0x23e0d280cb0b22 0x6425883b70021)) (q (w 0x4604780c70076 0x137c20e829b08bd 0x6d430984d3013e 0x1bc07f818702ae) (w 0x1a2c09883370292 0x5840d086ff0e0e 0x69c00884a70b22 0x24047842104ce)))))) (q (q (w 0x28425e40118042 0xad429e403b806e 0xd542e0806f8a8a 0xec04d84c3077a) (w 0x14e201dc4210d5e 0x14f204cc54106a6 0x2642e0854506a6 0x11d204ec4c3077a)) (q (w 0x27428384310662 0x52c021803b0026 0x1a2c09883370292 0x66c0d086ff0e0e) (w 0x440c5859102c2 0x24047842104ce 0x118042 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,70375254507567),(2,828758000223346835),(3,1026919682631073927),(4,138554572275806),(6,1080962878159519856),(7,1008910232930467870),(8,1135030264017191006),(9,16174530623),(10,657604719695413264),(11,76171218804135863852015772),(12,95663820357678),(13,132506990485680),(15,851282596503609479),(16,8590704687),(17,96768768532615),(19,109413085282471),(20,4706014259679983407852216439144582),(21,626470504558945242074328580252),(23,96768768655499),(27,516155),(30,71032730677460326759628968),(31,72543814155971476010549311),(37,594258977182926069523681042491),(38,4464621025928227250193),(40,8892272009660182266008),(42,465521978842573524453299568796),(43,67705712620638843091812430),(45,1008908581582602303),(47,11677671470),(51,76473450479738993033724076),(53,1139513522210095258),(54,83571004719193),(55,76170960288477063819280446),(57,103366643605651),(58,1008908579233275962),(59,702613222875979790),(62,810742502202212376),(65,76170591479698578553421912),(67,828761848379859091),(70,76170591479708475366359100),(74,8854950619070727913489),(76,15704408175),(77,1053912689602707518),(81,3800466176732373311510),(82,16107815023),(84,102265185861787),(85,828761848379785363),(86,6862904953532679569543),(87,873792346625597578),(90,8412566580757278351528),(98,1139543211440201929),(112,98967590600824),(113,873792345753075846),(114,873796743799586950),(117,873797843311214726),(120,139104395690157),(123,1026919682631098536),(125,927820696128970767),(128,95668787273862),(129,102264782659642),(130,927840490828922958),(131,101716571013289),(133,1026922431611502712),(135,15100919854),(140,67704347336351772450308125),(145,6973711534159075524758),(146,1053944579064430763),(147,72541415890081911715643480),(148,1053944578930204810),(149,1053943479552794762),(150,1067478468093370536),(154,72541305209617469458333784),(156,1026923531391565992),(162,129207784562827),(173,96218610016398),(177,102264246067216),(178,1135030261869445180),(185,128655411290286),(187,481918149437308975),(188,132503299317935),(192,1139542662825058485),(197,102266259095598),(203,72846488553454369823391887),(212,1058448728581857449),(213,562999985160208413),(214,85765866643483),(216,9335133493863080427697),(224,128657693171867),(233,139104395952333),(237,16980467885),(239,9335133493863080427692),(241,7158124917955404873866),(242,481935743771074586),(244,463918595744325646),(249,1139539361136017562),(250,680095224940453902),(253,1736915),(254,103916399558776),(255,102816485335207),(260,1139543212648267963),(261,8264789925497473319000),(263,76473265980763713637466300),(266,1008919573410086987),(268,101716503920686),(269,130307833077937),(271,936862535504167106),(273,113813010628742),(274,14564253830),(276,7342632900436203716742),(278,1085496717980852429),(281,391845605254864921),(283,3357663239872641736721),(284,1026919682966675598),(286,1062978719843991756),(287,481939042305957930),(288,98967590600818),(293,9298244509318241452204),(296,71032730677460326558285992),(297,102816686669997),(305,1053925883809448025),(307,16174776489),(308,15704998011),(311,711630868967972894),(314,132506722099345),(315,5111721869851849879584009670328366),(316,4501442453182268006429),(321,15637995688),(323,134704738664600),(326,68915413320611903885770907),(327,828760199716397191),(333,4243161012903637934105),(335,623989485401803362545699962940),(338,711616023278788623),(341,8412557569709464420506),(345,936862533691826311),(347,1053944579064004651),(353,9335079445721964413122),(354,8264857495984155508782),(355,1008905284121591904),(356,9335151511563211866289),(359,138553297805468),(362,1049453076279804103),(363,3578947605914223616022),(366,391847254522273806),(368,711654509138894875),(379,5111763976136230225888322193473692),(381,837756402310529047),(383,227),(386,39049885932232582128848140828568436892),(387,76171219033846932370194600),(388,4243246591743059877926),(389,7490224873471770607772),(393,1026923531391606929),(394,15638003880),(396,1008927826257715356),(397,594267439737468368120017854546),(398,3984978655114472972330),(412,689116716839723023),(413,76171219020332837100937416),(417,356563003147327393031738703903),(418,9298239938640216834110),(419,98967590600806),(420,1917051),(421,16108044399),(423,512535589267927192268687269910),(430,3357586670432639229969),(433,50031738740758),(439,8634013089031708565704),(443,3947868970543292342289),(444,1067411942136045615),(445,70727990267164121402572847),(447,508960090515767313),(451,4464630029828476837910),(462,1523835),(465,9297735540978301452348),(467,576523981604765755),(476,8255094843),(477,139100905865302),(488,1139543212648169648),(489,644062579630792729),(490,1085495068646301872),(492,1080944184179867760),(495,80273610948728),(496,139104395583661),(497,4722915984153504366651),(499,15637995687),(504,517964540790104138),(507,4722915980854969483326),(527,4178636939805184212319223371251743),(528,15033630809),(531,1134992876125462556),(542,132506990272685),(547,810742502202245148),(555,1053937981860438171),(564,16980517037),(577,56826302419136743351861262),(578,98967590600790),(581,56826413405905891104096402),(583,1053956675907190982),(584,3468379731462650568729),(586,1135006073687965820),(587,139100905865336),(588,1139544862251368629),(589,623984045235574551670631940184),(607,837768498281513018),(609,16912957563),(616,80273610948694),(619,139104060407995),(621,594258372277114248907949727775),(626,72543149811950203743961174),(646,9334899280843396972712),(682,113813011112078),(684,33247747651866065744683025),(685,123152886472800),(687,72846488427326089177825432),(689,1058448728514674830),(691,1080949679992873053),(692,846779546028163211),(694,1835103),(695,4243215057748501389391),(696,460566288716981280709896552462),(698,684596625544568846),(699,3210012717842962784273),(700,1139543212648366288),(702,1294431),(705,16980418748),(707,102816686686381),(708,67706745750898610778406958),(709,76166901946214259473244185),(712,132503769120943),(713,1134993976173994014),(714,36876480672772091640733722),(715,16913268865),(716,123155906568222),(717,16107962497),(718,62871780463815627174445190),(719,13423403142),(720,16107724911),(721,1139543212647989422),(722,6845816915),(724,8892344067255361183910),(725,8634085096041432768608),(727,15033442406),(728,4868288390580594797715380348108888),(730,11745435790),(732,12550840490),(733,132505715417264),(735,138553498763357),(736,4722929499351238246456),(743,36876480744837932821069866),(745,9298244482926741102748),(751,1139543212648317098),(752,1103505068840812700),(753,139100771729578),(754,1139543212648267957),(756,8744306190573187645514),(760,1085491220020134095),(762,4722911475605000618009),(764,1085497267870892232),(765,8892262999713289330822),(766,1085491219147604166),(768,391847254522282009),(769,4464621029226963206169),(774,33249039131134402605752334),(779,97318457368710),(781,544997684231815238),(789,936862535235461255),(791,544999334170386520),(792,3468402267055859392541),(795,4464621025928226742289),(797,4722884457307113766974),(801,15772237994),(806,932341891634348177),(807,4501415429385480650778),(808,103366643761299),(810,409861653031788558),(812,563003285641355293),(814,8265082710607321956496),(818,7489927593560938135594),(820,132503702012077),(826,927828394320977935),(827,8892393618396201476263),(835,68915929865480813361356946),(837,8412526042313250930856),(838,16980025520),(843,9335079418780842295464),(844,7158183480145401471146),(846,810742502202261534),(847,1067456478330691757),(848,139104060145844),(849,103366643884202),(862,9335151511563211866284),(863,96218677100679),(865,72542411802574017243070481),(869,68727597867098),(874,70729023428980979902275750),(875,139100771778736),(879,1139544862318485692),(886,139100570378413),(891,1053956125748215946),(893,12617949360),(894,8412562071110269894824),(895,132506990280872),(899,16175112368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1302394,get4 s1302394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1302394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xee25782770031 0x16d40a480c10245 0x7ac38380b501fa 0xec258408f83da) (w 0x6bc0fa81988077 0x16d40a48043001e 0x1c1c00980b501fa 0x24010803b011e)) (q (w 0x72c0f681eb037e 0xc1c37f400f8022 0x12f432c843a8077 0x592047c0370996) (w 0xd64274409d8936 0x27204fc49b0a3a 0x840c583210bf6 0x27e04f83bc813b))) (q (q (w 0x130c04e814b00c2 0x33414780210316 0x109a04ec0210316 0x130c1d283a1057a) (w 0x111411984bc8143 0x28427c842508ce 0x1fc16b40a18656 0x114c23b84330996)) (q (w 0x27405085270a12 0x5e401d808f0106 0x6fc37f813703c2 0x1084010818b03da) (w 0x440f5800f0ba6 0x9c401440838012 0x65c190825b06c2 0x7c03281290452)))) (q (q (q (w 0x3f42da8149005e 0x31c0ea81d90d16 0x7b4383808301aa 0x84007818b05fe) (w 0xa6004801103d6 0xbc0cc801f053d 0x27a041c1bf029a 0xc84111408f8986)) (q (w 0x81c0fd409d8296 0x2a41b58079062a 0xbfc040832904ae 0x2740a38059011a) (w 0x6fc04180ff011e 0x4dc0f081830076 0xe942a8403b8dfe 0x16fc1d18165052a))) (q (q (w 0x4dc0f081790076 0x4c2e986ff0656 0xa406c80cb01a6 0x7b400784c30316) (w 0x8400881bf03d6 0x454351400f8012 0x99c2c886fb0d16 0xcea008c1610e0e)) (q (w 0x8a403285fd00a2 0xc440d781990046 0x16d41258149005e 0x72405a81a901fa) (w 0x36c06b801103d6 0x58438380dd019e 0x524098843c8023 0xef42e080988047))))) (q (q (q (q (w 0x1bc2a740298986 0x98c1fb806c8077 0xcdc01d809b0052 0x66c34580230cee) (w 0x36c13385910df6 0x4426181610e0e 0x8406780130032 0xbda011c009001e)) (q (w 0x804014c2070b76 0x1c1c028836b062a 0xe8415d84268077 0x130c1d086cb074a) (w 0x13d402382dc80a3 0x142423b840d0866 0x11d411984c880b3 0x1b628384510862))) (q (q (w 0x4c036805100b1 0x174c37f803b0656 0x4401181bf03d6 0x374009801902c2) (w 0x3c06b80db019e 0x11b2004c0210012 0x130421484490922 0x12c262400f89fe)) (q (w 0x1fc1a740118a06 0x8e14a851c8027 0x10a420186370a39 0xee06980d501ae) (w 0x5e07781a3002d 0x66c0d285f5082d 0x5cc0ef81b104a6 0x12c4256830f039a)))) (q (q (q (w 0x1600280a68097 0x59c189830504a1 0xdfc1f980d5019a 0x12b417f81cd0946) (w 0x17c08781db0432 0x12c0ed821903e2 0x160c010849f0952 0xb32025c009039a)) (q (w 0xac1be8245019e 0xccc05883a90646 0x1ac0b981a10412 0xbfc078850d0272) (w 0x12c0e682670b06 0x2fc0a5402b8012 0x68c35081f3025a 0x7342c186d70df6))) (q (q (w 0x7fc05e81988097 0x5640d8813900d6 0x160c02581ef02a6 0x18bc236404b839a) (w 0x144a028c47108ea 0x16628184ef0ade 0x150c28b831d09e5 0x1642a3405f8c5e)) (q (w 0xec29b405980be 0x14405b80590a76 0xeb4195821b0566 0x22c21080df0162) (w 0x734164837302be 0xee038807b0122 0xf641ef804d0029 0xec04284d10b12)))))) (q (q (q (q (q (w 0x4440af804b0276 0x66403885b9023a 0x6c403581ef03fe 0xac0ac81530272) (w 0x5600481cd0b06 0x4e400a80d700a9 0x160c0f7815302b2 0x24015804b039a)) (q (w 0x1a8409686a2802b 0x5436b86fb0346 0x5600481cd0b06 0x76c01e81590351) (w 0xac17f8015039a 0xf8437e40158012 0x5401dc26702c2 0x240e685830056))) (q (q (w 0xae2b8846e802b 0x147428f855b0611 0x5da01ec5210a46 0x840c5404b82de) (w 0xfc2644021802a 0x1461de804d806e 0x9a41a580cf019a 0xb140a64055802a)) (q (w 0x186c35e821703da 0x18bc17c80f906e6 0x1474292851f007a 0x4d427c85210a46) (w 0x33c06680cb0842 0x31c01086ed0276 0x25201ec34b0012 0x49a02cc6c3072e)))) (q (q (q (w 0x33c06680cb0842 0x12f41d3852280bf 0x17e00a80cf00be 0x1b6262834d0981) (w 0x151c2b385950a25 0x1be1da834d0a06 0x169422482790a1d 0x1b41da806f09fe)) (q (w 0x14841a6851c80df 0x78c061809100de 0x1684052814500c2 0x31c00a80cf00be) (w 0xf601e802105fe 0x3841a38603058d 0x1540ed807d001a 0x6940d0819b0012))) (q (q (w 0xf601e80cf0346 0x15602680d500b5 0x16e07e86d50291 0x132402a80d9007d) (w 0x56402d403f806e 0x131c1c384ba80ab 0x36c02fc41905f6 0xdc26484b9007e)) (q (w 0x16c201fc03d002a 0xb1c03e82ef0026 0xef2009c69d090a 0xd2c00a8269007e) (w 0x14c0ad84be807f 0x28c0f884b703ae 0x130425e82fb02be 0x108401b804d0972))))) (q (q (q (q (w 0x1be20f846080c3 0x1bc0f482dd04dd 0x1ee27284f880f3 0x1e40f482650849) (w 0x10c007807b00de 0x4c07e85b50c9a 0x4e06f815f0842 0x1be25f83970481)) (q (w 0x7c40eb80130021 0x76c03080df02be 0x54010803d007e 0xe5c29140138012) (w 0x58c02c8079897a 0x4c06a83bd00b3 0xfc0ed80610842 0x2400a8021007a))) (q (q (w 0x1f411984468027 0x56c0eb83bb0d3a 0x37c0af805303e2 0x1861a6820a80a7) (w 0x10b403f83630a25 0x354030850308e2 0x4c052806d00a6 0x840ed803d002a)) (q (w 0x4e2108009007e 0x341a3806f07c5 0x4c0d081a3097e 0x2401f81db002a) (w 0x4c06c80508027 0x4c06c8059002a 0x9fc18d403f802a 0x140c2a385210a26)))) (q (q (q (w 0xf401f83b500c2 0x5400980d901a6 0x140c14a8520807f 0xe5c26440518a92) (w 0xee403a40538a9a 0x14e03c8053052a 0xd3427f80230a75 0xfc0288053077a)) (q (w 0x5400980d9009a 0x132402f84b88027 0x3a011c0db006e 0x36c06b83bd069a) (w 0xe7406d80d70022 0x4c01e80150046 0x4e04b81e4801f 0x90c13d80cf00c9))) (q (q (w 0x65c191801b00d2 0xbc00f833307a2 0x68c07e85b500aa 0x1a34345803b05fe) (w 0x840b083e10e0e 0x260048015001e 0x38a007c0fd005d 0x560dd81b902ea)) (q (w 0xcc01a86430691 0x8e13680408043 0x3c2007c15d001d 0xee03385df025e) (w 0x81410682470bf1 0x52201ec48f04b6 0x5201fc15d01fa 0xb411140158ad2))))))) (q (q (q (q (q (q (w 0x8c42e74041806a 0x7dc0fc825a809b 0xc04181836480a3 0x16606b82ce80a7) (w 0x17e2b680cf0af9 0xef2030c3330479 0xefc2a5406780be 0xf042a4406d878a)) (q (w 0x17c318406f877e 0x92412685f880eb 0x1b6036855080f3 0x6a009c0130889) (w 0x81418c401b8666 0x142c00984e880f7 0x13cc1e284ee8027 0x145c1e2851280fb))) (q (q (w 0x13a41e384f280ff 0x11d41e284708103 0xadc1e3851e8107 0x17c0d3818b0226) (w 0x1b6037806c810b 0x178a037c05f0171 0x17e2046c1cd0916 0x23e2c18333041e)) (q (w 0xab2048c05f0175 0x17c00c409580be 0x26602f863a8033 0x62a03bc05f00ed) (w 0x17c000409b80be 0x27602f83448003 0x4204fc05f0c19 0x17c004401180be)))) (q (q (q (w 0x39400e814e8013 0x1afa02fc1750322 0x91c1b7401d803a 0x2861398369043e) (w 0x1ba051c3b30c01 0x6ac25c40a58126 0x29e28484f70882 0xaaa054c2a507f5)) (q (w 0x11423240b3851a 0xf1c2a640b587fa 0x2e61858326816f 0x2ee0ba80710379) (w 0x8e12e80230071 0x97201cc39500cd 0xddc23340bf87a6 0x193a064c3ff0a3e))) (q (q (w 0x25e1d7827f012e 0x32e26383f10975 0x16d407e802f00c9 0x7240a98698805f) (w 0xefc2834065822a 0x6e422b81b681a3 0x3662c9847481a7 0x18206fc0d70b35)) (q (w 0xb542fe40e385fe 0xde01b806e81cf 0x1a6203ac2b900e9 0xbe41b883730592) (w 0xd401083290a7e 0xf640b7854705fe 0x5429b8651036e 0x3da010c0ff09ba))))) (q (q (q (q (w 0x8408a81410d1a 0x32010c0fd0a5a 0x3f401081cf03a2 0x3f40e3800c8043) (w 0x137400a40358392 0x6da00ac03501fe 0x3a601a81150326 0xe2079c033036d)) (q (w 0x47c03685470696 0x3cc1ec85130ca2 0x3f429680e90272 0x3fc00a80350042) (w 0x861d98008802b 0x4cc0064015802a 0xd60bf8149020e 0x66201cc1cd00d9))) (q (q (w 0x62436b40e98d46 0x5d4343800900da 0x3ce26e852d02e2 0x3cc0cc803501d1) (w 0xe404c4035802a 0xd2c29f80210a8e 0x77a04cc035023e 0xd2c04c809d0302)) (q (w 0x66401a811f022a 0x5600a802101e6 0xb41ec4035831e 0x7600a814f003a) (w 0x3f40e385870019 0x2ec01a81bd003a 0xe4004400d802a 0x6443438148803b)))) (q (q (q (w 0x14b426e800d02e2 0x17a006c0150176 0x6ec0c8814f005a 0x5426e800d036e) (w 0x1b406f808c801b 0x6540dc80710012 0x5426e811d015e 0x166a006c00d003a)) (q (w 0x148a00ac59708d2 0x84033401d8726 0x147c28e8353002a 0x3b419e86fe802b) (w 0x147c00e8014805b 0x761df854c802b 0xd61e8810d0af1 0x2e201cc5ab0a39))) (q (q (w 0xf1c000405f8242 0x68416380e10432 0xb7420740678346 0x119c2cc800080e3) (w 0x132415b8342811b 0x26c00083c70762 0x26406484bc8133 0x1a340a8816b011a)) (q (w 0xf1c25e409b8136 0x133204ec2b7010a 0xc020405180a2 0x86c0e084d68007) (w 0x6e401282b304c2 0x126408e817d01d6 0x1cc2b1814f029a 0x1060a68239039a)))))) (q (q (q (q (q (w 0x155412e821b041d 0x16e02d868a80e7 0xfb420785770881 0x19d405240af886a) (w 0x35c067843f08c2 0x2ee06e859a8173 0x1324067823308e9 0x114406d84310a0e)) (q (w 0x3262cd80d7078a 0x166c06d80cf0021 0x242cd80d70192 0x3261df84948023) (w 0x29405740df81c2 0x404013862a814b 0x108c04b842e804f 0x29c16e8419081e))) (q (q (w 0xfac0d680a2812f 0x25c02280a907ea 0x35c0f7819902de 0x36413a836b01b6) (w 0x9410e80cf062a 0x9cc12e823104be 0x1642f840258b2e 0x97c01282250b3e)) (q (w 0x153a012c59704e6 0x29417d401d803a 0x35c06780d90122 0x10c00c80dd01b6) (w 0x9cc01380250b2e 0x8400c80090b2e 0x165c00440258022 0x9400b80d7004f)))) (q (q (q (w 0x26416340258022 0x19c0f881510136 0x23417f84690076 0x99c00c80d5018e) (w 0xbfc2ef403b83ba 0x120a022c111056e 0x16600483b1092e 0xebc039804d0b5d)) (q (w 0x150c27085310762 0x7c402c80430012 0x2405b83c7092e 0x4241bc8366809b) (w 0x12c264405985f2 0x8c403a85168097 0x66406080890446 0x132405b80590096))) (q (q (w 0x99c0df81690a86 0x10c2025c009078e 0x24c11980370672 0x16bc283804b011a) (w 0x13242288045009a 0xec2d18019078e 0x46201bc0670012 0x241d78267037e)) (q (w 0x15a022c011097a 0x30a025c0c10156 0x199401140038006 0x21c0758003017a) (w 0xe26a86170096 0x8e02e80890159 0x147c29180390005 0xffc2ac85990046))))) (q (q (q (q (w 0xb1c346815102d6 0x49401b8445008a 0xec41d7801900ce 0x168c04e80210076) (w 0x11a400880250012 0x97a001c011004a 0x33c2ce40238506 0x8c073825901ba)) (q (w 0xf541b4833d000e 0x68c0d0827300a6 0xa1c1d5400783de 0xb0c2f880a103da) (w 0x168c139805301b6 0x108c05f84648047 0xaa01bc27309ee 0x40c14d402b80ee))) (q (q (w 0xac20c845b0972 0xec1bd84c68077 0x640218031006e 0x2d417080948063) (w 0x32c25c402b8056 0xc412e82310056 0x64045819901ca 0x18c37b402b84e6)) (q (w 0x185c0a8802b0016 0x123c113821d06d6 0x81406285f10562 0x1c06e80cf0046) (w 0x9cc06b805101b6 0xebc1d885a30006 0x4401080250012 0x6406e80b88007)))) (q (q (q (w 0x2e00184b70042 0x8e00483bf09e5 0x2c27480810001 0x601080190006) (w 0xba001c0810011 0x1a3434585b5003e 0x33c01184f50dda 0x584383859101ba)) (q (w 0xe00180110002 0x8c345802d09e9 0x1c1c00181a10346 0xe008800102c2) (w 0xda41f383370079 0x1a2c13983d50b52 0x58438381a10346 0x2c23485968017))) (q (q (w 0x6840d180090d16 0x1a5a005c1610e0e 0x1c1c013801f8dda 0x65a012c1610016) (w 0xbfc00485970666 0x3bc07685b500b6 0x960b08707004a 0x3bc00b833300b5)) (q (w 0xc5200bc1610e0e 0x7c1ea87070052 0x1441b48137002e 0x1644012827301ae) (w 0x58438380030016 0x22000c0110002 0x1040cc40038b36 0x3842f181ff0286)))))))) (q (q (q (q (q (w 0x14c436b81590272 0x341e284e100ca 0x194085800900da 0x1f41e2853109c2) (w 0x36000800d0012 0x460e6869f0d41 0x7e205835d08a1 0x6400f83c509b5)) (q (w 0x35c067807f0106 0x2400680bb0042 0x2c42f0400d8006 0x4ac104822d0dbe) (w 0x3dc01981a10b22 0xbfc09c85e30372 0x73423482670b06 0x340008081004e))) (q (q (w 0x14035401f8012 0x160c059805f0272 0x19a40e6833304ce 0x71c06481fc800b) (w 0x102c2bb8430804b 0x2401083bf01a2 0x142414c858a8053 0x37401485510866)) (q (w 0x33c00480d901b6 0x35c0048005003a 0x64000801f019e 0x282002c00d0042) (w 0xf54270801d8622 0x7c0048023077e 0xf52010c00d02d2 0x8427184f5003a)))) (q (q (q (w 0x7c00480df02d2 0x4e4069401d801a 0x740e682670b06 0x4334800502e6) (w 0x6a400e4005801a 0x164436b81c7004a 0x4334800502c2 0x13d2002c009001a)) (q (w 0x2c01181050022 0x68c0d0800d0002 0x11a400381048003 0x68c0d0801f001a) (w 0x123a000c0050002 0x157c19f83370506 0x35c06d827307aa 0x68406f80cf03de))) (q (q (w 0x13d2003c0090346 0x1400080070046 0x152000c00d003e 0x81403c400581da) (w 0x2e0768016800f 0xb1a003c20d000d 0x21411f400d84ce 0x73416384bd000a)) (q (w 0x1628f800103ae 0x85400285e90759 0x148c03080390a3e 0x142c17f81d308d2) (w 0xec41d78001049e 0x166c1e380270012 0xb8403740058012 0x102c06680d508ea))))) (q (q (q (q (w 0xf1c1d983b1013e 0x33423a4011846a 0x93c008804f01f6 0x1a432e4011878e) (w 0x2c01a801b0646 0xfc36b81dd0252 0x68c13385b5001e 0xf8417f868d0d16)) (q (w 0x9c000824f02c2 0x150c00885168017 0x14c400584b10b46 0x2401385250992) (w 0x734078400f8002 0x23c058807a8023 0x4e40b9806b0bca 0x734133801101c2))) (q (q (w 0x14c4013800b001e 0x4f2007c00309c2 0xec40d385a3013a 0x5ac1ff804902a2) (w 0x6400080270d1a 0x3c1e3851b0016 0x5e00180090766 0x12f40b9800701c5)) (q (w 0x14000824f002e 0xf1c28d800b004e 0x1e001800f0012 0x9c0e680110019) (w 0x3c0018009078e 0x54163400d800e 0x2c00685a3000e 0x3c00483c70a36)))) (q (q (q (w 0x4a003c003004e 0x147c003826703ba 0x2c00685a3097a 0x2401383c70a36) (w 0x3c00282b10006 0x101a001c001049e 0x15ba002c40b078a 0x423984630532)) (q (w 0x1044232846d08ea 0x1e00180cf01b6 0x114420582370a2d 0x114c11b840c8017) (w 0x400583bf0a32 0x1c00180dd01ae 0x1952005c0090766 0x1c4220400d8766))) (q (q (w 0x342ba400f8766 0x35c06d83b3001e 0x3600480070006 0x16d4346802d0d15) (w 0x1004004800502c2 0x10c027804707e6 0x374003800b001a 0x30002)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h80 h91 h95 h96 h109 h123 h128 h184
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s1302394 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1730 98),Z3911,(R (R u1 Z18 1) u2 2)⟩,⟨(R u91 Z541 91),Z2083,Z3994,(R u91 Z541 91)⟩,⟨(R Z966 u115 115),(R u98 (R u82 Z2583 82) 98),(R Z4119 u107 107),(R Z966 u115 115)⟩,⟨(R u82 Z1329 82),(R (R Z3015 u121 121) u124 124),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u34 Z1810 34),(R Z3929 u107 107),(R u65 Z127 65)⟩,⟨Z652,Z2242,(R Z4024 u109 109),Z652⟩,⟨Z1069,Z2736,Z4137,Z1069⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z3199 u190 190),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩⟩,⟨⟨(R Z299 u66 66),(R u34 Z1906 34),(R Z3950 u107 107),(R Z299 u66 66)⟩,⟨(R u80 Z755 80),Z2349,(R Z4059 u115 115),(R u80 Z755 80)⟩,⟨Z1156,Z2799,(R Z4159 u121 121),Z1156⟩,⟨Z1510,(R u63 Z3266 63),Z1510,Z1510⟩⟩,⟨⟨Z346,(R (R Z2010 u111 111) u119 119),Z3969,Z346⟩,⟨(R u82 (R u65 Z859 65) 82),(R u63 Z2401 63),(R Z4100 u124 124),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 Z1217 96),Z2897,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1551,Z3641,Z1551,Z1551⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1737 98),(R Z3915 u121 121),(R u65 Z27 65)⟩,⟨(R u91 Z555 91),(R u98 Z2160 98),Z4000,(R u91 Z555 91)⟩,⟨(R u82 Z1000 82),(R (R Z2616 u59 59) u179 179),(R Z4123 u107 107),(R u82 Z1000 82)⟩,⟨(R u123 (R u91 Z1371 91) 123),(R (R Z3096 u59 59) u188 188),(R u123 (R u91 Z1371 91) 123),(R u123 (R u91 Z1371 91) 123)⟩⟩,⟨⟨(R Z189 u66 66),(R u98 Z1829 98),(R Z3934 u115 115),(R Z189 u66 66)⟩,⟨(R Z667 u109 109),(R Z2297 u173 173),(R Z4028 u115 115),(R Z667 u109 109)⟩,⟨Z1074,(R (R Z2752 u119 119) u125 125),(R Z4142 u115 115),Z1074⟩,⟨(R Z1469 u157 157),(R (R Z3225 u125 125) u128 128),(R Z1469 u157 157),(R Z1469 u157 157)⟩⟩,⟨⟨Z310,(R u98 Z1942 98),(R Z3955 u115 115),Z310⟩,⟨(R u80 Z808 80),Z2374,(R Z4063 u124 124),(R u80 Z808 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2805,(R Z4163 u124 124),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u96 Z1528 96),(R u63 Z3272 63),(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨(R u80 Z388 80),Z2021,Z3973,(R u80 Z388 80)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2456 u176 176),Z4105,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u96 Z1226 96),(R (R Z2909 u119 119) u128 128),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z1574 u27 27) u32 32),Z3868,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1746,Z3919,(R u65 Z31 65)⟩,⟨Z618,(R (R Z2193 u59 59) u171 171),(R Z4012 u121 121),Z618⟩,⟨Z1023,Z2692,(R Z4128 u109 109),Z1023⟩,⟨(R u91 Z1381 91),(R u63 Z3128 63),(R u91 Z1381 91),(R u91 Z1381 91)⟩⟩,⟨⟨(R u65 Z233 65),Z1852,(R Z3938 u124 124),(R u65 Z233 65)⟩,⟨(R u80 Z701 80),Z2329,(R Z4032 u124 124),(R u80 Z701 80)⟩,⟨(R u82 Z1109 82),Z2768,(R Z4150 u124 124),(R u82 Z1109 82)⟩,⟨Z1479,(R u63 Z3234 63),Z1479,Z1479⟩⟩,⟨⟨Z334,(R Z1979 u167 167),(R Z3959 u124 124),Z334⟩,⟨(R u80 Z814 80),(R u63 Z2385 63),(R Z4082 u107 107),(R u80 Z814 80)⟩,⟨Z1182,(R u63 Z2815 63),(R Z4167 u124 124),Z1182⟩,⟨Z1535,Z3328,Z1535,Z1535⟩⟩,⟨⟨(R u65 Z443 65),Z2043,Z3977,(R u65 Z443 65)⟩,⟨(R u82 Z910 82),(R (R Z2461 u16 16) u176 176),(R Z4111 u121 121),(R u82 Z910 82)⟩,⟨(R u91 Z1262 91),(R (R Z2934 u59 59) u185 185),(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3899,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1764,Z3924,(R u1 Z99 1)⟩,⟨Z634,Z2233,Z4020,Z634⟩,⟨Z1057,(R Z2721 u181 181),(R Z4132 u109 109),Z1057⟩,⟨(R (R u91 Z1388 91) u95 95),(R u63 Z3138 63),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩⟩,⟨⟨Z244,Z1881,Z3943,Z244⟩,⟨(R (R Z748 u16 16) u143 143),Z2333,(R Z4054 u107 107),(R (R Z748 u16 16) u143 143)⟩,⟨Z1126,Z2788,(R (R Z4155 u115 115) u121 121),Z1126⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3245 63),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z342,Z1997,Z3963,Z342⟩,⟨(R u96 (R u80 Z820 80) 96),(R u63 Z2394 63),(R Z4092 u115 115),(R u96 (R u80 Z820 80) 96)⟩,⟨(R u96 Z1213 96),(R u63 Z2823 63),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u96 Z1540 96),Z3606,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨Z455,Z2054,Z3981,Z455⟩,⟨Z917,Z2499,(R Z4115 u107 107),Z917⟩,⟨(R u82 Z1316 82),Z2977,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3906,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1731 98),(R Z3912 u115 115),(R u65 Z24 65)⟩,⟨(R u91 Z544 91),(R (R (R Z2111 u107 107) u109 109) u121 121),(R Z3995 u107 107),(R u91 Z544 91)⟩,⟨Z970,(R u98 (R u82 Z2586 82) 98),(R Z4120 u107 107),Z970⟩,⟨(R u82 Z1331 82),(R (R Z3092 u59 59) u188 188),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1826 98),(R Z3930 u109 109),(R u65 Z128 65)⟩,⟨Z656,Z2243,Z4025,Z656⟩,⟨Z1070,(R (R Z2747 u119 119) u125 125),(R Z4138 u121 121),Z1070⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z3200 u190 190),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩⟩,⟨⟨Z300,(R u98 Z1932 98),(R Z3951 u109 109),Z300⟩,⟨(R (R Z776 u95 95) u111 111),Z2367,Z4060,(R (R Z776 u95 95) u111 111)⟩,⟨Z1158,Z2800,(R Z4160 u124 124),Z1158⟩,⟨Z1519,(R u63 Z3267 63),Z1519,Z1519⟩⟩,⟨⟨Z347,Z2011,(R Z3970 u107 107),Z347⟩,⟨(R u82 (R u65 Z862 65) 82),(R u63 Z2402 63),Z4102,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 Z1222 96),Z2901,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u63 Z1568 63),Z3644,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1739 98),(R Z3916 u124 124),(R u65 Z28 65)⟩,⟨(R Z560 u107 107),Z2166,(R Z4006 u115 115),(R Z560 u107 107)⟩,⟨(R u82 Z1007 82),(R (R Z2619 u59 59) u179 179),(R Z4124 u109 109),(R u82 Z1007 82)⟩,⟨(R u91 Z1375 91),(R u63 Z3125 63),(R u91 Z1375 91),(R u91 Z1375 91)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1836 98),Z3935,(R u1 Z211 1)⟩,⟨(R Z668 u109 109),(R Z2299 u173 173),Z4029,(R Z668 u109 109)⟩,⟨Z1075,Z2753,Z4144,Z1075⟩,⟨(R Z1470 u157 157),(R (R Z3226 u125 125) u128 128),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨Z314,(R u98 Z1943 98),Z3956,Z314⟩,⟨(R u96 (R u80 Z809 80) 96),Z2375,Z4064,(R u96 (R u80 Z809 80) 96)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2808 63),Z4164,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u96 Z1529 96),Z3317,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨(R u80 Z399 80),Z2031,Z3974,(R u80 Z399 80)⟩,⟨(R u82 Z903 82),(R (R Z2458 u16 16) u176 176),Z4107,(R u82 Z903 82)⟩,⟨(R u96 Z1228 96),(R (R Z2910 u119 119) u128 128),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z3895,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1751,Z3920,(R u65 Z32 65)⟩,⟨Z621,(R (R Z2195 u59 59) u171 171),(R Z4014 u124 124),Z621⟩,⟨Z1038,(R (R Z2694 u115 115) u124 124),(R Z4129 u109 109),Z1038⟩,⟨(R u123 (R u91 Z1382 91) 123),(R u63 Z3135 63),(R u123 (R u91 Z1382 91) 123),(R u123 (R u91 Z1382 91) 123)⟩⟩,⟨⟨(R u65 Z237 65),Z1854,Z3939,(R u65 Z237 65)⟩,⟨Z724,Z2330,Z4033,Z724⟩,⟨(R u82 Z1113 82),Z2781,Z4152,(R u82 Z1113 82)⟩,⟨Z1490,(R u63 Z3236 63),Z1490,Z1490⟩⟩,⟨⟨Z336,(R Z1982 u167 167),Z3960,Z336⟩,⟨(R u96 (R u80 Z815 80) 96),(R u63 Z2388 63),(R Z4084 u109 109),(R u96 (R u80 Z815 80) 96)⟩,⟨(R u96 Z1210 96),(R u63 Z2817 63),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1536,Z3445,Z1536,Z1536⟩⟩,⟨⟨(R u65 Z446 65),Z2045,(R Z3978 u121 121),(R u65 Z446 65)⟩,⟨(R u82 Z912 82),(R u80 Z2476 80),(R Z4112 u124 124),(R u82 Z912 82)⟩,⟨(R u91 Z1264 91),Z2965,(R u91 Z1264 91),(R u91 Z1264 91)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3900,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1770,Z3926,(R u1 Z101 1)⟩,⟨Z643,Z2235,Z4021,Z643⟩,⟨Z1058,(R Z2722 u181 181),Z4134,Z1058⟩,⟨Z1394,(R u63 Z3139 63),Z1394,Z1394⟩⟩,⟨⟨Z249,Z1894,Z3945,Z249⟩,⟨(R (R Z749 u16 16) u143 143),Z2339,(R Z4055 u109 109),(R (R Z749 u16 16) u143 143)⟩,⟨Z1129,Z2793,(R (R Z4156 u115 115) u124 124),Z1129⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3246 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z343,(R (R Z2005 u111 111) u119 119),Z3965,Z343⟩,⟨(R u96 (R u80 Z822 80) 96),(R u63 Z2396 63),Z4094,(R u96 (R u80 Z822 80) 96)⟩,⟨Z1214,(R u63 Z2824 63),Z1214,Z1214⟩,⟨(R u96 Z1541 96),Z3613,(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨Z512,Z2059,Z3982,Z512⟩,⟨Z936,(R (R Z2538 u115 115) u121 121),(R Z4116 u107 107),Z936⟩,⟨(R u82 Z1319 82),Z2978,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z3907 u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1735 98),Z3913,(R u65 Z25 65)⟩,⟨(R u91 Z546 91),(R u34 Z2119 34),(R Z3996 u107 107),(R u91 Z546 91)⟩,⟨(R u82 Z997 82),(R u98 (R u82 Z2587 82) 98),(R (R Z4121 u107 107) u121 121),(R u82 Z997 82)⟩,⟨(R u82 Z1332 82),(R (R Z3093 u59 59) u188 188),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1827 98),Z3931,(R u65 Z129 65)⟩,⟨Z658,(R (R Z2273 u107 107) u124 124),Z4026,Z658⟩,⟨Z1071,(R (R Z2748 u119 119) u125 125),(R Z4139 u124 124),Z1071⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z3201 u190 190),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩⟩,⟨⟨Z308,(R u98 Z1936 98),Z3952,Z308⟩,⟨(R u80 Z804 80),Z2369,Z4061,(R u80 Z804 80)⟩,⟨Z1161,Z2802,Z4161,Z1161⟩,⟨Z1520,(R u63 Z3269 63),Z1520,Z1520⟩⟩,⟨⟨Z348,Z2019,(R Z3971 u109 109),Z348⟩,⟨(R u82 (R u65 Z864 65) 82),Z2435,(R Z4103 u107 107),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u96 Z1223 96),(R (R Z2906 u119 119) u128 128),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u63 Z1569 63),Z3854,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1740 98),Z3917,(R u65 Z29 65)⟩,⟨Z565,Z2174,Z4008,Z565⟩,⟨(R u82 Z1009 82),Z2647,(R Z4126 u109 109),(R u82 Z1009 82)⟩,⟨(R u123 (R u91 Z1376 91) 123),(R u63 Z3126 63),(R u123 (R u91 Z1376 91) 123),(R u123 (R u91 Z1376 91) 123)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1837 98),Z3936,(R u65 Z231 65)⟩,⟨(R Z669 u109 109),(R Z2300 u173 173),Z4030,(R Z669 u109 109)⟩,⟨(R u82 Z1103 82),Z2755,Z4146,(R u82 Z1103 82)⟩,⟨(R Z1471 u157 157),(R (R Z3227 u125 125) u128 128),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨Z317,(R u98 Z1948 98),Z3957,Z317⟩,⟨(R u96 (R u80 Z811 80) 96),(R Z2377 u109 109),Z4080,(R u96 (R u80 Z811 80) 96)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2811 63),(R (R Z4165 u121 121) u124 124),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u96 Z1530 96),Z3321,(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨(R u1 Z417 1),Z2040,(R Z3975 u115 115),(R u1 Z417 1)⟩,⟨(R u82 Z906 82),(R (R Z2459 u16 16) u176 176),(R Z4108 u115 115),(R u82 Z906 82)⟩,⟨Z1231,Z2920,Z1231,Z1231⟩,⟨(R u96 (R u80 Z1646 80) 96),Z3896,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1754,Z3921,(R (R u65 Z34 65) u66 66)⟩,⟨Z622,Z2229,Z4016,Z622⟩,⟨Z1051,(R (R Z2697 u115 115) u124 124),(R (R Z4130 u109 109) u121 121),Z1051⟩,⟨(R u123 (R u91 Z1383 91) 123),(R u63 Z3136 63),(R u123 (R u91 Z1383 91) 123),(R u123 (R u91 Z1383 91) 123)⟩⟩,⟨⟨(R u65 Z238 65),Z1866,Z3940,(R u65 Z238 65)⟩,⟨(R (R Z746 u16 16) u143 143),Z2331,Z4052,(R (R Z746 u16 16) u143 143)⟩,⟨(R u82 Z1115 82),Z2782,(R Z4153 u115 115),(R u82 Z1115 82)⟩,⟨(R Z1494 u95 95),(R u63 Z3238 63),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨Z340,(R Z1983 u167 167),Z3961,Z340⟩,⟨(R u96 (R u80 Z817 80) 96),(R u63 Z2390 63),Z4086,(R u96 (R u80 Z817 80) 96)⟩,⟨Z1211,(R u63 Z2820 63),Z1211,Z1211⟩,⟨(R u96 Z1538 96),Z3488,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨(R u65 Z447 65),Z2047,(R Z3979 u124 124),(R u65 Z447 65)⟩,⟨(R u82 Z914 82),(R u80 Z2479 80),Z4113,(R u82 Z914 82)⟩,⟨(R u91 Z1273 91),Z2966,(R u91 Z1273 91),(R u91 Z1273 91)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3902,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1779,Z3927,(R u65 Z125 65)⟩,⟨Z647,Z2239,Z4022,Z647⟩,⟨Z1063,(R Z2724 u181 181),(R Z4135 u115 115),Z1063⟩,⟨Z1410,(R u63 Z3140 63),Z1410,Z1410⟩⟩,⟨⟨Z261,(R Z1900 u109 109),Z3948,Z261⟩,⟨(R u80 Z751 80),Z2345,Z4056,(R u80 Z751 80)⟩,⟨(R Z1153 u151 151),Z2794,(R Z4157 u115 115),(R Z1153 u151 151)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z344,(R (R Z2008 u111 111) u119 119),Z3967,Z344⟩,⟨(R u96 (R u80 Z823 80) 96),(R u63 Z2398 63),Z4096,(R u96 (R u80 Z823 80) 96)⟩,⟨Z1215,Z2859,Z1215,Z1215⟩,⟨(R u96 Z1542 96),Z3632,(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨Z516,Z2063,Z3986,Z516⟩,⟨(R u91 Z948 91),(R u34 (R u18 Z2560 18) 34),(R Z4117 u107 107),(R u91 Z948 91)⟩,⟨(R u82 Z1323 82),Z3010,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z3908 u109 109),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1736 98),Z3914,(R u65 Z26 65)⟩,⟨(R u91 Z550 91),(R u98 Z2157 98),(R Z3998 u109 109),(R u91 Z550 91)⟩,⟨(R u82 Z998 82),(R (R Z2615 u59 59) u179 179),(R (R Z4122 u107 107) u124 124),(R u82 Z998 82)⟩,⟨(R u91 Z1369 91),(R (R Z3094 u59 59) u188 188),(R u91 Z1369 91),(R u91 Z1369 91)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1828 98),Z3933,(R u65 Z130 65)⟩,⟨(R Z666 u109 109),Z2283,Z4027,(R Z666 u109 109)⟩,⟨Z1072,(R (R Z2750 u119 119) u125 125),Z4140,Z1072⟩,⟨Z1447,(R (R Z3224 u125 125) u128 128),Z1447,Z1447⟩⟩,⟨⟨Z309,(R u98 Z1937 98),Z3954,Z309⟩,⟨(R u96 (R u80 Z806 80) 96),Z2371,(R Z4062 u121 121),(R u96 (R u80 Z806 80) 96)⟩,⟨Z1167,Z2804,(R Z4162 u121 121),Z1167⟩,⟨(R u96 Z1527 96),(R u63 Z3270 63),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z2020,Z3972,(R (R Z379 u16 16) u136 136)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2446,(R Z4104 u109 109),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u96 Z1225 96),(R (R Z2907 u119 119) u128 128),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u63 Z1573 63),Z3866,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 (R Z1745 u66 66) 98),Z3918,(R u65 Z30 65)⟩,⟨Z573,(R (R Z2191 u59 59) u171 171),Z4010,Z573⟩,⟨Z1021,Z2652,(R (R Z4127 u109 109) u115 115),Z1021⟩,⟨(R u123 (R u91 Z1377 91) 123),(R u63 Z3127 63),(R u123 (R u91 Z1377 91) 123),(R u123 (R u91 Z1377 91) 123)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1839 98),(R Z3937 u121 121),(R u65 Z232 65)⟩,⟨Z671,(R Z2302 u173 173),(R Z4031 u121 121),Z671⟩,⟨(R u82 Z1107 82),Z2767,(R Z4148 u121 121),(R u82 Z1107 82)⟩,⟨Z1478,(R u63 Z3232 63),Z1478,Z1478⟩⟩,⟨⟨Z320,Z1958,(R Z3958 u121 121),Z320⟩,⟨(R u96 (R u80 Z813 80) 96),(R Z2380 u109 109),(R Z4081 u107 107),(R u96 (R u80 Z813 80) 96)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2814 63),(R Z4166 u121 121),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1533,Z3327,Z1533,Z1533⟩⟩,⟨⟨(R u65 Z434 65),Z2042,Z3976,(R u65 Z434 65)⟩,⟨(R u82 Z907 82),(R (R Z2460 u16 16) u176 176),Z4110,(R u82 Z907 82)⟩,⟨Z1235,(R (R Z2933 u59 59) u185 185),Z1235,Z1235⟩,⟨(R u96 (R u80 Z1649 80) 96),Z3897,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩⟩⟩,⟨⟨⟨Z88,Z1763,Z3922,Z88⟩,⟨Z628,Z2230,Z4018,Z628⟩,⟨Z1053,Z2706,(R (R Z4131 u109 109) u124 124),Z1053⟩,⟨(R u123 (R u91 Z1387 91) 123),(R u63 Z3137 63),(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩⟩,⟨⟨(R u65 Z239 65),Z1867,Z3942,(R u65 Z239 65)⟩,⟨(R (R Z747 u16 16) u143 143),Z2332,Z4053,(R (R Z747 u16 16) u143 143)⟩,⟨(R u82 Z1120 82),Z2783,(R Z4154 u115 115),(R u82 Z1120 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 Z3240 63),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z341,Z1988,Z3962,Z341⟩,⟨(R u96 (R u80 Z819 80) 96),(R u63 Z2392 63),Z4090,(R u96 (R u80 Z819 80) 96)⟩,⟨Z1212,(R u63 Z2821 63),Z1212,Z1212⟩,⟨(R u96 Z1539 96),Z3496,(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨(R u65 Z449 65),Z2051,Z3980,(R u65 Z449 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2482 u111 111) u128 128),(R (R Z4114 u107 107) u109 109),(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1286 u121 121),Z2969,(R Z1286 u121 121),(R Z1286 u121 121)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3905,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1796 u107 107) u115 115),Z3928,(R u65 Z126 65)⟩,⟨Z650,Z2240,(R Z4023 u107 107),Z650⟩,⟨Z1064,(R Z2726 u181 181),Z4136,Z1064⟩,⟨Z1414,(R Z3198 u190 190),Z1414,Z1414⟩⟩,⟨⟨(R Z295 u66 66),(R Z1903 u109 109),Z3949,(R Z295 u66 66)⟩,⟨(R u80 Z752 80),Z2348,Z4058,(R u80 Z752 80)⟩,⟨(R Z1154 u151 151),Z2795,Z4158,(R Z1154 u151 151)⟩,⟨Z1500,(R u63 Z3265 63),Z1500,Z1500⟩⟩,⟨⟨Z345,(R (R Z2009 u111 111) u119 119),Z3968,Z345⟩,⟨(R u80 Z825 80),(R u63 Z2399 63),(R Z4098 u121 121),(R u80 Z825 80)⟩,⟨(R u96 Z1216 96),Z2871,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1546,Z3633,Z1546,Z1546⟩⟩,⟨⟨Z519,Z2076,Z3992,Z519⟩,⟨(R u91 Z960 91),(R u98 (R u82 Z2577 82) 98),(R (R Z4118 u107 107) u115 115),(R u91 Z960 91)⟩,⟨(R u82 Z1325 82),(R (R Z3013 u121 121) u124 124),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3909,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
