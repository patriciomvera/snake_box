import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2514688 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11611234443) (lf 113813011087502) (lf 3490127)) (node (lf 43433863667727) (lf 132503030800529) (lf 6241738779) (lf 105562780467216)) (node (lf 47832447000599) (lf 101717107974297) (lf 132507057627309) (lf 2031736)) (node (lf 87421510402190) (lf 56630687899719) (lf 3227907) (lf 87421510402190))) (node (node (lf 13356032135) (lf 15906349229) (lf 1728595) (lf 3408231)) (node (lf 113811198697607) (lf 4094074931) (lf 6376054815) (lf 136349643374616)) (node (lf 100615985488019) (lf 9150418326558640242840) (lf 1085497268139327664) (lf 100615985488019)) (node (lf 160532187676712) (lf 963883583378350214) (lf 3440927) (lf 160532187676712))) (node (node (lf 11476787339) (lf 792729753094504590) (lf 14832836821) (lf 3441009)) (node (lf 1204243) (lf 31339772796951) (lf 62129454243913) (lf 126454441230366)) (node (lf 14563877015) (lf 4094074909) (lf 66528306077785) (lf 14563877015)) (node (lf 127005338443943) (lf 1663051) (lf 3506479) (lf 127005338443943))) (node (node (lf 918828892453707914) (lf 62125695639569) (lf 118761685926038) (lf 3375485)) (node (lf 7748434236364146507923) (lf 100617260679318) (lf 136905372803241) (lf 117660629778496)) (node (lf 10671579275) (lf 35738222010417) (lf 1711438234930479164) (lf 10671579275)) (node (lf 7046832169) (lf 15906513101) (lf 3473729) (lf 7046832169)))) (node (node (node (lf 9799024774) (lf 4094009387) (lf 44535523123217) (lf 3473751)) (node (lf 113809185431691) (lf 8855301943827363070096) (lf 1558297153620230170) (lf 126453501706256)) (node (lf 47830836371463) (lf 136902151184567) (lf 1974385) (lf 47830836371463)) (node (lf 10671562897) (lf 56630687883271) (lf 3350935) (lf 10671562897))) (node (node (lf 900812294652502150) (lf 26941189349391) (lf 5839151123) (lf 3539303)) (node (lf 7600842263877932630150) (lf 12685058227) (lf 1612345848116297798) (lf 113260167282716)) (node (lf 118208171532423) (lf 1548467) (lf 203417436438578) (lf 118208171532423)) (node (lf 12081004712) (lf 7047028807) (lf 3178789) (lf 12081004712))) (node (node (lf 13624500363) (lf 96218677297294) (lf 16443416725) (lf 3359091)) (node (lf 3422773267) (lf 11437260579666835947558) (lf 57731273269289) (lf 105564793733166)) (node (lf 1269787) (lf 12953559197) (lf 13872528070710125068344) (lf 1269787)) (node (lf 127005875364007) (lf 113813212455051) (lf 3309875) (lf 127005875364007))) (node (node (lf 25839664226315) (lf 132503030849709) (lf 66526426882073) (lf 3473789)) (node (lf 99516339626131) (lf 66524279136309) (lf 1117024664621220008) (lf 136352327729216)) (node (lf 51131384569883) (lf 11806492703664571351088) (lf 1056831) (lf 51131384569883)) (node (lf 15637749927) (lf 1695823) (lf 3178821) (lf 15637749927)))) (node (node (node (lf 2617434119) (lf 7315365933) (lf 114912858316945) (lf 3391835)) (node (lf 96217938927759) (lf 1378131176279400466) (lf 6241755165) (lf 86871619387416)) (node (lf 100615582834835) (lf 106115288703129) (lf 13577380161131920359472) (lf 100615582834835)) (node (lf 12953297049) (lf 118211393167559) (lf 3547567) (lf 12953297049))) (node (node (lf 2885804043) (lf 11142112670088899674150) (lf 14228807826) (lf 3342697)) (node (lf 44533509398543) (lf 12416622741) (lf 128108608413863) (lf 131951865233436)) (node (lf 7895918115861830975622) (lf 1466539) (lf 8121131061) (lf 7895918115861830975622)) (node (lf 56628540153895) (lf 14564270279) (lf 3162407) (lf 56628540153895))) (node (node (lf 112709673787531) (lf 26941189333009) (lf 12617996333166656897094) (lf 3252619)) (node (lf 12013707411) (lf 101717107957927) (lf 13282196222757367775272) (lf 105565330604086)) (node (lf 1946378251) (lf 864795044384964764) (lf 136905574121656) (lf 1946378251)) (node (lf 1035927981531660455) (lf 1679437) (lf 3473719) (lf 1035927981531660455))) (node (node (lf 43431850270727) (lf 106114751783057) (lf 119311441764505) (lf 3408255)) (node (lf 1237015) (lf 31339772715033) (lf 199018853187658) (lf 131955220676686)) (node (lf 17044242358287) (lf 106115490054320) (lf 1056881) (lf 17044242358287)) (node (lf 15637881001) (lf 12322848423588720590862) (lf 3342661) (lf 15637881001)))) (node (node (node (lf 11208351879) (lf 15906218155) (lf 132505178579089) (lf 3539291)) (node (lf 113810124955787) (lf 12282388627) (lf 778327) (lf 117657945423896)) (node (lf 118208171548823) (lf 136902151184537) (lf 132506990739664) (lf 118208171548823)) (node (lf 86871888822416) (lf 127008023109831) (lf 3473689) (lf 86871888822416))) (node (node (lf 5033517067) (lf 97318524510375) (lf 14564368595) (lf 3539307)) (node (lf 14026940559) (lf 16443154581) (lf 127558852591782) (lf 105563719991326)) (node (lf 1253401) (lf 1548349) (lf 16645005524) (lf 1253401)) (node (lf 56628540137479) (lf 15638077641) (lf 3359023) (lf 56628540137479))) (node (node (lf 95118293082253) (lf 62125695688721) (lf 119311441748119) (lf 3449251)) (node (lf 14161207443) (lf 828762948696850582) (lf 132506789404841) (lf 126456051843126)) (node (lf 10671595675) (lf 4228309039) (lf 7852630109) (lf 10671595675)) (node (lf 1384489) (lf 14832738507) (lf 3350935) (lf 1384489))) (node (node (lf 25840603750411) (lf 132504104607917) (lf 136903762026649) (lf 3539327)) (node (lf 17044108140551) (lf 66524816023593) (lf 1941613) (lf 131955757547606)) (node (lf 10551960982613777367054) (lf 1745101) (lf 8657969217) (lf 10551960982613777367054)) (node (lf 3154468875) (lf 114363102478534) (lf 3359055) (lf 3154468875))))) (node (node (node (node (lf 1138823) (lf 11745452171) (lf 1712209) (lf 3359063)) (node (lf 81605370723237347941498886) (lf 132504104607889) (lf 1558297154291384394) (lf 113259361976336)) (node (lf 30238650327059) (lf 136901614297269) (lf 16108069068) (lf 131956831289446)) (node (lf 10671595673) (lf 56630687948871) (lf 3260675) (lf 10671595673))) (node (node (lf 7305658333200028598407) (lf 8707709976289488486540) (lf 5839167571) (lf 3424615)) (node (lf 113811198828687) (lf 7852171315) (lf 6375989279) (lf 86871887822876)) (node (lf 118208171532435) (lf 9150449853405433495704) (lf 7852548179) (lf 118208171532435)) (node (lf 1417385) (lf 1035941177416278150) (lf 3473695) (lf 1417385))) (node (node (lf 13624270987) (lf 96768768688294) (lf 16443449557) (lf 3457393)) (node (lf 1812127763) (lf 34638441930791) (lf 62129454243881) (lf 131951999451166)) (node (lf 12416393353) (lf 4094009373) (lf 66528305946681) (lf 12416393353)) (node (lf 100616656707719) (lf 630859) (lf 3522863) (lf 100616656707719))) (node (node (lf 918828892453732493) (lf 62126769446929) (lf 118761685827734) (lf 3391869)) (node (lf 86321931657363) (lf 1515577) (lf 1117024664621465800) (lf 1572928)) (node (lf 711654513434574986) (lf 11806492703664705601592) (lf 1711438234930348092) (lf 711654513434574986)) (node (lf 7046897705) (lf 15906611405) (lf 3506497) (lf 7046897705)))) (node (node (node (lf 1105927) (lf 7315234859) (lf 62127843434513) (lf 3490135)) (node (lf 87420906365063) (lf 1466419) (lf 761941) (lf 131951059927056)) (node (lf 47832447049751) (lf 101717107875993) (lf 13577380161132188991568) (lf 47832447049751)) (node (lf 12953313433) (lf 12027664488512367419398) (lf 3449251) (lf 12953313433))) (node (node (lf 900812294652559497) (lf 26941189316623) (lf 679955) (lf 3178857)) (node (lf 7600842271574581174410) (lf 12148170901) (lf 1612345848116297766) (lf 117658213859356)) (node (lf 118209782210711) (lf 1548459) (lf 203416228479026) (lf 118209782210711)) (node (lf 1368103) (lf 7047094345) (lf 3195173) (lf 1368103))) (node (node (lf 7453250302387237781643) (lf 1450033) (lf 9003002018649834406036) (lf 3391859)) (node (lf 5570256915) (lf 11437260579666835947542) (lf 66528037642313) (lf 113261375242286)) (node (lf 17044376608779) (lf 12685058205) (lf 13872528070709319761976) (lf 17044376608779)) (node (lf 127005338427527) (lf 13826097355) (lf 3359031) (lf 127005338427527))) (node (node (lf 43431850270731) (lf 106114751783081) (lf 66526426865689) (lf 3539325)) (node (lf 117110136348821) (lf 35737953558569) (lf 7315677259) (lf 117661569302606)) (node (lf 51131384569869) (lf 12953559225) (lf 778303) (lf 51131384569869)) (node (lf 12416589993) (lf 44535523139655) (lf 3195205) (lf 12416589993)))) (node (node (node (lf 4764917767) (lf 11879686315) (lf 132505178595529) (lf 3440987)) (node (lf 113810124972175) (lf 12282405043) (lf 14832795852) (lf 100065759117336)) (node (lf 118207768879251) (lf 136902151184565) (lf 132507057856721) (lf 118207768879251)) (node (lf 12953297041) (lf 127007486189767) (lf 3383707) (lf 12953297041))) (node (node (lf 5033287691) (lf 11142112670088899674126) (lf 14363025554) (lf 3359083)) (node (lf 10035389090457605750796) (lf 16443187381) (lf 15571148998) (lf 136349911810076)) (node (lf 7896026205551489900690) (lf 1466523) (lf 958549) (lf 7896026205551489900690)) (node (lf 30239724199943) (lf 15638012103) (lf 3309863) (lf 30239724199943))) (node (node (lf 95118293049483) (lf 62125695688745) (lf 12617996333166656897046) (lf 3375481)) (node (lf 14161191059) (lf 101717107957911) (lf 13282196226605859799080) (lf 113261912113206)) (node (lf 2080595987) (lf 4362592311) (lf 136905573990584) (lf 2080595987)) (node (lf 1035923583082487942) (lf 6241755211) (lf 3506487) (lf 1035923583082487942))) (node (node (lf 25840603766799) (lf 132504104607919) (lf 136903762043081) (lf 3441023)) (node (lf 17044108140563) (lf 66524279136297) (lf 199018853187626) (lf 136353267253326)) (node (lf 10551960965571011592206) (lf 178126521466952) (lf 1056833) (lf 10551960965571011592206)) (node (lf 15637749897) (lf 12322848423038629232654) (lf 3162439) (lf 15637749897)))) (node (node (node (lf 13355835527) (lf 12685025453) (lf 132505178546321) (lf 3318163)) (node (lf 113811198697611) (lf 100067639189650) (lf 778319) (lf 1245208)) (node (lf 100615582834823) (lf 136901614182553) (lf 132506990739632) (lf 100615582834823)) (node (lf 105563720745104) (lf 118211393151111) (lf 3244315) (lf 105563720745104))) (node (node (lf 9597722763) (lf 97318524510351) (lf 14832804051) (lf 3285391)) (node (lf 114910844559497) (lf 9002857885867424759956) (lf 15503769766) (lf 113260301500446)) (node (lf 48932092846103) (lf 4362575925) (lf 16645005492) (lf 48932092846103)) (node (lf 10847144907794660253702) (lf 15638143177) (lf 3408175) (lf 10847144907794660253702))) (node (node (lf 112711552868493) (lf 35737416605713) (lf 119311441649815) (lf 3473785)) (node (lf 12013756563) (lf 101167352135846) (lf 136904835915977) (lf 131953610063926)) (node (lf 10537361555) (lf 4228309023) (lf 7852630077) (lf 10537361555)) (node (lf 3825541159) (lf 15906480331) (lf 3375425) (lf 3825541159))) (node (node (lf 43432789794827) (lf 132503030833297) (lf 136903761928345) (lf 86871082516496)) (node (lf 30238650343447) (lf 66524816023577) (lf 925805) (lf 136353804124246)) (node (lf 10671579287) (lf 14228750536) (lf 3162371) (lf 10671579287)) (node (lf 1342097980676988938) (lf 936862535504150670) (lf 3408207) (lf 1342097980676988938))))) (node (node (node (node (lf 1204359) (lf 95669055742090) (lf 62127843434573) (lf 3408215)) (node (lf 87420906365067) (lf 7084346957107568115856) (lf 1558297154291384346) (lf 117657408552976)) (node (lf 47830836371475) (lf 106115288719529) (lf 16108069036) (lf 136354877866086)) (node (lf 10671595665) (lf 47834057990151) (lf 3293443) (lf 10671595665))) (node (node (lf 13745036271623) (lf 1433647) (lf 696403) (lf 3457383)) (node (lf 6420178585566483398790) (lf 4094107701) (lf 843875) (lf 100066027552796)) (node (lf 118209782145171) (lf 9150449853405299277976) (lf 203417436569682) (lf 118209782145171)) (node (lf 1482921) (lf 1035945575462789254) (lf 3490079) (lf 1482921))) (node (node (lf 11476885643) (lf 96768768688270) (lf 14564368533) (lf 3482023)) (node (lf 3422740499) (lf 31339772698647) (lf 66527500755017) (lf 136350046027806)) (node (lf 14564139161) (lf 12953559221) (lf 13872528070710125199448) (lf 14564139161)) (node (lf 127005875314855) (lf 647243) (lf 3162419) (lf 127005875314855))) (node (node (lf 1171471) (lf 106114751783085) (lf 118211594469526) (lf 3416479)) (node (lf 99516071190675) (lf 35737953558581) (lf 1080992019110232232) (lf 126456722931776)) (node (lf 1286173) (lf 11806492703664705601584) (lf 1711438234393477180) (lf 1286173)) (node (lf 11879653543) (lf 15906480269) (lf 3522881) (lf 11879653543)))) (node (node (node (lf 2617368583) (lf 4094042157) (lf 62127843418129) (lf 3539287)) (node (lf 96216999387271) (lf 3691421747) (lf 761933) (lf 136349106503696)) (node (lf 47832446984199) (lf 136901614297257) (lf 13577380161132188991536) (lf 47832446984199)) (node (lf 12953313425) (lf 12027736546106405347334) (lf 3482023) (lf 12953313425))) (node (node (lf 1138699) (lf 34637770743847) (lf 118211795902611) (lf 3211625)) (node (lf 7600842271574581174406) (lf 16443154611) (lf 1612345848116068390) (lf 1277980)) (node (lf 118209782145159) (lf 1548443) (lf 2007157) (lf 118209782145159)) (node (lf 30239724216359) (lf 7047159881) (lf 3309861) (lf 30239724216359))) (node (node (lf 86321394720907) (lf 35737416622125) (lf 1761367) (lf 3424627)) (node (lf 5570453523) (lf 11437260579666835849238) (lf 66528037642281) (lf 1425454)) (node (lf 2080612379) (lf 12684992669) (lf 136904835801273) (lf 2080612379)) (node (lf 127005875298439) (lf 13691871370) (lf 3408183) (lf 127005875298439))) (node (node (lf 17043571204103) (lf 97318524493969) (lf 66526426767385) (lf 3359103)) (node (lf 954862087519248530) (lf 35737953558553) (lf 7315480619) (lf 1687630)) (node (lf 8117414155484147122316) (lf 12953559217) (lf 210015311609918) (lf 8117414155484147122316)) (node (lf 15637815465) (lf 12322848423588720623686) (lf 3260741) (lf 15637815465)))) (node (node (node (lf 13355786375) (lf 12684992683) (lf 114912858284177) (lf 3473755)) (node (lf 113811198713999) (lf 100617462112403) (lf 14832795804) (lf 105563317338136)) (node (lf 87421443301511) (lf 136901614280857) (lf 132507057856689) (lf 87421443301511)) (node (lf 12953264273) (lf 113812943986823) (lf 3244303) (lf 12953264273))) (node (node (lf 2885902347) (lf 11142112670088899641358) (lf 6241820755) (lf 3391851)) (node (lf 9731956877) (lf 12685058197) (lf 15571148966) (lf 95668115193886)) (node (lf 7896026202252887867526) (lf 1400987) (lf 958517) (lf 7896026202252887867526)) (node (lf 56628540203047) (lf 13490512009) (lf 3162411) (lf 56628540203047))) (node (node (lf 112710479093899) (lf 35737416622097) (lf 12617996333166656798742) (lf 3408249)) (node (lf 10403111059) (lf 101717107859607) (lf 136905372803303) (lf 117659958689846)) (node (lf 2080595979) (lf 4362592303) (lf 1121530463204868280) (lf 2080595979)) (node (lf 1035927981128999046) (lf 7315628109) (lf 3522871) (lf 1035927981128999046))) (node (node (lf 43432789811215) (lf 132503030849681) (lf 119311441666201) (lf 3473791)) (node (lf 30238247673875) (lf 66524279136281) (lf 199018852991018) (lf 1753174)) (node (lf 10551960982613777399830) (lf 1679561) (lf 8658034801) (lf 10551960982613777399830)) (node (lf 1400875) (lf 114912858300615) (lf 3211591) (lf 1400875)))) (node (node (node (lf 11208417415) (lf 11879686285) (lf 941365585509941392) (lf 3514795)) (node (lf 96217938911367) (lf 1482805) (lf 778271) (lf 126454038577176)) (node (lf 118207768879239) (lf 7084382990303170461848) (lf 132506990543024) (lf 118207768879239)) (node (lf 105563720712336) (lf 127007486173319) (lf 3359007) (lf 105563720712336))) (node (node (lf 13624254603) (lf 97318524477583) (lf 16443416787) (lf 3375473)) (node (lf 14027202705) (lf 1499191) (lf 1908841) (lf 117658348077086)) (node (lf 10330428896601853558792) (lf 4362575917) (lf 16443408564) (lf 10330428896601853558792)) (node (lf 10847144912192706764806) (lf 15638012041) (lf 3440943) (lf 10847144912192706764806))) (node (node (lf 112711552966797) (lf 35737416572945) (lf 118211661586583) (lf 3187075)) (node (lf 14161240211) (lf 101167352135830) (lf 136904835915945) (lf 136351656640566)) (node (lf 10537361547) (lf 4228243487) (lf 7315628093) (lf 10537361547)) (node (lf 7046766631) (lf 13758980237) (lf 3408193) (lf 7046766631))) (node (node (lf 25840603750407) (lf 106114751733905) (lf 977398781112287384) (lf 95667175669776)) (node (lf 47830836387863) (lf 94300641405253634983526424) (lf 893005) (lf 1884262)) (node (lf 10671579279) (lf 1630279) (lf 3187075) (lf 10671579279)) (node (lf 11745468587) (lf 114363102478478) (lf 3440975) (lf 11745468587))))) (node (node (node (node (lf 1204363) (lf 1417261) (lf 62127843434569) (lf 3424599)) (node (lf 96216999387275) (lf 8855234388183685070992) (lf 1558297154291318810) (lf 1179664)) (node (lf 30238650327047) (lf 106115288719513) (lf 15906472108) (lf 136355548954736)) (node (lf 12953313437) (lf 56630151012359) (lf 3326211) (lf 12953313437))) (node (node (lf 84122371432583) (lf 26941189349415) (lf 712787) (lf 3506535)) (node (lf 7600770206283894702214) (lf 12416622771) (lf 1892455) (lf 105563585773596)) (node (lf 100615985488007) (lf 12685041835) (lf 203417436569650) (lf 100615985488007)) (node (lf 1482925) (lf 5973286983) (lf 3522847) (lf 1482925))) (node (node (lf 13624369291) (lf 96768768655502) (lf 16443482325) (lf 3539313)) (node (lf 5570224147) (lf 30239992635415) (lf 66527500754985) (lf 100067235512366)) (node (lf 7969822186296669536392) (lf 12953559213) (lf 13872528070710125199416) (lf 7969822186296669536392)) (node (lf 100617059360903) (lf 614411) (lf 3277107) (lf 100617059360903))) (node (node (lf 17043571204107) (lf 97318524526737) (lf 1777753) (lf 3441021)) (node (lf 117108257235091) (lf 31339772813337) (lf 1117020816129196200) (lf 131954281152576)) (node (lf 33537051025429) (lf 11806492703664705568816) (lf 1056863) (lf 33537051025429)) (node (lf 12416524455) (lf 8707854109071898132620) (lf 3547567) (lf 12416524455)))) (node (node (node (lf 4764852231) (lf 7315267629) (lf 132505178595533) (lf 3359067)) (node (lf 113809185431687) (lf 3691405331) (lf 761885) (lf 85772107743256)) (node (lf 87421443301523) (lf 136901614297241) (lf 13577380161132188794928) (lf 87421443301523)) (node (lf 10537345169) (lf 12027736550504451858438) (lf 3514795) (lf 10537345169))) (node (node (lf 1812062219) (lf 25841409253391) (lf 14363033811) (lf 3309929)) (node (lf 1187857) (lf 12685090997) (lf 1612345298024710182) (lf 126454307012636)) (node (lf 6715326495144419672198) (lf 12013887643) (lf 991349) (lf 6715326495144419672198)) (node (lf 56628003282983) (lf 14027399367) (lf 3326245) (lf 56628003282983))) (node (node (lf 95117487743115) (lf 35737416622121) (lf 48934106587159) (lf 3506547)) (node (lf 10134659219) (lf 11437260579116744491030) (lf 13282160193960348811304) (lf 131953073193006)) (node (lf 1946378259) (lf 106115557073053) (lf 136905574121688) (lf 1946378259)) (node (lf 819750800968704134) (lf 13826089098) (lf 3424567) (lf 819750800968704134))) (node (node (lf 25839664226311) (lf 132503030849705) (lf 136903762043093) (lf 3383707)) (node (lf 954862087519273109) (lf 66524816023607) (lf 6644391979) (lf 126457662455886)) (node (lf 1302559) (lf 12953526449) (lf 1056889) (lf 1302559)) (node (lf 12416524425) (lf 12322848423588720623630) (lf 3293509) (lf 12416524425)))) (node (node (node (lf 10134610055) (lf 11611234445) (lf 132505178595473) (lf 3490139)) (node (lf 96217938911371) (lf 12148170899) (lf 14832730268) (lf 113259898847256)) (node (lf 100615985504407) (lf 136902151184553) (lf 132506789224625) (lf 100615985504407)) (node (lf 864778000343957648) (lf 127008023060679) (lf 3522833) (lf 864778000343957648))) (node (node (lf 5033385995) (lf 11142112669538808283150) (lf 6241853525) (lf 3457387)) (node (lf 11879456911) (lf 16443220149) (lf 127558852591782) (lf 100066161770526)) (node (lf 7896026205551489900678) (lf 103366039781530) (lf 136905641074869) (lf 7896026205551489900678)) (node (lf 56628003266567) (lf 14564335817) (lf 3309867) (lf 56628003266567))) (node (node (lf 112711552835723) (lf 62126769446959) (lf 12617996332616565440534) (lf 3424633)) (node (lf 12013723795) (lf 100617327796375) (lf 132506789404873) (lf 1490998)) (node (lf 10404098780955983101962) (lf 4362592287) (lf 136904768684216) (lf 10404098780955983101962)) (node (lf 1035927981531652230) (lf 14027432139) (lf 3211577) (lf 1035927981531652230))) (node (node (lf 43433863553039) (lf 106114751766673) (lf 136903762043033) (lf 3506559)) (node (lf 47830433718291) (lf 66524816023605) (lf 199018181902378) (lf 126458199326806)) (node (lf 10551960982613777399822) (lf 1745097) (lf 8658034753) (lf 10551960982613777399822)) (node (lf 3154485291) (lf 114912858267791) (lf 3342663) (lf 3154485291)))) (node (node (node (lf 13355901063) (lf 15906250925) (lf 1080978823225868432) (lf 3359079)) (node (lf 113810124955783) (lf 3825639475) (lf 6376054863) (lf 131951596797976)) (node (lf 118209782161559) (lf 9150449853405433594008) (lf 132506722107568) (lf 118209782161559)) (node (lf 105563586494608) (lf 127008023044231) (lf 3408159) (lf 105563586494608))) (node (node (lf 10403045515) (lf 96218744414351) (lf 14295916693) (lf 3408241)) (node (lf 7674638247921714299016) (lf 31339772796967) (lf 66528037642343) (lf 1294366)) (node (lf 12416393367) (lf 4362575901) (lf 2039929) (lf 12416393367)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 3457327) (lf 100617059377319))) (node (node (lf 918820095555379338) (lf 62126769446953) (lf 118761685926086) (lf 3219847)) (node (lf 14161436819) (lf 101167352037526) (lf 136905372803273) (lf 113262583201856)) (node (lf 10671579283) (lf 1581121) (lf 1711438234930479196) (lf 10671579283)) (node (lf 3825606697) (lf 14832771277) (lf 3440961) (lf 3825606697))) (node (node (lf 43432789794823) (lf 132504104607913) (lf 1117012018828214424) (lf 100065222246416)) (node (lf 30238247673863) (lf 106115288719541) (lf 892973) (lf 1966192)) (node (lf 10671546511) (lf 47834058006599) (lf 3195139) (lf 10671546511)) (node (lf 96218878664843) (lf 114363102445710) (lf 3457359) (lf 96218878664843))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c2634382590d99 0x1c2e12c82630d91 0x1c2c33e82570d01 0x1c2e1db837a8cfb) (w 0x1c3620083af07f9 0x187a387c37d0951 0x19bc2ce47118cde 0x1c4e0ba859d8bb6)) (q (w 0x1c5631186590b79 0x1c5e37e84bf0e01 0x196a38cc66f0bb5 0x196e31285470b1a) (w 0x178a2f2c5910bc9 0x178e2d283670b1e 0x177c38dc6590cad 0x1c7e1b385470e3b))) (q (q (w 0x190632b86590c81 0xdea390c5470a22 0x19bc2dc447588ea 0xd541a986c68b73) (w 0x1c9625f85448e47 0x1c9e2c9866d0ad9 0x19b2394c66f0ca5 0x186c2d6472b8cde)) (q (w 0x1cb61b981a10bde 0x12bc397c58d0c49 0x1cae39586528e63 0x1cd639287338ada) (w 0x172a39bc6530a8d 0x196c25547398e52 0x1cee0f484e88cb7 0xffc39ec3d70e15)))) (q (q (q (w 0x1d06337863c8e7f 0x10541bd47438cda 0xf241bd47458822 0x1d262c885a68e8f) (w 0xd9a3a5c1b50461 0x19dc2b6474d84ae 0x15b42c886788e9f 0x19142d145a78b4e)) (q (w 0xdf420045a38b7e 0x1d4e1be83fe8ea3 0x1d56368835b0d71 0x10023abc4990de9) (w 0x127435f473f8e7e 0x171632e85c48eb3 0xb223adc12b0301 0x12c4273475d85de))) (q (q (w 0xf241fc475f8766 0xf8428d4761881e 0x133428647638a3e 0xedc231425384a6) (w 0x1d0430f4765875e 0xe8c207837a8c3f 0x135428d4767875e 0x1dae0e484b48ed3)) (q (w 0x19823b6c4770aad 0x19142ff45938b26 0x180630e86008bff 0x17722e7c58b0b9d) (w 0x183a2eec6630cca 0xe641fc460f8cde 0x19ce339856c8edf 0x16fa23ac47108e9))))) (q (q (q (q (w 0x178411a87718b1a 0x2404c86ec8ee7 0x1dde05186cc8eeb 0x19bc2e547798dda) (w 0x1ce639c82cc8b97 0x1dee16685cb0bb5 0x1694166858f0ba5 0x181e32c86068efb)) (q (w 0x19bc301477f8b42 0x16823c0c6530c07 0x191433a47838b9e 0x8d42dfc56d0b7e) (w 0x16462c885c28f0b 0x9122e1c6070bf9 0x72417041ff83fe 0x1e2633286628f0f))) (q (q (w 0x154a2c7c58f0b49 0xbbc38045a588ee 0x1e3636b86e30f17 0x6842eb865f0b55) (w 0x1e3e05182448baf 0x16ba3c8c5e906e5 0x9222c4c1a10b12 0x1ada2d7c2030136)) (q (w 0x80c004479386a6 0x1b2a3cbc6cd0f2b 0x6023ccc099012e 0x1e760b0879b812e) (w 0x223cfc3590d91 0x1e8e0b087a182be 0x1e9637183530dad 0xdc23d3c0a30301)))) (q (q (q (w 0x199430847a984e6 0x12143d6c6050f57 0x1ec61cc83fe8f5f 0x1c023d9c56f0e01) (w 0x1cbc30447b58aea 0x1ee622a84ad0f6f 0xffc1fc80430149 0x1ef60e482488f77)) (q (w 0x15b41b287190cd9 0x2238cc33f0cdb 0xd5435a45af8b5e 0xd7436446b58d72) (w 0x5e235ac6b506ae 0xbf22f1c3570bc6 0xaac07642fd8bae 0x175e0a686ac81db))) (q (q (w 0x26c364c2030489 0x8d42d181788f7f 0x10b423047c186ba 0x146c1dc84e68f87) (w 0x9ac12347c58a3a 0x187433b47c7837e 0x1f262d381788cef 0xb723dac7b50dfd)) (q (w 0xeec28f47cb8532 0xf5c20f47cd876e 0x1f3e1ff8401076e 0x1ab2321c58d0c85) (w 0x135c1df47d1891e 0xde420f43bf8826 0x19bc31947d386ee 0x1f5e1ce83fe8fab)))))) (q (q (q (q (q (w 0xc7e19181a5063d 0xc8e0d181a70641 0xd9a3ecc25506cd 0x15ac2b382550ee6) (w 0x193632c864c8ee7 0x1922319c7410c65 0x13e428d466f8cde 0x146c1f085068fb7)) (q (w 0x7ac14247dd8a3e 0x1f861cd80228fbf 0x17762b185dd06c5 0x192c3f1c6650b99) (w 0x164e2c986488fcb 0x152a324c18b0641 0x18cc27a47e78ca6 0x162c33346338a1e))) (q (q (w 0x19522c5c6570ac6 0x1fa62af86578f12 0x1bb23a8c3c10ea1 0x19742bd47eb8936) (w 0x68400085a90fdb 0x1fc60fb81f90fdf 0x192a3f9c52f0d89 0x19bc32947f58cca)) (q (w 0x62c17a869a8cdf 0x192c33286208fef 0x1c043fb878c8c97 0x15ec00047f7857a) (w 0xebc1d2457b8afa 0x1fe63c4863e8afb 0xff23fdc52f0a51 0x1a822bec4010afa)))) (q (q (q (w 0xdea3fec2ed05de 0x6d411b47ff8826 0x200e07881809003 0x1742402c1b5095d) (w 0xbbc1b3458d8b1a 0x1d063a085f8900f 0x2002404c2ef0d71 0x191431b48018ad6)) (q (w 0x85410d82449017 0x203e0f28244901b 0x12bc164858d0c49 0x199431a458d8ad6) (w 0x18d618283708c4b 0x1fac1f4809f0ee9 0x204e25e84a89023 0x205636782550d15))) (q (q (w 0x205240bc22504ae 0x13ec2b248158cfa 0x206e14582dc9033 0x3ba40ec2f50dd1) (w 0x3be07082b1088a 0x188a40fc4fb0a1d 0x1c5425746238cb2 0x74c0f382dc8cb3)) (q (w 0x208e1cc84009043 0x151a412c03f07f9 0x8423247398e72 0x11041bd4827803a) (w 0x20ae05183fc9053 0x17e2416c39107f1 0x69c14445f98e52 0x14740f684e68e53))))) (q (q (q (q (w 0x1194370482f8a32 0x20ce1cd84649063 0x20d6292866f0a91 0xc92308c7e30c21) (w 0xacc29e47e38346 0x152241bc54f0aae 0x1294372483988d2 0x12f4296854e9077)) (q (w 0x18f4330850d0abe 0x12f42ab483d8ace 0x154c0f884e4907f 0x202c27a48418a9e) (w 0x211605184009087 0x17a2410c82105c1 0x17a61b980010fda 0xe823f6c4bd0aa1))) (q (q (w 0xde424b48478762 0x11c2004495892a 0x2126039867e892f 0x3f40ba46c78d8e) (w 0x1cac2a4484b8942 0x2136297872b8ada 0x120c427c7ab0ce1 0x1e0c0bc48518ada)) (q (w 0xcfc1b147838596 0xf8c28348538ae6 0x215e27d84f090ab 0x5600a83b50051) (w 0x135428f43b583de 0x92c25e851e90b3 0x216e17d83670a96 0x21761e2814d090d)))) (q (q (q (w 0x120c31b86450c29 0xdea31bc3c509ee 0x19163e6851b0a02 0x92242fc39908c9) (w 0x643dd480f901e 0x11c41247bb87fe 0x136026804a904b 0x21860e284d90969)) (q (w 0x19de2b686770c15 0xb7a431c6710ad9 0x19c2432c1c30616 0x198e2b686630cca) (w 0x17c41b946658abe 0x182e30e860a8be3 0x19e42eac5e70ba9 0x1182338c56d0596))) (q (q (w 0xfe2433c45f003e 0x117a434c3fd0036 0x117a435c8670746 0x21a41d2486d88ce) (w 0x740e9486f87f2 0x5d2438c2db05ba 0x1d0c2b648738216 0x21d625f84a88e87)) (q (w 0x137425a81e70aad 0x13740e284b490ef 0x142c3fc855e90f3 0x12d401083a090f7) (w 0xe7425d487d8966 0x12cc39d84ba90ff 0x220626a854e8e77 0xdca441c1e909c9))))))) (q (q (q (q (q (q (w 0x77426945ef8bde 0x185a0eec4a9095e 0xce41b846178c3a 0x15b442784848c3b) (w 0x22161cc845e909f 0x154a443c4d50a31 0x34407648898612 0x20561af881481db)) (q (w 0x1c92408c8110eb1 0xe4c1df47258aea 0x219608d8864877f 0x1d72129c57504a5) (w 0xd6c439475d86a6 0x1e0e1ad878290e7 0x238cc5730e31 0x161c00045858b0a))) (q (q (w 0x15fe2bf80008b0f 0x22c0c5810001 0x16a40d040018b06 0x16a62d581a08b07) (w 0xdca0d0c5ad0341 0x17b41b945ab8bd6 0x16b633c856c86e7 0x165a2b6c6750ad9)) (q (w 0x19742f945978bce 0x16c632e85b08bcf 0x15fa2dac65d0b69 0x197c2d4457f8cbe) (w 0x16ae32f85aa8b53 0x22c0c6510b01 0x18ec1b940018c76 0x161630d858486e7)))) (q (q (q (w 0x161a2f5c61b0bdd 0x7a43af45878bb2 0x17b625088728bb3 0xfca2f7c37d07f1) (w 0x17fc244845702e2 0x19cc2b687ab0c0e 0x1eac2fd417190c6 0x68c273851e8be7)) (q (w 0x20bc30dc507043e 0x19461e288508c77 0x197600280d91041 0x143a32fc7270bb5) (w 0x1e0422946758e86 0x170c1f946798a92 0x1d7e02183cc8b87 0x141a428c3ff07f2))) (q (q (w 0x21ce28c851f043e 0x142a445c33d0b11 0x123c42e450b8e86 0x223e32f8366911b) (w 0x143c448c7f90ac1 0xd9c38e854a9127 0x169e2d381748e3b 0xb6a33ac4fb0ce9)) (q (w 0x48c004489583ca 0x17ce2f98482912f 0x3f424287ad08a5 0x19e244cc42708d2) (w 0x185c31346798202 0xf141c184a90906 0x226e18b81a88c4f 0x13ac2af489d8626))))) (q (q (q (q (w 0x13ae3c484830a4a 0xda244fc5ff07e5 0xffa450c66b0bca 0x228e0218003074a) (w 0x22452c28b0a51 0x22453c1270242 0xbd433c48a98032 0xcfc2c585488cf3)) (q (w 0x14922c5c52f091e 0x18b426748ab8fea 0xa2c29348ad8b52 0x161c2fb838c915f) (w 0x22c626a887c871b 0x155a459c42108c1 0x123c24248b58612 0x13ec2af48b7829a))) (q (q (w 0x117c06c84309173 0x135c25948bb88c6 0x22fe1cb84b2917b 0x23061d983af0a31) (w 0xa42461c2830a3d 0x162431848c58582 0x232629788b8918f 0x232e25d83b30969)) (q (w 0xd9a466c2a90535 0x36c16e48cf8bb6 0x23461c1845081b7 0x234e1bb83af1175) (w 0xe5e1bb83971175 0x135e1ba84d710e5 0x73a46ac30906e1 0x235e25a84b30042)))) (q (q (q (w 0xdea39ec4390e79 0x11bc1bd48d989be 0x136c25948db88e6 0x22fe26d88be91bb) (w 0x237e25983b110f9 0x11ee23d847906f5 0x1c2e22083df0e15 0x23861bb84df106d)) (q (w 0x155a471c53d0aa5 0xee441b48e58632 0x16d40fd48e786ee 0x193429245b58b06) (w 0xa6417048e98ce6 0x12b625e84ac91d7 0x14f2476c2b70a79 0x157a477c4e5034a))) (q (q (w 0x109c46848f18a46 0x148233bc67711a3 0x135a479c50104f6 0x3ec0ba44d7876e) (w 0x23de19d836291eb 0x17ba47cc34706e1 0x183c22884830782 0xe6425945ef8c06)) (q (w 0xfe41d8886e91f7 0x23fe29b855291fb 0x74a480c43d06f5 0x149a481c4e109aa) (w 0x22ea482c535051a 0x382483c3770722 0x14bc2b140e781ce 0x16ae2d585f49213)))))) (q (q (q (q (q (w 0x6c626381b10955 0x17ba263c10b02f1 0x640e745ef884e 0x12f4125850c9217) (w 0x20a2486c55106e2 0xecc1fc482987b2 0x24461ed8518921f 0x244e20784d50ede)) (q (w 0x20b248ac40f0ffd 0x1d7c1ff482d8826 0x21423afc3990ede 0xf6c30d49178722) (w 0x244648888728c37 0xa4230dc61b105d 0x73443f49198b8e 0x247621c84309237))) (q (q (w 0xe6423180d91109 0x37406a885e923f 0x12cc1dd873a9243 0x193e305864e9247) (w 0x73a46ec39311b9 0xf6c1fc492583ca 0x24a62138452924f 0x19e2228c42708a1)) (q (w 0x115a33cc52f084e 0xb6a3d6c4830f5a 0x22ac302492b8516 0x24b626a84b29157) (w 0x14f2497c3170aad 0x24ce2a889318886 0x224a49ac2b70aa1 0xca416d48938ad2)))) (q (q (q (w 0x7406c8008926f 0x24ee1cd84629273 0xf3249ec2fb0db9 0x912208c4010822) (w 0x10e439f493f83ea 0x2506419839b08c6 0x160a17bc2f711ed 0x161247bc24d049e)) (q (w 0x6824a1c15302aa 0x155a4a2c24d049e 0x5600a83b503e6 0xed600c823d1249) (w 0x912492c2750489 0x4a444b494784d2 0x252e04d84009293 0x253640781d50491))) (q (q (w 0x1ebe22884270f5d 0x12d24a7c0210491 0x28c1ff49518382 0x25561eb83cc92a7) (w 0x170e1c185c311a1 0x1c7612b84bf0e39 0x90a468c1e903a9 0xd140d449578382)) (q (w 0x5da4adc34712b3 0x257e0a6895d893a 0xbb43c684770d35 0xe6c04783fe92c3) (w 0x259631184aa92c7 0x23be41b88ef1081 0x14924b3c41307f1 0xab414d464b8c96))))) (q (q (q (q (w 0x14943f282cc92d3 0x153c2ab852d05c6 0x117c49c84628fcb 0x25ae13487c49273) (w 0x145c122496d8346 0x1c94337852492df 0x25c62c882328cdf 0x25ce3ac80a30fd5)) (q (w 0x92c0d5877b06cd 0x1e5c17687bf0492 0x48c36b869b0012 0x3c409581290232) (w 0x1d64112856b0ace 0x118a3bdc7eb12e6 0xe6c4198975923a 0x57c0b080091067))) (q (q (w 0x1d5c3bd89778302 0x1b8c3f589730eb2 0xe5c1e4841e8ef7 0xe643e7884507fe) (w 0x1e5c3df894d04e6 0x4ac09481230012 0x1dec0c687eb044a 0x25dc3ab875912e6)) (q (w 0x1fac4b987590eae 0x25ce06b80088ef7 0x21144aac95507fd 0x1cf639e846292ef) (w 0xec41d1497987fe 0x25f6232846112f7 0x1fba4bfc71b0a8d 0xdc437149818412)))) (q (q (q (w 0x26160e482de9307 0x1240ea83991089 0x28c123824503ce 0xe64024894c930f) (w 0x73a4c4c3ff07fa 0x262e25984bb03d2 0x1bfa4b0c9610dad 0x105c343498d8e2e)) (q (w 0x95c12a86ff131f 0x264e1cc84ba9323 0x262a4cac4e50aa1 0x25d423249978732) (w 0x95c0c686e29333 0x1dec36687590e12 0x6dc0d787ee9337 0x26760b08008835f))) (q (q (w 0x25043ac815f0eb2 0x1ce24cfc75902f6 0x1c043fb87170a5e 0x129c3ac856b0ace) (w 0x26863bd86cd036a 0x116c4d1c3c107f5 0x207c41e88570806 0x20f62b384fb094a)) (q (w 0x17442e586431016 0x4ac36b89a11336 0x1fc24d2c0f10eb2 0x15ac118823500de) (w 0x189431e883c934f 0xa3c4d385bb0b72 0x1dec36681b51336 0x1d6409586d71342)))))))) (q (q (q (q (q (q (q (w 0x1b8c0c6868701e2 0xb3c17882e705da 0x1a6c0da89a5059a 0x3c409581190dae) (w 0x1dec36687590ad6 0x267c3ac87d10302 0x267c0c08758907b 0x14b4448850c9343)) (q (w 0x22462ab8553097a 0x20f637181871079 0xb342e585db06ce 0x6d44cd856b0ace) (w 0x1b344cf875b0dae 0x266e3ac80f10ef6 0x1a6c4cd82ed1079 0x267c3ad86d70232))) (q (q (w 0x1d644cf81810eb2 0x16ae2d5838a907b 0x14a21efc3df083d 0x1644118499b8fea) (w 0x1d6c094898a934b 0x1dec1cc8759133e 0x1b324d3c83d0dfa 0x1cf442f49a98ef6)) (q (w 0xe6441183ff134e 0x217a39ec83d0dfa 0x20f61cc882312f2 0x1d861ff87610ffd) (w 0xdec3ffc3c907f9 0x1d841cc83910ece 0x1d9e3fb87588ec3 0x6a44bcc27911f1)))) (q (q (q (w 0x1d9c27085530a6e 0xb3417182ed0dc6 0x1294255872f0ba2 0x12f44cb86fd036a) (w 0x1d6c36b877b0ad6 0x1a6c07889a9133e 0x48c00487610232 0x1bfc3ac89a10252)) (q (w 0x155c3b349a78e7a 0x1294257476785c6 0x6d416685d10e5e 0x221422f86fd06fa) (w 0x3c44d4856b087a 0x1bfc09180090ec2 0x4a44d387670e7a 0x1d643ad86d71342))) (q (q (w 0xe6425c49ab933e 0x26a40d581b50dfa 0x10842978524935b 0x1294257837d08be) (w 0x1cbc4d5854f0e02 0xb342e687f50ba2 0x1d9c2b580f1135a 0x265c37e86d7134e)) (q (w 0x267c3ad89a10252 0x15223b3c77b0eb2 0xb342e586530a5e 0x26a42b58567036a) (w 0x1c0417a846701e2 0x46434d876108de 0x244cf875b0dae 0x1d9c3ac81290246))))) (q (q (q (q (w 0x1cf639e86ff1342 0x1dec39e89970df9 0x2684094899f0eb6 0xecc231473d8eb2) (w 0x62434d47618776 0x1dc11a47678d0e 0x1cf639e87ea933f 0x1194230801b12f5)) (q (w 0x6400d84ba92f7 0x1c6c29785469343 0x2046408873c934f 0x20024d5c47f08c1) (w 0x245a32cc1b50cb2 0x260a3b2c3750eca 0x164411a824b04aa 0x12bc2c6862905c6))) (q (q (w 0x1b5c23281b506fa 0xa2c194829901be 0x26a40bf80650ad6 0x1cf43f580930d0e) (w 0x14bc380458d8eb2 0x13e40d4856109c2 0x147c28e8345068e 0x96412a86ff0dc6)) (q (w 0x1e2419c82350496 0x18a431083370b22 0xfdc32c84af03ea 0x1942b5856706fa) (w 0x1fac049868702fa 0x6d42c687590e7a 0x249c28e45679352 0x92c12c86ff081e)))) (q (q (q (w 0x3fc16646599352 0x179c34d82e30716 0x1c043c884770aa2 0x14bc29984bd0752) (w 0x149425784ab0a5a 0x16f43fa85cf0c46 0xf4432c82350b76 0x118c210843906f6)) (q (w 0x1b5c0da856708ca 0x1d94252858d1042 0x15ac4d486870dfa 0x5fc032844d0ef6) (w 0x1fac04f809307d2 0x264c40887590e7a 0xaf44c545338fd6 0x1fac04f83990ef6))) (q (q (w 0x11fa2b3c73d0eb2 0x1b8c184858d8eca 0xb7417181450ee6 0x10e406f85670dae) (w 0x6ac032885f123e 0x27c04c85330012 0x24c34389a902fe 0x159e3ac873d0fd6)) (q (w 0x159c0eb82991041 0x26429980090ef6 0x1fac3ac817f013e 0x7c25d45338e7a) (w 0xc00381348acf 0xb6c09389728cb3 0x195c2b0473d85be 0x14ce29987568caf)))))) (q (q (q (q (q (w 0xffa3abc1b50df9 0x104e20988730766 0xf323acc4d50969 0xecc1d2476587b2) (w 0x1dee11181a88ee7 0xe923c8c4fb0ac1 0xcd412443b18762 0x149a400c0210fd7)) (q (w 0x20433d4811894a 0x1cc341492780ee 0xfc2493c9270d76 0x1e7c36849838706) (w 0x2043e447238e46 0x1d5e3ab86d68f3f 0x26524d4c33f0d59 0x20435c4995834a))) (q (q (w 0x16142db49ad8dbe 0x9940d441fb83f6 0xd6c36b45b784d6 0x22a24d8c307135f) (w 0x22a61228243007e 0x26c60c589b10d7d 0x1e4a4d9c29b066d 0x1c823aac75506ae)) (q (w 0x1b0435d84bf0816 0x1c862b489a10142 0xf1440f874107dd 0x16bc35d87938816) (w 0xb4412480650e42 0x9a419b867b0d86 0x15a40d4821304ce 0x14bc12582e30ad6)))) (q (q (q (w 0xa6410983368b5f 0x20622d7c5af0352 0x228619f848f1142 0x240e387210491) (w 0x14bc45086a302ba 0x228435147218ad2 0x19ec361872102b6 0x86c13382690b5e)) (q (w 0xb8c2b4824b0426 0x196a2d7c1a90d8a 0x1b142b484a50fe6 0x1b040d586c5097e) (w 0x6a40fe82430392 0x1af421384848cb7 0x119c33084610c1e 0x162c247833f0ac2))) (q (q (w 0x56c06e86a30fe6 0x88419b81491152 0x196c36187c509f2 0x90c0e482d505a2) (w 0xb8c2b585690b5e 0x162e0d481fd0d8a 0x16be2b486570a8d 0xc0435a858b0d71)) (q (w 0x26c43aa830b061e 0x195e0fe81a88b17 0xb8232dc2691151 0x25fa390c1c70236) (w 0x157c3728667097e 0x1a9c124848f0392 0x1c84004815d007e 0x13ec29785690666))))) (q (q (q (q (w 0x15ac2b487928ccf 0x1e4e04d80088e43 0x1a0439086df0142 0x924125826700ca) (w 0x199c19b82d10486 0x195c18786e905c6 0xc0418581a90d6a 0x162c1ab89b10eaa)) (q (w 0x25fe16883368ccf 0x9a432d89b58486 0x1ad432b86670dce 0xc2c2c583570352) (w 0x196e4d887550602 0x12bc213837d1061 0x15ac3078711116e 0x13e44b5466786ae))) (q (q (w 0x1984464855f0dce 0x123c37284a50cce 0x1a9c0d581c90a5e 0xcdc06e815b05c2) (w 0x15a432d81110532 0x1ad432b830f0dd2 0x1d54180830b0352 0x4462c583571362)) (q (w 0x16be27d84bf0b5d 0x14bc37287c50dce 0x88437482430392 0x6a408883390436) (w 0xc2c2c583570cae 0x1ad43aa8301061e 0x22088c9b105c6 0xcac121458b813a)))) (q (q (q (w 0x16be29785ae8cb7 0x602333c9b10dc5 0x1d5608786b582be 0x74a2c5c0970b15) (w 0x8a418c0190146 0x232c1d0496b873a 0x7ac0f382428743 0x26e61be84ba936f)) (q (w 0x199c4ddc3550d99 0x26fe1318720937b 0x1a3434585af0d11 0x1de44df86fe8b5f) (w 0xd44110896d0b5e 0x19411f83370672 0xd540c081830312 0x23ac16889bd0392))) (q (q (w 0x199c08889b105c6 0x6022d7c30f0602 0x162c0c0496d813a 0x1b5c4de85af0222) (w 0x16be09f866706a6 0x26f60f581e70481 0x9224d8c9b10f49 0x1e8c4d889bf838e)) (q (w 0x16bc0be81110b5e 0x199c1aa86cd0222 0x6a40fe89ba8223 0x26c4180830b0222) (w 0x72405441118cce 0x217c418430192f6 0x2740f381d48617 0xfb22d7c2450486))))))) (q (q (q (q (q (q (w 0xabc19b43ed878a 0x9141b7831d054e 0x241018667937a 0x444094812b02f6) (w 0x844ba48318b16 0xcd41248975904e 0x20c40c081610012 0xcbc12448318b16)) (q (w 0xd340d449b185c2 0xabc4e0c19f137b 0x79c11f833706d6 0x11824e1c29905c2) (w 0x24434340ef81de 0x20c40af81230302 0x25b6094896c938b 0x3ba4e3c7db09e5))) (q (q (w 0x2409181110662 0x18da4e4c20312da 0x1bb437e87d1094a 0x226c3d246378ad6) (w 0xdf444f86149137 0x18dc1e284bb0906 0x1942b586ed0fa2 0x60411f80a303ea)) (q (w 0x244e484210246 0xb8231bc20312da 0xcd431b489f838e 0x272644b81808c6f) (w 0x8fc00488eb0f49 0x61c4b689c902fe 0x18de101863702b2 0x58404b875b0ccd)))) (q (q (q (w 0x60411287788ccf 0x25b6418815f0246 0x1e2424188f110ad 0x17ec27d87ab0c4a) (w 0xf1432283f30dfe 0x15a44b6889b0fa2 0x61c0c080650ad6 0x90c23284b106fa)) (q (w 0x16bc4ab832108de 0xa6408882a706de 0x57c19b80df08c2 0x20c431b836b0246) (w 0x1418088ea8b5f 0x199c4e280af0f4a 0x57c0c080a30c6e 0x4442d788310246))) (q (q (w 0x26dc4e1831c8ccf 0x199c06f8337055e 0x57c09181810b5e 0x271405786371062) (w 0x153447d45af8222 0x10b41bd4637923e 0x125411083e701de 0x61405a80b906a2)) (q (w 0x22fc31b80a9079e 0x57c0e98181066e 0x79c1928005000e 0x24042819e86a3) (w 0xcb41a681810032 0x199e4ba8008865b 0x6a4196833702c2 0x79c095811106a2))))) (q (q (q (q (w 0xcb62d7872305a2 0xcdc0b0815f0ccd 0xb44095832d055e 0x22196c5af0e46) (w 0xb821a8c0850116 0x16bc391812b0652 0xb84199875a8ccf 0x16bc391812b065a)) (q (w 0xec0b6819e9063 0x118c00d800902c2 0x4ac21c843f0876 0xc9221fc43106a2) (w 0x25ec25a81f10a9a 0x119400d80090132 0x199c418843f08c2 0xcb417088eb054e))) (q (q (w 0x16bc391812b0222 0x10400d8008865b 0x2441382e0887f 0x10fc3ad8161065e) (w 0xc0221fc12b08ca 0x6040f3830b030a 0x57c14c88eb01de 0x4ac21f8005000e)) (q (w 0x2e424a83e68603 0x18dc05483cf030a 0xc9445f837b042e 0x79c10281a70432) (w 0x23ac216865d0302 0x14003815f0532 0x1c8c19683010256 0xb820f3c1110b5e)))) (q (q (q (w 0x10400480190662 0x1c8c196812b0302 0xcb419a81e70b5e 0x1b341ac86d683cf) (w 0x79c2d78309042f 0x4a400d81808617 0x3be09180ee865b 0xdd41bc84311355)) (q (w 0x152c2fc83f2879f 0x12f43768701078a 0x25ec233837d096a 0x15ac2b4846108ca) (w 0xfca21fc06505c6 0x1f441e2854b8be6 0x152a2f9c56b0dda 0xdf42f9454b8ad6))) (q (q (w 0x1084218843908c6 0x19404c82d1087e 0x584100875b066e 0x444191812b0012) (w 0x79c1b581870616 0xc1417f81a8887f 0x16bc21f82170be7 0x10b42c6443f83ce)) (q (w 0xa6441080ef123e 0x2a410b812302be 0x1c0af81230302 0xc2c2d78111087e) (w 0x3be0f3818d030e 0xa2c309864d0a51 0x840a482e1090a 0x10c421c8463065a)))))) (q (q (q (q (q (w 0x4a4002856b0842 0x152427c87e8887f 0x219c18084670446 0xf3c3e8805f087e) (w 0xc1417f81a90a5e 0xb8c2b48701042e 0x61c18585af0222 0x79c1b5818d06de)) (q (w 0x3bc09480050006 0x3be102833680bf 0x11a42b585690cf1 0xcdc06b89b283cf) (w 0xc2e25286d88603 0x18ca21fc297066d 0x16362b483c50816 0x91a2d7c9af0d7d))) (q (q (w 0x6a22fcc017003a 0x18ce137861384d2 0x15442a983bb1105 0xddc44185568cbb) (w 0x199e32e853d0886 0xb6a33cc3790839 0x12fc28647238472 0x9ec14081a88fd3)) (q (w 0xa7c06288c4904f 0x1d3c30083ee9063 0x121a433c49b078a 0x106c1bd489b878a) (w 0x192e32584a88837 0x142e2b884fb0a15 0x160a462c4dd0969 0xc2447c48f18b8a)))) (q (q (q (w 0x25b62b986e2923f 0x15b24d5c30905b5 0x1eb2398c4a50e62 0x8449c49b7884e) (w 0x27161dc84e89387 0x272638084690d35 0x13924e5c2d70491 0x1bd24b7c3b912de)) (q (w 0xab416d49cd9392 0x27460928008939f 0x90a2c9c5930ac1 0x26c4c449d38082) (w 0x274e4e982469313 0x109c494864f0a55 0x7b40f482468c9f 0x275e3d1875a93ab))) (q (q (w 0x1dce3b9896f07fd 0x1c32209c3750825 0x1f724ecc375079a 0xecc2ab49db89c2) (w 0x7f44da49dd88be 0xdc418282ff0352 0x1f2e09087ca936b 0x6024efc0970d91)) (q (w 0x278635a800902c2 0x278e23385571399 0x1b4a030c03d00c1 0x106447949e58102) (w 0x207e2b8881e91e7 0x2062484c56f1211 0x126449448198ae2 0x279e096889e9253))))) (q (q (q (q (w 0x22da42ec49b10b9 0x126c44648b7893a 0x234e1db88d2911b 0x131a17bc56f05ed) (w 0xd7c4b044a18942 0x258623989dc898f 0x19da44cc4991131 0xc4c346778936)) (q (w 0x26260018988930f 0x1cd24eec1a313b5 0x15bc42647358aea 0x21ee2b8887a909b) (w 0x1eb22b9c5730bb9 0x15e445045dd8932 0x1c761aa871c8f5b 0x5c2313c49f0c4d))) (q (q (w 0x15c444841718946 0x216e2bb885a9123 0x2ae05580030159 0x2b60998005026d) (w 0x241a099c49908a1 0xd6c250413788e6 0x12862ba88c888a3 0x1eba328c49b0ca1)) (q (w 0x127c2e147af8932 0x228605189768b87 0x26da3d6c2630f59 0x15e438e48c98932) (w 0x1dce40787728e3b 0x20a2f7c4990bdd 0x146a041c5810b2a 0xe644a645958a9a)))) (q (q (q (w 0x25de0328802920f 0x23424dbc4a50955 0x6a24f4c0210962 0x27b628e89eb8442) (w 0x141a4f7c2ff06e1 0x12f43ee49f186ea 0x27d615482dc93e7 0x27de2f981a906e2)) (q (w 0x118a4fcc3f70975 0x6fc3e249fb8746 0x5c16f49fd8392 0x27c64f884e693ff) (w 0xe92500c1c90cb9 0x28164508a0393b2 0x1ee2503ca0105bd 0x232c274456b8ad6))) (q (q (w 0x231c26844e9896a 0x1ee61be84b889a3 0x22465c4d50aa1 0x1eba504c73d038e) (w 0x102c37647af8fa2 0xab416e4a0b8d0e 0x49c16c4a0d8aa2 0xbfc2db4a0f838e)) (q (w 0xe861d084ba9423 0x1e9c06dc12101b5 0x602509ca09114e 0x24a437a4a158242) (w 0x28661e28488942f 0x13da50dc7d308f9 0x17c16e4a1d878a 0x9cc32d87a8943f))))))))) (q (q (q (q (q (q (q (q (w 0x288e0f487dc9443 0x23e41a281a91442 0x288c1214a218f52 0xd140d4832b1447) (w 0x35413989b5068e 0x7f41214a258b5e 0x289e13985f305aa 0x28a651383470f51)) (q (w 0xb6a014c3bd0051 0x6a40df8243064e 0x289c3d48a29068a 0x288c4ad43bd84e6) (w 0x80c08887a911f2 0x28941de8009025e 0x6621dec2730bf2 0xd144f64a23882e))) (q (q (w 0xdd442849ed84e6 0x27b446a84e70bb2 0x17660e481bf04e6 0x29a4fbc91f13ed) (w 0x27b42ec89b5007e 0x71c0df82730a26 0x288c0ad80088a27 0x26d4088803f014e)) (q (w 0x144c28f81c70f52 0xef40df89f713fa 0x9cc2d78243048a 0x1bd444c87008a27) (w 0x18ec3b087d10d36 0x64c05c85010a3e 0x144c08885f30292 0x27f44ad87a9136a)))) (q (q (q (w 0x9140df81c913ee 0xef435f82730486 0x6fc16c45138b5e 0x17cc3d4832712b6) (w 0x16bc1de851303fa 0x144e13c891e877b 0x22d42a8844311d9 0x176613f84e111aa)) (q (w 0xc242f9c9331169 0x1c06a80ee8ec3 0x1afc1ae86cc81df 0x9fc31a43bd877a) (w 0x226608f82dc8c6b 0x13a2476c403103d 0xa4c0d449338392 0x27b613288f8936b))) (q (q (w 0x16d24fbc43d0a79 0x14bc36e49fd8412 0x148e2918856944b 0x289e18b826b06e1) (w 0x243a43ac4a510e9 0x151a487c4e50772 0x1fe440f4a29897e 0xcda515c8190ff3)) (q (w 0x26d2516c34b0526 0xcda517c27704fa 0x28ce1a48a3182b6 0xb7251ac01f05bd) (w 0x28de00e81c3136a 0x6a44da830305b5 0x28ee22d81309473 0x2251ec03f0011))))) (q (q (q (q (w 0x29060ad8a3f82ba 0x11a44944a438d46 0x27464f389d0948b 0x155a4ffc01913fd) (w 0x14f2523c3b9076e 0x140428e4a498526 0x29360ae8a2c9497 0xa6419b80d505b9)) (q (w 0x28f600b8a3c949f 0x189a528c7f50a4d 0x27c43ee4627884e 0x294e09282dc93e3) (w 0xff252ac1c905b5 0x26d252bc0410092 0x296616e82df038a 0x198e2b786631211))) (q (q (w 0x242625284bf0955 0x1544498c9310aad 0x297618b84dd14b7 0x149a52fc12b1309) (w 0x18041f945938b26 0x6d43694a618e9e 0x12943134a638dde 0x299626a88d68c4f)) (q (w 0x1a62533c3c50dd9 0x270a34cc10b01f6 0x3f436a49c38006 0x1a7234cc6990d26) (w 0x16b236ac1b501f6 0x105c28f49a5934a 0x29ae08582cc94d3 0x8d411880311301)))) (q (q (q (w 0x29be17d871c94db 0xd8a538c25706c9 0x4740044a7385da 0xc0c09741138226) (w 0x4760038003062a 0x1f0253ac0810dd9 0x2040bc4a778102 0x29ee3058a1694f3)) (q (w 0x1afa53ec0770d0d 0xd7435f4a7f86ae 0x10401d877a9503 0x205c33e86e68077) (w 0x205e177888e8ef7 0x223e4ef87cb1411 0x1f8a541c0911249 0x102c33a47e3834e))) (q (q (w 0x1ccc2a34a858ae2 0x222e19d888a950f 0x6ea43fc1cb10fd 0x275427441bb8022) (w 0x23c41484a89896a 0x1f5e04787d691e3 0x13ca364c0870d91 0x26c1224a8b9016)) (q (w 0x2a3e4d083a0951b 0x2a4605081c7048d 0x1f72462c1c11189 0x1f6a549c7690432) (w 0x100c41547db897a 0x19449f4a958782 0x2a5e0d58240927f 0x1ea254cc1070af5)))))) (q (q (q (q (q (w 0x234254dc2a9054e 0xf7c1fe48d18032 0x15d451443df8e1a 0x12bc1d484d29453) (w 0xf8c1bd4a9d8956 0x29a254fc51d0f9a 0x40c54c4a698506 0x1f403c85849533)) (q (w 0x2a8e34c86bc9543 0x236254fc441153d 0x236628e851f0a02 0x106646c84190835) (w 0xb6c4e985f912e5 0x199a20dc1c9130a 0x2a9e32e8aa5855a 0x2a72554c4a50a55))) (q (q (w 0xb6a555c5890c62 0xb7a556c2a9055e 0x2abe0bc81ab01e2 0x26f2558c4270ff5) (w 0x95440349bd8696 0x5e42d18236900f 0x2ace12386cc8b47 0xd9a55ac37d07f5)) (q (w 0x1aa255bc2eb04ba 0x86c3b44ab9867e 0x2841244abb8442 0x109c4cd859e957b) (w 0x137425c4abf92be 0x2b0603e89428973 0x1f22561c4471491 0x15c437f407580ea)))) (q (q (q (w 0x11041dd847c958b 0x147a563c5530aa2 0xa0620b84e10502 0x2b260fe82670489) (w 0x1a4a4f2c9e50d6d 0x1a52349c7fd127a 0x1ee234ac7fd103a 0x40434847b98356)) (q (w 0x29e2348c44d0d32 0x6fc12347fd81fa 0x95c336481d84da 0x2b2e18a8552927b) (w 0x1e123a1c7430a21 0xe0c3984785836a 0xbbc33f4acd836a 0xd8c12a8acf8d1a))) (q (q (w 0x26ec3714ad186ca 0x3b622480ec9377 0x1ac2569c33f0d61 0x1d244af4ad5829a) (w 0x6ac17182de95af 0x155a56cc23506ce 0x54c2f44adb89aa 0x23c0e6896a95bb)) (q (w 0x21c24b5c0270236 0x197c3a64adf936a 0xc002816295c3 0xd8c3a68ad295c7) (w 0x15dc12b881695cb 0x24f62bc893c95cf 0x55a574ca490aa5 0x155a0abc5810b36))))) (q (q (q (q (w 0xd2c0d445819026 0x204e27d86f08b37 0x1bca2cdc59b0d51 0x1f72575c6d305de) (w 0xfea576c51b0442 0x108c2f443fb80ca 0x5541e384888847 0x2bc60da89b695df)) (q (w 0x18664468ad70c31 0x22360d281a7050d 0x662452c8a505b9 0x8d256bc3710506) (w 0x288c28e4aaf955e 0x2bd629b847c95e7 0xd3c1b8821d02d9 0x2bde13f89dc869f))) (q (q (w 0x1d7c3b783db0a39 0x118a3afc4170506 0x13c05f4af99246 0xc2450685f295f7) (w 0x118c21c891495fb 0x1eee42f83990f76 0x1cea57cc39915f1 0xe5e1cc8923072e)) (q (w 0x248e184851315bd 0x2b7e43889791369 0x13941bb83bb11c5 0xc2443882930be6) (w 0x176618285d891c7 0x118a57fc32906e1 0x1c9c3f34b018732 0x264c3af87ba8fcf)))) (q (q (q (w 0x21c40f283708ebf 0x13643ee47bb85b6 0x2c160d1827f1607 0x211a583c5d91245) (w 0x2bf2423c01f08b6 0x2c2626a88b50282 0x2352585c4d51169 0x1d0a586c88d056e)) (q (w 0x14bc4084743897e 0x1e462978790961f 0x12d2588c4fb0cc9 0x11f2589c1c503da) (w 0x2bf458ac44308b6 0x1354465892d09ae 0x2c342a84b179616 0x73439e45f38be6))) (q (q (w 0x26441e4b198012 0xc2458b8b069637 0x2c7604c8180962f 0xa258fc97914b1) (w 0x4ac50f402983e6 0x1dee112877a83e7 0x260a348c2bd0d21 0x126c1f64983893e)) (q (w 0x127624e8aee87db 0x3ba506c3031419 0xd6c47a40d781ae 0x23d60d28a5c81df) (w 0x29ca50fc4a314ed 0x15e43a64a5d86a6 0x1fa62ba87e88e9b 0x2ada3ecc3550fb1))))))) (q (q (q (q (q (q (w 0xabc4fa4a7386a6 0x1ff624f87fc93eb 0x1e12403c355100d 0xd64573478586b2) (w 0x205e1a9881694ef 0x2b32251c4a30f3d 0x126c530449f893e 0x28f606a8a3c8f3f)) (q (w 0x1d32530c35b14d5 0x126c44d474d86aa 0xede1db88e68937 0x201a3fec35d0ff9) (w 0x126432748078aee 0x193e2bb88168933 0x106233ac5710ce9 0xd74251441984f6))) (q (q (w 0x127e1ac849e8947 0x205e58b8b09160d 0x74a33cc3770cf1 0x6041b889ff04fe) (w 0xb7c16e83330652 0x1c1c58787029137 0x29ae10c81a891cf 0x128255bc2130409)) (q (w 0x165c3c480b302d6 0x143c44986470c7e 0x1bb45058a8500ee 0x14bc11287090d0e) (w 0x190c47640b389f6 0x128433086690bde 0x1c2435680b30fa2 0x27240c68701044a)))) (q (q (q (w 0x1bfc0c3818b0dea 0x285c21388aa82d7 0x165e25286f501e2 0x170e3768a670b85) (w 0x226c17184271069 0x1bd411284a50b2e 0x13aa2cbc52f0dfa 0x2c7a275c7ab0fea)) (q (w 0x152450b82e301e2 0x109c27586550c0a 0x165c29786f50fa2 0x62c4e48701030e) (w 0x2aba0b5c16b0dea 0x894343870900e6 0x191e18381950b2f 0x1f403c84290719))) (q (q (w 0x132c0bc845308aa 0x1cd42a280fd0ffa 0x194c38089c90d36 0x181c2d687490e4e) (w 0x1dc43a486470ce6 0x1c04297856d0b5a 0x1724550817881fb 0xa7c16e829101e2)) (q (w 0x23a429384290516 0x19342d68749057a 0x285a229c2e30ce6 0x129437e8a5901e2) (w 0x181c37a897908a6 0x14bc39582e30ce6 0x3c422788a488a7 0x1cc33987c90c9a))))) (q (q (q (q (w 0x273418381950d0e 0x1bfc380852f08a6 0x2a0437a86bf01fa 0x29a434340fd82d6) (w 0x5ae04080730dda 0x1294279822d0955 0x11f43e985ee845b 0x14b4533855308ce)) (q (w 0x1f44213855f0906 0x1e2411686fd09b6 0x183c38887d50e4e 0x12f4286863d0c7e) (w 0x1bfc2f984fb0e12 0x89437a8309102e 0x3f40c3818d0316 0x165c40b86fe889f))) (q (q (w 0x15b43b88309044a 0x212a229c74f0b1e 0x6540c9869b0bae 0x1afc3a7858f08a6) (w 0x1bd407e844f1502 0x1f54116872681fb 0x13ec3f4863d0e22 0x113e3fc84a0845b)) (q (w 0x198a229c2991465 0x1d82265c7010fa2 0x260a2cbc1a503da 0x9ac36645ef8816) (w 0x18fe0df89368be7 0x3f42f983710d9a 0x24ac2c945f3860a 0x1fa432087248b27)))) (q (q (q (w 0x1bd42e186fc8c83 0x195616b83368c8f 0x229c16c832f0301 0x1c9611c82030476) (w 0x71c4f0817b0ca9 0x1c94527858b0492 0xa64004465586de 0x5f404e83370e4b)) (q (w 0x6a40fe8245012e 0x1b342f9865513de 0x9944da465581fa 0x1bfc505844e8e6b) (w 0x2b8c023803f0afa 0x1c8c527833702c6 0x1f44138824b0e6a 0x1902023c36f0e02))) (q (q (w 0x1bfc37e84fb0a5e 0x64438089cd0496 0x2543234047808e 0x1294337444f80ca) (w 0x1bfc37e852f084e 0xc1c4e687010dea 0x17cc32a804706e2 0x17cc49980fd0d9a)) (q (w 0x2462023c0fd0d9a 0xd1c0d440018002 0x17ce2f9895a8c83 0x5f419b4047808e) (w 0x864121824505a2 0x9cc17f87c50352 0x1b34323c6350f52 0x6a42278ac88cab)))))) (q (q (q (q (q (w 0x1b340cc8ad705fe 0x11c31a80fd0caa 0x1ea4366444f939a 0x22a419b4655860e) (w 0x90c22782d108a6 0xbfc3e281a90432 0x18d436687a904e6 0x113e07e80470caa)) (q (w 0x9cc17f86570485 0x18d436687a90392 0x11e023844f01fa 0x11a07ec63f12b5) (w 0x27c43e240478be6 0x1c0438b822c889f 0x1b34116c6ff0dfa 0x1c2437f45f38496))) (q (q (w 0x1bfa337c18d0c7f 0x1c9c33087238f22 0xce433787011502 0x1cca39ac22d06e2) (w 0x1c5c33785471502 0xb8c37f822d0a5e 0x8b62f987350e02 0x1b32337c05f1501)) (q (w 0x1c5c543422d845a 0x1cce37f87010a5e 0x28240e3809713ad 0x7cc02f829905be) (w 0x6fc0d447918256 0xb7416f82930fab 0xb8c39947f993da 0x11c3c8812b0ff2)))) (q (q (q (w 0x28fc19b4733845a 0x279c52982db0472 0x9c41b68199136a 0x164a3fec9ed04d6) (w 0x14bc25284fb037e 0xce437f86fd0352 0x1ff41b88701068a 0x8b44f68733008e)) (q (w 0x187e30f84ae8b27 0x1ff63df80a10011 0xf3c05385030075 0x1ff412181c705aa) (w 0xc1417f819908a6 0x22ea01dc1fd048a 0xdd41bc83a308fe 0x2d404682230a06))) (q (q (w 0x7f4122803b012a 0x284418282ff0352 0x164c18282ff0c82 0xee399822d008e) (w 0xc1c2f987350d99 0x27b43ea40b58076 0x47c16f8293016a 0x11c01d83071132)) (q (w 0x2d601c85b48077 0x1afa116c7d11031 0x2c6c05943a38946 0x63414c86ad1632) (w 0x2ce540812b03e6 0x2cc29787d11621 0x2ce36680470076 0x94c39183410b11))))) (q (q (q (q (w 0x124431e86610be2 0x2c44393846d08d6 0x13ec297884d040e 0x19bc356869b0352) (w 0xc1418382ff05c6 0x1bfc02380b30d9a 0xc14589841a8167 0x2cc1e7c93303e7)) (q (w 0x1c2454240b38076 0x2a0437686ff0d0e 0xe5c0c981870d9a 0xf3c059803b008e) (w 0x226a01dc7010076 0x119c45940b38256 0xb8c337872b11d2 0x1bf429784a50166))) (q (q (w 0x1b34023812b0076 0x14bc2528a508167 0x226437e88630516 0x2cc1de8199060e) (w 0x139a059c03b008e 0x147c2278501122e 0xb821e7ca2315e6 0x14a414588211386)) (q (w 0x213423384610842 0x3c456f82e30a5e 0x218c03987f50f92 0xef436686bf0d0e) (w 0x2cc1a481870c6a 0x5e2059c03b008e 0xb6c07881e902d6 0x128a0b5c2dd10e2)))) (q (q (q (w 0x119c376846101e2 0xb8c182884d079e 0x149c210828b02d6 0x12942c787f50a4a) (w 0x1bf43a788630a5e 0x6541de86cd0d7e 0x2cc1418193031a 0x2ce380803b008e)) (q (w 0x19bc0b5c12b163d 0x22cc275446b877a 0x14bc395886308ce 0x4ac58f87d105c6) (w 0x1d7c376446d88d6 0x169c30b80f110ba 0x175c3e886ad0e9e 0x2cc235846d0d7e))) (q (q (w 0x5aa235c0470076 0xe3a0b5c3bd00be 0x219c3cf85f70812 0x5543768a670b0e) (w 0x3cc07c81770ebe 0x1cc3e4874901e2 0x1afc343869b0b5a 0x11ac0c981870322)) (q (w 0x11c226816b0d9a 0x1c0401d80b3094e 0xc144ad86468167 0xb72079c273111e) (w 0x47c18386550652 0xf3c04a87c682d7 0x1bb20bbc0f304e6 0x5dc3a786170936)))))))) (q (q (q (q (q (q (q (w 0x1afc2eb816b0332 0x3cc1de82250fa2 0x11e01d80470166 0xcda07ec36b01f9) (w 0xb443fe80a702ba 0x90c1228453038e 0x1f140238a6b0326 0x3f431a87a913de)) (q (w 0xec05980f304e6 0x106c17f8656808f 0x11c0e4824303e6 0xee01d80b304e6) (w 0xf9a023c89510e1 0xa6452940b380ae 0x3f62018ab481e7 0x5ae14c81251041))) (q (q (w 0x1a720bbc091033d 0x286436f41f3831e 0xc1e26182fc860b 0x67a1c7c0970eb5) (w 0x11240b643cf822e 0xd5432f87d887cf 0xddc21c89fa8813 0x103c03144538862)) (q (w 0x11ae043892480c7 0x25f2236c4271551 0xf6c417445388a6 0x124642883f906ea) (w 0x140e13781bf0485 0x28721fcc91507f1 0x105c1ff4529894a 0x108e21484228b27)))) (q (q (q (w 0x195a214c1eb0511 0x7ae123824903d6 0xffa2dac0051065 0x7fc0d445f38086) (w 0x108443641ff8b6e 0x9ec57d463586fa 0xe6449c89928c83 0x195612b850c8c8f)) (q (w 0x2a8a325c4a50c95 0x6d43ae46578d22 0xf3232fc6db0e06 0x19640c0466f8006) (w 0x1c8e19f88188d23 0x237a32fc65f0d9d 0x7944ee46cf89aa 0x2994395c4d5096a))) (q (q (w 0x1cd614687ee8e67 0x10023aec2031299 0x27c0c0475f879a 0x1b423eac1290f8b) (w 0x1ed401d46958d2a 0x3ec38947b58a66 0x124a389c53314ba 0x8da249c37506ee)) (q (w 0x16fe29981b50b7e 0x1bfa3fec4fb0d85 0xf1442b481789f6 0x14cc3be8174905f) (w 0x20d634983669067 0x29c2336c5330cd9 0x534077484b86aa 0x1a8435986c50dba))))) (q (q (q (q (w 0x1384491485d8a66 0x22dc35d4867916a 0x15c42af486d8d52 0x19fa447c8130de2) (w 0x1b42449c689036a 0x2a044d686e50b7e 0x22660d18b02912b 0x12ea25cc1c10971)) (q (w 0x1b0244dc39f0396 0x2b8236ac1b50daa 0x6d436d48a58a66 0x111c42048ab8e06) (w 0x14cc3be8a78888f 0x213e299884e8efb 0x1bca0bbc1770301 0x274417048b38a5e))) (q (q (w 0x5d6299817491db 0x5ca0bcc53302f1 0x14cc24341738a66 0x12162998484890f) (w 0x1152241c5330905 0x14cc22b44558a66 0x1226299848888af 0xfc21f7c53307dd)) (q (w 0x14cc1f943f18a66 0x1f2629987c887e7 0x178a3e0c5330f81 0x14cc38c45e38a66) (w 0x1e0e29987828e33 0x19c2426c5331099 0x14cc39346718a66 0x16b629985ac8e4f)))) (q (q (q (w 0x218a339c5330ce5 0x14cc3a748638a66 0x15b6299856c8e9f 0x142a2d3c5330b4d) (w 0x14cc398450b8a66 0x23a629988e88e63 0x1992077c53301dd 0x14cc33146658a66)) (q (w 0x193e299864e8cc7 0x269233ac5330ce9 0x14cc3c249178a66 0x1d629980748f0b) (w 0x24f248cc53314ed 0x14cc58849238a66 0x132e29984ca924b 0x1f9a2d1c5330b45))) (q (q (w 0x14cc27547e78a66 0xee299803a89d7 0xc12204c5330811 0x14cc3a143058a66) (w 0x14ce2998a788e87 0x24ae46584d51261 0x1d3a498c017137d 0x1384497493d8c2e)) (q (w 0x25f618988fe925f 0x1ada22ac60b08a9 0x28d232bc6990cae 0x1dfc22b46998042) (w 0x75600c81d48eff 0x260e2cf87ab0909 0x234612188d10489 0x6a41a287a901ad)))))) (q (q (q (q (q (w 0xb744d58a370262 0xc2428985d9136a 0x26fe0d58a9c934b 0xc724e1c1fd0445) (w 0x273c2a9431d8566 0x24c41d049c98606 0x7244c2841b0426 0xa5614a8a529263)) (q (w 0x24ea092c1250f85 0x137c48047c3825a 0x2ca480c5570aa6 0x1644e140b38a02) (w 0x116c2ab493b869a 0x274614c8a309387 0x273e18189cf1195 0x10d621a80cb0bd1))) (q (q (w 0xd400881db1301 0x257411a82330186 0xa943a4859102f2 0x221c10f88589303) (w 0x13460f184d0843f 0x17941b3898106c9 0x17942c88ad886cb 0x260645a803a910f)) (q (w 0x16b24ebc78910c5 0x7d419b49e78bca 0x248e1aa892293e3 0x29824fdc33f1095) (w 0x2b22508c5a10b9e 0x2af43c94a19810e 0x288e4aa84008f27 0x18c0254a31847e)))) (q (q (q (w 0xd344e8406387fa 0x14bc3c0883893a3 0x1d041f74781948a 0x149415188f08e83) (w 0xc3416e42a38a56 0x23c60e484ba9073 0x602519c1cb13c1 0x845114a358fd6)) (q (w 0x109c4274a3f8fd6 0x29162138488909f 0x12a528c2350d99 0xc540d44a538792) (w 0x40422b431b8636 0xec433788fc94bb 0x126a337c85111b6 0x1a4c34a48fd8c2e))) (q (q (w 0x12ac3db89288d2b 0x2ab416e81ab01e2 0x1c9c46747b78552 0x2572532c2e3119f) (w 0x109c2424a7180e6 0x29e6213845694ef 0x169a53fca7f0dc5 0x175c3894a858bae)) (q (w 0x25b437186d70d36 0x279e4f383628e27 0x240c01080030ebd 0x261408f8930950f) (w 0x21f41d784b29263 0x2aa6321856c9547 0x143a556caeb0dbd 0x182c22b4aaf84c6))))) (q (q (q (q (w 0x2b364eb8560956b 0x2043a7858f12b9 0x266e4cd886295af 0x122c244849d15b9) (w 0xe141bf87ab091a 0xf140b888630ca2 0x105c28e4171884e 0xe16421856c86ff)) (q (w 0x24d224ec0a1147d 0xc742ab4843855e 0x202c2b6431d8a9e 0x13ec2b88acc926b) (w 0x9140ea8242947f 0x2b3606f829a83ab 0x196a56cc1cb1579 0xfdc25b465b8356))) (q (q (w 0x22b256ec2470a3e 0x1c9c39b48ad83c2 0x23440d187dc8e6f 0x18043a74adf83aa) (w 0x2b8e4ee81d495c3 0x146412584bd0e3d 0xed41ff471f8a3a 0x1cda25bc4b7076b)) (q (w 0x24c1ff47378a5e 0xe161e2838495cf 0xc12188c3110f51 0xf142444305884e) (w 0x2bce3698aef884e 0x1592577caef0d75 0x194c42d49d793ae 0x10142f8485b8bb6)))) (q (q (q (w 0x11543a74405880e 0x199222ac383080f 0xd0c2c145f18a5e 0x8e41b843418682) (w 0x92c4674afb949e 0x92404382889607 0x1602584c20313a6 0x19cc22a862308ce)) (q (w 0x6a222ac383094a 0x29fc4314581856e 0x19743da4b1192da 0x24d427b42ff85fe) (w 0x25b446786b88f6b 0x95c118493594fe 0x2c5e13789568463 0x25ba58cc1bf12b5))) (q (q (w 0x1160518825008a 0x1143ad82030ee5 0x28c1818a130006 0xeec2724045834a) (w 0x2c6e1ad86be92df 0xfca3a0c7410a1d 0x1dfc2284b1f8102 0x1c2c54f477f8216)) (q (w 0x25964b286728e17 0x22d416981ed15fd 0x1afc55f86f4916b 0xd3c3668a810d5a) (w 0x27dc4718449110a 0x2ac01f8ac31492 0x27b44bc8a2f014a 0x14b445a81a911f2))))))) (q (q (q (q (q (q (w 0x194149828b1112 0x238a052c2d3002e 0x504098845b0976 0xa640d489ed12f2) (w 0xb4c00b82d70526 0x165c57f40a5814a 0x29605280ab85a6 0xa4c52d81ed13a5)) (q (w 0x672224c2d705a6 0x26c4958b091262 0x2ba2444c087012e 0x296c27283770776) (w 0x22d616983bb8526 0x22d4309c6130485 0xb4c14984491112 0x25c052820305ae))) (q (q (w 0xa4c28186128893 0x184e19882488a07 0x25b435e84550d81 0x11564b684a314fe) (w 0x2226377846d0dd5 0x2b1a45ac4a50df9 0x126437a48e39586 0x1afc25186ec8933)) (q (w 0x28be12b881e9263 0x19cc3268a231111 0x29fc4b684bb08aa 0x904193837088ab) (w 0xb4c57f42418b6e 0x165c25d83ba864f 0x49c16b89a5064e 0x1c9400f812d0236)))) (q (q (q (w 0x1ff4286432785a6 0xf7403045b78d86 0x184c22a86cc80c3 0x27fc16b80f10516) (w 0xc9c169801f025a 0x140a193c725024e 0x11ec09844558406 0x53435749a591b6)) (q (w 0x2c442d387f51022 0x154c2968a7f12da 0x2c1c35f80f10516 0xb4c22a82931256) (w 0x249a408c2d7064e 0x145c05987c90792 0x140424a84190446 0x20444d2837900ae))) (q (q (w 0x1afc00180f10532 0x13840d4820112da 0x2c1c53f86cd14b6 0x24dc19384551256) (w 0x15e14982d705a6 0x1f240328a53124d 0x154c4d283790832 0x29fc4b6800301e2)) (q (w 0x2b0c1f38a488167 0x15c02980b30447 0x8043668333126e 0x24ac2708b070352) (w 0xa4c14c86bf14b6 0xb5c19382d308aa 0x238c222816c80af 0x4ac1a6805308fa))))) (q (q (q (q (w 0xc9c02b8161022e 0x296c27081a909be 0xf2a059c29305a6 0x209c05f83cb882e) (w 0xa4c0bf819f0096 0xa41bc8161022e 0xb5c22a8b07022e 0xc9c10080570006)) (q (w 0x24ac52d84e10352 0xf9e05982d30526 0x1c62222c3550dc5 0x13c0cf481184aa) (w 0x45c059847d07ce 0xb5c22a8b0709be 0x6a419380570256 0xa4c4958a5b09c2))) (q (q (w 0xf3c02b40b385a6 0xc9c16b8455160e 0xf3e16982931256 0x88e1a680530445) (w 0x13c05f83cb0095 0xa40b08827010a 0x6a41008003022e 0xde411183cf0526)) (q (w 0x6a405985531492 0xb4c1498a5b09c2 0xa6193805702c2 0x15e3398607142d) (w 0xa2c059c8b50931 0x9221e5c0f10447 0xf9e04c83cf8406 0x88e078812b0445)))) (q (q (q (w 0x11564b684450e9d 0x205c19c87091121 0xeec2cb83710dfe 0xc9c1f382d3031a) (w 0x195224cc02905ae 0x25b437186ff102e 0x1114393863d09bf 0x155c25e865592da)) (q (w 0xa4169849908ce 0xf9c366822308ce 0x1b32111c2d7064e 0x1bd224cc4bd0caa) (w 0x12640c387d11192 0x247c0cf44998782 0x13e10e8053009e 0x80402784990095))) (q (q (w 0x12d443c837d0352 0x2641f382230976 0xa416b80f10526 0xc9c0b081170256) (w 0xb4c1d083ba809f 0x4ac014800305ae 0x137a029c0ab064e 0x18f44f180ab897a)) (q (w 0x2cc4dd86cd0e4e 0xc078896d0742 0x13c02981170256 0xb4c16b83270052) (w 0x25c124404f8516 0xc9c16b804f0406 0xc9c10189ca809f 0x10c2029c3270892)))))) (q (q (q (q (q (w 0x14c3664223887a 0x1bb456283a28863 0xa4218804f01e2 0x247411185528863) (w 0x12664d486e28893 0x199226fca0b0dfd 0x2a0429688170fa2 0x50456286cd0aa6)) (q (w 0xeec4c981310322 0x296c194837103da 0x90421880290006 0xb5c193804f014a) (w 0x29614c829305a6 0x16da120c5a70d7d 0xc9e39387c90c7a 0x1c9c31e80ab14b5))) (q (q (w 0xa4c1698a7f12da 0x14c02780a50d9a 0x138452d40298052 0x2964553404f861a) (w 0x6a4186804f05be 0x1a72027c0290526 0x5d436142d3832a 0x10c62f287490e9a)) (q (w 0x13421f8c40b07e1 0x241c32c44d18756 0x1e8a32ac01f0406 0x199642280a31002) (w 0x256c0fe889d06e1 0x207c37f4801848a 0x190c400824b04e6 0x115c380860911ea)))) (q (q (q (w 0x281437a842703ce 0x7c32a80090246 0x1a6c33287a701e2 0x20ac1be84030316) (w 0xd4c37182bd108a 0x2322304c6bf0146 0x61c3e888a106fa 0xf0437a800701e2)) (q (w 0x19561a986e30246 0x262413988d3083d 0x2409a89df0792 0x199600f8a22883f) (w 0x634051841f0006 0x1b8c15e86550316 0x17e4004441f86a6 0xcac12245f98f7e))) (q (q (w 0x57c24e80088cab 0x28c20f81810f3a 0x107e37686bf0c12 0x107e20f83590d99) (w 0xec184833305b9 0x296a24ec17b0ad2 0xd1c1a281a903d2 0x15a4304c03b0612)) (q (w 0x245422188ca908b 0x71452b82871616 0xcdc3dd83710402 0x6343768009108a) (w 0x49c09080a505b6 0x12742b4803b0612 0x27fc14c8774814b 0x1274052818105ba))))) (q (q (q (q (w 0x11142b4803b0612 0x127620f86d6814b 0x29635f86cd014a 0xb5c19b880d0511) (w 0x58410183e7101e 0x1c051879d0bf2 0x21160e387ea8bf3 0x203c0cf8a4d0351)) (q (w 0x277c10185f904d2 0x28c24e88a7022e 0x1cfa2fcc0a50d7e 0x22462a883b10886) (w 0x2af4088832f141d 0x564004819f038e 0x17e43d3879d02be 0x44605286bf093a))) (q (q (w 0xcbe50689850089 0x28c02288911301 0xec1848a130006 0x273c3868a1a808b) (w 0x7240248a571392 0x4ac08b80450f7a 0xc2450981ff065e 0x15a408887c70076)) (q (w 0x29435f80a3093a 0x295c05e8246808b 0x15aa088c7bd0392 0x1bd437e86ff0e2e) (w 0xdf41d88557139a 0x2f40d582d512a6 0x1e3c12487731506 0x229c088857d0092)))) (q (q (q (w 0x3c4093812b022e 0x71c4f041118146 0x44405187a71362 0x127405286bf008a) (w 0x57c4228008808b 0x60435f80a5093a 0x97415141118d7e 0x18842f287f506d2)) (q (w 0x146c25e84ab0c52 0x8843d684270de2 0x1aa437181a9040e 0x26f44ad82af094a) (w 0x8f411f83370672 0x107c2b481ab037e 0x1a0c24e87910dd6 0x29417186bf0122))) (q (q (w 0x1e1c37782e1008a 0x3040af82990f96 0x114088809d0012 0x1e7424e80a50d7e) (w 0xf3a088c0a50d7e 0x49c09080090f32 0x294112849d0222 0x154c37942a38d7e)) (q (w 0x22ca197c46708d2 0x181425e84eb1086 0x123c19789290f6e 0x6a42cd8427056e) (w 0xb5419b880d094a 0x1bbc15181bf05ae 0x1e640b082030f7a 0x48408b80090d2e)))))))))) (q (q (q (q (w 0x1bac08880f1024e 0x89424e80450f22 0x1162b486bf014a 0x10941e184c10b55) (w 0x12ac257800f084e 0x1c440b98485090e 0x19ac33087490c1e 0x1294354848f111e)) (q (w 0xcdc29681491482 0x1bbc0d4834505fe 0x1bc40e481bf13da 0x6ac1de835d0d96) (w 0x296022816f14fe 0x4460a08a3b0f9d 0x260447781370ee5 0x72411e82710222))) (q (q (w 0x280429b803b003a 0xd141b8803b0d9a 0x29fc16a83bd0ad2 0x5ce0e486cc8223) (w 0x354088803b0cce 0x29fc1de835d0ad2 0xb54052804502de 0x296078801d05ae)) (q (w 0x15a40528609066d 0xb5c022816f14fe 0x295a088c32b014b 0x35c1438009017a) (w 0x79411c82130d96 0xb54052811106e2 0x29fc1de835d003a 0xea052c04502de)))) (q (q (w 0x5bc53f85691356 0xa401d4111808a 0x1140b78a7f0ad2 0x794052811083cb) (w 0x44622d83b0814b 0x1140b780a50b5d 0x7964d78044814b 0x261416f8aa505b9)) (q (w 0xef401d8309140e 0x5bc53f81e5014a 0xd743668569008a 0xf5c1ff4045808a) (w 0x12c43e740a58802 0x1c243e086be82df 0x6ac078817f0dfe 0x1e580ca)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1992482575180009390086),(10,1121515067826962569),(20,136901480046743),(29,136352395354240),(34,639039),(35,8486331036855090684078),(38,61057026490673648194666635),(39,136901480046764),(41,1121496924543115415),(43,963840694907551766),(47,118209916428351),(48,111611974221965),(49,40047192331988312521137636160897663115),(58,4722722301327148498961),(65,23575750664013640577925126),(82,113813212414094),(85,1657456619905613871),(86,963870386419859607),(89,1035945567945375766),(90,2767245823528776589352),(107,846772399001231507),(109,828762947421692051),(115,64383048328715367900954771),(118,134702188167317),(119,1288059732078313497),(121,118209849516179),(126,932356183070220359),(136,1035947224662728838),(137,118207768879242),(142,9187311814154826997899),(146,972895731307700371),(153,188022394642502),(155,136903627759817),(171,1106930760056754487302),(181,8486470648443270488198),(183,594281647309348241084620341390),(184,576508586361339935),(185,127005875298350),(186,1288063580369010710),(187,58034896418086111723847830),(188,1288063580368977934),(208,222104838832168),(215,31131758528153741401669642),(216,13208413748962376736809),(221,10847144907794660253719),(234,8486322025807343861928),(238,891425031574052344718489616454),(242,72541969395999561969950767),(243,544983387895947289),(245,833264898855452814),(249,1035914235689615384),(253,1697298636805591089158),(255,7121253956603356496011),(267,12215238719),(271,1121528813870252205),(273,16443400338),(278,208917679185980),(280,91278068637833224842985510),(288,711639114029678614),(297,13577348635934796931113),(320,1121528812259319953),(330,968375087236817043),(361,1035934026898915352),(379,1441218405574623285),(382,36269877760486248263516184),(384,6936795525814429106327),(386,12766074746089203302426),(387,2434168958625181997713866424156184),(389,126456051818550),(392,8892199941622327533721),(397,136901614207129),(398,75264192533143952200892568),(399,1116998273120780440),(401,1116994424628682904),(403,594258976149692201122954133518),(406,968383331963191431),(416,213309349756957),(423,66498041350774506225090708),(424,87420973490319),(434,1072094762045722965346804293646),(441,220457719136328),(447,1085497266461343889),(450,576520131233431594),(454,30830486416546749686562822),(455,7932924206644854997131),(459,1117024664487125199),(464,1040449175492542598),(465,711639115170701334),(474,7674777888649905578151),(475,16711819465),(477,75264487744095128357593256),(479,8892371093803075444872),(485,1035945574053109848),(495,8855432564711244300430),(499,932341341274497163),(502,183623811194950),(503,1504246261309063182),(504,12322933991431280402446),(505,1504245711217672206),(508,1085484072322023622),(509,936862535504150543),(514,1837530776011939919),(515,4722762847470307754006),(516,576496490189807633),(520,7711671376794841366666),(521,132505044328590),(524,1121528812594897041),(525,1040432681274704047),(529,3210107309380807507974),(532,8855301948225745158288),(536,8782877617354998506862512405954582),(538,28110587807869520008265734),(543,846776247157735571),(546,12885418031),(547,75264487744115471537578184),(548,136903359135890),(551,9150670554525783654568),(552,1288077325875011598),(553,8486470661086043586694),(554,28724166703),(555,1540278906820018198),(565,1085463728873414795),(566,203416564064306),(570,119311441690777),(573,136903761952921),(577,190221686292554),(578,190221686292506),(579,190221686226970),(580,190221015138330),(584,9150670554527931424966),(585,1810633),(586,1810588),(587,932353984919879819),(588,12886179901),(589,190221686267930),(591,4722830401465322233903),(592,208915330375772),(593,576504186167091222),(598,1612416766616059942),(603,70126220870273081181388977),(604,1121523314097250473),(611,977399328853729337),(613,136349911334972),(616,36271648864106050285371436),(619,132506655072457),(623,131955220938833),(628,1117024664486740134),(629,1878071421143056466),(641,8892154900677848809638),(645,62129386946622),(649,1121528811319910573),(657,1630367394122326090),(660,199018517487658),(665,10551893428620440625174),(677,27808319472989616575340558),(691,127004734316679),(694,28455206974),(697,4280058992004623204408),(701,213856219643910),(702,8486466158039661658246),(703,216055242899462),(704,134702859387048),(705,213308745809960),(706,222652312666118),(707,224851335921670),(708,224853617901608),(709,96217938935951),(710,34156139256652203848712209),(711,3514655),(712,3547439),(713,1085481322938507406),(714,9187564045974489211056),(715,1121502422369706153),(718,2629919),(721,18740084387141758056841230),(722,1121530462063755417),(723,576494839244472342),(724,216057524879400),(726,28992077886),(727,12215107647),(728,3186983),(730,118211392749703),(731,111230030553340381506175006),(732,3383599),(735,38689426536200734379425806),(737,927798153993445390),(738,3186995),(741,3383607),(743,3449143),(746,3547447),(747,10469236763),(748,1121528811319910569),(750,3394592767815082098710),(753,38688024556625685324677134),(754,3547457),(755,3187015),(756,3099395317538511470598),(757,222656742391880),(758,1288077325875011610),(759,100949475365900790123339790),(760,576527280005414974),(761,936862535571259531),(767,3481935),(768,3514703),(769,3383639),(771,3449175),(773,3514711),(775,3383643),(776,2842935),(777,98418036097166),(779,3514715),(780,355818457503342606),(781,9150670554527931392200),(782,106115221553213),(783,1661884893925785638),(785,3449191),(786,3416427),(787,468430992270090319),(793,132503232192687),(794,118203473354823),(795,9187518998432672325779),(797,9150670554527931400392),(799,131953073455153),(800,72845455256518530608226440),(801,3481969),(802,8892375597952793968813),(803,1040450275608486026),(804,74960522092585459421347999),(805,522474738292506694),(806,3449203),(807,66524816007216),(808,576511335341875262),(810,103915661418638),(811,963870386419859479),(812,963870386017198219),(813,103915661418535),(814,9187577558973266985127),(815,6288141257870824840332470433357874),(817,66526628003900),(818,932328145524179079),(819,9187559539074112323751),(822,576496490592567344),(823,9187514495932623872204),(824,4722645736836559159318),(825,28186771518),(826,62127776186416),(827,4722830402015615115326),(828,117112015798416),(830,864786795631353905),(840,64684246680382504472526987),(841,1116992773347090489),(842,1116998272919207993),(844,109413756493959),(858,87421241942158),(867,6715398548333900587023),(868,96768768483467),(871,9187564043225710379214),(874,69519064483545852848431127),(900,95667176218673),(901,132505983983792),(903,1612398074985767010),(905,58035154658990139577434143),(906,2941231),(908,35738289045533),(909,3449209),(910,36574175471422335386845231),(911,4888645085047460803103957625323576),(912,4169319979666758574094),(913,1711429986982305821),(914,100617327558790),(915,27717009470),(916,8855301946026721869968),(917,136905372786857),(918,3099395317540793450536),(919,3481959),(920,576517381850382374),(921,1121528813870039214),(922,16624611785777044571373574),(923,576527279736733752),(924,2596448045819606847137318319734806),(925,1117024664487002310),(926,828762947891486858),(927,977397681265098894),(928,316946806196318514975489785870),(929,38690090848697359413002288),(930,116562259992721),(931,954876934080757899),(932,3547423),(933,91277699689437103546294314),(934,1441214007528063023),(935,28723642430),(936,113808983547975),(937,114363101986887),(938,87421443268750),(939,126456051392551),(940,136905372786854),(941,968374535870169230),(942,8486322025255373201542),(943,932357286340444298),(944,1121523863517585588),(945,132506722082992),(946,14832722058),(947,10670506000),(948,1121528814205984944),(949,127558852468911),(950,1121523864993988761),(951,1040449725382910154),(952,3481903),(954,716152614698401870),(955,113810124955694),(956,87420771614766),(957,1080969473349263407),(958,195613266623577170262318374934),(959,3210102802481504575502),(960,4722911466257071153174),(961,2066283061724846407694),(962,4722830383871055749134),(963,1040432131183337622),(964,3416445),(965,136343804387383),(966,136352328237113),(967,932341891634380959),(968,968374536943951935),(969,7637740269920173834383),(970,96218744242310),(971,94018043166766),(973,788217356300238987),(974,96217938968715),(975,4722722307926835838990),(976,87421577412742),(977,10671579270),(978,12886392895),(979,932341340804694166),(980,1085473625686343855),(981,3416411),(983,702609926220464154),(984,1040449725382910094),(985,2031745),(986,576514633339748394),(988,127558851551271),(989,69520355917831526730317998),(990,1040432130981970062),(991,113811266068619),(992,1771099121151404851214),(993,972895730905047175),(994,932332544376094855),(996,576494839244439566),(997,101167351980179),(998,132505715417264),(999,8855414550312466382990),(1000,1278045),(1001,131955691233424),(1002,968387730009702535),(1003,1040445877024596103),(1004,11806492703664302841873),(1005,132502963200105),(1006,132506721845420),(1007,7084382987553988771984),(1008,64987400504012844940984455),(1009,1116998273120706712),(1010,5050894460773104542368099266248726),(1011,4722911475605067776056),(1012,13577348635934797389872),(1013,96218408771726),(1014,136905573728361),(1015,1918659564040838266886),(1016,1918673076490464280582),(1017,136350046003230),(1018,3416435),(1019,136350112620599),(1020,869295895434616982),(1021,203417771982898),(1022,131951999426590),(1023,936862535705018507),(1024,9187347840204207882382),(1025,87421510336535),(1026,13208332681418425950255),(1027,11806461178466844139537),(1028,7084261359569871495198),(1029,3481963),(1030,103915594293390),(1031,96218677321870),(1032,292768063793897489),(1033,131955220652110),(1034,1080959577744744497),(1035,1966189),(1036,208914793332796),(1037,101167351906355),(1038,824254950418817166),(1039,202317723467824),(1040,8486326530506415587462),(1041,1040449725315760270),(1042,114363102093451),(1043,132503232192657),(1044,121510599155912),(1045,936862535503962271),(1046,1085485721589465289),(1047,199019188731983),(1048,168229104672791),(1049,18740416487081879984619542),(1050,792356585258758943291015151664),(1051,136904768684244),(1052,1121496924475957398),(1053,126456722907200),(1054,1040449725315334286),(1055,136903694680169),(1056,9187577558973267247304),(1057,136904768463029),(1059,119310837670039),(1060,6715263390866586460175),(1061,11806492730053185994799),(1062,66526359568440),(1063,576511335677280282),(1064,114363102494918),(1065,1441187619047669789),(1066,15906611372),(1067,199019188731978),(1068,1121528813870252208),(1069,1020135437826175646525613916185),(1070,86447346507248549999345784),(1071,1040449725517127830),(1072,132506654793897),(1073,27918336062),(1074,100616656593031),(1075,75264524637600868633862318),(1076,114363102478471),(1077,8486475169637500305608),(1078,12766074727402136289358),(1079,8486466158589753508040),(1080,8486331036855090659496),(1081,132506722107596),(1082,1612355194636263494),(1083,136904701575337),(1084,136904701305001),(1085,4280153591239116816464),(1086,1044962121505947848),(1087,127007485976711),(1088,1121530463808970968),(1089,1080992019110232231),(1090,1040450275608510671),(1091,8782736489774992637549300444160014),(1092,13651626560120932646962),(1093,224854490456104),(1094,1080963428250927248),(1097,8486322008206566809616),(1098,4665464298171224442165271061717034),(1099,968361341193633926),(1100,132506654736553),(1101,127008022847623),(1102,136902151184556),(1103,824256600088952967),(1104,932353986262196362),(1105,69521130771167260804972683),(1106,4722875425365827190831),(1107,100615985488010),(1108,792729753094414482),(1109,8855473083357954695207),(1110,33853797224871843798065196),(1111,203421664575586),(1112,9187564043225508987080),(1113,136353267228750),(1114,1884259),(1115,190221014786077),(1116,1711438234930520156),(1117,118761685942470),(1118,132506654941382),(1119,136904701567177),(1120,132506990485703),(1121,1085495067505336465),(1122,136904701239465),(1123,198465338834984),(1124,414378999440523286),(1125,1121530463808970936),(1126,103916064104594),(1127,576496490592534576),(1128,8597218666330316988586),(1130,1121502422705299632),(1131,1044962119358202024),(1132,9187564032779745624237),(1133,136903762043084),(1134,136904701501641),(1135,1044962121707339982),(1136,136905372664009),(1138,1121523865061171353),(1139,13651707639209487368242),(1140,576524530555174974),(1141,100616455241875),(1142,7932924208295196278922),(1144,127006882062511),(1145,1085495067303846033),(1146,136904701386921),(1147,1747432393037717551),(1148,106115221553325),(1149,127558852731087),(1150,235851418820634),(1151,1121515068766748853),(1152,9187564034978970435768),(1153,9187564044322335940742),(1154,203416228257845),(1156,1612355194636263462),(1157,819750800968704143),(1158,7464543302034975121872213387386988),(1159,8855486620551492485288),(1160,132506722107595),(1161,9187564043225576104141),(1162,132505379938511),(1163,4722645732437975711782),(1164,544997681681326127),(1165,127007486042247),(1166,14564352146),(1167,1121502422369697965),(1168,1040449725315375251),(1169,62126769537071),(1170,576524531561889854),(1171,927828394320977935),(1172,188022394642454),(1173,1121528813870055604),(1174,136905372786886),(1175,1121528812863496361),(1176,927828393247236118),(1177,9150666051476381884584),(1178,864777993632219166),(1180,972895730300936330),(1181,8707655932544204120209),(1182,23287824446),(1183,96768767647759),(1184,968387729405624455),(1185,222653185220614),(1186,1819489987075645487),(1187,1085463729074946190),(1188,118208171532426),(1189,932356186829086859),(1190,8486322025257252274310),(1191,896312544523829383),(1192,127558852403369),(1193,936862535235526815),(1194,932356736584630410),(1195,1040428282691272873),(1196,106115557064872),(1197,12953559208),(1198,1288063580369010702),(1199,1288063580369035278),(1200,1121514518809747640),(1201,968388282986668167),(1202,4722834913862317752358),(1203,1085481323207401670),(1204,134702389682322),(1205,8523328107792261324935),(1206,1572993),(1207,1080992019110371496),(1208,15975159617400802197518),(1209,98416425255046),(1210,968365739173101703),(1211,87421509361679),(1212,132504104665261),(1213,8486470663288824971407),(1214,1121515068766822581),(1215,6936809038262578765978),(1217,157786093273114),(1219,532376785629993634439898587275),(1221,1040440377788973190),(1222,136355549855849),(1223,132505178595344),(1224,941366125936386095),(1225,127008023109798),(1226,75264635363109004216041653),(1227,8523364149785366216838),(1228,118210788769938),(1229,576524529481269298),(1230,87421577478278),(1231,91276814245717717129936913),(1232,15503319175),(1233,936862535235256395),(1235,1896085819988181048),(1237,1121502422369714342),(1238,7600923336362504347663),(1241,6936795525814429106322),(1242,100617327837352),(1243,196819561537574),(1244,15503507527),(1245,12886327359),(1246,12684951709),(1247,891425033308082321392344514600),(1248,7084401003601362878608),(1249,9187523502031762817175),(1250,1117024664621293736),(1251,13356528204431072444458),(1254,136353804386393),(1256,824253850974396563),(1257,96768768655499),(1258,128104850071694),(1259,576520132105846844),(1260,113812943519882),(1261,1121528810178969769),(1262,136905372336297),(1263,96768768598155),(1266,7600878300365559554063),(1267,576496490592567352),(1268,128106460790951),(1269,130304812941480),(1270,106115221545133),(1271,869298094457921712),(1272,103366039650347),(1273,132502963716201),(1274,103916131229846),(1275,16443400372),(1276,1040446426780582031),(1277,11806492730053185888285),(1278,2250736989464842010634),(1279,101167351849095),(1281,69521130766659259036942470),(1282,569517103240364572985693126790),(1284,6789226074074862731402),(1285,113259362263121),(1286,1121523862846480534),(1288,10588822942266880737311),(1290,824246153319178382),(1291,188030850367510),(1292,96218878451851),(1294,199018181943338),(1295,2914801762269296582678),(1296,1085473625417842863),(1297,113812742193290),(1298,136351656615990),(1299,1121502422705234089),(1300,13872496542763753201720),(1301,508957340796944432),(1302,824258249020907674),(1303,1657386790648553519),(1304,7637843855460718141578),(1305,8523183983808495141006),(1306,788221204926480526),(1307,828762948294205575),(1308,1121496924073296038),(1310,10403111055),(1311,63779258220604),(1312,10537361542),(1313,711653962268524572),(1314,190221350682650),(1315,136903225057464),(1317,1085481873164337325),(1318,824258249020907659),(1319,846777897297723539),(1320,11142617080943813640206),(1322,1040432681274720431),(1323,114363102224523),(1325,136904768422068),(1326,12617964804669589348377),(1327,8523364137141049614495),(1328,11437373169657520111647),(1329,8486430115490425069607),(1330,833236304170303536),(1331,1687627),(1332,1085495067438227601),(1333,130304208887976),(1334,50179614501320403205255507223513284614),(1335,36574175471422335386771481),(1336,10551816859179364335633),(1337,11806492703664235683857),(1338,113252852031503),(1339,190221686333466),(1340,188022327394326),(1341,235859606175766),(1342,79170139185167),(1343,12886196287),(1344,10603716655),(1346,702631914774978582),(1347,616566985941866253940921000078),(1348,9150666051475844939918),(1349,233653469462570),(1350,932341891634380939),(1351,1040449175492542607),(1352,932345739992227975),(1353,9187564043776405405867),(1354,932341340804096075),(1355,792729753094307879),(1356,1751930493697449994),(1357,1085473625216540847),(1358,891425031574052344718489354278),(1360,1823983689688825871),(1361,1044962121505972430),(1363,9187559539074112315559),(1364,24764219454),(1365,7261399777570449922909246547361830),(1366,9150512907648506642489),(1367,111225898279994890608189457),(1368,203417772023858),(1369,96768164479022),(1370,1932092074401251350),(1371,97318457401482),(1372,927827290380312637),(1373,1121528813870096557),(1374,932341341542989959),(1376,1823983689688899599),(1378,1966209),(1380,96218878451854),(1381,1121530462130839705),(1382,116010692018355),(1383,9150404794861318774800),(1384,6490985146439458115534816769703983),(1385,1080949679992610877),(1386,1080949679992332315),(1387,4722722301328222314522),(1388,1040445325121503367),(1389,1121528813870317752),(1390,72846340961476934196650150),(1391,8892366571509669814442),(1392,22482518078),(1393,75264524637582175795273898),(1394,792354166447780901173894512687),(1395,936862535235395729),(1397,9150512902143969075257),(1398,132506721951920),(1399,12766074727397505351706),(1400,1612345848115945519),(1401,12766074740591645081626),(1402,75264672153005564112576664),(1403,136905372475561),(1404,9150666051478529630358),(1405,58337607600940520966512787),(1406,1121523863517585558),(1408,1040450275608486038),(1409,797207507151339576),(1410,132506654875817),(1413,9187564043225643098295),(1414,616568195125877223662843969680),(1415,203417772154930),(1416,27918860446),(1417,127005875380393),(1418,9039881987201338376343),(1419,1085494515534741673),(1420,869298644213686439),(1421,10603716663),(1422,932332544376094859),(1423,12322780866295170981919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514688,get4 s2514688 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514688 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220c48783750799 0xee3d9803a8547 0x23543dd85970775 0x7a43b042ff8612) (w 0xca41a281a905b6 0xcbe01d8309068e 0x2dc05e87b10261 0xa1c06b8195031a)) (q (w 0x12c424b800881af 0x1d840f28a4f066e 0x35c0d382770426 0xc2416d82dd039a) (w 0x35e46a859705fe 0x2bf425e8aa90a19 0x235412580d70052 0x1bfc3768817065e))) (q (q (w 0xec56280450d9a 0x5240bd824081af 0xd144f78239066e 0x3c416d81bf0352) (w 0x35c4f687f9009e 0x11401d8ac50612 0x4c601482de81af 0x2c520f2c3091356)) (q (w 0x232c49684d70282 0x27bc3d480471616 0xb742ec81a9068a 0x35c1848513009e) (w 0x5d435c40d78076 0x1b82143c7490862 0xb6a1b4c6e508da 0x138428f41318262)))) (q (q (q (w 0x70c18681308763 0x5ae002816a8387 0x212a1ddc35d0a65 0xd643a543bd8af2) (w 0xf3e2a580448787 0x8c21ebc57913f5 0x228c437423186aa 0x10c62c68044883f)) (q (w 0x168a234c7210089 0x2c2c433449786ba 0x14ce1ad8832893b 0x1c622a5c56f0f01) (w 0x28c502456b86ae 0x15c62b889248af3 0x1df22bac5750e85 0xd54568435b86b6))) (q (q (w 0x165e1aa8ae48b1b 0x221a1abc35706c9 0x15dc38f435586aa 0x44600f811086cb) (w 0x24aa1acc3590b7d 0x15bc2f84577834e 0x166e4b688948adf 0x1b322d1c4d50fb9)) (q (w 0xd9c3a6824b0f1e 0x16fe40486b68b57 0x23522ecc9150a3d 0x17c601d891f12b2) (w 0x17e63438709133d 0xec1848aa710e1 0x18260d286668c0b 0x181601d83090c0a))))) (q (q (q (q (w 0xb7c39e80f10745 0xec18480d70c0a 0xea1d1cac50d9a 0x484498460583ca) (w 0x2414c82dd01e2 0x1b341d18605039a 0xec18480d707d2 0x7240f243a3958a)) (q (w 0x25bc2a841e58076 0xadc57d80088c43 0x794184865d0cce 0xe8c30281c70076) (w 0xe8e57085ee83cb 0x1974333cb0d0ccd 0x19ae01d83090262 0x12f4505881710f5))) (q (q (w 0x6643e881410aae 0x27b40df81a9149a 0x19ac10186ff0ff2 0x14b406b83e903ca) (w 0xec18481310cba 0xcdc1b685f08cd7 0x1e741018053037e 0x58401d83090262)) (q (w 0x1974335866703ca 0x14e01d83090262 0x79601d832f05fd 0x7940df82710be1) (w 0x14c01d83090262 0xd74040861880a7 0x18140e486cd01ae 0x1dc3a041e580a6)))) (q (q (q (w 0x6343438a0b14ce 0x205c37f80d707d2 0x92c56281c90d9a 0x14c30281c50be2) (w 0x18f4505881e85ff 0x8d435685b90326 0x2a0435f808103ca 0x1bfc2f8824b05fe)) (q (w 0x6ac0e281c90d9a 0x35c1f480530c0a 0x141c023852080a7 0xc241ba8a4709ae) (w 0x1f72023c03b00a6 0x4ac35f8a1f0496 0x1544221804708fa 0x89424e89030282))) (q (q (w 0x4c40d58a3701ae 0x144c02782dd01e2 0x11e01d830900a6 0x4c40298b190f51) (w 0x1b3201dc03b0612 0x168a01dc03b008e 0x95434340479576 0x1bf445a8964809f)) (q (w 0x35e213899a80a7 0x71653f803b0b5d 0x255a02cc05902d9 0x29a0f2c95103da) (w 0xe1217fc005000e 0xc2656286ed102e 0x1b12197c11f0339 0xbbc383435d8b7e)))))) (q (q (q (q (q (w 0x1a7a221c6db0dce 0xebc20e447d8322 0x1b0c131867a875f 0x19b226bc6b9093b) (w 0x3ec1ad451384c6 0x148653a86be86b7 0x18aa2d1c7930491 0x5043d345af8bce)) (q (w 0x16fe23d88e48b73 0xec2220c441088d 0x205433643b184de 0x24542f9882c888f) (w 0x127433645e78722 0x4cc09d84568be3 0x17c53f413b884e 0x181649e849a8be7))) (q (q (w 0x5d230cc3c507dd 0x24f4182465d9306 0x17c435c430592da 0x1a922f8ca7f12da) (w 0x2aba333c95f08a2 0x11b4381466b8816 0x95c28746cb8df2 0xffc02186468dd7)) (q (w 0x6e425740438ede 0x76c25546478712 0xf8442c41db83c6 0x18c426947098ed2) (w 0x17a61c385e88e1b 0x1b8a388c4bf15e1 0x12f438747178076 0x1c7e09387c48e1f)))) (q (q (q (w 0xd5a288caa90a21 0xc92390c25500e6 0xb7c01381ef0526 0x7be01d802305c2) (w 0xc9637f88b510ad 0x214239ec33f0d5d 0xee61ba83950772 0xf344b3474189ca)) (q (w 0xe560018375072a 0x21a428e85010799 0x264446745018006 0x1b323a1c3e9008a) (w 0x2c0c28087431522 0xe5427383030352 0x1c5c01d896d008a 0x246c0f882e307d2))) (q (q (w 0xe5648d81f10e82 0xc0e182a30261 0xa8c1dc84e28547 0x840528a868547) (w 0xee609889ff038e 0xb7c16d89cd0795 0x1c8434443cb90ca 0x139c0f483ca89c7)) (q (w 0x246c15183b913b2 0xe544ff83950006 0xe56558868c8547 0xee634288110d55) (w 0x25b4022877b119d 0xb8c1f487170076 0x91c0fe84288797 0x1b3405081c7157a))))) (q (q (q (q (w 0xbf21e5c03b0796 0xa94297833d0276 0x182c15e866d01ae 0x4ee01d896d0e9e) (w 0x4ec37b88750df5 0x1cbc16c828b119e 0x15b41be801f03b2 0x7f4511824b0512)) (q (w 0x2af437f82470262 0x25b402280a1038e 0xfa400187170076 0xee209dc3cb1236) (w 0x1c8435e871f02b2 0x16b436687170d0a 0xec4b680450276 0x11b434441d987d2))) (q (q (w 0xbf623686c085b3 0x25b417e846d09c5 0x100c2ad850e85fb 0x248c52283c110d2) (w 0x35c17e871f0292 0x1c5c40a86cd03b2 0x18f43a786170b5a 0x218c3fa86cb0e4e)) (q (w 0xec4b680450276 0xb6a09dc3e91236 0x4ec14582dd003a 0x1cc361413b8796) (w 0x5c33241d98d16 0x27c3af40178006 0x1c8409986bf06fa 0x103c00187170d0e)))) (q (q (q (w 0x4ec3a7860b0b5a 0xfa401d896d008a 0xb8c40d899a85fb 0x1c0420484270a86) (w 0x25b41f480450d0e 0x5c38b82fd0076 0xb8c3a142fd8dea 0x25b417e8a0d14b6)) (q (w 0x5c15187170076 0x14641ed83cc802f 0xc366801710d2 0xb8200bc13b0546) (w 0x71c511801f0c26 0x5e00180170142 0xb7c17081f11369 0xa8e40a88ce8277))) (q (q (w 0xb7e380871d0dfd 0x1bf43808a6f0d35 0x1c5c20b89cd0dfe 0xb7a17ec6cd002e) (w 0x1c5c380869b05f6 0xb7e36686fd139a 0x1144e6872710b5 0x1a6c01d896d07d2)) (q (w 0xbf416f87010e2e 0x29140c785d685bf 0xf0422a86170d7e 0x62420b88690076) (w 0xb7c36686f5002e 0xf3434c80a485fb 0xd9c17188690006 0x16b42f287170496))))))) (q (q (q (q (q (q (w 0x23c1f4804512da 0x21a21dcc0170076 0xf34434406180c2 0xee405f806100b6) (w 0x23c0138003031e 0xc1a02dc2df002e 0x1d342ba8511054a 0x1bf437f82571246)) (q (w 0x25b42d685e5057a 0x84437540618076 0x100c37f80611246 0xbf4393863d00b6) (w 0xec4b682df0272 0xfa402286cd0e2e 0x25b44e6805680b7 0x25ac1f480450076))) (q (q (w 0x23c0e681ef01e2 0x15e00b805b073a 0x233c17189b505b5 0x91c1258ac90e2e) (w 0x71c40e803b12da 0x11400b808f00ae 0x3b42a9405787d2 0x1cfa02dc147031e)) (q (w 0x9c047805b08f2 0x1a6408d82dd002e 0x1402013c057061e 0x2a9c02dc417104e) (w 0x4c44388a370526 0x18602b81c3002e 0x1794145874d0d95 0x11443187f50b5a)))) (q (q (q (w 0x1b3401d896d07d2 0xb8c00b871700b6 0x70c03083030352 0x9ec280405b80ae) (w 0x49c17040bf882e 0x32407b81ab050e 0x17143188291153a 0xa8425288f70b12)) (q (w 0x16b44f382bd0d96 0x1fd4127856d0e5e 0x95c37c870310c6 0x1a7c01d896d119e) (w 0x16c05f88cf04ae 0xb8c18181a9040e 0x1c5c01d896d00c2 0x11436681c30a7e))) (q (q (w 0x5c02b802707d2 0x92c53240279236 0x9c0e382470262 0x11400b808f00ae) (w 0x1c5c01d896d07d2 0x9e39085ac802f 0x258c23b809f0339 0x5c3e1812d1282)) (q (w 0x236c3e140578076 0x1a1a02bc057081e 0x15c00b405b8812 0x186096894080af) (w 0x2ec1ff408f811e 0x4b41cd87cf0046 0x71c12380170f86 0x1f3a011c0570142))))) (q (q (q (q (w 0x23c3e1839b00ae 0xfa402285ac80af 0x1afc390803b12da 0x23c3438057013e) (w 0x8c366803b12da 0x1242011c717002e 0x26c3ae4057922a 0x295c025408f8006)) (q (w 0x22441283c900a2 0x1460d287288097 0x2ee25a81f109d1 0x23ec4c985170769) (w 0x744a040bf8732 0x3b64c989971216 0x3de1cc80a506f5 0xe8400d801f1469))) (q (q (w 0x297a08dc1c911e2 0x1141f4811b0be6 0x51e3d281c51376 0x7c10188970741) (w 0x2ca0e6c4bb0492 0x3c41458029139a 0xd3440781a88167 0x60c3cd80b3066e)) (q (w 0x56404b8203145a 0x229c0e240b38f22 0x8fc4e881a883df 0x23ac4e688390606) (w 0x1bd42e182990f96 0x60404e80650012 0x1e4402283e903de 0x2cc0e281590306)))) (q (q (q (w 0x1e9437e81c5028e 0x51c37e40b3828e 0xf3c4bb85dc828f 0x1bd20f7c427078a) (w 0x712108c1c50f22 0xe0c05987d103de 0x2ce02281470422 0x5843d188a7113d)) (q (w 0x7be1c188c8828f 0x7140598333028d 0x85a059c9bb0f4a 0x121a0a3c0b30076) (w 0x183c0fd84830196 0x82431e807100d6 0x28ac40f84690862 0x89440b8687078a))) (q (q (w 0x137c0c387d1028e 0x1141f4818d0a12 0x92c035c0b3038a 0x186449f84f480e3) (w 0x137c0a385ff1016 0x1c41f4818d0a12 0x71402284fb078a 0x9409e42118166)) (q (w 0x59c1a0857b01fe 0x120c2b280cb02a2 0x166430a86690936 0x1b5c03582610422) (w 0xf1427d86870d5a 0x1f440c680450ad2 0x2cc0e2803b030e 0x19a430e8564804b)))))) (q (q (q (q (q (w 0x9417184fb0422 0x7140c387d10ad2 0x1a6a012c0710166 0x9405981c50316) (w 0x1c041be892c804b 0x189c0f388c90dfa 0x1b5c0c387d10202 0xec37f8045078a)) (q (w 0x1ae0598025038a 0x1ac37a805f1441 0x7140a386ff04e6 0x62c34d80250166) (w 0xc8202fc0b3038a 0x68c4f68645106e 0x147c3ee8679034e 0x17c25e86ff04e6))) (q (q (w 0x51c0c6818b004a 0x7141f480b30076 0xfdc1d74025808a 0x251c0ea80b90966) (w 0x1f741f081a303fa 0x17e01d851b0a3e 0x29c17f803f1365 0x90c4a3818b0032)) (q (w 0xec0d381fd068e 0x256c18881a880d7 0x234419587a880e3 0x2ce0388b0503e2) (w 0x1ae035805f0076 0x277418c897900e1 0x4f633386be81ff 0x51e21387f309d5)))) (q (q (q (w 0x173c0a38a610dad 0x1bd409e859f0b42 0x5140d580651602 0x251c46882e3027e) (w 0x940fe89ed0486 0x1f440c5805f0076 0x2cc07f87b30322 0x1ae02f803b00d6)) (q (w 0x1ce437681ab1325 0x152c29780750dea 0x1b5c34d870101f6 0x1d63d980250d0e) (w 0x2ce4c983991461 0xc8c22780750d7d 0xd243d482e303e2 0x17c25e803b0332))) (q (q (w 0x1fdc39b406b80d6 0x1ecc03586d70e02 0x17c25e803b004a 0x1ea40fe889c80d7) (w 0x277426a895b03aa 0x1ae02f803b00d6 0x175c07789a70b41 0x1afc36b869b0e02)) (q (w 0x12f401d889d0f66 0x1ac0ca818d0326 0x234203ac05f05c6 0x1d40fe832309aa) (w 0x17c03581950076 0x147427c89d680eb 0x13844ea87b30172 0x1d43d4833912b6))))) (q (q (q (q (w 0x17c03581930fa2 0x1814376405f804a 0x1d63dc82cc80d7 0x54c2d380c70911) (w 0x2b7207fc74f0c2e 0x4f626c81c104de 0x112a02fc27300bd 0x135455141478a6e)) (q (w 0x1245114151843e 0x135454941678802 0x79e0e488ea838b 0x147c12389e907fd) (w 0x13541fb84b28423 0x28c1d0421790b2 0xa1e2978a3e84c3 0x10a149c3770bcd))) (q (q (w 0x2b841f640438732 0xbf6252882e85bf 0xc1e34d8101142d 0xc46147828d0fe1) (w 0xb3416581ad0366 0x1d6437e41b38ad2 0x16a2191c1ab036a 0x2a74167862d053e)) (q (w 0x1bf445a875703b6 0xec2b481b30e66 0x173c28481f7044a 0x25b4562853f0c46) (w 0x1cc0bc85a10f66 0xc8c3d943418ad2 0xec3994323958a 0xed64b687b3075f)))) (q (q (q (w 0xd141b882830d0d 0x276a1dccac512da 0x25e41dc81a904fe 0x2b141a087b312da) (w 0xee417181b28773 0xb641c541b38b9e 0x2a742578a690992 0x1bf457884a5097a)) (q (w 0x161c31585f70e66 0xa2c39787f50af6 0xcdc2e885cd0182 0xdac18982cd1366) (w 0x89401d856905c6 0x25b428481f903ea 0x1bb456287b30a7e 0xa044ac837085b3))) (q (q (w 0xb644bc86870506 0x1bb403e822f0292 0x16841dd817902ea 0x25b42b487b30366) (w 0x1b5a0d9cac50682 0x192a16cc96d0076 0x14b437e842106fa 0xed425e846108c6)) (q (w 0xc643b684770b4a 0xd064b687b30d36 0xdae37a80fb01e2 0x2b1416c81b30216) (w 0x25ec0c041b3844a 0x11bc2a685d88773 0x2b3418084610772 0xccc19483710626)))))))) (q (q (q (q (q (q (q (w 0x7d4112803b0e66 0x25b456287b30d7e 0x18ac54e43bb8366 0x191c12883cb8af6) (w 0x1dc43978065046a 0xc042e880c10302 0xb8c18982c90536 0xec2b4832906e2)) (q (w 0xccc145853f12da 0x1ccc37e84a5036a 0x7d416c850903f2 0x1afc0c68687044a) (w 0x1bd456287b30366 0xcce4b6803b0776 0x188c27887db15e1 0x12942fd85fd0c4a))) (q (q (w 0xf3e4ad896c8777 0xcdc0af817b1331 0xe0c37a8af7079e 0xfca1f0c96d06fa) (w 0x299c03b83e10776 0x63434382d90dda 0x89401d87330dfa 0x2b143d986bf0666)) (q (w 0xeee0fa896d0366 0x52416686110909 0xdc419b875705c6 0xf3c3e884270e66) (w 0xec2b4833313ba 0x62c34d8101030e 0x25b40d987b30d7e 0x8940fa8ac505b2)))) (q (q (q (w 0x120c032875087c3 0x1cbc30b8235095e 0x15a42e885d30ee2 0x1fc400587a287db) (w 0xbc4145828f066e 0x22d41f682cd059e 0x1bf43e8829d084e 0x9e419183b50352)) (q (w 0xf84125836d04fe 0x1a6c08081870ad2 0x25b40d986bf0316 0x8940fa8ac505b2) (w 0x1f4453381ee8017 0x2c37683b50dfa 0x61c11282d90202 0x2b1435f818b0d36))) (q (q (w 0x17a2005c96d0366 0x53c21284fd0752 0x120c2788af1095e 0x189431188b50936) (w 0x299c2dd85bd0f56 0xed411a86fd0fa2 0xeec03b824b0646 0xb640fc85690dda)) (q (w 0x1ab40c68687044a 0x2b140d986bf030e 0x1f843d1414f92da 0xb3a0f7c17d02f6) (w 0x16442ea823512ee 0x154425e8af10c52 0xdbc13c81a9055a 0xa2c4b685690496))))) (q (q (q (q (w 0x1d5c0f783370666 0x1ccc1e786fd03a2 0x53c09b8af70056 0x62c11281f505b2) (w 0x6cc56286bf031a 0x25b401d800b0dea 0x1c54578400b8f66 0xb643f6802b8786)) (q (w 0xc4c15688cb0dfa 0x9fc12587b30352 0x2b14005896d04f2 0x6ce1be89a2829f) (w 0x174439784bd15e1 0xa2c2b481b50592 0x129427941d185c6 0x202c0e8851b09f2))) (q (q (w 0x1bf40da82c90ba2 0xb8c56282d90ad2 0xa2c4b6814f06e2 0x89401d87330016) (w 0x53e4b687b3158a 0xa0c14089eb06fd 0x20403986ed0d0e 0x7464b687b30d7e)) (q (w 0x53a0f7c3410de9 0x2bdc3d9414f8652 0x299a13fc3cf12da 0xdf42a8853707f2) (w 0x6d42de8623095e 0x189425284f70782 0xebc37e83c30b76 0xc4c1b8824b044a)))) (q (q (q (w 0xb644b6827f0f66 0x12f401543238016 0x92c1d786fd0646 0x2c112831306e2) (w 0x9fc4b682d90f66 0x1a407a87348647 0xb34164806980de 0x18a42c885d5046e)) (q (w 0x1a6c0158af104a2 0xdc4343818b05c6 0x6d41038279031a 0x135427086fd0352) (w 0x1ecc0058569097a 0xc8c13f896d05b2 0xb2412880688057 0x17541e18237059a))) (q (q (w 0x1a6c4e386390b22 0xdc4343818b05c6 0x9e40c681b5094a 0x1ccc0d486fd040e) (w 0x89401d856915ee 0x25b43d982d90016 0xae015832304fe 0x1a1c19b8a6b06fd)) (q (w 0x14cc37680730292 0x1a6c07d835b092e 0xdc417183130632 0xac35f814f0016) (w 0x1ecc57b82d9036a 0x11441b5406992da 0x1cc16c82250f82 0x163c01586bf0d0e)))))) (q (q (q (q (q (w 0x92c14183c30b82 0x2c4b681b500d2 0xebc4b6406985b2 0x6d40e8849680df) (w 0x1ecc03786fd00d2 0x1a6c07d82250016 0x3d601586bf05b2 0x1a407a834512d9)) (q (w 0x8943d9806f0dfa 0x114407881ee81eb 0x8dc2e0858f092e 0x3d409c832303a2) (w 0x1bc37e81b500d2 0x1ecc16c802b0d7e 0x2e00582250ad2 0x139c1bb83b300ad))) (q (q (w 0x2e0058ac48057 0x2b1202bc89d12d9 0x2c366806984e6 0xedc20e406f92da) (w 0x2b8c3d9870910b2 0x2b1435f818d0f1e 0x2c366803b00de 0x2b7a037c7b312da)) (q (w 0x2c36682730076 0x11c1b840f592da 0x16842e782cd05c6 0x16fc34d80fb02f2) (w 0x1ecc07a84d50e12 0x19412181ab00de 0x2c3668273048a 0x2b1416c896d0ad2)))) (q (q (q (w 0x1be0fe86cc808f 0x160207ac0470016 0x15c1b88553125e 0x1b3456282730f66) (w 0x3d607a896d0016 0x85410c85950f51 0x1ecc00586cd12da 0xdc2023c0f5008e)) (q (w 0x25b4023805704fe 0x1b340348ac50f66 0x2712005c96d0016 0x11e25983ff0a2e) (w 0x13c4328855911d1 0xf14012856d1016 0x2c3e440578016 0x3d614386e680d3))) (q (q (w 0x4e635c849d1269 0x23a20a7c00b15ad 0x74600584270a5e 0x298a026c0870099) (w 0x1aa2043c89300ee 0x63429041ef8326 0x9462568556842b 0x85610a8a7d0dd9)) (q (w 0x152213fc00b06cd 0x2c2a242d98016 0xcce00585468647 0x157a1a0c00b0a1d) (w 0x2c286435b8016 0xdae005856086cf 0xd8a1bfc00b0ac5 0x2c2f143638016))))) (q (q (q (q (w 0xece0058670875f 0x16b21dac00b0e4d 0x2c33943bb8016 0xf860058862879f) (w 0x15b21f6c00b0e9d 0x2c328441d8016 0x10c600585a68853 0x1cc2227c00b0ced)) (q (w 0x2c47444558016 0x1216005879e88d3 0x245a243c00b0cd9 0x2c3ec44898016) (w 0x125e00587848923 0x29ca24dc00b0945 0x2c24f449d8016 0x128e00587e6893f))) (q (q (w 0xd62204c00b0811 0x2c41a43598016 0xd5e00583568993 0x233a26cc00b109d) (w 0x2c1aa44e38016 0x139e0058a8486ab 0x5c2275c00b0b19 0x2c3da41718016)) (q (w 0xe16005838489e7 0x90227bc00b1219 0x2c20342418016 0x140600585aa880f) (w 0x16da193c00b064d 0x2c029450d8016 0x143e005899a80a7 0x165a1d1c00b0745)))) (q (q (q (w 0x2c22345118016 0x144e0058512888f 0x19aa28cc00b13cd 0x2c45c451b8016) (w 0x9e00580268a67 0x1aa02dc00b00b5 0x2c452406b8016 0xa8e00582a28a87)) (q (w 0x3fa06bc00b01ad 0x2c16f40ff8016 0xb7e33e8a508017 0x222a2cacf0d01) (w 0x151e04e80970f96 0x138a2a4c1210d69 0x27440bb454b84c6 0x1401d87a303fa))) (q (q (w 0xc3418181a90242 0x5de2a48547061e 0x10a420e880b0a45 0x1bfc3768a670ae2) (w 0x173c1e74523804a 0x144ba8a348a8f 0x1b8a2a4c09d0252 0x94265435386a6)) (q (w 0x202c53383248997 0x23c44b454d883a 0x15322acc5490f4e 0x17c01d8559004a) (w 0x148e3e885228a9b 0x17c0c3854d072e 0x17c0c385228a9b 0x157e1da86608a47))))))) (q (q (q (q (q (q (w 0x3dc3e7897d03fd 0x22fc47a83990012 0x1e9c2ac8123031a 0x17c2a685230146) (w 0xfb20ffc03b0a92 0x148e012848f11fa 0x15360af85491339 0x152400441ff83fe)) (q (w 0x15864f983328ab3 0x137c28586190de1 0xfb4300818100ca 0x22d402b456386a6) (w 0x13541dc84210ef2 0x12f409181810ac6 0x2bac45983328773 0x14bc19945638dbe))) (q (q (w 0x15a61da86530acb 0x15a22b6c3b50ca5 0x12f41dc870105de 0x2443d38353044a) (w 0x153409186e30302 0xd4c2b643b983fe 0x1294456456983fe 0x11a412d82630676)) (q (w 0x1184210864f0a32 0x158c16c8467075a 0xd4c34188b30ad2 0x1b8c0c080910f4e) (w 0x7fc2a682bd0246 0xf141f9425b8a7e 0x604032846306fa 0x158c233884c8ac7)))) (q (q (q (w 0xd4c12d83ed0c02 0x96e0ff854d0246 0x236c3b184df0c31 0x158e1a983ed0c02) (w 0x15a6230842d106d 0x1d8c34182630de1 0x236c271824b0ac6 0xd4c12d87010ad2)) (q (w 0x60404880650f4e 0x7fc2a681230dc6 0x1db434d40918772 0xb8c17782ed0e02) (w 0x7fc37183b90122 0xce428c40918ab2 0x23ac171823f066e 0x3cc38b87910532))) (q (q (w 0x2409181810dae 0x2462a685490122 0x9412dc4870dc5 0x277c12581ff06a7) (w 0xe3c36b43b98122 0xb3a1c7c0910a9a 0xcdc145838f0a8e 0x940d583b90672)) (q (w 0x25c3ce80f10492 0x2462a680910406 0x2a2a1c7c69309c5 0xe121dcc41d094a) (w 0x3a40b64547804a 0x1d6411c81c48a93 0x3ae075816c8a9b 0x10744058a6709e9))))) (q (q (q (q (w 0x15660fa84f9004a 0x176a2b1c23f0741 0x257c3604569876a 0x1294254456d8d5e) (w 0x10743a4872f0ada 0x29ac2a4856d8776 0x21541f480450762 0x24032837d07ca)) (q (w 0x21a4051832b066a 0xff411d87dd097a 0xfe42078a57040a 0x864283837907b6) (w 0x119c25143b18ab2 0x33c07184610d2a 0xdc42b6816d01a6 0xec4015870103e2))) (q (q (w 0xfa402283a511da 0xdf41f2837510aa 0x8fc032837907f2 0xcac19a88690012) (w 0x1f7425e80a30662 0x8141ed83fd0476 0x1564283840f14ae 0x1e1c333402b8432)) (q (w 0x257c0bc86ab01e2 0x3c43c386d681a7 0x38e21384570efe 0x1aac297848f06b5) (w 0x16843c4860701c6 0x152435f80d30b3e 0x153444c870114d6 0xcc4051802b0166)))) (q (q (q (w 0x8ec00483350656 0x21a4102837d00ca 0xf9452b83f907fa 0x141c1bc840f07b6) (w 0x11410c84f910aa 0x864282855907d2 0xd0426883668057 0x1b9457886d08167)) (q (w 0x38e30383ce81a7 0xf5c35241f19252 0x19403442198db6 0x3c4580865686b7) (w 0xf9617783628763 0x125a251c8c11179 0x93c55544d180e6 0x68c0fe81d48a0b))) (q (q (w 0xb2c0dd82c883ab 0x7f64ea81a88377 0xc22283c439085d 0xc1c36b4559804a) (w 0x15b637a83cf0c0e 0x92221dc43b085d 0x10222b8c09d0396 0x1a6c36b868705da)) (q (w 0x3c41aa45758dc6 0x220415981a88b03 0xace137826915b6 0x2a222c4c5430dfd) (w 0xe74450426184c2 0x1794264458d8f46 0x1e5422b87550c1a 0x22841be839d084e)))))) (q (q (q (q (q (w 0x16362c6818101e2 0x20ac1e087d11191 0x16561448185017a 0x165426a858d0dd1) (w 0xdf40af818101e2 0x12ec004824b03da 0xf9c1248247096a 0x21fc1f480450146)) (q (w 0xc7423384068b1b 0x2ad41f645958382 0x60407885948b2f 0x114051815f0eaa) (w 0x1656258837d07d2 0x19642dc813f0aad 0x1654004879d02c2 0x163443f84b10e02))) (q (q (w 0x145c05e80508b1b 0x7f4511895313be 0x7f6051858d0966 0xf9c45381e70f29) (w 0x28c0e480170f7a 0xdf40718a788393 0x38e1f480451142 0x57c0c0800701e2)) (q (w 0x21ca259c6f50146 0x11c1e483f50962 0x6240c1828900c6 0x1e740b0880f0cb2) (w 0x243ca83e713be 0x7f429f84b310fe 0x11e0e486f50146 0x1e74031c18b0cb1)))) (q (q (q (w 0x7f407186f483fb 0x240af818101e2 0x11c0e481fd10fe 0x73451a40478146) (w 0x1e840c040e38396 0x5ec21f81348393 0xe840d482390392 0x62c135803b03fa)) (q (w 0x38e023836d01c6 0x9140bdc1f50ab1 0x15b20fec047039b 0x1c41f3c9cd004a) (w 0x9140e081fd038a 0x1c601d80e3048e 0x6a454d8563066d 0x274023817d1132))) (q (q (w 0x2c144ad40e384e6 0x70413040e381c6 0x38c0d4809d11ea 0xdc2071c071068a) (w 0x5f419b81c5854e 0x70411f823d0352 0x1c4071809d0742 0x11c1d04071808e)) (q (w 0xa5c2c540e3813a 0x25c04e87a1066e 0x3c40f8417d847e 0x119c283800901c2) (w 0xad437a87a10aa6 0xabc15b82a9004a 0x1a9c247866283fb 0x26f40fe84ca84c3))))) (q (q (q (q (w 0x7040d4817d0672 0x25e04e809701c6 0x38e34a87550011 0x92c24382610dd1) (w 0x9419c834b0caa 0x91c125825a82fb 0xce40be81a90382 0x3d4374417d804a)) (q (w 0x72c071851881eb 0x121c125824713be 0x1b720fec0250dc6 0x1c6c2e78333059a) (w 0xddc43e84bd079e 0xc7c15d852d0a72 0x243aa8297019e 0x940e480e301e2))) (q (q (w 0x1b5a067c1cb0356 0xa2c1e785cf059e 0x1e740b0833701e2 0x940d580cf0406) (w 0x1d5408a8008819f 0x27344dc840681c7 0x80c01286f501c6 0xf1455c40e38492)) (q (w 0x5240ac8305148a 0x7261f087ab0302 0x1bd40e480f101c5 0x2542067c0cf004a) (w 0x7f406781a913aa 0x1c404b804702fa 0x1d640fa8308819f 0x38e01280470492)))) (q (q (q (w 0x1bb41c2855d0851 0x5f601286f5084e 0x7d419b82970011 0x5f60e587a102fa) (w 0x6240a08adb0511 0x7264ef8659062a 0x7f645886cf11c1 0x83c21b83a70e59)) (q (w 0x7c41b5837f08ae 0x181c1bd83d1084e 0x14dc1f08789079e 0xb8c0ef85530a5a) (w 0xa7437184870a32 0x3c423381f083bf 0x5f619c817c84b7 0x77c1bb84db106d))) (q (q (w 0x3c40e4825b02fa 0x23140d480e31466 0x33c02380250dea 0x11c08d809700e2) (w 0x157c40c40478d9a 0xd0c05a83b8812f 0x189404b84fb10ae 0xee205ac4a507c2)) (q (w 0x4b42da40cf89f6 0x46e187876c81c7 0x1342096c24b092d 0xec197417d84b2) (w 0x77e06c84328393 0x21042a982d51325 0xa4c3a383f884b3 0x1141ad840084b7))))))))) (q (q (q (q (q (q (q (q (w 0x98635f80f107d2 0x36422c87c30011 0x1b342c486e28527 0x1141ff8249082e) (w 0xb54171803b07d2 0x12414981c90112 0x14aa149c2610526 0xa2c1e7864d116a)) (q (w 0xfa4022899305b6 0x12fc02942a98842 0x155438086ff0dfa 0xe5a16dc1ab1106) (w 0x11415482db04b2 0x105421e845907d2 0xa4c1ff8745082e 0x1f0c00481c90112))) (q (q (w 0x36421980d908b2 0x72622e81de8113 0x2bc434440898112 0x59c54642598cfe) (w 0xa4e4cb80bf0136 0x75c04d81671299 0x75a149c9390526 0x4742d241d7932e)) (q (w 0x70450c83970352 0x1f4c00e81d7011e 0x7409788510526 0x36411180891272) (w 0x116422e88bb06f2 0xf34130411d83be 0x116422e88bb06f2 0x11427341d783be)))) (q (q (q (w 0x15542a2426187d2 0x4fc0c882cd097a 0x63c363889304b2 0x188c034807304c2) (w 0x1b341dd83cf0baa 0x75c001808f025e 0x114111811d1326 0x22406c80f107d2)) (q (w 0x22635f81df08b2 0x1b0c35c835d0a85 0x3640958432823b 0x1134219413f8112) (w 0x15a428041d781b2 0x1b320efc3e9008a 0x153c28b8409130e 0x88e20b86871202))) (q (q (w 0x1464298825d13f9 0x10242798469071e 0x1b5c34d82ed116a 0x2444c542598e02) (w 0x105c343822304b2 0x1bfc12d83ff087a 0xb41e4804903be 0x116422e89490eea)) (q (w 0xbb40eb86f50252 0x11436b86e30d36 0x22406c842107d2 0x120a09fc3c1027e) (w 0x1141f686170fa2 0xf04210818707d2 0x10ca09fc089027e 0x364044813f0232))))) (q (q (q (q (w 0x7240bf840081b3 0x1cfa044c08901b2 0x292a06cc45b08e2 0x21c4b8413f84f2) (w 0x13d2043c4890776 0x92c0fa8675152a 0xb340d582470492 0x189404886f50202)) (q (w 0x205c1e783e10b9e 0x62c34d803b0dae 0x1bfc1f480450146 0x9433a40a380be) (w 0x137c37f81cd0496 0x726051818d00be 0x12f437e807507e1 0x142c1d186010b9e))) (q (q (w 0x1bb434383ed079e 0x7fc37a8101004a 0xec36b86ff09be 0x28c0c6818b0d36) (w 0x1d602f81c900ca 0x1bf437f87d10169 0x27b4400807104e6 0x61c35682e303fe)) (q (w 0x1a6c17382f10fee 0x1d401d86d70316 0x28e1128779008a 0x19d41a082c30c3d) (w 0x1bfc40b84df0496 0xd141c187a906e2 0x1bd40d486fd116a 0xb8c0ff89ed00e2)))) (q (q (q (w 0x1d401d86d7031a 0x1152038c0a307d2 0x1bb41c180250cb6 0x7d440b83b88147) (w 0xfa43c7804513ba 0x9ac47a86fd0146 0x1fdc51381ff0dea 0xec36b807100ea)) (q (w 0x1c6c2978a28808b 0x2c6c44e8701079e 0x17c37f80450dae 0x754171803b0dfa) (w 0x25a038c03b06de 0xdc419c83490fa2 0x1bfc02286d71636 0x1d6038803b00be))) (q (q (w 0x28fc04bc52d09ed 0xc94067803913fa 0x1fa41b387010986 0x18f414e86fd102e) (w 0x1bfc1f08625076a 0x92c135836d0352 0x89403889ed00ea 0x17c36b80451636)) (q (w 0xec421840398076 0x64c0c8848109be 0xd0c10686ad0cea 0x16cc0dd828d0342) (w 0x1afc11283d30bd6 0x2c6c1e785cf094e 0x1c637f803b0dae 0x40c14681550fdd)))))) (q (q (q (q (q (w 0xb34164895d020e 0x90c12281ab00ca 0x1c427a81f50412 0x119c1d68437099a) (w 0x15bc143884d0666 0xfb42c786bf0a5e 0x18941e785cf0e36 0xec36b8b1b07c2)) (q (w 0x1c61b882e30dfe 0x1a6c03280fb00d1 0x1c0418c83171002 0x1b5c58d837100e2) (w 0x1c02038c6bf0076 0xce44ad8287118a 0x1b5c0228b1b00e2 0x205c01c86ff0076))) (q (q (w 0xdf425b407180be 0xbc03684230b2e 0x1bd408585ed08a2 0x100c1d5840d11f6) (w 0x19d434384df097a 0x1c4125827106ce 0xfb41da858f0c7a 0x1afc01d86d71636)) (q (w 0x205c01c86ff008a 0x99c49d402f80be 0xc0c51b81308073 0xb142714045834e) (w 0x14741ed847480db 0x2c02021c0430ede 0x236c038c8850112 0x1072051c91300eb)))) (q (q (q (w 0x70c0d440b58e5e 0x5544ae4045808a 0xc14370407b80f6 0x25742ce827e82ab) (w 0x22e04581808377 0x1a7a0e1c1950d2d 0x10b407341c9832a 0xef4221851881cf)) (q (w 0x73622283b50bb6 0x75e3788aad0a85 0x77e1dd808106ad 0x1bfc1af878d0a85) (w 0xa8c0c28ad283ff 0x8941af81cd0886 0x8dc01a895c8413 0x82408e8a991542))) (q (q (w 0x31415088f7128a 0x1dc42c7865f059a 0xfb40e6864f0b9e 0x89445583cf083a) (w 0xd7c22187070db6 0x3c457c86f48413 0x163c36d806908a2 0xa842c1420d87da)) (q (w 0x1e416682c91532 0x934127820d0456 0xf3c0e6864f0b9e 0xd7c22187070db6) (w 0x2b040ba42098412 0xe9c191417582f2 0x1b32106c4c50952 0x229c0c040918122))))) (q (q (q (q (w 0xfcc058827e8447 0x10742ff83c50016 0x2e01283bb0bca 0x2c601280b50955) (w 0xeea05ac02507d9 0x25544114247804a 0x1c423b839684b3 0x97631884ce84b7)) (q (w 0x9422a82c708ad 0x9ae01283e084c3 0x124213cc0250769 0x27c411b429385da) (w 0xeec28c85910672 0x9421842a9804a 0x8d601282348587 0x8da119c0250465))) (q (q (w 0x9413f4237804a 0x5e6012817884ff 0xb2a163c02512b9 0x9416642cb804a) (w 0xb6e0128362859b 0xb3a164c0250591 0x9403442cf804a 0xb9e012871880d3)) (q (w 0x2132178c02510a5 0x941d94305804a 0xc5601283ce8613 0x10a218fc0250839) (w 0x942b9432f804a 0xd6e012844e8687 0x257a17bc02505ed 0x943f24363804a)))) (q (q (q (w 0xdbe012845486db 0x29b21bfc02508d1 0x943314385804a 0xe8e0128484871f) (w 0x12221d5c025090d 0x9426443b1804a 0xed601284d88767 0x1c4a1ddc02509c5)) (q (w 0x941b243c9804a 0xf3e012856e86cb 0x13ca0b8c02502e1 0x9412043d1804a) (w 0xf4e01285f88483 0x14a193c025064d 0x942874053804a 0xfb6012844687c3))) (q (q (w 0x14621f8c0250a25 0x9432e43f5804a 0x9e012802687f3 0x150a035c02500d5) (w 0x941514407804a 0x10360128a708547 0x3fa06bc02501ad 0x940a740ff804a)) (q (w 0x74601281d0829f 0xa1a16fc02505bd 0x9408e4287804a 0x21e0128086823b) (w 0x33a1f2c02507c9 0x942cb40cf804a 0x7c601281f0882b 0x3d21dcc0250771))))))) (q (q (q (q (q (q (w 0x9403640f5804a 0x1ee012807a80db 0x152a0aac02502a9 0x940dd441d804a) (w 0x75e01281d68377 0x7fa0efc02503bd 0x9410441ff804a 0x9601281748413)) (q (w 0x217a0bac3070de9 0x270a183c071123a 0x1f72214ca0d0606 0x1052216c9d313d2) (w 0x1d5c02944318216 0x224c1b78688886f 0x10fe14782ce887b 0x5e2221c10b0585))) (q (q (w 0x82c0fd444581e2 0x7ee1e28a1d09e2 0x82e12a80770465 0x111e4db872f063d) (w 0x160a227c357048d 0xeac1dd833d05f2 0xbe613c85db05ee 0x38222ac24b04fd)) (q (w 0x236c44044578a0e 0x15dc3ee44598e12 0x644354445b89aa 0x106e20d86cc88d3) (w 0x682238c5d5059d 0x11c412344759542 0x15fc2fa44718eae 0x20f406c80708907)))) (q (q (q (w 0x92c28e877a81b3 0x121e04a86cc890b 0x1b32191c52f0645 0x9d4366446b88d6) (w 0x122617682cc84eb 0x1042248c257089d 0xe7600187d7073a 0x94202fc05f0d99)) (q (w 0xb3422f82e306fa 0xb0a128c0f10112 0x3c1b7415382a6 0xdc1e8400d801a) (w 0x42c1674037806a 0x12ce13486cc8823 0x1bca25bc4b90d99 0xb1a25cc6c502e2))) (q (q (w 0x2bd456d44bf806e 0x251c36644c59196 0x133612583ba8993 0x7521fcc14d07f1) (w 0x109c02b41d584d2 0x134612a823484d3 0x14226cc5ed15e5 0x284422844e3831e)) (q (w 0x10162c3840489cf 0xb22122c2450d99 0x2a642c144f18516 0x964003812e89e7) (w 0x2541ce883d01b2 0x6f401a823681b3 0xe76040849084b3 0x5e227bc8f10d99))))) (q (q (q (q (w 0x2a5c3664179820e 0xf0407f80828a03 0x8945118401005a 0x1b32041c06507d2) (w 0x24541ff42498492 0x143e0c786b28a17 0x1b320f9c1f30d5d 0x163c163408d811a)) (q (w 0x15ec4a282f88a27 0x176c17b80791542 0xacc3ef42f984f2 0x544367885915b6) (w 0x9fa0a8c4d51546 0x5e212fc2eb04be 0xc0c14a417980fe 0x236c4fb8460852b))) (q (q (w 0x111a22cc70908b2 0x11cc4704519897a 0xbe01786cc88e7 0x3da298c3dd02d9) (w 0x11fa07bc07108de 0x217c21c89150086 0x2532021c0710f9a 0x842200c401129e)) (q (w 0xe2a04ac417012a 0x42c08381030906 0xb3c03e83108423 0xc4618a85cf00d2) (w 0x1bca17ac2f50599 0x1b3221cc6ef161e 0x6fc366427184e2 0x73e11281ce837f)))) (q (q (q (w 0x1b320e3c1c70d99 0x72c36640a18142 0x27604e86cc8397 0x1b32054c2250151) (w 0x9bc36642438486 0x9ce13986cc84df 0xa12102c2250409 0x80c3664285844a)) (q (w 0x8fe11f86cc8407 0x1b3211ec23d0d99 0x8ec366409b8136 0x7060e086cc8477) (w 0x1b32136c26d0d99 0x8e4366426784ce 0x99613286cc8473 0x74a23fc7bf0d99))) (q (q (w 0x203436641d3844a 0x150e11288d68907 0x1b322a2c2251041 0x8944c5454b9142) (w 0x157611289968aab 0x1b322afc9570d99 0x18cc36645638fd6 0x15b645486cc8ad3)) (q (w 0x1b322b7c9ed0d99 0x282436645738f4e 0x15ee11289028aef 0x1b322bfc9df0d99) (w 0x15e436645898f7a 0x162e3b586cc8af3 0x1b322c6ca9b0d99 0x89444645959592)))))) (q (q (q (q (q (w 0x166649986cc8b2f 0x1b320b5c22502d5 0x1e74366459d9296 0x169e11287328b43) (w 0x1b322d5c8c50d99 0x23b436645ad9136 0x16de3c386cc8b67 0x1b322dcc225156d)) (q (w 0x2b6436645bb962e 0x16fe52a86cc8b7b 0xf4a281c5030d99 0x1b2436643d3844a) (w 0x168e2d186cc8b87 0x1b321f6c22507d9 0x89407641e583ca 0x4f609e86cc81db))) (q (q (w 0x1b32151c2250545 0x79c366408f811e 0x13602686cc83cf 0x1b3216fc22505bd) (w 0x21fc36642b38566 0x7560ea86cc8ba3 0x1b322a6c54d0d99 0x5dc36645718ae2)) (q (w 0xe601c86cc82ef 0x18fa216c42d0d99 0x7ac3664225844a 0x25604a86cc83d7) (w 0x1b32041c0830d99 0x100436640d981b2 0x174e17783f48803 0x252058c1b50161)))) (q (q (q (w 0x105c573409584ea 0x137446f887684eb 0xd9e12b836689bb 0x105223dc47b1595) (w 0xcec4fe441586fa 0x177625287028bb3 0x2ce27d833d0165 0x1dc20584ed07dd)) (q (w 0x1c2105c20b0a36 0xe4c1bd440b88ee 0x11562ed84548727 0xf0a269c8c709a5) (w 0x12fa276c1f7049a 0x19e123874900ce 0x161454c828f0611 0x160c3188a9d0372))) (q (q (w 0xcec19e888b0342 0x188c13c85db05b6 0x11b437a41b9862a 0x1934293852d0b4a) (w 0xcec28244bf862a 0x9e42ed82db0776 0x2aaa16dc3150c46 0x12cc46c42eb85d6)) (q (w 0xdf425689108a0b 0x12b648a850b07fa 0x3da12ec88b04b9 0x288a03ac07506ea) (w 0x23fc1bd40f79406 0xdea285c47311b6 0x49623988db024a 0xd520d9c4030365))))) (q (q (q (q (w 0xa94059447384aa 0xffc02583928167 0x24441fe43938e8a 0x19406d8a148a37) (w 0x91c203835505c6 0x91a06dc2570242 0x109c197412186aa 0x1a1c03b8472865f)) (q (w 0x1c1c067870488e7 0x1bf440b83b88bc7 0x1b6c1f8867e8bcf 0xc2c29543f18da2) (w 0x17a608180c5018e 0x114416780650a01 0x14062ea87490216 0x5e00b80a100c1))) (q (q (w 0x19404682c70271 0x4c2030c2470e92 0x1b8a046c30d037e 0x289429240a187ea) (w 0x129438241398616 0x6ee17781ba837f 0x1ae2292c0cf0db1 0xfc22f5c6b70c9e)) (q (w 0x7721f8c0690216 0x77654c82110c56 0x19440c8481058d 0xf041e384010bb2) (w 0x1bfc2f3832503ea 0x1d2435f802f0dc6 0xc7c40582790cc2 0x1bfc01786e304be)))) (q (q (q (w 0xc9636b82470bca 0x5e407f88b503f5 0x5e63768a6700f6 0xc7c3a4880b064a) (w 0xc9635f86d7048e 0x92c3ee84bd0ac9 0x754380878d0c9e 0x194c01786e30dae)) (q (w 0x3c4a141d584f2 0x12bc12080690c5e 0x12fc15f82c1153a 0x6e417182ed0d36) (w 0x75429f88b500ce 0x1b8c2f2872f093a 0xbc3438247063e 0x142436b86bf0dfa))) (q (q (w 0x1afa007c325012a 0x1d2440586d702f2 0x3e0078247063e 0xdcc24684fd079d) (w 0x109421582910b8e 0xbdc1bf8527041a 0x91c2f282bd0a5e 0xc7c39782790ca6)) (q (w 0x22d437e83150c9a 0x3c380803b0dc6 0x1fc1c383a282f3 0x1bb407f807b03f6) (w 0x1afc37e88b514ce 0x91c18f87491016 0xdf4006808280f7 0x6ac078836f00d2)))))))) (q (q (q (q (q (q (q (w 0x26d4181813105ba 0x2bc24385950352 0x121c2ca407f811a 0xde420785048107) (w 0x142c20787fe815f 0x23426481a90606 0x28e207fc7970136 0x6e6046806f047e)) (q (w 0x75628d870f07fd 0x146457641fb894a 0xb8419b81ab047a 0x1a416380f10292) (w 0x8f603282470e92 0x10741d581db0bb1 0x179c18f872f04c6 0x19c01d86e30dfe))) (q (q (w 0x22033c6fd116a 0x6a207fc02301fe 0x3fc14a8125015e 0x12cc0d440af811a) (w 0x1e5c23f8a4d01ff 0x6e411e42418012 0x1ab4120800701ee 0x11b4213828b116e)) (q (w 0x1a1c03380af0dea 0xc5430b864d00fe 0x8c35f86fd016a 0x3e0078179011a) (w 0x11603780450f2d 0x15ca007c00f00f5 0x3dc010801f0ac6 0x2443bb808f0a96)))) (q (q (q (w 0x109c1304021801e 0x1bf4376838308da 0xc54303864d0dae 0x3c04886f50042) (w 0x45c4e681f08043 0x1bd43d1857301e2 0x60200bc091002e 0xdfa033c127013a)) (q (w 0x109c1ad84a90a82 0xe0c18f84a50e5e 0x1c0437686f50dfa 0x3c048801700f7) (w 0x6e411140178042 0x1f2c2bb407f8406 0xcdc19c8352811f 0x16842bf80290496))) (q (q (w 0x5dc00440af8076 0x8403f80af00ce 0x15e2033c00f002e 0x2203fc0910046) (w 0xeec1258245013a 0xec048807f02aa 0xb8c0af81610292 0x5840af808f008a)) (q (w 0x3c00b802100ce 0x5e06786c0801f 0xa5c15d80e70a71 0x44c07282e30672) (w 0xecc13f83ab0352 0x80c037824b04de 0xa6a010c2790bb6 0x1b12022c8cd038a))))) (q (q (q (q (w 0x1ff42a340678bd6 0x149436d407f8d76 0x5e00b86c2811f 0x27636e82870db5) (w 0x1a02057c53315a9 0x39e37286df0bde 0x3de36f85230d4d 0x44e13682671369)) (q (w 0x170c12181c70e49 0x123c1c741138226 0x5e6213843082ef 0x12ea0e2c6f50dae) (w 0x7141be8167047e 0x5ec00783970d7e 0x3d43c583f4838f 0xce40f2809d12b6))) (q (q (w 0x3d600781c7066e 0x182c05a41c78662 0xdf40e285ea8447 0x1441c983770e76) (w 0xa6c23f809b0496 0x8f600783970012 0x1b8c37f878d0839 0xa5c0d480830d0e)) (q (w 0x16f438081e5047a 0xbc0e380f5001e 0x17943c6827e847b 0x1e341644241848e) (w 0x91c2ea828b0dae 0x3d400784e90356 0x9b417f4261805e 0x7042af829b0492)))) (q (q (q (w 0x3c11e8261034a 0x59a07ac1c701ea 0x7061cc8993047e 0x59e55984b102cd) (w 0x14740b3823f13f1 0x66a0e3c06f0fba 0xf341ee83d90a92 0x8e425a851707fa)) (q (w 0xac19581c70476 0x6a404a802f0406 0x17443cb806f027a 0x1b4a04ac00f01ea) (w 0x174c371413d82e2 0x194c2b0423d8dae 0x1e5c03782790042 0xbbc297800f0b5a))) (q (q (w 0x1c0401780f50dc6 0x53407b40218dae 0x148a130c6b90d4e 0x1b4c352814d829a) (w 0x53435942678d6e 0x1b7a0a6c6c50de6 0x194a0b8c6b902e2 0x5c4177856504f2)) (q (w 0x9b409e86b684db 0x21f425e84b90dea 0xac25180210dea 0x25401780f5001e) (w 0x25619c823c8043 0x3c2dd895b0e02 0x109c24783f8847b 0x123c1a1426d8d4e)))))) (q (q (q (q (q (w 0x1ae41ae87f30d46 0x3d411e833684df 0x4fc1bd423d8042 0xbfc22583bf122a) (w 0x6440ca8145092a 0x6a429d83210286 0x9141b880df01a2 0x9cc022895b0b1a)) (q (w 0x8400780f50b76 0x11fc4b9804281bf 0x10e00785ad017e 0x1184053870b00b1) (w 0xc0400380d10992 0xa6c56681a90ad2 0x1e0a02cc00f0b76 0x10b4032899901e2))) (q (q (w 0x1b5c17784cd048a 0x2a053c7010dc6 0x19ec1f083050c6a 0xd7436287f30d76) (w 0x2423580a70d72 0xa2c02c81a7052e 0x37c02185ad0652 0x3d411e800f0042)) (q (w 0xb240d582428017 0x91c32785d50496 0x984133814d05de 0x37c14580430016) (w 0x2e07a8021047a 0x1b8c36b82ef09cd 0x90c03281ab0dea 0x16ec0d485690992)))) (q (q (q (w 0x2ac2021c701001e 0x42c16785cd0fea 0xa5c2d181ab0dae 0x1c0437a828b0086) (w 0x42c13640438d7e 0x115412240598da2 0x1e0c16580650b96 0x9ba053c10b05de)) (q (w 0x4fe35c86a3067e 0x35a053c0a70279 0x12e40b880a70fe6 0x37c00586f50086) (w 0x8407a823d0516 0x8624783b48017 0x1b5a021c3350015 0x1bd416180a78216))) (q (q (w 0x167c3d58a7681af 0x1bd43e886d70bda 0x1afc221813c81bf 0x35406e846481eb) (w 0x5742de80088287 0x84356414582b6 0xe5c37a81450043 0x10c0058149001e)) (q (w 0x1ab42b580f6828b 0x914125802f1482 0xb1c37a80650b5a 0x2c0a4800f09b2) (w 0x2d430b858f0086 0x16b4521414d828a 0x1aec57786f50a46 0x51405a8617029a))))) (q (q (q (q (w 0x5160058149001e 0x248402f80df027d 0x16f40a4856d1482 0x2c0218145001e) (w 0x37e06f86be80bf 0x16f402f80bf1482 0x10c0a2800b0292 0x2e4461405f801e)) (q (w 0x3dc1778304817f 0x11842588467017e 0x91412181490286 0x15b406e815b01aa) (w 0x3d437a40bf801e 0x56c17f8267017e 0x524122856d0e02 0x17c0a280430016))) (q (q (w 0x1bcc29186b2817f 0x37613380f70c9e 0x19438081bb0279 0x16b412486f502aa) (w 0x56c0ae80090396 0x92c139806701ba 0x3c0a2805f017e 0x2e021800b0292)) (q (w 0x166405d8b130835 0x10e007800b02e6 0x1c6c53c85650df5 0x9fc2ed85df0c06) (w 0xb8c01581c70496 0x16fc2d980f10742 0x12f409d837d003e 0x218425a84f7136a)))) (q (q (q (w 0x5cc38b806f0406 0x7e007800b0086 0x1fcc28b851506c9 0x3c417183af096a) (w 0x1c0412585b70b7e 0x1624121850300ca 0x10c0b98717003e 0xdc2005c00f0016)) (q (w 0x504056401f8626 0x155c15c850701c2 0xc72021c2970aa2 0xc6c15880ad08ae) (w 0x7c14b81670086 0x1bc2d581a90656 0x10e007800b0382 0xaec0708537085d))) (q (q (w 0x135c193405f852e 0x39402f406780d2 0x19c07886570636 0x8fc24384b5097a) (w 0x7c0e0804300ca 0x3c2d581a90656 0x1e5c0bd800b00de 0x119c11181328087)) (q (w 0x64427140678dea 0x17e074805f015a 0xff421d85310799 0x14405680bd01c2) (w 0x3a402f83130636 0x2ba028c32b052e 0x4cc23385530a5a 0x9e406b860b0cc2))))))) (q (q (w 0x17e3e886f5016a 0xb8c18983bb00b1 0x16ac0d486bf00be 0x80c02886f500de) (w 0x1bc2d581a90f2e 0x8e425d837d0496 0x10c11d800b00ea 0x4f2021c17b001e)) (w 0x1bd41be807f02f2 0x72c2e885ad0976 0xcd402181f5001e 0x87)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1992482575180009390086),(5,16644292654),(6,6912335879),(7,1884206),(10,1121515067826962569),(11,1080990365009657886),(15,1121502422705283248),(16,10469695514),(17,136903090692231),(18,1824115082402193430),(19,35737282273297),(20,136901480046743),(21,1941675),(23,1581102),(27,6576889867),(28,1062944630352519214),(29,1581239),(33,1080963977603956782),(34,869294795654561938),(35,1040449173210783790),(37,936862535705043083),(38,61057026490673648194641966),(39,79169199677487),(41,15435890726),(43,6577340495),(45,79169199734831),(48,594269253126139250411691163674),(49,7896075758342000271499),(51,14564376646),(52,2080555022),(53,13825179674),(54,292764215570391063),(55,11611234350),(56,127008090284239),(61,136354878636238),(63,1080977170870124574),(65,113811064496174),(67,69520835506133846121111594),(68,14161666199),(69,716157013214765191),(70,136901479964718),(71,1080990366620368938),(72,14429708334),(74,105565801332857),(75,911199131667600883336635883628),(77,113809051181102),(78,1117024661197520950),(80,12885393464),(81,1121528813870309583),(82,113813212414094),(83,100061396852759),(84,7600707155339020124207),(85,1657456619905613871),(86,963870386419859607),(88,468430992672481327),(89,911160140858051884759569080368),(90,428),(103,7584145450),(105,108207347222574408523055151),(108,571993285550493832629672091694),(109,6752224484140136276015),(111,963870386419892250),(113,118211393020039),(115,6774894322304493104983017079177230),(117,66498779238556251163148428),(118,8523364149785366167599),(119,1288059732078313497),(121,118209849516179),(126,932356183070220359),(127,1085466478122434606),(136,126458401448087),(137,824257149509181486),(141,1121523864993980569),(142,74962256118053584033407006),(144,6752183906659150979086),(146,9187564034428744687763),(150,797193762584780814),(152,136901547188390),(155,136903627759817),(156,13651707633708707758134),(158,927841584635363359),(163,75263749811297729922900116),(167,43433863667738),(168,75264524642103369622093968),(169,2080555027),(171,1106930760056754487302),(181,1035946124077326383),(183,594281647309348241084620341390),(185,127005875298350),(186,1540348730506149943),(187,8120664093),(190,4169428061659701960721),(208,222104838832168),(215,31131758528153741401669642),(216,13208413748962376736809),(217,932323193627697223),(220,1121496924005982254),(223,136354877866083),(225,927847635841826840),(226,117659958558751),(228,1080970023172702232),(229,127004801294382),(230,74962256118053577792389167),(231,819747502366441519),(232,8120975447),(233,1035920284480225327),(234,108207753123015370616922210),(235,614090802635648843658031538223),(236,8855148803294063091727),(237,1612345298024603689),(238,487304290122605574296286467690242938953738),(239,355820107911782431),(242,127005002899502),(243,1040432129304059950),(245,833264898251276334),(247,927847635841826844),(248,5906292758),(249,1035907635733561368),(253,13208954238649337233511),(254,1121528813870301390),(255,1117024661197561903),(258,94569476735023),(260,614090802672497257325397401631),(261,911224825362320074575377195025),(262,113652235457531251960594505),(264,23576710133417695275835402),(266,113262650056719),(267,9187564043225038979215),(268,96722920826066613012185135),(271,1121528813870252205),(274,131951059410991),(278,208917679185980),(280,11142342363015744405542),(281,1360113478899417102),(282,1360113478899384334),(283,1360112928808026126),(288,1116998272918495280),(289,96768433111086),(290,96768432914478),(291,432),(292,93469629595694),(296,59489240974911546821687636308655530022),(297,13577348635934796931113),(300,50184320121860138040179832348880232454),(301,1080990918592028825),(302,33853797224871844670578728),(303,1441214007528054825),(306,106114751766574),(308,6577381455),(309,416),(312,106114751537198),(314,1085481322938622097),(316,413),(319,175926222979120),(320,1121528812259319953),(322,7084346956007787855919),(323,8121098300),(329,11806208971389616201745),(330,1121514516997644435),(337,1080943079768653871),(340,53802880862790466075410446),(345,9187564043225642967086),(353,2080587798),(355,157232243359758),(356,1396146674501828646),(358,1396146674501730326),(359,1396146124410372118),(361,1035934026898915352),(364,1693419988130136120),(365,2434166482140456085735161138085926),(367,91280983579209279060885518),(371,4362469405),(373,487304290122605574295806784790333489512486),(376,175926222979101),(378,11437526291493953937430),(379,175929981149237),(380,36572404331758340901298182),(382,199019188772943),(384,6936795525814429106327),(386,8120893496),(387,1040449725315334290),(388,30790016974870),(389,126456051818550),(392,16624464207320856609939478),(394,420),(399,424),(401,206716307046488),(406,968383331963191431),(407,6174728271),(409,1693419988130267192),(416,1657386792527724592),(423,66498041350774506225090708),(424,87420973490319),(426,130872972157190267312922638),(427,15975173128199684218894),(428,463901001343385614),(433,157232243384334),(435,13577312604388730609711),(436,13651626560119993008178),(437,208914994790460),(438,616564265231091863081573466134),(439,6912786470),(447,7785431122),(450,6125438744705404038538038238920710),(454,30830486416546749686562822),(455,8120926268),(457,8523350638984000815243),(458,13651707586423332159504),(462,508950192964624415),(464,1040449175492542598),(465,43435675926542),(469,4362567728),(471,2398328957551734079502),(472,26391433527334),(475,16711819465),(476,7248601130),(477,4362534960),(478,1441214007528095791),(481,11142297321521979711530),(484,7084369465208757256223),(485,59485386977857125768418501220448157702),(487,8121057372),(488,6577274922),(489,11142482000994619482150),(491,1441214007527989277),(495,8855432564711244300430),(496,7785300018),(498,1441218405574606903),(499,136353804632216),(502,1080943079768686639),(503,1504246261309063182),(504,594269254011587443161366257678),(505,1504245711217672206),(506,4362567736),(509,936862535504150543),(514,34155253821952659124469766),(515,62126769504303),(516,35737886384145),(517,1121523315238363289),(518,1288055334031802385),(520,11437373169107428753439),(521,132505044328590),(522,109407246106646),(524,1121528812594897041),(527,8486466158589753491595),(529,3210107309380807507974),(532,9187523502031762809013),(538,28110587807869520008265734),(539,126456051859503),(540,13651707633710318338098),(542,8486322008208110379024),(543,1396146123604934675),(544,9187559539076595622088),(546,157240296464398),(547,6980165670),(548,136903359135890),(551,292760367212519438),(552,1288077325875011598),(553,8486470661086043586694),(556,75264524642103917632946326),(557,1121528813870055600),(564,927847636378697756),(568,8486321959278500765718),(569,130872972157233700102742063),(570,15717769847113483886411791),(573,1121530461325533337),(574,1080970023978008600),(575,113811265773614),(577,103915459821614),(578,8707800057076181770287),(579,113809185431598),(580,11437274089914821189654),(584,508942495175139342),(585,1810633),(586,1810588),(587,463901001410535438),(588,12886179901),(589,43433863667734),(591,463918595677020207),(592,208915330375772),(598,108207753141029769126404134),(601,132503030833198),(603,1121523314097201198),(610,616566985868110800645122334872),(611,977399328853729337),(612,1085462629361762350),(613,16644276284),(616,11142126180337421787150),(617,36271907132028932963270696),(622,1121523315171246249),(623,131955220938833),(629,96723215973965195295293487),(630,11142297327020007612461),(632,1396214294534086694),(633,16624648679265192862998538),(640,1072109273029487190215083016223),(643,14564376787),(645,9187564034428744695989),(646,13577884589029197217822),(647,1116976829959176220),(648,11806997156850951454767),(649,235847324745742),(653,1085495067505451150),(656,113260301246479),(660,199018517487658),(665,208914994831452),(673,1044962119358152751),(674,8486326530504804843567),(678,1121528813869948974),(682,1040440377788645423),(684,16107814954),(686,8523364149785365889071),(691,127004734316679),(694,792727003308638254),(695,106115221528622),(696,1040424983082360878),(697,932332544376094766),(698,864791194214989871),(701,9187564044321865908271),(702,8486466158039661658246),(704,130872971774374953070288910),(705,213308745809960),(706,222652312666118),(707,224851335921670),(708,1040432130646196270),(709,127558852468782),(711,3514655),(712,3547439),(713,1085481322938507406),(715,1080963428250681391),(717,569514684835354546158457708586),(718,932356186828791854),(722,1121530462063755417),(723,1121528813870039087),(724,216057524879400),(727,2957639),(728,3186983),(730,118211392749703),(732,97318255804463),(738,3186995),(743,3449143),(746,3547447),(747,10469236763),(750,131956831289443),(753,1117024664419237930),(754,3547457),(755,16108011562),(756,13651626542517002100755),(760,8855301933380122673182),(768,3514703),(772,9187559539074112233639),(773,3514711),(779,3514715),(781,9150670554527931392200),(784,75264635363109005356892328),(785,3449191),(786,3416427),(795,9187518998432672325779),(797,9150670554527931400392),(800,72845455256518530608226440),(801,3481969),(804,74960522092585459421347999),(806,3449203),(807,66524816007216),(811,963870386419859479),(812,963870386017198219),(818,932328145524179079),(823,9187514495932623872204),(840,64684246680382504472526987),(842,1116998272919207993),(874,69519064483545852848431127),(902,15053083657681976754216),(904,13208413754460270420015),(907,1499200),(911,932345738851205255),(913,1711429986982305821),(914,100617327558790),(917,136905372786857),(919,3481959),(926,1035913683047817277),(927,977397681265098894),(932,3547423),(934,1441214007528063023),(937,114363101986887),(938,87421443268750),(939,126456051392551),(940,136905372786854),(941,968374535870169230),(946,14832722058),(947,10670506000),(952,3481903),(954,716152614698401870),(955,113810124955694),(957,1080969473349263407),(966,136352328237113),(977,10671579270),(983,702609926220464154),(994,932332544376094855),(1000,1278045),(1002,968387730009702535),(1006,132506721845420),(1009,1116998273120706712),(1015,1918659564040838266886),(1016,1918673076490464280582),(1021,203417771982898),(1025,87421510336535),(1026,13208332681418425950255),(1027,11806461178466844139537),(1029,3481963),(1033,131955220652110),(1035,1966189),(1036,208914793332796),(1039,202317723467824),(1044,121510599155912),(1048,168229104672791),(1052,1121496924475957398),(1053,126456722907200),(1055,136903694680169),(1057,136904768463029),(1059,119310837670039),(1060,6715263390866586460175),(1064,114363102494918),(1067,199019188731978),(1068,1121528813870252208),(1070,86447346507248549999345784),(1071,1040449725517127830),(1072,132506654793897),(1077,8486475169637500305608),(1078,12766074727402136289358),(1079,8486466158589753508040),(1084,136904701305001),(1092,13651626560120932646962),(1097,8486322008206566809616),(1107,100615985488010),(1109,8855473083357954695207),(1111,203421664575586),(1112,9187564043225508987080),(1113,136353267228750),(1114,1884259),(1125,1121530463808970936),(1133,136903762043084),(1134,136904701501641),(1136,136905372664009),(1139,13651707639209487368242),(1145,1085495067303846033),(1147,1747432393037717551),(1148,106115221553325),(1149,127558852731087),(1154,203416228257845),(1156,1612355194636263462),(1160,132506722107595),(1164,544997681681326127),(1168,1040449725315375251),(1169,62126769537071),(1171,927828394320977935),(1174,136905372786886),(1185,222653185220614),(1186,1819489987075645487),(1188,118208171532426),(1197,12953559208),(1200,1121514518809747640),(1204,134702389682322),(1209,98416425255046),(1212,132504104665261),(1215,6936809038262578765978),(1222,136355549855849),(1223,132505178595344),(1224,941366125936386095),(1225,127008023109798),(1226,75264635363109004216041653),(1228,118210788769938),(1232,15503319175),(1238,7600923336362504347663),(1241,6936795525814429106322),(1243,196819561537574),(1246,12684951709),(1247,891425033308082321392344514600),(1248,7084401003601362878608),(1254,136353804386393),(1262,136905372336297),(1266,7600878300365559554063),(1272,103366039650347),(1274,103916131229846),(1275,16443400372),(1286,1121523862846480534),(1291,188030850367510),(1297,113812742193290),(1298,136351656615990),(1303,1657386790648553519),(1310,10403111055),(1312,10537361542),(1323,114363102224523),(1325,136904768422068),(1326,12617964804669589348377),(1328,11437373169657520111647),(1331,1687627),(1332,1085495067438227601),(1333,130304208887976),(1338,113252852031503),(1341,235859606175766),(1351,1040449175492542607),(1356,1751930493697449994),(1358,891425031574052344718489354278),(1360,1823983689688825871),(1365,7261399777570449922909246547361830),(1366,9150512907648506642489),(1368,203417772023858),(1372,927827290380312637),(1373,1121528813870096557),(1382,116010692018355),(1386,1080949679992332315),(1398,132506721951920),(1399,12766074727397505351706),(1400,1612345848115945519),(1403,136905372475561),(1410,132506654875817),(1416,27918860446),(1422,932332544376094859),(1423,12322780866295170981919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514688 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x146183825b025d 0x6a4241809b0011 0x3c02181e51366 0xf441480ea80b3) (w 0x154c258859d0e7e 0xcdc4b482a70aa2 0x92446e81e5137a 0x5bc2a9403d8136)) (q (w 0x9c419b89690aa2 0x17e12483450626 0x7c203ac3390791 0xcdc155844b08ce) (w 0x1bd424a86bf00ea 0x14dc23d86570a6e 0x17c144839306f2 0x2423f809b007a))) (q (q (w 0x1442198059034e 0x10c007800b03ca 0xc04566885e807b 0x12dc0d4834d066e) (w 0x140436b40598732 0x29c034405f848e 0x5b43b283df00ca 0x20c35f805f043a)) (q (w 0x7944de83370516 0x26f419b80d10dea 0x2c02c81e50352 0xf40038043001e) (w 0x1afc24c83c880b3 0x2c20586370ade 0xfc42f84075801e 0x1afa04dc33912b6)))) (q (q (q (w 0x26c19b828b00be 0x66a02fc24500ca 0x1bd4041805f04ca 0x10c0f281a900ea) (w 0x16601e8059001e 0x102c06c83c90be1 0x17e007800b0732 0x1cfc03284870135)) (q (w 0x2b423c806706fa 0x17c37a850701c2 0xad415782b70aa6 0xcdc19c834b068a) (w 0xf402c81a5052e 0x26ca01ec0430016 0xbc0ce4059937a 0x1740b683e30072))) (q (q (w 0x2c230847711b6 0x104409e4039869a 0xd4086815680bb 0x1adc03f8aef059e) (w 0x91c30b85d500ba 0x1bd41d081ab016a 0xa2c56680d10072 0x6a41a683370602)) (q (w 0x5940f280590182 0xd601e8043001e 0x1f4435f85d700d5 0xd601e80350073) (w 0x90c026802f0511 0x26640b684b11052 0x169446d812f00aa 0x154c2a884db0012))))) (q (q (q (q (w 0x1afa026c00f0016 0x1bd41d081ab00ba 0xa9c12385d5009a 0xa2c14b82ab055a) (w 0x694007834b066e 0xf40218035034e 0x290401ac03d0072 0x37c49080508073)) (q (w 0xd40a4800f0072 0xf63e8806a8073 0xd401c8a410292 0x72c4d08248806b) (w 0xd60078043006a 0x116418080d50ad9 0x13241db82171162 0x6a410f8abb0966))) (q (q (w 0xe6007854d0e56 0x10e15682a71195 0xf405187af0de9 0x10c19b81491482) (w 0x210c3ee82b308ce 0xdf40e58039034e 0x135449684b50a9a 0xd6007800b006a)) (q (w 0xec17081130339 0xc0c0f581b9061e 0x3c00581730262 0x26f419b4043806a) (w 0x6e404680430052 0x5cc098830303d6 0x10e01a800f0016 0x3c41708113032d)))) (q (q (q (w 0x1784321850d075e 0x162c25e804304fe 0xc3c17187170076 0x6e4121824b00ca) (w 0x2c098830303d6 0x10e01a800f02e6 0xec0ad80610011 0x10c01f814905c6)) (q (w 0x2c098830303d6 0x136007803502e6 0x13451e81e702c5 0xc0c0f58043007e) (w 0xd40b9800b0262 0x6e412180ff001e 0x234098830303d6 0x3c005803502e6))) (q (q (w 0x15cc24183008017 0x126426540358eee 0x1bc2b88008807f 0x2c0af8161001e) (w 0x98c40b83408087 0x61426f86ff0d0e 0x13637182790c7a 0x1f4437f87230d59)) (q (w 0x9e433086e3009a 0x69c0378043006a 0x2c0488047005e 0x19244bc402f801e) (w 0x69c01c81a30016 0xa2c5584035805e 0xc543268095066e 0x11c03787010dea)))))) (q (q (q (q (q (w 0x10c01c80350122 0x2440078047034e 0x2a3a017c02f0016 0x11c03785890eee) (w 0xbc0b9800b0122 0x7d42f3400b801e 0x1c140be868c801f 0x65442e402f8d8a)) (q (w 0xd2435681770692 0xd605a858f0672 0x65442e87d10941 0xcdc14588e70326) (w 0x198405a858f006a 0xd618a864d04f2 0xd8a01cc287005d 0x1ab401c86c303b2))) (q (q (w 0x163c19c8349013a 0x22d42934039816a 0x2892021c3150c9a 0x239c021852f005e) (w 0xd401c83370516 0x2c18a864d001e 0xd619c822c805f 0x3bc0e440398692)) (q (w 0xe436186db15aa 0x9f41b840398692 0x1b541844043862e 0x1b5c18a85cf0592) (w 0x9dc47c804785c6 0x65414580430352 0x2d42c78039066e 0x8b201cc2790cc2)))) (q (q (q (w 0xd2419c82790cc2 0x7641b186b08087 0x163c1a480430d86 0x7b452d4043816a) (w 0x1542026c31706e2 0x124c22084e50a7a 0x11e0c88047069e 0x1f4427d80970a65)) (q (w 0x4b438140518632 0x14447c81d90db6 0x6a402381990632 0x26cc14580d1009a) (w 0x198401c8043066e 0x3c01782790c7a 0x7fc373400f8016 0xe60ff859a805f))) (q (q (w 0x1b92021c2090dcd 0xe40218919019e 0x5e2f18017011e 0xe60fa800f0016) (w 0x1b9437487110da1 0x11e0f183668087 0x2c18f872f0085 0x13ec02387f08087)) (q (w 0x26cc03e80c1002e 0x95c19c82a506ae 0x18f402181cd080e 0x2c13c8247023a) (w 0x3c0178039001e 0xbf4108402f8016 0x130426181f90622 0x34c0da80cf06de))))) (q (q (q (q (w 0xe618f872f0dca 0xe140fa80c11365 0x1f405981b50786 0x97c1ab833905ca) (w 0xe412b8923080e 0x9e431e85db048e 0x2792021c31f0ee2 0x8bc1b780650366)) (q (w 0x23c2488a2f10ae 0x10c36c86d10616 0x9e431e8b110c4a 0xf041fd86ba8087) (w 0xdf420183eb046a 0xdbc517825710ae 0x1adc35c81b5094a 0x18f43b880430d82))) (q (q (w 0x2c4413c831f0c4a 0xb9416440438a7e 0xbac16d4047851a 0x11c026c5dd09da) (w 0xc543b8872f0b9e 0x1c0c45586e7063e 0x3c00580430db6 0xb32007c02f0a7e)) (q (w 0x11c32788f71532 0xc542e789ad155a 0x972017c0790102 0xf9419982d9075a) (w 0x10e17785db0ca6 0x11e14682e90591 0x12942c281b10341 0x17a408381f903ee)))) (q (q (q (w 0xc7c397806906b2 0x173c0da80470c9a 0x263c31d4055862a 0x1cbc256841306f2) (w 0x83c23a4059863e 0x6c43f883b90762 0x16421c84a5051e 0x19403e808100e6)) (q (w 0xc7c397804700aa 0x6d418a864d0b9e 0x7e41e540598016 0xd642f4810703c2) (w 0xc543268069092e 0xc7c39781b50956 0x1bcc534868c80bb 0x12f402e808100e6))) (q (q (w 0x6d402c81bf0956 0x2c18f872f0a12 0x133c4a1862e80b3 0xb141828333075a) (w 0x14bc13c8653035a 0x784199405f820e 0x8d411b87f105e6 0x41c030c05f008e)) (q (w 0x163c03482c70bd2 0x1dc413c8653016a 0xc5432685cf063e 0x186c1fe40678a5e) (w 0x1bbc3448413082e 0x19c032808100e6 0x142400580590e0a 0x17a417c86e280b3))))))) (q (q (q (q (q (q (w 0x15403e83150c9a 0x1ae17786e280cf 0x173c03580670599 0x1bca033c1b5062a) (w 0xdf403280810b26 0x9c402805d0d1a 0x142403386e9037e 0x10a033c31f0e5e)) (q (w 0x1b94297864f049e 0x142402c80670e0a 0xcda02cc00b04f2 0xcc3f7406b95da) (w 0xee41e8800d09fe 0x16435f403386b2 0xdac1ea843480b3 0x33400082a1071e))) (q (q (w 0x6dc009836e80df 0x1a4163803700de 0x149c33080b50b1e 0x1cbc10683150c9a) (w 0x1be13c8653063e 0x1d600780590dad 0xea41c581e314c1 0x6d440284ab153a)) (q (w 0x1bbc140868880ff 0x172041c08100e6 0x129403f405d894a 0xce3f8803280ff) (w 0xb3c064829f03b6 0xea40ee82c3059a 0x1e42528af106de 0x6d402e807d0102)))) (q (q (q (w 0xc7c397853f0a12 0x23600583150b9e 0xfd4344818f0e79 0xb8c18c80d3004e) (w 0x27dc2a78553097a 0x1bd434e847708c2 0x1a422880f101f6 0xc7c39780b50b1e)) (q (w 0xf32048c08d0016 0x88453589b3000e 0x10641fe851d06f2 0x1a240d4841704f6) (w 0x20403980830dde 0x2c046809100ca 0x7840fb84d28107 0x1afa048c49706b2))) (q (q (w 0x3e00780750106 0xea40f085870e19 0xdbc22382350026 0x20e20b81fa80eb) (w 0x25603289e51092 0x1a82007c00f0dad 0x3ec2cb81951212 0xa2c14b82cf008a)) (q (w 0x1cbc06781f5066e 0xd1418a85cf063e 0x1f40194045836a 0x239c02a81b1051e) (w 0xa7402287070bba 0xc54326831f0e5e 0x160c54c80248067 0x179c0fb81f90342))))) (q (q (q (q (w 0x1c0c38284fb04a6 0x2d42c7829d0066 0x852012c2790c7a 0x6d424b836f0ea6) (w 0xce1a2801f0496 0x165c05b80bd0dfa 0x961a28025003e 0xc42022c3a90421)) (q (w 0xe4261839d0422 0x2bc41d481f91016 0x6d41b7831f0e5e 0x154104802e812f) (w 0x5c04b87070dce 0x25c1184017836a 0xc7c40587710072 0x1343734039836a))) (q (q (w 0x6d400b853f0072 0xc7c3978771053a 0x1d3417780b2802f 0x1c0c37282571246) (w 0x18f42ed8025002e 0x2f4019401784f2 0xd1400f8597016e 0xb3c063852a804b)) (q (w 0x125c00687f1051e 0x9435c82570462 0x2bc448484c30d8a 0x1b0436184a5036a) (w 0x1cbc3b8829d002e 0xc5432685cf063e 0x36007800b0dae 0x8ca00bc1b50761)))) (q (q (q (w 0x10fa019c31f0ee2 0xd1400f404d8206 0x7e40d684f2803f 0xcc11a806903ee) (w 0x7a02ac31f0ee2 0xbb40f940978506 0x25c37283bb05ce 0x2c02a80730d12)) (q (w 0x63c3574055853a 0x3ec54c869d0296 0x2d42c78069058e 0x8ac0268aa0812f) (w 0x251447b8689012e 0x92c00f86e5004e 0x3c14e805900aa 0x2c18a85cf001a))) (q (q (w 0x18c403f40278d82 0x1f404085870bee 0x14fc0da8509009a 0x5c24b86bf0062) (w 0xc542e7831f0e5e 0x3402c800b004e 0x26b40418680802f 0x9343f7403180ca)) (q (w 0x1e40398031049e 0xa74026805d00fa 0x173c18f872f0a12 0x2aaa018c1b5062a) (w 0x129435c824f049a 0x5c125801f0062 0x3c14e80590a7e 0xc7c397800d0a12)))))) (q (q (q (q (q (w 0x5e0058027036a 0x7e40fb85e9035d 0x1dc4019823500d2 0x9e18a864d063e) (w 0x1adc18f872f0129 0x1b4412681ae8063 0xa7429f801f00ea 0x1ba026c24b0a12)) (q (w 0x13436e8139144a 0xb1c01385e9006e 0x163c14e803100d2 0x193418f8771016a) (w 0xc2c35b86d9062a 0x3c005800d002e 0x3ec1698688801b 0x14bc021400f881a))) (q (q (w 0x163c00782c2802f 0x3e0a4800b016a 0x177440280450955 0x9e0da831f0e5e) (w 0x6d4578804506dd 0x53c18f872f001e 0x163c16380790586 0x2c0068149016a)) (q (w 0x1bf40468066801f 0x9a018c00b001e 0x3c37e80310072 0x53c16182c700f2) (w 0x2d42c7800d0292 0xa3c3f8400f8016 0x24429781b10a4e 0xc54326890506b2)))) (q (q (q (w 0x2bc40da836f0752 0x25e2013c31f0e5e 0x4c3ee82cd05c6 0x173c24b80270496) (w 0x12f40da836f062a 0x142418f872f15e2 0x3e00786be804f 0xd041e080fd095d)) (q (w 0x13ec42b822f0452 0x9e431e86db011e 0x9ac31283150c46 0xc603286d90616) (w 0x194018841703a9 0x53c163867f0da6 0xc2c35b86d9081a 0xc543a48623001e))) (q (q (w 0x2c0068149048e 0x97c12b8384801b 0x164413c85db1246 0x8ac327400f848e) (w 0x20436f86f3005e 0xc60368234805f 0x95c12780170e0d 0xd7c0eb827903be)) (q (w 0xdf41e28b1e8073 0x95c34f847708c6 0x10e07d80f10062 0x1a6c0c8803500a1) (w 0xd613c86610c7a 0x1b8c01a847d15a9 0x1bd416386010086 0x3ec05a858f08a2))))) (q (q (q (q (w 0x2c123859100d2 0x644210886c806b 0x124423b86df08c2 0x1bd401a86f10d2e) (w 0x1a422880f101f6 0x2c05a86170b1e 0x101201ac00b0a42 0x12840fc83ef0916)) (q (w 0x1804380855914ce 0x41c08182790cc2 0x10e00580b500d2 0x1c1c022c52f00c1) (w 0x9e432985d50086 0x40c1238591094e 0x163c1638069020e 0x11a2021c00b016a))) (q (q (w 0x1a5c1e7836b02d2 0x204c45986f30dbe 0x1a416380fb0086 0x9e433080b50b1e) (w 0xe600584a70072 0x2c493816903dd 0xb0c07d81c28087 0xdac01789270086)) (q (w 0xf3c13c86611166 0xe404086f31026 0xbe005800d006a 0x194c2ea80450dd1) (w 0x40c123859104f2 0xbc42874035820e 0x8da01cc2470bca 0xb9416280438fe2)))) (q (q (q (w 0x40c350868d0072 0x93c12a810701f6 0x91c2c880690062 0xc412780170016) (w 0x2c0348279094e 0x1fc200bc2470b22 0xccc11b804705e6 0x12f4380852f00be)) (q (w 0x5c01a8b050a86 0x9e432985d5094e 0x2c16385a70a12 0x41c08182470b22) (w 0x29d405a858f00d2 0x1afc005800d005e 0xbe2138414802f 0x7141d381530719))) (q (q (w 0x3b2018c6f503e2 0xd64c988fb03d2 0x1bd408583e90061 0x129c034807d00f2) (w 0x5c01a86f50216 0x1b5c35f800b001a 0x91c2c0849a801b 0x1bb412b80178102)) (q (w 0x2c006803b0dc6 0x47c25884628063 0x1bfa01ac4770236 0x11141aa40318062) (w 0x1bc1bf40398e92 0xc601886be808b 0x8d40a485130b81 0x9ec1098927066e)))))))) (q (q (q (q (q (q (q (w 0xb5416884590496 0x10a40d48a5b1576 0x21e449681fd0356 0xc400684d50eb2) (w 0xdc0d7404d8016 0x30c252833b05b6 0x1d2028c3f5049a 0xb8c01b81310356)) (q (w 0x30c29f8051094a 0x164400b814f0936 0x142437e8081048e 0x16c40de804280a3) (w 0xe2a021c24f11ee 0x26dc54e83a90b5e 0x129403e822b06de 0xb8429a88ae80ab))) (q (q (w 0xdc03a81ab035e 0x1a416380f10186 0x1294126824f00aa 0x91c2c880b50b1e) (w 0x15618a864d0c46 0x16a4098862d137d 0xcf419d82e303b6 0x188c29f83ab0776)) (q (w 0x1443764059862a 0x34005804d0e2e 0x16c412c404d8062 0x93c4a288f70b0a) (w 0x8dc277852680a3 0x4c0088291163e 0x4647b80430b8a 0xaf438082f70a5e)))) (q (q (q (w 0x179405a8601094e 0x53c06183150c9a 0x20412385910936 0x13438b800b002e) (w 0x18040084013801a 0x164418a864d016a 0x1fea008c081048e 0x1f417c80cb0192)) (q (w 0xc5432682c300d2 0x31406383e0802f 0x17603e82f88087 0x112009c0130dd9) (w 0x1b94374852f1076 0x3401d82bd135a 0x17e02680130016 0x1724293883107e9))) (q (q (w 0x6bc2c285350676 0xdc1268075036e 0x193438281bf06ae 0x91c2c88081062a) (w 0xde24d814f0186 0x91c040801106ad 0x4624d814f0186 0x11629784a50089)) (q (w 0xdc29782f70022 0x4612385e50102 0x11400b804300b9 0x4437786f31166) (w 0x2c026801300be 0xc4284800d057a 0x156c1fa40118d7e 0x89c09883b905c6))))) (q (q (q (q (w 0x16a43168a9d0356 0xc54311853f0a6a 0x4e02c824f049a 0x2ca018c7170019) (w 0x14fc203892304ae 0x1bfc00582790c7a 0x1aa026c4a7006f 0x92c0fa845b05a2)) (q (w 0xb1c01c82370292 0x1d640d584d50b22 0x1cc4c7851a80bb 0x13426a805d00ca) (w 0x2d42c782470016 0x136018800d0022 0x17742a28013115d 0x1a424880f10e06))) (q (q (w 0x74a02ec3150c9a 0x101c17181310c12 0x13f4211405f8016 0xdfc1b783b90702) (w 0x4c115822900aa 0x17c38185dd00b2 0x2c02e807900fa 0x4e011853f07d2)) (q (w 0x42407c80550d39 0xfd419d89450b0a 0xb409882e3061e 0x15144ee872503a6) (w 0xe407880c30496 0x14fc0058069058e 0x142412380b50b1e 0x147427c84f48073)))) (q (q (q (w 0xb8c1dd824b0452 0xff42bd83c10262 0x194039898f0a36 0xc402680130072) (w 0xfa4005826b0c4a 0x4e00680110046 0x296a018c4170c81 0x4c42bd81d3034a)) (q (w 0xb1c028844e8073 0x5c082810905f2 0xbdc2c880b50b1e 0xc8a026c2470bca) (w 0x1c423382790ca6 0x14647d84bd0e02 0x1c5c380804d0de9 0x129c15e800b00a2))) (q (q (w 0x1360088013001a 0x1f402180010a4d 0x11417b852f002e 0x1c5c38088b50dfa) (w 0x179415e8009005a 0x5ac18a864d048e 0x4c026800b01c6 0x1bd2000c00d0022)) (q (w 0x438088b503a2 0x635f8013009a 0x22a006c30f0261 0x21434840118252) (w 0x25cc0c040138312 0xfca00bc00b0152 0xef40328ab914ce 0x2409186ff0302)))))) (q (q (q (q (q (w 0x2c371855506fa 0x179405a86010002 0x2ac2ab402d848e 0x1554288884705c6) (w 0xb404281810dc6 0x91c13c85e50c7a 0x400881850016 0x13740e740118dea)) (q (w 0x44226800b0742 0x22c00e85668023 0x602008c0010022 0x400580a91292) (w 0xb608c8574803b 0x112401684c708c1 0x1dec37183bb05c6 0x2c000801d000e))) (q (q (w 0x4a44cc40118022 0x40088005073e 0x137405585428023 0x2c00882790c7a) (w 0x1943ab82348023 0x1bfc09182570302 0x21aa00ec2470b22 0x742248961098e)) (q (w 0x17940c2851105c6 0x127c36b401d848e 0x248c20380b30dda 0x7437a86ff04ae) (w 0x18f429f80010dc6 0x76005801104f2 0x25a40d286210aa5 0x5c003802d9366)))) (q (q (q (w 0x7d419c82e3066e 0x1b8c04383ed0546 0x743bd80110002 0xb419b40178016) (w 0xa8c0fa833905c6 0x14371808707da 0x4400e877b002e 0x126449140118016)) (q (w 0x56400bc6e30dfe 0x40058011003b 0xd5412b86fe8023 0x1b8c016c0650256) (w 0x1b8a021c2470eb6 0x1bfa01bc4a7006e 0x4401b86e300be 0x1b8407386e6808b))) (q (q (w 0x22c032877b06aa 0x180402281270302 0xdc05a82470086 0x4600880010016) (w 0x42006c0350019 0x46000800b003a 0xbb434f83d70d1d 0x1d5c1d8401d8a22)) (q (w 0x62400e8218806b 0x25a44ca401d830a 0xd2021c3371366 0xce4171804303ea) (w 0x743bd83ed0546 0x91c2f286e3026e 0xdc00880010016 0xd60098008803b))))) (q (q (q (q (w 0x129436b883f0161 0x19640a081830e7a 0xa8c1718009163a 0x74371803507da) (w 0xdc00880010016 0x16443ab82de803b 0x6040328093048e 0x3a01ac6ff0246)) (q (w 0x1d5c36b836f0712 0x95c20382a50166 0x9e431e86e31246 0x14fc00580350dea) (w 0x1bfc06080370022 0x1992007c001003a 0xc00ec7c5013e 0x44000800f0007))) (q (q (w 0xd609485b4801f 0xd401bc0210de9 0x1e8c0ac81490022 0x8c2007c001001e) (w 0x2c740d582d713e2 0xce417180090262 0x2c491840701b6 0x1bfc12385910046)) (q (w 0x3c00880010dc6 0x4400780230f46 0x7fc371400f8002 0x1d52008c00b001e) (w 0x8e00381890152 0x1d9a021c7170021 0x1bb438082fb0416 0x101c30085910c7a)))) (q (q (q (w 0x2c05a824704f2 0x1bfc021800f0002 0xb6016875a808b 0x13600580db0011) (w 0x3c408b89cd142d 0xb40268b1d00a3 0x2c05a82470c16 0x440218045001e)) (q (w 0x482007c6ff0002 0x1b8c045877b00ca 0x2c00781270302 0x2a007c0110002) (w 0x40078159002e 0x462d3800a801f 0x1b5c34d87570911 0x46437182470baa))) (q (q (w 0x2c008845301e2 0x9a200bc00f0002 0x4c0a886ed116a 0x400b86f50012) (w 0x12f421b4013801e 0x2dc05c88590a3e 0x1c09181810152 0x1b5c24f86fc802f)) (q (w 0x1bd4008802d8dda 0x40058013002e 0x61424c4013801e 0x1b5c40383e50d0e) (w 0x400587010dc6 0x4e00982470bca 0x14094832d1331 0xf9c08a8180802f))))))) (q (q (q (q (q (q (w 0x127c37e81fd1342 0x1bb436b80170dea 0x3c000800b0026 0x26f44bf8a5a8027) (w 0x1354020819f141a 0xd4443c800d0eb2 0x4ac3ad84530012 0x135447981a8801b)) (q (w 0xa5409280a91072 0x34003829902d6 0x1d6c095800f0016 0x299c1d1400d8002) (w 0x4ac4cc837d0dda 0x27d419b404180ca 0x1f8c43082050352 0xa64011816b01e6))) (q (q (w 0x1d6c0068041000e 0x4c000800b0256 0xce4050400d801e 0x229c0d48201066e) (w 0x11cc44440238052 0xa2c392808506d2 0x193401185450302 0xc0c1868247062a)) (q (w 0x2c0fe803905c6 0x3400780130002 0x182c02880008047 0x13c3714041816a) (w 0x16441d081ab046a 0xfa021c07b048e 0x6040328043030a 0x2c00680230082)))) (q (q (q (w 0x16a006c0130002 0x8e09886e305c6 0x266401189a100f5 0x22c0c0801b0032) (w 0x4c0068005024e 0x1a6a002c0010016 0x51a006c6d70526 0xc40d4850b0562)) (q (w 0xdec31d8281002a 0x48c004804b092a 0x6041c8811108ba 0x24c0c4841704ea) (w 0x2c2ae8001030a 0x6a4207850a8027 0x138419b820114ae 0xce42a9855712d2))) (q (q (w 0x95420483ab05c6 0xdf40888009087a 0x4091800b0aba 0x236c3ba80a4802b) (w 0xfa4371801508be 0x4091800f0026 0x1b8a00ac0050112 0x46400a869500b6)) (q (w 0x3c00580010026 0x1d5c2684015800a 0x91c2c886e30d0e 0x660c080650aba) (w 0x19fc44984f10551 0x91c2ea825506c2 0x6e37184eb0482 0x2c00980150031))))) (q (q (q (q (w 0x4e00780050002 0x1bd4000802f04e9 0x2644173401581e2 0xe941ff86e30d5a) (w 0x4d40bf84130306 0xa1410d83368033 0xf6c270851d0b72 0x8e428886f1222)) (q (w 0x8a006c00d0d0d 0x19bc4704023874a 0x8e011802f86ea 0x64087800d0dc5) (w 0x91c2f2800b0022 0x140078013002a 0x60c35640198002 0x2c37184eb067e))) (q (q (w 0x3c00a82470bca 0x4d400080050032 0xc1438040158026 0x5408789cd0d2a) (w 0x5600980010032 0x8d2006c00d0015 0x6ba00cc7571322 0x81c152873d03f2)) (q (w 0xeec1d58033046a 0xf6c27084850352 0x21bc14b88511222 0x640178023074a) (w 0x44371800d0306 0x16442f2800f0016 0x240608065048e 0x5458e81810126)))) (q (q (q (w 0x3600080050026 0x4601585b90a39 0xa2c1ca878d0811 0x15541fb8011066e) (w 0x179437184eb0672 0x2c7418a864d048e 0x3400d81810126 0x540c080650126)) (q (w 0x4c37a82470bca 0x1400780010016 0xe00280010006 0x296a006c8a70001) (w 0x237426a82d5098a 0x29ec05a40118eb2 0x270419b4013939a 0x124181830d082e))) (q (q (w 0x104c2be8039083e 0x26400980290022 0x3c40958117001a 0x1400780010016) (w 0xaa4371400d8006 0xb8416e81ab05c6 0x2c740c0872500ca 0xc000800b001a)) (q (w 0x14001871f000a 0x56401e40038002 0x400180058292 0x43d18002801b) (w 0x27c1cd8a22801f 0x40018161001e 0x52401b400d801a 0x34000800302b2)))))) (q (q (q (q (q (w 0x1bfc112881e8007 0x69c1a389b2801b 0x18f4006400f8076 0x360c684df04f2) (w 0x1a1c533807707e5 0x2d4300818d0dda 0x2c01d855506fa 0x2008c0030002)) (q (w 0x1bb2009c003031a 0x16443ab86ff07a6 0x440058013048e 0x7a009c0030076) (w 0x8040d480870496 0x1b5a00ac03b03ea 0xd1419b828b08e2 0x2400a800f0352))) (q (q (w 0x63457b845301e2 0xc008803b0026 0x1fc2004c00b0002 0x6c402b83870856) (w 0x1c041b780470a52 0x1b5c3ab86fd116a 0x188c31280090dda 0x91c18a826b0baa)) (q (w 0xc005803b0022 0x6040c680a88013 0x2c00480070246 0xf9a003c0030002) (w 0xec00081fd0316 0x4006802d0006 0x2c01d80070dea 0x5c00040078006)))) (q (q (q (w 0x1f441974007800e 0x1c37a81870dda 0x400280030002 0x9419c89b2800b) (w 0x1bf437f881903ea 0x1f4413c86610bce 0x14a003c03b0dae 0xec3ab8007131a)) (q (w 0x61c01d800b0aba 0x400180050faa 0x12b42378250800f 0x1dd43ab86fd0302) (w 0x91c2ea83e90dae 0x2c2ae83150c46 0x400287d50076 0xbd2003c003000e))) (q (q (w 0x1d5c380869b1006 0xfa400386d70eea 0x2c2ae82470baa 0x140c587d50076) (w 0x8d2003c0010006 0x91c2c88757044a 0x1bf445a80268013 0x60403280090dae)) (q (w 0x15740c680070246 0xec000800b0faa 0x1e8a003c0050006 0x140008007006a) (w 0xec0318b1c800f 0x1a6c2138a5c8013 0x182c2aa837d0dae 0x1c37a800b016a))))) (q (q (w 0x4001818b0076 0x2734080836c801b 0x1a6c25e842708ce 0x1d5c45a805302ea) (w 0x1bd405a860b0dae 0x2c01d818b001a 0x740008003000e 0x1400180010012)) (q (w 0x5640104003800e 0x1c37a80030292 0x2 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h48 h55 h59 h80 h112 h125
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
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
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u93 := (R (R (R Z4056 u29 29) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u126 := (R u127 (R u125 (R u93 Z3154 93) 125) 127)
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u117 := (R u127 (R u125 (R u93 Z3165 93) 125) 127)
  have u109 := (R u127 (R u125 (R u93 Z3166 93) 125) 127)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u53 := (R (R (R Z4136 u48 48) u112 112) u117 117)
  have u57 := (R (R (R Z4138 u48 48) u112 112) u121 121)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2514688 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u93 Z1057 93),(R (R Z2010 u111 111) u119 119),Z3686⟩,⟨Z320,Z1227,(R u45 Z2285 45),Z3903⟩,⟨Z522,Z1423,Z2795,(R (R Z4139 u48 48) u112 112)⟩,⟨(R (R Z776 u95 95) u111 111),Z1754,Z3321,(R (R Z776 u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1120 82),Z2064,Z3786⟩,⟨Z345,(R u18 Z1293 18),(R u63 Z2401 63),Z3938⟩,⟨Z550,Z1444,(R Z2911 u128 128),Z550⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1794 u97 97),Z3463,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1176 u95 95),(R u98 Z2154 98),Z3828⟩,⟨Z406,Z1344,Z2653,Z3975⟩,⟨(R u80 Z598 80),(R u62 Z1519 62),Z3085,(R u80 Z598 80)⟩,⟨Z950,Z1852,Z3542,Z950⟩⟩,⟨⟨(R Z298 u66 66),Z1201,(R (R Z2219 u111 111) u123 123),Z3873⟩,⟨Z455,(R (R Z1393 u95 95) u123 123),Z2691,Z4068⟩,⟨(R u93 Z658 93),Z1617,(R u62 (R Z3199 u61 61) 62),(R u93 Z658 93)⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z3617,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1081 18),Z2018,Z3721⟩,⟨Z330,Z1234,(R (R u45 Z2302 45) u61 61),Z3912⟩,⟨Z530,Z1427,Z2859,Z530⟩,⟨(R u80 Z808 80),Z1766,Z3328,(R u80 Z808 80)⟩⟩,⟨⟨(R Z191 u66 66),Z1132,(R u57 Z2080 57),Z3792⟩,⟨Z349,(R u82 Z1319 82),(R (R Z2615 u55 55) u59 59),Z3949⟩,⟨Z556,(R u125 (R u93 Z1480 93) 125),(R (R (R u57 Z2935 57) u59 59) u61 61),Z556⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1802 34),Z3488,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1181 u95 95) u119 119),(R u98 Z2163 98),Z3833⟩,⟨(R u1 Z423 1),(R Z1363 u59 59),Z2657,Z4019⟩,⟨Z618,(R u93 Z1529 93),(R Z3094 u59 59),Z618⟩,⟨Z961,Z1882,Z3560,Z961⟩⟩,⟨⟨Z303,Z1212,Z2233,Z3877⟩,⟨Z491,Z1398,(R Z2699 u114 114),Z4077⟩,⟨Z681,(R Z1632 u16 16),(R u63 Z3236 63),Z681⟩,⟨(R u82 Z1000 82),Z1958,Z3632,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1094 18),Z2041,Z3735⟩,⟨Z334,(R (R Z1256 u17 17) u29 29),(R u62 Z2349 62),Z3919⟩,⟨Z541,Z1432,(R Z2884 u55 55),Z541⟩,⟨(R u80 Z815 80),Z1777,Z3339,(R u80 Z815 80)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1151 u55 55),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3800⟩,⟨Z363,(R u82 Z1328 82),Z2630,Z3957⟩,⟨Z560,(R u125 (R u93 Z1491 93) 125),(R u57 Z2969 57),Z560⟩,⟨Z926,(R u98 Z1827 98),Z3498,Z926⟩⟩,⟨⟨Z277,Z1188,(R Z2191 u59 59),Z3854⟩,⟨(R u65 Z440 65),Z1369,(R Z2671 u50 50),Z4035⟩,⟨(R u45 Z627 45),(R Z1552 u126 126),(R (R Z3119 u123 123) u128 128),(R u45 Z627 45)⟩,⟨(R Z965 u81 81),Z1905,Z3577,(R Z965 u81 81)⟩⟩,⟨⟨Z307,Z1216,Z2253,Z3882⟩,⟨Z512,Z1402,(R (R (R u53 Z2721 53) u55 55) u61 61),Z4110⟩,⟨Z735,(R (R Z1654 u95 95) u128 128),(R u63 (R u62 Z3266 62) 63),Z735⟩,⟨(R u82 Z1011 82),(R Z1983 u55 55),Z3641,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1109 82),Z2053,Z3741⟩,⟨Z341,(R u93 Z1273 93),(R u63 (R u45 Z2394 45) 63),Z3929⟩,⟨Z545,Z1439,(R (R Z2906 u119 119) u128 128),Z545⟩,⟨(R (R u80 Z825 80) u112 112),Z1789,Z3436,(R (R u80 Z825 80) u112 112)⟩⟩,⟨⟨(R u1 Z213 1),Z1156,(R u98 Z2145 98),Z3809⟩,⟨(R u80 Z388 80),(R u82 Z1334 82),(R (R Z2645 u119 119) u123 123),Z3966⟩,⟨Z565,Z1500,(R (R (R Z3012 u114 114) u121 121) u126 126),Z565⟩,⟨Z937,(R u98 Z1837 98),Z3536,Z937⟩⟩,⟨⟨Z287,Z1192,Z2200,Z3861⟩,⟨(R u65 Z447 65),(R Z1388 u95 95),Z2680,Z4044⟩,⟨(R u93 Z647 93),(R u63 Z1571 63),(R u62 Z3194 62),(R u93 Z647 93)⟩,⟨Z970,(R u98 Z1936 98),Z3613,Z970⟩⟩,⟨⟨Z314,Z1223,Z2265,Z3886⟩,⟨Z517,Z1412,Z2753,Z4120⟩,⟨(R Z749 u16 16),(R u98 Z1739 98),(R u63 Z3273 63),(R Z749 u16 16)⟩,⟨(R u53 Z1039 53),(R (R Z2005 u111 111) u119 119),Z3680,(R u53 Z1039 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u93 Z1063 93),Z2011,Z3716⟩,⟨Z323,Z1228,(R (R u45 Z2297 45) u61 61),Z3906⟩,⟨Z524,Z1424,(R (R (R Z2800 u114 114) u117 117) u126 126),Z4154⟩,⟨(R u80 Z804 80),Z1763,Z3323,(R u80 Z804 80)⟩⟩,⟨⟨Z139,Z1126,(R u57 Z2067 57),Z3787⟩,⟨Z346,(R u18 Z1297 18),(R u63 Z2402 63),Z3940⟩,⟨Z551,Z1445,(R u57 Z2920 57),Z551⟩,⟨(R u82 Z906 82),(R Z1795 u97 97),Z3464,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),Z3829⟩,⟨(R u1 Z417 1),Z1346,Z2654,Z3977⟩,⟨(R u80 Z608 80),(R u62 Z1520 62),Z3087,(R u80 Z608 80)⟩,⟨Z951,(R u53 (R u45 Z1860 45) 53),Z3543,Z951⟩⟩,⟨⟨(R Z299 u66 66),Z1202,(R (R Z2221 u111 111) u123 123),Z3874⟩,⟨Z486,Z1394,(R Z2694 u114 114),(R (R Z4070 u48 48) u112 112)⟩,⟨(R Z666 u109 109),(R Z1629 u16 16),(R u62 (R Z3200 u61 61) 62),(R Z666 u109 109)⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),Z3618,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1083 18),Z2021,Z3722⟩,⟨Z331,Z1235,(R u62 (R u45 Z2335 45) 62),Z3914⟩,⟨Z531,Z1428,(R Z2880 u55 55),Z531⟩,⟨(R u80 Z809 80),(R Z1768 u33 33),Z3333,(R u80 Z809 80)⟩⟩,⟨⟨(R Z193 u66 66),Z1135,(R u57 (R u45 Z2083 45) 57),Z3793⟩,⟨Z350,(R u82 Z1322 82),(R (R Z2616 u55 55) u59 59),Z3950⟩,⟨Z557,(R u125 (R u93 Z1482 93) 125),(R (R (R u57 Z2938 57) u59 59) u61 61),Z557⟩,⟨Z917,(R u34 Z1811 34),Z3489,Z917⟩⟩,⟨⟨Z244,Z1182,Z2166,Z3835⟩,⟨(R u1 Z424 1),(R Z1364 u59 59),Z2664,Z4022⟩,⟨Z620,(R u93 Z1532 93),(R Z3096 u59 59),Z620⟩,⟨Z962,(R (R (R Z1899 u97 97) u109 109) u117 117),Z3572,Z962⟩⟩,⟨⟨Z304,Z1213,Z2239,Z3879⟩,⟨Z504,Z1399,(R u53 Z2706 53),Z4103⟩,⟨Z691,(R u80 Z1644 80),(R u63 Z3246 63),Z691⟩,⟨(R u82 Z1007 82),Z1959,Z3633,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1103 82),Z2043,Z3737⟩,⟨Z335,(R u93 Z1262 93),(R (R (R Z2376 u109 109) u112 112) u126 126),Z3923⟩,⟨Z542,Z1433,Z2897,Z542⟩,⟨(R u80 Z817 80),Z1778,Z3341,(R u80 Z817 80)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1153 u55 55),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3801⟩,⟨(R Z377 u16 16),(R u82 Z1329 82),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3959⟩,⟨Z561,(R u125 (R u93 Z1492 93) 125),(R u62 (R u57 Z2971 57) 62),Z561⟩,⟨Z934,(R u98 Z1828 98),Z3505,Z934⟩⟩,⟨⟨Z281,Z1189,(R Z2193 u59 59),Z3858⟩,⟨(R u65 Z441 65),Z1370,(R Z2673 u50 50),Z4038⟩,⟨(R u45 Z631 45),(R u63 Z1560 63),(R (R Z3120 u123 123) u128 128),(R u45 Z631 45)⟩,⟨(R Z966 u81 81),(R u34 Z1910 34),Z3578,(R Z966 u81 81)⟩⟩,⟨⟨Z308,Z1217,Z2257,Z3883⟩,⟨Z513,Z1403,(R (R (R u53 Z2722 53) u55 55) u61 61),Z4112⟩,⟨(R Z746 u16 16),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 (R u62 Z3268 62) 63),(R Z746 u16 16)⟩,⟨(R u82 Z1012 82),(R Z1984 u55 55),Z3642,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1113 82),Z2056,Z3756⟩,⟨Z342,(R (R Z1285 u81 81) u121 121),(R u63 (R u45 Z2396 45) 63),(R (R Z3931 u48 48) u112 112)⟩,⟨Z546,Z1440,(R (R Z2907 u119 119) u128 128),Z546⟩,⟨(R (R u80 Z827 80) u112 112),Z1790,Z3445,(R (R u80 Z827 80) u112 112)⟩⟩,⟨⟨(R u65 Z221 65),Z1158,(R u98 Z2148 98),Z3823⟩,⟨Z398,Z1337,(R (R (R Z2646 u113 113) u119 119) u123 123),Z3969⟩,⟨Z575,(R u62 Z1513 62),(R (R (R Z3013 u114 114) u121 121) u126 126),Z575⟩,⟨(R Z940 u17 17),(R u98 Z1839 98),Z3538,(R Z940 u17 17)⟩⟩,⟨⟨Z289,Z1196,Z2205,Z3862⟩,⟨(R u65 Z449 65),(R (R Z1389 u95 95) u123 123),Z2681,Z4046⟩,⟨(R u93 Z650 93),(R u63 Z1572 63),(R u62 Z3195 62),(R u93 Z650 93)⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),Z3614,(R u18 Z972 18)⟩⟩,⟨⟨Z315,Z1224,Z2269,Z3897⟩,⟨Z518,Z1413,(R u62 (R u53 Z2755 53) 62),Z4122⟩,⟨(R u80 Z751 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3317,(R u80 Z751 80)⟩,⟨(R (R Z1044 u17 17) u29 29),(R Z2006 u111 111),Z3682,(R (R Z1044 u17 17) u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1072 u81 81) u117 117),Z2014,Z3718⟩,⟨Z328,Z1229,(R (R u45 Z2299 45) u61 61),Z3907⟩,⟨Z525,Z1425,(R (R (R Z2801 u114 114) u117 117) u126 126),Z4156⟩,⟨(R u80 Z805 80),Z1764,Z3325,(R u80 Z805 80)⟩⟩,⟨⟨Z146,Z1129,(R u57 (R u45 Z2070 45) 57),Z3789⟩,⟨Z347,(R u18 Z1299 18),(R u57 (R u53 Z2499 53) 57),Z3944⟩,⟨Z554,Z1446,(R (R (R u57 Z2933 57) u59 59) u61 61),Z554⟩,⟨(R u82 Z907 82),(R Z1796 u97 97),Z3465,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2158 98),Z3830⟩,⟨(R u1 Z420 1),Z1349,Z2655,Z3979⟩,⟨(R u80 Z610 80),(R u93 Z1527 93),(R Z3092 u59 59),(R u80 Z610 80)⟩,⟨Z952,(R u53 (R u45 Z1866 45) 53),Z3553,Z952⟩⟩,⟨⟨Z300,Z1210,(R (R Z2222 u111 111) u123 123),Z3875⟩,⟨Z488,Z1395,(R Z2696 u114 114),Z4073⟩,⟨Z671,(R Z1630 u16 16),(R u62 (R Z3201 u61 61) 62),Z671⟩,⟨(R u82 Z997 82),(R u98 Z1950 98),Z3619,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1087 18),Z2027,Z3724⟩,⟨Z332,(R u57 Z1239 57),(R u62 (R u45 Z2337 45) 62),Z3916⟩,⟨Z532,Z1429,(R Z2881 u55 55),Z532⟩,⟨(R u80 Z811 80),(R Z1769 u33 33),Z3335,(R u80 Z811 80)⟩⟩,⟨⟨Z194,Z1140,Z2094,Z3794⟩,⟨Z351,(R u82 Z1323 82),(R (R Z2619 u55 55) u59 59),(R (R Z3952 u48 48) u112 112)⟩,⟨Z558,(R u125 (R u93 Z1483 93) 125),Z2965,Z558⟩,⟨Z922,(R u34 Z1813 34),Z3495,Z922⟩⟩,⟨⟨Z275,Z1184,Z2170,Z3837⟩,⟨(R u1 Z426 1),(R Z1366 u59 59),Z2665,(R (R Z4025 u48 48) u112 112)⟩,⟨(R u45 Z622 45),(R u93 Z1534 93),Z3117,(R u45 Z622 45)⟩,⟨Z963,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3574,Z963⟩⟩,⟨⟨Z305,Z1214,Z2243,Z3880⟩,⟨(R Z510 u66 66),Z1400,(R u53 Z2710 53),(R (R Z4105 u48 48) u112 112)⟩,⟨Z722,(R u80 Z1646 80),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z722⟩,⟨(R u82 Z1009 82),(R Z1979 u55 55),Z3637,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1107 82),Z2044,Z3738⟩,⟨Z336,Z1264,(R (R (R Z2378 u109 109) u112 112) u126 126),Z3925⟩,⟨Z543,Z1436,Z2898,Z543⟩,⟨(R u80 Z820 80),Z1779,Z3385,(R u80 Z820 80)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1154 u55 55),(R u34 Z2122 34),Z3803⟩,⟨(R u80 Z381 80),(R u82 Z1331 82),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3963⟩,⟨Z562,(R u125 (R u93 Z1493 93) 125),(R u62 (R u57 Z2972 57) 62),Z562⟩,⟨Z935,(R u98 Z1829 98),Z3517,Z935⟩⟩,⟨⟨Z282,Z1190,(R Z2195 u59 59),Z3859⟩,⟨(R u65 Z443 65),Z1375,Z2678,Z4039⟩,⟨(R u45 Z633 45),(R u63 Z1562 63),(R Z3121 u123 123),(R u45 Z633 45)⟩,⟨(R Z967 u81 81),(R u34 Z1922 34),Z3579,(R Z967 u81 81)⟩⟩,⟨⟨Z309,Z1218,Z2258,Z3884⟩,⟨Z515,Z1404,(R (R (R u53 Z2724 53) u55 55) u61 61),(R (R Z4115 u48 48) u112 112)⟩,⟨(R Z747 u16 16),(R u98 Z1735 98),(R u63 Z3269 63),(R Z747 u16 16)⟩,⟨Z1023,Z1985,Z3644,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1114 82),(R Z2059 u112 112),Z3763⟩,⟨Z343,Z1288,(R u63 (R u45 Z2398 45) 63),Z3934⟩,⟨Z547,Z1441,(R (R Z2909 u119 119) u128 128),Z547⟩,⟨(R (R u80 Z828 80) u112 112),Z1791,Z3460,(R (R u80 Z828 80) u112 112)⟩⟩,⟨⟨(R u65 Z227 65),Z1161,(R u98 Z2151 98),Z3826⟩,⟨(R u80 Z399 80),Z1341,Z2647,Z3970⟩,⟨(R Z586 u16 16),(R u62 Z1515 62),(R (R (R Z3016 u114 114) u121 121) u126 126),(R Z586 u16 16)⟩,⟨(R Z941 u17 17),(R u98 Z1841 98),Z3539,(R Z941 u17 17)⟩⟩,⟨⟨Z293,Z1199,Z2211,Z3866⟩,⟨(R u65 Z450 65),(R (R Z1390 u95 95) u123 123),Z2682,Z4048⟩,⟨(R u93 Z652 93),(R u63 Z1573 63),(R u62 Z3197 62),(R u93 Z652 93)⟩,⟨(R u18 Z974 18),(R u98 Z1938 98),Z3615,(R u18 Z974 18)⟩⟩,⟨⟨Z317,Z1225,(R Z2271 u112 112),Z3900⟩,⟨Z519,Z1418,(R u62 (R u53 Z2761 53) 62),(R (R Z4135 u48 48) u112 112)⟩,⟨(R u80 Z752 80),Z1746,Z3318,(R u80 Z752 80)⟩,⟨(R u93 Z1051 93),(R (R Z2008 u111 111) u119 119),Z3683,(R u93 Z1051 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1076,Z2017,Z3719⟩,⟨Z329,Z1231,(R (R u45 Z2300 45) u61 61),(R (R Z3909 u48 48) u112 112)⟩,⟨Z529,Z1426,(R (R (R Z2804 u114 114) u117 117) u126 126),Z4163⟩,⟨(R u80 Z806 80),Z1765,Z3327,(R u80 Z806 80)⟩⟩,⟨⟨Z172,Z1130,(R u57 (R u45 Z2076 45) 57),Z3791⟩,⟨Z348,(R u82 Z1316 82),Z2594,Z3946⟩,⟨Z555,(R u93 Z1478 93),(R (R (R u57 Z2934 57) u59 59) u61 61),Z555⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),Z3467,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),Z3832⟩,⟨(R u1 Z421 1),Z1355,Z2656,Z4017⟩,⟨Z615,(R u93 Z1528 93),(R Z3093 u59 59),Z615⟩,⟨Z960,(R u53 (R u45 Z1872 45) 53),Z3559,Z960⟩⟩,⟨⟨Z302,Z1211,Z2223,Z3876⟩,⟨Z489,Z1397,(R Z2697 u114 114),Z4075⟩,⟨Z677,(R Z1631 u16 16),(R u63 Z3235 63),Z677⟩,⟨(R u82 Z998 82),Z1955,Z3620,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1089 18),Z2040,Z3733⟩,⟨Z333,(R u57 Z1251 57),(R u62 (R u45 Z2339 45) 62),Z3918⟩,⟨Z539,Z1430,(R Z2883 u55 55),Z539⟩,⟨(R u80 Z814 80),(R Z1770 u33 33),Z3337,(R u80 Z814 80)⟩⟩,⟨⟨(R u1 Z205 1),Z1141,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3799⟩,⟨Z353,(R u82 Z1325 82),(R (R Z2620 u55 55) u59 59),Z3955⟩,⟨Z559,(R u93 Z1490 93),(R u62 (R u57 Z2966 57) 62),Z559⟩,⟨Z924,(R u98 Z1826 98),Z3496,Z924⟩⟩,⟨⟨Z276,Z1187,Z2174,Z3840⟩,⟨(R u65 Z434 65),(R Z1367 u59 59),(R Z2670 u50 50),Z4030⟩,⟨(R u45 Z625 45),Z1540,(R (R Z3118 u123 123) u128 128),(R u45 Z625 45)⟩,⟨(R Z964 u81 81),(R (R (R Z1904 u97 97) u109 109) u117 117),Z3575,(R Z964 u81 81)⟩⟩,⟨⟨Z306,Z1215,Z2252,Z3881⟩,⟨(R Z511 u66 66),Z1401,(R u53 Z2719 53),Z4108⟩,⟨Z724,(R u80 Z1649 80),(R u63 (R u62 Z3265 62) 63),Z724⟩,⟨(R u82 Z1010 82),(R Z1982 u55 55),Z3639,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1108 82),Z2047,Z3739⟩,⟨Z340,(R u93 Z1267 93),(R (R (R Z2379 u109 109) u112 112) u126 126),Z3928⟩,⟨Z544,Z1438,Z2904,Z544⟩,⟨(R u80 Z824 80),Z1780,Z3399,(R u80 Z824 80)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1155 u55 55),(R u34 Z2128 34),Z3806⟩,⟨(R u80 Z387 80),(R u82 Z1332 82),(R (R Z2643 u113 113) u119 119),Z3964⟩,⟨Z563,(R (R u93 Z1494 93) u95 95),Z3007,Z563⟩,⟨Z936,(R u98 Z1836 98),Z3524,Z936⟩⟩,⟨⟨Z283,Z1191,(R Z2196 u59 59),Z3860⟩,⟨(R u65 Z446 65),Z1381,Z2679,(R (R Z4041 u48 48) u112 112)⟩,⟨(R Z639 u29 29),(R u63 Z1563 63),(R (R Z3122 u123 123) u128 128),(R Z639 u29 29)⟩,⟨(R Z969 u81 81),(R u98 Z1932 98),Z3582,(R Z969 u81 81)⟩⟩,⟨⟨Z310,Z1222,Z2259,Z3885⟩,⟨Z516,Z1407,(R (R (R u53 Z2726 53) u55 55) u61 61),Z4118⟩,⟨(R Z748 u16 16),(R u98 Z1736 98),(R u63 Z3271 63),(R Z748 u16 16)⟩,⟨(R u53 Z1027 53),Z1991,Z3651,(R u53 Z1027 53)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1115 82),(R Z2063 u112 112),Z3784⟩,⟨Z344,(R u18 Z1290 18),(R u63 Z2399 63),Z3936⟩,⟨Z548,Z1443,(R (R Z2910 u119 119) u128 128),Z548⟩,⟨(R (R u80 Z829 80) u112 112),Z1792,Z3462,(R (R u80 Z829 80) u112 112)⟩⟩,⟨⟨(R u65 Z231 65),Z1167,(R u98 Z2152 98),Z3827⟩,⟨Z402,Z1343,Z2652,(R (R Z3972 u48 48) u112 112)⟩,⟨(R u80 Z597 80),(R u62 Z1516 62),Z3071,(R u80 Z597 80)⟩,⟨Z948,Z1850,Z3540,Z948⟩⟩,⟨⟨(R Z295 u66 66),Z1200,(R (R Z2217 u111 111) u123 123),Z3868⟩,⟨(R u65 Z452 65),(R (R Z1392 u95 95) u123 123),Z2690,Z4067⟩,⟨(R u93 Z656 93),Z1606,(R u62 (R Z3198 u61 61) 62),(R u93 Z656 93)⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),Z3616,(R u18 Z981 18)⟩⟩,⟨⟨Z318,Z1226,(R Z2275 u112 112),Z3901⟩,⟨Z520,Z1421,(R u62 (R u53 Z2762 53) 62),(R (R Z4137 u48 48) u112 112)⟩,⟨(R u80 Z755 80),Z1751,Z3319,(R u80 Z755 80)⟩,⟨Z1052,(R (R Z2009 u111 111) u119 119),Z3684,Z1052⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
