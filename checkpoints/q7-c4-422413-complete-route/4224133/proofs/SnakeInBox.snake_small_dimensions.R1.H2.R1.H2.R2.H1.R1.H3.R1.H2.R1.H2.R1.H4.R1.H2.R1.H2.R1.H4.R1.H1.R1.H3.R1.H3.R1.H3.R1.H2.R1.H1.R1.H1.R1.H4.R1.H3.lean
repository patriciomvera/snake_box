import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2253857 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 127008023109831) (lf 1007711) (lf 16241279034)) (node (lf 1876137) (lf 1761478) (lf 3195205) (lf 133056611369066)) (node (lf 11142112669538808283150) (lf 66528037642313) (lf 3252619) (lf 11142112669538808283150)) (node (lf 12416639157) (lf 13651140117479000129586) (lf 16643981340) (lf 12416639157))) (node (node (lf 15944059559947) (lf 58829174317131) (lf 3416479) (lf 16107044931)) (node (lf 100617059360903) (lf 2072789) (lf 3293523) (lf 100617059360903)) (node (lf 16174686377) (lf 13355992207901063921738) (lf 3408255) (lf 16174686377)) (node (lf 1548349) (lf 68727597867061) (lf 15435874339) (lf 1548349))) (node (node (lf 5570207763) (lf 12322848423588720590862) (lf 3227941) (lf 14362083414)) (node (lf 15637815465) (lf 106994141370980030466244642) (lf 3342691) (lf 15637815465)) (node (lf 4094107701) (lf 139104127639725) (lf 786448) (lf 4094107701)) (node (lf 1548465) (lf 13872528070710125199448) (lf 11677769774) (lf 1548465))) (node (node (lf 10330573028832560971784) (lf 63227623530515) (lf 3424565) (lf 16912449632)) (node (lf 7315234859) (lf 1612345848116297798) (lf 3375473) (lf 7315234859)) (node (lf 11437260579666835849238) (lf 1974385) (lf 15435874328) (lf 11437260579666835849238)) (node (lf 1745097) (lf 8255332459) (lf 126456051843126) (lf 1745097)))) (node (node (node (lf 1543626759) (lf 1646665) (lf 8658067577) (lf 13826023502)) (node (lf 1026919682631073954) (lf 66526426882073) (lf 3162439) (lf 136355548954736)) (node (lf 1450033) (lf 136904835915977) (lf 3449251) (lf 1450033)) (node (lf 16711622837) (lf 134156727894194) (lf 12215148598) (lf 16711622837))) (node (node (lf 43431850270731) (lf 12175328511995280900106) (lf 3547567) (lf 16644595832)) (node (lf 8486322021408760414342) (lf 6510338127) (lf 3490135) (lf 8486322021408760414342)) (node (lf 32439284424723) (lf 15906726115) (lf 3539327) (lf 32439284424723)) (node (lf 68723570860077) (lf 136905641320661) (lf 16107462768) (lf 68723570860077))) (node (node (lf 46731190542357) (lf 62127843434573) (lf 3162407) (lf 128657222615126)) (node (lf 32438747504683) (lf 8929278099347788546210) (lf 3457383) (lf 32438747504683)) (node (lf 12416622771) (lf 9298226494919463764140) (lf 16107044880) (lf 12416622771)) (node (lf 581699) (lf 136905641238745) (lf 131953073193006) (lf 581699))) (node (node (lf 1279055281468375052) (lf 7852433491) (lf 3473719) (lf 16108003440)) (node (lf 7315234829) (lf 15638257891) (lf 3506545) (lf 7315234829)) (node (lf 12349530290) (lf 13577380161132188991568) (lf 16643981336) (lf 12349530290)) (node (lf 1026937276964864194) (lf 68727732084845) (lf 136351656640566) (lf 1026937276964864194)))) (node (node (node (lf 108862792335495) (lf 99135754527527676485877768) (lf 8658034785) (lf 1597536)) (node (lf 56628540153895) (lf 66526963769417) (lf 3162443) (lf 138555109113976)) (node (lf 62125695688721) (lf 136904835670185) (lf 3187075) (lf 62125695688721)) (node (lf 67624059232307) (lf 2007157) (lf 1597603) (lf 67624059232307))) (node (node (lf 9961593089371192508422) (lf 1712333) (lf 3522833) (lf 13825212494)) (node (lf 7046766631) (lf 1585337444088922200) (lf 3440993) (lf 7046766631)) (node (lf 133602945179827) (lf 62129722712141) (lf 1335312) (lf 133602945179827)) (node (lf 16980091061) (lf 139104933028053) (lf 16912769148) (lf 16980091061))) (node (node (lf 30238247673863) (lf 62128917192781) (lf 3408175) (lf 138552827412566)) (node (lf 58827831861259) (lf 893029) (lf 3391851) (lf 58827831861259)) (node (lf 16443187381) (lf 1974447) (lf 1335320) (lf 16443187381)) (node (lf 1630403) (lf 136905574121688) (lf 12214288438) (lf 1630403))) (node (node (lf 811043) (lf 2007253) (lf 3391803) (lf 16912449637)) (node (lf 15906250925) (lf 1044962122311188646) (lf 3424627) (lf 15906250925)) (node (lf 31339772813337) (lf 16175177961) (lf 12214255644) (lf 31339772813337)) (node (lf 56630687948871) (lf 14020102025499227553852) (lf 13825065018) (lf 56630687948871)))) (node (node (node (lf 40133852274697) (lf 14564335817) (lf 3195139) (lf 15435874371)) (node (lf 88858040197222780681601030) (lf 136903762043093) (lf 3440975) (lf 88858040197222780681601030)) (node (lf 11879702701) (lf 1925227) (lf 3416479) (lf 11879702701)) (node (lf 11585104751533025091634) (lf 68727329415253) (lf 786467) (lf 11585104751533025091634))) (node (node (lf 26939175837705) (lf 52232104534087) (lf 3391773) (lf 131955220676686)) (node (lf 7046766601) (lf 1859683) (lf 3539297) (lf 7046766601)) (node (lf 133053122240674) (lf 110016824868412175078228012) (lf 548880) (lf 133053122240674)) (node (lf 4228341807) (lf 9298276040562678857908) (lf 13087653934) (lf 4228341807))) (node (node (lf 48932092846103) (lf 62128917192721) (lf 3522863) (lf 15704342624)) (node (lf 128654404575394) (lf 1941733) (lf 3178861) (lf 128654404575394)) (node (lf 34638441930803) (lf 1892559) (lf 1597464) (lf 34638441930803)) (node (lf 696397) (lf 1121530463204868280) (lf 117659958689846) (lf 696397))) (node (node (lf 1859747) (lf 12617996333166656798742) (lf 3162431) (lf 133056342933606)) (node (lf 34637770743847) (lf 62129454243881) (lf 3178869) (lf 34637770743847)) (node (lf 66524279136281) (lf 1085497268139327664) (lf 786460) (lf 66524279136281)) (node (lf 98530627489893313900199942) (lf 139104597409980) (lf 1876026) (lf 98530627489893313900199942))))) (node (node (node (node (lf 1335431) (lf 118211393151111) (lf 1007679) (lf 16643981370)) (node (lf 1482925) (lf 1777753) (lf 3227973) (lf 136355146301546)) (node (lf 11879702695) (lf 66528037642281) (lf 3375481) (lf 11879702695)) (node (lf 136901614297269) (lf 13651140117478999998514) (lf 11677319203) (lf 136901614297269))) (node (node (lf 24740957921293) (lf 58829040082955) (lf 3449251) (lf 16107724912)) (node (lf 127005875364007) (lf 2072781) (lf 3342675) (lf 127005875364007)) (node (lf 1080961229026328744) (lf 13355992207901063921706) (lf 3441023) (lf 1080961229026328744)) (node (lf 33539064504349) (lf 112434676543674628493180980) (lf 15436374118) (lf 33539064504349))) (node (node (lf 5570224147) (lf 12322848423038629232654) (lf 3260709) (lf 14362124374)) (node (lf 15637881001) (lf 133606435250403) (lf 3359079) (lf 15637881001)) (node (lf 7852204085) (lf 139104396091565) (lf 1875984) (lf 7852204085)) (node (lf 1515697) (lf 13872528070710125199416) (lf 15369355310) (lf 1515697))) (node (node (lf 156132597465100) (lf 63227757748243) (lf 3359031) (lf 15436914790)) (node (lf 4094042157) (lf 1612345848116297766) (lf 3441009) (lf 4094042157)) (node (lf 11437260579116744491030) (lf 70926084186217) (lf 15704342552) (lf 11437260579116744491030)) (node (lf 1876169) (lf 8255332411) (lf 128655075131446) (lf 1876169)))) (node (node (node (lf 4764917767) (lf 7047028807) (lf 8658067569) (lf 14362001475)) (node (lf 1368103) (lf 66526963769429) (lf 3211591) (lf 138554572243056)) (node (lf 26941189365777) (lf 136904835915945) (lf 3473785) (lf 26941189365777)) (node (lf 16711622825) (lf 16376553650) (lf 475171) (lf 16711622825))) (node (node (lf 25839664226311) (lf 1679437) (lf 3383707) (lf 16912449603)) (node (lf 1384489) (lf 6376054863) (lf 3318163) (lf 1384489)) (node (lf 63225878470707) (lf 129758144512170) (lf 196624) (lf 63225878470707)) (node (lf 68723570860061) (lf 136905641320629) (lf 16241680498) (lf 68723570860061))) (node (node (lf 1736853) (lf 62128917192783) (lf 3211559) (lf 131955757547606)) (node (lf 58827831877675) (lf 1876069) (lf 3506535) (lf 58827831877675)) (node (lf 12685058227) (lf 1974507) (lf 16241278992) (lf 12685058227)) (node (lf 614467) (lf 136905641238713) (lf 133052584837166) (lf 614467))) (node (node (lf 319523) (lf 1777877) (lf 3506487) (lf 16242221170)) (node (lf 11879686315) (lf 15638257863) (lf 3539313) (lf 11879686315)) (node (lf 12349530278) (lf 13577380161132188991536) (lf 16912449560) (lf 12349530278)) (node (lf 1630279) (lf 14020102025499227619436) (lf 138550679928886) (lf 1630279)))) (node (node (node (lf 1122313) (lf 14027399367) (lf 8657969249) (lf 1876035)) (node (lf 30239724199943) (lf 53332287234073) (lf 3244363) (lf 30239724199943)) (node (lf 62125695672337) (lf 8855486620552901755048) (lf 3219847) (lf 62125695672337)) (node (lf 67624059232299) (lf 68727597867123) (lf 13825761358) (lf 67624059232299))) (node (node (lf 9346855575561) (lf 1941709) (lf 3293463) (lf 15369617486)) (node (lf 3825606697) (lf 1585337444088922192) (lf 3473761) (lf 3825606697)) (node (lf 100067639189666) (lf 62129722712109) (lf 11677319184) (lf 100067639189666)) (node (lf 16980091053) (lf 139104933028021) (lf 100067235512366) (lf 16980091053))) (node (node (lf 47832447000599) (lf 62127843418129) (lf 3440943) (lf 827488)) (node (lf 90067113590792198824411146) (lf 958565) (lf 3457387) (lf 90067113590792198824411146)) (node (lf 16443220149) (lf 1925351) (lf 11677319192) (lf 16443220149)) (node (lf 1859779) (lf 136905574121656) (lf 12214362166) (lf 1859779))) (node (node (lf 1368227) (lf 1761367) (lf 3440955) (lf 16913309820)) (node (lf 15906349229) (lf 1908841) (lf 3473779) (lf 15906349229)) (node (lf 66524279136309) (lf 16175177905) (lf 475164) (lf 66524279136309)) (node (lf 47834057990151) (lf 139104664527037) (lf 14362001466) (lf 47834057990151)))) (node (node (node (lf 2885804043) (lf 15638077641) (lf 3293443) (lf 15436636262)) (node (lf 100617059377319) (lf 136903762043081) (lf 3457359) (lf 100617059377319)) (node (lf 11879702697) (lf 59930565173323) (lf 3506557) (lf 11879702697)) (node (lf 11585104751533025091626) (lf 68727329415221) (lf 1335392) (lf 11585104751533025091626))) (node (node (lf 10035389090457605750796) (lf 43435743043599) (lf 3522845) (lf 133054732320846)) (node (lf 11879653543) (lf 63229100089443) (lf 3162467) (lf 11879653543)) (node (lf 1482805) (lf 110016824881924623227781164) (lf 1597456) (lf 1482805)) (node (lf 4228309039) (lf 2039929) (lf 113261375242286) (lf 4228309039))) (node (node (lf 48932092846089) (lf 114912791199944) (lf 3211569) (lf 16107044960)) (node (lf 128654538793122) (lf 2007269) (lf 3244397) (lf 128654538793122)) (node (lf 31339772796967) (lf 1892527) (lf 13825064984) (lf 31339772796967)) (node (lf 11953940565911115726914) (lf 8389615731) (lf 12214599734) (lf 11953940565911115726914))) (node (node (lf 10773348927599370633250) (lf 14497276102) (lf 3350935) (lf 136354877866086)) (node (lf 11142112670088899674150) (lf 66527500755017) (lf 3277173) (lf 11142112670088899674150)) (node (lf 66524279119897) (lf 1990771) (lf 15435874332) (lf 66524279119897)) (node (lf 118211393167559) (lf 1056891) (lf 15435874362) (lf 118211393167559))))) (node (node (node (node (lf 13020446854) (lf 127008023044231) (lf 778303) (lf 16912449594)) (node (lf 1876141) (lf 66526963769431) (lf 3293509) (lf 138554169589866)) (node (lf 11745452199) (lf 108807751488355205353373736) (lf 3408249) (lf 11745452199)) (node (lf 12416639145) (lf 13651140116928103333938) (lf 11678277678) (lf 12416639145))) (node (node (lf 1671309) (lf 58829174300683) (lf 3482023) (lf 16241942642)) (node (lf 127005875298439) (lf 16913170636) (lf 3359063) (lf 127005875298439)) (node (lf 1466419) (lf 13355992207901063725098) (lf 3473791) (lf 1466419)) (node (lf 68723570860085) (lf 112434676557187076642734132) (lf 15704809578) (lf 68723570860085))) (node (node (lf 15944596496403) (lf 13960339654) (lf 3309861) (lf 15369683030)) (node (lf 8560118009301034123400) (lf 8634112179769926238370) (lf 3408231) (lf 8560118009301034123400)) (node (lf 7852236853) (lf 139104127393965) (lf 15435874320) (lf 7852236853)) (node (lf 12617973936) (lf 13872528070710125068344) (lf 126455514972206) (lf 12617973936))) (node (node (lf 156134677913620) (lf 12470386349580669698066) (lf 3408183) (lf 15705350250)) (node (lf 7315267629) (lf 1612345848116068390) (lf 3457393) (lf 7315267629)) (node (lf 101717107957927) (lf 62129722695761) (lf 16107044888) (lf 101717107957927)) (node (lf 1876173) (lf 8255266875) (lf 131953610063926) (lf 1876173)))) (node (node (node (lf 13355786375) (lf 5973352521) (lf 8658067553) (lf 14362894422)) (node (lf 30239724216359) (lf 53332287332377) (lf 3424585) (lf 136355683172466)) (node (lf 26941189333009) (lf 136905372803241) (lf 3506553) (lf 26941189333009)) (node (lf 34638710399019) (lf 134156727894194) (lf 1335354) (lf 34638710399019))) (node (node (lf 43431850270727) (lf 7315497035) (lf 3326223) (lf 16913031292)) (node (lf 3288670247) (lf 12987084341976450662480) (lf 3375457) (lf 3288670247)) (node (lf 92484965266054652776169490) (lf 1941613) (lf 229392) (lf 92484965266054652776169490)) (node (lf 68723570810909) (lf 139104664576213) (lf 16643981347) (lf 68723570810909))) (node (node (lf 30238247673875) (lf 53331750412305) (lf 3162411) (lf 133055269191766)) (node (lf 32438747488267) (lf 827491) (lf 3309929) (lf 32438747488267)) (node (lf 16443154611) (lf 1974503) (lf 16643981328) (lf 16443154611)) (node (lf 680003) (lf 136905641107641) (lf 136351119769646) (lf 680003))) (node (node (lf 352291) (lf 16443449557) (lf 3522871) (lf 16643981413)) (node (lf 12684992683) (lf 15638257831) (lf 3359091) (lf 12684992683)) (node (lf 12282380454) (lf 13577380161132188794928) (lf 1335324) (lf 12282380454)) (node (lf 47834058006599) (lf 114852675792889672658419772) (lf 548922) (lf 47834058006599)))) (node (node (node (lf 13745036271623) (lf 14564270279) (lf 3162371) (lf 1597541)) (node (lf 56628540203047) (lf 66526963769369) (lf 3342667) (lf 56628540203047)) (node (lf 62125695639569) (lf 9150634525732254580904) (lf 3375485) (lf 62125695639569)) (node (lf 67623924949035) (lf 66528306159701) (lf 14362001443) (lf 67623924949035))) (node (node (lf 26939175854089) (lf 1695823) (lf 3424537) (lf 126457662455886)) (node (lf 7046832169) (lf 12987084341976450662480) (lf 3490145) (lf 7046832169)) (node (lf 1089971177462849698) (lf 68727060930637) (lf 12214255632) (lf 1089971177462849698)) (node (lf 138551150149804) (lf 9150688575524852891828) (lf 11677417518) (lf 138551150149804))) (node (node (lf 10256777027746147745798) (lf 62128917192777) (lf 3457327) (lf 1876064)) (node (lf 129204361732267) (lf 1876195) (lf 3506539) (lf 129204361732267)) (node (lf 9002857885867424759956) (lf 1925327) (lf 12214255640) (lf 9002857885867424759956)) (node (lf 630857) (lf 136905573990584) (lf 13087719478) (lf 630857))) (node (node (lf 1400995) (lf 12617996333166656897094) (lf 3473723) (lf 128658296356966)) (node (lf 8707709976289488486540) (lf 66528037642343) (lf 3506547) (lf 8707709976289488486540)) (node (lf 31339772715033) (lf 16175145137) (lf 1597468) (lf 31339772715033)) (node (lf 56630151012359) (lf 16980549821) (lf 786490) (lf 56630151012359)))) (node (node (node (lf 5033287691) (lf 14027399305) (lf 3326211) (lf 15704342595)) (node (lf 100616656707719) (lf 119311374647496) (lf 3490127) (lf 100616656707719)) (node (lf 16174686383) (lf 59930565173291) (lf 3359103) (lf 16174686383)) (node (lf 11585104750433446281258) (lf 64329148440629) (lf 1876003) (lf 11585104750433446281258))) (node (node (lf 10035389090457605750792) (lf 12322848423588720623686) (lf 3178789) (lf 136353267253326)) (node (lf 12416524455) (lf 106993846205060452603936802) (lf 3260771) (lf 12416524455)) (node (lf 4094074931) (lf 139104396091627) (lf 13825064976) (lf 4094074931)) (node (lf 1432179320012849198) (lf 66528306077785) (lf 117659421818926) (lf 1432179320012849198))) (node (node (lf 10330573028832560988180) (lf 63227757764691) (lf 3162419) (lf 16241279072)) (node (lf 1417261) (lf 1892455) (lf 3342701) (lf 1417261)) (node (lf 11437260579666835947558) (lf 1695919) (lf 14362001432) (lf 11437260579666835947558)) (node (lf 1679555) (lf 8389615723) (lf 12214640694) (lf 1679555))) (node (node (lf 1417385) (lf 1769687) (lf 3547567) (lf 138553901154406)) (node (lf 11142112670088899674126) (lf 66527500754985) (lf 3309941) (lf 11142112670088899674126)) (node (lf 66524279021593) (lf 67627817787443) (lf 15704342556) (lf 66524279021593)) (node (lf 127008023060679) (lf 1056863) (lf 15704342586) (lf 127008023060679))))) (node (node (node (node (lf 1105927) (lf 8486430125394151096454) (lf 1720445434587758654) (lf 13825065027)) (node (lf 1876149) (lf 53332287348761) (lf 3342661) (lf 133057014022256)) (node (lf 96768768688294) (lf 136905372803303) (lf 3424633) (lf 96768768688294)) (node (lf 16711622839) (lf 16376553698) (lf 12214255651) (lf 16711622839))) (node (node (lf 25839664226315) (lf 12175202411205714526218) (lf 3514795) (lf 16643981379)) (node (lf 8486285992611741450374) (lf 6510338135) (lf 3424599) (lf 8486285992611741450374)) (node (lf 32439284441139) (lf 13355992207350703931434) (lf 3506559) (lf 32439284441139)) (node (lf 33539064438813) (lf 139104933028083) (lf 16107044899) (lf 33539064438813))) (node (node (lf 29139004497941) (lf 1712209) (lf 3326245) (lf 126458199326806)) (node (lf 1400875) (lf 8929260084949279064226) (lf 3424615) (lf 1400875)) (node (lf 93091568025198314593337364) (lf 8855504637150434525356) (lf 15704342544) (lf 93091568025198314593337364)) (node (lf 1597507) (lf 13872528070709319761976) (lf 128654538260526) (lf 1597507))) (node (node (lf 156134677913612) (lf 12470512450370236071954) (lf 3424567) (lf 16107044965)) (node (lf 7315365933) (lf 1612345298024710182) (lf 3482023) (lf 7315365933)) (node (lf 101167352135846) (lf 62129722695729) (lf 16241279000) (lf 101167352135846)) (node (lf 1876181) (lf 2072701) (lf 133053121708086) (lf 1876181)))) (node (node (node (lf 13356032135) (lf 7047028745) (lf 8658034801) (lf 786499)) (node (lf 56628003282983) (lf 66526426865689) (lf 3457353) (lf 138554706460786)) (node (lf 62125695688745) (lf 132506789159081) (lf 3539321) (lf 62125695688745)) (node (lf 33539064487979) (lf 16309305522) (lf 1335363) (lf 33539064487979))) (node (node (lf 43433863553039) (lf 7315496973) (lf 3490065) (lf 117661569302606)) (node (lf 3825541159) (lf 1585320401457315920) (lf 3408225) (lf 3825541159)) (node (lf 92487031319405306755432466) (lf 68727060930667) (lf 286736) (lf 92487031319405306755432466)) (node (lf 68723570745373) (lf 139104664576181) (lf 16644333688) (lf 68723570745373))) (node (node (lf 47830433718291) (lf 62127843434513) (lf 3359023) (lf 136353804124246)) (node (lf 58827831894059) (lf 860261) (lf 3359083) (lf 58827831894059)) (node (lf 12685090997) (lf 1974479) (lf 16912449552) (lf 12685090997)) (node (lf 811075) (lf 136904835801273) (lf 138550143057966) (lf 811075))) (node (node (lf 417827) (lf 14564368533) (lf 3277113) (lf 16644874360)) (node (lf 15906218155) (lf 15504007367) (lf 3391859) (lf 15906218155)) (node (lf 1515577) (lf 13577380161131920359472) (lf 11677319196) (lf 1515577)) (node (lf 56630151028807) (lf 14020102025499227619388) (lf 1597498) (lf 56630151028807)))) (node (node (node (lf 22541666230281) (lf 15638012103) (lf 3187075) (lf 1876163)) (node (lf 56628540137479) (lf 66526426767385) (lf 3359055) (lf 56628540137479)) (node (lf 11215841098488869093392) (lf 9150666052578913616040) (lf 3391869) (lf 11215841098488869093392)) (node (lf 94905178124558541550665770) (lf 66528306159669) (lf 14362632278) (lf 94905178124558541550665770))) (node (node (lf 44531361898505) (lf 52232238784587) (lf 3522841) (lf 128656685744206)) (node (lf 7046897705) (lf 1585337444088873040) (lf 3514795) (lf 7046897705)) (node (lf 133052988022946) (lf 68727060930605) (lf 475152) (lf 133052988022946)) (node (lf 4228341815) (lf 9298262528114529304756) (lf 11677491246) (lf 4228341815))) (node (node (lf 31337759301653) (lf 62127843385361) (lf 3506479) (lf 15435874400)) (node (lf 1053937981860438178) (lf 1908965) (lf 3539307) (lf 1053937981860438178)) (node (lf 1499191) (lf 1925295) (lf 475160) (lf 1499191)) (node (lf 696393) (lf 136904768684216) (lf 113261912113206) (lf 696393))) (node (node (lf 1466531) (lf 12617996333166656897046) (lf 3522875) (lf 131956831289446)) (node (lf 1433647) (lf 62129454243913) (lf 3539315) (lf 1433647)) (node (lf 66524279136297) (lf 132507057856721) (lf 14362001436) (lf 66524279136297)) (node (lf 56630687883271) (lf 16980484285) (lf 827450) (lf 56630687883271)))) (node (node (node (lf 5033517067) (lf 15638143177) (lf 3350935) (lf 15705071722)) (node (lf 127005875314855) (lf 136354006204616) (lf 3539279) (lf 127005875314855)) (node (lf 16174686381) (lf 67627146371115) (lf 3383707) (lf 16174686381)) (node (lf 11585104751532957909034) (lf 68727597867093) (lf 1335397) (lf 11585104751532957909034))) (node (node (lf 1543675923) (lf 12322848423588720623630) (lf 3195173) (lf 138552290541646)) (node (lf 15637749927) (lf 106994141352965631956762658) (lf 3309923) (lf 15637749927)) (node (lf 7852171315) (lf 139104127639757) (lf 14362001424) (lf 7852171315)) (node (lf 1548473) (lf 66527500640313) (lf 11677728814) (lf 1548473))) (node (node (lf 10330573028832560988168) (lf 47834460741651) (lf 3309875) (lf 16643981408)) (node (lf 4094009387) (lf 57731273252903) (lf 3285391) (lf 4094009387)) (node (lf 11437260579666835947542) (lf 1080992568866095278) (lf 786456) (lf 11437260579666835947542)) (node (lf 1679561) (lf 8389615675) (lf 15369420854) (lf 1679561))) (node (node (lf 1482921) (lf 14497276102) (lf 3178821) (lf 131957099724906)) (node (lf 11142112670088899641358) (lf 57731273269289) (lf 3342709) (lf 11142112670088899641358)) (node (lf 11511308765289616048152) (lf 13651140117479000129618) (lf 16107044892) (lf 11511308765289616048152)) (node (lf 118210990497927) (lf 1056831) (lf 16107044922) (lf 118210990497927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4e2a081110b7d 0x8f219cc2d10671 0x7a234ac24b0552 0x147c26146978432) (w 0x1a6e28484528d33 0xbd432f469d898e 0xa542b0469f8cae 0x196c14a85648d43)) (q (w 0x1a8432b46a38d12 0x142428346a18cf6 0x141c28484e28d4b 0x113e28f844e8d4f) (w 0x141e28385090961 0x1aae1e286a9856a 0x101a356c2f50781 0x140a357c42b0a3a))) (q (q (w 0x147c28e46b18a3e 0x1ad620384ad0d67 0x1a6428146b7856a 0x19dc12c85448d73) (w 0x1af621284c88d77 0x1acc28146bf85ce 0x118a360c4070d67 0x147c27046b18d62)) (q (w 0xad2362c51d0d87 0x12dc21746c7895a 0x1b2604a80fa885f 0x101a365c44f09c1) (w 0x96415a46cd8a4e 0x1b4606780fc8d9f 0xee222ec51108b9 0x6941f643b982a2)))) (q (q (q (w 0xdaa0d2c4090742 0x9fa369c10f0606 0x4ca10cc2130432 0x3bc1fc46d58292) (w 0xe9c1c546d781da 0x145c28c84ae8db3 0x18342cb80048db7 0x1b7e21585148dbb)) (q (w 0x126a370c4b70969 0x904292849b89ce 0x12dc24e46e3880e 0x119a372c457093b) (w 0x146423846e78846 0x16c431680048dd3 0x166c30880048c5b 0x17bc2c680048b37))) (q (q (w 0x76c20f84868b1b 0x148c20346eb888e 0x1bb621284548a47 0x1bbe15482ab0c81) (w 0x16fa378c44f0a29 0x118a379c5bd054e 0x109c23546f58a3e 0x129e28484a6884f)) (q (w 0x140c252c51f0949 0x17542c480048def 0x115427385248b13 0x116222ac0ff080e) (w 0xa8c0f444598852 0x1bee25284ac8df3 0x146428b46fd84f2 0x173c08c80888dff))))) (q (q (q (q (w 0xfba380c6730b62 0x46c2e7470387b6 0x165c04447018e02 0x11fc0ed45978c8a) (w 0xb6416d83f88e0b 0x19cc2d880888e0f 0x1ec20f84468b63 0x111e1d383d4883f)) (q (w 0x1c2616a82db0711 0x17ca385c44f0959 0x5b2386c5f5054e 0xa02387c07300ee) (w 0x1ba4232471183a2 0xada389c1630332 0xe9c1c447158db6 0x1c6615382b28e2f))) (q (q (w 0x12b438dc51f092d 0x1a2a38fc2410e3b 0xb92390c67d060e 0xe9c1e84723898e) (w 0x1c8e21187228e4b 0x1c9e20684090cbd 0x1ca620784130cbd 0x1cae2ed84110bd1)) (q (w 0xb9234dc69b08cd 0x16e4002472d85ea 0x1c3c002472f8b0a 0x164c002470f8e22) (w 0xaec32c45938c12 0x195c208867a8e63 0xb5416d83868e67 0x29e03980a68e6b)))) (q (q (q (w 0x1ca432d84110d11 0xb5c16d83d28e53 0x139621284e48e6f 0x1ce62de82850b99) (w 0x157a39dc51f099d 0x1424278473d8512 0x1cfe28f84ec89e3 0x1b7c276474189c2)) (q (w 0x1b7e28183c689db 0x572282c6ff0a09 0x10523a1c1010d36 0x421e87458a22) (w 0xa541e2474780f6 0x1d2e28c84ee8e93 0x140a358c6b102b9 0x15723a6c3810e7e))) (q (q (w 0x33c080474f852a 0x197c0bc855e8ea3 0x105c20a80008ea7 0x105e37484c4882b) (w 0x133e21584cf0645 0x11423aac6ed01f5 0x11c623887578a32 0x4843acc1b50389)) (q (w 0x180c06785cc8eb7 0x1974154863a8ebb 0x176c15485d68ebf 0x197c154863c8ec3) (w 0x18fc15486608ec7 0x1004095819e8ecb 0x10a423b4767880a 0x11de0d583ee8853)))))) (q (q (q (q (q (w 0xb9a3a4c1790e91 0xb541634769812a 0xa9c31742c780f2 0x4441b7476b8c62) (w 0x1dbe1fe876d84b2 0xe023b8c2f5078d 0x1b0c24b47738722 0x1b0e0bc855c892f)) (q (w 0x1be23bac12b0709 0xaa430442a18542 0x1bbc3b546098c22 0x1be613683b48ddf) (w 0xa82277c75709dd 0x139c26941fb83f6 0xb9c20b876689a7 0x1dde09581988ed7))) (q (q (w 0x11943bcc51909a1 0x166c15485928ef7 0xcb41c883f88efb 0x1e060c281c48eff) (w 0x3f23c1c429032d 0x1d5c26846cb8d96 0x195c15486348eaf 0x5e4154855a8f0b)) (q (w 0x12423c3c7630ea6 0x76c113847f0a22 0x1dc61fe87708923 0xcbc1f847898512) (w 0xc9c11c82e68f17 0x108421184d1098e 0x33c080845108a6 0x8e620284010576)))) (q (q (q (w 0xdb2210c00f0501 0x142426344d1865e 0x1e3613581e8898f 0x3ec171831d06d5) (w 0x1e4610182808f1f 0x9f23c9c69b01f5 0xa241e24795842a 0x3b607681068f2f)) (q (w 0x138422984c90f1d 0x11a42158423084a 0xbd40b0846308ce 0x25420283fd02f2) (w 0xf5406183128847 0x2f4053442587a2 0x15642a88004817b 0x43a2847e8857))) (q (q (w 0x11400c801503b6 0x17e02e805f0092 0x118e1ad83570589 0x119e09381290e8d) (w 0x176223fc6eb00f5 0xaac2de44c982da 0x1e4c0b145518b76 0x1bae04a84050ab3)) (q (w 0x1962162c2d50589 0x16fa3a2c6370552 0x13a23c7c5bb0552 0xa1c1584793896e) (w 0xf523ccc40107f6 0xa023cdc3d10186 0x1acc1e247958f2a 0x1e761c986b3880e))))) (q (q (q (q (w 0xd223cfc6b50561 0xcbc19043498466 0x1bec15a47a187ba 0x1aa41e346fb84f2) (w 0x12d2354c2f5052a 0x1c7411e47938f26 0x109c25447a3856a 0x1e961258368884f)) (q (w 0x101a3d3c2950561 0x146429047a98a42 0xfac28bc4070a2e 0x121e24381da8a43) (w 0xf1a3d5c51507d9 0x1ae617a82e10d72 0x14a2254c4b70951 0x101c0cf87ad8852))) (q (q (w 0x11b623e846c8f5f 0x1ec6203815f0a52 0xda43d9c7930559 0x1ede20985be8f6b) (w 0x1ee62e7840d0b7d 0x101a3ddc6c10d59 0xbd417046c58d8a 0x120e24181da8f7b)) (q (w 0x16d23dfc18702d5 0x1f0e20387c187be 0x6dc2da47c58f1e 0x1421087be8f8f) (w 0x16143e287c70b66 0x12d425b85270b72 0x9f41258283055a 0x173c1aa85bb0f1e)))) (q (q (q (w 0x17242e185b90542 0x12b438c45278b7e 0x92c3e1851d0a3e 0xa9c3e383550b76) (w 0x16fc2d985bd0b92 0x14762e487b70a4e 0x14742c2c2a10b9d 0xc4a28ec5c30b72)) (q (w 0xa741eb4719817e 0x170c0c3816b0e32 0x14742e487b70a4e 0x121624281da8a3b) (w 0x111417084ab03de 0x2cc1c3807b0572 0xdbc1c8839f0742 0x132c27486ad078e))) (q (q (w 0xcdc25a84b70a1a 0xbd420787b5055a 0x9f414184b58496 0x16fc1aa85bb0f1e) (w 0x17142e085830b6e 0x170c2dc81e90456 0x12de28e85cd0b92 0x16ec2a887390969)) (q (w 0x16dc25b83550b7e 0x8ac2e285c10b06 0x17242e185b903d2 0x16e42c2851d0b9a) (w 0x141c1e0422b8b86 0x12de14a8552896b 0xad2115c34b0455 0x9ac21244e98e3e))))))) (q (q (q (q (q (q (w 0x1eb4203451d8696 0xea42e1851c8a4f 0x9c4115451d8456 0x8ae135822a8aa3) (w 0x16fc39c824b0559 0xb84261851f095a 0x17242de82f503e2 0xd541a585bb04fa)) (q (w 0xae428e85cd0b8a 0x8ae1158551070e 0x8ae11583550f1d 0x16fa261c5270331) (w 0x6840e2451f8822 0x173428f822a8a4f 0xb8a115c3530a3a 0x61c2d9451d8116))) (q (q (w 0xb1e0e982c68aa3 0x4da162c0790589 0xb6c1da413780ee 0xede16d83b6876b) (w 0x35a164c0790591 0x1d406c40d780ea 0x2a603980a881b3 0x81a09cc0770271)) (q (w 0x1dc09a420783a2 0x4ce03b8132826b 0x36a1dcc2db0771 0xb641a340db80ea) (w 0xc4e16b8312868f 0xc5218bc2d7062d 0x1dc36a431585ae 0x1b5616d86f88b0b)))) (q (q (q (w 0x1ab2231c07908c5 0xb4c1d146ad881e 0x6961ef81a48747 0x89a114c1cb0451) (w 0xb3c18242278396 0xe9616983a4860b 0x4b2097c06f025d 0x1ac04c412d80de)) (q (w 0xcee168833a8133 0x992133c1cd04cd 0x1b40694265839a 0x7e60e481f881a7) (w 0xaf215fc071057d 0x1c416042bd80e2 0x1be620887488583 0x1b4a367c4130d9d))) (q (q (w 0x1b0c32746d3881e 0x1c4e0db87128e3f 0x1e8a37dc2a70df5 0x104c3da47498552) (w 0x1aa620886a88f47 0x220dc41b0001 0x1064000441d883a 0x106621e807a8003)) (q (w 0x1ea21ec43f00f5 0x110c03d443f8882 0x1ee222807a8883 0x6f20a3c461028d) (w 0x12040ed41bd88f2 0x110e247821083b7 0x101a108c48d0421 0x149420344458a52))))) (q (q (q (q (w 0x10e628c8438880f 0x51a21ac5090869 0x142410841478a12 0x110e27384428423) (w 0x10da218c47d0861 0x11f421d443788fa 0x118628884ba8877 0x112223cc5110911)) (q (w 0x144422644498a22 0x6f628881bc889b 0x10f2000c5130001 0x144c0ed443d8a26) (w 0x10fe280843e83b7 0x12f223ec5010905 0x137c220448189be 0x10ce25584328883))) (q (q (w 0x106a241c4ab0941 0x12ac242441b8956 0x10b623d842c890b 0x1220ec47b0839) (w 0x1e4002407380e6 0x1d603a800480f3 0x1203bc0770009 0x167c002447b8b1e)) (q (w 0x12362d180048913 0x12247c5ab0009 0x15b400244a18b52 0x12ee2d780048957) (w 0x1225ec5a50009 0xc04440058a62 0x2262c880888007 0xaf215fc1cf057d)))) (q (q (q (w 0x73c16042bd839e 0xafe16682be8583 0xb0215ec2cd0579 0x74c16242c1859a) (w 0xb2616a82c889bf 0x1e2231c2d508c5 0x71c23d407983a6 0x11ee30a8488838f)) (q (w 0x1232044c6170111 0x189424744898c36 0x123e31184a0891b 0x12ea250c5750955) (w 0x187c25e44ab8c52 0x1629d80048977 0x1da25ec1b70aa1 0xf2c0e244e78006))) (q (q (w 0x142605e816c8a03 0x101a288c6c506d9 0x171c2e487a109a6 0x1466052816a8a27) (w 0x149615f841d0981 0x1442294c0030e5d 0xe441c34511865e 0x14ee10282808a63)) (q (w 0x7d601681f50481 0x14a2262c6ff0989 0x15462e181890316 0x71225ec4bd0b69) (w 0x1214266456d82de 0xcdc19a847e899b 0x15d60f886e288ff 0xda22c7c6c506d1)))))) (q (q (q (q (q (w 0x7ac1404591865e 0x14a62e185288b3f 0xb141c345a38362 0x16a612586b68b4b) (w 0xc0c1b780b30785 0x16be19783ea8b57 0x18561e381430745 0xf021d6c3ad070d)) (q (w 0xebc1c446158c2a 0x186e04c82e68c2f 0x8f400e80090839 0x99c25186298482) (w 0x128e13a82790086 0x90411e801d0451 0x1b8e0f5827e8d8b 0x1eb61f786db0561))) (q (q (w 0x8ac0ef81e10549 0x16be1c985ae8f6b 0x1ede2e684b70f3d 0x1f0e2e583e30b69) (w 0x16d23e2c3910711 0x1ed42e347c987ca 0x171a3dac5cf07ba 0x18523e5c3e50696)) (q (w 0x137427f833903b2 0x3940598143083e 0x1a941b786ad078e 0x1e8c25984b109ca) (w 0x92c25b82f5055a 0xd4c2e287cb0b92 0xf8c1ef83e50b8e 0x17342da85830b82)))) (q (q (q (w 0xd9c1e141438f6e 0x92419a83688c2b 0x84e109827a8493 0x16fa19ac3e30d5d) (w 0xae43e241438286 0x1f161a985c48f6f 0x1e7c3e5c2870aa5 0x1ad635a82b28f9b)) (q (w 0x92c3e7c34b0b91 0x1f4e0c381c48fa3 0x1b84159824d0a65 0x1b6c1f847d58d9a) (w 0x1f5e0d582b30db7 0x4da3eac7d50b7d 0x1f660b6816b0292 0x1f0c3ea40a5814a))) (q (q (w 0xa6c14c81e88f87 0x9ac11886968533 0xecc0c183d28d2f 0x1f761a982c68fb7) (w 0x34a3efc41d0929 0xeda3f0c419089a 0x1fc1db47e382a6 0x1f9e10b827a8fcb)) (q (w 0x1fa62e185b90541 0x1fae125832f0f45 0x1fb60a781b30a51 0xa823f7c21f0541) (w 0x1fc62e185b90fce 0x16423f9c3dd0f3d 0x1f042d445918496 0x1f063e782830b7e))))) (q (q (q (q (w 0xf743e7c79f0b7d 0xa0c2e787c10b8e 0x50c14d87e88f83 0x76436247c18f82) (w 0x129431484a3092a 0x1bec256804f0e36 0xd4c2e281f1055a 0x1f042de87d10aa6)) (q (w 0xdec2c185b70632 0x1f063e182830b7e 0x171c3e482830f9d 0x1f7c11447c18f82) (w 0x7400481d904be 0x1a5412084a304ea 0x1bec256871b094a 0x1f52114c24b055a))) (q (q (w 0xfe23dac7c30f6a 0x1f2c3d1832d0fda 0x16fc12587f10b7a 0xf4417983d50f36) (w 0x1ed43e187c1074e 0xd0c1fc47c98286 0x17242a887ed0f97 0xe9c1ea879b0f92)) (q (w 0x50c3e187c10f6a 0x1e6e15c832a8287 0x1ed60a183550b75 0xf4a3e0c0c10625) (w 0x7c24847c38722 0x12461f583230732 0x1ed42e383e10f3d 0x1f262df82830b96)))) (q (q (q (w 0xec60f083b10849 0x16ea212c34107f1 0x9ea3e7c14306b2 0xcbc24841fb83f6) (w 0x50c2db85c10a26 0x1ea43bc86af0a2a 0x12462e485c707c2 0x95424881fb0b9d)) (q (w 0xacc1a785c904a2 0xf8415d86af095a 0x16e42de83550b8e 0x172c0a185bb0b86) (w 0x144e12c82b28923 0xf843e647d18a66 0x171424883550b8e 0x1f3c2e581430b76))) (q (q (w 0xdb2248c7c90b7e 0x96429947c98f26 0x1f561c987028f9b 0x122a283c5070561) (w 0x6cc2d141db83b6 0xbf404882e28917 0x145429883ea8123 0xcbc1ac82c50d5e)) (q (w 0x173c3da85c707ba 0x12440a185bb0b72 0xd642d242fd8b92 0xe9c0a185bb0b72) (w 0x12442e682fd0f6a 0x1a9429886ac8b47 0xd5416282b10962 0x16e42d187cf0b8a)))))))) (q (q (q (q (q (q (q (w 0x12442df81430b76 0x16e40fd42c58b92 0xeec39c82fd0b86 0x16ec16282830b46) (w 0x16ea0fdc5bf0286 0x50e0fd8143069e 0xad20fdc14b0265 0x95418082c5896a)) (q (w 0x12460a283c285fb 0x1b3c25ac79306dd 0x4940b345a384b2 0x1ce61d983d48b4b) (w 0x7a4245823307f1 0x16e410f830d0792 0x7121e4c26b0b86 0x9c40f447b58916))) (q (q (w 0xc34245823107f2 0x170c2dc821b06ee 0x122c28083f88437 0xdc6186837106ea) (w 0x154429483b307a5 0x7121bbc11f0242 0xd0c2a883d307e6 0x1a5c1e843f386ee)) (q (w 0x15461d783f88a03 0xde226ac49d09a9 0x1bf21f9c37707e6 0x1bf615781f100a6) (w 0x10442e683c907e5 0x10342e784130b92 0x50c2e185b90d2e 0xd3c2e443c98b7e)))) (q (q (q (w 0x173234bc5bf0826 0xdc41f9451f8a3e 0x10342e685c90b9e 0x50c2df84110826) (w 0xfce3dc814286e3 0x1bf23dcc18b07ad 0x16cc10985bd050e 0x154c1a681870b8a)) (q (w 0x86c12385bb07ae 0x170c1f983c90542 0x104c2e483710b72 0x50c28f85bf0286) (w 0xfe20a1c1430d2e 0x1f341b7421381e2 0x110c01a81168437 0x10f40f7845b0482))) (q (q (w 0x17041cc839b08fe 0xdbc07285830b6e 0x50c1ff84e506d2 0x45e11585ca806b) (w 0x68405583ef006a 0xd4c0e285c50626 0x16441b785c70212 0x12bc38d84e50dfe)) (q (w 0x92c15a84ad0966 0xa0c2e4840307fe 0x50c1e7821f05e6 0xdc636d82b0806b) (w 0x30419781c50342 0xd641aa83130b8e 0x17240a1840307fe 0xe6401a85ba8733))))) (q (q (q (q (w 0x87c14185bf0b9e 0x45c2e34035879e 0xfc41f7832f0726 0x68415884af0dfe) (w 0xc5c06080c3038a 0x50c20183ff0b9a 0xa0c2df85cf0b92 0xeda01ac035043e)) (q (w 0xfaa08bc3d304da 0xd542e3832f0f86 0xffc15884af0dfe 0xa0c2e785c90806) (w 0x1f2436743178286 0xe6e299839984b2 0xb1c19580eb0245 0x9ac3f281c506a6))) (q (q (w 0xa940ef822a8793 0xcbc2e383d30792 0x12cc272836d065a 0x16ec125826b056a) (w 0xffc0e28109062e 0x16fc2e785c90286 0xfba18bc0350506 0xac425786ff0f86)) (q (w 0x173c0a1840307fe 0x1eb21e4c2830342 0x50c1e7c40307fe 0xf2418b43f38342) (w 0x50a01ac0350b7e 0xd601a8317897a 0x92c17a84b50569 0xd541a985bb0b8a)))) (q (q (q (w 0xf26141814307fe 0x4240a183ff0735 0xcbc1e485c68737 0x16fc0e281090736) (w 0xb821cdc5cd0506 0x107c0f784c10582 0x17141e380b308fe 0xd541a983670b76)) (q (w 0x160c2db85c10792 0xcdc141814307fe 0x1a941f8832f0b8e 0x12bc25886990dfe) (w 0xe841cf82b1095a 0xe6c0d083f30726 0x16fc0a1840307fe 0x4b20f7c5cd0506))) (q (q (w 0xdfc1c0826102b2 0x1064260845d057a 0xc0c096c47f083e 0x1ab41e281ad0356) (w 0x1bfc35287030782 0x12b425784b10e7e 0xe4c17e856f0562 0xffc2c185b70b82)) (q (w 0xcdc19781430806 0x7be0f785c882b3 0x1e84191822301a5 0x11842268487057e) (w 0x6bc0d58419083e 0x11fc1a983f10b8e 0xe4c1d0839f0b8a 0xf1417a83030602)))))) (q (q (q (q (q (w 0x1cec37f86a5078e 0xac425684af0962 0x160c2db85c10ade 0x34e0a1840307fe) (w 0x17340f7816f0506 0x16fc2e785c9006a 0xe841cf847e806b 0xc0c180812c83df)) (q (w 0x1ab40d781ad0356 0x16bc1f583c50782 0x100c1ff83930e06 0x12bc37f84ad0e7e) (w 0x8aa096c4b10d4a 0xfaa0d6c1ef0412 0x100c1ff839302b2 0x5f41e341598286))) (q (q (w 0xf5a0d7c3ff0606 0x14cc12c836f05e6 0xffc15884b309ca 0x8260a181c50212) (w 0x8242e682f50f89 0xe641b7832f0b8e 0x714084853304b2 0xac425984e50b92)) (q (w 0x16fc01a814307fe 0x6bc0d642098b9e 0x17340ac85cb0aa6 0xe4419785c707aa) (w 0x8240d083f307e2 0x12bc25886ff0d4a 0x160c2db85c10562 0x17240a1840307fe)))) (q (q (q (w 0x5662e785bf006a 0xf5c27282f306dd 0x14cc12c82b30966 0x6b6084814307fe) (w 0x6b4104c4b70b99 0xe441ea41ad838a 0x88e20183ff07de 0x88c28d86e10fa1)) (q (w 0x6b40d0814307fe 0xd42e481590412 0x172201ac5cf0b7e 0x17340b785cf01a6) (w 0x34e2df8035062e 0x34c14a83170b99 0xd62df80350aa6 0xfc2069c28304f9))) (q (q (w 0xf7c2e841598356 0x8261ee878a835b 0x176a111c0030b11 0x1c7411f422b856a) (w 0x1c6c15584a284c3 0x177c11142fd894a 0xfa435286ac8447 0x104c15687a30962)) (q (w 0x3f218bc2f50802 0x93c29a43378222 0xf7c1d143678bca 0x4fc22f84fd025e) (w 0x4fe1ef85f4825f 0xdfe12c87150411 0xe6e26880cf0d95 0xe3c1c3814d0265))))) (q (q (q (q (w 0x9f410a82068267 0xd743be42078502 0x4ac1c7865c8793 0x5341c743e9824a) (w 0x13443b243eb870e 0xa7c27983b309ca 0xff41c8826d0702 0x9bc02543f38802)) (q (w 0x9f40ff83f302aa 0x1d1a025c6ef0502 0x7fc15040df81be 0x8dc3d041558502) (w 0x11d427284d306da 0xff40d5832f0332 0x1d920ccc401080a 0x7fc08481990542))) (q (q (w 0x19542108281020e 0x15e41a8865b0c62 0x1d7c15d85f507d2 0x1bbc1e481570266) (w 0xd5c3a2861108c6 0x6661ae835b0f0a 0x2840b581c3020d 0xd741e481990ec2)) (q (w 0xf340ff829e8333 0xe1c140827d04da 0x8de0b6816b026e 0xc8c0aa832f0ec9) (w 0xaec0aac47509a6 0x4cc1f4875f033e 0x36404182370ec2 0x17d40cc80c7020a)))) (q (q (q (w 0x1e1432d87450792 0xd6c1a883570dde 0x1954308835d08c6 0x1d9a082c401080a) (w 0x1d143af82bb02aa 0xd5c09987850c72 0x1004231835b06a2 0x17c40ab86090c66)) (q (w 0x41415482a70c5e 0x9640254155818e 0x46408d853d0006 0x41c08481c10386) (w 0x4e415d812b0842 0x1e1431c87450ebe 0xd441ab81550266 0x18cc2f8846306b6))) (q (q (w 0x41415382a90c5e 0x12e3be81570c12 0x5b40b58149046d 0x1824231877d0142) (w 0xaa4317804b0ec2 0x12e1ae8105054e 0x1962082c50902d1 0x65a09cc5f5019e)) (q (w 0x25407f415588e2 0xd4c32d87850d26 0x12c2df84050696 0x33c15d876a8333) (w 0x2541aa84bb046f 0xa040f582010912 0x1c3c2c48133091a 0x80639780790b1a))))))) (q (q (q (q (q (q (w 0x5a211bc095046d 0x12c349426f826e 0x1d4c34f83c28793 0xe241c883a70cbe) (w 0x12c10043e987fa 0x13443c982b68403 0x10f6088853687e7 0x19ba100c7910401)) (q (w 0x76c0fc44438e6e 0x197a0edc02b0392 0x3ea211c3c90846 0x4ac0ae444d88b2) (w 0x11761ac866288b7 0x195222fc14d07f1 0x1f9a238c6330552 0x6643a244b5843e))) (q (q (w 0xbc20280fd019e 0x8043c786310a82 0x8143c241998096 0x1e3c04580950022) (w 0xb9a008c04b0402 0x1e1414081eb0f36 0x31c067874506a6 0xcb42fa804b0f1e)) (q (w 0x18c42a0824f06da 0x67a25bc3c907fa 0x2e400884b708ce 0xdb407480210026) (w 0x138401d803d06de 0x113c37484c7085e 0x664228845308ae 0xf242a0802f049e)))) (q (q (q (w 0x1e3c200840507fa 0x183c3be80070096 0x18c42fa85990ca6 0x1d7a009c2010af2) (w 0x25411c80b98266 0xd343a2878509be 0x17d4025878f0696 0x1e3c01781570c62)) (q (w 0x196c2a086310096 0xa7a009c2010026 0x7fc0c3819984d6 0x8e60b5828104fa) (w 0x8e225bc02f01fd 0x4c3b082398842 0xd7a009c2010efa 0x8e43be44f38096))) (q (q (w 0x8dc05c42398402 0x1e141a5874509be 0x1e3c14081eb040a 0x1d8415485f10096) (w 0x1e1c35887708173 0x1d5211bc4050ec6 0x1d9c29e84750222 0xa64119832b018e)) (q (w 0x1d7c163812b046e 0x12c3c78609080a 0x1e1414185f108e2 0x96415b42378402) (w 0xb9c26586e10a7a 0x4411b81330572 0x34141878509e6 0xa0413e81eb040a))))) (q (q (q (q (w 0x1d8405c863907fa 0x4c154877d0472 0x6ac2bf400d8402 0x4e1fa87e28023) (w 0x1d6205cc1550201 0x12c37941558176 0xd543244201801a 0x8e61d38386846f)) (q (w 0x1322163c1110a7d 0xada238c08b012a 0xcc420f8487051a 0x1dbc1b682f905ee) (w 0x115c22786e109c2 0x68c0d3847101f6 0xff40cf819b024a 0x182c2ca8401080a))) (q (q (w 0x33c12c82a70c86 0x193c3df85d8856f 0x3ec17a808b012a 0x11d427286ed0ede) (w 0x33c1ac8647056e 0x14fc11b82a7080a 0x1c3437785770aba 0x3410082a7058e)) (q (w 0x18401f841a846f 0xcc401b807b00be 0xdbc0158027011e 0x139407e80fb06d6) (w 0x143c2858459086e 0xbd420283fd0ee2 0xfe41c886ac8057 0x48c22980f10d4a)))) (q (q (q (w 0xd8404580bb01f6 0x1d4c0e285db02d6 0xeec144802b02de 0x183c100804b080a) (w 0x19041e485990ca6 0x19642a0855f0af2 0x1bbc1ac865706aa 0x4da015c237001a)) (q (w 0xfe401bc169074e 0x48c01fc08301e2 0x61c0e2816b0176 0x1a941f4865c80bf) (w 0x1bac22981250256 0x176c04a805301f6 0x33c015865f00be 0xd6432c84df0cae))) (q (q (w 0x68c0d3866106aa 0x6842bc855f0356 0x804377804b080a 0x8dc32083c906c2) (w 0x1c5c32e402b801a 0x108c37581250256 0x196426f8657019e 0x804377835506b2)) (q (w 0x19042af80530792 0xfb2025c00d046e 0x2541c880fb0de2 0xd6426f86570712) (w 0x804200840507fa 0xd5432c832f0792 0x17e11b800d0dde 0x1bbc37583590cad)))))) (q (q (q (q (q (w 0x33c11b83c9001a 0x17c32e40f18402 0x33c07881250256 0x80437783550cb2) (w 0x19042af80530056 0x8dc0258661001a 0x1962025c2370bb6 0x1bbc067805f86aa)) (q (w 0x3c611b8201001a 0x5bc0c387890cbd 0x1a9407d808b02d6 0x66c23a84730dda) (w 0x100420283590cae 0x19041e482010dde 0x157c025802b001a 0x1692015c0f1046e))) (q (q (w 0x10a407d81970116 0x14141f6404b88b2 0x34015870c81e3 0x192c153865a8057) (w 0x195a015c02b001a 0x1f40aa41a7812a 0x1bbc1a7802a82ab 0xcbc1f6400d801a)) (q (w 0x8401187468057 0x80615d83808043 0xdba11bc24b0a79 0x69c2ed42b7849e) (w 0x92c13082b4834f 0x92c11f42618826 0xbde20987a4858f 0x11121e4c7230931)))) (q (q (q (w 0xc24643e98f06 0x46400143fd8cd6 0xc2c644018236 0x6ec3e344238bf2) (w 0x41c1ad80a8889f 0x11c637084f48153 0xf0a264c74d0785 0xbd420183ff01e2)) (q (w 0x141c1e240f1865e 0x13d638e82b489e7 0xd1a1dac2710769 0xfe406b823306a2) (w 0x96431c40d78dae 0x8dc15a4505849a 0x8de20283ff0d9e 0x10141ff81110731))) (q (q (w 0x142623183888a0f 0xc52287c24f0d51 0x9342744315896a 0x1aa225ac40507fe) (w 0x7fc0cc44e984b2 0x666387827d0502 0x17142df84e90b91 0x7fe2e685530a66)) (q (w 0xe2a0ccc1870331 0x6642c2827d079a 0x14d40d5837e8a37 0x178c2f585db0ae2) (w 0xdfe1ff81b70bca 0xaec19784cf0959 0x17f430286010d9e 0x17ec29b85f50bfe))))) (q (q (q (q (w 0x41c06380d706fe 0x101420181c3037e 0xd5c1a8835b0332 0x146c13e8283079a) (w 0x108c0db8222899f 0xdfc1a283f88a37 0x6fc14183cd0532 0x3c1a8835704fe)) (q (w 0x17542ef84cf0152 0x62c0db82230232 0x1d21bfc1990312 0x17541bf851f8842) (w 0xdfe2678199036e 0x62c28f84210151 0x6640e184cf0bde 0x6e42e840a986fe))) (q (q (w 0x664054844f097a 0x178427485e48153 0x14d42ed835b06a2 0x6e42aa85e90b66) (w 0x6640b78405036e 0x130415f437f8152 0x13a42fa44cf883e 0xd6c1a885fb0bfe)) (q (w 0x180c2ab816f080a 0xdfc2e8844f0152 0x2a61bf85370332 0x6660c4818b0005) (w 0x13ca1bfc4df070d 0x137a227c40507fe 0xfe228fc34b069a 0x8cc1a34577874e)))) (q (q (q (w 0x16be0f884b4868f 0xe621a3c34707f1 0x87c38c45b9852a 0xf5a2eac3d307aa) (w 0xedc13681e10e32 0x92c15941e18baa 0x182617a836a876f 0x163a34bc33d07f1)) (q (w 0xc8a2c7c40b065e 0x1b9407f46b1819e 0x1b6e1ef84068d97 0x1c9c33084110d21) (w 0xd3c1ac83128dd7 0xaec35f84068ddf 0xa242ab46bf87c2 0x6dc13e85d88de3))) (q (q (w 0x6dc14185db050e 0xf5a379c1b70aaa 0x1cc0b546fd830e 0x1c36142873c8e07) (w 0x1c342b482870cbd 0x1c663a786408e2b 0x18ba391c7150c9e 0x59a393c55b050e)) (q (w 0x1c3c36e473d829a 0x2a40c3864e8e7f 0xa1c39f80a102d6 0x1c542ae473f852a) (w 0x2840b580a9030e 0x1c54320455d8856 0x2840b580a9030e 0x1bcc2ae873f0b36))))))))) (q (q (q (q (q (q (q (q (w 0x13b627683ec8abb 0x158a262c4c505c5 0x6d2379c659050e 0x712076c1c101da) (w 0x1c8a0dac1190366 0x9f42de473f84fa 0x15742a985bf050e 0x12ea2aec1b90506)) (q (w 0x1bea0ccc6650332 0xf5c391474583e2 0x47c111474d8506 0x74c164474f8242) (w 0x118e0e984628593 0xd22009c2710025 0x1c3438c434985b2 0x134620584d08e1b))) (q (q (w 0x1f52097c37d025d 0x102c104437d8812 0xd600680348413 0x1ac21dbc413076d) (w 0x79c1d846b187ca 0xec6209859083cf 0x1eea2c8c7370ba9 0x10243ce45d5881e)) (q (w 0x1d5620985a88e33 0x1f5a2d5c40f0b55 0xaa43f5475987be 0x11fe168847e8ebf) (w 0x1eb21ccc4130731 0xb440f74761881a 0xb4620583f283df 0xb120ffc00d03fd)))) (q (q (q (w 0x10442dc42c58822 0x12e0dc804a87e7 0x922273c08909cd 0xaa416342498816) (w 0xede15483b6858f 0x1c62130c2a904c1 0xaa43aa45b987b6 0x1c6620687588553)) (q (w 0x163a1bbc11d06ed 0x102c1cd458f87ba 0x93401782408737 0x8aa3aac2a703e2) (w 0x6dc2ae840507fe 0x9023acc4ad0457 0x1d8e202802d03e6 0x1d960f8835b0bc1))) (q (q (w 0x6dc0dc835b0b65 0x6e41ab85b28ecf 0x2dc172476b836e 0x68c20c8061015e) (w 0x18c03280230066 0x178c11087050092 0x8f401484150ed6 0x1d9c2f081f1096a)) (q (w 0x161c2e9855d080a 0x176c2aa86990bba 0x12e421d84370ae2 0x1c6c29a87630456) (w 0x9e2011c1b70eb2 0x1014011804f0eca 0x12940dc85b30aba 0x8e0db85550eb2))))) (q (q (q (q (w 0x178417f82bb0c35 0x112c25186c50ece 0x13c3148001092a 0x12d437d82110052) (w 0x7540eb801903da 0x10141ff87630046 0x161c2e981b90aba 0x1d6434c84a50e36)) (q (w 0x6dc2ed85350aaa 0x1792000c22b0962 0x11dc2f5402386a2 0x11403140338766) (w 0xf4c1c88032815f 0x1d9c2f082f50bd2 0x179428d836f05e6 0x42408e81190236))) (q (q (w 0x6e42d9840307fe 0x1bfc25984e50ae2 0x1764054822b095e 0x17aa019c1b70002) (w 0xf4c1c8876107ea 0x100c17982f50bd2 0x6842ed855d080a 0x17640548033038a)) (q (w 0x71208ec1b70002 0x1764054803307ea 0x3620eac1b70002 0x16440ebc10706ae) (w 0x101416285e903aa 0x16cc0da85db0aba 0x176405480330372 0x75a0eac1b70002)))) (q (q (q (w 0x16cc0da851b017e 0xcc0e281b10372 0x6dc00085d90152 0xaec09985e68067) (w 0x178a0ebc2b9036e 0xb8c0eb81ed86ae 0x5ec20c84490132 0xcc1e985e90a1e)) (q (w 0x6e42d981d50722 0x155434c85dd0b0e 0x42ec83610152 0x1d6438d840503ea) (w 0x139415b81150226 0x14d41ff822b0966 0x6dc2ed85e1023a 0x17ac3af81ec8003))) (q (q (w 0x15742f0811d0002 0x6dc2ed81b90b66 0x6dc0dc85b306b6 0x6dc0dc85b30046) (w 0x8e15d82e28003 0x16cc000835d0bad 0xd9a000c1b70372 0x16cc1ae85d706a2)) (q (w 0x600081b70372 0xce29a82590bb5 0x14cc2df824d0b75 0xdc204cc351069e) (w 0x476202840307fe 0x6de0c081b10389 0x71204cc1b90131 0x130416041d58302)))))) (q (q (q (q (q (w 0x173c0b287b483af 0xc6c2e58719071e 0x1d24173809d0576 0x17142e381f10e5e) (w 0x41a6851f0696 0x12b434c856f0b76 0x2641ff855d056a 0x22c0dc85bf080a)) (q (w 0x6140c08528813b 0x18a4134848682cb 0xf1c17d8221009e 0x1d2437d82750d56) (w 0x5bc0c381f10b9a 0x2740b585c50b8e 0x1294352834d0696 0x154c25684b10e36))) (q (q (w 0x157420283ff056a 0x17042c180990002 0x16f42df85bb0b6e 0x108439740998372) (w 0x404c80a902d6 0x2661a783510372 0x27631f81f10cf9 0x16420f6c405079d)) (q (w 0x53409b42118146 0x40c3813782d2 0x8dc28285488457 0xb1620283ff056a) (w 0x28403981dd0549 0xe9c1d4803501da 0x40dc81530456 0x776108816a81db)))) (q (q (q (w 0xd424580bf02d5 0x6e407683d303ba 0x2643e98001030e 0x16bc2a640ed8002) (w 0x2108c63d0c9e 0x9a413a422b8fb2 0xf1432581f105fa 0x1294352816f0152)) (q (w 0x93425684b102d6 0xffc32d8549058a 0x169c000855d080a 0x18e407686890c42) (w 0x19dc115837b0132 0x8ae1ae835b0132 0x12ac2cd850f0009 0xa9624485930856))) (q (q (w 0x8f41b4831b0d71 0x1964320824f03e2 0x139437082370a82 0x140c285850d0e36) (w 0x10141ff82f5078e 0x18400b807a846f 0x106c0ce80490346 0x13c21b842905fa)) (q (w 0x1bec25c84ad0052 0x7c412c82c50422 0x193c2a6865f0b02 0x16b4313866d0ad2) (w 0x157420183ff046e 0x18c200bc0ed0132 0x18f42ad853d09d2 0x5e0768405002e))))) (q (q (q (q (w 0x35c0ce81ab0cf9 0x1aac25c83910852 0x195c2bd8259058a 0x37400b867b0a8a) (w 0x1c08380c701b2 0xffc3ec837b054a 0x2642ae84050806 0xd741ab835b01da)) (q (w 0x6fc054816f0456 0x5ac000816d024a 0xffc3a240078002 0xbd434840178496) (w 0xd7431840498cfa 0x3662a0824f009f 0x92c12c835d0a79 0xd7428240d981b2))) (q (q (w 0x26406c865b0a92 0x28404c848e81b3 0x1d820b6c001000e 0x101420181ab0726) (w 0x28410342118aba 0x405086dd0146 0x12aa115c35d000e 0x164a11bc0010142)) (q (w 0x12b434c872d03e2 0x10141ff82b50912 0x28c050808b0aba 0x8ac11b859b0002) (w 0x400380a101da 0x1e1ae816d01b2 0x6e400380990069 0x6bc26740d987ce)))) (q (q (q (w 0x12c439d86a50646 0x1a20b6c403095a 0x19a01cc0610072 0xe402380450042) (w 0x8841ca84868073 0x68c192816d083e 0x100c3b18039031a 0x15bc2db85c10b06)) (q (w 0x10ec21b82590d56 0x12b439d871b0972 0x1a941e38301035e 0xffc2a986cf0962) (w 0x59406e80ed0b9a 0x15741cc80a90b7a 0x429985bf080a 0x6e404c80070b92))) (q (q (w 0xd641fc85bb065a 0x14cc12c86ab0722 0x16fc1ff80990b92 0x157420280ed0b9a) (w 0x3642e781bf0b8a 0x5aa01cc1b9000e 0x7142458069813e 0x173c2e2803902db)) (q (w 0x6e4000800701b2 0xe41a985c68073 0x14cc12c81ff0d52 0x172420285bf0aa6) (w 0x3b400385cd0132 0x5bc0b640398372 0x1c0dc80010072 0xb8c18e819c81b3))))))) (q (q (q (q (q (q (w 0x5ac0b4808b024a 0x5bc0e281a10806 0x1a6425c84290072 0x173417a8369095a) (w 0x13941ff825901da 0x157429986cf0966 0x16fc04c85c9080a 0x5b600381b90002)) (q (w 0x5ac045859f0e59 0x7d4014841a831b 0x8bc2dd8261015e 0x171c19c8355045a) (w 0x10fc03d84db02da 0xbd41b4836f01ca 0x160c1ff80d90b8a 0x15bc1f385b70b82))) (q (q (w 0x5bc0e2848b0156 0x3b42e6803902f6 0x1c6c25c843b04b2 0x1b3c25984e5095a) (w 0x10142a9855d0a66 0x6e42df80990b92 0x2640038035000e 0x146439740078372)) (q (w 0xe60dc816f0002 0xfe2016c02d0079 0x173c1c8832d0382 0x12c435283c503de) (w 0xab425984e506da 0x1c084855d080a 0x6e42db858307fe 0xe618183010072)))) (q (q (q (w 0xf4c01a83a7026d 0x6e401c85cd097a 0x1f341b082f30002 0xe60dc85bf0372) (w 0x6e401c834d0b91 0x4241ff821a8073 0x1ecc01c81b9000e 0x10141ff85c90f9a)) (q (w 0x16fc1a681b90aba 0xdd41e940398372 0x172c10885cd0133 0x7b41c881690262) (w 0x16fc2ae85cf0356 0x59409085290ade 0x6e40038001023e 0x2be0a681688157))) (q (q (w 0x14a406cc37307f2 0x408f81650242 0x2ac0dc80070382 0x5bc0c381fe8157) (w 0x39601c81b90002 0x17343ed803707a5 0x13941b782f305ea 0x96407286cf0966)) (q (w 0xffc2df80350a66 0x424000855d080a 0x172401c85c5000e 0x1ca01bc1b90156) (w 0x18c201cc16b0142 0xf4a055c541049e 0xbd434640af815e 0x5ec27440e58cf2))))) (q (q (q (q (w 0x4de200848881db 0x5b633780030955 0x408181c302d5 0x1e02000c037000e) (w 0xed43e540078242 0x67614a844e806f 0xcbc15d84c507d9 0x11fa0d7c40307fe)) (q (w 0xe4c33941b984ae 0x3d20f7c66f0cd6 0xc03c4025804a 0xe4c34340f585aa) (w 0x1d041b541f58d16 0xffc15d82f50702 0x46c0e241ff8806 0xbd41e142118316))) (q (q (w 0x11402380208437 0x144a022c06700ca 0x1342032c40507fe 0x1f74195406789ca) (w 0x8de3c984d08457 0x1322130c2590566 0x1e9a152c40307fe 0x1e32156c40507fe)) (q (w 0x9f41408711042a 0xe4c17a81ae858b 0xf6c28b837c835f 0x45c37e42fb8812) (w 0xbfe0f884a285fb 0x57a180c18b07a5 0x13b41c0431b8256 0x62407a431d87b6)))) (q (q (q (w 0x12ea180c3d30602 0x1d21b3c6650006 0xc2c940758006 0x4840e243698c66) (w 0xdce00085b486e3 0x59c3a7437d8286 0xe0427780fa8753 0x12e422c86d0878b)) (q (w 0xea4157858d0376 0x166c039802f049a 0xc1b38369000a 0xa0c00684e70112) (w 0xf4c1bb83d70766 0xd2c1ba834f0886 0xdc40e28109023e 0x8ec19340058776))) (q (q (w 0x1af4269810105ce 0x33c0cb84750dda 0xd9c1b482bb012a 0xd2c1a785290912) (w 0xf8c0008351069a 0xbcc3e1423b8256 0x108c0d0823a86e3 0x3d4273871707fa)) (q (w 0x6cc1dd84430006 0x88a11dc0050362 0xc039823b02ce 0x2241dd844309ce) (w 0x8ee00281b10366 0x66a1bac3a707a5 0x6ec2e8437787ca 0xfd41e943a98002)))))) (q (q (q (q (q (w 0x1611d830d000a 0x254358877b02b9 0xf3e1a885288477 0x140c581890686) (w 0x6ec15d823a8803 0x1224211823b8256 0x1c5c2468401069a 0x3d4273800306ce)) (q (w 0xcb419e83430446 0x61c0c4816f05b2 0x133219ec0050316 0x2d4182822d04d2) (w 0xc9c1c283810416 0x8ec07d82e305ce 0x1bb41f082bb019e 0x1d2c23484d30d7a))) (q (q (w 0x254095815d08ca 0xd2c0cc420b8376 0xff421181998416 0x11ec0e384890e2e) (w 0x5bc1dd836100ee 0x22407a81870446 0x71e00281890316 0x161438b819907f9)) (q (w 0x88c0b783bb06c2 0x6240c580f5030e 0x184c33185f9000a 0x6240e380030596) (w 0xf3c1a680050316 0x666002818b0312 0x340e3c35106f9 0x9606d80248447)))) (q (q (q (w 0x36e1f183e10bf9 0xde411880f70049 0xfe41e5834b023e 0xcf40cc81b3000a) (w 0x33c2f140058446 0xa543cf41998ba2 0x19742b384110477 0xc2cd42cb801a)) (q (w 0xcf6000845a860b 0x3f2182c6550609 0xc24443cf8e16 0x1b9411f44018cc6) (w 0x1134222440981fa 0x17a404a867a8893 0x420586da8897 0x3ec00d80de889b))) (q (q (w 0x4261401b81fe 0x113e0c3816681bf 0xb6e16d82d707a1 0x17c222dc32f0d61) (w 0x7c412044778002 0x102c127851088f7 0x1236092838e8917 0x128e1ed86c10785)) (q (w 0xdac12880e10671 0x5cc20f40e186de 0x134c191425182ee 0x11c62388380897b) (w 0x18ba261c3dd0a21 0xc1c1e944c586ba 0xcbc25e844c860f 0x93435a44bd87be))))) (q (q (q (q (w 0x1336272844c8993 0x1904276c2590d69 0x1312277c40b001a 0x14fc20686b5049a) (w 0xf7c000800d0c82 0x2d41e144c58be6 0xe9613483a48a1b 0x143e00687230d65)) (q (w 0x144600083e30eed 0x191a289c3e50c91 0x103c10d452986b6 0x154e1f1864c8a67) (w 0xd4432582f50a51 0xac425886a5078e 0x1904208871f0e46 0x14a632785d9001a))) (q (q (w 0x19222aec0010d69 0x9642ae83e506ae 0x1432584130a7e 0x15be0d985968abb) (w 0x1576320800d0ab9 0x15da2b8c2f307a5 0xf8c324864d0682 0x1574294458387ca)) (q (w 0x13162f984c50ca2 0x572294c12901bd 0xfb20bbc177011a 0x15761ef86b10f6e) (w 0x119a2c2c2c105c5 0x3240668093011a 0xd3c126862e8b0f 0x14fc277864b0d6a)))) (q (q (q (w 0x103400683df0002 0x164e32885f30c82 0xfa600080cf07d1 0x119c20e81d70121) (w 0xae411c40918252 0xe9c1e982f305c6 0x176429184c7012a 0xd2c32541d78002)) (q (w 0xe041d283848b5f 0x13fe27f82bd074b 0x16ee20c841f08c2 0x9922e0c2c30471) (w 0xe041c283950086 0x120c00087a90e96 0x42e085853e84cb 0x16ba2eec0010335))) (q (q (w 0x2c172861b85ea 0xb0430d82e28017 0x58412884c10ce7 0x33406480910016) (w 0x190c30586490bba 0x24604a80010b2a 0x1ace00080cf06ed 0x3240b9800b0e8d)) (q (w 0x5dc0ae8163019a 0x1654321860b032e 0x242005c0950002 0x1acc324800b0256) (w 0x14a4374846d098e 0x43d484450a46 0x2460d8856e8017 0x19240bbc2c30919)))))))) (q (q (q (q (q (q (q (w 0x43d486e90d66 0x14a6208800b0c8e 0x11b429486c302b9 0x14a60008411088a) (w 0x190c30585870335 0x19222b7c0010b2a 0x15bc1f4858786a6 0x1ba400586470a52)) (q (w 0x2e20880010f52 0x1ec15e83970701 0x14443264529897e 0x1ea4374800b0adf) (w 0x16f42ec85f30002 0x193c208800d098a 0x9c29f400b8c82 0x119c08785ae804f))) (q (q (w 0x3ec004810b004e 0x1654321860b0202 0xe8a085c0950002 0xb04145848109f6) (w 0x104417183c3078e 0xb0635284c7021f 0x254000810b02c1 0x1af4281810e8217)) (q (w 0x114c08584690dea 0x192432783e70582 0x6543618127012a 0xf941f186490c36) (w 0x13142de85930c82 0x42e2ec864f0be6 0x1bd42818723078d 0x1904208800102ba)))) (q (q (q (w 0x13142de85d9012a 0x17cc1f286490c36 0x1c7c005810b0c9e 0x24233410b8bb2) (w 0x190c3058161004e 0x191a0cac0010b2a 0x192408582c186a6 0x2e00585f307ca)) (q (w 0x15dc38b834109bd 0x5740488597024a 0x75c0b781890316 0x1114236809505ba) (w 0x1ba42b780010bb2 0x104c2ec80010f52 0xc02085c0050c96 0x6cc04881d78616))) (q (q (w 0x1ac419685768603 0xc061d382b90602 0x11d42698481870e 0xe9c0008125032e) (w 0x164c2e08649019e 0x1b6426285bd0be6 0x34320810b0c8e 0x17cc26285bd0b26)) (q (w 0x4ac06f410b8016 0x17cc085864d01bf 0x192c209800d0bb2 0x19042c9800b000a) (w 0x2442c185968217 0xdd2048c1890316 0x24604884470fde 0x2c08583e30c9a))))) (q (q (q (q (w 0x164c2f9860d0c8a 0x38c06480fa8017 0xa2c1d1410b8002 0x106c1e183c709fa) (w 0x240ca8027016a 0x3ec084856d02c2 0x49c094818f0202 0xf9c00085950c16)) (q (w 0x193c208837b0342 0x25408586a50c82 0xdec18c8672804f 0x192406787ae816b) (w 0x57412884c1016a 0x11b4263810b004e 0x1044222852308b2 0x42ca86430c9e))) (q (q (w 0x9e04a8641001a 0xdd40c4818b0b2d 0xd0415c82e305e6 0x148c263837f0472) (w 0xe9c2bb864b0826 0x17cc0008027000a 0x684320800d0b26 0x176404a82dd0016)) (q (w 0x1eba013c4c50b7a 0x1c7c19e40b58002 0x193c208844508da 0x11e40fc41958002) (w 0x384125825509b2 0x38620982e506de 0x6c237804d02fd 0x2407082f90882)))) (q (q (q (w 0x6e0a0809501fe 0x33c00d81090389 0xcf40b1816f016a 0x11b426384e10216) (w 0x111429186af08b2 0xeec002864b0826 0x9c326812b032a 0x1654321860b012a)) (q (w 0x16f42ec85f30002 0x342c983e7098a 0x6e00581a10c82 0xfe423383910a19) (w 0x1ac4193832d003a 0x10cc37c8054804f 0xafc1c484bf0722 0x5dc32480270572))) (q (q (w 0x4242b681610012 0x4a40c7810101f6 0x1654321860b024a 0x11b43d487790342) (w 0x116408585230d4a 0x43278411088a 0x6c32381950c9a 0x16f400686410016)) (q (w 0x164c2f985d9098a 0x9c38f815c804f 0x1044222846d0bb2 0x400686410c9e) (w 0x7429240278be6 0x39c36883250d62 0x185202ac00101c6 0xfe419d86d10722)))))) (q (q (q (q (q (w 0xc9c196822d003a 0x118426e82bf0d62 0x1542338419083e 0x63c0ad83530c92) (w 0x190c30581270252 0x6841f380010b2a 0xdec04680930c8e 0x2d40678586803b)) (q (w 0x1ea43bc8647003a 0x148c352844508b2 0x10443d7401d8002 0x156326812b0002) (w 0xe0c2608397083d 0x14a41328043057a 0x38600087a90e96 0x106c070871f0f61))) (q (q (w 0x33c06680c90a52 0x74326812b00aa 0x1d2c0138093011a 0x182c32784110f52) (w 0x17cc00085950c86 0x164c26285bd0bb2 0x6c0058641001a 0x1c5c1808648803b)) (q (w 0x494095864d0b82 0x120432440278bb2 0x16f42f985c1074e 0x191c00e8593098a) (w 0x130427f40558036 0x964004803081c3 0x2dc07f836f0496 0x384216841f0166)))) (q (q (q (w 0x50405a80cf019a 0x190c085815d02c6 0x11643d4874b0b2a 0x1abc270844508da) (w 0x1eba004c4130002 0x43d48779004e 0x10c18d40318c8e 0xaf4260841d0282)) (q (w 0x16ec0a283810706 0xc406780cd0192 0x19340048093011a 0x1d2c236802700aa) (w 0x182c3d484450ef2 0x17cc00085950c86 0x2c00683e70bb2 0x16f400d83bb0c8e))) (q (q (w 0x143258413098a 0x263208593003a 0x1af42818491021d 0x1b0c0ae84690dea) (w 0x176400080950c36 0x16f4160864907ce 0xfec3208593098a 0xf94324800b0322)) (q (w 0x2e2f9800907c6 0x193400580910c9d 0x1834322800907c6 0xbc2004c5930be6) (w 0x12f2005c3530592 0x53c1fc401b8576 0x87c3e0401d82a2 0xf52013c44706ea))))) (q (q (q (q (w 0xecc1898031843e 0x4c430b40438fb6 0x24604d816a80ab 0x18f2059c24d0d8d) (w 0xac41598285049a 0xf741ed8680816f 0x7a418883d68193 0xac4142854c819b)) (q (w 0x92c2a440b7816e 0x1a22070c5050a7a 0xacc1588259050a 0x39e096806481c7) (w 0x1c9a085c40b0cb5 0x43e35a879f049a 0xf4c135821f0539 0x22403a412787aa))) (q (q (w 0x4a604a845480eb 0xbda096c7350cd5 0x11ea0a0c3b70f26 0xf020a2c0950d96) (w 0x17fa0a7c2d3059e 0x18ea0adc68b07be 0x1d74341417787c6 0x63e18f823e82ff)) (q (w 0x11220c8c7550cf5 0x129417f41958116 0xf7433f41e98e36 0x7c417341f98d16) (w 0x946001848e845b 0x8a60f882850451 0xf4a066c1e70199 0x25401141e78756)))) (q (q (q (w 0x108c1f2836684ab 0x18041f2868084cb 0x6cc01b429d81b6 0xaf61f08684806f) (w 0x1a0a15fc4c90a7d 0xb06342867f000a 0xb2633a87550a8d 0xb3e2fd87550a6d)) (q (w 0x18da164c2c907ca 0x180a169c5f107ca 0x86e2fd85ff0436 0xbc630183e50d05) (w 0xbfe04181b1068d 0x116438d818f01f9 0x17f20c7c4b9095a 0xf74302430187be))) (q (q (w 0x1034345431f87ca 0xf942f1433b8826 0x33c33f437f8ba2 0xbc1cd43838bfe) (w 0xe2631885410156 0xe5e03f80830245 0x17fa05cc0cf0171 0x44429e439b887a)) (q (w 0xea41be43a38c72 0x37e1f180de8753 0x10b621183df0b61 0x10ce1f183df0d1d) (w 0x10cc30283db0c01 0x102c1ef85748867 0x190433086570156 0x10f631885f50cb6))))))) (q (q (q (q (q (w 0x1ada220c2bb0d61 0x19a4128445584b2 0x11860f8867684a3 0x11be2ad82950c79) (w 0x180a23cc11106d9 0xa542954481852a 0xacc237824d0a9a 0xa5434844918562)) (q (w 0x12042ab44c18ad6 0x15ac14386508903 0x13261db8564898b 0xacc237824b0d45) (w 0x13a431a44d98562 0x156c31e853d0c72 0x15340c8864e89bb 0x13ee22184e68323))) (q (q (w 0x1c5a180c31f0601 0x87c37744fd89ce 0x49e1d3812689ff 0x141633f83e50bfd) (w 0x1a3a01bc083006d 0x1a12064c0c9057a 0x81a15ec31f0602 0x3e0b58281001e)) (q (w 0xee2103c26d04f9 0x81c1dc426d84e2 0x1bf4175827a840f 0xb4608882d084e3) (w 0xbae31d824d0a95 0xc0634585b90d0d 0xc7e30280cf0d09 0x1a0c0bf801b0d11)))) (q (q (q (w 0x180c348868d0cf6 0x14dc19784408037 0x151c2a4854b0a9e 0xc0618086888773) (w 0xa82220c5130be5 0xd0c08f83790432 0x139c00181048a1b 0x147c02a850d020b)) (q (w 0xd3400283150e22 0x2240018072862b 0x22635786de8007 0xe9c1ba82e9070d) (w 0x84e109834689cf 0xa7a212c1b30849 0x85613e8281042a 0x22214fc3a70b21))) (q (q (w 0x13a429b450d85ea 0x144e30185fb0bfe 0x1092292c3e30b51 0x149421143b5876a) (w 0x14961b483fd04a2 0x1572294c6d504f9 0xfa428a8779024a 0x1f4a2aec6af0f52)) (q (w 0x15320a9c39702a6 0x5aa276c68909da 0x1db20f0c73703c2 0xfa42a3456d85ea) (w 0x7d4100456f8a6e 0xaa0fac6870cfe 0x19f433c86750726 0xa1427a402b8cee))))) (q (q (q (q (w 0x4442d142018592 0x13d62a985f28593 0x18ba290c32f0a41 0x1abc25680b7057e) (w 0x192c27786508aa7 0x13be3cf82850a7e 0xd3c007810f0add 0x47c3e981a1024a)) (q (w 0x5a409883bb09f6 0x43e1a6834b057a 0x43c1a7800f0aa5 0x43e1a582bd069a) (w 0x12d203ec07d0eb5 0x17cc01781f1050e 0x17ec1a7800f0be2 0x155c00085370002))) (q (q (w 0x4c403e810f0002 0x26203ec34d02d2 0x9bc0a581c5029a 0x12b4248409982d2) (w 0x43e219834f0d5e 0xaec1c984710559 0x17f42fd86010c06 0x43c00085570c0a)) (q (w 0x10cc0b481250132 0x1f61a6834b00fa 0x1d8204cc32f07e5 0x6ac088836f06e2) (w 0x1a1433f85470afa 0x42087c2bd0bfa 0x46067804b09a2 0x4240e281a10335)))) (w 0x10a407080cf0022 0x23 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,516155),(1,1026919682631073959),(2,16980582641),(3,132503769112745),(4,14362787926),(5,1089998668676251814),(6,95),(7,1035946125621133495),(8,39555991724089393455954140775832630320800236789807),(9,16443654333),(11,279805582297415733729370300438),(13,5111781311528574073260271264006238),(14,139104060121269),(16,16616688715103144019930474951534026758),(17,13208386729564038815782),(18,71335257352327307266998445),(19,76473745663680668939780273),(21,517271073310631095347533624603416650891324),(22,82209907568657337390530567),(24,1121530463271854264),(25,100063142092854),(26,138554572652590),(27,1139547061408899245),(28,106664977424559),(31,76473745415951899954651309),(33,626472924366146514227314466984),(34,47189622254751099203984625318077014022),(36,9298276032309361516649),(37,8782738975628487836682009014820906),(39,11744837710),(42,1139544311555612853),(47,13892403296),(50,1585329197751459857),(51,15680295474736128458800),(52,127005942538409),(57,13020487814),(58,1026919682631098536),(59,13020586118),(60,1859718),(61,14905419600110310195234),(62,623994624369689488189112959023),(68,316949526759136088445914955832),(72,101167352111273),(76,2535600816102068309265824151183377),(78,9298194954321929101383),(82,133056410607751),(83,1035923583082487942),(84,14429921343),(85,113257281749073),(87,1121523862913605813),(89,124524082223690521447620625),(90,4722915973705190752298),(91,106394622638959825804574807),(92,2474718909554474942155859383599118),(94,1035929630799093894),(100,138554707361915),(102,42041886280970014250817021570335572137),(105,1761369),(107,1139544861848338603),(108,76473450268046720601858225),(109,15704481907),(111,4722884448507866341431),(112,131955220553809),(113,871584749912737490003326328849),(114,9150675058121249792105),(115,1393961290683698279873004532226591023360614417),(118,299615645461932319828399562769),(120,2535600817008984079946625629782072),(122,124806650757288),(130,69521647167396488634794152),(133,131950053400672),(135,33617347891466901016868289617170359816912252829743),(139,76171514204269013099806900),(142,4612172460519363960892),(147,1139547611231600824),(148,2596450517770307569268298883653646),(150,1876082),(151,14905523218638552064018),(153,16309305526),(154,133053122248883),(155,8486529193589360418918),(156,128649303285803),(159,8389615712),(160,508966138500882511),(161,95663820357678),(162,17115717207659283387569644421469560846),(163,127243722429311588778786836),(167,1693423836756484184),(169,9187582062569740214446),(170,1135008273248100519),(172,114852675792889672121147421),(173,138554572234864),(178,833266548055834670),(182,1116991675178483832),(187,1089984367776350267),(191,1117021362126258219),(198,108206793784223951114608743),(199,58654680315338243163009824912969162766),(200,827018908129916240845305667631),(202,413510663248973606388083580970),(204,1053942371987087403),(206,4464634536725028732953),(210,14020088512500382261301),(211,1035927976296177703),(214,100063947743286),(215,2535600816706752625042968336105510),(218,139100570378413),(219,139100503318704),(220,20771479616320842147974504603294384145),(222,1751934893556154414),(227,16174006318),(234,103366375415984),(235,9187577554025263235241),(237,16617094442534865912609816581914107919),(238,9187577558970179969199),(240,623997044361407791257462694068),(243,1121529913448792245),(244,562165413741651225195769579223159769940002),(246,4612208489316382924860),(247,1135043461781430389),(250,61481906571508002539674574225528381490),(252,1135039063197180016),(253,12685066419),(255,20106926480521241346459497879342301232),(256,318542513339330217223727769901022740865071),(259,1135043461982642361),(260,1711436585461702716),(261,163354646046384696539016463816118745096239),(264,136901815558313),(265,9335151511563211866289),(266,16644759764),(268,14430118089),(269,931005871798895127404382470200),(273,1974318),(275,1486230763086635018),(276,1427412408315340729969287817844080239134130210),(277,133056746578090),(278,13208332681419566997542),(283,13023964328121953026096),(284,139104933011682),(285,38690127778211006255710233),(292,13577366650333038239821),(296,1080962878159519856),(298,108203104088588605979025455),(304,316950433158366406686995251217),(306,1053941280395296891),(307,1522279351851835410),(310,138555110105273),(311,133053256491188),(312,1121523315305537719),(332,9187505488733838868674),(334,16242262139),(335,76473745663680668939780263),(336,139103523373250),(338,299616552599050415966396022834),(340,4501514514075243634750),(347,111225898279992691517685777),(350,16913350779),(351,529877026941812880622219812926),(352,1053910490579599466),(354,15302582476),(355,12322934001327489499150),(356,316946806048821131826755395601),(357,1089938188154060862),(359,100953791876992440394530863),(360,309519165923789311320546205713),(361,128656685883470),(365,16711983320),(373,1089984367172526161),(376,136355146326136),(379,13577312604388730871887),(381,4612231017210527072316),(382,76171514204269010885206196),(383,1139544862251368629),(384,5111781311528573523746344162279480),(386,98967590600800),(387,1121530463808970936),(393,1080992019110232232),(394,626471111014301590274146943144),(395,309522188754919247798866739280),(397,93695994050526330485137430),(398,316950433269082905973854011442),(399,1135035757279698987),(410,15237587128864620396603),(411,91278068624314179287916558),(412,13429788191944845393964),(413,138554572284001),(414,11437499272096421175334),(419,9335151511563211866284),(420,138554371817644),(435,1053941280395296874),(436,927840490828922958),(440,136901546647657),(441,11677458478),(442,1139547611231748280),(443,11585037197538614534186),(446,11677712430),(447,128655075270710),(449,1080992560945946667),(452,4178485897518167892126559623315503),(459,131953543487662),(460,34156139337734042256015377),(461,131945288048687),(465,1080977165501472815),(466,7545972485668694533214476156960818),(468,100067235840063),(470,139104530219221),(472,111225787599529900205940815),(474,9335169527061300019373),(475,193521630584911),(476,896344759698556164900737376272),(482,20273079979989820661391728704789757990),(484,1508763056686546982),(487,13023680565607273938958),(500,316949526242582199692129878063),(501,16309305525),(510,1089970077414260850),(512,1035926881885814886),(515,1909596618937319486),(516,1906744597028558015456429025345550),(522,14351864145614343323654),(523,2941243),(524,14315123789751604543522),(525,14942159955973048975366),(526,15089733908562725388294),(527,15089887040847405711394),(528,14429773959),(529,98967590600762),(530,139104597401773),(531,2810167),(532,3547451),(533,1097752),(534,1135006073687965819),(535,3514641),(536,3547409),(537,16913416315),(538,3449113),(539,3547417),(540,3416349),(541,3547421),(542,5111761500860208691465690242596878),(543,14647165183078376472610),(544,128657222754390),(545,15369437304),(546,1945625415956283454),(547,1139547611231617208),(548,316949525762822731989730541606),(549,9150620988537844391975),(550,1909594969065898043),(551,136901480038566),(554,316949526463956658069170536465),(556,3547439),(557,109412398870107956040917039),(558,15369625702),(559,1139540460714762419),(560,8855473044873370263623),(561,1859759),(563,16616688732438838669006218255830958086),(566,3547447),(567,1117005963795832910),(571,13825065023),(572,111225898279994890608042001),(573,100949106390486919353589774),(574,14647165200672710262850),(575,2535581007851665260734022372622370),(576,136345952133178),(577,3318099),(578,14942313105852063088706),(579,15052993570294320398402),(580,15436136550),(581,2535603291982146866507329669824529),(582,16309305395),(583,16107225200),(584,12987624833857400610910),(587,3023183),(589,3481935),(590,3514703),(592,1097756),(593,2596457950851521365272744157495352),(594,3383639),(595,3449175),(596,3514711),(597,16644096120),(603,91276814245717717129936913),(605,15704572010),(606,37783101309056862575353898),(608,1135043453861503065),(609,316950433158366405036788400176),(610,1135024762163830873),(611,3449191),(612,1585399016739954712),(614,1661896989560520763),(615,282281160255261575416230772770),(617,3481963),(618,2974031),(620,106394622792125096169054302),(622,614090803521155562862702870584),(623,15705358563),(626,3481969),(627,1139547611231740088),(628,299615645461932319828600889361),(630,614090799757641482101840396350),(631,5111761496021332194737870898708542),(632,3449203),(633,38690090862204860699967544),(634,133055269265494),(637,6789212565475876470904),(638,626472924476817994559859818664),(639,128107668955304),(640,9187577554575086461122),(642,131957099815024),(643,34156139337730742043402257),(644,1099011912761753775),(646,2596450523211174918477959016202296),(647,614082941739813987563235426360),(648,1414193508939948087),(649,614090803520664668851635945497),(651,1715941834960388158),(652,127005942538375),(653,819754099772031039),(654,1612380482799722594),(655,1974499),(656,316950433490448341207379329086),(657,1891582220427837502),(658,329433212197964068865129504389763336699966),(659,12349472829),(660,1117027414004392116),(664,16309305461),(665,13872496542763753201720),(669,15503908999),(680,1139544312226742453),(681,614082944617533085208170709054),(684,153521189446297461233054695446),(686,330775730830688035611356171316340405526575),(694,911162559004888579686309158929),(696,136905573728361),(699,1139547611231781052),(706,108211921663782136115421222),(708,12214911030),(710,1097786),(711,37783101309060161110409278),(712,9187577558973266985127),(717,1097824),(719,1761351),(721,316946806048821131826755403793),(722,101167352037427),(725,113652604392412726822567977),(728,1135006073687965820),(732,37783396492988639521259576),(746,302093943871829718097587798078),(750,1414197357230645290),(772,111225898316026438285582384),(788,67963555842068352477073370509482319890),(790,16912531580),(841,95665095704625),(842,12322934001327489499206),(843,1139544862318485692),(844,3383655),(845,2548015),(846,2941231),(847,1117019159009239136),(848,136354877718617),(849,136355548889177),(850,3449209),(851,3088753),(852,299615645461932319830211756057),(853,316949224343182218854134317112),(854,13872496542763753201752),(855,1860057023036244030),(856,13355929156955920621615),(858,4722915975356807249982),(859,38690127670122965528870974),(861,1080990361252012113),(862,3481959),(863,316947410622438425180156444710),(866,827043686533885356516693344326),(868,91277699689437103546294314),(870,1927611017446801470),(871,12987016787982040104977),(872,91277847263391892245962766),(873,13577348635934796931113),(875,139104596893867),(876,139104933011634),(880,3514721),(881,14497275975),(883,3449143),(884,3416379),(885,16913465473),(886,3481903),(888,66526426882106),(889,128649974718551),(891,3088727),(892,13872496542762679066649),(893,38689205292383034577305622),(895,3416445),(896,1135006074023149614),(897,106664977424518),(898,14315123807345938333762),(899,16980418748),(900,16309330098),(902,14362288217),(903,14429905030),(904,1761475),(905,36874451373277652915109910),(906,16643727447),(907,1139547611231699122),(908,37782916796577929243353117),(909,3383631),(910,2892111),(912,9298280537558256320614),(913,16644751449),(914,1139547611231748312),(915,963883576465236046),(916,16644964481),(917,136351656714294),(920,1053905541636317280),(921,136354877939814),(923,16711983288),(924,1139547609419415733),(925,3383659),(926,1103483076057931942),(927,16644767833),(929,153521491862228812826698629134),(931,2028404384168011861222355525255174),(933,3416435),(934,127557711626329),(936,91277847263391892178780174),(937,136345884762167),(938,100949106403997718168330257),(939,2973999),(948,13208332681418425950255),(953,13651694063531701583922),(954,111830139837875022511693879),(956,3416427),(959,139100838338669),(968,14430101639),(970,1761481),(971,113643749955257344492765209),(972,1585334695309795353),(975,4722915975356807315518),(980,1873567821918355518),(981,124524082349806706056069180),(988,136904768684201),(990,13208413754460270772294),(991,16711606438),(993,136904768422005),(1001,136901815623856),(1004,16241844390),(1005,1139547610493149365),(1008,2028384577127457100133599765872650),(1015,1139538814131970242),(1017,38690238395625053730046014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2253857,get4 s2253857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2253857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4429b82d10bfd 0xbc19b401181c2 0x153c18f863f0d16 0x1164272810f0022) (w 0xaf415a84b90966 0xa1c325401181c2 0xbb40b5410f8aca 0x4414182710e9a)) (q (w 0x4603e835306b2 0x66e29682590afd 0x1e7a138c6f30c91 0xa0c39f42ad857a) (w 0xd4c00882ad05a3 0x17fc08882608023 0x430285370bfa 0x1f41a9801104c3))) (q (q (w 0x17cc16785f08023 0x19f43aa863e866f 0x1e7c1ef854f0ca2 0x12b438d8011066e) (w 0x1f41aa80e1056a 0x12b414384c887e7 0x17ca15fc6af057e 0xafa238c557050e)) (q (w 0x1314393847107be 0xd54007807d07e6 0x1c7436742bf8022 0x17cc2f882cf08e2) (w 0xafc00085370bfe 0xd5403e8011001e 0xd7e07b835e859f 0x66c0d5851707dd)))) (q (q (q (w 0x11c41ea83910d6a 0xaf41568283098a 0x1e440aa80a68337 0x1f41af819b02d6) (w 0x4407b81690262 0x1c8c15640a7859e 0x180c088809882ab 0x155c29b85fd0bfe)) (q (w 0x554069879e8133 0x98416782bd014e 0x1812053c07d059e 0x52c0e240998132) (w 0x5560f08169072e 0x139414a856d0a55 0x101c27686a10d46 0xbf40a983d28337))) (q (q (w 0x180c24080e682a7 0x42f685f70b16 0x13941b782f302a6 0x96408880650966) (w 0x14dc2b986010bfe 0x19607b80010c0a 0x1a2a0a9c4330f3d 0xee20f0c54f0592)) (q (w 0x1a8c27284d30ada 0x1e7c00d84070d42 0x19415f801102aa 0x3dc03e80a70866) (w 0x17ec12c83168023 0xf7c29b85ff0c06 0x1240f0401b8f3e 0x146438140658d16))))) (q (q (q (q (w 0x29e289855680fb 0x2640f0c0010f3d 0x61c3918353057a 0x43f940998022) (w 0x163431684bb052a 0x61c1a5842b0956 0x42c642618022 0x1c8c04c80650036)) (q (w 0x9843878011030e 0x137c103838684c3 0x6c03242078696 0x14ec04c40658e46) (w 0x2da04cc261069a 0x42f983370e3a 0xd3c10380b78aa6 0x852103c34b057a))) (q (q (w 0xe1a130c27d04d6 0x192135c4df04da 0x81c053800104c2 0x440c3816f0132) (w 0x180c1c9819c80cb 0x42ab86050c02 0x29403987d8833b 0x10cc1a780b680e7)) (q (w 0x264008818700ca 0x1f6421080bc814b 0x19404c80a501ee 0x66c0a940a58022) (w 0x5bc0ce8099014a 0x1942198011030e 0x19628f838e8023 0x2662a6802f0c79)))) (q (q (q (w 0x65a052c001033d 0x40de40b78002 0x54e00086d0817b 0xdda09bc663026d) (w 0xaac23d41978002 0xde00280368337 0xcd20cfc0830769 0x60c05741bd8002)) (q (w 0x81e2078608815f 0x562136c40f0ad9 0x1b43f0415987be 0xab61f283e880db) (w 0x1aaa094c1bb0251 0x104c2d142bf8822 0x1be0378466859f 0xe22071c2a701c5))) (q (q (w 0x100c0c742a78002 0xae064802a831f 0xea20f4c2ab03d1 0x418d42ab880a) (w 0xc5e20584c285fb 0x122a05cc3e50171 0x6ec0a2431b87ba 0x7d60fc81f4828b)) (q (w 0x18f20fcc4130451 0x93411f41918322 0x1a240fa86768453 0x964197854683eb) (w 0x1d219ac36f06d6 0xe6429b407581de 0xbd416740ef8bfe 0x180c29b8111059f)))))) (q (q (q (q (q (w 0x14da1afc5ff0bf6 0x17fc2fd860304da 0x1e7c259800109ca 0x421143778562) (w 0x1cc1af43898a4a 0xa743cf80010bde 0x1fc13740738e46 0xe261aa83888733)) (q (w 0xe6409181c50362 0x1cc0cf872301ee 0x67c1c443998022 0xe640c2818100e6) (w 0x2ca039c7230022 0x2ce19b85f10e36 0xd340f08537069e 0x1cc1a5829d0e46))) (q (q (w 0x2ec1fa87d280e7 0x61c034816b0b22 0xe260c3826e866f 0xe5c0ea439980e6) (w 0x3dc1cc83a98362 0x1ce0088073000a 0xb221ccc72306ed 0x151c33f867505ea)) (q (w 0xd7c1cc83e505e2 0x17bc03e43998e46 0xf9430f807c876b 0x3841da80010d6e) (w 0x1f6391839906b2 0x19fc2b184e90ce9 0xe6617883e50a8e 0xdde391835f06ee)))) (q (q (q (w 0x17fc283877f0f2d 0x17cc29b85570c06 0x3ba1dac7230002 0xee629b85ff0222) (w 0xf942a384790cfd 0xe441fc832d0772 0xed435b82f1057e 0x12cc25884e50d4a)) (q (w 0xddc1ac80e1056a 0x4403e816f037e 0x2cc29b407d8e46 0x18dc12682008167) (w 0xf9417884410a8e 0xd341a780b303c2 0x14f203ec07d0e46 0x14e4297854503f2))) (q (q (w 0x112059c53f0a92 0x90407e81f30326 0x16842bd8635005e 0xb2418185610c32) (w 0x10ec22c800104da 0x1394256871b0972 0x18e2022c2b50966 0x1140c9c6770eaa)) (q (w 0x11615a84ad0e36 0x7ce325826d0c8d 0x7cc0c981110089 0x1a940c8814f0166) (w 0x12cc258871b09ca 0x415a86b7095a 0xd541a5835f01c2 0x1c8c03e831906a6))))) (q (q (q (q (w 0x49a022c07306f6 0x440398045030e 0x137c1d68214808b 0x116130804480e7) (w 0x6fc08282d907f1 0x1f6294800f030a 0x6040d880d903a9 0x2ce1a7803700fa)) (q (w 0x36600283a90711 0x5ac06c84e7053d 0x3dc0228187000a 0xcbc32c40118022) (w 0x40d582fa808b 0x1974082c5f501b3 0x442bc865f0cc2 0xe7c0be81b8829f))) (q (q (w 0xf1c1b5836f0742 0xcbc2ae41918782 0x64e1ef80010356 0x1a7c0c983530cb1) (w 0x148c27286a50322 0x17d4000844d07be 0x3dc32d8693029e 0x197c30785410af2)) (q (w 0x190438a85990abe 0x15e20c8c0110cc2 0x416330865d020a 0x6ac156812500c9) (w 0x53c1a586590bea 0x442bc86610322 0x1964199807a829f 0x5f41ca8355090a)))) (q (q (q (w 0x18c4129825702f6 0xadc1b780890782 0x194c2cc860f06d6 0x101c27285230d4a) (w 0xbc1ac863082f7 0x1a7c1a9865902a6 0xf8c222845902f6 0x196c34985f50002)) (q (w 0x157c32f854101ee 0x5f6008865d0e2a 0x42412382f306f1 0x7c40a9819b05c2) (w 0xd3c3184191805e 0xaec191832d0322 0x111422c80cf0c82 0x1ea43bc8523098e))) (q (q (w 0xf8400084070936 0x64632e834b0cb2 0x17d40c8834d0cad 0x44320854102fa) (w 0xfe40d085dc82fb 0x17541038391065a 0xbc31883590cae 0x1384376842902a6)) (q (w 0xf943578407088a 0x646000865f019e 0xbc1b784970335 0x18c405586570d3e) (w 0x64432c835506a6 0x6462a080f70d26 0xe1c0b783910a1d 0x1bb4080808b02d6))))))) (q (q (q (q (q (q (w 0x33c1f2802f080e 0xd3c28f86590c62 0x40c8865b0696 0x1c540a7817d0bea) (w 0x442a0865f0c82 0x17ec0f885f0829f 0x152c1f1853682fb 0x64e1f185568323)) (q (w 0xd4c32b41b98ace 0xf942ab41f38cb2 0x3e417141f98ac6 0x5a207cc2bb0646) (w 0x8561568201824a 0x61c2bc85f50356 0x4432c8661029e 0xd4c1a5815484af))) (q (q (w 0x53c12b80f7030e 0x4067819482ab 0x19641f085f502d6 0x196c349865d030e) (w 0x3dc0a78155000a 0x97413a41958022 0xf5c26d828308fa 0x3a411782f30672)) (q (w 0xec15b836d041e 0x10c425384e1007a 0x66c24f84990e36 0x18c4055802f03e2) (w 0x65418c835503e6 0x61c07b85410d26 0x197432086530c1e 0x554002865b07ce)))) (q (q (q (w 0x852074c011029e 0x19842bc81ab030e 0x18c20aac0110bea 0xd4c1aa843d005e) (w 0x15042fa80010696 0x6540aa8658832b 0x3a40938011029e 0x151a074c14f030e)) (q (w 0x49e06783830222 0x1a6439d80f90d5d 0xf6c197820709c2 0x3ae075822a81f3) (w 0x53e04485b90091 0x133a0aac32f040d 0x116c36981a5059a 0x1a7c0444195865e))) (q (q (w 0x120c13341a58e1a 0x22c2d2831c841f 0x6bc1c9832f0576 0x171c2e785c5035f) (w 0x172c2e481430b9a 0x81c35386ac842b 0x38c12c8236845f 0x1a4434486830a9a)) (q (w 0x8ba071c65f0c9e 0x196432b832f0726 0x8be330865d0cb6 0x17f4302832f0bfd) (w 0x324277800101de 0x7143918109045e 0x38e0e2810901c6 0x5bc064819d09dd))))) (q (q (q (q (w 0x67600085f481df 0x3bc330865d0b72 0x180a077c72302de 0x1c8c077865f03c2) (w 0xd41ad80c901c6 0xb3c2fa40e381d2 0x42ff85fb0a6e 0x3bc37885f281df)) (q (w 0xd542a941e18002 0xd5c071422f8866 0x392071c0e9006a 0x15ca0a7c089029e) (w 0x162c2fa853701ce 0x18042ff85f70bda 0x412073c0010c0a 0x1c8c06480e709de))) (q (q (w 0x8de197811c81cf 0x1a4434486830f3e 0x68439180e70cbe 0xa1411b40c98192) (w 0x17cc30285ff0bea 0x7b2073c0010bfa 0x18042fa82850726 0x68400085f30c0a)) (q (w 0x7b4117810483db 0xedc1aa863c820b 0x435784ad0d12 0x41432f84330c06) (w 0x3a40e380e30192 0x181408e85f48193 0x3a40e340e38002 0x4760a78300820b)))) (q (q (q (w 0x46c380801b0609 0x59a00dc37d0232 0x3bc00d81310206 0x3a4064872306fa) (w 0x115200dc1c30212 0x180c2a6800107be 0x6c32f86910d12 0x3a41be835b0e46)) (q (w 0x32605385f48037 0x1ada0a7c3570579 0xbd40d281c78d76 0x196a0f6c7230112) (w 0x1c8c0f6822f8f3e 0x7b43cf865e83db 0x5bc39180c90002 0x3a41be814f038a))) (q (q (w 0x684073401b8036 0xdf41ab80010c06 0x1982073c01b01d2 0x82432c41ed8f3e) (w 0x7b435785150f3e 0x195a104c7230342 0x82411741c7838e 0xd5c0a780e70e46)) (q (w 0xd6c00d80e906fa 0x6e08280e906fa 0x198432c869f01f1 0x197432d86570cbe) (w 0x14740b340e78022 0x3e627081250d32 0xaec197836b03fe 0x172c2e382f50726)))))) (q (q (q (q (q (w 0x50c2e685cf0b8a 0x4240e180e70b92 0x826349865a820b 0x852073c01101ce) (w 0x1a7c25142158a4e 0x196c32f86610726 0x8de054822f8cba 0xf41e1805b0781)) (q (w 0x13ac27184310d4a 0x151201ec24f056e 0x94202dc6770222 0x42409b836702aa) (w 0x8520aac1190236 0x552073c10501ce 0x108c3808251099a 0x41608c811b01ee))) (q (q (w 0xcbc0ff80f9040d 0x17ec1c982bb05ea 0x181430085ff0bfa 0x1a840e340f98002) (w 0x81c19a804482ab 0x1abc270815505ea 0x1240114045857a 0x11434786850cfa)) (q (w 0x4940fa87d90116 0x131c3d4874b0212 0x3e40b482bd0a46 0x124c11340458212) (w 0x32c06882f9087e 0x134c1b5832104a6 0xc6c09d84bd09c2 0x4226832f062e)))) (q (q (q (w 0x5b42a682bb037a 0x1a2433d86030d06 0x1a342d6866d0d22 0x42408d8119008a) (w 0x17ea022c0e7057a 0x18042ff85fd035e 0x167c17240cb8002 0x632073c16b0116)) (q (w 0x6840658523098e 0x3e417d868681f3 0x32c35785150056 0x39a015c1a1057a) (w 0x18140008523098e 0xaf4345867d0092 0xcbc28a83f08093 0x1a243018683037a))) (q (q (w 0x684024802b0d1a 0x11400d82bd038a 0xdf400882368057 0x116015816f0036) (w 0x81c056801f00d9 0x139417183210646 0x142c09e86990e76 0x37410d82a50a06)) (q (w 0xbd419782bb01e2 0x17f42fd84230726 0x181430085ff0bee 0x8ba00fc2bd0002) (w 0x4741c98567052a 0xaf435785030786 0xaec37187bc8093 0xbd4024868f0d0a))))) (q (q (q (q (w 0xa0c29184c70036 0x11407b801f023a 0x5bc15e8181030a 0x47435086a30056) (w 0xaf402280f7003e 0xac0c2818102de 0xcbc0ac8580803f 0x18f2015c1bd0a2a)) (q (w 0xac341404586ba 0x1a3434886890c06 0x442fa401f803e 0x17d2015c00106fa) (w 0x42ab80e3052a 0x1b629883ec8093 0x4140e281a10091 0x430285fd065e))) (q (q (w 0x7c26f83eb0056 0x7140d0806c8093 0xcbc1038109015b 0x198426081ec8197) (w 0x8ec32c40e3857a 0x145407180cb0ac6 0x137c02486af09c2 0x12a024c01f057a)) (q (w 0x12e06781950352 0x12c0a183eb026d 0x42d0837b0212 0x13942698515015a) (w 0x113419784450d5e 0x19f42fd86750002 0x7c15e84df0092 0x12e0d5806c8093)))) (q (q (q (w 0x1e7a036c35d01c1 0x17fc000865b0d46 0x322024c2bd0092 0x9ac00f40ad82de) (w 0x123415640498092 0x12c2c040c98356 0x415e86af0a2a 0x1a24341832f0c06)) (q (w 0x137c00f80490d22 0x1261ab837c803f 0x6c007c355001d 0xe5c137404b803e) (w 0x2b6056804a8197 0x40248011045d 0x12c0b7801f015a 0x12fc04785848093))) (q (q (w 0xe842438485083e 0xf0c1248297051e 0x183c2cc850d01ba 0xc142af869f0c62) (w 0x1abc28181550ca6 0xdec22684e50d7a 0x5bc18c85f507be 0x2a41aa81850302)) (q (w 0xdf4008801b0096 0x196c00f804906ae 0x7c1ab837d0022 0xd5c1be80110cc2) (w 0x4432f401b803e 0x7c1ab804986fa 0x44330401b8036 0x614034401f8b9e)))))))) (q (q (q (q (q (q (q (w 0x19641ac82a68097 0xd4c104865b0bea 0x198400d837d0022 0x6c1ad837d0022) (w 0x1a622c81528037 0x7c32e80d90af1 0x1241be80110bea 0x15e406486588093)) (q (w 0x4426f85f5003e 0x12400d834b06fa 0x24200fc01b069a 0xd4400f4049830a) (w 0x70c065401b8036 0xa3c0ed87bc803f 0xdbc15b8331041a 0x81c28682bb02a6))) (q (q (w 0x157c32c85410d3e 0x197432b865f0ca6 0xdf410485f50cb6 0x116426384e5053a) (w 0x2a42228523080e 0x9cc00881c502de 0x7c14e837d01d2 0x196434f8022811f)) (q (w 0x131c32d865d0cae 0xac0b585230116 0xdf4008808f037e 0x75403e402b853a) (w 0xac1aa819f003e 0x7e00d837d01d2 0xac1aa819f00f9 0x7c0d8837d01d2)))) (q (q (q (w 0x1cc074401f8036 0x7e00d801f06fa 0x3e1be80e9001e 0x109401783910079) (w 0x157c18285410d3e 0x82432d865f0c62 0xd540078181030a 0x6c1be8011003e)) (q (w 0x7e09282ac801f 0xae00081e10c05 0x6da01ec06d0d6d 0x401584230212) (w 0x1a7c084817a80db 0x157c2a081b103aa 0xc1432d865d0cbe 0x6d4391806d007a))) (q (q (w 0x3c024829d0036 0x454076841880db 0x155c2fa85370226 0x17fc2fb858b0bf6) (w 0x405e802b0c06 0x3c1ab806c8057 0x1adc048826480db 0x184401c407d81c2)) (q (w 0x55c391802b00fa 0x1541ae81b501ee 0x1b4007835709be 0xe6435b40398036) (w 0x692036c0a701c2 0x196c32f865907ca 0xd5c1ae806d0bea 0x3dc0ab87230056))))) (q (q (q (q (w 0xae01c816f001e 0xe6081873d068d 0x1b621183e307f9 0x19e403ec3e30bf5) (w 0x17d41f1865c811f 0x2b61f185fe814f 0xf8c30140bd8d0e 0x32e08480ee8193)) (q (w 0x1aa4125835d0be1 0x17d421181b502de 0x6dc2ab86030bf6 0x6c00086030196) (w 0x6d2065c00f0092 0x195c182850d02de 0x92c02240d98f3e 0x6da022c65f0d6e))) (q (q (w 0x20c0d881810072 0x32c022804901b2 0xf201cc01b001e 0xe42ff865b0002) (w 0xe60078357053a 0xf62fa83e50cb1 0x3c1ab80730071 0xaa007c01b0056)) (q (w 0x7a007c00f01a6 0x61400381690342 0x17d432a80b3062a 0x6c074834b0cb2) (w 0xd441be8011001e 0xbc0a9400f801e 0x111422c82090a82 0xf9400083590c62)))) (q (q (q (w 0x7cc1be80110bea 0x3c16e837d0022 0x3c1a6800f06b6 0x6e0bb85f0801f) (w 0x5f200fc3e30be1 0x18fa015c09d07be 0x74413d403987be 0x126144855a808b)) (q (w 0x4ca039c20304fd 0xef42c7409d83a6 0x3412582a90a42 0x18c4208863c8167) (w 0xc14208816c8197 0x5fc208865881a7 0x366006837d019e 0x18fa071c1d709bd))) (q (q (w 0x1792073c631081a 0x1982074c677012a 0x18c2076c33b0216 0x13f2077c00d09ba) (w 0x3427940f181ea 0x40e006827481f3 0xac2082c00d0569 0x34367410b801a)) (q (w 0x45600682b28227 0x9e208ec00d055d 0x3413b4137801a 0x54e006823e827b) (w 0x8f20aac00d0481 0x341214177801a 0x5f6006879e82f7 0x1aba0c6c00d0d51)))))) (q (q (q (q (q (w 0x342224195801a 0x6960068522833f 0x101a0d4c00d0d99 0x3436241af801a) (w 0x7460068628838f 0x1c6205ac00d0169 0x340de41d5801a 0x50e0068142837b)) (q (w 0x163a0edc00d0d6d 0x3435f41e1801a 0x7ce00684e883db 0x10220fac00d0d69) (w 0x341be41ff801a 0x81e006831a8407 0xab2106c00d0899 0x342244215801a))) (q (q (w 0x4a600681288437 0x12420a2c00d0289 0x3426c4227801a 0x37e00680de845f) (w 0x420c7c00d031d 0x341644011801a 0x8ee006850c846f 0x222114c00d0451)) (q (w 0x340074089801a 0x1a1c002868e801b 0x1ee2007c413081a 0xc340c58117061a) (w 0xe1a03fc00500fe 0x4c427d411783a6 0xa3414984868263 0x8f614c827c83a7)))) (q (q (q (w 0xa8211fc0010c01 0x2d2120c6250cd6 0x77c1504243819e 0x1044007868c8493) (w 0x25409583c4801f 0x137a127c3ff07f6 0x13940d7425385d2 0x2e0f5800a84af)) (q (w 0x6ba0f3c18903cd 0x6543d5425d89a6 0xf74130c32f0816 0x45612c811484cb) (w 0xd1a133c24b0209 0x1742135c0830766 0x49c1cd42738002 0x7d2093c0ff0202))) (q (q (w 0x74424a4275881a 0x40c0ec825f038e 0xf9438d84a503d2 0x7c408281db095a) (w 0x97419341c78002 0x3cc1fb834883a3 0x2d609580b481e7 0x76629581790a99)) (q (w 0x7a609b842705f9 0x72c0e783210c39 0x87e10f831284bb 0xa7412fc0cf0435) (w 0x63213bc6010d02 0x1dcc1e942798496 0x1cc432b427f89e2 0x384055865a850b))))) (q (q (q (q (w 0x594208801081c3 0x6140c0830502da 0x17ec1ef867c82cb 0xa3e05d816a851b) (w 0x150432c802f0171 0x10442fa42938bea 0x39a0bfc17f01b2 0x4da065c0cb000a)) (q (w 0xa96143829780a6 0x6ec2da835d08ed 0x440ce42a78002 0xa9c1b9827307fe) (w 0x18da0cec47706ba 0xd7431c863f04c2 0x7140a781a106ae 0x53427d8119036a))) (q (q (w 0x5a40ee809b0722 0x61c1dd819d02d6 0xf9412f409b801a 0x7761d38212829f) (w 0x1a4c02f808b029d 0x17d4006818702d6 0x18c40a180110cb6 0x67404d81430022)) (q (w 0x7141fa859080bf 0x3b204dc0bb013e 0x17c394805f066e 0x53e394805e813f) (w 0x9bc0d980270fa5 0xd6407683a904a2 0x27c02f863906ba 0x111a109c14f030e)))) (q (q (q (w 0xea4137837509fe 0x53c04f8631030e 0x84e02f82130826 0xda4130c3b305fd) (w 0xd5c1ae8187036a 0x3b40a7809f0426 0x27e1a7805f80be 0x15320a7c6eb0019)) (q (w 0x42109c5410822 0x50c04f86310196 0x17c1a8805f033a 0x1d616c807480bf) (w 0x1405f82ed043d 0x61c227844706ea 0xfec14e82bd001a 0x14dc1f28546813f))) (q (q (w 0x87e0dd86c8817f 0x59208ac4130229 0x104c1334165830e 0x2e600080b884cf) (w 0x67211bc413046d 0x104407c4017802e 0x9ce206817c81f3 0x8ea059c4110165)) (q (w 0x60c021423b881e 0x60e18584de8087 0xa9e30e83e50bd9 0xe2c0bc839101f1) (w 0x27c1bf829d05e2 0xaf414e86d9050e 0x1e2156c03d03f2 0x7f41504079840a))))))) (q (q (q (q (q (q (w 0xe3c13d804509be 0xab40048709057a 0xa02022c29d013e 0x5e407c407980f2) (w 0xe441bf803d03f2 0x27c022838b0506 0x1b641784045853a 0x116022829d057a)) (q (w 0xd0c0b280f30389 0x27e0a783510696 0x6cc012c2a30049 0x27c0a783510696) (w 0x11443748196813f 0x5ac0d0808b0202 0xffc04f8165038a 0x1a0c006860301b2))) (q (q (w 0xd442e680990696 0x117a04fc05f046a 0x3e63588169065a 0x1543bc868d0576) (w 0x48407e816d08a2 0x4240e081c3023e 0x17c11a8099013e 0x3642e6867b07fe)) (q (w 0x137c341800d0c06 0xd340a783510696 0x366394800c813f 0x1de407c409f813e) (w 0x3f432e84510576 0x137c0bf865900aa 0x6041a686570696 0x150401781090362)))) (q (q (q (w 0x50c02f814f036e 0xffc04f841106a2 0x10442fa80d9001a 0x9202ac09f001a) (w 0xd2c0d98343023e 0x34208830506a2 0x3640a78055013e 0x22c1008292804b)) (q (w 0xc3c1bc821d018a 0x4840d080f30542 0xd2c0128185000e 0x195430883510286) (w 0x340a783ff0822 0x1e02f809f01b2 0x360038187051d 0xc12012c7bf000d))) (q (q (w 0xc0b340558086 0x61c1dd844309f6 0x61c01f4003800e 0x28c02a403f800e) (w 0x70405d803f0246 0x156003818702d6 0x6dc0d9809b09f5 0x5a40b580550fa6)) (q (w 0x3b400381870776 0xbc2a040558826 0x1c19b80028137 0x2ee087811c813f) (w 0x27c0d9803f0389 0x1ce201fc007030e 0x110c01f87db0fde 0x188c00381870776))))) (q (q (q (q (w 0x17f201fc0ed00aa 0x10c137405580ce 0x1c0c38027001a 0x10e0518024804f) (w 0x19e2a08693096d 0x40d7809f8dda 0xa7c32d85f5014e 0x80c01280110116)) (q (w 0x6cc001804b007e 0x1c0c381b70fa6 0x6cc001809100be 0x1c0c387d3036e) (w 0x12c02180268097 0x97a048c3a90087 0x77414e86590116 0xc1a980250366))) (q (q (w 0x442fa80010122 0x3401380430406 0x12c084803f000e 0x404f820c801b) (w 0x196c02f808b0bea 0x3401a80110cc2 0x1c0c3816b007e 0x92c19781d4804f)) (q (w 0x123c25d858d0942 0x3402f859b0c5a 0xd5c01380250142 0x9d4262400d804e) (w 0x4fc330402583b6 0xd6017854e804f 0xfe003818702d1 0x49405c834b0581)))) (q (q (q (w 0x6841b083bb007e 0x1401a86050fa6 0x10e02f8007001a 0x42025c34b0019) (w 0x4941494091881a 0x1f4c0d0805f007e 0x2442fa8001000e 0x10e025808b0086)) (q (w 0xbcc32b828505c5 0x534057865d060e 0x131c025803f0262 0x401780ff08a6) (w 0x61c1dd85f50a82 0xc084808b00be 0x10c006811f0242 0x8c390404b800e))) (q (q (w 0x4c4057800f05e6 0x61c1dd8685007e 0x3fc22984c706c2 0x4840018091006a) (w 0x1c0068005023e 0x441ff808b0212 0x10c025834b00be 0x1c0c3816b001a)) (q (w 0x7c41e4819a8007 0x340018222800f 0x360bc81f28007 0x460a982c70155) (w 0x9e201fc4d502a5 0x7c4081404382f2 0x17e23086388097 0xa0c09b80530371)))))) (q (q (q (q (q (w 0x17441f185e68123 0x204042806c813f 0x12b413340a1810e 0xa0c04880a7094a) (w 0x7c41a986788123 0x902048c29d0122 0xd2c14e40a38536 0x24400185e68157)) (q (w 0x28c05584f50d0e 0xd5c0a140918866 0x7c41a985fa8147 0x92c14e83fb0df6) (w 0x14c21980050bfe 0x28414c84f50372 0xc04f85ef0506 0xa8c053809107c6))) (q (q (w 0xd5400d40918866 0x24614e8091015f 0x3162f783e30c49 0xa741798141015d) (w 0x2bc0c483d8815f 0xfe434b832d017a 0x10cc04883b3053a 0x2be05384330362)) (q (w 0x31405082a10865 0xd0436b822a8143 0x642062c433053a 0x5ac04f40d9805e) (w 0x364003808b012a 0x3141e5827d09ea 0x6c1ab824b0286 0xc44047835500da)))) (q (q (q (w 0xbcc05380a10612 0x2bc048829d0806 0x4441e74007817a 0x100c0c88115005e) (w 0x31c00d80a7017a 0x1b420180d50286 0xa741aa829d015e 0x2bc03683410456)) (q (w 0xf5c0c5829d0866 0x10cc0028091000e 0x6e0d685ea800f 0xaf4201802f0145) (w 0x141a582bc811f 0x27e00180088123 0x45c15082d5070d 0x1582050c007074e))) (q (q (w 0x12c09e85e100a6 0x1c19482388097 0xe9c0188374815f 0xdb408880be8063) (w 0xd6c16981430496 0xcb420183fb06b2 0x12cc27280070aee 0xb1426f809f0f32)) (q (w 0x14140f181f90472 0xf405081df0122 0x2be0038577015e 0x74003818b01e1) (w 0x2840f181b307ee 0x1c0508031015e 0x15ac1ef8556800f 0xc601c85f0803b))))) (q (q (q (q (w 0xe600383550579 0x116407f81110a9d 0x100c01a83b70972 0xa34001801b012a) (w 0x100c1ab83530286 0x2441ef815b057a 0x1c01c8031004e 0xac140809e8037)) (q (w 0x1c6c0aa81eb06a6 0xc412583b7095a 0x23c29b402b857a 0x56c01c80310056) (w 0x1c013801b0122 0x14dc1ef854e800f 0x18e40a286768037 0xbc08881448057))) (q (q (w 0x7dc04b82e68063 0x864118825a806b 0x23e12681da8073 0x246208840d0581) (w 0xaa204bc3dd0351 0x1e409940a18516 0x2e005815480f3 0x4ba00ac0150059)) (q (w 0x5e40c6402d841e 0x2f604a8678815f 0x8d411f82eb03e9 0xd4c07240bf801e) (w 0x3141a58686818b 0x41425886a5078e 0xbac2b3829502f2 0x3c11a80030bce)))) (q (q (q (w 0x2fc003868d053a 0xd5431d40bf8cba 0x2f413b40c5817e 0x44432e800f06b2) (w 0x2f600185e7047e 0x31405e834f0d0d 0x152c2e580bf0c76 0x9d205fc35d017b)) (q (w 0x1a3c11f865d05d6 0x3561448296818b 0xf9c21980bf0189 0x14165868c817f) (w 0x2ac05f868f047e 0x3c12c81f48157 0x1a1c11f829d0cba 0x2f41ab854b0156))) (q (q (w 0x2ae0638106801f 0x159205ec239001d 0x10442098569000a 0x176a05fc40d0ad6) (w 0x157a062c5e50826 0xc431840bf817e 0x195c2ed85410cb6 0x1792018c0e10b7e)) (q (w 0x4e206cc56500a6 0x5fc00283830826 0x104c04840e58406 0x103418f40918cb2) (w 0x33c07b80e50bea 0xbc01540e58122 0xae11a85e50a92 0x3ce182840d0b61))))))))) (q (q (q (q (q (q (q (q (w 0x3e632b840d0cf9 0x14315840d0c1d 0x19c4206865281ff 0x41620885408207) (w 0x43e2a7840d0a81 0x48e10f869d04a9 0xc2ed840d0bd5 0x4c62b88122825f)) (q (w 0x4de0978053017d 0x7ac09b82810011 0x3c0f382f305ca 0x1b9c26381630262) (w 0x4bc10f809508a6 0x6240a6830701f2 0xc1ff86eb01e6 0x47c0908109024a))) (q (q (w 0x5d401080628263 0x1604026805100ae 0x764313866d0b5a 0x5743a98411017e) (w 0x114422984390dce 0x1cac08483ff01f6 0x14609d8003000a 0x25402bc34d0e65)) (q (w 0x14395812500a2 0xc07280910262 0x244098800501a6 0x146090811f01ca) (w 0x14001834d0895 0x18c1ff855880c7 0x49400180050e56 0x1ba4052406381ca)))) (q (q (q (w 0x1d4c0af813788ca 0xfec03184110bea 0x1cac084812507fe 0x24409880050006) (w 0x3b4028c05101ca 0x774135813480c7 0x18c02880030e52 0xbc082809880a3)) (q (w 0x57423486ed0202 0xd3c39980cb012a 0xc39583ff069a 0x5bc09280e5000a) (w 0x22031c051038a 0x11b40af8053047a 0x8e415c832309ae 0x1c1c08b8233065a))) (q (q (w 0xffc1fd83a70aee 0x314048816f024a 0x4d439480bf0006 0x524072800300c6) (w 0x3b2031c051038a 0x43c01780e7069e 0xffc3a1409980c6 0x45e1a680f8820b)) (q (w 0x4bc04c8105012a 0x3940e2816f01da 0x1460318051024a 0x18e1ba81830471) (w 0x2662fa84110c05 0x4162fa840d0c09 0x8e426f81d701e9 0x3b40d98135074e))))) (q (q (q (q (w 0x3d60a580030e52 0x146028800303f5 0x1bac028838f00fd 0xe3a098c2dd09be) (w 0x4d616e84df00a2 0x39e017834f01cd 0x4d4007812b0172 0x2540d08091021e)) (q (w 0x4e608b8105025e 0xf4c1c8824f0209 0x2440f3800f0576 0x714084834d01f2) (w 0x4bc09c86eb0312 0xeac1c6413d81ca 0x4f41798123001e 0x4241a684df01f2))) (q (q (w 0x1440728189038a 0x4e409786eb0122 0x4fe028838c827b 0x3fc0b7820b0209) (w 0x3cc07c811f038a 0xd841bd807f069a 0xeec09781030122 0x1fe09e81390dd6)) (q (w 0xc029827d0011 0x39c08040f9825e 0x3e40b084690dda 0x5bc05f813f079a) (w 0x3cc08f81c5021e 0xb7404a813109be 0x4bc37580e507fe 0x1fc007813d0272)))) (q (q (q (w 0xe3c007407f822e 0x8c20b80b681cf 0x34a011c3fb0256 0x32a079c1b30362) (w 0x12740cd40cb869e 0x40401c84570012 0xde41238213005e 0x8d41ff81c50186)) (q (w 0xd3439980950242 0xe600180050e56 0x40422886e90bb9 0xffc1fd8213005e) (w 0x30e001872b012a 0x1cca07cc02f0425 0x2640d0834d0186 0x1407280cb0072))) (q (q (w 0x4d402b403980fe 0xc92061c07f000a 0xc8a01fc3fb007e 0x25415d81010eae) (w 0x15c07fc3ff07f6 0xcb4061800f01f2 0x24406580e50072 0xc03f80050e56)) (q (w 0x1ccc07f80e68073 0x24402880e509be 0x1fc00280030e56 0x93c04c4057869a) (w 0x1ccc15d83f90722 0xc3958091069a 0x154400780e50212 0x15c196811f01a6)))))) (q (q (q (q (q (w 0xe407980cb01f2 0x712061c07f000a 0xdc1fc80d302a2 0xde1bd800501e6) (w 0x30c01b8065001d 0xe407c8057065a 0x32c03f800500a2 0xdc0c58728806f)) (q (w 0x1bc0524039838a 0x18c40088057844a 0x23404981a706b2 0xdc062809107f6) (w 0x1ba430786530006 0x3f422b849d08a2 0xffc07b84130d26 0x1b64007401181ca))) (q (q (w 0x1b9c0088065867a 0x1a4c06e80fd08a6 0xffc20983050bea 0x31402880e501ee) (w 0xdc394826b0006 0x460e2816f0072 0xc06280650e51 0x18e402b81fe80cb)) (q (w 0x24c074835901c2 0x1ba43738065011a 0xfec07e845108a6 0x5bc02880e507fe) (w 0x71400180c50122 0x94406e86210cce 0xdc394826b0072 0x641ce870480af)))) (q (q (q (w 0x68c0238061028e 0x1e403d81d3001e 0x88420d8415083a 0x6621a8003044a) (w 0x127c023c4290149 0x13400480190452 0xffc1fd815f01b2 0x169c05f8003018a)) (q (w 0x6632d86210cce 0x8942bb832d007d 0xfe095806f001e 0x2dc11281a30e8d) (w 0x13424c847302a6 0xffc1fd815f0032 0x169c05f8003018a 0xfc09b86210cce))) (q (q (w 0x3a41ac80e10746 0x5bc07283fb0126 0x71400180c50122 0x94406e86210cce) (w 0x434394826b0072 0x19200cc0370a92 0x15c00c81270d36 0xffc008857f0bfe)) (q (w 0x71401b816f00a2 0x17fc20985f48023 0x6409580a48033 0x1ca406281dd001e) (w 0x1ba401b800307f6 0xffc08480fd08a2 0xdc076801101ca 0xe601b80ec8023))))) (q (q (q (q (w 0xfe38b825306e9 0x15e12884130609 0xc2c070800b0745 0x126c07e805b06b2) (w 0x11d404580950dda 0x3c09580b70172 0x6402b818b007e 0xffc1fd8091018a)) (q (w 0xdc02880e50006 0xe40d881b30342 0x2e01b87290022 0x17fa008c0370e51) (w 0x19dc38b800f0416 0xbc31c835909be 0xeec33386210a92 0x1de41b183228073))) (q (q (w 0x3c22882850246 0x137c32b8717043e 0x1504017863106b2 0x3dc1fd84130d26) (w 0x244005805101ca 0x440768003018a 0x5bc01c403f806e 0x2440058051038a)) (q (w 0x3b401f8003018a 0x11ca01cc0370022 0x8c05b82f304fe 0x6840df80190256) (w 0x31407283fb0072 0x3c15d800301d2 0x24402884df0e2e 0xbc31c83590cee)))) (q (q (q (w 0x2c00880ed0a92 0x17fa011c03f006e 0x9142808391049e 0xbcc26382e703d6) (w 0x42407d812308a6 0x1c5c00782bb0046 0xd6426f80e90cee 0x188c2a4802f0c72)) (q (w 0x314076803f0cd2 0xffc00580110122 0xdc02880e50006 0x195c20986768017) (w 0x18c420986388023 0xe9c07180f08047 0x104c30840378e2e 0xebc17f40398c46))) (q (q (w 0x1460c48056807f 0x14202dc34b0015 0x30402b40518316 0xa64030c73907ae) (w 0xb641a0833f00a2 0x16c01c80ed0016 0x14403080ec80cb 0x10941e6827c80c3)) (q (w 0x2c07681c500a2 0xa64066406f80b6 0x15c39b82490e6e 0x3b40d981b100a2) (w 0x2c1a9805b0072 0xa6c075806080f3 0x1bc03285770542 0x3b401c80790e0e))))))) (q (q (q (q (q (q (w 0x18e2030c00b00b6 0x38401884130056 0x2402d80f70212 0x2ea015c00300c2) (w 0x1b8407080310826 0x7140b7833d08d6 0x4404a83550056 0xc00480c501ee)) (q (w 0xe9c00780610032 0x3b40d9800b084a 0xae005835300b6 0x111c1ba82d50fdd) (w 0x14407680390472 0x17a015c05b0056 0x2c20982a506aa 0x14c0b1846b0952))) (q (q (w 0x4ac1ff8009017e 0x18400c802b001e 0x16c0628011012a 0xd54018402b8006) (w 0x2400580f70056 0xd4c02d80610006 0xd2c394402b8016 0x1ca2005c00b0056)) (q (w 0xffc005814306a2 0xcf404581068057 0xc06284f708da 0xc61ff800b0286) (w 0xe0415d835b0021 0x5bc1fd83910062 0x2c0a18119036a 0x14062812b07fe)))) (q (q (q (w 0x104c31840318006 0x7a402dc1f100be 0xd1414c800900a6 0x3141ad83f90022) (w 0xac00280390006 0x50c0da816f010a 0x2fc14183ff0016 0xffc005814306ba)) (q (w 0x1af402d82e08073 0x2402982fd08d2 0xc4c15d821704f6 0xf44179835b0022) (w 0x31400780310072 0x6d40b780190122 0x844002835d017e 0x2c0a1802b0006))) (q (q (w 0x118c1c3403187fe 0x50c0158031074e 0x13da018c3ff0016 0xe4415d8381008e) (w 0x4ac1ad80d70022 0x31c03a8577001e 0x8441fd80830062 0x3141ff800b0286)) (q (w 0x1400c80910006 0x9ac02b40318056 0x2c0a182110062 0xd5c015800507fe) (w 0xc61ff800b0286 0xe61ff800b0145 0xf4c179859f05c1 0xe041c884750d7a))))) (q (q (q (q (w 0x4ac1fd847309e2 0x2441ad80110576 0x20401b800f0a22 0x50c0d0803901ea) (w 0x15c02883ff0016 0x6c40d9802b000a 0x89401140478062 0x1054068832706ba)) (q (w 0x1ac0b883a509f2 0x98c029871305fa 0x2fc0238009006a 0x1b9c2788385039a) (w 0x11d423986bd09a6 0xf9c00183fb0a22 0xaec09583bb0342 0x2c0a1835b0022))) (q (q (w 0xdc007809107fe 0x3d40d980570102 0xc40d8802b000a 0x1406240118072) (w 0x4600880030e56 0x26400880050031 0x50c1a880ed0022 0xdba005c3ff0016)) (q (w 0x14da008c00b04ae 0x3a00cc5f1005e 0x2c08540238586 0xc600583c68057) (w 0xfb201ac00b06d9 0x2c37d40378016 0x11e005817c8073 0x67a028c00b0329)))) (q (q (q (w 0x2c0d240578016 0x17e00581a880b7 0x6f2030c00b035d 0x2c0ed40658016) (w 0x4e1bd801280df 0x7b203ac00b06dd 0x1c5c00740798016 0x20e284800e80ff)) (q (w 0x7ba046c00b03e9 0x4cc007409186f6 0x26600582148127 0x4a2051c00b0435) (w 0x2c11340b98016 0x2fe005822e8177 0x222060c00b01bd 0x2c0ac40898016))) (q (q (w 0x29e1bd80a68187 0x3a036c37b00d9 0x1c94007409d813a 0x2d600580b4818b) (w 0x71a065c00b03a1 0x2c01240cd8016 0x3460058242804b 0x25a047c00b011d)) (q (w 0x18c007400b8016 0x3e01f800e80c7 0x34201fc70f0b11 0x42fd40978256) (w 0xbcc3e1803681a3 0x12cc27283b1065e 0x16a01bc4af0dfe 0x93408e40d389e2)))))) (q (q (q (q (q (w 0x429b819d0bea 0x199404c814281af 0x21428d835506ba 0x4b40958081010e) (w 0x3662fc80030bbe 0x3761a883b70cd1 0x50c04c832b0cc9 0x31c06c863301ba)) (q (w 0x15c2568429016e 0x1b409580650342 0xb6416a812d0e0e 0xc28d85f90bbe) (w 0x1b60408087010a 0xaec22d835d0285 0x834269812d08ba 0x19a403685f90b62))) (q (q (w 0x21c00180850a36 0x2cc33740998102 0x264319851b085a 0x20403685b10006) (w 0x2ce3348087010a 0x2cc16d828304cd 0x2c37080990c66 0x21428d86690b62)) (q (w 0xc040806d010e 0x146c15486688017 0x1b40438085085a 0xb6c14180030102) (w 0x2641aa86328133 0x199204cc00b0cca 0xaa2059c00b06aa 0x21c042842d0a36)))) (q (q (q (w 0x18cc001806d0102 0xbda05bc6690166 0x16740b983bf08fe 0x10b405085df0c26) (w 0x21c042851b0b62 0x138428185ab0102 0x1b404885f900ca 0x18cc1258003025a)) (q (w 0x2dc14886690166 0x198a050c0990cde 0x140c050853306a6 0x264337809100ca) (w 0x17e4096800b0cca 0x2e2005c06d0cd2 0x96c01783790212 0xb5c0f281e30a86))) (q (q (w 0x100400185df05b2 0xd2c33283dd069a 0x214040806d0b62 0x8d41a885c3010e) (w 0xd3c00540658016 0x2e32a80650c66 0x1e2032c6f70061 0x162424484bb012a)) (q (w 0x1e6005829880db 0x69a005c00b0541 0x40a18003069a 0xd3c04d86308103) (w 0x50c32c80810ea2 0xd44000805708b2 0x992040c5f5007a 0x197c03f86610356))))) (q (q (q (q (w 0x4ac04183910a66 0x118c0008611024a 0x29203fc35b0cae 0x1fc0ae808b0156) (w 0x10a402d86e70d4a 0x15e400085db00ae 0x196c00185f5007a 0x81a03fc6590102)) (q (w 0x17d403f80010212 0x150432c80810cb6 0x20e330835d0c62 0x8420d80290075) (w 0x13419980b100f6 0x5417e8035067a 0x1b9c270813b001e 0x1440088305085e))) (q (q (w 0x46c08c805f00b6 0x432d80e10212 0xf42fa808100fe 0x15041ae86310106) (w 0x183c2cc85790abe 0xc2ed86590ca6 0x46c13083048023 0x176c3a9816f036a)) (q (w 0x5604080110006 0x540e281a10181 0xc2ed801102de 0x18c18240158bea) (w 0x2043a98015001e 0x5bc00185db036a 0xdc40f0400f8022 0x6ac32d80e104ca)))) (q (q (q (w 0x19642fa80810002 0x15e4007866102de 0x4400185db0ea6 0x32a007c04f046a) (w 0x73c0e58203019e 0x17b40008319054e 0x73c1f187748023 0x561f180d3039a)) (q (w 0x860bd802f0a71 0xd2c30e83510021 0x73c0e487688053 0x132c24e8020806b) (w 0x24c0118619006a 0x16dc0ab81cb0392 0x6ec00a80110c3a 0x183a00ac5ed0b6e))) (q (q (w 0xd5430e40218d2a 0x4600a86070022 0xd5c12e401586ba 0x134c170817706ca) (w 0x16c03084c70936 0x440e781cb0392 0x186400080150c0e 0x82011c0290c42)) (q (w 0x189c3de84cb093a 0x7242f68023000e 0x188430c81cf0396 0x5600a86070052) (w 0x4600a835b0021 0x4600880030ba5 0x180c2fd80430bfd 0x6742fa85d10aae)))))))) (q (q (q (q (q (q (w 0x81403b40158002 0x8638880450502 0x8e00183510555 0x1e2014c0030555) (w 0x17bc01180150546 0xa4001835b0002 0xdc06b403584fa 0xd5c14185fd0bea)) (q (w 0x17fc0ce840307aa 0xde05480230002 0x5600180230029 0xd6c00a8013006d) (w 0xa400080350c0a 0x15425940138342 0x3842fa83b706ae 0x8d400981c50212))) (q (q (w 0x2a401185ff033a 0xa400080350c0a 0x5c1ad80d08027 0x155c2fa828700a6) (w 0x8c2ff82ab0012 0x4c00180010ba2 0x10c11b85b28003 0xaaa009c2f5052a)) (q (w 0x24a00ac00306b6 0x54000801789be 0xc15583570006 0x5617a80308003) (w 0x1ac038822d0b41 0xa600080568047 0x57a018c2870239 0x40b140358002)))) (q (q (q (w 0xee0008046806f 0x17a023c00100a1 0x4037404d8002 0x146000808c809f) (w 0x8ea02ac0010145 0x404440578002 0x17e000827280b7 0x332030c00104e9)) (q (w 0x403340118022 0x96000802480c7 0x1b2033c001011d 0xc01940018002) (w 0x18f40bc855a8067 0x76414a805a80d7 0x69c02a405b8a9a 0x17d4034802880db))) (q (q (w 0x18a034c659007a 0xd4c0104063834e 0x92c06d80508043 0x118c33f86370126) (w 0x1be001835106ba 0x9c2038c0030125 0x151a03bc28304fa 0x11c25680770226)) (q (w 0x1de003834f0cfe 0xcf401b80590055 0x19d404980950256 0x158c00185e309be) (w 0x11b402384ad0bfa 0x1c03782030052 0xd341db867e806f 0x18dc02384ad006e))))) (q (q (q (q (w 0xea01bc00700ee 0xdc341803b852a 0x8400b40598ac6 0x14c324805901b6) (w 0x5e2b180030bc6 0xd423586e10055 0xa540bc8045024a 0xdc34180170076)) (q (w 0x5e00185e30ac6 0x1a42008c0110071 0x18f2010c60307be 0x5c32c402b8092) (w 0xde03280d4802f 0x18f4035802b0029 0x14200ac6390c6a 0x18c101402b81c2))) (q (q (w 0xd4020802c8073 0x1a2016c26900ba 0x80c1048541005e 0xd61ae8202805f) (w 0x17fc29b84810225 0x17fc08a85368077 0x10606d804d0dc2 0x10406d80970069)) (q (w 0x30a020c355002e 0x9640304045865e 0x1262ff86050a6e 0x11612c80450a9d) (w 0x17d400780970405 0xd5400b80db0082 0x1f202cc02b0083 0x3240c9804306a6)))) (q (q (q (w 0x164003801f015a 0xd5c101401f8082 0xd4c1ab80388087 0x29c01484590006) (w 0x10400f865b0c62 0x7c06d8058803f 0xbe01786308073 0x10400f8039001e)) (q (w 0x180c00685fa803f 0x11ba006c5570a6e 0x13402786e1076e 0x2743ca800a8073) (w 0x460f880108017 0x5e4029802d0df1 0x4402585610cf6 0x1a6435280150046))) (q (q (w 0x12c421b846d094a 0x1c8c08e84b9095a 0xe4008c00b013e 0xd540708003001a) (w 0x44033400d803e 0x18e42ff85490d46 0xd5400180e1001a 0x1c015400d803e)) (q (w 0x361aa8353001a 0x4602780610981 0xa3401080af0039 0xbd402d40118022) (w 0x96400d854d0a56 0x17a008c0110d76 0x440ad868b0d46 0xaa006c353001a)))))) (q (q (q (q (w 0x36006800706aa 0x27c39181f1006d 0xc1aa80ef0016 0x195c3a9865f0abe) (w 0x15a005c65b0d3e 0x195c005802705a2 0xd4c3a9865f0cb6 0x18c422c80628017)) (q (w 0xd5c1aa80290406 0xc005800706a6 0x2e00f800d0cb6 0x2c006c4df00e1) (w 0x1b8405f4011803e 0x640c74015809a 0xf94169803b0736 0x80c1ac80e1002a))) (q (q (w 0x44005801706b6 0x314141804e8023 0x137c1ac80e105d2 0x44003800b017a) (w 0x4542964015803e 0x9ea00cc04d0dc2 0x94027828305de 0xc0498019008a)) (q (w 0x6602385150092 0x1a2c030835901c1 0x7c00a800d0032 0x44003800b002e) (w 0x1b41ac802e801b 0x8242fa8017019e 0x2c01e800f0406 0xd2c005c003001a)))) (q (q (q (w 0x3e1a7800a801b 0x3c02686e10175 0x24a002c00b000a 0x137c001800501b6) (w 0x9340304005801a 0x4630285370be2 0x24a00ac0cf0445 0xaf40088015016a)) (q (w 0xc26f800f000a 0xd3400680170016 0xd2c04040058016 0x4a002c00b000a) (w 0xd4c2f0400b81ee 0xd2c2f2400b8016 0x175c02185550016 0x142ed853506aa))) (q (q (w 0x1c028400b8006 0x175c126800b0bd2 0x178c29a85db06aa 0x2003c0050006) (w 0x2405e82df00e6 0x17a4141807500aa 0x9b408981110062 0xd42f281990066)) (q (w 0x11c25684e1069e 0xf942aa85350bb6 0xc00285e10ba2 0xd64003831909be) (w 0x3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072783),(1,183),(2,55),(3,106),(4,14362787926),(31,14429503542),(40,8188076112),(47,68727664812120),(57,118761685901447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 5 s2253857 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (w 0xa1c0048073007d 0x42f5805f0506 0x15542e8800707ca 0x600180050bb6) (w 0x1c2e883e500a1 0x14d400085d7049a 0x180050bb6 0x0)) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 5 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h59 h79 h80 h95 h96 h101 h105 h109 h119 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u110 := (R (R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111) u125 125)
  have u77 := (R (R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111) u125 125)
  have u46 := (R u110 Z2329 110)
  have u13 := (R u77 Z618 77)
  have u73 := (R u109 (R u79 (R u77 Z657 77) 79) 109)
  have u69 := (R u109 (R u79 (R u77 Z659 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z660 77) 79) 109)
  have u75 := (R u80 (R u79 (R u77 Z751 77) 79) 80)
  have u71 := (R u80 (R u79 (R u77 Z752 77) 79) 80)
  have good : Claims4 f s2253857 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1789,(R u63 Z3239 63),(R Z4062 u93 93)⟩,⟨(R u82 Z909 82),(R (R (R (R Z2222 u75 75) u105 105) u111 111) u123 123),Z3633,Z4159⟩,⟨(R Z1155 u55 55),Z2664,Z3854,(R Z1155 u55 55)⟩,⟨(R u96 Z1421 96),(R Z2934 u59 59),(R Z3959 u78 78),(R u96 Z1421 96)⟩⟩,⟨⟨Z249,Z1855,Z3331,Z4095⟩,⟨Z960,(R u110 (R u109 Z2361 109) 110),Z3704,Z960⟩,⟨(R u96 Z1226 96),(R Z2721 u55 55),Z3882,(R u96 Z1226 96)⟩,⟨Z1500,Z2978,Z4005,Z1500⟩⟩,⟨⟨(R u1 Z415 1),(R Z1983 u55 55),Z3491,(R Z4115 u112 112)⟩,⟨(R u82 Z1009 82),Z2513,Z3774,(R u82 Z1009 82)⟩,⟨(R u18 Z1299 18),Z2788,(R (R Z3909 u72 72) u112 112),(R u18 Z1299 18)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z3092 u59 59),Z4026,(R u96 (R u80 Z1646 80) 96)⟩⟩,⟨⟨(R Z591 u16 16),Z2074,Z3566,(R Z4140 u112 112)⟩,⟨(R u18 Z1083 18),(R (R Z2615 u55 55) u59 59),Z3826,(R u18 Z1083 18)⟩,⟨(R Z1366 u59 59),Z2859,(R Z3934 u76 76),(R Z1366 u59 59)⟩,⟨(R u98 Z1736 98),(R u63 Z3135 63),Z4044,(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1799,(R u63 Z3265 63),Z4080⟩,⟨(R u82 (R Z916 u66 66) 82),Z2233,Z3642,Z4163⟩,⟨Z1182,Z2681,Z3861,Z1182⟩,⟨(R u96 Z1433 96),(R (R Z2960 u123 123) u125 125),Z3984,(R u96 Z1433 96)⟩⟩,⟨⟨Z304,(R Z1877 u45 45),Z3339,Z4100⟩,⟨Z967,(R u63 Z2390 63),Z3722,Z967⟩,⟨Z1247,(R u119 Z2727 119),Z3886,Z1247⟩,⟨Z1509,Z2994,Z4010,Z1509⟩⟩,⟨⟨Z472,Z2014,Z3498,Z4119⟩,⟨Z1025,Z2539,Z3789,Z1025⟩,⟨(R u82 Z1316 82),Z2804,(R Z3914 u72 72),(R u82 Z1316 82)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3111,Z4030,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R (R Z697 u16 16) u46 46),(R u34 Z2125 34),Z3577,Z4146⟩,⟨(R u18 Z1095 18),(R u119 Z2621 119),Z3831,(R u18 Z1095 18)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R Z2880 u55 55),(R Z3938 u76 76),(R (R (R Z1390 u75 75) u95 95) u123 123)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3182,Z4048,(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),Z1824,(R u63 Z3270 63),(R Z4086 u112 112)⟩,⟨Z926,Z2240,Z3661,Z4167⟩,⟨Z1192,Z2693,Z3866,Z1192⟩,⟨Z1454,Z2965,Z3992,Z1454⟩⟩,⟨⟨(R Z322 u15 15),(R u110 (R u98 Z1942 98) 110),Z3399,(R Z4105 u112 112)⟩,⟨(R u18 Z974 18),(R (R Z2458 u16 16) u46 46),Z3760,(R u18 Z974 18)⟩,⟨Z1265,Z2756,(R Z3899 u72 72),Z1265⟩,⟨(R u96 Z1539 96),Z3003,Z4016,(R u96 Z1539 96)⟩⟩,⟨⟨Z520,Z2025,Z3538,Z4123⟩,⟨Z1043,(R u34 (R u18 Z2560 18) 34),Z3803,Z1043⟩,⟨(R u82 Z1329 82),(R u127 (R u119 Z2841 119) 127),(R Z3921 u76 76),(R u82 Z1329 82)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z3118 u123 123) u128 128),(R Z4034 u93 93),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R u110 (R u98 Z2160 98) 110),Z3591,Z4151⟩,⟨(R u82 Z1115 82),(R Z2644 u123 123),Z3837,(R u82 Z1115 82)⟩,⟨Z1397,(R u119 Z2886 119),(R Z3944 u78 78),Z1397⟩,⟨Z1763,(R Z3201 u46 46),(R Z4053 u93 93),Z1763⟩⟩⟩,⟨⟨⟨Z159,(R u98 Z1836 98),Z3319,Z4091⟩,⟨Z938,Z2252,Z3683,Z938⟩,⟨(R u96 Z1210 96),Z2700,Z3875,(R u96 Z1210 96)⟩,⟨(R Z1470 u13 13),Z2971,(R Z3999 u112 112),(R Z1470 u13 13)⟩⟩,⟨⟨Z365,Z1969,Z3452,Z4110⟩,⟨(R u18 Z986 18),Z2488,Z3764,(R u18 Z986 18)⟩,⟨(R (R Z1287 u73 73) u93 93),Z2778,(R Z3904 u72 72),(R (R Z1287 u73 73) u93 93)⟩,⟨(R u63 Z1568 63),Z3017,Z4021,(R u63 Z1568 63)⟩⟩,⟨⟨Z575,Z2031,Z3543,(R Z4136 u112 112)⟩,⟨(R (R Z1074 u69 69) u93 93),(R u98 (R u82 Z2586 82) 98),Z3810,(R (R Z1074 u69 69) u93 93)⟩,⟨Z1342,(R u127 (R u119 Z2849 119) 127),(R Z3927 u76 76),Z1342⟩,⟨(R u34 Z1723 34),(R Z3123 u128 128),Z4039,(R u34 Z1723 34)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z2195 u59 59),Z3606,Z4155⟩,⟨Z1140,Z2654,Z3842,Z1140⟩,⟨Z1404,(R Z2911 u128 128),(R (R Z3952 u78 78) u112 112),Z1404⟩,⟨Z1768,(R (R Z3225 u125 125) u128 128),(R Z4058 u93 93),Z1768⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1790,(R u63 Z3240 63),(R Z4063 u93 93)⟩,⟨(R u82 Z910 82),Z2223,Z3635,Z4160⟩,⟨(R u119 Z1162 119),Z2665,Z3858,(R u119 Z1162 119)⟩,⟨Z1424,(R Z2935 u59 59),Z3981,Z1424⟩⟩,⟨⟨Z261,Z1862,Z3333,Z4096⟩,⟨Z961,(R u110 (R u109 Z2363 109) 110),Z3706,Z961⟩,⟨(R Z1231 u72 72),(R Z2722 u55 55),Z3883,(R Z1231 u72 72)⟩,⟨Z1506,Z2990,Z4006,Z1506⟩⟩,⟨⟨(R u1 Z421 1),(R Z1984 u55 55),Z3493,Z4116⟩,⟨(R u82 Z1011 82),Z2525,Z3784,(R u82 Z1011 82)⟩,⟨(R u18 Z1303 18),Z2794,(R Z3911 u72 72),(R u18 Z1303 18)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z3093 u59 59),Z4027,(R u96 (R u80 Z1649 80) 96)⟩⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),Z2080,Z3572,Z4142⟩,⟨(R u18 Z1087 18),(R (R Z2616 u55 55) u59 59),Z3828,(R u18 Z1087 18)⟩,⟨(R Z1367 u59 59),Z2870,(R Z3935 u76 76),(R Z1367 u59 59)⟩,⟨(R u98 Z1737 98),(R u63 Z3137 63),Z4045,(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u34 Z1802 34),(R u63 Z3266 63),Z4081⟩,⟨Z917,Z2235,Z3644,Z4164⟩,⟨Z1185,Z2682,Z3862,Z1185⟩,⟨(R u96 Z1438 96),(R (R (R Z2961 u105 105) u123 123) u125 125),(R Z3985 u93 93),(R u96 Z1438 96)⟩⟩,⟨⟨Z306,Z1905,Z3341,Z4101⟩,⟨Z970,(R u63 Z2399 63),Z3756,Z970⟩,⟨Z1248,(R (R Z2751 u101 101) u125 125),(R (R Z3895 u72 72) u76 76),Z1248⟩,⟨Z1510,Z2995,Z4012,Z1510⟩⟩,⟨⟨(R (R (R (R Z507 u66 66) u73 73) u76 76) u78 78),Z2019,Z3500,Z4120⟩,⟨Z1032,Z2541,Z3791,Z1032⟩,⟨(R u82 Z1319 82),(R u127 (R u119 Z2834 119) 127),(R Z3915 u72 72),(R u82 Z1319 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3112,Z4031,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R u110 (R u98 Z2154 98) 110),Z3578,Z4148⟩,⟨(R u82 Z1103 82),(R u119 Z2626 119),Z3832,(R u82 Z1103 82)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R Z2881 u55 55),(R Z3939 u76 76),(R (R (R Z1392 u75 75) u95 95) u123 123)⟩,⟨Z1746,(R Z3198 u46 46),Z4049,Z1746⟩⟩⟩,⟨⟨⟨Z141,(R u98 Z1826 98),(R u63 Z3272 63),Z4088⟩,⟨Z934,Z2241,Z3665,Z934⟩,⟨Z1198,Z2696,Z3868,Z1198⟩,⟨Z1456,Z2966,Z3994,Z1456⟩⟩,⟨⟨Z354,(R u110 (R u98 Z1948 98) 110),Z3428,Z4107⟩,⟨(R u18 Z981 18),(R (R Z2459 u16 16) u46 46),Z3761,(R u18 Z981 18)⟩,⟨(R (R Z1282 u73 73) u93 93),Z2757,(R Z3900 u72 72),(R (R Z1282 u73 73) u93 93)⟩,⟨(R u96 Z1541 96),Z3004,Z4017,(R u96 Z1541 96)⟩⟩,⟨⟨Z522,Z2027,Z3539,(R Z4133 u112 112)⟩,⟨Z1044,(R u34 (R u18 Z2561 18) 34),Z3806,Z1044⟩,⟨(R u82 Z1332 82),(R u127 (R u119 Z2843 119) 127),(R Z3922 u76 76),(R u82 Z1332 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z3119 u123 123) u128 128),Z4036,(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z2170,Z3593,Z4152⟩,⟨(R u82 Z1120 82),Z2647,Z3839,(R u82 Z1120 82)⟩,⟨Z1398,(R u119 Z2889 119),(R (R Z3945 u78 78) u93 93),Z1398⟩,⟨Z1764,Z3221,(R Z4054 u93 93),Z1764⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u98 Z1837 98),Z3325,Z4092⟩,⟨Z948,Z2257,Z3684,Z948⟩,⟨(R u96 Z1213 96),Z2706,Z3878,(R u96 Z1213 96)⟩,⟨(R Z1471 u13 13),Z2972,(R Z4000 u112 112),(R Z1471 u13 13)⟩⟩,⟨⟨(R Z377 u16 16),Z1971,Z3458,Z4111⟩,⟨(R u82 Z997 82),Z2499,Z3765,(R u82 Z997 82)⟩,⟨Z1288,Z2779,(R Z3905 u72 72),Z1288⟩,⟨(R u63 Z1571 63),Z3071,Z4022,(R u63 Z1571 63)⟩⟩,⟨⟨Z585,(R (R Z2059 u72 72) u112 112),Z3546,(R Z4137 u112 112)⟩,⟨(R (R Z1075 u69 69) u93 93),(R u98 (R u82 Z2587 82) 98),Z3813,(R (R Z1075 u69 69) u93 93)⟩,⟨Z1343,(R u127 (R u119 Z2850 119) 127),(R Z3928 u76 76),Z1343⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u63 Z3125 63),(R Z4041 u112 112),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3613,Z4156⟩,⟨(R Z1151 u55 55),Z2655,Z3847,(R Z1151 u55 55)⟩,⟨Z1410,Z2912,(R Z3955 u78 78),Z1410⟩,⟨Z1777,(R u63 Z3232 63),(R Z4059 u93 93),Z1777⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z1792,(R u63 Z3246 63),(R Z4064 u93 93)⟩,⟨(R u82 Z912 82),Z2229,Z3639,Z4161⟩,⟨(R u119 Z1168 119),Z2673,Z3859,(R u119 Z1168 119)⟩,⟨(R u96 Z1425 96),(R Z2938 u59 59),Z3982,(R u96 Z1425 96)⟩⟩,⟨⟨(R (R (R (R Z295 u66 66) u69 69) u72 72) u78 78),Z1868,Z3335,Z4098⟩,⟨Z963,(R (R u110 (R Z2381 u78 78) 110) u112 112),Z3716,Z963⟩,⟨Z1235,(R Z2724 u55 55),Z3884,Z1235⟩,⟨Z1507,Z2991,Z4008,Z1507⟩⟩,⟨⟨Z460,(R (R (R Z2006 u71 71) u101 101) u111 111),Z3495,Z4117⟩,⟨Z1021,Z2537,Z3786,Z1021⟩,⟨(R u18 Z1306 18),Z2799,(R Z3912 u72 72),(R u18 Z1306 18)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z3094 u59 59),Z4028,(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R Z2086 u45 45),Z3574,Z4144⟩,⟨(R u18 Z1089 18),(R (R Z2619 u55 55) u59 59),Z3829,(R u18 Z1089 18)⟩,⟨Z1369,Z2871,(R Z3936 u76 76),Z1369⟩,⟨(R u98 Z1740 98),(R u63 Z3139 63),Z4046,(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u34 Z1810 34),(R u63 Z3267 63),Z4082⟩,⟨Z922,Z2236,Z3654,Z4165⟩,⟨Z1188,Z2691,Z3863,Z1188⟩,⟨Z1449,(R (R Z2962 u105 105) u123 123),(R Z3986 u93 93),Z1449⟩⟩,⟨⟨Z307,(R u34 Z1911 34),Z3390,Z4102⟩,⟨(R u18 Z971 18),(R Z2456 u46 46),Z3758,(R u18 Z971 18)⟩,⟨Z1256,Z2753,(R (R Z3896 u72 72) u78 78),Z1256⟩,⟨Z1519,Z2997,Z4013,Z1519⟩⟩,⟨⟨Z515,Z2020,Z3517,Z4121⟩,⟨Z1037,(R u34 (R u18 Z2551 18) 34),Z3799,Z1037⟩,⟨(R u82 Z1323 82),(R u127 (R u119 Z2837 119) 127),(R Z3916 u72 72),(R u82 Z1323 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3113,Z4032,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2157 98),Z3579,Z4149⟩,⟨(R u82 Z1107 82),(R u119 Z2627 119),Z3833,(R u82 Z1107 82)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R Z2883 u55 55),(R Z3942 u78 78),(R (R (R Z1393 u75 75) u95 95) u123 123)⟩,⟨Z1751,Z3199,(R Z4051 u93 93),Z1751⟩⟩⟩,⟨⟨⟨Z146,(R u98 Z1827 98),Z3317,Z4089⟩,⟨Z935,Z2242,Z3670,Z935⟩,⟨Z1201,Z2697,Z3873,Z1201⟩,⟨Z1465,Z2968,Z3995,Z1465⟩⟩,⟨⟨Z359,Z1958,Z3434,Z4108⟩,⟨(R u18 Z983 18),(R Z2460 u16 16),Z3762,(R u18 Z983 18)⟩,⟨(R Z1283 u93 93),Z2767,(R Z3901 u72 72),(R Z1283 u93 93)⟩,⟨(R (R Z1551 u78 78) u93 93),Z3015,(R Z4018 u93 93),(R (R Z1551 u78 78) u93 93)⟩⟩,⟨⟨(R Z534 u15 15),Z2028,Z3540,(R Z4134 u112 112)⟩,⟨Z1053,(R u98 (R u82 Z2577 82) 98),Z3808,Z1053⟩,⟨Z1337,(R u127 (R u119 Z2846 119) 127),(R Z3923 u76 76),Z1337⟩,⟨(R u34 Z1719 34),(R (R Z3120 u123 123) u128 128),Z4037,(R u34 Z1719 34)⟩⟩,⟨⟨(R u82 (R u65 Z862 65) 82),(R Z2191 u59 59),Z3594,Z4153⟩,⟨Z1126,Z2652,Z3840,Z1126⟩,⟨Z1402,(R u119 Z2892 119),(R Z3948 u78 78),Z1402⟩,⟨Z1765,(R u110 Z3222 110),(R (R Z4056 u93 93) u112 112),Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u98 Z1838 98),Z3327,Z4093⟩,⟨Z951,(R (R Z2271 u76 76) u112 112),Z3686,Z951⟩,⟨(R u96 Z1217 96),Z2707,Z3880,(R u96 Z1217 96)⟩,⟨(R Z1472 u13 13),Z2975,Z4002,(R Z1472 u13 13)⟩⟩,⟨⟨(R Z378 u16 16),(R Z1979 u55 55),Z3488,Z4112⟩,⟨(R u82 Z998 82),Z2511,Z3771,(R u82 Z998 82)⟩,⟨(R u18 Z1293 18),Z2781,(R Z3906 u72 72),(R u18 Z1293 18)⟩,⟨(R (R Z1574 u15 15) u32 32),Z3085,Z4023,(R (R Z1574 u15 15) u32 32)⟩⟩,⟨⟨(R Z588 u16 16),Z2067,Z3553,(R Z4138 u112 112)⟩,⟨Z1076,Z2594,Z3817,Z1076⟩,⟨(R Z1363 u59 59),(R u127 (R u119 Z2852 119) 127),(R Z3929 u76 76),(R Z1363 u59 59)⟩,⟨(R u98 Z1731 98),(R u63 Z3126 63),Z4042,(R u98 Z1731 98)⟩⟩,⟨⟨(R u82 Z906 82),(R (R (R (R Z2219 u75 75) u105 105) u111 111) u123 123),Z3620,Z4157⟩,⟨(R Z1153 u55 55),Z2656,Z3848,(R Z1153 u55 55)⟩,⟨Z1414,Z2919,(R Z3956 u78 78),Z1414⟩,⟨Z1780,(R u63 Z3235 63),(R Z4060 u93 93),Z1780⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z1795,(R u63 (R (R Z3247 u55 55) u59 59) 63),Z4079⟩,⟨(R u82 Z914 82),Z2230,Z3641,Z4162⟩,⟨(R (R Z1176 u71 71) u95 95),Z2678,Z3860,(R (R Z1176 u71 71) u95 95)⟩,⟨(R u96 Z1427 96),(R (R (R Z2959 u105 105) u123 123) u125 125),Z3983,(R u96 Z1427 96)⟩⟩,⟨⟨Z303,(R Z1874 u45 45),Z3337,Z4099⟩,⟨Z966,(R u63 Z2388 63),Z3719,Z966⟩,⟨Z1236,(R Z2726 u55 55),Z3885,Z1236⟩,⟨Z1508,Z2992,Z4009,Z1508⟩⟩,⟨⟨Z471,Z2011,Z3496,Z4118⟩,⟨Z1023,Z2538,Z3787,Z1023⟩,⟨Z1311,Z2802,(R Z3913 u72 72),Z1311⟩,⟨Z1659,(R Z3096 u59 59),Z4029,Z1659⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R Z2089 u45 45),Z3575,Z4145⟩,⟨(R u18 Z1094 18),(R (R Z2620 u55 55) u59 59),Z3830,(R u18 Z1094 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2872,(R Z3937 u76 76),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1742 98),Z3177,Z4047,(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u34 Z1815 34),(R u63 Z3269 63),(R Z4085 u112 112)⟩,⟨Z924,Z2239,Z3656,Z4166⟩,⟨Z1189,Z2692,Z3864,Z1189⟩,⟨Z1452,(R (R (R Z2964 u105 105) u123 123) u125 125),Z3991,Z1452⟩⟩,⟨⟨Z310,(R u34 Z1924 34),Z3397,Z4103⟩,⟨(R u18 Z972 18),(R (R Z2457 u16 16) u46 46),Z3759,(R u18 Z972 18)⟩,⟨Z1260,Z2755,(R Z3898 u72 72),Z1260⟩,⟨Z1520,Z2998,Z4014,Z1520⟩⟩,⟨⟨Z516,Z2021,Z3536,Z4122⟩,⟨Z1038,(R u34 (R u18 Z2557 18) 34),Z3801,Z1038⟩,⟨(R u82 Z1325 82),(R u127 (R u119 Z2840 119) 127),(R Z3917 u72 72),(R u82 Z1325 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3117,Z4033,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2158 98),Z3585,Z4150⟩,⟨(R u82 Z1109 82),(R u119 Z2632 119),Z3835,(R u82 Z1109 82)⟩,⟨Z1394,(R Z2884 u55 55),(R Z3943 u78 78),Z1394⟩,⟨Z1752,(R Z3200 u46 46),(R Z4052 u93 93),Z1752⟩⟩⟩,⟨⟨⟨Z158,(R u98 Z1828 98),Z3318,Z4090⟩,⟨Z937,Z2243,Z3680,Z937⟩,⟨(R Z1203 u32 32),Z2699,Z3874,(R Z1203 u32 32)⟩,⟨Z1469,Z2969,Z3996,Z1469⟩⟩,⟨⟨Z360,Z1960,Z3439,Z4109⟩,⟨(R u18 Z985 18),(R (R Z2461 u16 16) u46 46),Z3763,(R u18 Z985 18)⟩,⟨(R (R Z1286 u73 73) u93 93),Z2768,(R (R Z3902 u72 72) u93 93),(R (R Z1286 u73 73) u93 93)⟩,⟨(R u63 Z1566 63),Z3016,Z4020,(R u63 Z1566 63)⟩⟩,⟨⟨Z568,Z2030,Z3542,(R Z4135 u112 112)⟩,⟨(R Z1071 u93 93),(R u98 (R u82 Z2583 82) 98),Z3809,(R Z1071 u93 93)⟩,⟨Z1341,(R u127 (R u119 Z2847 119) 127),(R (R Z3924 u76 76) u93 93),Z1341⟩,⟨(R u34 Z1720 34),(R (R Z3122 u123 123) u128 128),Z4038,(R u34 Z1720 34)⟩⟩,⟨⟨(R u82 (R u65 Z864 65) 82),(R Z2193 u59 59),Z3596,Z4154⟩,⟨Z1129,Z2653,Z3841,Z1129⟩,⟨Z1403,Z2897,(R Z3950 u78 78),Z1403⟩,⟨Z1766,(R u110 Z3223 110),(R Z4057 u93 93),Z1766⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u98 Z1839 98),Z3328,Z4094⟩,⟨Z952,(R (R Z2275 u76 76) u112 112),Z3688,Z952⟩,⟨(R u96 Z1223 96),Z2720,Z3881,(R u96 Z1223 96)⟩,⟨(R Z1473 u13 13),Z2977,Z4003,(R Z1473 u13 13)⟩⟩,⟨⟨(R u1 Z408 1),(R Z1982 u55 55),Z3489,Z4113⟩,⟨(R u82 Z1000 82),Z2512,Z3773,(R u82 Z1000 82)⟩,⟨(R u18 Z1297 18),Z2787,(R Z3907 u72 72),(R u18 Z1297 18)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z3091,(R Z4025 u112 112),(R u96 (R u80 Z1644 80) 96)⟩⟩,⟨⟨(R Z590 u16 16),Z2068,Z3560,(R Z4139 u112 112)⟩,⟨(R u18 Z1081 18),Z2604,Z3823,(R u18 Z1081 18)⟩,⟨(R Z1364 u59 59),(R u119 Z2855 119),(R (R Z3931 u76 76) u112 112),(R Z1364 u59 59)⟩,⟨(R u98 Z1735 98),(R u63 Z3128 63),Z4043,(R u98 Z1735 98)⟩⟩,⟨⟨(R u82 Z907 82),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3632,Z4158⟩,⟨(R Z1154 u55 55),Z2657,Z3849,(R Z1154 u55 55)⟩,⟨(R Z1420 u32 32),(R Z2933 u59 59),(R Z3957 u78 78),(R Z1420 u32 32)⟩,⟨Z1781,(R u63 Z3236 63),(R Z4061 u93 93),Z1781⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=5) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 5 217 checked1 prog2 ready2)
