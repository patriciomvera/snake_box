import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 155655) (lf 97318524493969) (lf 128658297348258) (lf 136350046027806)) (node (lf 114910844559501) (lf 1414163272303001642) (lf 132506722107568) (lf 15705227370)) (node (lf 102814874558603) (lf 963883583378350214) (lf 3178789) (lf 102814874558603)) (node (lf 1368103) (lf 1728595) (lf 3219847) (lf 1368103))) (node (node (lf 11208351879) (lf 63225878470707) (lf 136905372803303) (lf 105564793733166)) (node (lf 12013756563) (lf 106115557187741) (lf 139104664576181) (lf 136355146301546)) (node (lf 990878240020267148) (lf 129206509478091) (lf 3408183) (lf 990878240020267148)) (node (lf 15637749927) (lf 1745045) (lf 9664462864) (lf 15637749927))) (node (node (lf 13624270987) (lf 16443154611) (lf 130307900334283) (lf 105565599039546)) (node (lf 118208171548823) (lf 1581215) (lf 8121131065) (lf 118208171548823)) (node (lf 2080579601) (lf 14027432139) (lf 3408207) (lf 2080579601)) (node (lf 129205167022219) (lf 136353804878024) (lf 128653061865496) (lf 129205167022219))) (node (node (lf 25840603750411) (lf 828762948696850582) (lf 139104396091597) (lf 131954281152576)) (node (lf 828746454143238280) (lf 581699) (lf 139104597278908) (lf 828746454143238280)) (node (lf 352291) (lf 936862535504150670) (lf 3309923) (lf 352291)) (node (lf 1360113478899417126) (lf 68725987057755) (lf 136349911810076) (lf 1360113478899417126)))) (node (node (node (lf 1335431) (lf 106114751766673) (lf 958565) (lf 12886237248)) (node (lf 7674638247921714299016) (lf 12685107379) (lf 134156727894226) (lf 16913186940)) (node (lf 120407194820747) (lf 1646791) (lf 3326245) (lf 120407194820747)) (node (lf 127005338443943) (lf 133605361377491) (lf 3473789) (lf 127005338443943))) (node (node (lf 13356032135) (lf 133602810945683) (lf 136904835915945) (lf 102266795671606)) (node (lf 86321931657363) (lf 106115557138589) (lf 1135043461982863572) (lf 86321931657363)) (node (lf 990895282651824268) (lf 129206375243915) (lf 3391803) (lf 990895282651824268)) (node (lf 12416524425) (lf 14430134471) (lf 85772107743256) (lf 12416524425))) (node (node (lf 7453250302387237781643) (lf 12685058197) (lf 1062978719843958954) (lf 12483035194)) (node (lf 118208171532423) (lf 1499311) (lf 16712016057) (lf 118208171532423)) (node (lf 6509813777) (lf 14832771277) (lf 3391835) (lf 6509813777)) (node (lf 90673421238059478307651596) (lf 1558296054712647754) (lf 138548666662936) (lf 90673421238059478307651596))) (node (node (lf 96216999387275) (lf 136902151184567) (lf 1080994218401956012) (lf 1753155)) (node (lf 32437539397643) (lf 1745097) (lf 3187075) (lf 32437539397643)) (node (lf 1400995) (lf 1712209) (lf 3391851) (lf 1400995)) (node (lf 11879702699) (lf 139103053766861) (lf 100066161770526) (lf 11879702699)))) (node (node (node (lf 89070240874630) (lf 132504104607913) (lf 127558852821190) (lf 14631067738)) (node (lf 1204243) (lf 35738222026781) (lf 133605831098546) (lf 136354072559706)) (node (lf 8043618172539877081226) (lf 15638077641) (lf 3359023) (lf 8043618172539877081226)) (node (lf 127005338427527) (lf 981902380739747986) (lf 83572547584016) (lf 127005338427527))) (node (node (lf 110511187435657) (lf 6863008549520194945170) (lf 1080992019110232232) (lf 119858981978166)) (node (lf 954862087519248530) (lf 139101174472861) (lf 991347) (lf 954862087519248530)) (node (lf 1288046537603203086) (lf 129207314768011) (lf 3277117) (lf 1288046537603203086)) (node (lf 1400875) (lf 118211594469526) (lf 100065759117336) (lf 1400875))) (node (node (lf 112710479093899) (lf 3825655859) (lf 1941613) (lf 136351925076026)) (node (lf 10268893333) (lf 1581121) (lf 1711436585663037500) (lf 10268893333)) (node (lf 4362313745) (lf 15906480269) (lf 3318163) (lf 4362313745)) (node (lf 15906218155) (lf 121510733439179) (lf 102265050841116) (lf 15906218155))) (node (node (lf 113809185431687) (lf 106115288604825) (lf 1657386792527921200) (lf 128656685744206)) (node (lf 50031738740763) (lf 12027736542807803314182) (lf 3350935) (lf 50031738740763)) (node (lf 10773348927599370633250) (lf 62128917192721) (lf 3285391) (lf 10773348927599370633250)) (node (lf 62125695688749) (lf 139103053652125) (lf 113260301500446) (lf 62125695688749)))) (node (node (node (lf 10134560903) (lf 8855301943827497320616) (lf 127008761233574) (lf 16241680498)) (node (lf 14161191059) (lf 68723570860077) (lf 139104933028083) (lf 16241279072)) (node (lf 103914386137229) (lf 15638012041) (lf 3506479) (lf 103914386137229)) (node (lf 3288670247) (lf 16443416787) (lf 100065222246416) (lf 3288670247))) (node (node (lf 11476770955) (lf 4094107701) (lf 1630362445917470794) (lf 131953610063926)) (node (lf 87421443301523) (lf 9298023808194401697964) (lf 942135) (lf 87421443301523)) (node (lf 87421510402190) (lf 1053962173263995018) (lf 3547567) (lf 87421510402190)) (node (lf 129205167038635) (lf 14430052505) (lf 14362542104) (lf 129205167038635))) (node (node (lf 918828891648401546) (lf 3691307031) (lf 132507057873101) (lf 119859653066816)) (node (lf 101715094446217) (lf 12953559217) (lf 139104664527037) (lf 101715094446217)) (node (lf 6509764625) (lf 1504246261309063182) (lf 3514795) (lf 6509764625)) (node (lf 15906349229) (lf 120960977617050) (lf 119857237147676) (lf 15906349229))) (node (node (lf 114908697059469) (lf 9150449853405433594024) (lf 132506990739664) (lf 14631485530)) (node (lf 87421711769739) (lf 127007083520135) (lf 3547567) (lf 87421711769739)) (node (lf 1417385) (lf 132505178595473) (lf 3482023) (lf 1417385)) (node (lf 62125695688721) (lf 193520556802128) (lf 126454441230366) (lf 62125695688721))))) (node (node (node (node (lf 9518817198302440800262) (lf 132503030849705) (lf 827491) (lf 138549069316126)) (node (lf 114910844559497) (lf 1414163272303001626) (lf 1990771) (lf 16107880560)) (node (lf 120407060603019) (lf 1035941177416278150) (lf 3195173) (lf 120407060603019)) (node (lf 30239724216359) (lf 120410953392339) (lf 3375485) (lf 30239724216359))) (node (node (lf 13355835527) (lf 92487031301390908245950482) (lf 132506789404873) (lf 14362722350)) (node (lf 14161240211) (lf 103916399665309) (lf 134706483601589) (lf 136355548954736)) (node (lf 990895282651873428) (lf 113813212455051) (lf 3424567) (lf 990895282651873428)) (node (lf 12416589993) (lf 16443482325) (lf 126453501706256) (lf 12416589993))) (node (node (lf 11476885643) (lf 12685090997) (lf 130307900137643) (lf 113262180548666)) (node (lf 118207768879239) (lf 1532087) (lf 16712114409) (lf 118207768879239)) (node (lf 4362330137) (lf 14832738507) (lf 3490127) (lf 4362330137)) (node (lf 6862972516324592599178) (lf 117661972889752) (lf 131951596797976) (lf 6862972516324592599178))) (node (node (lf 25840603750407) (lf 1515577) (lf 139104396091565) (lf 133053792796736)) (node (lf 1269787) (lf 614467) (lf 139104060407996) (lf 1269787)) (node (lf 417827) (lf 114363102478478) (lf 3342691) (lf 417827)) (node (lf 1360113478899417102) (lf 68725718605853) (lf 10603487262) (lf 1360113478899417102)))) (node (node (node (lf 1204363) (lf 132504104607917) (lf 1892455) (lf 13825761358)) (node (lf 936845489248256140) (lf 103916399648939) (lf 134156727894194) (lf 14630518874)) (node (lf 120409073901723) (lf 15638012103) (lf 3211559) (lf 120409073901723)) (node (lf 127005875314855) (lf 120410953375891) (lf 3506557) (lf 127005875314855))) (node (node (lf 7305658333200028598407) (lf 133603213631667) (lf 136905372803273) (lf 105565330604086)) (node (lf 99516339658901) (lf 139101174472885) (lf 1117027414004367540) (lf 99516339658901)) (node (lf 1302559) (lf 129207314800843) (lf 3473723) (lf 1302559)) (node (lf 15637881001) (lf 14430134423) (lf 86871619387416) (lf 15637881001))) (node (node (lf 86321394720907) (lf 16443220149) (lf 129758144315562) (lf 126456320278586)) (node (lf 6715326495144419672198) (lf 1499295) (lf 136905574121656) (lf 6715326495144419672198)) (node (lf 6510092319) (lf 15906513101) (lf 3473755) (lf 6510092319)) (node (lf 11879686315) (lf 1558296054712647706) (lf 86871887822876) (lf 11879686315))) (node (node (lf 113809185431691) (lf 101717107875993) (lf 1135037413930401964) (lf 14362984526)) (node (lf 50031738724379) (lf 1745101) (lf 3195139) (lf 50031738724379)) (node (lf 1466531) (lf 62128917192783) (lf 3457387) (lf 1466531)) (node (lf 11879702695) (lf 121510733389981) (lf 102265185058846) (lf 11879702695)))) (node (node (node (lf 2617368583) (lf 132503030800529) (lf 127558852821158) (lf 1335392)) (node (lf 3422773267) (lf 68723839311931) (lf 2007157) (lf 15435874400)) (node (lf 86322065875085) (lf 14027399305) (lf 3408175) (lf 86322065875085)) (node (lf 127005875298439) (lf 1089990970819895442) (lf 85771570872336) (lf 127005875298439))) (node (node (lf 900812294652502150) (lf 8929061901273685835922) (lf 1117020816129196200) (lf 12214599734)) (node (lf 1237015) (lf 139100905971869) (lf 991335) (lf 1237015)) (node (lf 10671579287) (lf 1053962173398221003) (lf 3350935) (lf 10671579287)) (node (lf 58827831894059) (lf 16711868629) (lf 102264782405656) (lf 58827831894059))) (node (node (lf 95118293082253) (lf 3825655847) (lf 68727060930667) (lf 138550948364346)) (node (lf 101715094462601) (lf 4362575921) (lf 1711436585662906428) (lf 101715094462601)) (node (lf 6509797393) (lf 8707854109071898132620) (lf 3375457) (lf 6509797393)) (node (lf 12685025453) (lf 121510733439131) (lf 105563585773596) (lf 12685025453))) (node (node (lf 113810124972175) (lf 136902151184553) (lf 1657386792527724592) (lf 131955220676686)) (node (lf 50031738707987) (lf 118211393167559) (lf 3449251) (lf 50031738707987)) (node (lf 1384611) (lf 132505178595533) (lf 3375473) (lf 1384611)) (node (lf 62125695688745) (lf 1135028616763703500) (lf 14362591262) (lf 62125695688745)))) (node (node (node (lf 11208302727) (lf 1466419) (lf 1908841) (lf 16644333688)) (node (lf 10403111059) (lf 68723570860061) (lf 136905641320661) (lf 16643981408)) (node (lf 121508719730837) (lf 1663051) (lf 3522863) (lf 121508719730837)) (node (lf 7046897705) (lf 14295916693) (lf 105562780467216) (lf 7046897705))) (node (node (lf 13624254603) (lf 12416622771) (lf 1630362445917470762) (lf 133053121708086)) (node (lf 118207768879251) (lf 1581243) (lf 843831) (lf 118207768879251)) (node (lf 2080612377) (lf 1053962173398212746) (lf 3211591) (lf 2080612377)) (node (lf 129204227498123) (lf 16711868569) (lf 119856968712216) (lf 129204227498123))) (node (node (lf 1171471) (lf 11437233557518980268054) (lf 132507057873069) (lf 12885688384)) (node (lf 10268876937) (lf 12953526449) (lf 139104664395965) (lf 10268876937)) (node (lf 6510092313) (lf 1504246261309030414) (lf 3539297) (lf 6510092313)) (node (lf 15906218125) (lf 120960977551514) (lf 10469769244) (lf 15906218125))) (node (node (lf 97316511015049) (lf 1531963) (lf 132506990739632) (lf 1753184)) (node (lf 120407194837147) (lf 127008023109831) (lf 3383707) (lf 120407194837147)) (node (lf 1482921) (lf 132505178579089) (lf 3506545) (lf 1482921)) (node (lf 62126769446953) (lf 1859683) (lf 128653464518686) (lf 62126769446953))))) (node (node (node (node (lf 1138823) (lf 132504104607919) (lf 860261) (lf 12215148598)) (node (lf 792713258540826760) (lf 1414163272302936090) (lf 134706483716307) (lf 16242098290)) (node (lf 120409073885339) (lf 1646665) (lf 3260709) (lf 120409073885339)) (node (lf 30239724199943) (lf 133605092925651) (lf 3391869) (lf 30239724199943))) (node (node (lf 11208417415) (lf 133602945179827) (lf 132506789404841) (lf 11677728814)) (node (lf 14161436819) (lf 103916399599773) (lf 139104933028053) (lf 136355683172466)) (node (lf 990895282651873420) (lf 129207314784459) (lf 3522871) (lf 990895282651873420)) (node (lf 11879653513) (lf 14832803989) (lf 136349106503696) (lf 11879653513))) (node (node (lf 13624369291) (lf 12416622741) (lf 129758144512202) (lf 14362820666)) (node (lf 118209782161559) (lf 1532079) (lf 136905641238713) (lf 118209782161559)) (node (lf 6509813785) (lf 15906480331) (lf 3539279) (lf 6509813785)) (node (lf 1417261) (lf 136353670561944) (lf 133051108442136) (lf 1417261))) (node (node (lf 43433863667727) (lf 101717107974297) (lf 132507057627309) (lf 136352327729216)) (node (lf 32437673631771) (lf 811075) (lf 1139544861982818492) (lf 32437673631771)) (node (lf 811043) (lf 114363102445710) (lf 3342697) (lf 811043)) (node (lf 1360113478899384334) (lf 139103053766869) (lf 10940039198) (lf 1360113478899384334)))) (node (node (node (lf 1335435) (lf 132503030833297) (lf 128108608643271) (lf 1753123)) (node (lf 936845489248256136) (lf 12550824107) (lf 134156727763122) (lf 128657491050586)) (node (lf 8043618172539944263826) (lf 13490512009) (lf 3309863) (lf 8043618172539944263826)) (node (lf 127004935774343) (lf 133605092909203) (lf 3539325) (lf 127004935774343))) (node (node (lf 84122371432583) (lf 133602945163411) (lf 136905372803241) (lf 113261912113206)) (node (lf 117108525703317) (lf 106115557073053) (lf 1135041812513849524) (lf 117108525703317)) (node (lf 2080595983) (lf 120410416439435) (lf 3506491) (lf 2080595983)) (node (lf 15637749897) (lf 14430036119) (lf 10939990040) (lf 15637749897))) (node (node (lf 95117487743115) (lf 9002857885867424759956) (lf 1062978719843958954) (lf 128655343566906)) (node (lf 7896026205551422750854) (lf 1433759) (lf 2072701) (lf 7896026205551422750854)) (node (lf 4362313753) (lf 14027432077) (lf 3490139) (lf 4362313753)) (node (lf 12684992683) (lf 1558296054712582170) (lf 10940022812) (lf 12684992683))) (node (node (lf 87420906365063) (lf 106115288703129) (lf 1135039063399170220) (lf 119860592590926)) (node (lf 32437673615379) (lf 14228750536) (lf 3293443) (lf 32437673615379)) (node (lf 1859747) (lf 62127843434513) (lf 3506539) (lf 1859747)) (node (lf 11745452199) (lf 139103053766813) (lf 105563719991326) (lf 11745452199)))) (node (node (node (lf 4764852231) (lf 132504104607889) (lf 1044962122311188646) (lf 15704809578)) (node (lf 10403094675) (lf 33539064504349) (lf 68727597867123) (lf 15704342624)) (node (lf 103914386186389) (lf 1908937) (lf 3440943) (lf 103914386186389)) (node (lf 6715398561535624495238) (lf 1745107) (lf 86871082516496) (lf 6715398561535624495238))) (node (node (lf 1812062219) (lf 1482805) (lf 1117024664621220008) (lf 126456051843126)) (node (lf 30238650343447) (lf 139100905906333) (lf 991287) (lf 30238650343447)) (node (lf 10671579279) (lf 981897982156300426) (lf 3375425) (lf 10671579279)) (node (lf 129204361732267) (lf 14430150809) (lf 105563317338136) (lf 129204361732267))) (node (node (lf 112710479126669) (lf 3691405351) (lf 68726792478765) (lf 113262583201856)) (node (lf 10268893321) (lf 1441187618913452080) (lf 1711436585126035516) (lf 10268893321)) (node (lf 6510092317) (lf 1695823) (lf 3408225) (lf 6510092317)) (node (lf 15906250925) (lf 120960977617098) (lf 113260167282716) (lf 15906250925))) (node (node (lf 5435957263) (lf 136902151184537) (lf 1657386792259289136) (lf 136353267253326)) (node (lf 50031738707979) (lf 127007486189767) (lf 3482023) (lf 50031738707979)) (node (lf 1417379) (lf 114912858316945) (lf 3408241) (lf 1417379)) (node (lf 35737416622097) (lf 995415378645057692) (lf 119857371365406) (lf 35737416622097)))) (node (node (node (lf 13355786375) (lf 32439284441139) (lf 66528037642281) (lf 16912769148)) (node (lf 12013723795) (lf 68723839311917) (lf 136905641320629) (lf 16912449632)) (node (lf 121508719730829) (lf 58829979639883) (lf 3162419) (lf 121508719730829)) (node (lf 11879653543) (lf 1810645) (lf 113259361976336) (lf 11879653543))) (node (node (lf 10403045515) (lf 12685058227) (lf 1630362445917274154) (lf 136351656640566)) (node (lf 87421443301511) (lf 1581239) (lf 2039929) (lf 87421443301511)) (node (lf 4362330141) (lf 6241755211) (lf 3293515) (lf 4362330141)) (node (lf 102816082649227) (lf 16711852185) (lf 10201333784) (lf 102816082649227))) (node (node (lf 25840603766799) (lf 12416639155) (lf 139104127639757) (lf 126456722931776)) (node (lf 12416393365) (lf 106115557171377) (lf 139104597410012) (lf 12416393365)) (node (lf 6510092305) (lf 1504245711217672206) (lf 3162467) (lf 6510092305)) (node (lf 8707709976289488486540) (lf 120410617757850) (lf 128653330300956) (lf 8707709976289488486540))) (node (node (lf 114910844559503) (lf 33539064487963) (lf 1085497268139327664) (lf 1753189)) (node (lf 102814874558611) (lf 118211393151111) (lf 3408159) (lf 102814874558611)) (node (lf 1482925) (lf 132505178546321) (lf 3539313) (lf 1482925)) (node (lf 62126769446929) (lf 106994141352965631956762658) (lf 131951999451166) (lf 62126769446929))))) (node (node (node (node (lf 1204359) (lf 132503030849681) (lf 893029) (lf 12483584058)) (node (lf 936828446616682632) (lf 1414162721943142426) (lf 134706483585203) (lf 16644751480)) (node (lf 120407194820755) (lf 14027399367) (lf 3309861) (lf 120407194820755)) (node (lf 88859811120682653817520134) (lf 133605361361107) (lf 3416479) (lf 88859811120682653817520134))) (node (node (lf 13355901063) (lf 133603213615283) (lf 136904835915977) (lf 136351119769646)) (node (lf 7748434236364146507923) (lf 139100906021021) (lf 139104933028021) (lf 138555109113976)) (node (lf 8117414155484147122316) (lf 120410282221707) (lf 3359035) (lf 8117414155484147122316)) (node (lf 15637815465) (lf 16443416725) (lf 138548129792016) (lf 15637815465))) (node (node (lf 13624500363) (lf 16443187381) (lf 129758144512170) (lf 119859250413626)) (node (lf 118208171532435) (lf 1532063) (lf 16712114361) (lf 118208171532435)) (node (lf 4362330129) (lf 13758980237) (lf 3359067) (lf 4362330129)) (node (lf 4094042157) (lf 1794139) (lf 136349643374616) (lf 4094042157))) (node (node (lf 87420906365067) (lf 106115288719513) (lf 1135039063399415980) (lf 138551351017536)) (node (lf 32437539397651) (lf 1679561) (lf 3162371) (lf 32437539397651)) (node (lf 1368227) (lf 113813011087502) (lf 3359083) (lf 1368227)) (node (lf 1360112928808026126) (lf 121510733455517) (lf 95668115193886) (lf 1360112928808026126)))) (node (node (node (lf 1335443) (lf 106114751733905) (lf 128108608413863) (lf 1753251)) (node (lf 936845489248239752) (lf 1548349) (lf 1099011914909499570) (lf 131956025983066)) (node (lf 8043618172539944263818) (lf 1712329) (lf 3375405) (lf 8043618172539944263818)) (node (lf 127005875364007) (lf 133605361344659) (lf 3383707) (lf 127005875364007))) (node (node (lf 92919001391241) (lf 133603213598867) (lf 1117024664621465800) (lf 14362787894)) (node (lf 954862087250813074) (lf 139101174472877) (lf 1135043461982617780) (lf 954862087250813074)) (node (lf 17044242358287) (lf 129206509461643) (lf 3522875) (lf 17044242358287)) (node (lf 8560118009301034123400) (lf 118211661586583) (lf 95667712540696) (lf 8560118009301034123400))) (node (node (lf 112709673787531) (lf 1499191) (lf 129207784521898) (lf 131953878499386)) (node (lf 84122774184073) (lf 864793395251757214) (lf 1711436585663037532) (lf 84122774184073)) (node (lf 6509797401) (lf 15906611405) (lf 3539291) (lf 6509797401)) (node (lf 11611234445) (lf 1558295504352788506) (lf 100066027552796) (lf 11611234445))) (node (node (lf 96216999387271) (lf 136902151184565) (lf 1657386792527921232) (lf 13825212494)) (node (lf 32437673615371) (lf 1630279) (lf 3326211) (lf 32437673615371)) (node (lf 434217) (lf 62128917192777) (lf 3539307) (lf 434217)) (node (lf 1450033) (lf 139103053717661) (lf 10603749406) (lf 1450033)))) (node (node (node (lf 9597689991) (lf 7084346957107568115856) (lf 127558852591782) (lf 16107462768)) (node (lf 12013707411) (lf 68723570860085) (lf 68727597867061) (lf 16107044960)) (node (lf 103914386186381) (lf 1646729) (lf 3457327) (lf 103914386186381)) (node (lf 1384489) (lf 14832804051) (lf 95667175669776) (lf 1384489))) (node (node (lf 10403029131) (lf 4094074931) (lf 1925227) (lf 128655075131446)) (node (lf 30238650327047) (lf 7084401006900703232156) (lf 942183) (lf 30238650327047)) (node (lf 10671546511) (lf 1053955576194228362) (lf 3473729) (lf 10671546511)) (node (lf 102815948431499) (lf 16711868617) (lf 113259898847256) (lf 102815948431499))) (node (node (lf 112711552966797) (lf 3691405335) (lf 139104396091627) (lf 14362869824)) (node (lf 12416393367) (lf 12953559225) (lf 139104664527069) (lf 12416393367)) (node (lf 4362280977) (lf 1504246261309063238) (lf 3490145) (lf 4362280977)) (node (lf 12684992653) (lf 990912328639266970) (lf 14362574876) (lf 12684992653))) (node (node (lf 79724190736521) (lf 7084382990303170461848) (lf 132507057856689) (lf 138552290541646)) (node (lf 87421711769747) (lf 127008023060679) (lf 3514795) (lf 87421711769747)) (node (lf 1482915) (lf 114912858284177) (lf 3457393) (lf 1482915)) (node (lf 62126769446959) (lf 6510321745) (lf 10603986974) (lf 62126769446959)))) (node (node (node (lf 10134610055) (lf 32439284424723) (lf 108807751456828358694338600) (lf 100067235512366)) (node (lf 14161207443) (lf 95509714830349899516968988) (lf 139104664576213) (lf 136354877866086)) (node (lf 846763051944411276) (lf 99739700883462732043010058) (lf 3309875) (lf 846763051944411276)) (node (lf 11342766217) (lf 2007253) (lf 14362476560) (lf 11342766217))) (node (node (lf 11476787339) (lf 12148170901) (lf 1630361895557480490) (lf 138550679928886)) (node (lf 100615985504407) (lf 1581231) (lf 8121131113) (lf 100615985504407)) (node (lf 6509813789) (lf 6241755149) (lf 3359055) (lf 6509813789)) (node (lf 129204361715851) (lf 16711753881) (lf 126454038577176) (lf 129204361715851))) (node (node (lf 43433863553039) (lf 12282290327) (lf 139104127639725) (lf 128655746220096)) (node (lf 12416393353) (lf 106115490054320) (lf 139104597409980) (lf 12416393353)) (node (lf 319523) (lf 114363102478534) (lf 3195235) (lf 319523)) (node (lf 26941189316623) (lf 1810525) (lf 131951865233436) (lf 26941189316623))) (node (node (lf 97316510998665) (lf 33539064422427) (lf 132506990543024) (lf 15436791910)) (node (lf 120407060603027) (lf 127008023044231) (lf 3490079) (lf 120407060603027)) (node (lf 98967590600866) (lf 1080978823360118984) (lf 3187075) (lf 98967590600866)) (node (lf 97318524526737) (lf 133606435250403) (lf 133051511095326) (lf 97318524526737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7f60fc81fd0c41 0x7f42cb81f70b35 0x165e1b5835683fb 0x17f2354c30f05d9) (w 0x17e2355c6970296 0x52c30046ad8296 0x1ac61ba83628d5f 0xf12359c1430bed)) (q (w 0xffc20846b5861e 0x1ae61dc82ec8d6f 0x149a288c58f0a21 0x56c2dc45278b1e) (w 0x1af60ad85c08d77 0x1aa235fc1a10869 0x1b0e1b286c18682 0xbb2362c58f0ae5))) (q (q (w 0x15ca1bbc37506ee 0x12d431746c78a22 0x1b0c1b346878d0e 0x12cc25a86348d87) (w 0x18f425d869e8d93 0x6cc0f1469f8d92 0x52c0a385a08d93 0x5ac11780108d97)) (q (w 0x14042bf851c8d9b 0xb5228ec1710446 0x91c25746cf8526 0x8ee11d82308da3) (w 0x1b4e0e681d109bd 0x1b0236ac45708f1 0x126424646d7872a 0xb0415f85e68db3)))) (q (q (q (w 0x17b415886028db7 0x1b7e2ac85568dbb 0x14642a1c5590a85 0x13ce27985228dc3) (w 0x154c291c58f0a8d 0x14b627b852c8dc7 0x13f4372c5870a51 0x14b6296854c8dcf)) (q (w 0x160a2a6c6110021 0x187400846118a46 0x182630480108dd3 0x42309c6130021) (w 0xbec1af46078c0e 0x1ae61da86b88dd7 0x43228bc4f50a2d 0xa0a086c10f0016))) (q (q (w 0x12d4316410f8436 0x26c06646ed8cea 0x181630280108ddf 0xbb228dc4f90a35) (w 0x161c2c246f187d2 0x13de27b84fe8b0b 0x5fa27fc60f02fd 0x12d4300460f8c3a)) (q (w 0x13c4284461d8bd2 0x12c433144f182e2 0x12d433245098cca 0x12d434d46f38c56) (w 0x1b9429046f58c66 0x1bde24c848a8a43 0x14fa37cc3ff088d 0x1bf62a986fb8b1e))))) (q (q (q (q (w 0x19fa2a4c5870a91 0x2c237fc6830842 0x2c612483a50236 0x105a196c32d07a9) (w 0x182c0084701831e 0x1c0e1f581208c17 0x1c160ce81a10901 0x1c1e18783150901)) (q (w 0x112a384c4f50aed 0x11b2385c1cd03b2 0x163c2b3470d8696 0x1c3e0d982848b1f) (w 0x212388c6c708e1 0x159a389c039007e 0x159e21d84710d8a 0x120423d834b08d5))) (q (q (w 0x5e40be82788e2b 0x14042bf84e68e2f 0x38238cc1710006 0x139c001471b80f6) (w 0x16142ba44e789d2 0x15d6013836489d3 0x144a38ec1070c25 0x14a6294871f8b0e)) (q (w 0x1c8632881b30c4d 0x1c8e32a81550ba9 0x172a392c13b0b79 0x13e42974727829e) (w 0x14be293858289f3 0x1ca601f8041089d 0x14fa395c457088d 0x13d429b453f8d8a)))) (q (q (q (w 0xf9437844f58aee 0x14de0aa85ec87cb 0x4ec2ed45778b96 0x5060a085a08d8b) (w 0x17da378c15d0bd9 0x15e42b541418282 0x1372397c52b0e5b 0xa0a398c4e30496)) (q (w 0x6cc21e42218442 0x10f439782848e67 0x161e2c385688e5f 0x78a39ac42308f1) (w 0x1c7c2b446c78d8e 0x1c7e22984d48ad3 0x11ca39bc38907b9 0x1c440f2473988a6))) (q (q (w 0x1cee17d83668e23 0xbb239ec03d06c5 0xa41d8473f85e6 0xe741764741804a) (w 0x1d161a4830f0e87 0x10ca3a3c3090605 0x10ce23c847f034e 0xec23a4c39f05d9)) (q (w 0xe741ec474b85fa 0xc24176474d85da 0x16b62d680108e9f 0x13ee27d858309a9) (w 0x87610e821f0e31 0x136c38cc24b095d 0x5ce0b9801089b7 0x15ea3a8c39f09b9)))))) (q (q (q (q (q (w 0xe8c24445598ab2 0x1d5618483b08ea7 0x1d5e1ee834307b1 0xcda3acc1d909b9) (w 0xcde1ec83d5008a 0x151a3adc34f08d5 0x11ea27dc3c909f6 0x1bf41fc45478422)) (q (w 0x10e237ec36b06b2 0xc34019475d88a6 0x1084240475f803a 0x11e40ea875a8ec3) (w 0x15e42a5475b8902 0x10fc1e4856b8ad6 0x11941764579863a 0xca3b1c70708f6))) (q (q (w 0x5e047808b002e 0xf323b2c2fb0761 0x11439e476787c2 0x1da622e84448e7b) (w 0x155a3b5c07306c9 0x7ec23845578ab2 0x12c02441fb883a 0x15662128412883b)) (q (w 0x15623b6c02d01c1 0x15660bf846d031a 0x5140ad86db0c41 0x704366476f8b5e) (w 0x149629c85248ee3 0x14e6237855707f1 0x18822abc55307f1 0xb2c2f3814b057a)))) (q (q (q (w 0x62c20947738c3e 0x89424547758852 0xa41804777893a 0x10623bcc4110826) (w 0x137235fc4110d7e 0x3c4143477b8932 0x1dfe07883cc8efb 0x1e061d880c50789)) (q (w 0x12242488241095d 0x188c1dd876e8f07 0x11c19a476f8c4a 0x134a3c2c447088a) (w 0x108423c452f8a5e 0x10060b684008f0f 0x70a0b3c1670329 0x5ac119419582d2))) (q (q (w 0x8c60b582308387 0x136a119c16b0475 0xb84178423b8746 0xb8e171831e85e3) (w 0x88a18fc405083d 0x57c0c3422382c6 0x61e0b283fc82bf 0x15621fec1630a39)) (q (w 0x13b400144058012 0x136e2778002883f 0x5c2001c4eb0005 0x140c0b844eb8a02) (w 0x13be282817089db 0x7220b8c50702e1 0x15fc2ae41c98a1e 0x140e2c0855e8a03))))) (q (q (q (q (w 0x13b2001c5810005 0x15c427744ed8b02 0x14162a8853c89df 0x136a20fc551083d) (w 0x5dc00844db8a66 0x5b60b6801082ef 0x420b4c1690021 0x5d4008416b82d6)) (q (w 0x141e2f2801082eb 0x42287c6190021 0x1734008451d8c2e 0x14f630d80108a67) (w 0x5fa008c6150021 0x340bf40098012 0x3e007817e801b 0x5fe20182e5030d))) (q (q (w 0x15020c3c1930461 0x240b542e58a92 0xd3c23f4551801a 0x9fe13f843c8ab3) (w 0x12422aec3970ea5 0xce21ccc48b0732 0x75423543398082 0x11a2235c4790902)) (q (w 0xf322afc4e103b2 0xf8c07584d50c22 0x27c1c845718536 0x15fe0528390813f) (w 0x12322c0c3fb0921 0x179610d85cd8702 0x160610d83810b01 0x13ea30ac4210eb5)))) (q (q (q (w 0x11b227dc453063a 0x11ba30bc44f03a2 0x157c26e446f88a6 0x38c1ed44a5894a) (w 0x254057455f8636 0xec230cc129024a 0x12d43b9461b8046 0xbc600a82f08ea7)) (q (w 0xbb23adc6df07f1 0x1d421f7c3ef07e2 0x108c2084751873a 0xbdc208477385ee) (w 0x11fc188847a8f13 0xd6417883568f17 0x1e3610a848085e3 0x11123c7c3ff0f05))) (q (q (w 0xe14244479187fe 0x1e560c584168f27 0x105a3c9c49f0f25 0x30c1d8479785ee) (w 0xd1e1a380868f33 0x15923cdc21505bd 0x1d4c313456589e2 0x1d5412f84168c4f)) (q (w 0x65212fc2f70846 0x40c39b4753839a 0x1e7e249848a8f3b 0x1e8620c830b0825) (w 0xffc3c883430f09 0xc3c18a86d48f47 0xcd400583908f4b 0x189631386248f4f))))))) (q (q (q (q (q (q (w 0xbb2313c3fb0f3d 0x59a1f3c3eb07ce 0x118426e479f8052 0x104c3cf84108f53) (w 0xedc1d982ec8f3f 0x1eb621384108f57 0x1de23c4c4270f11 0xbb23d7c4110612)) (q (w 0xbb21dec3bf077a 0x3fc1ec43bf88ba 0x1ece13a82de8f63 0x10423b4c3250ed1) (w 0x72c10b47b58836 0x18963b786248f6f 0x14e61b584530a71 0x1dbe1a7834507a9))) (q (q (w 0x11ba3dcc34905d9 0x89c24647bb86d6 0x11843bd47bd893a 0x15fc24547bf85da) (w 0xffc3c4457f8912 0x1f0622c82ec8f13 0xbb23e1c4610779 0x7440ca47c58642)) (q (w 0x129625282ec8f8f 0xd8a3e4c3e707b5 0xcbc22787cb807e 0x1f3e01081668f9b) (w 0x1afa3e8c3430e85 0x2841ec47d3862a 0xe1424d84888fab 0xbb419086b08faf)))) (q (q (q (w 0x1bac1a284788d63 0xbb23ecc3730842 0x1d4622b87a50ea2 0xbec375833906c9) (w 0xb9c17583c08673 0x1f6e18a83c08f4b 0x151a3eec23d0461 0xe3c3d84547884a)) (q (w 0x1f7e1ca83928f63 0x1f86051809b0ec9 0x1eb23e9c7d30821 0x6740b342f585ea) (w 0x1f8e1a582ec8f5b 0xa123f2c3750d71 0x1284270452d8a5a 0x1fa62a1856c8fcf))) (q (q (w 0x1fae176834f08f1 0x12b6265839f0959 0x10d23f6c0dd0251 0xf2a3f7c315034e) (w 0xffc35f47f181d6 0x1fd607b86048fe7 0x1b0a3fbc3ff089d 0x1d2e3a582fd072a)) (q (w 0x136a3fac0f90fe9 0x181226dc0ed01de 0x1fe6004800f001a 0x12223dac3fb0f69) (w 0x17a23fdc39f072a 0x4fc2e747fd8296 0x20061ff87fa8fff 0x1382401c3950721))))) (q (q (q (q (w 0x5142d84805847a 0x27a404c633100f 0x6943af409f872a 0x1fe23afc0870116) (w 0x4a2405c2ad0552 0x5a04ac125012a 0x5e04781ad0632 0x20360e981d509c5)) (q (w 0x185e3c883ff0c2d 0x122a407c31505d9 0x10ca408c227093a 0x1cf43024433869e) (w 0x9c43fc48138136 0x4f42fb481584da 0xc3c3f1413d8bb6 0xbf403883648fc7))) (q (q (w 0x205e1f283d885fb 0x1b1e39c81b30d8d 0x5aa40cc0c90c25 0xe5c3dc416b813a) (w 0x8c23dcc3dd07b6 0x206e24884890482 0xec236bc6d706c9 0xe24248481d8e8e)) (q (w 0x12241208490903f 0x8c424848218712 0x1d32411c3891042 0x31c2a6474d8eae) (w 0x6840b348258192 0x16ea208c4110832 0x5442ed482782b6 0x55c2d041518b42)))) (q (q (q (w 0x1686084871c82af 0xe2c38ec7550e99 0x20ae1dc83e69053 0x1112416c5290501) (w 0x10f23e3c44f0f8e 0x56c2db45698ad2 0x16e406385ac905f 0x20ce17d84189063)) (q (w 0x1ee2299c1550a65 0x20d61b38363060e 0xfd241bc2fb0821 0x20e627084df069e) (w 0xbec39d86d70ec9 0x1d9618d843e8daf 0x1d1a41dc2fb082d 0x10623a3c3b10046))) (q (q (w 0x1d3241ec0210046 0xd8a3a6c3b105ee 0x1c1c3e0483f8686 0xf443d5857e8f83) (w 0xa34144844f09c2 0xa2624c84890916 0xf46119880f0995 0x122c24480a50512)) (q (w 0xa2c11842898932 0x137c1a1823d089a 0xa22145c45d09ba 0x1224052828b0ff6) (w 0x11b2144c4990916 0x9dc0bc81a30902 0xbb436083150996 0xaec223844f077a)))))) (q (q (q (q (q (w 0xa241e8828d1022 0x1fec2458489014a 0x111c1a2844e8517 0x106417f83c287a3) (w 0x5f40b481950322 0xf0e052828d0462 0x1f3420883a90601 0xf0a226c005037e)) (q (w 0x9c11f823301c2 0x5a40c88419003a 0xa34118817d032a 0x1164218844d014a) (w 0x8c40bd82e70696 0x7605283d1051a 0x7b423f84190861 0x15fc0ca83a903d2))) (q (q (w 0x111419283290682 0x5ec0be84cb003a 0xf4414682310466 0x1224052828b05ce) (w 0x165200ec7fb0916 0x1672013c05f00ca 0x8fe01385f100ba 0x1952145c14f0ba5)) (q (w 0xa3633785f10296 0x166a1e1c055011d 0x113632d85ed0292 0x17b222dc45b088d) (w 0x143a2cec65500ca 0x181a287c00d0012 0xd62407c00d0012 0x3c407484185ca)))) (q (q (q (w 0x240068506901f 0x5742fb4843801e 0x122c1cc86d0908b 0x174c0a9859a8da3) (w 0x211e1ff841882a7 0x5fa424c3ff0825 0xd5a425c4f10ac6 0xe3440e4357863a)) (q (w 0x213624c84de903b 0x104a427c34f08d1 0x124c2e648518836 0x21461fd88508b9b) (w 0x1382429c4530bf5 0x210a427c4df109e 0xf941fa485583a2 0x215e1d183ef0692))) (q (q (w 0x141a42cc10307b5 0x210a42dc06b00e2 0x138a42ec20d0426 0x17da42bc4df10ae) (w 0x108423d485f82aa 0x17dc10586f090c3 0x118c3c5837d0b2a 0x172c42f85ec8de3)) (q (w 0x1bc442b82b5055e 0x56c2f646f188c6 0x56c2d5478b8b56 0x218e3d585f290bf) (w 0xaac2bb486588c2 0x17dc43284e50566 0xaac29b44e58986 0x172c176846109be))))) (q (q (q (q (w 0x17dc27283ef073a 0x10b421584c31086 0x1d1443284788857 0x21142f644e58856) (w 0x14de42e82110b2a 0x14de29b886508f5 0x210a2bbc1590b55 0x1372215c42b0a6e)) (q (w 0x13942158865094e 0x139639385aa8857 0xbb229bc31d0799 0xacc270472786fa) (w 0x2943d5880290bb 0x110622083450916 0x147c0af816f0445 0x4c049841f0a1a))) (q (q (w 0x7840f18281050a 0xb5429a85110a4e 0xd414240138366 0x14d4288852703c6) (w 0x4e0d982d50026 0x17d201ac1b30875 0xc2435b409387c2 0x8b430e416f862a)) (q (w 0x11743c883290a0e 0xffc24888010f06 0x8c400587c68447 0x1094209818b0312) (w 0x185c0e887711086 0x14361ff8791089e 0x76c0ec81270b95 0x180c228846d0ae2)))) (q (q (q (w 0x6d421a879e8a3f 0xbec2f9457182f2 0xf1c11183349007 0x1d342fa42239006) (w 0x6243d083010446 0x200c1ff8843032a 0xbac3c14223808e 0x1d343d1833509c6)) (q (w 0x6d43cf830b0602 0x2741118179039a 0x294114822d0142 0x110c40183ff000e) (w 0xbfc2f94223808e 0x11c11185070617 0x88c18586cc8447 0x1c1c84223808e))) (q (q (w 0xe34283430b8602 0xc94185486585fe 0xe3c283430b85da 0xc2c17382f90f0a) (w 0x88c248839910ca 0x200c1ff8443008e 0xe3c19885068447 0x1b840f2438f8f4e)) (q (w 0xaec01381fd06ba 0x1ca401d82310112 0x141a0f2c31b0016 0x179c0f283350faa) (w 0x210c0ce818b0312 0x115c22f84d70bfa 0x122424887830482 0xc343d08181071e)))))))) (q (q (q (q (q (q (q (w 0xba418382f705f2 0x111c40185f105de 0x7961ff822307a2 0x28404e874d0601) (w 0x116c21a41fd800e 0xbfc202877902f2 0x128c24f81fd0a0e 0x200c19883870912)) (q (w 0x7941768399088e 0x7f61ff822307a2 0x17ac162822b0f3d 0x210c22d84350a3e) (w 0xbb41cc855d088e 0x187217cc3ff07a2 0x11b421284130316 0x128c1d382f902f2))) (q (q (w 0xc041c287930912 0x17d419a8005008a 0xf440f282ed03fa 0xffc18d8223088e) (w 0x128c28641e59006 0xe641c287930912 0x1e0a0fec3ff05d6 0x7f4176845d0752)) (q (w 0x1e4440180050602 0x1e0a111c3ff03ca 0xbfc43281fd077e 0x17cc0f2879107fe) (w 0x7bc04441e58446 0x7f60f381e1047e 0xd6c1b684810bf9 0x9e0448595004e)))) (q (q (q (w 0x794111c2f70be5 0x1e44214885483cb 0xbb4185877907a2 0x200c1ff88650612) (w 0xbe60f2849d0936 0xa40c487710329 0xffc42184290826 0x8b4283430183ca)) (q (w 0x130c209879f0052 0xf441808179036a 0x79424e849b05da 0xbe411183ff0922) (w 0x122443285f28053 0x1be2014c3ff0052 0x1dd4421845f0da6 0x1264144848b044a))) (q (q (w 0x1104244422387fe 0x6ec223844f0662 0xbe61ff81e50052 0xf4417c849b0e9d) (w 0x8943ba88430376 0xbe61ff81e50052 0x8c43b883d10e9d 0x141ff849b093a)) (q (w 0xbe40f280290016 0x7941ff82f9003a 0x9c37081fc85f3 0x1c342f3819d033e) (w 0x7440df80391086 0x9e0c085f10362 0xf4417682f7071d 0xa40028803089e))))) (q (q (q (q (w 0xffc17c83990922 0x200c177802683fb 0x104c02387910e52 0x7f40dd88430852) (w 0x122c24e82230052 0x1f041ff81e505f2 0x210c2148413033a 0x7f402381bb0f22)) (q (w 0xbe42458399093a 0x9e1ff81e50052 0xa622c842305d9 0xa421a82e70c2d) (w 0xe6424e81e58942 0x104442182250916 0x11c0df81bb0f22 0xffc20c81a1000a))) (q (q (w 0x141a0fec0270d6e 0x122c0ca80a50322 0xbe624e88110912 0x89c28381910329) (w 0x89e244848b014a 0xbe411384a303c9 0x6840e884431086 0x9c35b83ff0832)) (q (w 0xb0c0ca41e583fa 0x5f417c861d031e 0xffc013841903fa 0xbe61c685f2844f) (w 0x2940c3c1870a0d 0xe6426184ae8603 0x6e40fe83010916 0x6841138843099a)))) (q (q (q (w 0x9c35b83ff0832 0x1c11684108603 0x12420c3c419030e 0x7f40da818705f2) (w 0x68411388430372 0x9c35b83ff0832 0xc2e378847e85f3 0x15cc23a83710bed)) (q (w 0x16540fc81e10a22 0xc64283883d0112 0x17f421a82f90622 0xc0430184990616) (w 0x179c0c3848b0922 0x72c0e781b50372 0x7f40f282271086 0x6840c0841b0362))) (q (q (w 0x9c35b83ff0832 0x88c22b87d2836b 0xffc0da8447004e 0x63c16282308373) (w 0x7e4388418f82fa 0xcbc0448595047e 0x1adc20d81870e52 0x113c01384190302)) (q (w 0xffc0da844708a2 0x8ac30e40898bce 0x12bc245818f0112 0x10d417483110632) (w 0x9c35b84190342 0x76c0ea817d0bfa 0x111c0dc83d108da 0x17ca044c3ff036a)))))) (q (q (q (q (q (w 0x22421382ed0fae 0x6d41e880270d6e 0xe142f9408987fe 0xa442184a30912) (w 0x10640d0808908b6 0x6d422380270d6e 0x8a41cc408987fe 0x68422d80291086)) (q (w 0x111c01386b70832 0xa604483ff036a 0x61e174849b0fe5 0x61c3c1842705d9) (w 0x8a4244884308be 0x1adc20c81a1014a 0x6d41e88447004e 0x226014808907fe))) (q (q (w 0x61e421845f095d 0x61c0be84a108d9 0x122c1cc82ed084e 0x111c1e880290112) (w 0x1adc20c81a1036a 0xd8a013c3ff004e 0xaa442140298656 0x9bc4214089855a)) (q (w 0x9c2ff418784e6 0xe7c3e0418f8bf2 0x1c520d0c7150996 0x21142ca41b5885a) (w 0x15435c41b98d96 0x7c37741cf8c5e 0xf0418b80e1010e 0x204c38d836283cb)))) (q (q (q (w 0x1d1435c82fd0686 0x4a43a2839d03ca 0xb0416f81cf023e 0xd8c04d871a83fb) (w 0xef41f583430222 0x4a43a281fd0e7a 0xb0416f81cf023e 0xeec40441fd8576)) (q (w 0x88e16085e90c5e 0x89e104820f0ff1 0x8ae2f481490c65 0x89c162c5990582) (w 0xba41dc81e485f3 0x1e4431b41e58156 0xc7434f863b069e 0x1f4437e84b105da))) (q (q (w 0x18c41ef863d073a 0x47c03281e507ce 0x18e40fe81cf0c5a 0x16c42e782150156) (w 0x5240a2813f0b32 0xb6416d86330e8a 0xbe411182bf0c3e 0xf120f2c2c10bd2)) (q (w 0x201a0fec3a10156 0x4a416281cf839e 0x17a417c82d903fa 0x88c0f286330582) (w 0xb0409f85e883fb 0x7f43ff42238c66 0x7f631982c10bd2 0x4a401b81cf00b1))))) (q (q (q (q (w 0xb6411185cf0246 0xb042f482f902fa 0x7f417381e50c66 0x173c055880680b3) (w 0xbe431980590446 0x1d2202cc2c10bd2 0x1d1442b84e10696 0x2f430241cf861e)) (q (w 0xeac04f41e58172 0x16615e8058813f 0x11320fec2671029 0x1cc42d41b98372) (w 0x2fe05f81e484cf 0x6d20f2c00f0aa1 0x12bc24541b582f2 0x7c30d42f98732))) (q (q (w 0xc2e1a083348603 0xc3620987a10869 0x111c22280470329 0x11c0e58194865f) (w 0xc7a19ac6f90f22 0x92c265431f8aca 0x111c1e8846c86b7 0x34007853c86bb)) (q (w 0xc741e7436d8012 0xe3e18e843e86e3 0xd4623c835108d5 0x10fa18cc3190065) (w 0x3c0b643998ad6 0x1ce21d0c009001a 0x1d0a1d3c71f09d2 0x134a1dfc3b10612)))) (q (q (q (w 0x17ea202c3cb0b9a 0x12b2013c5ff004e 0x132a220c2730852 0x9bc1d0444384e6) (w 0x20c2221c4cb0886 0x3c2d644478192 0x1382226c009001a 0x24008445b8eb2)) (q (w 0x5a2008c00f001a 0x182a22fc00f0012 0x11ae007800d0012 0x11b626584d908f5) (w 0x132a23cc21105bd 0x1b22251c4df08ee 0xb7a256c1b30ad2 0x10843cf44a38946))) (q (q (w 0x136625c805889af 0x1264253800f0a1e 0xb7c10584790946 0x1bdc25c850e88f3) (w 0x128e00783a103ca 0x129e23c82ab055e 0xabc25382bd0ff1 0x132a253c4790556)) (q (w 0x6cc39744e98932 0x19bc18e868a8a1b 0x844216846c8a1f 0x11ea236c479094e) (w 0xb7623682dd0992 0x11ea23cc4c509bd 0x11b416e847905b6 0x118c25187f885b7))))))) (q (q (q (q (q (q (w 0x11b4139826904de 0x2d42dc426985b6 0xb6e2908286816b 0x3400780090c25) (w 0x3ac07885ca85bb 0x2d605a862e88db 0x11e60f186e106b1 0x1c72251c3790901)) (q (w 0x50c2de44a78712 0x19433741438bee 0x12a61cf84a88993 0x19e42eb83ed09c1) (w 0x12e434244df8d12 0x14860d182188a3f 0x8c22a8c4530069 0x14b41e645658016))) (q (q (w 0x1d4045859e879b 0x20b40f0407586d2 0x125424b884a8ad3 0x1d602d8074892b) (w 0x19fa24bc04b023d 0x15ae25d851f07fe 0x10fa2e6c19d0f3d 0x149c2c782850abe)) (q (w 0x3be07784e68abf 0x19ea273c4210995 0x3c43b345e78296 0xcae18d832b0cf2) (w 0xb3432b85e70be5 0x16142a484048c2f 0x87e10f8286880b 0xa1430dc6e70261)))) (q (q (q (w 0x185e15f86168c3f 0x13fa342c49909c1 0x95414046cb855e 0x1d8a370c1e10da7) (w 0x218427381a1073e 0x1b9e33f86830dfe 0x19fa377c617059d 0xdec3c346f18976)) (q (w 0x1c3634183bd08b2 0x1ac603982f50d61 0x134c2c5c75b0b15 0xc941de47118526) (w 0xf8433c80fb07b6 0x19ac1b5871107be 0x16e42cf870d0d62 0x5540ad815d0bae))) (q (q (w 0x124c24d856b0de2 0x1a2428f856b003a 0x149c37043258c5e 0x94c2b446b18a22) (w 0x1ac429a86cf04a2 0xef413b45698526 0x1c54240834b02fa 0x1a0c37f8861036a)) (q (w 0x15a40f781f70dce 0x102c19286810366 0x191433d86870de2 0x1a2430b86230c5e) (w 0xbb213bc6ef0cae 0xc9623f8707069e 0xe441cd855d024d 0x10c01c881b106a))))) (q (q (q (q (w 0x1fdc3e3800b0e52 0xcac093c61707fe 0xd64335439b8c8a 0x1e441fb831b0656) (w 0x150c26884d308a2 0x144c28c85490b0a 0x492195c4bb0cfe 0x167c156805307ce)) (q (w 0x7e427f86790bae 0x10a407180f101ca 0x1e84209861f0dfe 0x78c0f3818104b2) (w 0x12ec33f856b0656 0x2c1c8881a81cb 0xdd419080290f8e 0x19ac2cf82f505da))) (q (q (w 0x39402d806500ba 0x74249849d0936 0x185c31186450ad6 0x12ec33f82770d12) (w 0x189c26840298c5e 0x85437340e5806a 0x167c07284530d06 0x86c2dc82750292)) (q (w 0x161c2c28281028a 0x12ec34485130dca 0x16e413a86e681cb 0x1cb40bf81450aa2) (w 0xa0426d852b0ac6 0x61412c82550c3e 0x3940f181e703de 0x120c344860d0cd2)))) (q (q (q (w 0x1bfc25140e58976 0x141417141f98d06 0xcf41f082e38ac2 0x154421e871f02fe) (w 0x14ac293872d0b06 0x7c40f9821d0502 0x19a40f781f908a6 0xcae335860d0cfa)) (q (w 0xcfc1f082e302fd 0x72426a8035087a 0xc7a0e4c58308aa 0x1ce4238823506de) (w 0x82434184ff08a6 0x183433e8215041e 0x15444288470846b 0x72411a81f908a6))) (q (q (w 0x6040c1852b0e5a 0x120c25e81e10dc2 0x15cc25d867f0cd6 0x1d9441a41c98d62) (w 0x136c33c856302fe 0x161c14280e301e2 0xcac0e485130dca 0x19402e866b0b3e)) (q (w 0x39402d806100c6 0x183433480290d02 0x191434486170c46 0x18bc25d848304ee) (w 0x104c26282de8053 0x78c0f381ef0302 0x69c3d740e58cfe 0xb7c19a81d509fe)))))) (q (q (q (q (q (w 0xe6c0a285b904ea 0x188c07285130a92 0x19fc13b86890c2e 0x1f12072c01d093a) (w 0x194335812705ea 0x15ac00e849b01ca 0x12ec33f86170c46 0x3b407740e58c5e)) (q (w 0x3b430d828681db 0x96412a818309d6 0x95c09840ef830a 0x12141ee412784fa) (w 0x1a0c18d84e709ae 0x5fc0cb8551087e 0x136c076856309d6 0x188c306867d0cd2))) (q (q (w 0x19e4071867f0906 0x114c238419781e2 0x85411a86830336 0x2dc12d81490b3e) (w 0x7bc0938287032e 0x5142dc827505be 0x161c27984f70ae6 0x145428c85110dca)) (q (w 0x19a407781e70a26 0x12f4311860d0cfa 0xa64147862f0976 0xb6c12d40b7852e) (w 0x2d4275821d01da 0x7e4131827503e6 0x19a40f081ef05be 0x3be317860d0cfa)))) (q (q (q (w 0x1cb411a855103f1 0x5fc143852b0e12 0x77c275850101da 0x19f433482550306) (w 0x18c25d84bd0c1a 0x1742cf80650cd6 0x1a0c10a81f881db 0x107c26d821e824f)) (q (w 0x15440bf85610ac6 0x144c3728587024e 0x19ac2cf80ed01de 0x184031806500ba) (w 0x175c0728681016e 0xa3c14d8299052e 0x183433484bb0052 0x1a2430b86230c5e))) (q (q (w 0xa624182770c8a 0xf4402ec16f05d9 0x15ac33f801d0936 0x6c40d986810976) (w 0x188c31786450052 0x1a1c28f867b0c2e 0x9dc16085f30c5e 0x2de25d862e8053)) (q (w 0x7bc0fb88610d05 0x6cc21d81e108a2 0x3961fd83ff0d02 0x3b6358853505a9) (w 0x1c1c1ca846105d9 0x7bc0fb868310c2 0x15ac34081b301da 0x86c12886f7091a))))) (q (q (q (q (w 0x15ac14440ef8932 0x7e43d741278c5e 0x7dc0fa86ff0b3e 0x1cb40f080e503de) (w 0x6cc140852b0a2e 0x18bc07781270d02 0x1f0c2dc40e58cfe 0x7dc341815b10c2)) (q (w 0x1a040d980ed03de 0x1914072812704a6 0xa430b86230c5e 0x18bc28f867f0cf6) (w 0x3b61ff828881cb 0x195c05b80e50d0d 0xfc41de86ba81cb 0xa3c28f867b0d0a))) (q (q (w 0x39434382910bae 0xa431786450cae 0x3be16085f281cb 0xaac365412f825e) (w 0x65c2148442832f 0x1d41fc4197855e 0x15b428d86df03ce 0xd40ea81db0ade)) (q (w 0xf7c1a7845108d2 0xfec0cb84e1109a 0x126433f82690dee 0x213203ac6810366) (w 0xfec0cb803508a2 0x157425241978932 0x13820cdc2e905d6 0x13a4155842707ca)))) (q (q (q (w 0x2942bf82330462 0x1cb40cb84890336 0x9a410d82810a56 0x3b434081b30932) (w 0x185c31186450052 0x15bc27c86d28337 0x66c37b8075032e 0x18bc07686810366)) (q (w 0x19ec07280b70cfe 0x191430b86230052 0x66e317851f0d0e 0x3bc0318061083d) (w 0x7840f881f302e2 0x183433e866903ce 0x8c2030c2690d06 0x1bdc244817d014a))) (q (q (w 0x1a041a7819708d2 0x3b424c884d0d0a 0xa3c30b86230c8a 0x39401482690336) (w 0x18e05b867f0d0e 0xb042f987b30169 0x29609781e303de 0x147c10d825500e9)) (q (w 0x8e40488060816b 0x149403a825b0462 0x1a141a7846902fa 0x2d414380a5109a) (w 0x1a040d984f90cf6 0x18c2b7851b024e 0x2dc134862f0a3e 0x66c14786870052))))))))) (q (q (q (q (q (q (q (q (w 0x191430b862301ca 0x3a4073841e80c3 0x5c42778531053e 0x137c07880ee80eb) (w 0x6140c18075052a 0x71405a828700c2 0x15bc0d9846909f2 0x1a140318681069e)) (q (w 0x147c0938499109a 0x19a405b868704d2 0x18bc322860d0cfa 0xa426686170c46) (w 0xa3c07282d10cf6 0x115c23f40298336 0x18e1ce832480c3 0x1d61f080f10809))) (q (q (w 0x2462f982cb0051 0x1d6078810f00e9 0x112a052c31d0efd 0x1c9a05ac1cb03aa) (w 0x6cc14040b786f6 0x1a1418a83ee81cb 0xdf424040e789d2 0x161c21f40e98846)) (q (w 0x3be18e873281db 0x24632b85e70121 0x6cc36485290509 0x49e0298128821f) (w 0x1a42097c1a108f5 0x134a0b8c6a707c2 0x74c430418587c2 0x3422f419783b2)))) (q (q (q (w 0x6860fb86968337 0x69e32a805f0b35 0x1752049c0930c05 0x17820e2c66d01d6) (w 0x4920e4c5cf096a 0x15409041cb80a6 0x72e15a81ca83ab 0x48a0edc0ab01c1)) (q (w 0x1a820efc0ab0566 0x12c04341f18e42 0x5540ae859283e7 0x12ec25c818e83eb) (w 0xfec0768512831f 0x19ca076c18103c2 0x4820c0c67108a6 0x5542e741f98e8a))) (q (q (w 0xae40eb8120843b 0x8d624e84ca843f 0x1df211cc13f0ba5 0xe643bf42518366) (w 0x12e42f442538366 0x12dc31a42578bfe 0x4fc2f542598972 0x9de10583a084b7)) (q (w 0x7f413ec4b506d9 0x18c2144c26d04e2 0x722148c691096a 0xaac1b64295827e) (w 0xaac427429f855e 0x59c18642af82fa 0xa5614a861c85b7 0xb8e31f84b50d4d))))) (q (q (q (q (w 0xbd632180650bd5 0x1c7a0c7c18f0bd1 0x56c330430d8b06 0x5142da431b8b86) (w 0x52c42f431f8296 0x18e425a86a2864b 0x16c425d85be8657 0x34004854c866b)) (q (w 0x4fc2d4433d801e 0x15da19fc4e5028a 0x5142c8436f8292 0x19da1b7c36f0b2a) (w 0x53c2ea41818302 0x53c2ef437b8b6e 0x82416f437d8b86 0xab4154833c872b))) (q (q (w 0xe6e0f286f68733 0x1221eec3b70861 0xab41ca43f78686 0x1bac1a2847e872b) (w 0xde410a84058672 0x192c2598650883f 0x10ee18b8032884f 0xb7a21ec2eb0789)) (q (w 0x70422744438542 0xec418483c488ab 0x117e17d86c288af 0x5e410884250e29) (w 0x11ee1b585b688d3 0x1a3a24dc0a901c1 0x42425344a38e3e 0x22c1898032894b)))) (q (q (q (w 0x6b418c4313810a 0x111e06084468633 0x1102144c2750511 0x59424a444182f6) (w 0x7440cd44098812 0x1256229869483a3 0x171a25bc2a905b9 0x17943f844bd828a)) (q (w 0x131629385230506 0x1e0a26dc38907a9 0x40af44df8aba 0x58c27683fd0a16) (w 0x100c20380348003 0x71c11b81990002 0x1b24128828503ce 0x86c12840018366))) (q (q (w 0x57e0b4835c806b 0x58e2d981450bd5 0x166a0ccc31f0f15 0x56c2d941c782b2) (w 0x12cc32e42378c82 0x12cc16585f884a3 0x94615e82510296 0x16d218fc3e10e3d)) (q (w 0x8e42f641c7838e 0xd761c2848c8473 0x8e40aa814b0b95 0xff61f683d88473) (w 0x1952203c6ad0cb9 0xdc632f865906e2 0xd5a272c031010d 0xb2c30042e585ca)))))) (q (q (q (q (q (w 0xaf412886650296 0x13ae02387ca84a3 0x1242120c2411009 0x1642276c0a10146) (w 0xfca277c15d02b6 0x7d40a944f38aba 0x112c05a819482a7 0xd7624f835c83eb)) (q (w 0x8b6116838d0921 0x127e19b832707a9 0x13de37583430671 0xe1e1758387066d) (w 0x57e0b6817502bd 0x1084209819d0369 0x13d416a419d89ae 0x135e14983a685ab))) (q (q (w 0x18da27ac2c90c49 0xb9429b44ff896a 0x128e251868c85cb 0x197a280c0f10795) (w 0x142e34a85058d7a 0x144631584bb0cb9 0x5061b781410b79 0xdbe34a814b0cbd)) (q (w 0xb9228ac14b0cb1 0x209c32c42e581e2 0x180c0a586668a2f 0x184438f45198d3a) (w 0x143c2fb82930efe 0x196c34b868b0d2a 0x145628a85f48a4b 0x1942294c36f0bf5)))) (q (q (q (w 0x12ec25a864b0c2a 0x14c60a585ea8a57 0x148c2c1871f0655 0x81c0d986248a87) (w 0xa4c0788063079a 0x143c2fb81b90692 0x1a7434586950cb6 0x15861ce83df07e6)) (q (w 0xc74075829b0799 0x152429b86588537 0x1b2408785130526 0xcd40ad8510821f) (w 0x196414984a28a23 0x128c1b5858a8947 0x162c38f44a38d1e 0xa4c0a585fd06d6))) (q (q (w 0x1dfc37183f88a27 0x144c33085ed06d6 0x144e2518529063a 0xaf427fc4ff0d41) (w 0xc7413f85368a93 0xfca13fc58f0a46 0xf222b5c2e705d2 0x6cc072843f0b02)) (q (w 0x163c2918527063a 0x13bc0ab85bc8a4f 0xd241cb83f282af 0x124c228847f091a) (w 0x134c26a82070436 0x13e42c186250506 0xf342a785230366 0xdbc078831d0a6e))))) (q (q (q (q (w 0x1454345436f87be 0xffc1a784f289a7 0xd242ac44d58f46 0x3c4296850089df) (w 0x14b61fd84de89e7 0x1bd22acc2bd0c39 0xafc3124577857a 0x12d415e862c8aff)) (q (w 0x60c27845818cea 0xa642b181e70002 0x146c27c872d052e 0xf340b2840302fe) (w 0x6cc129854f0a96 0x189418e853700ca 0x160407882bf0a92 0x624183df0816))) (q (q (w 0x15741f983490865 0x62b580010802 0x59625d82bd0c65 0x2d61a180b509dd) (w 0x18b20c1c21509dd 0xa3433a84b50596 0x13fc2a180a4852f 0x5142db40a58c3a)) (q (w 0x149c2c142998be2 0xdac2ab44038e3e 0x196c13fc45304fe 0xa4c32a86610cbe) (w 0x1eec17787b48867 0x163c38483570872 0xdac2c185890df6 0x13be18e871f08a6)))) (q (q (q (w 0x13c638f86110a6d 0x122a03ac6e500e9 0x153c1fd84f9006a 0x3c418e853704a6) (w 0x94e42985fc806b 0x18f22a1c4bb0b31 0x15a436781850982 0x149c0d985350b06)) (q (w 0x1bd437984ff0526 0x14d616682cb0c4a 0x9ec0dc8207059d 0x13042c181848a93) (w 0x178c2fd80130a4e 0xdbc2b085ef0c02 0x7bc20584830526 0xe741f9834900c6))) (q (q (w 0x4e1ef84d50372 0x197c2f680f1021d 0xb2431280130b3a 0xf7c29a8549049e) (w 0x18c0f7829709aa 0x4e1ce83f30692 0x135a087c2cd0c49 0x1bcc27f836b03ee)) (q (w 0xb2c312832b0dea 0x144c292436f859a 0xa5c009836f0983 0x1a6a009c4d507be) (w 0xa4214bc6650d5e 0x4c34585150596 0xdbe41786548027 0x125434b44d78cde))))))) (q (q (q (q (q (q (w 0x1a5c2018694892b 0x149c186831a8807 0xc3621984030a0a 0x43a201c4a30d15) (w 0x135c2608403061a 0x135400983bb0c2a 0xe741f9834907be 0x43e25986928027)) (q (w 0x101a186c2cb0d3d 0xa5c087c10f0966 0xc36009830d0807 0x196a219c2cb0a21) (w 0x128e0cc81438286 0xb2c260c4bb0c65 0xc341dd84330d26 0xeec0a140138026))) (q (q (w 0xc341dd80130332 0x189424a80ee8027 0xc3634a82bf0c2a 0xc340b2c1650d25) (w 0x1dfc2a5872d0aee 0xc741ef82c10bee 0xd24345866f0d2a 0x4a186c39d07e6)) (q (w 0x42ac44338b02 0x292000c0130582 0x419584ff04fe 0xc3416082bd0866) (w 0x23a000c3df0026 0x414840a5805e 0x3ba000c013057a 0x60c0a040ef88a6)))) (q (q (q (w 0x170c0a285fc8307 0x17040a285fa84ff 0xfe42a9858f01de 0xafc312827f06d6) (w 0xf7c16082990306 0xeec186839d07e6 0x9fe0a285f48307 0x60c2dd82998582)) (q (w 0x4c18680010776 0x60e15e869e8003 0x592186c4c10d25 0x596009800109aa) (w 0xeec0c781450669 0x9fe13f85ba8867 0x59416082bd0865 0x4c00084d50306))) (q (q (w 0x4e18e875c8003 0x52c30182cb05c5 0x596000869d0cce 0xeec219c15b0b91) (w 0x434e866702ca 0x130615e82e282cb 0x180a26bc1650002 0x169a282c2c1028a)) (q (w 0x14142e4415982b2 0x1a740b284d70776 0x5540e440018002 0x196a0b2c6f50de6) (w 0x1bca09ec239027a 0xfd211cc61d0296 0x1e8c1ff834f0f26 0x17c41b585fc89af))))) (q (q (q (q (w 0x55c0e3865a8a0b 0x19bc01a85f6838f 0x15e201ac6950d16 0xa5437a45138366) (w 0x176c39285f6852b 0x11b41414525867e 0x594165813c8507 0xb2c242803482cb)) (q (w 0x1a4c312877304be 0xfbc37a84b30592 0x40b283df0d36 0xb341648238806b) (w 0x7bc07684168a6b 0x18c18a83090ee6 0x6cc18e874507de 0x189434f84ff0dda))) (q (q (w 0xfc435c819881db 0xd429a80ed0596 0x145a01ac1650002 0xd4076c68b0d72) (w 0x40b283f10ea2 0x197c0aa85dc806b 0x1bd416586b28a6b 0xfc432d86b90b7a)) (q (w 0x10fa2a4c00102ca 0x140c001817f02c2 0x5429d80f501e6 0x165c178853705c2) (w 0x154c37d85230b1e 0xc741b586fd07f2 0x13fc376832b0816 0x1c0412840038d3e)))) (q (q (q (w 0x3ce1658324802b 0xc7437e82cb0b39 0x1894079865f0cc2 0xc24001836f002a) (w 0xf7c1e28305062a 0xd435c839d0906 0x1524000816507e2 0xd6128869e802b)) (q (w 0x1ae41ce83c502de 0x5941f88549002a 0x5941f880ed0002 0x3b62bb80158002) (w 0x5415e82c10529 0xb043c6814081e7 0xe741e283150d6a 0x41f886b9002a))) (q (q (w 0x120c00140f581e6 0xfbc18280f5057a 0x400a83df01e6 0x135c0c1400381da) (w 0x3b600180150002 0x3b41f7816f0305 0xe00a80010006 0x1ae42dd82990d15)) (q (w 0x400a80f307e2 0xafc09e40038006 0xf340d98625059a 0x1a542ed850f01d6) (w 0xadc0e98062802b 0x1e1c20086f7047a 0x424c883904f6 0xe741fa834f0692)))))) (q (q (q (q (q (w 0x71414240638006 0x156c2a984f90a4e 0xdac18d40ed8366 0x14d2079c3f90e46) (w 0x17941e540f581da 0x156c27c846d0506 0x189416685530a46 0xeec03180f301ea)) (q (w 0xe7441c828f002a 0xf7c00080030932 0x3ae07584c480c7 0x3b62a980ed0bba) (w 0xdec1fc836b06f9 0x18c134857f01da 0xa3c1dd83df002a 0x424c839d1072))) (q (q (w 0x53c2ec40158006 0x1a2c1dd80638b76 0x41f78003002a 0x196a00ac003076e) (w 0x16f4076c5db029a 0x10c09c40f58776 0x7a410b819500ce 0xe0404f84f30856)) (q (w 0xe840d8823d091a 0x10b4222844b0e16 0x126413d86d500c2 0x56c2e94061851e) (w 0x3cc2a980eb0b52 0xeec24c80f500c2 0x4ec2fb4061851e 0x27e2de85db0582)))) (q (q (q (w 0x18404f82c1067d 0x18c34540618776 0xd241a7834300c2 0xe741ef83f51072) (w 0xc1dd80010932 0xc1db83ef002a 0xb042f540018002 0xe7430a83c48007)) (q (w 0xeec1f983490ad6 0x12d43144015873a 0x52c2f582cb00c3 0x18e32086510c92) (w 0x27e37a82c70471 0x18c161800100c6 0xb1c28a40638002 0x18a075c6470d16))) (q (q (w 0xeec11b40f3802a 0x18c00080f58c92 0x6620a6c2c70277 0x18c0a7c30d0776) (w 0x4ec161814d01e6 0x18c15e806080c7 0xaec00086510002 0x14ac314406180c6)) (q (w 0xaec1f982bd0692 0x400a84010aba 0x191a00ac06300c2 0x7ec20440618576) (w 0x1cb42c18013099e 0xa742a585230e12 0x114c18e84fb0792 0xdac3ad856c80c7))))) (q (q (q (q (w 0x3cc296801281e7 0x194403183810c92 0x193432986410c9e 0x4e20583df0c86) (w 0x4a031c0fd02d9 0xb0c0008015013e 0x4e00080150026 0x163c2b982d30e71)) (q (w 0x64420c409f86d6 0x40403140f385fe 0x53624a869c80c7 0x5861dd82c70945) (w 0x3ac000801301ea 0xbd437e40138002 0xafc31282c10c86 0x19343278649063a))) (q (q (w 0x1841ef82bb0c86 0x4e00a80010026 0x4c21382c30d3d 0x9c422140158002) (w 0x3ae25d862880c3 0x3d632580f5057a 0x53a0b2c31b0d2d 0x400a80f5058e)) (q (w 0x5407a82c30026 0x3d415d80130002 0x4e00a80130002 0x5632082cb0a61) (w 0x109a07ac2370c91 0x53e009800109aa 0x1a4a0bfc6ab0cc1 0x1ff43194183880e)))) (q (q (q (w 0x4c26a869e8323 0x192a0a7c14f0586 0x4c26a800101d6 0x4c0b0814e8027) (w 0x3ac15d801281d7 0x190429886488027 0x400a864881d7 0xaf400982c30026)) (q (w 0xb0412d40138026 0x409d85d10c92 0x16cc0a28002802b 0x192400a83f10d72) (w 0x6009813b0002 0xe00082c70279 0x5616383b90285 0x400a83b90331))) (q (q (w 0xc00082c707de 0x600082bb0026 0xf22001c3a10735 0x6e2009c31d1082) (w 0x12e43524015810a 0x12c431e413b896a 0x8ca0a1c13b0c76 0xc74256414f84ba)) (q (w 0xaec15e802882c3 0x4ec1dd851e8053 0x66602581208277 0x4ec2e281450d31) (w 0x11e20e2c24f04ae 0x1a620f4c31d0366 0xb0433141fb82b6 0x71409d85c503f6)))))))) (q (q (q (q (q (q (q (w 0x18ec15e86628277 0xd041bf41fb8276 0x52c16585fe842f 0x4ec31d869903f6) (w 0x7ee3a2808e8277 0x204094423781be 0x48406d808e8103 0x482128c0550473)) (q (w 0x10d212bc04b01f2 0x14fc1ac425b82f6 0x324063860884bb 0x74c0eb808e84d3) (w 0x54c0a8865a83af 0x11141a0878482a3 0x2d40e684e282a7 0x17ca05ac4630e56))) (q (q (w 0xb442f38091058e 0x24401486568123 0x131c12382788053 0x73603c81f88123) (w 0x482123c4250901 0x90c1ad42838152 0x8d61378234852b 0xe5c1e980a30721)) (q (w 0xd9418487d08533 0x974239429d86c6 0xade1a0834684bb 0xb4e07083170e85) (w 0x1824283814b0c25 0x1a4c0a285be85c3 0x13418942f18bf2 0xc160ad847a809b)))) (q (q (q (w 0x662049c0930bed 0xc2609e81b90202 0x13210bc311042d 0x1b142de404d800a) (w 0xd9c1a083648627 0xd1e105846a8637 0x1952097c42d025d 0xe0c40b435b82b6)) (q (w 0xff409e42e985d2 0x83c13882de86c7 0x71625c81c486cb 0xa6a196c32d093d) (w 0xb9c35c429b87c6 0x1360bc804c86cf 0x13ba0d4c1a90875 0x194312436f87c2))) (q (q (w 0x13841a7884c86f7 0x41c17f816c86fb 0xe2425284a70762 0xe0e1bb82fc86ff) (w 0xe4641b883d08bd 0x1f9a1cbc46508fd 0xd0419942ab8556 0xc4e19f83128667)) (q (w 0x7921cdc33f0bed 0xdc09442418482 0x48a01bc111021a 0x150c2d1410d843e) (w 0x6562b28194843f 0x8be1c6822f0921 0x4421e2c053011d 0x10419d43c9807a))))) (q (q (q (q (w 0xf36092813c8797 0xc741b7809f0eb9 0xa4417186ed09fe 0x12ba04fc6f30656) (w 0x27c37a432b873e 0x10e43f48358813f 0xf4e05d849a873f 0x13821f1c4c90bed)) (q (w 0x27a1fac6a7053e 0x27e1fd869f07fe 0x2172053c0bb014d 0xdc09143fd8942) (w 0x11c41b58180806f 0x744227418188ea 0x1d4c22541d1888a 0xe743a287ea8803))) (q (q (w 0xcc6198879c880f 0x102624e87770039 0x1cd21acc31d06b1 0x844123440b88c6) (w 0xb5616a8472848f 0x207220cc7370001 0x1d5c3d54425800e 0x21841a58760884f)) (q (w 0x10b61ff84ec8857 0xfa41a186eb0001 0x21f4c46109c6 0x97c0b343398672) (w 0x138419c83890e82 0x1c140f583a10942 0x1dcc383840b082e 0xbb43a882f70846)))) (q (q (q (w 0x9da12fc1cf07d2 0x6cc2b4427788d2 0xa2e0ad828a85ef 0x16a42de81550b69) (w 0xce414580ec8673 0xa2e297828481db 0x1721f4c3890601 0xf84009405d9002)) (q (w 0x1b405e81388027 0x2bc1248124817b 0xdf2057c00b0096 0x75c15c437d8932) (w 0x102e00f857483af 0x4920edc26503b5 0x15e02b81dd069e 0xc8c02784eb0091))) (q (q (w 0x208a027c06b0e7a 0x129c1bf81070216 0x1f7411d848c8217 0x8ee0ad86f483bb) (w 0x3042e382c10cca 0x12e409d80290216 0x99625a824f0d3e 0x4e211dc24f0475)) (q (w 0x1ae21a7c0f900ce 0x2f429e80a903aa 0x116a0eac0c1069e 0x1afc10c809f090a) (w 0x6340428087016e 0x1ae41d8802b00aa 0x14f417f802d06ce 0x40ea813501ee)))))) (q (q (q (q (q (w 0x16941a783b5059a 0x1bd40aa85e102ba 0x171c060869f04ca 0x12d416086650476) (w 0x12e409d824f0052 0x27e03986d68057 0x1bd40ae85a50056 0xa411d85c70182)) (q (w 0xb04332824f0d3e 0x12d4300802b896a 0x42c099842683ab 0x91409441338712) (w 0x174c14a849d09ce 0xbdc1d083510536 0x18940ce80b70366 0x84c10a820d040e))) (q (q (w 0x40f783b30842 0x93c0148355078e 0x69a11dc4b90276 0x15bc28d86c90582) (w 0xd540d982f7071e 0x69e1fd823b03de 0xa41dd8205038d 0x9140d38624848b)) (q (w 0xb340ce41a78476 0x199a0cec24f034e 0x1a740ac82150866 0xeec21b819d0b92) (w 0xd541e380010f7e 0xedc1d984b90276 0x1eb20acc02b0052 0x1adc42482cd05fe)))) (q (q (q (w 0x8d41058010833b 0x1efc0ac850b08d2 0xeec1db83c70002 0xac210819d0766) (w 0x93c01484b90276 0x82c19e415986aa 0x1efc28b8469046a 0x56409980010d16)) (q (w 0xecc1dd83b706aa 0x4ec0158421033a 0x4ce12780290972 0x10842348235068d) (w 0x16dc20387bf06b6 0xecc1dd83b70cde 0x1eaa0acc421033a 0x10ac3d5419d8fb2))) (q (q (w 0x69a0acc159034f 0xa40ce81590266 0xac25c813b049e 0x128c11a82768267) (w 0x101c3df83bb07fe 0x69c1db83b30842 0xa425c813b0266 0x5642e6841282b3)) (q (w 0x93c01481a70842 0x564103814082b3 0x4cc01481a70776 0x16940a3866482b3) (w 0x18040a3c207040a 0x67609984b502b2 0xdb412f839d0555 0xb3c108820b05b2))))) (q (q (q (q (w 0x8160a486f4834f 0xbdc37982150b4a 0x93c01481a705c6 0x1a840f781330c02) (w 0x4ec1ff81590c4a 0x67425a827b0972 0x11dc3cb82ec833b 0xd7425087310f52)) (q (w 0x80c0f5824106da 0xaac1b641a7901a 0x20340d382cf0422 0x7ae1278204834f) (w 0x80e1e887fb05d9 0x7c63b981b103e2 0x1bcc10a81eb0b49 0x69c17181f10ad2))) (q (q (w 0x12e409d824f0052 0x12d40ac860104f6 0x18940ce81ef0266 0xe241f284de834f) (w 0x41ce839083e3 0x12e409d81a703e2 0xa40ce877302b2 0x5643008147049e)) (q (w 0xa5a0a3c133096a 0x5640cec4b5057e 0x151c14f41a78266 0xb3c176846109c6) (w 0x122a0f8c7730f26 0x1b42102c7190fba 0xe3410282df029e 0x93c01487fb0f06)))) (q (q (q (w 0x51c13d84b90276 0x12d414b414f82b2 0x69c0f8814f040b 0x9ec25c813b0052) (w 0x4cc25a8159049e 0x1f3c012874a829f 0xbb20d3c833106e 0x1dbc23e41f18636)) (q (w 0xe1c19b840d0d82 0xffc04d87e10762 0x8461c483d507b2 0xcdc360876f08fd) (w 0x50211dc3d5070e 0x30c11d840b06f2 0x84429e82ff0762 0x12d40148389065a))) (q (q (w 0x84625c813b07fe 0xdcc1bc86b90281 0x4ec1ff84050052 0x51c0a782110972) (w 0x8ee014813302b2 0xa425a83b50979 0x7ac2d280b70dea 0x56409984b50c02)) (q (w 0x51c2404241849e 0x4c40ce837a848b 0x53c108829101e2 0x564300824f028e) (w 0x1c82098c133096a 0x13f42c3838f033a 0x10341d880b30262 0x8ec33a8241048a))))))) (q (q (q (q (q (q (w 0x1a841fd827b0052 0x12d425c813b07fe 0x51c0a782110522 0x2ce12781590266) (w 0x19d41fa83e10a25 0xa5c20f80b7048e 0x6742d286250dea 0x1a841fd860103d6)) (q (w 0x84414884b507fe 0xe040ac8133028e 0x12141278029070a 0x53c25c813b0166) (w 0x13dc0b787d08167 0x4c600082fb06be 0x3a41f3414f8e8a 0x4fc0a485e10b4a))) (q (q (w 0x51c059814f0dea 0x12d409981590c02 0x12e409d824f0052 0x3a61db83e68167) (w 0x4ce17882c10a21 0x1a7c01486930776 0x2ce25d80b3049e 0xeec25d81330d25)) (q (w 0x4ce12780290d3e 0x324063810902d9 0x42e1c4810b0eae 0x3a0a3c2fb03e1) (w 0xec20a7c2a9055a 0x1224246840d013a 0xb2431041598986 0x65c15c419d857a)))) (q (q (q (w 0x7ae423813a832f 0x4ea057c0af04ad 0x12e40f8c7ab06fa 0x16c419285b90056) (w 0x4ea108c3250596 0x906000823b8972 0x1dec131845105a9 0x13a418281f70002)) (q (w 0x16e421485c30276 0xcd401580b30972 0xb342d785b1064a 0xd541e383250596) (w 0xad4159844d051e 0xce416380f50422 0x8462de832505a2 0x6c43c483ff0405))) (q (q (w 0x7dc1b785690b82 0x2cc25c85c30276 0xa4c2dc83350056 0xb1c16680f50b5e) (w 0xb2c2d882110b92 0x80e2de832505a2 0x1cec22383230f55 0xcd401585b90dae)) (q (w 0x84603982cb0b62 0xdd418d80550ebd 0xbb4179876a848b 0x8442db424786ee) (w 0x16f40ab83250406 0xe2c03685ac8407 0x846223871d0272 0x1c5211dc3310475))))) (q (q (q (q (w 0x13404285c30632 0x172417b81ef03ee 0x2ba026c5c1000a 0x8ec02683ed05d2) (w 0x3d410880670096 0xb342d785b9058e 0x16c410185bb01f6 0x55c19283390596)) (q (w 0x712026c5bd05a2 0x2c08180cb094e 0xb0415e85b1000a 0xec400c82b682af) (w 0x16b41f482ff0f56 0xe2407483d50f62 0x16c425a85c7038a 0x207c09d4019866a))) (q (q (w 0x5040ab8018838b 0xaf416085ab0626 0x4ea00cc04d0b6a 0x52434d407580ea) (w 0xa20abc6010b4a 0x124409d42118776 0x93e16088428477 0xcba12fc4a1055d)) (q (w 0x4ea131c2bb07fe 0x1e6c0a042658db2 0x9ee000877a84ef 0x16d2148c4250275) (w 0x1a420e404d809a 0xa1e12a8286852b 0x82411fc2c1047d 0xa7e37c813a8537)))) (q (q (q (w 0x16dc0a282c10be1 0xabe1ff84088557 0xa41dd82ab0cdd 0x24a167c2bd0dda) (w 0x15442fd42d58582 0x42c19b42d985ea 0x20843de83fb05b2 0xabc15e82d50712)) (q (w 0xb04301410b87be 0x1b7c1fc80290216 0x6042b9857b0b1e 0xabc20d806506d6) (w 0x8d418a817b0862 0x42c16085fc8217 0x42e167806503de 0xaf410a8421043d))) (q (q (w 0x42c157825e8303 0x8d418a81810862 0x17e0bd82cf00be 0x19402f81d500b1) (w 0xb042fb405f859e 0x17e167806500be 0x17c11f820f049d 0x17e14d82cf00ca)) (q (w 0x17e02f84d90275 0x4ea085c3890275 0x8a409d4181844a 0x89624e813a843f) (w 0x4ea114c48b0275 0x123c09d423f891a 0x97e1ff813a849f 0x4ea14dc4830955)))))) (q (q (q (q (q (w 0x121409d42cf8d9a 0xb66241839285ab 0x4ea171c38d0275 0x120c0e142e9890e) (w 0xbc624185088387 0x4ea179c7370275 0x1adc09d42f58f1e 0xc162ae813a85f7)) (q (w 0x4ea189c7910275 0x1fec09d43158fe6 0xc6e400813a8633 0x4ea192c8230275) (w 0xbe409d401d803a 0xcb6241844085f3 0x4ea198c81b0275 0x39c09d4335894e))) (q (q (w 0xcde3bb813a81cf 0x4ea19cc7f70275 0x13b409d422d845a 0x50e2418142868f) (w 0x4ea000c0010275 0x212409d435189b6 0x8d611a813a86ab 0x1f7a1adc4830951)) (q (w 0xc09d435d8906 0xd7e20c813a8007 0x4ea1b6c3fd0275 0x5bc09d422f845e) (w 0x4c6098813a82df 0x4ea1b9c42d0275 0x77409d405d80ba 0x5660ac813a83bb)))) (q (q (q (w 0x4ea1bcc3e90275 0x9ec09d426384c6 0x4ee157813a84f7 0x7fe10081ff0019) (w 0x80604a81110249 0x18aa101c15b0405 0x7f2157c2030972 0x18aa093c2b1024e)) (q (w 0x18ca1bdc5e90582 0xb9c21e421d843a 0x88e111862a86fb 0xb7a10ec5cf043a) (w 0x36c043405980b2 0x18ac13a805886ff 0x9d60a2814b0b62 0xaa440582270149))) (q (q (w 0x16c43158599023a 0x5140a5814904ea 0x1d142f48633043a 0xfbc1dc8028814b) (w 0x2960528142823b 0xac41da87e309c5 0x51431585cf0b62 0x17a43198191027e)) (q (w 0x5140ad837a8293 0x18ca1bdc5b10c66 0x2fa0aac22302aa 0x88e09c80870096) (w 0xdec0aa811d0b9d 0x23c0a4862e823b 0x7f411380d900a6 0xac402c826d024e))))) (w 0x49e08e81910c56 0x1b43fa82830c09 0x3cc07900ce 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,995415378846400626),(1,9335173996571838972018),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053941280395296874),(9,309517352166097983006294269966),(10,7084342444709834227848),(11,8597119583838369095820),(12,120410952892440),(14,9187577556224219463794),(19,1040418382992457758),(20,214),(21,16644300855),(26,16644882529),(27,544759510679549846363074363538),(38,12886147096),(39,936862535705043083),(43,61964385023750113577902234),(44,106115490054198),(46,129208120082546),(47,927847637989056527),(48,7121285482350571135129),(49,1022419930287661190),(58,1032479775902164654429017956383),(60,4462647626751780346453634072043574),(64,66498631664601462463430801),(68,7121294485151041167390),(72,1103487474238668968),(73,1135026963468754974),(74,990895282651816076),(79,8523364149783822516369),(82,995395583811149878),(83,64987511238522682488291475),(87,544757696220778661555605741707),(88,121508719665298),(89,16173719607),(90,9335137998015013953709),(91,132505379938449),(94,716157013416091783),(95,716156463526002742),(114,11585037196439035723823),(115,9335174000970690699378),(116,1121517817948725405),(117,105565599809594),(118,12886179992),(119,896306371543924372040243961903),(121,1040455773166362759),(122,105565599760442),(133,120410953375858),(134,623988277804297955955510034580),(135,126456723390585),(142,139103053463606),(147,76471273417123188633116726),(151,76171514199739022441808041),(152,8523391177432659263602),(153,1884215),(157,1121525515335147634),(158,12886196380),(160,10604445840),(161,16644489331),(163,8523364152535823220878),(166,1135039063197065312),(167,869298643206906003),(168,12886179984),(169,8707921672962785812686),(171,136350046224504),(172,75264229494198740293148786),(175,9298240006262598221958),(176,267427390608980068933149515790),(177,837756402310848570),(178,131954281480304),(179,819750800968704134),(180,94018043199622),(181,98416425255046),(182,124804368777350),(183,129208120057970),(184,9298276025712023183453),(185,92918531571846),(186,95117554827398),(187,99515601338502),(191,131954281529456),(192,100617462112370),(193,126456723390566),(194,14020088509750865256508),(195,9187347845151808798750),(199,129204831371294),(200,100066161860662),(202,56221766037669437796352171),(203,623997044324473749823011897524),(204,8117274542246028517515),(205,98967590625448),(206,12281446446),(208,1080916691489529903),(211,69823804979453883109982376),(212,101715027239046),(218,9298280541963685331113),(220,12886196368),(225,837769598262722675),(226,1017933926738837618),(227,12886147216),(228,136351656935452),(229,9335043388333347782801),(230,7711446172624418381967),(231,16980254908),(232,1058470170803470504),(234,16643448862),(235,623984651026852626166946341000),(237,6752323568832181616776),(238,614085060385566118166249226354),(239,9335043392731394293913),(242,98968060395688),(244,264946674421302480245042307086),(245,1058472919313989746),(248,1139547609352339570),(249,7674552679528794251400),(250,71335294236807155986841738),(252,941338644119191692),(253,995392284404056200),(254,869296444452053046),(255,810745251450986635),(256,544759510679549846363074297994),(257,83569394016321),(258,136352328040503),(264,2039961),(267,1080992017700995275),(270,12215091254),(271,99517816004722),(272,11585073225236054728730),(273,4219134909948060905287810949382198),(274,136905640812658),(275,7121262966551994310710),(276,134155586650226),(277,100066161770513),(278,1017931725567844466),(279,1017931725836279922),(280,837769598330101906),(281,837771247731761298),(282,1121523863517569138),(283,8154294143277977444492),(284,544756487922148345432622899340),(285,124258908258418),(287,134154512908402),(288,995415378846400567),(290,7637875370761229836430),(291,7933054828629254725777),(295,1099002567986659442),(296,544756488992145071750031548561),(297,8855491084563197567006),(299,8117283551094550700171),(300,15436529779),(301,1117024664621220021),(302,34156139261164601313984526),(303,129208120270962),(305,71335294367415393269940338),(306,1139547609016713330),(307,932325396946477086),(308,7932964730244871307328),(314,9187325325499370487839),(315,8892199941622528721048),(317,76473745632143375913828466),(318,1116991675178483767),(319,981871590386704474),(321,8117274542246364078220),(323,11584821020907001929754),(324,106115288629401),(325,37783211921946417352228890),(326,113262583857230),(328,8486470661086043594866),(330,61057211016662830317445259),(331,136352328040568),(332,121510397894811),(333,1117027411990839411),(334,121509995208846),(335,1062978720179241074),(341,927847636311744590),(343,7084369463007251275867),(347,923349533773119624),(354,106115087073334),(359,842271545871089778),(361,8154379716068944035988),(362,134705409843314),(364,981901281160478835),(365,614090803558139169737283010694),(366,98967590600800),(368,864777999672754310),(369,118211661160562),(370,264946977058590268120166260767),(372,134704335839346),(376,136352327688256),(377,986406529451376754),(378,76171477279255118197964914),(379,37782879758955350617096239),(380,9298276030114096889970),(381,1058473471284658290),(382,968388282986668167),(384,118211594018951),(386,124259646742642),(388,8117432186375599456395),(389,981899631557959818),(390,15436529760),(393,1062978720179503218),(394,74962256311735308865028210),(396,15168348274),(397,129208120156274),(399,114852565058373787260248124),(402,68312389450507019835555954),(405,138555110105268),(406,9298280536463375671411),(407,8707921672960638042284),(408,8338874179505261527154),(409,1053962173599563979),(410,986406526230118514),(411,1121520564311597170),(412,1058472919582457970),(414,981883686357368922),(415,86871888822369),(419,124255217016946),(423,716158662482206859),(424,990912328974811250),(426,1058473471284396146),(427,12322906976431257542726),(428,12322906976431257542670),(429,138555110105203),(430,119860928594035),(431,8154429267762761384050),(433,9335038905077034369178),(434,869298093518168209),(435,14430052505),(438,1139531664151781490),(439,571966081251154743316013768764),(440,856725237389638869256136818714),(441,1058472916428152946),(443,116562259992721),(444,986406525491798130),(445,12215058486),(446,16644677784),(447,7674534667329509376140),(449,968390482009923719),(456,69823804979456633566838958),(458,869295894763380881),(459,1085481873164337325),(460,8043649714780571410522),(461,86871888822302),(463,32644945174223510810738702),(464,124806650757288),(467,37783101309053563100954672),(478,16711778457),(479,995413729243398294),(481,7674768869354344947848),(482,7674638263315883761800),(484,8043618172539877081231),(485,1053962173398212751),(486,8117432186925355319436),(488,129207784546474),(489,7932928700348475007112),(494,9187559540726467059880),(497,927828391099752463),(499,121510733349021),(503,139103053611165),(507,66800715464475091397607563),(512,71335294236808805858263178),(513,136354878455966),(520,8523413684433464967302),(541,92369178402950),(545,869297544769175709),(550,810742502202212376),(554,1058470170803527819),(555,9150553451042148909206),(559,1040449725651345550),(567,13577366650333239771216),(572,24181431311148993462222862),(587,6936682921528617214091),(593,12886196376),(603,7121294487350735511648),(608,138555109679228),(617,119859653623898),(626,7674750842310646415500),(632,309519165923766794971609792538),(634,1499182),(636,3547451),(637,309519165923766794971811274812),(640,12765561280206010277919),(642,8855364983771751915550),(645,128655746596970),(646,32644945066126123295170586),(647,981897975645864011),(650,981890282487029850),(651,981890282084376666),(652,138551351296124),(653,3547439),(654,1080944184179867760),(656,8855301948225745174700),(657,3383643),(658,10604478616),(660,128655746646122),(665,5756041752418271895617),(668,37783101309060161311834191),(678,981864992377716826),(687,1022604971449958754996294475818),(691,34156139382775536758947882),(693,138553297944777),(696,5030631863957386563715866889134251),(699,16644579424),(706,3416445),(718,7600923336362504347663),(720,986375739971518560),(770,819735405792378934),(771,837749804301860922),(772,864771402066083904),(773,927821796849270862),(775,1135006073687965820),(777,80273610948704),(780,66498742345067553988214924),(786,1425454),(835,16644751542),(847,16644882614),(852,14228791500),(860,14430077081),(863,9150666051479267770566),(864,14228791499),(865,116562125701262),(867,309519165923712734181814820878),(874,1139543212648366288),(877,12952387614),(878,6973580914923319853086),(884,1134987379708313724),(885,1040449725382910154),(889,136352328237120),(890,16644489312),(893,3383631),(897,8080597228530393317516),(903,11585037196439035699226),(905,792727552393306248),(907,1116998273120780461),(908,1135043461982617789),(918,3481963),(926,114363102093451),(927,968390482010407111),(930,1810641),(931,8486470663288824971407),(933,968387729405624455),(938,118211594494102),(939,120410617782426),(948,1139539913509396685),(950,6789090952341408063623),(954,1121523315976364201),(960,74961333870937287085834423),(970,1044962120432017577),(972,968389381894381703),(975,8560329705972183711912),(978,16644751565),(981,16711868620),(987,7084346957107501006992),(988,986403230916870298),(996,986399382491603098),(998,1058470171206344843),(1000,14832722120),(1005,136355079962836),(1006,851282596369686674),(1008,1040449725315375251),(1010,968388832742547601),(1014,8117414170877511278732),(1015,136355549880497),(1018,6715331001493094449206),(1020,819754099772031030),(1029,7121294492848293650486),(1031,837768498281513018),(1036,7932816107058786025568),(1042,8043748777478558138458),(1044,986406526230118547),(1045,995415928601813145),(1053,1044962121573064870),(1054,127008760782983),(1055,995409880751382670),(1057,810742502202261534),(1068,990912328102027403),(1073,136902889160734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x52609c80c10051 0x4540e7415580f2 0x68c070415582aa 0xacc15a80bf0ff2) (w 0x2140aa812904ae 0x45c0e7415580f2 0x55402580bf0272 0x68c048407980f2)) (q (w 0x45c05f80e109c2 0x21c111804b0226 0x1e603c82c1011a 0x154048c6b90051) (w 0x18140548121022f 0x1e4033806d0fea 0x72c0ef87f880f3 0x1e4016802f0fea))) (q (q (w 0x1e610e811d024e 0xb04315815b0c65 0x18ca08ec0790b62 0x16c408e85e9028a) (w 0x8ac2cc407980f2 0x18ca08ec2c100f2 0x474093c62b02ba 0xb4a03cc0790b32)) (q (w 0x21a08ec2eb074a 0x64208bc21d022e 0xb7c302862b017a 0x12c08c81130152) (w 0xd3404840bd843a 0x44e15482268123 0x18ac0c88257017d 0x3843a280810226)))) (q (q (q (w 0xd2c0fa4113843a 0xc3c1d382ed0c6e 0x18c418582cd07c2 0xa4c0a480f901f6) (w 0x18ac0c882c70c52 0xddc05b82270c72 0x18cc08980ad0156 0xda4048808503de)) (q (w 0x87403c863f022e 0x19c03686048227 0xe040098636822f 0xd441d883150c62) (w 0x85c3ed8143085e 0x8c00f81af0622 0x16c03c863f0042 0x202c316863306d2))) (q (q (w 0x64431582df043a 0x18dc19c869e8027 0xf8407884f10962 0xfc02083db0c62) (w 0x18a431e80130c0a 0x844147811b022a 0x64431582df0886 0x18b431c81170bd2)) (q (w 0x2b40548377016e 0x44c03e80790c7e 0x1812009c21d0c66 0x38401e809b003e) (w 0x874048801303f2 0x84434340138226 0x7c10e860507a6 0xd7a03ec11301c2))))) (q (q (q (q (w 0xf40668121014a 0x19c025806b0082 0x38400f807d0016 0x18aa00fc113043a) (w 0x23a03ec2270322 0x1f400f8013017a 0x7c05580a9022e 0x4a2009c21d0226)) (q (w 0x9c4113880b03f6 0x7e06e821d04da 0x21404380b70a41 0x4c4039829080fb) (w 0x3dc0e687030242 0x644166807d022e 0x12c400f862b0e2e 0xeec35c863d00aa))) (q (q (w 0x37406b821d076a 0x90c0eb40918026 0x3dc09c811f039a 0x26e06e80d7058e) (w 0x64205ec0a1047d 0x4c10e80790136 0x74c040409b8c56 0x214043807d0e8a)) (q (w 0x26c0c882cd022e 0x4c06e821d05d6 0xef4343407d8c56 0x1f6048807d0103) (w 0x87403e80550101 0x14c00f407d8122 0x4c10e807d03fa 0x7e0e982b88027)))) (q (q (q (w 0xcd405480010241 0x18ac0c880c1022e 0x1f610e880b0962 0xbb4302803f00ad) (w 0x87408f80ad0152 0xb4c03e87a480af 0x2a4039812100fb 0x9e40c881170172)) (q (w 0x5f402b880b0c56 0x1f202bc63d043a 0x64408b80730172 0x48412182a90c56) (w 0x15c3fc80ab023e 0xb7a02bc63d043a 0x644315880b01be 0xc410e80570fea))) (q (q (w 0x1dc03d802f005a 0x9e202bc2110026 0x1fd40a440738486 0x874405862b0322) (w 0x15c009802f005a 0x33c24b80be80ef 0xb410e87f50272 0x1f603b80570026)) (q (w 0x64431580d300b1 0x166009807700fa 0x8ca040c07d0149 0xc1411f80630142) (w 0x22c1a482ed0746 0x18e10e81fd0412 0xa64031811d0781 0x20fa031c21d023e)))))) (q (q (q (q (q (w 0x41da82ed06ee 0x15c016808100c6 0x1dc31985e904ea 0xf9c03e81910c56) (w 0x1640098031043a 0x14c0fe82d280af 0x18ac10e805700aa 0x15e02c807d0322)) (q (w 0x2ac06c822705bd 0x7f416f4059843a 0x15c094805300fe 0x1f40c8862b00b2) (w 0x4e10e801300ee 0x4c2cc8127058a 0x114c18e825c8027 0x4e009837a80af))) (q (q (w 0x16634381430001 0x1e2031c20d0789 0x1f615e80778972 0xaf403c886303a9) (w 0x1f4251407987e2 0xc5c043407d8256 0x128c16580768103 0x1f4160807880ef)) (q (w 0x246063881880f3 0x26e25c82cb0025 0x3b403bc07900ed 0x1dc160839a80f3) (w 0xcd203bc07900fa 0xc940e28347013a 0x1f6299860880f3 0x2760dc806b05c1)))) (q (q (q (w 0x296035837706c1 0x4f401d80450241 0xec27282ec808b 0xddc03580a50646) (w 0x1ae1d580288077 0x2961d683b50d85 0xa84375825903b9 0xaf408f812103f2)) (q (w 0x29205cc0510646 0xeec35c80b9007a 0x32c066806b01a2 0x8fa035c2bd000a) (w 0xdc15887dd0e32 0xaf40a182bd0002 0xed41dd81010206 0xaf41dd8058814b))) (q (q (w 0x1ae402887030242 0x3341d580d1014a 0x1ac15e80050196 0x1ae16c800080b3) (w 0x14602883f70249 0x1ae17583eb00d5 0x48a052c20b072d 0x128a05cc3e701fe)) (q (w 0xeec25140bf8d72 0x97c18c83908197 0x33e3a286ea819b 0x1e7a00ec4c30039) (w 0x34612f817b0302 0x3440e8818b0461 0x1a72068c25f06aa 0x172069c603028a))))) (q (q (q (q (w 0x98a06bc25f0ed2 0x11fa052c459014a 0x54c05282b70f6e 0xf4418a84590626) (w 0x634085801d04be 0x7ac1d881930036 0xc6c02e845f05f6 0xbfc41e80f302de)) (q (w 0x6240cd401b84be 0x103c36a8571065e 0xb9c05a8570803b 0x6b40d580e0814b) (w 0x741aa80a50336 0x8ec1d8821f012e 0xdf4171822f045a 0xc84194827b02d2))) (q (q (w 0xf4422e83130682 0x97c06b805d05ce 0xc6417a401d8036 0x342052c25f05c6) (w 0xb6a05ac23104b6 0x6fc05a82f902f6 0x17417383d1068a 0x6c052815f04be)) (q (w 0x11640af834508aa 0x6c052805d04be 0xaf415c83cc816b 0x8a438c83cc81a3) (w 0xaf416580d10302 0x1f3401c835f016a 0x6ec0e083130696 0x2940b48043008e)))) (q (q (q (w 0x1741e882eb0036 0xcdc006403984be 0xcc2023c25f0eea 0x70402384110752) (w 0x6c00581bf0376 0xe412f805d07a2 0x5e40ca4047803a 0xd5410f81ed02ce)) (q (w 0x8bc11681590476 0xe4023816905c6 0x97c02e83d10036 0xebc11d401d803a) (w 0xe600e825f05f6 0x6c01282ff03d5 0x9605d83be8037 0x752023c28f0501))) (q (q (w 0x1a0c095805d8776 0x72052c2cb0c72 0xb040b240b5818e 0xb8c05340a5814a) (w 0x52c16385fc81a3 0x16206bc6970cc2 0x42c1ec40598016 0x44e01682b681e7)) (q (w 0x1a740a584c10ccd 0x34c2e486030776 0x4c25a85c681a7 0x14c15a8128822f) (w 0x196407886408237 0x49e0ea8012823b 0x23a098c145057a 0xdda0a1c2fd0876))))))) (q (q (q (q (q (q (w 0x8240a1c1430766 0x504139818700a6 0x87c112823e8293 0x67c41d81328297) (w 0x210c107808f002e 0x91413382e30296 0x12e43d5837500aa 0x50419f8149072a)) (q (w 0x4c40a282bd0026 0x17c36340178582 0xb9c3018431004e 0x61c3d580e7046a) (w 0x17f40f788430112 0xb7c13b85050972 0x5c15e80130112 0xcfc36d82bb02c6))) (q (q (w 0xb040988145030e 0xaf425c8012804f 0xfec2af858280bf 0x124c03c80e909a2) (w 0xdbc0d984cb04fe 0x17ec12984290bfa 0x17c0c781330166 0x83c16f828f0dba)) (q (w 0x4c1688187004e 0x58c00b85f1057a 0x50419f86db0576 0x9e0a281310582) (w 0xecc30c80e90001 0xab402984b901d3 0x50419f802702fa 0x4c09880170582)))) (q (q (q (w 0x9cc16f4017857a 0xfec0d34027841e 0x6cc29c85670556 0xf8409d85c108a6) (w 0x7bc2e485c30862 0x39c13b841b076e 0xaa411a85b305be 0xaf40bd82bb04de)) (q (w 0x6419f805f0b76 0x1702098c625002e 0xdac0d985b7019a 0x132c24983f90516) (w 0x189415e81330852 0x3362aa85b304e6 0x1d4066812f0b85 0x16cc2e480f107c2))) (q (q (w 0x9c15d828f0562 0x4c4226820f04e6 0x16ec15e8013057e 0xcfc02f85ab0282) (w 0x23a00cc0170032 0x3a41bb83830352 0x14c10483950766 0x17c00c817d055a)) (q (w 0x45a00cc33f0282 0x5e00b8019057a 0x5a00cc4b50025 0xe5425b40178582) (w 0x50c074402785be 0xb5c16e80530972 0x5c2bb802704de 0x15da066c2bd0026))))) (q (q (q (q (w 0x4b40f340e984e6 0x13e4072828504aa 0x124c268858d0a36 0x53418684290996) (w 0x17dc15e8013036a 0x1a540d982df051e 0x192415886f50d3a 0xaf4074844305be)) (q (w 0xafc31282c1002e 0x10a401c40e5819a 0xe402c816a8073 0xc34196801b003a) (w 0xaf400b82c10aee 0x39406682df0562 0x6e00b80cd01d2 0xe611a813b07b9))) (q (q (w 0xfec0f181a707c5 0x6cc2be85670a36 0x10c434a814d08e2 0xe407383b70836) (w 0x1a5c15e826f046a 0x15dc32482a90c4a 0x82416e82bb0972 0x6c0f78215041e)) (q (w 0xb0400b82bd0026 0x5041608525057e 0x1640b940178582 0x1d42aa401b8186) (w 0x1a9c348865107f2 0x12d434d860102e2 0xda41a087b90972 0x8e41dd83b90d72)))) (q (q (q (w 0x38408a80b10232 0xa3c15883d30036 0xd94017827100c2 0xaf40098017041e) (w 0x23402a86a88037 0xdc05680d9010a 0x46c007403985be 0x37401b40598152)) (q (w 0xac416f826d00b2 0xaa4156860e80c3 0x6c03080d280eb 0xf401c4061802e) (w 0x14c0928201012a 0xb7c136833d0073 0xab401c403d8732 0xf84013826d05ba))) (q (q (w 0x6c00b8061007a 0x14c3f6402787be 0xf7c16f82890073 0x12e403c403d802e) (w 0xaa415683a100c3 0x4c013803d00f3 0x4a013c01b057a 0xf600d82bd00f2)) (q (w 0x5c01e828905bd 0xd9c1f3803880f3 0xf416f801700f2 0x14c11b82008073) (w 0xf0a007c00b001e 0xdc35c80df0e8a 0xb7c136800f01ba 0x3e01c801b002e)))))) (q (q (q (q (q (w 0x8840c284930451 0x153c29184f90b06 0x203c07883a10a02 0xcac02f824e807b) (w 0xb7401e83810776 0xe643ee80750742 0xaa41568089029e 0xe4007828f0562)) (q (w 0x5c15e8013004e 0x1db2007c2bb0036 0xa7400040278186 0xfc4050824d06b6) (w 0x1ae405c8095023e 0x1ec03f80830776 0xe605583d30062 0x14e3a2873d0001))) (q (q (w 0x14c0e1835b0499 0xeec1dc810307de 0x5dc025811f0252 0x9b405580270072) (w 0x1840094039857a 0x1861d082bd00a7 0x7941d083bb05f1 0x1e4001827c80f3)) (q (w 0x5c15d803900be 0x82400d82bd0026 0xe0411d4039801e 0xcf41f0805f007a) (w 0x1d41d082dd00c2 0xaa4044814f0fba 0xe414782a10562 0x4c00d800f0412)))) (q (q (q (w 0x174009400f857a 0x15da00dc017057a 0x72201cc0170776 0xaf401c813f0776) (w 0x3e00d800f002e 0x4c1dd84b502ad 0x3e00b800f057a 0x3a00bc2e30179)) (q (w 0xb2c093400f8582 0xec200dc12b0776 0x4cc009403986ba 0x2341a68084807b) (w 0xf6165803c80bb 0x3c09c80fb01d9 0x18603681c680bf 0xe400d800f00be))) (q (q (w 0xe600380c905fe 0x146c27c828703c1 0x143c0fb83cf0a9e 0x6cc0ad868b0d2e) (w 0xa3c0f8866680bf 0x1cb414280ef03aa 0xdc42a7854b09f2 0x17c32a86610cb2)) (q (w 0x142c05981b3001e 0x4c312804d01ea 0xb2c16681350e96 0x6c095800f01c6) (w 0x42c163801d0702 0xe406482ff0762 0xe403081388073 0xe600d80c9001e))))) (q (q (q (q (w 0x13600d800f038d 0x1ae201cc0390079 0xd4425181b90226 0xf61bc8039001e) (w 0x17e1f383b90945 0xe4007813d007a 0xeec2588296807b 0xe4251803d00c3)) (q (w 0x1cc094403d801e 0x2405581db004e 0xeec06180630426 0x1ae402a802d011e) (w 0x3c01c81b9027a 0x8643ca810e804f 0x14161820103a6 0x21c037808f0046))) (q (q (w 0x640dc813d00aa 0xc0403580270fde 0xeec14b803d000e 0xb40438071011e) (w 0x6e409e86b900aa 0x3c2518039001e 0x3c0dc40238072 0xb425140278072)) (q (w 0x9e01c800f004e 0xeec14b82ff021d 0xb600780390946 0x3c01c87990945) (w 0xeec2598296807b 0x18e00780390946 0xe7c287831d0a29 0x8421a841507f6)))) (q (q (q (w 0xae402e817900b6 0x14a40558453003e 0xb64088801d0242 0xc3c09e802706d2) (w 0xddc146834d0776 0x6e41da80b702fe 0x18c0c1800501a6 0x8c3a2834b09ba)) (q (w 0x1ae4016803d000e 0x3c01c84a30186 0x862588350803f 0xeec14b8745003e) (w 0x8c25183b50d82 0x6200fc039001e 0xa5c061818d04c2 0xe400784a30776))) (q (q (w 0x60c17f83b105d2 0x44409080dd0966 0xa6c15a83510012 0x1400f824b0e32) (w 0x1d14061813d000e 0xd3436083bb052e 0x8c25183b50d72 0x62003c00f0072)) (q (w 0x128c1dd82970586 0xe400780070013 0x3c01c8008800f 0x2401082008013) (w 0xa5c360834d000e 0x1d141dd83b50d72 0xe401184a3027a 0xf5a002c00f000a)))))))) (q (q (q (q (q (q (q (w 0xb82003c38b01fe 0x4f4002800710b2 0x3c09e805f001e 0x3fc1b180d2800f) (w 0x26007813d0716 0xb8400fc3270d71 0x3c25180050012 0x7c2514009800e)) (q (w 0x8f4086401f801e 0xe2c053882b0246 0x1400f82e10152 0x1334007813d0946) (w 0x40c07f82e0803f 0x4f40038009003e 0x20a2003c005001e 0x14a004c0c7020e))) (q (q (w 0x24002816d0596 0xee43e4401f800e 0x8606081390082 0x3cc1f3830f0101) (w 0x19c02580130972 0x7c01081c70596 0x184a00fc007001e 0x30409c806700fa)) (q (w 0x3c00f80ed02a2 0x7e0038009000a 0x42407d807d0b41 0x3c0038009003e) (w 0x6c0764007800a 0xecc0154009801e 0x9a200fc2cb0026 0x3c06088250406)))) (q (q (q (w 0x4c04f81328043 0x13c12340238596 0x1c011802106ee 0x22c0d28032804f) (w 0x3e4057402d810e 0x15ac1a4802c8067 0xcc000807707e6 0x30401080670096)) (q (w 0x12e405a4021800a 0xabc13240398796 0xe41a981d90572 0x26404b874708ae) (w 0x90409281210492 0x80c0168609026a 0x4c002800f0a2e 0x9c010834f0596))) (q (q (w 0x1541738007003e 0x3dc141402d8012 0x12e4001802a8073 0xb2c00981290572) (w 0x6c0164003801e 0x181c01c80f48037 0x4e408a84e28057 0x7a417b805b0dd2)) (q (w 0x44166862503ee 0x5cc28e84490006 0x5a4305817702ea 0x3c2a6860902da) (w 0xb2c0098007000a 0xdbc3334003869e 0x25c285865504ca 0x100428b820306fa))))) (q (q (q (q (w 0xa441668121051e 0x25401c80a505c6 0xac04d800301ee 0xd241a080b70696) (w 0x3c02a801b06d2 0x9c010834f000a 0xe0048007003e 0xbb43aa84b905c5)) (q (w 0x80a008c2cb0026 0x442a686090d72 0xd3c0038005001e 0x1c00f80270042) (w 0x42001c0030012 0x141a78613003e 0xbda008c0090006 0x1a5434e81970342))) (q (q (w 0x74124809704ca 0xe404a812106fa 0x12e400082e30522 0x184c07b801100aa) (w 0x1c002834f0046 0x196c32482cb0026 0xc1668625001e 0x91412340118012)) (q (w 0x24409b80330482 0x7c00180110182 0x2400382cb0026 0xa0c16c4003809a) (w 0x261758349069a 0x4615a82b30019 0x73c10d81b3008d 0x62c16482610c4a)))) (q (q (q (w 0x440e7401b84d6 0x314075813d0036 0x1400182e10946 0x12fc268401f801e) (w 0xa4c0bf845308de 0x162010c2970a32 0x8400d801f06da 0x12c427c85850ae6)) (q (w 0xd5c2a285410df6 0x134c075813d06d2 0x1d14177828d000e 0xa5c0dc83b5016e) (w 0xc1c00283030776 0xc00784a3018a 0x14a4258801c803f 0x3141dd8297003e))) (q (q (w 0xc0c001800f0946 0x81200fc307000a 0x8600784a30776 0x2600480a305b1) (w 0x7c00980030041 0x3c428684f4803f 0xc7422984fb0126 0xe04269801d0a52)) (q (w 0x84009800f0a32 0xa4c0bf84b30306 0x128c1dd82970a32 0xeec2014021801e) (w 0x1afa011c00f0946 0x8401184dd05aa 0xee409e83b10012 0x6e405b87450776)))))) (q (q (q (q (q (w 0x128c35c834b076a 0x31400c4009801e 0xa3407580070012 0x128c1dd8297003e) (w 0x14a2004c00f0006 0x92c02c401f853e 0x5c28c84f90036 0xd5c37983e10a8a)) (q (w 0xbc41b9852905ca 0xda400282ef0606 0xa3426980eb0372 0x242f680070cb6) (w 0x4841dd83b90176 0x1ae41a687450252 0x3c09e84a30152 0x48405183b10006))) (q (q (w 0x2a435c8745069a 0x3c09e84a30176 0xeec17840178006 0x6e00780030946) (w 0x12cc0f4801f0305 0x7bc0ff86250b3a 0x36c1e48043002a 0x128c01b83cd0156)) (q (w 0x12c14684d301d6 0x67200ac1b9027a 0x13e414286f30366 0xc5429483710a9e) (w 0xe043c086f2803f 0x541478035003e 0x196c07583690036 0x2dc2f68007023a)))) (q (q (q (w 0x1400b82e10012 0xa5c3a283b90372 0x128c35c834b0776 0x1c3a00dc00f0006) (w 0x1bcc2a2819d09f2 0xc4c147852906ae 0xa3426980eb002a 0xbc414b85ed023a)) (q (w 0xd2c00d82ef0606 0xeec36086b90e8a 0x1c25183690772 0xc00b82e10012) (w 0x128c1da800f000a 0x6e2004c003001e 0xc00784a30fca 0x3c20140098012))) (q (q (w 0xc06540158006 0x200ac015001e 0xbb41a180cf00c2 0xed40018007001e) (w 0xb2400c4017802a 0xd4c228850d0c4a 0xdcc294833b063a 0xa3426980e30016)) (q (w 0xa3c07582970962 0x48409483bb0fc2 0xee4176801700aa 0x240018007001e) (w 0x6e40548015076a 0x3c09e8003001e 0x81c31240178006 0xf241bf40198a1a))))) (q (q (q (q (w 0x6e409e83cd0252 0x33c25880008037 0x54004801b0fa2 0xeec14b80070772) (w 0x1400b82e10096 0x3c00181b9027a 0x11440f781608037 0xce41a982510a52)) (q (w 0xa3431284b10002 0x10401f80690792 0x54004805b013a 0xbb400384d301d6) (w 0xeec14b83b50772 0x1400b82e10096 0x3c00181b9027a 0x114400c8466803f))) (q (q (w 0x14a40718353063a 0x400e8199008a 0x6e409e804b09a6 0x44258800f051a) (w 0xbc06a80db03a6 0x7c0a380870116 0xa5c025801b051e 0x6e407582e105da)) (q (w 0xed41dc83bb027a 0x1c002800f002e 0x128c00a80090006 0x7ca001c00f0006) (w 0xb84018830f0082 0xbcc3ab802507ce 0x14082810b01e6 0x3c0dc813d0946)))) (q (q (q (w 0x2a406840078006 0x1417082cf01fa 0x3c09e84a30006 0x4600780be8013) (w 0xca419c84bb0305 0xb0c00981c10022 0x4600780030012 0x27400083530d71)) (q (w 0x1c00580050092 0x4f4004804b0202 0x3c0dc84a30006 0x161418f865a8027) (w 0xd6402b854103ee 0x35c233801306d2 0x1894008852909a6 0xa3c146805b052a))) (q (q (w 0xf341538519054a 0x14024809d0002 0x12c08080070016 0x4f400181b90012) (w 0x84c0474013801e 0x340178013016e 0xc2415282a3015a 0x12404e8001079a)) (q (w 0x2c00384a3000a 0x2402580030202 0x1600781b9027a 0x2e05582a3023d) (w 0xa9c04983a70a31 0x11e41e68065051e 0xddc1468001063a 0xda406b81f9015a))))))) (q (q (q (w 0x1c4c04381ef0426 0xfc312800d005e 0x134c0d881b7037a 0x2c0088529000e) (w 0x2408081b90096 0xc00784a3027a 0xddc05681f88027 0x5601780870666)) (q (w 0x4056873f0075 0xa94092811f00a2 0x140208015001a 0x12c008800b0026) (w 0xc00380090202 0x3c0dc813d0946 0xb1c00784a300c2 0x290006))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h43 h59 h95 h97 h108 h112 h114
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1214,(R (R Z2537 u97 97) u114 114),Z3979⟩,⟨Z395,(R (R Z1469 u31 31) u61 61),(R (R Z2910 u119 119) u128 128),(R Z4119 u43 43)⟩,⟨Z652,(R Z1794 u97 97),Z3488,Z652⟩,⟨Z917,Z2064,Z3868,Z917⟩⟩,⟨⟨(R u65 Z126 65),Z1248,Z2678,Z4019⟩,⟨(R u65 Z449 65),Z1529,Z2998,Z4160⟩,⟨(R Z719 u80 80),Z1881,Z3574,(R Z719 u80 80)⟩,⟨(R u82 Z1000 82),(R u108 (R u98 Z2158 98) 108),(R Z3909 u112 112),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1323 82),Z2732,Z4050⟩,⟨Z545,(R u127 (R u95 Z1589 95) 127),(R u59 Z3075 59),Z545⟩,⟨(R u16 Z782 16),(R u98 Z1932 98),Z3682,(R u16 Z782 16)⟩,⟨Z1069,(R (R u108 Z2270 108) u112 112),Z3935,Z1069⟩⟩,⟨⟨Z314,(R Z1391 u123 123),Z2793,Z4075⟩,⟨(R Z612 u80 80),(R u34 (R u1 Z1663 1) 34),(R (R Z3226 u125 125) u128 128),(R Z612 u80 80)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2006 u111 111),Z3773,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2332,Z3959,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1222,(R u34 (R u18 Z2561 18) 34),Z3988⟩,⟨Z402,(R u95 Z1474 95),(R (R Z2959 u123 123) u125 125),(R Z4123 u43 43)⟩,⟨Z659,(R u108 (R u98 Z1827 98) 108),Z3496,Z659⟩,⟨Z950,Z2102,Z3877,Z950⟩⟩,⟨⟨(R u65 Z130 65),Z1271,Z2682,Z4034⟩,⟨Z486,Z1538,(R Z3012 u114 114),Z486⟩,⟨(R Z723 u80 80),Z1888,Z3591,(R Z723 u80 80)⟩,⟨(R u82 Z1010 82),(R u108 Z2198 108),Z3918,(R u82 Z1010 82)⟩⟩,⟨⟨Z244,(R u82 Z1331 82),(R Z2749 u119 119),(R Z4056 u112 112)⟩,⟨Z556,(R u127 (R u95 Z1597 95) 127),(R u108 Z3117 108),Z556⟩,⟨(R u16 Z786 16),(R u98 Z1942 98),Z3735,(R u16 Z786 16)⟩,⟨Z1100,(R (R Z2297 u47 47) u61 61),Z3939,Z1100⟩⟩,⟨⟨Z329,Z1427,(R Z2802 u114 114),(R Z4081 u43 43)⟩,⟨Z626,(R u98 Z1736 98),Z3318,Z626⟩,⟨(R u82 (R u65 Z862 65) 82),Z2011,Z3803,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u95 Z1157 95),Z2363,Z3964,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1226,(R (R Z2641 u119 119) u123 123),Z3998⟩,⟨Z406,Z1503,(R (R Z2964 u123 123) u125 125),Z4131⟩,⟨Z670,(R u98 Z1837 98),Z3536,Z670⟩,⟨Z962,(R Z2112 u97 97),Z3895,Z962⟩⟩,⟨⟨Z185,Z1282,(R Z2696 u114 114),Z4040⟩,⟨(R Z510 u66 66),Z1542,(R u63 (R u59 Z3019 59) 63),(R Z510 u66 66)⟩,⟨(R (R Z750 u31 31) u47 47),Z1898,Z3602,(R (R Z750 u31 31) u47 47)⟩,⟨Z1023,(R (R Z2222 u111 111) u123 123),Z3923,Z1023⟩⟩,⟨⟨Z282,(R u59 Z1345 59),Z2753,Z4063⟩,⟨(R u108 Z595 108),Z1606,(R (R Z3199 u61 61) u64 64),(R u108 Z595 108)⟩,⟨(R u16 Z791 16),(R u98 Z1950 98),Z3756,(R u16 Z791 16)⟩,⟨(R u82 Z1109 82),Z2307,Z3945,(R u82 Z1109 82)⟩⟩,⟨⟨Z333,Z1437,(R (R Z2881 u55 55) u64 64),Z4109⟩,⟨Z634,(R Z1770 u43 43),Z3328,Z634⟩,⟨(R u18 (R Z900 u2 2) 18),Z2031,Z3823,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1186,Z2375,Z3969,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1230,(R (R Z2646 u119 119) u123 123),Z4012⟩,⟨(R u65 Z441 65),Z1509,Z2992,(R Z4138 u112 112)⟩,⟨Z714,(R u98 Z1841 98),Z3542,Z714⟩,⟨(R u18 Z971 18),(R u98 Z2151 98),Z3901,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1299 18),(R (R Z2721 u55 55) u61 61),Z4046⟩,⟨Z539,Z1548,(R u63 (R u59 Z3031 59) 63),Z539⟩,⟨(R (R Z772 u80 80) u111 111),(R Z1903 u97 97),Z3620,(R (R Z772 u80 80) u111 111)⟩,⟨Z1058,(R u108 Z2258 108),(R Z3929 u43 43),Z1058⟩⟩,⟨⟨(R Z296 u66 66),(R u59 Z1361 59),Z2782,Z4069⟩,⟨Z605,(R u95 Z1634 95),Z3221,Z605⟩,⟨(R u16 Z795 16),(R (R Z1982 u47 47) u55 55),Z3763,(R u16 Z795 16)⟩,⟨(R u82 Z1120 82),(R (R Z2325 u111 111) u125 125),Z3951,(R u82 Z1120 82)⟩⟩,⟨⟨Z383,Z1442,(R (R Z2906 u119 119) u128 128),(R Z4114 u43 43)⟩,⟨Z646,Z1782,Z3339,Z646⟩,⟨(R u82 Z906 82),Z2047,Z3830,(R u82 Z906 82)⟩,⟨Z1192,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3975,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1215,(R u34 (R u18 Z2551 18) 34),Z3980⟩,⟨Z398,(R (R Z1470 u31 31) u61 61),Z2912,(R Z4120 u43 43)⟩,⟨Z653,(R Z1795 u97 97),Z3489,Z653⟩,⟨Z922,Z2091,Z3873,Z922⟩⟩,⟨⟨(R u65 Z127 65),Z1259,Z2679,(R Z4023 u43 43)⟩,⟨(R u65 Z450 65),Z1532,Z3001,Z4163⟩,⟨(R Z720 u80 80),Z1882,Z3575,(R Z720 u80 80)⟩,⟨(R u82 Z1007 82),(R u98 Z2160 98),Z3912,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1325 82),Z2736,Z4053⟩,⟨Z547,(R u127 (R u95 Z1592 95) 127),(R u108 Z3111 108),Z547⟩,⟨(R u16 Z783 16),(R u98 Z1936 98),Z3686,(R u16 Z783 16)⟩,⟨Z1070,(R (R u108 Z2271 108) u112 112),Z3936,Z1070⟩⟩,⟨⟨Z317,Z1394,Z2794,Z4076⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),(R (R Z3227 u125 125) u128 128),Z618⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2008 u111 111) u119 119),Z3774,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2339,Z3961,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1223,Z2594,Z3994⟩,⟨(R Z403 u80 80),Z1478,(R (R Z2960 u123 123) u125 125),(R Z4124 u112 112)⟩,⟨Z660,(R u98 Z1828 98),Z3500,Z660⟩,⟨Z952,Z2103,Z3878,Z952⟩⟩,⟨⟨Z139,Z1274,Z2690,Z4035⟩,⟨Z497,Z1539,(R Z3015 u114 114),Z497⟩,⟨Z724,Z1892,Z3594,Z724⟩,⟨(R u82 Z1011 82),(R u108 Z2200 108),Z3919,(R u82 Z1011 82)⟩⟩,⟨⟨Z275,(R u82 Z1332 82),(R (R Z2750 u119 119) u125 125),Z4059⟩,⟨Z559,(R u127 (R u95 Z1598 95) 127),(R (R Z3119 u123 123) u128 128),Z559⟩,⟨(R u16 Z787 16),(R u98 Z1943 98),Z3738,(R u16 Z787 16)⟩,⟨(R u82 Z1103 82),(R (R Z2299 u47 47) u61 61),Z3940,(R u82 Z1103 82)⟩⟩,⟨⟨Z330,Z1428,(R Z2804 u114 114),(R Z4103 u43 43)⟩,⟨Z628,(R u98 Z1739 98),Z3319,Z628⟩,⟨(R u82 (R u65 Z864 65) 82),Z2019,Z3806,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u95 Z1160 95),Z2364,Z3965,(R u95 Z1160 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1227,(R (R Z2642 u119 119) u123 123),(R Z4000 u112 112)⟩,⟨(R u1 Z423 1),Z1504,Z2965,(R Z4135 u112 112)⟩,⟨Z702,(R u98 Z1838 98),Z3538,Z702⟩,⟨Z963,(R Z2115 u97 97),Z3896,Z963⟩⟩,⟨⟨(R Z191 u66 66),Z1287,(R Z2697 u114 114),(R Z4041 u112 112)⟩,⟨Z512,Z1545,(R u63 (R u59 Z3023 59) 63),Z512⟩,⟨(R u95 Z762 95),(R Z1899 u97 97),Z3613,(R u95 Z762 95)⟩,⟨Z1038,(R u108 Z2252 108),Z3924,Z1038⟩⟩,⟨⟨Z287,(R u59 Z1350 59),Z2755,Z4064⟩,⟨Z599,(R u16 Z1620 16),(R (R Z3200 u61 61) u64 64),Z599⟩,⟨(R u16 Z792 16),Z1955,Z3758,(R u16 Z792 16)⟩,⟨(R u82 Z1113 82),Z2309,Z3946,(R u82 Z1113 82)⟩⟩,⟨⟨Z335,Z1438,(R (R Z2883 u55 55) u64 64),Z4110⟩,⟨Z637,Z1777,Z3333,Z637⟩,⟨(R u82 Z901 82),Z2040,Z3826,(R u82 Z901 82)⟩,⟨Z1189,(R Z2376 u112 112),(R Z3970 u43 43),Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1235,Z2647,Z4014⟩,⟨(R u65 Z443 65),Z1510,Z2994,(R Z4139 u112 112)⟩,⟨Z716,Z1852,Z3543,Z716⟩,⟨(R u18 Z985 18),(R u98 Z2152 98),Z3903,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1316 82),(R (R Z2722 u55 55) u61 61),Z4047⟩,⟨Z542,(R u127 (R u95 Z1583 95) 127),(R u63 (R u59 Z3036 59) 63),Z542⟩,⟨(R u16 Z778 16),(R Z1904 u97 97),Z3644,(R u16 Z778 16)⟩,⟨Z1059,(R u108 Z2259 108),Z3930,Z1059⟩⟩,⟨⟨Z300,(R Z1362 u31 31),Z2783,(R Z4070 u112 112)⟩,⟨(R u108 Z606 108),(R u95 Z1637 95),Z3222,(R u108 Z606 108)⟩,⟨(R u16 Z796 16),(R (R Z1983 u47 47) u55 55),Z3764,(R u16 Z796 16)⟩,⟨(R u82 Z1121 82),(R (R Z2326 u111 111) u125 125),(R Z3952 u112 112),(R u82 Z1121 82)⟩⟩,⟨⟨Z385,Z1447,(R (R Z2907 u119 119) u128 128),(R (R Z4115 u43 43) u112 112)⟩,⟨Z648,Z1789,Z3341,Z648⟩,⟨(R u82 Z907 82),Z2053,Z3831,(R u82 Z907 82)⟩,⟨Z1200,Z2488,Z3976,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1217,(R u34 (R u18 Z2557 18) 34),Z3984⟩,⟨(R Z400 u80 80),(R (R Z1471 u31 31) u61 61),Z2946,(R Z4121 u43 43)⟩,⟨Z654,Z1799,Z3493,Z654⟩,⟨Z934,Z2093,Z3874,Z934⟩⟩,⟨⟨(R u65 Z128 65),Z1265,Z2680,(R Z4025 u112 112)⟩,⟨(R u65 Z452 65),Z1534,Z3003,Z4165⟩,⟨(R Z721 u80 80),Z1886,Z3579,(R Z721 u80 80)⟩,⟨(R u82 Z1008 82),(R u98 Z2161 98),Z3916,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1328 82),(R (R Z2747 u119 119) u125 125),(R Z4054 u43 43)⟩,⟨Z548,(R u127 (R u95 Z1594 95) 127),Z3112,Z548⟩,⟨(R u16 Z784 16),(R u98 Z1937 98),Z3688,(R u16 Z784 16)⟩,⟨Z1076,(R (R u108 Z2275 108) u112 112),Z3937,Z1076⟩⟩,⟨⟨Z320,Z1423,Z2795,Z4077⟩,⟨Z621,(R u34 (R u1 Z1669 1) 34),(R Z3229 u128 128),Z621⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2009 u111 111) u119 119),Z3800,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2361,Z3962,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1224,Z2623,(R Z3995 u43 43)⟩,⟨(R Z404 u80 80),(R u95 Z1484 95),(R (R Z2961 u123 123) u125 125),Z4128⟩,⟨Z667,(R u98 Z1829 98),Z3505,Z667⟩,⟨Z953,Z2106,Z3879,Z953⟩⟩,⟨⟨Z172,Z1277,Z2691,Z4038⟩,⟨Z498,Z1540,(R Z3016 u114 114),Z498⟩,⟨(R u16 Z726 16),Z1893,Z3595,(R u16 Z726 16)⟩,⟨(R u82 Z1012 82),(R u108 Z2205 108),Z3921,(R u82 Z1012 82)⟩⟩,⟨⟨Z276,Z1337,(R Z2751 u125 125),Z4060⟩,⟨Z564,(R u127 (R u95 Z1599 95) 127),Z3177,Z564⟩,⟨(R u16 Z789 16),(R u98 Z1944 98),Z3739,(R u16 Z789 16)⟩,⟨(R u82 Z1107 82),(R (R Z2300 u47 47) u61 61),Z3942,(R u82 Z1107 82)⟩⟩,⟨⟨Z331,Z1432,(R Z2805 u114 114),Z4104⟩,⟨Z630,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3325,Z630⟩,⟨(R u82 (R u65 Z866 65) 82),Z2021,Z3808,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u95 Z1166 95),Z2365,Z3966,(R u95 Z1166 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1228,(R Z2644 u123 123),Z4008⟩,⟨(R u65 Z437 65),Z1506,Z2966,(R Z4136 u112 112)⟩,⟨Z703,(R u108 (R u98 Z1839 98) 108),Z3539,Z703⟩,⟨Z964,(R u108 (R u98 Z2145 98) 108),Z3897,Z964⟩⟩,⟨⟨(R u1 Z205 1),Z1288,(R Z2699 u114 114),Z4044⟩,⟨Z518,Z1546,(R u63 (R u59 Z3025 59) 63),Z518⟩,⟨(R u95 Z764 95),(R Z1900 u97 97),Z3614,(R u95 Z764 95)⟩,⟨Z1053,(R u108 Z2253 108),Z3925,Z1053⟩⟩,⟨⟨Z288,(R u59 Z1356 59),Z2762,Z4067⟩,⟨(R u108 Z600 108),(R (R Z1628 u31 31) u64 64),(R (R Z3201 u61 61) u64 64),(R u108 Z600 108)⟩,⟨(R u16 Z793 16),Z1958,Z3759,(R u16 Z793 16)⟩,⟨(R u82 Z1115 82),(R (R Z2323 u111 111) u125 125),Z3949,(R u82 Z1115 82)⟩⟩,⟨⟨(R u16 Z362 16),Z1439,(R (R Z2884 u55 55) u64 64),Z4112⟩,⟨Z638,Z1778,Z3335,Z638⟩,⟨(R u82 Z902 82),Z2041,Z3827,(R u82 Z902 82)⟩,⟨Z1190,(R Z2377 u112 112),Z3971,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1236,Z2665,Z4016⟩,⟨(R u65 Z446 65),Z1515,Z2995,(R Z4140 u112 112)⟩,⟨Z717,Z1866,Z3553,Z717⟩,⟨(R u82 Z997 82),(R u108 (R u98 Z2154 98) 108),Z3906,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1319 82),(R (R Z2724 u55 55) u61 61),Z4048⟩,⟨Z543,(R u127 (R u95 Z1586 95) 127),Z3071,Z543⟩,⟨(R u16 Z780 16),(R u34 Z1910 34),Z3668,(R u16 Z780 16)⟩,⟨Z1063,(R u108 Z2265 108),(R Z3931 u112 112),Z1063⟩⟩,⟨⟨Z308,(R u95 Z1368 95),Z2787,Z4073⟩,⟨(R u108 Z607 108),Z1643,(R (R Z3224 u125 125) u128 128),(R u108 Z607 108)⟩,⟨(R u16 Z797 16),(R (R Z1984 u47 47) u55 55),Z3765,(R u16 Z797 16)⟩,⟨Z1126,(R (R Z2328 u111 111) u125 125),Z3956,Z1126⟩⟩,⟨⟨Z389,Z1453,(R Z2908 u119 119),(R Z4116 u43 43)⟩,⟨Z650,Z1790,Z3462,Z650⟩,⟨(R u82 Z910 82),Z2056,Z3832,(R u82 Z910 82)⟩,⟨Z1202,Z2512,Z3977,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1218,(R u34 (R u18 Z2560 18) 34),Z3986⟩,⟨(R Z401 u80 80),(R (R Z1473 u31 31) u61 61),Z2948,(R Z4122 u43 43)⟩,⟨Z657,(R u98 Z1826 98),Z3495,Z657⟩,⟨Z941,Z2096,Z3875,Z941⟩⟩,⟨⟨(R u65 Z129 65),Z1268,Z2681,Z4032⟩,⟨Z455,Z1536,Z3004,Z4167⟩,⟨Z722,Z1887,Z3589,Z722⟩,⟨(R u82 Z1009 82),(R u98 Z2163 98),Z3917,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1329 82),(R (R Z2748 u119 119) u125 125),Z4055⟩,⟨Z551,(R u127 (R u95 Z1595 95) 127),(R u108 Z3113 108),Z551⟩,⟨(R u16 Z785 16),(R u98 Z1938 98),Z3733,(R u16 Z785 16)⟩,⟨(R u18 Z1087 18),Z2276,Z3938,(R u18 Z1087 18)⟩⟩,⟨⟨Z328,Z1426,(R Z2801 u114 114),Z4078⟩,⟨Z624,(R u98 Z1735 98),Z3317,Z624⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2010 u111 111) u119 119),Z3801,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2362,Z3963,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1225,Z2630,(R Z3996 u43 43)⟩,⟨(R Z405 u80 80),Z1500,(R Z2962 u123 123),Z4129⟩,⟨Z668,(R u108 (R u98 Z1836 98) 108),Z3527,Z668⟩,⟨Z961,Z2109,Z3881,Z961⟩⟩,⟨⟨Z184,Z1280,(R Z2694 u114 114),(R Z4039 u43 43)⟩,⟨(R Z509 u66 66),Z1541,(R Z3017 u114 114),(R Z509 u66 66)⟩,⟨Z735,Z1894,Z3596,Z735⟩,⟨Z1021,Z2211,Z3922,Z1021⟩⟩,⟨⟨Z277,Z1341,(R (R Z2752 u119 119) u125 125),Z4061⟩,⟨Z593,(R u95 Z1600 95),(R (R Z3198 u61 61) u64 64),Z593⟩,⟨(R u16 Z790 16),(R u98 Z1948 98),Z3741,(R u16 Z790 16)⟩,⟨(R u82 Z1108 82),(R (R Z2302 u47 47) u61 61),Z3944,(R u82 Z1108 82)⟩⟩,⟨⟨Z332,Z1433,(R (R Z2880 u55 55) u64 64),(R Z4105 u112 112)⟩,⟨Z632,Z1746,Z3327,Z632⟩,⟨(R u18 Z891 18),Z2028,Z3809,(R u18 Z891 18)⟩,⟨Z1182,Z2374,Z3967,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1229,(R (R Z2645 u119 119) u123 123),Z4010⟩,⟨(R u65 Z440 65),Z1507,Z2978,(R Z4137 u112 112)⟩,⟨Z705,(R u108 (R u98 Z1840 98) 108),Z3540,Z705⟩,⟨Z970,(R u98 Z2148 98),Z3900,Z970⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1293 18),Z2700,Z4045⟩,⟨Z529,Z1547,(R u63 (R u59 Z3029 59) 63),Z529⟩,⟨(R u95 Z767 95),(R Z1901 u97 97),Z3617,(R u95 Z767 95)⟩,⟨Z1057,(R u108 Z2257 108),Z3928,Z1057⟩⟩,⟨⟨Z293,(R u59 Z1357 59),Z2781,(R Z4068 u43 43)⟩,⟨(R u108 Z601 108),(R u95 Z1633 95),Z3220,(R u108 Z601 108)⟩,⟨(R u16 Z794 16),(R (R Z1979 u47 47) u55 55),Z3762,(R u16 Z794 16)⟩,⟨(R u82 Z1119 82),(R Z2324 u111 111),(R Z3950 u43 43),(R u82 Z1119 82)⟩⟩,⟨⟨Z380,Z1441,Z2898,Z4113⟩,⟨Z645,Z1780,Z3337,Z645⟩,⟨(R u82 Z903 82),Z2044,Z3829,(R u82 Z903 82)⟩,⟨Z1191,(R u16 Z2450 16),(R Z3972 u112 112),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1247,Z2671,Z4017⟩,⟨(R u65 Z447 65),Z1526,Z2997,Z4156⟩,⟨(R Z718 u80 80),Z1874,Z3560,(R Z718 u80 80)⟩,⟨(R u82 Z999 82),(R u108 (R u98 Z2157 98) 108),(R Z3907 u43 43),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1322 82),(R (R Z2726 u55 55) u61 61),Z4049⟩,⟨Z544,(R u127 (R u95 Z1588 95) 127),(R u59 Z3073 59),Z544⟩,⟨(R u16 Z781 16),(R u34 Z1923 34),Z3680,(R u16 Z781 16)⟩,⟨Z1065,(R u108 Z2269 108),Z3934,Z1065⟩⟩,⟨⟨Z310,(R u95 Z1384 95),Z2788,Z4074⟩,⟨(R u108 Z611 108),(R (R Z1658 u80 80) u128 128),(R (R Z3225 u125 125) u128 128),(R u108 Z611 108)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2005 u111 111) u119 119),Z3767,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1135,Z2329,Z3957,Z1135⟩⟩,⟨⟨Z391,Z1455,(R (R Z2909 u119 119) u128 128),(R Z4118 u43 43)⟩,⟨Z651,Z1792,Z3465,Z651⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z2058 u112 112),Z3866,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1211,Z2525,Z3978,Z1211⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
