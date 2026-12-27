import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s1968179 : Store4 := (node (node (node (node (node (lf 90119) (lf 11342766217) (lf 1712209) (lf 3260741)) (node (lf 112711552868493) (lf 35737416622097) (lf 139103053652125) (lf 102264245534736)) (node (lf 1253401) (lf 1414163272302936090) (lf 139104127639725) (lf 11678277678)) (node (lf 53330676293663) (lf 827477) (lf 3547567) (lf 12885540928))) (node (node (lf 4764852231) (lf 129205167038635) (lf 6107603027) (lf 3391835)) (node (lf 783705509597364358) (lf 132503030849681) (lf 893029) (lf 95667712540696)) (node (lf 972865490711134344) (lf 68723570860061) (lf 132507057660081) (lf 1884323)) (node (lf 319523) (lf 5436416071) (lf 3522841) (lf 2031683))) (node (node (lf 40133852209159) (lf 7315234829) (lf 1777863) (lf 3391851)) (node (lf 7674638256168252833928) (lf 3959840787) (lf 62129453998121) (lf 95667980976156)) (node (lf 1286173) (lf 106115557138589) (lf 139104933028021) (lf 15369355310)) (node (lf 1417379) (lf 15638143177) (lf 3326245) (lf 16107044954))) (node (node (lf 10403029131) (lf 1360113478899417126) (lf 1117012018828214424) (lf 3449251)) (node (lf 86321931657363) (lf 16443154611) (lf 1630362445917470762) (lf 11677319198)) (node (lf 10551681742394114621454) (lf 106115557105825) (lf 139104664527069) (lf 16107618416)) (node (lf 127005875314855) (lf 7315628109) (lf 3391803) (lf 16912449637)))) (node (node (node (lf 1138823) (lf 15637749897) (lf 53331750412305) (lf 3342663)) (node (lf 1171471) (lf 62126769446957) (lf 138553297830044) (lf 9664413712)) (node (lf 48932092846103) (lf 102816351084699) (lf 132507057627309) (lf 12483584058)) (node (lf 53330676293661) (lf 1876169) (lf 3260681) (lf 15369502784))) (node (node (lf 79187223900077411688054791) (lf 129204361715851) (lf 6241853525) (lf 3375457)) (node (lf 95667109314694) (lf 106114751733905) (lf 1941733) (lf 10201186328)) (node (lf 50029859676187) (lf 68723839311917) (lf 132506722107568) (lf 2031651)) (node (lf 1400995) (lf 5973352521) (lf 3522845) (lf 827470))) (node (node (lf 110511187435657) (lf 15906218155) (lf 118761350283414) (lf 3309933)) (node (lf 82814444134824463330082835) (lf 102816619585683) (lf 132506789404841) (lf 10469621788)) (node (lf 85837127663781805736230924) (lf 139101174472861) (lf 1117027413064843444) (lf 16644423726)) (node (lf 1876137) (lf 50033081294923) (lf 3162411) (lf 1884256))) (node (node (lf 13624270987) (lf 97318524510375) (lf 1558296054712647754) (lf 3391869)) (node (lf 954862087519248530) (lf 100617327796375) (lf 129758144512170) (lf 548894)) (node (lf 1288047087694561294) (lf 12953452704) (lf 139104597409980) (lf 12482797626)) (node (lf 127005875298439) (lf 14832738507) (lf 3277117) (lf 2031846)))) (node (node (node (lf 1335435) (lf 32438747488267) (lf 101553901283135817486237712) (lf 3408207)) (node (lf 43433863553039) (lf 106114751783085) (lf 1585320401323098144) (lf 128652524994576)) (node (lf 84628054252200188107210760) (lf 103366643761306) (lf 9298240007367613317292) (lf 639011)) (node (lf 88521223381137) (lf 125358554317000) (lf 3326221) (lf 16644571200))) (node (node (lf 10134610055) (lf 8633859947400709554314) (lf 14564368595) (lf 3490145)) (node (lf 82209907429036952849072136) (lf 7084346957107568115856) (lf 128108608413863) (lf 15369175064)) (node (lf 50031738740763) (lf 106115557187757) (lf 7852417075) (lf 12215238702)) (node (lf 434211) (lf 7047028745) (lf 3473695) (lf 16107044942))) (node (node (lf 1006739467) (lf 12684992653) (lf 1549287205720621080) (lf 3408241)) (node (lf 12013723795) (lf 1482805) (lf 136905372803241) (lf 15369207836)) (node (lf 103914654638229) (lf 9298023808194401632412) (lf 16712106216) (lf 1491011)) (node (lf 1026919682631073954) (lf 129206375243915) (lf 3359023) (lf 16912449632))) (node (node (lf 7453250302387237781643) (lf 792729753094504590) (lf 1810525) (lf 3383707)) (node (lf 1252013892092182534) (lf 12282282134) (lf 68727060930667) (lf 827422)) (node (lf 18144022470673) (lf 680003) (lf 3187075) (lf 12483076154)) (node (lf 3288670247) (lf 15906513101) (lf 3408193) (lf 138554169589866)))) (node (node (node (lf 2617319431) (lf 102816082665643) (lf 114912656949392) (lf 3211601)) (node (lf 43432789794823) (lf 97318524493969) (lf 126459139874978) (lf 85772107743256)) (node (lf 720660063086346376) (lf 35738222026797) (lf 1657386792527724592) (lf 786467)) (node (lf 88521156264080) (lf 15503794375) (lf 3424531) (lf 786499))) (node (node (lf 13356032135) (lf 4094042157) (lf 16443449557) (lf 3178857)) (node (lf 7674566190327676371080) (lf 8855301943827497287824) (lf 1044962122311188646) (lf 138548666662936)) (node (lf 85772310036618) (lf 139100906021045) (lf 1666395640378834994) (lf 11677581358)) (node (lf 434221) (lf 13490512009) (lf 3195173) (lf 827482))) (node (node (lf 2885804043) (lf 1433647) (lf 14564270233) (lf 3539313)) (node (lf 14161436819) (lf 7852204085) (lf 9150666052578913616040) (lf 16644276252)) (node (lf 8117414155484147122316) (lf 35738222010417) (lf 1711436585663037532) (lf 1491045)) (node (lf 100617059377319) (lf 5436448843) (lf 3522863) (lf 16107044965))) (node (node (lf 95117487743115) (lf 96218677297294) (lf 53332555816989) (lf 9663963152)) (node (lf 10268893319) (lf 1405154423310975000) (lf 139104396091627) (lf 16107044894)) (node (lf 35736342749209) (lf 696387) (lf 3326211) (lf 131953878499386)) (node (lf 3825606697) (lf 1504246261309063238) (lf 3547567) (lf 3825606697))))) (node (node (node (node (lf 286727) (lf 15637749927) (lf 53331750412365) (lf 3293509)) (node (lf 918828891648401546) (lf 62126769446959) (lf 138553297895628) (lf 105562780467216)) (node (lf 31337759301653) (lf 1414162721943142426) (lf 130307900154029) (lf 1490979)) (node (lf 53328528777241) (lf 11953940565911115726914) (lf 3383707) (lf 12885639232))) (node (node (lf 2617434119) (lf 129204227498123) (lf 6107586579) (lf 3490139)) (node (lf 79174434898054) (lf 106114751766673) (lf 958565) (lf 12215058456)) (node (lf 972865490711117960) (lf 35738221977629) (lf 132506990739664) (lf 15704809578)) (node (lf 352291) (lf 5973286983) (lf 3244315) (lf 16912449603))) (node (node (lf 9740205152083657170950) (lf 11879686315) (lf 1777815) (lf 3539307)) (node (lf 1543675923) (lf 102816619602099) (lf 1621353596925313064) (lf 12215091228)) (node (lf 33537051025421) (lf 139101174472885) (lf 136905641074869) (lf 15436464174)) (node (lf 1482915) (lf 14564270217) (lf 3162407) (lf 2031706))) (node (node (lf 11476770955) (lf 1360113478899417102) (lf 51133398278219) (lf 3187075)) (node (lf 99516339658901) (lf 12685058197) (lf 1630362445917274154) (lf 1490974)) (node (lf 10551681742394114621454) (lf 12953551024) (lf 139104664527037) (lf 2031798)) (node (lf 100617059360903) (lf 6241755149) (lf 3473723) (lf 16913309820)))) (node (node (node (lf 1204359) (lf 1044931881915957384) (lf 62127843434513) (lf 3424585)) (node (lf 17043571204107) (lf 62126769446953) (lf 53332555800657) (lf 9664462864)) (node (lf 48932092846101) (lf 846779546229620890) (lf 139104127393965) (lf 12885426211)) (node (lf 53328528744465) (lf 1745101) (lf 3195149) (lf 15436611648))) (node (node (lf 9597689991) (lf 129205167022219) (lf 7852466261) (lf 3408225)) (node (lf 1187857) (lf 132504104607913) (lf 2007269) (lf 10201284632)) (node (lf 50031738724379) (lf 68723839311901) (lf 1085497268139327664) (lf 2031779)) (node (lf 1466531) (lf 7047094345) (lf 3359007) (lf 1876046))) (node (node (lf 900812294115631238) (lf 12685025453) (lf 1777753) (lf 3342701)) (node (lf 10403094675) (lf 6863008549520194945170) (lf 136904835915977) (lf 10469720092)) (node (lf 88521223397525) (lf 139100905971869) (lf 1135041811574325428) (lf 138550143057966)) (node (lf 1482925) (lf 58829979639883) (lf 3244331) (lf 15704342624))) (node (node (lf 11476885643) (lf 97318524510351) (lf 1558296054712647706) (lf 3416479)) (node (lf 1237015) (lf 100617260679318) (lf 129758144315562) (lf 639006)) (node (lf 1288046537603203086) (lf 106115489988768) (lf 139104597278908) (lf 12482887738)) (node (lf 6715398561535624495238) (lf 15906480331) (lf 3326269) (lf 16913318012)))) (node (node (node (lf 1335443) (lf 58827831894059) (lf 132505178579089) (lf 3457359)) (node (lf 25840603750411) (lf 97318524526737) (lf 1585320401323032608) (lf 131951059927056)) (node (lf 88520954929289) (lf 102816283967642) (lf 1974385) (lf 1335374)) (node (lf 106113677893785) (lf 1630279) (lf 3457297) (lf 138551351017536))) (node (node (lf 11208351879) (lf 1417261) (lf 14832804051) (lf 3514795)) (node (lf 97317584773257) (lf 8855301943827497320616) (lf 127008828350631) (lf 15436283928)) (node (lf 85232590957988797898440714) (lf 106115557187741) (lf 811091) (lf 102266258800686)) (node (lf 368681) (lf 99135754527527676485877768) (lf 3490079) (lf 2031694))) (node (node (lf 2885787659) (lf 15906349229) (lf 16711885013) (lf 3457393)) (node (lf 14161207443) (lf 3825639475) (lf 136904835670185) (lf 15436316700)) (node (lf 6936696433977169445004) (lf 9298010295745849426076) (lf 16712106200) (lf 1491022)) (node (lf 1368103) (lf 15705145547) (lf 3408175) (lf 1884261))) (node (node (lf 9887797121270329483274) (lf 96768768688294) (lf 53332555817045) (lf 83572547584016)) (node (lf 100615582834835) (lf 100617260679318) (lf 68727060930605) (lf 1875998)) (node (lf 35736342749213) (lf 811075) (lf 3195139) (lf 15369453626)) (node (lf 3825541159) (lf 15906611405) (lf 3473729) (lf 16644964464)))) (node (node (node (lf 4764803079) (lf 96218878664843) (lf 131955422757008) (lf 3211609)) (node (lf 43433863667727) (lf 132503030849705) (lf 128658163130530) (lf 10200793112)) (node (lf 7969714099905612644488) (lf 35738222026781) (lf 1657386792259289136) (lf 1335392)) (node (lf 105563922071704) (lf 15503777927) (lf 3326229) (lf 1884227))) (node (node (lf 1122313) (lf 3288702989) (lf 14564368533) (lf 3211625)) (node (lf 7674638247921714299016) (lf 8855301943827363070096) (lf 127558852591782) (lf 10469228572)) (node (lf 102265051635858) (lf 103916399599773) (lf 2007157) (lf 11677679662)) (node (lf 827437) (lf 14564335817) (lf 3227941) (lf 1876058))) (node (node (lf 2885902347) (lf 26941189349391) (lf 16711884953) (lf 3391859)) (node (lf 1220629) (lf 4094074901) (lf 1925227) (lf 138548935098396)) (node (lf 8117414157133615890572) (lf 1441187618913452064) (lf 1711436585663037500) (lf 1876150)) (node (lf 96218610196615) (lf 6241755211) (lf 3326257) (lf 16108003440))) (node (node (lf 112710479093899) (lf 1450033) (lf 68725718605853) (lf 10939924496)) (node (lf 12282175639) (lf 1531963) (lf 132507057873101) (lf 2031646)) (node (lf 53328528793625) (lf 630857) (lf 3350935) (lf 16644522042)) (node (lf 3825541129) (lf 1504246261309063182) (lf 3178821) (lf 3825541129))))) (node (node (node (node (lf 548871) (lf 11879653513) (lf 53331750412361) (lf 3342661)) (node (lf 918828892453707914) (lf 62125695688721) (lf 121510263619740) (lf 9664225296)) (node (lf 31337759301641) (lf 103916399648939) (lf 139104396091597) (lf 1491107)) (node (lf 35736342732817) (lf 1679561) (lf 3457287) (lf 12885688384))) (node (node (lf 4764917767) (lf 102816082649227) (lf 14228807826) (lf 3539291)) (node (lf 95667176464522) (lf 132504104607917) (lf 1876195) (lf 102264782405656)) (node (lf 1269787) (lf 68723839311925) (lf 132506990739632) (lf 16107044899)) (node (lf 811043) (lf 7047028807) (lf 3391773) (lf 737358))) (node (node (lf 84122371432583) (lf 12684992683) (lf 14564253847) (lf 3178861)) (node (lf 1812127763) (lf 100617462112403) (lf 136905372803303) (lf 102265050841116)) (node (lf 85837127663781805736280084) (lf 106115557073053) (lf 139104664330421) (lf 128654538260526)) (node (lf 1417385) (lf 15638012041) (lf 3211559) (lf 16912449626))) (node (node (lf 10403045515) (lf 1360113478899384334) (lf 51133398212635) (lf 3219847)) (node (lf 117108525703317) (lf 16443220149) (lf 1630361895557480490) (lf 12482723870)) (node (lf 1288047087694594070) (lf 12953551008) (lf 139104664395965) (lf 16912924796)) (node (lf 127005875364007) (lf 7315496973) (lf 3506491) (lf 15705358442)))) (node (node (node (lf 1335431) (lf 1400875) (lf 62128917192781) (lf 3293515)) (node (lf 25840603766799) (lf 62126769446929) (lf 1585320401323098192) (lf 15369109520)) (node (lf 48932092846089) (lf 103366643826858) (lf 8855504637150434525356) (lf 12886237248)) (node (lf 53330676293657) (lf 1876173) (lf 3244301) (lf 128655746220096))) (node (node (lf 11208302727) (lf 6862972516324592599178) (lf 5973385237) (lf 3440993)) (node (lf 82209907356971112272592904) (lf 132503030800529) (lf 128108608643271) (lf 10201333784)) (node (lf 50029859659795) (lf 95509714816837451367415836) (lf 958563) (lf 16912449571)) (node (lf 1859747) (lf 7047159881) (lf 3408159) (lf 1884238))) (node (node (lf 900812294652502150) (lf 11879686285) (lf 53332287332377) (lf 3285391)) (node (lf 12013707411) (lf 819754100241744018) (lf 136904835915945) (lf 10469769244)) (node (lf 103914654638235) (lf 139100905906333) (lf 136905641238745) (lf 12483739706)) (node (lf 1876141) (lf 50033081278475) (lf 3309867) (lf 16107044960))) (node (node (lf 13624369291) (lf 97318524477583) (lf 1558296054712582170) (lf 3506557)) (node (lf 17044108140563) (lf 12282380454) (lf 129207784521898) (lf 737310)) (node (lf 1318945) (lf 581699) (lf 139104060407996) (lf 12482986042)) (node (lf 8486285992611741450374) (lf 13758980237) (lf 3350935) (lf 131957099724906)))) (node (node (node (lf 89070240874630) (lf 90068884478223274941366282) (lf 132505178546321) (lf 3490127)) (node (lf 43432789794827) (lf 132503030849709) (lf 1585320401054597152) (lf 16644177936)) (node (lf 119307817394327) (lf 1548349) (lf 1657386792527921232) (lf 737315)) (node (lf 106113677893777) (lf 43435608825863) (lf 3490065) (lf 639043))) (node (node (lf 13355835527) (lf 4094009387) (lf 16443416787) (lf 3539297)) (node (lf 114909770817673) (lf 8855234388183685070992) (lf 127558852821190) (lf 131951596797976)) (node (lf 102814874558611) (lf 139101174472891) (lf 679987) (lf 105564793733166)) (node (lf 434217) (lf 14027399367) (lf 3522847) (lf 16912449614))) (node (node (lf 5033271307) (lf 15906218125) (lf 14564368537) (lf 3482023)) (node (lf 12013756563) (lf 4094107701) (lf 8855486620552901755048) (lf 128653330300956)) (node (lf 8117288054694580748428) (lf 9298023808193998979228) (lf 16712007896) (lf 1491034)) (node (lf 1324083581899038754) (lf 13691871370) (lf 3457327) (lf 1884389))) (node (node (lf 9887797121271134789642) (lf 96768768688270) (lf 53332555817037) (lf 85771570872336)) (node (lf 10268893331) (lf 35737953542169) (lf 110016382146554406048989228) (lf 1884190)) (node (lf 53328528793629) (lf 598083) (lf 3227907) (lf 15436562490)) (node (lf 2751782921) (lf 14832738445) (lf 3506497) (lf 138554572243056)))) (node (node (node (lf 1543626759) (lf 129204361732267) (lf 131955422724240) (lf 3277145)) (node (lf 96216999387275) (lf 106114751783057) (lf 827491) (lf 10200834072)) (node (lf 972865490711134356) (lf 68723839311931) (lf 132507057856721) (lf 1335397)) (node (lf 105563922071696) (lf 126457260597382) (lf 3211543) (lf 15704342595))) (node (node (lf 13745036271623) (lf 7315267629) (lf 16443482325) (lf 3342697)) (node (lf 7674638256168252850316) (lf 1466419) (lf 127008761233574) (lf 10469269532)) (node (lf 102265051635850) (lf 139100906021037) (lf 13724936101521842143284) (lf 11677728814)) (node (lf 827445) (lf 15638077641) (lf 3260709) (lf 1884250))) (node (node (lf 5033385995) (lf 25841409253391) (lf 136903762026649) (lf 3277173)) (node (lf 29138736029715) (lf 12685058227) (lf 59930564976683) (lf 286750)) (node (lf 18144022454287) (lf 1441187618913386528) (lf 1711436585662906428) (lf 1884342)) (node (lf 127005338443943) (lf 7315529805) (lf 3211577) (lf 2031717))) (node (node (lf 95118293082253) (lf 35737416622125) (lf 68725987057693) (lf 95667175669776)) (node (lf 12282159251) (lf 1414163272303001642) (lf 132507057873069) (lf 16912449566)) (node (lf 35736342749201) (lf 827465) (lf 3482023) (lf 138550948364346)) (node (lf 7046897705) (lf 1504246261309030414) (lf 3195205) (lf 7046897705))))) (node (node (node (node (lf 9518817198302440800262) (lf 15637815465) (lf 62128917192783) (lf 3162439)) (node (lf 918828892453732493) (lf 35737416605713) (lf 138553297895580) (lf 9664315408)) (node (lf 48929945346057) (lf 103916399648923) (lf 139104396091565) (lf 12482723875)) (node (lf 53328528777233) (lf 1745097) (lf 3227913) (lf 12885729344))) (node (node (lf 4765048839) (lf 129205167055019) (lf 5973385299) (lf 3318163)) (node (lf 95667176464518) (lf 132503030833297) (lf 1908965) (lf 105563317338136)) (node (lf 32437673631771) (lf 35738221912093) (lf 132506990543024) (lf 16107462768)) (node (lf 1368227) (lf 4899528713) (lf 3490077) (lf 786510))) (node (node (lf 92919001391241) (lf 11611234445) (lf 1630359) (lf 3244397)) (node (lf 3422740499) (lf 102816485367955) (lf 132506789404873) (lf 105563585773596)) (node (lf 85837127663781805736280076) (lf 139101174472877) (lf 1135043461982748852) (lf 131953073193006)) (node (lf 1482921) (lf 1663051) (lf 3326247) (lf 1876064))) (node (node (lf 11476787339) (lf 1360112928808026126) (lf 50033349713947) (lf 3375485)) (node (lf 954862087250813074) (lf 1098981675319574676) (lf 129758144512202) (lf 12885426206)) (node (lf 1288047087694594062) (lf 106115489988768) (lf 139104597410012) (lf 105565599039546)) (node (lf 127005338427527) (lf 14027432139) (lf 3522875) (lf 16108011632)))) (node (node (node (lf 1204363) (lf 32438747504683) (lf 62128917192721) (lf 3359055)) (node (lf 43432789811215) (lf 91882494582086001678942224) (lf 12986944727638820388896) (lf 15436218384)) (node (lf 84626873552489231146975240) (lf 103366643826842) (lf 9298226494919463764140) (lf 548899)) (node (lf 53330676293649) (lf 1876181) (lf 3293453) (lf 131954281152576))) (node (node (lf 13355786375) (lf 8633913991695816810658) (lf 7852433429) (lf 3473761)) (node (lf 82209907429036952849072140) (lf 132504104607889) (lf 128108608643239) (lf 10201374744)) (node (lf 50029859659787) (lf 106115557187765) (lf 958547) (lf 16912769148)) (node (lf 368675) (lf 5973286921) (lf 3440927) (lf 15704342606))) (node (node (lf 1138699) (lf 15906250925) (lf 53332287234073) (lf 3375473)) (node (lf 10403111059) (lf 837768498751226002) (lf 136905372803273) (lf 10469810204)) (node (lf 121506840682651) (lf 9298023808194401697948) (lf 136905574121688) (lf 12886392896)) (node (lf 1876149) (lf 99740291179273090748661770) (lf 3326251) (lf 2031712))) (node (node (lf 13624500363) (lf 96218744414351) (lf 1558295504352788506) (lf 3539325)) (node (lf 17044108140551) (lf 12282380438) (lf 1941613) (lf 786462)) (node (lf 18144022470681) (lf 614467) (lf 3162371) (lf 12483035194)) (node (lf 1384489) (lf 14832771277) (lf 3375425) (lf 16644915306)))) (node (node (node (lf 1105927) (lf 90068884532266470469812234) (lf 131955422757064) (lf 3539279)) (node (lf 25840603750407) (lf 106114751783081) (lf 13060772240729089523746) (lf 138548129792016)) (node (lf 119307817394325) (lf 35738222026805) (lf 1657386792527921200) (lf 1335386)) (node (lf 106113677861009) (lf 1468213065706651654) (lf 3522833) (lf 737347))) (node (node (lf 11208417415) (lf 7315234859) (lf 14832836821) (lf 3162467)) (node (lf 6493974569610265067656) (lf 8855301943827497320592) (lf 127558852821158) (lf 16644243480)) (node (lf 102814874558603) (lf 103916399665309) (lf 6644457523) (lf 11677491246)) (node (lf 827433) (lf 15638012103) (lf 3178789) (lf 786522))) (node (node (lf 1812062219) (lf 8707709976289488486540) (lf 16711885001) (lf 3506545)) (node (lf 14161240211) (lf 3825639445) (lf 9150634525732254580904) (lf 131951865233436)) (node (lf 8117414157133615939724) (lf 1581121) (lf 2072701) (lf 1491040)) (node (lf 1324080283297005574) (lf 1679437) (lf 3506479) (lf 15705350250))) (node (node (lf 86321394720907) (lf 96768768655502) (lf 68725987057755) (lf 9663922192)) (node (lf 100615582834823) (lf 35737953443865) (lf 110016824868412175078228012) (lf 15704342558)) (node (lf 18144022437905) (lf 630851) (lf 3293443) (lf 128655343566906)) (node (lf 7046766631) (lf 15906480269) (lf 3522881) (lf 16913465468)))) (node (node (node (lf 2617368583) (lf 102815948431499) (lf 1728595) (lf 3359067)) (node (lf 96216999387271) (lf 132504104607919) (lf 860261) (lf 10939990040)) (node (lf 972861642219094152) (lf 68723570860085) (lf 132507057856689) (lf 1884195)) (node (lf 105563922038928) (lf 1646665) (lf 3424537) (lf 16107044931))) (node (node (lf 22541666164743) (lf 7315365933) (lf 16443416725) (lf 3359083)) (node (lf 7674638256168252850312) (lf 3557187603) (lf 1908841) (lf 10940022812)) (node (lf 102264984453258) (lf 139100906021021) (lf 139104933028053) (lf 11677769774)) (node (lf 10773348927599370633250) (lf 14027399305) (lf 3309861) (lf 15704342618))) (node (node (lf 9597722763) (lf 11142049619144025096206) (lf 136903761928345) (lf 3252619)) (node (lf 10182981059645553156114) (lf 12148170901) (lf 1630362445917470794) (lf 1335326)) (node (lf 17044242358287) (lf 1441187618644951072) (lf 1711436585126035516) (lf 15704965226)) (node (lf 100616656707719) (lf 5436448781) (lf 3359035) (lf 2031845))) (node (node (lf 112710479126669) (lf 35737416622121) (lf 139103053717661) (lf 12214992912)) (node (lf 12282159239) (lf 1414163272303001626) (lf 139104127639757) (lf 11677319203)) (node (lf 53328528793617) (lf 827469) (lf 3514795) (lf 12885450816)) (node (lf 11879653543) (lf 1504245711217672206) (lf 3227973) (lf 11879653543))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe634582850e79 0x1cd23fdc4a109ed 0x1a0a3fec285051a 0x1ff63fe867d0506) (w 0xe423ffc40707f1 0x19c42d548018776 0x17ba402c5ef1007 0x4c40b248078ce2)) (q (w 0x17de2c085f69013 0x16cc1af857f0be9 0x203622c83909017 0x1252407c6710ba1) (w 0x200c31448118302 0x177a40ac1691027 0x103c34745df8ce2 0x201c2e848178fce))) (q (q (w 0x2066338864e900f 0x191a2dac5810b69 0xe0c27b85ff0cbe 0x1656319859489ef) (w 0xc42323c22704f1 0x98c092881b841a 0x16ac2e8881d82ce 0x78c17845d18b06)) (q (w 0x193a410c0f7103f 0xa0c1af4823901e 0x1f0423c86d6904b 0x175432a85b0904f) (w 0x20ae07582ee9053 0x604416c13102cd 0x1f9c0f08760905f 0x20ce10982629063)))) (q (q (q (w 0x1a2a41ac6e10dca 0x13241bc18102fa 0xe640f64839805a 0x1a4275483b8072) (w 0x87414a84fd04ea 0x20fe27c8522907b 0x21062be85d504c9 0x21160b488438b62)) (q (w 0x1314423c1e5096d 0x1e3c39a874f0f16 0x116c2aa48498f22 0x213627c84e69097) (w 0x20161ae880502d1 0x213e3c983330ef9 0x213c1a4833f0ecd 0x19a4335862a909f))) (q (q (w 0x1bf2429c49310a3 0x18c242ac6e70692 0x21662fa88578c66 0x1954309485b8926) (w 0x185631986148c27 0x204c249485d8bae 0x17c20b1c16310bf 0xd722f8c6690cd6)) (q (w 0x2186318857f0bea 0x18a430fc6710c3d 0x21962bf85e490c7 0x16b4433c66b0bc1) (w 0x188e432862290d3 0x4dc38bc7170029 0x52432c76d026a 0x1c3400a486b8e5e))))) (q (q (q (q (w 0x1c6e38d80148e1b 0xd4a384c7090029 0x21b61b283690496 0x17041c1857b0c09) (w 0x203622a880c90df 0x1752438c1e504e5 0x21042f945d58afa 0x4f4007813a9083)) (q (w 0x12a425585668277 0x16ae40c85aa827b 0x21ce28d85810cb1 0x1762382c7050029) (w 0x86c13a48758b02 0x21e6148836690ef 0x16ca334c66b0cd1 0x116c2a9457f8afe))) (q (q (w 0x177433285b88b67 0x116c3b145b9837e 0x21ee14881d08bbb 0x15a243ec5fb0705) (w 0x74243fc4a90956 0x1702397c7e30e5e 0x18142bdc1bf0af6 0x9e216bc38305ae)) (q (w 0xa5c43d45c180ca 0xd8c121830c8fc7 0x1ac186487b8662 0xcd41884881861e) (w 0x221640786289107 0x9ca443c49304ca 0x183c1fe4889844e 0x89c27545838b06)))) (q (q (q (w 0x160e2c186289117 0xd72446c29f06c5 0x19c430748419082 0x1882448c629111f) (w 0x13143fa48938cd6 0x184c2d848958fd6 0xbb244cc3fd112f 0xbb244dc1a70356)) (q (w 0x7943f1889d85ba 0x79425d47e39136 0x227e0f282789137 0x1f7417cc5b905f1) (w 0x8942e083108b73 0x1c0638080148b83 0x3a2389c7130029 0x4a43db48a185be))) (q (q (w 0x69c0f648a38d9a 0x2296101852883db 0x149c29283bd09ad 0xcbc161830c914f) (w 0x129c25585509153 0x3cc16482ee9157 0xeec1e08528915b 0x15f62be8652915f)) (q (w 0x194e03684eb0935 0x1b343e8847b0f6d 0x91412984ea9163 0x18fe338863e9167) (w 0xc84338c2130601 0x22de140835e916b 0x22e60318067016d 0xd6a45dc2c9061d)))))) (q (q (q (q (q (w 0x12a428748bd8be2 0x22fe331856e8a1f 0x23060df80070b6e 0x12a32dc66b0cb5) (w 0x201c1ae43c38786 0x15bc003480784c6 0x19a4328456f8ae2 0x178433585d28ae3)) (q (w 0x19461a983628bc3 0x12622c0c5810bcd 0x199a24cc1ad094a 0x1b427645e78bbe) (w 0xef420c48c380d6 0x13b2462c5250a4e 0x13a2463c06700d2 0x206430748c989f2))) (q (q (w 0x206621e84848c1f 0x9d2465c4f90acd 0x1902466c2450496 0x13bc2b646418cd6) (w 0xbf2468c315119f 0x131c29148d38b02 0x208e411826291ab 0x146246bc43d0ad9)) (q (w 0x14a43c748d984f6 0x1d1c140869291b7 0x157a46ec2590506 0x13c428c48df89e2) (w 0x149c10384d691c3 0x71415b44d78a46 0x12fc10542b78572 0x12fc29d854e8417)))) (q (q (q (w 0x238e25f85548573 0x1462472c22904f1 0x21cc2ec48e79046 0x1a7e34f80148bb3) (w 0xe0c00388bf0bf5 0x21ce19883108bf7 0x159a437c86f037d 0x218424848bf8872)) (q (w 0x121c1c5848891d3 0x12262078494890f 0x2ea32bc6330cad 0x12621fac3ef07ea) (w 0xb1417744b38966 0x23b633585ac91d7 0x23be1e483cd0bf5 0x1232478c2ab0a49))) (q (q (w 0x23ce20383fb1122 0x13247ac4f109bd 0x14a21dcc02f0772 0x64c1b248f7898a) (w 0x23ee18e876491f3 0x11b2310c8ed0c41 0xc32476c3cb0252 0x125247ec2e105ca)) (q (w 0x23fe0b388139026 0x592480c08f0812 0xac0264903824e 0x11b2015c0c1017a) (w 0x218c248490588ee 0x18c2484c46b120f 0x22441fc46318cae 0xc541884657892a))))) (q (q (q (q (w 0x204e40981649217 0x12da486c4070a29 0xda2487c1e10992 0x7fc0f649118552) (w 0x24561a483649227 0xbc248bc33f0d81 0xccc47c491983be 0x181630283829237)) (q (w 0x157a48ec34911f1 0x100424945f18be2 0x248619082fe923f 0x248e28a86310919) (w 0x101c3ff860f0a29 0x249e1558362924b 0x7b2494c4070a31 0x24ae17682ef006e))) (q (q (w 0x1552069c0d305dd 0x17fc1c1492d899a 0x14542b885588bff 0x24c6262854e925f) (w 0x13aa499c1310e65 0xc0a49ac20d078e 0xe422449378262 0x24ee10184d49273)) (q (w 0x11b249ec53b0ab9 0x180c1c1493f8262 0xfec44884928c07 0x1cca4a1c08f1283) (w 0x245e0988129122e 0x12524a2c2430a4d 0x1bc1ea45838b06 0xff24a3c4e909ce)))) (q (q (q (w 0x179c2ae49498c2a 0x252e26285228bcf 0xbb24a6c08f02cd 0x59a4a7c2ef006e) (w 0x254604788999132 0x228241cc2011071 0x6ac16748a1819a 0x7ae0d381ea859f)) (q (w 0x152a2a4c4ab0a91 0x6b424d454b8956 0xb360d582cc8937 0x8ba116c1a90459) (w 0x6a4118422f8352 0x151e25585468463 0x1432165c1ab0595 0x129c26a450d8952))) (q (q (w 0x136625384d889ab 0x852288c4a90a21 0x69c41d42158346 0xe5e1b683969077) (w 0x85a1e7c36f079d 0x127c26141a38346 0x130e251853c842f 0x75a27ac4a109e9)) (q (w 0x6840ea41d78342 0x6960d2849683ab 0x16e224bc0f71231 0x6b4329453d8e52) (w 0x194e1b788ee8b73 0x1a2bbc577000d 0x15cc00345798af2 0x1e2ba80068ae7))))))) (q (q (q (q (q (q (w 0x322014c5850051 0x16dc0df40c98b32 0x16162dd81be8aeb 0x6fa2ccc5bd037d) (w 0x17f41c141bf8b7e 0xe0e30083828b6f 0x16921d9c60b0765 0x19842cf45a58cd6)) (q (w 0x32633080c88b3f 0x164a1d9c6610765 0x195401445938caa 0x169e31985a68053) (w 0x16822cbc5f90b2d 0x17e42d445a18bf2 0x16ee33186368b53 0x170a2dec6630c0d))) (q (q (w 0x198c2e445bf8cc6 0x162e332858a8b87 0x16da2b9c6650ae5 0x197c2c345b78cca) (w 0x1e32f80068b0f 0x17fa2c2c65f0b09 0x19342c445c98cbe 0x166632685988b13)) (q (w 0x163a1c1c64d0705 0x189c306458f8c4e 0x15de31385768bf3 0x16422fec6270c05) (w 0x17b42cd45918bda 0x171e2f685c68b37 0x176a2e7c5ed0b9d 0x17b42f545db8bda)))) (q (q (q (w 0x15e62f685788bd7 0x520d3c1a70029 0x6b400a41c38386 0x6a60d48014835b) (w 0x520d5c1ab0029 0x1c7400a41c18382 0x17fe36f80148bdb 0x52300c7210029)) (q (w 0x1afc00a46038e4e 0x182e39580148c0f 0x52306c7230029 0x340e840158cf6) (w 0x4600881d0801b 0x692009c01303a1 0x126a0d2c49d06e6 0x1ac2dc41d1894a))) (q (q (w 0x12760bf89008937 0x24822dcc86705fd 0x340d546278256 0x1ac11846338022) (w 0xc3c12282308c6f 0x193600780d70626 0x16b232ac62102cd 0x225c0b345b98b72)) (q (w 0x143a330c3ff0cbf 0x198e2918529049e 0x19962b582530a19 0xd72335c3290af5) (w 0xc542af45f18be2 0x1afe2b8855a8cf7 0x44009800d0e01 0x197e32f83fa8dbf))))) (q (q (q (q (w 0xbba38ec08f0816 0x9ec2f84721857a 0x1314291852909de 0x1c8e19a856c8be3) (w 0x1c9e07e80ff0e01 0x1572395c1ff05d9 0x108c32948ef8cd2 0x246627785589203)) (q (w 0x149a490c8ef0b59 0x11aa4a9c55f09de 0x14c62ae86270a62 0x145246cc4ef11b1) (w 0x69a4aac56709de 0xaf441549578066 0x13d42fe864892b3 0x49c4a64649847e))) (q (q (w 0xd9412582b492b7 0xcc41b3495d86d2 0x13c428a495f854a 0x14bc2f3862692c3) (w 0x159a2f3c47b0a6a 0x1492332c53f0cca 0x13142aa496389fa 0x259e29f855292cb)) (q (w 0x14c623d812b0a61 0x25a6094847b08d5 0x15b2069c0d901a5 0x32c073496b85ca) (w 0x1cd24b6c15b02ae 0x1b7a4b7c181122a 0x62447446df8e82 0x1ffc010839692e3)))) (q (q (q (w 0x18224b9c40707f6 0x108c02b80210af2 0x11b43ff83fb12e6 0xe424b9c40708d2) (w 0x15b423fc47f0902 0x1b0439a834912eb 0x25de3a081750302 0x4a448b89750d81)) (q (w 0x25e637089178e82 0x11b245fc437117d 0x18a430f897992f2 0x131c25a497b891a) (w 0xb84187497d8732 0x26061cc84b492ff 0x5b40ba896f0d81 0x149c1de852492df))) (q (q (w 0x261615785289307 0xbc24c3c1e10975 0xd04008498983c2 0x263615783689317) (w 0x18f21f6c3ed0171 0x2144248498f8af6 0x47a4c9c55d1323 0xf1c1fd49959142)) (q (w 0x12f41db84b6932f 0xc4416e82cc9333 0x217c0b2499b8626 0xeec1e0883e933b) (w 0x268609b8310933f 0xe4c25a49a38456 0x36432649a5897e 0x269e11083108c9b)))))) (q (q (q (q (q (w 0x131c24c49a98662 0x26ae27c883f128e 0x15424d6c47d0925 0x18ac334855d0a76) (w 0x13142f884010926 0x26be15785268be3 0x12dc25a803903d5 0x26ce22585529363)) (q (w 0xe424dac4cf0721 0x26024dbc45708a6 0x11741c849818996 0xfbc400445d88be) (w 0x152c2a94801886e 0x1404459856c9373 0x2c408381689377 0x26f618e835a820f))) (q (q (w 0xd724dfc8e30a29 0x15344aa49c1863a 0x15042a84955897e 0x140419e856c9387) (w 0x150419c856a938b 0xc4406a82cc938f 0x1b7a4e5c30d1393 0x1c024e6c555099a)) (q (w 0xb2417948bb9176 0x274620088f6939f 0x11224e9c9650e91 0x154c17884350962) (w 0x14524eac0fb0aaa 0x18bc2be85590572 0x1c0215cc62b0cd2 0x3fc07e83151346)))) (q (q (q (w 0x107c29784490aba 0xe4c36087330e62 0x11b43ff81290262 0x187c447847708d2) (w 0x275e31586690c52 0x11ac075841f0891 0xb0c18749d982ca 0x88436f89db866e)) (q (w 0x4a409886c10e66 0x139c25689d9024a 0x13344eb83c709d6 0x187c15c84ef0aaa) (w 0x124c31a86290b6a 0x1d1c203873108ee 0x1d2c39d86e10e92 0x275e172854a8573))) (q (q (w 0x1b044ea855311f2 0x6040ba86a10e6a 0x274c39882b902f6 0x1d0c3a4873d0dc2) (w 0x27761a6856c8573 0x15044e649df8a02 0x11e436089df0aa6 0x13bc4df49cd88e2)) (q (w 0x25cc23389d8937f 0x15524f0c39f0732 0x11b41e384e7095a 0x1cdc4f0891713b2) (w 0x223c31a85b50dfe 0x15f44df86290c3e 0x1b844b784930c5e 0x1cf4203873b139a))))) (q (q (q (q (w 0x1d2415c89d30e8e 0x270c11086de93b3 0xf1c265873309d6 0x11ac23489170262) (w 0x15f44df892d13b2 0x124c314862f0c3e 0x101c4e686e112de 0x1cf439d89d30e8e)) (q (w 0x155215cc2b90e92 0x11c09049bf89a2 0xae615c8742939b 0x274e26a81c70a95) (w 0x193c296863f11e9 0x101c2788515125e 0x12fc3a184c50e8e 0x11dc3a283cb0e92))) (q (q (w 0x15543a449d98e76 0x1cf43a589d913c3 0xd3436f49e38572 0x24cc37049e58696) (w 0x83423781250622 0x18fc26f84e30a66 0x13bc28a864f0c3e 0x1d1c20387450796)) (q (w 0x11e436089e50ada 0x133426284bf08e2 0x187c4b944e38e86 0x248c32783a3111e) (w 0x101c1e589250a2a 0x124c4bb86e0924b 0x13bc4bc88930c56 0x1d1c20384e3124a)))) (q (q (q (w 0x12fc3a184c50996 0x1d141e586ff0e6e 0x278c39e873b0572 0x240215cc9e10e92) (w 0xd6408844e38842 0x1b8439a815d02be 0xe9c2ae831506c6 0x11a41fc89730a5e)) (q (w 0x1bfc39b88f3120a 0x187c44786350b42 0x123431586690c52 0x44613d8477080e) (w 0x139c0afc4af05e1 0x146c08883c70886 0x248c31784ef0afa 0x13143a38407091a))) (q (q (w 0x11dc22584bf13b2 0x116c35087310e76 0xbba088c2b90e92 0x12d439984450586) (w 0x1b7c0e888e9063a 0xa9c27d827b055a 0x26dc22585230a52 0x261439a818d0e82)) (q (w 0x19f41d3c45b0d42 0x100420384090e8e 0xc544d188ba8b43 0x14bc36087330aba) (w 0x7a40948131024a 0x1b84482846903a2 0x1cc422084b50976 0x18ac33486290c3e)))))))) (q (q (q (q (q (q (q (w 0x22ee2258477091a 0x1041ca84c10765 0x172c00385c90b0a 0xc0c279831f042a) (w 0x14d423385590aba 0x1cfc29784210846 0xf341e586ff0e6e 0x78416186de8083)) (q (w 0x88439382f105de 0x13bc33d431f8456 0x13aa1cac4eb0622 0x156439984ef063e) (w 0xf1c398852f0082 0xe52020c3cb0e8a 0x4940988733063e 0x1d1c20983a6863f))) (q (q (w 0x11ac4a680410cfa 0x1d14370817b063e 0x19a445d83c70796 0x18b42da85810c3e) (w 0x123431a86290c56 0xf5c35081110b42 0x11dc39889b708b6 0xae4225873b0e82)) (q (w 0xfcc4bd40418e92 0x18bc2be895508e2 0x13143a38407092a 0x115c3a089b70896) (w 0x11e44ef86c08223 0x218c236431f88e2 0x1b7c48b831f0922 0x12ec0e881e109fe)))) (q (q (q (w 0x25bc08889c3096a 0x112c39d84410dc2 0x1cc439e80410e96 0x1d2422b8741136e) (w 0x2a405d41118572 0x90c11182471002 0x7840f486df1376 0x57c4e184bb1072)) (q (w 0x1b8448b849d0cfa 0x139c27584410886 0xf1c1e5874509fe 0x26dc22b845b0222) (w 0x112c39d87410e62 0x1cf4020874b0572 0x1572020c7430e92 0xa9c2954111917a))) (q (q (w 0xae627785688447 0xc4218fc40712c1 0x2da1cac2211166 0x141c2b443a780fa) (w 0x108619883628767 0xe4222bc3210a61 0x13140f6446789f6 0xa9c293448d89a2)) (q (w 0x19941c844c189fa 0xb84172830e8a57 0x161631885188a63 0x145a2d0c12502cd) (w 0x15441b184bf04f6 0x172e0ca83648b93 0x13e44cf88bf0721 0x199610684e48c5b))))) (q (q (q (q (w 0x145433dc6310929 0x10c621884248cfb 0x1432350c1ff03d5 0x18c428d46c18716) (w 0x1bfe20784890dbf 0xbb2311c6230601 0x10439c4727857a 0x1cce2a085528083)) (q (w 0x23b239cc5410ad5 0x1534291473b8caa 0xd8a2a6c5050ace 0x10e42a5456784f6) (w 0x12223a0c5510e7f 0x11aa244c40f0b0a 0x89418845858256 0xf7c21682d68e87))) (q (q (w 0x51c0a281f90476 0xcac23e88e883f3 0x11dc42d89c08477 0x1d16297855c85af) (w 0xc941ad82d90ab9 0x9f413f857485b3 0x4b409785768e8f 0xc5c17a835a8e93)) (q (w 0x9f413f81be8e97 0xc4416e831290b7 0x4c00887049177 0x9b435047058eb6) (w 0x11e448446a18066 0x1c160068704917b 0x9d245fc09f04ed 0x89c18848f38542)))) (q (q (q (w 0x242614a82749203 0x9da48bc2dd0ad5 0x218c23449238542 0xfac1ea49258922) (w 0xfea499c4ed09d2 0x1d6c38249559122 0x25861a083648e0b 0x2e405e82050771)) (q (w 0xd141a087048773 0x55c065815a92df 0xcc4197870482b7 0xc4406a830c92e7) (w 0x25e6094816692ef 0x1aea4bdc1d10979 0xc541804985830e 0x27660e98264933f))) (q (q (w 0x274e2aa89d30aa5 0x9924f0c4ef0a31 0x84c41145d98bb2 0xf9c20c482391c2) (w 0x279606881aa93c7 0x266a460c2351181 0x794178499b844a 0x6a40d3827893cf)) (q (w 0x27ae124852493d3 0xbf24f6c5e10601 0xb3c17745e18bc2 0x27be17881ed038e) (w 0x15a44f8c3f30909 0xa1434049f38ad6 0x14ec35f851693eb 0x1afe2aa8553097e)))))) (q (q (q (q (q (w 0x10824fbc8ab0fbd 0x163403949f9854a 0x15944eb49fb800e 0x27f612985108acb) (w 0x12f22f0c5e104cd 0x1c9a01ac033006a 0x98417e872783a6 0x12da4ffc8750b02)) (q (w 0x13ac3df4a01898a 0x280e285856c8f7f 0x7b2233c8af08cd 0xb741674a058962) (w 0x13a41f584ec940f 0x24404d867687d7 0x1bac04686869413 0x102c28d4a0b9412))) (q (q (w 0x19f6203867c941b 0x101c507c9550929 0x1b9c0bf86829423 0x49c3644a138f0a) (w 0x285e3b58a158dd6 0x1de437c81270dad 0x286e23e84909433 0xc4250ec40707f5)) (q (w 0x27f61f584e913fa 0x287e3c0809b0dcd 0x288614b82910019 0x1dcc008800d0e11) (w 0x6a40d382728e13 0x255a511c011001a 0x255e13a827300ca 0x255a384c0130e11)))) (q (q (q (w 0x4c5114a2592ee 0x289651283109447 0x442ff4a278432 0x1bcc00986f3001a) (w 0x15a421e85489453 0x4c3864a2b8ada 0x28b63c4800d0022 0x149429483f10a1d)) (q (w 0xc4c122830e8a1f 0x10241e58940945f 0x28c619e89ca9283 0x151e2a388d70a91) (w 0x235e204840f0f61 0x28ce23b84790db5 0x28d61c584190a4d 0x1b1206cc0d9059d))) (q (q (w 0xfea51bc76f08f2 0x13e42924a39911e 0x28f61e583f89477 0xbca51fc3cb07f5) (w 0x11f43e24a4183c6 0xd92521ca330d96 0xfcc2864a45865e 0x29261138932948f)) (q (w 0x22c2525c22709d9 0x291c2b548b19486 0x76e0ed88be948f 0xfc41de851d082d) (w 0xc401b82768a3b 0xbb4526c9e5117f 0xfbc2424a4f85e2 0x24ea528c43d08fe))))) (q (q (q (q (w 0x294e2a885530782 0x10e41c3893b0aa9 0x10a49dca530a96 0x107252ac3af0032) (w 0x112220dc41b070a 0x1ac187441d884a 0x295e17082e511fa 0x2966124824f04e5)) (q (w 0x28a252dc4070925 0xd8a52ec2a7055a 0x7fc5144a5f866a 0x298629185290a0e) (w 0x260a1b5c1ff06d5 0xdac5148507054a 0x63c35d86e710aa 0xdae2ab816d030e))) (q (q (w 0xe5c16a85bd0ae9 0xd7c1ae81fb0036 0x18542f780b107fa 0x9942eb880f0b2a) (w 0x298420086eb1416 0x1bc436e839f098e 0x10a0fdc67703a6 0x12541fe83af0036)) (q (w 0x232a021c4090162 0x1bd21d7c4f912d6 0x1b9a42ac50711aa 0xa5415286e103f6) (w 0x12ec4c1836b04f6 0xed420a86770dea 0x8cc0e58855077a 0x29442b641fb8a0e)))) (q (q (q (w 0x1314292436b8ad2 0x92c37d86f5076b 0x141c379836b10ab 0x215628388549197) (w 0x1bdc3758a0b1281 0x1b8437384eb030a 0xa5415282430cee 0x1aec1f4852714ba)) (q (w 0x11fc1c886ef0dda 0x15a42b68471087a 0x72c37988cb10aa 0x7ec37741858a0e) (w 0xce42b44185830a 0x24c437a41fb8a82 0x21564df8a290a82 0x26da465c4c50de9))) (q (q (w 0x12dc37a49418a0a 0x25ae41f81d114c2 0x1bbc0c788610929 0x112c379836b062a) (w 0x19dc37383bb0802 0x9ec52e82ab0a42 0x2504292486192d6 0x215451486f310c2)) (q (w 0x215646589c31196 0xe42430c3cb08d9 0x84c2704941882a 0x25ae23b86ec89c3) (w 0x15b2528c4cd096d 0x72c1a84a5d88e2 0xa5c1b4434f869e 0x36617080d886a3))))))) (q (q (q (q (q (q (w 0x2ea530c2e105d9 0x133c51a4a63878a 0x440d34a358a96 0xa441a3836294cb) (w 0x29a6033827294cf 0xb3a535c4350849 0x29b617882ed01a2 0x19dc35d840f1359)) (q (w 0x26b60b681970326 0x29be1a283411451 0x1bda534ca6904ed 0x20d413183fb126a) (w 0x19dc3758a0b0812 0xa9451446e18dc2 0x10e423348358556 0x10e62aa850f0aa2))) (q (q (w 0x2792233c4d10a1d 0x29c61878311044a 0x16fc2db800503ad 0x7dc10b86390c76) (w 0x63c3774005893e 0xb2a0c7c8370cee 0xb2e06688a10666 0x1c1231cc8cf0a31)) (q (w 0x1d4a41bc2ab054a 0xe42467c761080e 0xaa438245438a86 0x38c0914a738546) (w 0x29d604d87528247 0x36c15e853b05cd 0x19a40a282ff0aba 0x36e19085a510ce)))) (q (q (q (w 0x48a173c5450721 0x10f42b2412388ba 0x15960c78a128a8b 0x18ca0fac1f514a9) (w 0x87448446338026 0x290607f8a409427 0x126a165c2df0595 0x22ac529449b894a)) (q (w 0x8ee0c4823a94a7 0x48a233c1c508cd 0x114c4ea4123839e 0x29400480a693ab) (w 0x29e007899a814b 0x26aa2f3c3210bcd 0x924286499b870a 0x1f440ba86da9357))) (q (q (w 0x1c263b9870894ab 0x1d82088c32b0221 0xd0c1b1477389f2 0x1ed4204869694ef) (w 0x19d420486c894f3 0x29f616e82ee94f7 0x29fe1c684a9128d 0x2c0f64a81894a)) (q (w 0x12a42924a83859e 0x7945294a85894e 0xbb40688a06950f 0x2a1c1784a0785e2) (w 0x255e03589569513 0x266625b899909b1 0x8b2545c1e114d9 0x1be27484e700de))))) (q (q (q (q (w 0x29b2116c98f042d 0xb942a8498f83fe 0x1a2c20587a6951b 0x154417082ee951f) (w 0x13a41f585109523 0x27a600989e89527 0xa4414b8a210022 0x44009860a9443)) (q (w 0x2a5e3ef8a95801a 0x4e254cc3cb09c9 0xf140264a9b819e 0x2161fb8084953b) (w 0xc3a54fc7410aa9 0x18dc18740cf819e 0xcbc0e588a90c6f 0x2a8e07d82ee9543))) (q (q (w 0xeca552c5070ad9 0xc322a3c5070a8e 0x4c0d64aa78492 0x1296252800d0022) (w 0x69a554c2c30c65 0xa442104aab8026 0x2abe21a854a955b 0xd8a2ccc5990bd1)) (q (w 0x1b409c45e9852e 0x1d7a558c9770622 0x2ace27784f11116 0x15e2512c2271449) (w 0x2aa45504ab581de 0x24f649e8552956f 0x15c646f857111c1 0xc4c188833b1551)))) (q (q (q (w 0x2ae604f827891bf 0x2aee15182a91551 0xbba185c1350615 0xdc0ef8abd9552) (w 0x291e5238568957f 0x291c51586c10a91 0xcc01882f08a93 0xef41dd85548067)) (q (w 0x152e161854a8777 0x29a20f1c1e304f1 0x231c32346c18496 0x2b061428676918f) (w 0xbb2561c0fd05dd 0x7845544ac583ca 0x2382563c2ef05e2 0x78437a4ac98c9e))) (q (q (w 0x2b362688a9e9597 0x24b2567c0ff05e1 0x1bd43a0c4cd0e82 0xcc41978a290df6) (w 0x110c2aa4ad1866a 0xce41874ad3898a 0x44009869e95ab 0x1a7e358800d0d62)) (q (w 0x4c008800d0c19 0x764178460d8fae 0x2b5e10c89768d63 0x2b66009800d0351) (w 0x4c008800d0e25 0x141420c4adb8f56 0x123a56ec5250a52 0x123e04883cb12aa)))))) (q (q (q (q (q (w 0x1b2a4aac2c505d9 0x59c4168adf824e 0x15a428f855095c3 0xbb441b4ae386c6) (w 0x4c008800d034e 0x2b8c25585410c66 0x20de1b182a5124e 0x340d382ed0e09)) (q (w 0x27dc00886330026 0x2b8e41b8343068e 0x13442a8856311e1 0x123a41bcae3106e) (w 0x1db4340876b08f2 0x123e3bb86c50ede 0x23c63d383cb0f6d 0x26c256fc13115bd))) (q (q (w 0x83413949b1898a 0x1c6c23c871695c7 0x44009800d0c0e 0x4c006871a95cb) (w 0x4c435d4ae78022 0x28fc3a94ae98256 0x5ec3454aeb8ebe 0x20a44164aed82ee)) (q (w 0x4400a4aef84c6 0x2b9e3e38ae695e3 0x1802442c88504c5 0x1f540088013001a) (w 0x2bce1a183648fab 0x2176131885d07f5 0x2bba57ac8370ec5 0x10242474af7811a)))) (q (q (q (w 0x1b1434081870ed6 0x296c04d8814830f 0x2056141835c891f 0x69a0fbc1f7042d) (w 0xdc1728a57019e 0xde17082ed05de 0xa0c3e68ad30f9d 0x1ab404d8179108a)) (q (w 0x1e1455187a70dde 0x74c0e3892b0e7a 0xb8417780eb05da 0x2bee04d87a695f3) (w 0x3ac17681d3108a 0x1bbc1b1827b02da 0xb8417782e506ca 0x2bfe04d884495fb))) (q (q (w 0x1d5c39e8afd15f1 0x124429d89b28e7b 0x129c2a749b38aba 0x1ff43c74af98956) (w 0xa741b347fd91ba 0x2bf6151836691bb 0x2962311c62308d9 0x2340b34b0183ca)) (q (w 0x84c57b4b038262 0x19ae192866a95ef 0x98413280590345 0x7a407b82f080b3) (w 0x98c00f81d6960b 0x14b42ad401f84c2 0x15d42df801e8a5b 0x156e0758164803f))))) (q (q (q (q (w 0xe5a1f0c3e109ed 0x16fe2bc84f78c12 0x2942583c4c50aa1 0x9242874a5183ba) (w 0xd0447c4b09876a 0x200c3148a5a9617 0x2c3e434816a961b 0x742fdc3a90bf5)) (q (w 0xf7c028842f0186 0x59424884930aba 0x199c0a3814502ce 0x177c2d3857f10ae) (w 0x49c23e82ff0bca 0x11dc4ce401d8642 0xb7444640518262 0x15b44c1847e885f))) (q (q (w 0x13bc52e4b118a0e 0x15f442b85190926 0xf0a52ec5f30bea 0xb8c08e8119005a) (w 0xf0e31088ec85c7 0xed22c2c4790b09 0x247c2934b1389f2 0x275e21f89d6962b)) (q (w 0xe4258bc4770ab9 0x9ec1324b198a0a 0x25c04985769637 0x145c1d58216963b) (w 0xeae11c823f0a32 0x13aa58fc4f90a4d 0x186c2284b21843a 0x93c275461b8b6e)))) (q (q (q (w 0x14244da4b238486 0x2502284c5270a52 0x26d628489418826 0x29324ecc9d905e1) (w 0x7944f382ed14d2 0x294c170893a949b 0x20244ac82fe964b 0xd742f788030bbe)) (q (w 0x29a452745df8262 0x293e4c1836a92b3 0x150426a83c10aa5 0x112c4714b279386) (w 0x235620a88d49653 0x14a2595c0eb023d 0x29b2263c4c7082a 0x23544ba4b2d83a6))) (q (q (w 0x132c22f855491ab 0x25d60ec8a6c88bf 0x20b24cbc99709d5 0x3ac1784b2f8136) (w 0x2cce0e58a6c9663 0x2cc2596cb2d04c9 0x20ca598c16903a6 0x2c8a4f6c21313da)) (q (w 0xb8c1754b3580d2 0x1492171c2dd038e 0x9044fd42eb8872 0x3b407783e500a6) (w 0x240c0a383010abe 0x16d42d485810cd2 0x49c19086350c56 0x131414f892a80a7))))))))) (q (q (q (q (q (q (q (q (w 0xf96016811e8483 0xbc410681d304bd 0xc5409280eb0622 0x16d41ae816702d2) (w 0x268212fc5f710ea 0x4dc46f4439844a 0x27ee1c984ba9343 0x3400881a705e5)) (q (w 0xd5259bcaa90026 0x2ce61878313048a 0x1e00385a30265 0x94c099c2490621) (w 0x1c1426887608b47 0x16b433489b29677 0x14a24d9c8030c52 0x16641964b3d89a2))) (q (q (w 0x2cfe04688048b33 0xbaa5a0c32b0d91 0x2d161568b4389a2 0x154a113c2271571) (w 0x134c2aa4ab988ba 0x11f435d4b478722 0x94c12583b49693 0x2cfe1408b3e9697)) (q (w 0x2d363ae84c50ec1 0x1a4a5a1c2ab1685 0x235e46b8687080e 0x21ce210824310e5) (w 0xbc25a7ca570021 0x133425d4b518406 0x2d5621e854a96a7 0x2d5e26882ad0a51)))) (q (q (q (w 0x8645acc29304e9 0x298e1dd8a6296b7 0x27ea53aca750dc5 0x1c540034b5d83a6) (w 0x2d7e04d8168800f 0x2d8614c81d904ed 0xb3256cc01115b1 0x2d8e09a814f138e)) (q (w 0x8c40ac84ff0105 0xb34124800f01c2 0x34408f40838ada 0x154c29f82cd1142) (w 0x1ccc3198733008e 0x134c1c8423195f2 0x2d9e023811e96cb 0x2da600980110271))) (q (q (w 0x253c18688810351 0x220419e801096d7 0xe44282856c96db 0x14fc2678b6f88fe) (w 0x2b9a5b8c5530aaa 0x186a5b9c33d0672 0x15cc2ce4427884e 0xa0412f40f181e2)) (q (w 0x1fcc27c87ee84bf 0x2a9e19e8aa68b3b 0x2dd619c80370ad1 0x2722041c083061d) (w 0xc324e4c1cb0492 0x2b6427446378c6e 0xcf44d34b77894a 0x4ce19e8132934f))))) (q (q (q (q (w 0x834442c8850925 0x2de62b6831108e2 0x90c29f8a4f0a11 0xcf409983110766) (w 0x142619e8aa48267 0xa0c2038a5d1049 0x24a61418928949f 0x215c28d8b290929)) (q (w 0xd742f985f50afa 0xbb252ec283080e 0x340088aa5834e 0xe3c242813c9653) (w 0x2abc224438f871a 0x47c1e2804b005e 0x154c42581c50396 0x10240b1402f88b6))) (q (q (w 0x17fc00a871308ee 0x3e443588650e36 0x4d40a5802f01d6 0x5b40ce8a0b026e) (w 0x272a017c12505f6 0x298c1ce414b8396 0x2c32680a90892 0x1ac12182470272)) (q (w 0x212c22d81910296 0xcac14186be82c7 0x1ed43c086c90f62 0x24a43188a5a848f) (w 0x26c1e586608d7f 0x19863e086f90fda 0x18c652d86311219 0xff428d8283143d)))) (q (q (q (w 0x18a4317888f0afa 0x1986330840714b6 0x193422483930ea6 0x13140a5806b0272) (w 0x644092816d02c6 0x10442584bf08b6 0x47c06580e88297 0x3a20b1c3870092)) (q (w 0x91a326c0cb087e 0x1ed43d787b109e2 0x19841c9897a848f 0x7ac29384d5048e) (w 0x58c08f8045016a 0x5b40a5824b04a6 0x12fc09281c50082 0x116c2a9864d1096))) (q (q (w 0x296a0a5c1cb0322 0xb320f5c4070dbe 0xf2c48242478396 0x1bb437b861f059b) (w 0x267431486fd0dd6 0x92c05d84010926 0x1e403282471102 0x3ac07a81130272)) (q (w 0x644092816d0296 0x135425684488227 0x47c05a80b30a4e 0x6440e281cb02c6) (w 0x13a409c80d701ea 0x272c459825300da 0x72c0c8864d0442 0x1f2c04d873a8167)))))) (q (q (q (q (q (w 0x1bbc3db87a70d9a 0x212c2a980b30226 0x4940b688b108b6 0xbe020802f0322) (w 0x146c3fa84770f81 0x203c42b864f0926 0x235c3fe82630bae 0x11dc34440b38082)) (q (w 0x28d405941138d2e 0x12fc020820d1416 0x116c42585530eae 0xcec18882430492) (w 0x67401781cb02da 0x58e14181ea8297 0x1fd4326c32b1365 0x1be436b809b12f2))) (q (q (w 0x2282330c1630f82 0x2c344bc46df887e 0x1e0c50f86c70f1e 0x91a330c6610dce) (w 0x149c05a811f01ea 0x5b43a98661054e 0x1b7c42584bf0082 0x2d60c8845b0aa6)) (q (w 0x26c195892112f1 0x1e143db87a70d9a 0x14ec05a87d10dde 0x5b4458845b0aa6) (w 0x2ce42d181910082 0x72c017814b0322 0x235c3fe8884805f 0x25ac37e40b58082)))) (q (q (q (w 0x1b5c19587f48297 0x1b5c09487c0848f 0x296c42c88248e77 0x2196204867e90b3) (w 0x21ae40186290926 0x124c20089190a4d 0x1912333c6290cce 0xca427a87030ade)) (q (w 0x1c1e5855d0ab2 0x112421a839107ae 0x1741c980250cd2 0xfec1fe862b06de) (w 0x199c44788650926 0x1e06280eb0a76 0x1cba02ec33712fd 0x134426782b1000e))) (q (q (w 0x12fc0b18af90ec2 0x104435816902ce 0x21ac0b3812500ba 0x282c371814105f6) (w 0x1872003c0410ea6 0x11440f780430b12 0x18cc2c986130c52 0x16c440184290746)) (q (w 0x59c24e8951061a 0x10240b68125029a 0x8245958b3e8087 0xc44319831502a2) (w 0x40447e80430626 0x172021c28102da 0x15fc56c8167024a 0x98c05985d709a2))))) (q (q (q (q (w 0x52c1408043041a 0x2be450580070226 0x1d4c25f845b0aa6 0x1d3c020816d1096) (w 0x1e0ce8757005e 0x3d406b839d0891 0x2ce2021c1390016 0x2d3c02185310c66)) (q (w 0x198426884cf098a 0x2be44258553097e 0x1d5c458875308b6 0x5b401780070322) (w 0x16d42d040078082 0x124c10686350622 0x1d8a017c8d7016a 0x7cc2cc4007800e))) (q (q (w 0x98c13282d5046a 0x17dc43a88b706ba 0x102414084930c6a 0xbec3ac87030cfe) (w 0x1760208a0b0aae 0x49409989bf1459 0x124c31a85b502ce 0x1b9c341802f0812)) (q (w 0x1045058af900ba 0xcfc0418310805f 0x13fc5b2884a80bb 0x2a9c186863715b2) (w 0x15b429f805d16c6 0x1d4c01784710ad6 0x2be40ce8141067e 0x1c0b6845b0e66)))) (q (q (q (w 0x2bac4948772805f 0x17627786170cb2 0x17ba017c02f0ec5 0xbc3ab40838ba2) (w 0x2ce4e48aa6805f 0x2d9a05ac2211395 0x4e456c80f50196 0x8c4440830d061e)) (q (w 0x15b2065c45b0e66 0x12fc0b184710166 0x11e41e140b39096 0x1f043f6809b02ce) (w 0x35e36b86f90e76 0x4e629384130909 0xecc28382a70a7e 0xf0c4bc414d8a12))) (q (q (w 0x1e0c3c6815188f2 0x2cc36386e7143e 0x32c05a814d01ae 0x2d622d8733071e) (w 0x15f4065c8e30a35 0x101c141835d0be6 0x2b645b48312829b 0x1d840a6874e8563)) (q (w 0x8c4158884b09a2 0x1d4c05a8315067a 0x5b422d838f0e66 0xd7a05ac7570322) (w 0x10f409c40838106 0xa9c1d985070a12 0x13bc26e87be8273 0x24a452d83c708ca))))))) (q (q (q (q (q (q (w 0x15f442b8167143a 0x17d41068803111e 0xd7440385ef0be6 0x1d8a0a6c09b0506) (w 0x104003802f016a 0x3941f281ec800f 0xbc4101845b13aa 0x124a017c84b01f6)) (q (w 0xbc2a540b588e2 0x116c0ce82318aa6 0x221a1d9c0071546 0x2dc426a43c383a6) (w 0x1094224883b0962 0xbc4101802f067e 0x116c07d884b033a 0x1c45588ad0766))) (q (q (w 0xf96258841c8767 0x47c02281ed13aa 0x154c17882030dbe 0x2a8c22d80fb1096) (w 0x1c45683b30322 0x1076239861a8767 0x124c24a83a307b6 0x185c31a83fd07f6)) (q (w 0x1bec3e1840904be 0x1e843ee87cf0d2a 0x5b408087b304bf 0x10450583b3000e) (w 0x10961c9894887b7 0xf6e1d983db0f21 0x25a221ac5b512f1 0x16b444986690e8a)))) (q (q (q (w 0x1f0c36c832b12f2 0x26c21ec8b10fee 0x2a5a228c7b30df6 0x149c5ba82a7055a) (w 0x296c20087f30b3a 0x224c31488ed0926 0x11e44bc85ad1006 0x26c3e787c30db2)) (q (w 0x229417844dd8082 0x137437d44f5855a 0x1040b684510f66 0xf6c0c880070766) (w 0xbe2003c3b30f22 0x994191832703e6 0x175c2fa835d06be 0xaf441589028647))) (q (q (w 0x12342aa43b39366 0xbbc176894f022a 0x112421285d6822b 0x154c0e980d904ca) (w 0x1d3407d82f105de 0x1dac204828108b6 0xf6e50586810ef6 0xa043aa82d70ec9)) (q (w 0x1744cb44258812 0x16d43af820d0c26 0x2cbc57b8aef0b62 0xa0420484250eaa) (w 0x17650587530cfe 0x80c22480391409 0x212c2a982f101b2 0x116c02e80fb1546))))) (q (q (q (q (w 0x161c2c640398082 0x124c1f1807503ea 0x18a405880af04ca 0x84410785930baa) (w 0x2bbc24e85b11006 0x10243e18131165e 0x282c3a9867f0502 0x16c42ea89d880bb)) (q (w 0x1a1c417828103eb 0x2cba107ca0b0f4a 0x1a5414087c303ea 0xe402e80fb041e) (w 0x282c0b6810107b6 0x6740a080070082 0x17607d82f08073 0x175413281d30eae))) (q (q (w 0x1a2c59782810b62 0xe43b787a70f6e 0x1c020816d1416 0x193458f877c8073) (w 0x1c1c080832304f6 0x124c200857f0ee2 0x1dec4bc88030c52 0x23b452d87770ef2)) (q (w 0x16b440188930c52 0x1b1404d8a3712f2 0xc020cec76b0eda 0x17d42f2835d04b6) (w 0x30c1ef85fa841f 0x20242498491085a 0x15fc42b8145028e 0xc6c23c820f0b4e)))) (q (q (q (w 0x1ea43d28a150d92 0x26c04987950e22 0x14d417f40c3812e 0x1b240a3c31b0b0a) (w 0x47a108c7a5142a 0x96e36f848d008a 0x1d5407d8aa305e2 0x5343e0884b0aa6)) (q (w 0x116c10886cb0636 0x2b842d688671126 0x51c36142118186 0x51e2d6889310ce) (w 0x12402284b10739 0x1b7c06c811f0892 0x2a8c178884b0aa6 0x844098814701f6))) (q (q (w 0x1040618ae108b6 0xbfc15e8aa2828f 0x4c43b186d90636 0x16b443381470f86) (w 0x5b40ce80c315c2 0xe40c880070082 0xaf455187568187 0xc6c2d6886705fe)) (q (w 0x1edc36688a3165e 0x644061876f0f4e 0x1c020816d0072 0x11240058a048073) (w 0x2a8c10180d9059e 0x3ec178884b0aa6 0x1bf422d87330dc6 0x1bb4375840905ae)))))) (q (q (q (q (q (w 0x1bec37280410502 0xe4377816d0cee 0x96c37c40c3800e 0x212c2a98aa305e2) (w 0x116c37180fb14ba 0x1bec35d831b0dd6 0x1bbc37280c30322 0x1c020816d0072)) (q (w 0x124c1d1841c8073 0x25443bf8787093a 0x10241fd83c90812 0x1e140b681010d06) (w 0x30e3c187810dce 0x124c2488405084d 0xf2423c877f0f0e 0x1b1c23c8585127e))) (q (q (w 0x184c31480c30322 0x16b42d888031126 0x287c3c1882d0262 0x1e143b386e70f02) (w 0x5b400380410072 0x1d6417c40078202 0xc8c2bf89788073 0x6043ac87030d86)) (q (w 0x15741ee86488187 0x2a9c56c41478ab2 0x2724319419d861a 0x2dda0cec87f033a) (w 0x84627c8b1f054e 0x32e225848b0195 0x32a0cec19d0ad9 0x87c188425b8cb2)))) (q (q (q (w 0xc8e554892a85f3 0x237c187821f0355 0xf6e0e281cd0676 0xf762d1822109d1) (w 0x48408c843b1141 0x445548ad487c7 0xac631982b0883b 0x237c03e8243016d)) (q (w 0x237c10f8ada884b 0x32213c9db0f56 0x11424b8033084a 0xcec17c442593b6) (w 0x2a5c21281c105f3 0x109645689db0fbe 0x2bc20cec9c70339 0x18ca216c00d0026))) (q (q (w 0xb41f1449785c2 0x3de07b894f05e2 0xf8e4c189e30a4d 0x117402485430aa5) (w 0xa9c4b141238246 0x54c03f81228a13 0xba4090412381c6 0xe4422f83c51256)) (q (w 0x11742aa85530a7e 0x1204501445d9156 0x80c5364531869a 0x18cc59445438aaa) (w 0x161e0d58aa48b0b 0x109e3898137084d 0x154c101802d0dbe 0x48408e88ad1096))))) (q (q (q (q (w 0x1d4c07d82f105de 0xc422c4c45b000e 0x13bc0928401128a 0x15640b384930e0a) (w 0x19a42bf885701c6 0x174c2eb8761023a 0x99429d816301d6 0x154c0f781fd15fe)) (q (w 0xca4041803903e6 0x6040808315064a 0x1d72041c09b0e06 0x534194c7610be2) (w 0x1d5406184770106 0x10404d81810202 0x24b405987048107 0xcfc425875d169a))) (q (q (w 0x1d543b280c30e66 0x26c22d81810202 0x20e020845b0106 0x18a424989d10eb9) (w 0x2ce3b084771006 0x1d7c29482211675 0xffc1fe83cb0802 0x83413385d70c2a)) (q (w 0xc440918023004a 0x5a40b381250e92 0x1d8433f885b0166 0x1d6438187510d86) (w 0x60418a832b064a 0x26c140828304f6 0x2be40c084770652 0x672012c28308b6)))) (q (q (q (w 0x2ce425889509a2 0x1d7405985610769 0x116c3b287610aa6 0x1d9419e8b3a8167) (w 0x116c425855305ca 0x9ec3aa80250166 0x1c2c480830506 0xf940f640258082)) (q (w 0x474101802d087e 0x22b442585530242 0x116c01280fb05e2 0x20e3b18025800e) (w 0xbc421281e10fd1 0x25e436c8167024a 0x1ecc04d80fb03ea 0x1562059c1810f86))) (q (q (w 0x149c30284ef0856 0x12442008403080a 0x200c33486290926 0xf6c56340c38b5a) (w 0x1d2418780170592 0x216c0618167024a 0x11dc192866b08a2 0x1f743ef87a10aae)) (q (w 0x26c07d87c30e52 0x9fc13d81810f66 0x30e18a82830fe6 0x1fdc26e8b11158d) (w 0x1f7c18a87e90186 0xa0c3f9827b01f6 0x1ecc04d825f0166 0x1c04181010302)))))))) (q (q (q (q (q (q (q (w 0x1142061c0250082 0x182c2a3821f1342 0x2c1456382d103c2 0x40429e88ad05e2) (w 0x3c2091c0fb0fbe 0x83413380f18046 0x494097812d0622 0x200c407816902ce)) (q (w 0x1fa4091835b0bde 0x1f0c39487a10202 0x10f2091c7b30136 0x1fa20a6c33b067a) (w 0x30c091814d158e 0x9fc13e80fb0fbe 0x97c05982830fe6 0x4040c087b30136))) (q (q (w 0x9402080070106 0x20e5888138804b 0x2ce2638b1911a9 0x994097812d01e1) (w 0x17bc401880f02ce 0x1122061c35d100a 0x364101802d140a 0x2a8c2a982f10242)) (q (w 0x1d5407d80d99096 0x1d32078c7c308b6 0x7cc01c412391f6 0x4e61418a4f04ca) (w 0x5363b089650eb9 0x17540a687030271 0x2cbc18c83170b62 0x40422d81230e9a)))) (q (q (q (w 0x3c43a9809b0302 0xc540208007004a 0xb4c01c41238ec6 0x219c2f782ff06b6) (w 0x9f413f85ad1006 0x1d340618131165e 0x48c04d87030ea2 0x3c43a981810202)) (q (w 0xe60208007004a 0x36607d845b01b1 0x273454a80e30239 0x2cc26b41238fbe) (w 0x115422c85050826 0x1fdc5888123101a 0xc5418d831d0db2 0x14f2059c7df01f6))) (q (q (w 0x2cc1ad82ff05a6 0xa0413f87f30d2a 0x17bc13d828304fa 0x16b440181f510ce) (w 0x1ecc0988b2f0136 0xe407d80d90ef6 0x104003810101e2 0x99a012c0250302)) (q (w 0x203201cc2fd0e4e 0x943ab40b38826 0x1f3c22d823081e3 0x59c3668125061e) (w 0x30c0fa83150656 0x1edc3cc87190202 0x3ec02087a70136 0x152c55140c38fa2))))) (q (q (q (q (w 0x48e22d802f0aa6 0x30c0b986cd0f9e 0x14c41c840c3804a 0x1f24017845f158e) (w 0x7d44bc86cd0f9e 0x1e9c04d87b70f8e 0x1232017c0fb0082 0x14c422e402d805a)) (q (w 0x1ccc4e682f115ce 0x1b343e780fb08b6 0x30c0178173031e 0x1c01280f10ede) (w 0xbc407b848c805f 0x30e07d884b0246 0x3ec4e680b309e9 0x1f3406187ce8167))) (q (q (w 0x1c020802f0506 0x30e012876f01e2 0x2af40618b730105 0xa043e6868b0166) (w 0x3ec017827b0506 0x1f1c020800701e2 0x13aa017c0250ede 0x14c4110850107aa)) (q (w 0xbec06c87ce8107 0xbc012800701e2 0x11b4271846a804b 0x13c4203892e805f) (w 0x47436f8aa28167 0x3ec22d81230aa6 0x3c637286fb0187 0x80422e85311451)))) (q (q (q (w 0x2a8c09082f10dbe 0x116c3998553023a 0x1b8c07886fb01f6 0x1faa078c007004a) (w 0x4c30340f788ee 0x212091c011001a 0x149c06080bf00be 0x4e64558b44810b)) (q (w 0x4400680130c05 0x1f643cf886e829b 0x13fc55c418f8e4a 0x1ba0cec8ab0ac6) (w 0x12640fac4e9048a 0x67622d819d125a 0xbec37180d90df5 0x96012800701e2))) (q (q (w 0x7d427383e90ad9 0x259c5a340f1928e 0x149c15386828463 0x1d3a12fc4010812) (w 0x943c542d3804a 0xca60ba86c6864b 0x3a21edc213126d 0x47456388ad0a62)) (q (w 0x3ec06c83910e66 0x30c22f89d508b6 0x1e24169832501b2 0x252a003c007004a) (w 0x141c12f40c38a0a 0x23b206cc4070f1e 0x4dc38640e988f2 0x94003879085a7)))))) (q (q (q (q (q (w 0x961218ad8800f 0x1c1442e83470acd 0x24b4399809b080e 0x84c1e586e30ec2) (w 0x1d343a9883708b6 0x1043af875d0ec6 0x49c0b34325800e 0x1d52212c17507cb)) (q (w 0x2cc5a64325864a 0x11dc059c53b097e 0x1d7c3b285b31096 0xc9619287630ea6) (w 0xda412582a90e11 0x10ae0c98b0b11f2 0xd92192c3250ea9 0x1c743b0443d866a))) (q (q (w 0x19fc41b83cb0252 0x1b8c3b1875f0d86 0x64c0cb87550ea6 0xc94003843d02da) (w 0x16cc059884a887b 0x290c3b187530eca 0xc9448d843d0ebe 0x10d431240b3800e)) (q (w 0x1d5a192c0e902ea 0x4a438e40b38166 0x2c0c34844358796 0x1a1a21ec7770dee) (w 0x1092228c6eb1606 0x1ebc37b86d50136 0x5d457044258eee 0x1e9437686cb0136)))) (q (q (q (w 0xd0c25244598eda 0xd941b482ab068e 0x11e442f897888bb 0x5d40bf867488bf) (w 0xd1c1a18a96891b 0xa943198636898f 0x2b0437c44d78556 0x16d4132816709bb)) (q (w 0x49c45a44e390ea 0x1dec3fb86d90df6 0x14f64bc845889eb 0x1a4a2a3ca550df9) (w 0x1a0434886971046 0x1df441686fc8b13 0x129c20c86628b1b 0x23822d0c389071a))) (q (q (w 0x24441145a78cb2 0x17463d3868b151e 0x1b422fdc38f0c65 0x3cc5148585024e) (w 0xc0417e82bd05de 0x98c04d8a2885fb 0x84c17e85e30baa 0x247456d860d0e12)) (q (w 0xd941a3831515e6 0x263c17ec36904f6 0x16122f1c36915e6 0x265455145858026) (w 0xe1c457860781f6 0x29b4101820115ba 0x247402085e3032e 0xd8c1a383430b0a))))) (q (q (q (q (w 0x182e0598007150a 0x10dc21989390385 0x21c1e9848500e2 0xb842b5856907e6) (w 0x2a8c09d82f1058a 0x8bc55185fb01f6 0x182c1b082a50556 0x178c0cb80a5123a)) (q (w 0x1c600380410166 0x15f431480cb14b5 0x49c2d88803093a 0x1b5421287ef050a) (w 0x1ebc3f686f70d22 0x84c46940878eee 0x4ee24a81870c6a 0x112c08f80cd059d))) (q (q (w 0xaf42c282010276 0x3ec551838f05e2 0x65c038808711ae 0x2cc48e85e302da) (w 0xd0c1a383150082 0x72c15a4087800e 0x263c15a40cd838e 0xf0c5364187819a)) (q (w 0x61c127856d08e2 0xd8c066827b0082 0x282c03888d7010e 0x1c2f1816d032e) (w 0x15b2038c0410166 0x65c4c64087816a 0x1fbc23e89b2816b 0x61e3f886d5084a)))) (q (q (q (w 0x116c178802d023d 0x10641c588a101f6 0x94c29385251306 0x45423382dd0b0a) (w 0xda40c98363150a 0x1c400380b3016a 0xe2c2258606805b 0x100420c804b0276)) (q (w 0x229c2938983160a 0xb741a981c504a6 0x61c0168aa3057a 0x64c0b68a8500e2) (w 0x2d41b48363062a 0xb602080070166 0x12e24689850ced 0x16141b080fb05c5))) (q (q (w 0xa9403880b50b42 0x1c059802d0556 0x1b5419081868277 0x16ca0c3c7770fe2) (w 0x13d208ac11505c2 0x74c13285d310ce 0x61c08a80fb05e2 0xd940208a0b02da)) (q (w 0x16842c28b0b0276 0xb413d82a50556 0x1c400380b3016a 0x27fc20385a6805b) (w 0x183439782130fb6 0x2c2c215858515b6 0xd9412583151222 0x4560cb836904f6))))))) (q (q (q (q (q (q (w 0x1bdc36a817515fd 0x26c372413b8f5e 0x238437e422f8ed6 0x285c50c815d080e) (w 0x19642e988670602 0x8bc10989ff04c2 0x286420388e082bb 0x5ac37242e3942e)) (q (w 0x193c2a382e313da 0x9942eb880f0afe 0x26c37e415d82ba 0x219c1808a1705c6) (w 0x27fc13086590ba6 0x27b21e1c22f0426 0x1b9437e864f05c6 0xf0c1328845101e))) (q (q (w 0x29f4075813b02ba 0x4541a9889d03a6 0xda418a824b04f6 0x2cc020819706ca) (w 0x4560168071000e 0x1b9437e88230df1 0x25740ff805c8277 0xbc20aec19306d2)) (q (w 0x84c01c43c383fe 0x16c42ea85ad10ce 0xf4e10985e08073 0x74c1e989f50ef1) (w 0x3ec17782f1057a 0x2b243bc442b9416 0x9941e9880f0efa 0xbbc17882bd03a6)))) (q (q (q (w 0x282c46b842b01f6 0x10ae07d80b287a7 0x59c17181430db5 0x16542bf864f015e) (w 0x74c13285d7101e 0x162409d842b05e2 0xf4c18a836304f6 0x574505804b030e)) (q (w 0x1c4016811511ae 0xb600380b30082 0xa9426b82c30c6d 0x1c619a8a5f10fe) (w 0x161402ec20300b9 0x10841b1850f065e 0x161208ac0b50b42 0xa941558aa91542))) (q (q (w 0x2d403885a1022a 0x45601680070166 0x11c43758a5b0df1 0x215c092872302ce) (w 0x175c439824f0afe 0x74c0ff82651552 0x282c07d82ef05e2 0xd9413d816d032e)) (q (w 0x10419a8a5f10fe 0x45401680070166 0x11f420385708277 0x183456d86d10fb6) (w 0xcc413d85850e5e 0x29141b28369062a 0x50e48d81971222 0x5763eb8ac70fc9))))) (q (q (q (q (w 0x19d456381510f79 0x12c06b82850d1a 0xa14343415d82ba 0x576505815d0f62) (w 0x215c0c3c8b10925 0x74c0ae82650bae 0xd8c56880fb05e2 0x12c50588d70842)) (q (w 0x1bf20aec91b0286 0x49424981671692 0x175c439857f10ae 0x74c0ff8265056a) (w 0x57413d80fb05e2 0x50c46b8a0b0096 0xb448d81150276 0xb600380b30082))) (q (q (w 0x175418a85671065 0x1bba08ac5b10072 0x5b40c986cd12b6 0x1b3409386ee8277) (w 0xaac4f68ae71616 0xda418a824b04f6 0x24408a813b06ca 0x2b9a0a1c0b50d16)) (q (w 0xd8c287832f00ba 0x2adc573405d8842 0x1c402e82a50556 0x1c02081430ede) (w 0x4ea02ec7cb0f8e 0xc543458a0b0072 0x1e9c1b48363032e 0x19bc29684e08073)))) (q (q (q (w 0x1f444ff84f10c86 0x24441b282fd062a 0xe413d8213032e 0x267a038c7cb0ede) (w 0x1b341b28867024e 0x20cc48e813b0ba6 0x24437787d1022a 0x9ec038868b0ba2)) (q (w 0x1c3b782130072 0x1e9c02e87cd0f96 0xe601680410166 0x2a3c3fc88b10ae1) (w 0xd8c3e88197062a 0x1c48d8a5f06d2 0xa8c5228ae680e3 0x1eda09dc1971222))) (q (q (w 0x4ec3458171086a 0x246c36686ef00e2 0x1f2c02e87cd0072 0x1c059802d0f4e) (w 0xe625481f4805b 0x17627c845d01e1 0x117a038c2ab12dd 0x2ce36187c310ca)) (q (w 0xb9402585b30dc6 0x2d4505807106a6 0x1741b4824b0082 0x1d4c0038365005a) (w 0x29cc1b4405d8eae 0x1c600383650686 0x1b8c09dc45f0f85 0x12c46b86c31096)))))) (q (q (q (q (w 0xda41038a0b123a 0x10402e807112ba 0x2b62038c757000e 0x12940fa8a930952) (w 0x1d84203845e8287 0x1b8c3e181750136 0x2c2c17285b30d86 0x212c3b1415d86ca)) (q (w 0xb40ae8143040e 0x1041b483650496 0x176038805d000e 0x1d4a038c1751205) (w 0x22ca02ec75700ba 0x2b820a1c4fd07c6 0x102422f415d90d6 0x57434086c50eda))) (q (q (w 0x5b43a988b10dc6 0x65c57a80411416 0x576003805d0326 0x1f0a171c2851419) (w 0x2b94361845f033a 0xd1c40186290926 0x6761c780070686 0x2b8417ec53d0d89)) (q (w 0xb4371819d07a7 0x104505819302da 0x1c02e819711ae 0x676003836302ba) (w 0x124c2388639104d 0x16c4401857d0c52 0x5b437183d307c7 0x235c0208a0b0326)))) (w 0x1c1b0827b032e 0x67602e815d033a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,472924145463132199),(3,12886327449),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(14,20771215915279992755492794126762762269),(15,6125535304028468298201679662481442),(18,1026919682966642856),(20,128450951049373550557331463),(21,515043509127709532471063355532),(22,15704899737),(23,7017961338679986557122570189225990),(25,12282093703),(26,127008760782983),(27,134702725259445),(28,8671001163215656140974),(32,1425454),(33,69521204522086717856096394),(37,85771571437601),(40,309514329630138465305336471574),(41,480499473145944359174848778923432426545168),(44,747805852612901954708832616486),(46,837769597927293081),(55,8707921672960638042284),(56,10551974491763392094230),(65,9335110950025413501066),(66,596749969572201874271532884104),(67,106394807241541537069924384),(82,11678122127),(83,842273197621723275),(89,5030488239033334207715344476528654),(90,132504104411281),(97,9335174030110903369933),(100,127242468005662085500534803),(101,111230362392054681878339632),(102,1080963428250927248),(103,846779546229465235),(105,14161469587),(107,594281946773318595245561471008),(108,76471642419525667053494336),(109,8458230324886023307713366859161626),(116,104576031436796394391986205),(120,9335115480016876945582),(123,1135033556444880987),(131,47525417885100442990887960881211252750),(136,37783211921949165929889821),(137,1134986277444886544),(138,86747548824779654812786702),(145,8412526040113757782044),(153,76473745654666869729501338),(156,9298280541959524524177),(157,74956979844762872941092878),(158,16980418780),(161,8892389093356097347728),(163,517249969260297448407461202620828797698114),(165,138544975421470),(166,8855464075063215849584),(168,264948488215860256965866528782),(173,8117414157133615882380),(174,8892168413125931114593),(175,1049465722005545110),(177,279805884528888647386187292704),(194,139104395567134),(195,12987642820766038884384),(199,594245071879327059109264850984),(206,9334890270894960353377),(209,10994736881380184383498),(210,23757406307),(211,91819019944070),(212,94018043199622),(213,98416089710726),(214,124804368777350),(223,14905419600110310195234),(224,95117554827398),(225,99515601338502),(232,1917155),(234,161631296618535),(235,161630893957126),(237,792729753027223687),(241,824254950485901447),(245,34155991763780352463994912),(246,1035923583082487942),(250,8707921672960839467182),(251,197919140020263),(252,212523165492200682788326650029407069528578917757329434),(253,1139547610761617589),(261,792726454290940009),(263,1059696320886729280101571313679),(264,626470506330030850226552897681),(266,10994736874783114616842),(267,197919140020264),(273,8892393620597372199057),(275,8670811983992216232071),(278,31737992437986521172475938),(279,102258474082319),(280,9335174022963071123625),(285,4612122915974116933661),(288,616566985941803192001534238888),(291,9298239962829606625341),(301,130573175505888748673638448),(303,596758432643239455994438869056),(344,8412557569709464420508),(347,1080969475564880016),(348,139104597016685),(357,7822288785896996495509),(358,104576695564622343550132250),(359,102266662445202),(361,58035339130936131205513280),(363,309514329630138468605683433504),(364,114859759342597481028821024),(369,13577312602188029485073),(371,9335156008563756302517),(373,76171514199765414210568364),(380,842268248611438731),(382,5801229707490677797266632867045390),(389,6936818042713054355603),(399,111225787599529900205940815),(401,69521647185412536411717800),(402,32342344752912628957028366),(404,7084252339176946802719),(423,1135012671898730652),(424,106114617516192),(437,9335115476167445512380),(449,14794739153262386675778),(455,16980418716),(458,1058456975657246874),(459,179225227747334),(467,53199119357155448965939336),(469,13578424996242584346664),(471,1139543212648267957),(473,338951646079199678191701676521015765884957),(474,1121528814205984944),(476,62871485144761566481203340),(477,16711819465),(481,100617193595030),(487,12175328513094859710474),(489,708157923277670623500828925966),(493,94904624852840169098043423),(494,1058470169796780186),(496,2515288693821595332952751874785324),(497,5821678026450393669356298902568992),(498,10551803340134145040398),(501,129207784546474),(502,62871706699349633019265160),(506,8154384215269987958920),(525,16107839632),(526,626466575550026989830371754123),(528,106115422879917),(530,86446830016427781773860911),(531,56524034332005950473420878),(534,8412526040113757683728),(535,1085473625216540847),(536,14564352146),(538,279806791001833856837592784913),(540,846779546028187787),(542,708172431494522345095537483808),(552,86443509174609665346363424),(555,114860719424487787185266717),(556,10552375365460971700271),(559,29319808793381737081315342),(563,9298280541963685331113),(575,1139536064882999453),(579,16913244316),(580,34156139337730741036646417),(582,702640713216827423),(583,279803768724178316658479456278),(587,1103507265045233832),(588,1884387),(589,129757607059595),(590,3579064710499651502097),(594,124806650757288),(601,15235342503),(608,1085496716772614289),(609,1675407238955171892),(611,1139547058120138920),(618,1080992019110232232),(620,1117024664621220008),(622,1080943078694838302),(625,1072128614883190179116829851662),(635,224305204486150),(644,1085496718383227025),(646,1080994218401956012),(648,1135039063399170220),(654,15906709713),(661,626472924366164552817562976456),(664,139101979648157),(670,5801229707490677747718790561636366),(673,9187451428493732511913),(674,16443482301),(676,76473708756678421285077164),(677,9298262511619103187123),(678,76473745654662473696542925),(685,1288112508703596570),(690,12886081569),(695,14351864145614343323654),(697,14499438098204019736582),(698,14315123789751604543522),(699,14942159955973048975366),(700,15089733908562725388294),(701,15089887040847405711394),(702,3481969),(703,3514655),(704,3547451),(705,29319698112943135964528654),(706,1026921332435419304),(707,100615112966278),(709,3219725),(710,86447494099196842124509198),(711,3318029),(712,3350797),(713,3481873),(715,3547409),(716,2515266397298923014271456770277404),(717,3350805),(718,1139547061072298090),(719,3449113),(721,130304678666394),(722,3416349),(724,3547421),(725,3023135),(729,16712106137),(730,3547423),(731,14499591248083033849922),(732,1292566082363998234),(733,3187043),(734,3187015),(735,21763284487978060213207046),(736,846779546028261515),(737,3186987),(739,3350823),(740,111230362982079015997546604),(741,106115489833105),(743,3350827),(746,3481903),(748,34155991687194967395319822),(749,3350833),(750,14564114585),(751,453113559839192391425502478367),(755,562999986770894877),(756,106115489980585),(757,3350845),(758,80273610948709),(760,5050916748228279694518374927663136),(763,3547457),(764,3318091),(766,14942313105852063088706),(767,80273610948638),(768,126453636219014),(769,1080944184179867760),(770,15052993570294320398402),(771,7969948303579313021064),(774,1053941280395296874),(775,3023183),(777,3481935),(781,30226429389155004641198104),(783,3383643),(784,2842911),(785,27808651491857247890653210),(787,11585118278274758623261),(790,9335137998015148269772),(792,34156139369260889183739936),(793,1026919683100868776),(799,3383659),(800,3416427),(803,1058448728514674830),(808,76169447916702588443394204),(809,2028466290842674116885172300431366),(810,1562766664964194318),(811,29319698112943136233275424),(813,3416435),(815,24181431311140196295327758),(818,1630397080533745738),(820,3416445),(821,123617277192009961460531234),(824,11585037196439035699226),(829,1661881594719895584),(830,34156139369260888915304480),(847,810742502202212376),(848,100067437764751),(856,100617059377302),(863,279807093454708262015361998880),(864,851276548451647627),(880,6775072594736872621048468771045406),(895,34155991763778151360233489),(896,783706608773414958),(898,100067639132328),(900,837768498281513018),(902,864771402066083904),(905,80273610948686),(907,80273610948698),(909,80273610948704),(910,34155069322960886986653713),(912,12282150963),(913,1139540462862344379),(917,100617260769449),(921,139104932790453),(924,1139547609687883957),(925,1080949679992332315),(926,134702322532448),(927,138554908549300),(928,1135044010798645417),(929,846779546028163211),(931,117269494144196338226946082),(932,122407096840658888262115334),(933,11806208973589042167833),(1002,126455918198952),(1009,69823878667341090608521391),(1020,783705507583754289),(1021,13429788191944845393964),(1022,8855301942176215605295),(1023,12322934001327489499206),(1024,125359158403281),(1025,3383583),(1026,19647258394216945615552526),(1027,19647258394225192691040270),(1028,10551947470165694996502),(1029,1292568830941724704),(1030,125358889861273),(1031,3383599),(1032,12986944725439260139551),(1033,29319698112917294823981078),(1034,11806425149670160719904),(1035,1080990364070584401),(1036,134705007132828),(1037,103366643630123),(1038,6125995858831688525919073555701774),(1039,100617059221639),(1040,100617059246215),(1042,11806425149669892284448),(1043,1080949679992873053),(1044,2482463),(1045,12282380311),(1046,10551947470165694996494),(1048,131952738099312),(1049,11142315338119512449038),(1050,1085473625149415454),(1051,139104932995265),(1052,109962371203209),(1054,1085496714558021771),(1055,1139543212648366288),(1056,19647258394225192422604814),(1057,1292559484488826894),(1058,14508844000472858901004302),(1059,1044962122311065775),(1060,1017919076418715694),(1061,16712007833),(1062,1139543212648317130),(1063,851266649557827642),(1064,3121505),(1065,1715924790516776992),(1066,1139547611097038878),(1067,3514721),(1068,279803768724178326555694850080),(1069,122105197422654854925770786),(1071,1292586425543950368),(1072,12765628834750780792858),(1073,2892123),(1075,3416379),(1076,2580767),(1078,9298028310144358809756),(1080,1040432131049119914),(1081,106115422855322),(1082,3547439),(1083,792729753295634571),(1084,869298093920985248),(1085,106115422896301),(1086,14315123807345938333762),(1087,16980418748),(1088,103366643826827),(1089,1139516821147566234),(1092,1058448728581857446),(1093,1062978718233223343),(1094,132504104698031),(1095,3383631),(1096,2892111),(1097,3416411),(1099,2744607),(1100,24181431293125797785845774),(1101,1044962120432017583),(1102,103916131229862),(1103,1040432130981970062),(1105,85768349671451),(1108,869297544702107818),(1109,2040037),(1112,16912711773),(1113,129206173802669),(1114,94905289007684416478355482),(1116,6494024117452704669832),(1117,102816485294234),(1118,29319808829438021958082586),(1119,96768768532615),(1120,16616688737389691836617105506075492358),(1121,129207784136843),(1122,1085497266260017296),(1123,8670987630975357599883),(1124,1139543212648317098),(1125,136905372803102),(1126,103915594293390),(1127,131953609941073),(1128,139102985756733),(1131,131951059804241),(1132,1657454966879428688),(1133,8560226104488653357120),(1134,869298093920878737),(1135,68915671624569631903293594),(1138,1058442130840731787),(1139,34156139261147557071765518),(1140,29319845722916825407553568),(1141,100617461874835),(1142,104576031414278396255133725),(1143,1878069771875614780),(1144,7181434955),(1145,1085463728873414798),(1146,13356005721448725102666),(1147,1121528813870252208),(1148,106115489833113),(1151,29319698112917294823981070),(1152,1058449279075868826),(1153,10551803340134145040406),(1155,1562802403186245664),(1156,1085463729074946190),(1157,102815746965565),(1158,13577312604388730871887),(1159,1085494518957400233),(1160,106114214789265),(1161,1035925232752582790),(1162,139101174235293),(1163,1139544860908757171),(1165,106115422724249),(1167,1585381974309830688),(1169,1085463728604979342),(1170,29319845736440270149992480),(1171,132504104698025),(1172,111225344855148633803726895),(1173,1035928531555958952),(1174,136904701575337),(1175,37783212016548400826384464),(1176,1121530463808970968),(1177,129207784259722),(1178,129758143275051),(1181,76171514195260715071602855),(1182,14020647011082119643196),(1183,12765561280205473407007),(1184,1085492868750647441),(1185,240188175867049786649616834577),(1189,1121528814205984976),(1190,10551893412126692425745),(1191,12282380423),(1192,24181431293125797785845777),(1193,114856845130878787506634812),(1194,100617462005907),(1195,792729752087707787),(1196,100617126535334),(1198,8855306445777454497936),(1199,1085473625619144864),(1200,106115020095645),(1202,136905372786904),(1204,12765709898993713274909),(1206,544757697290793403921059741836),(1207,869298644146520221),(1208,29319845722916825407553565),(1209,869298644482179240),(1210,837770148085883049),(1211,103366643761299),(1212,10551947455322220896270),(1213,128658364219558),(1214,132506655146185),(1216,136904701657289),(1219,1044962120432017577),(1220,127005875314838),(1221,68915893012521213693763723),(1223,837770148085899433),(1224,1715924790516842528),(1225,37783211944482009621430304),(1228,9150666051479267508390),(1229,1139543212648169673),(1232,68915671624569631903293579),(1233,1058449279075721355),(1234,127008760471623),(1235,1139539910891774106),(1236,1058452027854921882),(1237,1080994218401956011),(1238,871568124268244830591187165214),(1239,1085497266528592017),(1240,75264524642109965081100456),(1241,86749614598901636551639072),(1242,75264524628591469214933137),(1243,136904500256972),(1244,1135044009792274612),(1245,1139539913106604205),(1246,11806479192865622130720),(1247,136905372663977),(1248,11806479192865622065184),(1249,139104932921525),(1250,1139539913106481325),(1251,1139547609687875765),(1253,846779546498138282),(1255,842273746773524627),(1257,76171514195260714266558664),(1259,138554908319893),(1260,11142657661718971670542),(1261,842273747780214938),(1262,1139540462862180509),(1263,1139539913106366621),(1264,1657454962584191024),(1265,114912589840528),(1266,98416425255046),(1267,127005875363990),(1268,564555066033151200969620537478),(1269,1085495065357689003),(1271,69520097640890996886749318),(1272,130306960687260),(1273,1139544860371943580),(1275,229),(1276,132504104689837),(1277,127558852329543),(1278,76171182131347188388020378),(1280,1121528813870399654),(1283,103916332572838),(1284,79170139185167),(1285,9664061455),(1286,13577312602188029493265),(1287,29319698112943136232964110),(1288,34155733468823776722681870),(1289,1085496714558021774),(1291,102265051004955),(1292,1080966175620202523),(1293,12987070831177165439005),(1295,105557411618831),(1296,8412584591307564245134),(1297,8412526042313250930856),(1298,1058449279075877039),(1299,846779546095444141),(1300,98967590600734),(1301,1139547061005811892),(1302,864790096045736000),(1303,102816283992218),(1304,9334894774494990540970),(1305,1134992874514653275),(1307,837755298839748666),(1308,1860030631871332366),(1309,1139543212648366256),(1310,12322906976431257542726),(1311,12322906976431257542670),(1312,100617260753031),(1314,106115422920864),(1315,9335151511563211866284),(1316,1058470169796796554),(1317,1058470170803527855),(1318,127005875372207),(1320,1121523315976298665),(1321,1121530463741853863),(1323,134702725243019),(1324,130303873360038),(1325,12987016787981905813536),(1327,139101174456496),(1328,134702456807590),(1330,68915413320611904489668742),(1331,139101174358189),(1332,96768768655499),(1333,16443400338),(1334,102266863780006),(1335,869298643206905886),(1336,6936818041062713122950),(1338,12214198287),(1339,139101174407344),(1340,1134986279256858705),(1341,702640713217220636),(1342,103916131229846),(1343,15772459234),(1344,1925349),(1345,69520097627382948394500263),(1346,16175112368),(1347,9187577558970112794791),(1348,9187577558970112794774),(1349,1040433780786364585),(1350,136904768463029),(1351,79172421288017),(1352,1121523862846480534),(1353,9298240006267967209642),(1355,136351522848936),(1356,13355924648408021327914),(1357,85772310077578),(1358,1049431082355728518),(1359,138555177107636),(1360,70729281732942006387622062),(1361,12282380441),(1364,8412557571359201657000),(1365,68915413320611904489603206),(1366,106115422871725),(1368,914334090999971996),(1369,61057653792573688533360749),(1370,1012654900665982928595003260938),(1373,68915893003520062491336849),(1374,8412557571358731862166),(1375,8412557571358731853959),(1377,12282380435),(1378,127005875388591),(1379,8523422685585472848022),(1381,100616656707614),(1382,1135044011469734057),(1383,12282282119),(1384,106115557187614),(1385,136905372786839),(1387,846779546028318867),(1388,1026919682631098536),(1389,98967590600782),(1391,85765866643483),(1392,10552240204141474078734),(1393,96768768655403),(1395,98967590600800),(1396,85768014356507),(1397,12323478983612450865166),(1398,79167052046361),(1401,139101174407328),(1403,264946673646399610962649014289),(1404,16711983320),(1405,52779712503823),(1406,869298093786661009),(1407,23878056036510077672480790),(1408,1067480117562171565),(1411,136905574195431),(1412,623997044324487282614945054891),(1413,106115020071065),(1415,1418650926796947470),(1417,9335174030111171993776),(1418,106394364519677170971017248),(1419,14020088509750865256508),(1421,1360184397399375886),(1422,122406174417886809864421391),(1423,1139543212648169648),(1424,1062978718233125037),(1425,129206173704365),(1426,76171514195260715071594663),(1427,9335174029561080225960),(1430,91280762393957613720428558),(1431,86441553765684210439553055),(1432,10552361790336296804366),(1433,102266863722662),(1434,1058443230822129803),(1435,68915671624575129729958038),(1438,1121528812326486185),(1439,19647258389713345988182033),(1440,702630266581557309),(1441,76171514199763212838469801),(1444,702630267856855070),(1445,1121528813870096557),(1446,136904835514480),(1447,9039931519648602062987),(1448,128105386942614),(1449,1121523314097201318),(1450,9298262516566905512115),(1451,1121528812326428817),(1452,788225053955334286),(1453,842269349196734606),(1454,127558851551271),(1455,10551893420373096783894),(1456,824254950418817166),(1458,9187528012779088347305),(1461,846779546565230738),(1462,76472970648195005167239307),(1463,76473450448206100000374941),(1468,344404971363421421651615620782007716675598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968179,get4 s1968179 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968179 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8c31a85b507a5 0xf4e50588b10926 0x10ae09383c70e39 0x5740ce88d707a5) (w 0x1740cb819302da 0x1763ab80070082 0x13b4301842b0029 0x3400980110246)) (q (w 0x129403784a915b2 0x563848adb1452 0x48e2b483e91031 0xd9c54283330561) (w 0xabc4888a4512be 0x64c1b3415d832e 0x2d0c3b1419d8666 0x6741b1832f0562))) (q (q (w 0x67652f8a850842 0x13142678043061d 0x116c19782e114ae 0x246c15885b31096) (w 0x67415582a51156 0xf4e43a82628087 0x10ae2528a7f0561 0x282c37180b30f65)) (q (w 0x25cc1b2816d0eae 0x674155891b0086 0x1c020805d02ba 0x24cc53f8ad88087) (w 0x2ac4591415d894a 0x65c15a819d8442 0x246c4b9836506c6 0x10c02e8007005a)))) (q (q (q (w 0x10de0cb89108867 0x83422a82cb0625 0x81413181190242 0x47a090c36904f6) (w 0x212c22d820913ae 0x2cc343411f8b66 0xec0e9820a8167 0xa1405882650a36)) (q (w 0x4841b0811f0166 0x5a4092873b01d6 0x16d42cb857d02ce 0x124c31a862f10ea) (w 0x282c48d88d70096 0x22c43ab8335086e 0x104219891b0086 0x1740038ad1066a))) (q (q (w 0x71c1038a9e8077 0x83427788e68167 0x49439d888316f2 0x207208fc3e302ce) (w 0x124c31a88750b6a 0x235c371811f1162 0x12ec3e4411f9416 0x228c54789510726)) (q (w 0x1e9c37787cd0d16 0xd940b6891b023e 0x81c0ff836304f6 0x10cc21b803b06c6) (w 0x1c020805d0086 0x2a140a185848077 0x129401c86328087 0xb74021824b0073))))) (q (q (q (q (w 0x1760b886cc8087 0xec05a80431545 0x5aa021c007005a 0x26c09382651052) (w 0x2a8c16e8038816b 0xe601d802d0496 0x1be41fd88911359 0x65c46b86eb0dfa)) (q (w 0xfec17f876a823f 0x138c2d6861710ce 0x285a090ca0b02ce 0x124c09086291472) (w 0x64c0b688d7023e 0x1c7208fc1971416 0x1bbc3e6868b1146 0xf1c458811f0f4e))) (q (q (w 0x74c00a88b3068e 0x2a8c17882bd05ba 0x5b40c9819701f6 0xc54021803906d2) (w 0x1c016803b0082 0xe3c24b8568802b 0x189c372403989f2 0x16342498a7b0a7a)) (q (w 0x219c2bf885708b2 0x99450585d30bae 0x16e457040439416 0x228c3e886cd0642) (w 0x22c4021876f0dde 0xa9401c40439416 0x2c8c091856c8073 0x10c01c82b5049e)))) (q (q (q (w 0x2a8c17882bd03a6 0x23e4016804101f6 0x9ec1b2819702da 0x1c01d801506c6) (w 0xcbc198842a802b 0xb0c0ce842a8073 0x246c01c83631546 0x1c01d802d002a)) (q (w 0x19d422f8688802b 0x1b5c22f87c08073 0x2b8451b84928087 0x175c2bf885708b2) (w 0xe4021828504ca 0x1f2450588d70dea 0x5b40c983531476 0x74c0ff820306d2))) (q (q (w 0xb407d82f11312 0x5421b81c5038e 0xe6003803b0082 0xe4021c98f06c5) (w 0x1c01d8015038e 0x278c1c386068073 0x13b41f58529101a 0x297c1b183051526)) (q (w 0x7fc10182010932 0x3ec55182f11312 0x246c21b81c9038a 0xb401d80150072) (w 0xcc457e4007800e 0xd1c1a18584802b 0x7419083b2805b 0x1e7c36b87790073)))))) (q (q (q (q (q (w 0xee3fa87250fb2 0x1ee438a87970071 0xe63b686cb0f8a 0x1a9a08fc2a506c5) (w 0x1a6a090c18102f6 0x1a6a091c181031a 0x1aa435586a5165e 0x4400687168287)) (q (w 0x5b41b2416b8026 0x220454d82ee831b 0x66455d8197861e 0x1a620cec36306ca) (w 0x1aea100c17b02ea 0x806100869b0306 0xd941b182af0331 0x82e43f8584840b))) (q (q (w 0x4ea0a6c7db0299 0x1fcc3d9809b080e 0xf2c212413b8db2 0x125431a85b508b2) (w 0x35e06b84071422 0x96400382050275 0xaac2ce85268277 0x117c20084070fe6)) (q (w 0x1ecc3e1809b02a2 0xe3c09d802d0db2 0x15a422989f08277 0x16142a085530ad6) (w 0xd8c0cc82a30552 0x35a0a8c38f06ca 0x126407887ad0136 0x110c1788a530ac6)))) (q (q (q (w 0xb42a18a8b0896 0x20dc0a883350686 0x964003838f0276 0x1c0a886fa81af) (w 0xb454586f481e3 0x1bcc0788ad10686 0x1c100825901ae 0x65457e402d84b2)) (q (w 0x3c63dd816a81af 0x35c28382a51189 0x1dea09dc3490a62 0x5463e187b3165e) (w 0x21cc0b5c14f0ad9 0xd9443f8585049e 0x992165c34906c6 0xd8643a85b51662))) (q (q (w 0x4ec12788d7010d 0xd2410540878692 0x74422384b48277 0x147c17082ef1256) (w 0x82e2b6856b075e 0x124c3d984090d29 0xe3c238820a871f 0x96415a88370276)) (q (w 0xd940ca8635010e 0x1fca09dc34906c6 0x11c42aa856d13c2 0x235c24a84930896) (w 0x196409d82ab040e 0x9ec50583610c6a 0xd241b28363032a 0xb41a4818d005a))))) (q (q (q (q (w 0x21d444786e08277 0x93c04386350c52 0x65437985850596 0xd241b1827b06ca) (w 0x110c2aa86fa810f 0x7fc103820b85e2 0xd241b180870597 0x33441b86fa810f)) (q (w 0xd941b18195010e 0x4ec12c802d0692 0xb60168349031a 0x21e2da8597020d) (w 0xf2c3b389a70f19 0xfec0928783105a 0x18a42da888f02ce 0x26043c541078c6a))) (q (q (w 0x4ee28381d10a56 0xd26200840711b5 0x1e421d9c82d0ecd 0x11c42b689df0276) (w 0x3641a681070926 0x287c3c487810a62 0x1c01686e70242 0xecc3c1410784b2)) (q (w 0x4ee0b3812513b6 0x11c42b585410f21 0x1ccc3c843b38922 0x18a41d983e38896) (w 0x287c1a5813b1006 0x1c01686e70242 0x213c40d442b84b2 0x74c41682670ece)))) (q (q (q (w 0x3ac09282f10f06 0x21d42da816902ce 0xd24264878a8867 0x10243c78683055a) (w 0x4843c08495080e 0x1e2a22ac0070dce 0x11542258791125a 0x10ac51684330c6a)) (q (w 0x48450f8557020e 0x964003802d0dce 0x10ae22f8782820f 0x964003812101b2) (w 0x10ce4bc878281b3 0x1d9c3c681270ce1 0xc5419c878f075e 0x12441d9840708e2))) (q (q (w 0x18a42d68867092a 0x41c36384331006 0x9640038a1f0242 0xf8c01686e70f02) (w 0x8240424339805a 0x1e3c34182ad0692 0x10ac20084070812 0x66c06c8339145a)) (q (w 0x287c09081070d8e 0x1c01686e70f02 0x1a34216402d84b2 0x16d459786fa810b) (w 0x8bc17e40d98c6a 0x3642da81078dca 0x54437d40d98c6a 0xc842af866f0b6a))))))) (q (q (q (q (q (q (w 0x26bc3f941518db2 0x124c52d84ef0802 0x1ecc06c8151071e 0x36645887f70ef6) (w 0x54631a85b508b1 0x18d450483610df5 0xbf4228876a85fb 0xe3a17ec6350b6a)) (q (w 0xbf63fb82fd08ee 0x13ec29d89b70aa5 0x93c21e8559056a 0x1b94370883309de) (w 0x282c2c6847706c2 0x9ec17e88ab04b2 0x223c31a85b510ea 0xce631586690c52))) (q (q (w 0x1254248847714f1 0x90417085848693 0x154c2aa88ab054a 0x1fd41b0825a8483) (w 0x235c24984770296 0x282c1a4844b0482 0xbf419c825b84f6 0xd8437642fd84f6)) (q (w 0x9ec31a8a0b0673 0x1e9420486888767 0x112c12087c087c7 0x196424a84930196) (w 0x282c13d833907c6 0xbf41d980cb8f86 0xd8c1b2816d032a 0x1be45a48a5a8483)))) (q (q (q (w 0x1b5a17ec6fd0dd6 0x28643bc814d01b6 0x1e9452d85ad0fea 0xe219cc8b108b2) (w 0x54419c40399162 0xc844d988088673 0x2bfc11786c90f6a 0x3ac51982fd108a)) (q (w 0xb8417682ef03a6 0x36457c85530b0a 0xece51984910896 0x1b243da871100a5) (w 0x14e31a85b5165e 0x1bf435d80db1451 0x2ba4235837100a6 0x18ac5198143020e))) (q (q (w 0x18a430f86350b6a 0x2ac15183390766 0x9ec12082050332 0x1c1b2836302da) (w 0x235c24a405384b2 0x1b8427784888287 0x282c1b086770df2 0x10a102c87504b2)) (q (w 0x1242021c053038e 0x14e1b281951162 0x112c3e18af90339 0x1c065819500a6) (w 0xd8c1b2804304b2 0xe3c23b87f680a7 0x1f6a120c25b0197 0x28cc0ce87ab14b6))))) (q (q (q (q (w 0x14c1208195055e 0xd940218259000e 0x1c0ce405386c6 0xd820cec365032a) (w 0x67437987ab0136 0x6761b1827b04b2 0x906454820d07a5 0x96e13d83611069)) (q (w 0x4dc0e98acf0355 0x21ec43982650592 0x664120825b056a 0x964003819d1416) (w 0xd8c13d836510ea 0x9064bc86d8833b 0x906120809b0f65 0x10c029819d0c69))) (q (q (w 0x18d41b0820a8087 0x2a7c50587c30196 0x9ec15481ff040e 0x63402181c706c6) (w 0x14e22185528087 0x63616e82e505de 0x61e2938401030d 0x1bf417e8b491629)) (q (w 0x92c1a281510072 0x15e201cc04304a6 0x18140498097018e 0x1134416801d00e2) (w 0x1e543b586c91366 0x1ed43d486a90e22 0xbf401d8a5b081a 0x124c20083a90a4e)))) (q (q (q (w 0x28cc12c80070922 0xf1c45984248077 0x2ba4180846d0426 0x16d42c0861f020e) (w 0x28cc01d86350c52 0xd1412582530072 0xc54455818d0b0a 0x3643e140398086)) (q (w 0x31e02183410077 0x183408a882d01e1 0x2b6c254809b03ea 0x161451484a50e12) (w 0xd1401d40d984b2 0x10c01c80c701b2 0xee4fb85848073 0x10c01c832f0662))) (q (q (w 0xd140bd869e8073 0xe4100834114de 0xe60218259000e 0xda2063c2ab1679) (w 0x31a06cc2a9032a 0x41e24a81430802 0xbc40a1c203153d 0x282c0e3816901d6)) (q (w 0x1374102415181b2 0x16d444781511686 0x71408386350c52 0x36402183330392) (w 0xb8c3e041078072 0x5462be87a50d12 0x5442d881690dd9 0x80c26882f101d6)))))) (q (q (q (q (q (w 0x41c2258555097e 0x41e01c80d91416 0x154c2a8844316a1 0x19a458b858c82a3) (w 0x63631a862b0b6a 0x134446b80f70925 0xd24225892d0aaa 0x41c0a8853b031a)) (q (w 0xe418a80d91416 0x1f0c07bc0430666 0x1bec416877a820f 0x41c06586350b6a) (w 0x10c19980f71416 0x2c92065c03901b2 0xbc417780f7958e 0x2d0c3e0848f01d6))) (q (q (w 0x2b440e487a51162 0x7140e380cb06a6 0x1fc2083c0430072 0x224c36d87b501d2) (w 0x63651985ad1366 0x59404d81290d91 0x12644fe818d02d2 0xbb40758305060e)) (q (w 0x1554063820305e2 0x124c2258401125a 0xd4c56883150922 0x28cc02181c5038e) (w 0x31e01c81070196 0x1b6c3da809b12f1 0x18ac2da86690aba 0x54429d80c70c6a)))) (q (q (q (w 0x2b4418a81071466 0x7140e380cb06a6 0x254a063c0430072 0x18a424987f70802) (w 0x41e2d688030cd2 0x41c0a8c2410f85 0xd4c56883150556 0x10c01c81c5038e)) (q (w 0x41e06588b1018e 0x124c3d984070fe5 0x18d42da8150831b 0x2b444588107031a) (w 0x7140e380cb06a6 0x10e06380430072 0x31e0bf818b0d35 0x31c33b817b0ce5))) (q (q (w 0x10c10080d9018f 0xe612c80070072 0x1b5a021c4af153d 0x1e0a065c6b50306) (w 0x18a4248810788ee 0x1e4c50f813b1006 0xb401c86e70242 0x1e3a0a8c259000e)) (q (w 0x24ac0758ad3091e 0x1e04170847705de 0x112c3c885530f06 0x1b9c090879302a2) (w 0x964003802d0072 0xbbc2d6855a82a3 0x7415e812701b6 0x1e4c0a886c708fa))))) (q (q (q (q (w 0x1d9c3c3877f0e16 0xb401c86e70242 0x1a0a06dc259000e 0x1004204878f0982) (w 0x21842498a5b0f1a 0x16b440188930c52 0x1e040988477165e 0x4843c987670f06)) (q (w 0x62e12c80070dce 0x28b40a8834f01b5 0x36e01680390316 0x4ee09d89790d8d) (w 0x124422585530f21 0x287c09d88030c52 0x1e4c01b81070f06 0xb401c86e70242))) (q (q (w 0x1e4a01bc259000e 0x7c40eb4107820e 0x1714106826304ce 0x4bc2b9833b0622) (w 0x31407786c7024a 0x16d40b4897902ce 0x1c2c248863510ea 0x48408387830efe)) (q (w 0xe412c80070d4e 0x1884430413b805a 0x1e34092815182ce 0x1a0c12f84c10b46) (w 0x296c20084090f1e 0x100c1fd418b8926 0x4bc2bc86530c0a 0x5a40b380c501de)))) (q (q (q (w 0x18d431485b5111e 0x4ec226844f0316 0x41c3c18781143e 0x1b9c0908037145a) (w 0x1c2c12c80070d4e 0xb401c87870efe 0x4e4341403781b6 0x296c204878f0f22)) (q (w 0x2cbc40186290926 0x4843c1878108ee 0x71400387930dce 0xe43b38259006e) (w 0x2b1c3c540db805a 0x18d42da816901d6 0x1e0c23b87890922 0x3ac24741078f26))) (q (q (w 0x80c26882f10f1e 0x41c22587910aaa 0x1e0c3c08a1f08ee 0xe43c986e70242) (w 0x71412c8007005a 0x18ca016c0db006e 0xd1406b403793ee 0xd941a08a648073)) (q (w 0x118206bc039032a 0x3fc0d640db8716 0xd041b1410781fa 0x4ee22285548273) (w 0x2a7a0c5c3451315 0xd5c016418d898a 0x1fdc00e86d8833b 0x1dec3d087290fba)))))))) (q (q (q (q (q (q (q (w 0x7260e38a8a803b 0x75e45589f90645 0x26e20f8c2c31541 0x2a7c26a83870782) (w 0x82e49582058586 0x47a120c1c71599 0x34555411f868e 0x7fc554425b8022)) (q (w 0x21fc52f82ef05e2 0x2c2c216425f866a 0xaa60bf848d0d1a 0x23aa155c24f0569) (w 0x269428d40f381e6 0xb941b142b587fa 0x24ec53642e3819a 0x2a0c53642fd9156))) (q (q (w 0xa1437f43239256 0x78410384b68673 0xd3e11585868693 0xd8654f82e30aa1) (w 0x2dc05e83bf0099 0xe3e1048a9c809b 0xbe21d9c2590ff9 0x12ac5a742f9826e)) (q (w 0x33e06880ce877f 0x20a068c1c70e81 0x20dc120408385f2 0x8b624f822c8483) (w 0x4ca1e0c4a107c1 0x5f459f4133839a 0xf4e0b8843482fb 0x26d21d5c1b30755)))) (q (q (q (w 0x22ac49d43e1839a 0x10364558b2487c7 0xbaa043c177010d 0x71c2a142eb950a) (w 0xf8615383e0884b 0xfea215c17508bd 0x11e433a442d8812 0x92456c44338d12)) (q (w 0x10f609588bc886b 0x1f2a066c0cd06c5 0x5c44bc445189e2 0x1a5c3e286db011a) (w 0x2cc2c241718dfa 0x2ce12588ab065e 0x26620d5c2c90355 0x2934020445583ca))) (q (q (w 0x1a2c02e86ee88b3 0xa7c1b4405d8096 0xd1443c445d8082 0x5be0b786cc88bf) (w 0x1f3a180c20d0601 0x71c4ba401d803a 0xd14148836288c3 0x135609382fe891b)) (q (w 0x1cac49544d78642 0x138614e836289bb 0x11e452d886310c1 0x6743e444e38256) (w 0x1f3a287c04109eb 0xb245614525833a 0xbb4134830c8a5b 0x764534430d9552))))) (q (q (q (q (w 0x48409186e68a7b 0x11dc4c88b168247 0xc4419e841c8a87 0x151c10f841c8a8f) (w 0x1b1c09a82d2883b 0x201a169c6e702ea 0xc4c187820d062a 0xc3c16481a88a8f)) (q (w 0x19ec28d455b8622 0xca619486e68acf 0x1aea0c8c19102a5 0xca619481890302) (w 0x15a63c581810de9 0x4d42b8c1810bfd 0x1c32169c32905a6 0x10fc0ac45718ae2))) (q (q (w 0x15ce04e88f2887f 0x9ca29ec29b0a79 0xa6e14d858983b2 0x245a2c6c7430ab5) (w 0x604516459585c2 0xca409b82d28b3b 0x179439082fe85a7 0x88428184ea8b43)) (q (w 0x288443b80108a07 0x16ce07381588b4f 0x129e25384a90a45 0x145a1cec3b70739) (w 0x9ec57143b78506 0x12dc0ff84668a47 0x11aa233c9b1098a 0x202431084b78262)))) (q (q (q (w 0x1ab457686ee8b73 0xc8431140c7818e 0x2d7413243218256 0xe141c384828b8b) (w 0x102442f894c8ba3 0x114622887cc8bc3 0x18ea2f1c2830f81 0x101c3e0458b8b16)) (q (w 0x2cbc37745fb8f4a 0x241c49f45ff8f6e 0x5cc37746078302 0x182e19487850d9a) (w 0x46a306c2a70ced 0x1be230ac0e101ea 0x15c230ec6eb080e 0x65446e4621813a))) (q (q (w 0x18965a087b48c47 0x6b2313c4091285 0x101c3f641ad826a 0x7760ee8b528c6f) (w 0x18da0d6c1370359 0x18de1ff83fd0796 0x1c4a228c4510fa1 0x4231cc137026a)) (q (w 0x8fc00f464385f2 0x1afc40a849f05aa 0x68414181eb10b2 0x189e0bf86268343) (w 0x19161f983e91115 0x8be141822f04c5 0x19263e781810df5 0x19363ab81810dc5)))))) (q (q (q (q (q (w 0x1f3434583d30ddd 0xf4e3db86cd0f96 0xbcc52080fd0351 0x7600e86fa8ca7) (w 0x154a330c6b11579 0x81c5344663877e 0x198e33181d90aaa 0x17020f1c03103c5)) (q (w 0x9d402046678d82 0xc8623d83208ce3 0x75c49582dd0645 0x11ee04781688647) (w 0x146c28c823f0459 0x23c14688048ce7 0x11342278604851b 0x205413d84588c0b))) (q (q (w 0x29842a9467b86ba 0x1a261628ac28d0f 0x1a3605d807d0335 0x1a5e20184750925) (w 0x15e2352c3e7082d 0xb2418546a781da 0x1b065308b068617 0x2302363c1f304c1)) (q (w 0x31402d802303e6 0x5a40b3826504c6 0x8e16a85b510ea 0x23da02dc68d017d) (w 0xed2062c94b049e 0x27043fd41f389fa 0x7f4116468d8426 0x7e363801e845b)))) (q (q (q (w 0x17dc1af802306b9 0x1b1e43a89d88047 0x46e08d88010181 0x255a365c3f109d5) (w 0x45c07346d1801e 0x5640ab843b05be 0x3c188830f00c6 0x101c2c146db826e)) (q (w 0x1b7e19588148b07 0x11a2370cab109d5 0x2cd413c46f388ee 0x8941748aa904e6) (w 0x1bfe07f870c8def 0x12f2185c33b0615 0xb43c2470983ca 0x1c5e42a86fa8e17))) (q (q (w 0x1021eac3e907a9 0x344f4471984ca 0x1c86509871d8022 0x1c9e14a89eb1211) (w 0x1a2c3e58af70ddd 0x1cbe28389dc8e57 0x25623a0c295144d 0x8745ac474383b2)) (q (w 0x17a418683628e8b 0x73c197830d955a 0x1dc60ff8a068ecf 0x2fa311c3330c45) (w 0x12423b9c09f008a 0xf2c313477d88ee 0x14a626485288c4f 0x1252207c40f0925))))) (q (q (q (q (w 0x11e42364783880e 0xcec19b8a228f0f 0xcee0958786866f 0x1ad43c78623000d) (w 0x5ec0c086930dae 0x188e3e6817f02ea 0x180a36bc1e50fcd 0xbc23c3c135026e)) (q (w 0xd444f478d8dae 0x9e404e82ba806b 0x1e3e11282bb94d2 0x1e4e07e80ff0c05) (w 0x11140ee47ab8f1a 0x1fcc3c687e7125a 0x92c52687e68f1b 0xbb43ed878d1552))) (q (q (w 0x170636b87ab0b82 0x1b5e3e081310ef1 0x982090c1210f09 0x2cc1b4478d8506) (w 0x21a426b40b386ca 0x135c0938b0e8f57 0xdcc26f879c8f77 0xf9c1f644df86de)) (q (w 0x2c7c103883e87db 0x4d609a81528f7f 0x21123ebc09b07fd 0xa3434747db811a) (w 0x1bba146c7ad0f16 0x256428747f18cfa 0x1554174892d040e 0x2ab455d80a48ff7)))) (q (q (q (w 0xb0c3fd86330842 0x25ec10540a59156 0x19444189a9088a 0x27e41218abb0142) (w 0xb0c3198421155a 0x294455803105d2 0x133422284ba8143 0xba405280a10a1e)) (q (w 0x17a41828272814b 0xba405080a5052e 0x2960e286628143 0xa3618a828d0de9) (w 0x1cfc3a182070aa1 0x29c2052c2c3014a 0x29340c6878f0496 0x18ca018c0650062))) (q (q (w 0x81413982951156 0xba416180a50062 0x18ca018c0a1044a 0xb0c14d8273052a) (w 0x75e12081d6814b 0x15b405c814f0335 0x94127824d0622 0x297a0a7c33d00b6)) (q (w 0x53e161814f1576 0x2574155816b0331 0xcf441b887314be 0x1be4506867682d7) (w 0xa5655d83688483 0x1ab437781790241 0x31c14a81218246 0xf9c365417982da))))))) (q (q (q (q (q (q (w 0xa6e07f81aa852b 0xaae161818d0de9 0xaae155818510a9 0x5cc04681510f59) (w 0x1b4c3c5868f0f7a 0x10412b82a70fca 0x494030813708e2 0x87c20e856d0e82)) (q (w 0x22ac0e28507067a 0x110c4df4173906e 0xa6c16181730c66 0x2920b9c2ab1156) (w 0x28040b940a5844a 0x25920b9c2e903a2 0x13ac24c83d10c5a 0x5cc11588c909f2))) (q (q (w 0x1ca0b9c8ab0536 0x6fc24983df0b1e 0xbd42d488570292 0x19bc336810b05ee) (w 0x15744c9811102fa 0x1f24369847d0656 0x1fac38f87d30d66 0x3ac30580fb0f16)) (q (w 0x14ec0eb80410466 0x13c22189a10aa6 0x1344319821f0556 0xb0c0b9818d153e) (w 0xba414d88ab014a 0x1a3c195817c80e7 0x4463c587eb0da6 0x5265aa843f0a95)))) (q (q (q (w 0x1e143e68451076d 0x894174827882e7 0x2944146417d8536 0xc404e841d0b1a) (w 0x7440be80650142 0x22ac14d800901d6 0x1262018c0730b82 0x1bdc463844703ba)) (q (w 0x286455829b05d2 0x28445581790061 0x5e2018c0fb0082 0x39a050c8ab01f6) (w 0x134c23f8159000e 0x1b6a0bec8ab0aaa 0x14fc0be89b70902 0xc440e28063148e))) (q (q (w 0x22ac4d18137083a 0x1bd419286d282fb 0xf4c0ebc7e50f7a 0xa363d6821f9416) (w 0x297c003819b0182 0x18cc49682070412 0x22ac161850b07ee 0x1474039803104b2)) (q (w 0x2ec14642ab8aaa 0x132c1e28065064b 0xe44188824f04aa 0x14fc15589ab0a1a) (w 0x110c2aa851d0aa6 0xc412c82c302fa 0xb2414d80731156 0x13fc5b2863284ab))))) (q (q (q (q (w 0x15542b68255138a 0xb0c22185530a7e 0x8ac37042559156 0x81c10483248557) (w 0x1f02192c555125a 0xcf637c87ed02a2 0x1bbc3e581510f6d 0x1bba0a8c33d03d6)) (q (w 0x54404d86f903d6 0x18cc1c7814e82a3 0x67415b80fb0586 0x95c13d81510f4e) (w 0x12141f783250c66 0xc44092806500c2 0x12fc29f80a10012 0x158415584710aaa))) (q (q (w 0x95445584430aa6 0x1cc018825902fa 0x53e14d82c90586 0x8241c883f50519) (w 0x1074496820709a6 0xaac0a780670612 0x155429f82550ac2 0xb240be84430aa6)) (q (w 0x964455829b0586 0x14a033c0730062 0x39a0a7c06716aa 0x55c2a981170876) (w 0xb0c164814902b2 0x39c031831081cf 0x19c14d814f026e 0x45e45c821e81cf)))) (q (q (q (w 0x1940a880bf0765 0x105c08b8311024a 0x22c44e9838b0f5a 0x39c003819b0886) (w 0x81c269820906c6 0xc412c829b099a 0x2a7c25f80730142 0x12f205fc0670586)) (q (w 0x189440240e7888e 0x39a08bc6eb0f02 0xba405f820503a2 0x1fd205fc06700e6) (w 0x19a42be85590a2e 0x24ba09bc5ad0b62 0x5c437c86ef0c3a 0x282c29d813702c2))) (q (q (w 0xd8c02d85530766 0x1c591838f0886 0x22ac07584cd0c66 0x16e45884bf04b2) (w 0x112c08887f10df1 0xecc50589d3022e 0x14441b180bb0716 0x71410384d30412)) (q (w 0x13bc28e805b040a 0x194036806109d6 0x8ac4d18311024a 0x19c54f84bf017e) (w 0xa6c00480eb0586 0x16e05080730062 0x1b243da86df0f01 0x29ac2a940618f62)))))) (q (q (q (q (q (w 0x26c0eb40678862 0x13a43d687c90dea 0x10742b1892d0932 0x714287835480db) (w 0xba40e880e7040a 0xb0c12c855300da 0xc402d8305060e 0x286039829b1156)) (q (w 0x20142f9857d0481 0x282c08b870b06ba 0x9440cd802b0766 0x24b431983310496) (w 0x105c05089fd0932 0x1b42a583870716 0x155425f800702f2 0xc5445580eb0aa6))) (q (q (w 0x96402d8307060a 0xb0c14d80730062 0x1bbc0b186e68057 0xaa036c6f90dd6) (w 0x52c036402b8886 0x123c3d6406d8dde 0x17bc40a878a8143 0x28205dcb5f1006)) (q (w 0x1ed43d287a708ee 0x28603687e70176 0x1334050800702f1 0xcfc46f8a9f097e) (w 0x3ac161802b0666 0xc1418383151156 0x1cc018825900b6 0xc60a586ee8057)))) (q (q (q (w 0x16e5af88970fad 0x1ce46b8a8f0f99 0x1592050c3bd0d49 0x27f205bc16d016e) (w 0x13205dc22b1186 0x7b2026c00900f2 0xac16182f1031a 0x1e61618acd0012)) (q (w 0xe241c68419094d 0x1eb40eb87c8817f 0x79441e89090112 0x2fc05286610c86) (w 0x2b3403c82250ae6 0xf8a03cc02b0586 0x1982052c66703ca 0xac16180a51156))) (q (q (w 0x2fe01582f0814b 0xac05f88ab01ed 0x189420381728223 0x1b1c42085d90cb2) (w 0x8ec3d341178506 0x45c04d87b50d92 0x26c19e41178506 0x112c08b87b10e76)) (q (w 0x1b403388b10892 0x182c02084bf0e16 0xb0c54f802b0592 0x1c55d819880db) (w 0x2ec03680b30842 0x7b454f84af0962 0x71400482c303a6 0x29408882f9039a))))) (q (q (q (q (w 0x1b601582f100f2 0x18cc56680f705e1 0x1c6a03cc02b0586 0xbc402081e9033a) (w 0xac4fc820b00da 0x29655681c50592 0x28aa07bc5250081 0x10841278abb02d6)) (q (w 0xcc40e681c50586 0x1f3a088caad000e 0x2ab4020819d014a 0x3fc4f240a58222) (w 0xac0cc85491346 0xd941b1825f1576 0x18cc2f48927000e 0x294161833510fe))) (q (q (w 0x1043ef830c8223 0xa5c2c441178a4a 0xc1407b82c3006e 0x1e201bc0a5022e) (w 0x294088803713ee 0x1d9c0ec8584806f 0x8ac06781c280f3 0x1614454832f03e2)) (q (w 0x50a052c9f700f2 0xbbc4a780a5038e 0x29601b82ed10f6 0x33c38d819d0e01) (w 0x1e405283351102 0x27dc43d82ef129e 0x3da052c03705da 0xbb443d80a500f2)))) (q (q (q (w 0xde05287df006e 0x1fa203cc2970e85 0x72c51540a59602 0x1bea052c347014a) (w 0x33e0b680eb02ca 0x16d406789e70fd1 0x1fcc34a840f0c6a 0x29dc0b6888d053a)) (q (w 0x2942f48a9715e6 0x3de03c84c6819f 0x11c42ca8ac50fd1 0x3dc2f48a97019e) (w 0x4c437d40a5814a 0x1f0c01b877b014a 0xd4422f8a96814b 0x17843d940cf92c2))) (q (q (w 0x65434a86fb0262 0x1f0c23b80cf02da 0x2943fb80370ef6 0x179c41585b8819f) (w 0x11dc37d801d057a 0xdc3bd86d90fee 0x740ba86fa803b 0x2943e180cf0db2)) (q (w 0xda414e804a803b 0x7402040cf82da 0x5b422f80ce81ef 0x1ed420387f4819f) (w 0x14ec458855d0926 0x94c0c34111950e 0x18a42d686690222 0x33c18a848d1006))))))))) (q (q (q (q (q (q (q (q (w 0xd8c122827314ce 0x1bd2088c01d0522 0x1dd4466808907ca 0x9cc0f2848d0da6) (w 0xdc1b18245019e 0x1f22067c1110522 0x33c1488111949a 0x1f2c1e5865e819f)) (q (w 0xb7456287c8822f 0x4de067807915ce 0x7420a1c8090f6d 0x279403480e709d6) (w 0xc0c106827903c6 0x16b443387b70262 0xaf407586ef0286 0x1f240f28ac513ce))) (q (q (w 0x1dbc09b836502da 0x226c3e44137806e 0x5265478515097e 0xa7c29e813915cd) (w 0x5243e64139819e 0x3fc0cc871b0272 0x13bc07e844701f6 0x50c2d8857d026e)) (q (w 0x1dbc377816d01d6 0x74422a4137806e 0x4e60f2868711ca 0x44609b829d0221) (w 0xda41b287e30f91 0x279c3e441378f8e 0x72088c1370222 0xbbc21782e11512)))) (q (q (q (w 0x7408841378222 0x52623b86268287 0x1ef20a7c4430e65 0x1fac40b86f500a2) (w 0xa740a1814f0eea 0x3ac0888037053e 0x72028c16d026e 0xd8c17284430aa6)) (q (w 0x14609b811100a2 0x5620a1c0fb026d 0x4e403285d100be 0x1a1c0e180a509b2) (w 0x111c22180ff1136 0xa7416f81430332 0x2b143f18955053e 0x4dc02881e5149a))) (q (q (w 0x1460e781c70222 0xb943f18a530039 0x11741b48365113a 0x44412c81cf00a2) (w 0x27dc03c8584803b 0x13d200ec01d019e 0x7402085850392 0x1e9a028c9f7006e)) (q (w 0xa8c1b4405f965e 0x15fc02f816d018e 0x1bbc09882ff0bca 0x1043b780070f6e) (w 0x2cb2032c037003a 0x5b402f85b10baa 0xd94377808d04f6 0xdc00e80410ede))))) (q (q (q (q (w 0xc541b182a30d16 0x1f6a03cc7b700a2 0x23634587f9018e 0x22d43e5804303e9) (w 0x240c3e885ad10ce 0x5b41a38253024e 0xe41b483630d9a 0x1c020808d0546)) (q (w 0x24ac3e680370ede 0xbb40e9801d038a 0x19415e82ef01d6 0xe6377805100f2) (w 0x179404d857f07c9 0xaf437784d70f4e 0xd145a586cd1256 0xda41b187d102da))) (q (q (w 0x1dbc01c82a5023e 0x71400e80370082 0x74020819d00a2 0x10e0ce80408073) (w 0xe42924051803a 0x1eda032c01d0082 0xabc021876f0e56 0x2bcc53b816d04f6)) (q (w 0x5b44b040438082 0xc8408a86cd00be 0x1e9c10988f10136 0x1bbc3db87cb0fa2) (w 0xdc02080510ede 0xdc0218065003a 0xd8a021c065003a 0x1264191806f0a3e)))) (q (q (q (w 0x72c0e38b070aa2 0x194028873d0f9e 0x10e0218037003a 0xda2028c40b07f9) (w 0xe9428a405f853a 0xcd4059406f8742 0xb9417e407986ca 0x2965038364811b)) (q (w 0x332059c7ab1205 0x3361a08961032a 0x74020819d0f4d 0x2fe05f82ec819f) (w 0x2fa088c1cb1461 0x12a421a411583be 0x1360e2804c823f 0xdaa03cc0790149))) (q (q (w 0x1efc10840a590fe 0x4e611b868c826f 0x12e20a1c1a10f19 0x13340f082f10276) (w 0x53e04d80408277 0x3de3e7819d01ed 0x54623785371531 0x5660ae8a810021)) (q (w 0xbc20aec2e50aa5 0xd820b0c2ef081a 0xcbc01d4163897e 0x172201dc42106c6) (w 0x17fc2d8857d0572 0x1504579834302da 0x1dbc3e680cf01ee 0xe400e8041033a)))))) (q (q (q (q (q (w 0xf8a0b5c03701ee 0x3345364171838e 0x1bbc04d87bb0d9a 0xbc415e876f01d6) (w 0x3dc06782ed017e 0x5ac020819d0fa2 0x3dc1628038819b 0x3340f4871b1586)) (q (w 0x74020819d0a1e 0xb8c02989ee8073 0x2407b8065003a 0x5ce01b8039001e) (w 0x240b5817103d9 0x5c607b80bf0072 0x5c40ec829d0075 0xee0b980f7017e))) (q (q (w 0xec0b5808d14a5 0x5cc07b829d06c6 0x9c410d8352811b 0xda40ca808d113a) (w 0x5ac14e809d06c6 0x23601d81730072 0x65437780b30d99 0xbc403c82bd01d6)) (q (w 0x2ce3b780f705da 0x71c0e280d90ca1 0x1f4405981ed1226 0xec0468041033a) (w 0xe4004816b02e6 0x7fc17285a68077 0x27dc529891304da 0xd941b480790012)))) (q (q (q (w 0xe407b803b02da 0x7600e80cc8077 0x2a3c04881630bb1 0x74c07b87f90d16) (w 0x1040ce87cd019e 0x5ac01d801d03ca 0x26c42183e480f3 0x1bba046c16d0dde)) (q (w 0xd9453e80eb016a 0x78406b86cd011a 0x27dc01c800f0012 0x1040ce876f00f2) (w 0x740e9803b03ca 0x33c046886d019e 0x35c366876f03a6 0x3c00481e100f2))) (q (q (w 0x1040ce89f70072 0x5ac01d801d03ca 0x194221815c811b 0x219c26b82bd05de) (w 0x5b404d83e50b5a 0x9ec1b183690dde 0x1dbc3e880cf011a 0x78403c80d70d9a)) (q (w 0x27dc01c800f0012 0x794020819d01ee 0xdc0b5803b003a 0x3f40e040098086) (w 0x5bc356401d81fe 0x40c0a240378402 0xee2ca86328073 0x117a021c65508d5))))) (q (q (q (q (w 0x4c43b540658326 0x1be203cc6eb0f4a 0x3ec358408d8c46 0x55c30540b3800e) (w 0x19243c840b582da 0x15b446c8362819b 0x1edc08b87a6819f 0xa640ed40d78dde)) (q (w 0x3de406861481b3 0x155207fcafb0ddd 0x1ec2081c1dd0882 0x17208bc6f90136) (w 0x13b2063c0c71616 0x161a0a2c4e7023e 0xaea079c0f31042 0xea40fc415d8452))) (q (q (w 0xa4c14c8a2882c7 0x5be00486e282d7 0x5c604f8045074d 0x1b120b9c06907a9) (w 0x2b7c3b6812915d2 0x5f61ea84ea82f3 0x61e364831b0f01 0x636044809b0ce1)) (q (w 0xada0cec1e1017d 0x12420d0c24d0172 0xd741ad849302c6 0x200c2d285ef0c52) (w 0x23da0b1c31b0b5a 0x1b9a0e0c3b507e2 0x108c2df416f82de 0x2184234802100ae)))) (q (q (q (w 0x223c30f8a3f07f2 0x4f401d40218796 0x15e0f480be8077 0x159a09ec8ab136d) (w 0x7dc13241c38506 0x28020e2c2850a36 0xff20ebc25b094a 0x766044826d13f6)) (q (w 0xa520edc60f1419 0x13ec0e0894b04d2 0x78e353860483bf 0x12ea0f6c4c51611) (w 0x89a0f8c20703fe 0x2fc3c841e783ce 0x1e420fac00903ca 0xcc4f2815d0d82))) (q (q (w 0x7943c4863305e2 0x227c5998009158a 0xce0fa846103ca 0x9416286ff05e1) (w 0x1e2423080330452 0x2b140fa81e50012 0xce0048735149a 0x2439a826b1499)) (q (w 0x794222868683eb 0x1cd401981d10e12 0x5dc23d41f78012 0xbc40fb879082ef) (w 0x7240fa8277004a 0x2439a81e50f12 0x29c41a488be83eb 0xc141848aa905e2))))))) (q (q (q (q (q (q (w 0x7943c481f50432 0x2439a803303a2 0x7d60048735158a 0x1e0434181db00a1) (w 0x212407e870d013a 0x1c241c98847097e 0x22401981d1006a 0x7d4139827b113e)) (q (w 0x279c004873503ca 0x24f2019c0090e6a 0x11d443e4035863a 0x23c3a9405188e6) (w 0x86408840fd8cfe 0x76e25584968223 0x8c20fac44103e1 0x1cca0fbc8ab136e))) (q (q (w 0xcc3c541f9936e 0x16740b542018e16 0x1c720b5c2930532 0x11ea102c2990526) (w 0x1f22104c40910be 0xf2c0a8420b83ca 0x841d28a3c82a3 0x13c43148631111e)) (q (w 0x1d843af87650926 0x1c0c3ab87530eaa 0x141417342118ea2 0x73e0e7856d0ad6) (w 0x86e2aa84451521 0x1bd210fc4670ec5 0x55a113c6d312f2 0x2c9a09fc15b027e)))) (q (q (q (w 0x101c32b4157838e 0x1d7c47686e282b7 0x112c24886290c3e 0x7d452f42298ea6) (w 0x8340f781430e9e 0x140c27580410e0a 0x1d843a982290c8a 0x7ec3aa875d1296)) (q (w 0x18d42fb8875090e 0xfa43ab81830922 0x116c4db86a307e6 0x1d6c400844b08e2) (w 0x1c120a1c7630d86 0x271c22081dd0222 0x187c4b487548223 0x286c4c986290a5e))) (q (q (w 0x4443b2832b08fa 0x50c361844b0eba 0x1d5c371845b006e 0x4443ae40378ec6) (w 0x17a408f89ca8223 0x47e19a8723138e 0x66652284e10331 0x25cc0cc8aad0e09)) (q (w 0x1d3c08f875d01a2 0x1d8c22d8143006e 0x9ec0e08760806f 0xcd43a788e9102a) (w 0x124431a85f7062a 0x15b427f82288333 0x1d5423c875d0332 0xdc02081430896))))) (q (q (q (q (w 0x1d5c0c1875b136e 0x50e361845b0d46 0x1043718a7512f1 0x286c31a85b50eaa) (w 0x1d5c0c181430eca 0x1b0c225845b0d46 0x1d5201bc763006e 0x1c20a1c6c308f2)) (q (w 0xd6c37181270072 0x18d42fb85b50b52 0x116c35181430922 0xc6c22581890ec6) (w 0x1d5c01b874d0d86 0x1d6c4db87628073 0x36e1c280da80e3 0x20dc0e0829f08cd))) (q (q (w 0x1d542718752824f 0x1d7c0e881270ec2 0x1d5c0c180370e9a 0x1d8c3ad89b70d86) (w 0xe63ae80390e9e 0x187c18189350675 0x124431a86290b02 0x4ac21e84790a6a)) (q (w 0x1d3422584ff0eaa 0x1b0c3ab8183006e 0xe43ad8763136e 0x19a422b87548073) (w 0x18a431585810c3e 0xe43b28a1b0c6a 0x1d34361844b0306 0x1a8a01bc757006e)))) (q (q (q (w 0x25b201bc0370bba 0x12042b689c707ee 0xe619f89b708a6 0xf1c40a8ab30081) (w 0x14bc2f889250ec2 0xccc2a1855f0e9e 0x1d8c3ae8477062a 0x18ac33486350bee)) (q (w 0x5ec37141278efa 0x1d5a095c6a30eae 0x1d3a0a1c6e302ea 0x50c361864d122a) (w 0x50c361417582da 0x5452282b08287 0xd443824015886e 0x50c0b68b0b08be))) (q (q (w 0x50c326874e8287 0x88a095c12b000e 0x1cba0bdc4cf082a 0x141c0e6817b08fe) (w 0x31e063856482f7 0x5d6305800902e9 0x87a0c1c3511451 0x6260e887610aae)) (q (w 0x8fc0fe82d50b31 0x24a441288150386 0x15f431a85f7080e 0x1d820ccc7830c5e) (w 0x23fc20084070a9a 0x1d4c3718a750262 0x1d543b1812b0896 0x120439887570e9a)))))) (q (q (q (q (q (w 0x73603880370eca 0x18bc3a7857d019d 0x1d6420387830332 0x1d9417d812b0e06) (w 0xe2c5b787610ea6 0x1d5c398875b070a 0x73419f844b0282 0x1c43b280370902)) (q (w 0x223c2e283fc819f 0x18d4314809110ea 0x100420984950cfe 0x13ec3a9827b1296) (w 0x1d845a681890382 0x1c43ab812b0896 0x1d743b180cf0e62 0x74c53a82648313))) (q (q (w 0x9ec2b384bf0976 0x18d443a84070e62 0x172a0ccc12b0f06 0x13340e1874f12de) (w 0x736095844b097e 0x3444b7819506cd 0x74c13282830e9e 0x1cc40cc8a750976)) (q (w 0x4ac3c1863510ea 0xdc20d81cd0882 0x1d7406785570e62 0x1d5c20385130ec6) (w 0x12ea068c44b0312 0x2e61dc80b91072 0x12ec35088390181 0x2e404485830726)))) (q (q (q (w 0x29d414180228173 0x2e40ca874f0dc6 0x1c0c3ac807f039a 0x18d420383850ea2) (w 0x2e6225812b0f06 0x15403a858b0389 0x2c421683b109e6 0xa142448091015e)) (q (w 0x34405c867f0672 0x21d42cb888f0afa 0x1e0c31a86290c5e 0x504095844b080e) (w 0x1c41eb8757006e 0x1d8c22d80cf0e62 0x1563a9875d0312 0x1d7a048c481023d))) (q (q (w 0x524057c1251202 0x1d943a98755093a 0x654199867f0122 0x79c0d640918eae) (w 0x2d3205cca491202 0x74425a84bf063e 0x10e42be80b90ebe 0x1df43ae81270c5e)) (q (w 0x2e63aa87530256 0x2e43b284810221 0x1d5c01b844b0882 0x70205cc05500e2) (w 0x2e40cf40c18542 0xdc22580db0122 0x1774371805500e2 0x52409380ae8123))))) (q (q (q (q (w 0x1d4c3aa867f093a 0x116c01c80b90eca 0xdc3ad812b0896 0x24437180550eae) (w 0x1c42ee80da806f 0x234417f4037806e 0x11bc0ad853500de 0x18a430f86350b02)) (q (w 0xe63c1862f0afa 0x15b427583150601 0xf1c1e5875f09fe 0x11dc02887650072) (w 0x1d343a8875908e2 0x4ac3c186350b02 0xc0c11a82148073 0x12dc430853505fe))) (q (q (w 0x15bc2bb85cd0072 0x18a407685810c3e 0x101c3c188130c6a 0x26404a80c10ec2) (w 0x1d44381875301fa 0x1a8c3ae81310256 0x1b8c01b874d08b6 0x112c3ab807104b2)) (q (w 0x30c467403980aa 0x1004314877d0eca 0xe441688ff1006 0x4ac22581310eba) (w 0x1d3437180710eae 0xde3b18755006e 0x15b2019c70b0065 0x2fc0e4403982e6)))) (q (q (q (w 0x154202ac2b303fe 0x62a038cae70e7a 0x27dc1c8409193ee 0x4e4fb8012815f) (w 0x32008c9f70021 0x27dc295400d93ee 0x3064fb88008173 0x288a061c9f708fd)) (q (w 0x27dc55440cf93ee 0x36e4fb88de81a3 0x2b1a088c9f7157d 0x27dc59b411f93ee) (w 0x4de4fb8136824f 0x2db20a0c9f715b1 0x27dc20e414993ee 0x5ce4fb864282b7))) (q (q (w 0x25020c4c9f70e41 0x27dc55e418b93ee 0x46e4fb811a832b 0xcda0ccc9f70e39) (w 0x27dc012419f93ee 0x6b64fb825a804b 0x8120e2c9f703ad 0x27dc0fc41cd93ee)) (q (w 0x564fb801483af 0x60a07bc9f701ed 0x1960c980651616 0x220c3bf890b1029) (w 0x139410682130ed2 0x23d40b387a3024a 0x203c320857f0bde 0xdcc1b785d30bae)))))))) (q (q (q (q (q (q (w 0x3ac17887508307 0x242c402419383a6 0x64e441877f0326 0xdc41b7846f0f2d) (w 0x4940b385ad1126 0x20cc3b482650326 0x64e0c18263041a 0x18fc32780050a2d)) (q (w 0x64c3d184f111ea 0xdcc1b7818304ca 0x161bc837506ee 0x60e1b8836f0de5) (w 0x13520c9c4fd1641 0x2c4c3d141dd8636 0x9ec14181830f3e 0x18443d086c71126))) (q (q (w 0xdb43eb809b0c2e 0x243bf86e906de 0x1e5c3a8879b0f32 0xdb402d41838f2a) (w 0x1dfc374818106de 0x1e543cc87510012 0x1202dc18301d6 0x1dfc37481810506)) (q (w 0x163cc87510012 0x13bc0e98b1b0769 0x19043cf84df1402 0x184400287a110ea) (w 0x1e543eb809b0c2e 0xdb402d879d03a2 0x163cd86e906de 0x193c27285230a35)))) (q (q (q (w 0x101c308888f0c82 0x28043cf87950ffe 0xdcc1b7836d0f42 0x211c25f81e50f32) (w 0x1cdc3a884db03a2 0x1a1202dc79b000a 0x60e044879f1246 0x1e541ff87ff011e)) (q (w 0x1e641b7836d0c2e 0x1cdc3a881e50dd2 0x60a0f3c79b000a 0xfe41ff87ff0812) (w 0x146a0c1c36f06da 0xb443cf822d080e 0x248c1ae831906be 0x1da4230827b004a))) (q (q (w 0x227c32382770d0a 0xdd43878089011e 0x1e743bf86e90302 0x193c0f385f700b6) (w 0x1e6c0f28183111e 0x243cc80050e6e 0x3ac4f3405b8ea2 0x1ba40c0805b02d2)) (q (w 0x1d443cc80090efe 0x16d43cd80050e6e 0x29b2002c79503ce 0x18c0c8405b8d0e) (w 0x8043a7406380d6 0x254097816680d7 0x140768ab48307 0x63445d81cc83cf))))) (q (q (q (q (w 0x202c0b341ef8112 0x7e62e0877883eb 0x1d1c2ba83271081 0xbdc17a80ef0ade) (w 0x4440d441fb800a 0xbc2088c22b0442 0x14b411581110f26 0x1df442885588223)) (q (w 0x2a3439c41a988ee 0x23dc26282ad038a 0x230c05341fd818a 0x80c05f40a79492) (w 0x1fa43ae855503ff 0x15b418782490076 0x11dc3f5833f0622 0x50201dc7bd08e2))) (q (q (w 0x1040f78b5b16c2 0x18a20f7c0890136 0xec20186970042 0x1c7c2258605089e) (w 0x8600287bd0fa6 0x284420085270fcd 0x1acc2bc8021141e 0x1f9400380170796)) (q (w 0x28bc1ee82190356 0x36c0b980250b46 0x1ef424c871f0faa 0x8600289db0f92) (w 0x120419f807b0b65 0x155454f813d08a6 0x2fc29686010406 0xee4ed80b3022a)))) (q (q (q (w 0x36c0108219029d 0x1b4c4ed803b0faa 0x4a4097812d0eea 0x1ef43e485690262) (w 0x1fa43ae80090dea 0x66c1f64021824a 0x180c05480730616 0x140c1e383d1141e)) (q (w 0x2a4441c8831035a 0x112c220815f0976 0x243e687b1011a 0x17040208117000e) (w 0xfac24c83850ec2 0x140c1e886028077 0x24b42598195139e 0xfac24c803b0892))) (q (q (w 0x12cc499403b8ec2 0x1b2039c00f139e 0xbcc2a780af0a7e 0x126425984ad0732) (w 0x7dc0ad407b827a 0x180c03d80bb1186 0xec09e844900e6 0x1d8201dc7610222)) (q (w 0x23ba02bc7e700ae 0x10c12385ad0a5e 0x1fd4092878702ce 0xc4c03681aa80e7) (w 0x1ce3fa847700e6 0x269c189802b023d 0x24b4399814880f7 0xec22587930056)))))) (q (q (q (q (q (w 0x10c314841f0922 0x1e1c0b388271006 0x444039807b024a 0x45c3e087cd0ec2) (w 0xae02086f900ae 0xee3d88a3f0fd9 0x10e41380cb0921 0xe0a02bc0050af1)) (q (w 0x142fe4073800a 0x236002887c80f7 0x15ba054c0050b6d 0x143a440b3800a) (w 0x32e0028b1c8177 0x51a088c0050781 0x140114115800a 0x45e00286048047))) (q (q (w 0x58a0a3c0050c35 0x140284149800a 0x1600281e280a3 0x822019c0090065) (w 0x11d408b414f82fe 0x1b020adc8110926 0x254208415f83ca 0x2a405986190116)) (q (w 0x22e239847500a2 0x47204fc09f0c41 0x334095845b01f6 0xca409180e502da) (w 0x1dcc03b857082c7 0xca4091816d017a 0x51204fc565013e 0x194c0954123894a)))) (q (q (q (w 0x11c42b68030828b 0x1024306861c82ff 0x1ac40cc41958dd6 0x226c0ec84470436) (w 0x1bd437d800900aa 0x18740f584bf0dc6 0x9ec37786eb0df2 0x2a4202ac629111e)) (q (w 0x25942628a9f0886 0x1bd437d87170333 0x137202ac0550dc6 0x1b8c4b2855303b6) (w 0x19dc15082ad0df6 0x124c22584090c3a 0x1bbc37580550922 0x13140c28a9e80ab))) (q (q (w 0x97402c41ab8396 0xe9409c83fd147a 0x192c2e1867306f6 0x1a6c17b857b0aea) (w 0x1bc412c801f000e 0x14641ae82d50dba 0x1664f38040803f 0x12fc2aa8443003e)) (q (w 0x1bec0d586f903d6 0x8cc37586ed0dea 0x223c31a88750bee 0x124c317857d0c52) (w 0x7e00486e70dde 0x1bd400f835f0065 0x124c31a85f70dc6 0x9ec3778055032a))))) (w 0x92c127817e80ab 0xd2c3b88a288273 0x195867e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16617317561419300461217300369379508230),(3,1425561),(4,1581239),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,7121285473553605664913),(14,100616925012106),(15,453138343814708742196935524382),(16,15435685915),(17,8782530966035846037480816169443342),(18,98967926169768),(20,128450951049373550557331463),(21,5050914273561038058485130323304480),(22,100611824025647),(23,7017961338679986557122570189225990),(24,16912195614),(25,15503646784),(26,114857140314784724117102651),(27,1777846),(28,1139540461721452687),(29,100954161428880808236154894),(32,1425454),(33,106394327265887860229415000),(37,85771571437601),(38,53199119357152700186869899),(40,14315123814493904920648),(41,16712106135),(42,97312953335838),(43,1841990940500246534),(44,127005875159086),(45,1121515066954801318),(46,10470162465),(47,106114617442449),(48,792357796324581029849627746336),(49,56825823015510043947835531),(50,869290945887281182),(51,16711835794),(53,1572928),(54,9298280512273448853643),(55,1657386792527667271),(56,9187523479489962377312),(57,1805998431794724936),(60,12482887707),(61,1824012830304206920),(65,1139539910891774109),(66,810742502202146832),(67,1072082975572320985181528924174),(69,1248977860183259209626200691690060969461014534),(70,1747451636638908488),(72,869298643206905995),(79,62871226962414773035868193),(80,131957033410763),(82,1139540462124204220),(83,1058470169796853935),(84,1769969634775760968),(87,14228750536),(89,1751918947952836614),(90,8117432186925086769185),(91,7084342435913606955041),(92,76473745650166570851860680),(93,14942272545964605792262),(95,136901748514982),(96,14832836817),(97,139103053611165),(98,1121528813870252205),(99,12147884065),(100,127242468005662085500534803),(101,14942074387581001416719),(102,16644571169),(103,810744701695393960),(104,842273747646120104),(105,14161469587),(107,8633508616042910531598),(108,96218610016391),(109,6899906535768945041562),(115,127008760971415),(116,104576031436796394391986205),(120,98967590600794),(121,824258249356419210),(123,7526992244335807979656),(126,100065222057999),(127,6442835983),(129,1121523866067656873),(131,124806851911818),(136,37480722275694266527842348),(137,1134986277444886544),(138,63140865388219903370051416335550390344),(139,15052993577442018426905),(141,4482848325663525781442146834940040),(143,1040434330542112918),(144,12886147105),(145,1058456975187476648),(147,6899906541266771706006),(149,1490977),(153,9335174030107950293146),(154,56826413324833400558870668),(155,9335137998013805789329),(156,97318389653534),(157,1121523315976364201),(158,16711885004),(159,66497856892333821558620298),(160,98967590625448),(161,869294795385937953),(162,6567829114194775588897),(163,3689749681293335527448),(164,47688082829932397421023843468236267546),(165,138544975421470),(166,1080962878159519856),(167,3579082724898160951313),(168,896373164474025087224644976666),(171,1139547611030405301),(172,129204697268392),(173,67797767440828522571952844365665394713),(174,594282250333222840224126910603),(175,9187564043223428407471),(176,9298280541413661139094),(177,117110874054689),(181,58035080966602086868066337),(183,524318),(184,435807790716356108556700885127),(185,842272097640358027),(186,16979820577),(187,10551893411576533925905),(188,102265050619931),(189,9335174030107010637969),(190,1062978719508152458),(191,129754989305886),(193,10551947481160811274251),(194,139104395567134),(195,864776895597092923),(196,8892389088408227872910),(197,132505379938449),(198,792726998207422479),(199,594245071879327059109264850984),(200,56825306493165181198278796),(201,1085496716369977517),(202,76471531784141207642546206),(203,846779546565230748),(204,1135044011470151863),(206,1121523313359118505),(207,6973711529761297465501),(208,4868293345967713892567445568340104),(209,10994736881380184383498),(210,23757406307),(211,91819019944070),(212,37783211994024354503131168),(214,98967590600871),(223,14905419600110310195234),(224,1121528813870227632),(225,279805884528870633537433624608),(226,9187564043223227007144),(228,127006076756137),(230,810745251450986638),(231,9335137989766931775669),(232,1917155),(234,161631296618535),(235,139104932692149),(238,11584848044704326213661),(239,75264524660127113913163943),(243,15089589791725851959306),(245,34155991763780352463994912),(246,76171514199766513923522731),(247,463044889690501092694963773455),(248,127006882013353),(249,9187564045425672847533),(250,19647110820264355939172366),(252,1080964527627829306),(253,74834821817379103762760423012012998180434197723856906),(254,76473745654668521211822225),(255,1121524412870746281),(261,100617059360864),(263,1059696320886729280101571313679),(264,76171182126819393128759328),(267,197919140020264),(275,10552573523844172873742),(278,3874140545991747928098),(279,91280762078642418556985386),(340,477896845173195353846318374943),(346,7464753747913861870053116304818190),(357,100617193594910),(358,104576695564622343550132250),(359,102266662445202),(361,7084391982655930638369),(363,309514329630138468605683433504),(364,114859759342597481028821024),(373,9298280541963551113388),(423,8670811988390598295686),(424,106114617516192),(458,1058456975657246874),(459,179225227747334),(462,128108541304966),(469,1657522582549143597),(471,1139543212648267957),(474,1121528814205984944),(477,16711819465),(479,1103484724587069579),(481,100617193595030),(487,12175328513094859710474),(493,94904624852840169098043423),(496,1121528812594897041),(530,1121515066954801321),(531,56524034332005950473420878),(533,3579078221848289452046),(534,12322861933837510909966),(537,702640713217318928),(540,846779546028187787),(556,127005875372078),(579,16913244316),(588,1884387),(589,129757607059595),(590,3579064710499651502097),(603,12765561280206010277919),(608,1085496716772614289),(609,1675407238955171892),(635,224305204486150),(644,1085496718383227025),(654,15906709713),(660,1085494517749383337),(662,12550856851),(664,139101979648157),(674,16443482301),(675,463043377573595008880301309966),(685,6936818045460759527558),(690,12886081569),(696,7084207325725359611937),(701,15089887040847405711394),(702,3481969),(703,3514655),(704,3547451),(712,3350797),(713,3481873),(715,3547409),(716,2515266397298923014271456770277404),(717,3350805),(719,3449113),(720,15791237168294584082458),(721,130304678666394),(725,3023135),(730,3547423),(733,3187043),(734,3187015),(737,3186987),(739,3350823),(743,3350827),(746,3481903),(749,3350833),(751,453113559839192391425502478367),(753,1080913392954646575),(757,3350845),(758,80273610948709),(763,3547457),(764,3318091),(765,131947905630289),(767,10551969999160760197152),(771,240188176272918688670088126495),(773,12886179873),(777,3481935),(782,131947905556510),(783,3383643),(792,34156139369260889183739936),(795,827016490425324027076103684110),(796,842259452384034894),(799,3383659),(809,6752310067930112245898),(813,3416435),(818,1630397080533745738),(819,842269349196906635),(820,3416445),(821,123617277192009961460531234),(825,7464206532773866210142081138360354),(829,96722588789153246367678496),(830,34156139369260888915304480),(835,1121515066753458342),(836,12282405011),(843,12986944727088460570656),(847,810742502202212376),(856,100617059377302),(863,279807093454708262015361998880),(872,96768768565387),(875,1080966172666748955),(898,100067639132328),(905,80273610948686),(907,139104395558942),(908,1360182748199043086),(909,80273610948704),(915,1085495065290580110),(919,1139543211641249949),(921,139104932790453),(924,1139547609687883957),(925,1080949679992332315),(929,100617126535337),(930,1058442131310518414),(933,11806208973589042167833),(958,12987070831177367224352),(961,12987016787981637378080),(1002,126455918198952),(1025,3383583),(1026,19647258394216945615552526),(1028,10551947470165694996502),(1031,3383599),(1039,100617059221639),(1040,100617059246215),(1046,10551947470165694996494),(1052,109962371203209),(1056,19647258394225192422604814),(1058,14508844000472858901004302),(1061,16712007833),(1062,1139543212648317130),(1065,1715924790516776992),(1067,3514721),(1069,122105197422654854925770786),(1072,12765628834750780792858),(1073,2892123),(1075,3416379),(1080,1040432131049119914),(1082,3547439),(1088,103366643826827),(1092,1058448728581857446),(1095,3383631),(1097,3416411),(1100,24181431293125797785845774),(1101,1044962120432017583),(1103,1040432130981970062),(1105,85768349671451),(1125,136905372803102),(1126,103915594293390),(1145,1085463728873414798),(1147,1121528813870252208),(1151,29319698112917294823981070),(1158,13577312604388730871887),(1159,1085494518957400233),(1167,1585381974309830688),(1170,29319845736440270149992480),(1172,111225344855148633803726895),(1174,136904701575337),(1176,1121530463808970968),(1190,10551893412126692425745),(1202,136905372786904),(1208,29319845722916825407553565),(1211,103366643761299),(1212,10551947455322220896270),(1214,132506655146185),(1216,136904701657289),(1219,1044962120432017577),(1229,1139543212648169673),(1245,1139539913106604205),(1246,11806479192865622130720),(1248,11806479192865622065184),(1249,139104932921525),(1261,842273747780214938),(1263,1139539913106366621),(1265,114912589840528),(1267,127005875363990),(1273,1139544860371943580),(1285,9664061455),(1287,29319698112943136232964110),(1288,34155733468823776722681870),(1298,1058449279075877039),(1299,846779546095444141),(1300,98967590600734),(1310,12322906976431257542726),(1311,12322906976431257542670),(1314,106115422920864),(1317,1058470170803527855),(1318,127005875372207),(1324,130303873360038),(1325,12987016787981905813536),(1331,139101174358189),(1332,96768768655499),(1334,102266863780006),(1342,103916131229846),(1352,1121523862846480534),(1355,136351522848936),(1359,138555177107636),(1361,12282380441),(1378,127005875388591),(1381,100616656707614),(1385,136905372786839),(1387,846779546028318867),(1395,98967590600800),(1397,12323478983612450865166),(1407,23878056036510077672480790),(1445,1121528813870096557),(1446,136904835514480),(1451,1121528812326428817),(1461,846779546565230738)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968179 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1bea0d5c2cb1451 0x4e40ca81ab0e72 0x1bbc37684790d76 0x1b8c02a803108e2) (w 0x112c39986fa8063 0x3440cb405592e2 0xc6c37281c70dc6 0x1aec23c8055062a)) (q (w 0x75a02ac6ef0dda 0x4e61a587390902 0xbc202ac0550df6 0x10920cac4431596) (w 0x1bec0ca855503fe 0x15602a8a290dc6 0x1e0c16a83ad0459 0x17bc314835d06be))) (q (q (w 0x5fc1a686ba832b 0x146452d84ef08f2 0x17cc2fa857d10ae 0x2e20cbc6ef0dda) (w 0x142c05cc1d11302 0x7c0bf84710a02 0x65c1ae835f062a 0x187437186f50df6)) (q (w 0x1bac02a81850df2 0x1bd200fc16f0dde 0x1043718055949a 0x7c0b786f90506) (w 0x61438b401f8062 0xc402a401f803e 0x5fe46582ea82df 0x100429d88530ab1)))) (q (q (q (w 0xed447b893109de 0x5fc1f084530dea 0x10414086770df6 0x1bbc0a5803102de) (w 0x24373801f0dfa 0xa0c02a804082df 0x24373816f0df2 0x220202ac6e30062)) (q (w 0x7a40d3831500da 0x17dc29680bf06ba 0x124c16b86350dca 0x1bf437d80550dda) (w 0xcc377801f0296 0x187200fc6e30dea 0x1bd400f840111ee 0x7e37780310df6))) (q (q (w 0xc605384af1111 0x1560e0813d12c9 0xc42053c2070205 0x742081c2430496) (w 0x4f425d84b503be 0x52e26289650882 0x794073c0e713cd 0x5fe0ae810682df)) (q (w 0x86411280d10ca5 0x1eca0c2c87103ca 0x73a0a5c7ad0296 0x39a0cbc34b0186) (w 0x1eb43a981e503a2 0x1a408389e681cf 0x87452c889f09d6 0x29c0bf406983ca))))) (q (q (q (q (w 0x1a4053ca4d13ce 0x240f280e702de 0x1a63d687b30ea6 0x7940e88009014d) (w 0x7c40ae40a78932 0x29344f38447020e 0x12640f281d10012 0x29b4333801c81cf)) (q (w 0x1a200ec1cb05e2 0x3c0be40698296 0x6b4167850113be 0x84c3d782ef0272) (w 0xbc40e98261041a 0xbdc1af85ef101e 0x1ed442d81bf0392 0x61c18e8319062e))) (q (q (w 0x1ecc3d687110f52 0x1dac3a9802d0012 0x1a402080070d52 0x177c3a941078f4e) (w 0xa0c47b87b08297 0x10040a5815d84f6 0x41c2d0885702b6 0x3ac07681e70196)) (q (w 0x1ecc3d687110f52 0x1dac03c8753005a 0x1e9c3d280070d52 0x1a4020801f0126) (w 0x16e221805a8297 0x1ecc3a9817d85e2 0x132c29880ae82ff 0x154c2aa81ad0a7e)))) (q (q (q (w 0xf3a0d3c4430e66 0x12dc23783db08ea 0x17e406584230582 0x7240bf81a7020e) (w 0x83c0c3831d0f6a 0x16b42bf88671126 0x1c44049814b02ca 0xb400487b30f5a)) (q (w 0x1e943b580790ea6 0x1e9c0348041003e 0x15ec200815a80f3 0x1ea413f827d02ba) (w 0x4e453640cb8e22 0x27040e981870f6a 0x1d2c065826506ba 0x200c2ea85ef0c52))) (q (q (w 0xb403c882d0b62 0x1eb43d987530012 0x1e9c3d2801f0ed6 0x1a400386a90082) (w 0x155c0fd859880f3 0x13c03680ed0466 0x1c4c5b5884501a2 0x14b40e981e903c2)) (q (w 0xc5417a82f7017e 0x1ea400f835d06be 0xbec00386a90e22 0x1a4020802d00f2) (w 0x1543d8404f8f4e 0xb4036c27b0506 0x74c05f40cb8f4e 0x17bc40780d184ca)))))) (q (q (q (q (q (w 0x1a402080cb009e 0xf64002404f80f2 0x1244249846d02ca 0x187c40184790252) (w 0x32e2fa88570bde 0x98431c820d01b5 0x2fc0e981e903c2 0x1b24036880f0082)) (q (w 0x1ea43d285ef0196 0x1e400386a90e22 0x24c04b87a7005a 0x1a4020801f009e) (w 0x7a40f08426805b 0x1b603c80bf0a5a 0x260441c80a50341 0xa9c08180610936))) (q (q (w 0x104026824b049e 0x1a4003819b00f2 0x47c1df8052809b 0x7a40f08713009a) (w 0x2403c80bf0a5a 0x1040278a0b0112 0x1eb4036802d00d2 0x1a1a016c7530f66)) (q (w 0x4b4059404d8886 0x2d5c09c87d4809f 0x14e0fe86d30e5e 0x65c030c1d112f9) (w 0xab42944069875e 0x1cbc034806d952e 0x14e02986d90fd2 0x2b4c5ab8a910389)))) (q (q (q (w 0x1fac3fb84c5018a 0x14c405c405380a6 0x6740e4407993be 0x24c09c814c8127) (w 0x1f9c02187f500f2 0x1a40e240438fe6 0x44c347872f0126 0x10c02986950866)) (q (w 0x12443be847108f2 0xf0c0e240438202 0x13140628ad31522 0x22c017406991ee) (w 0x59c0b2809901da 0x101438f80210117 0x11dc23c8052812f 0x26401740b988e2))) (q (q (w 0x32e0948979018b 0x14c061899b00c1 0x14e03486d90fee 0x1dec299866501b5) (w 0x21843038925024a 0x7443f7890f0796 0x4c44ed877a80c3 0x3140b340ed824a)) (q (w 0x314076806c818b 0x32c36c80610982 0x1a439486950172 0x24035802d003e) (w 0x3bc0f384f680c3 0x7bc01581690c6e 0x4c436b81f913b6 0x60c004806b024a))))) (q (q (q (q (w 0x1fcc392801f005a 0x22e202808a80db 0x22c036c06d0e75 0x25c03087250d26) (w 0x16d4447861f0c7e 0x101402186350c52 0x10e016801f0802 0x276c0f7802b0075)) (q (w 0x49409886d703f2 0x162015c02d003e 0x23fc0b2809b01d6 0x125431a85b50077) (w 0x184015873a80c3 0x7c3f986930fce 0x223c004806b005a 0x2592015c4950c52))) (q (q (w 0x22e034818b08a6 0xe5409184c9130d 0x28fc1c983c70fde 0x1dec0f783fd07f6) (w 0x494016808b01da 0x7b204bc01f0262 0x36c08181330442 0x1a044ed8093038a)) (q (w 0x4c401080970d2a 0x25e016801f024a 0x13140af87270389 0x1faa05cc6950d1e) (w 0x6240bd87e5059a 0xc0c3ba40ed8faa 0x3b417782bd0586 0x18447987e9041a)))) (q (q (q (w 0x3ac02086b10172 0x23fc0b280890136 0x16d4016801f012e 0x187c44786350b02) (w 0x1dd205cc4950c52 0x14d41e38a4b03ba 0x11ac23687e50082 0x89c23c80e90136)) (q (w 0x3b624c80210da6 0x49c15385a30769 0x13145698a910126 0x49409481790db2) (w 0x18a430f80ed00c2 0x125431a85b50b02 0x7c016800900d6 0x278c0c980408207))) (q (q (w 0x26c3488093010a 0x25e40748a91073e 0x1a42628ad30196 0x1a5433c84330cea) (w 0xac05c80ed0206 0x18a42da85810c3e 0x7c02184950c6a 0xae004806b005a)) (q (w 0x10e203812900c1 0x7bc1108a3f0da9 0xc4416180930282 0xc540928179061e) (w 0x1b6433a867b00c2 0x223c31a85f7080e 0x156a042c7830c52 0x276c0b981e9062a))))))) (q (q (q (q (q (q (w 0x1ddc09d84bd0cf6 0x47a05cc1d10fde 0x87405340ed872a 0x13bc02084e709d6) (w 0xeac0d1806f045e 0x182431e85cd072e 0x1dec0f380bb0cf6 0xe4c05c80ed0e0e)) (q (w 0x28fc07580ef078e 0x1ac0b48a1107fa 0x17dc20385130012 0x15f4314888f10ea) (w 0x18d42da81830c5e 0x4c4092802d0f06 0x39c0b7406f803e 0x1040f282770526))) (q (q (w 0x18403780890136 0xb42038513003e 0x24c012818480c3 0x26c4ed83110082) (w 0x494098806f0d02 0x18433d83150d2a 0x1ac00f8043010a 0x1e0c31a85f70012)) (q (w 0x101c00f803b005a 0xb43c186350b6a 0x8340a88302804b 0x1d140c687750fca) (w 0x1f540e688cd144e 0xee04d80410112 0x1ac401d815702c1 0x59404d80eb0082)))) (q (q (q (w 0x1fa4347802111fe 0x160430f863f004a 0x101c31a86290b6a 0x7c01585130f06) (w 0x4140584025805a 0xa0402c402b86be 0x165c0a780eb0056 0x8431a84650bee)) (q (w 0x23c24e8495141e 0xb400f80250812 0x28a012c00900d6 0x79413b8a69103e) (w 0xa0401080eb0082 0x21c4a6817704f6 0x2ac004806b0b6a 0xae00f802d011e))) (q (q (w 0x2c4056828700e9 0xe5c2d8803d0b26 0x11942c885bd129a 0x124c0ad83cd011a) (w 0x18d421683fd0d2e 0x1024047842b0c2e 0xb400f84090056 0x113c226800900d6)) (q (w 0x6c4196402b804a 0x11d408b80050bd6 0x23201dc0ef08ee 0xfec1cb83c90b7a) (w 0x124c314888f07fa 0xd7c1ad82890076 0x20b40b480ef0212 0x11342fb85b50306))))) (q (q (q (q (w 0xee203842b089e 0xa2410b81111219 0x8fc0ca403d8516 0xf41ae851b0a32) (w 0xe5c40180030bde 0x11942de863b02ce 0x124c04680a908ee 0xff41fd8a3f0d2e)) (q (w 0xec30b86350cb2 0xe203844f089a 0x196451e81110a31 0x2024196403b8c2e) (w 0xd741af82f50212 0xee01d85f70b6a 0x4b428d85ab02c9 0x6cc0f38057042e))) (q (q (w 0x18ec1cb803b035e 0x45c05485bd0bd6 0x11dc23c847500a2 0x254203844f089a) (w 0x19ca01dc0030132 0xbd417b85550e52 0x17dc2be835d06be 0x7ac31a862f097e)) (q (w 0x113c225803b0926 0x218c017403b880e 0x3242d7403d8926 0x59421182bf01ba) (w 0x45c00280b30af6 0x8401e847500a2 0xa2413b81e50e3e 0x10401d827b0516)))) (q (q (q (w 0x22404d80950132 0xe22784070006 0x1f9c3f5884d0fc9 0xaf4064403b8932) (w 0x9ec1af810b158a 0xf1c01d81e504ee 0x184c2f7846f147a 0x16bc2d888031126)) (q (w 0x2cc0b284230b5a 0x26c04a8041000a 0x14423a84770112 0x13a002c899089e) (w 0x16f41cb8005025e 0x14e2002c44f00a2 0xbd456284c3057a 0xf613281f50082))) (q (q (w 0x99c42d874b0345 0x9ec526804104fa 0x11940d2803b007a 0x28fc01383c708c6) (w 0x184c2f783fd07f6 0x16c4401865b0baa 0x26407781690b5a 0x1ac00180050002)) (q (w 0x11dc00f802d0012 0x1442e185bb00f6 0x113c23a80730cba 0x712000c025089a) (w 0x1ca4049817b0e66 0x1c9433c86bd0e3e 0x11dc23c80010e5a 0x94001802b0896)))))) (q (q (q (q (q (w 0x7c016800900d6 0x7c03686928003 0x18a444786350b6a 0x25c4b286d8800b) (w 0x112c06280cb000a 0x94001802b089e 0x7c016800900d6 0x187c44786350b6a)) (q (w 0x1600084930c52 0x1439289650e51 0x1ac01280030896 0x1600f802d0012) (w 0x1438f80210189 0x18d431485b50c3e 0xb400f80010926 0x592000c025089e))) (q (q (w 0xea002c18303ce 0x11b429783c7022a 0x224c334846b10c2 0x8601080050b5a) (w 0x13ac344834f0ef5 0x14c27c81370292 0x1a434a87ef0fee 0x1de2013c00900d6)) (q (w 0x13ac10682210606 0x24b439981590a02 0x9c3f987ed0fea 0x14bc29a83c7022a) (w 0x11ac430846d002e 0x219c4498669005e 0xac22580050b5a 0x100c08b80210802)))) (q (q (q (w 0x1ac00180010916 0x94226844f0012 0xa3a002c01f005a 0xbd40d1835f04ce) (w 0x1a5200bc1b9036a 0x29340fc84c50542 0x8f42af40279136 0xb6433581bf100a)) (q (w 0x16b433488030bde 0xfc087402f82d2 0xb6406f802f05ee 0x167c2d686690b36) (w 0x5a440185ef0b5e 0xffc1e58016805f 0xb6c087801b0032 0xd7c1ad8239065a))) (q (q (w 0x9ec42d8458802f 0x9c1c980288033 0x8d4131804103aa 0x4340df801906ba) (w 0xbc00b82f505ee 0x167c2ea86130bde 0x5a42d785b11006 0x4a40f380570132)) (q (w 0x14098812f025a 0x1ac001802b0042 0x1ec245801f0012 0x173c2e3844f089a) (w 0x100c08b85eb0bb6 0x16012802d0002 0x1c9438f80690e51 0xc0008401000a))))) (q (q (q (q (w 0x7c004806b004a 0x25943b04001805a 0x844512874c8007 0xd7c13d8557137a) (w 0x2baa002c35b062a 0x1c1412289bb031a 0x5e1dd8733014a 0x1d942ae83590009)) (q (w 0x9ec1418041002e 0x147420b851b07de 0x14ec25f84cd0142 0x19a42a985550776) (w 0x18ac2fb888f0afa 0x124c31a86290c5e 0x144c01b87630eba 0x24b43824005880e))) (q (q (w 0x1d94361873300f2 0x14238847708f2 0xc289802d003e 0x43ae8763006e) (w 0xd4018874c800b 0x9ec14186690082 0x124c0f582110c56 0x1d8c3ae876508ee)) (q (w 0x12fc2038513006e 0x9ec04080bc802f 0x10ac0f5808901fa 0x14c4361819b08f2) (w 0x1ccc29f8705015e 0x12fc26584cd002e 0x101c00285530aaa 0xb400f83570006)))) (q (q (q (w 0xdc3b1875d0202 0x26c21540038002 0x299c29880410d86 0x1ccc29f8705015e) (w 0xc542ae40058aa6 0x18ac13d866906c6 0x1d9423b849303d6 0x12fc2658407000a)) (q (w 0x154c2aa87610a76 0x1601b892d12ca 0x1d743b1800300d6 0x6016801f0002) (w 0x24a4226844f0221 0x18d432c87830926 0x101c04d82830046 0x13ac12580388007))) (q (q (w 0x10410e8871113e 0x155c26d85010006 0x79400e40038466 0x185c32c82b48033) (w 0x10404d82830046 0x7c00181d10032 0x1d543de80330e2a 0xe01684070002)) (q (w 0x12fc4f381c30081 0x1ccc4e1844b0886 0xb4203800301e2 0x1ef43aa80930066) (w 0x2592001c0010f86 0x2d2c283856d0182 0x2b4c2628a9101e2 0x24c00187c100d2)))))))) (q (q (q (q (q (q (w 0x43aa87bd0f86 0xc54f87c28007 0x146a00dc1cb0002 0x17ec14180230cb2) (w 0x6c25f84c50f82 0xb400f80410136 0x1ef401987c30e2a 0x1ef400c80010eaa)) (q (w 0x16a00cc0010eaa 0x6e0f289e7017e 0x210200ec04d05e1 0x131418e87c10506) (w 0x8608f8a910eda 0x3ac56985e315fd 0xcc00e81d30042 0xb400d80410136))) (q (q (w 0x24c078401d803e 0xc3e28019003a 0x43aa87bd0f86 0x4400685ec8003) (w 0x63a001c0930026 0x6a435f844b12ca 0x29f44f9401188ee 0x4e42a0844308a6)) (q (w 0x10400887e10e66 0x1284251802d0036 0x6f40db81bb06fe 0x1f743dc838106fa) (w 0x43ac87d30066 0x1a4200842a8023 0x19f4298818f0d9e 0xb400f844b027a)))) (q (q (q (w 0x6ec1bf84a1093e 0xe041be81bd036e 0x1f7400880030f72 0x6600087590fa6) (w 0x2bc21585310d9d 0x1f64265853f080e 0x644b285550aa6 0x7c00d80410136)) (q (w 0x4400187b9005a 0x43ac87d30fba 0x215c48f80688007 0x1564318866d031e) (w 0x1f7400187e108ee 0xe043ac87b90fa6 0x6ec0db81bd06fa 0x128c24f84a106fe))) (q (q (w 0x1a000c02d0002 0x8c31a40038036 0x66435a828314b6 0x1aac019855708ee) (w 0x4001869d0d5e 0xb400d80410136 0x11c403c4011803e 0x18d409c84930d3e)) (q (w 0xa0c21580230d32 0x1abc3558513080e 0xb404d80010d3a 0x2d2c0d64019803e) (w 0x14841788a91014a 0x2b4c26280550776 0x24c00c86b500d2 0x6c02080110d72))))) (q (q (q (q (w 0x4600080030066 0xe7422480d300cd 0x3ec410884b08b6 0x400886b3000e) (w 0x1c4f387e90023 0x400886b701f6 0x1c144ef875e8023 0x1b0c1d18733147a)) (q (w 0x11dc23c81470eca 0x125434b84710852 0x200c30986290926 0x1e200cc7590b62) (w 0x1ccc382801d8e5e 0x11dc23c87650d86 0x1d74496875508e2 0x1d7a010c763006e))) (q (q (w 0x3a404480fd0e8a 0x20c3a640238856 0x260406281d10262 0x1b0c00e80c3073e) (w 0x1c39987050046 0x24b400c87590e06 0x1d8c3aa80370eba 0x84249862b1126)) (q (w 0x7c01680010d46 0x5c3a740198022 0x642aa8005169a 0x1d743b18755006e) (w 0x1600f802d0022 0x1d8c3b088f70eb9 0x435180070542 0x1d8420084090cfe)))) (q (q (q (w 0x440168005080e 0x1f2400d87ce8003 0x460008757000b 0x1d5c13281d302f9) (w 0x17fc2d885d501fe 0x1dbc00880410f9e 0x35a00bc001005a 0x100404980710a12)) (q (w 0x1f343458069098a 0x1f3c00b82830502 0x4402080ff0f92 0x4c43ab80090f0a) (w 0x43db801f0ede 0x7cc20080d68023 0x10414187cd00d2 0x44049818515ce))) (q (q (w 0x1f243e780090f0a 0xa0c02040178002 0x71c02a81850f9a 0x443e787c9002e) (w 0x5e00080090f0a 0x1f34345808b0f91 0x243c282830502 0x289c57340198002)) (q (w 0x640208743033e 0x400f88a313b6 0x5e0088017024a 0x66573821901b5) (w 0x5e00080170f9d 0x7440f4839b0979 0x36c0b982210e36 0x1f3c3e4809315ce)))))) (q (q (q (q (q (w 0x243c285470592 0x400f88a313b6 0x6200dc011024a 0x276c00d80410e86) (w 0x4400f81251146 0x1c6200cc0170002 0x1f2405f8a4d03a6 0x59c2d885d50f9e)) (q (w 0x4400f80170032 0x82c13b40178002 0x5c044809b0082 0x1d5c000802d003e) (w 0x175406840178002 0x6c0b385b10f9e 0x7c02080ff0eae 0x5c13d80110002))) (q (q (w 0x43ab8001000a 0x484004812a8003 0x1d5c00187ce800b 0xe00080050f92) (w 0x4614982910ac9 0x291416382d3061d 0x3da005c00b02da 0x11c070813500fe)) (q (w 0xd940a0860b0aca 0x5b44bb8ad70016 0x2e00380030002 0x5ac06c81710019) (w 0x5b430585650ae2 0x5b41b2800d800e 0x3e40228118802f 0x2914305857101c6)))) (q (q (q (w 0x40b68017018e 0x172005c00b0006 0x2c21c860b002a 0x2e003800102da) (w 0x4402582a900c9 0x5b41a88367053a 0x5607986e28023 0x1c008856502d6)) (q (w 0x1bd200bc0030002 0x27413c86e303ca 0x5ac071801700c6 0x1c00885650c16) (w 0x1aa00bc0010006 0x4400b80198302 0x5e0008003000e 0xc00380110031))) (q (q (w 0x5400340198002 0x11c07b40158032 0x5b403e807f019e 0x3400b85650c16) (w 0xc0038011002a 0x58c24140198002 0x3d408d80490186 0x4fc2b280e1002e)) (q (w 0x340b6800b0032 0x1c008860b002a 0x51200dc0010006 0xfbc12b80bd04de) (w 0x11c009801b07e6 0x64409f811b01aa 0x3407a80e10032 0x1594305816d002a))))) (q (q (q (w 0x2c00180070022 0x2ba005c0170002 0x2d41f7804901ca 0x1b4404f80b702a6) (w 0x2c0078077013a 0x443058565002e 0x1c001800102da 0x15142a980cc8017)) (q (w 0x121a007c0010016 0xd44048401182ea 0x5622d80cc8027 0x5b40088013001e) (w 0x3e00580070002 0x55402380e30281 0x5b436880b704ea 0x182c2b28077013a))) (q (q (w 0xb74551812a8023 0x2334008816b002f 0xc0008565013a 0x3e007800b000e) (w 0x3c009805f00b9 0x2c003800102da 0x1c0048142801f 0x400b800a800f)) (q (w 0x38400a811c8013 0x5b4004800d01ea 0xc003860b001e 0x80050002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h59 h92 h95 h97 h107 h111 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u121 := (R u57 Z2912 57)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have u60 := (R u63 (R u59 (R u57 Z3019 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3029 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3031 57) 59) 63)
  have good : Claims4 f s1968179 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z999 82),Z2011,Z3637⟩,⟨Z289,Z1190,Z2375,Z3902⟩,⟨Z565,(R (R Z1471 u31 31) u61 61),Z2788,Z3982⟩,⟨Z787,(R u34 Z1726 34),Z3339,(R Z4067 u103 103)⟩⟩,⟨⟨(R u1 Z101 1),Z1058,(R u57 Z2070 57),Z3735⟩,⟨(R Z347 u79 79),Z1218,(R u34 (R u18 Z2560 18) 34),Z3922⟩,⟨(R Z616 u92 92),Z1510,Z2901,(R Z4006 u51 51)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),Z3439,(R Z4099 u60 60)⟩⟩,⟨⟨Z150,(R u18 Z1095 18),(R u111 (R u107 Z2201 107) 111),Z3803⟩,⟨Z405,(R u57 Z1254 57),Z2666,Z3943⟩,⟨Z671,Z1538,Z3004,Z4027⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),Z3496,(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1151 u31 31) u55 55),(R Z2275 u112 112),Z3861⟩,⟨Z486,(R u82 Z1323 82),(R (R Z2722 u55 55) u61 61),(R Z3963 u79 79)⟩,⟨(R Z745 u31 31),Z1646,Z3220,(R Z4046 u27 27)⟩,⟨Z952,(R u34 Z1922 34),Z3591,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u82 Z1012 82),Z2020,Z3651⟩,⟨Z300,Z1197,(R (R Z2379 u109 109) u112 112),(R Z3908 u109 109)⟩,⟨Z575,Z1490,Z2795,Z3986⟩,⟨Z793,(R u98 Z1737 98),Z3355,Z4072⟩⟩,⟨⟨Z113,Z1065,(R u34 Z2128 34),Z3758⟩,⟨(R (R Z352 u79 79) u103 103),Z1225,(R u98 (R u82 Z2586 82) 98),(R Z3928 u103 103)⟩,⟨Z622,Z1515,(R (R Z2910 u119 119) u128 128),(R Z4013 u60 60)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),Z3458,(R Z4106 u103 103)⟩⟩,⟨⟨Z185,(R u82 Z1109 82),(R (R u107 Z2220 107) u123 123),Z3816⟩,⟨Z429,Z1273,Z2680,(R Z3949 u103 103)⟩,⟨Z697,Z1542,(R Z3015 u121 121),(R Z4032 u60 60)⟩,⟨(R u82 Z909 82),Z1854,Z3517,(R (R Z4135 u51 51) u112 112)⟩⟩,⟨⟨(R u65 Z233 65),Z1156,(R (R Z2297 u47 47) u61 61),Z3874⟩,⟨(R Z510 u66 66),Z1381,(R (R Z2748 u119 119) u125 125),(R Z3967 u79 79)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z3225 u125 125) u128 128),Z4051⟩,⟨Z963,(R u98 Z1936 98),Z3602,(R (R Z4156 u51 51) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1037,Z2034,Z3682⟩,⟨Z310,Z1210,(R (R Z2458 u47 47) u64 64),Z3913⟩,⟨Z590,(R (R Z1497 u95 95) u125 125),Z2805,(R Z3993 u103 103)⟩,⟨Z814,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3380,(R Z4077 u60 60)⟩⟩,⟨⟨(R u65 Z125 65),Z1072,(R u98 Z2145 98),Z3762⟩,⟨Z378,Z1229,Z2630,Z3933⟩,⟨Z634,Z1528,(R u57 Z2922 57),(R Z4017 u27 27)⟩,⟨(R u18 Z887 18),(R u34 Z1815 34),Z3464,(R Z4110 u103 103)⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1119 82),(R (R Z2247 u43 43) u60 60),Z3827⟩,⟨(R u65 Z446 65),Z1288,Z2691,Z3954⟩,⟨Z709,Z1550,(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z4036 u27 27)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1888,Z3536,(R Z4140 u112 112)⟩⟩,⟨⟨Z244,(R Z1176 u95 95),Z2329,Z3881⟩,⟨(R (R Z536 u27 27) u43 43),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2755,(R Z3973 u79 79)⟩,⟨Z779,(R u34 (R u1 Z1668 1) 34),Z3318,Z4057⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),Z3615,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1051,(R (R Z2059 u103 103) u112 112),Z3690⟩,⟨Z318,Z1214,(R (R Z2538 u97 97) u121 121),Z3918⟩,⟨(R Z612 u92 92),Z1502,(R (R Z2883 u55 55) u64 64),(R Z3999 u112 112)⟩,⟨(R (R Z825 u79 79) u112 112),(R u107 Z1780 107),Z3405,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1087 18),(R u98 Z2157 98),Z3793⟩,⟨Z401,Z1233,(R Z2644 u123 123),Z3939⟩,⟨(R (R Z666 u79 79) u109 109),Z1533,(R (R u57 Z2937 57) u61 61),(R Z4022 u103 103)⟩,⟨(R u18 Z894 18),(R u98 Z1829 98),Z3489,(R Z4125 u109 109)⟩⟩,⟨⟨(R u1 Z206 1),Z1129,(R u107 Z2258 107),Z3832⟩,⟨(R u65 Z452 65),(R u18 Z1303 18),Z2699,(R Z3959 u60 60)⟩,⟨Z722,Z1617,(R (R Z3198 u61 61) u64 64),(R Z4042 u27 27)⟩,⟨Z948,(R u34 Z1906 34),Z3543,Z4145⟩⟩,⟨⟨Z276,(R (R Z1181 u95 95) u119 119),Z2333,Z3898⟩,⟨(R u107 Z547 107),(R (R Z1418 u27 27) u60 60),Z2781,(R Z3977 u79 79)⟩,⟨Z783,(R u34 Z1716 34),Z3327,Z4061⟩,⟨(R u18 Z981 18),(R (R Z1979 u47 47) u55 55),Z3620,(R u18 Z981 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u82 Z1000 82),Z2013,Z3639⟩,⟨(R Z296 u66 66),Z1191,(R (R Z2376 u109 109) u112 112),Z3903⟩,⟨Z568,(R (R Z1473 u31 31) u61 61),Z2789,(R Z3983 u27 27)⟩,⟨Z790,(R u34 (R Z1729 u2 2) 34),Z3341,(R Z4069 u109 109)⟩⟩,⟨⟨(R u1 Z102 1),Z1059,(R u57 Z2083 57),Z3739⟩,⟨(R (R Z348 u79 79) u103 103),Z1222,(R u34 (R u18 Z2561 18) 34),(R Z3923 u27 27)⟩,⟨(R Z617 u92 92),Z1512,(R (R Z2906 u119 119) u128 128),Z4008⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),Z3445,Z4101⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1103 82),(R u111 (R u107 Z2203 107) 111),Z3809⟩,⟨(R u1 Z408 1),Z1262,(R (R Z2671 u51 51) u60 60),(R Z3944 u27 27)⟩,⟨Z679,Z1539,Z3007,(R Z4028 u51 51)⟩,⟨(R u82 Z903 82),(R u98 Z1840 98),Z3498,(R (R Z4131 u60 60) u109 109)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1153 u31 31) u55 55),Z2281,Z3866⟩,⟨Z497,(R u82 Z1331 82),(R (R Z2724 u55 55) u61 61),(R (R Z3964 u27 27) u79 79)⟩,⟨(R Z746 u47 47),(R (R (R Z1654 u92 92) u95 95) u128 128),Z3221,(R (R Z4048 u27 27) u60 60)⟩,⟨Z960,(R u34 Z1923 34),Z3594,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1021 u92 92),Z2021,Z3654⟩,⟨Z302,Z1200,Z2446,(R Z3909 u112 112)⟩,⟨Z581,(R Z1494 u95 95),Z2799,Z3987⟩,⟨Z795,(R u98 Z1739 98),Z3373,(R Z4073 u51 51)⟩⟩,⟨⟨(R u65 Z115 65),Z1069,(R u34 Z2131 34),Z3759⟩,⟨Z353,Z1226,(R u98 (R u82 Z2587 82) 98),(R Z3930 u109 109)⟩,⟨Z628,Z1516,(R Z2911 u128 128),(R Z4014 u60 60)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),Z3460,(R Z4107 u103 103)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1113 82),Z2223,Z3817⟩,⟨(R u65 Z437 65),Z1282,Z2681,(R Z3951 u109 109)⟩,⟨Z698,Z1545,(R Z3016 u121 121),Z4033⟩,⟨(R u82 Z910 82),Z1866,Z3521,(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),Z1158,(R (R Z2299 u47 47) u61 61),Z3875⟩,⟨Z512,(R (R Z1388 u92 92) u95 95),(R (R Z2750 u119 119) u125 125),(R (R Z3969 u79 79) u103 103)⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1658 u92 92) u128 128),(R (R Z3226 u125 125) u128 128),(R Z4053 u103 103)⟩,⟨Z964,(R u98 Z1937 98),Z3604,(R Z4157 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1038,Z2053,Z3684⟩,⟨Z314,Z1211,(R (R Z2459 u47 47) u64 64),Z3914⟩,⟨Z596,(R (R Z1499 u95 95) u125 125),Z2859,(R Z3994 u103 103)⟩,⟨Z815,Z1746,Z3395,Z4078⟩⟩,⟨⟨(R u65 Z126 65),Z1076,(R u98 Z2148 98),Z3763⟩,⟨Z396,Z1230,Z2636,(R Z3934 u51 51)⟩,⟨Z643,Z1529,(R u59 (R u57 Z2926 57) 59),Z4018⟩,⟨(R u18 Z890 18),Z1824,Z3465,(R (R Z4112 u60 60) u103 103)⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1120 82),(R u107 Z2252 107),Z3829⟩,⟨(R u65 Z447 65),(R u18 Z1290 18),Z2693,(R Z3955 u51 51)⟩,⟨Z718,Z1551,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R Z4038 u27 27) u103 103)⟩,⟨Z917,(R (R (R Z1899 u97 97) u103 103) u109 109),Z3538,(R Z4141 u51 51)⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1177 u95 95) u119 119),Z2330,Z3895⟩,⟨Z541,(R (R Z1393 u95 95) u123 123),Z2768,(R Z3974 u79 79)⟩,⟨Z780,(R u34 (R u1 Z1669 1) 34),Z3319,Z4058⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),Z3617,(R Z4163 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1052,(R (R Z2061 u103 103) u112 112),Z3726⟩,⟨Z320,Z1215,(R (R Z2539 u97 97) u121 121),(R Z3919 u79 79)⟩,⟨Z613,Z1503,(R (R Z2884 u55 55) u64 64),(R Z4000 u112 112)⟩,⟨(R (R Z826 u79 79) u112 112),(R u107 Z1792 107),Z3420,(R Z4091 u51 51)⟩⟩,⟨⟨Z141,(R u18 Z1088 18),(R u98 Z2158 98),Z3794⟩,⟨Z402,Z1234,(R (R Z2645 u119 119) u123 123),(R Z3940 u79 79)⟩,⟨(R (R Z667 u79 79) u109 109),Z1534,Z2965,(R Z4024 u109 109)⟩,⟨(R u18 Z896 18),(R u98 Z1836 98),Z3491,(R Z4126 u109 109)⟩⟩,⟨⟨(R u1 Z211 1),Z1132,(R u107 Z2259 107),Z3835⟩,⟨Z459,(R u18 Z1305 18),Z2700,Z3960⟩,⟨Z723,(R (R Z1629 u31 31) u64 64),(R (R Z3199 u61 61) u64 64),(R Z4043 u27 27)⟩,⟨Z949,(R u34 Z1910 34),Z3551,Z4146⟩⟩,⟨⟨Z282,Z1182,Z2339,Z3899⟩,⟨(R u107 Z548 107),Z1447,Z2782,(R (R Z3979 u60 60) u79 79)⟩,⟨Z784,(R u34 Z1719 34),Z3328,(R Z4063 u60 60)⟩,⟨(R u18 Z984 18),(R (R Z1982 u47 47) u55 55),Z3632,(R u18 Z984 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z1008 82),Z2016,Z3641⟩,⟨(R Z298 u66 66),Z1192,(R (R Z2377 u109 109) u112 112),Z3904⟩,⟨Z573,Z1478,Z2793,(R Z3984 u27 27)⟩,⟨Z791,(R u98 Z1735 98),Z3345,(R Z4070 u112 112)⟩⟩,⟨⟨(R u1 Z103 1),Z1063,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3741⟩,⟨(R (R Z350 u79 79) u103 103),Z1223,(R u98 (R u82 Z2577 82) 98),Z3924⟩,⟨Z618,Z1513,(R (R Z2907 u119 119) u128 128),Z4009⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),Z3452,(R (R Z4104 u103 103) u109 109)⟩⟩,⟨⟨Z172,(R u82 Z1107 82),(R u107 Z2205 107),Z3810⟩,⟨(R u1 Z417 1),Z1264,Z2678,Z3945⟩,⟨Z694,Z1540,Z3010,Z4029⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),Z3500,(R Z4132 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1154 u31 31) u55 55),Z2285,Z3868⟩,⟨Z498,(R u82 Z1332 82),(R (R Z2726 u55 55) u61 61),(R Z3965 u79 79)⟩,⟨(R (R Z747 u31 31) u47 47),(R (R (R Z1655 u92 92) u95 95) u128 128),Z3222,(R Z4049 u27 27)⟩,⟨Z961,(R u34 Z1924 34),Z3595,(R Z4153 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1023,Z2025,Z3668⟩,⟨Z308,Z1202,(R (R Z2456 u47 47) u64 64),Z3911⟩,⟨Z585,(R (R Z1495 u95 95) u125 125),Z2802,Z3988⟩,⟨Z796,(R u98 Z1740 98),Z3375,Z4074⟩⟩,⟨⟨(R u65 Z117 65),Z1070,(R u34 Z2132 34),Z3760⟩,⟨Z375,Z1227,Z2623,(R Z3931 u112 112)⟩,⟨Z631,Z1525,(R u59 (R u57 Z2914 57) 59),Z4015⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),Z3462,(R (R Z4108 u51 51) u103 103)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1114 82),Z2236,Z3823⟩,⟨(R u65 Z440 65),(R Z1285 u121 121),Z2682,(R Z3952 u112 112)⟩,⟨Z700,Z1546,Z3111,(R Z4034 u27 27)⟩,⟨(R u82 Z912 82),Z1867,Z3524,(R Z4137 u112 112)⟩⟩,⟨⟨(R u65 Z238 65),Z1161,(R (R Z2300 u47 47) u61 61),Z3878⟩,⟨Z513,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2752 u119 119) u125 125),(R (R Z3971 u79 79) u109 109)⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),(R (R Z3227 u125 125) u128 128),(R Z4055 u109 109)⟩,⟨Z966,(R u98 Z1938 98),Z3613,Z4158⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1046,Z2056,Z3686⟩,⟨Z315,Z1212,(R (R Z2460 u47 47) u64 64),(R Z3916 u60 60)⟩,⟨Z598,Z1500,(R (R Z2880 u55 55) u64 64),(R Z3997 u109 109)⟩,⟨Z817,Z1753,Z3397,(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1081 18),(R u98 Z2151 98),Z3764⟩,⟨Z397,Z1231,(R (R Z2641 u119 119) u123 123),Z3936⟩,⟨Z650,Z1530,(R u59 (R u57 Z2928 57) 59),Z4019⟩,⟨(R u18 Z891 18),(R u98 Z1826 98),Z3467,(R Z4113 u103 103)⟩⟩,⟨⟨(R u1 Z201 1),(R u82 Z1121 82),(R u107 Z2253 107),Z3830⟩,⟨(R u65 Z449 65),(R u18 Z1299 18),Z2696,Z3956⟩,⟨Z719,Z1552,(R (R (R Z3122 u92 92) u123 123) u128 128),(R (R Z4040 u27 27) u109 109)⟩,⟨(R (R Z939 u27 27) u51 51),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3540,(R Z4142 u51 51)⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1179 u95 95) u119 119),Z2331,Z3896⟩,⟨(R u107 Z542 107),Z1406,Z2776,(R (R Z3975 u51 51) u79 79)⟩,⟨Z781,(R u34 Z1714 34),Z3321,(R Z4059 u51 51)⟩,⟨(R u18 Z973 18),(R u98 Z1949 98),Z3618,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1053,(R (R Z2062 u103 103) u112 112),Z3729⟩,⟨Z329,Z1216,(R u34 (R u18 Z2551 18) 34),Z3920⟩,⟨(R Z614 u92 92),Z1504,Z2897,Z4003⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z1795 u97 97) u103 103),Z3424,Z4093⟩⟩,⟨⟨Z146,(R u18 Z1089 18),(R u98 Z2160 98),Z3800⟩,⟨Z403,Z1235,(R (R Z2646 u119 119) u123 123),Z3941⟩,⟨(R (R Z668 u79 79) u109 109),Z1535,(R Z2991 u60 60),(R Z4025 u112 112)⟩,⟨(R u18 Z898 18),(R u98 Z1837 98),Z3493,(R (R Z4127 u51 51) u109 109)⟩⟩,⟨⟨(R u1 Z212 1),Z1141,Z2265,Z3847⟩,⟨Z462,(R u82 Z1319 82),Z2710,(R Z3961 u79 79)⟩,⟨Z726,(R (R Z1630 u31 31) u64 64),(R (R Z3200 u61 61) u64 64),(R (R Z4044 u27 27) u51 51)⟩,⟨Z950,(R u34 Z1917 34),Z3582,(R Z4149 u60 60)⟩⟩,⟨⟨Z287,Z1184,Z2345,Z3900⟩,⟨(R u107 Z554 107),(R (R Z1469 u31 31) u61 61),Z2783,(R Z3980 u79 79)⟩,⟨Z785,(R u34 Z1721 34),Z3335,Z4064⟩,⟨(R u18 Z985 18),(R (R Z1983 u47 47) u55 55),Z3633,(R u18 Z985 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1009 82),Z2019,Z3642⟩,⟨(R Z299 u66 66),Z1196,(R (R Z2378 u109 109) u112 112),(R Z3906 u103 103)⟩,⟨Z574,Z1479,Z2794,Z3985⟩,⟨Z792,(R u98 Z1736 98),Z3353,Z4071⟩⟩,⟨⟨(R u1 Z104 1),Z1064,(R u34 Z2119 34),Z3756⟩,⟨(R (R Z351 u79 79) u103 103),Z1224,(R u98 (R u82 Z2583 82) 98),Z3925⟩,⟨Z621,Z1514,(R (R Z2909 u119 119) u128 128),Z4010⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1803 34),Z3456,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨Z184,(R u82 Z1108 82),(R u111 (R u107 Z2214 107) 111),Z3813⟩,⟨(R u1 Z420 1),Z1267,Z2679,Z3946⟩,⟨Z695,Z1541,(R Z3013 u121 121),Z4030⟩,⟨(R u82 Z907 82),Z1852,Z3506,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1155 u31 31) u55 55),Z2294,Z3873⟩,⟨(R Z509 u66 66),(R Z1337 u92 92),(R (R Z2747 u119 119) u125 125),(R Z3966 u79 79)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1656 u95 95) u128 128),(R (R Z3224 u125 125) u128 128),Z4050⟩,⟨Z962,(R u98 Z1932 98),Z3596,(R Z4154 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1025,Z2031,Z3680⟩,⟨Z309,Z1205,(R Z2457 u47 47),(R Z3912 u51 51)⟩,⟨Z586,(R (R Z1496 u95 95) u125 125),Z2804,Z3989⟩,⟨Z797,(R u98 Z1742 98),Z3378,Z4075⟩⟩,⟨⟨(R u65 Z118 65),Z1071,(R u34 Z2137 34),Z3761⟩,⟨Z377,Z1228,Z2624,Z3932⟩,⟨Z633,Z1527,(R u59 (R u57 Z2915 57) 59),Z4016⟩,⟨(R u18 Z886 18),(R u34 Z1814 34),Z3463,(R Z4109 u103 103)⟩⟩,⟨⟨Z194,(R u82 Z1115 82),Z2241,Z3826⟩,⟨(R u65 Z443 65),(R Z1286 u121 121),Z2690,Z3953⟩,⟨Z701,Z1549,(R (R Z3118 u123 123) u128 128),(R Z4035 u27 27)⟩,⟨(R u82 Z914 82),Z1875,Z3525,(R (R Z4139 u60 60) u112 112)⟩⟩,⟨⟨(R u65 Z239 65),Z1167,(R (R Z2302 u47 47) u61 61),Z3879⟩,⟨Z517,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2753,(R (R Z3972 u79 79) u112 112)⟩,⟨Z778,(R u34 (R u1 Z1666 1) 34),Z3317,(R Z4056 u112 112)⟩,⟨Z970,(R u98 Z1942 98),Z3614,(R Z4160 u60 60)⟩⟩⟩,⟨⟨⟨Z88,Z1048,(R (R Z2058 u103 103) u112 112),Z3688⟩,⟨Z317,Z1213,(R Z2511 u51 51),Z3917⟩,⟨Z604,Z1501,(R (R Z2881 u55 55) u64 64),(R Z3998 u109 109)⟩,⟨Z820,(R (R Z1770 u43 43) u51 51),Z3399,(R Z4083 u109 109)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1083 18),(R u98 Z2154 98),Z3765⟩,⟨Z400,Z1232,(R (R Z2642 u119 119) u123 123),(R Z3938 u60 60)⟩,⟨Z652,Z1532,(R u57 Z2932 57),Z4020⟩,⟨(R u18 Z893 18),(R u98 Z1828 98),Z3488,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R u1 Z205 1),Z1126,(R u107 Z2257 107),Z3831⟩,⟨(R u65 Z450 65),(R u18 Z1302 18),Z2697,Z3957⟩,⟨Z721,Z1606,Z3177,(R (R Z4041 u27 27) u112 112)⟩,⟨(R (R Z941 u27 27) u51 51),Z1905,Z3542,Z4144⟩⟩,⟨⟨Z275,(R (R Z1180 u95 95) u119 119),Z2332,(R Z3897 u79 79)⟩,⟨Z546,Z1411,Z2778,(R Z3976 u79 79)⟩,⟨Z782,(R u34 Z1715 34),Z3325,Z4060⟩,⟨(R u18 Z974 18),(R u98 Z1950 98),Z3619,(R Z4167 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1057,Z2064,Z3733⟩,⟨Z332,Z1217,(R u34 (R u18 Z2557 18) 34),Z3921⟩,⟨(R Z615 u92 92),Z1507,Z2898,(R Z4005 u51 51)⟩,⟨(R (R Z828 u79 79) u112 112),Z1799,Z3434,Z4095⟩⟩,⟨⟨Z149,(R u18 Z1094 18),(R u98 Z2163 98),Z3801⟩,⟨Z404,(R u57 Z1245 57),Z2647,Z3942⟩,⟨(R (R Z670 u79 79) u109 109),Z1536,Z3003,Z4026⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),Z3495,(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1150 u31 31),Z2269,Z3854⟩,⟨(R Z484 u2 2),(R u82 Z1322 82),(R (R Z2721 u55 55) u61 61),(R Z3962 u79 79)⟩,⟨Z735,(R (R Z1631 u31 31) u64 64),(R (R Z3201 u61 61) u64 64),(R Z4045 u27 27)⟩,⟨Z951,(R u34 Z1918 34),Z3589,(R Z4150 u60 60)⟩⟩,⟨⟨Z288,Z1187,Z2374,(R Z3901 u27 27)⟩,⟨(R u107 Z558 107),(R (R Z1470 u31 31) u61 61),Z2787,Z3981⟩,⟨Z786,(R u34 Z1724 34),Z3337,Z4065⟩,⟨(R u82 Z997 82),(R (R Z1984 u47 47) u55 55),Z3635,(R u82 Z997 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
