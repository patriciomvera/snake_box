import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2573951 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 113261912113206) (lf 155655) (lf 155655)) (lf 88521357631633) (lf 118211393151111) (lf 1974385)) (node (lf 918828891648401546) (lf 15637881001) (lf 62128917192781) (lf 8389369917)) (node (lf 954862087519248530) (lf 8855301943827497287824) (lf 118761685827734) (lf 3440961)) (node (lf 10671595675) (lf 101717107875993) (lf 139103053652125) (lf 3539321))) (node (node (node (lf 9597689991) (lf 136351925076026) (lf 9597689991) (lf 9597689991)) (lf 123705863905425) (lf 14027399367) (lf 63228563054643)) (node (lf 96217938927759) (lf 4094042157) (lf 123709085524113) (lf 3326211)) (node (lf 118208171548823) (lf 3825639475) (lf 136904298930391) (lf 3342667)) (node (lf 51131384569877) (lf 4094124075) (lf 1884387) (lf 126453501706256))) (node (node (node (lf 110510650499207) (lf 138552290541646) (lf 110510650499207) (lf 110510650499207)) (lf 56628540203047) (lf 113263389532298) (lf 139104664576213)) (node (lf 114910844559501) (lf 11879702699) (lf 16309182611) (lf 3408159)) (node (lf 7896026205551422750854) (lf 1396146674501828630) (lf 9150593986187843141784) (lf 3318163)) (node (lf 1288047087694561294) (lf 35738221912093) (lf 1044962122311188646) (lf 136349643374616))) (node (node (node (lf 9597722763) (lf 138553901154406) (lf 9597722763) (lf 9597722763)) (lf 1384489) (lf 1504246261309063238) (lf 136905641238713)) (node (lf 10134659219) (lf 97318524526737) (lf 14564368533) (lf 3359023)) (node (lf 6789122479188201341064) (lf 35737953558553) (lf 12839492372788570325020) (lf 3244397)) (node (lf 35736342749209) (lf 178126521466952) (lf 1080992019110232232) (lf 113260301500446)))) (node (node (node (node (lf 1204363) (lf 1490998) (lf 1204363) (lf 1204363)) (lf 106113677910169) (lf 1035941177416278150) (lf 1657386792259289136)) (node (lf 25840603766799) (lf 32438747488267) (lf 62128917192721) (lf 16980541660)) (node (lf 47830836387863) (lf 100617462112403) (lf 66526426882133) (lf 3547567)) (node (lf 10537361547) (lf 136902151184565) (lf 1585320401323098144) (lf 3416479))) (node (node (node (lf 10134610055) (lf 123158187999296) (lf 10134610055) (lf 10134610055)) (lf 8264866511433774596240) (lf 14564335817) (lf 134156727894226)) (node (lf 113811198697611) (lf 11611234445) (lf 8855378520966094717072) (lf 3514795)) (node (lf 100615985488019) (lf 4094107701) (lf 136903762043033) (lf 3490127)) (node (lf 121506572181645) (lf 3959775259) (lf 1612345848116297766) (lf 138548129792016))) (node (node (node (lf 110511187435657) (lf 131955757547606) (lf 110511187435657) (lf 110511187435657)) (lf 10847144912192706764806) (lf 7315529805) (lf 139104664330421)) (node (lf 7674638247921714299016) (lf 792729753094504590) (lf 5704933397) (lf 3522847)) (node (lf 84628054252200188107194376) (lf 101717107957911) (lf 14832722075) (lf 3490145)) (node (lf 88521357582479) (lf 35737953509409) (lf 66528037642281) (lf 102265050841116))) (node (node (node (lf 10403045515) (lf 2064508) (lf 10403045515) (lf 10403045515)) (lf 3288670217) (lf 14027448523) (lf 136905574121656)) (node (lf 10403111059) (lf 132504104607919) (lf 1761367) (lf 3522863)) (node (lf 7969822190145161576584) (lf 35737953542169) (lf 15101304989) (lf 3457393)) (node (lf 53330676293663) (lf 14228750536) (lf 1639378441399271468) (lf 1294366)))) (node (node (node (node (lf 2617319431) (lf 105565599039546) (lf 2617319431) (lf 2617319431)) (lf 123708011454623) (lf 5436416071) (lf 16174948529)) (node (lf 25840603750407) (lf 102816082649227) (lf 123709085573321) (lf 3162371)) (node (lf 47830836371463) (lf 102816619585683) (lf 53332287348761) (lf 3260741)) (node (lf 102815008776331) (lf 136902151184537) (lf 123709890896033) (lf 86871082516496))) (node (node (node (lf 13355901063) (lf 136352327729216) (lf 13355901063) (lf 13355901063)) (lf 160532187676712) (lf 14564270217) (lf 133605831098546)) (node (lf 7600842263877932630150) (lf 15906218125) (lf 47834460741651) (lf 3522833)) (node (lf 118208171532423) (lf 12416622771) (lf 136904298930377) (lf 3277139)) (node (lf 990879889489084556) (lf 12550815898) (lf 128108608643271) (lf 102264782405656))) (node (node (node (lf 900812294652502150) (lf 1835104) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005875314855) (lf 15906480331) (lf 1135043461982617780)) (node (lf 1204243) (lf 35737416622097) (lf 6241820693) (lf 3260709)) (node (lf 101715631349911) (lf 101167352135830) (lf 14765670554) (lf 3342691)) (node (lf 87971601760398) (lf 106115288670369) (lf 136904835915977) (lf 123155772080156))) (node (node (node (lf 13624369291) (lf 138554706460786) (lf 13624369291) (lf 13624369291)) (lf 11879653543) (lf 13893165199) (lf 1121530463204868280)) (node (lf 14161240211) (lf 132503030833297) (lf 1540279456911376406) (lf 3326259)) (node (lf 17044376608779) (lf 66524816023577) (lf 14832738461) (lf 3309941)) (node (lf 35736342732817) (lf 47834057990151) (lf 131957301805228) (lf 138549069316126)))) (node (node (node (node (lf 4764852231) (lf 126456320278586) (lf 4764852231) (lf 4764852231)) (lf 106113677893777) (lf 7047094345) (lf 1990771)) (node (lf 113809185431691) (lf 102266259726474) (lf 132506252353741) (lf 3227907)) (node (lf 100615582834835) (lf 837769598330101906) (lf 123709622509781) (lf 3211591)) (node (lf 12550627467) (lf 9150418326558640242840) (lf 123709555343520) (lf 105562780467216))) (node (node (node (lf 40133852274697) (lf 126457662455886) (lf 40133852274697) (lf 40133852274697)) (lf 12081004712) (lf 13893214411) (lf 13724936101522781667380)) (node (lf 44533509398543) (lf 1360113478899417102) (lf 16309199059) (lf 3522841)) (node (lf 7895918115861830975622) (lf 16443187381) (lf 9150593986187843240136) (lf 3473751)) (node (lf 17044242358287) (lf 35738222026805) (lf 15504007367) (lf 123155503644696))) (node (node (node (lf 2885804043) (lf 1884262) (lf 2885804043) (lf 2885804043)) (lf 127005875298439) (lf 14027432077) (lf 1693419988130267192)) (node (lf 5570224147) (lf 35737416572945) (lf 16443416787) (lf 3211559)) (node (lf 119309428007063) (lf 1515577) (lf 1810525) (lf 3539303)) (node (lf 18144022470673) (lf 12953452704) (lf 136905372803241) (lf 136349911810076))) (node (node (lf 95118293049483) (lf 12416589993) (lf 53331750412361) (lf 207816020082746)) (node (lf 10182981059645553156114) (lf 132504104607889) (lf 118211661586583) (lf 3522871)) (node (lf 10404224881745549475850) (lf 136901614297269) (lf 139103322218701) (lf 3424633)) (node (lf 53328528744465) (lf 113812943986823) (lf 1892559) (lf 1425454))))) (node (node (node (node (node (lf 141838208024582) (lf 117659958689846) (lf 141838208024582) (lf 141838208024582)) (lf 106113677910173) (lf 127008023044231) (lf 1657386792527921232)) (node (lf 918828892453707914) (lf 15637749897) (lf 53331750395921) (lf 139104664527069)) (node (lf 1237015) (lf 1466419) (lf 118211594469526) (lf 3473729)) (node (lf 102814874558611) (lf 136901614297257) (lf 9298167940976408625308) (lf 3187075))) (node (node (node (lf 10134560903) (lf 138550948364346) (lf 10134560903) (lf 10134560903)) (lf 123708011454617) (lf 14564270279) (lf 134706483716307)) (node (lf 113810124972175) (lf 7315365933) (lf 132505178546321) (lf 3350935)) (node (lf 100615582834823) (lf 4094074931) (lf 123709622509721) (lf 3359055)) (node (lf 85837127663781805736280084) (lf 4094124059) (lf 1982691) (lf 1179664))) (node (node (node (lf 92919001325703) (lf 123159664394326) (lf 92919001325703) (lf 92919001325703)) (lf 56628003266567) (lf 1679437) (lf 139104664576181)) (node (lf 114910844690577) (lf 11879702695) (lf 1089988771796639890) (lf 3440927)) (node (lf 1253401) (lf 1396146674501730326) (lf 9150593986187708924056) (lf 3375457)) (node (lf 1288046537603203086) (lf 68723839311901) (lf 1908841) (lf 138548666662936))) (node (node (node (lf 10403029131) (lf 1966192) (lf 10403029131) (lf 10403029131)) (lf 3288670247) (lf 1504246261309063182) (lf 136905641107641)) (node (lf 10403094675) (lf 106114751783081) (lf 16443482325) (lf 3440943)) (node (lf 7969714099905612644488) (lf 66524816023607) (lf 15101305045) (lf 3285391)) (node (lf 53328528793625) (lf 1679561) (lf 1117020816129196200) (lf 117658348077086)))) (node (node (node (node (lf 9799024774) (lf 131953610063926) (lf 9799024774) (lf 9799024774)) (lf 123705863954585) (lf 1035945575462789254) (lf 16175177961)) (node (lf 43432789811215) (lf 1342104577746755594) (lf 101553901283135817486237712) (lf 16980476124)) (node (lf 47832447000599) (lf 133602945179827) (lf 48934106603545) (lf 3178821)) (node (lf 12550643867) (lf 136901614280857) (lf 1585320401323032608) (lf 3383707))) (node (node (node (lf 11208351879) (lf 126456722931776) (lf 11208351879) (lf 11208351879)) (lf 8265006124671624773784) (lf 15638077641) (lf 134156727894194)) (node (lf 96217938911367) (lf 15906218155) (lf 8855446076609906966672) (lf 3547567)) (node (lf 118208171532435) (lf 3825639445) (lf 136904298930389) (lf 3539279)) (node (lf 720662262378037388) (lf 102816351084699) (lf 1612345848116068390) (lf 85772107743256))) (node (node (node (lf 110512261177481) (lf 136353804124246) (lf 110512261177481) (lf 110512261177481)) (lf 100617059377319) (lf 7315628109) (lf 1135043461982863540)) (node (lf 7674638256168252850316) (lf 1450033) (lf 6241853525) (lf 3178789)) (node (lf 101715094462613) (lf 100617327796375) (lf 14161633435) (lf 3514795)) (node (lf 720663361889681550) (lf 1441187618913452064) (lf 13282160193960348811304) (lf 105563585773596))) (node (node (node (lf 11476787339) (lf 133057014022256) (lf 11476787339) (lf 11476787339)) (lf 7046832169) (lf 13893198023) (lf 136905573990584)) (node (lf 12013723795) (lf 132503030849681) (lf 48934106488855) (lf 3162419)) (node (lf 7969822190145161560200) (lf 66524816023605) (lf 16980353237) (lf 3482023)) (node (lf 18143888220177) (lf 1630279) (lf 139104396091597) (lf 131951999451166)))) (node (node (node (node (lf 4764803079) (lf 113262180548666) (lf 4764803079) (lf 4764803079)) (lf 88521223381137) (lf 5973286983) (lf 132507057856689)) (node (lf 43433863667727) (lf 102266259734699) (lf 114912858284177) (lf 3187075)) (node (lf 47832447049751) (lf 133603213631667) (lf 66526426882121) (lf 3293509)) (node (lf 10671579275) (lf 136901614182553) (lf 123709823844560) (lf 95667175669776))) (node (node (node (lf 13356032135) (lf 138551351017536) (lf 13356032135) (lf 13356032135)) (lf 1417385) (lf 8560262142083443769480) (lf 2007157)) (node (lf 7600842271574581174410) (lf 1062946280693907596) (lf 1522279351851835410) (lf 3178773)) (node (lf 118209782210711) (lf 12148170901) (lf 123709622395033) (lf 3342675)) (node (lf 990878240020267148) (lf 12550750362) (lf 128108608643239) (lf 105563317338136))) (node (node (node (lf 900812294652559497) (lf 131956428636256) (lf 900812294652559497) (lf 900812294652559497)) (lf 100617059360903) (lf 13758980237) (lf 2039929)) (node (lf 1812111379) (lf 62126769446959) (lf 7852433429) (lf 3309861)) (node (lf 119307817394327) (lf 828762948696850582) (lf 14765605018) (lf 3359079)) (node (lf 87421510402190) (lf 106115221553312) (lf 136904835915945) (lf 126454307012636))) (node (node (node (lf 13624500363) (lf 138555109113976) (lf 13624500363) (lf 13624500363)) (lf 12416524455) (lf 936862535504150670) (lf 1024115)) (node (lf 14161436819) (lf 106114751733905) (lf 1540278906820018198) (lf 3359031)) (node (lf 32437673631771) (lf 94300641436780481642561560) (lf 16980353181) (lf 3342709)) (node (lf 53328528777233) (lf 12027736546106405347334) (lf 1974503) (lf 100067235512366)))) (node (node (node (node (lf 2617434119) (lf 1523770) (lf 2617434119) (lf 2617434119)) (lf 123705863938193) (lf 5436416009) (lf 7852679267)) (node (lf 87420906365063) (lf 1417261) (lf 123709085556881) (lf 3260675)) (node (lf 118207768879251) (lf 1089971177462849682) (lf 136903762043093) (lf 3293511)) (node (lf 6862900449933387776138) (lf 9150449853405299277976) (lf 1013430876934635680) (lf 113259361976336))) (node (node (node (lf 9740205152083120300038) (lf 1687630) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1368103) (lf 113813212455051) (lf 139104933028083)) (node (lf 44533509398537) (lf 1360113478899384334) (lf 16309215443) (lf 3244315)) (node (lf 7896026205551489900690) (lf 16443154581) (lf 8265118743802991411352) (lf 3490135)) (node (lf 10551681742394114621454) (lf 35738222026797) (lf 15504007335) (lf 126454038577176))) (node (node (node (lf 5033287691) (lf 131956831289446) (lf 5033287691) (lf 5033287691)) (lf 1035927981531660455) (lf 15906611405) (lf 1693419988130136120)) (node (lf 3422773267) (lf 62126769446953) (lf 14295916693) (lf 3309863)) (node (lf 119307817394325) (lf 35737953558581) (lf 53332555767837) (lf 3211625)) (node (lf 35736342749213) (lf 106115221553312) (lf 132506789159081) (lf 100066161770526))) (node (node (lf 95118293082253) (lf 11879653513) (lf 62128917192783) (lf 2072701)) (node (lf 99516339658901) (lf 8855301943827497320616) (lf 118761685926086) (lf 3326265)) (node (lf 87421711769747) (lf 106115288719529) (lf 123709890863261) (lf 3449251)) (node (lf 53330676293657) (lf 127008023060679) (lf 1892527) (lf 131953073193006))))) (node (node (node (node (node (lf 1138823) (lf 123157516910646) (lf 1138823) (lf 1138823)) (lf 123705863954589) (lf 1035945575865450695) (lf 1657386792527921200)) (node (lf 1171471) (lf 8560118009301034123400) (lf 62128917192777) (lf 139104597410012)) (node (lf 17044108140563) (lf 11289920815357093109778) (lf 1777753) (lf 3506497)) (node (lf 10537361555) (lf 136901614297241) (lf 1843297) (lf 3219847))) (node (node (node (lf 11208302727) (lf 113262583201856) (lf 11208302727) (lf 11208302727)) (lf 123708011454609) (lf 15638012103) (lf 134706483716275)) (node (lf 96217938911371) (lf 7315234829) (lf 132506252353681) (lf 3449251)) (node (lf 118207768879239) (lf 3557187605) (lf 136903762043081) (lf 3440975)) (node (lf 121506840682651) (lf 3959840811) (lf 1892455) (lf 131951059927056))) (node (node (node (lf 110511187370119) (lf 126458199326806) (lf 110511187370119) (lf 110511187370119)) (lf 10846928735012546469894) (lf 7315497035) (lf 139104933028053)) (node (lf 6493974569610265067656) (lf 11745452199) (lf 6241820755) (lf 3473695)) (node (lf 84628054252200188107210772) (lf 1396146124410372118) (lf 14832787659) (lf 3440993)) (node (lf 88521357615255) (lf 1581121) (lf 66528037642343) (lf 86871887822876))) (node (node (node (lf 11476770955) (lf 1982578) (lf 11476770955) (lf 11476770955)) (lf 3825541159) (lf 1504246261309030414) (lf 136904835801273)) (node (lf 12013707411) (lf 132503030849705) (lf 14832803989) (lf 3457327)) (node (lf 7969822190145161576596) (lf 66524279136297) (lf 15101305037) (lf 3375473)) (node (lf 35736342749201) (lf 1745097) (lf 1117024664621220008) (lf 123155906297886)))) (node (node (node (node (lf 1105927) (lf 136351656640566) (lf 1105927) (lf 1105927)) (lf 106113677910161) (lf 1035945575865442438) (lf 16175177937)) (node (lf 43433863553039) (lf 102816082665643) (lf 123709085573325) (lf 139104597410012)) (node (lf 47830836371475) (lf 102816485367955) (lf 53332287348809) (lf 3195205)) (node (lf 102815008776339) (lf 106115288604825) (lf 1585320401054597152) (lf 83572547584016))) (node (node (node (lf 13355835527) (lf 1572928) (lf 13355835527) (lf 13355835527)) (lf 8265006124671624773776) (lf 14027399305) (lf 134156727763122)) (node (lf 113810124955783) (lf 11879686285) (lf 8855446076609906933904) (lf 3293449)) (node (lf 118209782145171) (lf 7852204085) (lf 123709622493337) (lf 3211601)) (node (lf 8117288054694580748428) (lf 102816283967642) (lf 1612345298024710182) (lf 86871619387416))) (node (node (node (lf 110512261243017) (lf 138552827412566) (lf 110512261243017) (lf 110512261243017)) (lf 96218610196615) (lf 14027432139) (lf 1117027414004367540)) (node (lf 7674638256168252850312) (lf 35737416622125) (lf 7852466261) (lf 3195173)) (node (lf 119307280507029) (lf 828762948696850582) (lf 14765670602) (lf 3539297)) (node (lf 87971601793174) (lf 1441187618913386528) (lf 13282196222757367775272) (lf 113260167282716))) (node (node (node (lf 13624270987) (lf 136355548954736) (lf 13624270987) (lf 13624270987)) (lf 7046897705) (lf 113813078204559) (lf 1121530463204868280)) (node (lf 14161207443) (lf 106114751766673) (lf 1540279456911474758) (lf 3277107)) (node (lf 1269787) (lf 35737953443865) (lf 14832803997) (lf 3506545)) (node (lf 35736342732825) (lf 56630687899719) (lf 139104396091565) (lf 133051511095326)))) (node (node (node (node (lf 1543626759) (lf 117660227125306) (lf 1543626759) (lf 1543626759)) (lf 106113677893785) (lf 7047028807) (lf 132507057660081)) (node (lf 87420906365067) (lf 95669055742090) (lf 132506252353743) (lf 3195139)) (node (lf 47832446984199) (lf 133602945163411) (lf 66526426882073) (lf 3342661)) (node (lf 12550660251) (lf 7084382990303170461848) (lf 123709823844512) (lf 100065222246416))) (node (node (node (lf 7305658333200028598407) (lf 117661569302606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482921) (lf 1663051) (lf 66528306159669)) (node (lf 7600842271574581174406) (lf 1433647) (lf 14430150867) (lf 3424537)) (node (lf 118209782145159) (lf 16443154611) (lf 136904298930329) (lf 3359063)) (node (lf 990879889489035404) (lf 102816283967642) (lf 15638257863) (lf 113259898847256))) (node (node (node (lf 1138699) (lf 136354475212896) (lf 1138699) (lf 1138699)) (lf 127005875364007) (lf 14832771277) (lf 66527500640313)) (node (lf 3422724115) (lf 62125695688721) (lf 14564368595) (lf 3326245)) (node (lf 101715094462601) (lf 101167352037526) (lf 120960373571738) (lf 3424615)) (node (lf 1318945) (lf 12953518256) (lf 128108608430249) (lf 1277980))) (node (node (lf 86321394720907) (lf 11342766217) (lf 1712209) (lf 1024059)) (node (lf 29139004497941) (lf 132504104607913) (lf 119311441748119) (lf 3424567)) (node (lf 32437673615379) (lf 106115288719541) (lf 139103322218709) (lf 3252619)) (node (lf 53330676293661) (lf 12027736550504451858438) (lf 1974479) (lf 105564793733166)))) (node (node (node (node (lf 4764917767) (lf 131953878499386) (lf 4764917767) (lf 4764917767)) (lf 123708011454621) (lf 7047159881) (lf 7852679251)) (node (lf 96216999387271) (lf 4094009387) (lf 132505178579089) (lf 3285391)) (node (lf 87421443301511) (lf 1089973376486105234) (lf 119311441764505) (lf 3342663)) (node (lf 1286173) (lf 1531963) (lf 1859683) (lf 117657408552976))) (node (node (node (lf 84122371432583) (lf 131955220676686) (lf 84122371432583) (lf 84122371432583)) (lf 30239724216359) (lf 13758980235) (lf 136905641320661)) (node (lf 82209907429036952849072140) (lf 1360112928808026126) (lf 14430134419) (lf 3391773)) (node (lf 7896026202252887867526) (lf 1499191) (lf 9150593986187843240088) (lf 3539287)) (node (lf 1288047087694594070) (lf 35738222026781) (lf 127008828350631) (lf 1245208))) (node (node (node (lf 2885902347) (lf 133056342933606) (lf 2885902347) (lf 2885902347)) (lf 1035923583082487942) (lf 15906480269) (lf 1693419987324829752)) (node (lf 5570256915) (lf 62126769446929) (lf 14832836821) (lf 3326247)) (node (lf 101715094446217) (lf 66524279136309) (lf 53332555702301) (lf 3309929)) (node (lf 53328528793629) (lf 696393) (lf 136904835670185) (lf 102265185058846))) (node (node (lf 112710479126669) (lf 15637815465) (lf 53331750412305) (lf 8389566557)) (node (lf 117108525703317) (lf 8855234388183685070992) (lf 972895731106496662) (lf 3350935)) (node (lf 87421711769739) (lf 106115288719513) (lf 139103322218653) (lf 3473785)) (node (lf 53330676293649) (lf 118210990497927) (lf 1695919) (lf 102266795671606))))) (node (node (node (node (node (lf 1204359) (lf 126456051843126) (lf 1204359) (lf 1204359)) (lf 88521357598865) (lf 963883583378350214) (lf 1657386792527724592)) (node (lf 17043571204103) (lf 1400875) (lf 53331750363153) (lf 16980541676)) (node (lf 30238650343447) (lf 102816619602099) (lf 53332287348821) (lf 3522881)) (node (lf 102814874558603) (lf 106115288703129) (lf 1585320401323098192) (lf 3342715))) (node (node (node (lf 13355786375) (lf 117660629778496) (lf 13355786375) (lf 13355786375)) (lf 7084274890716363292816) (lf 13490512009) (lf 134706483585203)) (node (lf 113810124955787) (lf 11879686315) (lf 8855446076609906966728) (lf 3482023)) (node (lf 118209782161559) (lf 7852171315) (lf 119311441666201) (lf 3457359)) (node (lf 121506572230805) (lf 3959840795) (lf 57731273252903) (lf 136349106503696))) (node (node (node (lf 92919001391241) (lf 1753174) (lf 92919001391241) (lf 92919001391241)) (lf 10847144907794660253702) (lf 6241787981) (lf 139104933028021)) (node (lf 7674566190327676371080) (lf 11745452175) (lf 7852433491) (lf 3490079)) (node (lf 84628054252200188107210760) (lf 101717107957927) (lf 14832787611) (lf 3473761)) (node (lf 88521357615247) (lf 35738222010417) (lf 66527500755017) (lf 100066027552796))) (node (node (node (lf 13624254603) (lf 2031736) (lf 13624254603) (lf 13624254603)) (lf 3825606697) (lf 1504245711217672206) (lf 136905574121688)) (node (lf 14161191059) (lf 106114751783057) (lf 16443416725) (lf 3506479)) (node (lf 7969822186296669536392) (lf 66524279136281) (lf 16980386013) (lf 3441009)) (node (lf 53328528793617) (lf 1745101) (lf 1941613) (lf 126454441230366)))) (node (node (node (node (lf 1006706695) (lf 138550679928886) (lf 1006706695) (lf 1006706695)) (lf 123705863954577) (lf 1646665) (lf 16175177905)) (node (lf 25840603750411) (lf 102815948431499) (lf 114912858316945) (lf 139104597410012)) (node (lf 47832446984211) (lf 133603213615283) (lf 66526963769431) (lf 3227973)) (node (lf 10671579283) (lf 136902151184553) (lf 123709890961569) (lf 85771570872336))) (node (node (node (lf 11208417415) (lf 131954281152576) (lf 11208417415) (lf 11208417415)) (lf 8265006124671490523280) (lf 15638143177) (lf 1099011914909499570)) (node (lf 113811198828687) (lf 15906250925) (lf 1728595) (lf 3490065)) (node (lf 100615985488007) (lf 7852236853) (lf 136903762026649) (lf 3162451)) (node (lf 990879889489084564) (lf 12550815914) (lf 15638257891) (lf 100065759117336))) (node (node (node (lf 900803498022609030) (lf 126458870415456) (lf 900803498022609030) (lf 900803498022609030)) (lf 100616656707719) (lf 14832738507) (lf 1135041812513849524)) (node (lf 7674638256168252833928) (lf 35737416622121) (lf 7852499029) (lf 3227941)) (node (lf 88520954929289) (lf 101167352135846) (lf 120960373571738) (lf 3309923)) (node (lf 87971601793166) (lf 1441187618644951072) (lf 136905372803303) (lf 117658213859356))) (node (node (node (lf 11476885643) (lf 138554572243056) (lf 11476885643) (lf 11476885643)) (lf 7046766601) (lf 13893197967) (lf 136904768684216)) (node (lf 12013756563) (lf 132504104607917) (lf 1540279456911474710) (lf 3309875)) (node (lf 17044376608787) (lf 66524816023593) (lf 16980353229) (lf 3539313)) (node (lf 53328528777241) (lf 56630687948871) (lf 139104127393965) (lf 136350046027806)))) (node (node (node (node (lf 2617368583) (lf 123157785346106) (lf 2617368583) (lf 2617368583)) (lf 123705863938201) (lf 4899528713) (lf 1085497268139327664)) (node (lf 96216999387275) (lf 102266125508746) (lf 123709085573265) (lf 3219847)) (node (lf 87421443301523) (lf 133603213598867) (lf 66526963769369) (lf 3162439)) (node (lf 12550627475) (lf 9150449853405433594024) (lf 123709823778976) (lf 102264245534736))) (node (node (node (lf 1122313) (lf 123159127523406) (lf 1122313) (lf 1122313)) (lf 1482925) (lf 181424519471114) (lf 66528305913909)) (node (lf 1187857) (lf 1360113478899417126) (lf 133605092925651) (lf 3490073)) (node (lf 6715326495144419672198) (lf 12416622741) (lf 136903761928345) (lf 3424599)) (node (lf 1302559) (lf 102816283967642) (lf 15638257831) (lf 117657945423896))) (node (node (node (lf 1812062219) (lf 138553498501216) (lf 1812062219) (lf 1812062219)) (lf 127005338427527) (lf 15906513101) (lf 1693419988130267224)) (node (lf 1812127763) (lf 62126769446957) (lf 14832804051) (lf 3162407)) (node (lf 119307280507017) (lf 100617260679318) (lf 14094516378) (lf 3457383)) (node (lf 18144022470681) (lf 12953518240) (lf 136905372803273) (lf 131951865233436))) (node (node (lf 95117487743115) (lf 15637749927) (lf 53331750412365) (lf 942139)) (node (lf 46731190542357) (lf 132503030800529) (lf 119311441649815) (lf 3506487)) (node (lf 32437673615371) (lf 101717107974297) (lf 123709890928797) (lf 3375481)) (node (lf 35736342700049) (lf 118211393167559) (lf 1974447) (lf 123156980039726)))) (node (node (node (node (lf 4765048839) (lf 133053390143546) (lf 4765048839) (lf 4765048839)) (lf 106113677861009) (lf 7047028745) (lf 7852679219)) (node (lf 113809185431687) (lf 7315234859) (lf 132506252353737) (lf 3293443)) (node (lf 100615985504407) (lf 1482805) (lf 123709622509769) (lf 3195211)) (node (lf 33537051025429) (lf 4094124083) (lf 23757471843) (lf 123154966773776))) (node (node (node (lf 92918464454791) (lf 136353267253326) (lf 92918464454791) (lf 92918464454791)) (lf 56628003282983) (lf 13893197963) (lf 136905641320629)) (node (lf 82209907429036952849072136) (lf 97318524510375) (lf 133605092909203) (lf 3359007)) (node (lf 7896026205551489900678) (lf 1396146674501828646) (lf 9150562459341049888920) (lf 3244381)) (node (lf 1288047087694594062) (lf 35738221977629) (lf 15503777959) (lf 131951596797976))) (node (node (node (lf 5033517067) (lf 136354877866086) (lf 5033517067) (lf 5033517067)) (lf 1035927981531652230) (lf 1695823) (lf 136905641238745)) (node (lf 5570453523) (lf 106114751783085) (lf 16443449557) (lf 3162411)) (node (lf 119309428072601) (lf 35737953558569) (lf 68725987057693) (lf 3342697)) (node (lf 18144022437905) (lf 696397) (lf 1117024664621465768) (lf 105563719991326))) (node (node (lf 918820095555379338) (lf 12416524425) (lf 62127843434513) (lf 8389566525)) (node (lf 954862087250813074) (lf 8855301943827497320592) (lf 118761685926038) (lf 3375425)) (node (lf 102815008792731) (lf 136902151184567) (lf 139103053717661) (lf 3506553)) (node (lf 88521357631641) (lf 127008023109831) (lf 131956832059566) (lf 105565330604086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fde3cf82d50fed 0x21d616a82dd0fe9 0x21d43c982d30f31 0x21d623d84608f27) (w 0x182243bc42907d1 0x22415c48798f26 0x1d4e3c5875290f7 0x1bfc35fc78b0d7d)) (q (w 0x1b8a43fc1bd10fb 0x171442a48818ef6 0x1e2c37f4883909e 0x214c28b87be910b) (w 0x1a9c3be488790da 0x1c1a3bec7570cb2 0x1aa438247078d56 0xec2444c6c7079e))) (q (q (w 0x1dec3bc488b82da 0x1964447c701111b 0x1de43bd87669123 0x224e21485428ecf) (w 0x1b2432d86ab0f01 0x225e29383e8912b 0x1dda44cc78b0dc1 0x1dec3a2489b8d7e)) (q (w 0x22762c687798ef2 0x7a42c6489f8cb6 0x228e2e286569143 0x704452c6bf0e85) (w 0x22a63c58776914f 0x1dda455c78b0e85 0x12243c848ad8ea6 0x1a9c3ab48af8fd6)))) (q (q (q (w 0x1b8644286e08eaf 0x16a2442c8a90de5 0xd641a8477d8efa 0x22c621585e49153) (w 0x21da459c06d0015 0x1e2c3b248b5889a 0x123c24983e8916f 0x22e6038800a891f)) (q (w 0x1b2245dc7790cb5 0x1dd43b046c98d56 0x1aba2f4c5e90d9e 0x90415b46af8e96) (w 0x1d8616983ce8d9f 0x22f6372876b0d89 0xd5a45fc10306a1 0x49428048c18476))) (q (q (w 0x21e62e288789187 0x23160f481e50f3d 0xf3c2c686550c11 0x231e37f87430eca) (w 0x742464c3170015 0x1e0c37548cb841e 0x233609981d28dd7 0x1942467c363067d)) (q (w 0x10a428048d18672 0x1d9c30248d38842 0x22f40df48d58cba 0x1b1444581be91af) (w 0xc6246cc6e50d4e 0xaac34348db8662 0x1a74368823091bb 0x20a42b3883291bf))))) (q (q (q (q (w 0x238e111859491c3 0x16542cb84d51169 0x18b2472c5530aa2 0x21f40e048e78c76) (w 0x1c441f048e9879a 0xe1c11c47118d3a 0x23b6299859891d7 0xc44477c2910015)) (q (w 0x742478c3b10766 0x4840e648f38242 0x23de052800a91eb 0x58247cc38d0471) (w 0x1d2c3a448fb8702 0x1c9a47fc70511fb 0xbd41ed47278ed6 0x240624f85988ed7))) (q (q (w 0x1ca6373874b0e51 0x162a352c6a50de9 0x6240054903914a 0x1a8c38a4905830a) (w 0x242636a83e1120f 0x15d4485c49107d1 0x24362ca85990af2 0x165a485c5651215)) (q (w 0x165a487c595116a 0x14b41f48579091a 0xfa2488c90d0a66 0xf62489c5790aea) (w 0x245e3458915855e 0x154a475c38d11d5 0x225a48cc56f0872 0x12ec27d451d8a3a)))) (q (q (q (w 0x1b9635386e4912f 0x2a48dc7030576 0x17f43fa491d814e 0x12341f447f5904a) (w 0x165c299852d123f 0x64c00549218b2a 0x1bca492c18f1247 0x22141a149278f16)) (q (w 0x24ae447865a9253 0xd0c496c9270dfd 0x24c635486f6925f 0x1532499c6c70686) (w 0x24d62b38597116a 0x1b0c39bc77b0e6d 0x1cd249cc4f1126f 0x24ee3bb87358f16))) (q (q (w 0x1dba49ec6a50d85 0xd1249fc6090d56 0x1ba24a0c6c71262 0x1cdc39246ab8d56) (w 0x251616f83d89287 0xfa24a3c25506ad 0x143c40649498ade 0x1d0a4a5c8051006)) (q (w 0x1aa4363494d8e6a 0x1b1e13b82388d53 0x2014414836310a9 0x64405381ce929f) (w 0x254e16f823892a3 0x1bb20ddc9390375 0x1a7636883050d3a 0x1b52368c70b07c1)))))) (q (q (q (q (q (w 0x2a351c2310d46 0x25560c886d5831a 0x7324abc0a5039d 0x256e0c68959822e) (w 0x254a4aec63b0cd5 0xa9c1d7495385c6 0x18fc363495f87aa 0x8c2363c66b0cde)) (q (w 0xf3234bc6970d9a 0x6540e946cd91fe 0x258e227844092c3 0x6444b2c0a503a5) (w 0x25a617483d492cf 0x16822f4c5e90461 0x10fc005496b8bf2 0x195632a85aa92db))) (q (q (w 0x2a4b7c63b0c55 0x246c1e649718622 0x25d60c781cc92e7 0x1c8a4bbc18f0015) (w 0x25e63a1878b8f16 0x12642c9497b88ca 0x19142eb891307d2 0x199a4bec66b0cde)) (q (w 0x1c9c362497f8c76 0x8e24c1c4651303 0x254c1ec49858496 0x1bd644086f4930f) (w 0x8e4440c2ef07b1 0xf5c1bd83751313 0x263611183d69317 0x24e40e0498f86fa)))) (q (q (q (w 0x264e21f854c9323 0x265640c83bd0fa5 0x265e3ea83c310d1 0x7024ccc5c50b55) (w 0x69c080499b9112 0x4020d3c0e309ca 0x22f40e0499d8666 0x5cc3e9499f8576)) (q (w 0xeba3e9c8190fce 0xc441a849a1860e 0x1a9c3b449a38232 0x8cc11b8398934b) (w 0x26a616883ce934f 0xebc1d980ef0635 0x26b60c582289357 0xe5a4d7c1ff0399))) (q (q (w 0x155a4d8c233046e 0x2bc4b1c55112c6 0x96e139825a9367 0xeba4dac51d09f9) (w 0x24724dbc2870606 0xa04219491d815a 0x26ee095800a9373 0x26f607481311245)) (q (w 0xaf24dfc3310761 0x1e0c34849c18dea 0x8c400186cb1387 0x271e28b865a938b) (w 0x20b24e4c4e10201 0x273643389cb86c6 0x273e15c86e10799 0x1a4634986910005))))) (q (q (q (q (w 0x1a4e09781290015 0x27461a188850cb9 0x1f024e9c4d70b05 0x15424eac36106c6) (w 0x1cc2ab49d7832a 0x276e074800a93b3 0x271a4eec3670cb5 0x9042d649c786ce)) (q (w 0x278605681d093bf 0x19724f1c363079d 0x22dc39149e58b8a 0x1da435387028e47) (w 0x1da631986888d4f 0x252245bc3630fbd 0x279e2a689498ad6 0x19324f4c0ed0399))) (q (q (w 0x24b41a049eb89be 0xeca4f7c3cb13db 0x15643b449f1852a 0x27d60cb855093e7) (w 0xf524fbc4d90985 0xcd418d49f986f6 0x185630a85f093f7 0x1a2a4fec5e70d15)) (q (w 0x8dc18d49ff89c6 0x1cbe3c1872e9403 0x8440e64a038e16 0x242e2b1890a940b) (w 0x2a503c4950b25 0xb443d24a098156 0xad41698a0b8ff6 0x282e3c98a0a941b)))) (q (q (q (w 0x74a507c3671061 0x1022508c0ad005e 0x140c27f8a138846 0x285e1fb8500942b) (w 0x12ec2ab4a198a3e 0x1d563bd87549437 0xfa250ec31d06a1 0x24a432c4a1f8aca)) (q (w 0xbc01985029253 0x288e26e83e89443 0x2896015803308e5 0x1102513c43907d1) (w 0x10c41f44a29889a 0x147c1f44a2b89be 0x100428145198a32 0x28be1028596945b))) (q (q (w 0xfa2518c6f5056d 0x8cc1cd4a338a62 0x28de035800a946b 0x196a51cc563143d) (w 0x8cc17f4a3b8a2a 0xc0c1db42ff8602 0x19ac14085e08603 0x124448f4a3d8cce)) (q (w 0x1ba649f86e8923f 0xd4449fc27304b9 0xf62520c357147f 0x290e11a823705fa) (w 0xf8400189c30e15 0x270e46d83d68e17 0x6aa522c5fb0b41 0x2914315407980f2))))))) (q (q (q (q (q (q (w 0xf5c13c8398948f 0x127c1f44a4987b2 0x292e04a81ce893f 0xd5a526c59d0c55) (w 0x11542ca4a4f8626 0xf9c29f8a518b32 0x24241184a5387c6 0x29562f985a09213)) (q (w 0x295e2cb84290b29 0xfa2518ca310689 0x108c203404b8096 0x1b363668588880f) (w 0x1db252cc4890b19 0x12ec27f476d8e96 0x230e28e88c294b7 0x154452ec4e30c51))) (q (q (w 0x82c4ad4a5f8972 0x298e288858894c3 0x19aa532c5670d11 0x13fa533c6670502) (w 0xf3a534c5030846 0x2243ca4a6b925a 0x1a7411847f38fe6 0x13ba34ec3270c3e)) (q (w 0x2422536c1bd126e 0x22942c442a5854a 0x5b42ac81bd14df 0x113c2a84a718a9a) (w 0x4240de4a738aae 0x29de189863094eb 0x165a184c30906a1 0x110253cc2250936)))) (q (q (q (w 0x29ee2a8854d00e2 0x29f61a0893d0381 0x193253fc3c30795 0xf2a540c3350c4e) (w 0x86c2544a839256 0xf9c1f285930b2a 0x2a1e0ca83b0950b 0x13c4544c94d0b19)) (q (w 0x2a3610a83d69517 0x2a3e299852d07d1 0x127a519c52b1465 0xcd41d7449f8932) (w 0x2a4e452858c9523 0x2a56045847d037e 0x197254bc1730379 0x22762e28517113a))) (q (q (w 0x29d408485111271 0x1e340ec87aa9533 0x2a761ff85029537 0x1d2254fc20703a1) (w 0x6040e747498eda 0x16344bc84608edb 0x24c6498873a9543 0x702551c93d0681)) (q (w 0x6f2552c4ef126e 0x11ec3014aa79526 0x24e649c81bc9553 0x9c412e4aab8226) (w 0x2abe1ac8a82955b 0x2ac6127838106a9 0x1bca38ac71507c1 0x1d2c39d46f39156))))) (q (q (q (q (w 0x1be638486f88e77 0x22ae27d803109fd 0x13ea01fc03f0191 0x6fa559c8ab0812) (w 0x11ec3034ab5914a 0x2ae62908592956f 0xd3c1a8802f04b9 0x2af608981bc9577)) (q (w 0x2afe22d84570b25 0x18e438987410ee1 0x1cdc2774ac187c2 0xdec1a74ac38e8a) (w 0x2b1e0768350958b 0x2b2631f830b0c55 0x199a387c70f07c1 0x18ec3424acb8b9e))) (q (q (w 0x2b3e13b85e0959b 0x1942389c71307c1 0x2b463148631066a 0x241e1f089070db9) (w 0x2aca569c7790cad 0x26c0054ad58a42 0x118c4bc858a95af 0x12cc50183e095b3)) (q (w 0x2b6e26e854c9407 0xd0256ec1990aad 0x223c1e54adf8226 0x15d43424ae18cba) (w 0x5fc1d84ae38c82 0x2b9e07581cc95cb 0x21d2574c9130d09 0xffc27d4aeb87de)))) (q (q (q (w 0x2bbe1b88a8295db 0xf3a578c08b037d 0x260c0df4af386c2 0x3944ce49838116) (w 0x26761e28a0a81cb 0x2a12505c1231561 0x1a7c0014a858aee 0x1a8635080028d3f)) (q (w 0xa34ac6950005 0x1a6c00146998d32 0x1a6e36582308007 0xf82118c6d30461) (w 0x1e1c33c43e18e1a 0x1af63c486bc8cf3 0x1ada35ac77b0d69 0x1c2435846b78e96))) (q (q (w 0x1ae638486b88d63 0x1b5a365c7830e2d 0x1e0c36f46d38f06 0x1b7e3c2871e8daf) (w 0xf8234ac7850d29 0x1dd434c43e18f0a 0x1c263ba870e8d33 0x1ab2001c7630005)) (q (w 0x1d0438d46ad8e82 0x1a7e3a0869e8e1b 0x1b72387c7410e25 0x1bf437846dd8dfa) (w 0x1bee37e86fa8de3 0x2a02350c6fd0d41 0x115c30a46fd89b2 0x1c4e0f38a948c2b)))))) (q (q (q (q (q (w 0x1c3a38bc1e31531 0x236a38dc5130a12 0x9412e471f8692 0x1d2e01583568e83) (w 0x4f23b1c3bd0795 0x1bc14a47758052 0x1e0e07883b08ef7 0x1bba3c2c7070799)) (q (w 0x10f42a947878d3e 0x196c49d84ee8f13 0x2a06105853e9277 0xd0238dc71b0461) (w 0x135c52e4a958df2 0x18ac26c863094bb 0x2ac64c081be9533 0x26943034af588ce))) (q (q (w 0x2be610d859695ef 0xa5257dc57b0936 0x223c32e4afd80d6 0x2ac4231488f879e) (w 0x2bfe045847f1563 0xd42526c3031499 0xd3a580c3150252 0x4d400545b38b66)) (q (w 0x2c162818b03825a 0xd3a583c4030015 0x12bc2a84b0984e2 0x2c36277816d1617) (w 0xc4c1d84b0f94ea 0x12ec226854c9623 0x29b2589c5651572 0x100c2814b158212)))) (q (q (q (w 0x2c6638383ca962f 0x8e249dc10b1275 0x118258dc389071e 0x1a22391c6030e46) (w 0xd641ea4b1d89b2 0x2c8608584ee963f 0x8e249dc3671275 0x77c5524b2385ea)) (q (w 0x8e2592c5150212 0x1da432d4b2786f6 0x1cd4595c7771653 0x1a5c3ad85ca965b) (w 0x1d6e04d81d08d2f 0x6ee1f7808b0375 0x1a22597c1230015 0x5b42a84b318c8a))) (q (q (w 0x2cd60b685529667 0x182259bc16d1579 0xbf259cc3cf0d4e 0xdf45464b3b86f6) (w 0x2cfe0168502967b 0x1b325a0c6410c51 0x25342764b4383ea 0xfd600c83f4968b)) (q (w 0xfa25a3c12109fd 0xf6a5a4c57f0b02 0xbe41ec48f991f2 0x2d3619d81669697) (w 0xfd623183f508c1 0xcb632e832d0c71 0x2d3e32084b70c51 0x18aa196c32d0cad))))) (q (q (q (q (w 0x543504b518c86 0x56232846100b6 0x13b427880d90965 0x12cc00a873296a7) (w 0x36627684f101b2 0x2a5aac30b0471 0x1cfc2b04b5781da 0x16c21b45618e12)) (q (w 0x31a02dc46508c2 0x4d458b470988a6 0x1d7e351875e8e7f 0x2c5e1e588ff0b11) (w 0x59a5acc0550d21 0x2b0c2c44b5b81ca 0x2d762d08a769587 0xec25afc0730529))) (q (q (w 0xef45a14b618316 0x2d8e20185009687 0xd025b2c9030379 0x2da637c8b678606) (w 0x2dae092811b0015 0x2db62a980f10985 0x165a5b7c0ef06a1 0x12bc2764b71893e)) (q (w 0x1e0e079878296e7 0x154a5bac2a70ef5 0x240788b778882 0xd3a5bcca7b0986) (w 0x3840804b7b8626 0x1dca070c16902d6 0x15b41f44b7d8d46 0xbe41ed456d8ae2)))) (q (q (q (w 0x2e061fe850096ff 0xf525c1c39107ad 0x17ac3424b8586fe 0xd54198831c970f) (w 0x4bc12c8b8986ae 0x149428d83e89717 0x2e3609a8b628a37 0x14be29b852f07d1)) (q (w 0x12bc599cb331579 0x2e461c883da971f 0x21de26e845510ed 0x15325c9c64f0cd5) (w 0xe443374b6d96da 0x2e5e0c28550972b 0x2e6632383790cd1 0x2a2a5cdc6470d11))) (q (q (w 0xd5a5cec1e30212 0xc1c1d84b9f8622 0x2e8e1c1866e9743 0x11c0b44ba58ba6) (w 0x2ea63238238974f 0x6f25d5c8ff0b19 0x11442a64bad820e 0x15bc5664baf88b6)) (q (w 0x12ec5d7851a9763 0x115622a83e89767 0x18b25dac5591669 0x2ec25dbc63f061e) (w 0x3125d8c51b1766 0x18ec3434bb380f6 0x2eee2f686869773 0x25241f485eb1599)))))))) (q (q (q (q (q (q (q (w 0xc4c55d4acd8972 0x28c10081ce977b 0x2f0613e85e0977f 0x28f25e1c43916d9) (w 0xfa25e2c3e50c8a 0x14445904bc789b2 0x2f2659883e89643 0xec25e5c42b0ccd)) (q (w 0xd643364bcd81d6 0x2f3e08e800a8cdb 0xfca5e8c7490c0d 0x7627784ed003a) (w 0x16225e9c6fd0d19 0x87c1eb47798ef2 0xb5c16d86a297ab 0x7025ecc3cf17af))) (q (q (w 0x8641eb4bdb8226 0x2f7e1bf83d697bb 0x161a5f0c44f1445 0x3bc2a84be388ea) (w 0x12fc09684fe97cb 0x2fa631e862897cf 0x12fc27f4beb896e 0xf8c1f3853897db)) (q (w 0x2fc6319862c97df 0x1dc25f9c6410d11 0x1d242c64bf58e1e 0x2fe6287858c97ef) (w 0x2a725cbc4c1172d 0x163254ec0f101d2 0x17ac3454ad395a6 0x2ff61f385f097f7)))) (q (q (q (w 0x122452c87490c11 0x300646483b097ff 0x702601c1290399 0x191c3354c058212) (w 0x302627183e8980f 0x16642cb85311225 0x30360838a7c9817 0x2c8a607c6430d11)) (q (w 0x17b458d4c1185de 0x305607984c29827 0x19ba246c48d1465 0x159c5034c17871e) (w 0x30661578686940f 0x19a460dc4df0c9d 0x12245e88a58983b 0x307e08f81d097a3))) (q (q (w 0xa52229c4530101 0xbc5ab4c21854e 0x309620085009847 0x2a613c61b0b3d) (w 0x157c3664c29812a 0x11b42ab4c2b8786 0x2032236c4bd0a06 0x108c4a44c2d86e2)) (q (w 0x30c633a87fc985f 0x2c5e28b8371162d 0x30ce0ba81770d41 0x30d62bd857707d1) (w 0xee61dc83690795 0x30de16682cf0461 0x89a61cc18b0765 0x13543144c3b951e))))) (q (q (q (q (w 0x25344504c3d89be 0x253626e8a1e9143 0x16224c8c1091321 0xa1411c4a1f8ab2) (w 0x310652b853e987f 0x18e2621c30f075d 0x25e42314b7d96fa 0x14f41f28540988b)) (q (w 0xcb65fa832c8a7b 0xecc0758029146d 0x15060e681cf0762 0xf6a51bc4970b2d) (w 0x311e1798bf5871a 0xf62624c38707ad 0xc5c1d84c4b85da 0xb4c2e2888e989b))) (q (q (w 0x197445685aa911f 0x18aa627c5c5115b 0xeba628c30f0c7e 0x18e2629c3b301de) (w 0x1bbc3b883050cea 0x1a400546ef864e 0x315e0f987c498ab 0x3166200809f08e5)) (q (w 0x18c262dc9490aa1 0x264c0054c5d8b42 0x31860c2800a98bf 0x74a374c6e90575) (w 0xf3a631c12b031e 0x3ac005492f925e 0x154c26b845498cb 0xcd418c44558aae)))) (q (q (q (w 0x8e2633c6310c52 0x4ac4ba4c698556 0x31ae25e8a1492eb 0x18c2636c4bb0c61) (w 0x31be25d8629066a 0x18c2638c29d1389 0x31ce25d8c6f0632 0x24ba63ac2910765)) (q (w 0x7c41e6492f86c2 0x13542804c77877a 0x73263cc401145a 0x64c0e74c7b8256) (w 0x31fe352834498fb 0xfa2640c5730361 0x9cc50e4c8387f6 0x28765c4825d046a))) (q (q (w 0x8fe121823f1389 0xc02121c2d50f2d 0xc0615b8345050e 0x1a1a36bc6d70d35) (w 0xb4c5794c85866a 0x1b8637082b695e7 0xfa2643c2ef07a9 0x10942804a17942e)) (q (w 0x249c19f4c89885e 0xb45094c8b8dfe 0x2e22509c50309fe 0x1a2a50eca1d0056) (w 0x323e2a98c8d88a2 0x154a648c91907d1 0x154a649c1810ae6 0x325656e84c309ae)))))) (q (q (q (q (q (w 0x2409e4c97887e 0x18cc4514c99800a 0x327615785f09937 0x319264fc3d50d0e) (w 0x32861aa834f025e 0x213a651c4d70985 0x12e462d4ca58482 0x2c7462d4ca787d2)) (q (w 0x1a2a58ec3e50ad6 0x10942054ca98bde 0x32b6211840a9957 0x1e424c1c47f1305) (w 0x1e6a657c08d0126 0x32be65787e10112 0x2012658c47f0c11 0x31142c64ca5994a))) (q (q (w 0x44c2774c4588f6 0x1f7c0f387989967 0x5cc3e64cb59052 0x1f5a65bc8130fc2) (w 0x32e640e87eb02e6 0x29f265dc55f0b11 0x11ec2314cbd8226 0x209404987de997f)) (q (w 0x179c2ac868a9983 0x47405581d09987 0x25660c78958998b 0x73a504c0a51411) (w 0xa3411c48f791ee 0x332647783b2998f 0x332e3158a9911a1 0x45e08b818d03a5)))) (q (q (q (w 0x33365a3815f03a1 0x972667c7790cb5 0x2be0e889e1015e 0x209a668c0f30aad) (w 0x1d6a413c82b07de 0x25e42c64cd3840e 0x27fe4ff864c92f3 0x17c266ac04502c5)) (q (w 0x1a1c14a845b0bee 0xa5266bc8dd0d12 0x1a2c15585f10bee 0x336666b83e709c6) (w 0x170266dc0ef06ad 0xe4c11c4cdd8b46 0x337e19883ae8727 0x20f2325c9ff0c95))) (q (q (w 0x205a4ffc47d0912 0x82c0e84ce192aa 0x333608f8ccc99c7 0x178a672c28d0ff1) (w 0x122444e45e39912 0x17ec50a4ce783f2 0x6360c68c7a99d3 0x4c463dc0ab03a5)) (q (w 0x12f44d98c6299d7 0xa440ca8ceb0016 0x318e12983569367 0x2b5a675c47d0b19) (w 0x6541d94ad7812a 0x33be18d83b099db 0x3194678c0b103a5 0x33be4df8cee99e7))))) (q (q (q (q (w 0x33d61bd83750471 0x1a2a67bc5170f79 0x1ac1d94cf98556 0x33f60c881cf19f7) (w 0x8e267fcc3d15a1 0x340e13c8d01854e 0x582682c3ef1001 0x47402181691392)) (q (w 0x1a1c22d85f09393 0x342619c8d078d12 0x258a685c27b02c1 0xf6a4f4c00913d2) (w 0x7e45e84d0d871e 0x22ac09b4d0f8a2e 0x2741644d1189fe 0x126c25083e89a27))) (q (q (w 0x34562178ace8937 0x19ba68bc6690cd6 0x193c26f83e5159e 0xf8c2564acf9a2e) (w 0x11ec2c544ab8956 0x34662e28604895b 0x27f64d289fd0c0d 0x66a68dc9490d15)) (q (w 0x1dec4df4d1d80e2 0x348624f85929a3f 0xfa2691c9130d11 0x62c2a84d258946) (w 0x179621785e49a4f 0xaea332c6650502 0x145449d47298e52 0x34a62e883e89277)))) (q (q (q (w 0x1414287866f0fdd 0x86403280829a57 0xf8c21380cd0192 0x17d42fc85e09a5b) (w 0x208428a87b09a5f 0x203428a87ae9a63 0x34d6097800a9a67 0x1ee269bc37f0cdd)) (q (w 0x215269cc50f0a2a 0x34ee69c87c10a22 0x210e42185170f6d 0xb8c69ec37b07b5) (w 0x4a466d8c029a7f 0x16542158c0899b7 0x19ac337859914a2 0x3506079831c9813))) (q (q (w 0x12a26a1c3350c4e 0x212a6a2c3e507ce 0xd3a6a3cd3b1086 0x4b40054d49866a) (w 0x159421e854e9a97 0x13ec2128ab29a9b 0x214428887bc9a9f 0xb7c1ea4d51908e)) (q (w 0xd3c075831c9aa7 0x11740404d5586aa 0x6bc0da868b00c6 0xf8c54789008103) (w 0x2eb60eb8bac9aaf 0x356627d84250cdd 0x31926adc3ef1515 0x35761d883b30522))))))) (q (q (q (q (q (q (w 0x23143c881fd0fc9 0x202c23d8800918b 0x35862b488e49abf 0x16326b1c5190b31) (w 0x6046404d6588f6 0x359e28f894c9903 0x35a61f183e70a75 0x114a30ac2af0c29)) (q (w 0x231465a445380ce 0x32d610a8c48918b 0x210a6b5c21f188d 0x8545c148439a72) (w 0x187e30f86ee9a73 0x318a377c11d19a5 0x14946ac4c63826a 0x2e2e0038b8a99a7))) (q (q (w 0x30aa5cec5111739 0x8d44e44c2b83ea 0x27a60c789e89393 0x2d26acc56b17e5) (w 0x4fa059c0b3000a 0x33a205ac13b000e 0x1c4e4413b8bfa 0x27260fd8b16827f)) (q (w 0x119258bc2ab0be1 0x33a61f7847d011a 0x18aa6b6c9a707a9 0x2cfa6b7ca990ca2) (w 0x1c0cd4b3f8052 0x15642a84d71800a 0x35d651082c89ae7 0xf526bbc073052d)))) (q (q (q (w 0xfbc2d54d7986ea 0xc74003825c8b57 0x35f62fb87f89af7 0x300a6bfc02906a9) (w 0x7bc3e54d8182f6 0x4a45b78c029b07 0x361650481d096df 0x294c2cb8a230b31)) (q (w 0x36261f7883a9b0f 0x1e2665389490f11 0xf5a6c5c11f0399 0x1d7c2e64d8d8406) (w 0x1d7e2dd862a8b9b 0x363e65082530015 0x36463cf847f106d 0xd42465c0a11195))) (q (q (w 0x219a6c9c669066a 0x13fa6cac8590b8a 0x3a409b4d9789b2 0x117622e80829b33) (w 0xec20c1c1830015 0x8dc4d0877b8ef6 0x367660883d49b37 0xd426cfc2f513f1)) (q (w 0xc4c6654da1824e 0x36962f6868a9b47 0x369e6b782510b41 0x36a62f6864b1775) (w 0x33d26d5c5670d15 0x36b61eb83d905da 0x36be5de827116f5 0xeba03fc07f0565))))) (q (q (q (q (w 0x8e2159c2c9068e 0xafc1ea4db1860e 0xb8c1ea42bf9342 0x34cc401438f871e) (w 0x36d62e286589b67 0x33460cb8cd10761 0x22aa6dbc4bb0c51 0x5bc3504db98976)) (q (w 0x62c2a94dbb82e2 0x8e46d88d9a9b7b 0xbb41798db09b7f 0x370e18983ae9b83) (w 0xd426e2c2a719e9 0x371e1898b7b005e 0x18aa6e4c95f0471 0x192c3434dcb8672))) (q (q (w 0x37362a386888c97 0x108c5114dcf8dfa 0x352a511c4ff0a06 0x2ff43264d4b98c6) (w 0xce45fecd070c96 0x374e5d785f09ba3 0x19ba6bfc02b1afd 0x4e26eac42b0852)) (q (w 0x193a6ebc5210a6a 0x2a327c313060e 0xabc3254dd99afe 0xb543c84ddb97fa) (w 0x377e00482949bbb 0x35ca6f0c12d06a1 0x9446d84d73895e 0x11926f1c35106aa)))) (q (q (q (w 0x307469b4de588ea 0x379e1f787e0983b 0x19ba06cc3ef01b1 0xf6a60dc6691836) (w 0x27426f4c38d0446 0x27461b385150216 0x37ae15585fb0529 0x37b603780731435)) (q (w 0x20026f7c28d18a5 0xf526f8c8390482 0x184c3344df385ea 0x37cc5d483d50d0e) (w 0x19a25d4c3d505de 0x19dc40d4df38c76 0x1c5a6fbc8651beb 0x2ea26fcc83b07de))) (q (q (w 0x175c6914c139826 0x18442cc4d238cc2 0x164430b4dfb87a2 0x198c3458dfb07b2) (w 0x37ee5d48d230d0e 0x199c32286831a41 0x348c6fd85eb1466 0x2c6c5d44d239752)) (q (w 0x8a425189489bf7 0x185c4408d230722 0x304c5d486870cc2 0x348e2b98dfb05de) (w 0x33bc6fec0f312c5 0x33b40ca828f0762 0x2ea41bf85f51a46 0x33be6098dfb1772)))))) (q (q (q (q (q (w 0x217203fc29900fd 0x41c3db42998cee 0x2ee46fb47b78226 0x304c3458cef1826) (w 0x7cc0f7878c9827 0x145c4334cef8faa 0x1f7408488149a47 0x4244014dfb8f62)) (q (w 0x1fa43dbc7b70f5e 0x77c0f1879e9007 0x3806120899e9bff 0x217a701c0890fd1) (w 0x1542702c80d0482 0x381e25d8a731446 0x3826212842f112d 0x382e2108429112d))) (q (q (w 0x3ac005843f1a9d 0x36e444b862d0b62 0xfa45f084e314ba 0x29cc7038a1b1c12) (w 0x229a706c4bb0aa2 0x119a707c4ad0126 0x384e1f78e118126 0xf6270ac1130685)) (q (w 0x186c2d44e17841a 0x16a43198a4c8c37 0x1a943aa8659119e 0xc3c5a84a4d911a) (w 0x386e01481cc9c33 0xf2a70ec2d30799 0xd3a70fc36103c2 0x174c60b4e2186fe)))) (q (q (q (w 0xb44044899a982f 0x1bc637887729c47 0x2162604c5351811 0x389e2328e2587de) (w 0x28365068793105d 0xd3a714c27905f5 0xb8c11c8db1057e 0xf62715c3d51aa6)) (q (w 0xa3c6e14e2d85ce 0xe4e1c583929c5f 0x2bce1b089ed15e5 0xa52718c0eb09fd) (w 0xfbc2324e33948a 0x23b610588ec9c6b 0x32a51ac2371469 0x1fe271bc2b1055e))) (q (q (w 0x8440e74e398bfa 0x38f604487e29c77 0xa2a71fcbd70ee5 0x16615b82bb00b2) (w 0x1732720ca5f07d1 0x6640054e4384da 0xae400b82489c8b 0x1b4e34d86d3056e)) (q (w 0x73a4fac4c113e9 0x2b1c3184e478142 0x5b455a4ac7862a 0x5f45254e498b16) (w 0x393629a866a9c97 0x126a727c4970b31 0x2a3c2cc85950aee 0xb746584e5195f6))))) (q (q (q (q (w 0xf9c2b28bc29ca7 0x18fc1c4866a9787 0x395e24d85989cab 0x162a6fecdfd0015) (w 0x269447e86071986 0x168272cc7030e0a 0x2a3a72dc96f0b9e 0x247c2c94e5d88ae)) (q (w 0x39862f58a329cbf 0x126a731c4e10369 0x39962ca85970a5a 0x199a733c63b0d11) (w 0xe1c4c64e698d06 0x2fd61048bf49cd7 0x1662736c5651465 0x15ec48f8e6f9466))) (q (q (w 0x15ec5194e718aee 0x3322bdc5970b32 0x23c34f4e73843e 0x129457c4e758122) (w 0x39de1128a3695f3 0x165c2ca8e5d0d15 0x244c2ca4e5d8ace 0x39ee1c88e4c9cf3)) (q (w 0x349273ec8bd0571 0xcd45674d25893a 0xce43434e7f9a2e 0x37cc2178bc09d03) (w 0x10bc3354bc192ba 0x2e665cc86470bc2 0x18e2741c30b16a1 0x133632c865d099a)))) (q (q (q (w 0x3552742ca8f0b25 0x28cc2ca4e878496 0x3a2e08183549d13 0xf2a732c2211cc9) (w 0xd8c3e34e8d86c6 0x1e1e3c383049d1f 0x278a748cd6f10c9 0x229c2c64e9385a2)) (q (w 0x3a5615383b2914f 0x202274bc1970015 0x1aec0bc4e9986c6 0x22f415e41798d32) (w 0xa1c35dc1c10d33 0x3a6e1898864917b 0x6fa74ec2ab0765 0x36c3c3487d90fa))) (q (q (w 0x1e1e089880881b7 0x3a7e1af82d9079d 0x10d439a8b730aa9 0x3a862c68aa10e86) (w 0x3a8e0898aa31579 0x277a752c67310c9 0x11c0b349df87de 0x23be47787f89d4f)) (q (w 0x32ca754c0931075 0x29fc3ea4eab8e6a 0x3ab62ee866e94ff 0x1622757cb1110c9) (w 0x143c3d34eb18a1e 0x27fe4ff87a29d67 0x1fe274ace9507a9 0x143c4364eb592a6))))))))) (q (q (q (q (q (q (q (q (w 0x3ade2c585890912 0x193a75ccbdb1011 0x42c4f74ebb89c6 0x10bc29d4ebd86c2) (w 0x14ee335866909ba 0x30b64ea8c2d0f5d 0x283e4ea8a0f0f65 0x70275fc10b0f79)) (q (w 0x3b0e0848ec18126 0x267a762c63b10c9 0xd647514ec78112 0x377e6ef831a9d93) (w 0x3b2e31d8a670471 0x3b3632d89f30b11 0xdbc1b583c10461 0x3b3e1698761079a))) (q (q (w 0x333a768c32701b5 0x3b4e34586330ab2 0x2f6a76ac9491ccd 0x20ea76bccb3126e) (w 0x1dec1d74ed988f6 0xb4404689ce8ef7 0x3b7629b89489db7 0x3b7e3d383630f29)) (q (w 0x1bf474e8b5f0aa9 0x62c34483b10d16 0x1b122aacc390ae6 0x39643b04af795ee) (w 0x2ada5afc2d308f6 0x1d242564e9d85a6 0x139c08047499d3a 0x139c0724ee181c6)))) (q (q (q (w 0x1f5c1e1886e9dc7 0x12b447f876090df 0x15742ad871491ff 0xaf437a88ce9dcb) (w 0x3b9e2ac858a8deb 0x205a774c0890f45 0x38d242bc8570cea 0x21a2394c2410e52)) (q (w 0x37c34e4e358cea 0x3b7676e895c9dd7 0xd52776c2511aa9 0xaec1e7823b06b2) (w 0x173e2e7866e9ddf 0x218a778c92d1c29 0x3bc41e74ef38bda 0x19f45414ef583d2))) (q (q (w 0x96400546818d02 0x3be66d883b09def 0x6c277dcdb11575 0x1bc6e14efd80f6) (w 0x3c060cc8e969dff 0x21a2781c0550015 0x3c161898ea59d4a 0x6ba783c0fb02c1)) (q (w 0x9d41aa4f0981f6 0x207e339881e9e17 0x287a5d3c381174d 0xc8c06d4f0d91fa) (w 0x27064e083449e1f 0x19aa788c075018d 0x7f43c74f138c9e 0x3bdc2d04f1583ea))))) (q (q (q (q (w 0x1e2c39a80d89e2f 0x3c6e16988629e33 0xec22d5c2410b55 0x3a3c3ec4f1d861e) (w 0x20041b1883e8fb3 0x3c7e2b9868a9d1f 0x5a23a0c2750e81 0xc0c1a24f0b9e16)) (q (w 0x18fe31f86689e43 0x19a2791cf21075d 0x7743e54f258c4a 0x3ca65918bfc9e4f) (w 0x774795c173037d 0x3cbe60988669e5b 0x1fa43ea80931e59 0x1e8a796c81b1076))) (q (q (w 0x1e3a798c85919d2 0x341a799c1dd03ce 0xb543d14f35846e 0x37766ee87ea9e6f) (w 0x206a79cc1f30f45 0x2c8c47c4f3b8cea 0x2c8e1be83d691f3 0x1f5428781730e25)) (q (w 0x219c3f487a3108e 0x3682389c81b1076 0xbf25adc12716b6 0x2dfa79ec235046e) (w 0x38d440d4b7f843e 0x3ccc62b87909e7f 0x3cce4cf87e898af 0x20727a0c20907ad)))) (q (q (q (w 0xb543cd42438486 0x19dc3f64f43907a 0x3d160ee8a968fdb 0x21c257fc43515fd) (w 0x208a438c6770cea 0x1f4240fc871103e 0x5cc3c7487183b2 0x190c6834f478f2e)) (q (w 0x3d2e0a983549e93 0x3d360f481e30f65 0x3d3e0f481fb0f59 0x3d4631d853b1ccd) (w 0x3d4e0f181dd0f55 0x3d4c3d681ef0f89 0xf5417c82289ea7 0x1d0c50f4f5587ae))) (q (q (w 0x2a4e23d8a929eaf 0x218c7acc83b1d86 0x207433b886a9eb7 0xfbc42d486b9eb2) (w 0x1ed428b883e9eb3 0x3d7e16a86069ebb 0x2ffa7b0c2191895 0xde46034f638b8a)) (q (w 0x3d966ed83d8980f 0x20527b3c2ed1c2d 0x12ca426c84d0cea 0x8641ed4f698002) (w 0x11ec4434f6b85e6 0x16142c4858b1eba 0x79c0fc87ac910f 0x1e440f1878c9edb)))))) (q (q (q (q (q (w 0xdec3b54f6d9eda 0x20f467388388ed7 0x3dbe3da883f0f36 0x6ac0d884e501fd) (w 0x2b2656482389ee3 0x229a7b9c1e30fd1 0x34ba7baccaf13fe 0x3dde6f9895d085e)) (q (w 0x2ef44af85bb1591 0x2b261bf831316f6 0x4e47bcc0e91621 0x3dee1898dc706a2) (w 0x3cfc5d48f5110d5 0x13a40f181430b0a 0x3cfa435c37f0a22 0x37dc435837f1eee))) (q (q (w 0x78c2f98f5a90d7 0x321c11c4ba98a22 0x3df61f789909eef 0x2aec1858f770bfd) (w 0x1de27bfc2b51752 0x1a2c51d87798ab2 0x8e45dd85ed0c66 0x2ea42ff851110ce)) (q (w 0xad47bf835906ea 0x3dfe79f886b03c6 0xbb41578f1f0451 0x2c3a7c0c3d707aa) (w 0x1e043bb86c90e6a 0x42434486331476 0x32e42e287d2961f 0x1b244468a750cba)))) (q (q (q (w 0x15cc2c4874d0e8a 0x3e041ac8b0f0ab2 0x50c2c288670472 0x1684741851103c6) (w 0x3cfc7bf85f50bf2 0x8dc6d4486b90d6 0x21ae4358df69b53 0x17cc5de8a551b45)) (q (w 0x14440f18f5a9eff 0x3e0e15a8f7f1eb7 0x35ba7c2c029149d 0x3e0c6cd8f8792d6) (w 0xad44358ac90626 0x3df60498f7c9f07 0x33e27c1cf831d49 0x29dc2c48e330ab2))) (q (q (w 0x2c5435f84af0e86 0xec40b6806f14ea 0x14440f183131b86 0x62c1ba8f5499f3) (w 0x36a46d883b10472 0x33e47ad8f559826 0x16140a1886b1f06 0x2aec6e082fc9eb7)) (q (w 0x3e261bf8b851f02 0x153277dcf811df5 0xdc2ac80c908de 0x1ad43a181470b12) (w 0x2a9c36186bf08ea 0x8a40b68dcf14ea 0xf641d98c39075e 0x376c15885ef162e))))) (q (q (q (q (w 0xd641ba864b17fa 0x14440f18f891df6 0x16140a18f550212 0x33e415a8f5b0bf2) (w 0x36fa435c86b1f06 0x3d566098efb9b52 0x18c412784c10271 0x3d6e1bd8ac506a2)) (q (w 0x38960498e251321 0x17fa7c1c5f31076 0x78c15a8f831752 0x374c3454ba98a22) (w 0x350c11485731f07 0xf5c1ea8d0705e6 0x16847ad8f898466 0x16145d485f90bea))) (q (q (w 0x21ac1bd84e90286 0x3dea5d4cdf71e7e 0x21ac1bd84e90286 0x30527adcea51752) (w 0x15cc69383b1163a 0xbcc1148c158316 0x3d6c67c83d507ae 0x13a4435837b1752)) (q (w 0x3dda435c1430b0a 0x2ea62f98abb0616 0xd5428180331429 0x6f44528886942b) (w 0x33e62a6816d0ab2 0x38847adc5bb0c61 0x3c962d78f249f17 0x3e3669b85b5112d)))) (q (q (q (w 0xd547c7c5bf0a05 0xd2c27b85c09f23 0x3c946db8f8d0cbe 0xd3a7c5c4bb1f16) (w 0x33e42ab4f5b9eb6 0x86426e858299f3 0x3e362c285051eea 0x225c1fd85b91c81)) (q (w 0x10f40388a7b1f1a 0x3d6c63283d719f2 0x1cfc7c881031f16 0xad42ff88470976) (w 0x6f40498cb69c83 0x138c53d4f8d8382 0x39027c9c8d107ce 0x50c0f1886b1752))) (q (q (w 0x2b6c2a14ba9856a 0x13fc00583fb00e2 0xd2439f8e070a06 0x18a431685a1062a) (w 0xdfc42684bb1f26 0x21ac0a185851752 0x2b6e4358846909b 0x24c6578f6b196d)) (q (w 0x1d3436481c1037a 0x1c42a88559110e 0x40c7c58cf918ca 0x17fc39f8f911eb6) (w 0x2b6c25d837b056a 0x78c0a1884d1b3e 0x14417680c88e7f 0x8a443b806300d2))))))) (q (q (q (q (q (q (w 0x15340d2819b1ae2 0x34dc51384bb1436 0xc546698beb1a5e 0x12ec636823907ae) (w 0x11ac2a6405198de 0x12ec61e8a5d112e 0x2b441bf805088d7 0x12ec2fc85a108d6)) (q (w 0xbcc11440518b0a 0x2f7a426c3d707aa 0x12ec50d854d034a 0x2b44669884d144e) (w 0x12ec2fc85a108d6 0x1cfc423805106f6 0x14643581430b0a 0x702235c5bd0a05))) (q (q (w 0xf9c2a145bd9dd2 0x8d46d38ac48e7f 0x21246a38d64909b 0x1afc09a8743106a) (w 0x5b407481bd0016 0x3dfc11c8e2f0762 0x366c2c281031592 0x16ec2d04a278626)) (q (w 0x293c1bf8da315b7 0x289a5d4c31306a2 0x366c5d48ac91f0e 0x12ec7bd4a278626) (w 0x2b1412885a114ee 0x1441898a2706f6 0x21ac0f18143056a 0x29cc21e8a7080a3)))) (q (q (q (w 0xdfc6c98c1c944f 0x208433a887294e3 0x2fae0498c449593 0x3a9261ec2351dd9) (w 0x11ec453405180a2 0x20d4697c093114f 0xc1c6cd4d939092 0x369e6e08b849b37)) (q (w 0x39066e48dc107a9 0x100c5b186650b81 0xc441a3828f0016 0x3882332c3b10766) (w 0x10bc5c94b639b4e 0xc1c60e85e107ca 0x17fa5c9c37f1576 0xffc2804da7856a))) (q (q (w 0x3dae63688469ddb 0x29547418f770692 0x185c4698d1a9eff 0x178c7c3c5ed05de) (w 0x3e4e609884b0472 0xd642f68ed31775 0x2eea769cf770472 0x3e1c11c4f778c66)) (q (w 0x304c2f18a551d06 0x3b4c7c945e38be6 0x295474185f31efe 0x3dfe25d8a149da7) (w 0x1a2a769cd9f1da5 0x3b4c6fb4f878a8e 0x3e4e0f1886b00a2 0x3b4c7c98d9f1ea9))))) (q (q (q (q (w 0x14443581e3056a 0x348e0288c131a46 0x16dc7a88f8b06a9 0x1c46324ed39be6) (w 0x12ec7ad8cf90aa2 0x16242ac81350206 0x2f747c686bf0e86 0x17e40818d931eea)) (q (w 0x327a7aac5851da6 0x2d3c6a1854307c6 0x16ec42385011f22 0x3d541a883550b7e) (w 0x3222dfc5851da6 0x1b46538a2b1c16 0x18b4176807700e2 0x8e467c8a2709f6))) (q (q (w 0x31b425d85b91606 0x364c7ba81030bf2 0xdd42fc81030692 0x1de2df837b06fe) (w 0x108c2dc8b4f0a85 0x12ec513c4ff0a06 0x211c2c2837f193f 0x78c0a185bf00ee)) (q (w 0x1de0288d2310d6 0x31b47c08f890471 0x306660c8d068b7f 0x168474185bf108d) (w 0x16847b545bf8b0a 0x21ac0a185bf0692 0x16fe03b80511a46 0x13fc28184230a85)))) (q (q (q (w 0x12ec5a7863b0a87 0x350e2d088471b6e 0xf526c9c63b1a2d 0x16146a14f5584e2) (w 0x1dc028886b0286 0x12ec2a140778b7e 0x219a6a1cb4f0b7f 0x3d5455d4f5b86fe)) (q (w 0x25744334f55869e 0x1dc28b8f5b0a0a 0x29ea03bcdf700a2 0x19342f78f5b89b2) (w 0x20e27b5c6890d16 0x25b42a94f898b8a 0x27ac6cb864c9f17 0x3e4e10c81ae9b2f))) (q (q (w 0x96400587830a85 0x40c0498a4f106a 0x1d3436481bd037e 0x1a2c5dc85590b12) (w 0x5b42c28deb19b2 0x370c18983b100de 0x2f9c5c6800a99b3 0x33645dc85051a8e)) (q (w 0x161415a85ff1bd6 0xec403781e30286 0x3e1a5c6cdc30626 0xa5453b8cd98556) (w 0x1bc5c685f90b42 0xad41898dc30762 0x14403b8d2310d6 0x3dd41798e40971b)))))) (q (q (q (q (q (w 0x37ae15a8d9b0206 0x2e146f58f811bc5 0x1a226f5c58506fe 0x3e1e6cb8f759446) (w 0xecc1a48dcf108e 0xf542f782ab075e 0x3e566ed8bfd0c96 0x37ae15a8d9b1bd6)) (q (w 0xabc1d981a50d15 0x3e5e6d88229054e 0x34dc2db8e2116c6 0x2d8e5c28bdf182e) (w 0xecc1a48dcf09fd 0x351c1ea82ab075e 0x2d8c6ed8bfd0c96 0xad46cd8deb0a0a))) (q (q (w 0x36c25b1cda70b0a 0xf541a8835504e2 0x78c0a18b629bd7 0x14403b8d2310d6) (w 0x39047cb4b63971a 0x2f7c5c2837f1576 0x13d45a48d269c83 0x9f41148d370a4a)) (q (w 0x17e42c28e4105e6 0x39065c28bdf1b36 0x211c7208f811bd5 0x366c7ca858506fe) (w 0x50c6918b8d056a 0x1445b1807710d6 0x33641d840518fd2 0x1de1898dc314ee)))) (q (q (q (w 0x2962435c0510f79 0x1e8c0b98089156a 0x101a55ac81b0faa 0x8e2203c03109ee) (w 0x2dfc3d14b63996a 0x336615782fc971b 0x2e12184c1190611 0x2b3c6aa4d239e7a)) (q (w 0x122416a86089c83 0xcc12e4f818b8a 0x2aec6bd8d549f2b 0x206433a88609af7) (w 0x3e5e1be87bc90c3 0x2e4259ecb3d10d5 0x25745e08d931e96 0x49c7bf4b9186fa))) (q (q (w 0x2e442e88ed49e97 0x219c5c8c37d1be6 0x3b5679f886b1e5e 0x1c4e3298f4b0e25) (w 0x25e6798850f12f1 0x2dfc2f985f50e25 0x3b54435837d167a 0x49c25d8f908e27)) (q (w 0x143c5494b7f86fa 0x211c4318f2d1076 0x21ac59e85f916fe 0x2ad2549c7131daa) (w 0x2cf4287886317aa 0x1c4c76a886b06fa 0xb545ff4ab5908e 0x13fc6178c5e967b))))) (q (q (q (q (w 0xc5425d8a2d0a06 0x17fc55a81271b42 0x21ac1be82b51526 0xf5a389c7131e7e) (w 0xdf43898a9383aa 0x1c4e3f48df710d6 0x366c55ace2f0471 0x2dec6e382510016)) (q (w 0xdf44d18ea516ff 0x2f5615a871310d6 0xf6c0a98d371099 0x2ef46d7835104ee) (w 0x2f5415a831316f6 0x2ef6389886b06fa 0x3a9255acab50015 0x235c15c4bbd977a))) (q (q (w 0x2f566438dbe91af 0x37225ffc21507a5 0x2dec6d785bb16a2 0x3922617c3d50626) (w 0xa9c34583b30ab2 0xbf466c89ff195e 0xf5415a85f30bf2 0x1c4c5de83d703aa)) (q (w 0x28946ea8d1a98bf 0x664597835504ba 0xc441d985490bfe 0x257c153868b0c96) (w 0x2f5479e82fd19b2 0xf5415a8c2f18be 0x2f563898bbd10d6 0x37ac0a98d371bb5)))) (q (q (q (w 0x9f4119823507ae 0xbd4435827116f6 0x2ef438983d517aa 0xbb41798dbe90d7) (w 0x1c4c15a83d510d6 0x1463f480511f2e 0xf5c69b81531bd5 0x5f46ec471386fa)) (q (w 0x2c0469a81cd03a2 0x2ef604a8c7c90d7 0x2f5600582591941 0x3762617c12f0eb5) (w 0x64c7034c5f96de 0x2c454e800a98fb 0x97466d4a9d80d2 0x12ec59f4d35800e))) (q (q (w 0x36fe0c78c029b43 0x4cc69a8a1d03a1 0x1e9c046883e9bb3 0x392605381d29c5f) (w 0x3b8222ec2b108b9 0xad4506433b8676 0x3b566098da8941b 0x1a22725c2011c95)) (q (w 0x108469645758aea 0x39461098e509a5b 0x3072711c1e51c45 0x15241d94c1d86fe) (w 0x3cb6101876c9dc3 0xafa2bac6410ae9 0x7145d442bf86ea 0x3cfc75283130762)))))))) (q (q (q (q (q (q (q (w 0xf9c5bb4f2f80a2 0x3d2e4b184c309ae 0xf6a7bfc4890f45 0x3a945808b7f1b5e) (w 0x3cbc79f8051056a 0x370c15383d896ff 0x2dfc7528cf599ea 0x17fa5bfcf3f1e5e)) (q (w 0xc44332800b015a 0xecc1d88afd00d6 0x3ca2332c8cd0266 0x3cbe6cd864b055e) (w 0x3e465bf83d5056a 0x19a44fb89d91941 0x8e4188827104fa 0xf541d983b11d2a))) (q (q (w 0x3e446098f3d032a 0x8345bf82b507aa 0x31a46764ca180a2 0xdec1ba837f0c96) (w 0x32865bf80511942 0x32841ec8bdf1e5d 0x376a650cb7f056a 0xb547b14f2f9e7a)) (q (w 0x32866508df69f23 0x35e2725ce4b0015 0xc4c5434f979e7a 0x218c7c888589f33) (w 0x7547c8c8670f46 0x1441048d47041a 0xfac2194f9b8b0a 0x119401b81930f12)))) (q (q (q (w 0x23405f8bd50b86 0x218c41d82cb167a 0x1ac43c583d50f46 0x12ac2c6874d0e86) (w 0x2c047cd85f913fe 0x2dfc650820d03aa 0x1441048d470a7a 0x339c42c40378b0a)) (q (w 0x219c3d188630f7a 0x1e8c7af88628957 0x227c31986870bce 0x16343a389a510ce) (w 0xd6425585f913fe 0x2dfc10681d5006e 0x161402882091a8e 0x20ec23e8978806f))) (q (q (w 0x17d443388470f46 0x14410681d50be6 0xdfc7a84037806e 0x1442c28209006e) (w 0x308201bcb7f1942 0x1ac66e183d919fa 0xa2421b86df0db1 0xae422283f10492)) (q (w 0x23423184650576 0x2cf416a85c917a2 0x206c3d188631076 0x1aac3c58867108e) (w 0x27fc2c6874d0e86 0xcf47c885a50bf2 0x14465080370d62 0x2c8c6a34249856a))))) (q (q (q (q (w 0xfc61798d3c8513 0x320221bc37507ad 0x33bc1ec82fd055a 0x9241eb837b06fa) (w 0x2dfc01b85850512 0x8e2124c2b500a2 0x924144c8810ed6 0x8e2124c037086e)) (q (w 0x9241f8cf6707e2 0x92601b843700a2 0xf6c5c88ed31781 0xdc124837f1826) (w 0xde5bf85851942 0x1994124c5471445 0x168c34483d508b6 0x4cc6cb8f2f0c96))) (q (q (w 0x37dc1068f991f2e 0xad40288b7f006e 0x4cc2d08d42888b 0x11142c280510412) (w 0x4cc64f8b7f006e 0x11142c280510412 0x37aa222cb7f006e 0x178c6d445c9964e)) (q (w 0x17266cd85c90466 0x2c9c1a88d411429 0xd443078c848bc7 0x3b542f183751af2) (w 0x16846a185c90bea 0x4cc22282090b0a 0xad45bf803700a2 0x3a52222c4450be6)))) (q (q (q (w 0x17260998deb032a 0x233467984710a05 0x1c00480ef01e6 0xdfc1a885c9063a) (w 0x8346098f970266 0xc747698d92863b 0x11141bf8c1306aa 0x2dfc2c282b50412)) (q (w 0xc7602880370266 0xf641578ad71675 0x10dc325818d07ae 0x28741bd8b6e831b) (w 0x111609981d11bb2 0x11145c583f11539 0x7340e88437031a 0x1a462f418d8266))) (q (q (w 0xfc609981cd03a2 0x189c3438cd907b1 0x2c59f802b06ae 0x7340e8806915ae) (w 0x11161f8837b0266 0x111425f8a271a69 0xdf41bd8133031a 0x10dc11c418d87e2)) (q (w 0x63444083f106f6 0xdc18e83f106fe 0xad42c2805116fe 0x844028c851006f) (w 0xc7628a87bc831b 0x235a1f8cde70fcd 0xec4143816d1e6e 0x218c2fc8caf1b86)))))) (q (q (q (q (q (w 0xc4c6b78a550b42 0x1fa415a8f3f1b36 0x6347528051044a 0x6343f445c983aa) (w 0xaac79489f88bc7 0x199632583b318d2 0x1ac62a6846914f5 0x27ac4fb8abf0b26)) (q (w 0x192c2b3819714ca 0xad436fcd9b0cca 0x1dae6fb85c900a2 0x1bc14a82ab1b55) (w 0x25e61898dc30762 0x27e65928f471629 0x15442a683151a39 0x2247a34a278c62))) (q (q (w 0x2a7628a8b1513f2 0x2c07780e906ad 0x35c403885a10b76 0x12bc2a8854d144e) (w 0x219c2b387bd153a 0x88c15a8979108e 0x1dac028821d044a 0x17240c681d50bc6)) (q (w 0x37ac0028138831b 0xec474a82950622 0x327434545c98766 0x17fc2f1c5671786) (w 0x3a9460983d5056a 0x1dae0c6837f00a2 0x27dc54ecbaf0d15 0xa1c629856716f2)))) (q (q (q (w 0x32bc32287e911ae 0x17e41658c1902da 0x75415a83d50b92 0x8444c7822506fe) (w 0x6343b58c1300a2 0x3dea2e4cdf71d4a 0x8442e48f3f06fe 0x1dae0c68051131e)) (q (w 0x1dac4ae858f1ccd 0x1440c6837f0b92 0x17265b78bd4831b 0x1dae52984a91b0d) (w 0x153a591c12f13c1 0x398c2ca4b2789aa 0x77c3c745778aee 0x2a6e54d87ac9677))) (q (q (w 0x22d62cb88b516d9 0x2cea5bfca8f0b31 0x2dc259dca9b03ae 0x3072296c5950a5a) (w 0x3d925c8c23504fa 0x3a940c68c1d886e 0x2f7c0c684370512 0x37146e14289831a)) (q (w 0x6341ec83d71e7e 0xc7442342898512 0x6341bd83d6863b 0x32162b3891698bf) (w 0x10dc01b88510472 0x636144818d18be 0x228a144c5670b2d 0x205a3b3cd190ece))))) (q (q (q (q (w 0x1eea40ac8150a1e 0x1f9262fc8450a2a 0x21c662b879f10e2 0x2dea62bc18d0ff1) (w 0x29146d18d6f057e 0x214264ec3130ff2 0x327479f4c9f8a1e 0x1f4264ecea5031a)) (q (w 0x366c6b74ca183ae 0x1e82673c3130b42 0x3a92679c85b05aa 0xc1c4c24ce799ce) (w 0x33f66a9835106aa 0x2dec16289a11add 0x16847528da30626 0x213a673cf3f19ce))) (q (q (w 0x8743dd87a11a1e 0x1e32687c2150432 0x1e9269ac5170912 0x32e63f58cb915e2) (w 0x34f628f8e0b0b31 0x75410882251971 0x350611a8e869973 0x2ad261ec37b1879)) (q (w 0x21346cd8135025a 0x213618985fb1752 0x3cfa55ac4bb0a99 0x32746738ea5109a) (w 0x2ea60eb87bc909b 0x2b42028c0510ff1 0x327625d8a2714ba 0x3e1a673c37b1a81)))) (q (q (q (w 0x31a41d783491b9e 0x376c11983d50bde 0x366c3328bfd0c96 0x315e4268c571a83) (w 0x1bc2d080770529 0x1de1898dc30762 0x3bea62bc84d18ae 0x213462b80771b3e)) (q (w 0x376c16089a080ef 0x31a40e382b298af 0x35e41bd864b0cca 0x7141a64d4387aa) (w 0x376c6d883b1057e 0x350c1e882df05c6 0x218c3b388669a87 0x217c687885a9b3f))) (q (q (w 0x69434585e71b3e 0xb9c1658d470452 0x350c5978c190c66 0xd3407489a10522) (w 0x376c1d883d1057e 0x1dc17182df1b62 0x2a745bc49a1909a 0x27dc4d085e30ace)) (q (w 0xafc324834d01d2 0x376c60c8db10762 0x1dc1e882df05c6 0x389c42542bf909a) (w 0x18cc3a1889f0f16 0x3dbc4ff86890b1a 0x2741148851034a 0xd640ea8d470016))))))) (q (q (q (q (q (q (w 0xf4603480851bde 0x17f41e885671ed5 0x8e43328c690566 0x35e41be837b0c96) (w 0x21346a182bf07aa 0x373c50942bf80ee 0x31a41d782b30692 0x35e41bd864b0cca)) (q (w 0xace2fe8c5707aa 0x1dc15982bf1839 0x2b1411c42b3909a 0x16845a882c5051a) (w 0x17dc15983131b86 0x214203bc84d00ee 0x1dc6fb42b3844a 0xf462b38a26857f))) (q (q (w 0xdc15f88510b42 0x178e03b87f9109a 0x178a324cb091575 0x87410886490c4e) (w 0xdc1ea8c1910a2 0x178e42682bf0ff2 0x2d3c09982110b7d 0x12ec1e845bf8b42)) (q (w 0x214410e85a107a3 0xdc2f1837d0b7e 0xafc03b87f9031a 0x244c2cb45bf909a) (w 0x2d3c486891f0a3e 0xdc2d085ff10a2 0x16fc15f87f9031a 0x7ac3c8451f909a)))) (q (q (q (w 0x16fe59d8a9b0f8a 0xb2400584af13b1 0x7140e4812f09de 0x92c39a83550206) (w 0x211c11c874305c6 0x8340ea89ff0b1a 0x8441048d4710a2 0x3a0c2fe8b011aa6)) (q (w 0x213415f851f0b42 0x12ac42841c587ae 0xdf41ac8211041a 0x7141ba8987038a) (w 0x1fb43ee41c58a3e 0x1f947b187908957 0x143c42945e38fde 0x2c3a332c86d1092))) (q (q (w 0x2a2a3f6c1d506b2 0x21441f7884b88f6 0x26141aa49879076 0x4243de837d1aa6) (w 0x1fa442c89870206 0x168474181d5108e 0x327c42349a190c6 0x26864d0886713b3)) (q (w 0x2142a98d770591 0x27e4171824b02da 0x354c257823914da 0x159c3f68109144e) (w 0x219c42387e90f7a 0x8744268e8303aa 0x26842d082250446 0x147c0e282bf0bfa))))) (q (q (q (q (w 0x219a3f6c84d00ee 0x88c3f689f9863a 0x213415f85fd1342 0x8e20e2c1c50a3e) (w 0x147c4a287ed9a7e 0x1fb20e2c1c5086e 0x289a3f6c945086e 0x27fc2ac8219041a)) (q (w 0x21440ea858d0b12 0x18cc32b877f11fa 0x216425d8db70b8a 0x7142d0807710ce) (w 0x218c28f82bf0bfa 0x30fa4d0c51f0fda 0x354c704842712a6 0x13fc1a4834b0812))) (q (q (w 0x12ec6368db9112e 0x168415f85fd1d06 0x1414426851f038a 0xf4415f44099342) (w 0x21340e285a100ee 0x1fb4204821d0422 0x87465c41c58a3e 0x8741e88df6857f)) (q (w 0x21340c685a10422 0x262c02880770ff2 0x1de0e285f7038a 0xf641eb8cf51bb5) (w 0x350436f41c5886e 0x1026028884d12f2 0x1c458244379bee 0xf442a8854d0b72)))) (q (q (q (w 0x10dc1e8c4bb0ace 0x87420487f9031a 0x14442680770422 0x12fc7c78cda8813) (w 0x6341e88133088a 0x1dc20481c50ff2 0x636426843700a2 0x165c1ec86150d15)) (q (w 0x144204818d0afa 0x17cc03b85fb109a 0x79c52c407780ee 0x18b426f8542831b) (w 0x12fc5f38315025a 0xf461b8888e838b 0x10267a68f4f0fbd 0x1e6212ec27504b9))) (q (q (w 0xdc43de41f983f2 0x2dec1628a9084eb 0x29145238da31ade 0x2e846b744378626) (w 0x293a222c3130b42 0x111228fc313147e 0x3de400581390322 0x3cfc75284370a3e)) (q (w 0xc542608c5c8dbf 0x21361008c028fdb 0x2c5b7893f19b5 0x2c0cc844492f3) (w 0x161475281c51317 0x22e42a641c58dbe 0x71479f46df8aa2 0x75408f8d84838b)))))) (q (q (q (q (q (w 0x268c49f8b9e9173 0x81c4ad41198232 0x26866c587e8927f 0x3a9421b81191315) (w 0x28454f4119838a 0x46608c8f3e8143 0x1fa20e2c0771059 0x124c239498b83ba)) (q (w 0x155c2a984f91292 0xec24d1c099087e 0xe047534a278622 0xecc1478ef8947f) (w 0x2cf41b8878c9537 0x388a54fc5c5111e 0x1eec3d087e706e2 0x1afc0e04a9f953e))) (q (q (w 0x11ec04988c7158b 0x179c3464b0185a6 0x216413a888e960b 0x2c3e0e287f91613) (w 0x2b12597ca270015 0x34d43c688c70112 0x3242463c51705a6 0x33dc5874ac587ee)) (q (w 0x2cee0bf8540961f 0x7d40fd84090f56 0x71403b8b0f03aa 0x74c67d8b2e961f) (w 0xfbc5504b9f823e 0x10fc423883b08f6 0x2c440048c95086a 0x20e2550cb0f024e)))) (q (q (q (w 0x2a843f38b01192e 0x1fe408181271622 0x240e28b0f173e 0x154c78686e69543) (w 0xecc1438073056e 0x223c1ac83550476 0x71455087f905a6 0x664550cb2f10b2)) (q (w 0x1624267870e973f 0x1bfc3a188a31d9e 0x1afc2408485111a 0x2e860de8aa70d86) (w 0x2a865508b9f1d2d 0x3254580843f1069 0x49c08f8b110fc6 0x17fa5cfc0090206))) (q (q (w 0x2d6a60ec1d3014e 0x25245adc381009a 0x154c25a85731536 0x240398c9515ba) (w 0x3c2c51f822c987f 0x39454d8a3f8702 0x30e442384ff096a 0x147c60e8c3f076e)) (q (w 0x1fe42c28077173e 0x141458781c50232 0x3c045978aa10a1e 0x7544d08b0e9543) (w 0x26860e28aa103d2 0x2c3e0c881870f89 0x2c3c36a81830f89 0x2a840fa81e91342))))) (q (q (q (q (w 0xf3236ac863038a 0x2c2441646e18dc2 0x161403b81331a8e 0x330445349a18ff2) (w 0x2cf43cc89a3104a 0x1ecc3ef85c50a2e 0x1ed2453c1031056 0xdc43d689a31602)) (q (w 0x2a860818a9f111e 0x231c58089a31eb9 0x231e08185170f5a 0x1f9c4d18b011071) (w 0x229c4638a9f1542 0x46403b89a10272 0x229e08180090ff2 0x15642b98b430f1d))) (q (q (w 0x1e5c3cd843f0aa6 0x12bc2ac8ac2918f 0x268e2ab85531343 0x143c54fc585130d) (w 0x143c4d1843f10b2 0x40c4538127108e 0x20ac4ca83cc914f 0x1d1c38389a510f2)) (q (w 0x154c2ac858b0e9a 0x1b43c989ff1926 0x1dc0e98095014e 0x21e65fb86088f27) (w 0x286c2c48b45108d 0x37dc257855907d6 0x2642ab855308e6 0x11ec463883b087e)))) (q (q (q (w 0xb4c59e887908ea 0x12ec6fb48c78b8a 0x211c561c4ff1543 0x1fe446385050a1e) (w 0x15cc4ca86cc918f 0x2fac41c4b018ab2 0x2c042a98435087e 0x12ec14c4b0185a6)) (q (w 0x1414287884709fe 0x231c40c87e71602 0x1dc4538793105a 0xa6636a87f90232) (w 0x1e4e6c58a4b0f19 0x292c0fcc1f90f65 0x1fa2453c1d51b16 0x7f40f481fb0f26))) (q (q (w 0x1dc14c81d5105a 0x1e4e3f68df68533 0xa6614c86d50016 0x141428784ff108d) (w 0x47c0f787b28fdb 0x7540be81d10f96 0x3c9c3ef48c780d2 0x1eb45d087aa9603)) (q (w 0x1532584c88f06e2 0x6f425786bf1eae 0x49c42387e914da 0x322584c1031612) (w 0xd5412ecaad04ba 0xd6423a8b090f46 0x17144478b3d10f2 0x18c03882d302da)))))))))) (q (q (q (q (q (q (w 0x20b403481890326 0x216414c80770ff2 0x2b0c09387bc80c7 0x14142878517108e) (w 0x18e36a80631587 0x3bc0788c5d1bed 0x18c4bb8c610336 0x1eaa031c6d50532)) (q (w 0x1f120cdc17d023e 0x66c0e846d58312 0x1f1236ac6d500d2 0x1b544bc800b030a) (w 0x7540fa81e903f6 0x1dc14c882d00c6 0x261c42c406390c6 0x351c42389a3087e))) (q (q (w 0x74c4668103023e 0x2960318585014a 0xf3c1978e3f0999 0x18641ac86590796) (w 0x266411d8b8906aa 0x10fc4c342998b8a 0x16a236ac5851346 0x1b643a88245184e)) (q (w 0x197434a86a106de 0x1d143a9888d1146 0x20ea36cc5c50e86 0x11ec2ac8553087e) (w 0x1b624bcc58d0b12 0x15436a8111021a 0x2a8428146d592f2 0x1ef4093829907d6)))) (q (q (q (w 0x19741b886d5108e 0xad433d833d0b8a 0x1d4c3a687070012 0x25e43a2888d0e86) (w 0x2b0c41687e910b2 0x46403b80a518ea 0x12dc31640a580c6 0xa662fe89868233)) (q (w 0x43436c8ed90b19 0x17f414c87e90222 0xcf442382b50b0a 0x40c0938cf88223) (w 0x1fa46fb84bb0276 0x6640c980710bfa 0x44214cc0a500c6 0x64c14c88470a1e))) (q (q (w 0x29402a8077105a 0x1e4a052c85900c6 0x446052800b165e 0x8ec1ac859d0ef9) (w 0xd5c1a886310c66 0xa662e28df70c5a 0x18b41a88633155d 0x19dc0c2885d132a)) (q (w 0x1fb414c882b1032 0x3bc07480f1032e 0x1dc05281110016 0x7d40f487c4814b) (w 0x7a441641119602 0x154214cc7e9030b 0x7ec3d544b78ae6 0x22e4463817d03ea))))) (q (q (q (q (w 0x60c08846d58012 0x1b6660188f68307 0x75436c86d512ed 0x18c03b80a50532) (w 0x6ca031c86710c6 0x130431840a58666 0x139c0d946d5862a 0x1b660ff8d8a89cf)) (q (w 0x1df603980091929 0xeca3f6cced165e 0x1a223becb2f0efa 0x109c0b3485d866a) (w 0x1cc1d948b98846 0x155c4bccb2f11ef 0x28fe28e8a3e930f 0x1e8a4bcc9790aa5))) (q (q (w 0x234c51f822b0196 0xae408182cb05a2 0x23343f480931d82 0x20b4143806500d6) (w 0x1d341d986c90d56 0x2a6c2ac85850b12 0x145c5ad87bc91a7 0x20ec08088d30a0a)) (q (w 0x325454d85f5046a 0x1dc59787831292 0x15ac2b987f900c6 0x25e42a28ea50ade) (w 0x18c2fb8df7130e 0x11162228f3e91a7 0x128c12e8e8b09e1 0x196c1ac8f3107de)))) (q (q (q (w 0x1d143c58735111a 0x1fe428785890e86 0x145c537425d90b2 0x49c3f487bd1f1a) (w 0x211c70388cd0206 0x19c21f883b04ba 0x329c005863300da 0x155c31485590ae6)) (q (w 0x1fe42d0855114e6 0x20ea033cb110f26 0x13b41f7825d8bea 0x15642c487430e6a) (w 0x12c21944a38aa6 0x17b45e948cd8bb6 0x233411c839b1576 0x1fa40e9811f0a7a))) (q (q (w 0x1ce43938f311c26 0xfbc75084ed08ea 0x10f43c4883b081a 0x3a0c2c2806d087e) (w 0x128c2a284350ff2 0x216425784bb108e 0x297c222806300ee 0x211c287800b0b42)) (q (w 0x2c443c980670976 0x17dc469844500c6 0x157c3e5406780c6 0x3c0403344459066) (w 0x22e420544a39bee 0x3bc0788630919b 0x12bc2ac854c91a7 0x1cdc3a184ed0b12)))))) (q (q (w 0x24c0df86c30d7e 0x5b403881930fd2 0x216441d83ef0016 0x143c03380630bea) (w 0x1fa24bcc7f9108e 0x16243a686c9037a 0x288c081812719ee 0x153464e85590ade)) (w 0x29dc00580710312 0x5b44bc84bb124a 0x19c25185a111a6 0x33c0630bee))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(10,123624987840968476690931730),(14,846849518089030855946956030024),(27,106115153797167),(31,62870636635062723996123271),(37,954875282531164297),(40,123158255820974),(44,91284893901607603404111910),(45,12323911273100780077126),(49,9150666050926625734753),(51,74961887142613322434355232),(59,16644579511),(60,6383294111765882896523),(63,4787153802219367304919365920620682),(64,76472675432724834878128272),(80,788217356233130129),(82,8117382642381584810124),(87,69520872336584250657857686),(89,927837191354318991),(90,963870386419859607),(108,6937411062853300203674309803769935),(109,34456525915544701768908806),(112,534854176828936409132123234440),(114,116560246309013),(136,864778000343506977),(139,842260551761551502),(140,1099011914171326642),(157,968389380350853254),(159,55616823422433217888854151),(188,2139948428184489377798),(193,475425498197522270584937652257),(194,105559626096671),(198,12987016787981636984849),(205,55314223010125689078906904),(211,121508115734677),(221,2089306092920087586909012038434833),(226,16644497472),(252,7084234350619175419937),(280,222104838832168),(287,31131758528153741401669642),(289,8855274904080005603375),(292,995413728840343702),(301,1035929631336022183),(302,1974350),(314,83571004416057),(324,139103322112160),(332,105563720261665),(338,32946327979816185804161037),(345,106113677795424),(351,708174246322318525155548987471),(383,1080969475564880016),(384,6288294749438710112992674367979542),(388,828762948898070675),(398,117657945710681),(406,7626493056676983223126425174900808),(413,134700644655253),(455,136902151102633),(457,136901614207129),(476,11806208973589042167833),(488,299615645461891771488432029721),(496,216059672625224),(504,8486430102296889712670),(506,827042477460455760500823244872),(515,119310837670039),(516,864778000075071521),(539,9298276039460415529135),(546,9298023790046486437952),(553,111611974123661),(554,114912522731674),(558,130302598029450),(565,8523418197380820164758),(566,7933032281490435760271),(582,1121520016837714127),(583,116562259992721),(589,123709286916241),(591,132506252378321),(597,133053390503966),(598,12987016787981905813536),(603,139102315061402),(614,931043344219167655751412285492),(627,9039895505144227512460),(652,123709622509772),(653,136903762043084),(654,119311441690777),(655,73450729886136376067539078),(662,1085491220019675289),(663,136903761952921),(669,75264635291046463315312792),(670,1117015867454570648),(672,102815075917978),(673,74961665925842512922214550),(682,1139547057717362845),(688,4575211411229903487004),(694,14832697501),(698,139104530211029),(699,1013427024885424268),(701,1121520016233332893),(725,108202698242195238399959087),(729,8597223194669492920498),(734,10552186154348875866134),(735,711654513233231905),(740,8523224525001301680266),(742,36271648864101102147436584),(743,1121528813870317752),(753,41210611520316187947307356373102362654),(754,1117024664621359272),(756,4575283464424284061736),(778,15906513073),(781,13208395741161340067878),(783,1819518576525467666),(799,1121529913448792245),(804,8486331036855090684078),(805,1139547061408858292),(807,9298262511619103187123),(810,108203325431494843432378406),(818,9150666047630171045977),(822,1121530463204868153),(828,224308694499386),(832,37783396393906147640672288),(840,213856219643910),(841,100615985488010),(842,216055242899462),(843,33853797224871843798024232),(844,1292558934397468686),(845,213308745809960),(846,4316799350066922192914),(847,222652312666118),(848,224851335921670),(849,224853617901608),(850,3449143),(851,3023169),(852,3514655),(853,3547439),(854,3318025),(855,3514641),(856,120960373629132),(858,3449113),(859,3514649),(860,3547417),(861,14206428078128464511811598),(862,3416349),(863,3383583),(867,9187573042176412975271),(868,3547423),(869,3187015),(870,29319845722916825407553568),(871,11142297321521979711530),(872,213310893555784),(873,6125540256393235927987932551790632),(874,133605830877331),(875,164380478373928),(876,824246153520562329),(878,3350823),(879,120960373112966),(880,19647258394225192691089440),(882,3481903),(884,34155991687194967395319822),(885,3186995),(887,87421443252359),(888,3055923),(889,2892087),(890,299601136580997818180438376462),(892,3547447),(893,3350841),(894,136355885244595),(899,3547457),(900,62871706699349633019265160),(901,3099395317538511470598),(902,3318087),(903,222656742391880),(904,220457719136328),(905,75264192429558412059443353),(906,224306009833544),(907,3579060201952221806617),(909,36573289955642605348159528),(911,837771247530205330),(913,34156139369251542462447686),(915,3481935),(916,255041945181199821217651351566),(919,3187027),(922,3383639),(923,3449175),(925,3514711),(927,9150593986187239162008),(928,126455515504777),(932,279807093454708262015361998880),(933,824256598411174023),(937,3383655),(938,3449191),(939,3481959),(941,720663361621205127),(943,1099011915244781735),(944,11806425149669892284448),(945,11806208973589243494429),(947,36574286196933771584536624),(948,16980344949),(949,5030631860934444735308793803636880),(950,87971601817742),(954,7896026202252887867535),(956,1697978562063826976),(957,102816284000428),(958,8929188004812299649158),(961,14161502355),(962,1950094376806252576),(963,100061396852759),(964,1139544309810544779),(965,3383631),(969,126456320942227),(987,963870386016215063),(1001,8486340030308973068315),(1004,9150404801458388541468),(1014,73147908135422359061610630),(1017,6715398548333900587023),(1018,105558351282222),(1019,8264925050529462878257),(1025,963870386419859479),(1034,8265105217604838694970),(1039,16913416378),(1043,8486466149785069477952),(1057,1008923974476701785),(1061,279803768576640410460558196758),(1062,6752224489640446550161),(1067,138553499009120),(1070,139102986346675),(1072,138553901662310),(1077,73449032767654550889013386),(1079,9298239962829606625341),(1080,1008893188419747873),(1082,12322934001327489499206),(1083,14832836817),(1084,34155991763778153507848224),(1085,11142049619144025038865),(1086,1445673074652561422),(1087,1445673074652561430),(1088,132504104575136),(1089,9150621011627119288416),(1090,3088695),(1091,871584749913088801011032358944),(1092,1292568830941724704),(1093,12550815771),(1094,3449209),(1095,299615645461891771489036132384),(1096,1445722008624889912),(1097,9150593986187708997784),(1098,1292599621294161976),(1099,133605160050886),(1100,3383599),(1101,3088671),(1102,299615645461932312132019552281),(1103,36574286124865180886564896),(1104,12654903332112488210463),(1105,13872496542763753201752),(1106,2892063),(1107,475424289308591641050827194401),(1108,100617260548153),(1109,118761685926023),(1110,36573843430029008950460454),(1111,8855148803293056737310),(1112,1117024664621293736),(1113,111610229284998),(1114,73148314112429463764107424),(1115,7084261359569871495198),(1116,7416487435122425118868),(1117,1589837196700614712),(1118,51683312953622706023219214),(1119,101167352135703),(1120,100617260548135),(1121,968386083359498375),(1122,1008911880251637793),(1123,475424289308596144650454564897),(1124,1094477525801844870),(1125,1013406134097330321),(1126,569517102945257196904988704902),(1127,11437526296992653131814),(1128,1135043461982617785),(1129,133605830647955),(1130,36574175493949131160223792),(1131,14508844018487257410519054),(1132,11179569179656989171726),(1133,837771247731761298),(1134,139104596893867),(1135,220455571390504),(1136,995401079087431744),(1137,1013430876934512793),(1138,123709823385754),(1139,1139547611231568050),(1140,19647258394216945615552526),(1141,106115288629401),(1142,1013424278857834649),(1143,842267148361449518),(1144,842273747377537158),(1145,968361891486441614),(1146,968361891486449817),(1147,111612980838539),(1148,8892199937223676919961),(1149,55314591967526261657600136),(1150,3514721),(1151,279803768724178326555694850080),(1152,1085491219751575712),(1153,1292586425543950368),(1154,10537361542),(1155,162183602864200),(1156,3099395317540793450536),(1157,123709890896079),(1158,1139534415280070816),(1159,1013430876666159264),(1160,1139534414675706009),(1161,139103322218696),(1162,130305081319584),(1163,1139531664957218976),(1164,139102114128026),(1165,1445681871819423758),(1166,113810124980367),(1167,123709286916303),(1168,1013430876330262681),(1169,87421577478278),(1170,10671579270),(1171,3383607),(1172,36574286156372784414244886),(1173,1445722008624758840),(1174,2629943),(1175,19647073926779507122053142),(1176,2810167),(1177,1292563883072208918),(1178,9335065930524431892640),(1179,2810143),(1180,26599578080260235488083990),(1181,4464634531228745654297),(1182,2547999),(1183,842260551761551505),(1184,1292563332980850710),(1185,2810191),(1186,106114617548960),(1187,1040432131183337622),(1188,16980353224),(1189,9150593984536427307062),(1190,123709890961608),(1191,9150593972441799458873),(1192,932347937941610635),(1193,106114953126063),(1194,102815008776326),(1195,788217906391629963),(1196,87971601784979),(1197,842261101920067731),(1198,1139547611231617208),(1199,869297544769192109),(1200,102815008735374),(1201,115462546604170),(1202,788217356300238987),(1203,842269348257251467),(1204,132504104665263),(1205,1859791),(1206,113813077770374),(1207,1139547611231699122),(1208,842273747645841542),(1209,19647258394225192422604814),(1210,118208238706835),(1211,87421577412742),(1213,1589814654229069838),(1214,9335174030110500782264),(1215,1139547611231748312),(1216,2744607),(1217,34155069304946488477171729),(1218,824257699600760999),(1220,1085473625149341856),(1221,86867928424477),(1222,123708011643033),(1223,123708011634841),(1224,26599578080260235488075790),(1225,120960373612683),(1226,8486340029205837258813),(1227,138548934615101),(1228,13208413754460270542886),(1229,19647110820264355939139598),(1230,1080959577744744497),(1231,14508844000472858901004302),(1232,66800936496604915538591766),(1233,61056435924611024069853206),(1234,3481969),(1235,1116994424628682904),(1236,11806208971939372072977),(1237,1089973926376145066),(1238,67706745705869212984213648),(1239,716158662750707862),(1240,1116998273120780461),(1241,968376735967305887),(1242,7933045819780329840790),(1243,12549775403),(1244,65289669010057027776749704),(1245,968361341193633926),(1246,118208171565207),(1247,102816753819802),(1248,16624574905800796888285198),(1249,7121280982050149761170),(1250,1918659564040838266886),(1251,13872496542762679066649),(1252,4464548965583463874585),(1253,105561236906039),(1254,136352327213111),(1255,19647258394225192691040270),(1256,4464580488031405129753),(1257,9298167940976341516444),(1258,1116976274834137143),(1259,120960373448863),(1260,123159664599129),(1261,85222285721734),(1262,13872496542762075086873),(1263,108202661326189092844003375),(1264,932333094467453063),(1265,11806461178466844147744),(1266,13872496541113814548536),(1267,139102315430088),(1268,113260436381843),(1269,1117027414004408500),(1270,1445686270402904086),(1271,19647258430258388293386262),(1272,842268799373885578),(1273,16979501149),(1274,133605428256915),(1275,1103514963975757970),(1276,136353804386393),(1277,1103514961828012178),(1278,15680871994312706621488),(1279,1080977169931051089),(1280,1089971177395691666),(1281,4206235996809310306322),(1282,1013416029702013078),(1283,1139543211977146575),(1284,96217938935951),(1285,100616656593031),(1286,1080969473349263407),(1287,1116998270905163831),(1288,932336942758183047),(1289,8486470663288824971407),(1290,69521167673662056447795350),(1291,7969961830324536705174),(1292,1013428127551529110),(1293,133605092835482),(1294,599232499111764944048062873743),(1295,1585388571379564576),(1296,118211594215559),(1297,995413729243398294),(1298,936862535503896711),(1299,102816619380883),(1300,114912791191690),(1301,134704738697353),(1302,968389382498336903),(1303,1013430876397363357),(1304,16624574910307145563291670),(1305,136904298930380),(1306,1116998273120706712),(1307,1013430876330262673),(1308,15101305032),(1309,13872496542762007986201),(1310,9187577558973267247304),(1312,8486326530506415587462),(1313,8855306449626147848336),(1314,1859759),(1315,134156727500975),(1316,9150454355355659141272),(1317,720663361889640587),(1318,8539496118570289373311757392994342),(1319,1094477526070509718),(1320,123709555318944),(1321,9150598488137598763160),(1322,1974499),(1323,123709823721632),(1324,12987016787981636993041),(1325,133605160050838),(1326,133605831188693),(1328,1013412731167121555),(1329,12986944727638752886809),(1330,16980541665),(1331,136905573990569),(1332,118211594494102),(1333,1400655221998616608),(1334,26599578134303431016529942),(1336,76171514204269011489185942),(1337,14094540954),(1338,10551929440923711389721),(1339,1094498968359362743),(1340,1013430876196315281),(1341,120960373604556),(1342,16926990841650492131688462),(1343,11806618837439822102560),(1344,614086269569752754112901161119),(1345,36574286084320138514333728),(1346,8855450584058294812829),(1347,12550815903),(1348,1544788004408262688),(1349,29319698144468883111936022),(1350,106115221397657),(1351,123709622419609),(1352,134702725243050),(1353,12953518113),(1354,1950089428668399638),(1355,10551803340134145040406),(1356,133605831123122),(1357,842273746907775115),(1358,139102986584269),(1359,510065452140446963264997556246),(1361,1292563883072307222),(1362,26599578134303431016497166),(1363,29319698112917294823981078),(1364,13577312604388730871887),(1365,26599578080272879938953242),(1366,1035925232752582790),(1368,24181431311140196295327758),(1369,8486475169637500305608),(1370,133605428486346),(1371,13577312604388260962352),(1372,1121520017039089872),(1373,8486331036855090659496),(1374,10551929453568162258970),(1375,130307229155533),(1376,37481017459623294560436276),(1378,9335020891779043483802),(1379,1094498966614499475),(1380,138555109621880),(1381,1121530463808970968),(1382,9335174031211086110920),(1383,623997044361407791257462669479),(1384,9298276039463033012434),(1385,36574286156395326617550880),(1386,75264118786712700272099528),(1387,87420973490319),(1388,29319845686895725909377038),(1389,1859751),(1390,115462278439051),(1391,11437373169657520209951),(1392,36573843362462369485094944),(1393,1139544312227045589),(1394,102816283877533),(1395,806232304901111955),(1396,1139544861982859464),(1397,100949475365906288218857546),(1398,1040450275608510671),(1399,36574286084320138514137113),(1400,10551893412126692425745),(1401,279794095952431733781381193750),(1402,23879015370781403396653070),(1403,1292595222710714416),(1404,1085491220019650705),(1405,123708816728209),(1406,95669055742095),(1407,61357154665405053803905041),(1409,118209782145162),(1410,139104597278829),(1411,1040449724778430602),(1413,14765211731),(1414,12618563786719705128982),(1416,133603213631642),(1417,1121529912979284173),(1418,26599578134303431016529945),(1419,131957301805227),(1420,1950094376806318112),(1421,136902151184556),(1422,16980287642),(1423,12953452601),(1424,12618009843415447429145),(1425,932345738918355079),(1426,36573216146123571549315086),(1427,990911229328965786),(1428,13873091075089707499576),(1429,15201256648396795215928),(1430,12655605966224877092920),(1432,139104932823253),(1433,86446313615642172389064735),(1434,14765604891),(1435,10552235715936553009183),(1436,34155991687204313848217632),(1437,102815075917981),(1438,34155991763778151293124625),(1439,118211594018951),(1440,1139544311555858642),(1443,972895731106177177),(1444,139103053611165),(1445,132504104468625),(1446,74054676273597726984421512),(1447,1139544311555875029),(1448,1139544311555596466),(1449,103375628089503363965288518),(1450,1094475326778867880),(1451,116008611299462),(1452,213864339881990),(1454,1094501167382618295),(1455,626431815611830702781243973664),(1456,12550815901),(1457,869289297358069913),(1458,29319845686869884500394006),(1459,1396214294534086678),(1460,1950157048700657686),(1461,118207768879242),(1462,1089992070465749194),(1463,828762947488833683),(1464,1085491220020101280),(1465,1540347076943732806),(1466,97318457401499),(1467,990905181410640010),(1468,8929215041255417430220),(1469,1094477526137757862),(1470,37481017459623292949594152),(1471,1013424279059169433),(1472,972895730502123655),(1473,136902150979737),(1474,136902151168176),(1475,1139544862318362829),(1477,8929264565456209174663),(1478,1085473625417654288),(1479,86446313061697219199238175),(1480,76171514204247570341306537),(1481,41875732786451682312077987517155360936),(1482,1121523865061171353),(1483,133605428011155),(1484,626472924366146514227314466984),(1485,139104932823221),(1486,3579060207452397232153),(1489,1121523865061089449),(1490,1121523315305275561),(1491,65288746528717261354746001),(1492,83565098557469),(1493,1445708812606111776),(1494,10551785325185745502233),(1495,15906521293),(1496,1139547611231625431),(1497,53199119357155448965939336),(1498,13556752411),(1499,1121529911972421813),(1500,139104933011692),(1501,139104597450925),(1502,87971601719435),(1503,932332544577454225),(1504,76473745663680668939780273),(1505,1089994819244777677),(1506,9335174029561080512725),(1507,134704336044232),(1508,1139547609688015048),(1509,1121530462131069129),(1510,102814673199251),(1511,716156463526068362),(1512,34156139337730741036646417),(1514,8523224525001234464906),(1515,1842034374364004401),(1516,123624471480745503006031904),(1517,10551929453568162258958),(1518,106115221397649),(1519,136902151168160),(1520,121510599155912),(1521,1585381974309830744),(1522,120960373383315),(1523,1094493471136735379),(1524,1121529913046376658),(1525,279803768576604378913216659487),(1526,1094493471136465043),(1527,1117015867454570701),(1528,133604757094517),(1529,139104530170069),(1530,869291496448450713),(1532,12987052816778589241376),(1533,139104395952333),(1534,9335169527061635563692),(1535,869295894964707481),(1536,1094477524124123270),(1537,824246703410593939),(1538,10551929440923711381518),(1539,1139547609419407541),(1540,1121520014622720153),(1541,1139547610023592096),(1542,16926990841650492131713038),(1543,139104530170037),(1544,132504104632497),(1545,139104932995265),(1546,1139543760994525341),(1547,1121523315305357481),(1548,139104597442737),(1549,9298280542513306992820),(1551,824246703410585742),(1552,97318457401482),(1553,116009685147786),(1554,972895730904776839),(1556,716152614832693382),(1557,4612122915974116933661),(1558,1116992773347090489),(1559,824246703410520199),(1560,102266796220470),(1561,1842004685268148230),(1562,123709890822301),(1563,1819489987075645487),(1564,12550750365),(1565,557138609431271579060576419984),(1566,8929264569304701395113),(1568,614086269680446730454357508248),(1569,133603213615274),(1570,34155733468823776722681870),(1571,869287647553724561),(1572,106115020095641),(1573,106114483224721),(1574,133603213394067),(1575,36574175471422335722389542),(1576,1121529913046163637),(1577,12550750355),(1578,85221950218374),(1580,7933036814230610911367),(1581,139102315413658),(1583,8486466127797655748697),(1585,968374537145409671),(1586,98416425255046),(1587,8966135548799832473746),(1588,130304208887976),(1589,8486470661086043594886),(1590,133605831139506),(1591,133605831139509),(1592,18438037404183536125165574),(1593,8966135551548611543186),(1594,102816082509963),(1595,11806208973588706598929),(1596,968391031765778567),(1597,788217356300238983),(1598,1094492917622554763),(1599,1896045683048497174),(1600,1139498677326553228),(1601,1040449725651321031),(1602,1139534413736288416),(1603,132504104665261),(1604,128107534688406),(1605,1445686270402904102),(1606,139102986543307),(1607,139102986543258),(1609,139101778206877),(1610,73147908202978552159813771),(1612,963870386017198219),(1613,13873054991866326212696),(1616,8264843959342521901081),(1617,1089992620221554834),(1618,8486511180284925698087),(1619,1139544310079357082),(1620,139102986543277),(1621,1049465171377447046),(1622,1035947225669755014),(1623,927828394320977935),(1624,13577312602188029493265),(1625,12617969311018801094687),(1626,106115020071065),(1627,7600896314770914394139),(1629,12987070831177165439005),(1630,26296202859679909463449614),(1631,12322934001327489499150),(1632,7600923336362504347663),(1633,16979435613),(1634,788217906391621767),(1635,842272098110234792),(1636,842269347921674374),(1637,9298276039463032791218),(1638,64987511270063823201181838),(1639,36574286124867380446691360),(1640,13557522579),(1641,1121514518809747640),(1642,65289410570967669760229511),(1643,139104596877450),(1644,8855504605810728960144),(1646,1089998668676251814),(1647,102816753819818),(1648,8264857502583775559738),(1649,1013397337601654926),(1650,102815948431406),(1651,8929093428670369226921),(1652,100949106403997718168330257),(1653,12986944725439192760337),(1654,12550750367),(1655,702645114417979425),(1656,510083890325488161882828259462),(1657,8855473062466562695215),(1659,83571004678233),(1662,7121285486749557317782),(1663,9298276039463033053394),(1664,98967926169768),(1665,101716906614955),(1666,7600878270131204579382),(1667,139104597442732),(1668,1139542659536691372),(1669,55617118610871343442477204),(1670,1121502421899878560),(1672,65289927304997658451706002),(1673,6494042137350181625991),(1674,1080992019110371495),(1675,9187577558973266985127),(1676,13577348635934797389872),(1677,16980476104),(1678,7490215850328657715346),(1679,6899915549015916511403),(1680,1085491220020134100),(1681,75264487577461392254812304),(1682,132505379938449),(1683,120960373448861),(1684,1121524415823773900),(1685,70124486651089690659840030),(1686,497712046973484638866670493838),(1687,279803768576604364068803043350),(1688,9150422813659485626426),(1689,9150404799260976144438),(1691,1121523865061171383),(1692,136902150955161),(1693,1117015863091470423),(1694,1094498418939207840),(1698,1080981022584717456),(1699,1117015867252736089),(1700,1103483076057931942),(1701,7932924208295196156042),(1702,1013425378637856907),(1703,8597218685024632193230),(1704,123159664853081),(1705,106115221545133),(1706,8929061902373466046630),(1707,1085491218744606873),(1708,16980533461),(1709,255044967790932805512935505942),(1710,842269347921715334),(1711,8855364996965891448886),(1712,123705796829338),(1713,1013428127618662560),(1714,12987016787981637378080),(1715,123709890961623),(1716,1008925627905581208),(1717,106114214731921),(1718,9150454355355390812312),(1720,837756402579759239),(1721,10335526995),(1722,64987511229527029246443655),(1725,599232499111769452597506064552),(1726,1974318),(1727,101167351849095),(1728,824246703410618515),(1729,7084252339176946802713),(1731,74961702814824861019668632),(1732,113256610586695),(1733,824246703410593945),(1734,106115221414045),(1735,6789226074074862731402),(1736,8265069165717538734161),(1737,76473745663680668939780263),(1738,136354877808745),(1739,9150688575523980214422),(1740,6715326496793754263686),(1741,102816619602094),(1742,132504104665268),(1744,133605092352135),(1745,76171477315281164759933111),(1746,139104395952301),(1747,131956832059439),(1748,1139547061408899245),(1749,16980476129),(1750,106115154313361),(1751,73450729886136926427553966),(1753,9150548930945954291766),(1754,13872496542763753201720),(1755,134156727894231),(1756,133605160050823),(1757,1841989291971141638),(1758,120959836577949),(1759,100616052662419),(1760,7121285486199533084817),(1761,133603213631658),(1763,1094477526137757831),(1764,7121285486749356015784),(1765,1094498966681591986),(1766,139104597205147),(1767,1139547059328016539),(1768,76473708779200820958142636),(1769,131957301854380),(1770,136903225057464),(1771,75263934283211826116313222),(1774,8855148803289835233310),(1775,73146727512274246242238635),(1776,968375087236792467),(1777,8523238036351483216022),(1778,1504317179809021966),(1780,1013416030842986649),(1781,7121285486749557293206),(1782,133605092581515),(1783,102816082665619),(1784,8486430115490425069607),(1785,1139547611231748280),(1786,1523827),(1787,1982650),(1788,62263480176329581356335129),(1789,7896044219949998620695),(1790,927839939864903814),(1791,1008885483583037465),(1792,255032272593907155633241767950),(1793,86864572850191),(1794,9150620988537844391975),(1795,133605092442262),(1796,133606300901577),(1797,133605092892873),(1798,133606300901530),(1799,279803768724178316658479456278),(1800,12322780866295170981919),(1801,100949106358957323512569887),(1802,11437373169657520111647),(1803,106114684543121),(1804,1139544311555645621),(1805,720663361889624199),(1806,11806425149670160719904),(1807,11806208974138932191257),(1808,1121502422369714342),(1809,2398328957001978265617),(1810,569479017649395727332135919641),(1812,8855301948225745174700),(1813,869297544769233071),(1814,106114617442449),(1815,9150512881256066572303),(1816,972895731106341011),(1817,124806113878154),(1818,2064443),(1819,8744693534779314937998),(1820,1695790),(1821,1013416029702013070),(1822,7895918079570966880271),(1823,1679904787778666545),(1824,5111783787408652625982233968566452),(1825,36271648864101102483046444),(1826,102814740267142),(1827,788217906391629969),(1828,932332544376094859),(1829,716158662213771398),(1830,1121530462734844057),(1831,1013428677307007121),(1832,123705595469969),(1833,13577312602188029632529),(1834,1121529912375124149),(1835,1013428677642551441),(1836,97025631585535377879203872),(1837,9335174031211086291122),(1838,139103321718937),(1839,1013430876934668495),(1840,9335174030111306162393),(1842,123709823328401),(1843,139104933011676),(1844,9335174027911947329752),(1845,123708011618457),(1846,136904298963161),(1847,1121520016233693344),(1848,9187491980133442781341),(1849,62871263855890825760325768),(1850,1823983689688825871),(1851,1013430876330533009),(1852,1139534415280013472),(1853,1121530462734917785),(1854,1292559484488859662),(1855,623997044361407791257462661287),(1856,139104060121269),(1857,1139544311555612853),(1858,1013430876397731993),(1860,1121520017038999712),(1862,11806461178467179749408),(1863,9150512902143969075257),(1864,9298276030114096889970),(1865,96718529974000387191210001),(1866,869297544769151130),(1868,100063678832697),(1869,102816619585650),(1870,111225344855148633803726895),(1871,11806208971389213605905),(1873,26296202859679909463449626),(1874,2064626),(1876,113252852031503),(1877,15237406969485557424159),(1878,1121515067961442473),(1879,102816619380850),(1880,12987052816778924843040),(1881,9150233632238566301712),(1882,106114953125934),(1883,871584749912597875665628561425),(1884,10552357313124948500494),(1885,9298262516566905512115),(1886,26296534923593984359268377),(1887,83568722632727),(1888,10551893420373096783894),(1889,86441406191725022686732313),(1890,139104933027954),(1891,14508844000472858901004305),(1892,55916029138370894235951130),(1893,9335174031209408135340),(1894,931037304349329544275680493600),(1896,35365286342613526883942406),(1898,1139543762806513837),(1899,26599578134316075467399182),(1901,23878683284360327426474001),(1902,9335174031209743712409),(1903,9150404794861318774800),(1904,121509659500714),(1905,134702188167317),(1906,1837521980522823709),(1907,1585388571379499040),(1908,79167991570447),(1909,4316911943906366947368),(1910,1040450275608486038),(1911,6491118844266153468700924303376398),(1912,11843201539279130247199),(1913,139104127131760),(1914,240186664156269352916145717279),(1915,1040432130444902538),(1918,8117346603139205382289),(1919,1094477526070419595),(1921,9798991883),(1922,138551015956659),(1923,55617266144289887205113992),(1924,8117382631936224346265),(1927,34456636623030741790441478),(1928,62870046285209169762017416),(1929,623997043402050974995499638963),(1930,702640713217089569),(1931,1022417731935420554),(1932,1022572930636008767783925579855),(1933,131945757810735),(1934,133603213615258),(1935,16980476061),(1936,1396214294466838550),(1937,11437823592292419944470),(1938,9187573050425635963059),(1941,10551803340134145040398),(1942,106113543676046),(1945,47754340973899003872854030),(1946,139104597442741),(1948,79171347030045),(1949,1523837),(1950,1080963428250927248),(1951,2064570),(1952,106115221414041),(1953,8855364976073895190575),(1954,10551974491763392094230),(1956,1139544312495120556),(1957,8929188015255713890442),(1958,864774697848676383),(1961,711654513232846881),(1962,8486371569801828384942),(1964,8855473044873370263623),(1965,1103502869280702668),(1966,9150512885652569923662),(1968,106114483200145),(1971,106114483216529),(1972,1522279351851835399),(1974,711652313672720417),(1975,5030631862445306618696730487144504),(1976,54407565547911714012545164),(1977,86867928424473),(1978,9335151497817706037398),(1979,139104395567221),(1982,255042247670909137507758366745),(1983,79172421296209),(1984,111225640025575111036100625),(1985,1139542661885739180),(1986,8965959893569615552647),(1988,8486430081957669707854),(1989,990905727810945158),(1993,8117436673482283974801),(1994,1035937327380496551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573951,get4 s2573951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49e0fe81fb0f19 0x754453811f1496 0x75460181cd0016 0x7d40fd819a8947) (w 0x75403488c703a2 0x61c0c1419b8016 0x66c25141838222 0x1e620cdc1d51b7e)) (q (w 0x128e78a87cb03e6 0x19c03b819b0531 0x66e248859280cf 0x28ca14cc20503a1) (w 0x368c6e344918872 0x231e0f087b4914f 0xeda4bcc1931c91 0x190408c43b78522))) (q (q (w 0x240cc8c948233 0x28fe21e854c930f 0x2db2236c46d0015 0x17c452fc3e708a2) (w 0x4b60968c6a94df 0x2a8621e81990aa5 0x2abe3b082d31235 0x315251fca3f14f5)) (q (w 0x115c34540f181e2 0x247a580c5191587 0x10e428c4b09896a 0x2cbe08387bc961f) (w 0x2ce25a1c43f130d 0x15d448f4b4585ba 0x2e261b387bc96b7 0x15025cfc54508e5)))) (q (q (q (w 0x7c43c64541832a 0x1d6e098875a9743 0x2f4e1f384b914f5 0x2fde0f681f70f1d) (w 0x2fb2601c88f10b1 0x2e843d54bed8256 0x307664c81d29743 0x20a613c11d13c1)) (q (w 0x309c0054c3f855a 0x3176641889698af 0x2022630c3611011 0x8442ca4c6b9d7e) (w 0x324661a85949907 0x3fa210c42109f5 0xcdc08040e781ce 0x2e8264ac16302d2))) (q (q (w 0x283c3ff4ba197ee 0x2e265c48808992f 0x33044158e010ffd 0xa42804c9d8fbe) (w 0x76c3c74c9f805a 0x2ea43f44cb983ca 0x37fc3f24ba98faa 0x214266dcf6d0f72)) (q (w 0x33d63f48185830a 0x20dc41281fd0f35 0x33ee0fe87a299f3 0x1f52687c851105a) (w 0x20b469ac7bd03da 0x1ecc0eb87de9a7f 0x76c3ea41d78f96 0x75e0eb8d418fd2))))) (q (q (q (q (w 0x1ef26a1c1e10f55 0x31926b7c82d03f6 0x41c43f4d778262 0x33ec428487f9c3e) (w 0x1ee40fb879e99f7 0xbd46864127824e 0x11f44818af09af3 0x36162ec8ba29207)) (q (w 0x1c7a6cfcc290395 0x16c4314471f81d6 0x8742bd45b18cce 0x350e0ed8d429b47) (w 0x16626d8c38f0471 0x8842cc4dc58942 0xff44614dd98942 0x35be6b788509bb7))) (q (q (w 0x6f2088c11110a1 0x11ec3f54de79266 0x4d45c04dff8fc2 0x49c0fc88289703) (w 0x7e61778616824f 0xf3a6e2c2251b89 0x17b40fc4e01985a 0x34361798d0c83f3)) (q (w 0x2ce26a0cd411059 0x9044b94e1f88fe 0x1e8412087949c4f 0x331e1878cc69c93) (w 0xec2718ce311a21 0x3b02663c3b3198e 0x1fac3df8e63820e 0xe345ff4e879016)))) (q (q (q (w 0x29361b18a4c97ff 0x3a2e42d82411015 0x387a499c9331d81 0xb744cd4e1f85ba) (w 0x41c4994e978116 0x216444e87bc9d43 0x1ef41208ea09d4f 0x20da750c7e910b2)) (q (w 0x30646b64ebf9ede 0x290c5244ecf9a0e 0x202c4c187949487 0x9e45e04ed38fb6) (w 0x3be677f8b109db3 0x352c1ab4efb8016 0x348473086169a97 0x1cec2784e61893e))) (q (q (w 0x36266c488589dff 0x20b2780cea31011 0x24dc2794f0b86c2 0x200465e87e09e1b) (w 0x32f44034f15906a 0x1eba793c8450fce 0x32f2794c7ad197a 0x38f43ce4f2f995e)) (q (w 0xf541c489aa8f3b 0xa3458d83d49c7b 0x22c0e04e3d9c7a 0x3cde1c88f409e63) (w 0x1a8a050c0a10ff1 0x35243354f4786da 0x1e2c2324d4986f2 0x112c3034f4f8dfe)))))) (q (q (q (q (q (w 0x12043a187650b16 0x309609a8c249ea3 0x2f1a7abc22b0189 0x2f1e337866b0bae) (w 0x2fa7afc09308c9 0x66454d40bf8912 0x3d964c08cbe9ec7 0x70272cce59079d)) (q (w 0x3dae0448e7d9cfa 0x1c2a7b6c265056d 0x31c2268c4d101a6 0x35c02e801b04ca) (w 0x7040df82bb0572 0x6e19486c90d56 0xf3206bcf6d0da5 0x6e38383cf0036))) (q (q (w 0x4140a280d30379 0x1c1c3558eee81a7 0x30606081b4820b 0x31a369cd3700ed) (w 0x69c0b1470b95ae 0x2647884ad78b2a 0x2eae23d8baa98e3 0x28ea777c2a90529)) (q (w 0xdc4361888d0ed2 0x1b0c4468b288ed3 0xccc0ad80fe9653 0x1940d981b109c2) (w 0x61c00483b30762 0x11ec4bd858c81ff 0x26945828e9c82b7 0x6ce23d858d0e8e)))) (q (q (q (w 0xcce31c86f10609 0x21ea378c2090399 0x6542a9487b85aa 0x1d2e3a58a4092f7) (w 0x13ba582ca4514ed 0x3c463bb84af0e6a 0x3d2a7b6c1df0f65 0x2d727b7c3110756)) (q (w 0x2d765bd82551846 0xd541a8825312e1 0x308e29f8abe96f7 0x11ca7bcc38306a1) (w 0x16462c885498a92 0x267a7bdc3ef10bd 0x3e1e04482410226 0x19c27c6ccdf1355))) (q (q (w 0x200c0de438b8716 0x3e3e03989868ce3 0x3e3c66b4f91852a 0x30b66168c969f1f) (w 0x165a64bc56716f1 0x3b0a7cbc20f0936 0x5b45364f9983c2 0x11445d78553095e)) (q (w 0x3e762fd87f89f37 0x39e26a7cd4f0ccd 0x198421949019202 0x39e62f58a7a8cc3) (w 0x159c2c98b31093d 0x39a673486169f3f 0x2bd2149cf910525 0x153462d843502da))))) (q (q (q (q (w 0x3e464cd882c95eb 0x20a440b87630fa1 0x3e8e73c86849f43 0x24be08381e1125d) (w 0x21fa7d2c5111345 0x3a3c412487f83c2 0x3ea60f08a749f4f 0x14b26d6c2251b59)) (q (w 0x23ea7d5cd57186a 0x2d8a47dc0430246 0x13940804b639ec2 0xa5457e8c1c89cb) (w 0x18fe1c4863e95fb 0xc0635586f90601 0xa927b0c52f12b9 0x2f4137841f0996))) (q (q (w 0x296437486070b16 0x1abc2448f51017e 0x22643b286e711fa 0x2cc205ec2d50576) (w 0x3cc18d40bf8ad6 0x1abe244858a854b 0x244c374c5331bb1 0x36ec33c4b319cca)) (q (w 0xabc5dc8f8c8cf3 0x191448f4dd9854e 0x181a7a8c5930d12 0x12243578cc39986) (w 0x2f4c52b83e88d5f 0x39de73b822514f2 0x2ff27c6c5e70d0d 0xa3468383351b62)))) (q (q (q (w 0x8dc3238d069b63 0x3ebe54886869f5b 0x1a5a740ce810c95 0x85c7d5469784d6) (w 0x337e68f8cde9f57 0x347e1d885470c61 0x3ec618782370ef5 0x16527d9c4d514f5)) (q (w 0x2140df4fb59472 0x141c28687149f6f 0x20344f288068a0f 0x131c30e8b5293cb) (w 0xc6a399c73309da 0xf5a25ec4bd0976 0x247a681c3d91a06 0x543904ae395c6))) (q (q (w 0x13b41ef84b100b6 0x1d0c3c587351e32 0x1b4200ac3ef0b1a 0x20f202dc483090e) (w 0x22404587fb0bfa 0x84411287eb0f4a 0x153468e855087bf 0x12c67568238890f)) (q (w 0x2d72390c4af1629 0x76c41647fb8522 0xd8c4084b5d8faa 0x1ba44a64d1d9042) (w 0x20a24a6ce4f1cca 0xb4c15b4f199e9a 0xae40e08ddc9e9b 0x1e9a7dcc6ab0d92))))))) (q (q (q (q (q (q (w 0xea7ddc78d06ce 0xdd4715403b84d2 0x38ae21785e084d3 0x273a7dec2b10d15) (w 0xf327dfc8d70746 0x3efc1d083a910fa 0x184041487d8126 0x11c7e0c0cd019e)) (q (w 0x324024822a9f87 0x15cc4a480830196 0xb4c43e4fc58ace 0x1c2622687089f8f) (w 0x240cb878312c5 0x30845c2831a9f93 0x2f327e5c3b30762 0x2a242774bcd81d2))) (q (q (w 0x3f3e02281669f9b 0x295a253ca85094d 0x6c3a64a85840a 0x3f4604982d3095a) (w 0x29ae1b18a6b119d 0x3f4e1eb83311a05 0x3f561b081e11819 0x235a7ebc10b15e5)) (q (w 0xec41d7816d050e 0x30c0604fd985a6 0x22448d89a88183 0x10d45da40c385a2) (w 0x33e10f80ce9237 0x2ed60898f0d17b5 0x274e2a989d30aad 0x3f6e2908e4d0271)))) (q (q (q (w 0x17841f2842f1e25 0x10be18383131836 0x24e2789ce7d0fd1 0x2164423883b07de) (w 0x37044d64fdd8fd2 0xc4c1ea8fcb17be 0xf6a4d6c3070622 0x78478c4fcb9b82)) (q (w 0x102620487b90fca 0x3c660ea8cdb1f96 0x21644238df90f79 0x17cc7a5816d0fd2) (w 0xda44844df98bea 0xa6c50683cf06da 0x111c34585f11c6e 0x298c21c8559098a))) (q (q (w 0x11d437f874308e6 0x2c5455386bf07da 0x144441681bd0e2e 0x374194823e86db) (w 0x1b341e782b7011e 0x1cd45068fb909de 0x33414d87070d56 0x308414a874d0e86)) (q (w 0x3b842348589050e 0x5b42a885570ab2 0x1ef4416851106da 0x30541158859108e) (w 0x2fc26182b50bfe 0x2f2452f868a811f 0x168c2e085d11292 0x8fc04787e8847f))))) (q (q (q (q (w 0x3c647828df9135a 0xd2c08183110626 0x4d409183491afe 0x4bc15a80310046) (w 0x2142047c85112e2 0x1ef441d83ef0e2e 0x1fa40b68859108e 0xc4c2fe85fb1e96)) (q (w 0x1fe409a81230622 0x23e4b8808f025e 0x30d457d821b1d11 0xade77780c8847f) (w 0xdb6486848d1815 0xfb648f848d1789 0x159c2c98bc31465 0x2f221f6c5ff07da))) (q (q (w 0x174411c89131952 0x32a22d1ccdd0ba6 0x15e454e46cd8af2 0x325a2bcc3e70986) (w 0x17f42bc8a33178a 0xc4c78285a307da 0x4d41a583070622 0xfb64b8808f0062)) (q (w 0x2fea2bcc2f7044d 0x25f42988a331226 0xd2404783ed1e0a 0xfb61198f62811f) (w 0xa1c2d1c1990765 0x127c605490d9cfa 0x25c660981d5118a 0xbdc4b88ee91219)))) (q (q (q (w 0x127430b49718596 0x55c515804f0bd6 0x1fe2027c2850862 0x137c02782e512e2) (w 0x8e42ec8d850cd2 0xd2c081830707da 0x1fa41a4808f000a 0x146c2978138809f)) (q (w 0x3aec273864e8273 0xc4c0278ea482af 0x4cc0c887ec809f 0x14189804f05cb) (w 0xc4c172404f811e 0x23c2172c08f000a 0x1fe404780050332 0x19bc14180e087db))) (q (q (w 0x75c72685350c8a 0x3aec2ca443183aa 0x5347568b48893b 0x139e0d581b11ee2) (w 0x17fa07fc58101fd 0x15bc344865f19ba 0x101e0028139080e 0x17bc11c8ba50bfd)) (q (w 0x13c1f682b5060e 0x1fb458b85a28fdb 0xb941f682b5080e 0xc441a5808f009e) (w 0x23a3f6c68b0626 0x17744a448f18b46 0x1fb447883ab1536 0xc4418984070cde)))))) (q (q (q (q (q (w 0xad41a4808f0696 0x3a9402783ed05ca 0x21bc1e643ed8626 0x3f6c3354407905e) (w 0x3b044c08e108fdb 0x27fc6c8885290df 0x75406288c491e3 0x1fb46eb849c818b)) (q (w 0xa0c13e80c5093b 0x1418883131836 0x19403581d505ca 0xd24047828f0472) (w 0x10c408847ed860e 0x19411c87ed09ce 0xc1c18883ab051e 0x7541eb82e5011e))) (q (q (w 0xdb408844318692 0xdb60ea83b3030e 0x141a483110939 0x19aa24ec2e5011e) (w 0x1d40ab81ab029a 0x3c6408888c5030e 0xf5c218836d093a 0xd241f682e5011e)) (q (w 0x17e4217415783aa 0xc4c60d83d504fa 0xc1c1a483ed009e 0x4e407f8228830f) (w 0x8cc13e8d370e26 0xf5c1ea80051ec6 0x375c2b38f5081ff 0x61c1ea8dc101fe)))) (q (q (q (w 0xb9404780050622 0x2a6a07fc34907da 0x37542ee84250a92 0x3e2a0c3c66f1292) (w 0xd240c380050332 0x61e188808f07da 0x346a0d5c4f70815 0x10ec0d5847308ae)) (q (w 0x17e40c3813907c6 0x23c17283ed000a 0x24343f441398622 0x26405487f9141a) (w 0x23c0818139010a 0x3fc0ab83ed009e 0x306a027cf0505ca 0x39fa047c3830bb2))) (q (q (w 0xe0c04783551bc6 0x13c18383130472 0x2a61348984811f 0x32ea07fc633199d) (w 0x1ae40a44139914a 0x9c476c8d548293 0x61e657899e82af 0x1b243b081bd0fd5)) (q (w 0x42c27841ab8e0e 0x11ca172c51104d3 0xcd4683434990ee 0x1a2c6bf859086db) (w 0xecc5c98aad1f2a 0xf541198bdf0bf2 0x17f441d43ed86fe 0x8443c98dd68863))))) (q (q (q (q (w 0xf6c13b86d310a2 0xdfc2fc8aad1576 0xbc3fc803700ee 0x267c3f2434b8696) (w 0x2f7a1edc8530fee 0xace03b80370566 0x3cfc21dc63b1831 0xdfc5c28f3d1aaa)) (q (w 0x1fe41a582b300ee 0x1f746fd8ec68567 0x224602434b8f2e 0x1f143c787ab0f9e) (w 0x37dc2fc8d92893b 0x8745ef44e786fe 0xacc273835489ef 0xace03b8f3f06fe))) (q (q (w 0x20ea121c2430695 0x1f82159c4310566 0x2e120c3c211030e 0x3d0c0c3434b85da) (w 0x375a0c3c1d5106e 0x3eb411c44e78422 0x38822c8c37f1aa6 0xc2c72a863f1a2a)) (q (w 0xace2fa82b28c7f 0x1b9c3548f2b0939 0x1254144449d8576 0xace159883a892b) (w 0x14403b838f0b21 0x36bc5c8842e8da7 0x10be1bf8b851eaa 0x23c389c0a9069d)))) (q (q (q (w 0x1dc1bf80511aa6 0x1c4a369c2b30da6 0xdfc6a98cfd009e 0x1eae15980770e27) (w 0x38843e7c04f06a9 0x16dc53847ed86fe 0x20d23fbc37f1cfe 0x1ed408485471446)) (q (w 0x1a2c1f681870fc2 0x1b3415782a71d2a 0x13c3fb8deb07aa 0xdfc3d587f90b0a) (w 0x2f7c1088225131e 0x1dc3f6823b0da6 0x257c3bd41878566 0x1dc1bf87ab030e))) (q (q (w 0x3a41d841878566 0x257c1a886c709ce 0x1fb40c383131b8e 0x1b4c03b837f17be) (w 0x2782074c25d0566 0x75400288c50d26 0xcc0188a4e830f 0xae0158f848567)) (q (w 0x2a1f6c8c70fc1 0x32e441644e7979a 0x16ec28f46c78fd2 0xd5c58888d3148a) (w 0x1b4e1898007179a 0x1eae1898adb06ad 0x1e3c452c5111855 0x1e7c3cc878d0f52)))))))) (q (q (q (q (q (q (q (w 0x1e3e506879d1c06 0x28343c788d70fd1 0x123c48f838519b6 0x6543458473114e) (w 0x5b42a3818b0a96 0xacc1898a771532 0x12ec6e182870056 0x9646e18c690bfe)) (q (w 0x29dc1ab82731622 0xc4c1a8862b0672 0x9740748efb0ff2 0x370a369c7ab0da6) (w 0xc4c1ab86d3058a 0x1eb445287e28da7 0x3e443ef87c50fca 0x266c3f8479d83ae))) (q (q (w 0x28343c7879d1066 0x152c239848f123e 0x40c159802b026a 0x168453b83131532) (w 0x1da441f402b83ae 0x8e47d48383086e 0x1ed441a8d1f0672 0x291452387f50fc2)) (q (w 0x3a415a828d0bfa 0x2c440b68dc30626 0x4bc09a81231b8e 0xace3698ef909ce) (w 0x10de18982330ef5 0x28d41cd8e331b95 0x17e40c5802a8ed3 0x371c1ac812f0246)))) (q (q (q (w 0x7844448fa88057 0x1f843da883505a6 0x2ee4015883d104a 0x10dc3b4877b0556) (w 0x4bc1ac82b30ff2 0x139c6e38123026a 0x2c4477c8dc302da 0x3a4189825d0da6)) (q (w 0xace4ed8a408057 0x3142bd8577123d 0x1f7a062c1d503ae 0x6ae36481ab037a) (w 0x159c53184930f3d 0x1a2c2ac89490a92 0x20b44238e23086f 0x1d343f48ea50f7a))) (q (q (w 0x4bc01480c50356 0x5b408180230062 0x30c21b41ab8bea 0x1fa475287bd108e) (w 0x29d442444378e9a 0x1b243b087eb0f7e 0x17d40b684370e0e 0xcc0ca80c5105a)) (q (w 0xd5c3a5823b004a 0xd641c282b30356 0xaa441d85f91576 0xebc03782a70556) (w 0x1fe401580e90762 0x1d8443140338466 0x316056896080df 0x3ea435f86ff00dd))))) (q (q (q (q (w 0x1fa43de884703c2 0x11a406541ab82da 0x155c11587a308de 0x4244fb85671c46) (w 0x1ef47c78f1f0d16 0xaac15387e91d4a 0x6ac1d988470552 0xe14062882d0bea)) (q (w 0xc4402780e906b2 0x362c3de40c58056 0x7540ed81ed0fd2 0x1e8c04480bc8357) (w 0x1b8406487e9077e 0x35fc11d80251422 0x3141548dd506aa 0x2d0c3be82931842))) (q (q (w 0xb4c58e83e9050e 0x13c2fe87f910c6 0x159c42883070c96 0x3c7c3ea81ab0d16) (w 0x17d41d98919162e 0x961898ea51076 0x94562851b0a01 0x246458b864b009e)) (q (w 0xecc183883b0bea 0x961898ea5163a 0x2e045d18a9b0015 0x3161f4851b1912) (w 0x312159c56f191d 0x2142062c311009e 0x142f9886700ce 0x192c66b8a65162e)))) (q (q (q (w 0xec418383b30c9a 0x2c4475282b3163a 0x3a4012882c886f 0x1df40028f6f08be) (w 0x2c741598437018a 0xecc58883b11d4a 0xe142978fce804b 0x28cc0cd8c96818b)) (q (w 0x59a0cdc3e90ace 0x30541aa80e50e82 0x10de02783850a5e 0x2de2234c8910ec1) (w 0x124e5fd8a7b09b2 0x2af226ccb291759 0x217418d45779652 0x1b8611b89aa8da7))) (q (q (w 0x15de1b1850f0aed 0x228a3a0c8f70881 0xaa4041474b8a1e 0x38f474083d48efb) (w 0x2c5c37085f08f1f 0x192c5a686868f3b 0x280414a47ab9d02 0xecc00380050762)) (q (w 0x24c7ec47e3832a 0x1fd60cb8a268fe3 0x3f2241acc8b0ec1 0x36c41d848498bf2) (w 0x297c0cd48898766 0x12b20cdc5670d16 0x66c428847b1986 0x3a944318d070c8a)))))) (q (q (q (q (q (w 0x22463b7874d09d2 0x1a242f5864516f1 0x117c2748ea50d16 0x1e8c17b8e68914b) (w 0x162423a847d0a0a 0x22942ec85590b16 0x398217bc74d1d4a 0x164c29585350af2)) (q (w 0x3e7a295c5d91816 0x15e675284991466 0x14ac519818b0565 0x21442b385790b26) (w 0x3a9411c889105ee 0xace0db83c51bee 0x66e53286450335 0x2eec2ac84ad10c5))) (q (q (w 0xbc43d142f78d12 0x11d423e85d70c2e 0x1a0c256858b10c6 0x218a295c5591292) (w 0x1a2c2f385ed156e 0x66c42882f70a56 0x1dbc3a684e91d4a 0x1ef4282838a85ef)) (q (w 0x175c4288a630b12 0x3eb40cd85591292 0xbdc1598b9b0c8e 0xace3a684e91d4a) (w 0x214417bc5591d61 0x3a9453286890717 0x156424988628af3 0x143c2c6858908f6)))) (q (q (q (w 0x1d3422f84e91d4a 0x124c53745d990ce 0x176442885670d16 0x117c2748ea50af2) (w 0x3d6a249c8670e9a 0x214432685670d9a 0x15e424985d9046e 0x117c75282b310ce)) (q (w 0x24c00d42b38e9a 0x19163e7834e8927 0x2dca3b7c0ad03a5 0x22471347cf87de) (w 0x81c0e6489185a2 0x28ea452c1950242 0x1b0c1b888a7911a 0x40c09181bd0f7a))) (q (q (w 0x219c3198339069a 0x5b47528fad1a0e 0x211c12981950fd2 0x2c11b877b18c6) (w 0x37dc1d88199032e 0x229e45386c2918f 0xdc458a8a750c3a 0x5b443287bd063a)) (q (w 0x211c6fb81950fd2 0x1dec2fb88c691af 0xd32463cdf7046e 0xd36091824f0702) (w 0xcec2b780c51291 0x31a446e868b0c96 0xebc091834d0472 0x6640cb800b0316))))) (q (q (q (q (w 0x96471240c58762 0xd5c42380331aa2 0x15bc2b385471446 0xa34345864b0ff2) (w 0x2c1d7823918d2 0x6543f48199032e 0x37dc06287bd0762 0x235c43340339d4a)) (q (w 0x93c7bc877b1a96 0x65c00580330466 0x231c06283b10332 0xf2a019cea51bee) (w 0x298c0d0c1450342 0x19144288d5106b2 0x1ad437f87430336 0x235c36186bf10ce))) (q (q (w 0x4d401781bd108e 0x3143de80330206 0x2c3f487d5118e 0x65c0ca818b0332) (w 0x37dc75283b102da 0x219c46b8024805f 0xbc6fb8135009e 0x13e0128df68067)) (q (w 0x373c6cb8baf1ee9 0x219c325804f11ae 0x37dc01783071d4a 0x15bc12440c58066) (w 0xfa428d8b808493 0x93c1c18644869b 0x924654834c918f 0xda47a3434d817e)))) (q (q (q (w 0x104453181a11dca 0x2a9c35a86ff0e86 0x354436186bf0e2e 0x66c0848a7510a2) (w 0x8e414d834d108e 0x62c3f487d5118e 0x314012816d032a 0xc1c75287bd0066)) (q (w 0x32a2019cdf7005e 0x8e412c84370ade 0x2fc463864516f6 0x2fe0918005060e) (w 0x218c45185c50c35 0x8ec12c8da910b2 0x3a9450583550472 0x223443288670246))) (q (q (w 0xcc1ac80bf0eaa 0x3a946fb802f060e 0x59401e822c818b 0x15e477189eb02ce) (w 0x2fc43380c50e8a 0xbc18383c506b2 0x305442380330246 0x322062cea51bee)) (q (w 0x21423a87a3007a 0x6fc2c682cb0172 0x1c043618745079e 0x39d412987f88173) (w 0x9ac0428231006a 0xf3c1e581bf0542 0x43402287070d92 0x29b44a4874d07d6))))))) (q (q (q (q (q (q (w 0x18d4344857909da 0x196c32e86330c3a 0x117405c888d0e6e 0x219475288670c96) (w 0x2fa05cc123000a 0x31405c80bf870a 0x5b4019830710a2 0x3054423802f009e)) (q (w 0x2e60db8ea51bee 0x218c42c82dd0ecd 0x1e8c53d8a070bf2 0x18cc37e89eb10ce) (w 0x66c5988a5f0bce 0x2e42b3868b14ca 0x37dc01783071d4a 0x1bf435840b98066))) (q (q (w 0x29940cd8abf0b26 0xbc75285670d16 0x219a062c0b90a0a 0x314428850f017e) (w 0xbc6fb8ea50172 0x365a05cc8470066 0x282c3448239069a 0x6543f480b90492)) (q (w 0x3a940198123009e 0xce6fb802f060e 0xcc00581990049 0xbe6fb802f0622) (w 0x1fd42ff81991ded 0x304c5c282c3004a 0x3a403b87ed08be 0x1f52012cdf71d4a)))) (q (q (q (w 0x159c47280338316 0x15043f4818503b6 0x94416802f03aa 0x22d2012cdf71d4a) (w 0x165414484df1602 0x30b426c8866805f 0x148c290804f8f7a 0x944048ea50a0a)) (q (w 0x62c3ea816d078a 0x2e66fb81950fd2 0x126c24b84b514f5 0x13f42008a7a817f) (w 0x12d4690879c818b 0x2fc1138125018a 0x9405c8abf0b26 0x2c0c58195078a))) (q (q (w 0x37dc34581970332 0xbe7528689005e 0x1e8c50382dd10c5 0x1bfc5988a8f079e) (w 0x29ec35f88d706c6 0x27dc52f8abd10ce 0x202401788470336 0x76c0cb816d004a)) (q (w 0x6543f4818b0faa 0x3a943448df70d16 0x9743ce8df6805f 0x27dc52f8a7b08be) (w 0x37dc3458197004a 0x13a05ccea50d12 0x3a9428285250a3a 0x5b41e280251012))))) (q (q (q (q (w 0x6543f4818b0faa 0x3f3a027c0b91bee 0x271c19c87bd024a 0x2fe31988670c9a) (w 0xd64062cea10ff1 0x20246ed8bc70bee 0x12d41f485f3004a 0x1ef40818fce821b)) (q (w 0x1e043648bad037a 0x43432680bf0672 0x39e425a83e9009e 0x9440485f51076) (w 0x65c0cc800b02da 0x6543f487d503b6 0x3a94344833b0d16 0xbc4288df70316))) (q (q (w 0x1047ab404f8172 0x22ac25a83e91bb6 0x13c3ce40b9993e 0x37dc752868b004a) (w 0x32401e822a809f 0x2bdc57840bf8196 0x2fa065c2dd0193 0x32c3d1809d0582)) (q (w 0x1dec2fe883b08f6 0x115c2f58863075e 0xbc428804f0bde 0x1a242f3845d13f6) (w 0xf140128ea50d16 0x65c0cc800b02da 0x1fa40c587d503b6 0x1e72017cdf7032a)))) (q (q (q (w 0x15bc6fb80250c02 0x10ca027cea5005e 0x1624423850507fa 0x1fe4249874d0566) (w 0x104165861305d6 0x170c2d58846817f 0x1624282843309fa 0x1b0c35f87550e86)) (q (w 0xa442c81bf0ff2 0x17cc042809d005a 0x17d441d80bf1f8a 0x13c4318bbb1a4a) (w 0xf1401288090082 0x65c0cc800b02da 0x1fa40c587d503b6 0x15bc2ac8df7032a))) (q (q (w 0x21442a3856b1292 0xbc75286830ace 0x20ec2fa879c809f 0x9402787a31206) (w 0x62c3ea81db02da 0x15646fb81950fd2 0xbc2b388510ade 0x123c2a4404f9d4a)) (q (w 0x26d205fc3f9013e 0x44c3de884707fa 0x32e4048103020e 0x1143d5866102cd) (w 0x141434384fd1aa2 0x219c1b18658821b 0x20ec23d88630bae 0xa421985490b86)))))) (q (q (q (q (q (w 0x18cc404810d0046 0x11d402786870676 0x1414361888d16ca 0x6f435f87430b12) (w 0x15bc4a485470196 0x940cb81990016 0x62c3ea81db02da 0x15646fb81950fd2)) (q (w 0x3a94017856710a2 0x14ac7e2822c821b 0xacc2ec81630596 0xb44238d511076) (w 0xc41fe83f9004e 0x1d0c2c48505021a 0x2d9435f86c908ea 0x1a1c19d80cb037a))) (q (q (w 0x159c2a38851009e 0xbc2ac856f1292 0x1fa43ea800b03b6 0x65c0ca818b0332) (w 0x946fb8ea502da 0xfe47a54027878a 0x1404003800507fa 0x1f8c750402f9292)) (q (w 0x147461685f70ff2 0x218c2f9802f0a36 0x944048df708f6 0x21440fa856f078a) (w 0x3a942b987d50ace 0x9c0038f4b1076 0x26cc676404f800a 0x341a0b2c7e3021b)))) (q (q (q (w 0xec414689fb0bee 0x9401380070766 0xba0cdcea51bee 0x3b0408387bd0a3a) (w 0x1d34364819b0ff2 0x1564404804f0b16 0x159c42881f50ade 0x1fa441d85730faa)) (q (w 0x140038f4b02ca 0x3a946fb8025004e 0x17cc2fb80c4805f 0xeca027c0251012) (w 0x1e8c16580b90efa 0x218c23d8e971cb2 0x4943de8361009e 0x1fa4017810309ea))) (q (q (w 0x20ec7a5896302ca 0xf1401288091bee 0x21440fa856f004e 0x3a942b987d50ace) (w 0x1a1a017c007000a 0x13e1d8879d13f6 0x37dc003856f0bea 0xbc7528027004a)) (q (w 0x8c414d89f0805f 0xb4c120899f1cea 0x1fa443188590226 0x1ef408b85f50bf2) (w 0x20241b0835f06b6 0x21440fa8027004a 0x3a942b987d50ace 0x2d0c00580d1108e))))) (q (q (q (q (w 0x2e63fc802f1bee 0x3bd4120884910b1 0x214401288091bee 0x3163fc8ea50ace) (w 0xb4c068c5f510c5 0x2c42387e9018a 0x1fe40178df71686 0x2f340e940b98172)) (q (w 0x3142fe80b8818b 0x9c6fb8b430016 0x1e0c02740b9805e 0x3162b785f51446) (w 0x3142fa8bcd009d 0x9c0128df70172 0x1fa205ccea50ade 0x3ac09583b5117a))) (q (q (w 0x3cca062c1031bee 0x26405385f5133a 0x216412080c50016 0x40c6ae87f90bf2) (w 0x9c01288091bee 0x1f542b3885103ea 0x2e4042802f0ae6 0xefc05e40c59d4a)) (q (w 0x1e8c3f488631122 0x7d404c80a70bea 0x15cc3ea856710a2 0x90405c80851d4a) (w 0x216423680251012 0xbc01387f90bf2 0x2f62fe80c50172 0x2d0c005846f19a1)))) (q (q (q (w 0xbc05c80bd1bee 0x31d46fe83b08173 0x37dc05c8fc8817b 0x37dc01383b0818b) (w 0x229467b8588822f 0x1bdc3d187e911fa 0x1bd446782d10126 0x21440fa855914d6)) (q (w 0x20ec2b987d50ace 0x9041d982870606 0x1d044c385f310b2 0x27ec683800b0ade) (w 0x45c18d82371d4a 0x2e405e87f9018a 0x20246fb8027005e 0x146c5e340bd804a))) (q (q (w 0x261c56e80bd10ce 0x8dc1988d070e82 0x2c08b831b13f6 0x15bc01780b9018a) (w 0x9c0128df71d4a 0xec407986d2805f 0x3a94013802f0aa2 0x1542013c0251bee)) (q (w 0x2ff2017c3b1054a 0x66414a838f0bee 0x26ac1558c69005e 0x11fc064402f8d16) (w 0x1fa42fe87a31076 0x218c16582e703aa 0xf541eb816d032a 0xce41d8877b12d2))))))))) (q (q (q (q (q (q (q (q (w 0x179c0178237066a 0x94752868b0d12 0xbe6fb8027105a 0x66405cc68319ad) (w 0x2f6752802f1bee 0x1dec05e82c10f1d 0x94013882d075e 0xf5205ecea51bee)) (q (w 0xcc43438f350c1e 0x37dc0cb80bd13f6 0x3a94013882d004a 0x183c34340c5846e) (w 0xc3419a83d5009e 0x9406283b1137e 0x15bc6fb8027105a 0x298a027cea5005e))) (q (q (w 0x288c37b884711fa 0xd641c8833f0f7a 0x1fe4610824107aa 0x17d42fc888910b2) (w 0x3cc22080b90c96 0xc6c075800919a2 0x156440483b10606 0xbc2b388510ade)) (q (w 0x26ac68181d51d4a 0x9c416804f004a 0x2fc41d40b99bee 0x3a041c8847b0452) (w 0x257c1558b6510c6 0x2c05e80cb1daa 0x6642a383ab0fd2 0x2e40b68197032a)))) (q (q (q (w 0x13c4d58d0303aa 0x15ac2b3857310a2 0xbc2ac856f1292 0x3a940128027105a) (w 0xddc3b440259bee 0x3be411a837506f2 0xd42013c0251b86 0x1dec013802f8ff6)) (q (w 0x9e11b80251b86 0x13e423831d09dd 0x1fa40f087211609 0x1ef43498847063a) (w 0x20b45278d4b10ce 0xdec12583830702 0x9c146802f0472 0x2c440b68dc31df2))) (q (q (w 0x62c53f402f804a 0x2ee435f88690dfe 0x20b41cd8fa903c2 0x1ef41ac816d004a) (w 0x2f61bf80768173 0x4d409188470172 0x2c4434984e70fd2 0x6fa05cc0251df2)) (q (w 0x340c04981d50d32 0x97205fc28701d2 0x3d3415e88630126 0x1d84068883a818b) (w 0x226446c86ff0126 0x76c01940c5818a 0x2fc4168359018a 0x8ec1438b1102da))))) (q (q (q (q (w 0x370c15580b9149e 0xbc3fc877b0466 0x1fa2013c025004e 0x945888027032a) (w 0x371c2738350804f 0x9e0128ef9004e 0x1bfc39a84ef108d 0x9dc2db8e2a805f)) (q (w 0x38844ae8df31826 0x25ba019c07706fe 0x9c79f802515b6 0x18c47888a3a8173) (w 0x1d7c2dd80bf8c66 0x4cc4fc88470206 0x3cfc019882d06e2 0x219c1a8811f0f7a))) (q (q (w 0x9c012834f0172 0x2fe05f862a818b 0x27e41b880c50b42 0x211c3de80b910ce) (w 0xd440818133023e 0x3cfc019882d069e 0x2d42062c027004a 0xcc139839b15b6)) (q (w 0x31401380251e7e 0x2a12064c1430ca6 0x35bc3ea80cb8afa 0x38fc34b41178356) (w 0xee41dd84d30c72 0x45c1e583cf028a 0x3cfc01286191036 0x103c0a1882d1e76)))) (q (q (q (w 0x1ae43bb865b0cba 0x64c39e87350e0e 0x4ae6678850822f 0x159c03681cf03aa) (w 0x15442ab86330ab2 0x45c27784af0c5a 0xd6400581930f12 0x211c094812f018a)) (q (w 0xcc06483570266 0x169401380251e7e 0x4cc42380bf0b42 0xd6401280c906ae) (w 0x324c11740bf818a 0x74c0e6806d012a 0x130412c8f17124a 0x2d4431685a114ca))) (q (q (w 0xd5c139839b0c86 0x940138f3f0066 0x27e405f40c9818a 0x50c06481030266) (w 0x159c2ca40bf8ca6 0x22ac00540c98416 0x276463e84bb17ce 0x3cfc01285050192)) (q (w 0x11ac2d04117823e 0x18c20b2cc6d0976 0x18aa0cdc02515b6 0x1ddc32d863315b6) (w 0x45c06283590e6a 0x2fc3de811f06ae 0x214a0d5c025004e 0x18ac3198ccf0be6)))))) (q (q (q (q (q (w 0x154c55785590b76 0x21403681d50416 0x249400581d3039a 0xd6412a82590ff2) (w 0x8b608f83570476 0x94c1e785f51339 0x2c0ea82070e0e 0x196c4bc80af0f02)) (q (w 0x18ac1f786331076 0x13b411685a110b2 0x66c25784c10356 0xd5c08b8165108e) (w 0x2fc3de8381023e 0x9479f8033105a 0x2be0628359004e 0x2fda05fca631f41))) (q (q (w 0x1d0c05f81d51496 0x141401784ef0e6a 0x4bc4bf800b108e 0x151c2b385730206) (w 0x12bc26084bb0ab2 0x18b434483570b5e 0x18ec05c87bd0b42 0x2bc433838512de)) (q (w 0xcc41680c506b2 0xbe0138f3f004a 0x3e007819f02f1 0x51c0a283a300ae) (w 0xf2c019c1c101a6 0x1cf438386c90d72 0x4240f08a6d09de 0x1ae401981bc815f)))) (q (q (q (w 0x196c54187810d92 0x18b4319863b10ce 0x9408480af095e 0xbc3f481e11e7e) (w 0xe8c0074033804e 0x7040a3814500aa 0xd5c0818b03037a 0x1e0436486b901a6)) (q (w 0x219c139865b1506 0x18cc19c863b0736 0xcc42384bb0c5a 0x3cfc012882d03c2) (w 0x9c3de802f0fd2 0x252451f400f86b2 0x168400583ff07f6 0x12ec5f38db9112e))) (q (q (w 0x9c79f802518da 0x2fe2e889488173 0x25fc2d080c58d12 0x2e44fc896f0c76) (w 0x9405e800f0a0a 0x1682007c0271e7e 0x2f66f9896f0b66 0x3c0138f3f004a)) (q (w 0xce1b88032822f 0x219c3de884713f2 0x59608b8077105a 0x1c1c2fd806f0ff1) (w 0x1414319865b0f02 0x12ec05c85a10c5a 0x7841b8816518da 0x45c4338077105a))))) (q (q (q (q (w 0x1ef401787e9004a 0x211c52a8c6c80df 0x1ef403780250066 0x141405c89f88067) (w 0x45c01981c4822f 0x396c6f9403390ce 0x94007806f0066 0x2f2007c0271e7e)) (q (w 0x9c79f8025070a 0x12e43164033801e 0x3c6c15d406f8c82 0x16842dd834e817b) (w 0x59648f8a7a822f 0x14cc34485930c46 0x66e2b3802507c6 0x159c0cfcca907d1))) (q (q (w 0x25240cf419b8336 0x141405c89d8833f 0xe041bb82390336 0x219c012806f022e) (w 0x9c79f800f0066 0x1d8419786968173 0x1fe41e783cb0cba 0x1d144a38707111a)) (q (w 0x268c2c481030e9a 0x151c2a28559108e 0x18cc31686890976 0x168405c829b0b4a) (w 0x614428819f081e 0xddc11c87e90336 0x3c1be882d0702 0x219c037811706b2)))) (q (q (q (w 0x9c79f802f0066 0x17e453d41ab804a 0x15643448623038b 0x67c1f181ab199e) (w 0xdf40cd8851030a 0x1fa4019886706b2 0xddc11c80b9005e 0x168408b800f0702)) (q (w 0x940138f3f00de 0x1d4c1f789988173 0x19642fe87771076 0x21641ac823b0b8a) (w 0x251c1a8835710c6 0x18cc01988670bee 0x2e463688470c56 0x23040614117804a))) (q (q (w 0x20b401787e906b2 0x45c3fc803300ee 0x30c32a84ec8337 0x124c11d873d0eb2) (w 0x1e8c168819b06a6 0xbc3f48f3f1662 0x18c42578867001e 0x1fe40198077105a)) (q (w 0x211c42c83ef022e 0x9c01280b918da 0x119c48d85888187 0x1b243938743037e) (w 0x13b439e87390e6a 0xfbc061885113b2 0x18c4257886710b2 0x9405c8c6d108e))))))) (q (q (q (q (q (q (w 0xbc3f480930066 0x218a061c1170ff2 0x1d0c6b2819b8be6 0x10d45f5819a833f) (w 0x1afc0df816d0aa6 0x2f20cdc093033e 0xd4c355823b0be6 0x333c2c483590e9a)) (q (w 0x21444ec819b0ab2 0x31b4315863310ce 0x1dc41680250172 0xbc3f480930066) (w 0x2f606181170ff2 0x164a061c8a90cb5 0x30c28284eb1bca 0xb44249872b0f02))) (q (q (w 0x2f42b38b310f46 0xbc3f48f3f0126 0x18ac3198867001e 0x9405c8c6d108e) (w 0x9c0198077105a 0x66e08181170ff2 0x24442c9815f06a1 0x3bca0d5c567123e)) (q (w 0x1e04383868b0ec2 0xd641c0865b0472 0x18cc74188bf1e7e 0x276408b87f9105a) (w 0x40c0cd883b0356 0x3cfc007806f0c56 0x9405c8c6d10ce 0x8b6013803300ee)))) (q (q (q (w 0x8b42ac88a9199d 0x20ec0d5885113b2 0x219c00781030336 0x9c6368f3f00de) (w 0x9405c862b0c66 0x2f441d419b8066 0x388c3d1849b091e 0xbc3f4835106b2)) (q (w 0x20b40128f3f00de 0x66c013803300ee 0x30a116c1170ff2 0x159c2c9888d0a0a) (w 0x3cfc76080bd0d86 0xcc433802f0fd2 0x9405c862b0c66 0x45c3fc819b004e))) (q (q (w 0x1ddc06140bd845a 0x6ac4ec84ef0e6a 0x219c00780bd1076 0x18ac3198f3f00de) (w 0x31b44238631095e 0xcc01380250172 0x17e403340bd8336 0x164a061c86710a2)) (q (w 0x30c2b3891102a6 0xa22061c1231e7e 0x45e2b3859302a6 0x19c2778735033d) (w 0x20ec08b885113b2 0x211c4338f3f0186 0x27647e640c38246 0x1b1208bc84710a2))))) (q (q (q (q (w 0x218c16e8f3113fa 0x126c24f883b0f46 0x11d408b8567123e 0x20b40cd80bd0186) (w 0x3c01787e900ee 0x3cfc037803310ce 0x18c4257802718da 0x20b2007c0250172)) (q (w 0x126c03b87a303ca 0x2f603b81848173 0x75405e80b90511 0x1fa4019806f001e) (w 0x940138f3f005e 0x9e0378024801f 0x2b0c1f4402f9e7e 0x159c52b802f0067))) (q (q (w 0x399c012406f9e7e 0x3cfa05ecf3f0173 0x3843de40c38d12 0x245c41689b103f6) (w 0x38679f81d51902 0x1ddc0cdc4af1d55 0xd64247865b14f6 0x6140f383d30f46)) (q (w 0x17c415880e10fd2 0x30c31986430c1a 0x10b470588470a1e 0x115c30a83e90852) (w 0x214440481d5004a 0x3cfc3458f3f10ce 0x3865de800a8187 0xbc061419f8dde)))) (q (q (q (w 0x754037800f017a 0x6ae4ac819e8187 0x7cc3d181ef0f7a 0x7ce0ea81dd0fd2) (w 0x7cc3ea85730185 0x75403788511e7e 0x33c0ae81b48187 0x8e417682b117ba)) (q (w 0x1a2c3448643188e 0x33e79f8573004a 0x1f403a8bbf0881 0x8e4023870b00eb) (w 0x6046498efd1e12 0x75406781850fd2 0x15cc0128b970b0a 0x11e79f81f30faa))) (q (q (w 0x604040814b0399 0x20b43f48d8d122e 0x11c3d181fd03ce 0x7cc3ea857303aa) (w 0xce452440479e7e 0x1fa46c686891cce 0x1ef40fd81e3105a 0x7cc3ea8573008e)) (q (w 0x11e79f81d5004a 0x30c023828910a1 0x11e0ea800f1e7e 0xe1c3bd8e2d0b7d) (w 0x340c153818b032a 0xf5c1ec83b1075e 0x2142040c04703aa 0x1fa43ea80c383ba)))))) (q (q (q (q (q (w 0x57624d86c6819f 0x3ec20c2c63b0c51 0xddc18441b58bee 0x8b60bd884c83bb) (w 0x28fa096c0070259 0xf8c6ed422f9326 0x92e110894c8493 0x129a13bc23719bd)) (q (w 0x7b40d042a587ca 0xac60f48fd08343 0x3e6a159c1e90aed 0x16fc24e42bd88b6) (w 0x19e329806685d7 0x2e62183c1e51d2d 0xf9c152430986f2 0xc361d88046854b))) (q (q (w 0x1fa4186818b16b9 0x11e0238081150e 0x1682040c5231b71 0x12ec63685030806) (w 0x2af40de88470206 0x36e2186c047004a 0x32ec42843118a52 0x3e7218dc5050a6a)) (q (w 0xcc62e7886305a6 0x17d443182d31c71 0x12bc27983ef1076 0xcc42d088590c62) (w 0xc4442381130636 0xf2c1ac836310ce 0x1cdc37f8743079a 0x1ef418686c30d7e)))) (q (q (q (w 0x1f5440483c310fe 0x3c012882d10d2 0x2c0c5816d008e 0xc6e79f8199032e) (w 0x91c2e58d2f07e5 0x12cc06f83450b4e 0x1b743ae87310d96 0x3b9438787110da2)) (q (w 0x10542c4855d098a 0x1bec28583728663 0x167c3a787510e1e 0x38541a285a90642) (w 0x20ec2fe87f90482 0xfa442c844307de 0x177431e82610ba6 0x19bc33582390b86))) (q (q (w 0x13cc28284131caa 0x1a941e286191966 0xc3436187370eaa 0x94329811302da) (w 0x153457f87a284c3 0x2144519856514f2 0x20ec43185051aca 0x8e42fc85f3182e)) (q (w 0x12bc3188bb70b42 0x1d0c023895f04c2 0x65c005830d0d7e 0x940b68f3f0332) (w 0x354465d42618636 0x21ec3d1822510a2 0x90442c85f310c6 0xa1c681828d0ff2))))) (q (q (q (q (w 0xe4458d8e15075e 0x11c13083590712 0x1b0c35284e90636 0x1afc3a186c50dca) (w 0x6640cb800b061a 0x62c43487d502da 0x3bac32d42619e7e 0x88c681433989de)) (q (w 0x8f419c850f10a2 0x269c1d7828d0ff2 0xe7400782370536 0x28ea19cc35910ce) (w 0x13c3de84af17e2 0x3a8c19c88eb009f 0x11c01283591c2a 0xce6433811309d2))) (q (q (w 0x219c274804f0049 0xcee4c68850809f 0x18cc32d833f8a1e 0x238c428434d90ce) (w 0x151c65985050a1e 0x13c1a6862d095e 0x13e4338113004a 0xcea19fc33f10cd)) (q (w 0xd9c3de833f1976 0x9844338339009e 0x1cdc3a188690faa 0x1b0c35f888d0d4a) (w 0x62c0b68047061a 0xc6c0cc81970016 0x5c768404f9e7e 0x15c70a8adf0cb6)))) (q (q (q (w 0xce621a887484c3 0x3cfa19dc3f907d1 0x2024027833f8762 0x2914636404f801e) (w 0x34bc428434d804a 0x20ec08188630a42 0x17e428185f30ca2 0x36e4201850509be)) (q (w 0x65c610800b1522 0x12ec31680470332 0x3cfc0128c6d0b42 0x13c423834d0ff2) (w 0x148446883d4869b 0x1afc3a18cbb10a2 0x36e4186850509be 0x65c1a687d50016))) (q (q (w 0xcfc0b681990316 0x18b44048f3f008e 0x3c02788470976 0x4aa0cbc869004a) (w 0x146c28c8867141e 0x138c62e85050a3a 0xc6c53985510ab2 0x16844048047032e)) (q (w 0x12ec316863318da 0x94007804f108e 0x4ae08e8c7a809f 0x20ec42c8d511ab5) (w 0x13c54387e8832f 0x354199404f9e7e 0x5141a0832709a6 0x1454085836713ba)))))))) (q (q (q (q (q (q (w 0x1ddc39e86f90d72 0x143c4d1430d8e6a 0xcce6e6862c8637 0x214219fc181135d) (w 0xd365328689143e 0x14141a7c65b0c66 0x474003810102ce 0x6c403a845286a7)) (q (w 0x6042b981ff1926 0x23f4119835300eb 0xf3c3808705111a 0x9e643382cb04f2) (w 0x33aa03ac23300e9 0x2b4382883b11fa 0x108c3d180351d26 0x21445f785391f86))) (q (q (w 0x8cc433811d0512 0x4fc1398cc50ff2 0x10a429c43538a0a 0x11c0b1835300de) (w 0x4740078809009e 0x9341644353805e 0x23f41a7424d8156 0x3a4c3808705111a)) (q (w 0x27643d1824d0ff2 0x4041a9820b040e 0x8cc14b827900ea 0x1c002804f008e) (w 0x20244338363005e 0x29647794075801e 0x1c145f788fd00fe 0x1e8c0808e9302ce)))) (q (q (q (w 0x81c0ff885113b2 0x47400380050416 0x320203fc2b510ce 0x58408085731f7a) (w 0x1fe08e800700fe 0x17dc1f78c4f10c5 0x8ec12b883b10b2 0x14e445c80350bfa)) (q (w 0x338c08089d902ce 0x1c27480ab067e 0x196a126c867023a 0x81c28282ff1eee) (w 0x32020b0c16102ce 0x22340b0810103fe 0xb2c15683cf0e02 0x8e412687f900fe))) (q (q (w 0x13c0238075072e 0x47400383c509d2 0x20244338363005e 0x218a03ac00f150e) (w 0x2ba45c3885114b2 0x22344a4865b0c66 0x1fe38288fd0e02 0x40628280c913b1)) (q (w 0x1fe416e85f710c5 0x17bc03f8e93079e 0x10c3d1823907d2 0x11c03a8045007a) (w 0x3c4048363005e 0x13a454388670202 0x190c3464043809e 0xa2203ac949004a))))) (q (q (q (q (w 0x17e441d407f8416 0x223c0d9885902c3 0x6cc52387f88367 0x1d422b807f10a2) (w 0x25241f48b8710c6 0x3c4048363008e 0x1d602780250c86 0x19741e083ef0d2d)) (q (w 0x22341e583cf09da 0x1d0c3a287070e6a 0x324c3ea834d0e9a 0x18042fa883b0882) (w 0x13a408080050be2 0x94321831f046e 0x1a1a0d9c40f07c6 0x187a126c0250c86))) (q (q (w 0x6cc12642578e1e 0x190c31684af00ea 0xbc1b181010086 0x13c023802510ce) (w 0x2a1c007880909d2 0x35944b5883a8087 0x1d63b0870511fa 0x18ec56685371595)) (q (w 0x3d842b780bc8203 0x1fe4023807506b2 0x168408088630bf6 0x13c31d862d12de) (w 0x14d40644075804a 0x1414062897e817b 0x2f44288075018b 0x10c4b7863b0b42)))) (q (q (q (w 0x10e543804f004a 0x1d639a87430699 0x20243de85111642 0x2f601284af0c76) (w 0x18b405e8a6510a1 0x13c02380250c76 0x237a05ec00f0086 0xc1438386ed1d3e)) (q (w 0xefc1e083bd0f02 0x18cc3ea8a3b1506 0x154431680df0302 0x249c3d184af0682) (w 0x2cb45958f9709de 0x11c01286190ace 0x1ef41b0810b009e 0xbc433800f1012))) (q (q (w 0x10c54380bd13f2 0x6043ea402f89d2 0x1c1c35c85510342 0x333c3c084af0ab2) (w 0xd840858a3b1276 0xf2c1cf83408193 0x1cf418687070df2 0x18cc31684af09de)) (q (w 0x27e401788510192 0x42c1b080bd10ce 0x9430c80430f7a 0x13a4027867b008e) (w 0x2422017c00f1012 0xc8c22384cf0832 0x162432d865d04c6 0x1d0c3bb83430682)))))) (q (w 0x13bc39e87350df2 0x143c2c284e9022e 0x2d6434d40438542 0x2843d140bd8016) (w 0x40616c82cf0193 0x7fc649806d0395 0xefc00587d50312 0x22f)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(7,1499314),(10,2312449739784081361135499582111767),(13,130868618266211813188427790),(14,846849518089030855946956030024),(18,242),(19,16980287666),(21,133603213631566),(23,801728153906765889),(25,1139531666232582344),(27,106115153797167),(29,9740205157030922625030),(31,62870636635062723996123271),(33,20106541045404758855414481212200452118),(35,1458209),(37,954875282531164297),(39,2064562),(40,123158255820974),(44,91284893901607603404111910),(45,1747449987371507729),(49,9150666050926625734753),(51,1035928528602734689),(55,1013424827607171232),(58,1544873776784277536),(59,16644579511),(60,6383294111765882896523),(63,1139534414742806681),(64,1094498418938814599),(71,9298280512273448853676),(80,716156463458951214),(82,8117382642381584810124),(84,7121285486199264608423),(87,26599578134321574636150809),(89,927837191354318991),(90,963870386419859607),(92,16980582620),(94,44130736377557091600187398),(95,1139547610560651485),(96,8117508742071639507089),(97,123147517157405),(98,9335174031760976306265),(100,716156463458140176),(101,1139534414273044637),(103,123155906789409),(104,1695856),(105,708186330525489717430808944659),(107,6125540257300004097690147737665578),(108,6937411062853300203674309803769935),(109,34456525915544701768908806),(112,720663361352769670),(114,116560246309013),(115,954879131560116373),(116,12953509966),(120,116008879775878),(127,74051171000361621958098976),(128,5866753748650359660585),(130,1072111387911702669827462397966),(134,118210050777247),(136,1008911880251736097),(139,5131843340903312649266968532590645),(140,1139544310817661106),(147,1008911879848984609),(149,788217356300263559),(150,1035946125621125267),(156,10588994101594923728925),(157,968389380350853254),(159,55616823422433217888854151),(164,130869466852459754039705608),(171,42041886280970012701146392644845707433),(173,34155733468823776454246414),(174,68009899714168029768286241),(176,1892430),(178,8302025741649646854348),(188,2139948428184489377798),(193,58035339135439730027274273),(194,1139547611231699154),(195,67707483715257492971773985),(198,12987016787981636984849),(203,38219848668468151422259423632353918998),(205,15237960912789815353375),(207,720663361822539921),(211,121508115734677),(213,87971601784977),(218,133606837543093),(221,2089306092920087586909012038434833),(226,127008358678732),(235,864778000343957537),(238,100617461899411),(249,6509830173),(252,9335137996364538454189),(278,824246153520504977),(279,14765670539),(280,222104838832168),(287,1121520015696437393),(289,39881180769764110437079925278097326112),(292,118210990121095),(293,123708950913169),(299,4316916457403008311314),(301,1035929631336022183),(302,1974350),(304,4192962067565624963148821678747610063980158991),(308,12617969311017995788313),(314,83571004416057),(315,102816753819822),(324,139103322112160),(329,1089988769246183595),(332,1013397337870090382),(338,8855410050012112601245),(344,34155733486838174628306975),(345,5131994359914743288121347778273306),(347,515036255499018370953050669192),(350,71636418373601597629653014),(351,708174246322318525155548987471),(370,12618009843414642122777),(373,291307961501672352278248294016345864134670),(379,12987503189936136970272),(383,1080969475564880016),(384,1072112596985051201050039861270),(387,34155069282441684479819793),(388,76473745650164369345388712),(390,6957173539756478022558477596229657),(392,1121529912307687559),(397,61056436032702362929070102),(398,117657945710681),(406,7626493056676983223126425174900808),(408,2157985701493418760629517609894028228553257134802367332358),(409,1139544862452236443),(412,12323339334091253866566),(413,954876934147858567),(415,87421711753366),(420,8154438275511772299406),(421,1121502422369673361),(438,1139542659268239532),(453,12987516755712211083296),(455,136902151102633),(457,136901614207129),(475,842270998598467723),(488,299615645461891771488432029721),(493,326708294157513406181957256344753058005006),(495,8855450571410420662287),(496,216059672625224),(502,7600770210677578539041),(504,8486430102296889712670),(506,827042477460455760500823244872),(515,792357796324581029851909455904),(516,1008911880251703329),(528,972895731106586825),(535,623997044287575758625586995374),(536,1433678),(541,1139547611231813809),(546,9298023790046486437952),(553,111611974123661),(554,114912522731674),(564,299616552525263421529146122272),(579,8117513250619136376978),(582,1121520016837714127),(583,116562259992721),(584,1121520016837697739),(585,130869134851607621483626527),(586,1139543211977072800),(589,123709286916241),(591,132506252378321),(593,864776900026572833),(597,133053390503966),(598,12987016787981905813536),(600,9187451436740136829100),(603,139102315061402),(606,968389930576674995),(614,931043344219167655751412285492),(616,28110329535413350150782982),(626,995394484165582994),(635,1121520015226888349),(643,1837521980254511180),(652,123709622509772),(653,136903762043084),(654,119311441690777),(655,73450729886136376067539078),(662,1085491220019675289),(663,136903761952921),(669,75264635291046463315312792),(670,1117015867454570648),(672,12550668447),(673,74961665925842512922214550),(676,8154397743114857177230),(682,1139547057717362845),(688,4575211411229903487004),(694,14832697501),(698,139104530211029),(701,1121520016233332893),(712,76473745650144028380225704),(721,12550750347),(728,75264635376620353927921863),(734,10552186154348875866134),(735,711654513233231905),(740,8523224525001301680266),(742,36271648864101102147436584),(743,1121528813870317752),(753,41210611520316187947307356373102362654),(754,1117024664621359272),(756,4575283464424284061736),(783,1819518576525467666),(799,75264598469620856327168181),(802,1121499123901980838),(804,8486331036855090684078),(807,9298262511619103187123),(818,9150666047630171045977),(822,1121530463204868153),(824,708166386717913395039578611738),(828,37480906526928132957757446),(832,37783396393906147640672288),(840,213856219643910),(842,216055242899462),(843,33853797224871843798065196),(845,213308745809960),(846,4316799350066922192914),(847,222652312666118),(848,224851335921670),(849,224853617901608),(850,3449143),(851,3023169),(852,3514655),(853,3547439),(854,3318025),(855,911230263720727431077590990865),(858,3449113),(859,3514649),(860,3547417),(861,14206428078128464511811598),(862,3416349),(863,3383583),(867,864778000343892001),(868,3547423),(869,3187015),(870,139103322087597),(871,11142297321521979711530),(872,213310893555784),(874,133605830877331),(875,164380478373928),(876,824246153520562329),(879,120960373112966),(880,1089973926376087722),(882,3481903),(884,123708548259985),(885,3186995),(887,87421443252359),(888,869282149592932502),(889,2892087),(892,3547447),(893,3350841),(894,136355885244595),(899,3547457),(900,7564079388915934544008),(902,3318087),(903,222656742391880),(905,1121502422638190767),(906,224306009833544),(909,36573289955642605348159528),(911,102266997989527),(913,34156139369251542462447686),(915,3481935),(916,255041945181199821217651351566),(919,3187027),(921,15054083459546891345990),(922,3383639),(923,3449175),(925,3514711),(927,9150593986187239162008),(932,279807093454708262015361998880),(933,113643491678320666228826199),(938,3449191),(939,3481959),(941,968361891486376071),(944,11806425149669892284448),(945,11806208973589243494429),(949,5030631860934444735308793803636880),(950,87971601817742),(951,932332544376094855),(954,7896026202252887867535),(956,1697978562063826976),(957,102816284000428),(962,1950094376806252576),(963,100061396852759),(964,1139544309810544779),(965,3383631),(969,126456320942227),(987,963870386016215063),(999,12618523262569463603279),(1001,8486340030308973068315),(1004,9150404801458388541468),(1014,1121502422638190758),(1016,463043376061025054576750100511),(1017,6715398548333900587023),(1019,5111783787408652459347398152741014),(1025,963870386419859479),(1034,8265105217604838694970),(1039,16913416378),(1043,8486466149785069477952),(1050,279794095989347741577211330592),(1057,1008923974476701785),(1061,279803768576640410460558196758),(1067,138553499009120),(1070,139102986346675),(1072,138553901662310),(1077,73449032767654550889013386),(1079,23879015370789649801011222),(1080,1008893188419747873),(1083,14832836817),(1084,34155991763778153507848224),(1085,11142342353119804121105),(1086,23878683279857277890461727),(1088,132504104575136),(1089,9150621011627119288416),(1090,3088695),(1091,871584749913088801011032358944),(1093,12550815771),(1094,3449209),(1095,299615645461891771489036132384),(1097,9150593986187708997784),(1098,1292599621294161976),(1099,133605160050886),(1100,3383599),(1101,3088671),(1102,299615645461932312132019552281),(1103,36574286124865180886564896),(1104,12654903332112488210463),(1105,13872496542763753201752),(1107,10588976097641707798553),(1109,118761685926023),(1110,36573843430029008950460454),(1111,8855148803293056737310),(1112,1117024664621293736),(1113,111610229284998),(1115,7084261359569871495198),(1117,1589837196700614712),(1121,968386083359498375),(1122,1008911880251637793),(1124,1094477525801844870),(1125,1013406134097330321),(1126,569517102945257196904988704902),(1127,11437526296992653131814),(1129,133605830647955),(1130,36574175493949131160223792),(1133,837771247731761298),(1134,139104596893867),(1136,995401079087431744),(1138,123709823385754),(1139,1139547611231568050),(1140,19647258394216945615552526),(1141,106115288629401),(1142,1013424278857834649),(1143,842267148361449518),(1144,1080987069696835665),(1145,968361891486441614),(1146,968361891486449817),(1147,111612980838539),(1148,8892199937223676919961),(1149,6752269527285920596103),(1150,3514721),(1151,279803768724178326555694850080),(1152,1139543211977146528),(1154,10537361542),(1155,162183602864200),(1157,123709890896079),(1159,1013430876666159264),(1160,1139534414675706009),(1161,139103322218696),(1162,130305081319584),(1163,1139531664957218976),(1164,139102114128026),(1166,113810124980367),(1167,123709286916303),(1168,1013430876330262681),(1169,87421577478278),(1170,10671579270),(1171,3383607),(1172,36574286156372784414244886),(1173,1445722008624758840),(1174,2629943),(1175,2398324453952576544793),(1176,2810167),(1177,195611453197918226425913270294),(1178,9335065930524431892640),(1179,2810143),(1180,26599578080260235488083990),(1181,4464634531228745654297),(1182,2547999),(1183,842260551761551505),(1184,1292563332980850710),(1185,2810191),(1186,106114617548960),(1188,16980353224),(1189,9150593984536427307062),(1191,9150593972441799458873),(1192,932347937941610635),(1193,106114953126063),(1194,102815008776326),(1195,788217906391629963),(1196,87971601784979),(1197,842261101920067731),(1198,1139547611231617208),(1200,102815008735374),(1201,115462546604170),(1202,788217356300238987),(1203,842269348257251467),(1205,1859791),(1206,113813077770374),(1207,1139547611231699122),(1209,19647258394225192422604814),(1210,118208238706835),(1211,87421577412742),(1212,113810125013131),(1213,120959836577951),(1215,1139547611231748312),(1217,34155069304946488477171729),(1220,1085473625149341856),(1221,86867928424477),(1223,123708011634841),(1224,26599578080260235488075790),(1226,8486340029205837258813),(1227,138548934615101),(1229,19647110820264355939139598),(1231,14508844000472858901004302),(1232,66800936496604915538591766),(1233,61056435924611024069853206),(1234,3481969),(1235,1116994424628682904),(1236,11806208971939372072977),(1237,1089973926376145066),(1240,1116998273120780461),(1243,12549775403),(1244,65289669010057027776749704),(1245,968361341193633926),(1246,118208171565207),(1248,16624574905800796888285198),(1249,7121280982050149761170),(1250,1918659564040838266886),(1252,4464548965583463874585),(1253,105561236906039),(1254,136352327213111),(1255,19647258394225192691040270),(1256,4464580488031405129753),(1257,9298167931629888307354),(1258,1116976274834137143),(1259,120960373448863),(1260,123159664599129),(1261,85222285721734),(1262,13872496542762075086873),(1263,108202661326189092844003375),(1265,11806461178466844147744),(1266,931005871429744064899861381174),(1267,139102315430088),(1268,113260436381843),(1270,1445686270402904086),(1271,19647258430258388293386262),(1273,16979501149),(1274,133605428256915),(1276,136353804386393),(1279,1080977169931051089),(1281,4206235996809310306322),(1282,1013416029702013078),(1284,96217938935951),(1285,100616656593031),(1286,1080969473349263407),(1287,1116998270905163831),(1289,8486470663288824971407),(1290,69521167673662056447795350),(1291,7969961830324536705174),(1292,1013428127551529110),(1293,133605092835482),(1294,599232499111764944048062873743),(1296,118211594215559),(1297,995413729243398294),(1298,936862535503896711),(1300,114912791191690),(1302,968389382498336903),(1303,1013430876397363357),(1304,16624574910307145563291670),(1305,136904298930380),(1307,1013430876330262673),(1308,15101305032),(1310,9187577558973267247304),(1313,614090802155988457352766619792),(1314,1859759),(1316,9150454355355659141272),(1318,1042418959786412277015595376678),(1320,123709555318944),(1321,9150598488137598763160),(1322,1974499),(1323,123709823721632),(1324,12987016787981636993041),(1325,133605160050838),(1326,133605831188693),(1328,1013412731167121555),(1329,12986944727638752886809),(1330,16980541665),(1331,136905573990569),(1332,118211594494102),(1334,26599578134303431016529942),(1337,14094540954),(1338,10551929440923711389721),(1340,1013430876196315281),(1341,120960373604556),(1342,16926990841650492131688462),(1344,614086269569752754112901161119),(1345,36574286084320138514333728),(1346,1013430875927601309),(1347,12550815903),(1348,1544788004408262688),(1349,29319698144468883111936022),(1350,106115221397657),(1351,123709622419609),(1353,12953518113),(1354,1950089428668399638),(1355,10551803340134145040406),(1358,139102986584269),(1359,510065452140446963264997556246),(1360,120960037904523),(1361,1292563883072307222),(1362,26599578134303431016497166),(1363,29319698112917294823981078),(1364,13577312604388730871887),(1365,26599578080272879938953242),(1368,24181431311140196295327758),(1369,8486475169637500305608),(1370,133605428486346),(1372,1121520017039089872),(1374,10551929453568162258970),(1376,37481017459623294560436276),(1379,1094498966614499475),(1380,138555109621880),(1382,9335174031211086110920),(1383,623997044361407791257462669479),(1384,9298276039463033012434),(1385,36574286156395326617550880),(1386,75264118786712700272099528),(1387,557138306314228841378277933192),(1388,29319845686895725909377038),(1390,115462278439051),(1391,11437373169657520209951),(1392,36573843362462369485094944),(1393,9335147005763957432527),(1394,102816283877533),(1395,806232304901111955),(1397,100949475365906288218857546),(1398,1040450275608510671),(1399,36574286084320138514137113),(1401,279794095952431733781381193750),(1402,5131994386817142767799981299720206),(1404,1085491220019650705),(1405,123708816728209),(1406,529893349359176874090021732504),(1411,1040449724778430602),(1412,1013428127820030159),(1413,14765211731),(1414,12618563786719705128982),(1415,1013429227600077003),(1416,133603213631642),(1417,1121529912979284173),(1418,26599578134303431016529945),(1419,131957301805227),(1420,1950094376806318112),(1422,16980287642),(1423,12953452601),(1424,12618009843415447429145),(1425,932345738918355079),(1426,36573216146123571549315086),(1427,990911229328965786),(1428,10589570629969407311928),(1429,15201256648396795215928),(1430,12655605966224877092920),(1431,83566574952471),(1432,139103321661585),(1433,86446313615642172389064735),(1434,14765604891),(1435,10552235715936553009183),(1436,34155991687204313848217632),(1437,102815075917981),(1438,34155991763778151293124625),(1439,118211594018951),(1440,1139544311555858642),(1442,34155991687204313848086545),(1443,972895731106177177),(1445,132504104468625),(1447,1139544311555875029),(1449,103375628089503363965288518),(1450,1094475326778867880),(1451,116008611299462),(1453,1139544311488717007),(1455,626431815611830702781243973664),(1456,12550815901),(1457,869287097596584081),(1458,29319845686869884500394006),(1459,1396214294534086678),(1460,1950157048700657686),(1461,118207768879242),(1462,1089992070465749194),(1463,828762947488833683),(1464,1085491220020101280),(1466,97318457401499),(1467,990905181410640010),(1470,37481017459623292949594152),(1471,1013424279059169433),(1473,136902150979737),(1474,136902151168176),(1475,1139544862318362829),(1476,100065759666233),(1477,8929264565456209174663),(1478,1085473625417654288),(1479,86446313061697219199238175),(1482,1121523865061171353),(1483,133605428011155),(1486,3579060207452397232153),(1487,8154411254464099434638),(1488,702645114417717281),(1491,65288746528717261354746001),(1492,86871888822305),(1493,11843318655411645177888),(1494,10551785325185745502233),(1495,15906521293),(1496,1139547611231625431),(1497,53199119357155448965939336),(1498,26297162157928485549760526),(1500,139104933011692),(1501,139104597450925),(1502,87971601719435),(1504,76473745663680668939780273),(1508,1139547609688015048),(1509,1121530462131069129),(1511,716156463526068362),(1512,34156139337730741036646417),(1513,133605428469966),(1514,8523224525001234464906),(1515,1842034374364004401),(1516,123624471480745503006031904),(1517,10551929453568162258958),(1519,136902151168160),(1520,121510599155912),(1521,1585381974309830744),(1522,120960373383315),(1524,1121529913046376658),(1526,1094493471136538771),(1527,1117015867454570701),(1529,139104530170069),(1530,869291496448450713),(1532,12987052816778589241376),(1534,9335169527061635563692),(1535,869291496448434329),(1536,1094477524124123270),(1537,569488992246678782149585657888),(1539,1139547609419407541),(1540,1121520014622720153),(1542,16926990841650492131713038),(1543,139104530170037),(1544,132504104632497),(1545,139104932995265),(1547,1121523315305357481),(1548,139104597442737),(1550,64684246680382504472526987),(1551,824246703410585742),(1552,97318457401482),(1553,614089896642359503180113969304),(1554,972895730905047175),(1555,932333094467477639),(1556,716152614832693382),(1557,4612122915974116933661),(1558,1116998272919207993),(1559,824246703410520199),(1560,102266796220470),(1561,1842004685268148230),(1562,123709890822301),(1563,1819489987075645487),(1564,12550750365),(1565,557138609431271579060576419984),(1566,8929264569304701395113),(1567,918831641232777354),(1568,614086269680446730454357508248),(1569,133603213615274),(1570,34155733468823776722681870),(1572,106115020095641),(1573,106114483224721),(1574,133603213394067),(1576,1121529913046163637),(1577,12550750355),(1578,85221950218374),(1579,7637672709877576908938),(1580,7933036814230610911367),(1581,139102315413658),(1582,8966158070098450612428),(1583,8486466127797655748697),(1584,100059920670745),(1586,98416425255046),(1587,8966135548799832473746),(1589,100065759387671),(1590,133605831139506),(1591,133605831139509),(1592,62871780292669494613074056),(1593,8966135551548611543186),(1595,11806208973588706598929),(1596,968391031765778567),(1598,1094492917622554763),(1599,1896045683048497174),(1601,1013430876934512799),(1602,1139534413736288416),(1603,132504104665261),(1606,139102986543307),(1608,1013428676837245085),(1609,139101778206877),(1610,534854175943384603354314457224),(1612,963870386017198219),(1613,13873054991866326212696),(1614,38219483530618670629929661365341126678),(1615,118761685377159),(1616,8264843959342521901081),(1617,1089992620221554834),(1618,8486511180284925698087),(1619,1139544310079357082),(1621,1049465171377447046),(1622,1035947225669755014),(1623,927828394320977935),(1624,13577312602188029493265),(1625,12617969311018801094687),(1626,106115020071065),(1627,7600896314770914394139),(1629,12987070831177165439005),(1630,26296202859679909463449614),(1631,12322934001327489499150),(1632,7600923336362504347663),(1634,788217906391621767),(1635,1094477525533655194),(1636,842269347921674374),(1637,9298276039463032791218),(1638,64987511270063823201181838),(1639,36574286124867380446691360),(1641,1121514518809747640),(1642,65289410570967669760229511),(1643,139104596877450),(1644,8855504605810728960144),(1645,1008893188151312417),(1648,8264857502583775559738),(1650,102815948431406),(1651,8929093428670369226921),(1652,100949106403997718168330257),(1654,12550750367),(1655,702645114417979425),(1656,510083890325488161882828259462),(1657,8855473062466562695215),(1658,123158188507169),(1660,8265069192107898028065),(1661,123154966519841),(1663,9298276039463033053394),(1664,98967926169768),(1665,106114953076896),(1666,7600878270131204579382),(1667,139104597442732),(1668,1139542659536691372),(1669,55617118610871343442477204),(1670,1121502421430042769),(1671,123158188392481),(1672,65289927304997658451706002),(1673,6494042137350181625991),(1675,9187577558973266985127),(1676,13577348635934797389872),(1678,9150449853946866901047),(1679,1094498969097560242),(1680,1085491220020134100),(1681,75264487577461392254812304),(1682,132505379938449),(1683,120960373448861),(1684,1121524415823773900),(1685,70124486651089690659840030),(1686,497712046973484638866670493838),(1687,279803768576604364068803043350),(1688,9150422813659485626426),(1689,9150404799260976144438),(1690,85772108046369),(1691,1121523865061171383),(1692,136902150955161),(1693,1117015863091470423),(1694,1094498418939207840),(1695,105563586494497),(1696,105563720744993),(1697,702645109115854879),(1698,1080981022584717456),(1699,1117015867252736089),(1700,1121515066753458342),(1702,1013425378637856907),(1703,75264635318065312367788238),(1704,123159664853081),(1705,106115221545133),(1706,8929061902373466046630),(1707,1085491218744606873),(1708,16980533461),(1711,8855364996965891448886),(1712,123705796829338),(1713,1013428127618662560),(1714,12987016787981637378080),(1715,123709890961623),(1716,1008925627905581208),(1717,106114214731921),(1718,9150454355355390812312),(1719,123158188458017),(1720,837756402579759239),(1721,10335526995),(1722,64987511229527029246443655),(1723,968372336846889098),(1724,1121528811319795872),(1725,599232499111769452597506064552),(1726,1974318),(1728,824246703410618515),(1729,7084252339176946802713),(1731,74961702814824861019668632),(1732,126457662332999),(1733,824246703410593945),(1734,106115221414045),(1735,6789226074074862731402),(1736,8265069165717538734161),(1738,136354877808745),(1739,9150688575523980214422),(1740,6715326496793754263686),(1741,102816619602094),(1742,132504104665268),(1743,48362899542837422411882630),(1744,133605092352135),(1745,1121520016233603229),(1746,139104395952301),(1747,131956832059439),(1749,16980476129),(1750,123708011634833),(1753,9150548930945954291766),(1754,13872496542763753201720),(1755,134156727894231),(1756,133605160050823),(1757,1841989291971141638),(1758,120959836577949),(1759,100616052662419),(1762,1013428676904624273),(1764,7121285486749356015784),(1768,76473708779200820958142636),(1769,131957301854380),(1770,136903225057464),(1772,76473745411448850015985837),(1774,8855148803289835233310),(1775,73146727512274246242238635),(1776,968375087236792467),(1779,16926990787607296603275286),(1780,1013416030842986649),(1782,133605092581515),(1783,102816082665619),(1784,8486430115490425069607),(1785,1139547611231748280),(1786,1523827),(1791,8855364983771751915550),(1792,96723215973969593341706272),(1793,86864572850191),(1794,9150620988537844391975),(1795,133605092442262),(1796,133606300901577),(1797,133605092892873),(1798,133606300901530),(1799,279803768724178316658479456278),(1800,12322780866295170981919),(1801,100949106358957323512569887),(1802,11437373169657520111647),(1803,106114684543121),(1804,1139544311555645621),(1805,720663361889624199),(1806,11806425149670160719904),(1807,34155991682700714220716049),(1808,1121502422369714342),(1809,2398328957001978265617),(1812,8855301948225745174700),(1813,1080992019110371496),(1814,106114617442449),(1815,9150512881256066572303),(1816,65289927304997659861041304),(1818,2064443),(1820,1695790),(1821,1013416029702013070),(1822,75264561364439886183399599),(1824,5111783787408652625982233968566452),(1825,36271648864101102483046444),(1826,102814740267142),(1827,788217906391629969),(1828,8486322008206566809616),(1829,716158662213771398),(1830,1121530462734844057),(1831,1013428677307007121),(1832,123705595469969),(1833,13577312602188029632529),(1835,1013428677642551441),(1838,139103321718937),(1839,1013430876934668495),(1841,86441110935733452277014553),(1842,123709823328401),(1843,139104933011676),(1845,123708011618457),(1846,136904298963161),(1847,1121520016233693344),(1848,9187491980133442781341),(1849,62871263855890825760325768),(1850,1823983689688825871),(1851,1094498419274686609),(1853,1121530462734917785),(1854,14508844018487257410486286),(1855,623997044361407791257462661287),(1858,1013430876397731993),(1859,5801363412875189371982506428325920),(1861,8855473083357954695207),(1862,11806461178467179749408),(1863,9150512902143969075257),(1864,9298276030114096889970),(1868,100063678832697),(1869,102816619585650),(1870,111225344855148633803726895),(1871,11806208971389213605905),(1873,26296202859679909463449626),(1875,569498361717041308289523449888),(1876,113252852031503),(1879,102816619380850),(1880,12987052816778924843040),(1881,9150233632238566301712),(1882,106114953125934),(1883,871584749912597875665628561425),(1884,10552357313124948500494),(1886,26296534923593984359268377),(1887,5030631862445970944682165109637176),(1888,10551893420373096783894),(1889,86441406191725022686732313),(1890,139104933027954),(1891,14508844000472858901004305),(1892,55916029138370894235951130),(1893,9335174031209408135340),(1894,931037304349329544275680493600),(1895,76473708774696118665003160),(1897,4868228962808583673061341435002906),(1899,26599578134316075467399182),(1901,23878683284360327426474001),(1902,9335174031209743712409),(1903,9150404794861318774800),(1906,1837521980522823709),(1907,1585388571379499040),(1910,1040450275608486038),(1912,11843201539279130247199),(1919,1932092624492609558),(1920,55009334778163521982291994),(1921,9798991883),(1922,138551015956659),(1923,55617266144289887205113992),(1925,105556941922329),(1926,1292580927314640918),(1927,34456636623030741790441478),(1929,47754340973901202896109582),(1930,4340945741489597362302450498011150),(1934,133603213615258),(1936,1396214294466838550),(1937,11437823592292419944470),(1938,9187573050425635963059),(1939,4665484102188652763256395961466894),(1940,3691789782859409328379071029248014),(1942,106113543676046),(1943,34230825868731988208249214549339930655),(1946,139104597442741),(1947,136902150971545),(1948,79171347030045),(1949,1523837),(1950,1080963428250927248),(1951,2064570),(1952,106115221414041),(1954,10551974491763392094230),(1956,1139544312495120556),(1958,11142342363015744405542),(1959,1445699466153213966),(1961,711654513232846881),(1964,8855473044873370263623),(1966,9150512885652569923662),(1967,12322785372643577421855),(1968,9335174031208602861721),(1970,10588940058398791647246),(1971,106114483216529),(1972,1522279351851835399),(1973,14508844018487257410486289),(1974,7084234306634415071249),(1977,86867928424473),(1981,9150620954450769600583),(1982,255042247670909137507758366745),(1983,79172421296209),(1984,111225640025575111036100625),(1985,1139542661885739180),(1987,255041944258723001544604901393),(1988,8486430081957669707854),(1990,16980541549),(1993,8117436673482283974801),(1995,1013430876665798801),(1996,86441406191734919298015257),(1998,1892398),(2001,9335151512112028336334),(2002,61056435924610470622994454),(2003,9150512907648506642489),(2005,132506251927705),(2006,139104932987061),(2007,1139540460647653546),(2009,990911229328998604),(2010,123709555277984),(2011,1288108110657085466),(2012,8782877617357913024864466516492302),(2013,9150269686871960772624),(2015,160950038534037874867708354574),(2016,515044718053547161499015979144),(2019,34155069282443334821085215),(2020,13825958035),(2025,106114885968032),(2026,2398324455051618361358),(2027,279800745413397015364444094489),(2030,569517103203394484604563046422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1c1e58043079d 0x143c1b184ef0e7a 0x111c2678ac08087 0x196c2c4858d0822) (w 0x1cd444688fd09da 0x143c37f87010e0a 0xa8408080bc8343 0x18640d083cb079e)) (q (w 0x3c0c35040bd804a 0x163420884470e2a 0x1cd447e84ed0b12 0x2a0c37f87050c6e) (w 0x1ef405e81170796 0x40c085810f022a 0x9425784c10086 0x2f628783630cf6))) (q (q (w 0x40611789770aa1 0x18b43198ccf0ab2 0x11c012850f017a 0x219c1b1802f009e) (w 0x40205ec00f1012 0x1fa080c04f0ace 0x1fe027820b00de 0x42c08acb2d09dd)) (q (w 0x12bc03f87bd13f2 0x2f442885670202 0x13a4027886706c6 0xbc543800f1012) (w 0x268c2a28e6680ff 0x14bc42887bd0216 0x17444bf85050a62 0x2c0c9878907c6)))) (q (q (q (w 0x18ec31685a10982 0x94017807f12de 0x3c404804f008e 0x1fe05c804e805f) (w 0x133c20c80d504ad 0x24ec32e81450682 0x111c03f886706ce 0x1ddc2c4858d0ab2)) (q (w 0x1cd435c86f90e86 0x42c0238b210e7a 0x2f6288800f1012 0xb9420b80d51405) (w 0x1cd40a381450682 0x1e043bb86b90df2 0x333c32d8447098a 0x18b41b38633113e))) (q (q (w 0x11c012861910ce 0x144400788090216 0x12bc47380d5895e 0x2f60278025017a) (w 0x941c88edd00fd 0x3d043de4101809e 0x45e017882d017a 0x8e431989150d0d)) (q (w 0xd641c68387199e 0x13c0238559022e 0x404433850f0412 0xbc41680bd0f7a) (w 0x245c47583d6822f 0x20b4104804f022e 0x2f605e87bd005e 0x844037c06f0511))))) (q (q (q (q (w 0xbc41680bd10a2 0x13a017c04f150e 0x17144e8406f80de 0x2b7a08bc241017b) (w 0xc341d381a18df2 0x3546598b150e7a 0x19ec02380250c32 0x1fa40078809009e)) (q (w 0x30620d9c653005e 0x22041ec855901fe 0x6cc3de88eb122e 0x1bc428804f008e) (w 0x10ec1ec40ff86b2 0x3fa0e5c0251826 0x13c0e588670a1e 0x1a2207fc06f10a2))) (q (q (w 0x11c012862d1342 0x14ea0e5c50f009e 0x9431d807f0202 0xd9c0d94101809e) (w 0x3fe07f83d68367 0x1dec32182e91e69 0xebc1ec82a71a06 0x3fe027802501fe)) (q (w 0x333a126c3330761 0x9e642882578a1e 0x219c12b86330395 0xbc3f48113008e) (w 0x21442ac800f1012 0x72e1ac804f0ace 0x1ef42a385451f49 0x72c31d83910c5a)))) (q (q (q (w 0x1fa40898047004a 0x21440078809005e 0x91a0e5c04f0ace 0x195c3d185a70112) (w 0x18cc10f86db068a 0x18b43de869f01b6 0x35400c835d06ca 0x5c40b78261095e)) (q (w 0x2f6c54b8cb309e2 0x1be439a888d157a 0x1d343a187450d92 0x404433850f0b12) (w 0x15cc42887d50396 0x9430c85590ace 0x3fc274804f008e 0x202401787e90226))) (q (q (w 0x3da419840d5801e 0x16c397865b04da 0x13c42c4858d0ab6 0x1cdc3a186571966) (w 0x1b0c35f888d0d4a 0x8543d187d51666 0x44c0128619043e 0x6cc40441018a1e)) (q (w 0x1fc433850f001e 0x1a4402d41b381aa 0x16242c680870ab6 0x1cd4364874317b6) (w 0x13bc0b8816f0e7a 0x40202dc11314da 0x16c257862d0c66 0x87c10a87a30faa)))))) (q (q (q (q (q (w 0x9428781b30f7a 0x3c40480ff008e 0x1fc433802f0fd2 0x18cc453405b81aa) (w 0x11c012862d1666 0x1ef41b3802f0fd2 0x3fc02d88510446 0x202406a807f10ce)) (q (w 0x5cc1864087801e 0x21c2578a6d09de 0x8743de89f90faa 0x219c02d88510446) (w 0x1fa408980d500fe 0x186400780ff1012 0x13c33d8047004a 0x2ba02dc02f09d2))) (q (q (w 0xc1c41d407f8a2a 0x34842c98863123e 0x8843d181150a0a 0x159c037807f0f7a) (w 0x12bc25c804310a2 0x44c0278047004a 0x20241b1802f0fd2 0x10e02d882d001e)) (q (w 0x15342c9844d02c9 0x190428289d90ace 0x13c27480430c5a 0xc8c4e2406f804a) (w 0x98c06e80570032 0xd0465984f10542 0xf3c55e8bdb0686 0x1c1c36486f90e6a)))) (q (q (q (w 0x2a0c32d87810eee 0x10c316863300de 0x20b4023802506c6 0xbc3f4811300b6) (w 0x13ba021c00f1012 0x9431d811300ea 0x18b42d084af018a 0x10c433896f0c76)) (q (w 0x3c01288090fd2 0x10e017804f008e 0x29b2037c199076d 0x1fe08980759116) (w 0x1fc40587f11001 0x1ffc6608ed6810f 0x116c5dc4087810e 0x18ec2e883e90d12))) (q (q (w 0x1a242a383b0815f 0x9402780430c76 0x239c43340c590ce 0x3fe7b281c081ab) (w 0x9402780c501a9 0x159c12b87e4818b 0x2a741f441018ab2 0x94316804f0c82)) (q (w 0x5be45b87da82cb 0xf2c20e83230d2d 0x223437f86590cb6 0x1b0c35f82cd05a6) (w 0x24c760899b197a 0x1b2459b41718226 0x72e3c081b38762 0x117c0b283e314f5))))) (q (q (q (q (w 0xdac166869682cb 0x195c3ff84930562 0x1d14364888d17b6 0x143c75880930e9a) (w 0x9b6329894f02de 0x95c40281711051 0x17ec3fc826d0202 0x15644a48567081e)) (q (w 0x18c42d085a502ca 0x3c012862d0c66 0x16c017804f008e 0xec40214101818a) (w 0x9b6080854702cb 0xf2c150832f0e35 0x8f4049899b02e2 0x3b0435f86ff1266))) (q (q (w 0x9845ed42978226 0x1b2437c877704c3 0x13bc536873d0e6a 0xb664458abc8563) (w 0x110c14b8907048d 0x7c1f7826307d2 0x1bfc70a84f3079e 0x1b0c35f86a50e6e)) (q (w 0x144c284811305b2 0x16c023882d00fe 0x12e425780c50086 0x3b4a00fc0250202) (w 0x3484732844d166a 0x14144a58d330b26 0x2cb4276424789d2 0x1fe2123c653048e)))) (q (q (q (w 0x21e2f985fb010e 0xc1c405429788be 0x13ac59885f30f2a 0x13a414b894b1a66) (w 0xfbc40387ff0ca6 0x3c00f83e9048e 0x16c017804f008e 0x12e425780c50086)) (q (w 0x7e13680250202 0x13b41f78087100d 0xbc0278047165a 0x12bc22f80c50086) (w 0x16c007826d0202 0xf3c2758f4e810f 0x202c16e83070116 0x164c690879508ea))) (q (q (w 0x14144a58d331662 0x11c00787ff010e 0x194c02d84e9009e 0x9408084b9018a) (w 0x110459a408784da 0x1fe4364806f157a 0x2ed427980930e7a 0x12bc22f8043008e)) (q (w 0x7c1f1826d0202 0x3e72123c0870226 0x20a4332888302e2 0x5c6287865309d2) (w 0x17ec11d89330ff1 0xc1c42d42978b82 0x128414b88270f42 0x13a42e181710b26))))))) (q (q (q (q (q (q (w 0xfbc1f585050226 0x5c40e5865882e3 0x1a243198623048e 0x16c0278047004a) (w 0x9b408080c50086 0x213a00fc087003e 0x1cf20b8c3ef0be6 0x34840b884f30366)) (q (w 0x12bc0218047003e 0x9b401281010972 0x143c28280870226 0x21c08982b1018a) (w 0xe7402380250c32 0x40425780c50086 0x31474c802f0fd2 0x7e02d882d001e))) (q (q (w 0x2a3a043cb5b0b25 0xc340b687b31232 0x44c33d8cb314da 0x30ec49a41018a0a) (w 0x18b42a686410872 0x2d840438101095e 0x11c01286190ace 0x10c1ce802f009e)) (q (w 0x209400787ff018a 0xcc2080c05b003e 0x1d0c32d865706ca 0x1b0c35f888d0d4a) (w 0x2c55e8aab001a 0x8bc31987cb02da 0x12bc3168d270aa2 0x1ffc08980470c32)))) (q (q (q (w 0x27d4062850f001e 0x5c6012805b0086 0x1d0c0c685f5105d 0x1ffc0b88cb30e6a) (w 0x1e6400f8825001e 0x16c08088290a1e 0x25ac318418d818a 0x1d0c39a8cb3095e)) (q (w 0x6342ac8eb10367 0x9408088290a1e 0x3c3ff80c5008e 0x40602d801f104a) (w 0x2384758850f0365 0x19ec02380250ab2 0x3c3ff80c5009e 0x63602d801f104a))) (q (q (w 0x2af461685051129 0x18cc0b68b31010e 0x5c431685511052 0x13c0238025095e) (w 0x3c3ff80c50ca6 0x40402d801f104a 0x11c03a4101831a 0x10c00787ff0226)) (q (w 0x20a203ac10100b6 0x1d4282850f010e 0x13c0128825031a 0x1d600f80c500b6) (w 0x13ca080c5a707e5 0xc14080c10101be 0x1c343b986eb099a 0x98c11886a30d36))))) (q (q (q (q (w 0xf2c1e783230782 0x3444687370dfe 0x2c3e886c30d7e 0x62c55e8ea31bce) (w 0x44c0b2816d0332 0x3c043894b129e 0x13c33d80470c32 0x194c1ce805b09d2)) (q (w 0x143c2828075003e 0x10c4fa80c50a26 0x17ec7c44165804a 0x388c16e87f91672) (w 0x11d424f879b107a 0x164c598811317a6 0x20dc3da88011d1e 0x141428a850f02ca))) (q (q (w 0x13c023800f004a 0x1d400f80c50ca6 0x4545948b8e82cb 0xc8c54141718226) (w 0x18b402b863301b6 0x12bc5ed8adf0032 0x454594892709e2 0x18641598b2b165a)) (q (w 0xe740278047004a 0x45608980c50086 0x3c4008e8f02e1 0x314329804f008e) (w 0x5c60b28075003e 0x5b432d889b1579 0x12bc31685510c66 0x10c023802500fe)))) (q (q (q (w 0x2f6203fc165018a 0xefc2428ee50e0e 0x2a0c44f82570f02 0x326c315418d8cb6) (w 0x1e041e087848367 0x1c541968bd70d46 0x1634223855b090a 0x22340d941cb9d62)) (q (w 0x201c2e281cb0e8a 0x11c01286190b42 0x1f641b7836b0cf6 0x194c027804316c2) (w 0x3141b1800f1016 0x1d40b881650bf2 0x9e013804e8397 0x72c34486330319))) (q (q (w 0x3c3e385f51016 0x59403a80c5008e 0x5c4027804316c2 0x6341b18114831b) (w 0x4560b28075018a 0x1d4062836300fd 0x5b4547867080ff 0x6362a685510872)) (q (w 0x2464239816d1f6d 0xfac3db8a8f0872 0x63425784ed09de 0x6362748b2d1652) (w 0x2a3c36685fd0ef5 0x21c48f818d185a 0x5c408a807f100a 0x11c007802502ca)))))) (q (q (q (q (q (w 0x10c02d802f009e 0x9e01380c50ca6 0x168440381b31015 0x3c01285f90bea) (w 0x20147588745111a 0x11c00788011296 0x7c062865309d2 0x13c01385670ab2)) (q (w 0x1b2437c826080ff 0x12bc6598a6d0e7a 0x186432d86330c5a 0x10c1ce8047004a) (w 0x1d403f83630226 0x647874115818a 0x2af456f84f100ae 0x1be439a83cb17b6))) (q (q (w 0x1e043bb87070d92 0x11c0128619022a 0xd8c0898043073a 0x456062807500fe) (w 0xefc02b801701b5 0x2f6c55e8e1515be 0x1c1c36486f90796 0x10c02382d8802f)) (q (w 0x4080416580fe 0x1dcc37584cd060a 0x8c4351869b0e1a 0xf3c13183230782) (w 0x1bfc70a8adf0796 0x44c36186bf0d4a 0x1cf43c0816506c6 0x143c28987d1002e)))) (q (q (q (w 0x11c0128619022a 0x7c021839d0cf6 0x13c01385730ace 0x31403a807f06c6) (w 0xf2c49688ce8003 0x741df83270b4e 0x1dc42578b530c72 0x158431686cb0e5e)) (q (w 0x106431986d10e1e 0x197432d8447099e 0x1d343c08eb10b1a 0x11c01286190e7a) (w 0x1f6c00f804f0cf6 0x16c000816f0fbe 0x314287800f005e 0x1cb474f848a802f))) (q (q (w 0x3b941f08bd70d46 0x1faa013c55b088e 0x163401384850bea 0x9e28787e11d62) (w 0x43c2d3869d119d 0x12bc20a84ef003a 0x1a8c316871d0e66 0x197432d826b0c66)) (q (w 0x1d0c3a28735111a 0xe7401283bf004e 0x143c00f87db0086 0xf2c1e782a10df2) (w 0x5bc3ef80170e0e 0xbc02d80c50002 0x1faa00bc047001e 0x17f42fa87f9111e))))) (q (q (q (q (w 0x21c28285f90fce 0x1f1400b87e50ace 0x1f7c0b787e116c2 0x3c012801f0002) (w 0x16c017804f008e 0x276a000c0c50086 0x317462d89e7087a 0x225c27f85a107f6)) (q (w 0x46425d8c6d1b72 0x940008847009e 0x140c0c78b06802f 0x7625d8c7d1c0e) (w 0x7e65a82151a05 0x12ec55a8c8d0389 0x1ef41b38cce804f 0x15bc2b3851d10a2))) (q (q (w 0x18cc40480270ab2 0x5c31685a10a0a 0x13c02384bb18da 0x940078001108e) (w 0x211c25d80d4801f 0x3c012804f0002 0x5e10e8594801f 0x9e0ca821111c9)) (q (w 0xa245b884991f65 0x1dc1bf8156805f 0x37cc61e4043846a 0x10c03b837f0ba6) (w 0x354c2db8d7a8087 0x257413e8d550472 0xdfc290866f180e 0x2e1403b404780ee)))) (q (q (q (w 0x3a422f85fe809f 0xd4458887f680b7 0x6fc322810302da 0x1dc1bf82bf0382) (w 0x8943d2808b03aa 0x1d610887eb01d2 0x35541ea8cd91771 0x8dc1198d530696)) (q (w 0x1fe03b87ed06fe 0x1dc11a85fb0611 0x3565ef8076818b 0x40606a82250f45) (w 0x137c691864f1b91 0x95412886691a6e 0x43e03b837f0c8a 0x1aa43b28cb100e9))) (q (q (w 0x8ec15d86e71132 0x32bc08785c30202 0x3cfc32282550ff2 0x844112807706fe) (w 0xb2c074845f01aa 0x1c4c2174075809e 0x1d603a8f3f00ee 0xc2411c8d531af5)) (q (w 0x1dc1bf8bc10086 0x8e41578daa81ab 0x191468b82710c8e 0x1d41bf804f01aa) (w 0x16dc33740d580ee 0x89466c868b0b1e 0x19145ef827104aa 0x35403a807706fe)))))))) (q (q (q (q (q (q (q (w 0x33645dc84aa81ab 0x8941218caf05d6 0x263c22f81d50422 0x10c165807709ee) (w 0x3543fc8075008e 0xdfc11d83d701d2 0x36b417e404780ee 0x354021804700fe)) (q (w 0x31411c404780ea 0x35402180471aa6 0x2e1403a807706fe 0x164403b404780ee) (w 0x11c028804f0086 0x366c68085a28087 0xdfc32282710586 0x2c021804f00ee))) (q (q (w 0x366c6808c5304b2 0xdfc32282710586 0x17fc021804f00ee 0x13c02186450586) (w 0x1dc1bf80e908be 0x14602380508087 0xcd46a48e2b0cd1 0x10c1bf8e4119ce)) (q (w 0x1fb471080510bf6 0x254c5c2407580ee 0x1442fd80750c7e 0xdfc563407580ee) (w 0x1d4129800b00ee 0x1fe02885fb0b42 0x117c4ff8197108d 0x2c6f081dd10a2)))) (q (q (q (w 0xf5408181d505ce 0x2b3c73f835117be 0xdfc074804300fe 0x94c03b80470bf6) (w 0x3cfa03ac05100ea 0x40c28f407f8086 0xdc6578acf07b6 0x3a422f87f91a46)) (q (w 0x1d40028043008e 0xdfc03f86450476 0x354c054403780ee 0xdfc03f8645006e) (w 0x3c141d6403780ee 0x1d40c880430522 0x117c03f80370bfe 0xb9c027403781d2))) (q (q (w 0x2f7a01bc03700b6 0xde03b803703aa 0xde01b85fb00a1 0x1dc1bf85f30c91) (w 0xbd45aa4043806e 0x10a023c03705de 0x207a021c03705d2 0xbbc0218047011e)) (q (w 0x2e1401b80771826 0x18f42d8403780ee 0x3d4c65087b88087 0x1ec41b88820808f) (w 0x12fc18b8630809f 0xd0c19080da80a3 0x5bc3f7405b868a 0x1de68e87fc80eb))))) (q (q (q (q (w 0x202c417836310d9 0x23e1b8889c80ff 0x3642054c4df0ca1 0xf42062c463197e) (w 0x20f43da883f1eba 0x78c3de40d59072 0x3a06dc7e910a2 0xfbc27640e9861e)) (q (w 0x43e31386888203 0x233c1b189271655 0x4661008c2e822b 0x55e2a98ca30aad) (w 0x59637b83eb1dfd 0x5be1a2893109e5 0x1f9a0b8cf591079 0x18a20c6c8070226))) (q (q (w 0x295440988190f9e 0x1cd43b185f50be6 0x1f543a687430e0e 0x211c2b981fb14c6) (w 0x149441688510f7a 0x25fc1ac85050a6e 0x37cc31d8c130ace 0x65e2eb8559004a)) (q (w 0x20ca0d9cc31101d 0x14bc5ca41c58cea 0x25240cb8f3e8397 0x282416441979e7e) (w 0xd1c41687610ff2 0x20243f48037062a 0x1cd42778b210212 0x298c3a687430e0e)))) (q (q (q (w 0x7761ac800f0a22 0x77442384bb1445 0x218c00785590e3e 0xf8c58b863b1832) (w 0x1f540f981971292 0x945dc856710a2 0x37cc704853a83bb 0x1e8a11ac5670c76)) (q (w 0x1fa441682d51ece 0x11ec7618b5f0c0e 0x17e42fd883b0ff2 0x26940128bb90bce) (w 0x298c3a687470d92 0x61451185a1108e 0xd6438f81dd095e 0x218c2ac87bd046a))) (q (q (w 0x25241f181970be2 0x21443ea81f3001e 0x7760128bb90ace 0x174426085a10309) (w 0x3d841c2897f0632 0x3c7d681dd0a6e 0x944a483e3032e 0x7c43cf41978ae6)) (q (w 0x77625187d11052 0x7ce3e186750f61 0x8d6417847b1049 0x3cfc73381971e7d) (w 0x34140c64197804a 0xfc427784ed1966 0x36e4423418d89da 0x3582121c5050a1e)))))) (q (q (q (q (q (w 0xb1c1d942478316 0x15ec250823e84a3 0x126c25282a4847f 0x2bec6b18519092e) (w 0x98e1c28e4c84c3 0x219a135cdb313c9 0x9b6416880913c6 0x219214bcd8f0ff1)) (q (w 0xcdc0b142a19772 0x7643ea42a582d2 0x12c7e041d98f46 0x18ec533404b85e6) (w 0xace181800e8563 0x20b215fc0371491 0x76c3eb42c383c2 0x24f40e141db8fd6))) (q (q (w 0xab406382fe8387 0x1794458859885b3 0xfcc36586b285cf 0x1324192803901f2) (w 0x37c35a8145028e 0x14540e08b250d86 0x4c35a81468073 0x30340e080390d86)) (q (w 0x4e1b38515020e 0x340a01cc3ed1049 0x37e1d883b3061e 0x2fca074c0e90049) (w 0x7b43e840f98afe 0x211c78087e883db 0x201475187e485d7 0xecc0b682ea85ff)))) (q (q (q (w 0xbae1ac830311b6 0x28ba182c41b09a1 0x2e1c5bb4307986a 0x7160e288108613) (w 0x231218fc6e91471 0xc860ea81dd0eda 0x3d844ae8a330a75 0x7943f543238c76)) (q (w 0x3db2192c82f0f4a 0x1e32193c7991f56 0xc9c0f081e51f56 0x60470d876c864f) (w 0x7545918408865b 0xac0124331806e 0x22400d433388be 0x308415b401b85a2))) (q (q (w 0xcde5128354856f 0x61a1a3c4730062 0x12342ca4187806e 0xa419b434b9ce2) (w 0x2243f54337868e 0x2fe442743478f4a 0x1fba1a6c84510be 0xcea1a7c7c103c2)) (q (w 0x2e9c01a8bef09c2 0xb6417d827111f6 0xf41258123019a 0x65a125c037013e) (w 0x1c2462c42d98666 0x27c20088c3091e 0x48c63c81d5007a 0xcce1bb8f0685f7))))) (q (q (q (q (w 0x3f40b184dd0181 0x2ecc03d80c7091e 0x3f41fc85388183 0x93c47d8ba7006a) (w 0x44419980c10472 0x27c01e82fb1646 0xb6401b81d5030e 0x276460140c18246)) (q (w 0x2d020c3c86310ce 0x93e65383e90a96 0xb642828c2513f1 0xcc4571828885f7) (w 0x235444785e703aa 0x3cfc3de837105f6 0x171401b882d05a6 0xc4c43182d910ce))) (q (q (w 0xbee2fa8025001e 0x17e442c8a0b1c72 0x94007830b0472 0xbec2fc88588617) (w 0x2ce217dc5fd0ff2 0xcc623a891f0182 0x1161fc80450865 0x252404380c1030d)) (q (w 0xdc4168c25008a 0xc4c2fe87f91e7e 0x177c17d8025001e 0x17d418582330bf2) (w 0x2444060418785b2 0x14140af888f0667 0x15d4060415f86b2 0x61c23a83311672)))) (q (q (q (w 0xb4c79f835902be 0xdc41685fd0ff2 0x17e442c85c505f6 0xc4c43182d910ce) (w 0x3062fa8025001e 0x21e20afc1d50665 0x11d45ad885113b2 0x20b41698f3f004a)) (q (w 0x10e4127418790c6 0x30940c38045066e 0x16842fe87f9006e 0x21642e282330bbe) (w 0x218c16c88670bf2 0xbec0af80c10bea 0x3c1898f3f0616 0x15143444187804a))) (q (q (w 0x1de42a8424f8c52 0x93c31986fd0e96 0x92c10382131ae2 0x21444238b3d0f46) (w 0xcdc21c8a8f0a3a 0x21642e285fd0ff2 0x17d443182d910ce 0x3cfc17d815f0182)) (q (w 0x61c282800f0626 0x3062fc85a1004a 0x11d45ad887910a1 0x57c0c385050182) (w 0xbec2fc88590b8a 0x218c2fe87f905a6 0xc4c4168f3f10ce 0xb6401b8025001e))))))) (q (q (q (q (q (q (w 0xb4c43c40c18bea 0x61e4218aee82bf 0x92e0128313001d 0x2c0128315001d) (w 0x1bf4344424f8182 0x65c2a6800f1e7e 0x19a16cc43f0496 0x219c2b388510bf2)) (q (w 0x92c0cb80c11e7e 0x3ed2060c24f05b2 0x2743fc424b8dd2 0xb6667f88aa849f) (w 0x1bc217dcbab0ec1 0xb74416430b8242 0x108455942dd8f46 0x744de8a728627))) (q (q (w 0x29418c43318976 0xfa402184fa814b 0x8146c040438a36 0xcde1078e468667) (w 0x215219dc20b1b15 0xd4640287b913a2 0x9821a9c62f10c9 0xd9c55142618436)) (q (w 0x28ca1b2c107175a 0x14b21b4c59514f2 0x13c21bacd571472 0x2b621bcc3ef0a1e) (w 0x155c2a884350ab2 0x1d0c773854c86f7 0x6fc55886bf086a 0x17a21bdc37b02da)))) (q (q (q (w 0x5f44ab437d8892 0xe0e1b3834286ff 0x2482134c51504d1 0x95403343978446) (w 0x88c5bf425384a6 0xe6e2b3855284ab 0x28e21cfc0371d9d 0x15f42ca43ad9c16)) (q (w 0x19641e48608876b 0xee66368864876f 0xf0e3b287430d5d 0x308a1e4cdd11a0d) (w 0x1e521e8c5f107c6 0x1fa46068d330376 0x3ca47938f15013a 0x1a418188c91006))) (q (q (w 0x9441d7816d038e 0x7544238085058e 0x101204ec5fb0bfa 0x1a2c01a85f107c6) (w 0xeac4698d1f0016 0x303469989908377 0x20020e3c8471e52 0x20fa128c7950116)) (q (w 0x317a1e9c7a70116 0x351c1e983df1b6a 0x249c39d877709e2 0x71c1288adf0dee) (w 0xdc40181d5108e 0xfac2028d2d0fd2 0xec418188c9006a 0xf641ac80b50376))))) (q (q (q (q (w 0x18ec31988eb006e 0x8e413f82731a0e 0x74a0e3c3d51c32 0x3dec54541bb8376) (w 0x6ec0818851113e 0x385c6a388f11d7e 0xb2414881c70422 0x18ec139827f013a)) (q (w 0x23ac68382390c66 0x7541ea8359108e 0x38642fb85fd07b2 0x27601b85fb148a) (w 0x6ee73385470309 0xbaa087c547021d 0xebc0dd89a70412 0x2741468def0766))) (q (q (w 0x7541ea8037148a 0x3d2411c409d87b2 0x27417482e305be 0x6ee1748d06813b) (w 0x8e40dd8335001d 0x17dc1e441bb85c6 0xdc0dd83d51c7a 0xa3437041bb813a)) (q (w 0x27601b809d0376 0x35b20ddc72b08c9 0xdc46e82a70c76 0x219c1b287d4838f) (w 0x9463de88090fd2 0xf5c1ec8dd91491 0x35b2146c237006e 0xdc3458e6719b2)))) (q (q (q (w 0x8942b382df8466 0xba6012809d051a 0x321a175c2231909 0xbac1748c13134e) (w 0x65406f42e9806e 0x1fba175c0250412 0xbfc12b880d1d46 0x1e9c0f3885486cb)) (q (w 0x221456f43d38fde 0x79c28787950cb6 0x44c04481c287bf 0xf7c402879f15be) (w 0x143c45d85868387 0xf4c0e187e5115e 0x1a1c181863306ca 0xabc0b68559075e))) (q (q (w 0x245c68183590722 0xf6444080df1896 0x9411b884707ae 0x27401b87f905d2) (w 0x1fcc0df41c385d6 0x1e0475186c907a7 0x227c32d8da5115e 0xbfc1b2850f0ab2)) (q (w 0x1a2c2ac827886cb 0xd9418183af0556 0xbac174809d108e 0xd640e1821f03aa) (w 0x32f21b2c0370722 0x20143cf87e50112 0xc0c345855904ae 0x5b41d983b10556)))))) (q (q (q (q (q (w 0x1fe4174884706ca 0x87c0ea82eb013a 0xaae01b83590386 0x1faa1b2cea307a5) (w 0xd946ee879117a2 0x3ac4287874d0d92 0xc0c1d9816d05fe 0x93446e85e70ab2)) (q (w 0x18cc34386891776 0xba401288470556 0xbac04e80370ff2 0xd640e1821f03aa) (w 0x21ec2f9886c8557 0xebc70a82871c0a 0x1b1418186a50dca 0x2240e08a7d0d86))) (q (q (w 0x20343f787a70226 0x211c1ac83910556 0xbac04e80370ff2 0xaae0e1821f03aa) (w 0xd963d38eb710a9 0x1d0c1b28eb110a1 0x2af41e943df8d7e 0x15643f4803707be)) (q (w 0xecc3458bb902da 0xf5464382a7055e 0x70c0ea821f0556 0x9404e884705d6) (w 0x2e2412b41c385d2 0x18cc153c86710a2 0xb7c3438bb90ab2 0xf5464382ed055e)))) (q (q (q (w 0xba404e8037108e 0x940e1828d03aa 0x3d413785cc8557 0x5140a38aa90f8a) (w 0x1ae44d28a751d0e 0x3c543a687470d92 0x141404285891e52 0x103c0208667006a)) (q (w 0x2c05785b90b76 0x6642b589490bf2 0x15643298c530536 0x1fe42d28bb90bce) (w 0x8a440180b5013a 0x18ec2d08ced034a 0x304c733810f030a 0x5b411982370732))) (q (q (w 0xaac1ac82e90766 0xebc181828d03aa 0x211c01281c3038e 0xd6467682ff006e) (w 0x7540b683030556 0x71c14683b3075e 0x211c01282e90386 0x18ec6834041806e)) (q (w 0x1dea057cc130082 0xdc32389ab1bbe 0x341c0578041013a 0x290a0d2cc130082) (w 0x26dc53e41c3806e 0x2f43d041c79cfa 0x2243c687a71c92 0xd9c3dd40bd868e))))) (q (q (q (q (w 0x267c0e38e050482 0x45c3f341c7817a 0x1eb43ed87eb0fde 0x1a941ac8e1484df) (w 0x33cc36183d50482 0x2f40e381c10596 0x3e3205ec03704de 0x269432b86050c66)) (q (w 0xb5436186c5111a 0x202c40381c10b8a 0x34cc3f9880d0f2a 0x1fe4401826f017a) (w 0x211c0e181d50422 0x2f601b81a5013a 0x26441f785f51001 0x34cc3f987af100e))) (q (q (w 0x75405e81a5108e 0x3c8a0e3c037013a 0x1aec36182870d4a 0x32ba137c2410382) (w 0x1dea146c26f0bea 0xd9c606829b8606 0x217c3d087bb0112 0x69402081c7051a)) (q (w 0x2743fc81d5017a 0x1fa401b82111006 0x9dc52440bd8422 0xdc05e81c787ae) (w 0x292205ec1a5013a 0x8945a583d71a12 0x6940208037017a 0x27401b81c6817b)))) (q (q (q (w 0xc3c126428d834a 0x17141a8424d8c86 0x2154652884f10a6 0xa9e01b82a68557) (w 0x1bf415385591f05 0xa340ea8d070c66 0x211c0d280bd0082 0xa9e04e80410ef6)) (q (w 0x211a157c0371011 0x214216fc03718d6 0x17d415342e9817a 0x23f4772858885d7) (w 0xd0c6f386f71b76 0xd9c04887cd0b8e 0x20fc137821913a2 0x1f846f8879b1072))) (q (q (w 0xa343fc81d505d6 0x211c05e81a51a8e 0xba416f809d006e 0x380c13787e885d7) (w 0x224009899085db 0x67417687e710be 0x75417580b70452 0x6946a3828d0ff2)) (q (w 0xb7c04e8847017a 0xd9c14d8a7c8027 0x1fe43f3885f0126 0x1b2473187e8816f) (w 0x2dc1f784f10e7a 0x1fe40ea80410026 0x2f40d28d47051a 0x4e16f809d108e))))))))) (q (q (q (q (q (q (q (q (w 0x1c9c1a18ce91f75 0x13c439e87390df2 0x20fa05bc24107de 0x20fa0cec3670bea) (w 0x23f43bb85f51d9a 0x6741a186f7124e 0x1fe40ea8241016e 0x2f40d28d47054e)) (q (w 0xba416f809d108e 0x6761468013041a 0x16343bd8b690e99 0xd9c2fa883908fa) (w 0x8340ce885f0f42 0xa9c0ea80410026 0x2f40d28d47051a 0x4e17482df013a))) (q (q (w 0x2dc0cec5f50f69 0x1eec17482df041a 0xa3415387f90026 0x211c05e81a51a8e) (w 0x24c0ce40b7813a 0x1eec05b87ad04de 0xa9c3fc81d50026 0x202416f809d051a)) (q (w 0xdb45fe4013806e 0x5942e040b78ef6 0xf2418186250682 0x17cc1ac877b1a0e) (w 0xbcc1ea82730502 0x8e412680b6817b 0x8346a38803017a 0x69400982af044a)))) (q (q (q (w 0x10401b8847013a 0xbe413b83d482cb 0x200c05e823902ca 0x211c112820d1a8e) (w 0xdc0d28041013a 0x8a205ec2af0026 0x17cc00941658aaa 0x29f428a87ee833b)) (q (w 0xb2c78942299e52 0x13c4114835907aa 0x244c2ea85c107d6 0x27047dc823b0e7a) (w 0x7541578847050e 0x4c2fc8caf1006 0x2f401b87f90422 0x341c32083d10d16))) (q (q (w 0x1040ce809d016e 0x5b41284013834a 0x189411c80130766 0x10468380b7066a) (w 0x874108819d034a 0x1dec1818037013a 0x33b2009c041013a 0x2743f4819515fa)) (q (w 0x59205bc0370082 0x2f400980b7036e 0x6940e381a5013a 0x92009c09d006e) (w 0xf541388239049a 0x2de009804111d6 0x1fac3f28d2b0bc5 0x329463f40bd8fce))))) (q (q (q (q (w 0x6f45b286c3100a 0x504014854908ea 0x5962ac816d0206 0x1d0c15d85891949) (w 0x6fc36286bf0dca 0x141443b8549010a 0x17fc05e816502ce 0x15640d386250b82)) (q (w 0x211c6e9868b0d0e 0x8240ea82cb0ff2 0x9ec13e80b702da 0x43c1818c5305fa) (w 0xdc4d580af075e 0x87c1ea809d1e7a 0x10447583d70446 0x2241ed40b78026))) (q (q (w 0x2014652879f0226 0x2247598aaa821f 0xf0c72441658fe6 0x1afc37282bb1d16) (w 0x43c0b281bf0d8a 0xb2c3fc8037017a 0x2f61eb81d507aa 0x20dc41e83c30f35)) (q (w 0x1b1435f87271ebe 0x56a0b2c8f1037e 0x1fac3f287e11a56 0x2f42fc8caf02ca) (w 0x26ac05780b707d6 0xb2c01b87f9108e 0x5b4104822303aa 0x87c17e827d1e7a)))) (q (q (q (w 0x23ac1ea809d07ae 0x2745ba80410026 0x4c02088eb07aa 0x1dec1d58fae815f) (w 0x2bc17a860f0472 0x27402088eb07aa 0x22641e140af8026 0x392451840b790f6)) (q (w 0x44c73e8caf0bf2 0x2dc40240bd8f2a 0x2f47b581131016 0x17e43f340b7806e) (w 0x226415c86cf195e 0x1e443f587e50786 0x1fe401b80b70fb6 0xc0c1d982870596))) (q (q (w 0x93414940b78762 0x2bc1d980b71822 0x754111821f0412 0x4c47583d507ae) (w 0x4e423809d0082 0x2144287874d14b1 0x1e8c0448bdb0d92 0x106431819710ce)) (q (w 0xc6407780f30aa1 0x276007856710ba 0x8f470a82670575 0x1b1437286c30d4a) (w 0x12540178900815f 0x159c2a8402f8ace 0x2f63188864816f 0x3ce257859d0c42)))))) (q (q (q (q (q (w 0x35d20b2c19312ad 0x232401241679b42 0x6760048007001e 0x1fe20d2c5230495) (w 0x44c3f44097812e 0x1e440f0878c834f 0x7dc0f287ac838f 0x365443141c7838e)) (q (w 0x8f61c483d68453 0x2192125c4bb10c9 0x18a4432424d861e 0x99e316886484a3) (w 0x2192138c8c910c9 0x12e443242738c4a 0x9ee30c84c284ef 0x2192140c4c110c9))) (q (q (w 0x189c432428d897e 0xa6e31e88648527 0x2192153c31710c9 0x286c43242af862a) (w 0xb7e56888648577 0x2192174c57510c9 0x2d3c43242eb9626 0xbce52e886485db)) (q (w 0x2e2a17ac89710c9 0x2ec443242f98c32 0xc3e30c8b6c85fb 0x219218acacd10c9) (w 0x2e5c43243179ab2 0xd1e6398864866b 0x21921a8cc6f10c9 0x329c432436d98a2)))) (q (q (q (w 0xe6630c8a1c8713 0x21921e1cc4d10c9 0x25bc43243c99996 0xf4e6dc886487a3) (w 0x21921edcdb710c9 0x37b443243df98ce 0xfc6706886487db 0x21921ffce0b10c9)) (q (w 0x3824432440f9c0e 0x104e73388648823 0x219220ac95d10c9 0x18646cb441793ea) (w 0x108643588648833 0x2192211cd3d10c9 0x1b54432442f9e4a 0x10ee4698864886f))) (q (q (w 0x2192224cbd310c9 0x331c4324457956a 0x117662e886488b7 0x2192231ca4d10c9) (w 0x3004432446597da 0x6160c2886488cf 0x2192235c97f10c9 0x6d4432446d9cee)) (q (w 0xae0158864836b 0x92043c08710c9 0xc4443240258c32 0x7600e88648623) (w 0x55a237cbe910c9 0x3b2c43241578c32 0x122e6078864890b 0x219206fc0df10c9))))) (q (q (q (q (w 0x90c43242b18562 0x14602888648487 0x219207cc0f910c9 0x3c7443243238646) (w 0x124e6218864891b 0x2192021c04310c9 0x296c43240818102 0xb6616c8864892b)) (q (w 0x219224bcb5b10c9 0x368443243318662 0xeb61d688648933 0x1e620b3c16710c9) (w 0xc7c732449d9dbe 0xf0e1e18cc8863f 0x1f5224fc24b12c5 0xf8c39f44a39316))) (q (q (w 0x153426a830e894f 0x2ae05587f8861f 0x82c61644ab8016 0x11640d844b98422) (w 0x13840d7445987d2 0x15a4542859708b2 0x94225dc2050302 0x6046b044bf895e)) (q (w 0x368a261c2050983 0x37a10ec21d0696 0x272c12b434b8432 0x1a1c319886710a2) (w 0x17b417882ef03ba 0xbbe2b385730ab2 0x1a1c1ac863304f1 0x17b44408c8703aa)))) (q (q (q (w 0x2f8c30b4279908e 0x22b437b85c311fa 0xc0c4168363119e 0x90428785590002) (w 0xfbc2f685f70ff2 0x9e4428883b10b2 0xbbc2fa85f310ce 0x9e62b38559108e)) (q (w 0x9244ea89ed1c01 0x33b40cc8c9d0016 0xbc468083b303ba 0xc0c1ef87f90596) (w 0x7e430b85f50bee 0xee42f9810301d6 0x92c511841107fe 0xcf44a48a5504f2))) (q (q (w 0x15cc2f68233046e 0x17b4345856f0ace 0x7e601285ed0542 0x104a124cba11059) (w 0xf40b542798ace 0x7ec0f642ef91d6 0x7b46c1882883db 0x3d4c3f241ed8f7a)) (q (w 0xbc679c87d483f7 0x103a1ffc56710a2 0x3ae1dc843b01d6 0x8244ab4347868e) (w 0x10464b381911932 0x180a145c29f0515 0x9542df44c988ea 0x3b448e44cd8d8e))))))) (q (q (q (q (q (q (w 0x2642478472899f 0x13662cc840889a3 0x248226fcb9f0b25 0x9413b44e18ad2) (w 0x3a12275c91f09cf 0x13ac23985450872 0x5040148031016a 0x1fa227bc0c101da)) (q (w 0x79c42844fd8b7a 0x6ba280c7e90f46 0x236c1e4450989ae 0x10a40b580df0396) (w 0x15cc2b884730856 0x9ec0d785450ada 0x52c1eb41cb8a12 0x62c4e1800e84f7))) (q (q (w 0xc84438827b0396 0x168427b8023016a 0x3b40a080290062 0x72e0ea80c10bf2) (w 0x38a213dc4e7091d 0x135426d816b05de 0x6be0ea81ae85df 0x53411c827d0089)) (q (w 0xbbc1f481af01f6 0x151421c8c3f055a 0x11cc06380cd0a96 0x2d40ea81cb04f6) (w 0xa40188023000a 0x17f42fa80ed0282 0xecc79f40458182 0x9400782930d12)))) (q (q (q (w 0x11cc15b854b0a8a 0x8c13d85fd000a 0x3b40a080290062 0xb5476340cd8182) (w 0x20243d188590482 0x5063f480fb90c6 0x17f42fa81030ff2 0x33402280c10bf2)) (q (w 0x33645084ee808b 0x1140a6c0250495 0x244724805a808b 0x17f43fc87f30112) (w 0x137a02ac39d00aa 0x165a0d7c4b5123e 0x4f410588ed1472 0x7240d741cb81da))) (q (q (w 0x11427a84f90b32 0x283413641af89d6 0x1cf471d81d50e0e 0x15142a58f97121e) (w 0x141426a849109de 0x11cc3fc85f509be 0x72c05680310bfa 0x12bc08181af108e)) (q (w 0xc606084eb008a 0x114076813112d9 0xc0c579882c835f 0x3c43188090f7a) (w 0x40c2fe87f90393 0x2c820e5c0c10bea 0x1ef47bf85111512 0x211c42888631012))))) (q (q (q (q (w 0x152c0e7820d0bea 0x3b4257813d015a 0x1140e580c10062 0x4744b640ad835e) (w 0x2b602280ed015a 0x6be02280ed179d 0x211c4288fa50f79 0x40c0d78b570262)) (q (w 0x6be05680450062 0x38141b283010e99 0x15644d1894b0a1e 0x20a20e5c8470aa6) (w 0x32944a78853106a 0x283433581cb100a 0x54c0a883030526 0x55c5438209040e))) (q (q (w 0xc40768103027a 0x1fe42fa8045039e 0x30405685f90bfa 0x6be0a681af000a) (w 0x21440cb831b10cd 0x40c0d7814d108e 0x3b448e80ad0062 0x217418c4031808a)) (q (w 0x3b4056c00f1e7e 0x1140ca85470182 0x133c02240318062 0x6be2a380ac829b) (w 0x3b40a681cf032a 0x30401881d5008a 0x7e00f83b28063 0x2d8a022c5a106a5)))) (q (q (q (w 0x56454640ed9ad6 0x53601b8005026e 0x2a320acc2c90ff1 0xdc002813702aa) (w 0x5ac03c88ea82ab 0x1409b821502aa 0x2a3203cc14d006e 0x1409b80790296)) (q (w 0x1fe203cc189006e 0x3a479f414b9c5a 0xf8c61a8b70829b 0x42c1c1415587ce) (w 0x514182814682d7 0xc477641cb888e 0x464725420d95da 0x7843de4119845a))) (q (q (w 0xb84689426d905a 0x9f624d859284f7 0x150a156c1310edd 0x2f6a170c4ff09ba) (w 0x77c3ef42ef927a 0x71e0e387b30f32 0x24003822d19e1 0xd02094c12902f6)) (q (w 0x3cfa0bdc6a50566 0x2c0cc807113ce 0x29a428180ef0806 0x1c6007824b081e) (w 0x6f20efc10d0ff1 0x214a116c341127a 0xc062ac85671d62 0x391a182c8850cb5)))))) (q (q (q (q (q (w 0x85c27042018402 0x126c48f84a88637 0x16645288dd50536 0x88c29a83911cf6) (w 0x11e0db804686a7 0x7ea03cc00900f1 0xdc4e14047808e 0x60e4aa818283f7)) (q (w 0x3121c1c0370821 0x8cc02540c588be 0x25e401885568097 0x231419386c68793) (w 0xf9e50c8a38864f 0x2af2201c5a1068d 0x2c9a208c1131e1a 0x158c2a9442990ee))) (q (q (w 0x39240b74491887e 0x2ed408983030112 0x211c3f488090002 0x15a44bc83e70d8e) (w 0x155c2a984af0062 0x247c23983eb0bf2 0x1fe4060843f0922 0x17e40a0416f8bfa)) (q (w 0x69c2fe87f90182 0xaea0a0c0c11012 0x50442381a7804a 0x5060b78321087e) (w 0x200c1558d3b1345 0x109c2358c9502df 0x155c26b8cad1956 0x55c42385530ae6)))) (q (q (q (w 0x10fc1e481408557 0x32b41a441418bea 0x1fe408787e48643 0x28f42128666821f) (w 0x3ac423a836508e6 0x44c3f743498b16 0x13cc333894b0a1e 0x211c1f58cab09da)) (q (w 0x1f9c7c087ee86cb 0x2f6a1e4c7eb0f22 0x10402acabd00aa 0x10ac33383c90226) (w 0xd9423984551012 0x1b2437c8735134a 0xd243a687430e8e 0xc8408780010526))) (q (q (w 0x14012824b108e 0x12bc2fa85fd0ff2 0x3042fc85530ab2 0x10fc2ab803112f2) (w 0x15cc00f8f3e8083 0x5040208cdb10e2 0x155c01889790aa6 0x1be402a401f887e)) (q (w 0x1fa479f88090d92 0xfac40184f30e7a 0x954266884702ae 0x15a42b283e708e6) (w 0x25e400f85671216 0x154c2fc84af0062 0x30421f80090aae 0x31c44e9401f8282))))) (q (q (q (q (w 0x123c2a983211c9e 0x14205842707c6 0x9dc26885f90576 0x10fc00f80250aae) (w 0x15640181c88083 0x5060ea82190426 0x160c3748dc500a9 0x1fe402081d50282)) (q (w 0xc8406085fd0bea 0xf8c01889790aa6 0x17e415d80050816 0x942ab827709a2) (w 0x341a020c43f003e 0xa4c07288cd1362 0x156423822b0002 0xaac02a821f02dd))) (q (q (w 0x102c423855704ee 0x154c2b985670576 0x75464a804680ab 0x159c2b9846b00aa) (w 0x102c65584270082 0x9dc190897909a2 0x155c2a985f90062 0x7c2fa80250576)) (q (w 0x30421f8009000a 0x140200fc5fd0ff2 0x10600f80a70132 0x5c10e84db1881) (w 0x15a40e3854f035a 0x18404c843f09c2 0x1040ea801f014e 0x242c2b28254808f)))) (q (q (q (w 0x11c36385bf072e 0x7c05380990082 0x242c2b284cc808f 0x2c242cb40558ad2) (w 0x11c02080550a9e 0x29c04c843f03aa 0x1e1c07d4041803e 0x15621f81a6808f)) (q (w 0x11a030ceb90fd1 0x10400f80990bea 0x1fe40608055108e 0x29c3f485f90bfa) (w 0x6bc1ef401f803e 0x66406080091bea 0x7e2fc85a1003e 0xd1a020c24b0aa1))) (q (q (w 0x197c128404780a2 0x156105837480a3 0x204c3ee8f990f61 0x2764598831c8133) (w 0x18cc25f40a79e7e 0x1efa072c8a30202 0x7a40f088531ca2 0x20bc3f581db064a)) (q (w 0x2b947e983b281f7 0x35cc2c4414182fe 0x1c1439a88fd09de 0x2ec01d41578dfe) (w 0x11ec1bd403b8836 0x40c1a240bb8126 0xd9c083822c82df 0x49401e82a4834f)))))))) (q (q (q (q (q (q (w 0x6be0c5834a835b 0x3cb419688b30aad 0x7264ba824b0302 0x724677875b01c1) (w 0x947b981d512ea 0x24920e4c8510f7a 0x28120edc1d50eb6 0x1d6c0e481db1376)) (q (w 0x76e0ea8bbd03aa 0x1e8a00bc569002d 0x76c109c7d503d6 0x5540e142198f7a) (w 0x5c15a85210a32 0x76c0e481d50432 0x12ec2b48c82802f 0x38b40e487bd0426))) (q (q (w 0x5e0ea80170ff2 0x9840e441559752 0x15a42df415582aa 0x70e00b815519b6) (w 0x1464226802508ad 0x336c0e185950b2e 0x5e0ea801702aa 0x55629185690b29)) (q (w 0x5540e1c1d90fd1 0x16520e4c1d5002e 0x7662918599075a 0x75400b81a50391) (w 0x7260768016834b 0x1f52061c1a50185 0x1f92061c0c30392 0x6940e480c30946)))) (q (q (q (w 0x46c4a484868187 0x92c17a849507f6 0x69406185008393 0x149c0928cd48187) (w 0x2234282865a834b 0x2c146850283b7 0x4844798c2708e2 0x86624c80b08427)) (q (w 0xc2c47980690425 0x84e0ea80170186 0x8640ca8a45068d 0x23cc03480370426) (w 0x30c00b830b03aa 0x2fd41c68d0a8427 0x315a071c0e30472 0x86618588f300d2))) (q (q (w 0x23ac11c8d8d027d 0x48407182190162 0x4fe18588f300d2 0xf6420c8cd90d1d) (w 0x4fc11988811e6e 0x1604511413f8242 0xc2c09f854707fe 0x5c0618c490242)) (q (w 0x2a09fc21303aa 0x251466280e381c6 0x23cc0348121027e 0x5c0618c490616) (w 0x3d9c071413f83aa 0x484624813f0eb6 0xc2c0ea88f300d2 0x38a09fc0170186))))) (q (q (q (q (w 0x1d6c18580e380d2 0x84e7b3812111e6 0x23ca10cc49911e5 0x864090830b01c6) (w 0x38e0ea80170186 0x1142fc89450161 0x3bc23285290152 0x864071800b051a)) (q (w 0x75447980690426 0x5c061813f0616 0x5c1c38a92808b 0x28243fc4017808a) (w 0x5e0128016808b 0xcfa054c52315ad 0x5c04d81dd0262 0x2a400b8d0e8187))) (q (q (w 0x4c40e680210136 0x148c06140a983aa 0x4c40ea80a9054a 0x7f442740a98042) (w 0x742061c82b0f42 0x2a609881d50152 0x1ef441681f70f45 0x2a400b81d50eb6)) (q (w 0x38e2d082de8153 0x26e2077c261038d 0x1ec1f4823907fa 0x327c063407b80fa) (w 0x231203ec1d5007a 0x5c0ea807d0b32 0x5c0ea84d90152 0x75426c407d8152)))) (q (q (q (w 0x692063c0a9002e 0x4c62cd8c350352 0x5a40b180fd00f5 0x4c4462803d035a) (w 0x75403e80c7024a 0x44203dc0a9002e 0x5c0ea807b0b32 0x5c67a407b8152)) (q (w 0x2a403d852300fb 0x102407781d680f7 0x1ee054801700f6 0x231436385231921) (w 0x2a400b81d5038e 0x75a03dc07b085a 0x1ec01e840904c2 0x1fa201ec0a9002e))) (q (q (w 0x1ef405480170586 0x31e0ea815500f7 0x58c06384e50b29 0x1ec0928523054a) (w 0x1f401e800703aa 0x1ee005803d8152 0x15a40ea85230b29 0x1f400b80ef00fa)) (q (w 0x1f400b8d4080fb 0x158c24d824880fb 0x5c0ea85950b32 0x14646a6800a8153) (w 0x13044ba803d0152 0x24940ea81cd0242 0xf449240a9807a 0x7544ba807a818f)))))) (q (w 0x75447a8d3480f7 0x7ac5de879881df 0x1f2c00588f50f7a 0x25d401e801701de) (w 0xef83aa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1458263),(1,220453289410566),(7,178),(9,139102583791803),(10,2312449739784081361135499582111767),(11,14429986849),(13,15975173127648921772049),(14,1040449722094108786),(15,1695883),(18,115),(19,1013430875390959775),(21,102816619053134),(23,139104395993248),(24,14161666199),(25,1139531666232582344),(27,1581239),(28,7600923336368410181665),(29,1188994835135143942),(30,14429511713),(31,62870636635062723996123271),(32,120960708722802),(33,75264155635162102235725938),(34,87420973473838),(35,1017931725500735602),(37,524949448326762066995364200593),(39,9150422813657874776121),(40,9187528011679912312946),(42,132506251944089),(44,91284893901607603404111910),(45,6287829244992428595538186706436102),(48,10552357352161302282254),(49,9150666050926625734753),(51,1035928528602734689),(55,102816284008587),(56,127008022642802),(58,9150449851754554531870),(59,9150449853955188408377),(60,869281600038428811),(61,118208171425825),(62,14429700129),(63,9150666030035837517881),(64,1013428123927109746),(67,9335065932173967745138),(71,299615645461932312132623532057),(75,79724190720046),(76,5801279234161443785724697627803695),(78,139103321931958),(80,716156463458951214),(82,544749839051600474697813344396),(83,963872584570445913),(84,1013428127752511521),(85,87420772081710),(86,120958762795154),(87,86743637538542289527496718),(89,927837191354318991),(90,963870386419859607),(91,139103322128538),(92,16980582620),(93,63472774930821287749353503),(94,124258908258418),(95,1139547610560651485),(96,1695927),(97,8486511185785705512993),(98,100953570727747032017616910),(99,118208171565089),(100,716156463458140176),(101,1139534414273044637),(102,240186967199498103152007438358),(103,123155906789409),(104,1695856),(105,708186330525489717430808944659),(106,41210936217151951820151936521968410656),(107,6125540257300004097690147737665578),(108,6937411062853300203674309803769935),(109,123155906756641),(111,869297543158382706),(112,720663361352769670),(113,9298276032315267891314),(114,62480652945560966867165760774480781391),(115,954879131560116373),(116,1532085),(117,124259243548786),(118,106113409425553),(119,968361341529309217),(120,116008879775878),(121,97863179329587),(124,139102516387954),(125,1080969474289303585),(127,279803768244540444497489870862),(128,12618036865563303231567),(130,1072111387911702669827462397966),(134,118210050777247),(135,39881505382408466216133134021791768608),(138,626464155262989642046305091622),(139,36574175471421784959868953),(140,100615985537169),(147,1008911879848984609),(148,7600882812768327278739),(149,788217356300263559),(150,1035946125621125267),(156,10588994101594923728925),(157,968389380350853254),(160,869297543158423709),(164,130869466852459754039705608),(165,106113610686510),(166,2064565),(171,97021979058146242017361942),(172,792727004046802990),(173,34155733468823776454246414),(174,68009899714168029768286241),(175,279805884528870633537433624608),(176,1892430),(178,96218006151307),(179,64987511229527029246386290),(181,11437526309087280939033),(183,1396198901304148006),(184,8855473096552094556231),(188,2139948428184489377798),(189,231450956193814),(193,7084391982655930638369),(194,1139547610090717298),(195,4543789635498434097596882393235481),(198,846820507706706249576388157522),(203,2039994),(205,15237960912789815353375),(206,1532051),(207,720663361822539921),(208,15975272211790069907487),(211,36572035410388216220696601),(213,87971601784977),(215,869297542956982386),(217,138550948839478),(218,132503701987442),(221,1945599024791339022),(225,86871888756769),(226,138551351525440),(227,864778000075456545),(228,5132021623311949659843731091824754),(229,381131705011954687059855483829009095147526),(235,864778000343957537),(236,1013428124397019250),(237,1896134748255715384),(238,1008911880117420065),(239,118210050646062),(246,1008911880117485601),(249,138550948593688),(252,139104395567159),(253,869296994677686418),(256,788217356501598353),(262,127008090284239),(270,1121520016166494365),(276,136355549855849),(278,16926990841650492131721238),(279,14765670539),(280,222104838832168),(282,8855365002463449587776),(286,136902151151776),(287,1121520013012082833),(289,608052477799702617),(291,123707608793245),(292,864776900563828769),(293,14430134386),(294,102816485367922),(295,79724190687278),(297,824254950284402785),(299,36574286124867380379582496),(301,1035929631336022183),(302,1974350),(304,123709487816849),(305,1121530462734835865),(307,134154512908402),(308,12618117929805699014681),(309,7626800098753644282063944331755574),(310,105563317084191),(311,463020706561940834398324834318),(312,842271545871089778),(313,134705409581170),(314,83571004416057),(315,14295916658),(316,139104932864114),(317,6457139642003507781767),(318,1013430876934668433),(320,14161174642),(324,139103322112160),(325,1342132616232787978),(329,134704335839346),(331,6789226065277897228334),(332,1013397337870090382),(333,136905641074802),(336,139104932954226),(339,102816350888050),(342,968387730009702535),(343,100617327632498),(344,1139547609419292786),(345,51),(347,62870562857093628412641416),(349,118211057238130),(350,71636418373601597629653014),(351,1116998822540869784),(364,76171477238713925323776114),(366,105562780868657),(368,74961665952865759953879190),(370,12618009843414642122777),(371,9150666052578712027296),(372,139103322153074),(373,1121520016703463538),(374,1139534964968824946),(375,11474266657253639839758),(376,85771571437601),(377,124259646742642),(378,118761685827698),(379,12987503189936136970272),(380,8523233532200489115763),(381,279803768576604373966018437152),(382,1139547609486778482),(383,4543710409148386094868209466605594),(384,871586261070430856250487660576),(386,1400686012351053880),(387,1013424278790725789),(388,76473561187221735862386826),(389,968380033428308121),(390,6957173539756478022558477596229657),(391,990911229396074611),(392,1121514514984001650),(393,8486475169637500330190),(394,9335174030109561127026),(395,16980287602),(397,123708950945945),(399,15100747921),(401,76473745564587181741637746),(403,8892195421527541555231),(406,87971601817735),(408,1040449725181190258),(409,1013410532143898771),(410,120956816351346),(411,1013406134097363089),(412,12323339334091253866566),(413,1013410532143874201),(415,87421711753366),(419,1017931725769457778),(422,871584749544235018415329902624),(423,9150296712871999447073),(424,124259243827314),(425,9187559536325937012850),(436,9187491979582747443345),(438,1121520564580032626),(442,132506251952281),(444,103367622153040725921095702),(445,63472184558449734371762190),(446,4575283467173063131176),(447,788217906391654539),(449,7896075761091853148299),(452,1139522869333803122),(453,12987516755712211083296),(455,136902151102633),(457,136901614207129),(460,569508639874179046496250486899),(461,139103322063002),(463,9335169528161147297944),(470,1013431426623348850),(474,1139534415279685789),(475,7627097171416228316218063256559649),(476,124259243802738),(481,842269347921576050),(488,1139547610090455154),(489,118761685311602),(493,134155586953330),(495,8338874179505261527154),(496,216059672625224),(502,118208976740466),(504,128107534303346),(506,827042477460455760500823244872),(513,1035946124278939762),(515,792357796324581029851909455904),(516,1008911880251703329),(519,118207835979890),(520,26297162157928485549760538),(521,139104932823154),(522,1139547609419415666),(523,120958829617266),(528,55617339931267281823285362),(529,1013428127148540018),(532,977398231155163290),(535,9187519005028198539378),(536,1433678),(539,124257096065138),(541,124255217016946),(546,9298023790046486437952),(548,120960574931058),(553,111611974123661),(555,120960709116018),(556,66498742439654141480640666),(557,842269348861263986),(558,8523368657785053610098),(561,1042382087290659613793833115686),(563,842257801975742578),(564,299616552525263421529146122272),(565,1139547610493419634),(566,1013430875390615666),(567,1121520566325100658),(578,9335174016363585175666),(579,8117513250619136376978),(581,139102986346610),(582,102816485163122),(585,102816485294194),(586,118761685434482),(587,1139534414810308722),(588,118207097659506),(589,123709286916241),(590,9150449851753615007760),(591,968387179918213234),(595,1117015867454496920),(597,716152614698434606),(598,12987016787981905813536),(600,9187451436740136829100),(603,139102315061402),(604,9150598470542459920441),(606,968389930576674995),(609,15100797085),(612,1657439569421631592),(638,10552249258070979641366),(643,1837521980254511180),(653,136903762043084),(654,119311441690777),(663,136903761952921),(670,1117015867454570648),(672,12550668447),(673,74961665925842512922214550),(701,1121520016233332893),(735,711654513233231905),(740,8523224525001301680266),(743,1121528813870317752),(783,1819518576525467666),(822,1121530463204868153),(828,37480906526928132957757446),(832,37783396393906147640672288),(842,216055242899462),(847,222652312666118),(849,224853617901608),(850,3449143),(851,3023169),(852,3514655),(853,3547439),(854,3318025),(858,3449113),(859,3514649),(862,3416349),(863,3383583),(867,864778000343892001),(868,3547423),(871,11142297321521979711530),(875,164380478373928),(876,824246153520562329),(879,120960373112966),(887,87421443252359),(888,869282149592932502),(889,2892087),(892,3547447),(893,3350841),(899,3547457),(903,222656742391880),(913,34156139369251542462447686),(915,3481935),(916,255041945181199821217651351566),(921,15054083459546891345990),(922,3383639),(923,3449175),(925,3514711),(932,279807093454708262015361998880),(938,3449191),(939,3481959),(944,11806425149669892284448),(945,11806208973589243494429),(949,5030631860934444735308793803636880),(950,87971601817742),(951,932332544376094855),(954,7896026202252887867535),(957,102816284000428),(965,3383631),(969,126456320942227),(1001,8486340030308973068315),(1004,9150404801458388541468),(1025,963870386419859479),(1034,8265105217604838694970),(1050,279794095989347741577211330592),(1061,279803768576640410460558196758),(1067,138553499009120),(1072,138553901662310),(1079,23879015370789649801011222),(1083,14832836817),(1086,23878683279857277890461727),(1089,9150621011627119288416),(1090,3088695),(1091,871584749913088801011032358944),(1094,3449209),(1097,9150593986187708997784),(1100,3383599),(1103,36574286124865180886564896),(1105,13872496542763753201752),(1122,1008911880251637793),(1125,1013406134097330321),(1127,11437526296992653131814),(1140,19647258394216945615552526),(1143,842267148361449518),(1144,1080987069696835665),(1145,968361891486441614),(1147,111612980838539),(1148,8892199937223676919961),(1150,3514721),(1151,279803768724178326555694850080),(1154,10537361542),(1157,123709890896079),(1159,1013430876666159264),(1160,1139534414675706009),(1161,139103322218696),(1164,139102114128026),(1169,87421577478278),(1170,10671579270),(1171,3383607),(1172,36574286156372784414244886),(1173,1445722008624758840),(1174,2629943),(1175,2398324453952576544793),(1179,2810143),(1180,26599578080260235488083990),(1182,2547999),(1183,842260551761551505),(1184,1292563332980850710),(1185,2810191),(1188,16980353224),(1189,9150593984536427307062),(1191,9150593972441799458873),(1192,932347937941610635),(1193,106114953126063),(1196,87971601784979),(1197,842261101920067731),(1200,102815008735374),(1201,115462546604170),(1202,788217356300238987),(1203,842269348257251467),(1209,19647258394225192422604814),(1210,118208238706835),(1213,120959836577951),(1217,34155069304946488477171729),(1220,1085473625149341856),(1224,26599578080260235488075790),(1226,8486340029205837258813),(1227,138548934615101),(1229,19647110820264355939139598),(1231,14508844000472858901004302),(1233,61056435924611024069853206),(1234,3481969),(1236,11806208971939372072977),(1252,4464548965583463874585),(1254,136352327213111),(1255,19647258394225192691040270),(1256,4464580488031405129753),(1259,120960373448863),(1260,123159664599129),(1262,13872496542762075086873),(1263,108202661326189092844003375),(1267,139102315430088),(1268,113260436381843),(1270,1445686270402904086),(1271,19647258430258388293386262),(1273,16979501149),(1282,1013416029702013078),(1286,1080969473349263407),(1287,1116998270905163831),(1289,8486470663288824971407),(1290,69521167673662056447795350),(1291,7969961830324536705174),(1296,118211594215559),(1300,114912791191690),(1302,968389382498336903),(1305,136904298930380),(1307,1013430876330262673),(1308,15101305032),(1314,1859759),(1320,123709555318944),(1321,9150598488137598763160),(1323,123709823721632),(1324,12987016787981636993041),(1328,1013412731167121555),(1329,12986944727638752886809),(1330,16980541665),(1331,136905573990569),(1332,118211594494102),(1337,14094540954),(1340,1013430876196315281),(1341,120960373604556),(1342,16926990841650492131688462),(1344,614086269569752754112901161119),(1346,1013430875927601309),(1347,12550815903),(1349,29319698144468883111936022),(1351,123709622419609),(1354,1950089428668399638),(1359,510065452140446963264997556246),(1360,120960037904523),(1362,26599578134303431016497166),(1363,29319698112917294823981078),(1365,26599578080272879938953242),(1368,24181431311140196295327758),(1369,8486475169637500305608),(1372,1121520017039089872),(1374,10551929453568162258970),(1376,37481017459623294560436276),(1380,138555109621880),(1385,36574286156395326617550880),(1386,75264118786712700272099528),(1387,557138306314228841378277933192),(1390,115462278439051),(1391,11437373169657520209951),(1392,36573843362462369485094944),(1395,806232304901111955),(1397,100949475365906288218857546),(1401,279794095952431733781381193750),(1402,5131994386817142767799981299720206),(1404,1085491220019650705),(1405,123708816728209),(1413,14765211731),(1414,12618563786719705128982),(1415,1013429227600077003),(1420,1950094376806318112),(1422,16980287642),(1423,12953452601),(1424,12618009843415447429145),(1428,10589570629969407311928),(1430,12655605966224877092920),(1431,83566574952471),(1432,139103321661585),(1436,34155991687204313848217632),(1437,102815075917981),(1439,118211594018951),(1442,34155991687204313848086545),(1443,972895731106177177),(1456,12550815901),(1458,29319845686869884500394006),(1459,1396214294534086678),(1461,118207768879242),(1463,828762947488833683),(1464,1085491220020101280),(1470,37481017459623292949594152),(1473,136902150979737),(1475,1139544862318362829),(1478,1085473625417654288),(1482,1121523865061171353),(1486,3579060207452397232153),(1488,702645114417717281),(1495,15906521293),(1498,26297162157928485549760526),(1502,87971601719435),(1508,1139547609688015048),(1509,1121530462131069129),(1514,8523224525001234464906),(1517,10551929453568162258958),(1520,121510599155912),(1522,120960373383315),(1532,12987052816778589241376),(1535,869291496448434329),(1540,1121520014622720153),(1542,16926990841650492131713038),(1547,1121523315305357481),(1550,64684246680382504472526987),(1551,824246703410585742),(1555,932333094467477639),(1556,716152614832693382),(1557,4612122915974116933661),(1558,1116998272919207993),(1559,824246703410520199),(1561,1842004685268148230),(1563,1819489987075645487),(1564,12550750365),(1570,34155733468823776722681870),(1573,106114483224721),(1578,85221950218374),(1579,7637672709877576908938),(1583,8486466127797655748697),(1584,100059920670745),(1586,98416425255046),(1595,11806208973588706598929),(1606,139102986543307),(1609,139101778206877),(1612,963870386017198219),(1615,118761685377159),(1618,8486511180284925698087),(1623,927828394320977935),(1625,12617969311018801094687),(1627,7600896314770914394139),(1629,12987070831177165439005),(1630,26296202859679909463449614),(1638,64987511270063823201181838),(1641,1121514518809747640),(1643,139104596877450),(1648,8264857502583775559738),(1650,102815948431406),(1654,12550750367),(1658,123158188507169),(1660,8265069192107898028065),(1661,123154966519841),(1670,1121502421430042769),(1672,65289927304997658451706002),(1676,13577348635934797389872),(1680,1085491220020134100),(1682,132505379938449),(1684,1121524415823773900),(1687,279803768576604364068803043350),(1688,9150422813659485626426),(1692,136902150955161),(1693,1117015863091470423),(1695,105563586494497),(1696,105563720744993),(1697,702645109115854879),(1698,1080981022584717456),(1699,1117015867252736089),(1703,75264635318065312367788238),(1704,123159664853081),(1711,8855364996965891448886),(1712,123705796829338),(1714,12987016787981637378080),(1715,123709890961623),(1716,1008925627905581208),(1719,123158188458017),(1723,968372336846889098),(1724,1121528811319795872),(1726,1974318),(1728,824246703410618515),(1731,74961702814824861019668632),(1732,126457662332999),(1733,824246703410593945),(1738,136354877808745),(1740,6715326496793754263686),(1742,132504104665268),(1743,48362899542837422411882630),(1746,139104395952301),(1747,131956832059439),(1749,16980476129),(1754,13872496542763753201720),(1758,120959836577949),(1759,100616052662419),(1762,1013428676904624273),(1770,136903225057464),(1780,1013416030842986649),(1784,8486430115490425069607),(1786,1523827),(1791,8855364983771751915550),(1794,9150620988537844391975),(1799,279803768724178316658479456278),(1800,12322780866295170981919),(1801,100949106358957323512569887),(1806,11806425149670160719904),(1807,34155991682700714220716049),(1815,9150512881256066572303),(1816,65289927304997659861041304),(1818,2064443),(1820,1695790),(1821,1013416029702013070),(1825,36271648864101102483046444),(1826,102814740267142),(1830,1121530462734844057),(1833,13577312602188029632529),(1835,1013428677642551441),(1838,139103321718937),(1839,1013430876934668495),(1841,86441110935733452277014553),(1842,123709823328401),(1845,123708011618457),(1846,136904298963161),(1847,1121520016233693344),(1849,62871263855890825760325768),(1850,1823983689688825871),(1854,14508844018487257410486286),(1861,8855473083357954695207),(1862,11806461178467179749408),(1864,9298276030114096889970),(1869,102816619585650),(1870,111225344855148633803726895),(1873,26296202859679909463449626),(1875,569498361717041308289523449888),(1876,113252852031503),(1879,102816619380850),(1880,12987052816778924843040),(1882,106114953125934),(1886,26296534923593984359268377),(1888,10551893420373096783894),(1889,86441406191725022686732313),(1890,139104933027954),(1892,55916029138370894235951130),(1901,23878683284360327426474001),(1906,1837521980522823709),(1912,11843201539279130247199),(1925,105556941922329),(1936,1396214294466838550),(1943,34230825868731988208249214549339930655),(1947,136902150971545),(1949,1523837),(1951,2064570),(1954,10551974491763392094230),(1958,11142342363015744405542),(1973,14508844018487257410486289),(1982,255042247670909137507758366745),(1987,255041944258723001544604901393),(1993,8117436673482283974801),(1998,1892398),(2001,9335151512112028336334),(2003,9150512907648506642489),(2005,132506251927705),(2006,139104932987061),(2015,160950038534037874867708354574),(2019,34155069282443334821085215),(2020,13825958035),(2025,106114885968032),(2026,2398324455051618361358),(2027,279800745413397015364444094489),(2030,569517103203394484604563046422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573951 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a45428459060d 0x2a425a80c701de 0x1ec03e40a983aa 0x31e090833e80f7) (w 0x31c0ea8bbd024d 0x1f4054801700f6 0x7740908d9e80f7 0xf400b807b03da)) (q (w 0x1f405481d512ea 0x5e01e807d124a 0x13ea01eca6907d1 0x7a442840318062) (w 0x1f61a7883080f7 0x7540a08bbd05e1 0x73408e87bc8153 0x2a40ca81ef0016))) (q (q (w 0x75415381410faa 0x2b9a054c025001e 0x75405481fb031e 0x3b43de40a9801e) (w 0x33c0f381e30f46 0x2a62c280a90fd2 0x15cc063c3350159 0x256419680e0819f)) (q (w 0x35bc67d81f50faa 0x1614054882d19ea 0x25640fd40a983aa 0x3c2070c209001e) (w 0x23cc5a3830b193e 0x3cdc433850f108e 0x382076c5050412 0x6540e640e1873a)))) (q (q (q (w 0x82408e80e11036 0x1b44d1884681df 0x1bc40e7830b0206 0x3bc4ad800b0322) (w 0x2a4070881b01da 0x22c1bd40e18412 0xf5c10f824b0f46 0x173c41d886308f6)) (q (w 0x3843f480a9041a 0x3912076c5290722 0xc441f88347008e 0x2e5401b80ed0b42) (w 0x23e2076c0250a52 0x11f43d1821f1896 0x17d441d809306f6 0x17dc12583510ff2))) (q (q (w 0x9407087e90152 0x49451640ef8b42 0x92c00f827101e3 0x3f405d883a81fb) (w 0x446054800f0496 0x218c01280e10fd2 0x124739413181de 0x22c55983130f46)) (q (w 0x2b4c1bd8505010a 0x3f4319883b08f6 0x3a44a9824b07b6 0x2a409887f9001e) (w 0x9443380e10fd2 0x3bc11488630b42 0xdc2d0834701da 0x149c0e44049804a))))) (q (q (q (q (w 0x319405680791292 0x1c479f81250236 0x940708037001e 0x4447ce40798092) (w 0x17cc43180e10fd2 0x126012804900f2 0xdcc19583290345 0x44c751834504ca)) (q (w 0x1b0c35286c10d7a 0x2e344314079957a 0x2ffa076c4810906 0x19411c829505c6) (w 0x9341d981b10552 0x3cfc10a8b610316 0x9433d855f0faa 0xdc06340658ab2))) (q (q (w 0x19443480250026 0x2b2063c0490ab2 0x13bc257800f17ca 0x3d1436187370ab2) (w 0x4c40d80c70faa 0x211c089806510d2 0x1fa401b88090092 0x104c43340ad81c2)) (q (w 0x19443480ad0a1e 0x9402488470ab2 0x3b437d850680cb 0x15440b68b6500f2) (w 0x1f5400783030526 0x50c1e280a91a72 0x1fa401b88090226 0x94335806501c2)))) (q (q (q (w 0x211c28788670722 0x2af2056c5050092 0x1d0c3648735161a 0x2a405685890e9a) (w 0x202402488470226 0x19407087e9006e 0x31e1f78430815b 0x13c406385fb10b1)) (q (w 0x2a42c487430e6a 0xdc404811300ca 0x12442380e10fd2 0x904790800e818f) (w 0x31c3fc8ec107e6 0x1c6439884b307ba 0x6406e86950006 0x2af427784f100ae))) (q (q (w 0x1b2437c873517b6 0x2a42c4874d0e86 0x202402488470226 0x9407087e9006e) (w 0x5b403c400380ca 0xc0c14986fb14e6 0x160c221800f0a0e 0x2a42c28d390faa)) (q (w 0x50c01b8809078a 0x105403280e10fd2 0x219c1c8866b09c6 0x9402488470a1e) (w 0xe05680030a0a 0xd1c023810d026d 0x2914012849507a6 0x16146a88505006e)))))) (q (q (q (q (q (w 0x4340cb40198006 0xdc0c989651932 0x9424a40498006 0xdc0028049026e) (w 0x2e72004c0030012 0x17ec4318d8908f6 0xc3de883b0bee 0x1fa40048065908e)) (q (w 0x3592004c01f0092 0xc0c43183410de6 0xd9c054800f0bee 0x202400187bd10ce) (w 0x211c0858049806e 0x6400187bd1012 0x1e601b801f1076 0x9402481030929))) (q (q (w 0x1e400f883b0032 0x40c03840098012 0x3a9c012804900f3 0xd9c2fb886308f6) (w 0x2a42c288670a7a 0xc3de80371012 0x2400f883b0032 0x4ec0c98d988093)) (q (w 0x94002824b0576 0xc01b851b087a 0x1fa2004c0490012 0x240cb838300ca) (w 0x218a004c01f0092 0x17dc2fe8859153e 0x42c00c80a90bf6 0x202400187bd108e)))) (q (q (q (w 0xeac1644049806e 0x127c24c8a2112a6 0x9c4126824b0bfa 0x1240078025032e) (w 0x2d9c13340498012 0x95c3a686330df2 0x19f44ee40658b12 0x249c47e87771d62)) (q (w 0x42c43483410dee 0xd9c05488470026 0xdc40480030f7a 0x127a056c00f0606) (w 0x92c2fe81670756 0x3a41388953015a 0x12443380090032 0x8a2004c025001e))) (q (q (w 0xde432e883b0bea 0x1bdc493873b0eee 0xd1c423810b0682 0x219c1b380190012) (w 0x202400187bd0092 0x3c1818025006e 0x262fd88590b42 0x28b200ccd0d0471)) (q (w 0x40c0858847097a 0x6bc3ea40499012 0x156420988691976 0x2a452c85890f46) (w 0x1bdc47e85f510c6 0x7c1388049068a 0x1ef40cb80e9004a 0x1fe442c82410006))))) (q (q (q (q (w 0xdc2fc88090012 0x3542024c00f0606 0x9c4024850507a6 0x3c0128197003e) (w 0xeca024c0030b0a 0x2c0ca80ad87da 0x354425e83d31a22 0x3a400780370a0a)) (q (w 0x31e0cb8025033a 0x65c01281990159 0x398c09c8868815b 0xf4c3f487d505fa) (w 0x127c13881950316 0xdc40480a9015a 0x20ec00487f90f7a 0x65c012800f0092))) (q (q (w 0x2b62c28003018e 0x1fa43ea81391d85 0x1ef405481950316 0x37600487f90006) (w 0x19ac39e83591529 0x12bc1498d691642 0xc0c2c289630882 0x3744d188f70216)) (q (w 0x211c009810b10d2 0x940cb80c7015a 0x20240548585001e 0x20ec00187bd006e) (w 0xf9422e40498092 0xafa021c51b0086 0xacc11640ad8406 0x72a063c10706ce)))) (q (q (q (w 0xd0c2c685890022 0x1ad43528743028e 0x145c1b386c30d7e 0x2c740738f928023) (w 0x13f471a84b70ae6 0x31c0b681770022 0x219c00487f90152 0x1fa408387d50092)) (q (w 0xc3de80371012 0x1aa406981788023 0x1bdc02b80910d6e 0xc0c0d38341181a) (w 0x41c008881b16c2 0x243fc80a90fd2 0x145c01b880906ce 0xc3de804910ce))) (q (q (w 0xc02480ad0faa 0x15cc24540098faa 0x1f540048025029a 0x10ec0ca83de8013) (w 0x1c4207824b0b42 0x41c42387e9004a 0xdc40481030216 0x2b02008c0030f7a)) (q (w 0x3dc07a841f088e 0x162465d89dd0cba 0x1ddc0a281470b1a 0x1bdc49386b711fa) (w 0x3c01283030682 0x24008851706ce 0xc3de804910ce 0xe05480371012))))))) (q (q (q (q (q (q (w 0x2620980bf08d5 0x277c1a2830301e5 0x5454540118482 0x272433f8256815b) (w 0x1f4205fc3710d02 0x2a5439e40c78ae6 0x38618182e501bb 0x11ba073c36702f5)) (q (w 0x12442840ed84ee 0x1940cd87428093 0x2a6054885080cb 0x3be2568eb1107d) (w 0x3ce746817b0e01 0x6dc19384a50b2d 0x3f1c43140f583aa 0x206c2fd87f91076))) (q (q (w 0x6dc67a80f78be6 0x436207884681fb 0x3ac207ec5f901f9 0x196089850f00ca) (w 0x117207ec0fd1059 0x4462b185651ace 0x264698804f1651 0x3de07b882c8133)) (q (w 0x358418781891451 0x46e2b485970b2a 0x7541448a570065 0x112479f8d410ad2) (w 0x940db8d410ad2 0xce06080f701fa 0x3f207bc50504f9 0xce79f8033013a)))) (q (q (q (w 0x3cfa07ecb0f08ad 0x28dc0e34131813a 0xdf209bc1d50636 0xf1c68c86090546) (w 0x1eec2e2836b06de 0x132209cc3710f7e 0x141434285930bce 0x26946da865d0c66)) (q (w 0xf2c3808703111a 0x295c6c3413b8b8a 0x2cc4130821b0936 0x12dc3e8413f8afa) (w 0x159c0634141816e 0x50e1298354818f 0x100c09ac13500cd 0x92c20780b7102e))) (q (q (w 0x1f220a2c82302da 0x51e033800d0cf2 0x10d408089431c21 0x15cc25b8553095e) (w 0xfbc0b6850f028e 0x51442380c11026 0x208c2fb87f91032 0x384400d872a828f)) (q (w 0x26411084350f2e 0x205c2b3802f0aa6 0x6dc2fb87f9028e 0x204c1f7882302da) (w 0x20840a288470182 0x6e0198819004a 0x11ec0ad81b91515 0xa4c344402f8a1e))))) (q (q (q (q (w 0x2dc2b3800f0133 0x6c40e802f102e 0x5b4060881307de 0x51442388191046) (w 0x6e01980251042 0x156434482930aa1 0x205a032c00f00ca 0x211c4108065013a)) (q (w 0x51400d80770ffa 0x9401988211046 0x4d4207401b82da 0x273c0dc815680cb) (w 0xc2204ec16d079a 0x3c4b185730526 0x5b403380050faa 0x1e8a0a2c0c102e6))) (q (q (w 0x1f5441d8af91db6 0x219c0a280c710a2 0xe8c0b985f70ff2 0x51643480c10752) (w 0x32dc3eb83ef005d 0x3320a3c1b70fa6 0x336622847b0372 0x384c2d6836f0489)) (q (w 0x1c1c39387570796 0x1b6c39e87390b3e 0x30cc34f81010ea2 0x5dc066885b02e2) (w 0x48c3da40cd82ea 0x48e1ac83710286 0x8c43fc82d70139 0x2b841b5836f0246)))) (q (q (q (w 0x20f441c85c50d3e 0x154c2578435019a 0x211c0a38573096e 0x19c0328243001a) (w 0x5d40bb817302da 0x85c13a4065867a 0x218c428890f0276 0x154c06387d510b2)) (q (w 0x1940a080c704ee 0xe8c0b9816d10ce 0x51479f80c10752 0x19600d80250066) (w 0x27608181130219 0x1f643e380c793de 0x6cc1b180c6819b 0x19406680cf10e6))) (q (q (w 0x6c0b983a70746 0x2d1200dc02502da 0x2cc43d040658912 0x2bd2063c84f0f76) (w 0x98424340cd87d6 0x156406640cf8ace 0x4d42c48a690a06 0x33612580670486)) (q (w 0x21442b38af9090d 0x21f416887a3019a 0x1afc3a188671076 0x17dc3fc81b7037e) (w 0x3aa4060812d0496 0x4362fb87f90182 0x48e7df83a10799 0x12bc2a68b310715)))))) (q (q (q (q (q (w 0x3df408084350f7a 0x216441d80a71c26 0x48c16887a310ce 0x1cdc39386ff0e86) (w 0x6fc36186c50d7e 0x17dc3fc80c10066 0x1fe40868ea9108e 0x6c40d80c10bee)) (q (w 0x3da086c033004a 0x18cc42888a30ace 0x16841ed82ed019a 0x336060883b10b2) (w 0x33442380a701c9 0x26943a18e530f46 0x1b1435f888d0e6e 0x21642d081bf0d86))) (q (q (w 0x2b4a066c0c11076 0x396031824308f6 0x18cc07280cf10a1 0x219c2d0824b07b6) (w 0x30441d88630f26 0x214423d8014819f 0x24e408487bd1662 0x33c42380a707de)) (q (w 0x8a4066808b0f46 0x219c42c88631076 0x30400d8033021a 0x5679f81b7004a) (w 0x143c1bc8d6510b5 0xd8c7518846814f 0x3c40483470606 0x6c00a85a110ce)))) (q (q (q (w 0x5679d80250066 0x20b200dc51d142d 0x143c0804015802a 0x12dc02084af108e) (w 0x1ec00a40cd8ae6 0x244409b8d4280f7 0xeda067c1d5036e 0x22343b286850c66)) (q (w 0x1c8c392878b0bce 0x31c43040e588c2 0x153421a80e4818f 0xe413b85c507de) (w 0x4fc07d847500fa 0x211c0ea82891662 0x3cfc6a08569002e 0x35042b480f50f46))) (q (q (w 0x6dc03d80c7004a 0x540f281e103d2 0x33c79f40338066 0x350403d85690066) (w 0x564168015036e 0xce1af82db079d 0x117201cc1970029 0x1ee1f183e50a4a)) (q (w 0x156428283d30dbd 0x1f61258b65154e 0x92c76282fd1a9d 0x16546e28a38818f) (w 0x39601b8130819f 0x10a067c225019d 0x2142021c24b05d6 0x39607280038006))))) (q (q (q (q (w 0xda207ac22306e9 0x16a067c0cf1cda 0x15e02b82410122 0xfdc28e80310035) (w 0x15c0e0401b87d2 0xc636486f9037a 0x48453d8559110d 0x92c2d0801d0662)) (q (w 0xfbc056401d868e 0x12e025823880b7 0x97a048c085039d 0xad405840ad856a) (w 0x3de14887f88163 0x1fe207dc2c70ff1 0xb043fc4109858a 0x48e15a825a821b))) (q (q (w 0xe62096ca450ff1 0xe3c3fc4135856a 0x2ce15a80b2826f 0x1fe209dc8cb0ff1) (w 0x116c3fc414192ce 0x51615a877a8287 0x1fe2037c06f0ff1 0xdfc3fc412b8256)) (q (w 0x53615a82b6828f 0x1fe20aac3370ff1 0x9ec3fc41578786 0x4a615a812882b7) (w 0x43a0b1c2010ff1 0x5943fc410f856a 0x59e00b884682cb 0x7540e68775039d)))) (q (q (q (w 0x294c0254169802e 0x1314080404b8936 0x35942c3816701b2 0x1dfc3c5873511fa) (w 0x3662e2865d0eee 0x20443b084630e01 0x1714072833d00ee 0x16a03bc2411042)) (q (w 0xe9441a41718a1e 0xb4c12080770d9e 0x1de3b086ff1132 0x5ce0ea83b51a81) (w 0x204c3cb85c51c3d 0x7120bac819103a 0x2bec0eb417781ca 0x5cc29a8a33038e))) (q (q (w 0x5e6257854c82e7 0x6261e5892d15bd 0x20b20c7c2071931 0x543f4419181ca) (w 0x24645e4419b81ca 0x1d1400e41a39292 0x40c6bb817b003e 0x3c6fa833d00e2)) (q (w 0x179c3a4401d832e 0x69620982a10ab2 0xef43ea818102c5 0x1944ec87a315c2) (w 0x8a4054834700ee 0x218c42c87e906c6 0x1684416886710a2 0x546fa881b067a)))))))) (q (q (q (q (q (q (q (w 0x8dc229407781ca 0xcd40b180a50632 0x2962b981811926 0x40c3de8a590191) (w 0x1c140798ebd11fa 0x2943ea8763077a 0x3c181881b10c6 0x20b41b1801d108e)) (q (w 0x29619e8df501ca 0x276405282fb02c1 0x1fa41b180a9003a 0x20b4433885110c6) (w 0x56072801500ee 0x5200ec5290419 0x4c200acf3f032e 0x1f5200ac015067a))) (q (q (w 0x1daa03bc7a303e2 0x5c0ea8ba10196 0x1ea40fb87c2814b 0x32e6be80148193) (w 0x1bdc2ac88fd1d61 0x211c4ec88cf022a 0x168442c83470482 0x21440658191067a)) (q (w 0x32e00783031bea 0x219c06585f30029 0x65c19e81310152 0x1e8c0fb87bc802b) (w 0x5600a8f3e8197 0x30606080f39012 0x3022098c0150365 0x39401c4163870a)))) (q (q (q (w 0x47c05040398fd2 0x69e060883a8143 0x1e8a0d4c1050375 0x17143de80650142) (w 0x2164433847b011e 0xa5c1ac80c11076 0xe40318005000e 0x65c7ce80f30322)) (q (w 0x3641ac8a1480cb 0x30441282430496 0x8d441880e51056 0x18c09980c101ca) (w 0xd6417d80d4811f 0x126450a8ccd0a0a 0x18c099824b092a 0xe401280f3011e))) (q (q (w 0x23e0cb80c100ca 0x16c09881a51295 0x1ffc4008d5f100e 0x94060801501ca) (w 0x286047884700ca 0x8d441581711061 0x4c606080e5104a 0x171437788f102bd)) (q (w 0x20fc06a88390a1e 0x20642e2815e82e3 0x38ba0afc821102a 0x16c2878d470dde) (w 0xb4c09783ef0352 0x19d409c405b88f6 0x269470e8995067e 0x1d343a382fb0e0e))))) (q (q (q (q (w 0x16c42f834d0a1e 0x4c40b8847b02be 0x1940128063025e 0x28404788470182) (w 0x1c202dc1970072 0xe407980638266 0x74a047c05b004a 0x4145ea80850326)) (q (w 0xbec157874d06b2 0x219c4ec800117f2 0xe41698847004a 0x64407981a708f6) (w 0x286032805b011e 0xca41dd83a101ad 0x1d3438386ab1c3a 0x34ec17d8d65009e))) (q (q (w 0x3cc0d380a1023e 0x16c2d28039002a 0x644169808f108e 0x2144431819700ca) (w 0x81c4928d8a80b7 0x82c72e40658dde 0x19cc0ba8823009e 0x19dc060805b1042)) (q (w 0x2492027c19b0322 0x13c09d8155025e 0x65c0cd80f300b6 0x5540978922809f) (w 0x1a9c63b408f8276 0x1f546ca82dd1ca6 0x30407287a31076 0x594196800a8143)))) (q (q (q (w 0x28440d40d7840a 0x10dc06b808f0322 0xe402780f30b42 0x13e0cb886300b6) (w 0x114005812f0531 0x23e1028333028e 0x148412583131571 0x2ef4617800a8143)) (q (w 0x369a06bc20f1b7e 0x2c2027c04f0182 0x1db4196855300da 0x41610285690302) (w 0xcec60f80690b91 0x2a042c941318416 0x15341f1844d121e 0x18c344829314f6))) (q (q (w 0x3cfc00782e90ace 0x30402d819b1bea 0x13e0cb804f01e6 0x13a02dc0e519ea) (w 0x66c06b80638152 0x64209cc0151012 0x54404808f00ee 0x4e4031804f0336)) (q (w 0x1a22047c0c11b4e 0x14cc2e0891304e6 0xd5c79f8ad705ce 0xbe412c802d0042) (w 0x1a4058838106ee 0x47c19d8c1f0262 0x18c7ce80c103aa 0x54404819b011e)))))) (q (q (q (q (q (w 0x322010c139009e 0x840c880a51e76 0x3040cd813900c6 0x138c72b4021809e) (w 0x75c29a82631cca 0x754072805b047e 0x5402788090042 0x375452883e8805b)) (q (w 0x15ec29a83851a8a 0x39446286c7038e 0x202401081d50182 0xb60168015009e) (w 0x362c60f8b6f18a9 0x4640f6405b870a 0x18e0ea8c2f00b6 0xa5c21085c90269))) (q (q (w 0x5f41c2811f183e 0x7740938d810db2 0x20240ea80e500c6 0x16c69f4063802a) (w 0x7540728c2f047e 0xb403180151012 0x64202dc04f0042 0x18c0ea81630196)) (q (w 0x13c4048021005a 0x6a2010c05b002a 0xb604682d108fa 0xcb4005806d0851) (w 0x1db42cb8b710b2a 0x8142b481810252 0x13e01c80210182 0x49a02dcd7d0041)))) (q (q (q (w 0xcb4492804f0db2 0x202408c81d501ca 0x922027c039002a 0x2cb4066406380aa) (w 0x219c428885906e2 0x351c41687bd1076 0x30407285730082 0x3cc0c086d91bea)) (q (w 0x4cc20740698072 0x7cc05f8868811f 0x1a40bb8ac910ae 0x37d40478d47108e) (w 0xe407981810db2 0xb842538a7a80d3 0x92c50a8a13199a 0xe40798133092a))) (q (q (w 0x61a047cdf50182 0x1cca052c9c913e6 0x2fe444f87430e6a 0x134c0a4874c8163) (w 0x3b943878a6304ae 0x2c423b84790076 0xb3c61b86a30d5a 0x15647d1403b86e2)) (q (w 0x196c53184af0c66 0x1cd444688fd0202 0x30437f87010e0a 0xec1e740b18042) (w 0x2941e083bf0162 0x1e8c03287bd06e2 0xfbc006812f005a 0x214442c89d900ce))))) (q (q (q (q (w 0x1f54416883b10ce 0x3cc01080e51afa 0x211c03480c10072 0x76a006cf3f011e) (w 0x1a243808d210c66 0xdc42b389a90892 0x1ef479f882d10ce 0x35c02a8d7d0f46)) (q (w 0x3cc6fa80c101ca 0x36010800d0072 0x3600685f30041 0xb6006804f00b5) (w 0xb40ee806503d9 0x34404803901ca 0x35c031402d802a 0x84072802d0986))) (q (q (w 0x5400688090072 0x561ce800d832e 0x32010cc390019 0x934006402d8766) (w 0xee138800c8073 0x32027c1990019 0x654006405b8316 0x1961d5800c80c7)) (q (w 0x32033c17f0019 0xec40064069875e 0x29674d800c811f 0x32058cce50019) (w 0xa3c00640bf81ee 0x326530800c8183 0x32065cadd0019 0x33b400640cd86da)))) (q (q (q (w 0x39600a8ce081af 0x3202cc01500b1 0x24fc00640f3882e 0x406550800c81ef) (w 0x3208cc1410019 0x2cec006411f8286 0x4be233800c8253 0x32098cdbd0019)) (q (w 0x25ec006413393ae 0x4e62a0800c826b 0x3209dc1450019 0x6d400641419f92) (w 0xae015800c8287 0x32037c06f0019 0x2a1c00641459d5e 0x9e013800c828f))) (q (q (w 0x320a4c0150619 0x37c00640e981d2 0x556123800c81bf 0x320afc48d0019) (w 0x2d8400641638926 0x4e009800c82cb 0x320b8c19d0019 0x9bc00641758306)) (q (w 0x5f6477800c82ef 0x320bfc0150515 0x77c006415782ae 0x60e4a8800c8303) (w 0x15a006c9610019 0x540184057802a 0x10d42ac8130802b 0xec14080bc8063))))))) (q (q (q (q (q (q (w 0x19424f413182fa 0xbc555417d8772 0x1fa44338d890a1e 0x202443188511076) (w 0x2fc71c817d108e 0x299a017c5a1004a 0x2a2c4b185050526 0x362423d811300ca)) (q (w 0x214441d87e9001e 0x33411c880910c6 0x38e40be8847005e 0x942d080b1017e) (w 0x11c16c800a805f 0x3ad41ea417d8496 0x20fc6da83591f4e 0x28840ac41879072))) (q (q (w 0x3ad4027803b0932 0x61a0acc24b005a 0x61e3a187771aca 0xf44a48c8d13cd) (w 0x30b41a0403d94d2 0x249c01e8103024a 0xec1e98505030e 0xbb412588090606)) (q (w 0x16841ed8633018e 0x13c0ab40c782b2 0x31c4284187800a 0xbc0128863030e) (w 0x31e00780e91c72 0x2bac208843502f1 0x29c2ac885f07de 0x1cdc393874301de)))) (q (q (q (w 0x1b1435f807f1f4e 0x44c55e8ea30d86 0x1d428780d880ff 0x1f843f387ef1bfe) (w 0x5b401640758fd6 0x202403a807f014f 0x1d6423800f0606 0x1d44a780a705fd)) (q (w 0x1d6423800f0606 0xb403fc5470825 0x31c0098075030a 0x38e401780250b42) (w 0x1944179822e80eb 0xd441ed824b02fa 0x41c23d807c818f 0x1ef4428883b0fd2))) (q (q (w 0x5b4027803b0622 0x11c1dc80c7005a 0x942d088631012 0x11e03a8e39005e) (w 0x156439383390a99 0x10445b286c5095e 0x44c016816d157a 0x20ec3f48d8908f6)) (q (w 0x211c404886310a2 0x2a40178e39008e 0x94052800e805f 0xbe6be802f008f) (w 0x18639e86c900c1 0x12aa03ac065001d 0x1f6081800d0232 0x1160e789e90089))))) (q (q (q (q (w 0x55a052c17501c9 0xbc03180d9804a 0x218c288884a81cb 0x40c6c4883b0f7a) (w 0x2ac095800d1afa 0x6044238e3901ca 0x2a4428802f00c6 0x158c13b8550805f)) (q (w 0x92c05b80e281cb 0x4c2071c02f01ca 0x28a42c940ef817e 0x68439e412b8aa6) (w 0xfac27987e91012 0x200c1ac827f006a 0x211c6f483d5016a 0x283c18f849c8263))) (q (q (w 0x22c39e86f915be 0x20240898bb509e6 0x4c43f4883b1b12 0x42408f808f0606) (w 0x211c01780fb021a 0x144b184af01c6 0xb40128e3901b2 0x3667358eb48117)) (q (w 0xee203ac0750115 0x2022071c16302b2 0xc0c1ea87e91d92 0x211c0b1816d1d22) (w 0x22c03a80e30026 0x58c75a80250b42 0x29ea071c075004a 0x159c345845708a2)))) (q (q (q (w 0x29ea07dc24b018e 0x29943458293175e 0x273475141098ace 0x5b403483031012) (w 0x3ec03a80e3108e 0x22c0128e390b42 0x1662034c7e9005e 0x5c0ea811b02ba)) (q (w 0x22e0ea80de80eb 0x35040ea8d61005d 0x22e03480250116 0xf640a580d90b7d) (w 0x22c034805b03aa 0x16c6a040d9805e 0x1a6034808b01b2 0x57c05881370471))) (q (q (w 0x92c6698ad48117 0x94045802c81b3 0x1fc0c2408b80d2 0x200c290849480ff) (w 0x14841e940df8206 0x3ad458f822c81c7 0x1fa400788090606 0x22c09680cd02da)) (q (w 0x946be835301be 0x1782045c02f00d2 0x63442340fb8506 0x38c208dc5050a42) (w 0x3641d68e6f02a2 0xbac125840f0772 0x2f2a06cc0a10a42 0x113403784a90526)))))) (q (q (q (q (q (w 0x35f42a885530256 0x140ab406f9c72 0x10ac333829312c6 0x126c0378a39011e) (w 0x1be09680ed1c72 0x43411c8083007d 0x4b405880bf01de 0x93c01d403f805a)) (q (w 0xfe047803f012e 0xb405883930961 0x159451c803f044e 0x1bc2c985990ad2) (w 0x9409680cd0116 0xd201fc02f00d2 0xd6411d866901f6 0xc0c1498adf068a))) (q (q (w 0x1fa400788090016 0x1cf403086f9010a 0x40407984af0236 0x101406f80b514e6) (w 0x14c429a8a331472 0x35f406c8847007e 0x1a4012812d1c72 0x260c3d1403f805e)) (q (w 0x1fa441d88631b12 0x2842c988470936 0x8e40ad87a280c3 0x19bc1a285dd0476) (w 0x260c36183590d4a 0x36240898abd045a 0x33441d88631012 0x211c03283031472)))) (q (q (q (w 0x151c05e803b01c6 0x38e4076816d00c2 0xfc027812d1afa 0x1fa40178069004a) (w 0x14d406f8fdc80c3 0x5b403085050a42 0xbc0128e39007e 0x2e0c2df403f80d2)) (q (w 0x28e42b184a100ea 0x5542cc85951216 0x29e42df406183aa 0x14d45198a3903ae) (w 0x7540aa80610a62 0x18601f802f00d2 0x350406783530b7d 0xbc032c1d502aa))) (q (q (w 0x1a401f8d7d00c2 0x1160318044807f 0x1ef4134810b01b9 0xc0c43388091b12) (w 0x11410584b9001e 0x38e40c08847005e 0x9ac4054061807e 0xbc105804480d3)) (q (w 0x299c08f406f807e 0x3408184ef0a0a 0xec25782930156 0x1d60c0884712c6) (w 0x20e0c08c990231 0x1f437c8f0b0681 0x1d440487bd0e7a 0x940b8800f0606))))) (q (q (q (q (w 0x1bc04180450422 0x38e40178061007e 0xbe023803f00c6 0xba01fc04f0015) (w 0x3bc41e5402f9f3a 0x1861778344808b 0x269437f8609080d 0x62037c6c50d7e)) (q (w 0x17455840199896 0x1b5c02c405d80be 0x1b5c0bf4059853a 0x44279405f853e) (w 0x3d3402c8e1c8023 0xc12019c2d30066 0x1660b5851506ce 0xf3a00cc23d0031))) (q (q (w 0x24dc1bc40759256 0x3f4c010407d9d82 0x30a40e7402182ca 0x22e6d3802e8107) (w 0x2c10380951839 0x63c0e740838106 0x35a04ac09503a6 0x25e35582b9050e)) (q (w 0x42050cc65011d 0x7fc4ac401187de 0x28c0ee81270016 0x60c0e681cf0052) (w 0x26c0e740a383aa 0x35e44c4409b841e 0x71c07c813e8157 0x2bca058c0251a82)))) (q (q (q (w 0xacc7ea40bd8566 0x20b4404883b0126 0x11c3f487bd005e 0x103c181816e817f) (w 0x4ba06ec0630772 0x19c04a8169000e 0x1e01281ed024e 0x2da06fc02504f1)) (q (w 0x4d2071c0630496 0x220c23140ef8ab2 0x2014652884f10aa 0x23fa079c025005e) (w 0x15645f0829b0cda 0x1041f88a7307d2 0x18c12582bb00f6 0x218c00b8025005e))) (q (q (w 0x20ec05f882d10a2 0x127c03980d680f7 0x369a039c0630576 0xbea03dc02f00f6) (w 0x20ec3de851118c2 0x2fc003886310a2 0x1ec423802f105a 0xfd421a813480f7)) (q (w 0x132c20e83e10e32 0x359459c85590896 0x13a423d88ff1d3a 0x23f437f878b05a6) (w 0x1d8438189a50e0a 0x1e405e40f9802e 0x943dc880500f3 0x200207dc02f002e))))))))) (q (q (q (q (q (q (q (w 0x3ec07c87b500f2 0xbc41680bf0b4a 0x218c00b807b185a 0x90407c4079804a) (w 0x3cc06a880901ba 0x1c0449380790b42 0x5c43187610dfe 0xbc41680bf004a)) (q (w 0x2f203cc07b185a 0x1ee440280d58216 0x1ed406a880081bb 0x351c43180dd05f6) (w 0x30b403c8847000e 0x20b405f802f00f6 0x1e60128072800f 0x42c0008d8901c1))) (q (q (w 0x211c40487bd06c2 0x1c2f9882d00f2 0x732003c851017e 0x1ee107809b027a) (w 0x218c3de83031fad 0x3af204dc8470002 0x211c06ac7bd132e 0x37c047830300e6)) (q (w 0x18c0a08169105a 0x1c01280bf0986 0x264000408f9012 0x38c2b380b7108e) (w 0x2fc0318007004a 0x9408880408133 0x3541818000816f 0x211c0b4882d0132)))) (q (q (q (w 0x504031807b020a 0x2024003802f017e 0x103c08180bc80f7 0x1ec3de880910c6) (w 0x5040b4882d004a 0x1ee05f8063005e 0x110464c806d0019 0xe6c690853f07c6)) (q (w 0x18c07280e30ace 0xc0c06a4099804a 0x31c42380011012 0x17cc26185a10132) (w 0x5040b4808f00f6 0x20b405f802500c6 0x20c2000c047000e 0x1ffc417882b022e))) (q (q (w 0x39d430f40078f66 0x13bc263899b01a6 0x317c03a87e70f76 0xd041a18e050482) (w 0x1cd444686b500d2 0x1bfc38086bf124e 0x1c40182d30ec2 0x2034c847185a)) (q (w 0x3b141ed40758bf2 0x1ee01280750b42 0x171428b87810cb9 0x20ac4188107002a) (w 0x1f7c3d987ff1052 0x117c0158c2d005e 0xd02047c0250002 0x92c49385430206))))) (q (q (q (q (w 0x3c37f83031012 0x30b4017808f0ec2 0x94000845f0056 0x159c07e8e30811f) (w 0x1ec047800f0496 0x218c03a85a105da 0x94000845f0056 0x43a03dc0010bea)) (q (w 0xd4282809f1346 0x48c1ca827f0562 0x1a242b383230a8a 0xec48c81a307f2) (w 0xf440c2801f00fe 0x211c0178fad1d8a 0x1d42d080b51006 0x94000845f0056))) (q (q (w 0xcbc5be408f80f6 0xb341678cb3098e 0x11428a814900b2 0x1efc4368e8b125e) (w 0x1c03487eb1016 0xbc03a808f185a 0xac03d88470cf6 0x1e012800108be)) (q (w 0x1c022c5f50001 0x4543a682f6800f 0x10240b980b080b3 0x2f44314007800e) (w 0x34a2034c7bd005e 0x94335866f0536 0x23e034880880f7 0x10e4239887708ad)))) (q (q (q (w 0xec28d84010932 0x92c07583b91a22 0x7c012845f0056 0x200c047882c8133) (w 0x117c01585a10132 0x17d403a80250002 0x1684063408f8002 0x23c03a8007013f)) (q (w 0x94000845f0056 0x20242fa8068800f 0xac41680071006 0x9b4012800108be) (w 0xab409740078fd2 0x26c0128063003e 0x20b40008007005e 0xac4044045808a))) (q (q (w 0x4022802508be 0x5c40318168808b 0x422f802b00d3 0x60228007004a) (w 0x4401740078006 0xae01280428023 0x1b7a022c225019d 0x15942da8053006a)) (q (w 0x1ec337829307c6 0x1140128c170cd6 0x1442e040358002 0x264455283eb095e) (w 0x11405980350a0a 0xd141ac823b085e 0x3c0b88303181a 0x1c0158847016a)))))) (q (q (q (q (q (w 0x24c76086c30d4a 0x940008037005e 0x20243de883b020e 0xae00080370fd2) (w 0xf6c68886631b39 0x3ac0a180370496 0xbc01280011b4e 0x4442c40358b42)) (q (w 0x1cdc3aa8035108e 0x2cbc76086c30d4a 0x202441d802b005e 0xae3f48001006e) (w 0x1b0c3de80e710cd 0x20ec597802f1d82 0x401b88090056 0xd62fc802b8fd2))) (q (q (w 0x400985a10131 0x53405381bc80a3 0x22437b87a70d52 0x217c7028177068a) (w 0xd02029c037005e 0x1d61b389dd110a 0x1eec45180150f01 0xc0c017805300ea)) (q (w 0xf40118103167e 0x4c2d082ed0496 0x3c012803b0002 0x1eb403a87ee8047) (w 0x8c24b889280a7 0x3444081850500a6 0x7c1258303007a 0x3ac1768863001e)))) (q (q (q (w 0x18cc01b80130b42 0x17d401a8051073e 0x2024000802b004a 0x2009c001006e) (w 0x21453e40238092 0x1514335847306b2 0x13f2024c3030526 0x9041a286f70d52)) (q (w 0xc0c011804510b2 0x1fa400787bd020e 0x20240008035005e 0x27a011c001006e) (w 0x342022c037004a 0x216412089d10b8a 0x11442388670f7a 0xd40158001005e))) (q (q (w 0xdc40480230026 0x108c09e40138002 0x281471d8a390052 0x8440b88063004e) (w 0x940098037000e 0x4e06d80078002 0x4c00385f300c9 0x8f40554023804a)) (q (w 0x9e00381d50002 0x369c00c821d0b7d 0x7540178023004e 0x12c0008013000e) (w 0x842df8c4b002e 0x4009800703aa 0x6401c813a8033 0x16fc625846d0ac6))))) (q (q (q (q (w 0x754012802f0042 0x4e0008013000e 0x1c000803700d1 0x111470740018026) (w 0x30ac4204007904a 0x1c69782d30f9a 0x1d3433f8b18800f 0x4e340858904ae)) (q (w 0x2af200cc29d1c85 0x1afc493802380ae 0x9e0898025005e 0x8a009c50f0025) (w 0x1b8c37386a50d52 0x8e0898025005e 0x1cf4760893d0021 0xbc08980150eb2))) (q (q (w 0xd8c7024011804a 0x14bc2b784128053 0x2600080250012 0xae235842b0091) (w 0x61424285370629 0x94066800103f2 0xe605d802e806b 0x7412588631076)) (q (w 0x6200ec001004a 0x23a473e806f06b6 0x24c23d8ec1197a 0x44c003883b0a1a) (w 0x218c169800f0606 0x664f683ce800f 0x169432985f9000d 0x744238009005e)))) (q (q (q (w 0x3fa003c5f310a2 0x5840498e0f0062 0x274428802f10c6 0x17cc003802500b6) (w 0x1a241fc802a800f 0x7c0d1803b0a6e 0x22c0128ec50002 0xf440c2807f013a)) (q (w 0x160a004c5a1004a 0x2c36f80cb089e 0x3b400083110496 0xca00ec171004a) (w 0x8e01380230dfe 0x744238113133e 0x904169883506b6 0x3c42c88630606))) (q (q (w 0x1c004802f0b42 0x6c437883a8013 0xaec53983eb086a 0x4294824b05ea) (w 0x942d080ed005e 0x267c1ad8022804f 0xc0c12082d3106a 0xbc007885910c6)) (q (w 0x27401388470047 0x1c012800900b6 0xec1f6802c8013 0xc441dc801d120a) (w 0x7601285a10002 0x17d442c80111075 0x2401a801d108e 0x1e41680070b42))))))) (q (q (q (q (q (q (w 0xc5429b85d708d5 0x260008025030a 0x1e3f480071011 0x6401d801f1f4d) (w 0xb4c08181250072 0xbc43180710496 0x21441818001004a 0x6200ec82d001e)) (q (w 0x218c1b1830305a6 0x44c013c867001e 0xbc416801d108e 0x3cba00ec0071012) (w 0x17cc00e402b9f4e 0xb64a08ec0803b 0xb4018c1030079 0xc0c012824b005e))) (q (q (w 0x2dac516800a8067 0x9040198825003e 0x92c000802f1056 0x37c441a4033804a) (w 0xd601780391f4e 0x24c016802914f9 0x10434186168053 0x5b416585c31a4a)) (q (w 0x8b400c8929195e 0x3e9c6f8883f14fa 0x18cc176802f0052 0x941dc830307b6) (w 0xbb412580310b42 0x11a2016c5a1004a 0xd44418855129e 0x18cc125802d10c6)))) (q (q (q (w 0xee4019830307b6 0x168401282ed01d6 0xb600e802f000e 0xb400f80f10075) (w 0x4012824b0772 0x162016c01d0b42 0x20fc41b80150a1e 0xc0c01488391be2)) (q (w 0x44c012802f001e 0x32cc1808b0a802b 0x5b4169873b11fa 0x2b7c75180190dee) (w 0xbc43383630a1e 0x17d400783030226 0x20d42fa88528063 0x32944a7800f0606))) (q (q (w 0x211c41680150062 0x1c00e802f005a 0x17d442040159012 0x2734013807d0026) (w 0x44c433885110b2 0x211c404802f105a 0x16840128015018e 0x11c3f48007003a)) (q (w 0x17e4084400799ea 0x56003800f004a 0x92c72f83130b25 0x7600080250a46) (w 0x74423811300c1 0x159c18b82410112 0xbc3ff882b0f32 0x2cc40078303004a))))) (q (q (q (q (w 0xb600380150002 0x141454782bd1b55 0x44c014802b010e 0x2cc40078303005e) (w 0x74423802d0002 0x2e400a8025062e 0x5640480070ace 0x15942a6844d0b25)) (q (w 0xd64726807b0526 0x44c2f98a0d0032 0x14d4021831f108e 0x941818001005e) (w 0x2dc040803e803b 0xae0b88001004a 0x6240138fab132d 0x273401588470226))) (q (q (w 0x1c000802f003a 0x20b4404800f0606 0x13c06c401d802a 0xbac188801b0016) (w 0x168407681710002 0x17d4011401b804a 0x211c08980111076 0x216441680070036)) (q (w 0x972008c809003a 0x211c43181130052 0x444e680c7106a 0x742d088590482) (w 0xbc00a8809105a 0x1fa40078303004a 0x35040ea81548023 0x1e02380070022)))) (q (q (q (w 0x3142c5843501dd 0xb4c04b872b0e9a 0x1dba008c489011a 0x18c00f800b023a) (w 0x214400887a28017 0x44103819e8023 0x20b4431800b1076 0x5c40038001005e)) (q (w 0x62008c5f30017 0x24940e640158206 0x6e0c18c568033 0x6200ec9250105) (w 0x7200cc2070dde 0x7600086ef01ee 0x7200fc095025d 0x309c052401d802e))) (q (q (w 0x42011c1d50146 0x29404140118152 0x7fc09440298dde 0x410381aa8057) (w 0x256400b8028805b 0x1c000800b03aa 0x1ca40338090802f 0x28340ee8cf911e2)) (q (w 0x202401180170186 0xbc00581d502ce 0x2e00880070002 0x644928121003d) (w 0x1c00086ef004a 0x265c1688972802f 0x20243d18241011a 0xbc41688591076)))))) (q (q (q (q (w 0x4400585a10012 0x1c000802b002e 0x6603c80068013 0x73c0e981530865) (w 0x134002806d081a 0x183430583890882 0xa4c11c8685170e 0x9409981351b4a)) (q (w 0x18c074800f0002 0xa143088432800b 0x54406082390bb6 0x4e406b8153029e) (w 0x47405080ad081a 0x18c0748001005e 0x258a002c0051292 0x35c0358cd70526))) (q (q (w 0x3c0128005001a 0x64005800700c6 0x4c42340058022 0x1cc40489cd10d2) (w 0x144338851105a 0x17d400380250012 0x75409440058016 0x1c00b800503ba)) (q (w 0x28341818014800b 0xb40a38809039a 0x82c416802f00c6 0xd6400280070002) (w 0x141058c090be6 0x2022004c001000e 0x18c0e68103004e 0x20b4004820b005e)))) (q (q (q (w 0x17cc0008007000a 0x1c00280550116 0x82c064801b0002 0x260008007000a) (w 0x74017810500ed 0x1c002882d0012 0x14064820b0036 0x512002c0070002)) (q (w 0x94003800500c6 0x82001c003000b 0x1e0028001042a 0x218c40482d51f0d) (w 0xbc3d187e910b2 0x181a004c005006e 0x26941ae805d00be 0x1b14057817b1ed6))) (q (q (w 0x44c23f82d50d86 0x218c3d187e917b6 0x32bc41d880910ce 0x764423802f0bf2) (w 0xd4c01b8223063e 0x14001800101ea 0x211c07a8009004a 0xc111831f03b2)) (q (w 0x260028001004a 0x1c004831f0385 0x4e2003c0010006 0xc00380050446) (w 0x2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h59 h61 h94 h95 h109 h111 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2573951 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4038,(R u1 Z9 1),(R u1 Z9 1)⟩,Z805,Z1790,Z2859⟩,⟨(R Z296 u66 66),(R u82 Z1011 82),Z2025,(R u61 Z3187 61)⟩,⟨(R Z510 u66 66),Z1233,(R (R Z2221 u111 111) u123 123),Z3616⟩,⟨(R u109 Z648 109),Z1428,Z2375,Z3864⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4063,(R u65 Z115 65),(R u65 Z115 65)⟩,Z821,(R u98 Z1826 98),Z2932⟩,⟨Z334,(R u18 Z1087 18),Z2055,Z3327⟩,⟨Z545,(R u18 Z1290 18),Z2255,Z3670⟩,⟨Z690,(R u61 Z1456 61),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3912⟩⟩,⟨⟨⟨Z174,Z4113,Z174,Z174⟩,Z935,(R (R Z1901 u97 97) u117 117),Z2997⟩,⟨Z395,(R u119 Z1159 119),(R u109 Z2109 109),Z3462⟩,⟨Z564,(R (R Z1364 u31 31) u59 59),Z2274,Z3756⟩,⟨(R (R Z749 u31 31) u47 47),Z1514,(R Z2644 u123 123),Z3938⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4157,(R u65 Z221 65),(R u65 Z221 65)⟩,Z970,(R (R Z1979 u47 47) u55 55),Z3112⟩,⟨(R u65 Z434 65),Z1211,(R u98 Z2158 98),Z3536⟩,⟨Z612,Z1400,(R Z2354 u45 45),Z3813⟩,⟨Z783,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2696 u114 114),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4045 u53 53) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,Z809,(R Z1795 u97 97),(R (R Z2884 u55 55) u64 64)⟩,⟨Z308,Z1037,Z2031,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z519,Z1264,Z2226,Z3620⟩,⟨(R u109 Z653 109),Z1433,(R (R Z2458 u47 47) u64 64),Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4070,(R u65 Z125 65),(R u65 Z125 65)⟩,Z825,(R u98 Z1836 98),(R (R Z2959 u123 123) u125 125)⟩,⟨Z342,(R u82 Z1108 82),Z2060,Z3337⟩,⟨Z550,(R u18 Z1299 18),Z2259,Z3686⟩,⟨Z715,(R u61 Z1467 61),(R (R Z2616 u55 55) u59 59),Z3917⟩⟩,⟨⟨⟨Z185,Z4120,Z185,Z185⟩,(R Z941 u17 17),(R u34 Z1917 34),Z3010⟩,⟨Z402,(R Z1176 u95 95),(R u34 Z2126 34),Z3467⟩,⟨Z591,Z1370,(R u109 Z2311 109),Z3762⟩,⟨Z755,Z1623,Z2665,Z3945⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4161 u53 53) u117 117),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z982 18),(R u119 Z1987 119),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z443 65),Z1217,Z2170,Z3543⟩,⟨Z616,Z1406,(R u109 Z2359 109),Z3829⟩,⟨Z787,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2778 u50 50) u53 53),(R (R Z3976 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4050,(R u1 Z91 1),(R u1 Z91 1)⟩,Z813,(R u34 Z1800 34),(R u119 Z2895 119)⟩,⟨Z317,Z1063,Z2042,Z3317⟩,⟨Z530,Z1273,Z2230,Z3637⟩,⟨Z658,Z1439,Z2476,Z3897⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4077,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1840 98),(R (R Z2964 u123 123) u125 125)⟩,⟨Z349,(R u82 Z1121 82),Z2068,Z3399⟩,⟨Z556,(R u82 Z1316 82),Z2266,Z3703⟩,⟨(R Z721 u94 94),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2623,Z3924⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4136 u53 53) u117 117),(R Z191 u66 66),(R Z191 u66 66)⟩,Z952,(R u98 Z1937 98),(R Z3017 u114 114)⟩,⟨Z406,Z1190,(R u34 Z2135 34),Z3493⟩,⟨Z597,(R (R Z1390 u95 95) u123 123),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3774⟩,⟨(R (R Z775 u95 95) u111 111),Z1649,Z2681,Z3952⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4166,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z997 82),(R u119 Z2003 119),(R Z3123 u128 128)⟩,⟨(R u65 Z450 65),Z1224,(R (R Z2195 u47 47) u59 59),Z3561⟩,⟨Z620,Z1413,(R u109 Z2364 109),Z3848⟩,⟨Z791,Z1764,(R (R Z2802 u114 114) u117 117),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4059,(R u1 Z101 1),(R u1 Z101 1)⟩,Z817,(R u34 Z1811 34),Z2912⟩,⟨Z330,(R (R Z1075 u81 81) u117 117),Z2051,Z3321⟩,⟨Z541,(R Z1282 u81 81),Z2250,Z3644⟩,⟨(R u109 Z664 109),Z1444,(R (R Z2486 u111 111) u128 128),Z3903⟩⟩,⟨⟨⟨Z159,Z4108,Z159,Z159⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u109 Z1880 109),(R Z2990 u50 50)⟩,⟨Z363,(R (R Z1153 u31 31) u55 55),(R u109 Z2096 109),Z3439⟩,⟨Z560,(R u82 Z1329 82),Z2270,Z3721⟩,⟨Z735,Z1501,(R u119 Z2632 119),Z3931⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4153 u53 53) u117 117),(R u1 Z206 1),(R u1 Z206 1)⟩,Z963,(R u98 Z1944 98),(R (R Z3093 u59 59) u64 64)⟩,⟨(R u1 Z421 1),Z1199,(R u98 Z2151 98),Z3500⟩,⟨Z601,Z1394,Z2329,Z3792⟩,⟨Z779,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2691,Z3959⟩⟩,⟨⟨Z281,(R u82 Z1007 82),Z2016,(R u61 (R (R Z3149 u45 45) u53 53) 61)⟩,⟨(R Z484 u2 2),Z1228,Z2211,Z3579⟩,⟨(R Z643 u45 45),Z1424,Z2369,Z3860⟩,⟨Z795,Z1779,(R u127 (R u119 Z2849 119) 127),(R (R Z4029 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4039,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z806,Z1792,(R (R Z2880 u55 55) u64 64)⟩,⟨(R Z298 u66 66),(R u82 Z1012 82),Z2026,Z3220⟩,⟨Z512,Z1235,(R (R Z2222 u111 111) u123 123),Z3617⟩,⟨Z650,Z1429,Z2381,Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4064,(R u65 Z116 65),(R u65 Z116 65)⟩,Z822,(R u98 Z1827 98),Z2946⟩,⟨Z335,(R u18 Z1094 18),Z2056,Z3328⟩,⟨Z546,(R u18 Z1293 18),Z2256,Z3680⟩,⟨Z694,(R u61 Z1457 61),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨Z175,Z4115,Z175,Z175⟩,Z936,Z1905,Z2998⟩,⟨Z399,(R u119 Z1162 119),(R Z2114 u97 97),Z3463⟩,⟨Z565,(R (R Z1366 u31 31) u59 59),Z2275,Z3758⟩,⟨(R (R Z750 u31 31) u47 47),Z1516,Z2647,Z3939⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4158 u53 53) u117 117),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z971 18),(R (R Z1982 u47 47) u55 55),Z3113⟩,⟨(R u65 Z437 65),Z1213,(R u98 Z2160 98),Z3539⟩,⟨Z613,Z1401,(R u109 Z2356 109),Z3823⟩,⟨Z784,(R u98 Z1735 98),(R Z2697 u114 114),Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4046,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z810,(R Z1796 u97 97),(R u119 Z2886 119)⟩,⟨Z309,(R (R Z1048 u17 17) u53 53),Z2034,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z522,Z1265,Z2227,Z3632⟩,⟨(R u109 Z654 109),Z1436,(R (R Z2459 u47 47) u64 64),Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4073,(R u65 Z126 65),(R u65 Z126 65)⟩,Z826,(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125)⟩,⟨Z343,(R u82 Z1109 82),Z2061,Z3339⟩,⟨Z551,(R u18 Z1302 18),Z2261,Z3688⟩,⟨(R Z718 u94 94),Z1490,(R (R Z2619 u55 55) u59 59),Z3918⟩⟩,⟨⟨⟨Z186,Z4122,Z186,Z186⟩,Z948,(R u34 Z1922 34),(R Z3013 u114 114)⟩,⟨Z403,Z1182,(R u34 Z2128 34),Z3488⟩,⟨Z594,Z1381,(R u109 Z2320 109),Z3763⟩,⟨(R Z772 u111 111),(R (R Z1629 u31 31) u64 64),(R Z2670 u50 50),Z3946⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4162,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z983 18),(R u119 Z1996 119),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z446 65),Z1218,Z2179,Z3553⟩,⟨Z617,Z1407,(R u109 Z2361 109),Z3830⟩,⟨Z788,Z1746,Z2793,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4053,(R u1 Z92 1),(R u1 Z92 1)⟩,Z814,(R u34 Z1801 34),Z2898⟩,⟨Z320,(R (R Z1071 u81 81) u117 117),Z2044,Z3318⟩,⟨Z531,Z1274,Z2231,Z3639⟩,⟨(R u109 Z659 109),Z1440,(R (R Z2482 u111 111) u128 128),Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4078,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z906 82),Z1850,Z2965⟩,⟨Z350,(R Z1126 u94 94),(R (R Z2089 u33 33) u45 45),Z3412⟩,⟨Z557,(R u82 Z1322 82),Z2267,Z3706⟩,⟨(R Z722 u94 94),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2624,Z3925⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4137,(R Z193 u66 66),(R Z193 u66 66)⟩,Z960,(R u98 Z1938 98),Z3071⟩,⟨(R u1 Z411 1),Z1191,(R u34 Z2137 34),Z3495⟩,⟨Z598,(R Z1391 u123 123),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3784⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1653 u94 94) u95 95),Z2682,Z3955⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4167,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z998 82),(R Z2006 u111 111),(R u63 (R u61 Z3125 61) 63)⟩,⟨(R u65 Z452 65),Z1225,(R (R Z2196 u47 47) u59 59),Z3572⟩,⟨Z621,Z1420,(R u109 Z2365 109),Z3849⟩,⟨Z792,(R Z1769 u33 33),(R u127 (R u119 Z2837 119) 127),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4060 u53 53) u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,Z818,(R u34 Z1812 34),(R u61 Z2917 61)⟩,⟨Z331,Z1076,Z2052,Z3323⟩,⟨Z542,(R Z1285 u81 81),Z2252,Z3649⟩,⟨Z665,Z1446,(R Z2487 u128 128),Z3906⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z4109 u53 53) u117 117),(R Z164 u2 2),(R Z164 u2 2)⟩,Z917,Z1882,Z2992⟩,⟨Z372,(R (R Z1154 u31 31) u55 55),(R u109 Z2102 109),Z3445⟩,⟨Z561,(R u82 Z1334 82),Z2271,Z3722⟩,⟨(R Z746 u47 47),Z1502,(R u119 Z2633 119),Z3934⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4154,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z965 u81 81),(R u98 Z1948 98),(R (R Z3094 u59 59) u64 64)⟩,⟨(R u1 Z423 1),Z1200,(R u98 Z2152 98),Z3505⟩,⟨Z604,Z1395,Z2342,Z3794⟩,⟨Z780,(R (R Z1657 u95 95) u128 128),Z2692,Z3964⟩⟩,⟨⟨Z287,(R u82 Z1008 82),Z2019,Z3177⟩,⟨Z497,Z1230,(R (R Z2217 u111 111) u123 123),Z3587⟩,⟨Z645,Z1425,Z2370,Z3861⟩,⟨Z796,Z1780,(R u127 (R u119 Z2850 119) 127),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4041,(R u65 Z24 65),(R u65 Z24 65)⟩,Z807,(R Z1793 u97 97),(R (R Z2881 u55 55) u64 64)⟩,⟨Z300,Z1021,Z2028,(R (R Z3224 u125 125) u128 128)⟩,⟨Z513,(R Z1260 u17 17),Z2223,Z3618⟩,⟨(R u109 Z651 109),Z1430,Z2435,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4067,(R u65 Z117 65),(R u65 Z117 65)⟩,Z823,(R u98 Z1828 98),Z2947⟩,⟨Z340,(R u18 Z1095 18),Z2057,Z3333⟩,⟨Z547,(R u18 Z1296 18),Z2257,Z3683⟩,⟨Z701,(R u61 Z1465 61),Z2594,Z3914⟩⟩,⟨⟨⟨Z176,Z4118,Z176,Z176⟩,(R Z938 u17 17),(R u34 Z1911 34),Z3003⟩,⟨Z400,(R u119 Z1168 119),(R u34 Z2122 34),Z3464⟩,⟨Z588,(R (R Z1367 u31 31) u59 59),(R u109 Z2307 109),Z3760⟩,⟨Z751,Z1606,Z2652,Z3940⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4159 u53 53) u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z972 18),(R (R Z1983 u47 47) u55 55),Z3117⟩,⟨(R u65 Z440 65),Z1215,(R u98 Z2161 98),Z3540⟩,⟨Z614,Z1403,(R u109 Z2357 109),Z3826⟩,⟨Z785,(R u98 Z1736 98),(R Z2699 u114 114),Z3972⟩⟩⟩,⟨⟨⟨⟨Z88,Z4048,Z88,Z88⟩,Z811,(R Z1798 u97 97),(R u119 Z2888 119)⟩,⟨Z310,Z1051,Z2039,(R (R Z3228 u94 94) u125 125)⟩,⟨Z525,Z1267,Z2228,Z3633⟩,⟨Z656,Z1437,(R (R Z2460 u47 47) u64 64),Z3895⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4074 u53 53) u117 117),(R u65 Z127 65),(R u65 Z127 65)⟩,Z827,(R u98 Z1838 98),(R (R Z2961 u123 123) u125 125)⟩,⟨Z344,(R u82 Z1114 82),Z2062,Z3357⟩,⟨Z554,(R u18 Z1303 18),Z2262,Z3690⟩,⟨Z719,(R (R Z1494 u94 94) u95 95),(R (R Z2620 u55 55) u59 59),Z3919⟩⟩,⟨⟨⟨Z187,Z4123,Z187,Z187⟩,Z949,(R u98 Z1932 98),(R Z3015 u114 114)⟩,⟨Z404,Z1184,(R u34 Z2131 34),Z3489⟩,⟨Z595,(R Z1388 u95 95),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3764⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1630 u31 31) u64 64),(R Z2671 u50 50),Z3949⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4163,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z985 18),Z1997,(R Z3121 u123 123)⟩,⟨(R u65 Z447 65),Z1222,(R (R Z2191 u47 47) u59 59),Z3559⟩,⟨Z618,Z1411,(R u109 Z2362 109),Z3831⟩,⟨Z789,Z1754,Z2794,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4054,(R u1 Z99 1),(R u1 Z99 1)⟩,Z815,(R u34 Z1802 34),Z2901⟩,⟨Z328,(R (R Z1072 u81 81) u117 117),Z2045,Z3319⟩,⟨Z532,Z1277,Z2233,Z3641⟩,⟨(R u109 Z660 109),Z1441,(R (R Z2484 u111 111) u128 128),Z3901⟩⟩,⟨⟨⟨Z139,Z4103,Z139,Z139⟩,(R u82 Z907 82),Z1852,Z2969⟩,⟨Z351,Z1129,(R u109 Z2091 109),Z3434⟩,⟨Z558,(R u82 Z1323 82),Z2268,Z3716⟩,⟨(R Z723 u94 94),(R (R Z1498 u94 94) u125 125),(R u119 Z2626 119),Z3928⟩⟩,⟨⟨⟨Z194,Z4139,Z194,Z194⟩,Z961,(R u98 Z1942 98),Z3091⟩,⟨(R u1 Z414 1),Z1192,(R u98 Z2145 98),Z3496⟩,⟨Z599,(R (R Z1392 u95 95) u123 123),(R (R u109 Z2327 109) u125 125),Z3787⟩,⟨Z777,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2683,(R (R Z3956 u53 53) u117 117)⟩⟩,⟨⟨Z275,(R u82 Z999 82),Z2011,(R u63 (R u61 Z3128 61) 63)⟩,⟨Z471,Z1226,Z2200,Z3575⟩,⟨Z630,Z1421,Z2367,Z3854⟩,⟨Z793,(R Z1770 u33 33),(R u127 (R u119 Z2840 119) 127),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4061,(R u1 Z103 1),(R u1 Z103 1)⟩,Z819,(R u34 Z1813 34),(R u61 Z2918 61)⟩,⟨Z332,(R u18 Z1081 18),Z2053,Z3324⟩,⟨Z543,(R Z1286 u81 81),Z2253,Z3651⟩,⟨Z671,Z1447,Z2488,Z3907⟩⟩,⟨⟨⟨Z172,Z4110,Z172,Z172⟩,Z922,(R u109 Z1887 109),Z2994⟩,⟨Z377,(R (R Z1155 u31 31) u55 55),(R u109 Z2103 109),Z3452⟩,⟨Z562,Z1341,Z2272,Z3724⟩,⟨(R (R Z747 u31 31) u47 47),Z1503,Z2636,(R (R Z3935 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4155,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z966 u81 81),(R u98 Z1950 98),(R (R Z3096 u59 59) u64 64)⟩,⟨(R u1 Z424 1),Z1202,(R u98 Z2154 98),Z3506⟩,⟨Z605,Z1398,Z2344,Z3799⟩,⟨Z781,(R u34 Z1720 34),Z2693,Z3965⟩⟩,⟨⟨Z288,(R u82 Z1009 82),Z2020,(R u61 Z3183 61)⟩,⟨Z498,Z1231,(R Z2218 u111 111),Z3613⟩,⟨Z646,Z1426,Z2371,Z3862⟩,⟨Z797,Z1781,(R u127 (R u119 Z2852 119) 127),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,Z808,(R Z1794 u97 97),(R (R Z2883 u55 55) u64 64)⟩,⟨Z305,Z1023,Z2029,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z518,Z1262,Z2224,Z3619⟩,⟨Z652,Z1432,(R (R Z2456 u47 47) u64 64),Z3872⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4068,(R u65 Z118 65),(R u65 Z118 65)⟩,Z824,(R u98 Z1829 98),Z2948⟩,⟨Z341,(R u82 Z1103 82),Z2058,Z3335⟩,⟨Z548,(R u18 Z1297 18),Z2258,Z3684⟩,⟨Z704,(R u61 Z1466 61),Z2604,Z3916⟩⟩,⟨⟨⟨Z184,(R (R Z4119 u53 53) u117 117),Z184,Z184⟩,(R Z940 u17 17),(R u34 Z1916 34),Z3004⟩,⟨Z401,(R u119 Z1171 119),(R u34 Z2125 34),Z3465⟩,⟨Z590,Z1369,(R u109 Z2309 109),Z3761⟩,⟨Z752,Z1617,Z2655,Z3944⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4160 u53 53) u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z981 18),(R (R Z1984 u47 47) u55 55),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z441 65),Z1216,(R u98 Z2163 98),Z3542⟩,⟨Z615,Z1404,(R u109 Z2358 109),Z3828⟩,⟨Z786,(R u98 Z1739 98),Z2753,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4049,(R u1 Z89 1),(R u1 Z89 1)⟩,Z812,Z1799,(R u119 Z2889 119)⟩,⟨Z314,Z1057,Z2041,(R (R Z3229 u94 94) u128 128)⟩,⟨Z528,Z1268,Z2229,Z3635⟩,⟨(R u109 Z657 109),Z1438,Z2474,Z3896⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4075,(R u65 Z128 65),(R u65 Z128 65)⟩,Z829,(R u98 Z1839 98),(R Z2962 u123 123)⟩,⟨Z346,(R u82 Z1115 82),Z2064,Z3397⟩,⟨Z555,(R u18 Z1306 18),Z2265,Z3697⟩,⟨(R Z720 u94 94),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u119 Z2621 119),Z3923⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4135,(R Z189 u66 66),(R Z189 u66 66)⟩,Z951,(R u98 Z1936 98),(R Z3016 u114 114)⟩,⟨Z405,Z1187,(R u34 Z2134 34),Z3491⟩,⟨Z596,(R (R Z1389 u95 95) u123 123),(R (R u109 Z2324 109) u111 111),Z3773⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1631 u31 31) u64 64),Z2678,Z3950⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4164,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z986 18),(R u119 Z2000 119),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z449 65),Z1223,(R (R Z2193 u47 47) u59 59),Z3560⟩,⟨Z619,Z1412,(R u109 Z2363 109),Z3832⟩,⟨Z790,Z1763,Z2799,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4056,(R u1 Z100 1),(R u1 Z100 1)⟩,Z816,(R u34 Z1803 34),(R Z2911 u128 128)⟩,⟨Z329,(R (R Z1074 u81 81) u117 117),Z2046,Z3320⟩,⟨Z539,Z1280,Z2242,Z3642⟩,⟨(R u109 Z663 109),Z1442,(R (R Z2485 u111 111) u128 128),Z3902⟩⟩,⟨⟨⟨Z141,Z4105,Z141,Z141⟩,(R u82 Z910 82),(R (R (R Z1877 u33 33) u45 45) u53 53),Z2981⟩,⟨Z353,(R (R Z1151 u31 31) u55 55),Z2093,Z3437⟩,⟨Z559,(R u82 Z1328 82),Z2269,Z3719⟩,⟨Z724,(R (R Z1499 u95 95) u125 125),(R u119 Z2627 119),Z3929⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4140,(R u1 Z205 1),(R u1 Z205 1)⟩,Z962,(R u98 Z1943 98),(R (R Z3092 u59 59) u64 64)⟩,⟨(R u1 Z417 1),Z1197,(R u98 Z2148 98),Z3498⟩,⟨Z600,(R (R Z1393 u95 95) u123 123),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3789⟩,⟨Z778,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2690,Z3957⟩⟩,⟨⟨Z276,(R u82 Z1000 82),Z2013,(R u63 (R u61 Z3137 61) 63)⟩,⟨Z472,Z1227,Z2205,Z3578⟩,⟨Z632,Z1423,Z2368,Z3858⟩,⟨Z794,Z1777,(R u127 (R u119 Z2841 119) 127),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4062,(R u1 Z104 1),(R u1 Z104 1)⟩,Z820,(R u34 Z1815 34),(R u61 Z2919 61)⟩,⟨Z333,(R u18 Z1083 18),Z2054,Z3325⟩,⟨Z544,Z1288,Z2254,Z3663⟩,⟨Z677,(R u61 Z1454 61),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3909⟩⟩,⟨⟨⟨Z173,Z4112,Z173,Z173⟩,Z924,(R u109 Z1893 109),Z2995⟩,⟨Z378,Z1156,Z2106,Z3460⟩,⟨Z563,(R (R Z1363 u31 31) u59 59),Z2273,Z3745⟩,⟨(R (R Z748 u31 31) u47 47),Z1512,(R u119 Z2639 119),Z3936⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4156,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z969 u81 81),Z1958,Z3111⟩,⟨(R u1 Z426 1),Z1210,(R u98 Z2157 98),Z3517⟩,⟨Z610,Z1399,Z2345,Z3800⟩,⟨Z782,(R u34 Z1723 34),(R Z2695 u114 114),Z3966⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1010 82),Z2021,(R u61 Z3184 61)⟩,⟨(R Z509 u66 66),Z1232,(R (R Z2219 u111 111) u123 123),Z3614⟩,⟨Z647,Z1427,Z2374,Z3863⟩,⟨Z804,Z1789,(R u119 (R Z2855 u117 117) 119),Z4035⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
