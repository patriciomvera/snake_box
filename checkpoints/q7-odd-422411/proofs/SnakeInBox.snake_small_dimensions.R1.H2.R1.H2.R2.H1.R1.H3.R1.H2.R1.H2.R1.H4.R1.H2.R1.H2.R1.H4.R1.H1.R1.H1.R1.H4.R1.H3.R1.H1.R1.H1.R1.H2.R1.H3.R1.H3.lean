import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (lf 155655) (lf 11879686315) (lf 132505178579089) (lf 3244331)) (node (lf 87420906365063) (lf 102816619585683) (lf 6241869907) (lf 3375473)) (node (lf 100615582834823) (lf 1531963) (lf 132506789404841) (lf 1425454)) (node (lf 12953297041) (lf 7047159881) (lf 16712114361) (lf 12953297041))) (node (node (lf 10134560903) (lf 97318524510351) (lf 133055538421906) (lf 3350935)) (node (lf 44533509398543) (lf 12148170901) (lf 68725987057755) (lf 3383707)) (node (lf 50029859659787) (lf 35738221977629) (lf 132507057856721) (lf 133053390143546)) (node (lf 1482925) (lf 120410416439435) (lf 139104664527069) (lf 1482925))) (node (node (lf 92919001391241) (lf 62126769446957) (lf 16443482325) (lf 3162443)) (node (lf 10403094675) (lf 12416639155) (lf 139103322218701) (lf 86871619387416)) (node (lf 120409073868939) (lf 7084401006900703232156) (lf 134706483585203) (lf 136353267253326)) (node (lf 1384489) (lf 1504246261309063238) (lf 3293443) (lf 1384489))) (node (node (lf 42333143965709) (lf 106114751733905) (lf 8120901657) (lf 3539291)) (node (lf 1237015) (lf 106115288719541) (lf 16242229475) (lf 123155772080156)) (node (lf 10671579287) (lf 5302198343) (lf 1135041812513849524) (lf 136354877866086)) (node (lf 8560118009301034123400) (lf 62128917192781) (lf 3490073) (lf 8560118009301034123400)))) (node (node (node (lf 1204363) (lf 12685025453) (lf 1728595) (lf 3506479)) (node (lf 113810124972175) (lf 1089971177462849682) (lf 121510733439179) (lf 3506545)) (node (lf 819742003801809030) (lf 103916399648939) (lf 136904835670185) (lf 113261912113206)) (node (lf 15101075609) (lf 14564270279) (lf 136905641238713) (lf 15101075609))) (node (node (lf 13355835527) (lf 96768768688294) (lf 7852433491) (lf 3506497)) (node (lf 9731956873) (lf 16443187381) (lf 53332555702301) (lf 95667175669776)) (node (lf 120407194837147) (lf 106115557187765) (lf 132506990739632) (lf 119859653066816)) (node (lf 56628540203047) (lf 6241787981) (lf 139104597410012) (lf 56628540203047))) (node (node (lf 900812294115631238) (lf 106114751783085) (lf 5973270551) (lf 3457359)) (node (lf 12013723795) (lf 828762948696850582) (lf 8265136760400524181660) (lf 119856968712216)) (node (lf 33537051025429) (lf 175926223011888) (lf 66528306159701) (lf 1785946)) (node (lf 3825606697) (lf 114912858300559) (lf 3482023) (lf 3825606697))) (node (node (lf 1171471) (lf 7084346957107568115856) (lf 136904298930389) (lf 3440993)) (node (lf 3691192343) (lf 136902151184567) (lf 1612345848116297766) (lf 138548935098396)) (node (lf 10671595673) (lf 127007486189767) (lf 2039991) (lf 2064508)) (node (lf 96218878664843) (lf 62128917192721) (lf 3440927) (lf 96218878664843)))) (node (node (node (lf 2617319431) (lf 8707709976289488486540) (lf 6107586579) (lf 3309875)) (node (lf 113811198697611) (lf 4094074931) (lf 120960977617098) (lf 3252619)) (node (lf 10330573028832560988168) (lf 103366643826858) (lf 139104396091565) (lf 1490998)) (node (lf 1008911880251736216) (lf 15638077641) (lf 1024059) (lf 1008911880251736216))) (node (node (lf 7305658333200028598407) (lf 96218677297294) (lf 6241820693) (lf 3195205)) (node (lf 1812111379) (lf 9002857885867424759956) (lf 123709890977997) (lf 113259361976336)) (node (lf 120407060603019) (lf 103916399665309) (lf 1990771) (lf 131954281152576)) (node (lf 96218610196615) (lf 15906480331) (lf 1139544861982818492) (lf 96218610196615))) (node (node (lf 2885902347) (lf 97318524493969) (lf 188021991850006) (lf 3162451)) (node (lf 14161436819) (lf 35737953558569) (lf 193520556802136) (lf 131951596797976)) (node (lf 14832345243) (lf 106115490054320) (lf 139104933028083) (lf 126458870415456)) (node (lf 11879653543) (lf 114363102445710) (lf 3293449) (lf 11879653543))) (node (node (lf 43432789811215) (lf 8855301943827363070096) (lf 123709622395033) (lf 3539297)) (node (lf 30238650327047) (lf 136902151184565) (lf 1908841) (lf 119857371365406)) (node (lf 10671562897) (lf 113263121064070) (lf 136355684073654) (lf 10671562897)) (node (lf 95669055742090) (lf 114912858316945) (lf 3178789) (lf 95669055742090)))) (node (node (node (lf 2617434119) (lf 1360113478899417102) (lf 120410819158163) (lf 3424567)) (node (lf 113811198828687) (lf 7852236853) (lf 120410617757850) (lf 3506553)) (node (lf 17044376608779) (lf 102816283967642) (lf 1974385) (lf 105565599039546)) (node (lf 434221) (lf 50033081294923) (lf 2072701) (lf 434221))) (node (node (lf 92918464454791) (lf 35737416622097) (lf 16443416787) (lf 3342661)) (node (lf 5570224147) (lf 1396146674501828646) (lf 139103053766861) (lf 1179664)) (node (lf 102815008776331) (lf 139101174472885) (lf 7718330451) (lf 123159127523406)) (node (lf 127005338427527) (lf 15906611405) (lf 3219847) (lf 127005338427527))) (node (node (lf 13624270987) (lf 132503030849681) (lf 6510288969) (lf 3424599)) (node (lf 10182981059645553156114) (lf 66524279136281) (lf 15101305041) (lf 102265050841116)) (node (lf 17044242358287) (lf 1745097) (lf 139104933028021) (lf 138553498501216)) (node (lf 11879653513) (lf 53331750412361) (lf 3522833) (lf 11879653513))) (node (node (lf 25840603750407) (lf 11289920815357093109778) (lf 1117015867454554264) (lf 3457383)) (node (lf 87421443301523) (lf 136902151184537) (lf 13282160193960348811304) (lf 131951999451166)) (node (lf 15100797073) (lf 7047028807) (lf 1693419988130267192) (lf 15100797073)) (node (lf 4094009387) (lf 132506252353743) (lf 3326245) (lf 4094009387))))) (node (node (node (node (lf 141838208024582) (lf 12684992683) (lf 132506252353737) (lf 3359023)) (node (lf 96216999387271) (lf 133603213631667) (lf 6241869851) (lf 3441009)) (node (lf 100615985488007) (lf 4094124083) (lf 136905372803273) (lf 131953073193006)) (node (lf 15101075613) (lf 5973286921) (lf 16712016089) (lf 15101075613))) (node (node (lf 11208302727) (lf 97318524477583) (lf 1744981) (lf 3375425)) (node (lf 10035244958226898321416) (lf 16443154611) (lf 53332555816989) (lf 83572547584016)) (node (lf 50031738740763) (lf 35738221912093) (lf 132507057856689) (lf 136351925076026)) (node (lf 12081004712) (lf 113263389532298) (lf 139104664527037) (lf 12081004712))) (node (node (lf 110511187435657) (lf 35737416572945) (lf 16443416725) (lf 3342667)) (node (lf 12013707411) (lf 100617327796375) (lf 139103322218653) (lf 100065759117336)) (node (lf 8043492070650799079562) (lf 9298023808193998979228) (lf 16309182643) (lf 138552290541646)) (node (lf 3288670247) (lf 1504246261309063182) (lf 3326211) (lf 3288670247))) (node (node (lf 918820095555379338) (lf 132504104607913) (lf 66526963769429) (lf 3244381)) (node (lf 17044108140563) (lf 101717107974297) (lf 1982691) (lf 1277980)) (node (lf 10671579279) (lf 6912860231) (lf 1135043461982617780) (lf 1966192)) (node (lf 1400875) (lf 53331750395921) (lf 3522841) (lf 1400875)))) (node (node (node (lf 9799024774) (lf 15906250925) (lf 7718215763) (lf 3522863)) (node (lf 113811198713999) (lf 1089973376620322962) (lf 121510733439131) (lf 3539313)) (node (lf 819742003734659206) (lf 103916399648923) (lf 1117020816129196200) (lf 119858981978166)) (node (lf 15101075601) (lf 15638012103) (lf 1121530463204868280) (lf 15101075601))) (node (node (lf 11208417415) (lf 792729753094504590) (lf 6241853525) (lf 3522881)) (node (lf 11879456911) (lf 12685058197) (lf 68725987057693) (lf 100065222246416)) (node (lf 102814874558611) (lf 106115557187757) (lf 132506990543024) (lf 123158187999296)) (node (lf 10846928735012546469894) (lf 7315628109) (lf 139104597409980) (lf 10846928735012546469894))) (node (node (lf 1138699) (lf 97318524526737) (lf 188022394601542) (lf 3490127)) (node (lf 14161207443) (lf 1515577) (lf 9298167940976408625308) (lf 123155503644696)) (node (lf 51129237069845) (lf 175926222979120) (lf 66528306159669) (lf 131956025983066)) (node (lf 7046832169) (lf 114363102478534) (lf 3514795) (lf 7046832169))) (node (node (lf 17043571204107) (lf 8855234388183685070992) (lf 123709622493337) (lf 3473761)) (node (lf 30238650327059) (lf 101717107875993) (lf 1612345848116068390) (lf 100066161770526)) (node (lf 10671595665) (lf 113812943986823) (lf 1990887) (lf 136355548954736)) (node (lf 102815948431499) (lf 101553901283135817486237712) (lf 3473695) (lf 102815948431499)))) (node (node (node (lf 1543626759) (lf 1433647) (lf 7718199315) (lf 3326259)) (node (lf 96217938911367) (lf 7852171315) (lf 120960977617050) (lf 3375481)) (node (lf 7969822186296669536392) (lf 103366643826842) (lf 139104127393965) (lf 131953610063926)) (node (lf 1008911880251736208) (lf 15638143177) (lf 942171) (lf 1008911880251736208))) (node (node (lf 1122313) (lf 1450033) (lf 7852433429) (lf 3227973)) (node (lf 3422724115) (lf 1499191) (lf 139103322218715) (lf 119856431841296)) (node (lf 120409073885339) (lf 139100906021045) (lf 7852679267) (lf 136352327729216)) (node (lf 127005338443943) (lf 13758980237) (lf 3162371) (lf 127005338443943))) (node (node (lf 13624254603) (lf 132503030849705) (lf 1777753) (lf 3277139)) (node (lf 7748434236364146507923) (lf 35737953558553) (lf 193520556802128) (lf 136349643374616)) (node (lf 14832607389) (lf 696397) (lf 139104664576213) (lf 1835104)) (node (lf 12416524455) (lf 113813011087502) (lf 3326217) (lf 12416524455))) (node (node (lf 43433863553039) (lf 1466419) (lf 136904298930329) (lf 3342691)) (node (lf 2080563207) (lf 136901614280857) (lf 66528037642343) (lf 123155906297886)) (node (lf 12953313433) (lf 126457260597382) (lf 2039929) (lf 12953313433)) (node (lf 102266125508746) (lf 123709085573321) (lf 3195173) (lf 102266125508746)))) (node (node (node (lf 4764917767) (lf 1360113478899384334) (lf 133605361344659) (lf 3506487)) (node (lf 6420178585566483398790) (lf 93091568025198314593337364) (lf 1810525) (lf 3539321)) (node (lf 32437673631771) (lf 1548349) (lf 1657386792527921200) (lf 119859250413626)) (node (lf 160532187676712) (lf 1486237360156401674) (lf 8389566557) (lf 160532187676712))) (node (node (lf 110510650499207) (lf 62126769446959) (lf 14295916693) (lf 3162439)) (node (lf 3422773267) (lf 1396146674501828630) (lf 121510733389981) (lf 131951059927056)) (node (lf 120407194820747) (lf 139101174472877) (lf 7718199347) (lf 126457662455886)) (node (lf 819750800968704134) (lf 15906480269) (lf 3227907) (lf 819750800968704134))) (node (node (lf 11476885643) (lf 106114751766673) (lf 8120967257) (lf 3473751)) (node (lf 954848893111279762) (lf 66524816023605) (lf 123709823844560) (lf 105563585773596)) (node (lf 157232243359766) (lf 1745101) (lf 139104664330421) (lf 1884262)) (node (lf 15637815465) (lf 62128917192783) (lf 3293461) (lf 15637815465))) (node (node (lf 43432789794823) (lf 102816619602099) (lf 1117012018828214424) (lf 3211625)) (node (lf 100615582834835) (lf 136901614182553) (lf 13282196222757367775272) (lf 136350046027806)) (node (lf 15101075615) (lf 4899528713) (lf 1693419988130136120) (lf 15101075615)) (node (lf 3020251149) (lf 123709085573265) (lf 3211559) (lf 3020251149))))) (node (node (node (node (lf 1138823) (lf 11611234445) (lf 132505178546321) (lf 3440943)) (node (lf 113809185431687) (lf 133603213598867) (lf 6107586587) (lf 3457393)) (node (lf 819742003801809042) (lf 4094124059) (lf 136905372803241) (lf 102266795671606)) (node (lf 12953264273) (lf 7047028745) (lf 16712016057) (lf 12953264273))) (node (node (lf 10134610055) (lf 96218744414351) (lf 5973385299) (lf 3440961)) (node (lf 10035389090457605750796) (lf 12685090997) (lf 51133398229021) (lf 85771570872336)) (node (lf 85232590957988797898440714) (lf 68723839311901) (lf 132507057660081) (lf 138550948364346)) (node (lf 1368103) (lf 119860459298954) (lf 139104664395965) (lf 1368103))) (node (node (lf 110512261243017) (lf 62126769446953) (lf 9003002018649834406036) (lf 3359055)) (node (lf 14161191059) (lf 12282388647) (lf 139103053717661) (lf 105563317338136)) (node (lf 1286173) (lf 1581121) (lf 1099011914909499570) (lf 123159932829786)) (node (lf 3825541159) (lf 1504246261309030414) (lf 3350935) (lf 3825541159))) (node (node (lf 918828891648401546) (lf 132503030800529) (lf 66526963769417) (lf 3318163)) (node (lf 30238650343447) (lf 136901614297269) (lf 57731273252903) (lf 131951865233436)) (node (lf 87421577519247) (lf 5302181895) (lf 2040051) (lf 1982578)) (node (lf 1342104577746755594) (lf 62128917192777) (lf 3244315) (lf 1342104577746755594)))) (node (node (node (lf 1105927) (lf 15906349229) (lf 5704933395) (lf 3162419)) (node (lf 96217938911371) (lf 1482805) (lf 121510733373595) (lf 3309941)) (node (lf 1253401) (lf 103916399583387) (lf 1941613) (lf 123157516910646)) (node (lf 864778000343957648) (lf 13490512009) (lf 1024115) (lf 864778000343957648))) (node (node (lf 13355901063) (lf 96768768688270) (lf 7852466261) (lf 3547567)) (node (lf 7674638247921714299016) (lf 16443220149) (lf 105181121517887267174711324) (lf 102264245534736)) (node (lf 120407060603027) (lf 106115557187741) (lf 132506722107568) (lf 126456722931776)) (node (lf 10847144907794660253702) (lf 14027432139) (lf 139104597278908) (lf 10847144907794660253702))) (node (node (lf 1812062219) (lf 132503030849709) (lf 188022394601494) (lf 3539279)) (node (lf 12013756563) (lf 35737953558581) (lf 1843297) (lf 126454038577176)) (node (lf 33537051025421) (lf 106115557171377) (lf 66528305913909) (lf 133055537627226)) (node (lf 7046897705) (lf 936862535504150670) (lf 3547567) (lf 7046897705))) (node (node (lf 17043571204103) (lf 8855301943827497320592) (lf 136903762026649) (lf 3490145)) (node (lf 2080563219) (lf 136901614297241) (lf 15503777959) (lf 105563719991326)) (node (lf 12953313437) (lf 127007083520135) (lf 1990839) (lf 138555109113976)) (node (lf 102816082649227) (lf 123709085573325) (lf 3490079) (lf 102816082649227)))) (node (node (node (lf 2617368583) (lf 26941189316623) (lf 12470512453668838203410) (lf 3424565)) (node (lf 113810124955783) (lf 4094107701) (lf 120960977551514) (lf 3424633)) (node (lf 1269787) (lf 103366643761306) (lf 131957301805228) (lf 136351656640566)) (node (lf 1008911880117485712) (lf 8560262142083443769480) (lf 942139) (lf 1008911880117485712))) (node (node (lf 9740205152083657170950) (lf 35737416622125) (lf 14564368595) (lf 3260741)) (node (lf 1812127763) (lf 31339772698647) (lf 139103053766869) (lf 123154966773776)) (node (lf 102815008776339) (lf 139100906021037) (lf 7852679251) (lf 138551351017536)) (node (lf 100616656707719) (lf 14832771277) (lf 3187075) (lf 100616656707719))) (node (node (lf 10403045515) (lf 106114751783057) (lf 6510288981) (lf 3342675)) (node (lf 29139004497941) (lf 66524816023607) (lf 193520556769360) (lf 86871887822876)) (node (lf 8117414155484147122316) (lf 178126521466952) (lf 139104664576181) (lf 131956428636256)) (node (lf 15637749927) (lf 1712209) (lf 3457297) (lf 15637749927))) (node (node (lf 25840603750411) (lf 63225878470707) (lf 136903761928345) (lf 3359079)) (node (lf 3691241495) (lf 106115288604825) (lf 66527500755017) (lf 126454441230366)) (node (lf 15100797081) (lf 1646665) (lf 66528306077753) (lf 15100797081)) (node (lf 102266259726474) (lf 132505178595529) (lf 3260709) (lf 102266259726474)))) (node (node (node (lf 4765048839) (lf 1360112928808026126) (lf 119860996235410) (lf 3522871)) (node (lf 7600770206283894702214) (lf 12416622771) (lf 53332555817045) (lf 3187075)) (node (lf 50029859676187) (lf 35738222026781) (lf 1657386792527724592) (lf 123157785346106)) (node (lf 1417385) (lf 120410416455883) (lf 8389566525) (lf 1417385))) (node (node (lf 92919001325703) (lf 62125695688721) (lf 14832836821) (lf 3293511)) (node (lf 5570256915) (lf 1396146674501730326) (lf 139103053766813) (lf 136349106503696)) (node (lf 120409073901723) (lf 139100905971869) (lf 16443662547) (lf 1687630)) (node (lf 1035923583082487942) (lf 1695823) (lf 3260675) (lf 1035923583082487942))) (node (node (lf 13624369291) (lf 132504104607917) (lf 6510288921) (lf 3490135)) (node (lf 954862087250813074) (lf 66524816023593) (lf 23757471843) (lf 113260167282716)) (node (lf 157232243359758) (lf 14228750536) (lf 1135043461982863540) (lf 131956831289446)) (node (lf 12416524425) (lf 53331750412305) (lf 3375385) (lf 12416524425))) (node (node (lf 43433863667727) (lf 102816485367955) (lf 1117015867454455960) (lf 3309929)) (node (lf 87421443301511) (lf 9150449853405433594024) (lf 136905372803303) (lf 100067235512366)) (node (lf 12953297049) (lf 7047094345) (lf 1693419987324829752) (lf 12953297049)) (node (lf 4094042157) (lf 132505178595473) (lf 3309863) (lf 4094042157))))) (node (node (node (node (lf 1204359) (lf 15906218155) (lf 132506252353681) (lf 3457327)) (node (lf 96217938927759) (lf 837769598330101906) (lf 12765561280206010400794) (lf 3482023)) (node (lf 819738705199775878) (lf 3959840795) (lf 132506789159081) (lf 105565330604086)) (node (lf 15100747921) (lf 14027399367) (lf 136905641238745) (lf 15100747921))) (node (node (lf 11208351879) (lf 792729753094504590) (lf 6241820755) (lf 3473729)) (node (lf 10035389090457605750792) (lf 12416622741) (lf 53332555767837) (lf 86871082516496)) (node (lf 102815008792731) (lf 95509714816837451367415836) (lf 132506990739664) (lf 113262583201856)) (node (lf 30239724216359) (lf 1679437) (lf 139104127525053) (lf 30239724216359))) (node (node (lf 756688309946753158) (lf 62126769446929) (lf 5973368903) (lf 3440975)) (node (lf 10403111059) (lf 12282388631) (lf 139103053652125) (lf 113259898847256)) (node (lf 15944730714125) (lf 175926223011896) (lf 2007157) (lf 126458467762266)) (node (lf 2751782921) (lf 1504245711217672206) (lf 3449251) (lf 2751782921))) (node (node (lf 918828892453707914) (lf 132504104607889) (lf 66526963769369) (lf 3375457)) (node (lf 2080579607) (lf 106115288719529) (lf 1612345848116297798) (lf 136349911810076)) (node (lf 87421510402190) (lf 12027736546106405347334) (lf 2040039) (lf 2031736)) (node (lf 102816082665643) (lf 53331750363153) (lf 3359007) (lf 102816082665643)))) (node (node (node (lf 1006706695) (lf 15906218125) (lf 7718264915) (lf 3277107)) (node (lf 113810124955787) (lf 3825639475) (lf 120410684874907) (lf 3342709)) (node (lf 10330573028832560988180) (lf 102816351084699) (lf 139104396091597) (lf 126456051843126)) (node (lf 1008893188419813520) (lf 14564335817) (lf 1024091) (lf 1008893188419813520))) (node (node (lf 13356032135) (lf 96768768655502) (lf 7852499029) (lf 3178821)) (node (lf 1204243) (lf 16443154581) (lf 123709890978005) (lf 105562780467216)) (node (lf 102814874558603) (lf 139101174472891) (lf 1085497268139327664) (lf 1572928)) (node (lf 100617059377319) (lf 14832738507) (lf 139104060407996) (lf 100617059377319))) (node (node (lf 5033287691) (lf 106114751783081) (lf 188022394503190) (lf 3211601)) (node (lf 14161240211) (lf 66524279136309) (lf 1585320401323098192) (lf 1245208)) (node (lf 51131384569877) (lf 12953526449) (lf 13724936101522781667380) (lf 136354072559706)) (node (lf 7046766601) (lf 114363102478478) (lf 3211529) (lf 7046766601))) (node (node (lf 25840603766799) (lf 8855301943827497287824) (lf 136904298930377) (lf 3514795)) (node (lf 3691175955) (lf 106115288703129) (lf 1044962122311188646) (lf 113260301500446)) (node (lf 15100797085) (lf 127007486173319) (lf 1892535) (lf 15100797085)) (node (lf 102266259734699) (lf 132505178595533) (lf 3522847) (lf 102266259734699)))) (node (node (node (lf 4764852231) (lf 1360113478899417126) (lf 133605361361107) (lf 3359031)) (node (lf 113811198697607) (lf 7852204085) (lf 990912328639266970) (lf 3449251)) (node (lf 17044376608787) (lf 846779546229620890) (lf 138554371571884) (lf 138550679928886)) (node (lf 434217) (lf 1663051) (lf 745531) (lf 434217))) (node (node (lf 84122371432583) (lf 35737416622121) (lf 14832804051) (lf 3293509)) (node (lf 3422740499) (lf 30239992635415) (lf 121510733455517) (lf 126453501706256)) (node (lf 120407194820755) (lf 139100906021021) (lf 7852679219) (lf 119860592590926)) (node (lf 100617059360903) (lf 15906513101) (lf 3195139) (lf 100617059360903))) (node (node (lf 11476787339) (lf 132504104607919) (lf 8120901717) (lf 3359063)) (node (lf 46731190542357) (lf 66524279136297) (lf 15101305049) (lf 100066027552796)) (node (lf 1302559) (lf 1679561) (lf 139104933028053) (lf 136354475212896)) (node (lf 12416589993) (lf 53331750412365) (lf 3490065) (lf 12416589993))) (node (node (lf 43432789794827) (lf 63225610002451) (lf 1117015867454554312) (lf 3424615)) (node (lf 3691175943) (lf 136902151184553) (lf 66527500754985) (lf 1294366)) (node (lf 12953313425) (lf 5436416071) (lf 1693419988130267224) (lf 12953313425)) (node (lf 1417261) (lf 114912858284177) (lf 3309861) (lf 1417261)))) (node (node (node (lf 9597689991) (lf 97318524510375) (lf 133055135768722) (lf 3277117)) (node (lf 7600842263877932630150) (lf 12685058227) (lf 53332555817037) (lf 3219847)) (node (lf 32437673615371) (lf 68723839311931) (lf 1657386792259289136) (lf 1523770)) (node (lf 1482921) (lf 120410282221707) (lf 8389369917) (lf 1482921))) (node (node (lf 110511187370119) (lf 35737416605713) (lf 16443449557) (lf 3342663)) (node (lf 5570453523) (lf 1396146124410372118) (lf 139103322218709) (lf 138548129792016)) (node (lf 120409073868947) (lf 139100905906333) (lf 16443662515) (lf 131955220676686)) (node (lf 1035927981128999046) (lf 44535523106831) (lf 3285391) (lf 1035927981128999046))) (node (node (lf 13624500363) (lf 132503030833297) (lf 8120901705) (lf 3539287)) (node (lf 954862087519248530) (lf 66524816023577) (lf 1884387) (lf 119857237147676)) (node (lf 157232243326990) (lf 1630279) (lf 1117027414004367540) (lf 133056342933606)) (node (lf 15637881001) (lf 62127843434513) (lf 3424537) (lf 15637881001))) (node (node (lf 113809185431691) (lf 133603213615283) (lf 1794139) (lf 3285391)) (node (lf 100615985504407) (lf 9150418326558640242840) (lf 132506789404873) (lf 105564793733166)) (node (lf 15100780697) (lf 5436416009) (lf 16712114393) (lf 15100780697)) (node (lf 7315234829) (lf 132506252353741) (lf 3326247) (lf 7315234829))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfe11e82470dfd 0x1bfc354823b0d5d 0x1bfe1c7835c8d53 0xf3a3b7c3d5079d) (w 0x147a3b8c3d3070e 0x1bc10c47738d52 0x19d635086748eeb 0x188c2f3c6a10bcd)) (q (w 0x181634b86048eef 0x1de63a884f30ead 0xd223bdc6a10c45 0x1734315477d8eee) (w 0xd2c2e586288c57 0x454189477f8bda 0x1e0e34b86948f03 0xd2c2bc87858c4a))) (q (q (w 0x1a5434b86828f0f 0x15ec2e6869a8d07 0x1a8430147898bde 0x1e362f386928f17) (w 0x1a543c7c6970cd1 0x1e462bd84d50d2b 0x199a3c9c4f30aed 0x1a8434947958bce)) (q (w 0x1e6633a86928f2f 0x1e6e3ae83e90d6d 0x1e7637c83e90d4d 0x180a33cc5c90cf1) (w 0x1e5c30b46038ef6 0xf441d686fe8f2f 0xfc41fb835c8f3f 0x17be2e685ee87e3)))) (q (q (q (w 0x85a2ebc66f0bad 0x78c18a47a18352 0x1e9611d834a8f47 0x1b963a584a30dc9) (w 0x1d2e30386870bd5 0x13523d3c35f07a1 0x1e7c1e947a987d2 0x1dce27987728f3f)) (q (w 0x2a3d5c45b09a9 0x1a7430647ad850a 0x1ebe16a82b88c1b 0x16aa3d8c0e502bd) (w 0x66a3d9c203040e 0x1cd23dac5bf0bea 0x1cd6394872b0966 0xd243dbc77702bd))) (q (q (w 0x16fc31a83548f73 0xbbe17781a28c6b 0xa043ddc1ed0015 0x19b23dec313062a) (w 0x1f0631487bf8cde 0x192a324c6870c91 0x1862325c6090cde 0x1e5426945c78b8e)) (q (w 0x4b4098800a8f87 0x4ac097800a8263 0x1f14098871a8f8b 0x1f162e286388263) (w 0xd723e3c5f906aa 0xbba3e4c4c1097e 0xe7424a42ef85ea 0x172430347cb8972))))) (q (q (q (q (w 0x1f36313821b0c0f 0xd723e7c08f0015 0x1a8430b47d187da 0x1f4e3c2857a8c2f) (w 0xaf43eac6170c45 0x1f662e5861a8faf 0x19623edc5ed057a 0x1f7e2f487dd8d2e)) (q (w 0x1a8432b47e1889e 0x17a23f2c6930fc7 0x173434547e78b8e 0x31c08547e98a3e) (w 0x17362e6860a8fd7 0xf1422787dd0c8d 0x1fb625c835c8c8f 0x1fbe386845b0e29))) (q (q (w 0x17b23f8c7e30ccd 0x1dec32b45cb8b96 0x1cac16a87568bdb 0x93c0d146578e1a) (w 0x1fce12481a28ef7 0x183a3fac0990459 0x16fe2fa82790b7e 0x17e22fac62f06a9)) (q (w 0x2a2e2c19b0b8a 0x124a2fcc139026a 0x93c3f947f78196 0xd4410083108fe7) (w 0x17cc0cd47f98656 0xcbc18945b98b72 0x1fee3e083488be7 0xe8a3fec13d02cd)))) (q (q (q (w 0x2340b347ff875e 0x2640b348018272 0x201612b83509007 0x2a403c3a10015) (w 0x1f341a448098502 0x202e09b800a8f9b 0x199c322c6a10c89 0x203632485ea8d43)) (q (w 0x181430c480f878a 0x26a30cc21b0c0b 0x26e1e883cb00b2 0x1d22408c7e102bd) (w 0x1bba409c71f0b2e 0xe8424846478c8e 0x1b8c1928768902b 0x1dfe3bf815e902f))) (q (q (w 0x37a323c8110c8d 0x1d2c0af48198542 0xe44285481b8436 0xc4240ec52b0a52) (w 0x14b240fc32904f6 0x1a12410c38f0726 0xdbc1e848238b92 0x6740d082fe86df)) (q (w 0xc540668288904b 0xeb41d248278622 0x1d52415c3d31053 0xedc28b482d8a52) (w 0x14b2417c52d0a52 0x1ffc24c48318a16 0x75c13447ff8926 0x1c2c0d487469067)))))) (q (q (q (q (q (w 0x78c1398310906b 0x1f3e04a87ce906f 0x20e614e82a50625 0xc4c18c820303e1) (w 0x20f634e85b29077 0x20fe0cd80030be2 0x1aca2a4c5490af5 0x20609e85f90102)) (q (w 0xc4a420c4670af5 0x26438048438636 0x5cc16c86ca908b 0x211e15987570cae) (w 0x1d9c424c2d50e5d 0x86430183489097 0x16d42d98002909b 0x16d61c383728b67))) (q (q (w 0xf42427c2570a59 0x1fdc0b34851805a 0x1e5c2be47f7826e 0x16d41e74853857a) (w 0xc6c1a345b587a6 0x215e189862310ab 0x216616982d50da5 0xd7242dc13d0925)) (q (w 0xb642bd485d87ea 0x210616c884090bf 0x15f2430c2d50695 0x1724313486389e6) (w 0x21962a385a88b93 0x16b22e4c5c90d09 0x1bb2342c5470636 0x15bc270486785aa)))) (q (q (q (w 0x12d43f644e18ada 0x2a434c4910fdb 0x10fc2af486b805a 0x21b63ea82ba887f) (w 0x7c418a486f868e 0x2196286886490e3 0x8b2439c13f0925 0x8b243ac2030412)) (q (w 0x16c118487783a2 0x16a4156855e90f3 0x8b4380487b8b5e 0x21fe21c841e90fb) (w 0xf42440c2e706a1 0xa8c144488387ea 0x221e2928514910b 0x222607e80f90015))) (q (q (w 0xc62445c4ff0a4d 0x11042d7488d827a 0x22460d08288911f 0x1942449c0950e79) (w 0x225631786518d3a 0x136a320c69d0c81 0x24c005489787f2 0x215642a83129133)) (q (w 0x1aea44dc32f0b59 0x8ec381c7030472 0x1aa4381489d8426 0x227e0f183188e07) (w 0x59a450c2d90e65 0x1a5c33b448f891e 0x228e21e835c8cef 0x149c29581db0a15))))) (q (q (q (q (w 0x181630282168a17 0xd72237c46f06b9 0x11842bd48a58712 0x16b41068514914f) (w 0x9b2455c5a91153 0x1f42136c26f033a 0xfe41e5426f87e6 0x182e3f4860a8fa3)) (q (w 0xd54001883d0c5d 0x169415685628c5f 0x1fa6201835c8ac7 0x66a41ec32b0629) (w 0x181415f47c78f8e 0x1fee3fd84d08c0b 0x1342456c66f0d11 0x12cc2d648af88ba))) (q (q (w 0x22ce3ea834a9163 0x1bf637e806f0d55 0x14dc2dfc5bf0335 0x1f7c22648b58526) (w 0x7fc3e348b782b6 0x22e63ca84d083ff 0x22ee24c83af0925 0x16a245ec0e702b5)) (q (w 0x1741d148bf841a 0x57a460c4930922 0xd1a461c2bb0fce 0x15042af48c5864a) (w 0x1f4c1a348c78546 0x232e1dc85169193 0x1352466c13d0625 0x233e22787f18fe2)))) (q (q (q (w 0xd72468c12302b5 0x14b2235c47108d6 0xd2c2be823309e2 0x11a4237447185be) (w 0x1fa61ff87e888df 0x14b4293820b1195 0xa8c156831091a7 0x1e563ca84d491ab)) (q (w 0x8c246bc11b02b5 0x1541e7487790ee 0x22b433648d980ba 0x135435083c08cdb) (w 0x1f663ec865c915b 0x134246dc7e70575 0x56a32cc6590f1e 0x1f840ad478f8f2a))) (q (q (w 0xf6426a47e181ea 0x18e631c835491bb 0x41a32ec66f0cb9 0x23860b388df82ea) (w 0xf2a30ec62d0c39 0xfe4471c3cf0052 0xe601c80ac91cb 0xdca32cc659089d)) (q (w 0x1472473c3cb11c6 0x3d40ad48e987b6 0xee41db84da91d7 0x18dc332868c91db) (w 0x1132477c3550a9e 0xd52478c6690fba 0x18dc1aa46338c66 0xd543e285fe8c6f))))))) (q (q (q (q (q (q (w 0x225644a83548f8b 0x50424c48f3882a 0x23de07a82ba91eb 0xd1a47cc4b50b51) (w 0x23f62be88fb8f0a 0x154c47fc4bf0b51 0xcb619683129203 0x572481c7c90b51)) (q (w 0xb4c1a5490580e2 0x1c4407815c920f 0x20660618818901f 0x158a381c3450e05) (w 0x170400145638882 0x170e2e180028b83 0xa2dbc5b70005 0x16f400145bb8b76))) (q (q (w 0x16f62f8819a8007 0xa6a0cdc5f70335 0x18c41aa429b8c2a 0x177e34b85de86ab) (w 0x175214dc6970535 0x19bc2f045d58d0e 0x176631685d88bc3 0x18ea2f1c62d0bc5)) (q (w 0x1a7c2db45f18d3a 0xd5634f83548b6f 0x18ca2ddc6910b75 0x19fc00145f78d22) (w 0x174633285d08007 0x18f22edc6650bb5 0x19942e046158cca 0x18b633286368b83)))) (q (q (q (w 0x17fa2e9c6210ba5 0x188430945ff8c42 0x170e31085c28c27 0x221a310c439118d) (w 0x115c3164631876e 0xac40d1463388be 0x82c0ce88308c6f 0xc741a3463b8a2e)) (q (w 0x13d427b87c68c7b 0x13de02d81f089eb 0x20ea332c1430625 0xd22337c009019e) (w 0x1704308467f8c56 0x15ec3f2844c8d0f 0x1a5e1ce88e68d23 0x23aa34ec6330335))) (q (q (w 0x143c285469f823a 0x221e406815c9063 0x1641d248c7878e 0x145a484c3d10796) (w 0x145e293852d0416 0xc4a454c8a911fd 0x3b42e1490b824e 0x7c2486c15f01e6)) (q (w 0x1e142be490f80ae 0x8cc27887858696 0xf0a488c52b0a4e 0x221e03883df110e) (w 0x124a489c32f0b5d 0x39c45b49158812 0x1a460748690922f 0x246617882f70345))))) (q (q (q (q (w 0x16b248dc4390b59 0x3a4226491d866e 0x2486013800a923f 0x68a348c2d90d21) (w 0x18b433e492384c6 0xd1c342857a924b 0x18ac493c6930d0b 0x13e2494c65f0fc6)) (q (w 0x1e9a33dc5b90cf6 0x40400547a780d2 0x24b62ab88aa9257 0x16a2497c1150925) (w 0xe5c24849318aae 0x172428f49338812 0x131c1ae45c98696 0xe4429444c7898a))) (q (q (w 0xabc08943918a56 0x113c00983c6926b 0xa5c2a7436586ca 0x170a14bc5770afa) (w 0xf141e0804f0026 0x113c05c84148027 0x4c32a49378896 0x112c22780b9082a)) (q (w 0x24e61d883a28173 0x12b249dc0cb0015 0xe6a256c5f70cc6 0x13e1e283c1009e) (w 0xe6e1a387c109a1 0x7c21e0c04b0b65 0xc522fbc319066a 0x16941894663865e)))) (q (q (q (w 0x23c647884d0927b 0xa2249fc1330625 0xc6418a8941853e 0x25163e1815a9287) (w 0xc524a3c1d30345 0x33c20f412f825e 0x70c2e24949892a 0x2536204844a9297)) (q (w 0x107c337c0d10cdd 0x254610084f6929f 0x33c4a9c3a30929 0x2556460841f0012) (w 0xd724abc5c50d1d 0x17d225bc4bb096e 0x13ea25dc04f0c82 0x143c2d444fb924a))) (q (q (w 0x11d4236835c8c83 0x11d649788ea88db 0xed437f49258812 0x252424846ff887a) (w 0x25260968492925f 0x16b218fc31f0691 0x2b24acc5590666 0x39c467495b80d2)) (q (w 0xab6156856092bb 0x14b22b0c5590345 0x3940ad495f87aa 0xee41d8849092c3) (w 0x25961da835c92c7 0xd424b3c5110b55 0xe2447349698656 0xe7449748e78796)))))) (q (q (q (q (q (w 0x21403f800a92d7 0x247e22e891e92db 0x25aa496c92d06b9 0x24c41ae496f86b6) (w 0x32418949318fda 0x25ce07e800a92e3 0x24360ae81191219 0xd9a4bac66d0a39)) (q (w 0x6e226844b0036 0x132234ac69509a1 0x9142e2497786b2 0x9161a582418482) (w 0x56a4bcc0f502bd 0x228a242c44d090a 0x33424948a3875e 0x106c09f849892f7))) (q (q (w 0x21761f7885c92fb 0xd741fa85030a2d 0xd5c1ad847692ff 0x18ee1d8863a9303) (w 0x142a4c1c29f050d 0xa1418c463b8c76 0x15141858492930b 0x261e2a984170b5a)) (q (w 0x124a4c4c62d0d19 0x106c4a4498b8832 0xd6c287887a9293 0x263628881a290f7) (w 0x14520ddc1d10375 0xe24484498f86b6 0x1eb4189499186ae 0x11bc258892e9327)))) (q (q (q (w 0x265e07288c2932b 0x149a4ccc25d1245 0x24624cdc35d0772 0x34420f499d8a22) (w 0x26862598896933f 0x143c2d485870a4d 0x268e10585aa8b0f 0x25d61f489750f51)) (q (w 0x7c21d9c3b300c9 0xac49d49a58402 0x137629984dc934f 0x1c124d4c2df0e29) (w 0xb7c1cd49ab8b22 0x8dc0cd49ad88ce 0x4f424c49af846a 0xc5414f83189363))) (q (q (w 0x9c11181ba9367 0x88e235818c8377 0xf4a4dac083045d 0x10d420e49b78122) (w 0x21dc0df82309373 0x26f614f85ac9377 0xf42408c0e71021 0x32c3ff49bf8132)) (q (w 0x137c2a285709383 0x20ae41589be9387 0x153a4e2c27f0621 0xd6423e495792ae) (w 0x262414b447988f2 0x11f61428312852f 0xf3c1e883af1149 0x2626045822e914b))))) (q (q (q (q (w 0x1e1611d84f30f09 0x13aa4e3c4ed037d 0x1e66279857d0f32 0xc424e4c1b30451) (w 0x232a4e5c315019a 0xda41ae48cb8b4e 0x10e42af49cd8f96 0x16442a749cf8a7a)) (q (w 0xa4c308868d04f2 0x27463f684928c23 0x20724e9c3f50795 0x86a4eac19d049a) (w 0x1f5c1a5460b8c16 0x326064800a8faf 0x126424a843712c9 0x20a641483d092cb))) (q (q (w 0x20fa4ebc2070345 0x7b44a141f983f2 0x12de25b819493b3 0x1ad23ebc2d30fad) (w 0x8ec11c875507fa 0x186630c82be93b7 0xf4c1e7838712c9 0x241e11d890692cb)) (q (w 0x25a24eec603042d 0x185c15c49df84ba 0x169415649e18c46 0x16961a3872e855b) (w 0x12524f1c41f0931 0xc4a4f2c129097a 0x10dc24a45f78bee 0x41a4f3c8f5083e)))) (q (q (q (w 0x14524f4c0050012 0x10dc20f49eb8416 0x27be0d4875093db 0x220a4f8c66f0015) (w 0x105c4e8488386d6 0xe2c1e849f386ba 0x27421c5c3f50a2e 0x145e1ac84b51236)) (q (w 0x16ba48dc09506dd 0xec41d249f58a26 0x27e61d283d293ef 0xdca1b4c3690f91) (w 0x15ac4e149fb8712 0x27f628185269387 0x1a9a407c3df101d 0x1ac24ffc07300fa))) (q (q (w 0x27fe4ff86ef00de 0x11324f7c9ef0e19 0x12ac2684a0181ea 0x281607a88c29407) (w 0xf1a503c3db0785 0x282639f875d06c6 0x282e286849b1225 0x8b411480551241)) (q (w 0x79c4e581e71243 0x68a506c1e7062a 0x1eec18a4a0f83ce 0xc544e589209423) (w 0x3e409a81669427 0x8bc0f48898942b 0x15ea0f4c24d0452 0x34424c46958d2a)))))))) (q (q (q (q (q (q (q (w 0x15ac1b1872c9133 0x28661528310942f 0x286e0eb81d30451 0x107250ec335104d) (w 0x223c2af4a1f886e 0x275628889d4911f 0xc52510c09302cd 0x68a43ac1e710ea)) (q (w 0xa7450c4a2385f6 0x1576447855c9433 0x223e1ee83e90e7d 0x14b2512c1e70e01) (w 0x4f418a4a278fd2 0x32404f81669453 0x28ae23386ce813f 0x16aa516c2890631))) (q (q (w 0xd8c3844a2f8aa2 0x16ac1dc85149463 0x74c1174a338b5a 0x251e41c8946946b) (w 0x137a51bc56b0ec9 0x122c50f4a398ad6 0x119c4ba4a1f8a8a 0x26d60d889b49477)) (q (w 0x9440d88083044d 0x94015822e947b 0x94c12681a28057 0x1f243f684c8947f) (w 0x290622084c7076a 0xe0e1c180110069 0x7ec1c185d10335 0x134a2e8c0a5014e)))) (q (q (q (w 0x13cc28d4a4387b6 0xd42523c23b148b 0x29042d74a49865e 0x13dc41c4a418b56) (w 0x29363f484da9497 0xd72527c5210b51 0x4cc2494a51880a 0x295619e85ac94a7)) (q (w 0x1a42325c64b0435 0x126c2d7469188c2 0x1c5423086c294af 0x116c23086ca94b3) (w 0x1b4c22e875694b7 0x11743674a5b94b6 0x8a252fc75314bb 0x27fa530c22f00ae))) (q (q (w 0x8ba531c3f9080e 0xe2a0eac1db03aa 0xe943b841db86ae 0x3a432c438b86ae) (w 0x19663a986cf14be 0xf2a532c505105d 0x2422451c6ff1146 0xe4c1ab88d3097a)) (q (w 0x1ec42b4871091a7 0x1bdc3d486710bde 0x234c0b686b90ec6 0x1d4c22986cf0302) (w 0x1e7c03488a30dfe 0x234e26b8479087a 0x299e37b80e702bd 0x86a534c0690d9e))))) (q (q (q (q (w 0x147c32c875b09ca 0x1c442b383e9047a 0x2642b486b90e02 0x17bc4118a6902ee) (w 0x1344338866b0b9a 0x196603487530ec6 0x6a407482750c31 0x1d6c38887650e3e)) (q (w 0x159c2b485650cc6 0x97412b81f10e02 0x132c32c852d0466 0x114c367849b11a6) (w 0x1e7c03483a10726 0xd5c484848d087a 0x11e437f83cb1146 0x2240c8439389ae))) (q (q (w 0x1e8c38f44cb832a 0x1c04381831f0432 0x299c03480990112 0x54c25e876912fe) (w 0x18ac2e685ef0996 0xe4c39784d10ce2 0x114c367849b08f2 0x10f43cf80690ea6)) (q (w 0x228c1ab8909091a 0x54e37f83cb09ae 0x159418fc5930ec9 0xc540f680c88727) (w 0xd8427d40c98626 0x13ee2ad835c8997 0xab230cc20b0c61 0x14c1d942ad8882)))) (q (q (q (w 0xece01789c680a7 0x23e20e3c1c70705 0x14dc30843838aa6 0x18c61fa89fc8c23) (w 0x257232cc38f1321 0x10f4452470388ba 0x228e0ce8a648f47 0x1a5a265c3630995)) (q (w 0x12d44c3469786ae 0x11a62348994914b 0x41608280070211 0x2762084c6ff0f45) (w 0x26441547a38012 0x234e10385149057 0xd8c1ee80730789 0x2576412896891f3))) (q (q (w 0x25fe02e848d0749 0xd424c3c49b0925 0xfa43864991904a 0x26560bb817b0d56) (w 0x271e3a183dd0d7d 0x68c4ecc2e106a1 0x29961b184ea93fb 0x16d2533c38b06e5)) (q (w 0xd8c39e4a6980be 0xd361a685aa94d7 0x220a06ec44301b9 0xf7c39c4a6d812a) (w 0x2440054a6f8d6a 0x1d6c279876694e3 0xff41fc818e94e7 0x29de1dd806694eb)))))) (q (q (q (q (q (w 0x2a53cc08b0159 0x13dc189412b8256 0x29ee19481a1103e 0x1c06381bd0591) (w 0x22061318880837b 0x259a53ec5110b5d 0x16ba53fc5110aba 0x18c1084a818966)) (q (w 0x84613d81a280c7 0xca440f821f06a1 0x187e3da861e9507 0xbde17b824f06a1) (w 0xc4a542c4f30af1 0x170a44cc13f1132 0x16aa543c119022e 0x135c23c455d8aba))) (q (q (w 0x15744c7855e9513 0xa04188498f9466 0x263c105855c9517 0x2a3e11e86a6951b) (w 0x261a548c00903e1 0x4fc49049878812 0x2a561b186ee9527 0x214a05cc3630171)) (q (w 0x214e16c846101d2 0xc4a13ac2750575 0x22fc2d64a978666 0x2a660f389ca917f) (w 0x2a6e39d81a90e11 0x14aa54ec26306a1 0x36c31b4a9f9482 0x54c3ff40db8516)))) (q (q (q (w 0x4dc00482b1018a 0xa2c0a9809e8517 0x1c00481a3026e 0x278a04fc43d01b6) (w 0x4f40f8800900be 0x13240c7809f1452 0x27e21e835d0712 0x12f406dc3930e91)) (q (w 0x11b423785ad013e 0x148c2c585650ad2 0x2a7440285ab0a1e 0x15841a8825d04ce) (w 0x27e1a8825d153a 0x54e38f85950ec9 0x27e04f8565065e 0xd34294428b933a))) (q (q (w 0x27c2c285810516 0xa2e1978310813f 0x1ffa158c32f0b55 0x7d4031434d81a2) (w 0x7d62ca871e80c7 0x1b0a1c9c11d0db1 0x1bdc2b0c0f501ce 0x1c540d487608b0b)) (q (w 0x1b661fe852c8c6f 0x1eba4cec0f50579 0x8ec1a449e384e6 0x13f627e882e953b) (w 0x20be11c806f0efd 0x1cc2309c6130d1d 0x1d6a354c89d0d52 0x2a86388889d8352))))) (q (q (q (q (w 0x2a8e169886d120d 0x1f1a552c3630789 0x21dc3804aa78382 0x2aae0d8822e9553) (w 0x92c556c2510345 0x237623288dc955f 0x238a558c41b10e5 0xe841e74ab390ba)) (q (w 0x8ba55bc07f156b 0xfb434b4ab980d2 0xd6c258896a9577 0x25ae07885b28963) (w 0x20121a6c34d0015 0x295a14fc29f053a 0xe443f64a578a1a 0xbec282858a957b))) (q (q (w 0x2b062a885ac957f 0x2172075c0eb12d5 0x1d42e0496b8aae 0x154c2d64ac380f2) (w 0x1e2c3408a46958b 0x15140678a1e958f 0x2b263a58218943f 0x16aa200c40114a1)) (q (w 0x153a528c2a9054a 0x10b62bc857d085a 0x2b2e27f84050a59 0x2302566c46b09b5) (w 0x163c3a44acf8872 0x2b4e16a86d695a3 0x9e256ac45b0ecd 0x8e443046878d0e)))) (q (q (q (w 0x4be0f6812e95af 0x1c4256cc13f0015 0x80c1a14adb85aa 0x4921a1c3130632) (w 0x872092c5bb0bca 0x8ba10ec15f0e96 0xdfc01a45e5812e 0x1a1a01ac0a3014a)) (q (w 0x3d438840a38176 0x1d2e11487008d0f 0xb4456ec2430695 0x1f8c4a6849695bf) (w 0x13544568667072e 0x2b8646d88ea892f 0x187c1934ae381ea 0x187e24088b6864f))) (q (q (w 0x1ee2572c09110ed 0xb344d74ae780de 0x16362c68764935f 0x1c023ddc7bb0e01) (w 0x1f8c5004ae990ea 0x2bb604b823095d7 0x1b8a573c23915cd 0x223c35c4aef8d3e)) (q (w 0x2b465688768911f 0x1daa578c7f30e01 0x134c26883e908b6 0x2bd64bc871095e7) (w 0x2bde16980e910dd 0x141457cc2650a59 0x92c1164afb87fa 0x26a4361424b83ce))))))) (q (q (q (q (q (q (w 0x228436249a990b2 0x3a4367485990b2 0x2bf603e815e9143 0xa2257fc079150d) (w 0x128c45c4a919522 0xbec08948b98d3e 0x143c2d74b018082 0x28a581c4c706ba)) (q (w 0x7c44e54b058526 0x1d224e5c2890012 0xcd453e4b07863e 0x1af416a86aa94fb) (w 0xd241a382391613 0x2c36283852c9617 0x37a587c23b11d1 0x2062060c0c10886))) (q (q (w 0x11408944438886 0x12a425386389623 0x6a43258aa49627 0x2c563bb88c48c97) (w 0x1d9258bc0bf1169 0x8e435c4b198aca 0x2c762b7875a9637 0x187a58fc7d51339)) (q (w 0x14443b144838906 0x2c8619185bc8c3f 0xd2a591ca970345 0x166c4644b25963e) (w 0x1f8c242459b8b3e 0x121633886670bde 0x120e242848309a1 0x50a242c2111645)))) (q (q (q (w 0x2b622cfc005000e 0x12c0054b278282 0x26be4d783469653 0x1b6613285070db1) (w 0x2e2595c2910145 0x299205cc6450fc6 0x116c2be4a658352 0x9fc1894b2d85aa)) (q (w 0x1b9e56986e6965f 0x2b4e38482d50e81 0x2cc61888273057d 0x263a205c40b0c5d) (w 0x29fa491c32f1246 0x27c3b34b338676 0x28ca59ac7690ec6 0x1be219cc1a10672))) (q (q (w 0x164438f4a8f951e 0x67c0d0826a8b23 0x2ce62aa8a32966f 0xd4259dc2631491) (w 0x165c3904b3d84ba 0x16543a647218b26 0x120a2cac7210e36 0x1d72241c0e708ba)) (q (w 0x420a472186c6 0x1cdc03986b28e9b 0x2cce0d08b328e6f 0x1da259fc56d02a5) (w 0x2d0e2b68b418b1a 0x16a25a2c5910ed1 0x145c4cf4b478936 0x4cc25e8a530626))))) (q (q (q (q (w 0x29ee13d8a7a933f 0x259a59ec33b1679 0x268c5194b498a8e 0x2d2e2b287669347) (w 0x9aa5a6c4f30e75 0x8f428f426b8416 0x1b7a5a7c4f307d2 0x1d9a5a8c8d711a2)) (q (w 0x10ec0894b538ad2 0x2d5e047816696ab 0x29da1d7c3af12fd 0xabc060420f841e) (w 0xabe10986a88183 0x22a2354c09f1665 0x68453f44bf897e 0x6f606681bc9153))) (q (q (w 0x12fa4bfc337133d 0xb8454144bf8aa6 0x29de1ee83c2933f 0x254a53fc05913cd) (w 0x1ffc20f843706b6 0x1574105892292a7 0x1a9253dc32f14f6 0x29ea541c6b30946)) (q (w 0x15a45a18a490426 0x275c160831094f7 0xb841748b338aba 0x2d0c1978a7b05ce) (w 0x21ec27d42e182a6 0x1cf2174c7ed0b5a 0x15b417044fb87ba 0x29ee0bd875285c3)))) (q (q (q (w 0x1b3a5acc2e71491 0x2a5437a4b5b88c2 0x1af423086a2952b 0x81c4918b5896bb) (w 0xcbc2ae866313ae 0x12c44f589129247 0x1e4c3b144b18966 0x2d66127870093d7)) (q (w 0x1a0e52286830f25 0x199616480fb0cc9 0x63a5afc1010591 0x31c1644b618106) (w 0xc4c10f81ed0286 0x1184366421f8622 0xb86170870096c7 0x1d625b2c45b0ea5))) (q (q (w 0x8f435b4b6788b6 0x28ec3a84b698eba 0x6040c186cd0d6e 0x45424a4a3b82fa) (w 0x275c0b1822c96d7 0x2764173855d1246 0xb22491c32f1492 0x84454b899f02c2)) (q (w 0xd3c124824f151a 0x1d9a0b0c32f1246 0x1d72491c7630d06 0x143449187611476) (w 0x296c0c781510b5e 0x268c2a382550466 0x7b40b0892b065e 0x267c16480c7103e)))))) (q (q (q (q (q (w 0x8445468a97069e 0xcbc170824f0492 0x258c2d7481f9686 0x87c25884b312aa) (w 0x31c43f881f0306 0x2a5c4cf855b0592 0x93c54689a30422 0x584197834f0492)) (q (w 0x2cca0b0cb4305c2 0x58452489d905ce 0x27f20b0cb43065e 0x846440825713aa) (w 0xb84108856d02c1 0x15b40a98b43065e 0x1dac22d875482c3 0xd8c1ed88ce8423))) (q (q (w 0x1d9a10fc73d0ea6 0x5cc36742e196b6 0x5862b7816085cf 0x1b3a1a7c1af14c1) (w 0xcd424244b185be 0x584397455b862a 0x6545578226903f 0xc6419b83330586)) (q (w 0xa042fb41958192 0x156c0f58484844f 0x121628685b08587 0x1c043ad84b10f09) (w 0x89c00544b1903e 0x1d1c2c9875e8ab7 0x12c651584b08b27 0x1cf41ed83631159)))) (q (q (q (w 0x244f383970742 0x1d7e3ad856d160e 0x291a404c8090625 0x1e0c411879310ca) (w 0x1fec31286270936 0x2024432c31b0692 0x15b42c987010476 0x126c4f884929103)) (q (w 0x2204404831b0ff6 0x207c11d8b430ebe 0x504583475f8e02 0x22b63af88818ada) (w 0x157410b850d158d 0x19940f1819f034a 0x50c1408a8b037a 0xc7c09841438476))) (q (q (w 0x1c043c282cb0286 0x164c432856d0602 0x1c0411d856d0bf2 0x2d0c3af88ad15b2) (w 0x1d8c22d84b1103e 0x50e4ee83488263 0x1254204849b11e1 0x4c459f41bd8932)) (q (w 0x6560f681948263 0x6f41d0821f0eb5 0x3fc52d81951026 0x584046816701c2) (w 0x3fe0988b43099a 0xc6c1a4823314c1 0x8c20cac1ed062a 0x290c24d849500b2))))) (q (q (q (q (w 0x1cf40ca86290f7e 0x2c1c16181af15ca 0x7b418c82830e5e 0xe8410f419582c2) (w 0x13a210fc4cd037a 0x17ec33981ab09ba 0x15f42db85c305ba 0x19a433a87830f26)) (q (w 0x1cf20d5c4f30cce 0xf6c24d84950742 0x6aa258c4d509a2 0x12c10f80f301da) (w 0x1d6c10982b30962 0x116c39788130dee 0x2d0c0b080ff032a 0x15b458340ff8262))) (q (q (w 0x3fc4408b3e832b 0x126c4d686ce81ff 0x6ae07d80cb10e6 0x6ac16482cb11f9) (w 0x6bc397845b0502 0xcd42b68b070346 0xa044048a970636 0x1d6c2798b3f0357)) (q (w 0x4c45a181610016 0x4fc0ca413181fe 0x3fc098800b167e 0x55207fc7670ec6) (w 0x3ec16441318542 0x87e16e8adc81f7 0xd3a258c83106b9 0xec4285434f84a6)))) (q (q (q (w 0x137648483cb06ae 0xc5402f800913cd 0x169c55e44e99012 0x199642e8b0c8b27) (w 0x126c3fd82330b25 0xa8c4de46738636 0x16cc21185f48ebf 0x12e004804b083e)) (q (w 0xe361c4838d0225 0x8e429784050d71 0xc6c2d387fb0466 0x17c16183150a0e) (w 0xd742ad845b0936 0x126425a87010e5e 0x6540b084931176 0x13aa202c0ff1682))) (q (q (w 0xf1c11a821509ea 0x192433c82db0692 0x197c32d89290c56 0x108c24b844b07ae) (w 0xe5c204841f06c6 0x116c39e872f092a 0xe8418a831b0eb6 0x5842ad866f00be)) (q (w 0x65424a84050e02 0x19bc4f342159682 0x8542448b410ab6 0x8560a98195080a) (w 0x14b2161c34f0585 0x68c42e84f104a6 0x2c1d181ab0832 0x124c24a887b0586))))))))) (q (q (q (q (q (q (q (q (w 0x1ef422d83330ce6 0x27540b081530e5e 0x65407f82151682 0x21741e540ff8ada) (w 0x3fc5938b06832b 0x1542da40ff82a6 0x15b407f405580ba 0x3fe1fe83d080bb)) (q (w 0x2ada0d5c4130815 0xfcc26d421587fa 0xd3e09d8b568587 0x1016004814113cd) (w 0x262a205c39f0921 0xec44974413826e 0x13ae28a849786b6 0xc6227ac3ad12a9))) (q (q (w 0x50424a42c7858e 0x236424a455b873e 0x102c460465b8742 0x19ce07286ce8817) (w 0x9ba33cc3a10809 0xfe43dec3ed097e 0x207e16c86ce9013 0x21961ad84171181)) (q (w 0x59a440c0050749 0x76402348ad93d2 0x1c42023c52d072a 0x7b44dd41d99142) (w 0x23c62b288269177 0x1c1a491c3f31259 0x207c388492b90b2 0xf743e18904903f)))) (q (q (q (w 0x262e03e87008f87 0x56a4cfc2f70345 0xd5c4bb49bd8fb6 0x276616d85bc92ef) (w 0x2924eec9a90695 0x6a43e6414d829a 0x1adc0d486aa93cf 0x27f613f8a0e93e3)) (q (w 0xc4a4c9c12f1325 0x20ea4fec31513fa 0x94c5554a0f8f5a 0xc6c0f183169457) (w 0x4bc0958992862f 0x4be0be82fe8257 0xd1c119831b1425 0x1d740d487129327))) (q (q (w 0x1f6e3ed8afc9477 0x2a2e03882470efd 0x25724c9c9930695 0x25761978a331346) (w 0x1bac389880f0d55 0x268e2698752901f 0x201412b8a0d05dd 0x161c2374a0d865e)) (q (w 0x2a3632e844e8b0f 0x1142535ca6b0eb5 0xd8c2284aaf8fbe 0xa400f8394956f) (w 0x1c2450286ee803f 0x1bd4502870e957b 0x1b0450286c2958f 0x2b764ff8a0495b3))))) (q (q (q (q (w 0x1d6a572c35b159d 0x9c0df4b0d954a 0x56c4688392837f 0xcbc17888268727) (w 0x246452442f19492 0x57a178c2f103ce 0x1bc0af48d180e2 0x2cce12387b8964f)) (q (w 0x2d0e31186450789 0x14725abc07f07a1 0x199c34084d30756 0xfa405343ab87c2) (w 0x2dbe3df84d096db 0x57a5b8c0c502a9 0x2dce0378ac99592 0x1e525bac66709a9))) (q (q (w 0x18ba3cacafd07b6 0x7e2218c4310162 0x2d40288019038a 0x57c0ae821b0432) (w 0xd2414a85ef0b9a 0x56a00cc62b0696 0x146071810f0162 0x1a12058c35f089d)) (q (w 0x17a42f387830c46 0x716311892681c7 0xf6c26a86a10789 0x2c3c18d848483f3) (w 0x19ac31588230692 0xf6c11d84d50ce2 0x153c3098278890b 0x17a42e3899c8c27)))) (q (q (q (w 0x1dd611e87748d0b 0x29a493c0190d15 0x1252587c64d0bb2 0x2bb45384b77827a) (w 0x20a641483d294e3 0x2bb24e0c13f1381 0x2bb6140800b058a 0x68a160c2c10631)) (q (w 0x7b443a8b7990ee 0x25541d8852896f7 0x2df62c9850516ee 0x1ffa5bfc3af0799) (w 0x1f642274b819006 0x2e0e15285ac8fb3 0x59a5c2c2530e01 0x2445344b878056))) (q (q (w 0x2e260f781f3000a 0x7c4487800514d1 0xda61b4890894d3 0x2e2e2c585211481) (w 0x162c28281d70a59 0xbcc2c54b8d8a0a 0x7e00f8882971f 0x4b60968b710925)) (q (w 0x239a5b8c58502b5 0x220648489fb1102 0x24260f8805f0809 0x13862a284e11385) (w 0x2552495c9a91255 0x130443d49a98966 0x102408a88b69387 0x27ee1d88963092a)))))) (q (q (q (q (q (w 0xe5227ac4f5125d 0x143c46045898b12 0x2402f8a2c9723 0x28fe51f8700945b) (w 0x1ae247fc55711fd 0x28d40d14b9380e2 0x16b42c582a5146b 0x155c28885210a4a)) (q (w 0x298c3f489310e02 0x12cc26d83ff0806 0x24240f7440380d2 0x114449983c683df) (w 0x17a42f587dd0c92 0x231a484c97901ea 0x12444e88397022a 0x15645c1858a918f))) (q (q (w 0x162a499c5210346 0x1fb42d64a4f949e 0x2e563bf872e9707 0x68c3fb85a11719) (w 0xd742ab8b8c8fef 0x1fdc00588830346 0x1fde34b83cf0742 0x2e342d1882702a5)) (q (w 0x1fdc04c8a690346 0x36c2b385690aca 0xd743f684128fef 0x162c41c81528827) (w 0x2c09b84130a06 0x159c06d86970aca 0x2ad209bc7f70ab2 0x123c2224ab5811e)))) (q (q (q (w 0x2e0c1e882ab005a 0x238c04a835d0fda 0x1fdc2ac813714da 0x159c06d8ab50d2e) (w 0xaae3188930826f 0x2e340d1895902a5 0xd743f685110aae 0x111634b82ab0aca)) (q (w 0x168c247cb8d0345 0x4b40c947f78a22 0x2c0d18afb00ca 0x1a5c4d0865b0fee) (w 0x168424740658a22 0x34a032c51100ca 0x2e52069c489075e 0x34e06983cf00d2))) (q (q (w 0x107c46c83a10931 0x161408280d30016 0xa9c15282f30b5a 0x15642c582cb053a) (w 0x7c296823300ca 0x1bdc22283590a06 0x1a5c1558511026e 0x159c2b2856901b6)) (q (w 0x18a43df89a280cb 0x169c49940d38b4a 0x24c42ca412d8a22 0xfd40d18335026f) (w 0x1942b2812d07de 0xfd42888a40825b 0x155c2d642a78346 0xaae1fa885d098e))))) (q (q (q (q (w 0x4b6032812d054d 0x15941fa8b83160d 0x34a153c85d0aae 0x162c16582a70636) (w 0x4b4282885d0aae 0x34e03283f907aa 0x4da096c3930e35 0xccc2b2858b0a42)) (q (w 0x15641f783f5054a 0x20e45a8812c826f 0x19c42f78945022a 0x16143a983d509a6) (w 0x2e0c5c582f305ca 0x156437b81370556 0x1941fc83f501a6 0x117451186ce81a7))) (q (q (w 0xd1c31487bf09aa 0x22fc3a982cb0e5e 0xa9418d83f907aa 0x126c4b585ad149e) (w 0x54a069c06501a6 0x1fb4583412d8aca 0x16b209bc56507ea 0x22340a942a792d6)) (q (w 0xfbc58384131282 0x84c5348565054e 0x15a44b585a90a22 0x28d2155c13707ea) (w 0x16042d485110a4a 0x2644b58a4f054a 0xa941558700854b 0x27e209bc137054e)))) (q (q (q (w 0x4dc06942a5800a 0x1cf4032c56700ca 0x4de5c885a881a7 0x1252153c0e50fad) (w 0x56a155c5a7061a 0x1c9a03ac07501d6 0x39c22640eb95a6 0xff429542e588c2)) (q (w 0xe4e25084d085e7 0x56a1f7caab0e01 0x140429644138eee 0x123e0168394888b) (w 0x179c31189af0f71 0x243c45644a182be 0x92450944c783e2 0xdc2195c1e70656))) (q (q (w 0x1a43db43718052 0x14860f3824b1326 0x6fe11681bf0451 0x73c1c2842b03fd) (w 0x182c28e84d3014a 0xfa41d58b6d0f52 0x1a0430487bf0bae 0x73e11e821b0f16)) (q (w 0x134a0ffc0d10511 0xf6c26a422987d2 0x8a4505851c845b 0x1434158422987d2) (w 0xa8c4cf898e8757 0x28ca292c1e71466 0x1a5a2cac1a10ab2 0x16962d488ab076e))))))) (q (q (q (q (q (q (w 0x169e19988d50b55 0x19ea2ebca510ab9 0xe1c1b846098396 0x6cc222822f09de) (w 0x13c43c343718a02 0xe1e29585270466 0x6ee27781bb07a1 0x2862044c08907a1)) (q (w 0x3c4543452b9496 0x2c4a078c15d02be 0x13dc18845d38ba6 0x182e1998a9709ef) (w 0x107227bc4f70625 0x33e21b848b019e 0x18e2245c06902b9 0x1c3a33dc45508b2))) (q (q (w 0x11c234bc71510c6 0x153a238c6230d26 0x10a429a89370b1e 0x163e34786550896) (w 0x1c6e2b584e309dd 0x13643e484d70729 0x13c009864289af 0x2e42258353081a)) (q (w 0x199c2cb86450fc6 0x2762009c36309aa 0xd241a3823f0486 0xf8c1f385f4809f) (w 0xd4e2098346847f 0x103639182d50e31 0x124a209c7e10ded 0x14fc29e83130ac6)))) (q (q (q (w 0x83446546438aca 0x674288881c8eef 0x85e11d82168f0f 0x1af21b6c36d09dd) (w 0x234a3dbc6a305b2 0x136c4b188c114ea 0xcbc25985af0516 0x207612989c88fef)) (q (w 0x1052431c64309c1 0x10962278451084a 0x19c05680430321 0x10e25984bd0fda) (w 0x2409f866f0ffd 0x31e06389708323 0x44a446c7f10899 0x8c438048ad807e))) (q (q (w 0x8ae0d8822a917f 0x107c06580c50225 0xd5c022846d05f6 0x22cc3d748cb86b2) (w 0x295c28e48b385aa 0x236627985c891ab 0xad63dc82b50f99 0x44a499c2d3132d)) (q (w 0x3a455140a98152 0xdec2e981c69283 0xf1405384d309aa 0x19142ea87bf0436) (w 0x188c31386290f16 0xb2438541c787ba 0x242e19b890a8ba7 0xd2c16582d30ba5))))) (q (q (q (q (w 0x8e410c878b0c46 0x2040b281e3004e 0x1a418983110bf2 0x1d1c1ea836e804f) (w 0x8643d084d50e6e 0x188c314878b0f7e 0x14dc29d86908103 0x241c301821686df)) (q (w 0xf1e03e83c6842f 0x15ea2e9c06f1035 0x180e47b845b0a6e 0x1cde07a8aaf12f1) (w 0xe921b0c3610355 0x27d21d2c4b30982 0xf1a260c4c1066a 0x1d521e3cafd101a))) (q (q (w 0x1c6a406c88f14de 0x113a4b5c1b30a02 0x264e22e897181d2 0x1520b0c56902c1) (w 0xa8c5194055800a 0xf3c30c8a40933f 0x1bc5ae49a38ee2 0xbb423688ac935f)) (q (w 0x11bc16189a885db 0x25ba161c35d0966 0x10e44aa48ad8972 0xaaa43dc87b1182) (w 0x74c50d8a611272 0x4dc4aa8435149e 0x14b432085a90b5a 0x2a4a09bc50504a6)))) (q (q (q (w 0xf2424a42ab861a 0xdc40d9830d045e 0x6ce1298445103a 0x23aa1b8c09712a5) (w 0x1d7c14443c981c6 0x250c02f85f7088b 0x216c09e8b770cde 0x24e60d08a1c903b)) (q (w 0x20861ae88211499 0xf2616a845b0791 0x1cf406988ad08d9 0x27265a0809f160e) (w 0x6441d1805f1285 0xfd44e681ba93b3 0x253c27f849913b2 0xd420ddc4e30ae2))) (q (q (w 0xbc619782f10bae 0xfd646989390a29 0x175c2ae89350b55 0x17dc44881f089ff) (w 0x4f44a18007000a 0x4fc1134891800e 0x22ac3108318844f 0x124c24a855b00be)) (q (w 0x1e92469c1410966 0x1494189493593c2 0x12ea292c32f0cc6 0x10ac25484590996) (w 0xf6c52184d50a3e 0x10ae34586710c9a 0x147428688ff09e9 0x2c1c25984db07aa)))))) (q (q (q (q (q (w 0x4641b044bb9682 0x39c45e844f089a 0xe9c1cb86cf06ca 0x114c237846908e6) (w 0x179c21587530976 0xcdc1a486e30c46 0xc7c5a08b070636 0x19341de876502a6)) (q (w 0xc7e2b9868b0cbe 0x12cc2d784970585 0xf6c46a8a428587 0x28cc2ab82c30ea6) (w 0x2d045838763063e 0x255218fc68b0ce2 0x16bc2d6850f0aae 0xd861de8b41160e))) (q (q (w 0xf541ee8af90d71 0x141424d84d306cb 0x24bc1d685268857 0x2afc2ab85a312aa) (w 0x11a6282845314be 0xd84234836509a9 0x2d0458384cd0856 0xd862828671077a)) (q (w 0x11bc2b384031619 0x2c1c5a083d507fe 0xd942c384da86cb 0xc7c1b087530966) (w 0x2d0458381a30382 0xb0a18fc64d02ae 0x1d8a161c8b10aae 0x16b44b3849b1486)))) (q (q (q (w 0x14bc12f86b886c3 0x1d8c1ea83dd0a06 0x1fb42d08a4309a6 0x23a43b1425f8936) (w 0x97c2d7850d0a22 0xcd4161875306c2 0x19c40a98b41160e 0x114c5c743618d16)) (q (w 0x1d4c45784d10d9e 0xb0c24d87ed0a06 0xccc4ac85590b2a 0x2d045838361063e) (w 0x134218fc67102a6 0xd9624d836188b6 0x2c1c45885ad0ea6 0x21ec3b143ff9682))) (q (q (w 0x1344201c3db0936 0x2d04583845b09aa 0x10ae3b38671077a 0x12cc2d7887b09d5) (w 0x2c1c1ff842b0ea6 0x1d9c33883bd1682 0xab4572855e88d3 0x2d0419983bd160e)) (q (w 0x12c4a9446f82a6 0xf14079837b00c2 0x29c0528115016a 0x1ae4482807111a2) (w 0x10d426d83d5080e 0x26a445588c10832 0x2c1c25985a9092e 0x112a025c3bd1682))))) (q (q (q (q (w 0x1dc03d83bf0356 0x13441eb8b13121a 0x1d4c46e845b09aa 0x179c2ea846f0096) (w 0xd2437186230c4e 0x54c5a0831b066e 0x1d9c338865f0c9a 0x2b3a025c765063e)) (q (w 0x1d4c2af84b30982 0xffc234842b0342 0x2c1c18f87670096 0x19c41de81531682) (w 0x147c2798b1c8097 0x1de03e801880c3 0x172053caa51639 0x9642b7822f036e))) (q (q (w 0x29c03480710d72 0x1dc38080610ec6 0xd2c3b382d50e22 0x199c322804b0c56) (w 0x112a030c66b1046 0x13c41b184e70a72 0x9642b7852d0eb6 0xf6c1ee87630d72)) (q (w 0x1f8c33a806107aa 0x116c03b87010cce 0x1d943b382d50e22 0x186025862b0696) (w 0x1354268840307fd 0x2d04583845b00c2 0x1d9c1a4831b077a 0x532030c04b0c56)))) (q (q (q (w 0x1d8c1ef890500e2 0x5fc43d86b90dc6 0x1d4c25988b1030e 0x1d9c16f86cf00c2) (w 0x17bc1de8b41160e 0xd2418d834b0bb2 0x1d6a030c04b0c56 0x192455280a78ace)) (q (w 0x89a05ac9790bd6 0x14d448b414d8012 0x45437b82df1192 0xb1c08186cf16b6) (w 0xcbc397831b0202 0x15a43b381531682 0x2540b341038eca 0x7940fd80348357))) (q (q (w 0x16dc2dd85cf0c02 0x179c2ea815d0232 0x3b407386230c4e 0x8e45738349109a) (w 0xc0403480850d72 0x1b8c197872f0636 0xcd40d181c1066e 0x340a98b410666)) (q (w 0x274421a8b54806b 0xf4018836b06ba 0x14d446441e58f96 0x188c3f182e516b6) (w 0x79436782df068e 0x254c0d586f7006a 0xc6c08182c90616 0x15a43b3832f0e5e)))))))) (q (q (q (q (q (q (q (w 0x2c0da81ef0e02 0xcd40d18b07029a 0x54c5a083330eca 0x8e420386b8806b) (w 0x1bdc21a806109b6 0x12cc46984931352 0xe7c39e875302ce 0x19e402e8a7f058e)) (q (w 0xd40028141080a 0x1cbc19a856f03de 0x1c042b48767065e 0x2c1c5a08153029a) (w 0xd40f782c0806b 0x54c0a08b41066a 0x6ac4a9405d960e 0x113437b80e1027a))) (q (q (w 0x2d6c453853505ca 0x1b3c3b28153160e 0x1e0c02e800b00c3 0xd1c31186250fc6) (w 0x53401a82cb05d6 0xcbc397831b160e 0x2d0419983350346 0xd62b4876702a6)) (q (w 0x254a02ec28101f5 0xb24185830915da 0xbac02e800b0202 0x29fc11840fb835e) (w 0x17407d81ed0282 0xd40d78b0705d6 0x2d0419983350346 0x15bc535405d82a6)))) (q (q (q (w 0x38437b813d1006 0x1f8c225844d05ca 0x23241a385350c46 0x1743678b5b05be) (w 0xcbc397831b160e 0x15a43b381531682 0x248a01ac0350eca 0x136c39e80d312de)) (q (w 0xd8c053405d8966 0x1d9c2298a5f00ba 0x14ec1b7844d08a2 0x4345838af701d2) (w 0xb4c1a386230fc6 0xc6c3b280350e22 0x54c5a0832f0e5e 0x19bc516800a814f))) (q (q (w 0x4f4448885b16ee 0x40e07a886e81f7 0xb5418d88c90a6e 0x1cbc3b280350e22) (w 0x5360a98b41065e 0x126c259839b0ea5 0xcbc397831b160e 0x1bda0d7cb4102a6)) (q (w 0xccc583814d01f6 0xd438882d5035e 0x54c5a0832f0e5e 0x1cf453b8752829b) (w 0x200c03486b902ea 0x1914070816702e2 0xd1c29b862310de 0x29c367831b1192))))) (q (q (q (q (w 0x2ddc1cb813d029a 0x1c4416a81af160e 0xcbc3978765006a 0x1bda0a6c1531682) (w 0x23240a685370206 0x1cbc18d876705aa 0x1c440a98b41065e 0x25320a6c765006a)) (q (w 0x2c1c39e87ff06c6 0x24c41fb8a78835f 0x6bc456851500ce 0xaac35c87a30082) (w 0x1f8c1a48233048e 0xc6c33886670c56 0x68c197872f066e 0x53401a8333066a))) (q (q (w 0x2d040a980a70d9e 0x29e20d7c763160e 0x944020867900ce 0xf5435c873d12de) (w 0x13543d4822d0936 0x68c3b181af09a2 0x1b3c19b8333066a 0x2c1c5a08153014e)) (q (w 0x19e0a685670eb6 0x14a41de85a3026d 0x141412989c90b26 0xcd40d18b0700ce) (w 0x29c36781530666 0x104a033cb41029a 0x250c1b18115027a 0x7bc2b381910eb6)))) (q (q (q (w 0x1c4458389c9077a 0x2d0419a814d006a 0x29c367806702a6 0x3c457f8074826f) (w 0x1bdc1f28b130bea 0x179c3df80fb09aa 0x18a424d84a70952 0x8ec54e87fb0c46)) (q (w 0x19c38081370ec6 0x1cbc199831b160e 0x54c19b86e3065e 0x19e01a87111682) (w 0x1d611c806f13cd 0xef41b180710c8d 0xf5437b805d01ea 0x136c35c875b02ea))) (q (q (w 0x12cc23981870ace 0x2c1c0a680670ea6 0x1c440a98b41065e 0x17605386cf006a) (w 0xd438883631211 0x19e5838b410966 0x91c3b382d511b1 0xfcc3b185151262)) (q (w 0x19c39e89a107da 0x2c1c25984db07aa 0x2d04197872f066a 0x114c01a871102a6) (w 0x134a033c6b900ba 0x3c4589863907c6 0x188c31485e70f7e 0xb542328463068e)))))) (q (q (q (q (q (w 0x27241ee80b481e3 0x3d43dc82470ec6 0x19c3a980f10ece 0xcbc397831b0d72) (w 0x2d040a983370dc6 0x29c36780350e22 0x1414296406780ba 0x9041f0867a826f)) (q (w 0x4de1ea81370ec6 0x2c4c06982410ec5 0xb3409b84d3016a 0x179c3118667068e) (w 0x116407a89790f72 0x68c197872f0636 0xcdc3718333066a 0xd43888b4102a6))) (q (q (w 0x2b543a9805d08a6 0x68c128805d0ea6 0x54c5a08333066a 0x2d605386cf030e) (w 0x6cc3b180f51665 0xc6c58384e30966 0xcd40d1832f0e5e 0xd43888b410666)) (q (w 0x19c3ad86b902a6 0x159c3b3414d816a 0x5343a980f1035f 0x2d435c80670eb6) (w 0x1b8c197872f0636 0x1c445a08153066e 0x2b52033c05d006a 0x124a05ac05d0ace)))) (q (q (q (w 0x145415689311196 0x15c417d80d30b16 0x75418687cb016a 0xcbc583873d10ee) (w 0x2d0419983350346 0x114c05386cf006a 0x2c0205ac15300ba 0x1e8c20f89a7018a)) (q (w 0xab42ab82ab0926 0x10412881e10b16 0x68c58381d505f6 0xd45a08333066a) (w 0x17422980a70d9e 0x2d403886b902a6 0x17456a806700d2 0x24b44e784928083))) (q (q (w 0xfb41f9830d1156 0x1c439e89a110ee 0x12cc26d81870d72 0x19c03480410ea6) (w 0xccc19a81a3160e 0x114c05386cf1682 0x25ca020c15300ba 0x2c3a033c167142a)) (q (w 0x1d6c3b18aa5048e 0x1cbc583856716fa 0xccc19a81a3065e 0xcc39e81531682) (w 0x116c3b382fb0226 0x1d4c18c83dd0442 0x5d406280d10832 0x1cf43ff86b91382))))) (q (q (q (q (w 0x24c04c80870016 0x4f43d1806700d2 0x68c58380410dee 0xd45a08333066a) (w 0x17422980a70d9e 0x152c14d404182a6 0x57405285d1028e 0x159c2f385d50ece)) (q (w 0x1d6c31186250c4e 0x1f3442682b5056e 0x2b9c03780750692 0xf5435c86f70472) (w 0x12cc26d818701f6 0x1c440e086e30636 0x114c0208701006a 0x68c05386cf00ba))) (q (q (w 0xcbc3978333066a 0x2d043b28153066e 0x1745b28067960e 0x206409f831880eb) (w 0x2afc496408781be 0xd641ad84b50aae 0x1143f6881c814b 0xbec58081130326)) (q (w 0x1cf403e84a0816b 0xe9c45686f70c5a 0xc6c3f6835d01f6 0x115422c87010e22) (w 0x21c05a80e10ea6 0x1d43b381ef014a 0x114c397804100ce 0xd405386cf00ba)))) (q (q (q (w 0xcdc19983350346 0x2c1c5a08153065e 0xfc4247800a818b 0x255443981930742) (w 0x162c15680fb125e 0xd5c28488cb008a 0x29404380b5018a 0x1d43b382fb03de)) (q (w 0x114c020803500ce 0x68c05386cf00ba 0xcdc1978333066a 0xd65838b4102a6) (w 0x1062f48783114d 0xb7c48b88bd0a6a 0x4543b286cf16b6 0x2c1c0a9813d0dee))) (q (q (w 0x1141718b5e808b 0x13dc0db85690ece 0x50409f800b0342 0x2c1c0a980350626) (w 0x6d417582c880bb 0xbb43f640678202 0x16bc2ae80c10972 0x19c0d189d70f66)) (q (w 0x2c09983110202 0x19e1898141027e 0xc4c2b480450ecd 0x54c01a805d00ce) (w 0xd1a02ecb071682 0x28aa033c10f029e 0x81c0f8898f06e2 0xa04583831513ae))))))) (q (q (q (q (q (q (w 0x54c13d855d000a 0x11403acb41006a 0x21e2b4805d0ece 0xffa03ac56900e9) (w 0x1c042a38a470cda 0x82c3b18a130f26 0xd40a98b411152 0x1cf2052c50d0ece)) (q (w 0x12341af836313a6 0x15d42d684e70fda 0x2d0458385470a66 0x64a053c0350eca) (w 0x15dc27881e104ca 0x68c4c7803d014e 0x15bc162875b014a 0xc3c1a287830cee))) (q (q (w 0x15743b3897f00ea 0x2c1c04382cb0ad2 0xd40a9805d04f6 0xdc0c940a59682) (w 0xffc221843f0226 0x15a43b380a50cd2 0x9ec1a280350596 0x25fc043810100ba)) (q (w 0x2965a08b0702a6 0xf5435c80370159 0x135411980a100d2 0x17a4334834b02ba) (w 0x6dc38040a18c4a 0x1a40cd80311586 0xd1c0ae81fd0396 0xfc31585ef0696)))) (q (q (q (w 0x1fb4338835f01da 0x16b41ff844b116e 0x15f42a385350a96 0x2843c187dd0af6) (w 0x2c1c3b3855d041e 0x1401a87651682 0x1d4c05285690202 0x1d408a808704f6)) (q (w 0x2c1c0a9897f00ba 0x1a0a050c1571682 0x15bc3b1875b048e 0x1d9c35c88c11342) (w 0x14342a38621087e 0x22c41618187092e 0x2c1c05084b30b5e 0x17413d80351682))) (q (q (w 0x249a050c08702a6 0x91c380877300de 0x15bc3b1875b1426 0xf5430c88c11342) (w 0x136c31087670d72 0x22c4161818711da 0x2d0458384b30b5e 0xc3c0438345006a)) (q (w 0x114c02e815300ea 0x116c5a940878142 0x1bdc05080870ea6 0x1745838075027a) (w 0x504274407582a6 0x17414080750016 0x1cbc01a8153160e 0x91c3b1405d82c2))))) (q (q (q (q (w 0x11ac1a586b91342 0x11416a8623030e 0x23ac3b388c10bce 0x1c44161887f092e) (w 0x1bdc09f811500ba 0x54c2d78b07027a 0x1165a080350b5a 0x1d60a983f51681)) (q (w 0x297c1698067115d 0x199c03a89c90d9e 0x179c1de85df0c46 0x23ac46087670bd2) (w 0x21fc24b83c901ea 0x4fc08a805d0e22 0x4f437b81330dc6 0x16b40a985af160e))) (q (q (w 0x1143a98b41006a 0x17428c83f4808b 0x2c1c02284b902a6 0x21444140759682) (w 0x1c0403b804a810f 0x299203bc23304b2 0x1344229839509e2 0x17a42f386770cce)) (q (w 0xa43ad815d0e02 0x10c56580690106 0x1004043873d00ee 0xec03a876312ce) (w 0xd1402e8711006a 0x4fc0a0800b022a 0x126c0a9813d0dee 0x1d4c25a87ed0972)))) (q (q (q (w 0x2d042d08b070966 0x6541fa403b808a 0x1ae43e1873d06d6 0x2c08a805d0076) (w 0x4f437b813f0282 0x1fb425c849b02a6 0x12cc3a9848d096a 0xee5a08b07008a)) (q (w 0xdac04283f116fd 0x13fc2c4811280eb 0x114c2d58a5f007e 0x1d9c16a857880ef) (w 0x1cf41ed87630a06 0x941ca8b7f09e2 0x151c38880770042 0xd401d85ab0182))) (q (q (w 0x17a43c1894507aa 0x179c33384d108a6 0x2c3f6868702b6 0x45402e813f0282) (w 0x54c09e86f70266 0x11425987530936 0x64a010cb41160e 0x10ac119825f0086)) (q (w 0xdac014873d0096 0x17bc1ea86670042 0x1a1c0ad89450bce 0x12cc3a9803b0b56) (w 0x11424d84b90fda 0x4cc0a086f70016 0x2c1c08a813f027a 0x17401a81531682)))))) (q (q (q (q (q (w 0x2c1c4a98021868a 0x16aa01dc007000a 0x11618983f5110a 0x2140c9404b9106) (w 0x12f42598345012a 0xec0258b071682 0x8402e8153000e 0x2d043f684b9006a)) (q (w 0x7dc438403b960e 0x6a440d8ac30336 0x1d8c3ad80f50476 0x11b403285670dee) (w 0xb543678767142a 0x1c4416982d1059a 0xd4010834500ba 0x2c0578b410972))) (q (q (w 0xec58381530cf2 0x180c0d7404b8e02 0x6a430b87830eb6 0xd2c59286230c4a) (w 0x12cc3a9805d0e22 0x1c043b28b071682 0x1d8c28882f280cb 0x194119823b0086)) (q (w 0x3d441786b907e2 0xd1402e87110dee 0x12e401a80210a2e 0x2c1c0a986791682) (w 0x59a021c04b0e02 0x4dc3b3404b818e 0x134c1a5845b0466 0xc843df862309a2)))) (q (q (q (w 0x23dc437861b0c2e 0x2c44367406581ea 0x68c03282cb05a6 0x9cc061827d0212) (w 0x10c0648a990626 0x19e4005804b0dee 0x174388803502a6 0x1d4c3f6849b0042)) (q (w 0x2d0425e86e30966 0x64a021c03b160e 0x12cc1a2808b0132 0x12e5838b41097a) (w 0x73c36780a90d71 0x21340d48321042e 0x159c2c0823b0eb6 0xe442ae87630afe))) (q (q (w 0x81c3d980c304fa 0x31c0f189a503e2 0x1fb401a83150626 0x12f437184b30ea6) (w 0x12c38080691682 0x2c1c0a986790016 0x1c44010803b0086 0xd34189404380ba)) (q (w 0x10c0c8804b8f46 0xd402e80210076 0x1012032cb0702a6 0x12c032800b13b2) (w 0x2c1c25c803b0086 0x17401a81531682 0x344222403b8042 0x8401d84930626))))) (q (q (q (q (w 0xd40a98b41160e 0x7fc249402180ba 0x1fdc5b0403b8626 0x10fc17a8a2b0872) (w 0xbdc1a8898f0abe 0xc3c00581f10fe6 0x4fc09e81330282 0x209c10389d70076)) (q (w 0xfd201dc89b1226 0xaa427b8805092e 0x226c01d81a10546 0xd45a08b071226) (w 0x54c010872f00ba 0x2cd416580608077 0xfd428c8805141a 0x8439780350b1a))) (q (q (w 0x56c2f487dd0f06 0x50400584b90d0e 0x1bdc08a805d027e 0x2c1c01d8153027a) (w 0x268c44740439682 0xbc412b822104aa 0xd414584f70086 0x251424680210e5e)) (q (w 0x1bdc24d805d0d0e 0x12cc3a98153027a 0x4545838b410076 0x1ae447184fa8087) (w 0xa7419c8a4904ce 0x25141ea8043110a 0x123437b800b0d0e 0x45409f813d0282)))) (w 0x84397805d02a6 0xec25987530936 0x12e0d08b071682 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(9,282281462375986490430877818903),(12,15975173128199684218894),(13,103375185313602399072010312),(15,72846340893923491622494343),(16,1982529),(19,36225276441187821809082197955165151257),(21,96768768532615),(26,1982653),(28,62870636635062723996123271),(29,1982684),(32,1292599621293899801),(33,133052853747867),(34,5132048865245963036551076228841618),(35,4888635183947949998675866315522182),(37,16241827995),(39,14316114619604186660881),(40,86448526675474818955157523),(41,111611974123661),(42,126457729998987),(46,1982647),(49,39216363952735839507381492535377657994),(51,6491064347701306574378929165115414),(58,66800973885551148939747463),(64,3579566354517104433121957473875079373288497194),(67,1085481323139833991),(68,936862535235395729),(77,62871780463815627174445190),(79,139104932995265),(81,34456525915544701768908806),(88,188029843734550),(92,1022572930636017775532936134735),(96,134700644655253),(103,14832787611),(105,9335174030109896605774),(109,2040026),(110,1103480874954039442),(113,86749762600709384699387960),(117,9150512907648506642489),(127,1085481322938507406),(129,2398346976349900914719),(130,100066162573463),(146,27202970889757340920266758),(149,8965964399368870273158),(150,2039994),(151,74960522092585459421347997),(152,66497856869826268782346380),(161,2398346971951317467174),(169,1982650),(176,1581239),(202,1085484072322023622),(205,222104838832168),(213,932332544376094855),(221,23112760262132898806579421508615938644700915155098),(222,8080583716078418067478),(223,8486322025807343861928),(226,124528694463666546408955960),(227,6510893667017863606365527426080782),(236,12215058455),(237,1135039611141693582),(244,8892118868581690892434),(247,1089991518025253035),(250,1523827),(252,4169401058206027399182),(264,1117024664016519257),(266,1085487920612253835),(270,1734183115005848895502),(271,1441218405574451217),(273,68010084159090768726950032),(276,7464798320403150999799123879002129),(277,6494042137350382928007),(278,1585329197751664719),(287,1747449987371507729),(288,1842034374364004401),(290,15090877866301941284916),(293,842269349196734606),(309,8855504605810728960144),(310,1080969475564880016),(311,123709286916303),(314,11437499272096421175318),(325,1139516821147631786),(331,7626493056676983223126425174900808),(335,1085473625216540847),(338,8043712773423704948871),(339,2398324453952576544793),(341,8080525187430506422427),(343,1080969473349263407),(344,1139544861982597307),(368,16644243545),(371,12953313304),(372,626472622208528145703354466485),(375,106115288629401),(395,842270997188419627),(403,37478951172067865624117276),(405,106115422871725),(406,869297544366366874),(417,76169411027718040785748122),(423,986402128519151755),(425,2398346976348290105366),(426,216059672625224),(432,193522167455836),(434,193528878538849),(436,626467483646515412481471013068),(438,8560329705973458714759),(449,1139544312226996437),(451,72846488431799449416114232),(453,981898531710288010),(454,7416487435122425118868),(456,132506990485680),(457,1585335794821455960),(466,1139534415615582346),(469,1139544859096866925),(471,14832722075),(473,109413622153383),(480,213864339881990),(483,2914918868504595914774),(484,626464155263030174442951270426),(503,792726452680319022),(504,116562259992721),(506,76473487395751187111698614),(517,990912328639299723),(518,9150449853946866901047),(530,103375628089504462335557650),(534,931043344219167655751412285492),(536,28110329535413350150782982),(565,123709622419609),(568,124528251687765581851271193),(570,10552528522490501586975),(572,136354476007576),(574,1094478076094660755),(577,53332421107737),(578,5132053810958133362695615984181295),(581,157239759593498),(598,37480131907821365445066780),(600,76473708761179823500034248),(603,67708000345698095848423568),(607,9335147007962980720844),(611,55012545034116433196564632),(619,9335097460120473878664),(622,74962293182698311858643142),(624,1117026864315646130),(635,846779546229653676),(638,9298280541963484004524),(645,9150670557827942711496),(656,463042471580566870026025689110),(658,76473487395726996714938522),(661,842274847291981996),(676,13872496542212319518776),(685,990912328303599755),(686,9335169527061367193780),(688,100065758928919),(689,136355885326525),(706,100066162573335),(711,15054083459546891206708),(712,1523837),(713,9335137990317962666160),(717,4612231005115496538168),(719,981871590655615111),(722,76473561182723634733211855),(723,1139540460647653546),(729,213856219643910),(730,1035941727305842822),(732,216057524879400),(734,213308745809960),(735,34456525915544702910005266),(736,222652312666118),(737,224851335921670),(738,224853617901608),(739,3449143),(740,4169432579004432842800),(741,3514655),(742,3547439),(745,1771099121151404851217),(747,9335169527061367193785),(749,3318037),(751,3449113),(752,3514649),(753,3547417),(754,932341891634348167),(755,3383583),(758,2810177),(759,3547423),(760,3187015),(761,1139516821147631770),(762,213310893555784),(763,9334894772295564476554),(764,102815008776326),(767,3350823),(770,16624574910307145563291670),(771,3481903),(772,33853797224871843798065196),(773,9334894773945100517548),(774,3186995),(776,1819518576525467666),(777,307044495029234019142147137554),(778,3318087),(779,3383607),(780,15906513073),(782,3547447),(783,139104127131760),(784,136355885244595),(789,3547457),(790,222656742391880),(791,3099395317538511470598),(792,1121528814205788361),(793,222659225526348),(794,220457719136328),(795,9150620988537844391975),(796,224306009833544),(797,76171477306276165937881288),(798,1441187618846343197),(800,1139544862318362829),(801,1103515514066919578),(802,3383631),(804,3481935),(805,31132791689943105130586126),(808,3187027),(811,9150593972441799458873),(812,119861331747017),(813,990912328505090187),(814,3514711),(817,1139516821147566234),(818,8892285520461950222505),(825,83566574952471),(831,238048629981232),(834,1292563883072208927),(835,12214067223),(840,544999332089618457),(842,4464634536726975152184),(843,931005871429744064899861381174),(846,4464512927989479342120),(847,1288079524898267165),(848,2892111),(852,1139543762806513837),(876,1085481323140030609),(882,8855419025868775497821),(883,9150404801458388541468),(894,6715398548333900587023),(895,14832836817),(897,436893149017923609),(909,127558852591782),(912,1080990361922953287),(922,8154325639884241059904),(923,369333656042594318),(933,96768433111086),(934,12470512453668838203399),(943,139102986346675),(951,113813010628689),(952,113813011112078),(954,11142342353119804121105),(955,15906611389),(956,9150621011627119288416),(957,869293696008708268),(958,157784281153584),(959,2398328957551734079502),(960,103366643826715),(961,3449209),(962,36574175471422335386845231),(963,9335169526511208628397),(964,1292599621294161976),(965,3383599),(966,3088671),(967,3579064711049407315990),(968,4464634536726706651192),(969,13872496542763753201752),(970,34155733468823774910734358),(971,3088695),(972,36574175471422335722389542),(973,8855473062466563088465),(974,8855148803293056737310),(975,977397681265098894),(976,11142297321521979711530),(978,1441214007528063023),(979,114363101405199),(980,1585329197751664657),(981,193522167455824),(982,1094477525801844870),(983,11437526296992653131814),(984,1288059732078305294),(985,139104596893867),(986,220455571390504),(987,9150269686871960772624),(988,2398346971950243561486),(989,842267148361449518),(990,9335147007962980688079),(991,3514721),(992,2892097),(994,162183602864200),(995,3099395317540793450536),(996,139103322218696),(997,1139531116141191322),(999,113810124980367),(1000,1085491219147604166),(1001,1445722008624758840),(1002,2629943),(1003,2398324453952576495638),(1004,170979964272662),(1005,23878351220449002249248790),(1006,3449175),(1007,2810143),(1008,396355253806817306),(1009,3383639),(1010,3088727),(1011,2547999),(1012,132506252378321),(1013,819742004003135622),(1014,139103053766856),(1015,1117015865104736310),(1016,188572754444368),(1018,932341891634380959),(1020,869297544769192109),(1021,3579082729848245289008),(1022,986391133402873998),(1023,986403780940742794),(1024,842269348257251467),(1025,932341340804694166),(1027,986402131471908998),(1028,1139544311488717007),(1029,986375739971551366),(1030,1080987069696835665),(1031,594266230811594686652995780634),(1032,396355252196155406),(1033,1786042),(1034,990912328639307915),(1035,138548934615101),(1037,1771099121151404851214),(1039,100065759666233),(1040,8892344074404670046384),(1041,3481969),(1042,1116994424628682904),(1043,8929070911221921120426),(1044,981898531508961418),(1045,8043712770123626700938),(1046,8707908161061572706400),(1047,2398328957001978265617),(1048,76473708761179823231574216),(1049,7084382987553988771984),(1050,8486484158686758821927),(1051,103366642786347),(1052,102816753819802),(1053,842270998531358858),(1054,869297544030929050),(1055,1918659564040838266886),(1056,13872496542762679066649),(1057,102816283836477),(1058,113810124955694),(1059,9150593954294085918775),(1060,105561236906039),(1061,136352327213111),(1063,1085495067505336495),(1064,936862532081139847),(1065,544992733207773209),(1066,11806758478171301486648),(1067,15200959387733858983992),(1068,1116998270905163831),(1069,990912328639144095),(1070,132505379938511),(1071,13872496542762075086873),(1072,1441218405574565936),(1073,74962366920130611339739290),(1074,1094495670428672206),(1075,7084261359569871495198),(1076,1139531116342493384),(1077,109411541598346),(1078,1445686270402904086),(1079,2398346976349900914710),(1082,842269349196808334),(1084,788221204657979531),(1086,96768432914478),(1088,8486484177936132464844),(1089,1085481323139809415),(1091,4169319985712931749905),(1092,87421443301514),(1093,1085497268072218825),(1094,436897547870142486),(1095,1080977169931051089),(1097,87420772081742),(1098,186372858675272),(1099,1085491220020134095),(1100,986399381686542483),(1101,1139544860908855483),(1102,126447528566823),(1103,102816283836459),(1104,10200997911),(1105,1135044011469701289),(1106,9335147000265996673211),(1107,1693419988129873945),(1109,1139544862251253964),(1111,193520556802073),(1112,1139544861244612796),(1113,4464404830053416173606),(1114,4316799350066922192914),(1115,396361849265930262),(1116,3579078226247946592285),(1117,69520134529876093897367686),(1119,93469629595694),(1120,990912328639299788),(1121,2066283061724846407694),(1122,1441220604597829661),(1123,5131994389537595341754876398133262),(1124,4464634531777360658488),(1126,986391685037965471),(1127,436897547735842838),(1128,1288072926217814033),(1131,1288061931101593622),(1133,1292563883072307222),(1135,8301854575722788700294),(1136,68008792684322734300315782),(1137,114363102478471),(1138,1085491219147604103),(1139,1035947225267167434),(1141,157233854013466),(1143,37481017459623294560436276),(1144,9187325328253854843050),(1145,34457706651298202730954770),(1146,986403780672577675),(1147,1396146674501828639),(1148,12322888965331215573009),(1149,207262304403512),(1150,4464580488581832212536),(1152,1139544312227045589),(1153,1139544861982859464),(1155,11806425149669825175577),(1157,1139513522008613021),(1158,1842129479837917198),(1159,95669055742095),(1160,72846488431799447537066040),(1161,1139540462862344379),(1162,120960977158227),(1164,136902151184556),(1165,1040445877024710791),(1166,1139544860908806301),(1167,1540284404378034201),(1168,792729753094414482),(1170,10552528522481978761247),(1172,103674724075314193145274424),(1173,1116998272919207993),(1177,2398324455051618361358),(1178,34154552733074675485499430),(1179,103375628089504463544025158),(1180,9335142475223409205418),(1181,116008611299462),(1182,9335156004714324574362),(1183,986391685037965469),(1184,4169256924874063339545),(1186,3579082725447916797974),(1187,842274846687944858),(1188,1094495670428213395),(1189,1842000838185549863),(1192,97318457401499),(1195,37481017459623292949594152),(1197,7674638247921580048399),(1198,626472622282310604104041676952),(1199,132506721845329),(1200,1288059732078313497),(1201,130306826453197),(1202,986402131404865678),(1203,1139544862318100653),(1204,869297544769175725),(1205,1085494517078286505),(1206,113809252556943),(1208,1540279455770402841),(1210,4169450602750334599185),(1211,1008927827197239452),(1212,157233854013454),(1213,990912328639078547),(1214,1094495119531794579),(1215,1139543761330069661),(1216,136354476007629),(1217,851282596369686674),(1218,1094477525197996179),(1219,120406858768467),(1220,932341891634348177),(1221,95662813470735),(1222,1139543212782157992),(1223,76473708765688919074701484),(1224,74960522106096258035064984),(1225,1540284403572727833),(1226,7121262955002826727478),(1227,2066283061724846432270),(1228,132504104632497),(1229,8892375600151817486536),(1230,1396146674501730335),(1231,9335133468573843218604),(1232,9335137992516986142927),(1234,97318457401482),(1237,102266796220470),(1238,4464548965583463874585),(1239,74959009274872694298632207),(1240,986403780672577695),(1241,102816485294234),(1242,792729753027223687),(1243,932356186829086859),(1244,119861331779730),(1245,8486322025257252274310),(1246,2066283055127776673814),(1247,936862535235526815),(1249,9335169527061703041229),(1250,1094478076094881962),(1251,9298086833846011830353),(1253,599219805427547978290001461420),(1258,9335169526511208620205),(1259,130304208887976),(1261,67707557569739948162424879),(1262,11807033199947460124720),(1263,1085473625619234989),(1265,11437787536558037327910),(1266,1139531115805270173),(1268,100065759912075),(1269,13873032473868390686808),(1270,133055739748498),(1271,8486511180284925698087),(1272,8486322008206566809616),(1273,9335146996416699236506),(1275,130306759286922),(1277,71636972365960235045871638),(1278,8965964399368870363290),(1279,927828394320977935),(1280,1540279456575709215),(1281,1585335794821431325),(1282,252231819058208782),(1283,12322934001327489499150),(1284,100954161410918088182415374),(1287,8965959888621007880326),(1288,6936818041062713081990),(1289,846779546095444138),(1291,1094480267869478976),(1295,9003105606939358675099),(1296,788217356300238983),(1298,102815948431406),(1299,1085495068646342832),(1300,986391685037899935),(1301,1085463728806281351),(1303,1139547611231781052),(1304,927841585709244470),(1305,1139544862250991788),(1307,1892466),(1308,1990883),(1309,8855473083357954695207),(1310,788223404620783751),(1311,132503232192558),(1314,13577348635934797389872),(1316,1139516821147680944),(1318,1085491220020134100),(1321,990912328639144093),(1322,1139544860908757149),(1324,1116992773347287094),(1325,136354475475033),(1326,10201342041),(1329,8892344068353730928655),(1331,69521278340611848713355398),(1332,1035941725427040427),(1333,15436726343),(1334,1085481323139948679),(1335,8265069165717538734161),(1336,7637740269920173834383),(1337,136354877808745),(1338,8892272009660182266008),(1341,12953313376),(1342,1139543211641364653),(1344,1139540463198101692),(1345,8043483056850581823504),(1346,13872496542763753201720),(1347,1841989291971141638),(1348,136354274680984),(1349,34155069282441684479819793),(1350,235851150311446),(1351,8855148803289835233310),(1352,73146727512274246242238635),(1353,8080516174183870578843),(1354,1035941174596657182),(1355,1139513522210095258),(1357,8486430115490425069607),(1358,1441214007528095791),(1359,9335137998563024797872),(1360,126456051392551),(1361,34154552728568326877552662),(1363,6235377841068801687596),(1364,93469830922286),(1365,792729753027199111),(1366,810745251451207825),(1368,1094495670428459155),(1369,1085484072322023559),(1371,1540287702913114134),(1372,96768768655375),(1373,1035951624051876045),(1374,62266395036607858610683918),(1376,1139547611231649980),(1377,1823983689688825871),(1378,1139544311153205436),(1379,69519949954308827798454286),(1380,1771099123350428106766),(1382,1013430876397731993),(1384,2064602),(1385,9150512902143969075257),(1386,16643792985),(1387,11806461178466844139537),(1388,55011954648170852708974606),(1389,100063678832697),(1390,510079054068365976158249279519),(1391,1441187618577784849),(1392,2066283061724846440470),(1393,252231819058208794),(1396,842268248410013742),(1397,1860035030119014431),(1399,1288115261442285599),(1400,106114953125934),(1401,12987624852547017867281),(1402,157242376839182),(1403,292766964819312665),(1406,1288072927291629590),(1409,9335137985368885264541),(1410,35365286342613526883942406),(1411,1982682),(1412,9150404794861318774800),(1413,96723215973965195295293487),(1417,1837521980522823709),(1418,1292601816894603293),(1419,4316911943906366947368),(1420,2039922),(1421,79169199677487),(1423,1445686270402805791),(1424,14314966168712985772061),(1425,9334894772295430373530),(1427,1288055334031769617),(1428,9798991883),(1429,34456636623030741790441478),(1430,13872496536165609381943),(1431,1094478076094881946),(1432,93698687838172068329078806),(1435,1080963428250927248),(1436,9335147007960497430700),(1437,9335137974922652352681),(1438,1139543209829400749),(1439,1523895),(1440,2064626),(1441,1445699466153213966),(1442,2064570),(1443,139104597409885),(1444,1139543209493766261),(1445,1990776),(1446,8486430081957669707854),(1447,111225640025575111036100625),(1451,936862535235281035),(1452,106114751733806),(1453,10201538649),(1457,1035911485299933273),(1458,15033376857),(1459,1135030259722166361),(1460,8855473062466562695215),(1461,120960977551387),(1463,235851754471512),(1464,10552357352165664350234),(1465,1771099123350428106769),(1466,226505905602640),(1467,990912328102273183),(1468,810744151738237070),(1469,6899893027717902352523),(1472,66196437044629261627080842),(1474,132503030800430),(1475,6494042131302062342279),(1476,1035941726232346795),(1481,79170139054095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11414f809f0375 0xc4c41c827d1492 0x1cbc02e80350096 0x1fb425c81530042) (w 0x2d04583803b096a 0x275c4cc8664808b 0x16044b4404b87ea 0x18c429281f1134a)) (q (w 0xe8c02582b10aba 0xc4c14480091132 0xec25a87ed0972 0x1744138b41160e) (w 0x843978035008a 0x1d439e404b82a6 0x175c17c83db031e 0x1fe410389450ec6))) (q (q (w 0x2c02186870d52 0x4f40a0830f0dee 0x209c0258115027e 0x12cc25e8753008a) (w 0xec24d87ed096a 0x2c1c02e80210e5e 0x8601a81531682 0x1ca201acb5b0899)) (q (w 0x49201dc6f106a6 0xc14026800f0292 0x57c0288111021e 0x18ac2f785e3068e) (w 0x39c45b844d0cbe 0x1165ab809a8087 0x2232025c49b09a1 0x8202ec75316ca)))) (q (q (q (w 0x159401040618ada 0x154c20b84e080cb 0x204c5a280758042 0x2162048aea80ef) (w 0x34a045c337127d 0xd6c25f409b813e 0x29640a840a8143 0x14aa053c56911e1)) (q (w 0x1402240a98342 0x2be09c8b7a808b 0x27ea013c8cd004d 0x1cc0e340b58772) (w 0x23604680ae8187 0x1bc11c877d02b9 0x31616a8b4a815f 0x31e2f38623068e))) (q (q (w 0x1b8c388832511d6 0x184010872f0ed2 0x2b445a28133022a 0x13e43ca83668193) (w 0x2fc15f84e5035a 0x19f432985f1082a 0x18b431a85f50bfe 0x134425484271626)) (q (w 0x2c5c2bd40d386f2 0x6243a940e7889a 0x138207dc45b01e3 0x102445381018a8e) (w 0x1d9c01080350d9e 0x151c07d857a8213 0x3ec50041378ece 0x42409b84e10812))))) (q (q (q (q (w 0x4de3b380f50042 0x3c207dc0fb0ecd 0xb6436780fb1406 0x1b8c0328767026e) (w 0x1e0c3ee86670ed2 0x45447585e90bce 0x2d140648ad10266 0x15ec00a8b048193)) (q (w 0x3c6026899d11ee 0x179c092804d12f1 0xd1c43786230176 0xc5c56440fb81ea) (w 0x17c4b241378f72 0x1f439e83191076 0x2b445a2813700d2 0x18438880f50192))) (q (q (w 0x13f43b341378426 0x6a41a3875b05aa 0x1f42f3821d0c46 0x80c10a873d15fa) (w 0xc6441d831b03c6 0x3245688b450626 0x84c030871101ea 0x4dc11d87630466)) (q (w 0x102424c41378e5e 0x51e2f487dd089a 0x116c3a9818916b5 0x1d6c0a385670ece) (w 0x3d40af821d0352 0x1f44b2873c828f 0x78c02b805f028e 0x2d1409b83191076)))) (q (q (q (w 0x18438880c915a2 0x15ac3ad40578426 0x8410e81a9026f 0x3d402b86b900de) (w 0x2d1444f80610e22 0x15e03087110192 0x31e01080c702bd 0x188c05185e711d5)) (q (w 0x1b8c16a88c510de 0xa342b283310ece 0x3d418080210a62 0x31407d41478636) (w 0x2b4423f83010042 0x3d418d80c700da 0x18438880c90626 0x228c3b140c5968a))) (q (q (w 0xb5411982470ece 0x179c31183470692 0x68c0a280c511d6 0x1b403581470686) (w 0xc64101872f018e 0x2d1406483130636 0x1da4030871101ea 0x3162b5802080d7)) (q (w 0x2aaa063c6430a89 0x106c005808304a2 0x7b45688021018e 0x2c52041cb450632) (w 0x4643b388eb05aa 0xcc40a385650dc6 0x2c00680830346 0x31426f80c70836)))))) (q (q (q (q (q (w 0x84397806b0d72 0xc4c101876915a2 0x1c44064831903da 0x15c3808b4500c2) (w 0x20e3bd89b480d7 0x3ee1b180710e6d 0x1ae20a2c0971555 0x51439e80fb0106)) (q (w 0x31c204841b0016 0x2b4401084df0eb6 0xca43bd81a303da 0x32418c83130406) (w 0x1c045a280610e22 0x842b5806b00ae 0x1ae34a875280af 0x2c041c0fd1441))) (q (q (w 0x2d14568813d03da 0xd1c2f680348193 0x1b3c397876701d2 0x158c270414790b2) (w 0x2d14466802110b6 0x19456880570dee 0x5ec06481468293 0x4f418c87111076)) (q (w 0x15c37b88cd0636 0x10240328061168a 0x2b4401081490836 0x7b40ba84c6829b) (w 0x23341018061029a 0x15c37b813d0632 0x6f20a6cb4515a2 0x243c02f816701c2)))) (q (q (q (w 0xc6446682031076 0x2b4402b86f7027a 0x1943b3845b168a 0x2e1a0a6c14d0ea6) (w 0x51c04983290ef6 0x5340f680c90016 0x1940a484090836 0x233418c831b0406)) (q (w 0x1c4402b86f7027a 0x1840108b4515a2 0x1134074871080af 0x18401084e10812) (w 0x151c3f1876708c2 0x1cbc1a388c90c46 0xc6c367876708c2 0xc4c19780611256))) (q (q (w 0x326010856500ae 0xa4c21980b30c25 0xb6442f810f0576 0x18742f1846101d2) (w 0x51e3f186930cbe 0x1cf41b181370041 0x51c227835f1056 0x14c42b2876708c2)) (q (w 0x4e418080570b32 0x4f438880e90042 0x32606486cf00c2 0x1f8c3c185650211) (w 0xb4c1a386230c4a 0xa2c188872f0636 0x1c4407480570042 0x1d4a0a4c6cf00c2))))) (q (q (q (q (w 0x2b5c45786b902f2 0x1a6c34c862b0f7e 0x292408484810e5e 0x209416c8147006a) (w 0x7c41038a2f0ece 0x14c40a4830d134a 0xc0402b85990042 0x1c4407480c90e02)) (q (w 0xd609c86cf00c2 0xcc3a287e90159 0x19c45787630d66 0x1efc4838ad70222) (w 0x1a6c34c862b0bc6 0x13842a385530af6 0x11343978409004e 0x118416c81471492))) (q (q (w 0x81c5178767104a 0xc344d281f1040a 0xc042cc80210a62 0x1c4407480c90e02) (w 0x1b7c09c86cf00c2 0x9e01a80571216 0xaf40d4856b0e8d 0xb4c1a386230c2e)) (q (w 0xa2c188872f0636 0x15c0108035004e 0x1c4407480c90e02 0x131a013c6cf00c2) (w 0x9c2fb831903d6 0x9e064805700c2 0x233418c8335098d 0x1840648027027a)))) (q (q (q (w 0x15ac31b402780ae 0x1d4201ac45b0067 0x6a401a80ad8ad6 0x185c3f182bd089a) (w 0x6f2064c3470c46 0x11fc399873508b6 0x8e401a81428213 0x3244238b09037a)) (q (w 0xd43f7844c806b 0x42458586230fc6 0x5d40b884090aca 0x59c4d8849501c2) (w 0x1c042fb890f00be 0x9c2cc80610042 0x233419783350636 0x4f418c81e300ae))) (q (q (w 0x3e420d8b80806b 0xd40f680830016 0x9c010813d0632 0xf54296888e806b) (w 0x1efc59687ab09e2 0xd1c31286290f06 0x1cbc110875305aa 0x59c401831b02ea)) (q (w 0x184388831302e6 0x5c401085650ece 0x33c2d640c9804e 0x1a542a380f989c2) (w 0x15c01086e30946 0x1d9c030871105aa 0x15c07c80208293 0x12a41f38aa681f3))))))) (q (q (q (q (q (q (w 0x68c1918321094e 0x155446486950f22 0x1b7c35980f90a8e 0x1cbc22d82d50292) (w 0xc340ba81730ea6 0x9c48581710192 0x15943b380610e22 0xd4010805703ce)) (q (w 0x32601381ed1112 0xcd4199809316f1 0x15c18c83110bf2 0x13c44af876281f3) (w 0x1efc596822d09aa 0xd1c31286290f06 0x3e20a6c2d508b6 0x30c44940c98192))) (q (q (w 0x1acc11c8ad70102 0x242c22d81490dbe 0x184388810d00ae 0xc4c2fc81710e02) (w 0xd43b380270192 0x2040ba87528103 0x15c0108a2f004e 0x2040b9872e8103)) (q (w 0x32401384f7040e 0x5343a9408183c6 0x1400488e10e7a 0x7c44878a690e5e) (w 0xc6c19a830d065e 0x15ac2b287670102 0x18438880570042 0x22740a140818192)))) (q (q (q (w 0xc6c197872f0ad6 0x84119820109ee 0x1c04030871100ae 0x182a061c1e30192) (w 0x20207cc0570342 0x27dc2d440818186 0x1cf42a3849b079e 0x5341ea88c909a2)) (q (w 0x5d43a987ab08b6 0x40446440c385aa 0x30a080c4531372 0x2c2c31487bf02c6) (w 0x1c4401085650ece 0xa2c397870100c2 0xc4418d803500ae 0x20418c813902e2))) (q (q (w 0x82061c0270192 0x1382080c7670202 0x44c06f80c10876 0x9a416a803d0202) (w 0x159406187671066 0xc6c19a80fd02e2 0xc4409a85f90e5e 0x3e404083190516)) (q (w 0x9c01a87110192 0x15c03080211216 0x16b40258752804f 0x151c01ac8131162) (w 0x44c229804b8af6 0x5a407e800701be 0x3060b483408103 0x18a43c187bf0102))))) (q (q (q (q (w 0x8cc0eb834b0c4a 0x2060ce8767068a 0x3060ce83450181 0x12a061c0930455) (w 0x189431487830f7e 0x1ae4061870115ae 0x3040ba817116ca 0x15c0ce81f30102)) (q (w 0x1d9c16a8077000a 0x187a025c0610e22 0x26043df80630f52 0x37c56b81130c52) (w 0x5a43a98b650d72 0x1c002817502e2 0x18e109876701fa 0x1d4c2a38b4709a1))) (q (q (w 0x1efc0ba84530af6 0x189431481130f06 0xcfc106834701be 0x1e643b140818636) (w 0x1cf43ad89d506c6 0xc44df81a50372 0x44c23b838d071e 0x5a40ba80df16ca)) (q (w 0x1d9c07e80070126 0x9b45a4857a8183 0x30e089817108a6 0x1e0c061816901bd) (w 0x18c119834b0c4a 0x68c04080c10e02 0xd1402b804b05fa 0xb5403b80fd000e)))) (q (q (q (w 0x18401387110ece 0x1d4c3d487628097 0x15ec2a389030c82 0x18943c188130fda) (w 0x2d92031c6290f7e 0x7a43b1408182ea 0x2b5c1a58701048e 0x68c1ae851300c6)) (q (w 0xfc01b803d0d72 0x1dc003804b0046 0x204030871105aa 0xde02b80270ece) (w 0xc6c35c8063068d 0x842aa85b102e2 0x1cf201ec8130fda 0x1e14242875b1236))) (q (q (w 0x5c413889208097 0x5d43a9804b0e02 0xf41db83b1092a 0x1fb41ae86410ec6) (w 0xb5400383451026 0x15540cf80610e22 0x6840f980570042 0xd8c09b403d800a)) (q (w 0x8404089290896 0xc8c1b186088097 0xd1c1a5844b0afa 0x19a431587e30f06) (w 0xd4031c6710cce 0x2794371804b0eee 0x1464536873d0746 0x20400288130a2a)))))) (q (q (q (q (q (w 0x842aa828d0342 0x134201ac37506ae 0x12cc371875300c6 0x16a439e833d0936) (w 0x204c28c8a6d0b56 0xdd40108555051a 0x91c0b886ac8097 0x19c4315834b0c7a)) (q (w 0xe8c4f286e3045a 0x1c02031c8130e7a 0xd2c3d282330fea 0x30e31686108183) (w 0x135405b842f0752 0x1ebc15e857b09a2 0x18a430b87830f7e 0x69406086230c4a))) (q (q (w 0x18c04a836b0062 0x12c3b181750ea6 0xd5c1ba803f006a 0x7cc2708409007a) (w 0x20401b81a10aaa 0x843b3807705aa 0x9c030871100ae 0x842b280fd000a)) (q (w 0x183c56f87b48063 0xc7434d82790c56 0x229c46483210646 0x2fc09485470dc6) (w 0x102415d849309c2 0x5e422686170d72 0x14c42598929038a 0x3a440980570042)))) (q (q (q (w 0x18438886cf05a6 0x9c03282e10ece 0x4a437140358062 0x18ac2f1849300ce) (w 0x1a5434d84090936 0x3a440988a70d22 0xc0c15d403785a6 0x51c315861d068e)) (q (w 0x1384204844d0cbe 0xd43a980370a8e 0xb4c032876705c2 0x14c401886cf01d2) (w 0x1c4402b85990042 0x1f1a018c061004e 0xa441d4842f06fa 0x13442bd857d0386))) (q (q (w 0x199c34982bd0576 0x113432f87e30c3a 0x7f422d84cd00ba 0x2c1e085bc806b) (w 0x90c0b886b8806f 0xc840b486e2807b 0xd1c01a834a807f 0xb54226865f0c56)) (q (w 0x10bc477403588b6 0x134426a83770752 0x1e0c3df844b0af6 0x188c31286290fc6) (w 0xf401b404b88b6 0x12c1a3834b03fa 0x170a01bc0210a62 0xddc1d486391652))))) (q (q (q (q (w 0x1efc22584d109aa 0x188c314854d0fc6 0xdc01f83471192 0x3a407780f70d9e) (w 0x84204841b006a 0x116c16a88130b32 0x2944058492806f 0x151c34a849b007b)) (q (w 0x8422d803709c2 0xb54018881300ae 0x18401387110ece 0x15c259803c806f) (w 0x24a4226403d9026 0x1b3c17080e9007f 0x12cc01e840902ea 0x1d9c16a80370ea6))) (q (q (w 0x204c030871100ae 0x842b28031004e 0xdf405980c28063 0x15f408782bb085e) (w 0x1943b382d90d22 0x1a4c26884d50752 0x1f8c2f1861d0cce 0x1c44074891f0cbe)) (q (w 0x23ca01bc45d00c2 0xaec4c9837b0166 0x18743f18111021e 0x109c34d86930bc6) (w 0x1e4434a857b0752 0x1d9c27082d90a8e 0x204c23f80210a62 0x1174030871101d2)))) (q (q (q (w 0xdc2b2803d8812 0xb9c01380378042 0x1cbc53d80310e5e 0x13cc42940278062) (w 0x287a025c1a90063 0xcbc189889b1472 0x19e22d869480c7 0x2063b380778ea6)) (q (w 0x113c2f788eb1529 0x118445381470d36 0x14c438887670d9e 0x11ea05bc5850042) (w 0x9bc28a84db06ae 0x2624095818f144e 0x74c0ef80b7028a 0x93c52482cb05de))) (q (q (w 0x244c10389d709ee 0xc04013859900c2 0xcbc18981150516 0x154c2a885550a8e) (w 0x8402b80630ad6 0x11840a380b0816f 0x1c443b386cf0796 0x14c44c4818f09b2)) (q (w 0x2c62c285990042 0x2740c784b30b3d 0x1ac3b3409d82a2 0x2c404e818b14b6) (w 0xb2c17781d3045e 0x13dc0d1824f1492 0x16c180802700c2 0x15442aa85470516)))))))) (q (q (q (q (q (q (q (w 0x54424d802100c6 0xcbc18980b7075e 0x3d44de405b80ae 0x19c37d87150c6e) (w 0xb2c38081890ea6 0x6743fc81e705fe 0x15ac05b849b00b6 0x18c2a385550aa2)) (q (w 0xcbc1458313022a 0x15c01380610042 0x139403781ac80b7 0x17f415f85770d72) (w 0x17040518547030a 0xb3c16b84e10d9e 0x3c4204803d002e 0x28042278119022e))) (q (q (w 0x1e0c475897911ae 0x19a42f7861d0fc6 0x116c26886710cce 0x1d4c37180650ece) (w 0x14c424d84b3097a 0x3d440980570042 0x16c38880270dee 0x11d4409403d80c2)) (q (w 0x7343a680d280d7 0x129c11f86510af6 0x280422784d109aa 0x171c3ee86670aee) (w 0x1ac2f485e70f06 0x6140be86b90dc6 0x204c23f80210a62 0xda04ec45b01ea)))) (q (q (q (w 0x16cc11f403780b6 0x134426a806d094e 0x1f8c2f7866712f2 0x113408c81170cbe) (w 0x272036c0f5116e 0x1b420484e10a8e 0x6140be86b90dc6 0x8422d80370d9e)) (q (w 0x9c37b80610e22 0x16c01e80650ece 0x1ac2a38040806f 0x9c37b802109c2) (w 0x1d4c0c486cf05b2 0xf40328767006e 0xf6030805b0e22 0x22dc226811b028d))) (q (q (w 0xb84371803d0812 0x1d4c0c481830d9e 0x3d40328767006e 0x14c403087110dee) (w 0x9c02b85990042 0xf62308042806f 0x1d8c1378a8b0e79 0xfc2298a4d09b6)) (q (w 0xf436781870d72 0x105c01a87530966 0x11fc02b80210812 0x9c37b80f51026) (w 0x1cbc030871105aa 0x9bc4604035806e 0x12cc24884db075a 0x154c409845316ca))))) (q (q (q (q (w 0x15c2b9803509c2 0xa4441f403d8042 0x70c05e804d002e 0xaec500844f03fa) (w 0xd2c4758979057a 0x18ac2f7861d0fc6 0x23242bd869b0d26 0xd42708547007a)) (q (w 0x1cbc010857305aa 0x9c37b80f5006e 0x845a580610e22 0xf60328766806b) (w 0x22dc315811510a9 0x10650080f50cbe 0xf1c5048a9d142d 0x10e2b583bd00fa))) (q (q (w 0x10c3808aad0555 0xeb418d83350962 0x258c43485af072e 0x17ac324856b0972) (w 0x4540ad85e70c46 0x1cc444386ae80b7 0x1c0415582330692 0x1924311805b0086)) (q (w 0x4540ad85eb0bce 0x258c2d7831b072e 0x21a41d684b10972 0x28f44c540438ad6) (w 0x221c1b186ab118e 0x1c4c38781a30016 0xc34258804301ea 0x16bc1cb83ad066a)))) (q (q (q (w 0xd7425c896310d2 0x50408a856b0ae6 0x13cc4164043827e 0xd2c2bc823309e2) (w 0xd8439587510cae 0x179c3c186230cce 0x12cc38888eb0bd2 0xd5c460849b0b42)) (q (w 0xef401b80610086 0x15c2a985550a8e 0x138432181150ad6 0xd4010803d0ae6) (w 0x1baa021c0270dee 0xa44304405b90ce 0x15e42bd83470702 0x8d411d87830c46))) (q (q (w 0x1dfc50285e90bce 0x1ae07a807d15fa 0x1b638380f50211 0xd1c04ec7c106c1) (w 0x2ada058c6ed0de6 0x1c343a880b781ea 0x18a43f187bf06c2 0xd1c03640c18c46)) (q (w 0x126c2b980b10182 0x184010856b1086 0xd401b80270b32 0x12cc0678409007a) (w 0x1b6021848900ae 0x2c61b1856b0e1d 0x3d43f180c18896 0x116c1b081bd0cce)))))) (q (q (q (q (q (w 0x84036865700b6 0x15cc01b802700c2 0x33c24d8409007a 0x10c24480570966) (w 0x7f414c869c80db 0x1f43bf806b068e 0x179c31187db034e 0x25e2061c0f515fa)) (q (w 0x187434980c981e2 0x22dc32f87e30bde 0xd8c0d640cf889a 0x65c4ce84510bfa) (w 0x28c30b87e30b82 0xd1c43786230176 0x1ec08a83130636 0x2bf44bc88eb009a))) (q (q (w 0x6b205dc0f50602 0xd741d380c30f8a 0xd2c00e83630386 0x1f74311899d08a2) (w 0x2ec2f485e70b8e 0x10422f845701ea 0xd401b85310e5e 0x10c20b8409007a)) (q (w 0x2dac407401d8042 0x136c5268187075a 0x30e22987ef14b2 0x15cc06189290895) (w 0x74383835d0162 0xdc013805700c2 0x10c20b8409007a 0x30200ec06d0042)))) (q (q (q (w 0xf402b80211252 0x1c1c03680430812 0x2d0a058c03700c2 0x2a2c038834b0892) (w 0x1aac1ea8713048e 0x29640c384db149a 0x1c1c05884530fde 0xf42b9803700c2)) (q (w 0x1b40108043082e 0x8429e88aa80e3 0xd5c036804300ae 0xd8c056401d803a) (w 0x197c2f780ba815b 0x293439580ad08a2 0xd401b8531003a 0x8402184170812))) (q (q (w 0x114c03880f500da 0x3d4067803d08b6 0xc04010853100e2 0x10c204803d006a) (w 0xf456d80270dee 0x7601b872f00c2 0x10e44b87bd09b5 0x45436287cb08d5)) (q (w 0x166450088b7028e 0x88a036c45301ea 0x1b42048491073a 0x14c4259808b0086) (w 0xc0401380570042 0x184383803d006a 0x1b601b801d0e4e 0x15ec2bb82d701a5))))) (q (q (q (q (w 0x179c3c185c70cce 0x23ac3f0800d0bd2 0x151c36d81150016 0x13845298493014a) (w 0x11fc2b985310812 0x116c030870701ea 0xdc01a8ab1007a 0x1f2c4f940718042)) (q (w 0x1a4398800b1106 0x12544bc87a90742 0x1f8c08a85ef0cce 0x1c450088b70cbe) (w 0xd402b80211562 0x1c9c030870701ea 0x1cac22d86af003a 0x29601e803700da))) (q (q (w 0x280408a840910c5 0x199c2f787e311d6 0x29424d83610ce2 0x84036872b08b6) (w 0x1c1c01e8573006a 0x113a036c03700c2 0x17bc3f189790f4e 0xfc422d86710cce)) (q (w 0x126c25a873506c2 0x11fc01e80570b32 0x1c9c030870701ea 0x2960368037003a) (w 0x23ac49584530f11 0x151c08a81870086 0x1c427084930e56 0x15cc02b80210812)))) (q (q (q (w 0x1c9c0308707007a 0x2940368037003a 0x2b61b583d080e3 0xe841fb80690016) (w 0x1f2c24a89f312f2 0x22dc32f81150bde 0x1c1c07a80571402 0x294558806d00c2)) (q (w 0xdc00e8727006a 0x1caa036c0710042 0x1b4229845b0086 0x15c0108727014a) (w 0x1b600e803d006e 0x91c2e4856b0ef1 0x2b41ea83f10d6a 0x25e403488830422))) (q (q (w 0x116c01b86570042 0xf42b980610fde 0x1c42f3885680e3 0x27cc20b83a10016) (w 0x1b43e58493092a 0x10c32b80351562 0xdc010805708a6 0xf42b9806108b6)) (q (w 0x296272836680e3 0x29605280bf08a1 0x1a3c306842d04f2 0x66c2e285bd0c2a) (w 0xd2c14883230386 0x1e0c3ee8623068e 0x1b842f485e7001a 0x23ac57189bd0016))))))) (q (q (q (q (q (q (w 0x1c408a81410266 0x10c3f7865701ea 0x15c2cc853100c2 0x742b98301006e) (w 0x117c22d845300da 0x8401a8ab1007a 0x17242b58b4c80e3 0x1fa4358873f048e)) (q (w 0x136c0c3886507aa 0x1c439c86c715a6 0x84229846108b6 0x7401e857300c2) (w 0x38c492407180da 0x2322058c0f5007e 0x1342a380a30522 0x25e447b801709c2))) (q (q (w 0x38c30b844f0812 0xf240e28929007e 0xc0402b80210a62 0x3d401e8573006a) (w 0x1c2456980b0807f 0xf42b9805700c2 0x2c6038806d003a 0x4542bd878d11d5)) (q (w 0x102427084930a8e 0x15cc01a80210082 0x106038806d007a 0xf94589862b0489) (w 0x1e44033869b0642 0x19fa060c57b1192 0x9042e2869b0646 0x129c1f28639052e)))) (q (q (q (w 0x30e1b084d50752 0x1e0c3c985470b49 0x1c3c27980c30cd2 0xb6c2cc80210a62) (w 0xd404586e705ba 0x184389857300ae 0x1c42b5803d05aa 0x30e03680210162)) (q (w 0x2a1c3808323015d 0x2c4c58480970b8a 0x341ba80871106 0x15cc03a8056819f) (w 0xedc4714075807a 0x302069c0570b52 0x1b5c03887130186 0x2c06985470116))) (q (q (w 0x1b43e581150792 0x2ac42ad8057007a 0xe740308021006a 0x156c0058ab30162) (w 0x2c45588075073a 0x33a069c021006a 0x2bc071829505ba 0xd845898a87121a)) (q (w 0x1c0411c80190ce2 0x220c3558069012e 0x196c005800d010e 0x361ba857310ba) (w 0x30c45585470181 0x18436b800d0e26 0x2ac4038806d007a 0xd7401a808b0042))))) (q (q (q (q (w 0x2c402b807501a6 0x3416a803e801b 0x36038806d007a 0x1b401e82d50081) (w 0x4542358b708033 0xfe2488493073a 0x1f2c1e681150915 0xd7c2b0846b073a)) (q (w 0xfc204844b089a 0x2a01fc92901c6 0x11ac1ce855b11c6 0x10c137803f1256) (w 0x2ac400680190e1a 0x18401080710162 0xd401b802700ae 0x1b403a803d0ae6))) (q (q (w 0x12242468862801b 0x15cc00680350042 0xc845904019807a 0x46410f85b3009e) (w 0x57435580f301da 0x25f4034896d02be 0x18ac2f780190ee2 0x1b5c3f683610ce2)) (q (w 0x18401087090e1a 0x1b400e803d006a 0x3425e84b30936 0x1874064401980ae) (w 0x280445b865f0bde 0x15ec2a384e10812 0xd418080210a62 0x6416a80f50ae6)))) (q (q (q (w 0x2caa01fc03d00da 0x23dc227804d002e 0x1f8c1a3897911d6 0x1a4c31585ef0c3a) (w 0x84298803f0d36 0xb5407a80350602 0xfe01e806d0032 0xc8402680150145)) (q (w 0x25e4475899d11ee 0x18ac2f7861d068e 0x122449e84e08083 0x23ac03481150ee2) (w 0x15cc01a802112f2 0x15c01e87ed0032 0x4052404f801a 0x1a3c306842d04f2))) (q (q (w 0x66c2e285bd0c2a 0xd2c0e182910646 0x188c4ce88f7068e 0x3d42f485e70b8e) (w 0x1a6c027807185aa 0x117c37080410cbe 0x84298803f08b6 0x7401a83010b32)) (q (w 0x15c00684bd0966 0xf4036801905aa 0xd840208670807f 0xb5401f87390dba) (w 0x126c25984bd0032 0x84298806d001a 0xf401a830100ae 0x1f543d7400d803a)))))) (q (q (q (q (q (w 0xc8414984e5068e 0x102449b854f0036 0x13842f886510d1a 0x151c2fa862d095a) (w 0x15ec1d4842f06fa 0x1a6c1b084d50afa 0x84298865f0ce2 0x11fc2b980570b32)) (q (w 0x16c37686eb003a 0x1840138037001a 0xfaa00cc03d08b6 0x9042e2864f15be) (w 0x129c1d48b1306aa 0x1be42b584b0807f 0xf5401f837507ca 0x116c2b9836109aa))) (q (q (w 0x139445a87ae807f 0xde4226801b01de 0x138431f858f0812 0x15ec0e585470b8a) (w 0x19a43f187830afa 0x84190803f0cce 0x15cc01a830100ae 0x116c00e86eb00ea)) (q (w 0xd1c1a581fd0c3a 0x16c37680190c56 0x9c01b803d001a 0x25b43cf401980c2) (w 0x11ac1ae818d0712 0x10c558856b1576 0x1b5400c86f30966 0x1d400686ef0116)))) (q (q (q (w 0x9c02b8021003a 0x39a006c035006e 0x117c19180198386 0x188c03883470696) (w 0x26f42f3865f0d36 0x47434f804115c6 0xc9a00dc0f505aa 0xd2c14881fd0386)) (q (w 0x23ac2f38623068e 0x1e0407a8ae3137a 0xfe371801d866e 0x166401085310036) (w 0xb5401a830100ae 0xdc39780610e22 0x6e01386f7007a 0xc0402b8599007d))) (q (q (w 0xdc39782d5006a 0x1c4401386f7007a 0x1044243403f80c2 0x18cc13c84a50732) (w 0x1ed40cd80e70c1e 0xd2c19083230386 0x198434d8623068e 0x2b8c4de85e70cbe)) (q (w 0xfc08e869f0082 0xc0401085310036 0xdc39782d5006a 0x9c37b80f5007a) (w 0x6b200dc0610e22 0x2fc228836300d6 0x115c2a782790002 0x39c347860f0bf6))))) (q (q (q (q (w 0x70c2e287b50b72 0xc8c2f386230696 0x2b8c4de88eb0642 0x1a6c32f80f50076) (w 0x1aca000c2d50082 0x188c2f388d1030e 0x1d4c2df8321068e 0x39c453845b0d92)) (q (w 0x1a6c32f80f5116a 0x14c418082d50082 0xc8441f404f8042 0x13c461886f00f6) (w 0x2c8a027c0f505aa 0x8dc35987010a42 0xd402b81c10486 0xf401b872f05aa))) (q (q (w 0x1c4401386f701ea 0x1ae006801b00c2 0x28c2f3807b12f1 0xc8c1a3886f0c46) (w 0x1b608c80f50332 0x3c405d84470849 0x2a1c2f386170caa 0x1dfc1a5807b0c46)) (q (w 0x10434d865f01ea 0x1d608b830105aa 0x1b403a806b009d 0x408a81170232) (w 0x15c2cc80210a62 0x1c4416a80350602 0xf401b872f00c2 0x3400d80270dee)))) (q (q (q (w 0x400e86de8003 0xd418080570b32 0xf401b872f05aa 0x18438880270dee) (w 0x1d4a000c00d0036 0x761ea83fb0f56 0x15c18c805f0bed 0x10941af801d079a)) (q (w 0x1e43598a870caa 0x1cf407a8213105e 0x104338865f0002 0x1c4401e82d50036) (w 0xc0401b872f00c2 0x4540108531006a 0x3437b803f022e 0xd7200ec069004e))) (q (q (w 0x94c1d380a10716 0x8bc54386390ea6 0x5422b845b08be 0x185c4ce80f1034a) (w 0x68c0f683470c46 0x2a5c18c88750636 0x1a400e87010626 0x1a6c000873d00ae)) (q (w 0xf416a803f0082 0xdc39780610e22 0xc04013800d0dee 0x4540108531006a) (w 0xd1c19180e6803b 0x1c4035862308be 0x25e43bf8a050bce 0x15c2cc8115003a))))))))) (q (q (q (q (q (q (q (q (w 0x1a6c32f800101ea 0xf416a803f0082 0xdc39780610e22 0xd418080270dee) (w 0xd2a00ec0210a62 0x1c4311845f0032 0x26f447583230bce 0x1a6c00e803b15c6)) (q (w 0x401f80410cbe 0xb5437b80f50036 0xf400687110e5e 0x9c01b80350602) (w 0x1664010853100c2 0x8cc55c400180ae 0x661d888aa801b 0x68a00dc56d0ec9))) (q (q (w 0x614024401d8ebe 0xcdc09540278226 0xde1258700806b 0x1bea01dc28f0145) (w 0x1034382403d80b6 0xf0c5038a6e807f 0x1262aa8a548083 0x21ba027c27f0001)) (q (w 0xb54437405781c2 0x1ae538823080b7 0x2c1c00082831541 0x185c0e2406d9026) (w 0x1262038c7af05aa 0x2a3203ac49513da 0x1cfa03dc61b06be 0x3d437a408b8e42)))) (q (q (q (w 0x26ac38b40a18e1e 0x10f437f899a814b 0x1cfc325875c815f 0x280451880a08163) (w 0x112c54a844d0896 0x1cec52287408143 0x1b0205dc51d07b6 0x1bac01e82d90312)) (q (w 0x296434b403d8df6 0x3060028828817f 0x1cbc38888610ecd 0x3265178b068187) (w 0xe1a067ca2f0ec9 0x1b445940d385aa 0x38e139800081bf 0x82076c46108e1))) (q (q (w 0x1314562404f809e 0x1c3457186f281df 0x26ec01780c081e3 0x10c2017c0990462) (w 0xca4597409986fe 0x3ce19489c48183 0x3de35d806f0df1 0x1a9c35184830d69)) (q (w 0x9442840f98d66 0x1404888ba8203 0xae01587008213 0x4363d287c10459) (w 0x44e14389830261 0x1c3436588530ead 0x258416c88da822f 0x4cc196411981ca))))) (q (q (q (q (w 0xd8c22d844e8257 0x4d616c82bc8263 0x20c209bc46112e1 0x12cc24a413986ae) (w 0x1a043338228827f 0x24c3d685f28287 0xc3c000414982c6 0x28ca0a6c32f1426)) (q (w 0x2b1a0a7c32f0a7e 0x53c4b5881106c6 0x2b6448c899714b2 0xcbc1a882cb04e6) (w 0xa455e86f702c2 0x27f413987ad0bca 0x1a4112814d0be6 0xcac50981ed0596))) (q (q (w 0xa60b0832f06a2 0xc3c0d1855500c5 0xa20a6c94703a6 0x7b40a6822f0292) (w 0xcbc1a8832b1426 0xcbc1a8832b05de 0x92459c81a28053 0xcbc0148257049e)) (q (w 0x16043d940298042 0xd440d082070aba 0xcbc0b089390402 0x8042a889908293) (w 0x53619781610f66 0x1c4437b81190ecd 0x25720a7c5510d9e 0x4540b0814f0aca)))) (q (q (q (w 0x20f4197831104e6 0x26420a6c149029a 0x5844898ac104d6 0x277a0a7c19d065e) (w 0x6240a6809f104a 0x1bea0a6c17b02c2 0x3c4033871515c6 0x54e37e815c82a3)) (q (w 0x1e7434d8ae30bde 0x126c3c8857b14fa 0x546078815108b6 0x81c489849b00ed) (w 0xcbc0a882730622 0x6140b9814d0052 0x1de0b082f90596 0x1ad4379806f1409))) (q (q (w 0x244c24d80670e1a 0x198c2f9820704e6 0x1c040a68077022a 0xb2c0c281730052) (w 0x2b8c0a9407782c2 0x1a9c4ba86f882a3 0x19c42f78151151e 0x454078836108b6)) (q (w 0x143424d8273107a 0x226c4b380630f66 0xcbc03b85470562 0x584380814d0292) (w 0xb2c0c281730052 0x171c019899c80ef 0x3d4037815f0bd2 0x1dc38a86fb0d7a)))))) (q (q (q (q (q (w 0x1c040a482cb05f2 0x6140b9802902c2 0x1af457987568067 0x1dc1b0875280ef) (w 0x54a03bc5e70cce 0x1bdc0b0807711d6 0x244c51781150936 0x2cf4100820b107a)) (q (w 0x5cc0c280331492 0x5340a48029065e 0x1d4c40f80668067 0x3c62a380778ece) (w 0x53c2d58a2f0936 0x292459e825b0416 0xcc0a6802902c2 0xbfa0a6c32f0292))) (q (q (w 0x524019814d0aca 0xce0b081a1033a 0xcc19785511465 0x2a4427b4149813e) (w 0xcbc0b08559104e 0x28cc0a480330052 0x52604f832f0066 0x53656488371185)) (q (w 0x1af44f880310d6d 0x53e07b806f0d46 0x18dc0d482d90d99 0x5360a7881b029a) (w 0x1be437d804b0de9 0x26720a8c6c10dd6 0xd440d485c70596 0x57c1198b690bd2)))) (q (q (q (w 0x5840a8814f029a 0x53e2a383aa829b 0x1e0c41185770a36 0x13cc11e85e90bd6) (w 0x1aac389870f02be 0x53452c86fd0e2a 0x5ec380858502a2 0x5840a48029065e)) (q (w 0xe9429f889a82a7 0x1f442b8804509ee 0xd7c1b1870914ea 0x1bf4361870f1022) (w 0x524019832f14b2 0x5ec014818302a6 0x171c598404582c2 0x57c10e85e903c6))) (q (q (w 0x1ec15e41578352 0x27fc03787b707a2 0x55c03489af14c6 0x9cc27b407b8352) (w 0x1b3403782d9132e 0x11403d87610d6e 0x54c0a48033065e 0x5ec2c280290e02)) (q (w 0x62c0bd86f702c2 0x1b1c54d8030808b 0x1cfc384873b0e82 0x155413f80628063) (w 0xcbc4cf84f680f7 0x14520a9c0290066 0x12044898835016a 0x199c22683610936))))) (q (q (q (q (w 0x179c4f786370fba 0xcc0af881b0bd2 0x5442c2804514b6 0x5840a480290e02) (w 0x1d54279811682af 0x45e3ab89ef0ea2 0xe203bc16100ed 0xf3407c837304c2)) (q (w 0xec41dd83b712c6 0x126c489851506ae 0x28cc2a3862100ee 0x1a403e806f0062) (w 0x54c0d1832f02ae 0x1c040a880450066 0xe60b081490052 0x1c440a6895b1185))) (q (q (w 0x244c28a83bb076e 0x28cc2a380770936 0x1c040a88585008a 0x9cc0b081490052) (w 0x8cc1a881dd0596 0x54c0d1832f0072 0x14fc2b840398066 0xcbc01c84f680ef)) (q (w 0x283a01cc0290066 0xf3404a8163011e 0x263c28a83b1076e 0xcc014832f1226) (w 0x126c0788a3281f3 0x1140a9803301f2 0xe419781610292 0x6a43db82bc81e3)))) (q (q (q (w 0x5dc0b0899507d2 0x3e437284d081f3 0x197c3f1861d0cce 0xd7c467844f0f36) (w 0x1c0408b8a5b01e2 0x5840a480450052 0x3e601c817702da 0x28a40de83a103e1)) (q (w 0xcc19780f9027a 0xa4380811714b6 0xe40b08149008a 0x28a41a781f081f3) (w 0x1b440748712829b 0x1a8c5a786cc82a3 0x2d3c35541538da6 0x54c07487150e1e))) (q (q (w 0x1ea424086b282af 0x1f8c3df844b09a2 0x5440ab86810d12 0x3840a680f106be) (w 0x296c019832f01f2 0x1140148701022e 0xe40bb81610292 0x3e60ab815081e3)) (q (w 0x2da442f814f0175 0xd8c0a9870f0ec2 0x1e0c07c88cf0116 0x135433586691046) (w 0x5dc0788031101a 0x58438081170072 0xa4022814914b6 0xe60b087108063))))))) (q (q (q (q (q (q (w 0x1d4a045c16103b1 0x1ec2b840bb808a 0xb2c52482630346 0x133a078c03302c2) (w 0x14fc1ea889b0936 0xd440ef84f70a5a 0x15c403d81a304c6 0xcc014832f02c2)) (q (w 0xaf430d87bf01f3 0xc438081a901e2 0xa4022814914b6 0x18a078c0bb0116) (w 0xaec42082730a8e 0x19a42b8861d0f06 0xb640b080f90ce2 0x296c01880f10ec2))) (q (q (w 0x2ec04580450292 0x68c1658b3a80c7 0x15c430e807b057a 0x22c01980f90ce2) (w 0x18c36681a90176 0x52452d80310e02 0x1c440148161008a 0x267c4c7403182c2)) (q (w 0x18e197804589ee 0x1974227835f0e35 0x13dc13982bb0c36 0xb2c0e981df0177) (w 0x3c6197826106a2 0x3c40d1807b00c5 0x62c0bb8a5b0b0a 0xa40a480310072)))) (q (q (q (w 0xd42031c03302c2 0x68c03182670152 0x5dc52d858501e2 0xcc014832f0316) (w 0xe401881610292 0x63c4bf8b0680c7 0x1ec58340f180c6 0x3e40f78a2881f3)) (q (w 0xa4197807b01e2 0x74c05d40f18066 0x98c28083510596 0xa419780f10346) (w 0x296c01880390066 0x2ee01c88a10292 0xaea078c4b306d1 0x17bc30e8979007a))) (q (q (w 0x1b24230874e807b 0x3e62278451081e 0x1f2426b8023008d 0x3e41af871b09b2) (w 0x3c44ff803d0cbe 0x12cc26c82b10a46 0x292400e82a31512 0xe4031819f0152)) (q (w 0x5840bd85850e02 0xc42b589c30eca 0x13dc13981490176 0x272c19780290066) (w 0xcbc0b0856b09ee 0x8e01880330052 0xa4022856b0061 0x5240198023065e))))) (q (q (q (q (w 0x68c03d80208047 0xcc1778a4903a2 0xdb417440318046 0x2bc01340398b3e) (w 0x13bc01c87eb071a 0x1d7c15085a70a46 0x1ec2b884f7061e 0x58404f82630346)) (q (w 0xc40b98a4902fa 0xa4197803305de 0x1dc51940318046 0xe6022856b09ee) (w 0x2cdc01c8951014d 0xbbc0c28a4902c2 0x8c014832f0066 0x28e427140318062))) (q (q (w 0x1e2c0a140318062 0x27c430240398eea 0x1e8406286f4807b 0x1be437981430f16) (w 0x78c0b086eb0d4e 0x159c02240478cc6 0x1aac07a803d0ad6 0x1c0419781610072)) (q (w 0x17cc139866303c6 0x3dc07a8ac88073 0x1c040b080390e26 0x2dca01cc66303c6) (w 0xe438686b501ea 0x8cc3808161008e 0x9a01cc66303c6 0x13244bb810b087a)))) (q (q (q (w 0x143c4d281ef000a 0xa8c13e82a10562 0x98c4cc801d00f6 0xc433185f30072) (w 0x29240c4818502e6 0xcc011817d05de 0x124a00ec1610052 0x1d7c14380cd01a2)) (q (w 0x8e40980010966 0x69c4ce81c90435 0x17ac30385e90b8e 0x1aec03980b0804f) (w 0x27fa014c3bd0e26 0x26f2018c06907a2 0x12cc2494033823a 0xf61fc83ce8073))) (q (q (w 0x6840ce812f1679 0x1cfa022c09f02c2 0x1eb401040298052 0x1e00480070002) (w 0x1d8a023c9850ec9 0x9fc3b2406394e6 0x1ee3d6876480ef 0x1082053c4170ec9)) (q (w 0x106c3b240a98a62 0x2ee2a187648163 0x15c2066c5410ec9 0x14fc3b240d18a62) (w 0x3de142876481e3 0x1d9207cc9010ec9 0x22943b241178706 0x4be4a48764823b)))))) (q (q (q (q (q (w 0x1d920a1c9f30ec9 0x2ac43b2414988fa 0x53e4fe8764829b 0x1d920a8ca0f0ec9) (w 0x10c3b2415389c2 0x55e2988b068087 0x1d92010c5310041 0x14c403a40c7818e)) (q (w 0xd601a876480eb 0x1d92024c0490ec9 0x3043b240ef81de 0x3ce07987648183) (w 0x1aba0aec8090ec9 0x52450841639612 0x24e04987008293 0x34e39780d30ecd))) (q (q (w 0x5de3a9884900cd 0x8242d585470ece 0x12cc24d851104ba 0x5e63f685110722) (w 0x60e1048a370f0d 0x2c6428881790b5e 0x144406441798042 0x5da064c33f02f2)) (q (w 0x126c26185ab0a8e 0x1d9c19f85110b5e 0x2a7a022c0450192 0x2cf417f818912ee) (w 0x14440ce81a10b5e 0xacc19d825d013e 0x6fa04fc04502f2 0x15e2064c19d03ce)))) (q (q (q (w 0x5e40ab418591f6 0x1cbc16a81848317 0x14a4278809f0ece 0x6160c58b190a22) (w 0x33c1da8a370a15 0x1104264818b12ee 0x8242d781790b56 0x1160228511030a)) (q (w 0x1142a3818312cd 0x1160c58b190316 0xc0402282b30045 0x293422988c88307) (w 0x1c8c01f87190a8e 0x144407c8a7d0b52 0x185c4f141859632 0xd1c311800100da))) (q (q (w 0x1c040bc872f05aa 0x6143e4888b13aa 0x144407c87e90306 0xacc0c580451632) (w 0x62c58c8767013e 0x1fa42a380d2808b 0x33c2d785ab0882 0x62c28880450636)) (q (w 0x27c42540d3813e 0x1444022831b019e 0x126c040409f8316 0x33c2a380d3013e) (w 0x11418d85af0b56 0xd1a022c5110316 0x27604e808185aa 0x2b3204fc7e50af9))))) (q (q (q (q (w 0x33e1e68489073a 0x33c1378021014d 0x42c012802d020a 0x1ae2067c0610196) (w 0x1db2069c6f7164e 0x1743b340f996ce 0x33c20480e100bb 0x32c085810107aa)) (q (w 0x174a067c06500c2 0x1ae43ad81a9047a 0xa92082c7630e22 0x1840858025005a) (w 0x32c067841d06b6 0x33e03483d0804b 0x10d421b804315a1 0x42e010826f014e))) (q (q (w 0x9408080cb11bd 0x2592085c0610216 0x42c3a941798742 0x6600c85a88307) (w 0x40422683d50fe1 0x1024070810714b6 0x194030810b0196 0x2ec00041018306)) (q (w 0x3f440380cb0152 0x2a601280cb0202 0x9406587cf12ca 0x2d143af82868203) (w 0x2a41e941078002 0x21ac080802502ca 0x9406581010276 0x174047876e8203)))) (q (q (q (w 0x102407085670016 0xdcc054810b004a 0x32c080841d06b2 0x23c1e9405d805a) (w 0x32e01280a900ba 0x32c49d809507a5 0x9602e80a9004a 0x44202ec0e90269)) (q (w 0x2661d4810f0132 0x17bc1a5800d02bd 0x5fc06e400d8c56 0x19145ba40a982aa) (w 0x1f9c4bc40cb8786 0x127c24e88ee81bb 0x171c07182ba8203 0x4d622e84d48217))) (q (q (w 0x126c25983610ea9 0x5563cb857a8277 0x4020b2c1a900b9 0x15ec26883930526) (w 0x179c1bb87830cce 0x1f843c78ae30bd2 0xaea080c0f511d6 0xef4020418384e6)) (q (w 0x2402a80748083 0x6162b7801b0742 0x26dc276887912c9 0xe8400280910b6a) (w 0x62e3f382be8123 0x1bda082c6870209 0x1cdc388418f95ea 0x1a4082819506be)))))))) (q (w 0x10dc204817900fe 0x6141d08499092a 0x1d451b80910e02 0x23c37b83a10012) (w 0x28dc02a800982f2 0xab 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,178),(1,220453289410566),(3,1532051),(4,120410416038027),(6,130872677081342682534764566),(9,282281462375986490430877818903),(12,1139544862251253963),(13,1499250),(14,16980123835),(15,72846340893923491622494343),(16,115),(17,139103321931958),(18,14161666199),(19,10588678822130062974990),(20,4868347819560867150249951041552431),(21,96767157788718),(23,69521278340602505079373983),(24,7674737334260475486223),(25,27505128679287941501263894),(26,9334894770645156020338),(27,842268247806033966),(28,1139534415481421978),(29,34456525938062699905761286),(30,1085491219147604110),(31,9150449853955188408377),(32,100953570727747032017616910),(33,9335065932173967745138),(34,139104395567159),(35,842266599142613106),(36,1139531664151781490),(37,4464621029224144560153),(39,1532085),(40,86448526675474818955157523),(41,111611974123661),(42,120410415915122),(43,5571209477225171050546),(45,4464404832802530803734),(46,1396182408629633049),(48,183),(49,136355549855849),(50,249),(51,544999333096554552),(53,932341341542989970),(54,126458467311655),(56,626464155262989642046305091622),(59,102816485367922),(61,842271545871089778),(64,1441218405574606903),(65,788217356300263559),(66,1860102650486775839),(67,1085481323139833991),(68,936862535235395729),(69,12953255959),(70,842272098110136459),(73,87420772081710),(76,46524866334467124885213746017995931654),(77,1139547611097399374),(78,4464548965583463874615),(79,1544801199621603384),(80,103371644007166290231492690),(81,34456525915544701768908806),(82,138550948839478),(83,120410819158130),(84,4969747492410194540301355496652940),(86,936862535436583047),(87,1085495068377948360),(88,120410684416114),(90,8744743091962569285654),(91,12618036862264231256095),(92,1022572930636017775532936134735),(93,14161436786),(95,931005871429744086342015844406),(96,869297544567668850),(97,1441288233086795824),(98,231),(99,68312389427989571186147442),(100,8486344547104082747565),(101,3579064711052628934670),(102,134704335839346),(103,114363102445583),(104,136354878374003),(105,1288116364510617622),(109,2040026),(110,170977749360654),(111,569518308992848753797034803247),(113,51),(115,62480652685583582912932012330487971862),(117,9150512907648506642489),(118,15201202598604196814873),(119,1139527816330846322),(120,16443138162),(121,869297544567799922),(123,102816350888050),(124,1135043460572610649),(125,3800398617788012552209),(127,1085481322938507406),(128,2454453841690618017424024256372762),(129,2398346976349900914719),(131,120958762795154),(132,8486434621845811880075),(133,231450956193814),(134,34155733468823776118898735),(137,544749839051600474697813344396),(139,1139540462795399282),(140,4464359791307088150553),(142,9335070435223637811314),(146,27202970889757340920266758),(149,986394433817034909),(150,2039994),(151,990912325082046578),(152,12618117938603604172822),(154,193520556703769),(155,1540297597712261145),(156,9335169526511208890573),(157,106394807259574085708882032),(159,1139534415481356442),(161,9335038901779036323954),(162,932341891634372743),(163,103669964369482962667233305),(164,6936818041062712983666),(166,990912327095312498),(167,6936818041063652671602),(168,6899865994574192230514),(169,1117026862100791410),(170,1400686012351053880),(171,1785971),(174,1139534414810308722),(176,1581239),(177,9150449851753615007760),(178,11437526317883374034969),(187,8265006102678573121591),(193,1396214294534086678),(197,1292563332980850710),(199,157242377879566),(213,932332544376094855),(222,8080583716078418067478),(226,124528694463666546408955960),(237,1135039611141693582),(250,1523827),(252,4169401058206027399182),(311,123709286916303),(314,11437499272096421175318),(339,2398324453952576544793),(343,1080969473349263407),(405,106115422871725),(432,193522167455836),(434,193528878538849),(471,14832722075),(473,109413622153383),(503,792726452680319022),(536,28110329535413350150782982),(565,123709622419609),(572,136354476007576),(577,53332421107737),(600,76473708761179823500034248),(603,67708000345698095848423568),(622,74962293182698311858643142),(676,13872496542212319518776),(706,100066162573335),(711,15054083459546891206708),(712,1523837),(713,9335137990317962666160),(717,4612231005115496538168),(739,3449143),(740,4169432579004432842800),(741,3514655),(742,3547439),(749,3318037),(751,3449113),(752,3514649),(753,3547417),(755,3383583),(759,3547423),(764,102815008776326),(776,1819518576525467666),(779,3383607),(780,15906513073),(782,3547447),(789,3547457),(791,3099395317538511470598),(795,9150620988537844391975),(797,76171477306276165937881288),(800,1139544862318362829),(811,9150593972441799458873),(812,119861331747017),(814,3514711),(825,83566574952471),(834,1292563883072208927),(848,2892111),(876,1085481323140030609),(883,9150404801458388541468),(897,436893149017923609),(923,369333656042594318),(933,96768433111086),(959,2398328957551734079502),(961,3449209),(978,1441214007528063023),(981,193522167455824),(983,11437526296992653131814),(984,1288059732078305294),(989,842267148361449518),(991,3514721),(997,1139531116141191322),(1001,1445722008624758840),(1003,2398324453952576495638),(1004,170979964272662),(1006,3449175),(1007,2810143),(1008,396355253806817306),(1009,3383639),(1015,1117015865104736310),(1021,3579082729848245289008),(1022,986391133402873998),(1023,986403780940742794),(1024,842269348257251467),(1025,932341340804694166),(1030,1080987069696835665),(1032,396355252196155406),(1033,1786042),(1035,138548934615101),(1037,1771099121151404851214),(1040,8892344074404670046384),(1044,981898531508961418),(1045,8043712770123626700938),(1047,2398328957001978265617),(1056,13872496542762679066649),(1058,113810124955694),(1061,136352327213111),(1063,1085495067505336495),(1065,544992733207773209),(1069,990912328639144095),(1070,132505379938511),(1071,13872496542762075086873),(1078,1445686270402904086),(1086,96768432914478),(1088,8486484177936132464844),(1089,1085481323139809415),(1098,186372858675272),(1113,4464404830053416173606),(1116,3579078226247946592285),(1119,93469629595694),(1121,2066283061724846407694),(1124,4464634531777360658488),(1127,436897547735842838),(1131,1288061931101593622),(1138,1085491219147604103),(1139,1035947225267167434),(1141,157233854013466),(1143,37481017459623294560436276),(1146,986403780672577675),(1147,1396146674501828639),(1148,12322888965331215573009),(1150,4464580488581832212536),(1160,72846488431799447537066040),(1162,120960977158227),(1165,1040445877024710791),(1166,1139544860908806301),(1172,103674724075314193145274424),(1173,1116998272919207993),(1177,2398324455051618361358),(1178,34154552733074675485499430),(1179,103375628089504463544025158),(1184,4169256924874063339545),(1189,1842000838185549863),(1195,37481017459623292949594152),(1212,157233854013454),(1213,990912328639078547),(1219,120406858768467),(1222,1139543212782157992),(1225,1540284403572727833),(1227,2066283061724846432270),(1232,9335137992516986142927),(1238,4464548965583463874585),(1240,986403780672577695),(1241,102816485294234),(1242,792729753027223687),(1246,2066283055127776673814),(1247,936862535235526815),(1251,9298086833846011830353),(1261,67707557569739948162424879),(1262,11807033199947460124720),(1266,1139531115805270173),(1268,100065759912075),(1269,13873032473868390686808),(1271,8486511180284925698087),(1272,8486322008206566809616),(1280,1540279456575709215),(1281,1585335794821431325),(1282,252231819058208782),(1298,102815948431406),(1300,986391685037899935),(1301,1085463728806281351),(1305,1139544862250991788),(1307,1892466),(1309,8855473083357954695207),(1311,132503232192558),(1318,1085491220020134100),(1325,136354475475033),(1326,10201342041),(1331,69521278340611848713355398),(1332,1035941725427040427),(1333,15436726343),(1334,1085481323139948679),(1342,1139543211641364653),(1344,1139540463198101692),(1345,8043483056850581823504),(1346,13872496542763753201720),(1353,8080516174183870578843),(1355,1139513522210095258),(1357,8486430115490425069607),(1358,1441214007528095791),(1361,34154552728568326877552662),(1364,93469830922286),(1373,1035951624051876045),(1377,1823983689688825871),(1384,2064602),(1386,16643792985),(1390,510079054068365976158249279519),(1392,2066283061724846440470),(1393,252231819058208794),(1396,842268248410013742),(1399,1288115261442285599),(1400,106114953125934),(1403,292766964819312665),(1406,1288072927291629590),(1409,9335137985368885264541),(1413,96723215973965195295293487),(1420,2039922),(1421,79169199677487),(1423,1445686270402805791),(1430,13872496536165609381943),(1439,1523895),(1442,2064570),(1452,106114751733806),(1457,1035911485299933273),(1458,15033376857),(1463,235851754471512),(1467,990912328102273183),(1474,132503030800430),(1476,1035941726232346795),(1481,79170139054095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2402a814103e9 0x15616c80988013 0xaec2a482770c5d 0x1fe03980ca80eb) (w 0x1efc226898709a1 0x23e31186290fc6 0x444028800f0249 0x127c2184091809a)) (q (w 0x134426a837f001e 0x17843df8111021e 0xaec570804d0c36 0x262065c0e5132e) (w 0x134426a800f0242 0x1efc088815b0f62 0x3e07285e10b96 0x10cc06c85db0c21))) (q (q (w 0x2ce149810f0166 0x127c1be80750145 0x134426a8121002a 0x179c338815b0f62) (w 0xa4c05985dd0bc6 0x186c420857d057a 0x394065800f0d32 0x4bc083401588ce)) (q (w 0x745684075897a 0x2ce0be86e28147 0x32e22d8b190ecd 0x2ca051c0a31025) (w 0x25ec08340b38956 0x28c22684090002 0x235c2f487dd0936 0x7438f817d0dc6)))) (q (q (q (w 0x1c4407a80b30ed2 0x32c0b986f702c2 0x21744f540b38042 0x1cf458c83d10ece) (w 0x1d6a06cc35f06c6 0x19a43c180d9146e 0x1054214842300d2 0x5c02680030ca6)) (q (w 0x2f4010844f12f2 0x11fc33885ef11d6 0x199c3f1844d0146 0x1c4407a80b309a2) (w 0x32c0b986f702c2 0x5e52e80038042 0x151c30e818302a5 0x2ce26880670ce2))) (q (q (w 0xf54278884f00c5 0x1efc34981350afa 0x3a415d861b0c2e 0x1943b382d9002e) (w 0x58438880030d9e 0x8451b800104e6 0x9d40918100802f 0x39400780150c36)) (q (w 0x1c4416c816d0dee 0x1943b3846702c2 0x3e37180030d9e 0x39416c80e315c1) (w 0x2f60c080d2802b 0x135426880110131 0x171c3338111057a 0xb642f485e70bbe))))) (q (q (q (q (w 0x5408f80bd08ce 0x1943b380170e02 0x1c4437b80e50dc6 0x5600186cf02c2) (w 0x17842e580510249 0x265c30d804d00f2 0x4ac13981190576 0x1bdc07280150e3e)) (q (w 0x1c4416c80170e02 0x1943b3846702c2 0x1d2437180030d9e 0x3e371816d001e) (w 0x23ba00ac0030115 0x35c06a83850752 0x1344501885f0afa 0x1a4c087811109aa))) (q (q (w 0x186c30b85e10f7e 0x401082730576 0x5400bc46705b2 0x1b3c0328767001e) (w 0xe0b087110006 0x24a2007c32b0e01 0x4c46740158936 0x26b42ce80668027)) (q (w 0x152045c2df0b36 0x44415e84d10022 0x47c2f1861d0cce 0x1f84381865f0fc6) (w 0x52c26840119326 0x178c333810f0122 0x4432f87e30bde 0xb644c987e11022)))) (q (q (q (w 0x15616c810a8023 0xd1a048c0a30e5d 0x225449b40998c56 0x2f612680c88147) (w 0x21605980850ccd 0x1b8c56a88b90e91 0x32e34289788193 0x1ad2069c2d515c5)) (q (w 0x2141b040d59506 0xf42042c0f508b6 0x56446740d790ba 0x36622d83db03f2) (w 0x124a00cc0cd0031 0xc6c24d85ad019a 0x23c0408001010a 0x1c72042c0f508b6))) (q (q (w 0x1c1439180850046 0x843928061007e 0x1b5a01fc1151026 0x40a042c6e70206) (w 0x1db405280cd85aa 0xc14030808500ea 0x204c01f811b060e 0x91c2e4403f8042)) (q (w 0x9cc069407587d2 0x1d9c0008711010b 0xf201fc03f00c2 0xf61fc81db0c76) (w 0xfe3978591007d 0x1d4a011c0231689 0xec15e40038006 0x1340d48079057e)))))) (q (q (q (q (q (w 0x17bc30e815b02be 0xc0b080228077 0x1e61ea8134809b 0x1c0204bc0970e01) (w 0x84c0f840a58362 0x3960f6870081a7 0x1c02080c2510e01 0x200c38041039056)) (q (w 0x41e4df8700820b 0x1c02085ca930e01 0x53c380410f9002 0x46610981508223) (w 0x1c0208dc21314d1 0x28ac380408d811a 0x20e0418700823f 0x1c02090c1450e01))) (q (q (w 0x26d4380406b80d6 0xbe01787008247 0x1c02084c1090e01 0x2f43804035806a) (w 0x4960a48700817b 0x28a006c00d0e01 0x2324311842f0fc6 0x20616a8081013a)) (q (w 0xd8c09b8461013d 0x2261fe8088813f 0x1bda051c04d0e5d 0x1b3a095c04d007e) (w 0x5ac371413582ea 0x2d9435c88fd063a 0x1bdc16a806300ea 0x1cbc3b387530ec6)))) (q (q (q (w 0x28dc026803f0e3e 0x684029403f83ea 0x4bc0b58113050e 0x13625e812913ca) (w 0x8a01fc12d007d 0x45a01fc03f0566 0xecc08380d70c32 0x21f455488bf005e)) (q (w 0x11415988451712 0x204a01fc03f146e 0x4ac1598001009a 0xf64040404d83ea) (w 0xd8c009831d07ae 0x1d6c5b2873d0dc6 0x1343b387530b2e 0xfc51b80a30e3e))) (q (q (w 0xacc01181f50256 0x126c3df83608027 0x2d943d780710c36 0x4c051875b0352) (w 0x4e00082730ea6 0x1d9c00981f5146d 0x4e03282b30046 0x8e1ab80af0c81)) (q (w 0x4e38880131689 0x1d4a01fca671051 0x1362f3866709aa 0xc04009cb3f0025) (w 0x7600e801280c7 0x4a03ac0770025 0x4cc009407780f6 0x20609e801280f7))))) (q (q (q (q (w 0x4a051c30f0025 0x49c00940d78616 0x44e1888012820f 0x4a08bc3150025) (w 0xc640094127866e 0x4ae51280128253 0x4a072c0e50025 0xc2400940f781ee)) (q (w 0x4be19a8012825b 0x4a099c5f90025 0x474009413d8ffa 0x11e0238012823b) (w 0x4a0a0c8f50025 0x2ba400941459452 0x52e54b80128293 0x4a085c10b0025))) (q (q (w 0xdc009414d829a 0x43e0878012806f 0x4a088c1110025 0x216c00941198232) (w 0x2360468012829f 0x4a0a8cb770025 0x18c073400f801e 0x54e4d8801281cf)) (q (w 0x4a0a3c063028d 0x13c00940c7818e 0x56648e8012809f 0x4a060c0c10025) (w 0x42400940f381e6 0x56e53e80128213 0x4a003c0070025 0xd4009415f9366)))) (q (q (q (w 0x5b63dd8012806b 0x4a05ec0bd0025 0x18c01d4013824a 0x18e55481a28077) (w 0x5ce0af81258292 0x5b403b80b1018d 0x68c5ac81210163 0x306072812b0182)) (q (w 0x3d422d808f0185 0x28c09080c10466 0x43b3800b0346 0x13c38887530dee) (w 0x4ac01084df000e 0x30e0108b1901ca 0x1f82080c1010245 0x1d9c535845b01b2))) (q (q (w 0x1d4c06cc73d0dee 0x30c091c7110ec6 0x64a061c0211632 0x52401b800f00f6) (w 0x13c005809700c6 0x3e0618009000e 0x840078b190245 0x2e14090400f80c2)) (q (w 0x1d8405b8740806f 0x2843f7845b0df6 0x197c2f7818e80c7 0x1ce407d86b48143) (w 0x18c38686f30ea2 0x1ffc03484090142 0x28fc080803707de 0x34403b80750222))))))) (q (q (q (q (q (q (w 0x39400080a3025a 0x2ec0a04037801e 0x21f4052800b00b2 0x3dc51f81a30e96) (w 0xdc068800100ea 0x184032800f017a 0x2cb4006869a801f 0xb5427980a501ea)) (q (w 0x1bdc3ad816d0346 0x13c3b187110122 0x1d4c3b3812b000e 0x2940d1400d801e) (w 0x45c005806b025e 0x424006804702be 0x364388400d81a2 0x363a9800d0ec6))) (q (q (w 0x1c4404880cd0ded 0x3c0068ad0806f 0x2c04b8124801b 0x2031c04702be) (w 0x35c000406b8146 0x1c4404286f68143 0x2163b380010122 0x36c0068115001e)) (q (w 0x220c581400d801e 0x49c01a80ef012e 0x34438886f70192 0x1d2201ac00d001e) (w 0x22041ea804d15de 0x160c057802302b2 0x114c38886590afe 0x8e1de86f70136)))) (q (q (q (w 0x3c01180350ea5 0x360078ad1001a 0x2ca011c00f02ad 0x116c16a8131002a) (w 0x1d6c3b380bb01ea 0x404887110e7a 0x3400780230dee 0x36c3a9800f15a2)) (q (w 0x1d4a006c061001e 0x8cc52d89dd011e 0x31c03b802b0106 0x30407080250e5e) (w 0x137c0048063020a 0x3e00680d10102 0x13c05d808d0ffd 0x34400ac0810002))) (q (q (w 0x412007c00f001a 0x211401f802d00d6 0x8e084802f0206 0x4da015c00d001e) (w 0x15c087402f828e 0x20c00980770636 0x252c2c7403584e6 0x18743f1834b0f5e)) (q (w 0x199c19183210c56 0xd8404e81770ce2 0x24416a800104e6 0xfe22d875b06c6) (w 0xf7405c86670f55 0xfc54184a3094e 0xd408386e302e2 0xd8c22d802f0d9e))))) (q (q (q (q (w 0x1cf43ad876705aa 0x34400080910e22 0x742cc802b001e 0x3c5688753001a) (w 0xd72006c06500c2 0x124a007c26f015a 0x3a015c4af014e 0x137c0588abb012e)) (q (w 0x34015800900c6 0x13607280b0801f 0x13402bc0bb0251 0x5ca031c0d109be) (w 0x2c031849900b2 0x34426f804d008e 0x1c445c987368017 0x40437b873d14d6))) (q (q (w 0x102400080750346 0x2c002812b0ffe 0x1ffc02b80d1001e 0x344007800b000a) (w 0x2e03a814a800b 0x185c2a386931509 0x4b416a88f71466 0x1d6c3b1871104e6)) (q (w 0x1bdc3b380010122 0x14568812b000a 0x2814034811e808f 0x1c4416a816d04e6) (w 0x1d9c00380010122 0x1400581a30dee 0x2b4406880470256 0xc6c01b4007800a)))) (q (q (q (w 0x140948273022e 0x1ac002c0070ece 0x2bc4002810b000f 0x2e00380d101e6) (w 0x9cc388884b15c5 0x2c08a80a10226 0x21437b8005000e 0x160328005022a)) (q (w 0x204068800f0029 0x8c0024007800a 0x2fc389400b800e 0xd404f86ce801f) (w 0x1d8c38882d509e6 0x4048875b0e7a 0x1c06880050ece 0x24c08f40158016))) (q (q (w 0x4e00981110047 0xb5457b80350d9d 0x1d9c000809104e6 0x5438880130636) (w 0x4e00380d1000a 0xb54279809f0269 0x1d6c39e87630e22 0x1c00687670122)) (q (w 0x68a003c0050016 0x2f4099804f0046 0x1940028013000e 0xd1a002c0c500c2) (w 0xb540654007963e 0x3606e82be8017 0x552009c06901fd 0x5602e846105b2)))))) (q (q (q (q (q (w 0x4c2011c7d30695 0x51201acafd0fbe 0x2a7410c831b03c6 0x1fa01bc62b0b9a) (w 0x3e43a186bf138e 0x246c01e40478eb2 0x2a8a026c3f9012a 0x38c499405781c6)) (q (w 0x1cbc388873d00fa 0x18437b86cf000a 0x18e24d815080bb 0x1c34035c0e900ad) (w 0x1ac38440758d96 0x1d8c03a810d0d8e 0x14032892b14b6 0x1f6415d406b8e5e))) (q (q (w 0x1ba40b5804680eb 0x3a40de8017072e 0x1d4c3b386cf0116 0x5e040800514b6) (w 0xc6c0a2805f01a5 0x140748af7037a 0x11e00082730102 0xae424d8b6f0c35)) (q (w 0x1b4c36681a900e2 0x41398005008e 0x1fe1b1802e808f 0x1b2c39c87570ea2) (w 0x1142cc8021008e 0x19449580c514b6 0x5c02e872f00d6 0x1c4402e80650e5e)))) (q (q (q (w 0x1cf403f86ce802f 0x28dc023c75b0ece 0x1c4456880210b32 0x250200bc065002e) (w 0x43b186cf04e6 0x1b3c40b8af680d7 0xe400c800080ff 0x5c01084b3027e)) (q (w 0x1fa00cc05d0102 0x5bc397801901c6 0x66388801700ba 0xe8c4f480590279) (w 0x4fc526847b06ae 0x84040802b0966 0x1c44139807e8057 0x640b7802b0002))) (q (q (w 0x5c397805d00ca 0x16640238710802f 0x2b440328021146e 0x1cca00bc061002e) (w 0x1c1c398872d0096 0x2b0c30840198d8a 0x1134214877f00a2 0x2d8c01186f50d9a)) (q (w 0xaec15e86370352 0x1f8c3c185df001e 0x188c31285e70c2e 0x642c2823b0f4a) (w 0x120c394400f9256 0x8e37686c50e56 0x2804214829912ad 0x51c00a8235046e))))) (q (q (q (q (w 0x28ec153800708c2 0x1be438986d10ed6 0x1944958019001e 0x6c2cc8005018a) (w 0x33c06540078042 0x1ccc00881a906be 0x1b14383872b0e5a 0x7a007c92b0dda)) (q (w 0x13c0d180770a0e 0x4601080450002 0x244436c804f1319 0x20bc00887150d56) (w 0x24010801b000a 0x3b430b81648023 0x1b0437586f50df6 0x2174258800f0022))) (q (q (w 0x1c2c2847f023a 0x24ac06284df000a 0x296c01080170036 0xd92007c06508f2) (w 0xec008c0710ce2 0x1b43b3875304e6 0x1401080010eb6 0x1c2c241870c802b)) (q (w 0x8c37b80150d86 0x3142c28a5b001e 0x3e010801b00ca 0x1ec02480a902b1) (w 0x2ac0c68053024e 0x20840a6838907a2 0x12cc473847b02b6 0x4e426f89a1023a)))) (q (q (q (w 0x5c010800f02ba 0x560038065018a 0x84367802f0ecd 0x5426e835f0e22) (w 0x314032800f02ba 0x8400b801b000e 0x15c3b140078b32 0x39a007c6cf000a)) (q (w 0x8d43c187dd08c2 0x1dfc2f480270c6e 0x564bc8a050196 0x1d4c3df807907a1) (w 0x1d401e861b06be 0x1184139806911ee 0x1d9c3678001002a 0x8400d8005001e))) (q (q (w 0x24ac00385850e22 0x6c03280c50e5e 0x1e37b8021002e 0x1c443678aa30ec5) (w 0x1cbc0358004801f 0x2cc47289da802b 0x4cc07684610fae 0x1d9c036849b075e)) (q (w 0x5142d681170c2e 0x2bdc074831b0576 0x9cc00280450236 0x8400080f10176) (w 0x19449580070d9e 0x1cbc01080170036 0x1c4200ac015018a 0x5600a80210036)))))))) (q (q (q (q (q (w 0x224536804d096d 0x94016800f029e 0x9cc03b81ab01d2 0x1b3c00080810012) (w 0x194003800515a2 0x1cbc01080170036 0x8400d8711002a 0x1d9a007c003000f)) (q (w 0x2bf42f486cf00aa 0x19439e8673000a 0x1bdc00381610e22 0x5e00e8006802b) (w 0x1a4279803d0ec5 0xb640d480cb10a6 0x3c3b386cf0eb6 0x5c0628015000a))) (q (q (w 0x58438886f700ca 0x5ec0074015800e 0x262003c007002a 0x134403386710b3a) (w 0x18da007c45b0b36 0x1dfc40d801585aa 0x58c01986a4802f 0xd2a00cc6b313e2)) (q (w 0x9cc11d801d90da 0x1d9c000876305aa 0x8e0758adc803f 0x185c3df83650389) (w 0x9cc47b845b0c36 0x1d9c000875305aa 0x9e0c58afc804b 0x1f401380151185)))) (q (q (q (w 0xec22d8010802b 0x1cec54d87410e72 0x140008273002a 0x2452008c0f50042) (w 0x19743df8a010276 0x7430d81150476 0xb5422d88f715c6 0x9cc07a80050ece)) (q (w 0x8cc00b40278002 0xdac043852d0062 0x68c42e84b10a0e 0x1dc0138045023a) (w 0x137c0108001009e 0x5e00480f5000a 0x24d40a180870ea9 0x45413980770f96))) (q (q (w 0x20bc4de80010d6a 0x2400b89ef0cae 0x1407a872f0022 0x1c4403280c50042) (w 0x1afc1af80128023 0x20bc03a8a050e86 0x116c1398035001e 0x1d4c3ad884b003e)) (q (w 0x1cbc07a87670002 0x3140088711000a 0x94397401180ca 0x44568871100ca) (w 0x46010801b0dee 0x32009c17f000d 0x1abc0d4806f01ea 0x9cc00287070e5a))))) (q (q (q (q (w 0x31400381870002 0x35c540400d8022 0x114c23587cb016a 0x3d400a80230086) (w 0x61c0008273000a 0x314010800d000e 0x1c4400884b300ca 0x64037800a802f)) (q (w 0x1c4406d80f50ece 0x314006801700da 0x1c00281870026 0xf439e400d8022) (w 0x3d4005801500d2 0x1d9c42589350ec6 0x3143ad81a900ca 0x1400687110e5e))) (q (q (w 0x1bdc00082730022 0x18a005c0210036 0x19c402084d3072e 0x3611d80370c9a) (w 0x1d4a008c0fd0355 0x38400e400d801a 0x1cc09e86ab02c6 0x4139800d00d2)) (q (w 0x4408c400d8476 0x8400280810012 0x5a40034009800e 0x2c0b880068023) (w 0x1d0454d88b28027 0x3406f8766802b 0x9cc0148711002a 0x2c406872f0002)))) (q (q (q (w 0x19400982af018a 0x9cc459400d800a 0x43b3806d0e22 0x340048091002b) (w 0x2c0328013055e 0x1eaa006c0c5000a 0x1ccc1ee88f90d42 0x1cac39686af0e4e)) (q (w 0x185c31b82be802f 0x1fec31187ef08b6 0x16c3ab40199616 0x38411980190e1a) (w 0x5140b3831b0b26 0x53c02f80590936 0x20405d87ff02a6 0x5c006800b0042))) (q (q (w 0x14062801300ca 0xfa000c00104e6 0x1d4c371823901aa 0x1d9c39e8711002a) (w 0x5c00580110002 0x14062801300ca 0x212c00787688003 0x1d9c3a9872f0e22)) (q (w 0x52000c0650002 0x2c6400480911636 0x3140058021000a 0x1c0ba80010026) (w 0x6010801b0016 0x1c00081890006 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h59 h61 h80 h95 h107 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u43 := (R (R (R Z4119 u53 53) u107 107) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1103 82),Z2053,Z3521⟩,⟨Z331,Z1273,(R u61 Z2282 61),Z3826⟩,⟨Z546,Z1447,Z2680,(R (R Z4029 u53 53) u117 117)⟩,⟨(R u80 Z817 80),(R u34 Z1813 34),(R u123 Z3101 123),(R u80 Z817 80)⟩⟩,⟨⟨(R u65 Z116 65),Z1158,(R (R Z2116 u97 97) u107 107),Z3613⟩,⟨Z363,(R u82 Z1322 82),Z2332,Z3881⟩,⟨Z633,Z1512,Z2897,Z4062⟩,⟨(R u82 Z910 82),Z1893,Z3220,(R u82 Z910 82)⟩⟩,⟨⟨Z184,Z1197,(R u98 Z2160 98),Z3661⟩,⟨(R u65 Z437 65),(R u123 Z1371 123),Z2369,Z3919⟩,⟨Z664,Z1547,Z2948,Z4112⟩,⟨Z970,(R (R Z1979 u47 47) u55 55),Z3325,Z970⟩⟩,⟨⟨Z262,Z1225,(R u43 Z2233 43),Z3741⟩,⟨Z512,Z1421,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3952⟩,⟨(R u80 Z751 80),(R u43 Z1751 43),(R Z3016 u114 114),Z4156⟩,⟨Z1021,Z2025,Z3437,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1113 82),Z2064,Z3542⟩,⟨Z335,(R Z1285 u81 81),Z2307,Z3831⟩,⟨(R Z563 u107 107),Z1478,Z2693,Z4038⟩,⟨(R u80 Z822 80),(R u98 Z1827 98),Z3112,(R u80 Z822 80)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3618⟩,⟨(R u80 Z384 80),(R u82 Z1329 82),Z2344,Z3900⟩,⟨Z648,Z1527,(R (R Z2907 u119 119) u128 128),Z4069⟩,⟨Z935,(R u34 Z1916 34),(R (R Z3224 u125 125) u128 128),Z935⟩⟩,⟨⟨(R Z190 u66 66),Z1210,(R u43 Z2179 43),Z3684⟩,⟨(R u65 Z446 65),(R Z1388 u95 95),Z2377,Z3930⟩,⟨Z677,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2968,(R (R Z4128 u53 53) u117 117)⟩,⟨(R u18 Z981 18),Z1988,Z3335,(R u18 Z981 18)⟩⟩,⟨⟨Z300,Z1229,Z2261,Z3760⟩,⟨(R u43 Z522 43),Z1427,(R (R Z2616 u55 55) u59 59),Z3960⟩,⟨(R u80 Z804 80),Z1778,(R u127 (R u123 Z3051 123) 127),(R (R Z4161 u53 53) u117 117)⟩,⟨Z1052,Z2031,Z3463,Z1052⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1126,(R u43 Z2077 43),Z3560⟩,⟨Z342,(R u18 Z1293 18),(R (R Z2323 u111 111) u125 125),Z3854⟩,⟨(R Z590 u16 16),(R (R Z1495 u95 95) u125 125),Z2794,(R (R Z4045 u53 53) u117 117)⟩,⟨(R u80 Z826 80),(R u98 Z1837 98),(R u63 (R u61 Z3128 61) 63),(R u80 Z826 80)⟩⟩,⟨⟨Z139,(R (R Z1181 u95 95) u119 119),(R u34 Z2135 34),Z3633⟩,⟨(R u1 Z411 1),Z1337,Z2357,Z3906⟩,⟨Z653,Z1532,Z2912,Z4075⟩,⟨Z949,(R u98 Z1937 98),(R Z3228 u125 125),Z949⟩⟩,⟨⟨(R u1 Z211 1),Z1214,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3697⟩,⟨(R u65 Z452 65),Z1399,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3936⟩,⟨(R u80 Z701 80),(R (R Z1654 u95 95) u128 128),Z2992,Z4135⟩,⟨(R u82 Z997 82),(R (R Z2009 u111 111) u119 119),Z3357,(R u82 Z997 82)⟩⟩,⟨⟨Z309,Z1234,Z2267,Z3764⟩,⟨Z529,Z1433,Z2647,Z3971⟩,⟨(R u80 Z808 80),(R (R Z1794 u97 97) u107 107),(R u123 (R Z3068 u107 107) 123),(R u80 Z808 80)⟩,⟨(R (R Z1072 u81 81) u117 117),Z2041,Z3488,(R (R Z1072 u81 81) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1153 u31 31) u55 55),Z2097,Z3575⟩,⟨Z346,(R u18 Z1306 18),(R (R Z2328 u111 111) u125 125),Z3863⟩,⟨Z620,(R (R Z1499 u95 95) u125 125),Z2859,Z4050⟩,⟨(R u18 Z894 18),Z1854,Z3177,(R u18 Z894 18)⟩⟩,⟨⟨Z173,Z1190,(R u98 Z2151 98),Z3641⟩,⟨(R u1 Z421 1),(R (R Z1363 u31 31) u59 59),Z2363,(R (R Z3913 u53 53) u117 117)⟩,⟨Z658,Z1539,(R u61 Z2929 61),Z4105⟩,⟨Z962,(R u98 Z1948 98),Z3320,Z962⟩⟩,⟨⟨(R u65 Z233 65),Z1218,(R u43 Z2228 43),Z3719⟩,⟨(R Z484 u2 2),Z1404,(R u80 Z2476 80),Z3945⟩,⟨Z735,(R u98 Z1736 98),Z3004,Z4140⟩,⟨(R u82 Z1008 82),Z2016,Z3399,(R u82 Z1008 82)⟩⟩,⟨⟨Z317,(R Z1260 u17 17),(R Z2272 u107 107),Z3789⟩,⟨Z539,Z1439,(R Z2670 u50 50),Z3977⟩,⟨(R u80 Z812 80),(R u34 Z1802 34),(R (R Z3093 u59 59) u64 64),(R u80 Z812 80)⟩,⟨(R u18 Z1081 18),Z2045,Z3496,(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1107 82),Z2054,Z3536⟩,⟨Z332,Z1274,(R u61 Z2286 61),Z3828⟩,⟨Z555,(R u61 Z1454 61),Z2690,Z4030⟩,⟨(R u80 Z819 80),(R u34 Z1814 34),(R u123 Z3105 123),(R u80 Z819 80)⟩⟩,⟨⟨(R u65 Z117 65),Z1161,Z2117,Z3614⟩,⟨(R Z374 u16 16),(R u82 Z1323 82),Z2333,Z3895⟩,⟨Z634,Z1514,Z2898,Z4063⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1901 u97 97) u117 117),Z3221,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z185,Z1199,(R u98 Z2163 98),Z3670⟩,⟨(R u65 Z440 65),Z1381,Z2371,Z3923⟩,⟨Z666,Z1552,(R u123 Z2954 123),Z4113⟩,⟨(R u18 Z971 18),(R (R Z1982 u47 47) u55 55),Z3327,(R u18 Z971 18)⟩⟩,⟨⟨(R Z295 u66 66),Z1226,Z2235,Z3745⟩,⟨Z513,Z1423,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R (R Z3956 u53 53) u117 117)⟩,⟨(R u80 Z752 80),(R u43 Z1763 43),(R Z3017 u114 114),(R (R Z4158 u53 53) u117 117)⟩,⟨Z1023,Z2026,Z3439,Z1023⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1115 82),(R u43 Z2067 43),Z3543⟩,⟨Z336,(R Z1287 u81 81),Z2309,Z3832⟩,⟨(R Z564 u107 107),Z1479,(R Z2697 u114 114),Z4040⟩,⟨(R u80 Z823 80),(R u98 Z1828 98),(R Z3123 u128 128),(R u80 Z823 80)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1178 u119 119),(R u34 Z2128 34),Z3619⟩,⟨(R u80 Z387 80),(R u82 Z1331 82),Z2345,Z3901⟩,⟨Z650,Z1528,(R (R Z2909 u119 119) u128 128),Z4070⟩,⟨(R Z938 u17 17),(R u34 Z1922 34),(R (R Z3225 u125 125) u128 128),(R Z938 u17 17)⟩⟩,⟨⟨Z194,Z1211,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3686⟩,⟨(R u65 Z447 65),Z1394,Z2381,Z3931⟩,⟨Z678,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2969,Z4129⟩,⟨(R u18 Z983 18),(R (R Z2005 u111 111) u119 119),Z3337,(R u18 Z983 18)⟩⟩,⟨⟨Z302,Z1231,Z2262,Z3761⟩,⟨Z524,Z1428,(R (R Z2619 u55 55) u59 59),Z3964⟩,⟨(R u80 Z805 80),Z1779,(R u127 (R u123 Z3055 123) 127),Z4163⟩,⟨Z1057,Z2034,Z3464,Z1057⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1129,(R u43 Z2080 43),Z3561⟩,⟨Z343,(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3858⟩,⟨Z615,(R (R Z1496 u95 95) u125 125),Z2799,Z4046⟩,⟨(R u80 Z827 80),(R u98 Z1839 98),(R u63 (R u61 Z3136 61) 63),(R u80 Z827 80)⟩⟩,⟨⟨Z141,Z1182,(R u34 Z2137 34),Z3635⟩,⟨(R u1 Z414 1),Z1341,Z2358,Z3908⟩,⟨Z654,Z1533,(R u61 Z2917 61),Z4077⟩,⟨Z950,(R u98 Z1938 98),Z3317,Z950⟩⟩,⟨⟨(R u65 Z227 65),Z1215,Z2223,Z3703⟩,⟨Z455,Z1400,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3938⟩,⟨(R u80 Z713 80),(R u34 Z1723 34),Z2997,(R (R Z4136 u53 53) u117 117)⟩,⟨(R u82 Z998 82),(R (R Z2010 u111 111) u119 119),Z3359,(R u82 Z998 82)⟩⟩,⟨⟨Z310,Z1235,Z2268,Z3774⟩,⟨(R u43 Z530 43),Z1436,Z2652,Z3972⟩,⟨(R u80 Z809 80),(R (R Z1796 u97 97) u107 107),Z3071,(R u80 Z809 80)⟩,⟨(R (R Z1074 u81 81) u117 117),Z2042,Z3489,(R (R Z1074 u81 81) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1154 u31 31) u55 55),Z2109,Z3578⟩,⟨Z347,Z1311,Z2329,Z3864⟩,⟨Z621,Z1500,(R (R Z2881 u55 55) u64 64),Z4055⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1877 u33 33) u53 53),(R u61 Z3183 61),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z174,Z1191,(R u98 Z2152 98),Z3642⟩,⟨(R u1 Z423 1),(R (R Z1364 u31 31) u59 59),Z2364,Z3914⟩,⟨Z659,Z1541,(R u61 Z2931 61),Z4108⟩,⟨(R Z964 u81 81),(R u98 Z1950 98),Z3321,(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),Z1222,(R u43 Z2229 43),Z3721⟩,⟨(R Z507 u66 66),Z1407,(R (R Z2482 u111 111) u128 128),Z3946⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1739 98),Z3010,(R (R Z4153 u53 53) u117 117)⟩,⟨(R u82 Z1009 82),Z2019,Z3418,(R u82 Z1009 82)⟩⟩,⟨⟨Z318,Z1262,(R Z2273 u107 107),Z3794⟩,⟨Z541,Z1440,(R Z2671 u50 50),Z3979⟩,⟨(R u80 Z813 80),(R u34 Z1803 34),(R (R Z3094 u59 59) u64 64),(R u80 Z813 80)⟩,⟨(R u18 Z1082 18),Z2046,Z3500,(R u18 Z1082 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1108 82),Z2056,Z3539⟩,⟨Z333,Z1280,(R u61 Z2295 61),Z3829⟩,⟨(R Z561 u107 107),(R u61 Z1457 61),Z2691,Z4034⟩,⟨(R u80 Z820 80),(R u34 Z1815 34),(R u123 Z3106 123),(R u80 Z820 80)⟩⟩,⟨⟨(R u65 Z125 65),Z1167,(R u34 Z2119 34),Z3616⟩,⟨(R Z377 u16 16),(R u82 Z1325 82),Z2338,Z3896⟩,⟨Z643,Z1516,Z2901,Z4064⟩,⟨Z917,(R (R Z1903 u97 97) u117 117),Z3222,Z917⟩⟩,⟨⟨Z187,Z1200,Z2166,Z3680⟩,⟨(R u65 Z441 65),(R u123 Z1382 123),Z2374,Z3925⟩,⟨Z671,Z1606,(R Z2963 u125 125),Z4124⟩,⟨(R u18 Z972 18),(R (R Z1983 u47 47) u55 55),Z3328,(R u18 Z972 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1227,Z2240,Z3756⟩,⟨Z518,Z1424,Z2604,Z3957⟩,⟨Z761,(R u43 Z1764 43),(R u127 (R u123 Z3045 123) 127),(R (R Z4159 u53 53) u117 117)⟩,⟨(R (R Z1048 u17 17) u53 53),Z2028,Z3445,(R (R Z1048 u17 17) u53 53)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1120 82),(R u43 Z2068 43),Z3553⟩,⟨Z340,Z1288,Z2311,Z3848⟩,⟨Z565,Z1481,Z2753,Z4041⟩,⟨(R u80 Z824 80),(R u98 Z1829 98),(R u63 (R u61 Z3125 61) 63),(R u80 Z824 80)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1179 u95 95) u119 119),(R u34 Z2131 34),Z3620⟩,⟨Z402,(R u82 Z1332 82),Z2354,Z3902⟩,⟨Z651,Z1529,(R (R Z2910 u119 119) u128 128),Z4073⟩,⟨(R Z940 u17 17),(R u98 Z1932 98),(R (R Z3226 u125 125) u128 128),(R Z940 u17 17)⟩⟩,⟨⟨(R u1 Z205 1),Z1212,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3688⟩,⟨(R u65 Z449 65),Z1395,Z2435,Z3934⟩,⟨Z679,Z1643,Z2981,Z4130⟩,⟨(R u18 Z985 18),(R Z2006 u111 111),Z3339,(R u18 Z985 18)⟩⟩,⟨⟨Z305,Z1232,Z2265,Z3762⟩,⟨(R u43 Z525 43),Z1430,(R u123 Z2640 123),Z3966⟩,⟨(R u80 Z806 80),Z1782,(R u127 (R u123 Z3057 123) 127),Z4167⟩,⟨Z1063,Z2039,Z3465,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1135,(R Z2089 u33 33),Z3566⟩,⟨Z344,(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),Z3860⟩,⟨Z618,(R (R Z1497 u95 95) u125 125),(R (R Z2802 u114 114) u117 117),Z4048⟩,⟨(R u80 Z829 80),Z1850,(R u63 (R u61 Z3137 61) 63),(R u80 Z829 80)⟩⟩,⟨⟨(R Z165 u2 2),Z1184,(R u98 Z2145 98),Z3637⟩,⟨(R u1 Z417 1),Z1349,Z2361,Z3909⟩,⟨Z656,Z1535,(R u61 Z2918 61),Z4078⟩,⟨Z951,(R u98 Z1942 98),Z3318,Z951⟩⟩,⟨⟨(R u65 Z231 65),Z1216,(R u43 Z2224 43),Z3706⟩,⟨Z471,Z1401,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3940⟩,⟨Z722,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2998,Z4137⟩,⟨(R u82 Z1000 82),Z2011,Z3395,(R u82 Z1000 82)⟩⟩,⟨⟨Z314,Z1248,Z2269,Z3784⟩,⟨(R u43 Z531 43),Z1437,Z2655,Z3975⟩,⟨(R u80 Z810 80),Z1799,Z3086,(R u80 Z810 80)⟩,⟨(R (R Z1075 u81 81) u117 117),Z2043,Z3493,(R (R Z1075 u81 81) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1155 u31 31) u55 55),(R (R Z2112 u97 97) u107 107),Z3579⟩,⟨Z348,(R u82 Z1316 82),Z2330,Z3866⟩,⟨Z622,Z1503,(R (R Z2883 u55 55) u64 64),Z4056⟩,⟨(R u82 Z906 82),Z1880,(R u61 Z3184 61),(R u82 Z906 82)⟩⟩,⟨⟨Z175,Z1192,(R u98 Z2154 98),Z3649⟩,⟨(R u1 Z424 1),(R (R Z1366 u31 31) u59 59),Z2365,Z3916⟩,⟨Z660,Z1545,(R u123 Z2941 123),(R (R Z4109 u53 53) u117 117)⟩,⟨(R Z966 u81 81),Z1958,Z3323,(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),Z1223,(R u43 Z2230 43),Z3722⟩,⟨(R Z509 u66 66),Z1412,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3949⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3013 u114 114),Z4154⟩,⟨(R u82 Z1010 82),Z2020,Z3432,(R u82 Z1010 82)⟩⟩,⟨⟨Z320,Z1267,(R Z2274 u107 107),Z3799⟩,⟨Z543,Z1442,Z2678,Z4017⟩,⟨(R u80 Z815 80),(R u34 Z1811 34),(R (R Z3096 u59 59) u64 64),(R u80 Z815 80)⟩,⟨(R u18 Z1087 18),Z2047,Z3505,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1109 82),Z2057,Z3540⟩,⟨Z334,(R Z1282 u81 81),(R Z2298 u47 47),Z3830⟩,⟨(R Z562 u107 107),(R u61 Z1466 61),Z2692,Z4035⟩,⟨(R u80 Z821 80),(R u98 Z1826 98),Z3111,(R u80 Z821 80)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1176 u95 95),(R u34 Z2122 34),Z3617⟩,⟨(R Z378 u16 16),(R u82 Z1328 82),Z2342,Z3897⟩,⟨Z647,Z1525,(R (R Z2906 u119 119) u128 128),Z4067⟩,⟨Z922,Z1905,Z3223,Z922⟩⟩,⟨⟨(R Z188 u66 66),Z1202,(R u43 Z2172 43),Z3683⟩,⟨(R u65 Z443 65),(R u123 Z1383 123),Z2375,Z3928⟩,⟨Z676,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2965,Z4127⟩,⟨(R u18 Z973 18),(R (R Z1984 u47 47) u55 55),Z3333,(R u18 Z973 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1228,Z2242,Z3758⟩,⟨(R u43 Z519 43),Z1425,(R (R Z2615 u55 55) u59 59),Z3959⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1769 u33 33),(R u127 (R u123 Z3049 123) 127),(R (R Z4160 u53 53) u117 117)⟩,⟨Z1051,Z2029,Z3460,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1121 82),(R u43 Z2076 43),Z3559⟩,⟨Z341,(R u18 Z1290 18),Z2320,Z3849⟩,⟨(R Z588 u16 16),Z1490,Z2793,Z4044⟩,⟨(R u80 Z825 80),(R u98 Z1836 98),(R u63 (R u61 Z3127 61) 63),(R u80 Z825 80)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1180 u95 95) u119 119),(R u34 Z2134 34),Z3632⟩,⟨Z406,(R u82 Z1334 82),Z2356,Z3903⟩,⟨Z652,Z1530,(R Z2911 u128 128),(R (R Z4074 u53 53) u117 117)⟩,⟨Z948,(R u98 Z1936 98),(R (R Z3227 u125 125) u128 128),Z948⟩⟩,⟨⟨(R u1 Z207 1),Z1213,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3690⟩,⟨(R u65 Z450 65),Z1398,(R (R Z2457 u16 16) u47 47),(R (R Z3935 u53 53) u117 117)⟩,⟨Z690,(R u80 Z1649 80),(R Z2990 u50 50),Z4131⟩,⟨(R u18 Z986 18),(R (R Z2008 u111 111) u119 119),Z3352,(R u18 Z986 18)⟩⟩,⟨⟨Z308,Z1233,Z2266,Z3763⟩,⟨(R u43 Z528 43),Z1432,(R Z2643 u119 119),Z3969⟩,⟨(R u80 Z807 80),Z1791,(R u127 (R u123 Z3062 123) 127),(R u80 Z807 80)⟩,⟨(R (R Z1071 u81 81) u117 117),Z2040,Z3467,(R (R Z1071 u81 81) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1151 u31 31) u55 55),Z2096,Z3572⟩,⟨Z345,(R u18 Z1303 18),(R Z2327 u125 125),Z3861⟩,⟨Z619,(R Z1498 u125 125),(R (R Z2804 u114 114) u117 117),Z4049⟩,⟨(R u18 Z891 18),Z1852,(R u63 (R u61 Z3140 61) 63),(R u18 Z891 18)⟩⟩,⟨⟨Z172,Z1187,(R u98 Z2148 98),Z3639⟩,⟨(R u1 Z420 1),Z1355,Z2362,Z3912⟩,⟨Z657,Z1536,(R u61 Z2919 61),Z4104⟩,⟨Z960,(R u98 Z1943 98),Z3319,Z960⟩⟩,⟨⟨(R u65 Z232 65),Z1217,(R u43 Z2226 43),Z3716⟩,⟨Z472,Z1403,(R u80 Z2474 80),Z3944⟩,⟨Z724,(R u98 Z1735 98),Z3003,Z4139⟩,⟨(R u82 Z1007 82),Z2013,Z3397,(R u82 Z1007 82)⟩⟩,⟨⟨Z315,Z1251,(R Z2270 u107 107),Z3787⟩,⟨(R u43 Z532 43),Z1438,Z2656,(R (R Z3976 u53 53) u117 117)⟩,⟨(R u80 Z811 80),(R u34 Z1800 34),(R (R Z3092 u59 59) u64 64),(R u80 Z811 80)⟩,⟨Z1076,Z2044,Z3495,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1156,(R (R Z2114 u97 97) u107 107),Z3602⟩,⟨Z349,(R u82 Z1319 82),Z2331,Z3868⟩,⟨Z632,Z1504,(R (R Z2884 u55 55) u64 64),(R (R Z4060 u53 53) u117 117)⟩,⟨(R u82 Z907 82),Z1887,(R u61 Z3187 61),(R u82 Z907 82)⟩⟩,⟨⟨Z176,Z1196,(R u98 Z2157 98),Z3651⟩,⟨(R u1 Z426 1),(R (R Z1367 u31 31) u59 59),Z2367,Z3917⟩,⟨Z663,Z1546,(R u123 Z2942 123),Z4110⟩,⟨(R Z967 u81 81),Z1965,Z3324,(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),Z1224,(R u43 Z2231 43),Z3724⟩,⟨(R Z510 u66 66),Z1413,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3951⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1746,(R Z3015 u114 114),Z4155⟩,⟨(R u82 Z1011 82),Z2021,Z3434,(R u82 Z1011 82)⟩⟩,⟨⟨Z330,Z1268,Z2276,Z3823⟩,⟨Z544,Z1444,Z2679,Z4019⟩,⟨(R u80 Z816 80),(R u34 Z1812 34),(R u123 Z3100 123),(R u80 Z816 80)⟩,⟨(R u18 Z1095 18),Z2051,Z3506,(R u18 Z1095 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
