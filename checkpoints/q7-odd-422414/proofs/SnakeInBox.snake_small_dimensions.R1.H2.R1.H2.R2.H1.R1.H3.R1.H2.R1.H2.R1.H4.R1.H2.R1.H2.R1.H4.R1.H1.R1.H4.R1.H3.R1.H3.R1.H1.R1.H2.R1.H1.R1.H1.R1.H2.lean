import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1753118) (lf 155655) (lf 155655)) (lf 15906250925) (lf 14430126230) (lf 8255266907)) (node (node (lf 43432789794823) (lf 13825065018) (lf 43432789794823) (lf 43432789794823)) (lf 65424633159703) (lf 6376087631) (lf 3375405)) (node (node (lf 828746454143238280) (lf 136355146301546) (lf 828746454143238280) (lf 828746454143238280)) (lf 1736908) (lf 1925227) (lf 3473761)) (node (lf 1859747) (lf 114363102478534) (lf 111830139851395168316571698) (lf 83572547584016))) (node (node (node (lf 13355786375) (lf 1335363) (lf 13355786375) (lf 13355786375)) (lf 62125695688745) (lf 104576584825608357357895706) (lf 139104597410012)) (node (node (lf 114910844559501) (lf 15704342595) (lf 114910844559501) (lf 114910844559501)) (lf 16711622825) (lf 63229100089443) (lf 3473719)) (node (lf 50031738707979) (lf 5973352521) (lf 68727060930667) (lf 3342697)) (node (lf 88858040197222780681601030) (lf 132505178595533) (lf 112434676543674628493180980) (lf 131951059927056))) (node (node (node (lf 2885902347) (lf 16643981347) (lf 2885902347) (lf 2885902347)) (lf 63225878470707) (lf 68725718605901) (lf 8657969249)) (node (node (lf 12013707411) (lf 1753189) (lf 12013707411) (lf 12013707411)) (lf 11585104750433446281242) (lf 13208400238713586335814) (lf 3178821)) (node (lf 121506572181645) (lf 120410282221707) (lf 139104396091565) (lf 3506545)) (node (lf 12416589993) (lf 63228026183699) (lf 1135043461982617780) (lf 10201374744))) (node (node (node (lf 112709673787531) (lf 16643981358) (lf 112709673787531) (lf 112709673787531)) (lf 12416622771) (lf 139103322218709) (lf 3391763)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 16980091037) (lf 66527500755017) (lf 3490127)) (node (lf 6509813789) (lf 15906480331) (lf 132507057856689) (lf 3187075)) (node (lf 128654404575394) (lf 1089990970819895442) (lf 113643749955258445950812216) (lf 119857237147676)))) (node (node (node (node (lf 1335431) (lf 15435874334) (lf 1335431) (lf 1335431)) (lf 26941189349415) (lf 66526963769429) (lf 70926889558125)) (node (node (lf 113809185431691) (lf 827450) (lf 113809185431691) (lf 113809185431691)) (lf 11437512781245968597014) (lf 53332555800657) (lf 3457327)) (node (node (lf 101165338624136) (lf 138554572243056) (lf 101165338624136) (lf 101165338624136)) (lf 12027628456416746422278) (lf 13355992207901063921706) (lf 3260771)) (node (lf 1417379) (lf 113813011087502) (lf 134156727894194) (lf 10939924496))) (node (node (node (lf 11208417415) (lf 1753251) (lf 11208417415) (lf 11208417415)) (lf 11879686289) (lf 120410684874907) (lf 1056891)) (node (node (lf 936845489248256140) (lf 14362984526) (lf 936845489248256140) (lf 936845489248256140)) (lf 33539064487979) (lf 133606435250403) (lf 3309881)) (node (lf 119857237680274) (lf 50033081294923) (lf 68727060930637) (lf 3457387)) (node (lf 126455112851618) (lf 132505178595473) (lf 136905641320629) (lf 85772107743256))) (node (node (node (lf 10403029131) (lf 442414) (lf 10403029131) (lf 10403029131)) (lf 133602810945683) (lf 68725987057741) (lf 3260675)) (node (node (lf 14161207443) (lf 16242098290) (lf 14161207443) (lf 14161207443)) (lf 33539064504349) (lf 128108608643271) (lf 3293509)) (node (lf 990878240020267148) (lf 129206509461643) (lf 1080994218401956012) (lf 3424627)) (node (lf 15637881001) (lf 120410953392339) (lf 7986896999) (lf 133051108442136))) (node (node (node (lf 112710479126669) (lf 13825065014) (lf 112710479126669) (lf 112710479126669)) (lf 12685090997) (lf 139103322218653) (lf 3440927)) (node (node (lf 30238650327047) (lf 136354475212896) (lf 30238650327047) (lf 30238650327047)) (lf 1548473) (lf 66528037642281) (lf 3293523)) (node (lf 1946361873) (lf 14027432077) (lf 132506990739632) (lf 3416479)) (node (lf 4094009387) (lf 6241853525) (lf 136905574121656) (lf 128653330300956)))) (node (node (node (node (lf 89070240874630) (lf 16643981342) (lf 89070240874630) (lf 89070240874630)) (lf 1360113478899417126) (lf 66526963769369) (lf 114852675792889672658419804)) (node (node (lf 113259362508934) (lf 16241279034) (lf 113259362508934) (lf 113259362508934)) (lf 31339772715033) (lf 106390194929471084095537232) (lf 3244337)) (node (lf 32437539397651) (lf 127007486173319) (lf 130307900334251) (lf 3408231)) (node (lf 1482925) (lf 53331750412361) (lf 2007157) (lf 9664225296))) (node (node (node (lf 92919001325703) (lf 15033720928) (lf 92919001325703) (lf 92919001325703)) (lf 16174686377) (lf 120960977551514) (lf 1007711)) (node (node (lf 1812127763) (lf 126457662455886) (lf 1812127763) (lf 1812127763)) (lf 67624059232299) (lf 827491) (lf 3473723)) (node (lf 4093878299) (lf 58829174300683) (lf 110016824881924623227781164) (lf 3244397)) (node (lf 3825541159) (lf 132506252353681) (lf 139104933028053) (lf 10200924184))) (node (node (node (lf 11476787339) (lf 1753134) (lf 11476787339) (lf 11476787339)) (lf 1482805) (lf 123709890977997) (lf 3350935)) (node (node (lf 1220629) (lf 14630559834) (lf 1220629) (lf 1220629)) (lf 68723570860061) (lf 1044962122311188646) (lf 3342663)) (node (lf 990895282651824268) (lf 1053962173263995018) (lf 70926084186217) (lf 3277173)) (node (lf 32438747504683) (lf 120410819158163) (lf 66528440393833) (lf 10469269532))) (node (node (node (lf 1171471) (lf 827446) (lf 1171471) (lf 1171471)) (lf 16443220149) (lf 8265136760400524181660) (lf 3178789)) (node (node (lf 83573018345606) (lf 16912449637) (lf 83573018345606) (lf 83573018345606)) (lf 581699) (lf 136905372803303) (lf 3391835)) (node (lf 1335331) (lf 8707854109071898132620) (lf 1085497268139327664) (lf 3539325)) (node (lf 7315365933) (lf 14295916693) (lf 136905574121656) (lf 138548935098396)))) (node (node (node (node (lf 4764917767) (lf 442403) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 51133398212635) (lf 139104664527069)) (node (node (lf 97316511015053) (lf 1753155) (lf 97316511015053) (lf 97316511015053)) (lf 12416622745) (lf 15101296848) (lf 3424565)) (node (lf 50029859659795) (lf 126458200121478) (lf 129758144315562) (lf 3539303)) (node (lf 56628540153895) (lf 62128917192781) (lf 68727329415221) (lf 123154966773776))) (node (node (node (lf 1138699) (lf 15704809578) (lf 1138699) (lf 1138699)) (lf 1466419) (lf 53332555817045) (lf 8658067569)) (node (node (lf 5570453523) (lf 136353267253326) (lf 5570453523) (lf 5570453523)) (lf 67623924949019) (lf 1892455) (lf 3277117)) (node (lf 121506572230805) (lf 120410416455883) (lf 139104127639757) (lf 3375473)) (node (lf 11879653543) (lf 1080987069898670224) (lf 1135043461982863572) (lf 113259898847256))) (node (node (node (lf 13624500363) (lf 15435874350) (lf 13624500363) (lf 13624500363)) (lf 7852204085) (lf 121510733455517) (lf 3514795)) (node (node (lf 117108525703317) (lf 133055537627226) (lf 117108525703317) (lf 117108525703317)) (lf 12685058205) (lf 1908841) (lf 3342667)) (node (lf 17044242358287) (lf 7315628109) (lf 13577380161132188991536) (lf 3375481)) (node (lf 58827831861259) (lf 133605092909203) (lf 66528306077753) (lf 10469457948))) (node (node (node (lf 43433863553039) (lf 16241279030) (lf 43433863553039) (lf 43433863553039)) (lf 31339772796951) (lf 9298167940976408625308) (lf 3309861)) (node (node (lf 84122774184073) (lf 136354877866086) (lf 84122774184073) (lf 84122774184073)) (lf 696393) (lf 1117024664621465768) (lf 3244381)) (node (lf 811043) (lf 12322848423588720590862) (lf 64329148424243) (lf 3441023)) (node (lf 11611234445) (lf 1098999269653364884) (lf 8389615675) (lf 442398))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14630469662) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906349229) (lf 118211594469526) (lf 8255266875)) (node (node (lf 43433863536647) (lf 1753146) (lf 43433863536647) (lf 43433863536647)) (lf 11437233557518980268054) (lf 6376087583) (lf 3359023)) (node (node (lf 84122707067016) (lf 138554169589866) (lf 84122707067016) (lf 84122707067016)) (lf 1630279) (lf 59930565173323) (lf 3490145)) (node (lf 368681) (lf 936862535504150670) (lf 134706483716307) (lf 85771570872336))) (node (node (node (lf 10134610055) (lf 13825064995) (lf 10134610055) (lf 10134610055)) (lf 62125695688721) (lf 104576584825607806998102042) (lf 139104597409980)) (node (node (lf 114910844559497) (lf 16107044931) (lf 114910844559497) (lf 114910844559497)) (lf 16711622809) (lf 106993846205060452603936802) (lf 3506487)) (node (lf 120407060603027) (lf 7047094345) (lf 68726792478797) (lf 3359083)) (node (lf 88859811120682653817520134) (lf 114912858316945) (lf 112434676557187076642734132) (lf 133050571571216))) (node (node (node (lf 5033385995) (lf 16644333688) (lf 5033385995) (lf 5033385995)) (lf 63225610002451) (lf 68725718605853) (lf 3162371)) (node (node (lf 14161191059) (lf 15436791910) (lf 14161191059) (lf 14161191059)) (lf 11585104750433446215706) (lf 13208400238713586335782) (lf 3195205)) (node (lf 121508719730837) (lf 129206375243915) (lf 132507057627309) (lf 3539313)) (node (lf 11879653513) (lf 12470512453668838203458) (lf 8121147507) (lf 126454038577176))) (node (node (node (lf 95118293049483) (lf 16912449582) (lf 95118293049483) (lf 95118293049483)) (lf 12685058227) (lf 123709890928797) (lf 3277079)) (node (node (lf 30238247673875) (lf 128657893703776) (lf 30238247673875) (lf 30238247673875)) (lf 139100905971869) (lf 66527500754985) (lf 3539279)) (node (lf 2080579601) (lf 13758980237) (lf 132507057660081) (lf 3219847)) (node (lf 128654337392778) (lf 1744981) (lf 113643749955258445145505848) (lf 123155772080156)))) (node (node (node (node (lf 1204363) (lf 15704342558) (lf 1204363) (lf 1204363)) (lf 26941189349391) (lf 53332287332377) (lf 70926889558077)) (node (node (lf 113809185431687) (lf 15435874362) (lf 113809185431687) (lf 113809185431687)) (lf 11437512780695877238806) (lf 6510321753) (lf 3506479)) (node (node (lf 1269787) (lf 136355683172466) (lf 1269787) (lf 1269787)) (lf 12027736542807803314182) (lf 13355992207901063725098) (lf 3309923)) (node (lf 1482915) (lf 1712209) (lf 134156727763122) (lf 9664053264))) (node (node (node (lf 13355901063) (lf 14630469667) (lf 13355901063) (lf 13355901063)) (lf 16174686381) (lf 120960977617098) (lf 1056887)) (node (node (lf 936845489248256136) (lf 119860592590926) (lf 936845489248256136) (lf 936845489248256136)) (lf 33539064487963) (lf 128658297348258) (lf 3359035)) (node (lf 119857237680266) (lf 58829174317131) (lf 68727060930605) (lf 3506539)) (node (lf 126455045701766) (lf 132506252353741) (lf 139104664576213) (lf 10200793112))) (node (node (node (lf 11476770955) (lf 475182) (lf 11476770955) (lf 11476770955)) (lf 98968060313746) (lf 68725987057693) (lf 3285391)) (node (node (lf 12013756563) (lf 16644751480) (lf 12013756563) (lf 12013756563)) (lf 68723570860085) (lf 128108608643239) (lf 3342661)) (node (lf 990895282651873428) (lf 129207314768011) (lf 1135037413930401964) (lf 3473779)) (node (lf 15637749897) (lf 133605092925651) (lf 7986896951) (lf 136349643374616))) (node (node (node (lf 112711552966797) (lf 1753142) (lf 112711552966797) (lf 112711552966797)) (lf 12416622741) (lf 139103053717661) (lf 3473695)) (node (node (lf 10256524826167014998022) (lf 138553498501216) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1548465) (lf 108807456308923179341512744) (lf 3342675)) (node (lf 6509797401) (lf 15906611405) (lf 1085497268139327664) (lf 3441021)) (node (lf 7315234859) (lf 7852466261) (lf 16712106168) (lf 131951865233436)))) (node (node (node (node (lf 1105927) (lf 16912449566) (lf 1105927) (lf 1105927)) (lf 1360113478899417102) (lf 12691900403601361141784) (lf 114852675792889672658419772)) (node (node (lf 113259295359110) (lf 16643981370) (lf 113259295359110) (lf 113259295359110)) (lf 66524279136297) (lf 15101296848) (lf 3326257)) (node (lf 32437539397643) (lf 127008023044231) (lf 129758144512202) (lf 3424615)) (node (lf 98967590600866) (lf 62128917192783) (lf 68727597867123) (lf 113259361976336))) (node (node (node (lf 92919001391241) (lf 1335397) (lf 92919001391241) (lf 92919001391241)) (lf 132503030800529) (lf 990912328639266970) (lf 974943)) (node (node (lf 5570224147) (lf 128656685744206) (lf 5570224147) (lf 5570224147)) (lf 67624059232283) (lf 860261) (lf 3506491)) (node (lf 6241624093) (lf 99739700883462732043010058) (lf 139104396091627) (lf 3309933)) (node (lf 3825606697) (lf 1080987069898670284) (lf 139104933028021) (lf 10200989720))) (node (node (node (lf 13624270987) (lf 14630469678) (lf 13624270987) (lf 13624270987)) (lf 3825639475) (lf 139103322218715) (lf 3416479)) (node (node (lf 86321931657363) (lf 126458467762266) (lf 86321931657363) (lf 86321931657363)) (lf 68723570810909) (lf 1044962122311188646) (lf 3162443)) (node (lf 2080595991) (lf 1679437) (lf 62129722695761) (lf 3309941)) (node (lf 58827831877675) (lf 133604958691475) (lf 66528440393817) (lf 10940022812))) (node (node (node (lf 25839664226315) (lf 15435874358) (lf 25839664226315) (lf 25839664226315)) (lf 16443154581) (lf 9298167940976811344028) (lf 3195173)) (node (node (lf 117657878806662) (lf 128658296356966) (lf 117657878806662) (lf 117657878806662)) (lf 614467) (lf 132506789404841) (lf 3473755)) (node (lf 319523) (lf 1695823) (lf 1990771) (lf 3359103)) (node (lf 90673421238059478307651596) (lf 16443482325) (lf 8389615731) (lf 286750)))) (node (node (node (node (lf 4765048839) (lf 1335350) (lf 4765048839) (lf 4765048839)) (lf 26941189365777) (lf 50033349713947) (lf 139104664527037)) (node (node (lf 97316511015049) (lf 14630469699) (lf 97316511015049) (lf 97316511015049)) (lf 16711622837) (lf 1843408) (lf 3359031)) (node (lf 32437673615371) (lf 5436416071) (lf 1062978719843958954) (lf 3178857)) (node (lf 30239724199943) (lf 62128917192777) (lf 68727597867093) (lf 9664503824))) (node (node (node (lf 1812062219) (lf 16107462768) (lf 1812062219) (lf 1812062219)) (lf 32439284441139) (lf 53332555817037) (lf 8658067553)) (node (node (lf 82814444134824463330082835) (lf 138552290541646) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 67623924883483) (lf 57731273482311) (lf 3309885)) (node (lf 103914386186381) (lf 129206509478091) (lf 139104127639725) (lf 3408241)) (node (lf 12416524455) (lf 1080987069898653840) (lf 1135043461982863540) (lf 14362542104))) (node (node (node (lf 7453250302387237781643) (lf 15704342574) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852236853) (lf 139103053766861) (lf 3547567)) (node (node (lf 810733705035423890) (lf 136354072559706) (lf 810733705035423890) (lf 810733705035423890)) (lf 16980091061) (lf 66528037642343) (lf 3359055)) (node (lf 10551960965571011592206) (lf 6241755149) (lf 13577380161132188794928) (lf 3408249)) (node (lf 90068884478223274941366282) (lf 133605361344659) (lf 66528305946681) (lf 10469531676))) (node (node (node (lf 25840603750411) (lf 16643981366) (lf 25840603750411) (lf 25840603750411)) (lf 30239992635415) (lf 6510338139) (lf 3326245)) (node (node (lf 101715094462613) (lf 138553901154406) (lf 101715094462613) (lf 101715094462613)) (lf 696397) (lf 131957033582760) (lf 3318163)) (node (lf 1368227) (lf 12322848423038629232654) (lf 111830139851395719213367378) (lf 3473791)) (node (lf 15906218155) (lf 118211661586583) (lf 8255332459) (lf 475166))))) (node (node (node (node (node (lf 1138823) (lf 15033171998) (lf 1138823) (lf 1138823)) (lf 15906218125) (lf 14430027926) (lf 8255135803)) (node (node (lf 43433863667727) (lf 14630469690) (lf 43433863667727) (lf 43433863667727)) (lf 11437512781245968695334) (lf 6375989279) (lf 3408175)) (node (node (lf 101165338640532) (lf 133057014022256) (lf 101165338640532) (lf 101165338640532)) (lf 56630151028807) (lf 59930564976683) (lf 3514795)) (node (lf 10773348927599370633250) (lf 114363102478478) (lf 134706483716275) (lf 9663922192))) (node (node (node (lf 11208351879) (lf 13825761358) (lf 11208351879) (lf 11208351879)) (lf 11215841098488869093392) (lf 121510733439179) (lf 139104597278908)) (node (node (lf 792713258540826760) (lf 16241279043) (lf 792713258540826760) (lf 792713258540826760)) (lf 136901614182553) (lf 106994141352965631956762658) (lf 3522871)) (node (lf 120407060603019) (lf 7047159881) (lf 68726792478765) (lf 3391851)) (node (lf 127004935774343) (lf 132506252353743) (lf 139104933028083) (lf 136349106503696))) (node (node (node (lf 5033517067) (lf 16912449571) (lf 5033517067) (lf 5033517067)) (lf 92487031301390908245950482) (lf 68725987057749) (lf 3187075)) (node (node (lf 10403111059) (lf 15705227370) (lf 10403111059) (lf 10403111059)) (lf 11585104749883086422042) (lf 13208400238713586106406) (lf 3227973)) (node (lf 121508719730829) (lf 129207314800843) (lf 139104127393965) (lf 3359091)) (node (lf 15637815465) (lf 12470404363979179180050) (lf 8121147495) (lf 128653061865496))) (node (node (node (lf 112710479093899) (lf 475190) (lf 112710479093899) (lf 112710479093899)) (lf 12148170901) (lf 139103322218701) (lf 3293463)) (node (node (lf 30238650343447) (lf 131956428636256) (lf 30238650343447) (lf 30238650343447)) (lf 139100905906333) (lf 57731273269289) (lf 3162451)) (node (lf 6509813785) (lf 14832771277) (lf 132506789224625) (lf 3375485)) (node (lf 1417261) (lf 5973385299) (lf 136905641238713) (lf 10469810204)))) (node (node (node (node (lf 1335435) (lf 16107044894) (lf 1335435) (lf 1335435)) (lf 26941189316623) (lf 66526963769417) (lf 68727329366109)) (node (node (lf 79174434898054) (lf 15704342586) (lf 79174434898054) (lf 79174434898054)) (lf 1515577) (lf 6510321745) (lf 3522863)) (node (node (lf 32437673631771) (lf 138554706460786) (lf 32437673631771) (lf 32437673631771)) (lf 127008023109831) (lf 13355992207350703931434) (lf 3342691)) (node (lf 1417385) (lf 53331750412365) (lf 1099011914909499570) (lf 9664118800))) (node (node (node (lf 13356032135) (lf 14631067738) (lf 13356032135) (lf 13356032135)) (lf 132503030833297) (lf 990912328639266970) (lf 1056863)) (node (node (lf 936845489248239752) (lf 123159127523406) (lf 936845489248239752) (lf 936845489248239752)) (lf 67624059232307) (lf 133056343859362) (lf 3391803)) (node (lf 119857170497674) (lf 58829979639883) (lf 110016382146554406048989228) (lf 3539307)) (node (lf 1384489) (lf 123709085556881) (lf 139104664576181) (lf 10200834072))) (node (node (node (lf 13624254603) (lf 548910) (lf 13624254603) (lf 13624254603)) (lf 133052988022946) (lf 105181121517887267174711324) (lf 3293443)) (node (node (lf 14161240211) (lf 16913186940) (lf 14161240211) (lf 14161240211)) (lf 33539064438813) (lf 127558852821190) (lf 3162439)) (node (lf 990895282651873420) (lf 981897982156300426) (lf 1135039063399170220) (lf 3506547)) (node (lf 8560118009301034123400) (lf 118211795902611) (lf 7986798647) (lf 138548666662936))) (node (node (node (lf 918828891648401546) (lf 14630469686) (lf 918828891648401546) (lf 918828891648401546)) (lf 16443187381) (lf 139103053652125) (lf 3490079)) (node (node (lf 118207768879251) (lf 15704342629) (lf 118207768879251) (lf 118207768879251)) (lf 1515697) (lf 108807751456828358694338600) (lf 3178841)) (node (lf 6509797393) (lf 14832738445) (lf 132506990543024) (lf 3473789)) (node (lf 4094042157) (lf 14832804051) (lf 136905574121656) (lf 133051376877596)))) (node (node (node (node (lf 1543626759) (lf 376867) (lf 1543626759) (lf 1543626759)) (lf 1360113478899384334) (lf 1794139) (lf 114852675792889672658288700)) (node (node (lf 3288473615) (lf 16912449594) (lf 3288473615) (lf 3288473615)) (lf 66524279136281) (lf 15101296848) (lf 3162419)) (node (lf 50031738724379) (lf 117661570228358) (lf 129758144512170) (lf 3457383)) (node (lf 1368103) (lf 53331750412305) (lf 66528306159701) (lf 14362476560))) (node (node (node (lf 92368641532038) (lf 15436374118) (lf 92368641532038) (lf 92368641532038)) (lf 16174686353) (lf 120410617757850) (lf 1720445434587955294)) (node (node (lf 3422773267) (lf 131955220676686) (lf 3422773267) (lf 3422773267)) (lf 32439015923739) (lf 893029) (lf 3522875)) (node (lf 86322065875085) (lf 99740291179273090748661770) (lf 132507057873101) (lf 3342701)) (node (lf 7046832169) (lf 1008921229322190992) (lf 136905641074869) (lf 10201022488))) (node (node (node (lf 11476885643) (lf 15033172014) (lf 11476885643) (lf 11476885643)) (lf 4094074931) (lf 123709890977949) (lf 3449251)) (node (node (lf 117108257235091) (lf 128657491050586) (lf 117108257235091) (lf 117108257235091)) (lf 11658617006051033448476) (lf 127558852591782) (lf 3244363)) (node (lf 2080595983) (lf 6241755211) (lf 62129722695729) (lf 3342709)) (node (lf 32438747488267) (lf 133605361377491) (lf 66528440295513) (lf 10469359644))) (node (node (node (lf 25840603766799) (lf 15704342582) (lf 25840603766799) (lf 25840603766799)) (lf 9002857885867424759956) (lf 9298167940976811278492) (lf 3227941)) (node (node (lf 3825410071) (lf 131956831289446) (lf 3825410071) (lf 3825410071)) (lf 680003) (lf 136904835915945) (lf 3490139)) (node (lf 352291) (lf 12322848423588720623686) (lf 65428794531939) (lf 3383707)) (node (lf 11879686315) (lf 14832803989) (lf 8389615723) (lf 1335326)))) (node (node (node (node (lf 9597689991) (lf 475171) (lf 9597689991) (lf 9597689991)) (lf 62125695688749) (lf 104576584825608357357961290) (lf 139104664395965)) (node (node (lf 114910844559503) (lf 15033172035) (lf 114910844559503) (lf 114910844559503)) (lf 136901614280857) (lf 15101296848) (lf 3408183)) (node (lf 50031738740763) (lf 5973286983) (lf 129207784521898) (lf 3211625)) (node (lf 56628540203047) (lf 62128917192721) (lf 68727597867061) (lf 126453501706256))) (node (node (node (lf 2885804043) (lf 16241279011) (lf 2885804043) (lf 2885804043)) (lf 63225878454323) (lf 68725987057755) (lf 8658034801)) (node (node (lf 10134659219) (lf 14631485530) (lf 10134659219) (lf 10134659219)) (lf 11584825526706189451290) (lf 57731273482279) (lf 3350935)) (node (lf 121508719730843) (lf 113813212455051) (lf 130307900154029) (lf 3457393)) (node (lf 11342766217) (lf 1728595) (lf 1117027414004367540) (lf 119856968712216))) (node (node (node (lf 86321394720907) (lf 16107044910) (lf 86321394720907) (lf 86321394720907)) (lf 7852171285) (lf 121510733389981) (lf 3383707)) (node (node (lf 954862087250813074) (lf 138553095848026) (lf 954862087250813074) (lf 954862087250813074)) (lf 12684992669) (lf 62129454243913) (lf 3408207)) (node (lf 2080612377) (lf 14027432139) (lf 13577380161131920359472) (lf 3424633)) (node (lf 129204227498123) (lf 981902380739747986) (lf 113643749955258445950943320) (lf 113260167282716))) (node (node (node (lf 43433863536651) (lf 16912449590) (lf 43433863536651) (lf 43433863536651)) (lf 65424633258023) (lf 6510338127) (lf 3211559)) (node (node (lf 101715094462601) (lf 131957099724906) (lf 101715094462601) (lf 101715094462601)) (lf 11953940565911115726914) (lf 136355080093864) (lf 3375457)) (node (lf 1400995) (lf 114912858300615) (lf 111830139851395719213367346) (lf 3506559)) (node (lf 12685025453) (lf 14430126278) (lf 8255332443) (lf 548894))))) (node (node (node (node (node (lf 1204359) (lf 827422) (lf 1204359) (lf 1204359)) (lf 8707709976289488486540) (lf 118211594469526) (lf 2072701)) (node (node (lf 81605370651179753903570950) (lf 15033172026) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 11437512781245968695318) (lf 1843297) (lf 3440943)) (node (node (lf 101165338640520) (lf 136355548954736) (lf 101165338640520) (lf 101165338640520)) (lf 56630151012359) (lf 13355992207901063921738) (lf 3162467)) (node (lf 1384611) (lf 114363102445710) (lf 134156727894226) (lf 9663963152))) (node (node (node (lf 13355835527) (lf 1753123) (lf 13355835527) (lf 13355835527)) (lf 11216124826914660876304) (lf 121510733439131) (lf 139104060407996)) (node (node (lf 936828446616682632) (lf 16912449603) (lf 936828446616682632) (lf 936828446616682632)) (lf 1116994424494424216) (lf 106994141370980030466244642) (lf 3277113)) (node (lf 85772310036618) (lf 1663051) (lf 59930564993069) (lf 3441003)) (node (lf 92370185240710) (lf 123709085573265) (lf 136905641320661) (lf 138548129792016))) (node (node (node (lf 9597722763) (lf 16912769148) (lf 9597722763) (lf 9597722763)) (lf 92487031319405306755432466) (lf 53332555767837) (lf 3195139)) (node (node (lf 12013723795) (lf 16107880560) (lf 12013723795) (lf 12013723795)) (lf 1548349) (lf 13208400238163494748198) (lf 3260741)) (node (lf 846763051944411276) (lf 120410416439435) (lf 1135039063399416012) (lf 3391859)) (node (lf 12416524425) (lf 12470512450370236071954) (lf 8121147447) (lf 131951596797976))) (node (node (node (lf 95118293082253) (lf 548918) (lf 95118293082253) (lf 95118293082253)) (lf 16443154611) (lf 123709890863261) (lf 3408159)) (node (node (lf 30238650327059) (lf 133055940280416) (lf 30238650327059) (lf 30238650327059)) (lf 1135011022027194524) (lf 66528037642313) (lf 3277139)) (node (lf 6509813777) (lf 15906513101) (lf 132506990739664) (lf 3391869)) (node (lf 3288703019) (lf 7852433491) (lf 16712106216) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 16241279006) (lf 1335443) (lf 1335443)) (lf 25841409253391) (lf 53332287234073) (lf 68727329366077)) (node (node (lf 113259362508938) (lf 16107044922) (lf 113259362508938) (lf 113259362508938)) (lf 66524279136309) (lf 6510288977) (lf 3211569)) (node (node (lf 50029859676187) (lf 138555109113976) (lf 50029859676187) (lf 50029859676187)) (lf 118211393151111) (lf 130307900334283) (lf 3359079)) (node (lf 1482921) (lf 62127843434573) (lf 133605831098546) (lf 9664151568))) (node (node (node (lf 84122371432583) (lf 15033172003) (lf 84122371432583) (lf 84122371432583)) (lf 11879653521) (lf 120960977617050) (lf 1007735)) (node (node (lf 1204243) (lf 13825253454) (lf 1204243) (lf 1204243)) (lf 33539064422427) (lf 133056612294818) (lf 3440955)) (node (lf 1286173) (lf 50033081278475) (lf 110016824868412175078228012) (lf 3178861)) (node (lf 3288670247) (lf 132505178579089) (lf 134706483601589) (lf 10939990040))) (node (node (node (lf 10403045515) (lf 13825065006) (lf 10403045515) (lf 10403045515)) (lf 133052920774802) (lf 123709890978005) (lf 3326211)) (node (node (lf 14161436819) (lf 123159932829786) (lf 14161436819) (lf 14161436819)) (lf 68723570860077) (lf 127558852821158) (lf 3211591)) (node (lf 8117414155484147122316) (lf 1053955576194228362) (lf 1974385) (lf 3539315)) (node (lf 1400875) (lf 133605361361107) (lf 2039929) (lf 10469228572))) (node (node (node (lf 918828892453707914) (lf 15033172022) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685058197) (lf 9298167940976811344076) (lf 3522847)) (node (node (lf 118207768879239) (lf 16241279077) (lf 118207768879239) (lf 118207768879239)) (lf 12617973936) (lf 108807751488355205353373736) (lf 3359067)) (node (lf 6509764625) (lf 15906480269) (lf 132506722107568) (lf 3506557)) (node (lf 7315267629) (lf 16443416787) (lf 16712007864) (lf 136349911810076)))) (node (node (node (node (lf 4764852231) (lf 1335342) (lf 4764852231) (lf 4764852231)) (lf 1360112928808026126) (lf 51133398278219) (lf 114852675792889672121417788)) (node (node (lf 79724190736521) (lf 13825065027) (lf 79724190736521) (lf 79724190736521)) (lf 11511308765289616048152) (lf 1843420) (lf 3277107)) (node (lf 32437673615379) (lf 126457663250566) (lf 1062978719843958954) (lf 3506535)) (node (lf 30239724216359) (lf 62127843434513) (lf 66528306159669) (lf 119856431841296))) (node (node (node (lf 92369178402950) (lf 15704342563) (lf 92369178402950) (lf 92369178402950)) (lf 1080961228892078224) (lf 1810525) (lf 8658067577)) (node (node (lf 5570256915) (lf 133054732320846) (lf 5570256915) (lf 5570256915)) (lf 67623924949035) (lf 958565) (lf 3244349)) (node (lf 103914386186389) (lf 99740291233316286277107722) (lf 132507057873069) (lf 3285391)) (node (lf 7046897705) (lf 1080978823360118928) (lf 139104664330421) (lf 10201096216))) (node (node (node (lf 13624369291) (lf 827438) (lf 13624369291) (lf 13624369291)) (lf 4094107701) (lf 139103053766869) (lf 3482023)) (node (node (lf 99516339658901) (lf 131956025983066) (lf 99516339658901) (lf 99516339658901)) (lf 11658900734476825231388) (lf 127008761233574) (lf 3293515)) (node (lf 2080563215) (lf 7315497035) (lf 13577380161132188991568) (lf 3252619)) (node (lf 58827831894059) (lf 120410953375891) (lf 66528306077785) (lf 10469425180))) (node (node (node (lf 43432789811215) (lf 16107044918) (lf 43432789811215) (lf 43432789811215)) (lf 31339772796967) (lf 9298154428528259072156) (lf 3260709)) (node (node (lf 5972893719) (lf 133056342933606) (lf 5972893719) (lf 5972893719)) (lf 811075) (lf 136905372803241) (lf 3539291)) (node (lf 417827) (lf 12322848423588720623630) (lf 64329148555347) (lf 3408255)) (node (lf 12684992683) (lf 16443416725) (lf 8389615707) (lf 376862)))) (node (node (node (node (lf 10134560903) (lf 1335354) (lf 10134560903) (lf 10134560903)) (lf 26941189333009) (lf 104576584825608357357961242) (lf 139104127525053)) (node (node (lf 97316510998665) (lf 15435874371) (lf 97316510998665) (lf 97316510998665)) (lf 12416524441) (lf 1859683) (lf 3424567)) (node (lf 50031738707987) (lf 7047028807) (lf 1941613) (lf 3309929)) (node (lf 56628540137479) (lf 123709085573325) (lf 112434528969722038816768052) (lf 128652524994576))) (node (node (node (lf 5033287691) (lf 16241680498) (lf 5033287691) (lf 5033287691)) (lf 32439284424723) (lf 53332555816989) (lf 8658034785)) (node (node (lf 10403094675) (lf 15034138720) (lf 10403094675) (lf 10403094675)) (lf 11585104750433446281258) (lf 65427854876743) (lf 3547567)) (node (lf 103914386137229) (lf 129207314784459) (lf 139104396091597) (lf 3482023)) (node (lf 15637749927) (lf 63228026200147) (lf 1135041812513849524) (lf 123155503644696))) (node (node (node (lf 95117487743115) (lf 16241279022) (lf 95117487743115) (lf 95117487743115)) (lf 93091568025198314593337364) (lf 139103053766813) (lf 3326223)) (node (node (lf 954862087519248530) (lf 15033213024) (lf 954862087519248530) (lf 954862087519248530)) (lf 16980091053) (lf 62129454243881) (lf 3457359)) (node (lf 2080612369) (lf 14832738507) (lf 132507057856721) (lf 3449251)) (node (lf 94569476931722) (lf 1089988771796639890) (lf 113643749955258445950943288) (lf 14362574876))) (node (node (node (lf 25840603750407) (lf 548922) (lf 25840603750407) (lf 25840603750407)) (lf 65424633258007) (lf 6510338079) (lf 3326251)) (node (node (lf 101715094446217) (lf 133056611369066) (lf 101715094446217) (lf 101715094446217)) (lf 1745101) (lf 136355549880488) (lf 3408225)) (node (lf 1466531) (lf 114912858267791) (lf 111830139851395719213236274) (lf 3539327)) (node (lf 11879686285) (lf 118211594469526) (lf 8255332411) (lf 13825064990))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2152488c3d507f9 0x14ba489c7990446 0x11f41ba4915896a 0xbdc26049178726) (w 0x5e4261491985e2 0xc0c1fe491b82e6 0x247e2e284c0923b 0x1c3a490c0750425)) (q (w 0x1d7c34349238eea 0x23a2493c713124b 0x232494c8e109b6 0xe8c1c2492b80a2) (w 0x1d763af875c925b 0x1a0a497c4a90999 0x17142ee46838eea 0x1dcc31a493189b6))) (q (q (w 0x1dd43b949338cba 0x1aae3ba86aa8ee7 0x24d647a839d0f39 0x24de406839d0f09) (w 0x131c49cc6570e29 0x1dce3b987589277 0x24fe498893d8c6a 0xd1421549418b8a)) (q (w 0x25160df84fe9287 0x1ce24a3c023070d 0xe8c18049498eea 0x253619e83009297) (w 0x1cc2337c65b0cdd 0xbf429786c50eae 0x253e0ce82108a5f 0x1ce24a8c5830a25)))) (q (q (q (w 0x1df431a49538d06 0x255e077840492ab 0x256630086031109 0x256e46585c710d5) (w 0x25762e285c710e5 0x257443d85cd11f1 0x11ec23f880292bb 0x233c241880492bf)) (q (w 0x75c109495f92be 0x258e3fb87fb12c3 0x25963ca830d0f39 0x259e45e830d11a5) (w 0x91433887610d29 0x9b42e04245830a 0x167416586128d2b 0x252438749698c6e))) (q (q (w 0x25b61d0830092d7 0x984125496f862e 0x25ce299856692e3 0x162a4bac2e10299) (w 0xb8444a49778b4a 0x25ee1d2849a92f3 0x1d924bec29f0211 0xb84409497f8cba)) (q (w 0x260e38287029303 0x1dec36fc73f0dbd 0x1b8638286e0930b 0x195434f49878d16) (w 0x48c09280108cab 0x262e3ba86ee9313 0x263644285f71129 0x1ab24c7c6590d65))))) (q (q (q (q (w 0x264e33389918ed2 0x22124c7c98f0de9 0x424cac81f1312 0x262c3b2482d905a) (w 0x26664238010932f 0x424cdc8310021 0x1944365481f903e 0xc024cec67b05fa)) (q (w 0x125c4cfc46508c2 0x268e18683809343 0x18d24d2c4510601 0xce421847798ef2) (w 0x114c24b49a788b6 0x26ae32b86889353 0x4a24d6c28d0511 0xc02094c12b0016))) (q (q (w 0x1214400412b873e 0x1dd434d439f9152 0x26be11c82c08d37 0x1d0a4d8c6550cd1) (w 0x21a24d9c55d0cb6 0x26de45c89b58b8e 0x424dcc0c501e5 0x1cfc3bd481b9036)) (q (w 0x1a2631a86891377 0x196c34649bd842a 0xc024e0c215137f 0x1da43b349c388b6) (w 0x196632c866c938b 0x1a5a336c5f30c29 0x91e33b82470c96 0xbf2325c8290325)))) (q (q (q (w 0x211c0c946978d82 0x211e2e388109053 0x194433d49c78ff2 0x16942f54651830a) (w 0x21bc2e388e88cf7 0x272e4c8869c9393 0x14524e6c5a50b11 0x1bc420f49cf8952)) (q (w 0x1dd436d46538ca6 0x1bc24e9c6fd13a3 0x18dc40949d58ed2 0xc041d5849293af) (w 0x231c27888c293b3 0x18ec31b88e893b7 0x201431f881093bb 0x18f432088e893bf))) (q (q (w 0x278e29f856c93c3 0x2796437863f10f5 0x1f1a34fc9250d3d 0x37a492c7cd0c72) (w 0x279e13783f50286 0xe1c1c080530119 0x223430288d4811b 0x12143fb495992b2)) (q (w 0x120c45e49e9909e 0xd1c21549eb9002 0x204424188da93db 0x27c626d84c493df) (w 0x424f9c8170021 0x11fc4004825904a 0x11fc40449f5917e 0x128440549f791c2)))))) (q (q (q (q (q (w 0x238a4fdc80f13f3 0x27ec23f88e70942 0x20c423f87f493f7 0x27f622e81489063) (w 0x27fe470863f11f1 0x15a2500c3cd0801 0x4343f34a0389fa 0x241a502c88b1012)) (q (w 0x27864f088e50c7e 0x12ba503c6570e79 0x233a504c0570a32 0x282e3f188eb0886) (w 0x28360fb82030a31 0xeea507c3670a99 0x1dd43914a1185fe 0xb440eb82c29427))) (q (q (w 0x6340c882a6942b 0x28663af8748942f 0x286e02580510149 0x1d12391c9490e45) (w 0x147c2b44a1d8eea 0x15a41b3854a943f 0xf241ff4a218ade 0x289650e87389447)) (q (w 0x1a72513c3c90601 0x1d12514c7470ed2 0xc3c1c4474592fe 0x18444e2875a92ff) (w 0x1a7c142475b8bbe 0x85a516c2171457 0x1d843214a2f8d3e 0x61400186711463)))) (q (q (q (w 0x28d626c85de9467 0x178251bc15f0f31 0x10442f04a398b2a 0x28f62c988109477) (w 0xa1a51fc7690e8d 0x2392520c57d1452 0x75c10b4a438ada 0x28f651e8812948b)) (q (w 0x190e32286430005 0x1cea322c9910e21 0x1644309473b938a 0x29262c9857e948f) (w 0x1a12525c3190711 0x1ab63568a4d8ed2 0x21820d4c17b0351 0x1efa527c89303ae))) (q (q (w 0x5ac3e74a5182ba 0x29560ce821694a7 0x28ea32dc65b0d69 0x67426346b5852a) (w 0x12b60c084ac9477 0xb0452bc6ab0ec9 0x195e32b86a094b3 0xe2252dca590cd9)) (q (w 0xed42b64a5d868a 0x144029851c94bf 0xe74111855c94c3 0x1452532c62d14c7) (w 0x252436d4a678a66 0x11f423f87fe8db7 0x22b424288049293 0x257c1a289499292))))) (q (q (q (q (w 0x29ae2c8862094d3 0x1efa536c5330c41 0x1fe2537c7ab08fe 0x1602538c86f08fe) (w 0x115c4e14a738482 0x4253ac42b1387 0x5743f148319062 0x29e607683fe94ef)) (q (w 0x29ee3e7816d0f09 0x61437287610ce1 0x29fe0b1879894fb 0x20123a3ca4d0e8d) (w 0x11fc3fb4a7f94fe 0x1892541c8551503 0x11fc4054a858b22 0x1cfc3944a8791c6))) (q (q (w 0x1882545c6b11513 0x1c52546c62704e2 0x90416046578cae 0x2a460eb850a951f) (w 0x2a4e2858a8b0585 0x1a7454ac7690e49 0xb0c5458508952f 0x2a6611780a49517)) (q (w 0x189a54dc5630a91 0x1d7c3934a9d8a3e 0x196c15f47498e92 0x254e4a98212953f) (w 0x1342532c22314ca 0x293439244d1832a 0x293628f85668e4b 0x28aa550c3f30c4d)))) (q (q (q (w 0x1d843724a2b833a 0x1b4a551c6c10dcb 0xccc36086d38ec2 0x113c4d24aa585fa) (w 0x124a553c497134b 0xd1421a4aa9874a 0x2ab610c855a9557 0x10d2557c5210c2d)) (q (w 0x14842ad4ab187aa 0x1c4e3af87129567 0xe1255ac30d0711 0x11442154ab7809e) (w 0xa401683fe9573 0x2aee1f6849687ff 0x159c2b681c509f9 0x2afe1878406957b))) (q (q (w 0x842560c4290801 0xe942b64ac38d3e 0xd7c1ae8498958b 0x2b261f68300958f) (w 0x179c2f7826d0b7d 0x2b3606684009597 0xff2545c6311515 0x195c1444acf86fa)) (q (w 0x17ac0e484fa8caf 0xfcc24b4ad18bce 0xe0256ac5e715a7 0x26cc3464ad7874a) (w 0x1ebe3d780108d1b 0x197632e87650c2d 0x1b0234fc69f0511 0x1b0617e80031462))))))) (q (q (q (q (q (q (w 0x26ce11d823f1465 0x1874518c2710b81 0x18c16e814695b3 0x2b7655d840095b7) (w 0x2a2a0c3c1870021 0xd9424b4adf83ae 0x13642f44ae18936 0x26764ce818495c7)) (q (w 0x11d2561cac30515 0xe22239c47305fe 0x1c143a04ae580ae 0x2b9e1ea84008e83) (w 0x2ba622d833f0861 0x10bc575c3f30b0d 0xd141c04aed879e 0x2bc6229862495df))) (q (q (w 0x2bce2f381c90bd5 0x2bd642480750f19 0x10ba123c2470309 0x1ad257bc43506be) (w 0x1da433346b58b8e 0x18d43b985e095f3 0x2bee2e185930ee7 0x107457ec9d50eed)) (q (w 0x18ec21e8aff8c6a 0xcbc3604b0188f6 0x12a42c34b038652 0x2c1e1018620960b) (w 0x10bc2158057069d 0x9a41018192869f 0x2c262f58af30c42 0x1602585c36b0a95)))) (q (q (q (w 0x1bba586c50d056a 0x15a232ec41d0cba 0x274c2484b0f8462 0x141a4e9c39306ee) (w 0xda588c5f50a42 0x2c560e38b138042 0x1bc258bc4f10add 0xeac18046f195f2)) (q (w 0xcb4087842095f3 0x8045854b198c02 0x1bca58dc56f0ace 0x1074394c7290e7e) (w 0xd3258ec32d0a1a 0x1ea258fc3010792 0xda590c78102be 0x2c8e05680a9003a))) (q (q (w 0x1082592c30d080d 0x2ada593c5f7087a 0x1c143a64ab780ae 0x1b623a6c6f50af6) (w 0xc19a864f0d7a 0x2ca629c85128db3 0x155a3a0c7410e05 0x214a595c4dd0736)) (q (w 0x5243ea4b2d87aa 0x2cc60b3878a965f 0x64a599c53310c5 0x2bcc56882610a6e) (w 0x2ccc42e4b358bd6 0x155a599c63d0c6e 0x13cc2674b378726 0x2cee0b087d49673))))) (q (q (q (q (w 0x1dda59ec7770c69 0x18d459fc7670ed2 0x10f45a1c6111683 0x16442d588630bee) (w 0x1b2e36582fc968b 0x184a5a3c02f0201 0x69459c4b498eca 0x1fda0d2c1930a9a)) (q (w 0x125c42a4b4b82ca 0x2d3e5a587b0969b 0x247c31a89bb0e29 0x2d4642e89bb89b6) (w 0x31c5a9c9710bd5 0x169c2c58b558802 0x147c23d8b4496af 0x2d1642c88490b9a))) (q (q (w 0x155c5acc38b0925 0x247c38787750e72 0x136c0fd851d093e 0x2154554885d0a9a) (w 0xfcc1fe8303168a 0x216417f851f0b56 0xe141d4854c8e1f 0x1f541fc808908d6)) (q (w 0x5840c882650f16 0x205c3fb824b02ce 0x2aa620080c705fe 0x2d1639c848f0aad) (w 0x10040638aa90021 0x2d5c430870f0b16 0x218a554c853102e 0x1dec31a85f71342)))) (q (q (q (w 0x136c48f87150e7e 0x216442485cd10ba 0xc0c3fb848312f6 0x127c554885507fa) (w 0x2d5c430870f0b0e 0x179a387c853102e 0x1c3c42847158abe 0x155c4b584c08e1f)) (q (w 0x185a4b5c4db0726 0x77a554c635167e 0x1dfa59fc24b0016 0x18d41628b578cb6) (w 0x2d761fe885096b7 0x185a387c70f062e 0x2d7e16882c114ae 0x113c3ea816110a9))) (q (q (w 0x10d421589890fee 0x42387c8170e1e 0x100418b80c70692 0x163c428898987fa) (w 0x1c3e387850f102e 0x1dfc352c6bf0d49 0x2aa235fc635050e 0xac2004b6185a2)) (q (w 0x9c1c04b6387fa 0xa342ef4b65870a 0x2da65b1885096cf 0x8c1c4470f8e1e) (w 0x2afe55f830f16d7 0x12425b6c2d10581 0x92a3a0c5570e82 0x16bc40b8401018e)))))) (q (q (q (q (q (w 0x1c3c25485870b1e 0x2dbe352828a8e1f 0x2cd2387c70f10a1 0x169c2c3858b0952) (w 0x205c3878b3310c2 0x21242e686348e1f 0x2d8c18b83fc966b 0x864054878a96e3)) (q (w 0x2cd204ac071012a 0x18443b387690eee 0x18e42c387678b22 0x18d23bbc85910c6) (w 0x1cfe39f877b8ef6 0xc0c56889bb10c1 0x173442e86390702 0x25aa4ddc8591092))) (q (q (w 0x213c5688861123a 0x173442e86391376 0xc624b5c8591092 0x214218cc38116ca) (w 0x2cc43fb496b92d6 0x2cc600880891377 0x2cd640b838516ca 0x25aa5b9cb7110a1)) (q (w 0x127c23d85f70b0a 0x25ac3b3858a92d7 0xd9c1b0851f0eee 0x14d442c885d0c72) (w 0x218c21e847b0bee 0x1dde38783010a72 0xd9c3bb849910a9 0x1dde387830106d6)))) (q (q (q (w 0x214a4b5c7130981 0xdac1b087770856 0x2cfa3bbc70f0602 0x161c2c7851d04ce) (w 0xd8429e87770952 0x1c3e40b870f0602 0x2cc23bbc1670fed 0xe145b2831907b2)) (q (w 0x19043b34b31902e 0x217442c851f15a2 0x14e443185f7087a 0xf2c428476788f6) (w 0x1d9c5bac301167f 0xd9c59847678e1e 0x1cfc39e4b318e1e 0xe4c39fc5570e7b))) (q (q (w 0x11ec28f8b31109e 0x218426d85c50c82 0x14e443185f710b2 0x2dd442e88550ece) (w 0x14d45ba47678e1e 0x1d9e38787671663 0x1c3c3b3836116e9 0x214c1ea88508ecf)) (q (w 0x1d9e387876716ef 0xc041b583670925 0x1d9c4288b798796 0x58459747678e1e) (w 0x2dee26d891e965f 0x13d426781bb0bdd 0x16a45a9858896fb 0x14f440b8b7d0326))))) (q (q (q (q (w 0x14f40c94b538602 0x2dfe1f785a90602 0xc041f68b090c49 0xbf2584c5390b4a) (w 0x2df45bf46c58d8a 0x205c38787670952 0x1d9c2548b5296ff 0x162459f870f019e)) (q (w 0x1c3c3b384a916fe 0x42c59787f696a7 0x1d943ba86ef083e 0x16442e082730c22) (w 0x218c21e85f708f6 0x18442e886348ddf 0x1c0c382877d0ede 0x213c1c987410922))) (q (q (w 0x162406783dd1346 0x105443083bd0dde 0x10f42fb84a908f6 0xfec08246ef90c6) (w 0x9cc0c784ff099a 0x18423b7c6950b82 0x174c3bac5570e76 0xc4c0d345d38baa)) (q (w 0x175627f84cd099e 0x17540c788170495 0xf643d8876f0b12 0xdbc37788510822) (w 0xd8429c836b06ce 0x1c3c28f88170602 0x218442e87670952 0xb418a45d596a6)))) (q (q (q (w 0x1752377c4cd099e 0x135a2eac70f167e 0x1df6266876f928a 0x175638785d516ed) (w 0x21544288b790e1d 0x13c42f345d58baa 0x1c3c59885d4928b 0xc041f785e68bab)) (q (w 0x18e442e853509e2 0x2ccc4308b0910c6 0x1c3c40b87670baa 0x1c3e08e87f68bab) (w 0x2d3a3b3c5a50c41 0x2c2640b801101da 0x2c59a83a31375 0x2afc200833b1612))) (q (q (w 0xc9c28c4b2f8676 0x1c144aa4b31839e 0x2dc2381c4910e06 0x126a597c301165e) (w 0x21545b88b338256 0x4741624b2f965e 0x1d9a5a9c84b166b 0x19044318855133e)) (q (w 0xcfc55c4b778c72 0x2de608e84209573 0xbf2597cb2f10a1 0x127c2c346c98d92) (w 0x163c13385c096ff 0x24f42f14b818b0e 0x14be0f7852e927b 0x104420080ed0f61)))))))) (q (q (q (q (q (q (q (w 0x2e1608e884a9707 0x2d52551caa305f9 0x8d43c54b55902e 0x1c1437a4b8782ce) (w 0x162c5aa88509713 0x18d25aacb2f0b4e 0x26242894b5796ae 0x24fc42e4b8b96c6)) (q (w 0x16145c58850927f 0x2d425c5c5d5102e 0x26ea5a8c8590b8a 0x2d4455e8b8d8752) (w 0x17dc43083fd0606 0x21642e2893e971f 0x17545c78850927f 0x2cbc2d5886316aa))) (q (q (w 0x2dcc5c5858f093e 0x10ac1a28b729717 0x2cbc1f98b8b10a6 0x2e2e59783f3169a) (w 0xfcc5c58a811699 0x73c5a94a81965e 0x2d362fb87f70472 0xfe25a9c1151095)) (q (w 0x51c23a4b8b81b2 0x2d441fc8623074a 0xe14302826504c6 0x144025884b0496) (w 0x2624008851900aa 0x2d8c5b880c70606 0x1054428840107fa 0x2cbc17f85d5102e)))) (q (q (q (w 0x127c2c58b5510c2 0x125a23aca810b0e 0x32c0934989889e 0x116428c843500aa) (w 0x18825c7c943068a 0x2e3c5b94b9188ae 0x2cbc2ea847510a6 0x1fda23aca810b16)) (q (w 0x2e3c5c9c8530906 0x2a042c5847516e6 0xd3223acb2f0baa 0x2a0628a851300b2) (w 0x18825abcb570581 0x2e562d58b8f88c2 0x18dc31f886310aa 0x2e663108862972f))) (q (q (w 0x144a5cdc437087a 0x11d25cec49f064e 0x2cbc5aa8861172e 0x2bf420f44758baa) (w 0x113c4a14afd8c6a 0x2d5626c8568965f 0x161a5cbc1f703bd 0x2b1c1804b9f95a6)) (q (w 0x11d42548513173e 0x2da40084ac78baa 0x163c40b8aed0196 0x2bb617f8059069a) (w 0x1c1437a870f164d 0x11ec5a6884b0d66 0x1c1618683fc8deb 0x144c4e78aed10a2))))) (q (q (q (q (w 0x1c3e23a85d50952 0x214c31386f510c5 0x1c3c180833f06be 0x2e5c1938ac710aa) (w 0x12a42c7851300b2 0x205c2ea8475139e 0x1bd6278856688eb 0x2182387c9850c69)) (q (w 0x12aa40bcb770c7a 0x5ec0d344ab8302 0x6ae0bd81aa834f 0x77a257c181095d) (w 0x5f40f041df82fa 0x93e0bf824e83c3 0x92a126c17f0499 0x5f40f1424b82fe))) (q (q (w 0x25c60bf897083c7 0x76a4c2c3f315b1 0x18f449841db82ea 0x13ae25984ea9263) (w 0x25a22d0c4b70b41 0xbc418549698bf2 0xcde17983368617 0xcca19ac2f30669)) (q (w 0x12cc276433385e6 0x13be25984ee89db 0x167a2d1c4b70b45 0x5cc0d0459f896e) (w 0x14c625a85308343 0xf0a296c4b50a59 0xbd41e243c385ea 0xf1e17a83c6878b)))) (q (q (q (w 0xc220d1c1730345 0x5e4252430985e2 0x128e0bc84a2894b 0x2802253c179094d) (w 0x18fc35a4a0181da 0x2b1e23d8b268d6b 0x91251cc5c31471 0x17e450a424582ee)) (q (w 0x274e32089d2942b 0x125a56cc5f71601 0xbcc36c4aed88c6 0x28260c08a088db3) (w 0x1972580c2f31605 0x19043a0465d8bee 0x69600481a48e83 0xa326c64d0005))) (q (q (w 0x191c001464f8c9e 0xe32480028c8f 0x61205dc6610175 0x19cc0c246498ce2) (w 0x19c633a81848cc3 0x612339c6770309 0x1a040f941858cf2 0x97e34c825e83e7)) (q (w 0xbf233ac6c305f9 0x1dfc31a42fd8d8e 0x2ee3b480ba8c6b 0x1c1a12fc75f04bd) (w 0x1d8436646778ec2 0x191e3b186468cf3 0x19d2330c7630cc1 0x1d5c33846758ec6)))))) (q (q (q (q (q (w 0x1a063ab86c48ce3 0xa34cc7370e11 0x1cdc33940038e6e 0xbf639b82fc8ce7) (w 0x1b5a332c6fb0cc9 0x1bec37446c38df6 0x193637d864c8d8b 0x197a363c6fb0d91)) (q (w 0x1af433f465f8d7a 0x1a4e35e86928cff 0x42327c6bd0c9d 0x62c008417b82f6) (w 0x6060c080108317 0x420b8c1710021 0x5fc008417d82fa 0x6260c4801082ff))) (q (q (w 0x4235ec8210021 0x1fd400846c99066 0x1b5e41a80108d9b 0x42374c83f0021) (w 0x1f4c00846fb9076 0x1c2642180108e0f 0x4239bc8390021 0x240c940118f12)) (q (w 0x3600681928013 0x1292007c00f0325 0xbdc251419385ee 0x129617b84a68947) (w 0x128a0c9c4b10325 0x12c425244a38962 0x129e1b38a9a894b 0x28223abc47d13a5)))) (q (q (q (w 0x18f42e9475f80aa 0x2b845ba84748ba7 0xe1402889f28ec3 0x1da618183808ec7) (w 0x15ba3bfc9d50db9 0x152c100818d09fa 0x2db23e9cabd0f13 0x12ac2c347f5822a)) (q (w 0x2cfc1808ad30ec2 0x240bf48218602 0x2b844104833801a 0x20d608a87d49043) (w 0x267241cc36b0ad9 0x142a41dc4e109c6 0x205c42e483f855e 0x2af2421c3670756))) (q (q (w 0xfb457549d38a7e 0x16241f7858e9413 0x218c31b88609537 0x1082575c5ab0b4e) (w 0x18044aa8b8916a6 0x14c1a84b03865a 0x2cfe2e38848964f 0x179c42788611606)) (q (w 0x21441fe84c9061a 0x2c0e429843710b6 0x12044288705109d 0x214c3ea8b03169b) (w 0x118c1f683f31412 0x20841808497089e 0x8042a54b038ec2 0x1dea2a5c5670ade))))) (q (q (q (q (w 0x216c42e8b111512 0x2db6101854896d3 0x2dde5c78b758c4a 0x10825c7c38b0935) (w 0x110c08a8617132e 0x169c4a24b9785a2 0x2e860238148973f 0x27ca5d1c3cb0e09)) (q (w 0x275459e4ba58622 0x2ea62218b18974f 0x141a5bfc3bd16fd 0x2eb65098bab893e) (w 0xf72581cae11605 0x193c3864baf819e 0x184a5d9c1931763 0x268c4274bb58e76))) (q (q (w 0x1baa5dbc327065a 0x244f94bb98c9e 0x162a5ddc00d001e 0x14845544bbd877a) (w 0xb0a554c85b10ba 0x13c458d4bbf94ae 0x2f0e290885c9783 0x101c5e2c31313e5)) (q (w 0x21745cf8860978f 0x118443186390c6e 0x2f2e0af878a9793 0xb843fb83b10faa) (w 0x18f4431885d0c4a 0x205a5e6caeb0c6e 0x1d8442e8b770a8e 0x2c0c1808bc915d6)))) (q (q (q (w 0x2f3424c45479042 0x2f242a38b9f10c2 0x151e4108b030602 0x217431b8bc110c1) (w 0xdac4cf881710c6 0x151c42188210ec2 0x210c24c47619606 0x151e3b08b030a8e)) (q (w 0x2dc41d38bcb0fed 0x118c3ea83ed10a2 0xe945b947618602 0x20861e08b00902f) (w 0x205a421c30306e9 0x2d0430a481787da 0x2c0e28f861095d7 0x19b23b0c7610935))) (q (q (w 0x24cc425876505a2 0x1f5443184370bfa 0x170c431859316ef 0x214c230846310c2) (w 0x151c42f8301089e 0x2d365a688529793 0x113c1f687611792 0xcb432e47618602)) (q (w 0x15e4329465d8a42 0x172c35f8b77167a 0x10040708b531092 0x17f43ea843710a2) (w 0xfb423085eb051a 0x113c429846307e6 0x1d842a3885f0602 0x194c5a68ad08ca7))))))) (q (q (q (q (q (q (w 0xc041f983ed089e 0x251440b46538ec2 0x194c24d830107e6 0xa845dd46538ec2) (w 0x15e420f47618536 0x15b240bc6150fea 0x15e430a4b4d8a6e 0x2dde28f87748af3)) (q (w 0x125a556c51f1559 0x210c1fe46538ca6 0x2f2e0fd854c9793 0x12b45e6c5130a3a) (w 0x2f3e1fe870506fa 0x139c27481ed1339 0x155c2ad861312d2 0x15ea5e8c7390eca))) (q (q (w 0x1b1c38f4bd38b22 0x2f5602989f28e3f 0x27ca5ebc3450861 0x2f662008b63018a) (w 0x10bc062805713e5 0x2f6e2008b630856 0x2d944f94bdd8792 0x21425efc429156e)) (q (w 0xb840a54be197ba 0x26725f2c7d517c7 0x184a4cec52b0a52 0x14842ab4be7938a) (w 0x2fae32d87f497d3 0x14ec5f6c2691775 0x2bcc2f586210c4a 0x2dd43104bef8b62)))) (q (q (q (w 0x42c2184b758b62 0x16c43104bf1864e 0x2fd6193842a97e7 0x10025e6c3451799) (w 0x16442f54bf7877a 0x2fee2c8877497f3 0x205e2218115102d 0x2e662c885931731)) (q (w 0x16f25fecae10ca5 0x1d3420e4bff84e2 0x2fc06e474d8bfa 0x101a600c151029a) (w 0x13642b34c03804e 0x2ffc3134c058bba 0x17545b64bff8c42 0x16ac21b8b9b0c4a))) (q (q (w 0x2cfc4994b6d8602 0x21845b684910dfa 0x2db642e839310be 0x5c33a86cf0615) (w 0x177448b837709ce 0x1de44aa875d0dc2 0x215c21c8b3f0726 0x12e41a9885d109a)) (q (w 0x214c1968861127e 0xc2c17c83c6980f 0x2dc32786d10dd6 0x107421080170076) (w 0x27444c58c09922e 0x301c24887570dfa 0xe4c40a884d065a 0x12e44298b6d10ba))))) (q (q (q (q (w 0x2f12603c861127e 0xf64289877d0686 0x216c2ea84750952 0x218449f8851180e) (w 0x213c4298b6d10be 0x2f1617087d496db 0x124421b843f0c4a 0x21741c989551306)) (q (w 0x302e1de83fc980f 0x303e20e8c0d8606 0x27444c58c11922e 0x164459f8c069827) (w 0x214c427886116da 0xb940ef851496db 0x2e6c31387d50b06 0x14c2603c437087e))) (q (q (w 0x3056286850703d6 0x14fc60bc2e10c4d 0x10fc3ea84371833 0x161c28f8baa9837) (w 0xc042d583cb1736 0x16ac2c34bab9836 0x14fc2838301093e 0xef41c585670a3e)) (q (w 0x13645d5841d0922 0x275454a89830bba 0x1de459e89550eba 0xb843124bab865a) (w 0x306c18085ab183b 0x306e21b843f0faa 0x7f460fc2db1775 0xd942b3856d09e6)))) (q (q (q (w 0x308629f86210c46 0x27444c58c0f06e9 0x2eea607c4910dfa 0x159c2b684f303fa) (w 0x188c607cc0f0716 0x309655183c69847 0x124405b8391071a 0x2e244c1841d0842)) (q (w 0x309e28f85070e56 0x2eae42f8b3f1755 0x301c2c183430a25 0xd945364b9b9736) (w 0x301e2548583157a 0x29b431385ad181d 0xc9c1ae835f157a 0xc045cd8c070a26))) (q (q (w 0x216c2ea84750796 0x2e6e42f88611756 0x308431083651579 0x98c6114bab8a7e) (w 0x12ac1968c270c46 0x161c2c5885b093e 0xc041f183cb08ea 0x2e6c2c88c1b1756)) (q (w 0x213442b8b6d10a2 0x217c4318853109e 0x2e6e302884a96db 0x2bfa5b6c85316da) (w 0x5c1854aff865a 0xe4c1bb89170617 0xb1c0f382c29757 0x165c31281851096)))))) (q (q (q (q (q (w 0x17f440a88570b22 0x105c2bd4c07886e 0xcb420c84a3180e 0x1b1c367870b1756) (w 0x136c27484e70cea 0x213442b85570ab6 0x196c1c984390876 0x1b843bc8a190c6a)) (q (w 0x170c499873912aa 0x147c60b44178bfa 0x1f5421b8861082e 0x2043604417887e) (w 0xdd41bd8391007a 0x177426c84cd0606 0x2e1421183c10aee 0x142c25088590fee))) (q (q (w 0x213442b851f0a0e 0xcb42fe85c3102a 0x10662b98501095e 0x10fc3ea8437182d) (w 0x14cc20c885a980f 0x275454a86e1180e 0x1de459e89550eba 0x10ec2fe88610b86)) (q (w 0x215420b885d0872 0xe4c3814417909e 0x17740db84ea8833 0x12842bb84eb8ee6) (w 0x30542e187790eba 0x19d4340871d0e62 0x2a541968aff077e 0x1c0e2e185fd167a)))) (q (q (q (w 0x1cc629982350ad9 0xe543c5870310b6 0x12441c58391071a 0x213442b89551306) (w 0x17f420c885d10c6 0x215420b88610b86 0x21545b68863109e 0x193c368441790a6)) (q (w 0xf040208703802e 0x108448b83771756 0x27541968aff0a16 0x25543708b3d152a) (w 0x1c0a5b6c3930bfa 0xddc5d583c10076 0x17f420e8421122e 0x640ad47038726))) (q (q (w 0x2c043fb808106f2 0x128c2bd83c10836 0x1c0c19486c70e16 0x155c2eb84db16da) (w 0x103440a884d10ae 0x286431a866f0812 0x1b8459e89d50ef2 0x170c499873912aa)) (q (w 0xc02040c3930bfa 0x189c20dc46b08da 0x5843ea82e116db 0x147c607c7f7180f) (w 0x1fda040c081182b 0x216c1968421170a 0x20442e8c0f0a66 0x17f459e89d5109e))))) (q (q (q (q (w 0x2184429848b0b86 0xddc0aa87f68103 0x25544ea86e10842 0x2cfc60bc32d167a) (w 0x306e1c985d510b6 0x308628983270839 0x308e23a84a9077a 0x306e4298c1b181d)) (q (w 0x1cac5c48b850841 0x161c24f87f70a0e 0xc0419685ab0796 0x147c2ea853f10b6) (w 0x306c42e884f181e 0x214c5cd8853109e 0x20442f886110a2 0xf2c5c5408190c6))) (q (q (w 0x72c0834b8b8b56 0x105c24580809837 0x17f44aa408190aa 0x2dc32744178b86) (w 0x108402080170da2 0x1d5c5d58917083a 0x216c273832d0a16 0x213428f85d50e82)) (q (w 0x101a5d5c393102a 0x308c55e4c27877a 0x30ae1168bba9853 0x2c342114c2d8466) (w 0x170c2c98b42961b 0x30be28f85d510be 0x13a42ae81b30bbd 0x177c26d84a29863)))) (q (q (q (w 0x61412a82570afa 0x14a4363870b1862 0x1024308866d0a56 0x1d744e28a07081a) (w 0x2cf43bd84191432 0xe4c2e185930ef2 0x2d414782869867 0x68458081850162)) (q (w 0x130c2958307035e 0x12942ab855d16a2 0x216433e870b09b6 0x308c20f86750d8e) (w 0x281c20684090652 0x2b64352871313aa 0x1de459e877b0832 0xef461783930c6a))) (q (q (w 0x2174619885f08ea 0x213440a843d0bee 0x218459f885b10ae 0x30d629086108343) (w 0x271421e85931866 0x20261bc5c3167a 0x30e620a848706e6 0x213440a8861186e)) (q (w 0x3241f04c3790ae 0x20261dc40507fa 0x13645b34081890e 0x2d9e5c3856905de) (w 0x19b428f82c70fee 0x1d7404085930c22 0x170c59e89c50ef2 0x7c4296408190c2))))))))) (q (q (q (q (q (q (q (q (w 0x202296c6110cda 0x30dc20a885d06e6 0x30de26c8a4c8103 0x30f642482411095) (w 0x15f261fc029034d 0x10f461c4c418946 0x682040c0811887 0x30e442e8393182e)) (q (w 0x174c29081a0988b 0xe4c4308c39188a 0x1b9c1e341a190ba 0x108417e87f70232) (w 0x2cf460b89d5071a 0x213442b832d15fe 0xa7c14c8bba8233 0x174e3fb8b8705de))) (q (q (w 0x174a60bc0b7078d 0x2cf44e28617058e 0x14cc43185370a3e 0x10443d8811910b6) (w 0x26ea2e9c40d0812 0x30a41e58301075e 0x217c59e89d508ea 0x1034204811910b6)) (q (w 0x20442881a10ba6 0xf2c200411990c2 0xf1c362870a8343 0x107428380b70326) (w 0x1d944c58a13158e 0x305c20e45d38c22 0xc2c1ba4c17958e 0x30e6247830b86ee)))) (q (q (q (w 0x1b9c60b86f30dbe 0x148c33a82fd0d9e 0xcb442688570ba6 0x218459f811885fb) (w 0xcb460487568233 0x284c5d58c2310b6 0x1bf442c89d11316 0xe4c20c84910b8a)) (q (w 0x217c4308815109a 0x15ba2e9c1190102 0x175442f4757846a 0x184429f88629757) (w 0x147c1f183e70602 0x2dc1c8838d184a 0x27144c184210922 0x2bfc59e895513aa))) (q (q (w 0x215c5d5885b065a 0xe2c6144bab909a 0x25544ea89830922 0x217c08c8bab167a) (w 0x30262e9885d0102 0xe3461283e71809 0x124405b838b0722 0x1d744ea89830842)) (q (w 0x2bfc3bc8b3d12aa 0x2eac604885b065a 0x204430884d10ae 0x2062e9885d0232) (w 0xc2a08cc4a91701 0x1b9c36783c705f2 0x5c05b80030c8e 0xddc210841d0076))))) (q (q (q (q (w 0x1bf44e8898b06ea 0x2cfc040403b8922 0x12a4289408190c2 0x20662180808617) (w 0xe362d583cb0b0d 0xc022e9c2e105dd 0x2eae29f84ab071a 0xed2602c5ad0b11)) (q (w 0xbfc2b38569185a 0x9c42ee84d917fe 0x218431386210b22 0x305e0b087f69813) (w 0x1c743bc875d09d5 0xf3c23a44eb8cea 0x2e1c3fb471d8602 0x184a616c5691853))) (q (q (w 0x614295855b03da 0x1c2c251857d04a6 0x30c42ee84e70d8e 0x1d7450c859315f6) (w 0x281c59e89c50ef2 0x7b416a4c438ef6 0x2bec3098bd104ae 0x1be422642d58b26)) (q (w 0xef42c3444d8d02 0x15ec05c83c48df3 0xf5423a4bd18afa 0x10bc1a58bd8988b) (w 0xcfc2894c478856 0xffc26a4c498a6a 0xd2c09189f30626 0x289a1ffc42b085e)))) (q (q (q (w 0xffe61683ff0a6a 0x10c41eb812513e5 0xb640064c2d8856 0x13341898c2c9897) (w 0xdd419383ff095e 0x17741c884d9063e 0x215c2b9859309d6 0x1b843bc875d109a)) (q (w 0xffe25c854f12aa 0x2f62626c0ef080d 0x2f66215842f0682 0x217c1ea8c45069e) (w 0x10dc430837307fe 0x1124040885310a2 0xffe22587d5088a 0xde41ba803f066d))) (q (q (w 0x12345e884bb0942 0x1a0434b86d50dca 0x215c2c985dd09c2 0x1de43ae8a19109a) (w 0x111422489550dc2 0xc0c62687b0866f 0x27cc246837502ca 0xc9c02b81230fee)) (q (w 0x10dc1ea842b085e 0x13aa25dc44b0faa 0x215c1c88393066e 0x164c2228449109a) (w 0xffc19b885889d7 0x1b8425d885f10c2 0x204429885112aa 0x1adc16a855a866f)))))) (q (q (q (q (q (w 0x139c62186810a42 0x13ac19b885d1262 0x12ec42f85930bba 0x215c2258449088a) (w 0x214c4308815109a 0x1d7449988510102 0x1b8459e89c50ef2 0xb563bd8a0712aa)) (q (w 0x14cc29f8a27069d 0x10dc24383731812 0x218c3bc875d10a2 0x15cc040885305aa) (w 0x156c10c85d2866f 0x1f54226835907ff 0x177414684e7182e 0x1d7442688570ee6))) (q (q (w 0x218c3bd8a070ef2 0x189460b8bc486b3 0x218c21b83590b22 0x147c1ff43598726) (w 0x28e45ff87d5051a 0xe4c1ac83e3088e 0x21842b9833710ba 0x281c3bc875d086e)) (q (w 0x20416a88630ef6 0x2c240778b4e85ab 0xdd41818407066f 0x10bc1938057091a) (w 0xb5442f83d50856 0x214421b89550dc2 0x2f6a16ac08110a6 0x170c42f835987aa)))) (q (q (q (w 0x214421b886105aa 0xc0216ac08110a6 0xf5c4f943ff867e 0x2ffc29f8300888f) (w 0x12ee1818404889b 0xbba16ac48b05a9 0x194439044eb846a 0xa3416384ea8ba7)) (q (w 0x2cf44e287730c2a 0x177426c87568d03 0x2f1a35bc7790eba 0x10bc1a080cb066e) (w 0xff236ac34f0856 0x311436a8b1b0992 0x11d42554a2787aa 0xf542c3858b144e))) (q (q (w 0x1a042c8859310be 0x260c248838b0c0e 0x2f74226468192aa 0x289e2b9844d9386) (w 0x117c51ccc170fa9 0x12ac4e186d49613 0x164439885870b16 0x289c42f83d50d6e)) (q (w 0xe543c5868110c6 0x25544c184910716 0x21841b9841910ba 0x204429885105aa) (w 0x296a340c861167e 0x1f5442582d10482 0x212421a810b024a 0x2e0c5b189f30696))))) (q (q (q (q (w 0x1d145e846b78b26 0x1ccc37284a30a5a 0x14b636386970e16 0xf2429683530601) (w 0x213442b85010d6e 0x153c4298409081a 0x30e2296c4b90b26 0x1b3c3728bd10a06)) (q (w 0x184429186750d2e 0x255450c89c50dc2 0x14b442d8779167a 0x103442688570972) (w 0x140e42f85930812 0xd2c19f8b1f0d6d 0x184428f83730a26 0x2a8c5e8452d8b26))) (q (q (w 0x14b442d84a10a46 0x2cf450c89c50c22 0x140c42c84ad0ef2 0x213442b885f0b26) (w 0x140e204840d10a6 0x185428f82c716cd 0x1de43ae87f70c22 0x1afa296cb3d138a)) (q (w 0x16442ed858b0472 0x100407088490a5a 0x214416a850307aa 0x2184340808110a6) (w 0x14b60fb81de8a07 0x15f45e880b91771 0xe42eb819f0af6 0x27cc424891f098e)))) (q (q (q (w 0x2e0c1fe8b630606 0x1ade2048815109a 0x192419585270a0d 0xe432786430d96) (w 0x21244f982430332 0xc0c183840501de 0x175c2cb84c10986 0xef41eb857b0b02)) (q (w 0x205442688570d6e 0x1ec44298409081a 0xcae42c84a10822 0x204429844d10a1) (w 0xd62226c50310c6 0x140c431844d1612 0x1136040885310a2 0xc02281c9c3188d))) (q (q (w 0x1b5628985278a72 0x155c28f89c317fd 0x1b5424f857b0bae 0x140c1de83c907fe) (w 0x140e428885f10c2 0x245c372c3370975 0x147c28983270696 0x140c4314a278aae)) (q (w 0x213442b85011866 0x1a040408853102a 0x281c3bc8a1910c2 0x21741c982d50ef6) (w 0x30d2281c85f089a 0x270c5fa4a5b8b26 0x2a8e1fe8303122e 0x270c1938c2d1471))))))) (q (q (q (q (q (q (w 0x2d3e1818313122e 0x212435f85db0afd 0x2d3c20280e1187a 0x214c4288aa3077a) (w 0x1de450c86810102 0x296c43189550dc2 0x271442f850310b6 0xb54226885d167a)) (q (w 0x140c42d832b10c2 0x1a04040885110be 0x1de450c871310c2 0x2ac216acb3d152a) (w 0x58419387d5024a 0xcdc18187f7122e 0xb541ea840107fa 0x113442e89550dc2))) (q (q (w 0x2cfc040885310a2 0x1754185408190c2 0xcae2c8858885ab 0x2a02226c16117c9) (w 0x140e254830b06be 0x176e42f85ff1095 0xc4c20246818102 0x21441ac8680969f)) (q (w 0x17cc4318b090d03 0x216a584c08110be 0xf5443185f508ea 0x2043408b091386) (w 0x2e6c429468190a2 0x27ca040c0810d02 0xf7a340c0ef01da 0x26ba1efc431019a)))) (q (q (q (w 0x2c26217858b0216 0x10825b3c5550bbd 0x14a42ab4b83907e 0x127c2bd438f871e) (w 0x2f1657c849a9773 0x15fa5e3c0e117ed 0x10c25edc42f077a 0x2ff442a4be5864e)) (q (w 0x127c19540818102 0x42405e80de97eb 0x11641804c09820e 0x30d63ea8c3388ba) (w 0x144c28e836b1795 0x30e60e085ee9797 0x15a42d981fd1776 0x14cc53684f10c4e))) (q (q (w 0x14541a5852c9887 0x311e29986270a26 0x69a626c71f09d9 0xb626784cd005a) (w 0xe2c1c98bc110b9 0x314615187b0989f 0x13c44a283ef1595 0x31565be802c98a7)) (q (w 0x159c0e08c2b0769 0x10ac2878c578ad2 0x17bc62982ff0b6a 0x13c462a89451596) (w 0x14d41d7856698a7 0x2041b98c5298b3 0x316e5f0830098a7 0x155c28f8513067e))))) (q (q (q (q (w 0x31761c98c5509b2 0x16442f5816518a1 0x13245ae83bd0af6 0x127c3bc8a190102) (w 0x2d745f08aca96bb 0x281c42f808118ba 0x2154629885d0ef6 0x2f8629a851296bb)) (q (w 0x31262568c4918b5 0x289a629c3370809 0xe4c5ee8acb09b2 0x12b4624885d10a2) (w 0x1dec36f8a0716ba 0x214c3fb88550102 0x2d7602a81de944f 0x14f6289851d0a7a))) (q (q (w 0x289c624c5cb1091 0x1b941ba4a2790be 0x2b2a372c3270696 0x13c44a28c5b87e6) (w 0x317e29a856698bb 0x2f2261ac1611869 0x17aa5e4c327084a 0x30d442a4c618b7e)) (q (w 0x289e42987f7144e 0x2fb21efc3df0855 0x18942f58af3141a 0x1b5424f857b0b22) (w 0x214455183bd07fe 0x310c42e8bef10be 0x14ec506862687ff 0x286436f83fe8dab)))) (q (q (q (w 0x312404087790ef6 0x149c31343ff90be 0x1b961c986e49547 0x10c436a8b5d0a39) (w 0x1b7c42886e50dab 0x1724623885d0ef6 0xa8c2f746e590a6 0x216425686e497db)) (q (w 0x214c42a885f07fe 0x117c59d43ff944e 0x21544298a2707fe 0x13c462a43ff8fee) (w 0x289e26c8bec8dcb 0x1ce40b285570f62 0x111c1fe4b3b9266 0x311e0da8c4c888f))) (q (q (w 0x21741c98c491675 0x313642f80810dca 0xf5c631c123085d 0x3196616834113e6) (w 0x1b9442e85211899 0x216c257808110c6 0xbfc1f7834e989b 0x1f52633cacb0bce)) (q (w 0xcdc0b0800518ca 0x21445ee84050602 0x319c26c84c10606 0x1c4c250808106e6) (w 0x313442c85c90ef2 0x214c42d885f10aa 0xbba1ffc3ff0fee 0x1ec41708c4d8546)))))) (q (q (q (q (q (w 0x5840b28b870faa 0x2ab41774c658102 0x1ec417082a30c4e 0xe4c0b081650faa) (w 0x24cc39c8c6510ba 0xffc04087f710aa 0x214c61a885f1892 0x2ca21ffc7f710aa)) (q (w 0x176c1ff4aad867e 0x194a2edc49707ff 0xffc42985db08a2 0x1de450c857a87ff) (w 0x176e1de8af688a3 0x2b2a61ac4d90999 0x2c0c62b4c6589e2 0x17bc2c885b505fe))) (q (q (w 0x218c27889451596 0x2b1c5ce857c9607 0x17ac08e82410b22 0x1ec442482a31096) (w 0xe4c59d81650a3e 0x1fdc1b98b0310ba 0x25545c489330eca 0x218c21e87791432)) (q (w 0xffc42f85fd10aa 0x2e1420f4b038102 0xdcc5b883bd1677 0x25545c48863087a) (w 0x2c0c42f83ff0bfa 0x312442a88510fee 0x9c42df4b0390be 0x2e765be8bba970b)))) (q (q (q (w 0x17bc2d9836518ad 0x310c27889450ace 0x310e04083730a66 0x179a633c7610bdd) (w 0x155c18084d90b62 0x303e607851f0a72 0xffc2fe89330e72 0x21741c9808110be)) (q (w 0x312442a8b031886 0x30e42b44c4390be 0x17ba61cc53309ee 0xcc0834c698542) (w 0x31b62d98bba98d7 0xd7c2b68a6d03ea 0x144c540851506ba 0x303a61cc5331872))) (q (q (w 0x12b461c885d0726 0x24cc39c8373082a 0x217c1ff85fd0b92 0x21545818c4310b2) (w 0xbfc3294b038102 0x13ec0c785be8ca7 0x2c0e5fe8b02981f 0xe4c29085770ee9)) (q (w 0x2bfc196885d16d2 0x217c1ff85fd087a 0x148c360457790b6 0x141c18383050082) (w 0x216425084c10a1a 0x2a54563857709e2 0xefc1e08b890e26 0x2bfc4aa8779167a))))) (q (q (q (q (w 0x20440a884d10ae 0x216c196885f0bfa 0x10626c83ff087a 0x1ce42ba8a131621) (w 0xe4c29085570eea 0x172442c84f110ba 0x17f404084d90082 0x10f442d832d10be)) (q (w 0x315c42e404187fe 0x16d4308851f0a42 0x179c2f782ff0b22 0xdcc49987651596) (w 0x216c42f85fd0102 0x218c02083ff087a 0x217c6248b0310aa 0xb8c1728bba8083))) (q (q (w 0x10fc3ea862705c7 0xc743814575886e 0x155c28f85750832 0x13d442e8393122e) (w 0x205442684b909e2 0x10442a832d0102 0x1b84499873909b2 0x2c0c42d89551712)) (q (w 0x15de42f83ff0bfa 0x2c340ec83c10c9d 0x10ec21c86cb1096 0x143440a884d10ae) (w 0x302c57f46c18bfa 0xc1c18288510d82 0x216425084c10606 0x1c4c50c8a950aee)))) (q (q (q (w 0x25543bc8b3d1712 0x216c196885f0bfa 0x136442a83ff1606 0x2e72182c85f1892) (w 0xc7c62345778a82 0xe4c48b855b0aae 0x215c28f857710ba 0x15de25c85cf109a)) (q (w 0x159c266838b1085 0x15d40dd84d28d83 0x1b0442e89170606 0x179c2f785b30aee) (w 0x212221cc4390876 0x179c2c8857d0482 0x2164250843b9096 0x1ce43708a190872))) (q (q (w 0x17f449989550ef2 0x216c19684af10be 0x10442a83ff1606 0x217c62483050102) (w 0x3044360885c8873 0x214418083530aee 0x1ce43708b89077e 0x17f4499895515fe)) (q (w 0x216c19684af10be 0x10e442a83ff1606 0xc142f385b30b62 0x217c62480410102) (w 0x15f415a884a8083 0x108428685e70b22 0x2cf45c48a19152a 0x172425089550ef2)))))))) (q (q (q (q (q (q (q (w 0xc1421c804110b2 0xcb442f85fd0102 0x2ff41ff8b0310b6 0xc161df88208083) (w 0x21221ffcaf918bd 0x134e42c84398b9a 0x281c1bb80950ab9 0x1bcc1b1835d0dbe)) (q (w 0x308c1c983271502 0x13c442e82d50baa 0x105431783730952 0x134c26c8863087a) (w 0x315204ac0810082 0x173442c82d58952 0x10404080951092 0x214c6228850812b))) (q (q (w 0x10442a80950aeb 0x17542818766812b 0xdcc20a84d30aef 0x20402080950aea) (w 0x21743ab878a812b 0xec1c58393072a 0x1042b98815109a 0x304c39c403b8c5e)) (q (w 0xcb41c985210aae 0x13c426946c1887a 0x204360870390ba 0x1b0626c885b0c5e) (w 0x10f442d832d0075 0x102c17e403b90c6 0x10f40208573081e 0x17bc317803b18a2)))) (q (q (q (w 0x218c36085e70b22 0x214421c808110b6 0xbf628f86228077 0x102e13482df1775) (w 0xc0439c8bad1411 0x188c28f836b0aae 0x18bc1c9840b0c4a 0x136457985eb065a)) (q (w 0x20402085a50bce 0x16942f3885b0e06 0x215404080410076 0xbe4276403b812a) (w 0x32c125440f8b3e 0xd8421546c184c2 0x14845fd470386d6 0x13c4264885d0b0e))) (q (q (w 0xdcc26c8b71189e 0xff421b886310b6 0x2ac40928a389043 0xcdc3b289d11792) (w 0x10dc2f385910c22 0xe4c1ea840106b2 0xc02421c8630a42 0x2c0e5e08a3986ca)) (q (w 0x21742f385a709a6 0xd641ea88211086 0x104428885b0c5e 0x270c1ac48438102) (w 0x210c5cec851161b 0x10404a803b10a6 0xe4c5f4403b90aa 0x18441c58a4c812b))))) (q (q (q (q (w 0x17dc37e87650922 0x25142c88933087a 0x20420c885d09e2 0x215421e85f70076) (w 0x216c28f8c229087 0x2e241c980950aae 0x24cc4aa885d0e72 0x10404084d909e2)) (q (w 0x215421e85f70076 0xe4418e8374949b 0x2b1c1f280b7184a 0x216c1968aff0a46) (w 0x1644308851f1846 0x1d943708b890bce 0x213442b893312aa 0xec04080410ae6))) (q (q (w 0x210c42a843d0bee 0x1be457f4843949a 0x2122526c85b0956 0x53441a4bad8d7e) (w 0x146450681f91096 0x210c27d41f98216 0x20d60408af310c6 0x7e40fa83650ad9)) (q (w 0xc0419385190ec2 0xef41e5841f083a 0x20d452684750baa 0x10f404080410bd6) (w 0x25545c4885110aa 0xec43185f71086 0xef42c18c2083f3 0x2dc2526c475106b)))) (q (q (q (w 0x216c57f8bc9877a 0x1644308851f149a 0x10f4020837303f2 0x24cc3b2885110aa) (w 0xec42189551712 0x20d20fcc8630bee 0x216c28f89551712 0x1d942c886110a42)) (q (w 0x10f401d85f71266 0x100241ac04110aa 0x20d423a4843866e 0x1644308852110b6) (w 0x20402081f90bce 0x24cc3b28855087a 0x20d601d88630bee 0x10421e85f71499))) (q (q (w 0xf9418e8c24949b 0x30aa5f4c49106ea 0xe542b8878b0382 0x2b1c05b8be90716) (w 0x216c1968aff0a46 0x147c41a885d149a 0x17bc2c885a90c22 0x1b845c481f90bce)) (q (w 0x24cc4aa86fd0eca 0x1042b9884d10ae 0x10f42fb803b0102 0x20820fcc85510c6) (w 0x20861ea8359188a 0x7e441acc4510a5 0x8e45d64a4d8082 0x217458184ab0b1e)))))) (q (q (q (q (q (w 0x1844526885b0a42 0x17bc2c885a7051a 0x100407088210bce 0x2154040835907aa) (w 0x1040fc885310c6 0x214401d89330eca 0x10dc1ac88509043 0x1040fc88531042)) (q (w 0x208603380a486b3 0x218c2fa857510b5 0x7e602081f906b2 0x1ce42ab840b05f9) (w 0x216c2bb8ad085fb 0x153c2d288530c02 0xe4c17e8933173a 0x2bcc01d885506e6))) (q (q (w 0x16942f384d90bd6 0xee04081f90082 0x102c17ec5410c45 0x14fc3b343598ec2) (w 0xd6442e45758602 0x16942f58af30076 0xee040804103f2 0x2062c38baf0b11)) (q (w 0xee01d85470081 0x1da2020c437092d 0xb4440b41f9864e 0x2f2c17f83de8a8f) (w 0x16442f44577979a 0x205e18684cc8ed3 0x2142022c0451549 0x312442f4a4d902e)))) (q (q (q (w 0x2c0e0fd81de954b 0x12b428e851300a2 0x2fda5cec3851346 0xd2456c8bad866e) (w 0x13025d7cb9d064e 0xc0c42c8be98942 0x2ff61c089a317f7 0xef43828bfb07f9)) (q (w 0x2ff41938ad917f7 0x1de43898baf10b6 0x217c2fe803b109e 0x16d42f54c0b89b2) (w 0xc3c4a384049823 0x27cc1e68842928f 0x302e60588629087 0x21742908baf10b5))) (q (q (w 0x147c01d884f0ace 0x17f449987650c22 0x302c2f3859110be 0x16c45684baf90c6) (w 0x14e429983011817 0x304e4d184ad0a26 0x1f54180846b17dd 0xc9c19d842116a6)) (q (w 0x2d4e42f85fd1826 0x2ff41938bfb0839 0x30f42be4bfb8bfa 0x205c2c888590942) (w 0x12bc5fd84d90bce 0xec4278b5310b6 0x1c4c4aa8b89175e 0x217c2fe87791432))))) (q (q (q (q (w 0x2ebe044838896a7 0x284456c8681064e 0x13c41de8c3b080a 0x105442a8705061a) (w 0x2fee1f783008d03 0xea41d18bcf15a2 0x213c3fb81670f16 0x1a045f64c138076)) (q (w 0x2d4c5a587b11826 0xec4278855154a 0x1bb42094c1390c6 0x30ec18483e30cf2) (w 0x130400d8303063a 0x216425084138986 0x217c42784d90d02 0x216c3d884150b9e))) (q (q (w 0x12443bc87131826 0x2d2c3d8886317da 0x24cc5a9838b0dfa 0x217c2fe803b154a) (w 0xfb45f7468190aa 0x1bb6382830d1876 0x30ec180837d1651 0x17ac57983589653)) (q (w 0x12b459485b11816 0x30fc26b43598dda 0xc3440b84f5080a 0x128451384128ddb) (w 0x216c25786ed10b2 0x1ec42e7885f06b2 0x1244340884f1696 0x24cc3bc86fd0e26)))) (q (q (q (w 0x2d4c1c5885f0bfa 0x215401d8415154a 0x22c04489f286b3 0x145c011892a8827) (w 0xef420e83270712 0xcd2340c3fd080a 0xc0219ac6970da6 0x14ec31146d38b62)) (q (w 0x102e3b0840b1257 0x26ea1acc35910a1 0xd141c48a278826 0x1bb2552c03b109e) (w 0xc341eb8aa5095e 0xec42788510e0a 0xfcc1f789428ddb 0x2d4e5ba83009653))) (q (q (w 0xd6442986ed10a9 0xe1402881de8ddb 0xc041f98bdc96eb 0x1c561b38a0f0e2a) (w 0x1c5436ac9c30da9 0x144c28e81fb16ea 0x152c5e14715868a 0x2b2c2c882ff0c22)) (q (w 0x217c42d85fb0bce 0xc0c2234bc390c6 0x12845fe84c1068e 0x2f641804447928e) (w 0x16c42bd83bd1386 0x13642f38bc30b22 0x216c25085fb088e 0x90c327444790be))))))) (q (q (q (q (q (w 0x1b442c088490072 0x101418483bd066e 0xc0c18e801b07fa 0x205442684c10986) (w 0x136421d431d90a2 0x111a21dc491063a 0x1c4c50c843b0716 0x24cc3bc86fd0eca)) (q (w 0x1c5442d85fb0942 0x312401d884f10a2 0xc0221dc85f10a6 0x10ea223c9c317e6) (w 0xd643768859095a 0x2f541c3435990aa 0x10ee18689a3128e 0x10ea19ac0430669))) (q (q (w 0x15da376c70507ae 0x30cc2184577868a 0x10ec06484048e2b 0x214421dc705061a) (w 0x1d325e1c03b109e 0xe24193850f1732 0xfb41e6849f0826 0xef461d877d1422)) (q (w 0x21842e18705061a 0x2f0c428885310be 0xf361ac803b109e 0x1d3601d8b9d109d) (w 0xc9c1a48bad0839 0x17f401d884f0e9a 0x1d3642f84171712 0x144c1be834918a5)))) (q (q (q (w 0x1d341c585570a3e 0x1dec503803b109e 0x214442f85fd0b86 0xf3442c84ad09b6) (w 0xd64430885510ba 0x2ee434043cd90a6 0x1de46178b891432 0xec42785c3082e)) (q (w 0x29b443185930bfa 0xef41d483ed07de 0xc34382843b1876 0x217c429803b109e) (w 0x1d3602883848d03 0x210c5ccc3490a3a 0x251c55e85350602 0x2e34256803b109e))) (q (q (w 0xec42788610d02 0xd6442a83cd10a2 0x12b46178512879b 0xec42783450dda) (w 0x2a92340c85f0be6 0x213c186870507ae 0x2ddc28946ed8076 0x1bb442c84ad09b6)) (q (w 0x17cc2c986810716 0x213c1a2886110be 0x1b52340c85d0076 0x1a0443186ed095a) (w 0x214401d884f068a 0x1a061e6835910aa 0x2dd236ac6ed10a9 0x147429b8b8d068a))))) (q (q (q (q (w 0x215436a84ad0a26 0xec42783cd068a 0x213a1e6c8510d02 0x2f82340c03b0876) (w 0x3345ef46d58676 0xd144a184310ddb 0x1e2c3bb88549087 0xd64186877d0752)) (q (w 0x213c1e684af0d02 0xf2438246818076 0x2dd62c9866c954b 0xc22340c68110a1) (w 0x130c33a801b0d9e 0x136c1cd83990b2a 0x215c42e8b51127e 0x1c4c42c803b109a))) (q (q (w 0x309a00dc5c30ef2 0xc9c029841d066e 0x15ba5bbc381070e 0xc0c48f84d91852) (w 0x21644308b77123f 0x213c248801b173b 0x24cc37e84a10076 0x1de438989551712)) (q (w 0x17ec43085c310b2 0x217426d831c975b 0x286438984a10076 0x17ec2e188590ef2) (w 0x214c5d68b9d10be 0x2e24250803b109e 0x21643bc871312aa 0x217c2fd88610b86)))) (w 0x173b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(13,2676402504871364726517221707983961544855265326),(22,127558852821160),(29,70375053058094),(32,1843293),(34,2028463814962558657141726528421931),(64,9003105606939157643476),(70,936862535235272838),(74,911162559152462534475478999119),(93,126033542186047456325828627),(140,76171477315286115515269330),(148,14631010459),(149,123709286916303),(184,80273610948643),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(194,14905419600110310195234),(195,92918531571846),(196,95117554827398),(197,99515601338502),(201,194621209362531),(208,133605092925590),(209,10847144912192706764806),(210,623993417178057513059625566343),(211,11275657350),(212,15436415143),(213,15436406918),(237,10994736874783114616842),(239,11544125578),(240,15704883371),(241,15704875146),(249,124523344187269095199424524),(252,114363101438023),(290,282280554095039643588122443794),(291,2312442300355490579888528234397714),(293,12081062034),(294,16241819827),(295,16241811602),(303,127243722429311588778786836),(362,1121529913650512103),(369,1139514620849135662),(382,1139544862318100653),(386,2332724719933924086383570313297926),(388,1468216364308684806),(389,1094504467595583690),(396,1035945575999725770),(398,4126125166350716609874630299189001480890335278),(405,133605830836341),(409,12175256455500821782538),(410,2150183031385254387290908018622491),(411,968356942274371630),(423,8634067138824709456076),(428,75264561504019033132597294),(454,1139544311555875029),(455,111225898334040836526432333),(463,14362984543),(481,1522279352254496851),(482,1522266157712302098),(483,1522279351851835410),(486,73148683065276400143138862),(495,8929215044004330766538),(511,8892389116998885998797),(517,76473745668181516768051246),(519,7545947725658798511526516850327592),(521,932325396946477102),(523,15790989454375851376731),(524,2596450522304480526745389639598159),(525,16980353181),(540,7986798638),(541,1040449725382909998),(547,1139547610761879756),(550,76472675351653440488325151),(552,316949526648509678744729534546),(569,1135030266232520860),(570,133606435078190),(593,194620672491619),(594,194621209395299),(595,1067481768574460076),(597,15705358563),(598,16242229475),(599,16242262243),(605,14429634631),(616,1044962122311188519),(617,15436013614),(629,132503769120913),(630,13282196222757367775272),(631,13282196226605859799080),(641,73450951463264434129682638),(659,139104127639764),(662,12684976266),(663,2515288693821595292415957181939761),(664,13429788193594314162220),(670,1058470171004977307),(675,517286693199637728055947449898243027591197),(677,9298244509318241714380),(698,9335174031211086184660),(699,623994928667413969166757707983),(700,7707632599821125204926016757661747),(719,13724918087124272185396),(720,13724936101522781667380),(721,13724936103172250435636),(745,13318999609771288756258),(746,133606569500718),(749,120410281820243),(794,1945625415956480094),(801,14351864145614343323654),(802,2941243),(803,14499438098204019736582),(804,14315123789751604543522),(805,117659825176744),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,123709353361454),(810,3449143),(811,13245293700469504655382),(812,3514655),(813,3547451),(814,21270183513565901537836806884918157372),(815,3350799),(816,14499591230488700059682),(818,3318039),(822,114852675792886374056296508),(823,3547423),(824,14647165183078376472610),(825,14794739135668052885538),(826,14499591248083033849922),(827,3187043),(828,3187015),(829,139104933011640),(831,3350827),(832,73148535491323810466725934),(833,3383599),(836,1364661064025686110),(838,11179303431549678649392),(841,3350833),(842,1135043461982617785),(843,14315123807345938333762),(844,3285347),(845,3383607),(847,11179258364214034874390),(850,3547447),(853,3383611),(854,2580783),(858,13872496542762679066649),(859,276899573672717494080737837652922234094832241273937966),(862,80273610948675),(863,316949526648410567114448322582),(864,12416606363),(865,3318091),(866,3318099),(867,14942313105852063088706),(868,80273610948709),(869,15052993570294320398402),(870,80273610948638),(873,139104933028044),(874,1085496717980852429),(875,1035908187906162790),(876,262466865186225991416331452422),(877,3023183),(879,3481935),(880,3514703),(882,136905372786914),(884,1089951383434608754),(886,8080624278169260875822),(887,1044962122311319758),(888,2842911),(890,1121528814205984976),(892,134156727894099),(893,1080944184179867760),(897,130306826453197),(898,127008023134415),(899,702641815480746012),(900,1116972981198831736),(903,1508776252101541982),(905,3449191),(906,120410080518298),(910,1094503916765806638),(911,13318999627365622546498),(913,3023211),(914,2973999),(916,2974043),(920,1139543212648169617),(923,1053922586415644778),(925,3121521),(926,1661898639432138846),(927,316949526648496164097959379024),(928,279807093712985205293582057552),(930,3121523),(931,3039535),(932,3039595),(934,936862535503929483),(939,132506722107537),(941,21270183535853054370894114311654572088),(942,3449209),(943,1090000867430719627),(944,136901614207022),(945,62871780481828375611097134),(947,1139547611231781084),(948,136904768422005),(951,9150666052579115155654),(953,316949526759199150935728914488),(954,2596457951153752811171401891020880),(955,6509936657),(956,1891582220428034142),(957,1909596618937516126),(958,1117024664487215302),(959,2842959),(964,623996742093045890855978270924),(983,684627416971264024),(1001,76171477306278366437572812),(1018,94905289075256003880435741),(1035,1044962122311327951),(1037,80273610948662),(1039,80273610948666),(1040,6494033123002691993736),(1042,927821796849270862),(1044,1135006073687965820),(1046,981864992377716826),(1048,1008886590141939807),(1049,810746350761476242),(1050,1094503916496437294),(1052,1085489020191482032),(1053,20106703344301110340738612848971055138),(1055,896305464665092210984210620443),(1057,8670960626971994349614),(1059,136347428249630),(1160,133605361377478),(1161,1008885488952279089),(1162,13429788191944845393964),(1163,12322934001327489499206),(1164,1612353544764842051),(1165,1612353544764842019),(1166,14430126151),(1167,7261699388077718534159857162657838),(1168,11142049619144025038865),(1169,3383655),(1170,1135039057694302232),(1171,2941231),(1172,9150621011627119288416),(1173,1139544861915447469),(1174,932357836364718222),(1175,1094503917638443206),(1176,13872496542763753201752),(1177,1860057023036440670),(1178,8855473062466563088465),(1179,1080943081916342302),(1180,3481959),(1181,15680263944040574664742),(1182,316949526759199144338659147832),(1183,4868347795984599954895245522173998),(1184,316949526759190142087810760792),(1185,1058466873409683663),(1186,136905574195431),(1187,118211460325511),(1188,15034073183),(1189,116562259992721),(1190,116562125742219),(1191,11142297321521979711530),(1192,9039999100585275711690),(1193,1661854653933240334),(1194,1927611017446998110),(1195,118210788794503),(1196,15705260155),(1197,16644751479),(1198,16644882551),(1199,15034171487),(1200,11142315338119512449038),(1201,1360145914559447054),(1202,932354533937168400),(1203,981898531575742554),(1204,14020088512500382261301),(1205,15532689992000989839430),(1206,132505379938511),(1207,8892366588004559020166),(1208,12416606354),(1209,1139543212648366288),(1210,1139531662541144204),(1211,1139547611231568050),(1212,103914385932346),(1213,16175079631),(1214,92919001415816),(1215,968387732895285383),(1216,103914385932318),(1217,3514721),(1218,136355885326525),(1219,2744623),(1220,15101288661),(1221,3383643),(1222,138553095839802),(1223,2842939),(1224,3416379),(1225,2580767),(1226,707150362641645626),(1227,3121499),(1228,1134987379708313724),(1229,1008886590141939808),(1230,20771479616325677961960456857401491490),(1231,16980386013),(1232,2072801),(1233,1040449725382910154),(1234,15101305051),(1235,1139531116141191322),(1236,16980386011),(1237,3481903),(1238,11437814556505862881302),(1239,11585361489697134043162),(1240,2547999),(1241,16616688732438838669006218255830958086),(1242,113257818808398),(1243,136353267245134),(1244,117658147283078),(1245,9664471086),(1246,316949526648410562715864842254),(1247,3547439),(1248,1950085030084919310),(1249,16980353243),(1250,3416445),(1251,16643973150),(1252,136354475204704),(1253,2580791),(1254,1139547611231699122),(1255,1094504467595583658),(1256,3383631),(1257,9335169526511208890573),(1258,3416411),(1259,138547123134494),(1260,132506252443860),(1261,1121524414682103910),(1262,136354475286653),(1263,136354475286558),(1264,136355549806721),(1265,1139543210836205744),(1266,136354475286582),(1267,121508719665298),(1268,13825204270),(1269,14631485535),(1270,990912328639307915),(1271,136354072559711),(1272,108203325499062034197168166),(1273,80273610948654),(1274,15034138719),(1275,126458870415455),(1276,1053905541636317214),(1277,8929278097140443013215),(1278,8080597228530393317516),(1279,1117019166458519654),(1280,118211795427475),(1281,9150670557827942449320),(1282,126454307012635),(1283,3481969),(1284,133605831188693),(1285,9298167939323382202461),(1286,129206173802669),(1287,1135039063399211180),(1288,1080987070167130256),(1289,3383659),(1290,94905289007684416478355482),(1291,136351858401432),(1292,3449203),(1293,792727552393306248),(1294,3383667),(1295,132506721845357),(1296,9298244509318241452204),(1297,986406530189934742),(1298,3039601),(1299,932325396811882542),(1300,3039543),(1301,91580484731311107074310191),(1302,292170776262191403615400542222),(1303,1400645325454360590),(1304,1135043461982617789),(1305,2028404384168011861222355525255174),(1306,113647623803040771750133816),(1307,1008885487810895901),(1308,14832795857),(1309,108203214751035348977377327),(1310,1135043453391888414),(1311,3416435),(1312,2474746160557867102811193612845078),(1313,8707872123468460720224),(1314,11142315338119445266446),(1315,114856992344515369245704252),(1316,916113412504594915006008148018),(1317,8486466158039661658246),(1318,1044962122311262254),(1319,136347495784491),(1320,1008889885857407005),(1321,85768416772121),(1322,11142297321521912561678),(1323,3121467),(1324,14056968456310526197786),(1325,7707632599821125231960260919255132),(1326,1058466322848465038),(1327,72846488503903778604712080),(1328,129207784038539),(1329,111225898279992692725637137),(1330,279805884528902140591339610126),(1331,1139543212648317098),(1332,129207650312287),(1333,139104060407925),(1334,1139544862318485724),(1335,123155503636504),(1336,15033163830),(1337,916112505662629218849355423799),(1338,139102919475402),(1339,1008892084880662553),(1340,968389381894381715),(1341,85771571437598),(1342,12507342870528068485154),(1343,123154966773785),(1344,8707921672962785788108),(1345,15033163822),(1346,139102986403957),(1347,128657893703775),(1348,3481963),(1349,267427390867306544109615136794),(1350,139104060407989),(1351,94905178363249321801343002),(1352,109412288167125514036142127),(1353,302090014530698913198681440282),(1354,3416427),(1355,2974007),(1356,761188061149233288),(1357,133605831123122),(1358,139102986403949),(1359,15975429839976319565866),(1360,1139545411738575036),(1361,1139539913106686140),(1362,1040451924875976911),(1363,1843419),(1364,39881586274345164168450753425477959726),(1365,1058466323049865370),(1366,1139539913509396685),(1367,940873120095352196768440483900),(1368,1094495120404332698),(1369,111225898334040836727767088),(1370,1040449725315760270),(1371,114363102093451),(1372,1058469622188753101),(1373,15101239507),(1374,1117025214578606288),(1375,968389382498762887),(1376,986406529518493846),(1377,292170473846260052021756608534),(1378,1085497267669557424),(1379,12765709902292852490266),(1380,14832787660),(1381,1135044011537268948),(1382,118207903088787),(1383,968389382633021643),(1384,136905574187238),(1385,16443515093),(1386,136904768757973),(1387,1085491219147604166),(1388,4612217496515839148106),(1389,779209057533853835),(1390,123709488275606),(1391,267427390867306544109615177754),(1392,1843405),(1393,136905573728361),(1394,932353984919879819),(1395,133605361377430),(1396,1139539913039519898),(1397,316950433490457350055029080124),(1398,15101239453),(1399,1058466322915647686),(1400,1139544861244612796),(1401,16712106153),(1402,79168461332495),(1403,120410617782426),(1404,132506252378321),(1405,316950433490470860304155344952),(1406,316949526648410586908073803802),(1407,2596450522304259152304606664081487),(1408,2028466290842674116885172300431366),(1409,15906201738),(1410,1099011915513651410),(1411,1139544860908822701),(1412,6369280803736156874078517545369659),(1413,1135037413930541228),(1414,1139544311086112814),(1415,132506990739625),(1416,13356005721448725102666),(1417,109412682498185),(1418,109413823348873),(1419,1121528813870252208),(1420,856686849419560108616812060701),(1421,9298244509318241820880),(1422,2474718920436061845925864246206506),(1423,7933050324479871901834),(1424,702645114417438744),(1425,7674638260566769148044),(1426,1040449725517127830),(1427,1053962173263995023),(1428,1103511116020621519),(1429,111225898279994892151955529),(1430,1094492921111724078),(1431,8670983144970466771151),(1432,129758143275051),(1433,15101231311),(1434,94905178255162380384550943),(1435,111225898279994892219064399),(1436,1085494518957285542),(1437,856691382891383663476418658335),(1438,1873567821918552158),(1439,8121147438),(1440,1715941834960584798),(1441,316950433490457350055968620636),(1442,124524082295755813140832345),(1443,6789090952341408063623),(1444,124524082349806706056069180),(1445,6509936665),(1446,1085496716772638893),(1447,127008022642823),(1448,4868347795984599954885349917376558),(1449,9335174029561348980940),(1450,132506990280809),(1451,316949526648410569313740013594),(1452,15101296721),(1453,316949526648410568763380154394),(1454,11544125595),(1455,2596457951153457568663688704139290),(1456,2596457951153826575622001205403677),(1457,14430126215),(1458,114363102478471),(1459,7626502960197445134178155145658417),(1460,39881586274345164168450755624635547694),(1461,932356186828890247),(1462,139104060145821),(1463,15975411822828426936342),(1464,126458267320526),(1465,126457931743278),(1466,114852675792889122835365948),(1467,470986523040219317629535855494125098590254),(1468,856691382891383663475881893919),(1469,13208413754460270772294),(1470,136904701657257),(1471,134156726853715),(1472,9298276039463033012434),(1473,492786358887057991742693032035886645616699),(1474,1135041812513849533),(1475,1085464823485284383),(1476,3514715),(1477,76473524199155247959220377),(1478,1085482423053721646),(1479,1843281),(1480,1139544861982810325),(1481,14630510638),(1482,1139544312227045589),(1483,2596457951153457577688481755783197),(1484,1058470171206344843),(1485,8255135790),(1486,2765621836168703714470074780747164548315447342),(1487,1121529914053157077),(1488,8117274542246028501131),(1489,1094501717474189519),(1490,8523328116587884527662),(1491,1562819447629987934),(1492,856692290065372727563801321501),(1493,76473524293742936171790551),(1495,932356186828841099),(1496,13097485548602093813766),(1497,282281160218219458583758716934),(1498,111528129788949442427977788),(1499,69823399119504082419146798),(1501,98967590600750),(1502,134156727500883),(1503,14056968456310526132250),(1504,76171514199766513923891408),(1506,16175079636),(1507,14429085719),(1508,126458267287635),(1509,9298240006267967611082),(1510,76171182131347190535807180),(1511,5111766455643455185869535104852172),(1512,7505328437694266426254685337501780),(1513,111834677768453349784174674),(1515,1058466873409659034),(1517,7505036313162774394761121958354994),(1521,1139531662541144212),(1522,120960977158219),(1523,126035239624324992524451900),(1524,108203214805083494590242886),(1525,130870832208791221827944477),(1526,16712007833),(1528,120960976511003),(1530,133602609111139),(1531,14429634643),(1532,16711614581),(1533,16443400396),(1535,9335169527061367455956),(1536,66498742345067553988214924),(1537,968389378673074311),(1538,1139544311555596466),(1539,1139540454606749727),(1540,7822248248550802792584),(1542,14429085767),(1543,76171366630320822544023764),(1544,136903493353653),(1546,139095536574510),(1547,6509936669),(1548,1139543211641512093),(1549,1049439879589732502),(1550,139104597278877),(1551,1139514621117661230),(1553,57494040027610030316549776647161339950),(1554,282280555201983913344918634514),(1558,66499000721093870488698926),(1560,7627097173532032990508998829146153),(1561,14832853149),(1562,127008761233513),(1563,132505110683753),(1565,1089990971021230278),(1567,11275657367),(1568,7505368051775523558423482646446130),(1570,1094503916765896750),(1573,851274898848587915),(1574,136901815566489),(1577,968382780797624366),(1580,1085496718383489169),(1581,9298280544163245916381),(1582,9298280542513911357661),(1584,9298280542511964815540),(1585,990912328638898323),(1586,9298280542513911357652),(1587,136904768323630),(1588,16712007849),(1589,828755250437603473),(1590,9335174032305966874670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eb61c0834718a5 0x213c248801b123e 0x24cc37e84a10076 0x170c42c87790e26) (w 0xc7200dc5fb10c2 0x1adc1de857b0bae 0xec5ce84150036 0x1de450c87130942)) (q (w 0x17ec43085c310b2 0x2e3442e401b90be 0xe2c248831d09b6 0x128401d884f0036) (w 0x286438989330dfa 0x21842e188590ef2 0x216c428885f0bf6 0xc7633a86ce8037))) (q (q (w 0x21541e686810035 0xb7c60f401b86b2 0x138c0cc84c286b3 0x1f5422f8c1c8333) (w 0x2cb42ea8c22879b 0x10e4499467588ea 0x6c33a88590873 0x19d642886fd1316)) (q (w 0x218c33a85f91095 0x1a0619383848ceb 0xef41ec8ad90826 0x134c41a86b788ea) (w 0x213c431801b0876 0xe743c5838b0076 0x217442a86750922 0x11d41e983008ceb)))) (q (q (q (w 0x214241ac31113e6 0x2dfc20e46758cea 0x103a48fc5f51622 0x7b432887210eaa) (w 0x96c2ab855b036a 0x2cb61c5843a881f 0x205442b84b9081e 0x185c3808a070ae6)) (q (w 0x148437f89c50c22 0x134c43188510bea 0xec42786fd1266 0x103e431885b0bea) (w 0x1c0636387530b3d 0x214c2098681123d 0x16442c383d507b2 0x1d945c48a950c22))) (q (q (w 0x17344998955167a 0x10ec42c84ab1092 0x14842fa803b109e 0x1e2c428885d10b6) (w 0x103c248838b073a 0x6c42a88630cea 0x2bcc205440f90ba 0xc02205c5a50bd6)) (q (w 0x10ec3c583a31746 0x1a0642a86758eee 0xf5442986010871 0x1a0442c84ab0b0e) (w 0x169401d884f0dfa 0x2184207840b10b6 0x10ec568440b8036 0x213c20584910716))))) (q (q (q (q (w 0x218420785a50076 0xf32205c8550036 0x102c42843cd82c2 0x1d041c58bb68817) (w 0x184430b85d11706 0x262c5098933138a 0x103e29086fd0dfe 0x213c2078b2d0921)) (q (w 0x1df2207c85d0076 0x174618684398952 0x2dda340c03b109e 0x1bf45c484910716) (w 0x212a37fc93312aa 0x17dc340885b081e 0x6c20588630b9e 0xe2c248440f90aa))) (q (q (w 0x24cc37e8681975a 0x216c2fa88490b8e 0x103c42983d508ea 0x102c00d8855061a) (w 0x214401d884f10c6 0x7b40d98224881f 0x216c55485210ab2 0x1e2c36586b70d26)) (q (w 0xe2c1ce83990736 0x1ce43ac84910bc6 0x24fc499859b0dfa 0x213c42688570bee) (w 0x216426d85c50076 0x164449f422590ba 0x216c25585f50b0e 0x89442983d5188a)))) (q (q (q (w 0x215400d840b10c6 0x1bfa112c851081e 0xc3442a8601167e 0x212a207c03b109e) (w 0x171c37e89330c06 0x103c42986811092 0x215418685d110b6 0x213c00d840b0b9e)) (q (w 0x117c631440f8076 0xf6c3fb81610faa 0x103c42846818826 0x1bf45cd8932881f) (w 0x127c37c841e8d27 0xc0c3fb8b51023a 0x25542c88b8916ee 0xe2c4258605127e))) (q (q (w 0xec42786930922 0x214a349c8590b8a 0x1082349c693161a 0x214237cc9551712) (w 0x102c112840f0d26 0x2142112c01b10aa 0x102e01d884f0cea 0x103e12d83eb0e01)) (q (w 0x104c4f983490709 0xe2c1ce89470f16 0xf2c2d385868d27 0x185c20786108dff) (w 0x26ec4a586b6881f 0x311442984750796 0x215401d884f10a2 0x1c7235bc8630036)))))) (q (q (q (q (q (w 0xd1420983850746 0x102c26986b68e03 0x19ca35bc8550036 0x156c3a884df03da) (w 0x96c1cc859f0aae 0x2cac308840f07d6 0x24cc55487390eca 0x1adc42d85f50a42)) (q (w 0x218c205885909a6 0x215440a884d10ae 0x89442e801b0ae6 0xec33a884e87d7) (w 0x2144568801b10aa 0x218400d83eb0b4a 0x1ce42eb855687d7 0x14845a089330c22))) (q (q (w 0x25545c48b3a8817 0x1fdc2e8885b0c02 0x1c1448883bd10a6 0x173c4288b3f061a) (w 0x2d12207c03b109e 0x216c2fa85211266 0x136c59f88630d6e 0x6c112840f10b2)) (q (w 0x167e1f5885d10aa 0x107c20e83570669 0x255439c8b890aae 0xcec49643359266) (w 0x1a4c5cd83348ba3 0xef41ea83d910a6 0x213442b850108ea 0xcd626d803b109e)))) (q (q (q (w 0x216426d8c150aad 0x2cfc499873910ba 0x214c300840f091e 0x167c19a885b161a) (w 0x214459f840f10b2 0x8941f5840d0812 0x89600d885510ba 0xe0219ac3610acd)) (q (w 0x160c40b43eb8676 0x103e27889450e0a 0x14641d089470ec5 0xf641e585d50602) (w 0xf64200459f88ea 0x22420983370ceb 0xcdc33a89f28d27 0xcde3498385067a))) (q (q (w 0x161a16ac4f105a9 0xd242cf46b7879e 0x11d41ec894713e6 0x167e23a83cb12da) (w 0x251c3bb83370f15 0xc0219bc03b109e 0x12ac19b871d8dfe 0x213c430840f0b3e)) (q (w 0xe8438e43378076 0x103c2cf84ab066e 0x2144430803b109e 0xcde112801b10aa) (w 0x135a207c1c10add 0xe1a38ec9f3004a 0x1d0618689a3164e 0x25b22b5c51f0ad5))))) (q (q (q (q (w 0x10ee382843b0796 0x2af41c283610f11 0x1ddc3c583a90d26 0x213c2cf843b0b9e) (w 0x1c741c3443b8076 0x2e64180883507a6 0x11d623a84a90daa 0x152a2cfc2630495)) (q (w 0x13cc5874335866a 0x1084378815a8d27 0x10ec42846f1823a 0xcdc112801b10aa) (w 0x14cc23a8abc8877 0x104c1ec8a7888eb 0x2eac55e471d870e 0xea423a871d061a))) (q (q (w 0x1ddc3d8878b10a2 0xec42785cf1696 0x215411283370876 0xd7c564401b8036) (w 0x14245958044844b 0x1dec5b48a95140e 0x215c2e484a1167a 0x14842f9803b109a)) (q (w 0x152a022c85b10ba 0xc0c19c84c109b2 0x2f3219bc387070a 0x8c5a784ad0a7a) (w 0x10c4616830f0712 0xc441c4443b868a 0x49450889f30826 0x10c41ef84ad019a)))) (q (q (q (w 0x210c4a183450aee 0x7660ec850c88eb 0x1c121edc3db18c5 0x14f618684050192) (w 0x152e06680c51649 0x2ffa2bbc7590bb9 0x17ba38ec2ff0a7e 0xc02152c4f5054a)) (q (w 0x24fc430475386ce 0x177a3b1c5910b4a 0x1bb4215478984b6 0x2d5a376c339134e) (w 0x269c085884b0c06 0xb1c10182390a92 0x213c31086250b12 0x293240ac85b0076))) (q (q (w 0x24cc39c855709b2 0xc345d648358a42 0x6c21e885310a2 0x215e01d884f10aa) (w 0xf4618083d118c5 0x11d242bc85710c5 0x12bc41a443b8876 0x21242e5843b10b6)) (q (w 0x112c3ea848d086e 0x215400d843d10a6 0x217c2f9803b109e 0x2f9223ac85d10c6) (w 0x147c20985070246 0x1c4c54a856d066e 0x1fdc3bc8b3d170e 0x21642e480450942))))))) (q (q (q (q (q (q (w 0x10dc421885710b6 0x217c2f98449088a 0x112c3ea87770f16 0x6c431843d10a6) (w 0xcde01d884f10aa 0x11d442c843b0089 0x1ddc3c583370752 0x111421b803b109e)) (q (w 0x1f5421e88530892 0x215400d88630896 0xd1c5d2404590be 0x214219bc385070e) (w 0x27b41be89f312ae 0xe8c18083cf0856 0x27cc18788508877 0x289c1c28387068e))) (q (q (w 0x112c3ea804507b6 0x10dc431843d10a6 0xec42788550036 0x1ec421d878a88eb) (w 0x1f5402283db1696 0x214c01d884f0896 0x10dc42a8863087a 0x21543bb84750036)) (q (w 0x54402e812c808b 0x1ec406c82e10296 0xb8a21dc7f702ca 0xb8e05480a70386) (w 0x11d655b805d029a 0xd841b182e30c4d 0xc3c4f98a010602 0xe141c3847510a2)))) (q (q (q (w 0x31404b810285c7 0x1fdc170844d02a2 0x1ec4171841301a6 0x10fc3ea84371696) (w 0x213c42a80450036 0x280421d42e38076 0xc044288b4b0f62 0x10fc3ea82e30746)) (q (w 0x6c21b804510aa 0x26ec01d884f10a6 0xb942a442e390aa 0x16ac31086250baa) (w 0xcda21dc3a30602 0x2d4c43043d187a2 0xf4442c84a116a2 0xe1c42d83030bf6))) (q (q (w 0x6c21b88430dda 0x114171803b109e 0x2ca41028548889b 0xb8460383cd02a2) (w 0x1ec418080d90fee 0x213c22683a31696 0x10dc02282e30076 0x2f8a1e6c8550036)) (q (w 0x104e209812301a6 0x11400d8437079a 0x21541718b4b0f62 0x1d8a1e6c03b109e) (w 0x134c42d88150c06 0x10ec19b87010956 0x217c42583db0d02 0xec427848b079a))))) (q (q (q (q (w 0x1141718c170faa 0xcde42a801b086e 0x2a542608c370a0d 0x12843bc8b3d0e26) (w 0xf44193830310b2 0x210c42d8385070e 0x1ec21e6c03b109e 0x305c3ea8b4b0826)) (q (w 0x1fdc5c380aa8827 0x217c1ed89f3005e 0x11d41e884d3079a 0x1bb442d86030826) (w 0xcdc1d4884b1086 0xec4278b4b0f62 0x1141718c170faa 0x26ec42a801b086e))) (q (q (w 0xb640a3401b90aa 0xb8e4c782c2808b 0xec42786531665 0x114c24c401b8036) (w 0xcde2d985ea8077 0x189c312853f0da5 0x17c21e6c4f706b2 0x8c43b08bbb0b66)) (q (w 0xf462b3856f0a82 0x15b4311822b18d9 0x1d842f5441386b2 0xf3420986190a82) (w 0x21841e8c3d109ee 0x218c320885d0c7e 0xfcc18044138c76 0xd641b286230877)))) (q (q (q (w 0xf362af84f7079a 0xd645dd85b30c45 0xd662b48b0f0456 0xf341ac854118cd) (w 0x217431f88610826 0x215431d88630c82 0x113600d849b0827 0x13c424b83ed16e5)) (q (w 0x113431b886115f2 0x218c31c885d0826 0x2b5443044758036 0x2be423a801b0c6e) (w 0x218c31c885d089a 0x104a226c01b0826 0x104e226801b1342 0x188a226c5ad0c49))) (q (q (w 0x1b8439544758b5a 0x1756230849689a7 0x1d82310c65b0585 0xd642f886538a82) (w 0xe8418085b1079a 0x218442e886307a2 0x6c31f86410c76 0x25ec42e43598826)) (q (w 0x6c20988630c72 0x21544d0835910aa 0x262457c401b86b2 0xf36100862286b3) (w 0x26721e8c49f0985 0x107a209c59d0b36 0x3240bd45f1822a 0xc3c20246818052)))))) (q (q (q (q (q (w 0x256c186895c8da7 0x1c0628c88748ddb 0x185a3b0c4a90a39 0x13a44ce476385a2) (w 0x17d4557477789ce 0x45c08d864e8f17 0x20563028b788fab 0x20d623384630601)) (q (w 0xebc4f148438926 0x3c006881a9097 0x214e2308626909f 0x213a42bc1670f19) (w 0x127c61a484f8012 0x216e0b087d690b3 0x1eca42ec2630c49 0x14d42b6486182ca))) (q (q (w 0x247e1ae835090c7 0x29c05481c31625 0xb7416c884e925b 0x53405f8150927f) (w 0x2b40e58b22817f 0x7f41008626934f 0x175e2eb86109377 0x2af24f1cb7f1621)) (q (w 0x2adc40d49f386d6 0xa7c4274a11818a 0x3142004a278532 0x27d453cc3d7149b) (w 0x73c5df4aa992be 0x2992557c5190c2a 0xd9c28c880d039e 0xc0425784d90742)))) (q (q (q (w 0x135c26a87851506 0x9404583d50792 0x1c40278831157e 0x152c4d1830d0712) (w 0x11fc4af894913ea 0x5b60b687ce8a97 0x2acc2bd8a6b1025 0x18cc31687430e9e)) (q (w 0x1b4c4fa4a658c62 0xb1c1614a6b9292 0x18c453286270cb6 0x185c11c8a5894cb) (w 0x2f3c28f8a598b16 0x28545414ad58a32 0x2a1c3c587650d56 0x1543fd82d115aa))) (q (q (w 0x2d8c40987cf1062 0x270c619810b018a 0x10ac21a843707e6 0x100440686310c5a) (w 0x25244af83010792 0xf244a48acf13ea 0xea44af89f50602 0x20c2567c9490746)) (q (w 0xb4456f4ad5818a 0x285452b878a95bf 0x28645e94b0d85a2 0x204c16387270c4a) (w 0x75c56f8a8b0a12 0xdc43fd87cf0a3e 0x18cc0858427024a 0xe1256fc3bd0c62))))) (q (q (q (q (w 0x2c4656789490112 0x2c96187808b0705 0xf5c526843512bd 0x20c2593c9f512be) (w 0x27d45928b271622 0xe1a588cacf1292 0x20c2592c30f0116 0x27d45678b2514f2)) (q (w 0x25244af8b11068e 0x2c9e4e1842e94f3 0x20142178c3314a5 0xce41808a0114de) (w 0x2c9441883d714f2 0x25245888347159e 0x27d253cc95f13ea 0x29344184acf87fa))) (q (q (w 0x10bc567830f149b 0x2cae0b78a6e9623 0x257c216812314f5 0xc3c4188a79100a) (w 0x2cb64fa8acf1292 0x2cb4599cc3302d9 0x29e43c2880512be 0x2cee62d85e6965b)) (q (w 0x1e144028b3312bd 0x4940b64b3394f2 0x257c5968b33085a 0x2cb653c8785100a) (w 0xce41808a011655 0x257c59683471062 0x25244fa8acf061e 0x2cae4028a790f0a)))) (q (q (q (w 0x2b42596c2410af9 0x155a565cacb181e 0x28f426d857b144a 0x18c4319862d1022) (w 0x1c644df8962944b 0x15b426c82190982 0x10c4038836b1636 0xc0419e8ab7070a)) (q (w 0xc0c187883112de 0xf5c54384b90c66 0x2cac1ea89fb0792 0x2cce4a489f512be) (w 0xe041a389471061 0x25b44a4895f13ea 0xf241eb89491666 0x2cce4fa895f1656))) (q (q (w 0x2b2a535c02314d5 0x27d44af83d50792 0x1e141ce8a250972 0x204c290880514f2) (w 0x27ec599880d150e 0x27d44af83d5101e 0x2e62512cb2b077a 0xc3c418830106ce)) (q (w 0x29a44a4851313ea 0x2b2c3a98aee9597 0xf541e484ad0a26 0x25244fa8acb87ae) (w 0x2962595ca6912be 0x1fec256851f05a2 0x2ca402a851d0a32 0xd9406283011062)))))))) (q (q (q (q (q (q (q (w 0x2afc318862d0802 0x29a421a810b086e 0x250c4fa8c330f9e 0x293252cc95f1292) (w 0x2afc21a8a59156e 0x204c5128a691656 0x12e44af894913ea 0x29a45658a74944b)) (q (w 0x29364af894913ea 0x10c40b6c45f02d9 0xe245358831009e 0x29e43c288051292) (w 0x28944fa895f07ae 0x29ae28f855a94b3 0xa342bd8a290511 0x28a62f385ef0b22))) (q (q (w 0xd9c406822314c9 0xef456f838b12de 0x1fec0eb80490216 0x2a1c53c87850862) (w 0x29341ea89fb101e 0xf5c18788310972 0x29641808a251386 0x257c4fa83c91292)) (q (w 0xce4180496f9506 0x27d41e4896f14b3 0x2c424b7c95f1292 0x257c4a489f513da) (w 0x20144af816d12de 0x5b65128a790f0a 0x25be1fe86810809 0x202418684af09ae)))) (q (q (q (w 0xd1c53489f502da 0x257c488894912be 0x25240b68809061a 0x28e42184a2593ea) (w 0x257c402854b1346 0x5b440489f5144a 0x5b44048aa51292 0x5b64af894913ea)) (q (w 0x152e4a4870513e9 0xb442558591155d 0x32c443858f0b16 0x30cc55b87e31062) (w 0x42c475843706ca 0x2bdc3818a750856 0x11fc318862d0672 0x2b3c187854b02da))) (q (q (w 0x1c0e4af89f51292 0x1464443851f16bd 0x31411c883100aa 0x10042c5810b0fc6) (w 0x2ac4475843708b2 0x29a452689431652 0xc3c2a586310c5a 0x2b3c381830112be)) (q (w 0x5b423f89f51292 0x31c4f68830944b 0x12ac54d8a090802 0x257c3818301144a) (w 0x2524567830f0a96 0x116453b470393ea 0x2804537816d08fe 0x2524567830f1062))))) (q (q (q (q (w 0x10ba512c9f512be 0x20c44af8a251552 0x25244fa8acf061e 0x19b416887e2944b) (w 0x27b4526c43708b2 0x29d447588e70c5a 0x257c4a48a25068e 0x1c444e2816d08fe)) (q (w 0x1c0c4fd84d90982 0x27dc3198acf0606 0x29962f78bf90a96 0x43421684590fc5) (w 0x183c1614a6f8216 0x1c6432d86310a12 0x2a0a53cc711152a 0x13642608a7903ae))) (q (q (w 0x27b253cc9f70c66 0xd1c53a87031676 0x2a96512895f1292 0x49413580fb01b5) (w 0x2714526842d07f2 0x179453c84c10e22 0x29945378aa509b2 0x239c18186330c5a)) (q (w 0x27dc38189fb150e 0x29d4475800b0a96 0x25245678a25068e 0x10040b6847f12be) (w 0x138c53e40db93ea 0x13045e881d3047a 0x248c50e82c30582 0x1dc43b282d10cb6)))) (q (q (q (w 0x18b422c8a4d0fc6 0x257c20a86310c66 0x5b423f882f11be 0x23a44f6859307c6) (w 0x23ac4438a6f01b6 0x27ec512834714ea 0x152c4fb895f150e 0x239c4a48acf0606)) (q (w 0x36e0b6847f0e06 0x10d4200805515a9 0x257c06d8a690a3a 0x25244fa8acf061e) (w 0x36e2a58703095a 0xd9455b8aa91061 0xce421a830f0856 0x252456780db0602))) (q (q (w 0x85206dc9f512be 0x75c4a941d38d1a 0x13c218454b9566 0xe24011868d9062) (w 0x257c06d83d7080a 0x1f8a381c94913ea 0x20c4218812502be 0xe8c3cc8703061e)) (q (w 0xf2418083d71292 0x11fc4af89f501b6 0x1a341c2470382da 0xf5c4a48703128e) (w 0x1a364fa895f01b6 0x27d406d83c914b1 0x1a364a4895f0d1a 0x85410c89131485)))))) (q (q (q (q (q (w 0x6742638719137e 0x2241808a8306d6 0xe14418830300e2 0x11fc3198b650702) (w 0x27dc1e483d702da 0x1a3421289491346 0x29c44fa895f01b6 0x27dc1ea8b2b13f6)) (q (w 0x1a3421289491346 0x28e44fa895f01b6 0x257c06d83c90d1a 0xd741da40db93ea) (w 0x1096063817e82db 0x10d421883ed1471 0x1a36133824a88ff 0xe1a381c58f0b0e))) (q (q (w 0xf542c74711923e 0x161c133858e9063 0x7a4519491f87aa 0x247c125858e83d3) (w 0x6fc0d3491f87aa 0x10124a4c4cd09ae 0x1ab41614953861a 0x221c0eb88e292bf)) (q (w 0x27de35682be93eb 0x2c0c28949fb8426 0x90440f4a258a3a 0x293618684d69487) (w 0x1c1a532c47f0709 0xc344a44a6982d6 0x29c61a2851c94df 0x1894311836b08e1)))) (q (q (q (w 0x15ee250857a94f3 0x1562541c2230f1d 0x17ac26c8591176a 0xc741844a878bde) (w 0x28fc2bf431d85e2 0x2aa64df8210954b 0x28ca557c2410509 0x1432565c2f70962)) (q (w 0xc3426a4acf864e 0x2b7e0ce84a295ab 0x146a57bc61d1709 0x146e19f843106d6) (w 0x135a4fbc9f7042d 0x1562012c025004e 0x18c44fd4b1189b2 0x2cae0ce88e093f7))) (q (q (w 0xafa599c4f1099d 0x4aa59dc23b0596 0x2cfe24b849b08c6 0x36a5a2c35f0709) (w 0x18cc2bd4b4b892e 0x25c42f5457b8c62 0x18c62c48587019e 0xd8428e4b518b4a)) (q (w 0x2143c24b5f8a2a 0x1d43c94b6980f2 0x6a5b4cb690ffe 0x2cac43749e993d2) (w 0x203408687ea9657 0x14dc28a4b73911e 0x2de61c9837696ef 0x18d259bc641166d))))) (q (q (q (q (w 0x243744a9f953e 0x2440f4b7f801a 0xf825c1c00f001a 0x1b325c3c42707da) (w 0x2e360078009001a 0x2e6e2c48a9b0d29 0x133a5cec4a909ad 0xfb41ee4ba58952)) (q (w 0x16ec55085bc9757 0xe541ce88b48b77 0x10f421f87f09543 0x2ed657c856e975b) (w 0x2ede443843f0fb1 0x64a5dcc5330ad1 0x2f0e3288bbf8e1a 0x5425e6c32d06e9))) (q (q (w 0x2f3e233849906d2 0x2f4614d82a10011 0x2eb43f0844b11b9 0x125c5708476975b) (w 0x2f562d2862297a7 0x1ba5ecc4a110e5 0x1be05280ab06d2 0x133a5eec36b0a91)) (q (w 0x16445de4bdf89b2 0x282e5d68a0a977b 0x202a5d6c49f17bd 0x2f743124bdf8a42) (w 0x2d8c0784bdd8c46 0xeb41804be18802 0x2f960fd8b8c97c7 0xd944cf89c308e1)))) (q (q (q (w 0x10c25f7c3f30836 0xed25f9c34b024a 0x22c3664bf985fe 0x26944014bfd8112) (w 0x2ffe4cf88130bee 0x1562603ca090925 0x6e41774c0b89b6 0x2a6c1804c0f8376)) (q (w 0x188c5f786269827 0x3056278856897df 0x17c2093c057024d 0x28642c045f18c0a) (w 0x307e2998622982f 0x1eaa0b7c16f0f55 0xcb44014a5394a6 0x308e19684209843))) (q (q (w 0x2f4a613c4f11011 0x1c18b4c2987e6 0x1cfa615c3e11876 0x142239fc6390a42) (w 0x10f44014c2d83ae 0x92c0058a24985f 0x161c2c785a9186b 0xb1c0a74c378952)) (q (w 0x12a461a4c398f9e 0x30f627f802c986b 0xc344004c43831a 0x311e2008314988b) (w 0x1c06780c7188a 0x1b3418988009893 0xf72624c0591892 0x1b32627c315000e))))))) (q (q (q (q (q (q (w 0x313a628c31307b2 0x3144627c301067e 0x164624858f1536 0x311a624cc450952) (w 0x13fa623c007018e 0x694377818d16ee 0x16ac62386cd0626 0xd2c1e785870b5e)) (q (w 0xc0454d8515188a 0x6962548c4916be 0x184430984431871 0x17dc4e389330eca) (w 0x204c2c883f70c6e 0xc541e5838d0b0e 0x1204002804d00ae 0x28240d28803069a))) (q (q (w 0x14545af851f0602 0x31143ff84a91892 0x16bc61a41a59022 0x12a454d83cb0b0e) (w 0x30e60c78c3c986b 0x170461ec24b0b11 0xc0429a85391872 0x140058315186a)) (q (w 0x12a40d2830b188a 0x30d42938b809873 0x69418584a918a2 0x1dea0d2cc391002) (w 0x2df45c645278bf2 0xc2c27a8be4986b 0xc0462786ef16be 0x169c62284a918a2)))) (q (q (q (w 0x692377c1a50b52 0x2fac3714be5986e 0x20140a789170f9e 0x1b3424980cb0182) (w 0x17dc11c87ff0606 0x304003824a8183 0x20340ef81f70ff6 0xd841b188030dea)) (q (w 0xc9c19f835d06be 0x31141808b5f17ca 0x163c0d285a90b4e 0x30640986ef0952) (w 0x3042c38c511001 0x12a45a840c18952 0x1bbe2d383008197 0x92a37acb5f0601))) (q (q (w 0x32c060800b0b52 0x6942548631034a 0x2f9454d86f497cb 0x77461a4beb8952) (w 0x2f942c485a917d6 0x12a40d280cb0182 0x69629a83008183 0x30425480051291)) (q (w 0x77a581cb0317cb 0x25225f5cbe50322 0xfbc1ee8c35800e 0x92a61bc4a90182) (w 0x26fc37b4c39819e 0xcfc4b78c36988b 0x30e42c48a9b0602 0x2fac581830b17ca))))) (q (q (q (q (w 0x2c0e06084a909ae 0x163a5f2cc350495 0x12a45f58be51606 0x1dbc4974b038182) (w 0x20023b7c4a90182 0x2d7c3b783010dfe 0x200237fc4a91606 0x2e342d785870796)) (q (w 0x6fc37f8b77034a 0x1454060892f09ae 0x4b2060c4a91606 0xd141c241bf80ae) (w 0x1fec2fc88128dff 0x23ac31f890e8edf 0x24ec3bd4b0393ba 0x1be249dc5fb0942))) (q (q (w 0x10443d546f9822a 0x2fae570830097cb 0x10ee570843b092d 0x155a61ac32d1205) (w 0x1d143094c378e72 0xb7416c8b8c988f 0x15743bb855a9893 0x1afa627c77b140e)) (q (w 0x41a628c28f0476 0x1b2629c03101de 0x544313804906de 0x8ac5c64c558296) (w 0x17346134c578462 0x2da2613c7f9138e 0x1a3262dc3a50762 0xf2c2008587018e)))) (q (q (q (w 0xa6c5c6468d9536 0x3044074c5f8542 0x2882633c80918c7 0x3c39b4c6d89ee) (w 0xa8414d8bd1001a 0x31c604f810898df 0x1ce421b8a9d0ab5 0x31ce1c989330832)) (q (w 0x42400f80a31421 0xbbc6388147020a 0x8c4115884e9423 0x31de29c862698eb) (w 0x31e643a81cf0a31 0x21457a83a310d1 0x75c3804c7b9092 0x1d0c4df8213039e))) (q (q (w 0xd9c43786410aba 0x31ec1c58ae106ba 0x8a41dd47019092 0xfcc2da8497109e) (w 0x159443b87010602 0x17ac43287f90432 0xbb42f781c509b2 0x213c11488568777)) (q (w 0x1fe418085b50e03 0xbb42f781c50bd6 0x16d61dd849b10de 0xfaa42bc23510ad) (w 0x21ac4348875061a 0x15742ac83930a42 0x19ae320866b140e 0x21a4085808502b5)))))) (q (q (q (q (q (w 0x414508814701c2 0x5943eb87b300d2 0x8dc43e866b02c2 0x8640c885b304e6) (w 0x16d427d84d905d6 0x21bc42b8877038a 0x17bc1dd849b01b6 0x21243fc82ed0bd6)) (q (w 0xeec24d886f0e02 0x1fe417685ef038a 0x8a4117884e8777 0x19ae22a84968b6b) (w 0x1f5c380c835092d 0x1fe40b3815f10de 0x31f62da88578f1a 0x36c2418aa710d9))) (q (q (w 0x1bc630286f098ff 0x28c640c01f0069 0x11dc1fa8109020a 0x2f8c11b40a386ca) (w 0x5743d94c8395f2 0x118c22787d70146 0xbb424d8c8308c2 0x1fe463e8191031e)) (q (w 0x321606b81088147 0x2572643c08510d1 0x255428e88790952 0x196402a8875082e) (w 0x56c0df812d065a 0x41407080c50de2 0x42c619886d0c0a 0x31c44348147010a)))) (q (q (q (w 0x1ecc3eb80d71422 0x59c0b281610f1a 0x10dc051886f13ca 0x219442482eb05da) (w 0x31fc63e83bb10f6 0x31c464040a38ff2 0x35c6428151020a 0x12a443a41bf831e)) (q (w 0x31f40df88609423 0x21bc17682eb0ff2 0x1fe20dfc0a30932 0x216a430c86f02c2) (w 0x126443787f9037e 0xc9c63c41bf8146 0x84c1bb851f03ae 0x281c4d586df0ab6))) (q (q (w 0x31c62db830090b7 0x64450783670c4a 0x21e4508802c98f3 0x1dec2e1895d0a96) (w 0x31e4313887d0bf2 0x21dc27f863d10b6 0x21941758219046a 0x31f40c783bb10f6)) (q (w 0x6fc1c580a318fe 0x216e3fc8849010a 0x59c508c49710dd 0x1e340518c898ff2) (w 0x21e242dc85b1917 0x170c4ae86ed0872 0x17e42a58c4f10ea 0x279431383e310fa))))) (q (q (q (q (w 0xe8c43b8c790602 0x219c6458235074e 0xbac10c88711032 0xeec43d88651092) (w 0x1fe463f8c7d04a2 0x21a40df838b0146 0x30fc26a443990b6 0x25744ad86ed12a6)) (q (w 0xf8c43e85f9189e 0x31e418089e50c4e 0x8d41d3887709fe 0x21a421c8af518f6) (w 0x28c0df838b10b6 0x31fc63e818f04a2 0x1fe443283bb10f6 0x21c440c886705d6))) (q (q (w 0x2b4c2f540a38432 0xeee10084a6837f 0x2e1a21cc3f315ed 0x16ac5c844a7819a) (w 0x205624188148ddb 0x20ca40cc6391565 0x17e459d4833801e 0x216e31b8b749093)) (q (w 0x2c623c5c6390f15 0x17dc3fa48718902 0x2ace2408ba88feb 0x6a0ccc5c70331) (w 0x5e45654ad381b6 0x2bd63018c2c9597 0x2e5a57bc2f51849 0x17ec52d4b198bf2)))) (q (q (q (w 0x256320809494b7 0x31b2586c6391619 0x18f44a04b3b831a 0x2bee31b8afa9283) (w 0x1dd258ec4811639 0x190420c47758c72 0x2bfe3008afe8833 0x26725bac63d1861)) (q (w 0x12cc3bb499d896a 0x104e25a84128eef 0x1be241dc4b31075 0x17f42a346f98c0a) (w 0x2a1e31c8a868a8f 0x31ca514c5cb1451 0x140484b8788fa 0x11ac5c5408f811e))) (q (q (w 0xe3e31c838e8123 0x296a5bcc47d16f1 0x120c3784a5b8c7a 0x2bee2f98afa8de3) (w 0x2bfa20cc47d0831 0x17d439f4aff8902 0x24ee2e4893a8e7f 0x2e1a2a5c6390a95)) (q (w 0x5843f84b878c82 0x17042c44b8b91d6 0x8c6014b919536 0x130626d84c0972f) (w 0x29925d4c4a10985 0xe543d34c03868a 0xcb458c4c259176 0x30c638684a4985b))))))))) (q (q (q (q (q (q (q (q (w 0x133a61fc4d91441 0x1640ef4c4f89fe 0x77a636c5150a26 0x273c185805903ea) (w 0x174e2e984ec98e7 0x31e63cc83971159 0x153263ec2d110b5 0x1c2263fc51516be)) (q (w 0x322e004800d001e 0x292a18ac31509ad 0x2332525c0050692 0x1432646c8c90b26) (w 0xfbc2004c8f865a 0x1ca6394850c9923 0x324e2a085bb05f9 0x1c244cc859316fd))) (q (q (w 0x3256004800d001e 0x24006800f0301 0x5ee007817a992f 0x177a2dfc3ef0b7d) (w 0xf545b14c9989b6 0x8c02786cc9937 0x31fc1008514993b 0x32861118784993f)) (q (w 0x2882651c0c50d99 0x2d0442d44fd89fa 0x18525a0c6370be6 0x1d945dec41f177a) (w 0x17dc4aa89331712 0x2d062e18b40994b 0x202a575c5f715d5 0x32a64078ca78182)))) (q (q (q (w 0x32ae15084f50bdd 0xa1a656c2a10bd1 0x311c2be4caf8482 0xa6c64b4c478be6) (w 0xdea656c5e9195a 0x36a658c4170dc2 0x14743e24cb38936 0x3400787ae996b)) (q (w 0x2c1c3124cb78012 0x340048736960f 0x240be4cb9801e 0x244124cbb801e) (w 0xc7265ec00f001a 0x186c2b44cbf87ce 0x8c41774cc18bd2 0x188c2b085e89987))) (q (q (w 0x331e4938214998b 0xbba664c10d0fc1 0x1d242be4cc5998a 0x9042ff84a115ea) (w 0x332e278802c8e93 0x1d1e2be87470421 0x332c36b84a1033a 0x86405185cb0482)) (q (w 0x2eec0eb85fb192e 0x299c65c881f0456 0x340048b7f02fa 0x16942d98c97001e) (w 0x8ac6618cc50b22 0x13643b44cc385de 0x28642618cc58afa 0x1abc250819d1272))))) (q (q (q (q (w 0x332c15f86d70d62 0x9042e585ff03ae 0xb1c5338cb91776 0x27345bf817d1706) (w 0x340048c971066 0x330c16d82df001e 0x330c16d82df109e 0x333e2d285e8999b)) (q (w 0x2a4e30181d71525 0x3346456832d119d 0xc02669c6030585 0x4746644cd5875e) (w 0x8c427b8cc09993 0x188a660ccc3199a 0x2a5c1424cc38bca 0x330254bc19d15ea))) (q (q (w 0x17943124ccd85d2 0x29a2666cccd1982 0xa8c65b8ccd0836 0x3c00489a11336) (w 0xa6c1508541001a 0x194c6604a699982 0x172c2508a968ca7 0x1b5c5c18a978482)) (q (w 0x1ba45348653005a 0x3c0048cb9139a 0x213c64b800d1066 0xa3428f85330a82) (w 0x194e66082a10536 0x13bc1ab83e70e3d 0x16042be831f036a 0x84426184c70a1a)))) (q (q (q (w 0x17ec25081d7152e 0x1a8454489391356 0x904142869d147e 0x31ba38fc5cd033a) (w 0x2dfc5c1871f14ce 0x1b2435e86d7139a 0x173c2a7817f02fa 0xa8464b884f051a)) (q (w 0xa6c0048cc10536 0xa840068cc10542 0xa6c0078cc10536 0x325c6658cc10542) (w 0x2eec660829b0542 0x5fe66082a10536 0xbf235ecac916c5 0x8ac66085690bca))) (q (q (w 0x5fe329817f05be 0xbf62ff85fb1119 0x1eea2f2c5cd11ed 0x272c16245fb81ca) (w 0x272e07084008ca7 0x3400780091335 0x52c024806c94d3 0x4743e7406d82a2)) (q (w 0x120c3ff4a97822a 0x17ec4354bbb8902 0x58c0b287988bf7 0x3306006801098df) (w 0x1046208863f0921 0x3400780090dad 0x2dfe0078b7e999b 0x261e109898706ed)))))) (q (q (q (q (q (w 0x674554caa90c69 0x33661d4856e99af 0x7a2293c6390a4d 0xf610a8211007a) (w 0x1954142828d05dd 0x7a616382b10ef2 0xa2a66dc4250801 0x153266ec0b1047e)) (q (w 0x9640c2436f86de 0x5f225bc4b70362 0x22b266fc0ed01de 0x1a42374ce1810a) (w 0x852671c14b028e 0x12f45574ce5832e 0x18d43ac86a50bbe 0x13c42f744bd9266))) (q (q (w 0x1f7c22f862499cf 0x2322674c8cd117a 0x10ec2f54ceb8b96 0x21d40ce88f28877) (w 0x2bd2676c21512c2 0x2c1254cef8a42 0x33ce063840099e3 0xb8e30282e30841)) (q (w 0x177a67ac4450d8d 0x112441d460f8c1e 0x33de1388b909077 0x33e622484450d95) (w 0x64a224c44919e9 0x16745e14cf58e16 0x7ac48a4bc38b26 0x24562ae85590732)))) (q (q (q (w 0x19422ebc5d70921 0x130a67dc293051e 0x2cb267ec4db033a 0x23342fc88c9191a) (w 0x33ac25488c2965b 0x4741e24cff8b9a 0x29f653e83c49a03 0xb2681ccfb0d95)) (q (w 0x12a459c4d058372 0x2ce60ca819d1186 0x284c1618bf10a19 0xd1c1c24bf18d56) (w 0x46c3214d078112 0x342e27885e89a13 0x18d2686c3b10ad9 0x47456346218c42))) (q (q (w 0x2b1e1938345117a 0x287a18cc3a50631 0xcec28c4a1f89b2 0x1462688c5351a1f) (w 0x27aa689c535067e 0x126a68ac39f068a 0x10dc24e4d17874e 0x2a6c2c88be30c2a)) (q (w 0x127649987650b12 0x126c24b846317c5 0x346e5f1849a9a33 0x22f44f5811d16ad) (w 0x27545de4d1d9002 0xb743254bbd938a 0x348611f82c49a3f 0x434691c66b0fbd))))) (q (q (q (q (w 0x347e16c8d1e9a4b 0xb0c4c9c99302b5 0x47469288bc9a4f 0x16a414d85ea9a4b) (w 0x34ae07486429a53 0x28d2696cb9f0601 0x180c31a4a358b22 0x1694299895b118a)) (q (w 0x3ca697c6250c4e 0xacc35f402b8056 0x10c445e42b38556 0x177a698c10b023a) (w 0x10fc2f84d33836a 0x168e1f385a29a6b 0x2d5c51f810b17b5 0x2f6e2ff8d1d167a))) (q (q (w 0x2a3a69bc12116b5 0x16943124a8f8bfe 0x34ee31e8c989a73 0x192a69ec5ff1191) (w 0x14ec5ea4d3f85be 0x180c2ff88c51192 0x84413e82be9a83 0x35164ed85ee9a87)) (q (w 0x231c4ed8b9f1769 0x147c5234bb59186 0x13ba523c9cf0c62 0x13be26184c7063e) (w 0x1a9411f8cdd16ad 0x136466c4d478c6a 0x352e26c85ee9a93 0x353634186ab1a85)))) (q (q (q (w 0x12a436a8c070601 0x12940cc46d5874a 0x190c32686490e16 0x353e1d8849a980f) (w 0x12a45234d518f2a 0x128c2cc857c948f 0x193c326870d030a 0x32bc0cd81970162)) (q (w 0x166612085f9155e 0xb26a4c2351a91 0x354e2548c730ac2 0x3a46aac2931465) (w 0x8d466c4d5781ce 0x65c0f78a329ab3 0x84c10b86170336 0x29942188071086e))) (q (q (w 0x42c08e811b117a 0xafc42482c3047e 0x17e441388c11132 0x130c2cd883a9ab7) (w 0x674309861712d2 0x1474461851f093e 0x73c0e887610a32 0x209c44c8ac71ab6)) (q (w 0xbba41dc63b0bf2 0x16245cd8b9104e2 0x8640ce88c30952 0xafc10982170472) (w 0x301a6aec8cd0bf2 0x8ec15a815b01d2 0x3a41478d54980f 0x351c603828b050a))))))) (q (q (q (q (q (q (w 0x1a944aa8659033a 0x7543bc87130c6a 0x123430b4c0783a2 0x273c193851f06ee) (w 0x73c60388c30ec2 0x20ec45480851aba 0x21ac41388c11132 0x2e2437088cb10a2)) (q (w 0x18d432d89bf12aa 0x1de438989330eca 0x18ec06d85f912b6 0x14042b988cd117e) (w 0x127c26088c69077 0xe2451283a90606 0x1d43ca8a4b070a 0x230c0ce821700e2))) (q (q (w 0x53a260c85110d6 0x29941ee83f11412 0x298402a804b0e06 0x12a43b08a250016) (w 0xa2c6ab8284829f 0x13040ce81d50552 0x2264563814f1186 0x214443588271182)) (q (w 0x1f7c16582cf058e 0x130644188cd05a2 0xc545c8800712e1 0xbbc46182990952) (w 0x85c10c8195033a 0xc56428886b0426 0x355614981970509 0x39c07486430c92)))) (q (q (q (w 0x75415782a902b6 0x2140b287bb062a 0xb3c16584c11152 0x230444c883b058e) (w 0x232c428886b104e 0x26fc4aa8b890cb2 0x1de438986350d4a 0x18ec06d85f912b6)) (q (w 0xc5644188cd117e 0xa3417782d91721 0x85c10c81590512 0x230c255819d0422) (w 0x143424f8c128983 0x8e46ad83270672 0x22f446685f9057e 0x23140eb8cd3023a))) (q (q (w 0x64c0f78af48673 0x1f54321870d0c92 0x258410b819b032e 0x12e419c88a9010a) (w 0x46c11c87df0982 0x334c15f8117021a 0x17e441388c11132 0x23140eb88490ae6)) (q (w 0x8e45cd44c1919a 0x864177828d050a 0x230c255819d0422 0x33bc0b382269077) (w 0x19c438686910326 0x258410b81970ca2 0x2a544df88271182 0x196c0eb8849167a))))) (q (q (q (q (w 0xb3c31d85f90c6a 0x2bd40da860e9aaf 0x2e6c321849f0c92 0xa341428239047e) (w 0x75c108821905de 0x2d6a307c2cf058e 0x183a6adc117047e 0x190c324860f832e)) (q (w 0x356c6ab807b00fe 0xb1c167883b0972 0x23140eb88490982 0x230444c8573062a) (w 0x232c428886b104e 0x18d432d86a5137e 0x2a5449987650eb2 0x18ec2fc895b167a))) (q (q (w 0x220c06d88cd117e 0x85c0ac828a862b 0x66c0cb8aca8983 0xafc08d82cf0982) (w 0x26fc4248d5b16b6 0x17e431a865b0d4a 0x2f6e21b8bda9077 0x3a45654d579682)) (q (w 0x12f4145829301ce 0x90431a86a5033a 0x19440cb8aae897b 0x12f4251870d19f6) (w 0x23042808d570596 0x17e431a86a5104e 0x90441d81d103aa 0x75c46244bd9002)))) (q (q (q (w 0x2cb4120883b097a 0x286418a88c9191a 0x21ac465895b0ef2 0x200444185f910a2) (w 0x233445f863b01b6 0x22a45638a64862b 0x22f40858071010a 0x8746a2483b823a)) (q (w 0x65c15186430c92 0x1eec0ce8d578336 0x20ec0b28213042e 0x209c46088990236) (w 0x6d42614d5d919a 0x190c3868649094a 0x85c03d807f0c9e 0x53a6afc19d0422))) (q (q (w 0x56a0a7c883158e 0x358e10b8d6184f6 0x230c0a788a9010a 0xb4416787df1abe) (w 0x35745ad82c3058e 0x209c46088990a02 0x19646ad857310a2 0x1c4c4df89551712)) (q (w 0x18d432d88490ef2 0x2334435863b0bf2 0x14941134d5d9106 0x184c34781b30a42) (w 0x5642c886470512 0x85c2c4807f00ea 0x12e40ce84ab0422 0x85c6ab87ba8d1f)))))) (q (q (q (q (q (w 0x22a4042896102ca 0x46c11c868f0672 0x230444c8cd3057e 0x212431d85f9104e) (w 0x17ea19cc8c5119a 0x6cc17782890546 0x1ec03f86430c92 0x226410882170432)) (q (w 0x1a3e43588271182 0x46c03d8d6116b5 0x66c0cb86490c86 0xce416382cf0d1e) (w 0x1d9454a88491aba 0x19644df86a50cb6 0x18d44998b3d1ab6 0x209c460889912aa))) (q (q (w 0x220c2fc885110d6 0x22a219cc8cd0c76 0x12341938ac706ee 0x184c30a851f0616) (w 0x1a2c4ea89c50dc2 0x230c31d85f90d0a 0x30cc0a6468f8b9a 0x1e5416e80671aaf)) (q (w 0x88c32588bd0fbe 0x13d4085811d021a 0xa042678d2713b6 0x1a3c1098217032a) (w 0x17344618cff0bf2 0x2c1ee87028d1f 0xe8c19d86ff144a 0x1d445487950602)))) (q (q (q (w 0x169c3478071010a 0x33fc31885910b52 0xce446688511106 0x2fd4309468f90d6) (w 0x35125fac5f915ea 0x1eec1518bf50a42 0x271415f81650472 0x17e43428991152a)) (q (w 0x2fd62e688cd0c76 0x33bc3dd82a31a89 0x1c34544819302ca 0x349c15f87d50d62) (w 0x85c0cd828104fa 0x17e4413889917ea 0x2fd62e68573119a 0x336646389db19b1))) (q (q (w 0xcce38586c30665 0x1e2c0c98355087a 0x2a243b28cef0a16 0x26cc15f86b10d56) (w 0x3364290821d0442 0x209c46088990432 0x64a1aac8a90bf2 0x142c1ad843d0666)) (q (w 0x14940f9861715ea 0x7ce3b2863b0bf2 0x1564128839b0ba5 0x231c32585211032) (w 0x230411a822f0452 0x1562199c63b104e 0x33642908cef175a 0x1ac454481f30666))))) (q (q (q (q (w 0x8446a18195032e 0x22a42b985cf0c76 0x353439c85cd1186 0x2b3c53241f38bf2) (w 0x1f5445e870d0326 0x2a54161810b023a 0xd540f986851322 0x21403a88a90f2a)) (q (w 0x2fd4038807b00fe 0x209c44c868f118a 0x220c46685f910a2 0x21ac19c85cd0ae6) (w 0x804655864a83e7 0x1eec15182ef18e6 0x18c42d488c302ca 0xd5643585cd19fe))) (q (q (w 0xb121adc1171a11 0x65c324835b1326 0x14960cd828104fa 0x1a3e155827f02b5) (w 0x342c66585830869 0x33bc28688c7064e 0x1c343248193035a 0x230444c87d506b6)) (q (w 0x15cc2fc8851104e 0x47445e810b1186 0x6dc29085588d87 0x1e5411a8333118e) (w 0x1b0c074828302ce 0xbbc10c868f058a 0x1ce40b287bb0546 0x264454a86550cb2)))) (q (q (q (w 0x1a14343868b0d06 0x230444c8525042e 0x18ec2fc8851104e 0xb1c43585cd0b9e) (w 0xa0a361c2cb059e 0x19244d9835b0ca6 0xa3415182210bf6 0x84410c82ef19b2)) (q (w 0x21ac41388c11132 0xccc6778cd88ca7 0xb143588a071512 0x192433b835b0326) (w 0x226413e8197041a 0x173c2fc88271182 0x214454807f0b9a 0x3362106c0750f2a))) (q (q (w 0x3482199c8c7046a 0x1c2c386864d0faa 0x2a541998cef0326 0x83432986851322) (w 0x21403a88a90f2a 0x2314361807b00fe 0xb1c16782cb06aa 0x226419c85cd03e6)) (q (w 0x17e4428886b104e 0x7ce2b98883119a 0xbbc3ef81ad1a3d 0x56c07481611366) (w 0x209c4608899056a 0x13ba106c8bf01b6 0x129430984c30aaa 0x1c6c324870b04b2)))))))) (q (q (q (q (q (q (w 0x3a40d986430c9a 0xa8c106828b050a 0x59410a87bb0432 0x173c41388c11132) (w 0x19640e881d503ae 0x18d435289bf12aa 0x1de438989330eca 0x18ec06d819d1a8e)) (q (w 0xc22106c5f9117e 0x129426184c709ca 0xb0438586cf1366 0x21441d864d0c8e) (w 0x6746a3820d00fe 0x230444c8a471186 0x73c2b9886b104e 0x75c46281d103aa))) (q (q (w 0x18d432d89551712 0x1de438989330eca 0x22fc31d80db0bf2 0x192410c8ce4841b) (w 0x3a4151864305de 0x5940ad87bb01ce 0xcce41388c11132 0xf424f81b70985)) (q (w 0x2b1c07388c30a3a 0x22a41458285029e 0x82c03f8085041e 0xabc15487df0666) (w 0x83416382d10596 0x2e244df86a50e26 0x255431a87790cb2 0x21ac41388c11132)))) (q (q (q (w 0x73c466863b0bf2 0x75c46281d103aa 0x220c06d88bf03e6 0x169c37a414f90a2) (w 0x53c105ccff0c62 0x7cc0e781d7118a 0x36c428886b1106 0xd6c324414f917e)) (q (w 0xb3c0cd819703e7 0x2d6c15f88490982 0x18d432d86a5137e 0x2f6c30a420d8bf2) (w 0x3a41ad864904b2 0x2abc14582150366 0x24cc3b286a5137e 0x209c120820d03a2))) (q (q (w 0x196c54788991182 0xce640085f90c6a 0x193438684b71881 0x6740cd85990faa) (w 0x2a3c08b883b0672 0x196c35289551712 0x17e43bc8a190c6a 0x75c46281d103aa)) (q (w 0x200431d8241041a 0xce644c88c1104e 0x8a42e8854d0a31 0x2b1c14682ef046a) (w 0x83c4548795155e 0xccc038808500ea 0xce416382cb055e 0x75c0ea81d1118a))))) (q (q (q (q (w 0x26fc352820d039e 0x255431a86591712 0x53c4648ceb0482 0x36c45f863b062a) (w 0x21ac41388c11132 0x220c46685f910a2 0x283c5cc414f9002 0x1b541858a251886)) (q (w 0x21ac52a88c30952 0x345435889ab10a2 0x17e44c88b3d073e 0x256c46688cb0c6e) (w 0x1e5218ac883029e 0x1c403a8385074e 0x20044288d15062a 0x17e44c88b3d073e))) (q (q (w 0x256c46688cb0c6e 0x231a18ac883029e 0xcce28f8521158a 0x8741e789d9118d) (w 0x16445e184370b0e 0x2a2c3098617093e 0x85c10c81970666 0x209c4608a550426)) (q (w 0x1d9435889ab0c6e 0xce62fc82c30d56 0x1d41aacd170f29 0xc54462833909cb) (w 0x264459e839f13d6 0x17e4428886b0586 0x220c400814f1a4a 0x2334465863712b6)))) (q (q (q (w 0x2f3c6a9854c862b 0x9cc0c7819118e6 0x2e6c2c48b9105de 0x14046af88c30952) (w 0x214441388c11132 0xb2c16782c70ae6 0x356c18a82d10fbe 0x1c4c31a89bf10d6)) (q (w 0x18dc5ad82390ef2 0x256c46685f91196 0x220c400814f1a4a 0x1fc30789b28673) (w 0xce44628d6300f6 0x26fc3528759152a 0x24cc59e8b5b0cb2 0x230444c89550c6a))) (q (q (w 0x17e4428886b104e 0x18dc4ad88011a4a 0xc5416582cf1196 0xce60a78883119a) (w 0x1f7c19c866b13d5 0x2334441831505a2 0x87c3ca4315829e 0x12a424e89b3042a)) (q (w 0x56c46180e904f6 0x209c4608899180e 0x23140e881d50ae6 0x26fc4aa865903ae) (w 0x17e45ab82390c6a 0xd5445443398c6e 0xce41aac08500ea 0x34aa19ccd2510d6)))))) (q (q (q (q (w 0x83c145449d81ce 0x3554324849d02b6 0x1a9419c82cb0552 0x22644aa86350cb2) (w 0x17e443588271182 0x7440ea86371a4a 0x1ce45c785568673 0x231c26d84c31246)) (q (w 0x127c28f819d0632 0x1d8428e85191186 0x231419c839f1a2a 0x18dc18a81cf03ae) (w 0x214443588cb12b6 0x220c0a78801119a 0x8640ce8bb4862b 0xd5419cc213042e))) (q (q (w 0x26444d58b3d0c72 0x358a2a6c8010d62 0x255431a8659137e 0x714115864a8b33) (w 0x17ac5f682ef0b52 0x19640ad85fb0546 0x18e446383390d16 0xb1c1aa886b0b32)) (q (w 0x21ac2a682c50586 0x15364008d250bf2 0x1ac414089ab042d 0xb122ccc2c31a4e) (w 0x1a2c4c886590d1e 0xb2c29282170d0a 0xd542fc8599059e 0x209c46088990a9a)))) (q (q (w 0x14964008d2510d6 0xce610982230671 0x257a22ac4551695 0x1d43ef833905a2) (w 0x27ac68b879508aa 0x17e44358525073e 0x130a19cc8011a4a 0x15363858525894a)) (q (w 0x230c5f6864d09b2 0x291c2fd80e904f6 0x19643b2871302b6 0x22644aa89330ef2) (w 0x23142b9886b104e 0x4f7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(13,770094),(18,127008760782983),(21,117661100073106),(22,127558852821160),(29,139103322202320),(30,3367548648892260790728930442054176270729756678),(32,1843293),(34,815237854552817804),(54,66498447197157976588845200),(55,53199082445646305766228104),(64,9003105606939157643476),(70,936862535235272838),(71,13825605775),(72,9335146994218279608473),(74,111225787599529900205940815),(81,1450038),(93,126033542186047456325828627),(95,990895282651816076),(96,133606435250206),(101,1139547611231772903),(109,1835103),(140,76171477315286115515269330),(147,111610900471954),(148,14631010459),(149,123709286916303),(167,16913268950),(182,1008921229322182800),(183,83569393516561),(184,80273610948643),(189,6641602578041531351174),(190,94018043199622),(191,16980582641),(192,124804368777350),(194,14905419600110310195234),(195,92918531571846),(196,95117554827398),(197,99515601338502),(201,194621209362531),(204,13208413748962376736809),(208,133605092925590),(209,10847144912192706764806),(210,132507057873108),(211,11275657350),(212,15436415143),(213,15436406918),(223,136904298897592),(233,316946806048744545341571121166),(236,109412288162616966606446603),(237,10994736874783114616842),(239,11544125578),(240,15704883371),(241,15704875146),(244,29245612347879677896577228846636818470),(249,16616688732437931716369072554770653190),(252,114363101438023),(261,75264598447094060553265207),(262,11693407055852025952916019509374313392929077739551),(274,14832787659),(290,282280554095039643588122443794),(291,2312442300355490579888528234397714),(293,12081062034),(294,16241819827),(295,16241811602),(303,127243722429311588778786836),(317,102444862690962071608672934233114118706983670672508357146828718090),(338,136904701190297),(345,2596440611528692693474070560464918),(362,1121529914053189863),(369,232760536037143348928926007322),(382,15704481907),(386,2332724719933924086383570313297926),(388,1468216364308684806),(389,1094504467595583690),(394,138555110088918),(396,8892366595151720210634),(398,30226244894692669781499910),(405,133605830836341),(409,68009973492128327043752043),(410,9298244509318241714379),(411,139104932528309),(412,616567590109659637835119321130),(423,8634067138824709456076),(426,1013427567056904207),(428,132506252435665),(429,117570471193471488694116358),(439,1135039063398908045),(454,1139544311555875029),(455,13577366650333038239821),(463,14362984543),(477,130307833077937),(481,1522279352254496851),(482,1522266157712302098),(483,1522279351851835410),(486,1139544858761240749),(488,13208891138769618264102),(493,1094495670428213395),(495,8929215044004330766538),(501,1058460275534569670),(511,8892389116998885998797),(517,174245343525708221406253899467534811996240),(519,1085495067505270953),(520,106389936675054052161749017),(521,2535600817311215543840439949131810),(523,15790989454375851376731),(524,36876591438807675664269391),(525,16980353181),(530,98416425255046),(540,134706416558269),(541,16711950520),(547,1139547610761879756),(548,122408351372412926619615298),(550,1139544311153000629),(552,316949526648509678744729534546),(554,123709756252255),(569,1135030266232520860),(570,1139544312226742453),(575,120410550648986),(590,117570471175457090184601610),(593,194620672491619),(594,194621209395299),(595,133055739748507),(597,15705358563),(598,16242229475),(599,16242262243),(603,14905496164052754554914),(605,14429634631),(606,21468191652279222893211148860352938127996832112687),(608,51513710416536266725746101328833404955),(616,1044962122311188519),(617,2974031),(626,8301998717292163358735),(629,132503769120913),(630,13282196222757367775272),(631,7302553858654858209397898622599206),(638,623996742093032377854448730280),(641,73450951463264434129682638),(653,8670987648569556943002),(658,886472062417313241543805296678),(659,15643401989337891192891),(662,12684976266),(663,2515288693821595292415957181939761),(664,13429788193594314162220),(670,127008023109779),(675,63145348290971402350547985950191345693),(677,309519165923712734181814820878),(678,1000363754957387841463699431462),(693,1085495067505197165),(698,9335174031211086184660),(699,124524082331790108523298904),(700,7707632599821125204926016757661747),(701,111829918476951087208980562),(719,12685041810),(720,13724936101522781667380),(721,13724936103172250427444),(730,98967925956662),(733,9150688575525389566132),(735,1135041812513841332),(744,1058459725644046478),(745,2434149150677748454006948261855266),(746,16980386005),(747,4237620726563626614101396905160139809355432016),(749,120410281820243),(754,1089997561647743031),(760,104575551798932480008347677),(765,117657944973335),(784,316949526648410569313739948058),(792,136905574211810),(794,1945625415956480094),(801,14351864145614343323654),(802,2941243),(803,14499438098204019736582),(804,14315123789751604543522),(805,117659825176744),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(810,3449143),(811,13245293700469504655382),(812,3514655),(813,3547451),(814,21270183513565901537836806884918157372),(815,3350799),(816,14499591230488700059682),(818,3318039),(822,114852675792886374056296508),(823,3547423),(824,14647165183078376472610),(825,14794739135668052885538),(826,133605092409491),(827,3187043),(828,3187015),(829,139104933011640),(831,3350827),(832,116009685147786),(833,3383599),(836,1364661064025686110),(838,133605831139541),(841,132506990731433),(842,1135043461982617785),(843,14315123807345938333762),(844,3285347),(845,3383607),(847,11179258364214034874390),(850,3547447),(853,3383611),(854,2580783),(858,13872496542762679066649),(859,1099011914909573333),(862,121510464946311),(863,316949526648410567114448322582),(864,12416606363),(866,3318099),(867,14942313105852063088706),(868,80273610948709),(869,15052993570294320398402),(870,80273610948638),(873,118211392749703),(875,1035908187906162790),(876,262466865186225991416331452422),(877,3023183),(879,3481935),(880,3514703),(882,136905372786914),(884,1089951383434608754),(886,1139544312226996437),(887,136905641320652),(888,27808651491856696255627278),(890,129207784603818),(892,316948316837138248990689026077),(893,1080944184179867760),(895,1058466322915647630),(896,1843357),(897,133605831098514),(898,127008023134415),(899,702641815480746012),(900,1116972981198831736),(903,1508776252101541982),(904,70730204160228680669446282),(905,3449191),(906,120410080518298),(910,9335169527061703000269),(911,163354646046384696539016463816118745096239),(913,3023211),(914,2973999),(916,12802589885139417382954),(920,1139543212648169617),(923,1053922586415644778),(925,3121521),(926,1661898639432138846),(927,37783285803524145908793424),(928,70730683825120790760251596),(930,3121523),(931,20273120547290047306202272630170796070),(932,2393611570080613610831851221868591),(934,936862535503929483),(937,15906537681),(939,132506722107537),(941,21270183535853054370894114311654572088),(942,3449209),(943,1090000867430719627),(944,1094503917571096746),(945,940873120095352194018654511133),(947,1139547611231781084),(948,136904768422005),(951,16912441374),(953,316949526759199150935728914488),(954,309521886338996906153726410832),(955,2535600816102142132265419658395682),(956,1891582220428034142),(957,1909596618937516126),(958,1117024664487215302),(959,2842959),(964,930969599633477182630171967541),(965,14020088508102268911676),(983,684627416971264024),(1001,76171477306278366437572812),(1002,123615100291544634567647238),(1018,11585118278274758623261),(1034,12765561280205473407007),(1035,1044962122311327951),(1036,13577366650333239574576),(1037,80273610948662),(1039,80273610948666),(1040,6494033123002691993736),(1042,927821796849270862),(1044,1135006073687965820),(1046,981864992377716826),(1048,1094498968963571890),(1049,98968060395688),(1050,15101304989),(1052,1085489020191482032),(1055,896305464665092210984210620443),(1057,15101198493),(1059,136347428249630),(1061,1139543210634641553),(1063,98967590600758),(1065,1139540463198052540),(1067,1179702),(1068,127006881423459),(1069,14020088512500852293692),(1070,1139544860908757171),(1072,15032827933),(1073,1085496716772876464),(1080,104576031414278396255133725),(1160,133605361377478),(1161,1008885488952279089),(1162,61151870920151990288516444850930188331),(1163,12322934001327489499206),(1164,1612353544764842051),(1165,1612353544764842019),(1166,14430126151),(1167,1094498968963571858),(1168,11142049619144025038865),(1169,3383655),(1170,1135039057694302232),(1171,2941231),(1172,9150621011627119288416),(1173,1139544861915447469),(1174,7674741834561635860620),(1175,1094503917638443206),(1176,13872496542763753201752),(1177,1860057023036440670),(1178,8855473062466563088465),(1179,1080943081916342302),(1180,3481959),(1181,38689869460746878073749542),(1182,316949526759199144338659147832),(1183,103915124400182),(1184,36876702132791713634959448),(1185,1058466873409683663),(1186,136905574195431),(1187,118211460325511),(1188,127008761233542),(1189,116562259992721),(1190,116562125742219),(1191,11142297321521979711530),(1192,9039999100585275711690),(1193,127008023109782),(1194,1927611017446998110),(1195,118210788794503),(1196,15705260155),(1197,16644751479),(1198,16644882551),(1200,11142315338119512449038),(1201,1360145914559447054),(1202,932354533937168400),(1203,981898531575742554),(1204,14020088512500382261301),(1205,15532689992000989839430),(1206,132505379938511),(1207,118210788909194),(1208,12416606354),(1209,1139543212648366288),(1210,1139531662541144204),(1211,1139547611231568050),(1212,103914385932346),(1213,16175079631),(1214,92919001415816),(1215,968387732895285383),(1216,103914385932318),(1217,3514721),(1218,136355885326525),(1219,232756908816962640674497576974),(1220,15101288661),(1221,3383643),(1222,138553095839802),(1223,2842939),(1224,3416379),(1226,707150362641645626),(1227,3121499),(1228,1134987379708313724),(1229,1008886590141939808),(1230,2535581007851665260734022372622370),(1231,16980386013),(1232,2072801),(1233,1040449725382910154),(1234,15101305051),(1235,8597119583838369095820),(1236,16980386011),(1237,3481903),(1238,11437814556505862881302),(1239,11585361489697134043162),(1240,2547999),(1241,16616688732438838669006218255830958086),(1242,113257818808398),(1243,136353267245134),(1244,117658147283078),(1245,139102986313901),(1246,316949526648410562715864842254),(1247,3547439),(1248,1950085030084919310),(1249,16980353243),(1250,3416445),(1251,16643973150),(1252,136354475204704),(1253,14430126103),(1254,1139547611231699122),(1255,1094504467595583658),(1256,3383631),(1257,9335169526511208890573),(1258,3416411),(1259,138547123134494),(1261,1121524414682103910),(1262,136354475286653),(1263,136354475286558),(1264,136355549806721),(1265,896342341883292443312474710090),(1266,136354475286582),(1267,121508719665298),(1268,1687598),(1269,14631485535),(1270,990912328639307915),(1271,136354072559711),(1272,108203325499062034197168166),(1273,9150670554528803848397),(1274,1053965464549842987),(1275,302075505649868013033444655118),(1276,1053905541636317214),(1277,235226743528457478738983337998),(1278,8080597228530393317516),(1279,1117019166458519654),(1280,118211795427475),(1281,9150670557827942449320),(1282,126454307012635),(1283,3481969),(1284,133605831188693),(1285,1135030266030686301),(1286,129206173802669),(1287,1135039063399211180),(1288,14764736566),(1289,3383659),(1290,94905289007684416478355482),(1291,136351858401432),(1292,3449203),(1293,792727552393306248),(1294,3383667),(1295,132502963200105),(1296,9298244509318241452204),(1297,986406530189934742),(1298,129207784521866),(1299,101716369547318),(1300,5050894432363975042791408939614230),(1301,91580484731311107074310191),(1302,292170776262191403615400542222),(1303,1400645325454360590),(1304,1135043461982617789),(1305,2028404384168011861222355525255174),(1306,113648066997780350145314872),(1307,1008885487810895901),(1308,14832795857),(1309,108203214751035348977377327),(1310,1135043453391888414),(1311,3416435),(1312,2474746160557867102811193612845078),(1313,5387070839946763231283),(1314,11142315338119445266446),(1316,916113412504594915006008148018),(1317,8671005660219421343883),(1318,1040455773166624934),(1319,136347495784491),(1320,1008889885857407005),(1321,85772108308510),(1323,3121467),(1324,120410752016587),(1325,114852565094406983399596124),(1326,1058466322848465038),(1327,72846488503903778604712080),(1328,129207784038539),(1329,111225898279992692725637137),(1330,986402131404865678),(1331,1139543212648317098),(1332,1008905284121591904),(1333,13577871061738244931632),(1334,1139544862318485724),(1335,1040455773166624902),(1336,1058470171944542378),(1337,916112505662629218849355423799),(1338,139102919475402),(1339,1008892084880662553),(1340,76473561110659443088392348),(1341,85771571437598),(1342,2028463814962743016479027989069842),(1343,123154966773785),(1344,8707921672962785788108),(1345,648580472641036335),(1346,139102986403957),(1347,616549754764057169553382670384),(1348,3481963),(1350,139104060407989),(1351,11585073225236054728730),(1352,109412288167125514036142127),(1353,32644945066126123295170586),(1354,3416427),(1355,85768014356507),(1356,761188061149233288),(1357,133605831123122),(1358,139102986403949),(1359,316949526648410569313740013610),(1360,1080977166776803345),(1361,1139539913106686140),(1362,126035018231867612016033842),(1363,1843419),(1364,316949526648410562715864875046),(1365,1058466323049865370),(1366,1139539913509396685),(1367,93696104969681552993083430),(1368,1094495120404332698),(1369,104576695564619044209549341),(1370,1040449725315760270),(1371,114363102093451),(1372,1058469622188753101),(1373,15101239507),(1374,1117025214578606288),(1375,968389382498762887),(1376,986406529518493846),(1377,292170473846260052021756608534),(1380,14832787660),(1381,29922832695026112912244742),(1382,118207903088787),(1384,136905574187238),(1385,1835054),(1386,1044962121573064870),(1387,1085491219147604166),(1388,4612217496515839148106),(1389,779209057533853835),(1390,123709488275606),(1391,13060772240176380764199),(1392,1843405),(1393,136905573728361),(1394,932353984919879819),(1395,133605361377430),(1396,1139539913039519898),(1397,316950433342874378171335794748),(1398,15101239453),(1399,1058466322915647686),(1400,1139544861244612796),(1401,16712106153),(1402,13355929156955920621615),(1403,34458075586179676921987090),(1404,132506252378321),(1405,4612231017210527285304),(1406,316949526648410586908073803802),(1407,38689980141205272815878223),(1408,2028466290842674116885172300431366),(1409,138555109933185),(1410,1099011915513651410),(1411,139104597278893),(1412,6369280803736156874078517545369659),(1413,1135037413930541228),(1414,309519165923766777377276010522),(1415,132506990739625),(1416,13577853047339735679024),(1417,109412682498185),(1418,109413823348873),(1419,1121528813870252208),(1420,316950432973840415854866948125),(1421,9298244509318241820880),(1422,302089711967283698051882541098),(1423,7933050324479871901834),(1424,702645114417438744),(1425,7674638260566769148044),(1426,968388282986668167),(1427,139102919475354),(1428,1103511116020621519),(1429,1035951066040360999),(1430,7505115548278825726668077567270967),(1431,8670983144970466771151),(1432,129758143275051),(1433,1121528813870399654),(1434,94905178255162380384550943),(1435,13577312604388730871887),(1436,601711705544260172884920885287),(1437,9298280541963685331113),(1438,1873567821918552158),(1439,15101190301),(1440,4612231017210527318076),(1441,316950433490457350055968620636),(1442,995409880751382670),(1443,6789090952341408063623),(1444,124524082349806706056069180),(1445,1802335),(1446,1085496716772638893),(1447,127008022642823),(1448,139104933011682),(1449,9335174029561348980940),(1450,132506990280809),(1451,316949526648410569313740013594),(1452,15101296721),(1453,316949526648410568763380154394),(1454,11544125595),(1455,129207784546474),(1456,2596457951153826575622001205403677),(1457,14430126215),(1458,114363102478471),(1459,7626502960197445134178155145658417),(1460,113259361722383),(1461,932356186828890247),(1462,139104060145821),(1463,15975411822828426936342),(1464,126458267320526),(1465,131951865233435),(1466,931042135182654066981213962281),(1467,1085496717980573866),(1468,12322934001327489499150),(1469,13208413754460270772294),(1470,136904701657257),(1471,1089970077414260850),(1472,9298276039463033012434),(1473,98967590600762),(1474,1135041812513849533),(1475,5131915132055235359049692041830448),(1476,3514715),(1477,1135030261869674527),(1478,98967590600734),(1480,9298276039463032750258),(1481,14630510638),(1482,1139544312227045589),(1483,118211594018951),(1485,9298276039463032791218),(1486,1094503917571063974),(1487,1121529914053157077),(1488,8117274542246028501131),(1489,1094501717474189519),(1490,1094503917638443174),(1491,1562819447629987934),(1492,108203214805083494590242854),(1493,995415378779332754),(1495,932356186828841099),(1496,13097485548602093813766),(1497,282281160218219458583758716934),(1498,75264598402058064682156134),(1499,1008892084679827514),(1500,1139543212648366256),(1501,13825204315),(1502,567631366935083183760035983048725752152090),(1503,224308023312483),(1504,76171514199766513923891408),(1506,16175079636),(1507,14429085719),(1508,126458267287635),(1509,9298240006267967611082),(1510,100949253964441708053258310),(1512,136901614207111),(1513,1135030815786959004),(1514,1139547611231781052),(1515,1058466873409659034),(1516,1035891143395270710),(1518,9335151511563211866284),(1519,1053911039865626654),(1520,118211594092690),(1521,123709286916241),(1522,684613670324084766),(1523,126035239624324992524451900),(1524,108203214805083494590242886),(1525,1843412),(1526,16712007833),(1527,139104060317884),(1528,8377179926118615563805143066959914),(1529,1058466873409249419),(1531,14429634643),(1532,1008923428546789520),(1533,16443400396),(1534,932325396946477086),(1535,123709890191390),(1536,66498742345067553988214924),(1537,1058466322848104590),(1538,1139544311555596466),(1540,7822248248550802792584),(1541,111225898316026438285582384),(1542,14429085767),(1543,12617851047),(1544,136903493353653),(1545,133605831049394),(1546,1121528814205984944),(1547,127243944051481690294075442),(1548,1139543211641512093),(1549,1049439879589732502),(1550,139104597278877),(1551,1139544862318485692),(1552,981843547941068830),(1553,856691383371008017142481805338),(1554,9298086833846011830353),(1555,132506788487198),(1556,9298262518768210755740),(1557,73148498570861901959028942),(1558,2596457946922180315549132560752669),(1559,981853444753825822),(1560,224308023345251),(1561,14832853149),(1562,9298212923638247186507),(1563,15200693639618629533776),(1564,14161445043),(1565,1089990971021230278),(1566,1099011914909253778),(1567,9298244509314483322985),(1570,2842927),(1571,2596457949944827000563971568140338),(1572,103915124400158),(1573,851274898848587915),(1574,136901815566489),(1575,9150666051479267508390),(1576,2596450523211359345367055797231638),(1577,968375086297063559),(1578,76472675504789025985822864),(1579,132503232192542),(1580,1085496718383489169),(1581,1085491219280551951),(1582,9298280542513911357661),(1583,136901614207006),(1584,9298280542511964815540),(1585,129208119345182),(1586,9298280542513911357652),(1587,129200267509790),(1588,16712007849),(1589,828755250437603473),(1590,129758144512172),(1591,123154966241305),(1592,139104664256693),(1594,132503232192566),(1595,1139539913106628796),(1596,8265069165717538734161),(1597,941365025686413327),(1598,114852565094406981989916701),(1599,9298240006267967209642),(1600,92369111351433),(1601,8301989711201145553064),(1602,828761847775830152),(1603,927771213206642703),(1604,14764392465),(1605,1116991675178483832),(1606,1135040161366614133),(1607,109412288162616967747461162),(1608,134704604553366),(1609,76473708765689468830515373),(1610,76171477310752275358351477),(1611,124806650757288),(1612,930969599633477189230731780152),(1613,133605361377415),(1614,698140965169389598),(1615,9298240006267967250602),(1616,648580472037040158),(1617,698140964632444958),(1618,40378910957826702979563899946699030554),(1619,133606165790750),(1620,127001244287006),(1621,16711999657),(1622,1121530463204958380),(1623,93696104969681552993083414),(1624,2596448045517006587969221687820302),(1625,1704031),(1626,8338838141910135947288),(1627,810742502202212376),(1628,1053941280395296874),(1629,810742502403670154),(1630,927840490828922958),(1631,289708195400780188848757465094),(1632,54408008319304680359378960),(1633,9335174027362258354361),(1634,7505108103105771415552294902317106),(1635,1616818657659502606),(1636,981870484633411611),(1637,1121528813870399656),(1638,1035926881885814886),(1639,1139547611231748280),(1640,8265123242997524987979),(1641,11585037196439035658266),(1642,132505379938449),(1643,2596450522304111578331673136586794),(1645,968389380619190406),(1646,93696104717477773628891155),(1647,968367938397724810),(1648,8265069139324829949967),(1649,5111721883152100232445456947511441),(1651,136905372786872),(1652,9002974981652933722140),(1653,133055269232695),(1654,91282533492991351870316558),(1655,109412398870107956040917039),(1656,12081062027),(1657,118211594313875),(1658,222109000056931),(1659,76171477324297712480788658),(1660,123315045737123898500644930),(1661,123617129618052973334986786),(1662,886401642488316184145080803375),(1663,1058470721364090935),(1664,102157331184271755212709906),(1665,20106601885204116591857456178595725346),(1666,1044962122311016615),(1667,986402681496150155),(1670,1085497267669303441),(1671,1062978718568915114),(1672,1085496716705767594),(1673,1085496717511073962),(1674,129206979223647),(1675,15101190289),(1676,15100780689),(1677,15101231249),(1678,539806539382691169416262410290),(1681,123709756719132),(1682,1013427567862210587),(1683,2474686722508953642401609564733454),(1684,16712097973),(1686,1121529914053157068),(1687,71783443823726886000280701033608101947),(1688,8117531273807094079515),(1689,930969599633477189226906132521),(1690,104575662488404121520398365),(1691,2596450522303779523429746639978507),(1692,1139547611231649980),(1693,113643491687329515422146616),(1694,133055269265467),(1695,1139528366153957544),(1696,76473745533047688618008635),(1698,1121513967308374118),(1699,2596450522303779383818158527004691),(1700,132505043869801),(1701,16711614569),(1703,16175079569),(1704,132506252394512),(1705,8966203116541158236328),(1706,93696215663654594706530345),(1707,986391683024502924),(1708,132506722099345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3439084a509dd 0x86410f8bb50ca2 0x15cc41388c1042a 0x65c4d944ef8b9e) (w 0x16660e881d50336 0x1924337849d02b5 0x2264277821f0e32 0x354410a88271182)) (q (w 0x9ec31c88c70b32 0x230444c823b047e 0x34942fc886b104e 0x75c0e881d5039e) (w 0x2be41158b4c89df 0x16a42d384f70c96 0x17ec15185eb17da 0x1acc463865902b6))) (q (q (w 0x17e45ab82c10c72 0x15344ed460f9a4a 0x3a45f6864d09b2 0x1c4c32c815b0bf6) (w 0x9ec343868b0c72 0x183c11f859909de 0x21ac41388c11132 0x73c69285730bf2)) (q (w 0x9ee0eb88c503aa 0xa8c2f585a717d5 0x2ce46a944ef8bf6 0x67446388c3176a) (w 0x19544aa828b0c72 0x13bc0ad86690cb2 0x17e4435827b0552 0x75c46288011a4a)))) (q (q (q (w 0x23340a783150672 0x21aa13dc8511106 0x13bc34f420b8416 0x88c5438215051a) (w 0xb440ce8319118e 0x1e543ef88c30a3e 0x345c22a87610a32 0x9ec1cf89eb1a2a)) (q (w 0x75c462820b06aa 0x21ac18a8339039e 0x200446685f910a2 0x2312105c883029e) (w 0xef421b89430666 0x1d942bf885b0c26 0x86435786ab1432 0x9042fc89fb057e))) (q (q (w 0xb44691427b8c6e 0x27ac272827b062b 0x18dc646820d073e 0x233441388c11132) (w 0x23241208ceb1002 0xa8c2fd8cae84f7 0x85c0ce8d45051a 0x1ac435789ab0caa)) (q (w 0x3494162835510d6 0x90440088cd0bf2 0x88c4fd431990d6 0x1f7c3ca82d100ea) (w 0xe7c4f584551a2e 0x232c18c8639041a 0x209c460889904f6 0x9046758801119a))))) (q (q (q (q (w 0x2cb213dc86b1192 0x17e43bc84bd1432 0x233431b8ceb1192 0xc546234319991a) (w 0x146428e851f093e 0x323418c89eb1a2a 0x90467588cd0c6e 0x34945ab43159192)) (q (w 0x36463043199002 0x17ec151810501ae 0xabc3ef815b01c2 0x255432c831905a2) (w 0x33ac40088cd0bf2 0xc6643588c90482 0x125c24d83f515f1 0x3842fd82a3020a))) (q (q (w 0x230a19cc15b0667 0xccc145819d0dca 0x127c435824110a2 0x1954160860b0afa) (w 0x199c3348991147e 0x18e44638d250672 0x33ac46685f90632 0x232c1aa88c90482)) (q (w 0x231443581cf062a 0x2144400827b03ae 0x276c11185588633 0x1ac42f38a0709b2) (w 0x311c25c8a8f0b22 0x147c24f84ad05a2 0x349428e87df0f2a 0x345422a8d170a32)))) (q (q (q (w 0xc64316839f13d6 0x75c46283151196 0x33ac120827b039e 0x20040a7820b1192) (w 0x2334428886b1106 0x82e2068490829f 0x104a13dc1d7153d 0x30c40cc43158442)) (q (w 0x66611f89b30c9e 0x1364261849f16a1 0x1c4c0ce85a50bd2 0xc6643585cd0ef2) (w 0x1ada199cbb9118d 0x2d4219cc3010b56 0x16021aac86b19fe 0x128c1cfc57d0b46))) (q (q (w 0x194433b84558eaa 0x28d426744bd8c92 0x34da272c4a90b12 0x2cc1e2864d03aa) (w 0x28fc2be85810b2a 0x2a72277c6c5167a 0x10c45e850b08be 0x56440041218242)) (q (w 0x1f7c086880082b3 0xa3417782e10a9b 0x85c10c81590512 0x182e16185a38422) (w 0x136c199460f833a 0x854262821909b2 0x2ee2199c0150032 0x5c46382150432)))))) (q (q (q (q (q (w 0x130c26384d909b6 0xa2467d870d094a 0x7540e881990666 0x230444c88c50c1e) (w 0x334a0ccc19d104e 0x28ca2d1c1d70b46 0x7540e8828f0666 0xafc6aa82850516)) (q (w 0x67441388c11132 0xccc12081988667 0x1a9438985a3118a 0x1de46a38991137e) (w 0x6660ce8b3d0c6a 0x1bd2199c2db1a7d 0x8e454d860b039e 0x26fc2d188c50952))) (q (q (w 0x18d43528b3d1322 0x168e31f81991186 0x1924305c49d1001 0x7540e8860f851e) (w 0xafc6aa82850516 0x209c46088990b46 0x18d43528b3d1322 0x147c5b645a38c7e)) (q (w 0x1934385819315ea 0x23142a682e10242 0x9dc2cc84e50586 0x230444c8239047e) (w 0x6544618573104e 0x1564463454d8336 0x299c28f84d90c5b 0x194e25489cf099e)))) (q (q (q (w 0xafc46281cf0412 0x168c0ca854d04f6 0x2a544c881991186 0x1ce43bc875d167a) (w 0xa2a2a6c63f1266 0x230444c8aaf0c1e 0x168e1208d55104e 0x61425185970af9)) (q (w 0x45c400460f8e16 0x66c307864d0cd3 0x35540ea81d10b46 0x904547827b057e) (w 0x28fc352854d1192 0x66459e86351322 0x220c41388c11132 0x36c0a7885110d6))) (q (q (w 0x22fc465863f12b6 0x15b43768cd48333 0x86c46387950a66 0x200210dc219043a) (w 0x14cc501454d80f6 0x26cc0d68221118e 0x5410c821b0a9a 0x230444c82170422)) (q (w 0x168e0ce84b9104e 0x136c46382311771 0x645d8466b89b2 0x1a3e26184c5094a) (w 0xccc325853308e9 0x19ae26d866b118e 0x102434c87510b41 0x130c2ef85e3094a))))) (q (q (q (q (w 0x8ac5dc45a18c7e 0x136426d866b118e 0x1d7438985a08cd7 0x6742d182888d33) (w 0x24e43ac85a08b47 0x1a1c2d186a10d36 0x231446586070d32 0x168e11d819d1192)) (q (w 0x86c4d9807f1001 0x226410b82110a9a 0x232c14988271182 0x1aae0ad88008d3f) (w 0x153435546b7802e 0x129438586b70c9a 0x1c4c32c84c3098a 0x226434f86870d16))) (q (q (w 0x8fc0ce80db104e 0xadc2d182790572 0x22f446288c90cd6 0x256c30185ff0c0a) (w 0x220c428814f117e 0x200213cc86b1196 0x85c00b82b78faa 0xae64138899057a)) (q (w 0x226434780af1879 0x130c24f88c9104e 0x168e428886b033a 0x168c35b80bb0c99) (w 0xf0c15c81d50576 0x974385870d0d8a 0x12942c8840904a2 0x13142ef85e30b42)))) (q (q (q (w 0x19644c887590986 0x1a7434d89ab1272 0x226414286a10d46 0x256c06d8607104e) (w 0x67430288bf0c7e 0x2324335885110d6 0x220c30188c50bfe 0x66413c814f1196)) (q (w 0xa2c0ac82bc8177 0x130c38c86a50cb6 0x86c67d870d094a 0x209c46082170422) (w 0x86e0ce88c9118a 0x1c2c08d866501d5 0x337400c84a50d1e 0xaf414584c3098a))) (q (q (w 0x1a1c4c886550e26 0x209c44c821b0d0a 0xa2a00cc295033a 0x130c38c86a50c16) (w 0x33ec324870d094a 0xa4c00c81d503a2 0x19ac13c80bb051e 0x209c4608899033a)) (q (w 0x232c0a7885110d6 0x22f430188c512b6 0x6642ff88c90c0a 0x8e460940199106) (w 0x2ee254814f155a 0x230c2548aad0671 0x231445e88c90032 0x66430186050bfe))))))) (q (q (q (q (q (q (w 0x12aa00cc14f1106 0x8e45ea89cd0a76 0xa8414283330c96 0x12e418c828d0536) (w 0x173431a86a5033a 0x2de4454419990d6 0x147410dc327068a 0x56446281cf1a3a)) (q (w 0x2a3c13d82bf0516 0x66446484ad0482 0x18d437089910d4a 0x17340ce8955167a) (w 0x231c320886b0972 0x13d4656419982fe 0x9e616f833304bb 0xae65ea836b1591))) (q (q (w 0x27342c582790c4a 0x2f5215dc5a51186 0x127c13c8af50a3e 0x28245a942bd8b4a) (w 0x270c312431985fe 0x20412582db0673 0xaf42c38319019e 0x8e415f86b11512)) (q (w 0x23140eb85a502fe 0x2144441814f0196 0x22fc0cc88c30576 0x220c428814f01b6) (w 0xf9c53e40818032 0x127c2be858104b2 0x347420a821b0a3a 0xa2c0ac82150442)))) (q (q (q (w 0x209c4608aaf1a8e 0x28fc4aa86e116ae 0x231431a86a5137e 0xafc0e881cf04f6) (w 0x9043208b3d1322 0x245426c8cac8437 0x193431187330a76 0x16042c880b704f2)) (q (w 0x209c44c849f0afa 0x5fc46386410c0e 0x147c5884259918a 0x82412c8515099e) (w 0x75410d81950336 0x1ce446282bf039e 0x9ec5ab8991147e 0x33ac1208b3d1266))) (q (q (w 0x66446180811192 0x214406d886b1106 0x640bf88c70c82 0x1932040c8bf029e) (w 0x200403dc07f00f6 0x8741108199830a 0x230444c82170422 0x86e0bf88c7104e)) (q (w 0xa841998d410c95 0x232412cc67b0536 0x220c00c80810bfe 0x7b467d4019829e) (w 0x8ec15486990422 0x173426184a50e1a 0x842040c713033a 0x20213cc1ed03a2))))) (q (q (q (q (w 0x209c46085010cd6 0x177a040c5730c0e 0x22fc465863f0656 0x1a4403982268633) (w 0x136c27186711366 0x226414480150632 0x6742e688271182 0x1ce11d82391196)) (q (w 0x230444c82930331 0x12ac0398199904e 0xaa410b82110102 0x232c25c823b047e) (w 0x67413c875d117e 0x1404335852480e7 0x56410b40818ae6 0x23140eb822796b6))) (q (q (w 0xa2c67d870d0102 0x1c4c13c8073050a 0x18d43bc89bf0d4a 0x209c46088cb0c7e) (w 0x6742e688bf01b6 0xa6c150864a80e7 0x127c26184d9199e 0x21ac2e68b510a76)) (q (w 0x161c0c88c388633 0x12ac195c549139a 0x19043bc87130632 0x2f5469c88c706d6) (w 0x220c039817f0b4a 0xb1c45f80db029e 0x6742e684b90032 0x89a039c85110d6)))) (q (q (q (w 0x182a113c635137e 0xa3c324822703aa 0x2abc18cc28b1aaa 0x18d44df86a504f2) (w 0x230444c88cb0c7e 0xc22199c241104e 0xe4c1cd872f0cf2 0x1904262855d122a)) (q (w 0x1a9c07182968787 0xf0c26f8673007a 0x6742e68215002a 0x8640f4403d84ae) (w 0xa2c11381d7007a 0x1c4c39c8279155e 0x1de449989bf0d4a 0x5fc46386410c6a))) (q (q (w 0x232412083330b9e 0x22642e6819d00e6 0x21ac44188271182 0x36c0a7860710a2) (w 0x108a01ec019117e 0x2ec4d988bd007e 0x16441de85df036a 0x226425485890b1e)) (q (w 0x25545c488271182 0x84411c87790eba 0x21ac3528289002a 0x18d44df8851042e) (w 0x164469940739106 0x147c01f86231366 0x3aa05dcaf50a1a 0x1644332807b0d6a)))))) (q (q (q (q (q (w 0x127c0c985890e16 0x5403988c50176 0x85c10881990512 0x8ec11f82ab0552) (w 0x209c46088990472 0x1a9459e8a95058e 0x26fc13c87790eba 0x2324465863f0c6a)) (q (w 0x256c01e88c30666 0x214406d88bf0032 0x1ce0a7888310d6 0x9e403983190509) (w 0x21ac41388c11132 0x1a944df801910a2 0x232c31f895b0c6a 0x1ce44180db117e))) (q (q (w 0x142c57a803f1765 0x2ee0f681f112c2 0x14c44b0859116cd 0x147c1ab803f0c46) (w 0x1cd40c98af50a1a 0x26cc32486510cee 0x9dc27288c50176 0x8e411d823f0552)) (q (w 0x181c41388c11132 0x66c0ca88c3058e 0x189201fc573032e 0x270c18080e38b56) (w 0x47445e8199955a 0x14c20f4c4a91002 0x164439a85df0aaa 0xd5c02186230c9e)))) (q (q (q (w 0x181c57a850d0a3e 0x44c09087de8087 0x193c5df80428243 0x56405889610176) (w 0x4844138899050e 0x19a405d4043858e 0xb5a05dc8271132 0x190c13bc6b90222)) (q (w 0x2ec143c6490ce6 0x23140908043051e 0x230444c8b5b03d2 0x230c1638607104e) (w 0x1a944df8b3d152a 0x15cc3bc875d0c6a 0x82432988c48087 0xfc02181cf03ae))) (q (q (w 0x26fc59e8a951186 0x1ce43bc875d0c6a 0x65c0cd81951266 0x194412d86b4807f) (w 0x128c08d870d01d6 0x183c33284ef0c9a 0x564058821303da 0x28fc41388c11132)) (q (w 0x1d7431a89bf167a 0x18fc1208b5b0ef2 0x22a422f8bd68087 0x200408e8085117a) (w 0x7b416682130fbe 0x16541e240bb8216 0x15f42c081150222 0x1c3435c84a305ae))))) (q (q (q (q (w 0x183c67d86730d8a 0x10c1598c510176 0x181c41388c10a02 0x18d44df8b3d147e) (w 0x10e31f824116b6 0x1ad42048d0101d5 0x192412d87730afe 0x190c0f686eb0cc6)) (q (w 0x2c44b0864f0006 0x230444c8caf02b2 0x26fc59e8a3f104e 0x1de43ae86350d4a) (w 0x34c2058c2410c7e 0x1f7c19388010836 0xa1c0f882cd0a16 0x231409080b1051e))) (q (q (w 0x230444c8b5b0086 0x2a541638607104e 0x2324120863f167a 0x1c342cb86508087) (w 0x13bc05984a30afe 0x1aac59e8a3f0c1e 0xabc107860f0c9a 0x10c0eb81d503a2)) (q (w 0x65c01f88c90482 0x196451f80730336 0x256c31f8955167a 0x209c46088991196) (w 0x53c428886b1106 0xf400c88bf01b6 0x273415e88c4807f 0x8e412088c90196)))) (q (q (q (w 0xaf4195404390d6 0x2f5469c88c506d6 0x214444180cb0b4a 0x53c0bf8019058e) (w 0x1ce01e88c3007e 0x2002058c70d08a9 0x127404340bb81ce 0xe4c1ce872f002a)) (q (w 0x6dc10a855d122a 0x2c432f86510366 0x95c11381d703aa 0x226413c82850516) (w 0x2cf451f88271182 0x1ce431a86a5137e 0x17ea043c6411266 0x84c10c8801189a))) (q (q (w 0x226415b40eb82b2 0xc8c2764159904e 0x7b40f8855b0ab2 0x19cc13b8aca8367) (w 0x2c41cf81210366 0x95c0ac87210eaa 0x23045ad80eb0566 0xb1c303886b104e)) (q (w 0x28fc0bf88c70b9e 0x24cc39c8635137e 0x230c59e8a950086 0x95c0598cae8163) (w 0x15fc251870d0c9e 0x74425e825b0afa 0x65c05881d703aa 0x1cc46480870336)))))))) (q (q (q (q (q (q (q (w 0x2a5451f86a50086 0x230444c8b3d0c6a 0x181c4358883104e 0x173c461801901b6) (w 0x231c3208851007a 0x22fc0a7803f02fe 0x33ac11c82ba8087 0x95c057821a810f)) (q (w 0x1a9415d82830496 0x34e41b585490322 0x21c16280eb17aa 0xd5446281d70cb6) (w 0x33ac039872d137e 0xf40bf886b0086 0x64163803f029e 0x1932057c88310a2))) (q (q (w 0x1ae416b81130222 0x2002058c1850ce6 0x2c41648ce9023a 0xb14057819b032e) (w 0x152432d81e5010e 0x23141b5872d03ae 0x16945ea8d3900e6 0x5fc0218ceb06aa)) (q (w 0x230444c803d007e 0x21444358883104e 0x64163814f0c0e 0x1ce4697862c807b) (w 0x1f7c34189bf08be 0x7b40f882cd04f2 0x1e242d0403f858e 0x1a8434d89390eb2)))) (q (q (q (w 0x543264043850a 0x85c145854d0176 0x20438c89bf0d4a 0xa4c67d81850e1a) (w 0x19ac01f8043051e 0x209c4608899033a 0x2324462860710d6 0x230c2548198802b)) (q (w 0x36c0a78851002a 0x18bc31482c7117e 0x231400c82b1055a 0x232430288bd0c06) (w 0x56441803d0bfe 0x232400a82591195 0x53c441803d0bfe 0x66299856c802b))) (q (q (w 0x53a01ec469092d 0x133a00ac0151342 0xa8c2f5403f895e 0x10f408e8bbc8087) (w 0x15453240738bf2 0x1ca040c51d14c2 0x1ce2fc811d135e 0x1462043c32d1029)) (q (w 0xc02057c1f50402 0x3354058c56d0a86 0x3ae0eb82be8177 0x2a42089ca9515e9) (w 0x2f12090c605065a 0x1ab4669414f88c6 0x5420acc1d712c2 0x164c3f8419980ce))))) (q (q (q (q (w 0x17d42fb88d483d3 0x243c21e88da8437 0x96618184d4844f 0x21da13bc5f71779) (w 0x185213cc84f09ee 0x1e82141c43d0bee 0xa1655087930726 0x2baa143c63911c9)) (q (w 0x8cc2b742a9887a 0x1fe2119c3a909ee 0x3465d42ad990e 0x16cc14e85ea8563) (w 0xade29c8d0e8567 0x26f215dc73d0ab9 0x1e5a15ec5cd033a 0xed218cc7a7087a))) (q (q (w 0x30bc409432386ca 0xc5e18b84028657 0xbd444d8aff1141 0xd5666384c48667) (w 0x1f721cfc23916ad 0x23721e1c8ab022a 0x171c3f743c58bf2 0x73c10b44038fae)) (q (w 0x1156033814c882b 0x330225ec0330149 0x20ca26fc009001e 0x1c09644e384ce) (w 0xfcc23744e5800a 0x13be06b810089db 0x24021e2c6050789 0x35c0824525949e)))) (q (q (q (w 0x1526517828a8a63 0x2d5a053c05d014d 0x238a2a6c5cb0482 0xcc080459599a2) (w 0x309c04a880c8b2f 0x172c63345a189b2 0x73c66b45a38b9a 0x82e1c8820a8bc7)) (q (w 0xc162108305083d 0xa741c8c5a90bd5 0x23743008902853b 0xfd4081421b8436) (w 0x22cc29088b48bf7 0x230c2e6886a8c17 0x2400787068c5b 0x1714404464b801a))) (q (q (w 0x3c37d46539022 0x288232fc00d0012 0x2352331c5690406 0x2a2332c903087a) (w 0x16a42f446698716 0x19c60eb8b348cd7 0x19ce0eb87291029 0xac233cc9970c21)) (q (w 0x172c374468383ea 0x213c004800d001e 0x203c2e587f88d1f 0x172c2e488728d23) (w 0x1a642f288788d33 0x1a6e0ce8ba88bcb 0x1a7e5c186031971 0xbf4448860311fd)))))) (q (q (q (q (q (w 0x1aae16f8c928d4f 0x1ab63ff81610fb9 0x1f6435ac1610ff5 0x23f40bf89008d6f) (w 0x5843f446b99206 0x5843f046c39016 0x5843f746c59006 0x1b961158c968dab)) (q (w 0x1bae16f82db192d 0xa7c51385c71915 0x171c43646ed8532 0x584201471b91b6) (w 0x202c30187fa8e53 0x5840b387828e5f 0xb7c16d8c8a8e67 0x64416d8bdc8e6b))) (q (q (w 0x240430088da8e7b 0x1d560b3879e8ea3 0x313a3c4c1670f2d 0x32844064795834e) (w 0x1f7e39489c68f77 0x2044413c10d1429 0x20ee449890f0fde 0x1e3a424c5f91119)) (q (w 0x17d444a485182ce 0x18ec48448a98c06 0x2e2c40948bd8c82 0x223c0eb88fc917f) (w 0x230e125858a9183 0x231643e85c7121d 0x231e40585f51025 0x232e0c78191046d)))) (q (q (q (w 0x1fea399c73314f5 0x2032466c881010a 0x24563fd88130a96 0x223a4afc1d713ed) (w 0x88c3c949939506 0x17fc2a649af916a 0x26f62ff880e8a9b 0x1fe21e2c3c51319)) (q (w 0x181440145a38b46 0x17e4414498d8ff6 0x17e448649d99706 0x17cc44849db8bfe) (w 0x1f8a4edc9db112a 0x1cce3998805146e 0x27de3ff81670f25 0x27ee43285c71125))) (q (q (w 0x28be3d385f70f2d 0x28ce2fe86051121 0x28cc44285ff11b1 0x1ef430287b4946b) (w 0x21dc2e38906946f 0x1ecc2e687c2948f 0x34004882c94ab 0x5843d44a7b801e)) (q (w 0x1a4a529ca5302ca 0x18046114a7d8a66 0x8a411a865e9507 0x5be0b3816e950f) (w 0x5bc3c281650f01 0x22ac03c879682df 0x2a2c11182149517 0x22ea545c8d70f2e))))) (q (q (q (q (w 0x182c30b4a918c16 0x8a41774a9d9176 0x2a8616c8b7e953f 0x29ea424c8a91091) (w 0x2732556c2dd05b2 0x6443554ac59066 0x2b1e2998c6c8d57 0x212645488491205)) (q (w 0x1d41ce82230a95 0x22a65078518873b 0x2b2e16e806302a1 0x2a7a567c35f00b5) (w 0xd842b64a9f85ba 0xea411a87411346 0x2c461b2846e95d7 0x2cb644585c51125))) (q (q (w 0x1f7258acb150809 0xb746254b35961a 0x20ee41d89009673 0x240a5a6c1250859) (w 0x2eba5a9c89503ae 0xc343be4b678692 0x270610c89c096db 0xc3438283ef1875)) (q (w 0x34004817a9717 0xf361e68bdc82f7 0x24f2495c2df1255 0x16ec4954b8f89b6) (w 0x22122ddc2df0a76 0x32442de4b99976e 0x24cc3068c36975b 0x171426d89410832)))) (q (q (q (w 0x13cc510460d8726 0x2ebe0c682311443 0xbba5d8c201046d 0xb9c1774bb39672) (w 0x2ede0b087ea976b 0x298a5dcc21905dd 0x136c15d4a6389b6 0x34c08042bb8b8a)) (q (w 0x220e69e8882977b 0x2925dfc5211685 0x2e3c37d4037806e 0xdba5e1c6d70e12) (w 0x5cc25b436f840a 0x1bb615186ec896f 0x2aba543c22f150d 0x12045e64aaf8b96))) (q (q (w 0x2f3e23d8d34979b 0x16ea355c17f0d55 0x180458e45bb8322 0x2f5e2e58cae963b) (w 0x302a5edc5c71aa9 0x18fc1054beb8c7a 0x3ae30180ea8417 0x1d8a531c63d14c5)) (q (w 0x12cc2e947638bf2 0x2fd60c88c928ba7 0x9ea2e4c5c90e91 0x5dc2cc427b8c06) (w 0x19c630086708b33 0x6ca339c6050ce5 0x5dc4d941838306 0xaa631d82a88367))))))) (q (q (q (q (q (q (w 0x175a3a4c4811961 0x17f418245d78c7e 0x17f63018bf0860b 0x1ca307c5c30c1d) (w 0x31464e407388f6 0x82e23e820a9367 0x2a0a141c63b0505 0x8b405d447d8902)) (q (w 0x8b623d82a88177 0xc12154c60312bd 0x18ec03943058902 0x11ee1ca837680e7) (w 0x31c20fdc1fb0561 0x12064e186250e3a 0x1e3c440807908f5 0x257e29088e28e3b))) (q (q (w 0x2a0e3d185ff0f1d 0x2fc63e485ff0f69 0x301e3e286030f69 0x302e3c786050f2d) (w 0x1e0a609c1150fe1 0x57c3f8478382c6 0x309e40987a71847 0x1fc2590cb210f55)) (q (w 0x1faa617c81302ba 0x29a2618c80d02ba 0x113c68d4c3785b2 0xb64177444f892e) (w 0x2c840ae87829873 0x2c861018c7e8f07 0x1f1a61ec0350211 0x5943e54c319862)))) (q (q (q (w 0x1b4636883089883 0x155a621c3b70935 0x246c2ef855d062a 0x1fd218ac4db1232) (w 0xf5421549198472 0x1ffc1cb89149237 0x2da440587bb0f0a 0xb4408682c0872f)) (q (w 0x312e0ae87ec988f 0x2b745f14c4d8f92 0x31460b187c895bb 0x23fa1cbc3971019) (w 0x209e3f68891104e 0x126a630c44318f9 0x28245c04c5b98b6 0x19f400081a298cf))) (q (q (w 0x60bb8661048a 0x425884b515e9 0x85c0f68255035e 0x75c4b0867119a6) (w 0x1eac0b487848347 0x202a122c7830f9e 0x267c313466192c6 0x1e0e11c86708cfb)) (q (w 0x258e445860511a5 0x2dfa4dec9bd0ff5 0x239a638cb830bfe 0x238a639c8870bfe) (w 0x200a63ec8870c06 0xbba643ca971992 0x5f463f4c8d845e 0x1ed40b287fa98ff))))) (q (q (q (q (w 0x207c302882c9923 0x32761a28a249927 0x32650c50f0c4d 0xf2c2c54cad8066) (w 0x223c30288d6995f 0x32ee3bf8bcc9963 0xc023a6c0590e99 0x7dc5fa49d393a6)) (q (w 0x1312660cac714ce 0x7dc563431b8636 0x99c42e4a6794ce 0x331e1f9869490bb) (w 0x1c52667c96d0701 0x28242374cd38682 0x33661d48d0699af 0x22aa66ecaa701b5))) (q (q (w 0x12165dd8803090a 0x297451283110959 0x2022188c005068a 0x204a5ddc8d30906) (w 0x2032672c8dd0906 0x32ba674c8d70906 0x14c1c34caf8b56 0x34062d38ad099ff)) (q (w 0x15ea683c1a10255 0x248c50e8b7b181a 0x202a2bdc4a10eca 0x296a491c8d50906) (w 0xd04215457b8af6 0x296e1e48b70943b 0x203a2bdc5930af5 0x1f4a606c8d90906)))) (q (q (q (w 0x1d8a3e9cabd06d6 0x22ac3ee88810886 0x25bc0c08a4c9a13 0x14c29ec30d0a7a) (w 0x28741a74d0b870e 0x34263058d08943b 0x1ffc3ee8c471101 0xe941ac8484988f)) (q (w 0x10aa1acccb301b6 0x21b2687c34f0696 0x14f2241c7f90906 0x34564d18349128e) (w 0xac268ec1d70a19 0xd7c3a04d1f8456 0x36c1d287d31346 0x337424289eb1696))) (q (q (w 0x2db42bd8bba8fa7 0x248c25787d319d2 0x339460689ef086e 0x2d2c4f58485133e) (w 0x2f2a2bdccdd01b6 0xff4382837d095a 0xd64659812b07da 0x2d2c06d899f0af6)) (q (w 0xd6666e848513d6 0xf2c38284ab1411 0x2d2c06d8cb30256 0x33744f58359090a) (w 0x15ee0ce8b9286fb 0x28245c082251795 0x1a942bd828a8fa7 0xc0c11c8b7b0e32)))))) (q (q (q (q (q (w 0x12a41fe858b1776 0xf2c1f980e1093e 0x341c4d08ce90fa6 0xdf465983a50256) (w 0x36c31989ef06b2 0x120c24289eb1696 0x1c14568435999ba 0x4ac1bec3ed07e6)) (q (w 0x32cc2bdc3a50907 0x33744f5848506b2 0xd3a06dc0db1696 0x31fa1a7c2ff079e) (w 0x2cea1acc1810312 0x332c27884cf0372 0x18ce1e58b70890b 0x26941a74923973e))) (q (q (w 0x30e06180dc869f 0x21d206ec36f0a31 0x32ec23e436f8b8e 0x18f431b890893d7) (w 0x22ec23e88dc93df 0x304c46e4b4b9206 0x9c011840496db 0x148431c8c2c804f)) (q (w 0x1ffc40587cf101a 0x241a5c9c0db1006 0x22d2483c6370c72 0x30b25ddcd090c72) (w 0x1f143dc87bd0a42 0x36c5c9815d1862 0x1d942e389329727 0x241c5dd88691172)))) (q (q (q (w 0x2bfc4054bbb81b6 0x107a606c8030ffe 0x1e9a609c0db023a 0x22b2616c37700ee) (w 0x29fc3df4c7f93ee 0x4744f5416f82de 0x222c5e0889293d7 0xb8a53fc5cd0b8e)) (q (w 0x32ce06d832d152e 0x36c08a82d105c5 0x2d8266ec32d1977 0x235c3f0871b0a42) (w 0x1e2a5b0c0db120e 0x1d94285847d055e 0x25544998a891712 0x36c29086390a4e))) (q (q (w 0xdbe1b7890099cb 0x21e46b80871019 0x262c196883f08f9 0x248c5e9483f9426) (w 0x36c1cf8ca49247 0xdac5048476873f 0x2f4a674c5030952 0xec43cb4d099412)) (q (w 0xfb45e94d218936 0x34966748d2396e2 0x10040708c5b1a4d 0x1acc5c485f1077a) (w 0xb444f48a1503ae 0x1ffc3ee83c31166 0x36c1e288bb1156 0x28560eb8cb28787))))) (q (q (q (q (w 0x12fc0d782810001 0x56c1bd8217167a 0x1434042863712c2 0x1f943e787ef0ce2) (w 0x19bc32d86df1512 0x32ec16582cf137e 0x285437b86f313aa 0x2a5c196847d03ae)) (q (w 0xdbc1cf400181b6 0x1fa448082d10c6e 0x248c54b85730002 0x27a421b83c3078a) (w 0x1f840af8d208003 0x309a000c0011006 0x53c69280011a9e 0xf0e2d489448003))) (q (q (w 0x20243fc85cd1819 0x17343448216897f 0x335a344c0db033a 0x251628184a906d6) (w 0x2cf44ea8bc91825 0x20e61b288389967 0x319a5d3c5c5174d 0x2a541de850d093e)) (q (w 0x271c0eb8b3d181a 0x202c1e284370fee 0x1ffc405832d01b6 0x2f045cf8b10938f) (w 0x315c62f83909623 0x11bc41c83918456 0x271c58884ab1412 0x272459e49c78002)))) (q (q (q (w 0x22b4471847d13aa 0x75c00d4b9f81b6 0x8e44da80db16b6 0x11bc1f683f30b16) (w 0x22e43c982351072 0x162a4dac3c51166 0x11bc50083f312e2 0x1f1411a883905de)) (q (w 0x304c23e83bd0f3e 0x2cf41cf89d5058e 0x36c08e83c5086e 0x68c0cb86509783) (w 0xb2c167870d042e 0x64c4df865b1512 0x1bcc17181790962 0x2140eb86730dee))) (q (q (w 0xdbc4f4832d08fa 0x26d45e080db023a 0x12e45cf816502ce 0x4741e28573086e) (w 0x68e1b289f282f3 0xb8e2558a0908de 0x8d463f417982f2 0x173443744b19072)) (q (w 0x11f44ea8b3d136b 0x27ce06d88e311c2 0x8d43ce85cd0145 0x282423788391782) (w 0x27cc0b381650956 0x12ac504846f0962 0x271c08e81791622 0x5e600083c5086e))))))))) (q (q (q (q (q (q (q (q (w 0x1e644f4807712c1 0x20144568219046a 0x28244df846f1072 0x2c4440a84ab0dee) (w 0x27744718cd1100a 0x421b81790c76 0x5e61f68b7080ef 0x25140d184b188de)) (q (w 0x27760008077138f 0x27741c888390961 0xe460008077128a 0xf1421b895d1965) (w 0xe440008077128a 0x2bc41c44b181b6 0x173465949dd86be 0xf1421b88e110de))) (q (q (w 0xe440008077128a 0x36c65949f381b6 0x17ac1b58950973f 0xfb411282a308de) (w 0x2e7c0b28b7114aa 0x10dc1c884b113e6 0x403b8945078a 0x1bdc4e088388723)) (q (w 0x2140ce8c1308de 0x2dc44f483bd07da 0x22b440288e110de 0x1dc4a283910c76) (w 0x1de00083c5086e 0xc5e00380c7062d 0xfb41f98a011185 0x20e4177846f0532)))) (q (q (q (w 0x59c3de8797046a 0x11cc5d78aad02ca 0xb8e40182e3119e 0x21b21c8c2351071) (w 0xe443c444b18b9a 0x2c442558a0908de 0x271c40188cf05c6 0x17aa171c00100ee)) (q (w 0x1e5c151839109da 0xb8c0b281670f7a 0x403b88cf1006 0x27544628b3c80ef) (w 0x2c0c1e284371696 0xc5c4b842e381b6 0x4744e382e2862f 0x403b88dd1026))) (q (q (w 0x59c1c887a685c7 0x309461644ed88de 0x1b7c504846f0722 0x2c4419686f30956) (w 0x23ac21b89031696 0x1e2606d88dd1176 0xfcc2c583170bd5 0x2514276831787da)) (q (w 0x204c08e82e30f12 0x403b88eb11ba 0x1de1968ce48003 0x310a171c7eb0fd2) (w 0xb8c23384631a36 0x119e06d865c85c7 0x13b658c88350805 0xff44e883031799))))) (q (q (q (q (w 0x119c3c583bd0eca 0x2724523836f0726 0x20d45dd465d920e 0x4541cf4789878a) (w 0x1e24171839f85a2 0x448383c5086e 0x26dc19684ec85c7 0xb8c1b78a470a42)) (q (w 0xb8e06d8001120e 0x161c24f8af50035 0x16443ff8c13077a 0x275430588b31686) (w 0x36c4838b3d152a 0x21e03b808689db 0x2d6c0ad808503b5 0x1b2c05c80b30cfe))) (q (q (w 0xcbc19482cf15ee 0x205460980730812 0x202c20c820b023a 0x238c47688fd1202) (w 0x260c2768333010e 0x2554337865b13aa 0xf142b98635167a 0x174a043c0db120e)) (q (w 0xc940da85d71082 0x1d9424885571032 0x148441f86fd0e72 0xb2c16783930972) (w 0x27244ae8a4706de 0x2e606d89070cba 0x26da0edca890241 0x10dc17180870172)))) (q (q (q (w 0x2d82043c001078a 0x2e646a8437106a 0x36c1c9840b0831 0x235405c88cf0e36) (w 0x21c45588d711b6 0x448383c5086e 0x2e60cf89f0810f 0x1f4a0cfcd25010d)) (q (w 0xf6412542e38952 0x67e41a819e8653 0xcce1de8c131021 0x102458083070171) (w 0x1fcc3fc860d0416 0x203440388090ffe 0x107c20e811f100a 0x10dc5b883bd1826))) (q (q (w 0x25544c18b3d13aa 0x67c4a287790e26 0xf140008907010e 0x5943dc40b981b6) (w 0x2dc208fc8ad0ffe 0x2cf44ea80b90666 0x251448383c5086e 0x36c0008087033e)) (q (w 0x21c0cf894512ba 0x67e41a8d228173 0x177a183c00105c6 0x104c4ce861504ae) (w 0x19dc25284c3035e 0x82c2ae84090d2e 0x233c1c9860d166e 0x1d64389838f060e)))))) (q (q (q (q (q (w 0x1de44e289830e72 0x10dc59e89551266 0x226c28083c50ae6 0x136c455882b11a2) (w 0x241c04382e311a6 0x2e446d800111ae 0xb8c46985c501b6 0x404380b911b6)) (q (w 0x22d459a88b2810f 0x1fac4608cdc8173 0xc0c42c41af91fa 0x281c5e68507012a) (w 0x1d943b689d11426 0xcb43c585210726 0x22c42e68868812b 0x23cc2e6887485c7))) (q (q (w 0xcce0638970860f 0xe3e290867908f9 0x102e3c5899708f9 0x2e4a209c31717a5) (w 0x28543f48c290086 0x2a5c21b801b0172 0x76c379404381b6 0x6bc3f4847d0a42)) (q (w 0x2a5c02180b905a2 0x6c000843719d2 0x10e41a80db010e 0x161a039c99100e5) (w 0x168205cc5e70992 0x1dc29081210e46 0x1de40688051016 0x127c32d87830b11)))) (q (q (q (w 0xcb423e86730dee 0x5943e241db823a 0x47c03b81db11c6 0x10762f585e70546) (w 0xe741518a9f0f25 0x1ffc4598cbd023e 0x2c8a08fc8ad116a 0x2e3403b822917da)) (q (w 0x9fc3384077872e 0x1bdc4ea865b167a 0xe3c23e86f110ee 0x36c042811d065a) (w 0xa8c54f875484ff 0x238c65c81650f8a 0xdb408f807704fe 0xfcc2d4846f06ca))) (q (q (w 0x10dc00d841d0b22 0x36c2398cab078a 0x47e5ef880c80ef 0x4021894500ed) (w 0xa6c1944043810e 0x1de2f585870b12 0x304a13fc0850035 0xca63ff860b0cf2)) (q (w 0xdb647a85cd10ed 0x275459e8307071e 0xca425f811d1826 0xef42c1851301b6) (w 0xca6568859116e2 0xca21c7c5cd0f19 0xc5c180836b06be 0x41e284370086))))) (q (q (q (q (w 0x33a40d74043810e 0x22d421b801b106a 0x10c31d863911ca 0x104a0d7c0db0002) (w 0x23940d78329906a 0x4021863b0c72 0x2e41fe4043810e 0x2f4a05cc3ed07e6)) (q (w 0xca404380b9106a 0xa8c5dc41af810e 0x59404287bd0a96 0x2ab41c9801b1006) (w 0x251446a80db1956 0x6bc4678473010e 0x402188d71156 0x23542e68bbe8653))) (q (q (w 0x2dc42c18bcb10da 0x235c31c83c5086e 0x2b442c8804311a6 0xc5c237835f0002) (w 0x36c0d780870652 0x143424f8d088087 0x2d4c19686f31512 0x33a45b689031696)) (q (w 0x237445d83c5086e 0x10c41a80db0036 0x1b7c13f8b78810f 0xcb440988150de6) (w 0x21c47589451206 0x448488dd086e 0x21e06d80431176 0x67a0d7c9ef121d)))) (q (q (q (w 0x173443e419f810e 0x204c60989d5167a 0x23ac5b888bd077a 0x10dc04388fb033e) (w 0x10c00088dd078a 0x257c472400181b6 0x21e0ef85188087 0x4820cfc0790021)) (q (w 0x594401427f8a42 0x12c446943178f7a 0x2bfc2f887e88653 0x36c59e89d501b6) (w 0xe764cf8000872f 0xc0c3f589170fc5 0xef423e83fd022a 0x25541cb89d50dc2))) (q (q (w 0xe5e06d832d167a 0x22b44558bcf0fb9 0x10761b285668827 0x100438180c70b1d) (w 0x34c0768102894b 0xdac1c684708963 0x203225fc5030952 0x304a276c7ff0726)) (q (w 0xfb423845a18c0a 0x140c4cf8b710346 0x2e9c2f845038a66 0x181447487e311c2) (w 0x14bc2ae45d381b6 0x106426d8409166e 0x1fac3f3820b0726 0x104c3f787e50fb6))))))) (q (q (q (q (q (q (w 0x1bf439c8b890be2 0x121c302893312aa 0x76c402441381b6 0x76e47188cf115a) (w 0x25c412582db05dd 0x20e42388caf1402 0x76c3998a53046a 0x267c06d801b086e)) (q (w 0x27241cb452f8002 0x17c64f088e3115a 0x10042c580ed0495 0x1bac019897c8c17) (w 0x92c06f8a790b12 0x294c30583d907da 0x6c21b81db0e66 0x4297873d133e))) (q (q (w 0x75c58e40df81b6 0x14be60781a683b7 0x37e000841b01bd 0x182e456863f1171) (w 0x1836534863f1915 0x29a232ec2310456 0x315c325867382c2 0x19e634988390456)) (q (w 0x2af233fc2350e65 0xc045f7899f0cf2 0x16b44c286190b56 0x1b0a06fc00101be) (w 0x17c435687df072e 0x1b14467439793c2 0x267c4ac83970be3 0x37e06f8001086e)))) (q (q (q (w 0xe5e408863d1019 0x75c292863f11c5 0x233a33cc0db0036 0x37a356c8db0c7e) (w 0x23d206fc0010836 0x174a362c8f90c7a 0xd4c2f889e10826 0x2dc41de83ed08e2)) (q (w 0x140c1ce84bf12ba 0x37c2808607086e 0x25c464240df8002 0x106c06f439d8496) (w 0x294440240df8002 0x2cda209ca530fc6 0x2a5c160447189b2 0x8d40b744bf8c0a))) (q (q (w 0xc041f683fc8a07 0x2f54255836b0992 0xa6c64b86eb1256 0x19ec2f38af300ee) (w 0x600080df0b4a 0x12aa03bc22b0ad9 0x16444f140df84ba 0x2cf45df8aff152a)) (q (w 0x21c43fd425d865a 0x86c21b8b3d13aa 0x1f644468881110a 0x9722e9c0db0002) (w 0x171c2e9425d81b6 0x2254449863710ca 0x241c0d745d38002 0x11cc69285d2835f))))) (q (q (q (q (w 0x174c49184728ba7 0x2f4c05c8d008be3 0x2e623985d30be2 0x11ce3ce819d0f19) (w 0x28822e9ccf317c1 0x148c28345f1831a 0xf8c5048af7093e 0x2dc11a883908de)) (q (w 0x1b7c23e820b0e3a 0x1dec4ea8a950dfa 0x171c56c8b3d1266 0x10dc41a888710ca) (w 0x6c444821b0ae6 0x2204446832d0172 0x36c00088950c6e 0x2c4205bc0011126))) (q (q (w 0x29fc3874507906a 0xd941c888650e3a 0x2f14443846f0c76 0x223444a801b065a) (w 0xe4606d821b1102 0x22ea291c9b511c1 0xe42387c8ad0c76 0x428384ab1412)) (q (w 0x444280b9016e 0x10e02188ea816f 0x224c43285c704b9 0x22044468895111e) (w 0x410d80b7035e 0x86e0008885086e 0x27445f6873908e1 0x23340b28b790f6a)))) (q (q (q (w 0x148456988810ff6 0x22544478887065a 0x221441a8881111a 0x2dc05c80010436) (w 0x2e641a80b8816f 0x340a10dc49f1449 0xaec18a8409043a 0x2af444783930832)) (q (w 0x11bc1a9836506d6 0x1d64389820b02f2 0x24cc3bc89830e72 0x222c596886512aa) (w 0x6c05c8945110e 0x22541e288930c6e 0x2074440888910fe 0x36c05b8001086e))) (q (q (w 0xc560b3879c84bb 0x2f2c5b8858315a1 0x6c10c85e286a7 0xd7c1b588390a32) (w 0x18ec1a980db0b9a 0xf144458865110e 0x11bc1af8001112a 0x97405c894502f2)) (q (w 0xa1c47540b7816e 0x267c05b40b9917a 0x1f6435a888684bb 0x106c12e8001050f) (w 0x3ec0a34001816e 0x9762328300816f 0x202a1a9c0db15f9 0x8c468f43919842)))))) (q (q (q (q (q (w 0x11be64b8ac488cb 0x30aa238c4f70acd 0x5e60008b7102f2 0x141e2e385cb1215) (w 0x141c43c85c310f5 0x318452b87f48bc7 0xb0452b885a8d6b 0x56e06d815a8e3b)) (q (w 0x107a210c0db0841 0x36c248441f81b6 0x108e06d84228923 0xde21bbc0db06ed) (w 0x36c1ba437981b6 0xdee06d837a86eb 0x1afa391c0db15f5 0x36c49946bf81b6))) (q (q (w 0x1db606d87728eab 0x1de231ac0db0c69 0x36c59e477381b6 0x1e0e06d89548ef3) (w 0x2d6a3bdc0db0ef5 0x36c2a3478981b6 0x105e06d84168a8f 0x1be200dc0db0035)) (q (w 0x36c39f46f981b6 0x1e4e06d893a8e7f 0x2502228c0db08a1 0x36c4c347d381b6) (w 0x1fd606d8b428fbf 0x2d5a40cc0db1681 0x36c652482b81b6 0x104606d8410907f)))) (q (q (q (w 0x9ea293c0db0a4d 0x36c13b427b81b6 0x83606d820c84ef 0x2aa22ebc0db0bad) (w 0x36c15e484181b6 0x188606d8620857b 0x2e3a2a6c0db0a99 0x36c5df485981b6)) (q (w 0x11ee06d847a90e3 0x24f2459c0db1785 0x36c15d48bd81b6 0x5e64d2817881b7) (w 0x304215dc4f718d1 0x57c40748c38536 0x1c041d887a30fda 0x6742a448d18936))) (q (q (w 0x2c611580b0920f 0x2be29b80af0ad9 0x242e3f382d11115 0x52491c5370955) (w 0x125c468897b0002 0x17aa499c497134a 0x564479493b970a 0x5664858a051116)) (q (w 0x242e1d5855f1501 0x24f655a80890a79 0x19bc0ad811d1121 0x15740e987430502) (w 0x136427889050446 0x18ac42f81a709aa 0xe2c348830d11b2 0x1e8c55a80711346))))) (q (q (q (q (w 0x141c67585e5127a 0x13940a58c4c9283 0x1af41f885eb05d2 0xd7418087051716) (w 0x3bc0118691070e 0x1794675830d0da6 0x25bc52646d38a0e 0x1b4c1868345095e)) (q (w 0x1b4e2f28ceb000a 0x14f41a484af1291 0x1794675830d0da6 0x141c65589408da7) (w 0x25062f280050da6 0x239a4a2c0270a79 0x1a441e4812b02ce 0x251449e89410f46))) (q (q (w 0x268c55a8705004e 0x1b4e2f28ceb0da6 0xe2c1c9849b11cd 0x56c0e881f2927b) (w 0x9444df866f0426 0xa040cb819b0e86 0x8a40e9855d0d1e 0x20f445288ef0432)) (q (w 0x1b4c45b80850c56 0x239c0b087ec83e7 0x10e43478497153e 0x22440f982ef04e2) (w 0x24f45f684d90bd6 0x339c4828cab0d22 0x22dc28385e50546 0x1c043f641f38da6)))) (q (q (q (w 0x59c0af88e70503 0x6c34881f30f46 0x332a3a1cc5103e7 0x230c3478537095e) (w 0x1d5c60a83af0602 0xaec3a187a3046a 0x141e2f2850709e2 0xecc1808aed1895)) (q (w 0x141c0f987c90da6 0x59447345078d22 0x1f2428383ad0bcb 0xeb63d1869103e6) (w 0x7cc3e4849b0bc9 0x1a440b18691075a 0x1f7a0f9c1f30f92 0x126a1d6c32d03ae))) (q (q (w 0xe1a241c4970906 0x2fec2f545078112 0x1a3e04283788bcb 0x3052369c05f040d) (w 0x7cc43c47438a6e 0x4ec54c8b7e8fbf 0x210209dc2dd05b2 0x75c2628297036a)) (q (w 0xf9c36c83091262 0xf1c17d82f907ca 0xc35486cf0dce 0x8fc11d807b0c8e) (w 0x23dc0ce828b0512 0x21403f88b7156a 0x1d6449c815b0842 0x1dec32c8b890d4a)))))))) (q (q (q (q (q (q (q (w 0xd4c3c186350eaa 0x20f445288791372 0x42c40780e10fbe 0x8bc5bf40038c82) (w 0x3ec06b80a5153e 0x10dc0a841b581f2 0x24145bf800305b2 0x6d41148235045e)) (q (w 0x3f45d940038f92 0x217c00180a50066 0x15c4488a3511b2 0xe402e804f024a) (w 0xe3d187c9000a 0x42414bc29916fd 0x29411482f9845e 0x19c17c42fb836a))) (q (q (w 0xa5a17cc7ed026a 0xbe41778297853e 0x7c09d82fb00ce 0x31400186e90046) (w 0xe3f687a30f92 0x232209dc01f0211 0x4ec17cc6e901da 0xa5c02e82ef027e)) (q (w 0x32145bf413b80ce 0xa5c09d822f013e 0x12f209dc7ed00ce 0xb7416c8b7f045e) (w 0x1fb409d81b5028e 0x2364544827e8277 0x1464218852711fe 0x2414507885f116e)))) (q (q (q (w 0x3354044805100a6 0x2f406c89e70dd2 0x8c3ef80ad0212 0x11c17c41b5921a) (w 0xb845bf8033036a 0x8c177889105b2 0x35c02241b5852e 0x2641178b7f008b)) (q (w 0x2dc54f4099836a 0x4ec04c806705ba 0x1f243d187ed0006 0x203c0b2816702c2) (w 0x3fc51c80ac8007 0x2a7c0a6814707ea 0x266114806705ba 0xa5c06b8c6b16fd))) (q (q (w 0xcc55040b78132 0xa5c05b8101028e 0x32345bf40b78132 0x4ee14b80d7027e) (w 0xcc04f8c3916fd 0xa5c05b813b0202 0x5843d187ed0132 0x266001880f02ce)) (q (w 0x13c37480271191 0x2de07f80d3014a 0x54425384011191 0x19c16e8a9f016e) (w 0x165c5bf40b78452 0x4ee14b82d9026e 0xbbc117853116fd 0x1fb405b82970276))))) (q (q (q (q (w 0xc0b381610f46 0x203a001c80f0132 0xe00187c902ca 0x18d204cc10b02b5) (w 0x239a05bc15b0cde 0x1be209dc00311a2 0x2364310851f1662 0x269408682d10ec6)) (q (w 0x125c3f68827086e 0x6d644887df1a32 0x6d43d1815f0501 0x18d43aa865b0eca) (w 0x1f7c48689db0c72 0x217c407800311ce 0x239a09dc13b120a 0x4ec4cf8003092e))) (q (q (w 0x29a001c00311ce 0x63c27f40a78112 0x6d60eb87888277 0x194213fc2231241) (w 0x1dfc1bb428183da 0xbe63888388852f 0x19f217dc6db06ed 0x13cc4e943098a66)) (q (w 0xeae17f83ab07fe 0x2fa21e3c2690c49 0x26c45eb43ff9272 0x17bc27b840e897b) (w 0x6741208746881f 0xb0a27fc62b0c52 0xdc20f5c1f103d6 0xa2a0f8c04b00b2)))) (q (q (q (w 0x128427f45978482 0x19f657c85668c8f 0x2192268c30309a1 0x1aa6676888b057a) (w 0x17aa367cb450601 0x14cc5f746d984d2 0x144c1ae8a808db7 0x1ba6503877a8dcf)) (q (w 0xe7a27cc1c509f1 0x18e445d439f8886 0x1c4622182768df3 0x56a3a3caa50ef1) (w 0xea42b6477f810a 0x4d401181028f47 0x1f2601780ad0156 0x2b23f6c4f30add))) (q (q (w 0x19aa413c069075e 0x2a243bd466b8536 0x18e43aa8b48907b 0x108242fc5f50a42) (w 0x16cc5ee443f887e 0x1b843c148798322 0x3341ee489186ee 0xdda1eec3ed084e)) (q (w 0x275c4084427864e 0x10fe08a843e914b 0x1d5245bc81910f5 0x164c3fa48c98bfe) (w 0x49c21747f58be6 0x20f428641278856 0x235c08e888e8857 0x23460768014907b)))))) (q (q (q (q (q (w 0x2366101861f1615 0x1e22473cb6f0c69 0x14523c4c5cb0482 0x3302477c62703ee) (w 0x2ca453648f7895a 0x20247fc96d1386 0xbec2ad4081868a 0x24160428b7885f7)) (q (w 0x25ca1d9caed0765 0x6a486c019038a 0xe4c17d8921810a 0x29d44a183271102) (w 0x86451a845f0c52 0x1a9c299888f0a3e 0xbec1e4888285f7 0xc2ff8a35137a))) (q (q (w 0xbee51a845f0c4e 0x2ca429983b30925 0xbec6398af110a6 0x28d422f86a705fe) (w 0x214e22f8aa285f7 0x220e51a845f0c4d 0x2a0c0b287c917e1 0x265463989bd02ce)) (q (w 0x2ca421783b315da 0x28d422f8a3307de 0x1894353853305fe 0x1a9c42982fb1106) (w 0xc2ff8a3508be 0xc2ff860712f2 0xece042837a85f7 0x1f264758b791175)))) (q (q (q (w 0x214e40686411009 0x202447081650f85 0x204c08f85589107 0x17c01b493d901a) (w 0x25061f783e0806f 0x1dd24a4c1cb1811 0xd0c28c495189da 0x257e195880492ab)) (q (w 0xa161428c7911c9 0x1e0a01bc005006d 0x29dc3df49739092 0x25f630288ce92f3) (w 0x149433c863f110d 0x182c0bf870e8cf3 0x261e31d88128c17 0xe1a4cacab50029))) (q (q (w 0xf324cbc38906ba 0x1be445a49b18b4a 0x322c31b88288df3 0x1e6431f87a4936b) (w 0x270631b88b89373 0xce24e3c4f70bdd 0xf2459343398b62 0x16ac1e7858a93a3)) (q (w 0x236283808c93a7 0x141e3c786030f3d 0x1a9a4ebc91b0029 0x278e4ac884913a6) (w 0x26a642489a912b1 0x1a9c180835d13ad 0x1fa24ebc9e312b2 0x1cba4f1c7d90c06))))) (q (q (q (q (w 0x117c4eb49e982c2 0x256442489e913c6 0xbba4d4c9a918fa 0x5424ebc22f053e) (w 0x81454f80ad01fe 0x16b44eb869f0452 0x1a9c17086270c4a 0x1a7e4ac884908be)) (q (w 0x278a4f7c0690601 0x1cba34fc9e90d3e 0x141e34f850702ce 0x141c60381650e5d) (w 0x141c01d8c7c8a0f 0x141e42489591352 0x10fa0f9c5cb03e5 0x170c524443f8c0a))) (q (q (w 0x26a64f68a1c8d3f 0x323a4f1c9ed1a1d 0x110c66e49e98c02 0xde0c680368887) (w 0x1c7242cc5c510b1 0x18e4233471d8bfe 0x27b6067840088cf 0x1fd2483c5cd120d)) (q (w 0x1404647f58b86 0x27ce37c8a9c811b 0x36a438c63910e1 0x17dc1cf40db8c7a) (w 0x2563008094873f 0x1a7a300c5c513e1 0x18f442c469f8be6 0x27b606389ec90b3)))) (q (q (q (w 0x1fd234dc5cd0d35 0xe9448547f58c6e 0x25621e80949217 0x27c614f82990011) (w 0x2816450860310fd 0x25ba509c94b1649 0x29bc526830d000a 0x28563a9838492df)) (q (w 0x28762858725042d 0x18f43f7810d1125 0x18f43d04a2196e6 0x2acc4804a338f4a) (w 0x28e648787ef11b6 0x2372524c5430ad9 0x1e92528c8db0c6e 0x113252bc7a70c6e))) (q (q (w 0x18dc44a444d85b6 0xa5c2104a779126 0x2db431b87ee852f 0x1faa53fca51022a) (w 0x224a540c7ef0c7a 0x1faa541c88f0c7a 0x221a54cc7f10c72 0xda54ec8eb0bf2)) (q (w 0x14c23f4037809e 0xccc2c54aa1809e 0x25e65298978954b 0x20ca554ca531009) (w 0x39435f485d90ba 0x20143df88e9052a 0x4a402481509567 0xa543b64129825a))))))) (q (q (q (w 0x4744404ac58b8e 0x2aca440c7ff1156 0x1e72559c86f1392 0x27b42c7438f871e) (w 0x33c40ef49ed87b2 0x2bb6027812c95a7 0x1652578cc3511b9 0x2e43058af10c76)) (q (w 0x261e4c388048b2b 0x22ec4848af10f91 0x2bc60aa83768f93 0x224257bc11d119d) (w 0x32644084891865a 0x33541da4afb9012 0x2bf62b4856f0a7e 0x2bfe43285cd1115))) (w 0x2c0669c82030ecd 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1094496220117393614),(1,1982578),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,214),(12,1139543212648169648),(13,46),(18,127008760782983),(19,14429577351),(21,117661100073106),(22,127558852821160),(27,6494033121903650152587),(29,139103322202320),(30,16980385949),(31,1089999768255258790),(32,1843293),(33,9298240005718076661856),(34,815237854552858764),(54,66498447197157976588845200),(55,53199082445646305766228104),(57,1032515439619671655611281924127),(59,132506990543021),(61,122406174417886809864421391),(64,1058470171944542347),(67,1062978718233100426),(70,114363102445707),(71,13825605775),(72,9335146994218279608473),(74,571966081251154743316013768764),(76,1288114707659669518),(81,1450038),(83,7674777866107433869448),(87,1085496716772851885),(88,132505379930285),(91,38690127764663918926151694),(92,138554573062273),(93,132505379643537),(95,990895282651816076),(96,133606435250206),(97,954879131560116373),(101,1139547611231772903),(109,4501550551669362262064),(110,9298240006266356580493),(111,9187577555674530676905),(113,1139544311153205436),(117,11585037196439035723823),(137,15385071005063971299375),(140,76171477315286115515269330),(143,1080992561818869790),(144,109411771653779054783848495),(147,990912328638890130),(148,8117549280515465576594),(149,123709286916303),(157,136355549880501),(167,132506252451997),(172,579425457376132966859451785230),(173,1288046537603203086),(182,1008921229322182800),(183,15033630864),(184,80273610948643),(188,1035951624186159310),(189,98967590600871),(190,94018043199622),(191,16980582641),(192,124804368777350),(193,911232676960712175905661231149),(194,14905419600110310195234),(195,92918531571846),(196,95117554827398),(197,99515601338502),(201,194621209362531),(204,8117414164280441471121),(207,44131105699797614385815567),(208,133605092925590),(209,1117025214175879373),(210,132507057873108),(211,11275657350),(212,15436415143),(213,15436406918),(215,138555110064257),(217,2028404386284037923462673126735878),(218,316949526648469115558536011802),(223,136904298897592),(233,316946806048744545341571121166),(236,109412288162616966606446603),(237,264948790484262719457119920175),(239,11544125578),(240,15704883371),(241,15704875146),(244,9297861641219789971484),(245,11585104777371481120794),(248,8707854109071897878667),(249,16241319991),(252,114363101438023),(253,130304208887976),(261,12987052816778924777545),(262,1427417853497561692503810820003325882524778527),(269,129206173384803),(274,14832787659),(275,9298276025712023183453),(278,4612217506961602338876),(281,1121528812259319953),(290,10470228112),(291,2312442300355490579888528234397714),(293,12081062034),(294,16241819827),(295,16241811602),(300,127558852329543),(302,139103322218708),(303,127243722429311588778786836),(315,8458366497383761163934009743867930),(316,9187527986388124172342),(317,38689980141187678482087983),(319,11142342353119804121105),(320,123616354679158742884614178),(321,14020088509750865256508),(322,1080987069696835665),(323,15033663546),(331,302085178237151676367408152590),(334,136905506594969),(338,136904701190297),(340,32340979549720044529565710),(342,113253321924623),(344,98967590625448),(345,139104932503705),(347,1139539912234213546),(348,9335174031209743933628),(349,16712081577),(350,38690127697123120131727374),(362,1121529914053189863),(369,126457662595150),(380,8634058125027579117706),(381,139104462545019),(382,15704481907),(386,57491443542417847953778846112267059206),(387,128658296463466),(388,1139543212648308924),(389,1094504467595583690),(392,8929282597998270988423),(394,1035907085978312735),(395,119856968769626),(396,9298140877039728304144),(397,108203214755541698122162214),(398,30226244894692669781499910),(401,1008927826593300624),(404,126458467901530),(405,1135026959375114270),(409,12416606359),(410,9298244509318241714379),(411,139104932528309),(412,1139547609620979900),(423,8966171585845403492558),(425,38690127764697458393366554),(426,292185285143004282784252739598),(428,9298240006262598221958),(429,117570471193471488694116358),(438,131956831346800),(439,136355146293354),(442,1504246261309063238),(443,1504246261309063182),(444,1504246261309030414),(445,1504245711217672206),(446,9187559534128390643919),(454,1139544311555875029),(455,126453501845520),(456,1053962164874338334),(459,136355549028382),(462,806230655230951560),(463,73446966471086422723354653),(469,76473708761182573151494313),(470,264946674421302480245042307086),(473,12322780866295170981919),(477,130307833077937),(481,1121529914053157045),(482,16913219707),(483,1139544860908789941),(486,9335151511563211866289),(488,13208891138769618264102),(493,1094495670428213395),(494,121510397894811),(495,8929215044004330766538),(501,1058460275534569670),(511,128452722283628533266571334),(513,136349911801884),(517,309519165923766794971609792538),(519,1121528813937361065),(520,12987052816778924785689),(521,15033663640),(522,1360181098864492558),(523,1927611017379864667),(524,36876591438807675664269391),(525,16980353181),(526,1085497268139434189),(527,12765696388745191374874),(528,12765696388745191309338),(529,12765696388194831515674),(530,98416425255046),(531,1504313881341321230),(533,38690127764705705200271402),(540,134706416558269),(541,16711950520),(543,12765583798203610259485),(545,37782879876059936313393181),(547,1139547610761879756),(548,122408351372412926619615298),(550,139104530170037),(551,15101288593),(552,38690127764710654143643730),(554,8117414164280441520273),(562,132503232192683),(563,309519165923766794971811274812),(567,9335174031206992150696),(568,1121528814205796521),(569,1035907082286850064),(570,1139544312226742453),(573,12322861933837510909966),(574,12765628834750780792858),(575,120410550648986),(576,76473708765689470910955701),(577,1121528263711842511),(578,9298280541963685781730),(584,12987084341976316444752),(590,117570471175457090184601610),(593,194620672491619),(594,133605831139538),(595,133055739748507),(597,15705358563),(598,16242229475),(599,16242262243),(600,968360241816297608),(603,1819518574713471015),(605,14429634631),(606,10588949044705781800982),(607,11585257889863274291250),(608,51513710416536266725746101328833404955),(616,1044962122310148135),(617,2974031),(623,810742502202146832),(625,134702188298408),(626,14631002247),(629,132503769120913),(630,1080977166776803358),(631,6789217056979600720008),(636,1117024664621465777),(638,623996742093032377854448730280),(639,21436154476303134535663187721095340074),(641,132506184982680),(643,15704932475),(653,8670987648569556943002),(657,126458870554720),(658,136355146301483),(659,1909594969401598011),(662,12684976266),(663,12617834630),(664,828761847775830166),(670,1040449725315235974),(675,7708172398800220013494626989596701),(676,292170473846255545673081602062),(677,309519165923712734181814820878),(678,4722884429816101527578),(693,1085495067505197165),(698,9335174031211086184660),(699,124524082331790108523298904),(700,7707632599821125204926016757661747),(701,9187491980133980053711),(714,76170960720874311200546891),(715,93696104969681552925835286),(716,247607957310063223079140941863),(719,12685041810),(720,12765561280206010277919),(721,15771557918),(730,98967925956662),(733,1139547061408850093),(735,1135041812513841332),(740,287236849716500806075570118703),(744,1058459725644046478),(745,118211594313880),(746,16980386005),(747,63145469517485875874361892038716915792),(749,120410281820243),(753,16644980855),(754,136903359299768),(760,9298244509318174343337),(765,995412625906122888),(766,1022604971449958754996294475818),(768,13208413754460270542886),(773,1085490669324083278),(774,9150593965844059193473),(775,4505254168279410255556399132841752717999538210),(784,38690127764679864059510810),(790,15436791927),(792,136905574211810),(793,1094501167718375630),(794,237503102533750),(801,14351864145614343323654),(802,2941243),(803,21436154476304343645950243087365562410),(804,14315123789751604543522),(805,810742502202245148),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,136354877857822),(810,3449143),(811,13245293700469504655382),(812,3514655),(813,3547451),(814,9150670551227517247617),(815,1080962878159519856),(816,1360215733547810830),(817,9298244509318241558704),(818,9298212975316300472413),(820,792713258540826705),(821,136905507012789),(822,114852675792886374056296508),(823,3547423),(824,94904624852840169098043423),(825,8264952087524080345117),(826,133605092409491),(827,3187043),(828,1117021365481775147),(829,139104933011640),(830,1085497268139466964),(831,132506184982684),(832,116009685147786),(833,98967926169768),(836,38690127697123120064577550),(838,133605831139541),(839,12322785372643577421855),(840,16241319966),(841,132506990731433),(842,1135043461982617785),(843,14315123807345938333762),(844,15436013683),(845,108203104088588605979025455),(847,13651153631026661179442),(850,3547447),(851,16242262139),(852,747786514374895943577919414286),(853,139104463233197),(854,1117015867520983130),(858,37783396492986988307562525),(859,10469777466),(860,1053910490579599466),(862,121510464946311),(863,38690127764677664767885334),(864,12416606363),(865,128653330301025),(866,1117024664419311718),(867,14942313105852063088706),(868,80273610948709),(869,15052993570294320398402),(870,80273610948638),(871,995412079841763470),(872,1837511533753065478),(873,71333560125763489681776779),(874,1116978477548707871),(875,1035908187906162790),(876,136905573769397),(877,1139543212648177852),(879,3481935),(880,3514703),(882,1085492316847087784),(883,8707921672962785812686),(884,202868486258806),(885,139103456174248),(886,101716369547383),(887,136905641320652),(888,27808651491856696255627278),(890,129207784603818),(892,1135039061318180942),(893,1080944184179867760),(895,1058466322915647630),(896,1843357),(897,133605831098514),(898,127008023134415),(899,702641815480746012),(900,1116972981198831736),(903,1135030265225158734),(904,8458366497383761163933457907425306),(905,3449191),(906,120410080518298),(909,136354072551514),(910,309521584070553912365539541018),(911,163354646046384696539016463816118745096239),(913,563016481593032760),(914,2973999),(916,1116978477481599007),(919,15704481822),(920,1139543212648169617),(921,15033663632),(922,1139547057851531384),(923,1053922586415644778),(925,3121521),(926,1139544862251368629),(927,4612217505313006092368),(928,70730683825120790760251596),(929,9187564045425672847533),(930,3121523),(931,38690127764710654143512626),(932,316949224306261700861674176526),(934,114363102224523),(936,1117021365079072888),(937,15906537681),(938,227057742069878),(939,132506722107537),(941,21270183535853054370894114311654572088),(942,3449209),(943,1090000867430719627),(944,1094503917571096746),(945,114852675792881974466011165),(947,1139547611231781084),(948,136904768422005),(950,38690127778222552604409912),(951,16912441374),(953,230906032767094),(954,309521886338996906153726410832),(955,2535600816102142132265419658395682),(956,228707009511542),(957,233105056022646),(958,1117024664487215302),(959,10551893420373029634070),(961,235304079278198),(964,38690127751168515153149978),(965,14020088508102268911676),(969,4722884455657577693222),(970,9150666051479267508358),(977,1085497266461343889),(983,684627416971264024),(989,1080943078694838302),(996,6774948801943641015287354764525582),(1001,4501550553319300980824),(1002,123615100291544634567647238),(1007,16241320050),(1014,1085494517749383337),(1018,563016481593196636),(1034,12765561280205473407007),(1035,1044962122311327951),(1036,563016481593065532),(1037,80273610948662),(1039,80273610948666),(1040,6494033123002691993736),(1042,927821796849270862),(1043,8892253978219175354504),(1044,1135006073687965820),(1045,38690127764679864059576346),(1046,981864992377716826),(1048,1094498968963571890),(1049,98968060395688),(1050,15101304989),(1052,132505983885488),(1053,94909975115782900746747951),(1054,1080983764852793371),(1055,4929066279031579953558946801221658),(1056,38690127764673266184437798),(1057,15101198493),(1059,136347428249630),(1060,16913350779),(1061,1139543210634641553),(1063,98967590600758),(1064,79171347234847),(1065,131956428775454),(1067,1179702),(1068,4501550551669362327608),(1069,14020088512500852293692),(1070,1139531664017686696),(1071,4612217506962676211772),(1072,15032827933),(1073,1085496716772876464),(1080,37783433399999682128470108),(1084,9335174029561348718773),(1088,119860592492571),(1089,126458870825062),(1096,316949526648469133152735584270),(1106,138555109154846),(1108,76171182131337843545833642),(1113,337599989490760232276095333976551935639608),(1115,9150148073741452017718),(1118,38690127778222551799103544),(1119,138553498763388),(1120,1080992560945946667),(1121,16711852213),(1122,138555109113975),(1123,138554169581598),(1124,1860057022767980603),(1125,131953543487632),(1126,113253590360079),(1128,10268893331),(1132,130307833176253),(1139,38690127764677114676428822),(1143,9335115480016877224109),(1147,9335169527061703123174),(1151,9335137998014544224463),(1154,100949475338874793977307167),(1155,31131869222130632009891854),(1157,72846451650959024357851345),(1158,1139543212648169641),(1160,133605361377478),(1161,1008885488952279089),(1162,623994319296972082435108093966),(1163,12322934001327489499206),(1164,11585361491348481859613),(1165,1094495670428688586),(1166,14430126151),(1167,1094498968963571858),(1168,5301854223),(1169,1085497817761079469),(1170,1135039057694302232),(1171,2941231),(1172,9150621011627119288416),(1173,139104597401773),(1174,7674741834561635860620),(1175,1094503917638443206),(1176,13872496542763753201752),(1177,16175079538),(1178,8855473062466563088465),(1179,1080943081916342302),(1180,3481959),(1181,9298280542511964856504),(1182,911200040096166672032875282462),(1183,103915124400182),(1184,1103514964244193426),(1185,1058466873409683663),(1186,1040449725315276938),(1187,118211460325511),(1188,70427751240800701101867161),(1189,116562259992721),(1190,116562125742219),(1191,11142297321521979711530),(1192,326705302400595679397629551377626795048990),(1193,127008023109782),(1194,1062978718434410635),(1195,118210788794503),(1196,15705260155),(1197,16644751479),(1198,16644882551),(1199,1135030266030170142),(1200,11142315338119512449038),(1201,126458467934310),(1202,932354533937168400),(1203,981898531575742554),(1204,14020088512500382261301),(1205,15532689992000989839430),(1206,132505379938511),(1207,127008761372879),(1208,12416606354),(1209,1927679194684194934),(1210,1139531662541144204),(1211,1139547611231568050),(1212,123155772538911),(1213,16175079631),(1214,1008926171553595451),(1215,968387732895285383),(1216,103914385932318),(1217,3514721),(1218,136355885326525),(1219,138553498542110),(1220,15101288661),(1221,3383643),(1222,14630739998),(1223,2842939),(1224,3416379),(1225,1080943079298834479),(1226,127007486197902),(1227,113813212414094),(1228,1134987379708313724),(1229,1008886590141939808),(1230,2535581007851665260734022372622370),(1231,16980386013),(1232,2072801),(1233,1040449725382910154),(1234,15101305051),(1235,8597119583838369095820),(1236,1053963273782313099),(1237,3481903),(1238,11437814556505862881302),(1239,8855364976073895190575),(1240,76473745663680669208248497),(1241,85222285762590),(1242,9298276004824792498305),(1243,136353267245134),(1244,1117015862554927120),(1245,139102986313901),(1246,16241352734),(1247,3547439),(1248,1117005965943611470),(1249,16980353243),(1250,3416445),(1251,136905372401833),(1252,136354475204704),(1253,14430126103),(1254,1139547611231699122),(1255,1094504467595583658),(1256,1139531116678127770),(1257,1139544311086096562),(1258,3416411),(1259,103365435662481),(1260,1135006073687965819),(1261,16913416315),(1262,1085496717645291693),(1263,136354475286558),(1264,136355549806721),(1265,990912328639283339),(1266,136354475286582),(1267,121508719665298),(1268,13355924648408021327914),(1269,264946977058590268120166260767),(1270,133605831139475),(1271,116558769823885),(1272,101716369547399),(1273,7707939643711617773671350822092860),(1274,1053965464549842987),(1275,113259362132046),(1276,1053905541636317214),(1277,16643973178),(1278,8080597228530393317516),(1279,1117019166458519654),(1280,118211795427475),(1281,9150670557827942449320),(1282,15704481859),(1283,3481969),(1284,133605831188693),(1285,1135030266030686301),(1286,129206173802669),(1287,1135039063399211180),(1288,14764736566),(1289,968390482009923719),(1290,1067469673812541582),(1291,136351858401432),(1292,3449203),(1293,792727552393306248),(1294,302090014530698906050714976270),(1295,132502963200105),(1296,9150666010241070784539),(1297,986406530189934742),(1298,129207784521866),(1299,101716369547318),(1300,5050894432363975042791408939614230),(1301,91580484731311107074310191),(1302,292170776262191403615400542222),(1303,1135026962529476624),(1304,1135043461982617789),(1305,1117024658647949328),(1306,16242131067),(1307,119856968982552),(1308,7018337719605312672548291732955167),(1309,108203214751035348977377327),(1310,1135043453391888414),(1311,3416435),(1312,2474746160557867102811193612845078),(1313,5387070839946763231283),(1314,11142315338119445266446),(1315,136355548946544),(1316,1085481873164337325),(1317,8671005660219421343883),(1318,1040455773166624934),(1319,136347495784491),(1320,1135043460169998426),(1321,10470228065),(1322,126454038716440),(1323,1135043455203942416),(1324,120410752016587),(1325,1035948325248606414),(1326,1058466322848465038),(1327,72846488503903778604712080),(1328,129207784038539),(1329,111225640025575111036100625),(1330,986402131404865678),(1331,1139543212648317117),(1332,1008905284121591904),(1333,13577871061738244931632),(1334,1139544862318485724),(1335,1040455773166624902),(1336,1058470171944542378),(1337,916112505662629218849355423799),(1338,139102919475402),(1339,138555109154874),(1340,76473561110659443088392348),(1341,981883686357368922),(1342,1139543212648358057),(1343,76171477202652687275352091),(1344,1117024659453255708),(1345,136355549028410),(1346,139102986403957),(1347,98967925956720),(1348,3481963),(1349,747788327321254800621033611302),(1350,139104060407989),(1351,11585073225236054728730),(1352,9298240005716868702286),(1353,32644945066126123295170586),(1354,3416427),(1355,85768014356507),(1356,1135039057962737692),(1357,133605831123122),(1358,138553498493024),(1359,101166680875153),(1360,120410550165643),(1361,1139539913106686140),(1362,1099011913835552919),(1363,1843419),(1364,123155772538910),(1365,1058466323049865370),(1366,981888633891168346),(1367,11437499272096421175334),(1368,1094495120404332698),(1369,74961665642069551003467826),(1370,1040449725315760270),(1371,114363102093451),(1372,1058469622188753101),(1373,15101239507),(1374,1117025214578606288),(1375,968389382498762887),(1376,986406529518493846),(1377,292170473846260052021756608534),(1378,38690127778221451213463577),(1379,1139543212648317100),(1380,14832787660),(1381,990887036314615947),(1382,118207903088787),(1383,66800715464475091397607563),(1384,136905574187238),(1385,98968060395691),(1386,1044962121573064870),(1387,1085491219147604166),(1388,4612217496515839148106),(1389,779209057533853835),(1390,1013428127685329041),(1391,13060772240176380764199),(1392,1843405),(1393,136905573728361),(1394,932353984919879819),(1395,133605361377430),(1396,1139539913039519898),(1397,72846414748459278966317201),(1398,119857170497679),(1399,1058466322915647686),(1400,12322785372643845726235),(1401,16712106153),(1402,13355929156955920621615),(1403,8265123182521163702299),(1404,132506252378321),(1405,7626800098750471153833098927865886),(1406,76473450466227096385077424),(1407,15436013626),(1408,1139547611231649965),(1409,138555109933185),(1410,1099011915513651410),(1411,139104597278893),(1412,6369280803736156874078517545369659),(1414,309519165923766777377276010522),(1415,132506990739625),(1417,109412682498185),(1418,968375634912002185),(1419,1121528813870252208),(1421,9298244509318241820880),(1423,7933050324479871901834),(1424,76171182140359338062487722),(1425,7674638260566769148044),(1428,1103511116020621519),(1429,1035951066040360999),(1431,8670983144970466771151),(1432,129758143275051),(1433,1121528813870399654),(1435,13577312604388730871887),(1436,103915124400267),(1437,9298280541963685331113),(1439,15101190301),(1442,995409880751382670),(1443,6789090952341408063623),(1446,8117553796212875042955),(1447,127008022642823),(1448,139104933011682),(1449,1135035757279698987),(1450,132506990280809),(1452,15101296721),(1454,11544125595),(1455,129207784546474),(1457,14430126215),(1458,114363102478471),(1459,1058459725174284427),(1460,113259361722383),(1461,932356186828890247),(1464,126458267320526),(1466,931042135182654066981213962281),(1467,1085496717980573866),(1468,12322934001327489499150),(1469,13208413754460270772294),(1470,136904701657257),(1472,9298276039463033012434),(1473,98967590600762),(1474,1135041812513849533),(1475,5131915132055235359049692041830448),(1476,3514715),(1478,98967590600734),(1480,9298276039463032750258),(1482,1139544312227045589),(1483,118211594018951),(1484,1008926173768163386),(1485,9298276039463032791218),(1486,1094503917571063974),(1488,8117274542246028501131),(1489,1094501717474189519),(1490,1094503917638443174),(1492,108203214805083494590242854),(1493,995415378779332754),(1494,9150688575523980214422),(1495,1135039612953878697),(1496,1080994214576455824),(1497,828759099734990987),(1498,9297987774448909254812),(1499,1080949679992872991),(1500,12617973809),(1502,6789108968389319221384),(1507,14429085719),(1508,126458267287635),(1512,136901614207111),(1513,1135030815786959004),(1515,11437499272096421175318),(1516,1035891143395270710),(1517,11437526291494759424041),(1520,118211594092690),(1521,123709286916241),(1522,684613670324084766),(1523,126035239624324992524451900),(1525,13577348635934797389872),(1526,16712007833),(1527,139104060317884),(1528,133051108515864),(1529,1058466873409249419),(1530,9335169527061702738093),(1531,14429634643),(1532,1008923428546789520),(1534,932325396946477086),(1535,123709890191390),(1536,66498742345067553988214924),(1537,1058466322848104590),(1538,1139544311555596466),(1539,128653062004760),(1540,7822248248550802792584),(1541,119856432111632),(1546,1121528814205984944),(1547,127243944051481690294075442),(1548,1139543211641512093),(1549,1049439879589732502),(1550,139104597278877),(1551,1139544862318485692),(1553,1134992876326084625),(1555,138548935262332),(1559,138548935098393),(1560,131951865561200),(1561,14832853149),(1563,8264992619920727711840),(1565,1089990971021230278),(1566,6789158507985086054534),(1567,9298244509314483322985),(1568,1116976278525452319),(1570,2842927),(1571,94908277600937028084154418),(1572,103915124400158),(1575,9150666051479267508390),(1577,968375086297063559),(1578,76472675504789025985822864),(1579,132503232192542),(1580,1085496718383489169),(1581,132506251026447),(1582,9298280542513911357661),(1583,136901614207006),(1585,129208119345182),(1586,9298280542513911357652),(1587,9298276039463033086162),(1590,129758144512172),(1591,123154966241305),(1592,1089970077414260859),(1593,133055940354144),(1594,132503232192566),(1595,1139539913106628796),(1597,941365025686413327),(1598,128657893843040),(1599,123159127916622),(1600,92369111351433),(1601,8301989711201145553064),(1602,828761847775830152),(1603,119857236893723),(1604,14764392465),(1605,1116991675178483832),(1608,10201342010),(1609,981864992377716859),(1610,76171477310752275358351477),(1611,124806650757288),(1612,930969599633477189230731780152),(1613,133605361377415),(1614,1058470171944542346),(1615,9298240006267967250602),(1616,9335110972018800550076),(1617,698140964632444958),(1619,133606165790750),(1620,127001244287006),(1621,16711999657),(1622,6641602569793717756041),(1623,1139544310817661106),(1624,131956026073200),(1626,8338838141910135947288),(1627,810742502202212376),(1630,927840490828922958),(1631,289708195400780188848757465094),(1633,9335174027362258354361),(1634,7505108103105771415552294902317106),(1635,1135043461982691513),(1636,981870484633411611),(1638,1035926881885814886),(1639,1085484072322023622),(1641,986401028873339019),(1642,132505379938449),(1644,1085487920612253835),(1645,968389380619190406),(1647,968367938397724810),(1648,8265069139324829949967),(1649,5111721883152100232445456947511441),(1651,136905372786872),(1655,109412398870107956040917039),(1658,222109000056931),(1659,76171477324297712480788658),(1660,123315045737123898500644930),(1661,123617129618052973334986786),(1662,886401642488316184145080803375),(1663,936862535571259531),(1664,1121529913986040021),(1666,1044962122311016615),(1667,8966131047950527881366),(1669,69823399119559065517736070),(1670,1085497267669303441),(1672,1085496716705767594),(1673,1085496717511073962),(1674,1058472920455184591),(1675,15101190289),(1676,15100780689),(1677,15101231249),(1678,109412288162616966606446639),(1684,16712097973),(1686,1121529914053157068),(1692,1139547611231649980),(1693,113643491687329515422146616),(1700,132505043869801),(1701,16711614569),(1707,986391683024502924),(1708,132506722099345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27a2269c4d306ed 0x200c3fd8ca703ae 0x3b45de4b0b8ffe 0x2c6667088049623) (w 0x189258ec43d1175 0x2042592c90f0e6a 0x17dc4094b279882 0x4a40a54b2d9006)) (q (w 0x22ae58e88aa8253 0x15742ac83931521 0x144c0fd851c9523 0x9a41508c7083f7) (w 0xbee17d89da963b 0x14e4313852d0a31 0x116c5748055067e 0xcfc4ed85390a32))) (q (q (w 0x17aa22dc6a7146a 0x16c419c853b163a 0x1a9c51a8301088e 0x107219cc45b13b6) (w 0x30cc2d3847906d6 0xf1419c85e7134a 0xc044ee89d8883b 0x212419c85a70b52)) (q (w 0x20e220ec41d09ee 0x100400a444785da 0xf3c2c5833308b7 0xf142f584470602) (w 0x10760bf8339083a 0x256420e80cb15a1 0x107619c89c30b4a 0x111e3e685f90f69)))) (q (q (q (w 0x91a1aac62f06a9 0x17e445f42479112 0x11e620e83c51866 0x1f64296c1610edd) (w 0xf1454e84791866 0x10741e289a5083a 0x12a45be81fa883b 0x11c629a847088f3)) (q (w 0x1e9a318c5a90c61 0x163a444c78f0bf2 0x10bc21280c50302 0xf545b1834b0802) (w 0x212400a84259236 0x212619c841d078a 0x2ba63ec85f90fe1 0x212458ec5a515e5))) (q (q (w 0x9a433d4b358672 0x2c0469c8b3508de 0xce619c841d1092 0xce4449860511b5) (w 0x2d8c6518400883b 0x2cd629f86269093 0x208259ec41b0602 0x33fc4d14b41805e)) (q (w 0xc3438283ed0256 0x2d261af83009687 0x2512367c12b0d9d 0x1fe42e688091686) (w 0xdf61be86ce9687 0x194c55a82250e09 0x21becb4306fa 0x20041be86cf934a))))) (q (q (q (q (w 0x2ad61cf87fa86fb 0x1fea5a1c5731265 0x18e43aa87650ec6 0x2d0c406837d023e) (w 0x204c5ff84370182 0x30641a87cf133e 0x151e4ea85470ff5 0x18d43bc87650cb6)) (q (w 0x26944018bff0eaa 0x1a4440788350f9e 0x204c40686390182 0x90435a4b43933e) (w 0x203c2a387788d6b 0x269440187550eca 0x18e45ff86350cb6 0x1a444cf8813101a))) (q (q (w 0x136428f875a8a8f 0x1fea348c56f0ada 0x2d0c62e88110d6a 0x200c3fc80c1101e) (w 0x1f3c4cf8813134a 0x151c3e740c1906a 0x25ec0bc4547906a 0x306060880102f3)) (q (w 0x18e455a45478a8e 0x151c060880d06fa 0x20d440188130f9e 0xdda060c9a5133e) (w 0x9ac081437d865a 0x2a5c3ec475b820e 0x43e6648885021e 0x1fb2400c1d70c41)))) (q (q (q (w 0x2e54180480f8462 0x342c4d148858a66 0x9b41e349a3928e 0x23be29d88ee878f) (w 0x2a5e60a8367162d 0xf3c2c586c10bd5 0xd144b6847f0b4e 0x2c74134846e88ff)) (q (w 0x2a6a55acd390cf6 0x38a58bc3cb19b6 0x1d0400040e388d6 0x1b965d786e488d7) (w 0x2e5a3a0cbd910e9 0x2c0455a4b1d87aa 0x2c0626d869a956b 0x166641585990c41))) (q (q (w 0x108a5a1c1cb0069 0x1ba42ae4b4b823a 0x1e8403a880c8dd3 0xc3e187895696af) (w 0x1ac103836b0299 0x25f64be888692af 0x2d6e3de85f70f99 0x207c3018a710e6d)) (q (w 0x52538cc930302 0x1d3428c4b61871a 0x3145554b6d8692 0x18ec35c4b6f8192) (w 0x2b7424d46b98c7e 0x1843a6805a96e7 0x1860448ab7067a 0x313a578caf10841)))))) (q (q (q (q (q (w 0x1fd25bfc4cf0392 0x1d5437e84910aa6 0x1f625c5c5c30be6 0x184c12b8651059e) (w 0x6dc3e887e50aa6 0x156c12b82808aa7 0x94c30742818c26 0xa04290852b0eee)) (q (w 0x139c67c84490aa6 0x1f943e985dd036e 0x11142c987db0fa2 0x1d543b287590e72) (w 0x170c31e87731432 0x33ec3eb42538be6 0x2dd4140852b088b 0x94c206848919f2))) (q (q (w 0x1d5439c87590eca 0x18f43ed87d10fca 0x94e2c985f30b86 0x1f943ec82cf0889) (w 0x1c8c3f742818fa2 0x1f8c3f782530916 0x1ddc12a860e84a7 0x18f42ef8c9909d2)) (q (w 0x14ac2c985f30b86 0x14a436586c70502 0x1dcc40c87f51432 0x18f43ed87d10fca) (w 0x17cc2c985c310e2 0x10343aa87590503 0x1fbc2e1863d0812 0x103612987e30be6)))) (q (q (q (w 0x10343aa8b8b0aed 0x170c31e87e304a6 0x94e3f785930be6 0xefc3f08ab90601) (w 0x1c342518451077a 0x14ac3bb865107c6 0x1f9440c87f504ae 0x1fa431e87db0fa2)) (q (w 0x17cc2c985c310e2 0x18f42f085dd036e 0x164c2f987d30b86 0xefc3aa8758877f) (w 0x1fbc2e182530c7a 0xa345dc43bf8be6 0xc842ef83e38aba 0xc86163863d09ce))) (q (q (w 0x128c26d83e31931 0xe2c5ba86490cee 0x18f43e887e50936 0xf943a3845104aa) (w 0xb1c29583210502 0x20643fa87390eb2 0x18f443883bf0eaa 0x1fbc2c985f30b86)) (q (w 0x106129804104a6 0x33d2129cb210a29 0x75c4b0894f00f6 0x1ec344819284ab) (w 0x88432481850cee 0x75c6778255043a 0x167c4c2858a80f7 0x95600084968327))))) (q (q (q (q (w 0x2cca140ca971a59 0x8ac190c17b192e 0x70667383c30382 0xa021dfcd05099d) (w 0x7062e587df0382 0x125c1e1c1671391 0x1a1428f811287c7 0x1d42d689610c46)) (q (w 0x1cd400d87a51916 0x86411a82310456 0xeec4e1846a8227 0x44c40843e586d6) (w 0x1f7c2548901093e 0x44e2e381c10b96 0x264441d88350785 0x204403a89610d0a))) (q (q (w 0xf8c0e085c71202 0x44c00d82350f4a 0x20442e587df0952 0x44e10c85c70382) (w 0x204411a83e30f49 0x319a1e1c5c70382 0x2206c3d51386 0x1f7c1e1840d12de)) (q (w 0x5408981c10b96 0x189c34987348227 0xf0e1c683010a7e 0x1036518859f0b11) (w 0x103417789711735 0x543468b8107b2 0x70408985cb0fbe 0x172c3ef80150786)))) (q (q (q (w 0xc021e1c5c70382 0x314573440d932e 0x1c22222c3d5085e 0xf544d484451936) (w 0x1f7c25485c7002a 0x1c1400a44458b96 0x1894063859e8893 0x27ac11385ab195e)) (q (w 0x27241fe84010606 0xf8c3d28cd50762 0x22e440880150716 0x1f7c25489010892) (w 0x111438d85c70b96 0x15ba235c1c10786 0x24840ad41138226 0xf0c222871b023a))) (q (q (w 0x12262e381c11022 0x199c54a8a4f13d1 0x132420380e10912 0x112445c846b0226) (w 0x12a4480849f002a 0x1c6c2e385cb0fbe 0x44e0e083c3088a 0x22e4592843d03b5)) (q (w 0x27245758cd5101e 0xf8c24b87a50036 0x12a4480849f1022 0x704222871b0b8e) (w 0x160c00a83cb077a 0xf0c2e587df0226 0x76e18689a28227 0x2e8c4b643c38002))))))) (q (q (q (q (q (q (w 0x27221f1c0010786 0xf8c4d28c330e52 0x171c0e088110226 0x44e2e587df002a) (w 0x7062e681611011 0x704222c49b11c1 0x173461987e70b9a 0x11fc25544498226)) (q (w 0xf5422484a516e2 0x25742e587df002a 0x2a942f544498226 0x10044b685a708d7) (w 0x3444238868288ff 0x169c2d483011072 0xccc2c6447188d6 0x8ac41c44898bd6))) (q (q (w 0x169c2d48301199a 0x12ac58d84f70912 0x11fc200817f08e2 0x25742e684490002) (w 0x542e587df0226 0x20240b3838e88e3 0x168462286a888ff 0x86403888090036)) (q (w 0x34441128839070a 0x251c36b874d0602 0xef41ec83cb12da 0x1124194800108e2) (w 0x54317862b086e 0x44c2e685cb0fbe 0x23840b388088893 0xe840308493071e)))) (q (q (q (w 0x11c622485cd0226 0xf2c2d3846b0801 0x11c4244c30108d7 0x25742e587df002a) (w 0x2bc0ef44718226 0x2be1d08d110676 0xe845b289ed0dad 0x173424480af0956)) (q (w 0x172c3ef801508e2 0x3332273c11312ba 0x13dc2b6822b0c62 0x15d4273833506c2) (w 0x12ac22483a105fe 0x11c42e68489015e 0x172c3ef801512ba 0x13dc20740af8226))) (q (q (w 0xcd46948ccc866b 0x17344ae85cb0fbe 0x2a7c3ce43358226 0x5840b382a30fce) (w 0x124c47088091106 0x1734089895d0892 0x18cc57c4335866a 0xe860b388e086c3)) (q (w 0x18cc66a838f06c2 0x542e587df015e 0x202408985cd066a 0x1b5a057c1130b9a) (w 0x2aac5b78365156e 0x129425583011286 0x2dc41ea8ae71936 0x1f7c00a83d51a02))))) (q (q (q (q (w 0x17344ae80af0b96 0x1f7c00a82550227 0x2a7c66643358b96 0x220c16382a313ae) (w 0x262c3ce87650506 0x10f440485a102ce 0x2ad447d832911c2 0xcd400a81130002)) (q (w 0x1f7c2d485910b9a 0x545e4895d0b96 0xd840e087e686c3 0x7062e6833511c2) (w 0x17ac1b0c2a31105 0x17344ae83350382 0xcd60578ad08383 0x25742e587df0b4a))) (q (q (w 0xcd619a895c871f 0x126c4ae83610bdd 0x63404343618b9a 0x2db418084fb0676) (w 0xdb428f8521060e 0xe3c47d81c1015e 0x172c3ef85a70b9a 0x21e19a895d06c2)) (q (w 0xc040ad80710ba1 0x100425280e10956 0x19bc4c585a1077a 0x1dd43b88765126a) (w 0x202408e80870c22 0xdb400a862f0c56 0x169c2c881c1015e 0xd8426c85cb0fbe)))) (q (q (q (w 0xca421e833512ba 0x17341c788fb0226 0x11fa043c5cd088a 0x21c09588e11296) (w 0x1f7c4ae83350b4e 0x21e2e681c10b96 0x3a089c30d0819 0x12920e0c2d905ba)) (q (w 0x101a186c3fd0992 0x161c2c584c9018e 0x2f4c1f985e68653 0x20464e4335892e) (w 0x6636d801886c3 0x1ed21b6c11d02b5 0x170c31a438f85a2 0x2c22206c0030d4e))) (q (q (w 0x11162c8840f87aa 0xa207c40f0005 0xb4440c4445888a 0x11c60bc84968893) (w 0x11fe1f983ed0b15 0x20620edc3a503b5 0x10dc23187a9071e 0x126c57c87cb092e)) (q (w 0x125a1c7c7cd0006 0xe3e238838f18ba 0x125a231c34f04a9 0xe3c23184a91412) (w 0x11c40ed849b15f2 0x122400141db9342 0x118e1208002871f 0x1092238c4370b41)))))) (q (q (q (q (q (w 0x301c51b844708a6 0x1226367849688a7 0x1532249c365076d 0x1f3431c82d1022a) (w 0x26944cf87a90f7a 0xc24b84931a32 0x1f1c3da87b30912 0x76c241849b03b6)) (q (w 0x1f3448c87a88907 0x26843de883508fe 0x125c36789a50256 0x1ed422986350cb6) (w 0x120c3e585c70c7a 0x76e0ed87c70f66 0x1f343de86b50f51 0x1ecc4d089a5106a))) (q (q (w 0xc24187cb0f6a 0x76e24d849703b6 0x24b2229cb9d0005 0x120e1d1899700d2) (w 0x832244c45f12e9 0x73c106449383ae 0x124c3e2834b00b6 0xd2e3d687b70f82)) (q (w 0x298424f8c170ee5 0x18ec24987c50696 0xef412084890f9a 0x10040018bf103e6) (w 0x17409280f115ce 0x1edc3d680050016 0x1ed43d887b30f82 0xf5c555434b8f56)))) (q (q (q (w 0x139e01387af0126 0x51c1bb82eb0cd1 0x100421a80bd064e 0x146c58f44e987ae) (w 0xef42c0849f144a 0x1ee404284e917c2 0x1ed412084e71806 0x111c00187b303e6)) (q (w 0x1792274c7ab0f62 0xef434f87cb17a2 0x1ed43d982410f9a 0x1f1a28dc00717c2) (w 0x1afc5bc828d09d6 0x10bc0708327028a 0x1ebc1eb8401086a 0x13a403380690a36))) (q (q (w 0x139c60187b9010a 0x28643c186e10696 0x8340e784470ee6 0x1ec43e080030482) (w 0x1eb43db81f30f6a 0x1eac3d987cd0c76 0x2144e580b6828b 0x1ec45cb83110f72)) (q (w 0x10a410d85808623 0x48c3d78311077a 0x1dcc50c81450216 0x1ecc00181f30482) (w 0x111c1a587ab0f6a 0x1a220a2c7cd0c76 0x21414580b7056a 0x297420387b901c2))))) (q (q (q (q (w 0x1f0c0ce84c70606 0x2c7448f849f0952 0xf543da87b3000e 0x1dec49c86350d4a) (w 0x1ebc61983da800f 0x1f3431d8447000e 0x295425484a4800f 0x1ec40a283d5000e)) (q (w 0x246a003c34b0f56 0x127c28683271866 0x8e412080031062 0x2bc3bd84931512) (w 0x8fc03d414583ae 0x26fc54482410476 0x1ee31a877b0926 0xf5461983db17c1))) (q (q (w 0x1f1a0f9c7b303e6 0x20c4001421b80f6 0x1f140a2821a847f 0x1f3422380070c76) (w 0x1ecc3e087b70f5a 0x7cc3d587b50f62 0x42c3c48002800f 0x142c19384311236)) (q (w 0x1f1a0a2c77b1512 0x18fc32087cb02fe 0x180c0eb81448437 0xc9c48287b8828b) (w 0x15f424f8a2506c2 0x1e0c3b986e11432 0xc1208bf10f62 0x1f1429987c7084a)))) (q (q (q (w 0x147c2c8821b028a 0x117c17086270c4a 0x5bc1a581f3000e 0x1ec43da87ab12f2) (w 0xbba003c7b30f7e 0x1ddc2eb4145854e 0x177c247848b0812 0x1d6437e85930e46)) (q (w 0x7ce31d87550eca 0x86e31d821b0f99 0x21ba039c0730005 0x1efa188c8770c82) (w 0x59c474421b8436 0x9d21a5c8110f4a 0x190446743618536 0x19044fa43db91ae))) (q (q (w 0x6c33c817f1182 0x109633d80028813 0x52214c6410d71 0x12140bcc49702f2) (w 0x5fc4998573095e 0x10d647e842911c6 0x2d4c21489a111c5 0x111e21a85250c6e)) (q (w 0x111c31c89a11205 0x11da223c42911c6 0x2b8424b8aa70e02 0x268453b82a3037e) (w 0x2d4a23bc44703ae 0x75c20488870c76 0x5743ec4409888e 0x223c24b814f09cf)))))))) (q (q (q (q (q (q (q (w 0x1ed43fd8b530c72 0x111c0eb840908ee 0x1fec23484e689d3 0x102423b87b5092e) (w 0x1026274844703ae 0x1e82223c9c11175 0x20a223bc7a70c72 0x2032273ca690c76)) (q (w 0x23ea274c8130c72 0x1f2a28dc8e10c76 0x1e62292c7cd0c6e 0x238a294c7a70c76) (w 0x249c34d44298852 0x18ec43e452b929e 0x2b8c295455390de 0xa6c13385ea8aeb))) (q (q (w 0x8ac1188b0309ce 0x394082821a8aef 0x3840bf89e513be 0x1834130857704ca) (w 0x8c4115857702fe 0x17463158ac28b1b 0x12bc08282490055 0x158426784d502de)) (q (w 0x99413382610c46 0x17440ce89ff032a 0x18342c689e50472 0x15dc118822b02fe) (w 0xae10c82350812 0x188c2b083e5007d 0x6744ff802b10ba 0x99c2c685d1032a)))) (q (q (q (w 0x15dc0bf89e50c1a 0x8c410c82390812 0xeec24d402b8456 0x8c441982670c46) (w 0x253a01fc02b0456 0x26d42428ccd1456 0xa341308c75192e 0x86411c84090c56)) (q (w 0x21ea132c22b0462 0x29421f2c87d0c6e 0x2644162811d154e 0x29dc03a82130d0a) (w 0x102431488a514ae 0x138c01f82650bd6 0x8c411a822b0056 0x116a015c2190472))) (q (q (w 0x92c01fc0c7019e 0x1f32132c8cb019f 0x13a40ae8c310c72 0x346c13244e39532) (w 0x6bc05c82ed037e 0x8bc62742658056 0x57c0ca86c51466 0x1ac44d58211129e)) (q (w 0xf45408a21058a 0x16144f08a83072e 0xf34133824d1362 0x86401582650146) (w 0xae11c84090c52 0x15b2132c26105dd 0x158629f83cd97de 0xae0158265019d))))) (q (q (q (q (w 0x2c4a067c62b1459 0xbbc1c381c70546 0x1be423b83a70156 0x6bc274808500ea) (w 0x25ec223426580e2 0x99662d8264874f 0x9765f1825d0931 0xae015803f0b3d)) (q (w 0x8cc3d1820309cd 0x1d43878529046a 0xfe5818987010a 0x8ce443863f1125) (w 0x15de443863b1129 0x13c4242866b095d 0x196c26082c48b0b 0x18ac31489bf0d4a))) (q (q (w 0x2ea450f85088983 0x90426087190e5a 0x18a400184a10aee 0x261c21484090c56) (w 0x16522c6c553033a 0x1c3c1bb80151062 0x14a41c5896d00ea 0x16a427380bb0162)) (q (w 0xac2c48a9b1676 0x12e425589871606 0x2ec03a85288b2b 0x16a44df84e7042e) (w 0x162454d8b3b0dc6 0x2c0c01584090b2a 0x12ac2a9819d130e 0x1f8a2c6c58d0972)))) (q (q (q (w 0xa2e8c7f10c76 0xd842c885a90c8e 0x57c2e8816f01ae 0x8ac29484e70aee) (w 0x163410c8231046a 0x2c0c214802b0812 0x12ba1b0c9870aa6 0x12142c286e50502)) (q (w 0xb7459d84e68b0b 0x161428d836112f2 0x17422c6c9871606 0x179616c85e182ba) (w 0x86c2f285030b19 0x261c2c2851b06c2 0x57c2e845039606 0x8d4273852905b2))) (q (q (w 0x17aa2c6c1fd0462 0xd8428182a304e2 0x140e58185850a36 0x198c00184d91751) (w 0x1c4c2c6862b0b2a 0x85c34586e10d0e 0x6741b08503007e 0x2c0c4c385850a36)) (q (w 0xfe20485530852 0x9040018cf70b11 0x85c3428991057e 0x29dc452819d00ea) (w 0x102431483e514ae 0x12e425582c70056 0x6fc2b9893a86c3 0xfc17483611266)))))) (q (q (q (q (q (w 0x23ec31b88f886c3 0x161613886d88a07 0xb742b884f71999 0xdf43f3851f0716) (w 0x22c403c84430242 0x1b7c544858512f6 0x90446982bf0d62 0x222c43988f3154e)) (q (w 0x12bc24288fb0f3a 0x102431489330ae6 0x13de01f8361058e 0x1fbc2b8c15f1149) (w 0x29422c2c9b505b2 0x1fbc57c84431312 0x161410182dd0ada 0x29dc52b8409088e))) (q (q (w 0xd84281803f175e 0x25ec27b86371202 0x15c43f84443807e 0xb6416e89b48ae3) (w 0x140c5d784430ae2 0xd861b084f714ae 0xec424c88d91a19 0x308a1b0c03f06c2)) (q (w 0x110e452883b0c6e 0xd3c61386371471 0x1a3c18184d7095e 0xe2c1d28af9088e) (w 0x1b7c5c4803f114a 0x126c22186b10d66 0x295c0ca8503007e 0x125a221c03f0e02)))) (q (q (q (w 0xc1a7801507c6 0x140c22180cf0482 0xbbc14682650812 0xe9453b83e506c2) (w 0xfc24d83b115f2 0x33c5cd8462869f 0xd3c25c819d0956 0xac20483e514ee)) (q (w 0xbbc146803f04ca 0x53c12240cf86c2 0xa8c24d84970762 0xfc1b082ef019e) (w 0x53c03a8158819f 0x33c10c84971012 0x15cc257848511f6 0xe120acc03f1266))) (q (q (w 0x5642394265874a 0x24cc2b984af090a 0xd3e0678235007e 0x33c1a7819d0145) (w 0xc0c56b8868869f 0x131c4368327065a 0x21cc3a08aa70a1a 0x24cc315862910ea)) (q (w 0xa6c0df867c86c3 0x2e0c30484fe87cb 0x136428f83e51052 0x18a4250852b0a12) (w 0x8443428a951266 0xf940ac879c87cb 0x2a543898361086a 0xd3c10886850d0e))))) (q (q (q (q (w 0x24cc2b984af090a 0x86411582310a9e 0x10240678235007e 0x240c31b890082b3) (w 0xd3e2c780028423 0x20d45288a7f08f9 0x275424b8437134a 0x86403c82130d0a)) (q (w 0x33c11a8a570812 0xfc0ac8a770422 0xfe01f8159074e 0x16dc31240cf9342) (w 0x14fc306830105b6 0x18320acc17f0a82 0x189c2b68a8d03fa 0x203c0ac81fd82fe))) (q (q (w 0x142425080028423 0x7f4306851f089a 0x5fc31482310456 0x13140fc8a1c83fb) (w 0x15bc2b684d90a3e 0x1a1c54a871303fa 0x27fc0ce82170d0a 0x102431586290422)) (q (w 0xfc0bf89e50852 0x18320fcc0cf0c16 0x1aac58781fd951a 0x1a6c28484d90a3e) (w 0x1c4c5b080030942 0x85c3428687152a 0x18a425589ff033a 0x1d44f284290812)))) (q (q (q (w 0xfc0bf89df1372 0x1a4c0fe4361819e 0x36462a41fd82fe 0xe9e399816f05c2) (w 0x157c1f2c8170029 0xd8425786ab03fa 0x26e403a81f912da 0x182c01f817f13be)) (q (w 0x2c1c1d34361819e 0x7e44b683610b56 0x5fc4ef89b900ea 0xd86067860b007e) (w 0x27fa0fec15903f9 0xc2c885c90422 0x2794214844d0c4a 0x1e8c119851f0752))) (q (q (w 0x5fc067860b046a 0x8461b0803f05b6 0x72c0fc80710155 0xea42a082110c1a) (w 0xd8411a8d590f46 0x33c305803f02fe 0x2ea432282be83f3 0x84631586290482)) (q (w 0x18321b0c96f0029 0x1a6a1d3c2df05b6 0x1d438c89b91a92 0x9040ce89070982) (w 0xd5c65f443593ca 0x15f42c084b3063e 0x1a6c26385090a1a 0x3a438c872d0e9e))))))) (q (q (q (q (q (q (w 0x67425084350982 0x18a4120836113fe 0x182c0bf89e50c56 0x10242b984af0466) (w 0xfc0bf89df0852 0x1dc306431f819e 0x162c29f8ac880ef 0x25b403b43578c46)) (q (w 0xd5c30c83f30b5a 0xac1d3831f0006 0xfc0bf80cf0c16 0x18641ab407783f2) (w 0x15b218fc69311b2 0x11fc2c4896d0c32 0xc7e118831f0956 0x67416382110465))) (q (q (w 0x15b426c89ff17de 0x5fc4f28b0f0d26 0x13cc1f242118462 0x26e403a89de86af) (w 0x85c34d84d91ab2 0x1cb439389bf0e26 0x27fc0ce84a10a12 0x10a4314851f06ae)) (q (w 0x12bc001817f13ca 0x182c0fc8077063e 0x1024015803f019e 0x1dc18f80030422) (w 0x33c214860b03f2 0x1de01f802b0812 0x1ab2067c2310799 0x42c00a83271562)))) (q (q (q (w 0x1b84161837706fa 0x85c342868b1322 0xe2c66a89b900f2 0x2a6c4f2819d0c52) (w 0x8cc2b682110006 0x12ac4ff80cf058e 0x5fc01584090d26 0x8c42148077007e)) (q (w 0x7e604289de819f 0xcb435688310029 0x18a40fc8a1d0423 0x10a403b802b0812) (w 0x27940ce80cf0a3e 0x12e4255803f02fe 0x18a4269850a863f 0x1ab44e9830086af))) (q (q (w 0x10240fc8357065a 0x147c21480770056 0x1fb41c580cf0a7e 0xfc0bf831f13fe) (w 0x13441bc431f8462 0x1fb41c581f90552 0x142425089ff09e6 0xafc35886df1512)) (q (w 0x18a416382330482 0xaa6118817f13ca 0xfbc07280990865 0x1894337821b13be) (w 0x2fe422b86e313ae 0xdcc1818afd06f2 0xd86118817f13ca 0x128410b87250a11))))) (q (q (q (q (w 0x1ab21f2c629033a 0xd5c193832d06c2 0x1fb4266838b02fe 0x7e41f289ff09e6) (w 0xc7c00184af0552 0x102411880cf0a3e 0x5fc4f2842900ee 0x270c0ac40cf807e)) (q (w 0x1ab40bf83a717de 0x10241c58357065a 0x33c0bf842900ee 0x84400142a9807e) (w 0x27fc0ce83e5143a 0xac20486290956 0x5fc4f2842900ee 0xc0c26b4211807e))) (q (q (w 0x1cac0ca86e106f6 0x18a4196850b143a 0x270c35581fc863f 0x15cc257831f0d5a) (w 0x5fc21480770812 0x7f610880cf007e 0xc04306822b0ac1 0x5fc1d38a9b180a)) (q (w 0x56423f83008423 0x84c10c856d0ac2 0x127c284872d137e 0xaa40fe80030422) (w 0x10a401584090c52 0xfc0bf80cf074e 0x1f8c08a823282b3 0x189c21b841b08fa)))) (q (q (q (w 0x5fc23a84810d5a 0x1204356832d08f6 0x11d411a89b90852 0x5fc1d3822b0c1a) (w 0x1a2c370868513aa 0x147c20482190426 0x33c03b81f902b2 0x147c1e6803f02fe)) (q (w 0x33c1d381f902b2 0x268403b803f02fe 0x8d4686403f807e 0x223c320888680ef) (w 0x1fac32087e2819f 0x7e60d982be82b3 0x7f632f864114d1 0x2d5a108c2db10f1))) (q (q (w 0x214c03a87990c82 0x8a411781fc8553 0xa342c88574863f 0xbcc2a8871f09fe) (w 0x12cc54a850d0a12 0x253c250852b0d0a 0x23d21abc5cf0c52 0x5621b0c8e10c82)) (q (w 0x26ec08683db08be 0x26440fe82c50ce2 0x84c1df868509ea 0xc7c1ab82a906c2) (w 0x84420486290432 0xc12084af10a6 0x189a154c03f019e 0xf6c22f8489040a)))))) (q (q (q (q (q (w 0xb1433881590216 0x2f5c34e899102ba 0xa8c0fe821b01ca 0xaa4177828d0542) (w 0x102431480030482 0xfc42980cf0422 0x25dc15c8d388423 0x8464d0802b0422)) (q (w 0x267c10884970851 0xc42108c2110852 0x844154c03f1342 0x169406f846e8423) (w 0x331434d40df939a 0x28645be83610942 0xafc35886af1272 0x37c00184af0482))) (q (q (w 0x10a406781fd0542 0xac204862b0c52 0xb6c16f82c7007e 0xae4d082a90422) (w 0x278206fc5ad0e79 0xae01f802b1342 0x2492108c03d1501 0x346427142a982c6)) (q (w 0xac01f80b90573 0xa8c0df8d1a858b 0xac05c81af058a 0xa8c21d42c5807e) (w 0xb1423b82a9063f 0xac0d780b909d2 0x58c23b402b807e 0x268449282b909d2)))) (q (q (q (w 0x126c4858334807f 0x53c2b98c5d095a 0x5fc4998aa7092e 0xb0201fc02b007e) (w 0x295a0a7c2c9047a 0x229424d83b102c6 0x8f601f81af0a4a 0x1894234815d1501)) (q (w 0xac177826d183e 0xc241cb42a985b6 0xb1631e87c68573 0xae415487cb0612) (w 0xaa616d803f0056 0x6442308c830935 0xaa624b823d0552 0xde2184c4a918d9))) (q (q (w 0x8ac0a2425984b2 0x26840d782a9136a 0xb741224145807e 0x26d429b8077028a) (w 0xac15489a1035e 0x58c15c4145807e 0xaa6015803f047a 0x97215cc2c50f95)) (q (w 0xaa4519825d8baa 0x51411e8a7d0572 0x28ca154c03f0056 0xb8454082b902d2) (w 0x8f453e803f0552 0x8f412e802b028a 0x8440ae839682d3 0x23da108c03f047a))))) (q (q (q (q (w 0xae212ec3ab110a 0x8f40b4825d0422 0xfe015803f028a 0x30f20a2c9a1035d) (w 0x2b845e986bd07ea 0x26d414c8701002a 0xfc553869300ee 0x5a624b89a1028a)) (q (w 0x13240d7c3fd0029 0x1e414b83270a26 0x20d422383ed14fe 0x15a41c583a515f2) (w 0x10dc0b4822b0ada 0x18a45538a51092e 0x29dc015807714ae 0x30f203bc9a1028a))) (q (q (w 0xa640828109003e 0xa7c5da4169936a 0x158c1fa8169031e 0x125c24d83010762) (w 0x1dc29b85350e02 0x514015803f1342 0x1dc0bc814480ef 0x146201fc03f063e)) (q (w 0xbbc0e286831692 0x2e42d986190c3a 0x17ac1f9802b007e 0x139c69484ac80ef) (w 0x14d41af89dd0a26 0x5fc15d8ce70602 0xac01f83f300ee 0x12b463640778bd6)))) (q (q (q (w 0x12b20a2c1911a52 0x28345bb835d0dde 0x8ac2b682ef03ee 0x17ac01f814509ce) (w 0x339c15d802b02fe 0x5e6461830082d3 0x5a429b853509ce 0xac01f817f0576)) (q (w 0x7f40e282ee82d3 0x2e4015853b0c36 0x25240fe4211807e 0x84431382df05c2) (w 0x5a405c85b30b62 0xfc5f685eb00ee 0x17844c341698546 0xfc0b4821b02fe))) (q (q (w 0x14a41d4860a8423 0x8f601f8075010a 0x73c49c83d116ed 0x18ac14589070d42) (w 0x4a212ec19d0056 0x162c1e983f1079e 0x904001847f0b4e 0x136411e825d0472)) (q (w 0x15a416e83010a36 0x14dc1088c150ada 0xac0bc84e70456 0x261c07285770576) (w 0x5a410d817f0aa6 0x2ec6374179807e 0xaec25c814509ce 0x5a410d817f130e))))))))) (q (q (q (q (q (q (q (q (w 0x5e429a82ff007e 0xb5463240bb8056 0xbfc05d851b0423 0xfc015817f02f2) (w 0xa3424f8a408177 0x179c2f7802d0b22 0x5e6655862b0c52 0x31da11ec2e91985)) (q (w 0xcdc0fe82df00ee 0x5e46558539047a 0x32c00180cf0482 0x214c07280b90056) (w 0x2ec18881690436 0x24ac0fe4077807e 0x1dc18085b11186 0x2ec05c802b1956))) (q (q (w 0xa6c0fe4077807e 0xac49585eb15e6 0x6ba065c03f0172 0x2d44001857f077a) (w 0x130c262849f0606 0x1a8434e8939147e 0x39431586290516 0x6740b4821b10a6)) (q (w 0x1644188807706c2 0xfc05d80b90196 0x20541ed417989b2 0xc9c477843708be) (w 0x5740fd81fd02b2 0x1a8c2f78b890542 0x12b4120828b02f2 0x32c2d985a50006)))) (q (q (q (w 0x39403b8361033a 0xc4405c80cf10a6 0x86c015862b0176 0x5ba03bc03f02d2) (w 0x2141b640b989d6 0x2cf433f80188177 0xe9c3138c1f07e6 0x2c0c4f0853314fa)) (q (w 0x32e015803f00ee 0x14cc00c822b18d9 0xfc03b8b0313c2 0x27840158a670056) (w 0x33e01f80771606 0xfc3f1863f0fdd 0x2cc4210415980ee 0x270c35681150586))) (q (q (w 0xb1c1198629086e 0x1c5c5c487190cb6 0x1bac58784d90986 0x6744f0802b0a66) (w 0x33c24f862b13ca 0xb840ac80cb13fe 0x45601f80771606 0x5b403c84150a31)) (q (w 0x33544b689b90c16 0x26fc08a8a6d0b56 0x2c3c26c84c30e32 0x14cc31586eb121a) (w 0x6744f0802b1606 0xfc03b89e513fe 0x32c06784ad093e 0x6423a865c822b))))) (q (q (q (q (w 0x32c06784ad022a 0x1dc4f08b030a66 0xae00d802b007e 0x240446d87511121) (w 0x19d4001403f8056 0x345c227825480ef 0xd4c3b285788197 0xac2fc87551056)) (q (w 0x4561968af0819f 0xdf42908be70db9 0x4b20acc02b0bee 0x2fc103814d03ba) (w 0x5b601586e882d3 0x9a40a8836900d9 0x3204082406d84d6 0x5e60c78c8501ae))) (q (q (w 0x5d40bb81730a91 0x4642d78b0482e7 0xd1c6198b4c82eb 0x67e0cf882482ef) (w 0x172c120820f11cd 0x2da20d7c02b0f12 0x273c00141fb8452 0x32ac6948cbc83fb)) (q (w 0x86e0fd82e3136e 0x21469488470145 0x8bc5c642338436 0x86c042823316d2) (w 0x172c051421b83f6 0x204a10dc21b0006 0x8ce3e789a105a2 0x204c24f8c6d023d)))) (q (q (q (w 0x17a42c885b30afa 0x1ba42ad84d90a3e 0x1dcc50c880d09da 0x1ee211ec02b0672) (w 0x95607080e50a62 0x1c843248183057d 0xd6c0d8819d041e 0x6bc5eb828b0faa)) (q (w 0x22bc41188b504aa 0x8f4042807f112e 0x173c1288d191632 0x1ce415682410536) (w 0x1dcc32a88cd1192 0xac19c86350cb6 0x311c19b88ba8307 0xab446682410672))) (q (q (w 0x8cc11e8b188363 0x1ce415682411056 0x6c404288cd1192 0xa6c19c86350cb6) (w 0x29aa119c02b0306 0x16cc58c862309da 0xac40689a105b6 0x113c1c98b18847b)) (q (w 0x2abc0c281b702da 0xb4415f820f03a2 0x444326823d1026 0x1fcc3e78233190e) (w 0x21440688070ffa 0x60c0d8807d0106 0x18d439c86550cb6 0xce446482410ee6)))))) (q (q (q (q (q (w 0xab414d8251119a 0x7ec10c82350056 0x1f65b480030436 0xa041cbe51021) (w 0x924001411187aa 0x6c62d480028307 0xa0dbc5ad0005 0x161c00141fb8b12)) (q (w 0x8ce2c58002841f 0x16e211ec4a90005 0x15cc2de42498ae6 0x9762b984ae84ab) (w 0xf82134c5830005 0x16ac00142978ae6 0xab601585dc8553 0xa15cc02b0bbd))) (q (q (w 0xf6400142c58796 0xb8e015855a85ab 0x185a188c02b0aad 0xac2ac431f8056) (w 0xcd60158612865b 0x185219bc02b0921 0x15cc12743578056 0x9362b9824c849f)) (q (w 0x15721b0c5a70005 0xac33643978056 0xe9e2b9875e874b 0x12b21d5cab10005) (w 0x2e0400143b18ae6 0xf2e01586be877f 0xa1e7c7670005 0x15cc61d41198232)))) (q (q (q (w 0xe361c6800287a3 0x1d521e9c92f0005 0xac3b643d58056 0x246048800287b3) (w 0x1dca1edc02b0c69 0xac3bc43e18056 0xfbe015878287cb 0x105a204c02b0ef5)) (q (w 0xc2c00144158056 0x105e48880028617 0xa1efc57307bd 0x15cc5c24421923e) (w 0x10ce2b984388853 0x1e4a21ac573094d 0xac22844398056 0x110e5c880028877))) (q (q (w 0x3252223c57317e9 0x1a3400144518ae6 0x118e381800288c3 0xa239c02b1055) (w 0xa23bc02b107e 0xac3a4447b95ce 0x9ee015827a88fb 0x9de01582770005)) (q (w 0xa106c02b0419 0xac42044818ec2 0xaf601582bc890b 0x1532244c02b0c41) (w 0x15cc5d644918056 0x12a62b985ba894f 0x22ca256cb050005 0x15cc4ed44af8056))))) (q (q (q (q (w 0x12e601588bc8967 0x31ca260c02b0ec5 0x32bc00144cd8ae6 0x134e683800289a3) (w 0x178a271c5731379 0x400144e78ae6 0x13a601586888003 0xa252c4a50005)) (q (w 0xac1a944eb9236 0xc015839e86a7 0x74e01581d2873f 0xa27bc02b0d51) (w 0x15cc2df44ff9a52 0x142e01587888a07 0xa286cba50005 0xac21545138cd6))) (q (q (w 0x146e01588c88857 0x1c4205bc02b016d 0x24f2292c0030056 0x15cc51a45298056) (w 0x14c601589728a57 0x250229dc02b0e8d 0x2c2c001453f8ae6 0x11be23780028a93)) (q (w 0xa23cc4790005 0x18c4001444d889a 0x153e01586908a9b 0x2bea0dac02b0369) (w 0xac56245518056 0x155e0158ab28aa7 0x151a17dc57305f5 0xac54845478ae6)))) (q (q (q (w 0xf8e1f180028ab3 0xa071c0e30005 0xac40043c38786 0x157601585988ab7) (w 0xa194c3290005 0x11ac00141938326 0x157e58b800288d7 0xa0d0c1a10005)) (q (w 0xc3400142818502 0x15cc015840c861b 0x11fe23f8002881b 0x124a2b0c6cf0005) (w 0xac03d44938056 0x1ee23a80028057 0xa06fc0df0005 0x32c00143098612))) (q (q (w 0xa7614e80028197 0x1f2001c1750005 0x147c18f407d8ae6 0x259c1ff840882eb) (w 0x2bd21ffc30311aa 0x11d6404880b13f2 0x158e05f812d0299 0x15c62e184db1751)) (q (w 0x2234445869b10c9 0x15d612083ca8ae7 0x289a2bbc2410369 0xc120ccc2e10332) (w 0x10545c489830416 0xc1622584488417 0xa8c051c0a305dd 0xc1a20ac1650f66))))))) (q (q (q (q (q (q (w 0x286c11681590a32 0x21a438a881b10da 0x252c1ae8c7b0046 0x294180838b06ce) (w 0x4dc09f80d9015a 0x32ac13c8591017a 0x17bc57981070212 0xb6449f887d0066)) (q (w 0x5843eb8a9f05c2 0xa8c17782c70ff2 0x2443a98626817b 0xfdc12a415985c2) (w 0x28c31282990332 0x1e341708159082a 0x5940b387d70f66 0x1fe424b886f02c2))) (q (q (w 0x9e60b287f882b3 0x584183c9a110dd 0x106c3eb43f78ff2 0x564435441587ee) (w 0x16d407f8067015a 0x28c14c8199144e 0x1f5a0acc41505c2 0xc1a0acc15907ee)) (q (w 0x5643d987d702d6 0x59401e886e82d7 0x5643d9816b0ff2 0x1e3420a8c88807b) (w 0x584508403d807a 0x1f5a0acc7d70ff2 0xb1c45b416b90c2 0xf443e80a3037e)))) (q (q (q (w 0x21ec22488648333 0x126c5f181990546 0x10dc01e887d0196 0x57c3c68159002a) (w 0x1f5c0b5815d0f66 0x35c2da41598ff2 0x564055816b8212 0x56409f82ee8333)) (q (w 0x292050c0a10212 0x5640cc80a102d6 0x5ae01181068143 0x11dc43a848112b9) (w 0x10f408e840b1032 0x144029843110da 0x167c43d816b1036 0xb1c0a1813710ca))) (q (q (w 0x21dc3fc82ef017a 0x34c4a58cd510d2 0x27401e887d01b2 0x56468c886f0142) (w 0x314011881a813b 0x27408440bd809e 0x1742da80ac813b 0x35c04e80231036)) (q (w 0x2840ac810901a6 0x19c513409d820e 0x562050c09d02b2 0x2f40a3416b9a32) (w 0xa7c2da893f014a 0x27407d81590532 0x9c00a40bd8142 0x2843ad85b5014a))))) (q (q (q (q (w 0x255c1804199817a 0x66440d8051009e 0x289c2da893f014a 0x1d6c06c80d3053e) (w 0x27405080bd0206 0x1444ab409d82b2 0x36406983011036 0x56449f8159028e)) (q (w 0x284022884e8143 0x33422d404582b2 0x114027881b018a 0x25c04d8033005e) (w 0x24fc0ac4045813a 0x28a04dc09d0066 0x28604e809b01fa 0x28421a840110d5))) (q (q (w 0x2f604d8159028e 0xc041f986c10465 0x289c11480a906ca 0x5640a383dd020a) (w 0xc044a58b44819b 0x2f406680010342 0x564619809b008a 0x289c08240458142)) (q (w 0x2840ac804500ce 0x3fc2da82ee808b 0xbba050c15901ae 0x544033809f144e) (w 0x27404d80a1008a 0x215a022c85702b2 0x9e4437409b82d6 0x11602287b30136)))) (q (q (q (w 0x204dc33f09d5 0x27ea04ec95b09ce 0xb7c313409f815e 0xf32050c5411386) (w 0x2af205ec5410456 0x41f182a912da 0x150422386270c46 0x286050801505be)) (q (w 0x1d415e40cd82fe 0x5ae1e8801482b3 0x41414c829f001d 0x6fe11a884a8333) (w 0xc0406a88d10331 0x1ccc0df89790333 0x9e620d817f0142 0x9e4402819914a5))) (q (q (w 0x1ccc0bf80a1037e 0xbc08441998836 0xa7c006427993e2 0xb6c65642a98532) (w 0x1b3415482ef0212 0x294c18083f504f2 0x6fc11a8199100a 0x9e60bf80a10e66)) (q (w 0x34183c1cb0211 0x187c4f382db0ad2 0x1c1a1e6c2a905de 0x1ba1f1c99b02c2) (w 0xbc18085fb0046 0x9e44bc83cd07c6 0x5fc11a81bf0142 0x420ccc1990e66)))))) (q (q (q (q (q (w 0x662008c99b02ce 0x106c4bc41998836 0x6bc05b41bf83b6 0x221c08e801b04f3) (w 0x11a422f88cf099a 0x267c4bc43cd8b96 0x3940b283cc87ef 0x540df83f7007a)) (q (w 0x106c5548547037f 0x267c39941bf837e 0x1f840b088ce879b 0x9e62e5827887ef) (w 0x19240cb82210429 0x9e4110c157093a 0x26fc16682c903aa 0x21541ed84910a16))) (q (q (w 0x23942668887021a 0x58441788df113a 0x84a164c03d0b96 0xabc12b82d703da) (w 0x128c25b857c83db 0x7b415f827b03a2 0x66c326870b0d76 0x46c0aa8117033a)) (q (w 0x90413c83cb0516 0xf6c32d86a5137e 0x17fc2e583e11432 0x2abc56f857c822f) (w 0x884385825704b6 0x142c0e881d50c9a 0x39c0a981b50922 0x1a9450c811701d2)))) (q (q (q (w 0x172c1ed83e1137e 0x6c08bc2410bfe 0x1f943ed87d90fd6 0xf430382c90fa2) (w 0xcc22b8c088237 0x12fc5c68803053e 0x1fec16382df05b6 0x7b64e18802836b)) (q (w 0xf6c32d87fb097e 0x3840cd828a84af 0xf0400a84010c9a 0x1a941208353077a) (w 0x142c0ea85cb07b6 0x20445ed818503da 0x95c16681310566 0x1ff4403843704a2))) (q (q (w 0xf6c35287cf0fe6 0x1fec120801b09c6 0xf42e581990236 0x2022098c1bf133e) (w 0x6540ce825d16fe 0xa341518aaf0952 0x4c45c6822905de 0x1a9432d81b513ae)) (q (w 0x1fec120801b07b6 0xf42e5811b09c6 0xf340df899f0332 0x8fc063847a807b) (w 0x25bc34c40c78842 0x61650c83e08263 0xa2c0ccc6a507b5 0xc60188100836b))))) (q (q (q (q (w 0x7b63ae84d90571 0xf9212bc7650749 0xabe3c5825b938a 0x56215fc6df0811) (w 0x2644d941598446 0x333a04cc07101c2 0x252c1c142c9929a 0x15c0a442cd8112)) (q (w 0x1a6c3cf42d7809a 0xc021c1c78d0f3a 0xb141fd894b07d6 0x60437a43a5802a) (w 0x136c0e943c182fa 0x1d4c28c41d3833a 0xf041a480510702 0xfec07780c9058a))) (q (q (w 0x443664381802a 0xe041c483490783 0x541fd80c901de 0xe061d2816f074a) (w 0xe96505810f083d 0xd241c4804f1741 0x5bc07787330782 0xf441f683f10192)) (q (w 0xf3600a83fb0702 0x189417582e100dd 0x3c400f80231256 0x1b3460e83e2803f) (w 0x1bc200fc01f01de 0xc9c1c3881f00e2 0x6041ac851d0752 0x266c4168999087a)))) (q (q (q (w 0x3840778cdf0d9a 0xf441f683cd003e 0x541c0853f07f6 0x474248406f8192) (w 0xf8c56c881287c7 0x4a21f1c3270b96 0xc5c52983e3058e 0x8c1c483f11922)) (q (w 0xf3400f806f01e2 0x114064853f07da 0x541c083fb07a2 0x263c211401f877a) (w 0x221c163811d151e 0x201446789790252 0x8c1c48327003e 0xef4022806f01e2))) (q (q (w 0xfb41f8852b0192 0x541fd838107a2 0x541fd83cd16ce 0x2bbc5508a5c803f) (w 0x5f40c0851c80df 0x29741a2802300de 0x541fd80c9003e 0x12845218580803f)) (q (w 0x8c39b881b0dae 0x1a6417e80c9077a 0xe06077816e80df 0xf8450c806f0711) (w 0xbf43408a4d0d32 0xfec00f811104ba 0x1364514406f802a 0x5b4250819d1022)))))))) (q (q (q (q (q (q (w 0x24dc3dd880914c6 0x202c3c28805101a 0x1e921e6c2fd0ff2 0x15c426c843b0ed2) (w 0x5643cf83830942 0x67417e83e10e26 0x1e840b388e48707 0x6744d6838287c7)) (q (w 0xe0e17e83db0d4a 0x1121d0c3a10f39 0xf341f183a10706 0x29bc09883d50e72) (w 0x1bc00282cd0036 0xfec1de80e1199e 0x44412e82fd0792 0xf2452c801f002a))) (q (q (w 0x8c17c406f802a 0x1bc1fd80c90d9a 0xe22098c01f002a 0xb1409883fb129a) (w 0x1eec15e4131802a 0xbe60388bfd0036 0xe0e14685ed1021 0x16041e6c2410ff5)) (q (w 0xef417c813113f2 0x17341f08a190192 0x1bc4ac87f91012 0x17641c14131803e) (w 0x67434d828909b2 0x14fc4fc843b0036 0xf6c352880b077a 0x25642e683e10e26)))) (q (q (q (w 0x25b44a386cc85f3 0x4c417c82c50592 0xfec06480e11012 0x1fe4037801f002a) (w 0xbe64a281128263 0x1022089c2c50225 0x6ec4d585ed108e 0x6540d384cb042a)) (q (w 0xf3c48a43838036 0x5b41b38365108e 0xe0c26a84d90602 0x6c53787bb04d2) (w 0xbe4002811300e2 0xb144b6894b101a 0x202c3fc806f12b2 0xfec4d1838b003e))) (q (q (w 0x29ba089c0150262 0x44c12e8a4d0052 0x44e00f80150262 0x9740148a6f0355) (w 0xe22098c015003e 0x6ae0a482d7008e 0x56c20f81af1731 0x1140d5810f07ee)) (q (w 0x6ac0278ae48357 0x6c1f786591712 0x44c4ac83bd01c2 0xfec1e883ed07e2) (w 0x4c4526869900de 0x6ae00f825d002a 0x12841f08241182d 0x2dac39b86d7103e))))) (q (q (q (q (w 0x1a644ac83bd008a 0xd4412e8131149a 0x541fd83d105fe 0x1bc06481ab003e) (w 0x6ae11282cc8263 0x6be4848b5304fd 0x1e1c3cf802b0f4d 0x8963c787910f36)) (q (w 0x88c471854b110d 0x8940b38075035e 0x3ec1dd82ee835f 0x89617081290c4e) (w 0xf6c4df81af07c5 0x252c39982250036 0x7c03789590716 0x4c416282c90226))) (q (q (w 0x14078801507f6 0xb320d7c0450192 0x6bc0464225929a 0x1e5a046c01507f6) (w 0x221a0d7c78f0b42 0x1d411188e312c2 0x26fc1f181af02ce 0x6c1f783db1712)) (q (w 0xef404684370356 0x44c00f806f12b2 0xfec09882c50592 0x21c57f408d802a) (w 0x17ac1348a6f0357 0x2342e3834b0546 0x140788045044a 0x4c416283fb0192)))) (q (q (q (w 0xe04008408d802a 0x5404681130192 0x252c1fd83868227 0x5409882c50226) (w 0x13a40eb881e8227 0x1c401187370dae 0x2564064801b0226 0x23417c801f00de)) (q (w 0x11400a8131058a 0x126c55d812a803f 0x173436b401f803e 0xff2037c53d1036) (w 0x47405b408d803e 0x13641ff857308ea 0x8642b6856f0a3e 0x1c4c4df8a9509ee))) (q (q (w 0x29841f083db07ca 0x1c429586990762 0x64c0a340c986fe 0xe3c089c0d90292) (w 0x12942558d110602 0x14402780470192 0x2252023c70502ee 0xcd440988dd06da)) (q (w 0xfbc1ea86590eca 0xe844044051878a 0x131c0ce80448193 0xf1406483e10e26) (w 0x11ac048849f12ba 0x221a098c01b094a 0x674145824110a2 0xf8432a83a1008a)))))) (q (q (q (w 0x165a0c9c52b0d32 0x20243fc87fb033a 0x14ac1f086550326 0xea409881938d32) (w 0x2cfc023838512da 0xc0c38281770036 0x222c08e8278808f 0x14ac404887311a6)) (q (w 0x223c30088928263 0xa2c26c824117da 0x4c4022819d098a 0x14ac1f087130caa) (w 0xc0c00d80e10d32 0x3c400f81770e0a 0x8ca098c00501e6 0x3e406b85c1073a))) (q (w 0x8960a6814707ea 0xb8416c81130b81 0x112089c59f0466 0x1c428f80510356) (w 0x13fc05b0a32 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,995415378846400626),(1,76171477279255118063509618),(3,1008926727483883544),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,8264798949741574537247),(10,214),(12,1139543212648005808),(13,46),(15,14161666199),(18,127008760782983),(19,14429577351),(21,1393962652311626479378268270735714380721438751),(22,127558852821160),(24,6789163011584847675527),(27,6494033121903650152587),(29,139103322202320),(30,139103053250675),(31,614088989689316985125890285582),(32,9150287690829002579996),(33,9298240005718076661856),(34,54),(35,328067928973989983393988749671074257526806),(40,623987670610954734169063866382),(48,936862535705043083),(54,66498631651092863611281552),(55,7933032277091583836279),(57,1032479775902164654429017956383),(59,118207567519858),(61,1139540460714762354),(62,75263233144817881511747599),(64,1058470171944542347),(65,1116976276981882910),(67,126451823632439),(70,118211393142935),(71,13825605775),(72,9335020892325443477618),(74,571966081251154743316013768764),(76,157240565883023),(77,8670960626972464095346),(78,1117014218254172279),(79,136355616055351),(80,139104865886381),(81,12617973814),(83,7674777866107433869448),(87,132499137585207),(88,132505379930285),(91,4501536995785335554062),(92,1085490668116574360),(93,86441553765684210439544854),(94,139104395690157),(95,990895282651816076),(96,15101304862),(97,954879131560116373),(99,124259512541298),(100,126458870759526),(101,123709487718514),(102,16980517037),(103,309520677376189218436155924506),(109,4501550551669362262064),(110,9298240006266356580493),(111,1139542662825025650),(113,1139527816330846322),(117,11585037196439035723823),(135,119857236664347),(136,120410953375858),(137,5030557573649652072923214308802674),(138,7018540703685906116568544099033119),(139,168799163937384779213455618639567203328028),(140,76171477279255118197964914),(141,9335133488363374272543),(143,1080992561818869790),(144,109411771653779054783848495),(147,990912328638890130),(148,8117549280515599794322),(149,123709286916303),(152,594273788110658878512196313203),(157,136355549880501),(162,1121526065359798453),(167,94905178363248771642662938),(172,36876406926307849530499089),(173,1288046537603203086),(180,4787230564779222054774994445246604),(181,119860996128883),(182,4501537040870547259440),(183,15033630864),(184,80273610948643),(185,4353679325215831801870),(186,14020592917858610806844),(187,986403781007876235),(188,828761847775830160),(189,98967590600871),(190,94018043199622),(191,16980582641),(192,124804368777350),(193,99517816004722),(194,24898388086),(195,92918531571846),(196,95117554827398),(197,99515601338502),(201,69521499751050090746601494),(204,20871856246),(207,62265066808017147323080719),(208,118211795402866),(209,1117025214175879373),(210,132507057873108),(211,11275657350),(212,15436415143),(213,15436013623),(215,104580126825650490355998736),(216,136905640812658),(217,2028404386284037923462673126735878),(218,4501537008981085831190),(219,139104664068210),(223,139103053217907),(224,103915124400275),(233,299615645461855737193922158606),(236,109412288162616966606446603),(237,123709487775768),(239,11544125578),(240,15704883371),(241,15704875146),(244,9297861641219789971484),(245,11585104777371481120794),(246,15533207915304993062968),(248,8707854109071897878667),(249,170161456641868702350659272782745608552482),(252,3501383070581053986107205716584766583720722438),(253,134155586650226),(254,1062978720179241074),(261,20106906160968600222581326019588997126),(262,170160791601811445524850553830746142031903),(263,134155586912370),(264,9298280541963752890580),(269,927838838003720207),(272,3367566349224661081091790417276970942979039242),(274,343045836183946833240784420505039452340338),(275,9298276025712023183453),(278,4612217506961602338876),(281,134154512908402),(286,129208120270962),(287,1017933926738837618),(290,10470228112),(291,282267860300142206238763270162),(292,1135043461982617715),(293,12081062034),(294,12081062003),(295,12013682803),(297,9298240006267967348906),(298,1117027411990839411),(299,15200680130469484527676),(300,100953866267494516076961806),(301,25569476726),(302,15705333875),(303,127243722429311588778786836),(306,1085491219147604110),(308,134705409843314),(315,1032495794575179479632694444058),(316,302092128379910232181995421718),(317,4353913519544891490351),(319,2810213798659491142278244385476560769100775446),(320,1121528813869990002),(321,14020088509750865256508),(322,1080987069696835665),(323,15033663546),(331,981901281160478835),(334,136901345615986),(338,136904701190297),(340,101716369547403),(342,13872496543863466164312),(343,37783433399998032458252348),(344,98967590625448),(345,139104932503705),(347,1139539912234213546),(348,13872496543863466164280),(349,16712081577),(350,4501469454986541129742),(351,22482468982),(354,118211795902578),(362,118211661160562),(369,1657386792527724592),(381,10537099379),(382,15704481907),(386,4612231017210728374301),(387,1049439879589732500),(388,1062978720179257458),(389,1062978720179503218),(390,1049465721200459890),(391,118211392774279),(392,1657386792527921232),(394,1035907085978312735),(395,119856968769626),(396,9298140877039728304144),(397,108203214755541698122162214),(398,30226244894692669781499910),(399,14020088513050138345532),(400,9187564043223227007144),(401,1008927826593300624),(404,73753072219680453824766066),(405,1135026959375114270),(406,1657386792527921200),(409,12416606359),(410,14020088513050675347516),(411,1585320401323098192),(412,2039931),(421,136354475409528),(423,124258908258418),(425,4501537029324802768922),(426,304564685535858085533243981838),(427,14020088513050675216444),(428,9298240006262598221958),(429,117570471193471488694116358),(432,136905641074802),(439,136355146293354),(442,1504246261309063238),(443,1504246261309063182),(444,1504246261309030414),(445,1504245711217672206),(446,12322906976431257542670),(454,1139534964968824946),(455,136903627735154),(456,1053962164874338334),(459,1657386792259289136),(463,4612217505861687795741),(466,7018337712351167179808287438290975),(467,1062974317032202355),(469,986406529451376754),(470,264946674421302480245042307086),(472,15436898419),(473,12322780866295170981919),(479,9298276030116244635762),(480,1008886590544625798),(481,8523391177432659263602),(482,16913219707),(483,139102986379445),(485,4501537009531177287702),(486,63225610002462),(488,981902930495455347),(489,1058473471284658290),(490,27716960374),(492,4501550554419013812280),(493,28992028790),(494,121510397894811),(495,8117553798412569755763),(496,28186722422),(498,27918286966),(503,28723593334),(507,1008926173768138783),(513,136349911801884),(516,28455157878),(518,237510216065139),(519,6369280796784796499743474813730875),(520,12987052816778924785689),(521,15033663640),(523,120410953269362),(524,36876591438807675664269391),(525,16980353181),(526,14630740088),(530,139104932528242),(531,1504313881341321230),(532,1135041810500395123),(533,4501537037571609673770),(537,134705007009907),(538,121510196109427),(540,517972787932479526),(543,12765583798203610259485),(545,9298276030114096889970),(546,6369221375360531353796518561153083),(550,139102986346610),(551,15101288593),(552,76171477031524700146016371),(553,1058472919313989746),(554,8117414164280441520273),(560,124259244089458),(561,124258907996274),(562,132503232192683),(563,309519165923766794971811274812),(565,136903627808882),(567,9335173996571838972018),(568,12766142244557941071903),(569,4501537011730468978714),(571,440744437271403397362414485530),(572,9187537021626939244658),(573,120410952876146),(574,36574249204350487498375182),(575,121510330515570),(576,1058472919582457970),(577,7637875370761229836430),(578,4501537005132593840166),(580,4501537011730468913178),(584,517946946456313882),(585,170160791743872494788851433454908513468447),(590,117570471175457090184601610),(594,124259244064882),(595,9150688560678224183411),(597,15705358563),(598,1099007517198532722),(599,41210936217133817416515540399505997880),(600,968360241816297608),(601,16912441459),(604,4501550554418208505912),(605,14429634631),(606,10588949044705781800982),(608,14020088505352482938909),(616,1139528917520367730),(617,8302003222002040750194),(623,810742502202146832),(625,8255332382),(626,14631002247),(627,16643973235),(628,4501469454986473979918),(629,990912328974811250),(630,1080977166776803358),(631,6789217056979600720008),(635,91282533493025986486591502),(636,1117024664621465777),(638,623996742093032377854448730280),(639,16711590002),(641,1135041810433212531),(643,15704932475),(645,4501523500381562552346),(646,1058473471284396146),(649,136904768397426),(653,227057070923835),(657,126458870554720),(658,1032495794575179479080858001434),(659,1909594969401598011),(660,111230473644551594096066590),(661,14630740083),(662,138546720284701),(663,12617834630),(664,235312401694838),(669,4501537042520552914994),(676,896338411952406284201147883550),(677,309519165923712734181814820878),(678,136904365744242),(679,40047212550010827480542737064428011576),(680,931005871429455836174654832670),(681,4501550553317622865945),(683,9150593950447540371506),(684,7464550728467797728579036809797680),(685,36876591411765734720004122),(686,20273120507661155305867811269019754522),(687,8338896712343852466290),(688,1013431426623324274),(689,8117549280515599728778),(693,1085495067505197165),(697,108207494967626950399967279),(698,36876591447793981781893142),(699,302093037140544473188650049562),(701,9187491980133980053711),(719,12685041810),(720,12765561280206010277919),(721,15771557918),(745,118211594313880),(747,63145469517485875874361892038716915792),(749,120410281820243),(760,9298244509318174343337),(766,1022604971449958754996294475818),(768,13208413754460270542886),(790,15436791927),(801,14351864145614343323654),(804,14315123789751604543522),(805,810742502202245148),(807,15089733908562725388294),(809,136354877857822),(810,3449143),(811,13245293700469504655382),(812,3514655),(813,3547451),(815,1080962878159519856),(816,1360215733547810830),(817,9298244509318241558704),(818,9298212975316300472413),(825,8264952087524080345117),(833,98967926169768),(839,12322785372643577421855),(841,132506990731433),(842,1135043461982617785),(843,14315123807345938333762),(844,15436013683),(850,3547447),(858,37783396492986988307603485),(859,10469777466),(865,128653330301025),(868,80273610948709),(870,80273610948638),(872,1837511533753065478),(873,71333560125763489681776779),(874,1116978477548707871),(879,3481935),(880,3514703),(882,76171219020334487643259057),(883,8707921672962785812686),(886,101716369547383),(893,1080944184179867760),(895,1058466322915647630),(896,1843357),(898,127008023134415),(900,1116972981198831736),(905,3449191),(906,120410080518298),(909,136354072551514),(910,309521584070553912365539541018),(913,563016481593032760),(919,15704481822),(920,1139543212648169617),(921,15033663632),(923,1053922586415644778),(925,3121521),(927,4612217505313006092368),(929,9187564045425672847533),(930,3121523),(939,132506722107537),(941,99516071198856),(951,16912441374),(958,1117024664487215302),(959,10551893420373029634070),(970,9150666051479267508358),(977,1085497266461343889),(989,1080943078694838302),(996,6774948801943641015287354764525582),(1001,4501550553319300980824),(1018,563016481593196636),(1034,12765561280205473407007),(1035,1044962122311327951),(1036,563016481593065532),(1037,80273610948662),(1039,80273610948666),(1040,6494033123002691993736),(1042,927821796849270862),(1043,8892253978219175354504),(1044,1135006073687965820),(1046,981864992377716826),(1049,98968060395688),(1050,15101304989),(1052,132505983885488),(1054,1080983764852793371),(1057,15101198493),(1059,136347428249630),(1060,968389379008577566),(1063,98967590600758),(1068,4501550551669362327608),(1069,14020088512500852293692),(1071,4612217506962676211772),(1073,1085496716772876464),(1088,119860592492571),(1089,126458870825062),(1092,138548129783824),(1108,76171182131337843545833642),(1109,9298140911124588765262),(1119,138553498763388),(1121,16711852213),(1122,138555109113975),(1123,138554169581598),(1126,113253590360079),(1132,130307833176253),(1143,1139539913509404845),(1151,9335137998014544224463),(1161,1008885488952279089),(1163,12322934001327489499206),(1166,14430126151),(1169,1085497817761079469),(1172,9150621011627119288416),(1176,13872496542763753201752),(1179,1080943081916342302),(1180,3481959),(1189,116562259992721),(1192,326705302400595679397629551377626795048990),(1193,127008023109782),(1194,1062978718434410635),(1196,15705260155),(1197,16644751479),(1198,16644882551),(1199,1135030266030170142),(1200,11142315338119512449038),(1201,126458467934310),(1202,932354533937168400),(1204,14020088512500382261301),(1205,15532689992000989839430),(1206,132505379938511),(1208,12416606354),(1213,16175079631),(1214,123159933050976),(1215,968387732895285383),(1216,103914385932318),(1217,3514721),(1221,3383643),(1222,14630739998),(1225,1080943079298834479),(1226,127007486197902),(1228,1134987379708313724),(1229,1008886590141939808),(1230,2535581007851665260734022372622370),(1231,16980386013),(1234,15101305051),(1235,8597119583838369095820),(1239,8855364976073895190575),(1243,136353267245134),(1247,3547439),(1249,16980353243),(1251,136905372401833),(1252,136354475204704),(1253,14430126103),(1256,1139531116678127770),(1258,3416411),(1259,103365435662481),(1260,1135006073687965819),(1265,990912328639283339),(1267,121508719665298),(1271,116558769823885),(1272,101716369547399),(1273,7707939643711617773671350822092860),(1275,113259362132046),(1277,16643973178),(1278,8080597228530393317516),(1280,118211795427475),(1281,9150670557827942449320),(1282,15704481859),(1283,3481969),(1285,1135030266030686301),(1286,129206173802669),(1287,1135039063399211180),(1289,968390482009923719),(1290,1067469673812541582),(1291,136351858401432),(1292,3449203),(1293,792727552393306248),(1297,986406530189934742),(1298,129207784521866),(1299,101716369547318),(1303,1135026962529476624),(1307,119856968982552),(1309,108203214751035348977377327),(1310,1135043453391888414),(1314,11142315338119445266446),(1315,136355548946544),(1316,1085481873164337325),(1317,8671005660219421343883),(1318,1040455773166624934),(1321,10470228065),(1322,126454038716440),(1325,1035948325248606414),(1327,72846488503903778604712080),(1329,111225640025575111036100625),(1330,986402131404865678),(1332,1008905284121591904),(1335,1040455773166624902),(1336,7637717738726018302075),(1337,916112505662629218849355423799),(1338,139102919475402),(1340,76473561110659443088392348),(1341,981883686357368922),(1342,1139543212648358057),(1346,139102986403957),(1347,98967925956720),(1348,3481963),(1349,747788327321254800621033611302),(1351,11585073225236054728730),(1353,32644945066126123295170586),(1354,3416427),(1358,138553498493024),(1359,101166680875153),(1361,1139539913106686140),(1365,1058466323049865370),(1366,981888633891168346),(1367,11437499272096421175334),(1371,114363102093451),(1374,1117025214578606288),(1375,968389382498762887),(1376,986406529518493846),(1379,1139543212648317100),(1381,990887036314615947),(1382,118207903088787),(1383,66800715464475091397607563),(1385,98968060395691),(1386,1044962121573064870),(1389,779209057533853835),(1390,1013428127685329041),(1392,1843405),(1396,138548935090204),(1398,119857170497679),(1403,8265123182521163702299),(1404,132506252378321),(1408,886401642377635721902182293551),(1414,309519165923766777377276010522),(1415,132506990739625),(1416,7932928700348475007112),(1418,968375634912002185),(1420,1008919572671488015),(1425,7674638260566769148044),(1427,136349643374689),(1428,1103511116020621519),(1429,1035951066040360999),(1430,138553095839774),(1431,8670983144970466771151),(1434,1139543211641512124),(1435,13577312604388730871887),(1436,103915124400267),(1437,9298280541963685331113),(1439,15101190301),(1440,53199119343642451060572295),(1441,128102769434758),(1443,6789090952341408063623),(1444,14832795851),(1445,104576584812092059776671775),(1447,127008022642823),(1450,132506990280809),(1452,15101296721),(1453,1135026963066347544),(1454,11544125595),(1455,129207784546474),(1457,14430126215),(1460,113259361722383),(1462,1062978718636040331),(1464,126458267320526),(1465,123709487759505),(1468,12322934001327489499150),(1469,13208413754460270772294),(1471,9150666051479267647654),(1473,98967590600762),(1475,5131915132055235359049692041830448),(1476,3514715),(1478,98967590600734),(1493,995415378779332754),(1495,1135039612953878697),(1496,1080994214576455824),(1497,828759099734990987),(1499,1080949679992872991),(1507,14429085719),(1515,11437499272096421175318),(1525,13577348635934797389872),(1526,16712007833),(1529,1058466873409249419),(1531,14429634643),(1534,932325396946477086),(1536,66498742345067553988214924),(1540,7822248248550802792584),(1541,119856432111632),(1548,1139543211641512093),(1549,1049439879589732502),(1559,138548935098393),(1561,14832853149),(1563,8264992619920727711840),(1566,6789158507985086054534),(1567,9298244509314483322985),(1572,103915124400158),(1575,9150666051479267508390),(1577,968375086297063559),(1579,132503232192542),(1580,1085496718383489169),(1583,136901614207006),(1585,129208119345182),(1590,129758144512172),(1598,128657893843040),(1599,123159127916622),(1602,828761847775830152),(1603,119857236893723),(1605,1116991675178483832),(1608,10201342010),(1609,981864992377716859),(1611,124806650757288),(1615,9298240006267967250602),(1616,9335110972018800550076),(1620,127001244287006),(1621,16711999657),(1624,131956026073200),(1626,8338838141910135947288),(1627,810742502202212376),(1630,927840490828922958),(1635,1135043461982691513),(1638,1035926881885814886),(1641,986401028873339019),(1642,132505379938449),(1644,1085487920612253835),(1649,5111721883152100232445456947511441),(1662,886401642488316184145080803375),(1673,1085496717511073962),(1674,1058472920455184591),(1675,15101190289),(1676,15100780689),(1678,109412288162616966606446639),(1693,113643491687329515422146616),(1701,16711614569),(1707,986391683024502924),(1708,132506722099345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2242575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1142e6896b07c1 0x72c13f8a1b0192 0xb1c0898bed09b2 0xf1416c8a0d001a) (w 0x167c119859105c2 0x12e02580dc84ff 0x9fc55b80551151 0x283417582e10096)) (q (w 0x544125847e81bb 0x285450780d90322 0x13c55b80550a32 0xd945b6427f8096) (w 0x8940a6838f06d6 0x1294255804b04fe 0x2a8a025c01f0e0a 0x374025841b0122))) (q (q (w 0x4c4252849f0956 0x1c1459f80e1008e 0x234181801f02ee 0x11e00280f301e2) (w 0x12ac252813107f9 0x7c38280470692 0x2c3a025c00501e6 0x2364154800d060e)) (q (w 0x51c0a482d905ba 0x134025830101b2 0x11c1a48057067a 0x1fea023c00501e2) (w 0x12e5b48491016e 0xfbc44086e106f1 0x1362e58b690096 0x2361fe83030036)))) (q (q (q (w 0x4240198285008a 0xf14154800d052e 0xb8416e8001106a 0x51c0a482c705b2) (w 0x24617f806513fa 0x135424a81930035 0x23407083fb07da 0xde44fb408d81c2)) (q (w 0x144370804301bb 0xd2a098c3c507de 0x2da409881498b8e 0x8f42c883030036) (w 0x8cc24a8b7107fa 0x23400082c5094a 0x2441db8301008a 0x2fb402380e101e6))) (q (q (w 0x2361e2800501e2 0x2341e48c3313c5 0xb1c1708843050a 0xc041db82ef0496) (w 0xcc0e581bd0386 0x3cc0238091031e 0x1407880fd01c2 0x24614b8000811b)) (q (w 0x51c031805d046d 0x3f40468bb31672 0xaa2046c00501e2 0x3c4046810915b6) (w 0x26fc1ed408d800a 0x5345a4805a8263 0x18c0fa8a9f011e 0xd04180417785de))))) (q (q (q (q (w 0x355c0a0843083eb 0x139a0fac0d903ea 0x2b3c0a6422597da 0x84c0e7830100ca) (w 0x14ac11283db137e 0x534032830084ff 0x2da40fa827f0002 0x275c0e2801b011e)) (q (w 0xbbc10c8177001a 0x35c07d804701e6 0x14078808d01b2 0x141c5f983c482ef) (w 0xd040f0805a83eb 0xddc63f427f97e6 0xc9c0a483ef0dc2 0x2da404781e100b6))) (q (q (w 0x1320f0c2850036 0x1444221877d0606 0x7841a1805b06e2 0xee4047801b1956) (w 0x2a2a026c285008a 0x26bc32c89bf0176 0xfbc1ed87bb1326 0x3240d582bd033a)) (q (w 0xc0413f8045009a 0x23c5b4849703ea 0xb8416380e10036 0x35c0238b3905ba) (w 0x167c00280f101b2 0x2340bb813f0286 0x12ac14b8442809b 0xad4123405b96e2)))) (q (q (q (w 0x85414780b503ce 0x5cc144828b042e 0x12d40fc888c816b 0xc4439f8209043a) (w 0x66c0e684d9072e 0xddc17980b5032a 0x2dc440883d007e 0x196c54a87c90a92)) (q (w 0x1b8432a8739137e 0xf841ea83db07ca 0x119a01fc1ad07de 0x1c6c52388c5044e) (w 0x171c1b789c9136e 0x110c1de849f007e 0x1142cf82c70226 0x22ac4f9403f85c2))) (q (q (w 0x1b843b28379115a 0xf441f783d50606 0xb1c02d803f09ce 0xfe1c5859f05c2) (w 0x8b4332885f11ad 0x1d943e4804306ae 0x16441ea86e100a2 0xa942f581ab0a62)) (q (w 0x6c0228519007e 0x1c40298a0f0862 0x294056849703ea 0x4fc026822f1436) (w 0xb742cf8b390286 0x3640bb82c705c2 0x23407d80f901ae 0x3c4079803901c2)))))) (q (q (q (q (q (w 0x198201fc047000a 0x6c5b480b70f76 0x524026c3db137e 0x11da028c045078a) (w 0x2dc401881312be 0x12e5b483c50096 0x12c2e5850d0355 0x2fb4022801b00a2)) (q (w 0xcc0e581bd092e 0x2ce409b82a90212 0xb8416e813d0b3e 0x12e092810b058e) (w 0x27ec24083ad06dd 0x2fb44ae89b70e36 0x25640264051844a 0x2dc15e8808809b))) (q (q (w 0x258c0e98cb080a7 0x1ffa029c053083a 0xfbc05b86e106f2 0x120426a852b0606) (w 0x1440228053009a 0x86400d8b69050a 0x4e424b804d85de 0x70c0e281b90212)) (q (w 0x42c14f89d705de 0x2dc1e683ca80a3 0x2b2c029c0010a56 0x42c070828d01f6) (w 0x1c04026405b824a 0x69c085823700b6 0x49402a8051000a 0x4a2026c0e100ae)))) (q (q (q (w 0x38414680fb00a6 0x14c02682ee80a7 0xfc092804b0216 0x1407980f1008e) (w 0xc02026c04501c2 0x36424b83b906e2 0x1345a181090272 0x14c1778bb10092)) (q (w 0x42c00d8b69008a 0x12c079805700a2 0x49402a80e1008e 0x13600280f1007e) (w 0x16e07e82ed0149 0x1ce403e80b70a51 0x136400d821907aa 0x9241b58bed0a32))) (q (q (w 0x93c13a83f30602 0x4a420d8001078a 0xbbc54f800d01ae 0x13c085804d00b6) (w 0x15402580510092 0x11c01f8057024a 0x38400280f301e2 0x5241b8838e809b)) (q (w 0x341008a9f0772 0x4094849701ae 0x16e17780a30b96 0x3ec151809d0251) (w 0x11c01f804b024a 0x134070800501e2 0x12c028804d00b6 0x15c09280550092))))) (q (q (q (q (w 0x3c407980e1007e 0x144a01fc047000a 0x6ac04f800d09e2 0xbbc051822b0b96) (w 0x27c022404b9672 0x2eba025c04b0546 0x25742738443047a 0xbbc17089c7031e)) (q (w 0x63c14f82310496 0xcc1da404b8096 0x14606c8300809b 0x15bc29a804d0212) (w 0xb843808b0f0cc6 0x13614f823105de 0xc045b883f10211 0x11427480c880af))) (q (q (w 0xd0c0fa8519039e 0x9fa02dc1a30a6a 0x12ac2218193024a 0x23c5b4805b1072) (w 0x72c02b8065104e 0xb844e3804d09e6 0xa7c118824b05de 0x1c0400d818f031a)) (q (w 0x1401a8c8480af 0x2ecc11a822b001a 0x2da4029804480cb 0x42c0278125014a) (w 0xaa41158063028e 0x2ce403280fb01fa 0xfc00d804b00ae 0x1407980f1008e)))) (q (q (q (w 0xbec2ba403f81c2 0x8fc0008128808f 0xa344b8881f008e 0x171c174881b0302) (w 0x3bc40d82a30e12 0x12e07d803f01c2 0x81411983dd028d 0x20e422c8a5f0d2a)) (q (w 0x1ac1028a5e80a7 0x1fd405b881280af 0x297c17d851f0696 0x4b421b883900a6) (w 0x15c0a381510216 0x20841998b690e02 0x8c4f882dd017a 0x6c02580f312b6))) (q (q (w 0x3f407d803f01c2 0x1c0400840238546 0x8d41158c570012 0x4614c803f0046) (w 0xa243528a7107b5 0x3cc5268ccd033a 0x289c158817b192e 0xfc07080090dda)) (q (w 0x622011c299051a 0x248c501404b81de 0x8c025801480a7 0x4601f80110036) (w 0x13f2011c235104d 0x292202bca030a6a 0x150c02b40658456 0xcfc1ef40579406))))))) (q (q (q (q (q (q (w 0x514232408d85fe 0xd7c41c81a30a32 0xa8c600408f8a6a 0xac416e806b05de) (w 0x14d417f814508ca 0x240cf82bc813b 0x28e427800f199a 0x6c05182d90ac5)) (q (w 0x15b40588219046a 0xd8c1a1833b06ba 0xce404e8d130a32 0x23c29a82ff0576) (w 0xb645ae814c813b 0xd7428c83690322 0x16a051c535157a 0x6c0ef8ad316d2))) (q (q (w 0x1194501818d1832 0xebc1ae85190146 0x23c04e8abd12da 0x16e570853505fe) (w 0x8d400d819f08f9 0xcec1ae8cbd0ada 0x135c28b8303064e 0x322c68981fd105a)) (q (w 0x5ec0078c970012 0x14d434982b1001a 0xc2c5a7808c811f 0x5a40ee81890022) (w 0x81c05f8c0106ba 0x1ac032883905de 0xbfc047822b05ba 0x19629a805b0d26)))) (q (q (q (w 0x15b417783af00d9 0x1b616c81911072 0xb428c83a703bd 0xda41b28565029a) (w 0x64429a869306ba 0xd8c2b1408d85b2 0x14d40ef8d130a32 0x23c0f88954811f)) (q (w 0x23416c81910a6a 0x19403681910612 0x5aa047c53500b6 0x117463684c905fe) (w 0xc240468567011e 0x16c032819100da 0x5fc10840658a6a 0x16e17f805b00ca))) (q (q (w 0x196170846d1669 0xb740a6805503c5 0x1ac036c543040e 0x1b9464b883905ba) (w 0x1962558065175e 0x10aa046c10d0921 0xbdc179801b03ae 0x23e43f8501140a)) (q (w 0x276382801f12a5 0x28e43f80af011d 0x52a058c09d1131 0x29ca05acc330246) (w 0x2f617a82f70bfe 0x2c444b82bf0765 0x2bc42682f305e2 0x229c0668ac68193))))) (q (q (q (q (w 0x228411e80c90bf2 0xbcc5a540a38146 0x2c444b40c985ea 0x21343a586df0766) (w 0x2bc05e82f305e2 0x2f2051c87f0146 0x28c3fe40bd830a 0x32630280c88147)) (q (w 0x21fc05ec5ff0179 0x3ce1b0830081e3 0xe2c03c87310f21 0xbcc178837506f6) (w 0x225c47f8abc80f3 0x229c44d853300f2 0x102419c85f90c0a 0x131c38b89390dc2))) (q (q (w 0xbc443f884d033a 0x28c44f85cd05ee 0x1e404788a080f3 0x1e6051889f0b9a) (w 0x28e17b82f11475 0xee1c5803b1139 0x31c11e8d1d1141 0x275454a80c91136)) (q (w 0xbcc17883b30dba 0x172c3fe887f05ee 0x3e6426862f0356 0x245c1ba8b591139) (w 0x430284090dbe 0xdcc17982f11136 0xdd401d88a681f7 0x24e43708527122e)))) (q (q (q (w 0x8f444f80a30e2e 0xbcc17880fb018e 0x21fc03c88a3109a 0x2f407c808f1142) (w 0xee44c887f01f2 0xec44b80b10355 0x2f61a284ea8163 0x226c088834514e9)) (q (w 0x2e2429380c9114e 0x227c05187171272 0x3c44508899013a 0x225c3fe80b1011e) (w 0x228c426887f0076 0xb201dc86700f2 0xb6125823d031e 0xeaa03cc2d502f9))) (q (q (w 0x34643d3408f868a 0x30bc0b2816311d6 0x2d3c03c40a39026 0x14e418583430802) (w 0x8f41c6830116be 0xb542af811880f3 0xb2058c23d0016 0x1e52016c24b0276)) (q (w 0x8f40168443031e 0xc02016cb4f0162 0x14d401640c98342 0x5f402c830b0192) (w 0x3245af8b4f0162 0x153423c402d847a 0xb411e80c90686 0x634569402d80f2)))))) (q (q (q (q (q (w 0xd3c2868183034e 0xb40be82d5061a 0x8f40648b5f169e 0x16652d8428805b) (w 0x12ac03cc0c70029 0xc0db84ac8163 0xf4c1fd834e8007 0x114a064c02d047a)) (q (w 0xa65a780290626 0x11ea078c1671019 0x113c3d040c5818a 0x20340b0815f11ca) (w 0x4c44b040f98fd6 0x44e076840081f7 0x1a5a08cc03b0c9d 0xec321412d8076))) (q (q (w 0x4e601d899c8263 0x127209dc03b0419 0xec0d9413d8076 0x50e01d835a827f) (w 0xaa0a2c03b0ab9 0xec0fc402b8076 0x58e01d81f28293 0x8820b4c03b0925)) (q (w 0xec08b416b8076 0xfe005803e8077 0x2eaa08bc5c51a75 0x172c2bb40918122) (w 0x5de329855082e7 0x20420bec34714c9 0x20343c2880914c6 0x1dbc0b38a9c82ff)))) (q (q (q (w 0x1c5439941859112 0x2261a3817d0112 0x10b424c83c90255 0xd1c00a8089134a) (w 0x283c66c87328113 0x115c23f824b0322 0x28542758111165e 0x146437f8a4b0762)) (q (w 0x1541a3800b0102 0x2e044804f024a 0xd1c66c82650e65 0x156044804f024a) (w 0x20634c80c70c59 0x46426e86d10871 0x222c40e8573033a 0x46617e8173111e))) (q (q (w 0x1fec397817300f1 0x1e625587f91016 0xa2a058c00b0161 0x1fc0ce81190486) (w 0x9e405b888b111a 0xf8438983db0d4a 0x53c0b5407f85fa 0x23b444687e9043a)) (q (w 0x55c08c84f7106e 0x1c4c03f80e701d2 0xf6c1f089bf0cb6 0x11407c80b105fa) (w 0x12ac02a808100f2 0x6c01c83730016 0x265404481250216 0x2e1a38089009e))))) (q (q (q (q (w 0x1562e284e10635 0x13ba012c25d0049 0x8bc114882913e2 0x1e9c0178069014a) (w 0x204c47588bf02ce 0x26641808ae100f3 0x1dc05187cd0342 0x1dc013899880ff)) (q (w 0x8d4431407f80fe 0x12ec1bc4081875e 0x1e9c04089090726 0x204c04288eb02ce) (w 0x170c25984090dbe 0x2fa040cae1121e 0x2944cc80330382 0x1a40b287cd00f2))) (q (q (w 0x204c47581670f4e 0x20400d4079917e 0xd9403c408180fe 0x59c3d380690152) (w 0x1e645f881311d6 0x8c47d8b011211 0x6c049801d004a 0x59c3d388bf00f2)) (q (w 0x2041f087131206 0x204c57088eb10fa 0x243c2e184b31176 0x1414109401d80fe) (w 0xe4c042837705c6 0x86411a89090036 0x26fc39c86df003a 0x240c20683d50812)))) (q (q (q (w 0x1e9c25988bb0102 0x204c57088eb02ce 0x7603f890f0b86 0x242400d803b1129) (w 0x21f442288f1046a 0x51c21a84008047 0x266406981c1017e 0x1e4056808b0066)) (q (w 0xbfc03f894b0046 0x1f3445f806902c2 0x23ac0b387a702ca 0x140a011c81315c2) (w 0x10042f5810504e6 0x1f34011801d0546 0x204c57088eb02ca 0x28044cc401d80fe))) (q (q (w 0x14408183010042 0x2dcc00e88bf080a 0x23aa00ec0a30f9a 0x57c0b387f10e02) (w 0x76409801d0f4e 0x1802011c4bb0c01 0x11ec18180e10cae 0x762012c5c5082e)) (q (w 0x7ac18f40798662 0x15ac18f407f859e 0x4c432440818716 0xcbc05980e90526) (w 0x168425c896900fe 0x147c08e88150176 0x15b43d58c9109b2 0x1e0411a801b0ade)))))))) (q (q (q (q (q (q (q (w 0x1d9419b838b072a 0x19645c489830cb6 0x1f1c1f783db07aa 0x171c3d687c10832) (w 0x10f45ad80450f96 0x1e8203fc7cd0f7a 0xb940a8408981e2 0x42c1a9408b80ce)) (q (w 0x3bc017875a8127 0x2ce54285528163 0x28c4c081bf05f6 0xa5452981650e46) (w 0x143c06340e7808a 0x2cc4c6872f09d6 0x39c529841b0c4e 0x1140b28b270106))) (q (q (w 0x4442e982328167 0xe2c3ab84ec81e3 0x1364078895f0822 0x154c25c86fd0b22) (w 0x5bc059876f07aa 0x20c0738295090e 0x1140b28847164e 0x1644078832a8167)) (q (w 0x1ffc42385530832 0x20340228b270106 0x20420840f982ca 0x164426c80f112be) (w 0x12e407c86fd0eca 0x1dbc11783d50aa6 0xb1c17089811892 0x20c14a80e70166)))) (q (q (q (w 0x121c0b78a53164e 0x2060228165108e 0x2ce1eb81231555 0x216426c8d591019) (w 0x155424240e78972 0x2abc65481d70a12 0x2b54406849f032a 0x13644418d59102e)) (q (w 0x12e407386a51512 0x5bc02283db0812 0x1cbc20d80bc81cf 0x39c3b7898d05f6) (w 0x20c14a87f71922 0x211c0408a53164e 0x2060b28487008a 0x20e591846b1295))) (q (q (w 0x2f60ce809d1105 0x2f42e58199155d 0x19c11487f70106 0x11414682a118be) (w 0xa2a073c16f0672 0x9042e58aaf01ea 0xf6c07ac6a501e3 0x5d205ec5cb017a)) (q (w 0x1464163898112be 0xbbc059833b056e 0xaf452282191016 0x1840388bfd03be) (w 0x202454f83a30906 0xf6c4df83d50eca 0x3cc2f54061810e 0x60c0d88232810f))))) (q (q (q (q (w 0x20240ce80608167 0x2b44d381bd15aa 0xb540598b8d045e 0xe8c034848317fa) (w 0x2a7c3fb80bd010e 0x294c19c8c9101ce 0x594243804502de 0x172c02340618102)) (q (w 0x1b8426c8258808f 0x152a059c3ef02da 0x13ec0b68ca90436 0x1094289881309b2) (w 0x203410c8b8d18be 0x8540ca80b2817b 0xf6c15e89bf1106 0x13b405e85cb00fa))) (q (q (w 0xbbc05c8219101a 0x1ffc0228c49171a 0x1fdc648833900c2 0x59462f848714a6) (w 0x674078407d8102 0x32ac1ed88090d4a 0xcd2059c0450b96 0x31642c8880d0aaa)) (q (w 0x127c26184d90bd2 0x29140e7880b16be 0xf543b282bd09d2 0xf8438983db137e) (w 0x164411640bd833a 0x72c27585e91006 0x2a4052836506ba 0x17a42c8885e81cf)))) (q (q (q (w 0xa0427a8ca9101a 0x39c03880bd1106 0x294c243816f00d2 0x127c2fe8764817b) (w 0x16440638c33066a 0x2540eb85e9062e 0x202c08f84f5101a 0x2f42d181ab015e)) (q (w 0xb1c4c080b3010e 0x317c03e822f05de 0xce403087ff008a 0x5bc52987f71922) (w 0x1f60b28081090e 0x11ac6008c330001 0xdc1f88848810f 0x10dc0a681511802))) (q (q (w 0x3dc591838b066e 0x172c28d80470dfa 0x8a454f828d010e 0x6440c682dd00ce) (w 0x5bc5298c9100fa 0x1140b2808100c2 0x7540b54037890e 0x124428589bf0596)) (q (w 0x172c01d827907b6 0x1b9c2b64061808a 0x1d0c29b83b10f46 0x5cc3e280610f8e) (w 0x8a400d87b5023a 0x1eb43e0804503ca 0x1f6295812f0f7a 0x32dc14d82d90171)))))) (q (q (q (q (q (w 0xb3c24840818576 0x186022803b00c2 0x25611782a105dd 0x1ed4059c11d00c1) (w 0x1f404087c70036 0x1ef43d687c10a56 0x1f609787ab02de 0xdc0038a5309fe)) (q (w 0x32ac0d54081890e 0x1f34039833907ca 0x25416382e10f6a 0x1ef40228081196e) (w 0x294c03e87ab02de 0x2062438037000e 0x2c5452a80e1016d 0x2a405683c300e2))) (q (q (w 0x11ac0438c011296 0x2a7c19c87b5023a 0x64416e80670452 0x1c3de807d0102) (w 0x1eac529848702de 0x285c54f407d806e 0x1f3403983e48103 0x1ed451b82c705c2)) (q (w 0x2563de822f05de 0x55449883e706a5 0xe4c1cc8017063a 0xaf402a848f091a) (w 0x67426d80db098a 0xf8438983d50eb2 0xc2c3e240178b8e 0xb8c1be83270a3e)))) (q (q (q (w 0x1ee4042839316f2 0x1b8400b87c3013a 0x1f041ea83ef0e72 0xbbc00d82190f7a) (w 0x32dc16c80b90f8e 0x1143e585c7012a 0x1f404080070f56 0xdc2438a5302de)) (q (w 0x121c01b8007146e 0xdc0038a3680ab 0x9a465a4095890e 0x100409081df069a) (w 0x38428f806900ba 0xf1c31386251802 0x1ef43dc80010176 0xb8400d80e30102))) (q (q (w 0x272c05b405d8f6a 0x2ac0c3807105aa 0x29e4a581c7014e 0x8cc055c3bd06a5) (w 0x9b41e38261086e 0x17450980a7054e 0xfbc20486591512 0x38c3da811d05da)) (q (w 0x5bc00387bd05c2 0x171c3d58a53090e 0x11401b807d0f96 0x8ca02ec09500aa) (w 0x33f205dc26d04c2 0x1f1c3e180bd893e 0x29c6ac8ad508c2 0x14bc05d8cb70392))))) (q (q (q (q (w 0xbb419383bd157e 0x1ed408e88150b42 0x5bc52980810f56 0x1743e6843d00aa) (w 0x6c24380070f7a 0xf8438983ef1712 0xdc03e87cb0b8e 0x24a053c095008a)) (q (w 0x9ac05d814b077a 0xd4c0858ce28127 0x2dc41de82c50186 0x32dc0e481bb0a1a) (w 0x2e2408a87c50126 0x1fc1f7848f0dc2 0x1eac05387b90002 0x20402287cb0b8e))) (q (q (w 0x1540b78a5300fa 0x1743e6843d012a 0x121c01b80070f7a 0x1c7202ac05505d2) (w 0x1f3408e8241087a 0x17616382e10f6a 0x1f0410580e9008d 0x1fe08e87cb0f5a)) (q (w 0x3242049c0610035 0x2e43e3801b0166 0x4bc24387ad0f82 0x11452987ab00ba) (w 0x1eb43e08092812b 0x1542958a53025e 0x121c00387bd023a 0x1ee2049c0370f56)))) (q (q (q (w 0x164c03f854f0752 0x1f1400c87cd087a 0x1f1c11a801b02e6 0x171c0b7811d0126) (w 0x11452987ab00ba 0x1542958095051a 0x1c3de807d0f96 0x1e6488037090e)) (q (w 0x4fa00cc1db0f7d 0xb0424481d103aa 0xa2201bc3db0cb6 0x11c409440559656) (w 0xef416a8111119e 0x11c1f780bb1712 0x9ac44388050a0e 0x8f402a405d84c2))) (q (q (w 0xf6c0fd86a500ab 0x4444be407d808e 0x174023807d0176 0xb64177826d04c2) (w 0x23a4040829514d2 0x2014072801b1392 0x30da02ec8870032 0x21a03fc2ef153e)) (q (w 0x29a403380470106 0x1fc146829b05d2 0x2014072888700ba 0x17602280070032) (w 0x84c0f782ab0291 0x2c64284877f00f2 0x133c56a849f115a 0x2a241448b2b0336))))))) (q (q (q (q (q (q (w 0x19644df86a50cb6 0x155c1f783db0812 0x237c4438c7d03ae 0x238c00c880501ca) (w 0x6ec150801b1392 0x1e60d6828d0392 0x239422185f10955 0x27242ab802b0472)) (q (w 0x63c40288df105e 0x85a040c8eb11c6 0x3ac161827d02aa 0xcd43b889bf0cb6) (w 0x148c27a85e90b22 0x2cec47280430056 0x201446f882f008a 0x238c0eb82ef058e))) (q (q (w 0x904040408391d6 0x31f417080830aae 0x11403c82ef110e 0x1e602e801b000e) (w 0x90435280550885 0x155c1ed82950472 0x201407289c911d2 0x147c2c8833480ab)) (q (w 0x130a040cc6d03f6 0x8f44708b2b1a96 0x1d943898081093e 0x20647583d507c2) (w 0x20429184f50191 0x2060c682390482 0x32ac2918b2b0369 0x39400d80550102)))) (q (q (q (w 0x1140038019100a 0xbbc17082c7031e 0xbbc44382e1153a 0x15603c805d000e) (w 0x117c2758ca1018d 0xf6c54e897d05c2 0x143459582890d4a 0x27244438081808e)) (q (w 0xa340e481bb0542 0x39402e807900aa 0x1c00c8045100a 0xf6a02acd190036) (w 0xa2404086a518fa 0x6c59584f90352 0x23aa02ec9c9110e 0x238c63e80df0056))) (q (q (w 0x272402e802900f3 0x221c02388df105e 0x11c27f801b11ca 0x8bc5348235100a) (w 0x1922014c8870452 0x18409d814303a2 0x1142e5803b0482 0x23a419c84ff0103)) (q (w 0x4c01482950522 0x239446f882f025e 0x29a4128880501ca 0x8bc1148d19110e) (w 0x6400d8055046a 0x3d2009c045000e 0x172c04083db0336 0xa44474833909fe))))) (q (q (q (q (w 0x20bc00c8045052a 0x6c472880511be 0xa6003888704a2 0x239446f882f00f1) (w 0xfec2294079910e 0x17403c8003005a 0xa402384ff1392 0x3944438013034e)) (q (w 0x8a468c880514d2 0x4bc02a8235045e 0x6c0038019008a 0xa606084968027) (w 0x172c042810f016d 0x269468b85610fba 0x114072801b092e 0x28c4d287e10bee))) (q (q (w 0xa40ae8497133e 0x1c00c80130826 0x5bc41a8244800f 0x1c0b78497000e) (w 0x1fc402087ea800f 0x1e9c35a878e8027 0x4c0af87a50f2e 0x2b8406083b70af6)) (q (w 0x1c0424b899f0936 0x6624b89a5008a 0x6c0708b69016d 0x3041f6810f0802) (w 0x644bd89a515f2 0x1c0424d84970b96 0x63c61e4019808a 0xfd423f89710496)))) (q (q (q (w 0x134c09580ed01de 0x10624d84970ac2 0x1044cf84b30031 0x2da00cc007092e) (w 0x43c2e58279119a 0xa456e80e10036 0x32c259849b1a2e 0x6424b899f089e)) (q (w 0x6600c8d19008a 0xa6077803f030d 0x41a020c13d016d 0xcc14f8b110052) (w 0x27bc0524047800e 0xbbc09480d901fe 0x34c045800e80ab 0x2bb44f7814c80bb))) (q (q (w 0x174094805501b2 0x17617082ef0532 0x53414c80671051 0xb74414407985de) (w 0x3b400e408185b2 0x152041caed009e 0x20a40418067017e 0x20417780790532)) (q (w 0x1e6003804700ba 0x158c05f804f00a9 0x29ec027c067029a 0x20e55682ef0532) (w 0xa6453482dd009d 0x1e4041843d00fe 0x10dc02380070032 0xbc0138820809f)))))) (q (q (q (q (q (w 0x62203cca691336 0x2dfc2574027804e 0x36407f80ad19aa 0x26203fc28d02a2) (w 0x4d408180e1097a 0x31c17d807f012e 0x27c45c186ed02f6 0xa8c1468027192e)) (q (w 0x49409182ef0532 0x445608a2480ff 0x1840b986fb0e6e 0x1b240b882fb0036) (w 0x325c4f88b83018e 0xa640978045171a 0x494091810b000e 0x20c5a081888107))) (q (q (w 0x49403c848b00fe 0x11c02280190246 0xbbc14c804f086e 0x1a40284079800e) (w 0x1c03c814d0296 0x114429d4051886e 0x140c2f585cb0482 0x42c2484079877a)) (q (w 0x31c1748079085e 0xb744ec8c971706 0x14416382e105b2 0x11c0228437009e) (w 0xd641908058809f 0x5a421487371652 0x904151801b0bd6 0x172c00481710d92)))) (q (q (q (w 0x14440c8c8a80a3 0x20464b8b83018e 0xb746248b390382 0x1c16382e105b2) (w 0x1460278047008a 0x164c1e58bc70a75 0x129a02ccb830482 0x117c37d86250022)) (q (w 0x6c02c88290076 0x31c364817105f6 0x2e0c00486ed1916 0x1145c682a9192e) (w 0xa8c1468047025e 0x1c02882ef0532 0xbc013882080b3 0x4946ab40278312))) (q (q (w 0x1c02c8067004e 0x34c05a402780a2 0x9e0038051004e 0x3c0338acd028d) (w 0x2a2017c0ed01a6 0x252c0348ce315da 0xfb404883010836 0x2b2028c1290802)) (q (w 0x1660a080911296 0x110c5768455192d 0xa5c02c805d00aa 0x14406c80ff0802) (w 0xa6401789710546 0x2ac252405185de 0x1bb408e801b00c2 0x60436481710cbe))))) (q (q (q (q (w 0x62440f8c930d9a 0x3bc01f8011105a 0xbbc14c802f00a2 0x11c0038019025e) (w 0x33a008c027009e 0x2092017c11d0b96 0x56c0428463003e 0xbc13b86670036)) (q (w 0x4740048c9701c2 0x16440fd401f9706 0x196c3b28a8f0506 0x325c2d086f71316) (w 0x2fdc017cb83023a 0x167c0408a69003e 0x312459c81c1155a 0xb1c17082d905ba))) (q (q (w 0x11402780270022 0x2d1a008c0470032 0x3b4082401f81de 0xfc082402781ae) (w 0x35c00f80270316 0x327c39b40278532 0xbec01d802b0c0e 0x4bc02280c70b96)) (q (w 0x1b2464b86831706 0x24007800d02e2 0x327c5038558809f 0x16841a986f300de) (w 0xd3c5f683bd09b2 0x10f408e82190886 0x20cc64b86831052 0x146004800f001a)))) (q (q (q (w 0x122c5378b871979 0x171c00b8353199a 0x11bc2318c8b077a 0x324c08e806100a2) (w 0x1b240b8804f14f6 0x34004800f14d2 0x2e0c5438b8d192e 0x1c00c812f004e)) (q (w 0x8d410c8047008a 0x3e008801b0452 0x18401783bd069d 0x5c453d811d087a) (w 0x24534804f0d92 0x27645c18a87192e 0x2ce40e0859f0102 0xb1c17082d91892))) (q (q (w 0x8d4114801b001e 0x6402280470022 0x19cc5c6400f825e 0x17e423940118c96) (w 0x90416a8232802f 0xb442e080170472 0x1da013c10d0c0e 0x9c47580cd0236)) (q (w 0x27240228a0101da 0x1c11482ef0546 0xc02013c161110e 0x17c50d82070a8a) (w 0x2d8c200818901fa 0x23bc2ad88e2805f 0xd4c13484370266 0x4441fb8a7912fa))))))))) (q (q (q (q (q (q (q (w 0x46c268802f077a 0x1c15189c9019a 0x584443810d0036 0x11e11482ef12e2) (w 0x4440938cc70465 0x5c120839f119e 0x25c402388bf05a2 0x2724443810d004e)) (q (w 0xbbc151804502c2 0x3c4eb80110452 0x1b4a00bc0070032 0x3f4025851f1436) (w 0x684247848b0bae 0x164434a83d90572 0x1bf4303828d0466 0x9e1ea87650eb2))) (q (q (w 0x9a023c9cb17ad 0x11c089802792e2 0xbbc151828d008a 0xf6c35280070452) (w 0x90429d40478bf2 0xe941fb404f83d2 0xef402780518222 0x17e41f78b89008e)) (q (w 0x1fbc3f180450c0e 0x8a417782a30806 0x1c4eb80110fb2 0x11e00b800f0032) (w 0x1644027c48b07b1 0x29e4087860506a6 0xef408882c507ee 0xccc268802e80ab)))) (q (q (q (w 0x46c02a840101da 0xa3402387f1019a 0xa8c20187ef0fc6 0x443ec822905de) (w 0x3c00c800713ae 0x944014017802e 0xb4c40c4025873e 0xbe22584b302c6)) (q (w 0x32a4404819d0049 0xbc16885f9055e 0x963f986070896 0x67401180e10511) (w 0x3b44e181268047 0x200a017c11108f6 0x1ffc0178391087e 0x8c4048c63013a))) (q (q (w 0xf845c486a50e26 0x11e3e783ef07b6 0xbe023802f1319 0xf2c31280e1094d) (w 0xbc2ff8241007a 0x1f3c1468025117e 0xa8c4088045108e 0x1adc00d822905de)) (q (w 0x3c00389d70022 0xbe00c8017100a 0x14c01383290ad1 0x31c088851f0b22) (w 0x1d9440184c106ae 0xb4418283d5073e 0x28445f876f0896 0x204435b802f101a))))) (q (q (q (q (w 0x5c40287cf108e 0x4411482ef0546 0x64003804513ae 0x9e1748017801e) (w 0x28f442d87450af9 0x140c1fe402f9022 0xbc5f685eb0992 0x202c28a849f0762)) (q (w 0x172c12087f704f6 0x280416a83be805f 0x11ea023c4430b3e 0x1644119859f01da) (w 0x1d9440183570222 0x14e16383d5073e 0x27426c859112a1 0x2fb4406811f0bd6))) (q (q (w 0x211c2d181ab015e 0x1adc225802f00a6 0x7dc10188bf0ede 0xb1c003804505be) (w 0x1f3c00c8805002e 0x167a017c027001e 0x302408484d101aa 0x166173803300ab)) (q (w 0xbc00b800f171a 0x302202ec007004e 0x12440858c8713a2 0x201435b8033058e) (w 0x3c00c8b8d05ce 0x1c013802f002e 0xec2013c04500ba 0xb9a017cac714fa)))) (q (q (q (w 0x3c00b80270236 0x1b0c471405d8032 0x17c0b9828680bf 0x3541f88127021e) (w 0xbc2838c090212 0x6c173824d007a 0x44019829f00ba 0x640078007008a)) (q (w 0x6a017c027002e 0x1f443f2824102d2 0x1142e581610d6e 0x1f8c046888680bb) (w 0x11402f805d00cf 0x1b842138a0c80bb 0x1f7424883ef02aa 0xe2c03381610d6e))) (q (q (w 0xb1c3d1805d0ada 0x8a402285cb004e 0x3c00c88bf0406 0x5c01782df0966) (w 0x2804093810e80d3 0x10a4281843300c2 0x1fac15185eb0036 0x1adc3e887e50026)) (q (w 0x9c007800702c2 0x5c01782df0966 0x64022806700d2 0x9c00b82c7001e) (w 0xbc02c8010805f 0x641748007001e 0xc9c2754059802e 0x2c3454984371416)))))) (q (q (q (q (q (w 0x23943f1805f0086 0xe3c4944043917e 0x24e446784c3067e 0x23845958527073e) (w 0x94c0fe849f0a46 0x80c45f8043141a 0x6c02c82df03ee 0x1f8c4728887021a)) (q (w 0x5c1638019001e 0x131a02cc02f004e 0x31c088849f123a 0x67449c807307ee) (w 0x1f9c00d852707ca 0x1fac02281fd0356 0x1cec59b406782c2 0x16443ee84d9066a))) (q (q (w 0xa8c2f5809d17da 0x282a034c4030356 0x217c32d8437088a 0x148403483db055e) (w 0x22fc574806700be 0x11416f81f70406 0x1adc1638019000e 0x15202fc1610fd6)) (q (w 0x441738033053e 0x1c02c805f0023 0x9c00b8019001e 0x13245b84027805e) (w 0x3354162846107fa 0x80c3d185690ada 0x9c11a802f002e 0x1c00b802f0022)))) (q (q (q (w 0xc7a008c019001e 0x33542b6851f04b6 0x4441628a0b078a 0x112c3fa40178466) (w 0x17440287cf1022 0x33542b6851f034a 0x1142f5809f002e 0xb1c1388263117e)) (q (w 0xbbc16d8019001e 0x440038299046a 0x282c1e483f8804f 0x1b54408402f886e) (w 0x9c017881911d2 0x22fc2f5809f002e 0xb6c138826f04c6 0x11411a82ef058e))) (q (q (w 0x4414c8019001e 0x1cc1fb4017800e 0x100c11983e50222 0x22fc0b086b70026) (w 0x112c1828052804f 0x1f3c3fd88471022 0x444467402f900a 0xf9424885250466)) (q (w 0x1f8c44389c9021a 0x1c022802f004e 0x9e00c88bf058e 0x9a017cbb71019) (w 0xb6c13882630bd6 0xa6400782ef004f 0xce00b80070022 0x9a017c02f11c9))))) (q (q (q (q (w 0x5c00380110532 0xef40284027801e 0x14e05e87e680a3 0x1b0c0288003041e) (w 0xf840158b890e26 0x4c3f7840307de 0x5c01780450bd6 0x1f943e886b70036)) (q (w 0x1c008829902c2 0x1560078019117e 0x1440018053069d 0xac5c487130d86) (w 0x1fbc20183ef07c2 0x1adc01780450026 0x22fc0b087e50fa2 0x43c2ed83008007))) (q (q (w 0x904030853b0216 0xc46181b10b96 0x11402a859104ce 0x6c00c8017005e) (w 0x5843f287d10d6e 0x1f72001c011001e 0xe2c1c987e71a2a 0xf5439c82e317d6)) (q (w 0x17ac28f87ef0806 0x46c0db807b01be 0xa640b080270006 0xbc10c80070022) (w 0xcc00c800f002e 0x136428689288007 0xf542978739065a 0x17ac28f89c90162)))) (q (q (q (w 0x46c0db807b01be 0x4e003829905b6 0x23c4bf80c50315 0x1c458c800b068a) (w 0xe7c4df8215119e 0x13fc4e483db028a 0x22fc16884910086 0x1f8c443810d0026)) (q (w 0x44022800311be 0x3c00b802f0432 0xe019801b0032 0x36c149839b0271) (w 0xd5c404859b004a 0xc143b28ca9063e 0x211c40883d5055e 0x2e22582d10fe6))) (q (q (w 0x16442e5851b04ad 0x112c00585eb053a 0xa64128804505a2 0x2e00c8805000e) (w 0x2fac24f8c4f1011 0x189c2c8851f0afa 0x211c120803d0c4a 0x2022009c811008a)) (q (w 0x37c28f8c6317d6 0x7a012c2db00f6 0x4c31281a704e6 0x1ce450c8025007a) (w 0x211c40883d507c2 0x2c45f82db0566 0x6c00187cf0ff6 0x63c02280330432))))))) (q (q (q (q (q (q (w 0xbc00380110532 0xe00c800f002e 0x2e574852d1539 0xfdc4be86050d6d) (w 0x5c08d844d1386 0x3c001800b0022 0x270c22640138032 0x2c00984e3131a)) (q (w 0x4400c800f0006 0x19240a180408007 0x7540e881970336 0xf6c4df8213042a) (w 0x1ccc14c81788017 0x3e00380190006 0x3bc4f880310011 0x3b401f83c08023))) (q (q (w 0x640018733000e 0x4040e182ee8027 0xd42584017853e 0x139400983c1002e) (w 0x1c0a581510092 0x5e00c80030e66 0x70400fc29f0209 0x5c16e80110026)) (q (w 0x3c00c80030e66 0x3a405b4025800e 0x221c3cc803700ea 0xaa40824027900a) (w 0x4400980250782 0xc399801705ba 0x5e003800f0032 0x1ccc09281230781)))) (q (q (q (w 0x4c1748104804b 0x1ccc00382dd0022 0xae00780190006 0x40c0108a230601) (w 0x94077801100d6 0x5c015814b02a2 0x640018733000e 0x30cc3994017801e)) (q (w 0x9600b80190006 0xc003801f0069 0x1c00981030026 0x7fc2728146803f) (w 0x3c00882dd004a 0x7c00c80030e66 0x45c470402b800e 0x164c1ea8759169e))) (q (q (w 0x233c2fb88e50002 0x5dc08b8314805f 0x2241ea8759169e 0x1142e3828d005e) (w 0xc3c00085930a56 0x5c20d801d004a 0xa8c1a580ef000a 0x4416e802b05de)) (q (w 0x1c399800f003e 0x153a017c0190006 0x14ac2c9802f0646 0xd2c2e3830f0002) (w 0xac177828d0546 0x4416e841b003a 0x9400f800501de 0x1c0228017086e))))) (q (q (q (q (w 0x3c00c80030e66 0x2d3c02b83008003 0x1607782ef053e 0xb741748c530011) (w 0x406c800f000a 0x640018733000e 0x1daa008c6070b9e 0x2ce41ab804d03da)) (q (w 0x16c0364017858e 0xaa403183010646 0x441e0801705de 0x171c06c854f12da) (w 0x1c00080d3008a 0x4600c80030e66 0x315c26f816714d1 0xf0200bc2310456))) (q (q (w 0x13a004c009001a 0x30fa006c0450b8e 0x1d640a982b900fa 0x171c39983d5004e) (w 0x221c40288df008a 0x6b414f82ef058e 0x5c125801b0012 0x406c85c101a6)) (q (w 0x640018733000e 0x4b200ec00f0b9e 0x233c192813d0882 0x42c09282b9016e) (w 0xf640a6875907d2 0xf0401c806307aa 0x1d400e82dd000a 0x20bc46f88050f32)))) (q (q (q (w 0x3640088437001a 0x5c00d800101a6 0x640018733001e 0x1142e385cf000e) (w 0x2bdc01340058c0e 0x2c32d821f081e 0x1d4443882f07b6 0x3600d88050f32)) (q (w 0x110c180805b00c9 0x4069824b01b2 0x640018733000e 0x164c30385cf001e) (w 0xab2002c0050023 0xcd4245851f16aa 0x1d643b2801106ae 0xb1c02285c707aa))) (q (q (w 0x614002828d05de 0xc00780170c0e 0x82414540118032 0x2c09d86a502a6) (w 0x181c0c283db004e 0x1d444388df105e 0x3412088050f32 0x279c00888df110e)) (q (w 0xa4c14782ef058e 0x17040c28005051a 0x406980d90c0e 0x1ccc00780170036) (w 0x173c00380190006 0x22002c0450b8e 0xb8406682ef053e 0x204a006c0170e66)))))) (q (q (q (q (q (w 0x4647587a702ce 0x271c17782dd0011 0x44002834b0546 0x34c0078017001a) (w 0xc39980070002 0xa460d40058032 0x2d0a006cbed0546 0x5e08384050042)) (q (w 0x2400b803f0095 0x3c1518bed001a 0x1ccc003800101a6 0x4a004c0190006) (w 0x6ba006c00701de 0x32a2009c1670632 0x4c4af8809055e 0xf845c4871316f6))) (q (q (w 0x1142e3808907de 0x6a009c607030a 0x233c08e88df004e 0x127c0098805110e) (w 0x4dc6698297008e 0x70c1778185058e 0xc0c1808035035a 0x3c2008405077a)) (q (w 0xd2c2e3800501b2 0x41c30380450012 0x406983c1001a 0x640018733000e) (w 0x4c01084048027 0x4e0068007020e 0x8ec2ce82cb04bd 0x221c00583e1051e)))) (q (q (q (w 0x171c41788df100a 0x2e402879900ea 0x26a00bc16702fd 0x231c596801d9866) (w 0x743cf401f8966 0x17d400f8167145e 0x37200ec6070966 0x259200fc28516d2)) (q (w 0x8c00f809d002e 0x1ce437086a50e26 0xf541f783db07c2 0x171c3998301003a) (w 0x101418180890696 0x3400480d9008a 0x4c00d8005051a 0xc39980070002))) (q (q (w 0x61400540138032 0xd2c068801b1226 0x4c47280450012 0x6400180050c0e) (w 0xec443400b8002 0x1ccc0978045005a 0x201446f882f001a 0x2c00d800511ca)) (q (w 0x221a009c0190006 0x1d44718c7d01f6 0x5e3cc801b1226 0x25f41818111080d) (w 0x5640ce803b06aa 0x3409780750446 0x221c3cc88df105e 0x5c009892911c2))))) (q (q (q (w 0x171c399800b100a 0x239400180450696 0x6c0048019000a 0xf5423d898c8027) (w 0x147c12a82e30e72 0x24dc3dd86270c4a 0xd2c2e380d90836 0x400680450012)) (q (w 0x6c0028089001e 0x4439982e10026 0x1c00c80030016 0x1e23d8c0a8003) (w 0xb8c3478965135d 0x6bc245848d0fa6 0x100420283bd0606 0x1ce43708b8908f6))) (q (q (w 0x164400383d507de 0x171c31386250a3e 0xec00680090696 0x14044879b0f1e) (w 0x4bc00081670f0e 0xb84009801b008a 0xc00580110e66 0x2c008841b0032)) (q (w 0x5400c80030e66 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h16 h43 h55 h95 h96 h97 h100 h108 h114
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3970 u43 43) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1115 82),(R (R (R Z2219 u108 108) u111 111) u123 123),(R u63 Z3138 63)⟩,⟨⟨Z318,(R Z4053 u93 93),Z318,Z318⟩,Z1361,(R u63 Z2396 63),Z3527⟩,⟨⟨(R Z612 u80 80),Z4160,(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),Z2700,Z3761⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2005 u111 111) u119 119),Z2938,Z3895⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3991,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1189,Z2300,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z395,Z4093,Z395,Z395⟩,(R u96 Z1438 96),Z2499,Z3577⟩,⟨Z638,(R u34 Z1810 34),Z2755,Z3800⟩,⟨Z938,Z2040,Z2990,Z3914⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4013,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1248,Z2337,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z440 65),(R Z4116 u43 43),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1470 u31 31),(R Z2615 u55 55),Z3632⟩,⟨Z715,Z1887,Z2794,Z3831⟩,⟨(R u82 Z1007 82),Z2083,(R Z3017 u114 114),Z3932⟩⟩,⟨⟨⟨Z277,(R Z4032 u87 87),Z277,Z277⟩,(R u82 Z1316 82),Z2367,Z3403⟩,⟨⟨Z512,Z4135,Z512,Z512⟩,(R u96 Z1542 96),Z2655,Z3686⟩,⟨(R u16 Z781 16),(R u98 Z1937 98),Z2898,Z3866⟩,⟨(R (R Z1071 u87 87) u93 93),(R Z2115 u97 97),Z3094,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3975 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1130,Z2235,Z3188⟩,⟨⟨Z330,(R Z4057 u93 93),Z330,Z330⟩,(R Z1366 u31 31),Z2446,Z3540⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4164,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R Z1768 u43 43),(R Z2722 u55 55),Z3771⟩,⟨(R u82 Z902 82),(R (R Z2010 u111 111) u119 119),(R (R Z2960 u123 123) u125 125),Z3899⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3996 u43 43),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1222 96),Z2320,(R u63 Z3232 63)⟩,⟨⟨(R Z403 u80 80),(R Z4103 u43 43),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1452,Z2525,Z3586⟩,⟨(R (R Z667 u79 79) u93 93),Z1854,Z2767,Z3806⟩,⟨(R (R Z965 u87 87) u91 91),Z2047,Z2995,Z3918⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4017 u87 87) u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1271,Z2343,Z3323⟩,⟨⟨(R u65 Z447 65),(R Z4121 u43 43),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1506,Z2623,Z3639⟩,⟨(R Z719 u80 80),Z1894,(R Z2802 u114 114),Z3837⟩,⟨(R u82 Z1011 82),Z2091,(R u63 Z3029 63),Z3937⟩⟩,⟨⟨⟨Z288,(R Z4038 u91 91),Z288,Z288⟩,(R u82 Z1325 82),Z2371,Z3463⟩,⟨⟨Z529,Z4139,Z529,Z529⟩,(R u96 (R u95 Z1633 95) 96),Z2665,Z3704⟩,⟨(R u16 Z788 16),(R u98 Z1944 98),(R (R Z2907 u119 119) u128 128),Z3875⟩,⟨(R u18 Z1081 18),(R u34 Z2128 34),(R (R Z3119 u123 123) u128 128),Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3979 u79 79),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1151 u31 31) u55 55),Z2242,Z3198⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R Z4062 u93 93),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,Z1402,Z2456,Z3547⟩,⟨Z624,Z1791,Z2733,Z3786⟩,⟨(R u82 Z910 82),Z2016,Z2965,Z3904⟩⟩,⟨⟨⟨Z175,Z4000,Z175,Z175⟩,(R u96 Z1226 96),(R (R Z2326 u111 111) u125 125),(R u63 Z3239 63)⟩,⟨⟨(R u1 Z417 1),Z4108,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1456,(R u34 (R u18 Z2551 18) 34),Z3594⟩,⟨(R u16 Z674 16),Z1868,Z2779,Z3813⟩,⟨(R u18 Z972 18),Z2057,Z3003,(R Z3922 u87 87)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4023 u43 43) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1288,Z2357,Z3328⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,Z1510,(R Z2643 u119 119),Z3651⟩,⟨(R Z723 u80 80),(R Z1903 u97 97),Z2870,Z3847⟩,⟨Z1025,Z2097,Z3073,Z3941⟩⟩,⟨⟨⟨Z300,(R Z4042 u91 91),Z300,Z300⟩,(R u82 Z1332 82),Z2377,Z3488⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4151,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R u34 (R u1 Z1663 1) 34),Z2678,Z3735⟩,⟨Z830,Z1955,(R Z2911 u128 128),Z3879⟩,⟨(R u18 Z1094 18),(R u98 Z2152 98),(R (R Z3123 u108 108) u128 128),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3983 u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,Z2285,Z3220⟩,⟨⟨Z382,(R Z4081 u43 43),Z382,Z382⟩,(R u96 Z1432 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3566⟩,⟨Z631,(R (R Z1796 u97 97) u100 100),(R (R Z2750 u119 119) u125 125),Z3792⟩,⟨Z926,Z2025,Z2972,Z3909⟩⟩,⟨⟨⟨Z194,Z4008,Z194,Z194⟩,Z1235,Z2330,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z426 1),Z4112,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1466,Z2594,Z3602⟩,⟨Z704,Z1880,Z2787,Z3826⟩,⟨(R u82 Z997 82),(R Z2062 u100 100),(R Z3012 u114 114),Z3928⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4028 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1303 18),Z2362,Z3337⟩,⟨⟨Z498,Z4130,Z498,Z498⟩,(R u96 Z1538 96),Z2647,Z3670⟩,⟨Z735,(R u34 Z1922 34),(R Z2881 u55 55),Z3858⟩,⟨Z1043,Z2106,Z3086,(R Z3945 u93 93)⟩⟩,⟨⟨⟨Z310,(R Z4047 u91 91),Z310,Z310⟩,Z1344,Z2381,Z3495⟩,⟨⟨Z593,Z4156,Z593,Z593⟩,(R u34 Z1720 34),(R Z2695 u114 114),Z3745⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1983 u55 55),Z2922,Z3883⟩,⟨(R u82 Z1108 82),(R Z2166 u108 108),(R u63 Z3128 63),(R (R Z3964 u79 79) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3971 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1120 82),(R (R Z2220 u108 108) u123 123),(R u63 Z3139 63)⟩,⟨⟨Z319,(R (R Z4054 u43 43) u93 93),Z319,Z319⟩,(R Z1362 u31 31),(R u63 Z2398 63),Z3536⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4161,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1746,Z2706,Z3762⟩,⟨(R u18 Z890 18),(R Z2006 u111 111),Z2946,Z3896⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3993,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1192,Z2302,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z398,Z4095,Z398,Z398⟩,(R u96 Z1439 96),Z2511,Z3578⟩,⟨Z651,(R u34 Z1811 34),Z2761,Z3801⟩,⟨Z941,Z2041,Z2991,Z3915⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4014,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1251,Z2339,Z3317⟩,⟨⟨(R u65 Z441 65),(R Z4118 u43 43),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1471 u31 31),(R Z2616 u55 55),Z3633⟩,⟨Z716,Z1888,Z2795,Z3832⟩,⟨(R u82 Z1008 82),(R Z2085 u43 43),(R u63 Z3019 63),Z3934⟩⟩,⟨⟨⟨Z281,(R Z4033 u87 87),Z281,Z281⟩,(R u82 Z1319 82),Z2368,Z3427⟩,⟨⟨Z515,Z4136,Z515,Z515⟩,Z1545,Z2656,Z3688⟩,⟨(R u16 Z782 16),(R u98 Z1938 98),Z2901,Z3868⟩,⟨(R (R Z1075 u87 87) u93 93),Z2117,Z3096,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3976 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1132,Z2236,Z3190⟩,⟨⟨Z333,(R Z4059 u93 93),Z333,Z333⟩,(R Z1367 u31 31),(R u16 Z2448 16),Z3542⟩,⟨⟨Z618,Z4165,Z618,Z618⟩,(R Z1770 u43 43),(R Z2724 u55 55),Z3773⟩,⟨(R u82 Z903 82),Z2011,(R (R Z2961 u123 123) u125 125),(R Z3900 u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3997,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1223 96),(R (R Z2323 u111 111) u125 125),(R u63 Z3233 63)⟩,⟨⟨(R Z404 u80 80),Z4104,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1453,(R (R Z2537 u97 97) u114 114),Z3589⟩,⟨(R (R Z668 u79 79) u93 93),Z1855,Z2768,Z3808⟩,⟨(R (R Z969 u87 87) u91 91),Z2051,Z2997,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4018 u87 87) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1282 u91 91) u93 93),Z2345,Z3324⟩,⟨⟨(R u65 Z449 65),(R Z4122 u43 43),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1507,Z2624,Z3641⟩,⟨(R Z720 u80 80),Z1898,(R Z2804 u114 114),Z3839⟩,⟨(R u82 Z1012 82),Z2093,(R u63 Z3031 63),Z3938⟩⟩,⟨⟨⟨Z293,(R (R Z4039 u43 43) u91 91),Z293,Z293⟩,(R u82 Z1328 82),Z2374,Z3464⟩,⟨⟨(R Z534 u43 43),Z4140,(R Z534 u43 43),(R Z534 u43 43)⟩,(R u96 (R u95 Z1634 95) 96),Z2670,Z3706⟩,⟨(R u16 Z790 16),(R u98 Z1948 98),(R Z2908 u119 119),Z3876⟩,⟨(R u18 Z1083 18),(R u34 Z2131 34),(R (R (R Z3120 u108 108) u123 123) u128 128),Z3957⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3980 u79 79),Z88,Z88⟩,(R (R Z1153 u31 31) u55 55),(R Z2247 u43 43),Z3199⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4063 u93 93),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,Z1403,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3551⟩,⟨Z626,Z1792,(R (R Z2747 u119 119) u125 125),Z3787⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2019,Z2966,Z3906⟩⟩,⟨⟨⟨Z184,Z4003,Z184,Z184⟩,Z1227,(R Z2327 u125 125),(R u63 Z3242 63)⟩,⟨⟨(R u1 Z421 1),Z4109,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1457,(R u34 (R u18 Z2557 18) 34),Z3595⟩,⟨(R u16 Z687 16),Z1874,Z2781,Z3816⟩,⟨(R u18 Z981 18),(R Z2058 u100 100),Z3004,(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4024 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1290 18),Z2358,Z3331⟩,⟨⟨Z486,Z4127,Z486,Z486⟩,Z1519,(R Z2644 u123 123),Z3661⟩,⟨(R u16 Z725 16),Z1905,Z2871,Z3848⟩,⟨Z1032,Z2100,Z3074,Z3942⟩⟩,⟨⟨⟨Z303,(R Z4044 u91 91),Z303,Z303⟩,(R u82 Z1334 82),Z2378,Z3489⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4153,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,(R u34 (R u1 Z1666 1) 34),Z2680,Z3738⟩,⟨(R u18 (R u1 Z833 1) 18),Z1958,Z2912,Z3880⟩,⟨Z1100,(R u98 Z2160 98),(R u63 Z3125 63),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z3984 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1185,Z2294,Z3221⟩,⟨⟨Z385,Z4083,Z385,Z385⟩,(R u96 Z1433 96),(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3572⟩,⟨Z632,(R u34 Z1800 34),(R Z2751 u125 125),Z3793⟩,⟨Z934,Z2028,Z2977,Z3910⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4010,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1236,Z2331,(R u63 Z3267 63)⟩,⟨⟨Z429,Z4113,Z429,Z429⟩,Z1467,Z2597,Z3603⟩,⟨Z705,Z1881,Z2788,Z3827⟩,⟨(R u82 Z998 82),(R Z2063 u100 100),(R Z3013 u114 114),(R Z3929 u43 43)⟩⟩,⟨⟨⟨Z244,(R Z4029 u87 87),Z244,Z244⟩,(R u18 Z1306 18),Z2363,Z3339⟩,⟨⟨(R Z506 u66 66),Z4131,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u96 Z1539 96),Z2652,Z3680⟩,⟨(R Z750 u31 31),(R u34 Z1923 34),(R Z2883 u55 55),Z3859⟩,⟨Z1046,Z2109,Z3087,Z3947⟩⟩,⟨⟨⟨Z314,(R Z4048 u91 91),Z314,Z314⟩,Z1355,(R u63 Z2385 63),Z3496⟩,⟨⟨Z594,Z4157,Z594,Z594⟩,(R u34 Z1723 34),(R (R Z2696 u100 100) u114 114),Z3756⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1984 u55 55),Z2933,Z3884⟩,⟨(R u82 Z1109 82),Z2211,(R u63 Z3135 63),(R (R Z3965 u79 79) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3972 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1121 82),(R (R (R Z2221 u108 108) u111 111) u123 123),(R u63 Z3140 63)⟩,⟨⟨Z320,(R Z4055 u93 93),Z320,Z320⟩,(R Z1363 u31 31),(R u63 Z2402 63),Z3538⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4162,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1752,Z2710,Z3763⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2008 u111 111) u119 119),Z2947,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3994,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1203 u32 32),Z2307,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z400 u80 80),Z4097,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1440,Z2512,Z3579⟩,⟨Z653,(R u34 Z1813 34),Z2762,Z3803⟩,⟨Z953,Z2045,Z2992,Z3916⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4015,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1259,Z2341,Z3318⟩,⟨⟨(R u65 Z443 65),(R Z4119 u43 43),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1473 u31 31),(R Z2619 u55 55),Z3635⟩,⟨Z717,Z1892,Z2799,Z3833⟩,⟨(R u82 Z1009 82),(R Z2086 u43 43),(R u63 Z3023 63),Z3935⟩⟩,⟨⟨⟨Z282,(R (R Z4034 u91 91) u93 93),Z282,Z282⟩,(R u82 Z1322 82),Z2369,Z3428⟩,⟨⟨Z518,Z4137,Z518,Z518⟩,Z1546,Z2657,Z3697⟩,⟨(R u16 Z784 16),(R u98 Z1942 98),Z2904,Z3873⟩,⟨Z1076,(R u34 Z2119 34),Z3112,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3977 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1135,Z2240,Z3194⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z4060 u93 93),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,Z1394,(R u16 Z2450 16),Z3543⟩,⟨⟨Z621,Z4166,Z621,Z621⟩,Z1789,(R Z2726 u55 55),Z3774⟩,⟨(R u82 Z906 82),Z2013,(R Z2962 u123 123),(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1224,(R Z2324 u111 111),(R u63 Z3235 63)⟩,⟨⟨(R Z405 u80 80),Z4105,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1454,(R (R Z2538 u97 97) u114 114),Z3591⟩,⟨(R (R Z670 u79 79) u93 93),Z1866,Z2776,Z3809⟩,⟨Z970,Z2052,Z2998,Z3920⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4020 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1283 u91 91) u93 93),Z2354,Z3325⟩,⟨⟨(R u65 Z450 65),(R Z4123 u43 43),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1508,(R (R Z2641 u119 119) u123 123),Z3642⟩,⟨(R Z721 u80 80),(R Z1900 u97 97),(R Z2805 u114 114),Z3840⟩,⟨Z1021,Z2094,(R u63 Z3036 63),Z3939⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4040 u91 91),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1329 82),Z2375,Z3465⟩,⟨⟨Z542,Z4143,Z542,Z542⟩,(R u96 (R u95 Z1637 95) 96),Z2671,Z3725⟩,⟨(R u16 Z792 16),(R u98 Z1949 98),(R (R Z2909 u119 119) u128 128),Z3877⟩,⟨(R u18 Z1087 18),(R u98 Z2148 98),(R (R Z3121 u108 108) u123 123),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3981 u87 87),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1154 u31 31) u55 55),Z2276,Z3200⟩,⟨⟨(R u16 Z361 16),(R Z4064 u93 93),(R u16 Z361 16),(R u16 Z361 16)⟩,Z1404,(R (R (R Z2483 u80 80) u108 108) u111 111),Z3553⟩,⟨Z628,(R (R Z1794 u97 97) u100 100),(R (R Z2748 u119 119) u125 125),Z3789⟩,⟨Z917,Z2020,Z2968,(R Z3907 u43 43)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4006,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u96 Z1228 96),(R (R Z2328 u111 111) u125 125),(R u63 (R (R Z3247 u31 31) u55 55) 63)⟩,⟨⟨(R u1 Z423 1),Z4110,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1464,(R u34 (R u18 Z2560 18) 34),Z3596⟩,⟨Z702,Z1875,Z2782,Z3817⟩,⟨(R u18 Z983 18),(R Z2059 u100 100),Z3007,(R Z3924 u93 93)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4025 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1293 18),Z2359,Z3333⟩,⟨⟨Z489,Z4128,Z489,Z489⟩,(R Z1521 u32 32),(R (R Z2645 u119 119) u123 123),Z3665⟩,⟨(R u16 Z726 16),(R u34 Z1910 34),Z2872,Z3849⟩,⟨Z1037,Z2102,Z3079,(R Z3943 u87 87)⟩⟩,⟨⟨⟨Z308,(R Z4045 u91 91),Z308,Z308⟩,Z1337,Z2379,Z3491⟩,⟨⟨(R u16 Z571 16),Z4154,(R u16 Z571 16),(R u16 Z571 16)⟩,(R u34 (R u1 Z1668 1) 34),Z2682,Z3739⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1979 u55 55),Z2914,Z3881⟩,⟨(R u82 Z1103 82),(R u98 Z2161 98),(R u63 Z3126 63),(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z3985 u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1186,Z2297,Z3222⟩,⟨⟨Z389,Z4085,Z389,Z389⟩,Z1436,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3574⟩,⟨Z634,(R u34 Z1801 34),(R (R Z2752 u119 119) u125 125),Z3794⟩,⟨Z935,Z2031,Z2978,Z3912⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4011,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1242,Z2332,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z434 65),(R Z4114 u43 43),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1468 u31 31),Z2598,Z3613⟩,⟨Z707,Z1882,Z2789,Z3829⟩,⟨(R u82 Z999 82),Z2064,(R Z3015 u114 114),Z3930⟩⟩,⟨⟨⟨Z275,(R Z4030 u87 87),Z275,Z275⟩,(R u18 Z1308 18),Z2364,Z3341⟩,⟨⟨(R Z509 u66 66),Z4132,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u96 Z1540 96),Z2653,Z3682⟩,⟨(R u16 Z778 16),(R u98 Z1932 98),(R Z2884 u55 55),Z3860⟩,⟨Z1059,(R Z2112 u97 97),Z3092,Z3949⟩⟩,⟨⟨⟨Z316,(R Z4049 u91 91),Z316,Z316⟩,Z1356,(R u63 Z2390 63),Z3500⟩,⟨⟨Z599,Z4158,Z599,Z599⟩,(R u34 (R Z1729 u2 2) 34),(R (R Z2697 u100 100) u114 114),Z3758⟩,⟨(R u82 (R u65 Z862 65) 82),Z1985,Z2934,Z3885⟩,⟨(R u82 Z1113 82),(R (R (R Z2217 u108 108) u111 111) u123 123),(R u63 Z3136 63),(R Z3967 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3973 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1126,(R (R Z2222 u111 111) u123 123),Z3177⟩,⟨⟨Z322,(R Z4056 u93 93),Z322,Z322⟩,(R Z1364 u31 31),Z2435,Z3539⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4163,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1765,(R Z2721 u55 55),Z3765⟩,⟨(R u82 Z901 82),(R (R Z2009 u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z3898⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3995 u43 43),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1208 u32 32),Z2309,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z401 u80 80),Z4101,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1444 u91 91),Z2513,Z3585⟩,⟨(R (R Z665 u79 79) u93 93),Z1852,Z2763,Z3805⟩,⟨(R (R Z964 u87 87) u91 91),Z2046,Z2994,Z3917⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4016,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1260,Z2342,Z3319⟩,⟨⟨(R u65 Z446 65),(R Z4120 u43 43),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1500,(R Z2620 u55 55),Z3637⟩,⟨(R Z718 u80 80),Z1893,(R Z2800 u114 114),Z3835⟩,⟨(R u82 Z1010 82),(R Z2088 u43 43),(R u63 Z3025 63),Z3936⟩⟩,⟨⟨⟨Z287,(R Z4036 u91 91),Z287,Z287⟩,(R u82 Z1323 82),Z2370,Z3462⟩,⟨⟨Z524,Z4138,Z524,Z524⟩,(R Z1551 u93 93),Z2664,Z3703⟩,⟨(R u16 Z786 16),(R u98 Z1943 98),(R (R Z2906 u119 119) u128 128),Z3874⟩,⟨(R u18 Z1077 18),(R u34 Z2125 34),(R (R (R Z3118 u108 108) u123 123) u128 128),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3978 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1141,Z2241,Z3195⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R Z4061 u93 93),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,Z1398,(R u16 Z2453 16),Z3546⟩,⟨⟨Z622,Z4167,Z622,Z622⟩,Z1790,Z2732,Z3784⟩,⟨(R u82 Z907 82),Z2014,(R (R Z2964 u123 123) u125 125),(R Z3902 u93 93)⟩⟩,⟨⟨⟨Z172,Z3999,Z172,Z172⟩,(R u96 Z1225 96),(R (R Z2325 u111 111) u125 125),(R u63 Z3237 63)⟩,⟨⟨Z406,Z4106,Z406,Z406⟩,Z1455,(R (R Z2539 u97 97) u114 114),Z3593⟩,⟨Z671,Z1867,Z2778,Z3810⟩,⟨(R u18 Z971 18),Z2053,Z3001,Z3921⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4022 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1287 u91 91) u93 93),Z2356,Z3327⟩,⟨⟨(R u65 Z452 65),Z4124,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1509,(R (R Z2642 u119 119) u123 123),Z3644⟩,⟨Z722,(R Z1901 u97 97),Z2859,Z3841⟩,⟨Z1023,Z2096,Z3071,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4041 u91 91),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1331 82),Z2376,Z3467⟩,⟨⟨Z547,Z4147,Z547,Z547⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2673,Z3733⟩,⟨(R u16 Z795 16),(R u98 Z1950 98),(R (R Z2910 u119 119) u128 128),Z3878⟩,⟨(R u18 Z1089 18),(R u98 Z2151 98),(R (R (R Z3122 u108 108) u123 123) u128 128),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3982 u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1155 u31 31) u55 55),Z2281,Z3201⟩,⟨⟨Z380,Z4079,Z380,Z380⟩,(R Z1420 u32 32),(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3559⟩,⟨Z630,(R (R Z1795 u97 97) u100 100),(R Z2749 u119 119),Z3791⟩,⟨Z922,Z2021,Z2969,Z3908⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4007,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R Z1231 u87 87),Z2329,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z424 1),Z4111,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1465,(R u34 (R u18 Z2561 18) 34),Z3601⟩,⟨Z703,Z1877,Z2783,Z3823⟩,⟨(R u18 Z985 18),(R Z2060 u100 100),Z3010,Z3926⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4026 u87 87),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1299 18),Z2361,Z3335⟩,⟨⟨Z497,Z4129,Z497,Z497⟩,(R Z1526 u32 32),(R (R Z2646 u119 119) u123 123),Z3668⟩,⟨(R u16 Z729 16),(R u34 Z1911 34),(R Z2880 u55 55),Z3854⟩,⟨Z1038,Z2103,Z3085,(R Z3944 u91 91)⟩⟩,⟨⟨⟨Z309,(R Z4046 u91 91),Z309,Z309⟩,Z1343,Z2380,Z3493⟩,⟨⟨(R u16 Z572 16),Z4155,(R u16 Z572 16),(R u16 Z572 16)⟩,(R u34 (R u1 Z1669 1) 34),Z2691,Z3741⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1982 u55 55),Z2920,Z3882⟩,⟨(R u82 Z1107 82),(R u98 Z2163 98),(R u63 Z3127 63),(R (R Z3963 u79 79) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z3986 u93 93),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1188,Z2299,Z3223⟩,⟨⟨Z391,Z4091,Z391,Z391⟩,(R u96 Z1437 96),Z2488,Z3575⟩,⟨Z637,(R u34 Z1802 34),Z2753,Z3799⟩,⟨Z937,Z2039,Z2989,Z3913⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4012,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1247,Z2333,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z437 65),(R Z4115 u43 43),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1469 u31 31),Z2608,Z3620⟩,⟨Z714,Z1886,Z2793,Z3830⟩,⟨(R u82 Z1000 82),Z2070,(R Z3016 u114 114),Z3931⟩⟩,⟨⟨⟨Z276,(R Z4031 u87 87),Z276,Z276⟩,Z1311,Z2365,Z3390⟩,⟨⟨(R Z510 u66 66),Z4133,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u96 Z1541 96),Z2654,Z3684⟩,⟨(R u16 Z779 16),(R u98 Z1936 98),Z2897,Z3861⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z2114 u97 97),Z3093,(R Z3950 u43 43)⟩⟩,⟨⟨⟨Z317,(R Z4051 u93 93),Z317,Z317⟩,Z1357,(R u63 Z2392 63),Z3525⟩,⟨⟨Z605,Z4159,Z605,Z605⟩,(R u98 Z1739 98),(R (R Z2699 u100 100) u114 114),Z3759⟩,⟨(R u82 (R u65 Z864 65) 82),Z1991,Z2935,Z3886⟩,⟨(R u82 Z1114 82),(R (R Z2218 u108 108) u111 111),(R u63 Z3137 63),(R Z3969 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
