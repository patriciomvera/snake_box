import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1763603 : Store4 := (node (node (node (node (node (lf 90119) (lf 7449960495) (lf 90119) (lf 90119)) (node (lf 102815008776331) (lf 3359031) (lf 102815008776331) (lf 102815008776331)) (node (lf 62125695688721) (lf 102265185058846) (lf 62125695688721) (lf 62125695688721)) (lf 114363102445710)) (node (node (lf 13624500363) (lf 1693423836420833336) (lf 13624500363) (lf 13624500363)) (node (lf 10671571086) (lf 3457359) (lf 10671571086) (lf 10671571086)) (node (lf 532537) (lf 1523770) (lf 532537) (lf 532537)) (lf 53332287332377)) (node (node (lf 1187857) (lf 909407) (lf 1187857) (lf 1187857)) (node (lf 6510092305) (lf 3391859) (lf 6510092305) (lf 6510092305)) (node (lf 139101174472861) (lf 128657893703776) (lf 139101174472861) (lf 139101174472861)) (lf 139103053766813)) (node (node (lf 10671562903) (lf 3449251) (lf 10671562903) (lf 10671562903)) (node (lf 7315234859) (lf 86871082516496) (lf 7315234859) (lf 7315234859)) (lf 1468216364308684806) (lf 1612349146718289990))) (node (node (node (lf 9799024774) (lf 111225898279995991999184976) (lf 9799024774) (lf 9799024774)) (node (lf 8043618171440365453450) (lf 3359035) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105564995960976) (lf 123155906297886) (lf 105564995960976) (lf 105564995960976)) (lf 132506252353743)) (node (node (lf 43433863667727) (lf 1007723) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362330141) (lf 3359079) (lf 4362330141) (lf 4362330141)) (node (lf 94905178124558541550600218) (lf 1572928) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 104576584825608357357895706)) (node (node (lf 5570453523) (lf 8658067569) (lf 5570453523) (lf 5570453523)) (node (lf 385063) (lf 3424633) (lf 385063) (lf 385063)) (node (lf 532543) (lf 2064508) (lf 532543) (lf 532543)) (lf 6510338139)) (node (node (lf 972861642219094152) (lf 3383707) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 91277957943850287122137102) (lf 1179664) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 58829040082955) (lf 860233))) (node (node (node (lf 10134610055) (lf 16174940336) (lf 10134610055) (lf 10134610055)) (node (lf 121508719730843) (lf 3522875) (lf 121508719730843) (lf 121508719730843)) (node (lf 483379) (lf 113261375242286) (lf 483379) (lf 483379)) (lf 1728595)) (node (node (lf 96217938927759) (lf 8255135803) (lf 96217938927759) (lf 96217938927759)) (node (lf 6510092319) (lf 3391851) (lf 6510092319) (lf 6510092319)) (node (lf 103366643761306) (lf 1687630) (lf 103366643761306) (lf 103366643761306)) (lf 120410617757850)) (node (node (lf 12013723795) (lf 1056833) (lf 12013723795) (lf 12013723795)) (node (lf 58827831894059) (lf 3391869) (lf 58827831894059) (lf 58827831894059)) (lf 1581121) (lf 6376087583)) (node (node (lf 50031738740763) (lf 3309861) (lf 50031738740763) (lf 50031738740763)) (node (lf 96768768688270) (lf 123155503644696) (lf 96768768688270) (lf 96768768688270)) (lf 119860593516682) (lf 1925322))) (node (node (node (lf 11476787339) (lf 1024117) (lf 11476787339) (lf 11476787339)) (node (lf 87421577519247) (lf 3342661) (lf 87421577519247) (lf 87421577519247)) (node (lf 1396149973103820822) (lf 105565599039546) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 1777815)) (node (node (lf 96217938911367) (lf 2072796) (lf 96217938911367) (lf 96217938911367)) (node (lf 6509797393) (lf 3441009) (lf 6509797393) (lf 6509797393)) (node (lf 68723570860061) (lf 1785946) (lf 68723570860061) (lf 68723570860061)) (lf 68725987057741)) (node (node (lf 10256524826167014998022) (lf 3219847) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 129205167022219) (lf 3408255) (lf 129205167022219) (lf 129205167022219)) (lf 12953518256) (lf 15101296856)) (node (node (lf 120407194837147) (lf 3408175) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737416622125) (lf 123155772080156) (lf 35737416622125) (lf 35737416622125)) (lf 52232104534087) (lf 925807)))) (node (node (node (node (lf 155659) (lf 909391) (lf 155659) (lf 155659)) (node (lf 120407194820747) (lf 3408183) (lf 120407194820747) (lf 120407194820747)) (node (lf 62126769446929) (lf 105563719991326) (lf 62126769446929) (lf 62126769446929)) (lf 113813011087502)) (node (node (lf 1171471) (lf 1024123) (lf 1171471) (lf 1171471)) (node (lf 10671538318) (lf 3391835) (lf 10671538318) (lf 10671538318)) (node (lf 466969) (lf 128655343566906) (lf 466969) (lf 466969)) (lf 6510288921)) (node (node (lf 97316511015049) (lf 778303) (lf 97316511015049) (lf 97316511015049)) (node (lf 160532187676712) (lf 3424627) (lf 160532187676712) (lf 160532187676712)) (node (lf 105565801365660) (lf 138553498501216) (lf 105565801365660) (lf 105565801365660)) (lf 139103322218653)) (node (node (lf 10671546515) (lf 3482023) (lf 10671546515) (lf 10671546515)) (node (lf 1433647) (lf 102264245534736) (lf 1433647) (lf 1433647)) (lf 13893165191) (lf 1612349146718289958))) (node (node (node (lf 1105927) (lf 111225898279995991730552880) (lf 1105927) (lf 1105927)) (node (lf 1286173) (lf 3391803) (lf 1286173) (lf 1286173)) (node (lf 131953275027600) (lf 1294366) (lf 131953275027600) (lf 131953275027600)) (lf 123709085573265)) (node (node (lf 87420906365067) (lf 1007707) (lf 87420906365067) (lf 87420906365067)) (node (lf 6509813789) (lf 3424615) (lf 6509813789) (lf 6509813789)) (node (lf 94905178124557991190806554) (lf 128655746220096) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 121510733373595)) (node (node (lf 10403094675) (lf 8658067553) (lf 10403094675) (lf 10403094675)) (node (lf 1368198) (lf 3449251) (lf 1368198) (lf 1368198)) (lf 516155) (lf 6510338127)) (node (node (lf 1269787) (lf 3277079) (lf 1269787) (lf 1269787)) (node (lf 91277957943849737030778894) (lf 86871619387416) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 58829979639883) (lf 860201))) (node (node (node (lf 11208351879) (lf 1666398940121808978) (lf 11208351879) (lf 11208351879)) (node (lf 990895282651873428) (lf 3522881) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 417811) (lf 119858445107246) (lf 417811) (lf 417811)) (lf 14698569875)) (node (node (lf 113810124972175) (lf 114852675792889672658419804) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362313753) (lf 3457387) (lf 4362313753) (lf 4362313753)) (node (lf 102816283967642) (lf 128656685744206) (lf 102816283967642) (lf 102816283967642)) (lf 1810525)) (node (node (lf 10201768082) (lf 3162371) (lf 10201768082) (lf 10201768082)) (node (lf 58827026554891) (lf 3416479) (lf 58827026554891) (lf 58827026554891)) (lf 96718788228421268288241712) (lf 6375989279)) (node (node (lf 87421711769747) (lf 3326245) (lf 87421711769747) (lf 87421711769747)) (node (lf 96768768655502) (lf 1245208) (lf 96768768655502) (lf 96768768655502)) (lf 128656686538890) (lf 1925290))) (node (node (node (lf 13624270987) (lf 958549) (lf 13624270987) (lf 13624270987)) (node (lf 87421510402190) (lf 3162439) (lf 87421510402190) (lf 87421510402190)) (node (lf 1396149973103722518) (lf 113262180548666) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1728663)) (node (node (lf 113810124955783) (lf 2072764) (lf 113810124955783) (lf 113810124955783)) (node (lf 6510092317) (lf 3457393) (lf 6510092317) (lf 6510092317)) (node (lf 106115557187741) (lf 128657491050586) (lf 106115557187741) (lf 106115557187741)) (lf 68725987057693)) (node (node (lf 87421443301523) (lf 3285391) (lf 87421443301523) (lf 87421443301523)) (node (lf 102266259726474) (lf 3441023) (lf 102266259726474) (lf 102266259726474)) (lf 178126521466952) (lf 15101296848)) (node (node (lf 120409073885339) (lf 3440943) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737416622121) (lf 1277980) (lf 35737416622121) (lf 35737416622121)) (lf 100949364644900102929465358) (lf 7584210991)))) (node (node (node (node (lf 141838208024582) (lf 909359) (lf 141838208024582) (lf 141838208024582)) (node (lf 120409073901723) (lf 3424567) (lf 120409073901723) (lf 120409073901723)) (node (lf 132504104607919) (lf 113260301500446) (lf 132504104607919) (lf 132504104607919)) (lf 1712209)) (node (node (lf 43432789811215) (lf 8389615723) (lf 43432789811215) (lf 43432789811215)) (node (lf 87421510402190) (lf 3490139) (lf 87421510402190) (lf 87421510402190)) (node (lf 1515672) (lf 119859653066816) (lf 1515672) (lf 1515672)) (lf 15101272217)) (node (node (lf 114908697059465) (lf 14093889000143992897598) (lf 114908697059465) (lf 114908697059465)) (node (lf 1368103) (lf 3375481) (lf 1368103) (lf 1368103)) (node (lf 138551351550138) (lf 1917034) (lf 138551351550138) (lf 138551351550138)) (lf 123160135155868)) (node (node (lf 10671546503) (lf 3514795) (lf 10671546503) (lf 10671546503)) (node (lf 91277957943850287122169894) (lf 119856431841296) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7047028807) (lf 1612349146315407398))) (node (node (node (lf 4764917767) (lf 1974480) (lf 4764917767) (lf 4764917767)) (node (lf 103914386186389) (lf 3440955) (lf 103914386186389) (lf 103914386186389)) (node (lf 1466419) (lf 128653464518686) (lf 1466419) (lf 1466419)) (lf 132506252353681)) (node (node (lf 87420906365063) (lf 1007675) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362330129) (lf 3457383) (lf 4362330129) (lf 4362330129)) (node (lf 103916399583387) (lf 119860592590926) (lf 103916399583387) (lf 103916399583387)) (lf 120960977617098)) (node (node (lf 14161191059) (lf 1056881) (lf 14161191059) (lf 14161191059)) (node (lf 1400875) (lf 3187075) (lf 1400875) (lf 1400875)) (lf 516143) (lf 6510338079)) (node (node (lf 50029859676187) (lf 3293463) (lf 50029859676187) (lf 50029859676187)) (node (lf 97318524510351) (lf 113259898847256) (lf 97318524510351) (lf 97318524510351)) (lf 129207314800843) (lf 109412288176133265261609034))) (node (node (node (lf 9664798854) (lf 1666398940121808946) (lf 9664798854) (lf 9664798854)) (node (lf 1302559) (lf 3547567) (lf 1302559) (lf 1302559)) (node (lf 1466514) (lf 123156980039726) (lf 1466514) (lf 1466514)) (lf 1777875)) (node (node (lf 96217938911371) (lf 114852675792889672658419772) (lf 96217938911371) (lf 96217938911371)) (node (lf 6509797401) (lf 3375473) (lf 6509797401) (lf 6509797401)) (node (lf 1548349) (lf 138552290541646) (lf 1548349) (lf 1548349)) (lf 68725987057755)) (node (node (lf 10470203538) (lf 3187075) (lf 10470203538) (lf 10470203538)) (node (lf 10994736881380184383498) (lf 3359103) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 12953551032) (lf 6510321753)) (node (node (lf 87421711769739) (lf 3162411) (lf 87421711769739) (lf 87421711769739)) (node (lf 96218677297294) (lf 113260167282716) (lf 96218677297294) (lf 96218677297294)) (lf 128657491845258) (lf 68727060930667))) (node (node (node (lf 11476885643) (lf 1693423836420964440) (lf 11476885643) (lf 11476885643)) (node (lf 87421510402190) (lf 3211591) (lf 87421510402190) (lf 87421510402190)) (node (lf 1515577) (lf 119859250413626) (lf 1515577) (lf 1515577)) (lf 1630359)) (node (node (lf 113811198828687) (lf 1056863) (lf 113811198828687) (lf 113811198828687)) (node (lf 4362280977) (lf 3482023) (lf 4362280977) (lf 4362280977)) (node (lf 139101174472891) (lf 138553095848026) (lf 139101174472891) (lf 139101174472891)) (lf 139103322218715)) (node (node (lf 10268893331) (lf 3350935) (lf 10268893331) (lf 10268893331)) (node (lf 128654538793098) (lf 3473791) (lf 128654538793098) (lf 128654538793098)) (lf 1630279) (lf 15101264080)) (node (node (lf 102815008776339) (lf 3457327) (lf 102815008776339) (lf 102815008776339)) (node (lf 26941189333009) (lf 128653330300956) (lf 26941189333009) (lf 26941189333009)) (lf 114912858300559) (lf 909419)))) (node (node (node (node (lf 1204359) (lf 1974385) (lf 1204359) (lf 1204359)) (node (lf 120409073868947) (lf 3522871) (lf 120409073868947) (lf 120409073868947)) (node (lf 132504104607889) (lf 119857371365406) (lf 132504104607889) (lf 132504104607889)) (lf 53331750412305)) (node (node (lf 43433863553039) (lf 8389615707) (lf 43433863553039) (lf 43433863553039)) (node (lf 2080612369) (lf 3318163) (lf 2080612369) (lf 2080612369)) (node (lf 94905178124558541550665754) (lf 123158187999296) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 52233044189211)) (node (node (lf 114910844559503) (lf 1056893) (lf 114910844559503) (lf 114910844559503)) (node (lf 335911) (lf 3408249) (lf 335911) (lf 335911)) (node (lf 138551150198940) (lf 1966192) (lf 138551150198940) (lf 138551150198940)) (lf 138553499295900)) (node (node (lf 828746454143238280) (lf 3547567) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 91277957943850287122169870) (lf 123154966773776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1663051) (lf 925801))) (node (node (node (lf 9597689991) (lf 1974448) (lf 9597689991) (lf 9597689991)) (node (lf 121506572230805) (lf 3506491) (lf 121506572230805) (lf 121506572230805)) (node (lf 434227) (lf 138549069316126) (lf 434227) (lf 434227)) (lf 131955422773392)) (node (node (lf 113809185431687) (lf 8255266907) (lf 113809185431687) (lf 113809185431687)) (node (lf 6509813777) (lf 3359083) (lf 6509813777) (lf 6509813777)) (node (lf 103366643826842) (lf 123159127523406) (lf 103366643826842) (lf 103366643826842)) (lf 120960977617050)) (node (node (lf 10403111059) (lf 1056865) (lf 10403111059) (lf 10403111059)) (node (lf 58827026571307) (lf 3375485) (lf 58827026571307) (lf 58827026571307)) (lf 516127) (lf 6376087631)) (node (node (lf 50031738724379) (lf 3178789) (lf 50031738724379) (lf 50031738724379)) (node (lf 96768768688294) (lf 119856968712216) (lf 96768768688294) (lf 96768768688294)) (lf 129206509461643) (lf 109412288176132714901618730))) (node (node (node (lf 10403045515) (lf 1666398940121677874) (lf 10403045515) (lf 10403045515)) (node (lf 2080595991) (lf 3178821) (lf 2080595991) (lf 2080595991)) (node (lf 1396149973103820838) (lf 1425454) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 14564253847)) (node (node (lf 113810124955787) (lf 114852675792889672658288700) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362313745) (lf 3408241) (lf 4362313745) (lf 4362313745)) (node (lf 68723839311931) (lf 123159932829786) (lf 68723839311931) (lf 68723839311931)) (lf 68725987057749)) (node (node (lf 1237015) (lf 3195139) (lf 1237015) (lf 1237015)) (node (lf 129205167055019) (lf 3383707) (lf 129205167055019) (lf 129205167055019)) (lf 12953551024) (lf 123709890961617)) (node (node (lf 102815008792731) (lf 3359023) (lf 102815008792731) (lf 102815008792731)) (node (lf 1450033) (lf 119857237147676) (lf 1450033) (lf 1450033)) (lf 1695823) (lf 7584211051))) (node (node (node (lf 13624369291) (lf 1693423836420964408) (lf 13624369291) (lf 13624369291)) (node (lf 10671571094) (lf 3260743) (lf 10671571094) (lf 10671571094)) (node (lf 466997) (lf 123157785346106) (lf 466997) (lf 466997)) (lf 1777753)) (node (node (lf 6420178585566483398790) (lf 1007711) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6510092313) (lf 3359091) (lf 6510092313) (lf 6510092313)) (node (lf 139100906021021) (lf 1835104) (lf 139100906021021) (lf 139100906021021)) (lf 123709890977949)) (node (node (lf 87421443301511) (lf 3416479) (lf 87421443301511) (lf 87421443301511)) (node (lf 128655344099466) (lf 3539327) (lf 128655344099466) (lf 128655344099466)) (lf 5302181895) (lf 876643)) (node (node (lf 120407194820755) (lf 3522863) (lf 120407194820755) (lf 120407194820755)) (node (lf 62126769446959) (lf 131951865233436) (lf 62126769446959) (lf 62126769446959)) (lf 114363102478534) (lf 7449960527)))))
set_option maxRecDepth 65536 in
private def p1763603 : Prog := (q (q (q (q (q (q (q (q (w 0x9ea1a5c2d70551 0x99c149434d8596 0xd3e16582c88527 0xae616482cb0571) (w 0xb52164c1e70439 0xd2c16242d585ae 0x7e40f382c903c2 0xd4603080a28697)) (q (w 0xab60f282630559 0x7e412282d50589 0xb5c15a42d58592 0x39606480e4856b) (w 0xc1a1a9c05f0145 0xc221aac1c9039a 0xd561aa833703a2 0x45a073c0d101cd))) (q (q (w 0xad415443578242 0xad60c4820c8553 0x2821acc061013d 0x184034435b807a) (w 0x9a41674069834a 0xa8615e82a086bb 0x9961528265051d 0xa620a3c14702a9)) (q (w 0x976139815b04ba 0xcb2139c2db0489 0xcb2147c313007a 0xcba14cc009006e) (w 0xc52152c009006e 0xce216dc32f007a 0xcf21afc33f0392 0xb7219ec3430392)))) (q (q (q (w 0x9f6122827d057a 0x99c13f436181d2 0xd8e16982d084ff 0x27a1b2c223046d) (w 0xdc004436780b6 0xdc01a831086d3 0x20403e800886d7 0xdbe03f809e86db)) (q (w 0xa12151c2d30545 0xaa4105434d869a 0x12c04780548553 0xdc60ef830c811f) (w 0xdce18581cd067d 0xaba131c2630575 0xb0a157c2c505ae 0x5d40c142bb8596))) (q (q (w 0x5cc0d842d782c6 0x38c147803d06eb 0xde6031809e86ef 0xdee16082d30505) (w 0x85411b835d057d 0x8fc11e81110272 0x58e0b1818286bb 0xda21bec1bb06b9)) (q (w 0x6ba1b4c3730076 0x71e03f8193038e 0xd7418e807d013d 0xbdc10c81df0376) (w 0xcfc0e481c70676 0x71e1b9836900c6 0x18c0e38073013d 0x5ca0e3c37306d2))))) (q (q (q (q (w 0x21409981b10032 0x43408881910636 0xcc21aec2150426 0x71e19f81cb038e) (w 0x1941b4c0630011 0x20c032800886ff 0x13e05180a1009e 0xb1a1c0c373038e)) (q (w 0x1941b642c786c6 0xc741c1c0a30142 0x9a415f82150222 0xe160d18221058a) (w 0x77c10c835105de 0x8f40e383810676 0xcfc0e4811d047e 0x18c1b741c786e6))) (q (q (w 0xec1c0c00906df 0x13c1c4c037070f 0x72c0e3833d066a 0x45a0e3c373067e) (w 0x44406880eb069a 0x4ca1a6c2430482 0xdc01d836d01ba 0x4cc00c80dc8717)) (q (w 0xcbc0e7833681bb 0x3741c58085071b 0x9bc1668252871f 0x33c06980c3000a) (w 0xbc05382e6819f 0x21c19782f90012 0xc241aa81d300f6 0xc7c06e8017071e)))) (q (q (q (w 0x4340718023069a 0x68410d822080f7 0x34c0f7816902b6 0x95c135800500b2) (w 0x95412c825b052e 0x58414d829d053e 0x78c0f28165001a 0xac414282ab0236)) (q (w 0x9a412f8261058a 0x8f413b827904f6 0x72c1218241047e 0xb8a002c1df039a) (w 0x3618d83010066 0x2141b6802d05c9 0x21c0178008814f 0x29c1aa830505c2))) (q (q (w 0x7240068133002e 0x33a006c1cd0396 0x2e071803f0016 0x2c04281590649) (w 0x3340868133002e 0xc741c483008017 0x7340e581c90636 0x30407e800b005f)) (q (w 0x33407b800d0082 0x43c00280eb01d2 0x90c120834d0226 0x7240868023038e) (w 0xe2c191400580f6 0x7340888333061a 0x38c00283410396 0x68c1104005821a)))))) (q (q (q (q (q (w 0x454028809e8017 0x3601d836d0266 0xcb410c81df06b9 0xb0411f800d066a) (w 0x724066828304be 0x9ec075833f0396 0x1408b828504c2 0x3601182410486)) (q (w 0x72419983890675 0x3401740418396 0x9ec075804101a2 0x1408b828504c2) (w 0xcfc01182410486 0xdc410c8214801b 0xcfc0e6800d061e 0x45c141825f0582))) (q (q (w 0x16121823f000a 0xdd2006c2d30581 0xcdc004807f0326 0x5dc0e780350072) (w 0xdda03dc2db062a 0xe4004807f0326 0x21e1b5828f0622 0x72c147836b070e)) (q (w 0x29e1b9807b0392 0xdec08c4005800a 0x34e121823f042a 0x1600280c9014d) (w 0x29e08c8057013d 0x3a61ac812305e1 0xc1207ec03d06e5 0x38c07e8087810e)))) (q (q (q (w 0x3f60e681cb0392 0x12c0ac804300cd 0xbac01f800900ba 0x2201fc0170606) (w 0xfe00b803f00fe 0xec017837d05e9 0xbe0e5808500f2 0x10e0aa808d00cd)) (q (w 0xbac021805500cd 0x3c008802f0606 0x7340e3803f000e 0x1409180fd0242) (w 0x54033402f867e 0xec01980090096 0xc1c19682ef0132 0x7240e38017005e))) (q (q (w 0x48c19f81cd0396 0xd64176402f800a 0xfe1bc8009006e 0x27c1b9404386e6) (w 0x72c01780430022 0x77c0028123067e 0xbe1c48334800b 0x72c002833d061e)) (q (w 0xcf2002c33f039a 0x484195402f805e 0xcec1c4830c8087 0x864017404b8666) (w 0xbc10c830e805f 0x7340258005005f 0x1619f81c90396 0xada025c0790141))))) (q (q (q (q (w 0x37c07a405586c6 0x19e002804e80bb 0xd0a046c0bb05f5 0x6c204cc3350396) (w 0x18c0cd80090042 0xcb207ec0a500ca 0x56e1c681c90396 0xd4417781230709)) (q (w 0x72410c823f047a 0x5860e4833b03be 0x4d409b8155064d 0x8dc0d3812682cb) (w 0x984167828d02ca 0x85415f82c304d2 0x90c11f823d0222 0x15c07480d282cb))) (q (q (w 0x20416b40d3814a 0xc7c06980e986da 0xd040ef821902ca 0x56c0b081c7066e) (w 0x34e0028067067a 0x18c0c180210011 0x294099819d00ca 0xc7c069810d01d2)) (q (w 0xcdc0ef821902ca 0xcf40ad81610682 0xdcc00281c700ce 0x8fc088812a800b) (w 0x32407540678486 0x3a6133829081a7 0x6ec09c8219046d 0x240b1809905ea)))) (q (q (q (w 0x8fc11e807f00f2 0x4361af83730396 0x8f40dd8139046d 0x1940514161847e) (w 0xbdc039800902cb 0x72419e821902c2 0xa2413482cf06e6 0xbd410c816082d3)) (q (w 0x5a40b680790132 0x72c002801d021a 0xa2413482cf06e6 0x26405083728133) (w 0x904069828e8133 0xfa086c0230486 0x5b418881230072 0xbc10b81910362))) (q (q (w 0x7340e58005047e 0x44412180a706e6 0xa3413082c30506 0x97c13c8099021a) (w 0x7240e580cd0516 0xec188402f86e6 0xbc03f80090072 0x9e404c810d0032)) (q (w 0x72c066828b04be 0x90406983730392 0x97c13c80cd0486 0xbe04c80230516) (w 0xda2005c1230015 0xdcc00c809f0022 0xda201fc37301fa 0x28404f80190076))))))) (q (q (q (q (q (q (w 0x1ac1b9803f02b6 0xbe066802f00ce 0x58a04cc37906e5 0xc6c004816d0076) (w 0xfc042801d00fe 0xbc1b981cb000a 0xdb401d8382807f 0x46c02b80a4814f)) (q (w 0x9a413b8281021a 0xbbc091800b058a 0xc4c06480a706b2 0x56c18e821901ae) (w 0x8f4017803f067a 0x72c0e480050486 0x140f980cd06e6 0x5b41af4005867e))) (q (q (w 0xbe19f81cb0662 0x36a01fc1210605 0x7401d803d06da 0x34a052c09f0146) (w 0x7c2053c2430482 0x45406e402f805e 0x3f615e82b281a7 0x4361b9819d0145)) (q (w 0x141af81ab0471 0xac2002c3730142 0x13c0ad416185a6 0x4341b980050306) (w 0x1fc1b6831c800b 0x1c1b981c90132 0xc7c1b6809e809f 0xdcc0318007009e)))) (q (q (q (w 0xc6c0e5831e800f 0x2400b803701a6 0xde0028373005e 0xec15281c90531) (w 0xc6a027c15b02ee 0xc7c01b81cb0076 0x34a01bc00506e6 0xbc0278037010a)) (q (w 0xde401bc00506e6 0xda069c37301c6 0xc7a003c0e3000e 0x1fc03e831d0392) (w 0x1e0688006821b 0xbc00380410681 0x19a003c00506e6 0x29c13c825f0516))) (q (q (w 0x8c04c806b0083 0x34a033c007000a 0x19e1b98067021a 0x194020806b013d) (w 0x1401b80230012 0x27a01bc0e306e6 0x5c00d81b10336 0x13c01b800506e6)) (q (w 0x141b9800700ce 0xa3c1b58386800f 0x1ec0e481cb010e 0xdcc04a802f000e) (w 0xec1a94005800a 0x7bc0bc81e4800f 0x97c13082b10556 0x344075827904f6))))) (q (q (q (q (w 0x90c120823f03be 0xde16582aa805f 0xce201dc0830141 0x78a020c331039e) (w 0x8f40f380c90552 0xac050404f8482 0x1ee12e80c280cf 0x6bc0d6801f02e5)) (q (w 0x7dc0fa81ec803f 0x1b40d44083844a 0x28a036c22f02d6 0xac04d40878066) (w 0x26616c8244812b 0x91416882d305b1 0x29e07482de8137 0x822069c2450256))) (q (q (w 0xa1a086c2c90572 0x46416f812b852a 0x79c0f04119848a 0x82402a823282b7) (w 0x58e03881a880ab 0x5c2053c0a70489 0x5a60f981f10042 0xb22053c0a7024d)) (q (w 0x93c0054127849a 0x5c6126834a8017 0x30a0b9c14906ad 0x9c4061417984de) (w 0x60e16f82448187 0x9d20c9c2dd0489 0xa9c136419b859a 0x68609e823a833b)))) (q (q (q (w 0x1ea0d1c15d02fd 0x5d203dc1e903d6 0x6e0c0817f0036 0x5d60358191035d) (w 0x20a016c02d0145 0x8640ef8127055e 0x42e08581588107 0x87a093c16d03e1)) (q (w 0x7d4119415983ce 0x5fe03c81ae82db 0x4c20b6c21902d9 0xaec10941a7827a) (w 0x59c0d141ad84e6 0x6c610c83648347 0x31e0f580c703c5 0x4a204ec0730139))) (q (q (w 0x3a409441c784ca 0x4a6008809e81d3 0x5e607c80fb02f1 0x30a0b1c23102c5) (w 0x3d2061c0f901f6 0xf40c040f58196 0x144008800881f7 0x74065805c80a3)) (q (w 0x65c043401d81ea 0x36006821680bb 0x45a027c101009d 0xe405140878222) (w 0x1fc1b340f580be 0x4060a6831680ff 0x220e4c14b0641 0xc8201ac0350072)))))) (q (q (q (q (q (w 0x1cc1bc403980fa 0x1f603e837880e7 0xd603e80350705 0x20405080190261) (w 0x284028812e80fb 0x53c185405180fa 0x20606b81f280fb 0x55a06bc0350201)) (q (w 0x3b609e81a701da 0x76203ec0d700f9 0x5ac0d440d7833e 0x77c15681928203) (w 0x64077412f8452 0x804073401981e6 0x4c60e8816281cf 0xb20a7c2470361))) (q (q (w 0x73c036405f80be 0x58e114816c80db 0x1520b6c24d05a9 0x7f409740558492) (w 0x58e1268162825f 0x36a0d3c1df03c5 0x860f981f10042 0xd2206dc16b03dd)) (q (w 0x26c0a741b18432 0x1204dc2470446 0x52c04341cb83ba 0x29e0a580a6810f) (w 0x6a200ac0450029 0x27a022c231038e 0x282028c07700a2 0x1d403340318062)))) (q (q (q (w 0x14609d805080cf 0x462074c0e90305 0x16c04e4097812e 0x276126815880b7) (w 0x8da08cc0230145 0xd820d4c1b5044e 0xd120dac2050192 0x83c1a341c78452)) (q (w 0x29e08880a6839b 0x15203ac0750129 0x3240d3405583ea 0x29e11680a6812b) (w 0x786115822d0639 0xd1a080c22f0201 0x2d417d41e3820e 0x2bc17440b585e6))) (q (q (w 0x7ae111834883d3 0x5201dc02b0075 0x52c073400f801e 0x1160a58044802b) (w 0x34a073c14d0369 0x52c07440d38296 0x56e0fc815a81d3 0x4020d4c24b0351)) (q (w 0x61c0bd4101839e 0xd1c0d88158830f 0x7f4101833282b3 0xc2c0588328836b) (w 0xc2c0e983308163 0xc2c0e88338839f 0x74e0ec800483a3 0x77c04181a302e1))))) (q (q (q (q (w 0x432041c3450362 0xd141a481b103ea 0x4360f38241047a 0xd1a0b8c1db0009) (w 0x20c1a4410d821a 0x432041c19f068e 0x6240ec819f024e 0x140e78171030a)) (q (w 0x20a0d1c1d10472 0x140de820d024e 0x140ee81a3039e 0x56416381628107) (w 0x5661a38349068a 0x6c41a281e700a9 0x8fc12083470692 0x73c0c4812700ab))) (q (q (w 0x68c00281bd0366 0x20e0e88083030a 0xb604180650059 0x6fc093c0b305f5) (w 0x8f4106815882c7 0x7c400281bd0366 0x48c0cc809f0356 0x140d282f30106)) (q (w 0x48e0e581710082 0x20c019805d0301 0x3ec0cb80a28067 0x2f4194810b007a) (w 0xbcc092803305d2 0x140e581a5041a 0x1a2019c1230106 0x140418351001e)))) (q (q (q (w 0x6940ec400f8066 0x67c086405d800a 0xcc0028189030a 0x2f605e82f280d3) (w 0x1a40ec81b300a9 0x140208189030a 0x2dc17d40558066 0x76417481c300d3)) (q (w 0x2de01980050316 0xcc05b81d70471 0x2de0208055000a 0x140198189068d) (w 0xf400e80a081f7 0x614027410b8106 0x594085404f8066 0xc5a085c083007a))) (q (q (w 0x6840ef810b009e 0x3ec02a834505d2 0x1040c580b70652 0x1a202ac033000a) (w 0x2f2034c005037e 0x634174806900ba 0x1540198005068e 0x21406e838280d3)) (q (w 0x9c064802f0642 0x63408282e9062e 0xd141a3820f022a 0x1a4194836f0662) (w 0x1540198083000a 0xec0168380805f 0xbc103818f0106 0x8e2016c0550066)))))))) (q (q (q (q (q (q (w 0x19400e402f837a 0xf405080a3010a 0xba40ef804f062e 0x6240c58345068e) (w 0xcc0418005005a 0x58c020401d80aa 0x51a016c00505e6 0xb4194803d824a)) (q (w 0xb60028041037e 0x24c0d7804d00a5 0x5440a2812700f2 0x13601680410106) (w 0x74c0ca817f0079 0x104041804d0652 0x22016c2f3005a 0x7408a813301b2))) (q (q (w 0x27c050801100c6 0xb40208083010a 0x2940b7837e8023 0x7404181f303e2) (w 0xb602e80118022 0x18404f808f001d 0x3e008802d0106 0x14007802f0081)) (q (w 0x18c09680888023 0x5f40b780a50142 0x70c11d81f103e6 0x3c00280330106) (w 0x3c11c801d0022 0x16002800f005e 0x3e18680a905f9 0x14064827d01d5)))) (q (q (q (w 0x76127833e8023 0x25a016c07706b1 0x140bd4033800a 0x1060028182807b) (w 0x262026c00504e5 0x140c9404f800a 0x15600280d280a7 0x6b202ec005025d)) (q (w 0x140b64063800a 0x1a6002809a80cb 0x39a022c0050089 0x140744077800a) (w 0x21600280a68107 0x112002c005030d 0x4c065408980de 0x34402a401381e2))) (q (q (w 0x52c03e8318811f 0x4e00980ee8127 0x13a04bc2510651 0x402c400d801a) (w 0x81407240018006 0x15608880548007 0xcfa02cc22b0671 0x62c19840998162)) (q (w 0x1f603e81c88137 0xd22051c24d068d 0xad419840a5848e 0xe0a68002814f) (w 0x42058c22f01b5 0x7f404a4011840a 0x2c60ff80b0812b 0xc2a008c14d0021))))) (q (q (q (q (w 0x23a012c2e9004a 0x7e41a3408f8402 0x2f60b5803c816f 0x20a065c1c305f5) (w 0x2b4174408381a2 0x4a402540ad8652 0x524049404b80f2 0x24e09c806880f3)) (q (w 0x8ea03dc11f00f5 0x3440b58045026a 0x1540ba800c81a3 0xcc042400d8222) (w 0x43c06740338222 0x8ec05240558226 0x34e053801c810b 0x6f419c806f01a1))) (q (q (w 0xc8417d82390366 0x21409e8141068a 0x740698097014a 0x684010401d8146) (w 0x29400e80e3012e 0xc5c08280a2803b 0x28a00ec097003a 0x54c00ec01d041e)) (q (w 0x25e00e821c810b 0x82a051c01d0469 0x7402040a5803a 0x13600e804c8083) (w 0x14a027c01d009d 0x7402e4053803a 0x18e00e806280bb 0x4203bc01d00ed)))) (q (q (q (w 0x740474011803a 0x20e00e8082811f 0xca006c01d0019 0x5c004401d803a) (w 0xce1008316802f 0x23a068c1e7034d 0x9c03b408f8222 0x33e0af80ce804f)) (q (w 0x45c02e810f0226 0xfc06480b1018e 0xdc020812b06e2 0x71c02980fd009a) (w 0x84417f403f80f2 0x32403b80d101ee 0xa405480bd030a 0xa840268037007e))) (q (q (w 0x3c03c81c700a6 0x3540598000801f 0x30c0bc819d0336 0x46403b801101f2) (w 0x46c043810f00ae 0x4ac02180c902e6 0x1e40e382050082 0x31c02a81728003)) (q (w 0x7940af80c903be 0x4ac0ef80c90162 0x3f402680370082 0x2a4007800100a6) (w 0x6d40a6808b02a2 0x172000c1c702ee 0x32405880c7019e 0x8ea007c14d03be)))))) (q (q (q (q (q (w 0x2ac17d40118282 0xd12014c33f0616 0x44014403f811e 0xba405c82fa8023) (w 0x10414980848087 0x80c05380b680ab 0x4840aa832880af 0x1de04e805d823a)) (q (w 0xc8405680350615 0x1e61948109026e 0x1e40828027062d 0xad407b82e90662) (w 0xd1c106820f031a 0x13409a834f00ee 0xd240f581b100d2 0xc2a013c0570366))) (q (q (w 0x35c032406986b6 0x19601381eb0362 0xc8403bc035062d 0xf40068003004a) (w 0x7cc0b48167019a 0x10413f833103e2 0x92001c0530542 0xce405e800f00ee)) (q (w 0x43c088801f0642 0x18c10a81910092 0xa84001834503be 0x14c01b82bb02c2) (w 0x15c0d8804d009e 0x61407b833103d6 0x834107818d056a 0x1f40138065068e)))) (q (q (q (w 0xca400083168007 0x1bc19081a1006a 0xa8c03681010616 0x6cc06581ff009e) (w 0x16403e83390472 0x61a28003005e 0xca406f812d01d9 0x40c00980f30032)) (q (w 0x26c05282e901ee 0x57418b801b030a 0x3440ad8095018a 0xdc11d81df03ce) (w 0x7dc0298263009a 0x419882b5068e 0xbc02c807d068a 0x48402a40018006))) (q (q (w 0xca418b81fb01fe 0xd1c19081a10102 0x59c06682b50112 0x40f881f302d2) (w 0x8ec09a80cb00b2 0xbc19c82390366 0x22000c07d0006 0x1fc01d800380be)) (q (w 0xcfc05a80110086 0x411d8141038a 0x1a4010400f8472 0x59c066804500e2) (w 0x4d40f881f302d2 0xc8411c81b30476 0xd6c04c40118672 0xcc0ff83310027))))) (q (q (q (q (w 0x400940198002 0x8ec00781430122 0x1417440138472 0xc2c05080310046) (w 0x4c198816b0262 0x13c1518001067e 0xd1400c80530542 0xc8404883390022)) (q (w 0x50c0e081e10366 0x1611c823b001e 0x5407b80ff0399 0x1c418580a10046) (w 0x9fc00283170106 0x441a280190082 0x2440e0833903c2 0xc8400783290286))) (q (q (w 0x1611c823b026a 0x68409f808d0651 0x419f823b000a 0xc2c0288020800b) (w 0x10c01980af068a 0xcfc083810505d2 0x22007c20f0002 0x11c02f806700b6)) (q (w 0x30417d82f305d2 0xca404c80bb017e 0x2dc106820f001e 0xa007c001067e) (w 0xbec174807500e6 0x26405d80c100c2 0xe000833f0652 0x1ac0b4803f062d)))) (q (q (q (w 0x1c02580f50642 0x2c179802d06b2 0x3c0f5804d069e 0x140d88001067e) (w 0x17404e81e2800f 0x38403d401182ae 0xce4006801d012e 0x6cc0db81b903aa)) (q (w 0x53c0d480a30642 0x7a400881350276 0xc02783630692 0x1341a7800b05e6) (w 0x419f800f03d6 0x5a001c0050362 0x1cc1a88359000e 0x2c17980030616))) (q (q (w 0x3c0f5804d069e 0x140d88001067e 0xac01c80088007 0xd44030809f00be) (w 0xa402181bb0126 0x2c179800305f6 0x7ac0d8804d069e 0x141a48001067e)) (w 0x7d001e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1763603 : (runProg 5 (evenMask 217) (s1763603,get4 s1763603 0) p1763603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  intro h16 h43 h95 h97 h111 h114 h123 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have u107 := (R u114 (R Z4117 u43 43) 114)
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u27 := (R u114 (R Z4043 u91 91) 114)
  have u51 := (R (R u114 Z4142 114) u115 115)
  have u57 := (R (R u114 Z4148 114) u121 121)
  have u60 := (R (R u114 Z4150 114) u124 124)
  have good : Claims4 f s1763603 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z2821 63),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z658,Z3572,Z658,Z658⟩,⟨Z1192,Z3965,Z1192,Z1192⟩,(R (R Z2009 u111 111) u119 119)⟩,⟨⟨(R u65 Z239 65),(R u60 (R Z3094 u59 59) 60),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z3684,(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u60 (R u27 Z1401 27) 60),(R u114 Z4058 114),(R u60 (R u27 Z1401 27) 60),(R u60 (R u27 Z1401 27) 60)⟩,Z2236⟩,⟨⟨Z353,(R u63 Z3244 63),Z353,Z353⟩,⟨(R u16 Z797 16),Z3835,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1542,Z4136,Z1542,Z1542⟩,Z2365⟩,⟨⟨(R u107 Z545 107),Z3333,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u18 Z1083 18),Z3897,(R u18 Z1083 18),(R u18 Z1083 18)⟩,(R (R Z1768 u33 33) u43 43),(R (R u51 Z2615 51) u59 59)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2880,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z669,Z3589,Z669,Z669⟩,⟨(R (R Z1229 u84 84) u86 86),Z3972,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,Z2045⟩,⟨⟨Z320,(R u63 (R u57 Z3135 57) 63),Z320,Z320⟩,⟨(R u16 Z780 16),Z3784,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1471,(R u114 Z4072 114),Z1471,Z1471⟩,Z2300⟩,⟨⟨(R u1 Z426 1),(R u63 Z3266 63),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u51 (R u27 Z935 27) 51),Z3860,(R u51 (R u27 Z935 27) 51),(R u51 (R u27 Z935 27) 51)⟩,⟨(R u63 (R u27 Z1560 27) 63),(R u114 Z4152 114),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,(R u63 Z2385 63)⟩,⟨⟨(R Z613 u80 80),Z3341,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1154,(R u114 Z3911 114),Z1154,Z1154⟩,Z1862,(R u60 (R u51 Z2655 51) 60)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z2910 u116 116) u119 119) u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z707,Z3596,Z707,Z707⟩,⟨(R u57 (R u27 Z1248 27) 57),Z4022,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2064⟩,⟨⟨Z334,(R u63 Z3140 63),Z334,Z334⟩,⟨(R u16 Z787 16),Z3803,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u114 Z4107 114),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨(R u65 Z446 65),(R u63 (R u60 Z3271 60) 63),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1038,Z3874,Z1038,Z1038⟩,Z1606,(R u63 Z2398 63)⟩,⟨⟨Z634,Z3495,Z634,Z634⟩,⟨(R (R Z1179 u95 95) u119 119),Z3931,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,(R (R Z1900 u97 97) u102 102),(R (R (R (R Z2747 u113 113) u118 118) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u60 (R u57 Z2966 57) 60),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z761,Z3641,Z761,Z761⟩,⟨(R (R u27 Z1364 27) u59 59),Z4050,(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩,(R u123 (R u107 Z2206 107) 123)⟩,⟨⟨Z343,(R (R (R (R Z3224 u118 118) u122 122) u125 125) u128 128),Z343,Z343⟩,⟨(R u16 Z792 16),Z3828,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1510,(R u114 Z4126 114),Z1510,Z1510⟩,Z2343⟩,⟨⟨(R Z534 u43 43),Z3320,(R Z534 u43 43),(R Z534 u43 43)⟩,⟨Z1069,Z3882,Z1069,Z1069⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩,⟨⟨Z648,Z3538,Z648,Z648⟩,⟨Z1184,Z3952,Z1184,Z1184⟩,Z1969,(R u63 (R u51 Z2811 51) 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 (R u51 Z2823 51) 63),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z659,Z3574,Z659,Z659⟩,⟨Z1202,Z3966,Z1202,Z1202⟩,(R (R Z2010 u111 111) u119 119)⟩,⟨⟨Z300,(R u63 (R u57 Z3125 57) 63),Z300,Z300⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z3735,(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u60 (R u27 Z1404 27) 60),Z4060,(R u60 (R u27 Z1404 27) 60),(R u60 (R u27 Z1404 27) 60)⟩,(R u60 Z2242 60)⟩,⟨⟨Z385,(R u63 Z3246 63),Z385,Z385⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3837,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1547 u86 86) u90 90),Z4140,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,Z2371⟩,⟨⟨(R u107 Z551 107),Z3335,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1129,Z3902,Z1129,Z1129⟩,(R u107 Z1790 107),(R (R u51 Z2616 51) u59 59)⟩⟩,⟨⟨⟨Z88,Z2884,Z88,Z88⟩,⟨Z671,Z3591,Z671,Z671⟩,⟨(R (R Z1231 u84 84) u86 86),(R u114 Z3974 114),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,Z2046⟩,⟨⟨Z328,(R u63 (R u57 Z3136 57) 63),Z328,Z328⟩,⟨(R u16 Z781 16),Z3787,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1473,Z4074,Z1473,Z1473⟩,Z2311⟩,⟨⟨(R u65 Z437 65),(R u63 Z3267 63),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R (R Z967 u81 81) u84 84) u91 91) u115 115),Z3861,(R (R (R (R Z967 u81 81) u84 84) u91 91) u115 115),(R (R (R (R Z967 u81 81) u84 84) u91 91) u115 115)⟩,(R u63 (R u27 Z1566 27) 63),(R u63 Z2390 63)⟩,⟨⟨Z618,Z3427,Z618,Z618⟩,⟨Z1155,Z3919,Z1155,Z1155⟩,Z1866,(R u60 (R u51 Z2656 51) 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u57 Z2933 57) u59 59),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z720 u80 80),Z3619,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z4024,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,(R u107 Z2103 107)⟩,⟨⟨Z335,Z3198,Z335,Z335⟩,⟨(R u16 Z789 16),Z3806,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R Z1499 u95 95) u125 125),Z4109,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2329⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),Z3317,(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨Z1039,Z3875,Z1039,Z1039⟩,Z1628,(R u63 Z2402 63)⟩,⟨⟨Z645,Z3496,Z645,Z645⟩,⟨(R (R Z1180 u95 95) u119 119),(R u114 Z3933 114),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,(R (R Z1901 u97 97) u102 102),(R (R (R (R Z2748 u113 113) u118 118) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R u60 (R u57 Z2968 57) 60),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z771 u80 80) u95 95),Z3642,(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨(R (R u27 Z1366 27) u59 59),Z4053,(R (R u27 Z1366 27) u59 59),(R (R u27 Z1366 27) u59 59)⟩,(R u123 (R u107 Z2212 107) 123)⟩,⟨⟨Z344,(R (R (R (R Z3225 u118 118) u122 122) u125 125) u128 128),Z344,Z344⟩,⟨(R u16 Z793 16),Z3829,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1529,Z4128,Z1529,Z1529⟩,Z2345⟩,⟨⟨Z539,Z3324,Z539,Z539⟩,⟨(R (R Z1070 u81 81) u86 86),Z3883,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩,⟨⟨Z654,Z3539,Z654,Z654⟩,⟨Z1187,(R u114 Z3954 114),Z1187,Z1187⟩,Z1982,(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u63 (R u51 Z2824 51) 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z660,Z3575,Z660,Z660⟩,⟨Z1217,Z3969,Z1217,Z1217⟩,Z2011⟩,⟨⟨Z309,(R u63 Z3126 63),Z309,Z309⟩,⟨(R (R Z776 u95 95) u111 111),Z3739,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R (R (R Z1444 u84 84) u90 90) u91 91) u124 124),Z4069,(R (R (R (R Z1444 u84 84) u90 90) u91 91) u124 124),(R (R (R (R Z1444 u84 84) u90 90) u91 91) u124 124)⟩,(R u107 Z2256 107)⟩,⟨⟨Z386,(R u63 (R Z3247 u59 59) 63),Z386,Z386⟩,⟨Z917,Z3858,Z917,Z917⟩,⟨(R (R Z1548 u86 86) u90 90),(R u114 Z4144 114),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,(R (R Z2377 u102 102) u106 106)⟩,⟨⟨(R u107 Z556 107),Z3337,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1151,Z3908,Z1151,Z1151⟩,(R u34 Z1802 34),(R (R u51 Z2620 51) u59 59)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z2906 u116 116) u118 118) u119 119) u128 128),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z703,Z3593,Z703,Z703⟩,⟨Z1235,Z3976,Z1235,Z1235⟩,Z2057⟩,⟨⟨Z331,(R u63 (R u57 Z3137 57) 63),Z331,Z331⟩,⟨(R u16 Z785 16),Z3789,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1481,Z4104,Z1481,Z1481⟩,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨(R u65 Z441 65),(R u63 (R u60 Z3269 60) 63),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1023,Z3866,Z1023,Z1023⟩,(R u63 (R u27 Z1571 27) 63),(R u63 Z2392 63)⟩,⟨⟨Z622,Z3428,Z622,Z622⟩,⟨Z1158,Z3928,Z1158,Z1158⟩,Z1892,Z2721⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R (R u57 Z2934 57) u59 59),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z724,Z3620,Z724,Z724⟩,⟨(R (R (R (R Z1285 u81 81) u90 90) u91 91) u121 121),Z4025,(R (R (R (R Z1285 u81 81) u90 90) u91 91) u121 121),(R (R (R (R Z1285 u81 81) u90 90) u91 91) u121 121)⟩,(R u123 (R u107 Z2199 107) 123)⟩,⟨⟨Z340,Z3199,Z340,Z340⟩,⟨(R u16 Z790 16),Z3826,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1500,Z4113,Z1500,Z1500⟩,Z2332⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),Z3318,(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨(R Z1048 u17 17),Z3880,(R Z1048 u17 17),(R Z1048 u17 17)⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u16 Z2448 16)⟩,⟨⟨Z646,Z3517,Z646,Z646⟩,⟨(R (R Z1181 u95 95) u119 119),Z3949,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,(R (R Z1903 u97 97) u102 102),Z2755⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u60 (R Z3092 u59 59) 60),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z3644,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1394,Z4055,Z1394,Z1394⟩,(R u123 (R u107 Z2216 107) 123)⟩,⟨⟨Z346,(R u63 Z3235 63),Z346,Z346⟩,⟨(R u16 Z794 16),Z3830,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1530,Z4132,Z1530,Z1530⟩,Z2358⟩,⟨⟨(R u107 Z542 107),Z3328,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1072 u81 81) u86 86),Z3884,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,Z1746,(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,⟨⟨Z656,Z3540,Z656,Z656⟩,⟨Z1188,Z3956,Z1188,Z1188⟩,Z1988,(R u63 (R u51 Z2817 51) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z663,Z3579,Z663,Z663⟩,⟨Z1228,Z3971,Z1228,Z1228⟩,Z2020⟩,⟨⟨Z310,(R u63 Z3127 63),Z310,Z310⟩,⟨(R u16 Z779 16),Z3756,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1470,Z4070,Z1470,Z1470⟩,Z2280⟩,⟨⟨Z389,(R u63 (R u60 Z3265 60) 63),Z389,Z389⟩,⟨(R u51 (R u27 Z926 27) 51),Z3859,(R u51 (R u27 Z926 27) 51),(R u51 (R u27 Z926 27) 51)⟩,⟨(R (R Z1551 u86 86) u90 90),(R u114 Z4146 114),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R (R Z2381 u102 102) u106 106)⟩,⟨⟨(R Z612 u80 80),Z3339,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1153,Z3909,Z1153,Z1153⟩,Z1852,(R u60 (R u51 Z2652 51) 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z2907 u116 116) u118 118) u119 119) u128 128),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z704,Z3595,Z704,Z704⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3980,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R (R Z2060 u100 100) u102 102)⟩,⟨⟨Z333,(R u63 Z3138 63),Z333,Z333⟩,⟨(R u16 Z786 16),Z3801,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1496 u95 95) u125 125),Z4105,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R u65 Z443 65),(R u63 (R u60 Z3270 60) 63),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1027,Z3873,Z1027,Z1027⟩,(R u63 (R u27 Z1572 27) 63),(R u63 Z2396 63)⟩,⟨⟨Z628,Z3488,Z628,Z628⟩,⟨(R (R Z1177 u95 95) u119 119),Z3930,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,Z1894,Z2726⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R u57 Z2935 57) u59 59),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u16 Z725 16),Z3632,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R (R u27 Z1363 27) u59 59),(R u114 Z4027 114),(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,(R u107 Z2205 107)⟩,⟨⟨Z341,Z3200,Z341,Z341⟩,⟨(R u16 Z791 16),Z3827,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1504,Z4124,Z1504,Z1504⟩,Z2341⟩,⟨⟨Z512,Z3319,Z512,Z512⟩,⟨Z1064,Z3881,Z1064,Z1064⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2472⟩,⟨⟨Z647,Z3536,Z647,Z647⟩,⟨Z1182,Z3951,Z1182,Z1182⟩,Z1958,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R u60 (R Z3093 u59 59) 60),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z3647,(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u60 (R u27 Z1398 27) 60),Z4056,(R u60 (R u27 Z1398 27) 60),(R u60 (R u27 Z1398 27) 60)⟩,Z2223⟩,⟨⟨Z347,(R u63 Z3239 63),Z347,Z347⟩,⟨(R u16 Z796 16),Z3833,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1536,(R u114 Z4134 114),Z1536,Z1536⟩,Z2359⟩,⟨⟨Z543,Z3331,Z543,Z543⟩,⟨(R (R Z1074 u81 81) u86 86),Z3886,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,(R u51 Z1765 51),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z657,Z3543,Z657,Z657⟩,⟨Z1191,Z3957,Z1191,Z1191⟩,(R (R Z2005 u111 111) u119 119),(R u63 Z2820 63)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1763603 ok1763603)
