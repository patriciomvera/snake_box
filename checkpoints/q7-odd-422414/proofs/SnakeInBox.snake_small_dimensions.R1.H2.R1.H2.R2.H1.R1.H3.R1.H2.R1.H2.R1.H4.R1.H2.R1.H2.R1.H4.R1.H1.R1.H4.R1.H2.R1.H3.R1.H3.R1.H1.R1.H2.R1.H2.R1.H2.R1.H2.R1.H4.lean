import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2522839 : Store4 := (node (node (node (node (node (lf 548871) (lf 8633913990596238000266) (lf 51133398229021) (lf 3375485)) (node (lf 10403094675) (lf 7852204085) (lf 130307900137643) (lf 123155906297886)) (node (lf 102815008792731) (lf 175925887434784) (lf 139104664395965) (lf 131953878499386)) (node (lf 88521357631633) (lf 16174882961) (lf 3473729) (lf 88521357631633))) (node (node (lf 4764917767) (lf 12684992653) (lf 139103053766813) (lf 119856431841296)) (node (lf 117108525703317) (lf 3825655861) (lf 139104396091565) (lf 1335382)) (node (lf 8043618171440365453450) (lf 1876181) (lf 3449251) (lf 1876054)) (node (lf 1368227) (lf 5973385237) (lf 3408215) (lf 1368227))) (node (node (lf 5033287691) (lf 11812593830) (lf 15101272225) (lf 119856968712216)) (node (lf 87421443301511) (lf 1414163272303001626) (lf 16175177961) (lf 11677384750)) (node (lf 8117414157133615890572) (lf 12175328511995280900106) (lf 3408159) (lf 15033319520)) (node (lf 1368103) (lf 53332287348821) (lf 3539297) (lf 1368103))) (node (node (lf 25840603750411) (lf 132503030849705) (lf 1859751) (lf 119857237147676)) (node (lf 32437673631771) (lf 8389107765) (lf 139104664330421) (lf 14630469686)) (node (lf 2214846489) (lf 1663175) (lf 3277107) (lf 138554169589866)) (node (lf 11879653513) (lf 1558296054712647754) (lf 3359091) (lf 11879653513)))) (node (node (node (lf 1335431) (lf 3020251149) (lf 68725987057693) (lf 3506557)) (node (lf 14161207443) (lf 12685058227) (lf 129758144315562) (lf 131951999451166)) (node (lf 102814874558603) (lf 581699) (lf 139104597278908) (lf 704579)) (node (lf 123705863954577) (lf 63228026216531) (lf 3178821) (lf 123705863954577))) (node (node (lf 13356032135) (lf 1433647) (lf 123709890863261) (lf 131951059927056)) (node (lf 1237015) (lf 8120639543) (lf 9298226494919463764140) (lf 1876003)) (node (lf 103914654638235) (lf 1630343) (lf 3383707) (lf 983126)) (node (lf 368681) (lf 14295916693) (lf 3359067) (lf 368681))) (node (node (lf 11476885643) (lf 3288719401) (lf 128658163130530) (lf 131951596797976)) (node (lf 84628054252200188107210772) (lf 103916399583387) (lf 132506990739632) (lf 119858445107246)) (node (lf 1288047087694561294) (lf 15772246155) (lf 3178789) (lf 15705350250)) (node (lf 11745419399) (lf 66526426882121) (lf 3342691) (lf 11745419399))) (node (node (lf 10035244966473436872712) (lf 1080961229026295952) (lf 1908841) (lf 131951865233436)) (node (lf 50031738724379) (lf 68723570745373) (lf 66528306077785) (lf 15704342582)) (node (lf 6509830175) (lf 1679505) (lf 3424567) (lf 983154)) (node (lf 1400875) (lf 121510733439179) (lf 3539315) (lf 1400875)))) (node (node (node (lf 89070240874630) (lf 7315267629) (lf 123709890978005) (lf 85771570872336)) (node (lf 7748434236364146507923) (lf 16443220149) (lf 68727060930637) (lf 11677319203)) (node (lf 120407194820755) (lf 598083) (lf 3187075) (lf 15704342595)) (node (lf 123705863905425) (lf 120410819158163) (lf 3211591) (lf 123705863905425))) (node (node (lf 92919001391241) (lf 3288719375) (lf 8265136760400524181660) (lf 85772107743256)) (node (lf 30238650327059) (lf 8120639529) (lf 876591) (lf 16107044899)) (node (lf 121506572230805) (lf 14564270279) (lf 3277077) (lf 128657491050586)) (node (lf 1482915) (lf 16443482325) (lf 3539291) (lf 1482915))) (node (node (lf 42333143965709) (lf 7583703085) (lf 958565) (lf 86871887822876)) (node (lf 119307817394327) (lf 103366643761306) (lf 1666395641519685682) (lf 128654538260526)) (node (lf 10738720918) (lf 7315628109) (lf 3309861) (lf 1876082)) (node (lf 3825606697) (lf 66526963769369) (lf 3342697) (lf 3825606697))) (node (node (lf 792721505079361672) (lf 63225610002451) (lf 15638012073) (lf 10603487262)) (node (lf 50029859659787) (lf 139100906021037) (lf 1693419988130136120) (lf 16912449590)) (node (lf 2214830097) (lf 1974497) (lf 3391803) (lf 2214830097)) (node (lf 129204361732267) (lf 120960977551514) (lf 3375481) (lf 129204361732267)))) (node (node (node (lf 4764803079) (lf 11611234445) (lf 139103053766869) (lf 9664118800)) (node (lf 117108257235091) (lf 1396146674501828630) (lf 132507057873069) (lf 12482723875)) (node (lf 120409073868947) (lf 1745097) (lf 3285391) (lf 16912449603)) (node (lf 319523) (lf 5973385299) (lf 3162451) (lf 319523))) (node (node (lf 1812045835) (lf 97318524510375) (lf 1585320401323098144) (lf 10200989720)) (node (lf 47830836371463) (lf 33539064487963) (lf 7584194609) (lf 983075)) (node (lf 6936696433977169445004) (lf 14564270217) (lf 3391773) (lf 138553095848026)) (node (lf 1482925) (lf 1540279456911474710) (lf 3408225) (lf 1482925))) (node (node (lf 918828891648401546) (lf 91882494582086001678942224) (lf 2007269) (lf 10469425180)) (node (lf 7969822186296669536392) (lf 4094124077) (lf 66528306159701) (lf 138550143057966)) (node (lf 18144022470673) (lf 1810637) (lf 3244331) (lf 16913309820)) (node (lf 11879653543) (lf 123159866671304) (lf 3285391) (lf 11879653543))) (node (node (lf 3422740499) (lf 98968060313746) (lf 7315742763) (lf 102265185058846)) (node (lf 85231410240267290920763402) (lf 851282596235411612) (lf 1711436585663037532) (lf 123157785346106)) (node (lf 53328528744465) (lf 15101173905) (lf 3350935) (lf 53328528744465)) (node (lf 129204361715851) (lf 53332555817037) (lf 3506553) (lf 129204361715851))))) (node (node (node (node (lf 9518817198302440800262) (lf 1417261) (lf 68725718605853) (lf 3391869)) (node (lf 14161191059) (lf 4094074901) (lf 129207851638955) (lf 10604027934)) (node (lf 120407194837147) (lf 175925887369248) (lf 139104127525053) (lf 12483182650)) (node (lf 123705863954589) (lf 16175079569) (lf 3506497) (lf 123705863954589))) (node (node (lf 4765048839) (lf 15906349229) (lf 139103322218709) (lf 123154966773776)) (node (lf 117110136316053) (lf 66524279136309) (lf 139104127393965) (lf 14631067738)) (node (lf 1286173) (lf 125358554317000) (lf 3482023) (lf 15704342614)) (node (lf 1400995) (lf 14564368595) (lf 3424599) (lf 1400995))) (node (node (lf 2885902347) (lf 11745444006) (lf 123709823844512) (lf 123155503644696)) (node (lf 83573018345606) (lf 1414163272302936090) (lf 132507057856689) (lf 102266258800686)) (node (lf 1302559) (lf 14698520779) (lf 3440927) (lf 15033368672)) (node (lf 10846892702916925472774) (lf 53332287348809) (lf 3162467) (lf 10846892702916925472774))) (node (node (lf 25840603750407) (lf 132503030849681) (lf 15235342503) (lf 123155772080156)) (node (lf 50029859676187) (lf 4094009373) (lf 138554908639412) (lf 15033172022)) (node (lf 53328528793625) (lf 1654982) (lf 3309875) (lf 16107061360)) (node (lf 15637815465) (lf 1558296054712647706) (lf 3391859) (lf 15637815465)))) (node (node (node (lf 1204363) (lf 7315234859) (lf 68725718556701) (lf 3539325)) (node (lf 12013756563) (lf 16443154611) (lf 129207784521898) (lf 10604134430)) (node (lf 120407060603019) (lf 614467) (lf 139104060407996) (lf 14630469699)) (node (lf 88521223381137) (lf 102157552558725185994768402) (lf 3195205) (lf 88521223381137))) (node (node (lf 891803995751907463) (lf 26941189349415) (lf 139103322218653) (lf 9664610320)) (node (lf 30238650343447) (lf 66524279136297) (lf 9298240007367613317292) (lf 1876131)) (node (lf 121506840682651) (lf 7047028807) (lf 3244303) (lf 16912449622)) (node (lf 10773348927599370633250) (lf 14832836821) (lf 3391835) (lf 10773348927599370633250))) (node (node (lf 13624369291) (lf 3288719377) (lf 827491) (lf 10201481240)) (node (lf 84628054252200188107210760) (lf 846779546229620890) (lf 64329148424243) (lf 123156980039726)) (node (lf 87971601793174) (lf 129207314768011) (lf 3195173) (lf 16107044965)) (node (lf 1384489) (lf 66526426882073) (lf 3178857) (lf 1384489))) (node (node (lf 97316510998665) (lf 1080961228892078224) (lf 66528037642281) (lf 10469916700)) (node (lf 32437673615379) (lf 103916399665309) (lf 66528305946681) (lf 16107044918)) (node (lf 18143888220177) (lf 1843401) (lf 3506487) (lf 16912449650)) (node (lf 58827831894059) (lf 121510733373595) (lf 3178869) (lf 58827831894059)))) (node (node (node (lf 1105927) (lf 7315365933) (lf 123709890977997) (lf 86871082516496)) (node (lf 10182981059645284720658) (lf 9002857885867424759956) (lf 68726792233005) (lf 11678277678)) (node (lf 102815008776331) (lf 630857) (lf 3195139) (lf 16107044931)) (node (lf 1008894837821505680) (lf 14228807826) (lf 3342663) (lf 1008894837821505680))) (node (node (lf 110511187435657) (lf 3154468903) (lf 1843297) (lf 86871619387416)) (node (lf 47830836371475) (lf 8120639513) (lf 201218144944174) (lf 16107462768)) (node (lf 121506572230797) (lf 1777865) (lf 3424537) (lf 131956025983066)) (node (lf 1417385) (lf 14832803989) (lf 3277149) (lf 1417385))) (node (node (lf 86321394720907) (lf 3288670225) (lf 1876195) (lf 10469269532)) (node (lf 6789122479188201341064) (lf 102816283967642) (lf 1666395090623021106) (lf 131953073193006)) (node (lf 10671571094) (lf 1679563) (lf 3326245) (lf 983141)) (node (lf 7046832169) (lf 66526426767385) (lf 3244397) (lf 7046832169))) (node (node (lf 1204243) (lf 92484965266054652776169490) (lf 1080992018976014504) (lf 10940039198)) (node (lf 50031738740763) (lf 139100906021021) (lf 1693419987324829752) (lf 12482797626)) (node (lf 53328528777233) (lf 1843345) (lf 3440955) (lf 53328528777233)) (node (lf 129205167038635) (lf 120410617757850) (lf 3408249) (lf 129205167038635)))) (node (node (node (lf 2617368583) (lf 15906218155) (lf 121510733455517) (lf 102264245534736)) (node (lf 117108525670547) (lf 1396146674501730326) (lf 139104127639757) (lf 12483584058)) (node (lf 120409073868939) (lf 1876169) (lf 3293443) (lf 14630469718)) (node (lf 352291) (lf 6241820755) (lf 3277139) (lf 352291))) (node (node (lf 2885787659) (lf 96768768688294) (lf 193520556802080) (lf 102264782405656)) (node (lf 47832447049751) (lf 33539064422427) (lf 7584161841) (lf 1335416)) (node (lf 8117288054694580748428) (lf 1663051) (lf 3490077) (lf 15369764960)) (node (lf 1876141) (lf 1540279456911376406) (lf 3440993) (lf 1876141))) (node (node (lf 17043571204107) (lf 97318524526737) (lf 15638225063) (lf 102265050841116)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 68727329415253) (lf 12482723894)) (node (lf 2214846493) (lf 1941709) (lf 3309867) (lf 131957099724906)) (node (lf 12416524455) (lf 123159866572952) (lf 3342703) (lf 12416524455))) (node (node (lf 3422773267) (lf 4094074931) (lf 7181459531) (lf 10603749406)) (node (lf 85232590957988797898440714) (lf 1135011022027194524) (lf 1711436585663037500) (lf 12483076154)) (node (lf 6509830169) (lf 16174915729) (lf 3375425) (lf 6509830169)) (node (lf 129205167022219) (lf 68725987057755) (lf 3539321) (lf 129205167022219))))) (node (node (node (node (lf 1138823) (lf 3288703019) (lf 68725987057749) (lf 3416479)) (node (lf 10403111059) (lf 7852236853) (lf 129758144512202) (lf 15369224222)) (node (lf 102814874558611) (lf 175925618933792) (lf 139104597410012) (lf 12483231802)) (node (lf 88521357598865) (lf 1080987069563076752) (lf 3522881) (lf 88521357598865))) (node (node (lf 11208417415) (lf 15906218125) (lf 123709890928797) (lf 15369109520)) (node (lf 117110136348821) (lf 3825655849) (lf 9298240007368016167116) (lf 15033172003)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 3514795) (lf 16107044950)) (node (lf 1466531) (lf 14832804051) (lf 3490135) (lf 1466531))) (node (node (lf 5033385995) (lf 1450033) (lf 1859683) (lf 15369175064)) (node (lf 86871553228934) (lf 1414162721943142426) (lf 16175177905) (lf 11677491246)) (node (lf 1288047087694594070) (lf 15772377291) (lf 3490079) (lf 138553498501216)) (node (lf 96218610196615) (lf 66526963769431) (lf 3228003) (lf 96218610196615))) (node (node (lf 9961448974183116652550) (lf 797232803100295312) (lf 1630375) (lf 15369207836)) (node (lf 32437539397651) (lf 8389107757) (lf 134705476960436) (lf 827446)) (node (lf 2214846481) (lf 1843405) (lf 3359031) (lf 16107110512)) (node (lf 12416524425) (lf 1558296054712582170) (lf 3424627) (lf 12416524425)))) (node (node (node (lf 1335435) (lf 4094042157) (lf 68725718491165) (lf 3383707)) (node (lf 14161240211) (lf 12685090997) (lf 1941613) (lf 10604183582)) (node (lf 120409073885339) (lf 680003) (lf 1139544861982818492) (lf 15033172035)) (node (lf 123705863938201) (lf 102158438002440724053245970) (lf 3293509) (lf 123705863938201))) (node (node (lf 84122371432583) (lf 3288719403) (lf 139103053717661) (lf 9664659472)) (node (lf 47830836387863) (lf 66524279136281) (lf 925803) (lf 15704342563)) (node (lf 86322065875085) (lf 7047159881) (lf 3457297) (lf 123159932829786)) (node (lf 1384611) (lf 16443449557) (lf 3440987) (lf 1384611))) (node (node (lf 13624500363) (lf 7583703087) (lf 860261) (lf 10201530392)) (node (lf 101715094462613) (lf 103366643826858) (lf 1666395641519816786) (lf 11677769774)) (node (lf 87971601793174) (lf 1053962173263995018) (lf 3227941) (lf 16108003440)) (node (lf 3288670247) (lf 66526963769429) (lf 3211625) (lf 3288670247))) (node (node (lf 11879456909) (lf 1466419) (lf 13282160193960214593576) (lf 10469965852)) (node (lf 50029859659795) (lf 139100906021045) (lf 1693419988130267224) (lf 933942)) (node (lf 2214830105) (lf 1974473) (lf 3522871) (lf 16912449656)) (node (lf 90068884478223274941366282) (lf 120960977617098) (lf 3342709) (lf 90068884478223274941366282)))) (node (node (node (lf 1006706695) (lf 11879686315) (lf 139103322218715) (lf 10939924496)) (node (lf 86321931657363) (lf 31339772796951) (lf 110016382146554406048989228) (lf 442403)) (node (lf 120407194820747) (lf 11953940565911115726914) (lf 3227907) (lf 933955)) (node (lf 1008894837687255184) (lf 14631461010) (lf 3260747) (lf 1008894837687255184))) (node (node (lf 900812294115631238) (lf 3154468879) (lf 53332555800609) (lf 10939990040)) (node (lf 47832446984211) (lf 12416614568) (lf 1974385) (lf 933923)) (node (lf 121508719730843) (lf 1908937) (lf 3522841) (lf 14630666330)) (node (lf 1482921) (lf 48934106587159) (lf 3318163) (lf 1482921))) (node (node (lf 95118293082253) (lf 7583703081) (lf 1908965) (lf 10940022812)) (node (lf 7969714099905612644488) (lf 1548349) (lf 2007157) (lf 11677876270)) (node (lf 1318945) (lf 14832738507) (lf 3162407) (lf 1876088)) (node (lf 3825541129) (lf 123709622493337) (lf 3309933) (lf 3825541129))) (node (node (lf 5570207763) (lf 92487031319405306755432466) (lf 1925227) (lf 95668115193886)) (node (lf 50031738707987) (lf 139100905971869) (lf 2072701) (lf 12482953274)) (node (lf 6509830173) (lf 1974417) (lf 3506491) (lf 6509830173)) (node (lf 102816082649227) (lf 1810525) (lf 3424633) (lf 102816082649227)))) (node (node (node (lf 4764852231) (lf 12685025453) (lf 139103053766861) (lf 9664225296)) (node (lf 117110136283283) (lf 1396146124410372118) (lf 139104127639725) (lf 1335363)) (node (lf 6862900449933387776138) (lf 1745101) (lf 3326211) (lf 15033172054)) (node (lf 417827) (lf 7852433491) (lf 3342675) (lf 417827))) (node (node (lf 1812062219) (lf 96768768688294) (lf 193520556769312) (lf 10201096216)) (node (lf 47832446984199) (lf 32439015923739) (lf 62129722695729) (lf 16912449571)) (node (lf 8117414157133615939732) (lf 58829979623499) (lf 3522845) (lf 128657893703776)) (node (lf 1876149) (lf 1540278906820018198) (lf 3490145) (lf 1876149))) (node (node (lf 17043571204103) (lf 132503030849709) (lf 1908903) (lf 10469531676)) (node (lf 7969822190145161560200) (lf 8389107771) (lf 112434676543674628493180980) (lf 548918)) (node (lf 53328528793629) (lf 1679501) (lf 3326251) (lf 15704408170)) (node (lf 15637749927) (lf 1794139) (lf 3457393) (lf 15637749927))) (node (node (lf 5570256915) (lf 4094107701) (lf 7181459499) (lf 10603905054)) (node (lf 87421711769747) (lf 4094107697) (lf 1711436585662906428) (lf 15369453626)) (node (lf 6509830161) (lf 16175079625) (lf 3408193) (lf 6509830161)) (node (lf 6862972516324592599178) (lf 53332555816989) (lf 3187075) (lf 6862972516324592599178))))) (node (node (node (node (lf 1204359) (lf 4094009387) (lf 68725987057741) (lf 3441021)) (node (lf 12013723795) (lf 12416622771) (lf 129758144512170) (lf 128653464518686)) (node (lf 120407060603027) (lf 1441184869865881632) (lf 139104597409980) (lf 138550948364346)) (node (lf 123705863954585) (lf 1728595) (lf 3547567) (lf 123705863954585))) (node (node (lf 13355901063) (lf 8707709976289488486540) (lf 139103322218701) (lf 128652524994576)) (node (lf 954862087519248530) (lf 3825655833) (lf 8855504637150434525356) (lf 15033720928)) (node (lf 85837127663781805736280076) (lf 1468213065706651654) (lf 3547567) (lf 933974)) (node (lf 1859747) (lf 16443416787) (lf 3539287) (lf 1859747))) (node (node (lf 5033517067) (lf 3288719405) (lf 13060772240729089523746) (lf 128653061865496)) (node (lf 48932092846101) (lf 103916399648939) (lf 16175145137) (lf 11677646894)) (node (lf 1288047087694594062) (lf 14698504331) (lf 3522847) (lf 15704342629)) (node (lf 11745435815) (lf 53332287348761) (lf 3309923) (lf 11745435815))) (node (node (lf 10035244966473436872716) (lf 1080961229026328720) (lf 127558517047462) (lf 128653330300956)) (node (lf 32437539397643) (lf 8389107741) (lf 1135041811574325428) (lf 1876022)) (node (lf 53328528793617) (lf 1974477) (lf 3408183) (lf 138554572243056)) (node (lf 8560118009301034123400) (lf 1558295504352788506) (lf 3506547) (lf 8560118009301034123400)))) (node (node (node (lf 1335443) (lf 3288702989) (lf 105181121531399715324264476) (lf 83572547584016)) (node (lf 14161436819) (lf 16443187381) (lf 68726792478797) (lf 138549069316126)) (node (lf 102815008776339) (lf 811075) (lf 3162371) (lf 1876035)) (node (lf 123705863938193) (lf 102158438020455122562727954) (lf 3342661) (lf 123705863938193))) (node (node (lf 92919001325703) (lf 3288719399) (lf 139103053652125) (lf 138548129792016)) (node (lf 47832447000599) (lf 8120639541) (lf 925743) (lf 15704809578)) (node (lf 103914386186389) (lf 1646791) (lf 3522833) (lf 15369715802)) (node (lf 1417379) (lf 14564368533) (lf 3490139) (lf 1417379))) (node (node (lf 909820593553113227) (lf 3288702993) (lf 893029) (lf 138548666662936)) (node (lf 119307280507029) (lf 103366643826842) (lf 1666395641519816754) (lf 15369355310)) (node (lf 10738720922) (lf 6241755211) (lf 3260709) (lf 933989)) (node (lf 7046766631) (lf 66526963769417) (lf 3309929) (lf 7046766631))) (node (node (lf 11879587985) (lf 63225878470707) (lf 16175145129) (lf 138548935098396)) (node (lf 32437673615371) (lf 103916399599773) (lf 1693419988130267192) (lf 983094)) (node (lf 53328528777241) (lf 1646737) (lf 3359035) (lf 53328528777241)) (node (lf 102816082665643) (lf 120960977617050) (lf 3252619) (lf 102816082665643)))) (node (node (node (lf 1543577607) (lf 12684992683) (lf 123709890977949) (lf 95667175669776)) (node (lf 99516071190675) (lf 1396146674501828646) (lf 139104396091627) (lf 1335350)) (node (lf 120409073901723) (lf 1679561) (lf 3260675) (lf 983107)) (node (lf 1335331) (lf 1744981) (lf 3342667) (lf 1335331))) (node (node (lf 1006739467) (lf 3154436111) (lf 193520556802136) (lf 95667712540696)) (node (lf 30238650327047) (lf 1531963) (lf 7584194665) (lf 1335410)) (node (lf 121508719763613) (lf 1646729) (lf 3244315) (lf 14630715482)) (node (lf 1876137) (lf 1540279456911474758) (lf 3375457) (lf 1876137))) (node (node (lf 112710479126669) (lf 7583703057) (lf 1941733) (lf 95667980976156)) (node (lf 7969822190145161576596) (lf 4094124085) (lf 68727597867123) (lf 11677925422)) (node (lf 18144022470681) (lf 15906480331) (lf 3309863) (lf 16912449637)) (node (lf 7046897705) (lf 123709622395033) (lf 3244399) (lf 7046897705))) (node (node (lf 1812127763) (lf 102816485367955) (lf 7315742819) (lf 10603642910)) (node (lf 50031738707979) (lf 139100905906333) (lf 68726792364093) (lf 119859250413626)) (node (lf 2214797329) (lf 16175079629) (lf 3522875) (lf 2214797329)) (node (lf 129205167055019) (lf 53332555817045) (lf 3449251) (lf 129205167055019)))) (node (node (node (lf 2617434119) (lf 15906250925) (lf 121510733389981) (lf 9664380944)) (node (lf 99516339658901) (lf 1515577) (lf 139104396091597) (lf 704547)) (node (lf 8043492070650799079562) (lf 1876173) (lf 3350935) (lf 827478)) (node (lf 811043) (lf 6241853525) (lf 3359063) (lf 811043))) (node (node (lf 2885804043) (lf 11812593834) (lf 15101304993) (lf 10201251864)) (node (lf 87421443301523) (lf 1414163272303001642) (lf 1657386792527921200) (lf 16912769148)) (node (lf 8117414155484147122316) (lf 58829979607051) (lf 3359007) (lf 131956428636256)) (node (lf 1026919682631073954) (lf 1777753) (lf 3514795) (lf 1026919682631073954))) (node (node (lf 25840603766799) (lf 97318524493969) (lf 1859783) (lf 10469687324)) (node (lf 1269787) (lf 68723570860061) (lf 112434676557187076642734132) (lf 704566)) (node (lf 18144022437905) (lf 15906611405) (lf 3211569) (lf 15704457322)) (node (lf 12416589993) (lf 51133398278171) (lf 3482023) (lf 12416589993))) (node (node (lf 5570453523) (lf 3825639445) (lf 7181262891) (lf 119857371365406)) (node (lf 87421711769739) (lf 175925887434800) (lf 1711436585126035516) (lf 128655343566906)) (node (lf 88521357631641) (lf 15101141137) (lf 3440961) (lf 88521357631641)) (node (lf 8633859947400709554314) (lf 68725718605901) (lf 3219847) (lf 8633859947400709554314))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dbe12b824d0c2d 0xd8a3b8c3330645 0x183429f4773865e 0x5143bac57b0a7f) (w 0x1de6306857a8eef 0x19223bdc7750605 0x1df63b2873f07a2 0x16123bfc0f30289)) (q (w 0x14942c145858a4e 0x17d23c0c545060a 0x1e162bf87838bee 0x95c182478789de) (w 0x1e2e07986f88f13 0x17d43c6c5f70b75 0x13c43c8c43d0f1f 0x1e560b4843c8f27))) (q (q (w 0x13c23cbc53f0b6d 0x17d427847998566 0x18342b7479b8a42 0xc123cec5b70adf) (w 0x1b1a3cfc4f10f0a 0xd141f647a1895e 0x1e961a987708f47 0x1e9e1b4836f0645)) (q (w 0x90a2a3c5270a8d 0xff433447a983ee 0x3f40a747ab8e66 0x1ebe19283628f5b) (w 0x5a43d8c0bb0efd 0x1ed616d86688f67 0x1ede0a88085029d 0x1ee633a81f70cf1)))) (q (q (q (w 0x10f23ddc0c102a1 0x3cc0a347bd82f2 0x1f063d283628f7f 0x1f0e0b481650c45) (w 0x197a3e2c4ad0e01 0x1c6c31f83fd02fe 0x10f421d83c507a2 0x6240a847c782aa)) (q (w 0x1f2e15482968f93 0x141a3e6c2dd05fd 0x15ea3e7c2170436 0x1f4e15f87d18ade) (w 0x1f5633083450ccd 0x1f5e30186050b71 0x423ecc2f3059d 0x14a430047db8d42))) (q (q (w 0x1f7e2df85bc8fbb 0x1f8e21d87e18b06 0xa6c290c5210ad1 0x1f963cb843a8ad3) (w 0x1f9e30186050af9 0x42c00847e98606 0x18342d447eb820e 0x15d23f6c5b70b53)) (q (w 0x18142b847ef8a4a 0x16ba3f8c5410ae3 0x1fac37b47ef8fde 0x1a8c00847eb8d36) (w 0x43408281090d47 0x16a430047eb8fd6 0x1fd621087448fe7 0x423fbc7e30605))))) (q (q (q (q (w 0x1a9c00847f98d7e 0x3fc34d80108d4f 0x17642a7469b81fa 0x24e04981ab0a62) (w 0x108c298c36b0645 0x14c23fdc443084e 0xd9419145318826 0x1ffe1eb83d50ffb)) (q (w 0x108c19148018ff6 0x1f841814803884e 0x1aae3558010900b 0x13c2403c60d0ac9) (w 0x161418148098f0a 0x2036403857a9017 0x14942b5480f8536 0x204e2a2829b1023))) (q (q (w 0x205622b84590a09 0x150c40bc5f70b45 0x206e306859e9033 0x14842a1481d8be2) (w 0x208604280c4903f 0x1ca234bc6970021 0x209636f88238552 0x1bba20ec41d0645)) (q (w 0x209e37186df078a 0x180a414c81b0b6d 0x14942a246038c0a 0x15163bc859e8a4b) (w 0x1de637182a90e85 0x1582415c113029d 0x14662a782750a32 0x153e39086a1037d)))) (q (q (q (w 0x141a350c5890629 0x6fa416c45708b2 0x154a35fc7590d7e 0xfc228fc1ab0a3e) (w 0x2241f74553868e 0x20c605f814c905f 0x44c0a94833821e 0x20de0fb8488906b)) (q (w 0xb0441cc5710acd 0x4241ec29d1077 0x18142d5483f8222 0xf8c421c5a11083) (w 0x211e1c483e2908b 0xfb2424c3710ecd 0x12b4343484b868e 0xb6c337484d8d12))) (q (q (w 0xb6c381484f85ba 0xb9c36c48518cd6 0x1e040a448538cae 0x1a4e34980108f03) (w 0x2041d98131014d 0x198c071872c814f 0x215e0fa823e90ab 0x1b4a291c5230bb9)) (q (w 0x1b422eec75b0962 0x17762ee84af095a 0x216636383c50dad 0x1b2c42dc4b10e79) (w 0x1d14201872c90bb 0x88c244485f8cc6 0xd6c2554861842e 0x92c182486388ae)))))) (q (q (q (q (q (w 0x17962fb85e490cb 0x1782433c3530699 0x21ae2bd88698c1a 0x21b60d981b90569) (w 0xc02437c1df04c9 0x21ce27e88718fce 0x159a43ac7e709f9 0x21e62f188778c0a)) (q (w 0x12a23eec7dd0bc1 0xa3416744a988ae 0x1f44160487b850e 0x21fe2fe850e90fb) (w 0x178a440c4d70d19 0x135c39445e38c0a 0x133a441c7270e56 0x9b42f0c5290bc2))) (q (q (w 0xce401a48858af6 0x2226154875e910f 0xa440c8810d1d 0xa62287c5110a1e) (w 0x54a288c5290aca 0x1342294c111105e 0x854100456589ae 0x222e1218241105f)) (q (w 0x90a446c2d50601 0x222e44581a10346 0x223e15382a90c99 0x1b5a448c7d10585) (w 0x1b020f5c70503d6 0x45c1f748938552 0x225e1b68322912b 0x13f2293c5270aed)))) (q (q (q (w 0x15bc300457789ae 0x124025848a9133 0x22761a283629137 0x121a44fc2a90609) (w 0x7a412148a1892e 0x7dc11f48a38382 0x135416a8508914b 0x22a624b8504914f)) (q (w 0x1072455c26f09a5 0x22b61f6841d8832 0x22be180880d0531 0x22c61fa84d50a11) (w 0xafa459c11907dd 0xa4428248399072 0x87c11f48b58a16 0x87411f48b78436))) (q (q (w 0x8fa45dc2171173 0x12412148bd83b2 0x230613782c0917f 0x129a461c3a70725) (w 0xdbc20e48c5898a 0xec428548c7832a 0x16662fe85989193 0xc541c588cb8b12)) (q (w 0x233e26a84f0919b 0x14c241fc83f0e6d 0x91412045318822 0x234e234846691a3) (w 0x934369824b0c51 0x70414d48d58452 0x2366012815291af 0xc8a46dc4130645))))) (q (q (q (q (w 0x21dc2d548dd8756 0x236e20888da90ef 0x135c46fc3cb09e1 0x9a40d9826691c3) (w 0x9a626a84ee84cf 0x1ff2471c1f90485 0x18d4008436b86d6 0xc43f85888c6b)) (q (w 0x6b400847fd862a 0x21fe1be8322835b 0x1412472c2d50a15 0x3a432f48e7875a) (w 0x6240a748e98e36 0x23b6402843891d7 0x1422477c1871065 0x142436c48f1882a))) (q (q (w 0x146628c81aa91e7 0x10e247ac8190771 0xd541f748f78f2e 0x2b40a248f987e6) (w 0x23f6302854091f7 0x9bc1f188770531 0x88c28248778712 0x2406173830091ff)) (q (w 0x10f2404c8090601 0x24161dd89039052 0xc8a2d5c8fd0b55 0x21fa47ec3d707aa) (w 0xa44166437786ee 0x1e5c21e428b8516 0x51243fc1470f2f 0xfec1f2490781c2)))) (q (q (q (w 0x22f645e82429213 0x242e1f187ed0871 0xd2486c4bb09dd 0x15e42cb41e583ca) (w 0x243e00183410a3a 0x53a488c18502a1 0x6140a549138206 0x204640885a48297)) (q (w 0xa6248ac17d0c2d 0x207c14c491784da 0x10e248cc145103f 0x5122d1c5a30f1a) (w 0xbcc32b478d8f2e 0x23cc1fd83fd0db2 0x19d2479c3f507f6 0x163c18a491b82d2))) (q (q (w 0x247644984f08b1f 0x16923f3c7e709fd 0x1e7421d45a58b7e 0x17042c28900923f) (w 0x15b62c3856c9243 0x16f42df860909fd 0x182616f82c08b7b 0x512491c7ed0875)) (q (w 0x17f42c449258176 0xee22c4c3150b86 0xd8a493c5bb102e 0x16dc21b49298692) (w 0x167e2cf860d1257 0xeea306c0f307c9 0x163418a459f8b3e 0x24b63c784ec8b1b))))))) (q (q (q (q (q (q (w 0xc52497c8930601 0x16fc2d748cb9196 0x24c605d82988b5f 0xc02490c9210871) (w 0x2ec36047858f0a 0x24d620887a29267 0x17d62fb85f51239 0x23ea48ec46909d9)) (q (w 0x1164272415782ae 0x139e22c84e689cb 0x9e2224c1a70891 0x68c0fe4279834a) (w 0x8060d1820083fb 0x138a0ffc1a303fd 0x115c25344e388b2 0x11ce22a8472894f))) (q (q (w 0x1292255c4570955 0x68c41744a588ae 0x7b60cd81ec905f 0x1372226c44d08d9) (w 0xc2c1a0446d88a2 0x137622884de8683 0x9ca13ac19d04e9 0x113c24a4273833a)) (q (w 0xe3e186838e892b 0xe321c5c30d0715 0x6640e1438d861a 0xc9e18483268387) (w 0x23120cfc19f088d 0x1aec41f444788ae 0x20fe185890e89bf 0xa462c15f0efd)))) (q (q (q (w 0x1474001451b8a36 0x144e28980028a3b 0xa28ac5150005 0x15240d540038a2e) (w 0x15262a581aa8a2f 0x6aa2a5c54d0355 0x162c18a41ab8aa2 0x15362eb84b2862b)) (q (w 0x14e2259c5db0965 0x17dc29945398c0a 0x14b62ef852c8a67 0x14ba29dc5bf0a75) (w 0x161c29a452f8b0e 0x14f62c3853c8a6b 0x15522a8c5fd0b85 0x17fc28945558bfa))) (q (q (w 0x15262ff85488a27 0x171218ac5ff0629 0x17bc28a45878bde 0x152e2f7854a8a2b) (w 0xa2c5c5d90b29 0x16d428d40038bb2 0x16362da858c8a37 0x14722aec5790ab9)) (q (w 0x684008451d8af2 0x6c60d880108343 0x420d3c1a70021 0x68c0084197832e) (w 0x6960d280108347 0x420d7c1af0021 0x19cc00845798d3a 0x16d635b80108b2b))))) (q (q (q (q (w 0x422dfc6b30021 0x1aec00845c38caa 0x175e35780108b8b 0x6fa008c6150021) (w 0x340df40098012 0x3e00781be801b 0x67e225830f033d 0x111a0dfc4530891)) (q (w 0x3a4304444786b6 0x3400481a48893 0x176e16d83008bb3 0xb4c167821703fd) (w 0x17be2d581468bbf 0xee22b1c51b0ac5 0xa622fbc4f1103a 0x38c49245fd8ada))) (q (q (w 0x181642183e68bff 0x129a304c5ab07cd 0x40416746158446 0x19ce172851e8cab) (w 0x1a7627f87f307c9 0xc0a357c51d0b91 0x38c47d46b3848a 0x1aee3f983e28d6f)) (q (w 0x13ba421c8430771 0x243417f490f896e 0x182c30385850f06 0xfd4449885309fa) (w 0x1b5436b84d7084a 0x1b3c19184230db2 0x21d4480490d8da6 0x17da429c85302e2)))) (q (q (q (w 0x224c42945f7815e 0x195c1fa83830c2e 0x1b5c48686d909ae 0x1b3c19184250846) (w 0x16ac1f148538daa 0x3a435d84fc921b 0x132c1f146bb85be 0x24e63ba8300926f)) (q (w 0x2b41dc85450609 0x18dc33a83cb0566 0x63c0c681830ede 0xc941de493b82aa) (w 0x1234242493d86c6 0xe9c284493f888a 0x250e13789189283 0x100c17387e909f9))) (q (q (w 0xbcc28447e989ae 0x1fa60b887e8928b 0x122c4a3c21b0955 0x2bc1dc4949890a) (w 0x61c31b83cb1297 0x14fc40d85ff0cea 0x1b0444983050af6 0x24ec32b83730ede)) (q (w 0x1b5436981550712 0x1b5c42984430d8e 0x17de15685f6929b 0x151417f494f8d82) (w 0xdcc057876f0772 0x142416a82b30d82 0x214c4a784d70db2 0xeb41df86d30dae)))))) (q (q (q (q (q (w 0x1b1c1c483d50c6e 0x1b543678323129a 0x229c278454586e2 0x206c2c285f10602) (w 0x16342ea48a78b4e 0x1abc0cf45d5892a 0x240420188748d5f 0x25361a283f090eb)) (q (w 0x13ea4a7c7a30bb9 0x21a430184cd127e 0xc0c1a2857b0afa 0x55426b82e70bba) (w 0x2cc02d86ae927f 0x5140a384cd0172 0xfc425f80df09d2 0xd1429f88690a46))) (q (q (w 0x129c2bd858108ea 0xb54111848d0606 0x24fc36c88f10a0a 0x195c4a78387074e) (w 0x6343b786170cea 0xf2c31b8191030e 0x1b3c19186910d8a 0x55436986d510a6)) (q (w 0x206c3d783b6897f 0xc0c253857b068a 0x23c428282d50446 0x5543b7893f0db2) (w 0xe1c49d865706e6 0x253c1d386d3129e 0xc8c22186c7097e 0x1b5c36a88530d9e)))) (q (q (q (w 0x12fe1b885450d92 0x253a274c15f11f5 0x1b2425f83a306e2 0x214c36783230a8a) (w 0x148e20186ba897f 0x24922a2c3451291 0x126426446bb81be 0x38c20183e28edf)) (q (w 0x214e148850a8f5f 0x1414285829109c9 0x24ee0ba88ec91e3 0xc8a49fc1d70899) (w 0x142c217c42d085e 0x5a40a886749293 0x239e1d588e6929f 0x174c24a495191e2))) (q (q (w 0x174e0cf84ce892b 0x13c24a9c3350991 0x173449fc4ed127e 0x1fc1c54315862a) (w 0x14222e6c4cf099a 0xc4c49f488d911a 0xc043f0843892ab 0x173646585cc92af)) (q (w 0xd2e08d834b07e1 0x70a465c0bf0d25 0x249c21c49598aae 0x257616d893a92b7) (w 0xb444afc28904f1 0x5124b1c2d312c3 0x42416849658fca 0xe4a4b4c1fb12cf))))) (q (q (q (q (w 0xeda4b5c3f1011a 0xc8a4b6c81b070e 0x251a20fc41f0836 0x251e242848b06be) (w 0x15662a5855903d9 0x40c4b7c181029d 0x16f62de843a92e3 0x1b0a4b9c40905be)) (q (w 0xd643b846c384de 0x25ac1f649758756 0x25de16e830092d7 0x142a4bcc2dd0605) (w 0x9e24bdc49d05e2 0x25f616682d10116 0x25fe0b180ad1209 0x142a148c29109cd))) (q (q (w 0x260624e84e785ee 0x12fe18c831d097d 0xf924c1c2dd11d9 0x16a41f049858fda) (w 0x1f863f0843c930f 0xc8a4c4c7df0879 0xfec495498b86b2 0x263e02a8070931b)) (q (w 0x25aa4c8c4a10a0d 0x251e2a28947063a 0xc8c4c9c3a30f45 0x25aa4cac33312ea) (w 0xc4c19349978686 0x1dc28e883f0b26 0xf841f18021008a 0x7f2189c3b9076e)))) (q (q (q (w 0x15242af45938436 0xe9c3d1425984b2 0xf1c4a543a78762 0x157e1a289468a93) (w 0x19d24a3c41f07e1 0x5a430b865712e2 0xc9a30bc17d02ea 0x252e1dc83b70042)) (q (w 0x135c27684b709f1 0xc8c24d88f09333 0xc4e1c483129337 0x125c19988e707b1) (w 0x264e1d58992933b 0x16ec30187831331 0xc124ccc4370b72 0x13f24cfc4f30976))) (q (q (w 0x1e3c21c47d78fae 0x94412a851e8f1f 0x17d62fa85ba84a3 0x5224d0c4cb0531) (w 0x224c36b49a38176 0x12ec30b8304934b 0xc4c36489a509e6 0x161440d85a90f06)) (q (w 0x1b142e085b70b76 0x1b1c36a86d70d22 0x1b4c23a86cb10b2 0x1eec07f88ca8c2f) (w 0x195c33a8151029e 0x5ec31b817502d2 0x185c369c43902aa 0x12ca30bc6cb10b2)))))))) (q (q (q (q (q (q (q (w 0x13f4109827d0a3e 0x11d434886cd09f2 0x75c2dc8603096a 0x16ec3c184f109da) (w 0x10741d388a88427 0x12cc18986c88967 0x1b641b3836d0646 0x1a4436286cf0426)) (q (w 0x24ac2d4881b08ea 0xc4a109c4370daa 0x232e2d4881b08ea 0x232c364836d0839) (w 0x1a4436286cf0b6e 0x1b6445484370daa 0x185c10984d509ae 0x216436386d50dae))) (q (q (w 0xcac2cf42138d96 0x133c18a86c1052a 0xc8c23b848f072e 0xdb427c84ed09e2) (w 0x21a4301878306ce 0x1b3c2db85b90b76 0x135c25a86c50d9a 0x177436886d9086e)) (q (w 0x13ca247c6d50d8e 0x143c14a86a10656 0x11ec19e833f09a6 0xee41f08021016a) (w 0x223214ac389076e 0x1b3c449836d083a 0x19d44898656867b 0x554364816902ea)))) (q (q (q (w 0x136414a86c9067a 0x1e0c36085f509aa 0x161440d85a910d2 0x1b342e085b70b76) (w 0x177436886910d8a 0x1b54109848f0da6 0x1b2c42c86c70dae 0x554054894e8427)) (q (w 0xcf61b38896852b 0x123e28b807b0a1d 0x125c19988e70645 0xc5c18e83d889b3) (w 0xd8c025814e8c2f 0x1b4616a892e8d23 0xc4e40d85a90625 0xf8a369c4390b6e))) (q (q (w 0x158413945ef8bde 0x15861e2843c84e7 0xc54276832b1209 0x12d436286cd0f22) (w 0x1b361948362862b 0xfc4046810b0d26 0xfd42ee87a3068a 0x102432b83fb0d92)) (q (w 0x1a4e36c86cb0426 0xc523c8c5b70879 0x101436b84d71266 0x1b1c3658213080e) (w 0x216436a86930db2 0x9bc45743158d96 0x2a40a9469385ba 0x1e4440d83b9111b))))) (q (q (q (q (w 0x40c1f783870d8e 0xc5433a86c907ea 0x84c1fd84090cae 0x1b2c42c86cb0db2) (w 0x121c1a481fc862b 0x24b421e41fd890a 0x1b662d285e68ceb 0x1e4618e849f11e1)) (q (w 0x17d426a86d10a11 0x10f42e085850dae 0xc5410983f50d96 0xc8a18ac6cb10b2) (w 0xd6c30a45f586b6 0x129a30ac5090a0a 0xe241dc46d1863a 0x22be363829510b3))) (q (q (w 0x135414c88f30d85 0x17c444984f1052a 0x206c36b86c10ada 0x84c21a88af0b4e) (w 0x1b2436a86cb062a 0xa561c483b68427 0xc5410989711235 0xc540ba86570d96)) (q (w 0xc5436589150d96 0xc5626b88088427 0x265a361c7ef0585 0x200c4cd44138826) (w 0x1b3c25f836a8d93 0x23c1c942138426 0x1b2e07483e2897f 0x1b3e01280890341)))) (q (q (q (w 0xff437882f30cb1 0xfec4c146d787f6 0x22be0fc84889127 0xe8413f80750125) (w 0xf8c0e8820f018e 0xc041818127024a 0x16dc2c2853d0b52 0x1a5a03ac2db0b82)) (q (w 0x1024490409381fa 0x4962cd838e818f 0x9fe173840911d9 0xb4a1c7c2b30ddd) (w 0x1240d143a183ee 0x232e25786ea8a7b 0x23ce16181e9047d 0x245632c895d0db5))) (q (q (w 0x25e2049c0ff0125 0x12b437447e78fce 0x24860fd82d29237 0x1b02495c3c70dbd) (w 0x84427f492d8962 0xf441598956925f 0x253e25886e89267 0x25c607580ef0a39)) (q (w 0xb84180828109f9 0x91c12485168503 0xb744488978848f 0x10a421283229307) (w 0x25761fe895c932f 0x1e540aa81510ced 0xa24169499b887a 0x20124d3c2d1134b)))))) (q (q (q (q (q (w 0x1b6c4cd82db02ea 0x41c08c80850cb2 0x90c0e488270d2e 0x1b8c1a3823f048a) (w 0xb441c487ea900b 0x9b432c86db09a2 0xa4c173897909ae 0x36447383ad0de2)) (q (w 0x1a5a051c2d50146 0x1fae373800f001a 0xb441fa841f1229 0xe24370880507de) (w 0x28c05483b9070e 0xdb431c8323006a 0xacc16a836306ce 0x21a41828303053e))) (q (q (w 0x17042db85851036 0x91437384c5087a 0x98c30c817d0dbe 0x76412e87eb0dc6) (w 0x1332051c23f0486 0x1b9c3e0480589ae 0x266e1988319122b 0x242a4d4c19301a5)) (q (w 0x243f549ab87fa 0x26be22e823a935b 0x120417a88bd1359 0x196447385091302) (w 0x1b9c1fd83fd0de2 0x264c37083ad0756 0x59c1fd86d29363 0x26d6131823e9367)))) (q (q (q (w 0x26324dbc1f705a1 0x1bc41fd86df0626 0x11d434a86dd1152 0x1b8c4ba83bf0dda) (w 0x264c37083ad06e2 0x266c189c3670646 0xe244c3498d8dce 0x26c421b86df0b6e)) (q (w 0x264c370833b077e 0x1b041b189878dda 0x263437587c1095e 0x210c1f3498d8dce) (w 0x5441c480df0152 0x1b8c22086df029e 0xcec37086ed131a 0x1b9c3e083631326))) (q (q (w 0xbbc02c4843877e 0x196436d813d0276 0x23ec35b88c501be 0x169c1b185470692) (w 0x2b437683890772 0xf5436f863902be 0xdac1b28619075e 0x25d41df844106e6)) (q (w 0x110642186770dce 0x22a430c89b30de1 0x1b7c25786eb06ea 0x1a5436e89870d82) (w 0x11d43738975077e 0x19dc1b186ed075a 0x110622086e31086 0x1ade1c4883f07cd))))) (q (q (q (q (w 0x1f02220c4411229 0x1dfa3e0c6e71326 0x1b82421c38911ea 0x26a2220c7c10882) (w 0xd43f5828d05ea 0xee40e381c90152 0x1bb40df838908ce 0x130425083db0dbe)) (q (w 0x1b044ba88e70a12 0xc8c1d683af0962 0x50c373899b06ce 0x59c21e85b71036) (w 0x1b8c1df83750c32 0x1ba425686eb06e2 0x11fc16243db8882 0x1306263824088ff))) (q (q (w 0xe2427c84770999 0x1bbc36f86ed09ae 0x180c1ed86f107f6 0x10f42db85b910d2) (w 0xdc437183bf02ce 0x12b437583750c32 0x30a1edc4410dd2 0x12c0a7815301a2)) (q (w 0xd8c1a680050016 0xd9c1ee83db0cee 0x110437484ad0dd6 0xf6e05f815281a3) (w 0x117426044778222 0x80445b84c88983 0x1a5c05181190472 0x6fc26084670392)))) (q (q (q (w 0x1b041df83ef0dda 0x1b8437783710962 0xd9c19183a301a2 0x1ba425686eb1336) (w 0x28e37389750882 0x1b84051834706c5 0xe8c42540a381a2 0x25d44cd83670646)) (q (w 0xe4c3d140d18dce 0x1bac25686e91326 0x2c373897501a2 0x28c231824281a3) (w 0x12b437481f90916 0x119412143a38dd6 0x131423282408883 0xa5437647c191ce))) (q (q (w 0xfec21b85b71036 0xc941df87c10de2 0x1b8c37086df0146 0x266c1b3832306e2) (w 0x34606883a30dce 0x28a1d1c3890c09 0x346068804d0882 0x206c2db817d0879)) (q (w 0x1baa302c6ed052a 0x12c425786e90626 0x266c37380d10d82 0xc4e1fd843681a3) (w 0x1bbc31c84d70f31 0xc4c37183d5086f 0x206c2f885b7077e 0xc941df8799852a))))))) (q (q (q (q (q (q (w 0x117c24247c18146 0xa541c488448fd7 0x212e4148794908b 0x1b9c18e836b0c2d) (w 0xf8419d87ea918b 0x23f421b47eb87f6 0x21041c487eb0dc6 0xa5440d85f10b42)) (q (w 0xc941df89930dc2 0xc8c47386f10146 0x1bb4373899b118a 0xdc418986e2886f) (w 0x1b7c14a881b0b6e 0x231419189930dc2 0x1bb41df86e71336 0x20fa189c0a3064a))) (q (q (w 0x1cc1ff80b90082 0x21141f38145028e 0xca406f81550d2e 0x894111813f0282) (w 0x1ebc32c83130956 0x11d4068869509ea 0x151c1c483af0756 0xa542d088410b4e)) (q (w 0x231419189930dc2 0x1bb41df86e71336 0x1b7c21b80a3064a 0x1dfc0b4840e844b) (w 0x20fc2c580b90b66 0xb0c1a780470682 0x1b6c079884507ce 0xe2434a812305e6)))) (q (q (q (w 0x21042d385270a8e 0xb5437882950b42 0x23f40ab86388627 0x38c42283fd0dc6) (w 0x1a5c03983130cb2 0x89437885090652 0x1b7c14a85a70a8e 0x3440518325077e)) (q (w 0xeb41d5839708ea 0x231419189930dc2 0x55e37686e71336 0x19640c187c70dc5) (w 0xb0c06f80e9029e 0x1f04378850905aa 0x90c0f481f70db6 0xeb41d586ef08ca))) (q (q (w 0x206c2db85a70a4e 0x55c33b86df052a 0x231419189930dc2 0x1bb41df86e71336) (w 0x1b7a0abc0a3064a 0xc8c4c986e10f32 0xc9437683bf1336 0x1bac26c86f10146)) (q (w 0x23140ab86c1095e 0xd8405141578dce 0xc4e26b87d6844b 0xfb61f8808d07d9) (w 0x28c1948697044a 0x346373897501a2 0xdd437186050c31 0x1bac19283bf06e2))))) (q (q (q (q (w 0x55c37486df095a 0x28e06886e10146 0xc52068c2630481 0x60c0a7415785ba) (w 0xf821ffc101044b 0x1a5a207c4390fda 0x26b221bc113021e 0xde447e458b8dce)) (q (w 0x181601380c28b67 0xb323ccc1c70475 0x162045c2d10116 0x88609d813d0442) (w 0x19423e0c0e3028d 0x10741f7417382e6 0x1f5e17386508f8f 0xc0a3f5c26f099d))) (q (q (w 0x203c18247ed9122 0x231604381a4908b 0xfcc1f883a51315 0x219e433836291cf) (w 0x258a47ac0491115 0x684121491583ea 0xa9c42249878346 0xb6c0b88302908b)) (q (w 0x122c2c984849317 0xd8c19788e68b27 0x264e13784d0931b 0xa5a4cdc26f052d) (w 0xa424d4c57b100e 0x2240a942918a02 0x30a4d6c1110a03 0xe4a4d8c0050016)))) (q (q (q (w 0x25043e349b3874a 0xdaa18cc3190832 0xd5c24547c7884a 0x2ec1dc4357890e) (w 0x1a2407086689283 0x102421c49b98e02 0x126624c84869377 0x1d4400680090b69)) (q (w 0x26fe0888830937b 0x27060d181a10475 0xb424e1c00d0012 0x3c4e149c58226) (w 0x271e0f7823e9387 0x1a14004800d0b29 0x13924e4c685001e 0x273628389cb8762))) (q (q (w 0xd6c25449cf8a16 0x43c0a944a98992 0x13c24e9c0bf13a3 0xa34166478f8f1e) (w 0x12744e6897a93ab 0x23d4121497b85e2 0x2736178897c91eb 0x222a464c8c909c9)) (q (w 0xb424ebc24303e2 0x27524ecc1ef1176 0x23242714287850e 0xfec1fe866e89c7) (w 0x44c08786a69193 0x61c0a849d58df2 0x1be41fe865a93b7 0x277e24b84c893bb)))))) (q (q (q (q (q (w 0x2786214835d0281 0xb3a4f1c11705a1 0x1ce24f2c87b04f2 0x279e46486610812) (w 0x172a2d1c5a310b1 0xd7c25349e98aaa 0x27ae0fb848a86bf 0x5444f6c0250f51)) (q (w 0x217e4f3885e93df 0xd7e283835f0a11 0x9024f8c1c90481 0x26a417f49f3838a) (w 0xde41bf83229353 0x27d6012824086f3 0xd64401841d0861 0x12621acc3b1085e))) (q (q (w 0x214c454449983e2 0xd642854853892e 0x125c28343598a0e 0x27e6258868693ef) (w 0xfba4fdc3810645 0xfec33f49fd821a 0x2806257868893ff 0x18ea2fbc3cb0bed)) (q (w 0x18e2501c7050796 0x11ca502c6ef0796 0xf2c3214a07866a 0xf1c3a14a09878a) (w 0x18fa505ca090c9a 0x682506c71d07a2 0x1ca2507c111022a 0x13ea505ca0b141a)))) (q (q (q (w 0xf1c3a04a118fba 0xcdc01a4a138c96 0x216436c84d2942b 0x7741204a178712) (w 0xd343b941dd83c6 0x7d44624317862e 0x165a50cc2cf05a2 0x5f4340455d8aba)) (q (w 0x23f22cbc7c30c26 0x27c06e47c393c2 0x2786270832291fb 0x1fde16d81750fed) (w 0x286e05f80c10d2d 0xa42223c21f088d 0x282450642918762 0x176600785d89413))) (q (q (w 0x25ea506c0c11221 0xf1c4bf497b8372 0xc66190831892ff 0x245213fc17504fd) (w 0x5ec49949158016 0x1d607480749267 0x19250ec21b094d 0xd32032c5150a56)) (q (w 0x21ca295c04b07d6 0x10541f64a1f85ce 0x288e01281509443 0x2632512c3f507dd) (w 0x86c1004a27868a 0x1322514c481009a 0x8fa22ac45508ae 0x3fc0a74a2b8092))))) (q (q (q (q (w 0x28be1a2888a945b 0x12aa518c2df0aed 0x261a1abc48706ae 0x3c2e244ab801e) (w 0x28ce3aa8009001a 0x28d639688590e39 0x135c3954a378e82 0x7c411d4a398e4e)) (q (w 0x1ebc3f984fc9477 0x28f604282ce8fe7 0x264625084e31321 0x1d543a884d70eb1) (w 0x1fe426b89bc8eb3 0x24006800f0b8a 0x3c0d347598eb2 0x28fe2298009001a))) (q (q (w 0x1d8a520c00f0341 0x1cd2521c76709ae 0x1bba522c66b0806 0x29263768a4789ae) (w 0x22c168804b023d 0x281650286de823f 0x1652525c10d07e1 0xf2c42c4a4d93ea)) (q (w 0x273c36884e4949f 0xc9446944e586be 0x234e45d82cc8da3 0x29461ab821f090d) (w 0x15da529c81b149d 0xc4c21c47dd8fba 0x295613782988627 0x142252bc2ed059d)))) (q (q (q (w 0x242eb48ff91fe 0x29663a4800f001a 0x68a52dc1ef0115 0x198252ec00f0012) (w 0x18fa52fc0f301c2 0x1a9a530c0bb0156 0x298e006800f0012 0x299607480f30ca1)) (q (w 0x1b7a533c0e30cb5 0x29a65308639015a 0x57e0af81630c45 0x298a535c00d0021) (w 0x3c4de4a638e76 0x29b605d829a937b 0xc02537c0af1089 0x7b2538c2a702c2))) (q (q (w 0x29ce15f82c10086 0x1e0253ac4ad0e7d 0x264a53bc24b00be 0x100c3f949938712) (w 0x1b0c1f247f385ce 0x1c8c25687248d87 0x84a53cc9810942 0x22f41094a7b847e)) (q (w 0x29fe02f867c94fb 0x1632540c7df0875 0xb843394405880a 0x2a0e07f87da8ce7) (w 0x2a0c0a74a858f76 0x2a26080814e950f 0x1b1a202c4070809 0x9dc1674a8b849a))))))))) (q (q (q (q (q (q (q (q (w 0x70a547c105151b 0x266c00f8a730352 0x15bc4038a5504de 0x2a4e00f81c29523) (w 0xa8e15582a30a3d 0x1c8a155c1f511a5 0x4143ed48d3895a 0x2536086894c952b)) (q (w 0xe8254bc0fd1061 0x243c27d4a99810a 0xb12487c6030f06 0x28e43f54a9b83d2) (w 0x15540e147eb8e4e 0x7c54ec5170aab 0x2a861a283ec953f 0x1732551c1c91115))) (q (q (w 0xf3c1fd840710d2 0xc54439857b079a 0x2a3c2a745cd8602 0x143a552c7db03de) (w 0x152c24a4aa781de 0x152e1b88724892b 0x2aa6130825d0a9d 0x1c72555c0550a9d)) (q (w 0x25c42e44aad86e2 0xb043f5801f033e 0x15bc43487cb14aa 0x13d434f8709100e) (w 0x2abe393826f05ba 0xcb41a884b90ba9 0x15dc27d8211073e 0x18043e684f109de)))) (q (q (q (w 0x28e4557857b0be2 0x1c7c3848729104a 0x1b7c39382dd09ea 0x2abe2b6899a8423) (w 0x146c2ab855b1521 0x84433e4a918086 0x2ace0b48aac9563 0x2ad6221842506f1)) (q (w 0xe2a55bc3730c3d 0x133c269859d09b6 0x2dc23e80f312e2 0x295415f82c10162) (w 0x15ec403856f10d2 0x209413782dd0602 0x1c2425687251566 0x2ac436f87270d3e))) (q (q (w 0x1c7226dc67d0dea 0x16760b48165156e 0x23a24b8c3fb0875 0x54a558c0df044a) (w 0x2ade0548ab381be 0x201c2b78a550582 0x2140d04ab984de 0x5440a7824113ea)) (q (w 0xc043e68155048a 0x2aee16e8ab90af6 0x2a4248fc91f0581 0xb0415f8077003e) (w 0x201c2b78a551336 0x209413783010af6 0x1b7c34f87091523 0x118444d4abd85ba))))) (q (q (q (q (w 0x2afe0a788e391c6 0x27a42264abb9576 0xcb400f81c38386 0x13c452a899b039a) (w 0x17cc2b387cd09de 0x2aec39349e98afa 0x1c9c55e882502aa 0x2aee11486df0e46)) (q (w 0x178c15f847d0fd5 0x9bc15489e90ae2 0x12b439387291106 0x13d411486df1576) (w 0x1243ed47eb85ba 0x20ee41d8a5493d3 0x136e26d87eb0de9 0x21411f89f513d1))) (q (q (w 0x18fc542865e8fd7 0x53c042817702e2 0x15ea4f4c15502a2 0x122a542c3011572) (w 0xc742094ab983f2 0x704054883c8827 0x2aee05b850e907b 0x2af617a82f70a9d)) (q (w 0x277a479c56f11e5 0x71c12049df88de 0x23ce479857a9583 0xc02561c9530839) (w 0xff436548f391e6 0x1c242568a90958b 0x2a4639386df0d3e 0x1354391847d099d)))) (q (q (q (w 0x2af42a7850910a6 0x2a44392825d04c2 0x15ec2b78869057e 0x1c9c13782290606) (w 0x137223ec2450dbe 0x142439544dd873a 0x73c54f4a9185aa 0x209427787cb14aa)) (q (w 0x9bc34f871f0e52 0xb5c16c86df0e4e 0x1e0c5488a9f89aa 0x2a462bd857f100e) (w 0x8a454888250609 0x11f6395847d048a 0x8ec0e088251335 0x201c2b782bf03d2))) (q (q (w 0x2a4636f872704de 0x2af62bd88250601 0x1422548c6f51522 0x15fc4038783153e) (w 0x136c39582290af6 0x225a54fc2d50dea 0x2b0424f854f09c2 0x67c2f048978e42)) (q (w 0x94427785c90be2 0x1ca441283050976 0x1c94256869f0e3e 0x136c3958a79112e) (w 0x1bd436f872704de 0x2a7c284850b09aa 0xb5c16a84db0e56 0x1bd423e86f51522)))))) (q (q (q (q (q (w 0x15bc55e425189b6 0x1b7c393826f0582 0x1bd432f82db01c2 0x1c9a128c67d04a2) (w 0x11f636f86f504de 0x1c6c38e80f3123d 0xfd433e84210856 0x21f6070887c8bc3)) (q (w 0x2c405b80370a1d 0x145c0708907028e 0x14ec2928127041e 0xa9415082c10aea) (w 0x1c7c38483030602 0x3841fa86df0d3e 0x19f42f0865f10fa 0xb143f7860c806f))) (q (q (w 0x2dc287803f0082 0x3cc0a281470162 0x187c1c08724841f 0x83c28b825304aa) (w 0x83e34f871f0e12 0x83a12ac5b70875 0x1f8c41283050fca 0x10bc215871b0e3a)) (q (w 0xb6c16b865f0842 0x1b7c390803705b2 0x11f412883f50cfa 0x167426d872b0dea) (w 0x209454240378cfa 0x1b7c39386f5006e 0x9465428726841f 0x11f654b87bb150d)))) (q (q (q (w 0x20ea29dc7eb029d 0x1c743e48ab10152 0x11f431f82a702f6 0x187c489872704de) (w 0x1bd4107815513d2 0x11f2107c0370dbe 0x178601b847d82fe 0x54c12180df1535)) (q (w 0x29544cd80a90382 0x201c2b7872704de 0xa9c12283050af6 0x26242b5460d8c7e) (w 0x9040e0899b0fd7 0x1c7431f82a71416 0x178430687270306 0x20ee37a86df006e))) (q (q (w 0x20ec29dc53b02a1 0xdc2f086f50c1a 0xebc0a045e18dbe 0x1836221837900da) (w 0x11f431f817b0e3a 0x27a430f81550e42 0x21f61d685089077 0x17840aa883b0a75)) (q (w 0x83e01b820f05aa 0xdc36f882504a1 0x1bd4107865f05b6 0x14ee460872684a3) (w 0x1c742d9c5b30885 0x5544f481750c3e 0x197c01b872104a2 0x5b412845e1841e))))) (q (q (q (q (w 0x83c32f85e10c7e 0x9461bf8802841f 0x83c26d872b0e42 0x20ee3f183008bc3) (w 0x91444bc7e30609 0x10ac38e817b07ea 0x1c9a489c47d0c7e 0x282c21c85c1155e)) (q (w 0x5ec1fa82410382 0xa9c489842b0e3a 0x83c36f847d0c7e 0x1bd426d872b006e) (w 0xfd43fb871c806f 0x1bd401b865f041e 0x15bc29d4913848a 0x23a430f898b0af6))) (q (q (w 0x91448984150bc2 0x83c26d872b0dbe 0x1bd401b865f05b6 0x1c740ba883a8a77) (w 0x197c16d820f07ea 0x20ee41286f5006e 0x23a430f817111e5 0x209441d84150bc2)) (q (w 0xb6c10784db0e56 0x14ec37a80370cbe 0x15ec2b788c0806f 0x136e2b888c0841f) (w 0x1cac36384b10421 0x84601b86f50cfa 0xf340cf84070b11 0xc542e68873079e)))) (q (q (q (w 0x283407e8a828a77 0x197c31f861f12de 0x14ec0ba817b02fa 0x1c7c38487271472) (w 0x1c7436384b10e56 0x209437a872b05ba 0x84610880370e52 0x84436384af0a95)) (q (w 0x20e414b4211806e 0x152e0758aa68a77 0x67a2c4c0b11575 0x8b429d45cd8aa2) (w 0x1bd4393826f1352 0x14ee01b86c70dbe 0x8bc11987d305fd 0x1bd429d872704de))) (q (q (w 0x209401b86c70dbe 0x133c26e84d28a77 0x147c2a885ed033e 0x10b419e44dd8a2e) (w 0x1c9439184970a16 0x1b1c39084af0962 0x197c16a8211006e 0xde37a853b05b6)) (q (w 0x110a108ca690cf9 0x1244c6453b9006 0xd142c985e18916 0x17b6194889c8b27) (w 0x87c24447d38fb6 0xdec4fd4839842a 0xe061c0894886f7 0x3520c8c1910b65))))))) (q (q (q (q (q (q (w 0xaa41804337866e 0x20ee15486588b67 0x9d2474c3890ac9 0xfec39b42758ac6) (w 0xbbc2c545638eda 0x92c44f48f385d6 0x13461c484d09227 0x19a248fc1f512cd)) (q (w 0x3ea4a4c667095a 0x51a07dc5150a6e 0xc341de47758eea 0x90410949678612) (w 0x67403d82749353 0x27a6256873284eb 0xc124fdc94f0425 0x12c41094a7984a6))) (q (q (w 0x2ec40f89249507 0x15ec05d8510903f 0x2a164ec82128a23 0x168a543c4ad0e79) (w 0x96c11f4a9187f6 0x18e254fc1ef1537 0x18ca1c7c88f071e 0x2972553ca69015e)) (q (w 0xff447b4a5d801a 0x164419345ff8bfe 0x1a2424b868691ef 0x26f2557c4af0962) (w 0xaa430c49bd8ea2 0xc041258ab18c5a 0x2b1e16a8abb8606 0x1882472c3f511c9)))) (q (q (q (w 0x1a3a564c62f07f6 0x38c39949ff93fe 0x8b41814acb8cd2 0x14fc2b8857b0586) (w 0xaa44ab422d8a82 0x7642644acd878a 0x1c6c05d86e0959f 0x143c0ea851695a3)) (q (w 0xc144068a6c83ab 0x15a256ac16915a7 0x5243c08543045e 0x2a560848a948ad3) (w 0x29ae004800f14d5 0x1b6a56bc4090cd5 0x7ac3af4ad981e6 0x42408286a683d7))) (q (q (w 0x145429b80f895b7 0x5d40be861081f3 0xaa41e284f28a2b 0xeac1d980d48a6f) (w 0xbbc17589c88757 0x2b7e175854e95bb 0x28ca41dc83b0cd9 0x255a570c58b0552)) (q (w 0x3c2e14957878a 0x52a571c00d0012 0x3c2df414b81fe 0x134a007c00d0012) (w 0x12a2572c26f0712 0x17a2573c4c90446 0x2a414d480b9016 0x87c0384ae98382))))) (q (q (q (q (w 0x3d407b851a843f 0x3c419f83e681eb 0xff43f287c081ef 0x5740b38610867f) (w 0x1f040b986128f83 0x1f060ae890682e7 0x17fa0acc1590cc5 0x5ec32445ff82ba)) (q (w 0x5a40bd86328fcb 0x3e3a6800e95d7 0x19b2535c62514d5 0xf1c3954aed8812) (w 0x2bb43b64aef8c9e 0x59c0bc863295db 0x184c0b1860e82f3 0x5bc334416382f2))) (q (q (w 0x28e427e416f8c92 0x7f20bcc72b0e52 0xc6425f41fd892e 0x43421089fd059e) (w 0x12fe56b876a8633 0x290256bc2d50279 0x1c0a520c00d0012 0x277437b4af181e6)) (q (w 0x2bce23784a893bb 0x2b8a57ac1a30915 0x4540a74ae38cca 0x2be61ad84a495ef) (w 0x14aa57dc4b10bad 0xbac547435586aa 0x2a3e0bf8a968a57 0x28f257ec1811459)))) (q (q (q (w 0x6e44c84a3d810e 0x175622785d49323 0x29da227c44f0929 0xbcc18c449582ca) (w 0x31e0ba80c68633 0x29720aec15d067d 0x3a44d5421b8436 0x16c429382c0867f)) (q (w 0x82e10582be94ef 0x196a57fca030de9 0x25aa580c6f70806 0xf541bb47a58f4a) (w 0x259c384496b8886 0x88e11183569607 0x2c1639183cb0c8d 0x1bd637a83c50df1))) (q (q (w 0x1a02139c00304e5 0x5660b9862302b2 0x1caa0b9ca1501b9 0x189a50ac745078a) (w 0x7a41614b0780be 0x2c2e07082c09613 0x100c5184b0d85be 0x28cc1e28a629463)) (q (w 0xf1439f4b0f8a9e 0x1c12588c7650e4a 0xff439b46f58dea 0x299452f867e9627) (w 0x2996192897e94bf 0xd5a0b3c1670879 0x294411f43578346 0x5ec31d4b1583ee)))))) (q (q (q (q (q (w 0x20ce0c28832962f 0x170a58cc3fd0b45 0x256a58dc10f0202 0xfcc1f8838707ea) (w 0x16143c1899e92b7 0x267e21e85c10b76 0x2c760ba81690ca1 0x34a58fc42107dd)) (q (w 0x1652443c0d7110e 0x2c8658e810502d2 0x2c8e08781130b89 0xd8a592c3f90b1d) (w 0xf84593c3250676 0x2cae1e287269653 0x29e2481c90310b1 0x85c0fe42b18562))) (q (q (w 0x140c5614a799142 0x2b0e16e83128a07 0xc4a596c18b01ad 0x91411f4b2f85be) (w 0x5f40bd860e9663 0x2cd60aa814e9667 0x2cde08981751635 0x2c8658e81091641)) (q (w 0x10cc59cc3750b2d 0x2cf60b486849677 0x262a59fc34511cd 0x4542a94b419122) (w 0x21c643884fa8aa7 0x8425a1c0df1181 0x246c3754211954e 0x2a9e0b8860e9237)))) (q (q (q (w 0x2d160b681770c21 0x1922553caa70c61 0xd5a5a3c62902ee 0x135c4394357835e) (w 0x69c1ab4b4985ce 0x2d2e232888a86af 0x16fa5a6c1870885 0xc8a5a7c10f0226)) (q (w 0x44c4754b518e9a 0x1abe18786ae96a7 0x3a4f4c9e90e61 0x2d145534b55895a) (w 0x5940ad8610954f 0x2d5e07983e2968b 0x1a022d5c77f0b56 0x57e0b1864302be))) (q (q (w 0x189a0b1c1690e79 0x5a433f4b5982fa 0x58e0b1868696b7 0x191a5aec1610c61) (w 0x2d6439e4b5f82f6 0x190c0bb862296b3 0x2d6c3964b339666 0x2d760ad8b5c96c3)) (q (w 0x1a025afcb5f0e79 0x2d8e58e866302b6 0x254a409c8130289 0xabc28b4953892e) (w 0xb6c49c8906855f 0x12bc258875a9273 0x2d9e1c7830496cb 0x2da6319816d0ca1))))) (q (q (q (q (w 0x2da23ebc7d70d1d 0x1f1437f4b5d96ba 0x6ce0d98af28f8b 0x270608481051381) (w 0x68a579c1dd08e5 0x5c43094b6983ea 0x2cc41824b6b8ca2 0x19a40ba873e9663)) (q (w 0x1d0c0b4868c96db 0x1b8c0b4867696df 0x2dce122884496e3 0x20b45bac49706b1) (w 0x2d165a28b6a96ef 0x226651888990891 0xa6c12281c10479 0x8f62c2856d060a))) (q (q (w 0x84653482110ced 0x1b0a1bbc45306ed 0x20641de46c381d2 0x28c63f786ca9033) (w 0x299e0a2877f14cd 0x122a534ca7f0c3d 0x52253fc1f7023e 0x7bc1134b6b80be)) (q (w 0x3843ba898a96f3 0x9ac037814e8eeb 0x2df6217814096f7 0x51a5bfc2570c55) (w 0x1f43fe4b8181c2 0x5c0ea407d8736 0x7562048a1e802f 0x16d21cdc7e110c9)))) (q (q (q (w 0x28343fec14d01fa 0x12bc3b1414b8296 0x5f40a5862a9707 0x5ec32581750cd6) (w 0x52e0aa81690d16 0x2fc0608afd0b69 0x192c335862b0296 0x5ec0ba817d0d16)) (q (w 0x2fc2da414b82d2 0x12bc36a4b858182 0x1b60368140970f 0x29e22180a701a9) (w 0x19aa490c1131241 0x1d043a881710f8e 0x1d025c4c62b0296 0x2e265c4814b06e6))) (q (q (w 0x55422187510ffd 0x2e2e0a587411712 0x53c04289f50b69 0x52c3a081550f92) (w 0x5dc31581610d16 0x2e361228b8b0c96 0x1b5412683830ec5 0x18ac0a58741171a)) (q (w 0x9365c5864b02ee 0x52c3a083831705 0x2e2c32581770c56 0x10ac17a860c971b) (w 0xb7444887cc8c1b 0x7a44de860d0ed6 0xa9c12189d704be 0x16d4376802513ea)))))))) (q (q (q (q (q (q (q (w 0x53c042870301be 0x2e3410987c907fe 0x19ac0aa8751049a 0x1a2c0bb862b02da) (w 0x1d045c5864b02c2 0x3fc09d424d8296 0xde41d7824d00a6 0x18ac3358ab51712)) (q (w 0x5840bb816d0d16 0x52c3a08b8b0c96 0x1d720a5c75102aa 0x734339424d8962) (w 0x183604282d2875f 0x293c26b881d11bd 0x276445e800c9713 0x21041f049d983ea))) (q (q (w 0x20a41dd4b8b8b42 0xa60148866971b 0x9bc5c7c0e1103d 0x2e4e137881e9723) (w 0x14225cac38907cd 0x1b641de428d851a 0x3400484aa8db3 0x12ae05d85aa801b)) (q (w 0x1e425cbc7f11249 0x9bc14e4791884e 0x10ac0c184429733 0x14ee1be853a9737) (w 0x198a273c4a109cd 0x271a5cec6f90bb6 0x7dc59849c784ba 0x2e7e13682cc9663)))) (q (q (q (w 0x7b61a0855d03d9 0xf9c1038047069e 0x16bc16282c116ae 0x134c2f485e70a4e) (w 0x7c454d404781e6 0x81e0b088fa83e3 0x1a721a0c1c90f51 0x121c245848d0676)) (q (w 0x1cac06f840308c2 0x3414482ed05a6 0x7dc16a872103b2 0xd3e0fb8243043a) (w 0x95c39487e90e4d 0x197c39283730c3e 0x1cac208871b084a 0x2332208c3710846))) (q (q (w 0x102c206832d04e2 0xc5427784cf099a 0x1c9c51c834f02f2 0x1cac39487090e3e) (w 0x15f4301857b10d2 0xb5417f857f0f06 0x10245564179848a 0x5c40bc434f943e)) (q (w 0xb3417582ed0cbe 0x98c30f844503ee 0x29a40a341799552 0x10ec38e440b8cfa) (w 0xd141f9440d86e2 0x116c3b7854e884b 0x7dc554823b0f32 0x1f6c54a8a8c8477))))) (q (q (q (q (w 0x2bf441987da88b7 0x2d4c3ed455d941a 0x1c7433e88ef141a 0x18fc01b817502b6) (w 0x25bc32f463f82da 0x167433e469d8c7e 0x167234ec69d0b3b 0x18fc32f869d0202)) (q (w 0x5f438e459d806e 0x25aa31fc59d0c3e 0x19f234ec37d132e 0x5c40b2865f07fe) (w 0x167430f863f006e 0x16763e3844287ff 0xefc39488831011 0xffc06980d5053e))) (q (q (w 0x51429f8abc8c7f 0x153c017863f0152 0xbbc17982eb025e 0x37c33e83ff05aa) (w 0xfec21c412f952a 0x1f0c3c6871c8c7f 0x4bc39080dd077e 0x19f40548a95005e)) (q (w 0xdc1ff80df08fa 0x13143d482668edf 0xdbc23881e7088e 0x1caa133ca95005e) (w 0x99c238c50b12e2 0x94097810d0e36 0x51429f85b7152a 0xffc06f867d0152)))) (q (q (q (w 0xffc23842678262 0xc8c1ad853f0b6e 0x33c221871d04ce 0x1c843b780a10262) (w 0x514097810d0e36 0x11f433e80370152 0x84a067c3ff01be 0x204c117826793e6)) (q (w 0x33c14f81df060a 0x2a40a2853f0af6 0x37c23e867d07fe 0x33e01b86df152a) (w 0x187c238c3750e49 0x27cc363824b095e 0xffc14f81df060a 0x1e223b7c53f0af6))) (q (q (w 0x1a7430f8725104a 0xefc31f871d06e6 0x16dc2bd83ff0e42 0x29c4b8871c8f13) (w 0xffc29f85b70f12 0xbc0da810d0e36 0x29e0678037152a 0x1b1c20584af08e1)) (q (w 0xffc06f81df13e6 0x1fa639087fe8f87 0x6ac172892f0605 0x1614301851b0502) (w 0x24242e085b90082 0x1fa438e863f07f6 0x36c1df87890b52 0x51c0a280b10f86)))))) (q (q (q (q (q (w 0x1c2434f871f014e 0x37c23e867d07fe 0xbc0e586df0026 0x43438d80cf152a) (w 0x21f41ec40a7806e 0x99a198c331085e 0x352133c3ff0816 0xdcc0388331025a)) (q (w 0x37c390802b04ce 0x2a54017847d025e 0x1dbc0ed81df006e 0x29c39580cf152a) (w 0xccc2fa41db806e 0x36c05081310a16 0x29c39581db01a6 0x2a54390802f019e))) (q (q (w 0xbe23e8037025e 0x27c096821f0a9d 0x33e14782b4814f 0x27c2a784a30ee1) (w 0x20943cd41db8e42 0x2a40a285430e52 0xeb406781db01a6 0xefc06f83ff09aa)) (q (w 0x76c4ba850883b7 0x76e54a802d0e42 0xe340e684cb052d 0xa7c2cd8517060a) (w 0xc2c4839d05ca 0xa0427f80a701a6 0x2a4058804109f2 0x5141f285850c06)))) (q (q (q (w 0x16a42e085b9028e 0x18fc485853f100e 0x76c39583fb0f12 0x1c2434f871f077e) (w 0x1c6c06f867d07fe 0x11f40978013021a 0x2a54016802f0dbe 0x12341b9871d006e)) (q (w 0x2a405380d4839b 0x76e06f83ff028a 0x29a0efca8b0e49 0xa3c55540a7805a) (w 0x142405380dd0282 0xb41ff843b07ea 0x14fc2db89710e56 0x19f41ff81cd03b6))) (q (q (w 0x11f4097810d0e36 0xdc54a802d005e 0x2592053c3730e3a 0xa7c44b41418152) (w 0x1cac1fd814101b6 0x37c1ff81310a16 0x2a54016810d0e36 0x2a43bb830481b7)) (q (w 0x36c06e80d5053e 0x2a5401680df07fe 0x1cac3ef863e81b7 0x33c18285070b06) (w 0x5061df83ff053e 0x19f41ff80a90f19 0xdcc38e847d01be 0xa9428b41cd877e))))) (q (q (q (q (w 0x161402083050b12 0xb840a381451212 0x23b429f85a90b82 0x1cac1fd87890c7e) (w 0x4c42a7850b0406 0x5040e680d3013e 0x1a7c38f80db077e 0x37c33e83ff0e12)) (q (w 0x11f4097810d0e36 0x2a54016802f0dbe 0x29c1b9871d006e 0x2de41bd81de81b7) (w 0x28404f812d0a9e 0x1ca2096c2450e42 0xb9428b81d309e6 0x10418082810b12))) (q (q (w 0x24242c286030f06 0x16e42dd8147028a 0x18fc29f85a90b82 0x141c39583fb0f12) (w 0x734069829f019e 0x1c2434f871f077e 0x1c6c06f867d07fe 0x2a5401686df021a)) (q (w 0x36c09683730e3a 0x11f4097802f014e 0x142c3954041806e 0x1c44b2813307f6) (w 0x4b402080d50152 0xffc05380db048a 0x43438d80df0cfa 0xb4017847d025e)))) (q (q (q (w 0xdcc38e8037152a 0x1061778ade805f 0x1e82053c18b005d 0x3340f340cf84be) (w 0xcd419781c50056 0x28404a8323035a 0xa7c4cf8728819b 0x12bc10980cd01ba)) (q (w 0xc02066c3ff0e42 0xc8c41280a115ae 0x161406689750666 0x14c02b87950b82) (w 0xffc39080cf00e2 0xc41b9871d0316 0x1c6238867d014e 0x6c01e827b091d))) (q (q (w 0x15b40a482990536 0x10ec4b285c10a8e 0xb54106813d07ea 0x2c92066c3050602) (w 0xf403d80fb0a3a 0xa6414d843b0036 0x201c3ef8149028a 0x3342bd85830a7e)) (q (w 0x2a439483cf079a 0x1c7c06e80d5053e 0x1b7c1ff87090d3e 0x1c740c58123056e) (w 0xdc01881cb06e6 0x1c41df867d014e 0x28439087a68063 0xc623e803100e3))))))) (q (q (q (q (q (q (w 0x23f404f89750279 0x1c8416789e504f2 0xdc01880410316 0x62c017802d000e) (w 0x247c55282d080f7 0x1040c5802f00f6 0x1e9a03dc0370062 0x15409c80a78142)) (q (w 0xdc01880410e42 0x116a067c18b005e 0x153c04f813900a6 0xc4020818b005e) (w 0x332067c0cf006e 0x17042c283050492 0x1a7c38f829f0876 0x19f436f83ff0e12))) (q (q (w 0xfd405486c70aba 0x62c03d802f027a 0x1c7401b80310082 0x25d447e407b86e6) (w 0x4e402a854f00f6 0xc40208721027a 0xb40c5802f006e 0x1ee39080a7019e)) (q (w 0x1c409e897501a9 0x1c84067802d00f6 0xbc01b80310082 0x61c400402f8316) (w 0x1c612881908063 0x234c14b81f7173d 0x2cc4469407b900e 0x1e8441283ff0af6)))) (q (q (q (w 0x7643d440cd806e 0xbb42a780cf847e 0x234c03d81f705e2 0xdc3d086df019a) (w 0x46c3e9407b904a 0x72412140cd8232 0x100c49b8a1e81b7 0x1c6c06d8a950cbe)) (q (w 0x9b41d080df019a 0x15ec40385a9052e 0x234c1ff81f71662 0x1c9c412807b0e56) (w 0x1ee01b87a10dbe 0x70425687a90e45 0x1ee01b87a100f6 0x3362a78aa91581))) (q (q (w 0xdc420683fd0e39 0x46432f871b07fe 0x2c13b8a5708b6 0x128406682ed000e) (w 0x9b40fa82cc81bb 0x7040e487cb0fb6 0x119c2618240821b 0x90c0fa87db0652)) (q (w 0x33417680dd021a 0x138419e40dd8942 0x7bc06682ed0a0e 0x160c3ef80dd0e42) (w 0xaa4182857b100e 0xa2c283410d87fe 0x2734066412d85da 0x1c9406e810d025a))))) (q (q (q (q (w 0x15ec403803700f6 0xaa418285830fbe 0x228206ec6df07fe 0x11941b1410d83ee) (w 0x14241aa8241025f 0x334176887b051e 0x1ec392810d10da 0x274149410d806e)) (q (w 0x334176827709c2 0x1f6c264833d0942 0x215c39081c908ba 0x1ec392810d0482) (w 0x1ca406e8245006e 0x121c26288a4813b 0x1ec392803703ee 0x10448f845a819b))) (q (q (w 0x3741a7865e81bb 0x98441280db021b 0x1ec39283ff1552 0x4c6395823f006e) (w 0x11a423383290219 0xc142bf878309de 0x2aa41308239104a 0x1c941ff8037048a)) (q (w 0x1e1c480410d80f6 0x37432f83ff104a 0x27c423481b30e56 0x37601b807b0e4a) (w 0x12a2099c18d0d39 0x1c940d9854f01ba 0x43401b81ef00f6 0x1ca451c80cd0262)))) (q (q (q (w 0x5e204ec09d0e56 0x9144128305110a 0x1ec39286df07fe 0x28e411f8037088a) (w 0x6fc0fb87290e4e 0x4b2066c037013a 0x8ec0fb80cd092e 0x1c9401b809d037e)) (q (w 0x10041f2409d80f6 0xb4c1c5858d01be 0x133413682710732 0x172c2e78599099e) (w 0x13c4277832d089a 0x33619d87090e3e 0x10ec38e841106ed 0x33426a88a907ea))) (q (q (w 0x1e0c3ef8729104a 0x15fc2c185a910d2 0x91432f83030af6 0x72c4ef82d505e6) (w 0x4b44e6854f12fa 0x111439386df07fe 0x6fc24b80370912 0x254a066c07b0e4a)) (q (w 0x1c841ac837b04ca 0x125c283850b0762 0x273a06ec07b0e4a 0x4360df81b5092e) (w 0xff445483a70e35 0xcf438e843b07ea 0x197c2c187df06e2 0x43416a82f30606)))))) (q (q (q (q (q (w 0x9140df872107fe 0x153c17680dc821b 0x4344ef40dd806e 0x1ec392809d01ba) (w 0x6fc01b80cd03e6 0xf7c01c80fa819b 0x102c26680670876 0x14b43ef80b70162)) (q (w 0x160c24a853f10d2 0x19f4534857b0b02 0x187c23e824b1226 0x1c743c98a09005e) (w 0xadc1ff87090d3e 0x2743638727006e 0x28e436f82a9088a 0x1c740ea865f019a))) (q (q (w 0x1ec39283ff06e2 0x28e436f82a90e56 0x197a017c729019a 0xfec204871b1496) (w 0x244c394403987ea 0x2c620f894c80cf 0x1cac246888309f1 0xffc21d85b90c06)) (q (w 0x1ec39283710e3a 0x17042c28066816f 0x1c6c1fd80678876 0x187c36f83ff0162) (w 0x1cac1b8871d06ea 0xdc1b6872116ea 0x27436384b10e46 0x245a066c07b0e4a)))) (q (q (q (w 0x54c16780a91046 0xf9406f80e30cfa 0x16a419d83450e36 0x17042db84850ada) (w 0x197c204843b016e 0xffc5ba872b019a 0xdb401787210dbe 0x1ec39283710e3a)) (q (w 0x27436384b10e46 0xff403340cd806e 0x2dc567406787fe 0x1cac23783fb08ce) (w 0x19c32f82f30082 0xdc1a283610e36 0xdd430f802f0dbe 0x1ec39283710e3a))) (q (q (w 0x27436384b10e46 0xe43954041819a 0x1042428497016e 0xdc438e84b10e46) (w 0x1b1c03d8725006e 0xc4a017c02f013a 0xe637188270812 0x196437686f10dde)) (q (w 0xbbc17589c28083 0x2954275899280cf 0x16c42b680bb1282 0xe242d685e5102e) (w 0xfac366869680f7 0x10204ec2d10116 0x84a05bc65905be 0xf0c2c740cd8486))))) (q (q (q (w 0x24cc37740dd8782 0x1b8c1fa82cf05aa 0x292437840fb87d6 0x135410087cf021b) (w 0x111c283810c8263 0x3ec16388c513ea 0x54c50d86390262 0x24b402683eb09aa)) (q (w 0x247423340fb8dd2 0x286404e802501f6 0x1e0c0df86ef07d6 0x281437184390b76) (w 0x2760aa83f51436 0xb5409b88c70081 0x554373843f013a 0x2dc37840419436))) (q (q (w 0x10420c841b0db6 0x12c437586c1067a 0x5541b0843f095a 0xfac3738153029e) (w 0x2312020c3470dd2 0x2763d483a1004a 0x2de37380411319 0x2e2437188030de1)) (w 0x2dc37083171632 0x55437381370cb2 0x5bc6ef029e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682832433320),(7,1080962878159519856),(8,657604719695413264),(11,16616688727486171559200523809223426057),(20,1053962170780434567),(23,86),(24,1139536065151099033),(27,1523798),(28,554634920996343333100349292573),(32,8634071642423866679350),(35,2332739577330310856679650824142879),(50,163421989087055435124835434502),(51,68915745429563624255717533),(54,66497856851801424912351377),(56,1139536065151049873),(58,7159938205905548295119050396401693),(61,859166961513258265664530341919),(62,16617236416925606785221221818539524102),(69,103366643761299),(73,716158662817660982),(78,8670811983991410974858),(81,1777718),(83,1026907036972130449),(88,8670996655768476278941),(91,21376925935588783735064519129694276155422305099798),(99,563003285641297949),(102,11409866798),(103,1058448728514707625),(104,132502896558225),(109,11745443975),(110,123314123386405015691821122),(122,122407096840672632358789126),(123,12765628834200420605963),(124,1338782645162543749576811622776838),(143,65893947393870761792094364),(146,14757908718808822603794),(150,1139540460647653546),(151,1654951),(153,1085492869622636697),(165,933921),(171,37783396492985339040170016),(172,1008893188419747873),(174,436899193714614286),(175,1008893188151312417),(177,1053965468711075873),(179,1585320401054195729),(183,8855139800492855271457),(185,534845713757813220527819587718),(200,1026944424863801489),(203,80273610948643),(207,23757406307),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(217,1135039612953428137),(223,1917155),(225,33853797089749560520400902),(238,15637799081),(242,900821639964467334),(245,1053944579064004651),(246,32039338462682140754927626),(248,129204361732241),(254,76473450479738993033724076),(255,1053937981860438154),(256,1053944578930204810),(259,1288077324264357913),(261,11585046203638290464813),(263,11843327642267988451354),(264,10604445719),(265,1425454),(269,1067478468093370536),(272,544755278406032920444406988938),(273,76171182140359338062487722),(274,123705729720474),(278,10588701346725672255514),(286,130872677099352133174820886),(291,14315123789751940145186),(294,15704408111),(298,226505905635360),(300,2271877479334687806636249575604240),(308,1693488158186733624),(313,1338782651207984607975840436797446),(314,282270278373146871828672757766),(316,12081062034),(319,563003285641232413),(320,14020966716625668972576),(323,102816753819818),(326,1139544860908789941),(328,16443482301),(330,12618090910408166268998),(337,123617129618052973334986786),(341,842270998598623371),(343,117270269065076169429549090),(344,1441218403963764753),(393,309521584070576447957808676896),(394,37783396492985339107278880),(396,139102919286941),(403,179225227747334),(411,7969898751338826875028),(414,16175104212),(415,29319808829438023770046493),(416,129205167054983),(421,1058466873409495179),(427,9298240006262598221958),(428,1139540463399272636),(431,9335151511563211866284),(437,15302664404),(444,125359426797713),(445,132506453704849),(448,76473450484243692306800785),(455,1245241),(461,3579064697856341573649),(464,1058448728716075162),(465,12654984398555518156826),(469,8154420235271450837128),(471,123617277192007761631961122),(493,87421510426771),(502,120960977551507),(511,704545),(514,122408351372412926619615298),(519,29319845736440270149992480),(521,15101288653),(526,1139536064883155144),(527,1026942225773822109),(530,129207314825370),(535,1139536064882999453),(539,842260551895662646),(544,13356097706),(548,11585118278274758623261),(551,277331515939561726010775109666),(554,16175112368),(566,13724936101522781667380),(569,131957033337000),(571,120407194804371),(575,11585037204685372932122),(586,252227419736555537),(588,1085496717980590253),(594,1135039063399416012),(595,1080994218401956012),(597,227808473501008999829354053663),(601,76473450479740094760263880),(607,1134992875655536733),(608,16175145135),(616,13651113095329869389874),(620,9335137998015148269772),(621,15385102504420222361626),(622,503638508511097502809284319162434658304034),(623,5866762749257175728218),(625,134706013634740),(626,9335133493863080427692),(627,1139543211641249949),(628,10551929440373620023313),(640,116009148301459),(641,76473450448211049077776560),(647,14351864145614343323654),(648,11843201539279130345503),(649,14499438098204019736582),(650,85771571437601),(651,14315123789751604543522),(652,2312442300355490579888528234397714),(653,14942159955973048975366),(655,15089887040847405711394),(656,3449143),(657,4612208486017445355549),(658,3514655),(659,3547451),(660,120960977199251),(661,102816485187731),(663,3547409),(664,125359426871515),(665,3449113),(666,3547417),(667,13872496536165609562167),(668,3416349),(669,9335137994166656237728),(670,94018647244934),(671,3383583),(674,9298240006267967594700),(675,3547423),(676,12618009843415447429145),(677,117570471193471488694116358),(678,217710819360814),(679,98967590600790),(680,3187043),(681,120960977199243),(682,1751925546499235846),(684,2150183021712667094620374800023562),(687,1135039063265132763),(688,1585333595798167584),(689,1135026960918650973),(690,13651153631026661179442),(692,16926990828139693249576974),(694,3547447),(695,3383611),(696,3416379),(699,14020088512500852293692),(700,80273610948675),(706,3547457),(707,3252579),(708,117570471175457090184601610),(709,98967590600758),(710,14942313105852063088706),(713,8670996659618042036398),(714,711649014735487006),(715,123155906691105),(718,1026944424595423389),(719,3579082729849721765910),(721,284755528881373903497283764246),(722,3514711),(724,3383643),(725,27808651527885493341773846),(727,3514715),(729,1441218405239021600),(730,80273610948722),(734,4612172460519632371744),(735,1080944184179867760),(737,702641815480746012),(738,80273610948728),(742,26106216547),(745,13652184952592550150194),(746,277331515939597768003812868140),(747,1053922586415644778),(748,1026919683100868776),(749,1441184320109936669),(750,16108044462),(751,8633918497494601515146),(752,8670996659618042167435),(753,3416435),(758,15772377223),(759,27808651527870649867649038),(762,130307430449352),(763,4464634531228745654297),(766,1950089428668399638),(767,29319808829440772280672285),(769,3416445),(770,109411608748178),(772,1292583126337929242),(774,842270998262898835),(778,1139544862251368668),(779,15034163405),(794,684627416971264024),(799,12987070831177367224352),(810,846779546229530781),(825,15089999657227509891106),(826,4464634540575601393696),(840,108862389870731),(841,37783174879837282938126358),(843,80273610948662),(845,6862904954082770862138),(848,14315123807345938333762),(849,981864992377716826),(851,1008886590141939808),(853,125903880405126),(855,3911155618682440335366),(857,175933739204640),(859,470969905621178990970151087914569603039238),(861,10552235715936553009183),(863,1135006073687965820),(865,27808651491857247890653213),(868,9335110972568891982024),(869,12765561280206010277917),(870,1654919),(871,116009685147786),(872,124255954870343),(873,19109802615014329022975860717146882080),(875,6973711486325084610614),(876,1670883296013762582),(890,123157785288762),(940,1135006073687965813),(953,1654985),(954,17833426870879088896253966),(955,1445673074652561430),(956,15033172025),(957,157783945510944),(958,1080987066072694873),(959,10551947470165694996502),(960,2066251526631850164238),(961,3449209),(962,207261968826400),(965,8264979067335235330075),(966,3579064684661128249366),(967,36574286124867380446691360),(968,139104395993293),(969,4464634536726706454560),(971,157786428866592),(972,96768768688297),(974,2892091),(975,4464634531776756580384),(977,129207382008018),(978,1026941676018147540),(979,15302557841),(980,129205167055014),(981,8855419025868775497821),(982,87971601817747),(983,12765709898993713274909),(984,86441553801713007995387935),(985,86441775180671684450902047),(986,1080949679992578107),(987,10738720915),(988,8670739917045080899614),(989,87971601784967),(990,1585320401054146577),(991,10551947470165694996494),(992,10551974491763392094230),(994,131957100331066),(995,125359426871453),(996,123705729663121),(997,1396182408629731366),(998,1441220604195176496),(1000,2629947),(1002,914316493377454108),(1003,1134993977985441822),(1004,1139513522008596634),(1005,80273610948694),(1006,13688047119174080364604),(1007,3514721),(1008,176478126538784),(1009,176478126571552),(1010,1080947480969617441),(1011,37782916774041237999452192),(1013,170980568399904),(1014,2213875027614258954266),(1015,2842939),(1016,2580767),(1017,4612208486017445126173),(1018,8265136760946588352608),(1019,436899745349632029),(1020,1134987379708313724),(1021,1139536065151565984),(1022,48362899556348220757033074),(1023,125359426838681),(1024,1139536065151107225),(1025,1139536065151606984),(1026,13651153631026661310546),(1027,3383607),(1028,4464634531777025081376),(1029,203963433877536),(1030,2629943),(1031,1445686270402805782),(1032,2810167),(1033,16926990787607296603275286),(1034,16980418780),(1035,3449175),(1036,1292580927314640918),(1037,3383639),(1038,3088727),(1039,26296202859679909463449626),(1040,86871821705350),(1043,15033114678),(1044,2892119),(1045,102815075917963),(1046,16980418748),(1047,1053944579265749130),(1048,720663361889706131),(1050,102815008735371),(1051,1062978718233223343),(1052,129206173704365),(1053,10469449756),(1054,50478224155869445255217178),(1055,32039338462675541940060166),(1056,3416411),(1057,284753715345052498618726211606),(1058,2029358041783033077782),(1059,12765664863547799822362),(1060,138553565610096),(1061,188572754444319),(1062,131957100101662),(1063,138548934582331),(1064,102265051299901),(1065,1139543212648267957),(1066,8265123215508995563547),(1067,102816149790859),(1068,12618090910408166268950),(1069,128657893621807),(1070,128657894260832),(1071,1135030266030686301),(1072,129206173802669),(1073,138554573168812),(1074,1441182670238515217),(1075,128657491804298),(1076,3383667),(1077,3039553),(1079,833263249520951440),(1080,4612208495361817772064),(1081,4612208486565724749856),(1082,37783211917442817523449885),(1083,2332704912893443004169322554933270),(1084,3039543),(1085,102816753819802),(1087,3579064684661128249358),(1088,1134993975368638494),(1091,455612715245090992391564951686),(1092,128649974456375),(1093,1053944579131490442),(1094,10671570967),(1095,10201014327),(1096,1445688469694529562),(1097,37782510941183409924735008),(1098,990912328639144095),(1100,37783396492986988307562525),(1101,129207784136843),(1102,15772377286),(1103,1441218404903419936),(1104,1139543212648317098),(1105,11744403495),(1106,129205167063215),(1107,103674724075314193145200672),(1108,1139544862318485724),(1109,13651108582383788974135),(1110,9335079442422691348680),(1111,1062978718233125003),(1112,139100838338653),(1113,990912328639144083),(1114,139104060407989),(1115,15906234541),(1116,103915594293418),(1117,12685009069),(1118,11745444009),(1119,96218408771723),(1120,11585073225236054728730),(1121,16443400338),(1122,98416425255046),(1123,626466576915257213908772159640),(1124,1134992874514653275),(1125,16106569775),(1127,1693488158186602552),(1128,11745411121),(1130,131951059410991),(1131,1396207697464320022),(1132,91819892490375),(1133,1026944424931451080),(1134,1026942225639637192),(1135,13872496542762007986201),(1136,113643639274792352479641625),(1137,129204361584779),(1138,139104059367485),(1139,1026941125121343642),(1140,111830250545370408986271794),(1141,123705729695889),(1142,3579082729847909646368),(1144,139104060408020),(1145,851283145185796150),(1146,1053944579131490459),(1147,215509111463942),(1148,120410617782426),(1151,139104597278893),(1153,34760196392146838866886678),(1154,3579064714900315308054),(1155,10551803340134145040406),(1157,29319845736440270149648410),(1158,1292583676697788442),(1159,1042471548207216034318083653688),(1160,87421443293329),(1161,11806461172968749006865),(1162,102816082509963),(1164,16926990841650492131721238),(1165,16108044342),(1167,846779546028187787),(1168,1058448728715944075),(1169,190771777732640),(1170,10551929453568162258970),(1171,1589819052812550166),(1172,15772205195),(1173,53332287078425),(1176,11437373169657520209951),(1178,1058469622188777682),(1180,2176968019871126495254),(1181,3579082729847909646365),(1182,1540342129074257942),(1183,113652309244507547402698824),(1184,12617969311018801094687),(1185,284744042757759830836367278102),(1186,1139544860908806301),(1187,8412701696994047139994),(1188,131957100085276),(1189,12619041168280206852168),(1191,15703916591),(1192,139104060408025),(1193,1139543212648112304),(1194,113652309244507547402698829),(1195,36573585126071830688759840),(1196,1819479540909793286),(1197,542278793642921171429886263318),(1198,3579078226248215167005),(1199,12685041810),(1200,842271548018737298),(1201,102815746965650),(1202,3579082699059637731350),(1203,188022327369750),(1204,1058449279075721355),(1205,8892357587952867737753),(1206,1860102650487038022),(1207,87421711761553),(1208,1585335794821455904),(1209,4612172460517417549853),(1210,15302631641),(1211,1441220604195176480),(1212,1441220604195110944),(1213,139103993028781),(1214,103366643843242),(1215,436896997308620825),(1216,1139539913106366621),(1217,4611951757196500664346),(1218,1589821252104175642),(1219,96217066455174),(1220,235851754438688),(1221,1441184319573041169),(1222,125359024062618),(1223,6494033124652764766344),(1224,139104395690157),(1225,111829918476942290041921591),(1226,1058471271456252108),(1227,1026944424931295389),(1228,37783396492999085485949016),(1229,11437499272096421175334),(1230,1139543212648300761),(1231,4464621025927824343072),(1232,93696068076206599713513494),(1233,10551929453568162258958),(1234,851283146058317978),(1235,102816485294234),(1236,11812519982),(1237,29319808829438021958082586),(1238,120410684514451),(1239,128104917229738),(1240,10201784459),(1241,14832787602),(1242,132502896590993),(1243,1058449279075868826),(1244,8855274911783164182555),(1245,12987070831177165439005),(1246,98967590600818),(1247,986376289995923603),(1248,6899875013319594303622),(1249,8412526042313250930856),(1250,846779545692659851),(1251,132503701938349),(1252,810742502202261534),(1253,16443482292),(1254,1139513522142945450),(1255,139104060145844),(1256,102815008735379),(1257,102815008759955),(1258,8264857502583775559738),(1259,837765749569536138),(1260,8412557569709665632395),(1261,123705729687702),(1262,8265123232005697019962),(1263,1139543212647907497),(1264,9335156008563756302517),(1265,986391685037899935),(1267,1135026963334570077),(1268,131957100593242),(1269,1058470170803527855),(1270,1058448728514551943),(1271,8670811983991813693575),(1272,11812593799),(1274,96768768532615),(1275,1139544862318485692),(1276,128653464035358),(1277,15704899638),(1278,990912328639144093),(1279,9298140884736309698590),(1280,131951998918686),(1281,837753099548024890),(1282,10201276470),(1283,16108036264),(1284,123155503849561),(1285,15033630809),(1286,87421443252359),(1287,986380138286637190),(1288,1670904189016703036),(1289,1008889887065841751),(1290,1135030259722166361),(1291,34760233285634986286137366),(1292,6936818041062713122950),(1293,716156463526002742),(1294,1080994218401956011),(1296,1139534415481356435),(1297,91819959640199),(1298,120410617364573),(1299,129207918878874),(1300,130305752514731),(1301,96768768565387),(1302,87971601817739),(1303,8080588237275466612874),(1304,11621863147636018077725),(1305,98967590600824),(1306,103371422700243763445039126),(1307,12618581872587074895894),(1309,1058442681200779430),(1310,103366643605651),(1311,124806650757288),(1312,1026919682631073959),(1313,1135039055613829232),(1314,981870489063276637),(1315,68727329415222),(1318,53199193135121246081597470),(1319,103367622207080622914215958),(1320,9298240006267967250602),(1321,124826055505240290765250582),(1322,11437499272096421175318),(1323,1139513522210095258),(1324,1053941280395296874),(1325,846779546028318867),(1326,1026919682631098536),(1327,981871590654828571),(1328,83566574952471),(1329,1008905284121591904),(1330,896269657999400985),(1331,86445058993852977741291542),(1333,810742502202146832),(1334,11437373169657520111647),(1335,3209981193195796824089),(1336,1441184869798633497),(1337,777516413555760094553181634604),(1338,131956428595296),(1339,1562782060006227994),(1340,76473450479738993235148974),(1341,11812552750),(1342,11409891374),(1343,581900130816564151434351984796),(1344,235851754471456),(1345,1425515),(1346,102815948292142),(1347,128657893761120),(1348,102815075917981),(1351,87421711753363),(1352,309519770017737215563647942678),(1353,1324083581899038743),(1355,720663362091032723),(1356,8670811985642087702675),(1358,247603725590029680316829155334),(1359,102816082665617),(1360,129207382007955),(1361,1053944579131261063),(1363,85772108693537),(1367,1139541008456212510),(1368,9664143376),(1369,10671538203),(1370,8412728726285708402833),(1371,10670530583),(1372,1058470170803429515),(1373,1441231049622675488),(1375,1058442130438217867),(1376,11812593833),(1377,309521584070576447957808668704),(1378,12765583798204147130397),(1379,1441255794271445024),(1380,9298140877039728304144),(1381,8855419025868774957083),(1382,36573585126071830688751648),(1384,119852807479319),(1385,26296202859678810354483231),(1386,29319661111355401872654367),(1388,837719562094108699),(1389,8264983604474263158880),(1390,6973711525362110013470),(1392,98967590600761),(1393,810742502202245148),(1394,111829881506892948957519927),(1395,9298244509318241558704),(1396,1396207703839670327),(1397,86871619936289),(1398,1134992876058189917),(1399,1134990677303369817),(1400,837732208960856091),(1401,131957033337007),(1402,8670987639219748421766),(1403,120407261962379),(1404,138554573168874),(1405,1053922586415644719),(1406,87421711687819),(1407,102264782659642),(1408,8043618171438351753274),(1409,22951780374),(1410,1053925883809448025),(1411,8633724803119682150415),(1412,1414224295265525786),(1413,11584825526706189361181),(1414,11585118260681968443421),(1415,1008905284121591897),(1416,131956428636249),(1417,981850695974756381),(1418,9298240006267967332527),(1419,837753100084658209),(1421,6899798441129537486876),(1422,86871888371745),(1423,1139531116342124698),(1424,6899793937529641377825),(1425,842260551895662712),(1427,614471),(1428,1558296054712647751),(1429,66528104685657),(1430,65288783368158364753363089),(1431,2535600816706162261670368614023197),(1432,11806974655902626807840),(1433,123155504037921),(1434,10671570977),(1435,6899798441129268748321),(1436,132506184826913),(1437,132501755142177),(1438,125904685375521),(1439,1058471271456112794),(1440,18136064226216009152020497),(1441,11585253399457786454071),(1442,86871888756769),(1443,1080947483117223969),(1444,37783396492987537861902365),(1445,1053951726695342218),(1446,1013430876934234265),(1447,8855279415932480438384),(1448,1080980472493310064),(1450,1080962878159519851),(1451,12765561280206010277919),(1452,1053965467771551777),(1453,981871586695659553),(1454,86871888822305),(1455,1053965468308422689),(1456,1008926173902356513),(1457,123155906789409),(1458,16108044335),(1459,175932061384736),(1460,842269349062525062),(1461,10551749296938616537105),(1462,1080987066341130273),(1463,123155906494497),(1464,123155905953825),(1465,6530395120965555265558),(1466,9335137998015148130492),(1467,1139543212648104124),(1469,8855234387083904934042),(1470,626466576029664847147148935308),(1471,79172488536113),(1472,10551803340134145040398),(1473,16107061295),(1474,716156463526002802),(1475,11677876337),(1476,309521584070549423609117614102),(1477,1544785255830536266),(1478,1589819052812451862),(1479,215419400557778545337688121373),(1480,284752505349182113926925770781),(1481,284752505349182113926925770778),(1482,12765664862997775466522),(1483,11621840609843316252698),(1484,11437499272096353927190),(1485,1139534415279677597),(1486,96722330548270654896406560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522839,get4 s2522839 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522839 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9042c28245060d 0x219c42c84650b4e 0xe3c05b88950dc2 0x18e404486ed140a) (w 0x27450d869705aa 0x245450c8155005e 0x10dc0a9814f0152 0x131c0ee826a816f)) (q (w 0x4360df846681f7 0x1bc0a9809d01f6 0xf1c4814131829e 0x120c07d84668283) (w 0x85403781311116 0x9c4fa824306c6 0x140a9814f11b2 0x131c0ee8a0681f7))) (q (q (w 0x5e6241813188ce 0x90c4fa800510ce 0x7160138363004a 0xd8c0e28117145d) (w 0x3ec0028025004e 0x125c3b98384838b 0x1bc4285849b0902 0x1b8c31c892b1126)) (q (w 0x4ac0c0812902fe 0x1437081210306 0x5440aa80fb000e 0x9041228243038a) (w 0x2d02090c7a90db6 0x1bc30c812985b6 0x1b6c09081030cb2 0x9043d481e9048a)))) (q (q (q (w 0x54407d80df0486 0x261421d4121838a 0x4860e481208257 0x71609080051545) (w 0x45c0e6c32910cd 0x1407d8121038a 0x209c1fe859e81f7 0x5fc0c386590dc6)) (q (w 0x2a430286e1005e 0x1240a9814f11ce 0x11041b08b4b0016 0x2dc3738325065e) (w 0x104294412181f6 0xcfa020c697069a 0xe2432c86e3104e 0x554370817f030e))) (q (q (w 0x1a440a983471362 0x1bb401780410096 0x1b6c090836306a6 0x9aa020c0fb016e) (w 0x22f45bd412180de 0x118424384c5116e 0x716020823f0486 0x714042812102a1)) (q (w 0xd2445b84c50d2e 0x11042308363090e 0x3ec11f8243117a 0x55449141218082) (w 0x1bb20e2c6e107fa 0xff40e283e30712 0x44406f802f0dc2 0x2140a880930cb2))))) (q (q (q (q (w 0x10409081f90d2e 0x95c09441c581f6 0x6241b886190dd6 0x19640a881c50dc6) (w 0x1b6c06f8093010a 0x7e434b81e9016e 0x4a607d80410242 0xb6c4c580e91121)) (q (w 0x1e8c37586e104ae 0x10fc1b886190cb2 0x71636d81890306 0x1b8431c81410dd9) (w 0x1b8c51381550152 0x286c044802f038a 0x1b9c0948153029e 0x7e434b81e9016e))) (q (q (w 0x10607d80410242 0x1bc205bc1830f59 0x135c29140fb90a6 0x4a61ae813a8243) (w 0xce019806b16f9 0xc041278253055d 0x5a439f406b8606 0x144c2c8894a8277)) (q (w 0xee405980b901e2 0x71614a832b0712 0x2e2a0e9c7770601 0x1c120eac2950712) (w 0x56c33641d98552 0x1a2c0a589a283b7 0x3cc38041df8dda 0x7ec4b041e78e66)))) (q (q (q (w 0x1fc458642039242 0x87e1308798841b 0x84a11dc81114a9 0x12b43ae4249849a) (w 0x94e257821284a3 0x1da20d5c2d70355 0x2ec39342678552 0x9ee1a48ab884e3)) (q (w 0xcf2145c0e10cd5 0x1782149c36d0966 0xd143b942af868a 0xa9c0558780856b) (w 0xc1e45e826a85c3 0x16d2067c1f7019d 0xce446e431781b6 0x277a196c0d301ae))) (q (q (w 0xf5c364432f848a 0xbcc32a433187aa 0x7ee0fd89c48673 0x2daa036c06f00d9) (w 0xc94482434f82ca 0xd560fb821286a7 0x1a021aec25d0bb1 0xdde575864302c2)) (q (w 0x1a021c2c4af0e7d 0x2cf439d438b93fe 0xe660fb8486871b 0x90442b89f50341) (w 0xb2e45d82ca874f 0x2632106c20d120d 0x6e44e643cd809a 0xf5650e84a7079f)))))) (q (q (q (q (q (w 0x10e21ecc2f11379 0xeb43d243df878a 0x28f40a943ad8886 0x86e22b821a87d7) (w 0x2c6a205cb1f16c5 0x584170440d8226 0xd66416835885c3 0x1dd20cdc19b0ab1)) (q (w 0xf54252441182b6 0x1f6186807c87ab 0x276220cc1811569 0x2c101441b8226) (w 0x92c3bd81468407 0x229c1dc443780be 0x111e1e2878e887f 0x113617882ed147d))) (q (q (w 0x1a0222dc2a90ced 0x1dcc2fa447192ae 0x1206074866288fb 0xf1c57783fb0c81) (w 0x1be21e3c43d0876 0x4ec344448f962e 0x126e22d868c8277 0x1d920ecc1d90db5)) (q (w 0x25da251c6eb0552 0xb9c38344a58552 0xd72253c84f0cb6 0x92c310435d84c2) (w 0xfc44d983f28953 0x12ce16e87e687e7 0x8403c8045107d 0x121410d848a8987)))) (q (q (q (w 0xf9c3f782c48437 0xef2242c38904de 0x1322265c29d1022 0x13ae452823f1452) (w 0x4c624182390261 0x4c41218461090d 0x13041b184eb098a 0x1476522876a89d7)) (q (w 0x145433181710c45 0x14b612f85968a47 0xafc02182050335 0x97c4e4419b8582) (w 0x96e560820584b6 0xdda2acc8a51099 0x6d412d455d86e6 0x16061b98b6284b7))) (q (q (w 0x25a404583410b29 0xd0615b82290f72 0x160412d8add109a 0x98c4f889c08b1f) (w 0x9dc526832c8b33 0xb3c43d813d00ae 0x163c13185990272 0x15743428155013e)) (q (w 0x96c2c08add123e 0x89c4e38af880af 0x8144e481ef00aa 0x96c56e834100ae) (w 0x27b406940558b02 0x1ee404582870b2a 0xcc42682b70452 0x2b7448f868504c6))))) (q (q (q (q (w 0x10b41bd4033813e 0x13841bd40578d0a 0xcc2ac8057128a 0xb44c740338d0a) (w 0x8144e48a5b0b2a 0x2b7402a891f0066 0x5542ae825b0b02 0x2d141c186888067)) (q (w 0x13bc17f83010976 0x15e3f788c080ab 0x15204fc26f1131 0x182c2c289971102) (w 0x1a2c2bb86070f06 0x200c347868d07ea 0xe242fb40558d0a 0x126c173805481a7))) (q (q (w 0x265c32888030d1e 0x227c3af40558d0a 0x56c18241398dd2 0x196c2558658844f) (w 0x10ac332880284b7 0xcb64868144850f 0x277a1a0cad90dc1 0x56c334437b84c2)) (q (w 0xf2c31944ab8d12 0x9bc32c44bb8d1a 0xa3c14645598aca 0x1d0c0be862c851b) (w 0x15761598630851f 0x206c40389a10771 0x18c40ba86428b1f 0x166e0b686628b33)))) (q (q (q (w 0x167e371881f0d01 0x26d43dd80bf0a79 0x236a29ec911029e 0x594344437f86fe) (w 0x189409945ad8c52 0x172e0b081650c1e 0xf9a2f0c4d71325 0x23a431745e581e6)) (q (w 0x1a222fac6210c5a 0x1d02302c62900be 0x1c02303c68b0f1a 0xd24457460b895e) (w 0x22404284248c3f 0x16062c08b448c4b 0x15f42bf82d5121d 0x18be0fb8b310116))) (q (q (w 0x15ec1da88690ac9 0x12f427d46558d26 0x5540a844bd85fe 0x1224584865a8d3b) (w 0x13de24684f7106e 0x170a34fc4f5094d 0xd2e1a581f701b6 0x149c30184f709f5)) (q (w 0x156227bc5fb0be6 0x13ee26b84b71422 0x13b2360c3c50cbd 0x1b0434f84f709f6) (w 0xfb406f834b0cb6 0x199c3d1838707e2 0x12bc25686570faa 0x13d446483f509ae))))))) (q (q (q (q (q (q (w 0x198c33684f510be 0x198c360866c89ef 0x19b433184f71332 0x13ee49a836a89ef) (w 0x157c22284cd070e 0x840e280f88d3f 0xf8c2ac804500f2 0xe241f08859052a)) (q (w 0x197c34f866109a2 0x180440d85a910d2 0x199427684b709f2 0x13d425a865d0ca6) (w 0x8626b84ad0cce 0x216414a84c307c5 0x1984268838907c2 0x194c332865f0d3e))) (q (q (w 0x180c27c84910cce 0x17cc40d85a910d2 0x13d425a80210be2 0x19b426b84ad09ee) (w 0x2341d0825a8043 0x197c1ee8395011e 0x16144bc865a808b 0x1a7c1c885e90696)) (q (w 0x194412b80450cc2 0xe942218155030e 0x19941b584f5096a 0x13f2022c3730c22) (w 0x2d5c2d48601094e 0x1e626b84f50cb6 0xcb431780df12c5 0x7dc0a185811076)))) (q (q (q (w 0x196405d84af0cae 0x12b432f866700f2 0x1e6330866d09ae 0x5cc32d829f10ed) (w 0x37c20681f9117a 0x2a42e186590766 0x30405f8443029e 0x1e4328818713b6)) (q (w 0xdac02289350cc2 0x195c333866506e6 0x197c1e58631095e 0x13dc26b84ad077e) (w 0x1982010c0210cda 0x841c3838909f6 0x199c27b86650cbe 0x23843184021895a))) (q (q (w 0xaa449840458aba 0x17c402281870ca2 0x1e62f488690ada 0x19942f0869f0cc1) (w 0x23632f84d709ea 0x17c422187ff0089 0x9bc046886900f2 0x196c32c865f0cca)) (q (w 0x1162568667096a 0x229452884610485 0x88c243407983ee 0x199c03c8044811b) (w 0xfd425784ad0cae 0x19b425a84f70042 0x1ffc221402189ea 0x3e625c85bc808b))))) (q (q (q (q (w 0x5ce07f80fd0b89 0x286420d81f51349 0x7d612b8626838b 0x1d7a111c5af07c1) (w 0x12b43b2425b895a 0xc0c406829c8697 0x54c0e081550152 0x9143778243029e)) (q (w 0x7ac0f4823f0d1a 0x1c1415d82bd01be 0x51402e854a8577 0x63c5bf42bd8292) (w 0xe9613886ec872b 0x26ea206c10f0b69 0xca42da441b878a 0x12e6509843c8923))) (q (q (w 0x130e1be88db12d5 0x1eec4df8af70b69 0x13ee1e2876889ef 0xdd43b144fd8e4e) (w 0xf443b4454b970e 0xdd45c145598c96 0xacc1e8839a8abb 0x152c315876902f6)) (q (w 0x1d021cdc64b0daa 0x2e0c1cd85bd86e2 0xdc43b1439b8daa 0x17ce36a84af0b87) (w 0xa4a300c0bb0dd9 0xb9c21b462f8ea2 0x2c4473866b01be 0x18bc3b5834506da)))) (q (q (q (w 0x18ac0a586d50ea2 0x37c21b462f8a96 0xdb43b588e705ba 0x18bc3818293068a) (w 0x152c315814b0ea2 0x92436a8b830daa 0x1dc07880168c5f 0x51c034828105ca)) (q (w 0x180c43283030292 0x16e42c285470a5e 0x92c1fd843b0b82 0x2bc421b401780be) (w 0x1dac5ba82d505e6 0xdb40ae866b002e 0x18bc39a84af0ec6 0x152c315805f0492))) (q (q (w 0x1d443a787150d6a 0x17cc0a587410daa 0x1a627e843c802f 0x1d0418185830fbe) (w 0x2dd20a3c5f30296 0x1b545c1875106da 0x92c0a382d5049a 0x1ff20a3c76b0daa)) (q (w 0x1574315415d970a 0x2a220a3c6d5028e 0xb9c381866b02fe 0x5c345839b05ba) (w 0x19ac0bf84f68493 0x10ec1fd84090e6a 0x92418185830fbe 0x1d8c1ba862b0496)))))) (q (q (q (q (q (w 0x1d041cd86d5095e 0x5c34585f30296 0x274c18b4017828e 0x5fc42881fb03ee) (w 0x16d20a3c2d5002e 0x51c3dd87b7157e 0x7ec4284147802e 0xd8a124c2d515fa)) (q (w 0x9412181318262 0x9242da89f5004e 0x5c0a78151010a 0x9ac0e58a9c849b) (w 0x9437689d7108a 0x1d3c35a801313ea 0x1d8c12b80170452 0x16d2009c0a90c56))) (q (q (w 0xb5c0a880130f6e 0x4e0a5870305b2 0x26dc08789ef0b69 0x93416a8013002e) (w 0x2142009c1470c96 0xb5400981fb145a 0x9ac24e861e8027 0x7e411f88bd0492)) (q (w 0x28244cf41fb802e 0x60c3a08769071e 0x51c0a5876310a2 0x7242da42498026) (w 0x90c12489b7021e 0x7ee0fd82d5002e 0x1da415983d1133d 0x52c42881830e82)))) (q (q (q (w 0x9240fb81fa8493 0x51c3258763002e 0xae413a40138026 0x5e41b14015802a) (w 0x27c419481c901b6 0x1c0c3bf8734828f 0xe1c06f89b7084a 0x5c05d8941124a)) (q (w 0x2cac154899e82f3 0x1d8c3b4814b0dda 0xf4141801483f7 0x249406480cb0532) (w 0x151c29a856d03be 0x1bb405d814b0e2a 0x642aa40158d16 0x11b4065829b0bd6))) (q (q (w 0xa141ce85330a42 0x13cc278854308d6 0x17ec0bc89410776 0xf2c15680150b4e) (w 0x52c16a80170452 0x5634586ed0176 0x7dc45283cf060d 0x2004038818d10a2)) (q (w 0x1d0439380150c96 0x5c3a8876903f6 0x4e009876309ea 0x5fc3dd8a2d02b9) (w 0x18fc1928b8c802b 0x107a00cc73510ce 0x1d4444a803d86da 0xca4263810c8193))))) (q (q (q (q (w 0x1b3c2da83a70197 0x5c04e80c9135a 0x231419c40c98202 0x219c00c83290ed6) (w 0x1d7425687630192 0x2a40a58017013a 0x43c1d040198202 0x27b400b85b5118a)) (q (w 0x45c433409d802e 0x1bc00c81948193 0x284c064814f0482 0x5c01380250e4e) (w 0x32604e8b850866 0x26f2068c0d10329 0x31c54f876b14ae 0x3440e38195054e))) (q (q (w 0x64256866b0ec6 0x231404e875d0c96 0x2e143938a130dda 0x43c00b814f0866) (w 0x71200cc0c90b6a 0x5c08980050ea2 0x245400b40198032 0x3262318362813b)) (q (w 0x27444d804b0f52 0x2c00280c4813b 0x231430640198032 0x57600b80db0b6a) (w 0x31e1548b2b018d 0x1dac33587690dda 0x2144628a5705d6 0x9020bcc0190b6a)))) (q (q (q (w 0x26f20e2c1c704c2 0x286400b81ef02f2 0x1d742568763038a 0x16d4042801702ba) (w 0x131c3b1415d8032 0x1d740df84ad08ce 0x5c4fa8025004e 0x2a620aec15d02f3)) (q (w 0x77e4f685b5118a 0x6600b801902ba 0x5c04e81df002d 0x1d0425685c2813b) (w 0x2743ae801902bb 0x276156829a8033 0x26f425681c50ec5 0x5c0fb81ef0eba))) (q (q (w 0x71412e89bc83bf 0x5c3ae84ad0ec6 0x926230849883f7 0x93658687f11701) (w 0x15d42928271120d 0x8fc0f482c30dda 0x38416f8155002e 0x1a2c33587030ed6)) (q (w 0x14fc1d2890684d7 0x91416f83030af6 0x1a2c3b5815504d6 0x1da2135c7030cd6) (w 0xdc43358741018e 0x31e3b1876b0dda 0x3a413aca270e69 0x7b2141c75101be)))))))) (q (q (q (q (q (q (q (w 0xf94104803b00a2 0x15c442081270586 0x15f4181403b8a72 0x36c507405182aa) (w 0x1cd40f48a270486 0x1442b8803b0586 0xa0c0aa82290ea2 0x1242093c0170eba)) (q (w 0x289c44e89ad022a 0x49c1fa851d0f46 0x12b43ae806f0c56 0x19ac16f8751048a) (w 0xa0c3ae406f8ed6 0x95c4c18127895a 0x7b60aa81890c56 0xb0c07c857100a1))) (q (q (w 0x1d04204812702aa 0x1bc11f81e903da 0x19ac16f8017018e 0x146135876b0e06) (w 0x18aa037c2ed07b1 0x31e2e1825706e6 0x260a07cc2670dd9 0x9c40a240c7818e)) (q (w 0x15ec07c8300824f 0xb7407cc2c30ade 0x8264a98b7483db 0x1a61b880690e81) (w 0x2bc393426b8fbe 0xa6c00a864b050b 0x1bb409382670d16 0x99e00b82410382)))) (q (q (q (w 0x99c29f85b700d1 0x1a6428826b0ad6 0xcf421784e10a19 0x26f43a884c506da) (w 0x99e00b826104ba 0x3e416a806910a2 0x1a60f6876b056e 0x7b43b580130fd9)) (q (w 0x1a43b1825100d2 0xa2c38140f9848a 0x16d2128c2ed05ea 0xb3c0ef89f104ee) (w 0xa2e00b885705a2 0x1c0a156c2a915a9 0x5c0f481f7018e 0x50c3008606818f))) (q (q (w 0xd8c02688668567 0xc1e11f801685cb 0x5c59889770e05 0x122a18bc2a90296) (w 0x16d219cc36308c6 0xfd439a85530a52 0x214427d893b12ba 0x5c09180db0e4e)) (q (w 0x2112091c2b7048a 0x90c0e086ed050a 0x192c122814b002e 0x48c3358015050b) (w 0x3e60a580f903d2 0x7dc0a980db0819 0xe6e00b8019106a 0x45c087849110cd))))) (q (q (q (q (w 0x6441a839b02a6 0x19ac00a89b08737 0x3e406f815301d2 0xd8a1cec39b0e06) (w 0xe7439a834706a6 0x52c2da872709f6 0x37c0a981790152 0x5e61cd870301f2)) (q (w 0x2c05f882f0509 0x3e406f815302f2 0x19aa0bcc39b0e06 0x2e1400a81f90246) (w 0x3e406f815302f2 0x3e600b839b0e06 0x160c3ef84b90e4d 0x192c37682a7060a))) (q (q (w 0x10cc0a5824501f2 0xa6c50987ea81f3 0x2a437682a70e4e 0x70432584330296) (w 0x48e00b80f90482 0x7e407e89f10b69 0x54a0bcc017047e 0x48e07c81790246)) (q (w 0x4c16189890ae9 0x7b4034876b0ab2 0x1c0c091866b0506 0x8fc0f4814b03ee) (w 0x54a091c0f9002e 0x5c00c8857081a 0xa6c135856a82f3 0x1a406f888d054e)))) (q (q (q (w 0x1d8c37681790e06 0x48c3ae84ad13e2 0x8fc0f482410382 0x192c07c814b002e) (w 0x5e600c81528247 0x16d40fb80290481 0x5e408b810f047e 0xa607c801710ae)) (q (w 0x8fc3b181e900d1 0x52c00b875d095a 0x5e6014870301f2 0x1d8c00982570fd9) (w 0x7a40a8806900a2 0x1c0c00a814b047e 0x2e14488862b0052 0x48c00b80f91456))) (q (q (w 0x2e120f6c0df02f2 0x5c11f815303f2 0x9ae0f6812301f2 0x3a45c283cd0e69) (w 0x9ac0bc823f02a6 0x19ac014870303da 0x1d4407c8123002a 0x2c0624015802e)) (q (w 0xf409f402993e2 0x80404a82170432 0x19ac39a80290b6a 0x1c0c03480e101e6) (w 0x1a2c0a587510032 0x1d8c00b89f1002a 0x660f4875d095a 0x3cc09f803d0e69)))))) (q (q (q (q (q (w 0x80403482170432 0x7a40a587510e06 0xa4033828a8053 0x543458751012a) (w 0x1d742568763038a 0xa600b89f10b6a 0x2ec27d89270835 0x1bb41c387690e4e)) (q (w 0x25c52b80910ed6 0x1a2c0a581df04ee 0x27c42da8019002a 0x66014866b002e) (w 0x6438180e100d1 0x1a2c0a580290cd6 0x1d742568763002a 0x13ec482401983d2))) (q (q (w 0x1bb4393832504e2 0x52c00c804d06c6 0x1c9a00cc0150d16 0x1a2c026836314ca) (w 0xf740924029802a 0x7402d82e50006 0x206c37681491282 0xc942e085b70a8e)) (q (w 0x25fc21e83970c56 0x1c5435a833d06ea 0x12b43b1814b0ea2 0x5434580ad0eba) (w 0x16d403984331426 0x5c4f8864b0052 0xe18380190e4e 0x1cd200cc14b0f2d)))) (q (q (q (w 0x119438180f3113a 0x644928241114a 0x5c27e87270dda 0xc00a868b0296) (w 0x49c27e80188007 0xc37680df0296 0x1c9a001c0150d16 0x1a2c219814b0566)) (q (w 0x20e200cc4fd002a 0x1c0c0798735068a 0x1a2c00b821d136e 0x6406f8003002a) (w 0xa60798274803b 0xb4c14480cf1379 0x37c00b81f7136e 0x1c0a00ec01d0032))) (q (q (w 0x1a2c3a8801d0052 0x6600c80df002a 0x1bc17584bf11d9 0x6d4122814b05aa) (w 0x76001801903f6 0xb3c13b80cb0b69 0x13ec4d38239003a 0x7ec00b89150e4e)) (q (w 0x1d7425687630006 0x1e5c0a280df0032 0x52c27e87270c02 0x25e200ec0150d16) (w 0x94413340298fc2 0x241c33580290ed6 0x9140a58797028a 0x1d8c27d801d0e06))))) (q (q (q (q (w 0x7ec300875d095a 0x6400a868b0006 0x14fc27440038e4e 0x192c345857b01e6) (w 0x6340c189790c56 0x52c0288395031e 0x1dac38180030e82 0x37c0638242802b)) (q (w 0x1d4444e8a2708c6 0xc3a0814b002e 0x1a2a00cc76b0abe 0x7606f80f3029e) (w 0x1a2c1218ae902a1 0x15ec29f88070f62 0x31c37683170552 0x6439a8015003a))) (q (q (w 0xc3a0814b0ed6 0x1da43818727002e 0x91453740158ec6 0x90c11f864b0382) (w 0xb0c34581e90062 0x15ec29f856f0f62 0x52c3a882a90602 0x1c9c00b80030e82)) (q (w 0x19aa00cc6ed0e06 0x3a400e868b0306 0xc3a0801901e6 0x5400987690e06) (w 0xabc22f83628027 0x51c1a28a210b6a 0x1d4400a80130e6a 0x4e0018741002e)))) (q (q (q (w 0x5c4f584610f51 0x22c067806e802b 0x51c00a83490b6a 0x1e400b801303ee) (w 0x14ea009c013002e 0x16f200ac79109b2 0x572009c0130006 0xe009875d0006)) (q (w 0x1922009c58516cd 0x5e31b84af06ea 0x9c12181311115 0x40431a89f5004a) (w 0x28b40a78151010a 0x3f40d14017802e 0xed41f1401981fe 0xfe4350401d886a))) (q (q (w 0x5c2cc402987ee 0x554599864315d6 0x266c11582be802f 0x2164320403d84de) (w 0x192405786ea809b 0x19041e5873680a3 0x19e1dd83bd0712 0x1a632180af146d)) (q (w 0x132a037c41507dd 0x1ebc33640798712 0x1e6417689c2812f 0xcec122876d10c2) (w 0xe245ca83030f5e 0x1d54045800305aa 0xff41b88742815b 0x1d940018389065a))))))) (q (q (q (q (q (q (w 0x15ec056875f095a 0x24942a0853f1082 0x76c39486ef0176 0x464346866d0e6e) (w 0x2b606f810f020a 0xe2403f82e30a31 0xef418182a50542 0x148440b857b053a)) (q (w 0x249440985430a7e 0x1bbc0e083250176 0x1cdc336824306c6 0x424025872903b6) (w 0x2c8c2e2868d0236 0x37c35c875301b6 0x12e11f8245056e 0x22c4d388b91465))) (q (q (w 0x28ca03fc8bd015a 0x22f44d382d11176 0x22c03f804a8117 0xdf402a81908097) (w 0x1fe1d0821280ab 0x183a045c1690409 0x18ca056c61302c2 0x2b6056817702ca)) (q (w 0x66a010c0210cd1 0x3160e8826f0542 0x1a3a063c25d1475 0xdfc0c840cb85be) (w 0x48e3da870081f3 0x2d22092cb130e85 0x28c422441278552 0x52607f81528263)))) (q (q (q (w 0x52e2bd880714a9 0x142c284849f13c1 0xf1439b415d837a 0x29409f41798e5a) (w 0x4fe3e58736814b 0xff419f80750875 0x1d4c35c87430cda 0x20a414a40758e0a)) (q (w 0x6461fe83c507be 0x66e3a18ac50cd9 0x8920e8c4270c2d 0x97c12041db8206) (w 0x24c0a741df838e 0x29e37380a68127 0x1b8c0b883730c31 0x286a0f6c65902ea))) (q (q (w 0x7b41b98b7115fa 0x7ec05380d483f7 0x29e0f680a302aa 0x7b40aa809316e1) (w 0x24e1b980a7005a 0x1b9c0be80450dc5 0x29e049861902aa 0x1b9c0be87c70dc5)) (q (w 0x29c049861903da 0x29e0bb86188127 0x35604981610c71 0x35433b8419014d) (w 0x24c31c81ed0dce 0x5ec37140a78146 0x24e0498639014e 0x1b9c051818f1569))))) (q (q (q (q (w 0x33c47989b6814f 0x35637387c6819f 0x37c0678a270681 0x15ec29f8211028a) (w 0x12bc12b821316ce 0x60c375891b0cee 0x24c373844306e2 0x35405180a70c32)) (q (w 0x28c373859d031a 0xaa401e82fe814f 0x15b42c2821303d6 0x33e1378527057e) (w 0x3561b889b50a45 0x12842648217135d 0x23fa0f5c991043a 0x1d7c28182a904d2))) (q (q (w 0x7ac0678a830bf6 0x11a417882d50376 0x264410e84a10992 0x26bc10940cf8006) (w 0x135437a880883d7 0x2a0c47f80d506e2 0x1c140ec86ff0a06 0xbc416a81bb019e)) (q (w 0x264410e821705ee 0x148a067c1bb0526 0xbdc4c840d586ea 0x7b41b880d483db) (w 0x6e417889ce81ab 0x816213832283f7 0x86632d81750df1 0x1be2112c25d0425)))) (q (q (q (w 0x14141fa83710876 0x1e0c3ef84ef09aa 0x764180857f0b06 0x8ae26484690e0a) (w 0x10ec128c4810e59 0x160c2b787df1182 0x1cda12ec3010af6 0x20ec15480e981d2)) (q (w 0x10ec2e085271182 0xfd41b8825d0ef2 0x264416a821d0456 0x35406781ed03f6) (w 0x1e1427741ed8942 0x1344119813e84bb 0x201c2b78869057e 0x8fc1098abb0af6))) (q (q (w 0x23fc26a8375005e 0x85c115826f03da 0x26440fd82d5043a 0x35606a80cf0942) (w 0x19b209fc2a904b9 0x35400140e981d2 0x35c0f283aa81ab 0x2a4c14b41e58766)) (q (w 0x1ef431041ed8532 0x16943ef8a3510b2 0x5ec39d87a683f7 0x10ac21680171666) (w 0x5c0bd859a842f 0x19140b68664843b 0x108c553821d06f2 0x2b8a0b6c217043a)))))) (q (q (q (q (q (w 0x1fea0b8ca6b02e2 0x5c40db820507ae 0x148c211816d02aa 0x6f40aa880082e3) (w 0x5c60b6852302e2 0x5540b881bb1001 0x102a0b6c52302da 0x173c49f417180de)) (q (w 0x1b743728405148e 0x17da102c7830dde 0x21e4572421789ae 0x1f742f0422b9336) (w 0xc0415c84d284bb 0x16dc23d858510d2 0x242c369840f0b82 0x97e1e2838907be))) (q (q (w 0x19a2133c1131229 0x1522134c701067e 0x158c3a1426b8712 0x9d608783ea84e3) (w 0x8e422a84ad16a1 0xa0e190831f0636 0xa0c16988c502a5 0x9d41768a4114b2)) (q (w 0x9d613381a1021e 0x115c08789a71481 0x9d40fb83990342 0x99c0e381c908c2) (w 0x2c8a141c7a904eb 0x169a0e6c117039a 0x2da41de89d30026 0x1cdc19283290712)))) (q (q (q (w 0x7340a980a910ce 0x14a403788c68027 0x53c0a989d30112 0x131c0f18a06850b) (w 0xa120f1c32908ce 0x55450c801305e6 0x1d540e68153029e 0x2d52144cb6904ce)) (q (w 0x1bc0db874901a2 0xbcc17689d3050a 0x54c04487b707d6 0x16142d94285821e) (w 0x219c19280670b4e 0x554054828500cf 0xfac3db815305aa 0x2da44e98289021e))) (q (q (w 0x90c120824503c6 0x10413a8283037e 0x9d6109802f04ce 0x193c1e5858f11bd) (w 0x15fc30187830aee 0xfd4180857b0afa 0x55405480670a52 0x1edc0a9838f05aa)) (q (w 0x10408789d307d6 0x7240f1406784ce 0x19c4c381e393e2 0x2c52033c267037e) (w 0x1ea4220846109d6 0x236c294428383ee 0x90406882450026 0xa6c51981c105d6))))) (q (q (q (q (w 0x1d9440381c506da 0xe3c18084ad0af6 0x261c50c89d305aa 0x1d7c3aa804b0082) (w 0x53c0aa81530152 0x19c0f18267039a 0x9d40178283037e 0x100c42340138426)) (q (w 0x73620a881481a3 0x3cc0c6814f0d09 0x1214332864501be 0xcec37e809f01a6) (w 0x86c1cc872f03d2 0x1b9c0178545090e 0xc10987490eb2 0xc7c22984af095a))) (q (q (w 0x6dc35f875508ae 0x27e25a81bd0376 0x27e04f83710e99 0x1d241b884ad0e99) (w 0x1bf41cc825283c7 0x7a41b886c30e9a 0x78c10d84870676 0xa1c0db8453037a)) (q (w 0x116428382d50636 0x1cbc40a83f508ae 0x153a04fc09f039a 0x6f43aa8ae104be) (w 0x1c3c35481bb036e 0xe320e6c09f0e76 0x27c00181cd029e 0x4d409b84210e5e)))) (q (q (q (w 0x6ec0de86fd05f2 0xfd422b84590a0e 0x2b343904135902a 0x20541fa82d50dce) (w 0x141c179866502ea 0x27c39d845708b2 0x1cba09ac755026a 0x2c3c2af899907f6)) (q (w 0x1d3425680030e92 0x1afc04f873b08a6 0x1d540de81bb036e 0x1d645708792826f) (w 0x6dc0dd81bd161e 0x4d404f873b0eaa 0x2bf454786aa839b 0x19943228a6b141a))) (q (q (w 0xe3413f817b02fa 0x4dc5878455048a 0x4d435f809f0e76 0x7340de81bb036e) (w 0x4d620b89fc813f 0x4de15483c5133d 0x13ca038c09f00e1 0x18220dbc3b9103a)) (q (w 0x2c1a0ddc77f01e6 0x1db20dec2131506 0x8840ac41cd942a 0x2b2421d41e382aa) (w 0xd341b1421b8c46 0x94e42583b88483 0x175a12fc09f0679 0x28b2133c5bf095a))))))))) (q (q (q (q (q (q (q (q (w 0x27c400428382fe 0xa1e04f841c850b 0x22144c09f06d5 0x27c26c4009813e) (w 0xa5e04f89748517 0x10ba14cc09f083d 0x27c4c642b3813e 0xb8e04f85d885bf)) (q (w 0x14c2178c09f1159 0x27c1c042f9813e 0xc5e04f87c6860f 0x251a18dc09f14b9) (w 0x27c59f431f813e 0x3604f800c8643 0x2c2099c09f0265 0x27c01840b1813e))) (q (q (w 0xc8e04f87a68063 0xaba149c09f0525 0x27c1d642af813e 0xcc604f8330867b) (w 0xd721a0c09f08f9 0x27c513434d813e 0x82604f820886a7 0x130a022c09f0089)) (q (w 0x27c2c9435d813e 0xde604f899486d7 0x15207cc09f01f1 0x27c00a4055813e) (w 0x27e04f859c802b 0x24e204ec0af0139 0x13ba1bec15b0176 0x2c0a1bfc5f1097a)))) (q (q (q (w 0xe3638483818176 0xe56186830f1009 0x179c33d85a50701 0x1c2427a839500ce) (w 0x73c0e140678e2e 0x1c32000c3110002 0x29b4000853706e2 0x169c40d856d0be2)) (q (w 0x9d433d80bb12ce 0xaa4033871901aa 0x11d425a87090e2e 0x654182290006) (w 0x5fc46082db0cb9 0x18f40a9815101be 0x2a405d80af0cf6 0x179c29385a512ce))) (q (q (w 0xc3c13784d30bd2 0x43798003061a 0x81c15c89308003 0xc02033c2a714e2) (w 0x1c340b489250572 0xdf4498865d0266 0x1c5a033c0670c7a 0x151c2b680670552)) (q (w 0x2ec4b385a70b0a 0x6000870880cf 0x16cc12282d50411 0x22aa0e1c2a9060a) (w 0x1c220e7c30d061e 0x2294379406780ce 0x81e000871100ce 0x169a033c0670de5))))) (q (q (q (q (w 0x2ec1548b03047a 0x1c440fb87090e2e 0x98c30e81650002 0x1792033c067040e) (w 0x1872103c30d0616 0x19c362834f06ea 0x2ec58185a70a8e 0xfd436540678e12)) (q (w 0xd745a6865d0e16 0x9d618681870266 0x9d438683c50e2d 0x259c1df80af0c7a) (w 0x19ec1868309076e 0x179c2d785a500ce 0x9d63848003039e 0x125c14581d112a1))) (q (q (w 0x16842f183950e32 0xc3418483bf076e 0x1c320e8c7090e2e 0x10540e1865d02ea) (w 0x169c38585850632 0xc2c18483b703aa 0xc3848717061a 0x438882750de6)) (q (w 0x61c00a41d587ea 0xf2c1e2863d0e1a 0x22a42f888ce802b 0x541db81d51036) (w 0x1c5c18683090552 0x1c44033867b0e12 0xf8438540158002 0x2d340c383f506ba)))) (q (q (q (w 0x16bc1db83c50e1a 0x85c2f3863d0b4a 0x74400a8719072a 0xc2c18487170e12) (w 0xc0008711061a 0x19ea000c0670cf6 0xc2c10383e71566 0x12bc3624015861a)) (q (w 0xa033c0010e26 0xe320e7c5e7039e 0x19ec38587090746 0x37c185810f0232) (w 0xc269826d0742 0x1c44186830f0bce 0x1bcc0008713095a 0x218a0e8c067039e))) (q (q (w 0x187c13d88bd089a 0xb340e885790556 0xc06d84d304da 0x1c440e786f303ee) (w 0xc3418785e7095a 0x73e03380010e26 0x15e41f3811b0e15 0xe840e8c0db01be)) (q (w 0x756186830b03ee 0x1c4c0ea84ad0e21 0x19c0e785af0002 0x7dc0e889b683ab) (w 0x7544af84ad0e22 0x4389830d0616 0x7460e785af00ce 0x7e41a483390485)))))) (q (q (q (q (q (w 0x2a4581406780ce 0xca444e870b002a 0x19c2bc40158e22 0x1bcc2568711002a) (w 0x1694000871303a2 0x1c2a000c1cf0b5e 0x54c06f811107ce 0xe34581867b0152)) (q (w 0x16bc2d2830d0616 0x636e8001039e 0xc7a00ac2db1615 0x2344182406786da) (w 0xfb408e41cf8b0a 0xd2c3af411d87e2 0x5de0bb886483a3 0x1bac3b284a50e01))) (q (q (w 0x29b401741d58ece 0x8c4182857b100e 0x2ec01741f7846e 0x7dc2b486eb040f) (w 0x2cba0fbc4a30dd6 0x7cc4be42438812 0x16cc39441f385de 0x15bc292857b124a)) (q (w 0x48c25580150aea 0x19a4088868901be 0x464380826f020e 0x249439242758dd6) (w 0x9d613a800284f7 0x2b34145cb1f0245 0x17042c286eb03aa 0x13c2155c76507be)))) (q (q (q (w 0x12ac10642b98946 0xb743b342ef8cd2 0xbbc34443098516 0x1cfc0b482aa85df) (w 0xfd438082ef082e 0x1bac34480bb07de 0x128c0e942ab8e4a 0x2c7c14581711372)) (q (w 0x1a2405d82ab0ece 0x231413686eb02a6 0x23c13a80070016 0x22f400741718e4a) (w 0x1cfc588878e801f 0xc0938669026a 0xa2e15488b307ea 0x12ac0b481350e7d))) (q (q (w 0x290c14541358d12 0xb1c28387650ece 0xf5413b86eb001e 0x54c09a88f9084a) (w 0x1c00588c504ea 0x22e2007c08f02e2 0x5c40078a5b03de 0x9d404784250bba)) (q (w 0x23e0b48688801f 0x2c42145c27505bd 0xe1c1c889410512 0x10ea177c7250557) (w 0x1f7c17c873f011e 0xbbc185c8b307ea 0xb4c0f780130d12 0x1bac00182750452))))) (q (q (q (q (w 0x272a186c00f0b4a 0xc2a007c00f04ee 0x1bac34485a50556 0xa4450c42ab8e4a) (w 0x22cc003830d02a6 0xa4613a82ab0a02 0x22cc148800f0bbd 0xaac14583450a02)) (q (w 0xb7a145c2750016 0x2c4421e429187d2 0xa242db873f03c6 0x1bac19182ef1036) (w 0x20c1c8800b0686 0xa4404481530d12 0x9d414883f104ea 0x9d41a985dc8113))) (q (q (w 0x7a4359823e83c7 0x15ec1848155057e 0xa742b388070ae2 0x54c054888b0382) (w 0x224212800b029e 0x1c0413781e304ea 0x128c52a41e38006 0x1c042b98521047f)) (q (w 0x8fa148c0a90006 0x2a400187010ace 0x11e451284fe847f 0x1d6c58f876705ba) (w 0x8fc3018701084a 0xc1378291057e 0x22458f876705ba 0x1a4a11fc70104ea)))) (q (q (q (w 0x192415380ab02c2 0xc11f8091012a 0x5c40f186890e02 0x9d40448b1f0ece) (w 0x15d4292827a8123 0x19a425589b9002a 0x9bc0f186890122 0x24637587010006)) (q (w 0x2240aa87b70269 0xa2c2c141358122 0x128c09a80910602 0x24413a82cf05aa) (w 0x22404888b3001e 0x1f043f88014801f 0x2260a585da802b 0x1cfa048c1870f6d))) (q (q (w 0x100c3d587670062 0x3f4334800f0e66 0x2b343b2413587b6 0x1bac0038b4f0246) (w 0x1cfc07e8b6d0e4a 0x48e1ed81350122 0x1ccc0a980a90281 0x3f40918649001e)) (q (w 0x48c00187e50e4a 0x52e1538176826b 0x2de09a80b70e7d 0x4d647580850f91) (w 0x168c13480a913a1 0x1cfc3be87ab02de 0x1c941c48123026a 0x2dc00787330006))))))) (q (q (q (q (q (q (w 0x5861538088826b 0x5ae375862902d6 0x52c2bd8a530ec9 0x7bc165416f8426) (w 0x8a40a980870026 0x1440b5870102de 0x1c9409186490dd6 0x18a4334800f0e66)) (q (w 0x21e00180b7026a 0x1c0437580af02d5 0x19a409a8087169e 0x19240038725016e) (w 0x27a043c0030246 0x1160c68045052e 0xae204fc3730b59 0x206c2f882851486))) (q (q (w 0x1c943b283891282 0x1a240078733077e 0x63400186eb010e 0x48e2148128816f) (w 0x25409183170441 0x63408283730016 0xfd42d685aa8247 0x1ccc001838906e6)) (q (w 0x48c38086eb0176 0x110c00780870d12 0x2de39280b7031a 0xa2406f809b0441) (w 0x169c2a384e906ca 0xc5c22183bf10b2 0x1ccc00586290e4a 0x29843248003001e)))) (q (q (q (w 0x1bac0438689016e 0xd6c1ea409b86e6 0x414179850b136e 0x79c4a141238856) (w 0x2e243b241298e02 0xc3758a61054e 0x3c39980870d12 0x4d639280b70c92)) (q (w 0x4a409a81230ecd 0x18a415384950426 0x298404d8155031e 0xc37580b70c92) (w 0x26e0438689001e 0xe245ca8b270779 0x205c2a088410e66 0x26c56581450a86))) (q (q (w 0x1c940438689001e 0x26e043809b0956 0x1a2404d80bb0e49 0xc375809b810e) (w 0x48e000851a816f 0x143a094c0010b19 0x428941358002 0x5ae00086d2828b)) (q (w 0x16220b7c0010ba9 0x407a41718002 0x37600080dc81eb 0x9ca032c00100c9) (w 0x415e41778002 0x60008028831b 0x2c82014c2b7006d 0x6e40f941e3966e))))) (q (q (q (q (w 0x31e12480c683e7 0x2d12034c0690e39 0xb7a110c5970b96 0xd1c1b18465117e) (w 0x2ec40c8924847f 0x126c238868c8493 0x213405d891a84e7 0x9bc0de824c84eb)) (q (w 0x1ba437f86870cce 0xfca126ca830ec2 0x562005c3470016 0x454085837506e2) (w 0x12bc25541598016 0x42c11f821302b2 0x32a0acc00b022a 0x17a429388c1155e))) (q (q (w 0x1a3c4b986808197 0x134c1c382f1126a 0x111424683410196 0x9bc34382af0912) (w 0x37c11f82130962 0x19dc0ac87730092 0x19e40858651068e 0x1a2c005811b022a)) (q (w 0x27ea065c00b022a 0x8fc17883870492 0xd8c192877301be 0xd1c01780cb02b2) (w 0xdd4126427b8016 0x42c11f827b0bba 0xc0ac81150236 0x9bc106424d8016)))) (q (q (q (w 0x259433186f90e8a 0xbc43d1893507ea 0x37c05d8249070e 0xc943b9811b0216) (w 0xc065815906c6 0x1242448341005e 0x32e0058347049a 0x84c106c3711195)) (q (w 0x1bc414988ca84f7 0x1b6c13d86e312e6 0x122424680cb0cb2 0x42c08d8159049a) (w 0x8fc109800b0092 0x2a8457a400b868e 0xfb400581a70016 0x1d140b4868e8093))) (q (q (w 0x42e25787668197 0x56615489a109e1 0x21243a2885f0fed 0x4542568a2b048a) (w 0x3fc33781130e0e 0x2b208ac8e30ec2 0x1eec2df423f86e6 0xafc02182c0849b)) (q (w 0x9ee1b9873e8087 0x11fa107c20f0605 0x6ee2a081bb0ae2 0x9bc145c81f006d) (w 0x5c20f3c1e70e02 0x288c4c3417180b6 0x1eec3db89868523 0xaae1098297945a)))))) (q (q (q (q (q (w 0x1eec00880bf0d39 0x148c2cb8155145a 0x2b941c486d88023 0x5a157c4450006) (w 0x5f4219817b0022 0x9340aa8a2c8023 0xa5c10984af010e 0x2afc0d8424d82aa)) (q (w 0x7c40ef87bb001a 0x2db425782130f6e 0x5ec00b8155049a 0x5420efc0110866) (w 0xdd40ef41f1817e 0x2bcc23341df8022 0x179c21a8222849b 0x9342228ae5142e))) (q (q (w 0xcec05483ff0712 0xd8c015826f16b6 0x724049836f113a 0x5ec00b8329005a) (w 0xcc33c868b0866 0x4404784af0426 0x7414a402d83be 0x2b942f385a50b5e)) (q (w 0x37c2458445055e 0x2d6c02783ff0126 0x14c0058349064a 0xb42ca892903f2) (w 0x2c7434580330cf2 0xdd404784af0426 0x460b4801103be 0x261a00ec1690cf1)))) (q (q (q (w 0x1b2016c7b7028e 0xce58e808b05ea 0x13e3e588a30589 0x14e46087d10b65) (w 0x1b617a82b302b9 0x84a010c0210cdd 0x7437c408b9116 0x2d7407c8b44803b)) (q (w 0x5764da821281f3 0x84a0fcc09b0b7d 0x59424d422384c6 0x3f42eb424d9562) (w 0x199c3dd896f01fe 0x58c5af8b5902ea 0x10f207fc1550866 0xa7206ec40701ba))) (q (q (w 0x14fc40389a30036 0xb542d9401b8176 0x13542c281758a12 0x98e21e87930b82) (w 0xa5607f87eb14a9 0x1e4a14bc0ff04c5 0xa5c3b0829d89ae 0x1cb214bc0ff07ea)) (q (w 0x9fe330873904fe 0x1cda0f7c1ef0425 0x8ec42c42af90b2 0xae61fd816a8477) (w 0x148440b81590771 0x2a4438341598f06 0x84a15ec6f90dee 0x1e2c39642c193d6))))) (q (q (q (q (w 0x31617e80c48597 0x3ea15ec6f50579 0x1a540b582b907ea 0x3ee1e284750dc2) (w 0xabe40b8159055d 0x3cc3a980010659 0xf141e180bb0712 0x6014882702f2)) (q (w 0x1cca014c0fb0ddd 0x214c4e440fb826e 0xbf605d8b9885df 0x1a22184c00f0b7d) (w 0xc2e346849b133e 0x23da186c0bb1085 0x29c32c430f828a 0x48616e812100a6))) (q (q (w 0xc463b384ad0ec1 0x1a0416d83fd04e5 0xc660c98886862f 0x14a19cc13500d5) (w 0x6d4132434185b6 0x8244fb830709c6 0x28ca183c4971322 0xbd417b8303065e)) (q (w 0x28fa17ac30705aa 0x230217bc4e7116a 0xcbe377876d05ba 0x202a1a1cb01024d) (w 0xb544ef84cd048a 0x22a428582f709aa 0x1bd40b583f513ba 0x125c23a86990df2)))) (q (q (q (w 0xbde01b8389088a 0x1efc2f788e50459 0xda4218422d81e6 0x27dc28586110762) (w 0x1fb416a82db060e 0x8b4118823500be 0x8b60798213092e 0x21fa0dec3750379)) (q (w 0x4cc533423581e6 0xabc29f86f51406 0x70c05d857b0afe 0xd1e01b87050db6) (w 0x162c1fa89810cb1 0x209c014816b067e 0x11c0ce826f0dc6 0xdec2a68587033e))) (q (q (w 0xe2423a84b50452 0xd1c1b88389045a 0x1bd41294029806e 0xdc401b80bb0df2) (w 0x67636d80370712 0x1ecc13780bb0375 0x3cc3a186ef0ebe 0xaa42cf41bb8712)) (q (w 0x8b641383c504de 0x1ac15882d90355 0x16c2c281350246 0xdd42b086190b82) (w 0x1a5405980b9046a 0xc3442186e30dca 0x1ae0798143045a 0x67401b83710376)))))))) (q (q (q (q (q (q (w 0x4cc15e40298052 0x2ec3f9863b0cb6 0x135c01b838901a6 0xa438286db0e0e) (w 0x14943d8803681a7 0x3cc377832f0aea 0x9bc154881e826b 0x3cc03581210de2)) (q (w 0x34c09a80370712 0x1cb2014c0030052 0x1f7c1b887370ac2 0xaa401b89310ad6) (w 0x1bdc370826f0e6e 0x882014c0030052 0xa40a1806b86ea 0x34e1e280368053))) (q (q (w 0xa437584a303cd 0x7644cf86f88243 0x1dfa0cec6f50e0a 0x17a42a387bf02e2) (w 0x5c6137851709ba 0xb5c0b882a50515 0x3cc12b820f05b2 0x1734000417184de)) (q (w 0xdc1c4830d008e 0x12b4377826f0e86 0x6090819d095e 0x2cc1fc85a90d6d) (w 0x5ac2db805d00b6 0x209c2b082351086 0x1de45588695006e 0x11e0ce80f30552)))) (q (q (q (w 0x188c0d5c137006d 0x59c37141bb8c32 0x1dfc01b822d0176 0x15ec2c1853f0fbe) (w 0x11c0dd8257060a 0x11e0ce80f30286 0xc8c32c80a11659 0xe24421833f0152)) (q (w 0x1de40518037104e 0x28614f82a9071e 0x8b4186899f0dc5 0x402380a1006e) (w 0x484256819d01e6 0x6ac37040018286 0x439b87330e5a 0x12b40b840018052))) (q (q (w 0x1bbc38286b90ea6 0xe3c5308918808f 0x13d4023862d00e2 0x1bbc09a80f304de) (w 0xf2418740478e0a 0x3c407683bd0046 0x249405d8a6d1282 0x201c40d80370712)) (q (w 0x95c182857b0a7e 0xdcc30d40238d32 0x1b6c0ec80230143 0x8e0008121008e) (w 0x2e5420080b3107d 0x14fc2d4803b0efe 0x17402d857b0afa 0xdc16d84111316))))) (q (q (q (q (w 0x1a5405382570cb2 0x3cc02382a91562 0x20fa023c4ad095e 0x16a401d8b950802) (w 0x16c2bd857d0166 0x104411381d300ba 0x186432c825705b6 0x2e4c0798695014e)) (q (w 0x12bc2568047006e 0x484011837301e6 0x2b4452a40238002 0x95c182857b100e) (w 0x188201dc6e10e66 0x1b84154803b06e6 0x401186f70e6e 0x169449e40018052))) (q (q (w 0x29541f3856b0676 0x24c3bc80bb00f6 0x2dbc5b082cb0712 0x5a41ff8143003a) (w 0x21e42fa40238002 0x2b4126828514aa 0x24c13783ff02aa 0x24c05d80a106e6)) (q (w 0x40b283ff0286 0x1c02000c0030046 0x4dc5434023833a 0xa4c5cb832e8053) (w 0x54336831f01be 0x1d0c13780370176 0xd141b687050dde 0x150c35d403b8002)))) (q (q (q (w 0xdc05d815912b6 0x11e1a286f50db6 0x9bc15480df103d 0xb7425386f1063e) (w 0xc4c56686f080b7 0xa1c02d805d878a 0xdc366804907ea 0x4023834506da)) (q (w 0x2ec349403b8076 0xa4c01b80478e8a 0xec37c86e30ef2 0xad414c403b8002) (w 0xdc05d80150cda 0x1d0c13786cd0092 0x16e1a287050dde 0xa1a03dc0bb02b1))) (q (q (w 0x1bac4cc86f1056a 0xf141ef85bb00f6 0x7da050c3f5006e 0x1b3402440a7895e) (w 0x2861a280a101e3 0x2e3c34987f50cc5 0x1b3402480370176 0x1be4371877904de)) (q (w 0xd1401d805b0142 0x3c201dc0030002 0x401d834505f2 0x139c1bd8a628077) (w 0xa64024405b90a6 0x165c1a2836f0d9a 0xec000814316c6 0x50c1c182208143)))))) (q (q (q (q (w 0x105c1a280f081e7 0x2840a180f901e3 0x1be201dc0010076 0x97a050c70507be) (w 0x3e60838b1f0722 0x80407c80db0b89 0x486377800b019e 0x6c091895905f9)) (q (w 0x83c2bd80ef100e 0x10ea00dc26f0606 0xdd431640ef8b82 0x3ba0b2c24f026b) (w 0x14fc2a385b701ba 0x147c28b8259031a 0x1ae43a984b502ca 0xa84152876d0176))) (q (q (w 0x3ac00d40ef8dde 0x1ae415280ef041e 0x1a4c3b682dd0dde 0x5433681210eda) (w 0x2a0c13780370176 0x1d0c3af86ef0962 0x56000803b0e0a 0x28427882d51161)) (q (w 0x15fc2dd85fb0b66 0xdc05d807b047a 0x1bd400580cf0402 0x29b41d780dc8037) (w 0x15b43ef8305006e 0x1e3c2fd85f90b0a 0x1c1c26b831509e2 0x1b6c0ec8a830036)))) (q (q (q (w 0x1a6437c86ff0dea 0x54000803b0df6 0x3e406d86968037 0xb6c4c886590402) (w 0x192050c00b05aa 0xb0c05c803f0672 0x151c29387c11702 0x3842b085c10b0a)) (q (w 0x1a5c03980f90cb2 0xaa434a86e50016 0x12c454180a11546 0x2c3bc82a90dd2) (w 0xec00a801b006e 0x2ec14a403f8002 0x19639e86e9078a 0x1ce2c187df0ac1))) (w 0x28601b80a10602 0x33e03d85bb0ac1 0x28601b83c50142 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14631256095),(1,114),(4,98967590600839),(5,1794187),(6,98967791960232),(7,131956093378672),(8,129202414952481),(9,842267698989522990),(10,72846045610861938761531423),(11,123155503128600),(12,770202957992124550),(13,72846045610859186157256735),(14,1008908581716049953),(16,1135039057962623004),(17,1080987068353953824),(20,70730425133798511757156384),(22,1058442130438217866),(23,86),(24,139103321710745),(25,5131994376842582774602864230408225),(27,1523798),(28,554634920996343333100349292573),(29,15772106783),(30,6369444173129812637842476311650351),(31,626470505924013278285047005215),(32,11745353782),(33,1414163272303001611),(34,15100780697),(35,41875225411731294435952312903604109343),(36,1058466873409618054),(37,102816082641016),(38,846816878936697266070224044054),(39,777520042879144340190229053466),(40,1080947480969535511),(41,36574249064727902658232346),(42,8892344040315849678878),(43,12802558334100885135386),(45,626470506330012842424777547872),(46,623958354049063037782119120928),(50,4746638480966340001475690557276191),(51,1085487920276807834),(52,103371422700264104410153015),(53,132501754617887),(54,1139543210299138205),(55,1139534415481421978),(56,139103321661585),(57,1445722007349682208),(58,67706708789842172411789344),(60,284753715308082447079826571286),(61,127243907144467899847467039),(62,2028471242300489109506482273075206),(63,1058448728715903022),(67,131952066846832),(68,34758794281953104350126102),(69,1053944578527281198),(70,9298240006267967348906),(71,1080950779504500769),(72,123705729687699),(73,442401),(75,104577839343832351218745375),(77,8855450546118566215735),(78,11437526309087280939033),(79,1080987616231161889),(80,23112682198632012161528837212327266961773495058463),(81,1777718),(82,66498779238556251163148428),(83,131944549711903),(86,86871620321313),(88,1058466322378612893),(91,131956496031856),(98,6368961373795883984928796530057262),(99,132506923163821),(100,15235367079),(101,1135030262003892257),(102,11409866798),(103,299616249703440662013669539871),(104,104576695600647841765367834),(105,102262702350425),(106,139104395567159),(109,11745443975),(116,981870488727281691),(120,129207717552285),(121,132506250911775),(122,14942272559708702466054),(123,12765628834200420605963),(124,1139543211574010003),(125,594277109778700493727029714976),(127,128649974784033),(133,138554572242991),(134,128658431328422),(138,9297947230505981272188),(142,66499000662538279307149450),(143,65893947393870761792094364),(145,1823976541990764550),(146,1008926171352244253),(147,37783396492987537794793501),(148,1824012830304206920),(149,3579082731498116481050),(150,1139540460647653546),(151,1654951),(152,37782326473739374294351901),(153,132506251927705),(154,16174219280),(155,4464621025927757226016),(156,1441280530732941344),(157,1080987066475348001),(159,4464634540573118095392),(160,34760196392146285420027926),(162,1769933346462318598),(163,15772016775),(164,87421711728779),(165,1441182120482643985),(171,37783396492985339040170016),(172,127243907144467899847467030),(174,132502560841774),(175,1008893188151312417),(176,34758794277436860137676822),(177,1053965468711075873),(181,2332739577028116335812482997436448),(182,1139532212229767201),(183,33853944816845430664527916),(185,716158662817661048),(186,96723400720670894487691296),(187,143617366974359995321851920390),(188,1008926169338945623),(200,299616249703454172813558284317),(203,80273610948643),(205,104580348240637964166250555),(207,23757406307),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(214,92918531571846),(215,95117554827398),(216,99515601338502),(217,1135039612953428137),(219,36573843362474465589395478),(222,1085496164733935631),(223,1917155),(225,96723400707168341942788128),(226,16174669993),(230,138553498501209),(231,1950154857059385376),(232,16108044408),(233,2213861508018545573910),(234,11807051246234088898592),(236,12482723897),(237,123709756268701),(238,15637799081),(239,129203287367713),(241,842258351462817825),(242,4482947376886669760739649415938182),(245,128104917188654),(246,93702597957880921314410536),(247,102815948431406),(248,87971601784979),(249,129205167038621),(250,1053921485226065969),(252,72543850833281343355224119),(253,8701708382995936811489385479610390),(254,76473450479738993033724076),(255,1053937981860438154),(256,1053944578930204810),(257,1058448727440834699),(258,8539203962907924415043914336632886),(259,3691241495),(260,1139543212648005808),(261,11585046203638290464813),(262,15099936815),(264,10604445719),(265,1425454),(267,37783396492984790827851801),(268,1008908581581832225),(269,106394770294026689950515216),(270,123155772538913),(271,132502896591017),(273,132503030603822),(274,132503030833198),(277,284755831075917288663650066470),(285,284753715345052498620337020950),(287,123705662570529),(288,1053962173263954058),(289,309521584070576445756839034909),(291,14315123789751940145186),(292,26297162157928485549760538),(296,8265123215508995792923),(298,226505905635360),(301,15704457329),(302,2535600816705977789725482202652727),(303,1974484),(305,626464155263030187087402295328),(307,1080992563228393606),(308,4868238865723254535751849076211744),(309,103367400765086945107173401),(312,1135030266030391389),(313,67705675483925524502544414),(314,1080992564033282071),(316,12081062034),(317,131951127036000),(319,76170591758937146599866416),(320,14020966716625668972576),(321,87421711753355),(322,139103321718937),(324,1843412),(326,139102986379445),(327,123154966970401),(328,6457112614907715666058),(329,139104396075227),(330,4746368605503639801154062942396438),(331,4746383463504526401794694638403639),(332,121510733349021),(334,37783396492990288788652064),(337,123617129618052973334986786),(341,720663362091032622),(342,36573585103536239560409119),(343,127247485812818199500480534),(345,139103053611165),(346,15772377289),(348,2535585958705607738470556433137696),(349,8633913962000344662043),(352,1058470170803527726),(367,14698496154),(368,247724369865023502),(369,98968060395688),(370,128657491804331),(375,626470506329994801637519245342),(376,1139531116342493384),(378,792358098593123086339224305696),(379,344405803084291094959473958749178494926880),(380,15101305051),(387,9335137998012463562909),(388,1080984316354281584),(389,8855148777453929103390),(392,138554573144188),(393,309521584070576447957808676896),(395,554644893527424408027668922397),(396,37222116261340327874500438414266073222),(397,98967590625448),(400,129207314743450),(403,179225227747334),(406,27808651527870649867649046),(408,1139539913442271385),(411,7969898751338826875028),(414,1103505618529640608),(415,29319808829438023770046493),(416,36574249060222102464077850),(417,36225235799600312400859211196002467869),(422,1085466478256726191),(425,15772377242),(426,129205167022126),(427,9298240006262598221958),(428,139104060244156),(431,9335151511563211866284),(437,1058470171944370350),(443,123155906756641),(444,129207314882764),(445,1139543212647899305),(447,8357293687853022903863286398681144),(450,131956428505135),(453,9298167939323516395550),(455,1245241),(483,106394770266968805148909600),(487,139100771688618),(490,1080994218401956027),(505,120410080493714),(511,704545),(519,29319845736440270149992480),(521,15101288653),(525,106390084357094681826557981),(530,129207314825370),(543,5131994359914411246737366922297366),(547,36574286124867380379582496),(551,277331515939561726010775109666),(557,86869539233822),(569,131957033337000),(571,120407194804371),(583,1008908581313396769),(589,10603667486),(593,16107044921),(594,11806479223651947700256),(595,138550948626493),(596,981863889644167215),(601,4612172457768638611488),(605,711652309981650974),(608,16175145135),(616,13651113095329869389874),(621,15385102504420222361626),(623,5866762749257175728218),(626,9335133493863080427692),(648,11843201539279130345503),(650,85771571437601),(655,15089887040847405711394),(656,3449143),(657,123155772473377),(659,3547451),(661,102816485187731),(662,8264938578374533824545),(667,13872496536165609562167),(670,8892118861434395500689),(671,3383583),(680,3187043),(687,1135039063265132763),(688,1585333595798167584),(690,13651153631026661179442),(692,16926990828139693249576974),(694,3547447),(695,3383611),(696,3416379),(699,14020088512500852293692),(704,10604478497),(706,3547457),(714,711649014735487006),(715,123155906691105),(719,554644893711891847116704972826),(721,284755528881373903497283764246),(722,3514711),(724,3383643),(727,3514715),(729,1441218405239021600),(735,1080944184179867760),(738,80273610948728),(745,13652184952592550150194),(747,1053922586415644778),(749,1441184320109936669),(750,16108044462),(751,8633918497494601515146),(752,916113412467674390415538610231),(758,15772377223),(766,1950089428668399638),(767,29319808829440772280672285),(769,3416445),(770,8855148803294063091727),(773,131953878057007),(778,1139544862251368668),(786,129207314342035),(799,12987070831177367224352),(810,436943330768375441550184362326044099100704),(825,15089999657227509891106),(826,4464634540575601393696),(840,108862389870731),(841,37783174879837282938126358),(843,80273610948662),(845,6862904954082770862138),(849,981864992377716826),(851,1008886590141939808),(855,3911155618682440335366),(863,1135006073687965820),(870,1654919),(872,124255954870343),(875,6973711486325084610614),(890,123157785288762),(956,15033172025),(961,3449209),(967,36574286124867380446691360),(969,4464634536726706454560),(974,2892091),(975,4464634531776756580384),(981,8855419025868775497821),(983,12765709898993713274909),(987,10738720915),(989,87971601784967),(994,131957100331066),(997,1396182408629731366),(998,1441220604195176496),(1003,1134993977985441822),(1004,1139513522008596634),(1005,80273610948694),(1007,3514721),(1008,176478126538784),(1009,176478126571552),(1010,1080947480969617441),(1017,4612208486017445126173),(1019,436899745349632029),(1020,1134987379708313724),(1027,3383607),(1030,2629943),(1031,1445686270402805782),(1037,3383639),(1040,86871821705350),(1043,15033114678),(1045,102815075917963),(1048,720663361889706131),(1053,10469449756),(1054,50478224155869445255217178),(1056,3416411),(1059,12765664863547799822362),(1062,131957100101662),(1063,138548934582331),(1065,1139543212648267957),(1066,8265123215508995563547),(1069,128657893621807),(1070,128657894260832),(1071,1135030266030686301),(1074,1441182670238515217),(1076,3383667),(1077,3039553),(1079,833263249520951440),(1080,4612208495361817772064),(1081,4612208486565724749856),(1082,37783211917442817523449885),(1088,1134993975368638494),(1092,128649974456375),(1095,10201014327),(1102,15772377286),(1104,1139543212648317098),(1107,103674724075314193145200672),(1108,1139544862318485724),(1117,12685009069),(1120,11585073225236054728730),(1121,16443400338),(1125,16106569775),(1130,131951059410991),(1131,1396207697464320022),(1132,91819892490375),(1137,129204361584779),(1141,123705729695889),(1144,139104060408020),(1146,1053944579131490459),(1154,3579064714900315308054),(1161,11806461172968749006865),(1165,16108044342),(1170,10551929453568162258970),(1176,11437373169657520209951),(1188,131957100085276),(1191,15703916591),(1194,113652309244507547402698829),(1201,102815746965650),(1206,1860102650487038022),(1207,87421711761553),(1208,1585335794821455904),(1211,1441220604195176480),(1213,139103993028781),(1214,103366643843242),(1219,96217066455174),(1225,111829918476942290041921591),(1229,11437499272096421175334),(1230,1139543212648300761),(1233,10551929453568162258958),(1235,102816485294234),(1236,11812519982),(1237,29319808829438021958082586),(1240,10201784459),(1252,810742502202261534),(1257,102815008759955),(1258,8264857502583775559738),(1262,8265123232005697019962),(1263,1139543212647907497),(1265,986391685037899935),(1267,1135026963334570077),(1268,131957100593242),(1272,11812593799),(1275,1139544862318485692),(1276,128653464035358),(1280,131951998918686),(1283,16108036264),(1285,15033630809),(1286,87421443252359),(1302,87971601817739),(1305,98967590600824),(1311,124806650757288),(1313,1135039055613829232),(1319,103367622207080622914215958),(1322,11437499272096421175318),(1323,1139513522210095258),(1327,981871590654828571),(1337,777516413555760094553181634604),(1338,131956428595296),(1339,1562782060006227994),(1340,76473450479738993235148974),(1341,11812552750),(1342,11409891374),(1343,581900130816564151434351984796),(1344,235851754471456),(1345,1425515),(1346,102815948292142),(1351,87421711753363),(1355,720663362091032723),(1360,129207382007955),(1361,1053944579131261063),(1363,85772108693537),(1371,10670530583),(1373,1441231049622675488),(1377,309521584070576447957808668704),(1379,1441255794271445024),(1380,9298140877039728304144),(1382,36573585126071830688751648),(1385,26296202859678810354483231),(1389,8264983604474263158880),(1394,111829881506892948957519927),(1395,9298244509318241558704),(1398,1134992876058189917),(1405,1053922586415644719),(1407,102264782659642),(1410,1053925883809448025),(1416,131956428636249),(1423,1139531116342124698),(1424,6899793937529641377825),(1427,614471),(1428,1558296054712647751),(1433,123155504037921),(1434,10671570977),(1436,132506184826913),(1437,132501755142177),(1441,11585253399457786454071),(1442,86871888756769),(1443,1080947483117223969),(1446,1013430876934234265),(1447,8855279415932480438384),(1457,123155906789409),(1458,16108044335),(1459,175932061384736),(1460,842269349062525062),(1462,1080987066341130273),(1465,6530395120965555265558),(1467,1139543212648104124),(1476,309521584070549423609117614102),(1480,284752505349182113926925770781),(1482,12765664862997775466522),(1485,1139534415279677597),(1486,96722330548270654896406560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522839 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2c7c2bd88c302e9 0x37c403842101f2 0x2e442cf89310cc6 0x3760a186e304de) (w 0x19406e80a11505 0x400d8037007e 0x81201fc03b002a 0x241433a85bb0656)) (q (w 0xf1426b84b50ac2 0xd413081b28143 0x36406b818b06da 0x1a5c04a80a10152) (w 0xb7402e80a30016 0xf1437882430cb2 0xaa43748a831546 0x2c14f838f0ef2))) (q (q (w 0x54000801b006e 0x1bc201ac03f0076 0x2861e28157019e 0xd405080470dc5) (w 0x5400d8037007e 0x1942568308802b 0xdc55181d10552 0x5448d87c50bba)) (q (w 0x56000800b0076 0x29d400a81431671 0x50c00a816302d2 0x246a00ac0030076) (w 0xcf430a401b8076 0x5201ac41506e2 0xec3e2803f86e2 0x15ec0fa8138808f)))) (q (q (q (w 0x252440384ad031e 0x2a8c5c88a5503f2 0x2ec0e885dd0552 0xfc01b80471236) (w 0xec000800b006a 0x6a032c003002a 0xaa412d401b807e 0x1a4c18840a18946)) (q (w 0x6c05d80470142 0xec032803f006e 0x15ec1bf401b8006 0x201c26b82dd0c06) (w 0x1f1452a83110ace 0x50c050809f04b6 0x3cc04983ff0176 0x5400d8155006a))) (q (q (w 0x8fa000c0010076 0x40014015808a 0x6e1b682b28003 0xd6403856f009d) (w 0x22840fe82150411 0x135c39b403f94f2 0x4c2023c4cf0e72 0x20c19b404f8806)) (q (w 0xccc1b7842502be 0x18940aa8299020e 0x2a0c07f885c80cb 0x28e07f873c8107) (w 0x33e05e86af15c9 0x53c3db829111e9 0x3761e282b881af 0x3860a788e30059))))) (q (q (q (q (w 0x1714351819701b9 0x9bc572804681d7 0x1984329816a808f 0x3ce55185be81df) (w 0x3fe327826b0e71 0xbe41a2800b0239 0x4760e48212820f 0x992090c22903fd)) (q (w 0x71c10941318452 0x50e11c82128273 0x84a0afc22910dd 0x130410941639176) (w 0x59e4c3821282cb 0xdaa0b4c1dd0425 0x8a401f41718452 0x5d611485de807f))) (q (q (w 0x84a0c5c9f10425 0x29fc109400d801a 0x1060208212831b 0x84a0c7c21f0425) (w 0xd3410940db81b6 0x6760e28212832f 0x84a063c0c70425 0x14f41094147828e)) (q (w 0x12e02582128357 0x84a0d9cb690425 0x73c10941bb91ea 0x45608a8212838b) (w 0x84a0e3c52d0425 0xcc109402d805a 0x7261bd82128067 0x20a0e7c22905e9)))) (q (q (q (w 0x8a418340838452 0x6f611481bc83bb 0x84a06bc0d70425 0x2a8c10940f381e6) (w 0x386070821283cf 0x84a01ac0350425 0x22044c9405b80b6 0x7de2fd84f083eb)) (q (w 0x7e62228ae50005 0x4560a7811501ad 0x7044f4832500f1 0x9741ff40798152) (w 0xb7433f838b10e6 0x5fc15541fd8d1e 0x295455b803483ff 0xbc4192896c806b))) (q (q (w 0x158415a889d0b6e 0x59a102c3c5068a 0x6ac3dd8515152e 0x5e0aa817b002e) (w 0x213c0448ab700a5 0x176a0bdc2a90cde 0x83e154866f00e6 0x148a109c10306a5)) (q (w 0x1eec0d586a7152e 0x112c267421582aa 0x2d0c0a9421f88a2 0x1a4c2bd80a90ade) (w 0x25ba110c2dd12ee 0x5f43dd861b0d36 0x55437c848f0432 0x5600a858082fb)))))) (q (q (q (q (q (w 0x206c2d48b290779 0x15bc10542198b6e 0x2bc2fe416f82de 0x3fc32785a7054e) (w 0x6ae0c281aa8417 0xc02113c2d513ed 0xf1418542298a22 0xd4a116c68d0d02)) (q (w 0xbc11681670222 0x44600583450d9a 0x52207dc0fb0e6d 0x7ec02641499362) (w 0x2a452a856b0b4a 0x59c0c080fd02a6 0xe3c5058149005a 0x1360a3802f03fe))) (q (q (w 0x1d207dc0fb0e59 0xbc07d838901a6 0xcfc09b866c80eb 0x3ec1c4807504d2) (w 0x9441a04075805e 0x1d603a87430cc6 0x444017822d009a 0x10fa011c03b0046)) (q (w 0x10ac02284bb0422 0x1292026c68d005e 0x13434781f510d6 0xbc078867f0712) (w 0xd04328404d8d1a 0x19e4026810714be 0x8c01d868d08b6 0x60c516802c809b)))) (q (q (q (w 0x51c17c8048805b 0x15fc5b340f1868a 0x2bc30d82af04ae 0x38457f863b0312) (w 0x3c4380802f0062 0x1c1a07dc023009a 0x196c07880fb0686 0x1c140268023005a)) (q (w 0x1984057816081f7 0x37c1a040fd8c82 0x2a405781530c62 0x18c42d28a4e820f) (w 0x41c52a80890ad6 0x8840bd803101fa 0x224057864c81fb 0x3f43b6866d0062))) (q (q (w 0x1db2016c02d0442 0x7fc018883b009e 0x223c15487370712 0x3ec13780f1005a) (w 0x8e0178023009a 0xca016c0651541 0xce04a836f0566 0x15c42e380f50589)) (q (w 0x266c1158567033e 0x26a453d81c103d2 0xffc13780bd0066 0x1a3444081fc8067) (w 0xb433f823b0066 0x2d8c34083c50022 0xffc23a859706ee 0x19e4346845b0046))))) (q (q (q (q (w 0x8c00a803b0ce2 0xce1988b9a805b 0xcc4038816d1699 0x554070802c809b) (w 0x1cc01740238046 0x55c347802d8386 0x19e4346845b01a6 0x1cc0e1404f8076)) (q (w 0xbc1e281570d1e 0x2cec340868d08b6 0x72417740658d02 0x5ba038c0d50856) (w 0x15ec1cf83d306a2 0xb740ab887110e6 0x1c43478881094a 0x12d423a81330c66))) (q (q (w 0x29ca038c26f0d1a 0x155c2ad81ed0352 0x1f2c00f80738246 0x39c07288070ade) (w 0x176c04480530af6 0x11d4038865105b6 0x1c613786710d1a 0x2d12056c3830159)) (q (w 0x156056813300aa 0x116c33c806500e2 0x196011803b0d1a 0x1c1437c86f50f25) (w 0x1c1c038c4d703b2 0x8c37c8705005a 0xb400d805a815b 0x1eec54b87f88037)))) (q (q (q (w 0x82a02dc17f0506 0xf140ab805b0426 0x55a02dc2a904de 0x1d1425280e18caa) (w 0x9bc00d802f00b6 0x2d4039401b8552 0xb6c0448043017a 0x1a9433188070ade)) (q (w 0x70c016857b005e 0xb6154826f08ea 0x66400f807700e5 0x15bc4cd8a550086) (w 0x16cc029857b100e 0xaa400d802d094e 0x2b4137802308ea 0xdb4036401b80ca))) (q (q (w 0x3540e48a33003f 0x14e110876c805b 0x1eec0b988310b89 0x14c447817f0506) (w 0x15c423402d805a 0xfd4149873701d2 0x724519872910a6 0x14e33682db01aa)) (q (w 0x1fdc21d879d0189 0x14c3b68aed0442 0x1d4c3a1802d0cda 0x8c23a80ad0036) (w 0x62c00c401b80ca 0x2ccc111815d029e 0x5545168017042a 0x148c0d5821c802f))))))) (q (q (q (q (q (q (w 0x194011801b002e 0x182c00bc02306e2 0x14dc0e086d08033 0x1e0c3e583b703f2) (w 0x15fc403881b10d2 0x8bc115401b8af6 0xb5c1238551033e 0xe2400d85b3060a)) (q (w 0x6e154826f08ea 0x1d9c00d82050e65 0x1cfc0178b1102ae 0xaa425786b10e96) (w 0x1d92011c019002e 0x5c011802d895e 0x229c52787328047 0xefc0ed864900a2))) (q (q (w 0x14e2158b9b0066 0x19a4044803100a1 0x14e25782a900a6 0x14c3b380e103a9) (w 0x280415484af005e 0x64137803b002e 0x8e00b802d0046 0xe12019c0330099)) (q (w 0xec00b8a0103be 0xdcc5a3404d8046 0xd141f940338066 0x1f3202bc10300a7) (w 0x16142b68527007a 0x11140b8403d85ba 0x1344267873300b7 0x1d9c521803d0bd2)))) (q (q (q (w 0x6413784af0066 0x5c50082a9009a 0xb401183ff0076 0x40c0334019802e) (w 0xbdc37b4023868a 0x1c1a016c03f0526 0x1be437a802d053a 0xafa016c70503b2)) (q (w 0x133c11984d5044e 0x201c2b788690f96 0xce13781c30af6 0x16142d781cf0335) (w 0xe2457285e90bce 0xcc149802f0e6e 0x64016803f088a 0x13c3404033802e))) (q (q (w 0x8c39c404d8076 0x1d5c0e6820f0036 0x6e01787450d7a 0xf41da85e90ac9) (w 0xbc00d81570d26 0x5c026826f0552 0x17b426f83208037 0x8e1ee800b06da)) (q (w 0x17a42b78043019d 0x1a4c01e857b016a 0x13e16e826f12ee 0x147c12384930965) (w 0x171c2e485510252 0x11c54085e680cb 0xa941508065033e 0x5ac1e083c3009e))))) (q (q (q (q (w 0xbc011873704e2 0x1ae43a987430eda 0xb4019804d0036 0xdc400b801908ea) (w 0x77c37c401b8032 0x7741284023803a 0x8cc17f82c505aa 0x1cb4137822b045e)) (q (w 0x161429387790526 0xa4c39681f90bd2 0xfc2228b3903be 0x6c01183ff002e) (w 0x16c396402d8032 0xf42f485e1099e 0x2ce40ef874509ae 0xb413783ff0552))) (q (q (w 0x6c00b80190046 0x1a340ef8742802f 0xdc400d803b002e 0x7200bc0030032) (w 0x12bc09d401982fa 0x760ff81488037 0x21c079800b00ea 0x21340e887c50052)) (q (w 0x8e00b802f0002 0x8ec4a481db13d1 0x191c58280af02c2 0x2522016c02f0552) (w 0x14407981610292 0xb4256809b0c92 0x213401780230062 0x5c3e2800103a2)))) (q (q (q (w 0xb6000884c8047 0x6ec00580790d21 0xb40a780d702a2 0x5541ff87c504de) (w 0xb2011c0170046 0x284110402d802e 0x1f140118311005a 0x7fc047402d802e)) (q (w 0x12b439f8b6d0fca 0xee00a80338146 0x54406f883d0375 0xb74137803b029e) (w 0xb40aa83110f8a 0xe4a011c0170046 0x2c7c09e83a9012a 0x2d94011402d8842))) (q (q (w 0x235c0dd4023802e 0x8c001403b8152 0xf625680a28047 0x5c0a8803b029d) (w 0x79c0b3403b82aa 0x103a023c00b08ee 0x27741c48191164e 0x196c01780470dee)) (q (w 0x6437c801703fe 0x7045b98a7a809b 0x13e00b808b0402 0x10e400e800b13b9) (w 0x2bc0ac85bb009e 0x1bd4026863b005e 0x8c06a86f90032 0xdc400086790e0a)))))) (q (q (q (q (q (w 0xfd4131404d8046 0x3e432882db159a 0x8c00581e70b2a 0x5c01780d30936) (w 0x16e02680010d1a 0x3540ce801f1391 0xc5c32880010046 0xdd42cb805b0cfe)) (q (w 0x8c0008681005e 0x201c01a401f809a 0x2e7201ac2a904de 0x29ec100801d0ac2) (w 0x15ec2db8305048a 0x8c06a8035005e 0x7c02682a9002e 0xb6c53b884680b7))) (q (q (w 0x19b4092873701d2 0x19b2023c1ff008e 0x2bc044804f003a 0xbc023838f0c9a) (w 0x5c01180d500b6 0x7600f804d04de 0x30c14181ab0a45 0x2140dd80250342)) (q (w 0x740aa8151029e 0x760118017003e 0x7400fc3710045 0x5c4fc401d8006) (w 0xb2012c01d0002 0xb54398817f0206 0x2bc566816b0c8e 0x1ab414a8297005e)))) (q (q (q (w 0xb63af88890006 0x1f7c21c82970005 0xb433385db0b06 0x1bfc444875f01a6) (w 0x7400b84b110b6 0x7400b8083004a 0xa3a00ec02306e2 0xec154888f0356)) (q (w 0x1c438240258046 0x1582016c01d0e0e 0x1a3c01a802f0b6e 0x1f201ac7450eda) (w 0x159443883510792 0xaec26b857702ae 0xafc021821f0332 0x21a4301899b1182))) (q (q (w 0x15f405e88070ade 0x5c4bb86930af6 0xee16e826f0002 0x126c1548047111d) (w 0x7401a802f0076 0xb41378001002e 0x22240698156806b 0x12c442d87610ebe)) (q (w 0x7400b802d006a 0x7408a80ca805b 0x7600b808302aa 0x53c2b380df09b5) (w 0x7416e8b39004a 0xb40aa80830032 0x7c0018023002e 0x433b8041002f))))) (q (q (q (q (w 0xdc43404001802e 0x7604c80d88033 0x7e0aa8285047d 0x5c37584af0001) (w 0x1bc41fa8ac28047 0x17b41a282930092 0x5c37780d30db6 0x13344358aba804b)) (q (w 0x111426a837505aa 0x196401f88a903ba 0xe241fe86f107ea 0x9437082b902d6) (w 0x1a5423a8001006e 0xc00b86ef01a6 0x8e01180170dc6 0x5c37484b10001))) (q (q (w 0x83400040238046 0x5c04980170046 0x200bc2b70003 0xbb4000402384ee) (w 0xb61758000804b 0x201ac3550001 0x46400040378236 0xfe08b80008077)) (q (w 0x2020c1130001 0x40400040438212 0x1360878000808f 0x2027c1050001) (w 0xb44000405b859a 0x19e167800080cb 0x2036c2f30001 0x7bc000407185a6)))) (q (q (q (w 0x1d6163800080e7 0x203bc2c90001 0x278c00040798dae 0x21600b89d480fb) (w 0x2044c9d30001 0x2a14000408b92f6 0x24e08f8000811f 0x204aca570001)) (q (w 0x2b6c00040998a56 0x28659080008137 0x2051cb4f0001 0x25f400040ad82ea) (w 0x2f60c68000816b 0x203fc07f0001 0x2c400040c3825a 0x31610180008163))) (q (q (w 0x2065c3d50001 0xb0400040cf92c6 0x35e1e7800081a7 0x200bc01702ed) (w 0x12c00040d9934e 0x3860f180008097 0x2072c1b30001 0x20ac00040138026)) (q (w 0x3a60f9800081cf 0x32000c7d90001 0x364047800d94fa 0x1bc420d8658811f) (w 0x9400640f18dde 0x10c02781b081e7 0x5c23d84d281eb 0x2e414080f707c2)))))))) (q (q (q (q (q (q (q (w 0x16a443486030166 0x16dc2dc82190b0a 0x21200bc3890b82 0xe4447840b381c2) (w 0x742037c41500de 0x1fc017891b0052 0xf603f800f007a 0x25241fd80010621)) (q (w 0x1cfc58885ff0b46 0x74413a89e90052 0x1fc017822d1236 0xce03f803d0066) (w 0x135c43884b7027d 0x246c0e883110552 0x104c16a80cb00de 0xf605b807f00ce))) (q (q (w 0x252416a80e303a5 0x191a000c00100ce 0x1fcc5c48021008a 0xe24000831109ae) (w 0x9d44f484ad0552 0xf448d81d1109a 0xcc05b807f005e 0x11ca000c033002a)) (q (w 0xca4233833502d2 0x40728033823a 0x1c4001807f037e 0x6d4503810c8003) (w 0x39413c811d0652 0x1d4272403d806a 0x401e8023006a 0x7140fb406f80e6)))) (q (q (q (w 0xa415484d71622 0xbc48d81d10622 0x17242e94075806a 0x8a40e286730bd2) (w 0xaa426b86ad0e8e 0x7444268311095a 0x1bc03a80b71236 0x8c18d81cb0272)) (q (w 0x1cc136803d005e 0x26a2037c0350002 0xc6c09c8015038e 0x1bc039803d0046) (w 0x604780030002 0xf606b80d905c5 0x474194816508cd 0x1d607886e280df))) (q (q (w 0xd4573845d1351 0x1bc401c8658811f 0xd8423340398dde 0x23c0a182df098e) (w 0x23e0008035037e 0x174154885503a5 0x92202ec0bb10be 0x1cdc336838901c6)) (q (w 0x9cc172832500ba 0xc6c04c885f0072 0xbc16a8073033a 0x19c0478371006a) (w 0xc6c04a806f01ca 0x401a81bf033a 0x5e413f406780e6 0x3940118066811f))))) (q (q (q (q (w 0x40ce831b00de 0x8e01a81bf00e6 0x401183711671 0xf601e80708047) (w 0x1fc06c80c705c5 0x19e0118001031e 0x176017805d0071 0x1a3c44088750ca1)) (q (w 0x1c203fc49b0cfe 0x7ac57340718046 0xf403280d9032e 0xfec00b403d831e) (w 0xbc41386e30c7e 0xf403840178d2a 0xc03380230002 0x1ec0148b108003))) (q (q (w 0xbc48d89250a86 0xd7c27082888047 0x37c011c84d0046 0x401a807700e6) (w 0x27a442080d08053 0x246c49285410622 0xa401ec021109a 0xcc072804f0076)) (q (w 0xd40df802f03a2 0xf2014c00101be 0xec027802909ca 0x37c017803301ca) (w 0x6fc000807700e6 0x7c5b14029806a 0x840ad884c803f 0xcc072804f003e)))) (q (q (q (w 0x40148035037e 0xec03780e4803f 0x7c01a81bf0002 0xf8c1fa828c8043) (w 0x282c0bc83190712 0x15042a182af1082 0x26aa014c9250176 0x196441386e30712)) (q (w 0xa601780290dc2 0x1a041c483c51355 0xa4346867f0ca2 0xc6c1ba80df06e2) (w 0xbc4108073033a 0x394040804f0042 0x7c01a81bf00de 0x211c0bc40298002))) (q (q (w 0x15042a182af1082 0x1b82019c9250176 0xcc37486f1002e 0x9ca00bc02f10be) (w 0xdc442f80170fae 0x394017804f0052 0x6fc00080df00de 0x5e010801f006a)) (q (w 0x13c111818b01c9 0x5c1b88b630b2e 0x5e0018001003e 0xec01b81a701a5) (w 0x1b405a401f868a 0x13c02181b106ae 0x24c06480cc8043 0x35c0794029817a)))))) (q (q (q (q (q (w 0x7c01080290067 0xd600b800101b6 0xd404684610199 0x36c00f80210052) (w 0x99a00fc0170002 0xec01b802181b6 0xa600f80170002 0x8602780430041)) (q (w 0xce01780330079 0x12c06b802309c9 0x7c01480210066 0xf400080df002e) (w 0x406f802f0042 0x7e014801f002e 0xb541b8805d00fd 0x125c0618a3e8043))) (q (q (w 0x217c42340239142 0x6bc0064029811e 0x36c01d80370362 0x3426280c28067) (w 0x29ea01ac0d714f6 0x4bc0664037802e 0x3407a80210126 0xcc01a8037044a)) (q (w 0x7c00080db0096 0x5404d400d802e 0x406d85810142 0x6001800d002e) (w 0x1cc006c0130005 0x58c03240158002 0xc00080150026 0x1cc06d81ae8027)))) (q (q (q (w 0x34000804d0082 0x86a000c0010026 0xa6a006c37106ea 0x2ac15382e1045e) (w 0x40de8b648027 0x22241038568802b 0x400ac0150962 0x44a7800113f2)) (q (w 0x19f42b08018802f 0x1a340e185830fbe 0x660008a01002e 0x277c10480251465) (w 0x640538000803f 0xcb41b881248043 0x73c1c4866d01c6 0x14fc2bd81c30e6e))) (q (q (w 0x2d9a012c0bb1346 0x8dc118829b101a 0x203c0e14033911e 0x17c11b81350552) (w 0x2ec0108293004a 0x5c0008019005e 0x8625780008033 0x5ac1fa80790a15)) (q (w 0xbc34a86e3104e 0x125c14986e106e2 0x5c23a80210dd6 0x42c00040178032) (w 0x3c36681a68033 0x3e1a2800b0abe 0x19a44b880450e7d 0x3c39983890f5e))))) (q (q (q (q (w 0x14842db80130c92 0x15042a1853f1082 0x4257802f1346 0x4e0008b650032) (w 0xc9c1de881b04a9 0x16441fd816b0786 0x3b41b981450e7e 0x1ac4000806300c2)) (q (w 0x8639983890176 0x8419683fb04f5 0x2ec00787330712 0x11d42578605005e) (w 0x5c00980190002 0x1db2007c00116ca 0x792009c1cd02b2 0x2084024819306f2))) (q (q (w 0xca41ba836704be 0xdb4058889d06a6 0x2bb412a4019868a 0x2c42b482a90ef2) (w 0x2ec000837106da 0x8601789a30a7e 0x5e44b887790ad1 0xabc29f85b70026)) (q (w 0xbc4d185430176 0x1db415485688027 0x1141c48096804b 0x15a4154888f0e6e) (w 0x21040108013004a 0xbc05d89a30a82 0x4e00b800f0002 0x41b880190065)))) (q (q (q (w 0x1cb415687368033 0x17c10c800c8043 0x9c41548ad2801b 0x2ec0108389001a) (w 0xbc05d801906e2 0x400982370462 0x400a8017001e 0x345008000801b)) (q (w 0x113c2e88954801f 0x9f417481d70546 0xc4c3c784f909da 0x16ec20486030f06) (w 0xf142b086510b72 0x1a04440868d0162 0x19c41b8836d0cfa 0x3400b868f0d06))) (q (q (w 0x4e00784b508ea 0x19c434080dd0d19 0x19f423a80170d1e 0xdc400680130cfe) (w 0x400689f9001e 0x344658000801b 0x19641738038801f 0x4e378836d0162)) (q (w 0x4c37080dd0ddd 0xbc37886950dc6 0x3c4a7837108ea 0x360008017001a) (w 0x3e006801b0001 0x3400084af013d 0x1b40ee400f801e 0x3c035800c8027))))))) (q (q (q (q (q (w 0x3459c800e802b 0x5c02a800e802f 0x33a006c015001a 0x6e4090400f8346) (w 0x5605680cf04f2 0x20c04380110e7d 0x5043244011895e 0x54c39980a90182)) (q (w 0x3140d1802f00a6 0x5e39f800d019e 0xca41b1833b0255 0x11c05187330f56) (w 0x1cfc00b80df007e 0x4257808716ca 0x340008011001a 0x34062800e8023))) (q (q (w 0x5e0368b76801f 0x2a40608a0b055d 0x6e1ba8ac68033 0xdb4000849706b2) (w 0xca41b382408043 0x78400e825e804b 0x61400f813102be 0x282c1e280bf03e2)) (q (w 0x44006808b0002 0xdd43f08aba803b 0x7e24b850b05aa 0x17044fb85850035) (w 0xfd421884390762 0x4c1b3801d003e 0x32009c0110002 0x282c034401b8112)))) (q (q (q (w 0x70c2bd881b0036 0x267400986e30e86 0x2aea009c011005e 0x61433682e70fc6) (w 0x282c1e281cd03e2 0x1ce200dc9e7005e 0x2aec17386bd02d6 0x3bc2e0858506ea)) (q (w 0xbc4f3801b0872 0x206c07f86f08037 0x21943cf857b09ae 0x761388ac90496) (w 0x1864316809d0c1d 0x15b45b38865045e 0x7421c85c10b0a 0x25bc5478a0b071e))) (q (q (w 0x6e01784b10036 0x2a3c42f81270cc5 0x1d141c482170c86 0x6c371872d0e86) (w 0x4008800d0026 0x4e0078353005e 0x2c3b080d50241 0xb5439884d700fa)) (q (w 0xa5c566816b088e 0x1ab4444875f078a 0xbc009885b0dd2 0x42588011001a) (w 0x4e00c86e08017 0x2a41e385a30b76 0x6da00cc02f0182 0x6439687430712))))) (q (q (q (q (w 0x2401680a507ea 0x282c1c7846908de 0xbc05488d908ce 0x1640a780c1032a) (w 0x9c1ba831d000a 0x3a400b848302a6 0x65400a80cf00ae 0x304013837506c6)) (q (w 0xdb40a9814f04be 0x340058005000e 0x1f6a004c0010022 0x175c45086bf01d6) (w 0x68c0d681b1035e 0xfc0208085034e 0xaa005c00d009a 0x16a40f08b950026))) (q (q (w 0x15ec2bf846113be 0x1dc01088a10046 0xfc06f808b16ee 0xca41b1833b06da) (w 0x4258800b005e 0x4e00680090022 0x5e0148b950951 0x86c21d89130e85)) (q (w 0x16a42c285b700ea 0x4c42f80170b62 0xdd41b1833b005e 0x11c01f80df0652) (w 0x425880090016 0x2c012800d0022 0x12c40048041007e 0x26008800d0002)))) (q (q (q (w 0x148c10e8a0d0165 0x340048b35008e 0x12bc1b880868013 0x3c00680090002) (w 0x15fc58281588017 0x1ba4057814b0ebe 0xbc25886470c4e 0x24475800b0002)) (q (w 0xf2c0db400b801a 0x1ccc3b286490712 0x120c2338469095e 0x2a4013836306e2) (w 0x33c46c815300a6 0x1c004800d0002 0x541c7802f0016 0x2c00380050002))) (q (q (w 0x3c0738afa800b 0x2440c3814d0182 0x240068001000a 0x6c417d805a800b) (w 0x1040d281af0346 0x34002804d008e 0xf2c0288158800f 0x19245b3802f0afe)) (q (w 0x235425787650dd6 0x41b88373154e 0x340048005008e 0x1eec01880068003) (w 0x340048001030e 0x6 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h55 h59 h61 h71 h95 h96 h97 h103 h104 h115 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u115 Z3049 115) 123) 127)
  have u121 := (R u127 (R u123 (R u115 Z3055 115) 123) 127)
  have u107 := (R u127 (R u123 (R u115 Z3061 115) 123) 127)
  have u91 := (R u127 (R u123 (R u115 Z3062 115) 123) 127)
  have good : Claims4 f s2522839 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1074,Z2338,Z3873⟩,⟨(R u65 Z437 65),(R u18 Z1303 18),Z2736,Z3972⟩,⟨Z647,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3222,Z4061⟩,⟨Z805,(R u104 Z2056 104),Z3617,Z805⟩⟩,⟨⟨(R u1 Z103 1),(R u82 Z1119 82),Z2365,Z3908⟩,⟨Z498,(R u32 Z1395 32),Z2794,(R Z3996 u107 107)⟩,⟨Z669,(R u98 Z1742 98),Z3333,(R Z4117 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2132 34),Z3718,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1180 u71 71) u95 95) u119 119),(R u104 Z2479 104),Z3930⟩,⟨Z543,(R (R Z1470 u31 31) u61 61),(R u104 Z2897 104),(R Z4017 u91 91)⟩,⟨Z723,(R Z1875 u39 39),Z3462,(R Z4138 u121 121)⟩,⟨Z917,Z2224,Z3764,Z917⟩⟩,⟨⟨Z314,Z1215,(R u123 (R u115 Z2635 115) 123),Z3951⟩,⟨Z621,(R u32 Z1513 32),Z3010,(R Z4040 u91 91)⟩,⟨(R u32 Z783 32),(R u104 (R u103 Z1985 103) 104),Z3559,Z4161⟩,⟨(R u82 Z1008 82),(R (R Z2297 u47 47) u61 61),Z3833,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1082 18),Z2345,Z3878⟩,⟨(R u65 Z447 65),(R u82 Z1319 82),(R (R Z2750 u119 119) u125 125),Z3977⟩,⟨Z652,(R u34 (R u1 Z1663 1) 34),(R (R Z3226 u125 125) u128 128),(R Z4081 u107 107)⟩,⟨Z812,Z2076,Z3632,Z812⟩⟩,⟨⟨(R u65 Z130 65),Z1129,Z2370,Z3914⟩,⟨Z512,(R u32 Z1401 32),Z2804,Z4002⟩,⟨Z700,(R u115 (R u103 Z1791 103) 115),Z3341,(R (R Z4122 u107 107) u124 124)⟩,⟨(R u18 Z890 18),(R u98 Z2152 98),Z3733,(R u18 Z890 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1187 32),(R (R Z2539 u97 97) u121 121),Z3936⟩,⟨Z588,Z1481,(R (R Z2907 u119 119) u128 128),Z4024⟩,⟨(R (R Z749 u31 31) u47 47),(R u103 Z1894 103),Z3488,Z4144⟩,⟨(R u115 Z962 115),Z2231,Z3774,(R u115 Z962 115)⟩⟩,⟨⟨(R Z378 u40 40),(R Z1233 u96 96),Z2647,Z3957⟩,⟨Z628,Z1520,Z3085,(R Z4045 u91 91)⟩,⟨(R u32 Z787 32),(R u104 (R u103 Z2041 103) 104),Z3575,(R (R Z4165 u121 121) u124 124)⟩,⟨Z1023,Z2307,Z3841,Z1023⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1089 18),Z2356,Z3896⟩,⟨Z455,(R u82 Z1332 82),Z2767,Z3981⟩,⟨Z657,(R u34 Z1714 34),Z3318,Z4093⟩,⟨Z821,Z2097,Z3644,Z821⟩⟩,⟨⟨Z184,(R u55 Z1139 55),Z2377,Z3918⟩,⟨Z524,(R u32 Z1412 32),(R u63 (R u55 Z2821 55) 63),Z4009⟩,⟨Z704,(R u98 Z1827 98),Z3417,Z4128⟩,⟨(R u82 Z903 82),(R u98 Z2160 98),Z3741,(R u82 Z903 82)⟩⟩,⟨⟨Z262,(R u32 Z1197 32),(R u34 (R u18 Z2561 18) 34),Z3940⟩,⟨Z598,(R (R Z1497 u95 95) u125 125),(R (R Z2935 u59 59) u61 61),Z4029⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u34 Z1922 34),Z3495,(R Z4148 u121 121)⟩,⟨(R u18 Z981 18),Z2242,Z3800,(R u18 Z981 18)⟩⟩,⟨⟨(R Z400 u71 71),Z1251,(R u115 Z2683 115),Z3961⟩,⟨Z633,Z1535,(R (R Z3094 u59 59) u64 64),(R Z4049 u91 91)⟩,⟨(R u32 Z791 32),(R u104 (R u103 Z2045 103) 104),Z3591,(R u32 Z791 32)⟩,⟨Z1053,(R (R Z2326 u111 111) u125 125),Z3858,Z1053⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1108 82),Z2361,(R Z3901 u91 91)⟩,⟨Z489,(R (R Z1364 u31 31) u59 59),Z2783,Z3985⟩,⟨Z663,(R u98 Z1736 98),Z3324,Z4101⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2119 34),Z3697,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u1 Z199 1),Z1156,(R (R Z2458 u47 47) u64 64),(R Z3923 u91 91)⟩,⟨Z530,Z1453,(R u55 Z2863 55),(R Z4013 u124 124)⟩,⟨Z718,(R u98 Z1840 98),Z3452,Z4132⟩,⟨(R u82 Z910 82),(R (R Z2193 u47 47) u59 59),Z3759,(R u82 Z910 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1205,(R u98 (R u82 Z2587 82) 98),(R Z3944 u91 91)⟩,⟨Z615,(R u32 Z1502 32),Z2968,Z4033⟩,⟨Z779,(R u104 (R u98 Z1942 98) 104),Z3521,Z4152⟩,⟨(R u82 Z997 82),(R (R Z2270 u107 107) u124 124),Z3823,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1285 u91 91) u121 121),(R u55 Z2704 55),Z3965⟩,⟨Z639,(R Z1547 u96 96),(R (R Z3198 u61 61) u64 64),Z4056⟩,⟨Z795,(R u104 Z2052 104),Z3613,Z795⟩,⟨Z1065,Z2331,Z3863,Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1076,Z2339,Z3874⟩,⟨(R u65 Z441 65),(R u18 Z1305 18),Z2745,Z3973⟩,⟨Z648,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3223,(R Z4062 u121 121)⟩,⟨Z807,(R u104 Z2057 104),Z3618,Z807⟩⟩,⟨⟨(R u1 Z104 1),(R u82 Z1120 82),Z2367,Z3909⟩,⟨Z501,Z1398,Z2799,Z3998⟩,⟨Z671,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3335,(R Z4119 u107 107)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2145 98),Z3719,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2484 u111 111) u128 128),Z3931⟩,⟨(R (R Z562 u91 91) u107 107),(R (R Z1471 u31 31) u61 61),Z2898,Z4018⟩,⟨Z724,(R u103 Z1880 103),Z3463,(R Z4139 u124 124)⟩,⟨(R Z940 u51 51),Z2228,Z3765,(R Z940 u51 51)⟩⟩,⟨⟨Z317,Z1218,(R u115 Z2636 115),Z3952⟩,⟨Z622,(R u32 Z1514 32),(R (R Z3013 u121 121) u124 124),(R Z4041 u91 91)⟩,⟨Z784,(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),Z3560,(R Z4162 u121 121)⟩,⟨(R u82 Z1009 82),(R (R Z2299 u47 47) u61 61),Z3835,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1083 18),Z2348,Z3879⟩,⟨(R u65 Z449 65),(R u82 Z1323 82),(R (R Z2752 u119 119) u125 125),(R Z3978 u121 121)⟩,⟨Z653,(R u34 (R u1 Z1666 1) 34),(R (R Z3227 u125 125) u128 128),Z4083⟩,⟨Z814,Z2086,Z3633,Z814⟩⟩,⟨⟨(R Z139 u71 71),Z1130,Z2371,(R Z3915 u121 121)⟩,⟨Z518,Z1403,Z2805,Z4004⟩,⟨Z701,(R u34 Z1802 34),Z3385,(R Z4123 u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2154 98),Z3735,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1190 32),(R u34 (R u18 Z2551 18) 34),(R Z3937 u121 121)⟩,⟨Z590,(R Z1494 u95 95),Z2922,Z4025⟩,⟨(R (R Z771 u71 71) u95 95),Z1898,Z3489,Z4145⟩,⟨Z970,Z2233,Z3793,Z970⟩⟩,⟨⟨Z391,(R Z1234 u96 96),Z2665,(R Z3958 u121 121)⟩,⟨Z630,Z1532,Z3087,(R Z4046 u91 91)⟩,⟨Z788,(R u104 (R u103 Z2042 103) 104),Z3578,(R Z4166 u121 121)⟩,⟨Z1038,Z2311,Z3842,Z1038⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1094 18),Z2357,Z3897⟩,⟨(R Z483 u2 2),Z1337,Z2773,Z3982⟩,⟨Z658,(R u34 Z1719 34),Z3319,Z4095⟩,⟨(R Z827 u96 96),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3651,(R Z827 u96 96)⟩⟩,⟨⟨Z185,(R u55 Z1142 55),Z2435,Z3919⟩,⟨Z525,(R u32 Z1413 32),(R u55 (R (R Z2829 u39 39) u51 51) 55),Z4010⟩,⟨Z706,(R u104 (R u98 Z1836 98) 104),Z3434,Z4129⟩,⟨(R u82 Z906 82),(R u98 Z2161 98),Z3746,(R u82 Z906 82)⟩⟩,⟨⟨Z275,(R u32 Z1199 32),(R u98 (R u82 Z2577 82) 98),Z3941⟩,⟨Z612,(R (R Z1499 u95 95) u125 125),(R (R Z2938 u59 59) u61 61),Z4030⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u104 (R u98 Z1932 98) 104),Z3496,(R Z4149 u124 124)⟩,⟨(R u18 Z983 18),Z2243,Z3813,(R u18 Z983 18)⟩⟩,⟨⟨Z406,Z1256,(R Z2699 u124 124),Z3962⟩,⟨Z634,Z1536,(R (R Z3096 u59 59) u64 64),Z4051⟩,⟨Z792,(R u104 (R u103 Z2046 103) 104),Z3593,Z792⟩,⟨Z1058,(R (R Z2328 u111 111) u125 125),Z3859,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1109 82),Z2362,Z3902⟩,⟨Z492,(R (R Z1366 u31 31) u59 59),Z2787,Z3986⟩,⟨Z664,(R u98 Z1737 98),Z3325,(R Z4114 u107 107)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2122 34),Z3703,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1177 u95 95) u119 119),(R (R (R Z2459 u40 40) u47 47) u64 64),Z3924⟩,⟨Z531,Z1455,(R u55 Z2866 55),(R Z4014 u124 124)⟩,⟨Z719,Z1852,Z3456,Z4134⟩,⟨(R u82 Z912 82),(R (R Z2195 u47 47) u59 59),Z3760,(R u82 Z912 82)⟩⟩,⟨⟨Z302,Z1211,(R u115 Z2624 115),Z3945⟩,⟨Z616,(R u32 Z1503 32),Z2971,(R Z4034 u91 91)⟩,⟨(R u32 Z780 32),(R u104 (R u98 Z1943 98) 104),Z3524,Z4158⟩,⟨(R u82 Z998 82),(R (R Z2274 u107 107) u124 124),Z3825,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u18 Z1293 18),(R u55 Z2712 55),Z3967⟩,⟨Z643,(R Z1552 u96 96),(R (R Z3199 u61 61) u64 64),Z4057⟩,⟨(R u32 Z796 32),(R u104 Z2053 104),Z3614,(R u32 Z796 32)⟩,⟨Z1069,Z2332,Z3864,Z1069⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1077 18),Z2341,Z3875⟩,⟨(R u65 Z443 65),(R u18 Z1306 18),(R (R Z2747 u119 119) u125 125),Z3974⟩,⟨Z650,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z3224 u125 125) u128 128),(R Z4063 u124 124)⟩,⟨Z808,(R u104 Z2063 104),Z3619,Z808⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1121 82),Z2368,Z3911⟩,⟨Z504,(R u32 Z1399 32),Z2800,Z3999⟩,⟨Z694,Z1746,Z3337,(R Z4120 u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2148 98),Z3722,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1182,Z2488,Z3933⟩,⟨(R (R Z564 u91 91) u107 107),(R (R Z1473 u31 31) u61 61),(R u104 Z2901 104),Z4020⟩,⟨(R (R Z747 u31 31) u47 47),(R u103 Z1892 103),Z3465,Z4140⟩,⟨Z949,Z2229,Z3769,Z949⟩⟩,⟨⟨(R Z323 u39 39),(R Z1229 u96 96),(R u123 (R u115 Z2640 115) 123),Z3954⟩,⟨Z624,(R u32 Z1515 32),(R (R Z3015 u121 121) u124 124),(R Z4042 u91 91)⟩,⟨(R u32 Z785 32),(R u104 (R u103 Z2039 103) 104),Z3572,(R Z4163 u124 124)⟩,⟨(R u82 Z1010 82),(R (R Z2300 u47 47) u61 61),Z3837,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1087 18),Z2349,Z3881⟩,⟨(R u65 Z450 65),(R u82 Z1325 82),Z2753,(R Z3979 u124 124)⟩,⟨Z654,(R u34 (R u1 Z1668 1) 34),(R Z3228 u125 125),Z4085⟩,⟨Z816,Z2088,Z3639,Z816⟩⟩,⟨⟨Z172,(R u55 Z1133 55),Z2374,(R Z3916 u124 124)⟩,⟨Z519,Z1404,(R u63 (R u55 Z2808 55) 63),Z4007⟩,⟨Z702,(R u34 Z1813 34),Z3395,Z4124⟩,⟨(R u82 Z901 82),(R u98 Z2157 98),Z3737,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1191 32),(R u34 (R u18 Z2557 18) 34),(R Z3938 u124 124)⟩,⟨Z594,(R (R Z1495 u95 95) u125 125),(R (R Z2933 u59 59) u61 61),Z4026⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1903 u97 97),Z3491,Z4146⟩,⟨(R u18 Z971 18),Z2235,Z3794,(R u18 Z971 18)⟩⟩,⟨⟨(R u104 Z395 104),Z1235,(R Z2670 u51 51),(R Z3959 u124 124)⟩,⟨Z631,Z1533,(R (R Z3092 u59 59) u64 64),(R (R Z4047 u91 91) u121 121)⟩,⟨(R u32 Z789 32),(R u104 (R u103 Z2043 103) 104),Z3579,(R Z4167 u124 124)⟩,⟨Z1046,(R (R Z2323 u111 111) u125 125),Z3849,Z1046⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1103 82),Z2358,Z3899⟩,⟨Z486,Z1344,Z2776,(R Z3983 u91 91)⟩,⟨Z659,(R u34 (R Z1729 u2 2) 34),Z3321,(R Z4097 u121 121)⟩,⟨(R Z829 u96 96),(R (R (R Z2116 u97 97) u107 107) u121 121),Z3666,(R Z829 u96 96)⟩⟩,⟨⟨(R Z190 u66 66),(R u55 Z1145 55),Z2448,Z3921⟩,⟨Z528,(R (R (R Z1442 u91 91) u96 96) u124 124),Z2859,(R Z4011 u121 121)⟩,⟨Z707,(R u104 (R u98 Z1837 98) 104),Z3439,(R Z4130 u121 121)⟩,⟨(R u82 Z907 82),Z2174,Z3756,(R u82 Z907 82)⟩⟩,⟨⟨Z287,(R u32 Z1200 32),(R u98 (R u82 Z2583 82) 98),Z3942⟩,⟨Z613,Z1500,Z2965,(R Z4031 u121 121)⟩,⟨Z777,(R u98 Z1936 98),Z3498,(R Z4150 u124 124)⟩,⟨(R u18 Z984 18),Z2262,Z3816,(R u18 Z984 18)⟩⟩,⟨⟨(R u1 Z415 1),Z1260,Z2700,Z3963⟩,⟨Z637,Z1545,Z3177,(R Z4054 u107 107)⟩,⟨(R u32 Z793 32),(R u104 (R u103 Z2047 103) 104),Z3595,(R u32 Z793 32)⟩,⟨Z1063,Z2329,Z3860,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1113 82),Z2363,Z3904⟩,⟨Z495,(R (R Z1367 u31 31) u59 59),Z2788,Z3991⟩,⟨Z665,(R u98 Z1739 98),Z3327,(R Z4115 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2125 34),Z3706,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1178 u71 71) u119 119),(R (R (R Z2460 u40 40) u47 47) u64 64),Z3926⟩,⟨Z532,Z1464,Z2872,Z4015⟩,⟨Z720,Z1860,Z3458,Z4136⟩,⟨(R u82 Z914 82),(R (R Z2196 u47 47) u59 59),Z3762,(R u82 Z914 82)⟩⟩,⟨⟨Z305,Z1212,(R u123 (R u115 Z2629 115) 123),Z3947⟩,⟨Z617,(R u32 Z1504 32),Z2990,(R Z4036 u91 91)⟩,⟨Z781,(R u104 (R u98 Z1944 98) 104),Z3525,(R Z4159 u121 121)⟩,⟨(R u82 Z1000 82),Z2276,Z3829,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z424 1),(R u18 Z1299 18),(R u55 Z2713 55),(R Z3970 u107 107)⟩,⟨Z645,(R u32 Z1617 32),(R (R Z3200 u61 61) u64 64),Z4058⟩,⟨(R u32 Z797 32),(R u104 Z2054 104),Z3615,(R u32 Z797 32)⟩,⟨Z1070,Z2333,Z3866,Z1070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1081 18),Z2343,Z3876⟩,⟨(R u65 Z446 65),(R u82 Z1316 82),(R (R Z2748 u119 119) u125 125),Z3976⟩,⟨Z651,(R (R u32 Z1632 32) u64 64),(R (R Z3225 u125 125) u128 128),Z4064⟩,⟨Z810,Z2064,Z3620,Z810⟩⟩,⟨⟨(R u65 Z129 65),Z1126,Z2369,Z3913⟩,⟨(R Z510 u66 66),(R u32 Z1400 32),Z2802,Z4000⟩,⟨Z695,(R (R Z1769 u39 39) u51 51),Z3339,(R (R Z4121 u107 107) u121 121)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2151 98),Z3724,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1184 32),(R Z2511 u51 51),Z3935⟩,⟨Z581,Z1478,(R u104 Z2904 104),(R Z4023 u107 107)⟩,⟨(R (R Z748 u31 31) u47 47),(R u103 Z1893 103),Z3467,Z4143⟩,⟨(R u115 Z950 115),Z2230,Z3773,(R u115 Z950 115)⟩⟩,⟨⟨(R Z377 u40 40),(R Z1232 u96 96),(R (R u115 Z2643 115) u119 119),Z3956⟩,⟨Z626,(R u32 Z1516 32),(R Z3016 u121 121),(R Z4043 u91 91)⟩,⟨Z786,(R u104 (R u103 Z2040 103) 104),Z3574,Z4164⟩,⟨Z1021,(R (R Z2302 u47 47) u61 61),Z3840,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1088 18),Z2355,Z3895⟩,⟨(R u65 Z452 65),(R u82 Z1329 82),Z2761,Z3980⟩,⟨Z656,(R u34 (R u1 Z1669 1) 34),Z3317,Z4088⟩,⟨Z818,Z2089,Z3641,Z818⟩⟩,⟨⟨Z175,(R u55 Z1136 55),Z2375,Z3917⟩,⟨Z522,(R u32 Z1407 32),(R u63 (R u55 Z2815 55) 63),Z4008⟩,⟨Z703,(R u104 (R u98 Z1826 98) 104),Z3399,Z4126⟩,⟨(R u82 Z902 82),(R u98 Z2158 98),Z3739,(R u82 Z902 82)⟩⟩,⟨⟨(R Z244 u71 71),(R u32 Z1196 32),(R u34 (R u18 Z2560 18) 34),Z3939⟩,⟨Z595,(R (R Z1496 u95 95) u125 125),(R (R Z2934 u59 59) u61 61),Z4027⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u34 Z1910 34),Z3493,(R Z4147 u121 121)⟩,⟨(R u18 Z974 18),Z2240,Z3799,(R u18 Z974 18)⟩⟩,⟨⟨(R u104 Z399 104),Z1248,(R u115 Z2680 115),Z3960⟩,⟨Z632,Z1534,(R (R Z3093 u59 59) u64 64),(R (R Z4048 u91 91) u124 124)⟩,⟨Z790,(R u104 (R u103 Z2044 103) 104),Z3589,Z790⟩,⟨Z1051,(R (R Z2325 u111 111) u125 125),Z3854,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u82 Z1107 82),Z2359,Z3900⟩,⟨Z488,(R (R Z1363 u31 31) u59 59),Z2781,(R Z3984 u91 91)⟩,⟨Z660,(R u98 Z1735 98),Z3323,(R Z4099 u124 124)⟩,⟨Z830,Z2117,Z3670,Z830⟩⟩,⟨⟨(R u1 Z195 1),(R u55 Z1148 55),(R (R (R Z2456 u40 40) u47 47) u64 64),Z3922⟩,⟨Z529,Z1447,(R u55 Z2860 55),(R Z4012 u121 121)⟩,⟨Z713,(R u104 (R u98 Z1838 98) 104),Z3445,(R Z4131 u124 124)⟩,⟨(R u82 Z909 82),(R (R Z2191 u47 47) u59 59),Z3758,(R u82 Z909 82)⟩⟩,⟨⟨Z288,(R u32 Z1202 32),(R u98 (R u82 Z2586 82) 98),Z3943⟩,⟨Z614,(R u32 Z1501 32),Z2966,(R Z4032 u124 124)⟩,⟨Z778,(R u98 Z1937 98),Z3505,Z4151⟩,⟨(R u18 Z985 18),Z2267,Z3821,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z417 1),Z1267,(R u55 Z2701 55),(R Z3964 u91 91)⟩,⟨Z638,Z1546,Z3197,Z4055⟩,⟨(R u32 Z794 32),(R u104 Z2051 104),Z3596,(R u32 Z794 32)⟩,⟨Z1064,Z2330,Z3861,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1115 82),Z2364,(R Z3907 u107 107)⟩,⟨Z497,Z1394,Z2793,(R Z3995 u107 107)⟩,⟨Z666,(R u98 Z1740 98),Z3328,(R Z4116 u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2128 34),Z3716,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1179 u71 71) u95 95) u119 119),(R u104 Z2476 104),(R Z3929 u107 107)⟩,⟨Z539,(R (R Z1469 u31 31) u61 61),(R (R Z2885 u40 40) u64 64),Z4016⟩,⟨Z722,Z1872,Z3460,Z4137⟩,⟨(R u82 (R Z916 u66 66) 82),Z2223,Z3763,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z308,Z1214,(R u123 (R u115 Z2634 115) 123),(R Z3950 u107 107)⟩,⟨Z618,Z1510,Z2991,(R (R Z4039 u91 91) u107 107)⟩,⟨Z782,(R u98 Z1948 98),Z3546,(R Z4160 u124 124)⟩,⟨(R u82 Z1007 82),Z2283,Z3830,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u18 Z1302 18),(R u55 Z2716 55),Z3971⟩,⟨Z646,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z3201 u61 61) u64 64),Z4060⟩,⟨Z804,(R u104 Z2055 104),Z3616,Z804⟩,⟨Z1072,Z2337,Z3868,Z1072⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
