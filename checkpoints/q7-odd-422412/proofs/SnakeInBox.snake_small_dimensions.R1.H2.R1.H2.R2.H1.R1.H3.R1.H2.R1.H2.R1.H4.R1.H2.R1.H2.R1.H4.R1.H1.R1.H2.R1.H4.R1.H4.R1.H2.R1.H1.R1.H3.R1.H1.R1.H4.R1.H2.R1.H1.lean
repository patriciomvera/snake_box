import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 4228341807) (lf 3490135) (lf 17314168838)) (node (lf 118209782210711) (lf 5302214727) (lf 119857371365406) (lf 118209782210711)) (node (lf 56628540137479) (lf 12765570287955624935450) (lf 56628540137479) (lf 56628540137479)) (node (lf 63225610018867) (lf 202317119488048) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 112161730035853) (lf 14228750536) (lf 3457387) (lf 112161730035853)) (node (lf 120407194837147) (lf 114912858284177) (lf 119860592590926) (lf 120407194837147)) (node (lf 15637749897) (lf 121510666272924) (lf 15637749897) (lf 15637749897)) (node (lf 7852236853) (lf 208914994659388) (lf 7852236853) (lf 7852236853))) (node (node (lf 936845490254913672) (lf 13490512009) (lf 3408255) (lf 936845490254913672)) (node (lf 1302559) (lf 7852466261) (lf 1302559) (lf 1302559)) (node (lf 128655344107691) (lf 194621209395299) (lf 128655344107691) (lf 128655344107691)) (node (lf 101167352135830) (lf 3490077) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 1237015) (lf 128657491853515) (lf 100065759117336) (lf 1237015)) (node (lf 2214797329) (lf 118761685926086) (lf 2214797329) (lf 2214797329)) (node (lf 96768768688294) (lf 1630362445917470794) (lf 96768768688294) (lf 96768768688294)) (node (lf 11584834533905444192282) (lf 3506491) (lf 11584834533905444192282) (lf 11584834533905444192282)))) (node (node (node (lf 92919001391241) (lf 4228243487) (lf 3490139) (lf 92919001391241)) (node (lf 6789122479188201341064) (lf 13960339658) (lf 1425454) (lf 6789122479188201341064)) (node (lf 127005875314855) (lf 120410617757850) (lf 127005875314855) (lf 127005875314855)) (node (lf 12282405043) (lf 134156727894226) (lf 12282405043) (lf 12282405043))) (node (node (lf 5301985297) (lf 118211393167559) (lf 3482023) (lf 5301985297)) (node (lf 12550660251) (lf 1522266157846528083) (lf 119861129461846) (lf 12550660251)) (node (lf 58827831877675) (lf 778271) (lf 58827831877675) (lf 58827831877675)) (node (lf 16443187381) (lf 3162371) (lf 16443187381) (lf 16443187381))) (node (node (lf 1466517) (lf 15638012041) (lf 3539327) (lf 1466517)) (node (lf 86441664369572614550798358) (lf 16443416787) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12684992683) (lf 16242262243) (lf 12684992683) (lf 12684992683)) (node (lf 1405154423310975000) (lf 3522847) (lf 1405154423310975000) (lf 1405154423310975000))) (node (node (lf 30238650327047) (lf 5436448781) (lf 119856968712216) (lf 30238650327047)) (node (lf 88521223381137) (lf 1777753) (lf 88521223381137) (lf 88521223381137)) (node (lf 1450033) (lf 129207851638955) (lf 1450033) (lf 1450033)) (node (lf 102816283967642) (lf 3178821) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 106507) (lf 1515697) (lf 3490145) (lf 106507)) (node (lf 7969822190145161560200) (lf 5436465229) (lf 119858981978166) (lf 7969822190145161560200)) (node (lf 126456052383911) (lf 6241820701) (lf 126456052383911) (lf 126456052383911)) (node (lf 16308936883) (lf 2007157) (lf 16308936883) (lf 16308936883))) (node (node (lf 5301854215) (lf 126457663258823) (lf 3449251) (lf 5301854215)) (node (lf 85837127663781805736280084) (lf 14698586323) (lf 1884262) (lf 85837127663781805736280084)) (node (lf 58827831861259) (lf 6241853473) (lf 58827831861259) (lf 58827831861259)) (node (lf 9002857885867424759956) (lf 3293443) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 1728663) (lf 58829979607051) (lf 100065222246416) (lf 1728663)) (node (lf 10671571094) (lf 16443482325) (lf 10671571094) (lf 10671571094)) (node (lf 15906250925) (lf 127008828350631) (lf 15906250925) (lf 15906250925)) (node (lf 12416622745) (lf 3309867) (lf 12416622745) (lf 12416622745))) (node (node (lf 12282175639) (lf 15906480331) (lf 1245208) (lf 12282175639)) (node (lf 160532187676712) (lf 12691760790363645214744) (lf 160532187676712) (lf 160532187676712)) (node (lf 11879702701) (lf 893035) (lf 11879702701) (lf 11879702701)) (node (lf 4094124061) (lf 3342663) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 5033385995) (lf 178126521466952) (lf 3342691) (lf 5033385995)) (node (lf 32437673615371) (lf 663625) (lf 113262180548666) (lf 32437673615371)) (node (lf 11879653543) (lf 121510733455517) (lf 11879653543) (lf 11879653543)) (node (lf 1482805) (lf 16443654356) (lf 1482805) (lf 1482805))) (node (node (lf 114910844559497) (lf 5973352521) (lf 3391869) (lf 114910844559497)) (node (lf 8117414157133615939732) (lf 16309248211) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 129205167038635) (lf 1585318751787155488) (lf 129205167038635) (lf 129205167038635)) (node (lf 11437260579116744491030) (lf 3514795) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 945853788618670228) (lf 129207314784459) (lf 128652524994576) (lf 945853788618670228)) (node (lf 2214846489) (lf 12617996333166656897046) (lf 2214846489) (lf 2214846489)) (node (lf 3288719403) (lf 7047274569) (lf 3288719403) (lf 3288719403)) (node (lf 32439015923739) (lf 3522871) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 118209782161559) (lf 15906480269) (lf 1277980) (lf 118209782161559)) (node (lf 1368103) (lf 119311240331416) (lf 1368103) (lf 1368103)) (node (lf 11879686289) (lf 130307900154029) (lf 11879686289) (lf 11879686289)) (node (lf 12685058205) (lf 3277139) (lf 12685058205) (lf 12685058205))))) (node (node (node (node (lf 188423) (lf 4228341791) (lf 3211609) (lf 188423)) (node (lf 1253401) (lf 12322848423588720623686) (lf 126454441230366) (lf 1253401)) (node (lf 10847144907794660253702) (lf 120960977617098) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 63225878470707) (lf 1990771) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 2080514059) (lf 1630279) (lf 3285391) (lf 2080514059)) (node (lf 12550643867) (lf 1728595) (lf 126457662455886) (lf 12550643867)) (node (lf 1400875) (lf 778331) (lf 1400875) (lf 1400875)) (node (lf 12416622771) (lf 208914457788476) (lf 12416622771) (lf 12416622771))) (node (node (lf 7674638256168252833928) (lf 14564335817) (lf 3441023) (lf 7674638256168252833928)) (node (lf 2214846491) (lf 7852433429) (lf 2214846491) (lf 2214846491)) (node (lf 4094009387) (lf 133606435250403) (lf 4094009387) (lf 4094009387)) (node (lf 101167352037526) (lf 3359007) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 30238650343447) (lf 7315497035) (lf 102264782405656) (lf 30238650343447)) (node (lf 10805829789) (lf 118761685926038) (lf 10805829789) (lf 10805829789)) (node (lf 11812593834) (lf 1630362445917470762) (lf 11812593834) (lf 11812593834)) (node (lf 103366643826858) (lf 3522875) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 110511187435657) (lf 1548473) (lf 3318163) (lf 110511187435657)) (node (lf 7969714099905612644488) (lf 13960339654) (lf 102266795671606) (lf 7969714099905612644488)) (node (lf 127005875364007) (lf 1810525) (lf 127005875364007) (lf 127005875364007)) (node (lf 133602945179827) (lf 134156727894194) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 3154370571) (lf 127007486189767) (lf 3424627) (lf 3154370571)) (node (lf 14698143899) (lf 1522279352254496851) (lf 1753174) (lf 14698143899)) (node (lf 32438747488267) (lf 6376087639) (lf 32438747488267) (lf 32438747488267)) (node (lf 12685058197) (lf 3187075) (lf 12685058197) (lf 12685058197))) (node (node (lf 1728661) (lf 1663051) (lf 83572547584016) (lf 1728661)) (node (lf 87971601793174) (lf 14832836821) (lf 87971601793174) (lf 87971601793174)) (node (lf 11611234445) (lf 1892455) (lf 11611234445) (lf 11611234445)) (node (lf 12416639157) (lf 3178789) (lf 12416639157) (lf 12416639157))) (node (node (lf 47830836371463) (lf 7315628109) (lf 126454038577176) (lf 47830836371463)) (node (lf 10805813401) (lf 5973401685) (lf 10805813401) (lf 10805813401)) (node (lf 3288719405) (lf 129758144512202) (lf 3288719405) (lf 3288719405)) (node (lf 1548349) (lf 3195205) (lf 1548349) (lf 1548349)))) (node (node (node (lf 221195) (lf 1515681) (lf 3514795) (lf 221195)) (node (lf 1269787) (lf 663631) (lf 126456051843126) (lf 1269787)) (node (lf 3825541159) (lf 761933) (lf 3825541159) (lf 3825541159)) (node (lf 12550856883) (lf 7852679253) (lf 12550856883) (lf 12550856883))) (node (node (lf 5301985311) (lf 126458200129735) (lf 3187075) (lf 5301985311)) (node (lf 85837127663781805736280076) (lf 133605361377491) (lf 1917034) (lf 85837127663781805736280076)) (node (lf 10994736874783114616842) (lf 1585318752055656528) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1499191) (lf 3326211) (lf 1499191) (lf 1499191))) (node (node (lf 1466523) (lf 12175328513094859710474) (lf 113259361976336) (lf 1466523)) (node (lf 1318945) (lf 1761367) (lf 1318945) (lf 1318945)) (node (lf 15906349229) (lf 127558852821190) (lf 15906349229) (lf 15906349229)) (node (lf 12416524441) (lf 3522863) (lf 12416524441) (lf 12416524441))) (node (node (lf 14429659287) (lf 13758980237) (lf 86871887822876) (lf 14429659287)) (node (lf 1417385) (lf 119311441764505) (lf 1417385) (lf 1417385)) (node (lf 97318524526737) (lf 7315742765) (lf 97318524526737) (lf 97318524526737)) (node (lf 12685107381) (lf 3162443) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 95118293082253) (lf 1679561) (lf 3424615) (lf 95118293082253)) (node (lf 50031738740763) (lf 5436416017) (lf 119859250413626) (lf 50031738740763)) (node (lf 12416524455) (lf 121510733389981) (lf 12416524455) (lf 12416524455)) (node (lf 3825639475) (lf 16443408564) (lf 3825639475) (lf 3825639475))) (node (node (lf 792721505079361672) (lf 14027399367) (lf 3416479) (lf 792721505079361672)) (node (lf 8117414157133615939724) (lf 5973385299) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129205167055019) (lf 1859683) (lf 129205167055019) (lf 129205167055019)) (node (lf 101717107957927) (lf 3547567) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 10537345173) (lf 129207314800843) (lf 1179664) (lf 10537345173)) (node (lf 2214846481) (lf 12617996333166656798742) (lf 2214846481) (lf 2214846481)) (node (lf 3154468903) (lf 7047274537) (lf 3154468903) (lf 3154468903)) (node (lf 11584834534455804051498) (lf 3309881) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 12282224791) (lf 1695823) (lf 100066161770526) (lf 12282224791)) (node (lf 30239724216359) (lf 1794139) (lf 30239724216359) (lf 30239724216359)) (node (lf 11879653521) (lf 15906472108) (lf 11879653521) (lf 11879653521)) (node (lf 12684992669) (lf 3342675) (lf 12684992669) (lf 12684992669))))) (node (node (node (node (lf 319495) (lf 4228309039) (lf 3359067) (lf 319495)) (node (lf 119307817394325) (lf 114363102478534) (lf 128653464518686) (lf 119307817394325)) (node (lf 100617059377319) (lf 120960977617050) (lf 100617059377319) (lf 100617059377319)) (node (lf 1378164162030895155) (lf 1666395641519816754) (lf 1378164162030895155) (lf 1378164162030895155))) (node (node (lf 3154370577) (lf 56630687948871) (lf 3375473) (lf 3154370577)) (node (lf 14698127515) (lf 50033618231379) (lf 128656685744206) (lf 14698127515)) (node (lf 32438747504683) (lf 778327) (lf 32438747504683) (lf 32438747504683)) (node (lf 12685058227) (lf 778303) (lf 12685058227) (lf 12685058227))) (node (node (lf 1237141) (lf 14027399305) (lf 3473791) (lf 1237141)) (node (lf 2214846487) (lf 14564368595) (lf 2214846487) (lf 2214846487)) (node (lf 4094042157) (lf 15705358563) (lf 4094042157) (lf 4094042157)) (node (lf 100617260679318) (lf 3408159) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 47830836387863) (lf 6241787981) (lf 113259898847256) (lf 47830836387863)) (node (lf 10805829785) (lf 118761685827734) (lf 10805829785) (lf 10805829785)) (node (lf 11812593830) (lf 1630362445917274154) (lf 11812593830) (lf 11812593830)) (node (lf 103366643826842) (lf 3350935) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 109962438246537) (lf 1548465) (lf 3375457) (lf 109962438246537)) (node (lf 7969822190145161576596) (lf 13893189830) (lf 113261912113206) (lf 7969822190145161576596)) (node (lf 100067236446375) (lf 761947) (lf 100067236446375) (lf 100067236446375)) (node (lf 12550840499) (lf 134156727763122) (lf 12550840499) (lf 12550840499))) (node (node (lf 5301854219) (lf 127008023109831) (lf 3309941) (lf 5301854219)) (node (lf 120409073901723) (lf 133605092925651) (lf 126458467762266) (lf 120409073901723)) (node (lf 58827831894059) (lf 6376087631) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443220149) (lf 3227907) (lf 16443220149) (lf 16443220149))) (node (node (lf 1269911) (lf 58829979623499) (lf 85771570872336) (lf 1269911)) (node (lf 10738720922) (lf 16443449557) (lf 10738720922) (lf 10738720922)) (node (lf 15906218155) (lf 1612345848116297766) (lf 15906218155) (lf 15906218155)) (node (lf 12416639145) (lf 3309861) (lf 12416639145) (lf 12416639145))) (node (node (lf 47832447049751) (lf 14027432139) (lf 128653061865496) (lf 47832447049751)) (node (lf 10805813393) (lf 5973401673) (lf 10805813393) (lf 10805813393)) (node (lf 3288719401) (lf 129758144512170) (lf 3288719401) (lf 3288719401)) (node (lf 4094124085) (lf 3293509) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 352267) (lf 1450145) (lf 3539297) (lf 352267)) (node (lf 32437673631771) (lf 663629) (lf 128655075131446) (lf 32437673631771)) (node (lf 3825606697) (lf 6241755165) (lf 3825606697) (lf 3825606697)) (node (lf 16308953267) (lf 7852679221) (lf 16308953267) (lf 16308953267))) (node (node (lf 9961593105863934033926) (lf 5436416071) (lf 3219847) (lf 9961593105863934033926)) (node (lf 103914654638229) (lf 14698602707) (lf 1982578) (lf 103914654638229)) (node (lf 102816082665643) (lf 1585318752055656480) (lf 102816082665643) (lf 102816082665643)) (node (lf 11437260579666835947542) (lf 3449251) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 1728667) (lf 120410416455883) (lf 119856431841296) (lf 1728667)) (node (lf 18144022470681) (lf 48934106587159) (lf 18144022470681) (lf 18144022470681)) (node (lf 15906218125) (lf 127558852821158) (lf 15906218125) (lf 15906218125)) (node (lf 1531963) (lf 3309875) (lf 1531963) (lf 1531963))) (node (node (lf 100615985504407) (lf 14832771277) (lf 113260167282716) (lf 100615985504407)) (node (lf 1482921) (lf 119311441666201) (lf 1482921) (lf 1482921)) (node (lf 11879702697) (lf 893005) (lf 11879702697) (lf 11879702697)) (node (lf 12685107373) (lf 3244363) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 112710479126669) (lf 1745097) (lf 3457383) (lf 112710479126669)) (node (lf 10671595675) (lf 663569) (lf 126456320278586) (lf 10671595675)) (node (lf 15637749927) (lf 121510666338508) (lf 15637749927) (lf 15637749927)) (node (lf 4094107701) (lf 208914994790492) (lf 4094107701) (lf 4094107701))) (node (node (lf 936845489248239752) (lf 14564270279) (lf 3359103) (lf 936845489248239752)) (node (lf 8117414155484147122316) (lf 6241820755) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 102266259734699) (lf 63229100089443) (lf 102266259734699) (lf 102266259734699)) (node (lf 101717107859607) (lf 3383707) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 99516339658901) (lf 119860593524939) (lf 85772107743256) (lf 99516339658901)) (node (lf 2214830105) (lf 12617996332616565440534) (lf 2214830105) (lf 2214830105)) (node (lf 11142112670088899674150) (lf 15638003880) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 11584834534455804051482) (lf 3359035) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 14429708439) (lf 5436465227) (lf 113260301500446) (lf 14429708439)) (node (lf 30239724199943) (lf 12765570287955625001034) (lf 30239724199943) (lf 30239724199943)) (node (lf 1466419) (lf 202317388120144) (lf 1466419) (lf 1466419)) (node (lf 851282596235411612) (lf 3359063) (lf 851282596235411612) (lf 851282596235411612))))) (node (node (node (node (lf 581639) (lf 4228309023) (lf 3391835) (lf 581639)) (node (lf 119309428007049) (lf 114363102478534) (lf 1294366) (lf 119309428007049)) (node (lf 127005338443943) (lf 120960977551514) (lf 127005338443943) (lf 127005338443943)) (node (lf 102816619602099) (lf 1666395090623021106) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 5301854225) (lf 12027736546106405347334) (lf 3457393) (lf 5301854225)) (node (lf 120409073885339) (lf 63228026216531) (lf 1687630) (lf 120409073885339)) (node (lf 58827026571307) (lf 778319) (lf 58827026571307) (lf 58827026571307)) (node (lf 16443154611) (lf 25636356158) (lf 16443154611) (lf 16443154611))) (node (node (lf 1269909) (lf 15638143177) (lf 3506559) (lf 1269909)) (node (lf 2080595991) (lf 14832804051) (lf 2080595991) (lf 2080595991)) (node (lf 11879686315) (lf 16242229475) (lf 11879686315) (lf 11879686315)) (node (lf 1515577) (lf 3490079) (lf 1515577) (lf 1515577))) (node (node (lf 47832447000599) (lf 7315529805) (lf 117657945423896) (lf 47832447000599)) (node (lf 10805829777) (lf 118211594469526) (lf 10805829777) (lf 10805829777)) (node (lf 11745444006) (lf 1630361895557480490) (lf 11745444006) (lf 11745444006)) (node (lf 103366643761306) (lf 3547567) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 109962438312073) (lf 1548449) (lf 3440993) (lf 109962438312073)) (node (lf 7969822190145161576584) (lf 1712209) (lf 117659958689846) (lf 7969822190145161576584)) (node (lf 126455515512999) (lf 761941) (lf 126455515512999) (lf 126455515512999)) (node (lf 133603213615283) (lf 133605831098546) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 3154370567) (lf 117661570236615) (lf 3252619) (lf 3154370567)) (node (lf 14698373275) (lf 133605361361107) (lf 1785946) (lf 14698373275)) (node (lf 58827026554891) (lf 6376054815) (lf 58827026554891) (lf 58827026554891)) (node (lf 16443154581) (lf 3260675) (lf 16443154581) (lf 16443154581))) (node (node (lf 1466519) (lf 58829979639883) (lf 86871082516496) (lf 1466519)) (node (lf 10738720918) (lf 14564368533) (lf 10738720918) (lf 10738720918)) (node (lf 12685025453) (lf 1612345298024710182) (lf 12685025453) (lf 12685025453)) (node (lf 12416639129) (lf 3309863) (lf 12416639129) (lf 12416639129))) (node (node (lf 10671562903) (lf 14832738507) (lf 133051108442136) (lf 10671562903)) (node (lf 10805780625) (lf 5973401625) (lf 10805780625) (lf 10805780625)) (node (lf 3288719377) (lf 129207784521898) (lf 3288719377) (lf 3288719377)) (node (lf 4094124077) (lf 3342661) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 614411) (lf 103366442483872) (lf 3309923) (lf 614411)) (node (lf 50029859676187) (lf 5436448785) (lf 1490998) (lf 50029859676187)) (node (lf 7046897705) (lf 761885) (lf 7046897705) (lf 7046897705)) (node (lf 16308986035) (lf 1675403390463148084) (lf 16308986035) (lf 16308986035))) (node (node (lf 97316510998665) (lf 5973286983) (lf 3375485) (lf 97316510998665)) (node (lf 6936696433977169445004) (lf 16309215443) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129204361732267) (lf 1585318752055590944) (lf 129204361732267) (lf 129204361732267)) (node (lf 11437260579666835849238) (lf 3482023) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 1728691) (lf 129206509478091) (lf 126453501706256) (lf 1728691)) (node (lf 2214846493) (lf 12617996333166656897094) (lf 2214846493) (lf 2214846493)) (node (lf 1433647) (lf 127008761233574) (lf 1433647) (lf 1433647)) (node (lf 33539064422427) (lf 3424567) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 118208171548823) (lf 15906611405) (lf 119857237147676) (lf 118208171548823)) (node (lf 12081004712) (lf 119311374647496) (lf 12081004712) (lf 12081004712)) (node (lf 11879702673) (lf 892973) (lf 11879702673) (lf 11879702673)) (node (lf 12685107357) (lf 3490127) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 112161729937549) (lf 1745101) (lf 3391851) (lf 112161729937549)) (node (lf 102815008792731) (lf 114912858316945) (lf 1523770) (lf 102815008792731)) (node (lf 12416524425) (lf 121510666338460) (lf 12416524425) (lf 12416524425)) (node (lf 7852204085) (lf 208914994790460) (lf 7852204085) (lf 7852204085))) (node (node (lf 936845490254913676) (lf 15638012103) (lf 3383707) (lf 936845490254913676)) (node (lf 8117414157133615890572) (lf 7852433491) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 128654538801323) (lf 194621209362531) (lf 128654538801323) (lf 128654538801323)) (node (lf 101167352135846) (lf 3244303) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 954862087519273109) (lf 128656686547147) (lf 86871619387416) (lf 954862087519273109)) (node (lf 2214830097) (lf 119311441748167) (lf 2214830097) (lf 2214830097)) (node (lf 97318524510375) (lf 1925227) (lf 97318524510375) (lf 97318524510375)) (node (lf 11584834534455803985946) (lf 3391803) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 14429905047) (lf 5436465223) (lf 117658348077086) (lf 14429905047)) (node (lf 56628540203047) (lf 12765570287955625000986) (lf 56628540203047) (lf 56628540203047)) (node (lf 32439284441139) (lf 202317387923504) (lf 32439284441139) (lf 32439284441139)) (node (lf 4228341815) (lf 3424599) (lf 4228341815) (lf 4228341815))))))
set_option maxRecDepth 65536 in
private def p2573322 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2225bc2430441 0x8ec14444b9851e 0x10fc1e144bb851a 0x12f614f82888787) (w 0xd4a25fc24305f1 0xbd411044c18686 0x12b404d849c85eb 0xef421e83a6893b)) (q (w 0x130e21f840c877b 0xe9c206843f0879 0xf72263c339098b 0x102c1e643dd887e) (w 0x132610c80f107da 0xd3c20ec3b70839 0x133612d83028997 0x12da267c11d06b9))) (q (q (w 0x134e14584d184da 0x135621e843f0849 0xa7e14f82a10441 0x135e03881950381) (w 0x5721e4c3bb0791 0x111c1d344d981fe 0x13761e383b909b7 0x33226fc2230515)) (q (w 0x702270c0cf009a 0x38419c44e380c2 0x2ac18244e5853a 0x134e269828c89cf) (w 0xe6a274c08101a1 0x84c06741a98352 0x1de03b80ce89d7 0xfda208c4130821)))) (q (q (q (w 0xed41eb43f78826 0x103421f8404876b 0x101621d83de87af 0xbd2221c443074d) (w 0x39406642f585e6 0xffe21883fe89db 0xf4a1fec43f07f9 0x42c0e243d38776)) (q (w 0x13be1fe840c887f 0xf1a21cc43b0871 0xfa410c43b98772 0x13c604080ce878f) (w 0x101a279c10b02c9 0xd0c1c744078876 0x8a6114828a89eb 0x59227bc33d0909))) (q (q (w 0x111a27cc10502ea 0x64c0e044478826 0x109a27ec07109f7 0x4b40ef43b7876e) (w 0x10c4215442783e2 0x124407f84ac8857 0x140621983a889ff 0x140e07880010796)) (q (w 0x2093c127025e 0x8ca097c3ab0752 0x38c06643a98476 0xa341d482888757) (w 0x5060a381408753 0x51e24f812d0911 0x3421ddc3bb07c5 0x18406843e380fa))))) (q (q (q (q (w 0x141e12d828c8a0b 0x142607c812302cd 0xc22285c05101a1 0xc1215ac0af056a) (w 0x10a4210450d815e 0x53e0a781628843 0x4640b144298292 0x107e21d841e8233)) (q (w 0xfca287c3bb03b5 0x2ac25743f38866 0x144612d83088867 0xc22289c3710745) (w 0xdc41bf45158566 0x106e218841a8a2f 0x882218c22d0519 0x2ac06845198596))) (q (q (w 0x70408d810e8a37 0x14041f4411b838a 0x140a0e2c2190002 0x6b41cd43e982fe) (w 0x147605580cc8a03 0xc7e18f821f0641 0xb8a190c29d0671 0xb441c4451f8566)) (q (w 0xabe15783050a43 0xc12291c25b0509 0x702292c30904de 0x131419a41898312) (w 0x14a620384408a4f 0xc34295c3a705fa 0xdc41b0452d8646 0xb6c277833886c3)))) (q (q (q (w 0x26c10180c889df 0xa9615281c48a5f 0x14c610180950191 0xc02299c22d05cd) (w 0x4640b34535861a 0x110622083a68233 0xcd229bc24b0511 0xdf21ebc2ff07ae)) (q (w 0x33214cc3590532 0x111c20040a18142 0x14ba1acc2db074e 0xc5c293437d89ba) (w 0x13761868526888f 0xe7a1f7c3ef0431 0x11141d3452f886e 0x10f42618332888b))) (q (q (w 0x10062098400887b 0xd66036820706b1 0xe9c0f083bb0891 0x130e06980cc83c3) (w 0x11241ecc3e707b1 0xa121f3c3a7036a 0x6e229cc223051e 0x8c4170453b87b2)) (q (w 0xe3c0d3839a8a7b 0x43c0df41a78712 0x14fe03680c88737 0xb6226ac4d5074d) (w 0xd4a207c40f07fe 0x133c1ab4541845e 0x10ec22044cf86a6 0x10ee0ef83df87be)))))) (q (q (q (q (q (w 0x86229bc28f0a6d 0x96418143ed87da 0x10f621e83a68a87 0x6d2204c4130811) (w 0x9741b5454580da 0x1d603a80ce84bb 0xbfa1efc3df03b9 0x792294c3a70a52)) (q (w 0x894141454783ee 0xb8611682e08507 0x14d2168c2d10a01 0x81c29f45358646) (w 0x13be19284ee8a7f 0xf5a26ec32309b9 0xec400043d78646 0xece1d980008763))) (q (q (w 0x21d6c3ad0001 0xf2c0784001875e 0x3c61e680f0875f 0xe9a10cc3eb0431) (w 0x104c1e043a78892 0x86621a82188783 0x21d6c42f0759 0x102c1d840018846)) (q (w 0xf2e20583ec8763 0x14fa1d9c3e50765 0x80421343cd865e 0xd66197835887cb) (w 0x46a141c24f0505 0x52409f43eb80a2 0x15409fc1e903ca 0xfb626a837e8293)))) (q (q (q (w 0x3321eac3b107a9 0x25c1e6440b8126 0x108e16385208827 0xb261c582c9071d) (w 0xfea213c33b06c1 0x1ec0e0442f8766 0xdc41f64435832a 0x24c151830487db)) (q (w 0xee4064444985b2 0x5341bd44d589b6 0xdac29fc36f0a43 0x138e0be84e28a93) (w 0x137e1ff84df05b5 0xdd61bb83750991 0x89e1d983f1044d 0xb8a1bbc25b0a91))) (q (q (w 0x15c1f543f18546 0x1326127852a87d7 0xdaa21ec2930879 0x294182452b8686) (w 0xe461c8838a8a97 0x8fe1ab823f06a9 0x9721aac40f0669 0x9761a1852b04de)) (q (w 0x702207c055060d 0x89416b454d80a6 0x52602b814885af 0xe421f8c06107e1) (w 0x11404843918676 0xc641104045811e 0x9dc29040918636 0xcda18cc36b06de))))) (q (q (q (q (w 0xb14268431b898a 0xdbc1bc813c89a3 0x8f42a0437986d6 0x9d425b452186a6) (w 0x103c18144b78596 0x78c02981e68607 0xb5e15382d68a83 0x8822a7c0630191)) (q (w 0xc64181427584ea 0x5360a6813c8607 0xc0a2a8c01b016d 0x6041c2455384b6) (w 0x96c25c4181872a 0xf2c2168396872b 0x9be1378518872f 0xe5a1e5c0530609))) (q (q (w 0xb8a0d0c1a10582 0xe72160c2b700fe 0x12f20d0c3a30342 0xadc171439784ae) (w 0x86c10f82f6873b 0xbde0cb81e8843f 0x103e266825b081d 0x14ca216c2b90a95)) (q (w 0x133a25cc055009a 0xb6225ec353048e 0x65c0f244cf854e 0x155e03d80ca8aab) (w 0x592139c273003d 0x2641d9455982ee 0x79c0d281e88ab7 0x157e05381e68abb)))) (q (q (q (w 0xd0c16682c50711 0x46408881668713 0x5940a081668223 0x59e13682608283) (w 0x3da0c7c18f03c5 0x2fa136c1fb03f2 0x14fa023c0bb008e 0x88205dc52b0686)) (q (w 0xd0c1c48521048e 0x7d40f980f6817f 0x7440e980f683eb 0x14ae11582208a43) (w 0x11ca29fc329090d 0xb7c269456181be 0x134e03e851a85bf 0xc2418382c704e9))) (q (q (w 0x9d614682890476 0x59e14681670515 0xb1e14584d105c9 0xb9c171823d0461) (w 0x1346159838e8463 0x70a281c1430a05 0xc9425545638216 0x342269c53f09a6)) (q (w 0x1f4191853f0866 0xc9419184d30952 0x1f406744d38a7e 0xd5c08e810c8a7f) (w 0x5341b5410d86a6 0x1f4065411d86de 0xd4e111834e829b 0x14ca2b2c3d302b9))))))) (q (q (q (q (q (q (w 0xb1e1168431058e 0xdea16fc2c505bd 0x2ac285415382a6 0xdde1bc83768863) (w 0x7fc0bf81ed03b5 0xdb4138836e83db 0xa4019844e84e3 0x11f401284528053)) (q (w 0x1b416c40298052 0xdb40a981e686df 0x143c1d3415384e2 0xf461d883d086f3) (w 0x6a61c582c90351 0xc22285c0a901a1 0x8fc117450f80ae 0x13ae04084ea845f))) (q (q (w 0x13ac2b3c1ff092d 0x106419f44eb893e 0x536054814c8ad3 0x97e184852504bd) (w 0x13ae27582130299 0x11da1ebc30d07ad 0x124a23bc30d062e 0x81c24b456b867a)) (q (w 0x15be270856d890e 0xcda2b8c0a90199 0x93c18045738526 0x15de09683628aeb) (w 0x13022bcc30d0901 0x702123c247047a 0x3b4010457b8352 0x86c1208041007a)))) (q (q (q (w 0xcf426584448043 0x9060b88162807b 0x132e25582ef08e1 0x15f60e1804f037d) (w 0x204274805505c5 0x121c040c2e90996 0x1d2274c5670406 0x13a424b807581ca)) (q (w 0x4dc0b141ff83fe 0x80c0ff848689d3 0x86c13084ba83ff 0x35606a854e84c3) (w 0x12ee185830508ed 0x133a197c32f06dd 0xcb4141432b8656 0xb5e19682d68507))) (q (q (w 0x10f21b7c3270ae5 0xcb42644327864e 0x132628284ee887b 0xd32267c30b0609) (w 0x96c13a44ef867a 0x7340e580f68a0b 0x15ce03d81888a9f 0x13ac0e080570461)) (q (w 0x27604e85568aff 0x16060b382610465 0x121a275c4eb0a99 0x15342ab45838406) (w 0x160c2b3854d80f6 0x155c0de80ce8aaf 0x6f62c1856702ca 0x39c2abc29d08b5))))) (q (q (q (q (w 0x153c2b94585837a 0x9842a7c13701ee 0x13ac05581050466 0x42c0b1807b01a2) (w 0x59a130c56702ca 0x34405582610a9e 0x594082816300f6 0x1ec2bf42618ace)) (q (w 0xb5c21984c889d7 0x12c425384b5044a 0x98419c840d07fa 0x7fc0b285670216) (w 0x16141d281bd01a6 0x7fc109843483ff 0x13ac25581bd0ace 0x9842b381650216))) (q (q (w 0x33a0dec203090e 0x38c05041ff80f6 0x8040de84888407 0xdb4138837a837b) (w 0x8be11783568403 0x160c0de8215019d 0x6f62b3858300f6 0x792130c4f901ed)) (q (w 0x61c07b4271809a 0x2bc28781e4830f 0xb9c11e851885af 0x5441b6433985c6) (w 0x1fc0e041518402 0xdb615184ce86af 0x8820dac1830369 0x3fc24642298452)))) (q (q (q (w 0x18c23343a58946 0x37422543fd80da 0x19424740dd81be 0xe9a06fc3fd08c2) (w 0xce418243fd8aca 0x111219cc2b30a4a 0x542814433837a 0x6f41ef443582ba)) (q (w 0x118602782e287bf 0x58a233c13b0231 0x9e41bd415182a2 0x44c0cf80f084f3) (w 0xdee1668398833f 0x2e405b801d0639 0xe661048486803b 0x15da037c06f019d))) (q (q (w 0x6ec0b040cf86e2 0x15c23041bb83c6 0x123e26983bc88c3 0xfba0a8c13b02a1) (w 0xcfa187c313061e 0xae428644c9882e 0x13ae0f58216899f 0xcda1b1c42106c5)) (q (w 0x27c1d54503861a 0x4be04c812e813f 0xeae1b883630865 0x712281c29d0a05) (w 0x4416180030472 0xcd419b83a104d2 0x10dc05980b10192 0xf741e083b90822)))))) (q (q (q (q (q (w 0x25418b81dd07c2 0x4619481bd03e2 0x6e2058c29d06fd 0xe441cf40b3818e) (w 0x4bc1d741f18aee 0x2cc0f780fd01f6 0xf640f081db03da 0x3ee0de83a70776)) (q (w 0x3f60de812d06f1 0x4be017802b0761 0x3c20f6c0df08fd 0xd0c11740f1825e) (w 0x86420182f083df 0x8be19e83aa8433 0xd9a134c4e309a9 0xb0e19e8441083e))) (q (q (w 0x22a178c1bd0779 0xf540c24379848a 0xe4618684ae830b 0xe821cfc1650911) (w 0x5cc0b143a1861a 0xa74149845282e7 0xebe14e83368757 0x117a1e0c02508b5)) (q (w 0xb4e16980df00ce 0x135420482d505fd 0x115216ac52709b6 0xc441f743d5861a) (w 0x26c16a4311862a 0xc5601283d485ab 0x1242084c1090af9 0xb521eac4a900da)))) (q (q (q (w 0x12ca1eec4af061a 0x641294147828e 0xf7e0c183de8033 0x12921f0c0490119) (w 0x3fc277440386e2 0x35c06d844c88a7 0x11fc2b0844e88ff 0x12a606b853088ff)) (q (w 0x1172277c0250895 0x129a287c0d901ae 0x26c24f45198066 0x11322a7c4af0a4b) (w 0x37606e845d01c2 0x11d22b0c31708f1 0xcc2504475862e 0xcdc14984a68acb))) (q (q (w 0x36c070845e8acf 0x113c06c844a81c3 0x5e410b40e181c2 0xffc224444f81da) (w 0x1126032844309aa 0x131c14784df0885 0x149c185844888bf 0xe64224c2ef01b2)) (q (w 0x36426e856489bf 0xe6426f845f05de 0x117e03282ef01b2 0x131a26fc109068d) (w 0x13c0e145658526 0x113a2b9c10f0736 0x1fc255444f83f6 0xb922bfc45f0afb))))) (q (q (q (q (w 0xd0c08d4583897a 0xb1c1a245858af6 0x1fc0ca857b0b0a 0x146422f81570956) (w 0x127c00884788af7 0x131418a83348b0b 0x13161498474862b 0xb822c1c22d0b05)) (q (w 0x12f611684bd00a2 0x8ba1bbc25b06ed 0x12d425884b3028e 0x26c1eb4147893e) (w 0xb1425f8523095e 0x14cc11682a305ca 0x3640418033094e 0xb94116851887af))) (q (q (w 0x15fc24f83d705d2 0x14621ebc45f0956 0x15ec1eb83490b06 0xf5e2bf845f0956) (w 0x2e22c3c565094d 0x14c02481c30416 0x11dc076811b021e 0x55c293830b062a)) (q (w 0xfac1e5811a821f 0x364293830b021e 0x55c1eb857f0732 0xba41f582e2821f) (w 0x12ac2bf83d7021e 0x802087c45f02ae 0x4240a3813d827a 0x43c07981cd09be)))) (q (q (q (w 0x1502087c57b02ae 0x12fc105828506d2 0xb941a482c509f6 0x12ac11685830a66) (w 0x117c04185190afa 0x46a142c10f0af6 0xa14255807f0326 0x43e087845f02ae)) (q (w 0x46e0fb80ed042d 0xbe2142c22d05c9 0xb1617182e7047a 0x121a17cc0ed0171) (w 0xc56238810f821e 0x10dc20f817d03e1 0x7ac1de844101fa 0x7f410b41f1842e))) (q (q (w 0xda626b831483fb 0x6221e5c1fb01ed 0x35c23c418980e2 0xf1420283e487af) (w 0x113c0c480f6878b 0x9a2084c1090782 0x127c23c8585012a 0xc54084847901ae)) (q (w 0x43c27741098732 0x62e0c580f684d3 0x138c254439b8736 0x46287845d0022) (w 0xf9623c80d70b09 0x3d4079817b03f9 0xd1c227813c81e7 0x3d4079857281eb)))))))) (q (q (q (q (q (q (q (w 0x55c18a80ef06d2 0x7c2079c3c10212 0x3b41cd837102f6 0xe640ab8269089e) (w 0x43c079846d08c6 0x2541e240f58212 0x11ba008c45d0022 0x4b400880f5045e)) (q (w 0x43c231846d08d6 0x4626b810901e6 0x4240798157028d 0x11c2008c4870022) (w 0x460878011039e 0x3ce253802708b5 0xc540e784fd0021 0x3d62ab84c68023))) (q (q (w 0x85a084c2590605 0x116a087c1f701d6 0xa7422640b18162 0xa3c14583aa827b) (w 0x131c223813c828f 0x7c60de849e827b 0x27600880e30139 0x37400880810279)) (q (w 0x1532040c1f1013a 0x1d4040801101ce 0x20610980758022 0x132c24f81bd0279) (w 0x1d40e7809d01ba 0x1d6040801109e2 0x4403a80e703fd 0xfc122800e80eb)))) (q (q (q (w 0x55413c400f8076 0xfe0d982d28077 0x77a040c1bd03b9 0x6f40ed409d837a) (w 0x55619484a8827b 0x3520edc04f04e1 0xc8c28140d5840e 0x8611d802083bb)) (q (w 0x10ea0efc1bd03c1 0xc941d741e1837a 0x2ce10480b283fb 0x15120dac1bd0369) (w 0xcb42ba41ff840e 0x34403d8010840f 0x4403a80a90022 0x1d603285308023))) (q (q (w 0x1352104c1f70abd 0x7d424f81bd012a 0x11e4238848700ca 0x7ec13040658956) (w 0x1d4243409583f2 0x12ac238849f08f2 0x7e60b884e880eb 0x6fa11dc4bd0b05)) (q (w 0x48c09e4245820a 0x8c1d9413d83d6 0x5540fe806b0622 0x11e4243845b05da) (w 0x502011c4ab093e 0x44244406b81f2 0x5060c983568023 0x83c10981db09f5))))) (q (q (q (q (w 0x912130c57102ab 0x11fc0ed80650326 0x196008826109fa 0x5dc0b2810503e9) (w 0x5540328177042e 0x78a032c4fb0022 0x5d40c381bf02be 0x1940fb821702e2)) (q (w 0x3da032c01102aa 0x73410581bb026a 0x1940aac1cb0422 0x440aa81410022) (w 0x12cc1b880b080cb 0x8040f88445076e 0x5a40e1814182be 0x194008817702e2))) (q (q (w 0x6fa0aac04f068e 0x5c40b481550282 0xd1c032801102ee 0x5d40b8818a8283) (w 0x11fc02680b882ab 0x131c199830b00f6 0x88c1c68147035e 0x104416c82db0546)) (q (w 0x1ee03084db0802 0x2c41c0835b06e9 0x1ec1db82eb05da 0x116c0de829d0866) (w 0x3dc0cc84b1093e 0x19425581550382 0x5dc0b8821502d2 0x1ee0a0801102ea)))) (q (q (q (w 0x50403d815506ad 0x3ac2b0407b8022 0x116c19081fd0996 0x7c406984db0822) (w 0xba423040b18956 0x34c24f81bd01ea 0x19403d82170162 0x39c1f284868283)) (q (w 0x85c0be814101da 0x2c20a0c06500f6 0x19403d821706ae 0xf2403a40b18282) (w 0x13425d8335082a 0x3bc1ab84cb00a2 0x70405880ed01ce 0x85c06980650282))) (q (q (w 0x9b4011407580f6 0x136c20680f50772 0x127c2a682f1037a 0x11fa011c4f9041e) (w 0x13e4011854d04da 0x4403a820f00ca 0xc6c04a85608047 0x127c22d81bd053a)) (q (w 0x1ee008807500ca 0x1e40e1810504d9 0x13c403d847f01c2 0x1d410780110046) (w 0xa2c01082328047 0x161c263828f0852 0x702010c49f037a 0x84174807107c2)))))) (q (q (q (q (q (w 0x121c1ee844908e2 0x19424f854d037a 0x4403a820d041e 0x8ba010c4ab0046) (w 0x8e0b184b30246 0x69407b81fb07c9 0x194243835702fa 0x594082820f09e2)) (q (w 0x4403a820d0042 0x11e40c483ca8043 0x121c06c80d708e2 0x1d410784f90a9a) (w 0x158a010c0210022 0x4408581bf009e 0xb3416240218042 0xb040ca807f071a))) (q (q (w 0x8c2584071856e 0x3a011c4e9096a 0x42007c1630296 0x72c07b82110046) (w 0x19424f8021039a 0x1394007845a8047 0x11c426583bd081a 0x3dc0de802300e2)) (q (w 0x72c0328011093e 0x7340e782130422 0x84400884f30042 0xa84143400f8042) (w 0xa8c18583548023 0x222010c309060e 0x2da011c05b01d2 0x1541c7406581d2)))) (q (q (q (w 0x108c18e407180a6 0xfe01f81ec80eb 0xbfa03cc07d0739 0x144a03dc4d30136) (w 0x10dc1b2820703ae 0x136c1de84210812 0x134c1b881bd0866 0x86c10e831c80ff)) (q (w 0xd0c13b80748113 0x93c03f407584ba 0x12bc18584a70966 0x256205848680ff) (w 0x14f4151807b05fe 0x129c1b780d309a6 0x110426d84070822 0x1d404481bd0616))) (q (q (w 0x1d625784d300fe 0xba425381bd064d 0x11f203ac30b00ea 0x25c06a407b8526) (w 0x11c423c8487092e 0x3fc228407f89a6 0x134c18d408988ae 0x2c60cb813e812f)) (q (w 0x127c0fb80a30aa9 0x43a03ac31f00ea 0x134c29440d583a6 0x32626980c881d3) (w 0xc0207ac4d30669 0x134c17f410589a6 0x43e26982fc8217 0xcca0a0c4d3066d))))) (q (q (q (q (w 0x134c16d414789a6 0x55626982dc8297 0x149a0afc4d305b1 0x134c1f3417189a6) (w 0x62626983a6830f 0x11020c5c4d30885 0x134c26d419389a6 0x6662698444832b)) (q (w 0x13520d2c4d303bd 0x134c26341af89a6 0xf6269803c8377 0xfb207ec4d301f9) (w 0x134c07d41bf89a6 0x70626982c281f7 0xb520e1c4d307f9 0x134c0f041cb89a6))) (q (q (w 0x73e2698566839b 0x3a0efc4d307bd 0x134c2b2400f89a6 0x78e269837c83c3) (w 0x52a010c4d30041 0xfc23d41ed8802 0x9ac1bf403f81be 0xa5420684250282)) (q (w 0x71615e81c481bf 0x10e04584b70085 0x7c6121823d0a45 0x42a0fdc2a701d1) (w 0x4dc0b9410b854e 0x5ce03681ae826f 0x9020f3c1f703cd 0x10840cc41fd826a)))) (q (q (q (w 0xdc4247852e8403 0xa2c12a852a840f 0x502106c29f0512 0xfdc0ca4211853a) (w 0x86e18680968427 0x8be17582ed07dd 0x25a109c2130505 0x7b40ca4233862e)) (q (w 0xf1a120c22503db 0x9ba121c2970536 0x8f6144828b047a 0xd9a122c4010329) (w 0x14ec0c442018402 0x6960c181a4849f 0x52c0aa82bb0555 0x2a40ed80d08297))) (q (q (w 0x976177844a84ab 0xffc0b8836d02bd 0x15e404b42618316 0x72e18681ca84d3) (w 0xf8a135c24b06c1 0x83c0ed426f8152 0x127c28581b30ade 0x125a0d9c487037a)) (q (w 0x6ce0d98271801e 0x6cc060800f0ad9 0x5ec0e982168367 0x81426c427781de) (w 0x6f60de81e284f3 0x78e23480630921 0x11f4250809b0931 0xadc0cb838e8507))))))) (q (q (q (q (q (q (w 0x9a62b682688513 0xa6e0e784110329 0x120a011c0730045 0xd3214ec49300da) (w 0x1c208bc1170226 0xbcc17142a18686 0x15ac24a42ad855a 0x63e0f9818e857b)) (q (w 0x91e1c482470441 0xac615880910a95 0xee139803b06d5 0x144212bc2570239) (w 0x552139c051009a 0xabc0d34155848a 0xd720d3c0710572 0x1322090c2490242))) (q (q (w 0x9260968279025e 0x9240b5816d01e1 0x39c06640cf819e 0x92613f81ba81e3) (w 0x8a20a5c3fb0295 0x4b407d4229853e 0x60c0bf80ce81f7 0x66407d83d30842)) (q (w 0x134425a40cf8312 0x121c06d845a81f7 0xa7e15384aa84ff 0x442160c38f0969) (w 0x125a088c34b001e 0x12e421f84ab02e6 0x121c1eb81110962 0x13402980a90146)))) (q (q (q (w 0x3da026c1b30126 0x4462a0855d029e 0x442026c119009a 0x5dc22d414f8232) (w 0xb0e17b84b482e7 0xe2c16485010aa9 0x93a162c19700e2 0x8140d2818302b6)) (q (w 0x93e15984b4840b 0x12d20c8c1910969 0xe3425a42b38716 0xb361a184b48593) (w 0xd220cbc1970969 0xae425a42d38706 0xade15b84b48573 0xd1a16ac5150969))) (q (q (w 0xabc25a42d98706 0xb6e26084b4855f 0x12d216ec42d0969 0x2fc25a40bb8176) (w 0xbc62aa84b4817f 0x12d20d4c1a90969 0xce425a42f38a3e 0xbf626784b485ef)) (q (w 0x12d2038c0710969 0x1e425a407580ea 0x2c605884b480f3 0xdea17fc4f50969) (w 0xa2425a43018706 0x63e0c784b48513 0x12d2150c2a10969 0xab425a4247848e))))) (q (q (q (q (w 0x69e0d384b4855b 0x12d20f7c1ef0969 0x6ac02f42c5858a 0x16404282cf016a) (w 0x65c17882b705c6 0xd8a02cc07d029a 0x129402fc199067a 0xcaa03ec1b30946)) (q (w 0x30c1024085848a 0x13c17b40b5818a 0x1372038c0fb00e2 0x12405c40fb8366) (w 0x214257414d83ca 0x8542b8406780ce 0x41c0fa8254810b 0x17a042c08502ca))) (q (q (w 0x36c22a41ab86e2 0x816169823a83eb 0x2da0d1c1a30351 0xb1c255421580ba) (w 0xaec21782aa848b 0xc4112824102aa 0xa12120c1af0026 0xb2212ac2e100a2)) (q (w 0x29405c428585a2 0xb3403840b98122 0x4ec23381108557 0xaee12d82d48223) (w 0x12aa0afc1c502bd 0x716111822d06b2 0xb1e2558061058d 0x14b20ddc1b30375)))) (q (q (q (w 0x9240f642c98366 0x4041d842498366 0x1b40ff81b9033e 0x4f410b41018366) (w 0x6cc0b8413d82c2 0x5c603982e282c3 0x3220aec1b302b9 0x6cc0db40c98366)) (q (w 0x6e60d981b8836f 0x123a0c3c1b3030d 0x6cc19341ff8366 0x6260d98188859f) (w 0x64a0c5c1b30315 0x6cc0ca41938366 0x6660d98198832b 0x6ba168c1b30879))) (q (q (w 0x6cc01e41af8366 0x25e0d98096807b 0x6fa16ac1b30869 0x6cc0e041bf8366) (w 0x70e0d981c28383 0x3a20f0c1b303c1 0x6cc0fd40e98366 0x81e0d9820683f7)) (q (w 0x8ca100c1b30401 0x6cc10942338366 0x9860d982608427 0x72a0f6c1b303d9) (w 0x6cc14d41cb8366 0x33e0d980ce8537 0x5520d5c1b30355 0x6cc10d41558366)))))) (q (q (q (q (q (w 0x17e0d9805e8437 0x902033c1b300cd 0xa3c0df41b38366 0x9061088450837f) (w 0x6ba170c23308e5 0x7fc206430380da 0xc1612783048623 0xb3e234830d059d)) (q (w 0x5dc070820301b9 0x6a616681a881bb 0x644029855101ed 0xcac19881fa8407) (w 0x121a062c0c50186 0x14fa0fdc47101b2 0x125a18ac1fb01a6 0xfa205ac00f016a))) (q (q (w 0x2040e681250256 0x8a040c1890776 0x49618a800903a6 0xb8a095c0b50911) (w 0x1940218055010e 0x16c07b801b008e 0xc5410b81d100e6 0x494136812501a6)) (q (w 0xc0411e80748037 0x11c05b80530362 0x2c01b80390172 0x1740398023011a) (w 0x34c18a80f703a2 0x6e00d8179024a 0x6a011c2a30581 0x35c23c812504da)))) (q (q (q (w 0x11fa00dc27f090e 0x1dc00d4037814a 0xb9a00dc0d3062a 0x3a201cc2e505be) (w 0x982021c1af07e2 0x1ac0dc40478126 0x6e2029c18907b2 0x44c0ae405d8306)) (q (w 0x7f42444065822a 0x1ce09a848880d7 0x57a03ac1110911 0x8d4003801304ca) (w 0x7b40d781610802 0xd82003c1bb032a 0xec41e740778502 0x1b402e40878206))) (q (q (w 0x12cc149821280bb 0x2e625384af0962 0x125a081c2d1094d 0x6cc253411180da) (w 0x5f401141158962 0xecc20c402382aa 0x9f408241258682 0x91209ac30d012e)) (q (w 0x5020aec06100da 0x4ca0afc2910626 0x57c117413387a2 0x6bc018840d0ab6) (w 0xaba0afc24903fe 0x420bcc2cd0542 0x1b40af40118456 0x24c18241b1892e))))) (q (q (q (q (w 0x6ce0b081af0616 0x6ba0e6c2f70955 0x1840d94047808e 0x8b412782e905ce) (w 0x26c09a41b384aa 0x73209ac1950812 0x8a20e6c06100da 0x18c1cb846b055a)) (q (w 0x746030849308ae 0xc3407d82e90085 0x32404980208087 0xb41d9814a8043) (w 0xc1a016c4010062 0x44c04340318632 0x44e0de84ae810f 0x44c24d8525035d))) (q (q (w 0x74e09a84ae8297 0x74c25082830085 0x12820e9c49f0182 0x1b424f81bd02be) (w 0x122a0afc1d30956 0x57c248848d026a 0x5dc0794135801e 0x12240d2812302c6)) (q (w 0x57e24f8033018e 0x6e407c817302c9 0xcc1da80270912 0x57c24f81830316) (w 0xba40f04027894e 0x9c09a806105e6 0x5820afc06d0956 0xba40af80a508ea)))) (q (q (q (w 0x1b425582f705e6 0x57e09a802700c2 0x6f612782ab04bd 0x24c0de81b10955) (w 0x127c09a800f035e 0x9e253815f004e 0x60c0da80870371 0x3c0138496810f)) (q (w 0x6ea09ac15d004f 0xba40aec28b051e 0x52a0afc255045a 0x141c102414b826a) (w 0x5720d8c027045a 0x60c24f415d838a 0x6bc049850500a6 0x14e09a814b004e))) (q (q (w 0x4bc0ce83db0391 0x6d409680fd00ca 0x12ac24f82ef0306 0x24c28284b302ba) (w 0x6240d783b507a6 0x52c0d880270316 0x9c40298489026a 0x92c21384b280a7)) (q (w 0x24c13a8505034e 0x9c0c981af083e 0x9c4255806d00a6 0x9c02981b280cb) (w 0x12ac036811300ca 0x9c0af849f04e2 0x8041d98568804f 0x8ac0064053825a))))))))) (q (q (q (q (q (q (q (q (w 0x6a410582db0406 0x22c0468121023e 0x91a006c05b01d6 0x13c160405b843e) (w 0x2d4013406580a2 0x12c1bc408b893e 0x44288852301c2 0x244052822b03e2)) (q (w 0x46139825b01a6 0x3e409e817704fd 0xed41dd81c700ba 0x60c0c58189030e) (w 0x125c03680d30182 0x127c00d84ab001e 0x22e0458489004e 0x296106821d0561))) (q (q (w 0x1162075c3d7004d 0x44184833b04d6 0x36c15c81a705ba 0x107c07580a5006e) (w 0x22c01380c10326 0x714131822e806f 0x92c19f828d0aee 0x4bc1d98053082e)) (q (w 0xbc0c9841f0696 0x26c0fa40538056 0x12ac02984b2814b 0x12ba029c4970036) (w 0x95c05d824b0a6a 0x30c16681950812 0x9c007848900a6 0x8a029c0370116)))) (q (q (q (w 0x59c0dc822306a2 0xed40bb816501f2 0x1b4060827f0316 0x6c255800f092e) (w 0xdc0458053004e 0x85c0d682b28047 0x41c07b81a30322 0xb340bb8165026e)) (q (w 0x384006847e806f 0xb34032805b006e 0x34c06080530046 0x3604580270036) (w 0x125c24480cf0965 0x1440474023801e 0x6dc0be81c70582 0x8fc00580f90372))) (q (q (w 0xb3412c80bf0442 0xa406c8465023a 0x1b406980c10066 0x62c1da82cd0912) (w 0x5e424b801b0956 0x22c011800d004e 0x92c08e400b801e 0x65420482cd0a6a)) (q (w 0x9c06180330942 0x22c0118489001a 0x3e409e400b8016 0xed40c381b9038e) (w 0xde0c483bb0316 0x5a40bb83ab0a2d 0x2740e384ea80a7 0x58c07c8123036e))))) (q (q (q (q (w 0xed403680d302ca 0x12ac0c483bb0316 0x19600784970036 0x7fc21280530186) (w 0x2c00680270966 0xcbc04684ca8017 0xbfc15180510096 0x6e40db817d038e)) (q (w 0x6540c58401076a 0x2c02d81ef01f2 0x3c24b806d01a6 0x22c013801b0956) (w 0x2ca005c49f001a 0x5ac1f4400d89fe 0x10c255402782da 0x12c2025c4910396))) (q (q (w 0xafc15440518016 0xcf4029c387070a 0x1a42ad83fb00a2 0x26c0c5842b00da) (w 0x4a402f405b8306 0xcf41c2819f06e6 0x6e400283b1010e 0xed40ab805b036a)) (q (w 0x60c04c818b0856 0x25c14a81a0800b 0xd9412583070616 0x64c20f81ff086e) (w 0x404103405b86e2 0x16c0ec81d70252 0xbb404c818b076a 0x12cc049806d04c2)))) (q (q (q (w 0x1403884ab00a2 0x9c401184b3068a 0x12c2002c54f0016 0x41fc8053067a) (w 0x1c40c181a50262 0x12ac0c5842b05f6 0x14e02184ac8003 0xc3c1b782110069)) (q (w 0xd61d683b3077e 0xd400b801506c9 0x109420683710532 0x12cc0c9841f03fe) (w 0x14c0d7806902ae 0x6bc25580690002 0x12cc1a28005079a 0x9c40ca83b90046))) (q (q (w 0x92c0e040018016 0xa8c08083090252 0x60c19e8387070a 0x3c24b801b0956) (w 0x10ac0d380990126 0x12cc1a2818b076a 0x153c028800b0002 0x694284805c800b)) (q (w 0x19200bc18b076a 0x1401ac0db02e6 0x3ca000c0230002 0x31c0dc80f90ab2) (w 0x96c0c1818b076a 0x2c16c80930062 0x3c24b854f0002 0xc14185829a800b)))))) (q (q (q (q (q (w 0x141408a40238576 0x2c01184ab00da 0x1404d80930a9e 0x1600784970002) (w 0x69400a81430265 0x6bc138800303be 0x41af8157000a 0xc2c2668230802b)) (q (w 0x93c17982e902c2 0x8c08884aa8047 0x3c00a81af00c2 0x5600080050016) (w 0x1b42558043095d 0x12c00281af002a 0x1600a8005001e 0x5601983a50371))) (q (q (w 0x122400083770a31 0x8e00582d9000a 0x1224007809b0019 0x60c005818b076a) (w 0x37c1298534801b 0x5641d683f5095e 0x6bc0d280690056 0xd7c011800d0066)) (q (w 0x10240ff84890002 0x9e2006c005032a 0x128c011c1d9004e 0xcc0178505002a) (w 0xed40498099039a 0x560c483d30316 0x13342a182f508c9 0x93c17481610616)))) (q (q (q (w 0x18403184ab05e6 0x5401981af079a 0x8a00ac1950772 0x13fc06381b9005e) (w 0x3c04d8099093a 0x6241e9818b076a 0x3fc1a940238016 0x49428c81d10072)) (q (w 0x184034802b0956 0x8c01281af079a 0xd7c007800d002a 0x6541dc84890002) (w 0x2c002818b0836 0x7c10a400584e2 0x37423f826d01ee 0xdc069817502ee))) (q (q (w 0x7e4007849701a6 0x340498016801b 0x12ac03680c10212 0x125c0c182d90036) (w 0xb2006c12b001e 0x12ac03684a7044a 0x65400784970036 0x96c1d440158962)) (q (w 0x3417d801b002a 0x36000800b000a 0x29200ac0c30009 0x122400b803702ee) (w 0x1b40698183016a 0x6c00684970956 0xb52006c00f000a 0x45c04083e9028a))))) (q (q (q (q (w 0x6e40db817f024a 0xbc01584b101fe 0x3400a80350912 0x6241da841b07a6) (w 0x2c000835f0316 0x125c00d84ab00da 0x624f8005001e 0x612002c0c70085)) (q (w 0xa94074400b8336 0x14d41868299049a 0x10240ff842506e2 0x2c0db400d832a) (w 0x4c07f802f0372 0x2e1e483d90192 0x121a009c0010129 0x14dc10d40158002))) (q (q (w 0x5200bc4810a6a 0x102400b401f8a3a 0x4c00f84e1032a 0x9cc06540018002) (w 0x77404440138156 0x7e1748078802f 0x540e780a10ac1 0x8e00081950822)) (q (w 0x9e007807b04d1 0x6542088391039d 0x60008023005b 0x8e17482550961) (w 0x38c23c85570465 0x6000801501ce 0x3d40dd839508ed 0x132a018c1950822)))) (q (q (q (w 0x4ec24440238046 0xde0ba8488806b 0x122201cc1070911 0x55c0a440438232) (w 0x1460ab810c8097 0x2c202dc157027d 0x544244405d82ae 0x1960a7848880bf)) (q (w 0x1222026c04d0911 0x6c2554069810a 0x20606984e080f3 0x1192000c0150002) (w 0xbbc0334015859e 0x2160ad81b880cf 0x25a008c011081d 0x754000408788ee))) (q (q (w 0x416c805e8113 0x63c02180f68117 0x22c000803500d6 0x1ae03a80008087) (w 0x48c03ac1ab0961 0x35c243408d8966 0x204ac479011f 0x824000404d809a)) (q (w 0x129c2b0836e8133 0x13404c8479011e 0x10c04681ff081a 0x2660c68000811f) (w 0x204dc1f30001 0xd4000409d8272 0x2860cb8000806b 0x2052c0af0001))))))) (q (q (q (q (q (q (w 0x2b400040a7814e 0x2a605480008157 0x2056c1f70001 0x79400040a38146) (w 0x2c60f48000815f 0x2039c0730001 0x1434000404b8096 0x2ee1618000816b)) (q (w 0x205fc1530001 0x76c00040c185e2 0x3262a080008187 0x2065c2d70001) (w 0x46c00040cf85fa 0x35606a800081b3 0x204fc09f0001 0x174000405b80b6))) (q (q (w 0x36e0f3800080bb 0x206ec5470001 0x17c00040df8512 0x386162800080bf) (w 0x2032c0650001 0x16400040e3829a 0x39e137800080b3 0x2034c0690001)) (q (w 0x2240054001856a 0x2261a281a68017 0x12ca047c08f0086 0x17c04640e980ea) (w 0x6ac249405f85b2 0x3ae02f8064811b 0xd1404780df0b01 0x3ce03280eb006a)))) (q (q (q (w 0x3d6079808f0059 0xd407a80b900f1 0x3ac05d80f3011e 0x944006829c8177) (w 0x37c1b284ab07aa 0x48c0d7800306e2 0xd40cc8421068a 0x2ec049808f090e)) (q (w 0x3601a84b300be 0x3400d80350b01 0xb4006c04d011e 0x10c05c401b811e) (w 0x23c006801b00f2 0x6e201807c801b 0x132a006c00f0019 0x184055826101ca))) (q (q (w 0x2ac25580d1019a 0x2ac261800d01ce 0x22c2c04035801a 0xb400680e7006a) (w 0x39c2c0404d806a 0x19c037801480bf 0x34c02f84ab092e 0x40a00ac0e70116)) (q (w 0x542578331054e 0x13402f84b30956 0x3401a80e70116 0x2ac0358088802b) (w 0x17a00ac00d002a 0xb400680150086 0x132c0b04015802a 0x342618014806b))))) (q (q (q (q (w 0x36007800d0152 0x5624181ab0909 0x6ba021c08d0929 0xdc1cf40038006) (w 0x26c01bc0f70072 0xe6057800d00e6 0x125c153806d02a9 0x2c2026c4ab095e)) (q (w 0x26401b40398072 0x194006803900e6 0xae414280ce806f 0x121c18184968073) (w 0x196052803680bf 0x12aa033c0a30129 0xdc04984b900be 0x194016405f801a))) (q (q (w 0x3c01b806700be 0xb4034800c805b 0xb603f84ae801b 0x148400480ef0089) (w 0x35c01882e9005a 0xee404e80f7090e 0x2b423c80ad032a 0x43a004c2d90aa6)) (q (w 0x12bc1258461053e 0x7418583190596 0x102416c80ed05f2 0xb40578049032a) (w 0x3dc13b81950772 0xb642a98009013a 0xe4c13382188013 0xe8c11c80830826)))) (q (q (q (w 0xb425783a10482 0x11fc23b80870062 0x2b423c8411090e 0x7fc21b81950772) (w 0x2cc082401d83d6 0x904257824b002e 0x34c1858319090e 0x104420480b7017a)) (q (w 0x5f40c583b5032a 0x5c27f402d815e 0x70c0b7845a802f 0xb64016847f002e) (w 0x2bc02481950822 0x154c004803b003a 0x3a409182d9013a 0x8ca004c123001a))) (q (q (w 0x35c23c829b098a 0x6a00bc479090e 0x51a00dc0150066 0x8c414784cb0622) (w 0x47c02b830b0082 0x36406e80c301c6 0x5ec05680ed01aa 0x5c014809d01ee)) (q (w 0x2400d800d0012 0x2fa004c123001a 0x12ca00bc00905b2 0x7fc21b801b8a26) (w 0x2d4185801a803b 0x7ac02581ff086e 0x11dc00e401b801a 0x36c064801b03d6)))))) (q (q (q (q (q (w 0x2ba004c009002e 0x26004809b0132 0x5e2a4824b0a69 0x15417182e90061) (w 0xf3425584a70146 0xee40d780610066 0x340048093032a 0xe5c00b84908037)) (q (w 0x6c24684510aa6 0x6540198409004a 0x34004809305b2 0x2940294017890e) (w 0x6541dc83cd0956 0xd6c093401b8126 0xcf422980750302 0xc0cc841d0966))) (q (q (w 0x6c049818b0856 0xe0068009002e 0x92c0ac81bf050d 0x664210801506c2) (w 0x121401e822309ee 0xc24180ff002e 0x1dc23e4015801a 0x13dc0cc8421002a)) (q (w 0x3fc00b8485007a 0xe00680030906 0xdfc1258539069d 0xdc41b0815b02b2) (w 0x106c0ff84250086 0xaf40c9841f0316 0xcc24684950926 0x3400b800308f6)))) (q (q (q (w 0x6bc1e682c68007 0x3200ac1890792 0x6e24380178a32 0x2b407680a701c5) (w 0xdbc01382e10616 0x654208847d00f6 0x7600680170052 0x9612a82e902b9)) (q (w 0x1c0268237044d 0x141401280078956 0xd2c00a8093018e 0x74017802b04f6) (w 0xd92012c003001a 0x16c125817d010a 0x6241ec800d04ea 0xdc40038193083e))) (q (q (w 0xbc015827b0696 0x5406384b30126 0x7401282d30476 0x502001c00d0006) (w 0x121a003c561072a 0xe00784970006 0x44001401587ae 0x4416980508023)) (q (w 0x2b407180910456 0x34c0068015014e 0x4600b800f0006 0x4400480a707ad) (w 0x12ba004c003001e 0x1e40ca8401018a 0xe24380030012 0x16a004c0d3019a))))) (q (q (q (q (w 0x11e2008c00d009e 0x3c404f83ab0466 0x5600180a90006 0xa000c25b0001) (w 0x4428d401787c6 0x5c05480028023 0x4c10780ca802f 0x64164401384b6)) (q (w 0x90c153810b07e6 0xbbc175829708d2 0x9740ca8409012e 0xd7c255827b0062) (w 0x5c00984ed08ee 0xc04f801501e2 0xd2008c0030022 0x13b400b809f08ee))) (q (q (w 0xc05480110006 0xe00180a90012 0x162004c00b0311 0x140f140118156) (w 0xc16680e0800b 0xd2c011815c8027 0x3c24b84870036 0xf0c2068006802b)) (q (w 0x96c2828021014e 0x3c01f84ab0036 0x3ec25640078996 0x1400540178046) (w 0x340008189002e 0x3c00a801b0006 0x62400580168003 0x5400d8003001a)))) (q (q (q (w 0x4003800f007e 0xfc26580468003 0xd1400180710956 0x600780150002) (w 0x5c005806308e1 0xc00681890002 0x32000c0150036 0x121a002c0030012)) (q (w 0x600784970002 0xc000801f02c1 0xc04f801108ee 0x10c427340078002) (w 0x132c0b0830b08ee 0x6000809f000e 0x204000400783f6 0x1b40024001800e))) (q (q (w 0x415b8170800b 0xe406040078006 0x2605280030142 0x4005c0e500dd) (w 0x12e402e40118036 0x560098003001a 0xbb414a83710341 0x12ac259823302c2)) (q (w 0x11e400981930872 0x4400a84770006 0x28c02e40098012 0xc00680130012) (w 0xc417480068013 0xd1406f40078022 0x1e0018009000e 0xc05080a301b9)))))))) (w 0x12c2003c0070007 0x2424b8487000a 0x25400780070956 0x800b0006)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2573322 : (runProg 5 (evenMask 217) (s2573322,get4 s2573322 0) p2573322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h48 h55 h59 h60 h61 h62 h67 h69 h95 h96 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u56 := (R (R (R Z4163 u60 60) u120 120) u124 124)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z406 73)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u63 Z1568 63),Z3722,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z557,(R u7 Z1971 7),Z3971,Z557⟩,⟨Z937,(R Z2300 u61 61),Z937,Z937⟩,⟨Z1239,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z1239,Z1239⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3806,(R (R Z298 u66 66) u69 69)⟩,⟨Z648,Z2044,Z4104,Z648⟩,⟨(R u82 Z1012 82),(R (R Z2379 u112 112) u126 126),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u18 Z1306 18),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R Z404 u71 71),(R u98 Z1829 98),Z3882,(R Z404 u71 71)⟩,⟨Z724,(R u34 Z2131 34),Z724,Z724⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3456,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z512,(R (R Z1903 u69 69) u97 97),Z3923,Z512⟩,⟨(R u48 Z795 48),(R (R Z2217 u111 111) u123 123),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2721 u55 55) u61 61),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1473 u61 61),Z3595,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨Z184,(R u63 Z1573 63),Z3739,Z184⟩,⟨Z612,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z4032 u60 60) u124 124),Z612⟩,⟨Z952,(R (R Z2328 u111 111) u125 125),Z952,Z952⟩,⟨(R u73 Z1264 73),(R (R Z2959 u123 123) u125 125),(R u73 Z1264 73),(R u73 Z1264 73)⟩⟩,⟨⟨(R u7 Z310 7),Z1777,Z3830,(R u7 Z310 7)⟩,⟨(R u73 Z656 73),(R (R Z2086 u9 9) u33 33),Z4114,(R u73 Z656 73)⟩,⟨Z1032,(R u63 (R u48 Z2392 48) 63),Z1032,Z1032⟩,⟨(R u82 Z1329 82),Z3317,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u98 Z1841 98),Z3886,(R u73 (R u65 Z440 65) 73)⟩,⟨Z747,(R u98 Z2151 98),Z747,Z747⟩,⟨(R u82 Z1107 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1420 u32 32) u60 60),Z3467,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩⟩,⟨⟨Z529,(R u34 Z1918 34),Z3930,Z529⟩,⟨Z814,Z2223,Z814,Z814⟩,⟨Z1182,Z2745,Z1182,Z1182⟩,⟨(R (R Z1499 u95 95) u125 125),Z3632,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R u128 (R u96 Z1650 96) 128),Z3762,(R u7 (R u1 Z195 1) 7)⟩,⟨Z617,(R u48 Z2013 48),Z4040,Z617⟩,⟨(R (R Z967 u67 67) u81 81),(R u48 Z2342 48),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u73 Z1271 73),Z2965,(R u73 Z1271 73),(R u73 Z1271 73)⟩⟩,⟨⟨(R u7 Z318 7),(R (R Z1795 u67 67) u97 97),Z3861,(R u7 Z318 7)⟩,⟨Z694,(R u73 Z2097 73),(R (R Z4156 u60 60) u124 124),Z694⟩,⟨Z1043,(R u48 Z2448 48),Z1043,Z1043⟩,⟨Z1337,Z3325,Z1337,Z1337⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1872,Z3901,(R u73 (R u65 Z447 65) 73)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z2160 98),(R (R (R Z776 u71 71) u95 95) u111 111),(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2636,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u96 Z1432 96),Z3524,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨(R u73 Z541 73),(R u98 Z1937 98),(R (R Z3938 u60 60) u124 124),(R u73 Z541 73)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2247 u60 60),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1210 96),(R u62 (R u56 Z2755 56) 62),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u62 Z1510 62),Z3651,(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3774,(R u1 Z212 1)⟩,⟨Z632,(R u56 (R u48 Z2028 48) 56),Z4053,Z632⟩,⟨(R u82 Z997 82),Z2362,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1288,(R (R (R Z3012 u114 114) u124 124) u126 126),Z1288,Z1288⟩⟩,⟨⟨Z398,(R u34 Z1810 34),Z3874,Z398⟩,⟨Z720,(R u73 Z2109 73),Z720,Z720⟩,⟨Z1058,(R (R u48 Z2460 48) u64 64),Z1058,Z1058⟩,⟨(R Z1367 u59 59),Z3337,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨(R u73 Z455 73),Z1886,Z3913,(R u73 Z455 73)⟩,⟨(R u48 Z784 48),(R Z2193 u59 59),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R u7 Z1132 7),(R u56 Z2653 56),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1464,Z3579,Z1464,Z1464⟩⟩,⟨⟨Z548,(R u98 Z1950 98),(R (R Z3959 u60 60) u124 124),Z548⟩,⟨Z917,(R (R Z2275 u112 112) u124 124),Z917,Z917⟩,⟨(R u96 Z1222 96),Z2789,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u96 Z1538 96),Z3703,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u63 Z1569 63),Z3726,(R u7 (R u1 Z99 1) 7)⟩,⟨Z565,(R Z1979 u55 55),Z3975,Z565⟩,⟨(R Z940 u17 17),(R (R Z2323 u111 111) u125 125),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1248,Z2912,Z1248,Z1248⟩⟩,⟨⟨(R u7 Z302 7),Z1746,Z3823,(R u7 Z302 7)⟩,⟨(R u73 Z650 73),Z2064,Z4108,(R u73 Z650 73)⟩,⟨Z1023,(R u63 (R u48 Z2385 48) 63),Z1023,Z1023⟩,⟨(R u82 Z1316 82),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z405,(R u98 Z1836 98),Z3883,Z405⟩,⟨(R u7 Z726 7),(R u34 Z2137 34),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u18 Z1081 18),Z2525,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3460,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z518,(R u34 Z1911 34),Z3924,Z518⟩,⟨(R u96 Z806 96),(R (R Z2219 u111 111) u123 123),(R u96 Z806 96),(R u96 Z806 96)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2722 u55 55) u61 61),(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3596,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z185,(R u128 (R u96 Z1645 96) 128),Z3756,Z185⟩,⟨Z613,(R (R (R Z2009 u71 71) u111 111) u119 119),Z4034,Z613⟩,⟨Z961,Z2329,Z961,Z961⟩,⟨Z1265,(R (R Z2960 u123 123) u125 125),Z1265,Z1265⟩⟩,⟨⟨(R u7 Z314 7),Z1778,Z3837,(R u7 Z314 7)⟩,⟨(R u73 Z657 73),(R (R Z2089 u9 9) u33 33),(R (R Z4122 u60 60) u124 124),(R u73 Z657 73)⟩,⟨Z1037,(R u63 Z2394 63),Z1037,Z1037⟩,⟨(R u82 Z1331 82),Z3318,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1852,Z3895,(R u73 (R u65 Z441 65) 73)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z2154 98),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1108 82),Z2594,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u96 Z1421 96),Z3488,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨Z530,(R u34 Z1922 34),Z3934,Z530⟩,⟨(R u96 Z815 96),(R u48 Z2224 48),(R u96 Z815 96),(R u96 Z815 96)⟩,⟨(R u56 Z1186 56),(R (R Z2747 u119 119) u125 125),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z1500,Z3633,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R u128 (R u96 Z1651 96) 128),Z3763,(R u7 (R u1 Z205 1) 7)⟩,⟨Z618,(R u56 (R u48 Z2019 48) 56),Z4044,Z618⟩,⟨(R u18 Z972 18),(R u62 (R u48 Z2343 48) 62),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u73 Z1273 73),(R u62 Z2971 62),(R u73 Z1273 73),(R u73 Z1273 73)⟩⟩,⟨⟨(R u7 Z320 7),(R (R Z1796 u67 67) u97 97),Z3866,(R u7 Z320 7)⟩,⟨Z695,Z2102,(R (R Z4160 u60 60) u124 124),Z695⟩,⟨(R Z1046 u17 17),(R (R u48 Z2456 48) u64 64),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1341,Z3327,Z1341,Z1341⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R Z1875 u33 33),Z3906,(R u73 (R u65 Z449 65) 73)⟩,⟨Z777,Z2170,Z777,Z777⟩,⟨(R u82 Z1120 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u96 Z1437 96),Z3543,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R u73 Z542 73),(R u98 Z1938 98),Z3940,(R u73 Z542 73)⟩,⟨(R u82 Z906 82),Z2253,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1211,(R u56 Z2757 56),Z1211,Z1211⟩,⟨(R u96 Z1527 96),Z3661,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨Z287,(R u98 Z1735 98),Z3787,Z287⟩,⟨Z634,(R u48 Z2029 48),Z4055,Z634⟩,⟨(R u82 Z998 82),Z2364,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u18 Z1290 18),(R (R (R Z3017 u114 114) u124 124) u126 126),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R Z400 u71 71),(R u98 Z1826 98),Z3875,(R Z400 u71 71)⟩,⟨Z721,(R u34 Z2119 34),Z721,Z721⟩,⟨Z1064,Z2488,Z1064,Z1064⟩,⟨Z1369,Z3339,Z1369,Z1369⟩⟩,⟨⟨(R u73 Z486 73),Z1892,(R (R Z3916 u60 60) u124 124),(R u73 Z486 73)⟩,⟨(R u48 Z786 48),(R Z2195 u59 59),(R u48 Z786 48),(R u48 Z786 48)⟩,⟨(R u7 Z1141 7),(R u56 Z2654 56),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1469 u61 61),Z3586,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u73 Z550 73),Z1958,Z3964,(R u73 Z550 73)⟩,⟨Z922,Z2276,Z922,Z922⟩,⟨(R u96 Z1225 96),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u96 Z1540 96),Z3706,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u63 Z1571 63),Z3733,(R u7 (R u1 Z100 1) 7)⟩,⟨Z604,(R (R Z2005 u111 111) u119 119),Z3976,Z604⟩,⟨Z948,(R (R Z2325 u111 111) u125 125),Z948,Z948⟩,⟨(R (R Z1260 u9 9) u17 17),(R (R Z2934 u59 59) u61 61),(R (R Z1260 u9 9) u17 17),(R (R Z1260 u9 9) u17 17)⟩⟩,⟨⟨(R u7 Z308 7),Z1763,Z3826,(R u7 Z308 7)⟩,⟨(R u73 Z651 73),Z2065,Z4109,(R u73 Z651 73)⟩,⟨Z1025,(R u63 (R u48 Z2388 48) 63),Z1025,Z1025⟩,⟨(R u82 Z1319 82),(R u63 Z3246 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u98 Z1838 98),Z3884,(R u73 (R u65 Z434 65) 73)⟩,⟨(R u7 Z729 7),(R u98 Z2145 98),(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R u18 Z1087 18),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3462,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z519,(R u34 Z1916 34),Z3928,Z519⟩,⟨(R u96 Z809 96),(R (R Z2221 u111 111) u123 123),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2724 u55 55) u61 61),(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3613,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u128 (R u96 Z1647 96) 128),Z3758,(R (R Z190 u66 66) u67 67)⟩,⟨Z614,(R (R (R Z2010 u71 71) u111 111) u119 119),Z4038,Z614⟩,⟨(R (R Z964 u67 67) u81 81),(R u62 (R u48 Z2332 48) 62),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u73 Z1267 73),(R (R Z2961 u123 123) u125 125),(R u73 Z1267 73),(R u73 Z1267 73)⟩⟩,⟨⟨(R u7 Z315 7),Z1789,Z3848,(R u7 Z315 7)⟩,⟨Z660,Z2093,Z4127,Z660⟩,⟨Z1038,(R u63 Z2396 63),Z1038,Z1038⟩,⟨(R u82 Z1332 82),Z3321,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1860,Z3896,(R u73 (R u65 Z443 65) 73)⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u98 Z2157 98),(R (R (R Z774 u71 71) u95 95) u111 111),(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R (R Z2616 u55 55) u59 59),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u96 Z1425 96),Z3495,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨Z531,(R u98 Z1932 98),Z3935,Z531⟩,⟨(R u96 Z817 96),(R u48 Z2228 48),(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u56 Z1189 56),(R (R Z2748 u119 119) u125 125),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u62 Z1507 62),Z3639,(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R u128 (R u96 Z1652 96) 128),Z3764,(R u7 (R u1 Z206 1) 7)⟩,⟨Z621,(R u56 (R u48 Z2025 48) 56),Z4045,Z621⟩,⟨(R u18 Z981 18),(R u48 Z2344 48),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u73 Z1277 73),(R u62 Z2972 62),(R u73 Z1277 73),(R u73 Z1277 73)⟩⟩,⟨⟨(R u7 Z323 7),(R u34 Z1800 34),Z3868,(R u7 Z323 7)⟩,⟨Z709,(R u73 Z2103 73),(R (R Z4165 u60 60) u124 124),Z709⟩,⟨Z1051,(R (R u48 Z2458 48) u64 64),Z1051,Z1051⟩,⟨(R Z1364 u59 59),Z3333,(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1880,Z3908,(R u73 (R u65 Z450 65) 73)⟩,⟨Z778,Z2174,Z778,Z778⟩,⟨(R u82 Z1121 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1447,Z3560,Z1447,Z1447⟩⟩,⟨⟨Z544,(R u98 Z1942 98),Z3949,Z544⟩,⟨(R u82 Z907 82),Z2258,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u96 Z1213 96),(R u62 (R u56 Z2767 56) 62),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u96 Z1528 96),Z3665,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩⟩,⟨⟨⟨Z288,(R u98 Z1736 98),Z3789,Z288⟩,⟨(R u73 Z645 73),(R u56 (R u48 Z2031 48) 56),Z4059,(R u73 Z645 73)⟩,⟨(R u82 Z1000 82),(R (R Z2376 u112 112) u126 126),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u18 Z1299 18),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R Z402 u71 71),(R u98 Z1827 98),Z3880,(R Z402 u71 71)⟩,⟨Z722,(R u34 Z2122 34),Z722,Z722⟩,⟨(R (R Z1070 u69 69) u81 81),Z2499,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1375,Z3341,Z1375,Z1375⟩⟩,⟨⟨Z497,(R (R Z1900 u69 69) u97 97),Z3918,Z497⟩,⟨(R u48 Z790 48),(R Z2196 u59 59),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R Z1151 u55 55),(R (R (R Z2699 u114 114) u120 120) u124 124),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R Z1470 u61 61),Z3589,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u73 Z551 73),(R u7 Z1962 7),Z3969,(R u73 Z551 73)⟩,⟨Z934,(R Z2297 u61 61),Z934,Z934⟩,⟨Z1235,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z1235,Z1235⟩,⟨(R Z1551 u126 126),Z3716,(R Z1551 u126 126),(R Z1551 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u63 Z1572 63),Z3735,(R u7 (R u1 Z101 1) 7)⟩,⟨Z611,(R (R Z2006 u71 71) u111 111),(R (R Z3979 u60 60) u124 124),Z611⟩,⟨Z950,(R (R Z2326 u111 111) u125 125),Z950,Z950⟩,⟨Z1262,(R (R Z2938 u59 59) u61 61),Z1262,Z1262⟩⟩,⟨⟨(R u7 Z309 7),(R Z1769 u33 33),Z3829,(R u7 Z309 7)⟩,⟨Z654,Z2076,(R (R Z4112 u60 60) u124 124),Z654⟩,⟨Z1027,(R u63 (R u48 Z2390 48) 63),Z1027,Z1027⟩,⟨(R u82 Z1323 82),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u98 Z1839 98),Z3885,(R u73 (R u65 Z437 65) 73)⟩,⟨(R u7 Z735 7),(R u98 Z2148 98),(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u82 Z1103 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1394,Z3465,Z1394,Z1394⟩⟩,⟨⟨Z522,(R u34 Z1917 34),Z3929,Z522⟩,⟨(R u96 Z811 96),(R (R Z2222 u111 111) u123 123),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2726 u55 55) u61 61),(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3620,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u128 (R u96 Z1648 96) 128),Z3760,(R (R Z191 u66 66) u67 67)⟩,⟨Z616,Z2011,Z4039,Z616⟩,⟨(R (R Z966 u67 67) u81 81),(R u62 (R u48 Z2341 48) 62),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1268,(R (R Z2964 u123 123) u125 125),Z1268,Z1268⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1794 u67 67) u97 97),Z3854,(R u7 Z317 7)⟩,⟨(R u73 Z663 73),Z2096,(R (R Z4131 u60 60) u124 124),(R u73 Z663 73)⟩,⟨Z1039,(R u63 Z2401 63),Z1039,Z1039⟩,⟨(R u82 Z1334 82),Z3323,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1866,Z3897,(R u73 (R u65 Z446 65) 73)⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z2158 98),(R (R (R Z775 u71 71) u95 95) u111 111),(R (R (R Z775 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R (R Z2620 u55 55) u59 59),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u96 Z1426 96),Z3505,(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨(R u73 Z539 73),(R u98 Z1936 98),Z3937,(R u73 Z539 73)⟩,⟨(R u96 Z820 96),(R u48 Z2230 48),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u56 Z1192 56),(R (R Z2752 u119 119) u125 125),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u62 Z1509 62),Z3641,(R u62 Z1509 62),(R u62 Z1509 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R u96 (R Z1653 u95 95) 96),Z3773,(R u7 (R u1 Z207 1) 7)⟩,⟨Z622,(R u48 Z2026 48),(R (R Z4048 u60 60) u124 124),Z622⟩,⟨(R u18 Z985 18),(R u62 (R u48 Z2345 48) 62),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u73 Z1280 73),(R (R Z2989 u50 50) u60 60),(R u73 Z1280 73),(R u73 Z1280 73)⟩⟩,⟨⟨Z391,(R u34 Z1801 34),Z3873,Z391⟩,⟨Z718,(R u73 Z2106 73),Z718,Z718⟩,⟨Z1053,(R (R u48 Z2459 48) u64 64),Z1053,Z1053⟩,⟨(R Z1366 u59 59),Z3335,(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1881,Z3912,(R u73 (R u65 Z452 65) 73)⟩,⟨(R u48 Z781 48),(R Z2191 u59 59),(R u48 Z781 48),(R u48 Z781 48)⟩,⟨Z1129,(R (R Z2646 u119 119) u123 123),Z1129,Z1129⟩,⟨Z1455,Z3575,Z1455,Z1455⟩⟩,⟨⟨Z545,(R u98 Z1948 98),Z3951,Z545⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2270 u112 112) u124 124),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1216 96),(R u62 (R u56 Z2768 56) 62),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u96 Z1529 96),Z3686,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u98 Z1739 98),Z3803,(R (R Z296 u66 66) u69 69)⟩,⟨Z647,Z2041,(R (R Z4063 u60 60) u124 124),Z647⟩,⟨(R u82 Z1010 82),(R (R Z2378 u112 112) u126 126),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u18 Z1303 18),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R Z403 u71 71),(R u98 Z1828 98),Z3881,(R Z403 u71 71)⟩,⟨Z723,(R u34 Z2125 34),Z723,Z723⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3385,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z511 u66 66),(R (R Z1901 u69 69) u97 97),Z3919,(R Z511 u66 66)⟩,⟨(R u48 Z792 48),Z2198,(R u48 Z792 48),(R u48 Z792 48)⟩,⟨Z1156,Z2700,Z1156,Z1156⟩,⟨(R Z1471 u61 61),Z3591,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u73 Z554 73),(R u7 Z1965 7),Z3970,(R u73 Z554 73)⟩,⟨Z935,(R Z2299 u61 61),Z935,Z935⟩,⟨Z1236,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z1236,Z1236⟩,⟨(R u63 Z1566 63),Z3719,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2573322 ok2573322)
