import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2575812 : Store4 := (node (node (node (node (node (lf 155659) (lf 5436416071) (lf 3342661) (lf 155659)) (node (lf 252215324504653832) (lf 118211661586583) (lf 1875998) (lf 252215324504653832)) (node (lf 15906218155) (lf 1941675) (lf 14362001486) (lf 15906218155)) (node (lf 16711622839) (lf 4722911483303528562744) (lf 16711622839) (lf 16711622839))) (node (node (lf 22541666230281) (lf 1663115) (lf 3285391) (lf 22541666230281)) (node (lf 352291) (lf 14832787659) (lf 16241279011) (lf 352291)) (node (lf 11879678120) (lf 508966138500743216) (lf 16241279077) (lf 11879678120)) (node (lf 1548349) (lf 70926889558077) (lf 1548349) (lf 1548349))) (node (node (lf 44531361882121) (lf 62127843434513) (lf 14362001424) (lf 44531361882121)) (node (lf 1368103) (lf 6376054815) (lf 16912449582) (lf 1368103)) (node (lf 6863008549520194945170) (lf 2007157) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 4228309023) (lf 1007711) (lf 4228309023) (lf 4228309023))) (node (node (lf 14228299922) (lf 5973385299) (lf 16241279000) (lf 14228299922)) (node (lf 15637815465) (lf 57731273252903) (lf 12483084346) (lf 15637815465)) (node (lf 4353710854812276670486) (lf 9298276040562678857908) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 1745091) (lf 3178789) (lf 1745091) (lf 1745091)))) (node (node (node (lf 1335431) (lf 14027399367) (lf 3293515) (lf 1335431)) (node (lf 396347555212066824) (lf 118211594469526) (lf 16643981342) (lf 396347555212066824)) (node (lf 8707709976289488486540) (lf 129757540335786) (lf 16241279054) (lf 8707709976289488486540)) (node (lf 1116994424628740264) (lf 136905641238713) (lf 1116994424628740264) (lf 1116994424628740264))) (node (node (lf 5033385995) (lf 14832738507) (lf 3219847) (lf 5033385995)) (node (lf 1400995) (lf 14765670554) (lf 12214255662) (lf 1400995)) (node (lf 63225878454323) (lf 67627817787475) (lf 16913309820) (lf 63225878454323)) (node (lf 68723570745373) (lf 139104664527037) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 360314359609671688) (lf 14027423944) (lf 16241278992) (lf 360314359609671688)) (node (lf 56628540203047) (lf 1859683) (lf 12214452278) (lf 56628540203047)) (node (lf 3825639475) (lf 68727597867061) (lf 3825639475) (lf 3825639475)) (node (lf 1515697) (lf 778303) (lf 1515697) (lf 1515697))) (node (node (lf 30238650343447) (lf 14832804051) (lf 639004) (lf 30238650343447)) (node (lf 32438747488267) (lf 531481937547378726) (lf 138550948364346) (lf 32438747488267)) (node (lf 828762948696850582) (lf 8121147447) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1745101) (lf 3326245) (lf 1745101) (lf 1745101)))) (node (node (node (lf 1597579) (lf 15638077641) (lf 3293523) (lf 1597579)) (node (lf 32437673631771) (lf 12691900403601495457864) (lf 12215148598) (lf 32437673631771)) (node (lf 1450033) (lf 16980484301) (lf 14362132566) (lf 1450033)) (node (lf 103916399648939) (lf 136905573990584) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 13624369291) (lf 44535523139655) (lf 229392) (lf 13624369291)) (node (lf 1384611) (lf 68725718556701) (lf 639022) (lf 1384611)) (node (lf 92487031319405306755432466) (lf 4501537042520552914994) (lf 16912449638) (lf 92487031319405306755432466)) (node (lf 139100906021045) (lf 139104597409980) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 12013723795) (lf 133605092925651) (lf 376856) (lf 12013723795)) (node (lf 1384489) (lf 860261) (lf 12214730806) (lf 1384489)) (node (lf 16443154611) (lf 136905641320629) (lf 16443154611) (lf 16443154611)) (node (lf 680003) (lf 8658034801) (lf 680003) (lf 680003))) (node (node (lf 118209782145171) (lf 16443482325) (lf 16912449564) (lf 118209782145171)) (node (lf 12550774955) (lf 66528037642343) (lf 835651) (lf 12550774955)) (node (lf 100617260679318) (lf 7986798679) (lf 100617260679318) (lf 100617260679318)) (node (lf 1630279) (lf 3277107) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11208417415) (lf 12175202411205714526218) (lf 3342691) (lf 11208417415)) (node (lf 270231922305826828) (lf 16711885015) (lf 14362632278) (lf 270231922305826828)) (node (lf 62125695688745) (lf 62129454063665) (lf 138552827412566) (lf 62125695688745)) (node (lf 103366643826858) (lf 8389615731) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 25840603766799) (lf 423381800648753166) (lf 12214255632) (lf 25840603766799)) (node (lf 1482925) (lf 16980353229) (lf 835630) (lf 1482925)) (node (lf 102816619585683) (lf 134156727894226) (lf 136355683172466) (lf 102816619585683)) (node (lf 1135011022429913260) (lf 1056887) (lf 1135011022429913260) (lf 1135011022429913260))) (node (node (lf 14161436819) (lf 14430134419) (lf 14362001432) (lf 14161436819)) (node (lf 11879653543) (lf 1908965) (lf 13087752250) (lf 11879653543)) (node (lf 9002857885867424759956) (lf 139104933028021) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728707) (lf 3285391) (lf 1728707) (lf 1728707))) (node (node (lf 31337759301653) (lf 4353854988144777773078) (lf 12482723870) (lf 31337759301653)) (node (lf 7315234859) (lf 136355080077480) (lf 16241279043) (lf 7315234859)) (node (lf 66524279021593) (lf 70926621024345) (lf 66524279021593) (lf 66524279021593)) (node (lf 56630151012359) (lf 3195205) (lf 56630151012359) (lf 56630151012359))))) (node (node (node (node (lf 9518817198302440800262) (lf 7047028807) (lf 3162443) (lf 9518817198302440800262)) (node (lf 396330512580509704) (lf 118761685926086) (lf 835614) (lf 396330512580509704)) (node (lf 12685025453) (lf 15906660523) (lf 1876046) (lf 12685025453)) (node (lf 136901614297257) (lf 4722911483303528431672) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 40133852274697) (lf 1679437) (lf 3309941) (lf 40133852274697)) (node (lf 417827) (lf 14832787611) (lf 16241680498) (lf 417827)) (node (lf 1466419) (lf 576522881958805552) (lf 16242221170) (lf 1466419)) (node (lf 33539064504349) (lf 4722929499901061333084) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 44533509398537) (lf 62127843418129) (lf 1875984) (lf 44533509398537)) (node (lf 30239724216359) (lf 6375989279) (lf 102266795671606) (lf 30239724216359)) (node (lf 8929043885775664726162) (lf 68727597867123) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 4228243487) (lf 1007679) (lf 4228243487) (lf 4228243487))) (node (node (lf 1237015) (lf 6241820755) (lf 16643981336) (lf 1237015)) (node (lf 15637881001) (lf 56631493189671) (lf 12483166266) (lf 15637881001)) (node (lf 101717107957927) (lf 8121147507) (lf 101717107957927) (lf 101717107957927)) (node (lf 1679561) (lf 3227941) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1597575) (lf 14564270279) (lf 3178833) (lf 1597575)) (node (lf 1269787) (lf 1777753) (lf 16912449566) (lf 1269787)) (node (lf 279249568330498062) (lf 1941613) (lf 16643981390) (lf 279249568330498062)) (node (lf 1531963) (lf 136904835801273) (lf 1531963) (lf 1531963))) (node (node (lf 5033517067) (lf 15906480331) (lf 3277185) (lf 5033517067)) (node (lf 1466531) (lf 14765605018) (lf 12482723886) (lf 1466531)) (node (lf 32439284424723) (lf 67627817787443) (lf 917606) (lf 32439284424723)) (node (lf 12685107381) (lf 139104664395965) (lf 12685107381) (lf 12685107381))) (node (node (lf 5570453523) (lf 1728595) (lf 16643981328) (lf 5570453523)) (node (lf 56628003266567) (lf 13060808269526108487714) (lf 117659958689846) (lf 56628003266567)) (node (lf 7852171315) (lf 112434676543674628493180980) (lf 7852171315) (lf 7852171315)) (node (lf 12617973936) (lf 576527830432333886) (lf 12617973936) (lf 12617973936))) (node (node (lf 47830836387863) (lf 16443416787) (lf 14362001436) (lf 47830836387863)) (node (lf 10994466657705893576714) (lf 531481937547149350) (lf 1597518) (lf 10994466657705893576714)) (node (lf 101167352135846) (lf 7986896999) (lf 101167352135846) (lf 101167352135846)) (node (lf 1876173) (lf 3162411) (lf 1876173) (lf 1876173)))) (node (node (node (lf 1335443) (lf 15638143177) (lf 3277145) (lf 1335443)) (node (lf 12550627475) (lf 14564384981) (lf 12483584058) (lf 12550627475)) (node (lf 26941189365777) (lf 16980484269) (lf 14362214486) (lf 26941189365777)) (node (lf 103916399648923) (lf 1121530463204868280) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 1155085) (lf 423382350740144198) (lf 245776) (lf 1155085)) (node (lf 1417385) (lf 1810645) (lf 14362001454) (lf 1417385)) (node (lf 102816619602099) (lf 134706483716275) (lf 16241279088) (lf 102816619602099)) (node (lf 139100906021037) (lf 139104597278908) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 14161207443) (lf 16309199059) (lf 12214255640) (lf 14161207443)) (node (lf 7046766631) (lf 893029) (lf 133053121708086) (lf 7046766631)) (node (lf 12685090997) (lf 139104664576213) (lf 12685090997) (lf 12685090997)) (node (lf 811075) (lf 1729453183732744304) (lf 811075) (lf 811075))) (node (node (lf 118209782145159) (lf 14832803989) (lf 1335326) (lf 118209782145159)) (node (lf 11611234443) (lf 108807751456828358694338600) (lf 1597542) (lf 11611234443)) (node (lf 1515577) (lf 7986798647) (lf 1515577) (lf 1515577)) (node (lf 47834058006599) (lf 3309875) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 13355901063) (lf 1486229663507824650) (lf 3211625) (lf 13355901063)) (node (lf 414347110381682700) (lf 136903762043081) (lf 1335398) (lf 414347110381682700)) (node (lf 62125695688721) (lf 70926083956785) (lf 1876070) (lf 62125695688721)) (node (lf 103366643826842) (lf 8389615675) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 43432789811215) (lf 1712209) (lf 12482723856) (lf 43432789811215)) (node (lf 1876141) (lf 16980353237) (lf 917550) (lf 1876141)) (node (lf 133603213631667) (lf 134156727894194) (lf 138554706460786) (lf 133603213631667)) (node (lf 4228341807) (lf 1056863) (lf 4228341807) (lf 4228341807))) (node (node (lf 15944596496403) (lf 133605092909203) (lf 1875992) (lf 15944596496403)) (node (lf 12416524455) (lf 1941733) (lf 12482887738) (lf 12416524455)) (node (lf 1499191) (lf 9298276040563618513076) (lf 1499191) (lf 1499191)) (node (lf 1859779) (lf 3293443) (lf 1859779) (lf 1859779))) (node (node (lf 31337759301641) (lf 4353854988144777674774) (lf 1597470) (lf 31337759301641)) (node (lf 4094042157) (lf 128108407095464) (lf 16241942642) (lf 4094042157)) (node (lf 12416639157) (lf 70926621024313) (lf 12416639157) (lf 12416639157)) (node (lf 118210990497927) (lf 3227973) (lf 118210990497927) (lf 118210990497927))))) (node (node (node (node (lf 1138823) (lf 5973352521) (lf 3195211) (lf 1138823)) (node (lf 396347555212083220) (lf 118761685926038) (lf 917534) (lf 396347555212083220)) (node (lf 15906250925) (lf 1859787) (lf 835662) (lf 15906250925)) (node (lf 16711622837) (lf 4722911483302723125304) (lf 16711622837) (lf 16711622837))) (node (node (lf 11275411590) (lf 5436448843) (lf 3252619) (lf 11275411590)) (node (lf 811043) (lf 14161633435) (lf 16644333688) (lf 811043)) (node (lf 32439284441139) (lf 576522881690370096) (lf 16644874360) (lf 32439284441139)) (node (lf 68723570860061) (lf 4722929499901061333052) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 216182128902242312) (lf 62127843385361) (lf 835600) (lf 216182128902242312)) (node (lf 56628003282983) (lf 1810649) (lf 12214362166) (lf 56628003282983)) (node (lf 8929061900174174208146) (lf 68727329415253) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1548473) (lf 974943) (lf 1548473) (lf 1548473))) (node (node (lf 17044108140563) (lf 4280059004650550607892) (lf 16912449560) (lf 17044108140563)) (node (lf 1400875) (lf 65427854647335) (lf 133053390143546) (lf 1400875)) (node (lf 101717107957911) (lf 8121147495) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745097) (lf 3260709) (lf 1745097) (lf 1745097)))) (node (node (node (lf 1204363) (lf 15638012103) (lf 3211601) (lf 1204363)) (node (lf 17044376608787) (lf 48934106603545) (lf 376867) (lf 17044376608787)) (node (lf 279249568330465294) (lf 68727060930637) (lf 16912449614) (lf 279249568330465294)) (node (lf 4501284810151336230938) (lf 136905574121688) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 2730307288387953983499) (lf 15906513101) (lf 3309953) (lf 2730307288387953983499)) (node (lf 1859747) (lf 14094516378) (lf 548910) (lf 1859747)) (node (lf 63225878470707) (lf 63228563054643) (lf 16241279078) (lf 63225878470707)) (node (lf 12685107373) (lf 139104127525053) (lf 12685107373) (lf 12685107373))) (node (node (lf 10403094675) (lf 12470512450370236071954) (lf 16912449552) (lf 10403094675)) (node (lf 100616656707719) (lf 1089996469384528034) (lf 15369420854) (lf 100616656707719)) (node (lf 12416622771) (lf 139104933028083) (lf 12416622771) (lf 12416622771)) (node (lf 581699) (lf 8658067577) (lf 581699) (lf 581699))) (node (node (lf 47832447000599) (lf 14832836821) (lf 835612) (lf 47832447000599)) (node (lf 10994520700901422022666) (lf 531481387455791142) (lf 14362894422) (lf 10994520700901422022666)) (node (lf 101167352135830) (lf 7986896983) (lf 101167352135830) (lf 101167352135830)) (node (lf 1876181) (lf 3195179) (lf 1876181) (lf 1876181)))) (node (node (node (lf 1597587) (lf 8560262142083443769480) (lf 3318163) (lf 1597587)) (node (lf 12550627467) (lf 136903762043093) (lf 1597603) (lf 12550627467)) (node (lf 62125695688749) (lf 15906480301) (lf 133055269191766) (lf 62125695688749)) (node (lf 103916399583387) (lf 136904768684216) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 15944059559947) (lf 423382350740144142) (lf 1335312) (lf 15944059559947)) (node (lf 1482921) (lf 1810637) (lf 827438) (lf 1482921)) (node (lf 133602945179827) (lf 134706483585203) (lf 16643981424) (lf 133602945179827)) (node (lf 16980091061) (lf 139104060407996) (lf 16980091061) (lf 16980091061))) (node (node (lf 12013756563) (lf 14295916691) (lf 12482723864) (lf 12013756563)) (node (lf 3825606697) (lf 958565) (lf 136351656640566) (lf 3825606697)) (node (lf 16443187381) (lf 139104664576181) (lf 16443187381) (lf 16443187381)) (node (lf 1630403) (lf 3162371) (lf 1630403) (lf 1630403))) (node (node (lf 100065692762246) (lf 1761367) (lf 376862) (lf 100065692762246)) (node (lf 12550758539) (lf 108807751488355205353373736) (lf 917571) (lf 12550758539)) (node (lf 66524279136281) (lf 7986667575) (lf 66524279136281) (lf 66524279136281)) (node (lf 56630151028807) (lf 3350935) (lf 56630151028807) (lf 56630151028807)))) (node (node (node (lf 13356032135) (lf 1679563) (lf 3309929) (lf 13356032135)) (node (lf 414364153013288980) (lf 16711885013) (lf 917539) (lf 414364153013288980)) (node (lf 62125695672337) (lf 576522881959002192) (lf 917605) (lf 62125695672337)) (node (lf 103366643761306) (lf 8255332411) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 43433863553039) (lf 44535523155985) (lf 1597456) (lf 43433863553039)) (node (lf 1876149) (lf 16980353229) (lf 16241279022) (lf 1876149)) (node (lf 133602945163411) (lf 134156727763122) (lf 138555109113976) (lf 133602945163411)) (node (lf 4228341791) (lf 1056831) (lf 4228341791) (lf 4228341791))) (node (node (lf 29139004497941) (lf 16309182611) (lf 835608) (lf 29139004497941)) (node (lf 15637749927) (lf 2007269) (lf 117660227125306) (lf 15637749927)) (node (lf 4353710855362368126998) (lf 9150688575524852891828) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 11953940565911115726914) (lf 3326211) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 48929945329673) (lf 4353854987594686316566) (lf 639006) (lf 48929945329673)) (node (lf 11879686315) (lf 1941731) (lf 16644595832) (lf 11879686315)) (node (lf 136901614297269) (lf 66527500640313) (lf 136901614297269) (lf 136901614297269)) (node (lf 109964519030918) (lf 3260741) (lf 109964519030918) (lf 109964519030918))))) (node (node (node (node (lf 1204359) (lf 7047159881) (lf 3244363) (lf 1204359)) (node (lf 396347555212083208) (lf 118761685827734) (lf 16241279006) (lf 396347555212083208)) (node (lf 15906349229) (lf 1859755) (lf 917582) (lf 15906349229)) (node (lf 16711622825) (lf 136905641238745) (lf 16711622825) (lf 16711622825))) (node (node (lf 1138699) (lf 14027432139) (lf 3187075) (lf 1138699)) (node (lf 1368227) (lf 14765670602) (lf 16912769148) (lf 1368227)) (node (lf 32439150206995) (lf 1990771) (lf 16912449637) (lf 32439150206995)) (node (lf 68723570810909) (lf 4722929499901061201980) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 360314359609671692) (lf 12396716465226540220488) (lf 917520) (lf 360314359609671692)) (node (lf 30239724199943) (lf 14765719760) (lf 13087719478) (lf 30239724199943)) (node (lf 1482805) (lf 68727597867093) (lf 1482805) (lf 1482805)) (node (lf 1548465) (lf 974911) (lf 1548465) (lf 1548465))) (node (node (lf 17044108140551) (lf 14564368595) (lf 245788) (lf 17044108140551)) (node (lf 32438747504683) (lf 531481937547378758) (lf 136351925076026) (lf 32438747504683)) (node (lf 100617327796375) (lf 8121147479) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876169) (lf 3309861) (lf 1876169) (lf 1876169)))) (node (node (node (lf 1335435) (lf 14564335817) (lf 3162451) (lf 1335435)) (node (lf 17044376608779) (lf 66526426882073) (lf 1335342) (lf 17044376608779)) (node (lf 279249018239107086) (lf 68727060930605) (lf 15369683030) (lf 279249018239107086)) (node (lf 4501284810151336165402) (lf 136905574121656) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 11476885643) (lf 15906611405) (lf 196624) (lf 11476885643)) (node (lf 10773348927599370633250) (lf 1810525) (lf 1597486) (lf 10773348927599370633250)) (node (lf 63225878437907) (lf 4501537042520553046098) (lf 16643981414) (lf 63225878437907)) (node (lf 16980091067) (lf 139104597410012) (lf 16980091067) (lf 16980091067))) (node (node (lf 10403111059) (lf 14430150867) (lf 245784) (lf 10403111059)) (node (lf 92370185240710) (lf 827491) (lf 12214648886) (lf 92370185240710)) (node (lf 12685058227) (lf 136905641320661) (lf 12685058227) (lf 12685058227)) (node (lf 614467) (lf 8658067569) (lf 614467) (lf 614467))) (node (node (lf 47832447049751) (lf 16443449557) (lf 917532) (lf 47832447049751)) (node (lf 102815948431499) (lf 1908841) (lf 1876163) (lf 102815948431499)) (node (lf 101167352037526) (lf 7986896951) (lf 101167352037526) (lf 101167352037526)) (node (lf 1026937276964864194) (lf 3244331) (lf 1026937276964864194) (lf 1026937276964864194)))) (node (node (node (lf 873787397950750854) (lf 1663051) (lf 3162467) (lf 873787397950750854)) (node (lf 102264984453258) (lf 14564384969) (lf 1335374) (lf 102264984453258)) (node (lf 26941189333009) (lf 1135037413527748780) (lf 136353804124246) (lf 26941189333009)) (node (lf 102816351084699) (lf 1121530463204868280) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 24740957921293) (lf 423382350740111374) (lf 376848) (lf 24740957921293)) (node (lf 1876137) (lf 2072797) (lf 1876014) (lf 1876137)) (node (lf 133603213615283) (lf 133605898215603) (lf 16912449648) (lf 133603213615283)) (node (lf 16980091053) (lf 1056891) (lf 16980091053) (lf 16980091053))) (node (node (lf 14161240211) (lf 16309215443) (lf 639000) (lf 14161240211)) (node (lf 7046897705) (lf 1876195) (lf 138550679928886) (lf 7046897705)) (node (lf 16443220149) (lf 139104933028053) (lf 16443220149) (lf 16443220149)) (node (lf 1663171) (lf 3227907) (lf 1663171) (lf 1663171))) (node (node (lf 117657878806662) (lf 4353854988144777773126) (lf 12214255646) (lf 117657878806662)) (node (lf 837764100167843978) (lf 136904835670185) (lf 1597552) (lf 837764100167843978)) (node (lf 66524279119897) (lf 2039929) (lf 66524279119897) (lf 66524279119897)) (node (lf 56630687948871) (lf 3178821) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 13745036271623) (lf 13758980235) (lf 3342697) (lf 13745036271623)) (node (lf 414364153013288972) (lf 16711885001) (lf 1335408) (lf 414364153013288972)) (node (lf 62125695639569) (lf 576522881959002160) (lf 1876080) (lf 62125695639569)) (node (lf 102816283967642) (lf 2072701) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 43433863667727) (lf 44535523123217) (lf 638992) (lf 43433863667727)) (node (lf 1026919682631073954) (lf 6376054863) (lf 16643981358) (lf 1026919682631073954)) (node (lf 133603213598867) (lf 133605831098546) (lf 133603213598867) (lf 133603213598867)) (node (lf 4228309039) (lf 1007735) (lf 4228309039) (lf 4228309039))) (node (node (lf 46731190542357) (lf 8929188018558074372242) (lf 917528) (lf 46731190542357)) (node (lf 12416589993) (lf 65427989127207) (lf 15369453626) (lf 12416589993)) (node (lf 4353710855362368028694) (lf 9298262528114529304756) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 1679555) (lf 3350935) (lf 1679555) (lf 1679555))) (node (node (lf 48932092846101) (lf 119311441748119) (lf 14362001438) (lf 48932092846101)) (node (lf 12684992683) (lf 1941707) (lf 16913031292) (lf 12684992683)) (node (lf 12416639145) (lf 4722911483303528562776) (lf 12416639145) (lf 12416639145)) (node (lf 1646665) (lf 3293509) (lf 1646665) (lf 1646665))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9a29fc2570505 0xe4085454186ca 0x151606482ec8a87 0x151e178836506fd) (w 0xf2a2a4c0db02d9 0x4ec0cc454b86ca 0xd941b385108a9b 0x14bc1b885168a9f)) (q (w 0xd9c259454f8a9e 0xdd426a4551897e 0xda4265455386ce 0x133a2a9c5530a2e) (w 0x14ba2aac36506d2 0x15562aa84d506e6 0x155e055813f002d 0xa1a2acc15506c1))) (q (q (w 0x5022adc209041e 0x124c00b455d829a 0xf7c200449389b2 0x7ba2afc3e903ba) (w 0x140215ec2bd0576 0x25a2b0c47d0582 0x11fa2b1c011002a 0x15862b082c3057e)) (q (w 0x15960eb81d9054d 0x159e16d82dd075d 0x12462638491002d 0x7ba2b4c0dd017d) (w 0xf641f8456b8566 0x2fa1ecc3e50262 0xec21f8c50f0932 0x2fa24cc2db05ba)))) (q (q (q (w 0xfa2253c529094e 0xaa21efc0af07be 0xd341c843e980a6 0x15be04a819c8adb) (w 0x6b40e580fd0331 0xb741a885688ae3 0x15a60538391072a 0xa222b9c1af0335)) (q (w 0xcea2bac1d503b2 0x8dc2584577869a 0x11d416084b28af3 0x11d40de84aa8af7) (w 0x70c0dd84788afb 0xb0c23a41bb8afa 0x4ec23c457d8962 0x122c1cc839b090e))) (q (q (w 0x16061cc83ca8aff 0x160e24482c30a15 0x123e24784af002d 0x125e2758497002d) (w 0x161616b82dd0671 0x33a2c3c1c30219 0xdac28a40cf814e 0x244236458986e2)) (q (w 0x6622c5c4e10906 0xe3a2c6c1ab0266 0xc5a2c7c2d905ba 0x57a2c8c2db045a) (w 0x2e40c4459380da 0xbc418e41898166 0x39409181988b2b 0x5340a9819a8b2f))))) (q (q (q (q (w 0xf5621383d48b33 0x166e057800307c2 0x57a2cec3430911 0x1674245459f80d2) (w 0x168611d83228b3b 0x72a2d1c17502bd 0x5d41c145a58372 0x2b416b82cc8707)) (q (w 0x169e08d810a859b 0x4322d4c26f06b9 0xa8c0ce45ab8192 0x16be135825e8b5b) (w 0xab22d8c2710769 0x103a2d9c1d703b2 0x100a207c3f7084e 0x6bc1d94403884e))) (q (q (w 0x16de12b82ac8b6b 0x7ba2a4c549019d 0xad415345b9856a 0x16f617883808b77) (w 0xa122dfc26d03dd 0xa5c0f745c18416 0xa7c0f745c38526 0x171e11482a88b8b)) (q (w 0xe341ca815506bd 0x172e15985b88b93 0xc7a1c0c3430701 0x38c17d45cd85e2) (w 0x5c22e7c38d0722 0xf541fb45d18a92 0x8c00f81dd0006 0x214043805f00b6)))) (q (q (q (w 0x494095859a87ab 0x2c60588016824b 0x4ae1c682dd0b91 0xc921fbc13b02e1) (w 0x46c08645d385e2 0x4ec0cf45d58882 0x17660d6819c8baf 0x174a2afc55f015d)) (q (w 0x176e08d85d38482 0x5822eec34d075d 0x95c14245df8192 0xae410e82aa8bc3) (w 0x179613883388bc7 0xeca2f3c2530552 0x38c1c845e9856e 0x170414440e3871a))) (q (q (w 0xf661ec80ae8b83 0x17ae1ce82570a65 0x17b61e083bf04f1 0xcfa2e3c5c70559) (w 0xd8c1e545ef8276 0x17ce048818e8be3 0xd722fac2990509 0x17122fbc151066a)) (q (w 0x55c0cc45c5853a 0xf4425d45f982a2 0x175e07a85d68bf7 0x7722fec1f704f5) (w 0xe6c1e544018802 0x18060e084a88bff 0x15022a3c5470975 0x12e425d860385e2)))))) (q (q (q (q (q (w 0x181e17e83388c0b 0x12e2302c2c90c09 0x8ec18e45478a8e 0xa0c00d82848c13) (w 0x182e0fb84b08037 0xbfc15382710c0d 0x6c0fe82828c0f 0x183e14c82c68c1b)) (q (w 0x5b4308c019019d 0x1ac13d461382d6 0x12a230bc4510c2b 0x18660dd81c10276) (w 0x5ac0b680b50c21 0x8bc11582a68c23 0x12bc30381ef0c37 0x9ac2e74607896e))) (q (q (w 0x187e0fb82768c3b 0x1886117822d058d 0x946128829903de 0xb1c311c28b04ed) (w 0x12cc125822f045a 0x171430e46258af6 0x182c312461d83de 0x187a305c4b306e2)) (q (w 0x182c30e461f8af6 0x12dc257860704a2 0x187c25942518972 0xb1c258828b04ae) (w 0x12fc1b286070496 0x12e4128822d045e 0x99c13482c6845b 0x8b425b84af03de)))) (q (q (q (w 0x12ec17886090c0e 0x94425f85fb0616 0x6bc0dd422d8972 0x181e0bf816a84a3) (w 0x772304c05302d9 0x8742dd43fb87f6 0x182e06e82fa8b77 0x16ec0f7461d872a)) (q (w 0x77230fc4b7095e 0x5441b043ff87fe 0x1502312c339067e 0xf441bf454183ee) (w 0xbd2313c2f106ca 0x34e17382ed01a6 0x8da314c03b0469 0x103c0ee462b8076))) (q (q (w 0x9b4153440f849a 0xab2316c3050b9e 0x12dc316462f812a 0xd3e30f834f0672) (w 0xdfa316c4af0c19 0x12ec22882f1051e 0x12fc31684b306ca 0x9bc1a084b9069e)) (q (w 0xc14153462d8c3e 0x187c13683390c63 0x186423a46338c5a 0x12cc17885408c33) (w 0x12bc258860d0976 0xb241a784bf0972 0x1506319862d0672 0xeba300c60108e9))))) (q (q (q (q (w 0xf3426083530576 0x187c1a784bf0a82 0xaf41d7422d845a 0x10dc31584748577) (w 0x12e40fb82c70476 0xdc40fb8623056a 0x94c259857b03de 0x92c25784b704ae)) (q (w 0x8b625884b9045a 0xb32129c1810721 0x2ac0a242cd83b6 0xd3e16e835c828b) (w 0x50a1a9c2dd06bd 0x2a407b41438156 0x97e0ec825e81ef 0xd6a0fec1d503f9))) (q (q (w 0x2ac0a0435b85ba 0xd7616e85588283 0xbe21afc2dd06c1 0xb6417d42f985b2) (w 0xc5e16d831685f7 0x16ba1b0c0ab0ab9 0xb742d4454183b2 0x157616e85f68ab3)) (q (w 0xd2a075c0a101d5 0x73c10d42d585aa 0x8660e782188437 0xbca076c0a101d9) (w 0xb4417a42f385a2 0x4c6051813085eb 0xb2a0e8c1d10499 0x7040ae424d814a)))) (q (q (q (w 0x6f60de85f28597 0x15e21a5c2c30c55 0xf6c00145798afa 0xf761ee800287b7) (w 0x2ba001c3d70005 0xf8c05743d787c2 0xf8e1f280ae87c3 0x772057c3e7015d)) (q (w 0xff40ee43e587f2 0xf9e21583d283bb 0x105a1e9c42d07a5 0x109c1f543f9884e) (w 0xfb621483ec87d7 0xf921fec4290809 0x109400143e58852 0xf8621283e08007))) (q (q (w 0xf8a1fdc42507f5 0x10840ee43e38842 0x101620a840883bb 0xf6a204c4150821) (w 0x10541ff43db882a 0xf761fa83dc87ff 0x5a053c0a7002d 0x2a400b40ad815a)) (q (w 0x2ae05580168153 0x5a1fac473002d 0x128c00b44118936 0x105e24f8016882b) (w 0x5a210c4a5002d 0x2405f4017886a 0x3e00780be8013 0x2fa009c013017d))))))) (q (q (q (q (q (q (w 0x74c12640bf892a 0x9ac2ae424d859e 0x2b60ed80ac884b 0xfd205fc4ef017d) (w 0x13cc20843f588f6 0x105627d84148823 0x108220bc4f7082d 0x10f400b442189fa)) (q (w 0x109e0b28360802f 0x10a600780090155 0x10ae00380530ba1 0x17a2216c34b08e9) (w 0x9a42f24435835e 0xcec135833e887b 0x125603782ca88e7 0x18a224dc5510795))) (q (q (w 0x24247449f8482 0x8d2251c00f0026 0x6bc1da44a5842e 0x1c4039848e89df) (w 0x1ac2f683ca89fb 0x6140c384a28aa3 0x12dc2b5455d896e 0xc2c18e456b895e)) (q (w 0xa3c03582788b53 0x10761ff841c8b5f 0x15ac2f2c249058d 0xd0c31384b88bdb) (w 0x17ce25d84bf097a 0x6ec2f984350981 0x8b42f6828b04de 0x10d625784b703de)))) (q (q (q (w 0xa1400d804f091d 0x17ce15382a90062 0xd8c2c045f7849e 0xd0c2a3461f897a) (w 0x188e1ce83ca8a8f 0x13042f481af0956 0x9bc14583630a8e 0x12dc0f784350bda)) (q (w 0x8b425e84bf095e 0x151e09081ca886b 0x15ea2f6c5f70af5 0x7bc21a85ed0526) (w 0x10d62b584af096e 0xc3e187830d0abd 0x10d42b5829d0bc9 0x10d625784b703de))) (q (q (w 0xa9a2b5c357075d 0x10aa2bdc24b042e 0x55c1a7442b80b2 0x17de091819a8bdb) (w 0x17b61d785ed0769 0xcea251c4b70945 0xa1a1aac13506aa 0x95c2f9462983e2)) (q (w 0x18ae07f80f68be7 0x18b604a82210555 0x672194c3290c4d 0xd743084633835e) (w 0x53c0a1435d86be 0x18d60fd81ee8c23 0x97a31bc1930769 0x16ec31cc2ab00ae))))) (q (q (q (q (w 0x18ee0f482b5043a 0xe1230bc28b0c2d 0x7dc25c463d8516 0xec12085790c7f) (w 0x12cc25d8475086e 0xa0c0f886048af3 0x12fc25b82570c4a 0x187c260460583ca)) (q (w 0x85c155461f897e 0x8b414b86048c83 0x17b22bcc5790c3e 0x7a42bc86058622) (w 0x5542a3461f886a 0xc4c2f4834f016a 0xf2c1ce84ab035e 0x12fc25e83630bda))) (q (q (w 0xadc30f857903ca 0x4ec0b541558af2 0x185e0fb86168a8f 0x126a30fc2970935) (w 0x8b430f81550be6 0x7dc216449b82aa 0xb1c21b823b0972 0x187c2f984b28c3f)) (q (w 0x185c23a45f382aa 0xa5c259849b077e 0x12e40aa822d0be6 0x3aa0aac579056e) (w 0xf2a24dc3e107de 0x15e625e84b906d6 0x72a2f9c41d05e5 0x5340a246178302)))) (q (q (q (w 0x7ba30fc17102de 0x3da14ac29b052a 0x9c42e440f7805e 0x19161a983908c87) (w 0xe3a31cc639054d 0xed2323c35902fa 0xeca324c3130366 0xc22325c3590362)) (q (w 0x178c18883b5032a 0x1540a14195843a 0x652326c199033a 0x8442e4464f859a) (w 0x15741ca465183ca 0xb1c32784350422 0x130425582b70c92 0x12f42bc8399073a))) (q (q (w 0xa6431d44ab82aa 0x12dc25784ab0b8a 0x55c1a944ab82aa 0x193e0c183948af3) (w 0x10d60f281e90869 0x194e11382290c1d 0x195617d80b506a5 0x66232bc139091d)) (q (w 0x196e09d865981e2 0xeca32ec25d067d 0x10b421b465f820e 0x19860d681ca885b) (w 0x10da331c13b0c25 0x7c421646658482 0x199e116829f0a7e 0x199c259863f0859)))))) (q (q (q (q (q (w 0x12ec33281550956 0x9341fc83d682ab 0x10b615b82c687f3 0x12ae0f283570b9d) (w 0xe3231fc3130761 0x15ac0f746658422 0x18140f7456b857a 0x199e0d781988c0b)) (q (w 0x175a334c2290b7d 0x1c414245d7812a 0x4fc0cf466b84b6 0xa6415a86388cdb) (w 0xaf4302466f8b8a 0x19c6091816a8c0b 0xe420aac1550961 0xa7c15e467386b2))) (q (q (w 0x8b41a686648ceb 0x19de1e784ba8ccb 0x11d421b849f0975 0xa741168639042e) (w 0x130415b829f0532 0x19e60aa84b10cee 0x19e42fdc5fb097d 0x19dc260467982aa)) (q (w 0x55416382b70cef 0x19dc0aa467b8cf2 0xb3401783088cef 0xa9c0d78259012e) (w 0x89c1da86390556 0x84412481e90c42 0xed2332c665056e 0xe542ae81c50626)))) (q (q (q (w 0x19dc15b867b0cca 0x5560aa85fb0cf2 0xd4a2aec6190979 0x18661c785fb84de) (w 0x482332c157071d 0xd1c187467781b2 0xccc18446798692 0x6402980a68cf7)) (q (w 0x19fe1cd84c28cfb 0x1a060ce814f033d 0x1a0e13782670671 0x16e2342c14f0765) (w 0x15c153426d84da 0x4dc0cc45b98556 0x12442ab865c826f 0x1540cc4557898e))) (q (q (w 0xe6c16a4687833a 0x52c1f984230262 0x52e060810c8263 0xe3216ac04f0559) (w 0x19542e743f38c86 0x5440a144238b92 0xa0c33e82868b93 0x3240ba859e8c87)) (q (w 0x195602880aa8b3f 0xcfc19c81510281 0x7f610581fc8d13 0xcfa345c289050a) (w 0x54419f468d84ae 0xcfa347c2570672 0x1a3e12b868f0282 0x5b2348c11d015d))))) (q (q (q (q (w 0x33c05a80db028a 0x46c21d40db8c3e 0x1a562c785248d27 0xb3e0e982cf0b35) (w 0xe4234bc0c905d5 0xeac2bc4699838a 0xaac11783088d37 0x41c18b422f843a)) (q (w 0x1a7e1a9838e8d3b 0xaaa2d0c30b0b41 0x1a86317825f04d2 0x91a338c0c10ce1) (w 0x166a351c3e5081a 0x5022cdc035006e 0x8a40a783090322 0x1a9618883af0762))) (q (q (w 0xec415081910611 0xeb42d646a7875e 0xecc0c982aa875b 0x1a9c17f8301075a) (w 0x7bc109838f06c2 0xce402c86a503b2 0xeb6341834d0676 0x2f416d86a70281)) (q (w 0xcec19c8059075a 0x6cc1d843ad869a 0x53416c84290626 0xe44071838d06c2) (w 0xce40ec8059075a 0xd2a1d6c34d0676 0xfc21945ad8482 0xe421f46a5807a)))) (q (q (q (w 0x552352c6a508fa 0x7dc11b46a78afa 0x1aae15a82aa8d53 0x764341821303de) (w 0xc92356c2d90672 0x87435646af8482 0x76434181ef032e 0xbec05a814105b2)) (q (w 0xcec19c80590426 0x70c0df84768d5b 0x84c11781ee8d63 0xb6419c81d90d06) (w 0x5040c981ca8d67 0xe2c19d8059016a 0xbec07086ad0d66 0x1aaa0a0c2130672))) (q (q (w 0x1b40b0438b843a 0x143c0df83730192 0x116e266851b08b6 0xc2418a81870011) (w 0xe2c31681970156 0x116c2e2826d043a 0x764091829f045a 0x5041c78361029a)) (q (w 0xce412b833b00b2 0x11f404884688283 0x244237445b89b6 0xce2356c4e3090a) (w 0x7dc11c46b384ae 0xb1a35ac5070a56 0xa8c16346b78542 0x1adc1848107033a)))))))) (q (q (q (q (q (q (q (w 0x10a407885cf0422 0xe341b0814d05b2 0x7640a0839101c6 0x50619d833900b2) (w 0x15721b0c69d0339 0x2420a455d8386 0x124a2e7c523001e 0x4c26f800f0012)) (q (w 0x1a7635886008927 0x1204004800f07e9 0x1ade2de84828d63 0x1ac624080130d61) (w 0x1ae61d88271069d 0x19221c0c2f10701 0x19260d983130d72 0xd3a0d9c1b30c99))) (q (q (w 0x197c1d745b18b62 0xd6e2d8835a8cbf 0x12ca2d8c3ff0d21 0xec2348c4cb037e) (w 0xf411b46b9869a 0x1aee1e481f70482 0x1af61e4823f046d 0x1afe142801b00e9)) (q (w 0xed2360c2f105d1 0x84c30546c3857a 0x1872362c38f0722 0x1b141a9826f03ca) (w 0x1b1e19982cc8c3b 0x25a364c1af0395 0x61c36446cb8062 0x1b3e15783a68d9b)))) (q (q (q (w 0x8e01180210abd 0x1b4623c839b0915 0x5aa369c1810cc1 0xa3c22a46d58302) (w 0xa3c22946d789ce 0x6041ca46d989aa 0x1b7602c81448db7 0x92236fc151066a)) (q (w 0x1212370c1e503d2 0x18322e9c47d0ba6 0x512371c283041a 0x1b960b7816b00a2) (w 0x16f2373c3650905 0x8341ca45bd879a 0xb8408646e98506 0x7340f985f285c3))) (q (q (w 0x2440c645f385a2 0xa5c13646eb834a 0x19f60ec867c84db 0x182a34dc2710d35) (w 0x75c334460b85b2 0x10a600984288cd3 0xb3a098c32b0261 0x2e432440a5814a)) (q (w 0xcae14d86e8859f 0x12aa312c5850c49 0x163c36241ed83da 0x17ce0fb85f28957) (w 0x127a2f8c3cd0be1 0xb042d7449f8586 0xc3e169830e8b5f 0x1852324c2d30cf1))))) (q (q (q (q (w 0xafc13b46158582 0x7d60fa86bc84ef 0x19ba33cc2bf0bf9 0xb042a8466f853a) (w 0x10a605f84288583 0x17c20cac2b90329 0xd9c2d745518732 0x17c61b886788b5f)) (q (w 0xcea249c4df0925 0x25a1afc47306be 0x72a239c005000e 0x6d40e541898312) (w 0x5ec0e544df82f6 0x1af62e282528cf3 0x1b160bf817b0945 0x1ba60a28007019d))) (q (q (w 0x14c213bc1f704ed 0xcfa376c50d03ee 0xf1c2fe405780ae 0x90421945fd8792) (w 0x14c4178853c8ddf 0x7a413485e48de3 0x90c2d8426983ca 0xd1c324831d063e)) (q (w 0x90e17883bd0c4e 0x5b22d8c18b0375 0x14e22f2c38f02a2 0x1082313c52d05e2) (w 0x1494004800f0026 0x192613582848843 0x13ba379c04f00e9 0x13f40b746f5856e)))) (q (q (q (w 0x120c0e184b88def 0x122c0e184c08df3 0x1bee15b83b48983 0x5b232cc55d0cb1) (w 0x1bdc27e80cd0cae 0xf1c2de86f889fb 0xbea2dec4c10976 0xd4c1c786bd03c6)) (q (w 0x12bc25b85710276 0x2cc05c83bd086a 0x151c34f46578302 0x48405a80d901c2) (w 0xef421a86578cae 0x97c2e3469f8302 0xa640b581390326 0xe3c35e825301ba))) (q (q (w 0x10d425784b706a6 0x12be0d58181077a 0x151c116829f0ad1 0x1b4c0d584a3095e) (w 0x8b60c0869f0c2e 0x30416486c10df1 0xf1c09d854706be 0x12de25f869d0376)) (q (w 0x15a60278095091d 0x12cc2fec28f0bf9 0x15a40cf80f509fa 0xc222b4c16d00c6) (w 0xc5e110838b062e 0x4e40c98191091e 0xb3406684b10ad2 0x12fc34e81bb0df2)))))) (q (q (q (q (q (w 0x3d40c98316891f 0x90a18bc4fd02d6 0x7d418b84b3051e 0x123425d84b10076) (w 0x34425f84ad096a 0x1a740dd86f9059a 0x12dc24784750982 0x128c21b845102ee)) (q (w 0x12ec0e586610356 0x8b425f85bd02e6 0xc3a0fac1bb0d3a 0x1abc2584243848a) (w 0x1be41788111077a 0x8b425f81f50976 0x151a0fac1bb0d3a 0x10da116c66301b2))) (q (q (w 0x195c25f41f583ea 0xef421a81c90686 0x66c017867c848b 0x151c19e816d0332) (w 0x71c12284bd0aba 0x12da122c3410392 0x1a740dd85470956 0xd0c25f430f8976)) (q (w 0x128c18784bd095e 0xd040e586610356 0x130423a81f5048a 0x1962122c1bb0d3a) (w 0x1b140e284bf0686 0x11d40fa82450302 0x7d60dd869d0982 0x2400780130159)))) (q (q (q (w 0x4cc214424585ae 0xc5e1358352861f 0x10d622482410a11 0x132a21bc5c5058d) (w 0x95c00d448d8db2 0x23c04683dc891f 0xa401a809e895f 0x12d6110862e8053)) (q (w 0x5b225bc2cd0611 0x130609d85470032 0x64066830f02d9 0x157614c807689fb) (w 0x15a6070821305f5 0x6b40c081cb0722 0x10ca2dec5b108f2 0x40437a46578d5e))) (q (q (w 0x15d410585be8203 0xb3a105c2850512 0xb3e0d680f10a9a 0x11e40bd86b10302) (w 0xef435b45758b62 0x12242428173078e 0x6b42a684870b3a 0x3c40c085b108f2)) (q (w 0x11e40bd86b10aea 0x3c634e817f0b62 0xf1e005801107e9 0x7bc17b8313061d) (w 0x3c424083950622 0x1a1c1e381990d3a 0xadc1da83b306ae 0x19ba187c5b108f2))))) (q (q (q (q (w 0x120418785c50456 0x1a1c1e3869d0a9a 0x16c423c82b7076a 0x84410783948457) (w 0x11e40d7822a861f 0x4ec2fd422b8b62 0xa6403b816d0bca 0x3c42d88479071e)) (q (w 0xd4a1e3c22b0d3a 0x5aa2bac13b0266 0x17ec2ba80b909fa 0xf1c260838f04de) (w 0x3c42d884790902 0xaa2137c22b0d3a 0x64c14e825f058a 0x16f435880e10396))) (q (q (w 0x4cc0b780730982 0x3c41c384ab02d6 0x9bc2d884790d3a 0x3c42ae816e878f) (w 0x12aa1e3c3c70d3a 0x9bc1e3838701e2 0x1a6c13582a884df 0x5ac30b83530326)) (q (w 0x2d406e80e10a8e 0x8ac07885b108f2 0x9bc34e86db04a6 0xd4e04a83f484d7) (w 0x15c42ba81e505f5 0x1b6c135858d0d62 0x16c423c826f04a6 0x8ae115869d01e2)))) (q (q (q (w 0x11e424081ab0c39 0x67a135c0f10b62 0x4e4137c16d009e 0x3c42d884790456) (w 0x3c4137422b8d3a 0x16c423c869d0272 0x5b400c835284df 0x9bc078869d02d6)) (q (w 0x67e2d88479033e 0x1aba137c65708f9 0x1a9425243538236 0xe9418586ef096e) (w 0x11d41e483c3077a 0x1674245847d090a 0x4ec128822b090e 0x1a742d88479033e))) (q (q (w 0xbc4242419f8342 0x10ca115c22b0912 0x3c40e543878236 0x444137419f833e) (w 0x8ac24283bd033e 0x13c1fa419f8906 0x65c0b5816d0032 0x3c42d88479005e)) (q (w 0xfd2115c19f0d3a 0x11e40b6801901ea 0x1a740b5819f0b62 0x17f4244426f81e2) (w 0xc1c2f7847d04d6 0x1c4029844f08fe 0x18c128848304de 0x11e40b5816d0336))))))) (q (q (q (q (q (q (w 0x67c34e80f10b62 0x3f433b40538456 0x11fa0c8c1910396 0x120c23e80730d76) (w 0x6440b780f507ea 0x10cc09c8475090a 0x11e4029819f01e2 0x5b2029c69d0b62)) (q (w 0x186436d40f180e2 0xe3c2fd83948323 0x8ae1628396833f 0x2a2128c1750b25) (w 0xd7a135c0130012 0x9be0c0817f048a 0x4c0078009092d 0x324264435f8a06))) (q (q (w 0x16c40c743978a0a 0xe960dd8154831f 0x161a1e3c2c50729 0xd341c744758072) (w 0x107620e82f4894b 0x14222c6c1af0761 0xdcc2964593807a 0x1bc03484588b7b)) (q (w 0x11e403584dc88b3 0x1ac26545bf88aa 0x5a22cc45908a6 0x242084017801e) (w 0x104628d800f0026 0x161a2e7c0130b9d 0x11e401c85e58192 0x14ba2fdc43b09c2)))) (q (q (q (w 0xaa22fec4d50192 0x82e12b85c70416 0x186610682130a7d 0x16dc30c86690dc5) (w 0x195e12b82a90b66 0x57a32cc2c30471 0x16c40c6466180de 0xfc0fb86588cc7)) (q (w 0x19be06482508cd3 0x14a33ec03f0b0d 0xb641c6469f8386 0x784312438d85ba) (w 0x3da358c1db03b2 0x11fa07bc309032a 0x17dc19841958072 0x15be07a856e8663))) (q (q (w 0x11aa040c0630101 0x6141c845f78122 0x16c437546bb86a2 0x422362c39b0d83) (w 0xd341d940338066 0x1bae1ce85148213 0xba4176820305e9 0xbb61b985108407)) (q (w 0x3a406380c30249 0xbb426540c781ce 0xbb622c847e824b 0x169a15dc3110575) (w 0xc442e242f58072 0x12ac0a8861c8b4f 0x1bde1b185148deb 0x15a62b685690949))))) (q (q (q (q (w 0xd6417d82130721 0x54c0b546478c8e 0x4f432e414f829e 0x43406086e48cbb) (w 0xb7e16f810c8df3 0x1bf61ab82ff0c71 0x14e237fc5e9076a 0x1512380c36706da)) (q (w 0xcdc0a0470383ee 0xdd424a4141866a 0x125617b8394866f 0x133a138c2710ae9) (w 0x113a382c37506e2 0x1c1e13a845900da 0x9ae05f800f04d5 0x148a16dc2db0761))) (q (q (w 0x148c2e747098b0a 0x3c053816a8b9f 0x7dc34b470b8012 0x1c3601f810c8d2f) (w 0x5a387c1230cc5 0x112200bc0090026 0x138a388c44d0732 0xe42389c5370736)) (q (w 0xe74284435786ae 0x1c2e214870a8e2b 0x73e0e681cf0cb1 0x6360c686710219) (w 0x145a2bac5750721 0x1c0a338c7010dee 0x1c1409246f786ea 0x14441b6852c824b)))) (q (q (q (w 0x4c20b45898b12 0x157a20bc00f0012 0x157e24e851d09ea 0x19f21a8c351071d) (w 0xdac26747018222 0x16f4269470386de 0x6d421045bd8e06 0xe1c2424705836e)) (q (w 0x2fc009870a870f 0x1c5e33883ca8e17 0x1c6605a80b90241 0x10fa349c69309c5) (w 0x121a38dc5070236 0xe6c253471d873a 0xe6c29d471f8926 0xe642724721873a))) (q (q (w 0x122a274c72109d2 0x143429b844d093e 0x24421847218736 0x246356811b0876) (w 0x2c22fbc5f709b9 0x105a0ebc1d70442 0x116c33144178a3e 0x1c960be86728e47)) (q (w 0x5a393c26b0ccd 0xe6c26e40178886 0x151c0c844438a32 0x5fc05a80d901c2) (w 0x53e0a786e48e53 0x10a2395c69f0795 0x10a42bb472d8d2a 0x19b418385ee8aef)))))) (q (q (q (q (q (w 0x1dc336c42b009e 0x1cbe09d84c102da 0x196a398c1f70c29 0x10ac16a465b835a) (w 0x181c0b680cd00ee 0x97403b42d582fe 0x181c0b6833f019a 0x7434540cd82fe)) (q (w 0xb5212ec16f0512 0xbea066c0cd060a 0x604129838f0536 0x41c08281ca85ab) (w 0x9ba303c0f30612 0x1cc056426f82f6 0xd94296473380e2 0xdac29c436386c6))) (q (q (w 0x19121b1c3630a5e 0x64417d81e50426 0x19160c086130266 0x174621480090ba1) (w 0x138a31fc1b70c7d 0xd3425545eb8bd6 0x184c06c81ca8e6b 0x5440a2473782d6)) (q (w 0x18fa16ac61305aa 0xd6e0db831306b6 0x33c30980070289 0xe441ac86e501ba) (w 0x19241a747398db6 0x130405446498ab2 0x9ac0ec842b02fe 0x196c18383550bde)))) (q (q (q (w 0x4ec0cd802f0932 0x1b52054c1af0a9a 0x482009c013014e 0x13a41e54121820a) (w 0xc1e18584b684d7 0x55e38c81570c2d 0x2cc07081b90c2d 0x163c30e86e486ab)) (q (w 0x152e1cd854a8a9b 0x1b92067c01d019d 0x1372374c6130dd2 0x160429c46eb8dd6) (w 0x129e1cc84a68e77 0x1cf629583710a25 0x1cfe236837108d5 0x1d060c88157071d))) (q (q (w 0x195a2c9c5930891 0x56c38342d985b2 0xafe15f86a88caf 0x19821adc0b906b5) (w 0xf442e6466186ea 0x79e0f386508b9b 0x9a20fac69f03e9 0xda4128426984ce)) (q (w 0x28e05180c684a3 0xe1a063c1bf0b55 0xb0c1e540918122 0x6fe0df816086d3) (w 0x18720c8c1810321 0x163c37a461d8b1e 0x19860e086608ca3 0x1a5a0f3c20f03cd))))) (q (q (q (q (w 0x70c1b4420f86e2 0x3de18880f686d3 0x19e234bc4290e4d 0x972354c1b50e32) (w 0x174212ec16d0dba 0x9740bf81c505b6 0x5e412142db8c92 0xc7c1928349068e)) (q (w 0x1852121c37f070a 0xe6424584650dda 0x90a1a4c6710e56 0x1184299811b0c4e) (w 0x13e429d84490942 0x1c5a121c6710692 0x90c28c85150732 0x1cec29e42438d3e))) (q (q (w 0x90c1a4c6710d3e 0x11842c084648487 0x145229dc69f051e 0x90c29d85190b02) (w 0x90e338869f0692 0x33432d826f0c25 0xe6c2bf8479019b 0x10ba1a4c48b0e56)) (q (w 0x4ec066453b851e 0x13840fb84da819b 0x1bb41cd80cd0aff 0x3342df458184f6) (w 0x16fe03584650736 0xe6c29e828f08c9 0x16fc2c080cd0dae 0xd2612183490e56)))) (q (q (q (w 0x1cac1cd80cd09b9 0x153c12183490a32 0x120c1c385d2819b 0xb1a121c4890866) (w 0x17a42ac834f0dc2 0x6bc3548349856e 0x10ea2acc0cd070f 0x9e22c0c449073a)) (q (w 0x139c27184e10652 0x1422194c39d0dae 0x189c08d85bf8d5e 0xca603583290a66) (w 0xca4230839d08a9 0x1372194c72b0b02 0x156419485150c46 0x1b2a194c2430d3e))) (q (q (w 0x156615482a7027a 0xa3c16045d1867e 0xa9c18285d08583 0x142a2e9c24b056e) (w 0xb0413e852f03ee 0xb0634f806b0ba6 0x115c2e9c1f70b59 0xb04217845d08be)) (q (w 0x14442ed85008583 0xb0428b84410a26 0x33412183290152 0x9c416340cd8a9e) (w 0x18ec2e286bd0492 0x5bc09c80770016 0x191406e82f70daa 0x3340c0858f0e82))))))))) (q (q (q (q (q (q (q (q (w 0xafa135c69f04d6 0x1bf427742718dde 0x9ac0d782b70bd2 0x15942b542c1819a) (w 0x36430b83a90c76 0x1ba4255829f058a 0x163c16086e50e72 0x9ac06686a90302)) (q (w 0xb060c0872e84d7 0x120c242827108f9 0x90426d427188fe 0x1ad439083250876) (w 0xcd417782ad042e 0xe2c2e286bd0db6 0x4f403b800b08e6 0x161c06086d502de))) (q (q (w 0x1a9416081810b1e 0x46c29b4329819a 0xcd6349839b089a 0x1cac19a83290885) (w 0x9ac16086a504e2 0x76419c4271819a 0xc4417e85c50653 0x15b41a682c5075e)) (q (w 0x6042c7826b04e2 0x46c2c3426b819a 0xcd62c4826a84e3 0xea623f83710905) (w 0x19f4060870f0da9 0x162c28281a50236 0xdc4298844509c2 0xb7c1a94443877e)))) (q (q (q (w 0x110428885010236 0x1cf439f86a50886 0xb04135869f0752 0x169a135c0cd066a) (w 0x5bc09e80770016 0x15b42c787350daa 0xd3416283af0302 0x60419a826b0ada)) (q (w 0x3c00940cd819a 0x1ca405f872d0012 0x6042c783770356 0x3840c840098206) (w 0x90415f4013816a 0x1bc4357850c817f 0xadc2b34103889a 0x1ac2f884b084d7))) (q (q (w 0xa3c25984b908a2 0x12fc02984b308a2 0x128a160c0cd02aa 0xb7e1d281ab035a) (w 0xcd622486270b7d 0x40e19a83990205 0x14cc19ac3990a6d 0xd8c39581030887)) (q (w 0x110c08d87108207 0xd8c34f81030796 0x40c0fa81548207 0x14ac08d84448207) (w 0x3c42eb80a682ab 0x196c13784c10a8e 0xb04081813b0d62 0x1b9406c86e8814f))))) (q (q (q (q (w 0x1aba081c71901e3 0x138c0fac43b0d26 0x138417883a509b6 0x5540c6426f89c6) (w 0x162c28281a5007e 0xe6c1b286e708da 0xe940dd826f0bfe 0xd4c226418d814e)) (q (w 0xe94160c50d04df 0x29c0c685370de2 0x136c17881f4831b 0xc2c01941f589c2) (w 0x9040728323008e 0x1a9422281550216 0x17fc1b284110a0a 0xce0e481c503ea))) (q (q (w 0x95c2dd85c30c19 0x5fc0bd803283eb 0x29c1d2818d0376 0x14ac2a584e28067) (w 0xce05381bb0066 0xcc29b86f10581 0x432019c0a7074a 0x9041e5834b05ca)) (q (w 0x1224352844b0236 0x14bc29a850b0b62 0xe9429e84e70736 0xa9a019c033014e) (w 0x6840c740a784ae 0x174421e8624831b 0xe1c01942c184ae 0x40a054c0330152)))) (q (q (q (w 0xe7439541038392 0x19e40bf84930b9e 0xd6c1b181030396 0x40e01980a9074a) (w 0x17b408d85a1058d 0xa9c13485eb04fe 0xf2c2c082b703ae 0x6ec374807300e2)) (q (w 0xd6c1b181c505b6 0x6d405483a5019a 0x1742081c0330206 0x1adc24441c9856e) (w 0x72612b81c883af 0x33412b82b70c62 0xcc08180a9074a 0x2a638e84788067))) (q (q (w 0x336249839d0b9d 0x40e296839d09c1 0xb6e299839d09c5 0x1b02172c1f10c05) (w 0x15241fb43638246 0x8bc1b043878276 0x25411080f5096e 0x1c5426d40f5859a)) (q (w 0xd8602c8608845f 0x1a121fbc42b01b5 0xe6c2bf442b82a2 0x15402b44438dda) (w 0x11461cd850c80af 0x7bc21186210d85 0x128e003861e8927 0x124c251819302e1)))))) (q (q (q (q (q (w 0x93c00e81fb071a 0xa64142848f050e 0x124e005856100e6 0x7ec0f786530d55) (w 0xa14143838d049e 0x2c2b080730532 0xb0c28141fb8926 0x93c31a44818902)) (q (w 0x2c2e1801b050e 0x120c16185048927 0x121416185068947 0x16ec2c284928973) (w 0x11cc1c544bf84ae 0x158403984810926 0x124e24084928a03 0x13f40cb8315096d))) (q (q (w 0xc560f5807302da 0x5cc25b863d0c41 0xeec0b8816f032e 0x5cc31e4197878a) (w 0x65c00e8315050e 0x128c25c858305e2 0x1404249838b043a 0x12fc0fd83c50776)) (q (w 0xaea00ec56100e6 0xcac0f7419783c6 0xfd4161849683c7 0xadc1ca862483f7) (w 0x171c15485e70b86 0xaee12b858505b2 0xad415981e30581 0xaec01882a70392)))) (q (q (q (w 0x1a2c0b281fb0022 0x7432e833f0bde 0x14320e4c2570b0a 0xd720f1c48b0586) (w 0x7bc30c833d0db6 0x88415382b70566 0x170c00e866b015a 0x16140e481db0b76)) (q (w 0x160a15dc56104ae 0xccc0b283930c06 0x18640f882c90576 0xacc0f784b90946) (w 0x19ac0568221054e 0x170c142853f003a 0x16140e481db0b76 0x1a820e4c56104ae))) (q (q (w 0x1a2a15dc00d012a 0x740fd807104b2 0x9410a40718ac2 0x3c40e5402585f2) (w 0x87c15340f18372 0x7ee008827f0b86 0x85624382c30a11 0x87e1e083bb0745)) (q (w 0x84436d85950b05 0x170c0f782c70476 0xbc25b830b0622 0xadc15382ab049e) (w 0x88400881c90776 0x1c425c84a30902 0x5cc1c042c18ac2 0x7bc0f386070b06))))) (q (q (q (q (w 0x7ec16386210b22 0x93c01784b707ee 0xeec31682a70556 0x44166801d078a) (w 0x12e425184810442 0xb040f181c9042a 0x3c20f3c56100e2 0xa0401280b502fe)) (q (w 0x12dc079802f055a 0x170c157821f0616 0xacc00882b503de 0x3407a80db0902) (w 0xd0c00e822103ce 0x78c0e482150b06 0x762b080710582 0x90c161871b0649))) (q (q (w 0x160c178801d0476 0x15f425c84a30776 0xbdc0c082d4803b 0x7bc07a801d07e6) (w 0x79c15a82b30b86 0x15840e484810582 0x76038800d0022 0x960ec81d50505)) (q (w 0x11f423486c109b5 0x10fc161843280e3 0x11dc16184c881b7 0x46c2d5401d803a) (w 0x36c2be84a30d4a 0x7600e83c90972 0x181206dc175089d 0x195c17640f1852e)))) (q (q (q (w 0x3d614c802481e7 0x18142e182570b75 0x115a0e4c2930ace 0x17401141d5851e) (w 0x1a22011c085010e 0x560ed81d9002a 0x21607b80ff096d 0x14da0f1c01d0795)) (q (w 0x14d20f3c3d1079a 0x109a0fdc3cd079e 0x79c29e421580a2 0x142c1e8850683cf) (w 0x12241e88484843f 0xa061e8844a8487 0xb0629783d10a55 0xb0e1bd837907a9))) (q (q (w 0xb561e882410895 0x10e20f3c1fb03cd 0x13420fdc4450192 0x15a2176c52b0192) (w 0x9142bb42f981be 0x9ee00e827a848b 0x9e213ec01d04f9 0x7411a4279803a)) (q (w 0x8de00e8236846b 0x8e2119c01d0465 0x742a84239803a 0xcce00e86b4862b) (w 0xb7a1a1c01d0749 0x7401942df803a 0xce1dc8614803b 0x11da194c1db0651))))))) (q (q (q (q (q (q (w 0x130a079c45901e6 0x1b413d435d8bf6 0x6fe06481be86f3 0xdee23681a509c1) (w 0x8d21c0c5630b65 0x6f42364393842e 0x11020dec4e10906 0xec15f4195832a)) (q (w 0x142429684350747 0x121c22485150a66 0xeee1a98448874b 0x183a1e0c15b0b79) (w 0x6bc00443c58b96 0xbbc1dd84bc8013 0xf0426983b90db6 0x162414c85090a66))) (q (q (w 0x134c1dc801c8777 0x1da1ddc3bb0782 0x5ba006c005001a 0xa1c1ca820d0c16) (w 0xf2636d801c8783 0xed21e5c21d0b85 0x93c0f78311010a 0x13ec15e82a70556)) (q (w 0xa6407840858a46 0x3c614984fb0a46 0x8da15ec69f05e9 0x1ac13e42f58482) (w 0xfce01d8234879b 0x17a21fac03d0d4d 0xe4a1fbc35902a6 0x5cc19543938076)))) (q (q (q (w 0x9f42bd8238884f 0x8ec11a443f80de 0xe243094459858e 0x12061e7850c8713) (w 0x1992249c58903c5 0x6141a8449782a6 0x17540ca84b286a3 0x12cc34884cb0192)) (q (w 0x128e1cc81e2832b 0x50a0cac1950a21 0xc2c2c6405980b2 0x6c42fc83b08967) (w 0x16d4151833c8363 0x6560ca85128763 0x78a10cc2250431 0xe425d44b9873a))) (q (q (w 0x10b225fc485088e 0x79c11d842d8516 0x72614b81c88997 0xcc15b8513058e) (w 0x79c11d84f70462 0xd401684cb0a0e 0x111c22f846f011e 0xaaa280c4bf090a)) (q (w 0x12ea2a3c08b056e 0x20c02185498216 0x138a032c05b00ca 0x44436481cb031a) (w 0xf540c6c1730a92 0x7c0c680868a93 0x8f4283401f80ce 0x127427a854880cf))))) (q (q (q (q (w 0x3ec02240878a3a 0x1ec057859b0132 0x1e60bc817700f2 0x17405781130975) (w 0x147424e80430112 0x1e425d810b022e 0x7c1ed8067010e 0xadc163828b00ca)) (q (w 0x8ec28e849d09ea 0x117c29a81e708de 0xef425f8485088e 0x10940cd401f876e) (w 0xadc0d785b50552 0x19604586ad0087 0x79c0328501003d 0xa9c36582a8803f))) (q (q (w 0xccc2e1851280f3 0xed428f84f70622 0xccc0e4851280f7 0x8ec27b82b7058e) (w 0x30416182ea810f 0xee40b6816b00c6 0x2642cf84d08133 0x13d429585070462)) (q (w 0xef41dc851d093a 0x198c09184bb044a 0x6840e281af09c6 0x68c1fc4099876e) (w 0x51433180e7064e 0x48c28e849d09c6 0x3ec116834881f7 0x14425d86a9018a)))) (q (q (q (w 0xbac17380c102de 0x79c23783b9076e 0x43425d40c58a56 0x31207dc1110182) (w 0x18c16185070462 0x127427a816b02de 0x117c23784470a3a 0x8940f380650a6a)) (q (w 0x132c1ea40c58396 0x127427a817500d2 0x21c112846f0a3a 0x1214223845f0a6a) (w 0xf520a2c4bf03ce 0x13d40628173085a 0x89411d851d093a 0x12fc03280870132))) (q (q (w 0x111c237845f0a6a 0x7c0a284d1090a 0x8c4283417783ce 0xb0c0bb80c105d6) (w 0x11bc28e849d09ea 0x117c29a8087044a 0xee425f81e7088e 0xb1414341778a56)) (q (w 0x105c18980cf076a 0x5c4289817b02fe 0x5dc031806b02da 0x12fc03280870132) (w 0x11bc22f853503ce 0x5142688485088e 0x58c07d81ca819f 0xc4c33d863e82c7)))))) (q (q (q (q (q (w 0x5ec0bf841706b6 0x13440678163018a 0x26410b80e5028a 0x12fc032801f010e) (w 0x117c29a81e7077a 0x196242844708de 0x6bc27180e90975 0xac15b82c700f6)) (q (w 0x8ec0f3801f00ca 0x98c04d401f897e 0x8041ff806580be 0x1ac13c86150446) (w 0xb1c289828b0b8a 0xe7c15b83d30c1e 0x147c27b851d09ea 0xddc22f83b90476))) (q (q (w 0x23c2238035003e 0x11203dc48508de 0x157c011802101aa 0x26c0d381a900be) (w 0x147424e84f5013e 0x9e412585ba8047 0x144c14585c500d6 0x147c27b860f058e)) (q (w 0x185c26840878476 0x1fc02283370222 0x19c011404580fa 0x6c289806b008a) (w 0x67409180ab0546 0x138c0ff81990d0e 0x26c0d081a50b96 0x21c15782c5013e)))) (q (q (q (w 0x147c27b807b0a6e 0x9c00f845f0772 0x111c01a802d01ca 0x1214237808f097e) (w 0x8141008614805b 0x13dc111843680f7 0x19203ec23b0a3e 0xa3404182790082)) (q (w 0x1ec03e83ff00be 0xadc307851300d6 0x147427a853707a6 0x11bc22383b90476) (w 0x121400f837708be 0xa2c035808280fb 0x1fe30782c70a26 0x21e035828d0105))) (q (q (w 0x994044824b084d 0xa140b980808113 0xcc429940818656 0x98404082570546) (w 0x172c04385130112 0xe84271807f058a 0x27402081a1034a 0x1fe158805f0136)) (q (w 0xedc11d851f09ee 0x117c23784470772 0x7e42954081890a 0x104041805b07ba) (w 0xa1c15780630046 0x144c148860f0532 0x11bc223823b093a 0x1004016837708be))))) (q (q (q (q (w 0x19640f881dd0826 0x2041f2840d048e 0x147427a801f00fa 0x12fc19984bf090a) (w 0x1ec1e285128047 0x147c27b802d83fe 0x19c01140418476 0x111c24283b90082)) (q (w 0x105a011c01f08be 0x17640e281ab092a 0x19c2234041833a 0x19e25f833280b7) (w 0xcbc171810f0975 0x7e42578401068a 0x14fc12585330a56 0x13d411c81f10506))) (q (q (w 0x7fc29b851d093a 0x172c02080e50a0e 0x144c3078299056e 0x22c356805b00ce) (w 0x8ec28f84f70046 0x12fc1de83b9076e 0x8e00f846f090a 0x101c25d80cb0005)) (q (w 0x127427a82eb0436 0x91c1fe840c8083 0x14aa02dc2250432 0xee409582ef0082) (w 0x95c1e685128083 0x7fc02d82310082 0xb142e582b30496 0x23c2a382ab055a)))) (q (q (q (w 0x147c27b808b011a 0x117c23784850772 0x8c1128217003e 0x9f4146840e8083) (w 0x16e1dc806b0066 0x19e01182250435 0x13d411f807f07f5 0x8ec28f84f70a3a)) (q (w 0x1f623783b9076e 0x102c03e802d048d 0x101c202840307a6 0xee411d851f09ee) (w 0x7c1bb845f088e 0x12140208023044a 0x1a8c0ff85ca805b 0x183c157809b00be))) (q (q (w 0x147c27b851d09ea 0x104112801f08be 0x19c223846f006a 0x1f6011823b005a) (w 0x1a8c032828d04f1 0x1f4289806b00f6 0x117c1dc851d09ea 0x12140208023044a)) (q (w 0x11bc0168067006a 0xcb40224065888e 0xa404d80d30342 0xb1c1f282af0836) (w 0xcc13e828b051a 0x147427a806b00b6 0xd400083770772 0x42c08b855e8067)))))))) (q (q (q (q (q (q (q (w 0x12ec02e805f0352 0xadc014809b0a6e 0xcc289860f055e 0x14ac032823f0462) (w 0x89400f845f0476 0x121425f83bd0082 0x19c01a80230056 0x8e223846f005a)) (q (w 0xeea014c28f06f1 0xadc274402d86d6 0xd60e080528067 0x1b6c08d85cd0a71) (w 0x1d410884bd0a5a 0x7bc31c8297058e 0xc2c188853304d2 0xaac153802f096e))) (q (q (w 0x13ec29184150442 0xfa2020c2b70892 0x10615b8041009e 0x116414f85af0a71) (w 0x9640f7851508c2 0x148c154824b04aa 0x85c243803b09f6 0x14ca022c2b70b72)) (q (w 0xadc2dc8217093e 0x18a202dc509090e 0x7bc31c8237052e 0xc442998269086a) (w 0xaac153802f096e 0x10402d84150442 0xec15b84fb0a46 0x1062248509090e)))) (q (q (q (w 0x1cc2e483010331 0x13bc2da81af0ab6 0x7bc163804108e6 0xadc27d824f0b86) (w 0xe4c155405b8a46 0xb1c11d844900b6 0x142427d85230b86 0x10202dc487056e)) (q (w 0x89c27782ab08e6 0x3c415b82c70c42 0xa9c2dc805a80bb 0x10202fc05d056e) (w 0x1742e182a50036 0x10602f84fb0a46 0x104154804500b5 0xadc284805d0892))) (q (q (w 0x11601681e28083 0xbec0f282130ae9 0x16e099813b033e 0x4e405580f500ed) (w 0x122c1d1851880bb 0x17e1208353079e 0xc5c12f82670721 0x4ec009805a80cb)) (q (w 0xed417f82a68027 0xbdc2e582a880b7 0x1cb40c880650326 0xddc36986c90396) (w 0x594005858f00e6 0x4ec02e81390266 0x1940b2801280cb 0xadc2a0805a80cf))))) (q (q (q (q (w 0x4ec09c80670bd2 0x194004805d00e6 0x16e14a80768013 0x2202ec27f0c5d) (w 0x17415d40658ade 0x1a6c1c8805b0452 0x18b42c78011000a 0x4e40b2800900ca)) (q (w 0xa741ab40058276 0x60c328816e8013 0x14099813b0852 0x13841cd853080b7) (w 0x60434a870a80bb 0xbe4372406586ee 0x1a942c3406781b2 0x14c0e184b080d7))) (q (q (w 0x1ee360847c80a7 0x1a4c21d847508f1 0x14341cd807080fb 0x43406086e50ad2) (w 0x136c00e81810d4a 0x48c02986a70e36 0x1fe0cb86bc80e3 0xe6c284850d069a)) (q (w 0x68422d8663073a 0x136c27581810396 0x20438c80708103 0x740c0858f0246) (w 0x1ae035847c80e3 0x1c6c03886d50182 0x1c602986a7003a 0x20620b83d10841)))) (q (q (q (w 0x304353871b00d5 0x1c8c26d405380a6 0x129407081cb0342 0x14c36a86e50246) (w 0x5fc05a8071076e 0x2d406c85a480d7 0x1432041c17f0166 0xedc26d846900f6)) (q (w 0x1c404186d50246 0x1204283406b80d6 0x1c4035821e80f7 0x21e10f807080d7) (w 0x1ba2044c3630da9 0x6dc30b81210d72 0x60403586a906be 0x84c305406b810e))) (q (q (w 0x4d435d83510daa 0x1c4035807a810f 0x185c009873680d7 0x87c00e40138302) (w 0x1b54002816e80e3 0x14c047c181011b 0xe1a029c06b00e2 0xe22035c0070cda)) (q (w 0xefc398407185ee 0x26e05c81b28133 0x2761df81f7087d 0x190a04fc6010d4d) (w 0x7ac0cb40c5804a 0x9601286e28197 0x42a067c21d01ed 0x70c08740d38386)))))) (q (q (q (q (q (w 0x3c60e0815e81d3 0x6fa07bc0a10935 0xf441c2410b86e6 0x2261cd80888257) (w 0x32a099c38d0845 0x5f432340cb83be 0xefc1db8382826b 0x4ee06482508273)) (q (w 0x5160d783b10335 0x79a0b1c2d105d1 0x720b2c01d056e 0xb3c040417183ce) (w 0xd220bbc171003a 0x5dc0bf80b10982 0x10c04a80930d52 0x5940b88565035e))) (q (q (w 0x2940b180ae8087 0x4a409781f907b6 0x2840738663046e 0x1a4c04881cf01d2) (w 0x8ec013867d007e 0xb1c05880c10d4e 0x9fc03981a1029e 0x97416083b30082)) (q (w 0xee41db834f04be 0x2d42b2801d077a 0x1e4134817f01a2 0x14c0b881650086) (w 0x161c0488662804f 0x1a9c0d0803f00fa 0x48c21280c10766 0xedc029816d02de)))) (q (q (q (w 0x1e40bf801d077a 0x1060b881650086 0xaac21282ff075d 0x1dc00c847302d6) (w 0x1e401382570082 0x5fc021817102ca 0x8d418d801e8033 0x9e353803f0b0e)) (q (w 0x10600c817f06c1 0x1540b480c1004d 0x85c02082a9009e 0x14c0bf80190b72) (w 0x660b2801d077a 0x111a00fc2d5003d 0x7c1f980278502 0x16e410b8053003a))) (q (q (w 0x3ec0b5404182ca 0x197a02ac4df0856 0x95c02a8081069e 0x117c29a85af0a26) (w 0x5c40b2801d077a 0x1aa41a740558496 0x1c1428b85e904ae 0xd22039c26902e2)) (q (w 0x144c0bd81c504ae 0x7dc03983d100aa 0x9c1a5803b0582 0x7c020807904d2) (w 0x59400e80530032 0x74121804302e2 0x7613886a68033 0x1a5a00fc0bf09b9))))) (q (q (q (q (w 0x232020c1af0932 0x15a408686e90182 0x6dc0e586a70222 0x2e41de80190302) (w 0x174c22640438166 0x1561e780530916 0x1b3437240438086 0x15b400b80e101ba)) (q (w 0x18541458725072a 0x14c12086ef085e 0x5e00c83b90302 0x60404686770d91) (w 0x60403340738032 0xafa033c0b50032 0x5e02981f7002e 0x14c2021c04300aa))) (q (q (w 0x1a9a02ac043079e 0xef40608077821a 0x90432082348103 0x15b404b82c5088a) (w 0x5bc372813d001a 0x14c03980810daa 0x3613a80190302 0x1114006811b0d4d)) (q (w 0x19400c400d877a 0x3405a813480cb 0x10c02a800d8032 0x6040a5808c80ab) (w 0x1ae437c83bd0032 0x72c35381210222 0x2cc05c83bd036e 0x14c400c818100aa)))) (q (q (q (w 0x72021c3cf0086 0x60404680c1077a 0x41437d401d8032 0x1cc0db86c900ab) (w 0x20600c81810a32 0x122a048c20d0c15 0x740b380ef0cce 0x24414380c5001e)) (q (w 0x94c1ca815701ba 0xddc34a80810532 0x640c0808d079e 0x15c400283c0801f) (w 0x204226829900e6 0xf3c00780190302 0x15b407086e8800b 0x60414c83950e4a))) (q (q (w 0x1ae437c400f8032 0x60405c81050d4e 0x7608883bd0032 0x74033813507e1) (w 0x10c00281c7001e 0xca403f40738032 0xddc34a86e5069a 0x1fe00c84df0302)) (q (w 0xa64220827108fd 0x30406e86a70c9e 0x137c0db806500fe 0x141de80730c2e) (w 0x15e2039c0190086 0x44403b40818a7e 0x30404081cb00ef 0xa0c13486df02d6))))))) (q (q (q (q (q (q (w 0x904129834b03e2 0x1464245844d0532 0x604029800500e6 0x10c1e783bd0032) (w 0x10e35286a6800b 0xf8a002c005077a 0x11c0a38021006e 0x7408880650092)) (q (w 0x7600c81810396 0x740db81b500c9 0x144c14c864e803b 0x1fc010c2bf01ba) (w 0x111c00e80670a56 0x14c1f3802308be 0x127428e801906ee 0x7600284bf073e))) (q (q (w 0x23436480c100ed 0x640c084bf003a 0x14aa00ec005077a 0x185c0d584170042) (w 0x1a9c08681110da6 0x604029808d0182 0x184a010c3bd0032 0x22436280830246)) (q (w 0x111c01d802109c6 0x7429b8023090a 0x1400c818100a6 0x11c41e7846e800b) (w 0x5c14c846a803b 0x19406e846d0c9e 0x14c218803b0032 0x1423886a908ce)))) (q (q (q (w 0x1c043534017879e 0x11c400b81b70396 0x640c0805308ce 0xf3c0608005077a) (w 0x1ae200bc00508de 0x6dc37281cb0242 0x23c0c080b90166 0x7dc00640218032)) (q (w 0x119c007834b08d6 0x10c4021824100fe 0xef4029802108de 0x6400b808f000a) (w 0x3e01e80be801b 0x16002800d0039 0x3841c786df00f1 0x1b540b781cb00a2))) (q (q (w 0x2d405980830372 0x3616280190302 0x11b429886c50905 0x5442ac854c802f) (w 0xbec309838f0dbe 0x6414f8181001a 0x21c1aa400d858a 0x1b84108813305f6)) (q (w 0x7600c8181072a 0xb7a010c3550031 0xde029839b04de 0x78c1b883a70a61) (w 0x5a01bc1a1006e 0x17c24140178cd2 0xc2410b80170866 0xd0c03881230d8e))))) (q (q (q (q (w 0xdc0e580fd020a 0x21c01082fb00ca 0x94c1a08053000a 0x640c0839505de) (w 0x7416382af04ea 0x13a42494017801a 0x5e00b8275000a 0x14c4307837b0d9d)) (q (w 0xa010c51100ba 0x3ac07b83ef024e 0x63c33180a10056 0x47416986170342) (w 0x1abc18e8111023e 0x127c0e7834b03f2 0xd4c01d82410032 0xb64022400380a6))) (q (q (w 0xbbc001808b0bee 0xe00c8181072a 0x78c30586190059 0x10c422684410112) (w 0x840c083950006 0x94c1a0801d002e 0xe00c8005001a 0xc21983530d4d)) (q (w 0x340c0839505de 0xe0298019000a 0xe0428c86190789 0x5c00184e90736) (w 0x1a540068395003a 0xe00c818106ee 0x7436f80710789 0xa641e4802504a6)))) (q (q (q (w 0x640c083770d2a 0xec00f800d800a 0x136421d84e108f2 0xe0dd80530006) (w 0xe6c0f1800d0e79 0x13dc27185370b62 0x192001c0050006 0x6436986170356)) (q (w 0xc0098018801b 0x5b4035855c8027 0x16c30e80dd0c9e 0x6b40d5800d09fa) (w 0xc0468013038e 0x640c083770d2a 0x1425c83a48007 0x3041a1807d0376))) (q (q (w 0x193c39a82990b12 0x185c0db806501ba 0xc364807f09be 0x1ba2002c0190302) (w 0x6042b48067026a 0x154032400d8032 0x6bc25580d906b2 0x604002800d011a)) (q (w 0x1c32001c0190006 0x85419e40058b62 0x4e01f80e8801b 0x5e12d813f067d) (w 0x138200cc0030d39 0x177200ec4c306e6 0x34a00fc109020e 0xe74269402181ca)))))) (q (q (q (q (w 0x2ec06640258986 0x18e2016c0bd016e 0xde0f4821d0572 0xa6c166821d0109) (w 0x171201ec4fb052a 0x13a427d803d006e 0xc4414a4037805a 0x99c0178639096e)) (q (w 0xf611082a70556 0xc441da862b096d 0xae401e8045843a 0x136401684e90b8a) (w 0x11201bc037073a 0x12dc15c85e3005e 0xbe10e84e90622 0xf626c839d09f5))) (q (q (w 0x13a401b83f70ce5 0x8442d4856a808b 0xedc01982c70476 0xbc01b802d09d2) (w 0x11e17782db007a 0xc4c07f80330769 0x1262748045019a 0xdc019c033058d)) (q (w 0x334189856b0412 0xf401784e9008a 0x6dc1da402d805a 0xca017c2830542) (w 0x7dc10b82330476 0xb401786eb045e 0x12425b80370206 0x13a402280cd0626)))) (w 0xdc0238395030e 0x5b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,183),(2,2914851302415557509151),(4,139104932765880),(6,9003105598140916899991),(7,4169428079254035619857),(9,355810211904405535),(10,133603750527158),(11,1094498968694907027),(12,63),(13,118761685926023),(14,102266796171322),(15,1139547611231649965),(16,770141927713792014),(17,8657961041),(18,1089973376619864118),(19,16644055056),(20,4464643538427195088921),(22,136905439527035),(26,516151),(32,1139513522142937256),(33,507919),(43,133605830647955),(44,1089987120515678387),(46,138550948356198),(61,16912490574),(76,37178269378793632556113945),(77,9335142475223409205418),(78,544730795554941606588886278158),(79,1490990),(81,247607957310063223079140941863),(83,133605428486346),(84,133053390217246),(85,873796743799586950),(86,124804368777350),(99,463901001410535438),(101,16980541645),(103,1139534964297400475),(105,216198623455862798),(109,66524279136286),(113,136905573990569),(116,211692274780987406),(118,1342104577746755594),(120,4353683833213707083798),(121,14362787863),(122,16711868611),(128,139100771688619),(132,1139547611231649980),(133,463901001544753174),(144,15906250920),(146,14362787959),(149,4464643552723128221752),(152,14905523218638552064018),(155,1094478076094881962),(156,4538444041465041969177),(157,36573806464468972835561497),(160,1121529912039489715),(161,1089971177462849682),(162,1139544862452310194),(170,6845505583),(196,1116996073896149165),(202,14362787926),(216,1139540460647653546),(222,837736607745802282),(232,1522279351851835410),(234,66526426882126),(235,74958123714078413764886558),(241,70376932425790),(246,139104932790485),(250,1094500068206641346),(253,100058712563728),(254,14564253830),(257,891353100413998297987756130342),(261,1094500068206264470),(263,3837386685927263756335),(277,1121530463204909240),(282,43985767317518),(283,43985767284750),(289,16644055070),(290,76473745663674068514472104),(294,23757471843),(296,4464503913093844484121),(309,2072805),(310,1026942225639727298),(315,4353895520541424107599),(317,531473140380385302),(318,531472590289027094),(330,9187505488733838868674),(350,508932599234945041),(351,463918595744325646),(352,16644055142),(357,4353683833214512390166),(358,1982691),(368,31738103113952861629046798),(370,896282853884354658),(374,100063074705447),(377,13282196222757367775272),(378,508950193299922958),(380,1139547611231297705),(381,15638003880),(387,133054464344173),(391,136903225057464),(394,68727597850686),(404,16376553667),(410,138546720432240),(430,837769590141747247),(436,4722915986900672438303),(445,102262970826813),(448,1597626),(453,1679514),(459,100060793004071),(468,14362271774),(470,1139547611231699126),(477,16241320050),(483,136904768725176),(485,1026940026482155714),(491,14315123789751604543522),(492,2312442300355490579888528234397714),(495,15089887040847405711394),(496,14647165183078376472610),(501,3186987),(502,3219755),(504,963869287847886934),(506,43434870185999),(516,3318099),(520,98967590600806),(526,2434166482744992868098160277864488),(532,1026919683100868776),(533,139102986346675),(542,133605831188693),(545,1135009368933851207),(552,138546720129083),(569,12483518599),(570,216198623187427345),(582,1117010367546597430),(583,133605160050823),(584,819735405792378934),(587,136904768463029),(588,16980418748),(591,508950193568473105),(593,576529479699947582),(595,9297969755651815989363),(601,139104597008493),(602,14094393483),(631,139104060407995),(669,66526426882064),(671,133605160050886),(673,2287612463763440263185),(674,4353895526037841174575),(681,136353804632183),(682,16644489335),(683,73450582312183234219262006),(685,118211527385238),(690,1802435),(691,16980418780),(694,1139547611231617208),(697,139100771729562),(701,14764630091),(707,216198623187427342),(710,139104597409979),(711,16711983288),(713,133048557756431),(715,103366642786347),(716,102816753819802),(718,1135043453391888414),(721,36574359754197344006119446),(726,508950193300037649),(727,544983389170819097),(731,133605092835482),(733,1720525),(736,118211594494102),(737,1026940026482163906),(738,1121521666105114818),(739,14094540954),(741,125359158264002),(750,1139547611231781084),(751,35667111987164161644027926),(752,133605160050838),(754,3800277003555106447374),(759,1094498968359362743),(761,297137346941367964621597106216),(762,136903627784342),(765,837701420219498543),(766,1116992771199459367),(770,76473708765682323615711426),(775,136903963369680),(776,1089975025887764626),(778,4353827965996116467737),(781,15906521293),(786,9298276039463033012434),(793,139100771664026),(795,9335115471767922434203),(796,1089992070465749194),(799,16980541613),(805,1139547609687875765),(806,8929070911221921120426),(810,873796744135131270),(816,391843957598109727),(817,549472143847866394),(819,139100771729578),(820,3800421135787424604191),(823,299617156619161784526542594073),(826,9335174022963406774466),(830,355810761995763743),(831,837769594638655542),(832,102816485294234),(833,133605831155925),(837,118211594076294),(838,133605831139506),(839,8966135551548611543186),(841,102258474098735),(844,136905573990589),(846,1491007),(850,385039),(851,507950),(857,134156727894231),(860,1139547611231781052),(861,136905506881717),(863,972895731106365586),(868,139100771778736),(870,1139547607473193129),(872,138550948356126),(876,1116992769119412278),(889,100065961238662),(891,3800470679781707800623),(895,9335174030659921035452),(897,12214788211),(900,15369650290),(905,138550948356208),(909,5234892847),(911,9297996781647895527547),(920,35667112104275346087731225),(921,1022435325195247754)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2575812,get4 s2575812 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2575812 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xfd2017c67f09ad 0xc0ca40338786 0x2d417d8496806f 0x116109856c807b) (w 0x11e232839b08a9 0x1362024c45109b5 0x172c029c4ff0736 0x15615b839b0a52)) (q (w 0x7c4221853f006d 0x1b442d6844c80b7 0x16c1cd80490e26 0xb415b8055053e) (w 0x1a9c34985fa80ab 0xadc1e18003005e 0x2ec38f402f80aa 0x17202ac0bd016e))) (q (q (w 0x16ec12583bf04ee 0x154024828b0b8a 0xe6c226405d80a6 0x87414a405f8876) (w 0xb402e8037014e 0x14e02a8053005e 0x195402780ad067d 0x6c11082850552)) (q (w 0xbd202ac0a704ae 0x1c4c02f80490066 0xce016805300b6 0xca42b385c501c5) (w 0xcc2ee8311069a 0xf2024c02f005a 0x9140a98497008a 0x7c08485670092)))) (q (q (q (w 0x7e016802f0066 0x152016c2f10255 0x13cc28d80a70796 0x155414a848e805f) (w 0x88402887330156 0x22c2db820b0b8e 0xce419e81230cc6 0xbc15783a70682)) (q (w 0xe6c279851b04ae 0xb8411b402f8772 0xbc410740338d4a 0x9141a680e2807b) (w 0xfac00080ec808b 0x4da000c3d707b2 0xbe436640498356 0xd340a280490852))) (q (q (w 0x14e2ce81d68093 0xba006c00d0721 0x341a6853106f6 0x65412b82990bea) (w 0x62c1b783bb06ea 0x361b9815b0aaa 0x12c098840903a1 0xc01a84d2805f)) (q (w 0x16e064852c8097 0x12c1dd806902c2 0x202ec00309a6 0x57c08a81190292) (w 0x12842c380e902c2 0x16c02583bb0a42 0x62c00184d300d2 0x14cc25e848708c2))))) (q (q (q (q (w 0xba000c4bd0b26 0x46c002402f868e 0x172002c449090e 0x13e400282bd0146) (w 0x112400184d30a42 0x12f42308533090e 0x6284800109ca 0x35c103837d0839)) (q (w 0x12e0b98660800b 0x1d202dc5b70001 0x18fc022405d88e6 0x2022c6bb069a) (w 0xec28540658d1a 0x40404d40678896 0x4840c4406b8006 0x6bc00184ef0212))) (q (q (w 0x1ae03582b70166 0x1ae41d683030091 0x1ac0d784990006 0x38406f83c68093) (w 0x1c603580410d9a 0x484364407386b2 0x163403880b5029a 0x134030407180e6)) (q (w 0x6140ac404d84e6 0x37c070822a80c3 0x13403080410d9a 0x6bc03980710336) (w 0xc04277404180d6 0xc020864b0c9a 0xb2a020c1af0092 0x942024c0d30b2e)))) (q (q (q (w 0xe4217844b03f6 0x3240ba845c809b 0x1342c380490bfa 0x122409d84828093) (w 0x12a026c44f08ee 0x4440aa81cb0192 0x126001804d0092 0xdfc18f83410965)) (q (w 0x133c17883d10236 0x1b6426a843909a2 0x27c34e80f30092 0x1042a981af032a) (w 0x35408640498006 0x111a025c0c30cc2 0x1342026c44d079e 0x18600184d7079e))) (q (q (w 0x1ae28e83cf0a4d 0x1c624583cf0909 0x14dc298811b0bc9 0xf4426a40738072) (w 0x14aa03ac00309a2 0xaa203bc531079e 0x42c0de4079856e 0x1fe19f800080fb)) (q (w 0x1fa040c2b70ac9 0x20e12582c9065a 0x216026803900e1 0x5408486750089) (w 0xee42ef40158006 0x1172036c06d077a 0xe408d85870192 0x114c217844f08be)))))) (q (q (q (q (q (w 0x8d403d40398006 0x93409680ed0056 0xfbc20c841f0406 0x57c0a483e107be) (w 0x8c08b811302c2 0xf3c2c380e9093a 0x1dc03480730192 0x1ac026808500e2)) (q (w 0xd72011c3bd0772 0x1e2026c0030d26 0xc2fa86bf009e 0xa641bb80390046) (w 0xaac02e855a80d7 0xed418882ff03de 0x1ac15b82590c1e 0xc14c80f503da))) (q (q (w 0xe401180410932 0xadc37f405d86ee 0x10424c801500ba 0x561bb80390046) (w 0x17616283ab0d31 0x1414222849f0905 0xc2410b806d0a56 0x1f2035c327059a)) (q (w 0x4096806b01ca 0xddc01183b70bba 0xc0798195009a 0xbfc1d68638809b) (w 0x104001804d05fa 0x1740e280090342 0x261bb80390046 0x92416680cf0715)))) (q (q (q (w 0x183c14c830f008a 0x7142c7805d0012 0xe40118015036e 0xc1c190400986ee) (w 0x16b41188033042e 0x150c07284c9093e 0x11dc21c83bd0236 0x11200ac003099e)) (q (w 0x541a680cb0b8a 0x133426384d100c2 0x72a004c0030012 0xf4422f4015829a) (w 0x168c29a402388c6 0x90c23a80690236 0x1d416080c9004e 0x8c00483bd0772))) (q (q (w 0x261de86a70012 0x78a011c33b0001 0x2419240278012 0xe600483688067) (w 0x2020c0090945 0xc9c0a1404584ae 0x1760048384809b 0x2030c0090645)) (q (w 0x17bc0004069827e 0x1b6312800080d7 0x1812038c43d0001 0x1a0c0004075864e) (w 0x1e6347800080ef 0x203dc5570001 0x1acc000407d891e 0x21e1058000810b))))) (q (q (q (q (w 0x2044c3270c99 0xc9c054408b83ea 0x15e02b8000811b 0x1842047c0a70001) (w 0x5040004091864e 0x15602a8000812f 0x2012c3270049 0x240294017802e)) (q (w 0x62f080008013 0x135a029c32700b1 0xa5c1498075062a 0x135434e84c7099a) (w 0x12401240598532 0x6541b6869d004e 0x10426b402580b2 0x1640ca836d004a))) (q (q (w 0x14404340258d3a 0x10603c806500ae 0xad430d86370b8d 0x11414c85c300da) (w 0x124202bc07700ca 0x171c14a807d096a 0x1940348045098e 0x1f202cc4cd0082)) (q (w 0x15e04a807b00ae 0x1962668041098e 0x1c402c82b700d9 0xaa202cc065008a) (w 0x131c020805900ae 0x23a02bc045099a 0x131c26685c3043a 0x7f4000405980fa)))) (q (q (q (w 0x164248804f0512 0x11404782a90062 0x131c266826c8063 0x13c35f40318062) (w 0xc4000830500b6 0x9ea018c04500ae 0x49401c801f091a 0x3cc0ca84cf03ee)) (q (w 0xe601884c90952 0x3b201ac0350999 0xf4208404f81f2 0xdd4042850e807b) (w 0x133416e82d706de 0xf428f40578006 0x21404b83f10a4a 0x9ac25380230e12))) (q (q (w 0x140c26682dd05ae 0x2dc00180350d4e 0xd401380bd0176 0x72011c0570006) (w 0x8c2e1400d801a 0xd6011808a803b 0x1512011c0230081 0x12b427881d3039a)) (q (w 0xf41b984f0807b 0xf400184c4807b 0x43408d844c807b 0xe6429880c90786) (w 0xe64286803f066a 0xe6424583c30d4e 0x106001839909ae 0x132021c3c30085))))))) (q (q (q (q (q (q (w 0x16ec00e40578856 0x9a00ec04500aa 0x640ae40278032 0x1662e0803480ab) (w 0x432032c0190cdd 0x6408740698032 0x1d600c816080e3 0x94203bc0190d4d)) (q (w 0xf400240798032 0x6600c804a800b 0x12006c15b0019 0xd9c014400585a2) (w 0xf61b280648053 0x9a025c3a9004d 0x5d422b40658e06 0x1bc03a40858a16))) (q (q (w 0x22e0928026810f 0x1212047c00d004d 0x48c04140098012 0x1d606486f700ea) (w 0xe2041c08d004d 0xadc00e403980de 0x166022805880df 0x236273839b0a79)) (q (w 0x142a045c0310115 0xec29d409783aa 0xc032403b80ce 0x19e001808f0116) (w 0x1dc06486930cf9 0xc27084c309b6 0xe402c80368117 0xe600180630702)))) (q (q (q (w 0x1bc03b807300bd 0xe04045839d0736 0x25c016405980ce 0x141c282850b010a) (w 0x16bc2bd849e805b 0x14ac297845d088a 0x27401d827a80bf 0xb415b805f03ee)) (q (w 0xa4023402d877e 0xdc016808d0886 0xe7401c801f00b2 0x10e2014c0670116) (w 0xdc016c1f70b5a 0x133c26884c90062 0x22c1ce80030052 0x7c047402980ce))) (q (q (w 0xc60068082803f 0xe6014847b00dd 0xe401b828f00b9 0xa424182f1001a) (w 0x1214227803102ea 0xc600f80290912 0x3424480db0011 0xa402540098052)) (q (w 0xb141728282801b 0x8c00e80450592 0x11ec0018009001a 0x121424186d10912) (w 0x2600f80310052 0x11da006c30d0be5 0x2600180290012 0x254004401d8316))))) (q (q (q (q (w 0x8e0498008803f 0x22014c1af0011 0x18cc004403180d6 0xe603d8008806f) (w 0x2201dc6c90011 0x199c00440478b32 0x16604480088097 0x2202ec1b10011)) (q (w 0x15cc0044017802e 0x126024800880bf 0x13a004c6810011 0x54026401d803a) (w 0x1c34540158122 0x124026805300a2 0x104013400780be 0x1e00380418e06))) (q (q (w 0xda015c02b0469 0x1412010c0770042 0x120c0108077007e 0xee023803a806f) (w 0x14c401b80478222 0x10c0638076806f 0x1c0328399006e 0x394009850c809b)) (q (w 0x32401d83990012 0x1c0328399006e 0x26026811100ee 0x444004803b0915) (w 0x1941cc8007009a 0x135c02180208013 0x11dc26b80470732 0x1c03283990012)))) (q (q (q (w 0x2603a827c800f 0x44407280150095 0x172009c06900e2 0x39403080590616) (w 0x55422280d30482 0x4c17680c9072e 0x8c03b80290086 0x56020800700ca)) (q (w 0x19402180230025 0x120c0648041000e 0x6a009c077002a 0x8c02580570546) (w 0xaf421c40158092 0x1dc012801501ca 0x134400f80230922 0x1c020801308ee))) (q (q (w 0x7dc00440078006 0x1c03780488013 0x16c18280168027 0x403e86bf0de6) (w 0x600380450006 0x561cb80790a15 0x1c01a82970001 0xcc00680608003)) (q (w 0x11140aa824105ea 0x362958077051a 0xbcc00e83ed0835 0xaf401980610056) (w 0x7cc22281550482 0x14c4295800d0c2a 0x3603b803f06ee 0x34004c00900ed)))))) (q (q (q (q (w 0x3603b803f0032 0xe5c352871b0b0d 0x2422e40178006 0x1dc0098017001a) (w 0x409280f3032a 0x3c21940098006 0x2423e8483090a 0xc000819500ee)) (q (w 0x133c01684d08013 0x65400484770992 0x152004c0030002 0x5d409c85af005e) (w 0x36298852f051e 0xa3418c82250009 0x83c15f867d01e2 0x3406486690132))) (q (q (w 0x540038077007e 0x240ca80770026 0x40798125004e 0xdf410740058006) (w 0x3240fb866104f6 0x1422b846308ba 0x494079819500ee 0x1600480030002)) (q (w 0x113c241803d0911 0x40ca8077000a 0x1cc2002c0090006 0x132422984cf091a) (w 0x494004800508ee 0x60018001032a 0x2c000400383b6 0x1e0ec8000800b)))) (q (q (w 0x2004c1e10001 0xc4263400b8022 0xc003836b06e6 0x21c276400d8002) (w 0x1b403f80f50246 0x3404084ff0732 0xc003800109e6 0xc401c80c90012)) (q (w 0x13cc04084ff0732 0x2c002800308f6 0x340138001000e 0x3b800109e6) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h80 h95 h96 h109 h111 h112 h117 h123 h125 h128 h143
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R u112 (R u96 (R u80 Z813 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z819 80) 96) 112)
  have u76 := (R u112 (R u96 (R u80 Z822 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z823 80) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2575812 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u34 Z1800 34),Z3641,(R u1 Z12 1)⟩,⟨(R (R Z586 u16 16) u140 140),Z2211,(R Z3974 u79 79),(R (R Z586 u16 16) u140 140)⟩,⟨(R u82 Z1109 82),(R u119 (R u117 Z2730 117) 119),(R Z4103 u103 103),(R u82 Z1109 82)⟩,⟨(R u96 Z1427 96),(R Z3093 u188 188),(R u96 Z1427 96),(R u96 Z1427 96)⟩⟩,⟨⟨Z158,(R u117 (R u109 Z1898 109) 117),Z3823,Z158⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z2307 109),Z4011,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R Z1231 u72 72) u87 87) u120 120),(R (R Z2882 u55 55) u184 184),Z4147,(R (R (R Z1231 u72 72) u87 87) u120 120)⟩,⟨Z1500,Z3190,Z1500,Z1500⟩⟩,⟨⟨Z366,Z2021,(R Z3907 u72 72),Z366⟩,⟨Z917,(R u63 Z2401 63),(R Z4033 u87 87),Z917⟩,⟨Z1282,Z2965,Z1282,Z1282⟩,⟨(R u63 Z1572 63),(R u63 Z3239 63),(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R u34 Z2119 34),(R Z3937 u76 76),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨(R u82 Z1009 82),Z2604,(R Z4059 u115 115),(R u82 Z1009 82)⟩,⟨(R Z1367 u155 155),Z3017,(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨(R u98 Z1732 98),Z3488,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u98 Z1826 98),Z3668,(R u65 Z26 65)⟩,⟨(R (R Z591 u16 16) u140 140),(R (R Z2222 u111 111) u123 123),(R Z3979 u79 79),(R (R Z591 u16 16) u140 140)⟩,⟨Z1126,(R (R u117 Z2751 117) u125 125),(R Z4111 u103 103),Z1126⟩,⟨(R Z1444 u76 76),Z3112,(R Z1444 u76 76),(R Z1444 u76 76)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1936 98),Z3868,(R u1 Z212 1)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R u109 Z2325 109) u111 111) u125 125),(R Z4017 u87 87),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1242,Z2918,Z4152,Z1242⟩,⟨Z1520,Z3221,Z1520,Z1520⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),(R (R (R Z2060 u72 72) u103 103) u120 120),(R Z3915 u72 72),(R (R Z378 u16 16) u136 136)⟩,⟨Z935,Z2488,(R Z4038 u103 103),Z935⟩,⟨(R u18 Z1290 18),Z2978,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R u63 Z3246 63),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩⟩,⟨⟨Z518,(R u98 Z2148 98),(R (R Z3949 u78 78) u103 103),Z518⟩,⟨Z1037,(R (R Z2616 u55 55) u179 179),Z4064,Z1037⟩,⟨(R Z1388 u95 95),(R u63 Z3025 63),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u98 Z1739 98),Z3496,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1837 98),Z3704,(R u65 Z30 65)⟩,⟨Z621,(R Z2244 u48 48),Z3984,Z621⟩,⟨Z1182,(R u117 Z2787 117),(R Z4118 u115 115),Z1182⟩,⟨Z1478,(R (R Z3120 u123 123) u128 128),Z1478,Z1478⟩⟩,⟨⟨(R u65 Z238 65),Z1959,(R (R Z3896 u72 72) u78 78),(R u65 Z238 65)⟩,⟨(R u82 Z901 82),Z2348,(R (R Z4022 u87 87) u103 103),(R u82 Z901 82)⟩,⟨Z1260,(R Z2935 u185 185),(R Z4157 u115 115),Z1260⟩,⟨Z1533,(R (R Z3225 u125 125) u128 128),Z1533,Z1533⟩⟩,⟨⟨(R u65 Z446 65),Z2093,(R (R Z3922 u76 76) u87 87),(R u65 Z446 65)⟩,⟨Z970,(R u34 (R u18 Z2557 18) 34),(R Z4046 u120 120),Z970⟩,⟨(R u82 Z1323 82),Z2995,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u63 Z3269 63),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z554,(R u98 Z2160 98),(R Z3960 u78 78),Z554⟩,⟨(R u117 Z1058 117),Z2652,(R Z4091 u115 115),(R u117 Z1058 117)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3035 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1746,Z3559,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1874 u45 45),Z3774,(R u65 Z128 65)⟩,⟨(R (R Z692 u16 16) u142 142),(R u112 Z2255 112),Z3996,(R (R Z692 u16 16) u142 142)⟩,⟨Z1189,Z2878,Z4123,Z1189⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 Z3125 63),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z308,(R (R Z1984 u55 55) u167 167),(R Z3901 u72 72),Z308⟩,⟨(R u82 Z910 82),(R u109 Z2363 109),(R (R Z4028 u87 87) u115 115),(R u82 Z910 82)⟩,⟨Z1273,(R (R Z2959 u123 123) u125 125),Z4165,Z1273⟩,⟨(R Z1551 u78 78),(R u63 Z3233 63),(R Z1551 u78 78),(R Z1551 u78 78)⟩⟩,⟨⟨(R u65 Z452 65),(R u109 Z2103 109),(R Z3929 u76 76),(R u65 Z452 65)⟩,⟨(R u82 Z997 82),(R u98 (R u82 Z2583 82) 98),Z4052,(R u82 Z997 82)⟩,⟨Z1337,Z3004,Z1337,Z1337⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3324,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨Z568,(R Z2193 u171 171),(R Z3965 u79 79),Z568⟩,⟨(R u18 Z1083 18),(R (R Z2695 u115 115) u120 120),Z4097,(R u18 Z1083 18)⟩,⟨Z1414,Z3088,Z1414,Z1414⟩,⟨Z1765,Z3633,Z1765,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 Z1802 34),Z3661,(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z587 u16 16) u140 140),(R (R Z2217 u111 111) u123 123),(R (R Z3975 u79 79) u115 115),(R (R Z587 u16 16) u140 140)⟩,⟨(R u82 Z1113 82),(R u117 Z2733 117),(R Z4107 u103 103),(R u82 Z1113 82)⟩,⟨Z1429,(R Z3094 u188 188),Z1429,Z1429⟩⟩,⟨⟨Z159,Z1905,Z3848,Z159⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z2309 109),Z4012,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1235,(R (R Z2883 u55 55) u184 184),Z4148,Z1235⟩,⟨Z1506,(R Z3198 u190 190),Z1506,Z1506⟩⟩,⟨⟨Z372,Z2027,(R Z3911 u72 72),Z372⟩,⟨Z922,(R u63 Z2402 63),Z4034,Z922⟩,⟨Z1285,Z2966,Z1285,Z1285⟩,⟨(R u63 Z1573 63),(R u63 Z3240 63),(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩,⟨⟨Z512,(R u34 Z2122 34),(R Z3938 u76 76),Z512⟩,⟨(R u82 Z1011 82),Z2610,(R Z4061 u120 120),(R u82 Z1011 82)⟩,⟨Z1369,(R u63 Z3019 63),Z1369,Z1369⟩,⟨(R u98 Z1735 98),Z3491,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1827 98),Z3689,(R u65 Z27 65)⟩,⟨Z618,Z2223,(R Z3980 u79 79),Z618⟩,⟨(R (R Z1153 u55 55) u151 151),Z2753,(R Z4112 u103 103),(R (R Z1153 u55 55) u151 151)⟩,⟨Z1447,Z3117,Z1447,Z1447⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1937 98),Z3890,(R u1 Z213 1)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z4018 u87 87),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1247,Z2919,(R (R Z4154 u115 115) u120 120),Z1247⟩,⟨(R u96 Z1527 96),Z3222,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R u1 Z426 1),Z2064,(R Z3916 u72 72),(R u1 Z426 1)⟩,⟨Z936,(R Z2513 u53 53),Z4039,Z936⟩,⟨(R u18 Z1297 18),Z2990,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u63 (R Z3247 u55 55) 63) u191 191),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩,⟨⟨Z519,(R u98 Z2151 98),(R Z3950 u78 78),Z519⟩,⟨(R Z1046 u53 53),(R (R Z2619 u55 55) u179 179),(R Z4080 u103 103),(R Z1046 u53 53)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3029 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1740 98),Z3517,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1839 98),Z3729,(R u65 Z31 65)⟩,⟨(R u109 Z663 109),(R u112 Z2250 112),Z3986,(R u109 Z663 109)⟩,⟨Z1185,(R u117 Z2788 117),(R Z4120 u120 120),Z1185⟩,⟨Z1479,(R Z3121 u123 123),Z1479,Z1479⟩⟩,⟨⟨Z247,(R (R Z1979 u55 55) u167 167),(R (R Z3897 u72 72) u79 79),Z247⟩,⟨(R u82 Z906 82),(R u112 (R u109 Z2356 109) 112),(R Z4023 u87 87),(R u82 Z906 82)⟩,⟨Z1262,Z2947,(R Z4162 u120 120),Z1262⟩,⟨Z1535,(R (R Z3226 u125 125) u128 128),Z1535,Z1535⟩⟩,⟨⟨(R u65 Z447 65),(R u109 Z2096 109),(R Z3923 u76 76),(R u65 Z447 65)⟩,⟨(R u18 Z974 18),(R u34 (R u18 Z2560 18) 34),Z4047,(R u18 Z974 18)⟩,⟨(R u82 Z1325 82),Z2997,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z3290 u32 32) u48 48),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z558,(R u98 Z2161 98),(R Z3962 u79 79),Z558⟩,⟨(R u117 Z1059 117),Z2671,(R Z4092 u115 115),(R u117 Z1059 117)⟩,⟨Z1394,(R u63 Z3036 63),Z1394,Z1394⟩,⟨Z1751,Z3560,Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1877 u45 45) u53 53),Z3794,(R u65 Z129 65)⟩,⟨(R (R Z693 u16 16) u142 142),Z2257,(R Z4006 u115 115),(R (R Z693 u16 16) u142 142)⟩,⟨Z1192,Z2879,(R Z4142 u115 115),Z1192⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3128 63),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z309,Z2011,(R Z3902 u72 72),Z309⟩,⟨(R u82 Z912 82),(R u112 Z2367 112),(R (R Z4030 u87 87) u120 120),(R u82 Z912 82)⟩,⟨Z1274,(R (R Z2960 u123 123) u125 125),Z4166,Z1274⟩,⟨(R u63 Z1568 63),(R u63 Z3235 63),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨Z460,Z2106,(R Z3933 u76 76),Z460⟩,⟨(R u82 Z998 82),(R u98 (R u82 Z2586 82) 98),(R Z4053 u103 103),(R u82 Z998 82)⟩,⟨Z1341,Z3013,Z1341,Z1341⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3325,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z573,(R Z2195 u171 171),(R Z3968 u79 79),Z573⟩,⟨(R u18 Z1087 18),(R (R Z2696 u115 115) u120 120),Z4098,(R u18 Z1087 18)⟩,⟨(R u96 Z1421 96),Z3089,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z1781,Z3635,Z1781,Z1781⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 Z1810 34),Z3663,(R u65 Z24 65)⟩,⟨(R (R Z588 u16 16) u140 140),(R (R Z2219 u111 111) u123 123),(R (R Z3977 u79 79) u120 120),(R (R Z588 u16 16) u140 140)⟩,⟨(R u82 Z1115 82),(R u119 (R u117 Z2738 117) 119),(R (R Z4108 u103 103) u115 115),(R u82 Z1115 82)⟩,⟨(R u96 Z1433 96),(R Z3096 u188 188),(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u34 Z1906 34),Z3854,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z2320 109),Z4014,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1236,(R (R Z2884 u55 55) u184 184),Z4150,Z1236⟩,⟨Z1510,(R Z3199 u190 190),Z1510,Z1510⟩⟩,⟨⟨(R (R Z374 u16 16) u136 136),Z2030,(R (R Z3912 u72 72) u115 115),(R (R Z374 u16 16) u136 136)⟩,⟨Z924,(R u112 (R u80 Z2474 80) 112),Z4036,Z924⟩,⟨Z1286,Z2971,Z1286,Z1286⟩,⟨(R u96 (R u80 Z1644 80) 96),(R u63 Z3242 63),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩⟩,⟨⟨Z513,(R Z2140 u170 170),(R Z3939 u76 76),Z513⟩,⟨Z1023,Z2614,Z4062,Z1023⟩,⟨Z1370,(R u63 Z3023 63),Z1370,Z1370⟩,⟨(R u98 Z1736 98),Z3493,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1828 98),Z3690,(R u65 Z28 65)⟩,⟨Z619,Z2227,(R Z3981 u87 87),Z619⟩,⟨(R (R Z1154 u55 55) u151 151),Z2767,(R Z4113 u103 103),(R (R Z1154 u55 55) u151 151)⟩,⟨(R Z1470 u157 157),(R (R Z3118 u123 123) u128 128),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R Z218 u133 133),(R u98 Z1943 98),Z3891,(R Z218 u133 133)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z4020 u87 87),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1248,Z2932,(R Z4155 u115 115),Z1248⟩,⟨(R u96 Z1528 96),Z3223,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨(R u65 Z437 65),(R Z2089 u45 45),(R Z3917 u72 72),(R u65 Z437 65)⟩,⟨Z951,(R Z2538 u115 115),Z4043,Z951⟩,⟨(R u82 Z1316 82),Z2992,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u63 Z3265 63),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z522,(R u98 Z2154 98),(R (R Z3955 u78 78) u115 115),Z522⟩,⟨(R Z1048 u53 53),(R (R Z2620 u55 55) u179 179),Z4082,(R Z1048 u53 53)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3030 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1742 98),Z3519,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1850,Z3756,(R u65 Z32 65)⟩,⟨(R u109 Z664 109),Z2252,Z3992,(R u109 Z664 109)⟩,⟨Z1186,(R u117 Z2789 117),Z4121,Z1186⟩,⟨Z1481,(R (R Z3122 u123 123) u128 128),Z1481,Z1481⟩⟩,⟨⟨Z249,(R (R Z1982 u55 55) u167 167),(R Z3899 u72 72),Z249⟩,⟨(R u82 Z907 82),(R u112 (R u109 Z2357 109) 112),(R Z4026 u87 87),(R u82 Z907 82)⟩,⟨Z1265,Z2948,(R Z4163 u120 120),Z1265⟩,⟨(R u96 Z1539 96),(R (R Z3227 u125 125) u128 128),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨(R u65 Z449 65),(R u109 Z2097 109),(R Z3924 u76 76),(R u65 Z449 65)⟩,⟨(R u18 Z981 18),(R u34 (R u18 Z2561 18) 34),Z4048,(R u18 Z981 18)⟩,⟨(R u82 Z1329 82),Z2998,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3317,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z2170,(R (R Z3963 u79 79) u87 87),(R (R Z559 u76 76) u79 79)⟩,⟨(R u117 Z1069 117),Z2673,(R Z4095 u120 120),(R u117 Z1069 117)⟩,⟨Z1404,(R u63 Z3037 63),Z1404,Z1404⟩,⟨Z1752,Z3613,Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u117 (R u109 Z1886 109) 117),Z3799,(R u65 Z130 65)⟩,⟨(R (R Z694 u16 16) u142 142),(R u112 Z2261 112),(R Z4009 u120 120),(R (R Z694 u16 16) u142 142)⟩,⟨Z1198,(R (R Z2880 u55 55) u184 184),(R Z4145 u120 120),Z1198⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3137 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z310,Z2015,(R Z3905 u72 72),Z310⟩,⟨(R u82 Z914 82),(R u112 Z2369 112),(R Z4031 u87 87),(R u82 Z914 82)⟩,⟨Z1277,(R (R Z2961 u123 123) u125 125),Z4167,Z1277⟩,⟨(R u63 Z1569 63),(R u63 Z3236 63),(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨Z471,(R u109 Z2109 109),(R (R Z3934 u76 76) u115 115),Z471⟩,⟨(R u82 Z1000 82),(R u98 (R u82 Z2587 82) 98),Z4054,(R u82 Z1000 82)⟩,⟨(R Z1364 u155 155),Z3015,(R Z1364 u155 155),(R Z1364 u155 155)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3327,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z580,(R Z2196 u171 171),(R (R Z3969 u79 79) u103 103),Z580⟩,⟨(R u82 Z1103 82),(R u119 (R u117 Z2727 117) 119),Z4100,(R u82 Z1103 82)⟩,⟨Z1424,Z3091,Z1424,Z1424⟩,⟨(R (R Z1795 u103 103) u115 115),Z3637,(R (R Z1795 u103 103) u115 115),(R (R Z1795 u103 103) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 Z1813 34),Z3665,(R u65 Z25 65)⟩,⟨(R (R Z590 u16 16) u140 140),(R (R Z2221 u111 111) u123 123),(R Z3978 u79 79),(R (R Z590 u16 16) u140 140)⟩,⟨(R u82 Z1120 82),(R u119 (R u117 Z2739 117) 119),(R (R Z4110 u103 103) u120 120),(R u82 Z1120 82)⟩,⟨(R u96 Z1438 96),Z3111,(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨Z194,(R u98 Z1932 98),Z3866,Z194⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z4016,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1241,Z2912,Z4151,Z1241⟩,⟨Z1519,(R Z3200 u190 190),Z1519,Z1519⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),(R Z2032 u48 48),(R (R Z3914 u72 72) u120 120),(R (R Z377 u16 16) u136 136)⟩,⟨Z934,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4037,Z934⟩,⟨Z1288,Z2977,Z1288,Z1288⟩,⟨(R u96 (R u80 Z1646 80) 96),(R u63 Z3243 63),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩⟩,⟨⟨Z517,(R u98 Z2145 98),(R (R Z3940 u78 78) u79 79),Z517⟩,⟨Z1025,(R (R Z2615 u55 55) u179 179),Z4063,Z1025⟩,⟨Z1381,(R u63 Z3024 63),Z1381,Z1381⟩,⟨(R u98 Z1737 98),Z3495,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1836 98),Z3697,(R u65 Z29 65)⟩,⟨Z620,Z2233,(R Z3982 u87 87),Z620⟩,⟨(R (R Z1155 u55 55) u151 151),Z2768,Z4117,(R (R Z1155 u55 55) u151 151)⟩,⟨(R Z1471 u157 157),(R (R Z3119 u123 123) u128 128),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1948 98),(R (R Z3895 u72 72) u76 76),(R u65 Z237 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2329,(R Z4021 u87 87),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1254,(R Z2933 u185 185),(R Z4156 u115 115),Z1254⟩,⟨(R u96 Z1530 96),(R (R Z3224 u125 125) u128 128),(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨(R u65 Z443 65),(R u109 Z2091 109),(R (R Z3919 u76 76) u79 79),(R u65 Z443 65)⟩,⟨(R (R Z966 u87 87) u115 115),(R u34 (R u18 Z2551 18) 34),(R Z4044 u115 115),(R (R Z966 u87 87) u115 115)⟩,⟨(R u82 Z1319 82),Z2994,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R u63 Z3266 63),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z531,(R u98 Z2157 98),(R (R Z3957 u78 78) u120 120),Z531⟩,⟨Z1057,Z2647,Z4090,Z1057⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3031 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3521,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1852,Z3765,(R (R u65 Z34 65) u66 66)⟩,⟨(R (R Z665 u78 78) u79 79),(R u112 Z2254 112),(R Z3994 u103 103),(R (R Z665 u78 78) u79 79)⟩,⟨Z1188,(R Z2805 u120 120),Z4122,Z1188⟩,⟨Z1490,(R Z3123 u128 128),Z1490,Z1490⟩⟩,⟨⟨Z261,(R (R Z1983 u55 55) u167 167),(R (R Z3900 u72 72) u87 87),Z261⟩,⟨(R u82 Z909 82),(R u112 (R u109 Z2358 109) 112),(R Z4027 u87 87),(R u82 Z909 82)⟩,⟨Z1268,Z2958,(R Z4164 u120 120),Z1268⟩,⟨(R u96 Z1541 96),(R u63 Z3232 63),(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨(R u65 Z450 65),(R u109 Z2102 109),(R (R Z3928 u76 76) u103 103),(R u65 Z450 65)⟩,⟨(R u18 Z985 18),(R u98 (R u82 Z2577 82) 98),Z4049,(R u18 Z985 18)⟩,⟨(R u82 Z1332 82),Z3003,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3321,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z2191 u171 171),(R Z3964 u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R Z1070 u87 87),Z2693,(R Z4096 u120 120),(R Z1070 u87 87)⟩,⟨Z1410,Z3071,Z1410,Z1410⟩,⟨Z1763,Z3632,Z1763,Z1763⟩⟩⟩,⟨⟨⟨Z146,(R u109 Z1887 109),Z3800,Z146⟩,⟨(R (R Z695 u16 16) u142 142),(R u112 Z2266 112),(R Z4010 u120 120),(R (R Z695 u16 16) u142 142)⟩,⟨Z1201,(R (R Z2881 u55 55) u184 184),(R Z4146 u120 120),Z1201⟩,⟨(R (R Z1499 u95 95) u125 125),Z3177,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z320,Z2018,(R (R Z3906 u72 72) u103 103),Z320⟩,⟨(R u82 (R Z916 u66 66) 82),(R u63 Z2399 63),(R Z4032 u87 87),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1280,(R (R Z2964 u123 123) u125 125),Z1280,Z1280⟩,⟨(R u63 Z1571 63),(R u63 Z3237 63),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z472,Z2114,(R (R Z3936 u76 76) u120 120),Z472⟩,⟨(R u82 Z1007 82),Z2603,Z4058,(R u82 Z1007 82)⟩,⟨(R Z1366 u155 155),Z3016,(R Z1366 u155 155),(R Z1366 u155 155)⟩,⟨(R u98 Z1731 98),Z3328,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨Z581,Z2200,(R Z3970 u79 79),Z581⟩,⟨(R u82 Z1107 82),(R u119 (R u117 Z2729 117) 119),Z4102,(R u82 Z1107 82)⟩,⟨(R u96 Z1425 96),(R Z3092 u188 188),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z1799,Z3639,Z1799,Z1799⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
