import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 155655) (lf 1466419) (lf 50033349713947) (lf 3490135)) (node (lf 113811198828687) (lf 136901614297257) (lf 1080992019110232232) (lf 11678122000)) (node (lf 120409073885339) (lf 47834058006599) (lf 66528306159701) (lf 1425571)) (node (lf 3825541159) (lf 13893157006) (lf 3211543) (lf 15704342595))) (node (node (lf 4764917767) (lf 133603213598867) (lf 6376087639) (lf 3506535)) (node (lf 5570453523) (lf 103916399648923) (lf 129207784521898) (lf 10200834072)) (node (lf 1288081172555055126) (lf 1035945575865450695) (lf 1135043461982863572) (lf 16107462768)) (node (lf 129204361732267) (lf 133604958691475) (lf 3309861) (lf 126458199326806))) (node (node (lf 5033385995) (lf 16443187381) (lf 893029) (lf 3391859)) (node (lf 47832447000599) (lf 8389107757) (lf 139104396091565) (lf 10469269532)) (node (lf 352291) (lf 99740291179273090748661770) (lf 14020102025498287898684) (lf 16107552880)) (node (lf 11611234445) (lf 1761367) (lf 3424567) (lf 16241279077))) (node (node (lf 918828892453707914) (lf 1515577) (lf 1908841) (lf 3375485)) (node (lf 10330428896601853558792) (lf 175925887434800) (lf 1990771) (lf 10940039198)) (node (lf 1368103) (lf 7315497035) (lf 1056881) (lf 12482797626)) (node (lf 11745419407) (lf 2040023) (lf 3522881) (lf 138555109113976)))) (node (node (node (lf 1204359) (lf 32439284424723) (lf 12765570287405265141786) (lf 3440987)) (node (lf 1187857) (lf 33539064487979) (lf 59930565173291) (lf 113259361976336)) (node (lf 120409073868947) (lf 47834057990151) (lf 68727597867093) (lf 12483584058)) (node (lf 7046897705) (lf 7583948817) (lf 3522841) (lf 16912449603))) (node (node (lf 13355835527) (lf 8929061901273685835922) (lf 6376054815) (lf 3391851)) (node (lf 12013723795) (lf 102816351084699) (lf 68726792478797) (lf 10201096216)) (node (lf 1302683) (lf 598087) (lf 2039929) (lf 16644333688)) (node (lf 129205167022219) (lf 133605361344659) (lf 3309863) (lf 136353804124246))) (node (node (lf 11476770955) (lf 31339772796951) (lf 56631493189671) (lf 3178869)) (node (lf 47830836371463) (lf 139100906021021) (lf 1135037413930401964) (lf 10469531676)) (node (lf 1400995) (lf 129207314784459) (lf 139104597409980) (lf 102266795671606)) (node (lf 15906250925) (lf 1540282755446358086) (lf 3359035) (lf 133056342933606))) (node (node (lf 43432789811215) (lf 3825655833) (lf 66527500755017) (lf 3539325)) (node (lf 32437673631771) (lf 175930450837552) (lf 1666395641519816754) (lf 10603749406)) (node (lf 10847144904496058220550) (lf 15906480331) (lf 3227907) (lf 12483076154)) (node (lf 7583703085) (lf 16711868569) (lf 3293509) (lf 7583703085)))) (node (node (node (lf 1335443) (lf 92484965266054652776169490) (lf 14698561690) (lf 3514795)) (node (lf 11879456911) (lf 1414163272303001642) (lf 1630362445917274154) (lf 126453501706256)) (node (lf 10478020865789331144716) (lf 127007486189767) (lf 136905641320661) (lf 14362632278)) (node (lf 12416589993) (lf 63228026216531) (lf 3408159) (lf 126457662455886))) (node (node (lf 92918464454791) (lf 7852204085) (lf 106993846205060452603936802) (lf 3178861)) (node (lf 954862087250813074) (lf 4094124061) (lf 110016824881924623227781164) (lf 10201374744)) (node (lf 1302681) (lf 15638012103) (lf 1693423836756508728) (lf 12483674170)) (node (lf 3288703019) (lf 6241820755) (lf 3309867) (lf 128657491050586))) (node (node (lf 13624270987) (lf 1396146674501828630) (lf 1612345298024710182) (lf 3252619)) (node (lf 118209782145171) (lf 1532087) (lf 62129722695729) (lf 10469810204)) (node (lf 10773348927599370633250) (lf 120410416439435) (lf 139104597409980) (lf 119858981978166)) (node (lf 11879702699) (lf 12617996332616565440534) (lf 3522875) (lf 133056611369066))) (node (node (lf 113809185431691) (lf 3825639449) (lf 108807751488355205353373736) (lf 3441023)) (node (lf 50029859659795) (lf 680003) (lf 134706483585203) (lf 10604027934)) (node (lf 127005875364007) (lf 1695823) (lf 3350935) (lf 133053390143546)) (node (lf 11216124826914660876304) (lf 2040009) (lf 3440975) (lf 11216124826914660876304)))) (node (node (node (lf 1543626759) (lf 133603213615283) (lf 68725718605901) (lf 3359079)) (node (lf 1812111379) (lf 12685107379) (lf 129207851638955) (lf 136349106503696)) (node (lf 1302559) (lf 127008023109831) (lf 134706483601589) (lf 15436374118)) (node (lf 58827831877675) (lf 120410953392339) (lf 3178789) (lf 136353267253326))) (node (node (lf 1812062219) (lf 12416622771) (lf 133056343859362) (lf 3375473)) (node (lf 17044108140551) (lf 68723570860061) (lf 139104127639757) (lf 133051108442136)) (node (lf 1286289) (lf 15638012041) (lf 2072701) (lf 14631157850)) (node (lf 7315267629) (lf 16443416787) (lf 3277107) (lf 138553095848026))) (node (node (lf 15944059559947) (lf 12282388647) (lf 127558852821158) (lf 3449251)) (node (lf 7896026205551489900690) (lf 1499295) (lf 132506990739632) (lf 133051376877596)) (node (lf 1417385) (lf 1053955576194228362) (lf 8658067569) (lf 131953610063926)) (node (lf 11879702671) (lf 1761493) (lf 3408193) (lf 136355548954736))) (node (node (lf 113810124955787) (lf 8120639513) (lf 136904835915977) (lf 83572547584016)) (node (lf 85232590957988797898440714) (lf 1745097) (lf 134156727763122) (lf 133051511095326)) (node (lf 8486322024707362447522) (lf 12322848423038629232654) (lf 3547567) (lf 14362001475)) (node (lf 132503030849681) (lf 1117010369560772760) (lf 3359063) (lf 132503030849681))))) (node (node (node (node (lf 548875) (lf 32439284441139) (lf 12765570287955625001034) (lf 3539287)) (node (lf 6420178585566483398790) (lf 833265998702641304) (lf 1117020816129196200) (lf 100065222246416)) (node (lf 120407194820755) (lf 56630151028807) (lf 66528306159669) (lf 12214255651)) (node (lf 3825606697) (lf 113813011087502) (lf 3375385) (lf 16107044931))) (node (node (lf 4765048839) (lf 6863008549520194945170) (lf 6376087631) (lf 3211625)) (node (lf 12013707411) (lf 12550824107) (lf 1941613) (lf 11678187544)) (node (lf 1288081172555055118) (lf 963883583378350214) (lf 1117027414004367540) (lf 16241279011)) (node (lf 129204227498123) (lf 133605361377491) (lf 3326245) (lf 128657222615126))) (node (node (lf 5033517067) (lf 16443220149) (lf 958565) (lf 3424627)) (node (lf 30238650327059) (lf 8389107741) (lf 132507057627309) (lf 11678220316)) (node (lf 417827) (lf 120410416455883) (lf 14020088509751603462204) (lf 16241770610)) (node (lf 15906218155) (lf 52232641470535) (lf 3506487) (lf 16643981413))) (node (node (lf 1171471) (lf 3825655861) (lf 66528037642343) (lf 3391869)) (node (lf 1261038683667218452) (lf 1441222253529727024) (lf 64329148555315) (lf 11678236702)) (node (lf 56628540153895) (lf 761933) (lf 3162371) (lf 113262180548666)) (node (lf 792729753094504590) (lf 1761433) (lf 3547567) (lf 792729753094504590)))) (node (node (node (lf 1335431) (lf 63225878470707) (lf 120410684874907) (lf 3490139)) (node (lf 26939175854089) (lf 33539064487963) (lf 59930564976683) (lf 117657408552976)) (node (lf 120409073868939) (lf 56630151012359) (lf 112434528969722038816768052) (lf 13825064995)) (node (lf 11879653543) (lf 1728595) (lf 3244315) (lf 117661569302606))) (node (node (lf 11208417415) (lf 3825639475) (lf 6375989279) (lf 3441003)) (node (lf 12013756563) (lf 1548349) (lf 68726792478765) (lf 113259898847256)) (node (lf 10671546511) (lf 7047028807) (lf 1693423836756607080) (lf 16912449571)) (node (lf 6862972516324592599178) (lf 981902380739747986) (lf 3326247) (lf 138552827412566))) (node (node (lf 13624254603) (lf 30239992635415) (lf 1612345848116297798) (lf 3277173)) (node (lf 47832447049751) (lf 139100905971869) (lf 1135039063399170220) (lf 113260167282716)) (node (lf 1466531) (lf 120410282221707) (lf 16980541628) (lf 12214362166)) (node (lf 15906349229) (lf 12617996332616565440534) (lf 3391803) (lf 136354877866086))) (node (node (lf 43432789794827) (lf 8120639543) (lf 66527500754985) (lf 3359103)) (node (lf 50029859676187) (lf 1441222253529727024) (lf 1666395641519685682) (lf 113260301500446)) (node (lf 127005338443943) (lf 13758980237) (lf 3285391) (lf 126456320278586)) (node (lf 3288670225) (lf 2040021) (lf 3342661) (lf 3288670225)))) (node (node (node (lf 89070240874630) (lf 92487031301390908245950482) (lf 14698496154) (lf 3162467)) (node (lf 11879456909) (lf 1414163272303001626) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 10537361549) (lf 113812943986823) (lf 136905641320629) (lf 14630469667)) (node (lf 11879653513) (lf 50033618214931) (lf 3440927) (lf 128656685744206))) (node (node (lf 900812294652502150) (lf 4094074901) (lf 106994141370980030466244642) (lf 3244397)) (node (lf 1237015) (lf 8389107771) (lf 139104396091627) (lf 126454038577176)) (node (lf 1302673) (lf 13490512009) (lf 13872528070710125199416) (lf 1425475)) (node (lf 4094009387) (lf 7852433491) (lf 3326251) (lf 131956025983066))) (node (node (lf 11476885643) (lf 1396146674501730326) (lf 128108608643271) (lf 3375481)) (node (lf 118208171532423) (lf 1532079) (lf 7584194609) (lf 126454307012636)) (node (lf 1384611) (lf 129206509461643) (lf 1056863) (lf 12214640694)) (node (lf 97318524510351) (lf 14430134471) (lf 3277117) (lf 136355146301546))) (node (node (lf 113809185431687) (lf 8120639541) (lf 136905372803303) (lf 3473791)) (node (lf 32437673615371) (lf 811075) (lf 133605898215603) (lf 126454441230366)) (node (lf 127005338427527) (lf 5302214727) (lf 3449251) (lf 136351925076026)) (node (lf 132503030849709) (lf 1646745) (lf 3457359) (lf 132503030849709)))) (node (node (node (lf 2617368583) (lf 133602810945683) (lf 68725718605853) (lf 3408231)) (node (lf 3422740499) (lf 12685107371) (lf 129758144512202) (lf 138548129792016)) (node (lf 17044242358287) (lf 118211393151111) (lf 139104933028053) (lf 15704342563)) (node (lf 58827831861259) (lf 133605092925651) (lf 3195173) (lf 138552290541646))) (node (node (lf 2885804043) (lf 12685058227) (lf 133056612294818) (lf 3457393)) (node (lf 30238650343447) (lf 4094074909) (lf 139104127639725) (lf 136349643374616)) (node (lf 1253521) (lf 1663051) (lf 14020102025498824900700) (lf 1425509)) (node (lf 7315365933) (lf 14295916693) (lf 3309875) (lf 15435874405))) (node (node (lf 24740957921293) (lf 12282388631) (lf 1044962122311188646) (lf 3539321)) (node (lf 7896026205551489900678) (lf 1433759) (lf 16175169712) (lf 136349911810076)) (node (lf 1482921) (lf 1053962173263995018) (lf 1056893) (lf 133053121708086)) (node (lf 11745452199) (lf 16711868629) (lf 3440961) (lf 138554572243056))) (node (node (lf 113811198697611) (lf 66524279021593) (lf 136904835915945) (lf 85771570872336)) (node (lf 120407194837147) (lf 1745101) (lf 133605831098546) (lf 136350046027806)) (node (lf 8486322021408760414342) (lf 13893189830) (lf 3383707) (lf 14630469699)) (node (lf 132503030833297) (lf 1794139) (lf 3408215) (lf 132503030833297))))) (node (node (node (node (lf 9518817198302440800262) (lf 63225610018867) (lf 12765570287955625000986) (lf 3359067)) (node (lf 7600842271574581174410) (lf 1116994424494424216) (lf 1117024664621220008) (lf 102264245534736)) (node (lf 120407194820747) (lf 56630687899719) (lf 68727329415253) (lf 12215148598)) (node (lf 3288670217) (lf 7583948877) (lf 3424537) (lf 16241279043))) (node (node (lf 13355786375) (lf 8929061901273753084066) (lf 6376087583) (lf 3342697)) (node (lf 14161191059) (lf 12550824091) (lf 68727060930667) (lf 100065759117336)) (node (lf 1288081172555022350) (lf 1035941177416278150) (lf 1135041812513849524) (lf 16241680498)) (node (lf 129205167055019) (lf 120410953375891) (lf 3162407) (lf 131955757547606))) (node (node (lf 9597722763) (lf 1499191) (lf 1892455) (lf 3506547)) (node (lf 47830836371475) (lf 95509714816837451367415836) (lf 139104127393965) (lf 100066027552796)) (node (lf 811043) (lf 129206509478091) (lf 139104664527037) (lf 16644423800)) (node (lf 12685025453) (lf 52232641470487) (lf 3522871) (lf 16912449637))) (node (node (lf 17043571204107) (lf 31339772813337) (lf 62129454243913) (lf 3416479)) (node (lf 1261038683667218440) (lf 175930450870328) (lf 64329148424243) (lf 100066161770526)) (node (lf 56628540137479) (lf 893005) (lf 3187075) (lf 117660227125306)) (node (lf 1450033) (lf 16711868617) (lf 3178821) (lf 1450033)))) (node (node (node (lf 1204363) (lf 63225610002451) (lf 14698561738) (lf 3342685)) (node (lf 3288473615) (lf 32439015923739) (lf 1630362445917470794) (lf 119856431841296)) (node (lf 6862900449933387776138) (lf 98530627489893313900199942) (lf 112434676557187076642734132) (lf 13825761358)) (node (lf 11342766217) (lf 50033618231379) (lf 3375389) (lf 119860592590926))) (node (node (lf 13356032135) (lf 4094074931) (lf 1859683) (lf 3457387)) (node (lf 14161240211) (lf 4094124085) (lf 110016382146554406048989228) (lf 117657945423896)) (node (lf 1302671) (lf 860233) (lf 13872528070710125199416) (lf 16912769148)) (node (lf 8633913991695816810658) (lf 1089988771796639890) (lf 3162411) (lf 14630559834))) (node (node (lf 10403045515) (lf 11437233557518980268054) (lf 1612345848116297766) (lf 3309941)) (node (lf 84023517546404981246148614) (lf 139100905906333) (lf 1974385) (lf 117658213859356)) (node (lf 1859747) (lf 129206375243915) (lf 16980476092) (lf 113261912113206)) (node (lf 15906218125) (lf 1540282755446358038) (lf 3473723) (lf 138553901154406))) (node (node (lf 43432789794823) (lf 66524279136297) (lf 66528037642313) (lf 3383707)) (node (lf 50031738724379) (lf 581699) (lf 1666395090623021106) (lf 117658348077086)) (node (lf 127005875314855) (lf 15906480269) (lf 3293443) (lf 128655343566906)) (node (lf 7583703081) (lf 1745049) (lf 3211591) (lf 7583703081)))) (node (node (node (lf 1105927) (lf 92487031319405306755432466) (lf 120410617757850) (lf 3309923)) (node (lf 792713258540826760) (lf 1414163272302936090) (lf 130307900334283) (lf 131951059927056)) (node (lf 12684861595) (lf 127008023060679) (lf 139104664576213) (lf 14631067738)) (node (lf 15637815465) (lf 63227757748243) (lf 3490079) (lf 131955220676686))) (node (node (lf 900812294652559497) (lf 7852236853) (lf 133606435250403) (lf 3342701)) (node (lf 17044108140563) (lf 33539064504349) (lf 132507057873101) (lf 128653061865496)) (node (lf 10537345169) (lf 1908937) (lf 16712114409) (lf 13825851470)) (node (lf 7315234859) (lf 7852499029) (lf 3211569) (lf 133055537627226))) (node (node (lf 13624369291) (lf 1396146124410372118) (lf 128108608413863) (lf 3408249)) (node (lf 118209782210711) (lf 1532063) (lf 13577380161132188991536) (lf 128653330300956)) (node (lf 1417379) (lf 129207314768011) (lf 25636634718) (lf 126456051843126)) (node (lf 11879702695) (lf 14430134423) (lf 3350935) (lf 138554169589866))) (node (node (lf 113810124972175) (lf 3825541145) (lf 132506789404873) (lf 3506559)) (node (lf 50029859659787) (lf 11953940565911115726914) (lf 134156727894226) (lf 128653464518686)) (node (lf 127005875298439) (lf 52232104534087) (lf 3482023) (lf 138550948364346)) (node (lf 97318524493969) (lf 2039961) (lf 3490127) (lf 97318524493969)))) (node (node (node (lf 4764852231) (lf 133603213631667) (lf 68725718491165) (lf 3424615)) (node (lf 5570224147) (lf 12685107355) (lf 129758144512170) (lf 85772107743256)) (node (lf 52228882915351) (lf 127007486173319) (lf 139104933028021) (lf 15704809578)) (node (lf 10994520700901422022666) (lf 118211795902611) (lf 3227941) (lf 119861129461846))) (node (node (lf 5033287691) (lf 12148170901) (lf 827491) (lf 3482023)) (node (lf 47830836387863) (lf 8389107765) (lf 130307900154029) (lf 138548666662936)) (node (lf 86871888822416) (lf 58829979639883) (lf 14020102025498824900668) (lf 15436464230)) (node (lf 11879686315) (lf 2007253) (lf 3359031) (lf 15704342629))) (node (node (lf 774704907479523466) (lf 12282290327) (lf 127558852591782) (lf 3187075)) (node (lf 1253401) (lf 102266796621982) (lf 16175136944) (lf 138548935098396)) (node (lf 1482925) (lf 1679437) (lf 8658034801) (lf 136351656640566)) (node (lf 96218744414351) (lf 14430150809) (lf 3473729) (lf 136355683172466))) (node (node (lf 113810124955783) (lf 94300641405253634983526424) (lf 136905372803273) (lf 86871082516496)) (node (lf 120407060603027) (lf 14228750536) (lf 2007157) (lf 138549069316126)) (node (lf 1384489) (lf 113813011087502) (lf 3211535) (lf 827459)) (node (lf 132503030800529) (lf 51133398278219) (lf 3424599) (lf 132503030800529))))) (node (node (node (node (lf 1138823) (lf 63225878454323) (lf 12765570287955624935450) (lf 3391835)) (node (lf 7600842271574581174406) (lf 1531963) (lf 1925227) (lf 9664225296)) (node (lf 120409073901723) (lf 56630687948871) (lf 68727329415221) (lf 12482723875)) (node (lf 7046832169) (lf 7583948873) (lf 3490073) (lf 16643981379))) (node (node (lf 11208351879) (lf 8929061900174174208146) (lf 6376054863) (lf 3359083)) (node (lf 10403111059) (lf 12550758555) (lf 62129722712109) (lf 102264782405656)) (node (lf 10671579279) (lf 1035945575462789254) (lf 1135043461982617780) (lf 16643981347)) (node (lf 129204361715851) (lf 133605092909203) (lf 3211559) (lf 133055269191766))) (node (node (lf 10403029131) (lf 31339772796967) (lf 57731273482279) (lf 3539315)) (node (lf 30238650327047) (lf 139100906021045) (lf 1080994218401956012) (lf 102265050841116)) (node (lf 1368227) (lf 113813212455051) (lf 16980541676) (lf 16912859260)) (node (lf 11879686285) (lf 47834326425623) (lf 3211577) (lf 131956831289446))) (node (node (lf 17043571204103) (lf 3825655849) (lf 62129454243881) (lf 3441021)) (node (lf 1269787) (lf 175930450870320) (lf 1666395641519816786) (lf 102265185058846)) (node (lf 10846928731713944436742) (lf 7315628109) (lf 3195139) (lf 119859250413626)) (node (lf 3288702993) (lf 14430052505) (lf 3195205) (lf 3288702993)))) (node (node (node (lf 1335435) (lf 63225878437907) (lf 120410617757850) (lf 3318163)) (node (lf 3288473609) (lf 11584825526706189451290) (lf 1630362445917470762) (lf 9664503824)) (node (lf 1286173) (lf 118211393167559) (lf 139104933028083) (lf 14362001443)) (node (lf 15637749927) (lf 63227757764691) (lf 3359007) (lf 13825253454))) (node (node (lf 7305658333200028598407) (lf 7852171315) (lf 63229100089443) (lf 3539307)) (node (lf 14161436819) (lf 4094124077) (lf 110016824868412175078228012) (lf 119856968712216)) (node (lf 1302685) (lf 1646791) (lf 1693423836756607032) (lf 12215238710)) (node (lf 8633913990596238000266) (lf 1089990970819895442) (lf 3244331) (lf 126458467762266))) (node (node (lf 11476787339) (lf 1396146674501828646) (lf 1612345848116068390) (lf 3342709)) (node (lf 118208171532435) (lf 851282596235411612) (lf 7584194665) (lf 119857237147676)) (node (lf 368681) (lf 129207314800843) (lf 139104597409980) (lf 117659958689846)) (node (lf 97318524510375) (lf 1540282755446259734) (lf 3506491) (lf 131957099724906))) (node (node (lf 9961593089371192508422) (lf 66524279136281) (lf 66528037642281) (lf 3408255)) (node (lf 32437673615379) (lf 614467) (lf 134706483716275) (lf 119857371365406)) (node (lf 127004935774343) (lf 129756131049612) (lf 3326211) (lf 131953878499386)) (node (lf 7583703057) (lf 16711852185) (lf 3342667) (lf 7583703057)))) (node (node (node (lf 1006706695) (lf 133602945179827) (lf 68725718605909) (lf 3342691)) (node (lf 1204243) (lf 1414162721943142426) (lf 130307900137643) (lf 133050571571216)) (node (lf 846763051944411276) (lf 127007083520135) (lf 139104664576181) (lf 15435874339)) (node (lf 1400875) (lf 102158438002440724053245970) (lf 3522847) (lf 133054732320846))) (node (node (lf 1138699) (lf 7852171285) (lf 128658297348258) (lf 3285391)) (node (lf 47830433718291) (lf 68723570860085) (lf 132507057873069) (lf 131951596797976)) (node (lf 1286297) (lf 1646729) (lf 136905574121656) (lf 14362722390)) (node (lf 4094042157) (lf 1745107) (lf 3162419) (lf 136354072559706))) (node (node (lf 13624500363) (lf 12416639155) (lf 127558852821190) (lf 3424633)) (node (lf 118209782145159) (lf 1499311) (lf 16175169768) (lf 131951865233436)) (node (lf 1482915) (lf 981897982156300426) (lf 8658067577) (lf 128655075131446)) (node (lf 97318524477583) (lf 118211594469526) (lf 3375425) (lf 133057014022256))) (node (node (lf 113811198713999) (lf 8120639529) (lf 132506789404841) (lf 3539327)) (node (lf 50031738740763) (lf 1679561) (lf 134156727894194) (lf 131951999451166)) (node (lf 6715398561535624495238) (lf 43435743043599) (lf 3514795) (lf 13825065027)) (node (lf 132503030849705) (lf 16711753881) (lf 3342675) (lf 132503030849705)))) (node (node (node (lf 2617434119) (lf 133602945163411) (lf 12839352759550854397980) (lf 3457383)) (node (lf 3422773267) (lf 103916399648939) (lf 129758144315562) (lf 86871619387416)) (node (lf 1288046537603203086) (lf 127008023044231) (lf 139104664330421) (lf 16107044899)) (node (lf 10994736873683535806474) (lf 133605361361107) (lf 3260709) (lf 14362124374))) (node (node (lf 2885902347) (lf 16443154611) (lf 860261) (lf 3359091)) (node (lf 47830433718279) (lf 4094009373) (lf 139104396091597) (lf 86871887822876)) (node (lf 319523) (lf 58829979607051) (lf 14020102025498824769596) (lf 15704899690)) (node (lf 12684992683) (lf 16443416725) (lf 3408183) (lf 16107044965))) (node (node (lf 918828891648401546) (lf 828762948696850582) (lf 127008761233574) (lf 3219847)) (node (lf 31337759301653) (lf 4094107697) (lf 132506990739632) (lf 10603487262)) (node (lf 98967590600866) (lf 6241755211) (lf 1056889) (lf 138550679928886)) (node (lf 11745452175) (lf 1761481) (lf 3506497) (lf 138554706460786))) (node (node (lf 113811198697607) (lf 136901614297269) (lf 136905372803241) (lf 9663963152)) (node (lf 120407060603019) (lf 1630279) (lf 68727597867123) (lf 1425443)) (node (lf 3288670247) (lf 13893189774) (lf 3244303) (lf 15435874371)) (node (lf 797232803100295312) (lf 51133398278171) (lf 3473751) (lf 797232803100295312))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11323f1c1ef0d01 0x18623f2c13f028a 0x19b42c747e78cda 0x4843f5c5d70fd3) (w 0x1fbe027837e8fdb 0x175a3f8c1c106dd 0x1fac17347f38cda 0x1fde07b81208feb)) (q (w 0x17823fcc07706fd 0x15dc2ef45e18af2 0x195a2efc59505d2 0x1fee2ed86578cb2) (w 0x1ffe17487fd8a5a 0x115a400c1ef05d1 0xf9c17e4803886a 0x2016231852a87cf))) (q (q (w 0x201e2bd866b0aa9 0x19aa404c66d0ca5 0x1f9c329480b8cda 0x118c402844b101b) (w 0x172633685c8901f 0x5442f4860f0b41 0x15d430f481185ea 0x194a40ac4511027)) (q (w 0x205e2aa880b9016 0x20242de4819900a 0x206e1a7840c9013 0xdea40ec2ff06f5) (w 0x63c242481f8632 0x136026837e9043 0xdfa411c3510826 0x165a412c2fd068a)))) (q (q (q (w 0x20a609188278af2 0x18ca415c0730701 0x12be257859d0ca2 0x1552416c0270701) (w 0x15e433b482f8cea 0x1b5a418c5970aaa 0xbfc1c048338562 0xb9415886ce906b)) (q (w 0x1b8c0d286e6906f 0x20d603188349073 0x4a41dc0f70245 0x16da110c14b0442) (w 0x84c2cc85b78cba 0x9ac127483d82a2 0xb8e15982e2907f 0x88a120c2410a4d))) (q (q (w 0x70c2a448418472 0x17242eb4843837e 0x211e25984d6908b 0x492424c50f09f1) (w 0x4a425c2e70fd6 0x15ec330484d8e22 0x17ce31e85f2909f 0x17022fac6110be9)) (q (w 0x213c2c745738ae6 0x198c33285d88b1f 0x108437745c185ce 0x214e336860490a3) (w 0x172a2e7c5770b9d 0x21562c885cb8cca 0x4a2e7c5cf0c15 0x214c33047158e2a))))) (q (q (q (q (w 0x2166396801290af 0x17aa384c7090025 0x19c42aa485b8ae2 0x217e1a1841290bb) (w 0x1e721f3c3dd07cd 0x1eaa430c423084e 0x1e2a431c6fd0852 0x1bb2432c6eb0852)) (q (w 0x2196432842b084e 0x14ba2dec66d0b79 0x16f42eb48678ff6 0x170a435c25310d3) (w 0x19642fe486d8aee 0xf3c437c5930bfb 0x21ce33685f890e3 0x15cc2c948758ca6))) (q (q (w 0x1c16382801290ef 0x1ea243cc63d0ce5 0x1bca43dc74f04d6 0x1994331487d88a2) (w 0x15de2bb859490ff 0x5442e3865f0b35 0x8542b585b88b2b 0x1c440af456b8b3e)) (q (w 0x1c46396815e8b8f 0x15c60a885710b45 0x5422d1c2d50e91 0x143c27b44af895e) (w 0x220621a849c8e5b 0x17ec441c6650c0d 0x221e2af86fa910b 0x22263e684730fb5)))) (q (q (q (w 0x1ea2445c3190701 0x11cc3d0488d8abe 0x12fc26d488f8f4a 0x5ac23b845c9123) (w 0x225640985fe9127 0x225e37184290e6d 0xe041bd80510105 0x226643881248107)) (q (w 0x17c244dc6e30e6e 0x10ac37145f18cb2 0x2144376489d8e6a 0x10a4212879c90a3) (w 0xd44206485190a2 0xacc15886dc913f 0xb9c3f9866a9143 0x228e16187f38aaa))) (q (q (w 0x22963b582b10da5 0x229e36c82b10ee1 0x22a636182c30e8d 0x22ae37d84250f6d) (w 0x1e62456c463089d 0x1ea2457c6fb0856 0x492458c6fb0852 0x165413e45df8bbe)) (q (w 0x1c04009427d8f86 0x1c3638680128b2b 0x1be4459c42f0de9 0x22de26184d6916b) (w 0x22e60c5818f09b9 0x1dac37980e90da5 0x22f630886749177 0x137245fc8310249)))))) (q (q (q (q (q (w 0x15d431d48c1866a 0x6fc0e5849e8aeb 0x189e33686268c77 0xc741c048c38ca6) (w 0x231e23084dc918b 0x18fa321c6590c85 0x128c26d48c98cda 0x233625184d89197)) (q (w 0x7fa467c31b0701 0x189c33048d18322 0x190433285be91a7 0x213e427863e91ab) (w 0x15ec46bc6530a61 0x236e43f865491b3 0x237617288450525 0x166446fc65d0ac5))) (q (q (w 0x14ba470c151000a 0x13fc37d48e38a02 0x1906332864091cb 0x942473c8c90ca5) (w 0x14ba46ac4e911aa 0x18fe31f857b0ca6 0x202429748e98aa6 0x23a427583c504a2)) (q (w 0x128c26b43c58aa6 0x239647286fc91d3 0x158e2b285630009 0x14c22b2c4ff09d5) (w 0x1aea475c2531012 0xa52476c26904d6 0x51c0bc48ef908a 0x23c6135872e82f3)))) (q (q (q (w 0x1742479c1070821 0x53421c45798af2 0x14c02a84a08873 0x23d6251853c8ba3) (w 0x128247bc34f06fd 0xf1247cc04f00a2 0x118c46b48fb89fe 0x23f6231853091af)) (q (w 0x237247fc4b30939 0x152a46ec5530562 0x240e27e89018556 0x2372482c4b30a8d) (w 0x82c27649078416 0x242e1de85229213 0xb94486c86904a1 0x244627e854a921f))) (q (q (w 0x18b2489c1090821 0x90c2a3462d8c7a 0x82c14949158a9a 0x24662518546922f) (w 0xa42314c6650c51 0x11d426b491b8af2 0x1f40408594923b 0x24861a78414923f)) (q (w 0x1d02400c5531001 0x154c47e49238fc6 0x2496252854091fb 0xf5c18783d905f9) (w 0x24a61db82fc924f 0x187220ac3a30829 0x2041bf492b8cb2 0x24b619783248103))))) (q (q (q (q (w 0x135c26d81950905 0xf641ef82fc925f 0x24ce0e282ce9263 0xbf249ac31b07ad) (w 0x1d43f1493787e2 0x24ee11d82ce9273 0xa0a49ec12d06fd 0x18b424842398472)) (q (w 0x15ec3308540927f 0x1446f85e48af7 0x82447048df85ea 0x54c00949418406) (w 0x1e34210878a82a7 0x79426f478b90c2 0x250e1de854690c3 0x1cda4a2c3b70819))) (q (q (w 0xa4a4a3c735084e 0x108439c49498af2 0x9a4351494b8e6e 0xcbc191494d8e5e) (w 0x25461cf8410929f 0xf5a4a9c34f06f5 0x21a41744955865e 0x15ac0a8495784a2)) (q (w 0x10a405e81208ad7 0x256e332859092b3 0xacc14988550245 0x1554405852e92bb) (w 0x19ba4b0c4ff12bf 0x258e2aa84031106 0xd624b2c43509e9 0x259e208840d00aa)))) (q (q (q (w 0x25a612888770249 0x25ae2ad82c305c9 0x25b62af886705c9 0x13b24b7c5610aa9) (w 0x1812146c493051a 0x129424649718af6 0x94199803292e7 0x25d623984dc8667)) (q (w 0x237a303c95b0c0d 0xbf21c9c393071a 0x231a4adc3f307da 0xba429888c783ca) (w 0xfac49b497784f2 0xcf40758406926f 0x25ee074812092f3 0x20a4bec31907ad))) (q (q (w 0x1324bfc381004e 0x9e4298404d80aa 0x12e424d49818d46 0x13e24c2c3451307) (w 0x21b430049878402 0x262643b825090db 0x12cc3a3498b8242 0x26362ae85570e82)) (q (w 0x263e1e6886f0249 0x32c438c8710241 0x264e23b84589323 0x45c361499582da) (w 0x14ec29e841b0556 0x155445e8600932f 0xc1c4ccc3cf117b 0x267641887f69337))))))) (q (q (q (q (q (q (w 0x1b0a4cfc66f0aa9 0x199433749a18592 0x268e2aa866f8cc6 0x17ac17a49a58a76) (w 0x269e330853c8bd7 0x5bc4c949a98cda 0x11620b7c15f0996 0x21e430f4993805a)) (q (w 0x118c43cc44b0aaa 0x203429849ab8e82 0x1cf43a084630896 0x1c6038837e901b) (w 0x1cc24d6c2fb1261 0xc9c1bd49af8566 0x184430049b1935a 0x26d606589989367))) (q (q (w 0x1cc433582b30af5 0x15ee37182d50aaa 0x19be2aa866f0a81 0x19da0d4c1a90441) (w 0x15ec1ff82b31292 0xb541e487310aaa 0x12cc30887470c02 0x1b8c478880d105e)) (q (w 0x13e42168201136a 0x128c39783bd09ea 0x1cf439a83070846 0x19ac15989a887ff) (w 0x1d1c16887310aaa 0x108c25184fd0a2a 0x15524d4c7390e6a 0x26ac39e49b78ce6)))) (q (q (q (w 0x3dc15989489357 0xb642aa86e30cee 0x12cc4ddc7471373 0x80410e87311356) (w 0x26a427a84f9085a 0x1d14183842307fe 0x1cd44d6873707d6 0x26a639e87391362)) (q (w 0x26c6111800d0355 0xa5c4dec5790ced 0x10344d449bf8aaa 0x270640c87409353) (w 0x13d24e1c2d50dc5 0x271e24a89c5877a 0x178c2e249a99352 0x155412886770b8b))) (q (q (w 0x272e060826f1393 0x8744dcc9b90e61 0xef427c8201139b 0x273e39c89ad1296) (w 0x27461bf802906f5 0xffc4e9c3eb0e89 0x26b439b89cf13a2 0x26ba1ffc9a90e72)) (q (w 0x25224e7c6e305aa 0x1554371867701ee 0x8ec398822305b2 0x1c042a582ab0532) (w 0x145427c80090402 0x1d1c4d6894b1352 0xffe4e3873907fe 0xffa4a4c2b90525))))) (q (q (q (q (w 0x6aa1ffc9c7081a 0x10d44e249a98552 0x26344e943ff87fe 0x1d437143ff87fe) (w 0xdec4e8832680eb 0x13c0d481aa935b 0x109449c86e2809f 0x18e433984d50aaa)) (q (w 0x186430f866d0c7a 0xf843a284630896 0x1c0402784a1085a 0x1d1230cc73d0e82) (w 0x13f421683e1101e 0xbfc30c84f909f6 0xdec1bf89d1135a 0x1d1c39e87410ab2))) (q (q (w 0x184433a896e8c33 0x1cbc06083cf0c02 0x1a8c18389cd0ceb 0x15641f083f50e6e) (w 0x804211873d0e82 0x194c47885309273 0x118c2aa866b0cda 0x80449c8745139a)) (q (w 0x1d1c39e87410ab2 0x12f430c87350846 0xbf41b484b9096a 0x1fda49cc4a307fe) (w 0x1cc43718597017a 0x19dc16882d90bc6 0xc1c35185550cea 0x108c1f0873707ea)))) (q (q (q (w 0x165c40c87448b2f 0x108c49c84f909fa 0xda425186190e6a 0x1cf43a08559097a) (w 0xbf425c8747096a 0x2f44cc461987fe 0x26a233ac3f50d46 0x103439c493980a6)) (q (w 0xffc17e83690c32 0x25be09886e28c33 0xb40b681a91361 0x149c23d845708b2) (w 0x13ec250823f02be 0x12f430c843509ea 0xffc17e83690972 0x32c09043ff8e02))) (q (q (w 0x266645e83c88c33 0x26b439a8947060e 0xda425c87470ab2 0x1cdc1c58741126e) (w 0x26a639e83ff07c2 0x26a44d8c4b5126d 0x271e1e9837a9353 0x1554335827911b1)) (q (w 0x1a8a46cc3e30d46 0x1f8c13c89cd8276 0x18e432984d50a62 0x1cd421188d893a7) (w 0x118c1d18739138e 0x179246cc73d0e82 0x10cc17a86130cba 0x201422583870a12)))))) (q (q (q (q (q (w 0x19b430886530c42 0x118c1e485f90c02 0x26b439a8947060e 0x12e43a388d90e6e) (w 0x1bfc399835d06d2 0xe2c24384e10e76 0x1d143a0898d07fe 0xffc494873d1352)) (q (w 0x179425a89288bcb 0x118c22545e587fe 0xbf425e815e8bf3 0x1282300c3b90a26) (w 0x12f400688d98356 0x26a617e83ab06d2 0x271e23d816d08b1 0x2756289821709ed))) (q (q (w 0x104a4ebc4b91251 0xda425e84a11272 0x24e621a839f05fa 0xdfc06580631135) (w 0x1cbc19186e305fe 0xda400482d508ae 0xeac4d4847b138e 0x1c041dc860105fa)) (q (w 0x10841fd85e5086a 0x18061ff83e10e6e 0x2bc4d4c3b70755 0x10d41fd860109ee) (w 0x18061ff83e10bca 0x104c02982a70355 0xbf41b484bd0942 0x1c043008739073e)))) (q (q (q (w 0x18062f2843507fe 0x276622c802d0645 0xc7422f49db88ae 0x277e027837e93bb) (w 0x208622b882108bd 0x1d1c27b84fd132d 0xdb405680af014a 0x128c17e83ab0972)) (q (w 0xfec2f2843507fe 0x27861e983fe932f 0x198c33285fb0791 0xffc1c589970cc7) (w 0xfec4a5873705fe 0x179421a882113c2 0x19961ff83b70c02 0x56c00984851325))) (q (q (w 0x1284209852700a6 0x24e41b484b909ee 0x1ce41cf83a905fa 0x1c0430088210cca) (w 0x18062f2843507fe 0x4c1a989df0941 0x20b422f4665886a 0x10d43328939863a)) (q (w 0x23661ab88d88ccb 0x1c191817708bd 0x57c10b821911b2 0x236621a89db08ee) (w 0x236425b87010cc9 0xe7c1cd83b909ee 0x12dc25a82fd0742 0x10d41ff87010c02))))) (q (q (q (q (w 0x26c43a045e58bca 0x1d144eb87470ab2 0xffe1ff85e5131a 0x127a2f2c50f0a8d) (w 0x3dc14b46018fde 0x17943a346658e62 0xd144d648d98ab2 0x1cf24c9c2fd131b)) (q (w 0xffc3a088d90b2e 0x265e1a4840c8b2f 0x4e434049b18e72 0x165c39a49d78712) (w 0xbf44d883e11326 0x17a62f482f48b2f 0x20344efc2790d45 0x20363a0855d07c6))) (q (q (w 0x20324f0c4250aa9 0x126c1bd842d05fe 0x202c298480d868a 0x13d2405c26f13c2) (w 0x112c27e89e3885a 0x1964329861d100a 0x157433586710cda 0x8fc29349e588c6)) (q (w 0x15524f3c4f509f6 0x1d043a2855d13ca 0x216c2d549e58e7a 0x142413d816705ea) (w 0x18744028531089a 0x19c433686590ca6 0x1b8c40589e10cd6 0x157439d86ff0e66)))) (q (q (q (w 0x279c216874508c6 0x205c298427b8a72 0x354397826f0a13 0xc0c18583d704f6) (w 0x157421189e505fe 0x1cf43a0874508c6 0x1cd41f186a31362 0xbf41ae83ff101a)) (q (w 0x21e206ac5970e8a 0x10844c98735060e 0x1d043a284630aba 0x14e44f3842d0e7a) (w 0x26c406a87370b2e 0x1140d540d585fa 0x18ec1b7837f0536 0xb92022c345093e))) (q (q (w 0x205c295427b84f2 0x13f402287350846 0xffc38085470a9a 0x1d14231855d05fa) (w 0x1d1c39e87410b2e 0xbf44cb873901aa 0x13c28984f8808b 0x136c23f81bd02be)) (q (w 0x127c1bf89d109ae 0x6f40d5404f868a 0x126c24e82a3069a 0x156c2aa40d589f6) (w 0x112c30f863d0ce6 0x1cdc18380d5085a 0x135c26d846107c2 0x1c0402787350846)))))))) (q (q (q (q (q (q (q (w 0x11417e873d07fe 0x1141ff892e809f 0x1794497404f809e 0x1141ff804f0e8e) (w 0x3ac4d08730809f 0x6f426d40d581ee 0xa9c02981ab0607 0xd2424f87010822)) (q (w 0xbf4022804f0e72 0x118426b404587fe 0xc2e308860a809f 0x165e02282fb126d) (w 0x15522d5c9c30e61 0xc0c24f460b937a 0x187e230844a8607 0x1d0231ec0cb04a1))) (q (q (w 0x24bc4d5466b925e 0x19ce4e0873c8ce3 0x1992405c3bd0089 0x199610081970546) (w 0xa42406c3d90089 0xa8c3328731139e 0x26e2332c201032e 0x216e4e5872f05a2)) (q (w 0x206c39c83ed0d46 0x203439b84f90402 0x202c1ff85470e8e 0x21e602285970e8a) (w 0x21e439a83070ce1 0x1d141ff880d0e6e 0x13d4216873d0b2e 0x3b42d546719016)))) (q (q (q (w 0x182c14945ab81d6 0x20361ec89469017 0x203440d83d91295 0xd5a338c0450ce2) (w 0x203624e849b00ae 0x1872300c3530c01 0x206c4a545f18be2 0x21e628a85468c3b)) (q (w 0x1d1433885570e8e 0x1161ff80450b2e 0x165e14f81bf0355 0x19c61f0853513b5) (w 0xbf41a2854d13ce 0x15c2cb84f5138a 0x220421a84fb0936 0x11638083ff008a))) (q (q (w 0x22fa380c47309ad 0x9e44b649a180d2 0x1984454853e9363 0x3ac20286050cda) (w 0x18163a386c30846 0x1d12336c0690245 0x11246cc8d90aba 0x53421b49b99252)) (q (w 0x89e0a58226886f 0x10ea0bbc14702ed 0x5240d5443b829a 0x6b60a481ac8357) (w 0x5ea0d7c149035d 0x52c114417b828e 0x8960a582248453 0x2102111c14b0445))))) (q (q (q (q (w 0x1e448f48418296 0x165e0a58596923f 0x20120cfc141033d 0xbbc1a048058aba) (w 0x11c621f84708683 0x142a286c4430a19 0x50c10a450b8886 0x84e0a18212842b)) (q (w 0x59a108c1430421 0x11042584167827e 0x12b622084ac8963 0x6721cbc2f1072d) (w 0x4fc0b4419d8282 0xc36176830c82d3 0x10ca218c1450861 0x10943fb4433828a))) (q (q (w 0x203e2ae880e8fef 0x9f241ec1431079 0xbc41c9427d8e4e 0x228e2ad88a28727) (w 0x5ba44dc8971135 0x15b4002416f8016 0x15be2b780048adb 0x122b3c5670009)) (q (w 0x16640a840058ad2 0x16662cd81508ad3 0x5422cdc59d02a1 0x16840a8459d8b3e) (w 0xbd62f382f482a3 0x16122aac6770aa9 0x18442c345858cb2 0x16262f185888b0f)))) (q (q (q (w 0x16922cfc65d0c25 0x19742d645a18cba 0x159e32f85668b4b 0xbd22ccc65f0b31) (w 0x194400242f58cbe 0x166e328859a800b 0x15b22cec6370b39 0x183c2f4456d8c1e)) (q (w 0x16ce2ea85b28b5b 0x4a2b7c5d50add 0x55c0094147828e 0x5360a6801282af) (w 0x4a0a4c1490025 0x554009414b8296 0x1756370801282ab 0x4a2f1c7190025))) (q (q (w 0x1c8400945e78e4a 0x183e39480128bd3 0x57a009c71d0025 0x3c0af400b8016) (w 0x46008815e801f 0x10ca0afc2f30861 0x10f40af443185e6 0x10c621e843082bf)) (q (w 0x1862171c55b05c5 0x10a44da44338852 0x184e44a844a8c23 0x1866022838b1331) (w 0x151c31bc55b0e8d 0x1d0449784d70a6a 0x1cd4183861911b2 0xffc4a587371326)))))) (q (q (q (q (q (w 0x18664dc82fb0e7a 0x12743a3860b0cc9 0xffc27884f30a8e 0x97c39744f3808a) (w 0x14c40b0826104de 0x118c3354261889a 0x2174495865704c2 0xf8c1ea87450d46)) (q (w 0x13dc216873d07c2 0x986279804507fe 0xf8449786730e89 0x98613083ff09fa) (w 0x1b8c1a2891f06fd 0x13ce21184250e6a 0x982305c3e31301 0x26e402283a709e6))) (q (q (w 0x1d041f0892e84c3 0xffc30c826111b2 0x46c1bc42618e72 0x17f42f9840907a2) (w 0x267c42e89b71106 0xa9c3f881aa89e7 0xd2424f841300a6 0x9864dc83ff04c2)) (q (w 0x57430cc1750445 0xeac18f81ab08be 0x1946057814b0546 0x196c03485ab1051) (w 0x14ac34086e30d86 0x118409d8131026e 0x1cd421189db07f2 0x7943ff46598e8a)))) (q (q (q (w 0x11840ba84db11e2 0x52422b845f1042 0x1d1432c83a707a6 0x194427b84fd0ce2) (w 0x1ce41a282fb00ae 0x11444089290692 0x9841ff84350936 0x52c18f83aa8cb3)) (q (w 0x157c3a2465d815e 0x194427b86710cbf 0xbec1a483450cb2 0x220402b80451252) (w 0x9841ff84350936 0x9862e58292808b 0x7240ac848309b9 0x3b44a444838992))) (q (q (w 0x11421b84f48ca3 0x199617e83bd0cb3 0x1992335c2df0a59 0x52a332c2fd076e) (w 0x2562338c00f0016 0x4bc35186e301ee 0x1b863618677826e 0x267c2bb85cb0ca2)) (q (w 0x24043a34719905e 0x4bc361896b05ca 0x23c44e480bb0dc6 0x1c762aa85e10e5e) (w 0xcec19e837d0e69 0x3dc091840900c6 0x1c9615882e48e43 0x1b8c09786c304f2))))) (q (q (q (q (w 0x1c7410e87310e42 0x15542bb830b0bc2 0xe0238ec201105e 0x1cd4394c6e3123e) (w 0x1a8c38e8423084a 0x2bc1d583d307c6 0x11439f843709ee 0xe2c39c866505f6)) (q (w 0x1c84371471d8cb2 0xfe41e4813105fe 0x9e44b547f18e6e 0x1c7638e87448fff) (w 0x20a61d580af09ed 0x10dc38e865907c2 0x1966022866505f6 0x1d0438ec4bf0a8d))) (q (q (w 0x155c2ae88958e8e 0x2bc1f083aa91b3 0x13dc46c874505f6 0x1964022843709ea) (w 0x9e417446598cca 0x1a8c09987e311b3 0x196c1f186e30bc2 0x19cc402894b084a)) (q (w 0x240639c873d0e82 0x24044a4c4bf125d 0x199417d843713ce 0x19643a284fd008a) (w 0xcfc255848c9203 0xc142d6839302a2 0x60413281650892 0x272412a83cf071a)))) (q (q (q (w 0x87439780c1079a 0x1cc431489b30b8a 0x1c644cf882f0aaa 0xfd439b894b0d46) (w 0x1cec27d820107c2 0x1cf421b86ff0e66 0x1cfc39c866506ba 0x24042878747008a)) (q (w 0x201c2eb42658cb2 0x14bc2128816860b 0xb4416a88f10dc6 0x1ce432c84fd0e8a) (w 0x1c8416c86e2871b 0x14bc3f888f107a6 0x194c44185771366 0xe2c403899f105e))) (q (q (w 0xf4c39443938e8a 0x252c2128735074e 0xe3439883930846 0x1cfc39c866505f6) (w 0x196413284fd008a 0x1b8c16c872e871b 0x26cc1e680bd0182 0x252c1c9c6a3105e)) (q (w 0xe341f083f50e6e 0x1d02132c2650716 0x155c2ae87471292 0x150a1c6c6650e8a) (w 0x21fc14a84070916 0x18da224c5cb1106 0x1c661c685438a1e 0x992390c56d0b75))))))) (q (q (q (q (q (q (w 0x1a8a132c6590e32 0x45408681311362 0x279c2a682ab0542 0x13f427d80ab0e8a) (w 0xacc14942a189ea 0x1b8c08387310cb3 0x20bc2e5857712b2 0x1cdc4a386a3133e)) (q (w 0x143c1f083f50e8e 0xd2c1a183690542 0x13ec20680e70402 0xbec21b841109ea) (w 0x1c661a584128543 0x1ca629788750799 0xac43f8c0e90525 0x21d61a189ac902f))) (q (q (w 0x26cc1e483070e6a 0xe8c39b838b105e 0x199413282a10e7a 0x4c41fc4901808a) (w 0xbec48088971303 0x11433282a10746 0x247c1be490184ca 0x2f439a86e30686)) (q (w 0xf241e682ff060e 0x21d44a34999917a 0x24041fa86a31332 0xe2c1d183a90e6e) (w 0x994022873d0542 0xa861c682658cca 0x150c2b0855b1129 0x99633282650542)))) (q (q (q (w 0x10ca130c2610b21 0xee427d42a181d6 0x2214204438d89ee 0x150e09186e28773) (w 0xdec332c05106b5 0x151c4dd48958702 0x87424687310946 0x272c4db872f0c5a)) (q (w 0x24dc39b86a30e8a 0x13e410083d907da 0x1ce41de833d085a 0xbf439f837112ce) (w 0x7242644901808a 0x19da264c4d709ba 0xb3c13c82e50fd6 0xa640e5823b0e62))) (q (q (w 0x1d1c2a3854b0556 0x1cdc351874510b6 0xbf41ec83ed126e 0x26da42dc4f90402) (w 0x1cfc3a089730c5a 0x18c4ae86e29333 0x1cc407383810252 0xb6408a810c9363)) (q (w 0x1d1c2a5823b0446 0x2ac0a5831d1362 0x1ce4208889f054a 0x1cd427c820110b6) (w 0xbf41de82651202 0x131a42dc2fd138a 0x24062a3854b0396 0x216e17e83b710b5))))) (q (q (q (q (w 0x252a4d8c1290821 0x23724dac39f0736 0x39c361873111e2 0x3ec16a82d90402) (w 0x225c3a284f90822 0xf6449b83bd1296 0x216e17e885b136a 0xdfa4dac2c10ae1)) (q (w 0x22a417349b98676 0x215c20349bb8fc6 0xae420d80ed0a82 0x270620d8978937b) (w 0x1024246838b13c5 0x198416185409387 0x25c44bc49c590a6 0x14e436188a90836))) (q (q (w 0x22a420d866e92e3 0xba2337c5390d86 0x1f8c13c8979860a 0x19bc09b81390d46) (w 0x10b427d466f8e8a 0x273e4eb86c29397 0x1cc416a89710dc5 0x273c19e810f137a)) (q (w 0x11439f8741094a 0x15042c7812292e3 0x1cbc16887310572 0x106c2d5857b0c22) (w 0x163e16889ae8af7 0x184405e872f1096 0x4dc0f786e30d46 0x1b0c09c8681025e)))) (q (q (q (w 0x1cdc03182ff0af6 0x15ee40f837f06f6 0x106c2d589c5080d 0x212e4a689788b57) (w 0x1cc433b82b30fe9 0xf8439b884b05a2 0x4e409b87e30cde 0x15ec19d85ab0d86)) (q (w 0x129413289710e6a 0x15ee022873f0e82 0xcec19e881f0e69 0x19de41881208cdf) (w 0x16ec224822f0425 0x1cc42b682b30526 0x314064840107fa 0x1cbc1e783c905a2))) (q (q (w 0x20bc30885cb1366 0x138437f8733133e 0x1cd41bd82ff067e 0x1b8c39b833b067a) (w 0xba43fd85308193 0x136c26b81e508c2 0x16ac09b86c28427 0x66441e422f8946)) (q (w 0x48414a8293018a 0xb9c2eb87e90b92 0xb4439880f70566 0x9dc478826b04e6) (w 0x8bc26d821303ca 0x138439d86e30192 0x1d141fc81310e6e 0x216c17d80450e7e)))))) (q (q (q (q (q (w 0xacc3fa87f68193 0x2f442582d10e62 0xb64425422f8d46 0x79411786e307fb) (w 0x32423983f509ba 0x1a02064c2650e6e 0x1b0c39a81391342 0x128c1b485ab103e)) (q (w 0x9e433780bb0426 0xe5c2b785f6845f 0x6405a819b082e 0x48c14a84070812) (w 0x1fa42e488530242 0x3dc15982e50bae 0x8bc39782d10e62 0xf0427086ff0e66))) (q (q (w 0x182a117c2790cde 0x175c32982e3118e 0x1a8c1f0874504f2 0xb54398880707c6) (w 0x1d14351822f0dc6 0x1cfc06483e107c6 0x216c2bd8265008a 0x8be1c584f88193)) (q (w 0xaec15f827711c1 0xba400c8065018a 0x175c091812105ce 0x248c41788070aee) (w 0x71416882ce8803 0x153426d88f10a2e 0x100425f82130a8e 0x1b8c361868101d6)))) (q (q (q (w 0xfe409881370276 0x1bfc399873b0e8a 0x1d1c39b885b05f6 0x35433b44498192) (w 0x1f8c1fe457b817a 0x1a8c2bd86e30266 0x152c25f874107ea 0x1cdc224850f0bca)) (q (w 0xff642d80c90e8e 0x237a224c26f12bd 0x6405a83b108da 0x101c204853300d6) (w 0x214c32b81230242 0xb942eb85db0fd2 0x153427e82ab01aa 0x1bfc399873b0a8e))) (q (q (w 0x216c064874706ba 0x189c4e1453384f2 0x151417285d710a6 0x272a2a2c4a30556) (w 0x102424682010716 0x172442986270526 0x1cc415882e50bae 0x1fa403181228af7)) (q (w 0xb9418c85d70702 0x14cc15580d50e6a 0x99413c866f0a9a 0x1a8c3a280450e7e) (w 0xff4064874707c6 0x1cbc168857a81ab 0x15142a584fd0892 0x1cd44eb86c301d6))))) (q (q (q (q (w 0x3542518369103e 0x1cfc13282790cde 0x216c1f186a30e8a 0x1d041fe80c90e8e) (w 0x1f8c4bc40d5808a 0x1d0406a86e30266 0xf8c351874504f2 0x1ff417240d587fa)) (q (w 0x135c27e82ab08c2 0x35425f85470a9a 0x1d141f186a304f2 0xff442d80c90e8e) (w 0x2042064c3fd07c2 0x3ac4ac40d58332 0x112649187f287fb 0x21cc206838b0799))) (q (q (w 0x25ac10985d706d2 0x14ce39788f10196 0x7ac13980c51079 0xb9c4b5897b0332) (w 0x175c41382950526 0x267c40385550b96 0x914168873101d2 0x1d1c45484490a66)) (q (w 0x1b8c39f84e10e76 0x1532299c6810d86 0x39c155841306d2 0x7fa200c4010892) (w 0x136c2a68477038a 0x10042a2c4bf09ae 0x1b8c36186810a66 0xfe409881370276)))) (q (q (q (w 0x1bfc399873b0e6e 0x1d1417d8265008a 0x100642d80c90e72 0x1652299c2131331) (w 0x14ca2bdc0d101ae 0x1d143a389e7085a 0x13f4155896c8a67 0x16ee2a3854d0b57)) (q (w 0x9e419d83690a66 0xf8c1d186a3081a 0x1ce417d80450802 0x10063a2885b0192) (w 0x1b0c15981010e61 0x9e4299c96b05ca 0x4bc45484488cdf 0xe2c20847f58266))) (q (q (w 0xf34478c0e70ffb 0x253637180bd12b2 0x20bc2bb89b30fea 0x6641da881092e3) (w 0xacc14a85410a7a 0xdec39a87310602 0xbfc138827505a2 0x17f42eb83cb0a66)) (q (w 0x164c3f485cb10fe 0x1cec05e89590b22 0xe2c07386ff0e66 0x1b8c425840d0826) (w 0x128c1b484130252 0x11cc26e84d703ca 0xd741fa86a312e2 0x25621e5c73f0e8e))))))))) (q (q (q (q (q (q (q (q (w 0x4cc22445339062 0x1a8c07385330dc6 0x152c20982ab07ea 0x179428784bf06d2) (w 0x10041f087370796 0x99402280c90e72 0xe9c1eb404590b6 0xe0448f80cf0193)) (q (w 0x109439a86e30632 0x33e39c894b0846 0xdfc20683a9123d 0xf2e44b89470686) (w 0x34c200c31f07ad 0xd0c44e81030b2a 0xe8c208840d0696 0x216c02280cf0796))) (q (q (w 0xfac32f404584ca 0x112067c04505fa 0x12fc31b43cb8ac2 0xf2c3a0847309ae) (w 0x33c132855f0e8a 0x215c2024045808a 0x9960608728819f 0x14fa1e5c30505c9)) (q (w 0x33e15c80ed019e 0xbae33485e105d5 0x14400383270701 0x1012394c35b064f) (w 0x212e29f865109ca 0x15dc09183770791 0x220c204882f1366 0x82c4c54377933e)))) (q (q (q (w 0xb0c2e0853e90af 0x132a2e0c4ff0836 0x1a8a42dc4a10386 0x19a409d85e10ffe) (w 0xb0c2e0853f0fc6 0x9922e0c4ff0836 0x2f44c7426584de 0x25b42c7872e8fff)) (q (w 0x163e13c84ff04ca 0x1d1c2a582ab0795 0x1b0c075837692e3 0xdde09881370dc6) (w 0x194c17289030a5d 0x262e30188730bc2 0xf24246862d0bfd 0xe4419e8307085e))) (q (q (w 0x9e42c789709333 0x1cdc3518391135f 0xbf41ec83ed077a 0x270e02287430e8a) (w 0x10bc40288c312e5 0xc1433748c389fe 0x1344e88594938b 0x1a43ff45958816)) (q (w 0x9e44e289708fff 0x219c33749718822 0x24143a384ff04f2 0x1a8a337c41112ce) (w 0xedc1f683bd12e2 0x1d1417e89c30e72 0x17062e086c290cf 0x189c3a389190919))))) (q (q (q (q (w 0x25b427185d709fe 0x9e415888dd05ca 0xcec02287430e8a 0x3ec39f87310d86) (w 0x187435180e7020e 0x225c4a3840d0822 0xedc1f683bd1296 0x187617e886707b2)) (q (w 0x107c37180e90cd9 0x16d4306813103e2 0x12a42cc85710d46 0x6e413c8273094a) (w 0xb9429f853d0306 0x198441382b305ce 0x1cec40385550bae 0x33a254c4ff0dfe))) (q (q (w 0xacc4b640cf8836 0xe4439b486784f2 0x18741f582fc9233 0x271628d89009387) (w 0x151a4ebc0e70821 0x3b4425451b8a36 0x106c202484b8836 0x236435149e181d6)) (q (w 0x153246cc1370fc6 0x1ffc35149e38486 0x1a0609c81370d02 0x14e427f841b0c09) (w 0x90c29146058d86 0x236609c88d88fff 0x182432b804f0a55 0x1ffc2a6404f8806)))) (q (q (q (w 0xcec02747ff8a8e 0x258e19e8962809f 0x14ea4f2c9430ffd 0x18cc25649e9894a) (w 0x18ce23a8456895b 0x118447449eb862a 0x27b619884d691d3 0xde24f7c43513cd)) (q (w 0x27c618483cf0032 0x13d24f9c4350935 0xb9a4fac5150736 0x145c27b486190c2) (w 0x27e617f845693ef 0xffe1ff84751005 0x27ee273842d08ad 0x27f625a83490935))) (q (q (w 0x27fe1b3835f0919 0x12824f4c4ff13d1 0x28061aa841300a6 0x280e22f833108b1) (w 0xba2502c335108d 0x2b41d64a078bae 0xd244cb8a098826 0x19bc3514a0b85f6)) (q (w 0x256c351466f87e6 0x1a8a506c74512e2 0x1cdc3a283f30b1e 0x1484506858f8716) (w 0x1d0c505861d05f2 0x1a04371461d8e8e 0x33c3618681825e 0x1cdc30e87390722)))))) (q (q (q (q (q (w 0x1d143a3874309fe 0x11844fd873c8c3b 0xf2429582ff060e 0x13fc39b84a9071e) (w 0x195c32185fd0e8a 0x1cfc3a183fb10ba 0xe4406786e08953 0x155441384a90e72)) (q (w 0x1d0c27f87370c3a 0x1322067c7450e8e 0x33c39844a9866a 0x178432b8976819f) (w 0xfcc351855510ba 0x248a30ec0450e8a 0xb941738279139a 0x15542f087450566))) (q (q (w 0x33c39887470c3a 0x187615987f2819f 0x1b861ab800d0755 0xb7c0f288cd0a79) (w 0x4dc23086c31146 0x13fc1fc852b12be 0x195c4e182fb0e8a 0x1d0c4cf887f10ba)) (q (w 0xdc42c7866e919b 0x148417b87430e8a 0x163e3a388cd05f2 0x1d141f989af0d45) (w 0x1cdc2c787390722 0x233417c85210e86 0x1a04302458f8e8e 0x181639b83910e8a)))) (q (q (q (w 0x5da337c3070791 0x266c39e48cd9172 0x1a8c26b80c107fe 0x1141f9832f066a) (w 0x33c39b82d10e5e 0xbdc25440cf8b1e 0x2f445f43ff808a 0x163c06783fe9337)) (q (w 0xfe409b88a8819f 0x282c39f84a50a7a 0x1d143a3874309fe 0xfe21ffc9c305f6) (w 0xffc39c860512de 0x21fc3a389c305f6 0x1d0c0678741133e 0x27ec1c5897087ff))) (q (q (w 0xcbc19a86730d46 0x13fc42e864307e6 0x18163a187470b1f 0xe443a286810b81) (w 0x148430287390e6e 0x33c3a083ff05f2 0xffe3a287470e86 0x228a2e0c9df12c1)) (q (w 0x4dc09d86c30fc6 0x9e44b589ce8c0b 0x1a8c2aa85e10e8a 0x33c3a0874707e6) (w 0x9ea067c3ff008a 0x7a40a8427b9152 0x17061f185c087ff 0x1d143a38743019e))))) (q (q (q (q (w 0x1a041ef80448d03 0x11d426440cf819e 0xe2c275468185ee 0x25be19d84128fc7) (w 0xba42d6850307fd 0x11bc23688e312be 0x1ccc39d89d304f2 0x217432b88070dfe)) (q (w 0x1a8c1ffc5550bc2 0x1d0405683ad07c6 0xda425f840d0826 0x1d0c06787ff0946) (w 0x11b61ae82fb0e8a 0x1cdc1fc839106ed 0x1ffa1bbc9c305f6 0xbec067846f897e))) (q (q (w 0x182c26882e88a07 0xf8c35183ff04f2 0x15542f0885d0cae 0xddc281874107ff) (w 0x270c1ae846d0e72 0x104a1bbc7450e86 0xeb400680ad06b2 0x240c172435992ce)) (q (w 0x178413c846d92be 0x182e3a285038aaa 0x33e1f986a3019e 0x33c022437786ee) (w 0x16bc0cf40cf86ee 0xb446643778b36 0x11cc22b845905b2 0x115c01681768b5f)))) (q (q (q (w 0x12d426b46ff88b2 0xe5406283d08e77 0x238e25a849a919b 0xf6e1f283db05f9) (w 0x276a1f2c47908ad 0xbf2481c457065e 0x10ca1f7c3f707de 0x10321fbc38b13ae)) (q (w 0x18ec2a649719412 0x12e417e463b8976 0x273615982e4935f 0xb9a4e7c0fd0821) (w 0xd244c149d38566 0x15a42d2819c9307 0x217432184e68b4b 0x27ee03485de93bf))) (q (q (w 0x137c183842f0c3d 0x228c2d781e50e7a 0x24ac09786c30fea 0x33c3a3873f10ba) (w 0xfac4b88369129a 0x15dc21d83f50d46 0x24dc505882f1366 0x33c1f087370e72)) (q (w 0x218422445af8e86 0x14d4155894d0266 0x25c41b485470a9a 0x175c2bb89b30b5e) (w 0x1cdc3518807105e 0x24dc1f583e107ea 0x1532224c0cf0e72 0xbec4e145af859a))))))) (q (q (q (q (q (q (w 0xe44337461f85f2 0xe441fa83928cdf 0x33c1c9c3e10e6e 0x13ea224c4490e86) (w 0x72c2a547f58752 0x2536152822290c3 0x1032504c0bb0241 0x12fc2f24a0d86d2)) (q (w 0x28461cf8a0f85fa 0x112414c82909e9 0x33e067844907e2 0x2072224c34506f5) (w 0xae4425481d8676 0xf2440e84029097 0x25c2201c87310a6 0x115a429c81b076e))) (q (q (w 0xcbc4d64a138632 0xd0c40f4a1586f6 0x18c48f8542942f 0x247e1a189708a87) (w 0x6aa50cc34505f9 0x16642da4a1b8386 0x7b42b841f183e2 0x27164e282fc8b6b)) (q (w 0xbf250ec2fb123d 0x12e43ff451b8a36 0x1fbc2504a1f85fa 0xd3c40f4a2186a6) (w 0x238e1a288e29447 0x104c2cac0ad0b29 0x14fa512c34f1036 0xbd42f64a2789fe)))) (q (q (q (w 0x16d60f485b485eb 0x17b623581630899 0x492514c4e504a1 0x8ac41e4a2b8196) (w 0x28be1d082fc945b 0x142a518c2ff0895 0x13d22d6c5ad0c9a 0x135a326c39b0a22)) (q (w 0x11cc40f8a3386d2 0xbf423e84c8946b 0x263617b898c946f 0x281451cc94305f9) (w 0x19941c04a3b8966 0x1fda332c319103e 0xda42414a3d8196 0x28fe497837f0907))) (q (q (w 0x24ba519ca330991 0x13f427c44838906 0x290e25984da9483 0x20824e7c3a9139d) (w 0x1912522c457066a 0xbec2374a479366 0xf9618883e488df 0x150c09181030dc5)) (q (w 0x5da2a1c06301ce 0x16542064a498316 0x150a2cac34310be 0xc4c1c045439062) (w 0x292e1c883cc8627 0xcec18c89190811 0xf2248cc37f0702 0x23a42464a4d8722))))) (q (q (q (q (w 0x13fc33948e98896 0x294627f896c949f 0x13fc18c82130ce5 0x1a8c3a283f904f2) (w 0x270c1b480450e86 0x187c1bf8381065e 0x1cda529c0cf0e6a 0xbfc52983e10cea)) (q (w 0x19d606787350702 0x263e05e8391131d 0x1cdc1f085c10e89 0x266c39b45c1931e) (w 0x266e3a1804507be 0x1ce433a80630b82 0xbfc44d45c18d46 0xd0c39b837b017a))) (q (q (w 0x226e371893707c2 0x7941a188c11385 0x236417484130e82 0x196c39885e10202) (w 0x13fc528852f0566 0x4bc44d874504f2 0x18c4cd81370d46 0x1b8c35185c10cea)) (q (w 0x33c39a812f026e 0x201c46b46758e8e 0xbfc45e8a4c8e63 0xd1421d48bd8702) (w 0x235e17b882106f6 0xc643a2892f149d 0x266e067873507c2 0x1cd4339831911ad)))) (q (q (q (w 0x25f2339c745019e 0xe2c048897f0256 0x10ec02784db08be 0xdec1a283690906) (w 0x128c4d2404f8702 0x13fc339804f1336 0xf841ef89310e8a 0x106c27080cf0e6a)) (q (w 0x19d436187470e72 0x22f42e08074809f 0x1d1426d83f51246 0x150427f81e50946) (w 0x1984454853f05ce 0x1cdc1c884030bae 0x106c0678735009e 0x19d436187470e72))) (q (q (w 0x1d62e78294809f 0xdfc1e98543081d 0x1cd4498834306f6 0x4cc4dd412b819e) (w 0x18c2aa889b0bc2 0xfd41a186a306fe 0x19d40678735126e 0x18141fc44038e82)) (q (w 0x17063a0861f05ee 0x14842e0858f1385 0x138430f84030e8a 0x100e3a3804f0256) (w 0xcd419789530991 0x4ac201891f1386 0x138406787350c3e 0x178413d404f809e)))))) (q (q (q (q (q (w 0xfcc3a286a30aaa 0x1d0c022867507e2 0xf844b8404f809e 0x263c09686e28257) (w 0xf7c39b83f30d46 0x1cd4197838100c6 0x13c30f8a1f019e 0x26aa13dc7430726)) (q (w 0x246417f873d085e 0x100e06787350702 0x1d1409883ff07f1 0xffe30f89c306ba) (w 0x3ac09180630805 0x236436183ff0dc6 0x155441385e10e82 0xe4c3a2882f0616))) (q (q (w 0xbdc19788948727 0x1cd413d873f0726 0x9ee3a18739019e 0x14d42a882ab0fe5) (w 0x12fc26d84d703ca 0x270a1c9c04f126e 0xffe1c9804f08de 0xbdc1978a051129)) (q (w 0x1cd413d83ff0807 0x1d1213dc04f019e 0xfcc35183f104f2 0x1cf42318509008a) (w 0x33c39a88951006 0xcbc19a874105ee 0x9ec02283f10e8a 0x1cd413d80450806)))) (q (q (q (w 0x152a13dc04f019e 0x131c0ae81cb0a46 0xdf21ffc9370ffe 0x25c420683d30a86) (w 0x28941ff834310be 0x1cd430f804f04f6 0x140c35143ff819e 0xe4c2ca874512b6)) (q (w 0x1cd4027827b07fe 0xfc430540cf819e 0x33c02283f30d46 0x33e31b804f809e) (w 0x152a13dc0bb12d1 0x15e414a43938a2e 0x135c29a854687ff 0x15843a08503897e))) (q (q (w 0x197c067804f126e 0xedc4b3404f809e 0x14861de8524819f 0x2082291c0ed0809) (w 0xe243414525886a 0x163e13c875c8a87 0x15ba2cac1ef0eb1 0xb922e0c0ef01e6)) (q (w 0x274a302c273057a 0x15b2305c2b311de 0xb9230fc0f101ea 0x1c1231bc2ad04e2) (w 0x292232fc011001e 0x136a0ebc02703ae 0x2c32f467383b2 0xef41db84f48cbf))))) (q (q (q (q (w 0x136a361c4350ceb 0x77c1bf473f83a2 0x1b9245ec4a11137 0xd3c42948d785b6) (w 0x104c056840c91b3 0x2466165854a91df 0x24da44cc0bd1131 0x5ac22c491f8e76)) (q (w 0x266e1598a5092a7 0xee61c883b90cdd 0x221620488850791 0x26960e281c90a99) (w 0x216a0bdc18f02f5 0xbf242dc9f3086a 0x1b0c48189ab866a 0x144c27b49bb886a))) (q (q (w 0xc4417e4a058432 0x292615c86be944b 0x120a415c31b1055 0x82c46a44a98952) (w 0x293e0e3805c91ab 0x23aa529c20b09d1 0x115c22f846102c2 0x29560f984da91d7)) (q (w 0x154c487c269121d 0x255a52cc2b114af 0x21ac174495784d2 0x2a6054814a94b7) (w 0x13ec27a823f0445 0x9a443582e494bb 0xf5a435c5530562 0xe8c27d492d925a)))) (q (q (q (w 0x13d411f84fa94bf 0x88c27d4a618746 0x255a530c3a314c2 0x63c0bb49578aa6) (w 0xb9a0bbc45708be 0xedc49a4a638562 0x1f603e88c494cb 0x286e2508a1b0935)) (q (w 0x117a533c33508b9 0x10bc2734a698632 0xbb417a830c94d7 0xc36105824e85eb) (w 0x2382536c3d30701 0x1c22537c2f3087a 0xacc52b4a718566 0x9c014845e94e7))) (q (q (w 0x23ee10588fa8053 0x213246dc8db0a79 0xe0253ac2fd0626 0x1162264c4c90662) (w 0xadc1484a7788e6 0xc4453342b78406 0x29ee1058a5894f3 0x252e4a582db10a1)) (q (w 0x16602c805b11c1 0x135a02dc42f09d1 0xa642a5447d88fa 0x14da53ec50f09ee) (w 0x29f44d5c8411356 0x143c27b84f5015e 0x29fe25c854694fb 0x143c53f867514f9)))))))) (q (q (q (q (q (q (q (w 0x64426e84ca94fb 0xcd429b828302b2 0x281424e83ef05fa 0x2bc53e89ab0546) (w 0xa0e33a84f709ea 0x26ae24e83690941 0x1bdc3ed806912b9 0x25763ca86950ede)) (q (w 0x19f434585330cf1 0x182a299c5610712 0x14cc344879b03de 0x1a12299c56110ca) (w 0x257429987630712 0x2194209809501ce 0x117c18f865d0666 0x2744014817305b6))) (q (q (w 0x65c10081490356 0xa8c111815d02b6 0xf4c1914333815e 0x1c0d38a2102ee) (w 0x74409b83328a67 0x117c32e8413021a 0x6ac16d814902e6 0x2bc151822302ba)) (q (w 0xdb425a84810a66 0x88c0ad82f706d2 0xcce05789ab0546 0x76c26d845f0901) (w 0x20a40d583d303a2 0xccc24d8349069a 0x21040ad815d0a6e 0xbdc4d582a30446)))) (q (q (q (w 0x13d40578a7d0506 0xf32141c67509ee 0xd2420942a38196 0x1bac07486ca8667) (w 0x3a436b44818ec6 0x1272299c76f0dee 0x32c4b4460b896e 0x156c2b087da92bb)) (q (w 0x1f1c18383789503 0xbec4144a838f2a 0x14c24d84130996 0x246c2aa4a8580ae) (w 0x15b42d8491b8566 0x2c384419d833a 0x1752384c011001e 0x2a1e008800b001e))) (q (q (w 0xb0c20d82eb1249 0x236e46d852c85d7 0x902544c3890cf9 0x117a120c4f7071a) (w 0x21842a34a8b886a 0x29562608a5490c3 0x24b2546c4b309b1 0xe7417e4a8f874e)) (q (w 0x2a462878548873b 0x8ba549c42f0ea9 0x70c543422f89fa 0x2a5e0d0860a952b) (w 0x219254cc46309a9 0x278c4824a9b87ae 0x11cc26c49058966 0x2a76281893693c7))))) (q (q (q (q (w 0x24da54fc4b30a91 0xcf42034aa1897e 0x40608084109547 0x26a22f8c5f10895) (w 0xda427b80af07b6 0xcbc40149a9892a 0xf8c34f4aa5866a 0x87c372895f04de)) (q (w 0x1bbc1a684230baa 0x157425c898313e6 0x13f436186fb13ce 0xd3621a84fb09ea) (w 0x5ac111800d1435 0x6a4543816d82da 0x10d427a84fb0a26 0x13c454285d492bf))) (q (q (w 0x5ac3714a85815e 0x13dc2898aa7950e 0x10d44d5895f150a 0xd144f984b9097a) (w 0x13da554c6c305fa 0x1162542c4f5150a 0x12e454285351552 0xbf4471834513e6)) (q (w 0xc7418c84350d86 0xd145174a858622 0x70c0d189f30baa 0x28be188831d150a) (w 0xd4c17e83a10ba9 0x10d451784a11356 0x1162517c311063a 0x257c5438a8588f6)))) (q (q (q (w 0x26ac1a289f3097a 0x13d4288851305fa 0xc4418e8435145e 0x106c331853a897b) (w 0x1bbc42881170d7e 0xe2c37683a9015a 0x257e51085d48cc7 0x13f429382430cc5)) (q (w 0x257c1d480a51052 0xdb425c86fd13ce 0x1bdc4f9855d0946 0x10d417d88e3068a) (w 0xaac08b40a58df6 0x5b422c42438d7e 0x70c0d48a8708ee 0x10d44f984a110b6))) (q (q (w 0x72c08b86be82db 0x128c26589bd039a 0x19d417e46638dfa 0xc7418884bd014a) (w 0x29617f84350632 0x1bac1fd834d06ad 0x1044377434d814a 0x11dc19186f7069a)) (q (w 0x6ac0b584591406 0x15c0528435150e 0x153417d89e6869b 0xd340df841106ae) (w 0x24057821b0156 0x15c24b80a5086a 0x136c0e28a86869b 0x6aa25ec4770a9a)))))) (q (q (q (q (q (w 0x12144afc15905ae 0x20a428b8223097a 0xd5c17d865d13ce 0xc5c18f89db092e) (w 0x29402b834d0baa 0x45c52444bd886a 0x26fc2e580e70522 0x2a1c0e081bf133e)) (q (w 0x88c37e855712be 0x13d428c83bf0a2a 0x12f41a482fd073e 0x175418f831710ca) (w 0x29421a86e7069a 0x80402b81970df6 0xd244a882fc869b 0x19742a689e6897b))) (q (q (w 0xc5c25e835705f6 0xd3414f82210552 0x15c24b80a5086a 0xc8c00483aa8443) (w 0xc7c1d385d4853f 0xbf41a4829e8553 0x20341d485d4869b 0xaa41a682f7062e)) (q (w 0x15c11084fb071a 0x8860528435092e 0x12f61d483550ba9 0x12ec553465d8dc2) (w 0x13d427d89e7047e 0xc5418b8a030cba 0x26ac24e80a505f2 0x1042370c4350442)))) (q (q (q (w 0x182c242495f8156 0xc7c0b789db02b2 0x146428a895f0baa 0x2941aa839f09ea) (w 0x1b8417e838d093a 0x257e21a82211356 0x14ec29e841b0485 0xefc2ab88070cc2)) (q (w 0x27d427a86fd09fa 0x12c02a83230736 0x1bbc1ab8423000e 0x128c37082fd12be) (w 0x10d4110849d1356 0x88637d80a50dd6 0x27d427a851902d9 0x10d417d838d0736))) (q (q (w 0x12e41e989e682db 0x1c191816d05fa 0x10d411089f3014a 0x5b44d789e68487) (w 0x27cc21a831f0552 0x12e44f3416d8442 0x1b0c21a82fd053e 0x27cc052824302da)) (q (w 0x14540b742438442 0xbec1cf84f50a32 0xd5e04a8a8882df 0xdb437b8485032a) (w 0x940b782fd13fa 0x1bac4ed83230052 0x12844f981c3014a 0x9612184350442))))) (q (q (q (q (w 0x9420a805302d9 0x10d411084a10486 0xe2426e86f6804b 0x92014c0950cfa) (w 0x11ec54a4025865e 0xd344ed89ab13e6 0x10d4154832f05fa 0x942898511014a)) (q (w 0x5ac0d481aa82db 0x2a1c23d8459005a 0x17520b7c025086a 0x116437f802d043e) (w 0x5bc0ac81a10a6a 0x144c28882fd1356 0xcbc21a84fb004a 0x85c141416d82da))) (q (q (w 0x88621a816f89ee 0xb5c50d86c30699 0x13d427b80af0446 0x8741414243886a) (w 0x175418b82210486 0x13d427b82a9015e 0x94052843502da 0x12ec421888082db)) (q (w 0x13dc10b89c7150e 0x88621a850f14fa 0x12841aa89a909e9 0x940b681a3093a) (w 0xcbc17e4243886a 0x26ac12185110553 0x85c4e38a870346 0x90e21a802502da)))) (q (q (q (w 0x88c0d489ab0551 0x1c21a85110a26 0x90c012816d001a 0x9421a82430506) (w 0x62c0c680288353 0x1bac0e18049150e 0xbf418a865c8053 0x1c05284a11356)) (q (w 0x6a41c684fb02da 0x2940144049886a 0x116402b89f311f2 0x1240d18a8708f6) (w 0x6a427b851302da 0xbf2012c435004a 0x216a014c4b508ea 0x145c014848505ee))) (q (q (w 0x13dc1c685130093 0x27cc0bb8a87042e 0x1c02b81a70346 0x200c21a845f031e) (w 0x5cc2ea40a5804a 0x13d427b81ab015e 0x6aa0b6c513140a 0x2bc10c85d502e6)) (q (w 0x1220c6c4f509ee 0x2a1c0b6818d0a32 0x117c0c781c3092e 0x2940128803086a) (w 0x5c416881aa8093 0x3b409b86be8347 0x9ac29641a98812 0x1a7c0d486090cae))))))) (q (q (q (q (q (w 0x1bbc376885104ca 0x20e42ea84bd074e 0x68c37286e302e6 0x279c37e838b0aae) (w 0x1bec27e85190a2e 0x117c0ae816d031a 0x944018461086a 0x1244f9833b014a)) (q (w 0x29630c85d48093 0x294004821f02ed 0x68437140a588be 0x117c0c78049150e) (w 0x1260128803086a 0x18e426a81e506ad 0x1bbc3758423100e 0x12f447c83530096))) (q (q (w 0x13d437181730baa 0x2a1c2ae83390a2e 0x12ec37d86f7090a 0x63c23082210966) (w 0x1284012880308be 0x10d4024849d0946 0x5c4169822282db 0x13dc371818d82ba)) (q (w 0x63c24282f90a4e 0x574012880308be 0x12740b689ab0996 0xa0a0d0c4350092) (w 0x200c23c82fd0a22 0x10d402489ab004a 0x29402a86628353 0x1bbc0d4821d0dce)))) (q (q (q (w 0x6341cf83bb1296 0x14441c6864d09ea 0x5740d0847905fa 0x200c37b84cb0ab2) (w 0x26ac24e802508be 0x10d402484a10676 0xa2052c16d0dfa 0x9440180a50d86)) (q (w 0x29621a8049093a 0xa4543821b0719 0x200c22f818f0c16 0x10d4024849d004a) (w 0x1444292416d814a 0x11e417e418d85f2 0x2a1c25d818d13ce 0x63c057821b09ea))) (q (q (w 0x1274012880308be 0x29421a80491356 0x12ec29340a582da 0x145c265418d950e) (w 0xbf423c818d02ba 0x5b405284f7071a 0x63c024849d1356 0x10d4012880308be)) (q (w 0x10bc40a89b6804b 0x13c405782268093 0x213c29e40a5847e 0x17e1b6805e82db) (w 0x13b2012c0250df1 0x6361c88a4b148e 0x17ba0d0c2f70991 0x12e42a641a98b66))))) (q (q (q (q (w 0x88628f82fc843b 0x274a113c3c11295 0x4433842438ab6 0xc8e2ab8a26862f) (w 0xa8a19cc5591249 0x108452542a38852 0xd5e21289e0869b 0x27021cdc42b0cd9)) (q (w 0x109441d43bb8846 0x11e6211866e877f 0x181225ec4291199 0x10a451544c98aae) (w 0x14960a28a6e8a3f 0x67229dc4430b59 0x157440c419d8282 0x16ce2ab89608b5b))) (q (q (w 0x21d22f7c42713e1 0x108c1dc460585ee 0x182621088848773 0x2262305c425131d) (w 0x68c12f46198852 0xbae2b082ea8347 0x13ca095c3eb0255 0x157c10944f38856)) (q (w 0x19362af898a8427 0x21a32ec55f12ed 0x36a042c085000e 0x2932043c0d90012) (w 0x15744f440d98842 0x198e211896281b7 0x246a30ec55b0c39 0x7bc175466d8ab6)))) (q (q (w 0x19be213899885d7 0x15fe002857f00dd 0x19c61c6852709ed 0x1e00380090219) (w 0x2762370c1f909b9 0x113240ac803086a 0x11540bd4819885e 0xc1c3e64455805a)) (q (w 0x15c1bf48398f36 0x116450184849077 0x1f3423187e09087 0x126c02b81aa909f) (w 0x169c0b34875893a 0x12744d584ca8b4f 0x1f2423187dc910b 0x1133))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(3,837756402579759239),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(18,1058472916629209118),(20,8892398125847945208020),(34,16309092526),(36,38689869460746878073749542),(38,13892804747),(39,1425502),(44,16616688715103144019930474951534026758),(45,13651113095330943262770),(47,1067447679351627914),(56,113813010653323),(58,1562782060006162458),(62,127007485845639),(64,113813010899103),(65,7637843854910089724038),(66,927837191354318991),(67,963870386419859607),(82,134704335896755),(84,98416425255046),(100,1094492920239800467),(103,1053962723623813324),(106,145657470096019569166547312004427082432546),(108,1540294300586926150),(109,114852565094406983399596124),(128,120410617634973),(149,136905439797450),(163,91819019944070),(164,94018043199622),(165,98416089710726),(166,124804368777350),(168,14905419600110310195234),(169,92918531571846),(170,95117554827398),(171,99515601338502),(175,194620672491619),(179,1324087979945549830),(180,1324114368224616454),(182,13688060632172052971580),(183,9187577560622870315189),(187,8523413684433464967302),(188,1035927981531660455),(189,1049465169229701254),(198,34760233299147434435690518),(206,19949416044135956002979846),(207,1342130966025822218),(208,9298244509316563935374),(209,571983915489858026226276548746),(212,2711851),(213,837765199746654346),(214,1053944579064430763),(215,1053944578930204810),(235,100067437764751),(248,277328793864097631546246447120),(264,11289668611578937106450),(265,132506989830200),(266,11289920815357093109778),(270,139103993176252),(272,1139545409590984885),(273,837769598330101906),(274,1089973376620331187),(275,14630510679),(276,1089973376620322962),(279,133602609111123),(284,833265998635532440),(288,9298276039463032791218),(289,175930249535536),(304,1292566082363998234),(306,316949224343168704206558650393),(317,28411823044005510452027406),(318,614054529363309102598229131288),(321,9187577560622870315190),(326,7505387856700126030729720984199195),(335,65894353330339971014918343),(336,10551947485560401289245),(337,1540278906819895327),(340,14228750535),(347,11585118260682304167978),(369,1441220604195176496),(373,37783101309053011734274065),(378,247614002861602096447494873094),(385,1085497268340605101),(386,21542994014),(389,3514715),(390,11437499272096421175334),(393,113812943519879),(395,98968060395688),(401,14020088512500852293692),(403,8486466158039729242251),(409,129207314784410),(412,14020088508102268911676),(416,12175328513094859710474),(422,1540294300586926102),(427,12765709898993713274909),(428,73148646149317541506957516),(443,262473513392650549699564290058),(454,133605831123122),(457,139104529907893),(459,12470512451469814947858),(461,1288072926217846801),(462,968389932053233811),(476,34760417753075173089165338),(477,104576695564619044209549341),(479,1288079525166702606),(482,299616552599009877521965965362),(485,70375052902456),(493,16711868620),(498,1121523315976560841),(499,14430077081),(503,16711778457),(507,10552523946314583957535),(510,10551947485558790660121),(511,1950091627960025114),(512,1040449725516660871),(513,1139543211507310793),(522,1094495120404332698),(536,194621209395299),(537,1288077325875011610),(539,15705358563),(540,16242229475),(541,16242262243),(548,129206509478086),(554,128106460790951),(566,11807055688256702890040),(567,1139547061408899277),(568,13282196226605859799080),(572,12618090917005437362255),(574,136905372827849),(576,7600896314770914394139),(577,76171477306278366437531848),(596,76171477306278366437540043),(598,14610325769466728251436),(599,2515288693821595256373964144181282),(600,13429788193594314162220),(606,12618090908207934595091),(612,175930250043445),(633,316940156329556390618482655263),(641,139104932995277),(644,576527279736995896),(645,13724918087124272185396),(646,13724936103172250435636),(653,1139547610761756872),(655,1288077325875011598),(656,138554908754100),(657,104575551798932480008347677),(658,29922832695026112912244742),(665,8855274911783164182555),(669,297140974714950986839901093940),(673,819734304602578998),(674,9335137995814581158032),(682,28992077918),(689,14351864145614343323654),(690,13651153631026661179442),(691,14499438098204019736582),(692,14315123789751604543522),(693,2312442300355490579888528234397714),(694,14942159955973048975366),(695,15089733908562725388294),(696,15089887040847405711394),(697,3449143),(698,3481969),(699,3514655),(700,3547451),(701,968374536876777610),(703,193138594659002634868287946758),(706,3449113),(707,3514649),(708,3547417),(711,1116992766971658265),(714,1080963969751326737),(715,851278747542053002),(716,14499591230488700059682),(717,14647165183078376472610),(718,14794739135668052885538),(719,3187043),(720,3186983),(721,100066228912182),(722,247605539200120032794440384522),(723,1765440743427858438),(725,134702858969144),(726,544999334170386526),(727,139104060022941),(729,563016481593081912),(730,15089945614031377539106),(731,3186995),(733,139104059596856),(734,3383607),(736,123615100291544634567647238),(738,3547447),(739,963869287847886934),(740,3383611),(741,3416379),(743,2842939),(744,129207784136843),(746,711649014735487006),(751,38689094467781960478670862),(752,3547457),(753,1035908187906162790),(754,139104933011692),(755,1089951383434608754),(756,1080944184179867760),(757,15052993570294320398402),(758,13208413748962376736809),(759,12619077196526933065735),(760,1508763056686776390),(761,3481935),(762,3514703),(764,13208413754460270772294),(766,3449175),(768,129758144356491),(770,1035948325181448397),(771,2842911),(772,3357699279667662995482),(773,4243161012350123974670),(775,1116972981198831736),(776,576508585757302815),(777,1544791853705740358),(780,391851652568784910),(782,68725785452592),(783,122407096840658888262115334),(787,3383659),(788,3416427),(790,3481963),(793,1085494518957547718),(795,1441222253462593561),(797,139103993151661),(798,11437373169657520209951),(799,1670905838619754552),(800,3416435),(801,3449203),(806,188583223697464),(808,11585118278274758623261),(811,3449209),(812,1414199006430904346),(814,1693529397925978137),(815,819754099772031030),(817,4722848418613416312911),(818,8634116677871190270156),(821,113643749955257345633656881),(822,563001634427650090),(823,34760602292582301121044559),(824,9298276039463032750258),(825,132506990272655),(826,16309305557),(827,576512431430516758),(832,1135039612953878729),(865,133606435250389),(880,132506721837201),(895,8560329705972183711912),(896,136905372827879),(898,819735405792378934),(900,837768498281513018),(902,927821796849270862),(904,1135006073687965820),(906,981864992377716826),(908,120410281820299),(910,139104597450957),(912,11326598117525976858630),(914,1441222253462618141),(916,579425459663930110101102878920),(918,1139547611231699122),(920,4722911480553876996152),(925,132506923630797),(927,132506990272683),(965,119861130412127),(1009,1666447868389384242),(1010,196819561537571),(1011,3383655),(1012,3383583),(1013,2629919),(1014,1445707159513022486),(1015,113813010866315),(1016,11584825526706189361181),(1017,70375052902448),(1018,1094498968963268755),(1019,1288079525166702614),(1020,113813010899089),(1021,3088705),(1022,14698102867),(1023,1139547061408858324),(1024,1441214009541328913),(1025,1094503917638443206),(1026,1693419988130340967),(1027,27717009502),(1028,3088695),(1029,4722789854223926706202),(1030,8707921672962785788108),(1031,4464634545523806453830),(1032,2028448957264014187371642338213922),(1033,3481959),(1034,73450914556265487358607560),(1035,1414162721943052317),(1036,13208386729564038815782),(1037,129207314825423),(1038,13892149319),(1039,127008023109834),(1040,9150666051479267770566),(1041,14698537099),(1042,1058462474557784206),(1043,3547423),(1044,9003105606939157643476),(1045,118211392708743),(1046,113812742398087),(1047,28723642462),(1048,19261292638),(1049,1080949679992578107),(1050,13892116495),(1051,96722109052218387995254840),(1052,9298194954321929101383),(1053,113810930253963),(1054,282280554095039643588122443794),(1055,1396182408629731366),(1056,837771247731761298),(1057,9150666051479267508390),(1058,2629947),(1059,139104396075240),(1060,1139547611231568050),(1061,63145348290971402350547985950191345693),(1062,963850593868234838),(1063,9298276032309361516649),(1064,119861130018911),(1065,8929282597998741283018),(1066,2580767),(1067,284754620969366439527914356758),(1068,1134987379708313724),(1069,76171292834334579537576138),(1070,28186771550),(1071,120410416455834),(1072,16980541613),(1073,1135024764445753439),(1074,117661569892447),(1075,563016481659904025),(1076,2629943),(1077,28714165179367012799029270),(1078,2810167),(1079,2810143),(1080,3468379737509964496918),(1081,3383639),(1082,8707921672960638042284),(1083,2547999),(1084,139104530301141),(1085,1117010367546572857),(1086,108207347069405839422177310),(1087,3416445),(1088,1094504467595583658),(1089,3416411),(1090,9298240006267967209642),(1091,136350046101534),(1092,9298280537558256320614),(1093,127008023109774),(1094,136353804197974),(1095,9187528005075795230806),(1096,139104395829424),(1097,1085494517078286505),(1098,1053962173465329862),(1099,117659422408799),(1100,9150675058121249792105),(1101,113813010899115),(1102,113261375897695),(1103,120410617798795),(1104,138548934582331),(1105,68725785362461),(1106,1035930179346415677),(1107,1089973374874959933),(1108,138550143320125),(1109,1117012564959494239),(1110,13208413754460270542886),(1111,1117005967889727583),(1112,1117010365936238687),(1113,8633787858466026315806),(1114,8929278060856559296542),(1115,132506722082989),(1116,16174620839),(1117,8486340030308973068315),(1118,1058470171139195055),(1119,576512431430483982),(1120,16174882992),(1121,37783396492999086157127754),(1122,127007485706375),(1123,16174096433),(1124,3383667),(1125,16174678125),(1127,118211392684167),(1128,833263249520951440),(1129,3121515),(1130,35063091961346402097225750),(1131,100067302621214),(1132,1090000317138518223),(1133,316950433453554850310979551288),(1134,3505147117172510924826),(1135,2028448957264014187361744988487686),(1136,2028404384168011861222355525255174),(1137,1085496717980852429),(1138,9298275992726473170974),(1139,3088755),(1140,896376796195283413657660768326),(1141,571996609764141094017264181270),(1142,136349642858551),(1143,14698496147),(1144,14697521179),(1145,120410617634975),(1146,14020592919508079771708),(1147,129207314800782),(1149,309521584070567438007828676663),(1150,13872496541113814605880),(1151,1139543212648317098),(1152,1139544862251368652),(1153,1044962122311319758),(1154,139104396075189),(1155,34760122461037761619271706),(1156,13651108582383788974135),(1157,136355885498548),(1158,1445686270402904086),(1159,4722636729087212855318),(1160,16980082805),(1161,120410617634963),(1162,16980476085),(1163,11585073225236054728730),(1164,139104596959389),(1166,132506990731465),(1167,136905372819688),(1168,1058466323049865370),(1169,131953073455153),(1171,968389382498779286),(1172,14161641672),(1173,3449191),(1174,8486470663288824971398),(1175,1117025214578606280),(1176,1761484),(1177,851282596235452572),(1178,968389382498336903),(1179,2040012),(1180,127008761307271),(1181,851282596168302748),(1182,13893189791),(1183,1914089222441615402),(1184,16616688732438838669006218255830958086),(1185,16980476117),(1186,14698586314),(1187,117661570023519),(1188,9335169526511208865992),(1190,819754100241686674),(1191,117661570228358),(1192,133605361361050),(1193,1044962122311000233),(1194,118211594494102),(1195,3505129099475332309014),(1196,1288077324264357913),(1197,1671321),(1198,28412966746644430125785102),(1202,1099011915513651410),(1203,1053962723422486732),(1204,28411823044005510452002830),(1205,175930249510941),(1206,66528238600248),(1207,14698102859),(1208,1089991520709935306),(1209,13356005721448725102666),(1210,136905372786864),(1212,70375052869680),(1213,10551960980964509982742),(1214,1040449725517127830),(1215,7637843854910693818512),(1216,1117010369560772767),(1217,1139539913509396685),(1218,1139539913509298381),(1219,134156727762995),(1220,1292563883072307222),(1222,1058472370632253645),(1224,3468379737511575150618),(1225,8671005660219757420744),(1226,1085494518957400233),(1227,129207314825421),(1229,563016481592795192),(1230,4722789871266356781078),(1231,27918336094),(1232,4722789864667407892497),(1233,25569525854),(1234,16979992749),(1235,15200693646216236204092),(1237,129207784546474),(1238,1035945575932575944),(1240,14698561695),(1241,3514711),(1242,123617277192007761833295906),(1243,28455207006),(1244,13892698187),(1245,8966176092743230144716),(1247,4722789853673566847002),(1249,112163609231488),(1250,9335174029561348849864),(1252,4722789852024635015190),(1253,133604757094499),(1254,1441222257891827768),(1255,133605360902291),(1256,13893189767),(1258,1121529913046130869),(1259,14698561563),(1262,1040455772629418119),(1263,4722888963654916227154),(1265,1121528814205984944),(1266,139104865894636),(1267,9298276039463033012434),(1269,1085494518957662409),(1270,132506990485703),(1271,76171477315286115515269330),(1273,1094504467595583690),(1274,1139544311555875029),(1275,1139544311555596466),(1276,127558852821063),(1277,316941062728656085775382921233),(1278,1085496717980950733),(1279,1630361895557636173),(1280,129207784661131),(1281,127008761258150),(1283,226507985715248),(1284,10551960978765486702617),(1285,1090000317138518221),(1286,130306826453197),(1287,9335174031211086119112),(1288,76473745663681217957617864),(1289,1044962122311327951),(1290,126458200187082),(1291,1040451924875927757),(1292,1058462474557808840),(1293,8670987639222433071242),(1294,1089991520709894349),(1295,9335169527061300281544),(1297,1058472920723677391),(1298,1040448076048335047),(1300,93696068076206599713513494),(1302,282280554205729115229634494482),(1304,1612398074985767010),(1305,1135039612953886923),(1306,9187564043225576104141),(1307,9298280541963685626060),(1308,139104060276936),(1309,139104396075212),(1310,10551947485560669921311),(1311,623996742093032377856529334414),(1312,133604757094517),(1313,139104396075184),(1314,1117024664487215302),(1319,797222905616375946),(1320,563016481592803384),(1321,13651113095330338922551),(1322,139104395583661),(1323,3505151620222382448662),(1324,28714165179373609868795926),(1325,4722618714688569262102),(1326,8966135548799832473746),(1327,1094498968963571890),(1328,73450582456316567458594962),(1329,1441222253462552605),(1330,968391031765778567),(1331,127007083511974),(1332,1040455773166624934),(1333,13651113095330943262802),(1334,118211661652110),(1336,6862846396840845221949),(1337,37782437010073784464646166),(1338,529902417520453194116701962326),(1339,1121528813870399654),(1340,127007486189734),(1341,34760122461037210118594582),(1343,139104597401805),(1344,16913399937),(1345,6774919088359350094984720541106190),(1346,1121523315976249510),(1347,810742502202261534),(1349,1094503917571063974),(1350,1139543212648366256),(1351,73450730012249808406995078),(1352,1139547611231781052),(1353,8486321992267675230262),(1355,1085496717980590253),(1356,111225898316026438285582384),(1357,7748560361343505580127),(1358,16980582641),(1359,1139544862318485692),(1360,139104932995309),(1361,104576031423286146071388186),(1362,133606435250377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183a466c2cf0a95 0x23e6005800f0022 0x246e3d384ff0f55 0x2742492c33d0925) (w 0x130426d494b869e 0x1861b6806092bf 0x1e5a1b6c0770129 0x5324b0c6970712)) (q (w 0x258e005800f0022 0x25de3ed84ff0fad 0x262e36d841b0f6d 0x174a4c7c1b30b49) (w 0xd0c49b45d38b3a 0x26a627f875c9333 0x14b20e9c1d306fd 0xe8c27a49af88c6))) (q (q (w 0xe161c285ea937b 0x169a4e0c64109d1 0x268c19149c78b32 0x8bc29f43238aae) (w 0x201c1858661080a 0x232c29e422f905e 0x274e23b84dc8a7f 0x9424ecc3070dd5)) (q (w 0x5b427449db8416 0x9fc140896282db 0xacc105816c84ff 0x15c20a416d8ab6) (w 0x154c52d428180a6 0x440058148882b 0x27a607486ce93c3 0x14da4f8c4730dfd)))) (q (q (q (w 0x3dc4f44a058a1e 0x32c05d86ac93d3 0x3b407b86be9443 0x108c21286ea944f) (w 0x28be07586c69457 0x288435280bd0e9d 0x29261d18410948f 0x94a525c559136d)) (q (w 0x3a45044a4d8196 0x29be13482e494b7 0xa44149803f033d 0x2a26303835694fb) (w 0x2a562b0855f0fb1 0x101a4bcc26b12f1 0x291c42b407580ea 0xaa41bd48578e9e))) (q (q (w 0x26d615e89b48553 0x8c428585b50c9d 0x27760b989dc954f 0x7c53e814f02d1) (w 0x16f44ed820b061a 0x7c0b4414f8b92 0x2aa603188f694fb 0x244a038c35100e1)) (q (w 0x1cc4624aab8752 0x2abe316848e955b 0x19c2558c34f11dd 0x1ec4264ab382ba) (w 0x3cc2b14ab580fe 0x2ae62eb82e4956f 0x2aee159855b0b92 0x125c26d81e50c39))))) (q (q (q (q (w 0x3dc3ce80e70826 0x65c1598abb052a 0x2af62ad87309577 0x219255fc4730a6d) (w 0x5ac5424ac186fe 0x2b0e0ef88f6950b 0x1e72256c59b0959 0xa5407380f70826)) (q (w 0x77c56085550af2 0xacc2ad84f70932 0x12663d181970dda 0x1e8455e8abb0f49) (w 0x136a2cdc7a90f46 0x74422c88430052 0x1e8c2cd843503b6 0x219456188508b37))) (q (q (w 0x146443d859b1577 0x1e8c376815b0a26 0x14e41de85268b37 0xc161828a6e9587) (w 0x29bc562c3f50d59 0x1d3c56188070bae 0x2aec2cd82b30ab6 0x19b224cc7a30932)) (q (w 0x1e9c1058abb032e 0x12663d1874f0932 0x11143d2888f09b9 0x12945578a4a8b37) (w 0x2b0e22983809577 0x232c2474ac789ba 0x65c0e889b70c5a 0xffc2aa48cb885a)))) (q (q (q (w 0x2aec46587a487ff 0x232e21681970ab6 0xdfc46280571099 0x219442883a903be) (w 0x121c21b88cb1577 0x2b2e0e8859a9593 0x126427b8ac909f1 0x104c1d54ac98eca)) (q (w 0x6bc006805700a6 0xe3427d867102ba 0x234c29e4acd8a72 0x2b1c3d284a5091e) (w 0x232c43281d103be 0x156c566842d086e 0x13f424381970566 0x232e3b284991592))) (q (q (w 0x201c33081d10a7d 0x28da29fc2b30ab6 0x219442888d38c0a 0x226a29fc5390a7e) (w 0x201c24888650676 0x129429e86610c4e 0xacc2ad853f0f4a 0x272a29fc487032e)) (q (w 0x189c403848f1576 0x2b2c252853d0cc2 0x156c46585110a7e 0x1d9424c81970566) (w 0xb9229fcac909fa 0x226e159855b10f6 0x128c252873f0f49 0x1734316842f091e)))))) (q (q (q (q (q (w 0x232e0cb82b30522 0x223c2cd81cf08b1 0x14c086459b8f42 0xcec20988ef026e) (w 0x1294336849110a2 0xacc14885cd0c5a 0x166a029c765032e 0x1ab444d80531196)) (q (w 0xa442e485d714de 0x14fc3d3843b0416 0x1d3c0cb8499090e 0x14e3b282b30ab6) (w 0x19cc49789ed0701 0x26b417c82a88933 0x13740f282e28553 0xa429e86690bc2))) (q (q (w 0x128c27b838d09fa 0xacc2ad8881086a 0x126424a82a88a7f 0x21941e542a9931a) (w 0x156c15982a90b37 0x268a2e6c53f09ee 0x128c1a7853d10a2 0x156c15484990942)) (q (w 0x156c159859b0566 0xaa629f85cd09fa 0x213224ccab31109 0x2ad4560453f80fe) (w 0x2194428834f0752 0x128c46d8a410b9b 0x2194428834f093e 0x10d43d08463157a)))) (q (q (q (w 0x21ec15487a50932 0xacc2ad85390f52 0x12d41a2849e8553 0x223e1348ac48933) (w 0xacc27c85cd0795 0xfc44c945cd8ab6 0x156c2e685110b36 0x14463d1888f0566)) (q (w 0xf943308865100d 0xe3427e82fd0a7a 0x10d425182831356 0x1d3c15485111102) (w 0xa0e3d182b30ab6 0x53a154c5c50619 0xfc2b685a90b62 0xa44149801f0186))) (q (q (w 0x16f42e4824f13b6 0xd2424f401f8416 0xaa4334414f896a 0x236c29e816d088e) (w 0x14e43d4887b1236 0x1d3c3d382b30ab6 0x276c08e829282db 0x156c2de85c9100e)) (q (w 0x4763d3820b0566 0xaa6432834f10a1 0x1274251893702d9 0x5b63d084391356) (w 0x1c3c3bc801f1571 0x1e9c37682b30ab6 0x223c43d401f8e9e 0x5b4222801f088f))))) (q (q (q (q (w 0x7e141874f0f46 0x5b626b86731585 0x14fa141c4a30e01 0xcbc50a838106a2) (w 0xea4288c60505fa 0x219442884fb071a 0x156c1e58487086e 0x14fe3a784470566)) (q (w 0x166e159855b0795 0x2744209804d1099 0xea417e83430b9b 0x23d40b6488f873e) (w 0x223c27c84fb09fa 0x1a0417285d910fe 0xb920b6c55b0a72 0x13f429e86690bc2))) (q (q (w 0x25cc19d85cc911f 0xea417285d70c4e 0x156c27b84f9085a 0x5b43d284a5111e) (w 0x156c2cd886510a2 0x14fc22384870566 0x2ae200fc01f0e9e 0x111c159855b023a)) (q (w 0x14c00f874f0dda 0xe341d5401f8eca 0x122c203405389f6 0xb6c00f411d8a82) (w 0x5b623a84dc803f 0x1d3c3568a47121d 0x101e07e89208757 0x3a436681370755)))) (q (q (q (w 0xb9c2eb85c90526 0x156c00f820103ca 0xeae3b286ed0566 0x78a223c0c70ac5) (w 0x18c245c161032e 0x49412682910a7f 0x175c3f485bd0b92 0x9a45378a73049b)) (q (w 0x156c3a786ad148e 0xfd443d459b8566 0xa4c2e485d705ca 0x4dc36685cd81d2) (w 0x7c10083ab0b36 0x1d9437682b30ab6 0xb342e3401f85b6 0x11dc54643ab8596))) (q (q (w 0x19dc14589c88b37 0x125424687a2911f 0x226e251842d0676 0x171a189c31305f9) (w 0x29d21d5c3ab0726 0x104442f8351073e 0x122421848cb8826 0x118c2fc829509aa)) (q (w 0x15a430a87a1055e 0x158c2b682ff063a 0x21340328067005e 0x232c07380ff023e) (w 0x82440389cf10ca 0x1fdc128879d0406 0x16f42e487e70aea 0xba42eb85dd0fd2))))))) (q (q (q (q (q (q (w 0x281434585610f52 0x6440fa81930f4a 0xeac0be81f7032a 0x7940ea81d9134a) (w 0x1eac387879f0ef2 0x1d3c13484e10dda 0x13dc44d854681ff 0x1e7408a841282fb)) (q (w 0x1ea20c9c6ed0fee 0x5f427e850f0a5e 0x1fa431386570326 0x291c53785d70bb6) (w 0x1bb43a786ad04d2 0x2a842f241938556 0x15843d487a503eb 0x64e0c982038abe))) (q (q (w 0x9a4523888f0609 0xe02182c74f0d5a 0xcbc53c83ab83c2 0x21444e7851107f2) (w 0x1ea42af830510ca 0x64c2a5850f0a2a 0x1d9400f86ed0f56 0x21ec4b64193826e)) (q (w 0xc1627e850f0f52 0xea4209804d0219 0x5f4403886510a2 0x21ec17285d70c4e) (w 0x13e43b286cd0562 0x157c00f87ab0326 0x1eac18283f50f52 0x64c36682b1003e)))) (q (q (q (w 0x22409e404d8eca 0xec2b3857d00de 0x105400d82950412 0x282408f842b14b2) (w 0xb842eb87e90b92 0x3a4158870f0ef2 0x1bb436686ad04d2 0x18c245829480df)) (q (w 0x1724504811f10d6 0x22607482b10fd2 0x2242eb820314dd 0x1ab4158806f03ca) (w 0x13452386ed0d9a 0x1eac3a787650326 0x1432026c6ed003e 0x16842b4406f8766))) (q (q (w 0x82c2e686ec8113 0x5f6158874f0f4e 0x80e2af83f50f51 0x13409b86cd02fa) (w 0x1fc436643058eca 0xb9c2eb85c9026e 0x152a1d9c1e50dda 0x171c20ac23b047e)) (q (w 0x15843d281f303ee 0xece10087ab0766 0x48c41f853f051d 0x175c3f485bd0b92) (w 0x1ea443d82e511ba 0x24ea244c0e90e9e 0x143c2f2854b0396 0x4dc366817d0912))))) (q (q (q (q (w 0xecc10086ed0f56 0x80c3b2801f060a 0x154409a805e82fb 0x28c0ae823f022e) (w 0x8a4112800d0156 0x17e0e6805e8407 0x2ac0518117026a 0x13bc0528a5d001a)) (q (w 0x1b34101854b0a9a 0xc140be82ab0562 0x5f600f87ab0eca 0x804105804d0f4d) (w 0xb82026c74f0eca 0x1bb452381e5121a 0x80e3a786ad04d2 0x295c134824d14dd))) (q (q (w 0x896356874f148e 0x3820fac1f50f51 0x22c0338525046e 0x13ac276868b03d6) (w 0x10443d3838b0272 0x3bc079879d0362 0xa4417081f501ce 0x19042eb81210fee)) (q (w 0x16f42c385770b96 0x25a43d285c30b7e 0x8942af856104a2 0x295c13487ab0406) (w 0x1ab43a786ed148e 0x3a41308a5a8117 0x291c52b808b0d9a 0x22e3a786ad0dda)))) (q (q (q (w 0x152c20884fd0fc5 0x39c07b86410f3a 0x1e9c4ed88570b7e 0x1eac0f280ff12ae) (w 0x9a43768a47010e 0x1b34155874f0d5a 0x17a043c08b0562 0x2ac05181170272)) (q (w 0x13bc0528a5d001a 0x1eac0c9854b0a9a 0x22c15886cd0556 0x1d9400f804d02fa) (w 0x2964eb885680bf 0x65c3d0817303c5 0xa5c426842f00c6 0x39c07e87a3023e))) (q (q (w 0x10442068351069e 0x1bb43fb879d10ca 0x13a4275838b014a 0x1fdc3ce854b09fa) (w 0x16fc2bb85cb0c82 0x17c3d389db0b86 0xaac15886cd010e 0x1ab452382690116)) (q (w 0x1eac3a7876502fa 0x7e02686ed003e 0x152a026c905059d 0xb6c00f405f8a1e) (w 0x175c2e48916803f 0x22e2ae89ae810f 0x11c2052c8310735 0x38622684510656)))))) (q (q (q (q (q (w 0x2ada00fc01f0e6d 0x47e2b480ff81de 0x13b20bec0c3088d 0x57c037c4e900de) (w 0x15a42b8859f0c9e 0x64e057822282bf 0x1bb20fac5150a95 0x7e426d4203948e)) (q (w 0x7c16b8736844b 0x8de21784ec8453 0x10d4126c21713ed 0xc1623b884684c3) (w 0x290a195c3610961 0x14742a5436183ca 0x111e31280e08767 0x1fd2238c2d910a1))) (q (q (w 0x19ac54c421f843e 0x2192244c55f08c6 0x9ac362448b85b2 0x13be390821489d7) (w 0x16002858b01f1 0x3e617682f107a1 0x13be0a1809f09dd 0x99c288c1eb05d1)) (q (w 0x32c4c484328a4b 0xb162e982c48a7f 0x122bec2630ad1 0x1d622c3c06b00da) (w 0xd5a2c5c75508e6 0x11ec22e43578722 0x23b42c786a48b3f 0x291c060869e8b1f)))) (q (q (q (w 0x3c4f045c38782 0x172628788288b8f 0xc5a2e6c86f0699 0x1a0a2e9c1fb03fa) (w 0x127a2eec69904d6 0xb0c3ed435586aa 0x3ac3d946158dae 0x158c318466b8dae)) (q (w 0x1a2e100880a8c63 0x1bec372826b0795 0x1e7406587508ddb 0x1c8607888de8e1f) (w 0x1d2211fc23f062d 0x1604066479d81ee 0x14ee196853a819b 0x202a2c0c1fd13a5))) (q (q (w 0xec2b6479f8416 0x13ae27586da8fc7 0x1fd63a6826b0f31 0x197e32f826b11f1) (w 0xb3616682cb0e11 0x1c7c3df87831021 0x20c60e2895e9023 0x1022423c4bf0e01)) (q (w 0x171a19fc0f5067e 0x21ae0ca8857837a 0x21ee18b801100a5 0x1dac3b789af0ee5) (w 0x226e18b8052911f 0x232e3ba83bf0df9 0x226e00889631135 0x44007800b0e29))))) (q (q (q (q (w 0xd3443787f6801f 0x232e46587b88023 0x236e3ba80f70f71 0x136a46fc31912fd) (w 0x199440f88f586d2 0x34406b814c921b 0x1f6c2d987d6921f 0x248618c8a449237)) (q (w 0x29a249dc3690825 0x246c3ec48df91be 0x255e0a484a09237 0x170a030c1cd00c1) (w 0xb2416641cd848a 0xcfe212833e859b 0x16922e1c55d1531 0x5044c745a58282))) (q (q (w 0x2576214895c92d3 0x2642256c4410959 0x50c4a0497f8852 0x29621580a49283) (w 0x24024c4c4231545 0x10840c6498f8a2a 0x10862af8978831b 0x8824bcc1c30b8d)) (q (w 0x1bca4c8c54b08de 0x2f44bd49a393b2 0x26be07686dc934b 0x213e28485b3109d) (w 0x22624e5c0f90ef1 0x1b5a427c509109e 0x226635b86f7134a 0x1e6c41c80690c31)))) (q (q (q (w 0x1eac37e869b0d7a 0x213e427891a934b 0x22663d288990edd 0x127a280c50105e9) (w 0x265c49841d383a6 0x103248dc3a3093f 0xae43f849d78746 0x39c20889e88fe3)) (q (w 0x289c4f486ee93b3 0x22160a4888493c3 0x1f8a51bc2d7009d 0x1fba3f1c1510032) (w 0xe4411b47ef80ae 0x144613b8510846f 0x19c2520c94905f9 0x5240ab814b11fe))) (q (q (w 0xda44974a57829a 0x296644a837b05ee 0x11b640385d708d9 0x20f231fc2790c7d) (w 0xb6c027483d8362 0x2ac05684fa94b7 0x29ce1a1840e815b 0x225a466c8611199)) (q (w 0x1e8a53ac2d705b2 0x104a3d1c6f50852 0xb5c44b4a8d9332 0x1bbc215878c9533) (w 0x23743b14a2b9456 0x237611484270d96 0x2272550c34313a1 0x154c4e14aa385ae)))))))) (q (q (q (q (q (q (q (w 0xb5c53a83df1542 0x1bcc21587909387 0x270e4e18aa29567 0x2ad637b842b0f29) (w 0x1aaa4e1c2d91385 0x294255bc69f0856 0x22a45284ab98586 0x11c23a3c7430e8e)) (q (w 0x109437944719386 0x109437e48a98f5e 0xb5c0224abb8f72 0x2449a83af07be) (w 0x35c4e18a2b14ca 0x52a06bc2d908e2 0x13ec10f80d7113e 0x10ac38643af8746))) (q (q (w 0x96c49644718baa 0xe8c06b84fb075e 0x1bf4215879a875f 0xebc24f84368e1b) (w 0x1c5224fca750746 0x1bda38ac5d5084a 0x1b8a49ac7b3084a 0x279a371c739084a)) (q (w 0x109434f49c387c2 0xb5c3714a658d5e 0x127e16c849f157b 0x1bcc37c88c30ded) (w 0x2b0e46187a69583 0x175642684290ba9 0x1e863d084290de5 0x21363d284290ded)))) (q (q (q (w 0x194c1e188c914d5 0x22d44728805101e 0x1e8c45884290df2 0x15ee16b857a8787) (w 0xa142a58137059d 0x15ec12f890b05a2 0x55c0a38a99093e 0x35c0a981550296)) (q (w 0x249a12fca9907c2 0xe94477892d0686 0x35c12f828581a2 0xe74493425f9532) (w 0x97c55e439d87be 0x199c32b852a84bf 0x29c22bdc4630aa6 0x13fc2bd853d05a2))) (q (q (w 0x17a442c84a50aa6 0x183a009c0d70026 0x179c2f1801307c2 0x97c54c849f01ae) (w 0x4e54c80d7050a 0x230c56084250f69 0x1bd212fc9351152 0x2af2142c7b1084a)) (q (w 0xd3c4ab40138026 0x206c49645e388e2 0x35c2f180d1074a 0x4c54c849f0872) (w 0xb4416b8a1a8bc7 0x1c54068839d068a 0x35c00985e31456 0x4e54c849f0872))))) (q (q (q (q (w 0xf544988a0d13c9 0x4c4118aa281a3 0x36e2bd80da8027 0x1e5a1cec34b0819) (w 0x10ac3c943d58856 0xf5437c449f8dea 0x29ac473880487ab 0x15ee1f088af09fe)) (q (w 0x2af206dc4ff01b5 0x109437c40138026 0x207440745e38f6a 0x72c485854a8f63) (w 0x131a402c9e502ba 0x28744f2880511b2 0xbec1b48970898f 0x4e16c8012901f))) (q (q (w 0x24dc50a82a90951 0x2902254c8510c0a 0x20761f083d907be 0x23661bd83d30819) (w 0x20741f083df0906 0x239c1a788d891cf 0x239e55e8a990026 0x28ca485c1170279)) (q (w 0x28541a78483066a 0x6960d281fe924f 0x1c62473c2d911cd 0x239c2454105820a) (w 0xd2c08584128917 0xe2c31f8a6a8217 0xf5427f8553141a 0x12d421b849f075e)))) (q (q (q (w 0x2adc520892f0e1a 0xf8c1ec83df1262 0x2acc00983e1115e 0xb64473848b1456) (w 0x53448780c88027 0xb6446f40c98876 0x29a40b8890d0122 0xd0c22480c91042)) (q (w 0x1441f083df1262 0x35c40f83190702 0x244a009ca750026 0x3260858471074a) (w 0xe8c1e9843b1041 0x4e0098aa281af 0x42e3b1842b0dcd 0x4a1cec39d12cd))) (q (q (w 0x108c39c401385b2 0x10a437343af8e6a 0x10ac3a644238eca 0x219a215c0130dca) (w 0xf8c55b870d09fe 0x112643283e1115e 0x112408582d31139 0xf8449883d508de)) (q (w 0x2ec35f444990ca 0x42c07e89db0572 0x10441ce80c908e2 0xf7c41080d7063e) (w 0x14f432d85c51262 0x9bc297865510fe 0x10ac43283e3156e 0x154c55a849f094a)))))) (q (q (q (q (q (w 0x32638688af09fe 0x3243ff80d71419 0xf641ea843b0892 0x21941f0893107be) (w 0x10b44fe8a448193 0x14bc32988c909ce 0x1c341c583d309fe 0x154c0648a1f132e)) (q (w 0x24c41ef83d907aa 0x22bc1f18ab704de 0x326215886507c2 0x29ac1c584830819) (w 0x13fc29786531192 0xf7c2a9846f0e1a 0xf8c55b826f1262 0x10ac43283e1115e))) (q (q (w 0x35e55983d5093e 0xdcc1d8878f05e9 0x36c2bd88c30652 0x8c498835d0782) (w 0x194c3f3844d0bf2 0xf8c55b826f11fa 0x10bc231842b10ca 0x140206dc3d5093e)) (q (w 0x29ac1ba83290886 0x2a6c251838b091a 0x36c38680d10ffe 0x17e422682ff0046) (w 0x194c3f386271192 0x35c55a846311fa 0xf041ea849f085e 0x9bc498835d07b2)))) (q (q (q (w 0xf8445783e3156e 0x324559842b10ca 0x42c15389aa81a3 0x194c46485650416) (w 0x1c341c58ab511fa 0x287c4cb833313fa 0x324559843901a2 0xf7c4988ab704de)) (q (w 0x10ac1ea83e307b2 0x32643283e1115e 0x24c2068c26b0855 0x9ac47d40d78686) (w 0x36e00984290dca 0x42e06480d711b1 0x4c37284290e9d 0x10ec49c84a8854f))) (q (q (w 0x10ec49c42f58baa 0x1e841e18ac286e7 0x175417a884d06e6 0x218c50e89371162) (w 0x32444f810b0f46 0x1be217ac40d0676 0x7c211842901b6 0x244c17a40db8026)) (q (w 0x24dc458886301b6 0x36e08580c9143a 0xbd619786811489 0x2b0442684291585) (w 0xcec17a87a1124e 0x36c1db897107f2 0x287449b88b112b6 0x1e8c21d88630192))))) (q (q (q (q (w 0xaa442940db8216 0xb1c00342f58192 0x11dc00589910596 0xc74013845b08ea) (w 0x13f446a400b918a 0x23b42a586f9116a 0x108c08a8429039a 0xa9c0098007003e)) (q (w 0x1cc1de831286e7 0x40414e813d0a96 0x256c00587a106e6 0x36c26388050876) (w 0x42c50e893705ea 0x245a005c4110192 0x16fc2a585cb0556 0x9bc1e2825109fa))) (q (q (w 0x73437c869f0416 0x244c00f84230852 0x1044073800b0baa 0x22c44ad82a70026) (w 0x24dc17a80db1046 0x2e064810b143a 0xe0404881d90105 0xfe4004832f1182)) (q (w 0x131c00583b7075a 0x256c49b82f501b6 0x2e064810b143a 0x19941b481d709b5) (w 0x20e40f8a691116 0x4c37284250ea1 0x10c21f89688193 0x814225853d091a)))) (q (q (q (w 0x128c2f6848f0416 0x24bc217805b05fe 0x21fc04188a914b2 0x19543f386271192) (w 0x2994137852f0ca6 0x4c2a983e307be 0x13fc0648a2b10a2 0x2c14285e31156)) (q (w 0x1ec412f405b8876 0x10bc49a84ff1456 0x16c49085e31152 0xa144558a2b10a2) (w 0x24c202dc43b0016 0x12d449840db868a 0xf7c06d881f125e 0x42e06d881e8203))) (q (q (w 0x1b8a0ebc1df0941 0x28ac42880db117a 0x28ac428810b0872 0x16e0058abb00b6) (w 0x16a085c26b0191 0x16e005885107c2 0x77e21d80831241 0xdec12fc36913c9)) (q (w 0x1f9c2fc82ff112a 0x207449a88fd0ca6 0x42c0ef88a9085e 0x28ac2f188510026) (w 0x2c455828500b6 0x42e005885107c2 0xf841ec83df143d 0x2c428805b0216))))))) (q (q (q (q (q (q (w 0x11c405984008017 0x13e410080ab04a2 0x171432b852f09fa 0x9bc2a9862f0c56) (w 0x16e21583e3156e 0x16c4b982131569 0xcec1f18ab704de 0xe8c208840d00aa)) (q (w 0x10b421b842b0016 0x259c17d8a0d13ce 0xe8c24f88af0e1a 0xe8c20680d70016) (w 0x9ac153405b8016 0x194c313848c8217 0x118433a8531085a 0x283419d8a3305fa))) (q (q (w 0xa762518553081a 0xea417e8aa10ba9 0x1a04109829d073e 0x2194411810b0f46) (w 0x2aac16e429d8016 0xe040f080270baa 0x4c1fc832f14f2 0x78600588651046)) (q (w 0x7c2e281cd04a1 0x123410082a50c5e 0x19d41de842d09f2 0xcec1a1895b03c2) (w 0x2c0098411081a 0x22c408582a710ca 0x1754550895a854f 0xa9c1cf83a903c2)))) (q (q (q (w 0x208c14e884d094a 0x22c43d188650016 0x108a14ec05b10c6 0x178444b82d3139a) (w 0x249c42688fd0cb6 0x154c085829d0f42 0x16c43188b110ca 0x23bc4e885d480b7)) (q (w 0x16aa14ec8651046 0x28342a3854d01a2 0xe8c02d88af12ce 0xe8c20680d70016) (w 0x128c15340d18016 0x2c0f08213073e 0x225a085c8b10216 0xcbc460838103b2))) (q (q (w 0x42c21b867505fa 0x2c14e834312b6 0x42e06887a310ca 0x104427d80ad1299) (w 0x1fc44b42a78026 0x10dc15383a90baa 0x256c1a8838103c2 0xbf419789010a2e)) (q (w 0x219414e8343131e 0x16c005810b01a2 0x3460e6820280b7 0xf8443289990539) (w 0x246c005405b80b6 0xaa414e410b80b6 0x84a02dc05b0216 0x78640f810b86d2))))) (q (q (q (q (w 0x207452c83d31385 0xf641f081e1086e 0x2cc4be41e19262 0x9c0a38253074e) (w 0x14c4230845d02c2 0x18bc31585c50cae 0x2aea013c3190aa6 0x10b401389730b76)) (q (w 0x291419d8369068e 0x28ac40f83191116 0x299413789310016 0x21441f088ab07c6) (w 0x9e02d89350192 0x1fe405d88010cf9 0x13ec100804504a2 0x2c515837b07a6))) (q (q (w 0x196c2e285e107be 0xf8c532826f11fa 0x32442883e11156 0x1fc371420380b6) (w 0x279c1d38a6d0e2a 0x10dc101834707b2 0x24d414280271152 0xf8c532826f03c2)) (q (w 0x2c1f088ab0192 0x16c51588511262 0x24c410183690b76 0x9c21b88a9126a) (w 0xf8c532826f03c2 0x28ac1f088ab0192 0x16c142800b10a2 0x1b8c21681d68017)))) (q (q (q (w 0x23f432987e70bf2 0xdec13788a905fe 0x36c532881f06fe 0x24d445580c907c6) (w 0x28ac1f0800b0202 0x4a4005c05b10a2 0x16e009872e804f 0x1f243698ab90f99)) (q (w 0x2c09787468193 0xf8c02d88ed0e8a 0x25dc30a896c80b7 0x16a080c00b025e) (w 0x24ea02dc00b05b6 0x2c02d89e50252 0x9c208405b9262 0x1d8a013c05b0746))) (q (q (w 0x11c02e405b920e 0x17616d83ae808f 0x112013c00b004e 0x1dd20ebc00b05b6) (w 0x246c50f41e185aa 0xe7c4b3420387b2 0x2604005428585f6 0x261c46e429d804e)) (q (w 0x10442c780e7020e 0x4bc098839f077a 0x1e2c0058013053a 0xbec06742a7804e) (w 0x33e013878b053a 0x1e5c3a6805b0d95 0x41c2c7801f084e 0xedc097841101ce)))))) (q (q (q (q (q (w 0x1e2c005801312b6 0xa9c0678a0b05fa 0x25aa013c0270f16 0x2c00981310b1e) (w 0x33e16d800a80b7 0x2c01384831279 0x1a6c4618696853b 0x204400833b0d26)) (q (w 0x23f432d87470bc2 0x77c064829d0202 0x4bc09881330b1e 0x75c013800b0026) (w 0x128c0ef892e8193 0x17643ec887f0a82 0x23b4161805b05d6 0x4cc36d898b0d32))) (q (q (w 0x2c2a9812f0262 0x1d743db81d7004e 0x3243e987e10026 0x2c040874080b7) (w 0x23f439e40c984be 0x248c17485db0cae 0x32406787450aa6 0x4cc0ef881d0b1e)) (q (w 0x2c00983e31262 0x16e02d81d7004e 0x9c06d893d0015 0x554442405b80b6) (w 0xf4c093837c8193 0x35c005840d0826 0x7a013c05b004e 0x9c113805b85aa)))) (q (q (q (w 0xedc4d8800b0026 0x9c005813107f2 0x10dc03e814c804f 0x17602e800a80fb) (w 0x9a067c12d0701 0x53406440db87be 0x2c16d89468193 0x109c36540db81b6)) (q (w 0x109c3cb41018d9a 0xcbc06741278f4e 0x9e00580db004e 0x4a416d8a49128d) (w 0x1d3202ec05d0016 0x36e009874f084e 0x75e35584270d59 0x4c11383e100b5))) (q (q (w 0x2a3202dc0270016 0x2c02e805b0252 0x11cc481405d804e 0x30453d876283bf) (w 0x36c009801f084e 0x4040eb812705aa 0x4c4097802707c2 0x692005c05d0016)) (q (w 0x127426b8195037a 0x26644b8401389b6 0x9c1f583e10016 0x2032005c05b00ba) (w 0x155c3ed40278966 0x26bc3dc405b8aba 0x36e00586ec80bb 0x4062ab85590fb1))))) (q (q (q (q (w 0x49e00580f70809 0x7bc05d826913f5 0x4dc09c86a70d0a 0xae403a41958016) (w 0x8ba03ac00b01da 0x696076800b0d16 0x1fb20dec00b14b5 0x75e0058a6f0176)) (q (w 0x28da113c00b0c39 0xae40d2422f8016 0x9b40b18252834b 0x9b619e897284bf) (w 0x1eda14ec55f0f31 0x2c40342a78abe 0xbae13985688553 0x1fca17aca270525))) (q (q (w 0x157c3f043138016 0x2c1e543478ab6 0xdd613486ae86e7 0x1c221bec55b0f71) (w 0x13a1d3c1fb03fa 0xebe169804f8016 0x21720b5c16b0b3d 0x7bc2ef43c38016)) (q (w 0x10821e2c00b00d2 0xb4c39743cb8016 0x18c0b081e287ab 0xba4092825303ca) (w 0x2c2f088270b8a 0x48600581208803 0xf22092c00b0249 0x2c09143c98016)))) (q (q (q (w 0xf3e00583ce8247 0xf321e8c00b07a1 0x2c20443cd8016 0xde60058378880b) (w 0x177a204c00b117d 0x2c45144218016 0x109600585b28847 0x2722213c00b12f5)) (q (w 0x2c2aa44298016 0x10fe005899e8857 0x26da224c00b105d 0x2c132445b8016) (w 0x11c600589be84cb 0x212a241c00b0ced 0x2c541448b8016 0x12a6005866c893f))) (q (q (w 0x122263c00b0a45 0x2c4ef40498016 0x148e00585ac8a03 0xc8a2a9c00b1411) (w 0x2c40543238016 0x15960058a4a8aab 0xffa08ec00b0239 0x2c07c43ff8016)) (q (w 0x15ee00589a081f3 0x1e7a13dc00b04f5 0x2c427459f8016 0x16b600587308b57) (w 0x14222d9c00b1131 0x2c4e545098016 0x16fe00588708b77 0x11b22eac00b1339))))))))) (q (q (q (q (q (q (q (q (w 0x2f42df400b8016 0x2a742ad87de88db 0x9fc0c882388b7f 0x10dc2398abf09ba) (w 0xf3a11cc4c3096a 0xb6c4d245d99366 0xf8402781f90ab6 0x264c1f88a0f07ea)) (q (w 0x8e426d8701086e 0xf8427c84f5126e 0x1b9211cc3f507e2 0x1eaa068ca4701a2) (w 0x184c1e445df8ab6 0x156c2f1c8390f9a 0x247c4c984610bbe 0x10b41f883e1086e))) (q (q (w 0x4a44ac86fc8c27 0xcf41be841301ce 0x17fc413862d091a 0x1e6c06083cd0c06) (w 0x156c3ea86bd0ebe 0x2440ec88d08c2b 0x9fc2ef861506fe 0x128c261836909ba)) (q (w 0x1c042398abf086a 0xf8421689370c26 0xe2c1f88a0f07ea 0xc740a3427f8472) (w 0x77c22c84571046 0x28520efc3e108e6 0x5e2309c3e11332 0xb720bcc1d504b2)))) (q (q (q (w 0xc5c0ff82190266 0x185616a813c8433 0x7ec11180b1022e 0x242a058c15d038a) (w 0x8ec11e81f905b6 0x2c605883170432 0x174c0428035005d 0x85c16c82d704b6)) (q (w 0x11fc0a581790162 0x28cc205834b09b6 0x283c1fa836906d6 0xf843098321015e) (w 0x11a017c93707e2 0xdbc04981c70226 0x95c420403589b6 0x2162ad86fc808f))) (q (q (w 0xf3430188270242 0xc5c10b801f01a2 0x130c023853708fe 0x39c1528129006a) (w 0x24dc4fe802f0826 0xe2c1f88a0f07ea 0x8e427b80af03be 0xbe1f0827f1052)) (q (w 0x1d201ac55b0d79 0x7dc02240478836 0x1374289855b0e22 0xbc29a83f1141e) (w 0xbc29a8937116e 0x20a4289887a805f 0xc1c2f88378808b 0x2be2ad879a80eb))))) (q (q (q (q (w 0xba058c4b70605 0x13a017c5bf07d6 0x21bc1e8411383e6 0x7162e784c682f3) (w 0x77e09087f7145d 0x1d6a0fdc0690249 0x1fac091421985ae 0x179a11cc0e914c6)) (q (w 0x3a4091423d86a2 0x1c040e4897484af 0x38c04c81208393 0x15dc2244099816a) (w 0x9fe43f843e84b7 0x2a019c3370065 0x41c209400b8abe 0xc0e1c88404820f))) (q (q (w 0x1012190c1f7009d 0x11cc48f43378c0e 0x2f42e689588697 0x240a1a8c3f50d7a) (w 0xdae239891f0876 0x102e1fa83e1134a 0xdfc17f80630c31 0x204c51844b786f6)) (q (w 0x10bc03185ff0702 0x1184444860b069a 0x26643ea8a3306fa 0x2f420584b7068a) (w 0x133409c812f0dfa 0xf842ef802f09c2 0xd1c49b83f5006a 0x3ac1a8440b9502)))) (q (q (q (w 0xbc25b899906fa 0x1b7454083e10bbe 0xd1c1fa80350816 0x102c02e81e0806b) (w 0xd1c4cc8035010a 0x182417f80ce83c3 0x26641be839103c2 0xf842ef802f0676)) (q (w 0xd40428a81068e 0x14dc0ad8520819f 0x7244ba88d103fe 0x33c4d6808108e6) (w 0xf8401784e10266 0x214540834707e2 0xb6c09e4035806a 0x71c04981ff019f))) (q (q (w 0x135c26d836f08fe 0x2a041a3893707ea 0x19bc095837c8127 0x24c25184b50faa) (w 0x177c01784e10f9a 0xd4057840b07c2 0xdac5408347126e 0xf84540802f09c2)) (q (w 0x12c2049c035068e 0x124c0da803b0c62 0x26cc31485ef091a 0xe54310861b0bea) (w 0x11842f1844b00ea 0xbc3ea842f09ae 0x1e24395835d099a 0x20e43e6833b015e)))))) (q (q (q (q (q (w 0x24dc04983690e02 0xd1c1f085df1502 0x4cc0094075806a 0x3ac02e80850eea) (w 0x1d4505837d0772 0xda438087cd0872 0xd405780930676 0xbc270840b0dba)) (q (w 0xd1c49b83e10bbe 0x182009c55b1502 0xd61bf80950096 0x1512025c1f906d9) (w 0x222c25f84db03b2 0xf641ef8a4105fa 0x17600983e1152a 0x1f7203ac55f0ee5))) (q (q (w 0x1ec41d40858abe 0x1f5a049c1ad035e 0x1c044c640958ac2 0x2a52057c47d05fa) (w 0x157c3e9412b87e2 0x71e2af88f8835b 0xe0446081d9009d 0x4f20f0c32f0256)) (q (w 0x152c4ad81150252 0xedc2088013077a 0x4a61a181e105fa 0x1f4167841509ed) (w 0x131409e8107020a 0x143c02f8a7f022a 0x23bc4b882fd0bca 0x2a541fa83eb0826)))) (q (q (q (w 0x4a400981e100ba 0xedc50883ac80fb 0x78402e840d11de 0x1f603e81290026) (w 0x5540a98157038d 0x274441188ef020b 0x1aea03ec12900fa 0x8a430c81078abe)) (q (w 0xef409e854b0592 0x151444382fd12b6 0x18c02e807b00f2 0x1bea03cc1e10026) (w 0xfb435d8619025a 0x136a03dc55f00c6 0x12fc1b78137149e 0x1ea208ac2fd07f2))) (q (q (w 0x1e408a855f00f6 0xdec17f805d135a 0x1e60f0801306fe 0xfac4d6884705f9) (w 0x4c02e81e100f2 0x186409686f680f3 0xdec1bf82ff00c6 0xfd42b087a50d6e)) (q (w 0x1e602e8079152a 0x2a5203dc9490e51 0xd1451d82fd07d6 0x45603c81e10026) (w 0x1740098a9500f6 0x1ee03c807d03c2 0x1ec49b85030025 0x13f416485488253))))) (q (q (q (q (w 0x19043fb84e70ede 0xd3430185fb104e 0xb6c37b813d017a 0x2541c8842f009e) (w 0x1ecc3e386b70f9e 0xda42f281290f4a 0x1740098115126e 0xfd42b0807900fa)) (q (w 0x157c36d407b80f6 0x3b407b8887025e 0x4b616486148253 0x18220a9c0130a96) (w 0x8a403a83910252 0x8bc111415582a6 0x2141db84f9082a 0x1441c082ff02aa))) (q (q (w 0xa9c17d835b001a 0xcec1f6811500fa 0x4c1f5805d00f2 0x13e42a58299077a) (w 0xe0417f8155010a 0x4541ad82a700a2 0xef41db83eb07da 0x1f402e801305f6)) (q (w 0x4a028c0790676 0x71a0aaca950a8a 0x11dc0aa81f3122a 0x256c1b484db09ae) (w 0x1740098a9507f2 0x14403d807903c2 0x5562b0876e80a3 0x18220abc5610dad)))) (q (q (q (w 0x1eca0f0c39101da 0x158437b42c98ac2 0x55c07b812f068f 0x5541c881e10c12) (w 0x115c17f812d0452 0x153421d80950a6a 0xda416485e50a8e 0xfd408a8937108e)) (q (w 0x1e419d807b00a2 0x146009805d00fa 0xb2202ec5610d6d 0x1e607380eb10be) (w 0x25203dc5610f49 0x18c16485e50c16 0xdec1c0834306d2 0x1e403d846d05fe))) (q (q (w 0x211c0ab834700ba 0x4cc00983e1126e 0x1f6028813b0272 0x136c1fc80911115) (w 0x45617b82fb097e 0xe02096c91d1471 0x5b419780918122 0x12c027416d85fa)) (q (w 0x41a025c07100c2 0x12c44a82ff08da 0xb1c114807513b2 0x5b41de83b70a96) (w 0x28ec09684c1038e 0x160401981151262 0x2ab403e8a95110e 0x4ec09c81330026))))))) (q (q (q (q (q (q (w 0x56c019406180a2 0x4cc16780070096 0x1304028813b0272 0x10441de854b1286) (w 0x207450a832706b6 0xbe417d8a3b00c2 0x1e54a8013076e 0x1cc01881fd0069)) (q (w 0x244c1638105038e 0x152c260835b000e 0xedc4a183271476 0x4e417c82fb077a) (w 0x4c40e8a1500a2 0x2302003c061152a 0x1c1fc832f0122 0x4ec0098a95103a))) (q (q (w 0x252003c06100a2 0xda416485e50722 0xf340098a150c0a 0x1e44ac85930bfa) (w 0xfac17e813902ae 0x4ec02e80bd07e2 0x1ec0288133068e 0x1840038a9d07c2)) (q (w 0x7e402740078026 0xce49b81ac8063 0xd600389370539 0x1f2a025c5bf0109) (w 0xa4a028c55f126e 0xa642bc80750252 0x19d4216848d0c5e 0x1c4b382a7067a)))) (q (q (q (w 0x21e42518033006a 0x13e4100854b0556 0x4c17d8a3b077a 0x1d72030c3b707d6) (w 0x1c62af86bb0182 0x11dc26e81fd02a5 0xb1c33781c700a2 0x27942a584a30982)) (q (w 0x220c202812900ea 0xcf41f683bd0bf6 0x12c1c88033006a 0xa9c1ec888d00c2) (w 0xbec1db8a3b12ce 0xce1f58013000e 0xbfc22f8171009d 0xd34038843b01b2))) (q (q (w 0xcc23c805107da 0x12c1ec888d006a 0x28ec4b382a700c2 0xfac0098007076e) (w 0xcd4481403385f6 0x279201ac2fd1262 0xd64153866f0946 0x4c4988051111a)) (q (w 0x1460d68007053a 0x28ec028843b0069 0xcc003801308de 0x140c49b80358096) (w 0x290201ac0350026 0xbc0198013088a 0x12e19a803509c2 0x71a028c55f0f95))))) (q (q (q (q (w 0x12c02884771062 0x153448a84e1005e 0x12e26b8013006a 0x145c2a582cb019d) (w 0x1b8446081f7038e 0x256c17e8335009e 0xcc02584c1097e 0xd4270802f0026)) (q (w 0xce16b8758805f 0x34416987f702a9 0x18bc16b8347104e 0x128c216848d05b6) (w 0xfd41f085e50b92 0x4c0178a9507d6 0xb342a5403587f6 0x1ec1fe87f702ae))) (q (q (w 0x2a541fa805d07c2 0xd1a025c013005e 0xbc025805185b6 0x1c54289030a6a) (w 0x12e0178a9507c2 0x672030c5610f8d 0xa340da801b013e 0x114401c818d0926)) (q (w 0x127c21783070cde 0x204c2f987830f8e 0x101432085ff0c5a 0xe441e685fb1106) (w 0x209c0258561067a 0x10ec00383cd0c06 0xd404a8391090e 0x2a541f0807b067a)))) (q (q (q (w 0x2f40284035805e 0x1741f0807b006a 0xd60178a9507ea 0x13a025c2d90eb1) (w 0x21bc0904035806a 0x104c1c580e7079a 0x182028c369141a 0x139c217806188ae)) (q (w 0x242fd894f0c82 0x1c1c583ad079a 0x121c2f2843b012a 0x1442a3853509fa) (w 0xd1c1fa805d017a 0xb241f0807b037a 0x4ac1f582fd006a 0x1c60178a950026))) (q (q (w 0x11b417f830700c1 0x14d4038841101ce 0x1442f285470876 0x1ec0de8347017a) (w 0xbf41fa805d07c2 0x121c0958a9507d6 0x4c01780350592 0x1c2b08794806b)) (q (w 0xb4c09c85b2800f 0x180c0278695104e 0x2f4305834d00d2 0x9a402540518232) (w 0x158430185e105c2 0xd34060804a80c3 0xb6c099892300c2 0xaac1648051068e)))))) (q (q (q (q (q (w 0x17942a680951416 0x1ec2b087cf0972 0xbf41fa805d07c2 0x4c0958a9507d6) (w 0x1e0178007006a 0x16ba009c20b04a9 0xaa4503402f8982 0x12e08984da806b)) (q (w 0x692028c39107a1 0x6a40cf405d8836 0x6cc021835f0682 0xa5c1498127080a) (w 0x191c32285790616 0xf42030c0f709da 0xcfc39040719366 0x220c20c8417080a))) (q (q (w 0x10fc33183090602 0x1402039c33d09e6 0x124a03ac443087a 0x1ca03cc141028a) (w 0xe44279807505da 0xcf421f862900f2 0x1d6075855280e7 0x112203cc93f08b5)) (q (w 0x4842bb807b800e 0x21615485d680fb 0x269a048c62d08b5 0x25625285590552) (w 0xdfc1c083431449 0x8b404d856a819f 0x1714172824f04a6 0x10ac0f681e90bc2)))) (q (q (q (w 0x8b42b54105806a 0x13f42518488820f 0x7c16987368227 0x45612380e0803f) (w 0x1e2094c2d501a1 0xa942084079867a 0xcf4202412b89e2 0x54e13f8540825b)) (q (w 0x23820aac007106d 0xa5401d80190332 0x11242bb84830246 0x19720abc43f0b96) (w 0xe120b6c5d70ca6 0x1c1894171870e 0x11220cec2b1031b 0x23820d2c3070bb2))) (q (q (w 0x61400b81b70466 0x394174809901c6 0xacc0a940e3824a 0x79c0f582ea82a7) (w 0x80a0c2c2e705ca 0x38c17241a987be 0x6b6003843e81c7 0x1bba048c0910925)) (q (w 0x6d606c83cf0e1e 0xd20e3c26b0ee5 0x5543b341e1800e 0x1d6c28f86f882ab) (w 0x1ecc07b876e83fb 0x8ce10584708407 0x1fc203aca8900e9 0x1564224425390aa))))) (q (q (q (q (w 0xf3c43689da84ff 0x276c43489cc852f 0xbcc24687808533 0x1c284429d85de) (w 0xb5c3ad826b054b 0x1f22153c7dd08c6 0xa9e03b82a71116 0xd0c05d85d50f69)) (q (w 0xdfc1f483db0d72 0x1d6c0038077054e 0x1be4169877105ae 0x125c0d742a785b6) (w 0x6be0f187ef0386 0x137426d831902f6 0x7e4415837f0702 0xb5c16982a70fae))) (q (q (w 0xa9e027817b80ee 0x7bc3a183cb0431 0xa9c34b83e10fba 0x1ed43fe83d08433) (w 0x10cc51e80cb01ce 0xb5c16d875b0df2 0x1ae2153c38105fe 0xaa42eb8a6f07ea)) (q (w 0x1d0c16b875b0566 0x2be25a80ae858f 0x54c29e83b50a15 0xb2615486610566) (w 0xb362a681bf0939 0x112441389b3054d 0x1dc402780070856 0x1d6c065840885b3)))) (q (q (q (w 0xb64031874305ae 0xb6600381bd0df2 0xc4c453813912c1 0xb6616c82e1800e) (w 0xb643d3821905c1 0x1dc15387a68433 0x98c31e417b82f6 0x1b407f89410ad2)) (q (w 0x1e140fe843300d6 0x6f437c87230f82 0x4d435c41fd8eb6 0x5f421442a784d2) (w 0xb94156828b0ad2 0x3a407986d9054e 0x1be439187c10f0a 0x1c15485d7037a))) (q (q (w 0xb661568150854f 0x1ac4a0856d0526 0x120c09180c3018e 0x1c2158579104e) (w 0x5ec3cb82a705c3 0x10ac22488271366 0x1be439187c10f0a 0xb5c3ad8007037a)) (q (w 0x7bc0f487430d2e 0x5ee3b8821903da 0xdfc1c08455035d 0x7e403b84dd09b6) (w 0x96c1df41af85ae 0x1f5c0d7804e8433 0x47c091425b82f6 0x98c13382af054f)))))))) (q (q (q (q (q (q (q (w 0xd41898827018e 0xd6003842b0812 0x233c1bf83a50479 0x1e9c3da80e70822) (w 0x209c06583bf0246 0x6f437c842b0812 0xab42b4423d800e 0xbae08d817d0526)) (q (w 0x120c21480ff0af9 0x10ac2bc894105d6 0xabc18942eb800e 0x175c29282eb03ce) (w 0x19403380070552 0x1c8c3e08785047a 0x48a11ec1bd0df2 0x102441380c701fe))) (q (q (w 0x79c15685690856 0x1f043c282e905ca 0x14940de86f90e46 0x79c15342f9800e) (w 0x102401a8827018e 0x1f043c282630856 0x1c0de86f90e46 0x1d6c003852505f2)) (q (w 0x8f4031808505ae 0x1dc402782d70eb6 0x21612d8697000e 0x8f61a981a70941) (w 0x96e13582c70fb9 0x1ffa153c4b31285 0x10e425982a70e02 0x74452142a791fe)))) (q (q (q (w 0x96c4e641d1854e 0x1f7c15480070bae 0x1c16b875b03a2 0x259a0e8c04f0fae) (w 0x1e9c07b87b50732 0x1f043c281fd05c2 0x1e5c0de86f90e46 0x1c21585c5104e)) (q (w 0x1ed20fec2fb0eb6 0x1e424880e712de 0x6dc0d881b9052a 0x10fc314842b0af2) (w 0x1ac03682ea80f3 0xba401a82af04ce 0x1c15485d705ce 0x273444887de806b))) (q (q (w 0xaa42eb82e10306 0x1be401a81e5000e 0x1e143e08723037a 0x1ed447a841284b7) (w 0x1e412d80e701ee 0x1be401a81e5000e 0x1e143e08723037a 0x1f741f486b884b7)) (q (w 0x28f429880bb0f4e 0x1ed40c381830fee 0xedc03c896703fa 0x209c15486530fa2) (w 0x1d6c01a80070856 0x1c8c0de86f90f2e 0xbf203cc7850f82 0x96c03c81fd9182))))) (q (q (q (q (w 0xb5c3ad803503ca 0x1e5c0e887d10e86 0x1e140bd87d7010a 0x6f437c87230f82) (w 0x2ec2ea40798ee2 0x9a405d8420810b 0x746134827a82f7 0x96e1f683f3143d)) (q (w 0x9ee06581790a3d 0x1420f9c1f3062d 0x176403d4051860e 0x22d44e081ac854f) (w 0x1bf2163c6f90de6 0xb863ba86dd04ae 0xf3a17cc2d70eb9 0x2ac0a443098182))) (q (q (w 0xc9e2fe83c28293 0x274a129c253084d 0xe7c27c433583ee 0x143c27a433f8a2a) (w 0xd1e17d898e8683 0xe721a8c55b1399 0x157c288435b913e 0xdae2b083c486bf)) (q (w 0xa621b6c14106ed 0xfd412d42998ab6 0xdbe25f854c84b7 0x16aa0dac3c10369) (w 0x1c173405b80b6 0xdde2ae85ac85cf 0x6a20a9c55b02a5 0x14a402d41a987c2)))) (q (q (q (w 0x1401c851e80b7 0xe0417f83d086fb 0xe1e4168146870b 0x222a1cac26b0dc9) (w 0x105418b439d80c6 0x136c43584d6875b 0x1d421dcc9ab096a 0x1dca1e2c6af0176)) (q (w 0x1d8a1e7c6a704f2 0xf7e375878d01ee 0x1bea1f6c0f70259 0x71c3a443f3872a) (w 0x1d6413587d8838f 0x102e51383fe87fb 0x1792013c3b9004d 0xd420e5c05f0396))) (q (q (w 0x10663db841784d6 0x1d343b180850d55 0x19f2210c6eb0f1a 0x1dd2228c6f703de) (w 0x115645086c70586 0x7ca22bc5171231 0xc1c1e441f383ee 0x126c4bc84a08793)) (q (w 0x1d5406086b288bf 0xf32236c3c9079a 0x144c0b744778716 0x24a427c416f88be) (w 0xbf223cc517082a 0x11e418b8963071a 0x11e60d8836c862f 0x11fe1498291007e)))))) (q (q (q (q (q (w 0x122635f82b105e9 0x6b2248c4510625 0x220c08e449390fe 0xaa421f840b0cc2) (w 0x289c363411d944e 0x3ae4f4876701d6 0x1b2a21fc4c11239 0xe6c341449b8562)) (q (w 0x112406585770e9a 0x29bc35d449d8906 0x1e743a8449f800e 0x7de0fb859a8943) (w 0x24c2248c0070921 0x2454744b18e76 0x12de13c869c8013 0x6260c481810899))) (q (q (w 0x2ba166c4bb0599 0x10d405640af85f6 0x22e41c9896285f7 0x11d44f5843f08ba) (w 0xe4e1b782fd062a 0x10fe3b6842f0ed5 0x28ea226ca930ead 0x1c215445d88de)) (q (w 0x12ee2fa837888eb 0xc9a261c07f009d 0x62c4f84327800e 0xbf2262ca7713c6) (w 0x1012263c6c3154a 0x130c46744f181ee 0x1b1c16886c48987 0x19ec0f782270796)))) (q (q (q (w 0x1092279c6db0276 0x13ce36d84f3096e 0x9243a9874b02ad 0x7ac11581410136) (w 0xdcc1ff85550906 0x140e2ad82b3044e 0x2c426d81d30355 0x2c624c8345096a)) (q (w 0x1c6a24cc0bb0fed 0x14260a08145124a 0x138c164c64f0591 0xadc24784a90b6a) (w 0x15e42b2862d094a 0x142e15980950856 0xd42164c5b50591 0x144621585e104c6))) (q (q (w 0x245c3f880f7083d 0x16d4164860d0416 0xd8c159842b0af2 0x135220fc51102a6) (w 0x12a428584e30a76 0x18b42ba82b7091e 0xed421585790aca 0x54c1b182b3012a)) (q (w 0xcb406a42b7894a 0x13541338363056e 0x17842b2857505c6 0xacc04a83b50856) (w 0x1bea06ac4a502a6 0x13c20f82b785b6 0x1f0c3c3872701aa 0x2541da84cd0202))))) (q (q (q (q (w 0x1f4c25281530566 0xadc3a240d58ee6 0x40428880d482a7 0x3fa06ac773099a) (w 0x406092812100ce 0x1e208fc637023d 0x23c072407985a6 0xaa600382a8811f)) (q (w 0x27420242b78bae 0x112418580f10906 0xb8e03f88c4813b 0x942196c365095d) (w 0x171405d84830516 0x1e43a143638856 0x254118837280f3 0xe0a1b2c5b5136a))) (q (q (w 0x1fe1a7831b00fe 0x120c1b9828b0851 0x9e4005431b800e 0x107e17b89488707) (w 0x1a8a1bec37d0241 0xb5c351442b85a6 0xf8435d800b0b1e 0xb5c2c783728893)) (q (w 0x10ac35382b3009e 0x1aec22486bd0aae 0x13fc04a442b87c2 0x120e27e85228893) (w 0x89a040c0810279 0xdb414a44af83de 0x9b6217826c852b 0x138e21a89fd1375)))) (q (q (q (w 0xbfc285ca8b00f1 0x17e02f80788a23 0x1d32289ca5f00f1 0x1e62290c68300d2) (w 0x10aa29bc69900d2 0x68451f453b8176 0x150605d86a68343 0x1e22a4c37b0e99)) (q (w 0xa1403c44fb89f6 0xad41038292850b 0x155e065801e856b 0x28822acc84900f1) (w 0x156e09b853b8a76 0x782004c00900f1 0x157e1f9855d88a2 0x1c3b788330625))) (q (q (w 0x15860dc84ac8627 0x1daa2bac0f70cb1 0x25922bec76f0bf2 0x11fa28cc9ef0a32) (w 0x16060c1820b04c6 0x1e22d5c88100f1 0x85c03c43a38746 0x86e10d8078842f)) (q (w 0x1e228bc51700f1 0x13d403c44f789ee 0x13e627c807889eb 0x10ea21ac43500f1) (w 0x1c174443b89c2 0x143e287807885d3 0x14ba28ac51500f1 0x1c298452f800e))))))) (q (q (q (q (w 0x14ae003852a8a63 0x1e2296c0070a59 0xe8403c439f873e 0xea61d480788743) (w 0x14f226ac00709a9 0x1c172453d800e 0x1026003840885cb 0x1e221cc4e10871)) (q (w 0x1c21445ad92a2 0x16be2f280788853 0x18422d9c87900f1 0xd1c03c45bf800e) (w 0x17264f78078868f 0x1e22e6c9f500f1 0x1c1e145cf9006 0x116e003845a8787))) (q (q (w 0x11c2132c00704c9 0xe3403c4471800e 0x122e003848a871b 0xd622e9c9f300f1) (w 0x13844b8435989c2 0x177e41480788bb3 0x27922f1c4e11415 0x19d403c45e589c2)) (q (w 0x17be00386368bcf 0x1e22f8c9cf00f1 0x216c03c45fb94c2 0x181e0038a628c0b) (w 0x1e2304c00711d5 0x1c024460d9376 0x140600385008093 0x1e2120c24100f1)))) (q (w 0x19c403c46118e5a 0x186640a80788c2b 0x1e230dc9bd00f1 0x27dc03c461d9522) (w 0x18ae50280788c43 0x317ca5d00f1 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1825580289944514897476308764278790),(3,129),(4,8486470661086043594866),(5,16979533880),(7,981883686357368922),(8,4243161012352003072022),(9,11437499272096353927190),(15,14362787926),(18,1058472916629209118),(19,76473450479738995181469876),(20,8892398125847945208020),(23,139104395567261),(24,16174686353),(25,131953140301878),(26,247611886577249404253492232223),(34,616567590146571189319584022696),(35,4612095886679368613917),(36,517972787932479526),(37,16175169709),(38,76473450479718652068593820),(39,174),(40,103367400792108542871592982),(41,8966135553199758000274),(44,16616688715103144019930474951534026758),(45,9298249016216269037624),(46,8965694149300729634845),(47,139104932561010),(48,2332739577330310856690096788619295),(55,921139219441970303187357696050),(56,1932092074401251350),(57,316950433232153379682829066271),(58,37782289539703984942719001),(60,1982578),(61,428),(62,2080587798),(63,8670956121173276352647),(64,7637861869858220867728),(65,596757829619414443738894295222),(66,4722776342875020189721),(67,11843327642267988451354),(68,10884029392041627942946),(69,13872496542763753201720),(71,10330428909796194435089),(72,576519582752784426),(73,1053956124741828779),(74,563013732679901244),(76,10552798648845933420563),(78,576510785048797203),(82,576504185093308433),(84,98416425255046),(86,133605830647955),(87,9187564045424532250829),(88,8892389103253648261258),(100,9298240006262598221958),(102,118477903405421912725274630),(103,1040451924674601102),(104,963870386419859479),(106,74962034730071763123576887),(107,120410953343179),(108,1540294300586926150),(109,9150404802562128052254),(112,891425031574052344718489354278),(113,3568508561318233504757197188910324189883449354),(117,8043618172539943247899),(124,188022327369750),(127,117570471193471488694116358),(128,963203791195364248658964037649),(130,2596430713752214895135509665071138),(131,2312442301262406305528384630046738),(133,1085480223762227256),(137,931042139757982528365619109949),(138,59822521210098784730594229708680224808),(142,3205006993359459361251738979369019),(143,3568293472953451955574521888551610365725843462),(144,157232243359766),(145,157232243359758),(146,157232243326990),(147,12765561280206010277919),(148,963873136809541655),(149,1103515514066919603),(150,12765628834200420999194),(163,91819019944070),(164,806238351946498182),(165,98416089710726),(166,124804368777350),(167,1085496717511073962),(168,14905419600110310195234),(169,16643981342),(170,11806898094157930905656),(171,1427393350175690777636576004053539818154704914),(175,4125806661722910743014263376384913609589063714),(179,1324087979945549830),(180,1324114368224616454),(181,1121523314097250473),(182,226515569549337),(183,9187573052624592257192),(184,15053052125886106165314),(187,8523413684433464967302),(188,1292580927314640918),(189,4722614207239510237198),(190,117570471175457090184601610),(194,960738189273935737059862134801),(196,1612345298024603689),(198,491568),(201,950361788171845811),(202,460561149675456769519721570335),(206,3959816221),(207,1342130966025822218),(208,76171477306278366437564558),(209,571983915489858026226276548746),(210,576517382991372310),(212,139103993290967),(213,837765199746654346),(214,416),(215,1085481322133446801),(218,103371201177208933120139334),(222,159),(226,11621863147636018077725),(227,1116994974383554617),(228,136905372786861),(229,139104933011629),(230,711652309847171095),(232,247725469376651278),(233,8707921662516351344815),(235,4722636729085937795097),(239,10552375365460568563734),(240,458800),(248,277328793864097631546246447120),(249,1085466478256726191),(250,139104530112700),(251,9335137998015349252265),(253,1288072926217814033),(254,132505379897520),(257,8855419042361449373723),(264,11289668611578937106450),(265,132506989830200),(266,11289920815357093109778),(267,100617462112370),(268,576510784042164238),(269,99517816004722),(270,139103993176252),(271,1094498968963309715),(272,1139545409590984885),(273,837769598330101906),(274,132506990272657),(275,8389091376),(276,14362820694),(279,183),(281,4722884429266077171738),(283,111829881547431942942285874),(284,4722632221638019751950),(286,1058470171138973835),(287,134702188298408),(288,9298276030114432434290),(289,175930249535536),(294,1139544311555612853),(297,4611951758295274070038),(299,1288061931101593614),(301,139104463184025),(303,11437526317883373985814),(304,9335147005214604058805),(306,4464634531228745654297),(310,896306371617738378730550288463),(317,3210102802481504575502),(318,614054529363309102598229131288),(319,28723617905),(320,1094495120404078731),(321,136905372786797),(322,1053962723623813234),(326,7505387856700126030729720984199195),(330,52174349017582079009859652012376014858),(331,34759827362673827502284822),(332,4612203964823887077398),(334,199027308986435),(335,65894353330339971014918343),(336,10551947485560401289245),(337,1540278906819895327),(338,8121024568),(339,5839044630),(340,413),(346,11585073224685896048666),(347,321),(354,2515266397298923014271456770277404),(355,73148646198826344638726174),(356,174245343485126069527058789792326628024354),(358,139103993348269),(364,122105197404644304371384354),(368,86447494099215538185011214),(369,127007485976711),(370,21475328056),(371,21475328048),(372,21475295280),(373,136123914096138964260731154650329780404230),(378,94906506713487256108621874),(380,136351186878518),(381,1094503917570711699),(385,12765664862997775466522),(386,1139543212648358057),(388,1540278906014588953),(389,3514715),(390,11437499272096421175334),(393,1080966175620202544),(395,9335146988170093363368),(397,265743168031678486),(400,16174686377),(401,563016481593065532),(403,343),(405,13429788193594314154028),(406,307042076882518938999410982946),(409,129207314784410),(410,132506654728361),(411,1292583126337929242),(412,14020088508102268911676),(415,1139544311086096562),(416,1139547611231699154),(419,1139542662825287794),(421,136905372819687),(422,1540294300586926102),(424,175930249535544),(426,1062978719373934731),(427,104576695600647841765384221),(428,70730241085246973819846771),(429,128657559011467),(431,175929980952593),(432,139104396075057),(433,38687876996188294187573273),(434,8295822478326691569802759018709026),(437,4169319975817327067153),(438,32040223802813787805122570),(439,139104395829436),(441,8590426168),(442,981868287690743863),(443,66528037625912),(444,1504245711217672206),(446,3189129079498663883898924197566310465832894470),(449,16979533849),(450,12618505269611363713046),(451,932353985725218954),(454,124259109585010),(457,76473524293739636361691324),(458,819742001720664094),(459,12470512451469814947858),(461,1288072926217846801),(462,127008023109647),(463,120410819158130),(464,117112149532786),(465,120410953375858),(467,8892168412026620747834),(468,120410684416114),(469,113812742463655),(470,139100234809512),(471,187),(473,139104932561077),(476,1085496717980836020),(477,104576695564619044209549341),(479,1288079525166702606),(481,420),(482,8043600154838469697559),(484,1540287703248683087),(485,8120623152),(486,188022327492630),(487,1116994972370288697),(488,1540278906820018198),(490,12550848566),(493,16711868620),(495,8043708259925788049435),(498,1121523315976560841),(499,14430077081),(502,104576031409769848825667615),(503,16711778457),(505,1116992773749678110),(507,10552523946314583957535),(510,1117024661197946937),(511,576493741612023834),(512,1072108970798216934692602765334),(513,1139543211507310793),(514,1558295504352788506),(515,8670956118424497135763),(516,2080555022),(517,47758325835439633890500650),(522,16980025523),(523,1441220608355950647),(524,96723216136084338197880887),(527,1139547061341700301),(528,539804123671144490682270351438),(529,8389001245),(530,68727597850680),(531,1288061931101593622),(532,30790016974870),(533,14429650968),(536,194621209395299),(537,1288077325875011610),(538,129208120270962),(539,15705358563),(540,15436898419),(541,15705333875),(543,8634112156672665083962),(547,1010267275345448851108805279782),(548,4612231017211802509372),(550,8634112154473641828406),(552,1080950781651591198),(554,138550948626493),(555,139104529850525),(557,424),(558,1139547061408899307),(559,1058470170803470504),(566,103371643899063401735405647),(567,1139547061408899277),(568,32438948806682),(570,432),(571,188030649032726),(572,32040223802816536584192010),(574,136905372827849),(575,6368939089060312379133258705018920),(576,7600896314770914394139),(577,134698295500903),(580,94906506713487256041439262),(581,940939013525403965817992208413),(584,1080950781651681310),(585,381),(588,10551947470167238500377),(589,927827290380279867),(590,62266394973584953698410522),(591,11807033183452638183479),(592,8043618185727237677083),(596,68723436568618),(598,277331515939561726010775109666),(599,68727060520977),(600,132506923630807),(603,702645112874147868),(605,1932087675817869326),(606,12618090908207934595091),(609,14430101639),(610,75264524664630714949877934),(611,133606435250380),(612,175930250043445),(618,1657386792527921200),(625,73451135930705171090948302),(629,1116992773615460380),(631,282270278373146871828672757766),(632,12765556771658043711519),(633,9150287690829002579996),(634,134155586912370),(635,134155586650226),(636,134154512908402),(637,124258908258418),(640,63779392733266),(641,55010736960401652639285265),(644,1630431714076123171),(645,1058472919313989746),(646,13724936103172250435636),(647,139104933027954),(648,1058472917166080071),(649,1017933926738837618),(650,139104664330354),(651,139104664068210),(652,76171477315286115515252917),(653,1139547610761756872),(655,1288077325875011598),(656,7600878292668978028559),(657,66528239034471),(658,1441222253194059793),(661,206716307144808),(662,1693419988130267192),(663,206716307144760),(664,206716307046456),(665,8855274911783164182555),(667,9150512881256066441231),(669,83566574952471),(670,1711436585663037500),(671,3209985700644520189978),(672,6862873374452841963543),(673,819734304602578998),(674,9335137995814581158032),(676,909835988594442294),(681,1288059732078313497),(682,576493741612089370),(683,963870379506655255),(684,1139547609016713330),(685,86315354021911),(686,1080950781651648542),(687,9150666024536669028382),(688,277331515939561726011110653986),(689,14351864145614343323654),(690,28455182449),(691,14499438098204019736582),(692,14315123789751604543522),(693,2312442300355490579888528234397714),(694,14942159955973048975366),(695,15089733908562725388294),(696,15089887040847405711394),(697,3449143),(698,11585118278274758623263),(699,3514655),(700,3547451),(701,576504185093275665),(702,886437612163849164542370693178),(703,193138594659002634868287946758),(704,6368961373795883989433495803322417),(706,3449113),(707,14955417426364607916704153666395979791),(708,3547417),(709,9187527987483609186358),(711,136351656902713),(714,1080963969751326737),(715,851278747542053002),(716,14499591230488700059682),(717,9335137998015349260457),(718,14794739135668052885538),(719,4722884429816101527578),(720,3186983),(721,100066228912182),(722,30225285546889652440727562),(723,1765440743427858438),(725,1062978720179241074),(726,120410818691186),(727,139104932954226),(729,139104060350578),(730,15089945614031377539106),(731,3186995),(733,188030850195478),(734,3383607),(735,47833453879327),(736,123615100291544634567647238),(737,13577348635934797389872),(738,3547447),(739,98967590625448),(740,76171477279255118197964914),(741,3416379),(742,1139534964968824946),(743,1058473471284658290),(744,129207784136843),(745,1062978720179503218),(746,576510784042164246),(748,986405980367044723),(750,1116992772810154000),(751,9003029041347177382002),(752,3547457),(753,1058466323318284403),(754,139104865845363),(755,15168348274),(756,1080944184179867760),(757,15052993570294320398402),(758,13208413748962376736809),(759,175925820301337),(760,120407060537458),(761,3481935),(762,3514703),(764,13208413754460270772294),(765,68312389450507019835555954),(766,3449175),(768,129758144356491),(770,76171182131349938308202610),(771,175925820260381),(772,69823804902845401987997718),(773,4243161012350123974670),(774,8671010163818982113394),(775,1116972981198831736),(776,1139547610090455154),(777,136904634491087),(778,9298276030114096889970),(780,71032952232058840738758770),(781,1099002568590942322),(782,1139547610761625714),(783,122407096840658888262115334),(784,1139534962686836850),(787,3383659),(788,3416427),(789,1139547610493157490),(790,3481963),(791,8338874179505261527154),(793,1085494518957547718),(797,139103993151661),(798,11437373169657520209951),(800,3416435),(801,3449203),(806,188583223697464),(808,11585118278274758623261),(811,3449209),(815,9150404814659709632569),(821,8855419025868774957083),(825,132506990272655),(832,1135039612953878729),(880,132506721837201),(895,8560329705972183711912),(896,136905372827879),(898,819735405792378934),(900,837768498281513018),(910,139104597450957),(914,1441222253462618141),(927,132506990272683),(1009,16616688715104353277841031299877453839),(1010,196819561537571),(1012,3383583),(1013,2629919),(1016,11585118260681968443421),(1018,1117005969499996217),(1019,1288079525166702614),(1020,113813010899089),(1021,3088705),(1028,3088695),(1030,8707921672962785788108),(1031,1090001416650145997),(1032,594245071879327059109264850984),(1033,3481959),(1035,1414162721943052317),(1036,13208386729564038815782),(1037,129207314825423),(1041,14698537099),(1042,1058462474557784206),(1043,3547423),(1048,139104395698349),(1049,1080949679992578107),(1050,13892116495),(1054,2312442299146564760276648040136722),(1055,1396182408629731366),(1057,9150666051479267508390),(1058,2629947),(1059,1139547611097522381),(1066,2580767),(1067,98967926169768),(1068,1134987379708313724),(1071,120410416455834),(1072,16980541613),(1076,2629943),(1081,3383639),(1082,8707921672960638042284),(1083,2547999),(1086,108207347069405839422177310),(1089,3416411),(1093,127008023109774),(1095,7626800101776549144912080545464376),(1096,139104395829424),(1097,1085494517078286505),(1098,1053962173465329862),(1101,8966099522201434030248),(1106,1035930179346415677),(1110,13208413754460270542886),(1113,8633787858466026315806),(1116,16174620839),(1117,8486340030308973068315),(1123,16174096433),(1125,86447494243346119557873678),(1126,1139544858627047580),(1129,5111783787106199810167836115632335),(1131,100067302621214),(1133,9298140900131283918875),(1137,1085496717980852429),(1138,9298275992726473170974),(1140,896376796195283413657660768326),(1143,14698496147),(1144,14697521179),(1145,120410617634975),(1147,129207314800782),(1148,1116991675178483832),(1151,1139543212648317098),(1152,1139544862251368652),(1153,1044962122311319758),(1154,139104396075189),(1156,13651108582383788974135),(1158,72846414748459278966317232),(1160,16980082805),(1162,16980476085),(1163,11585073225236054728730),(1165,133606435152087),(1168,9150666051479267893455),(1170,13355924648408021327914),(1173,3449191),(1176,1761484),(1177,851282596235452572),(1179,2040012),(1186,14698586314),(1189,129207314800775),(1193,1044962122311000233),(1194,118211594494102),(1195,8670987639219748421766),(1196,1288077324264357913),(1197,1671321),(1198,3209985700644520189966),(1199,139104395591853),(1201,124806650757288),(1202,1099011915513651410),(1203,1053962723422486732),(1204,30225396254380090508771338),(1205,175930249510941),(1206,66528238600248),(1207,14698102859),(1209,13356005721448725102666),(1210,136905372786864),(1215,391851654179446810),(1217,1139539913509396685),(1218,1139539913509298381),(1220,12765628834750780792858),(1226,1085494518957400233),(1228,136903896195275),(1229,563016481592795192),(1233,8486430102296889712670),(1236,9150404784419448447030),(1237,129207784546474),(1238,1035945575932575944),(1241,3514711),(1242,15089999657227509891106),(1244,13892698187),(1250,9335174029561348849864),(1251,247604330274300416515931127814),(1257,132506654736553),(1258,1121529913046130869),(1259,133605361377482),(1261,11437499272096421175318),(1262,1040455772629491847),(1264,981871590654828571),(1268,981870484633411611),(1269,1085494518957662409),(1270,132506990485703),(1276,127558852821063),(1278,1085496717980950733),(1279,1630361895557636173),(1280,129207784661131),(1281,127008761258150),(1286,130306826453197),(1287,9335174031211086119112),(1289,1044962122311327951),(1291,1040451924875927757),(1292,1058462474557808840),(1293,8670987639222433071242),(1294,1089991520709894349),(1296,963853886832238615),(1297,1058472920723677391),(1300,93696068076206599713513494),(1302,282280554205729115229634494482),(1305,1135039612953886923),(1306,9187564043225576104141),(1309,139104396075212),(1310,10551947485560669921311),(1312,9335169526511208923336),(1313,139104396075184),(1314,1117024664487215302),(1315,963870386016215063),(1316,133605361377434),(1318,11437373169657520111647),(1320,563016481592803384),(1321,13651113095330338922551),(1322,139104395583661),(1323,74962367019223544285446278),(1324,74962293200719308108980422),(1331,127007083511974),(1332,1040455773166624934),(1334,118211661652110),(1335,1441222253529718809),(1337,986403781008269466),(1340,127007486189734),(1342,1324114368224616471),(1343,139104597401805),(1346,1121523315976298665),(1347,810742502202261534),(1355,1085496717980590253),(1358,16980582641),(1359,1139544862318485692),(1363,2434178864865948503441732438204450),(1364,129207314800655),(1365,133605361148051),(1367,1914089222441812010),(1368,129207314800787)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1552140c28100f1 0x1c5374555800e 0x18de52480788c63 0x1e2130c26100f1) (w 0x275403c424d849a 0x14e02980788c7f 0x29232acaab00f1 0x1c06d40a5800e)) (q (w 0xffe00383fe81b7 0x15ea292c0070a49 0x1c447457b800e 0x167e003859e8cb3) (w 0x1e202dc4e100b5 0x246c03c465d92ca 0x87e10f80788cc7 0x203a2eac0070ba9))) (q (q (w 0x1384237466589c2 0x19b652b807888df 0x75a056c0ad00f1 0x275c03c41d7800e) (w 0x100600384008cdf 0x17603c800700b9 0x1e20cac0070329 0x11403c46719136)) (q (w 0xd061a08078808b 0x1c9233aca0f00f1 0x1c11c4677800e 0x8ce00382328473) (w 0x4120abc00702ad 0x1c0424105800e 0x5ee003817a810b 0x612071c00701c5)))) (q (q (q (w 0x1c0d24185800e 0x1ce0038072834b 0x1e2048c0070121 0x138450e412b8256) (w 0x96e270825a8cfb 0x1e2163c4e1058d 0x72c03c433f867e 0x1276003849c8397)) (q (w 0xdca22bc45700f1 0x1c08e4373800e 0x8660038218823b 0x1e2210c0070841) (w 0x1c2054317862e 0x5be0b780788817 0x1e21c9c39300f1 0xbec03c41f583ea))) (q (q (w 0x131e263807885f7 0xb2208fc007023d 0x138422e42c9800e 0xd8e003836288bb) (w 0xd9204ec0070139 0x138c03c4007800e 0x1e628c807886cb 0xabc14781b105cd)) (q (w 0x99c13182490ad2 0x1dba147c5790bc2 0x10bc49244e19066 0x1466134837289c7) (w 0x8820e2c1c50ca1 0x8862a6854b097e 0x194622d842f155d 0x1a2e3b680490ed5))))) (q (q (q (q (w 0x10a2349c4631031 0xf8c2c746978416 0x1ab62c7800a8d47 0xf841f1858f06e5) (w 0xebc3a486c50562 0x17664a285d88d73 0x1a0a361c2ab0319 0xe242a446cd8276)) (q (w 0x11bc2f2875906d2 0xfd44ad813b0d06 0x1ec4d980d905fe 0x152635c8751003e) (w 0x1ec4d9834d0252 0x4a635c801f0ea2 0x9d406f80590221 0xac407686770bde))) (q (q (w 0x1c0c3a981290e92 0xaa42c685d70e96 0x2dc36280d90042 0x26cc1a685490d4a) (w 0x1ae400f875100f6 0x8409986828043 0x26cc1a6854901a2 0x1ae43a8801f00f6)) (q (w 0x19944ad86a48043 0x1ae43ae85e50706 0x165417340598042 0x11b415586830e02) (w 0x3443a6854d0266 0x24dc1fa89990cca 0x175c01085d900b2 0x7c03d89b30552)))) (q (q (q (w 0x1ae400f83c70d72 0x1a0c04682e6816f 0x153409983790556 0x266433280d10e9a) (w 0x2dc02c893707ea 0xaa403d85d70bea 0x1ae401085d90676 0xa9c4fc8754811b)) (q (w 0x151c21d81a50a6a 0x266433285e30e9a 0x17640468059126e 0x8635c801f0042) (w 0x1d640ce85ef0b69 0x17ac47987010e92 0x69418086e50eaa 0x19f4073874d00fa))) (q (q (w 0x1c0c3a984110cca 0xa9c15485d70e96 0xd741e6838f0716 0x1d4449b83f50d4a) (w 0x7c03d89b3069a 0x38202cc6c50d72 0x188c3aa844d02ce 0x15a42cc89750b42)) (q (w 0x7ac0f382710eb2 0x108c4b581e503de 0x1d4c2f181330d06 0xaa42eb86c50e06) (w 0x23629483c31256 0x2343a8848b0b45 0xfd435280d1017e 0x19843628059126e)))))) (q (q (q (q (q (w 0x15e403d830b0552 0x7c010875f08ea 0x137c3ac40598d72 0x14f40f284d10946) (w 0x1b1423082c30846 0xaa4329852b0cc2 0x1d7c02c875d1352 0x163c09b80218042)) (q (w 0x1d3202cc529084a 0x25640fd80e714e6 0x1d441c581390d06 0x15dc4d9834d079a) (w 0x7c52386a500f6 0x1d741f0893707ea 0x166372802100b2 0xbfc03183810a41))) (q (q (w 0x4e437282a70812 0x291c1f0801f0042 0x1d72046c6e507c2 0x1643af808d0d5a) (w 0xd3202cc021026e 0x4bc02c408d864e 0x34420440218042 0x2de159837280b3)) (q (w 0x1d7400587490ebe 0x1cba05fc58f07aa 0xd2433740d991ae 0x3dc42f875081bf) (w 0x12bc34140ed81ce 0x17a088c7590272 0x7bc088875f0d86 0x4e434180210e92)))) (q (q (q (w 0x4dc02c41118eb2 0x4bc37281390a42 0xf84057405987c2 0x3b43af85030eae) (w 0xfc449b83eb0cea 0x4e4341811100b2 0x1d24010812f0dca 0x2be09b80be80b3)) (q (w 0x2fe1ea805980b2 0x18ca025c4c10095 0x204c22d40ed93da 0x4a615883728223) (w 0x192c312811500dd 0x98c133859d0ae2 0x94453e824e822b 0x93e1978a6682cf))) (q (q (w 0x2b62fd80ad0c6d 0x2b4289812b0c35 0xc7c33184368257 0x9d609583a307ae) (w 0x2cc069807d0dc9 0xe8c20880e704ea 0x1234267852c81a7 0x175c2ed86270cae)) (q (w 0x1d741f1858f0cee 0x114c26b875907c2 0xd0c1a483250eae 0x13f41de82fd141a) (w 0xf5c36284f9065e 0x29c2f880ab0e92 0x15406987050caa 0xe8c33784110676))))) (q (q (q (q (w 0x150a02ac12b085a 0x12cc2d740a78276 0x15344af804c81a7 0x28b43f8404d8966) (w 0x175c33b804d0ebe 0x7940f381eb0b96 0xe6c11c85910fd2 0x1d4c09d86830a42)) (q (w 0x31408c80d106e2 0x1b140748055003e 0x1d62026c749017e 0x464068804d014e) (w 0x13fc132404d80aa 0x4ae32183c2814f 0xce211cc26b05c9 0x129432842658926))) (q (q (w 0xf0c2fe838484eb 0xc0619383cc854f 0xc963fb80f7066d 0x1dd2038c07100f5) (w 0x2a9a192c7b9064a 0x9941b9818d076a 0x1fac213432f812a 0x156219bc0cb0cee)) (q (w 0x26cc10083cd0716 0x806060807b0852 0x16ea19cc45105cd 0x1ba21aec7790196) (w 0xa0c14e438585aa 0xa0e24381ad0c52 0xa0c3c3826b0425 0x6b4314829d0946)))) (q (q (q (w 0xb6c3744283890e 0x26cc07c80cb071f 0xbcc10584ed0c8a 0xb4c3b043c785e2) (w 0x180c413842707ab 0x23a07cc0cb01f2 0x164c2c2817b04d2 0x4e4343806903f6)) (q (w 0x23e09b86a90a76 0xac40f382630529 0x175c30385250cee 0x95c2c887e90b96) (w 0x1a4169876101d2 0x1042001c0030efa 0x1dec3bc80e70732 0xb0c03a80f903ae))) (q (q (w 0x4ec01487890d52 0x7e426d84dd1486 0x23c36480030d0e 0xe141878105e2) (w 0xacc1a885810485 0x9ac1b082e880eb 0xbc41798908811f 0x10d447184c681f3)) (q (w 0x1de4511877a82f7 0x5ec10583c700c2 0xa0c3c082f105e6 0xe1ea80030eee) (w 0x18617882ef09e1 0x1cca07cc12b01f1 0x4ae1c280038006 0x45c3bd80470d91))))))) (q (q (q (q (q (q (w 0x88c05180ab0b5a 0xee430a878905fa 0x57402581bf0382 0x3b42628875032e) (w 0x10d412282ef0b56 0x1e0416d812b0ec2 0x11e00186e90506 0x1e0402384b5098d)) (q (w 0x28d42f240478506 0x11a051c4b31476 0xb543b0404781f2 0xe00186e9008e) (w 0x1dea023c3a31035 0xb4c47b8761147a 0xbc4176827b00c6 0x32c2dd8603104e))) (q (q (w 0x2ae3bc82db0dd2 0x1184076c6e10d0d 0x204c1bc844b00d2 0x32c2dd85ff0be6) (w 0x1de417982ef05da 0x1ddc1c780030efe 0x1a407640ab8156 0x1dec023877706f2)) (q (w 0x17cc03d830b00c2 0x1ba417782ed08b6 0x2ac169876105b6 0x444225404788c2) (w 0x1dfc17982ed008e 0x1841c740478006 0xf5407c804680c3 0x18b447440478e66)))) (q (q (q (w 0xbb41e1845b1256 0xc3bf82f305de 0x1d82001c0470f02 0xb4c399404781f2) (w 0xd741c74047808e 0x1e1c1f087330157 0xf0c2fe892b0bf2 0x1e0c3bf82f305da)) (q (w 0xaac2a640ed8006 0x134c0c640f98472 0x3e43c3861d0556 0x1784316829d0946) (w 0xc3c1847508b6 0x1dec05680aa81f3 0x1ec18589b300c2 0x11c1698761086a))) (q (q (w 0x186122873301da 0x18b44b980f90f11 0x11c030878108b6 0xc3c182f305de) (w 0xc16b874a8007 0x5ec1b240038e66 0x23fc42b8a42808f 0x18621a899504c2)) (q (w 0x57410b82410345 0x3b621a85e68157 0x3e62858173009d 0x76c08bc9ab098d) (w 0x3e421a81770a16 0x4ae21a811681f3 0xa424282f70c09 0x85c31f824d071a))))) (q (q (q (q (w 0x4ac02b85d308be 0x142c2e7818f086a 0x10d4522415d81f2 0x96429a84f682e7) (w 0x2ac30a4177886a 0x5cc12e825900c2 0x173c285843502ee 0x10d408b815d01f2)) (q (w 0x51c1a9861880c3 0x5644218485005a 0x131a016c4350996 0xf4c14f40ab8972) (w 0x16cc40682f701f3 0x45e21a80610156 0x14da0a3c3111431 0x127a0aec12512da))) (q (q (w 0x1fa432b85d70a5a 0x9429d815d0b26 0x4dc09c858f08c2 0xb5c4a982db00b2) (w 0xaac14d8597059e 0x245427d84fd047e 0x29fc2a685af059a 0x15c0a3880d022e)) (q (w 0x10d405585b30ba6 0x186202bc12b00c2 0x13d42e483e10a6a 0x15c030843501f2) (w 0x51c40682f70157 0x179c2e98061086a 0x3b405540f9886a 0xb4400681aa8157)))) (q (q (q (w 0x73c11f86ff00a6 0x181426e85df0316 0xbdc5018331062a 0x125c02b8061086a) (w 0x3b409580f90386 0xdfc0ee804e801b 0x3e424b800d0156 0x11ec29340538256)) (q (w 0x114421411782b6 0x14c2ef8459022e 0xbf405588e30632 0x3e40e180ed001a) (w 0x10d4030812b00ae 0x1ac07a8122801b 0x14e1de854e808b 0x15e09087eb05c9))) (q (q (w 0xba2030c1ef03c1 0xbf2055c1230fd6 0x23bc08640ed8732 0x16fc00f40f98826) (w 0x32086c2ff0632 0x45e18f83d70746 0x1d643ec84170edd 0x524289412b8fb6)) (q (w 0x26ac00682810c6e 0x51e21a8117098e 0x14aa0a4c05f0fb5 0x145c32e415d88d2) (w 0x2414013407980f2 0x94443b8120804f 0xac18f850a8243 0x13841b9402b822e)))))) (q (q (q (q (q (w 0x1bdc27081d6822f 0x60c3f1825682e7 0xc4c2bb82070362 0x1f42aa83ff022e) (w 0x1bdc3df871f00f6 0xc27086d70ede 0x62e065807c82ef 0x1f408b82490aa9)) (q (w 0xb5c3ac84e10ede 0x1bdc08480e7009e 0x1044081c10301fa 0x5da08bc3a90213) (w 0x32c153418f8a66 0x1bdc1d287a50716 0x1024031803305b6 0x1bdc16b87590196))) (q (q (w 0x13c1d287a505b6 0xa62019c1030822 0x1f3a081c2690176 0x172c40b41a3885e) (w 0x1bdc36b84270b22 0x6ae1d7876f026e 0x4e434a806903a1 0x6fe3ac820b0f2a)) (q (w 0x1adc0df853302e5 0x1d6410580cb0356 0xebc3b78033045e 0xce3d286f7022e) (w 0x6f401983a50211 0x80c15981d68067 0xacc0a441098ede 0x13f429741178556)))) (q (q (q (w 0x45c32b87d90a96 0x75c3ed85930556 0x1dbc10181090932 0x8bc3ac8269075e) (w 0xcc3d981370d6e 0x482084c1bd0dee 0x45e3b782030416 0x14ec35b8269075e)) (q (w 0x4241178759026e 0x42601981bd0dee 0x1784413858901c5 0xd34305860300ca) (w 0xb4c0bb40e38006 0xcc3358097009e 0x52608481bd0dee 0xafc2eb85250ad5))) (q (q (w 0x48402b87e9045a 0xff406582a1066e 0x8bc3df871f0eb2 0xfd43d2813b0d2a) (w 0x1b5c3d9809707c6 0x6f437b81090cd6 0x1f204bc1490066 0x25c11787590a76)) (q (w 0x42401986f70cd6 0xc2b64033837a 0x426001856e812f 0x158a0b9c0030bd5) (w 0xc2b341778006 0x6fe001861e8357 0x5f20e0c0030b81 0xc07f417d8006))))) (q (q (q (q (w 0x16001800481ff 0x161a0e1c00309dd 0xc0ab41cf8006 0x74600182ea82af) (w 0x5c201ac0030069 0xc2bf41718006 0x47e001811e83af 0xdf2080c0030201)) (q (w 0xa1c11440038006 0x6be16981ae83b7 0xffa075c11901d5 0x7bc2ee41dd81d2) (w 0x17840fcc18d05ca 0x5e4219421788ea 0x105c3e941798196 0x88e3ea87570eda))) (q (q (w 0x5344118ab112ad 0x1f5211fc8ef1046 0x90639587c502ae 0x2c2088c1111031) (w 0x14ba058c4b50c02 0x1af2126c26b1452 0xfc1494259826e 0x92403e425d8522)) (q (w 0x21c17342618aaa 0x204c3218114810f 0xf0c0f0842f055e 0xf2c113818d08b6) (w 0x9ee38f87bf0f9e 0x45e13480bb022d 0x14fc140c88b0451 0xa0e101876f0416)))) (q (q (q (w 0x5f2143c03b06d9 0x5c002429380ca 0x1601c80e50132 0x8fa00bc1770ad1) (w 0x18ba04cc94b069e 0x12ec03d40e5886a 0x69c1aa423f860e 0x9bc05d8120834f)) (q (w 0x211411c41218416 0xb2c110426f922e 0x9c411a82e48443 0x6ac06642358a1a) (w 0xefc3fb806d019b 0x5fc0f841ab808a 0xf2c41f82ad055e 0xe9420342958472))) (q (q (w 0x1b7427986d68537 0xe8c50683e6853b 0xe9407e840e853f 0xa864aa82fc81fb) (w 0x1f82153c9e10b3d 0x5242f440d581aa 0xafe0d7804e8293 0x1752165ca6d07ad)) (q (w 0x1b40e042d18196 0x6c00e80488383 0xfc02080908093 0x1060b5804e807f) (w 0x1eda0b5c2b30a31 0x1428f42d3869a 0x58428842d58866 0x17f412683cc85b7)))))))) (q (q (q (q (q (q (q (w 0x48a126c6570ae6 0x9a410042e7807e 0xbae04b85a88403 0xe443b342ed82d2) (w 0xbbe27484e70416 0x276c178c2df0b01 0x17f412682d285e7 0x105c04787b885a7)) (q (w 0x4416987b70bb6 0x2a1a008c1db0196 0x202418641db920a 0x4a169c4610a62) (w 0xbcc01a40138196 0x13f428042f38196 0x1a3425787668627 0x175c03a43158f72))) (q (q (w 0x1d60d685cb0552 0x1ee43af8a3d0ee9 0x1d5c03987508663 0x1d441ab86c480e7) (w 0x9ac19b434d817e 0xcde3a886cf0f6e 0x36a1a7c2b3065d 0xd3c3ac43538566)) (q (w 0x1d4c38187490eae 0x32c026874c86ab 0x2260448166809b 0x185a1a9c3530df9) (w 0xdca1abc4310212 0x4e4342435d88aa 0x4dc29d857b06cb 0xde609d868486db)))) (q (q (q (w 0x3ac0ef839b0a76 0x15dc16b874906da 0x14ea1b6c04f00f6 0x1d7429b837d8276) (w 0x896112852086ff 0x1b421c2c08f0966 0x14ec40b8295026e 0xe1428480210416)) (q (w 0xb5c0348371099a 0x13c16b837f009e 0x175c2e586290b8a 0x175410c81ad08ea) (w 0xa561b683710552 0x1d743f082b3122d 0xe3e3a98478870b 0x102c1b982070306))) (q (q (w 0x115417a818d054e 0x2fa1ccc1ad0b96 0x9e406643a58ab6 0x83c243875f00e6) (w 0xe6415383730286 0x17541d2845505ea 0x172c10c806d00d6 0xb5c1c28119035a)) (q (w 0xa540d685cb009e 0x24ca039c36d01ee 0x12fc09c8891122a 0xf641c989310a8a) (w 0x14540fe429585ae 0x79415588910a96 0x1d241e5823905eb 0x1b40e1436d85ae))))) (q (q (q (q (w 0x14ec204807d0852 0x4dc1e782d70e92 0x1dd41dd84c90d8e 0x17840d6888306da) (w 0x1ec2bb804508ea 0x34027876d0ee6 0x163c33b407380e6 0xdb629086c50276)) (q (w 0x14ec1c2c3e30451 0xdb21d2ca3d0733 0xb5c1d283a9817e 0x1cc2ea8219009e) (w 0x1ec23a85770bc2 0x4dc1e2407386e2 0x4dc35743a582aa 0x9ac1d2831a8773))) (q (q (w 0x178402782d70ea2 0x1cc3b387b708ea 0x1a143f481fa80e7 0x26e418143a58bae) (w 0x220c031888b0452 0xc0e07b81ad0432 0xabc0bf819b03a1 0xf2c119830d018e)) (q (w 0x1fd42ea821904de 0xf7c3cc87930e9a 0x4643c7870b0ec6 0x22520cdc4750b8a) (w 0x66c010810d08de 0x436039822f08ba 0x1e643a684170f35 0x10943ba419b8ec6)))) (q (q (q (w 0x8621ddc773038e 0xef61dd839d873a 0xe4419882a30699 0x17840cd83bd0452) (w 0x11d444185771366 0x43411781ad00f6 0xabc16c410d80e6 0x5dc04b818506be)) (q (w 0x616031828082ef 0xb66017845712c5 0x32c0fa83930451 0x1fd41b9831b0556) (w 0x1d8c086822f0e9a 0x115c38441f580e6 0x12fc48a434d805e 0x12c0418963062e))) (q (q (w 0x100c14a82dd1126 0x43408c831902f6 0x8b40e1408383ea 0x1f4214806500ce) (w 0xd32033c3730812 0xdbc4ad4295866a 0x3ac02b82ab027a 0x71c0d780cb052a)) (q (w 0x8a411782dd0e92 0x7d408681190106 0xe040ec890c8107 0x18820ecc31902f6) (w 0x2774338866d0436 0x10d40fb8a97047a 0x12fc339421b83b2 0x67214ac8950702)))))) (q (q (q (q (q (w 0x12fc36284db03ca 0x3dc09e895b12fe 0x76411481af0106 0xb7410d829505fe) (w 0x4340fa8119045e 0x88401786708107 0xa5418883350106 0x46416e821b03b2)) (q (w 0xbe08681f5045e 0xacc11787f506e5 0xbc03987630f36 0x24c4085837a8107) (w 0x2aa0fac773038e 0x2434031858f03ca 0x3dc0bd888b07c6 0x20c086831903ea))) (q (q (w 0x42c44a417b845e 0x115402b410b86f6 0x21cc184405781d6 0x15c09b86a702da) (w 0x32c006810b05fe 0x4343b98749038e 0x8bc1148083005e 0x7d61d5850a8217)) (q (w 0x1e433881f313a5 0xc4417e83a1071a 0x19b44718a9703ea 0x1e621a89dd047a) (w 0x32c0b6825900ad 0xcc43af87e904d6 0x106c08e41f38fc2 0xacc3ab80bf0d8a)))) (q (q (q (w 0xbc08c81f305a2 0x1e4085822f0452 0xb74086808302f6 0x14aa017c22f0232) (w 0x79423082430ff6 0x1e627f84db09ae 0x195c12188c70a55 0x14f433486670bc2)) (q (w 0x13fc15980790946 0x1e34051801080f3 0x8bc3a8876700e6 0x5841694011805e) (w 0x1aba041ca691426 0x18f42de813702da 0x10ec0418229066e 0x9ac039878d0022))) (q (q (w 0x8bc3a8820b0f6e 0x1ee2008c02f0ece 0x9ac3b380111336 0xbc3db822f0ea2) (w 0x115c19a800e8023 0xb740ec8229066e 0x1cc3c681190096 0x44017822f0ece)) (q (w 0x3c05b87b8801f 0x1edc117875104d6 0x15a2007c02f0ece 0xab401d81ed02fa) (w 0xd410c85d5055e 0x1f64105855508e2 0x3dc3e187270eba 0xbe0f681d08023))))) (q (q (q (q (w 0x4ec29d813903bd 0x1ec03085770d0a 0x1ce3a481c70ede 0x9bc35b81371065) (w 0x1cc07b8759022e 0xba041c00f045e 0x19fc34783cb055e 0x82017c521042e)) (q (w 0x1b4017813b0a76 0x29410c85d500d6 0x1cc07b80110106 0x1aaa008c00f045e) (w 0x48424d8083826e 0x443cc874d04de 0x3c117807301ee 0xf1409d868c8023))) (q (q (w 0x1d4413589db00c2 0x1ecc23a85c5045e 0x3c00887670f6e 0x1a6409c86da8023) (w 0xa0c031821880e7 0x3c3ac876f07fa 0x1fda051c22f0022 0x191c41383bf0526)) (q (w 0x2de105856902be 0x99c29f81850155 0x21c15782ad016e 0x82c07b844503de) (w 0x5e409c80ea810f 0x222c17f82290722 0x18434280770702 0x28c3a481c7009e)))) (q (q (q (w 0x441818011045e 0x2ae03087b28147 0x222c1148139066d 0x13c055868d00ee) (w 0x1d9c3db875104d6 0x4411780a30157 0x32c1404011801e 0x28e10c85d500c6)) (q (w 0x2de29d813b0d29 0x8642ea875900d2 0x1e543b787b3045e 0x4e43464069801e) (w 0x59c06382ea8217 0x7b404e81070852 0xf2c11c833d03d2 0x1dcc3a481c70eda))) (q (q (w 0x1142e285e10ed2 0x18a42848475104e 0xdf43ab410d835a 0x32c02c836c822f) (w 0xec408485f7072e 0xcf41f68989013a 0x1b41bf802f022e 0x3dc10c85d5014a)) (q (w 0x17840228509021a 0x1ec1858475104e 0x552017c1ad0c52 0x1d4413580610216) (w 0x8bc23a85e10f6e 0x4ec344404580d2 0xbc3fa842100c2 0x1a4006822f008a))))))) (q (q (q (q (q (q (w 0xbe00884450232 0x18f2022c0110019 0x222c04e8229020e 0x1a143fc80770676) (w 0x13c2e281e903da 0x11d41e5837300c2 0x1dcc3a481c70ede 0x4400787690e0e)) (q (w 0x1d72008c22f005e 0x3140ab40698146 0x1d5c36285d50562 0x9dc3a98703017e) (w 0x27607b826b04e6 0x29605f81290d89 0xe74114809d0146 0xbc022801100d2))) (q (q (w 0xbc11780ab045e 0xec40b8400f801e 0x89c1e5875e8023 0x1160be8100805f) (w 0x1a60cf80970b61 0x1c2204ec0750f35 0x12c48283a70b36 0x2ae0fb88f88147)) (q (w 0xbc40af82ad06e5 0x7a40f685790c82 0x82c01a8475035a 0x1f0c393875d0fb2) (w 0x1d7403a87e08213 0x7b4044410b8f86 0x742086c2af055a 0x7a40f6806b00da)))) (q (q (q (w 0x18da08bc0350812 0xac28980a90ba2 0xa62015c435028e 0x32c12640a98196) (w 0xa439f814e823b 0xb741ec84b11262 0x12c48280aa8053 0x1aec09b86da8157)) (q (w 0x2ac3f0810304a6 0x1d74065820b009e 0xfda055c2290ee6 0x1a9c08e80a70b26) (w 0x29e3ba835d026e 0x29c04780a30749 0x1d8c3a481c70196 0x8bc01480ab0452))) (q (q (w 0x1b72051c00f0232 0x29e36284eb0152 0x29c074826f0041 0x288418d40a988aa) (w 0x2a409b80210b1e 0x8a405580a308ba 0x8bc08c800f0052 0x42429c810a8053)) (q (w 0xeea051c7990ee6 0x2a6117800f0352 0x85c1b9813b0b1d 0x2ae36287590562) (w 0x9ac34b83e30a75 0xa405180a90042 0x2a62228487045e 0x43c081c20d039d))))) (q (q (q (q (w 0xd7403e84090852 0x1d240e380cb0016 0x4261fd87070ec6 0x32c085c26b0635) (w 0x8a408480210243 0xa422280a30152 0xa60078487045e 0x3c014802b008d)) (q (w 0x10d44c184c68147 0xb40ac88748153 0x5d42858a031086 0xac50d80c90692) (w 0x280416b8435043e 0x10d400780a30152 0xbec072402b8052 0x11a016c5ad073e))) (q (q (w 0x1152023c435015a 0x28e34283730272 0x1d8c3b781c706d6 0x1d7408b87d88193) (w 0x1f2072c7c30e4e 0xdca084c6c501d2 0x39422a810904d6 0x42408580be8213)) (q (w 0x11c05480c901ca 0x10d40568229009a 0x11e00780290056 0x21cc52682db07a1) (w 0x1fd40cd85d70b7a 0x17241c580470e9a 0x8a4026802d0152 0xa421a802b015a)))) (q (q (q (w 0xa60078099001e 0x1d7436d820b102d 0x3b44b3402b8ee6 0xb621d89eb08de) (w 0xa42023c10d0471 0x150430440a98332 0x32650b831907ce 0x3a415882610ced)) (q (w 0xb62072c2a90bae 0x224a076c2dd1126 0x17c447c860f063a 0x208c025845705ba) (w 0x52c0a685128213 0x42e1d185f106b6 0x2b4085831f01d9 0x42e063812481db))) (q (q (w 0x152c26085170cbd 0x1c7417e410d8a9a 0xeb432f833f0a2e 0x43619a810d1062) (w 0x49620481c100f9 0xb44b383b706b1 0xb6014800f08de 0x95c09d80e50a41)) (q (w 0x4a60e3858f09d6 0x8bc03d83730aee 0xb60168455028f 0x1f438381030ec5) (w 0x43c34b84290812 0x4dc2c7853b0207 0xfec016814b8042 0x2a016c22f001e)))))) (q (q (q (q (q (w 0x15e4015814f838e 0x19ea0aac22f08ea 0x1b4408b815986fa 0xac405583890d82) (w 0x51c27081550936 0xfec0a5822f005a 0x1d7a055c22f001e 0x115401582390892)) (q (w 0x9ac2ad8102828f 0x88c0a3802101aa 0x175c2bc80ab0256 0xfec01682a908ea) (w 0xb61178029001e 0x2ae362836d04ad 0x7f417e81d5049d 0x84c41888f88207))) (q (q (w 0x12fc08689150a9a 0xa1419a810305ee 0x115409483728207 0xb74081807b0aee) (w 0xb411780290232 0x1c1c002410d801e 0xc6c204807d0856 0x4dc2c7853b07f2)) (q (w 0x15dc086810f017e 0xfec154807b0b06 0xb740818681050a 0x3c0168029045e) (w 0x53c3b940058232 0x56418d4103845e 0x39427586d700c2 0x15dc15485d70156)))) (q (q (q (w 0xb7c01a40ab80f6 0x4ec3e18727042e 0x1fd42c783fd04d6 0x153414f8228821b) (w 0xc6c15580cb0a76 0x2ac05f810d06e6 0x3c016822f0206 0x410a40ab800a)) (q (w 0x16842db816702d2 0x132416081ed0ad2 0x1dd41e58239020a 0x1c1c3b98749038e) (w 0x15cc01684450ed2 0xaa42eb812b0786 0x6055822f000a 0xb6115809b02ad))) (q (q (w 0x205c21387530e06 0x13ac0c180e901ca 0x15dc22a8373031a 0x43623a857900f6) (w 0x9ac09083990635 0x408680bf01aa 0xaa42eb812b0446 0x8bc01480050156)) (q (w 0x1600587728003 0x82c14b883512b9 0x8a42c7853b000a 0x11bc498802112b6) (w 0x13aa002c22f0002 0x39418d858f026e 0x8a408180210196 0x421d80051242))))) (q (q (q (q (w 0x256a002c029045e 0x208c07c813d0686 0x18bc32684768157 0x424114858f0a76) (w 0x3b409b85f105b2 0x6bc19a80ab015e 0x1416e8029001e 0x2be11781190002)) (q (w 0x19ba03bc077019d 0xe1c53c40cf81ae 0x17c406783f90622 0xd1c03b80ab026e) (w 0x46400282dd015e 0x4411822f0052 0x162416a4005801e 0x4dc32d85930d4e))) (q (q (w 0xb0c297811d0196 0x294427f822908aa 0x1dcc0e387750192 0x8421d83fb0e0e) (w 0x400780050052 0x21a41724077845e 0x2be2c7853b04a2 0x29c17f80e912fd)) (q (w 0xf8c1a1822906f6 0x82c22a80af12b6 0x3c002802100ee 0x1af2053c22f0002) (w 0xa642de87e102da 0x4dc2c7853b04a2 0x8403b820b014e 0x1d5a053c22f000a)))) (q (q (q (w 0x143a480bf021a 0x352057c22f0052 0xc6c064c3fd04d6 0x8a405780cb00ee) (w 0x8bc21d80a71242 0x1de01480050002 0xfe42f382e30299 0x2ac06781370be2)) (q (w 0x208c34082dd035e 0xe404f81d6814f 0x1f403384290036 0x1c1c3b781050812) (w 0xc6c06583710ed2 0x33c11480cb0192 0x1403b80a7015e 0x8bc014800f0232))) (q (q (w 0xac40ee40018002 0x3e0738412800b 0x15a203bc22f0eb9 0x29e07b80ff0f5a) (w 0x82c1e5826b008d 0x1f1c3dd87170eaa 0xf0c2b982a90bae 0x2be03a82f8808f)) (q (w 0x123a067c0ff0ad1 0x24206ac1990956 0x1bc144848f0656 0xabc2b886350c9e) (w 0x35e1e18643055a 0x39c07b84110f6d 0xe2c107820702ae 0x1c9c3e1850109d2))))))))) (q (q (q (q (q (q (q (q (w 0x123a076c3c30c86 0x442081c1990372 0x35c0c3810982fe 0x446217837303c2) (w 0x8bc01581370b1d 0x6b42bc86290222 0x133422e87d308ea 0x43e587270f86)) (q (w 0x402015c7e10ee6 0x1aec34c8229017a 0x4dc2b481391262 0x128c25c84d508ce) (w 0xabc16f86db0a9a 0x1f0c15582b1055a 0x1da05ec7730e4e 0x1f0c05e818d05e2))) (q (q (w 0x15dc15486390ee6 0x121c23a857900f6 0x18433b807280ef 0xaa42eb877300ee) (w 0x6401e809680e7 0xa2403e81230122 0x193c037820f0516 0xab4157857102a2)) (q (w 0xf0c321807b0aee 0xcec00787b6807b 0xed40ab828d024e 0x1bc11a820f09ca) (w 0x16d409d864f0d76 0x3b40f782310d32 0x1f0c0c4803d031a 0xc2c15485d70e4e)))) (q (q (q (w 0xf0c321892b00f6 0x7b401e400f885e 0x10bc007837303c2 0x6b431480730fa6) (w 0x1dcc3f0802b0fb2 0x43e187270f96 0x1b4c09b86b2801f 0x1ce259854c8057)) (q (w 0x1cc15583610319 0x25c032812280e7 0x40405c80b5023e 0x1de0a8856903e2) (w 0x78403b846b0549 0xabc09b86bd04f2 0x1dd42668455055a 0xaa42eb872b0f8a))) (q (q (w 0x11e2048c07b0aee 0x1b7417080050076 0x9e413b86bd026e 0x2441b9818d04e6) (w 0x1dd408c807b0aee 0x14ec4ed40b58f8a 0x1cc05a87cc8173 0x1ce0078001090e)) (q (w 0x120205ac41f12b5 0x7c42bd84010126 0x1d242f6853b0aa6 0x46436382bb05ae) (w 0x1ec2bb8475099a 0x1c1c3b483c31256 0xf3c0f081b70d4e 0xb1411684288127))))) (q (q (q (q (w 0xb5c3a485ed0a76 0x24ac52a8093021e 0x1dac38387690786 0xf3c0f081b7087e) (w 0x71a049c04f016a 0x3c0498373045e 0x1a92049c00100e6 0x2f600080b505ae)) (q (w 0x13a076c13b0cf5 0x2f61358279017a 0x1a7403b846b0211 0x1b5436986c10da2) (w 0x42616b80be8203 0x175c26680b90202 0x15cc03d85770552 0x13c05a81e10786))) (q (q (w 0xac415682af017a 0x24c0008073001e 0x205c1078156817b 0x1ad435886a101d2) (w 0x9cc23a8579096e 0x2d41b9827704f2 0x406084804e816b 0x24c05e8239016a)) (q (w 0x3c00082a90bae 0x83c120409380e6 0x4dc36e80e9102e 0x9cc13c82770d7a) (w 0x11d42bc809106e6 0x1cc04987750f9a 0xcb2039c00f0002 0x9dc16f85c30376)))) (q (q (q (w 0x18e41bb809184e6 0x1dbc38387690552 0x43b5800f00e6 0x7bc1bc4093890e) (w 0xdcc0c683cf016b 0x170c25389c6817b 0x9ac139827705be 0x1c1c3b482a90c72)) (q (w 0x244432c4109817a 0x1a4c2be80230212 0xaac049876d087e 0x3c3b5876f017a) (w 0x24ac154865300e6 0x1aca049c0010786 0x1adc35886a10122 0x2f6243825b04f2))) (q (q (w 0x184084c1390d21 0x1da087c7c70da6 0x1c7c3df86b708d6 0x152c27e808b0a5a) (w 0xaa432985d7021e 0xac4155807b0aee 0x22e0f082af055a 0x4dc270806101d9)) (q (w 0xac405e808b021f 0x95a045c2a90c72 0x1ec2bb8005050e 0x2f409c84b6817b) (w 0x1ac40f781e90cf2 0x9dc13c82730d6e 0x1b5c0f780ec823b 0x64107806881db)))))) (q (q (q (q (q (w 0x205c0a081b10076 0x15dc002842704ae 0x47e23a857900f6 0xdcc0c6825b0239) (w 0x1cc00784870116 0x1542045c0930002 0x1acc2e184a30906 0x8c2d3411d8d6e)) (q (w 0x49e2cc85f90243 0x1b04368842f0d26 0x24ac27088a50daa 0x4dc13b826b0786) (w 0x18e413c82df023a 0xab415882ab0552 0x484225411d855e 0x7b4349842f0b32))) (q (q (w 0x1b5436086d108c6 0x1da090c4e1114a 0x1adc09c869503d6 0x422094c71f0f7e) (w 0x484094806106ee 0x15dc15485d70172 0xf0c495857300f6 0x78415782ad0562)) (q (w 0xac408e810f023a 0x1a4c08181268173 0x1ac435086b3085e 0x1eea084c6b50d6e) (w 0x63c0ab81610d26 0x18c107804f03c6 0x205c08f8141032e 0x3b4074800504ae)))) (q (q (q (w 0x24ac03d85770232 0x9cc23a85790786 0x6340f2837304ee 0x9e413b8109026e) (w 0xdcc0c6823904e6 0x3c049808b0172 0x24ac15485d700e6 0x40d686290786)) (q (w 0x18e4048805a8117 0x1cac3e287cd0552 0x1d7a048c4870fb6 0x3c0488239045e) (w 0x22c00082a90bae 0x9dc4e3409180e6 0x8c39587c504d6 0x16c3ba82af055a))) (q (q (w 0x1f5421785f90d26 0x1f6c1e1892b0f9a 0x9dc0f489c680b7 0xdcc0c6823904e6) (w 0x1a4c2fc802300b6 0x1f6c04887d5085e 0x22c3e687c50e56 0xaa41e185d71256)) (q (w 0x3e039800f0002 0x4e434c81e700ed 0x1b6c09b86bb0bde 0x89c1a88183023e) (w 0x13343e187270ee6 0x1ec2bb82a90bae 0x784463852c8047 0xaa427f8653079e))))) (q (q (q (q (w 0x10742b0405b801e 0x634191853d04ee 0x4dc22a86c706e6 0x133429c870700b6) (w 0x8c26484ff0cc2 0x3c15485d7090e 0x12b423087e480b7 0x6e41b3802b09b2)) (q (w 0x60c08f82790946 0xd44191853d03ca 0x132402d82b3044e 0x1984495802309fe) (w 0x415483c30bae 0x8e24384cd001e 0x16e0c1827100ed 0x91407482b504f9))) (q (q (w 0x1aec09b810d0db6 0x15e4314810300b6 0xdcc0c185770bae 0xaa42178475035a) (w 0x1f4c159822700f6 0x1f0c39387cb0ee6 0x133400785390002 0x12ac2ce405b8046)) (q (w 0x84422a85b90a7a 0xf3c1358277026e 0x109438387690a72 0x190c26484e90142) (w 0xf0c28085d70cc2 0x13fc3b6843f0552 0x4011805b00f2 0x121c0574023801e)))) (q (q (q (w 0x16e3b9804f0f86 0x5cc23283290895 0x25400389ff0a0a 0x16c3e9842f04ca) (w 0xdcc409862d0306 0x1f641598565044e 0x1f0c39387cb0ee6 0x1dac291876e800f)) (q (w 0x40414e405b89fe 0xdcc1358539023e 0x1ce11380070566 0x14040ae83b11021) (w 0x1cc25287c7085e 0x9cc29e83670372 0xc8c32986610306 0x13fc154822706e6))) (q (q (w 0x8c003805b0566 0x55a003c00f0002 0x1f42aa809b040e 0x4dc1e7800a801f) (w 0x44c2a5400b8ee6 0x3aa011c2ab0a9a 0x128202dc8db0016 0x58c41f4073845e)) (q (w 0xa2c06380a700ef 0x8e418d81b7055a 0x3dc38983cb04d6 0xf0c2b982a90bae) (w 0x3dc3db87af00e6 0x1d8a02dc00100b6 0x1a9c1e4813b0156 0xe2c1d182290706))))))) (q (q (q (q (q (q (w 0x1c08c800b0822 0x1ec4d9876b0ee6 0x10da005c7750002 0x1ce02a80ad011e) (w 0x1b1403cc0cb0635 0xa8c02c408b89d6 0x8a402782d70116 0x1c208838b0746)) (q (w 0x1ec4d980e901ce 0x2e02d80e70016 0x16611f811b0349 0xf7402dc89103f9) (w 0x2ec0f282290d4e 0xb5c3a483cb0866 0x1ec2bb8775009e 0x71c1bb409180fa))) (q (q (w 0x2c048876f045e 0x246000876b0ee6 0x173452c830f1481 0x156c36d4093886e) (w 0x8bc03e875d01ca 0x7b40f481d0812b 0xa3a050c03500d6 0x11d4030806502fa)) (q (w 0x2c04a40a780fa 0x4ec34840958122 0x89416e40ab8d66 0x2be08c84b3011e) (w 0x16e1e581e500b5 0x1d443ab812d0e99 0x1734317838b00b6 0x175c00480af086e)))) (q (q (q (w 0x48c059830b0552 0x2603e807b0aee 0x8a4068813b0939 0x8bc03e81190012) (w 0x28ea004c001000e 0x5da02dc0930162 0x1c0c366809380ca 0x34421980c50ea6)) (q (w 0x2402d80af8452 0x175c2bb81230032 0x8bc154807b00fa 0x2600380010232) (w 0x2aa02dc0b70eb1 0x18e41cd805b0046 0x2ec03d85770ca6 0xaa42eb823900fa))) (q (q (w 0x1e54011879080b7 0x175c1d4823900b6 0x48c15486530c72 0x4117807b0aee) (w 0x2c04880950012 0xdc04981d68047 0x1d6401985e90186 0x641b8871f0f7e)) (q (w 0x29c05540338986 0x1eec38b87550176 0x1ec2bb812300fa 0x16e35180a4806f) (w 0x92c0eb803b08e1 0x10f402d80c3014e 0xb2c17f88ad0bf2 0x6403180b306e2))))) (q (q (q (q (w 0x48c01984630fca 0xaa42eb807b0aee 0xdc1e1892b00fa 0x1f415485d70066) (w 0x2bc03d85770246 0x175c2bb81230032 0x8bc154807b00fa 0x408c80090046)) (q (w 0x2604a80910016 0x24c35e81350d35 0x39406180bb0dba 0x642eb822f0ebe) (w 0x1ee410c82a900fa 0x25400487c50e56 0x1dba004c0910016 0x32c114807306ee))) (q (q (w 0x1dcc3b58749038e 0x10da011c0070002 0x2b433782a10692 0x8a435d83dd0746) (w 0x2cc3ae80cb0176 0x125402982a08067 0x10dc20682ab0692 0xe8c02a80ad0472)) (q (w 0x4640118033015e 0xaa42eb80070012 0x15dc09180190166 0x4117807d00f6) (w 0x37c1f340238016 0x8a435e80ad086e 0x8c3af80cb0176 0x1c000822f00fa)))) (q (q (q (w 0xdca004c0090016 0x8bc005c75d04c2 0x1dcc15987b701ee 0x5b435340238012) (w 0x5940df4033826e 0x80c0f6810502a2 0x1dac3b382c10066 0x9ac11c87690e0e)) (q (w 0x3ac25083cb082e 0xce15485d70992 0x8e429d813708a9 0x14e415485d70e92) (w 0x9dc1c740538012 0xbc1a8841707fe 0x121c03580530566 0x1f415485d70992))) (q (q (w 0x1c01180330246 0x4117807b0aee 0x2092029c0090a72 0x2ec353805b87ba) (w 0x2cc165830f0e92 0x26c01d80cc80d7 0x15541ff82790e06 0x1ac1598351082e)) (q (w 0x18c00c80530336 0x15dc019807d0246 0x8bc154807b0bae 0x2429c80010782) (w 0x70a019c023000e 0x293431e80f502ca 0x1d9c3a481c70866 0x14e00380010ed6)))))) (q (q (q (q (q (w 0x15541ff80c51079 0x9dc250875300fa 0xacc0178351082e 0x15cc264822f00a6) (w 0x1ec1e185d70aee 0x8c01982290552 0x8e0048539000e 0xbe12f810704a1)) (q (w 0x5f40e180770ad1 0x3d4078802f018e 0x2ec1f186a6805f 0xb04017807d0067) (w 0x1d240e384c90472 0x1c1c3b9876b0ece 0x175c1e185730ed2 0x8bc00480010552))) (q (q (w 0x3dc20c402f800e 0x6ac3a8406b8942 0x26c01d801903ae 0xffc09182610286) (w 0x1ac281807d0aaa 0xacc1a8858f01ba 0x1ec2bb83c1005e 0x14e415485d70446)) (q (w 0xbe11780230012 0x14e3b984c900a5 0x4340358433017d 0x88c017822900a6) (w 0xf0c2eb85770ae6 0x8c11782a900f6 0x162011c0090a72 0x14f2017c0e712de)))) (q (q (q (w 0x1b2a029c4430882 0x18dc01140598106 0x41a035c0e7000e 0x15cc160809f04be) (w 0x32c1e183730852 0x1c004806b0452 0x1dac3b987070ed2 0x8bc0e387490002)) (q (w 0x1d24019807d00d7 0x62c1144033845e 0x8bc3a4806b0066 0x98407386368067) (w 0x1ae159837300aa 0x1e6447b81a10191 0x32c28f81a500c6 0x15dc29c87cb0eba))) (q (q (w 0xdcc035822900f6 0x2411780330566 0x1ce00380230002 0x22c0398417017d) (w 0x8a415485d701d2 0x8c117803300d6 0x20f2011c0070012 0xffc03e82730136)) (q (w 0x8c00582610aaa 0xdcc0c1866100a6 0xcc15982270552 0x1e0038009045e) (w 0x26165830f00b5 0x1a9a005caa90a3d 0x25d2011c6850276 0x7540ff40318062))))) (q (q (q (q (w 0xce0e489751172 0xcc0c8824f062d 0x18ac0e48975108e 0x7b4174403388e6) (w 0x1b4085405b84ce 0x444081811480d7 0x1d43ea406d885e 0x1b413d40738f7a)) (q (w 0x2404506854680db 0x13a427684fd0716 0x98c0d880ce80ef 0xd44254859f04ce) (w 0x1efc3ed80350566 0x1ac15485d70e3e 0xd6105807b0aee 0x9540c0813f05d9))) (q (q (w 0x20e10589db01de 0x2ec11483e90d55 0x106c0e2408b8196 0x24e09b86ce8123) (w 0x50401d81b300d1 0x642cf82330186 0xee0a283568033 0x1a634582ff0595)) (q (w 0x13602686630451 0x1dac3b380510ec5 0xe1204ac32700a3 0xd0204dc53b0196) (w 0x294a04fc6110326 0x1b9c37988b311ca 0x1bbc153805c814b 0x13a02ec6bf0572)))) (q (q (q (w 0x74c02740a78ff2 0x2be542804e8157 0x13a040c081009d 0x69c027407f80fe) (w 0x23e15b808e809f 0x1bcc04783770ded 0x1b9c1a9824507e6 0x23e0de8245000e)) (q (w 0x23e047800702a5 0x2c6221843d09d1 0x10e40478985126d 0x2e61f0808e816f) (w 0x10cc04a88f100e1 0xc1c23a88270196 0x1b9a038c76b0ec6 0x2dc0388095837a))) (q (q (w 0x2de12280b9003e 0x276c2ae813b0399 0x1e623a85c500f2 0x10cc00d813f019d) (w 0x1a7a05dc51f0026 0x2ec35f80c3826e 0xbc40c682af0562 0x209c03c826904c6)) (q (w 0x2c423a85790b8a 0x99c1e186430416 0x2dc0de807980f2 0x121c12280b9003e) (w 0x143c53f8936816f 0x18205bc08f016e 0x2e634286a704d2 0x77c062c139026e)))))))) (q (q (q (q (q (q (w 0x1d9c1f0801f0196 0x9fc2bb82450132 0x2dc3ba808f0ede 0x63405a86a6818f) (w 0x2d60ca84550a32 0x1dbc37380c70ec6 0x6403e40c7816e 0x1d437e88cb11b6)) (q (w 0xf0c41386430162 0x26400cc20b08ea 0x32606380b7090e 0x1f6c3cd809b022d) (w 0x2c403a86fd0e56 0x82c06483c30c86 0x6f405b8487018e 0x2e005801e8193))) (q (q (w 0x208c14d807f10b1 0x1bf407286dd0016 0x2e23a8827048a 0x1af203fcaa90811) (w 0x21400f80b30012 0x1ee4198806300fa 0x2dc37e88cb11b6 0x2623a8827048a)) (q (w 0x13443c8801d089d 0x12bc164811703ae 0x14c11383c31256 0x3cc20482630cc2) (w 0xaa42eb835104c2 0xec223401d8566 0x1f1c3ca806b024a 0x209c13080f3003a)))) (q (q (q (w 0x91c0a183c31256 0x98c23f82090492 0x89c0c184750af2 0x198402985d706a2) (w 0x11fa00ec2b30552 0x60c131807f0492 0xacc113835100a6 0x175c05b84870016)) (q (w 0x11d42bc82a90cc2 0x45c3cd400b818e 0x7439587c50fb6 0x121c122800b009a) (w 0x32405b808f0a52 0x4ec34f400b818e 0xacc0b583390077 0x175c05b800b0dfa))) (q (q (w 0x27a2005c0c70552 0xd4413080f70772 0x175c00482b302d6 0x1ac05040098552) (w 0x1f143ed88cb0f36 0x121c004801d0e56 0x209c06480b70a52 0x2c063808f08ea)) (q (w 0xce409a869e8013 0x1bf402e82b302d6 0x175c063800b0012 0x260de80b70552) (w 0x12d41a280ab09b5 0x28f442a85748017 0x2e0058936803b 0x2a7a026c009011e))))) (q (q (q (q (w 0xc8442b82ab0a3a 0x23fc0cb8a430522 0x12cc23e851a80ff 0x2c404e408593fa) (w 0x27610583c30c86 0x28613480c10531 0x1aac073833307dd 0x1bac045816b00fa)) (q (w 0x24069804d0f36 0x32c0d2408b811e 0x18c2055c6fd0f9a 0x1bf435e826906c6) (w 0x9a05bc2a90bae 0x14643534027810a 0xc34282c30276 0x32c03584bd03f6))) (q (q (w 0x1ec4d98475104e 0x1462001c3fb0e0e 0x4bc353808588aa 0xc37380c18262) (w 0x32c04a40038eea 0xc1c013800300a2 0x1dac3b183e1003e 0x10e40268009048a)) (q (w 0xe047807b1366 0x11d42bc85c505e5 0xf0c321820b0162 0x4bc04286bc804f) (w 0x7c01386fd0262 0x1d404e872b07c2 0xc10580b100fe 0x11d41e185790c86)))) (q (q (q (w 0x10e4026808f090e 0x94a001c2450012 0xd9407540278196 0x32c21981fb005e) (w 0x6f437383e1003e 0x209c3b1876b048a 0xbe047804d08ea 0xaa028c9fd126d)) (q (w 0x21f203ac0e5034a 0x14421680751346 0x98c23f82470492 0x89c1a880530306) (w 0x22c055816b0566 0x19842eb80d3090e 0x24ac23a85790552 0xbc1f0801f0786))) (q (q (w 0x13400181bd048a 0x1bf2028c08f0012 0x1d43c6407f8662 0x21623a8827147a) (w 0x92404280c300b9 0x14c0c1826308fe 0x5ac159822706a2 0xf8400f805100fe)) (q (w 0x175c33088270af2 0x13424382a908ea 0x6f401780d3048a 0xe04780030012) (w 0x2615881390d7d 0xe5437380db0aba 0xc01482450df6 0x4fc044402f837a)))))) (w 0xc3415782ad02fe 0x11d42e2837303c2 0x82c1e186430162 0x9b))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,129208052826167),(2,32438411845661),(3,16644522015),(4,711648459811676190),(5,136905372819663),(6,129208120197234),(7,2332742053813708535521707353694234),(8,15053052125886710177871),(9,93695994163116321102151711),(11,247603725516224686323537100806),(12,623987673119901083229290455095),(14,37782289562224183713611807),(15,14362787926),(16,12214755382),(17,102258473893904),(18,1058472916629209118),(19,37782141862168605111869469),(20,1117021915707818015),(21,126450682527768),(22,145657469609199644183546207444986459537431),(23,1117024664755322935),(24,136905372786833),(25,9335174030110902845554),(26,623994319592264119845772517407),(27,69519949751646844767952922),(29,86871149625368),(30,168799994745464305431037859481015535550495),(31,58830448975883),(32,136904701427881),(34,963203790937091817228520792074),(35,72544035498873317229379643),(36,517972787932028935),(37,16980517037),(38,517970036200505399),(39,129758144454795),(41,208915598712892),(42,986406528108871734),(43,76170370253893071727222806),(44,113254932381720),(45,175929444196393),(47,139104932561010),(48,7583760401),(51,34456525933561299570180113),(52,38884584363294414833376853084512665638),(53,1288072927828500487),(54,2268364313744760512468502519635505475591025647773425262626),(55,921139219441970303187357696050),(56,569514684613691837065843892255),(57,9298212918691451330615),(58,569478715122702850900921352214),(59,916152102484763146818283126834),(60,72541378865977279803514935),(61,428),(62,2080587798),(64,932356184010326160),(65,51509917566327511716459643920892116998),(67,1416180792540951527066696941837437038626090312985523511313),(70,63228026216470),(72,4612095891077415190557),(73,119857035821084),(74,12482723870),(75,1823976541990764550),(76,15772377295),(77,102258272624663),(79,76473745587089785239273586),(80,4612203980217251192857),(81,1135009364571521040),(82,61481906586361469475084013708197158942),(83,13893189777),(84,11585037196439035723821),(86,8338914727845095194738),(87,136904701657257),(88,203417369485362),(90,76169189333467250454618143),(91,9297870665461944246327),(92,6862873421735734493239),(93,421997657215537724161153539272163365027871),(94,262473513650940996078272765981),(95,12215099446),(96,1135009371349532727),(98,837755849937469495),(103,2028387053007461865898507810070534),(104,963870386419859479),(106,13356005718149585920045),(107,4036603680928788265304912132200573380002644002),(108,12214255646),(109,1116992773749702686),(112,891425031574052344718489354278),(113,19109680905699914192738925119757533201),(114,32439284260893),(117,981886983817388059),(124,8080583733674698309770),(126,986406529451401363),(127,14351832620417824284678),(136,492749472769627473792103545274663564673058),(138,33801217365467661710479232388333880489371964375074),(139,279804674938837614119545462806),(145,157232243359758),(164,1080939785864765552),(166,124804368777350),(168,14905419600110310195234),(169,16643981342),(181,68723436609561),(183,9187537018878160076914),(190,14351814606019314769930),(198,491568),(206,3959816221),(209,8855491060922825105507),(214,416),(218,103371201177208933120139334),(222,159),(229,139104932438130),(232,16616546745664767841152857628687286278),(237,76473450479709305011683358),(240,458800),(248,277328793864097631546246447120),(252,11807033199946923647036),(253,1288072926217814033),(256,9335173960282250076185),(270,139103993176252),(275,8389091376),(279,183),(283,111829881547431942942285874),(284,175929981108279),(302,1414163272303001611),(304,2213875032562933686298),(310,896306371617738378730550288463),(314,4612203994514123972650),(317,594281945260685584498571010096),(340,413),(351,16174932113),(355,70730646661362233630933022),(358,139103993348269),(370,21475328056),(371,10552019549200142417931),(375,916141522391061676920597569591),(376,777461105199692869254003482673),(378,1139543204526792753),(384,5839142934),(386,1139543212648358057),(389,3514715),(393,134697892724818),(394,9298140900132626767962),(402,623987673119747942697870286870),(407,309521281802300121994276339746),(409,129207314784410),(412,11806997157955764715550),(421,136905372819687),(423,309521281802300121994276331554),(424,175930249535544),(425,9298276005923363708958),(426,594281947880438507037965303862),(441,491576),(442,981868287690743863),(458,819742001720664094),(461,1288072926217846801),(471,187),(473,139104932561077),(481,420),(493,16711868620),(498,1121523315976560841),(503,16711778457),(505,1116992773749678110),(514,1558295504352788506),(522,16980025523),(532,30790016974870),(533,14429650968),(537,1288077325875011610),(538,129208120270962),(539,15705358563),(541,15705333875),(543,8634112156672665083962),(554,138550948626493),(555,139100368904306),(570,432),(580,94906506713487256041439262),(584,1080950781651681310),(592,8043618185727237677083),(596,68723436568618),(625,109412029908202684592807978),(641,55010736960401652639285265),(647,139104933027954),(655,1288077325875011598),(658,175925551767569),(669,83566574952471),(682,32989308665882),(683,963870379506655255),(684,1139547609016713330),(687,9150666024536669028382),(692,14315123789751604543522),(696,15089887040847405711394),(700,3547451),(709,9187527987483609186358),(719,517946946456313882),(722,30225285546889652440727562),(726,120410818691186),(727,139104932954226),(735,47833453879327),(738,3547447),(739,98967590625448),(753,1058466323318284403),(774,8671010163818982113394),(776,1139547610090455154),(777,136904634491087),(788,3416427),(797,139103993151661),(798,11437373169657520209951),(801,3449203),(830,986405980031524979),(865,1548336),(1041,14698537099),(1043,3547423),(1071,120410416455834),(1072,16980541613),(1117,8486340030308973068315),(1126,1139544858627047580),(1129,5111783787106199810167836115632335),(1138,9298275992726473170974),(1152,1139544862251368652),(1153,1044962122311319758),(1160,16980082805),(1162,16980476085),(1173,3449191),(1179,2040012),(1201,124806650757288),(1204,30225396254380090508771338),(1209,13356005721448725102666),(1210,136905372786864),(1220,12765628834750780792858),(1229,563016481592795192),(1237,129207784546474),(1238,1035945575932575944),(1241,3514711),(1242,15089999657227509891106),(1250,9335174029561348849864),(1305,1135039612953886923),(1358,16980582641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x12e025830503b5 0x1bec025899b0df9 0x91437d83950dce 0x6f401780030052) (w 0xa40de8024805f 0xf6c012c02f0006 0x258c18f80408053 0x3e407e863b029a)) (q (w 0x12e41a4804f122a 0xa601280030052 0x240a017c2690099 0x190c177404b88f6) (w 0x2bc2e3404f8786 0x24dc25c89ab122a 0x12e449b4051859a 0x3ec167405d922a))) (q (q (w 0x178c199821d0052 0xc02e8051126e 0xd2449b4029804a 0xa601280290c76) (w 0x9202ec05d12c5 0xf84012407f926e 0x10417f81b4810b 0x7c17786451366)) (q (w 0x1fc25c854709fa 0xc028842d0052 0xb3c0978025048a 0x17403f815b043a) (w 0x214001802500a2 0xf84027801e80bb 0xa402e886109fa 0xc1228051085a)))) (q (q (q (w 0xe441924029804a 0x13e37e87b90196 0x14613483f50d4d 0x38c353405d804a) (w 0x15c09c81370d0a 0x1da438380cb00ba 0x7c04c87670052 0x254122802507c2)) (q (w 0xcec053869a80af 0x1ee437e804f010e 0x121c39587c50fb6 0xf8400f80290a52) (w 0x91400180250132 0x24c357404f80ae 0x7600e802700bb 0xe4409b80910d7d))) (q (q (w 0x28400e86ef0d3e 0x2641f0801f009e 0x15c1058245004a 0x94001834b037a) (w 0x1d8c05a86e6803b 0xbc21540278ede 0x24da017c137088a 0xbc2017c02f0bc6)) (q (w 0x6342bc86430162 0x82c23a83c3009a 0x121c013802f08aa 0xa40128003088a) (w 0xa4013402f803a 0xa42438019003a 0xa00cc1bd005e 0x6600c80250696))))) (q (q (q (q (w 0x12c0b783490c19 0x10d400683e10132 0xe00c8003004a 0x74421780d500dd) (w 0x3cc04182630c92 0x147c219863d01fe 0x11d42e288270196 0x82c05881ad0c52)) (q (w 0xdd2006c3c30c86 0x3c1b980f707d2 0x2c4294842f007a 0x14e41e186430416) (w 0x6615485d700b6 0x1f1a00ec0470f95 0x18a4495871f00da 0x190c10580b1035a))) (q (q (w 0xc4c48040258786 0x9e208885f0716 0x2cc125806300d1 0x10cc03e8123003e) (w 0xc23a8827048a 0x9c07380950053 0xf0c321843f00ee 0xf8400f40278006)) (q (w 0x1b9c0038071005f 0x4cc05c403d848a 0x1dbc013803d0262 0xf615e8968804f) (w 0x63413181e90b49 0x25cc021803d06e6 0x16c013877504ea 0x1dac21f876d0ede)))) (q (q (q (w 0x18a415485d70ed2 0xba013c003035a 0x91437a800700f2 0x22ea023c1bd0006) (w 0x1acc3e38037026e 0x10bc02686f304d2 0xde12281bd008e 0x1da025c1a30f8d)) (q (w 0xc1e18643006e 0xaa01bc0270416 0x134379826901ca 0x13e05d801e8057) (w 0x354283869f0856 0x209c12280b702d6 0x6b431484750b8a 0xf0c32184e90162))) (q (q (w 0x7a402740578416 0x634248826307d2 0x4ec22a837303f2 0x17144138245026e) (w 0x190c10580b108ea 0xaa42eb805b0786 0x18e00388e4809f 0x175c02d804f00ad)) (q (w 0x167a027c42f0552 0x141c0c18015019e 0x524159835101aa 0x1c7c3ed86f704f6) (w 0xac21784e9009e 0x6b431482a90bae 0xf0c321820b0162 0xc01b80731046)))))) (q (q (q (q (q (w 0x155a00ac1bd004e 0x1e4400e811707c2 0x514025842f0de6 0x190c10580b1048a) (w 0x124006401d8786 0x3623a88270a3e 0x12637e82b30671 0x175c02d83f500ad)) (q (w 0x12e039801d0552 0x12c37b80350f29 0x1cc00e84e900c6 0x82c00183c30c86) (w 0x6f400a8037004e 0x7611b802e802b 0x7401480c501d5 0xf0c3218245000e))) (q (q (w 0x1dbc001876d0ed6 0x9e00a80950ece 0x13f426986c30aa1 0x128c1e1864309d2) (w 0x6b4314833d091a 0x262400884048053 0x8142d28571007e 0xcf424684a70052)) (q (w 0xc2c013876309c6 0x1c1c0d6862900f6 0x1db421f876b0ed2 0x1dbc02d80150ece) (w 0x4600182a90bae 0xf434281ef0319 0xcec0218763014e 0x1dd413a897304da)))) (q (q (q (w 0x1dbc3b3805b0022 0x1da43b5843f0eda 0x6b431482a90bae 0x11c008c0150006) (w 0x1bbc09c8488804f 0xa612280070abe 0x16c0068019003d 0x14a415485d7048a)) (q (w 0x7438986ef004a 0xac01380290a52 0x15e41228539037a 0xc1e1864308ea) (w 0x36008820b002a 0xc5407281390d9d 0x18c00e86ef0f66 0x190c015842f09d2))) (q (q (w 0x5410580730786 0x44001800d048a 0x8e40a9400d837a 0x292008c2a90bae) (w 0x6c0414015800e 0x32c28f843301e6 0x404a40138026 0x6e1f08019801a)) (q (w 0x2343b3867d1389 0x5a00ec43b07ca 0x784106820503d2 0x7ec01182690c7a) (w 0xe400e876300d6 0x34065851f0866 0x1c1c23a85c5104e 0x175c3b7805b0ed2))))) (q (q (q (q (w 0x91400f80030552 0x5e00c801b012a 0x91400081bd07e5 0x1a7a000c445009a) (w 0x7c009801987ea 0x209c222824507c2 0x413484750b8a 0x342228017009a)) (q (w 0x1840514017837a 0x1b9c3b7800700a2 0x10aa00ec0170037 0x8e026826907ea) (w 0x7c009803b0091 0x13400082690046 0x342228245003a 0x209c15485d7002e))) (q (q (w 0x360de84750b8a 0xeca009c0070129 0x5e308809f0476 0x1a9a00ec00d048a) (w 0xf841fa801f0402 0x8e00682450026 0xcbc22a812f0036 0x1c1c00680130a52)) (q (w 0x1dbc01187750ed2 0x36a00dc0030eda 0x1c0de855f0012 0x16fa004c2450036) (w 0x12444b1804105fe 0x10dc0de813908ae 0xc02011c2ab0396 0x233420a85590716)))) (q (q (q (w 0x7c068805f0046 0x143c0de83e107ea 0xc1228009003a 0x1b041a7401d801a) (w 0x1b7436a86d70da2 0x6c00680e5026e 0xc00e80090a52 0x1b7c378834e8047)) (q (w 0x9637e86f70dea 0x1ad435b86a1069d 0x2dc159816b00a6 0x9415486610046) (w 0x6c00e80090a52 0x260de8003001a 0x41558911058d 0x82c00380030022))) (q (q (w 0x782000c1bd0026 0x1c1f980db05ea 0x6f400482450002 0x35c05481148003) (w 0x24ac23a8579085e 0x82c05881ad0c52 0x3613383c30c86 0x60008a9d0011)) (q (w 0x11d4413806505cd 0x5f410684288023 0x18940708165012e 0xb044da81510ad2) (w 0xaa42eb82e5057a 0x1f32009c3c31256 0x442006c72b001a 0x175c1a8804d0e56))))))) (q (q (q (q (q (w 0x2c40d686290552 0x6e1e186430416 0x1a1429280110025 0x133417284550272) (w 0x1c1c15485d70012 0x1dd4001876d0ed2 0x14400385290002 0x1c001843f0ed6)) (q (w 0x4600080c10dce 0x4e00180010029 0x15a40f880450031 0x89c12e81410362) (w 0x99c00682b30952 0x14a400d826304d2 0x15e441384cd0026 0x2c4039800908ea))) (q (q (w 0xf0c32180110416 0x360de80030002 0x4e429d80670d09 0x341728455026e) (w 0x14400082a90bae 0xd4a008c095000e 0x4e0008245000e 0x136c1b483e91359)) (q (w 0x1b7200ac3ef05ee 0x1aba00dc0b7026e 0x7a00ac613002a 0x26c056805900ea) (w 0x3940068437048a 0x174008800302d6 0x9840f280f7002a 0xacc0b5822706a2)))) (q (q (q (w 0x175c00480e50036 0x4400980010552 0x1bf40b580188007 0x4400080130006) (w 0x4c3734003837a 0x1af2006c1bd000e 0xfd413486a7044e 0x344ba81e503c2)) (q (w 0x600480010006 0xe000822f0dc9 0x2f2004c3550ebd 0xdcc0d881ed0456) (w 0xac4002818d0aaa 0x1d24243800d81d2 0x2fc36287590ea6 0x4600080d90002))) (q (q (w 0x1d240c681ed001d 0x3e00087530e06 0xfd41b480a70279 0x241f885af138a) (w 0x1c0748529001e 0x1b1415887590dca 0x443ab8749017e 0x2611781bd0002)) (q (w 0x24372800b000d 0x82005c1bd0002 0x154469400f8002 0x140c07384a10b5a) (w 0x1a0c00780170ebe 0x1d240048007057e 0x2c00084370eae 0x202008c00101b2))))) (q (q (q (w 0x2fc0198a3307ea 0x1b94003858b0062 0x2c0008009099a 0x6f40078011088a) (w 0x7b40164007845e 0x67403e855506e6 0x1b1400680e90562 0x1d4c3ac80bf0dca)) (q (w 0x8bc00087490e06 0xe6c0f84009837a 0x209c0d881830456 0x141b9818d0aaa) (w 0x1b1407482b108ea 0x1d2438187530e9a 0x2426680070002 0xc1178001017e))) (w 0x3af037a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h32 h40 h55 h59 h61 h95 h97 h110 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u108 := (R (R u112 (R (R (R Z2482 u104 104) u110 110) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2485 u104 104) u110 110) u111 111) 112) u128 128)
  have u16 := (R u80 Z777 80)
  have u44 := (R u108 Z2223 108)
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1235,Z2294,Z3722⟩,⟨Z346,Z1429,(R Z2696 u114 114),(R Z3900 u23 23)⟩,⟨Z654,Z1751,Z2968,(R Z3982 u23 23)⟩,⟨(R u18 Z972 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3424,Z4093⟩⟩,⟨⟨(R u1 Z103 1),Z1280,(R u63 Z2394 63),Z3791⟩,⟨(R u1 Z426 1),Z1479,(R (R Z2752 u119 119) u125 125),Z3920⟩,⟨(R (R Z747 u16 16) u31 31),(R Z1793 u97 97),(R Z3012 u114 114),Z4010⟩,⟨Z1053,Z2100,Z3495,Z4118⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1329 82),(R u34 (R u18 Z2560 18) 34),Z3835⟩,⟨Z522,(R u32 Z1515 32),Z2794,Z3941⟩,⟨(R u18 (R u1 Z836 1) 18),Z1875,(R Z3201 u61 61),(R Z4030 u23 23)⟩,⟨(R u82 Z1108 82),Z2170,Z3575,Z4147⟩⟩,⟨⟨(R Z298 u66 66),Z1394,Z2647,Z3873⟩,⟨(R Z586 u16 16),(R u32 (R (R Z1627 u16 16) u31 31) 32),Z2912,Z3962⟩,⟨Z917,(R u34 Z1911 34),(R u63 (R u32 Z3273 32) 63),Z4051⟩,⟨(R u95 Z1172 95),(R u112 (R u108 Z2255 108) 112),Z3619,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1247,(R Z2302 u61 61),Z3737⟩,⟨Z353,Z1452,Z2707,Z3906⟩,⟨Z663,Z1764,Z2977,Z3986⟩,⟨(R u18 Z985 18),(R u40 Z2021 40),Z3439,Z4101⟩⟩,⟨⟨(R u65 Z127 65),Z1287,(R u63 Z2401 63),Z3803⟩,⟨(R u65 Z446 65),Z1490,Z2761,Z3926⟩,⟨(R u95 (R u80 Z753 80) 95),(R u40 (R u34 Z1800 34) 40),Z3071,Z4014⟩,⟨Z1069,Z2109,Z3505,Z4122⟩⟩,⟨⟨(R u65 Z226 65),Z1344,Z2610,Z3842⟩,⟨Z530,Z1536,(R Z2804 u114 114),Z3947⟩,⟨(R u82 (R u65 Z862 65) 82),Z1886,(R (R Z3225 u125 125) u128 128),Z4034⟩,⟨(R u82 Z1115 82),(R (R Z2191 u44 44) u59 59),Z3589,Z4155⟩⟩,⟨⟨Z309,(R u32 Z1400 32),Z2655,Z3879⟩,⟨Z621,(R u32 (R (R Z1631 u16 16) u31 31) 32),(R (R Z2934 u59 59) u61 61),Z3967⟩,⟨(R Z940 u23 23),(R u98 Z1937 98),Z3321,Z4057⟩,⟨(R u32 Z1197 32),(R u108 Z2259 108),Z3639,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1256,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3763⟩,⟨(R u80 Z387 80),(R (R Z1469 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z3912⟩,⟨(R Z692 u16 16),Z1778,Z2994,Z3996⟩,⟨(R u82 Z1007 82),Z2076,Z3462,Z4108⟩⟩,⟨⟨Z173,(R u18 Z1303 18),Z2511,Z3810⟩,⟨(R Z509 u66 66),(R u32 Z1503 32),Z2779,Z3932⟩,⟨(R u112 (R u80 Z810 80) 112),(R u98 Z1828 98),(R (R Z3096 u44 44) u59 59),(R Z4018 u23 23)⟩,⟨(R u18 Z1077 18),(R u34 Z2122 34),Z3524,Z4128⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1364 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨Z554,(R u127 (R u95 Z1592 95) 127),Z2872,Z3953⟩,⟨(R u18 (R Z900 u2 2) 18),Z1893,(R (R Z3229 u110 110) u128 128),Z4040⟩,⟨(R u95 Z1157 95),(R Z2196 u59 59),Z3596,Z4159⟩⟩,⟨⟨Z330,(R u32 Z1406 32),Z2673,Z3883⟩,⟨Z631,(R u34 (R u1 Z1668 1) 34),Z2948,Z3973⟩,⟨Z961,Z1958,Z3328,Z4062⟩,⟨(R Z1205 u23 23),(R u112 (R u108 Z2266 108) 112),Z3683,(R Z1205 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1268,Z2337,Z3784⟩,⟨(R u1 Z411 1),(R u95 Z1474 95),Z2745,Z3916⟩,⟨Z724,Z1789,Z3001,Z4006⟩,⟨Z1032,Z2091,Z3488,Z4112⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1316 82),(R (R Z2538 u97 97) u114 114),Z3826⟩,⟨Z517,Z1510,Z2787,Z3937⟩,⟨(R u112 (R u80 Z818 80) 112),(R u98 Z1841 98),Z3177,(R Z4024 u23 23)⟩,⟨(R u18 Z1089 18),(R u98 Z2151 98),Z3559,Z4132⟩⟩,⟨⟨Z249,(R u95 Z1378 95),(R (R Z2642 u119 119) u123 123),Z3861⟩,⟨Z561,(R u127 (R u95 Z1598 95) 127),(R (R Z2907 u119 119) u128 128),Z3958⟩,⟨(R u82 Z906 82),(R Z1901 u97 97),(R u63 Z3266 63),Z4046⟩,⟨(R u95 Z1163 95),(R u112 (R u108 Z2250 108) 112),Z3615,Z4163⟩⟩,⟨⟨Z341,(R u32 Z1413 32),Z2681,Z3895⟩,⟨Z643,(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),Z3978⟩,⟨Z965,(R Z1984 u55 55),Z3339,Z4081⟩,⟨Z1218,(R u108 Z2273 108),Z3716,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1236,(R Z2297 u61 61),Z3724⟩,⟨Z347,(R Z1441 u96 96),(R Z2697 u114 114),Z3901⟩,⟨Z657,Z1752,Z2969,Z3983⟩,⟨(R u18 Z981 18),(R (R Z2010 u111 111) u119 119),Z3432,Z4095⟩⟩,⟨⟨(R u1 Z104 1),Z1282,(R u63 Z2396 63),Z3794⟩,⟨(R u65 Z440 65),(R u95 Z1484 95),Z2753,(R Z3922 u23 23)⟩,⟨(R (R Z748 u16 16) u31 31),(R Z1794 u97 97),(R Z3015 u114 114),Z4011⟩,⟨Z1059,Z2102,Z3496,Z4119⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1332 82),(R u34 (R u18 Z2561 18) 34),Z3837⟩,⟨Z524,(R u32 Z1516 32),Z2795,(R Z3943 u23 23)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,(R Z3202 u61 61),(R Z4031 u23 23)⟩,⟨(R u82 Z1109 82),Z2181,Z3578,Z4149⟩⟩,⟨⟨Z300,(R u32 Z1395 32),Z2652,Z3874⟩,⟨(R (R Z588 u16 16) u44 44),(R u32 (R Z1628 u31 31) 32),Z2921,(R Z3963 u23 23)⟩,⟨Z926,(R u40 (R u34 Z1916 34) 40),Z3317,Z4053⟩,⟨(R Z1178 u119 119),(R u112 (R u108 Z2256 108) 112),Z3620,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1248,Z2320,Z3739⟩,⟨Z359,Z1453,Z2710,Z3907⟩,⟨Z664,Z1765,Z2989,Z3993⟩,⟨(R u82 Z997 82),Z2064,Z3445,Z4103⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1290 18),(R u63 Z2402 63),Z3805⟩,⟨(R u65 Z449 65),Z1500,Z2762,Z3928⟩,⟨(R u80 Z755 80),(R u34 Z1802 34),(R (R Z3092 u44 44) u59 59),Z4015⟩,⟨Z1070,(R Z2112 u97 97),Z3506,Z4123⟩⟩,⟨⟨(R u65 Z227 65),Z1355,(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨Z531,Z1545,(R Z2805 u114 114),Z3949⟩,⟨(R u82 (R u65 Z864 65) 82),Z1887,(R (R (R Z3226 u110 110) u125 125) u128 128),Z4036⟩,⟨(R u82 Z1120 82),(R Z2192 u44 44),Z3591,Z4156⟩⟩,⟨⟨Z315,(R u32 Z1401 32),Z2656,Z3880⟩,⟨Z622,(R u32 (R Z1632 u16 16) 32),(R (R Z2935 u59 59) u61 61),Z3969⟩,⟨Z950,(R u98 Z1938 98),Z3324,Z4059⟩,⟨(R u32 Z1199 32),(R u112 (R u108 Z2261 108) 112),Z3641,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1259,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3765⟩,⟨(R u80 Z393 80),(R (R Z1470 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨(R u80 Z699 80),Z1779,Z2995,Z3997⟩,⟨(R u82 Z1008 82),Z2077,Z3463,Z4109⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1305 18),Z2513,Z3813⟩,⟨Z512,(R u32 Z1504 32),Z2781,Z3934⟩,⟨(R u112 (R u80 Z812 80) 112),(R u98 Z1829 98),(R Z3097 u44 44),(R Z4020 u23 23)⟩,⟨(R u18 Z1081 18),(R u34 Z2125 34),Z3525,Z4129⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1366 u31 31) u59 59),Z2623,Z3858⟩,⟨Z556,(R u127 (R u95 Z1594 95) 127),(R u40 Z2875 40),Z3955⟩,⟨(R u82 Z901 82),Z1894,(R u63 Z3235 63),Z4042⟩,⟨Z1158,(R u108 Z2198 108),Z3602,Z4160⟩⟩,⟨⟨Z333,(R u32 Z1407 32),Z2678,Z3884⟩,⟨Z632,(R u34 (R u1 Z1669 1) 34),Z2958,Z3975⟩,⟨Z962,(R u40 Z1959 40),Z3333,Z4063⟩,⟨Z1212,(R u112 (R u108 Z2267 108) 112),Z3684,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1271,Z2339,Z3786⟩,⟨(R u1 Z420 1),(R u95 Z1475 95),(R (R Z2747 u119 119) u125 125),Z3917⟩,⟨Z735,Z1790,Z3003,Z4007⟩,⟨Z1043,Z2093,Z3489,Z4113⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1319 82),(R (R Z2539 u97 97) u114 114),Z3829⟩,⟨Z518,(R u32 Z1512 32),Z2788,Z3938⟩,⟨(R u112 (R u80 Z821 80) 112),Z1852,(R Z3198 u61 61),(R Z4026 u23 23)⟩,⟨(R u18 Z1094 18),(R u98 Z2152 98),Z3560,Z4141⟩⟩,⟨⟨Z261,(R u95 Z1379 95),(R Z2643 u119 119),Z3864⟩,⟨Z563,(R u127 (R u95 Z1599 95) 127),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3959⟩,⟨(R u82 Z907 82),(R Z1903 u97 97),(R u63 (R u32 Z3268 32) 63),Z4047⟩,⟨(R u95 Z1166 95),(R u108 Z2252 108),Z3616,Z4164⟩⟩,⟨⟨Z342,Z1414,Z2682,Z3896⟩,⟨Z648,(R u98 Z1739 98),(R (R Z2964 u123 123) u125 125),Z3979⟩,⟨Z967,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3341,Z4083⟩,⟨Z1224,Z2276,Z3718,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1239,(R Z2299 u61 61),Z3733⟩,⟨Z350,(R Z1446 u96 96),(R Z2699 u114 114),Z3902⟩,⟨Z659,Z1754,Z2971,Z3984⟩,⟨(R u18 Z982 18),(R u40 Z2014 40),Z3434,Z4097⟩⟩,⟨⟨(R u65 Z118 65),Z1283,(R u63 Z2398 63),Z3800⟩,⟨(R u65 Z441 65),(R u95 Z1485 95),Z2755,Z3923⟩,⟨(R (R Z749 u16 16) u31 31),(R Z1795 u97 97),(R Z3016 u114 114),Z4012⟩,⟨Z1064,Z2103,Z3498,Z4120⟩⟩,⟨⟨(R u65 Z221 65),Z1341,Z2594,Z3840⟩,⟨Z525,Z1525,Z2799,Z3944⟩,⟨(R u18 (R u1 Z840 1) 18),Z1881,Z3221,(R Z4032 u23 23)⟩,⟨(R u82 Z1113 82),Z2183,Z3579,Z4151⟩⟩,⟨⟨Z302,Z1397,Z2653,Z3875⟩,⟨(R (R Z590 u16 16) u44 44),(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2922,Z3964⟩,⟨Z937,(R u40 (R u34 Z1917 34) 40),Z3318,Z4054⟩,⟨Z1182,(R u108 Z2257 108),Z3632,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1251,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3749⟩,⟨(R u40 Z363 40),Z1464,(R (R Z2721 u55 55) u61 61),Z3908⟩,⟨Z665,Z1768,Z2991,Z3994⟩,⟨(R u82 Z999 82),Z2065,Z3451,Z4104⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1293 18),Z2488,Z3806⟩,⟨(R u65 Z450 65),(R u32 Z1501 32),Z2776,Z3929⟩,⟨(R u95 (R u80 Z758 80) 95),(R u40 (R u34 Z1811 34) 40),(R Z3093 u59 59),Z4016⟩,⟨Z1071,(R Z2114 u97 97),Z3517,Z4125⟩⟩,⟨⟨(R u65 Z231 65),(R Z1362 u31 31),(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨Z536,Z1546,Z2859,Z3950⟩,⟨(R u82 (R u65 Z866 65) 82),Z1888,(R (R (R Z3227 u110 110) u125 125) u128 128),Z4038⟩,⟨(R u82 Z1121 82),(R (R Z2193 u44 44) u59 59),Z3594,Z4157⟩⟩,⟨⟨Z318,Z1403,Z2664,Z3881⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),(R (R Z2938 u59 59) u61 61),Z3970⟩,⟨Z952,(R u98 Z1950 98),Z3325,Z4060⟩,⟨(R u32 Z1200 32),(R u112 (R u108 Z2262 108) 112),Z3644,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨Z88,Z1260,(R (R Z2328 u111 111) u125 125),Z3773⟩,⟨(R Z402 u104 104),(R (R Z1471 u31 31) u61 61),Z2732,Z3914⟩,⟨(R u80 Z700 80),Z1780,Z2997,Z3998⟩,⟨(R u82 Z1009 82),Z2080,Z3465,Z4110⟩⟩,⟨⟨(R Z193 u66 66),(R u18 Z1306 18),Z2525,Z3817⟩,⟨Z513,Z1506,Z2782,Z3935⟩,⟨(R u80 Z814 80),(R u108 (R u98 Z1839 98) 108),(R u108 Z3111 108),(R Z4022 u23 23)⟩,⟨(R u18 Z1083 18),(R u34 Z2134 34),Z3546,Z4130⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1367 u31 31) u59 59),Z2630,Z3859⟩,⟨Z557,(R u127 (R u95 Z1595 95) 127),(R Z2881 u55 55),Z3956⟩,⟨(R u82 Z902 82),Z1898,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4044⟩,⟨(R u95 Z1160 95),(R u108 Z2200 108),Z3613,Z4161⟩⟩,⟨⟨Z335,(R u32 Z1411 32),Z2679,Z3885⟩,⟨Z633,(R u34 (R Z1729 u2 2) 34),(R (R Z2959 u123 123) u125 125),Z3976⟩,⟨Z963,Z1969,Z3335,Z4064⟩,⟨Z1214,(R u112 (R u108 Z2268 108) 112),Z3686,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1274,Z2349,Z3787⟩,⟨(R u1 Z421 1),(R u95 Z1476 95),(R (R Z2748 u119 119) u125 125),Z3918⟩,⟨Z737,Z1791,Z3004,Z4008⟩,⟨(R Z1044 u23 23),Z2094,Z3491,Z4114⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1322 82),(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨Z519,(R u32 Z1513 32),Z2789,Z3939⟩,⟨(R (R u80 Z824 80) u96 96),Z1866,(R Z3199 u61 61),(R Z4028 u23 23)⟩,⟨(R u82 Z1103 82),(R u108 (R u98 Z2157 98) 108),Z3572,Z4143⟩⟩,⟨⟨(R Z294 u66 66),(R u95 Z1384 95),(R (R Z2645 u119 119) u123 123),Z3866⟩,⟨Z565,(R (R u95 Z1600 95) u96 96),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3960⟩,⟨(R u82 Z910 82),Z1905,(R u63 Z3269 63),Z4048⟩,⟨Z1167,(R u108 Z2253 108),Z3617,Z4165⟩⟩,⟨⟨Z344,Z1418,Z2690,Z3897⟩,⟨Z651,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2965,Z3980⟩,⟨Z970,(R (R Z2006 u104 104) u111 111),Z3384,Z4087⟩,⟨Z1227,Z2281,Z3719,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1242,(R Z2300 u61 61),Z3735⟩,⟨Z351,Z1447,Z2700,Z3904⟩,⟨Z660,Z1763,Z2972,Z3985⟩,⟨(R u18 Z983 18),(R u40 Z2017 40),Z3437,Z4099⟩⟩,⟨⟨(R u65 Z126 65),Z1286,(R u63 Z2399 63),Z3801⟩,⟨(R u65 Z443 65),(R u95 Z1487 95),Z2757,Z3924⟩,⟨(R u80 Z752 80),(R Z1796 u97 97),(R Z3017 u114 114),Z4013⟩,⟨Z1065,Z2106,Z3500,Z4121⟩⟩,⟨⟨(R u65 Z225 65),Z1343,Z2598,Z3841⟩,⟨Z529,Z1533,(R Z2802 u114 114),Z3945⟩,⟨(R u82 (R u65 Z859 65) 82),Z1882,(R (R (R Z3224 u110 110) u125 125) u128 128),(R Z4033 u23 23)⟩,⟨(R u82 Z1114 82),Z2185,Z3582,Z4154⟩⟩,⟨⟨Z305,(R u32 Z1399 32),Z2654,Z3876⟩,⟨Z618,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R (R Z2933 u59 59) u61 61),Z3965⟩,⟨(R Z938 u23 23),(R u34 Z1922 34),Z3319,Z4055⟩,⟨(R u32 Z1196 32),(R u108 Z2258 108),Z3633,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1254,(R (R Z2324 u110 110) u111 111),Z3756⟩,⟨(R u40 Z372 40),(R Z1468 u31 31),(R (R Z2722 u55 55) u61 61),Z3910⟩,⟨Z671,Z1777,Z2992,Z3995⟩,⟨(R u82 Z1000 82),Z2067,Z3460,Z4106⟩⟩,⟨⟨Z139,(R u18 Z1297 18),Z2499,Z3809⟩,⟨(R u65 Z452 65),(R u32 Z1502 32),Z2778,Z3930⟩,⟨(R u112 (R u80 Z807 80) 112),(R u108 (R u98 Z1827 98) 108),(R (R Z3094 u44 44) u59 59),(R Z4017 u23 23)⟩,⟨Z1074,(R Z2115 u97 97),Z3521,Z4127⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1363 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨Z551,(R Z1547 u96 96),(R u40 Z2871 40),Z3951⟩,⟨(R u18 Z890 18),Z1892,(R (R Z3228 u110 110) u125 125),Z4039⟩,⟨Z1156,(R (R Z2195 u44 44) u59 59),Z3595,Z4158⟩⟩,⟨⟨(R Z323 u23 23),Z1404,Z2665,Z3882⟩,⟨Z630,(R u34 (R u1 Z1666 1) 34),Z2947,Z3971⟩,⟨Z953,(R (R Z1955 u104 104) u110 110),Z3327,Z4061⟩,⟨(R u32 Z1202 32),(R u108 Z2265 108),Z3670,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1265,Z2335,Z3774⟩,⟨Z406,(R (R Z1473 u31 31) u61 61),Z2736,Z3915⟩,⟨(R Z722 u110 110),Z1782,Z2998,Z4005⟩,⟨Z1023,Z2088,Z3467,Z4111⟩⟩,⟨⟨Z194,(R u18 Z1308 18),(R (R Z2537 u97 97) u114 114),Z3823⟩,⟨Z516,Z1507,Z2783,Z3936⟩,⟨(R u112 (R u80 Z816 80) 112),(R u108 (R u98 Z1840 98) 108),(R (R Z3119 u123 123) u128 128),(R Z4023 u23 23)⟩,⟨(R u18 Z1087 18),(R u108 (R u98 Z2145 98) 108),Z3553,Z4131⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1368 95),(R (R Z2641 u119 119) u123 123),Z3860⟩,⟨Z558,(R u127 (R u95 Z1597 95) 127),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3957⟩,⟨(R u82 Z903 82),(R Z1900 u97 97),(R u63 Z3265 63),Z4045⟩,⟨Z1161,(R (R Z2222 u111 111) u123 123),Z3614,Z4162⟩⟩,⟨⟨Z336,(R u32 Z1412 32),Z2680,Z3886⟩,⟨Z634,(R u98 Z1735 98),(R (R Z2960 u123 123) u125 125),Z3977⟩,⟨Z964,Z1971,Z3337,Z4079⟩,⟨Z1215,(R u108 Z2269 108),Z3706,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1277,(R Z2351 u48 48),Z3789⟩,⟨(R u1 Z423 1),Z1478,(R (R Z2750 u119 119) u125 125),Z3919⟩,⟨(R (R Z745 u16 16) u31 31),Z1792,Z3010,Z4009⟩,⟨(R Z1046 u23 23),Z2096,Z3493,Z4116⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1323 82),(R u34 (R u18 Z2557 18) 34),Z3833⟩,⟨Z521,(R u32 Z1514 32),Z2793,Z3940⟩,⟨(R u18 (R u1 Z833 1) 18),Z1872,(R Z3200 u61 61),(R Z4029 u23 23)⟩,⟨(R u82 Z1107 82),(R u98 Z2163 98),Z3574,Z4145⟩⟩,⟨⟨(R Z296 u66 66),(R Z1391 u123 123),(R (R Z2646 u119 119) u123 123),Z3868⟩,⟨Z568,(R u32 Z1617 32),(R (R Z2911 u104 104) u128 128),Z3961⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1910 34),(R u63 (R u32 Z3271 32) 63),Z4049⟩,⟨(R u95 Z1169 95),(R u112 (R u108 Z2254 108) 112),Z3618,Z4166⟩⟩,⟨⟨Z345,Z1424,Z2691,Z3898⟩,⟨Z653,Z1746,Z2966,(R Z3981 u23 23)⟩,⟨(R u18 Z971 18),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3385,Z4091⟩,⟨(R Z1229 u96 96),Z2283,Z3721,(R Z1229 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
