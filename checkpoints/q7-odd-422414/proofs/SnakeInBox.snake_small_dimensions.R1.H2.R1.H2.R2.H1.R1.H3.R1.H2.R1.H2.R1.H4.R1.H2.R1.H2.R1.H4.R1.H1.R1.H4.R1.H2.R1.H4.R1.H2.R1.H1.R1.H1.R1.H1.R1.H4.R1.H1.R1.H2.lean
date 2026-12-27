import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 138552290541646) (lf 141838208024582) (lf 141838208024582)) (lf 132503030849709) (lf 133605361344659) (lf 136905641238745)) (node (lf 11745222795) (lf 35737953558581) (lf 53332555816989) (lf 3473719)) (node (lf 10537361549) (lf 14228750536) (lf 15638257831) (lf 3244397)) (node (lf 96218878664843) (lf 14832771277) (lf 62129722499121) (lf 1982578))) (node (node (node (lf 13355786375) (lf 133056342933606) (lf 13355786375) (lf 13355786375)) (lf 8855234388183685070992) (lf 16443482325) (lf 210015311609918)) (node (lf 7674638247921714299016) (lf 1414164371814629418) (lf 123709890928797) (lf 3342661)) (node (lf 1482921) (lf 126457260597382) (lf 136905372803303) (lf 3277173)) (node (lf 7315267629) (lf 114363102478478) (lf 64329148555347) (lf 100067235512366))) (node (node (lf 5033287691) (lf 102816485367955) (lf 6510288969) (lf 3326211)) (node (lf 14161436819) (lf 16980074669) (lf 53332555800657) (lf 3359067)) (node (lf 100617059360903) (lf 14564270217) (lf 1630361895557480490) (lf 3383707)) (node (lf 25841409253391) (lf 53331750363153) (lf 68727597867093) (lf 123157516910646))) (node (node (lf 25839664226315) (lf 31339772796967) (lf 12765570287955624935450) (lf 3260709)) (node (lf 10537361555) (lf 4228341807) (lf 63229100089443) (lf 3342691)) (node (lf 12416589993) (lf 120410416439435) (lf 13429734148749316948012) (lf 128652524994576)) (node (lf 35737416622125) (lf 123709085524113) (lf 1990839) (lf 113262583201856)))) (node (node (node (node (lf 9799024774) (lf 131956025983066) (lf 9799024774) (lf 9799024774)) (lf 106114751783057) (lf 6241820755) (lf 14020102025498824900700)) (node (lf 13892706439) (lf 66524279136297) (lf 68725987057749) (lf 3473723)) (node (lf 1261718) (lf 6912811079) (lf 1044962122311188646) (lf 3375473)) (node (lf 102816082649227) (lf 15906480269) (lf 13577380161132188794928) (lf 100066027552796))) (node (node (node (lf 11208417415) (lf 133056611369066) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 5973368855) (lf 8658067521)) (node (lf 1204243) (lf 12550824107) (lf 139103053717661) (lf 3359055)) (node (lf 30239724216359) (lf 7047028807) (lf 136905372803241) (lf 3375481)) (node (lf 15906218155) (lf 53331750412365) (lf 1666395641519816786) (lf 119858445107246))) (node (node (lf 10403029131) (lf 837769598330101906) (lf 66526963769417) (lf 3482023)) (node (lf 3691175955) (lf 12953428125) (lf 53332287299617) (lf 3490139)) (node (lf 1035923583082487942) (lf 50033081294923) (lf 129758144512202) (lf 3506559)) (node (lf 11142112669538808283150) (lf 132505178595533) (lf 13724936103172250435636) (lf 136351656640566))) (node (node (lf 43433863553039) (lf 11437260579666835947558) (lf 121510733373595) (lf 3244331)) (node (lf 120407060603027) (lf 11806492703664705568816) (lf 133606435250403) (lf 3457383)) (node (lf 15637881001) (lf 1053955576194228362) (lf 132507057873101) (lf 138548129792016)) (node (lf 62125695688745) (lf 8265082710607389065360) (lf 66528306077785) (lf 128655746220096)))) (node (node (node (node (lf 4764852231) (lf 126458870415456) (lf 4764852231) (lf 4764852231)) (lf 132504104607917) (lf 5973385237) (lf 139104664527069)) (node (lf 44531361898509) (lf 106115288719529) (lf 123709890978005) (lf 3375425)) (node (lf 35736342732817) (lf 6912794631) (lf 62129454243881) (lf 3482023)) (node (lf 837765199746654346) (lf 12322848423588720623630) (lf 132507057660081) (lf 119857237147676))) (node (node (node (lf 92918464454791) (lf 136355548954736) (lf 92918464454791) (lf 92918464454791)) (lf 63225475784723) (lf 5570617367) (lf 8657969249)) (node (lf 3422773267) (lf 102816283967642) (lf 9298167940976408625308) (lf 3490127)) (node (lf 56628540203047) (lf 14027399367) (lf 1117020816129196200) (lf 3219847)) (node (lf 1417357) (lf 62127843434569) (lf 16443662547) (lf 131953073193006))) (node (node (lf 13624270987) (lf 7852171315) (lf 1117015867454554312) (lf 3522823)) (node (lf 12282159239) (lf 16979959965) (lf 106390194929471083827036192) (lf 3408225)) (node (lf 7046766631) (lf 58829174300683) (lf 129207784521898) (lf 95667175669776)) (node (lf 96218744414351) (lf 114912858284177) (lf 139104933028021) (lf 119859250413626))) (node (node (lf 96216999387275) (lf 12416639155) (lf 120960977617050) (lf 3457327)) (node (lf 12550627467) (lf 12953526449) (lf 1892455) (lf 3342697)) (node (lf 58827026571307) (lf 7315497035) (lf 139104396091565) (lf 1523770)) (node (lf 35737416605713) (lf 7718215763) (lf 13872528070710125199416) (lf 138551351017536)))) (node (node (node (node (lf 79187223900077411688054791) (lf 136354475212896) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 132503030800529) (lf 16443416787) (lf 139104597410012)) (node (lf 44533509529617) (lf 1116994424628740264) (lf 139103053766869) (lf 3547567)) (node (lf 1297071879269613584) (lf 127007083520135) (lf 66528037642281) (lf 3391859)) (node (lf 1417261) (lf 114912858300559) (lf 132506990543024) (lf 131951865233436))) (node (node (node (lf 109962438246537) (lf 138555109113976) (lf 109962438246537) (lf 109962438246537)) (lf 63225878437907) (lf 1540282755110715414) (lf 3187075)) (node (lf 12013723795) (lf 16980123835) (lf 778331) (lf 3424599)) (node (lf 96218610196615) (lf 14564335817) (lf 58830516477995) (lf 3441021)) (node (lf 26941189349415) (lf 62128917192781) (lf 68727597867123) (lf 102266795671606))) (node (node (lf 112710479126669) (lf 1515701) (lf 51133398278171) (lf 3277089)) (node (lf 50031738724379) (lf 4362592315) (lf 15101296856) (lf 3514795)) (node (lf 11879653543) (lf 120410416455883) (lf 62129722712109) (lf 113259361976336)) (node (lf 96768768688270) (lf 132506252353741) (lf 2040051) (lf 131953878499386))) (node (node (lf 113809185431687) (lf 12282388631) (lf 1810525) (lf 3277107)) (node (lf 120409073868939) (lf 178126521466952) (lf 1612345848116297766) (lf 3457387)) (node (lf 58827026554891) (lf 7315628109) (lf 1135039063399170220) (lf 1835104)) (node (lf 62126769446929) (lf 7718199315) (lf 16712114393) (lf 128656685744206))))) (node (node (node (node (node (lf 1138823) (lf 123159932829786) (lf 1138823) (lf 1138823)) (lf 106114751783081) (lf 133055135768722) (lf 1121530463204868280)) (node (lf 13892706443) (lf 66524279136309) (lf 68725718605909) (lf 3522871)) (node (lf 14832345243) (lf 1630279) (lf 15504007367) (lf 3309933)) (node (lf 129204361732267) (lf 15906513101) (lf 62129454063665) (lf 2031736))) (node (node (node (lf 10134610055) (lf 136354877866086) (lf 10134610055) (lf 10134610055)) (lf 8855301943827497320592) (lf 9003002018649834406036) (lf 8658067577)) (node (lf 936845489248256140) (lf 1414164371814629402) (lf 139103322218701) (lf 3162439)) (node (lf 1482925) (lf 1646665) (lf 132506789404873) (lf 3309941)) (node (lf 11068532859376786292748) (lf 114363102445710) (lf 64329148555315) (lf 102266258800686))) (node (node (lf 2885902347) (lf 102816619585683) (lf 8120967257) (lf 3350935)) (node (lf 98966516703378) (lf 16980074653) (lf 53332555800609) (lf 3391835)) (node (lf 127005875364007) (lf 15638012041) (lf 130307900334283) (lf 3408255)) (node (lf 11142112670088899674150) (lf 62127843385361) (lf 68727597867061) (lf 126456051843126))) (node (node (lf 43431850270731) (lf 31339772796951) (lf 12765570287405265141786) (lf 3309861)) (node (lf 10537361547) (lf 4228309039) (lf 194620672491619) (lf 3359079)) (node (lf 11879653513) (lf 129206509461643) (lf 13429788191944845393964) (lf 131951059927056)) (node (lf 26941189365777) (lf 132505178546321) (lf 1892535) (lf 119859653066816)))) (node (node (node (node (lf 1105927) (lf 133055537627226) (lf 1105927) (lf 1105927)) (lf 132504104607919) (lf 7852433491) (lf 1711438235534524524)) (node (lf 113811198697607) (lf 66524816023605) (lf 68725987057741) (lf 3506491)) (node (lf 1261710) (lf 6912860231) (lf 1908841) (lf 3408241)) (node (lf 129205167055019) (lf 1695823) (lf 13577380161131920359472) (lf 102265050841116))) (node (node (node (lf 13355901063) (lf 136355146301546) (lf 13355901063) (lf 13355901063)) (lf 32439284441139) (lf 6376071191) (lf 8658034801)) (node (lf 1812127763) (lf 12550824091) (lf 139103053652125) (lf 3408207)) (node (lf 56628003282983) (lf 5973352521) (lf 132506789159081) (lf 3424633)) (node (lf 1450157) (lf 62127843434573) (lf 1666395641519816754) (lf 123156980039726))) (node (node (lf 13624254603) (lf 1089971177462849682) (lf 12691900407449987481672) (lf 3514795)) (node (lf 3691175943) (lf 16980123821) (lf 106390194929471084095537232) (lf 3539291)) (node (lf 1035927981128999046) (lf 58829174317131) (lf 129758144512170) (lf 3539327)) (node (lf 97318524510375) (lf 114912858316945) (lf 139104933028083) (lf 138550679928886))) (node (node (lf 43433863536651) (lf 11437260579666835947542) (lf 120410684874907) (lf 3457325)) (node (lf 120409073885339) (lf 11806492703664705568800) (lf 15705358563) (lf 3211625)) (node (lf 15637749897) (lf 1053962173263995018) (lf 132507057873069) (lf 1277980)) (node (lf 35737416622097) (lf 8855378520966094717072) (lf 66528306077753) (lf 131954281152576)))) (node (node (node (node (lf 2617434119) (lf 128657893703776) (lf 2617434119) (lf 2617434119)) (lf 132503030833297) (lf 7852499029) (lf 16980549869)) (node (lf 26940249612303) (lf 136902151184567) (lf 123709890977997) (lf 3440961)) (node (lf 53328528777233) (lf 12027736546106405347334) (lf 66527500755017) (lf 3506545)) (node (lf 1053944579064430763) (lf 12322848423588720590862) (lf 132506789224625) (lf 123155772080156))) (node (node (node (lf 110512261177481) (lf 138554572243056) (lf 110512261177481) (lf 110512261177481)) (lf 32439284424723) (lf 1540282755513466950) (lf 8657969217)) (node (lf 5570256915) (lf 12953542837) (lf 6510338139) (lf 3162451)) (node (lf 56628003266567) (lf 14564270279) (lf 1117024664621220008) (lf 3375485)) (node (lf 1941677) (lf 62128917192783) (lf 134706483716307) (lf 133052584837166))) (node (node (lf 11476885643) (lf 3825639445) (lf 136354006204616) (lf 3162391)) (node (lf 100065692762246) (lf 864793395117523100) (lf 106390194929469984315408416) (lf 3440993)) (node (lf 3825606697) (lf 12175256455500821782538) (lf 1941613) (lf 100065222246416)) (node (lf 792729753094504590) (lf 132506252353743) (lf 1117027414004367540) (lf 123157785346106))) (node (node (lf 113809185431691) (lf 12416639143) (lf 120960977551514) (lf 3506479)) (node (lf 14698111115) (lf 12953518256) (lf 57731273482311) (lf 3359083)) (node (lf 58827831877675) (lf 6241787981) (lf 132507057627309) (lf 1572928)) (node (lf 62126769446957) (lf 63227623530515) (lf 13872528070710125068344) (lf 119860592590926)))) (node (node (node (node (lf 9597689991) (lf 138553498501216) (lf 9597689991) (lf 9597689991)) (lf 132504104607889) (lf 14832836821) (lf 1056863)) (node (lf 114908697059469) (lf 1116998273120764072) (lf 139103053766861) (lf 3178821)) (node (lf 434221) (lf 127007486173319) (lf 13282160193960348811304) (lf 3424627)) (node (lf 3288703019) (lf 113813078204559) (lf 132506722107568) (lf 133051376877596))) (node (node (lf 1138699) (lf 11289668611578937106450) (lf 1777753) (lf 3260675)) (node (lf 14161207443) (lf 12550840477) (lf 6376087631) (lf 3473751)) (node (lf 127005338443943) (lf 15638077641) (lf 1630362445917470794) (lf 3473789)) (node (lf 26941189349391) (lf 53331750395921) (lf 66528306159701) (lf 105565330604086))) (node (node (lf 918828891648401546) (lf 1482901) (lf 51133398212635) (lf 3178789)) (node (lf 50031738707987) (lf 4362592311) (lf 15101296848) (lf 3162467)) (node (lf 12416524455) (lf 129206509478091) (lf 68726792478765) (lf 119856431841296)) (node (lf 96768768655502) (lf 123709085556881) (lf 2040039) (lf 133053390143546))) (node (node (lf 11745239183) (lf 12282290327) (lf 53332555817045) (lf 3359031)) (node (lf 8043618171440365453450) (lf 1679561) (lf 1612345848116068390) (lf 3506539)) (node (lf 58827831861259) (lf 14027432139) (lf 1974385) (lf 1884262)) (node (lf 91882494582086001678942224) (lf 12470512453668838203410) (lf 16712114361) (lf 131955220676686))))) (node (node (node (node (node (lf 1204359) (lf 126458467762266) (lf 1204359) (lf 1204359)) (lf 97318524493969) (lf 1089990970819895442) (lf 2072701)) (node (lf 113811198697611) (lf 35737953558569) (lf 68725718605901) (lf 3391803)) (node (lf 990878240020267148) (lf 5302198343) (lf 15504007335) (lf 3342701)) (node (lf 102815948431499) (lf 14027432077) (lf 13577380161132188991568) (lf 2064508))) (node (node (node (lf 11208351879) (lf 138553901154406) (lf 11208351879) (lf 11208351879)) (lf 8855301943827497287824) (lf 6376071251) (lf 8658067569)) (node (lf 936845489248256136) (lf 1414164371814563866) (lf 123709890863261) (lf 3162443)) (node (lf 12081004712) (lf 5436416071) (lf 132506789404841) (lf 3342709)) (node (lf 11879686315) (lf 113813011087502) (lf 64329148424243) (lf 105564793733166))) (node (node (lf 5033385995) (lf 133603213631667) (lf 8120901705) (lf 3416479)) (node (lf 116560313360530) (lf 12953493661) (lf 53332555735073) (lf 3440987)) (node (lf 127005338427527) (lf 8560262142083443769480) (lf 130307900137643) (lf 3441023)) (node (lf 11142112670088899674126) (lf 62128917192721) (lf 13724918087124272185396) (lf 128655075131446))) (node (node (lf 25839664226311) (lf 31339772698647) (lf 121510733439179) (lf 3326245)) (node (lf 12550643867) (lf 1581121) (lf 194621209362531) (lf 3408231)) (node (lf 15637815465) (lf 129207314768011) (lf 13429788193594314162220) (lf 133050571571216)) (node (lf 35737416622121) (lf 132506252353681) (lf 136355684073654) (lf 123158187999296)))) (node (node (node (node (lf 1543626759) (lf 136354072559706) (lf 1543626759) (lf 1543626759)) (lf 132503030849681) (lf 6241853525) (lf 1711438235534524508)) (node (lf 13892968591) (lf 66524816023593) (lf 68725987057693) (lf 3522875)) (node (lf 1228942) (lf 5302181895) (lf 66528037642343) (lf 3441009)) (node (lf 129204361715851) (lf 44535523139599) (lf 132507057856721) (lf 105563585773596))) (node (node (node (lf 13356032135) (lf 138554169589866) (lf 13356032135) (lf 13356032135)) (lf 63225610018867) (lf 5973270551) (lf 8658034785)) (node (lf 3422740499) (lf 12550758555) (lf 9298167940976811344076) (lf 3440975)) (node (lf 56628540153895) (lf 7047094345) (lf 1117024664621465768) (lf 3449251)) (node (lf 11879686285) (lf 44535523155985) (lf 1666395641519685682) (lf 126455514972206))) (node (node (lf 10403045515) (lf 1089973376486105234) (lf 136904298930389) (lf 3547567)) (node (lf 1252030384766599174) (lf 16980123805) (lf 106390194929471084095537184) (lf 3318163)) (node (lf 1384489) (lf 58829979639883) (lf 1062978719843958954) (lf 1179664)) (node (lf 97318524510351) (lf 123709085573321) (lf 139104664576213) (lf 105565599039546))) (node (node (lf 43433863536647) (lf 11437260579666835849238) (lf 120960977617098) (lf 3408175)) (node (lf 12550627475) (lf 11806492703664705503264) (lf 16242229475) (lf 3260777)) (node (lf 1400875) (lf 5436448843) (lf 139104127639757) (lf 1425454)) (node (lf 62126769446959) (lf 1728595) (lf 66527500640313) (lf 133053792796736)))) (node (node (node (node (lf 4764917767) (lf 131956428636256) (lf 4764917767) (lf 4764917767)) (lf 106114751733905) (lf 14564368595) (lf 16980549853)) (node (lf 44532435656719) (lf 136902151184565) (lf 139103322218715) (lf 3506497)) (node (lf 53330676293661) (lf 127007486189767) (lf 66527500754985) (lf 3539313)) (node (lf 1053937981860438154) (lf 12322848423038629232654) (lf 132506990739664) (lf 126454307012636))) (node (node (node (lf 92368641532038) (lf 136355683172466) (lf 92368641532038) (lf 92368641532038)) (lf 63225878470707) (lf 1540282755513466902) (lf 8657838145)) (node (lf 10134659219) (lf 12953542829) (lf 794719) (lf 3359063)) (node (lf 10846928735012546469894) (lf 15638012103) (lf 1925227) (lf 3391869)) (node (lf 15906218125) (lf 53331750412305) (lf 1099011914909499570) (lf 136351119769646))) (node (node (lf 13624369291) (lf 7852204085) (lf 1794139) (lf 3162395)) (node (lf 1269787) (lf 1135009372759752860) (lf 123709890961617) (lf 3473761)) (node (lf 7046832169) (lf 12175328513094859710474) (lf 68727060930667) (lf 102264245534736)) (node (lf 96768768688294) (lf 123709085573265) (lf 1135041812513849524) (lf 126456320278586))) (node (node (lf 9731956871) (lf 100617327796375) (lf 990912328639266970) (lf 3522863)) (node (lf 14698373275) (lf 630857) (lf 57731273482279) (lf 3391851)) (node (lf 32438747488267) (lf 7315529805) (lf 1080994218401956012) (lf 1687630)) (node (lf 35737416572945) (lf 7718264915) (lf 13872528070709319761976) (lf 123159127523406)))) (node (node (node (node (lf 10134560903) (lf 128658296356966) (lf 10134560903) (lf 10134560903)) (lf 7084346957107568115856) (lf 16443449557) (lf 1056831)) (node (lf 792713258540826760) (lf 1531963) (lf 139103053766813) (lf 3227973)) (node (lf 160532187676712) (lf 126457663258823) (lf 13282196222757367775272) (lf 3473779)) (node (lf 7315234859) (lf 114363102478534) (lf 1085497268139327664) (lf 136349911810076))) (node (node (lf 1812062219) (lf 11289920815357093109778) (lf 6510288981) (lf 3285391)) (node (lf 12013756563) (lf 16980074677) (lf 778319) (lf 3490135)) (node (lf 100616656707719) (lf 14027399305) (lf 1630362445917470762) (lf 3539325)) (node (lf 26941189316623) (lf 62127843418129) (lf 66528306159669) (lf 113261912113206))) (node (node (lf 918828892453707914) (lf 2007221) (lf 12765570287955625001034) (lf 3195173)) (node (lf 50031738707979) (lf 4362592303) (lf 15101264080) (lf 3260771)) (node (lf 11342766217) (lf 129207314784459) (lf 68727060930637) (lf 123154966773776)) (node (lf 96218677297294) (lf 132505178579089) (lf 2039991) (lf 136351925076026))) (node (node (lf 13892722831) (lf 828762948696850582) (lf 53332555817037) (lf 3408183)) (node (lf 10478164982626875818004) (lf 1745097) (lf 1612345298024710182) (lf 3539307)) (node (lf 10994736874783114616842) (lf 14832738507) (lf 62129722695761) (lf 1917034)) (node (lf 106114751783085) (lf 133605361361107) (lf 16712016089) (lf 133054732320846))))) (node (node (node (node (node (lf 1204363) (lf 128657491050586) (lf 1204363) (lf 1204363)) (lf 132503030849705) (lf 1744981) (lf 68727329366109)) (node (lf 11745222791) (lf 66524816023607) (lf 68725718605853) (lf 3440955)) (node (lf 10335993998) (lf 56630151028807) (lf 15503777959) (lf 3285391)) (node (lf 129205167038635) (lf 15906611405) (lf 13577380161132188991536) (lf 95667980976156))) (node (node (node (lf 13355835527) (lf 131957099724906) (lf 13355835527) (lf 13355835527)) (lf 8855301943827363070096) (lf 5973368903) (lf 8658067553)) (node (lf 936845489248239752) (lf 11584834533905444192282) (lf 139103322218653) (lf 3342667)) (node (lf 1368103) (lf 5973286983) (lf 136905372803273) (lf 3252619)) (node (lf 1417387) (lf 1712209) (lf 63228563054643) (lf 113261375242286))) (node (node (lf 9597722763) (lf 133603213598867) (lf 66526963769429) (lf 3449251)) (node (lf 1237015) (lf 16980123829) (lf 70925010280529) (lf 3473755)) (node (lf 819750800968704134) (lf 1663051) (lf 129207851638955) (lf 3473791)) (node (lf 11142112670088899641358) (lf 123709085573325) (lf 13724936101522781667380) (lf 131953610063926))) (node (node (lf 43431850270727) (lf 30239992635415) (lf 121510733439131) (lf 3162407)) (node (lf 14698127515) (lf 35737953509409) (lf 194621209395299) (lf 3424615)) (node (lf 12416524425) (lf 981897982156300426) (lf 139104396091627) (lf 136349106503696)) (node (lf 26941189333009) (lf 8855446076609906966728) (lf 2039929) (lf 126456722931776)))) (node (node (node (node (lf 2617368583) (lf 138553095848026) (lf 2617368583) (lf 2617368583)) (lf 106114751766673) (lf 7852466261) (lf 1711438235534458972)) (node (lf 7600842263877932630150) (lf 106115288719541) (lf 68725718491165) (lf 3350935)) (node (lf 10335993998) (lf 56630151012359) (lf 62129454243913) (lf 3457393)) (node (lf 129205167022219) (lf 12322848423588720623686) (lf 132507057856689) (lf 113260167282716))) (node (node (node (lf 7305658333200028598407) (lf 133057014022256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225878454323) (lf 6376022039) (lf 8658034753)) (node (lf 5570224147) (lf 102816351084699) (lf 9298154428528259072156) (lf 3457359)) (node (lf 30239724199943) (lf 7047159881) (lf 1080992019110232232) (lf 3187075)) (node (lf 15906250925) (lf 53331750412361) (lf 1666395090623021106) (lf 128654538260526))) (node (node (lf 11476787339) (lf 1482805) (lf 136904298930377) (lf 3383707)) (node (lf 12282159251) (lf 16980025501) (lf 106390194929471084095471648) (lf 3375457)) (node (lf 3825541159) (lf 50033081278475) (lf 129758144315562) (lf 85771570872336)) (node (lf 97318524477583) (lf 132505178595529) (lf 139104933028053) (lf 113262180548666))) (node (node (lf 9731956875) (lf 11437260579116744491030) (lf 990912328639266970) (lf 3440943)) (node (lf 14698111123) (lf 96718788228421268019740704) (lf 16242262243) (lf 3309929)) (node (lf 32438747504683) (lf 6241755211) (lf 139104396091597) (lf 1490998)) (node (lf 62125695688721) (lf 6107603027) (lf 13872528070710125199448) (lf 136352327729216)))) (node (node (node (node (lf 4765048839) (lf 133055940280416) (lf 4765048839) (lf 4765048839)) (lf 132504104607913) (lf 14832804051) (lf 16980484317)) (node (lf 44533509398537) (lf 136902151184553) (lf 123709890977949) (lf 3522881)) (node (lf 53330676293649) (lf 113812943986823) (lf 66528037642313) (lf 3359091)) (node (lf 1053944578930204810) (lf 114912858300615) (lf 132506990739632) (lf 128653330300956))) (node (node (node (lf 109962438189190) (lf 138554706460786) (lf 109962438189190) (lf 109962438189190)) (lf 63225610002451) (lf 1540282755513368598) (lf 3162371)) (node (lf 10403111059) (lf 12953542813) (lf 6510338127) (lf 3408215)) (node (lf 100617059377319) (lf 13490512009) (lf 59930564976683) (lf 3416479)) (node (lf 1433647) (lf 62127843434513) (lf 2007157) (lf 138550143057966))) (node (node (lf 13624500363) (lf 1482931) (lf 51133398278219) (lf 3490077)) (node (lf 32437539397651) (lf 1135012671294636188) (lf 123709823844560) (lf 3490145)) (node (lf 7046897705) (lf 12175328519691929477130) (lf 62129722712141) (lf 105562780467216)) (node (lf 792729753094504590) (lf 132505178595473) (lf 1135043461982617780) (lf 128655343566906))) (node (node (lf 96216999387271) (lf 12282388647) (lf 120410617757850) (lf 3211569)) (node (lf 120409073868947) (lf 696393) (lf 1612345848116297798) (lf 3441003)) (node (lf 58827831894059) (lf 5436448781) (lf 1135037413930401964) (lf 1785946)) (node (lf 62126769446953) (lf 6107586579) (lf 16712114409) (lf 126457662455886)))) (node (node (node (node (lf 11208302727) (lf 131956831289446) (lf 11208302727) (lf 11208302727)) (lf 8855301943827497320616) (lf 14564368533) (lf 778303)) (node (lf 936828446616682632) (lf 32439015923739) (lf 139103322218709) (lf 3293509)) (node (lf 1417385) (lf 113263121064070) (lf 13282196226605859799080) (lf 3539315)) (node (lf 3288702989) (lf 936862535504150670) (lf 1990771) (lf 138548935098396))) (node (node (lf 2885804043) (lf 102816619602099) (lf 8120901717) (lf 3293443)) (node (lf 14161240211) (lf 12550774941) (lf 1843297) (lf 3178841)) (node (lf 127004935774343) (lf 15638143177) (lf 1630362445917274154) (lf 3359103)) (node (lf 34637770743847) (lf 62128917192777) (lf 68727329415221) (lf 119858981978166))) (node (node (lf 1171471) (lf 1499191) (lf 12765570287955625000986) (lf 3227941)) (node (lf 10404368996933625331722) (lf 4228341815) (lf 1859683) (lf 3309923)) (node (lf 15637749927) (lf 129207314800843) (lf 68727060930605) (lf 126453501706256)) (node (lf 1450033) (lf 132506252353737) (lf 1990887) (lf 138550948364346))) (node (node (lf 113811198713999) (lf 1515577) (lf 68725987057755) (lf 3424567)) (node (lf 10478164982626875817996) (lf 1745101) (lf 15638257891) (lf 3178861)) (node (lf 102816082665643) (lf 15906480331) (lf 62129722695729) (lf 1966192)) (node (lf 97318524526737) (lf 120410819158163) (lf 16711884985) (lf 136353267253326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ee3ae81ef0f55 0x20f60f781f90f49 0x20f43a881ed0ead 0xecc25b838e907b) (w 0x210619c8300907f 0x210e1d283310741 0x1b8a422c83d0b15 0x1cb433746e38e82)) (q (w 0x143440c48478dce 0x1d0434848499022 0x21361e583a09097 0x1caa34bc64d0d2d) (w 0x2146349884f8e5a 0x1c36395872d0e19 0x1cae16e82db0f41 0x17ba369c72d0da5))) (q (q (w 0x8c00447a18a1a 0x193c39f862090a7 0x215e3a0872890ab 0x1cfa42cc7410d9d) (w 0x1884367885b8e82 0x1d7a42fc4d110bb 0x1ba2430c81f078a 0x218e27e86e98c92)) (q (w 0x188442dc85b0e51 0x215c33d48658f42 0x215e1af846c8cf7 0x2102433c33b0a65) (w 0x21ae1d1886986f6 0x21b639f87410e11 0xf461e583d10601 0x158c34e87270e01)))) (q (q (q (w 0x62c0ee456385f2 0x21c609881c290df 0x21ce40484810f31 0xe8a43ac7490c41) (w 0x5640a548778606 0x1e9243cc1d903ba 0xb6c3dc487b85c2 0x21ac1d2487d85b2)) (q (w 0x2116286884490d7 0x1e8a43fc1770389 0x223d1c2dd05b2 0xa1c1344881848e) (w 0x188c2e1860a9107 0x7a428c8586910b 0x18f4330811c83d3 0x22262b38594910f))) (q (q (w 0x136426d841510d1 0x1522445c47308e2 0xadc3ef488d8ace 0xb0c3e6488f8fe2) (w 0x22447c88f059a 0x1cdc36848918312 0xf4c26e48938e6a 0x225e046810a912b)) (q (w 0xbb244cc64f0e65 0x1b6436b489b85b2 0x1aba44fc695113b 0x85c17946af8e22) (w 0x228e1ef84dc9143 0x22963b986350ef1 0x19cc358c6d90d61 0x22a61638124914f))))) (q (q (q (q (w 0xbcc455c1ab042e 0x19fe323867e915b 0x1b3c457c7410d81 0x1a2e325868a9163) (w 0x1b22459c7370d09 0x18d43e9468b8d16 0x18a440d48b58f9a 0x200c31a87e2916f)) (q (w 0x22be45787329173 0x38445dc0e30011 0x22fe0d582d4917b 0x199417c86430d41) (w 0x230e1e683009183 0x136426e84a3093e 0x231e24988c2918b 0xc023a2c7450c41))) (q (q (w 0x11ca464c4a3093e 0x222a465c49b06b2 0x192433848cd892a 0x23460418008919f) (w 0x22469c3c70601 0x235e07788d581e6 0x1ad246cc72d0d71 0x1c443a346b58e82)) (q (w 0x71c338c6210ce2 0x19d6326867491b7 0x236435648dd838e 0x238624d830091bf) (w 0x1cd2471c6b50d9d 0xa1c40c48e58e6e 0x133a473c7c10fca 0x492325c64b0dae)))) (q (q (q (w 0xad415988e98406 0x23b6041810a91d7 0x7f409248ef81e2 0x23ce04681d891e3) (w 0x198411e863d0cf1 0x18f634d82f8847b 0x190e08e86430cc9 0x94e17c82530d42)) (q (w 0x11c2330c36108e5 0x20408546658176 0x23c610188f091eb 0xbb232ec65d0239) (w 0x2043d3489f913e 0x3b400448f78106 0x43a47dc0f111f3 0x23fe07888fd8102))) (q (q (w 0x1e92468c8d10fc1 0x23408747a585c6 0x240e105877e9203 0x134a482c8b30cf9) (w 0x13843bd44d39126 0x226644c86a8920f 0x22484c2430011 0x17743b7490b81de)) (q (w 0x1aa63a086a8921b 0xf7c464490f8d9e 0x1b0e39b86c29223 0x1b9c27d49138d6e) (w 0x18ac31987ee922b 0x191e3238914922f 0x245631586311031 0x24663f2862d0fdd)))))) (q (q (q (q (q (w 0x246431a862f1031 0xa3c16581249233 0x22b6456891b8522 0x24763c286250efd) (w 0x201248fc14303b9 0x248e410892187ea 0x1884176884b0e7d 0x1f8c1fa87ec9097)) (q (w 0x249e28684fa924b 0x762494c4e11025 0x24b6042892b8312 0x16642cb833b0a61) (w 0x1d2636c8748925f 0x245440a862d1061 0xce419f859a922b 0x1926324870e9263))) (q (q (w 0x200a387c4430f69 0x24ce3c9881b090e 0x1bca49ac3830af1 0x1c342fa46f38e82) (w 0x24de25a87788e83 0xa6249cc31b0745 0x1c6a49dc11f0246 0xdec1b5493d8e5a)) (q (w 0x25061d1893f874a 0x166c2cb83830aed 0x166a4a2c1691287 0xbec1c189478a62) (w 0x25144a4c92f0aee 0x11dc1be83689297 0x58410e494d88e2 0x25460448008929f)))) (q (q (q (w 0x20124a9c0b90211 0xb524aac7bf0262 0x1ca42fa495784b2 0x256e0d2812492b3) (w 0x4324aec69105d5 0x584092495f818e 0xac40d3819492c3 0x2596397863692c7)) (q (w 0x259e08e80010cb6 0x1d524b4c17102f2 0x1c624b5c7cf00fa 0x2343b6496d8e6e) (w 0x17cc215826a92df 0x193c32287290cfa 0x187c30d87170e32 0x9ac33d85f28857))) (q (q (w 0x10ac2d6842f084a 0x722212c61f0c36 0x1cdc372442b82ee 0x8a413e442f8e32) (w 0x422322c1270c37 0x1b96077867b819e 0x18dc00047178012 0xcc419046378c72)) (q (w 0xe941d085e30c73 0xc003836101a6 0x25c606780088e33 0x39c085497381a2) (w 0x1c2e472870a92eb 0xe8a38cc719021d 0x199408749778056 0x3cc38c466581de))))) (q (q (q (q (w 0x25e62dc85ac8e33 0x18e61d286390741 0x19b24bdc1a5032d 0x1a16342897d8e6e) (w 0x25ee0ee897b03b5 0x1e0a4bfc4170961 0x48416a4981850e 0x5dc3da4983823e)) (q (w 0x5dc3b847b58fba 0x261e07a8470930b 0xc024c4c2570495 0x2dc004498b879e) (w 0x1936326868c931b 0x422346c5b90c19 0x2ec084498f818e 0x264e015810c9323))) (q (q (w 0x265e0448995874a 0x4324ccc13109f9 0x1542a8499b8112 0x154c2a5499d80a6) (w 0x26861af83a4933f 0x165c2cc833b07d1 0x13c02885509347 0x10962dc8424934b)) (q (w 0x269e1e281ef0b15 0x18624d4c5670a95 0xb40ed49ab8b6e 0x26be0c581d8935b) (w 0x162a4d8c2bd0249 0x241413447418e82 0x26ce2b38618920b 0x26d63e085dd1031)))) (q (q (q (w 0x224dbc2150249 0x13c08549b9810e 0x13b24ddc19100a6 0x13b24dec5db0bb2) (w 0x6424dfc5e10bc6 0x14c044808d11f6 0x23824e0c109021a 0x270e23688e18932)) (q (w 0x174a4e2c02b0011 0xb0409249c7883a 0x154c4d549c9857a 0x30c21149ab8b52) (w 0x1be638886f88187 0x97430c49cb8d12 0x69c0d581d8939b 0x27460ac81d8939f))) (q (q (w 0x7740ac80290295 0x14c0ee49d383b2 0x174a4ebc97b13ab 0xa8a2e9c61904ba) (w 0x5dc29f49d9846a 0x14fc4e582a493b7 0x1cdc37a49cb82ee 0x9224efc67d13bb)) (q (w 0xf3c1d149e184ae 0x27962c8857493c7 0x14ec38d872d0ded 0x1934150471b8b52) (w 0x27a6291859493cf 0x1bd20aec15d0a11 0x154c29d46f592fa 0x1a6c39786b292fb))))))) (q (q (q (q (q (q (w 0x1a9639786a48d67 0x231a4f5c5b91001 0x136426e88c78922 0x27be1e984d693db) (w 0x1d8a4f8c341014d 0x7b43d8c7b103d6 0x20f43d849f3836e 0x27d62aa860e8f63)) (q (w 0x16224fbc46b021d 0x1cb437349f98aaa 0x1cb624983008dcf 0xe824fdc41b0601) (w 0x22446849fd811a 0x48c11348d18fc2 0x16640b2853093ff 0x6ac1694a018b2a))) (q (q (w 0x28161e985989407 0xc02503c44f0601 0x5dc3e64a098666 0x283618889689417) (w 0x88a507c4910e59 0x1fa2111c225023e 0x14ea112c7e709c2 0x6340ee49ab9356)) (q (w 0x284e37c853e9423 0x186450ac1b30ae9 0x234e1e688d2942f 0xe9249ac1b31269) (w 0xf4c1ce4a19811a 0x287612c82f29437 0x193e32787330c1d 0xbe400089650d35)))) (q (q (q (w 0x8ac11989668d37 0x185412e85d692cb 0x287e1ef83008baf 0x1362510c06f0215) (w 0x114c511c4dd0702 0x1dda512c2fb05fe 0x2dc0864a278972 0xc02515c10b1453)) (q (w 0x12f43ba4a2d87c2 0x91612282b0945f 0x1362460c8c10239 0x1862518c4db0672) (w 0x23c41794a33883a 0x28de098877a946b 0x1fc2019c0330601 0xc7a51cc6270c6a))) (q (q (w 0x227c2664a3b8666 0x28f61e284d0913f 0x49251fc6d90e25 0x940044a4182b6) (w 0xd7c1ce4a43809a 0x8f611e811c948b 0x291e23b837d08e1 0x136a524c28f11e1)) (q (w 0x216c2f94a4b87b6 0x29362dc885b8c42 0x1d0a42ec85d0999 0x188422e8a4f8d86) (w 0x12cc313847f14a3 0xd241a7869a94a7 0x29560d986188693 0x11c4236805506d1))))) (q (q (q (q (w 0x29661c3857694af 0x193e22e864f0d81 0x1b0628585b70bdd 0x3d423b85470561) (w 0x297610b859694b7 0xda52fc5550a75 0x59c19bc021066e 0x298e290859a94c3)) (q (w 0x29961fb83ef0d35 0x299e0ef850b0b35 0x287a503c44d140d 0x6bc52c4a1f87b2) (w 0x492534c59b0b2a 0x6c01b4a6b8302 0x22536c0a70146 0x11fc2304a6f81c2))) (q (q (w 0x27464e881dc94e3 0x29ce02a804d0741 0x29d622f88b10999 0xd6c53bc56d0a91) (w 0x1b5e51f86d694f3 0x143e28783bf0b09 0x28fe268890f071d 0x49253dc56b0249)) (q (w 0x1b4c2664a7d852e 0xebc26846b98d72 0x18843a486bc8da7 0x29fe3a186208e93) (w 0x2172540c1a90321 0xb0c3c34a83891a 0x1ede23f84810f6e 0x1d0a542c47f10b9)))) (q (q (q (w 0x1cd631087350e6e 0x1a8417c47378c12 0x1d0e399860a8d43 0x1542543c0830749) (w 0x132a544c5790352 0x1af239fc73f10b2 0x19343a546bd8db2 0xa9e31082a710b3)) (q (w 0x1d2c341c6990d05 0x42a545c62104d6 0x9c1ce4a8d80a2 0x9fc1794a8f8742) (w 0x2a4e0b482f29523 0x2a3a54ac2170b36 0x2a3c1904a9787a6 0x22c42674a99873a))) (q (q (w 0x171e12a85c69163 0x13da436c86d0c41 0x1a7417c4a9b8a1a 0x172e2e586188d3b) (w 0x234c54ec35b1531 0x124c2364a9f8602 0x1041ab4aa186ba 0x1a7e34f82f89547)) (q (w 0x1712552c1a10ac5 0x54428f4aa78e46 0x1882554c4f709fa 0xf64500473f8e7e) (w 0x2ab629481249557 0x243e1c8890f099d 0xfde1fb83ef0691 0x1b2217cc6b305f1)))))) (q (q (q (q (q (w 0x3e423b46b38db2 0x216642c86208d93 0xd9a557c4990c31 0x2ac62a5854900ae) (w 0x186242cc8590545 0x2ad62e68ab3893e 0x293e3108a4f08bd 0x2ade26d841b09b9)) (q (w 0x186255cc49110ad 0xc2c1c74abb9192 0x20fe185883e957b 0x165255fc0b90011) (w 0x1340864ac18a42 0xb943d84ac38212 0x175e21085d68f63 0x28423d0c62b0f41))) (q (q (w 0x12cc5384a118102 0x7a631581e894e3 0x220a562c2d905d1 0x20c38c488385b6) (w 0x28f63188a3c8e33 0x28fa44fc635113d 0x12cc5424a3f896e 0x29d62598a74950b)) (q (w 0x231fc63f0001 0x18ec00046418c82 0x6632880188003 0x47231dc65b0239) (w 0x198c08e46518cbe 0x68e33581a2823b 0x188232dc74b0c41 0x1c440d146218e8e)))) (q (q (q (w 0x195e36c86568347 0x1b6a00cc6990031 0x1cbc351465f8e5e 0x194e39786528cc7) (w 0x199a32ac72f0ca9 0x1cc432e46678e5e 0x194639386508cbb 0x1b72335c7270d39)) (q (w 0x1c1c37646998e0e 0x638380008d3b 0x1a7a31fc6cd0c7d 0x1a3c320469f8d9a) (w 0x1a3e1c189e48c83 0x2112351c6291589 0x189c54246cd8c56 0x111421f869e8db3))) (q (q (w 0x1b760d381248db7 0x1aaa376c34d1579 0x47c4a346ab8d86 0xa8a383c577035e) (w 0x2394305471181b2 0x1454460472794fe 0x8c069472f8a26 0x1c05f89628e63)) (q (w 0x1d2e42a86908e8f 0x492422c86d0b11 0xd6454c4947842e 0x2a1646f839493cb) (w 0xdaa55ec56f1401 0x2b161d1839d00a2 0x16542cd81af0aed 0x2ace50a8ab2958f))))) (q (q (q (q (w 0x2b2618683050d35 0x38c08580470209 0x2b363618a7e9597 0x41405a825b0189) (w 0x190437040c58212 0x2b462528a4a959f 0xbba569c04f0329 0x1407d4ad58e96)) (q (w 0x2b660b988c095af 0x211256dc0d10011 0x24f435648458aaa 0xc3c1c94add8b52) (w 0x1aac22e430f80ce 0x22be457845e95bf 0x29f2389c6b30e25 0x77c5484a7d852a))) (q (q (w 0x364457860c95c3 0xc19083a295c7 0x2b9e1b58ae580a2 0x169422f4ae99532) (w 0x492575c60d0e22 0x6a42bc4aed841e 0x2bc6544854895df 0x2bce03a806f0011)) (q (w 0x2bd618683050691 0x1bc2377c69f0ddd 0x159c5584af78c82 0x158434f870295f3) (w 0x1974375851a8e07 0x2bee56784e28a37 0x10cc29d86f90d75 0xfd41a6830b09c2)))) (q (q (q (w 0x2bfe03a810c95fb 0x11ac5398a8f0011 0x2c0e1d384da9603 0x2b8a549c1651525) (w 0xb140924ae3890e 0x157c2ae88c0960b 0xbcc0ef858a8abf 0x882583c27f0bd6)) (q (w 0x17d2584c2f30356 0x17bc3848729160e 0x21b42c24b078e52 0x2c362aa85849617) (w 0x285a587c2590249 0x173c30c4b118b9e 0x2c561af8af09627 0x2bae24380d915d5))) (q (q (w 0x152258bc50b0b29 0x36c5644b1986fa 0x29461a68a509593 0xc0239fc3b30e7d) (w 0x1c12254c4a90956 0x106c51944ab8c86 0x1822519c5d30e0b 0x1c042b046098aaa)) (q (w 0x166419d85968ac3 0x10dc00683949637 0x13a42a44b1d861a 0x17bc2e385f4963f) (w 0xdcc1b7838e8b8f 0x10400686409643 0xfea591c393071e 0x2be2198437015e)))))))) (q (q (q (q (q (q (q (w 0xfee30c84190ba5 0x138a592c0bb0011 0xd742a44b278dbe 0x2a8c1c74b298ad2) (w 0xde45524aa38726 0x2a9628685850b16 0x2cae1bc836f0a75 0x1332596c6430de1)) (q (w 0x2cbe30688939126 0x11ca304c5b90c11 0xb040ca4b3186ca 0x2c5c27b4b338562) (w 0x2cd61d38594962f 0x222259bc9890561 0xbba59cc339067e 0x2fc2014b3b8d22))) (q (q (w 0xd745508b3d88e6 0x136a59fc2ff0926 0xa343514b41943e 0x1d2c44d4b4383ee) (w 0x2d162a9859c8e97 0x1d1a5a3c30b0865 0x2d2620187478182 0x157c14681f705d1)) (q (w 0x183c30685c30b82 0xeac2ae85849697 0xbec2918ac6969b 0x2d4659c88a2969f) (w 0x2fc5a9c36908e5 0x2d5652b8403000e 0xbca5abc0231649 0xe1c5774b598436)))) (q (q (q (w 0x5f2577c5490aa2 0x66c0bec6510cd2 0x2a8c352863c8337 0x192e32588748cd3) (w 0x42a551c6ef0a39 0x15bc30c4b5b80be 0xfb41a389aa96bb 0x15224d5c47108e6)) (q (w 0x149c1804b5f8ad2 0x106c1c0884096c3 0x2d8e2b485949083 0x11c259ecb3d08d9) (w 0xd7453b40e981d2 0x2d9607b800894ef 0x2d9e3a2893d0b51 0x22222eac25d0ba9))) (q (q (w 0x8fc0924b69943e 0xc14064834896d7 0x2d1e1fa8b4696db 0x2d1a5b1ca1f16c5) (w 0xdfc23647498e92 0xe041804b6f870e 0x2c361d98b0c96e3 0x2dce180856f0b95)) (q (w 0x42a5bac3fd11c2 0xbfc59e4b7780fa 0x2a625bccb1515de 0x215a5bdc39d0666) (w 0x197433b4b7d882a 0x1a941aa41fb83f6 0x9442e446778c7a 0xc025bfc5a90b5e))))) (q (q (q (q (w 0x2c441804b818b9e 0x238458983009623 0xf1408984ce9627 0x19de02286769707) (w 0x16225bcc35f16f1 0x541894b858dae 0xe82189c4350866 0x106c5be4b87809e)) (q (w 0x2d7e1ad8b5e96fb 0x215c23980bf1601 0xb2c454485786be 0x7cc0fb86429603) (w 0x145409684f89713 0x2a9e34f8aa6825b 0xe825c5c37d13f5 0xd6c4264b8d86c6))) (q (q (w 0x2e3e1bf8594909b 0x2a724c5c3c91315 0x1c141804a9d85f6 0x11425c8c5671672) (w 0x42a228c2fb05fe 0x2e561d28b9380aa 0x1c1e500837f0e0d 0xac25cbc52514b9)) (q (w 0x19e411d4b99848e 0x19e634f87228477 0x11c25cdc44309a1 0x5ec2a04b9d87fe) (w 0x3a620080e8973f 0x174e17f856f0ba5 0x28520a3c159028d 0xbba5d0c6190706)))) (q (q (q (w 0x1a4426885f50b06 0x1d1442a889d109e 0x1b5c2c54ba390ea 0x10d236bc3c5147a) (w 0xfd42194ba587ea 0x2ea6286858a974f 0x2eae22e89130871 0x2b12345c68b0549)) (q (w 0x2ce45624bad8666 0x23225d7c2fb0666 0x2ec626e84db089e 0x2b7e1a68adf0dd9) (w 0xa925d9c211128d 0xe1c2ca4bb58c9a 0x105452b4bb78602 0x281a5ddc3011773))) (q (q (w 0x18fc3914bbd878e 0x2f0624a89ee977f 0x15bc30c86010b29 0x2f1615981249787) (w 0x2e161e28b851479 0x20fa5e3c21515d9 0x1f40864bc9868e 0xcfc0b285329797)) (q (w 0x170c2e0855e979b 0x239430e868c8b83 0x36422f4bcf8da2 0x2f4e0c6854e97a3) (w 0x67c1bb841104a5 0x3f607f80fd02a6 0xac207fc48d113d 0x8240ed419f8316)))))) (q (q (q (q (q (w 0xe941e5836a84a7 0x145c28c855e86ef 0x14660c782b08823 0x49244fc0150c7d) (w 0xa2c1754bd58576 0x7840f2863a97af 0x1294250830097b3 0x7840f2811c97b7)) (q (w 0x2f7e07a847697bb 0x51a5f0c2570561 0x7520a3c025039e 0x120453a4be38416) (w 0x2f9e28081d497cb 0xb145f4c2c90249 0x2fb62c981da97d7 0x2fb25f7c20103b1))) (q (q (w 0x2141d245018a02 0x1cb620d872c97db 0x2fc623980bf08d9 0x2fce2268b63140d) (w 0x11c25fac0e50215 0xe8a5fbc41b082a 0x16d42f24bf9811a 0x24fc5fc4bfb89d6)) (q (w 0x2ff65188452927f 0x2d1a51fc3b5147d 0x10ca542c30b150a 0x114a489c4631226) (w 0xdfc1b34bff883a 0x171a600c5510a96 0xf5426d45c78cf2 0xe8c1be8a089807)))) (q (q (q (w 0x58c19b4a098742 0x52a19bc09f0146 0xd0c5364c058a0e 0x34a0b5c0a702d6) (w 0x57c0a543438056 0x2c7c2748a88980f 0x2a2609d81d489d3 0x166258fc2b51789)) (q (w 0x6c402d4bc58356 0x1ba458b4c09820a 0x302e4708470962f 0x134e1e284d313e9) (w 0x16a2606c3cf0739 0x8044974c0f885e 0x19d40e24c11823e 0x305652f881a9827))) (q (q (w 0xb5a60bc37b07d1 0x2dc260cc1ab04ae 0x2dc623b8473082e 0x2e5260dc189166d) (w 0x2b3c2734b958106 0x1a1634282a4959f 0x7ac40a83d70eb9 0x24141514c1d83da)) (q (w 0xac4159824a920b 0x15445408548983f 0x308637a853e9503 0x2dc2611c30309f9) (w 0x30961d283a10662 0x259a613c0f30215 0x1d52095c1330256 0x8d42d6496783de))))) (q (q (q (q (w 0xd1c2a9854e9853 0x30b64b685ac9857 0x9a2617c6750385 0x18542ea4c31846a) (w 0x30ce0f582ec8bab 0x30d607780bb021d 0x30de073849d08e5 0x30e6001800701a5)) (q (w 0x1b24201841708e5 0x109611a84248d93 0x204261dc4170805 0xc5c4f14c3d8262) (w 0x2b1c19a83a2862f 0x8ac15049e3879e 0x12844694c3f85be 0x22449c4c4189ba))) (q (q (w 0x2e2e5c584da9887 0x311626e8ab71411 0x1f4601c3d51806 0x312618a88c8988f) (w 0x312e4208bad1191 0x1364626cbbd09b5 0x13844034c4f926e 0x314e19a832098a3)) (q (w 0x93262ac5550c15 0xccc1904c5784ae 0x316e27085aa98b3 0x154262ec5270b29) (w 0xe4a62fc54b06fe 0xc740174c618616 0x318e1db858a863b 0x1eea338c6710391)))) (q (q (q (w 0x236a395c72b0f4a 0x1b643f147a58262 0x30f661e87c091b7 0x11ca632c2e30edd) (w 0x422633c35d0926 0x11fc3c24c6981ca 0x1332636c77718d7 0x15ac2a54c6f891a)) (q (w 0x279e4f3865a98e3 0x187424088b108c1 0x3d415848b18c3e 0x31d6043810c98e7) (w 0x290e0ec8a4303a9 0x101263bc2b50249 0x22c2202c467082e 0x26e2233c34d076a))) (q (q (w 0x6044dc48b18102 0x31e610081d503b6 0x4344cd808d0291 0xed41a6890e98f7) (w 0x1f32487c61f0c3a 0xc2c3f3487b90f6 0x31fe1fa8ae298fb 0x32060b0815b03a9)) (q (w 0x320e0ee818312f5 0x74a642c5711821 0x1fea643c16102b6 0x1e7a644c3b5078a) (w 0x1f42645c47f0902 0x1f3c3aa878b08ce 0x3c407984678fae 0x3bc2334c8d81aa))))))) (q (q (q (q (q (q (w 0x323400480d501da 0x323647d87d288cf 0x1db2647c28f0249 0x18745f24c9185c2) (w 0x1e8e3d1887a97cb 0x1eea43dca1f0b35 0x21f643e87cd05be 0x324e3e984810f15)) (q (w 0x165a64ac2df0edd 0x56c0a54c978ace 0x32660ec81d5010e 0x326e32186e109c9) (w 0x42a64ec34d071d 0x14c0cb4c9f93ae 0x328e0858c871943 0x1db4652c2dd0ee5))) (q (q (w 0x32a61a6877c994f 0x1db2655c291191d 0x12344074c6598ca 0x1d9a645cc8b0f22) (w 0x1ff2656c7ff076a 0x16e441449eb93d6 0x1da42dc8764995f 0x32ce12582b09963)) (q (w 0x2e9265ac16112b5 0x13843e146b98d72 0x2941c2805c996f 0x1a43a94cb9813a) (w 0x32f615681d29977 0xedc23087130b11 0x1df43ba834d0aaa 0x1d340ee818b127e)))) (q (q (q (w 0x32f40ef82091206 0x1e140158029090e 0x3d43bb87730ed6 0x1874085810d01aa) (w 0x319404380030c3e 0xae43b9471385b6 0x1c4e3b782db0e26 0x243a65ec0f10215)) (q (w 0x22641c8490f8226 0x165c3bf83b713ea 0x243c3bc8a250aee 0x25343bb8487069a) (w 0x17c30f861d0176 0x4243be87850eea 0x5a414b82b10316 0x96415a82b9024a))) (q (q (w 0x23ac179808d0102 0x15de03d874d01da 0x15dc44ccabf0211 0x3194040800901da) (w 0x1dbc16d876b0ee6 0x56c0ed45778e26 0x3196076810a921f 0x15dc3898cbd0011)) (q (w 0x1dca2bbc57718ca 0x15dc3b782db056e 0x1c4e0c58c008aef 0x179265fc5df17f5) (w 0x2532660c4ef0a12 0x12ba661c0071322 0x1faa662c2fb05fa 0x322c4994cc7876e))))) (q (q (q (q (w 0x33166628a309267 0x1362664c29705e5 0x250a665c4790876 0x76a666c1d50316) (w 0x1dc0e94ccf828a 0xf6e1ed8a2c99a3 0x334e011802903b5 0x81c66ac2010249)) (q (w 0x31c60c18c7099af 0xfa266cc3a709b9 0x5842cb4cdb85fe 0x337e1d984ce99bb) (w 0x33860ed804f032d 0x5840ad811f1902 0x338e28685869903 0x339621988df071d))) (q (q (w 0x2d3e17e8a1f169d 0x165a673c25d1365 0x1ac41c84ce98a42 0x33ae25d834d10ea) (w 0x1862676ca1f09ad 0x174430c4cef8b1a 0x33ce1a6846099e3 0x13da67ac3e30601)) (q (w 0x15545854c0f981e 0xcfc2994b0b8c4a 0x33de0bb853c8a67 0x71a67cc3650011) (w 0x2fc40044cfb914e 0xf5403f83a099fb 0x28e445b87e499ff 0x13844318620916f)))) (q (q (q (w 0x28e61fa8baa90c7 0x2f42387c70f0f55 0x1dac1c983f50d56 0xc2c1d384790eee) (w 0x137426c80ef01c2 0x1e043bc80090eea 0x17c043808d0ef6 0x178c2f08443009a)) (q (w 0x1dbc3c18109021a 0xb8416f876d0876 0x28440408c9e8d57 0x33c068827b0012) (w 0x187c14e876f0d56 0x1aae17082df0eda 0x1aaa3d5c3f517a1 0x24ba16fc2df121a))) (q (q (w 0x25cc08646ab8366 0x1e0c2218778921b 0x340e14882f29a03 0x10be27b842f0b5d) (w 0x341617e82ff07d5 0x1dca663c599198d 0x50c4974d0785b2 0x47c0d381b303aa)) (q (w 0x177422187ee9a13 0x5940af81da9a17 0x278e17d89e29a1b 0x210e17d836b1085) (w 0xac2687c5291285 0x33c121810f03a2 0x24ae040892a9a23 0x24ca689c8fb021d)))))) (q (q (q (q (q (w 0x222a68ac47908e2 0x6bc3474d17892e 0x175621085d48d1f 0x1dba05fc0bf0809) (w 0xb4602440585b6 0x2abe2e68aae980b 0x27e244dc6291135 0x33c3b749f98c4a)) (q (w 0x346e1e78c5c9a33 0x27d2346c6230d19 0x12e45d24d1d8c4a 0x1bb625d86ec9a3f) (w 0x2eba5a3c4bb168d 0x188c5eb4baf8672 0x337e3188cde97af 0x1d22586c6311619))) (q (q (w 0xb7461947498976 0x282620d8a089867 0x330a07fc11501fd 0x47c6874cc381de) (w 0x219631588649a1f 0x2c72526c6231499 0xbec4f24b1d897a 0x1cfe318873e93cb)) (q (w 0x2e12489c4b91225 0x12e45d54b858c62 0x1d2e16c874a9757 0x134a690c2d913cd) (w 0x12f467244d38c62 0x2c1e3158b0699cb 0x143a393c6230e4d 0x18945a6450f8c62)))) (q (q (q (w 0x2e9e25c8ba6969b 0x182266fc4b719bd 0x18a461946098c56 0x306e0038c1a9867) (w 0x294239fc4b70e7d 0x12f45424a518976 0x2b7e25e8ade950b 0x1d2a49fc08d127d)) (q (w 0x18a46904d238c52 0x28e625c8a389a43 0x2a9257ec4bd15f9 0x1a41c94aa58c56) (w 0x349625a830b076a 0x43267fc35f19fd 0xfd45f24d278052 0x34a623c847097cb))) (q (q (w 0x2b5a695c4e109f1 0xd7c6124ad78006 0x20041da8768984b 0x1d3c1da878e9a5b) (w 0x15c0d481969a5f 0x9ec08741a98a8a 0x34ce18584fa9a63 0x2a1269ac37b06cd)) (q (w 0xb246554d37869a 0x209269dc2f31a73 0x315a69ec8010616 0x14011827d0bc2) (w 0x34fe070867a98af 0x18e26a0c8430641 0x14c5214d4380ae 0x351e1798d069a8b))))) (q (q (q (q (w 0x7546a381a71955 0x20e26a4cd07192a 0x42a6a5c8250a1a 0x9cc6a34d4d81c6) (w 0x1372139cc951a92 0x27ee51284db13f6 0x1db26a3c4810eb5 0x215a139c2e104e6)) (q (w 0x15c0c842e1874e 0x147242bc54b0a92 0x22418b451d965a 0x353e03d810c9a93) (w 0x35463ae83b70fe9 0x434085827b13a9 0x27566488c950102 0x49405e828f04f9))) (q (q (w 0x73c00480cf0cf6 0x275464a890d010e 0x9cc648820303fa 0x244e1fa8912921b) (w 0x246a9c0d10219 0x1f8a6abc8b11aab 0xd1c06a80ef1226 0x2fe44fe89010606)) (q (w 0x353c3ab83b70fc2 0x24343f68d57019e 0xb6416f85e113aa 0x24361d38c91192a) (w 0x15e2489c08b12ed 0x327a4eac54b18be 0x22c264fc10d04f6 0x143441a4d579986)))) (q (q (q (w 0x14344154d599042 0x26740044d5b903a 0x42c64f80cf01a2 0x9f264fc9bf021a) (w 0x73c067867b017a 0x325414e8c9f1162 0x9f20e7cc9104e6 0x1d0264fc14101a2)) (q (w 0x9cc0ef82df0c3a 0x29243f342df921a 0x9fc28682de8e83 0x32442f181cf0e82) (w 0xb7e16c8c9504e6 0xb7c3f781fd191d 0xb642ee81cf02c2 0x73e6488273192a))) (q (q (w 0xb6600183630c71 0x2e1216fc0cf021d 0xd3423147418aaa 0x2e161a68540921b) (w 0x341a64ac3a70dd9 0x73c1398c911206 0x9ce0c181d4839f 0x2821c4c38900b9)) (q (w 0x73c3b8490380fe 0x16641cc85489923 0x357615a8caa9a0f 0x16e44174d5f85e6) (w 0x121c4064d619066 0x26b41d24d638f3a 0x14342f849ad8116 0x187c30e8b829acb))))))))) (q (q (q (q (q (q (q (q (w 0xad415989b69707 0x4f413e4d6785e6 0x347438589f89ad3 0x35ae10681d88e17) (w 0x35b615882bf16d5 0x187c24388af0d19 0x6bc2a548af87ea 0xfb469441af93aa)) (q (w 0x188c39a868c9adf 0x35ce1018a889ae3 0x35ca6bac0f71485 0x8d41354d778316) (w 0x21d435883949af3 0x73c2bb87709af7 0xe8c0a38cc09afb 0x35c425e877506be))) (q (q (w 0x26043b982f31afa 0x1e042dc85f304fe 0x178c2ef84770ede 0x119423487830c46) (w 0x1dfa0a3c479073a 0x51c3bd850d14d2 0xccc25e8775148a 0x179c26a843b0e5a)) (q (w 0x23720a3c50b0c0a 0x161c3b787150262 0x14342aa867b03de 0x1db43bf80090e9a) (w 0xd8402f808900fa 0xe8c5fc8a6908d2 0x188c302877b16f6 0x1dd4522877d0c3e)))) (q (q (q (w 0x177c3c0461f897a 0x289a304c6090e2b 0xe9c49b84dd028e 0x51e31185870b12) (w 0x2941798a610745 0x1d343b9807d07aa 0x51c0ef81ef03da 0x1cec39c8649109e)) (q (w 0x155449b84790c12 0x23764638a268e5b 0x5b429f834713fa 0x2340a381df03b2) (w 0x1db43798649109e 0x1cb4399873b0e72 0x155449b84790c12 0x237449b41478efa))) (q (q (w 0x51c2ed87828c13 0xc545228b4f0efe 0x124c24a83010f0a 0x24dc3048a270922) (w 0xc5626e8936828f 0xccc19f861f0f05 0xc040a38315140e 0x12543c284930922)) (q (w 0x24dc46e8a27126e 0x3cc5468476828f 0x51e0a38a2e862b 0x18263fb81310f79) (w 0x187e0bb8c2110fd 0x4c429d86f5038d 0x1ee43ea84e105c6 0x73c30f46f58fb6))))) (q (q (q (q (w 0x34dc3e8461f8dea 0x1bd63eb87db0faa 0x147a396c1cf1395 0xd34401473b8dde) (w 0x85c66448dd8fea 0x9a2530cb011397 0x13840988cf713be 0x1bba4efc23505c6)) (q (w 0x55428f83710816 0x15042d785ab0652 0x277c0e184f909fa 0x1ba446784e102ee) (w 0x19f44b686810df2 0xb8c098823504d2 0x49c0b681d48cfb 0x1ee40bb87c48d03))) (q (q (w 0x277e089874c8ddf 0x30c2546c62d10bd 0x65c0ec4c21839e 0x330600180251863) (w 0x229e0e288a70721 0x208a617cc2f0cb5 0x166a69bc7c90262 0x18943104d7f87ae)) (q (w 0x73c42c4d81839e 0x360e011810890b3 0x4726c2c23304dd 0x24620a7c14f04aa) (w 0x30a245bc8b70ba2 0xd3440e4c2987ea 0x361e1c983910616 0x20f64f9883d0fd5)))) (q (q (q (w 0x1f144f9c1311039 0x1fa26c4c1c710fe 0x20c26c5c82d0d46 0x33da6c6c6330c5e) (w 0xa1c56a4d8f8aaa 0x364603d8d6a95ab 0x364e31283b71089 0x1db2345c68b08c1)) (q (w 0x6843054d9593a2 0x3666244869e9b2f 0x366e24584890d41 0x1b4a6cec3650aa1) (w 0x122c6cc46d38892 0x367e0ab851c9b33 0x368614482830c85 0x368e2c385eb0c15))) (q (q (w 0x42a6d2c0791271 0xde42b14da780f6 0x36a60c681d88ac7 0x133a6d5c6f90a79) (w 0x38c5104dad88fe 0x36c6680885c9b5f 0x1cc6d9c3610741 0x16d42a384769b6b)) (q (w 0xd7c54b44018802 0x158632885609b6f 0x19462aa8dab1b01 0x13725dacbb50cb5) (w 0xcd42ca4db987aa 0x7e463143359402 0x183c29b84609b77 0x36f605b80d28a6f)))))) (q (q (q (q (q (w 0x4726dfc3c713c9 0xf146d64dc19b32 0x2c6c4704dad8c4a 0x37160128c069b87) (w 0x2f426e3c1cf10a9 0x102c2e44dc98902 0x2d0422684d89b97 0x27660e789d89b9b)) (q (w 0x373e05b8c3901f5 0x37460b48c971901 0x147a6b2c62b1ac9 0x374e27c84fd0652) (w 0x166449883870601 0x375e0b5859c9bab 0x376655b8dd509b5 0x124c5034ddb8436))) (q (q (w 0x4bc09489649bbb 0x18326efc16f02ea 0x5dc4f34de188fe 0x2a5409249e7839e) (w 0x24160e789049bc7 0x228a6f2c93b12ad 0x281c26e4de7940e 0x128425288d31bd3)) (q (w 0x13742528a069bd7 0x376444a44a589b6 0x173c4c54dd987a6 0x16ac6e585ae9bdb) (w 0x197c39284e31b97 0x70a6f7c63b0c86 0x159c2cc4df182de 0x37d61f284da9be7)))) (q (q (q (w 0x318a6fbc41b1ba9 0x232426c4df98e12 0x37f66cc8bdc9bf7 0x16642cd857316c1) (w 0x2d861ee8cf48ae7 0x5dc15045738ae6 0x42c037897299eb 0x29ac0ec4dff8212)) (q (w 0xc1c1d7838e94d7 0xc1e35386a106ae 0x37421abc4e10ca1 0x13842d74651840e) (w 0x380603483909ba3 0x1592701c3e313d1 0xd1c1cf44ab8956 0x381e3928dca9c0b))) (q (q (w 0x21fc704c05f0219 0x1502705c675039e 0x38362708a7f13ba 0x383e32186f11ba5) (w 0x1372708c1ed1a45 0x375626d8ab71baa 0x276a709c52b0601 0x2ebc57349db869a)) (q (w 0x385e1f088c89c2b 0x21fa70cc0d51115 0x1e7a342c1770d0a 0x1fc270dc79b0b72) (w 0x11fc40648db91b6 0xed43ff4e1d9072 0x387e26684cf0886 0x388615881a705ad))))) (q (q (q (q (w 0x6f4711c1db0ed9 0x6f60ef805f024e 0x20ca667c08b199d 0x2144e84e25878a) (w 0x38a618589989c4f 0x38ae0d981ab19d1 0x1d9a716c08b03b9 0x387e70f84cd0886)) (q (w 0x38be3ce8d2f1735 0x123441c8d2d1735 0x1d8a5cdce1f1c5e 0x322664487590766) (w 0x192a718c3b50ebd 0x110c4184e33878a 0x38d626784cd078a 0x2e0e2468bcf1705))) (q (q (w 0x166a71bc3b50fe5 0x38e61eb85290432 0x5fc71dc1ff03b1 0x38fe4c0876e9c7b) (w 0x1d6a720c9810ee5 0x4dc0ed4e43876a 0x7b44254e45840a 0x3926436858a9c8f)) (q (w 0x392e098830b10c5 0x387e70f84811c5d 0x7ac3b382870ea5 0x153a717c2ed05d6) (w 0x1a43ab4e4d86ca 0x2d1c3d64e4f8fc2 0x1ea63d487a70f66 0x39463b4847f0eb5)))) (q (q (q (w 0x118422e80b30c6d 0xe36036806b071a 0x394e0988cfb18c1 0x118272acb1b182d) (w 0x29fc32586c306da 0x1ed44154e5788fa 0x19de1b686769cb3 0x2a9a1aac04506a9)) (q (w 0x10442c54e5b865a 0x39763198e468823 0x1d3a72fc23510b1 0x34ca730c115022e) (w 0x110c2fa4d338262 0x13f2731c635050e 0x15543fd4e658616 0x21040824e678ff2))) (q (q (w 0x8d41fa85ae9cd3 0x18d408a884a9cd7 0x165c0d989429cdb 0x20b423f88069cdf) (w 0x36c06e863e9ce3 0x11d61f6847481b7 0x1e32739c3f10d35 0x15bc5604e758902)) (q (w 0x39e60b2895a9cef 0x1d5273dc1311a55 0x5dc4154e7d9a4a 0x5dc4134e7f8fba) (w 0x7bc3b44e818fb2 0x48409182209d07 0x259e4b387d88443 0x3a163fd81ef0eb1))))))) (q (q (q (q (q (q (w 0x1e54743c4e119ed 0x3a2e1e2885e9d13 0x207a746c567172d 0xed43a64e8f8616) (w 0x3a4e26787751d23 0x217a74ac0690e99 0xae43b84e979912 0x277e4ef876a9d33)) (q (w 0x3a6e3c2848d0ed5 0x200274ec48d0f39 0x34b274fc78f091a 0x3a8626884cd08fe) (w 0x3a8e419848d0f31 0x20e2635cc6b1d25 0x24cc42e4e9d9d3a 0x3a9e10a8cc89d4b))) (q (q (w 0x3aa63ba83b30efd 0x2282755c9331b61 0x134c41548a18522 0x3a92269c7671062) (w 0x1cfc3bf4ea5897e 0x2f3c4054ead8eea 0x17ba5e7c80d101e 0x1d1442787370afa)) (q (w 0x20240f787408afb 0x181423f8e511ce2 0x171e20985c68e83 0x13b4757c56710ad) (w 0xb62758c5e30596 0xecc42f4eb3934a 0x31ae63587769d6b 0x133472887411c49)))) (q (q (q (w 0x2934417474189a2 0x5dc4164e259066 0xd5c4184eb78fbe 0x20d4411882b1cb2) (w 0x20c21abc7dd1072 0x32c43d04eb99c4a 0x3aee3b388610ec6 0x14344acc85512b1)) (q (w 0x3afe64987d09d7b 0x47c10b85251285 0x22742be84ca9d83 0xefc2e3457d90ea) (w 0x217443287290772 0x171e2868855151a 0x1ddc2dc847f0af9 0x1e143c1877f0f02))) (q (q (w 0x104620885888afb 0x20c474e8e330ecd 0x7bc4368c629c67 0x269e28689a690db) (w 0x3922761c35f1501 0x15546714e498a1a 0x3b163b487610ec6 0x20bc4138d6118b5)) (q (w 0x32be2aa8cae98b7 0x208440e85b918a9 0x27e262ac81f104a 0x17843c04ec7878a) (w 0x26ae27089aa9d93 0x2e6a765c4e10ef9 0x3a8a766c8550d9e 0x217442f8ebb078a))))) (q (q (q (q (w 0x179c22188550e52 0x11cc4bf84769d47 0xd745778b3c92ff 0x12fc7554aef85fe) (w 0xbcc16489469d57 0x1c647614ebb858a 0x6dc7558ecd1d87 0x3244767c9df09da)) (q (w 0x17842f185dd1d76 0x277c74d8e929da3 0x20da769c8550d9e 0x3adc41688251c1a) (w 0x386c59e848d068e 0x142c29885ef05fa 0x3a741d389e5158e 0x217442f872908f2))) (q (q (w 0x340442a8ed31d56 0x3244563c9df097e 0x3b442ee8ebb1306 0x1e6270dc5e10bc6) (w 0x23b2755c74f078a 0x2a0c7554ebb81c6 0x3a2c4194ed190be 0x3404745ced10ed2)) (q (w 0x1fea768c9df097e 0x34941818009172a 0x315421b8ec5134e 0x192435788e511b2) (w 0x34043108a7f0e8a 0x32440db8357097e 0x31c06889bb13aa 0x26fc0ac827d0bba)))) (q (q (q (w 0x93416481df0bc6 0x34fc16282f31612 0x2e562f08e1b036e 0x1dfc32489a70e99) (w 0x17743108e330ef6 0x2e544ef8e1b0bc6 0x1bc6134b959922 0x2e4e0378b92984f)) (q (w 0x219257fc0d115fd 0x36bc0044c558b72 0x2e5470dcaff1a7e 0x1e2c45787d09c67) (w 0x3ab40e787df0fb6 0x42c499863901aa 0x240378c271726 0x95c1ab827d019e))) (q (q (w 0x86c16a89bb13aa 0xbcc6808149041e 0x260c2ee85e3137e 0x2e5457f85e11c66) (w 0x1c5a0a4c4bf036e 0x260e57f88af984e 0x274051833d006d 0x42c0248aed067b)) (q (w 0x2b1a576c00900de 0x522563c2911d9e 0x178c5634b939a72 0xa4c2f08b931922) (w 0x2fa47684ac78292 0xa3c5638771039e 0x2b1e0a482910526 0x178c70d86ab12ad)))))) (q (q (q (q (q (w 0x52414882930436 0x1f47564b93958e 0x19ec077810d1266 0x2e4c5f48c91019e) (w 0x34041478291158e 0x2bb40a48293097e 0xa3c1488ac715fe 0x1a43ff41498292)) (q (w 0x20c08742938ece 0x6d60da8388958f 0xa8a1c4c1b71079 0x73c15242a3839e) (w 0xa860e782a0854b 0x21fa388c1cf0e21 0x12f4630483d839e 0x2bb625d8c9c90ff))) (q (q (w 0x37225c9c6331b75 0x9462b4b958966 0x1b4e25b86d298af 0x36b2630c62b19c5) (w 0x73c3424c9d8966 0x269e31589a68d0b 0x1a2a671c0ed1a21 0xb8c3d2468b839e)) (q (w 0xa9e0e782a68f4b 0x1b5a688c1cf1b11 0x12e46c346d78c62 0x2b5616d8ad48973) (w 0x38d25dac1cf1769 0x12cc35c4d39896a 0x12f625e8e4a8967 0x119a35cc1cf15d5)))) (q (q (q (w 0x47c6514467839e 0x328e25d8d7a95d7 0xe3225ac4b51735 0x188c208438d8976) (w 0x2d2e3198b4a8823 0x1b4a5cdc1cf1af1 0x189c6f046d38c5a 0x12ee25d8cf29af3)) (q (w 0x2aca679c1cf19e9 0x18bc56a45cd8b9a 0x211631288449567 0x12f22b9c2130ae5) (w 0xb8c72944bd85c6 0x2bbe5948aee95ab 0x1b22183c4b7060d 0xbf466d44b780a2))) (q (q (w 0xbcc159894699b7 0x33d615a8cab056a 0x27ac3d04d7b8292 0x35826c3c7fb0fee) (w 0x134c306860f195e 0x20c462d881e89a7 0x105c17f8b5298b7 0x275220bc94d0806)) (q (w 0x178c27682b5055a 0x134c5d2883696a7 0x1b445e786b511ca 0x340474587410d9e) (w 0x12fc4998109018e 0x20bc4d3883489a7 0x2f3c49183f50eca 0x1b5432489331d16))))) (q (q (q (q (w 0x178c25f8d010e82 0x3a2c3a08bcf14ea 0x12fc4998d7b1a02 0x134e6bd84d301aa) (w 0x19ec01184b70011 0x1d0607a810b0212 0xadc3a089df09a5 0x37fa269c5dd0292)) (q (w 0x134c53acaff11f6 0x183c41b44d38292 0x153c5e785530966 0x63c02888e51d9a) (w 0x13344b886d10106 0x42401180c71a02 0x2d4c25f89330216 0x17740a48d7b09a6))) (q (q (w 0x5243a082b713be 0x5262f0814914ea 0x21cc75583c51a8d 0x522269c85d10be) (w 0x3a243cb46d18572 0x143436b48738f36 0x1f543ee875503de 0x73c2f186d78fb2)) (q (w 0x269c3aa4a7589a6 0x19243ec87d50fba 0x133442e86d5039e 0x232c2ba83fa8dab) (w 0x1b5c0e7885f1912 0x178c36a847908e2 0x73c42e43fb94ea 0x11cc1af8e968dab)))) (q (q (q (w 0x73c26986d508f2 0x6dc75885e30dae 0x35a400446d58292 0x29d407980ef049a) (w 0x33e42a848cb8242 0x26fc126827d027a 0x26dc53a413d8242 0xb1c17982cd0da2)) (q (w 0x12fc68081490596 0x3bc56d88ca94eb 0x1b4410a83fb01e6 0x29d416582f3059a) (w 0xb2c16381250292 0x8544ef43fb8292 0x232e09282f3059a 0xb1c1658d0107f6))) (q (q (w 0x277a1fdc149097e 0x246c1fd4a75859a 0x34409e43fb8292 0x134c54080ef19f2) (w 0x1b5436b899d039e 0x6dc4df82150bc6 0x26ec0928149059a 0xbcc36883fb0596)) (q (w 0xb1c0db84bf1a02 0xb2c16388cb0292 0x5241658cab0292 0x4f62ee8149115a) (w 0x4920a4c2151a05 0x134e16583fb9142 0x4f2368cc270011 0x2b345ca413d8bc2)))))))) (q (q (q (q (q (q (q (w 0x20344d388088dab 0x204a36bc8050eb6 0x1c25b48ad8aaa 0x232e285859c896f) (w 0x1dda4d3c13d0ef1 0x6fc27c4adb98fe 0x21fa0dfc4e10a7a 0x7bc3b04b538d5e)) (q (w 0x21525d2c1771d02 0x1c2437186f3037e 0x6fe286855518c2 0x1bce3bd877f0efa) (w 0xc0438583a7156d 0x1bcc4188d631056 0x27064b989c0979f 0x2f3c4ea8ab1031e))) (q (q (w 0x2f3e662857909da 0x20a40d78eb31381 0x2adc1d383eb0e16 0x20bc4058301090e) (w 0x28942768bcf0f36 0x1e143a08cc503be 0x269c17982b5056e 0x27ea0d7c5e31aba)) (q (w 0x35c2385ca2507d6 0x2b2c00449c19922 0x13645188453083e 0x27064e087849597) (w 0x20a46c088cf1079 0x27043ed8837105e 0x11e4081810b00be 0x9f41ab80d11596)))) (q (q (q (w 0xb5469f824d10ae 0x6ac11081590af2 0x28941798b0903be 0x6dc27681af134e) (w 0x6dc37983568207 0x35c46658a4c8de7 0x1bcc4e0c967039e 0xd5c4d3810304fe)) (q (w 0x1bce3c281af036e 0x24d44ab81a70a95 0x266a565ccc513f6 0x2fac5654b0981a2) (w 0x13b40d789a70de6 0x1f5a148c1030522 0x27e20dfc7d5037e 0x192421d877d19b2))) (q (q (w 0x6fc0e78d8110b6 0x3a0a0dfc7850b72 0x1dfc1ab81bf1382 0x19ec42941bf836e) (w 0x152a379c10b0212 0x125c4ab81a70366 0x6fc5bc870b1462 0x13b40d789a70522)) (q (w 0x40e3c0810304fe 0x16e43b88adb0ed5 0x293a0dfc785035f 0x358c3ee83f5039e) (w 0xa460df8839101a 0xa42429c1cf1599 0x178c081429181aa 0x5246478d668207))))) (q (q (q (q (w 0x6ba4e0c103056a 0xbcc0d58125058a 0x3643cf41af8292 0x3adc1628bb50f3f) (w 0x6bc3ef880f024a 0x40c4e0814906ae 0x6be0db82f30356 0x3182565c4ed10ad)) (q (w 0x20a46c085550c92 0x1f6c41b882f1042 0x6dc5658357035e 0x6ac2bc81df1382) (w 0x6be4d38a2505e6 0xd5e3e884870f15 0x1f741fa885317a1 0x6ba429c80d1ac6))) (q (q (w 0x40c57f88af0bc6 0x24148867a835f 0xb240d8833d00de 0xa3c1788aff024a) (w 0x40c4e08149035e 0x40e08189830f02 0xfea0d7c04d011d 0x20e2148c2f30356)) (q (w 0x6fc178c79d10a6 0x34462b810c837f 0xa4416281be867b 0xa463c0810319ea) (w 0x1e0409282c9037d 0x40c67a88a1051e 0xc5400441bf8522 0x11ba148cab70806)))) (q (q (q (w 0x13640288315882a 0x287c07984910216 0x14423743fb8012 0x105400480f30216) (w 0x287a237c4d908a6 0xfec14844918922 0x24ba148c6e5067a 0x49410881b30bc6)) (q (w 0x33d40df8291051e 0x40e4d381031142 0x6fe4ac8a4d1a95 0x205c40d89331ae1) (w 0x21a459e428f9032 0x26fc42b429189b6 0x177408143fb823e 0x8bc030812a8207))) (q (q (w 0x20f42ac8c2f0472 0xfec409817713ce 0x1c244678c610aa6 0x2154310875d1022) (w 0x4940e781490bc6 0x206440b88150fa6 0xbcc0ef813d036e 0x15d46258a328257)) (q (w 0x136c1cc8a2a827b 0x154475986170012 0x178c462813d07f6 0xae44dd833d137e) (w 0x1eac3c7413d8596 0xc2c40242398fe6 0x1dda2acc4371a3e 0x13743be877b192a)))))) (q (q (q (q (q (w 0x6bc08445758876 0x15d42ac41af821a 0xfec11c81af018e 0x1c2c51884790c2e) (w 0x52416681b7027a 0xae419e8a250bc6 0x1b9446a888a8473 0x1abc11c83fb892a)) (q (w 0x29fc31088d90d86 0xcf474c81cf0e8a 0xb1c15c82cb0256 0x37e43fe42398206) (w 0xbcc0ef813d10aa 0x1f6c0e781490eca 0xae42f1882f1ab2 0x6dc19e823907f6))) (q (q (w 0xae4165812b144a 0x40c5808103058e 0xb1c26981031236 0x27ea081c5dd0206) (w 0x326a095c4dd175a 0x15546c781e9110a 0x5261db887e827b 0x1d9c41182930ffe)) (q (w 0x40e2f0810283d3 0x29b2095ca250255 0x275211cc4dd13e2 0x36440243fb8366) (w 0x125426d44d38f2a 0x1d96101876c8aeb 0x16e4630870d0f41 0x205440988110aaa)))) (q (q (q (w 0x3892386c81b102e 0x20423d5c781037e 0x206c40b881518aa 0x215e22187d290a7) (w 0x356211dc0010475 0x1e020dfc959037e 0x1dec43287850b72 0x1a343c248858efe)) (q (w 0x11e44e0c781134f 0x1ccc2c583a709ae 0x73c28688550e12 0x2e0c3c549f18876) (w 0x1f6c3ec87d30eaa 0x1de2536c1cf0fbe 0x2b2e58f8a6d1d46 0xbc466f8b790ffd))) (q (q (w 0x1b3c41888351d3a 0xbc63ee81cf10aa 0x20b44128d3d10c5 0x23ac6af4adb906e) (w 0x1c325bcc1030eda 0x1e0c6808acb13be 0x214c4ef8ea28e1b 0x277c178485394da)) (q (w 0x13b438688531032 0x3404104820303be 0x3a744fa42f18bc6 0x6fc40c88391056) (w 0x152c42a8eb90e66 0x32440d381b309da 0x50c0ea41bf9a02 0xb5413f81a7037e))))) (q (q (q (q (w 0x6fe1788a1d05e6 0x34ec0fe8203160a 0x40c3b68b79037e 0xbc6081876c837f) (w 0x27ec26e833317f1 0x2c1c63183a71b0e 0x1c3639487090a1a 0x20bc41984790d19)) (q (w 0x214e21d89f109b2 0x2154432870d1961 0x28c4372846e8e1b 0x1a3435c84791012) (w 0x20bc41987990fb2 0x1ccc45986c30e1a 0x3244104885514fe 0x178c524833d03be))) (q (q (w 0x2de40df81030eda 0x1dc219ec5e30ef6 0xcf43bd873510a6 0x178c0ef81bf1922) (w 0x80c5f5878316f2 0xb6219ec1030eda 0x1cd44e0446f810a 0x1eac21d84d908f2)) (q (w 0x2de40df87831922 0x178c19e82f304fe 0xcf650e8124837f 0x1c36450876d0416) (w 0x1c341088d090ed9 0x1db2081c103037e 0x14343bf41bf91e2 0xf0e1e1869e8e1b)))) (q (q (q (w 0x252239ac4431035 0x178408146ab8d56 0x1eae41d88148207 0x20be40f81ef0ebd) (w 0xf0a41dc3c51ca1 0x7341d043bd877a 0x1372429c54f0787 0xb1c51a49c19bb6)) (q (w 0xbc6178810313e3 0xbc24fac16d0541 0x752081c1031236 0x110c40a42f199c2) (w 0x215c3ee491b9062 0x2926240880c946b 0x36a2535c8f114d5 0xecc43f4a6d80e2))) (q (q (w 0x34043a0857c9597 0x15f60818ca7097e 0x19ea5bcc103194d 0x1e8c4424b8381da) (w 0x12fc68081030afa 0x240408cbc8afb 0x33c671827c910b 0x2e0c4424bad8486)) (q (w 0x1e042dc87a0910b 0x1ca43bf87850ef6 0x1e8625f8d0110aa 0x1e822bec8850af9) (w 0x17842be8771039e 0x43403d89de8afb 0x2f7442547a19a7e 0x35e25e7c85d1b32))))))) (q (q (q (q (q (q (w 0xb62449c47f1126 0x1204259407380e6 0x315608187729897 0x2de25c1cb830011) (w 0x43a442cc91110a 0x315e47d8b7980de 0x31544428e470ed9 0x323e161876a98ff)) (q (w 0x31542be8c7f022a 0x28843a64c558efe 0x31fc64ac773022e 0x19ec0044c9b8206) (w 0x1daa64dcc9b1957 0x31fc657c11501c6 0x32f664d81030ee6 0x25ac0e386450545))) (q (q (w 0x9fc1d986750c9a 0x7b475e8e490cb6 0x1e52322c05f022e 0x434322800901c2) (w 0x32f44c6811501aa 0x1dcc63f876d0886 0x40c4428c551936 0x2e2442546458efe)) (q (w 0x219414584130d42 0x6346ce496b9d7a 0x1e3436a87e2931b 0xefc4b546d58f9a) (w 0x110c546885d0772 0x2a6c2d084328773 0x1d5c03f83a30606 0x3ad451e83a70fc2)))) (q (q (q (w 0x1b3c43285c7151a 0x1b9c43a86bd10aa 0x1dec1dc8d0b0e8a 0x22142be86050206) (w 0x90c15843b98c8a 0x39d43f1457d8316 0x11c2432c85d0b8f 0x23d40044885893a)) (q (w 0x1dca4b5c6450cf6 0x24343f04c55995e 0x1e82486c7e90fc6 0x1e8662a8009016e) (w 0x40c32283b912d6 0x24021dcc7830efe 0x34943d44645819e 0x1ad43ab808311a2))) (q (q (w 0x315c08788ff0d52 0x312c26680c70d9e 0x1fb43f380070902 0x11fc447496b8fc6) (w 0x20c08780c70966 0xd346724c4b853a 0x312c3f08c7d076a 0x312e6d7875707ea)) (q (w 0x223c1a3847f0c9d 0x63c2a585510aa6 0x312c3f44551853a 0x110c4b5878d0aa2) (w 0x13b43f687e307ea 0x133447187a88aa3 0x36c2327c4bf0e1e 0x12fc476864f05ba))))) (q (q (q (q (w 0x2e9c04188768c9f 0x1d2435e83a70f1e 0xb742218875151a 0x12043c387950f36) (w 0x178432787770f0f 0x1edc259464f91ea 0x2e9c3c044b38f66 0x23641d383a30606)) (q (w 0x12cc16e8745151a 0x20c08780c71a02 0xd3451f44b3897e 0x1ebc3d387510616) (w 0x12fc16e87ad0e1e 0x1b3c1618ea08e1f 0x8045ea475190aa 0x12cc49580571c4e))) (q (q (w 0x154432780830c72 0x12ce1dc81030bc2 0x3352387c70f0ea1 0x20449582bb13a2) (w 0x36bc259870f0312 0x17842a8864f1a02 0x12ce25f83b90206 0x347c491830b0ff9)) (q (w 0x1b3c35a8435086e 0x26a40878c6b018e 0x12cc0c789a51d66 0x193c6808daf09da) (w 0xee408185e10aa2 0x1e12259c777097e 0x15c5c345518db2 0x1c60388d6a8c9f)))) (q (q (q (w 0x32aa35ac3f51ba1 0x15f400444b38966 0x1c3e42a895c8afb 0x2f5c2f78513179d) (w 0x1a443a2884f0b72 0xd1c543475190aa 0x2e9c70683031a7a 0x3adc41b8e71104a)) (q (w 0x1dd23d3c8750d7a 0x174c562877b168e 0x1af43c08ba70606 0x21d454683a708f2) (w 0x110c36c885d0f4e 0xee42598c910eda 0x150422d8bb48f4f 0x20dc738882509c2))) (q (q (w 0x29fc4ee87df1d6e 0x299222dc85d0db2 0x10dc21a8311064a 0x13b44d2810e8f53) (w 0x347c3d488208f5b 0x1ea406387ac8f53 0x217454686bd08fa 0x1e9c221803b10ea)) (q (w 0x23f23d3c4b31922 0x1af423e87a9018e 0xec43a885d151a 0x1e9c2598c910886) (w 0x1e9e0f5883c8077 0xc0201dc5e10075 0x1b0444447a9957a 0x213c23c83a71366)))))) (q (q (q (q (q (w 0x1b063a2885d151a 0xc9431e86530199 0x5668f8ba7002a 0x54066c0a90011) (w 0xec329c25f0f02 0x1344266847d08f6 0x21d435e88550d9e 0x1eb608184b30f46)) (q (w 0x1e9e3be87a70e99 0x1eb62f084430f59 0x3abc3d7c1a71351 0x1f7c2dc88928f67) (w 0x1bd23dbc1cf0fb6 0x33c08787cf00be 0x1bd60e780090c8a 0xe7417d837f1401))) (q (q (w 0x11f4329437f958a 0x217442f86bd08f6 0x1eb422186f510ea 0x2a12329c4b30076) (w 0x33c08787cf00be 0x159c2a483470c8a 0x1edc3ea80090fb6 0x1bd622184ed039e)) (q (w 0x245d386451a79 0x21d436c86bd106e 0x1eb432986f50886 0x19161dc84b30076) (w 0x81c09b8d0703b5 0x174c092836710ef 0x224e2b3854919ce 0x194c37a86c10c89)))) (q (q (q (w 0x1eb401d84b30886 0xf243d4403b8772 0x178401d44b385fe 0xe7418587f28077) (w 0x16542858c5309ee 0x14f41a38553100a 0xe9c0bb84e11c1a 0x217c40386e713ba)) (q (w 0x203c360874514fe 0x1f440e788050ea2 0x752322c4431016 0x3042329c207026e) (w 0xec3bb456b8ad6 0x35c42248dfc8077 0x1a443a88d2317ae 0x13ea224c1cf10aa))) (q (q (w 0x1d0401d46f5864a 0x1eb669e84328e83 0x17bc305850b1689 0x23b64e7812491c7) (w 0x1fa2491c5b9165d 0x185c6e1492b9356 0x1dec224878092d7 0x1db43b987710f0a)) (q (w 0x212a224c1030e82 0xcb46cd86431b2e 0x1ccc145828d0bde 0x217442f8a4d0e52) (w 0x324451fc5b910aa 0x49c37a8d98950b 0x5b40b981d5023a 0x181c2f583470a7e))))) (q (q (q (q (w 0xbac4718473051a 0x277423c83a717ae 0x1a4439487330dce 0x29fc42e885f03be) (w 0x20a469188550e8a 0x324454287db1042 0xbac14684aa8a7f 0x150429d85bd02e6)) (q (w 0x11cc1f6834716ce 0x277423c837308e2 0x217442f84e10d22 0x1f7c416885514fe) (w 0x324429f8825106e 0xd94655453f8af6 0x1f7c491847908e6 0x1e022f5c1cf0fb6))) (q (q (w 0x1dcc29f85eb147e 0xfb41af87ac8deb 0x1af423c847108e6 0x17ac37a887510ba) (w 0x1d0422487730a7e 0x110c08183b90076 0x1e044d5877c8893 0xec42e84790ef6)) (q (w 0x29fc4ee8745127a 0xee422484ed0f66 0x110c08187410f46 0x23f448083688a7f) (w 0x1bd63a08c908bd7 0x1d063f3892b0fd9 0xfb421a80c70bd5 0x11e423884730ba6)))) (q (q (q (w 0x21d4360885d0d7a 0x14fc22484430dea 0x1f8201dc03b0772 0x178401d444998fa) (w 0x14fe4c5839c8077 0xec07888f90075 0x202c3a8880e8bd7 0x110c22d87e3100a)) (q (w 0x40c2f587a30eda 0x1edc36c8ada88b7 0x1542f587770c72 0x116c02681dd024e) (w 0x1f4222dc03b00a6 0x116a360c1cf0f6e 0x384752445b8886 0x17ac22d80090d82))) (q (q (w 0x1e3222dc4430076 0x116a37ac7f1091a 0x23e222dc03b11ae 0xec276845b133a) (w 0x1d4436085508ea3 0x242a2a8c4430eee 0x116c2a884ed133a 0x1b8c611445b8076)) (q (w 0x119c09386cf17da 0x1c40ee84e1099a 0x1f543ed87d71d7e 0x15425f81cf0f46) (w 0x387a233c053009a 0x1ddc3c3807113fa 0x3ec02980550772 0x1b3c1d3803b0bd6)))))))))) (q (q (q (q (q (q (w 0x219442a885d10be 0xee401d80fb08ce 0xec45d81030bd6 0x119e1a687f680e3) (w 0x1e2a038c44300e1 0x73c3ed87d117ca 0x39b4439876c8aa3 0x210c0ef8553011a)) (q (w 0x314c190859b0b2a 0x543cd437f86fe 0x2194322848108f6 0x38dc3ad401586e6) (w 0x65c6c88e1f0c8b 0xdfc00a876d190a 0x1af44ee8ebf074e 0x29fc42e885f0d9e))) (q (q (w 0x1544432885510ea 0xee412f80e1097e 0x2a4003845b01aa 0x17ac01d80710886) (w 0x96413e40158206 0x21dc49781cb024a 0x2dc449837d1562 0x15246088009017a)) (q (w 0x159c4d487b3133a 0x116c276803b002a 0xea00ac5eb0772 0xec077801511aa) (w 0x13431c4015802a 0x3a1c3f6403b80aa 0x1c63f487e70f9a 0x521bfc25905a5)))) (q (q (q (w 0x45c3a640158bc2 0x19ec64a800888b7 0x17ae00a81030aa3 0x1b52360cc550011) (w 0x1b563f687e307ea 0x1d3c3a4807d0f1d 0x45c3c8879b0f2a 0x38408686d5022a)) (q (w 0x23ec3608443016e 0x23ec3d18103002a 0x1b562f085eb0206 0x1b5437286c10aa1) (w 0x2e122a8c103002a 0x44c3ab46c189c2 0x17aa089ce610f1a 0x154400a81030f42))) (q (q (w 0x39ca2a8c783002b 0xf5c6da45eb87f2 0xd7c5b88a448dab 0x3444cd8a2e8dc7) (w 0xbec2b68aba8ea3 0x1c07c86c88f0f 0x1e6e0ec876c8d93 0x2e723d0c1770549)) (q (w 0x3cc33047a381de 0x19843a887168cc3 0x1c5e5138a2f028e 0xac23a8c18b0439) (w 0x29cc23947ad84f2 0x1f6e67e87b786c2 0x1df2405c0831719 0x62c3b6482193f2))))) (q (q (q (q (w 0x20de0ef8e229053 0x234a432c3610d91 0x21ce1e983c70b9a 0x220a43bc8c7126d) (w 0x4443a648938262 0xbfc1fe8a569177 0x238e0a384da91ab 0x43a45dc8bb0ed5)) (q (w 0xe6c53988fd9872 0x2cc2491cac506d6 0x58c01a492b81e6 0x17201ac59b068a) (w 0x58e04f80a5035a 0x1db20d6c4011731 0x56c179440197f2 0x238e47189369357))) (q (q (w 0x1d424fccb930ec1 0x152c2ca8165034a 0x136449b47518b32 0x2a160c48878947f) (w 0x238a543cde505e5 0x1e8c4f0487790ee 0x114c20a841d17f6 0xf3438b8a3f0bbe)) (q (w 0x289c4718937145e 0x10943c049e1828e 0x109638b8e3f0ee2 0x2f3406980290a11) (w 0xe641cb8a87021a 0x2fdc3d1846d01ce 0x28fc2f28453082a 0xf4c0a38a270e2e)))) (q (q (q (w 0x238c49b8a2f079a 0x10943b7439789de 0x278438b83970ee6 0x42a1cbc7850f06) (w 0xe5c07a84730732 0x238c5178147144e 0x234c20e84d8872f 0xf1c1e98397142e)) (q (w 0x238c49b8147145e 0x28bc43b8c4e828f 0x23520a3c147144e 0x33240924397941e) (w 0x259238bca1d084b 0x42a43bc17502de 0xff455c48d5934a 0x289c1af84e9153e))) (q (q (w 0xf341e983c7028e 0xff64718937145e 0x2682274c089021d 0x2fc400480890636) (w 0x2c542768a0f0cc2 0x51c1fe8a2706be 0x28bc1e683d3078e 0x13621fec8e3126e)) (q (w 0x289c24a88d316fa 0x238c0a383fd145e 0x39043dd4147926e 0x18ac311883287fb) (w 0x1e7e3cf880e8cc3 0x238e31186251061 0xbaa49bc1690249 0x51c69149a5839e)))))) (q (q (q (q (q (w 0x289e0a38acc93c3 0x28be0a380d90d15 0x1c842e24a3f869a 0x2a7e100876c951b) (w 0x12b617d82fd0959 0x49222dc45b0ef1 0x38043b44ab99396 0x2aee0a388011a5a)) (q (w 0x19c60a381310ce1 0xe061c083871401 0x26ea55ec3e109b9 0x51c6e34acd834e) (w 0x1986330883895b7 0x3322456c8ad1029 0x2c5609282038406 0x2022597c55513b5))) (q (q (w 0x2fa2598c7f30766 0x1d7c5c3c2c51d4e 0x2e761a68a5e971b 0x2f363f0862f0ffd) (w 0x2f3e406862f0fc5 0x245e48b8d8d0fd5 0x2c6a5eac20d03b5 0xa2c31d4be58ace)) (q (w 0x2fde088875a97d3 0xba2608c45b0ee5 0x18d43f54c2383da 0x38fc1774c4b8c62) (w 0x31567538124989f 0x198262bc6230f05 0x4c43a9466191c6 0x22b440d47538ebe)))) (q (q (q (w 0x207c09887c6915b 0x1d160a3874498fb 0x215263fc2db0ee5 0x51c5274855828e) (w 0x32562948594949f 0x10ca4f5c9eb0ffd 0x51c2684433828e 0x13360a384cc89a3)) (q (w 0x117a230c14708c1 0x51c22e445f828e 0x133e0a384ce88bb 0x10da265c1470995) (w 0x51c21c4437828e 0x10d60a384348873 0xe42231c14708c5 0x51c1c94391828e))) (q (q (w 0xe3e0a3838e8727 0x21721cac1470729 0x51c51e485d828e 0x29360a38a4c947b) (w 0x2b8a545c1471515 0x51c42d4ae3828e 0x1c9e0a3872690b7 0x29fa32dc1470cb5)) (q (w 0x51c43a4a7f828e 0x18860a3862090eb 0xa9a591c1471645 0x51c05742a7828e) (w 0x1ae60a386b8815f 0x2c82187c147061d 0x51c3344b21828e 0xc4e0a383128cd3))))) (q (q (q (q (w 0x348242fc14710bd 0x51c07f4c9b828e 0x2f460a38bd081ff 0x218a585c1471615) (w 0x51c5b34863828e 0x1d2e0a3874a96cf 0x229a325c1470c95 0x51c39b48a7828e)) (q (w 0x32ae0a38d708e6f 0x1a2a42cc14710b1 0x51c559468b828e 0x32be0a38d929567) (w 0x14da65ec1471b01 0x51c4f34537828e 0x21160a3884493cf 0x212a665c1471c21))) (q (q (w 0x51c706484b828e 0x30be0a38c2e99b3 0x2b523d2c1470f49 0x51c72b4ad5828e) (w 0x2ed60a38bb499c3 0x39b2671c1471d25 0x51c72e4cf5828e 0x33f60a38e5e99f3)) (q (w 0x21b2681c1471d79 0x51c147486d828e 0x15660a38558851f 0x31aa637c14718dd) (w 0x51c4ac4c6b828e 0x2a0e0a38a8292b3 0x52081c1470205 0x51c4864015828e)))) (q (q (w 0xee60a383b8921b 0x2e8a683c1471d69 0x51c7244ba3828e 0x1c3e0a3870e9a13) (w 0x118a0a3c1470aa1 0x19c532455181aa 0x1bb41ca83ad00c6 0x1862031c30b069a)) (q (w 0x17f45c740678bf2 0x2a621d6c3d3140e 0x18a43c24b8f9582 0x1af421b4d0b8ee6) (w 0x348e185877a9a43 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(10,74961887142613322904313953),(12,130868802688602808906743815),(25,954875282531164297),(26,596757224603021240072737521798),(29,1035941724151701638),(49,826976288808747867348331462673),(51,1139547610761887961),(56,7342831510231565632045059540516911),(57,1058472370161983627),(87,103375628089504463544025158),(95,133055739748507),(97,604181238061297200779339464850),(98,990908476791406732),(102,9262120979),(109,1824007880823758854),(116,1094495670428213395),(126,47189460052425859838996917693020610586),(127,37782510927659966860230685),(129,136352395354240),(137,864776900026572833),(142,222104838832168),(149,9150639026582431858895),(150,13208413748962376736809),(158,4237642543515028428393852329292736487647207468),(163,9150620989088540393569),(164,12322934004626023915534),(167,1819518574713471015),(174,8560329705973257412745),(177,62871669594184056575180936),(181,1049453074198962316),(190,32038452888361113923944458),(205,32038452901873012317683722),(207,1058448728716075162),(209,15680218877804174196748),(212,130305752514731),(214,604188190085763268651303256211),(215,927837190817448070),(218,130302598029450),(222,3288653839),(223,106114953125934),(231,516155),(244,827018908129880225243970019375),(253,33851841631294956146851856),(257,136902151102633),(272,1080963428250927248),(273,1080969475564880016),(274,8634112159971199967296),(284,8301971678660090011788),(285,17531416866987303042629638),(286,34456525915544702910005266),(290,1094477526070542490),(297,869290946491195534),(313,1058442681200779430),(327,623996742129880823407181561918),(328,8929237562552559018196),(329,9150512881256066572303),(336,172627285393450),(337,172627285393434),(338,172627285327898),(339,576493191252230170),(364,1058472370161959051),(367,100615649910926),(368,1058466873409658961),(376,8633913992795529773222),(380,186372858675272),(387,67797402372312750923445173886997069834),(391,12322888955985366491143),(393,103375185313602399072010312),(394,8117553800061904306330),(395,1085481323139809415),(398,569514685130430389350961315975),(410,9150670557827942711495),(411,936858133631975564),(414,106114684649640),(417,109413622014098),(420,27506161805062804009533446),(426,12175328513094859710491),(427,8043618171438351753274),(443,579421832554398342737652990090),(447,864793395453067420),(448,9150670554528803823816),(452,1080969473349263407),(454,963221926042033300959301853199),(455,1504246261309063238),(456,1504246261309063182),(457,1504246261309030414),(458,1504245711217672206),(459,73450877631245545411035336),(470,9187564039927175438539),(476,74962256289190918019350625),(478,1824019977129828369),(481,7674777890848593273003),(488,116562259992721),(493,123709286916241),(507,3357681263619953197062),(509,9298240007368083259562),(510,1116998272918487097),(512,114363102445614),(514,12214345791),(520,911161652310523858267926855728),(523,73148646149313139567640714),(530,1121502422168371372),(533,91277847263391892178780174),(535,34760454700612563551961138),(537,188022394601542),(538,188022394601494),(539,188022394503190),(540,188021991850006),(548,1035941176878358592),(552,136354476007629),(557,123154966519841),(558,1558296054712647754),(559,1558296054712647706),(560,1558296054712582170),(561,1558295504352788506),(563,8486430074260350001227),(567,1058472370162229387),(570,990912328102002771),(584,1085491220087267537),(594,136904298856605),(596,139103053611165),(597,37480832969660159670714408),(598,1135030266232520905),(601,76473708761179823164465352),(602,7140032177226189398194074076061728),(603,8929210522808490254475),(604,100953940049925979601756174),(605,12765628834750780792858),(606,38689869460746877066993711),(613,12987084341976316444752),(614,12987084341976316444704),(615,12987084341976316379168),(616,12987084341976047943712),(617,8486484144393913065499),(628,113809789468807),(640,8892380109248801398926),(647,13577312604388663763017),(652,1058448728715903115),(653,33853797224871843798024232),(654,36271648864101102147436584),(665,1117024664621359272),(667,7708172342585058639872490431930394),(671,1085484072322023622),(680,1558330689328922698),(684,103371644061172647422713878),(687,37783101318056363772248104),(688,33853944816841031007174696),(689,37480722275694266527842348),(693,9150670557278186627245),(697,1121528812594897041),(698,139103322202320),(699,12550848575),(702,71031291808897980798419078),(736,37783396502006285545832488),(739,8043645193034236928064),(741,1139547611231781084),(742,76473524289237686672859340),(745,9335169527061703000269),(746,16443654365),(747,16645005533),(757,4243124977508542398470),(772,8486430115490425069607),(781,828762947891413043),(783,40213812287271249763470245097743179790),(784,28455206974),(795,213856219643910),(796,1035941727305842822),(797,213308745809960),(798,213310893555784),(799,222652312666118),(800,224851335921670),(801,224853617901608),(802,8043708236831950323793),(803,1896072624640409638),(804,3481969),(805,4722803382616404246560),(806,3547451),(807,114363102224523),(808,9335137971074227364009),(809,1085468127255675049),(810,3186971),(811,3514653),(813,28992077886),(814,216057524879400),(815,3187043),(816,138555110064257),(817,3187015),(818,120960977100942),(819,3186983),(820,6774587278111916776881606179225670),(821,218258695880776),(824,38689426536200734379425806),(826,3547439),(827,32039633637626512138633243),(828,205064556347464),(829,12282183827),(830,2434173912501107104681488659439663),(831,3449143),(832,96768767647783),(833,3547447),(834,3947868970543292301326),(837,3394610777814538207258),(838,1711436585998639196),(839,130307833077937),(843,3547457),(844,3285347),(845,3099395317538511470598),(846,3285353),(847,222656742391880),(848,224306009833544),(849,11806479192865622130736),(850,3187019),(852,3383631),(853,76171477306278366437310632),(855,3481935),(856,3514703),(857,3514715),(858,13651108587333000847410),(860,7708172398800220013494626989596701),(862,3514711),(864,109412029908202684592807978),(865,3416411),(868,1089991519904424075),(870,911181903773496907051444265040),(872,120406322323590),(873,12987052816778052313120),(874,1085487920612253835),(875,7464540824947335925644485429248047),(876,4612122917624927993888),(877,222659225526348),(878,12080996520),(881,8670956116774760267930),(882,14698340499),(883,3449191),(884,3481959),(886,12322906983029065515087),(887,8633913996085943459883),(889,12282183818),(890,9298023790046486437952),(892,3481963),(897,33853944816845430664527916),(898,139104060383445),(899,623996742093032377856596467912),(901,9150666048179390709904),(902,131949516365927),(903,576496490592534560),(904,1414180314733232157),(905,71032730812578761746538634),(906,1892466),(907,136902151110828),(908,14698537099),(909,35063092006408789468790858),(915,563016481660305470),(917,105565331505215),(918,3984978645767281827866),(919,36573880323514957748928556),(920,100065692762255),(922,1135030259722166361),(923,4722929496601989447742),(925,36271907132035531643879464),(927,4169401060405654708286),(928,503678055741847056802576998222240935002176),(929,1855553423610380396),(930,28186771518),(931,1053958323832209555),(932,38689869442725882091921470),(933,576496490391142432),(936,596758434229898198144056254608),(937,8486322008206566809616),(946,106114751733806),(963,1139544861915750605),(973,96768432914478),(975,9298140883638609731611),(976,1414189110826229786),(977,120960977641619),(978,4722830383871055749134),(979,91282533105685083189534734),(980,76473708761179823500034248),(981,8855446057364291846193),(982,842273747041992855),(983,1139543212648317101),(984,1080959577744744497),(985,9335137998015013798062),(986,9150422825756194070571),(987,990912328505090187),(1005,8117553795113699328134),(1029,129206576603275),(1040,13577857549290095378480),(1044,129205167022126),(1047,8855473062466562695215),(1051,91268994965550),(1053,76170370064718250629636177),(1054,11142315338119512449038),(1055,12322934004627232383050),(1056,14832836817),(1057,8634058125027780444298),(1058,4612194984014522073136),(1059,2941231),(1060,9150621011627119288416),(1061,576496490592469024),(1062,1058459725644046478),(1063,3449209),(1064,3088705),(1065,71335294263840300300902575),(1066,27717009470),(1067,1008908579233275962),(1068,70372704010266),(1069,4722911482202137542712),(1070,4722803382616941117472),(1071,4722803380417380991008),(1072,8855473062466563088465),(1073,38689869460746876463071270),(1074,1089991520239968395),(1075,1117024664621293736),(1076,119311240405195),(1077,977397681265098894),(1078,38689795660246588066226193),(1079,1058448728514674830),(1080,91277699689437103546294314),(1081,9335147004664445804751),(1082,28723642430),(1083,17833685210873310782750726),(1084,8486322025257252274310),(1085,1085495068646342832),(1086,105565600006207),(1087,1504258905759932430),(1088,1094477525801844870),(1089,11437526296992653131814),(1090,1139531116342124698),(1091,220455571390504),(1092,1139543212648366288),(1093,123709823869082),(1094,1139543212648317130),(1095,86319984803898),(1096,842269349062525062),(1097,93696215596106098189680687),(1098,132506252411087),(1099,13892968602),(1100,98416626581638),(1101,11806479192865622065184),(1102,3514721),(1103,1823996883291488266),(1104,132504104657065),(1105,132506252411081),(1106,15033958529),(1107,198094285300995605387404460046),(1108,139101174333608),(1109,139104395731121),(1110,9298240005718076661856),(1111,120408805351558),(1112,11745247375),(1113,3416379),(1114,1008911882130563130),(1115,1103505066894467201),(1116,1008926176184377434),(1117,85771571175457),(1118,10537361542),(1119,1135009372759793820),(1120,3099395317540793450536),(1121,1013426478418354380),(1122,139103322177743),(1123,1013431426891784399),(1124,139103322218696),(1125,1085497266528452713),(1126,139103322202266),(1127,3481903),(1128,864771402401169472),(1129,123709286916303),(1130,129207784128651),(1131,14698111110),(1132,3449175),(1133,623987673340987277690309951520),(1134,8265123242997524987979),(1135,2810191),(1136,139103053766856),(1137,136355549028477),(1138,3416445),(1139,9150593972441799458873),(1140,869293696008708268),(1141,106115422888111),(1142,98967791927438),(1143,13893066891),(1144,106114953126063),(1145,113811266068650),(1146,11745312907),(1147,78624410157102),(1148,102814740201606),(1149,12550627462),(1150,100065894056075),(1151,102816082477195),(1152,113811198787734),(1153,62871780364736984255660168),(1154,2176968032516785356826),(1155,126451555590243),(1156,842273747645841542),(1157,120406926246022),(1158,856725237389638869256136818714),(1159,833262699832221838),(1160,1139543211977187537),(1161,936862533691826311),(1162,136355549806721),(1163,136355549544577),(1164,136354475802753),(1165,1117024664016519257),(1166,16913399937),(1167,1040432130981970062),(1168,1035947768780996691),(1169,70730204164734479723225270),(1170,1089990969476669504),(1171,13208413754460270542886),(1172,8634085096041432768608),(1173,129207382007947),(1174,932347939015483531),(1175,9150670557827942449320),(1176,132505715417264),(1177,1135030266030686301),(1178,138554573168849),(1179,128105521250476),(1180,1040445877024571527),(1181,136351858475181),(1182,3449203),(1183,8634058125027579388042),(1184,8634058125027579117706),(1185,9298244509318241452204),(1186,76171219020309195453202601),(1187,1085473625149415596),(1188,623996742093032377854448730280),(1189,623996742093032377855052742828),(1190,8634062630277010899082),(1191,7084382987553988771984),(1192,113809252540554),(1193,12013748371),(1194,8486484158686758821927),(1195,1135009373095297180),(1196,4722911475605067776056),(1197,98967926169768),(1198,15200693613227263066144),(1199,1163287),(1200,101716906614956),(1201,8633918497494601515146),(1202,17833685210871661313736710),(1203,8855274904080005603375),(1204,32340684347767820887670790),(1205,1139543211708735664),(1206,3416435),(1207,13892706350),(1208,100615448510598),(1209,12282159242),(1210,14698127502),(1211,936862532081139847),(1212,13651153631026661179442),(1213,8633913992245169733770),(1214,1630433364417462346),(1215,76170591763467142023053466),(1216,136343804387383),(1217,14698340497),(1218,102261762416683),(1219,120960977617083),(1220,133053122240658),(1221,132505379938511),(1222,1058470171944280203),(1223,1261591),(1224,14161232019),(1225,13355827335),(1226,113813010628743),(1227,13893189767),(1228,13208332681418425950255),(1229,13892763783),(1230,129207784136843),(1231,129207784259693),(1232,1058466322848465038),(1233,72846488503903778604712080),(1234,11806492703664504242208),(1235,1711506404987002972),(1236,1139543212648317098),(1237,106114684625063),(1238,932356185352691847),(1239,1058448728581857422),(1240,139100771680424),(1241,1139544862318485724),(1242,123153356161078),(1243,869293696008683665),(1244,96217066496138),(1245,102266259734699),(1246,2040035),(1247,1859767),(1248,1085491219214639249),(1249,1139531116342493384),(1250,109411541598346),(1251,1117027414004408500),(1252,16980074664),(1253,136905372475561),(1254,139104060407989),(1255,11745468558),(1256,96218677321870),(1257,8486322025257252348046),(1258,9298240006267967209642),(1259,8633913992245169840270),(1260,1414193508872806426),(1261,109411771653779054783848495),(1262,3416427),(1263,85771571437601),(1264,562985691509030944),(1265,9298244509316563935374),(1266,1035948324778795213),(1267,576519580135342127),(1268,1085497268072218825),(1269,9298276038911934242894),(1270,123709756735695),(1271,1085491220020134095),(1272,139101174431919),(1273,8634112112688173015079),(1274,172634801659954),(1275,986404330495197326),(1276,911194596387658596399815712833),(1277,136354543042760),(1278,114363102478511),(1279,8855301946026721869968),(1280,9150670557827942711496),(1281,864793395117564060),(1282,1085497267669557424),(1283,136904298930380),(1284,995414828620832910),(1285,7084387452663326171179),(1286,264950300866598327018450124818),(1287,123709890977992),(1288,129204361674891),(1289,1914089222441615402),(1290,131957302051020),(1291,9335151511563212128460),(1292,113813011087535),(1293,1085491219147604166),(1294,12953493680),(1295,132506252378321),(1296,10335953035),(1297,15101264077),(1298,16644841677),(1299,23287824446),(1300,10403078286),(1301,1204366),(1302,1013426478418329745),(1303,3394610777814538207261),(1304,15101296841),(1305,9335169527061367455961),(1306,1117015865373171770),(1307,126447528566823),(1308,4243165518151660650518),(1309,119310837670022),(1310,12987016787981636993041),(1311,32342160285471893740666909),(1312,101716906573991),(1313,792729753094414482),(1314,1058466322915647686),(1315,120410617782426),(1316,9150566911255912357917),(1317,123709823754385),(1318,4612231017210124419128),(1319,4722780864068645797914),(1320,38689574245281106435366974),(1321,4612122917624525439038),(1322,139104597278893),(1323,8634067138824709456076),(1324,1135037413930541228),(1325,8670992152169519997106),(1326,1085497268139204777),(1327,13356005721448725102666),(1328,139104932995265),(1329,1121528813870252208),(1330,3357681261970483920902),(1331,132505110650929),(1332,9298244509318241820880),(1333,7121253956603356496011),(1334,1058442681200550027),(1335,86322065784966),(1336,12765709902292852490266),(1337,114363102093451),(1338,1139516818261286945),(1339,1139539913509396685),(1340,1139539913509298381),(1341,1085497818096238760),(1342,136902151184556),(1343,27918336062),(1344,8670987639222433071242),(1345,38690238350584107506073629),(1346,69520134529876093897367686),(1347,76171477090079192823234716),(1348,1040428282691272873),(1349,4722645736836559159318),(1350,14757935755252007075892),(1351,114363102478471),(1352,12953452601),(1353,15637946537),(1354,132505111371945),(1355,1085491219147604103),(1356,1035942277397692616),(1357,13208413754460270772294),(1358,1058472370229600461),(1359,132503030833198),(1360,1058469622188753101),(1361,36271648864107700828045352),(1362,61147003124512628533347499552801423432),(1363,36272091640008665385730100),(1364,891425031574052344718489616454),(1365,74962293209726507833467080),(1366,1121528814004240556),(1367,1139544312226996437),(1368,8707921672962785788108),(1369,544971292731113504),(1370,1139544312227045589),(1371,15101239504),(1372,1121528811319885996),(1373,827020116169976890161529176111),(1374,123709555286161),(1375,98416425255046),(1376,1121528814205984976),(1377,1228939),(1378,8634058125577939419334),(1379,113809789468811),(1380,225330477507078993498721181706),(1381,12322934004627232382990),(1382,12483674283),(1383,4206335084793312657414),(1384,123708816728209),(1385,1053937981860438159),(1386,31132791689943105130586126),(1387,981886983818403975),(1388,264944558653512676857186967592),(1389,27717009467),(1390,1508769654561849426),(1391,32342566118351713591754831),(1392,12952477745),(1393,38690238436154151035953181),(1394,8486439136441965019275),(1395,579425459663903088503338655944),(1396,70730646931628794983317704),(1397,8633913997743332073614),(1398,12322906976431257542726),(1399,9298249013467222335693),(1400,9298240006267967471818),(1401,9799082127),(1402,3357685767219580559378),(1403,198463056855046),(1404,76473450479738995181469900),(1405,3911169165215450349574),(1406,34760602292582301121052751),(1407,12282110087),(1408,16980123816),(1409,15101296721),(1410,106114416181405),(1411,124526480408516941180502096),(1412,13893034119),(1413,4612194984016132833342),(1414,111225787599529900205940815),(1415,12416549032),(1416,76473745650166570851860680),(1417,9335174027361318961352),(1418,1121502422168363180),(1419,128457260727661745998151750),(1420,1062978719844114637),(1421,132506990485680),(1422,12619077197076688879623),(1423,12953542824),(1424,1504253408134668358),(1425,123624987840968476690931730),(1426,116008611299462),(1427,222108463186019),(1428,1085496717980950733),(1429,1630361895557636173),(1430,198465338834984),(1431,896306371543924372040243961903),(1432,8855419053355559501905),(1433,76473192009122789901680778),(1434,132506990739537),(1435,8929066404872709161106),(1436,1139543212648243401),(1437,124524082079557739037982752),(1438,1089992070801293514),(1439,1090000317541212365),(1440,132506252443860),(1441,96718677800186443045756969),(1442,1085495067505197165),(1443,12618090917005437370447),(1444,8929278090550621724846),(1445,7708107968796173888456230609363006),(1446,13577366650333038239821),(1447,9298244509318174744777),(1448,1139543212648308937),(1449,1914086471850647566),(1450,73148646153823889913397452),(1451,116008611340426),(1452,132504104665233),(1453,1261583),(1454,1139544862318362829),(1455,1085496717980852429),(1456,132505379938449),(1457,8892389116998885998797),(1458,986391133134340230),(1459,4722888963654916128830),(1460,9335137998015416770772),(1461,842273747646120104),(1462,225330477507074489898825342982),(1463,130306826453197),(1464,986403230916870298),(1465,76473745663681218024734920),(1466,76473745663681217957617864),(1467,13892796561),(1468,84672462856331),(1469,1035947225267167434),(1470,1058466323519676623),(1471,921139219441970303187357958226),(1472,1139547611365736648),(1473,102816619249798),(1474,13355924648408021327914),(1475,136902150955153),(1476,1842034374364004401),(1477,1013429227130282184),(1478,9187514482735060926480),(1479,75264524664618069291253960),(1480,1139543212648243404),(1481,13577312602188029632529),(1482,12765583798204147130397),(1483,1085497268072095913),(1484,1094477525197996179),(1485,11437499272096421175318),(1486,109412398870107956041179215),(1487,13355924648406880313355),(1488,9335151511563212128465),(1489,2596448044912654345107853088849952),(1490,594281947880267333963476230187),(1491,1540294300586934342),(1492,111225898316026437949849648),(1493,3394610782213591580694),(1494,842274297670394003),(1495,9335137988668561154249),(1496,139104932864208),(1497,132504104632497),(1498,70372703944730),(1499,8892375600151817486536),(1500,70730278001255868624650444),(1501,70730278001255868154872008),(1502,1121520016837714127),(1503,205060126621702),(1504,9335137992516986142927),(1505,76473745654662473696542925),(1506,132506990543021),(1507,106114953126033),(1508,12323339334091656667215),(1509,13892763793),(1510,1117005970171502670),(1511,1117012567241269338),(1512,12765561280206010277917),(1513,1062978718233125003),(1514,1085463728604979342),(1515,96718677800160054565314592),(1516,1747432393037717551),(1517,123709890822301),(1518,1819489987075645487),(1519,120410617757883),(1520,102816485294234),(1521,1085473624813813926),(1522,1139543212648112304),(1523,1049465718582927530),(1524,14315218372491477352488),(1525,12953387165),(1526,932356186829086859),(1527,1085463729074946190),(1528,120960977551507),(1529,9187564045425740357849),(1530,12550643854),(1531,8043428983966091452445),(1532,114363102445743),(1533,74962403881183749829214386),(1534,1117016417411735764),(1535,136355885293768),(1536,8670987648019868237962),(1537,123708950847630),(1538,109413622153383),(1539,1049465169229701254),(1540,66498447057536491931697290),(1541,1139531116342476954),(1542,1085481323207401670),(1543,35063091988392191936053318),(1544,123158188392481),(1545,15975159617400802197518),(1546,896344759033901351275193958474),(1547,8265082710607321956496),(1548,1135012671227568284),(1549,8929066404873044705419),(1550,67707557569739948162424879),(1551,73147133372170714242826386),(1552,11437499272096421175334),(1553,96718788444595699803684911),(1554,1058466322848104590),(1555,14698029195),(1556,13651113095329869160503),(1557,129204025663563),(1558,1878064824006098994),(1559,4722645732437975711782),(1560,70729023428980979902038154),(1561,11806479192864816627729),(1562,120410684416142),(1563,139102919409821),(1564,12215050379),(1565,133055739748498),(1566,8486511180284925698087),(1567,1414162722278776874),(1568,1013431426690441373),(1569,127007553347719),(1570,1013431426153570446),(1571,15101190289),(1572,9335092956520846581959),(1573,131954281291873),(1574,1121520017039106255),(1575,792356585258650822265140543520),(1576,8634058074443668545626),(1577,128108541304966),(1578,1121502422168338577),(1579,16644055165),(1580,126458401448070),(1581,7505115550093248009750285254524978),(1582,1121528814205796553),(1583,129207784546474),(1584,13577348635934797389872),(1585,111225898279992691517685777),(1586,12550561934),(1587,1058469622188712090),(1588,12550643862),(1589,871585958027251672001020698656),(1590,138553095626845),(1591,106390195055573522660458525),(1592,1085496717980590253),(1593,120409074057386),(1594,11745280135),(1595,106115422912680),(1596,1085463729074913426),(1597,1035941725024346262),(1598,8855473083357954695207),(1599,12885418039),(1600,1053944579802652841),(1601,6862977020473640075402),(1602,9335169526511208620205),(1603,833262149740863630),(1604,1080977169931051089),(1605,1135026963334570077),(1606,1008891537675518010),(1607,16980074524),(1608,1523775),(1609,8264979100320718872634),(1610,1121528814205796521),(1611,1139543212648366256),(1612,8486335539904828006570),(1613,562985691509047338),(1614,106390084321065885076029457),(1615,828762948696924295),(1616,1053944578930204827),(1617,38688983890914605919617038),(1618,12885418031),(1619,12886327359),(1620,128648968003659),(1621,563016481593065534),(1622,9150512881256066981969),(1623,37783101309046415067316241),(1624,9298248963432396005392),(1625,73146911988722732079726738),(1626,101716906614955),(1627,8486321992267675230262),(1628,53199082445646305766228104),(1629,6715263404610951700495),(1630,233104854622267),(1631,74962403921718345498804402),(1632,70729023428980979902242951),(1633,128657558978707),(1634,1135030815786868892),(1635,584370569769661852843879432209),(1636,136902151110825),(1637,4612194960923368480800),(1638,623994626140594960057253593254),(1639,1040445325188653191),(1640,6494042137350181625991),(1641,96768768532615),(1642,1085466478122492072),(1643,132503232192687),(1644,38689869460746876731506730),(1645,1008923428546789520),(1646,1085497268139139241),(1647,12987016787981905813536),(1648,38689205305888334693007386),(1649,106393072833234457305251872),(1650,3246996296128092782662),(1651,1139543212648267957),(1652,1121528814205984944),(1653,38689574240771459292577806),(1654,1085491220020134100),(1655,9335151512112900833489),(1656,1139547610761887925),(1657,1414189110826254383),(1658,436884902143983645),(1659,13355929156955920621615),(1660,508942496181903392),(1661,12359597778953730048014),(1662,576523978181894170),(1663,8670983144970063831185),(1664,16644833369),(1665,38690090848697359949873208),(1666,1080981022584717456),(1667,38689795628726339617931296),(1668,38690090848697359413002288),(1669,16913006721),(1670,128104850071694),(1671,9298280541963685331113),(1672,747786514375139103323181146126),(1673,102814404690054),(1674,9298167934925336166493),(1675,123709756252314),(1676,10134642742),(1677,1121528814205788361),(1678,1711436585461702748),(1679,1540294300586934294),(1680,235851150311446),(1681,15435685959),(1682,12322888965331215573009),(1683,11208343687),(1684,120410617364573),(1685,13208386729564038815782),(1686,9298086833846011830353),(1687,7600761199081552486428),(1688,100616522383502),(1689,13208337187767436369967),(1690,981899631557959818),(1691,9150620988537844391975),(1692,871584749912737490003191660561),(1694,1135033563760001095),(1695,12282208403),(1696,579425459663898580501503492230),(1697,8486434613047034208390),(1698,792729752087707787),(1700,132505044328583),(1701,9298276032309361516649),(1702,10537255051),(1703,11745280145),(1704,8265069165717538734161),(1705,12282085511),(1706,100615112999050),(1707,1053962723153797263),(1709,9150639029324163661929),(1713,9150566931049000927325),(1714,13872496542763753201720),(1718,6899906535768945041562),(1719,120406858768467),(1721,1040437628540108969),(1722,8080516174183870578843),(1723,8671010152272834715817),(1724,1711436585662947419),(1726,1491007),(1727,1085495067438088337),(1729,10335936647),(1730,93694038682141518159069203),(1733,792357796103220073476047437872),(1736,132502896590993),(1738,93469830922286),(1741,1837537373954220104),(1743,36271648864101102483046444),(1744,1842038771873669164),(1745,7708226811946787259666526789640240),(1746,1040445877024596103),(1747,11745312913),(1749,1914089222441812010),(1751,10537279627),(1753,986402681496125579),(1755,8892389113150192607367),(1756,123709555335313),(1758,100065961238662),(1759,1035951624051876045),(1760,37782510950181812616658984),(1762,1049465169229701263),(1765,921139219441970303187357696050),(1766,136905372737756),(1767,8043618185734083797143),(1769,891425031574052344718489354278),(1770,132506252345520),(1771,8892393607401084952716),(1772,132506252337328),(1774,1121520017106231513),(1775,2176963526717933445159),(1777,1085481872359063724),(1779,1121528813467566281),(1780,136904298856652),(1781,1121520017106133149),(1782,9335174032310597722319),(1783,61479310120983581885907971940762877992),(1784,91276187042908412123127846),(1785,1139543212648169648),(1786,132506252443793),(1787,1085489020795486384),(1789,139103322177736),(1790,309514329703889416103032922159),(1791,12282183825),(1793,1085497268072161425),(1794,936862535235256395),(1795,1010270902270517682980094640178),(1796,1228815),(1797,15975555966604409176111),(1799,7261399777570449922909246547361830),(1801,1085495617529675945),(1802,42041724006837904197098691018867966155),(1803,1139534415615631505),(1804,123709823868955),(1805,12282208401),(1806,9298276025712023183453),(1808,76169411027718040785748122),(1809,96768164479022),(1812,13208332681419029930031),(1813,136905372786861),(1814,932341341542989959),(1815,6490985146439458115534816769597472),(1816,8486150848334338334799),(1820,1121528812259319953),(1821,788225053955334286),(1822,842269349196734606),(1823,136351656190009),(1824,136352327213111),(1825,8043428987816060264527),(1826,824254950418817166),(1830,1062978719373934731),(1831,7600923328665922953231),(1832,9298140877039728304144),(1834,596758433823993266230007300240),(1836,9150639005139001606187),(1837,297140974715045566830726447156),(1841,13872496536165609381943),(1842,1612345298024783910),(1843,8855491110951476633678),(1844,8006828266634064593036),(1845,13651108582384392953911),(1847,1135039612953886896),(1851,9335174030110903369933),(1852,128105185681579),(1853,108203104088588605979025455),(1854,827000166606372321210824867887),(1855,9150639005135377129515),(1858,8855364976073895190575),(1862,9335137998015349399721),(1863,1080990361922953287),(1864,79171347423311),(1866,79170139185167),(1869,138548934877277),(1871,9298086840441269624910),(1875,136902151053457),(1876,131955220553809),(1878,8855364950236311781438),(1881,1058472371437559947),(1885,13892821131),(1887,8265123232005697019962),(1888,9298244509318174482601),(1889,8670987648569691291822),(1891,111225787599529899735777297),(1892,1499250),(1893,128650578813027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1db269dc1b30b31 0x121c5174d478416 0x35760de887e9ab3 0xd126afc5d90f01) (w 0x373200dc0270036 0x164c3014027941e 0xbcc6e684dd0baa 0x9a1a2cd5f0b3e)) (q (w 0x52a013c345089e 0x283a1a2c1d9004a 0x9c2ff8dcd1146 0x10e41fa8776804f) (w 0x7546e281d88bff 0x12e443f88049ac3 0xd340bb88a68973 0x359e1ec8e76914f))) (q (q (w 0x35a61d4847d099d 0x2f12075c0eb1ad9 0xa041744bc58ae2 0x5bc0ba863f023a) (w 0x71c0e28129025e 0x4a616d86970cea 0x110c43a889d0995 0x2045f742db8c5a)) (q (w 0x1466078851897df 0x215434b87331695 0x35ae31481cf0cb6 0x35126b6c8e514fd) (w 0xb7467c4d45800e 0xde1a0803699f3 0x35c619c83331489 0x1c4c47f82790a31)))) (q (q (q (w 0x3d42394279937e 0x360668f87e29af7 0x361e07b80bb1299 0xac26c4c0150fdd) (w 0x30640e9427184e2 0x273c4e881249b1b 0x237c5a349d18312 0x50468948df90fe)) (q (w 0x364e1fa8a4e9b1f 0x365e1f183dd1625 0xf645b185250f51 0x2da23d4c2fb05fe) (w 0xfd42314b639c26 0x27345e281249b33 0x36a6319877e9b3b 0x81c3b64dad8ee6))) (q (q (w 0x36d631787829b63 0x100a6ddcb49130d 0x12c0da4dc3986a 0x240a025c3a10142) (w 0x18cc3f24903841a 0x1eea625cc4b102a 0x1f9c3f487ed0cfa 0x205c33e87c09b8b)) (q (w 0x371233ec8111026 0x19f63b6867d0c6a 0x1f326e2c9c91a15 0x20d26e3c7dd0c5e) (w 0x1dca41ac7ed0c5e 0xf0c0ca4dc99b6a 0xf0e0d2864f06d6 0x342c24f84a31186))))) (q (q (q (q (w 0x180c0b08b0e9187 0x6942c9898b0b9e 0x15bc1be8b8e9ba3 0x312c6e883c305f6) (w 0x2d72461cd0b1186 0x15bc2ca8b8f8bee 0x342c26b83c31896 0x37466e88d0a8787)) (q (w 0x34340b08b810c05 0x89c1e683c7039a 0xf0c6e88c4b0446 0x372468581a51186) (w 0xc0424f8b10834b 0x342c62583cd078e 0xc0428d428447 0x3712113c193032e))) (q (q (w 0x76a1e1c5970a52 0xc6a143c7811a 0xf1a1e6c19515a6 0xdac4d6863903a2) (w 0x69c11383cd125a 0x88c0d285db0792 0x18d43f342239b92 0xdac54c43c79022)) (q (w 0x166c327856f0a4e 0xf32461ca630b32 0x193c1b581a713fa 0x230c62584d70946) (w 0x342c6e481a50446 0xf346248ac4879b 0x230c62584d70946 0x372468581a50446)))) (q (q (q (w 0xc045608a9c834b 0xf0a111cd1b1316 0x28bc45a87511ba2 0x22e44de8549068e) (w 0x11e425488c90f26 0x5b411185cf1366 0x37243b986351a36 0x6946858dad0ace)) (q (w 0x204c31a87e8834b 0xf360ea876c8787 0x752327c3d31149 0x3644824345868a) (w 0x14a40b0859a8ea3 0x15bc2938ae882c3 0x37cc2cc8a630b36 0x342c5e28b0e9187))) (q (q (w 0x3724327890582c2 0x138431a8816925b 0x5dc1e3853d00e2 0x1eea4d6c8b50786) (w 0x180a517c7c10c6a 0x342c2c786138c26 0x2ba66ce8d0a94c7 0x2b944d4836b06fa)) (q (w 0x165454c84ed0a52 0x17645318d1b1582 0x342c32788c3125a 0x1dcc6d481a51b92) (w 0x193e11a87d8834b 0x1362496c3471b31 0x6946858c4b092a 0x22d4640867c94c7)))))) (q (q (q (q (q (w 0x11ac061467d84fe 0xffc4c440c381ee 0x76c0618c0b12c6 0xb0c4328d7b0732) (w 0x964092815b0cfa 0x179c2c685910c06 0x176c2bd85d90bba 0xbfc17e8b1314aa)) (q (w 0x2f046e485cf1366 0x30e68581a514c6 0x58629481610c05 0x24432c0890215) (w 0x96c21183ff08d6 0x1edc54c8161024a 0xbf42e78a550186 0x6945318dc90bb6))) (q (q (w 0xe6c6e140c39a16 0x11c42018005006a 0xd6418085271316 0x69406185d9167a) (w 0x1fb201aca631b92 0xc5a3dbc8170c6a 0xd407780090036 0xd641b083010a4e)) (q (w 0x17640618b3d1316 0x6e0d28a631b92 0x18440b08b0f0c05 0x346c1e785270ae2) (w 0x694531801b11c2 0x312a00dcd0b1b92 0x136a01ac917089e 0x6c68584950672)))) (q (q (q (w 0x20ac31787e88187 0x24164828918834b 0x2343b68dbb0c3d 0x185c2ee85d90bb6) (w 0xd1c06189190786 0x16542a9893103be 0xd4435805f067e 0xce45228d0b05fa)) (q (w 0x14fc5d7801b0666 0x342c17e8333006a 0x1e8c4a840358036 0x342c47083610746) (w 0x30e1ac80350602 0x1cb430fca430ed9 0x1e8c4c388b5044e 0xd7c1e180d5068e))) (q (q (w 0x15c42a980c30b22 0x176c2268c0b0e0a 0xc0468588e1082a 0x30e00d803506b2) (w 0x136a521c5d90f6d 0x2384061891907a6 0x25ea061cd0b006a 0x1cb4004876d005a)) (q (w 0x6943d189871b8e 0x342c3828553082a 0x7743b64a4581aa 0x291422688a494c7) (w 0x105460580c30736 0xd400d88e10602 0xd841ac83471a16 0x281c62540c386be))))) (q (q (q (q (w 0x6c1ac80c3122e 0x11342ec8b3c8187 0x6c48b8c4b092a 0x100a1acc0c31a16) (w 0x270c5f8841516ea 0x342c01a801b11c2 0x1f6a4e1c3590186 0x24641e98495152e)) (q (w 0x342c06183591386 0x2a646b383008187 0x372445283d3089a 0x36b4685801b006a) (w 0x245c2268c4a86b3 0x342c1ad8b910602 0x1f6e1ac80350036 0xf4c3ed84b315cd))) (q (q (w 0xd46858919122e 0x6a061c3590186 0x1dfc1ac80c3075a 0x30e45287730c66) (w 0x30c1acc5db1231 0x12ce2ef8834875b 0x113448b83d3156d 0x6a1d6c3ad0036)) (q (w 0x176c1d6803508a6 0x240c3b6401b8186 0x11b40da83470e5a 0x75a01ac5530daa) (w 0xdc00f807f041a 0x35439680350eda 0x21aa00fc55308e2 0x1054219830300fa)))) (q (q (q (w 0x385201ac43b07da 0x1bdc46c8035003e 0x2dec11383470a76 0xaf445a856f0aa6) (w 0x17643db84e1059e 0x176c1e385670786 0x342c5748571024a 0x246400d8c4b1c72)) (q (w 0x841d1401f89b6 0xffc00480790096 0x2a64461842315ca 0x180c293858f0602) (w 0xb3c12d85db003e 0x15bc09288b7120a 0x312c71c8ae90ae2 0x342c00d84db1232))) (q (q (w 0xf5c1ea8c4a803f 0x185c68d40358036 0x312c48c8d0b11c2 0x12e30b8d0a806f) (w 0x13b41b581911351 0x2a642ec8ae506fa 0x176c0258d1b057a 0x230c109820d024a)) (q (w 0xd400f8d0b006e 0x246400d8c4b1c72 0x12545d78abc806f 0xd400f80371192) (w 0x6e6d68d0b0036 0x6c3f086350fe9 0x154c58b86ba803f 0x13841858afd168e))))))) (q (q (q (q (q (q (w 0x2dfc209871a806b 0x14ec37b893d08b2 0x312c21d8034806f 0x246445c8a43003e) (w 0x23845e18bba806b 0x20f47148cba80f3 0x1bf437b86750dce 0x864103876d135a)) (q (w 0x138414e801f1896 0x77c1e183c70f6e 0x3c1fc8af68187 0x70c2198aa900d6) (w 0x19d446c86e7107a 0x5dc4d686fd0dee 0x15ec48c85e70c3a 0x1edc270829d1896))) (q (q (w 0x7c1e3830b0786 0x31c6ab810c8323 0x1bac0b9865c836b 0x13f4554853d02a2) (w 0x1aec37486f909ee 0x49412781b5086e 0x15ec2f385dd0186 0xf0c3db84e11896)) (q (w 0x6c00f83c70616 0x77c48c81910eda 0x154c2b8843b0646 0x176403c893118ba) (w 0x6c68583c3006a 0xd61e38c4b1232 0x342c01a85fd1111 0x371201acc4b1232)))) (q (q (q (w 0x342c2b380c3992a 0x24620a8cc4b1232 0x290a061cc4b0186 0x246421d88b915fa) (w 0x15c3644191803e 0x185c5aa41b5832a 0x312c2b7801b0bb2 0x1e417e89191a16)) (q (w 0xf0c06185530322 0xf1c01a88b502a2 0x312c48c801b1a16 0x1d7201ac9190bb6) (w 0x6c0348e4f0c6a 0x16440334079803e 0x24646258d0b1082 0x237c45c4067806a))) (q (q (w 0x365c1e387b70187 0x24646858ce90b96 0x5461d3801f1896 0x6440ebc5db078d) (w 0x342c1ee8b910786 0x19c48c81510aa6 0xd4625843b1082 0xf7420a8b9114ae)) (q (w 0x312c00d8d0b16c2 0x22d20a8c0351082 0x1c7c3268d7b0f42 0x3542db84e10b52) (w 0x2dc430c83c307da 0xe0c60b8b2908da 0x336c5b987b707d2 0x24646858c4b0036))))) (q (q (q (q (w 0x33a41e384ed0186 0xfa45b983830f6e 0x342c033815119b6 0x312c48c843b0036) (w 0xce442083a7003e 0x2bf40eb4067806a 0xf0c00f843b0aa6 0xf745c88a571172)) (q (w 0x17643db801b1082 0x312c01a8b61082a 0x2d843828d0b1232 0x7e6258d0b006a) (w 0x492033c06700f2 0x342c100820719e2 0x2d72061cc4b1232 0xe0c06185970c02))) (q (q (w 0x19c3b6801f07d2 0x312c01a88410672 0x7e00d8d0b1232 0xd600f8a070349) (w 0x7c00d8a071799 0x18bc503882280cf 0x2d020a8c01f0fce 0x7c26a8d0b0e0a)) (q (w 0x7c1ec8a068323 0x1e3411a8750834b 0x371c6da87bb07fa 0x4ec09282bd059e) (w 0x33941818509024e 0x13bc2f18d0b07ea 0x75e1d3843b0b3e 0x2f416980071811)))) (q (q (q (w 0x75c25940bd8492 0x2f3c1a6858d0ae2 0x13545a0841514ae 0xd403381a50036) (w 0xf640c88d0b0ace 0x20400441d7803e 0xaa40ec81d5004a 0x95c2f080bd048e)) (q (w 0x16442b883e50b6a 0x2d0420a841f083a 0x13ac00f83d909aa 0x342c0c8856703ae) (w 0x84c57e87808427 0x295c5e781d702a2 0xd40d28b41082a 0x6442a9856700ce))) (q (q (w 0x135421d801b1a16 0xe420c8c01f07b2 0x1d9c14981eb19f6 0x49c3b9861d0c5e) (w 0x163457e81510a12 0x1db41f2801b0aa6 0xfd467283030322 0xd4033834d074e)) (q (w 0x7c1ec8d0b1722 0x295c5e78a330876 0x342c2268b9109de 0x1e041ec84d50036) (w 0x13545a04191803e 0x10540c841a5803e 0x26fc65f4191834a 0x263c21b41a58b6a)))))) (q (q (q (q (q (w 0x1bb415586ad11b2 0x17840a880bd0616 0x95c033843b0bbe 0x295c2b88bcf034a) (w 0x105420f8ab5006a 0x357c5a08b91083a 0xf641f281910b3e 0x6c68583a709aa)) (q (w 0x38fc1fe4035803e 0x2f625185d280cf 0x54600f8a071b91 0x2f0a0c8cecb0ef5) (w 0x54468584a3006a 0x1dd200fc01f1b92 0x357c6e440358036 0x7e00f8dac82a3))) (q (q (w 0x2b720ebc4a709b1 0x84e1fa86ed09c2 0x1db2127cabd1bf5 0x228c6fd425790de) (w 0x5461fa81508553 0x26a464b84ff125d 0xb4c0d3811f0356 0xdec52b856719ce)) (q (w 0x1254236898709ae 0x342c48c8bcf03ae 0x36b2155c01f0036 0xce6685801f0552) (w 0x2f140d585731ca9 0x18644e685cf05a6 0x295a1c1c01b1a16 0xe0c1d6c56f0ace)))) (q (q (q (w 0x11b4238898701ce 0x2b521c1cd0b0036 0x96430143dd80f2 0xf1a1fec01f116e) (w 0xf763b685db07ba 0xffe0ef8dad040e 0xf8c1ff81ab0249 0x317458d8a2f074e)) (q (w 0x149c1f1c3fd0bba 0x342c45c838311c2 0xfb40a882ab0672 0x15c65943ff9b5a) (w 0x274c3b644b3800e 0xe0c30b83fe89ab 0x54415583391172 0x5466d68d0b07da))) (q (q (w 0x2384293804b07c5 0x342c48c8dad0706 0xaae66b876c8097 0x24642ec82fd0805) (w 0x159c2b78369000e 0x19f219cc01b1a16 0x9642ee81250966 0xc042e785db0c06)) (q (w 0x6c23583690672 0x15bc2b885e70af6 0x246400f85d90ace 0xdfc30143399a16) (w 0xc0447085cf1af6 0x342c61b8919003e 0x100c05f899086ff 0x17642b3801b16aa))))) (q (q (q (q (w 0x15bc1bf82fd1232 0x2fe19c8d0b0ae2 0x22d41858235085d 0x1edc15e84e1145e) (w 0x2dd409283c70bba 0x142c29385290a42 0x15c42b383c3017e 0x342c48c81511b5a)) (q (w 0x23845c740bf8096 0x342c48c85271626 0xdfe0d585968673 0xff41bf849d05a5) (w 0x1db21c1c9191a16 0x2d84061839100f2 0x1abc2ca8597074e 0x16b461b871d068e))) (q (q (w 0x18642db85cf05a6 0x177451782350706 0x1edc1fe88b506fe 0x54405f83390bb2) (w 0x1e668589191b5a 0x2d840ef80c307b9 0x36b42ca8597074e 0x246468586190b9e)) (q (w 0x36b419c85dd145e 0xac2061c919017e 0x370c5a480c1039a 0x165c4de85490806) (w 0x3d406184650932 0x2fc19c85d900f2 0x24646d68d0b0096 0x1a741958aa88097)))) (q (q (q (w 0x1c8457e830b0dda 0x1acc231845d006e 0x1bdc37d86e70d62 0x15ec30284e10a76) (w 0x1edc1a685e71b5a 0xde68589190bb2 0xdec1be8c9515d1 0x6c685854915f2)) (q (w 0x232c607401b9232 0x16dc092830b0356 0x5446858619139a 0x13b400d83c309c2) (w 0x357c1ac83c70b3e 0x1e66d6804b1232 0x2fe30c85b70425 0x22e46858079074e))) (q (q (w 0x13b400d83c3078e 0x24646af859f06b2 0x342a03ccdad0096 0xf0c1e388b9017e) (w 0x167c1ac84ed0036 0x36b402589191abe 0x246403c8529166a 0x99c4da40799b5a)) (q (w 0x2e9c27e85af098e 0x2eac37488d9127a 0x1b1c362830b15be 0x138403c847908ba) (w 0x54400d83c3069a 0x13b41e388b90bce 0x24646af859f06b2 0xf0a00dcdad0096)))))))) (q (q (q (q (q (q (q (w 0x6c2a98567006e 0x12c45c8359078e 0x6e0a88dad1a16 0x6a01bc03d0c6d) (w 0x342c00f8dad0552 0x7e48781248037 0x64a025c5270b35 0x33bc3014079836a)) (q (w 0x6e00d8034817f 0x1ee201ac8551675 0x30e68887d50f4a 0x24020a8c3f508bd) (w 0xe8c629802b15ae 0x49415e87b3039a 0x12a45e2836b1352 0x2a6430c8ae506fa))) (q (q (w 0x149c29485f70b1e 0x184a0c9c8c3137a 0x6d6046807d129e 0x84e0da89230741) (w 0x84a19cc3f50871 0x15bc46185710bba 0x176c0c988890b2a 0x199430881608327)) (q (w 0x173c0b04213824a 0x2418b81250602 0x27941d083610426 0x14a40da859a82c3) (w 0x64c2ed8161024a 0xc0447087a282c3 0x166c0da810a8427 0x2407782130a4e)))) (q (q (q (w 0x6d62ed819313ca 0x108a1acc0831b65 0xe8c12d802b13ee 0x2a3c044830111c2) (w 0x5842e881b51a92 0x176c0c9835913ca 0x6d668d8b1282c3 0x27940da857102c1)) (q (w 0x1f4a0b0c5db0326 0x1a5444e84cf15b6 0xbac3f241938d22 0x25743f241b58036) (w 0x96e00d864b10aa 0x35843b6864b1839 0xe9c0c9822705da 0x180a0c9c59307a6))) (q (q (w 0x192a1acc52919ba 0x277c43e83a70036 0xd1c345436187ae 0x26a42a480d902da) (w 0x238408881931006 0x1f943ae87930fa6 0x180c43e84ed06c2 0x96416782bd0bb2)) (q (w 0x17741e7801b024a 0x18541ac83d707a6 0x33f440b41938c2e 0x238440180d90bb2) (w 0x6c3e087930fa6 0xb3c089864a859f 0x64c16882c110fa 0xf4c2ee83cf0036))))) (q (q (q (q (w 0x2b1a089c3a707ae 0xc01d81939872 0xd664ca8638859f 0x6dc3958c1104b5) (w 0x277c3f2425b84fe 0x96a1b0c45b12ea 0x37b405f83a707a6 0x96e08983d70bba)) (q (w 0x7a167c5dd059d 0x17ec30c85710b22 0x2346f680bf04b2 0x7c12d876c803f) (w 0x3d43a041138226 0x24f44ee82eb00e2 0x21543a28a7f0d22 0xd6212dc3610036))) (q (q (w 0x154c13f825b06d6 0xb0c038425b8c32 0xbaa038c7e50b8e 0x1a444ee807108b6) (w 0x2544109885514fe 0x9fc2a985d904b6 0x37b44d980bf0c32 0xb3c00f872b0eda)) (q (w 0x6c2ee811308f2 0xf241e783d307ae 0x277c22d87e4803f 0x176c00f816080e3) (w 0x15241bd8ab0803f 0x7e00f8774817f 0x2aca089c1f90b11 0x60c71d416183f2)))) (q (q (q (w 0x96e35e84388427 0x1182167cc2d14fd 0xd7c23b4359868e 0xdfe509862086c3) (w 0x39a21c1c47f0999 0x14942cd409b8136 0x484091821e8787 0xf1e37c8620843f)) (q (w 0x155431288550e85 0xf7607a88cc879f 0x92a1f1c47f19bd 0xf1426740c18182) (w 0xffe1d984d087fb 0x3b1a201c1451c59 0x148c43d442383f2 0x146a217c8c9093e))) (q (q (w 0x9846e9446582aa 0x1276358887488d7 0xdfa254c07d0745 0x2494486437f869a) (w 0xfd41a684628967 0x131e3df87bd0f8a 0x2ee228dcd6d0c1d 0x1362290c301141e)) (q (w 0xe72290c521141e 0x2e944b3439d86fa 0x1f9a291c1c70392 0x150c54c45259536) (w 0x13ae4de84eb1402 0x15be21e84410d41 0x1a822c6c49d0dd9 0x14221d5c3b10756)))))) (q (q (q (q (q (w 0x219a2c7c5df09de 0x176c28485931a1a 0x189c246864a8ba3 0x21e428381dc8bef) (w 0x6c4254507811a 0x21d22fdc2e50222 0x2782308c30b1a42 0xe14082461383f2)) (q (w 0x2fa230acc0909b6 0xbb417581f103ea 0x18be532843283eb 0xf061dd83c10c79) (w 0x4ce273813309f9 0x1e5a13bc2770561 0x1502319c82d090e 0xa1c3e643c7878e))) (q (q (w 0xde42b0465d8fba 0x14664c4851886f3 0x17642d885d708e1 0x6cc30b8a588b63) (w 0x19f62dc85aa8ccb 0x1a2e08f8571125d 0xa9a34ec3450ed9 0x7b40e142a7846a)) (q (w 0xc6618c85088d5b 0x88a35dcb91003d 0x104c2e242238ad2 0x2154399851b0c16) (w 0x1b2627687b28b8b 0x17236ac5db1a01 0x11e05280a7008e 0x2384375cce70249)))) (q (q (q (w 0x3dc3a3894c8ddb 0x59444446f7800e 0x56443746fb9be6 0x20220acc18b03b2) (w 0x7661d383c50df6 0x75237ec8411bed 0x8fe11f865319aa 0x1ff43fc86b50fed)) (q (w 0x24a4408471b8fe6 0x21746b784348e3b 0xce238fc74511b2 0x2ef45d843398616) (w 0x128c1b5472b918a 0x329443a472d892a 0x15643f947418036 0x32246a888148e87))) (q (q (w 0x12841ed84a48ea3 0x136c2268a2c8f27 0x1e4e568879309b2 0x35f23d0c20905e5) (w 0x28a444b47a384be 0x140c27547b7811a 0x2d7c1ad83c90a7e 0x40a275c2fb05fe)) (q (w 0x329430e853f8bba 0x1f6e3d1876d0ede 0x25cc237818d123d 0x178c01d446f811a) (w 0x42c08680d112e6 0x1ff63ed8d7d011a 0x1dd201dc0030075 0xdec1d147fd8ffa))))) (q (q (q (q (w 0x7bc3a64817874a 0x41606a8104906b 0x21ae3bf862b0f05 0x2ebc464453f8a7e) (w 0xf4c462857509b6 0x21f631187fe90f7 0x40c444cc570f09 0xa6e12c829a8207)) (q (w 0x1f8a452cd450ed9 0x1fa43f387ed0d6a 0x22d622184cc8fdb 0x166a45bc44309a1) (w 0x34408748b98a52 0x232e07a88c3810e 0xa4626c841d0521 0x173200fca61003d))) (q (q (w 0x189c637441d85fe 0x233624d85d28b9b 0x136a46fc6291349 0x9c00d48e1894e) (w 0x6060c08bee804f 0xff2438c2e310e1 0x189c1c143fd8c62 0xffe31883fe8707)) (q (w 0x28fa00ac62d0029 0x1c6c34903890e 0x1ab616e86ac920b 0x2bba486c1cf19e9) (w 0xbec1c0490f94ee 0x229e0e788a68703 0x17ea48bc01b1b11 0x73c28d45fb839e)))) (q (q (q (w 0x1aee53086ba8a37 0x342248cc6271505 0xb74717491f8c56 0x1466003851885bb) (w 0xe82491c6351745 0xbb2492c3d500fa 0x52176c2e50036 0x2c7c00d40158bce)) (q (w 0x18ae3158d029253 0x146a338c2e30ce1 0x3e425b451b8c52 0x18a63188d06896f) (w 0x16d2497c08113a1 0x4e40e945b18b62 0x31c21a41d3810e 0x253e07a888a9263))) (q (q (w 0x295a4a8cd230865 0x2d041ec84151722 0x188c40743d98aea 0x188c3b3495d901a) (w 0x32a423149898ed2 0x26564c2877c9323 0x1f7a4d6c2111a75 0x40a4dac7dd0c46)) (q (w 0x188c3ce49c38596 0x1e7e4ae80d90f3e 0x40a4e8cd631071 0x40e4e188a11152) (w 0x1d6c40481491009 0x1774081853e9143 0x14fe21d84368207 0x1d8a09bc1370ed9))))))) (q (q (q (q (q (q (w 0x18443bd49c380d2 0x1e142fb876a93a7 0x27de24e814893cb 0x1882509c49d0971) (w 0x7ac3a64a2996a6 0x28be0f5875c945b 0x1dca51fc85f0fa5 0x31b42674a438206)) (q (w 0x15e62bc8ab0948b 0x2fc2cc8e790b29 0x1db2532cc5f0ad2 0x60c1a24a839c7a) (w 0x197632e87b88307 0x1f1c3f582871061 0x29965328af8952f 0x2e1254cc6291061))) (q (q (w 0x11fc4004aa982ee 0x91c0d64ac18fe6 0xc2c21941ad81ee 0x11cc61d847695a3) (w 0x24945c58db895bb 0x165a1eaccc507aa 0x2344d788f30352 0x151c0e585d08353)) (q (w 0x774282854a8397 0x28640d485910396 0x6a60468bf90a02 0x2eda0e5ce8f0ff5) (w 0x1f82280c41b1082 0x1f6256fc7eb0766 0x81c45c4ae58766 0xdbe1b786689173)))) (q (q (q (w 0x366a334c7b11095 0x133626684d1075e 0xa8c15080430335 0x3f619580fc8337) (w 0x2b523d8c1030edd 0x14ba56ac06903de 0x250219dc33b0b26 0x2ea43f7452f8006)) (q (w 0xedc00d87eb0fce 0x2b9e3f587570fc2 0x2a6a574c34d0721 0x11a577c30b09c2) (w 0x12ca019c2150066 0x2ed2023c01b144e 0x5243bf44b382ee 0xf0e10b83c28293))) (q (q (w 0x1db2513c8b313b1 0x2ad45b14af79c8a 0x5643b64afd8ace 0x44e1db8112961f) (w 0x202441386b5103d 0x201c57788049623 0x219c26e4b17901a 0x2a6440c45338a66)) (q (w 0x12043224a998ffe 0x191642e885f1a5e 0x18ea59dc3270d41 0xa041428bd91be2) (w 0x5d40358670968f 0x2d4e0648d849693 0xdd61b683750a75 0x12a111c2ff0445))))) (q (q (q (q (w 0x1a8a025c3011316 0x279c617869104c2 0x1dca5aac17710aa 0x2d7e3b58779022a) (w 0x2d863eb84e10fa9 0x217a5b1ccb70f89 0xb42974b718886 0x14be04681dd10f2)) (q (w 0xc025b9c17710e1 0x1db25bacb7d1ae2 0x2f6c26d4b7d839a 0x2e065398ac696ff) (w 0x8725c5c6b10729 0x38a237dcdf30df6 0x19c43a285390dce 0x14e6185849d072a))) (q (q (w 0x2be2440c881033d 0x9b257cc5671632 0x1b846d08959085a 0x188437484f909ce) (w 0x2ed2370c65b0d06 0xb6a58cc8591bbe 0x360c4ba4b8f88fe 0x3442744ba381ce)) (q (w 0x204c38e8c14974b 0xcfc44a4ba9902a 0x8ea296c52d0a62 0x136211dc251015a) (w 0x2eae2528deb177a 0x2ebe3af86b50ec1 0x22de41188b71021 0x25da5dbcccb0f09)))) (q (q (q (w 0x178412649778046 0xd8c5e9424d84fa 0x2ec05b836086c7 0xc0428a8486c3) (w 0x192c2c0851a810b 0x4844ff458193c2 0xba42bf860a8bc3 0xfee1fd854a93ff)) (q (w 0x2a161a680d91b31 0x1fa25bcc0e316f1 0x1d825dcc76103f2 0x1d325ddc7f900d2) (w 0x10143b94bbd83f2 0x2f3e0408bf4979b 0x2f3c4b98c691921 0x36325e7cbcd1922))) (q (q (w 0x62407882b104ea 0x2f3c30289730102 0x9f40e8810e97a7 0x24241588e2104b2) (w 0x2f4c3028bcf11f2 0x2f4c47f8bd318ea 0x23e66538c91179a 0x23e45e6c1031af9)) (q (w 0x76c4d5814a91f3 0x14081820900f6 0x26ae47589ae8297 0x28ac086810301a5) (w 0x287415a8936935f 0x11fc325493785e6 0x1c942e24bcf8c4e 0x326c5c485a30b8b)))))) (q (q (q (q (q (w 0x1be42aa8c3f0a7a 0xf3c32d864d197a 0x2e242e24725839e 0x396c2c345c5839e) (w 0x14f464d87250b46 0x32f437c8649187e 0xf3c209865b0c9a 0x155428d8373039e)) (q (w 0x168c1968ad88b47 0x21142c3828506e6 0x1a5c65e86490d46 0x73c1e784130cb6) (w 0x10ca2c3c5550a36 0x10da2d0c6bd0b42 0xd4c31f8393001a 0x16bc52f84570166))) (q (q (w 0x1a84194832f0b42 0x1be443a86bd0d62 0x238c53f896d197a 0x73c1e784130af6) (w 0x1f740bd85550a36 0x138428e43538d4e 0x160c1a982f51656 0x2e2428d8cbd0df2)) (q (w 0x15ec47185550b8a 0x7dc0f9811d0fba 0xeac47987fe86a7 0x8d44ec83531616) (w 0x2e242e2876d02da 0x161c0ef81ed0e4a 0x15ec471865b0c9a 0x146c0e783cf0826)))) (q (q (q (w 0xd4e3ee882b0aaa 0xeae06380d50211 0xa04115826b10b2 0x238c32d868306a6) (w 0xd4e3ee81cf0af6 0x173228ec18b07f5 0x292c50345838886 0x15145cb45a189b2)) (q (w 0x19d458c81c68b47 0x2c6413645cd8cb6 0x17340ef82f304fe 0x375a2e6c65b0d06) (w 0x6c609281b30362 0x37342498de7141d 0x37cc0d586fa8d4f 0x1c3c32b80fc8df7))) (q (q (w 0x123443a89190bee 0xcbc2f6873a81fb 0x151c2e845f782ae 0x5142018939074a) (w 0x22e0458ccf0636 0x21ba201c0e311e9 0x31c22e8c0290046 0x25ac4d946578a0a)) (q (w 0x47c0af82f08e4b 0x1cee22b838e82bf 0x10b45918b210add 0xe9402b8940885b) (w 0x18e402b884291c7 0xa1c38748438642 0x5040a1801491e7 0x1bf44518bda8287))))) (q (q (q (q (w 0x246606c878c9147 0x16ba4d9c3891079 0x18dc335823107e6 0x159425586ff0e02) (w 0x440d081550afe 0x72461783290082 0x1ba432d86751a56 0xdc453f896d0c42)) (q (w 0x1db2020c4e1078e 0x16e41e7423192f6 0xfce1058e6e879f 0x1db224ec49d15d9) (w 0x189442c45658ba2 0x2ce438284528ba3 0x177c3bd44538ace 0x53410583448c4b))) (q (q (w 0x1e044b2876d0bbe 0x5b40bd817702e6 0x40c15182a513b2 0x2c7400d81030ede) (w 0x193435788d914fe 0x1b2c36386c50d86 0x129c3b580d90976 0x1ddc1a684db08f2)) (q (w 0x15d43be877f039e 0x10ec3bf877508a6 0x281c2518bc2829b 0xa820a6c77f029a) (w 0x19340bdcc210d02 0xe3a335c2350d06 0x10e422084c907ee 0x1af4358830b0c22)))) (q (q (q (w 0x10a422f468190ea 0xc341c9445f8986 0x130c22e834900da 0xc3622084c9087a) (w 0x11f623d847d0c79 0xc3421c80ab08bd 0x1a0222fc30b15a2 0x1324214887f00da)) (q (w 0x1ac435e86b308be 0x1cec265445f90ea 0xd3409983f68d97 0x18f432f838d072a) (w 0x1b2c1d783a9098a 0x1884359889d0dd2 0xfbc1fa8ca50e82 0x2c34041338616))) (q (q (w 0x1dc400480c7039e 0x1ec07280e1021a 0x2d7c31a84031b4e 0xe3622d877905ca) (w 0x1db43a086b10265 0x1de41728635071a 0x1db4653845e8267 0xb9431a8133071a)) (q (w 0x30e45bc41338ef2 0x1e040998624871b 0xc3421a413387ea 0x2a435886bd0d66) (w 0x31c03a800910ea 0x386c6be81090216 0x36bc31a8da70eda 0x130c498810c861b))))))))) (q (q (q (q (q (q (q (q (w 0x18d443a8a4f0d7a 0x2403a8e1b1afa 0xc3406a80e301c2 0x1de41728b5f0266) (w 0x16419b40e388b6 0x1e0a02cc3cb102e 0x1dec1848aa50bb2 0x1e0426185df086e)) (q (w 0x36642308a710a6a 0xd1c1b5877f080e 0xe941d383d707a2 0x31c22a805912ee) (w 0x35407080090056 0x1acc6d78b77021a 0x215443a87090d7a 0x18d4071877500fa))) (q (q (w 0xb945af8e1b1afa 0x2dda02cc45b0ef2 0x2d7c02c877701ce 0xa82071c45b05ca) (w 0x4ce11a8c210372 0x13242ed8a290ef5 0x176c4e943098eea 0x31c3ba8d7d0612)) (q (w 0x1e042ef89d28613 0x1e0c6808e41149a 0x35f43b786350612 0x25d402f80e30eea) (w 0x2ec4428785018e 0x386c1c68ba30012 0x1de4073810908b6 0x1643bb82e516be)))) (q (q (q (w 0x1e0c530877e80b3 0x492071c62d0c62 0xc261798a1d1902 0x38e31380e30f09) (w 0x192a186c8790ed9 0xcde754877f0c62 0x2062071c0e30ef1 0xe3648a87671a72)) (q (w 0x13421e5c85d0ef1 0x287c25243d18c5a 0xf6415443f78942 0x23a1ecc49510f6) (w 0x4240858c390046 0x36f40d744378206 0x6be081843715ae 0x117e00d82b91329))) (q (q (w 0x2512264c2b30035 0x198415a8125042e 0x31dc00d45df8036 0x6c26485df052e) (w 0x2ecc48e462588be 0x1894179845f0992 0x21f4400445f8036 0x180c19d84dc8993)) (q (w 0xcee00d82f30baa 0x117e3be845f1309 0x39ea071c0e30035 0x1f222eac871108e) (w 0x3812312c7cb0c46 0x40c31246278606 0x2b8461046258036 0x1a1c467867f10e2))))) (q (q (q (q (w 0x6c11a82a10d12 0x24ec4a2462d8262 0x18c600d81030532 0x1efc4818a050f79) (w 0x2fac35381b30f12 0x1df431681250f96 0x40c3188d5f052e 0x96400d80e308be)) (q (w 0x6c17987710c5b 0x18d637e8dcc8c63 0xad417989451251 0x208a318c01b0c62) (w 0x3b0431ec8250c46 0xacc55c801b1252 0x6a330c01b056a 0x18d444a4681943a))) (q (q (w 0xb24556859c8c6b 0x2ba43ca8553074e 0x1fdc034890313b6 0x1abc37c86810c6a) (w 0x8d440282a10d12 0x1f543e1881d0d4e 0x357c2ed88250ebe 0x198422f801b0206)) (q (w 0x18c644480e30c62 0x494760862d1049 0x287417282c9111e 0xb52172c01b05e6) (w 0xa642efc11f0bbe 0x6c231ac01b0206 0xbcc17286351396 0x18c41f2801b143a)))) (q (q (q (w 0xf940d842e581c6 0x6c607186310d02 0x6c17989cb0bbd 0x1f722efc1b10d02) (w 0xbcc4e588230c5a 0x6c476082e50c46 0x6c600d85df056e 0xd1c172c3d30741)) (q (w 0x240c6ac805f0fee 0xb1426987950d0a 0x494412881d0faa 0x77c3538211042e) (w 0x38c2ed845f0362 0x255415983a18036 0x84410b81250d4e 0x6c408180e30bb6))) (q (q (w 0x17c17245df8036 0x356434287bd068e 0x1ee43c480d91206 0x1a9c4aa82b3058a) (w 0x4c43e28bb30f96 0x117c0d881df0bbe 0x6c08180e30bb6 0xc0c50d87bc8bbf)) (q (w 0x13f43df8347069a 0x1f0c5b186a70a82 0x357c00d81030f8a 0x113c2808dcc8c5b) (w 0x6c14a825d0c06 0x357c2ea850b024a 0x201433083a084bb 0x18b43be825d0d4e)))))) (q (q (q (q (q (w 0x19b433789dd0dce 0x18742ed85df0386 0x38c0ef8211042e 0x70e22f801b0362) (w 0x97641686231055 0x6c0d882171251 0x14b453484da8743 0xc2c1ca452d87a6)) (q (w 0xe9c43f45d5869a 0xcfc2ca45df89b6 0x283c52c84dd0c47 0x17544ae85df0922) (w 0x1ac429684c900d2 0x85c31e88710ce6 0x189422f80e303be 0x6c410d89890422))) (q (q (w 0x8460e1825d0036 0x2f6c4ae879f0975 0x229a296c479141e 0x289429045d59606) (w 0x1b0c29685d512ba 0xe2c03481c50cda 0x262422f81df0c3a 0x97400d81b10436)) (q (w 0x2d3c0e183a1136a 0x27ea0d8c0e30422 0x2d3c0d884c907a6 0x6c607181c30422) (w 0x70e071877510f6 0x6c2108cb010035 0x167212ec01b1602 0x19944648a1f0a56)))) (q (q (q (w 0x97410b80e3093e 0x6ba12ec01b0362 0xe2c0db801b1bea 0xb3415c80e30386) (w 0xf640d8825d0036 0x1e020d8c1b101c6 0x259415041c3872e 0xe5e2d38d5e84bb)) (q (w 0xe865d88e170b41 0x13644348b3d035d 0x117c24a81ae88bf 0x6c16682b90bb2) (w 0x6dc3958bb11a0a 0x38c1d080e30362 0x6c448e81b110d6 0x28ac07d810a835f))) (q (q (w 0x2ac414a8a7a8363 0x272c44a8a230676 0x176c276801b004e 0x2fca013cd5f0b3e) (w 0x6bc6e680270bfa 0x1d3456a8774804f 0xe84395877b074e 0x1dfc48e85db1762)) (q (w 0x6c081876f004e 0x222214ac889004f 0x21aa19dc0270422 0x6bc013801b1d1a) (w 0x1b2222fc2950676 0x21ac3d48afd0572 0x9c19d829508be 0x38c0d781b70036))))) (q (q (q (q (w 0x38e328886a804f 0x10920d7c43b1a3d 0x1db214ac2c70596 0xb1c165802711d2) (w 0x6c14a833b8036 0x6c19d82f2852b 0xa5410882b901c6 0x38e00d80270eda)) (q (w 0x2222108c9371cdd 0x38c48e429581c6 0x29f471583448677 0x40c10582f31396) (w 0xa5400d80270eda 0x29f2071c0e3123a 0x38c14a82f3034e 0x9c3b6801b0416))) (q (q (w 0x3cc47a401b8676 0x38e1db8ad4804f 0x23b214ac07b021d 0x5660c58be102b2) (w 0x1e0219dc4b7082d 0xf3c3f544259732 0x1da222fc7f10fd2 0x13260fc8bb9079e)) (q (w 0xec42c582e712b1 0x6c42a87090a2e 0xa342af8da28763 0x2e2400d82e90516) (w 0x67c3b645178d42 0x14ae45c876c8a43 0x308a296c0590ee5 0x6c43a455f8036)))) (q (q (q (w 0x175618185fe8b4f 0x2d9a2eccd5b104d 0x177e00d83f50b72 0x6c242855d0e6d) (w 0x149629287ea8abb 0x66a30ecaf50721 0x54e0a982350502 0x1dd20cdc20104e5)) (q (w 0x1a430442739d2a 0x270c3fd46258ea6 0x16d62da87808c5b 0x1e02277c59f09dd) (w 0x6c17745b38b66 0xba600d82e885df 0x1342125c59f0495 0x6c2f944d18036))) (q (q (w 0x17d600d85f48be7 0x17c22f7c01b0bdd 0x6c2c445f18036 0x161600d85848b13) (w 0x182a307c01b0c1d 0x6c267460b8036 0x132e00d84ca899f 0x1792306c01b0c19)) (q (w 0x91c3c045e58b3e 0xbae00d82ea848f 0x13b22c5c01b0b15 0x167c4e344ed8b3e) (w 0x18d600d885c8c63 0x1e0231ec01b1515 0x2ad43c045cb8b96 0x107620e87808ca3))))))) (q (q (q (q (q (q (w 0x2b8a330c01b10a9 0x6c42d46658036 0x196e00d865a8cdb 0x29fa337c01b0e89) (w 0x6c31046738036 0x1a0600d8a508c43 0x1ae2342caaf0f01 0x167c59e46878036)) (q (w 0x1a862cf8b3e8d13 0x28ca35cc01b0e91 0x6c56d46c98b3e 0x174e2cf85d28d97) (w 0x217a074c0e90f01 0x167c60f46fd8036 0x1c062cf8c1a8dff 0x218a39bc01b19d5))) (q (q (w 0x6c5b3473b8036 0x1d2600d8c628e8b 0x1d2a3cfc59f1961 0x6c325474b8036) (w 0x205e00d88588c97 0x14da423c01b1945 0x6c4f345378036 0x212e00d884a90ab)) (q (w 0x30ba42cc01b19b1 0x6c3d2485b8036 0x217600d8ce08f4b 0x12d242fc01b1769) (w 0x6c25e44b58036 0x218e00d8ce2897b 0x21b2435c01b19f9 0x167c147486d8036)))) (q (q (q (w 0x21d600d8c6a851f 0x256243ec59f18b5 0x167c48748858036 0x12de2cf84b69113) (w 0x23321dcc01b0771 0x6c0a3488f8b3e 0x19c600d8670828f 0x293a453c01b189d)) (q (w 0x167c4f548b98036 0x2f62cf80bc919b 0x364a476c01b1ad1 0x9143c049038036) (w 0x1e62cf8078848b 0xd220bc59f082d 0x6c09440358036 0x30e00d80c28253))) (q (q (w 0xa9a0d2c1a50f01 0x6c4d242a78036 0xb7600d82dc921f 0x18420fac01b03e9) (w 0x6c1e346118036 0xdfe00d837e878f 0x163228cc59f0a31 0x6c45a458d8036)) (q (w 0x1c7e00d871e916b 0x1fb248ac01b1489 0x167c38d47ed8b3e 0x24762cf8b368e37) (w 0x28fa148c59f0521 0x6c16749298036 0x16c62d88780859f 0x2b72498c01b13ed))))) (q (q (q (q (w 0x6c50949378b3e 0x191600d864492b3 0x1e02023c59f008d 0x6c334495d95fa) (w 0x1c3e00d870e8cd3 0x1332089c01b0225 0x6b43c044cd8036 0x259600d8b48835b)) (q (w 0x22da259c01b0965 0x6c2c048b78036 0x14e600d85388b03 0x27fa2c3c01b0b0d) (w 0x22043c049858036 0x173600d85cc9103 0x1e02060c59f0181 0x6c5aa478190e6))) (q (q (w 0x171600d85c490e7 0x1b8207ec01b01f9 0x6c47946e18036 0x262600d8b7091e7) (w 0x1272020c01b0081 0x6c1e5449d8036 0xcee2cf833a8037 0xf2e04380811705)) (q (w 0x42403e80e100e1 0x23e440d40e1821a 0x265652488188b3f 0xa3a108c20b0421) (w 0x47c4a2428f8b3e 0x23e647c87ca8b3f 0x1c3a4a2c8dd1751 0x10160338773080a)))) (q (q (q (w 0x36424385370549 0x26961da864a8a6f 0xc040818d10f1 0x26964d287e090f3) (w 0x36aa4dace3f0069 0x20324e1c62109c2 0x1f524e3c8030886 0x17224e9c7d70e76)) (q (w 0x5940af45c9977e 0x276e5c48e0682bf 0x1f5c3ea8e7b0f71 0x27ae73d87ba93cf) (w 0x27de3e98ebf0c69 0x1fa24ffc7211b95 0x1f3a4f5c7e713d6 0x28163ec87d30c52))) (q (q (w 0x19b2509c2350c79 0x114250dc1a50b6e 0x36448144518946 0x28ce2468caa9453) (w 0x1a2623684150d11 0xe1618083850189 0x107c61c809b1811 0x42c084838505fe)) (q (w 0x39c24b8a3109b6 0x347c46c866e8137 0x81403d81da870b 0x1b3c26842058276) (w 0x29160738d16947f 0x25aa524cc4109b1 0x19843484a4b8356 0x294638a868a949f)))))) (q (q (q (q (q (w 0x1e9252ccd5f0356 0x3544354a7b80d2 0x1c3c13085aa94ff 0x1f343eb8b611a56) (w 0x19bc49e86e70faa 0x35423a4a8b98fe 0x16b611a886b0b5a 0xdec2d680711515)) (q (w 0x16dc1688bc50ae6 0xb2c63f866f127a 0x33b42938b130a16 0x38ac0d384ed1352) (w 0x173c52c82c10ae2 0x165c5258a550c02 0x1f4a038c5710356 0x1974387811507b2))) (q (q (w 0x20721bdc7cd0f16 0x215472c87e91126 0x19341bd82350542 0x1ecc3b6865b0d06) (w 0x31fc12f84ed190a 0x1c416882c10596 0x4cc174452794b2 0x31fc3b68e59050e)) (q (w 0x193415086830d2e 0x6ac3354573846a 0x29641658c7f0cb6 0x31fc32d85731302) (w 0x296403882c10596 0x21545f3876c8ae7 0xb2c11a85730fd2 0x15c42938597034e)))) (q (q (q (w 0x97c1bd8a590356 0xb4416082cb18fe 0x21ac3b8407180e2 0x1c427f854a86f7) (w 0x6ac0d385270b2e 0xb2c29640718ae2 0x6ac2ce45278552 0x106c2288301067e)) (q (w 0x18c452a85711082 0x1e92228c1230a4e 0x287c2cc452780be 0x6ac5af85710ca2) (w 0x114622882d10596 0x15ce6e689111761 0x15cc2288a610a59 0xfd4167445188a2))) (q (q (w 0x1f745b988228ae7 0x13e437486208b3b 0x1f7442b89f68b5b 0x26244ca879c8b9f) (w 0x11ac6e546018c96 0x221c32187210de2 0x1c3c235c281050a 0x11440cc86050af6)) (q (w 0x31fc337893d0dce 0x5fc1a246318596 0xb045b04345823e 0x13b43d785e70c62) (w 0x18c416087cc8c63 0x1c3c3e646318596 0x1dea390c2c10cba 0x114412f87210c62))))) (q (q (q (q (w 0x21aa318c2cb18fe 0x3144235472189a6 0xa1c06c816d1352 0x15ec48789d90542) (w 0x13b422881990c0a 0x196c3268697046a 0x31fc337893d0dce 0xb4416586310e42)) (q (w 0x1ebe165877300e2 0xa1c23584e10f2d 0x1e340d3870f1352 0x1b9c49e87210f5e) (w 0x15ec27686310cde 0xb4422881990c0a 0x66603882cb18fe 0x6d2318c8e70369))) (q (q (w 0x1c8632d86971192 0x192c39088c911cd 0x1c8663f825f08f2 0xa1c3d7c9190fc5) (w 0x1c8452a85b70be2 0x2c6c1d3850b0f06 0x6ac5e289d90b2e 0xb4422885711c56)) (q (w 0x213c32d864d0332 0xb2c63f80710cde 0x10bc26787d280e3 0x17c42db861908f2) (w 0x1a4c34a884f113a 0x1f7432e87cd05d6 0x2032168c5970a16 0x1c4168442f81b2)))) (q (q (q (w 0xb040d58bc5074e 0x15c412f81990bb6 0x1c61658c7f08a2 0x29420ccc42f0f39) (w 0x6ac0388d5f00e2 0xb464558c9680e3 0x14b2217c08b0011 0x1dd2228c4a7059a)) (q (w 0x32c2dd845d0692 0xe1433686b30192 0x41a2b8c3f50b4e 0x58c04f8c390092) (w 0x165c03e85708b2f 0x27ec1918c7f04be 0xd0426e843b0bce 0x13746f48e3f0f06))) (q (q (w 0x15c612f88bb0a5a 0x42a2cbc0d51205 0x1260b1809f0092 0x2465385970cf5) (w 0x2bfc024806f00f6 0xd041ed85710ede 0x1ddc45d852d049e 0x125425187731192)) (q (w 0x114423c852d093e 0xae451487708093 0x11e43bb87a30ed6 0x124081876f08a2) (w 0x35f4514409f892a 0xe9c16d41638206 0x85466480330f06 0x126424d82c7024a)))))))) (q (q (q (q (q (q (q (w 0xae43b881630eee 0xb2c3bc876b1afa 0x114404f810308f2 0x277c3bc409f8092) (w 0xfc4209874482c7 0x198c1fa831287e3 0xb8c47c431388fa 0x293413182ce85c7)) (q (w 0x1e0c1fa83850b72 0xb3e3b787770f0a 0x24520bdc23502f5 0x3c43804451874e) (w 0x4940a28c788933 0x5140ee449b800a 0x289c3c4449f810e 0x19cc4818c930902))) (q (q (w 0x15c60f585fa8947 0x222cbce1d1031 0x2f84092465d893e 0x19ee09d89b08cc7) (w 0x12640768899033d 0x12640c5849f0012 0x2264158419f8bc6 0x12640e689b901da)) (q (w 0xe9c6634693810e 0x1fa41bf87370aa6 0x1a563f187e10eae 0x166436484d70ea1) (w 0x1a042a983a708f2 0xdfe1fa837f0e6e 0x1c3c08882c30f21 0x323a390c07b0eb6)))) (q (q (q (w 0x1d8439bc70f0222 0x1cdc3ac47a380f6 0xa1c39087a306fe 0x1a4c0ea816d0d2a) (w 0x2343c1807b00be 0xdfe2f182b918fe 0xcea349c28705d5 0x23447d837f1986)) (q (w 0xab4085433b810e 0x1dbc0cf833b03ba 0x67e2f1867b0bb6 0x14242c9816510cd) (w 0x1db20b2cc430636 0x5140b2419f833e 0x13bc3db8009199e 0x5962f184990bb6))) (q (q (w 0x141c28281a90a39 0x2340c5886f093e 0x34a0b2c1650bc6 0x76c0a28d1318ca) (w 0x163a0a2c8eb0206 0x5a446c89050baa 0xbcc33780c701a6 0x2a2415685770212)) (q (w 0x21c0818d770276 0x23a41598165024a 0x5160cf81450566 0x23ec15889531239) (w 0xba20b2c0870bc6 0xcee14381a9949e 0x213c28580670be1 0x117c33785b9199a))))) (q (q (q (q (w 0x228c30a437f8fe2 0x2d445d877f08b6 0xcec264870f0212 0x31fc458837f050e) (w 0x178c2ed876f0f06 0x5940c581cd055a 0x1ec0408145033e 0x21c47d8662816b)) (q (w 0x32aa0a2c1d10276 0x1fc43f1878d090e 0x2d60a280b482cb 0x3b407882ad0cb9) (w 0x2d63b680b50216 0x270a0a2c48702a1 0x110c491418b8aaa 0x9fc0bd419f850e))) (q (q (w 0x73612d85a682f7 0x1db20e8c7351071 0x8d44bc425b912e 0x167c2b48a5c8677) (w 0x1de21bfc169042e 0x1894609445b90ea 0xb3a243c85b0cb6 0x2f6c5a042cf85c6)) (q (w 0x12ca171c2ff05f6 0xb2418442ff81aa 0x13261a389fc8933 0xe4a108c2b90421) (w 0x81c0ed43938c3a 0x26345b2857c840f 0x234c05f45778282 0x4ee09d82068afb)))) (q (q (q (w 0x11920ffc1ff19a1 0x81e2fa85f30b7a 0x28fa2c7c075021d 0x27321c8c3910d52) (w 0x47c0c1446988d2 0x18d441d88328307 0x198436784d10db2 0x1756178876c8b3f)) (q (w 0x6840f681e50955 0x1b403586368957 0x13dc19385ee8beb 0x291454343278a26) (w 0x144e10581030d4e 0x2230ecaf919cd 0x21c6488bad11fe 0xabc13e46258fb6))) (q (q (w 0x43c3ed8c9103ba 0x32443128d8f0c4a 0x22443d642af8fb6 0x34464887db175a) (w 0xabc06888fb055e 0x23ec64842af9922 0x16a401f823a8c4b 0x13845c286b5072a)) (q (w 0x2f3463f81cf069a 0x24f41fa87fd0616 0x1b1c36286af0df2 0x1df43fe834d1b32) (w 0x1c4c312800b01aa 0x3d407884f109da 0xfe3fe838b1922 0xce435b86c31321)))))) (q (q (q (q (q (w 0x1c4c06a83f5007e 0x3d407884f109da 0x1ddc3fe838b1922 0x1db47648c9101ea) (w 0x1dea01fcbcd194a 0x230c01fc03f0bc6 0x8ee1e58c90839f 0x8ec01f8971021d)) (q (w 0x1f6c64881cf0312 0xfc1578c9104e2 0x2c8434d403f9afa 0x211c22e8463007a) (w 0xfd4222843f0692 0xdc35f403d807e 0xd24225839508c6 0x73e01f85ac806f))) (q (q (w 0x8ee01f8e9113c9 0x1ffa138c44307a1 0x169a157c03f1312 0xfc32d4395807e) (w 0xd2621e83488797 0xf4673580db164d 0x71a225c61d14c9 0xfc0e241c7807e)) (q (w 0x72601f81c8838b 0xbb2177c03f05dd 0xfc17442ed807e 0x9ae01f826a85d3) (w 0xbaa136c03f04d9 0xfc13442eb807e 0x9be01f826e84d3 0x294a231c03f0c69)))) (q (q (q (w 0xfc52645a7807e 0x187601f86d88b5b 0x1982312c03f0c79 0xfc3364635807e) (w 0x196e01f87268c7b 0x19ba32ec03f0e7d 0xfc3394661807e 0x188601f86208cc7)) (q (w 0x2d2a336c03f0d01 0xfc35c466f807e 0x19ee01f8bd68ce7 0x3fa340c03f0df9) (w 0xfc58540ff807e 0x1a6e01f873a8d2b 0x192a354c03f0e89 0xfc655464b807e))) (q (q (w 0x1ae601f8cae8d6f 0x212a35fc03f1089 0xfc42c46c5807e 0x1b6601f885a8d8f) (w 0x18aa37ec03f10b9 0xfc436462b807e 0x1c9e01f88848e43 0x18a239ac03f1d59)) (q (w 0xfc48f4629807e 0x1cee01f88da8e6f 0x22e239fc03f114d 0xfc4814745807e) (w 0xb6e01f82da8f47 0x6d201ac03f0069 0xfc29141b5807e 0x7d601f81f48a47))))) (q (q (q (q (w 0xf1a308c03f0c21 0xfc2c643c7807e 0x1c7e01f871e8b1b 0x24c23edc03f1251) (w 0xfc4ac47fd807e 0x191601f86449077 0xcda422c03f1531 0xfc3344337807e)) (q (w 0x1c3e01f870e8cd3 0x2d1a423c03f16a5 0xfc2c0484b807e 0x14e601f85388b03) (w 0x261242bc03f171d 0xfc2e64859807e 0x216e01f88728b9b 0x1b8207ec03f01f9))) (q (q (w 0xfc00d46e1807e 0x157601f855c8037 0x145a020c03f0081 0xfc24e4517807e) (w 0x177e01f85de893b 0x117a42ec03f1311 0xfc1e7445f807e 0x157e01f855e879f)) (q (w 0x23ca1d8c03f0761 0xfc0b24867807e 0x180601f860082cb 0x121a436c03f1369) (w 0xfc5194487807e 0x67e01f819e90e7 0x2692349c03f0d25 0xfc0c54885807e)))) (q (q (q (w 0x128e01f84a28317 0x284a0e6c03f0399 0xfc1c24893807e 0x226601f8a04870b) (w 0x28a2453c03f179d 0xfc4e148ab807e 0x230e01f8a1a9173 0x274a215c03f0855)) (q (w 0xfc0d448db807e 0x173e01f85ce8353 0x11a1f8c03f07e1 0xfc3184047807e) (w 0x167e01f859e8c63 0x9b201fc03f0ae5 0x1bfa2b9c3cb0d06 0xfdc6e646ff8206))) (q (q (w 0xbc666082f087ef 0x66a019c11f0065 0x40c543419b8cae 0xc5642083148caf) (w 0xe42420c3a70c95 0x1a40e2439180d2 0x1ba431048e983d6 0x32421648eb9a56)) (q (w 0x55c2ab8aa2885b 0x9aa2abc58b0b12 0x9ae14385f30b4a 0x186a03bc07717a9) (w 0x169617582a304fe 0x9360ed89610499 0x320c1268d4f0bc1 0x76c08180050006))))))) (q (q (q (q (q (q (w 0x17860a0808710de 0x2fa2f9c0350ee5 0xba30dc3d30b22 0x27ec017c3410666) (w 0xbc26e434189ba 0x76c2f184ed0c36 0x50404385e11d92 0xe601c831c805f)) (q (w 0x320c1268121005e 0x17842f180770006 0x504043886f000a 0xc5c2a28a00805f) (w 0x13b430d802f05ca 0x3b242f185dd03b6 0x21c0a081dd0bc2 0xc7624a8ce6805f))) (q (q (w 0x1a242a286231401 0xf7c01c44d789ae 0x1dc09081dd09ae 0xbc6db85dd0bc6) (w 0x140018c83049a 0x3b240a0808710de 0x12441a040398bc2 0x17842ee802f0072)) (q (w 0xbe0688141010e 0x2e7a01cc6bd0729 0x10c151407786a2 0x282c3f4424d8542) (w 0x166c0b482988683 0x2d12248c2f3143a 0x287414c860f02d2 0xed43a6821b05e6)))) (q (q (q (w 0x227439984cb074e 0x19743bf83950c6a 0x1ddc23f84bf0a5a 0x82c24841698f0a) (w 0x12fe69380088923 0x22e2217c7b7085d 0x31c19c40418082 0x3f607e86c489af)) (q (w 0xe522f0c5531171 0x18ba30dc30b1716 0x8d415046238196 0x3932437c16d0c5f) (w 0x193c3e3418d831a 0xcbe1978d9e8c9f 0x16aa45cc69105d9 0x86c32b44f589ea))) (q (q (w 0x23e6098826c91e7 0x9ba481c7a10ed9 0x88445f49118d06 0x21dc42f42218cae) (w 0xa8e1e5864d0546 0xf2a43bc0c71735 0x9ba45fcc3d1222 0x45c4084911824e)) (q (w 0x77248cc7e70ebe 0xe220eec1db196a 0x1db248fc1df0b32 0xd4c41c49239b22) (w 0x24a62dc860a86a7 0x17c2106c20d0ed9 0x15b42e5485990b2 0x1b8432386608b97))))) (q (q (q (q (w 0x1614262860e8c8f 0x181c2c244c58b82 0x17bc26283bf05b6 0x239438487290512) (w 0x110c33186350e4e 0x369418d83768513 0x98415042db8006 0x17d431d884b02de)) (q (w 0xb9c14282810252 0x19dc2d341298cea 0xdde0b7856284c3 0x3e00780110d35) (w 0x460218045078d 0x1f8c40780ff1005 0x8d43b840438f22 0x3fe0bf876c808b))) (q (q (w 0x9ba0bfc5f517b1 0xe5e0988e29072e 0x1db21dfcd1f1019 0x12443b6415982b2) (w 0x158e30e8784898b 0x19fc46c826b0869 0x67c3bf426b909e 0x170636586ce8b0b)) (q (w 0x181e24082cd0ed5 0x9b233bc0670c49 0xc9418946e1824e 0x118c34086bd174e) (w 0xbe40574313872a 0x1abc5908489075e 0x1884231868111b2 0xe143a140af8cc2)))) (q (q (q (w 0x40c0fe818285f3 0x2be05787848307 0x1b7c34f80db0df9 0x198c4b68e6b09c6) (w 0x236413583be83fb 0xdba135c8d91b02 0x337c1d9843d0882 0x2264192c83f0616)) (q (w 0xdbe3ec87d50f9e 0x1f4451a861d0fbd 0x1226221861c877f 0xd1237ec6731c85) (w 0x18a440f42018402 0x193c58843458fee 0x237a327c66312da 0x18d434889e102a6))) (q (q (w 0xe123a1c6631166 0x28d444c49318876 0x19961fa866492b3 0x22da4b0c5eb0399) (w 0x1434144496d90c2 0x20ac1d9858c8513 0x1ffc40688311046 0x337c45a87fe92e3)) (q (w 0xe761ce8ac4930b 0x26263e98a350705 0x142c44d88510bdd 0x16e42cc859503be) (w 0x226c53385ee90a3 0x1cf439c8697109e 0x16e442885530c16 0x9c419682068bdf)))))) (q (q (q (q (w 0xa1c40189c71cc6 0x122c2674207901a 0x1064605432d8752 0x223c5f283010e4a) (w 0x3a607480088753 0x106645a89851061 0xa82245c56f0999 0xe9c4bb44cf82e6)) (q (w 0xa7c137456f8012 0xa445d085748e4b 0x1f7a148c49507b2 0x1f743eb87d9079e) (w 0x1cf63c085748e73 0x213e54b828706a5 0x204c40188dd1b31 0x1b4c2238aa490a3))) (q (q (w 0x111e1d9862919be 0x18d434886930f85 0x1f442dc8d7891bb 0x18d439987dd0fbe) (w 0x9f40938e64930b 0x18d43998d78931b 0x5cc2ad853c9323 0x5cc0d0853c8ab7)) (q (w 0x17b4009861082e7 0xc2c34d84f7026a 0x162c413413589c2 0x1a2c16941a18bb2) (w 0x2572169c31d1406 0x28c44fd431d8f52 0xe8a29ec4a707b6 0xe9c50045d99316)))) (q (w 0xc5e00a8271062e 0x22d4138847905c1 0x278c38382e485c3 0x19c387468b87a6) (w 0x1ea61a6861a8e0f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(7,517972787932028935),(8,58830448975883),(10,1035928528602734689),(12,130868802688602808906743815),(13,123151477047328),(15,1139547611097399374),(19,14698274955),(23,1058469619772547207),(25,64080743203950447631237265),(26,35737886392352),(27,31608697295080418924138855075098449855793770676230),(28,343),(29,126457729998987),(30,57495885442121480643095486070796730374),(31,63779392675890),(32,307043890308155370335036063782),(33,623989487689375270816709279792),(34,102262299353139),(35,70730204155719028157448218),(36,1139532214645448737),(37,9187564032779678744752),(44,15032918049),(49,826976288808747867348331462673),(51,136352328237113),(56,139104395567159),(57,1058472370161983627),(59,13355924648407215857675),(60,8634062610483520036979),(66,8486434621845811880075),(69,1058472919918043271),(77,1013430327245717661),(79,1139532211491332129),(87,623956237764764398130567888928),(90,1040434329803448366),(94,9335169526510873321587),(95,8707921672962785812686),(96,950359589014364275),(97,747786514375157185341655736334),(98,990908476791406732),(102,9262120979),(109,1824007880823758854),(112,8265073695707928616993),(113,4169428074854378496017),(116,8117553767071521751154),(117,8080516178031825715357),(126,4612122903327518466074),(127,102815948431406),(129,1581239),(130,990878239617548315),(137,13577312604387052888081),(142,222104838832168),(148,71950834144088291674063033848939421714),(149,9150639026582431858895),(150,13208413748962376736809),(153,777520040665255826518918438959),(154,487333201014085295931335471298826444587048),(155,100616656707630),(157,1085494515534733454),(158,4237642543515028428393852329292736487647207468),(161,824254950284402785),(162,12765709912188456771610),(163,1117019163707097185),(164,12323505961778699968526),(165,1035934028912550033),(166,76472860102853946772422715),(167,1819518574713471015),(168,1558308699163549722),(169,6368961373794592712843636861444142),(172,1058448727105191982),(174,8560329705973257412745),(175,1053970418393014441),(176,4464621008333423509521),(177,123155772473377),(178,76170370280914673854210112),(180,623996741244247890159756501025),(181,1049453074198962316),(185,13355924648405873598509),(189,777520043248326983419626479671),(190,32038452888361113923944458),(191,23878683248332630254567439),(192,132502896615563),(193,1058472369222705325),(197,4612203994514123972650),(198,1062978719373975691),(200,128658296430691),(201,113811668549771),(204,9150566931048664883227),(205,1085496718316134573),(207,4464621025926280831008),(208,911198831170347113478928072752),(209,15680218877804174196748),(210,9150684067525970772082),(212,4362534960),(214,9003069574291767058546),(215,1540350377290588182),(216,981886983818297482),(218,11806925119050203201568),(222,3288653839),(223,106114953125934),(225,70730462468694406227099762),(226,1360113478899417102),(227,1360113478899384334),(228,1360112928808026126),(229,1080990368231456839),(230,5503500310),(231,57181517660198),(232,1135043460572610649),(233,792729753094529159),(235,139103322177693),(236,626468692313846356369715372049),(238,833264898855452814),(244,827018908129880225243970019375),(250,14316114619604186431505),(253,33851841631294956146851856),(254,156547503123621810774721815406921537290246),(255,6457139642003507781767),(256,8892366574258851537069),(257,136902151102633),(258,127005338443921),(259,281388759007465396295782325568666292122639438541324320),(262,132503030603822),(264,1085496166010282159),(265,1058442131310518414),(271,1080969475833340078),(272,623996742055954217932917276816),(273,1121528814138679501),(274,8634112159971199967296),(275,8634112168222302503083),(280,8633913987295756763182),(284,8301971678660090011788),(285,9297861653862831218720),(286,34456525915544702910005266),(287,72844680538322124993282214),(290,842273747041992818),(291,102816350888050),(293,819754100241612915),(294,172627285393419),(295,139103322177681),(297,869290946491195534),(299,1058448727910498350),(301,13892796462),(302,777444178356398158001060528134),(304,20771337609745171374369273957776424987),(308,1396146674501828646),(309,1042420474522751468967538647062),(310,1396146674501730326),(311,1396146124410372118),(312,1585333595798110240),(313,113259361722383),(315,842273747042099354),(316,8670951612624504545455),(324,37783396483986388672765985),(327,76171477229708371712434272),(328,1139539363686473843),(329,9150512881256066572303),(330,96217603424401),(333,136352328261800),(336,172627285393450),(337,2176963524518440288262),(338,172627285327898),(339,517946396431958042),(340,139104395993304),(341,132503232192558),(343,9150512855414859218976),(359,76171477202666979987226671),(360,1139543212648366273),(361,42041866001037801908819393397038465180),(364,1058472370161959051),(365,70730683825116388485349511),(366,96723215973965195295186976),(367,100615649910926),(368,106394143082204136831983648),(369,132506252320925),(370,1085491219147604110),(372,175926222979120),(373,175926222979104),(374,175926222913568),(375,1441187618644951072),(376,8633913992795529773191),(380,103371644061222677013790742),(383,85219332284463),(387,67797402372312750923445173886997069834),(388,8633945523490546639020),(390,8486322022506594091054),(391,12322888955985366491143),(393,34760380886610823061553184),(394,8080651302515938771098),(395,479158783581195780647959141068336834289696),(396,8560329705973458714759),(398,76473708761182573151199346),(402,58492806419150407278871016666615636000),(403,113652235457531251960594505),(406,12987070831176561827872),(407,36271648864110448331882540),(410,9150670557827942711495),(411,1080977166776893472),(412,12618090917005437296662),(413,111830250545370408382062647),(414,106114684649640),(416,8633941019883402027051),(417,109413622014098),(418,72544035606949261717733408),(420,240187873967636276871535149062),(425,623996741834561727563032961079),(426,12175328513094859710491),(427,8043618171438351753274),(428,1558357077675171866),(432,1058466322848080019),(433,1062978718568669323),(439,3925385812065101429113193698000107013702893600),(442,1630361895557537869),(443,2515288693821337037996725352390699),(444,33853944816850376856010792),(445,102262299353114),(447,9298244493372705677481),(448,1117025214175879373),(449,12987070831177367224352),(450,63228026224662),(452,1080969473349263407),(454,871584749913169861407822020640),(455,1504246261309063238),(456,240186966941230172021448769553),(457,100948663623589305692340238),(458,428),(459,7261870236191087621675607182925846),(462,8634071641874446803142),(464,139104932864145),(468,626472622171607635956560248947),(469,221207),(470,76473450488742895968469198),(472,36574175403863393710907425),(476,9150666050926625734753),(478,1824019977129828369),(479,623996741465770997559727702048),(480,1747449987371507729),(481,1085494517749522601),(483,58830449360938),(485,432),(486,96768433111086),(487,563016481593237611),(488,7504776311600451459762425027584006),(490,9298172442926432616593),(492,139104395993307),(493,123709286916241),(494,139103322202299),(497,106390084321065885076414496),(504,63228496027733),(505,9298244509318241591471),(507,136905372737693),(509,1135039063265132714),(510,12987016787981905428497),(511,12987016787981637378080),(512,114363102445614),(513,11745337483),(514,136352328237088),(520,911161652310523858267926855728),(523,70730241049186286936604787),(524,106394622792125094088638496),(526,9335133493865563725938),(529,111225787599529899735916561),(530,842266599142613106),(533,11142315338119445266446),(534,826973266125254940452681342999),(535,1058472919918043274),(537,188022394601542),(538,188022394601494),(539,927847637788606608),(540,188021991850006),(547,61151627521332319459823603763085172768),(548,1035941176878358592),(549,9335137998015014060238),(552,12987642854858415677472),(553,1139547061341741273),(557,106394770294026694112182304),(558,1558296054712647754),(559,76171182126824892633342016),(560,1558296054712582170),(561,53332488683552),(562,33853797224871843798065196),(563,8486430074260350001227),(564,9335115471219240378523),(565,4126125166683064173642484422395012804478689324),(567,1058459724167897239),(570,990912328102002771),(574,1747449987975569480),(579,69520835506133846121111594),(580,563016480385097760),(581,123323420671523352381849632),(584,9150670542432296681647),(588,8633945523490546639005),(589,8892371074009718390919),(590,481935193277063238),(591,127005338452103),(593,554653359365779911012006977562),(594,136904298856605),(596,114363102445713),(597,37480722140570882396266543),(598,1135030266232520905),(601,58827831894042),(602,871585959134056323021737304096),(603,986391132329042035),(604,100953940049995798590119950),(605,12765628834750780792858),(606,4243233078743476396079),(607,91819019976842),(610,9150670542432296681518),(611,856725237389638863760793190426),(612,114363102257227),(613,1585320401323098192),(614,123323420671523352985853984),(615,1414189110826254381),(616,1585320401054597152),(617,8486484144393913065499),(618,8486322022507198136366),(619,12618253053189897805903),(628,113809789468807),(629,132506923425997),(630,15436898419),(631,15705333875),(634,111829918476949987696984103),(640,1085495068377948360),(643,7637848362908904669318),(647,13577312604388663763017),(649,76171218979795491645505711),(651,517290348698313165347014245000251636719668),(652,1058448728984215667),(653,563009333223759931),(654,9298240006267967332527),(656,1058448728715903022),(657,747788327911460538984306098190),(658,886437612163876186140134916160),(659,644071375254192175),(661,1121528812326428718),(662,15033958433),(663,70730646931628243549544618),(665,1117024664621424808),(667,940939013525403961419945697309),(668,3948067145969863876622),(670,9335169517713907490961),(671,188031051546646),(680,1558330689328922698),(683,61146921975065359761710769291420704816),(684,103371644061172647422713878),(685,13356005718149585920045),(686,563013732679770189),(687,1441214007528063023),(688,33853944816841031007174696),(689,1134960438518939680),(690,1058448726903808046),(693,9150670557278186627245),(695,932328145792614481),(696,292766414526455825),(697,30790016876566),(698,139103322202320),(699,71032730817071915745009831),(700,623994324019996184319509495980),(702,71335294344914990272250065),(704,37783101264017565820608544),(705,12987070844371908952093),(706,8854982144266173079584),(707,2535598340221989594370845293576240),(708,1657386792527724592),(709,1657386792259289136),(710,481941791085035599),(711,84672462856327),(715,9298276029017134923869),(718,6125901788082387373775800200724527),(719,623994323392437524115768410144),(720,136904298954897),(721,72846451641939178571522217),(722,6491148554827686996453195568644122),(723,563003285842837578),(726,563016481593032760),(728,8338914725095779025010),(729,134705409843314),(730,1099002567986659442),(736,2891835),(738,2535598340524442603861469882122289),(739,8043645193034236928064),(740,307045401834279191255468556294),(741,9335174026811630264434),(742,58332847759930375180304398),(743,74961665939339014528516128),(744,563012079788113946),(745,9335169526510537777267),(746,8633913992795328397358),(747,16645005533),(748,1085484072321990798),(751,563016481593114715),(752,1067416340786896938),(754,136354878374003),(757,4243124977508542398470),(759,4888575735319791783350985038454816),(760,1693419988130267192),(761,105556874756128),(762,1751943688910684175),(763,4132543599405718667321),(765,292766414593564689),(767,1540350927046230038),(768,74961665939322517894856736),(771,1139516815107137627),(772,8486430115490425069607),(773,208915598835820),(774,208915598835804),(775,208915598770268),(776,56630755057686),(777,4612194960923368357905),(778,68010194627865137105731722),(781,56630151036942),(782,563003285842886688),(783,792727003308638254),(784,424),(785,6936809416135193485118697044631562),(786,30790016974870),(787,936862531476611143),(788,508960090113040416),(789,544997684231733304),(790,8855364976076176875535),(791,1414193508872806442),(792,96723216163142775775952928),(793,9298212941231439978587),(794,413),(795,213856219643910),(796,1035941727305842822),(797,213308745809960),(798,66528238829624),(799,222652312666118),(800,224851335921670),(801,224853617901608),(802,65894057930196371574030368),(803,299615947804099218073278840870),(804,3481969),(805,53332488618016),(806,3547451),(807,594281949503914148650256588912),(808,1139540463198052466),(809,1085468127255675049),(810,3186971),(811,9298276011972557668508),(813,68727597858924),(814,508960090381549647),(815,3187043),(816,420),(817,416),(818,4612208499212188868637),(819,3186983),(820,1080959577744744480),(821,130872714015390714592428087),(822,481935743771099215),(823,940931148534689195368192213057),(824,463901001343385614),(825,517970588104065103),(826,3547439),(827,9150449851747642261526),(828,205064556347464),(829,11806479223652350337056),(830,13651153631026661310514),(831,3449143),(832,53332220182560),(833,3547447),(834,1139540462795399282),(835,940939013525403965817992208413),(836,990912329109028979),(837,623996742093032377857737351310),(838,1711436585998639196),(839,130307833077937),(841,1441218405574565920),(842,563012083009781840),(843,3547457),(844,3285347),(845,517972787932479526),(846,8486322025807008301102),(847,222656742391880),(848,1058469622188712051),(849,11806479192865622130736),(850,3187019),(851,136905372737755),(852,63779392733266),(853,76171477306278366437310632),(854,11142342363015744405542),(855,3481935),(856,3514703),(857,3514715),(858,13651108587333000847410),(859,68727597850716),(860,4612194984014454849553),(861,9335174030111171772494),(862,3514711),(863,563012083009585200),(864,109412029908202684592807978),(865,3416411),(866,4362469408),(867,517972787932512298),(868,9335169523761758806131),(869,3383355),(870,911181903773496907051444265040),(872,120406322323590),(873,12987052816778052313120),(874,15503982681),(875,7464540824947335925644485429248047),(876,26391433527334),(877,222659225526348),(878,12080996520),(880,1396207697464320022),(881,8670956116774760267930),(882,14698340499),(883,3449191),(884,3481959),(885,9335137998014611030184),(886,76473450479735145682534568),(887,8633913996085943459883),(889,12282183818),(890,9298023790046486437952),(891,8634062628076712738963),(892,3481963),(893,76473450479729097831727248),(894,539785382701146987553343807567),(895,7121285479051029528691),(896,6899902034917157068915),(897,33853944816845430664527916),(898,139104060383445),(899,1116998272918495264),(901,9150666048179390709904),(902,131949516365927),(903,4362534944),(904,1414180314733232157),(905,71032730812578761746538634),(906,1892466),(907,136902151110828),(908,14698537099),(909,916146359718113031114648567858),(910,8634112177563386011744),(911,8080367511959618453526),(912,508963937799495697),(914,93693927983656080322551830),(915,66527433523256),(917,139104932864207),(918,9335106467319728660618),(919,36573880323514957748928556),(920,100065692762255),(922,1080977166776893528),(923,544997684231667760),(924,76171477301774763856650298),(925,76170370280882236046180384),(926,9335106467319594475634),(927,11807033199941621514272),(928,28724166703),(929,309519770349661499355042267168),(930,50583642456090),(931,1053958323832209555),(932,13577312602188029493265),(933,35738087718944),(936,1080987069696835665),(937,8486322008206566809616),(946,106114751733806),(960,9335106467318923386994),(963,1139544861915750605),(969,136904298438801),(973,96768432914478),(975,9297807598024261525520),(976,106115221545105),(977,63228093358106),(978,463901001410535438),(979,91282533105685083189534734),(980,481941791085027342),(981,8855446057364291846193),(982,842273747041992855),(983,8043645193032022056987),(984,1581110),(985,9335137998015013798062),(986,9150422825756194070571),(987,13892968595),(1005,8264979062936450842656),(1014,916146359718113023418067058738),(1022,508963388043436046),(1029,129206576603275),(1035,3959832602),(1040,13577857549290095378480),(1044,129205167022126),(1047,8855473062466562695215),(1050,79172420902959),(1051,91268994965550),(1053,8634112174262502154254),(1054,11142315338119512449038),(1055,12322934004627232383050),(1056,114905475416096),(1057,579425459663898580503449682054),(1058,74962256262181963698995232),(1059,1396148323769171987),(1060,9150621011627119288416),(1061,960732746783178471124440047654),(1062,1058459725644046478),(1063,41875712499088503712552542970529128503),(1064,856725237611053849034976133146),(1065,71335294263840300300902575),(1066,58827831918639),(1067,563016480385097808),(1068,7708246677015855167254775164575800),(1069,37782879758955350617096239),(1070,66526963695648),(1071,3959767066),(1072,8855473062466563088465),(1073,12987435648586110173216),(1074,13892796551),(1075,66524816007200),(1076,119311240405195),(1077,63225878470682),(1078,1116992767508480032),(1079,1414224298956513335),(1080,11142297321521979711530),(1081,563016481593106461),(1082,106394770266998495117058080),(1083,11437661432469533425719),(1084,1058472368484507787),(1085,139104395993295),(1086,7505115550093174195750185911320626),(1087,1504258905759932430),(1088,71031291772857637833588850),(1089,11437526296992653131814),(1090,62266763696777452650233873),(1091,220455571390504),(1092,1058470171944525939),(1093,123709823869082),(1094,1139543212648317130),(1095,9335169526510470668403),(1096,842269349062525062),(1097,517946396499173398),(1098,132506252411087),(1099,13892968602),(1100,72543814246066556087255072),(1101,11806479192865622065184),(1102,3514721),(1103,1823996883291488266),(1104,827016490278295039179135508494),(1105,1085491220086915229),(1106,96767426256942),(1107,563003285842821152),(1108,139101174333608),(1109,517964540789874717),(1110,9298240005718076661856),(1111,120408805351558),(1112,11745247375),(1113,3416379),(1114,1585333595798208544),(1115,106394622747098993755029536),(1116,226503757791264),(1117,85771571175457),(1118,10537361542),(1119,569520124632220564321810636822),(1120,3099395317540793450536),(1121,614088989394430290376474165304),(1122,139103322177743),(1123,1013431426891784399),(1124,139103322218696),(1125,986391135013691527),(1126,9298276019114752237646),(1127,3481903),(1128,864771402401169472),(1129,123709286916303),(1130,129207784128651),(1131,14698111110),(1132,3449175),(1133,70730646787462470421659686),(1134,8486321995565874290720),(1135,11806479192865622130720),(1136,139103322112157),(1137,8634058125027579355278),(1138,3416445),(1139,9150593972441799458873),(1140,11142189240628413808657),(1141,517972787999858726),(1142,12986944727088460570656),(1143,13893066891),(1144,106114953126063),(1145,76171477306255823495987345),(1146,11745312907),(1147,78624410157102),(1148,11437445227251558113302),(1149,12550627462),(1150,100065894056075),(1151,102816082477195),(1152,113811198787734),(1153,106115221299246),(1154,8634062628076712550547),(1155,126451555590243),(1156,842273747645841542),(1157,120406926246022),(1158,436884901942657053),(1159,1441187618846343200),(1160,1396207697397170198),(1161,936862533691826311),(1162,12987642854850899345440),(1163,74961887183172657987985472),(1164,8486511185785705512993),(1165,1117024664016519257),(1166,6899902032168378056819),(1167,8707800057076181770287),(1168,1035947768780996691),(1169,132502560841774),(1170,123708951314577),(1171,13208413754460270542886),(1172,1711436585998639212),(1173,129207382007947),(1174,1558357079218675738),(1175,102816418226315),(1176,119304729878550),(1177,1135030266030686301),(1178,138554573168849),(1179,986399379404505203),(1180,1040445877024571527),(1181,136351858475181),(1182,3449203),(1183,8634058125027579388042),(1184,8634058125027579117706),(1185,9298244509318241452204),(1186,492770742851743850281249112283767907377248),(1187,1085473625149415596),(1188,623996742093032377854448730280),(1189,623996742093032377855052742828),(1190,8634062630277010899082),(1191,123709823869115),(1192,1540357522304155727),(1193,12013748371),(1194,8486484158686758821927),(1195,1135009373095297180),(1196,74962256262181968127934496),(1197,98967926169768),(1199,1163287),(1200,34759421543317450178772998),(1201,8633918497494601515146),(1202,3800385095994014294027),(1203,8855274904080005603375),(1204,32340684347767820887670790),(1205,1139543211708735664),(1206,7140022271288909225882927508496416),(1207,13892706350),(1208,614090803668837668371406192737),(1209,12282159242),(1210,14698127502),(1211,114363102060679),(1212,13651153631026661179442),(1213,8633913992245169733770),(1214,1630433364417462346),(1215,76170591763467142023053466),(1216,136343804387383),(1217,14698340497),(1218,76171477202669179010555962),(1219,120960977617083),(1220,871584749322702903815969390624),(1222,886420685468344603951462367311),(1223,1261591),(1224,68727262158939),(1225,13355827335),(1227,13893189767),(1228,13208332681418425950255),(1229,13892763783),(1230,129207784136843),(1231,129207784259693),(1232,1058466322848465038),(1233,72846488503903778604712080),(1235,1711506404987002972),(1236,1139543212648317098),(1237,1058452027854938254),(1238,132505111371949),(1239,12953174150),(1240,139100771680424),(1241,747788326361744865268194467854),(1243,869293696008683665),(1245,102266259734699),(1246,2040035),(1247,1859767),(1248,1085491219214639249),(1250,109411541598346),(1251,1117015867520663641),(1252,16980074664),(1253,136905372475561),(1255,11745468558),(1256,9298276025714439290973),(1258,9298240006267967209642),(1259,8633913992245169840270),(1261,61479310120983582144144381721146966065),(1262,3416427),(1263,85771571437601),(1264,562985691509030944),(1267,7261682063565781206096727329161263),(1268,1085497268072218825),(1269,7261682063566002567025611843829807),(1270,123709756735695),(1271,1085491220020134095),(1272,139101174431919),(1273,8634112112688173015079),(1274,172634801659954),(1276,911194596387658596399815712833),(1277,136354543042760),(1278,114363102478511),(1279,990463861641951598581708652594),(1280,9150670557827942711496),(1283,136904298930380),(1284,995414828620832910),(1286,264950300866598327018450124818),(1287,123709890977992),(1288,129204361674891),(1290,131957302051020),(1291,9335151511563212128460),(1292,113813011087535),(1294,12953493680),(1295,132506252378321),(1296,10335953035),(1297,15101264077),(1298,16644841677),(1299,1878064270491967514),(1301,1204366),(1302,79169199677487),(1303,8264789916149141086255),(1304,15101296841),(1306,1117015865373171770),(1307,126447528566823),(1308,4243165518151660650518),(1309,119310837670022),(1310,12987016787981636993041),(1312,101716906573991),(1313,1499200),(1314,15101288605),(1315,120410617782426),(1316,123709555335325),(1323,8634067138824709456076),(1325,8670992152169519997106),(1327,13356005721448725102666),(1328,139104932995265),(1329,93469629595694),(1332,9298244509318241820880),(1333,7121253956603356496011),(1334,1058442681200550027),(1335,86322065784966),(1336,12765709902292852490266),(1337,114363102093451),(1338,1139516818261286945),(1339,1139539913509396685),(1340,1139539913509298381),(1341,3800385093794521276433),(1342,136902151184556),(1343,85219869155383),(1344,8670987639222433071242),(1345,842268247806033966),(1346,104576326629737570018746397),(1350,14757935755252007075892),(1351,114363102478471),(1352,12953452601),(1353,15637946537),(1354,132505111371945),(1357,13208413754460270772294),(1358,1058472370229600461),(1359,132503030833198),(1360,1058469622188753101),(1363,36272091640008665385730100),(1364,109411734719758510718410799),(1365,74962293209726507833467080),(1369,544971292731113504),(1371,15101239504),(1373,827020116169976890161529176111),(1374,123709555286161),(1375,98416425255046),(1376,9298140911124588765262),(1377,1228939),(1379,113809789468811),(1380,225330477507078993498721181706),(1381,12322934004627232382990),(1382,12483674283),(1383,4206335084793312657414),(1384,1540287703315791951),(1385,1053937981860438159),(1387,981886983818403975),(1391,8855365002463449587776),(1394,8855274878243026100282),(1395,7464540824947335871627681333772336),(1397,8633913997743332073614),(1399,108203325485551235583762511),(1400,9298240006267967471818),(1401,9799082127),(1403,824251650273296430),(1405,3911169165215450349574),(1407,12282110087),(1408,16980123816),(1410,106114416181405),(1411,124526480408516941180502096),(1412,13893034119),(1414,111225787599529900205940815),(1415,1058448728111824942),(1418,1121502422168363180),(1419,7261716727097430491967127309467727),(1423,12953542824),(1424,1504253408134668358),(1426,116008611299462),(1428,1085496717980950733),(1429,1630361895557636173),(1430,198465338834984),(1431,896306371543924372040243961903),(1432,8855419053355559501905),(1433,76473192009122789901680778),(1434,132506990739537),(1437,1837517581872365639),(1440,132506252443860),(1441,96718677800186443045756969),(1446,13577366650333038239821),(1447,9298244509318174744777),(1448,1139543212648308937),(1451,116008611340426),(1452,132504104665233),(1453,1261583),(1454,1139544862318362829),(1456,8634112156672665083962),(1457,8634112154473641828406),(1460,9335137998015416770772),(1461,842273747646120104),(1462,225330477507074489898825342982),(1463,130306826453197),(1465,91277847448039477437923375),(1466,1058466323519627468),(1467,13892796561),(1469,1035947225267167434),(1470,97318255845422),(1471,123709018407069),(1472,114363102052491),(1475,136902150955153),(1476,1842034374364004401),(1478,9187514482735060926480),(1480,1139543212648243404),(1481,13577312602188029632529),(1482,12765583798204147130397),(1485,11437499272096421175318),(1486,109412398870107956041179215),(1489,14698127495),(1490,113811735658631),(1491,1540294300586934342),(1492,7342856270845887814182767992504394),(1493,136904298848413),(1494,842274297670394003),(1495,916146359717779714712833245200),(1496,139104932864208),(1499,9297667955645594591264),(1500,8633940996796946661425),(1501,8634004047191259602959),(1502,79172421034033),(1504,9335137992516986142927),(1507,106114953126033),(1508,12323339334091656667215),(1509,13892763793),(1512,12765561280206010277917),(1514,1085463728604979342),(1516,1747432393037717551),(1517,123709890822301),(1518,1819489987075645487),(1519,120410617757883),(1520,102816485294234),(1521,1085473624813813926),(1525,12953387165),(1526,932356186829086859),(1531,8043428983966091452445),(1533,74962403881183749829214386),(1534,1117016417411735764),(1535,136355885293768),(1536,8670987648019868237962),(1537,123708950847630),(1538,109413622153383),(1539,1049465169229701254),(1542,1085481323207401670),(1544,123158188392481),(1548,1135012671227568284),(1550,67707557569739948162424879),(1552,11437499272096421175334),(1554,1058466322848104590),(1555,14698029195),(1556,13651113095329869160503),(1557,129204025663563),(1560,70729023428980979902038154),(1561,11806479192864816627729),(1562,120410684416142),(1563,139102919409821),(1564,12215050379),(1566,8486511180284925698087),(1567,1414162722278776874),(1570,1013431426153570446),(1571,15101190289),(1574,1121520017039106255),(1577,128108541304966),(1578,1121502422168338577),(1580,126458401448070),(1584,13577348635934797389872),(1587,1058469622188712090),(1588,12550643862),(1590,138553095626845),(1593,120409074057386),(1594,11745280135),(1597,1035941725024346262),(1598,8855473083357954695207),(1600,1053944579802652841),(1602,9335169526511208620205),(1603,833262149740863630),(1605,1135026963334570077),(1606,1008891537675518010),(1609,8264979100320718872634),(1612,8486335539904828006570),(1613,562985691509047338),(1614,106390084321065885076029457),(1615,828762948696924295),(1616,1053944578930204827),(1622,9150512881256066981969),(1628,53199082445646305766228104),(1633,128657558978707),(1634,1135030815786868892),(1636,136902151110825),(1641,96768768532615),(1645,1008923428546789520),(1647,12987016787981905813536),(1657,1414189110826254383),(1659,13355929156955920621615),(1660,62126769430560),(1663,8670983144970063831185),(1664,16644833369),(1666,1080981022584717456),(1671,9298280541963685331113),(1674,9298167934925336166493),(1676,10134642742),(1678,1711436585461702748),(1679,1540294300586934294),(1681,15435685959),(1682,12322888965331215573009),(1684,120410617364573),(1686,9298086833846011830353),(1688,100616522383502),(1689,13208337187767436369967),(1690,981899631557959818),(1691,9150620988537844391975),(1694,1135033563760001095),(1695,12282208403),(1696,579425459663898580501503492230),(1699,132504104607790),(1700,132505044328583),(1701,9298276032309361516649),(1702,10537255051),(1703,11745280145),(1705,12282085511),(1706,100615112999050),(1710,12322888955985366753319),(1711,2039922),(1714,13872496542763753201720),(1717,37783396483980339681173563),(1721,1040437628540108969),(1722,8080516174183870578843),(1727,1085495067438088337),(1733,792357796103220073476047437872),(1738,93469830922286),(1740,1558308699096301594),(1747,11745312913),(1752,132503030800430),(1755,8892389113150192607367),(1759,1035951624051876045),(1760,37782510950181812616658984),(1765,921139219441970303187357696050),(1766,136905372737756),(1767,8043618185734083797143),(1770,132506252345520),(1772,132506252337328),(1774,1121520017106231513),(1777,1085481872359063724),(1780,136904298856652),(1783,61479310120983581885907971940762877992),(1786,132506252443793),(1790,309514329703889416103032922159),(1791,12282183825),(1793,1085497268072161425),(1796,1228815),(1797,15975555966604409176111),(1799,7261399777570449922909246547361830),(1804,123709823868955),(1805,12282208401),(1806,9298276025712023183453),(1809,96768164479022),(1812,13208332681419029930031),(1814,932341341542989959),(1816,8486150848334338334799),(1831,7600923328665922953231),(1832,9298140877039728304144),(1841,13872496536165609381943),(1843,8855491110951476633678),(1845,13651108582384392953911),(1847,1135039612953886896),(1853,108203104088588605979025455),(1854,827000166606372321210824867887),(1855,9150639005135377129515),(1858,8855364976073895190575),(1862,9335137998015349399721),(1869,138548934877277),(1871,9298086840441269624910),(1875,136902151053457),(1881,1058472371437559947),(1885,13892821131),(1889,8670987648569691291822),(1892,1499250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25762308c2b0c1d 0x21621d8c4450761 0x29da222c28b0b86 0x14922d9c7870b66) (w 0x16cc5504787844a 0x7de0fb82ee8b67 0xbbe3e888a70fbd 0x7da42ccae50f9d)) (q (w 0x29dc4d141f7850a 0x5cc235498b8ace 0x20b24cac4e10e1e 0x265436249a58e86) (w 0x285c5b78618932b 0x16ac2d785b707da 0x136455e8a0e936b 0x1fe429b878e9373))) (q (q (w 0x13441c18b309387 0x203c2dc880c8707 0xf4c09544d18b56 0x1b0c45989c2939b) (w 0x28d41c248b391ca 0x283c62648e58fa2 0x37742d049c393da 0x28c41f545a19372)) (q (w 0x34743ef43eb89b6 0x4c4392867093a7 0x8be11788548e4b 0x8b4506818b0081) (w 0x9bc46d8511046e 0x1ee43ea813113ce 0x1984373867f0fae 0x276614487de8317)))) (q (q (q (w 0x27022a1c5430b69 0xce43e745b587ca 0xe44e0c7d50fa2 0x27b46df8b748073) (w 0x1684104865693c7 0x27ec19f8a6893cb 0x27b435383d909b6 0x22cc40049f787a6)) (q (w 0x96414c48b38fe6 0x31141cd8b7a9407 0xf4c44a84db073a 0x32c57d8e6a8737) (w 0x3545bb439d89e2 0x8244e78c30940b 0x11e43254a0b80fe 0xd844e289a0941b))) (q (q (w 0x271638c8bcb00fa 0x84c4818a1d1481 0x6dc03f820903b6 0x284e0ba82a68427) (w 0x3ea1cec0c90739 0x83c09282c500e6 0x9b413f82f3042a 0x2dc06387d50262)) (q (w 0x84c3b68b771796 0x1c542ed88e4942f 0xf2c3418a1711cb 0x286e5e580c7138a) (w 0x26da2b7c56f116d 0x26de13f82f3058a 0xb242b7813104da 0x1c546af807301f6))))) (q (q (q (q (w 0x84c3b68a1b10d6 0xf2c3418395113a 0x2dc06389c5140a 0x1f4a109cb771796) (w 0x12cc3b8456f877e 0x1db450dc77d138b 0x84c50287191416 0x320412c8a6a9453)) (q (w 0x1db4481807f1416 0xb1c64989d280ff 0x83c3ec8125058a 0x83e179821b042a) (w 0x22f45398c931081 0x4c43ea82db0012 0x1f44107827f04da 0x1ccc1e586830fa6))) (q (q (w 0x1f403f877d0c6a 0x2f2c5bb80b7018e 0x2814514807f0966 0x22d203fc2130efa) (w 0x422107c395113a 0xb6e077821386c2 0x266c04483431341 0x1c6408182db0012)) (q (w 0x1edc25f89d686c3 0x1db2420c897011a 0x1c641b08841138a 0x8d467949c581aa) (w 0x1934502c77113a7 0x1db4505c77d0796 0x1c641b088411453 0x28fe338877a9467)))) (q (q (q (w 0x5dc4e2810b00be 0x21043b6877d0ee2 0x28cc1b087150e32 0x28ce16680fa938b) (w 0x40c4728a4190f2 0x132453848e5818e 0x1f4417787df074e 0x1542838bec8993)) (q (w 0x2394420800300a6 0x43443587d30992 0x225c04687b701aa 0x1561ca86b30206) (w 0xf140b6899f0b11 0x1ecc4b387d910e2 0x1d543b684ed0faa 0x176c51a83128a0f))) (q (q (w 0x19d43e8850709e2 0x141e31a87090796 0xdda472c1030bc9 0x103443885890882) (w 0xf141fe81ef147a 0xdde402875b1012 0x31c02f872509a5 0x354084810b059a)) (q (w 0x2a041a383771b32 0x1acc27687b31d66 0x1a0c33a8395113a 0x1db431a87090796) (w 0x20221bbc6050a6a 0x28f423c81d90dd6 0x1d6c4e3820f10ba 0x7661ca889d101a)))))) (q (q (q (q (q (w 0x1ecc32f847d0719 0x137c27184410886 0xb2c0ec8e6b0626 0x141c1bb84f10bb6) (w 0x24f41ca889d0716 0x76629a80550cc2 0x31c3d585270219 0x13b440888bf0f66)) (q (w 0x83e3e982350eda 0x20543d583bd0b11 0x152c3d986df0aa6 0x26ec2dd84df09c6) (w 0xb2c40c8e6b1852 0x1d7410784f10bb6 0x40c0ec87d31006 0x198449e86350e12))) (q (q (w 0x26420ecc53500aa 0xfd42d343778b72 0xe9c4058a81068e 0x13b43e882ef0fbe) (w 0x31f464e8824871b 0x4221dec1310ea6 0x9bc23ec0c714fe 0xddc69b4507846a)) (q (w 0x4c441281030eee 0x149e1e586830a0e 0x1a1c4e58beb0f29 0x20942938955077a) (w 0x40c1c685070262 0x1a0c1ca889d0d66 0x18d439983cb0c9a 0x176c2b7438d8eda)))) (q (q (q (w 0x11fc0e883128a4f 0x7f22b7c4f10716 0x118c325832b087a 0x176c27887770ade) (w 0xe342938507025e 0x1543b683cb0d06 0x1fc4e281d90a6a 0x4bc1e8886a83b3)) (q (w 0x200c0fec5070262 0x1a0c29a81d90fa6 0x1db4330893d0796 0x28a20ecc9c500aa) (w 0x1564e281d900aa 0x40c44b87b71481 0x340434041d98e2a 0x227430388b4871b))) (q (q (w 0xf1441843d1872a 0x1c2436b83d10ece 0x2c021e2c7150c6a 0xe341d383c5152a) (w 0x191a1c6c76d1abe 0x21246308871033a 0xf2c33a88150f56 0x20443b686350e12)) (q (w 0xe343bc43c59032 0x1544e2807f03b2 0x24228891283b3 0x2343db8879021a) (w 0x110c64e8766871b 0x1b5c2cf81d11236 0x18d43848395113a 0x1f444c487de87a3))))) (q (q (q (q (w 0x158e22185628a4f 0x183c553811b0e05 0x10f422083bb0c1a 0x20e43b384630c96) (w 0x158c31a87331c3a 0x1db41e8857b0eee 0xe5444e8103071a 0x357c0ec87790a6a)) (q (w 0x1544e2807f0e2a 0x225c01d88408237 0xe3605b8a3283b3 0x17c085810d0076) (w 0x4c44b643d18a46 0xb1c6f143d187a2 0x1c442e8563874e 0x78c0f3825c8adf))) (q (q (w 0x1674215806500c2 0x15bc3ee87670f6a 0xf2c32686750262 0x158c45b40618eda) (w 0x22741e8807100c2 0x1df41e58675072a 0x271403f81d90eda 0x1c546af87790236)) (q (w 0x14c420406180aa 0x1dc2029c8970a5e 0x17c032c10b05fe 0x40c36b83bd0a46) (w 0xf2c33a8395113a 0x1db43be86350e12 0xbcc49d894a83c7 0x1dec0818b7303be)))) (q (q (q (w 0xf2c33a81e30ee2 0x40c029876d0efa 0x42a0f1c7791abe 0x97602f81e785fe) (w 0xbfe1e586750856 0x15408d871503c5 0x156030807f138a 0x22030c0910345)) (q (w 0x2c0203fc7b710f2 0xd8a048c2d11526 0x22c004880b126a 0x334c086408b8f6e) (w 0x40c046807f0416 0xa940b6895c8237 0x68e40287d509a6 0x82c4e7813b0679))) (q (q (w 0x1543d8408d811a 0x1dfc192877a80ab 0x315209dc4550eea 0x4ec3408751058e) (w 0x14d408182cb0bca 0x1541ca889d0d62 0x42463a88d68277 0x9fc31280c703c7)) (q (w 0x141c61e876d13e2 0x1f4c11a83cb0d06 0xdba09dc1030276 0x60c4ea816d0c5e) (w 0x1ac422a84ed0a6a 0xf2c3268395113a 0x283209dc0550276 0xb46613892b0ea2))))))) (q (q (q (q (q (q (w 0xdbc19eca370a0d 0x115429a813b0eda 0x1a0c1ca889d0d62 0x18a209dc0550796) (w 0x1dfc3ba83639a02 0x4ee09d877886df 0xef60c1820b0e2d 0xf2c341833d0ee1)) (q (w 0x17941de876d067b 0x235209dc13b0206 0x1ec12943d1933a 0x10ae42c82ee84a7) (w 0xb2c2f282c71629 0x255428345638206 0xf2c34181030fa2 0x35416684a28adf))) (q (q (w 0x3002251c56f0206 0x13b42b1859d959a 0x24522cfc4ed07a2 0x141c09382530ea2) (w 0xf2c3418395113a 0x15409d859f0856 0x31f41f188248b77 0x141c2b781310c12)) (q (w 0xf2c3418395113a 0x1db21f1c1030856 0x4ec2cf83e30b76 0xcac43f43e380aa) (w 0x43401e805f006e 0x103c06380cb0192 0x30a419c830b0ce6 0x200c40887f507ea)))) (q (q (q (w 0x1acc49e83e30fa6 0xe5433086b10d7a 0x261201bc13b00aa 0x82c1de82f302f6) (w 0x193434184ed0896 0x4c4269417b8796 0x34dc1bb882487c7 0x40c1df85070262)) (q (w 0xdde2b783cb0d06 0x169c06580c90691 0x1f7c4e083af0c3a 0xe5435e87cf05de) (w 0xed4453440f87ea 0x1e544128b8d0857 0x141c5ca81310c12 0x15bc1fa8377081e))) (q (q (w 0x5ec35986830eda 0x112c08183950796 0xeac0e6417b89da 0x1fd41fa830b10d6) (w 0x5ec3e988031022 0xde02a813b006e 0x4240858b5708e1 0x11e44ac886b01aa)) (q (w 0xb441ca889d0832 0x1de402a80370bb6 0x5ee7468b008277 0x1c7a168c9f517c5) (w 0x3bc1bbc109018e 0x12d21d5cd010012 0x24da2cfcba311e6 0x3ce00380f306ca))))) (q (q (q (q (w 0xe5444e859f0755 0xeae168876c86cb 0x176c02a80f306c9 0x1de401b813b02f6) (w 0x2e9c06e8ac88277 0x130423d8313144e 0x1af43318b3106e6 0xb343004365872a)) (q (w 0xe5444e841906ca 0xd962ed84f112b2 0x1de21b9c3d10b39 0x18a4419436586ca) (w 0x2b042cb84430706 0xefc2e083838832 0x15401b813b06ca 0x106661c8ac2877f))) (q (q (w 0xefe01b85db077d 0x165e11a85b9007d 0x206c2cb85db1031 0xd941df87d31006) (w 0xd9609d803700aa 0xefe11a8e6b09a1 0xdca268c3d11801 0x49c1df84df05a2)) (q (w 0x24f4168c2350a0e 0x19844c286830c9a 0x4ec02a817b0796 0x176c3bc803706ca) (w 0x29fc20b4037806e 0x1c6c3b680271986 0x19343e7823513a6 0x4ee330893d0796)))) (q (q (q (w 0x2c841a8800f12c1 0x2b2c66f8441085a 0x226442c830b107e 0x227435887d50fb2) (w 0x21fc2ab4351872a 0xbcc08581df00be 0x2e6c435827f01aa 0x337c2068441085a)) (q (w 0x227435886290766 0x1c241e58683072a 0xd443bf83658c6a 0x1df447285e70276) (w 0xd463bc803700aa 0x1a0442e83651235 0x49c1298751055e 0x1a0c4e985070eda))) (q (q (w 0x1df43b883cb0c9a 0xd442ed803700aa 0x326417942af8ef2 0x1b721a8c1030416) (w 0xd961058351143a 0x752184c20b0611 0x49c1058309034e 0x1dc44e985070eda)) (q (w 0x1df41e586830c9a 0xdba01bc2af006e 0x18a20eac77900aa 0x1ac43bf82af864a) (w 0x732192c395113a 0x211c56780cb072e 0x4c41858e2912ca 0x1b9c1e586830a6a)))))) (q (q (q (q (q (w 0x357c0ea436f8cc2 0x24ac07441d5806e 0x22d423c8e9f01d3 0x340405743738ffe) (w 0x2be18584551abe 0x160c23c80e90f29 0x2bc4128823116a 0xe5444e859f06e6)) (q (w 0x7540488d5f0e2a 0x2be3bc8055006e 0x3a63ff8ac11169 0x2b3471484df09a1) (w 0x114454a43738eda 0x208c2448804881b 0x10341b28373104a 0x1b9c1ca889d01d2))) (q (q (w 0x24405787790cc2 0x1540ea87151abe 0x77c24340af806e 0x200474f860e881b) (w 0x23dc742883c88a3 0x2e8c02f8009184e 0x2004733845112ea 0x1ccc1e586750f9e)) (q (w 0x34c08444518c6a 0x2e8c2abc0e709a3 0x4c417f45838206 0x28022cec76d0b2f) (w 0x11e41d68a5705f6 0x1a0423183ed074e 0x1af43ba8d0112a2 0xeb638a8a61072a)))) (q (q (q (w 0x173c17f83e30965 0xe9c24882cd0eda 0x40c1d68d010d02 0xeb638a8a610efa) (w 0x12d21f1c1030aad 0x1542cf83e30da2 0x330c1ca889d1abe 0x2bc0ea8779075a)) (q (w 0x1f3a1f1c055006e 0x11644aa44919166 0xf0c17f84b312a2 0x96424c82990eda) (w 0x86c5ac83a708c6 0x3a443a89151a02 0xe5435e889d0a4e 0x3a63bc877d0206))) (q (q (w 0x110c4e385370f39 0x1acc326873303a2 0xf2c31a85cf08c6 0x1df40748c8b072a) (w 0xf8c6af8779075a 0xdc02a80af03aa 0x1db201bc1030ede 0x4c40e3405593fa)) (q (w 0x1d3c3ca806903de 0x218a057c78f0f32 0x1a1c3bb40e99d36 0x7be3c281d58ed6) (w 0x1d6a11dc23b0ee9 0xeb63b4874f0a6e 0x16e461084f50be1 0x11e41ac43c3846a))))) (q (q (q (q (w 0x2c1c1d384db16f6 0x1dac3bb850d01b2 0x1acc31a843b0efe 0xd663b88783072a) (w 0xf8e03f8ad7112d 0x231416683590ef5 0x150c236435986c2 0xc045ff8705082a)) (q (w 0x222c07785b30492 0x125416384d91462 0x188c30842498206 0xd3c19184dd0876) (w 0x186c38583a706da 0x17c03d887f1142 0xc2c08188790362 0x249c3bf434f8eea))) (q (q (w 0xd3c3b681310f06 0x1af437387750616 0x1dec1ca86610d62 0x23941ac8249059a) (w 0xd3e148873c8493 0x1a0c4e989f30a0d 0x1dc41b6c3cb0c9a 0x40c1a780530eda)) (q (w 0x11643c0812a88b3 0x12ec40e4459869e 0x1f7428689e688db 0x40c1b687d90faa) (w 0x1e5a25ac6610dce 0x75c23c88ab0cda 0x254421d877109b2 0x193c3ba8b1707ea)))) (q (q (q (w 0x1b9c1ca86bd0522 0x13d622c81030cc2 0x107424a8bfd09b1 0x155e1db858c8a87) (w 0x19d417f8bbb0a45 0x18c5e845238796 0x1df43b587770e9a 0x2014269846c80c7)) (q (w 0xf84019812488db 0x28c423c846d00c6 0xb2c3b883010646 0x172a019ca250eea) (w 0x168424a83eb0d42 0xfac2b6857c80c7 0x185c05f457d9a0a 0x15bc06a87a2817f))) (q (q (w 0x2fc2be459f886e 0x2ec4395806309da 0x289a031cd5f0742 0x1dac3b8877701b2) (w 0xa4405fc663059a 0x152a031c0631abe 0x143469940d9926a 0x1f643ea87dd0f9e)) (q (w 0x14343a4874c8a97 0x77c3c1857d8efe 0x29144f286570eea 0x16ce1b086350e12) (w 0x3a145678175090d 0x249c69981cf0622 0x211c33086e70a1a 0x73e1e586830262)))))))) (q (q (q (q (q (q (q (w 0x2b3c04b80cb0031 0x2594714887f0f4a 0x1fec0e5862d0ec6 0x663418131108e) (w 0x73c3ff80e30ecd 0xe5435883cb0032 0x2b3a00cc6610dce 0x259471486110196)) (q (w 0x26e43ba843b012f 0x1db409888470032 0x1a0c29a81030b66 0x1dc433086e70796) (w 0x38e3bd836111ca 0x266c66982c511e1 0x72e081807f07c6 0x13e40e7c70d0f05))) (q (q (w 0xc4633086e70262 0x209227cc4df0ef6 0x1f5441189210676 0xc2c0e784f68677) (w 0x73e2bc84df0ef6 0xbfe09882ff0ef9 0xbfc02f81e71039 0x1dc432b81df0186)) (q (w 0x19d40ec8a450eda 0x8820ecc1030796 0x18441e41e787aa 0x15540bb813d0d7e) (w 0x2074412882f0ebe 0x249417f881f1046 0x3aec3b88a2506d6 0x14c3b684b503ce)))) (q (q (q (w 0xf2c33a862103b2 0x277431a87330e12 0x1a52030c1030cc6 0x4c4291413d876e) (w 0x20e435c876683b3 0x1db2110c57d1062 0x88417f82098412 0x1df4522865703be)) (q (w 0x18d438487710eea 0x1d5225ac77b00c2 0x4f63ef87cf027a 0x34f440783b70939) (w 0x280a291c7691002 0x40c3d0807b15d6 0xbcc0cb8c988af3 0x33140ef82c90806))) (q (q (w 0x1c242bc870b0442 0x1843ba877d096a 0x1df42ce81030c6a 0x29ea030c77b0ee2) (w 0x8863e7875512ce 0x6c225ac1310a0e 0x15320d8c79300f6 0x37a426d838706fa)) (q (w 0x19343b8886f01b2 0x3666af84ed0796 0xdf64f6844f1385 0x31c26c843b0c21) (w 0x1db468e81e308f2 0x1f7c3e787d70442 0x26c26c41e38fb2 0x1fe204dc103092e))))) (q (q (q (q (w 0x21a4344413b8276 0x88626c84db089a 0xe9c43f805f12f5 0x4ec11084931bd2) (w 0x141c3b68127004e 0x1a0c1ca86b106da 0x16841be81e30796 0x4ee06c86350e66)) (q (w 0x1dea0f1ca911735 0x347209dcd5f0276 0x1f643ef87d706ae 0xf2c3418d5f0a0e) (w 0x1e52110c6350e66 0x1f5440e88250a6e 0x1db4110813112aa 0x1acc0818bab00a6))) (q (q (w 0x1ccc1e5864d072a 0x88609d80d90c6a 0x40c0d88c391a9d 0x6c417f876c8363) (w 0x6c609d80d90ee2 0x2e7427983b7071d 0x1f5c09e8755069a 0x1f643ef87d10f9e)) (q (w 0xd5e1018bea827b 0xdf63cb8711100d 0x26ba1c3c5231065 0x522226c10b15ae) (w 0x1df41d6844d00be 0x7643b683570922 0x1acc35881b1027a 0x1ccc1e5864d072a)))) (q (q (q (w 0x36433189dd0c6a 0x1db209ec2210276 0x14dc597879506ae 0x20143fb881d104a) (w 0x88409e87d5103e 0x19341ca86b30276 0x277431a87330796 0x2e4209dc0d90cc6)) (q (w 0x159c1548b511556 0x52617f8770827b 0x6c603883090eda 0x2a7410b8b05095d) (w 0x37644d68ab709b6 0x1e920ecc36107a6 0x195c3b681df04e6 0x26e2da809b0a26))) (q (q (w 0x136445e841f0c29 0x255c0ed8bdb010e 0xbcc1ef8a1f02b6 0xd940c188791baa) (w 0x76e2da81030416 0x1b9c105c3730ee9 0x76c0ec809b0cc2 0x27dc1cd409b8ef6)) (q (w 0x14e406a8b5a8443 0x9ce3e887d70976 0x1db41b2815f07e5 0x5263bd814902bf) (w 0x167c1e982231bd1 0x16d46af876d08f2 0x29840ed8dcd0d4e 0x9ce13987d483b7)))))) (q (q (q (q (q (w 0x1a6430683ef1519 0xdf42738bd10456 0x38a44168797100e 0x9cc236859706da) (w 0x193439986e70922 0x198433186b30eda 0xe541b283cb0c6a 0x88435389cb08f2)) (q (w 0x179c0ed83f71b9a 0xe7468f41db94c2 0x1dc411a8777049a 0x198435e864d127a) (w 0x231421d83950796 0x9ce38a83610a6a 0x1b7c3bb80db10d5 0x141c1df812f09c6))) (q (q (w 0x1984341893d0ee2 0x9cc045876d0796 0x1c5429a84f106c2 0x9ce06a837a8117) (w 0xbfe38a84951116 0x1adc2e884791c31 0x1e0c11a877f0f0a 0xbfe38a82ff0ee2)) (q (w 0xbfc05fc0bf0e29 0x16b41318d1e8613 0xfc27186df0db6 0x1f442dc85df0aba) (w 0x1af43ec87df0fba 0x21bc6004357872a 0xd5c1df84df07a2 0xf2c330864d127a)))) (q (q (q (w 0xbfc045853509e2 0x1db217fc3090e2a 0x4e43b641418282 0x21e043876c8273) (w 0x652047c1b7011d 0x6dc10e4195836e 0x6260c4876c843b 0x1db2040c0810ed9)) (q (w 0x6dc366407b80f6 0xd5e4eb876c8613 0x1db21b6ca190ed9 0x28443b64373939e) (w 0xdf60db874686f7 0x1db21cdc1b71501 0x1c043b6439d927e 0xfbe0db8b32875b))) (q (q (w 0x1db21f9cc850ed9 0x22c43b6444f95d6 0x1246389876c88db 0x1db2249cc870ed9) (w 0x327c3b644bb9202 0x13ce669876c89cf 0x1db2291cd4f0ed9 0x35d43b642f185e2)) (q (w 0x14e667f876c8a6f 0x1db22a6ce2d0ed9 0x6dc569455d90a6 0x15f60db87b28af3) (w 0x1db22cec1b71d85 0x23d43b6459f8ca6 0x15ae2b5876c8b43 0x1db22d9ca6d0ed9))))) (q (q (q (q (w 0x2eb43b645bb91fe 0x172e0db89628b83 0x1db22e7cda70ed9 0x6dc03c427984f2) (w 0x1746497876c80f3 0x1bda0c0c1810ed9 0x6dc10f45df836e 0x74e0e9876c843f)) (q (w 0x1db22f8c8cb0ed9 0x11bc3b6423f847e 0x181e0db866888df 0x1db2307c1b70df5) (w 0x52c3b6419b8336 0x14be297876c8297 0x1db230acbd50ed9 0x2143b646179102))) (q (q (w 0x100e201876c810b 0x1db228ec51d0ed9 0x19ac3b646239356 0xa5614a876c8c5b) (w 0x1db221bc1b7086d 0x22443b641438286 0x816102876c8c5f 0x1db2100c2010ed9)) (q (w 0x126c3b6465390f2 0x127e24f876c8937 0x1db224cc4990ed9 0x15dc3b642118422) (w 0x7fe0ff876c8aef 0x1db2289c5130ed9 0x35cc3b641dd83ba 0x6360c6876c8caf)))) (q (q (q (w 0x1db2334cc750ed9 0x10bc3b6402f805e 0x60e0c1876c885f 0x1db2107c1b7041d) (w 0x6dc566408d811a 0xf160db83c48cd7 0x1db21a8c3510ed9 0x21043b6425384a6)) (q (w 0x1fe03f876c8d13 0x1db22b1c5630ed9 0x14c3b643bd877a 0x46e08d876c80a7) (w 0x1db21b2c3650ed9 0x13243b64027804e 0xf8e1f1876c8993 0x79a0e5c1cb0ed9))) (q (q (w 0x80c3b641e7836e 0x6de0db820a8407 0x25604c8095038d 0x86052802118a5) (w 0x6fc4d082c507c5 0x1fc08684f30056 0xe3204cc10312de 0xd845bb8bcb00e6)) (q (w 0x1cc53a83c480e7 0x1dc409885070a6a 0xdc04c83cb0d06 0x29604182d880e7) (w 0xcea039c0730ef5 0xc420dfc5070262 0x1cc33583fb09be 0xac53740998132))))))) (q (q (q (q (q (q (w 0x68c2548b771796 0x215c23f83a710c2 0x20444118805104a 0x193436180730132) (w 0x18d41e586630e66 0x1f62039c361014a 0x2663e987dd13b2 0x94c46b81391151)) (q (w 0x340430841398b9e 0x21fc02f810d018e 0x4e4105c7510347 0x52c51942d98ef6) (w 0x68c3bd43118b9e 0x1ac416c83110ea2 0xb340b142d9872a 0x60c16c87748623))) (q (q (w 0xb6603981030ca6 0x211c68080970ee9 0x1a0c373854b0a0e 0x14d409883cb0cc2) (w 0xb663bd82d900e6 0x52c129807b097d 0x211c28380968677 0x1dc434186e70eea)) (q (w 0x340409883cb0cc2 0x1cc29a8c270676 0x1ac40d18774812f 0x1cc04b8751072a) (w 0x4245928470812f 0x1e540738ba30347 0x197423c848d1256 0x207c41287f70886)))) (q (q (q (w 0x1cc04b88111046 0x56c582409785b2 0x52c129890301f6 0x40c32981830b9e) (w 0x1ffc14488008297 0x1c942e6433b8ff6 0x38a456780cb00da 0x211c33086e712ca)) (q (w 0xe361e586830262 0xe3219dc33b0fe9 0x24f41e58683037e 0x52c10541bf8cc2) (w 0x14d404c833b037e 0xb6404b83950d62 0x215a04cc073006e 0x201441287f70766))) (q (q (w 0x2644088823103e 0x1ce03982d9012e 0x40416a40918122 0x287405185990366) (w 0x1f45bb83d70436 0x132c04a874c812f 0x25c0988d0118da 0xf2c33a86350d9e)) (q (w 0x24403983610236 0x25e3bd8779006e 0x15140848b2508ed 0x94c4d180e71746) (w 0xbcc0ad837f12ae 0x15ac329835106ca 0x242a04cc1031a8e 0x309c086810900ea))))) (q (q (q (q (w 0x28c06385728147 0x40610d82f304fe 0xe54358838d1cf9 0xe343fa411b8eea) (w 0x4c4080811b0fa6 0x14d408185e50132 0x26604b809100e6 0x52c33086e7036d)) (q (w 0x312080c099012e 0xfa466d88bd095a 0x774262805b010e 0x28744ab815b06fe) (w 0x15ac329836505e6 0x215a062c1031a8e 0x1d643f98801012a 0x6fc73e40958ffe))) (q (q (w 0xf2c33a8131012a 0x1fd204ac3950d62 0x31404a87d3037e 0x14d401b80990202) (w 0x1dec04b809100e6 0x285c06a8a2680e7 0xf2c341866316ee 0x24603983611abe)) (q (w 0x60c1018b0507c5 0xe1204ac3610206 0x117408484c3018e 0x83c1fa83470946) (w 0x24404a856f0736 0x357c4de86630d86 0xdc08180a506c2 0xb2c09c409180e6)))) (q (q (q (w 0x1f645e487ce812b 0x357c27685070736 0xe5435883cb0d06 0xdba04bca610262) (w 0x25c3e987f50a0e 0x2441e586830262 0x2543bd809780e6 0x25d44ef4095984e)) (q (w 0x1dd404cc87f00be 0x29843a887790ef6 0xf2c34184b4818b 0x25406241018ef6) (w 0xdc04883950d62 0x158c6af409580e6 0x46e0818418818b 0x2e1c2698a271abd))) (q (q (w 0x198c08d80970faa 0x2560398095018a 0x31404a81011abd 0x2460398a610122) (w 0x27543b8864d10dd 0xef46af89bd0796 0x24603980910306 0x1dc4283838d0ee9)) (q (w 0x14d409883cb0d06 0x256048877b06c2 0x1a0c49e81fd0ee1 0x14d41e586610ade) (w 0x1cc6af8091012a 0x14c38c868880e7 0x240c249829880a7 0xb1c188810300f6)))))) (q (q (q (q (q (w 0x9c03982cb032e 0x113c14c4091806e 0x82403d8903143a 0x1ac404c40958206) (w 0x2543a8877b072a 0x2440af8cc308a2 0x1cc02987790efa 0x2c02048c0370206)) (q (w 0xa40ff40978406 0x4344ab8009034e 0x1ec48180ef01ce 0x277a013c0270b9e) (w 0x25c0138cc30b06 0xdc02987790122 0x492013c0730206 0x1ec48182c7089e))) (q (q (w 0xdc3bc8a750596 0xa24404409180e6 0xe1c3a88857100a 0x1de43be8971012a) (w 0x57c0818053004e 0x24601b80730122 0x30e407d82c914f9 0x1ec481810d016e)) (q (w 0x277a04ac1030b9e 0x244101809517d6 0x9e01b80270ef2 0x9c3be85970ef5) (w 0x492013c77100e6 0x82403d8a1d06e6 0x24653a8073840a 0x39c5d184790345)))) (q (q (q (w 0x1d4468089df0996 0x1dd204ac37b0756 0x266680809782d2 0x8d40818091012a) (w 0x10bc32686350d9e 0x1a0c283812706f6 0x1cc3b887150796 0x176c3bc8037004e)) (q (w 0x39c20b4091804e 0x12643b28b04812b 0x1de403989df0592 0x1ce01380370122) (w 0x2e6c13f8bc705e5 0x205c06a8109018e 0x8d41e58683058e 0x277c01387150ee2))) (q (q (w 0x24601b8779059a 0x31c16489b71125 0x39c5d18109011e 0x53c43b40c592ea) (w 0x5bc31f85ab0212 0x93426f80d501ae 0x1a0c1fd88170542 0x198449e83cb0c9a)) (q (w 0x141c3b5812f046a 0x78a06bc3cb0d06 0x277c051821b018e 0x3141e5868301ae) (w 0x1de4335836101e6 0x9c38a80730ee2 0x9a01bc091006e 0xfa048c037017e))))) (q (q (q (q (w 0x16e42d68d1f04c6 0x28d43ee87df0fa2 0x284a01fc66111b2 0x324084863f01aa) (w 0xb144a340a3818e 0xb24449827f05e6 0x1e4205fc71507f6 0x200c40780bf10e6)) (q (w 0x28c43580db101a 0x4bc26f84e30dbe 0x24401f8507077e 0xf2c3308683127a) (w 0x14d4039866b09e2 0x176c0138715006e 0x1c540398a0b004e 0x1cc40854027804e))) (q (q (w 0x340439a40378212 0x40c013876e807f 0x1ce502877c804f 0x1f7468f82650b59) (w 0xe5435e87df0fa2 0x18fc1fc84348123 0x5d427186df0146 0x7140978091077e)) (q (w 0x77c504805f038e 0x376404684db0876 0x3534226408d912a 0x412048c96f0d12) (w 0x1284259805b083e 0x79c1648ebb1492 0x4ac51288d30122 0x21ec17f835880b7)))) (q (q (q (w 0xfea051c0270e56 0x19ac05181d909f2 0x2fe01383610396 0x9c05f81db01b1) (w 0xf4c04640bf8146 0xe5435e85350116 0x198449e83cb0cea 0x1c5427883610146)) (q (w 0x2fc2ed8027017e 0x2364e9877c8117 0x24422c80730e29 0xf2c326834f0e56) (w 0x182039c0270116 0x24601382210276 0x1c6438a808d0d11 0x1cc04883cb0c9a))) (q (q (w 0x16c3be40a38116 0x1cc62387710146 0x273202dc0270116 0x22c013805b13ee) (w 0x22c03980910bb6 0x1ce124802680b7 0x22e03980e3004d 0x9c5128183039d)) (q (w 0x1984373805b0eea 0x2440df877a8123 0x16c04587710eea 0x26a039c0730a6a) (w 0x1ce0138073027a 0x16c2898273086d 0x1c5417f817b0b6a 0xf32045c073004e))))))))) (q (q (q (q (q (q (q (q (w 0xb443b840919a8e 0x1a0c326893d0116 0x1c540bd83cb0cc2 0x9c02d807305fe) (w 0x76c03180d880e7 0x1ce03985db004e 0x10742a182cd0065 0x1ac402d84f5058e)) (q (w 0x9c03983950d66 0xcc0d8877a8067 0x524030403380e6 0xce019802700e6) (w 0xc7c51d833109b9 0x195c24f85330a12 0x13bc2838127011a 0x21bc1e586830c9a))) (q (q (w 0xcc1e5864d00b6 0x16e3b8802700e6 0x16e02d87150065 0x141c4e981270121) (w 0xf2c326868310de 0x1cc02d87150efa 0x18a019c7710066 0x16e01980270bb6)) (q (w 0x9c02d85db0275 0x176c0ed405b8066 0x1ec4019802700b6 0x1792019c773004f) (w 0x49c41b405b84be 0xf2c3418c21006a 0x1de42c2803280c3 0x18e3c1803300b2)))) (q (q (q (w 0xca039c0270a59 0x32c31f408b90ce 0x2462e18516811b 0x309204dc8470251) (w 0x19c2051c96f01ce 0x35414f810700be 0x316039808a817f 0x32c05fc0bf0545)) (q (w 0x4c4441826d018e 0x6a40f283cb0d06 0x79405f40d7850e 0x6a413480c70196) (w 0x2fe1e5868304da 0x1d52062c0c50f05 0x114c0eb40d9849e 0x1c142a2836c81c7))) (q (q (w 0x434469802b09aa 0x1fc4b781d711c2 0x4060ce817c81f7 0x25bc082cc4509b5) (w 0x2dd4257410787a6 0x225426d8ab70702 0x1c34393411b87a6 0x125426c81298876)) (q (w 0x3ee07d83e28257 0x7e43238d5d0eb1 0x13741d3858b03e6 0x18ac286843b049e) (w 0x1ac431a8709050e 0x4ac07d877f072a 0x1dec143825f0a6a 0x97c06285e50066))))) (q (q (q (q (w 0x19442988b6881f7 0x3ec2b3831d16a2 0x3ee062825f0bca 0x93a095c1291189) (w 0x4ac2a580190252 0x11433086e704be 0x1a0c29a813104d2 0x3ec01982870796)) (q (w 0x2d0200cc77b018a 0x2d4427688c90ca2 0x3ec00c85670afa 0x14e445d4019818a) (w 0x2d3404840458146 0x18ac6b2843f0f0a 0x1c2434882870e1a 0x1dfc31a87330e52))) (q (q (w 0x1dfc1d8877b0123 0x22c06280450eea 0x162a022c0330032 0x1c243bf86a31a96) (w 0x18d41d381df0d22 0x4344bb84f30ee2 0x6412f896f00fe 0x242051c033050e)) (q (w 0x22c3ba877f0762 0x24605180330032 0x47424184850d3d 0x11141d881f30cde) (w 0x20143fb8b430d46 0x2443ea881f104a 0x18d434887290e66 0x6404580450146)))) (q (q (q (w 0x1d32022c033050e 0xe9c1f2887f0126 0x1e1435181df1baa 0x1a4435887710eea) (w 0xa1c0838635072a 0x6402280330ef6 0x1dc200cc0c50116 0x66019801901ae)) (q (w 0x7ac6ea83e50ebd 0x643bd404583be 0x13cc00440198f06 0x1d9c29185cf016e) (w 0x1a8a045c1df03f2 0x54c36240919302 0xf2c326877100c2 0x14d400c8d5f0066))) (q (q (w 0x115c0e6406192de 0xc2c41f8325085a 0x1dd41d9862919be 0x18d436785350ef6) (w 0x1de43bf83950d62 0x1722030c07300c2 0x117420982550196 0x9a4137884701ba)) (q (w 0x4c451383f51852 0x1f343f387e3046a 0x1a0c3318605004e 0x24f41ca86b30796) (w 0x33e43bf40938cc2 0xe6c1a380930147 0x179c276859d014a 0x640308d5f0032)))))) (q (q (q (q (q (w 0x337c216826e8127 0x2b7c11a81310c52 0x1f9c3f287eb0fc2 0x18d436780270f9a) (w 0xe5435883cb0d06 0x32c31b40b799f2 0x1dfa07dc84701bb 0x1840498d5f016e)) (q (w 0x3082030c0730032 0x24e63e87fb0136 0x15b40898a0701b1 0xe3c1a385490aa6) (w 0x1f343ec87cf0616 0xe9c39580270faa 0x11f45cd409b9762 0x162206cc683016f))) (q (q (w 0x54c12682a10202 0x14d406c82850502 0x1dfc11a864d074e 0x1ac404d877301b3) (w 0x18d41e583950e12 0x6401384ed1762 0x40600c8d5f00c2 0x9c3e68cf90fb1)) (q (w 0x4a605187728227 0x182095c101004e 0x1ac431a87090136 0x26e2768019072a) (w 0x211c137800d0c6d 0x37bc31d81310f4a 0xa0412682a102de 0x8d40f6855f050a)))) (q (q (q (w 0x1cac3b98093001b 0x97c013812b0136 0x18430285e70a6a 0x193434186350d22) (w 0x404330893d0796 0x18600c8d5f0032 0xcc049c7430f09 0x26e3b880610a6a)) (q (w 0x1dfa080c0930ee5 0x1840138773176e 0x96a030c09b0226 0x1cc030411394fe) (w 0x36606c84a480c3 0x21ac06a85cf1175 0xf2c38480d90257 0xcc04d87710c6a))) (q (q (w 0x18da030c0610032 0x9bc42380cb049a 0xcf4030409b9096 0x77c0168e2280c3) (w 0x268407786c50012 0x9c4b78773184a 0x229c3f140d98ca6 0x6209cc7f115be)) (q (w 0x186030813b9abe 0x281c6f488c709b1 0x29e435d413d9b7e 0x31c51c41498716) (w 0x15425d8303068e 0x11fc1d380d50802 0x3643e882ef0992 0x5243ef83950d66))))) (q (q (q (q (w 0x10f4130405589da 0x187419583f50f46 0x16743e882ef08fe 0x97c3e987df00aa) (w 0x13b40a4838b0a6a 0x37202ac01900c2 0x6e431d826f0156 0x794140886b049a)) (q (w 0x278446f8c9b03c2 0x15411a80930f0a 0x14d427680330292 0x1a0c31a869100c2) (w 0x4ec00c83cb0c9a 0xd6c2ae859880ab 0x152049c5690792 0x37a202ac0270a5a))) (q (q (w 0x15400c83d30126 0x1acc0ea409380c2 0xf2c1ca87330c9a 0x2eac3b887850c6a) (w 0x24c27681490b3a 0x357c00c806100aa 0x27d44d440558032 0x1bd444287568127)) (q (w 0x1934049810081b3 0x8d427685350796 0x24e03080270ee2 0x24a06ec40f0fa1) (w 0x40600c8d5f00e6 0x3ee42580fb04dd 0x211c06586410915 0x4c44b2826f065a)))) (q (q (q (w 0x1f943f087f1046a 0x1b3c01387cd0fce 0x1541e586830c6a 0x40403084ed0afa) (w 0xd421e85f68277 0x166c2f581df15a2 0x1ac28583a7075e 0x34cc196838f00da)) (q (w 0x1f3c3ef830b0c36 0x18d4367857b0faa 0x1b9c1ca86bd0d62 0x17d4425406b8cc2) (w 0x4c430d8c21108e 0x9ba036c801104a 0x6e45ee8847011a 0x326c4f0828102ea))) (q (q (w 0x1a4411a806d11be 0xf2c34186750c6a 0x1b403587d280db 0x154079839b068e) (w 0x40403084ed0afa 0x2ac046406b8276 0x6e44358bdd04de 0x326c4f0828102ea)) (q (w 0x37411a878511be 0xf2c34186350d22 0x15409d806b0ef2 0x40403084ed0afa) (w 0xbdc388830680d7 0x196428f811905ea 0x32c32080010de2 0x3084137884702ae))))))) (q (q (q (q (q (q (w 0x4c44b28d251a66 0x1f9c3f287e1046a 0x193434180270f9a 0x1b9c1ca86b10796) (w 0x15408080590cc2 0x642f380610af6 0x646af806b0a6a 0x1f5471487ce8003)) (q (w 0x9340dc80fa80ab 0x1e144f08c9b11be 0x19343b882350066 0xf2c34886750d06) (w 0x13b4049857d0c6a 0x16600c8d5f00c2 0x1a9c1fb87af10d5 0x402c87710256))) (q (q (w 0xfdc013801900c2 0x16603080190002 0x134c4c7813104dd 0x35411a83cb0d06) (w 0x1643b883f710d6 0x6403080010d4e 0xc4a000c0191abe 0x1fbc3f287e30886)) (q (w 0x1c3c0a982ec8033 0x1b2c1e586910c9a 0x9c29a87710ee6 0x29ba030c07300b3) (w 0x1894063898f0cd2 0x1ae2018235050e 0x31c4c786691179 0x73400b80da80db)))) (q (q (q (w 0x1b7c036886b04de 0x20341fa8e6b09c6 0x13c429a8a4500d6 0x198449e83cb0d06) (w 0x148c45d4017846a 0x8d41438625018e 0x23606a85ce80d7 0x1dcc00b806b0f05)) (q (w 0x18402c80270002 0x373c2e740178ee2 0x1e4202cc8bb0a46 0x77c174406197ee) (w 0x205a035c6970c5a 0x1894063810901aa 0x4cc3514093846a 0x2ae34b86830c9a))) (q (q (w 0xa1c06dc0930ee1 0xfe42d740dd8066 0x197c09784e30c7e 0x263c08e863b04de) (w 0xa8412680d502de 0x1a0c326893d102e 0xf2c33082850502 0x3743ee82350126)) (q (w 0x427885350066 0xf5c2544017802e 0xcc4c0809281bb 0x2f45c882a881f7) (w 0x5c38a8000817b 0x3be07784ba802f 0x5a080c1390fc9 0x3702000c0010bb6))))) (q (q (q (q (w 0x29fc25d40178a1e 0x8c4093826f018e 0x41e586830e32 0x210a08cc96f046a) (w 0xa9c06a84bb0056 0xae297816d11c6 0x412f896f0232 0x192c23c89b48233)) (q (w 0x24f43f28adf044a 0x111c40e411d8cc2 0x204c413882b0ff2 0x4be31a87090d9e) (w 0x16bc1f68a7f08e1 0x4ce11a8661127a 0x18c209cc8dd1045 0x13840998479066e))) (q (q (w 0x1a4412f812f0272 0x46408e86050c6a 0x9c0008771046a 0x1fe4157881c8277) (w 0x18d43678813104e 0x52622a83950d62 0x372c21482551735 0xdd4195869f0e46)) (q (w 0x102c23c864b08c6 0x1a0c2d785ab0266 0x8d433189dd0796 0x179c3028661127a) (w 0xa044ed4133920e 0x205438e81b50e96 0x4ec2f381490266 0x18d43488027023a)))) (q (q (q (w 0x4330893d046a 0x4763b881190c0a 0x2302099c19f12e1 0x4b42de86d302e6) (w 0x4cc41886c50ff6 0x18d436783371656 0x102c33189dd0dce 0x4e427085ab0b5e)) (q (w 0x8d4330893d04be 0x4b4473870e825b 0x1c6a096c25f025e 0x19e2097c661127a) (w 0x1c3c1408dcb0882 0x4bc1ff8cdf1656 0x13842d785ab0816 0x198c4ee86350d9e))) (q (q (w 0x179c330893d046a 0x127423d8b3a825f 0xecc66f8b8911da 0x1fdc45c88050502) (w 0x1b3c097870f068a 0x207a097c77d0c6a 0x198c4ee86e7132a 0x1de2099c661127a)) (q (w 0x179c3be8133025e 0x46408e8773025a 0x1dc400080270c0a 0x8c406389108233) (w 0x44b787190976 0xd1c23c8474823b 0x297c66f812d8b5e 0x1fac3f087e9044a)))))) (q (q (q (q (q (w 0x18d436787e50fe2 0x198c4ee8661127a 0x4e41e18352825f 0x9c43e884f0f0a) (w 0x1a0c31a872904be 0x4330893d0796 0x34a466f4133846a 0x16bc1f686350d9e)) (q (w 0x8d4330893d09c2 0x16042df80168273 0x4e4400855b0aaa 0x277438484e10b56) (w 0x198449e82350cc6 0x5e31a869103ee 0xa0458681f3065d 0xd143fb88251172))) (q (q (w 0x18d438480170e1e 0xc3a00bc5e7134a 0x7ec31b84cd0656 0x190c20580b31182) (w 0x21ac14082850c76 0xcb42d785ab00ee 0x1fec27088df02e6 0x5c40f88330d8a)) (q (w 0x18d436786910266 0x198c4ee83950d62 0x4bc4d28661127a 0x29fc1e58683023a) (w 0x408c8027046a 0x4b428d40178ee2 0x22b440d871d1752 0x29fc08e812f002e)))) (q (q (q (w 0x24f41e58683004e 0x433189dd0cc2 0x5e08c8771046a 0x412f896f0055) (w 0x21aa015c0170ee2 0x108c2c08e51011a 0x269431a87090f0a 0x9c00b802b0202)) (q (w 0x193c3b880010232 0x2514000801704be 0x5c0158101134a 0x277401387710232) (w 0x42a00bc0010cc6 0x14b400b402b94fe 0x6444da4017804e 0x4330893d092a))) (q (q (w 0x1de3b88235002e 0x23641286130ebd 0x1dcc3c28bbd13c1 0x1dc0138a7f0b9e) (w 0x1df203bc77f0ee2 0x1ad43bb40b38002 0x1dec11a8661127a 0x1de03b87710166)) (q (w 0x9c3e682350fd9 0x44c3b841018002 0x1ad413388da8227 0x1f4401c87cf0616) (w 0xe600087d50fae 0x12e445083b7175d 0x1c6c015805f00f6 0x193c0898039046a))))) (q (q (q (q (w 0xe54358825f0522 0x5c0008661127a 0x412f8052802f 0x97c42780b68073) (w 0x1dc43b983cb0d06 0x2de0138001002e 0x1fe440e87fd0ec1 0x20043fe87688233)) (q (w 0xa0408c8587104a 0x31c3bf8b9b05ce 0xac2e7810900be 0x1a0c05b85e714fe) (w 0x1dc401c87730796 0x9c0008077002e 0x221c11b89fe802f 0x15fc67b403992d2))) (q (q (w 0x1fa411289eb16e6 0x1de12f87e70fd6 0x2ca05bc23510a9 0x1f3208cc23510aa) (w 0xf2c33a802700ee 0x198c4ee86610dce 0x1aa203bc0170002 0x10c44b485af04a2)) (q (w 0x144406580c90d5a 0x1f640c581311332 0x1f545b089e70fae 0x1b9c1e5867504be) (w 0x5c0008661127a 0xa1c2af411d80ee 0x18d43488827001a 0x24f41e5864d0d06)))) (q (q (q (w 0x1dc00b80010cc2 0x47405b811d0c0a 0x4c404d400d802e 0x2dc416881d0156) (w 0x1dc006811d046a 0x19d4341864d002e 0x1d32006c0010796 0x1ec60840179726)) (q (w 0x3544c7867680ef 0x176c11a825f10d6 0x3600680270ee2 0x9c3b880770055) (w 0x26e07d87708057 0x2ae11a88550ef9 0x357a07dc1190ee1 0x1b841ab4119801a))) (q (q (w 0xc14219411d818e 0x8ac461846507da 0x1c9c0f08cf30452 0x18a096c3cb0c9a) (w 0x9c38340638232 0x464097c25f0066 0x4e620186888267 0x14f41ed857500b1)) (q (w 0x1d7c2c687588277 0x1e3c2c687948293 0x28c20a4c1490222 0x4ec45d870b094e) (w 0x14c08c8033083a 0x400680630e2a 0x472029c25f0266 0x1a0c29185cf00f6)))))))) (q (q (q (q (q (q (w 0x35aa08ec0010796 0x1c2c1f5832308f2 0x22ec09c8785144a 0x97c4278063023a) (w 0xcc1a98771004e 0x1dfc00080530266 0x1df42c387848273 0x179c08e82e70502)) (q (w 0x1dc400080330272 0x362a08ec0530266 0x8ac2e2413b9772 0x4ec35186250aaa) (w 0x208209dc6350d22 0x12941d3813b05ce 0x47445d878500da 0x179c0318771004e))) (q (q (w 0x1c24019800d0272 0x402981330c6a 0x19c2af400d8efe 0x9c31a869104be) (w 0x1dfc08c800d0066 0xf5c01084a8801b 0x77c2ea40219afe 0x1a3c3424053824e)) (q (w 0x14bc60284010bb2 0x89c3cd8d9514c6 0x1c4000825f12de 0x1de2031c00d0e2a) (w 0x301c2cd83a704e2 0x1b3c0ef85d505e2 0x1c400086351566 0x97c006809b0e2a)))) (q (q (q (w 0x135208cc7830066 0x1dc086810b1942 0x412f81190e2a 0x26c006802700e2) (w 0x75c036853e8233 0x49c036826c823b 0x16dc30c85910baa 0x23840eb843b0c7a)) (q (w 0xf2c3418071094e 0x162099c00d0002 0x16600683d904be 0x4bc02c82870265) (w 0x472099c0330232 0x4cc41187ff0616 0x18c1ca86bd00b2 0x26c08c812f0e2a))) (q (q (w 0x1f401040638066 0x1d5418180dc8043 0x2d8408b899900aa 0x3404987d30faa) (w 0x78436c40558002 0x2b4065823d12d2 0x1454441826d04a2 0x28d473181310c7a)) (q (w 0x1ca414387d30faa 0x26e1e586830c6a 0x77c01080d71231 0x26c01382870352) (w 0xa1c33086e700aa 0x4bc3be8033001a 0x1fda056c0630002 0xa1c0d480d7025a))))) (q (q (q (q (w 0x110c06b8810822f 0x26c056877d022e 0x198435e86e700aa 0x342bd80270e82) (w 0x18c000812f0efa 0x1c5202ac033050e 0x1543b8809b8126 0x1563c18033050e)) (q (w 0xa1c0d480d70089 0x15401980630ee2 0xa1c3b8809b001a 0x147a02ac7830066) (w 0x7844384063965a 0x133c235409b82e2 0x30840298034815b 0xf2c34180710002))) (q (q (w 0x13840564053801a 0x8d437383cb0c9a 0x1dec038c661127a 0x1542f386050af6) (w 0xcc0598053001a 0x176c02a8d5f0ee2 0x1546af80fb00aa 0x2b62ed805480a7)) (q (w 0x12e2059c07300a5 0x1c6c02f88e1074e 0x40898a6300b2 0x49c0b683950d62) (w 0x1934150898f04de 0x1dc411a886b01aa 0xf64330893d0202 0xf2c341800d0166)))) (q (q (q (w 0x704061405980a6 0x3544c7826f00b2 0x36c173886b0542 0x24f40808771046a) (w 0x198433a86830c9a 0xf64000825f0796 0x357c029800d0166 0x2d72029c0ad00aa)) (q (w 0x209202ac2fb0a02 0x343c34e405980e2 0x278464d81df02da 0xcc4d2870f00b2) (w 0x15ec12f8771046a 0x179c0008053001a 0xa147074059825e 0x4c404d870f0502))) (q (q (w 0x1f5c3e68b610faa 0x19d4006857b004e 0x433086e70796 0x4bc2f380590156) (w 0x1dc405b802b0002 0x4aa015c0010efa 0xcc015800d07ee 0x3ec02d877100b2)) (q (w 0x16602987848057 0x16e0158d5f025d 0x2fa038c7af0965 0x5b4186409b8262) (w 0x3541ab8029054a 0x9c03b810b021a 0x41e5864d04be 0x2fa055c77100b6)))))) (q (q (w 0x2ce09880ad85ce 0x37a05bc82516e6 0x8400883c708ce 0x20443af84e5022a) (w 0x2f6404d865f0caa 0x77c17381eb0466 0x216c64d8c3f0966 0x1dc40558177016e)) (w 0xac006877d0066 0x14c1e5864d0cea 0x8c05b0002 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15772106807),(6,16107651127),(7,517972787932028935),(8,126458871103543),(10,1035928528602734689),(11,13577452218725958279233),(12,5030592244736755352193705091530784),(13,123151477047328),(15,1139547611097399374),(19,1581242),(21,126456320385079),(23,1058469619772219438),(25,1523776),(26,35737886392352),(27,12215074962),(28,33798608172834084827045338062267115496124772057094),(29,126457729998987),(30,57495885442121480643095486070796730374),(31,9150666047629634052188),(32,307043890308155370335036063782),(33,623989487689375270816709279792),(34,72846267147421309783646255),(35,70730204155719028157448218),(36,1139532214645448737),(37,9187564032779678744752),(41,16980066359),(42,9335151512112833700045),(44,12483264567),(45,126456319893536),(48,8043483056850111832097),(49,36271907132028932963270696),(50,102264111718447),(51,136352328237113),(53,130870463017186976489463854),(54,10536468503),(56,65893541421341964526641199),(57,15033909281),(59,1008911879244202017),(60,8634062609383940841519),(61,9731956782),(63,8671005656369452859438),(64,9597706286),(66,8486434621845811585070),(67,9597673518),(69,74958492657965434721935406),(70,623991298347630755792403521568),(71,7600707155339020124207),(72,96723215717216585423183920),(73,63225878478903),(74,70730241049187936204046451),(75,623996741244356023280661626913),(76,623996741465771008560548552737),(79,1139532211491332129),(81,131945757794336),(82,129208052998283),(86,255035295314320599971730341921),(87,6125881981042496839604277747245084),(89,31132238197548901363736609),(90,1040434329803448366),(91,50183468577590593142644529379827638305),(94,9335169526511544574067),(96,950359589014364275),(98,136354475753527),(102,9262120979),(107,4464575972337418428463),(108,623984046563794176969340878880),(110,132505044304017),(112,8265073695707928616993),(113,9335169526511544574109),(116,106394770212927811797917728),(117,8080516178031825715357),(119,986402127915147310),(121,129207314243699),(126,4612122903327518466074),(127,102815948431406),(129,1581239),(130,123709018464398),(131,132506252337198),(141,623996742093036881457364721820),(148,131954280620064),(154,487333201014085295931335471298826444587048),(155,100616656707630),(158,1121522766153736399),(160,100616522227758),(161,824250549150687278),(162,12765709912188456771610),(163,1117019163707097185),(164,4665464287289489883380085676318753),(166,76472860102853946772422715),(168,1558308699163549722),(172,1058448727105191982),(174,8560329705973257412745),(176,4464621008333423509521),(177,123155772473377),(178,76170370280914673854210112),(181,1049453074198962316),(191,23878683248332630254567439),(192,132502762119214),(196,102815813951534),(198,1062978719373680686),(201,113811668549771),(202,1053936882281431087),(204,9150566931048664883227),(205,1085496718316118062),(208,911198831170347113478928072752),(210,9150684067525970772082),(214,9003069574291767058546),(215,1540350377290588182),(218,11806925119050203201568),(222,3288653839),(225,70730462468694406227099762),(226,1360113478899417102),(227,1360113478899384334),(228,1360112928808026126),(230,5503500310),(232,1135043460572610649),(233,792727004248072238),(235,139103322177693),(244,827018908129880225243970019375),(247,940939013525975979599879626811),(250,14316114619604186431505),(256,8892366574258851520558),(257,136902151053358),(259,281388759007465396295782325568666292122639438541324320),(260,106114751537198),(262,132503030603822),(264,1085496166010282030),(265,1058466322848104595),(270,7084346956007787855919),(271,1080969475833339951),(272,1085496168493621455),(273,1121528814138679501),(274,8634112159971199967296),(279,517972784979550255),(284,8301971678660090011788),(285,9298086840444423774240),(287,72844680538322124657705006),(290,842273747041992818),(291,102816350888050),(293,819754100241612915),(295,139103322177681),(299,1058448727910498350),(301,13892796462),(302,58827831894031),(308,1396146674501828646),(309,1042420474522751468967538647062),(310,1396146674501730326),(315,842273747042099354),(316,8670951612624504545326),(327,76171477229708371712434272),(328,1139539363686473843),(329,9150512881256066572303),(330,84672462856238),(333,136352328261800),(336,172627285393450),(341,132503232192558),(359,76171477202666979987226671),(361,42041866001037801908819393397038465180),(365,129207314800787),(366,96723215973965195295186976),(367,100615649910926),(368,106394143082204136831983648),(369,132506252320925),(370,1085491219147604110),(372,175926222979120),(373,175926222979104),(374,175926222913568),(380,103371644061222677013790742),(388,911181902666588675438723858479),(390,8486322022506594091054),(394,8080651302515938771098),(395,479158783581195780647959141068336834289696),(396,8560329705973458714759),(403,113652235457531251960594505),(410,9150670557827942711495),(411,1080977166776893472),(412,12618090917005437296662),(416,8633941019883402027051),(417,109413622014098),(420,240187873967636276871535149062),(426,12175328513094859710491),(427,8633913987296629211182),(433,9150593929005385768992),(441,11610996782),(443,986372987299758112),(444,33853944816850376856010792),(445,129203757473838),(446,1053958323831988271),(449,7140032177227444083076548151484448),(450,63228026224662),(452,1080969473349263407),(456,240186966941230172021448769553),(457,100948663623589305692340238),(458,428),(459,7261870236191087621675607182925846),(461,8670987639222432776239),(462,8634058125027579084846),(464,139104932864145),(468,626472622171607635956560248947),(470,6899902023371278147630),(476,9150666050926625734753),(480,1747449987371507729),(485,432),(486,96768433111086),(487,563016481593237611),(488,15772434571),(490,9298172442926432616593),(493,123709286916241),(494,139103322202299),(503,76473192009122788559372335),(504,63228496027733),(505,9335169526511208603694),(507,136905372737693),(510,12987016787981905428497),(513,10537230382),(514,136352328237088),(518,69520835506151994505420842),(520,911161652310523858267926855728),(523,70730241049186286936604787),(530,842266599142613106),(533,4612122917624323768337),(539,927847636446347311),(540,188021991850006),(548,1035941176878358592),(549,9335137998015014060238),(557,106394770294026694112182304),(558,1558296054712647754),(559,76171182126824892633342016),(560,1558296054712582170),(561,53332488683552),(564,9335115471219240378523),(566,9799065646),(567,1058459724167700526),(579,69520835506133846121111594),(580,563016480385097760),(584,71032730812578761746235438),(585,833259400894464046),(589,8892371074009248358446),(591,127005002620974),(597,37480722140570882396266543),(601,58827831894042),(603,986391132329042035),(604,100953940049995798590119950),(605,113809789468718),(606,4243233078743476396079),(611,856725237389638863760793190426),(616,100065894088838),(617,8486484144393913065499),(618,8486322022507198136366),(619,12618253053189897805903),(627,828762948696596526),(628,113809789468807),(629,132506923425997),(630,15436898419),(633,96767157788718),(652,1058448728984215667),(654,9298240006267967332398),(656,1058448728715903022),(657,10067517486),(658,886437612163876186140134916160),(659,871585959134137421902708686880),(661,1121528812326428718),(662,15033958433),(663,70730646931628243549503534),(667,8080516174183534911534),(678,932338592495231022),(680,1558330689328922698),(683,4169446102449443692561),(684,103371644061172647422713878),(685,13356005718149585920045),(688,33853944816841031007174696),(690,1058448726903808046),(696,292766414526455825),(699,71032730817071915744944174),(700,1053936882281472047),(702,9335137998015013797935),(709,1657386792259289136),(711,84672462856327),(718,8670987648569691291695),(719,1085468126920122414),(720,10335903790),(721,72846451641939178571522217),(722,6491148554827686996453195568644122),(723,563003285842837578),(726,563016481593032760),(728,8338914725095779025010),(729,1058442679187234862),(733,102814404665390),(736,842274297670164526),(739,8043645193034236928064),(741,8633918497493259206703),(743,10335952942),(744,102816417931310),(745,9335169526510537777267),(747,16645005533),(751,8634062628076712517679),(752,1067416340786896938),(754,136354878374003),(759,4888575735319791783350985038454816),(760,986391135013363758),(761,105556874756128),(765,292766414593564689),(767,1540350927046230038),(768,74961665939322517894856736),(771,1080943079768580128),(772,8486430115490425069607),(773,208915598835820),(774,208915598835804),(775,76473450479729097831481391),(777,4612194960923368357905),(778,1085458779393343534),(779,71031291678273249297186862),(782,563003285842886688),(783,792727003308638254),(784,424),(785,1058452027854667822),(786,30790016974870),(787,936862531476611143),(791,842267148361449518),(793,9298212941231439978587),(794,413),(796,1035941727305842822),(802,65894057930196371574030368),(804,3481969),(805,53332488618016),(806,3547451),(809,1058472368484212782),(811,1040437628204556334),(813,68727597858924),(816,420),(817,416),(818,4612208499212188868637),(819,3186983),(820,10067435566),(822,481935743771099215),(824,463901001343385614),(825,517970588104065103),(826,3547439),(829,11806479223652350337056),(830,13651153631026661310514),(831,3449143),(832,53332220182560),(833,3547447),(835,940939013525403965817992208413),(836,1053956124741550126),(837,623996742093032377857737351310),(838,1711436585998639196),(841,1441218405574565920),(843,3547457),(845,517972787932479526),(847,222656742391880),(849,11806479192865622130736),(850,3187019),(851,136905372737755),(852,63779392733266),(853,76171477306278366437310632),(855,3481935),(856,3514703),(857,3514715),(858,13651108587333000847410),(859,68727597850716),(861,9335174030111171772494),(862,3514711),(864,109412029908202684592807978),(865,3416411),(866,4362469408),(867,517972787932512298),(868,9335169523761758806131),(869,3383355),(873,12987052816778052313120),(874,15503982681),(881,8670956116774760267930),(882,14698340499),(883,3449191),(884,3481959),(886,76473450479735145682534568),(887,8633913996085943459883),(889,12282183818),(892,3481963),(894,539785382701146987553343807567),(895,7121285479051029528691),(899,1116998272918495264),(901,9150666048179390709904),(903,4362534944),(906,1892466),(908,14698537099),(909,916146359718113031114648567858),(910,8634112177563386011744),(911,8080367511959618453526),(912,508963937799495697),(917,139104932864207),(918,9335106467319728660618),(919,36573880323514957748928556),(923,544997684231667760),(924,76171477301774763856650298),(925,76170370280882236046180384),(927,11807033199941621514272),(928,28724166703),(930,50583642456090),(933,35738087718944),(937,8486322008206566809616),(963,7261696920056801808792437280784448),(975,9297807598024261525520),(977,63228093358106),(978,463901001410535438),(979,91282533105685083189534734),(980,481941791085027342),(982,842273747041992855),(1005,8264979062936450842656),(1022,508963388043436046),(1044,129205167022126),(1047,8855473062466562695215),(1050,79172420902959),(1053,8634112174262502154254),(1054,11142315338119512449038),(1058,74962256262181963698995232),(1062,1058459725644046478),(1064,856725237611053849034976133146),(1066,58827831918639),(1069,37782879758955350617096239),(1070,66526963695648),(1071,3959767066),(1073,12987435648586110173216),(1074,13892796551),(1075,66524816007200),(1078,1116992767508480032),(1082,106394770266998495117058080),(1085,139104395993295),(1089,11437526296992653131814),(1092,1058470171944525939),(1094,1139543212648317130),(1095,9335169526510470668403),(1098,132506252411087),(1101,11806479192865622065184),(1102,3514721),(1103,1823996883291488266),(1105,1085491220086915229),(1106,96767426256942),(1111,120408805351558),(1114,1585333595798208544),(1117,85771571175457),(1118,10537361542),(1126,9298276019114752237646),(1127,3481903),(1128,864771402401169472),(1131,14698111110),(1135,11806479192865622130720),(1136,139103322112157),(1139,9150593972441799458873),(1140,11142189240628413808657),(1141,517972787999858726),(1143,13893066891),(1148,11437445227251558113302),(1149,12550627462),(1150,100065894056075),(1154,8634062628076712550547),(1156,842273747645841542),(1158,436884901942657053),(1159,1441187618846343200),(1162,12987642854850899345440),(1163,74961887183172657987985472),(1166,6899902032168378056819),(1167,8707800057076181770287),(1169,132502560841774),(1170,123708951314577),(1171,13208413754460270542886),(1172,1711436585998639212),(1174,1558357079218675738),(1176,119304729878550),(1177,1135030266030686301),(1178,138554573168849),(1179,986399379404505203),(1180,1040445877024571527),(1182,3449203),(1184,8634058125027579117706),(1185,9298244509318241452204),(1188,623996742093032377854448730280),(1189,623996742093032377855052742828),(1190,8634062630277010899082),(1191,123709823869115),(1193,12013748371),(1194,8486484158686758821927),(1197,98967926169768),(1199,1163287),(1205,1139543211708735664),(1207,13892706350),(1209,12282159242),(1210,14698127502),(1212,13651153631026661179442),(1214,1630433364417462346),(1215,76170591763467142023053466),(1217,14698340497),(1219,120960977617083),(1221,5132046387855539010158663564656784),(1222,886420685468344603951462367311),(1225,13355827335),(1227,13893189767),(1229,13892763783),(1230,129207784136843),(1233,72846488503903778604712080),(1235,1711506404987002972),(1236,1139543212648317098),(1239,12953174150),(1240,139100771680424),(1241,747788326361744865268194467854),(1246,2040035),(1247,1859767),(1251,1117015867520663641),(1252,16980074664),(1253,136905372475561),(1256,9298276025714439290973),(1262,3416427),(1263,85771571437601),(1264,562985691509030944),(1265,1058472371370549455),(1268,1085497268072218825),(1271,1085491220020134095),(1276,911194596387658596399815712833),(1277,136354543042760),(1283,136904298930380),(1287,123709890977992),(1290,131957302051020),(1293,128655343083546),(1295,132506252378321),(1296,10335953035),(1297,15101264077),(1298,16644841677),(1301,1204366),(1302,79169199677487),(1303,8264789916149141086255),(1304,15101296841),(1306,1117015865373171770),(1307,126447528566823),(1311,1035858154019438606),(1313,1499200),(1314,15101288605),(1315,120410617782426),(1323,8634067138824709456076),(1325,8670992152169519997106),(1328,139104932995265),(1329,93469629595694),(1345,842268247806033966),(1346,104576326629737570018746397),(1351,114363102478471),(1357,13208413754460270772294),(1359,132503030833198),(1364,109411734719758510718410799),(1369,544971292731113504),(1371,15101239504),(1373,827020116169976890161529176111),(1375,98416425255046),(1379,113809789468811),(1384,1540287703315791951),(1387,981886983818403975),(1395,7464540824947335871627681333772336),(1399,108203325485551235583762511),(1400,9298240006267967471818),(1401,9799082127),(1403,824251650273296430),(1407,12282110087),(1412,13893034119),(1415,1058448728111824942),(1423,12953542824),(1428,1085496717980950733),(1429,1630361895557636173),(1434,132506990739537),(1440,132506252443860),(1447,9298244509318174744777),(1456,8634112156672665083962),(1457,8634112154473641828406),(1461,842273747646120104),(1462,225330477507074489898825342982),(1465,91277847448039477437923375),(1467,13892796561),(1470,97318255845422),(1471,123709018407069),(1472,114363102052491),(1489,14698127495),(1490,113811735658631),(1491,1540294300586934342),(1492,7342856270845887814182767992504394),(1500,8633940996796946661425),(1504,9335137992516986142927),(1509,13892763793),(1518,1819489987075645487),(1519,120410617757883),(1520,102816485294234),(1533,74962403881183749829214386),(1535,136355885293768),(1536,8670987648019868237962),(1537,123708950847630),(1542,1085481323207401670),(1544,123158188392481),(1548,1135012671227568284),(1550,67707557569739948162424879),(1561,11806479192864816627729),(1562,120410684416142),(1563,139102919409821),(1564,12215050379),(1567,1414162722278776874),(1578,1121502422168338577),(1580,126458401448070),(1587,1058469622188712090),(1588,12550643862),(1593,120409074057386),(1597,1035941725024346262),(1605,1135026963334570077),(1606,1008891537675518010),(1622,9150512881256066981969),(1628,53199082445646305766228104),(1633,128657558978707),(1634,1135030815786868892),(1636,136902151110825),(1659,13355929156955920621615),(1660,62126769430560),(1664,16644833369),(1671,9298280541963685331113),(1674,9298167934925336166493),(1676,10134642742),(1681,15435685959),(1686,9298086833846011830353),(1688,100616522383502),(1690,981899631557959818),(1695,12282208403),(1696,579425459663898580501503492230),(1699,132504104607790),(1700,132505044328583),(1705,12282085511),(1706,100615112999050),(1711,2039922),(1738,93469830922286),(1740,1558308699096301594),(1752,132503030800430),(1755,8892389113150192607367),(1770,132506252345520),(1772,132506252337328),(1786,132506252443793),(1790,309514329703889416103032922159),(1791,12282183825),(1793,1085497268072161425),(1796,1228815),(1797,15975555966604409176111),(1805,12282208401),(1809,96768164479022),(1816,8486150848334338334799),(1831,7600923328665922953231),(1843,8855491110951476633678),(1847,1135039612953886896),(1853,108203104088588605979025455),(1855,9150639005135377129515),(1875,136902151053457),(1892,1499250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x861f2820d1ba9 0x2ffc20a822917f5 0x228c03684d90c4a 0x375450f83df04be) (w 0x26e0a4806080db 0x70c04d806700d9 0x37541d383df143e 0x843be810704be)) (q (w 0x1b40ef809080db 0x9c3b886350d22 0xcc3c280010056 0x34029805b0022) (w 0x20aa015c02b1abe 0x2b45b9409181ae 0x216a048c1310122 0x24440e8825008a))) (q (q (w 0xcc3b883cb0cea 0x16c0008053001a 0x1c2022c02b0022 0x1f343f483f70d4e) (w 0x1c6000800d004e 0x12cc42d80b309a5 0x1a9c3b8877d016e 0xf2c33a800d07ee)) (q (w 0x114038800100a6 0x4602d80110056 0x1dc4143806b0e29 0x1e0c00883cb0066) (w 0x2c40bf83928057 0x12cc42a875b187e 0x1d6420381c302ee 0xe9c1f28a1f0efa)))) (q (q (q (w 0x77c0f58dd51bb2 0x1dc404980590d46 0x193431a8691050e 0xac1ca86b10796) (w 0x440628b4f0066 0x116006800100a6 0x7ac6ea83e50ecd 0x20e4415885b03be)) (q (w 0xcc06280450fba 0x3400080530056 0x432000c0110bb6 0x1dba006c96f08de) (w 0xee43bc40118002 0x1162f180108057 0x2782029c5dd0021 0x2202cc82d1772))) (q (q (w 0x16e38c897301de 0x1ae344803b0b41 0xcd2038cd411281 0xe8c1a3853b0aa6) (w 0x412048c3d305ca 0x34035409387a6 0x1dbc2f180010ede 0x154416f400d8002)) (q (w 0x18e41fa8009068e 0x13b42ce87e3014a 0x432035c027001a 0x440528009019e) (w 0x181a04dc0111aa6 0x34019809b00fa 0x184496839a8137 0x35400484ed1a7e))))) (q (q (q (q (w 0x25cc5e5899b0212 0x1acc27680330b3a 0x294008800d072a 0x1860088ec90136) (w 0x5dc36383a70c4d 0x204c0f687371536 0x205440c88110e3a 0x18401387e50fa6)) (q (w 0x26e00686610dce 0x24941cf83a70611 0x1b1c29283470606 0x1f9c3f7822502ee) (w 0x9c3e687eb0fd2 0x1b9c31a870900c2 0x26c051800d0cc2 0x26e00680110772))) (q (q (w 0x181c051c0270681 0x17c03e8389038a 0x19d403080270136 0x4204dc00d0796) (w 0x26ca04dc09b1612 0x3b22055c05f00fa 0x2204dc0110136 0x1943be40ad9a7e)) (q (w 0x1e2a032c061001a 0x1d5400481111a7e 0x19403e80830156 0x26c1e586750efa) (w 0x9c00680610022 0x1860088b090066 0x1f8c3438d3f0f19 0x13b446887f10b3a)))) (q (q (q (w 0xe2c764806b10f6 0x245c3f280610f9a 0x18d439983950d66 0x9c00683cb0c9a) (w 0x89476440658022 0x1fa433189dd0122 0x247c2f08ec880d7 0x1ac02f807d107a)) (q (w 0x19d403287e90146 0x245c3f283cb07a6 0x3401387cd0fce 0xde2032c01100c2) (w 0x24a435b828d03c2 0x206c46f889b0cf6 0x15ec276857d00d7 0x3b2404dc8190a6a))) (q (q (w 0x18d43998691001a 0x1943b88061028e 0x24e03080930022 0x15f2051c1470021) (w 0x1d74619881b137e 0x1acc05681ee8157 0x21ec3268733072a 0x2ac76484ed0b3a)) (q (w 0x24c03e80830146 0xf2c31a86910ee2 0x34008806100ca 0x2445b08ec88127) (w 0x24603087d70022 0x18e41a386c71d91 0x28e409881102ee 0x1cb42ff80c71701)))))) (q (q (q (q (q (w 0xc0c62c89ef1782 0x1a2c17283a31d92 0x1af403080a307a6 0x24c3b88147072a) (w 0x712051c00d0022 0x2ae73f876703d6 0x28c02f807d0f4d 0x1941e586750ee2)) (q (w 0x183a032c00d0126 0xb841d3852715fe 0x9c3e98a350fb6 0x22743ee806500c2) (w 0x24e008800d072a 0xf4c5bf8db715ad 0x21743c140a39a92 0xb42d240ad874e))) (q (q (w 0x224058c3a3005b 0x28c0498a4301aa 0x18403280d109d2 0xf2c32686350d22) (w 0x307436240938022 0x3404980ad0167 0x34427480a31486 0x24e03080650022)) (q (w 0x3b2418b8b6112f9 0xd1c3eb8395113a 0x1f7442e83a7151e 0x277404480910fa6) (w 0x19404980110cc6 0x1934016409180c2 0x1a4427480d50796 0x24405683a30c6a)))) (q (q (q (w 0x19404480d11486 0xf4c059402d8022 0x3400880611486 0x13a406a80b1005a) (w 0x1940448a4301a2 0xf2c32686350d22 0x46a006c0910022 0xb60048d3f10f6)) (q (w 0x2c2400480cf01c1 0x294584802d00cb 0x343b78061004e 0xec085402d8002) (w 0x884032403b8106 0x343b7802d0076 0x114000802700c2 0x88c35d400d80a6))) (q (q (w 0x171c3d1402d8716 0x18600687748077 0x442ee877f06c6 0x6f427d40658ef2) (w 0x1ff438486e90b16 0x1b2c310850d076e 0x1f9c3f787570892 0x3401387cd0fc2)) (q (w 0x5e28680168123 0x1d9c049c5fb0f39 0x5c3ba408b8116 0x3cc522808b0ef6) (w 0x1dc4365870900ca 0x196a00bc00d0122 0x2bbc46688011cce 0x20e2045c6210dd2))))) (q (q (q (q (w 0x16404587670c26 0x1dc400b8291011a 0x3403280270122 0x173c06888d6802f) (w 0x5e00880170a46 0x2443f184d70a45 0x3401387e10fce 0x33202cc3950d7a)) (q (w 0x4c093803d06f6 0xc2c19c8673124e 0x1b140fc87590eb6 0x1acc35e86af005e) (w 0x4e31086e9072a 0x343ac81f90d89 0xbc57789f8805f 0x1924006850d0026))) (q (q (w 0x1ff2009c6210dd2 0x4c3ff87671c12 0x4e3bd8523001a 0x17fc017cd230ee9) (w 0x4c045c0c7007b 0x5c1ca86bd00b2 0x1dfc008800d00ca 0x4e0088ec900a6)) (q (w 0x100c00bc46d1aa9 0x34433440599a7e 0x4c67c803280cb 0x4e00885e30efe) (w 0x3042046caff0055 0x1dbc0468013004e 0x9ec1bd408d8002 0xbe2048c52312e6)))) (q (q (q (w 0x28e12782910876 0x1dc2056c27b06ad 0x24405640b183de 0x1dbc29185cf00f6) (w 0x1b941b340918002 0x28941e8839b0012 0x13b4000876f001a 0x234000876f15fe)) (q (w 0x43b78ec90122 0x6847058770815b 0x28c26d80c7074e 0x19241e580270092) (w 0x341ca86bd0c42 0x97441e40498026 0x233c02487390efa 0x23401981ed0c42))) (q (q (w 0x1dbc76480ad0122 0x22ec01940498002 0x4c000876f00b2 0x143439040138092) (w 0x7a43bd874d0eea 0x12400686210d5e 0x43b785e30026 0x1dca009c0530efe)) (q (w 0x37f434640499176 0x1dda046c9e10cf6 0x217c3b840918f46 0x16cc4b9810f01aa) (w 0x1ec008892302da 0x34c2051c013041a 0x388c1f98197114a 0x22f42e740ad8026))))))) (q (q (q (q (q (q (w 0x25cc0c089488167 0x50457b88d7052a 0x1ec10680ad1c46 0xa3a05bc0131246) (w 0x2b405980b7028e 0x388c00881410146 0x4c491807b041a 0x494234810e8147)) (q (w 0x262c5be89731b62 0x112c44689a9031a 0x4c00683f30ace 0x8ec0738376815b) (w 0x2ce0068d010ef2 0x2de00686cf08b5 0x13b405680b30c6a 0x2172056c0a30022))) (q (q (w 0x20ac3fc8761076a 0x2fe114898c8167 0x504043819714c5 0x51c3bc40c38006) (w 0x4400983f30186 0x17bc65640c3815a 0x1a043b983a71a5a 0x4c0138d010ee2)) (q (w 0x1cbc27b40c5801a 0x1a342ad8b2b07e2 0x1c74409867b0616 0x1fd440c88111036) (w 0x9c06287d30fca 0x1ba431a87330d22 0x30c00686210df2 0x12aa051c0a3015a)))) (q (q (q (w 0x243c48680ad8516 0xd1c3df8c370f12 0x33dc2a086c106e2 0x15f45b187c50dde) (w 0x1be4369808d0f96 0x188434886cf0e66 0x1ef43e187c90d96 0x9c3dd87b90f82)) (q (w 0x3427680130002 0x1e0c57f8014811b 0x1f9403588188187 0x4c2bd80270fa6) (w 0x1ae31a87330d22 0x9f413f8d010b59 0x344114810f004a 0x1d9a012c01512f2))) (q (q (w 0x2aec01287ef1866 0x11cc238834707da 0x3a443180e708f2 0x1a4449e806b0186) (w 0x18d433086b1113a 0x9c29a857d0e82 0x23400684ed0026 0x2b43a540258146)) (q (w 0x1f943e98605036a 0x102434f406b804e 0x18342d4832717ba 0x206c11785b913c2) (w 0x5dc2a0834b00d6 0x204438e881319ee 0x1f4c3f287f51032 0x1ccc3948691004e))))) (q (q (q (q (w 0x188437c86e90c6a 0x1ae0068661127a 0x2b63b085710f2d 0x3163ac85710f1d) (w 0x243c150827f017d 0x314474875f09c2 0x18d434880ad02ee 0x1ba41e5864d0cea)) (q (w 0x2aa05fc00d0c42 0x3401387ef0526 0x1dc404a80be8157 0xc00280d10066) (w 0x1ac06180ab002a 0x3401283cb0cea 0x23200ac0a3011a 0x2aa440940258186))) (q (q (w 0x1fd4401809b0e3a 0x4c01387d30fca 0x1be431a87330d22 0x2da035c00d0c42) (w 0x18d427680130afa 0x38c2046c06b004a 0x110c42e87750dfa 0x1ac012808d0156)) (q (w 0x28c00a83cb0cea 0x19b200ac045001a 0x11e405e877d07ea 0x1f7a012c0131bea) (w 0x1f3c3e880250d1a 0x4c6fa8479001a 0x15ec006814c804b 0x1ccc01283e509ba)))) (q (q (q (w 0x11e44d380130c6a 0x37d44c186350e66 0x5400080130ede 0x20340cc8150804b) (w 0x1acc70d80250fba 0x1dbc4c18479072a 0x540098df50002 0x240288314804b)) (q (w 0x136c5a084d91746 0x1160738d3f12ea 0x9c169888f14ad 0x13da028c013001a) (w 0x1384568890f0bda 0x1dd43b8877b0616 0xb4c028877d07da 0x3401384950bc6))) (q (q (w 0x4c00880590066 0x1ba431a8691002a 0x1461ca86bd0c42 0x182c24781350ac1) (w 0x7c42dc86b70cce 0x1dd43a6878503ea 0xa2c146876b0ef6 0x14438786c50bc6)) (q (w 0x188434887330dd2 0x15ec00680010c6a 0x4402c8033004a 0x125c02240518026) (w 0x28b436240458026 0x1e0c0288033004a 0x3422580b080a3 0x16427683cb0c9a)))))) (q (q (q (q (q (w 0x18d439983950d66 0x1ae00980510022 0x1dc43b58a850eed 0x1acc030806b0efa) (w 0x1440088059072a 0x1d32030c0110bc6 0x18d434887851866 0x156402f895e80d7)) (q (w 0x75c1d3843b1076 0x1dd403580e311c2 0x94009800d0066 0x18400a83950d7a) (w 0x19943b4408d80a2 0x1d543ad879f0e9e 0x1ea204ac6c503d6 0x1f443ea87d700d2))) (q (q (w 0x1a600687cf0eaa 0x2b40bb88e90e99 0x2542be8069018a 0x34276808d0066) (w 0x19d403080250026 0x442f180510796 0x20e407180aa80a3 0x4c1e589e10cea)) (q (w 0x1d9c0f587dd002a 0x9c02887ef004a 0x1d9c0f5809300c2 0x18402887dd0fde) (w 0x1dba00ac025004e 0x22ea012c00100b2 0x9401980730042 0x52012c0150026)))) (q (q (q (w 0xe6c50d403380e6 0x42402680d506ce 0x1af401e80c7021a 0x3401384ed0e82) (w 0xcc022801305c6 0x178c01280010ede 0x3312006c0010ede 0xf9404f89fb115e)) (q (w 0x4c000876f1bea 0x3400a80270092 0x2bfc02440138066 0x4c000876f004e) (w 0x60298015001a 0x361ca86bd05f1 0x3b22009c0210091 0x1c7a000c0110002))) (q (q (w 0x2008c0c71a02 0x3044a64015853a 0x45f082b1075a 0x9612080008043) (w 0x2013c2b30001 0xaec0004033857a 0x1360c38000808b 0x2028c18f0001)) (q (w 0x3e400040539052 0x1a607b800080c3 0x2039c0f50001 0x394000408d81e2) (w 0x25607680008127 0x204dc2b70001 0xac4000409f8586 0x2ae07f80008147))))) (q (q (q (q (w 0x2056c1890001 0xad400040b18572 0x2fe1238000816f 0x2060c2430001) (w 0xb0400040c3830a 0x33615f8000818b 0x206bc2ad0001 0x296c00040db91f6)) (q (w 0x3861be800081bf 0x2071c4250001 0x1bfc00040e5963e 0x3a61f7800081cf) (w 0x200ac0151919 0x95c00040ed8922 0x3c65b5800081df 0x207ac5370001))) (q (q (w 0x2a0c00040f79392 0x3ee25b800081f3 0x207fc5bb0001 0x172c00041018b82) (w 0x41e13c8000820b 0x2088c2450001 0x261c00041138a42 0x45e2e88000822b)) (q (w 0x208cc9050001 0x3ac000411d8f5a 0x4ae1ee800081d7 0x2096cb0f0001) (w 0x9dc000412f8bbe 0x4d628c80008267 0x209ccbdf0001 0x8fc000413b8be2)))) (q (q (q (w 0x52e48e80008293 0x20a6c94f0001 0x185c000414f835a 0x216042800082a7) (w 0x20adc51d0001 0x1594000415f8c46 0x5be639800082d3 0x20b9c62f0001)) (q (w 0x2d400041758402 0x5de4778000816b 0x20bdcc690001 0x15dc000417d8422) (w 0x60e484800082ff 0x20acc1590001 0x3f43c440019362 0x11ca0c2c7cb0f76))) (q (q (w 0x4941b48db112d6 0x2b40298033111e 0x83436280d8830f 0x36636287e503be) (w 0x4440a484ed02fd 0x9f2088c0530226 0x96400481690282 0x2a7c07880f705ae)) (q (w 0x444030806901ea 0x40c029859f01d6 0x1a609983cc80c3 0x3d62ee83f3030e) (w 0x25244a5813704f9 0x2b420b80c10232 0x3d42ee80610156 0x1c7433e881a8183)))))))) (q (q (q (q (q (q (q (w 0x28c1e681430452 0x24f407a80c10f06 0x18603085dd0cc2 0x256c0c3804501b1) (w 0x2a7c6d880f10146 0x3b24081806103be 0x21b43b940618bba 0x1efc36087bc8183)) (q (w 0x267407640d98f86 0x20e443387f081db 0x219c3f140f58f96 0x343c0724111901a) (w 0x2c240a341339a8e 0x50e24087a2826f 0x2141ce899300e1 0x21c0ac407192de))) (q (q (w 0x11b2042c65302a6 0x96c08581539986 0x5fe2f28073010a 0x5a46ca8c7b0a99) (w 0x61e4b78053061a 0x109c37484fd1045 0x18743a286210886 0xd207ac11101ea)) (q (w 0x57c07a87e511ce 0x4b409380f71266 0x137c004808701de 0x187c0ef818701da) (w 0x21406a8093012a 0x17943b780530ca6 0x5fc03880ef82fe 0x22d434985c681eb)))) (q (q (q (w 0x2c40bf809f0f06 0x1dbc31a86cf0d22 0x1a4c39d41118ef2 0x5f434887830886) (w 0x44431a86cf0706 0x3be0bf80ef01ea 0x1dba07acd0108c5 0x14b2077c77901de)) (q (w 0x26c4ef41118162 0x3bc2e7810b00ee 0x1c40b4807e824f 0xa430a803e80ff) (w 0x434049893301b6 0x1ec086807f00f6 0x5fc093809313be 0x432014c0ef0222))) (q (q (w 0x1de201fc96f00fe 0x18401540298052 0xa409d807300b6 0x31c68083848057) (w 0x4dc40180150976 0x43a00acb091d92 0x51c02dc0d1010e 0x1fcc0a1878e80c3)) (q (w 0x23404a801680ff 0x2040c1401780c2 0x1860ac8113010e 0x19cc27b85e90d51) (w 0x3b2427086e907ea 0xc2c40188130c42 0x1fd408380ef9022 0xac00a80171032))))) (q (q (q (q (w 0x36c08540158052 0x40c00a807700ca 0x254c0a540158052 0x5e02980850226) (w 0xbc0e6402980e6 0xbe04586688057 0x54a029c9330121 0xa612d810b0052)) (q (w 0x22c084406580e6 0x1de01f83950d7a 0x1af403b802f01b5 0x1946af803f072a) (w 0x5600a85dd002a 0xbe0ef873f0ee5 0x1f1a03bc0d90f89 0x1f243e287cb079e))) (q (q (w 0x41e498877681b3 0x4ca088c4490f0d 0x17e402a412794c2 0x1d3202aca070bfa) (w 0x1dfc3b9878302c2 0x34a096c5cf0ede 0x4ce084810b010e 0x43209bc17f007d)) (q (w 0x254004808702d2 0x2162f28653010a 0x2c404d8cc50e15 0x175c0d2413b8b9e) (w 0x1c2c05f80bb1462 0x4ce2e781090266 0x5fc00a813b0259 0x5f4202412d826e)))) (q (q (q (w 0x4b609680850277 0x82465c801d135d 0x1c2c03d8523016e 0x13ca0a1c0b1198a) (w 0xf2c34b8669005e 0x5fc00a81430012 0x2540468093026e 0xbe042813b025a)) (q (w 0x2df40be806d0ee5 0x46401e80e30266 0x44c1ca86bd006e 0x42c0638087157e) (w 0x5412d85a10212 0x1352017c02f0ede 0x24334808701ae 0xbe017808d012a))) (q (q (w 0x5c039803f01d9 0x43a00bc02f137a 0x5cc043803f8116 0xa41ca86bd0296) (w 0x1af401f406d84b6 0x155c3be403f872a 0x1dd43bf877b0e9a 0x173c12d80290eee)) (q (w 0x14ac07b4085802e 0x15400f84b9074e 0xbc1ca86b1002a 0x994475401f802e) (w 0x142c01e877b0efa 0x28c5be8e6f05d6 0xf2c34b83950d7a 0x4941558d0e80ab)))))) (q (q (q (q (q (w 0x1dcc00f8055004a 0x1b43b7803f00be 0x49c6af802904b6 0xbc0428175002e) (w 0x9605b8124803f 0xa601780270406 0x5c03980d70a5d 0x35c00f403f803e)) (q (w 0x240ef81d280ab 0x1a5c01982ed024a 0x23406280550796 0xa406a8047012a) (w 0x7c00b803f00e6 0x36641a686328067 0x1acc3ba87770f46 0xcc036c39500ab))) (q (q (w 0x1cc01f809301aa 0xbc6af8017003e 0x5409e8070803f 0x1362019c017005e) (w 0x148c23c80c7035e 0x11c3bb88bb0f46 0xa46af809301aa 0x1af400f8015010a)) (q (w 0xcc0178065072a 0x49c0094029802e 0x5c00f802907ee 0x28a009c015005e) (w 0x504004401581e2 0x560628014802f 0x3ac0518c1900d1 0x77c355401f8206)))) (q (q (q (w 0x4443f740298d8a 0x22ec13f870e805f 0x5ec7648101005e 0x2b44b981730976) (w 0x1ba402d85cf0206 0xbe00980610c42 0x9d453140338146 0xcc0c180ff0102)) (q (w 0xbe009805b005e 0x2544b9866902e5 0x4c0178033811a 0x139c249829a807f) (w 0x298a02dc103010e 0x5c01f80db010e 0x4c017808d012a 0x4c05686f2805f))) (q (q (w 0x59445d8028807f 0x173c764810300b2 0x5400f878300c2 0x4c017803f0b3e) (w 0x7e0098033002b 0x7c0a4805b01b5 0x540468095002e 0x4c2ee8013005e)) (q (w 0x5650784708027 0x5e0d585050799 0x1e0c22f869301b1 0xa64e38042803f) (w 0xbe3f881450fc5 0x542019ccc513f5 0x392014c0291266 0x6a01fc0130cae))))) (q (q (q (q (w 0x176c00940439266 0x16e05a871480b3 0xfc030c0130156 0x1964b78372807f) (w 0x2d4062801702b5 0x7a00bc01300c2 0xfc00b86350d22 0x5e00980b5018a)) (q (w 0x1e0c08988bb08bd 0x173c08485a1157e 0x2d406280cd002e 0x4c030849f007e) (w 0x38c08b8008802f 0x4c030849f002e 0x5c091805a802f 0x127c00440178026))) (q (q (w 0x25404680130156 0x4c00b805b003f 0xfe03d80f8802f 0x5e00985db002d) (w 0x59202dc19b0169 0x31403380cd0e1e 0x1e0c032805b0042 0x592010c0b50156)) (q (w 0x2afc066816f1176 0x1e0c05b80210212 0x7c01f80590936 0x47c0558181018a) (w 0x5c00980b50246 0x4c2f180130e2a 0x5e05b8c548027 0x7e338882f0389)))) (q (q (q (w 0x86116828104d1 0x18a01fc0410d35 0x1e94338815502e2 0x188446781c48083) (w 0x16e1cb843880b3 0x18627680d71351 0x1e940ef80b71285 0x18843748e7b0a16)) (q (w 0xd40ab803880c7 0x24f400781bb1566 0x5c433086e71cf6 0x1a0c0988021007e) (w 0x8dc44f400f8796 0x104143888304da 0x3c0e381ed17ba 0xf2c34186750042))) (q (q (w 0x39ec194803f02f2 0x4c434d86610dce 0x862d68782801f 0x1fba00bc027002d) (w 0xd63f187e50912 0x1f9201cc1830209 0x1fc201fc103122e 0x30c03c4035806a)) (q (w 0x424011808e8083 0x1bc47e40658216 0x92c091819480d3 0x42a037c1050296) (w 0x4a4009407180ea 0x1ee25e881280f3 0xee3f2803b0fc5 0x1e2040c1350011))))))) (q (q (q (q (q (q (w 0x15c49b40798a5a 0x1d82042c14b0012 0x7ac3ac875f097a 0x52a03bc077090e) (w 0x176c3b9807702da 0x2774004813500d2 0x1a600980850cc6 0x1dd43bd805b1a31)) (q (w 0x31c015871f084e 0xf2c34183950d7a 0x4243bc86610dce 0x16e00980690bb6) (w 0xfd423f834908b9 0x1e1406583af0ce6 0x1dbc3ba877b0eee 0x1acc35e803d122a))) (q (q (w 0x1de401ec395113a 0x1de2ed89bd0896 0x1dbc3bd84bd0ef9 0x198449e871b010b) (w 0x1f0403d8810810f 0x3a401e807b8fea 0x1dc2ed80870452 0x1a400380a900b6)) (q (w 0x1dea02dc0790026 0x16c202406991f2 0x1dec1cb876e80b7 0xf2c341802b0eea) (w 0x268a015c6610dce 0xac063858f081a 0x2ca42ed816d0026 0x1e449b8545137a)))) (q (q (q (w 0xae02d80050296 0x2554304842b0ea5 0x163c02f87850392 0x1af433a808b021e) (w 0xac22583950796 0x1e400985db137a 0x16c002814b02da 0x21e33887e68057)) (q (w 0x22e10c8e030dd9 0x164c1f4813f0631 0x1794045860f043a 0x13403c80130752) (w 0x24dc2a2854706ba 0x163a045c0050296 0x34b41c840118022 0x2ae0e888010ed2))) (q (q (w 0x2ac0338d010041 0x1449b83470022 0xac02d80130116 0x13fc59a86008023) (w 0x1e42258567013e 0x22e68082ce8043 0x22c225802109d9 0x1e4009802b0022)) (q (w 0x14001801300de 0x1bca008c77900b6 0x51a015c01101e6 0x16e00885dd0bc6) (w 0x21d404fc9bf0895 0x3442c78395113a 0x4403c802b00b6 0x1c7c3bc402b8ef2))))) (q (q (q (q (w 0x43c06385dd1a02 0x4c097841701f6 0x206202dc02b0022 0x51c3fa80ad81de) (w 0x1d6a05ac5e30bba 0x2cc1da875f0d6a 0x2b4330893d0e36 0x24f438d84b90bba)) (q (w 0x17c1ca86610d62 0x163c082810f0452 0x178c05a800301a2 0x44015805b0026) (w 0x13c438380188023 0xe2c27586bb0bca 0x1e400880810426 0xc8406e874c8033))) (q (q (w 0x77c0f5804b05fa 0x44009877305da 0x88c1e5869700f2 0xae03c80110bb6) (w 0x6401587070069 0x219400880810426 0x2afc08240198022 0xd600987190057)) (q (w 0x1c025c0b90209 0x64009805b81a6 0x1403740ad8212 0x640568003000b) (w 0x178c05240198026 0xfa037c0cf0012 0x178c02c8147145e 0x17c03e80a302da)))) (q (q (q (w 0x1bc563810f0306 0x47201fc0130bba 0x20c2f1863900ae 0x15e00c801112e6) (w 0xfc02b8ac70071 0x2e9400880190026 0x2062008c0110032 0xec01087c10d26)) (q (w 0xf2c34b809301aa 0x662ed801100e6 0xa43d181e1040d 0x64499828f030a) (w 0x15ec00984f10bb6 0x24c06a803b00f2 0x1ca41ca889d0d66 0x6600880730c6a))) (q (q (w 0x200c40780fd0f21 0x184010c9330f46 0x35403c803b0032 0x6600880730126) (w 0x3542ed8707008d 0xa600c801100e6 0x1df43bd84e1001d 0x2144042807e801f)) (q (w 0x6401483950d66 0x1cc04980d50026 0x3d414740198022 0x1e404f85dd1266) (w 0x6400880730126 0xc410c80a08053 0xe9c260864500ea 0x42e9805d0c02)))))) (q (q (q (q (q (w 0x214464580c50bba 0x1acc06d809108f2 0x1e400c8029072a 0x1cc049808d01aa) (w 0xf5c16e40018022 0x4c030802d1272 0xdac1d240198112 0xa649c831b0792)) (q (w 0x64014800f0edd 0x1a5c04680130c0a 0x8404480730796 0x35403c803b01b6) (w 0x400880730126 0x6458480da8033 0x629680110002 0x4609780fb082d))) (q (q (w 0xf9c0b5815d014d 0x12c410a82fd063e 0x45406f812500ba 0x2ec05c8027148e) (w 0x2c404d80b70212 0x86055881a8033 0xd1c01086b71089 0x23c61a8d150272)) (q (w 0x22c04d81350032 0x40c0408d010162 0x6600085db0026 0x49409c85a30145) (w 0x42401380bb0172 0x2c40458019016e 0x4c08180810bb6 0xcdc3bc40198002)))) (q (q (q (w 0x26c08480bb1a2a 0x180a010c0010162 0x106c2108529052e 0x9c08a81250962) (w 0x2dc59481090176 0x842f280770136 0x2a400c80b109da 0x6600081030102)) (q (w 0x22010caf30215 0xa600980e70082 0x40c00985db0115 0xb600080290162) (w 0x84016887500f5 0x18d436780b10052 0x400c80130206 0x26c0708d148043))) (q (q (w 0x1fd440183f50cda 0x4bc00080b10efa 0x176c01e40298026 0x2a4097808b0052) (w 0x4c00c80b10042 0x19200cc0010206 0x4c00c800300e2 0x24c05880528007)) (q (w 0xc00cc0d500e6 0x140c27640038002 0x25fc17d88890dc6 0x169a010c0b106be) (w 0xfd40a886a506aa 0x10f41dd87770782 0xe54359864b0f0a 0xe2c021874d0ef2))))) (q (q (q (q (w 0x2c401089330a6a 0x404d800316ee 0xa608181928043 0xb600080030012) (w 0x6e2ed8d010035 0x1dbc1fe80630efd 0x1b3c058874d0ef6 0xc6081877d0c6a)) (q (w 0x1f0440880631751 0x17c1a3801b0062 0x38408781391a2a 0x2ddc05880350136) (w 0x4c3be866313ba 0xb400181030042 0x1b54231401b8002 0xb404d8c8a805b))) (q (q (w 0x6c00080b10ef2 0x204435a8802805b 0x2afc087805f0062 0x26c08289330452) (w 0xc0148b770162 0x1df4330893d0036 0xb400080210026 0x4c0108029000a)) (q (w 0xe00180010206 0x354039809300a5 0xe00080b10006 0x3a9c3c286b70f05) (w 0x2ec0138d15024a 0x2dc040809b00ca 0x2c40818013026a 0x4084810b0046)))) (q (q (q (w 0x22c00b8064800b 0x42405881031872 0x42c00980050022 0x26c0b140058002) (w 0xc000800516ee 0x8e2000c0010032 0x179409089e9043e 0x1dbc13586608007)) (q (w 0x31c1d0824f0876 0x472002c0010212 0xe2402c401180a2 0x1c02581088033) (w 0x28b424340078026 0x1eec72780868037 0xe4c3ba401b8036 0x1ac4014c7770043))) (q (q (w 0xf6c00a8407072a 0x17405383a707c2 0x3a9c1798a2502ce 0x4d402f8b77042a) (w 0x49405d80a90136 0x8c04080b7004e 0x40c00081090216 0x33240ef8058805b)) (q (w 0x20d402c40318026 0xc44fd83d30efe 0xb421b82db198a 0x2c4051812502da) (w 0x20404d80b9004e 0x17c0818013016e 0x4084810b0046 0x8c081801300b6))))))))) (q (q (q (q (q (q (w 0x28fa016c1090216 0x17c00980318bb6 0x28c0b68dff0ede 0x42c0118a21157e) (w 0x4ac00240358212 0x1601680011bfe 0xb5c2a283e10005 0x291423b801500ba)) (q (w 0x28c026801318ce 0x2ec0008a21157e 0x8c6ff8035006e 0x1401681090216) (w 0x1dfc0f680588007 0x4940228032802b 0x541f28dd50432 0xd400280030ee6))) (q (q (w 0x4c051816d009a 0x45108abf00be 0xb4084810b0046 0x1600380368007) (w 0x42451089730006 0x23c00881348007 0x42408580230026 0xc43b740078006)) (q (w 0x2afc051816d12e6 0x424003802302ee 0x46009810b00be 0xcfc60685450b29) (w 0xf4c44a89fb0666 0x28c0b680110032 0x4c0038177157e 0x42c011805f0002)))) (q (q (q (w 0x1e001802d0212 0x23c027811d1871 0x42c00181090046 0x8c01540038026) (w 0xc0bb81090216 0x36c001c013000e 0xf9469a8af0800f 0x3421d84dd1446)) (q (w 0x1c03a810d018e 0x2342ed83a109da 0x1e000800300e6 0xc0398107049d) (w 0x403a810d018e 0x289455b84ae801b 0xba2008cdf507ca 0x1dfc1e581ed0d2e))) (q (q (w 0x3403387730022 0x4c00380db15fe 0xc03980930002 0x30040b6801a800f) (w 0x4c2ee85db09da 0x1c0018073011a 0x2f41c485f2801b 0x24c02480010026)) (q (w 0x3403380070006 0x1c243038ae68023 0x178c04f83890c6a 0x12403980130022) (w 0x3400380030126 0x1ac017878c801b 0x12400687410d66 0x24c06a8013000e))))) (q (q (q (q (w 0x1b2003c00300e6 0xe84049807301aa 0x3600380030002 0x18142ed800f098d) (w 0x1dcc049800d0092 0x1cc00387410d66 0x1b4009800301aa 0x24c003807301aa)) (q (w 0x1b22006c5dd0006 0x1e8c23c8df5142a 0x3541278a250eee 0x34003800300e6) (w 0x1543a0400d8002 0x34039809301aa 0x1e00380030026 0x1dcc3a681eb05d9))) (q (q (w 0x12400983cb0d2e 0x1e0018093000e 0x5143c2400d8162 0x1dbc057800f8eee) (w 0x19d41ca86b30206 0x272c01240118796 0x4c2ed8010802b 0x3400b809301aa)) (q (w 0x54003800300e6 0x1dd2008c007004e 0x1dbc1c28ba716da 0x1e8c23c84d90876) (w 0x1af435987771b32 0xc042038103072a 0x466280d5144a 0x36c00580110126)))) (q (q (q (w 0xc039800d000e 0x1c3958000800f 0xe2458480c08017 0x36c0448c030092) (w 0x24c009800b10f6 0x2c400380010006 0xe54359800e8003 0x24c06a80010ed6)) (q (w 0x357c000c00300e6 0x1e0008ec88007 0x1342005c0010e29 0xc202400d80e2) (w 0x22ec03a80da801f 0x31c0bd8109021a 0xf2c098868304da 0x4c00787150ef6))) (q (q (w 0xc03387730002 0x15e2003c0070ede 0x1cc0b7810b034e 0x3c05f8036801f) (w 0x4764801300e6 0x175c0a7800c801f 0x1cc0a689e3086e 0x438a81030026)) (q (w 0x1cc1bb4011800e 0x544998462802b 0xc0588d010ef2 0x1200ac0070136) (w 0x32e2002c0070206 0x9c00e8125042a 0x3405480208033 0x42c21b877700be)))))) (q (q (q (q (w 0x492006c3a70206 0x43200dc215004e 0x1c2c05b80750032 0x8600180070136) (w 0x198433f80c700d1 0x9b406480288047 0x8c086805f146e 0x49410b82f304fe)) (q (w 0x2401080b7004e 0x1abc006808d012a 0x4c33086210cfe 0x101c4fd83a70016) (w 0x26c0088cc50602 0x1c0018a250162 0x153c0b6801e8013 0x36009805f0732))) (q (q (w 0xa0c3c284110efd 0x9fc17981df13a2 0xe941a3802308c2 0x4341a180d50eee) (w 0x233c0068a2b0216 0x198c31087090d86 0x46c1ea89350c6a 0xc041d384070012)) (q (w 0x4c0088cc513f6 0x289408180b10136 0x26001800b000e 0x49410b894b05e5) (w 0x36c01080b7004e 0x1cc662808d0016 0x2c404d8009000a 0x36a005c003000e)))) (q (q (q (w 0xdac005800d932e 0x24002808d00e6 0x1dbc00a8003144a 0x16c2008c0070206) (w 0x42405f80bb01be 0x272009c073006e 0x36c02e801d0036 0x2f2c03e8b77109a)) (q (w 0x277c05b809902ee 0x4c04d80b10ef2 0x400381030022 0x40c3b780090006) (w 0x260078001800e 0x1f45bb801901b5 0x26c0b181771796 0x1de404b8011000e))) (q (w 0x2c405b80171a02 0x26c0b180090206 0x32007c011000e 0x14512817706d6) (w 0x2400780030016 0x1c081876f0002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h12 h55 h59 h61 h76 h79 h80 h94 h95 h107 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u43 := (R (R (R Z3929 u12 12) u76 76) u107 107)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4113,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1212,Z2109,Z3111⟩,⟨(R u79 Z340 79),Z1395,Z2333,Z3577⟩,⟨(R u94 Z705 94),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u123 Z2629 123),Z3813⟩,⟨Z1052,(R u98 Z1942 98),Z2875,(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4155,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1231,(R u98 Z2160 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z402,(R (R Z1469 u30 30) u61 61),Z2368,Z3641⟩,⟨(R u82 Z907 82),(R (R Z1796 u97 97) u107 107),Z2678,Z3847⟩,⟨(R u18 Z1089 18),(R (R Z2008 u111 111) u119 119),Z2920,Z4017⟩⟩,⟨⟨(R u1 Z207 1),Z1267,(R u43 Z2228 43),Z3327⟩,⟨(R u65 Z452 65),(R u94 Z1535 94),Z2446,Z3733⟩,⟨Z960,(R u98 Z1840 98),(R (R Z2726 u55 55) u61 61),Z3881⟩,⟨Z1141,Z2029,Z2977,Z4041⟩⟩,⟨⟨Z303,Z1343,(R Z2300 u61 61),Z3493⟩,⟨(R u79 Z645 79),(R u63 Z1568 63),Z2499,Z3774⟩,⟨(R u82 Z1007 82),Z1893,(R Z2776 u50 50),Z3913⟩,⟨Z1184,Z2055,(R u127 (R u123 Z3057 123) 127),Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4129,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1216,(R u34 Z2122 34),(R Z3198 u61 61)⟩,⟨(R u79 Z344 79),Z1403,Z2341,Z3594⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u43 Z1754 43),(R Z2643 u119 119),Z3826⟩,⟨Z1063,(R u98 Z1950 98),(R Z2883 u55 55),Z3944⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4159,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,(R u43 Z2174 43),(R u63 Z3268 63)⟩,⟨Z406,(R u94 Z1478 94),Z2374,Z3680⟩,⟨Z922,(R u34 Z1802 34),Z2691,Z3858⟩,⟨(R u82 Z1109 82),Z2013,(R (R Z2933 u59 59) u61 61),Z4024⟩⟩,⟨⟨(R u65 Z225 65),(R Z1282 u81 81),Z2240,Z3335⟩,⟨(R u43 Z528 43),(R u94 Z1540 94),Z2453,Z3739⟩,⟨(R Z966 u81 81),Z1854,(R (R Z2747 u119 119) u125 125),Z3885⟩,⟨(R Z1155 u55 55),Z2040,(R Z2991 u50 50),Z4048⟩⟩,⟨⟨Z310,(R Z1363 u59 59),Z2311,Z3521⟩,⟨Z651,(R Z1628 u30 30),Z2525,Z3789⟩,⟨(R u82 Z1011 82),(R Z1901 u97 97),Z2782,Z3917⟩,⟨Z1189,Z2059,Z3085,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4135,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1223,(R u34 Z2132 34),Z3220⟩,⟨Z357,Z1425,Z2356,Z3614⟩,⟨Z791,(R u43 Z1766 43),Z2654,Z3830⟩,⟨(R Z1070 u81 81),(R Z1982 u55 55),Z2901,Z3951⟩⟩,⟨⟨⟨Z173,Z4163,Z173,Z173⟩,Z1245,(R u43 Z2185 43),(R u63 Z3272 63)⟩,⟨(R u1 Z423 1),(R (R Z1499 u95 95) u125 125),Z2381,Z3686⟩,⟨Z935,(R u98 Z1826 98),(R Z2697 u114 114),Z3868⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2017,(R u123 Z2941 123),Z4030⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1297 18),(R Z2270 u107 107),Z3349⟩,⟨(R u79 Z555 79),(R u94 Z1546 94),Z2460,Z3759⟩,⟨(R u18 Z974 18),Z1868,(R (R Z2752 u119 119) u125 125),Z3900⟩,⟨Z1167,Z2044,Z3004,Z4055⟩⟩,⟨⟨Z329,(R u123 Z1371 123),(R (R Z2325 u111 111) u125 125),Z3540⟩,⟨(R u79 Z658 79),(R u94 Z1643 94),Z2594,Z3800⟩,⟨Z1027,(R u34 Z1911 34),Z2794,(R (R Z3924 u12 12) u76 76)⟩,⟨Z1196,(R u43 Z2067 43),(R Z3093 u59 59),Z4078⟩⟩⟩,⟨⟨⟨⟨Z113,Z4139,Z113,Z113⟩,Z1227,(R u98 Z2151 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z373,(R Z1444 u76 76),Z2361,Z3620⟩,⟨(R (R Z798 u12 12) u15 15),Z1782,Z2665,Z3835⟩,⟨Z1076,Z1988,(R (R Z2909 u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4167,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1254,(R (R u43 Z2196 43) u59 59),Z3318⟩,⟨(R u65 Z446 65),(R u94 Z1530 94),(R u63 (R u43 Z2394 43) 63),Z3719⟩,⟨Z949,(R u98 Z1836 98),Z2719,Z3876⟩,⟨Z1130,Z2025,Z2966,Z4034⟩⟩,⟨⟨Z288,(R u94 (R u82 Z1325 82) 94),Z2283,Z3472⟩,⟨Z628,(R u63 Z1557 63),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3763⟩,⟨(R u82 Z997 82),Z1880,Z2757,Z3906⟩,⟨(R (R Z1179 u95 95) u119 119),Z2051,(R u127 (R u123 Z3045 123) 127),Z4061⟩⟩,⟨⟨Z333,(R u123 Z1383 123),Z2329,Z3559⟩,⟨Z664,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨Z1039,(R u34 Z1922 34),(R Z2805 u114 114),(R (R Z3931 u12 12) u76 76)⟩,⟨Z1202,(R u43 Z2080 43),(R u123 Z3100 123),Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4124,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1213,(R (R Z2114 u97 97) u107 107),(R Z3123 u128 128)⟩,⟨(R u79 Z341 79),Z1398,Z2335,Z3579⟩,⟨(R u94 Z707 94),Z1746,(R u123 Z2634 123),Z3816⟩,⟨Z1053,(R u98 Z1943 98),Z2878,(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4156,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1232,Z2166,(R u63 Z3265 63)⟩,⟨(R Z403 u80 80),(R (R Z1470 u30 30) u61 61),Z2369,Z3642⟩,⟨(R u82 Z910 82),Z1799,Z2679,Z3848⟩,⟨(R Z1100 u30 30),(R (R Z2009 u111 111) u119 119),Z2921,Z4018⟩⟩,⟨⟨(R u1 Z211 1),Z1273,(R u43 Z2229 43),Z3328⟩,⟨(R (R Z506 u66 66) u76 76),(R u94 Z1536 94),Z2448,Z3735⟩,⟨Z961,(R u98 Z1841 98),Z2732,Z3882⟩,⟨(R Z1151 u55 55),Z2030,Z2978,Z4044⟩⟩,⟨⟨Z304,Z1344,(R Z2302 u61 61),Z3495⟩,⟨(R u79 Z646 79),(R u63 Z1571 63),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3784⟩,⟨(R u82 Z1008 82),Z1894,(R Z2778 u50 50),Z3914⟩,⟨Z1185,Z2056,(R u127 (R u123 Z3062 123) 127),Z4069⟩⟩⟩,⟨⟨⟨⟨Z88,Z4130,Z88,Z88⟩,Z1217,(R u34 Z2125 34),(R (R Z3199 u30 30) u61 61)⟩,⟨Z345,Z1407,Z2343,Z3595⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u43 Z1763 43),Z2647,Z3827⟩,⟨Z1064,Z1958,(R Z2884 u55 55),Z3945⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4160,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1236,(R u43 Z2177 43),(R u63 Z3269 63)⟩,⟨(R u1 Z417 1),(R u94 Z1479 94),Z2375,Z3682⟩,⟨Z924,(R u34 Z1810 34),Z2692,Z3860⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2014,(R (R Z2934 u59 59) u61 61),Z4025⟩⟩,⟨⟨(R u65 Z227 65),(R Z1285 u81 81),(R Z2249 u12 12),Z3337⟩,⟨(R u43 Z532 43),(R u94 Z1541 94),Z2456,Z3741⟩,⟨(R Z967 u81 81),Z1855,(R (R Z2748 u119 119) u125 125),Z3886⟩,⟨Z1156,Z2041,Z2992,Z4049⟩⟩,⟨⟨Z316,(R Z1364 u59 59),Z2320,Z3531⟩,⟨Z654,(R Z1629 u30 30),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3794⟩,⟨(R u82 Z1012 82),(R Z1903 u97 97),Z2783,(R (R Z3918 u12 12) u76 76)⟩,⟨Z1190,Z2060,Z3086,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4136,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1224,(R u34 Z2134 34),(R u94 Z3221 94)⟩,⟨Z361,Z1427,Z2357,Z3616⟩,⟨Z792,(R Z1769 u33 33),Z2655,Z3831⟩,⟨(R Z1071 u81 81),(R Z1983 u55 55),Z2904,Z3952⟩⟩,⟨⟨⟨Z186,Z4164,Z186,Z186⟩,Z1247,(R (R u43 Z2191 43) u59 59),(R u63 Z3273 63)⟩,⟨(R u1 Z424 1),(R u94 Z1527 94),(R u63 Z2385 63),Z3697⟩,⟨Z936,(R u98 Z1827 98),(R Z2699 u114 114),Z3873⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2019,Z2946,Z4031⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1302 18),(R (R Z2273 u76 76) u107 107),Z3422⟩,⟨(R (R Z562 u76 76) u107 107),(R u94 Z1547 94),Z2461,Z3760⟩,⟨(R u18 Z981 18),(R Z1874 u33 33),Z2753,Z3901⟩,⟨(R Z1176 u95 95),Z2045,(R Z3015 u114 114),Z4056⟩⟩,⟨⟨Z330,(R u123 Z1376 123),(R (R Z2326 u111 111) u125 125),Z3542⟩,⟨(R u79 Z659 79),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2597,Z3801⟩,⟨Z1032,(R u34 Z1916 34),Z2795,(R (R Z3925 u12 12) u76 76)⟩,⟨Z1197,Z2074,(R Z3094 u59 59),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4140,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1228,(R u98 Z2154 98),(R u63 Z3235 63)⟩,⟨Z383,(R Z1446 u76 76),Z2363,Z3632⟩,⟨(R u18 Z894 18),Z1791,(R Z2670 u50 50),Z3837⟩,⟨(R u18 Z1077 18),Z1997,(R (R Z2910 u119 119) u128 128),Z3958⟩⟩,⟨⟨Z194,(R Z1256 u17 17),Z2223,Z3323⟩,⟨(R u65 Z447 65),(R u94 Z1532 94),(R u63 Z2396 63),Z3721⟩,⟨Z950,(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61),Z3877⟩,⟨Z1132,Z2026,Z2968,Z4035⟩⟩,⟨⟨(R Z296 u66 66),(R u94 (R u82 Z1331 82) 94),Z2285,Z3488⟩,⟨Z637,(R u63 Z1560 63),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3765⟩,⟨(R u82 Z998 82),Z1881,Z2762,Z3908⟩,⟨(R (R Z1180 u95 95) u119 119),Z2052,(R u127 (R u123 Z3049 123) 127),Z4062⟩⟩,⟨⟨(R u79 Z334 79),(R u123 Z1387 123),Z2330,Z3572⟩,⟨Z669,(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3808⟩,⟨Z1043,(R u98 Z1932 98),Z2859,(R (R Z3934 u12 12) u76 76)⟩,⟨Z1205,(R Z2089 u33 33),(R u123 Z3101 123),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4127,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1214,(R Z2115 u97 97),Z3177⟩,⟨Z342,Z1399,Z2337,Z3591⟩,⟨(R Z719 u80 80),(R u43 Z1751 43),(R u123 Z2635 123),Z3817⟩,⟨Z1057,(R u98 Z1944 98),(R Z2880 u55 55),(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4157,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1233,(R u43 Z2171 43),(R u63 Z3266 63)⟩,⟨(R Z404 u80 80),(R (R Z1471 u30 30) u61 61),Z2370,Z3661⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1800 34),Z2680,Z3849⟩,⟨(R u82 Z1103 82),(R (R Z2010 u111 111) u119 119),Z2922,Z4019⟩⟩,⟨⟨(R u1 Z212 1),Z1274,(R u43 Z2231 43),Z3331⟩,⟨(R (R Z509 u66 66) u76 76),(R u94 Z1538 94),Z2450,Z3737⟩,⟨Z962,Z1850,Z2736,Z3883⟩,⟨(R Z1153 u55 55),Z2031,(R Z2989 u50 50),Z4045⟩⟩,⟨⟨Z306,Z1349,Z2307,Z3496⟩,⟨(R u79 Z647 79),Z1606,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3786⟩,⟨(R u82 Z1009 82),Z1898,(R Z2779 u50 50),Z3915⟩,⟨Z1187,Z2057,(R u123 (R Z3068 u107 107) 123),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4131,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1218,(R u34 Z2128 34),(R (R Z3200 u30 30) u61 61)⟩,⟨(R u79 Z346 79),Z1412,Z2345,Z3596⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u43 Z1764 43),Z2652,Z3828⟩,⟨Z1065,Z1962,Z2897,Z3946⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4161,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1239,(R u43 Z2179 43),(R u63 Z3270 63)⟩,⟨(R u1 Z420 1),(R u94 Z1481 94),Z2376,Z3683⟩,⟨Z926,(R u34 Z1811 34),(R Z2695 u114 114),Z3861⟩,⟨(R u82 Z1114 82),Z2015,(R (R Z2935 u59 59) u61 61),Z4028⟩⟩,⟨⟨(R u65 Z231 65),(R Z1286 u81 81),Z2261,Z3339⟩,⟨(R (R Z533 u12 12) u15 15),(R u94 Z1542 94),Z2458,Z3756⟩,⟨Z970,Z1866,(R Z2749 u119 119),(R (R Z3895 u12 12) u76 76)⟩,⟨Z1158,Z2042,Z2997,Z4050⟩⟩,⟨⟨Z319,(R Z1366 u59 59),(R (R Z2323 u111 111) u125 125),Z3538⟩,⟨(R u79 Z656 79),(R Z1630 u30 30),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3797⟩,⟨Z1023,(R u34 Z1906 34),Z2787,(R (R Z3922 u12 12) u76 76)⟩,⟨Z1191,Z2064,Z3091,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4137,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1225,(R u98 Z2145 98),(R u94 Z3222 94)⟩,⟨Z362,Z1433,Z2358,Z3618⟩,⟨Z793,Z1778,Z2656,Z3832⟩,⟨(R Z1072 u81 81),(R Z1984 u55 55),(R (R Z2906 u119 119) u128 128),Z3955⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4165,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1248,(R (R u43 Z2193 43) u59 59),(R u63 Z3274 63)⟩,⟨(R u65 Z434 65),(R u94 Z1528 94),(R u63 (R u43 Z2388 43) 63),Z3716⟩,⟨(R Z938 u17 17),(R u98 Z1828 98),Z2700,Z3874⟩,⟨(R u82 Z1121 82),Z2020,(R Z2963 u125 125),Z4032⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1303 18),Z2276,Z3441⟩,⟨Z618,(R u94 Z1551 94),Z2472,Z3761⟩,⟨(R u18 Z983 18),(R Z1875 u33 33),Z2755,Z3902⟩,⟨(R (R Z1177 u95 95) u119 119),Z2046,(R Z3016 u114 114),Z4059⟩⟩,⟨⟨(R u79 Z331 79),Z1381,(R Z2327 u125 125),Z3543⟩,⟨(R u79 Z660 79),(R u34 Z1719 34),Z2598,Z3803⟩,⟨Z1037,(R u34 Z1917 34),(R Z2802 u114 114),(R (R Z3928 u12 12) u76 76)⟩,⟨Z1199,(R u43 Z2076 43),(R Z3096 u59 59),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4153,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1229,(R u98 Z2157 98),(R u63 Z3236 63)⟩,⟨(R Z400 u80 80),Z1447,Z2365,Z3635⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1793 u97 97) u107 107),(R Z2671 u50 50),Z3839⟩,⟨(R u18 Z1083 18),(R (R Z2005 u111 111) u119 119),(R Z2911 u128 128),Z3959⟩⟩,⟨⟨(R u1 Z205 1),(R Z1260 u17 17),(R u43 Z2224 43),Z3324⟩,⟨(R u65 Z449 65),(R u94 Z1533 94),(R u63 (R u43 Z2399 43) 63),Z3722⟩,⟨Z951,(R u98 Z1838 98),(R (R Z2722 u55 55) u61 61),Z3879⟩,⟨Z1135,Z2027,Z2969,Z4038⟩⟩,⟨⟨(R Z298 u66 66),(R u94 (R u82 Z1332 82) 94),(R Z2297 u61 61),Z3489⟩,⟨Z638,(R u63 Z1562 63),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3771⟩,⟨(R u82 Z999 82),Z1886,Z2767,Z3909⟩,⟨(R (R Z1181 u95 95) u119 119),Z2053,(R u127 (R u123 Z3051 123) 127),Z4063⟩⟩,⟨⟨(R u79 Z335 79),(R Z1388 u95 95),Z2331,Z3574⟩,⟨(R Z694 u30 30),(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3809⟩,⟨(R Z1046 u17 17),(R u98 Z1936 98),Z2871,(R (R Z3935 u12 12) u76 76)⟩,⟨Z1210,Z2096,(R u123 Z3105 123),Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4128,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1215,Z2117,Z3194⟩,⟨(R u79 Z343 79),Z1401,Z2339,Z3593⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1752,(R u123 Z2640 123),Z3823⟩,⟨Z1058,(R u98 Z1948 98),(R Z2881 u55 55),Z3943⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4158,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1234,(R u43 Z2172 43),(R u63 Z3267 63)⟩,⟨(R Z405 u80 80),(R Z1473 u61 61),Z2371,Z3670⟩,⟨Z917,(R u34 Z1801 34),Z2690,Z3854⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2011,Z2932,Z4022⟩⟩,⟨⟨(R u65 Z221 65),Z1280,Z2235,Z3333⟩,⟨Z512,(R u94 Z1539 94),Z2452,Z3738⟩,⟨(R Z964 u81 81),Z1852,Z2745,Z3884⟩,⟨(R Z1154 u55 55),Z2039,(R Z2990 u50 50),Z4046⟩⟩,⟨⟨Z307,Z1355,Z2309,Z3498⟩,⟨(R u79 Z648 79),Z1623,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3787⟩,⟨(R u82 Z1010 82),(R Z1900 u97 97),Z2781,Z3916⟩,⟨Z1188,Z2058,Z3071,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4132,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1222,(R u34 Z2131 34),(R (R Z3201 u30 30) u61 61)⟩,⟨Z349,Z1421,Z2349,Z3613⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1765,Z2653,Z3829⟩,⟨Z1069,(R Z1979 u55 55),Z2898,Z3949⟩⟩,⟨⟨⟨Z139,Z4162,Z139,Z139⟩,Z1242,(R u43 Z2183 43),(R u63 Z3271 63)⟩,⟨(R u1 Z421 1),Z1490,Z2380,Z3684⟩,⟨Z934,(R u34 Z1813 34),(R Z2696 u114 114),Z3866⟩,⟨(R u82 Z1115 82),Z2016,(R (R Z2938 u59 59) u61 61),Z4029⟩⟩,⟨⟨(R u65 Z232 65),Z1288,Z2266,Z3341⟩,⟨(R u79 Z550 79),(R u94 Z1545 94),Z2459,Z3758⟩,⟨(R u18 Z972 18),Z1867,(R (R Z2750 u119 119) u125 125),Z3896⟩,⟨Z1161,Z2043,Z3003,Z4053⟩⟩,⟨⟨(R u79 Z328 79),(R Z1367 u59 59),(R Z2324 u111 111),Z3539⟩,⟨(R u79 Z657 79),Z1631,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3799⟩,⟨Z1025,(R u34 Z1910 34),Z2793,(R (R Z3923 u12 12) u76 76)⟩,⟨Z1192,(R u43 Z2065 43),(R Z3092 u59 59),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4138,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1226,(R u98 Z2148 98),(R u94 Z3223 94)⟩,⟨Z372,Z1438,Z2359,Z3619⟩,⟨Z797,Z1779,Z2664,Z3833⟩,⟨(R Z1074 u81 81),Z1985,(R (R Z2907 u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4166,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1251,(R (R u43 Z2195 43) u59 59),Z3317⟩,⟨(R u65 Z443 65),(R u94 Z1529 94),(R u63 Z2390 63),Z3718⟩,⟨Z948,(R u98 Z1829 98),Z2710,Z3875⟩,⟨Z1129,Z2021,Z2965,Z4033⟩⟩,⟨⟨(R u65 Z239 65),(R u94 (R u82 Z1319 82) 94),Z2281,Z3456⟩,⟨Z624,(R u94 Z1552 94),(R (R Z2482 u111 111) u128 128),Z3762⟩,⟨(R u18 Z985 18),(R Z1877 u33 33),Z2756,Z3903⟩,⟨(R Z1178 u119 119),Z2047,(R Z3017 u114 114),Z4060⟩⟩,⟨⟨Z332,(R u123 Z1382 123),(R (R Z2328 u111 111) u125 125),Z3546⟩,⟨Z663,(R u34 Z1720 34),(R (R Z2615 u55 55) u59 59),Z3805⟩,⟨Z1038,(R u34 Z1918 34),(R Z2804 u114 114),(R (R Z3930 u12 12) u76 76)⟩,⟨Z1200,(R u43 Z2077 43),(R u123 Z3099 123),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4154,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1230,(R u98 Z2158 98),(R u63 Z3246 63)⟩,⟨(R Z401 u80 80),Z1464,Z2367,Z3639⟩,⟨(R u82 Z906 82),(R (R Z1794 u97 97) u107 107),(R Z2673 u50 50),Z3841⟩,⟨(R u18 Z1088 18),(R Z2006 u111 111),Z2912,Z3960⟩⟩,⟨⟨(R u1 Z206 1),Z1262,(R u43 Z2226 43),Z3325⟩,⟨(R u65 Z450 65),(R u94 Z1534 94),Z2435,Z3725⟩,⟨Z953,(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),Z3880⟩,⟨Z1140,Z2028,Z2972,Z4040⟩⟩,⟨⟨Z300,Z1341,(R Z2299 u61 61),Z3491⟩,⟨(R Z640 u15 15),(R u63 Z1566 63),Z2488,Z3773⟩,⟨(R u82 Z1000 82),Z1892,Z2768,Z3912⟩,⟨Z1182,Z2054,(R u127 (R u123 Z3055 123) 127),Z4064⟩⟩,⟨⟨Z336,Z1394,Z2332,Z3575⟩,⟨(R Z695 u30 30),(R u98 Z1739 98),(R u123 Z2622 123),Z3810⟩,⟨Z1051,(R u98 Z1937 98),Z2872,(R (R Z3936 u12 12) u76 76)⟩,⟨Z1211,Z2097,(R u123 Z3107 123),Z4112⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
