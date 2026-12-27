import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2400370 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133055940280416) (lf 90119) (lf 90119)) (lf 96218610196615) (lf 123709085556881) (lf 3408175)) (node (lf 918828892453707914) (lf 62126769446959) (lf 119311441666201) (lf 3506535)) (node (lf 47832447000599) (lf 66524816023607) (lf 9150634525732254580904) (lf 100066027552796)) (node (lf 86321998758028) (lf 11953940565911115726914) (lf 1990839) (lf 136351119769646))) (node (node (node (lf 4764803079) (lf 133057014022256) (lf 4764803079) (lf 4764803079)) (lf 12416589993) (lf 14430150867) (lf 3522875)) (node (lf 96216999387271) (lf 132504104607917) (lf 53332555702301) (lf 3252619)) (node (lf 118209782161559) (lf 9150418326558640242840) (lf 15906726093) (lf 105563719991326)) (node (lf 10671538318) (lf 1035937878814244998) (lf 16711884985) (lf 14362001466))) (node (node (lf 9740205152083657170950) (lf 3288703019) (lf 16443416787) (lf 3244363)) (node (lf 936845489248256136) (lf 819754100241744018) (lf 8929260084949279064226) (lf 95667175669776)) (node (lf 119309428007061) (lf 106115557138589) (lf 132506990543024) (lf 475171)) (node (lf 53328528777233) (lf 5167996939) (lf 3227907) (lf 128655746220096))) (node (node (lf 5033385995) (lf 1360113478899417102) (lf 66526426882133) (lf 3539287)) (node (lf 10403111059) (lf 12685058197) (lf 128108608643239) (lf 10939990040)) (node (lf 10671595675) (lf 106115557171377) (lf 2007157) (lf 16241279011)) (node (lf 1384611) (lf 15906480269) (lf 3490073) (lf 16241942642)))) (node (node (node (node (lf 1204359) (lf 15705350250) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 132505178546321) (lf 3522863)) (node (lf 2080514063) (lf 62126769446953) (lf 136904298930377) (lf 3244397)) (node (lf 30238650327047) (lf 66524816023577) (lf 7181262891) (lf 117658213859356)) (node (lf 1302559) (lf 1745097) (lf 1117025763931635894) (lf 13087719478))) (node (node (lf 4764917767) (lf 15637881001) (lf 14430134419) (lf 3440961)) (node (lf 711647915559436422) (lf 132503030800529) (lf 1585320401323098144) (lf 3473785)) (node (lf 118208171532423) (lf 4094124059) (lf 15906480301) (lf 123155906297886)) (node (lf 35736342749213) (lf 7047094345) (lf 942187) (lf 15435874362))) (node (node (lf 110511187370119) (lf 7315365933) (lf 16443416725) (lf 3440975)) (node (lf 3422724115) (lf 4094074931) (lf 958565) (lf 9664225296)) (node (lf 7969822186296669536392) (lf 12953559197) (lf 7852679267) (lf 1597475)) (node (lf 53330676293657) (lf 15772246155) (lf 3350935) (lf 14362001475))) (node (node (lf 13624254603) (lf 792729753094504590) (lf 66526426882121) (lf 3440993)) (node (lf 14161240211) (lf 31339772796951) (lf 66528037642343) (lf 10201096216)) (node (lf 10671579275) (lf 12953551024) (lf 16443662549) (lf 100067235512366)) (node (lf 1482921) (lf 183623408467982) (lf 3440927) (lf 14362124374)))) (node (node (node (node (lf 1335435) (lf 16644874360) (lf 1335435) (lf 1335435)) (lf 3288670247) (lf 1080978823225868432) (lf 3326259)) (node (lf 3154239499) (lf 132503030849709) (lf 9150593986187843240136) (lf 3441009)) (node (lf 87421443301523) (lf 101717107875993) (lf 129758144512170) (lf 128653330300956)) (node (lf 1288047087694594070) (lf 1630279) (lf 1693419988130267224) (lf 126456051843126))) (node (node (lf 13355786375) (lf 32438747488267) (lf 5973385299) (lf 3547567)) (node (lf 97316511015053) (lf 8855234388183685070992) (lf 1843416) (lf 3219847)) (node (lf 7896026205551422750854) (lf 11584825526706189451290) (lf 1657386792527921200) (lf 128653464518686)) (node (lf 53328528793625) (lf 14564335817) (lf 16443613373) (lf 16643981370))) (node (node (lf 110512261177481) (lf 12685025453) (lf 1540279456911474710) (lf 3162451)) (node (lf 5570224147) (lf 7852236853) (lf 2007269) (lf 15369109520)) (node (lf 17044376608787) (lf 1581121) (lf 7718330451) (lf 15033172003)) (node (lf 352291) (lf 7315497035) (lf 3547567) (lf 1876163))) (node (node (lf 11476885643) (lf 96218677297294) (lf 66526963769369) (lf 3539297)) (node (lf 99516339658901) (lf 1396146124410372118) (lf 132506789404841) (lf 15369175064)) (node (lf 33537051025421) (lf 614467) (lf 16443416757) (lf 13087653934)) (node (lf 1876149) (lf 5436448785) (lf 3178789) (lf 131955757547606)))) (node (node (node (node (lf 873787397950750854) (lf 136354877866086) (lf 873787397950750854) (lf 873787397950750854)) (lf 7046897705) (lf 47834460741651) (lf 3473719)) (node (lf 3154370575) (lf 106114751783057) (lf 1720474) (lf 3539313)) (node (lf 100615985504407) (lf 136902151184553) (lf 13429720636300764741676) (lf 10603487262)) (node (lf 87421510402190) (lf 6912794631) (lf 16712114409) (lf 136351656640566))) (node (node (lf 11208417415) (lf 129204361732267) (lf 7852499029) (lf 3293509)) (node (lf 114910844559501) (lf 32439284424723) (lf 1859683) (lf 83572547584016)) (node (lf 84122774184073) (lf 35738222026781) (lf 132507057660081) (lf 11677319203)) (node (lf 18143888220177) (lf 14564270217) (lf 1933500) (lf 123158187999296))) (node (node (lf 1812062219) (lf 15906349229) (lf 14430134423) (lf 3359063)) (node (lf 82814444134824463330082835) (lf 16443154611) (lf 1612345848116297766) (lf 133050571571216)) (node (lf 32437673615371) (lf 1441187618913452080) (lf 134706483716307) (lf 15704342563)) (node (lf 1400995) (lf 15906480331) (lf 3522833) (lf 15705071722))) (node (node (lf 95118293082253) (lf 62125695688749) (lf 123709622509769) (lf 3342691)) (node (lf 1237015) (lf 35737953558581) (lf 132506789159081) (lf 133051108442136)) (node (lf 103914386186389) (lf 1663171) (lf 2040023) (lf 126455514972206)) (node (lf 56628540153895) (lf 6510223377) (lf 3326245) (lf 15369764960))))) (node (node (node (node (node (lf 155659) (lf 136354475212896) (lf 155659) (lf 155659)) (lf 127005338443943) (lf 132505178579089) (lf 3440943)) (node (lf 1171471) (lf 62125695688721) (lf 136904298930389) (lf 3539303)) (node (lf 30238650327059) (lf 66524279136297) (lf 9150666052578913616040) (lf 10469457948)) (node (lf 103364630364308) (lf 1679555) (lf 1892567) (lf 12214288438))) (node (node (node (lf 1543626759) (lf 136355548954736) (lf 1543626759) (lf 1543626759)) (lf 11879653513) (lf 16309199059) (lf 3277117)) (node (lf 96217938927759) (lf 132503030833297) (lf 1567303803253391388) (lf 3375481)) (node (lf 100615985488019) (lf 33539064487963) (lf 15906726061) (lf 10603749406)) (node (lf 87421510402190) (lf 1646665) (lf 136905641107641) (lf 15033172026))) (node (node (lf 84122371432583) (lf 4094009387) (lf 14295916693) (lf 3293515)) (node (lf 936845489248239752) (lf 1089970077883973778) (lf 827491) (lf 100065222246416)) (node (lf 828746454143238280) (lf 12953559221) (lf 132506722107568) (lf 1335354)) (node (lf 53330676293661) (lf 12175328511995280900106) (lf 3285391) (lf 131954281152576))) (node (node (lf 5033517067) (lf 1360113478899384334) (lf 53332287348809) (lf 3244381)) (node (lf 12013723795) (lf 16443220149) (lf 15504007335) (lf 100065759117336)) (node (lf 10537361555) (lf 106115490054320) (lf 66528306159701) (lf 16241680498)) (node (lf 1417379) (lf 183623811153990) (lf 3522841) (lf 16643981379)))) (node (node (node (node (lf 1335431) (lf 16241279077) (lf 1335431) (lf 1335431)) (lf 8486322024707362447522) (lf 132506252353681) (lf 3162419)) (node (lf 3154255887) (lf 62126769446929) (lf 123709622395033) (lf 3342701)) (node (lf 47832447049751) (lf 106115288719541) (lf 130307900334283) (lf 123155772080156)) (node (lf 18144022454295) (lf 1745101) (lf 2039929) (lf 117659958689846))) (node (node (lf 9597689991) (lf 15637749897) (lf 16309182611) (lf 3473729)) (node (lf 783705509597364358) (lf 132504104607889) (lf 1585320401323032608) (lf 3506553)) (node (lf 118209782210711) (lf 3959840811) (lf 8855504637150434525356) (lf 10604027934)) (node (lf 53328528793629) (lf 7047159881) (lf 942139) (lf 15704342586))) (node (node (lf 110512261111943) (lf 11879686315) (lf 1098997070630109332) (lf 3457359)) (node (lf 5570207763) (lf 7852171315) (lf 1876195) (lf 13087408144)) (node (lf 972878684850667656) (lf 12685058205) (lf 7852679251) (lf 1597603)) (node (lf 53330676293649) (lf 1053954476615417994) (lf 3449251) (lf 14362894422))) (node (node (lf 10403045515) (lf 96768768688294) (lf 66526426882073) (lf 3473761)) (node (lf 14161436819) (lf 1396146674501828646) (lf 66527500754985) (lf 13087473688)) (node (lf 711654513434574986) (lf 12953518256) (lf 16443662517) (lf 11677417518)) (node (lf 1876137) (lf 1712209) (lf 3473695) (lf 15369683030)))) (node (node (node (node (lf 1597579) (lf 128658296356966) (lf 1597579) (lf 1597579)) (lf 3825541159) (lf 1080987069898653840) (lf 3359031)) (node (lf 25840603750407) (lf 106114751783081) (lf 9150562459341049888920) (lf 3457393)) (node (lf 100615582834835) (lf 106115288703129) (lf 129758144315562) (lf 131951865233436)) (node (lf 1288047087694594062) (lf 5839069255) (lf 1693419988130267192) (lf 128655075131446))) (node (node (lf 10134610055) (lf 58827831894059) (lf 6241820755) (lf 3178821)) (node (lf 114908697059469) (lf 8855301943827363070096) (lf 1843408) (lf 3342715)) (node (lf 1253401) (lf 1548349) (lf 1657386792527724592) (lf 131951999451166)) (node (lf 35736342749201) (lf 15638077641) (lf 1999084) (lf 12885450816))) (node (node (lf 110512261243017) (lf 11879686285) (lf 1540279456911376406) (lf 3195219)) (node (lf 3422773267) (lf 7852171285) (lf 1892455) (lf 126453501706256)) (node (lf 17044376608779) (lf 35738222010417) (lf 7718199347) (lf 15033720928)) (node (lf 417827) (lf 6241787981) (lf 3383707) (lf 15435874371))) (node (node (lf 13624369291) (lf 1450033) (lf 123709622509781) (lf 3162467)) (node (lf 117108525703317) (lf 101717107957911) (lf 136904835915977) (lf 126454038577176)) (node (lf 51131384569883) (lf 680003) (lf 9150688575524852891828) (lf 117659421818926)) (node (lf 1026919682631073954) (lf 6510223433) (lf 3195173) (lf 133055269191766)))) (node (node (node (node (lf 1105927) (lf 131957099724906) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 63227757748243) (lf 3506487)) (node (lf 87420906365067) (lf 132504104607919) (lf 1654938) (lf 3277173)) (node (lf 118208171548823) (lf 136901614182553) (lf 16175177963) (lf 10940039198)) (node (lf 87421510402190) (lf 98531217821732469624815622) (lf 16712114393) (lf 12885426234))) (node (node (lf 13355901063) (lf 129204361715851) (lf 6241820693) (lf 3342661)) (node (lf 792713258540826760) (lf 63225878470707) (lf 106994141370980030466244642) (lf 85771570872336)) (node (lf 101715094462613) (lf 35738221977629) (lf 132506789224625) (lf 11678277678)) (node (lf 35736342732825) (lf 15638012041) (lf 16376496316) (lf 12885729344))) (node (node (lf 2885804043) (lf 15906218125) (lf 972895731106496662) (lf 3424599)) (node (lf 10134659219) (lf 12685090997) (lf 1612345848116068390) (lf 136349106503696)) (node (lf 10404224881745549475850) (lf 1441187618913452064) (lf 134706483585203) (lf 15704809578)) (node (lf 1466531) (lf 13758980237) (lf 3391763) (lf 16107044931))) (node (node (lf 112710479126669) (lf 35737416622121) (lf 136904298930391) (lf 3359079)) (node (lf 17044108140563) (lf 66524279136309) (lf 136904835670185) (lf 136349643374616)) (node (lf 103914386186381) (lf 1728707) (lf 2039991) (lf 128654538260526)) (node (lf 56628540203047) (lf 7583965201) (lf 3211559) (lf 126458870415456))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15436914790) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100617059360903) (lf 132506252353737) (lf 3457327)) (node (lf 17043571204107) (lf 62126769446957) (lf 123709622493337) (lf 3211625)) (node (lf 47830836371475) (lf 66524279136281) (lf 1925227) (lf 105563585773596)) (node (lf 103364630364300) (lf 1745091) (lf 1892535) (lf 105565330604086))) (node (node (node (lf 4764852231) (lf 136355683172466) (lf 4764852231) (lf 4764852231)) (lf 15637815465) (lf 14295916691) (lf 3350935)) (node (lf 96217938911371) (lf 106114751733905) (lf 1843297) (lf 3424633)) (node (lf 118208171532435) (lf 4094124083) (lf 16175177933) (lf 13087522846)) (node (lf 18144022470681) (lf 5436416071) (lf 136904835801273) (lf 827450))) (node (node (lf 92918464454791) (lf 4094042157) (lf 16443449557) (lf 3342667)) (node (lf 1204243) (lf 1482805) (lf 860261) (lf 9664151568)) (node (lf 972861642219094152) (lf 106115557073053) (lf 1085497268139327664) (lf 12885426211)) (node (lf 35736342700049) (lf 15772262603) (lf 3293443) (lf 133053792796736))) (node (node (lf 9597722763) (lf 1360112928808026126) (lf 66526963769431) (lf 3318163)) (node (lf 14161207443) (lf 16443154581) (lf 1044962122311188646) (lf 10201022488)) (node (lf 10537361547) (lf 106115490054320) (lf 13724904574675183108148) (lf 16643981347)) (node (lf 1482915) (lf 183623811153934) (lf 3244315) (lf 16644595832)))) (node (node (node (node (lf 1597575) (lf 16242221170) (lf 1597575) (lf 1597575)) (lf 8486322021408760414342) (lf 1080987069898653896) (lf 3277107)) (node (lf 25840603750411) (lf 106114751783085) (lf 136904298930329) (lf 3285391)) (node (lf 47832446984199) (lf 106115288719529) (lf 130307900137643) (lf 15369207836)) (node (lf 18144022454287) (lf 1876173) (lf 66528306077753) (lf 123157516910646))) (node (node (lf 10134560903) (lf 1400875) (lf 8929188018558074372242) (lf 3506497)) (node (lf 82209907429036952849072140) (lf 7084346957107568115856) (lf 1585320401054597152) (lf 3539321)) (node (lf 118209782145159) (lf 3959840795) (lf 1974385) (lf 15369224222)) (node (lf 18144022437905) (lf 5973286921) (lf 876603) (lf 16107044922))) (node (node (lf 92919001391241) (lf 12684992683) (lf 1761367) (lf 3490127)) (node (lf 1812127763) (lf 4094107701) (lf 1908965) (lf 117657408552976)) (node (lf 972878684850651272) (lf 12684992669) (lf 7852679219) (lf 14362001443)) (node (lf 1335331) (lf 5436448843) (lf 3482023) (lf 15033172035))) (node (node (lf 11476787339) (lf 96768768688270) (lf 66526963769429) (lf 3490145)) (node (lf 46731190542357) (lf 1396146674501828630) (lf 108807456308923179341512744) (lf 117657945423896)) (node (lf 1286173) (lf 1597507) (lf 16712114389) (lf 105564793733166)) (node (lf 1482925) (lf 6510223437) (lf 3490079) (lf 126458199326806)))) (node (node (node (node (lf 1335443) (lf 131956831289446) (lf 1335443) (lf 1335443)) (lf 2751782921) (lf 1080987069898621072) (lf 3408183)) (node (lf 2080497671) (lf 97318524493969) (lf 14161633435) (lf 3482023)) (node (lf 118207768879251) (lf 136902151184565) (lf 129207784521898) (lf 133051376877596)) (node (lf 1288047087694561294) (lf 6912811079) (lf 1693419988130136120) (lf 131953610063926))) (node (node (lf 11208351879) (lf 90068884532266470469812234) (lf 7852433491) (lf 3195205)) (node (lf 97316511015049) (lf 1466419) (lf 15101264080) (lf 3416479)) (node (lf 84628054252200188107210772) (lf 35738222026805) (lf 1657386792259289136) (lf 133051511095326)) (node (lf 53328528793617) (lf 14027399305) (lf 16376496316) (lf 13087801408))) (node (node (lf 900812294115631238) (lf 15906250925) (lf 1540278906820018198) (lf 3293523)) (node (lf 5570256915) (lf 12416622771) (lf 57731273252903) (lf 128652524994576)) (node (lf 32437673631771) (lf 35737953509409) (lf 16443662563) (lf 15435874339)) (node (lf 811043) (lf 7315628109) (lf 3326217) (lf 15436636262))) (node (node (lf 13624500363) (lf 35737416622125) (lf 136903762043093) (lf 3260771)) (node (lf 954862087250813074) (lf 828762948696850582) (lf 136905372803273) (lf 128653061865496)) (node (lf 51131384569877) (lf 811075) (lf 2040051) (lf 123156980039726)) (node (lf 1368103) (lf 5436416017) (lf 3260709) (lf 136353804124246)))) (node (node (node (node (lf 1006706695) (lf 133056611369066) (lf 1006706695) (lf 1006706695)) (lf 12416524455) (lf 12470512451469814947906) (lf 3522871)) (node (lf 96216999387275) (lf 132503030849681) (lf 14094516378) (lf 3309941)) (node (lf 100615582834823) (lf 9150449853405433594024) (lf 132507057873101) (lf 100066161770526)) (node (lf 10671571094) (lf 118210990497927) (lf 16712114361) (lf 548922))) (node (node (lf 13356032135) (lf 783720904639398026) (lf 7852433429) (lf 3162439)) (node (lf 936828446616682632) (lf 63225610002451) (lf 133606435250403) (lf 86871082516496)) (node (lf 119307280507029) (lf 35738221912093) (lf 132506990739664) (lf 12214255651)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 3162371) (lf 15369502784))) (node (node (lf 5033287691) (lf 1433647) (lf 1777753) (lf 3473751)) (node (lf 10403094675) (lf 12416622741) (lf 1612345298024710182) (lf 85772107743256)) (node (lf 87421711769747) (lf 1441187618913386528) (lf 16309313747) (lf 16107044899)) (node (lf 1859747) (lf 15906513101) (lf 3162391) (lf 16107724912))) (node (node (lf 112711552966797) (lf 62125695688745) (lf 123709622509721) (lf 3424615)) (node (lf 30238650343447) (lf 35737953558569) (lf 9150666052579048063144) (lf 86871887822876)) (node (lf 103914386137229) (lf 1859779) (lf 1990887) (lf 131953073193006)) (node (lf 88859811084653856798556166) (lf 62128917192721) (lf 3162411) (lf 128657893703776))))) (node (node (node (node (node (lf 1138823) (lf 15704342629) (lf 1138823) (lf 1138823)) (lf 127005875364007) (lf 123709085524113) (lf 3506479)) (node (lf 25840603766799) (lf 35737416572945) (lf 136903762026649) (lf 3342697)) (node (lf 47832446984211) (lf 66524816023605) (lf 7315742795) (lf 13087506460)) (node (lf 103364630315148) (lf 1679561) (lf 1761463) (lf 12214362166))) (node (node (lf 2617434119) (lf 12416524425) (lf 16309215443) (lf 3375425)) (node (lf 96217938911367) (lf 132504104607913) (lf 1585320401323098192) (lf 3449251)) (node (lf 100615985488007) (lf 4094124075) (lf 16175177901) (lf 117658348077086)) (node (lf 18144022470673) (lf 4899528713) (lf 1121530463204868280) (lf 1876026))) (node (node (lf 92919001325703) (lf 7315267629) (lf 14564368533) (lf 3359055)) (node (lf 1812111379) (lf 3825639475) (lf 893029) (lf 105562780467216)) (node (lf 972878684850667668) (lf 12953559213) (lf 1990771) (lf 12886237248)) (node (lf 53328528744465) (lf 13758980235) (lf 3326211) (lf 136352327729216))) (node (node (lf 10403029131) (lf 97318524510351) (lf 53332287348761) (lf 3375457)) (node (lf 12013756563) (lf 1499191) (lf 1908841) (lf 105563317338136)) (node (lf 10671579283) (lf 12953551032) (lf 16712114419) (lf 16644333688)) (node (lf 1417385) (lf 183623811121166) (lf 3359007) (lf 123159664394326)))) (node (node (node (node (lf 1204363) (lf 16643981413) (lf 1204363) (lf 1204363)) (lf 1384489) (lf 1008921229187940496) (lf 3309875)) (node (lf 2080497675) (lf 97318524526737) (lf 136903761928345) (lf 3375473)) (node (lf 84023517438318590189256710) (lf 106115288719513) (lf 129758144512202) (lf 126454307012636)) (node (lf 17044242358287) (lf 1026937276964864194) (lf 66527500640313) (lf 15369420854))) (node (node (lf 11208302727) (lf 32438747504683) (lf 1744981) (lf 3522881)) (node (lf 82209907429036952849072136) (lf 8855301943827497320616) (lf 15101264080) (lf 3187075)) (node (lf 7896026202252887867526) (lf 3959775259) (lf 1657386792527921232) (lf 126454441230366)) (node (lf 35736342749209) (lf 15638012103) (lf 207815348928570) (lf 16241279034))) (node (node (lf 110511187435657) (lf 15906218155) (lf 1540279456911474758) (lf 3539279)) (node (lf 3422740499) (lf 4094074901) (lf 1941733) (lf 123154966773776)) (node (lf 1269787) (lf 864795044384964764) (lf 64329148424243) (lf 14362632278)) (node (lf 319523) (lf 6241755211) (lf 3514795) (lf 15033983072))) (node (node (lf 13624270987) (lf 96768768655502) (lf 66526963769417) (lf 3514795)) (node (lf 86321931657363) (lf 1396146674501730326) (lf 108807751456828358694338600) (lf 123155503644696)) (node (lf 33537051025429) (lf 581699) (lf 16712114357) (lf 11677491246)) (node (lf 1876141) (lf 7583965261) (lf 3522847) (lf 128657222615126)))) (node (node (node (node (lf 1597587) (lf 133056342933606) (lf 1597587) (lf 1597587)) (lf 7046832169) (lf 1728595) (lf 3424567)) (node (lf 3154239495) (lf 132503030849705) (lf 1720522) (lf 3506545)) (node (lf 87421443301511) (lf 106115288604825) (lf 1941613) (lf 136349911810076)) (node (lf 1288046537603203086) (lf 6912925767) (lf 1693419987324829752) (lf 133053121708086))) (node (node (lf 13355835527) (lf 96218878664843) (lf 6241853525) (lf 3227973)) (node (lf 97316510998665) (lf 32439284441139) (lf 15101264080) (lf 3383707)) (node (lf 84628054252200188107210760) (lf 35738222026797) (lf 132507057856721) (lf 136350046027806)) (node (lf 53330676293663) (lf 15638143177) (lf 1999036) (lf 117660629778496))) (node (node (lf 1138699) (lf 12684992653) (lf 14564384979) (lf 3342675)) (node (lf 5570453523) (lf 12685058227) (lf 1612345848116297798) (lf 131951059927056)) (node (lf 32437673615379) (lf 11806208974138999439392) (lf 16443662547) (lf 15436374118)) (node (lf 1368227) (lf 14027432139) (lf 3457297) (lf 15704342595))) (node (node (lf 86321394720907) (lf 26941189365777) (lf 119311441764505) (lf 3309923)) (node (lf 954862087519248530) (lf 1515577) (lf 136905372803241) (lf 131951596797976)) (node (lf 86322065875085) (lf 1630403) (lf 2040039) (lf 15369355310)) (node (lf 30239724216359) (lf 7584096337) (lf 3309861) (lf 15033213024)))) (node (node (node (node (lf 2617319431) (lf 136355146301546) (lf 2617319431) (lf 2617319431)) (lf 15637749927) (lf 12470512450370236071954) (lf 3391803)) (node (lf 87420906365063) (lf 106114751766673) (lf 53332555767837) (lf 3342709)) (node (lf 118207768879239) (lf 9150449853405433594008) (lf 132507057873069) (lf 10603675678)) (node (lf 10671571086) (lf 963880284776317062) (lf 16712016057) (lf 1597498))) (node (node (lf 7305658333200028598407) (lf 1053936882281627786) (lf 14564368595) (lf 3162443)) (node (lf 936845489248256140) (lf 92487031319405306755432466) (lf 8634112179769926238370) (lf 10939924496)) (node (lf 101715094446217) (lf 11658617006051033448476) (lf 132506990739632) (lf 12215148598)) (node (lf 35736342732817) (lf 1663051) (lf 3187075) (lf 126456722931776))) (node (node (lf 2885902347) (lf 1360113478899417126) (lf 53332287348821) (lf 3490135)) (node (lf 14161191059) (lf 16443187381) (lf 15638257891) (lf 86871619387416)) (node (lf 87421711769739) (lf 1441187618644951072) (lf 1099011914909499570) (lf 16107462768)) (node (lf 10773348927599370633250) (lf 14027432077) (lf 3293463) (lf 16241279043))) (node (node (lf 918828891648401546) (lf 35737416622097) (lf 136903762043081) (lf 3457383)) (node (lf 47830836387863) (lf 35737953558553) (lf 8855486620552901755048) (lf 10940022812)) (node (lf 846763051944411276) (lf 696397) (lf 1990871) (lf 133052584837166)) (node (lf 100617059377319) (lf 132506252353741) (lf 3359023) (lf 131956428636256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1db2413c4c70a31 0x1b1a414c2830516 0x1b0641486c10502 0xe3a414c3f707c5) (w 0x1adc33d482b8762 0x179e35b85e6905b 0x20c60c8882f8c4e 0x19f4419c6a70c05)) (q (w 0x1fec2748802906b 0x20e635b8626906f 0xd7c317c5d10c5d 0xd7c2e7862c9077) (w 0x1a9c352483d8bda 0x164c420c629107f 0x1a9435386909087 0x16542e886ac908b))) (q (q (w 0x12041c748478bde 0x212635b85fe8903 0x212e35286a70cd1 0x213e2ca884d895a) (w 0x1642428c1b70959 0x179c333485389d2 0x1a8a42bc19510ab 0x1adc33348598d6e)) (q (w 0x217641686a290b7 0x217e39983fd0d79 0x17fa430c5cd0cfd 0x216430945ff9072) (w 0x20ae1eb882a9073 0x17ba431c6b70d1d 0x1a8434445ef8ba2 0x14661c085190c6e)))) (q (q (q (w 0x143a344c1fb04bd 0x212434748658ab2 0x21a6140835e90cf 0x21ae30286950bd5) (w 0x21b61bc837d0a1d 0x21be0db81b30d9d 0xd7c256858f0a69 0x163e31386670d1e)) (q (w 0xbaa305c6af0c15 0x218c33d48718602 0x9b403785128cf7 0x21d6435819290e7) (w 0x21de0d880fd0329 0x16d216ac2d50581 0x14f243cc24d049e 0xd240c2487b8a36))) (q (q (w 0x12cc21f882a90fb 0x21fe24d84990962 0x652440c51b0a1d 0x1e6a441c35d105e) (w 0x46c0d048858692 0x222608d819c910f 0x222e3e5874f0031 0x1e2439f80a50031)) (q (w 0xc440a1488d8ed2 0x223e337866c8623 0x1a5432548918c5a 0x2256153836a9127) (w 0x193244bc4050969 0x2266303864d8cde 0x12aa44dc5cb0c2d 0x59400c489d90aa))))) (q (q (q (q (w 0xd240c3489f82c6 0x187e35a861e9143 0x227e3cf8743113d 0x1d1e3da87470031) (w 0x228e3a987cf0031 0x1d0e3cf87430031 0xd1c2dc825506d1 0x120623b8480914b)) (q (w 0x5aa302c5cd0c09 0x125a453c013002e 0x184a454c37906f6 0x21042ca48ab8d6e) (w 0x22be4558626915b 0xbbc458c5cf0c35 0x13442d948b38bda 0x125c41588b5899e))) (q (q (w 0x1a9c32d48b78966 0x114c45cc5e90cb7 0x196635b86589177 0x226c2f448bd8d46) (w 0x15cc1ee85b2917f 0x174434c48c1871e 0x22c417848c38a6a 0x1cfc00c48c58bda)) (q (w 0x4640a1473f8f12 0x174430448c7861e 0x232e14683689193 0xc043fa48cd868e) (w 0x1e62467c7b70f16 0x23463c6878b08ca 0x17b2469c6590ccd 0xc0440145cf8b9e)))) (q (q (q (w 0x7ca2f6c78d0f72 0x170c30648d5851a 0x7ca2e1c5f5057e 0xe023a7c7eb0e9e) (w 0xd1c1b448d78c66 0x77c2e485f891b3 0x17e607284988b93 0x67246dc0a5033d)) (q (w 0xa4c46a48dd8222 0x12f625e851091ab 0x6246fc1670339 0x1adc32348e182ce) (w 0xf9c471c6670d6f 0x239e33e84da91cb 0x239a474c8930bd5 0x235446c45cb8b96))) (q (q (w 0x1d4c3fc877503e6 0x185e41986168ea7 0xd1c419c2a106d1 0x236645d819491ab) (w 0x3da473c6a70c91 0x111c17080dd02f2 0x46446384b1033a 0x1c3a475c30f06ce)) (q (w 0x1eba476c7a90672 0x136a477c7150672 0x20f40ca48f189d2 0x1cec3b88018907b) (w 0x98c435819491e7 0x14fc1d9850091eb 0x55438748f78a82 0x150a47cc7a90e5e)))))) (q (q (q (q (q (w 0x1a4a47dc3b1076e 0x11943c048fd8b9a 0x96428948ff8ee6 0x8841b44901849a) (w 0xb7c2ce831f0642 0x79c0f68320863f 0x241613f835e9207 0x116a483c8670a61)) (q (w 0x10841c749098842 0x160c2bf88169217 0x1fb42be87f2921b 0x185c132490f921a) (w 0x244e35785bc9223 0x24560ef80050be2 0x165248bc4e70b25 0x11c42ca45638ac6))) (q (q (w 0x246e22380f69233 0x24762ba85790fe5 0x2474412857f0fe9 0x1e2c2c087f2923f) (w 0x161c2bf87969243 0x17fc1ae49219242 0x16f4002492384c2 0x184c17645bd8b7e)) (q (w 0x17e40d145bf8ba6 0x228a492c1670ba7 0x20e42cb492782ce 0x764138483985de) (w 0xc0437d492983ae 0x75c105492b85fe 0x17462e886208417 0x2462310c3050b29)))) (q (q (q (w 0x7ec26e4919860a 0x77426584c0925b 0x24c62e68618925f 0x24ce03880730a29) (w 0x14fc2a083b3081d 0x24de180835e926b 0x144249cc4e90b2d 0x218c323493b8a36)) (q (w 0x17362e6862a90c7 0x1a4a49ec5610b65 0xccc2db45cd8b9a 0x146c2d946938ac2) (w 0x25061808720927f 0x250e038806d033d 0x25162bb85750981 0x251e2c085850981))) (q (q (w 0x672483c90704c1 0x11142b9494981ca 0x253645782ec9297 0xb642db494f86b6) (w 0x254e28b893c92a3 0x16ca4aac5610b6d 0x9b24abc5b905c6 0x9b24acc24d04a2)) (q (w 0xe4106495b8436 0x257613682710436 0x125a33fc9310cfd 0x155c2d949318846) (w 0x24c41c783dd092e 0x157c16b82c092bf 0x10b24b0c5810b6e 0xa9405d49638882))))) (q (q (q (q (w 0x80e10184e492cb 0x16e24b3c5390a55 0x25ae19989698a2e 0x1272433c86704c1) (w 0x194224ec37906f6 0x1652328c6330d5e 0x139c26b496d8ac2 0x18fe357863e92df)) (q (w 0x16da470c7e511c1 0x9fc36b49718ada 0x97414089738efa 0x25ce360897292eb) (w 0x1f1a4bbc6590d1d 0x1a9c33e4979860a 0x191e42c864692f7 0x140242cc1670345))) (q (q (w 0x25f629e8541044a 0xe3a4bfc445071d 0xd3a4c0c47308f2 0x185c12f498384a2) (w 0x1226244838e8c2f 0x1a3a4c2c46b0b29 0x19fc17749879156 0x8ec138467f89b6)) (q (w 0x219e43385329313 0x62304c8c30c11 0xbb2370c6eb0dc2 0xb6c1b448c39136) (w 0x244c319498b86d6 0xd9a319c381000a 0x244e16a82c105ae 0x263615b82b91229)))) (q (q (q (w 0xc820f0c1e10031 0xc861b483670442 0x67a202c405071d 0x124c258498f8136) (w 0xd9a4c8c3870716 0x12c24c9c36b04a2 0x16ca4cac4b30762 0x132c25f4997888a)) (q (w 0x7ac028838e897f 0x26661fe84ac80a3 0x126a4cdc66f0d2d 0x22bc1af499d878a) (w 0x170e2e181de915f 0x267e0c888b908a1 0x6424d0c0e702d5 0x100425949a381fe))) (q (q (w 0x15fc2c184c0934b 0x125c03983ca8983 0x22fc0ca40738932 0x22b41ad49a785da) (w 0x26a6153853e915b 0x114c469c8d30959 0x122c242838e9357 0x12262418488935b)) (q (w 0x12b2202c3ff0809 0x26be0c9885590aa 0x6424d8c08907f2 0x21342cb49b382aa) (w 0x242a426c4e908e2 0x69c36e490b86f2 0x256c13849b58d72 0x26de290850e92b7))))))) (q (q (q (q (q (q (w 0x14ca336c99b0cd9 0x5840cf499b87ee 0x26ee1fb84aa9373 0x6624dec3c90a29) (w 0x238c1f149bf8136 0x22c432f49c1895a 0x22fe45f82ec9163 0x21540c849c38322)) (q (w 0x271e1fb852e938b 0x42c45dc8bb0321 0x272e1f984ac9393 0xd9a4e6c2a506d5) (w 0x18ec1c049cf8692 0x184e42d86128c77 0x216e08081c91355 0x19ee297867b09ad))) (q (q (w 0x14ba32fc66f0cbd 0x18c430e4845908a 0x1264073855e8c3b 0x142c1e480190ad2) (w 0x27463b8873b092e 0xa9c2a1822906d5 0x27561f584b293a7 0xd9239dc73b12c1)) (q (w 0x142c39d4961854e 0x274400485691262 0xe3c1ec84968e77 0x1cee3bb87710e76) (w 0xe5c2978977089d 0x113a498c8ff07ee 0x42c0c84977872e 0x275e211838e93a3)))) (q (q (q (w 0x159431c86650d39 0x13a426b49d98702 0x277628e89d693b7 0x24c231bc6370701) (w 0x1df427487730a2e 0x1dd2498c7790f02 0xe3c21f89310962 0x105c3b887770a42)) (q (w 0x15d42bf857d0e76 0x1dc43bb873b13ba 0x24c62b385b28e77 0xe024eec3c5092d) (w 0x91c28c46398c72 0x2786425859093bf 0x2241f288e30955 0x64a4f1c3f9036a))) (q (q (w 0x192e32586950bd6 0xe024f2c08907ce 0x12b2328c41f0ca2 0x6c44d548e591ca) (w 0x42c17649e781fe 0x20a4323885293d3 0x1de44ed877c8c8f 0x165c420835a93b7)) (q (w 0x19f6473867c93d7 0x16ca473c5690b65 0x27741c749ed8e76 0x27bc22284b093df) (w 0x27be4f687710eee 0x19244f8c3971051 0x158442986a50d4e 0x15a41c746a5877e))))) (q (q (q (q (w 0x1a943be897d07ae 0x143c4f7877511fe 0x1dc43bb89ed0aaa 0x1e043b987790e76) (w 0x1a962be857f0aea 0x64a353c8bd089d 0xdf449749ed8112 0x12fe0ee84be925f)) (q (w 0x15ca161c1db0585 0xddc1cf457389a2 0x8f60ec823c873f 0x10b211fc1d9047d) (w 0x75c106442d86f6 0xdde1bb83a0841b 0x14aa160c1db0581 0xde41e543a1899e))) (q (q (w 0x14ae1bc882a8797 0x13fa27ec4cd09f9 0x133428144ff899a 0x140626685008a07) (w 0x25ca16ac1db05a9 0xdec4b1482b86a2 0x252e268894a92c7 0x251a4a2c1dd1289)) (q (w 0x774260494783ba 0x13b626284ec8983 0xe6a2b2c4c90ac9 0xdc41e1439b86de) (w 0x7460e882348787 0xafa11ac4c509dd 0xdcc20f42bf83a6 0x10761b9841c883f)))) (q (q (q (w 0x12ea0fec1cf03f9 0x133c4b344bb83aa 0x259e052898889df 0x2382494c92912b9) (w 0x76c48948e18ece 0x216e233885a83b7 0x12460c8b51181 0x171c00245c58b8a)) (q (w 0x162e080048b8f 0x77a06cc5db01b1 0x17cc0ef45c18be2 0x17c62fa81de8bb7) (w 0xe020efc5f703bd 0x1acc2d743818c6a 0x36635a80d88b5f 0x17822ebc6950bad))) (q (q (w 0x18c42ec45e18cde 0x178e31885e28bb3 0x18f22f9c6af0ce5 0x1abc2ee45f58d5e) (w 0x17de35785fc8bbb 0x176a2fec6b10ca5 0x1ac41c045db8d62 0x1635080048703)) (q (w 0x19d2318c6a10c6d 0x1a342f846358d1a 0x177e33285de8be3 0x195231bc6650c85) (w 0x19942e2463d8cca 0x18e633286388b8b 0x18422eac6250ba9 0x18942e346118c4a)))))) (q (q (q (q (q (w 0x75e0eb80188b8f 0x620f2c1e50031 0x73400c41dd83ba 0x7660ec8018839b) (w 0x620f1c1e30031 0x1d5c00c46258e36 0x194e3b180188c87 0x6232ac75f0031)) (q (w 0x1d9c00c46658dfe 0x19ce3ad80188cdf 0x7ca00cc6bf0031 0x440f9400b8016) (w 0x5600a81f28023 0x12ea0f9c74b03e5 0x12fa25dc4c306ea 0xdf44a244c386fa))) (q (q (w 0x1a361be89468ceb 0x772260c37d0981 0x1d240e641dd86fa 0x7ce3e881f2839b) (w 0x1892277c3dd09dd 0x1f5432146258e4a 0x194e3f086528c87 0x199232ac7dd0ca9)) (q (w 0x1f9433746658e0e 0x19ce3ec86728cdf 0x26c200cc6cb0031 0x275c3524695836a) (w 0x18e2350c7770ee2 0x214a357c46908c2 0xf1428746a78d4e 0x1cec350855d0d63)))) (q (q (q (w 0xbcc16a46a58d4a 0xd4e1a9859285e7 0x1ddc1c7842300e5 0xd6a352c6a50ee2) (w 0x173429946b38672 0x171430746b586ba 0x165445e84508c1f 0x1bfe292897c8d7f)) (q (w 0x1ddc3b883d712bd 0xfa2352c6a50966 0x9641d0471b8c96 0x1940c043a18b6e) (w 0xda239dc15f033e 0xc244f54749868a 0x1d5e47e85328e97 0xb8407a475b87f6))) (q (q (w 0x6740c0818501b6 0x1d8e2e386788ebf 0x1d9e1af88410b2d 0x150429e827309ce) (w 0x5400588f28ee3 0x17bc0ca47d18022 0x192e32583e491e7 0x64a489c08907f6)) (q (w 0x22b24a2c5e70106 0x251e2dc85610666 0x53c4aec4170931 0x25ce07f899e92bf) (w 0xd6a35fc1010d7d 0x218c1f1482f905e 0x145c28749898a5e 0x275e22085b69363))))) (q (q (q (q (w 0x11424f7c2bb1385 0x145c29749f38202 0x27de01a81d693eb 0x165235fc3050d7d) (w 0x1a8c4fcc35b0d26 0x198432c862f13f7 0x13b634284ec93fb 0x27c0d045db8bb6)) (q (w 0xbb42a685928d0b 0x11424ffc89b107e 0x153c2ca4a0193fa 0x16ac3b5454f85da) (w 0x1a963528a038efe 0xdac502c2730a69 0xac22c6c2f70b1a 0x281e1b5836704a2))) (q (q (w 0x1a3c351858d0b2d 0x16ca2c6c6a30b22 0x53c24c43a18742 0x282e0a7849a9413) (w 0x15b42d94a0d877e 0x105c1df8496941f 0xd7c2e685349423 0x284e17185b88b9b)) (q (w 0xd9a50ac2e30ae5 0x4f40c04a17861e 0x28542dc413d833a 0x1ddc3e84a158b66) (w 0x941cd477784a2 0x286612885b88fa3 0xd6a50dc9971429 0xe042764a1d8392)))) (q (q (q (w 0x15041d9853e8703 0xf943e883e289db 0xf4c1e783e28fa3 0x17401185c6943f) (w 0x107a510c3e707c6 0x288e227845301a2 0x34420f8a210cad 0x128a068c44f08a6)) (q (w 0x1ac2251c6310cc6 0xaac1b546638a3a 0xf8c02e83c28d63 0xf544ef4a2587ce) (w 0x277e274852f0a6a 0x12a2343c5c90d0d 0x8f2513c35b1122 0x28ae2dc8a29849a))) (q (q (w 0x126a516c0570b79 0x28843224a2f8792 0x15f45014a31944a 0x28ac2aa85109467) (w 0x125c1e4851b127e 0x28d628b85b29457 0x13a432389531311 0xefc515877d07ee)) (q (w 0x1dda323c779092e 0x16e4276856b09f2 0x1df428d893f10f6 0x16323bbc3eb07ee) (w 0x191c3bd4a2b89d2 0x1de41cb876b0b5a 0x1dcc47f8a031466 0x10d442946478f02)))))))) (q (q (q (q (q (q (q (w 0x196441f80d1089e 0x129c33386690d6e 0x21ea51bc39707ee 0x1ddc1f1496f92de) (w 0x126c4ce83bf0d42 0x219449f46a1872e 0x18dc51247778a36 0x28dc25d8a1f0cee)) (q (w 0x1ddc3be89db07ee 0x1dbc3bd86a1092a 0x218444985470e72 0xe5c20b844f0cba) (w 0x16b43b546a18ef2 0x26c429746a18d42 0x280c35087808e73 0x1dcc51988ff0c8e))) (q (q (w 0x191c2bf8a028c8f 0x1a8644e81908c8f 0x1dae1d883b710f5 0x10b23bcc84306b5) (w 0x27743bdc49b01d2 0x12ca3bec38b078a 0x11cc2584781880a 0x1a9247fc781113b)) (q (w 0x1dac44b46a5932a 0x191c3528774912f 0x1a9628684968c8f 0x52c0a680db01ed) (w 0x1a4e349835a93b7 0x28ce512863f11ad 0x143c28883c91451 0x21ea514c51b0b72)))) (q (q (q (w 0xaac2a04a3789ea 0x106c08284549473 0x11fc23a838e8837 0x123c243838e88eb) (w 0x105c50489d088ff 0x123e28e853c890f 0x126228ec77b092d 0xd242dc477b82c6)) (q (w 0x26de1e289b69413 0x23c04a85c70c89 0xe5c20d83e7144a 0x26c61df89b08837) (w 0x28ee291834d0b71 0x123a51ec40510f5 0x2244256448f880a 0x290612c85b6947f))) (q (q (w 0x280a521c0fd0321 0x27d2323c6470aea 0x17cc2e04a0391fa 0x93c11e4a458976) (w 0x292629185b4948f 0xe3a4f9c46713e5 0x19b42994a0f941e 0xe3c2908a149497)) (q (w 0x293e32c844e949b 0x1722425c84b0951 0x1362528c2850512 0x652275c4eb03f2) (w 0xfac43d4a538216 0x295e073849894ab 0x146c3b58997071d 0x20ee41d867094b3))))) (q (q (q (q (w 0x296e1c3838b0921 0x12b24d4c4f11351 0x12b252ec52f0cda 0x109424c4a5f88ca) (w 0x1dee215877a94c3 0x28524f0c9e10959 0x16f2531c38b0a4a 0xb442c94085810a)) (q (w 0x19b6336853485a3 0x66a532c3fd1332 0x13a429a4a6782ba 0x29ae091819c94d3) (w 0x16da536c34102fd 0x15ac2da4a6f8ad6 0x29ce16f836694e3 0x266253ac2df0b69))) (q (q (w 0x12b2525c3fd1496 0x4640d0466d8cda 0x29e647e899a94ef 0x1fa53dc4bb09ad) (w 0x2d450343db87b6 0x2d60a581a10446 0x1e6253ec15d0e7d 0xa641374a7f8612)) (q (w 0x29f60af8a7c9503 0x289e2388309144d 0x2a0e0ab81590b8d 0x2a1613a827b0b81) (w 0x1e3c00a80110e7d 0x2a261fc86c2950f 0x9ba543c00b150d 0xa741364a8b8142)))) (q (q (q (w 0x2a3e16b85b6951b 0x3a624d80e9092d 0x9ba46cc0ff11b1 0x10fc24c4a91853a) (w 0x12fc2af85889527 0x2a564ca8492897f 0x2a1a54bc8e307c9 0xc5c1b54a878f1e)) (q (w 0xd9a54dc2a51533 0x2a7e1a08a9d8626 0xd9a550c29f0e91 0x13a43b34aa38682) (w 0x217426d47678502 0x2a96274885d8b2e 0x2a9e12882550b71 0x2a22554c83f10a5))) (q (q (w 0x1fa544c7690146 0x95e0c0818304ae 0x2aae1898317150d 0x2ab62ab84410ae5) (w 0x1a76165869d0ac9 0xfbc1f183d10a5d 0x20b434786810c9a 0x2abe0e086fc87df)) (q (w 0x23da558c5170a65 0x98a559c1e70522 0xf5c20746098c12 0x2ade09488a2956b) (w 0x245255cc12511bd 0x75c1384abb8486 0x4a40d04abd83b2 0xce40df835c957f)))))) (q (q (q (q (q (w 0x249e0b489269583 0x291e28a8a470a1d 0x1b82561c1250339 0x1b12562c6ed024a) (w 0xaec1754ac78506 0x17fe2ff825e9593 0x2b2e31388ab05d5 0x4ba566c1610935)) (q (w 0x1fea097c007001e 0x108c24c4acf83f6 0x275c24c4ad1871e 0x2b4e04181a293af) (w 0x1c7c4f2c3fb13c9 0xa044834ad58d8a 0x22c04c86bc920f 0x2b661cb83e695af))) (q (q (w 0x297256dc3fb0a69 0x2b3c3c64a5d87ee 0x2b761fd86ce959f 0xfdc54bca970959) (w 0x2b86085899e95bf 0x1b1a571c10b08a1 0x2b963dc8721036a 0x1eb439981550e25)) (q (w 0x2ba61fb83e495cf 0x172c3244aeb8c9e 0x2bb61cb89f10b97 0x135a577c0990e41) (w 0xa643e245518aa2 0x2c3294af18db2 0x2a579c80d0022 0x1d0a57ac293051a)))) (q (q (q (w 0x2bde3d380110016 0x45c57cc0a70341 0x2bf60b388dc95f7 0x2c0ec81d704d5) (w 0x27da57fc1f30022 0x27de136826b00d6 0x2bfa57bc01515ed 0xe5c3974aff802a)) (q (w 0x2c00886249603 0x2c0e39680150e5a 0x1d1a582c3fb0d79 0x1ef40058011002a) (w 0x2940538746960f 0x8dc05381d89613 0x8de148826b04de 0x1eda425c84b0b29))) (q (q (w 0x9aa585c7bf072e 0x12b2586c221043a 0x29042d948e391c6 0x2c3e1cb8a4e9483) (w 0x1442588c5271565 0x12b2589c2390a46 0x6f43814b1587ee 0x2c661c5840e962f)) (q (w 0x2c6e0e383fb1099 0x2b0a58ec51b0a7d 0xf7c0c34ac382ba 0x29400c4b1f8966) (w 0x1262590c0a70146 0xfe42564b238852 0x2c9e1cb89aa964b 0x2ec06083df0101))))) (q (q (q (q (w 0x52c48d81429653 0x16da48dc117008e 0x88c0a14b2b85be 0x12fe2be84be965b) (w 0xc7e2db831f06cd 0xdaa597c9490931 0x71c5254b318632 0x8045454a4b88e2)) (q (w 0x80405082689667 0xd6259bc295166b 0x101c1c74b399596 0xe41374b3b8802) (w 0xa445814b3d8066 0x59424d4b3f852e 0x7c0204b418792 0xe2458c401f875a))) (q (q (w 0x104c1c384148083 0x9bc036823e875b 0x88410e81e7161a 0x105627485308827) (w 0xaa45814b0d8502 0x13c0a24b198546 0x146c509893e9687 0x2d162d587349427)) (q (w 0x2d125a3c405095d 0x16d25a4c71f0aea 0x14dc2d94b4b8a36 0x1026204838e8a6f) (w 0x140a5a6c34b0b6d 0xede2d28229076e 0x1afa281c89904c5 0x11ac37245a588d6)))) (q (q (q (w 0x11ac37146bf8f62 0x28c20848998f32 0x1b84235866e969f 0x119423586ee96a3) (w 0x1bec233880296a7 0x11c43764b5596a6 0xc341b54b578fce 0x136a5adc29316b3)) (q (w 0x2d7e4168b5d872e 0x2d861c4838b0821 0x5a40eb4b63895e 0x2d5c3fa41d782ce) (w 0x119c4004b5596aa 0x1b41354b658df2 0x2d9e1f584ae80db 0x2da61a283411605))) (q (q (w 0x9ba439c23b10e5 0xf8403f406d80da 0x60c0c385b900ce 0x1fe2be873480cf) (w 0xf86112821f04dd 0x1ca2521c1a51485 0x21be43786bd0396 0x144a5b5c3f70f29)) (q (w 0x2640cb4b6d845a 0xa7c1528a8696df 0x2dce4c084b496e3 0x64a5bac0990329) (w 0x5840c24b778132 0x44408b873e96f3 0x19d6265867496f7 0x1302346c4cb0d19))))))) (q (q (q (q (q (q (w 0x95427744c18996 0x1a603483da89df 0x2b921edc30f1555 0x2d4c5ab486f90de) (w 0x7e10a801e9557 0x1a72572c11916f5 0x45c342469d8a9a 0x2c460f78b1096a7)) (q (w 0x279a5abc8a900e5 0x7a448d49e788ce 0x2cbe0b38b2e9237 0x246a559c1ef1565) (w 0x724513491b8012 0xfe404583e6944f 0x1e9c57b4b7b872e 0x1c004816a95ef))) (q (q (w 0x29d653a836696fb 0x1d45bfc24f047d 0x1b45bf4b818a1a 0x7d41374b7f84d6) (w 0x2e1633c84ba9707 0x2e1e26684cf0a7d 0x1a8a5c4c15d14d5 0x1c125afc59716be)) (q (w 0xfdc1f34b8b837a 0x280c3544b8d872e 0x2e3e0af819e9407 0x6725c8c3431605) (w 0x1d411e4b938232 0x16d203ac5110a1e 0x1a1c11a436186c2 0x16d605181a0846b)))) (q (q (q (w 0x1a1e40b84e91049 0x19ba5cac0151579 0x20440058011002a 0x2e6629385b8972f) (w 0x772422c8450b25 0x132c0058011002a 0x2e6e1fd86d88997 0x130a311c5f10c45)) (q (w 0x13fa261c55f0afa 0x2e762d384af0766 0x164a44cc8990f15 0x5442e34b9f89d2) (w 0x2841384ba182a6 0x2e964478b149747 0x1362582cb050a69 0xe5c26e4ba789d2))) (q (q (w 0x3461cb80d09753 0xc1423581011071 0x11340948ac49073 0x4400a86e0958b) (w 0x2eae378800b0de2 0x54008800b0ce5 0x2c0ec48099012 0x20d41314bad802a)) (q (w 0x2bdc2d68808906b 0x24ec2d48808975f 0x440058af303b2 0x15bc26581f3002a) (w 0x25842db84d10ace 0x2bda268c3650542 0x15d457988098b56 0x258626883470686))))) (q (q (q (q (w 0x25845d8c8b50029 0x13462688343068e 0x25862d685a90f5d 0x258440e85ab0f55) (w 0x15d41538b1d12c3 0x134626884f789ee 0x2eba5d9c403071d 0xc6418a851b0a4e)) (q (w 0xd8429f4bb589a2 0x13442cf859d176a 0x16ac2d487aa86c3 0x1ea42d5881689a3) (w 0x1e0c2d587968b3f 0x42c07e86ec976b 0x19fe0fd867e976f 0x4400a800b1145))) (q (q (w 0x7040de86b89773 0xd411f826c9777 0x3fc3d04bbd800e 0x1e2a5dfc6e50e3e) (w 0x2f065db86e301fe 0x2f0e0d681b10d9d 0x2ee25e2c0110031 0x2c32147f98ff2)) (q (w 0x20164028011002a 0x2bca5dcc34306cd 0x7ec47a4af3802a 0x7ec40c4bc7810e) (w 0x42c3c14bc98f32 0x2f2e2bf85810f42 0x2f364dd809910ad 0xd62423c8471485)))) (q (q (q (w 0x152426c45ff8bfe 0x26439445498b26 0x189c2f38b76979f 0x2f46019819c96ef) (w 0xd6a5e9c28106b9 0xbc25eac2ff035e 0x2f660668bd78572 0x1a7a47ac09911e9)) (q (w 0x1b043e146118c22 0xa641b4469f92ea 0x2f76222849297b7 0xda2546c0a31519) (w 0x146c51c4bdf853e 0x1e2c5e089ee9473 0x2f86100826e93df 0x28725f1c3f70fe1))) (q (q (w 0x21041ac4a1d8612 0x57c4454be58b2e 0x277c2554be795f6 0x272e23789ca97d3) (w 0x17225f5c8cf06b5 0x18aa2e4c30305f6 0x57446e4a7994f2 0x2fb6051819e91bb)) (q (w 0x9b228cc3d50a31 0x57c4c74bef8476 0x2fce053888a97e3 0x26945fac9ad0961) (w 0x2fe63f386cd17ef 0x1f2c3f581b70366 0x2b6a5fdc1af0dda 0x23743844bfd8516)))))) (q (q (q (q (q (w 0x222c0e281bf0dda 0x28c05380a50d9a 0x1c6038888a97ff 0x1c2533c11114cd) (w 0x1c6070826d167a 0x6fc3768be70e11 0x6840cf80e1038a 0xc5c3a74be797fe)) (q (w 0x2a7c1b4836b068a 0xa4c146874e97ff 0x9a25ffcbff153e 0x2ffc376426983ea) (w 0x2ffe0d581b10e12 0x233a18ac3151545 0x25345ea4aa38aea 0x1e2c3768bc105fe))) (q (q (w 0x300608485bc929b 0x300e1a5834d0e9d 0x30163db8aa306b5 0x128a603c4f11639) (w 0x14cc21b846f07aa 0xff43fa84ab1332 0x1fc42ba88fd111e 0xd7414b862b0c5a)) (q (w 0x1fa43e483331806 0x1d3a604c27302da 0x302e148829714de 0x18ac47e89690a65) (w 0x245e2b0891692d3 0x16cc29f87f5119e 0x16b43f74c0d9262 0x16e4608c51b181f)))) (q (q (q (w 0x3056274890e9827 0x28d42994c178b26 0x23f460b856107f6 0x3014314862b107e) (w 0x15d436687f5119e 0x300c14b82950fe2 0x28d613985470666 0xa54315875b0d99)) (q (w 0x954467874f06be 0x16e42b3856b0a2e 0x1fc43db82730b6e 0x28d651a875b9816) (w 0x100c0a58b3d0151 0x1b4202838f0922 0x87c1f0822b0ad2 0x13b42d989310452))) (q (q (w 0x1f2c3f585410a7e 0x87e60187a11822 0xd6c314883f182d 0x24c42b087f5119e) (w 0x8ae3db85470b66 0x23f41fb8c150a5d 0x1fd4467835b0c56 0x2fd2602c7b70a8e)) (q (w 0x302e2d687ef0a42 0x145c2ba8c050fce 0x1e843e587eb0456 0x28d410f87f10666) (w 0x5340778130843f 0x23ec0298bbd0296 0xe3c3a78b7f0826 0x15a42b585250a36))))) (q (q (q (q (w 0x1f2c5cc85b70b72 0x148c607422b8fd6 0x23ee2a3890e8a4b 0x164c35488fd138d) (w 0x1f9c28b88fb09d2 0x15842b387f50d53 0x30462db87f10b72 0x12dc27483eb1089)) (q (w 0x1fac29089ad11f6 0x304460785170f96 0x16e42b085670fea 0x233c2db87a10fe2) (w 0x87c11585b70ace 0x24fc607421f946a 0x16c420285408457 0x15d460244b78ad2))) (q (q (w 0x1c2419c85b30a2e 0x21163f887b70f42 0x12f41fb8be90fd9 0x18b43f788fd111e) (w 0x16b4237846d0c56 0xd3c456835b049a 0x15ac2d887f5119e 0x1fa43e485610ace)) (q (w 0x1edc3d087090672 0x1aa225ec8450fce 0x15842b387f5119e 0x304c3f885b70b72) (w 0x1fbc509834e8d53 0x64c04185ad12b2 0x2a8c1ad86270bce 0x1e8438481550672)))) (q (q (q (w 0x12f43f848458f6e 0x302a25ec7e7108a 0x16cc422c7cb0fd6 0x179c0c948fb8f42) (w 0x25644a28626946b 0x15ac467834f06b6 0x5543db83390ace 0x12f447d87a10e12)) (q (w 0x16e210fc727043e 0x1e8410f86a9108a 0xa5460486cc843f 0x1fd225ec7e71806) (w 0x16dc2b085671232 0x254c29844bd897a 0x642354c4e90b26 0x189c4a685e7065a))) (q (q (w 0xbfc3938bc106b6 0x230a47dc78b0dda 0x230e0c885e9064a 0x1e2c17f88fb0652) (w 0x87c37687271782 0x26b210fc7a10f6e 0x304c3f848fb87ba 0x25362d587f2928b)) (q (w 0x87c4a64aa38f42 0x15d44a6421f8f42 0x1c9c5fd821e97d3 0x1bc445421f8f6e) (w 0x2b3457e89b915f6 0x12f43f34bfb843e 0x13a429c87f0897b 0x1fd42498be511ce))))))))) (q (q (q (q (q (q (q (q (w 0x15f422e87ed0aea 0x12f425889950966 0xd6c314883f04e6 0x1fc225ec6ed05fe) (w 0x155c2cb893f09d2 0x1264487891f16aa 0x16b43f781610aea 0x24fc3f845398fe6)) (q (w 0x15a421f84e90986 0x1fb43fa84930b2e 0x26542be857508ba 0x18a441f85390962) (w 0x2fec37682ff06b6 0x1e8415a82bb0fe6 0xaee10f87b70f16 0x1edc3c58bfb0979))) (q (q (w 0x9ba25ec7a1129a 0x1fbc4b3877b17e6 0x1e8417581f50b5a 0x22ac25e894d0f16) (w 0x1bb417f835b0c4e 0x1e2c3d082bb17f6 0x26e215dc21f0f6e 0x12f65f386cd0146)) (q (w 0xaee3db821f0576 0x2f8a261ca950961 0x213c2d687ef0a36 0x1fd426187e716aa) (w 0x16e42b085670ad2 0x24fa261c7a10b6e 0x1c40cf45398ac2 0x130c4a640718342)))) (q (q (q (w 0x1e2c5fd86ed05fe 0x1e843db82bb0666 0xaee10f87b7097a 0x7a4171822b0565) (w 0x1e8415d8251069e 0x1fd420a87f1053a 0x16cc2ba87ed0a2e 0x8ae31588fd0afa)) (q (w 0x1e84384833906ba 0xd3c17182730f6e 0x16ac3f982510576 0xa5c3f842b38f42) (w 0x1fcc159875a897b 0x1f9a159c7a10b56 0x70c5fc44c397ee 0x1f2c3f582b317ce))) (q (q (w 0xaec384821f0f6e 0xbfc11583568567 0xacc37681bb0f16 0x9cc3d087090672) (w 0xaec1a782e30f6e 0x8ae3d0894d04a2 0x1fd43a784150979 0x159c2b5851704aa)) (q (w 0x15f42db85b90fda 0x23f4115894d04e6 0x1e2c17f83570c56 0xce415986ed0376) (w 0x9cc3d082bb0e12 0x7a4106422b8f6e 0x9645bf8bbd069e 0x8ac15d8c0d0a36))))) (q (q (q (q (w 0xd5e2ba87f48567 0x1ab42ba862f17d5 0xaec38483390566 0xace2be87b70f42) (w 0x247c366828b0d51 0x1fb42a380710146 0x18ac41f88fd0afa 0x15d4467835b0c52)) (q (w 0xce410f82b30fe2 0x1edc3d082bb0e12 0x8ae3d0894d0456 0x20fc2c984e91289) (w 0x1fd4467835b0c52 0x16dc3f685610ace 0xaec38483390afa 0x253411587b70f42))) (q (q (w 0x159c2db422b8f42 0x1b3426186ec8567 0x8ac5f381bb0386 0x87c3db87cb0fd6) (w 0x247210fc2bb0e12 0x15ac4a6422b8b56 0xa4c3a783430b6e 0xaee10f87a1051a)) (q (w 0x8a61148b1d0825 0x12f610f834906d1 0x1d3c261c22906d5 0x21436646a9868e) (w 0x127c2378a9b11ae 0x40c5e081090942 0x6440c984ab095a 0x1a6434b85ef111e)))) (q (q (q (w 0x1e2c3a687e90f92 0x244c36640858fce 0x125c5aa83bf1536 0x16cc2b08aad13c2) (w 0x13a4042852f0a2e 0x1d3c2d5890f07ee 0x2ffc0aa898b068e 0x1aa43f887f50fce)) (q (w 0xaec25e87091316 0x1d3a042c7a1043e 0x2d5442341098a4a 0x158408483170dda) (w 0x1fd43c585b70b72 0x12f438481551316 0x87c1b282f70f42 0x1aa2042c2bb010a))) (q (q (w 0x243a084c21f1316 0x1bb458d84bd8b56 0xbdc18b80a30d9a 0x1f9c3fa836b00e2) (w 0x1c63f883470e9e 0x1c2292c3f71099 0x1c9c4c587a10212 0xda410f82bb010a)) (q (w 0x8fa038c2bb043e 0x9ac03684b7127e 0x16cc1f589f480db 0x21622e8561095e) (w 0x1fc427485970b26 0x1fb417781f500da 0x15f441f889b11fa 0x290c3f985e90bd6)))))) (q (q (q (q (q (w 0x5543e587eb13de 0x1c240d28bc10f42 0x2a6437683050692 0xaec1a183470e9e) (w 0x1e2c3fa821f00e2 0x87c15d83690e4e 0x26445a7826e80db 0x1d3c54c821d0452)) (q (w 0xda44ca84b3068e 0x1c4036898b06d6 0x1e8411582bb043e 0x1c61a3874e80db) (w 0x99426e82330975 0x177408780230052 0xadc15c8a850be6 0x7ec17582ef1592))) (q (q (w 0x12ec10b84d88213 0x171c2de86790b82 0x97c132808d0126 0x40c600421f83f6) (w 0x8ce25d84d88457 0x222c18281170dd9 0x3e4070816905de 0x98a11fc1a1033e)) (q (w 0x2e1427542bb8106 0x12de15c898d0b8e 0x97a15dc2730575 0xae4195821f04ea) (w 0x22ac4168871056e 0x16b42d586271092 0x87e0fd81b706b6 0x4243f885391231)))) (q (q (q (w 0x20b441f825f0502 0x189c31488491156 0x87c2d687ef03f6 0x1fa43a687e70f92) (w 0x13b44ce8ad08213 0x1fc4384851b02c2 0xd6c13982810386 0x13ae3e587eb06b2)) (q (w 0x424455832b10e1 0x1fbc3f984eb0c4e 0x87c39385ad0b56 0x1fa43e487f5119e) (w 0x7ec3db87e70e9a 0x2c743f841098f16 0x1dcc5f48108843f 0x1e82084c7a100da))) (q (q (w 0x21c2084c109097a 0x12f60fd8b0d130e 0x243a275c61710e1 0x145c28d87f1097a) (w 0x16ac19287ef0b72 0x1dcc3c587f50b5a 0x1e84084833300da 0x159c3f944bd8f6e)) (q (w 0xccc25e85ab0b6e 0x1d3a084c7a10212 0x12f61a183471532 0x9cc27384e9043d) (w 0x8c014826309b6 0x63c0d18726843f 0x159e041814f01f2 0x1fc2038c34300e1))))) (q (q (q (q (w 0x239c5d945318a62 0x1b3428d854109da 0x1fac13c82770fe2 0x1c9a13bc2730f96) (w 0x20c0468279847e 0x1fc428d88f68bbb 0x17744c6820f04fa 0x97c011827304ee)) (q (w 0x1fac3f487c904ca 0x7ec26987f50e9a 0x1fc41538b1c841f 0x1d8a13ec4e709d2) (w 0x136426d84bb0052 0x1d3c28d8a708be7 0x13a413e87f100e2 0x18d434d856484fb))) (q (q (w 0x164c2cb84bb08da 0xa8458e461789b2 0x139c274827d0fe2 0x20fc4bd861684fb) (w 0x7ec10782ee8c6b 0x21843518616841f 0x180c10786191156 0x1fcc3f787f50c6a)) (q (w 0x9e2107c2b703f6 0x177413b898d0126 0x1f24132825f0106 0x1fd4181874d0fd2) (w 0x1c448d888a84f3 0x1c9c4e7836715fa 0x171402b85dd032e 0x136c25d86770732)))) (q (q (q (w 0x181c4bd85cf09b2 0x1d343e482790c06 0xbdc19682b903f6 0x83c18286ed05d2) (w 0x1fbc3f9827d0656 0x1f9c08485ad0b56 0x1fd43d0806d0ee6 0x9dc52242798f16)) (q (w 0x1814430825f09b2 0x83c18182790c32 0x1d343f482b70656 0x1dcc3c581fb0fce) (w 0x16ac3f9827d00da 0x1fd43d085ad0fde 0x12f41b4420f8212 0x145213cc25f04e6))) (q (q (w 0x1c9c2af819d092a 0x17cc06281030582 0x1fbc3a687c901f2 0x7ec26c84b90fe6) (w 0xade03687730f16 0xadc1cc80d90b89 0x9e41168231065e 0xb4c33b863d083a)) (q (w 0x15845aa846d058a 0x164c2cb86170976 0x218435184d909b6 0x186430a88ab0c0a) (w 0x1f9c3a687c905d6 0x1b43b9878b03f6 0x1fbc2d587f304fa 0x4243fa87a10b5a))))))) (q (q (q (q (q (q (w 0x159c19840d9841e 0x1a0c30e85d105e2 0x172433c84bb09b2 0x1fa4132825f04ee) (w 0x7ec3f987ef0e9a 0x5642ef810e84ef 0xa425d85f30cee 0xbc426c84db17b2)) (q (w 0x187c44d897b0662 0x1f2413b86010c06 0xa618281fb0e9a 0x1c9c11f82bb06d5) (w 0x232430e82f10456 0x19e425d84d90d06 0x8c411785c90b82 0xbdc17d83030052))) (q (q (w 0x7ec13e820f01b2 0x1e2c3a687e90f92 0x1fd4084806d0ee6 0x16ac3f985ad0fde) (w 0x1e842d5890f0f42 0x97a014c7a117d2 0x8ca06cc245045e 0x43e2a3850504fa)) (q (w 0x1c9a0acc5690b6d 0x40e07c81030342 0x21243478c130a61 0xccc122824901b2) (w 0x1a8c168861681b3 0xbac30c88ab10c2 0x40c01185c4841f 0x99417880830bba)))) (q (q (q (w 0x43c34188c90c3a 0xc0c2e481df0cf2 0x9f406c820f05f6 0x1d343f487c903f6) (w 0x243c3f987ef0f16 0x4243f3806d0ee6 0x16b40148327064a 0x1fcc1ab87a10b56)) (q (w 0x1502014c7a10b56 0x1b3420580d98a36 0x9cc140827f0fe2 0x12dc10f82ee8207) (w 0x8bc42488ab105a 0xd642ff86270462 0x1fa43e487ef0206 0x12ca084c1fb0e9a))) (q (q (w 0x2f04393410f8816 0x3644738404841f 0x29c43a7421f8a36 0x87c15082a700e2) (w 0x1c63e587eb0a36 0x286a10fc22b0b81 0x8be25984b111f6 0x424118c57d0fd9)) (q (w 0x4262d685ab0fe6 0x1dcc3c581fb0461 0x1e842d587f300da 0x40c0848b388463) (w 0x13aa084c5ad0fde 0x8c40848325064e 0x40c3c587f5119e 0x1e842d687ef0f6e))))) (q (q (q (q (w 0x247403687730052 0x165a036c7a10b56 0x1b403887f1182a 0x16b43f785ab0fe6) (w 0x22da081c0290f42 0x239c2d9852b10ca 0x1fac42284b10966 0x1fcc2d687ef0f96)) (q (w 0x280c47341098b56 0x124c1f5827d0206 0x265425987ed08ba 0x1fd4182857d0962) (w 0x1fcc03887f10f16 0x1bb42d687ef0b56 0x1e84014806d0212 0x1e842d587f30aea))) (q (q (w 0x1b620184088053 0x2482038c2970451 0xa417387a10b56 0x4263318a0e8207) (w 0xe3a114cc0f0f41 0xd4c20a423189f2 0x1224258423389d2 0x926180835a847f)) (q (w 0xafa13bc3010e01 0x9fc49b42798c1e 0xade42b84ac84fb 0x56a15dc9bb1045) (w 0x9920adc0050bca 0xb4e0ca82d190d6 0xba61b7837308a9 0x9e21a9c26f0c8d)))) (q (q (q (w 0xd7a0e9c1d301a6 0x274213cc2fd050e 0xcfa1abc10b117e 0xe5c496433f8c46) (w 0x100e14a8be08733 0x1026047809502b5 0xe4c23183f31355 0x107623284a88727)) (q (w 0x12de1fc83f70dad 0x253a25ec61305d9 0x1b8a275c2ff0202 0x1b9a27cc92b14fe) (w 0x1b7a298c92b12f2 0x159e2268bc10202 0x9ba2e2c0ff16e9 0x2eb20ffc29503fe))) (q (q (w 0xd722eec1f30022 0x2bca2efc28114f2 0x22c36c45e5901a 0xfe451f827c8be7) (w 0x1b6c18086c28bff 0x180e3ab85ea8c03 0x144a303c2811335 0xfdc3e1460f8792)) (q (w 0x185604586c68c27 0xb341218213067d 0x128424f863a8487 0x185e2d487ee867f) (w 0x136a30cc32704c1 0x140c56c461f906a 0x146c410450383f6 0x18d61a68b988c47)))))) (q (q (q (q (q (w 0x248c313832f1469 0x181430c466386ba 0xca40c946198bd6 0x198a30cc0990c32) (w 0x164230cc6190132 0x612264c4c9098a 0x13405d459180f2 0x2c00a8bc48cc7)) (q (w 0x16461a685908d37 0x60a354c0830175 0x19ca366c0f10696 0xbc2376c7430b5a) (w 0x72c35d47099222 0x44c312474d8386 0x1adc32c80d08227 0x1d6e0fd8b5c8eaf))) (q (q (w 0x1d8e18084650b2d 0x66608b809f0331 0x9dc38b47738caa 0x1e2e079814c84ef) (w 0x4400580150cc9 0xd341a58af6802b 0x1fa60af89be8f97 0xdf40098379148d)) (q (w 0x20d60d587048fd7 0x1772422c5ab0f35 0x6ac38148478496 0x219656c872e90af) (w 0x64a30bc6170fe5 0x2e7c3d8486b82aa 0x1d6a445c7a90f5a 0xd0c26548cf89d2)))) (q (q (q (w 0xd0c5d748fb868e 0x16b440f4911868e 0x16b438f491d8f62 0x6d435d492d8e62) (w 0x219439349378356 0x199c2f786b70326 0x16b436a48658ce2 0x1e4a4bcc6c5128b)) (q (w 0x2a724c3c7830b5a 0x16b43d1498d8686 0x1af24dfc7fd1337 0x1c7a4f7c937155e) (w 0x2b1c3d649f58132 0x26ce0d589b29407 0x219e116851710cd 0x78251ac1a70e15))) (q (q (w 0x1b9a51fc3790792 0x1b7a522c1b70362 0x2eaa523c1b70392 0x6d40d886b9053e) (w 0x6c40d586dc94f3 0x1b7c0de86fc94ff 0x146c4d44a7f94fe 0x17141fb88549353)) (q (w 0x2a562d686e4950b 0x26ba54ec5ad0f59 0x1b9404c83f702aa 0x2082557c6dd0dee) (w 0x2a14563c7ad0b56 0x2052557caaf1593 0x21942564af3872e 0x1c7a432c09907ee))))) (q (q (q (q (w 0x11c43d84b0d968a 0x2ce62748a649637 0x2d763cd85ad0f81 0x1aea5bfc6d10d35) (w 0x2e165dd86dd038e 0x1b925d5c34717bd 0x16ac37c4b1b9636 0x1b7a5d9c6e5175b)) (q (w 0x1ae25ddc1b5038e 0x2eee5dd86bd0362 0xd8a5dec30b15ed 0xd042f24bc5853e) (w 0x6c4542882097b3 0x2a7440d4a8588ce 0x1d628d807497bf 0x2f8e2c288d5125e))) (q (q (w 0x16ac4e788a51779 0x25845f18a85155e 0x119c0d8813304ba 0x16b44094a858b02) (w 0x1d45644aaf8f52 0x119c0d8825d12c2 0x2a140f385810d1a 0x2b261a28bc4950b)) (q (w 0x2b7a5dec3f90db1 0x15ec3fa4bc58132 0xfdc15b47f58b0e 0x12625f2c099056f) (w 0x11c43fa4be78882 0x235403a896097d3 0x9742c08beb8d1a 0x29261a38a4897e7)))) (q (q (q (w 0xb0e161834312a1 0x25461a385230b71 0x20925fcc8090bc9 0x26c452e4bfb8b56) (w 0x1fc430b84e9178a 0x24bc2c387f50fda 0x2a140d88be90b0a 0x1cca30bc58117e6)) (q (w 0x16045a247f587ee 0x185e30b8a858e3e 0x24dc3688a9f0d35 0x954158469b836a) (w 0xff4141853484ab 0x16045d642b189d2 0x2eb630b8b458dca 0x185c1a48a171689))) (q (q (w 0x285e2d687108c2f 0x525a2c46511c5 0x264c3868343054a 0x6ac49b836706d6) (w 0x205c04c8b8c926f 0x27d45c649939042 0x264c2d587ad0f52 0x2e365fd87b09327)) (q (w 0x21925f4c5810af6 0x1c543f9815508ca 0x264a432c5ab1042 0x1e841fb846511c6) (w 0x2f8c2c388650f5a 0x16145f4861704ba 0x24dc2c089610b02 0x2a145d6830f0c2e)))))))) (q (q (q (q (q (q (q (w 0x185e43a8260861f 0x16e200ac70d0029 0x119c3d0425584aa 0x250c11e48658dca) (w 0x238e0b4819e90eb 0x49c34249378136 0x264e03580aa9287 0x20ca5d6c16714d5)) (q (w 0x97434f4833868a 0x2b1608d8ac48d3f 0x2caa2b3c2e70acd 0xe342474be985b6) (w 0x29e653c8a44891f 0x8d247bcb8711ed 0x10fc5b14235898a 0x14662638518970f))) (q (q (w 0xf92247c383091d 0x1bc24d4bf387f2 0x49c09181d897f7 0x19940de86e08247) (w 0x93e12785dc97ff 0x2ce22eec5730b6d 0x1ec43628c018506 0x205a601c7ad0f52)) (q (w 0x1b6441088250562 0x12b433585ab11fa 0x2f8c2c28c03096e 0x46405a42b184ba) (w 0x2d61b5845d16aa 0x67417a80dd0585 0x88c5c288c70232 0xdac4e782a50436)))) (q (q (q (w 0x2fe415282b08587 0x2d41b5896112a2 0xd0c12e84a5061e 0xb0c5fc40b586ce) (w 0xc3c1b38343016a 0x2fe205ac96112a2 0x254405a830d0616 0x15ec12e8beb12c2)) (q (w 0xac61528b58816b 0x2d2161c30b1771 0x1e8a05ac5870b02 0x146c2dc430b8b56) (w 0x231e4318ad8861f 0x16b43fe4b598a6a 0x300e2d5871e97c7 0x15ca463c8c715b5))) (q (q (w 0x2d8e2db894b16c6 0x1b64602c5ab0d89 0x302e2d586e49813 0x2b6254aca950de9) (w 0x10442594c0d9126 0x1afc3d04c0f9322 0x304e0d686ba9823 0x1c4a4dac9b50dbd)) (q (w 0x303a60ac733034a 0x14ac28e4c17932a 0xd041b14c198966 0x26d40d28c129837) (w 0x12c424287809827 0x307e1858800983b 0x264c0ce4c21816a 0x305c61049938342))))) (q (q (q (q (w 0x230425942b18562 0x2304453849c9183 0x12c4475848b090a 0xd241b582230562) (w 0x2fe416183671842 0xac61618367068e 0x307c258894b0b6d 0x2fe205ac2c3016a)) (q (w 0xac418680b5068e 0x15ec12e8beb0586 0xac61fd8ad8816b 0x1f22186c3fb118d) (w 0x11ac37a42e985d2 0x160405a48a78fde 0xbd608e82f4816b 0x1e863d084650f45))) (q (q (w 0x1ca2460c4651551 0x231e4f786cf146a 0x232a05ac0b50c8d 0x305437b48cb868a) (w 0x252e0d2870a91d7 0x1c5251ac427092d 0x2792554c6f9034a 0x161c05a4beb82aa)) (q (w 0x1bf40dc86bc816b 0x1fe24dacc13136a 0x1d3e3a78b9708ca 0x1eb2609c5ab0f51) (w 0x16ac3d84c158b56 0x11944a687a0982f 0x26aa4a6cc1f171a 0x1e8c610c39707ee)))) (q (q (q (w 0x16b461087fc9847 0x1e843d84c219846 0x24742d688a68f43 0xa4c1b548a79822) (w 0x23345ad8bf89847 0x2d62c082c3016a 0x12cc1b484ef0b71 0xa941b142c38692)) (q (w 0x30960eb819e96b7 0x1d9a04ec09d17dd 0x1d1c32a86e10612 0x291c3904bef8c86) (w 0x71c3634c27948a 0x2c240e58b209853 0x30b60e486e09857 0x30be3cd81c90dc9))) (q (q (w 0x6825d2cba50c59 0x652618c1191856 0xfdc04c858f0bce 0x30ce36f858f8502) (w 0x30d607c87670612 0x163e61a858f0e5d 0x44a2ddc5170b75 0x2c2c4d541138232)) (q (w 0x4ac08180f907ee 0xc245178a94986b 0x28bc5574c378ece 0x4ac5aa8c35186e) (w 0x4ae32384a5016a 0x1c842388aef056d 0x30ca15bc0f90dce 0xadc2c780f908e2)))))) (q (q (q (q (q (w 0x3e432380b50256 0x11942528c208257 0x40c24d83c9155e 0x48607c812b0242) (w 0x19b2095cbfb0345 0xade274828107ee 0x163e2d68a2f0f81 0x1e6a336c5ab0f89)) (q (w 0x161c081458f8b1e 0x191c15b8aef88ca 0x30ce1df8bc49843 0x30843978aef0936) (w 0x2d4090812b0b1e 0x263c35c41218c8e 0x30a4373412b9726 0x126c1e4892c931f))) (q (q (w 0x72c0db81c90256 0x48605a81210b1e 0x1e6c2d585810f89 0x12622c7c0b50257) (w 0x16ac40b8c298856 0x48461087a90c86 0x44c0ce4c218b1e 0x2c32089c6e10c4a)) (q (w 0x29ac37e8a6b0ef6 0x70c0db81c90226 0x44e090858f1842 0x1c1408c81bd0dcd) (w 0x486035815f0342 0x4aa2c7c8350e41 0x20d605a8647056e 0x1cbc4768b7706b9)))) (q (q (q (w 0x5a4140814f106a 0x2d4323812b02ca 0x1cba41acaef0226 0x190c0b380e91866) (w 0x20d45778647056e 0xade05a81130256 0x20d60af81190db9 0x682577c1650df9)) (q (w 0x20d6577806b106a 0x2bbe0b081670cc9 0x2bbc31281630df9 0x70c0db81c9106a) (w 0x2d4089812b056e 0xade58786668227 0x1eb42d585811041 0xcfa089c113106b))) (q (q (w 0x205a577c9bb14a2 0x2c3e3d485ab0b02 0x25824dec23b1379 0x16043294b778b02) (w 0x2702610c7430b56 0xfdc1cb8a5d1362 0x11945bb8581125e 0x161c58784e90206)) (q (w 0x70c0db86fc9363 0x1cba2c7c58f161f 0x1b72619c7bf036e 0x4840af81c30392) (w 0x1892090c00f1862 0x308261ac747036e 0x30b2535ca6b11b6 0x4840b387471862))))) (q (q (q (q (w 0x6dc542412194d6 0x2d44d881210256 0x2e32089c8350226 0xe3a089c1130b02) (w 0x147c55941218dfe 0x24ec12680748257 0xb6616c8a8e8a3f 0x126449f8a131559)) (q (w 0x1bfe2c0811312c2 0x284c2dc8163069d 0x143c559837903b2 0x146c49d8a291266) (w 0x44c05a892f12c2 0x1ae237fc5810dfe 0x19924d8c1cb0392 0x19b43cd4a6b8386))) (q (q (w 0x1c140e086c68cdb 0x14842d9474d8e9a 0x2a3e1e3849a950b 0x29821e3c3c7092d) (w 0x133c29e4a6182ce 0x5a454744cd899a 0xf1e1e38b568a7b 0x2a3e5ab83c9092d)) (q (w 0x11ec4c083dd1435 0x308628b86b49567 0x83a616c28b0b99 0x6fc35c420f8ace) (w 0x1a1609486848acf 0x2772618c15d0ebd 0x22d45268981084e 0x71435d4c3788e6)))) (q (q (q (w 0x159c36e4c398376 0x1b5c0e286f68acf 0x30f631786b29877 0x202517c169145d) (w 0x94e05e80c104a6 0x3d261fc3dd1261 0xb7407b4c4181be 0x159a621c1450296)) (q (w 0x6ec38145679872 0x14c43c24c398dca 0x6cc0d486ba988b 0x1bbc5e187288d77) (w 0x1a6c3fc4bbb9776 0x1ff40db87c09787 0x1ff614e86c68f83 0x1c1437381a50e41))) (q (q (w 0x31260d786dc988f 0x312e5ea80fd1061 0x26c437781c50d9d 0xc0c0fc82ee9363) (w 0x38e07182f283f3 0x3122179c24d10e9 0xa4c5984c498352 0x313e0458018989b)) (q (w 0x12d2611c3171845 0x6a43944407880e 0x12d62c787b90e16 0x13b22c7c8b30321) (w 0x263c3dc4c518a36 0x6ec37e498f9362 0x311e6238c490dbe 0x2b6a2e6c3fb0b99))))))) (q (q (q (q (q (q (w 0x7ec3614c498d32 0x8245454c538da6 0xa8c1548af69517 0x315e11380ba98ab) (w 0x1b825f0c29717c1 0xc6c0a64c5997e2 0x20540fd879498b7 0x317e09d817e98bb)) (q (w 0x1732459c8b316e9 0xa2c41e4c618516 0x22c304483d8112 0x1f0c363869f07f6) (w 0x1bf40df86bc98c7 0x1c4c0e187fe8dfb 0x200c0db873698cb 0x1e340db871c98cf))) (q (q (w 0x3f418288b298d3 0x20be184882e98d7 0x9a235dc6bb0df9 0x65417782730106) (w 0x18bc2f7861d06be 0x20cc18a85e484d3 0x83c38e44f789ee 0x7ec384420f9782)) (q (w 0x22e645c84548dfb 0xef601b802b0779 0x65201ac0350419 0x16d43234bc18112) (w 0x224145888298db 0x4a4092865298df 0x2cc25c7cb8f0342 0x2641f34b3184e6)))) (q (q (q (w 0x31ce4748ae898e3 0x18ca63acbbd0959 0x2aea21dc43b018e 0x33402f80270426) (w 0x6540c9826304c2 0x84e16685ef1192 0x334013805f0b8d 0x2dd40c9826304c2)) (q (w 0x9e04c85e71092 0xd7202fc2190469 0x336317835f0426 0x3ec09a80c70321) (w 0x6740ae8652818f 0x194a07dc7e916a6 0x1b62109c09f0136 0x70c38a81cb01f6))) (q (q (w 0x6dc39a81c90df2 0x25841e48acc81f7 0x45c5f886528433 0x1c5436c80fb0222) (w 0x70c0e587350df2 0x194a07dc1b70392 0x179211ac1170222 0xd141a0817b12ca)) (q (w 0x1b6410989b8859b 0x86411a86f9038e 0x5fc05883688c67 0x36c070819f0692) (w 0x1be40e386d90c66 0x3ec3e28219046a 0x1b6449b823481b7 0x1c540de81c10df2))))) (q (q (q (q (w 0xa942f240db81b6 0x4ec07880bb1592 0xc4c2f241398272 0x259609c81868c67) (w 0xa9455dca9f0bc9 0x18ca63bc71500f2 0x31dc1b18c79862e 0xb4166896500f2)) (q (w 0x3840b286530066 0x1c5436c86f90f8a 0x31de63c836a92cb 0xd040c14c7b80f2) (w 0x31ec15285e501e2 0x198a63dc71500f2 0xd141a085e5054a 0x1c5463d813902fe))) (q (q (w 0x17940788a6c8273 0x2c663b80b1054a 0x1e41a28c5f1591 0x1c544b281390162) (w 0x6d40d586f90db2 0x1f1406d87350362 0x27342f2407981f6 0x2c65508c7901e2)) (q (w 0x50c0bf804d17b1 0x2c65508c790162 0x5f406dcb5b0bc9 0x179209ccc7901e2) (w 0x50c02680b71836 0x2a8463c80b10272 0x6d40d586d90e2a 0x3ec3e2819d0e6a)))) (q (q (q (w 0x13455d40b180f2 0x36a05bcc790286 0x31e405b817901e2 0x6ac36c87151542) (w 0x1e407d87c5036a 0x59c10940b78162 0x58438a81c10db2 0x2c405b87350342)) (q (w 0x84c0d040b180f2 0x1b6438a819d02ba 0x6c40e381bd0e6a 0x1e603c80b10df2) (w 0xda425980b9030d 0x12c42598b3b088e 0x20343f080791002 0xb3411385e48163))) (q (q (w 0x60a058c0b10682 0x12cc59d84470692 0x200440687e10962 0x2d448180b100f2) (w 0x20044d284b10912 0x2c640687e100f2 0x1e405bc4b31001 0x2cc22388a08173)) (q (w 0x12c405880b91676 0x1e4400880d0fc2 0x31342f240b1939e 0x303a06dc8cb062a) (w 0x30c432940f18762 0x11cc05280a707be 0x36c0788b8f1302 0x6b439a80791002)))))) (q (q (q (q (q (w 0x14b437c80b10db2 0x36e40687e10172 0x11cc1ef81610ebd 0x1cd403c88011302) (w 0x1f8405c86f9035a 0x3c605886d9101a 0x14b403c8c0f1001 0x3c405880b90762)) (q (w 0x21d4289881c81e3 0x1ebc58f83450b5a 0xf7c3af815d01ea 0x122424183d707ba) (w 0x1cd403c8801062a 0x1f8405c86f9035a 0x2c436c80db101a 0x58412b40b981e2))) (q (q (w 0x1e044c884470e76 0x13dc3f0880d11fe 0x1e440080b91042 0x2c436c81ad0e6a) (w 0x1e440084b10df2 0x2041098c568163 0xa9449b8a6106d6 0x11142db834317f2)) (q (w 0x203459d84010962 0x2eac03c88010fc2 0x1be438a81b90db2 0x12cc0588aa90e6a) (w 0x8ba058c0791002 0x1e440087e1101a 0x123425840b98162 0x1e440080b10172)))) (q (q (q (w 0x8d446f86528163 0x1f844068bf68173 0x4f206dc0791002 0x1c540d9873507be) (w 0x26b406d86d9037e 0x200425887e1101a 0x12cc05887c500f2 0x1c540b080791002)) (q (w 0x1b640d98735037e 0x36e05887c501b6 0x2cec21f81610931 0x1b6438a84b10966) (w 0x6bc0e281bb0e6a 0x2c43e280db0df2 0x1f8440680791002 0x268c41787c48163))) (q (q (w 0x20943f983330692 0x120c23985b70df2 0x248206dc445090a 0x2c44d180f181fa) (w 0x27c4104881681eb 0x120402187f3007e 0x17bc35b80f50df2 0x19c433380f90722)) (q (w 0x191c25689c51382 0x2b7c5e283f70106 0x244c36c80db1002 0x194c39a893f1042) (w 0xefc0a7816112c2 0x203424b849902c6 0xe2c22e80b10fc2 0x10b206dc43f088a))))) (q (q (q (q (w 0x3d60c180df08ae 0x20044128ba51439 0x12044c084750df2 0x3ee22e87e1101a) (w 0x12cc4008ad315bd 0x1f1407d842d01ca 0x208407a83330692 0xf14295849914b2)) (q (w 0x25845668161077e 0x117405887e1101a 0x121c57140f581b6 0x196440b85850f2e) (w 0x19c433383970bde 0x20841fb84ad1382 0x20344b083c514b2 0xefc22e80b10fc2))) (q (q (w 0x20043f980f50e6a 0x189c349898481f7 0xc242f485e7107e 0x14ac25980fa8273) (w 0x286a07dc0db101a 0x20344c0847b07b2 0x115c24c413d8fc2 0x5f60588191029e)) (q (w 0x179c41f862713f1 0x189c4fd417f8bd2 0x5fc078817c8413 0x1cd422e80b10612) (w 0x1be4412844d01ea 0x203450d83d90902 0x10ea0bec0fb0fc2 0x4d409b801d00b2)))) (q (q (q (w 0x17bc2f188770322 0x213c42586ad07a6 0x158418280fd0b2a 0xd2405a85b70f2e) (w 0xe8c37c817d0f8a 0x286c1ec838f0902 0x202c3f0880d104a 0x117405887610fbe)) (q (w 0x200407a873501b6 0x258207ac0fb027a 0x203407a8475078a 0x21a207ac0fb0fc2) (w 0x90c1ae40fb974a 0x1814313826306be 0x64c30b85eb0bce 0x2f9209ec2810132))) (q (q (w 0x115c28e417d81fa 0x36e06d80f5092e 0x36e06d8b4112c1 0x200207ac5850f2d) (w 0x15c42d9417f895e 0x9c414a850d0bca 0x26436c877f04de 0x1c6c01b803d0112)) (q (w 0x5840b187350ca6 0x125c05883911476 0x25845478499029e 0x1f84406838f0842) (w 0xf40d08b7c807b 0xdc01d8497077e 0xfdc0bf403b86ee 0x282c30b403d87d6)))))))))) (q (q (q (q (q (w 0x141c40e8513045a 0x5fe28b83bf0162 0x64c284832f0b5d 0x23242f7802704c2) (w 0x5fc29986990d1e 0xf9405887610fbe 0x5fe1fb88e4804f 0xd7430383330b75)) (q (w 0x19c4335862f11fa 0x1e41fb8281095a 0x159430882be80f3 0x111422e8078846b) (w 0x23f44ea853280f3 0xccc18483590c56 0x16dc41286f90a2e 0x200424184851436))) (q (q (w 0x1e6222828100f2 0x24fc21f838b16ad 0x1e622280791042 0xf92121c1ad0dcd) (w 0x15f43df42cd90c6 0x123c2788120862b 0x4861c3838b07fe 0x1db2118c2311479)) (q (w 0xb6c2db43418ffa 0x10065a4873687b3 0x53c1f188e913a1 0x10ee24b8499077e) (w 0x11d6008800b1729 0x12fa241c2710c8d 0x3112243c55f0d1a 0x2cec259448f89f2)))) (q (q (q (w 0x13c60d785c4897f 0x1f621ecc56f07b1 0x23a44f644f790da 0x53c32544f987ca) (w 0x141e24b8499077e 0x224c22a8a1107d1 0x42c2f485eb0cb6 0x146c084450994a6)) (q (w 0x15961df83e88213 0x16dc16d85370b4d 0xe3a29bc56f095e 0x109422545bb94c2) (w 0x312a0f2c2e103ca 0x89427e45c5835e 0x11ac07f845089fb 0x18460d789a28c0b))) (q (q (w 0x138629d84e104d5 0xc46023811d0621 0x14ee2d182df0639 0x3040bb80330289) (w 0x602019c0430186 0x3bc0c046178166 0xde01b839e8303 0xd6136803504d5)) (q (w 0x101a1cfc3fd0955 0x19d428844078916 0x158428b82328cc7 0x85e10b85da8467) (w 0x2d5a2eac5d5067d 0x1b42a245db8aae 0x13e604484f88a8b 0x1a4e3cc89390f21))))) (q (q (q (w 0x113c21a854b1445 0x884423471b8cae 0x83239dc36906ce 0x1cfa3b6c27112b6) (w 0x1e423fec92511c6 0x20763cb83970afa 0x12c422e85ab08a6 0xce41ae86270cb2)) (q (w 0x1e140dd87010f06 0x1b8c094802901f2 0x1ff459e8273022e 0xd0c18f482f8e02) (w 0x45c59e882f15ea 0x1ff60d087fd0f1e 0x29c05281670e7d 0x1e3c43f47fd8ffa))) (q (q (w 0x1ff63fe882f8f12 0x20ba436c5ab0f05 0x1ff63fe882f82c2 0x259a450c51b1429) (w 0x2bec446873f184a 0x223612e878915fa 0x2afa46fca7d0339 0x6f437148e3814e)) (q (w 0x20c4dc888d0e02 0x1e344c389ab15b2 0x2344229865d1126 0xe5c3fe857f0aea) (w 0x24843cb857d0f22 0x88d90da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,810742502202245148),(12,657604719695413264),(15,1188999232510689289),(19,6774924005057227229143384566521870),(20,14362787926),(25,534852967607865303783185719431),(26,8486322025807343861928),(27,117661167575183),(29,4908912641489286873163253062787186),(30,1089989864730796113),(32,123159598211216),(40,7822338328240803946633),(47,297137347494716231541116469282),(51,846771298482946192),(52,111611974123661),(54,8892357580805304238225),(56,132503567720617),(57,128656954982594),(58,1085496717980582060),(60,8929201529900201680943),(63,127004197142558),(66,13577817012495402729561),(78,1058442681200550027),(88,16241279009),(90,1581239),(91,133054866538592),(92,8928940288138076536946),(99,708186330525489717430808944659),(102,71946493676246668789299004826024402958),(104,56831271426894235268499945912483201058),(108,132506923434160),(109,133055470870642),(113,12416606359),(116,1654931),(120,513457638600810519),(122,133056410042422),(125,34155733468816078933450784),(129,1753174),(132,75264524660125466055213250),(135,16175079569),(137,9150666050926625734753),(144,614091105937177056825088426153),(145,7158160953350030549130),(149,9150670557278186627245),(151,963870386017198219),(156,10588976081697312604185),(158,18777373842372038137439600221802954778),(172,16309199036),(173,163425615864559321056148537350),(190,279803768576496277677746151449),(191,4169401058205423108110),(192,707149814161367180),(204,716157013416091783),(230,80273610948643),(232,10994736881380184383498),(233,282270278373146871828672757766),(235,873790147602374790),(236,873792345753075846),(237,106115087360146),(238,124804368777350),(239,14905419600110310195234),(240,873791246241448070),(241,873793445264703622),(242,604180029024711541770182279302),(249,107214464712872),(252,11437526317883373985814),(254,10847144907794660253702),(255,824254950418817166),(257,8560329705973257461929),(260,15200662100674456518688),(261,1035927981531660455),(262,1035927981128999046),(263,963870386419859479),(265,8928940284290255675506),(267,2271889873848535090615370587144226),(268,133051578556555),(271,16616688722534411402086030355577626634),(276,15705227350),(277,117570471175457090184601610),(279,9150675057029187911833),(280,596758131740184376055030104233),(281,7627097208897392872371151748735037),(282,35365286459710967164330002),(283,72844938756707060769087634),(286,95669055742090),(287,1121521666641985730),(289,7084234306634415071249),(292,11806461178467179749408),(295,1067478468093370536),(297,62871669594184056575180936),(298,8855283929428987805840),(299,7526978731887322857610),(308,8782716688776668839248514517295126),(315,9150404801458388541468),(316,11806208971389213605905),(318,96718529974000387191210001),(344,12322934004626560786446),(345,16712097980),(347,1589827299216908370),(349,106394622792077815088644128),(351,11289920815357093109778),(352,100067639189650),(353,128657961525405),(358,202865264640014),(360,1292558934397468686),(361,14206428078128464511811598),(362,101717040849042),(364,1482931),(372,188030850195478),(377,103915527168159),(378,6789226075724599992455),(389,15033327712),(390,34155991790799199368519694),(391,16175161532),(392,824251650810216583),(394,133603548512320),(399,106115490037912),(400,9150454358654328406168),(415,123314123386407213708361757),(416,8892195431967533416464),(425,96768164479022),(427,26296202859679909463449626),(432,16712081601),(443,126457260597382),(448,2271889873848535144671761798807592),(457,436896997509955606),(460,13208332681419566800943),(461,12027736550504451858438),(463,12987016787981905428497),(464,134156526633164),(470,131956429430928),(475,131957033476281),(478,8560262142083443318919),(481,1486246156249423882),(483,15705194635),(485,128656552321162),(492,16711622837),(493,869296444452053046),(496,128104850071694),(503,1616854395612930118),(512,10604183582),(513,788222853254332551),(514,8892357587952331268290),(515,123708548259985),(516,163425615864572832405390508047),(521,128655277023401),(522,13577348635934797389872),(525,465561775549407417096910745158920901509151),(526,12987052816778924843040),(527,1522279351851835410),(534,1089988771796639890),(541,63471815623563313921916959),(570,68915929865478614002499726),(575,9187505488733100589209),(576,8412692696941886718105),(577,93469629595694),(579,614092012926716688527108096178),(580,9187505493132019597506),(583,1116998272919207993),(590,1597594),(593,30226576963107594317611036),(602,1008911880251736097),(603,131951059804241),(605,194621209395299),(606,1589801458478759958),(607,1026944424327266449),(608,1859799),(609,1085473624880963753),(612,206716307021912),(613,124806650757288),(614,16175112400),(616,1917043),(624,72846377854976078946623658),(629,26296534923593984359268377),(630,132506990485680),(631,130307833077937),(632,10551929459066727030809),(635,15839289450),(636,2951812335760220307473),(638,1117024664621465777),(639,1080992019110232232),(640,1117020816129196200),(641,31133049948863736691679246),(643,945799904360652814),(644,3210048751038095417358),(652,32947139713123221101887532),(654,133055269994698),(655,1085496717980704942),(658,36574175471427282584993817),(661,1026940026280878283),(664,1116998270905163831),(667,1121528813467664565),(668,16175161461),(669,9039881982802352586920),(670,13758619787),(674,596758434119226743100211069073),(676,931039112868091513011654033446),(679,7626953570371634206016490371997718),(680,13208386727914704101446),(689,13872496542212319518776),(690,183632065511438),(691,702645114417717281),(697,1117027414004367540),(710,124526480408516941180502096),(711,16926990787607296603275286),(712,95118293155985),(719,16242229350),(722,4464634531228745654297),(727,224308023345210),(730,96217938968721),(733,8412634141899722317971),(734,14351864145614343323654),(735,1860017436120989718),(736,14315123789751604543522),(737,2312442300355490579888528234397714),(738,2398346975798534291481),(739,15089733908562725388294),(740,123617129618052973334986786),(741,1508763056686546982),(742,34155991619645371098333201),(743,3514655),(744,3547451),(745,87421510377614),(746,80095025335184220712615965),(747,3481873),(748,3547409),(749,134706483773644),(750,1117025762723463348),(751,34156139337718097458356256),(752,3514649),(753,3547417),(754,1089970077414260850),(755,3383583),(758,9150593972441799458873),(759,3547423),(760,14794739135668052885538),(761,1089950282311655439),(762,3187015),(763,3186987),(764,10336002195),(766,3219795),(767,299610809205107402471458996241),(768,9150404794861318774800),(769,1292595222710714416),(770,12618117929806504124441),(771,13577312604388260847663),(772,34155991687194967395319822),(773,3186995),(775,129758144053387),(776,10551929459065653248025),(777,1080969470195408960),(778,864770297587687439),(779,7711446172624418381967),(780,2398342468351690014751),(782,3547447),(783,31435871654537908059422734),(784,13872496542762075086873),(785,1090001417723068528),(786,711649014735487006),(791,3547457),(792,14647165200672710262850),(793,73147133363158017295720562),(794,16174653597),(795,3318091),(796,14942313105852063088706),(797,15052993570294320398402),(798,3318099),(799,3187019),(801,1035908187906162790),(803,1425454),(805,2951812335760220307470),(806,3514703),(808,282280555201983913344918634514),(809,1089951383434608754),(810,1080944184179867760),(812,3383639),(813,3449175),(815,3514711),(817,136905037275306),(818,702641815480746012),(822,16241918016),(823,1116972981198831736),(825,1053922586415644778),(826,2040035),(829,34156139369264188121284678),(830,2941263),(831,31435871654542306642878486),(834,118208171483271),(835,9150675058121249792105),(836,11142297321521979711530),(838,1859767),(841,931005871429744064899861381174),(842,436897544447148049),(845,477896845173195353846318374943),(846,222109201236019),(847,1080969473349263407),(848,29319845686869884500394006),(850,130307900194987),(851,299616552525258930575983132742),(852,792713258406576143),(855,122408203798455938494070850),(856,132504104665233),(857,11806208973589243494429),(858,34156139261156903793066016),(859,3383631),(861,711654512695713825),(863,1116976276444995642),(864,864786795631353905),(870,99516339667097),(880,684627416971264024),(886,128652659474566),(894,31131869222130632009891854),(895,1117019163707097185),(900,16624574905800796888285198),(909,15054083459546891345990),(924,111229846392185101606518864),(925,1026926830530494635),(927,819735405792378934),(929,80273610948666),(931,864771402066083904),(932,106114684657821),(933,36573843362462369484898329),(934,864776900026572833),(935,74961665921321318558793817),(937,8265010638717283205166),(939,8376917447770183825685918350065698),(941,13208337187767973240879),(943,7822135645915600584844),(945,113643491624268673533354039),(947,299615645461891771489036132384),(949,132506923507913),(950,8486322025257252274310),(952,596758433233301074223644999712),(953,594259279340598519180884525168),(955,1094507216374489290),(956,36574286156377732552261664),(957,16308740243),(958,133056679297229),(960,1085492869623087298),(965,7969952807728763314312),(976,1117015867252219962),(992,8634085138372831223839),(997,103915124400186),(1000,100957333674372041076719688),(1012,716158662482206859),(1013,15772180654),(1018,1080950778497736734),(1020,1008905284121591904),(1022,1013409983461842998),(1026,1035926881885814886),(1028,98967590600819),(1038,819717810183266358),(1043,1639370194860736556),(1044,1504264404458881094),(1045,1080959577744744497),(1046,3383655),(1047,1013409982388084790),(1048,1445673074652561430),(1049,132504104575133),(1050,16107626608),(1051,9150621011627119288416),(1052,4464580488031405129753),(1053,1589806406348177440),(1054,34154552733062029826506769),(1055,3449209),(1056,3088705),(1057,1445722008624889912),(1058,12885844032),(1059,1026919682966642856),(1060,3383599),(1061,36574286124867380446691360),(1062,299615645461932312132019552281),(1063,36574286124865180886564896),(1064,12986944725439260139551),(1065,13872496542763753201752),(1066,1292586425275514912),(1067,702614872076328991),(1068,87421241942158),(1069,29319661219450040407744537),(1070,36573843430029008950460454),(1071,8855148803293056737310),(1072,3481959),(1073,3023183),(1074,963853889651286074),(1075,71635164107590728847581198),(1076,11806425149669892284448),(1077,10551803340134145040398),(1078,12214755382),(1079,1008911880251637793),(1080,11437526296992653131814),(1081,1062978716488294539),(1082,95669055742111),(1083,10551974489564368805902),(1084,16375980203),(1085,132506923630800),(1086,106113409433740),(1087,125359426650266),(1088,132506923581642),(1089,19647258394216945615552526),(1090,103914385440826),(1091,118208171548814),(1092,118208171557017),(1093,113648177709826064551198776),(1094,6715403060181610184726),(1095,3514721),(1096,2892097),(1097,3481935),(1098,132504104665257),(1099,132506923573449),(1100,9150548930945954291766),(1101,3449143),(1102,15101255893),(1103,86322065752122),(1104,1117025764670005460),(1105,1008886590141939808),(1106,1581229),(1107,1117021364810874969),(1108,195),(1109,3383607),(1110,36574286084320138514333728),(1111,1400655221998616608),(1112,2810167),(1113,16926990828142991851642902),(1114,229),(1115,1013429227398774978),(1116,1292580927314640918),(1117,26599578080260235488083990),(1118,3088727),(1119,1292563883072307222),(1120,127243907148985244444270679),(1121,151046518514938761147261861910),(1122,1292563332980850710),(1123,1008893188419747873),(1124,3547439),(1125,106114617548957),(1126,12953444525),(1127,108203325476538537428312111),(1128,9150593984536427307062),(1129,1544788004408262688),(1130,16174817453),(1131,14315123807345938333762),(1132,26599578080260235488075790),(1133,96217939001483),(1134,87421711753363),(1135,6715331001492758904886),(1136,9150301218122102784120),(1137,118209245339783),(1139,16309387477),(1141,8855148809893817745441),(1142,1035913683047817277),(1143,1089956879381569597),(1144,13208413754460270542886),(1145,1950076232918024206),(1146,1771099121151472033814),(1147,9150670557827942449320),(1148,1035914786183626779),(1149,124807523311784),(1150,3481969),(1151,1085492869623111874),(1152,129206173802669),(1154,11806208971939372072977),(1155,34156139369243293977493518),(1156,972895731307823254),(1157,8412683687543608795336),(1158,14429339750),(1159,7651246166),(1160,128655814009000),(1161,4169297444625050714129),(1162,2028404384168011861222355525255174),(1163,1693488165703065656),(1164,13872496542762679066649),(1165,6789163014883785252999),(1166,16644915320),(1167,8053997654),(1168,7651115062),(1169,19647258394225192691040270),(1170,10671513742),(1171,1008893738108371040),(1172,8486322025257252348046),(1173,1116976274834137143),(1174,15704768542),(1175,16242229475),(1176,16712098028),(1177,129207784136843),(1178,8892393616199057277072),(1179,10671497355),(1181,132506923581610),(1182,1933429),(1183,16376537323),(1184,7084261359569871495198),(1185,100615985438855),(1186,128652524609552),(1187,74055413859582765645103136),(1188,116009148301459),(1189,8264843959342521901081),(1190,1117025763528982617),(1191,19647258430258388293386262),(1192,15772164269),(1193,958573),(1194,1540213),(1195,1933493),(1196,103915594293390),(1197,96218677321870),(1198,1261651),(1199,679963),(1200,1982698),(1201,1103514963975757970),(1203,1058442130840871051),(1204,1445758842062897200),(1205,892989),(1206,1693488158186602552),(1207,108207753244613107694452806),(1208,16711852220),(1209,26599578134303431016529945),(1210,1080943079768596527),(1211,1540287703315832914),(1212,15704653840),(1213,3449191),(1214,74962293209726508034818248),(1215,9039931536143424225474),(1216,8412728726839155589314),(1217,864795044385005724),(1218,13872496542762007986201),(1219,15704965174),(1220,4169450606598088638534),(1221,12953493680),(1222,12953493657),(1223,1008911879848984609),(1224,1117016417008984216),(1225,783713756404383878),(1226,1843401),(1227,15839469781),(1228,12987016787981636993041),(1229,15033262176),(1230,15772262554),(1231,26599578134303431016529942),(1232,806231205188165770),(1233,10551929440923711389721),(1234,15101173905),(1235,16926990841650492131688462),(1236,1085496718316282025),(1237,29319698144468883111936022),(1238,8412728726838417309849),(1239,29319698112917294823981070),(1240,1008889889078911009),(1241,10551974491763392094230),(1242,711654513233231905),(1243,15772434637),(1244,10671595662),(1245,1585329197751697440),(1246,129207784300683),(1247,15705309280),(1248,3579064711052293357600),(1249,16926990841650492131721238),(1250,29319698112917294823981078),(1251,1657386792527921249),(1252,26599578080272879938953242),(1253,1585333595798052896),(1255,12953518237),(1256,10551929453568162258970),(1257,132505111371945),(1259,14295728282),(1260,289712427268365160154757873716),(1261,65289816507438526236926088),(1262,15772303565),(1263,500915750973232424705161973518060919259202),(1264,36574286156395326617550880),(1265,436899746356125713),(1266,4169279430226541232145),(1267,3579060207452397232153),(1268,11437373169657520209951),(1269,36573843362462369485094944),(1270,1288047087694594065),(1271,711654512695975969),(1272,12322934004627232448586),(1273,12618009843415447429145),(1274,86865311293455),(1275,7158129430352400441490),(1278,12655011418502538395680),(1279,127243907144476693860114454),(1280,299608089085196348100224221206),(1281,1080943079298834479),(1282,1657421977235554384),(1283,8855306451275415355536),(1284,15839273117),(1285,1654811),(1286,614427),(1287,9187541523577433555138),(1289,16175161525),(1290,136355684122836),(1291,128653329915932),(1292,15839142061),(1293,136355684122841),(1294,11806461196059701379097),(1295,183624683593798),(1296,1012735900393173226457181380626),(1298,12323911287394498347078),(1299,4464548965583463874585),(1300,132506923581614),(1301,124526480408516941113393232),(1302,14352192925980401221638),(1303,15771885707),(1304,6774587275089307034896707971375122),(1305,6774587281134231325916529580097602),(1306,16309215434),(1307,1121528814138687689),(1308,1085496716772778129),(1309,15772000413),(1310,72846451646456524242059458),(1311,1058457524204880006),(1312,1999021),(1313,10551785325185745502233),(1314,864774697848676383),(1315,711652310518341665),(1316,134156190752941),(1317,36574175493945280184918033),(1318,74962330098709955241115842),(1319,1860035030454779974),(1320,123616834470152191827386402),(1321,10551929453568162258958),(1322,132506923630673),(1323,14094327955),(1324,8892389114799325806786),(1325,1117015867454570701),(1326,4169450606599229603872),(1327,12987052816778589241376),(1329,136355684163789),(1330,34155991763778151360233489),(1331,716158662683549838),(1332,13577348635934461657136),(1333,47153494035810483368894497),(1335,16308994229),(1336,133606502006965),(1337,134703127953589),(1338,129755325628597),(1339,100615985504398),(1340,54408192786748712834834463),(1341,108211921663782136115421254),(1342,6715331001493094449206),(1343,711654513232846881),(1344,869290946491195534),(1345,123615100291544634567647238),(1346,16376488141),(1347,819754099772031030),(1348,55011991501149145550733358),(1349,1040428282691068039),(1350,1085463728873529489),(1351,14094532747),(1352,1085463728604979342),(1353,14564368538),(1354,15704719384),(1355,3579064711052293046286),(1356,106114684625049),(1357,106114214731921),(1358,16107044971),(1359,106115020071065),(1360,106114483200145),(1361,16242098262),(1362,36574175471422335722389542),(1363,1450157),(1365,1008923974476701785),(1366,136355885244596),(1367,15705358438),(1368,1657454962584191024),(1369,73148424815411904225353922),(1370,1008921229120831632),(1371,67707778714526292569571424),(1372,14429708435),(1374,7158124910807975280774),(1376,11806208973588706598929),(1377,118208171581587),(1378,968361341193633816),(1379,16242311280),(1380,869295894763380881),(1381,1445686270402904102),(1382,13557293213),(1383,8486511180284925698087),(1384,8966144552701491953818),(1386,47757883046016325444173850),(1387,86871082655759),(1388,1504258906229702670),(1389,1657386792259026961),(1390,1008885488952279121),(1391,4169401058205691543566),(1392,26599578134316075467399194),(1393,12617969311018801094687),(1394,716156463526002742),(1395,1080950782457413659),(1396,1504264404458881038),(1397,1945617167941189646),(1398,34155991790804699544371238),(1399,3925084979188555456422089816066726591201542173),(1400,8929021365024385925136),(1401,1080990361923018823),(1403,98967590600762),(1404,96217938968711),(1405,96217938993287),(1406,10671562899),(1407,8412526042313250930856),(1408,1035914781552861214),(1409,810742502202261534),(1410,111227005224253652019314718),(1411,864790096045736000),(1412,7084337941660231131200),(1413,1035945574924869696),(1414,16241639454),(1415,711654509541597217),(1416,1117025214175502509),(1417,129207784300717),(1418,1585329197751664672),(1419,702614872076328985),(1420,8892141388778314014750),(1421,1116976276981882938),(1422,132506923630768),(1423,1013422628717961364),(1424,788217355763310608),(1425,14429667475),(1426,1585320401054203921),(1427,31133418919791602235080726),(1428,53199082445646305766228104),(1429,12617982133),(1430,6789199049178161004692),(1431,1302675),(1432,136902151053361),(1433,792729753027223687),(1434,6494042137350382952583),(1435,788223404620783751),(1436,299615645461932316529529192465),(1437,8412728724089973784721),(1438,96768768532615),(1439,8892141388779454971934),(1440,15771869323),(1441,7969898747490334834833),(1442,12359863518272464486432),(1443,8892357587952599728322),(1445,134156593750204),(1446,16376045725),(1447,72543260834744847966658703),(1448,74959009283906837427200087),(1449,87421443252359),(1450,1117015867252736089),(1451,15705194700),(1452,34155991790799201516257294),(1454,15705047104),(1455,36573843430029010091311142),(1456,131955691233424),(1457,74962330121226302499750032),(1458,8929233021562488823895),(1459,15101263953),(1460,7121294485151041167390),(1461,1080963972637270070),(1462,129758144315435),(1463,1288055334031802390),(1464,7121262966551994310710),(1465,8412728725739174199490),(1466,1288055334098952214),(1467,1917111),(1468,103364764606604),(1469,12322888965331752443921),(1470,86871888846983),(1471,810742502202146832),(1472,15906463915),(1473,96768768458791),(1474,702645114417979425),(1475,1080987619922960528),(1476,100615985537171),(1477,7084252339176946802713),(1478,16644980856),(1480,7121294487350735519774),(1481,100615985512601),(1483,1116991675178483832),(1484,16174776493),(1485,1089950282312196177),(1486,616567892894588976283856076968),(1487,13872496542763753201720),(1488,123615100178952994481725446),(1489,788223404419457159),(1490,1445717609303179296),(1491,13208413754460270772262),(1492,1612345298024849446),(1493,12953428113),(1494,12282224787),(1495,128654941454504),(1496,98967590600851),(1497,16241590296),(1498,16241836086),(1499,963853886832238615),(1500,12953518261),(1501,1008893188151312417),(1502,1089950282312065105),(1503,963857191876902935),(1504,1288047087694561297),(1505,4543737650481146651058823999266847),(1507,255032272593907155633241767953),(1508,9150620988537844391975),(1509,133594555342871),(1510,34155733486820580227538966),(1511,1008893184392421391),(1512,87421510344839),(1513,11806425149670160719904),(1514,11806208974138932191257),(1515,11437247068317056942099),(1517,106115489980561),(1518,9150688561780017922200),(1519,16108044400),(1520,1085463728806281351),(1521,128657893621819),(1522,34155733468806181718056982),(1523,16443416730),(1524,1515701),(1525,34154737214013565804191761),(1526,96217939001489),(1527,326709291443578763060133405436107263696928),(1528,87421711687819),(1529,1504255606821888014),(1530,1026944423790395545),(1531,1026944423118971025),(1532,133052987965608),(1533,10335936651),(1534,1657386792259166225),(1535,47153715432770366409023521),(1536,299615645461932316529462083601),(1537,10604142622),(1538,9664618512),(1539,1085496718316142761),(1540,16241524752),(1541,10201489432),(1542,1914086472320417806),(1543,74962256266689966742110352),(1544,1117010365533331514),(1545,15435980902),(1546,16107069552),(1547,16643981427),(1548,8929251076100085956820),(1550,1085492869622939801),(1551,16242180192),(1552,71633024136651145304473632),(1553,106114617516185),(1555,864778000075071521),(1556,16308715667),(1557,58034896418080613427060769),(1558,34155991687204313848086545),(1559,864774697848881185),(1561,8486367051903113371681),(1562,58034269170230913495998497),(1563,74962071799250879921062082),(1564,702645109116059681),(1565,8855121781696299016225),(1566,15975173134247602159645),(1567,136905506824397),(1568,954879131560116373),(1569,65289816381322892860866696),(1571,864778000343957537),(1572,1945617168410738705),(1575,5387097863744825712655),(1576,132506923376816),(1577,8486322008206566809616),(1578,1085466478122246202),(1580,48060594291948071934803992),(1581,9187451419145870147720),(1582,8855473083357954695207),(1584,4169432570757491458065),(1585,72542633375177580191539238),(1586,8855446047466539458593),(1587,9150593953745940783137),(1588,8264961087019841667105),(1589,36572035396880715940618265),(1590,87421241925678),(1591,34154552751076428335988753),(1592,1504246260704862239),(1593,1292595221972467726),(1594,106394400998800067811541024),(1595,8929093423172072710258),(1596,8929093428119875035250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400370,get4 s2400370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0c3ca829d01b1 0x22341f583f907ee 0x22363fe878d130e 0x1e3412e8a890341) (w 0x239644680f90ffa 0x23a644680f90b69 0x113c1bf84191461 0x16b435b86590eae)) (q (w 0x10661cb84ad0cce 0x68438080a714f9 0x1b0c20c81c1033a 0x223407c88e511d2) (w 0x15d43c888d10f06 0x1e5c490857f0afa 0x1e1c3fe878d10da 0x19dc53d47fd8e7a))) (q (q (w 0x239623c8c36911b 0x1e6a418c83106b5 0xaba474c7b10602 0x294a0f1c1e303c2) (w 0xabe3cb87350162 0x23da481ca450f71 0x107a49cc1e70a4e 0x259622984550862)) (q (w 0x1a224e6c25b0b71 0x18bc464835d064e 0x30c032808093ab 0xf0a040c04d0182) (w 0x64202bc63f00ae 0xcd417e808f043e 0xd7c1f28329066e 0x18bc2f786b706ba)))) (q (q (q (w 0x87e29986990d1e 0x1b6217ec2810c31 0x264044877f17b6 0xb361668532866f) (w 0x12c24fcc0e10bf1 0xb742ee49fb81b6 0x15e40a5814502f2 0x3c22eec11f0092)) (q (w 0x11c448f40f1889a 0x3c41fb80b1138a 0x10841c785dd0df2 0x14843f0880d089a) (w 0x20040a7851b1042 0x2582508c0db0962 0x20343f0838f133a 0x234e46984509447))) (q (q (w 0x28c637c8b6501fe 0x1b6414580890599 0x2fe417e877f166e 0xd241a587af0f8a) (w 0x16dc51d85170a1a 0x20841df80b10b66 0x20841fb8a45927e 0x194c4b08441127e)) (q (w 0x12c4400849b084a 0xf244b04a6181b6 0x2986511849b14c2 0x1dfc053820104e1) (w 0x16cc28b850d0bbe 0xd2c1a687c517f2 0x20840c183330692 0x2c43298961127e))))) (q (q (q (q (w 0x36c25888010886 0x1cd4566838b0b76 0x1264511844114c2 0x1cd410c87e1101a) (w 0x2b8210cc49914c2 0x1e5c2ddc7f3129a 0x145449785770b0a 0x258428984b11422)) (q (w 0x2b3439a80db0162 0x3a4329849b029e 0x16ea511c497082e 0x15dc2c287970962) (w 0x16ee0a780db0162 0x253418889730df1 0x316a4b9c7f30b12 0x1e5c2e286f9008e))) (q (q (w 0x1f1425889730af6 0xccc1a4834b049e 0x2c440685b70b66 0x110c511814f01b6) (w 0x105c4b185bb085a 0x2b3439a8653092e 0x143a2ddc49b01d2 0x2b3439a892f1422)) (q (w 0x16ec07486530936 0x16ec2c18961092e 0x20045f986d88b77 0xd244fd833717b6) (w 0xbb419285c50f8a 0x7ec44d88930efe 0x6442c785e90bd6 0xea19bc0fd060a)))) (q (q (q (w 0x1be408f845b073a 0x243448f8921066e 0x58424a87350b06 0xefc06d80b1029e) (w 0x87c578403b889a 0x2643bf826d04e6 0x20c0d187350112 0x14bc34786b707ca)) (q (w 0x1434410803d0d0e 0x248450a88a10a2e 0x1d842c184590af2 0x1ebc058880b0fbe) (w 0x11344b083bf01b6 0x1ebc01d84990842 0xee4b085bb078a 0xec32981631645))) (q (q (w 0xe244a4842c8077 0x28c20d1c4990432 0x2c425888011686 0x1fcc1e280db04ae) (w 0x10b406f80e5082e 0x1cd424c82190712 0x16ec4b0803b0346 0x208451b88a08347)) (q (w 0x68c10fc3eb007a 0x258406d82190712 0x8661c4821e8347 0x205c3cb83970875) (w 0x87e05885770af6 0x9c440b82070f2d 0x271428683970216 0x87c4a68a151382)))))) (q (q (q (q (q (w 0x2643bf84b11002 0x2c410c864b0106 0x1fcc4b083bf01b6 0x100c5fc42198712) (w 0x2642b886d90efe 0x141c52284f90106 0xe3c51d83bf0162 0x25841e288a9101a)) (q (w 0x2ef41548bf8843f 0x20844008a1301b2 0x87c1f5803d095e 0x1cd432982191476) (w 0x53c0b08163092a 0x36c2dd803b0346 0x315406c403b92c2 0x307c1fb87ad1426))) (q (q (w 0xf61f589610966 0x307c3d68a59095d 0xf460483f907f6 0xfac3d388a912c2) (w 0x26dc260851c807b 0xf406dc38b078a 0x4e4308403d92c2 0x2e3458681af0347)) (q (w 0x2ecc0a781611546 0x2fdc43f89810912 0x10345b088850962 0x36c1c7893f0b6e) (w 0x8664b088a90f4e 0x315402286a90a0d 0x307c206840f036e 0xf4442817b0962)))) (q (q (q (w 0x584586889f088a 0xe3c10c84410932 0x22a43d3896101b6 0x12c4206421f83d2) (w 0xc3c10f8bf884e3 0x86422282710ae2 0x1e9c06d838f1476 0x21ea10cc9611152)) (q (w 0x213a10fc0d9044a 0xcde5d98b1b0612 0x584586814d036e 0x15b42248499171a) (w 0x88444285610882 0x2eca201c7cb0446 0x1a643178a1d0f16 0x169c28b8b8d0a66))) (q (q (w 0x12bc60f84030b66 0x87c3d688850666 0x88c110827312c2 0x2142201c7cb044a) (w 0x12cc34b8c1f111e 0x145c0b08533161a 0x100c22e89971526 0x87c3d6888504e6)) (q (w 0x191a201c9610f96 0x307c4fb81b7027a 0x125c58684b30a1a 0x10fc0a7816102c6) (w 0x1e940b689971526 0x87c3d688850e82 0xf410c84030f96 0x1e9c4b080db071e))))) (q (q (q (q (w 0x219434a440d9152 0xac05081451812 0x191c1008b3d04de 0x112c0db8421027a) (w 0x227c0b08179161a 0x1d043d2816d029e 0xa04166402b910a 0x2cdc06086470106)) (q (w 0x143412b8743008a 0x126c2218425077e 0x145c2d8802b0932 0x1f2c10f87ad110a) (w 0xae01d85ab12c2 0x244c04180bf1811 0xefc58681b70a0e 0x125c0a7816102f6))) (q (q (w 0xac2d984410932 0x1f2c10f87ad110a 0x36c1c7803d0806 0x307c45487a712c2) (w 0x16ac10c840d095e 0xda43cd402b8076 0x191c4fa8507036e 0x120a022c8a913ee)) (q (w 0x86c16680830132 0x143460f804504e6 0x12bc3d68b0d077e 0x5840b1849717f2) (w 0x15c422285170a36 0x16dc2dc89d70882 0xe3c01e82190056 0x22a44b08a3b01b6)))) (q (q (q (w 0xae01d85ab0f4e 0x4f43258a550f59 0xf63a087a513ea 0x2eca022c1451765) (w 0x15ec0a687830b8a 0x16cc50a859d0b36 0x5840bc804b161a 0xac1c4814f113e)) (q (w 0x16ac3e588850666 0x17143c1404b8076 0x4f62bc842c817f 0x1120a6c3890012) (w 0x3043c183b10b8a 0xfdc325808303fe 0x14414a8c510f5a 0x78407280df04ae))) (q (q (w 0x13ec01e8647029a 0xe1c454816d142a 0x12643e583330712 0x2584025849b077e) (w 0x265460f81b70312 0xec2d588850056 0x1160ff80be807b 0x522028c57b0f05)) (q (w 0x15e421680e501be 0xe1c029847f0636 0x10240ca40bf8712 0x189c4a785e7057a) (w 0x16ac5ea80fd05fe 0x2ecc02880df835e 0x1e743d38a15017e 0x3961c485ab0e82))))))) (q (q (q (q (q (q (w 0x2c6c50e889110a1 0xf20a6cb8d1766 0xac454816d01ca 0x12643e588850666) (w 0xf601d85ab0096 0x28544a483890279 0x126401e8b0d0712 0x60a01ec02b0096)) (q (w 0xcdc5c6404b82c2 0xf601e85b881cb 0x4f64e280f90285 0x11744a6811f0291) (w 0xfdc024813c8433 0x53c44f80490432 0x2c3425281b70306 0x2a7c3cd413d8096))) (q (q (w 0x1eb44ca8c1f027a 0xec2d589610a36 0xb9416f803d0b62 0x4f601583890ae6) (w 0x2f6c3c1817d0c8d 0x3920bec1b1016a 0x19c0be879b07ee 0x6c458d89611476)) (q (w 0x16ac28d87ad1766 0x12c58685610076 0xf42d8857305ca 0x4f401589610712) (w 0x4f64ca8c1e81cb 0x1ea2072c02b01ca 0x2a8c4f383970aee 0x307c1fb8bb30af2)))) (q (q (q (w 0x1eb401580e5132a 0x16ac4b0803d0a36 0x310424c417d8076 0x5f458681610096) (w 0xf42d8802b0712 0x1e6a025c0e50ade 0xe5c1b3843b036e 0x1ea43c18aa3161a)) (q (w 0x15dc2bd857902c2 0x12c05f831b0932 0x2fe44ca8c1f07ee 0x22a42d880e50ade) (w 0x1eb40158a3b0f4e 0x16ac4b0803d0a36 0x3962db804b8076 0xe241c384810bb9))) (q (q (w 0xc0417c805e82fb 0x271c1ae835b050a 0x23f4449862713e2 0x27441df85eb0bce) (w 0x1e0c0be8aa30a3a 0x53c44f81790622 0xe243a087a71152 0x6dc3e583330746)) (q (w 0x17e4428995183e 0x13a41c882030f51 0xfdc52e89c109ce 0x13f41d683bc82f3) (w 0x160c135803f166e 0x1d0c100811f073a 0x5e422e894d0852 0x142c5c685df0c8e))))) (q (q (q (q (w 0x126c05f83bf0a1a 0x307c0db805f0932 0x22143e58053132a 0x1e9c45480e50666) (w 0x146c3d685170056 0xec2d58961007a 0x158c1e984a280bf 0x1e9458d8a27029a)) (q (w 0x18a441f85ab0f3a 0x6bc5c6830906b6 0x5b42bc813d1766 0x37c3c1414d8746) (w 0x191c2f381ff1346 0xd7404189f50c4e 0x6243a0879d1106 0x11206fc5ab035e))) (q (q (w 0x1d043ce80830812 0x2e345ea8050808b 0x6542f381390c4e 0x2cd40f080c5008a) (w 0x37c13982810c8e 0x2efc2868c6f1812 0x6bc0a68aa30a3a 0x5b419988850f96)) (q (w 0x1eb401583891152 0x16ac4b0803d0a36 0x17c5d981890076 0xb32022c04b0b6e) (w 0x28c0418c090516 0xc04572404b92b6 0x18bc0cd8b8d06b2 0x30bc34c8083017e)))) (q (q (q (w 0xa042ef8607059a 0x307c1fb804b0c8e 0xd2444287cb132a 0xefc28680e50666) (w 0x2c340b08acd0932 0x145c28d87ad008a 0x16ac3d3802b007a 0xae4b088a90076)) (q (w 0x264066864f004d 0x2c440587df0ec2 0xc044578870804f 0xe9c2ea801e8077) (w 0xf9c05784ab095a 0x1adc2eb888f04c6 0x189c315862d1092 0x122c526401f87f2))) (q (q (w 0x154c2d2403d890a 0x1ab42a440458a9a 0x22e4529404b8d06 0x6cc63740518216) (w 0x2be582873280bf 0x1cbc3fd81b10de5 0x1ca40d78902817f 0x8fa06fcc270dde)) (q (w 0x2b743ff40e5934a 0x2ec437414d896e 0x1e7c2d587e08177 0x5e614f836a82db) (w 0x1b0a0bec3fb07cd 0x40422941ff8112 0x267a10cc4670407 0x210c434421b882e)))))) (q (q (q (q (q (w 0x9ae2328852847f 0x150a142cacb10d1 0x151436a42cd853a 0x1f64140827f1036) (w 0xbe6210849885cb 0xd6a188c3970a11 0x191a0bac13502ea 0x25542ca431b840a)) (q (w 0x11145598c18866f 0x27b21c8c4b10966 0x93a1cec28b0c06 0x22436d424f899e) (w 0x11945f187a0877b 0x56a201c58b0206 0x740b787410f3a 0x4dc09a832900b2))) (q (q (w 0x178c1ad8195018e 0x1144330862f0bde 0x5be07f81af133e 0xb92204c34314dd) (w 0x266a172c281153a 0x10365ae87c1036e 0x234a207ca0d07d1 0x8a611489bf0806)) (q (w 0x15a42118473090d 0x782212c8a912c2 0x2d74488843b9236 0x16ca220c2f70602) (w 0xe3c1ee8957155a 0x12c44ca8425116e 0x1222212c8b51152 0x22a445a8425187e)))) (q (q (q (w 0x2582212c9610962 0x15fc24344438aea 0x11264b085690846 0x2d7454a8a991221) (w 0x1b44bc81cb038e 0xf7445a85b70742 0x176c4b043a189de 0xe864df83a107ba)) (q (w 0x2a54225c31713b5 0x10340d889110692 0x105c5ab4459937e 0xd242258a950b4a) (w 0xe3c1da83b11222 0x1b417286468897 0x9cc22880f90b6a 0x19645ab8359082e))) (q (q (w 0x25e435686a30c5e 0x2d7418081cb0b2a 0x119422c892d0896 0xed41d9857f0052) (w 0x261c4b0838f0762 0xccc4ab88b5137e 0xb962d985610b72 0x51c02689110639)) (q (w 0x196422880f9028a 0x3dc22085950d46 0x169454a8acd02d2 0x24421d9c91d130e) (w 0x24b42068459009a 0x2a544df84650766 0xece48e89870b4a 0xd2418b81690875))))) (q (q (q (q (w 0x6d45ae892d1222 0x2a541d989790396 0xa424884170b4a 0x28d424b80e90936) (w 0x1584172838707ae 0xe844ab85b90b66 0x24744df898712c2 0x2d4c49b86ec85cb)) (q (w 0x110c22482e48743 0x1c0a172c42516ee 0x2bf41d043b3942e 0x25e40de8a950743) (w 0xed60d5892d0382 0xd8a172c8a905c9 0x61a1b1c2a5062e 0x96c56480c3027e))) (q (q (w 0x15ac1b18baf053e 0x25841a485b90b6e 0x1ec03b83ca827f 0x27c04d81e280f7) (w 0x30c05e82950552 0x1b345d7804d00f6 0x24b40b08acd0b22 0x1dec252813f081a)) (q (w 0xed41d988a912c2 0x19c09d819c8187 0xd244e788a502c2 0x72c0da8b5d125a) (w 0xed41d980c312f2 0xacc16f832080cf 0x2d741a489cf0b6e 0xecc0338a950392)))) (q (q (q (w 0x26fa033c961076a 0x2ddc17280670966 0x1c840d386c680cf 0x21fa061c6bb0e0a) (w 0x13344be413f893a 0x8c60f5823083c7 0x11d2090c38d0241 0x131410b41f383e6)) (q (w 0xf6246803c842f 0x9c20f2c2e303c9 0xfec1ce425b8712 0x5d60dd817484e3) (w 0x1bfa00fc08b003d 0x6cc41e429f8b16 0x4861c1812085c7 0x792172c47b11c9))) (q (q (w 0xe2c12d41e5870a 0x9c60d9827084b7 0xa200fc1c1003d 0xc4c00543838afe) (w 0x1645294385862e 0x224028415b82b6 0x32411a4051872e 0x4d417682cb087a)) (q (w 0x11ac08083050c42 0x1a8c330861d0bc6 0x5840ce42358cb2 0x52422e8336871b) (w 0xcde08b800901ee 0x2b340c2807b00d1 0x79c19b806982c2 0x21fc52d83ca80f7)))))))) (q (q (q (q (q (q (q (w 0xd3c0b08acd0296 0xd7c314883f00f6 0x1c1a882730442 0x79c48e8117001a) (w 0x2c944bc407b83d6 0x21fc04f89bf0806 0x584316819b111e 0xd44199834f06b6)) (q (w 0x7ac0f38117001a 0x1a60f38068866f 0x296c04085ff12f1 0x79c48e84b3137e) (w 0x20622e8afb0c8e 0x20421283b10921 0x2ddc4c38067028a 0x3dc0068449022e))) (q (q (w 0x19c03d833700d2 0xc0400684490012 0x1a65bb8987123a 0x50c07b89cd16f1) (w 0x165203dc1170012 0x20fc22e8081927a 0xd6c07b86290292 0x1ec199834d04b2)) (q (w 0x19c034831d175e 0x45c0048351089a 0x2474180800d0892 0x202034cb77130e) (w 0x100a03dc629107e 0x2f7a040c45d0962 0xd7c323828b046e 0xe3c294807b04fa)))) (q (q (q (w 0x11c4bc8baf03de 0x1a401780490086 0x34224800900ce 0x2045bb89870602) (w 0x2aba017c44d123a 0x113c1cb80698afa 0x2584226808113fa 0x20631c869c80f7)) (q (w 0x15ac243841700f5 0x258448e8301005e 0x2ddc4c3844d00ce 0xbe4b08575001a) (w 0x18bc30682790be1 0xce435687a5057e 0x2614456833b067a 0x35c0b085610766))) (q (q (w 0xbb424c8487039e 0x22ac4bc841705de 0x27f410484bf08a2 0x19c4b08547116a) (w 0x261c54a82ff0202 0x34224891d16ee 0x11340178443114e 0x5d40b083b280f7)) (q (w 0x105c31785e30932 0x26142d2884b0d5a 0xbb207bc2ff0202 0x18bc30e835b064a) (w 0x105c2288661046a 0x26fc07b8561090e 0x110c48e88a700f6 0xbc54a810105fe))))) (q (q (q (q (w 0x19c4b08547001a 0xbe5bb8987089a 0xea40ef879d0c71 0xc9416483d30872) (w 0x16542cb81cf0422 0xbbc17684a90992 0x196430e86670d46 0x113411484510cc2)) (q (w 0x1ee1228465094a 0x1d0c07bca2d0b81 0x3dc33941758e82 0x3de0ba85ad0eb2) (w 0xa1c13d8c6d12f1 0x2b34037819a82eb 0xcec3a183b302ca 0x16b43d2406f866a))) (q (q (w 0x1ec1af41df900e 0x1144330862f06b6 0x1e7203dc4650602 0x2762114c7d70b5a) (w 0x12b41d283d30872 0x223c22785950952 0x18a43168659107e 0x3da11ac4650c4e)) (q (w 0xd6c1af824502ea 0x77c4b08547046a 0x135403440f78452 0x20fc175844f0b2e) (w 0x18a416588ab0cb2 0x1bc1ad88ad0c4e 0x3e4083810d01ee 0x258420b842b00f6)))) (q (q (q (w 0x157a034c4650602 0x1d0a037c48706fa 0x5840b383b30672 0x158445683c70932) (w 0x2584232806900de 0xc04017844d00ce 0xbe5bb8987123a 0x26fc034c4250965)) (q (w 0x25842ba802f01ef 0x10e41d48080805f 0xc142d2859705da 0x12b41e98443123a) (w 0x187433386a30952 0x19c4f986610cb2 0x261c080822903be 0x1942040c46716ee))) (q (q (w 0xbb410c83a70192 0x187432c8137026a 0x10cc35686a30bc6 0x213c425859507a6) (w 0x247403783050ac2 0x113403389610a8e 0x261c080822903be 0x15d420b846716ee)) (q (w 0x2eba040c9610102 0x2f7a064c3170626 0x308c15386471802 0x5d61b3836b1222) (w 0x2abc0ba88a50191 0x110c48e84650afa 0x20454a83a112f2 0xbc5ae806712c2)))))) (q (q (q (q (q (w 0xa9c1d6402f81ee 0xd9c1b58911054a 0x158442782f700d2 0x1964571841700de) (w 0x247423284ad0cce 0x19c4b083eb0886 0x261c017892d089a 0x20603489bf16ee)) (q (w 0xa9c4bc8b3917bd 0xdac4888273054a 0x13a441c40c986ce 0x191c54a8bdf03f6) (w 0x2abc209831713a6 0x25842ba891d0afa 0x29945d5897882eb 0x2f7c5f484e9175e))) (q (q (w 0x2abc2ba891d0192 0xda413989610afa 0x2f1c4bc42379222 0x8dc14d82ab0c8e) (w 0x5d4488836904e6 0x2abc48e84650192 0x42c4b0857d0aea 0x24b403489bf0102)) (q (w 0xbc0338b77130e 0x206235816e80d3 0x19c20b807b01ed 0x261c017892d0216) (w 0x1ee0348b5d16ee 0x125c25783d716ad 0x113403d845d0806 0x73c16489148193)))) (q (q (q (w 0x84406a8059004a 0xbb45718453048a 0xd7c4e88a5305de 0x18bc2f7861d0cb2) (w 0x22b42ca86ad0d46 0x1ec03785610192 0x19c4b0858b0602 0x2d7411481df089a)) (q (w 0xbc496810b00d2 0x2472012cb77130e 0x964b080250aea 0x1c72017cc730329) (w 0x941c140679282 0x1ca034c96116ee 0x1e041ff843f14b2 0x1be25988a9116a))) (q (q (w 0x1ce5bf80891605 0x144a03dc0650309 0x172c56c40c99562 0x252c37740d5872e) (w 0xc243d840f794fe 0x8e401a416f8dca 0x5d663387c6806b 0x1e0a033c0670e6d)) (q (w 0xc24426418591d2 0x1ccc14586bc83bf 0x8de18285248423 0x253a11cc56b1699) (w 0x2a7c46342458602 0x93c28a42599776 0x19f4478424f8a1e 0x59c3a3427987ce))))) (q (q (q (q (w 0x42c397427b82d2 0x4045d9427d8f22 0xa1e22e847f08a6 0xb6c5fc8319069d) (w 0x224c4148ac68597 0x2964244865d183e 0x2ed433a89b7050e 0x25841cb8379077e)) (q (w 0x167c2bd85790052 0x7bc5fc43138aee 0x30ba0f5c1f103d6 0x23f44d585331662) (w 0x2ecc32e83f70202 0x122423f8287183e 0x26dc22e879f0f5a 0x143c28d8517176a))) (q (q (w 0x258433a81eb0626 0x15ec2bc8029072e 0x2c520f7c5770b3e 0xa1c60f86590cce) (w 0x1f8441080b10912 0xe5c0f781f18b56 0x15dc2cf89b708ba 0x15ec2bc8029176a)) (q (w 0x7ac189850f0a36 0x1e6a0f7c9610cea 0x2ecc1fb885b1772 0x1eb4244847f183e) (w 0x2ed44db85a10f3e 0xa41cb850f0a36 0x15dc2cf857b0af2 0x258433a81ef049e)))) (q (q (q (w 0xe5c0f881eb0626 0x2ed4014850f0a36 0x15e418989b70b3e 0x25842bb857b0cea) (w 0xaa0f7c45d03d6 0x25820f8c9611682 0x26343cd40db81b6 0x1c0c0de81c31766)) (q (w 0x93e0f880b10b56 0x422143c56f0b6d 0xf4435a410989ea 0x18dc4f88a51144a) (w 0x135c25d86770cf2 0xfdc1cb86b7105a 0x199c577835c8627 0x1c5418983198c4e))) (q (q (w 0x1f7c3b0880b0f8a 0x1152189c9610a0a 0xc6432c882d0aa2 0x216c5d9814901f2) (w 0x1e743d287030f36 0xeec18985ab0e82 0x2b1c27f83f70746 0x169c27383970212)) (q (w 0xccc1a182e105b6 0x7ac4b0824f050e 0xb140f481f102da 0x7bc2bd8bb50ade) (w 0x2a8c2bb859f0cea 0x14dc5ce41098af2 0x15dc0848c1f07b2 0x4260f781e90ade))))))) (q (q (q (q (q (q (w 0x2fe41a7822506d5 0x283c4b885230596 0x36c0f58961071e 0x52608481f102da) (w 0x148c2cc88790a21 0x13cc27d892f17f2 0x52608489610292 0x2fe4291824d0b71)) (q (w 0x307a112c9610212 0xefc4f883e316ce 0x894331424f872e 0x4244b08bf90a46) (w 0xb2c2ce85b6844b 0xa1e11281f103ce 0xe3c0f8805313b5 0x8940f5816d01b6))) (q (q (w 0xa1c2d3856d0212 0x191a029c1ef0292 0x86409e42018402 0xe5c32d80531766) (w 0xe3c28e824f0c92 0x15e42b6859f1546 0x2ed414385a70aee 0x7ac56381490af6)) (q (w 0x14e0b680db03de 0x211c125829700e9 0x283c27686750cc6 0x5b408480530a36) (w 0x14e4b081eb01b6 0x11443c881010de5 0x6fc367410992ee 0x4f63a6870b0f72)))) (q (q (q (w 0x21ba0a4c3f70f59 0x10c0a241eb9846 0xf3c1b88a3283df 0x15d4029421987c6) (w 0x89611a835a80a7 0x9f211ac62f17a5 0x92e228844f072e 0x1cda127c2b71629)) (q (w 0x40a13ec6df0612 0x2eea143c4650afe 0x102c12d41eb83d6 0x26945b989811676) (w 0x12c44ca897e84b7 0xb162748b58856f 0xb2e04582830a05 0x1f0c3df8a690f8d))) (q (q (w 0x52c16e81448627 0xc660d4835e85bb 0xcd638381a90f69 0xcde05a83490641) (w 0x8c628d88e70461 0xce63c281b30d85 0x14ca1a6c297180d 0x2fdc40143838502)) (q (w 0x6fc0e186fb0db6 0xe7640887e50376 0xe8640181cb0db5 0xe961be83790a29) (w 0x1b9a1d3c10717ad 0xea636e86ef0386 0x17aa1d6c1bb0e15 0x2f041fc8089181a))))) (q (q (q (q (w 0xece5318a588763 0xab21dac4c10a29 0x1f1a156c0d9043e 0x16043c243c78aea) (w 0x1f0c1fd82cb0797 0x11941e343d18d8e 0x25dc22e8b470f72 0xf441f486490cb6)) (q (w 0x27c2be87bf1616 0x108c58487470c8e 0x12641df84170856 0x20c3da87bd0936) (w 0x1d1a1e8c0070f6e 0x15fc1e88bfb1852 0x12c452c8c0e87a3 0x2fca1e9cbf5132a))) (q (q (w 0x1ee409e83f9168a 0x1ef41df83c507a6 0x1f1c36387b70f6a 0xfec162831487af) (w 0x125c3bb87c30d3e 0x191c36387c707ae 0x584053809f00a6 0x15fc3db83d104f6)) (q (w 0x103c0cb43158106 0x198432e85ef1126 0x42c1e543d188a6 0x12c422e83cb87a2) (w 0x15f43db87211616 0xf1c23283ca87a3 0x1c8458587b90f6e 0x20c2be857f07a2)))) (q (q (q (w 0x26e44374315862a 0x15fc33643c7827a 0xf4612e8a288797 0xf5e28788670a29) (w 0x1f0c36b81b30e65 0xce619c871c87b3 0x1ed43638c1d0485 0x1b4460e42438f7a)) (q (w 0x6bc0d986b90d96 0x2f444dc42438486 0x21c066440382c2 0x297c3fd408784fe) (w 0x1cda206c7ed1032 0xd3a207c6fb035e 0x1c32209c5b71482 0x10963de872d0352))) (q (q (w 0x1992093c12716f9 0x29c3a14439926e 0x2b6a21dc19f11b6 0x13a4186443d90c6) (w 0xc36139829b0f5a 0x1e3437788391005 0x1a7431e841e8883 0x27cc17680d70893)) (q (w 0x1964338861d0202 0x1c447b40d78cce 0xf2411e829b06d6 0x254428d893b0a1e) (w 0x13042c1857912c2 0x17bc5058192847b 0x143c28b852f0d32 0x1a3c4ef419387fa)))))) (q (q (q (q (q (w 0x278c35b846f08da 0x64c1df8ae915be 0x141440587df07fa 0x17920c9c0b112c2) (w 0x2a6c0a3836705c2 0x65437c80f918f2 0x91c28c42e190ee 0x14d4255846f08da)) (q (w 0x17ac47e858d0a5e 0x1be2225c5e70cce 0x112c43b82e10902 0x14143f0880d0fbe) (w 0xfdc4db89210162 0x160c34381930db2 0x113448784c1123e 0x15e44a8823d1042))) (q (q (w 0x14c412419392c2 0x3ae0758a5685c3 0xee402a822306d5 0x22fa02ac143028e) (w 0x51e07e8a43060a 0x292c130851716d9 0x144a111c8250506 0x2fcc1df82230c46)) (q (w 0x19c433388c90d6e 0x1b644128471095a 0x126a111c5f3177a 0x28fc329828382d2) (w 0xd9c1a18bf91236 0x25440f88afd18f2 0x10d406b43b992c2 0x160c32c87f313e6)))) (q (q (q (w 0x2c5442788170cce 0x11c405883f7046e 0x137c2c440d7860a 0xaac11e8a29163a) (w 0x1be411180d71042 0x20944a888750772 0x1dfc058896100a6 0x2ef2111c0b50f2e)) (q (w 0x12b441083eb1472 0x199c412847117ca 0x21dc2f3896100a6 0x2d43cb80fd0362) (w 0x253463a43b98132 0x31e4252823d0d62 0x8f64b0805312a2 0x11b44ef8583102d))) (q (q (w 0xfdc58a89bb129a 0x199c4e5823d1042 0x21ac2f585e711fa 0x16b40f888250e2a) (w 0x1ebc40587df00a6 0xee437c80b1094a 0x1dfc11187350132 0x139401b8b288447)) (q (w 0x16241db8227043a 0x2fe428582a506d6 0x10fc1a18497151e 0x24fc2d984111302) (w 0x265452684b10b6e 0x36c45283910966 0x2d44b0805303e2 0x8763f0880d006f))))) (q (q (q (q (w 0x1dfa111c2231002 0x1f1418481c901f6 0x24fa07dc4710446 0x89e4b0851b128e) (w 0x8f62b083331695 0x11c407d82271041 0x1f1437c81c90612 0x15845a540fb8446)) (q (w 0xb82113c33312c2 0xe0c31140fb81f6 0x8b41df85130a2e 0x1adc47e826107ca) (w 0x2414313862b1092 0x1dfc11187c504fe 0x1e5c2bd88248723 0xe4417fc2ff0612))) (q (q (w 0x1b640e2877f0be6 0xe4611187c50df2 0x88c3e282ff0df1 0x165c21a8380876f) (w 0x11ac310810108a2 0x15dc2c188250fe6 0x1f7c0fb81fb102e 0x20fc31386591016)) (q (w 0x1f140e289050c52 0x7de36c877f0446 0x205c1cb85650a29 0x1e5c2c289210d1a) (w 0x984131822d03ee 0x2e6c2f983f107ea 0x241431388490d6e 0x9fc0e28391076e)))) (q (q (q (w 0x88c3e2877f0db2 0x43c40041f78df2 0x1fca130c1f701f6 0x179c2788b7501e2) (w 0x98441088690c4e 0x1f1437c80b10efe 0x1a1432940f18446 0x12c2130c9371572)) (q (w 0xb41298b3b00f2 0x84c32989b90342 0x24dc130877d165e 0x1f8440680f10e6a) (w 0x88c3e2877f03ee 0x1be417f80fb1002 0x1e64b082230f8a 0x1e4258803d12c1))) (q (q (w 0x9a01ec80d0fc2 0xa0401e880107ee 0x9e3bf82230f8a 0x20844b0892f1451) (w 0x119422940f1804e 0x85c2c940fb872e 0xd7c11382c904ea 0x1d8418089a706b6)) (q (w 0x134c04c80271042 0x189c2f4883f01e2 0x2dd42f386671396 0xf405888010efe) (w 0x3c407a82230f8a 0x1e5c085890e804f 0x3c426980270b0a 0x2864156402785c2))))))))) (q (q (q (q (q (q (q (q (w 0x2e2078c51b01b2 0x1cd403c8b53126e 0x46c21640b9804e 0x7de57e819d0932) (w 0x1ebc38a801f1581 0x1f7c02081f702c2 0xf440081331016 0x9fc013873500f2)) (q (w 0x88c3e280b90db2 0x7c25140278efe 0x26641ea84370756 0xff435a839f0a6a) (w 0x223c4b080f11042 0xd74315862d11fa 0x1f7c05c86d904fe 0x1e4099877f1016))) (q (q (w 0x1f1401e80b11002 0x23ba00fc0270446 0xf63e2802783e2 0x18ca00fc01f0446) (w 0x7c6118367119a 0x2e6199803d00f3 0xc7a015c02b11dd 0xccc01587c5016a)) (q (w 0x138c497402b8172 0xac4b388db1266 0x35c412402b803e 0xefc56f40b980a6) (w 0x7419181d283ef 0x4dc1768059059e 0x187415789d1026a 0x2c43ef85ef0bc6)))) (q (q (q (w 0x7639a87970216 0xfdc4e283290f5d 0x8bc400421388ca 0x1f84406810b0426) (w 0x3d42bb88250162 0x3d601587351042 0x3d4109c5830fe5 0x1ab44aa898481eb)) (q (w 0x243c182846b003a 0xf419980b50f2e 0x15dc41280f50df2 0x2bc200ec02b09a6) (w 0x20041b281930112 0x51c37c822f18f2 0xc9438a88250b12 0x1ebc0f880530652))) (q (q (w 0x9c3e280b50f2e 0x1cd419987e1101a 0x744978b130056 0xc14177402b803e) (w 0x3d62fe85fa807b 0x12620c9c0b91001 0xdc40040e181c2 0xac1ad87c501ae)) (q (w 0x2034455862712c2 0xc1429680b10fc2 0x107c07a81fc81af 0x4dc22880ed042a) (w 0x162423584d3026a 0x194c00d81290fe6 0x197c0c8873512ce 0x7c12e85e10b9e))))) (q (q (q (q (w 0x3b60fa882501f2 0xd6c07ac0370f89 0xcb438a80ed0c5a 0x20344b081f10056) (w 0x14b43d780b10fc2 0x27e417381930df2 0x35c17682b905de 0x209437c830501f2)) (q (w 0x11ac10140d78f5e 0x235426185e481db 0xd3a0c9c01f1426 0x13820fec1e703e2) (w 0x23dc2f28b13049a 0xc3c509819303fa 0x146c00f8b1d01b2 0x17920fec05312c2))) (q (q (w 0x7f414882971426 0x255a101c01f12c2 0x80c410802b1842 0xfdc05b42158f8a) (w 0x2de1018821042a 0x258405b83eb0429 0x2de55382730bca 0xff44b4802b06b9)) (q (w 0x7c44c142159042 0x9cc4008215042f 0xa5436c81e90f8a 0x85c5b14215803e) (w 0x7a41018053042a 0x258400f80b7052a 0x292c03c86f8816f 0x2bc4101882104e6)))) (q (q (q (w 0x20944ab851706a2 0x17941a185b70ade 0x7c05b8293051a 0x1e605b821d1002) (w 0xa7a05bc29b06d5 0x81c14f41e98b0a 0x31dc37c4207840a 0x258441089510172)) (q (w 0x258205cc0b50f2e 0xf0a05cc0b90326 0x18fc1cd87d10002 0x277c46b8a330bea) (w 0x12ac4e5846d0942 0x1adc47e888f095a 0xfdc313862b0c5a 0x1acc18089208003))) (q (q (w 0x2094000844d0162 0x1ebc0f880530e2a 0x1414058880b0fbe 0x113405c87c512c2) (w 0x64c0fe88208327 0x240404181f68327 0x7c4b080b112b2 0x1614127881683ef)) (q (w 0x1f7c11283010f2e 0x8564ae80b11016 0x1e5c10382f503d1 0x1acc50e83010df2) (w 0x2e940f4c0b1003e 0x7dc1a782d705b6 0x9c05881fd1042 0x1c543d780b90f8a)))))) (q (q (q (q (q (w 0x14c4a6882503e2 0x2c520fbc4a50326 0x8b44fb42178162 0x7a415a80e70662) (w 0x85c338862f0ba2 0x1f840a781fd1042 0x1c543d78027003e 0x854029882503e2)) (q (w 0x7a60298825004e 0xd6c316888f042d 0x9c05881e905ee 0xc1c5d2835a83d3) (w 0x7dc187882103d2 0x9c0298825129a 0x1f144b084a50162 0x9e0c987f30172))) (q (q (w 0x9e01380b100f1 0xe1c3f0880d1499 0xf4a03cc5770716 0x20345fa80d70b6a) (w 0x2004226801f0fc2 0x171407a401f804e 0x21fc117814f0df2 0x1f84406801f0e6a)) (q (w 0x743cb80271002 0x84c03c85770b0a 0x259200ec2031042 0x744b0401f8cae) (w 0x9c4ca8800803b 0xe243b58b4680f3 0x293444e85888173 0x20343f0858b003a)))) (q (q (q (w 0x258417380271002 0x78a03cc2e100f2 0x2e628d80b90af6 0xc2423587570411) (w 0x10442178bf70df2 0x20343ef8761071e 0x7440b80b10fc2 0x24841f580b50f8a)) (q (w 0x1df4101857b104a 0x161c4b080271002 0x262206bc0790f2e 0x285428e8517077e) (w 0x161c1f580d70712 0x1a1c40b8921072e 0x15ec00e82031042 0x1d2a06bc0790f2e))) (q (q (w 0x1be4410802b09d2 0x26b405c882508ba 0x25844db857b095e 0x2c43f0880d01ae) (w 0x24bc40b80271002 0x1e5c05a87c5003a 0x10f40be401d80f2 0xae03d819e804f)) (q (w 0x293203cc15b0321 0x11e42bf86eb0de2 0x12c454a847b08e6 0x164c1aa853480f7) (w 0x2e62bf89608163 0x146c3b589970925 0x3d62be801c81af 0x2fc43428ac30dc1))))) (q (q (q (q (w 0x5f609787e882b7 0x64e4a18b8918b1 0x1b820f4c5750039 0x64c0be84030bf2) (w 0x291c0b0819d1362 0x56c1a883a90dde 0xd444d88a470752 0x15fc00e417d8dde)) (q (w 0xb7c1528a788327 0xd244e783690b6e 0x1b9c377815b0dbe 0x19443e415b82fa) (w 0x2ae44dc81610dc2 0x1b9c0ad8bbb0806 0x2ae4370406582fa 0x29fc5c289370d0a))) (q (q (w 0xb2a032c6ef00ca 0x1b3c3ff87fb029a 0xb2c3ff415b8f1a 0x1dd43fd878d0d9e) (w 0x13a422041f7829a 0x200c56787fb0ffe 0xe5c1fc89aa83fb 0xb6407582c08407)) (q (w 0x1bc25840eb80d2 0x84e07e807a80df 0x38c16a80e70339 0x84c5db40e3816a) (w 0x84e2aa801c81cf 0xb2a10ac0890561 0x1ed45fb421787f6 0x12d462380c3084a)))) (q (q (q (w 0x88e25884b4843b 0x30c2128725097d 0x311c25a8223090a 0x89419a84be844b) (w 0x30c2128223090a 0xcfa061c4b5188e 0x2540c78ba10726 0x8960be86e68447)) (q (w 0x1ae2113c69b1605 0x1b7a116c6bd035e 0x8b611681c50366 0x72129c4270039) (w 0x15ac00e42618b02 0x9fe2af801c84eb 0x72148c55d0039 0x15a400e42ad8ab2))) (q (q (w 0xac6211801c855f 0x72165c5470859 0x156c00e42cf8856 0xb6e2a3858885ab) (w 0x258a170c5570039 0x151c49742f58a8e 0xc1e498801c85ff 0x285218fc8e70039)) (q (w 0x151c3be43238a8e 0xcd62a38a4c8663 0x298a1a8c5471435 0x1dec00e43558a8e) (w 0xe06568801c86cb 0x8ba1c8cbcb0039 0xacc00e422f8a8e 0xe6e2a38ab28567))))))) (q (q (q (q (q (q (w 0x721d4c5471299 0x151c06d43ab946a 0x8c6118801c81b7 0x721dbc4090039) (w 0x151c0f842398472 0xa1e143801c83e3 0x720b6c54702d9 0xc5400e415982b2)) (q (w 0xde2a38036862b 0x721d9c5470765 0x1804363401d94e2 0x5760ae813c8773) (w 0x1db21e9c2530931 0xf5600380a50476 0x237a1fac8c5032d 0x11ec19a440995ca))) (q (q (w 0x1b0a19ac38b070e 0xf7c3af438797ee 0x185c12b43df871e 0xe2c2398447025e) (w 0x12cc0cf819d07be 0xf6a097c161132a 0x95e1a483671542 0xdac1b3834316e1)) (q (w 0x1e321c5cbab07b6 0x1e3c0e181bf070e 0x1dc57243878f12 0x1e12211c19b017a) (w 0x1e3c5fb8c6904ae 0x60439f42578f12 0x2cc04d809f14fa 0x2d4c53e40b3833e)))) (q (q (q (w 0x88429d40b38166 0x2b940f781430b6e 0x1dc53e817702f6 0xe2c06080bd0846) (w 0x27c20440778166 0x2a1a03bc0770136 0x13453e85910d9a 0x13612b80770086)) (q (w 0x1c041c3838b0f09 0x12e413f404d809a 0x13a41b5867b01c6 0xedc3c88b71072e) (w 0xc7c014851701ea 0x21b44c08445087e 0x12fc3ca879907d6 0x39425984b1134a))) (q (q (w 0x1e1438e878d021e 0x1c040dd81a5037a 0x13437187890f1e 0xda45958b7080ef) (w 0x12c204dc349139e 0x1e140e4878d025e 0x1b8c3c4878f0136 0x16da04dc077009a)) (q (w 0x2694059c349056e 0x6c40d7878d0f0a 0x1b8c03b809b0e3a 0x1363c4878f009a) (w 0xd9c4d68141163d 0xd24371878d0962 0x1c7419c81ad036a 0x13436187890f1e))))) (q (q (q (q (w 0xb7c0a0833680ef 0x12c42db8b1f0b46 0x22941ed409b8692 0x26c3c640bd8dc6) (w 0x13436180bd038e 0x71c05e409b939e 0x273c04d80b30f1a 0x13436187890f1e)) (q (w 0x12142958acc8137 0x1e3437184b30962 0x26c3c281cb038a 0x134361878f00ee) (w 0x264c29e8ae480ef 0xf6c5438c231236 0x12c44d6898d114a 0x1b8c38e878d0f0a))) (q (q (w 0x6e40d381c1037e 0x13436180770e02 0x1c72026c7890f1e 0x58443f4077825e) (w 0xd6c42086928137 0xd2407a8785091e 0x2cec3ca81590666 0x2fdc44c804d0816)) (q (w 0x1e24436825b01ca 0x1c72059c4b30f1e 0x2074014804d11b2 0x2f6436845d0052) (w 0x2f44c083c50755 0x261c43687890f1e 0x1e243c7812f0dc6 0x2f40448076817b)))) (q (q (q (w 0x2cc36187890f1e 0x16e429089ac80ef 0xd2425882c30642 0xab44db8986817b) (w 0xfac1ee85b30a0e 0x12c42598077135a 0x21b402687890f1e 0x20bc38e80b303fe)) (q (w 0x94407a893880ef 0x2ce0f485270b72 0xbfc5888a2909a1 0x2ca071c0b300a6) (w 0x137c28840e589a2 0x934071853f01ca 0x38e2938b9904a2 0x3963e3839d0e2d))) (q (q (w 0x1e8a097c3a10f8d 0x5063cd87030386 0x21ba0acc3010ef1 0x30d43e7417784b2) (w 0x620c0c00d0026 0x2c0a00cc8a3036a 0x49455b41c59846 0x7be0e483ac838f)) (q (w 0x8940f78b8b0f71 0x7fe53f872883df 0x1a1449b8ab91145 0x1bbc0dc870a844b) (w 0x52126cb850d9e 0x1b12128cb7f0382 0x1fe212bc7030382 0x2f6c4668c230686)))))) (q (q (q (q (q (w 0x23346118b9084b3 0x70c38742b797b6 0x1d1a0e1c7fb0f7e 0x97414086c116a6) (w 0x1d5c21a89768587 0x1b0a16fc65907ee 0x1dc5fb870117d6 0xc863c78789009a)) (q (w 0x293a19cc05311a1 0x26ec0f4866711a2 0xf0c1bf83cf083e 0x288402e86450cae) (w 0x1e1c39e882907ce 0x14140c98029009a 0x2c521bfc3f7094a 0xdfc35b86670672))) (q (q (w 0xce62528193009a 0x1da21bfc43312ed 0xaac14e87850c32 0xfe406c86c304e6) (w 0x7a4468841907d6 0xce43ca80f50f22 0x1343c3873d094a 0x64c01481050f06)) (q (w 0x1e3c3c48c1c820b 0xce60c98189041e 0x1e3419c83210f29 0x6241078783020a) (w 0x64c014881d0326 0x83e1f081f2820b 0x2940538c2b1145 0xc865358746814b)))) (q (q (q (w 0x10ea023c0470285 0x5a43a1414395fa 0x119c127433982ce 0x7ec1cb8aa4870f) (w 0x22d44548bf68717 0xe8661a88a2873b 0x11441d6c8bd0b2d 0xf6e00c8624878b)) (q (w 0xf7638f81b10dc9 0xb6603482d90581 0x4c4204c1f10325 0x96a003c0b5000e) (w 0xc5c44a4131916a 0xe3e45a838e84b7 0x1202205c8b50a55 0x22d443f441f916a))) (q (q (w 0x109645a89808847 0x1012213c8b51215 0x22d44d64405916a 0x4645a80108857) (w 0x2962005c8b50015 0x22d447f442d916a 0x110645a8a3c887b 0x2cea1c0c8b50701)) (q (w 0x22d45a34445916a 0x112e45a8afe888f 0x2fda117c8b5045d 0x22d41cd444d916a) (w 0x1b645a806c8737 0x30720f9c8b503e5 0x22d409f4459916a 0x119e45a873a827f))))) (q (q (q (q (w 0x2fd21c2c8b50709 0x22d401b4475916a 0xece45a83b2806f 0xf7a19ac8b50669) (w 0x22d404d43df916a 0x2f645a80bc8137 0xf2107c8b5041d 0x2cfc06c403d8202)) (q (w 0x12b41f5885f1426 0x2a7c0e2447988ca 0xccc187447f9196 0x14e40ac44818492) (w 0x14fc18784e70666 0x16ac07a41598a36 0xb3436444838f3a 0x135c04483eb09ce))) (q (q (w 0x224c43083e907c6 0xdbc08582e90cba 0x1f4c3e4837506e2 0x139c43d42cd8906) (w 0x21841f184d707d6 0xdbc174865d1126 0x120c3e9837506e2 0x19244bd896e85d3)) (q (w 0xdc40d0808307d2 0x1f32242c36f06ea 0x1b241af81cb08b2 0x9cc14d829d0f66) (w 0x25ec26b84e7163a 0xf8c32786490c5e 0x404374848507d6 0xb3439182e901f2)))) (q (q (q (w 0xdb41b8836f0f92 0x64c24187d306ea 0xba602987e2859b 0xb363ce85ab0599) (w 0x9cc29f8917127d 0xcac3f1825f0a36 0x1874175879d00a6 0x1a0c464882d0d46)) (q (w 0x7ec1b7837509ba 0x120c3e982cd0ede 0xb3618082e884bf 0xbdc16680b70f65) (w 0x28e436440b784be 0xf8c1f483eb0116 0xb343d9837106de 0x7ec26e86810c9a))) (q (q (w 0xdbc12f80b70ede 0x8a424187d306ea 0xfac25987cc8117 0x64a05bc82907c6) (w 0x97e3ce82298b56 0x117423284b10f99 0x1f241b9836f089e 0x197444980b6859b)) (q (w 0x97c02987e3059a 0x22c3ed837106de 0x2de2d5879c8117 0x2dc04582610f0d) (w 0x1b94226830a8117 0x300c20d861107ee 0x16ac3a0814f03ae 0x1a0c2f783ef02da)))))))) (q (q (q (q (q (q (w 0x3014340865f0c9a 0x136c416868f17fa 0x305c27481f5072e 0x300a05bc08b00a6) (w 0x2fb437284170c0a 0x5b42d5844d0932 0x1c6a12fc053182e 0xfdc13580fb1442)) (q (w 0x2dc12f830b0752 0x1a3c3518bfd180a 0x1a04416864d0cbe 0x40c274839709b6) (w 0x1e6c0628587182e 0x8143a0874300a6 0x2d42d5850503ea 0x22c26982ff137a))) (q (q (w 0x93c2a589e0816f 0x14b4089830a840b 0x108c127c05309a6 0x2e045d1425f82da) (w 0xbd416585b3170e 0x2424c849b0b0e 0xfdc27482048597 0x300c59089b8840b)) (q (w 0x8140db81cb0282 0x16ac3cd830b0752 0xb360818053182e 0x30142b3816f18c1) (w 0x49c5be85b508ea 0x2416682cb03e2 0x1e6c0b680b70a5a 0xbfc4db85ab016a)))) (q (q (q (w 0x14c60b84e909a6 0x68c37240098b0e 0x300c0d48ad5089a 0x53c44f81670e06) (w 0x243a1825f049e 0x305c2c38103072e 0x16ac029816d0f36 0x134c17f89bd016a)) (q (w 0x7e2e3801e8013 0x1eb205bc06d0a81 0x304c2d584d10012 0x12a42a684bc824f) (w 0xc1407e81b11096 0x209c2e4868a8347 0x97e04181a0849f 0xa7458e83e111ed))) (q (q (w 0x146c2c180890d8a 0x134402980830b56 0xe241bb845a8597 0x1d0c214832306a2) (w 0x14c2d582951666 0x255c0f942cd8b06 0x20c04486c5059a 0x1c7c26884c11626)) (q (w 0x126a166c5ab04be 0x9bc5c0820d16fa 0xc62106c1f104da 0x21140c286990c5e) (w 0x8341398299082a 0x1c0c0298c170e3e 0x145c60985ab03e2 0x1d0c5c080e8841b))))) (q (q (q (q (w 0x83414a8b3304da 0x160c16680890d8a 0xb2c60a80830b0e 0x8362d5825f0e3e) (w 0x3a624d80e902d5 0x5ae2d589f50c8d 0x68a106c25f041a 0x10a407041a388e2)) (q (w 0x38610685ab0e86 0x3412fc2e50961 0x9be22284ae84db 0x2e842e382bd028d) (w 0xcfc0d141478116 0xb9413742bd8116 0xe8c0a382bd0f46 0x224047838f0d8a))) (q (q (w 0x302c38182f9133a 0x7c45be886d0e3e 0x14c60b87410f4a 0x6c0968129023e) (w 0x134410680e1001a 0x8ec1da40e18b56 0x134407083c902d6 0x38607084d1145e)) (q (w 0x1c8201ac1e70069 0x8b437386c7035a 0x51e00b8180825b 0x5ae0e5883b073d) (w 0x16f20c0c9a50849 0x79e04580970122 0x50e0a18afb0671 0x1d52106c417070d)))) (q (q (q (w 0x73e0e781d51752 0x7a116c58510d9 0x196c579808f012a 0x1fc408589d10bd2) (w 0x53c3ae80c50326 0x20d43ca81670e66 0x1fc200fc08b182a 0x1ccc00f83110326)) (q (w 0x20d43ca881502ce 0x113436b401f982a 0x23ac0d581a70ffe 0x5c00f87130e66) (w 0x305407a816302ce 0x7e60a82cf0932 0x1aba01ec1fb0079 0x22c00240c58116))) (q (q (w 0x69e04585c6800b 0x235a137c08b0c61 0x22c31d42bd8116 0xb3604585bc8597) (w 0x2a0a172c08b1465 0x22c06842e98116 0x8ae045822a81a3 0x74a175c08b067d)) (q (w 0x22c3ab41d38116 0x33604580cc85eb 0x21a17cc08b0831 0x22c00040878116) (w 0x1e604580788003 0xb7a111c08b0445 0x62407b408b8116 0x1e007800681ef)))))) (q (w 0x76a007c0f703fd 0x22a423a40f7816a 0x7fe45488b683b7 0x21ba117c8a9045d) (w 0x22e44e842438486 0xb3415e42df8216 0xcfe180854e8633 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6510953098417758832383788683886621),(2,1787947744971800582),(3,869281600038428811),(4,8670793969590283935847),(5,98967590600839),(7,1008893188419813409),(8,98967590600843),(10,810742502202245148),(12,67705232996282978609143839),(14,129754990026866),(15,16107331696),(18,15704932439),(19,4169432573505733533710),(20,14362787926),(21,846764151657414795),(23,34155733405747540530479118),(25,534852967607865303783185719431),(26,8671005642625155195053),(27,123708078825587),(29,36572404367797585294180384),(30,93696215596118192817561625),(32,123159598211216),(34,4464630027627306311705),(35,6789163011584847675527),(37,130568453148416927244681254),(38,12214255649),(40,31133049957870934872547345),(41,249),(42,58337459887358199087628422),(43,1751976678219415627),(47,4169256927621567135761),(50,1008924524231794712),(51,9150449851754554531870),(52,1917106),(54,1085484072456175761),(55,1974497),(56,132503567720617),(57,6641602578040927420431),(58,1085496717980582060),(59,123707273224246),(60,389297484288523703855386854194951345029126),(61,123709487775768),(63,127004197142558),(64,36573216146142265327476761),(66,13577817012495402729561),(67,1072086299564918101250582765585),(69,8376924878735887951176224853385250),(77,123708078547101),(78,1058442681200550027),(82,67706930236360894014677025),(87,111230030553349177599197214),(88,7627097171416228316218063256559649),(89,16174653554),(90,1581239),(91,8892393609601316421777),(92,1917143),(93,554655172533157426116802183201),(94,74961702724744620927254685),(95,8486511167094544711713),(97,105563720744993),(98,14942407690241203429452),(99,708186330525489717430808944659),(100,111229846284081118363385904),(102,8782530966035846037480816169443342),(104,6937411062853300203674309803769890),(106,3837386685927330725902),(107,9150670557277314531480),(108,132506923434160),(109,1679475),(111,1008911880251703329),(112,14429347855),(113,1974445),(114,1116998271174115361),(115,1013393482733314071),(116,111061278883978),(117,1917110),(118,12618117929805699014681),(120,8892389103802531561616),(122,1892466),(123,12953477266),(125,12618117938603604238358),(129,1753174),(130,8670789432451457605655),(132,103371643899063401802555474),(135,16175079569),(137,9150666050926625734753),(144,9150670557277851328681),(145,7158160953350030549130),(147,1080990366688469107),(149,9150670557278186627245),(150,864778000075456545),(151,9150593972439249518625),(152,123709488119953),(156,10588976081697312604185),(158,1008911880117420065),(159,1843354),(160,1008911880116715553),(161,96217938993210),(163,1008913531800895521),(164,131947905556538),(166,131956428898385),(172,72846451394196110498521120),(173,594280740356571452454466150447),(174,67706930164301101020610593),(181,34155733486830477442940945),(182,1597555),(183,1116976274834145337),(186,9150593972440189042721),(187,1008905832937685025),(188,106115221528721),(190,1008889883777048600),(191,4169401058205423108110),(192,1013429227599970449),(194,1116998272918437945),(201,1761394),(204,716157013416091783),(209,36574249231379230812790809),(211,1841990940500246534),(225,8486511185786510819361),(226,58337312412496896512434206),(227,8265109706363072757856),(230,80273610948643),(231,196828017123363),(232,10994736881380184383498),(233,34456525915544701768908806),(235,873790147602374790),(236,873792345753075846),(237,15101165721),(238,124804368777350),(239,299615645461932312132623532057),(240,873791246241448070),(241,9150670557827942711496),(242,7969952810479152873606),(243,1751926095852224527),(244,2039922),(245,8264929567876005888033),(247,1008911880117485601),(248,1286259),(249,810744151738220686),(251,594280740356571468950361866327),(252,11437526317883373985814),(254,5030631862445970836595770831593519),(255,123709622485202),(256,92919940833326),(257,31133418919791599013773329),(258,299616250293804031866558930976),(259,824254950284402785),(260,15200662100674456518688),(261,1035927981531660455),(262,63775006412756441096257561),(263,1049437680969285774),(264,8855148803290908991518),(265,16443531378),(266,12322934004626560901137),(267,4169428079252425007121),(268,826975986466621506997858140230),(269,63774084003459423694700566),(270,864778000343236641),(271,132506923434153),(273,16617317571326145321508789697367990287),(274,1008924524702474336),(275,3914950763908924189811467533164577),(276,1761339),(277,14351814606019314769930),(278,15503089718),(279,136354542592115),(280,72846451614918130630205554),(281,7627097208897392872371151748735037),(282,15975389310328519385120),(283,36574175471427282517884953),(284,12147990642),(286,132506922688573),(287,299616552525263421529146122272),(289,8892195421527541555231),(290,36572404390318332344270870),(292,11806461178467179749408),(293,103371643899066700337438802),(294,1008892088639684641),(295,2454441465010640245104871907622946),(296,54408008319310177917214753),(297,14430134386),(298,8855283929428987805840),(299,702640713217032225),(300,8265010635967497904224),(301,132504104542361),(303,129207717519554),(304,1499250),(308,8782716688776668839248514517295126),(309,113643491678320666228826199),(310,129207717519495),(311,1787984033285242952),(312,4169450585154323169297),(314,16443154546),(315,9150404801458388541468),(316,36574175471417937675730958),(317,864778550032515136),(318,9150296712868308394014),(319,1099002567986659442),(321,13557293195),(322,279794095989347741577211330592),(323,66528104685657),(328,15235440754),(335,1035928528602734689),(342,134705409843314),(343,16443416690),(344,14295916658),(345,16711647346),(347,7121231429258364198942),(349,106394622792077815088644128),(350,1747451636638908488),(351,11289920815357093109778),(352,100067639189650),(353,475417035532276995045563179055),(354,36574175471421786637598734),(357,1837523629186318408),(358,1751918947952836614),(359,14161174642),(360,1292558934397468686),(361,14206428078128464511811598),(362,134704335839346),(364,15704965266),(365,1117019165787865203),(366,972877035583225992),(367,26297162157928485549760538),(368,16443400306),(369,4169256925422543880209),(370,826975986466580972401920114758),(372,15089702383366206349318),(373,15052993577442286829597),(377,103915527168159),(378,1022572930636008767783925579810),(380,18943588268311194510422001581677608983),(382,4169256927072885145631),(383,15436898419),(387,16712040562),(389,15033327712),(390,3914943337173648600563592160485390),(391,16175161532),(392,3800421122590466367502),(393,911198831170329078187952701488),(394,1058451475145834560),(396,247613398103517339262421909510),(397,100616522227758),(399,15839436914),(400,58034195383254618657792033),(401,136355281272947),(408,129206979240051),(410,71032693914591963710505075),(411,1116998822540845208),(412,87421577379898),(415,7626953570371634206016490975977494),(416,8892195431967533416464),(422,1085496718316134569),(425,96768164479022),(426,136355616759923),(427,26296202859679909463449626),(432,16712081601),(433,869298093518168209),(434,10537295986),(447,12618036868312149450837),(448,918844288166740082),(449,13577312604387119996975),(450,869296444452053127),(453,299615645461891783583664103471),(454,10671595670),(455,116561924391106),(456,62676055351319),(457,436896997509955606),(460,13208332681419566800943),(461,8302012232499964952691),(462,15100747921),(464,67706930159792552986853409),(466,15772180650),(467,11437373171306787553299),(468,1117015867252432985),(469,14430060658),(470,1544801199621603384),(472,31133418915257762749530129),(473,9150670557277314367603),(475,12953493618),(476,9150449851753615007760),(478,1116971880478400527),(481,1486246156249423882),(482,36573843362474465589395478),(483,1008911879312097313),(485,14429978688),(488,132506923581487),(489,14429667442),(490,8671005642625087955083),(491,581900130225930512271197724686),(492,8855301933380123099169),(493,67705675727151245697269793),(494,711652310518284321),(495,524949750410647516164849352856),(503,1616854395612930118),(506,16624574865262352122691598),(512,10604183582),(513,10671595655),(514,1085491219483205826),(515,123708548259985),(516,1761437),(517,119311240405195),(518,871584749544235018415329902624),(519,9150296712871999447073),(521,134153304965276),(526,12987052816778924843040),(527,977399330331181209),(529,15101083802),(530,1013429227600052418),(531,968389932053258440),(533,1013429226861772953),(534,1085496717376848066),(540,5866767257255587921948),(541,788217356300206138),(542,132506252402882),(544,8892389116998885998786),(545,2040042),(546,1013426478418247825),(547,1085491219751665858),(548,4317051569790614134802),(549,810744701695393960),(550,123708078497937),(556,132506252230809),(563,106115490021547),(572,58490798614119928183282294438897123358),(575,7121231429258632699934),(576,96722957958226299228446752),(583,1116998272919207993),(590,1597594),(602,1008911880251736097),(605,194621209395299),(613,124806650757288),(616,1917043),(629,26296534923593984359268377),(635,15839289450),(640,1117020816129196200),(641,31133049948863736691679246),(643,945799904360652814),(655,1085496717980704942),(664,1116998270905163831),(691,702645114417717281),(712,95118293155985),(727,224308023345210),(735,1860017436120989718),(736,14315123789751604543522),(737,2312442300355490579888528234397714),(742,34155991619645371098333201),(743,3514655),(745,87421510377614),(748,3547409),(751,34156139337718097458356256),(752,3514649),(753,3547417),(755,3383583),(758,9150593972441799458873),(759,3547423),(763,3186987),(768,9150404794861318774800),(772,34155991687194967395319822),(773,3186995),(775,129758144053387),(777,1080969470195408960),(778,864770297587687439),(782,3547447),(783,31435871654537908059422734),(784,13872496542762075086873),(791,3547457),(794,16174653597),(801,1035908187906162790),(803,1425454),(805,2951812335760220307470),(806,3514703),(810,1080944184179867760),(812,3383639),(813,3449175),(815,3514711),(818,702641815480746012),(823,1116972981198831736),(831,31435871654542306642878486),(834,118208171483271),(836,11142297321521979711530),(845,477896845173195353846318374943),(847,1080969473349263407),(848,29319845686869884500394006),(850,130307900194987),(851,299616552525258930575983132742),(857,11806208973589243494429),(859,3383631),(863,1116976276444995642),(870,99516339667097),(894,31131869222130632009891854),(900,16624574905800796888285198),(924,111229846392185101606518864),(929,80273610948666),(931,864771402066083904),(932,106114684657821),(935,74961665921321318558793817),(937,8265010638717283205166),(941,13208337187767973240879),(945,113643491624268673533354039),(947,299615645461891771489036132384),(952,596758433233301074223644999712),(953,594259279340598519180884525168),(976,1117015867252219962),(1013,15772180654),(1018,1080950778497736734),(1020,1008905284121591904),(1022,100067303481398),(1026,1035926881885814886),(1028,98967590600819),(1045,1080959577744744497),(1046,3383655),(1048,19647258430245742634549270),(1049,132504104575133),(1051,9150621011627119288416),(1052,4464580488031405129753),(1055,3449209),(1058,12885844032),(1060,3383599),(1066,1292586425275514912),(1067,702614872076328991),(1068,87421241942158),(1070,36573843430029008950460454),(1076,11806425149669892284448),(1078,12214755382),(1079,1008911880251637793),(1080,11437526296992653131814),(1081,1062978716488294539),(1082,95669055742111),(1085,132506923630800),(1088,132506923581642),(1089,19647258394216945615552526),(1091,118208171548814),(1092,118208171557017),(1093,113648177709826064551198776),(1094,122114716163302961300955206),(1095,3514721),(1097,3481935),(1099,132506923573449),(1101,3449143),(1105,1008886590141939808),(1106,1581229),(1108,195),(1109,3383607),(1110,36574286084320138514333728),(1112,2810167),(1113,16926990828142991851642902),(1117,26599578080260235488083990),(1120,127243907148985244444270679),(1121,151046518514938761147261861910),(1123,1008893188419747873),(1124,3547439),(1125,106114617548957),(1126,12953444525),(1127,108203325476538537428312111),(1128,9150593984536427307062),(1130,16174817453),(1134,87421711753363),(1136,9150301218122102784120),(1137,118209245339783),(1142,1035913683047817277),(1144,13208413754460270542886),(1145,1950076232918024206),(1146,1771099121151472033814),(1147,9150670557827942449320),(1148,1035914786183626779),(1149,124807523311784),(1150,3481969),(1155,34156139369243293977493518),(1156,972895731307823254),(1164,13872496542762679066649),(1165,6789163014883785252999),(1166,16644915320),(1169,19647258394225192691040270),(1170,10671513742),(1171,1008893738108371040),(1172,8486322025257252348046),(1173,1116976274834137143),(1174,15704768542),(1178,8892393616199057277072),(1179,10671497355),(1180,1117025214175510701),(1181,132506923581610),(1183,16376537323),(1185,100615985438855),(1186,128652524609552),(1191,19647258430258388293386262),(1192,15772164269),(1193,958573),(1195,1933493),(1198,1261651),(1199,679963),(1202,103375628089502813068115986),(1205,892989),(1206,1693488158186602552),(1210,1080943079768596527),(1211,1540287703315832914),(1212,15704653840),(1213,3449191),(1217,864795044385005724),(1219,15704965174),(1220,4169450606598088638534),(1221,12953493680),(1222,12953493657),(1223,1008911879848984609),(1224,1117016417008984216),(1226,1843401),(1227,15839469781),(1230,15772262554),(1232,806231205188165770),(1235,16926990841650492131688462),(1236,1085496718316282025),(1237,29319698144468883111936022),(1239,29319698112917294823981070),(1240,1008889889078911009),(1241,10551974491763392094230),(1242,711654513233231905),(1243,15772434637),(1244,10671595662),(1245,1585329197751697440),(1246,129207784300683),(1247,15705309280),(1249,16926990841650492131721238),(1250,29319698112917294823981078),(1251,1657386792527921249),(1252,26599578080272879938953242),(1253,1585333595798052896),(1255,12953518237),(1256,10551929453568162258970),(1258,1072087206259336866963938205728),(1262,15772303565),(1266,4169279430226541232145),(1268,11437373169657520209951),(1269,36573843362462369485094944),(1271,711654512695975969),(1272,12322934004627232448586),(1274,86865311293455),(1278,12655011418502538395680),(1279,127243907144476693860114454),(1280,299608089085196348100224221206),(1281,1080943079298834479),(1282,1657421977235554384),(1283,8855306451275415355536),(1284,15839273117),(1289,16175161525),(1291,128653329915932),(1295,183624683593798),(1298,12323911287394498347078),(1300,132506923581614),(1301,124526480408516941113393232),(1303,15771885707),(1309,15772000413),(1311,1058457524204880006),(1316,134156190752941),(1320,123616834470152191827386402),(1321,10551929453568162258958),(1323,14094327955),(1327,12987052816778589241376),(1331,716158662683549838),(1337,134703127953589),(1338,129755325628597),(1339,100615985504398),(1343,711654513232846881),(1344,869290946491195534),(1346,16376488141),(1347,819754099772031030),(1349,1040428282691068039),(1350,1085463728873529489),(1351,14094532747),(1352,1085463728604979342),(1355,3579064711052293046286),(1356,106114684625049),(1357,106114214731921),(1359,106115020071065),(1365,1008923974476701785),(1366,136355885244596),(1367,15705358438),(1370,1008921229120831632),(1372,14429708435),(1374,7158124910807975280774),(1376,11806208973588706598929),(1378,968361341193633816),(1382,13557293213),(1383,8486511180284925698087),(1387,86871082655759),(1388,1504258906229702670),(1389,1657386792259026961),(1395,1080950782457413659),(1397,1945617167941189646),(1398,34155991790804699544371238),(1401,1080990361923018823),(1403,98967590600762),(1404,96217938968711),(1405,96217938993287),(1406,10671562899),(1408,1035914781552861214),(1409,810742502202261534),(1411,864790096045736000),(1413,1035945574924869696),(1415,711654509541597217),(1416,1117025214175502509),(1418,1585329197751664672),(1419,702614872076328985),(1420,8892141388778314014750),(1421,1116976276981882938),(1422,132506923630768),(1424,788217355763310608),(1427,31133418919791602235080726),(1428,53199082445646305766228104),(1430,6789199049178161004692),(1431,1302675),(1433,792729753027223687),(1438,96768768532615),(1439,8892141388779454971934),(1440,15771869323),(1445,134156593750204),(1447,72543260834744847966658703),(1448,74959009283906837427200087),(1449,87421443252359),(1450,1117015867252736089),(1454,15705047104),(1455,36573843430029010091311142),(1456,131955691233424),(1460,7121294485151041167390),(1461,1080963972637270070),(1463,1288055334031802390),(1466,1288055334098952214),(1469,12322888965331752443921),(1470,86871888846983),(1471,810742502202146832),(1472,15906463915),(1473,96768768458791),(1474,702645114417979425),(1476,100615985537171),(1481,100615985512601),(1483,1116991675178483832),(1487,13872496542763753201720),(1491,13208413754460270772262),(1493,12953428113),(1494,12282224787),(1496,98967590600851),(1501,1008893188151312417),(1504,1288047087694561297),(1505,4543737650481146651058823999266847),(1508,9150620988537844391975),(1510,34155733486820580227538966),(1511,1008893184392421391),(1517,106115489980561),(1518,9150688561780017922200),(1520,1085463728806281351),(1522,34155733468806181718056982),(1523,16443416730),(1524,1515701),(1526,96217939001489),(1527,326709291443578763060133405436107263696928),(1529,1504255606821888014),(1535,47153715432770366409023521),(1537,10604142622),(1538,9664618512),(1539,1085496718316142761),(1541,10201489432),(1543,74962256266689966742110352),(1544,1117010365533331514),(1545,15435980902),(1546,16107069552),(1547,16643981427),(1553,106114617516185),(1558,34155991687204313848086545),(1561,8486367051903113371681),(1564,702645109116059681),(1565,8855121781696299016225),(1566,15975173134247602159645),(1569,65289816381322892860866696),(1572,1945617168410738705),(1575,5387097863744825712655),(1576,132506923376816),(1577,8486322008206566809616),(1578,1085466478122246202),(1582,8855473083357954695207),(1584,4169432570757491458065),(1585,72542633375177580191539238),(1586,8855446047466539458593),(1589,36572035396880715940618265),(1590,87421241925678),(1592,1504246260704862239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bda050c0a11521 0x6dc0d787ff089a 0x1f0c39987dd07b2 0x19644ae845086a3) (w 0x8403c436d8c4e 0x197c09b80c708a6 0x27a430d85e10b9e 0x96c113402181fa)) (q (w 0x12945dd8833153e 0x232c6118b7e80f3 0xfdc28340c7953e 0x76645481d8826f) (w 0x14ba113c46510a9 0x2bcc076425b8d1e 0x8ec307436f8dee 0xc1407e89c28477))) (q (q (w 0xa3c146886e86e3 0x7ae14a81ea851f 0xa3c4f7869b08fd 0xa3e61183690532) (w 0xb7608f804305b9 0x29fa1b9c8570e3d 0x8e419b437583e2 0x10e21bac37514fe)) (q (w 0xdde5c286851572 0xcde4e78be9066d 0x14c0de837506ee 0x1bba032c4a500ca) (w 0xac0e3437580f6 0x1940b08349033a 0x6e411286ce8057 0x1941ba802b0e16)))) (q (q (q (w 0x71e11483388057 0x8a43a142258d0a 0x8940ce812506ef 0x1c0a092c9370d0a) (w 0x1c4a112c6c50372 0x285a1c3c6d70372 0x109420583ab066a 0x12c429684b316c2)) (q (w 0xdd409282250056 0xcd44a2438980ca 0x1094259840b0756 0xe240dc84b108e6) (w 0xdd409282250056 0x10f41c3422580ca 0xac0328375044a 0x6e4383402b824a))) (q (q (w 0x1941ba802b0d96 0x1b2a015c409024a 0x602092c725035a 0x4c20c0c4b10e4a) (w 0x3c0c081a50e0e 0xac03283750812 0x2f41cd83b68303 0x12c4259847b016a)) (q (w 0x6044da8bbb024a 0xae03283750056 0xac032c47d0961 0x2c0c0d587f8824b) (w 0xc5c5d58015802a 0x5e420481250056 0x1d44d482fe82f3 0x5e454d80148303))))) (q (q (q (q (w 0x263420481250056 0x6439241798056 0x660068013002e 0x5e44638a9f0055) (w 0x11c00541ad824a 0xf6a023c11f070a 0x231c0158115000e 0x2da2003c12502f2)) (q (w 0x231c1a283171786 0x5940b183da822b 0x45402a4163918e 0xac1a28047000e) (w 0x6b40928179118e 0xc4484838e800f 0x1f420f81450092 0x61c0b1811f008e))) (q (q (w 0x231c01580070306 0x6b409281790032 0xa8403c87f8800f 0xf6a00cc2a7118e) (w 0x2a64008c00b0022 0xac00380ef0032 0x6b40928179118e 0x231c0d680190e92)) (q (w 0x1e8a003c12502f2 0x95200cc1250452 0x1c1b38369062e 0x231c1a48019051e) (w 0x1e015812502f2 0x2ec454c83171659 0x273c48d401981ba 0x1ac05583850016)))) (q (q (q (w 0x2294018c889110e 0x11e0158007131a 0x11c4668c231011 0x11e015898d0326) (w 0x1a145d5801906ed 0x1ac08d898d008e 0xac0038889110e 0x661798466800f)) (q (w 0x27c09e81290719 0x1fea015c065000e 0x11e3df86d30396 0xae094802b0341) (w 0x1344003826d131d 0x4a40d0802b013e 0x102425a402b8326 0x15601584b3000e))) (q (q (w 0x21ba035cc330ff5 0xac003812d00ca 0x10c09880de80f3 0xac006800700f2) (w 0x1c098812c80f3 0x1f6032802b001a 0x7ec14080e10c11 0x88459986470796)) (q (w 0x1340ba831d09d2 0xfac2c381930af2 0x160c035814b05ba 0x21bc06f8079023e) (w 0x154003802b00fa 0x514079806d06a2 0x12d406f8079023e 0x1c015807d10de)))))) (q (q (q (q (q (w 0xeaa03cc055001a 0x1e423b840b03e2 0x15403e80df096a 0x1262015c0070056) (w 0xce202ac02b038e 0x154129802b0b56 0x6ec562819c80f3 0x1f655c802b0cca)) (q (w 0x1f444489370acd 0x6e449b86c680fb 0x1c143a3888900f6 0x2ae4015800700fa) (w 0x26541ef84b28057 0x108403c802b1112 0x191a015c05506f6 0x6a438f4055951a))) (q (q (w 0x103c3e340798e06 0x1f614e864680f7 0x64c0f885ab0281 0x2112015c02b000e) (w 0x1e60f885ab00f2 0x1e003802b0326 0x3da015c36505b1 0xf0a055c06915fa)) (q (w 0xaa06ec0050c82 0x25b2077c4d1016a 0x295c16c40f385ee 0x196c228841700d2) (w 0x3bc38889b30bd2 0x2e43f7810b0f56 0x2ac39880b50f26 0x11940f4881e8157)))) (q (q (q (w 0x134405c87ef0156 0x186c32f80fa8157 0xad407a82ed1026 0x207c182806909a2) (w 0x2ac37a87ef0202 0x110c05c80b50f26 0x2e626883b68157 0x841b88223134d)) (q (w 0x1e9402281a3060a 0xc2c4368c030e82 0xfac3b840218b56 0x45617c89aa81df) (w 0x114208dc5bf0411 0x20fc44d865b067e 0x2d41468034823f 0x465d88010806b))) (q (q (w 0x49613a834b1695 0x412094c29d016d 0xa2c1dc41058216 0x25e2096c35d06b6) (w 0x2f02098caaf0762 0x19e20a2c3f9044e 0xb2a0b1c4bb034e 0x179c5e0416588da)) (q (w 0x40a0bcc6270d8a 0x68e08581878326 0x69e31a82390995 0x24fa0d4c635160d) (w 0xd54628838f17ce 0x3c40208322835b 0x284c57b40418a36 0x1041a680e301e3))))) (q (q (q (q (w 0x301c57b41b98b56 0x6ee0718a1318aa 0x297a0dcc5ab0372 0xfdc3168001111e) (w 0x19c404a88f28003 0x5444dd822b059a 0xbaa04ac17302a6 0x54635089c508de)) (q (w 0x26bc1e0846f02c9 0x544115808f0c96 0xa2452885c1012a 0x9241af833d0676) (w 0x7c43818001011f 0x14142c28783030a 0xfdc3d887410f4a 0x16ac0dc87ad0f46))) (q (q (w 0x3341df8aea812b 0x6244fa828107ae 0x3361fb87410f4a 0x3d4422809501e9) (w 0x12040dd8178812b 0x305c08187830216 0x5462d585850b06 0x2804022895f06e1)) (q (w 0x42c1ce86bf0dca 0x61408582e30d8a 0x40c2d587ad0f06 0x16140a88c170b06) (w 0x3d442280f5012a 0x6240878242812b 0x2540c48078821f 0x107415d409581ea)))) (q (q (q (w 0x131426389c682a3 0x3d404a84d082a7 0x20ac1ce86f682cb 0x2a5a0b9c6470502) (w 0x1b143d0808907f2 0xa7c10380a10b0e 0x16ac3d887a30f06 0x146c514850f077e)) (q (w 0x286268816505fe 0x1b45be81e5069d 0x3640d6830f126a 0x5e645483b30a36) (w 0xa74362808917e5 0x189c35b81f102f2 0x6243d887a30902 0x8ec05080e3136e))) (q (q (w 0x146c28783bf1452 0x13442d5816505fe 0x49c06686468143 0x23a066c7ad05fe) (w 0x40668783030a 0x14141fb81f10e06 0x1eb43a087a5182e 0x5aa047c1650142)) (q (w 0x16ac04740a18516 0xd3a047c4d10616 0x284c18789831272 0x39c5c08268819b) (w 0x244de886d01d2 0x222c11f86ad0c8e 0x7c42d582ff02de 0x3054274818909a2))))))) (q (q (q (q (q (q (w 0x16dc2b085b91826 0x5c42ec80ac8013 0x2b6c13880890d32 0x113436283fb0516) (w 0xccc2dc85170012 0x16ac0b681f10e06 0x266098c1509d2 0x23f45cf80850b2d)) (q (w 0xd6c314862b107e 0x21c624408589d2 0x113432381730d8a 0x6140b78309024e) (w 0x30542748009010a 0x5b43d28741019a 0x13442d581f11826 0x260478165182e))) (q (q (w 0x2112043c297160d 0x48411840098012 0x16e411985b6811f 0x111425940ad8666) (w 0x5ae00482608243 0xfdc0bf818f1355 0xb5424c417188ca 0x92403483330b6e)) (q (w 0x42c232836d0902 0x2674216844682e7 0x1e8c24c80eb0562 0x40c3d8849d02e6) (w 0x25741e241738f06 0x1b120bcc10b08ca 0xe04372840700a2 0x3ac20b899d0102)))) (q (q (q (w 0x13a40bc87a30932 0x1e0c0c281730f5a 0x1ea40c9810302d6 0x127400481650f62) (w 0x31441c04051829e 0xab428f4081933a 0x5ce28d893f0b72 0x23e4389839702e1)) (q (w 0x68c4a741798312 0x220a0bfc2770e02 0x9cc14b829d00e6 0xb640408173020a) (w 0xf4c31a83650206 0x12740c484990472 0x200c44989f080e7 0x1b6c22a839d0cba))) (q (q (w 0x42c37d805f072e 0x2064411879909d6 0x2dac52f405f877e 0x196431786670492) (w 0x63e232824b0cc2 0x41412280770f19 0x40c02f818f05b2 0x126c1e98365082e)) (q (w 0x5ac0bf849900e6 0x1440aa832d0652 0x240b28189029e 0x17e1fe8c2c80a3) (w 0x1fec379844d0da5 0x21ec1d781e280e7 0xa740ac417f8a36 0x6b64618830831f))))) (q (q (q (q (w 0x101455a8173092d 0xc7c62880d9016e 0xc4408141b98a36 0x59440c80090326) (w 0x191a0e3c16b0f32 0x2641de81e58252 0x247428d831f038e 0x3320e3c0091152)) (q (w 0x1e4407d878d00ee 0x17a432d8481020a 0x179c31381930206 0x81e07581650012) (w 0x24104c105030d 0x88c0d189868447 0x240e382070322 0x8620e3c16b00a2))) (q (q (w 0x200c0a8839307ee 0x14c43008431073a 0x6b410a82df1392 0x1ec44118799072e) (w 0x5ac0b2880f1032 0x199c2f58893038e 0x81e02881910bce 0x119407d8b151029)) (q (w 0x1e342f681ac8447 0x113409642258f46 0x1e443ca86e3015a 0x16bc1648a50815b) (w 0xd5c1af87a50f5a 0x2b41808249035a 0x81c11182250272 0x23f43138667039e)))) (q (q (q (w 0x179c41f865b12f6 0x4140c885e90bd6 0x1440b281930206 0x71c00488a902d6) (w 0xd5c08140ad8a0a 0x261c0c982b50602 0x5ac056891d00d2 0x372028c00900a2)) (q (w 0x2b641f483cd00c2 0x2b6004819280c3 0x21a06ec31f088d 0x20424c81730c6a) (w 0x55438287b5024a 0x61a043c79b029e 0x6442f4865b01f6 0x1f1c043816b0412))) (q (q (w 0x1ee400481650f7e 0x2c2c0b8408780a2 0x2712096c1930206 0x40a09cc46505f2) (w 0x184c0968139015a 0x1d1400480870f86 0x5943df87c70f36 0x332043c0510f72)) (q (w 0x1ed40478a130352 0x21c004805102ca 0x4b60a78422815b 0x11ac45d416b8f6a) (w 0x1b1c1ce86e701fe 0x40c585816b13ca 0x5943e380090326 0x14405687c3010e)))))) (q (q (q (q (q (w 0x1b92004c05116ba 0x1e7c3628051889a 0x87c18f806c810f 0x196c4b240ad8a36) (w 0xba403086570c92 0xe5c0c5818d02ae 0x2b3a030c0070206 0x52c04c861f023a)) (q (w 0x9cc14a82210c8e 0x117420b84990066 0x37c021845308aa 0x624035839710de) (w 0x302019c0070206 0x2dbc041864703d6 0xcc33085ef032e 0x62443780df0086))) (q (q (w 0x40c13081048067 0x158405840c1800e 0x145c41f868f0b66 0xf8c4c486490d6e) (w 0x14bc4a980b081ff 0x197432c88fd0d46 0xefc24b841708aa 0x30401983eb01fe)) (q (w 0x1c081839700c2 0x16b43a8817500d6 0x2d041d0801b0f46 0x2b43ff883706ca) (w 0x30c11c8a3b0ff2 0x1e44df814710de 0x59400481b70312 0x2a1415689b68037)))) (q (q (q (w 0x2d841c781ff0067 0x25e425989950962 0x3fa030c0791152 0x13a41cb8497077e) (w 0xd441f5807b0562 0x40c259839d0242 0x43c030806b800e 0x6c454807300f2)) (q (w 0x6cc0d781b70312 0x2c1a00dc1650012 0x1ed431a8239015a 0x1a4404588c080c3) (w 0x1a9a039c4650d1e 0x16e42b0817b12ba 0x2ec00381030b66 0xc4c29782730a2e))) (q (q (w 0x1f0c30984e900e6 0x2d043a3804300c2 0x1e45ae831506ca 0x1efc10e87451616) (w 0x62443780df02ca 0x6c3e387b908ca 0x10e00480070206 0x96a019c03313b9)) (q (w 0x10bc18f82f50a2e 0xfac22e8033071e 0x2d7425989950962 0x43c3e184e900f2) (w 0x1d143da80070206 0x6c0b287bf0f8e 0x2602181890012 0x19041f3839504dd))))) (q (q (q (q (w 0xbc2f583c31126 0x14c004401b832a 0x248c4b589068087 0x26dc49a40618502) (w 0x4b41b8407b8a36 0x1ec411786e5008a 0x160c08185ab0f3e 0x14c07a80b510da)) (q (w 0xa644c6844a8163 0xc2a05dcc23119a 0x160c08140c18162 0x2ec60240c38216) (w 0x1e840a280211816 0x62405a85830206 0x6ec60240218f62 0x2ee268814907f2))) (q (q (w 0xefc15e805701d1 0x12ac1f284a1093e 0x224c33389cb0176 0x2dd44fa85eb0bce) (w 0x16a438180210c8e 0x16ac3d287b103e2 0x2c40c480c10186 0x15e05589be8043)) (q (w 0x1ae2010c02101e9 0x14c01040ab818e 0x8607a80b510da 0xa6414681770021) (w 0x112a058c36b0526 0x2a7c61180110532 0x7c41b940119196 0x840c485ab0f46)))) (q (q (q (w 0x8bc0d28c0a8183 0x30401081f10e06 0x1042010c0530b56 0x15a060c4b3132a) (w 0xcbc38440c38b5a 0x40c085818d065a 0xcac16840c7800e 0x26406fc3f5032e)) (q (w 0x8601080f481d3 0x208a07fcc231009 0x2ab42db410f81f6 0x1bec1a48499153e) (w 0x83424c411d8e2e 0x16da08ec819023a 0x51624c834905c2 0x14c010811d02f2))) (q (q (w 0x2b9a08ec103029e 0x6240c9811d028a 0x4760aa85ab029e 0x5160a781450e15) (w 0x4762d58155023a 0x2c5450f843705c9 0x5441fb83970726 0x14140108819101e)) (q (w 0x40c02982230206 0x43c40a41478042 0x196c4498667028e 0x27442f485eb0bce) (w 0x840c981030216 0x964555410f80a6 0x8541cb86cf1176 0x42c4e885eb1126)))))))) (q (q (q (q (q (q (q (w 0x1ffc40181930206 0x14c010810f0ff6 0x40c5b58138821f 0x1cf43c681930f32) (w 0x14c08e810f0f22 0x30c01080b50b56 0x4760ea8162821f 0x206432d86670445)) (q (w 0x294c37e85e90bce 0x14c0c981030132 0x16ac19781a3065a 0x1fec5e786fc8133) (w 0xcb419781a30132 0x68a04cc5ab0312 0x88c5e441398b56 0x199c2f4865b01d2))) (q (q (w 0x8a408181910bce 0x4720a3c0530c8e 0x1364049808d0572 0x2b3c41b80df05e2) (w 0x51c2d587fb0ffe 0x6442f4889b12f6 0x141405a80990272 0x8408786470186)) (q (w 0x4145f2408d80a6 0x1e540c9810311a2 0x16ac029808d0f1a 0x30c05a810f0c8e) (w 0x26605588c6811b 0xd242258317001d 0xa645ed80b11316 0x62401a80990157)))) (q (q (q (w 0x6c40da80210186 0xd8c4024099811a 0xd242c886cd0163 0x1bf462980bf11f2) (w 0x6d404c8647018e 0x40c08580210312 0x53c05a804d000e 0xcbc196808d031a)) (q (w 0x2662d58155028a 0x2ac5dd8011118d 0x2ae0108189006a 0x6246298ad701bd) (w 0x1c081810b0042 0x191c04c80b5009a 0x2340da80c30156 0xedc51d80b0818f))) (q (q (w 0x62405f870f0692 0x7ec07440b18042 0x42c0d580c70162 0x2d402680070206) (w 0x16ac05586470132 0x37a058c0c3011a 0x191c0588acf179e 0x13408580990156)) (q (w 0x30c04680070206 0x2360108189016a 0xb6a04cc349061d 0x412058c0b506c2) (w 0x2fe0c98103016a 0x4a40408b7d0151 0xc7c4548873041e 0xc3c04c8b1d0686))))) (q (q (q (q (w 0x4ac14d81890a36 0x16ac040c0530042 0x132a04cc08d0186 0xa9c15088fb003a) (w 0x16ac28d8a290372 0x23406180990fd6 0x24fc109807a803b 0x146c18f829b0252)) (q (w 0xbbc16381d2811b 0x1640fd809305e2 0x1d0c0248c4280b3 0x115c2148421071e) (w 0x3844de8137136e 0x1b943cf82ff03e2 0x14c3d887ad046e 0x3e43d180210f52))) (q (q (w 0x743c1810b0206 0x12600e8391016a 0x17ac1df88fd0e71 0xb6c0708195005e) (w 0x13a43d180b505fe 0x14c3d880210f52 0x1e845934093803a 0x12404981930206)) (q (w 0x1ea43d687a30292 0x12600e80530042 0xedc16082cf14ad 0x124049c4d100d2) (w 0x13c6214049816a 0x10a42108a03071e 0x36c09b8609083e 0x1e7c0f880e10292)))) (q (q (q (w 0x1ec43d684e90f46 0x12432381fb00a6 0x40c07c80210f52 0x1e0c07e86e50216) (w 0x741c8801d016a 0x64402c8194809f 0x6a02cc5ef0c3a 0xbc21b83cf00c6)) (q (w 0x27d45e68be505a6 0x624282804f0292 0x7ec3d687a30f4a 0x2d43c180490c8e) (w 0x24c010801d0f52 0x2ac323401b816a 0xe5c32e889318e2 0x843d4814901f6))) (q (q (w 0x40c08580530f62 0x6c05a8783000e 0xb02017c01d0f46 0xbc03480b906ca) (w 0x2d400d837303e2 0x6e00e87a30312 0xa6c03d8a9b11ed 0x14c17f851b1452)) (q (w 0x3f43728391005f 0x6c05a87830042 0xfac54b4049803a 0xa6c07083bf01b2) (w 0x28a405888811636 0x14c3d182ff005e 0x7400d8081005f 0xc15f404f8042)))))) (q (q (q (q (q (w 0x17dc30582f103a2 0xc0c2f485c11136 0x2dd4169824105f6 0x7ec4fa88f51166) (w 0x124017804f0c8e 0x1ea43a087a50312 0x1ec405a87830042 0x141400d801d00a6)) (q (w 0x34c16385c28007 0x7e417882ef0482 0x1874132826316de 0x3ec33088c90bde) (w 0x7c432381fb13ea 0xdcc1ee80110216 0x62400180070206 0x843d487410f4a))) (q (q (w 0x1ec43d180b50f06 0x2e0a001c01d00a6 0x65417886470106 0x19842f7861d00b2) (w 0x1ea409880fb0556 0x6c02987b10f46 0x40c0858069056a 0x8400184d10326)) (q (w 0x4605a801d0f06 0x1344008802b06e5 0x2d400e87a30006 0x19408140038312) (w 0x1e0c001810b01ce 0x4b40c84011816a 0x302c18289ff0bd2 0x1e0c3cf8003045e)))) (q (q (q (w 0x4402987b1016a 0x224186898a8037 0x113461186c515ee 0x843d4879f0006) (w 0xae1d680ec803b 0x1b94608802f860a 0x74024c1030f62 0xd40c98103072e)) (q (w 0x2d43c180210f52 0x280a00ec0530f62 0x7ec47a8c6b00a2 0x4400d801d0c8e) (w 0x1eb402987b109d2 0x2d43cf87a90f06 0x8a4008c0030042 0x2d41db80bc8037))) (q (q (w 0x22a4027c053003b 0x22a409640518006 0x86c4ee40598006 0x113425880c108ba) (w 0x40c02c80031152 0x442d580bf0036 0x18e285827e80b3 0xac454784971342)) (q (w 0x26545ee84930b66 0x1964c884230962 0x6c02880590312 0x22a400885ab00a6) (w 0x38428340118006 0x12bc058842707d6 0x5b444b83b31102 0xc01082ff01b6))))) (q (q (q (q (w 0x37200dc0530022 0x11640c9851b01ae 0x6c02980110006 0xdf41bc88808037) (w 0x192008c0110036 0x14c0c4844d003a 0xc0088007006e 0x26d4019842a8037)) (q (w 0xdc00d84b1009e 0xe00180110312 0x463d482170d89 0x2d407588a90005) (w 0x262c038844a8007 0x6e514829b06d6 0x862010c0031805 0xfdc4dd839702a6))) (q (q (w 0x1bda027c46308be 0x14600f865515f6 0x191c00880310205 0x26344048c231536) (w 0x305c4a882371816 0x14c2d58c13182a 0x6a008c30b0042 0xbfc008801b81c6)) (q (w 0x640f688748023 0xc60518a808033 0xce202ccafb0cdd 0x302a038c19d15f2) (w 0x11442a586210286 0x1c62d5807101f2 0xf9450183bf0191 0x68419c8083013e)))) (q (q (q (w 0xce424c4081833a 0x152c3108c0b022e 0x20407c8451082e 0x20fc03886470032) (w 0x19a435b865911fa 0x2ec58a86670cd6 0x16ac60a8c170752 0x160c08185770042)) (q (w 0x2d2a00cc30b0022 0x6c47d84cb14e6 0x4400c80e31352 0x238c19c401189a2) (w 0x71200ccab90876 0x119408a401b806a 0x1c640c981031602 0x1fd403f872f0e3e))) (q (q (w 0x4439484010006 0x23ec5a540718006 0x1d40dc8213054e 0x1c403ac0b3011a) (w 0x308c3a940718022 0x1194045826a8103 0x22e4c680fe8113 0x4d417680cb0891)) (q (w 0x1884182808d886a 0x24e37981090202 0x20fc0e780890116 0x178c30e8659105a) (w 0x2c5433886670cd2 0x1b5a04cc465016a 0x2be401c82030062 0x205402886550202))))))) (q (q (q (q (q (q (w 0xf5401a8099003e 0xa0a01cc465016a 0x273c48d81e1147e 0x281a04ccafd062e) (w 0x20145d58a4901e6 0x24c232898d0132 0x20b441f81cf0112 0x19a42f1861d0cb2)) (q (w 0x2d458a86710cce 0xf2044c03908ca 0xdbc37b86610c3a 0x53449b865516a6) (w 0x1d7440a8af3022a 0x191c044801f0f5a 0x64c08184650072 0x16201cc01100e2))) (q (q (w 0x2a6c3a7405987aa 0x191c10b86db1756 0x2d544c68afd00b2 0x64c0818397022a) (w 0x20643b2882307ee 0x1c405a80390f62 0x97404040398022 0x2eac54d87f880e3)) (q (w 0x2d44c6807103ee 0x1bbc555802e80e3 0x64c081839700e2 0x1ffc3fd8803106e) (w 0x3d402980110072 0x4600880750022 0x1952017c0031259 0xfdc5a98039926e)))) (q (q (q (w 0x3dc0344081829a 0x46008802f165e 0x21b2017c0b50ff9 0x2342034c011016a) (w 0x40c1cb811503d2 0x1e3439e87830326 0x1a407a80b50f22 0x2d4008878d16d6)) (q (w 0x23ec53a8a8680d3 0x1d40178a290302 0xc38e88d50a36 0x261c0088069016a) (w 0xe92008c0b50022 0x5c006801303b2 0x1e7c0618011001b 0xe5c08a40138022))) (q (q (w 0x4040468918802f 0x4243798819060a 0x20b441f81cf002e 0x19a42f1861d0cb2) (w 0x2d5425686710cce 0x300c03f402f8206 0x191c4c6801a80d3 0x1af40c98103042e)) (q (w 0xc3978725089a 0x6c0c980648037 0x1ccc3928021003a 0x6e05a80eb0006) (w 0xb6c00ec8a904bd 0x18c24b4065816a 0xe3c5ee8997087e 0x59c01982c10856))))) (q (q (q (q (w 0xedc25889950846 0x7403fc0b51152 0x4c032801b003b 0x22602980b501d6) (w 0xf601e84e90ded 0x191a046c4e906dd 0xffc0f140938532 0x146c2588897085a)) (q (w 0x4c05a80eb0133 0x22602988a90112 0x82a01bc03701e9 0x29c32340a984ba) (w 0x2ae14b8646814f 0x191a051c0a30c8d 0x24a432340b184ce 0x2e655e86468167))) (q (q (w 0x191a05dcafb0c8d 0x2cfc32340bd9622 0x3062258646817f 0x191a063cb210c8d) (w 0x2d3c32340c9967a 0x34e12e87ea8197 0x191a04ec09d0c8d 0x2a2c32340dd97b6)) (q (w 0x39e5f6864681bf 0x191a074c1f30c8d 0x1ff432340ed9846 0x3f65f0864681e7) (w 0x191a07fc2b70c8d 0x294323410587aa 0x42e23c8646814b 0x602087c1270c8d)))) (q (q (q (w 0x2be4323412784ba 0xd601a86468253 0x6e2095c34d0c8d 0x974020412d84ba) (w 0x4c60c786468083 0x191a02cc0590c8d 0x14432340318062 0x6600c864680a3)) (q (w 0x40a045c08b0c8d 0xfbc1274135800e 0x3fc0fd875b10ba 0x91c504800f13de) (w 0x1cc4e385350a2e 0x1cac38c8b010fea 0x13a409a84650a0a 0x8439787370e66))) (q (q (w 0x8600980030e52 0x5407f81270159 0x28244ab800f13de 0x1c9400980e30a36) (w 0x14c01080030e52 0x3e001871f0186 0xda454c834704a1 0xd0c0604015931a)) (q (w 0x37404981d70402 0x2812010c0e70062 0x73427480c100e6 0x2ec4c6807100a2) (w 0x4cc57e805901da 0x840a680b5020a 0x932018c035001a 0xc40454051866e)))))) (q (q (q (q (q (w 0xd409a802100a2 0x3400380b505b6 0x1952010c00f0026 0x2bf45a9866f119e) (w 0x2045154031926e 0x19bc32a874f105a 0x2d4c54d80710062 0x2eac49b8afd131a)) (q (w 0xb3c0b384988063 0xa941db800a806b 0x27c0d0802d1652 0x24dc19b803517fe) (w 0x2c5c605400b9756 0x7f400585ab03e2 0x4d400380b50062 0x19ba005c00f0026))) (q (q (w 0xb6627865504f2 0x5404182730a05 0x45c20181a1002b 0x7ec09a8397005a) (w 0x540cf402d95fa 0xb41e48169159a 0x5340ad8051026a 0x4c09a80b50016)) (q (w 0x190a005c021001e 0x5649b8afd16a6 0x1bcc0de83370e1d 0xd2409d81828043) (w 0x1c3c0b089cf071a 0x8400a86d30382 0x3c009800b0ff6 0x13dc16d80748017)))) (q (q (q (w 0x4c00380b50a36 0x2e029800b0a0a 0x4d459780f70049 0x2e009800f0016) (w 0x1d0a007c00300d2 0x6f46058afd16a6 0x7c418582570e06 0x3d40098a2f0b56)) (q (w 0x15a007c00f0016 0x2a007c00f0b52 0x42005c00f01ea 0x2d4005804d0f12) (w 0x2c04c801a8017 0x3e029800300d2 0x3c005806500fd 0x2c01b8089000e))) (q (q (w 0x2d407588a900a6 0x3c00e871c801f 0x16ac00580b50006 0x261c00780b50f06) (w 0xe02980b5001e 0x129c09a837f01a1 0x1adc32c888f162a 0x13a42cb86a30d56)) (q (w 0x11940c987268017 0x1ccc60187f50016 0x1cbc39b87290e32 0xb9c001800900ce) (w 0xc0048c028017 0x49405f8158801f 0x49458c80b68023 0x1ca43928b0f10de))))) (q (q (q (q (w 0xa2009c51b0e42 0x1ca409881930216 0x4c240862d111e 0x2c007851b063e) (w 0x2439b872105ce 0xe6401440158006 0x541e881930972 0x4c2408627105a)) (q (w 0x146c39082e7063e 0x1cdc397800b001e 0x682005c0030012 0x189c1af82730192) (w 0x7d413983528027 0x6e0018844802b 0x2d4c00ec33901cd 0x21a402f8c0b180a))) (q (q (w 0x1c0c0a08001046e 0x1ea43d684e903e2 0xc0400187a50f46 0x2c28285ab0036) (w 0x3845f94021982e 0x4c431386c50d6e 0xefc3d187b10902 0xf4416d80071102)) (q (w 0x8400d82e705fe 0x64c3d040218b56 0xb9c0c2879b0ece 0x1eda012c7b10006) (w 0x184c14380170326 0x1e6c3a287bf0f72 0x44405c402d8006 0x1b140518c6d16a6)))) (q (q (q (w 0x13a40ef805f0dca 0xd7a018c7a90292 0x18bc30e8871002a 0x1d8c4f586ad064a) (w 0xb9c0c9802908ca 0xb3c24c40158602 0x5401a80c6806f 0x14618084e900be)) (q (w 0x26e43388c3d0e1d 0x2c0108193081a 0xd4321405787ee 0xc40288057014e) (w 0x34010802d0602 0xc600582e7020a 0x14605c8927006d 0x15e0a68c2d0d9d))) (q (q (w 0x1f9c3778b550055 0x28c5a980508057 0x1f9c1cb80570056 0xc43fd88370326) (w 0x414006802d0602 0xc6005802105ce 0x2d4c04686590025 0x64c0148017029a)) (q (w 0x19540538015050e 0x1ffc3ae801f102a 0xb418080310f5a 0x2c17381050042) (w 0x7bc08b83208027 0xc544dc80350342 0x2e200ac0030f72 0x5f405d8afd014a))))))))) (q (q (q (q (q (q (q (w 0x572018c0030392 0x228c088819d18da 0x20dc1cb802b0176 0xc0401887fb0ffe) (w 0x4c0038135002a 0xb9c08280210006 0x19ba009c00d0016 0x41400ac8e1006e)) (q (w 0x4c173800b0042 0x128435b82e48057 0x1b6c35980a10c4e 0x118c4dc8b530e2e) (w 0xbc1cb801708be 0xac05381930052 0x1d9400187c70a0a 0x208c40183f7101e))) (q (q (w 0xb9c00580211032 0xa2015c0130f62 0x12b4017c193009e 0x18b435b88fd111e) (w 0xa2c56086270c56 0x2d4c4dc86db0e2e 0xac4958015014e 0xb9c08280210a0a)) (q (w 0xc3e387b10016 0x208c40183f71032 0x28c4dc402b8026 0x4c015812f01ca) (w 0xa12009c00b0006 0x7ec01286890656 0x21a431388490502 0xfdc0c9840c804b)))) (q (q (q (w 0x21a4316888f004a 0xdba015c0130042 0x2d4c40a803d1162 0xe5c00b885d029a) (w 0x195414381930052 0x7c3ae87ad0602 0x28bc1738c5d102a 0xb4180800b0056)) (q (w 0x1ffa015c0130042 0xc0401587fb004a 0x960098021005a 0x28941d380050c81) (w 0x1a041f7861d0c9a 0x23c402e80970d06 0x13a40fd8aed01aa 0x1ee43e186131616))) (q (q (w 0xc3cd87450f7e 0xae1928870800b 0xb623283010715 0x28bc1b281990c85) (w 0xc02381c302c2 0x58451787728063 0xb400f8c650dae 0x72c0e4817d0062)) (q (w 0x1c09a80050016 0x14140108013004a 0x11842348318805b 0x41c086809107de) (w 0x19fc30f875b10ba 0x2b3c41b8281072e 0x1d443fb87fb0ffe 0x4d40028301005a))))) (q (q (q (q (w 0x14141738025000e 0xbc58a40058026 0x275432786710d32 0x20643d8850505ce) (w 0xc3e388230502 0x28bc0cc866e804b 0x5f40418a6702c2 0x4bc07281c90a06)) (q (w 0xfdc1408025026a 0x1f1c40188231032 0x2c0018013000a 0xd0406c40058042) (w 0x119408a83eb07f2 0x1d143df87b91616 0x297a009c0030f36 0x125a012c46501de))) (q (q (w 0xf8c1df88810522 0xb60c98029072e 0x1dc406284e71119 0xb41f583f110f6) (w 0x1fdc3fd86cf072e 0x1adc416888f004a 0x120409886270c5a 0x146c28280130602)) (q (w 0x8400281930052 0x7941e3401385ce 0x840068315063e 0xc002851b0026) (w 0xf1c57e80a4805b 0xb418f81e51362 0x3428d80030026 0x4e010800b000a)))) (q (q (q (w 0x29c07e8a1301d1 0xb9c0828013002a 0x1407180210016 0x79c21982bc8027) (w 0x98c1d38977083a 0x197c44783ed07e6 0x1a0400b88c90c3a 0xa41cc84650d06)) (q (w 0x7ec09682730796 0x1eec3df87c70f72 0xb9c001879b0e8a 0xf4425c800d0042) (w 0x64a00ac0050026 0xe643fd402d8042 0x223c0168029004a 0xc04313862d105a))) (q (q (w 0x12e428d82e70902 0x54002801307a2 0x27543418398804b 0x4b40c982730052) (w 0x5401287b11032 0x12e4006802105ce 0x56002801307a2 0x2a413d83bb007d)) (q (w 0x66c43d817f03c6 0xc7c096806d0552 0x3ec36380f9062a 0x1a04326865f16f6) (w 0x1efc3e387b90732 0x8400582e70006 0xf4425c800d0a36 0x5409a80050026)))))) (q (q (q (q (q (w 0xd6411e8594804b 0x1a0c416862f0d46 0xc0409a82730732 0x2c742738b5e805b) (w 0x5f401881fb005a 0x4d418081c908ca 0xd62016c3d10972 0x9cc317861d0056)) (q (w 0x2b3c1cc812d0d06 0xc0401687a30ff6 0x34010800b05ce 0x1400983d10972) (w 0x2e0128015026a 0x39409280ad172d 0x3400a800b025e 0xc010800501c6))) (q (q (w 0x2e46e813c800b 0x48435e82110b99 0x21419985b7055e 0x4e392873309d2) (w 0x300c00980110199 0x19c390872f000a 0x4617380030012 0x265403580330821)) (q (w 0x5603c806f0966 0x1cbc39280050022 0x4600180090e42 0xf4404781a70199) (w 0x1c940028c030026 0x4417380670e42 0x5400180090e5e 0x24392872f0e42)))) (q (q (q (w 0x35a008c0050006 0x56258843d08b2 0x26a010c44d18c5 0xeb42294025801a) (w 0x2ec22e80f9091e 0x24943a384b10342 0x64c18a80291616 0x1efc3e1884509d2)) (q (w 0x1417381050006 0x6416d402b8022 0x4cc63080868033 0x64c01483970092) (w 0x1ea43d684e90032 0x26da00cc30105ce 0xb605d81db03ba 0xdbc2db83330109))) (q (q (w 0x11744fe802d17ba 0x265421184b102ce 0xa4180800d020a 0x642d5819305ce) (w 0xbe00880050056 0x105c05986a50b65 0x424053812917ba 0x117432c8643005a)) (q (w 0x108c258862702ce 0xbc4768249132a 0x642d581930052 0x9400682e7020a) (w 0x6601580050022 0x1eb436284e918c1 0x8437340258f52 0x13a40c980291072))))) (q (q (q (q (w 0x1efc3e1884503f6 0x8617380030f6a 0x33c3d6811d174d 0xbbc195802300b6) (w 0x7ec344803b04c6 0x189c41688ab1092 0x12a011c30106be 0x305427488690c5e)) (q (w 0x27f41b780288057 0x12c4226819308ba 0x8c14089750fba 0x141417381fb0056) (w 0xe0a011c0210602 0x11741f588ad12a6 0x18ac47e84b10966 0x205404d88ed10d2))) (q (q (w 0x8418080230faa 0x6600280110032 0x1400c800d0029 0xc7c28084408033) (w 0x8e28d808f112e 0x31b421f86a50165 0x303c24980cb0b66 0x59c016899117ba)) (q (w 0x12cc21184b1132a 0x64003800d020a 0x8c17380050022 0x1c173800d05b6) (w 0x30e2011c0050032 0x36c2d581f103b6 0x125c16b80628057 0x10fc18f85b70826)))) (q (q (q (w 0xcc0ed838f17ba 0xc04d84b1132a 0x840158007005b 0x1400880190046) (w 0x10140f140079152 0x225c06984b1132e 0x1401180070a36 0x305c0c9802c800f)) (q (w 0xc0048737000a 0x1602980070fca 0x37c05c83390ba5 0xa2c60280a3013a) (w 0x1c0c000835f04e6 0x6143d6871f03e2 0x1e7c3d187b10f36 0xc04a85050f4a))) (q (q (w 0x1e00282e70b56 0x1400180951805 0x662c180048023 0x304402281010235) (w 0x61419881db1816 0x1c00187b10f36 0x16ac17380190052 0x6fc00e86c4800f)) (q (w 0x7c461c87030176 0x1c00880030f36 0x4ac07840078b56 0x16ac003800501c6) (w 0x141400087a2800f 0x47a000c7b10f4a 0x160c0148c110202 0x406d81db1816))))))) (q (q (q (q (q (w 0x21a40f886290e06 0x1ec43cd81850f5a 0xc002800705ce 0x7c40a040018b56) (w 0xac2d580010006 0x102000c01b0002 0x1c00180050376 0x2003c0010b56)) (q (w 0x3d40068007002a 0x15dc0024001800a 0x2c4c740018002 0x3aa002c0a3014a) (w 0xc1a000c00105ce 0xaca003c5df0a2e 0x2fba003c0070666 0x10c38e400b96a2))) (q (q (w 0x3c008c57b001b 0x1c72007c0010006 0x4001800904c2 0x40018011001e) (w 0x4001800c8023 0x56000886c801b 0xea410285850f51 0x161c0818c170b56)) (q (w 0xc2c0298c15002a 0x7600080f28033 0x6413080218022 0xa600c81928047) (w 0x1e4400b800711a1 0x1e143c1873d16d6 0x8c00c80010006 0x982003c0290206)))) (q (q (q (w 0x3d400380178032 0x5c3ca40078032 0x1e32003c001000e 0x64000800704c2) (w 0x5e0878014800f 0x1ec4012822f02dd 0x3200cc5ab000e 0x72011c01704c2)) (q (w 0x5e00b802304c2 0x64c4c380530059 0x1e0c2d5800d0f12 0x8d2006c0070002) (w 0x2bc0308699064e 0x4c13e844d15ae 0x1c8439984e90502 0x2439b872f0e3e))) (q (q (w 0x3c00b80070006 0xbf4392400f80a6 0x3c3da879f0fba 0x1d1a007c0170006) (w 0x4e5d689371286 0x9c2d581931615 0x4c34f86c70c2a 0x1f0c3df87c709d2)) (q (w 0x2a009c0030f36 0x250c3378103089a 0xc5d689370b0e 0x1c00b800d001e) (w 0x3400780130032 0x14c0068261002e 0x161400640079152 0xc03c4007800e))))) (q (q (q (q (w 0x984026400b800e 0x1c0058001001b 0x44c18582608017 0x1c026800b1286) (w 0xb0c162400f8002 0x29dc0af8083000a 0x11c0a68b891726 0xc09e898f025e)) (q (w 0x4003804d026a 0x6a002c00b001e 0x98400380050056 0x16140038001009a) (w 0x160008007009a 0x1ccc00f89430071 0x1c02680030012 0xe34389400b8002))) (q (q (w 0x30ec36b8119037e 0x2439987c30016 0x4003804d0006 0x762002c053000a) (w 0x15404e812310b2 0x28c1a980150636 0x1344002807d0022 0x2ac4ab80e8800f)) (q (w 0x146c49d807b0162 0x1c17f8005017a 0xf44002400789a2 0x1e268800705fe) (w 0x1e00385850029 0x1342004c161027d 0xc004822d019a 0x1c00880050002)))) (q (q (w 0x255c265400780a6 0x146c1e880ad0546 0xfe43618987025a 0x40c4688397022a) (w 0x8439e80050326 0x1c00087830f1a 0x1406689868013 0xc3c8800900ee)) (w 0x1c13040038002 0x1c07a40038006 0x1c000800d0006 0x8a900a6))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h39 h55 h59 h61 h80 h93 h95 h109 h110 h123 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2400370 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4138,(R u1 Z8 1),(R u1 Z8 1)⟩,Z949,Z2052,Z3538⟩,⟨(R Z298 u66 66),Z1191,Z2258,Z3791⟩,⟨Z522,Z1401,Z2697,Z3944⟩,⟨(R (R Z719 u80 80) u110 110),(R u34 (R Z1729 u2 2) 34),(R u127 (R u123 Z3057 123) 127),Z4032⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4162,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1007 82),(R u109 Z2091 109),Z3596⟩,⟨Z332,Z1223,Z2344,Z3854⟩,⟨Z548,Z1444,(R u126 Z2787 126),Z3966⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R Z1795 u103 103),(R u123 Z3107 123),(R Z4054 u93 93)⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1077 18),(R u98 Z2151 98),Z3665⟩,⟨(R Z404 u80 80),(R Z1282 u93 93),Z2538,Z3900⟩,⟨Z607,Z1538,(R (R Z2909 u119 119) u128 128),(R Z3985 u93 93)⟩,⟨Z792,(R u39 Z1856 39),Z3321,Z4074⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1153 u31 31) u55 55),Z2226,Z3724⟩,⟨(R u65 Z443 65),(R u82 Z1331 82),Z2624,Z3921⟩,⟨(R u109 Z648 109),Z1643,Z2965,Z4011⟩,⟨(R u82 Z901 82),(R u98 Z1950 98),Z3437,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4144,(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,Z2056,Z3543⟩,⟨(R u39 Z309 39),Z1200,Z2266,Z3813⟩,⟨Z529,Z1413,(R u61 Z2720 61),Z3950⟩,⟨Z724,(R u98 Z1736 98),(R u123 Z3068 123),Z4037⟩⟩,⟨⟨(R u1 Z103 1),(R u82 Z1011 82),(R u109 Z2103 109),Z3616⟩,⟨(R Z348 u103 103),Z1227,(R (R Z2458 u47 47) u64 64),Z3862⟩,⟨Z556,(R u61 Z1457 61),(R u126 Z2799 126),Z3972⟩,⟨Z780,(R u34 Z1811 34),(R u63 (R u61 Z3135 61) 63),(R Z4059 u93 93)⟩⟩,⟨⟨Z176,(R u18 Z1094 18),(R u98 Z2163 98),Z3683⟩,⟨(R u1 Z414 1),(R u18 Z1293 18),(R u34 (R u18 Z2561 18) 34),Z3904⟩,⟨Z615,(R u126 Z1542 126),(R u61 Z2917 61),Z3990⟩,⟨Z796,(R u109 Z1898 109),Z3328,Z4081⟩⟩,⟨⟨(R u65 Z227 65),(R Z1176 u95 95),Z2231,Z3760⟩,⟨(R u65 Z450 65),Z1344,Z2652,Z3926⟩,⟨(R u109 Z659 109),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u126 Z2997 126),Z4017⟩,⟨(R u82 Z907 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3463,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4150,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z971 18),(R Z2060 u103 103),Z3561⟩,⟨(R u39 Z316 39),Z1212,Z2270,Z3828⟩,⟨Z539,Z1428,(R (R Z2748 u119 119) u125 125),Z3956⟩,⟨(R (R Z747 u31 31) u47 47),Z1746,(R (R Z3092 u59 59) u64 64),Z4044⟩⟩,⟨⟨(R u65 Z118 65),Z1037,(R u34 Z2119 34),Z3620⟩,⟨Z382,Z1231,(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),Z3868⟩,⟨Z564,(R Z1468 u31 31),(R (R Z2881 u55 55) u64 64),Z3976⟩,⟨Z784,(R u98 Z1836 98),(R u126 Z3221 126),(R Z4063 u93 93)⟩⟩,⟨⟨Z186,(R u82 Z1113 82),(R (R Z2193 u47 47) u59 59),Z3697⟩,⟨(R u1 Z421 1),(R u18 Z1306 18),(R u98 (R u82 Z2587 82) 98),Z3911⟩,⟨Z619,Z1606,(R u61 Z2929 61),Z3999⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1911 34),Z3339,Z4090⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1181 u95 95) u119 119),Z2242,Z3764⟩,⟨Z497,(R (R Z1367 u31 31) u59 59),Z2680,Z3933⟩,⟨Z679,(R u34 (R u1 Z1666 1) 34),(R u126 Z3010 126),Z4021⟩,⟨(R u82 Z914 82),(R u39 Z2015 39),Z3488,Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4156,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z985 18),Z2068,Z3577⟩,⟨(R u39 Z320 39),Z1216,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3832⟩,⟨Z544,Z1438,(R Z2778 u62 62),Z3961⟩,⟨(R (R Z771 u80 80) u95 95),(R u39 Z1765 39),(R u123 Z3099 123),Z4048⟩⟩,⟨⟨(R u65 Z128 65),Z1053,(R u34 Z2134 34),Z3639⟩,⟨Z395,Z1247,Z2488,Z3895⟩,⟨Z593,Z1503,Z2901,Z3981⟩,⟨Z788,(R u98 Z1840 98),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4070⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1120 82),(R u123 Z2212 123),Z3716⟩,⟨Z429,(R u82 Z1323 82),(R (R Z2616 u55 55) u59 59),Z3915⟩,⟨Z632,(R (R Z1628 u31 31) u64 64),Z2946,Z4007⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1937 98),Z3399,Z4094⟩⟩,⟨⟨Z287,Z1186,Z2254,Z3774⟩,⟨Z512,Z1395,Z2692,Z3937⟩,⟨Z703,(R u98 (R u65 Z1692 65) 98),(R u127 (R u123 Z3050 123) 127),Z4028⟩,⟨Z926,(R u39 Z2020 39),Z3496,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4139,(R u1 Z12 1),(R u1 Z12 1)⟩,Z950,Z2053,Z3539⟩,⟨Z300,Z1192,Z2261,Z3792⟩,⟨Z524,Z1403,Z2699,(R Z3945 u93 93)⟩,⟨(R (R Z720 u80 80) u110 110),(R u98 Z1731 98),(R u127 (R u123 Z3061 123) 127),(R Z4034 u93 93)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4163,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1008 82),(R u109 Z2096 109),Z3602⟩,⟨Z334,Z1224,(R (R Z2354 u45 45) u62 62),Z3858⟩,⟨Z550,Z1453,(R u126 Z2788 126),Z3967⟩,⟨(R (R Z776 u95 95) u111 111),Z1799,Z3113,(R Z4056 u93 93)⟩⟩,⟨⟨Z172,(R u18 Z1081 18),(R u98 Z2152 98),Z3668⟩,⟨(R Z405 u80 80),(R Z1286 u93 93),(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨(R Z612 u80 80),(R u126 Z1539 126),(R (R Z2910 u119 119) u128 128),(R Z3986 u93 93)⟩,⟨Z793,(R Z1877 u45 45),Z3324,Z4075⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1154 u31 31) u55 55),Z2228,Z3745⟩,⟨(R u65 Z446 65),(R u82 Z1332 82),(R u123 Z2635 123),Z3923⟩,⟨(R u109 Z651 109),(R (R Z1653 u80 80) u95 95),Z2968,Z4012⟩,⟨(R u82 Z902 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3439,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4147,(R u65 Z26 65),(R u65 Z26 65)⟩,Z965,Z2057,Z3553⟩,⟨(R u39 Z310 39),Z1202,Z2267,Z3817⟩,⟨Z531,Z1421,Z2732,Z3952⟩,⟨Z725,(R u98 Z1739 98),Z3071,Z4039⟩⟩,⟨⟨(R u65 Z115 65),(R u82 Z1012 82),(R u109 Z2109 109),Z3617⟩,⟨(R Z349 u103 103),Z1228,(R (R Z2459 u47 47) u64 64),Z3863⟩,⟨Z557,(R u61 Z1465 61),Z2802,Z3973⟩,⟨Z781,(R u34 Z1813 34),(R u63 (R u61 Z3137 61) 63),(R Z4060 u93 93)⟩⟩,⟨⟨Z177,(R u82 Z1103 82),(R Z2166 u110 110),Z3684⟩,⟨(R u1 Z415 1),(R u18 Z1297 18),(R u98 (R u82 Z2577 82) 98),Z3905⟩,⟨(R Z616 u80 80),(R u126 Z1545 126),(R u61 Z2918 61),Z3992⟩,⟨Z797,(R Z1901 u103 103),Z3333,Z4082⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1177 u95 95) u119 119),Z2233,Z3761⟩,⟨(R u65 Z452 65),(R (R Z1363 u31 31) u59 59),Z2656,Z3927⟩,⟨(R Z665 u93 93),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u126 Z2998 126),(R Z4018 u93 93)⟩,⟨(R u82 Z909 82),Z2011,Z3464,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4153,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z972 18),(R Z2061 u103 103),Z3572⟩,⟨Z317,Z1213,Z2273,Z3829⟩,⟨Z541,Z1432,(R (R Z2750 u119 119) u125 125),Z3957⟩,⟨(R (R Z748 u31 31) u47 47),(R u39 Z1751 39),(R (R Z3093 u59 59) u64 64),Z4045⟩⟩,⟨⟨(R u65 Z125 65),Z1038,(R u34 Z2122 34),Z3632⟩,⟨Z383,Z1234,(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),Z3872⟩,⟨Z565,Z1500,(R (R Z2883 u55 55) u64 64),Z3977⟩,⟨Z785,(R u98 Z1837 98),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4065⟩⟩,⟨⟨Z187,(R u82 Z1114 82),(R (R Z2195 u47 47) u59 59),Z3699⟩,⟨(R u1 Z423 1),(R u18 Z1308 18),Z2594,Z3912⟩,⟨Z620,Z1617,(R u61 Z2931 61),Z4000⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1916 34),Z3341,Z4091⟩⟩,⟨⟨(R u65 Z238 65),Z1182,Z2250,Z3765⟩,⟨Z498,Z1370,Z2681,Z3934⟩,⟨Z681,(R u34 (R u1 Z1668 1) 34),Z3015,Z4023⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z2016 39),Z3489,Z4121⟩⟩⟩,⟨⟨⟨⟨Z88,Z4158,Z88,Z88⟩,(R u82 Z997 82),Z2080,Z3578⟩,⟨Z328,Z1217,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3847⟩,⟨Z545,Z1440,(R u126 Z2781 126),Z3962⟩,⟨(R (R Z772 u80 80) u111 111),Z1770,(R u123 Z3100 123),(R Z4050 u93 93)⟩⟩,⟨⟨(R u65 Z129 65),Z1065,(R u34 Z2135 34),Z3641⟩,⟨(R Z400 u80 80),Z1248,Z2513,Z3896⟩,⟨Z594,Z1512,Z2904,Z3982⟩,⟨Z789,(R u98 Z1841 98),(R u126 (R (R Z3228 u110 110) u125 125) 126),Z4071⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1121 82),(R Z2218 u111 111),Z3719⟩,⟨(R u65 Z434 65),(R u82 Z1325 82),(R (R Z2619 u55 55) u59 59),Z3916⟩,⟨(R Z643 u45 45),(R (R Z1629 u31 31) u64 64),Z2948,Z4008⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1938 98),Z3403,Z4095⟩⟩,⟨⟨Z288,Z1187,Z2255,Z3784⟩,⟨Z513,Z1398,Z2693,Z3938⟩,⟨Z705,(R u98 (R u65 Z1694 65) 98),(R u127 (R u123 Z3051 123) 127),Z4029⟩,⟨Z935,(R u39 Z2021 39),Z3500,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4142,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z960,Z2054,Z3540⟩,⟨Z302,Z1197,Z2262,Z3794⟩,⟨Z525,Z1404,Z2700,Z3946⟩,⟨(R (R Z721 u80 80) u110 110),(R u98 Z1732 98),(R u127 (R u123 Z3062 123) 127),Z4035⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4165,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1009 82),(R u109 Z2097 109),Z3613⟩,⟨Z340,Z1225,Z2435,Z3860⟩,⟨Z551,(R u61 Z1454 61),(R u126 Z2793 126),Z3968⟩,⟨Z778,(R u34 Z1800 34),Z3117,(R Z4057 u93 93)⟩⟩,⟨⟨Z173,(R u18 Z1087 18),(R u98 Z2157 98),Z3670⟩,⟨Z406,Z1288,(R u34 (R u18 Z2557 18) 34),(R Z3902 u93 93)⟩,⟨(R Z613 u80 80),Z1540,(R Z2911 u128 128),Z3987⟩,⟨Z794,(R u109 Z1886 109),Z3325,Z4076⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1155 u31 31) u55 55),Z2229,Z3756⟩,⟨(R u65 Z447 65),(R u82 Z1334 82),(R Z2643 u119 119),(R Z3924 u93 93)⟩,⟨(R u109 Z653 109),(R (R Z1654 u95 95) u128 128),(R Z2990 u62 62),Z4013⟩,⟨(R u82 Z903 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3445,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,Z967,(R Z2058 u103 103),Z3559⟩,⟨Z314,Z1210,Z2268,Z3823⟩,⟨Z532,Z1425,Z2736,Z3954⟩,⟨Z726,(R u98 Z1740 98),Z3086,Z4041⟩⟩,⟨⟨(R u65 Z116 65),Z1023,Z2114,Z3618⟩,⟨Z377,Z1229,(R (R Z2460 u47 47) u64 64),Z3864⟩,⟨Z558,(R u61 Z1466 61),Z2859,Z3974⟩,⟨Z782,(R u34 Z1814 34),(R u63 (R u61 Z3139 61) 63),(R Z4061 u93 93)⟩⟩,⟨⟨Z184,(R u82 Z1107 82),Z2170,Z3686⟩,⟨(R u1 Z417 1),(R u18 Z1299 18),(R u98 (R u82 Z2583 82) 98),Z3907⟩,⟨(R Z617 u80 80),(R u126 Z1546 126),(R u61 Z2919 61),Z3995⟩,⟨Z830,(R u34 Z1906 34),Z3335,Z4085⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1179 u95 95) u119 119),Z2235,Z3762⟩,⟨Z472,(R (R Z1364 u31 31) u59 59),Z2670,Z3929⟩,⟨Z671,Z1659,(R u126 Z3003 126),Z4019⟩,⟨(R u82 Z910 82),(R u39 Z2013 39),Z3465,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4154,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z973 18),(R Z2062 u103 103),Z3574⟩,⟨(R u39 Z318 39),Z1214,(R u109 Z2320 109),Z3830⟩,⟨Z542,Z1433,(R (R Z2752 u119 119) u125 125),Z3958⟩,⟨(R (R Z749 u31 31) u47 47),(R u39 Z1752 39),(R (R Z3094 u59 59) u64 64),Z4046⟩⟩,⟨⟨(R u65 Z126 65),Z1048,(R u34 Z2125 34),Z3633⟩,⟨Z385,Z1235,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3875⟩,⟨Z588,Z1501,(R (R Z2884 u55 55) u64 64),Z3978⟩,⟨Z786,(R u98 Z1838 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4066⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1115 82),(R (R Z2196 u47 47) u59 59),Z3704⟩,⟨(R u1 Z424 1),(R u82 Z1316 82),Z2604,Z3913⟩,⟨Z621,Z1623,(R u123 Z2940 123),Z4005⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1922 34),Z3359,Z4092⟩⟩,⟨⟨(R u65 Z239 65),Z1184,Z2252,Z3771⟩,⟨(R Z509 u66 66),(R Z1388 u95 95),Z2690,Z3935⟩,⟨Z690,(R u34 (R u1 Z1669 1) 34),(R u127 (R u123 Z3045 123) 127),Z4025⟩,⟨Z917,(R u39 Z2018 39),Z3493,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4159,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z998 82),(R Z2085 u45 45),Z3579⟩,⟨Z329,Z1218,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3848⟩,⟨Z546,Z1442,Z2782,Z3964⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1781,(R u123 Z3101 123),(R Z4051 u93 93)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1070 u93 93),(R u34 Z2137 34),Z3642⟩,⟨(R Z401 u80 80),Z1251,Z2525,Z3897⟩,⟨Z595,Z1514,(R (R Z2906 u119 119) u128 128),Z3983⟩,⟨Z790,Z1850,Z3317,Z4072⟩⟩,⟨⟨(R u1 Z207 1),Z1129,Z2223,Z3721⟩,⟨(R u65 Z437 65),(R u82 Z1328 82),(R (R Z2620 u55 55) u59 59),Z3918⟩,⟨Z645,(R (R Z1630 u31 31) u64 64),(R u123 Z2952 123),Z4009⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1943 98),Z3422,Z4096⟩⟩,⟨⟨Z293,Z1189,Z2256,Z3787⟩,⟨Z518,Z1399,Z2695,Z3940⟩,⟨Z714,(R u98 (R u65 Z1695 65) 98),(R u127 (R u123 Z3055 123) 127),Z4030⟩,⟨Z940,Z2031,Z3517,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4143,(R u65 Z24 65),(R u65 Z24 65)⟩,Z961,Z2055,Z3542⟩,⟨Z308,Z1199,Z2265,Z3800⟩,⟨Z528,Z1407,(R u61 Z2708 61),Z3948⟩,⟨(R (R Z723 u80 80) u110 110),(R u98 Z1735 98),(R u127 (R u123 Z3063 123) 127),Z4036⟩⟩,⟨⟨(R u1 Z102 1),(R u82 Z1010 82),(R u109 Z2102 109),Z3614⟩,⟨Z343,Z1226,(R (R Z2456 u47 47) u64 64),Z3861⟩,⟨Z555,(R u61 Z1456 61),(R u126 Z2794 126),Z3970⟩,⟨Z779,(R u34 Z1803 34),(R Z3123 u128 128),(R Z4058 u93 93)⟩⟩,⟨⟨Z175,(R u18 Z1089 18),(R u98 Z2158 98),Z3680⟩,⟨(R u1 Z411 1),(R u18 Z1290 18),(R u34 (R u18 Z2560 18) 34),Z3903⟩,⟨(R Z614 u80 80),(R u126 Z1541 126),Z2912,Z3988⟩,⟨Z795,(R u109 Z1887 109),Z3327,Z4077⟩⟩,⟨⟨(R u65 Z225 65),Z1158,Z2230,Z3758⟩,⟨(R u65 Z449 65),Z1341,Z2647,Z3925⟩,⟨(R u109 Z657 109),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u126 Z2992 126),Z4014⟩,⟨(R u82 Z906 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3460,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4149,(R u65 Z28 65),(R u65 Z28 65)⟩,Z970,(R Z2059 u103 103),Z3560⟩,⟨(R u39 Z315 39),Z1211,Z2269,Z3826⟩,⟨Z534,Z1426,(R (R Z2747 u119 119) u125 125),Z3955⟩,⟨Z735,(R u98 (R Z1745 u66 66) 98),Z3091,Z4043⟩⟩,⟨⟨(R u65 Z117 65),Z1025,Z2117,Z3619⟩,⟨Z378,Z1230,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3866⟩,⟨Z562,(R u61 Z1467 61),(R (R Z2880 u55 55) u64 64),Z3975⟩,⟨Z783,(R u98 Z1828 98),(R (R u61 (R Z3149 u45 45) 61) u62 62),(R Z4062 u93 93)⟩⟩,⟨⟨Z185,(R u82 Z1109 82),(R (R Z2191 u47 47) u59 59),Z3688⟩,⟨(R u1 Z420 1),(R u18 Z1305 18),(R u98 (R u82 Z2586 82) 98),Z3909⟩,⟨Z618,(R Z1547 u93 93),Z2922,Z3996⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),Z3337,Z4086⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1180 u95 95) u119 119),Z2240,Z3763⟩,⟨Z486,(R (R Z1366 u31 31) u59 59),Z2671,Z3931⟩,⟨Z677,(R u34 (R u1 Z1663 1) 34),(R u126 Z3004 126),Z4020⟩,⟨(R u82 Z912 82),(R u39 Z2014 39),Z3467,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4155,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z983 18),Z2064,Z3575⟩,⟨(R u39 Z319 39),Z1215,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3831⟩,⟨Z543,Z1437,Z2753,Z3959⟩,⟨(R (R Z750 u31 31) u47 47),(R u39 Z1763 39),(R (R Z3096 u59 59) u64 64),Z4047⟩⟩,⟨⟨(R u65 Z127 65),Z1052,(R u34 Z2128 34),Z3635⟩,⟨Z391,Z1236,(R (R (R Z2487 u80 80) u110 110) u128 128),Z3881⟩,⟨Z590,Z1502,Z2897,Z3979⟩,⟨Z787,(R u98 Z1839 98),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4068⟩⟩,⟨⟨Z194,(R u82 Z1119 82),(R u123 Z2199 123),Z3706⟩,⟨(R u1 Z426 1),(R u82 Z1319 82),(R (R Z2615 u55 55) u59 59),Z3914⟩,⟨Z630,(R Z1627 u31 31),(R u123 Z2941 123),Z4006⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1932 98),Z3395,Z4093⟩⟩,⟨⟨Z275,Z1185,Z2253,Z3773⟩,⟨(R Z510 u66 66),Z1394,Z2691,Z3936⟩,⟨Z702,(R u98 (R u65 Z1689 65) 98),(R u127 (R u123 Z3049 123) 127),Z4027⟩,⟨Z922,(R u39 Z2019 39),Z3495,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4160,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1000 82),(R Z2089 u45 45),Z3591⟩,⟨Z331,Z1222,Z2342,Z3849⟩,⟨Z547,Z1443,Z2783,(R Z3965 u93 93)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R Z1794 u103 103),(R u123 Z3106 123),(R Z4052 u93 93)⟩⟩,⟨⟨Z139,(R Z1074 u93 93),(R u98 Z2145 98),Z3661⟩,⟨(R Z403 u80 80),Z1260,Z2537,Z3899⟩,⟨Z605,(R Z1525 u62 62),(R (R Z2907 u119 119) u128 128),Z3984⟩,⟨Z791,Z1852,Z3318,Z4073⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1151 u31 31) u55 55),Z2224,Z3722⟩,⟨(R u65 Z441 65),(R u82 Z1329 82),(R u123 Z2622 123),Z3919⟩,⟨Z646,(R (R Z1631 u31 31) u64 64),(R Z2963 u125 125),Z4010⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1944 98),Z3428,Z4097⟩⟩,⟨⟨(R Z296 u66 66),Z1190,Z2257,Z3789⟩,⟨Z519,Z1400,Z2696,Z3942⟩,⟨(R Z718 u80 80),(R u34 Z1723 34),(R u127 (R u123 Z3056 123) 127),Z4031⟩,⟨Z948,Z2051,Z3536,Z4137⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
