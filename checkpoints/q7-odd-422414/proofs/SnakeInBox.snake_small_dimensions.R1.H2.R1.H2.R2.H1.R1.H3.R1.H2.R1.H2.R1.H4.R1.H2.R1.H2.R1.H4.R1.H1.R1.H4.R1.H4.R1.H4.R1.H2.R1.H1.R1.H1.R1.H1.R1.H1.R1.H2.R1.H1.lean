import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1346228 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1745097) (lf 3547567) (lf 9518817198302440800262)) (node (lf 47830433718279) (lf 1540279456911474710) (lf 131951059927056) (lf 47830433718279)) (node (lf 100617059360903) (lf 63229100089443) (lf 827450) (lf 100617059360903)) (node (lf 12685058197) (lf 1085498367919587504) (lf 12685058197) (lf 12685058197))) (node (node (lf 11208351879) (lf 14564270279) (lf 3375457) (lf 11208351879)) (node (lf 7969822186296669536392) (lf 66526963769369) (lf 286750) (lf 7969822186296669536392)) (node (lf 129204361715851) (lf 1612345848116068390) (lf 128656685744206) (lf 129204361715851)) (node (lf 66524279021593) (lf 139104933028083) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 11476885643) (lf 1062970472097464460) (lf 3408241) (lf 11476885643)) (node (lf 1318945) (lf 1810525) (lf 16107044894) (lf 1318945)) (node (lf 792729753094504590) (lf 1630362445917470762) (lf 16644874360) (lf 792729753094504590)) (node (lf 106115557138589) (lf 136904768684216) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 3288473609) (lf 63228026200147) (lf 3375485) (lf 3288473609)) (node (lf 1368227) (lf 9298154428528259072156) (lf 123156980039726) (lf 1368227)) (node (lf 132504104607913) (lf 132507057873069) (lf 132504104607913) (lf 132504104607913)) (node (lf 106115557105825) (lf 3162371) (lf 106115557105825) (lf 106115557105825)))) (node (node (node (lf 1597575) (lf 1876181) (lf 3342661) (lf 1597575)) (node (lf 118209782145171) (lf 122610110881943) (lf 10201022488) (lf 118209782145171)) (node (lf 3288670247) (lf 8634112179769926238370) (lf 16107044922) (lf 3288670247)) (node (lf 1499191) (lf 1666395641519816786) (lf 1499191) (lf 1499191))) (node (node (lf 22541666230281) (lf 14564270217) (lf 3514795) (lf 22541666230281)) (node (lf 50031738724379) (lf 136904298930389) (lf 475166) (lf 50031738724379)) (node (lf 11611234445) (lf 1071984270166769830) (lf 123159664394326) (lf 11611234445)) (node (lf 106115288719529) (lf 139104933028021) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 24740957921293) (lf 999912930287337614) (lf 3359091) (lf 24740957921293)) (node (lf 53328528777241) (lf 68725987057749) (lf 11678277678) (lf 53328528777241)) (node (lf 1071952929991475342) (lf 129207851638955) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 139101174472861) (lf 1711436585663037500) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 10134659219) (lf 133605361377491) (lf 3473789) (lf 10134659219)) (node (lf 10773348927599370633250) (lf 14967070935) (lf 131953073193006) (lf 10773348927599370633250)) (node (lf 133602945163411) (lf 9298240007367613317292) (lf 133602945163411) (lf 133602945163411)) (node (lf 106115489988768) (lf 3547567) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 1335443) (lf 56630687948871) (lf 3359063) (lf 1335443)) (node (lf 31337759301653) (lf 999917878962176198) (lf 136349643374616) (lf 31337759301653)) (node (lf 15637749927) (lf 860261) (lf 13826023502) (lf 15637749927)) (node (lf 100617327796375) (lf 134156727894194) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 5033287691) (lf 99740291179273090748661770) (lf 3408231) (lf 5033287691)) (node (lf 85837127663781805736280084) (lf 1794139) (lf 13825064990) (lf 85837127663781805736280084)) (node (lf 12684992653) (lf 66528037642313) (lf 15369715802) (lf 12684992653)) (node (lf 136901614297241) (lf 1693419988130267224) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 1171471) (lf 7584096335) (lf 3408249) (lf 1171471)) (node (lf 123708011454621) (lf 68725718491165) (lf 13825761358) (lf 123708011454621)) (node (lf 106114751783085) (lf 1071985919098699946) (lf 106114751783085) (lf 106114751783085)) (node (lf 483383) (lf 139104664527037) (lf 483383) (lf 483383))) (node (node (lf 14161207443) (lf 5704933397) (lf 9663922192) (lf 14161207443)) (node (lf 1482925) (lf 1843297) (lf 12214288438) (lf 1482925)) (node (lf 4094074931) (lf 16175194287) (lf 4094074931) (lf 4094074931)) (node (lf 1630403) (lf 3522845) (lf 1630403) (lf 1630403)))) (node (node (node (lf 4765048839) (lf 8486430125394151096454) (lf 3359067) (lf 4765048839)) (node (lf 88520954929289) (lf 1777753) (lf 119857237147676) (lf 88520954929289)) (node (lf 1400875) (lf 1941733) (lf 16107724912) (lf 1400875)) (node (lf 101167352037526) (lf 2007157) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 13624254603) (lf 7315497035) (lf 3359083) (lf 13624254603)) (node (lf 121508719763613) (lf 999920078253867210) (lf 827422) (lf 121508719763613)) (node (lf 97318524510351) (lf 8855486620552901755048) (lf 131956428636256) (lf 97318524510351)) (node (lf 1548349) (lf 136904835801273) (lf 1548349) (lf 1548349))) (node (node (lf 113811198697611) (lf 7583899665) (lf 3506553) (lf 113811198697611)) (node (lf 1008894837687255184) (lf 139103053717661) (lf 16644333688) (lf 1008894837687255184)) (node (lf 132504104607919) (lf 68727060930605) (lf 132504104607919) (lf 132504104607919)) (node (lf 385055) (lf 139104597278908) (lf 385055) (lf 385055))) (node (node (lf 954862087519248530) (lf 16443449557) (lf 13087408144) (lf 954862087519248530)) (node (lf 1368103) (lf 123709958095008) (lf 13825065018) (lf 1368103)) (node (lf 12148170901) (lf 16040911055) (lf 12148170901) (lf 12148170901)) (node (lf 11953940565911115726914) (lf 3309861) (lf 11953940565911115726914) (lf 11953940565911115726914))))) (node (node (node (node (lf 1138823) (lf 1876169) (lf 3178821) (lf 1138823)) (node (lf 100615582834835) (lf 1540279456911376406) (lf 136349106503696) (lf 100615582834835)) (node (lf 127005875364007) (lf 106993846205060452603936802) (lf 1876026) (lf 127005875364007)) (node (lf 16443220149) (lf 132507124990128) (lf 16443220149) (lf 16443220149))) (node (node (lf 13355835527) (lf 15638012103) (lf 3408225) (lf 13355835527)) (node (lf 7969822190145161560200) (lf 136903762043093) (lf 1335326) (lf 7969822190145161560200)) (node (lf 1053936882281627786) (lf 1612345298024710182) (lf 131955220676686) (lf 1053936882281627786)) (node (lf 106115288719541) (lf 136905641320661) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 13624369291) (lf 1695823) (lf 3441009) (lf 13624369291)) (node (lf 53328528793629) (lf 68725987057755) (lf 16241279006) (lf 53328528793629)) (node (lf 1071953480082866342) (lf 1630361895557480490) (lf 136355146301546) (lf 1071953480082866342)) (node (lf 139101174472885) (lf 1121530463204868280) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 792713258540826760) (lf 63228026216531) (lf 3391869) (lf 792713258540826760)) (node (lf 1400995) (lf 15101321435) (lf 15369355310) (lf 1400995)) (node (lf 1466419) (lf 139104396091565) (lf 1466419) (lf 1466419)) (node (lf 106115288670369) (lf 3187075) (lf 106115288670369) (lf 106115288670369)))) (node (node (node (lf 1204363) (lf 1026937276964864194) (lf 3162443) (lf 1204363)) (node (lf 118209782145159) (lf 119311441649815) (lf 117657945423896) (lf 118209782145159)) (node (lf 2751782921) (lf 8929260084949279064226) (lf 16241279034) (lf 2751782921)) (node (lf 101717107957927) (lf 1666395641519816754) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 900812294115631238) (lf 15638012041) (lf 3539297) (lf 900812294115631238)) (node (lf 120407060603027) (lf 136904298930377) (lf 12885426206) (lf 120407060603027)) (node (lf 15906218155) (lf 1071983720075411622) (lf 136353804124246) (lf 15906218155)) (node (lf 106115288719513) (lf 9298262528114529304756) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 42333143965709) (lf 1071970524325265550) (lf 3473779) (lf 42333143965709)) (node (lf 53328528777233) (lf 68725987057741) (lf 475171) (lf 53328528777233)) (node (lf 1450033) (lf 1071986469458690250) (lf 1450033) (lf 1450033)) (node (lf 1135011022027194524) (lf 1711436585662906428) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 12013707411) (lf 133605361344659) (lf 3539325) (lf 12013707411)) (node (lf 1482915) (lf 14967070927) (lf 133052584837166) (lf 1482915)) (node (lf 1089970077883973778) (lf 16175194347) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 106115221553312) (lf 3383707) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 1597587) (lf 56630687883271) (lf 3408215) (lf 1597587)) (node (lf 84628054252200188107210772) (lf 999917878962176150) (lf 10469228572) (lf 84628054252200188107210772)) (node (lf 12416589993) (lf 893029) (lf 14631329882) (lf 12416589993)) (node (lf 828762948696850582) (lf 134156727763122) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 5033517067) (lf 129207314800843) (lf 3457383) (lf 5033517067)) (node (lf 85837127663781805736280076) (lf 1558296054712647754) (lf 14362001438) (lf 85837127663781805736280076)) (node (lf 15906349229) (lf 66528037642281) (lf 133055537627226) (lf 15906349229)) (node (lf 136902151184565) (lf 1693419988130267192) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 96216999387275) (lf 6510206993) (lf 3424633) (lf 96216999387275)) (node (lf 106113677861009) (lf 139103322218715) (lf 14631067738) (lf 106113677861009)) (node (lf 132503030849709) (lf 1941613) (lf 132503030849709) (lf 132503030849709)) (node (lf 483375) (lf 139104127525053) (lf 483375) (lf 483375))) (node (node (lf 14161240211) (lf 14564368595) (lf 10939924496) (lf 14161240211)) (node (lf 1876141) (lf 1585320401323098144) (lf 12885426234) (lf 1876141)) (node (lf 7852204085) (lf 16040943847) (lf 7852204085) (lf 7852204085)) (node (lf 1663171) (lf 3522847) (lf 1663171) (lf 1663171)))) (node (node (node (lf 9597689991) (lf 8486466154191170060422) (lf 3391835) (lf 9597689991)) (node (lf 119307817394327) (lf 66526963769431) (lf 123155772080156) (lf 119307817394327)) (node (lf 90067113590792198824411146) (lf 2007269) (lf 16644595832) (lf 90067113590792198824411146)) (node (lf 100617260679318) (lf 68727597867123) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 10403045515) (lf 15906480331) (lf 3457387) (lf 10403045515)) (node (lf 8117414155484147122316) (lf 999920078253867162) (lf 1875998) (lf 8117414155484147122316)) (node (lf 97318524477583) (lf 9150634525732254580904) (lf 136354475212896) (lf 97318524477583)) (node (lf 68723570860061) (lf 136905574121688) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 113811198697607) (lf 7584096273) (lf 3539321) (lf 113811198697607)) (node (lf 319523) (lf 139103053652125) (lf 11677417518) (lf 319523)) (node (lf 106114751766673) (lf 110016382146554406048989228) (lf 106114751766673) (lf 106114751766673)) (node (lf 1581121) (lf 139104060407996) (lf 1581121) (lf 1581121))) (node (node (lf 1237015) (lf 16443416725) (lf 113259361976336) (lf 1237015)) (node (lf 88858040197222780681601030) (lf 123709958062240) (lf 14362001466) (lf 88858040197222780681601030)) (node (lf 16443154611) (lf 16040911023) (lf 16443154611) (lf 16443154611)) (node (lf 1679555) (lf 3326245) (lf 1679555) (lf 1679555))))) (node (node (node (node (lf 1204359) (lf 1745101) (lf 3195205) (lf 1204359)) (node (lf 100615582834823) (lf 1540278906820018198) (lf 85772107743256) (lf 100615582834823)) (node (lf 8486285992611741450374) (lf 106994141370980030466244642) (lf 15435874362) (lf 8486285992611741450374)) (node (lf 16443154581) (lf 132507124957360) (lf 16443154581) (lf 16443154581))) (node (node (lf 11208417415) (lf 13490512009) (lf 3440993) (lf 11208417415)) (node (lf 1269787) (lf 123709622509769) (lf 11677319198) (lf 1269787)) (node (lf 1417261) (lf 128108608413863) (lf 136353267253326) (lf 1417261)) (node (lf 101717107974297) (lf 136905641320629) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 13624500363) (lf 1504245711217672206) (lf 3457393) (lf 13624500363)) (node (lf 53328528793625) (lf 53332555816989) (lf 16643981342) (lf 53328528793625)) (node (lf 1071953480082866318) (lf 130307900334251) (lf 136355548954736) (lf 1071953480082866318)) (node (lf 106115557073053) (lf 2072701) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 792721505079378060) (lf 50033618214931) (lf 3416479) (lf 792721505079378060)) (node (lf 1466531) (lf 15101321431) (lf 126455514972206) (lf 1466531)) (node (lf 100617462112403) (lf 9298240007368016167084) (lf 100617462112403) (lf 100617462112403)) (node (lf 106115490054320) (lf 3350935) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 1335435) (lf 1630279) (lf 3408207) (lf 1335435)) (node (lf 963853893275631750) (lf 122609976631447) (lf 119856968712216) (lf 963853893275631750)) (node (lf 7046897705) (lf 8929278099347788546210) (lf 16643981370) (lf 7046897705)) (node (lf 101717107957911) (lf 134706483585203) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 900812294652502150) (lf 1663051) (lf 3162467) (lf 900812294652502150)) (node (lf 1286173) (lf 136904298930329) (lf 548894) (lf 1286173)) (node (lf 12685025453) (lf 1908841) (lf 138552827412566) (lf 12685025453)) (node (lf 136902151184567) (lf 9298276040562678857908) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 95117487743115) (lf 1071978770998018190) (lf 3252619) (lf 95117487743115)) (node (lf 106113677893785) (lf 68725987057693) (lf 1335354) (lf 106113677893785)) (node (lf 62125695672337) (lf 1071986469458690218) (lf 62125695672337) (lf 62125695672337)) (node (lf 532539) (lf 1711436585126035516) (lf 532539) (lf 532539))) (node (node (lf 10403111059) (lf 8043744303020015894674) (lf 3383707) (lf 10403111059)) (node (lf 1417385) (lf 14967038159) (lf 136351119769646) (lf 1417385)) (node (lf 1482805) (lf 16175194343) (lf 1482805) (lf 1482805)) (node (lf 614467) (lf 3293461) (lf 614467) (lf 614467)))) (node (node (node (lf 873787397950750854) (lf 113812943986823) (lf 3473751) (lf 873787397950750854)) (node (lf 84628054252200188107210760) (lf 972895731106496662) (lf 10469457948) (lf 84628054252200188107210760)) (node (lf 15637815465) (lf 1876195) (lf 15033983072) (lf 15637815465)) (node (lf 101167352135846) (lf 1099011914909499570) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 9597722763) (lf 129206509461643) (lf 3506535) (lf 9597722763)) (node (lf 85837127663781805736230924) (lf 1558296054712647706) (lf 14630469662) (lf 85837127663781805736230924)) (node (lf 1433647) (lf 136904835915945) (lf 136354072559706) (lf 1433647)) (node (lf 136902151184553) (lf 1693419988130136120) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 96216999387271) (lf 7583948817) (lf 3449251) (lf 96216999387271)) (node (lf 123708011454617) (lf 139103053766861) (lf 15033720928) (lf 123708011454617)) (node (lf 106114751783081) (lf 68727060930667) (lf 106114751783081) (lf 106114751783081)) (node (lf 483359) (lf 139104597410012) (lf 483359) (lf 483359))) (node (node (lf 14161436819) (lf 16443416787) (lf 95667175669776) (lf 14161436819)) (node (lf 1876149) (lf 123710025212065) (lf 548922) (lf 1876149)) (node (lf 12416622771) (lf 16040943823) (lf 12416622771) (lf 12416622771)) (node (lf 1728707) (lf 3178789) (lf 1728707) (lf 1728707)))) (node (node (node (lf 11208302727) (lf 4899528713) (lf 3473755) (lf 11208302727)) (node (lf 6789122479188201341064) (lf 53332287348761) (lf 136349911810076) (lf 6789122479188201341064)) (node (lf 96218878664843) (lf 1612345848116297798) (lf 123159127523406) (lf 96218878664843)) (node (lf 1515577) (lf 68727597867093) (lf 1515577) (lf 1515577))) (node (node (lf 11476787339) (lf 15906611405) (lf 3244397) (lf 11476787339)) (node (lf 2080563215) (lf 999920078253801626) (lf 15435874334) (lf 2080563215)) (node (lf 131403519221927) (lf 9150666052578913616040) (lf 138553498501216) (lf 131403519221927)) (node (lf 68723570810909) (lf 136905574121656) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 927820697673220230) (lf 1728595) (lf 3187075) (lf 927820697673220230)) (node (lf 352291) (lf 9298167940976811344076) (lf 13087653934) (lf 352291)) (node (lf 132504104607917) (lf 139104396091627) (lf 132504104607917) (lf 132504104607917)) (node (lf 106115557171377) (lf 1958111) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 47830433718291) (lf 1761367) (lf 123154966773776) (lf 47830433718291)) (node (lf 100617059377319) (lf 123709823844512) (lf 14630469690) (lf 100617059377319)) (node (lf 12685090997) (lf 16040714415) (lf 12685090997) (lf 12685090997)) (node (lf 1745091) (lf 3211559) (lf 1745091) (lf 1745091))))) (node (node (node (node (lf 1335431) (lf 1876173) (lf 3293509) (lf 1335431)) (node (lf 118209782161559) (lf 119311441748119) (lf 10200793112) (lf 118209782161559)) (node (lf 8486322021408760414342) (lf 133606435250403) (lf 15704342586) (lf 8486322021408760414342)) (node (lf 9002857885867424759956) (lf 132506990739632) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 13355901063) (lf 15638143177) (lf 3490145) (lf 13355901063)) (node (lf 50029859676187) (lf 136903762043081) (lf 12214255646) (lf 50029859676187)) (node (lf 12684992683) (lf 1071984270166999206) (lf 138552290541646) (lf 12684992683)) (node (lf 136901614297269) (lf 139104664576181) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 15944059559947) (lf 1071978770998051014) (lf 3482023) (lf 15944059559947)) (node (lf 53328528793617) (lf 68725718605853) (lf 16912449566) (lf 53328528793617)) (node (lf 1071953480082833550) (lf 130307900137643) (lf 138555109113976) (lf 1071953480082833550)) (node (lf 139101174472877) (lf 1711436585663037532) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 792721505079361672) (lf 63227757748243) (lf 3441021) (lf 792721505079361672)) (node (lf 1859747) (lf 15101321423) (lf 128654538260526) (lf 1859747)) (node (lf 133602945179827) (lf 8855504637150434525356) (lf 133602945179827) (lf 133602945179827)) (node (lf 106115490054304) (lf 3482023) (lf 106115490054304) (lf 106115490054304)))) (node (node (node (lf 1597579) (lf 56630687899719) (lf 3457359) (lf 1597579)) (node (lf 1253401) (lf 122609976533143) (lf 123155503644696) (lf 1253401)) (node (lf 11879653543) (lf 827491) (lf 16912449594) (lf 11879653543)) (node (lf 101717107859607) (lf 134156727894226) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 1138699) (lf 58829979639883) (lf 3359079) (lf 1138699)) (node (lf 85835946946058649289785356) (lf 8265118743802991411352) (lf 1597470) (lf 85835946946058649289785356)) (node (lf 15906250925) (lf 66528037642343) (lf 123159932829786) (lf 15906250925)) (node (lf 136901614297257) (lf 2039929) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 918828891648401546) (lf 8781650092016033906830) (lf 3375481) (lf 918828891648401546)) (node (lf 106113677893777) (lf 68725718556701) (lf 1597603) (lf 106113677893777)) (node (lf 62125695639569) (lf 1071986469458493610) (lf 62125695639569) (lf 62125695639569)) (node (lf 532511) (lf 139104664527069) (lf 532511) (lf 532511))) (node (node (lf 12013723795) (lf 8929188018558074372242) (lf 85771570872336) (lf 12013723795)) (node (lf 1482921) (lf 1008928926708973774) (lf 138550143057966) (lf 1482921)) (node (lf 3825639475) (lf 16175194319) (lf 3825639475) (lf 3825639475)) (node (lf 811075) (lf 3522841) (lf 811075) (lf 811075)))) (node (node (node (lf 4764852231) (lf 7896134315035445444742) (lf 3490135) (lf 4764852231)) (node (lf 88520954929301) (lf 999917878962077846) (lf 117658213859356) (lf 88520954929301)) (node (lf 15637749897) (lf 1908965) (lf 1876163) (lf 15637749897)) (node (lf 101167352135830) (lf 133605831098546) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 11476770955) (lf 129207314768011) (lf 3539303) (lf 11476770955)) (node (lf 121506840682645) (lf 1558296054712582170) (lf 15033171998) (lf 121506840682645)) (node (lf 97318524510375) (lf 136905372803241) (lf 138553095848026) (lf 97318524510375)) (node (lf 136902151184537) (lf 1693419987324829752) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 113811198713999) (lf 7583932433) (lf 3473785) (lf 113811198713999)) (node (lf 123708011454609) (lf 139103053766813) (lf 16107462768) (lf 123708011454609)) (node (lf 106114751783057) (lf 68727060930637) (lf 106114751783057) (lf 106114751783057)) (node (lf 450591) (lf 139104597409980) (lf 450591) (lf 450591))) (node (node (lf 10182981059645553156114) (lf 14295916693) (lf 9664151568) (lf 10182981059645553156114)) (node (lf 1026919682631073954) (lf 123709958095064) (lf 1597498) (lf 1026919682631073954)) (node (lf 12685058227) (lf 16040943791) (lf 12685058227) (lf 12685058227)) (node (lf 1859779) (lf 3227941) (lf 1859779) (lf 1859779)))) (node (node (node (lf 10134610055) (lf 729161) (lf 3318163) (lf 10134610055)) (node (lf 7969822190145161576596) (lf 66526426882073) (lf 138548935098396) (lf 7969822190145161576596)) (node (lf 129204361732267) (lf 1612345848116297766) (lf 15369617486) (lf 129204361732267)) (node (lf 66524279119897) (lf 68727597867061) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 13624270987) (lf 15906480269) (lf 3375473) (lf 13624270987)) (node (lf 10551681742394114621454) (lf 990912328639266970) (lf 15704342558) (lf 10551681742394114621454)) (node (lf 131403384938639) (lf 1630362445917470794) (lf 16108003440) (lf 131403384938639)) (node (lf 68723570745373) (lf 136905573990584) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 3288473613) (lf 63227757764691) (lf 3219847) (lf 3288473613)) (node (lf 811043) (lf 8265136760400524181660) (lf 113261375242286) (lf 811043)) (node (lf 106114751733905) (lf 132507057873101) (lf 106114751733905) (lf 106114751733905)) (node (lf 106115557171361) (lf 1949918) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 47830836387863) (lf 1540279456911474758) (lf 15369109520) (lf 47830836387863)) (node (lf 127005875314855) (lf 1859683) (lf 15033172026) (lf 127005875314855)) (node (lf 16443187381) (lf 1657386792527921200) (lf 16443187381) (lf 16443187381)) (node (lf 1679561) (lf 3162411) (lf 1679561) (lf 1679561))))))
set_option maxRecDepth 65536 in
private def p1346228 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114a217c46d085d 0x1154221454988aa 0x1154212454b88a6 0xcbc1d8445388a6) (w 0x1536217844e88ab 0xfe22a7c25b08e1 0x7e40748407083e 0x10ce1f384328aa3)) (q (w 0x154e0f981f70695 0xfca120c2410415 0x96c24143e987d2 0x214080819887e7) (w 0x155e106824c8aab 0xc9611183250675 0xdfa2acc17f0759 0xd5419783b70a96))) (q (q (w 0x51401f834e8ab7 0x118c23284228abb 0xfae1f584608abf 0x158625581c9098d) (w 0x103a213c429084d 0xab41e1440f888e 0xc5c18d8541036e 0x5860b081ea836f)) (q (w 0x10621e1c1d10951 0x134c00a441988da 0x106423044d38a26 0x135428a80148a27) (w 0x13dc266801489ab 0xc6418d83d4899b 0x104623684108a2b 0xed41418563889e)))) (q (q (q (w 0x7340ea84aa8acb 0x15a60a881e88acf 0x1044210456b838e 0x118e23284628adb) (w 0x7e22b7c15101ed 0xf941fd45718806 0xe841df43e581d2 0x15ce17283de87f7)) (q (w 0xf7a2b7c1550add 0x5640f2457586fa 0xc1e183834c8aef 0x106a2bcc2e707bd) (w 0x1196209841b88ca 0xa0c19084330829 0x60c08a80f68af7 0x15f609683bf0782))) (q (q (w 0x15fe07080e50329 0xebc15681b70afa 0x6ac06a81e703d6 0xab60bb8194836f) (w 0x15f62bf856f027a 0x129625281d509b5 0x7660ec81d30951 0xab42b744db894a)) (q (w 0xca22b7c57f0206 0xcaa194c10306f6 0xc822bfc1f103ee 0x137400a4581865e) (w 0x134400a44c98992 0xc0425f44d18a22 0x5e403c44dd8986 0xc5418d838e80f3))))) (q (q (q (q (w 0x41607081048a23 0x160e07e8155028d 0x161618b831b0779 0x14ba1f3c3e70889) (w 0x111624d853d058e 0x126e0938133069d 0x113c21cc46d0871 0x11b623684488a5f)) (q (w 0xfac224453d887e 0x112622783b687d7 0xf822c3c46308a1 0x41fa858988ba) (w 0xe6c262458b81d2 0xe2c236844e8b1b 0x1646114802a8b1f 0x22c6c58d098d))) (q (q (w 0x11021f0c3e307c2 0xe6c1e543e388c6 0x39c18a830a8883 0x10402183508617) (w 0x10e12d85228083 0x13022c9c25b0981 0x111c21d459582b2 0x49c09681448877)) (q (w 0x165e1cc83d6888f 0xf32205c45d0815 0xaac105459986aa 0x166e14f83b48557) (w 0x5222cec1270281 0x5f40f4459f8242 0x162420145a183d6 0xc22000c1f90002)))) (q (q (q (w 0xc22201c37b06ee 0x88410b4309862a 0xdd411982468443 0xb4e16983d88b13) (w 0x65a183c373060d 0x68404a45a382ca 0xd5419f40298052 0xaa615482aa8b4b)) (q (w 0xaae11780a7056d 0x19c032801b0059 0xbb410d824a8037 0x92e1ee824a8437) (w 0xf7a204c40903f1 0x15341db45a786ea 0x105a18ec32f063a 0x9c14944178852))) (q (q (w 0x6740f544298522 0x10a410c82908b53 0x86e1ee821a8853 0x6540cb80250209) (w 0x16b603881968b57 0xf521b9c37307bd 0x44419c43d58742 0x101e20381f88b5f)) (q (w 0xe3c1cb817b0759 0xdae1b583de8b63 0xbea2d9c1b903c9 0x3e418f45b58532) (w 0x65c01281948b6f 0x16ee0d683be8b73 0x1e2185c1f70615 0x39c184406b80d6)))))) (q (q (q (q (q (w 0x5ae072816a80f3 0xeaa136c1f504d9 0x39c18643098636 0x85e0f88216861b) (w 0x9ba091c0e30245 0x384083426f83ea 0xc9618b8324820f 0x156210cc1f10431)) (q (w 0xc6c1d643ab8636 0xd9e18c8366875b 0xcf219cc3170671 0xc641b4433d862e) (w 0xd9618c836486d3 0x100a19dc3170675 0x7c4110440381ce 0x7b60f6823083e3))) (q (q (w 0xd6a06dc0db01f5 0x37408d40fb8626 0x88606f83028237 0x15ba06fc0df0609) (w 0xfd4074423183ba 0xc161fb80e88607 0x7e2074c3f901d1 0x10041f741f9880a)) (q (w 0xfbe20083f086b7 0xffa1f8c45d0859 0x117c0fc43f588ba 0xc16226830483f3) (w 0x101a1f6c41f07d9 0x38400a43f7883e 0x3ae075801481c3 0x52073c0e70029)))) (q (q (q (w 0x39400a40e381c6 0xfe6251801481cb 0x521ffc4d70029 0x11cc00a440189b2) (w 0x1e00380f6802b 0x3da006c00d01ed 0x133c07b40118022 0x8860f7822081ef)) (q (w 0x88206fc1ef01bd 0xc3c06f41ef861e 0x1e60fb807881bf 0xc92110c3150619) (w 0xc54201430d8222 0x39e0fb80e6861f 0xfe207bc51701ed 0x14641ff4325895e))) (q (q (w 0xffe28d840087f3 0x15f200ac4790029 0x106c206440183ba 0x3400380e48807) (w 0xbe616082f8880b 0x9d61c88275072d 0xf34203c513056d 0x10360dd82c70152)) (q (w 0xaaa20fc1c503d1 0x1c4136442d858e 0xf8e1f183c884db 0x3400880070991) (w 0x117612e8392889b 0xf7c1bc825509bd 0x100e20182b286f3 0xad2218c4630861))))) (q (q (q (q (w 0x1194140445f8a26 0x98c14f807f056a 0x2a422f83ca88e7 0x103c122445f8376) (w 0x11ce0538472881f 0xd4423cc12b06d1 0xb1c23944a38696 0x115429785a488e7)) (q (w 0x117a264c39b0602 0xd5c2a8445f858e 0x8cc251435786b2 0x29c16382b48947) (w 0x1136271844c899f 0xb6616c82db0415 0xe2a07dc43d01f5 0x157c17941ef83de))) (q (q (w 0x88c19342db8796 0x1cc137443d8656 0x8f423c4073857a 0x79215ec34b06a2) (w 0x157c1e6434b835a 0xa9c151820a88f3 0x1ce03982b88417 0xef2055c0ab0575)) (q (w 0x46a151c3a9034e 0xf0208dc30307ea 0x8ec15c41af835e 0xb541ea42b9847a) (w 0xba415c820a85ab 0x82e10582d504d2 0x37e06f83f10605 0x128c15e820500e5)))) (q (q (q (w 0x45608a833880e7 0x7b62b8840b03d9 0xbca039c23300e5 0x6b40f3423388a6) (w 0x6360c683948573 0x2aa127c22d049d 0x98c14040ab84d6 0xacc232828484d7)) (q (w 0xaf60b181948567 0xbca16ac3a9077d 0xb6a1eac2cd08f2 0xe741ab42db859a) (w 0x5bc0f743f5873e 0xd542b8835707e2 0xf2416482cb0662 0xf2c1da83b108aa))) (q (q (w 0x118c210846d0736 0x5be21285490846 0x7be19981a1076d 0xd5a164c0a90569) (w 0xe3a165c3310666 0xf62198c27904e6 0xbb41ef433382ee 0x9b6139826c86af)) (q (w 0x107a139c4110891 0x7040f343f182b6 0xedc2a683208817 0x45c115801a883f) (w 0x444083406780ce 0x32e0658492820f 0x446037801f01c9 0x3920a9c1530705))))))) (q (q (q (q (q (q (w 0x95423e444980de 0x1196134839688a7 0x9a41c7817b072d 0x5360a680e888f3) (w 0x52223ec1030331 0xdfa251c0e301c2 0xefc196839907c6 0x16142a043e38782)) (q (w 0x89c111829689af 0x84011832a89b3 0x138e2c383c88047 0x162a289c3550791) (w 0xd42024c0470092 0x11da28bc34d0476 0x146e27c851984aa 0x14be26082510961))) (q (q (w 0x14322a6c3770b3d 0x13c427984ff036e 0x54400341b78912 0x544202455182aa) (w 0x49c091455982aa 0x15c625d80108adf 0x140c00680070999 0x3400383248afb)) (q (w 0x129a2b8c5710976 0x3840a143c38786 0x3dc006800701c6 0x161e128853e894f) (w 0x75e0eb81d509e1 0x162e0d584f18786 0x13e42cfc25308ed 0x15f6008857c8b4b)))) (q (q (q (w 0x129a2dec25109f1 0x95425844a78022 0x8bc20385988b7f 0x163e2c783b2880f) (w 0x11c22e0c4e30765 0x159c25445c384aa 0xcbc2e045c58b16 0xdc40a945c186aa)) (q (w 0xe4413a83aa82a7 0x17140e784f284eb 0x50a1d5c58b0ace 0x4ac1c1458b86e2) (w 0x8ce11983b48b8b 0x117a10bc43d042d 0x10bc18f445f84c6 0x17261b181528b8f))) (q (q (w 0x10a270c25309c1 0xb1424f404384a6 0x96c27f449f8586 0x173628485cb88ee) (w 0x173e284825b08ed 0x174624480c90929 0x1232206c22f0819 0xcea246c5350542)) (q (w 0x146c28444d989b2 0x5361fb814c8a37 0x1072240c2510901 0x100c122440f881e) (w 0x12641668536848b 0xfcc2a24403893e 0x103e20782b687e7 0x117224cc23d06cd))))) (q (q (q (q (w 0x114c29c445d8732 0x11ea24fc51d08a7 0x127c021c0430902 0x7fc10082e088f7) (w 0x100e20184448903 0xf620dac1b503d5 0x16fa222c3d70932 0x940a3449986fa)) (q (w 0x11241ee8025803e 0x16ba24fc199032a 0x14761de83bf044e 0x9e410085af0781) (w 0x130a13cc51d0612 0xb8c1c984b508be 0x4ac09781428613 0xcbc1bf412f87ba))) (q (q (w 0xe1c1b6833a88bf 0x6bc1e1436d8706 0x6cc2b341af866e 0x6bc2b883a9077e) (w 0x70c2bb41af8952 0x15c429ac4db0ace 0x6bc25483370772 0xf0c0d18534835f)) (q (w 0x8bc15b43b98952 0xbde24082f68a6b 0x41a240c12d0ae1 0x41e0028071032e) (w 0x1312124c24b0491 0x92e14c829b0782 0x27a29cc1ad0329 0xa7c24445d38756)))) (q (q (q (w 0x4cc1c145d58a1a 0x17660d683c08baf 0x79c0f581830901 0x1314240c1ad077e) (w 0xb9424384b3053e 0x13c40ea82990b6a 0xa6c14f848e8b6b 0x124414e853a891f)) (q (w 0xa84245448f891e 0xa84243448b8a52 0x16d424084c5096e 0x120627881d50532) (w 0x554248c1a903d5 0x159c27884810a53 0xe3403a816a8903 0x8b4207407582f6))) (q (q (w 0x123c245852a871b 0x122e0ab8470881f 0x13022dac17b0329 0xdf41b885bf8b7e) (w 0xfac1e445db87be 0x35c2ed847087d7 0xa8425984b705ca 0x159c24084c5053e)) (q (w 0x2322eec1d5090e 0x6542efc0710202 0x12c22f0c075032e 0x178e19082110aea) (w 0x11c42edc1d50bb5 0x17960ea80d705c6 0x10a614882230851 0x3e42258433063d)))))) (q (q (q (q (q (w 0x130c26e81950712 0x10a412e826900ea 0xdf41bb837b097a 0xba41968399095e) (w 0xa7425982e907be 0x16ec2ec85e5096e 0xa6424385dd035a 0x159c24084f103aa)) (q (w 0x10a6218831e8713 0x10c60f0859d0395 0x5540a880f70ab1 0x5ac1d0843103ca) (w 0x792218c19102f6 0x44225c151038e 0x12be0bd83a102d6 0x79426081570a9d))) (q (q (w 0xd5c258459d8aee 0x4cc253435784a2 0xd5c26083370706 0x12ec2ce81e10306) (w 0xf601e8142866f 0xcde0d68337096d 0xcdc1be83710a5d 0x131425985bb0bb2)) (q (w 0xa6425b82a1053a 0x101c2604337890e 0xddc1b884b1097e 0xd541f1435786fa) (w 0x95410f805f03da 0x175c0e5405f8532 0x5642bb81ed8306 0x9c41ab805f0982)))) (q (q (q (w 0xb2415b804b008e 0xfbc20c80b30162 0x6ec1e5846b08c2 0x12e425683c5058e) (w 0xe640ea84930152 0x6bc0e38576808f 0x654037816a8097 0x112c2b8405f8332)) (q (w 0xe841d4805f01fa 0xa642dd8047098e 0x11c406884b50182 0x13c41c4833701ae) (w 0x11e0ea84810ace 0x176a058c37707bd 0xd5c1ef40b385ca 0x6be26382c70376))) (q (q (w 0x131414f80b30965 0x35c2388487008e 0x159c24084f1066e 0x2a40d7404783aa) (w 0xb9425a80d10926 0x6b4262829f0966 0xe2419b8487008e 0x75427884810ace)) (q (w 0x130424c85728167 0xa7c25980b30b92 0x68c0d484c50ae2 0x35c2388047035a) (w 0x12042b38487066e 0x11e26d84f103aa 0xbec17e82e305c1 0x21401581ff0402))))) (q (q (q (q (w 0x70c0c085d30146 0x5440ab85710382 0x3540f381eb02aa 0x176426240b38756) (w 0xac259822b0536 0x174c0518085010e 0x5440ab85710302 0xeac0f381eb02aa)) (q (w 0x28e14c80b3096e 0xa5c17682530961 0x1764262829b0966 0x2cc25b822b044a) (w 0x26406984710532 0x73425584db0146 0x6be02381d50786 0x66407e81010055))) (q (q (w 0x34c1d58099035e 0x73425584db0146 0xae0ea83c3008e 0xa5414982ed0431) (w 0x16ec262829b0966 0x1ac100827704f6 0x65c05081030202 0x7b2035c2990332)) (q (w 0x5641b885770096 0x92c26285bb0b26 0x1ac04384b30536 0x34c06684710056) (w 0xa6405984b70146 0x12ac1e180470756 0xae26d81cd03aa 0x15c2023c0d30a9d)))) (q (q (q (w 0x1572025c1c50382 0xf40a3406b8242 0x13e11f804e807b 0x26614882230781) (w 0x82418b82af0775 0xf7a050c2030636 0x7dc11040a386f6 0x6be0fb830e8167)) (q (w 0x16ba0f6c28704d9 0x442024203862e 0x1ae1bb806a8433 0x16c204cc2a70131) (w 0x161428e421f8a22 0x88e18882ca8443 0xfd2039c37500e5 0xdc41ef42258626))) (q (q (w 0x92e1758588847f 0x1ca10cc0f70431 0x140c2be407385d6 0x9c62b7814084db) (w 0xc5c09984a70899 0x138213bc3850706 0x19c113847505f6 0x4c4099838706da)) (q (w 0xdc41b7844d09be 0x6a40d6827707ba 0x7ac0f485a10756 0xbca033c4f103a6) (w 0x9ee22c82cd084e 0xa460d181c303c9 0x48a14ac1bb07a9 0xac14a42a78256)))))))) (q (q (q (q (q (q (q (w 0x50c01e82a6852b 0xc7c1c884dc854f 0xedc1d6844f085e 0x62c19d84c50402) (w 0x7940ce81ad0346 0x3f425e80790096 0xac15380f90206 0x124c19684db09e2)) (q (w 0x7541a984c7052a 0xb2e0d181e48593 0xb8625d804b094e 0xc94009849f07bd) (w 0x6a407e805b00b2 0xd8425882e10b06 0x33c23882c904a6 0x30427882950926))) (q (q (w 0xe0c1a9838500ce 0x75426384db06e2 0x79415681ca84a7 0x6a40d184a6855b) (w 0xaa615485ba8593 0x92e173824b05ed 0x12cc261858d0611 0xdac1728391020e)) (q (w 0x92c02e8145068a 0xaa4186833b044e 0x131c24983250026 0x3bc0bb818306be) (w 0x40c08081e50396 0xd8425d82c9055a 0x13c41b883850706 0x65a083c1d509b6)))) (q (q (q (w 0x92e1ef82e5011a 0xab408081070016 0xb240f281cb02ee 0x75425d84f106c2) (w 0x41e26d83710706 0x12c211fc23f09b5 0xb8c17384b5081a 0x41c25f823f03aa)) (q (w 0x35406b80d10926 0x7542638253096e 0xdc41c1835300ce 0x3f4253406789b6) (w 0xd8c1ae83b9054e 0x12ec1b8838300ce 0x159c27881d509b6 0x7940bb819680cf))) (q (q (w 0x512083c2c9094e 0x412129c3710b8a 0xe02002c16b000a 0xe0a082c3170632) (w 0x4cc0a942a9854e 0xbde1b8838285c3 0xc9217ec01f0331 0x6640ca82fd00de)) (q (w 0xc360a3803d0613 0x2a41638407097d 0x12c402e84b500d6 0x136c06b82e705c6) (w 0x75403384c10ace 0xb6c25b810107be 0xe6407e804b0926 0x136c18681030442))))) (q (q (q (q (w 0x3040f281b900ce 0x159c27881ad03d6 0x111c09981d50056 0xe8426381830396) (w 0x40c07e82210096 0x159c0d681e5061a 0x13c403381d509b6 0x2a6081822080d7)) (q (w 0x60c13c81c70ae1 0xc34054810301fa 0x6b41a584d709b6 0x19c0ea806b0ace) (w 0x232035c4f1075e 0x14c2e14287850e 0x1bc26084b1064a 0x4fc0cc819505fa))) (q (q (w 0x13c40d681d506fa 0xa1c1c7413f89b6 0x49c091816b0006 0x6540a0806f02ee) (w 0xd2c2dd80a90136 0x9020b5c1ad03d6 0xe8c05c809906ca 0x49c01b80450742)) (q (w 0x50402f843100ea 0x6b426b81eb032a 0x2241a58183075e 0x103425a4045801e) (w 0x131c13c835508ca 0x12c2b884930896 0xc9402280fd0322 0x135c1ee80890116)))) (q (q (q (w 0x12fc1bd84c1075e 0x60c0ea837d0962 0x136c1bb81af02d6 0x19c03581ad027e) (w 0x1782022c4f10696 0x13742ec83970136 0x6441908323065a 0x136c27881ad01f2)) (q (w 0x1ec14184150866 0x1d601581d50966 0x1bc21885130ac1 0x104c2318075032a) (w 0x11425982110506 0xac03d816b0732 0x6e41d784d7039a 0x12f40d784c1027e))) (q (q (w 0x12c41bb84bf06f6 0x7ac0ea84db06fa 0x1ac278834b035a 0x35c2e1404580ce) (w 0x131c16d8075896e 0xe6402584af0926 0x6640cb80a901fa 0x13041be84b1008a)) (q (w 0x135c0dc80c109b6 0x7540d6834b03d6 0x13c41d780670056 0xcf2022c56700d6) (w 0x11c2025c327087a 0x15602a805b0b7e 0x47c059816901c6 0x6a402583150592)))))) (q (q (q (q (q (w 0x19c0ea81990336 0x13c42bf8567008a 0xdec0a3803d0286 0x30411984b680b7) (w 0xf7c0f482c105ea 0xd041aa84c707b6 0xe641da844f0872 0x13042b3802b0726)) (q (w 0x1140ea84c500ce 0x4ac17f80b3097e 0x15c4025811f024e 0x1c40ce81a90346) (w 0x7c22480e3032a 0x50c01e811900b6 0x7541bd857f028e 0x159c022806709e2))) (q (q (w 0x664088819480b7 0xc5403c811f0592 0xf40a1814703ee 0x19c0ea805480d7) (w 0xe5a02ac1d5064a 0x1540b4819b00e2 0x16c035803d028e 0x7e202ac4f10ace)) (q (w 0x12cc1fe828104be 0x42c10e808901b6 0x1ec00f8095064a 0x13c40e8802b03a6) (w 0x640ea84b9095a 0x58c2cb838a8033 0x7a406080190336 0xd0411c8355098e)))) (q (q (q (w 0x10e4236831f0686 0x113c1ad8411085e 0xcbc18e83b708b6 0x12f426184dd097e) (w 0x75426084c5090e 0x11403384f10056 0x4ac1d5819d0ace 0xf402d811f024e)) (q (w 0x1540a18119028e 0x7540d481a30ae2 0x754184856709e2 0x6601e814709e2) (w 0x84419782730505 0x159c128807480ab 0x641be806b8962 0x1c60ea80670982))) (q (q (w 0x9442cc82f9096d 0x11440e38463098e 0x6a40dc83b70ae2 0x7ac0f485a1033a) (w 0x12fc258832f00e2 0xdf426084c5097a 0x16c00c83dd06ee 0x19c278802b03aa)) (q (w 0x6a00cc567008a 0x7a414b8131054a 0x95425b847105ca 0x83410884b304a2) (w 0x3e4227842f0642 0x130402284c5065e 0x63c08184bd00ce 0x159c0d185710756))))) (q (q (q (q (w 0x754278801901fa 0x51409480648037 0x12dc12d847100ae 0x6c258837d0af2) (w 0x3f42b381a30ae2 0x1314197802b076e 0x12f403384c1008a 0x75427880190206)) (q (w 0x159c2d4856703d6 0x5bc0b980de8037 0x16e212854908aa 0x794032c1c30ae1) (w 0x112c03240718896 0x1304035801a80cb 0x12d2035c1d500ce 0xb0416380a50576))) (q (q (w 0x9fc05a80af04ba 0x2441f784170092 0x10dc21a807d0102 0x12b401585810af6) (w 0x68419784b90942 0x75426384c5033e 0xdfc12b814c8093 0x113c22a839d044a)) (q (w 0x178a03ac32f087e 0x1f60ea84c5065e 0x1241078075085e 0x7940dc8065098e) (w 0xac0ce81a1033e 0x12b406080fd01f2 0x19c26084b90942 0x40c25e8045098a)))) (q (q (q (w 0x1ac17384f10032 0x35c23880d5090e 0x6c2b380d10926 0xb9c03e404983aa) (w 0xac1db844f085e 0x1960ea84c5065e 0x19203ac2e70ae9 0x12f402280f90092)) (q (w 0x130427880190206 0x12603581d500ce 0x93416282eb0969 0x11c406780570926) (w 0x834213825b05e6 0x7541db841f08b2 0xdf419780c10056 0x12d4175824c80cb))) (q (q (w 0x83423882c500ae 0x109c2c0825b05e6 0x7542278459085e 0x171a03ec37d0056) (w 0xd541ac842100b6 0x6ec166829505e6 0x121a02dc32f0056 0x1f402d81ef008e)) (q (w 0x128425680c10056 0xae03281d50972 0xac24980cf0a9d 0x1940ce8071098e) (w 0x3e42b38049096e 0x114262801b01fa 0x13c400c8103097a 0x1ac0ea80670982))))))) (q (q (q (q (q (q (w 0x12cc17685748033 0x136c03581d50032 0x96c24585668033 0x6e26d801903aa) (w 0x11c412a80750961 0x6c2b384b702ae 0x6e26d801903aa 0xae1a6851706d1)) (q (w 0x154400680110945 0x1160a8815501ee 0x1c006801107fd 0x85c19540478a82) (w 0x6c2ca85668093 0x660ea801909b6 0x12a200dc35307a9 0x3f4136405b8032))) (q (q (w 0x1960e081c5032a 0xaa2033c01903be 0x5640338577031e 0x162a033c06f06e2) (w 0x414164818f023e 0x15da035c37102b2 0x1bc033806b00ca 0xf5428740658032)) (q (w 0x19e00c835306ba 0x9dc1ea81c30a1d 0x3f40c785770372 0xe0c1a981350032) (w 0x15da038c37102b2 0xa9c03580670372 0x19424a838300e2 0xdc40ac84ff053a)))) (q (q (q (w 0x22424484fb0182 0xab2032c0190106 0xa9c08f806b06ba 0xdc40ac83830b16) (w 0x8442bc84f880cf 0x3e408185050af6 0x1ec1c2832d00ce 0x6427d815906e2)) (q (w 0xefc0c1827680d7 0x63c14c85d50aee 0x344033806b01fa 0x22404184fb00ca) (w 0x5641b881350032 0xb84164406589e2 0x4140f581e903ae 0x1332033c37102b2))) (q (q (w 0x9400c818f007a 0x15da035c15906e2 0x19c032806b05c2 0x354125407180b6) (w 0x94266803d0322 0x194035815906e2 0x1f600c805b00ce 0x18c040c22b0059)) (q (w 0x14c0a28037070a 0xf407e802501b2 0x6a01bc15906e2 0xefc28682f70536) (w 0xdc043809b09f6 0x1254287807d09fe 0x9b40c181c10386 0x64266803d01fa))))) (q (q (q (q (w 0x5641b880250182 0x19403585770372 0x13c4038805b00ce 0xde02b80628037) (w 0xdc402b857901b1 0x564082810680cb 0x13c407e801b06e2 0x15ea035c57705c2)) (q (w 0x122410885d500fe 0xba426c40718032 0x1414196807109f6 0x6427c83850032) (w 0xc0413a850a80e3 0x10b420e843b067e 0x13e403884fd045e 0x3e41b8849500ca))) (q (q (w 0x141c28783ab0a0a 0x1692032c0790032 0xe4428540718032 0x1f628783990736) (w 0xc7c05583010a15 0x13f4217832d05d6 0xb04161844f070a 0x133403e8233076a)) (q (w 0x13fc150807100b2 0x1e403280cf01a2 0x143c1a983610a0e 0x94c2e481530a1a) (w 0xb240d6818b0912 0x1414035819d0756 0x3e407e81010206 0xdc40ac81050032)))) (q (q (q (w 0x6c02d80670182 0x4ac0a9406589e2 0x1940cc40678592 0x414033801b09e2) (w 0xdc4032858b09e2 0x21c0cb401b82b2 0xa84166823280cb 0x6e00d84da80cf)) (q (w 0xd5418084290791 0xa7c108857a80d7 0x1f612c83f680e3 0x1c006801101cd) (w 0x14f41bf4089862a 0x246180832f0716 0xeca04cc15503c9 0x9a41c740a5865e))) (q (q (w 0x2be14f826a8157 0xbf205ac35106cd 0x85412440218042 0x36e08081488173) (w 0x1aa06fc37706a1 0x652035c39b065e 0x11741e540e38206 0x157c22040e7856a)) (q (w 0xfac1c5410785e6 0x3400384d08217 0x652088c51f0022 0x64136412982ca) (w 0x5261d083bc827f 0x13ea0a6c105094d 0x54e24484a900fe 0x79a00ac00d0029)))))) (q (q (q (q (q (w 0x6427f416b8386 0x5ce0e7805a82df 0x63e06b815703d1 0x87a0c8c01909f1) (w 0x66e0fb81f503fa 0x4ba0adc15b03d1 0x8dc1a8412f8206 0x5a42d68396835f)) (q (w 0x8e01180488377 0xf52024c2cd092d 0xc1407d41cd8192 0x118c20d80e681f7) (w 0x73e06881e681cf 0xefa0e8c2f90b31 0x15da0e9c3a50366 0x16420bac17702ea))) (q (q (w 0x60404f809d003a 0x94224401d82fa 0x40c23e8195007a 0x5fc0be83d6804b) (w 0x27e01e849e813b 0xfec0a482270229 0xce411383be822b 0x6520bfc2a30752)) (q (w 0x17a0c0c17702fa 0x740c941d781fa 0x2ea00ec17701de 0x40404f404f809e) (w 0x9bc15f40098012 0x7e607081948327 0x14520fec007001a 0x81e103820905be)))) (q (q (q (w 0x10a07fc0ff00bd 0x4400a42098486 0x8640fe4015800e 0x7e607281f883fb) (w 0x6960d2816700c9 0x1422011c3dd0045 0xd54291421584a2 0x85427c42178a42)) (q (w 0x8761088504842b 0x34003801107f1 0x896099834c843f 0xaaa117c3a50779) (w 0x5a40724237858a 0x1424052850c81cb 0x31c23740a58a0a 0x70c22240c78186))) (q (q (w 0x754263416981e2 0x440fe41d58a1e 0x32c23840f781ee 0x20c07040c7818e) (w 0x32e0cb81950b72 0x44006800709a5 0x3140618484800f 0x121c0648492801b)) (q (w 0x14fc10f400d801a 0x10c067815a8023 0x1e29880068187 0x52064c2a10a19) (w 0xbb427c401588fe 0x32424440e189f6 0x103c174848c8193 0x12429641fd85e2))))) (q (q (q (q (w 0x126178840305d2 0x6d60af80cf0369 0x4420b0c1a902c1 0x714061421f84a2) (w 0x9060c0805e8187 0xfc210cc4d70431 0x64286424b819e 0x3fe07780fe849b)) (q (w 0xe841fd81ed071d 0x9c14581f083db 0x94e04185a283e3 0x9a62c2827900bd) (w 0x17a137c1770b55 0x1412002c5ab000a 0x34c24142738032 0x9de00c85ce84eb))) (q (q (w 0x143424a839b00cd 0x64244850f0a16 0x202033c0190ba2 0xb9c0c84081822e) (w 0x261ee8008822f 0x27a012c37b0049 0x37408d409f87ba 0x3ee18980fa81bb)) (q (w 0x9e200ec17d0039 0x57c248411b8b0a 0x5ae0d1816a82bf 0x13ea0bec1f5071d) (w 0xb1c24a41918baa 0x6a409f41f589fa 0x7040e2804684f3 0x9fe00c8508808f)))) (q (q (q (w 0x136a143c0190a35 0xa2e0d480ef03ae 0xc0407c82bd0215 0x1ae035839b06aa) (w 0x13b427384ef09ca 0x1152085c4eb09d2 0x115214ac45f0a96 0xe6c14a429789c6)) (q (w 0x55c2e7429586aa 0x6426d84ff03ca 0x6ac0ce8066853b 0xa740b78277019e) (w 0x40c1bd804a853b 0xa8e00c85cc8097 0xa9627d829b09fd 0x1424282829f0529))) (q (q (w 0x122427d850f0a16 0x91a14ac0190a0e 0x13e4116820d06fa 0xe6c02a84c90aca) (w 0x142428281530baa 0x141c27d850f0a16 0x52c0f2819d0032 0x764252824d052a)) (q (w 0x13e2123c29d01aa 0xa0c27e821100e6 0x1154227841104d6 0x14140a9829f0736) (w 0x13ec287850b0a12 0x64185850d0912 0xa7406a824700e7 0x13a41bc8474848f))))))))) (q (q (q (q (q (q (q (q (w 0x91c1b980b30096 0xa2c0ec829d01ae 0xa6c1aa83d4848f 0x143c28484ff092a) (w 0x9ae00c850709f6 0x71409f42958182 0xa560dc82950382 0xf5412d8275091d)) (q (w 0x151c29d80c1093a 0x15142a18355008e 0x6e414a852b0a8e 0xa6c1cd82da808f) (w 0x143c28584ff092a 0x3040dc801909f6 0x9d4066807284eb 0x136c0518047049a))) (q (q (w 0xa5a023c2470516 0x14141aa85d50736 0x13ec287850b0a12 0x6e400c82758a0e) (w 0x92039c073049a 0xa2e081837b0afe 0x11c06a8073094a 0x76412381df03c2)) (q (w 0x6403384fe808f 0x12540e6848880cf 0x73600c850f09fe 0x4fa023c01b008d) (w 0x7860a881550346 0x22411881a303cd 0x5440aa804b062a 0x91e0ab82a28113)))) (q (q (q (w 0x19a14ac3770699 0x91c0f5819d0356 0xa5e0e0813e80cf 0x55403381e103ce) (w 0x71413c429d82a2 0xa742d081e903d6 0x19e02384db00ce 0x2240f0807303cd)) (q (w 0x1ce02381d9094a 0x84c10782d10001 0xa0c220825f04ce 0x114420884630502) (w 0xe6c0178455089e 0x13d42658495099a 0x143c28585090a02 0xa64139801909f6))) (q (q (w 0x1ec041808505f6 0x5440ab81cb003a 0xa5c0d581e70372 0x2240a8815500ce) (w 0x6ac0f381d9094a 0x6da000c04700e6 0x1cc04780010032 0x19c17881db0312)) (q (w 0x6414a82748003 0x6e409981270616 0x9e40e2824d0396 0x7a42d081d9094a) (w 0x11c00081eb0356 0x60ec84a50146 0x5641b885a10299 0xbda00ec161094a))))) (q (q (q (q (w 0x5740f484a50266 0x7640238001003a 0x76412384a48003 0x15ec2ab84f8805f) (w 0x3e409d813d00e2 0x17540b3832f032a 0x9b4282848902a6 0x11e00c84fb0a12)) (q (w 0x5440aa81e3049a 0x19e0ec8001094a 0x28c03380d5005d 0x1252017c1d9094a) (w 0xcbc06783b704f6 0x142427f85050b9e 0x19e28680c10a1e 0x156a038c40f0032))) (q (q (w 0xd6c283809500c2 0xedc27c845b0b4e 0x11dc2ea832f00aa 0x1424282848902a6) (w 0x6428684fb0a1e 0x6ac03880d700ab 0xbc06081e5033a 0x1862ba84f8805f)) (q (w 0x1424038c4ff04a2 0x84403040738032 0x1022041c4110506 0x115412c8257073a) (w 0x4941f28083089e 0x20e26584f50a02 0x6040cb85df0729 0x20c0e5818302ce)))) (q (q (q (w 0x15423b819f0342 0x1cc06880d702a6 0x142428284890322 0x6428684fb0a1e) (w 0x129405880790182 0xbc0ef800103b2 0x64135850c80ab 0x6e402a80cd01aa)) (q (w 0x76425280b1005e 0x76425280a30182 0x118c0dc81d0805f 0xedc0a5845103d2) (w 0x11a02ac32f0ab6 0x6740f5815502a2 0x1424287850d00aa 0x141405885070322))) (q (q (w 0xbc25280710032 0x76400080190a12 0x6a4093826c8003 0x942d081e90286) (w 0x4044810306f6 0x764252801909ee 0x7142b44001805e 0x3d420083de808f)) (q (w 0x4fc0d581eb03ce 0x6ac0f5815502a2 0x764252802f0002 0x16dc0ca4001847e) (w 0x24421f8163085e 0xe6c180835506fe 0x13ac273802f865e 0x13a427684ef09ca)))))) (q (q (q (q (q (w 0x1560a581e303b2 0x1c60ec85b30215 0x1ce02f810f0009 0x79c03980ef04dd) (w 0x4fa02ac07100aa 0x1412038c15102aa 0x142c2848507005e 0xbe0a580190a1e)) (q (w 0xfcc29280750a75 0xbc2a2848304aa 0x1412017c05502ae 0x142c284850700d6) (w 0x75412681b90032 0x136a017c02f03ca 0x37202ac1a300e2 0xd0422f81090066))) (q (q (w 0x10e41f3831f067e 0x113c22b8171085e 0x170409280a50b1e 0xe6c19783550602) (w 0x1404283850504da 0x64287850b0a12 0x68c0ce84db026a 0xbe126802f0352)) (q (w 0x13fc01e837d0b79 0x664068808b0892 0x3b407e81cb032a 0xa8427f403389ee) (w 0x1ae00c8489039a 0xf341cc80ab03e9 0x95403040738792 0x71403580d708ee)))) (q (q (q (w 0x7940dc803304da 0x141c1aa807103d6 0x426d80190a1e 0xadc12784f88067) (w 0x12540fa80a7085a 0x7040e7406189fa 0x13fc190820d00c2 0x10fc12d8419085e)) (q (w 0x4f409d845f08ee 0xd54197814b02ae 0x1064267406181f2 0x1cc1ca846104ba) (w 0x6e40e08183092a 0x13f402d806103ca 0xcc0b38479032a 0x141c1aa802f00f2))) (q (q (w 0x426d80190a1e 0x34c06a85ca8067 0xcc0d2807103d6 0xbc000801909b6) (w 0x154019c27f04e6 0x13fc064806680ab 0x9740c6829280c3 0xe6405584fd099e)) (q (w 0x110c20c85490766 0x156c22f8299087e 0x19e1aa832f033a 0x1ae1ce82cf078d) (w 0x1c6074825700f9 0x132c27a8501037a 0x1cc2548067029e 0x34423b849500d6))))) (q (q (q (q (w 0xd540ce806101ae 0x68c13681250356 0x71403940618352 0x403081e90372) (w 0xd5402a802f00f2 0xcc0d481a304da 0x11dc0a780708003 0xa8427f82fb01ae)) (q (w 0xedc1ce839f0532 0xf9c2a4837f0766 0x494000846908ce 0x13d4265826d0912) (w 0x6ac0d1819d0a02 0xd5419780330352 0x6428340018032 0x9fc13981d50002))) (q (q (w 0x2c426d4001849a 0x3bc0eb40018002 0x7140a881e4805f 0x1560d480fe8067) (w 0x600080a309b5 0x1860d481550049 0x102a000c01b0001 0x6a401740678346)) (q (w 0x1c6069859e80d7 0x9fc00c85bd09fd 0x1f6152850c80e7 0xdf403980d7050d) (w 0x4fa039c4db07be 0x1cc2b5816b0a52 0x611f84db0002 0x6ba039c1c702b5)))) (q (q (q (w 0x6427e40838242 0x23e0bd83328113 0x2461fc825109a9 0x2560ff820105b9) (w 0x149c29082170681 0x2ae0898114814b 0x5f200fc01f01b5 0x59c10c40d583ee)) (q (w 0x69c2da83be81b7 0x3b6059832a81bb 0x92207cc06501b1 0x3fe19580b30692) (w 0x3fa016c2290059 0xaca07fc139026e 0x23205ec245017a 0x158c2cd4109803e))) (q (q (w 0x13ca057c0af0736 0x15b4141410b8032 0x7b410583fa8227 0x42e0b9810a824f) (w 0x1fe14f807f0501 0x1161ee8045028d 0x12240a980af0a19 0x640ce83ab035a)) (q (w 0x72c0688528815f 0x5dc1c9413d81ee 0x47c11241478306 0x6a409e414b87ba) (w 0xe3209ec50304da 0x14405385050422 0x111c24a81f5060e 0x47c0e281330936))))))) (q (q (q (q (q (q (w 0x98c2858147027a 0x45c02d83dd04ba 0xb9427d84f109b6 0x6428782e309fa) (w 0x8b410e80bc829b 0x4cc24d81f5060e 0x6427e811f038a 0x8442098284817b)) (q (w 0x141403d80a701ce 0x38c0cb849503ea 0x4f40d181770382 0x45c02d83dd017a) (w 0xb9427d84f109b6 0x6428782e309fa 0x143203dc14d0372 0x2a424a848908e6))) (q (q (w 0x60c0bb81c10196 0x52c015813d0242 0x2bc12081030616 0x16c1ee807b0a16) (w 0x13ec27884db0036 0xb8c27e84f705ca 0x9b2015c0190a1e 0x344023852900ce)) (q (w 0xac203850680f7 0x6c28481170372 0x16c27e8495014e 0x136c278807b03ea) (w 0xae17180190a1e 0x45c015818f0a31 0x6426d801b0a12 0x1cc0b5826c8057)))) (q (q (q (w 0x95423b80d702be 0x6427885090056 0x262015c01b022e 0xf402e405b8352) (w 0x8ba02ec58301fa 0x6fc18140738366 0xb4c06c407b837a 0x2661e983cf05ae)) (q (w 0x37a057c2270671 0x18a05ec2350242 0x2e417740818102 0x16140d880a08173) (w 0x5612d80148143 0x32e1ee81590209 0x6ac06080c90465 0x64225856b033a))) (q (q (w 0x4162bb824681a3 0x344136809d0522 0xf5c1cc805b0032 0x27a04ec3db0582) (w 0x3460aa80fd0352 0x50c04f85530245 0x55407e81a9007a 0x77407b403d87ba)) (q (w 0x161a08bc3dd094e 0x70c08b80cb8196 0x81c175851f038e 0x7240e1803d022e) (w 0x27a04ec09d038e 0x3f40d4802f01aa 0xf440e1811702aa 0x4208bc319038e))))) (q (q (q (q (w 0x129c0ac8157002a 0x2e416c401587ba 0x8406c8099068e 0xf74042808b003e) (w 0x66414881570632 0x15dc0bd816902d6 0x654047809d022e 0x164021401f8346)) (q (w 0x7c0fc80858a9a 0x5a4094829102ae 0x27408b857702f6 0x13da00fc1a3032a) (w 0x2d200fc01f0032 0xf740fb81f303f6 0x61c1e7804e811f 0x65c06c806d00d2))) (q (q (w 0x13e0fc816504a6 0x7fc11d821b0085 0x4ec081810102ae 0xa4400f8137011e) (w 0x16c00a81a30aee 0x1a604e81170632 0xbbc01c80bb01f1 0x20c06f8041017a)) (q (w 0xf641d381850616 0x25c06c403987ba 0xe41e78187016e 0x2f40214039832e) (w 0xd9c01c81670616 0x23c027810300d2 0x7c0808577026e 0x5ac0d1829102ae)))) (q (q (q (w 0x45c18c805b002a 0xd8c13b4015813a 0xe600c8214803f 0x4ac0a2801f00ae) (w 0x27400a815106c6 0x31a00ac24d07ba 0x3040d581eb02ae 0x11c09f400d801a)) (q (w 0x14a4006801f80ce 0x7a020c4a50182 0x27a00fc4a50a52 0x3f40d4802f0336) (w 0x15e09f804f82aa 0x5dc0f281570085 0x68c03282ed02ea 0x33c2bb85ce80cb))) (q (q (w 0x15c0d1801f0382 0x19e25280150032 0x68c0a3810503c9 0x88c29a80fa80d3) (w 0x6fc070810d0472 0x98411983b1078e 0x142c1cd810704c6 0x29c12e82b700d2)) (q (w 0x5b40338495099e 0x106426584f500ae 0x152421184630842 0x143c16182f3084a) (w 0x5412680410032 0x19e00c84a9094a 0x19c064806500f9 0x129400a80570032)))))) (q (q (q (q (q (w 0x6ac03881ea80af 0x93414d80c901c2 0xd8410a406582a2 0x141c116811f069e) (w 0xf740538237056e 0x1254125859e80cf 0x38417684a900ce 0xfb403b406789f6)) (q (w 0xe741cf826501d2 0x166c03f80290126 0x67423b848902a6 0x7c019824b019a) (w 0x132c2808125015a 0x1524208842b06b6 0x1064033827d084a 0x143c16182f30842))) (q (q (w 0x39a00fc4a50082 0x7bc0f2818b00f6 0x1424223804507c2 0x6c02880170062) (w 0x12240a98283017e 0x54407980f107ba 0x9f426584f50a02 0x1640724017814e)) (q (w 0x7940dc844701ce 0x142c00b81ab0aaa 0x133c15b826304ca 0xbbc00f8495014e) (w 0x108c27b815107ba 0x1524208842b07d2 0x1064033827d084a 0xb0c03282f30842)))) (q (q (q (w 0xac402080570a1e 0x12a42528015049a 0xe0c01c40178032 0x5441ee81e50266) (w 0x44c179401f85d6 0x12240a980c50422 0x141427d84a909f2 0x304023800c8053)) (q (w 0xa40d5801e801b 0xba4175801900fa 0x94413f401f8112 0xedc1968381014a) (w 0x108421284390a92 0x6ac17f81fd05e6 0x8c08c811f033a 0x15fc0228143013e))) (q (q (w 0xba400f812f0206 0x9341ee808905d6 0x340a880f301e2 0x6c061401f802a) (w 0x13f416682eb092a 0x5400b850f003e 0x13e200fc019026a 0x9441158477006e)) (q (w 0xa642ec820304b6 0x2a4284839905b6 0x3428784950036 0x9404f81b90262) (w 0x6b41a5844b0066 0x54400c84f7003e 0x2cc025400d82de 0x38c06e854d02ce))))) (q (q (q (q (w 0xb2a00fc1a30206 0x65c0ba8177048e 0x56412340238346 0x34c00d80428063) (w 0x125417582cd0052 0x6428784fd00fa 0x7040b78135002e 0x68c018829103ca)) (q (w 0xa400d82208053 0xc40f281830302 0x7f408340298346 0x93400b85370a66) (w 0x21c02481470b76 0x9f4174828d0512 0x6e40e081830052 0x4d4018829103ca))) (q (q (w 0x30401181a302de 0x81411e81928053 0x2cc177834f06d2 0x12c09c8059007e) (w 0x37400f803b002a 0x1554043809b01d6 0x8c077816f001a 0x15fc01281590252)) (q (w 0x38c0b3810307ba 0x10a019c1a30052 0x234084802701fe 0x59c0ac812902de) (w 0x55c011803301c6 0x40c1ee857f004a 0x2ea013c1a30052 0x7c01d8095006a)))) (q (q (q (w 0x3740758015067a 0xa3c144808b0652 0xcc06c802705d2 0x4a40ac815702f2) (w 0x15fc01280e30462 0xf7401180290206 0x68c07a80ef02de 0x7c01881ea803f)) (q (w 0x28407b401f8346 0x8e00f800d035a 0x5c00382eb043d 0x4d400e80110046) (w 0x5bc006801f0a52 0x6b426b80f68023 0x1c02b801d875e 0x4d4294801105d2))) (q (q (w 0x4600f816f001a 0x72c00481b500b9 0x16c0aa803d022e 0xebc0d684d701ee) (w 0x1a012c2ed07ba 0x9400a8017009e 0x5bc006813505d2 0x78c2534025803e)) (q (w 0x44406583dd01ee 0x5c027800705d6 0x5bc0068135002a 0x232003c011003e) (w 0x240cc8013019a 0xf406881170396 0x8c02d815501fa 0x440128007035a)))))))) (q (q (q (q (q (w 0x136c003c00d003e 0x43c055805e8013 0x1d400383de801b 0x13c426d84f906fa) (w 0x80a008c0190216 0x74c0398539044e 0x6040f3401382ce 0x6c08540158346)) (q (w 0x6e0d3817e802f 0x200fc0090001 0x32000c01f0056 0x360778001035a) (w 0x6b419a814900a9 0x74000401f8002 0x3600f800c803b 0x26c1138127055d))) (q (q (w 0xfec0a483310332 0x7c03580fd00f2 0x135c22580b1003a 0x7e00081ad075e) (w 0x59c0f8837b01d9 0x90c07782d50036 0x6b40cc85390022 0xe8406a40238002)) (q (w 0x2a426d401f803e 0x4b400e80150306 0x415c81ad03d6 0x6600c8518802b) (w 0x4400a815f04fe 0x5406b8018802b 0x1200ac27f0022 0x3400d801d0896)))) (q (q (q (w 0x1600081ad022a 0x7426d801f005d 0x7ac14881c70012 0x5400081ad0696) (w 0x2c4011801c8013 0x6b42258103000e 0x1400680150002 0x2c2002c4db0012)) (q (w 0x2626d8015000e 0x5ec06e80af0779 0x140d6826900d6 0x136c00a80070146) (w 0xd2a006c0010a72 0x84004855104e2 0x4c0d683af09ae 0x5400380a3001a))) (q (q (w 0x1bc048800109b6 0x6b400885390332 0x6ea004c0150002 0x440488001035a) (w 0x28c03c80090202 0x3626d8015000e 0x7940ab820902dd 0x14006811b0306)) (q (w 0x28c0d682210022 0x240008015000e 0x136c00380b109b6 0x5423d4007802a) (w 0x18a004c0110486 0x13404085d9005a 0x88407e8183003a 0xd2c00380530006))))) (q (q (w 0x6b40ab81eb01a6 0x72a001c0090002 0xc0c08141023a 0x14c1a581eb019e) (w 0x1400081ad02ae 0xe26d8009000e 0xcac059808508a5 0x156406d80dd03e2)) (q (w 0xdec030815102ae 0x14e40cc84db0516 0xebc26b80110486 0x3c00a8001035a) (w 0x600180070016 0xc000810309b5 0x8584f1002e 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1346228 : (runProg 5 (evenMask 217) (s1346228,get4 s1346228 0) p1346228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h40 h55 h59 h61 h79 h93 h95 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1346228 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1736 98),Z3620,(R (R u1 Z18 1) u2 2)⟩,⟨Z521,(R (R Z2193 u47 47) u59 59),Z3914,Z521⟩,⟨Z960,Z2499,(R Z4057 u93 93),Z960⟩,⟨(R u82 Z1331 82),(R Z2907 u128 128),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u98 Z1827 98),Z3758,(R u65 Z126 65)⟩,⟨Z615,Z2242,(R Z3961 u79 79),Z615⟩,⟨Z1065,(R (R Z2619 u55 55) u59 59),Z4109,Z1065⟩,⟨Z1414,Z2992,Z1414,Z1414⟩⟩,⟨⟨(R u65 Z237 65),(R Z1955 u104 104),Z3827,(R u65 Z237 65)⟩,⟨Z777,Z2329,(R Z3977 u79 79),Z777⟩,⟨(R Z1176 u95 95),(R (R Z2722 u55 55) u61 61),Z4150,(R Z1176 u95 95)⟩,⟨Z1538,(R (R Z3122 u123 123) u128 128),Z1538,Z1538⟩⟩,⟨⟨(R u40 Z372 40),Z2070,Z3873,(R u40 Z372 40)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2380,Z4025,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1226,Z2783,Z1226,Z1226⟩,⟨Z1646,Z3317,Z1646,Z1646⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1742 98),Z3641,(R u65 Z27 65)⟩,⟨Z554,Z2203,(R Z3924 u93 93),Z554⟩,⟨(R u18 Z971 18),Z2537,(R Z4061 u93 93),(R u18 Z971 18)⟩,⟨Z1341,(R (R Z2933 u59 59) u61 61),Z1341,Z1341⟩⟩,⟨⟨Z158,(R u98 Z1840 98),Z3763,Z158⟩,⟨Z628,Z2261,(R (R Z3965 u79 79) u93 93),Z628⟩,⟨(R u82 Z1108 82),(R Z2645 u123 123),Z4115,(R u82 Z1108 82)⟩,⟨Z1425,Z3004,Z1425,Z1425⟩⟩,⟨⟨Z261,(R Z2006 u104 104),Z3833,Z261⟩,⟨Z790,Z2341,Z3982,Z790⟩,⟨(R Z1181 u95 95),Z2745,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1542,(R (R Z3199 u61 61) u64 64),Z1542,Z1542⟩⟩,⟨⟨(R u65 Z434 65),Z2102,Z3877,(R u65 Z434 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u127 Z2420 127),Z4030,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1277,Z2805,Z1277,Z1277⟩,⟨(R (R Z1656 u95 95) u128 128),Z3339,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1763,Z3716,(R u65 Z31 65)⟩,⟨Z568,(R Z2217 u123 123),Z3938,Z568⟩,⟨(R u82 Z1000 82),(R u34 (R u18 Z2557 18) 34),Z4080,(R u82 Z1000 82)⟩,⟨Z1381,(R (R Z2960 u123 123) u125 125),Z1381,Z1381⟩⟩,⟨⟨(R u1 Z207 1),Z1875,Z3786,(R u1 Z207 1)⟩,⟨Z694,Z2276,(R Z3969 u79 79),Z694⟩,⟨(R u82 Z1119 82),Z2664,Z4126,(R u82 Z1119 82)⟩,⟨Z1430,(R (R Z3092 u59 59) u64 64),Z1430,Z1430⟩⟩,⟨⟨Z300,(R u40 Z2019 40),Z3859,Z300⟩,⟨Z819,Z2349,Z3994,Z819⟩,⟨Z1210,(R Z2752 u125 125),Z1210,Z1210⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3221,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z2126 34),(R Z3897 u79 79),(R u65 Z447 65)⟩,⟨(R u82 Z910 82),Z2435,(R Z4034 u93 93),(R u82 Z910 82)⟩,⟨(R u18 Z1293 18),(R u127 Z2841 127),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3458,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1795,Z3733,(R u1 Z104 1)⟩,⟨Z596,Z2223,Z3951,Z596⟩,⟨Z1023,(R u98 (R u82 Z2586 82) 98),Z4096,Z1023⟩,⟨(R (R Z1392 u95 95) u123 123),Z2965,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z227 65),(R u34 Z1911 34),Z3801,(R u65 Z227 65)⟩,⟨Z713,(R Z2323 u125 125),(R Z3973 u79 79),Z713⟩,⟨Z1158,Z2696,Z4137,Z1158⟩,⟨Z1500,Z3117,Z1500,Z1500⟩⟩,⟨⟨Z342,(R u40 Z2030 40),Z3863,Z342⟩,⟨(R Z825 u79 79),Z2374,Z4014,(R Z825 u79 79)⟩,⟨Z1217,Z2768,Z1217,Z1217⟩,⟨(R u63 (R u31 Z1573 31) 63),(R (R Z3226 u125 125) u128 128),(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z2157 98),Z3905,(R Z510 u66 66)⟩,⟨Z917,(R (R Z2485 u104 104) u128 128),(R Z4053 u93 93),Z917⟩,⟨(R u82 Z1322 82),(R u127 Z2849 127),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3495,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1737 98),Z3632,(R u65 Z24 65)⟩,⟨Z541,(R (R Z2195 u47 47) u59 59),Z3916,Z541⟩,⟨Z961,Z2511,(R Z4058 u93 93),Z961⟩,⟨(R u82 Z1332 82),(R (R Z2909 u104 104) u128 128),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1828 98),Z3759,(R u65 Z127 65)⟩,⟨Z617,Z2252,(R Z3962 u79 79),Z617⟩,⟨(R Z1074 u93 93),(R (R Z2620 u55 55) u59 59),Z4110,(R Z1074 u93 93)⟩,⟨Z1421,Z2994,Z1421,Z1421⟩⟩,⟨⟨(R u65 Z238 65),Z1958,Z3828,(R u65 Z238 65)⟩,⟨Z781,Z2332,(R Z3978 u79 79),Z781⟩,⟨(R Z1177 u95 95),(R (R Z2726 u55 55) u61 61),Z4160,(R Z1177 u95 95)⟩,⟨Z1539,(R Z3123 u128 128),Z1539,Z1539⟩⟩,⟨⟨(R Z402 u104 104),Z2076,Z3874,(R Z402 u104 104)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u127 Z2411 127),Z4027,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1235,Z2794,Z1235,Z1235⟩,⟨Z1649,Z3318,Z1649,Z1649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 (R Z1745 u66 66) 98),Z3661,(R u65 Z28 65)⟩,⟨Z558,Z2205,Z3929,Z558⟩,⟨(R u18 Z973 18),Z2538,(R Z4062 u93 93),(R u18 Z973 18)⟩,⟨Z1369,(R (R Z2934 u59 59) u61 61),Z1369,Z1369⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1841 98),Z3764,(R Z190 u66 66)⟩,⟨Z651,Z2266,(R Z3966 u79 79),Z651⟩,⟨(R u82 Z1109 82),(R Z2646 u123 123),Z4122,(R u82 Z1109 82)⟩,⟨Z1426,Z3016,Z1426,Z1426⟩⟩,⟨⟨Z262,(R Z2007 u104 104),Z3839,Z262⟩,⟨Z792,Z2343,(R Z3985 u93 93),Z792⟩,⟨Z1182,(R Z2747 u125 125),Z1182,Z1182⟩,⟨(R Z1551 u93 93),(R (R Z3200 u61 61) u64 64),(R Z1551 u93 93),(R Z1551 u93 93)⟩⟩,⟨⟨(R u65 Z440 65),Z2109,Z3879,(R u65 Z440 65)⟩,⟨(R u82 Z903 82),(R u127 Z2422 127),Z4031,(R u82 Z903 82)⟩,⟨(R Z1286 u93 93),(R u127 Z2834 127),(R Z1286 u93 93),(R Z1286 u93 93)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3341,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1766,Z3718,(R u65 Z32 65)⟩,⟨Z588,(R Z2219 u123 123),(R Z3940 u79 79),Z588⟩,⟨(R u82 Z1007 82),(R u34 (R u18 Z2560 18) 34),Z4084,(R u82 Z1007 82)⟩,⟨(R Z1388 u95 95),(R (R Z2961 u123 123) u125 125),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u1 Z213 1),Z1892,Z3789,(R u1 Z213 1)⟩,⟨Z695,(R (R Z2297 u47 47) u61 61),(R Z3970 u79 79),Z695⟩,⟨(R u82 Z1120 82),Z2665,Z4130,(R u82 Z1120 82)⟩,⟨Z1433,(R (R Z3093 u59 59) u64 64),Z1433,Z1433⟩⟩,⟨⟨Z329,(R u40 Z2020 40),Z3860,Z329⟩,⟨Z820,Z2358,Z3998,Z820⟩,⟨Z1212,Z2753,Z1212,Z1212⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3223,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2145 98),Z3899,(R u65 Z450 65)⟩,⟨(R u82 Z912 82),(R (R Z2458 u47 47) u64 64),(R Z4050 u93 93),(R u82 Z912 82)⟩,⟨(R u18 Z1303 18),(R u127 Z2843 127),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3467,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1796,Z3735,(R u65 Z115 65)⟩,⟨Z598,Z2229,Z3952,Z598⟩,⟨Z1044,(R u98 (R u82 Z2587 82) 98),Z4100,Z1044⟩,⟨(R (R Z1393 u95 95) u123 123),Z2966,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1937 98),Z3806,(R u65 Z231 65)⟩,⟨Z722,(R Z2325 u125 125),(R Z3974 u79 79),Z722⟩,⟨Z1161,Z2697,Z4139,Z1161⟩,⟨Z1510,(R (R Z3118 u123 123) u128 128),Z1510,Z1510⟩⟩,⟨⟨Z345,(R u40 Z2031 40),Z3864,Z345⟩,⟨(R u18 (R u1 Z833 1) 18),Z2375,(R Z4018 u93 93),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1222,Z2776,Z1222,Z1222⟩,⟨Z1606,(R (R Z3227 u125 125) u128 128),Z1606,Z1606⟩⟩,⟨⟨Z512,(R u98 Z2163 98),Z3906,Z512⟩,⟨Z938,(R (R Z2486 u104 104) u128 128),(R Z4054 u93 93),Z938⟩,⟨(R u82 Z1323 82),(R u127 Z2850 127),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1731 98),Z3496,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1739 98),Z3633,(R u65 Z25 65)⟩,⟨Z546,(R (R Z2196 u47 47) u59 59),Z3918,Z546⟩,⟨Z966,Z2513,(R Z4059 u93 93),Z966⟩,⟨(R u82 Z1334 82),(R (R Z2910 u104 104) u128 128),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1829 98),Z3760,(R u65 Z128 65)⟩,⟨Z618,Z2254,(R Z3963 u79 79),Z618⟩,⟨Z1076,Z2630,Z4112,Z1076⟩,⟨Z1423,Z2995,Z1423,Z1423⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1984 u47 47) u55 55),Z3829,(R u65 Z239 65)⟩,⟨Z784,Z2333,(R Z3979 u79 79),Z784⟩,⟨(R Z1179 u95 95),Z2733,Z4163,(R Z1179 u95 95)⟩,⟨Z1540,Z3177,Z1540,Z1540⟩⟩,⟨⟨(R Z403 u104 104),Z2077,Z3875,(R Z403 u104 104)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u127 Z2414 127),Z4028,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1264,Z2801,Z1264,Z1264⟩,⟨(R (R Z1654 u95 95) u128 128),Z3328,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1746,Z3682,(R u65 Z29 65)⟩,⟨(R Z560 u79 79),Z2209,Z3930,(R Z560 u79 79)⟩,⟨(R u18 Z985 18),Z2539,(R Z4063 u93 93),(R u18 Z985 18)⟩,⟨Z1370,Z2948,Z1370,Z1370⟩⟩,⟨⟨(R Z191 u66 66),Z1852,Z3765,(R Z191 u66 66)⟩,⟨Z671,Z2268,(R Z3967 u79 79),Z671⟩,⟨(R u82 Z1113 82),Z2647,Z4123,(R u82 Z1113 82)⟩,⟨Z1427,Z3017,Z1427,Z1427⟩⟩,⟨⟨Z276,(R Z2009 u104 104),Z3854,Z276⟩,⟨Z815,Z2345,(R Z3986 u93 93),Z815⟩,⟨Z1198,(R Z2748 u125 125),Z1198,Z1198⟩,⟨(R u63 (R u31 Z1557 31) 63),(R (R Z3201 u61 61) u64 64),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩⟩,⟨⟨(R u65 Z443 65),Z2112,Z3881,(R u65 Z443 65)⟩,⟨(R u82 Z906 82),(R u127 Z2425 127),Z4032,(R u82 Z906 82)⟩,⟨Z1288,(R u127 Z2837 127),Z1288,Z1288⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3418,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1779,Z3721,(R (R u65 Z34 65) u66 66)⟩,⟨Z590,(R Z2220 u123 123),(R Z3945 u93 93),Z590⟩,⟨(R u82 Z1009 82),(R u98 (R u82 Z2577 82) 98),Z4086,(R u82 Z1009 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2962 u123 123),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z221 65),Z1894,Z3791,(R u65 Z221 65)⟩,⟨Z697,(R (R Z2299 u47 47) u61 61),(R Z3971 u79 79),Z697⟩,⟨Z1129,Z2682,Z4131,Z1129⟩,⟨Z1438,(R (R Z3094 u59 59) u64 64),Z1438,Z1438⟩⟩,⟨⟨Z332,(R u40 Z2021 40),Z3861,Z332⟩,⟨Z822,Z2363,Z4000,Z822⟩,⟨Z1213,Z2755,Z1213,Z1213⟩,⟨(R u63 (R u31 Z1569 31) 63),(R (R Z3224 u125 125) u128 128),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2151 98),Z3900,(R u65 Z452 65)⟩,⟨(R u82 Z914 82),Z2465,(R Z4051 u93 93),(R u82 Z914 82)⟩,⟨(R u82 Z1316 82),(R u127 Z2846 127),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3488,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u34 Z1803 34),Z3738,(R u65 Z117 65)⟩,⟨Z612,Z2230,Z3959,Z612⟩,⟨Z1052,(R (R Z2615 u55 55) u59 59),Z4105,Z1052⟩,⟨Z1394,Z2977,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1948 98),Z3813,(R u65 Z232 65)⟩,⟨(R u31 Z741 31),(R Z2326 u125 125),(R Z3975 u79 79),(R u31 Z741 31)⟩,⟨Z1162,Z2699,Z4140,Z1162⟩,⟨Z1519,(R (R Z3119 u123 123) u128 128),Z1519,Z1519⟩⟩,⟨⟨(R Z348 u79 79),Z2064,Z3866,(R Z348 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2376,Z4021,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1223,Z2781,Z1223,Z1223⟩,⟨Z1643,(R u127 Z3260 127),Z1643,Z1643⟩⟩,⟨⟨Z516,Z2170,Z3909,Z516⟩,⟨Z948,(R (R Z2487 u104 104) u128 128),(R Z4055 u93 93),Z948⟩,⟨(R u82 Z1325 82),(R u127 Z2852 127),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1732 98),Z3500,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1740 98),Z3639,(R u65 Z26 65)⟩,⟨Z548,Z2200,(R Z3919 u79 79),Z548⟩,⟨Z967,Z2525,(R Z4060 u93 93),Z967⟩,⟨Z1337,(R (R Z2911 u104 104) u128 128),Z1337,Z1337⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1839 98),Z3762,(R u65 Z129 65)⟩,⟨Z622,Z2257,(R Z3964 u79 79),Z622⟩,⟨(R u82 Z1107 82),(R Z2642 u123 123),Z4113,(R u82 Z1107 82)⟩,⟨Z1424,Z2998,Z1424,Z1424⟩⟩,⟨⟨Z249,(R Z2005 u104 104),Z3830,Z249⟩,⟨Z786,Z2339,(R Z3980 u79 79),Z786⟩,⟨(R Z1180 u95 95),Z2736,Z4167,(R Z1180 u95 95)⟩,⟨Z1541,(R (R Z3198 u61 61) u64 64),Z1541,Z1541⟩⟩,⟨⟨(R Z405 u104 104),Z2080,Z3876,(R Z405 u104 104)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u127 Z2416 127),Z4029,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1265,Z2802,Z1265,Z1265⟩,⟨(R (R Z1655 u95 95) u128 128),Z3335,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1754,Z3684,(R u65 Z30 65)⟩,⟨Z565,Z2214,Z3931,Z565⟩,⟨(R u82 Z997 82),(R u34 (R u18 Z2551 18) 34),(R Z4064 u93 93),(R u82 Z997 82)⟩,⟨Z1375,(R (R Z2959 u123 123) u125 125),Z1375,Z1375⟩⟩,⟨⟨Z194,Z1866,Z3784,Z194⟩,⟨Z692,Z2271,(R Z3968 u79 79),Z692⟩,⟨(R u82 Z1115 82),Z2652,Z4124,(R u82 Z1115 82)⟩,⟨Z1429,Z3071,Z1429,Z1429⟩⟩,⟨⟨(R Z296 u66 66),Z2010,Z3858,(R Z296 u66 66)⟩,⟨Z817,Z2348,Z3992,Z817⟩,⟨Z1201,(R Z2750 u125 125),Z1201,Z1201⟩,⟨(R u63 (R u31 Z1563 31) 63),Z3220,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩⟩,⟨⟨(R u65 Z446 65),Z2114,Z3896,(R u65 Z446 65)⟩,⟨(R u82 Z907 82),(R Z2430 u79 79),Z4033,(R u82 Z907 82)⟩,⟨(R u18 Z1290 18),(R u127 Z2840 127),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3439,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1794,Z3722,(R u1 Z101 1)⟩,⟨Z592,(R Z2221 u123 123),Z3950,Z592⟩,⟨(R u82 Z1012 82),(R u98 (R u82 Z2583 82) 98),Z4090,(R u82 Z1012 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2964 u123 123) u125 125),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z226 65),Z1898,Z3792,(R u65 Z226 65)⟩,⟨Z710,(R (R Z2300 u47 47) u61 61),(R Z3972 u79 79),Z710⟩,⟨Z1156,Z2691,Z4132,Z1156⟩,⟨Z1439,(R (R Z3096 u59 59) u64 64),Z1439,Z1439⟩⟩,⟨⟨Z336,(R u40 Z2027 40),Z3862,Z336⟩,⟨Z823,Z2365,Z4010,Z823⟩,⟨Z1216,Z2767,Z1216,Z1216⟩,⟨(R u63 (R u31 Z1572 31) 63),(R (R Z3225 u125 125) u128 128),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩⟩,⟨⟨(R Z484 u2 2),(R u98 Z2152 98),(R Z3902 u93 93),(R Z484 u2 2)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2482 u104 104) u128 128),(R Z4052 u93 93),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1319 82),(R u127 Z2847 127),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3491,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u40 (R u34 Z1810 34) 40),Z3756,(R u65 Z125 65)⟩,⟨Z614,Z2233,Z3960,Z614⟩,⟨Z1053,(R (R Z2616 u55 55) u59 59),Z4107,Z1053⟩,⟨Z1410,Z2978,Z1410,Z1410⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1950 98),Z3826,(R u65 Z233 65)⟩,⟨(R Z746 u47 47),(R Z2327 u125 125),(R Z3976 u79 79),(R Z746 u47 47)⟩,⟨Z1174,(R (R Z2721 u55 55) u61 61),Z4146,Z1174⟩,⟨Z1520,(R (R Z3120 u123 123) u128 128),Z1520,Z1520⟩⟩,⟨⟨(R u40 Z369 40),Z2067,Z3868,(R u40 Z369 40)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2377,Z4022,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1225,Z2782,Z1225,Z1225⟩,⟨Z1644,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1644,Z1644⟩⟩,⟨⟨Z519,(R (R Z2191 u47 47) u59 59),Z3911,Z519⟩,⟨Z952,Z2488,(R Z4056 u93 93),Z952⟩,⟨(R u82 Z1329 82),(R (R Z2881 u55 55) u64 64),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1735 98),Z3517,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1346228 ok1346228)
