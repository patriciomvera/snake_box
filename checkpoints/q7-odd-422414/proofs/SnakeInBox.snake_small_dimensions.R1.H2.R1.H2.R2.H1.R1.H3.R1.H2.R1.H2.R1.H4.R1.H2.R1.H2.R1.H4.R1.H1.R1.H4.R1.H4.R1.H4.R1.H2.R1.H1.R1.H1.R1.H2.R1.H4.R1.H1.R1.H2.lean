import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 131956831289446) (lf 548871) (lf 548871)) (lf 1548459) (lf 1540279456911474758) (lf 3260741)) (node (lf 17043571204107) (lf 7852204085) (lf 7047274567) (lf 3408249)) (node (lf 100065759912070) (lf 68723839311925) (lf 1666395090623021106) (lf 131951865233436)) (node (lf 53328528793629) (lf 14564270217) (lf 3293449) (lf 12482953274))) (node (node (lf 2617368583) (lf 3154468879) (lf 66526963769417) (lf 3342675)) (node (lf 3288473615) (lf 101167352135830) (lf 108807456308923179341512744) (lf 9663922192)) (node (lf 7969822190145161576596) (lf 1441187618913452080) (lf 112434676543674628493180980) (lf 16107044894)) (node (lf 106113677893785) (lf 14832738507) (lf 3490077) (lf 131954281152576))) (node (node (lf 22541666230281) (lf 35737416572945) (lf 53332555817045) (lf 3408225)) (node (lf 5570256915) (lf 66524816023577) (lf 68727060930637) (lf 138548129792016)) (node (lf 50031738707979) (lf 1630403) (lf 1693419987324829752) (lf 16643981347)) (node (lf 56628540203047) (lf 1728595) (lf 3244331) (lf 16241279043))) (node (node (lf 5033385995) (lf 92484965266054652776169490) (lf 138553297895628) (lf 3342701)) (node (lf 116558702747794) (lf 1414162721943142426) (lf 1974385) (lf 133051108442136)) (node (lf 121508719763613) (lf 56630687883271) (lf 139104597278908) (lf 102266795671606)) (node (lf 7046897705) (lf 6241853525) (lf 3391803) (lf 15435874394)))) (node (node (node (node (lf 1138823) (lf 133057014022256) (lf 1138823) (lf 1138823)) (lf 1450125) (lf 1777753) (lf 3211591)) (node (lf 25840603750407) (lf 1499191) (lf 128108608643271) (lf 3539321)) (node (lf 84628054252200188107210772) (lf 12953559227) (lf 134156727894226) (lf 286750)) (node (lf 35736342749201) (lf 1486229663507824650) (lf 3375377) (lf 126456320278586))) (node (node (lf 4765048839) (lf 97318524510351) (lf 136903762026649) (lf 3490135)) (node (lf 792713258540826760) (lf 35737953558581) (lf 136905372803273) (lf 102264245534736)) (node (lf 1269787) (lf 106115557171361) (lf 139104664576213) (lf 11677319203)) (node (lf 105563922071704) (lf 1062970472097464460) (lf 3440927) (lf 704579))) (node (node (lf 109960827576454) (lf 11879702673) (lf 68725718605901) (lf 3539297)) (node (lf 12013707411) (lf 136901614297241) (lf 1974509) (lf 95667712540696)) (node (lf 85772310036618) (lf 598083) (lf 136905574121656) (lf 105564793733166)) (node (lf 127005875364007) (lf 63228026216531) (lf 3457327) (lf 16912449603))) (node (node (lf 10403045515) (lf 133603213631667) (lf 6510321753) (lf 3309935)) (node (lf 30238650343447) (lf 102816351084699) (lf 925745) (lf 10469269532)) (node (lf 8117414157133615939724) (lf 1035937878814244998) (lf 3187075) (lf 12214517814)) (node (lf 1342097980609806346) (lf 6241820693) (lf 3522875) (lf 16912449626)))) (node (node (node (node (lf 1597579) (lf 138554706460786) (lf 1597579) (lf 1597579)) (lf 1941645) (lf 53332287348809) (lf 3244363)) (node (lf 96216999387271) (lf 1396146674501828646) (lf 127558852821158) (lf 3391869)) (node (lf 101715631349911) (lf 16980091067) (lf 2007157) (lf 12885426206)) (node (lf 53328528777241) (lf 630859) (lf 3326229) (lf 138550948364346))) (node (node (lf 13355786375) (lf 96768768688270) (lf 51133398278171) (lf 3391835)) (node (lf 1204243) (lf 66524816023607) (lf 15906660555) (lf 9664380944)) (node (lf 50029859676187) (lf 106115490054304) (lf 136355885498580) (lf 548899)) (node (lf 352291) (lf 1630351) (lf 3178789) (lf 786499))) (node (node (lf 1006739467) (lf 132503030849681) (lf 68725987057741) (lf 3309923)) (node (lf 12013756563) (lf 136351858475160) (lf 139104396091597) (lf 10201096216)) (node (lf 1286173) (lf 1679555) (lf 68727329235005) (lf 11677679662)) (node (lf 126456052433063) (lf 102158438020455122562727954) (lf 3309875) (lf 827478))) (node (node (lf 13624500363) (lf 133053390700723) (lf 16309346531) (lf 3424627)) (node (lf 47830836371475) (lf 102816283967642) (lf 132506990739632) (lf 105563585773596)) (node (lf 1288047087694594070) (lf 729161) (lf 3293443) (lf 126456051843126)) (node (lf 12550758539) (lf 16443416787) (lf 3408193) (lf 16241279072)))) (node (node (node (lf 1006706695) (lf 26941189316623) (lf 48934106505241) (lf 3244369)) (node (lf 11745222791) (lf 101717107957927) (lf 66527500755017) (lf 3539325)) (node (lf 101715631349897) (lf 139101174472861) (lf 68727329415221) (lf 737310)) (node (lf 53328528744465) (lf 893005) (lf 3522841) (lf 12885639232))) (node (node (lf 11208417415) (lf 35737416622121) (lf 1558296054712647706) (lf 3244381)) (node (lf 1812127763) (lf 35737953542169) (lf 15839543466) (lf 126453501706256)) (node (lf 50029859659795) (lf 581699) (lf 66528305946681) (lf 786467)) (node (lf 1315106070263562274) (lf 7584096329) (lf 3309861) (lf 15435874371))) (node (node (lf 1812062219) (lf 132504104607889) (lf 105181121517887267174711324) (lf 3309929)) (node (lf 10182981059645284720658) (lf 33539064422427) (lf 925799) (lf 10201333784)) (node (lf 85837127663781805736280076) (lf 1745101) (lf 1711436585126035516) (lf 131953073193006)) (node (lf 3825541159) (lf 5973385299) (lf 3424567) (lf 16643981398))) (node (node (lf 10537279629) (lf 4094074931) (lf 893029) (lf 3309941)) (node (lf 100615582834835) (lf 68723839311931) (lf 64329148424243) (lf 10469720092)) (node (lf 1318945) (lf 7047028745) (lf 3482023) (lf 138550679928886)) (node (lf 12550791339) (lf 14564368533) (lf 3547567) (lf 16107044965))))) (node (node (node (node (node (lf 155659) (lf 133056342933606) (lf 155659) (lf 155659)) (lf 1400973) (lf 1540279456911474710) (lf 3293509)) (node (lf 17043571204103) (lf 4094074901) (lf 7047274535) (lf 3424633)) (node (lf 100065692762246) (lf 68723839311901) (lf 134706483716307) (lf 133051376877596)) (node (lf 18144022437905) (lf 15638012041) (lf 3244301) (lf 12482986042))) (node (node (lf 4764852231) (lf 3154436111) (lf 53332287234073) (lf 3359063)) (node (lf 82208726765350394861289480) (lf 101167352037526) (lf 136905372803303) (lf 9663963152)) (node (lf 7969822186296669536392) (lf 1441187618913452064) (lf 112434676557187076642734132) (lf 16241279006)) (node (lf 106113677893777) (lf 15906480331) (lf 3522845) (lf 133053792796736))) (node (node (lf 9740205152083657170950) (lf 62126769446953) (lf 53332555817037) (lf 3440993)) (node (lf 5570453523) (lf 66524279021593) (lf 1639371844329701452) (lf 85772107743256)) (node (lf 85232590957988797898440714) (lf 1663171) (lf 136905641238745) (lf 16912449571)) (node (lf 88859811084653856798556166) (lf 50033618231379) (lf 3309867) (lf 16241942642))) (node (node (lf 5033517067) (lf 92487031301390908245950482) (lf 121510263619740) (lf 3162479)) (node (lf 1237015) (lf 103916399648939) (lf 925805) (lf 136349643374616)) (node (lf 6936696433977169445004) (lf 12027736542807803314182) (lf 139104060407996) (lf 105565330604086)) (node (lf 7046766601) (lf 7852466261) (lf 3440955) (lf 16107044954)))) (node (node (node (node (lf 1204359) (lf 136355548954736) (lf 1204359) (lf 1204359)) (lf 1941681) (lf 53332287348821) (lf 3342663)) (node (lf 9961448974183116652550) (lf 31339772796951) (lf 128108608643239) (lf 3187075)) (node (lf 84628054252200188107210760) (lf 106115557187741) (lf 134156727894194) (lf 11677319198)) (node (lf 53328528793617) (lf 1679563) (lf 3178773) (lf 131953878499386))) (node (node (lf 9597689991) (lf 97318524477583) (lf 136903761928345) (lf 3539287)) (node (lf 792721505079378060) (lf 66524279136309) (lf 131957033582792) (lf 105562780467216)) (node (lf 17044376608787) (lf 106115288670369) (lf 139104933028053) (lf 12214255651)) (node (lf 105563922071696) (lf 1663175) (lf 3473695) (lf 1597526))) (node (node (lf 109961364447366) (lf 16174686383) (lf 68725718605853) (lf 3162467)) (node (lf 14161191059) (lf 136902151184537) (lf 16980484301) (lf 100065759117336)) (node (lf 102265051635858) (lf 630851) (lf 136905573990584) (lf 11677491246)) (node (lf 127005338427527) (lf 50033618214931) (lf 3522863) (lf 16913031292))) (node (node (lf 11476787339) (lf 133602945163411) (lf 1585320401323098144) (lf 3482023)) (node (lf 47830836387863) (lf 103366643826858) (lf 62129722695729) (lf 95667980976156)) (node (lf 8117414155484147122316) (lf 1646665) (lf 3195139) (lf 12214550582)) (node (lf 12550791339) (lf 7852433429) (lf 3277117) (lf 827488)))) (node (node (node (node (lf 1597587) (lf 138555109113976) (lf 1597587) (lf 1597587)) (lf 1062952877965000844) (lf 66526963769431) (lf 3260747)) (node (lf 9731956871) (lf 1396146674501828630) (lf 127558852591782) (lf 3416479)) (node (lf 119307817394327) (lf 139100906021021) (lf 68727597867123) (lf 548894)) (node (lf 35736342732817) (lf 6241755211) (lf 3375385) (lf 12885450816))) (node (node (lf 10134610055) (lf 96768768655502) (lf 51133398212635) (lf 3440987)) (node (lf 1543675923) (lf 31339772715033) (lf 15906660523) (lf 9664413712)) (node (lf 50029725442067) (lf 106115489988768) (lf 138554908754132) (lf 1597475)) (node (lf 417827) (lf 13557612686) (lf 3195173) (lf 1597536))) (node (node (lf 1812045835) (lf 12953460881) (lf 53332555702301) (lf 3342691)) (node (lf 14161240211) (lf 136352328261784) (lf 16980517101) (lf 13087473688)) (node (lf 33537319477275) (lf 1745091) (lf 1711436585663037532) (lf 11677728814)) (node (lf 126455515504774) (lf 133604958691475) (lf 3326259) (lf 15435874390))) (node (node (lf 7453250302387237781643) (lf 133053122240658) (lf 133056343859394) (lf 3506547)) (node (lf 30238650327047) (lf 1548349) (lf 16175169712) (lf 10469531676)) (node (lf 1288047087694594062) (lf 860233) (lf 3326211) (lf 131953610063926)) (node (lf 1532075) (lf 14295916693) (lf 3440961) (lf 16643981408)))) (node (node (node (lf 2617319431) (lf 3288719399) (lf 66526426882073) (lf 3293521)) (node (lf 783705509597364358) (lf 101717107957911) (lf 66527500754985) (lf 3383707)) (node (lf 119309428072601) (lf 16980091037) (lf 68727597867093) (lf 786462)) (node (lf 53330676293657) (lf 630797) (lf 3244315) (lf 12885688384))) (node (node (lf 13355901063) (lf 35737416622097) (lf 1558296054712582170) (lf 3277149)) (node (lf 3422740499) (lf 66524816023605) (lf 15839346858) (lf 131951059927056)) (node (lf 32437673615371) (lf 614467) (lf 1693419988130267224) (lf 15435874339)) (node (lf 1368103) (lf 6510157841) (lf 3326245) (lf 15436636262))) (node (node (lf 2885804043) (lf 1466419) (lf 105181121531399715324264476) (lf 3342697)) (node (lf 10182981059645553156114) (lf 1414163272303001642) (lf 925743) (lf 10201374744)) (node (lf 88521223397525) (lf 116561924391106) (lf 139104664527069) (lf 133052584837166)) (node (lf 3825606697) (lf 6241820755) (lf 3506487) (lf 16912449622))) (node (node (lf 112710479126669) (lf 7852171315) (lf 958565) (lf 3342709)) (node (lf 100615582834823) (lf 68723570860085) (lf 1666395641519816786) (lf 10469769244)) (node (lf 18144022470681) (lf 14564270279) (lf 3514795) (lf 105565599039546)) (node (lf 11745452171) (lf 16443482325) (lf 3178821) (lf 16241279077))))) (node (node (node (node (node (lf 548875) (lf 136354877866086) (lf 548875) (lf 548875)) (lf 1941675) (lf 1540279456911376406) (lf 3342661)) (node (lf 25840603766799) (lf 7852236853) (lf 6913024071) (lf 3449251)) (node (lf 1253401) (lf 68723570810909) (lf 134706483716275) (lf 136349911810076)) (node (lf 35736342749209) (lf 1663051) (lf 3211535) (lf 12483035194))) (node (node (lf 2617434119) (lf 11142049619144025096206) (lf 66526963769369) (lf 3408215)) (node (lf 6493974569610265067656) (lf 100617260679318) (lf 132506789404873) (lf 95667175669776)) (node (lf 7969822190145161576584) (lf 1441187618913386528) (lf 139104933028083) (lf 16643981342)) (node (lf 106113677861009) (lf 15906611405) (lf 3359007) (lf 136352327729216))) (node (node (lf 84122371432583) (lf 62126769446929) (lf 68725987057755) (lf 3490145)) (node (lf 10134659219) (lf 106115288719513) (lf 16980517101) (lf 10200793112)) (node (lf 102814874558611) (lf 1728707) (lf 136904835801273) (lf 100067235512366)) (node (lf 88859811120682653817520134) (lf 63227757764691) (lf 3326251) (lf 16643981379))) (node (node (lf 10403029131) (lf 92487031319405306755432466) (lf 138553297895580) (lf 3211631)) (node (lf 17044108140563) (lf 103916399648923) (lf 7584194609) (lf 138548666662936)) (node (lf 8117288054694580748428) (lf 15503794375) (lf 1139544861982818492) (lf 12214362166)) (node (lf 1400875) (lf 5973385237) (lf 3473723) (lf 16241279066)))) (node (node (node (node (lf 1597575) (lf 138554572243056) (lf 1597575) (lf 1597575)) (lf 1548429) (lf 66526426882133) (lf 3162443)) (node (lf 96216999387275) (lf 31339772698647) (lf 127008828350631) (lf 3219847)) (node (lf 84628054252200188107194376) (lf 139101174472891) (lf 134156727763122) (lf 12214255646)) (node (lf 53330676293663) (lf 13758980235) (lf 3277077) (lf 133053390143546))) (node (node (lf 10134560903) (lf 96218744414351) (lf 136354006204616) (lf 3293529)) (node (lf 792721505079378056) (lf 35737953558569) (lf 136355080093896) (lf 9664225296)) (node (lf 17044376608779) (lf 869298094524989600) (lf 1135043461982863572) (lf 12482723875)) (node (lf 105563922038928) (lf 13624729743) (lf 3490079) (lf 737347))) (node (node (lf 109961364504713) (lf 106114751783057) (lf 68725987057749) (lf 3195235)) (node (lf 10403111059) (lf 105565532897432) (lf 2072813) (lf 102264782405656)) (node (lf 102265051635850) (lf 630857) (lf 136904768684216) (lf 13087653934)) (node (lf 127005875298439) (lf 102157552558725185994768402) (lf 3162419) (lf 737366))) (node (node (lf 11476885643) (lf 133603213598867) (lf 1859683) (lf 3359091)) (node (lf 47832447000599) (lf 103366643826842) (lf 7584161841) (lf 100066027552796)) (node (lf 8117414157133615890572) (lf 598087) (lf 3227907) (lf 12214599734)) (node (lf 11745452171) (lf 14564368595) (lf 3350935) (lf 15435874400)))) (node (node (node (lf 106662426919046) (lf 1433647) (lf 53332287348761) (lf 3342667)) (node (lf 11745239183) (lf 1396146674501730326) (lf 127008761233574) (lf 3441021)) (node (lf 101715631349909) (lf 12953559197) (lf 66528306159701) (lf 1597470)) (node (lf 53328528777233) (lf 7315497035) (lf 3424537) (lf 13087801408))) (node (node (lf 11208351879) (lf 96218677297294) (lf 1558296054712647754) (lf 3490139)) (node (lf 1812111379) (lf 66524279136297) (lf 15235375275) (lf 9664462864)) (node (lf 50031738724379) (lf 106115221553312) (lf 138555110105300) (lf 704547)) (node (lf 811043) (lf 7584096333) (lf 3227941) (lf 827459))) (node (node (lf 2885787659) (lf 16174817457) (lf 68725987057693) (lf 3178857)) (node (lf 14161436819) (lf 1531963) (lf 16175177933) (lf 10201251864)) (node (lf 51131384569883) (lf 1679561) (lf 1711436585663037500) (lf 11677769774)) (node (lf 126456052375686) (lf 116562394103954) (lf 3359031) (lf 16107044950))) (node (node (lf 1207006482650996746) (lf 133053390676114) (lf 827491) (lf 3539315)) (node (lf 47830836371463) (lf 35738222026805) (lf 16175136944) (lf 13087506460)) (node (lf 1288047087694561294) (lf 598025) (lf 3350935) (lf 133053121708086)) (node (lf 1400971) (lf 14832836821) (lf 3506497) (lf 16912449632)))) (node (node (node (lf 4764803079) (lf 3288719375) (lf 66526963769429) (lf 3162451)) (node (lf 1187857) (lf 100617327796375) (lf 66528037642313) (lf 83572547584016)) (node (lf 119309428007049) (lf 1581121) (lf 68727597867061) (lf 827422)) (node (lf 53330676293649) (lf 7315628109) (lf 3326235) (lf 12885729344))) (node (node (lf 13356032135) (lf 62126769446959) (lf 1558295504352788506) (lf 3318163)) (node (lf 5570224147) (lf 35737953443865) (lf 15168258218) (lf 133050571571216)) (node (lf 50029859659787) (lf 680003) (lf 1693419988130267192) (lf 16107044899)) (node (lf 30239724216359) (lf 7584096273) (lf 3162407) (lf 16107044931))) (node (node (lf 5033287691) (lf 63225878470707) (lf 139103053717661) (lf 3244397)) (node (lf 86321931657363) (lf 1414163272303001626) (lf 843823) (lf 126454038577176)) (node (lf 103914654638235) (lf 1630279) (lf 139104597410012) (lf 136351119769646)) (node (lf 3288670217) (lf 7852433491) (lf 3522871) (lf 786522))) (node (node (lf 13758603405) (lf 4094107701) (lf 1892455) (lf 3252619)) (node (lf 83573018345606) (lf 68723570860061) (lf 1666395641519816754) (lf 10469810204)) (node (lf 18144022470673) (lf 15638012103) (lf 3547567) (lf 12482797626)) (node (lf 12550758539) (lf 16443416725) (lf 3195205) (lf 16643981413))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138553901154406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1548465) (lf 1540278906820018198) (lf 3162439)) (node (lf 25840603750411) (lf 7852171285) (lf 6912794663) (lf 3506553)) (node (lf 48932092846103) (lf 11658900734477227950108) (lf 134706483585203) (lf 138548935098396)) (node (lf 53328528793625) (lf 50032947060747) (lf 3244303) (lf 12483076154))) (node (node (lf 4764917767) (lf 97318524510375) (lf 103972048106303450790821912) (lf 3424599)) (node (lf 720655664502898824) (lf 1515577) (lf 136904835915977) (lf 100065222246416)) (node (lf 7969822190145161560200) (lf 1441187618644951072) (lf 136905641320661) (lf 16912449566)) (node (lf 88521156264080) (lf 15906480269) (lf 3408159) (lf 138551351017536))) (node (node (lf 110511187435657) (lf 12953460911) (lf 53332555816989) (lf 3514795)) (node (lf 10403094675) (lf 136902151184567) (lf 16175177933) (lf 10200834072)) (node (lf 102814874558603) (lf 1859779) (lf 136905574121688) (lf 102266258800686)) (node (lf 100617059360903) (lf 63228026200147) (lf 3440943) (lf 16644595832))) (node (node (lf 11476770955) (lf 102816619585683) (lf 138553297830044) (lf 3285391)) (node (lf 17044108140551) (lf 103916399583387) (lf 925801) (lf 10469228572)) (node (lf 8117414157133615939732) (lf 15503777927) (lf 3162371) (lf 13087719478)) (node (lf 32438747488267) (lf 7852499029) (lf 3506491) (lf 16643981402)))) (node (node (node (node (lf 1204363) (lf 136355683172466) (lf 1204363) (lf 1204363)) (lf 1941693) (lf 48934106603545) (lf 3195211)) (node (lf 9731956875) (lf 11437233557518980268054) (lf 127558852821190) (lf 3375485)) (node (lf 88520954929301) (lf 12685107357) (lf 133605831098546) (lf 12482723870)) (node (lf 35736342732825) (lf 1663115) (lf 3293461) (lf 136351925076026))) (node (node (lf 11208302727) (lf 96768768688294) (lf 119311240331416) (lf 3359067)) (node (lf 792721505079361672) (lf 35737953558553) (lf 136355549880520) (lf 13087408144)) (node (lf 32437673631771) (lf 106115490054320) (lf 138555110105330) (lf 12885426211)) (node (lf 319523) (lf 1663119) (lf 3522847) (lf 1597530))) (node (node (lf 1138699) (lf 132504104607919) (lf 53332555767837) (lf 3228003)) (node (lf 12013723795) (lf 136352328261814) (lf 1941709) (lf 105563317338136)) (node (lf 102264984453258) (lf 11953940565911115726914) (lf 2072701) (lf 11677646894)) (node (lf 100067236438150) (lf 102158438002440724053245970) (lf 3277107) (lf 786518))) (node (node (lf 13624369291) (lf 102266796662930) (lf 13060754226330580041762) (lf 3391859)) (node (lf 30238650327059) (lf 103366643761306) (lf 16175169768) (lf 102265050841116)) (node (lf 17044242358287) (lf 7047028807) (lf 3260675) (lf 12214640694)) (node (lf 1433771) (lf 14832804051) (lf 3375425) (lf 16107044960)))) (node (node (node (lf 1105927) (lf 3288719403) (lf 66526426882121) (lf 3211601)) (node (lf 11745222795) (lf 1396146124410372118) (lf 1908841) (lf 3506557)) (node (lf 119307817394325) (lf 16980123837) (lf 68727329415253) (lf 704542)) (node (lf 53330676293661) (lf 761933) (lf 3490073) (lf 12885606464))) (node (node (lf 13355835527) (lf 1450033) (lf 12765561280206010400794) (lf 3539291)) (node (lf 3422724115) (lf 66524279136281) (lf 15839543498) (lf 9664503824)) (node (lf 32437673615379) (lf 1597507) (lf 2039929) (lf 737315)) (node (lf 434217) (lf 6510190609) (lf 3260709) (lf 1597541))) (node (node (lf 5033271307) (lf 16174686353) (lf 68725718556701) (lf 3211625)) (node (lf 15944596496403) (lf 33539064487979) (lf 16980484301) (lf 10201284632)) (node (lf 85837127663781805736280084) (lf 1745097) (lf 1711436585662906428) (lf 126455514972206)) (node (lf 3288670247) (lf 1744981) (lf 3408183) (lf 16241279062))) (node (node (lf 9731940491) (lf 3825639475) (lf 860261) (lf 3277173)) (node (lf 47832447049751) (lf 35738222026781) (lf 1990771) (lf 10469687324)) (node (lf 1288046537603203086) (lf 7047159881) (lf 3449251) (lf 136351656640566)) (node (lf 102816082649227) (lf 16443449557) (lf 3522881) (lf 15435874405)))) (node (node (node (lf 1543626759) (lf 3154468903) (lf 53332287332377) (lf 3277139)) (node (lf 1140973581) (lf 101167352135846) (lf 66528037642281) (lf 85771570872336)) (node (lf 6789122479188201341064) (lf 35738222010417) (lf 112434528969722038816768052) (lf 15435874334)) (node (lf 88521223381137) (lf 7315496973) (lf 3391773) (lf 126456722931776))) (node (node (lf 7305658333200028598407) (lf 62125695688721) (lf 1810525) (lf 3375457)) (node (lf 3422773267) (lf 66524816023593) (lf 1941613) (lf 136349106503696)) (node (lf 50031738740763) (lf 811075) (lf 1693419988130136120) (lf 16241279011)) (node (lf 30239724199943) (lf 1513271052548505616) (lf 3309863) (lf 16107724912))) (node (node (lf 2885902347) (lf 63225610002451) (lf 139103053652125) (lf 3309933)) (node (lf 117108525703317) (lf 1414163272302936090) (lf 201218144911406) (lf 131951596797976)) (node (lf 121506840682651) (lf 56630687899719) (lf 139104597409980) (lf 138550143057966)) (node (lf 7046832169) (lf 5704933397) (lf 3359035) (lf 827482))) (node (node (lf 1171471) (lf 3825639445) (lf 7047274595) (lf 3375481)) (node (lf 100065759912082) (lf 35738221977629) (lf 1666395641519685682) (lf 126454307012636)) (node (lf 35736342749213) (lf 15638143177) (lf 3383707) (lf 13087752250)) (node (lf 1450155) (lf 48934106587159) (lf 3227973) (lf 16912449637))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fe11f82450e91 0x8fc352823d0d55 0x200426d8756847f 0x136426e8758902b) (w 0x1a6c2d24815902a 0x5c440cc5ef102f 0x171e34285c69037 0xc9240ec69b0bdd)) (q (w 0x109436f481f9032 0x5c2410c80b0fde 0x1e3c0c68823827e 0x17da412c7e70e4a) (w 0x15ec2fa45f78afa 0xbb2413c5ad064e 0x1a1434148298252 0x14f4416c5f31057))) (q (q (w 0x123a418c327105f 0x1a14321483388e2 0x18fa41bc683106b 0x1a6c33f4839902e) (w 0x177e34d85de9077 0x20f640083bd0d71 0x20fe39083bd0d41 0x6e4301863d0b71)) (q (w 0x52421c34f1083 0x20ec2ea484584d6 0x211e15382a09077 0x8d2424c57d0b5d) (w 0xef435f484b83f2 0x213e13482a0909b 0x214607d81c70545 0x1c02429c23d064d)))) (q (q (q (w 0x16aa42ac7e3088e 0x208a335c5c90cd6 0x21660c6885781ee 0x1c3a42dc2f70e01) (w 0xa8242ec70b03f2 0x38c150485f81f2 0x218e09f817290c3 0x62435a4865831a)) (q (w 0x9b400a4867831a 0x173634585cc90d3 0x21ae0dc82630b62 0xc82436c2b10521) (w 0xbec2aa486f85f2 0xbcc41448718a3a 0x61c07481749053 0x804102855e90e7))) (q (q (w 0x21de2ef85ee90eb 0x16a40ba487985b6 0x21f626284ee90f7 0x21fe192881902e9) (w 0x220634886930c81 0x52441c31305d9 0x15fc34748858f56 0x221e32386448aff)) (q (w 0x15dc2ec48898bea 0x222e2bf85a48aef 0x223634886930be1 0x223e0a281470029) (w 0x18fc448c69b0c5d 0x22562bd85e69127 0x169c2f0c6930bc1 0x225644a8634912f))))) (q (q (q (q (w 0x22663c283130fe9 0x51c44dc7af0029 0x1a3a44ec783028a 0x1f2c00a489f9122) (w 0x22863ca80148f97 0x52451c7b30029 0x81c19a48a58efe 0xcca454c331114f)) (q (w 0x15e42e448ab8416 0x534007814a8af3 0x53634d85d48297 0x17ba2e4c82d0a7d) (w 0x22b614a85d5829a 0x176a457c25b05b9 0x16b414a88b18af6 0x22d634286269167))) (q (q (w 0x22e620288b78b52 0x19fc45dc69b0c45 0x22fe2bb85a8917b 0x23062d688b1052d) (w 0x172a461c7670029 0x91c19945cb8afa 0x1f62463c317118b 0x23263cb87690562)) (q (w 0x1dda465c1c90549 0x23363b687690826 0x1a42467c8bb0c7d 0x15ec2d648d18d26) (w 0x1e6c15887f28af7 0x91c3af48d38eda 0x235e2fd834e91ab 0x235646a84db1019)))) (q (q (q (w 0x236626d84dd0941 0x15d60dc85750b75 0x16ee1a7827f1081 0x21060fb80970469) (w 0x5446dc0690469 0xbbc17580d10532 0x188c20248dd83d6 0x2386292854a91bf)) (q (w 0xc2419781ff05d5 0xbb403682ea91c7 0x239e444832491cb 0x23a63a981f71145) (w 0xcba475c1f90975 0x17842eb48ed849e 0x23c6292850a91df 0x18c2479c4710971))) (q (q (w 0x23de31288f58d26 0x11c428748f98872 0x201c251880c91f7 0x23fe1e4843891fb) (w 0x24063ea84a30fa5 0x21ee2ec868510f5 0xcca2e3c5c70bb1 0x22e40ba45d984aa)) (q (w 0x1efa481c70b0e9e 0x8d2482c7bb09b2 0xbdc38349078392 0xbdc37f490985f2) (w 0xbdc3c6490b8f12 0xd1c24a490d8e06 0x209c0ba490f8682 0x7dc46d82ee9223)))))) (q (q (q (q (q (w 0x244e3a6801491b7 0x245637d81310fb9 0x245e04b81f70461 0x246607c82670541) (w 0x246e3a784130eb9 0x1bec3fa844b0fb9 0x80410784ba923b 0x248624b84f4923f)) (q (w 0x8ec19349238a82 0x19c63428670924b 0x1a6c33649278bc6 0x24ae25f84f29253) (w 0x1f8c496c3bd0d65 0x24c64468322925f 0x1a4c2eb49338aae 0xbaa49bc66f126b))) (q (q (w 0x15fc336493984b6 0x19b61de87d48aff 0x1a0249dc5df0cfd 0x7ac118493d91a2) (w 0x250643b82dc927f 0x159a2e3c5c70521 0x1c2d889438d16 0x125c29e49458372)) (q (w 0x145628a853e928f 0x1c924a4c4250a7d 0xbcc176494b8a26 0x19be349866e929b) (w 0x13ba4a7c23709e5 0x252c3934951897e 0x15a42b380069297 0x15a612784f48acf)))) (q (q (q (w 0x254e14a883b0a81 0xbb42f782f30645 0xabc15886e292ab 0x21de43b82de92af) (w 0x25663a282b10e91 0x1d4a4adc2af0ec1 0xb82476c7ef11da 0x15f42f4495d84ba)) (q (w 0x17a625f85588afb 0x25224afc5130aad 0x177c3474949856e 0x1b403784bc92c3) (w 0x2596158832692c7 0x118a4b3c4c50971 0xbcc2b0496987f6 0x13142ae496b8a22))) (q (q (w 0x25be1de86de92db 0x1ac24b8c3bd0e41 0xac43e349738cda 0xef435849758f2a) (w 0x10fc288856092ef 0x23be47782da92f3 0x25ee10082070461 0x13ba4bec25d05b9)) (q (w 0xfec2b1497f894a 0x1876345861c9303 0x125c2a049838bf6 0x261e27a8720930b) (w 0x26263ac823b0d75 0x26224c5c215047a 0x6ec14a4989847e 0x263e15b87a4931b))))) (q (q (q (q (w 0xd6a4c8c365091d 0x12b4277499387ea 0x24d649a8630895b 0x151a4a7c4bf129d) (w 0x106c29f49958a66 0x151a4ccc513132f 0x73c248499b8956 0x267e0e982a4933b)) (q (w 0x17ea4d0c6d30029 0x250e1a780071286 0xbc24d1c2d10661 0xc2417749a584d2) (w 0x26a61fb855c934f 0x11aa4d5c57d05b9 0xd6423348e791ce 0x9a4152446588ca))) (q (q (w 0x26b61fd850888cf 0x1a9a4d7c5d5064d 0x100a4d8c745010a 0x20e423549b3916e) (w 0x5c24dbc171136b 0xbf416f49b981d6 0x26f6134850e9377 0x5ca4dfc6930b4d)) (q (w 0xbe40c482dd112e 0x104161810a9383 0x10e449a82929387 0x14224e2c3c904ba) (w 0x225c16f49c788e2 0x21ee43d82929393 0xc8a4e5c20f0ab9 0x172419149cd8606)))) (q (q (q (w 0x125c288853a8b93 0x13d24e7c48f0a12 0x68419849d18946 0x18c64df863093a7) (w 0x26fe09f843b1046 0x17ec345860d0711 0xe4402e85fb869e 0xf2c1e189428c1b)) (q (w 0x150411b892093ab 0x5c24ebc2c1064e 0x105445c49d9825e 0x10ea4edc9b901d6) (w 0x224c23549dd888a 0x191c33949df8872 0x18524f0c63509f6 0x1c1c485730bda))) (q (q (w 0x2796134850a93c7 0x279e29384c9095d 0x11c44f4c38f0979 0x143c0fe826e93d7) (w 0x27b6007847113d6 0x18a24f7c91f0661 0x27c614988b19162 0xbba455c91f1155)) (q (w 0x22fc14949f385e6 0x1d7a4fbc17113eb 0x13244cd49f9898a 0x27f64fc875893f7) (w 0x189e313883508d5 0x240c41ac07f0765 0x27fe04783b29207 0x191c2ed8487052d))))))) (q (q (q (q (q (q (w 0x280e07b86451403 0x11ac1de844513f9 0x240c4ff86a51406 0x102421486c9030e) (w 0x149c286825b13f6 0x3dc3a987510eae 0x5d24fec74f0e16 0x1fc502c403116e)) (q (w 0x281e1db83b313aa 0xd7c1b089ff0d4a 0x1d54394874b1206 0x1d4c3a88757009e) (w 0x28263a7870b01ee 0x28240c589ff0d49 0x1d4c38589fd1236 0x27b43a2874d06d2))) (q (q (w 0x27f61b483b293db 0x3dc45cc8b902e1 0x282e0fe89a49413 0x281a4f5c1f513d5) (w 0x1a941afc35f06c2 0x3ac4ff818713b6 0x27ec20484290d92 0x1d54394874b0a4e)) (q (w 0x1c2c3a88757009e 0x7a417043618ea6 0x179c34b887104c6 0x111423586450c8e) (w 0x174440a84c50ebe 0x1c2b8863d0b86 0x1ca43a580f501e2 0x240a2e1c13f097e)))) (q (q (q (w 0x27fc35285c306be 0x13c3aa87290e96 0x1d4438587530eae 0x1d2416289ee86bf) (w 0x5e40c3818d0d92 0xd843ae891b06be 0x1d443858753027e 0x1d1c3a7828909ee)) (q (w 0x27ac3a683691416 0x1a41d9435f93da 0x27ac3a6836906be 0xbcc0b586ea86bf) (w 0xd862a985550896 0x16b21afc38f06bd 0x61c4dc89db1402 0x1d5c12d870b027e))) (q (q (w 0x10a436480ed0ea6 0x1424238850d13f6 0x1d1c3a8874f0a4e 0xd7c293850d10d2) (w 0x12cc17843698e9a 0x20522d6c8690a1e 0x18fc235844513f2 0x169641185a50d36)) (q (w 0x5e40c688ab0e91 0x1d4c07b891b0b4a 0x16963a787510e16 0x16b63a685ad0e8e) (w 0x604349864108d5 0x223c2a986eb0d22 0x1d4c3a3891b088a 0x1d342d287510e16))))) (q (q (q (q (w 0x1444294875f097e 0x542d680d10a1a 0xda61b4874d06be 0xa7a2d2c2050979) (w 0x1a0429f82a703a6 0x11142a986910d26 0x1d4c3ae891b0ea2 0x144429385290ebe)) (q (w 0xda43a2826b0a1a 0x5425f85a508e2 0x27721b4c74d06be 0x111409f8553113e) (w 0x1d1c3a8870b0ea6 0x144429488690ebe 0xe1425885090a1e 0x12fc3a6835f06d2))) (q (q (w 0xda618986ea86bf 0x18fc501869b11bd 0x170e26488148b5b 0x16b607b85ad08d5) (w 0x274a302c605069d 0xf424846458632 0x11c428489e7091e 0x15621afc35f0b86)) (q (w 0x191c3144691911a 0x21c60fe88688c53 0x22ae32485f71399 0x152a2eec5f90bb9) (w 0x4fc4d548df8592 0x279e17e82dc9207 0xa5a4f6c0f70e15 0x20e40b949ef8bba)))) (q (q (q (w 0x27ee204846a93f3 0xa7c150803903a5 0x2806267835a93ff 0x1d1a1afc74d06be) (w 0x59c3754a0385de 0x5e4179812902a6 0x281e07b817082a7 0x5e40c683330e91)) (q (w 0x180c31e8678941b 0x100a507c34f0a42 0xfc45004a11916a 0x1582509c54b1403) (w 0x14941ad83ef1396 0x17fc1a749cb8996 0x1d34500835e8bff 0x11ac506870a9403))) (q (q (w 0x10d4317869b0c7e 0x81410784bd070a 0x170c23883c10416 0xd7c4e5875f088a) (w 0x27b41494a158e9a 0x1b242ed82c90e8a 0x1d3c31a84150c8e 0x81425e8385086a)) (q (w 0x284c28582a704b6 0x111450a84091402 0x1d7c2e184710782 0x1d4c3a6835f1396) (w 0xe3c00a49cb8ea2 0x123c248803d13db 0x280610284af097a 0x123a509c3670929)))))) (q (q (q (q (q (w 0x14441b04a15895e 0x354065875f0a16 0x132c1d283a701a6 0x12fc3a6835b07aa) (w 0x32e2e1847106be 0x1a3c06583d31401 0x246c20086230d36 0xd7c1e0874d0e9e)) (q (w 0x11c44e58a1506ba 0x32e3a987510b86 0x32a1afc4a30a8d 0x14942ae40cb8992) (w 0xe9e288855686c3 0xd3a2e1c13f0875 0x14d428446038c06 0x12ec0ff84f28c47))) (q (q (w 0xd6c40a838b1397 0x280a500c0cb0e9a 0x213a501c129027e 0xda43a34a178592) (w 0xd3a1b4c13f0262 0x96435249839306 0x28660c6818b0e92 0x1d1a31ac6470c69)) (q (w 0x17e413485af1046 0x11ac2d686490e8a 0x10a436480eb030e 0x27722d7c25b0812) (w 0x17bc34d862f1406 0x9541038749064e 0x12d427982371432 0x152c15389cb070a)))) (q (q (q (w 0x111440a870b0b5e 0x143428487570196 0x1d4c3a78a010a4e 0x18be40e862e8b5f) (w 0x4d40cb843b0646 0xc5c3a383850e92 0x1bac1538311123e 0x117417987530a96)) (q (w 0xd842af843f07ea 0x149c06585af0ebe 0x3dc14945af9402 0x16be2d787508d37) (w 0x11aa40ec4ad1029 0x54c2ab48ab9156 0x18cc34a846b13ba 0x20720a9c4450c86))) (q (q (w 0xcba2d7c0cb0b5e 0x4a421c469585e6 0x280618582ec903b 0x2672501c49709e1) (w 0xd9c00a826b095e 0x286e1c5835a933b 0x285250ec4970a75 0x2676038874d133a)) (q (w 0x14fc1b3884512b1 0x54c3428683139e 0x1444287874d1236 0x13cc12a875d0a12) (w 0x149c3af899d0ea2 0x1c429483fd07f6 0xe14284850f11e6 0x16bc0658471096e))))) (q (q (q (q (w 0x12dc3a68a1b0ea6 0x1c62d780cb08e2 0xbc20a9c4a309dd 0xe414f45af8252) (w 0xb1c2a546838542 0x11ce1a3847292b3 0xf524cec0c901c1 0xc744c443d5868a)) (q (w 0x7a60d881e89313 0x1482250c4770941 0xcec1c4452188f6 0x148e23d85228713) (w 0x99228fc47b0a3d 0x6cc13142658366 0x9860d9826084c7 0xf42261c4790985))) (q (q (w 0xcf41e643d1867a 0xf3e19e83ce879b 0x70a0e2c1af0389 0xce41b141c3835e) (w 0x6d60da846e86c7 0x21aa237c47711b1 0xcec4f1486b8366 0x273e19e89d491b3)) (q (w 0x1a4eac1831045 0x15cc00345718ae2 0x15ae2b580068ae7 0x1a2b6c56d000d) (w 0x16c40dc40078ade 0x16c62d981b88adf 0x6e22d9c5b50371 0x16e40dc45b58b6e)))) (q (q (q (w 0x16de2fe834e8373 0x137a1a7c601069d 0x19a426f45b98cca 0x137e33184de8bfb) (w 0x16522cfc6930b3d 0x191c2cb45958d0a 0x168632385a08b2f 0x168a2ccc5f90b31)) (q (w 0x1a2c32545a38bf2 0x180634586068bf3 0x137a2dec68b0b79 0x1a3432644df8d16) (w 0x183e346860e8c0f 0x16c22b5c68d0ad5 0x1a342db45b18d1a 0x191e33e864e8b6f))) (q (q (w 0x16ca2b6c67d0ad9 0x19f42ff45b38cfa 0x184e33386128bff 0x16d2003c667000d) (w 0x199c1a745b58cce 0x160631e8580869f 0x186a2c7c63d0b1d 0x18f4316461b8c7a)) (q (w 0x15c631e85708c5b 0x1642301c63d0c05 0x17b42ce45918bda 0x17162f685c48b3b) (w 0x15ca2e9c5ed0ba5 0xcfc0da45738bda 0xd1c00a41b588ea 0x17b6399801488eb)))))))) (q (q (q (q (q (q (q (w 0x5231ec3370029 0x1c5400a464b8f6e 0x193e3dd80148c9b 0x52331c7c30029) (w 0x1bd400a46658f7e 0x19a63e380148ccf 0x276a33ec6af0029 0x10343014685830e)) (q (w 0x734137440d882e 0x1a362f082dc8d17 0x26e2349c13513cd 0xbdc19146af827e) (w 0x126424d88428deb 0x126e31881728933 0x100a2e8c5710ba1 0x6e2399c53f117a))) (q (q (w 0x1a342d347b7881a 0x1f0e41585408d1b 0x26b24edc131140d 0xfc428749ad87de) (w 0x3c42b943f18a16 0x279e0ba80f513c7 0x4d42ac889f0875 0xcca50fc2fd0896)) (q (w 0x1a441924a21862a 0x288e06a83d48d23 0x5ca512c5730ca5 0xc92445c5591116) (w 0x20b42a04a27846e 0x8dc24b882d864e 0x1432514c4f309de 0xafc4a24a2b8782)))) (q (q (q (w 0x28be09889b8945b 0x1a42423c25b108d 0x13bc27a84bf046e 0xaf443546918946) (w 0x16a420d8a109463 0x28ce18685629423 0x244234ac2a70d29 0x15fc2a94a3581ee)) (q (w 0x12fc2a94a3789f6 0x28ee44f84389473 0xcc2399c0ed0e65 0x18c421c4a3d854e) (w 0x24ae4958558947f 0x10e251dca3b0aad 0x155c3498a4189f2 0x291640c83229487))) (q (q (w 0x27da523c4c909e5 0xc4c2b04a4984ba 0x28460758a109497 0x52526c0ed0805) (w 0x96c4304a4f806a 0x1cce15b873294a3 0x1962529c51109f5 0x3ac2014a558c06)) (q (w 0xc8c4b5853e94af 0x18ac45d85f70cfe 0x130c301865e94b3 0x16c432b84a094b7) (w 0x289651281b48b63 0x100452ec48509f5 0xa4c27c853e94bf 0x20ac2f789d694c3))))) (q (q (q (q (w 0x2362531c5a9102e 0x13044214a65872a 0x299e10383308983 0x29a612a83090665) (w 0x281a535c12902e1 0x13242784a6d8252 0x29c6288854a94df 0x290e22581351485)) (q (w 0x29ce098844b0871 0x15724f0c9e10869 0xe8425b455d8a62 0x29de23884ac94eb) (w 0xf3a53cc19711cd 0x7842504a7b9306 0x117422f835a94fb 0x13ba540c56314ff))) (q (q (w 0xe1425b8a838912 0x2a043754a85886a 0x2a1e3a6813106d2 0x10d2544c3c10869) (w 0xf0425b8a8b870a 0x26a2546c07108e2 0x130c2a949a987ea 0x197632e84c2951f)) (q (w 0x14ec2a9849712a1 0x1d2418a86ea92a3 0x2a4e12c83329523 0x1d2254ac1b509f9) (w 0xc9c3a44a978632 0x2a6e11b83269533 0x188a54ec25909e9 0x11c425b4a9f88e2)))) (q (q (q (w 0x150414085209543 0xafc0dc4aa38a76 0x101405e83d0954b 0x29f429f4aa78802) (w 0xa2c1304a7d8a76 0x2aa60d183328517 0x11662ff863908b1 0x13f427d80c30799)) (q (w 0x2aae12c8334879b 0x22062ab888108d5 0xc8c556c88908d5 0x2a7c1ab8070955f) (w 0x180c32f8a8e953f 0xf364c183cc951f 0x169623885a51541 0x260e24a837d0921))) (q (q (w 0x21f253cc2f714f1 0x51c1774ab186fe 0x2a2255ac1fd1567 0x2a262d28a9f070a) (w 0x12f251cca3909dd 0x7cc1774a9f83e6 0x254255cc309156f 0x13ea4a8c8d11056)) (q (w 0x9a414f4abb836a 0x213e153884e957b 0x49409380c501c1 0x2afe2628a28818b) (w 0x16cc2e0c5c103d1 0x2b0e26281529583 0x73a562c2c7065d 0x2b1e248848f007a)))))) (q (q (q (q (q (w 0x12da564c4090a95 0x12a41ad4acb898e 0x2b3e253848e959b 0x2b46215842906b5) (w 0xb2c569c31513a5 0x2b5e165833495ab 0x153256cc5330a95 0xbe41914adb8596)) (q (w 0x2b7e17c832495bb 0x2b8626683110ac5 0x2b8e17780d104e5 0x13242774ae585d6) (w 0x2ba613382a495cf 0x1334575c31b0ac5 0x294e0da8a5295db 0x1baa577c2f911cd))) (q (q (w 0x2bc621f844715da 0x5c2579c2f90d21 0x9a41764af581d2 0x11143478a3895ef) (w 0x2be603c80a49473 0x142a57dc4d30abd 0xcba511c5091446 0x82c0544afd8612)) (q (w 0x290e17e8a4295ff 0x2364305834d06c5 0x1841a6c0b90ae6 0x100421a8439004e) (w 0x75c4214b018806 0xd5c295899a9607 0x24c0478912960b 0x2c1e23984b69227)))) (q (q (q (w 0x148a584c4a303a5 0x2c2e27d850104f6 0x28da586c52b06b5 0x138c1dc85ff0a2e) (w 0x183c32385b9036a 0xe4403083890c22 0x1d2c3aa84350872 0xa9c1658a988a2f)) (q (w 0x154c288854b0c1f 0x294a308c4e309d2 0x1d642dc835f0c0e 0x6d4585464788fa) (w 0x180c33b8651146f 0x9c1a64a53869e 0xd3603084010806 0x1d2419382410ae9))) (q (q (w 0x152c1df82a70596 0x16dc28885190c2e 0x1d2c3aa8a8f0c0a 0x95c2794a998e52) (w 0x1a94587c4c91617 0x293254cca99076e 0xb245634a4d882a 0x4b44f34b118a9a)) (q (w 0x9c1b14b1382e6 0x2c0258ac4030802 0x287451c4b018792 0x19044a88642943b) (w 0x154c1cc8a8e92a3 0x2ac44d4842c9473 0x19fc50e442d898a 0x22ec4948a5e943b))))) (q (q (q (q (w 0x297e1e48513143a 0x16e449486071575 0x13842898a5f143a 0x11f458345b98792) (w 0xe2c5654607870a 0x20de41b846a943b 0x118a52fc5b70c11 0x90c2ba4abb86ae)) (q (w 0x154c49e853a8487 0x24f628984e309ce 0x5d2565c4f90525 0xe145834b1781ee) (w 0x2c043038434960f 0x181e44888bb0792 0x2a3254bca970dd5 0xf4c1ad4a8d8196))) (q (q (w 0x2c6e0d183309633 0x147a58ec2c70661 0x274a58fc6030cf2 0xe844c94b218596) (w 0x20cc1b28a8c9327 0x125c2494b23892e 0xf042538070964b 0x208a593c4351066)) (q (w 0xf8c58f4b299092 0xa162ac8553050a 0xd6a595c9b510c5 0x2cb62628ab11352) (w 0x2642597c25509e5 0x13ca4c8c471094a 0x22445804b31898a 0x2c06235863f1176)))) (q (q (q (w 0x22442fb868f0c21 0x12da599c4350c6e 0x122459ac4bd040a 0x126e24d8438966f) (w 0x1fc1da85fb00c2 0xb242a68b370766 0x102c208870b0eaa 0x10543648b33070a)) (q (w 0x11f458084091236 0x1d3c1e4874b0e52 0x23443084b378ea2 0x184631586250bee) (w 0x5d42d388f50a2d 0x101c1ae83b300fe 0x2cdc3a280f70c22 0x10543648b33070a))) (q (q (w 0x11f458084091236 0xf2438587290e96 0x17ea28bc74f0ea2 0x145c40a4611827a) (w 0x1d643ad875f0ea6 0x1d7448d893c8a2f 0x1d2456a86ea966f 0x61c0c681810d92)) (q (w 0x1d4c3ac8b370a2e 0x145e3ad875f0e16 0x1c28085cf04c1 0x9c24280f70a32) (w 0x100420184bf0aa6 0x22ec494860711a2 0x4f409f863f0c82 0x277c2358b010272))))))) (q (q (q (q (q (q (w 0xe4446c42618792 0x3d4078813d0a33 0x22440ba8173086a 0x1a3c54c4ad5902e) (w 0x10d254cc4e10bde 0x18364488ad50c1a 0x105436487551532 0x98420484110816)) (q (w 0x1d3c1e4874b0e52 0x1c2c3a8875f0eb6 0x2c4254cc5170ea6 0x246c2dc4ad58946) (w 0x1d7c3a98a990eba 0x145c3a787510eb6 0x6045488a0c8b73 0x145c2dc8a19031a))) (q (q (w 0x2c9a28bc70b0ea6 0x20542d283850756 0x1d44235863f1122 0x2ccc1e080708b73) (w 0x16945888385094e 0x20543ac875f08e2 0x16e420484150d92 0x2a222dcc7510e9e)) (q (w 0x11ac31f88151122 0x16e63a885b91236 0x2b9a4c8c9911519 0x1b2250cc0710952) (w 0x3ac3a38745142e 0x100c09f80e301ee 0x22ec50c83c113be 0x2b5250bc46b0c7e)))) (q (q (q (w 0xe443084a1988e2 0xd6a308c4350872 0x149c2818a89943a 0x18342f7860f0a96) (w 0x32c1e084f3046e 0x1b2457384a900e2 0x1024208840b082a 0x1d2c3aa874d142e)) (q (w 0x1d44385874f0e52 0x18363a985170b72 0x3d402e856d0b81 0x4fc411843b05c2) (w 0x1d14134874710c6 0x1444286825b0b5a 0x1d2c1e083cb12a2 0x19242be88490e52))) (q (q (w 0x18fc44889910eae 0x213c2a045ad88d6 0x3dc24087470e8a 0x100c200813f01c6) (w 0x26443ab85ad13be 0x20ac31f88911176 0x1d7448d846b0c86 0x1d3c3a985b90c1a)) (q (w 0x145c3a8875f0e16 0x1a941298a0c8a2f 0x16b60c687490316 0x6043a486eb062a) (w 0x1c2c3a98517031a 0x16e626c8b008a2f 0x18cc33884d914a5 0x104420583b50c22))))) (q (q (q (q (w 0x1ca43a587550b72 0x14dc3ac83c90a9e 0x170448d85b88b83 0x1d3c394874b0eb2) (w 0x11ac303863e8b83 0x10d43238b068c0f 0x18363ad88911252 0x183c50e8b0d0a95)) (q (w 0x128c254823708e6 0x18342f7887d09e6 0x246c26284e10e9a 0x181c20484150d92) (w 0xf24394874b098a 0x19e2306c74f0eb6 0x18342e046118c06 0x17063a8870b0eb6))) (q (q (w 0xf044ef834d0869 0x205426c84710a12 0x11ac31f88911176 0x1ca43a58525069b) (w 0x2c8c29d460d8eb2 0x1d2c1a688150a22 0x18fc44887590e52 0x1d7423586431056)) (q (w 0x17043a8874f0c1a 0xe2c5828462869b 0xd8425d88f30636 0x149426688750abe) (w 0x17041a684091236 0x1c21a6c7530a2e 0x2ac44d4826b07aa 0x38c164854b0542)))) (q (q (q (w 0x26e40b887450d92 0x14942af8369140e 0xda626287510e9e 0x25b42af831b08c5) (w 0x21f424b853b0a22 0x1836262835506ae 0x10dc1c28a77096d 0x18340388a870782)) (q (w 0x224441583690eba 0x192431f86431092 0x13143a8870b08d6 0x145c3a985c1069a) (w 0x8dc2f7860e80e3 0x1b24279854b102e 0x246c20a852506d2 0x1d3c26280710812))) (q (q (w 0x1d4c28b85c10e16 0x2a5c2d64071869a 0x145c038818d0302 0x1d42038c7530e16) (w 0x1d7c3a98071088a 0xda60e68a12869b 0x10de0e683670925 0x145e46b86011629)) (q (w 0x145c2d6c6290ce5 0x144427f451794a6 0x18362628aea8b83 0x1d443a98af100e1) (w 0x13442ae4071869a 0xd94567434d86b2 0x13441b084ac8c1f 0xf2420144ad86b6)))))) (q (q (q (q (q (w 0x191e1e4840089a3 0x2812375c5130b91 0x101a394c0eb0792 0xb7a3a3c43511ee) (w 0x3ac0ba4751912a 0x1d5e074887a8eab 0x281a3acc4a3091d 0xfdc2994951947e)) (q (w 0x2202502c5491323 0x10e2506c455032a 0x11c450a4a13826a 0x1a9c1de876c942b) (w 0x1de418986ec942f 0x1a9a529c445088e 0x11145774a77877a 0x2a360fd84ba950f))) (q (q (w 0x16ea548c1f705dd 0x55c0ed839b07ca 0x115445545bb82b2 0x2a5e28687749157) (w 0x2a66181845511cd 0xbc2567c2c10eed 0x11c425e4aeb83f2 0x2bc60f2823095df)) (q (w 0x2c162b3858b01b1 0x127624e849f0981 0x127e2888513152d 0x2a5e3b68a770ee5) (w 0x2c1e21282c1155d 0x2c3609b813b0ae5 0x2c4615d83010645 0xc0419182810aad)))) (q (q (q (w 0x2c8e11c856e8503 0x21de17c887715bd 0x15c2593c0950461 0x29e2599c139027a) (w 0xae41914a79888e 0x8e40dc42b985ea 0x2ce6222876a966f 0x136c3a2809514ed)) (q (w 0x110c29b851694ef 0x1dac2ae83c90882 0x29dc1d984b10ed2 0x136421f876f0eca) (w 0x20cc24787750ef2 0x2ac43b984d90ee2 0xd5c2048b390ef2 0x145e1bd837f06d6))) (q (q (w 0x157601a822b039d 0x157427a8a770ee5 0x2b22aec7710926 0x1a9c3b18745049a) (w 0x5e40c5818d09b6 0x1dac27786070ee6 0xecc258870d0ed2 0x1d9441987750aba)) (q (w 0x145c1c084090e56 0x1dc41bd837f091e 0x5cc1c288348703 0x7e4177812913ba) (w 0x18fc3b088491122 0x11ac17982f90c92 0x93c3b1818d11ce 0x13d4386876b046e))))) (q (q (q (q (w 0x1dcc3a2887d0ef2 0x145c1c084d909ba 0x1db41bd837f0812 0xe0622389de86f7) (w 0x964199820f09e5 0x62c0c686a70ec6 0x1da4130851782f2 0x1d943b684450e1a)) (q (w 0x1dac3ba84090e56 0x11cc53a896c8abb 0x10b4303c4a30a86 0x1de443e84c5165a) (w 0x2cb2216c7670aba 0x157643e84c50c0e 0x181e1fb83ed0a11 0x12c441ac24b09e5))) (q (q (w 0xd6c1fb83ed0a12 0x1d141bd87670716 0x1d8253ac77109ba 0x1de443484451656) (w 0xfdc1f68b2d0a1a 0x2ac6204876706b2 0x131c27982290975 0x25c04c8ab106b6)) (q (w 0x145c53a83b300fe 0x13743a2870d0eda 0x1dac1bd87670ee2 0x181c5444229885a) (w 0x10b41148a7588e2 0x288a114c37b0ece 0x11c450a86070a86 0x25450b442d9066)))) (q (q (q (w 0x136c3a2838b0766 0x285e53b876c8a87 0x111c3bc8aed0dd9 0x29de3b583f5088a) (w 0x934056811d0669 0x61c3b186a70d96 0x16e40bc818d0316 0x1db43b48a1714ee)) (q (w 0x1d1439587650e1a 0x150c1ad876b09b6 0x13643b8842d0eea 0x1dcc3b3837b0812) (w 0x7e4177411d8452 0x10b623886068453 0xf522a1c24b0461 0x75411a43ed87da))) (q (q (w 0x8d424684bc8b73 0xdec4fe81fb023a 0xe3c04b87670012 0x2cb42ae834c891b) (w 0x2c0421f84450ef2 0x1cac3b287670eea 0x1db428b8a750812 0xdec3b3876b0e1a)) (q (w 0x1dc43b484db0ee6 0xd36246874509ba 0x1bb43bc845f0959 0x1dac09f8a7910ee) (w 0x9443b1876d10ce 0x1d840f28237049e 0x23ac25d84f30e1a 0x1d1450e84c708e6))))))))) (q (q (q (q (q (q (q (q (w 0x1dc426c84dd0ee6 0x12361c583590ece 0x12b650e84c71505 0x111428885650ef1) (w 0x10e427d82f3087e 0x15f447a866f05be 0x191c1e4862b0c4a 0x1d843b5876d027e)) (q (w 0x23ac236877503ca 0xd7425b8aa10976 0x23e22aec70d0ed2 0x15722b2c6470792) (w 0x136c3a2838b099e 0xdec24684ad0ee6 0x1572246c11d0812 0x1db42228435070a))) (q (q (w 0x191c31288f50792 0x4741ae84090ed6 0x12341ad89a90ef2 0x2a12256c76706f6) (w 0x136c3b9876d088a 0x23d41e484ad0e8a 0x10243b586470c4a 0x26a43bc811d06ba)) (q (w 0x1d9c1bd848d06b6 0x11cc1d584b6895b 0x12b608e8775095a 0x1db428b844504c1) (w 0x1dac204872b0eca 0x2362130c7690eea 0x2c422480f500ba 0x159421e817102e6)))) (q (q (q (w 0xd9c09481791186 0x83c3b8816b02da 0x9843b984d90422 0xd343958a730dda) (w 0x21241e483f907ea 0x191c31288f50c56 0xdec246835b0ed6 0xd743ba84090ece)) (q (w 0x9863b484ad023a 0x18ec411818d08b5 0xe2446c861301ea 0x10f416f839300c6) (w 0x1d843b1813f0aca 0x1cac0a883130632 0x18ac2be88490792 0x1de4323862511ea))) (q (q (w 0x111c3b6444985e6 0x112437681310aca 0x1dc41b388c30162 0x2cb42b0877309b2) (w 0x10243b482610ef2 0xf5c1a6811d06ba 0xd6c3b583f707ea 0x1dd43b3837b091a)) (q (w 0x145c23542618e1a 0x30c4354449888a 0xb744ef832303b6 0xa0409f82f915be) (w 0x253c19244ad888a 0x15043bb455d8ab2 0xbcc19782a70a8a 0x13cc24b84bf0ab2))))) (q (q (q (q (w 0x1516204824f09ea 0x21a401b803d0469 0x1d8417981f905d6 0x15143b184ad0aba) (w 0x4743b787670a2e 0x15f42fb844509ee 0x20ac32088d10c92 0xd3420484490c86)) (q (w 0x13643b98b2d0ef2 0x10b43b884dd0e8a 0xdec1ad876b04c2 0x1db4386848d0ece) (w 0x4762228552807b 0x10d2130c43f08d5 0x10021a6c46b1126 0x2a8a1bdc43d11ee))) (q (q (w 0x94c510442d8c22 0x123613682ec8893 0x31e0b480c702d9 0x12b617780d105d5) (w 0x124a28bc20709e5 0x4c40b945458946 0x6560ca86e68abb 0xa52308c25d09f9)) (q (w 0x144415384fb126e 0x254a309c5470a9a 0x123c24a84970376 0x21ae06780148c77) (w 0x15a2449c26f0a1d 0x72415145698946 0x24de0e7849491f3 0x64e17b81930649)))) (q (q (q (w 0x157c1d2c3a508c5 0x142c17284638ac2 0x26a612e84fe929f 0x13fa50bc4bf0975) (w 0x9741484a758cde 0x2a0e12a8afc94ef 0x2a162f7814d0521 0x2a262b6858300e9)) (q (w 0x2a8e102821100e5 0xde01a80370929 0x55a558c4d70ac5 0x13ba06bc13301ae) (w 0x149451141338952 0x2ce6188855e9657 0x142406a826f099a 0x12f259dc5250a16))) (q (q (w 0x100a1d1c4b90746 0xc0c37d4b3d81ee 0x1c440c586aa967f 0x181c5114b418f36) (w 0x2d0e22a846a8c0f 0x1c825a2c4c90971 0x2d1e3b98901140e 0xa425a4c4db0f41)) (q (w 0x136c3b98b47117e 0x32c0dd816d02f2 0xd9c11884950292 0x4a40378015006e) (w 0x12f4153825b05de 0x12e41058211041e 0x26b45a2899b08fa 0x7cc1d1835b07e6)))))) (q (q (q (q (q (w 0x142c06a854b04de 0x14243038547068a 0x181e07b887a8197 0x32e06583571445) (w 0x22fe25c820f05dd 0x8c41178069149d 0x293e1e489de9337 0x2d1e17784ad1335)) (q (w 0x2d3638a8b4b83d6 0x2d3e2af83fb0a61 0x92c4cd4b518ac6 0x142c1f8853496a7) (w 0x2d5e41b853e96ab 0x2d66178820105d9 0x12525adc367007d 0x11c42484b5d88e2))) (q (q (w 0x2d861de87a096bf 0xc442668b4f15c1 0x2d8e1ae8494969f 0x14c25b2c31115c9) (w 0x7bc11a45319302 0x2d9e26988349303 0x7bc5b4c4cd0971 0x7ac4bd82ee96d7)) (q (w 0x14be298852e96db 0x14c622284470e0d 0x1bba5b7c3bd0d51 0x1fa25b8c785088e) (w 0x14c629886f908aa 0x20245b9c3bd0d79 0x1b0428986bc96eb 0x2de6292855e96ef)))) (q (q (q (w 0x17a2313c62709a1 0x2d8435545e991a2 0x2dee0fc84bc96c3 0x2472515c5111455) (w 0x72c119491d8a62 0x2a141904037806e 0xcc01c8232950b 0xa8c14f8b7d90d6)) (q (w 0x83c1058b4c96ff 0x1c7c26e870a9703 0x2d125c1c1cd038e 0xdfc2554b8583de) (w 0x15325c3c5490a96 0x14cc1fb83570956 0x82c1174b89970e 0x2ec1454b8b840a))) (q (q (w 0xc34197428b84ee 0x13c625184f0971b 0x1c625c7c4a30e3d 0x2e4e2358b91888a) (w 0x2a84326838b1631 0xd9c38a820503ea 0xf4c32641f586ca 0x12f41d1838f06b6)) (q (w 0xd9c238871503ea 0x133c55041f586ca 0x1424293835b0716 0xd94238871503ea) (w 0x132c29a8a2283eb 0x11c41ac838b1542 0x1b9c0bc81648997 0x15f431f869308d6))))) (q (q (q (q (w 0x104c200862b1176 0x2c66393871b088a 0x13145cac4db0e41 0x1c3c3858b19172f) (w 0x21c40fd806d00ce 0x19341c78aa1097a 0xf041f983d30e32 0x96c4d687170e2a)) (q (w 0x14ea033c47107e2 0x1b9c24b86931276 0x804101816b158e 0x2d145c2870f04b6) (w 0x1b9a1e9c71b0826 0x287c108820f02d6 0x2b1a438c727097e 0x21c447981ef095e))) (q (q (w 0x9ac068870f07a6 0xe141c7864d10d2 0x14a438c87270b4a 0x19c284851107fa) (w 0x132c1ad89ad07e2 0xd9438b81f50e4a 0xd74238871506ce 0x7d620d873280cf)) (q (w 0x19321e9c4db0e15 0x9ac49b44cb8d16 0x132e24a84cb0016 0x2e52294c43f0ac5) (w 0x7fc0f7870b09e6 0xe3c326468b840a 0x1c8426d870b0396 0x12f40338495098a)))) (q (q (q (w 0x1cce238868b0972 0x24ee0e48b8104dd 0xd5c29a850b07a6 0x19c4198495095e) (w 0x1a2c25c87330e42 0x149c06543d388e2 0x19c41984a706b6 0x1c54238868b0746)) (q (w 0x132c0378870943f 0x1c6450f82690e1e 0xfc4284893b07e6 0x129c1ad8527135a) (w 0x1254419871507a6 0xe141d184b900ce 0x1ccc238868b097a 0xf4e238868b168a))) (q (q (w 0xfce238868b1689 0x132e1ab85271429 0x132c31184a706b5 0x1c5406a8509099a) (w 0xe8c25c80671066 0xfcc1e984710d16 0x129c266853487a7 0xf4c28583f106b6)) (q (w 0x20cc34584b90746 0x19e38a847100ce 0x1c921e9c06f029d 0xfce20484130a9a) (w 0x2bf2265c20f0a2d 0xf243a34535858e 0x1cce48d87528d17 0x1b62438c2c70a99))))))) (q (q (q (q (q (q (w 0x1fca48dc4130836 0x24ee48d86e3082a 0x28563e784250da9 0x141e28380d504e9) (w 0x287e49d8a150fb1 0x1fc258cc57f0aa9 0xcba5c0c6e1082a 0x8ba5ccc247062e)) (q (w 0x33c13a406b80d6 0x8ca5cdc2a3053e 0x19c391406b80d6 0x14025cfc71f173b) (w 0x16b61e484d10b5a 0x287a57ac17b15e9 0x1a725d0c4090a9a 0x2334235496f92de))) (q (q (w 0xbbc0fb886a9747 0x171430a4ba585da 0xb2c18583308b8b 0x1a840ce871a8c2b) (w 0xad42a0419d90ce 0x244e04a891290cf 0x28525a0c19d1681 0xd0c4c9491b9236)) (q (w 0x18560d086149327 0x28ba50ac1ef0a85 0xcf453d4a2f82f6 0x2c7e23d8b1e94f7) (w 0x2a622fdc33b0bf5 0x11e42604a99832e 0x127623b849c8983 0x40224cc4770931)))) (q (q (q (w 0x2c1a07fc0ff0016 0x161c04541018336 0xc0c49945878ada 0x2e9e168832e960f) (w 0x22825d4c88708d5 0x74a5d5c0110026 0x520e9c2750016 0x9d65d5826b03da)) (q (w 0x12be2488983095d 0x2eae11882030155 0x23ca5d6c9ad1445 0x25c3264baf83fe) (w 0x13443e74bb18132 0x2ed63f88bb38fba 0x1f5c5dbc5130fb5 0x20de41b85409773))) (q (q (w 0x8ba5ddc0cd0291 0x227c2ab4bbd83de 0xe0c025489f94e6 0x14d612a8534977f) (w 0x28ca5e0c0cd05d9 0x134c2b14bc3898a 0x134c2978afa978b 0x2f2610282ea978f)) (q (w 0x13fa5e5c24715f9 0x16d42f5457f8afe 0xbbc03781488bd7 0x3ac2684bcd895a) (w 0xd1c1a18a9e979f 0x4b4095857297a3 0x2f5623984b897a7 0x2f5e48c88510c99))))) (q (q (q (q (w 0x23445ecc3a70a95 0x2f76128823097b7 0x8d25efc30f05dd 0x9a41754be18122) (w 0x2af401c82a097c7 0x2f8c5a7403984d2 0xbaa55ec30903e6 0x106c2684be585e6)) (q (w 0x2fa607d812297cf 0x2fae01a80330545 0x25ea5f6c2690a65 0x2fc61788bef80d2) (w 0xbaa5f9c1c70469 0x82c25c4bf197e2 0x2fde0e4829e97eb 0x155a5fcc4550e35))) (q (q (w 0x21c2515c4391456 0x136438f4871940a 0x2fee4c8854c940b 0x105c29d4bfd8a92) (w 0x254a20bc4c1093a 0x127615b841b01da 0x13f2260c25d0525 0x128c56349539632)) (q (w 0xc94446895e9633 0x2ffe0f584ac911b 0x218c600c12f0df1 0x9541974c0382e6) (w 0x1522603c317180b 0x4fc6004c098a4a 0x1b543ab87689803 0x3dc07486d49817)))) (q (q (q (w 0x2cbe2628b2e981b 0x1b9a607c4dd1009 0x1bba608c135027e 0x3ac3c04c138262) (w 0x1da260ac6cd0e1e 0x303660686cb01d6 0x305e0c181870d69 0x30660088013029d)) (q (w 0x1ad45a0823b0649 0x3dc14a4c1b8f36 0x307e0978af4983b 0x2f8a5b4c1f316d1) (w 0x6141914c2183e6 0x18c45394c23855e 0x5e437d891502e2 0x30963ee833113a6))) (q (q (w 0x15dc16f821f0529 0x309e2d385a90bc2 0x59c0b1807b08c1 0x30a626e87ec82cf) (w 0x15340a984c715a1 0x2144884c2b8946 0xf244d44c2d8476 0x136426e88ec9353)) (q (w 0x14b643e852c91db 0x155a617c60f06b5 0x234416e84ff0862 0x19ea618c5e10cde) (w 0x9ec131851f0ba6 0x174e2888ac884c7 0x1e82564c55708d6 0xcca11fc98b047e)))))) (q (q (q (q (q (w 0xa64117498b849a 0xd4c3114c3385d6 0x227a311c347068a 0x143244fc3030896) (w 0x94c1994c3584d2 0x1d463a8843a986f 0x29263b48c0d1491 0x2aa61cc1c91715)) (q (w 0x5ca61dc2110416 0x30fe09f8c3d810a 0x180a620c65f0985 0xc042ba4c43889a) (w 0x11442268604988b 0x31260fd886a988f 0x310a625c4450f99 0xe642a94c4388a2))) (q (q (w 0x73407d82a2989b 0x314627b8b9a989f 0x314e15a82ab0ae9 0x22125f8c1f717e1) (w 0x5141764c55828a 0x316604a86b098af 0x18463eb8bb90c21 0x70a62dc0fb0241)) (q (w 0x7bc47945bd8b7a 0x317e04b823098bb 0xb6a630c0971109 0xefa493c4fd124e) (w 0x24a41e64c638482 0x1074210844508a2 0xc8c37589330bde 0xe441b88a5a879b)))) (q (q (q (w 0x10e4235855907b2 0x177c31a88870d1e 0x4fc16f87510bce 0x31960c682f9088a) (w 0x13643e94c678f9a 0x1f32635c47118d3 0x128c2a44c6d827e 0x16ce2d9865c98df)) (q (w 0x19763ea890109e9 0xe143e6813f13b9 0x12fc625855898e3 0x22444688c710976) (w 0x63419185ef0be2 0x1c5c639c7cf05f2 0x12ea63ac7971192 0x2b3263bc4c70716))) (q (q (w 0x2b442a5854d0a4e 0xa9c15786d518ee 0x1eac26c87d518e6 0x132441a4c738fa6) (w 0x31ce639871698f3 0x11c41d183f1185d 0x1da43d58c7518e6 0xd40ea43a38f2e)) (q (w 0x1f3a01ac22f0462 0xb742f3863518e2 0x11cc25e87cd027e 0x7563eb825d05f2) (w 0x940da8b0d0ca5 0x21b426082dd0c22 0x1ea40a685df1252 0x97417c854f0e6a))))) (q (q (q (q (w 0x139452d40258fae 0x15541f08377073a 0x21bc29f853d12be 0x942f7867f0d1e) (w 0x1ea43ec88c91772 0x1e5c17c854f0fa2 0x1a42012c7690fae 0x31b416e43779896)) (q (w 0xc92272c5df07c3 0x13942f7886f89d2 0xbe40c683770faa 0x75423e80250f9e) (w 0x1da43eb825d0f2e 0x54a0eac3a30e2e 0x7bc0ea43a3897e 0xfc41ea41d58f02))) (q (q (w 0x6ec14b43d58a1e 0x13cc2f485a689cb 0x14622f4c07f10c6 0x30be07780f300ba) (w 0x179c2bd882310c6 0x8c40f282df0ea2 0x1f3c12784450bd2 0x1cd43e984d90faa)) (q (w 0xdc453d45e9827e 0xf042888a3a8ea3 0x13d251dc50f0a16 0x11c451d4a7b8916) (w 0x17a43e7813f088a 0x12f22f4c7170f9a 0x17a43c04c7383f6 0x27522f4c1d50ed2)))) (q (q (q (w 0xa1263ac445136a 0xedc4688c7b94b6 0x169c48d8423083e 0x1b5460689d518ea) (w 0xccc0d181a10d62 0x1f543e7824f088a 0x1f443d487d309b2 0xe441ec87508847)) (q (w 0x18fc4ee843908d6 0x169c40b80b111ea 0x25c04c8863110a 0x111409f87d100fe) (w 0x274c1658b548ea3 0x18dc4248823181a 0x153c28783c10872 0x1f3c2228471027e))) (q (q (w 0x1c5c27b87cd0846 0x17a417982fd0dee 0x23122f4c1d50f02 0x28aa4eacc0d0342) (w 0x208a515c8d111ea 0x9344b949d593aa 0x2bc263fc24f18fb 0x2bc60b982df00fe)) (q (w 0x8ca510c1a11441 0x15f45784c8180fe 0x30bc4ee4c839092 0x15ec31a882310c6) (w 0x30be09f82dd0bce 0xe441e383710bf5 0x277421c846b00c6 0x178447a863f05c2)))))))) (q (q (q (q (q (q (q (w 0x1bdc4ea85a7102e 0x111461782f305fa 0x1da412e87350fa2 0x25ec19949d5827e) (w 0x1e044ea87ce990b 0x31fe63f87ce93ab 0x27563eb89d50f99 0x1c5a643cc7f1441)) (q (w 0x7542f489d593aa 0x1ac40c587ce8bd3 0x321c36a4c89849a 0x322e0c081870dee) (w 0x321437b817d18b1 0x5da510c1791442 0x1bda62cc2df112e 0x288436a817b062a))) (q (q (w 0x1c5c0bc8c890666 0x1f3a0eac1d50bd2 0x30bc3e645e9831a 0x1da4617c7351443) (w 0x1e5c17c81d504b6 0x1e5a642c7cf0f02 0x321638b8c850bd2 0x250a644c0f30acd)) (q (w 0xfac059801f06e2 0x11ac2ab839b00a2 0x5640ab817302e2 0x16842bd88870d1e) (w 0x115416e85e70bbe 0x1da2646c2fd025e 0x288639a8c8b1442 0x11f41de86030bf9)))) (q (q (q (w 0x108c1c88371083e 0x1f3422289bf18ea 0x322c10a87d10f52 0x1c5c6438c0d0daa) (w 0x1ac41268aa8883f 0x1bdc51082f3083e 0x1f4439a8c8b191a 0x96c27b87170f52)) (q (w 0x2754642878103aa 0x1f3c38b8c851916 0x1ac4125866c83ab 0x2bc220fc7cf033e) (w 0x31b4211c8170bbe 0x1f4c2668c5c8bfb 0x275659887d509b2 0x107e0ea87db083e))) (q (q (w 0x34c06e820902c5 0x1f4c238850f07aa 0xc6c12587d509b2 0x107c0ea87db13aa) (w 0x85404e808a883f 0x167c04f81588117 0x288617b83250be2 0x114c22783bb0c09)) (q (w 0x22c35887cf1442 0x16c2b9856b0b0a 0x5cc16f80ef01e6 0x17bc40b85df13b2) (w 0x1cd43e887a9064a 0x1da411b812f05ee 0x1c5c20f86f70f2e 0x2cc43ed408b8f02))))) (q (q (q (q (w 0x23c4464456b83aa 0x17bc3e9832308e2 0x1f543cb842309b2 0xbdc0ea87db0ad6) (w 0x1e0437b812f0f2e 0x22e38b841f0116 0x205c20fc8230f99 0x8dc15783270bde)) (q (w 0x1f6a211c7170ed2 0x303421181d513aa 0x1e5c04586d50e2e 0x11c056408b8f02) (w 0x14f2211c6b1033e 0x284a2b5c67f03be 0xf742914585888e 0x23c657687da8a47))) (q (q (w 0xc942748b310fa9 0x1f6c3c085fd0bde 0x23c22fec79703aa 0x289c3cb49d583aa) (w 0x289e10285629443 0x7543ed82310402 0x17bc510817300fe 0xb742f3857b0bbe)) (q (w 0x4bc3b487d704ba 0x1e043cb86f705ee 0x2756045871713aa 0xb7409788f10ded) (w 0x8dc19285ef0bbe 0x1e042fe87170f2e 0x275412d871703aa 0x324108816a8bfb)))) (q (q (q (w 0x1414283889301a2 0x1bdc13885610ac6 0x27542fe82f305ee 0x1e5c0ea87db0f02) (w 0x97404587d68193 0x22e3b4878104b6 0x9c61ec83911285 0x11ac07780f300ba)) (q (w 0x208c43185c30872 0x179c2bd8635110e 0xdac3e7813f05ba 0x1f443d48a7f0f9a) (w 0x10fc38b87ab0e6a 0x17f609789408a0f 0x3bc07980510acd 0x23c609789d902e6))) (q (q (w 0x16842bd81590ade 0xab415482dd0bce 0x1cd43e887a90646 0x4bc21f87970ed2) (w 0x1da428386f70bfa 0x16c13845078e2e 0x10e423580ef01e6 0x5c40b982e10b86)) (q (w 0x205c2ef8891110e 0x9c609f85ef0bea 0x17417088950b85 0x3bc079856700b6) (w 0x16e09f817102e6 0x10e423583c7084d 0x169c40b88f50c7e 0x18b447087d700b6)))))) (q (q (q (q (q (w 0xab4215856f0372 0x1ea415388c90562 0x4143b487350fa2 0xf1e3cb813f06d6) (w 0x1fc2b782410845 0x1f443d4817300b6 0x16e11b813f0e6a 0x6e4121861718c5)) (q (w 0xe4430186050b6e 0x170c21c846b07b2 0x169c40b88f50c7e 0x9c41e3832700b6) (w 0x1f341b587cf027e 0xbdc17a86f714fe 0x1cd43e887a90a0e 0x1c5c3cb87690f56))) (q (q (w 0xf64581405b887e 0xe4421c828f08d6 0x15dc31f82b9064e 0x16a440b827111ea) (w 0x4fc41189bf0b4e 0x29fc3e6836b0f9e 0x1eac39a87d10f52 0x307a121c2af087e)) (q (w 0x1bdc17b812f0d1a 0x16c36a8c0d0486 0x1da43c0808b0192 0x1c5c3cb81d50fb6) (w 0x16e3cb87170bd2 0x25da045c5250ac1 0x1f543e782d1034a 0x7543ed856309a6)))) (q (q (q (w 0x32602d832f0666 0x11ac3248849083d 0x1f3c21f8c0d143e 0x1ac4598866c8487) (w 0xc5c3ed4271834a 0x75402d8c7f0192 0xc5c13883328193 0x32463f8c8b0486)) (q (w 0x1e040ea87db00b6 0x31f2064c7170f9e 0x235a121c7cf165e 0xf94478839b06e2) (w 0x221c0ab815908d6 0x9c609785a10af6 0x7543ed831700b5 0xdae0d18976851f))) (q (q (w 0x1f5c2928875164d 0x1bdc0d3812f1492 0xcbc15382cb06d6 0x322c121828f0666) (w 0x2cbc3ea87810f9e 0x1f6c38b805b0192 0x794633405b83aa 0x946388471097a)) (q (w 0x136c26e88910fa6 0x1ea446483230bde 0x1e5c0c682f90fa2 0x3262388b18804b) (w 0x1f543e98c4b15e5 0x15520eac4db09ba 0x1f5463785110746 0x10241af42438fa6))))) (q (q (q (q (w 0x754012428f8a22 0x1e5c3a787cf031a 0x16c3c087170fb6 0xb7c13885e6804b) (w 0xa420eac12f08aa 0x11c45aa427191de 0x96c12e87d706d7 0x13743e9876904e2)) (q (w 0x1ac463a87cc8747 0x68c36a8a1f181a 0x31c459a43c78342 0xb6c2f383e58c6a) (w 0x1e04238836b04b6 0x1d3c26e87d30fb6 0x251a211c05b083f 0x11b42f184911056))) (q (q (w 0x2ee412e892705b6 0x1e043b484230fae 0x1d3c26e87d30f9e 0x11ba211c7d900b6) (w 0x6ec21144278842 0x16c3a787810746 0x1f3442488628747 0xa42211cc710c6e)) (q (w 0x2bbc12d8c71126a 0x1f32248c7db06d6 0x97453b85d71862 0x1f6c24887d71772) (w 0xe8c0f2821f0fb2 0x1f4c3e787810ed2 0xe8e02d874f09ba 0x5e40d081d50ded)))) (q (q (q (w 0x1f3c39a87d10f52 0x224077857083ab 0x15dc1128297010e 0x17942f186510af2) (w 0x97449382db036a 0x1ea420f87d71772 0x13743c087690e6a 0x107e3ec805b0e9e)) (q (w 0x88c1468c6d18b1 0x1d3c3e78781083e 0x1da438b83a300b6 0x18dc48187cc851b) (w 0xdac577825b18e2 0x11442ab441f8fb6 0x254c49484c30d1e 0x1f5c5dc861104ba))) (q (q (w 0x194c33081b5083e 0xe8c14681e518a6 0x1e043b487350fa2 0x136c3ed87cf0e2e) (w 0x16c3a784dd0fa6 0x5e41e3428d8fb2 0x8921d1c7cf0fb6 0x80c5a243c78b8e)) (q (w 0x21ea0b6c0df02da 0x5b436a8c0d030e 0x6ec4c1835b135a 0x1c5c3b487ab078e) (w 0x1f4c2388a1d0f9e 0x96c26d87d509ba 0x96461d84f282db 0x5b403f80850d62))))))) (q (q (q (q (q (q (w 0x1f4c26d87d506d6 0x1bdc1d182f309ba 0x1c5c3ed828d05fa 0x1e0402d874f004a) (w 0x14fc213853c8a0f 0x6d430889290cfe 0x1f442ba86530cb6 0x1f6c17d84dd0e6a)) (q (w 0x96449044279772 0x21433f86b10a7a 0x6f414883c7029a 0x1f5c5dc825d084e) (w 0x943b487810a0e 0x136c3ea87cf0e2e 0xa343ec805b0e9e 0x1bdc1d182f3147a))) (q (q (w 0x1c5c3ed828d05fa 0x1ac20dec781004a 0xa9c0c5832d04b2 0x1f6c57784910846) (w 0x3bc0798a24878f 0x15ec33781770c22 0x1cd43d485db0bae 0x3cc15a89448923)) (q (w 0x124414b8a7701de 0xb6416b83c70fae 0x794110821f03ce 0xbec37b83a3037a) (w 0x1ea414682f305fa 0x1da43c087350fa2 0x1f3c38b80250fb6 0x13743e984db0faa)))) (q (q (q (w 0x6f63ec805b0e9e 0x176a146c2fd0ded 0xdac12d829107ca 0x1f3c3c087db0ed2) (w 0x1d3c26e87d308e2 0xa340ea42b580b6 0x7563ed87690746 0xcb41798201083d)) (q (w 0xa9c15b86d503aa 0x943b48781056a 0x1d3c26e87d30f9e 0x109a146c7d900b6) (w 0x29dc138814d0ad6 0x9745dc821b042e 0x75419a42b58fae 0xad415382b70daa))) (q (q (w 0x8dc10b821b051a 0x1e043b487d9037a 0x1d3c3e78717004a 0x30bc3ed41bd80b6) (w 0x1f4c06487d704ba 0x2a74358818b0ed2 0x136c3ea84dd1202 0x144454a41d58e9e)) (q (w 0x15d4637866f0ca6 0x21cc15982a70b4e 0xbec59086d51816 0x1bdc3a7808505e6) (w 0x2a74358818b191a 0x3243eb825d0f9e 0x1cd43ed87690fa6 0x24040ea87a90fa2))))) (q (q (q (q (w 0x136c26e87d5037a 0x9402d874f0f02 0x3222012c7cf0e2e 0x95452341bd81de) (w 0xa3626e87d283ab 0x6d2159c4db0fa9 0x1d3a15ac56f0bf2 0x13ca16cc05b09ba)) (q (w 0x1f5417dc4c5175e 0x9402d874f09b6 0x2a1410b8270865b 0x1e0419687d704ba) (w 0x9c602d874f0ed2 0xc82196c32d0fa5 0x97410d821f10f2 0x1e04138832d0fae))) (q (q (w 0x1f4c02d874f0ed2 0x9c616c87971192 0x1f4c26d8ac30fa9 0x13f429185008747) (w 0x15d42fc867b036a 0xab415483c78ade 0x16c1d1874e87cb 0x11c459d441f804a)) (q (w 0xb6420f8270884f 0x1d3c26e832c84e3 0x129429642d980b6 0x158c2af845d14fe) (w 0x1eac26d87d5098a 0x13743e982d9065b 0xbcc012805b0e9e 0x1e0413882f70dee)))) (q (q (q (w 0x13741d142718f2e 0x16c3a7827105b3 0x136c3a74271804a 0x2cbc3ea805b0747) (w 0x15c2012c271004a 0x9ba02dc089010e 0x303438b40d581aa 0x111409f8a2a84e3)) (q (w 0x12463c087cd083f 0x17c4248825b07c1 0x63419185ef0bbe 0xf863c087cf05f2) (w 0x124611b81e510ed 0xf863ed83e10e2d 0x14f4328847f0369 0x17cc210882b1886))) (q (q (w 0xc8c49986eb079a 0x1f5c5dc8717031a 0x1f3c3e887a907c2 0x1f643c087db05f2) (w 0x241c2488232836b 0x7942a143cd8392 0x1f443d487d518ca 0x31221f0c7cf0f02)) (q (w 0x1f4c47c890701f6 0xf8463584d91476 0x111401282f90f56 0x63427b8751027e) (w 0x1f4a248c7810f9e 0x12443e643cd879a 0xb0436a82a70e2e 0x108c57744918fb2)))))) (q (q (q (q (w 0x13743e981e50442 0x1f443d484db18ce 0x108e3a7818d0f02 0x1f6c3e787170922) (w 0x8dc64141b5836a 0x4fc4af888d0d32 0x1f340c682f9088a 0x1f643eb87810f9e)) (q (w 0x319410b888c8923 0x136c0c682f9088a 0x1ea4248874f0f9a 0x1f643c087cf0fa2) (w 0x1f6c0da87170fae 0x4fc457841e836b 0x1f3c21187168923 0x13641f044238fb6))) (q (q (w 0x63427b87cd0ea2 0x1d441e687810f9e 0x13dc3c087cd027e 0x1c5c3e7818d004a) (w 0x12ea1e6c7db0846 0x82c25d43e183de 0x1354566442383fe 0x296a252c4f309ea)) (q (w 0x15642ab839907c6 0x2a1c2f8837111a2 0xf8e22282f9064a 0x17c4283c8d11255) (w 0x20c05d88d88a47 0x156416e839900c6 0x319443188230b86 0x23443e68445027e)))) (q (q (w 0x17c440b85df1122 0x94419286b10bde 0x1cd43e887a9046e 0x1e043ed82f90f9e) (w 0x285c2ac40bb89c2 0x79431b869918e2 0x111409f8c651906 0x1f3c3e887a90f9a)) (w 0x1e043ed80bb05f2 0x2ee38b84e10e9e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(18,12483739734),(26,1035927981665935530),(27,1040455770549117063),(28,1094477526137757831),(30,14564114486),(45,122406174417886809864421391),(51,16309346334),(53,96768768655499),(56,1425454),(69,1139547611231649980),(93,76171218804081980063727648),(98,65289816507427531120648328),(99,8117414157133615882380),(100,9187573055923462521006),(101,1121530463943147702),(106,116010960470195),(107,703177750965524787600633831443),(127,12215058583),(128,4464548965583463874585),(142,14020088509751603503195),(153,136905372827849),(165,12483526811),(166,3383607),(169,136905372827879),(179,623985859804967667872587481233),(182,2709796464204963109035270068232832603465793550),(201,11806208973588706598929),(202,702614870398582801),(206,9664208929),(218,1135043458022162497),(220,1819509228529057826),(222,117570471175457090184601610),(225,10847144907794660253702),(226,10847144912192706764806),(233,8929260061856313491623),(234,1974465),(244,163830319898634),(250,4464634531228745654297),(276,103366643802266),(287,8855301942176215605295),(289,940909692278124850247493140540),(304,1585388571379564576),(305,36272091640008663909163026),(306,11289920815357093109778),(312,100065759379479),(314,601696894284350887331099623488),(320,114859759342597481028821024),(322,517249969341432039186687935647780430217282),(325,1378133375638200343),(326,15435743279),(327,1121528813869506649),(345,16106831919),(346,3763586205428801142818),(348,11806208973589042167833),(364,139104931725359),(381,139104530342119),(406,626472622208483092661764014127),(422,29319845736440270149992480),(423,14794739153262386675778),(431,1121530463808970968),(432,1139547611231781084),(433,1468229558448218118),(436,127008761110663),(437,1135043461848555698),(443,5050916748228279694515076392779808),(445,27506309415048039130251290),(448,29319808829438021958082586),(452,181424519471114),(465,11677868118),(466,130306960687260),(467,1711502556964552764),(483,61479310120983581738325012151831691298),(486,1135040709243093057),(487,12470512451469814947858),(488,12470512453668838203410),(489,111612913737874),(490,133605830836370),(496,15839346863),(497,20771459311632247167015871874968453152),(498,503638508511097501600358558098449668390946),(502,14564352146),(504,133605831123122),(505,8560117965864955469854),(518,122408203798455938494070850),(523,4192710258614144095408718211193115768867061794),(527,8458366497383650357368226083987487),(529,1654961),(531,1139547611231740086),(534,511805285337479959051515661745160391819330),(539,127558852468871),(548,106113610784913),(556,2515266406971510306941989988876316),(561,1139544860371943580),(562,16913244316),(563,1094477526070509718),(567,1621353595046060072),(569,16242229475),(570,124804368777350),(582,1094478076094660755),(584,8458542304514273450104985848602655),(588,299613227610234533880162320418),(589,27808651527870649867649038),(590,4464580488031405129753),(591,63475320946320323218677814),(592,13282160193960348811304),(594,1121528812595069104),(598,103366643761299),(599,1117024664487215270),(608,11437499272096421175318),(609,200118633341004),(613,1974461),(616,12618090910408166268950),(623,213862528630830),(626,1396207697397170198),(632,1121528814205984944),(643,15385670021749374943292),(650,13872496542212319518776),(651,16175169725),(652,337788664958500870),(655,13724918087124272185396),(656,13724936101522781667380),(657,11843895159597141033020),(660,139104060145757),(663,1117027414004564156),(664,138548934877277),(666,1121528811319943351),(674,1121528813870170278),(686,10551947455322220896270),(690,34760011924706101771681818),(691,14351864145614343323654),(692,1121528813870129327),(694,14647012050793696149510),(695,1747451634491129890),(696,14942159955973048975366),(697,15089733908562725388294),(698,1842027226665910306),(699,3449143),(700,3481903),(701,3514655),(702,3547451),(703,1715935237420761138),(704,3318025),(706,12765583798204147130397),(707,163421989087055435124835434502),(711,3318037),(712,3350805),(714,3449113),(715,3514649),(716,3547417),(718,3350811),(719,3416349),(720,3514653),(721,3547421),(722,16309346506),(726,34760233285634986286137366),(727,102816283967515),(728,277330306866276256178634031138),(729,33853944789819433242918946),(730,1805998429646946338),(731,14499591248083033849922),(732,8486322025257252274310),(733,25942769225122153478127861994331950864809295323162),(734,14352026281799475060742),(736,1666466560019677234),(737,12765561280205473407007),(738,2711851),(740,36574286084320138514333728),(741,3547439),(742,3186995),(744,11326598117525976858630),(745,136901546647641),(746,2629943),(748,132504104698016),(750,3547447),(751,3383611),(752,3416379),(757,1427696060947824674),(758,80273610948643),(763,3547457),(764,3187043),(765,3689727158897085054986),(767,14647165200672710262850),(768,3187015),(769,14942313105852063088706),(770,15052993570294320398402),(771,26296202859679909463449614),(774,139104395952285),(775,136904701657289),(777,5050894460773731803735194545209366),(778,1121502422637977753),(781,3318097),(782,3187027),(785,138555110088899),(787,284755528881373903497283764246),(788,3514711),(791,2842945),(792,2842911),(794,3514715),(797,571996609764109550677930729494),(798,80273610948675),(802,1139516820946133145),(803,12618090910408166268998),(805,80273610948709),(806,80273610948638),(807,1035908187906162790),(814,1121493071755526230),(817,1089951383434608754),(818,1080944184179867760),(819,702641815480746012),(820,1116972981198831736),(821,2482463),(823,3416435),(824,3449203),(830,657604719695413264),(833,101167352135815),(834,3579060201952221806617),(837,34760011924705551143452694),(840,616566985867709920896671514656),(841,11585118278274758623261),(842,106114683740217),(845,11437373169657520209951),(855,86441553801713006451875865),(885,309521584070535900715876286496),(890,11806208973589243494429),(916,284753715345052483775252078606),(921,136351119515694),(931,27808651550416138681237526),(938,10551929440923711381518),(939,16926990841650492131713038),(940,1121528813870399686),(987,2454419176951518759556780883509282),(993,1896081970556502072),(997,1134987379708313724),(1034,16108011694),(1035,3383583),(1036,2629919),(1037,1445673074652561430),(1038,1558330689396105298),(1039,1292568831210160160),(1040,1117024659184681049),(1041,10551947470165694996502),(1042,86447346525242053827764246),(1043,1292568830941724704),(1044,102816283074587),(1045,3449209),(1046,36573843362462369216593952),(1047,1445722008624889912),(1048,36574286156377732283760672),(1049,133606233923782),(1050,16175169711),(1051,36573843403009611417452576),(1052,2892063),(1053,3088695),(1054,1080990364070625377),(1055,131951059804190),(1056,102816082608267),(1057,247613398103517356856889901090),(1058,8965991418767879520390),(1059,100615380738099),(1060,3547423),(1061,102816082608270),(1062,1116971880479072353),(1063,1094477526070378553),(1064,828762948495417479),(1065,11806425149669892284448),(1066,1080949679992873053),(1067,86441553801713007995387935),(1068,708131022280062442320593084447),(1069,8855139778499468304443),(1070,94012136865822),(1071,828762948696744083),(1072,101167352135703),(1073,10551947470165694996494),(1074,86441775180659589822799886),(1075,13872496536165005320233),(1076,8965991420966902775942),(1077,873796744135131270),(1078,11437526296992653131814),(1079,1441214007528095776),(1080,76171514204269011489194167),(1081,10551974489564368805902),(1082,16980541611),(1083,37781330205425513064038426),(1085,16926990841650492131688462),(1086,16980517096),(1087,19647258394216945615552526),(1088,37783211944482009621430304),(1089,1139513522008596634),(1090,80273610948694),(1091,3514721),(1092,2892097),(1093,309517654212945806846964482062),(1095,873801142584434822),(1096,3383643),(1097,8966135548799832473746),(1099,2580767),(1100,851266649558089786),(1101,80273610948698),(1102,707150362641645626),(1103,37783211917454912755327005),(1104,864771402066083904),(1105,80273610948704),(1106,837749804301860922),(1107,106115557163168),(1108,12953518240),(1109,37782510927659966457446429),(1110,1445686270402805782),(1112,2810167),(1113,1292563883072208918),(1114,3449175),(1115,2810143),(1116,26599578080260235488083990),(1117,3383639),(1118,3088727),(1119,124257364689050),(1120,1292563332980850710),(1121,819735405792378934),(1122,106115489980576),(1123,139101174358176),(1124,1116998272918667321),(1125,1040432131183337622),(1126,136351656386614),(1127,2892119),(1128,3416445),(1129,1116998272918749241),(1130,1135039060446158972),(1131,14315123807345938333762),(1132,2804242887868810346502),(1133,846779546028261515),(1134,58639839069356077190865030),(1135,1121530462130856089),(1136,1139547611231617208),(1137,106115422945458),(1138,103366643826827),(1139,29319845722916825407553568),(1140,6899852479376994861102),(1141,129755929600175),(1142,869298094524391520),(1145,133606502359210),(1146,3416411),(1147,2842967),(1148,1040432681274695830),(1149,133606166642866),(1150,9298280537558256320614),(1151,12765664863547799822362),(1152,1121524407836917846),(1154,16108011715),(1155,1040432130981970062),(1156,1134992872366907451),(1157,8486340029205837258813),(1158,8929061886975671803965),(1159,15503745190),(1160,19647110820264355939139598),(1161,80274080784430),(1162,85768349671451),(1163,102816149790859),(1164,842274297670213779),(1165,10201538649),(1166,16912711773),(1167,1654973),(1169,13873037007704923242552),(1170,11806208971939372072977),(1172,3383667),(1173,14020610960294868123708),(1174,79172421296218),(1175,131951059804250),(1176,1715907196183052320),(1177,37783211921949166198521888),(1179,8523413684433464967302),(1180,103366643761203),(1181,136349643120727),(1182,4612231017211802386520),(1183,102816149790862),(1185,2028448957264014187361744988487686),(1186,247607957051741242705001398278),(1188,13872496542762679066649),(1189,1135043453391888414),(1190,102816283836477),(1191,626471413319534461378024931483),(1192,227808473501008997628787286042),(1194,124526259304315772796862496),(1195,1116976274834137143),(1196,1121530462130938039),(1197,6863008486290155315225),(1198,11585073224686030372890),(1199,14020088512500852293692),(1200,3121467),(1201,15167873163),(1202,11806461178466844147744),(1203,139104396001450),(1204,134705007132828),(1205,139102985822269),(1206,139104597450972),(1207,1080947483117101080),(1208,131947905138705),(1209,131951059804246),(1210,1116999922856960055),(1211,79172421296214),(1212,139100838338653),(1213,12685009038),(1214,11585073225236054728730),(1215,132506990731465),(1216,11745411214),(1218,1693481561116835896),(1219,127555160899614),(1220,1080959577744744497),(1221,869298093920878737),(1222,1396207697464320022),(1223,9150449786876590481433),(1224,138554908754137),(1225,121510599155912),(1226,9298280542513307254996),(1227,13872496542762007986201),(1228,113643639274792352479641625),(1229,7158129430352400441490),(1230,116560246309013),(1231,8486326530506415587462),(1232,684627416971264024),(1233,9150454358654328242328),(1234,1094477526070542490),(1235,106115422830746),(1236,111829918476942290041921591),(1237,1950091627960090650),(1238,133605831188693),(1239,1400655221998616608),(1240,6715398548333900587023),(1241,1292581477406097430),(1242,1292586425544015904),(1243,29319845722898681519357974),(1244,10551929440923711389721),(1245,11585118260681431556122),(1246,1094498968359362743),(1247,27808651491856696322809878),(1248,309504657042854804172140847118),(1249,693282995252667918627511648273),(1250,2332704912893443004169322554933270),(1251,134156727935186),(1252,1292566082363932698),(1253,16175169738),(1254,11806479192865420607517),(1255,2028466291749516060052333485178886),(1256,136905372786864),(1257,869298094524833945),(1259,931027632500050764523907579929),(1260,10551803340134145040406),(1261,86441553801710807428620317),(1262,12765709902292852490266),(1263,29319845736440270149648410),(1264,35063091961364546388115530),(1265,1012661248707141040212998701062),(1266,1099011914909311159),(1267,8296213655892576140887563882840074),(1268,15167996043),(1269,16309346443),(1270,111613450535046),(1271,1950088878576943126),(1272,1544765462205054998),(1273,102815746965565),(1274,1292563883072307222),(1275,16926990841650492131721238),(1276,1589788262728417294),(1277,1585386372356341792),(1278,8486412110995305644166),(1279,1035929081647349934),(1280,869297544366366874),(1281,132506990280809),(1282,15435964446),(1283,10551929453568162258970),(1284,26599578080272879938953242),(1285,1094477526070411403),(1286,37783211944479808718872593),(1287,2515308503280075497729613917339700),(1288,10588976081698453446681),(1289,12765561280206010277917),(1290,16174669966),(1292,75264598474125007253782681),(1293,116561857282242),(1294,16175087821),(1295,16644243545),(1297,134156727894228),(1299,139102986404011),(1300,72846488039968136470396960),(1301,1032515441575152628765896966170),(1302,20106601840634950078114440799060049926),(1303,10551947485558790660121),(1304,2312442302471295245170064052396050),(1305,1139540462862344379),(1306,215421213946507966181938552846),(1307,7545972555182002948031948809470034),(1308,7707625169460437396075983185444930),(1311,1292583676697788442),(1312,104576400452743212436971546),(1313,940939013525403965817992208413),(1314,1292568831210225696),(1315,1974448),(1317,1139544860908806301),(1318,12618009843415447429145),(1319,284755528881373903497283764250),(1320,101167351095319),(1321,57128644878783260614418486),(1322,13318999627365622546498),(1323,12617969311018800898073),(1324,849303339624973870246088081440),(1325,33853944789823832900304962),(1326,13651113095330674655303),(1327,12064621030353373036610),(1328,7626953570371634206016490371997718),(1329,86749319432977109074837529),(1330,4021727996733640753158),(1331,106115221561504),(1332,132504104689824),(1333,1288114707726852118),(1334,10552235715936553009183),(1335,16175136944),(1336,136903694680181),(1337,12765709898993713274909),(1338,1878064824006098994),(1340,29319808829428677921341469),(1341,1085494519024451751),(1342,931039717331005828323848421448),(1343,1139532215182966941),(1344,9335115460773275992221),(1345,132504104689848),(1347,309514329630174497402702397472),(1348,188186834501861113768557232134),(1349,1558357077675171922),(1350,129755929501835),(1351,63140865388219903148654454255433351234),(1352,846779546028163211),(1353,1085473625686147217),(1355,131953610326070),(1356,4612122915974116933661),(1357,1441249191900151840),(1358,132506721984657),(1359,15168258235),(1360,133606502359242),(1361,1067464172697141387),(1362,122105972343539085047398434),(1363,846853145309220565352855535686),(1365,1085473625417711761),(1366,1445708812874612768),(1367,29319845722916825407619104),(1368,139102986543292),(1369,846779545692643467),(1370,103366643654795),(1371,12617998490),(1372,12953542810),(1373,121509726724252),(1374,1139547058120122551),(1375,76473449966252761090031648),(1376,30225064158938620204695562),(1377,139104932995303),(1378,1121502422705299632),(1379,1044962122311057582),(1380,7708187234437712904646561622360096),(1381,93696068076206599713513494),(1383,9150404751430072582169),(1384,1121515617918664857),(1385,106115221397657),(1386,75264524642109967362801817),(1387,1121502421899804825),(1388,9298280542512233480376),(1389,1121523865061171353),(1390,11806479192865622130720),(1391,11806479192865622065184),(1392,16980345019),(1393,8929070911221921112234),(1394,1089974476467519658),(1395,1974504),(1396,842273746773524627),(1397,102816284008602),(1398,16980344989),(1399,133606166577322),(1401,616566985867709920896671506464),(1402,10551785325185745502233),(1403,1094478076094898330),(1404,6493974576207536177288),(1405,139104597450940),(1406,106115422945456),(1407,1067432835810427016),(1408,19109721485375914416294164928141738016),(1410,1703885830509216127492984450138118),(1411,37783211921949165929889821),(1412,9187564044322335940742),(1413,16175169681),(1414,123615100291544634567647238),(1415,1974417),(1416,11806479223652350337056),(1417,8296213655892576140887563882962958),(1418,103375185313602399407587400),(1419,10551929453568162258958),(1421,869298094524833937),(1422,1121502422705299616),(1423,297140974714950986839901093940),(1425,117269494144196338226946082),(1426,127006881923177),(1427,96768768688273),(1428,15975290227836303171606),(1429,1139547611231699156),(1430,1139543211440177346),(1431,16980517057),(1432,16980517040),(1433,122407096840658888262115334),(1434,1851594),(1435,122105197422654854925770786),(1436,139104597409979),(1438,12617969311018801094687),(1439,702630267789516861),(1440,12886081569),(1441,12987070831177165439005),(1442,16175087786),(1443,7158183480145401471146),(1444,131954280759343),(1445,873801694353686703),(1446,846779546095443998),(1447,139104865894587),(1448,1139547061408858300),(1449,8892204438074390962322),(1450,1135043461848514738),(1451,36574286124867380446691360),(1452,12550815898),(1453,8523143442064859005063),(1454,133606166544550),(1455,133606233923750),(1456,1080969473349656640),(1457,127008760971335),(1458,1139543759182545066),(1459,16980517039),(1460,16980394171),(1461,16980394159),(1462,102816082509966),(1463,837748703112208442),(1464,837755298839748666),(1465,1089950282312196193),(1466,1090003060883603553),(1467,9298248963432396005392),(1468,1139547611231781052),(1469,124258371461295),(1470,7158142941701373878410),(1471,58639691477384140665700490),(1472,1089954680358510679),(1473,100616522227742),(1474,16175087791),(1475,1121530463741853880),(1476,9298280542513844240568),(1477,15906234534),(1478,1139516821147680944),(1479,1121528814003601438),(1480,68725987057694),(1481,12987070831177165439006),(1482,16106512414),(1483,139104126099486),(1484,139101174431919),(1485,1089973376754573478),(1486,15503081502),(1487,7651246110),(1488,127555698098265),(1489,106394622530856391981580320),(1490,58639839069350577686372486),(1491,9150454358654328373400),(1492,1932097572630626336),(1493,792729752423243918),(1494,134156727894237),(1495,133606502359217),(1496,96217066496030),(1497,1540294300922478614),(1498,1540364119910842390),(1499,1134973634403524694),(1500,1135040155125456982),(1501,85772310077578),(1502,11812593830),(1503,128103306305670),(1504,846779546229465235),(1505,1139543211641413819),(1506,139104395952316),(1507,1139547061408899260),(1508,130304745889970),(1509,106115422945455),(1510,914334090999971996),(1511,103367400738063698075312153),(1512,1597627),(1513,123615100178952994481725446),(1514,133056746537130),(1515,56524071293057988377526302),(1516,114857140314817161924935740),(1517,126039704146252481790967868),(1518,1085463728873414798),(1519,102815746990234),(1520,788223404419457159),(1521,1094478076094898346),(1522,102816283967549),(1523,103367622207080622914215958),(1524,65288783485251954930679943),(1525,101167351849095),(1526,9298262511619103187123),(1527,103915594145931),(1528,102816284008587),(1529,824254950485901447),(1530,15168053418),(1531,1040432681274720431),(1532,68725718106141),(1533,9298280544163245916344),(1534,1135044011537268920),(1535,103366643802259),(1536,85765866643483),(1537,10552240204141474078734),(1538,132504104698040),(1539,139104395731128),(1540,1139547611231748280),(1542,100065758928919),(1543,136354877866031),(1544,85768014356507),(1545,6862891406993494630427),(1546,102264782405655),(1547,79167052046361),(1548,13087752347),(1549,11806780977473848311855),(1550,11437373169657520111647),(1552,133603280773303),(1553,11806208974138932191257),(1554,3914970574575776663767414210813974),(1555,710595718614070529746301829142),(1556,15435825199),(1557,9187564043224166629529),(1558,19647110815760756311769105),(1561,56826413437437686773571754),(1562,1099011913835569335),(1563,106115489857681),(1564,130307631538351),(1565,130302866497678),(1566,10551749296938616569873),(1567,86441553675605619815735313),(1568,222108865896524),(1569,122408351372412926619615298),(1570,123617277192009961460531234),(1571,123315045737123898500644930),(1573,68725987057750),(1574,1711436585662906445),(1575,1040432681274515591),(1576,837770698042949747),(1577,15089981642828732096546),(1578,6899789433930282745942),(1579,846779546229514387),(1581,65288783485255803557019783),(1583,96768768688267),(1584,788210208736329814),(1586,20771459311632247167015871874968403999),(1588,15435964502),(1591,1121530463808970936),(1593,124258371362955),(1595,16174915754),(1596,1974447),(1597,4237311748845011274920867883109663881847963714),(1600,96768768655375),(1606,20771215915279992755492794126762762269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9463e7824912ed 0x94411781c918d1 0x1f54012874f03de 0x38c41140bb8176) (w 0x13643e988f90f9a 0x2aa128c0250f02 0x1ac5be452d80f2 0x150e0e488f9053e)) (q (w 0x5a4239843f15e5 0x4a409786f7168a 0x1ac40d6808502e6 0x95c0ff82070412) (w 0xf340da80250592 0x17bc40b87170176 0x1f6c17c8237064a 0x90a0d6c7970f02))) (q (q (w 0x17c446881ad09ba 0x1f6c17c8237064a 0x1e5c05d81b50f02 0x137432e41ad8faa) (w 0x1e5c05d81b5035a 0x2ee3cb80bb09b6 0x2ec0d6c18d0e2d 0xb7205dc7cf0f2e)) (q (w 0x205c2ef882314a2 0x6d609f83250bde 0x2dfa104caa5064d 0x2d9c3ea406b80d6) (w 0xf3623989668487 0x2602121c2430175 0x7243e6886300fe 0x17bc40b84d90fa6)))) (q (q (q (w 0x1e041538237064e 0x2ef22b5c717004a 0x13643e985c78392 0x90c3cb856b004a) (w 0x2fac630456b8e9e 0x178417081e5120e 0x33c128813f0b4e 0x2fdc38b87cd04b6)) (q (w 0x1e0426c87d311f2 0x90c2b5874f004a 0xdfc53f42438e9e 0x9464708c090116) (w 0x13145d78207178d 0x2ec159828d1662 0x9842b1456b8486 0x175e11b8b3084c3))) (q (q (w 0x2ec12182d90ad5 0x15ae4bf8a808487 0x15320d6c1ad0f9d 0x178e16484a70856) (w 0x90e3cb81ad0485 0x19722f2c4c902a5 0x1d3a2f4c237047a 0x26d461f45fd85b2)) (q (w 0x1545444611888a 0x156407280e7073e 0x23444ec815905be 0x190442485a30afa) (w 0x15609782fd0c92 0xcc2073c4490485 0x144c383462d862a 0x21b43ba46518e06))))) (q (q (q (q (w 0xac43b946538f46 0x17dc4738323048a 0x239a32dc46b0c92 0xac437646618476) (w 0x17462e882648cdb 0x134402c81390106 0x281c58b82ab052e 0x1e643b18c1d01ee)) (q (w 0x212439787930e22 0x18fc45d86490bba 0x1a3622287e68557 0x154429f47519026) (w 0x48a436c67f0646 0x24ac32d4879805e 0x196e235864111a2 0x196c446c2f317fd))) (q (q (w 0xbcc5a6465b9186 0x196c1588b170646 0x17dc04c891700fe 0x196e23586491092) (w 0x196c3888b170ec5 0x1fc23586491092 0x205c12d89548cb7 0x22561588b170c0e)) (q (w 0x11143cc876b0e32 0x261a32dc07f0cb6 0x225439348af892e 0x1fc32d87a70ef2) (w 0x18fc346846a8cb7 0x1ddc3928b17102e 0x11144da468d9026 0x230c477cb17112b)))) (q (q (q (w 0x2645d887cb113a 0x1a3432d8147028a 0x156232dc07f05aa 0x202c27984bf111a) (w 0x26422283bd0cd2 0x169c46887e7122e 0x23344098725162e 0x24fc03f865b0826)) (q (w 0x2ada32dc1ab02f2 0x1114330888d85e6 0x2e4a478c76b0ec6 0x17d440b8887162e) (w 0x8ec4b249038bde 0x1c4447787989243 0x11aa477c9031242 0x23c4222812913f2))) (q (q (w 0x214477876b0e1a 0x2ab449048f18e1a 0x21438c8711088a 0x23c647888ef91de) (w 0x8ec15880851469 0x1e9c3bc8727124f 0x21434648f191e2 0x210a478c8f10e4a)) (q (w 0xedc49ac2a9055a 0x2144a0c0f71222 0x1d043d287250476 0x102c46687c50ffa) (w 0x1c447884130822 0x13fa32dc1790cb6 0xbcc11448f18792 0x1dac11b844511ce)))))) (q (q (q (q (q (w 0xafc0408944928f 0x17dc424832702e6 0x277c32483010796 0x5c222846b11ce) (w 0x51c0a288c30ed6 0x1d8c38689470252 0x8dc3b7872b0eca 0x16740608142928f)) (q (w 0x18140408a07167a 0x11141dd87ad0e32 0x11ac23b83e708a2 0x20ac44385410a7e) (w 0x17d448188171176 0xac419385ef0be6 0x70c24b88668b3b 0x15c43cf85bf0926))) (q (q (w 0x20c09c835d090e 0x2c5c50384050102 0x212445d882b0376 0x192431f86430556) (w 0x1e6407b844508d6 0x167439787930e22 0x8dc0a882d5128e 0x10c43f441c3842a)) (q (w 0x221c5038b3d08d6 0x17bc2fa88171176 0x1de439382b1064e 0x3d44a242ab8f4e) (w 0x5d415f813d0272 0x17dc424832702e6 0x11ac33086490602 0x1dac2cec085088a)))) (q (q (q (w 0x1cac3b287630e1a 0x70c03888ef0ede 0x6e20e1c2370556 0x281c15686619666) (w 0x17dc424832710cf 0x11ac47386490602 0x1a3404187e7088a 0x1e9440987770e4a)) (q (w 0x70c3e287fd0e82 0x4e44a841c3846e 0xedc30289cf0ae6 0x20404187e7088a) (w 0x1e9440987251282 0x23343e287fd0e82 0x70c20984110816 0x6ac0bc865b046e))) (q (q (w 0x196e0f58bde8387 0x2e2a346c1730252 0x1f8c44d84f3038e 0x18fc23583bd088a) (w 0x246448b868d102e 0x240e0dd82248d1b 0x38c17782a303ca 0x5cc0ba82f30252)) (q (w 0x17dc2e58849064a 0x9c26e8362928f 0x144c2a88aa710fe 0x125c30f86090a76) (w 0x1eb427a834f0b6e 0x11143f183bb0fbe 0x11ac1de8451089a 0x251c31586490d12))))) (q (q (q (q (w 0x113634680710476 0x2e7a304c91717ad 0x1c430fc4dd1602 0x1c4c38c84450c12) (w 0x24fc03849518e12 0x2544226807f010a 0x2c0413487a2889b 0x1c407184dd0542)) (q (w 0x1e4c397868d02ea 0x111423586491092 0x71c45049518f32 0x2143a489170466) (w 0x1c4448c895100fe 0x8ec4a3444d889a 0x19a2346c68d00e2 0x1d7448b8233038e))) (q (q (w 0x1924346807f010a 0x24643f3844508d6 0x113622687a50e4a 0x1ae00681c700d5) (w 0x7dc346c14717bd 0x1ac4a8c7cb0ebb 0x2c54242850092a7 0xf2426886470516)) (q (w 0x235c21686010b9a 0x125c3f485410882 0x20341dd839709ea 0x19d4344846b077a) (w 0x8ec4a3862b0c92 0x1c9c4a98071010a 0x1f243ff87a71026 0xa2e48c82d5089a)))) (q (q (q (w 0x1114226c24b0fc5 0x2aca242c46b077a 0x1344331495383ee 0x89c15180e301f6) (w 0x246417682ef04d2 0x9a40e3866292ab 0x38c1e482a10546 0x255409481710872)) (q (w 0x2f5c44d8919088a 0x81c428891912a6 0x18fc42488bb1122 0x21444a884850c92) (w 0x82c5ea44859232 0x3ec15181cd03fe 0x2c4455249518072 0x279c40b85ef064e))) (q (q (w 0x310c4a8889b009e 0x1eb439b87e7188e 0x111411b89190fbe 0x25960ff8bde92ab) (w 0x192423583bb12a9 0x1c411b8085128e 0x25fe5808b9c92ef 0x1c2438c84450c3d)) (q (w 0x1c44bb861f8e26 0x25924bbc28b090a 0x25443e58983828e 0x2546145891912ee) (w 0x1e8c0ba826910c1 0x13743248b011092 0x1cbc3cc844508d6 0x1e9c04287110f26))))))) (q (q (q (q (q (q (w 0x121403889510e22 0x1d74334428b8516 0x17ea035c06b090b 0xf2421a843900c2) (w 0xedc27984bf050a 0x1f9c22283bd1016 0x1ff43e2840b0822 0x18634c86370826)) (q (w 0x1c411d8085128e 0x1ae209872500d6 0x121648c88510909 0x203c4b283c91039) (w 0x260c334481d8072 0x24643f38955103a 0x21411b89470c6e 0x12163d2848500e2))) (q (q (w 0x1e94409872500d6 0x246414584130822 0x1ae0bc81ab0386 0x14fc191855108d5) (w 0x20ac2f7863f103b 0x20724a8c5a9102e 0x53444385ef0cfe 0x1474132481d8bb6)) (q (w 0xbcc2e786eb0b92 0x96c05f82ed000e 0xa4c09480590042 0x3dc58b8a07183a) (w 0xac44a8881d0d42 0x1ab40bc82d50d4e 0x104c35586c10d46 0x173e3ae867c800f)))) (q (q (q (w 0x1af4134847107a9 0x111426e86b91602 0x255635186ad0d66 0x21442e749778d4a) (w 0x5e40d589771232 0x104c00385cf9232 0x1ae03586c10d7e 0x17bc30182810371)) (q (w 0x205c1db824111a2 0x111458b89410b4e 0x70c00386be9283 0x70e0f5822e800f) (w 0xa644bbc30f05d9 0x1fc49f41c38386 0x25440e1812902e6 0x92c4044983854e))) (q (q (w 0x2274178446788ce 0x119c14c81c7044e 0x11ac1de8513088a 0x17d441588870a7e) (w 0xb5411b83270be6 0x5745a64227854e 0x5e411381c31306 0x111457387e28387)) (q (w 0x150423583bd092e 0x17cc2fa882b110e 0x70c038823b064e 0x70e0d582a702f2) (w 0x89e0f5830f1865 0x89c12583bd1019 0x20344b284f4844f 0x15041de8129092e))))) (q (q (q (q (w 0x17cc40b882b02e6 0x8ec04283270bde 0x70c393822700e2 0x6ac15381790826) (w 0x89e04c82348387 0xc3c0f588dd038e 0x2f7c101816a88cf 0x205c0b9812902d7)) (q (w 0x8ec04283270bde 0x1c94187846700e2 0xa9c0bc81c30f8e 0x3445041c38356) (w 0xc3c5ff895308ce 0x260e187816a92a7 0x4a40b988950f31 0x254c03880851306))) (q (q (w 0x1c443d387a50826 0x4440bc81ab0386 0x4460358007022a 0x255400684670d49) (w 0x260c0a381450cfa 0x1b0435f84130356 0x1ac08a80070222 0x554191400782f2)) (q (w 0x221c2f78a0708d6 0x1ae2ed814d0af6 0x44612481eb164d 0x13b411b84f51019) (w 0x17bc2a08327092e 0x5c42d488171056 0x55409887e882ab 0x1c1c39382b101ee)))) (q (q (q (w 0x276c3f341c38ef2 0x1a961cd884289db 0x1e62088c111000d 0x11ac324884913b6) (w 0x1bc43b1841308aa 0x254e38887a70f4a 0x8f432085070ee5 0xc0c54c846b046e)) (q (w 0x141e20986ed08aa 0x50e2b6859b0285 0x207460e822302e9 0x141c15880f712a2) (w 0xac445545078826 0x104c283870d0dce 0x16a0e1c4130386 0x212458b8a070256))) (q (q (w 0x11ac1548649166e 0x141e22a8a991156 0x2cdc30183990ab1 0xc944e6856d8552) (w 0x169c40b88d10bde 0x141c208840b09da 0x1ddc39284550606 0x1ff43a088130e0a)) (q (w 0x44403881c30f8a 0x1c0cf817912a6 0x1bfc26c87008223 0x2344838bdd0b37) (w 0x2db2333c66703ee 0x2d641348663011a 0xa84174823092a3 0x5c40b980e300fe)))))) (q (q (q (q (q (w 0x254430489878252 0x190442488d112be 0x2a6423582370c92 0x246433384550606) (w 0x924118460990a2 0x25460fb808d0ccf 0x246420986090f96 0x38c535460990a2)) (q (w 0x18244a8866893ab 0x2d62304c91910a2 0x257c381895184d2 0x11ac32088d1111a) (w 0x293c38149e7923a 0x38c15082690df2 0x11ac324884902e2 0x279c2098129123a))) (q (q (w 0x20224f3c4130dce 0x27e65ac8269148e 0x1fec3e08571166d 0x3c415082690e7e) (w 0x5c4043808901c6 0x27e4094861f02e6 0x190442488d112be 0x8dc11e82bb0c92)) (q (w 0xc0c54c88ab08d6 0x182403889e708aa 0xf0461a49e78826 0x83c10282ee93f3) (w 0xbbc1c7891e942f 0x11cc45f4a2183fa 0x3ec15181cd03e6 0x24644a88a210f96)))) (q (q (q (w 0x293c4084a2593ce 0x38c15082690fd2 0x11ac324884902e2 0x2894094891d146b) (w 0x279e20989e70e4e 0x303a505ca0b0029 0x289607d82a3039a 0x24645128a210cd1)) (q (w 0x67c4f3860900e2 0x28ac2d34a2582f2 0xa8407181710fce 0x5ca51dc12904d2) (w 0x21241928a3d843a 0xf2453986370bee 0x4a451d880f0fce 0x1c9422a8303144a))) (q (q (w 0x1c44f388130e0a 0x18260cf81790c12 0x78415ac47f0569 0x14fc27e853b060a) (w 0x9a43d1851312be 0x24a4397879d04b6 0x20ac32088d10c7e 0xc1622a846b0c86)) (q (w 0xc1415089d516b1 0x104c23586491092 0x1e943d386f108aa 0x5e408886090e22) (w 0x1942088c007033e 0xc8c29f82f31842 0x192432185f71056 0x24742354305854e))))) (q (q (q (q (w 0x22ac167830508ff 0x1e62167c413054e 0x1e8c61a83c114e6 0x20ac29f85110a26) (w 0x11ac31f86431122 0x1c44378895308aa 0xb3e20982a7059e 0x4a4182c25b16b1)) (q (w 0x223419146098526 0x11fc32485f70ca3 0x24fc3af49538f4e 0x77c03f81b900b6) (w 0x5cc2a082ff046e 0x21244158323064e 0x1f2432486430bee 0x3c423f87430ffe))) (q (q (w 0x1c9c4a9812902aa 0x104c16787a70e0e 0x2c2c4054155854e 0x23442ac84bf09c6) (w 0x273422a83030be2 0x5543d288130e0a 0x1c0cf8111054e 0xf0459e400782f2)) (q (w 0x17bc28888bb0a1a 0x1bac19185c90fe2 0x44638d82ed05e6 0x2c4406082411289) (w 0x17bc5038b3d064e 0x204041857b0c52 0xa4c30385db029a 0x1ce43f5811104b6)))) (q (q (q (w 0x44638d80f70f62 0x2140dd884b0e65 0x53458b8c1d00fe 0xbcc19185ef102e) (w 0x19843ee42cf85da 0x281c1938b110482 0x534041857b0bde 0x1fac14986070bb6)) (q (w 0x1c6c07b87b10e72 0x1c6c167811085ff 0x1fcc3fa82ff04b6 0x8dc04c82328223) (w 0x248419381bb00e2 0x205c2bb85ef183a 0x51450388a30b52 0x234c0888129028e))) (q (q (w 0x1e6c38d87f30eda 0x13fc1e487dc8223 0x10a17fc929059f 0x15c402980a306ea) (w 0x5cc0ba80f501e2 0x214447440438b02 0x10c042807100a7 0xbcc18f82ef0372)) (q (w 0x1624347895f0087 0x1ce43f5810505fe 0x144c133825b0f62 0xaec4bb82690fe2) (w 0xbfc33f40a3857e 0x8dc27987ee8b03 0x155419284bf09d6 0x10c34785ef0f36)))))))) (q (q (q (q (q (q (q (w 0x1fac08282ff0b12 0x99c12d87b10e72 0x25dc13487f10a26 0xafc15d86b50e36) (w 0x13f2021c7f30f36 0x10c2d3866f056a 0x14fc29d82bb057e 0x96c39c87eb0b02)) (q (w 0x25dc13487f10a26 0x260a021c7f30f36 0xe743db42b5822a 0x17bc588868f0aaa) (w 0x6e41cb840c873b 0x1ce43f582bf0146 0xbfc2f78b110f62 0x96c13487f10a26))) (q (q (w 0x14c17740a392ee 0xc8c49282f300e2 0x96c17f85ef0146 0x9a43f8851304ce) (w 0x19bc167405392ee 0xad402180530b4e 0x96c13487f10a26 0x1ad43f9817912ee)) (q (w 0x19d2021c79b0e36 0x214029c4ff128e 0x1d4c28983c90476 0xe4428825b0fe2) (w 0x5ca051c0fb0542 0x1d4c04289251032 0x1f7405182a708ce 0x4a40a381451146)))) (q (q (q (w 0x5e438d81110086 0x1fd43d987f30f36 0x257a021c0070d6a 0x1fc428983c90afe) (w 0x6aa051c25b04d2 0x182450340438086 0x27342f78817029a 0x1c6c3b688d301ee)) (q (w 0x4463fa879b0df6 0xe743f78a030a75 0x8dc22b84bf082e 0xc942ab8555057e) (w 0x19fc34789cd1622 0x1fc428982ff0bde 0x2d6415ac25b04d2 0xc0c3d887390fd6))) (q (q (w 0xb3e3fa879b0df6 0x257c17fca2b0fe1 0x169c468891d0fba 0x1fd415080e302e2) (w 0x1ce43f582b50252 0x1fd437d83030f62 0x146c0288b04856b 0x24cc0ac81570a3a)) (q (w 0x27342f8859f0606 0x1ec439c8105123a 0x3c437d87f50252 0x205c0b8817301ea) (w 0xad415389cd0bde 0x1c6c08882cf0252 0x1fd4021819f0df6 0x5e4003879b0fe6))))) (q (q (q (q (w 0x169c4688ac8800f 0x101a021c8170c7e 0x1c2028c339067a 0x1fc0dd82190466) (w 0x2fc2e84219846e 0x21435940bf8366 0x10360fc8070873b 0x1c222bc30f156d)) (q (w 0x119e11b823b1336 0x104420583b70c09 0x11ac1dd8c4689d7 0x16060f982ea8aff) (w 0x8dc10d822f00e1 0x313430245898376 0x1726208840b188e 0x19ec2bf840b0a3e))) (q (q (w 0x174635987df0aea 0x2c7c2a984791085 0x11ac1c884110816 0xaa42e8844513ba) (w 0xa4c27b81af03b2 0x160412d8273052e 0x234447a81450a6e 0x205c31f85770b4e)) (q (w 0x281c2d488b500a2 0xc9a0ecc0f70252 0x15fa120c2ad0482 0x1cdc12085750b92) (w 0x296a2e8c6b30fbe 0x102c23c860989c6 0x11ac2a983910822 0x19862e8844513ba)))) (q (q (q (w 0x5e40ec47338a22 0x296a0ecc15d033e 0x234421c85530786 0xedc1dd83bd11ea) (w 0x1ede22281710b4e 0x1dc44a9c4dd00e1 0xac0178495046a 0xba413985050062)) (q (w 0x1edc07181230b02 0x1dac01e854b0a22 0x1dbc3b286a71186 0x5140ad815d03b2) (w 0x5e422b8129028e 0x254a015c007033e 0x1c54251871f16a6 0x1c840338a048063))) (q (q (w 0x1c412584f483b3 0x76401883f30c3e 0x5740f982eb04e6 0x1c22b8179028a) (w 0x27d4503402b8056 0xffc235403181ee 0x221c0b889d58872 0x17bc2fa88171122)) (q (w 0x342228467064e 0xc435388c30ed6 0x230e094825b05d2 0xa041e48b1f0cc1) (w 0x17bc31f843900a2 0xedc47a88d1116a 0x281c2d385a9102e 0x1114205841101ee)))))) (q (q (q (q (q (w 0x57446185808cc3 0x260c0bc8147028a 0x221c4ea82929187 0x17bc2fa814d1122) (w 0xbac233825b064e 0x51438c844503e6 0x275618787150252 0x1a84386830f02d6)) (q (w 0xac15381151186 0xc1a015c19f02f2 0x297c1b141158bd6 0xaa408a832482d7) (w 0x96c174803108ce 0x343a187ff05aa 0x281c40b85ef0482 0x1f2c2c087790252))) (q (q (w 0x5e40a3814502ba 0x1c9c0cf86c102a2 0xa5c2c48324860f 0x16a440b85770bde) (w 0xac183845688cf 0xc1e26e87e08057 0x21441518071039a 0x162648c889b01f6)) (q (w 0xedc3fd8b1f0f6d 0xf0c1e483ff0822 0x277421c846b0676 0x10c47a863f0602) (w 0x111429b85a7102e 0x23e41258b888bd7 0x2140718071130e 0x9a4094817302e2)))) (q (q (q (w 0xb242f585889187 0xb2446182690252 0x102443c82a28b13 0x162433e85cf01f6) (w 0x1626164891902f2 0x18f432585110f6d 0x3ec2a5867d113a 0x162415080e30226)) (q (w 0xb54094814702b6 0xb2448c819f02f2 0x8ec48b807082b7 0x45c4c14589846e) (w 0x260a08bc2c90a96 0x45e08b8bed01be 0x1c0ad85cf92ee 0x2e0c151415b8056))) (q (q (w 0x24640a3864d01f6 0xac164815b0b9e 0x1374403415b800e 0xa8c03881cd0c97) (w 0x51c3e580fb10a2 0x21fa3dbc2c91232 0x1edc2e74879810a 0xae003802b02b6)) (q (w 0x152c09185271339 0x173e07b86ec82b7 0x10a267c4cf0975 0x3440a449178606) (w 0x152c28284bc930f 0xf44248a0693eb 0x27d4204846b0c92 0x1bc48e827302f2))))) (q (q (q (q (w 0x4a417480d1130e 0x1dca037c0070056 0x1a6450385f710de 0x149c25285570086) (w 0x277a437c50d0a22 0x1dac1e4889f0ba6 0x10c50386ed0eea 0xfb4281854a8ba7)) (q (w 0x5241ea801110de 0x21ba1f6c1290ba6 0x174c1f6801301a6 0xbcc1038129123a) (w 0x5e403781f305d6 0x2bba037c02b000e 0x13643af880703f2 0x16dc30b83bf09b6))) (q (q (w 0x1f2421d83850722 0x76c35243ed8ffe 0xc94191815904fe 0xfb213fc2f302ae) (w 0x140e3f4809d0252 0x102c28188ff1021 0x24743f4846b0822 0x205c31f85a711ea)) (q (w 0x140e0948779140e 0x20322e9c8fd0a99 0x266c2528071047a 0xbac1798325040e) (w 0x5e403785028c2f 0x29ca037c02b0356 0x205c448817107fe 0x1dac45589cd0bde)))) (q (q (q (w 0x13a42d945038dda 0x144374828503ae 0x10444ee8391183a 0x11ac37e86f90602) (w 0x18fc4e683270646 0x23442bb88b50bde 0x169c2d4881711ea 0x247428180f7140e)) (q (w 0x273447f86f88d4b 0x169c40b88f50bde 0x247428186a5140e 0x1d7e09485370d4b) (w 0x70440684f1100d 0x7ac1028071047a 0xc8c11b82f305d6 0x15dc2f78c1d064e))) (q (q (w 0xc42d4881704b6 0xa9c3af8779140e 0x4a4003817900de 0x21745ee406f8056) (w 0x1c7c26e8071012a 0x1d7e18181d90d22 0x2244204868f17b1 0x1c8c1e4843913be)) (q (w 0xc0c5fc87190ebe 0x1d7e373812905aa 0xa1c499485d8e4e 0x163403a800301b2) (w 0xe6c2ff834f0b06 0x17c42cf815702b2 0x22ac4e684110816 0x2fe4181885d054e))))))) (q (q (q (q (q (q (w 0x1c4c38e87270dce 0x4a40d5809d00de 0xac003810502f2 0x11e42ba85c880df) (w 0x14442d388d10aa6 0x18fc23584090a96 0xa5c0d78075902e 0x22d40288b5904b6)) (q (w 0x16a415682a90aee 0x3dc29b8a070d4a 0x23cc37f40d9923a 0x1fc4bd807109ba) (w 0xbcc1078043162e 0x15ba2c1c1f305de 0x144449982ad0552 0x22420485670a96))) (q (q (w 0x1fc5b680710a0e 0x1f7c39b87ad162e 0x4b409581310086 0x24742c1812d8606) (w 0x1a44380450781b2 0x160e26e84db0dfe 0x155c2e482ad1889 0x24a42ee868f0526)) (q (w 0x144418284ff0cea 0xf2431384090a96 0x1bf437487030df2 0x141c07b812d0de6) (w 0x1c206cc91d01b2 0x7e45f0412d96da 0x1bc0bc80d8860b 0x2ea2283c0070056)))) (q (q (q (w 0x155c44f869707fe 0x5c401e854b0a22 0xc0c021876b0262 0x141c2e4c6ed08aa) (w 0x141e015800702f2 0xa4c0a685ef0ca1 0x24aa328c25b01ee 0x138c1778773040e)) (q (w 0x17c4468855903e6 0x1bb422a8303139a 0x141c1538b590ca2 0x141e037802b02f2) (w 0x153428884091419 0x1a4439046518a92 0x1a5e26e84db0e3e 0x1a5c038809516d9))) (q (q (w 0x5e437383030356 0x141c037802b000e 0x217622a86e68d4b 0x141e01585070d4a) (w 0xf2420883ed1021 0x55c21c846b07be 0x205c2cf88f50c7e 0x1fa409889db0b4e)) (q (w 0x83c10384f087bf 0x27444683de87db 0x1c9c38381790356 0x26d458b43df923a) (w 0x141c1ef87788d4b 0x1702037c02b00de 0x1024319854b0ce2 0xf7e1e489df0872))))) (q (q (q (q (w 0x2f8c37c825b0e06 0x141e179830305d6 0x1bcc37485830b0d 0x7245ee8b888b83) (w 0x10245ed85f090df 0x170410e8a99064a 0x9a443780710b83 0x3d407882a10546)) (q (w 0x10c0b8817301c6 0x13c034806d0a0e 0x274094891d0292 0x1d7c283c2c91232) (w 0x1d7e16481790356 0x2464038891316d9 0x2234164858311ff 0x23fe16488fe9227))) (q (q (w 0xff400a804517d1 0x24642a58bed06a6 0x7343f0492b8592 0xa8c10e855d1136) (w 0x24ac204811311ce 0x1374164891902f2 0x10c0d588ff1442 0x1a5c0bc82c9123a)) (q (w 0x24745ac817911fe 0x6ac44689130356 0x1d7e3af8179123a 0x2340fb886f0469) (w 0x137426d88fc90df 0x277c03884090a9a 0x1fa40a483c910de 0x246413488110252)))) (q (q (q (w 0x1b43e5488d8592 0x246415082eb01f6 0x223648e888c91ff 0x11ac1eb841104fd) (w 0x17bc31f8617123a 0x169c40b80110b3e 0x3ec17381710f96 0x5e415088ff01c6)) (q (w 0x1ffc3e482c91232 0x1c9c09487070e86 0x5e40d5888d0ebe 0x4c41ef427f8ebe) (w 0x96c38387e905cf 0xb240bc8727123a 0x9fc4a8881116b2 0x1c015806f0ebe))) (q (q (w 0xa1425f89ca8057 0xe441dd83c90f42 0x10e423583bd070a 0x23d4468863f0876) (w 0x1e642d38817088a 0x1e7429b812902e2 0x3dc3558ab70f26 0x1c443d3830f0ec6)) (q (w 0x9fe222879880df 0x1be0bc819f00dd 0xe4420886090509 0x10ec23583c30792) (w 0x23d4468863f14e6 0x4c44ed85a7102e 0x1e6422a87930f3a 0x1e9c378853702f2)))))) (q (q (q (q (q (w 0x1c3b1806f0e22 0x28fc461406f8056 0x1e8c1e481170252 0x45e164817904d2) (w 0x3ec45081471305 0xb2448c82a1021e 0x1e9c2228116821f 0x6ac3888799021e)) (q (w 0xac355806f000e 0x1e8c1738798821f 0xb240bc825b04d2 0x67c37884550e22) (w 0x2f9402141178f4e 0x4a4450817100da 0xa845ac80e301f6 0xb2448c8179022e))) (q (q (w 0x67c37884550e22 0xac037810f0f4e 0x138c2d9402b800e 0x159c28f83870aa6) (w 0x10ec1e583c30792 0x2d72037c56f0872 0x1d4c26e87ed06ce 0x43c47887f0821f)) (q (w 0x6ec0378551044e 0x15dc62282970cf6 0x5c47a866f11a2 0x16a415682a908ce) (w 0xc445187dd0b4e 0x51c0a282e902e2 0x1ec439c87eb0252 0x5e12d871b01ee)))) (q (q (q (w 0x43c037c57709c9 0x1d4c0428b170b52 0xbcc55a410f81ee 0x1d743a9808510fe) (w 0x2645b641178b12 0x9b408b88a3021e 0x43e12d80f702f2 0x1fbc27f851118dd)) (q (w 0x137426d866f0fda 0x2c5c43d85a7054e 0x12b208bc0f7010a 0x54c3f6426d861e) (w 0x7e413643878fde 0xf2408b807104e6 0x5e43ee810f0fe2 0x96c3b6871b0d6a))) (q (q (w 0x1db429b8179002e 0x6ec1b38544802f 0x136c11287ed0fde 0x103411d808509ba) (w 0xbac2d581e50af2 0x5140ae81711146 0x43e0bc8129028e 0x10340aec23b10f1)) (q (w 0x43c17882ed05e6 0x3dc00b871b02f2 0x1e6c003871b0356 0xac35a876d0fea) (w 0x43e12d84e4802f 0x1fb43f783a718dd 0x137426d82a711a2 0x24544ed80310b4e))))) (q (q (q (q (w 0x1bec3fa891d0fba 0x29cc1e487f084db 0xf5e2d388f51456 0x245413689db04b6) (w 0x1bec3fa891d0fba 0x276c0fc846684db 0x1fd437d83030fba 0xc0c136807101ee)) (q (w 0xf7e0bc87f50df6 0x1f7448a83d713b5 0xf5e37d87f5123a 0xc0c0bc83df04b6) (w 0x67c38d87f50df6 0x1e6c003876d002e 0x31bc3f740178056 0x137426d85110fda))) (q (q (w 0x9a43f883c909fe 0x228a1efc67504b6 0x25dc150814701f6 0xf7c3ee440d9232) (w 0x119e11d8085128e 0x214445188e90d19 0x1c6c206846700e2 0x2464015879b02f2)) (q (w 0x6ac00b80070592 0x1572206c02b0d6a 0x17dc4248325043a 0x1f7418183df09cb) (w 0x214443788a289ff 0x1fd413484ff00e2 0x155a27fc2c91232 0x169c28888d1123a)))) (q (q (q (w 0x44c09481710a96 0x13fc1508b5901c6 0xc0c38d82c902f2 0x1fd43cd819f0df6) (w 0x5c003802b081a 0x56c1be8048800f 0xecc235840915b6 0xb2c0b888170c7e)) (q (w 0x3dc12a8772802f 0x1a40818273002e 0x5241978bcd0012 0x4a417480d105ca) (w 0x5e03884db0596 0xb2c17181ff065d 0x5e48e8017134e 0x5c446d806f0b51))) (q (q (w 0x4a406882e50292 0x2f2c00b402b84b6 0xb2c0bc81a1034a 0x1be12a8970802f) (w 0x2c043914103865e 0x1a84184810282b7 0x69416580170207 0xe7420986a4802f)) (q (w 0x26d44ed437d8fce 0x202c380840d8826 0x2c5c042869e89ff 0x954030454593b6) (w 0x205c31f846b1092 0x104c27f86bf1026 0x205c31f846b09b6 0x154648e837d0a8a))))))))) (q (q (q (q (q (q (q (q (w 0x1dac23588390ab9 0x162646686ed1362 0x154648e80710aa2 0x8a2304c41308d5) (w 0x3dc0158bcb0652 0x24fa015c1a102f2 0x157403f8617848e 0x1dac23586491092)) (q (w 0x154401588cd0dda 0x6940d08179123a 0x24f4391402b802e 0x2d32346c72103b2) (w 0x187c385475d849e 0x2174209868d0eba 0x1c2e39383090e4a 0x6840bc80170056))) (q (q (w 0xae16588e2802f 0x128c3b9475d802e 0x23ec407475f8ee2 0x1c1453983c10792) (w 0x137420988051026 0x205c47a863f08d6 0x16241be85450b4e 0xf421bec071123a)) (q (w 0xbcc4af85570a36 0x4ac5e982ed0c42 0x281c20180830252 0x212445d88d1162e) (w 0x11ac324863f0c82 0x1acc39b87ad0826 0x20e07b87e70df2 0xef41db83c918f5)))) (q (q (q (w 0x1ff438286bf14e6 0x11ac20984110816 0x234445a863f00a2 0x169c2d4881711ea) (w 0x281c0948aea8257 0x5e407b80830256 0x105c1ca85b28107 0x154c2ab827d03c2)) (q (w 0x277424f853f0a76 0x234441583c10786 0x190432189df1122 0x1dac23581310c7e) (w 0x1d9446686ed0eee 0x5e4041876f0e56 0x10343f44083923a 0x20c40987070ef2))) (q (q (w 0x5e41be8179123a 0x5e400b875d0e16 0x1f8a00bc1a50342 0x20e35983bd0a6a) (w 0x78638082e71011 0xb9e34f82e70d79 0xb141de853503c1 0x269a0f0c26904b6)) (q (w 0xb9a1becafd03fe 0x96c134808303c2 0xb140d281a102f2 0x20c16288e28107) (w 0x1c00b81a1123a 0x7c04089e28107 0x18dc424817302e2 0x181409883c914e6))))) (q (q (q (q (w 0x1d04382880f0fce 0x104c20587c50ffa 0x20623583b70776 0x7860428bcb00e1) (w 0x7840b9812906f9 0x9a404086491092 0xb9e0988a4e8103 0x1a7c35986bd0826)) (q (w 0x247404083d18d7e 0xb9c3f4408184d2 0xb9e4088707123a 0x9a404088130826) (w 0x4c409581708103 0x4ae20987050fce 0xf42206c6231415 0x5c4094840d03c2))) (q (q (w 0x11ac324884902ea 0x247415080e30256 0x4c44db412b8102 0x204c3f48413081b) (w 0x3ec48e812b0e0e 0x20c04082a101c6 0x24640d281a102f2 0x40c0038017058a)) (q (w 0x1c00b82c5034a 0xe142118afc8103 0x276c2d388f50876 0x1bec48e87dd122a) (w 0x4b2041c71b0eda 0x4a4098807f073a 0x20c15380310c0e 0x1db438d86fb04b6)))) (q (q (q (w 0xf0447d87ec8107 0xf5c1798c2511da 0x3092081c0f70fea 0x1f741eb83c905e6) (w 0x40c3f887f501ee 0x204041871b0eda 0x5e400381a1034a 0x40c19485808207)) (q (w 0x6940d081790106 0xf7a041c0070102 0x7843ee855d1092 0x169a081cbcb0ea6) (w 0x4ae2ae83c914ea 0x40c3f985130fba 0x1fd412d82c503c2 0x238c38d82690fe2))) (q (q (w 0x1bec35a8083058a 0x1c0d081a50102 0x1a9401e400782f2 0x57c55b40818812) (w 0x1c0d581610107 0x4b610c8b168207 0x1e620f0c3b71285 0x1e943d184130c4e)) (q (w 0xca620987e68433 0x67c23243d788d6 0xbb2081c0070206 0xa2a0b0c16102be) (w 0xf7e36088130826 0x1c08181a108c9 0xfd41bf842e800f 0x189a081c54b0a92)))))) (q (q (q (q (q (w 0x73c48743f5888a 0x136c3f14417801a 0x255c56786ca88cb 0x255c4c786ce893f) (w 0x188e22288368c43 0x1a9660680ed0d89 0x5d2385c1f31689 0x17dc4248327043a)) (q (w 0x27423a9c46b0c92 0x11943f0875d84ae 0xfdc5f6483789ba 0xfde2518c6f0a9a) (w 0x1e8a437c21d064d 0x9ca43cc79907ea 0xc4c0a2815f0116 0x19408c8afe90f7))) (q (q (w 0x5244708b79011e 0x34443d82730356 0x2adc032c00705ca 0x46620480070622) (w 0x14946048489129d 0x1c6422385650e46 0xd7401e8a090dce 0x4404789fd0766)) (q (w 0x10ac214811b0012 0x1940a481ab179a 0xba417280d110f6 0x19600381790252) (w 0xe9604583a516f1 0x2ada244c4db0e01 0x19400385658622 0x111c4da40658232)))) (q (q (q (w 0xf2408b411993b6 0x181c15382510fe2 0xc4c0cf86b5010a 0x1ecc12d800702f2) (w 0x16c09541178eda 0x14443f880b10372 0x96c2a588e104e6 0x1bec3d887390fd6)) (q (w 0x2ed418883a48163 0x22d405884090852 0x16a415382a9055a 0x1bec48a89db0062) (w 0x1f743b680f7022e 0x96c032871b0f36 0x196003807102f2 0x2c60b08a2705d5))) (q (q (w 0x45e25b83431435 0x1c03283110b01 0xef427987e280cb 0x2b840af855b12ca) (w 0x14a095c54b0d66 0x1aec40480850792 0x1c40bc823f09b6 0x152c288826904b6)) (q (w 0xd0c04d83b280a7 0x29fc00683410022 0xc4c26981330ac6 0x26c0298b608137) (w 0x14e164819f0256 0x136c26e8b8f0e41 0x10242a680530257 0x1ad2029c0710592))))) (q (q (q (q (w 0x14c1d2c79b08ce 0x1c03881790256 0xb24204854d033e 0x10fc576405380ca) (w 0x192425bc46b08cf 0x251c04286ba8ab7 0x156c5a4817909b6 0x26c0388179047e)) (q (w 0x5e41d2819f0592 0x14c0cf82c900e2 0x1532029c065000e 0x29fc558409b8256) (w 0x1c5404d842b15a2 0x194164807100a6 0xc4c05880070626 0x2f3425d4053800e))) (q (q (w 0x2cc2032c1f3099a 0xc44032487b84ae 0x14e0298007111b 0x15344c88505158d) (w 0x1f543e9890118de 0x24a427e87d69187 0x17bc23685050a22 0x46c4928ad506be)) (q (w 0x13743e988c3054e 0x96c0bc83bd0faa 0xfdc146411b80e2 0x46c16483bd0faa) (w 0x67c35882d900e2 0x3bc2e0411b80e2 0x15740b88089010e 0x4c43e784470086)))) (q (q (q (w 0x236227ec6f70606 0x21c077839b8736 0x5c44ee81590112 0x205c448859f0aba) (w 0xa9c19185ef0be2 0x1f3c223873509fa 0x13f637b83030262 0x13743ea83770fa5)) (q (w 0x1bdc18187cf09b6 0xb640bc87970fb6 0x1f3c3cb80710236 0x15e4481411b80a6) (w 0x5cc1b385ab0926 0x4a40a281e5002a 0xbcc17682eb11ca 0x1f5448087d30d22))) (q (q (w 0x8ec04283bd09ba 0x1eac0bc819f0d62 0xdde3e684450e2e 0xddc0d5809d09f9) (w 0x1f343cb87cf02f2 0x4a45ac43778e2e 0x2394179804302e2 0xa8434180e3110a)) (q (w 0xddc3b482c91232 0x1c40bc87db088a 0x14c3e787170f9a 0x14e02985fd0236) (w 0xe74035819f0df1 0xac407b86070526 0x1f9c3b587990826 0x181a08dc1790e32))))))) (q (q (q (q (q (q (w 0x201435c82b1010a 0x104c1588abe86ef 0x15aa27ec6bf0d76 0xac44ba880b098a) (w 0x13f411d80851222 0x3dc26d84dd06ee 0x13f6262852886ef 0x158a2e0c31306ed)) (q (w 0x136c3b984c50106 0x1c40bc85c10626 0xeec0b5408384b6 0x6fc0e083c3076e) (w 0x22d414b8403080a 0x3dc58b85a90aee 0x1aac3b18413010a 0x20c3ce87930f4a))) (q (q (w 0x20e12d807102f2 0x5ae29f897908d5 0x17cc2fa882b110e 0x104c1588921037f) (w 0x1c4438687250d42 0x5e40cf83130106 0x14c12d811b000e 0xac4382408380e2)) (q (w 0x15ec2f789db064e 0x88c14b85db029a 0x203a2e0c0f7043a 0x10ec1e483851542) (w 0x111c09888e98872 0x202c40288f5098a 0x2c5c15885a70e0a 0x136c26e85c10c0e)))) (q (q (q (w 0x2a8247dc25b11db 0x1dcc3b88653098a 0x137411183c9070a 0x177421c843b09b6) (w 0x11ac31f88910c92 0xafc15d81b88ca7 0x2124329855c91ff 0x111c098846b0c92)) (q (w 0x23ec46687770dda 0x104c08c465384b6 0x1e94378876311f7 0x8dc45746538ca6) (w 0x20ac19388530a82 0x11ac32486430bee 0x1b9c20982b1088e 0x194c388870d0e4a))) (q (q (w 0x1c40bc811b0106 0x20e12d800700a6 0x249208dc4c508c9 0x8ec2fb8947054e) (w 0x240e262880a915f 0x131435d491389b6 0x16dc19e8b149257 0x11dc32a86570c02)) (q (w 0x1584288853b14fa 0x10fc22184410776 0x18ac324868908d6 0x13744958085115e) (w 0x1e822dbc41309b6 0x2d3a300c4db098a 0xe3c25d465584d2 0x24f62238b008caf))))) (q (q (q (q (w 0x14c0418655000d 0xac41b3863a8107 0x202c33280f70826 0x18045cb88150ee6) (w 0xef4481465589b6 0x13142598654928f 0xbb417588e5028a 0x1c40b083130ac6)) (q (w 0x253e1588a288cab 0x1e6408d87e30826 0x255e26d87e70ed6 0x4c42d388f511d1) (w 0x240c40284ed088e 0x13b63bb87250e0a 0x1c043b9844709fd 0x136c5cb84c509ff))) (q (q (w 0x1dc44a7881491d3 0x24de0058936929f 0x11c455083d50756 0x1dd449e86ec92cb) (w 0x1c8249ec72b0eca 0x259449e497189fe 0x23a4514894f0562 0x25c426e84ed0826)) (q (w 0x862474c07109b6 0x1e7c07b844712ca 0x1c4437887630c02 0x1c426e895711d2) (w 0x212409683268433 0xd74592412d8bee 0x18ac34484050a82 0x6ec0e087e1025a)))) (q (q (q (w 0x104c158806b183a 0x1dac3cc86f901ee 0x24d2035c7190fce 0x862096c853076a) (w 0x1c02981790caa 0x7f425c41c18106 0xa7c341848b1136 0x21f451482a71232)) (q (w 0x137408d84650fc2 0x19561888bc8876b 0x226a32bc1fd0cad 0xed249ac9190d06) (w 0x5e43f387990826 0x20c003805300e2 0x16dc5cb43b58382 0x13145b089130b6f))) (q (q (w 0x67c0b083130ac6 0x103249ec07102f2 0x10fc5ab440d888e 0x253e2af85630a22) (w 0x25de26d887b0e41 0x7041da893d1119 0x20e00380530106 0x70660e821b064d)) (q (w 0x16a440b85770bde 0x1ad40cf86fb13b6 0x1db446980f7185a 0x1fba1dac79b02f2) (w 0x2d4449ec4db098a 0x2264058807104d2 0xed4446854f05aa 0x1c041871b0fba)))))) (q (q (q (q (q (w 0x782041c05300e2 0x11ac09e841d0842 0x3bc40b888702e6 0x30b42f785f501e6) (w 0x148a058c0851242 0x136c3ea81e184ae 0x67c37b8303139a 0x1da446480b10d62)) (q (w 0x1cd43e887a902f2 0x1f6c22287d90f2e 0x2ee423889e48a47 0x1f4c54788998a22) (w 0x1f6c3e887a909ba 0x11ac20e8421076e 0x22bc3248699077a 0x25e63ed8445010a))) (q (q (w 0x22642ab84e50d31 0xc0c26e87d309cb 0x25e4358819f0dee 0x5e43ed84450a46) (w 0x250a291c7d90f2e 0x5cc29f813d0842 0x158440b882b0a22 0x110c22080f301de)) (q (w 0xc4c2f785f3087e 0x21449080b1185a 0x1ea40bc86b10356 0x1e5c3e787350fa2) (w 0x21ec3ea40ef8e2e 0x232407780f389b6 0x1c5c29187d90ed2 0x14c04187cf0f9a)))) (q (q (q (w 0x9a40b040ef80e2 0x1f4c262832d0ac6 0xc4c26d84dd0faa 0x1f3438b85230356) (w 0x1c402980830f9e 0x1c5c29180f301de 0x14c04187cf0f9a 0x814571405380e2)) (q (w 0x3be2098a288107 0x19920b0c4090a99 0x1f8a291c2e50d06 0x1aca44cc80d088a) (w 0x26724c1c6c1088a 0x2e44393498787fa 0x1c04181880c931f 0x278e0348148936f))) (q (q (w 0x279638081310fc5 0x1114058c2b10161 0x114c227860493eb 0xdae134836a889f) (w 0x1adc3548c650d81 0x2141ce82210d5a 0x3dc0ae445389b6 0x1acc3f48a0385f2)) (q (w 0xf8a502c7830ed6 0x8fc40687f90f7a 0x128c5af4a0b8f16 0x2bbc4034a0d8f12) (w 0x10ec0f282f9070a 0x178447a82e105ba 0x283409f88630b4e 0x96c137800b039e))))) (q (q (q (q (w 0x1e220e7c07109ba 0x108c252426f8192 0x14342878527068e 0x10ec21c83850782) (w 0x4fc43185a711ea 0x1c426e81cf04de 0x11140648806839f 0x136c5028a0b039e)) (q (w 0x73e038845309ba 0x9be09f86610c21 0x1e3435e87751022 0x9bc4064a0d940a) (w 0x28143c586bb0ee6 0xa9c2a6426f89b6 0x1aa407b84a3185a 0x218a50dc7610f12))) (q (q (w 0x20450d813f147e 0x19bc1f24a2589ba 0x9742d38c2d144f 0x1d0c3bc886301ee) (w 0x260c22287ff0f22 0x28341e4826f144a 0x281429b8453039e 0x1e120e7c07109ba)) (q (w 0x1fd43b686b51406 0x1c40bc81cf04df 0x54c3f04a0380a6 0x283626e811b08ca) (w 0x169c35e85e112b9 0x1ae4411813f084e 0x21411080f70d52 0x13424aec4dd1362)))) (q (q (q (w 0x16a4204878d116a 0x3dc58b8a1b084e 0x286e3b0878b0f12 0x2cc251dc4271029) (w 0x28ec21d83850846 0x292421f896c9493 0xf92524c5251476 0x1cf43fc832704ba)) (q (w 0xf9611f88090ee6 0xb82527cac31005 0x3dc12e8297043e 0xf242338a24843f) (w 0x17bc52483e5149e 0x169c40b88f50cde 0x257450d813f10c6 0x1c426d84dd141a))) (q (q (w 0xf96121854f0a6e 0x137426d893d070d 0x1c40bc83e5070f 0x14c1218a030356) (w 0x263c17c869692bb 0x54c38f4a038e4e 0x136c26e8b970e42 0x1c3c501ca031437)) (q (w 0x1c40bc895d0e36 0x2bcc3f0495d80a6 0x13743c187e908ca 0xc0c3484a2580e2) (w 0x1bbc3c587891493 0x85c1924a518f22 0x205c2f085ef05be 0x8846324a5f8b4e)))))))) (q (q (q (q (w 0x5cc3b787650ef2 0x242409f8a5f140e 0x136c26e8a2514a2 0xc0c1364a7580e2) (w 0x29d43fa876d0df6 0x9b61218071123a 0x29d63c58ac30f11 0x242c10f84271219)) (q (w 0x16a452f85e10aee 0x4fc26e88570b4e 0x1dc4561877294ef 0x29d45068a7714fb) (w 0x9b403884db09ba 0x286c393426d8486 0x1c3c17b84470d2e 0x9b438d87190dce))) (q (q (w 0x1c40bc895d033e 0xbcc0ae495d80a6 0x20644e64a7781ee 0x1e4420988ee9503) (w 0x2a163b0878f0d52 0xbe436089211025 0x4fc40b85ef14be 0x2a2607b8a051046)) (q (w 0x1c9439384130c3d 0x1de44668610951f 0x2a3c5028a890d4e 0x1c6a502c243150a) (w 0x9be1218a0504de 0x1aa2502c2b11859 0x1d84387878f124e 0x1f9c50286b2924f)))) (q (q (q (w 0x259412d8376940b 0x13744898805101e 0xddc15881c086ef 0x4fc52f82f3043e) (w 0x16a42bb85a70bc2 0x281442b88170bde 0x28a439041c181ee 0x104c15884db172e)) (q (w 0x210a0e0c1c10e4a 0xafc22184410776 0xc94492846b05ea 0x30fc40b85ef0c7e) (w 0x1a9c3bb88cd0476 0x1cac3b2876b0e1a 0x1f720e0c1c10ede 0x249c0e0871b076a))) (q (q (w 0x1c40bc81ab04de 0x9be029824312ba 0xdde3c788fb0ddd 0x2424476825b0431) (w 0xddc09f885714be 0x309a10cc07100d6 0x1f7448a885705ee 0x86446987850df6)) (w 0x10cc07101ee 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1135009921240342615),(11,623980117370530091627346403415),(18,12483739734),(21,1121502422638149785),(24,26296202859679909463449626),(26,1035927981665935530),(27,1040455770549117063),(28,1094477526137757831),(30,14564114486),(33,710652844971044110869247524896),(40,188022327369750),(41,864793944470593689),(42,480499473145944359174848778923432426545168),(45,122406174417886809864421391),(48,1069655153837201581753145942033),(50,139100838912156),(51,16309346334),(53,5030513005692580464679752128913440),(55,869292041371369489),(56,1425454),(58,3200495887801377119961682754070242502409207840),(64,537320986753730234229943689230),(65,8929291588153753649331),(69,1139547611231649980),(77,1121515066819469342),(81,31074416525650194245387629942215991356),(88,11053721301619726183210795354219865268137601785873),(93,138551351525462),(95,282270278373146871828672757766),(98,65289816507427531120648328),(99,8117414157133615882380),(100,9187573055923462521006),(101,1121530463943147702),(106,116010960470195),(107,703177750965524787600633831443),(108,188591533959583534422745192472613929654299446359621663),(115,837757502158413910),(119,596758430023459518457370312736),(121,139097952403503),(127,12215058583),(128,4464548965583463874585),(129,1121530462466408600),(135,1396214301983170582),(136,5111781296415045738977725579452448),(138,307039355139028688265290203164),(139,129757540417736),(140,240187873930778806523334483997),(141,139104126451759),(142,14020088509751603503195),(149,136904834408478),(150,3568273056012065515869892692234939590429130784),(153,136905372827849),(161,1825580289944514897476308764278790),(165,12483526811),(166,3383607),(169,136905372827879),(170,41875712380232054804386006133698650144),(173,329410280804036230337676099666675369246750),(174,19647258389713345988182033),(176,136904768421977),(179,623985859804967667872587481233),(181,7627057597232179598503592690384928),(182,2709796464204963109035270068232832603465793550),(201,11806208973588706598929),(202,702614870398582801),(206,9664208929),(214,5771894817),(218,3732416480631746550397719739105311),(220,1819509228529057826),(222,117570471175457090184601610),(223,794833976715825522382461141024),(224,23112760194066621453078191355007123262351199297568),(225,5111617877447092339188143103533088),(226,10847144912192706764806),(231,2810232848157556648230138069983765884064497695),(233,8929260061856313491623),(234,1974465),(236,16309420062),(240,11843895142554710802492),(244,163830319898634),(250,4464634531228745654297),(260,8194885798074113179570465707147296),(268,337592013230448642784156808452284694659103),(271,6369444173130808762021906334605338),(275,96218677297287),(276,103366643802266),(287,8855301942176215605295),(288,11806208971389213605905),(289,12886425686),(296,76473745663655377353769117),(304,106394807241541537069989920),(305,36272091640008663909163026),(306,11289920815357093109778),(310,5050795416506117532223615166316575),(311,58035154740059886780022849),(312,100065759379479),(314,601696894284350887331099623488),(319,864759854442192960),(320,114859759342597481028821024),(322,517249969341432039186687935647780430217282),(325,23021416341734270991076299475017458599245469974545),(326,15435743279),(327,1121528813869506649),(341,41874576540516406582026757224691793952),(345,16106831919),(346,2810148456801271348098847036128369129912795167),(348,11806208973589042167833),(359,41874576552913639922248684234984841248),(364,139104931725359),(371,5111766430251917265286124487835679),(381,139104530342119),(383,8458205549159870315165983231672346),(386,842269348726972551),(387,15435776047),(404,1116946039942357079),(406,626472622208483092661764014127),(422,29319845736440270149992480),(423,14794739153262386675778),(431,1121530463808970968),(432,1139547611231781084),(433,1468229558448218118),(436,127008761110663),(437,9298276039463368351927),(445,27506309415048039130251290),(446,106115422945434),(448,29319808829438021958082586),(451,139104931807279),(452,181424519471114),(461,2767164743340240486406),(462,648567827518971919),(465,11677868118),(466,2776704145149294679840776355099346826906828831),(467,1711502556964552764),(483,61479310120983581738325012151831691298),(486,1139543762806816938),(487,12470512451469814947858),(488,41210976598737292929888115818592722960),(489,111612913737874),(490,133605830836370),(491,106394622148047674742071328),(495,23021416341734270991076299475017670288219837227040),(496,15839346863),(497,20771459311632247167015871874968453152),(498,2821383220756821959800906408947110661310382111),(502,136905372786877),(504,133605831123122),(505,8560117965864955469854),(506,309519770017737215563647942678),(507,623997044324473747073897259187),(518,29319808829410534100279318),(523,127006680727726),(527,8458366497383650357368226083987487),(529,1654961),(531,1139547611231740086),(534,511805285337479959051515661745160391819330),(539,127558852468871),(548,106113610784913),(550,97318524026970),(551,123314123386407213708361757),(553,623978000163542916935270522895),(555,12550643866),(556,2515266406971510306941989988876316),(561,1139544860371943580),(562,16106864687),(563,16979828829),(567,1621353595046060072),(569,16242229475),(570,124804368777350),(575,12987642820766038949920),(578,12454946939529381712291831480748781958428308557301039061262353),(580,131951864700956),(582,1094478076094660755),(584,8458542304514273450104985848602655),(588,299613227610234533880162320418),(589,27808651527870649867649038),(590,4464580488031405129753),(591,1116992773347090489),(592,13282160193960348811304),(594,1121528812595069104),(598,103366643761299),(599,1117024664487215270),(603,12987647324915422134304),(608,11437499272096421175318),(609,200118633341004),(613,1974461),(615,13758972074),(616,12618090910408166268950),(623,213862528630830),(626,1544928376997807444427038898215556879578555595698718629917),(629,123314123386405015691739153),(630,344406965083643878845763295075866975592480),(632,1121528814205984944),(638,139104395690077),(639,41210936098294595000270728518506381343),(641,247751485599902394381473410793774451515418),(643,188591533959582168973266237538345421138101641507242015),(650,13872496542212319518776),(651,16175169725),(652,337788664958500870),(655,13724918087124272185396),(656,13724936101522781667380),(657,4868246302735322068538244969087088),(660,139104060145757),(662,792721505884709006),(663,1117027414004564156),(664,138548934877277),(666,1121528811319943351),(673,8523269561548874842287),(674,5801155427461321985286155127750687),(680,343045835839131019836243078511018801102879),(685,15939126376708950392864),(686,10551947455322220896270),(690,16980074650),(691,14351864145614343323654),(692,1121528813870129327),(693,76473450484245341977149597),(694,284361177655804617240669902433188085618758873109618722),(695,1747451634491129890),(696,14942159955973048975366),(697,15089733908562725388294),(698,1842027226665910306),(699,3449143),(700,3481903),(701,3514655),(702,3547451),(703,8276094665860160089353457924046865),(704,12617998514),(705,5050706266383849330842322646335516),(706,12765583798204147130397),(707,163421989087055435124835434502),(708,41209759698730543755411676444498329631),(711,3318037),(712,3350805),(714,3449113),(715,3514649),(716,3547417),(717,131956831649820),(718,766338322517847296614438874161603742754959523008118775825),(719,3416349),(720,3514653),(721,3547421),(722,16309346506),(726,34760233285634986286137366),(727,102816283967515),(728,277330306866276256178634031138),(729,33853944789819433242918946),(730,1805998429646946338),(731,23112637534524342613922756106083364027620970061856),(732,8486322025257252274310),(733,25942769225122153478127861994331950864809295323162),(734,14352026281799475060742),(736,337586029777403456761400835348676026294287),(737,12765561280205473407007),(738,2711851),(739,127005875372207),(740,338951813388942585613969875524962543206431),(741,3547439),(742,3186995),(743,6715317452202982998039),(744,284381915163437006809695999161175380155317029102321696),(745,76171514087149028267393126),(746,2629943),(747,16980516913),(748,132504104698016),(750,3547447),(751,3383611),(752,3416379),(753,1121523314298642585),(754,16712081639),(756,9186937963152710967343),(757,26218462391824194116772591911749268162369934278673),(758,80273610948643),(763,3547457),(764,3187043),(765,3689727158897085054986),(766,139104932446294),(767,14647165200672710262850),(768,1139541010738053167),(769,14942313105852063088706),(770,15052993570294320398402),(771,26296202859679909463449614),(772,12987052816778924843040),(774,139104395952285),(775,136904701657289),(776,2535541388330389455694742132350993),(777,5050894460773731803735194545209366),(778,1121502422637977753),(779,106115422871694),(781,3318097),(782,3187027),(783,37782510927672060481372190),(784,1116998270905163831),(785,309521583664748077786442694688),(787,284755528881373903497283764246),(788,3514711),(790,106115221422237),(791,2842945),(792,2842911),(794,3514715),(797,571996609764109550677930729494),(798,80273610948675),(802,1139516820946133145),(803,12618090910408166268998),(805,138553901154351),(806,80273610948638),(807,1035908187906162790),(808,616564264050621847800773845009),(809,2821381859627273138975555333018452540388540447),(810,139104127246514),(811,15839223947),(813,102816082534554),(814,1121493071755526230),(816,13154908695904689285198517600047065258824632057873),(817,1089951383434608754),(818,1080944184179867760),(819,96218677125262),(820,1116972981198831736),(821,2482463),(822,6715317470896962609180),(823,3416435),(824,3449203),(830,657604719695413264),(833,101167352135815),(834,3579060201952221806617),(837,34760011924705551143452694),(838,8855000171860634304542),(840,616566985867709920896671514656),(841,11585118278274758623261),(842,106114683740217),(843,616531921890476010588313223198),(845,11437373169657520209951),(850,819738700904062999),(855,86441553801713006451875865),(885,309521584070535900715876286496),(890,11806208973589243494429),(901,16175087803),(916,284753715345052483775252078606),(921,2329656651395778749365406550006301441376052151490982445082),(931,27808651550416138681237526),(936,1135043453593067613),(937,1967621539120206901572308702584854),(938,10551929440923711381518),(939,16926990841650492131713038),(940,1121528813870399686),(942,136905372786833),(943,9187527987483609186358),(987,623997042332009197836531081340),(993,1896081970556502072),(997,1134987379708313724),(1034,16108011694),(1035,3383583),(1036,2629919),(1037,1445673074652561430),(1038,770036487831918451533405421600),(1039,1292568831210160160),(1040,1117024659184681049),(1041,10551947470165694996502),(1042,86447346525242053827764246),(1043,1292568830941724704),(1044,102816283074587),(1045,3449209),(1046,36573843362462369216593952),(1047,1445722008624889912),(1048,36574286156377732283760672),(1049,133606233923782),(1050,16175169711),(1051,136898929180719),(1052,2892063),(1053,3088695),(1054,1080990364070625377),(1055,131951059804190),(1056,102816082608267),(1057,247613398103517356856889901090),(1058,8965991418767879520390),(1059,100615380738099),(1060,3547423),(1061,102816082608270),(1062,1116971880479072353),(1063,1094477526070378553),(1064,828762948495417479),(1065,11806425149669892284448),(1066,1080949679992873053),(1067,86441553801713007995387935),(1068,708131022280062442320593084447),(1069,8855139778499468304443),(1070,702630267856855070),(1071,828762948696744083),(1072,101167352135703),(1073,10551947470165694996494),(1074,86441775180659589822799886),(1075,26125456928427054446523688106843030380073000886278),(1076,8965991420966902775942),(1077,873796744135131270),(1078,8357145076113027251948350610014240),(1079,11806208971939372072975),(1080,76171514204269011489194167),(1081,10551974489564368805902),(1082,16980541611),(1083,37781330205425513064038426),(1084,4908818530841300756292857697140758),(1085,16980517009),(1086,16980517096),(1087,19647258394216945615552526),(1088,37783211944482009621430304),(1089,1139513522008596634),(1090,80273610948694),(1091,3514721),(1092,2892097),(1093,309517654212945806846964482062),(1094,16980074652),(1095,873801142584434822),(1096,3383643),(1097,8966135548799832473746),(1098,10588994101595125514272),(1099,2580767),(1100,1135039055009685597),(1101,80273610948698),(1102,707150362641645626),(1103,37783211917454912755327005),(1104,864771402066083904),(1105,80273610948704),(1106,837749804301860922),(1107,106115557163168),(1108,12953518240),(1109,37782510927659966457446429),(1110,1445686270402805782),(1111,8782746403266620561577615816794126),(1112,2810167),(1113,1292563883072208918),(1114,3449175),(1115,2810143),(1116,26599578080260235488083990),(1117,3383639),(1118,3088727),(1119,124257364689050),(1120,1292563332980850710),(1121,5111783769877088189567377729175638),(1122,106115489980576),(1123,139101174358176),(1124,1116998272918667321),(1125,1040432131183337622),(1126,136351656386614),(1127,2892119),(1128,3416445),(1129,1116998272918749241),(1130,1135039060446158972),(1131,14315123807345938333762),(1132,2804242887868810346502),(1133,846779546028261515),(1134,58639839069356077190865030),(1135,1121530462130856089),(1136,1139547611231617208),(1137,106115422945458),(1138,103366643826827),(1139,29319845722916825407553568),(1140,344406965083698364529613707562645895782432),(1141,129755929600175),(1143,31904007499649246613700844516400168977),(1144,13651113095329869389874),(1145,133606502359210),(1146,3416411),(1147,2842967),(1148,1040432681274695830),(1149,299610809315886946104511815709),(1150,9298280537558256320614),(1151,14905514202092173467682),(1152,1121524407836917846),(1153,1139547061072363632),(1154,16108011715),(1155,1040432130981970062),(1156,1134992872366907451),(1157,8486340029205837258813),(1158,8929061886975671803965),(1159,15503745190),(1160,19647110820264355939139598),(1161,1139547061072363567),(1162,85768349671451),(1163,5821668106002793356240876059492381),(1164,842274297670213779),(1165,10201538649),(1166,16912711773),(1167,1654973),(1168,96718529974000387191210001),(1169,13873037007704923242552),(1170,11806208971939372072977),(1172,3383667),(1173,1139541007517220880),(1174,79172421296218),(1175,131951059804250),(1176,1715907196183052320),(1177,37783211921949166198521888),(1178,56524071293059637644968026),(1179,8523413684433464967315),(1180,103366643761203),(1181,136349643120727),(1182,139104126500911),(1183,102816149790862),(1184,766322608178144250065939670140614936123505058641409613838),(1185,2028448957264014187361744988487686),(1186,247607957051741242705001398278),(1187,9335169524304802750481),(1188,13872496542762679066649),(1189,1135043453391888414),(1190,102816283836477),(1191,626468993438280442822187745312),(1192,133603213631642),(1193,1425511),(1194,254561619508853917268165880032996651958288),(1195,5132063706018512559118682920706080),(1196,1121530462130938039),(1197,6863008486290155315225),(1198,75262716640485771092107329),(1199,14020088512500852293692),(1200,3121467),(1201,15167873163),(1203,139104396001450),(1204,134705007132828),(1205,139102985822269),(1206,139104597450972),(1207,1080947483117101080),(1208,5030631847936351928743985414856736),(1209,131951059804246),(1210,1116999922856960055),(1211,139097952083998),(1212,2810148456633860193134037408248683272341807121),(1213,12685009038),(1214,11585073225236054728730),(1215,314437856659514937945287616939677567942686),(1216,11745411214),(1217,1134986277444886544),(1218,1693481561116835896),(1219,134702188167317),(1220,1080959577744744497),(1221,869298093920878737),(1222,1396207697464320022),(1223,138544975421470),(1224,138554908754137),(1225,121510599155912),(1226,9298280542513307254996),(1227,13872496542762007986201),(1228,113643639274792352479641625),(1229,7158129430352400441490),(1230,116560246309013),(1231,8486326530506415587462),(1232,684627416971264024),(1233,9150454358654328242328),(1234,1094477526070542490),(1235,106115422830746),(1236,111829918476942290041921591),(1237,1950091627960090650),(1238,133605831188693),(1239,1400655221998616608),(1240,6715398548333900587023),(1241,1292581477406097430),(1242,1292586425544015904),(1243,9298239962829606625341),(1244,10551929440923711389721),(1245,11585118260681431556122),(1246,1094498968359362743),(1247,27808651491856696322809878),(1248,309504657042854804172140847118),(1249,693282995252667918627511648273),(1250,2332704912893443004169322554933270),(1251,134156727935186),(1252,1292566082363932698),(1253,16175169738),(1254,11806479192865420607517),(1255,2028466291749516060052333485178886),(1256,136905372786864),(1257,869298094524833945),(1258,2085333399145367572808510310329697065660301329),(1259,931027632500050764523907579929),(1260,10551803340134145040406),(1261,86441553801710807428620317),(1262,12765709902292852490266),(1263,29319845736440270149648410),(1264,35063091961364546388115530),(1265,85772310036623),(1266,1080949679992332315),(1267,23021416334928125171809851287303687135701028577312),(1268,15167996043),(1269,16309346443),(1270,111613450535046),(1271,1950088878576943126),(1272,1544765462205054998),(1273,102815746965565),(1274,11419330872861255654853329821421858999441291468817),(1275,16926990841650492131721238),(1276,1099011912292032595),(1277,1585386372356341792),(1278,8486412110995305644166),(1279,1035929081647349934),(1280,869297544366366874),(1281,75259211232127380304953374),(1282,5030394135640157720440648115675158),(1283,10551929453568162258970),(1284,26599578080272879938953242),(1285,2810220597992347474629344635693085704824676384),(1286,139104931758127),(1287,2515308503280075497729613917339700),(1288,10588976081698453446681),(1289,12765561280206010277917),(1290,16174669966),(1291,15906332826),(1292,75264598474125007253782681),(1293,139104931405854),(1294,16175087821),(1295,16644243545),(1296,12550619275),(1297,134156727894228),(1298,623997042295075141553974943776),(1299,567611593492233932731472984295622092144674),(1300,72846488039968136470396960),(1301,1032515441575152628765896966170),(1302,20106601840634950078114440799060049926),(1303,10551947485558790660121),(1304,2312442302471295245170064052396050),(1305,1139540462862344379),(1306,2810148456801271268853154027532434338948046874),(1307,7545972555182002948031948809470034),(1308,7707625169460437396075983185444930),(1309,9335174031211018764462),(1310,10551758312384275669018),(1311,1292583676697788442),(1312,104576400452743212436971546),(1313,940939013525403965817992208413),(1314,1292568831210225696),(1315,1974448),(1316,616566985867709920896671285277),(1317,1139544860908806301),(1318,12618009843415447429145),(1319,9335174030661329502310),(1320,41875732647777006116062008319517605920),(1321,57128644878783260614418486),(1322,13318999627365622546498),(1323,12617969311018800898073),(1324,849303339624973870246088081440),(1325,33853944789823832900304962),(1326,13651113095330674655303),(1327,86742825904327641916506138),(1328,7626953570371634206016490371997718),(1329,86749319432977109074837529),(1330,4021727996733640753158),(1331,106115221561504),(1332,132504104689824),(1333,1288114707726852118),(1334,10552235715936553009183),(1335,16175136944),(1336,136903694680181),(1337,12765709898993713274909),(1338,9335173999866346782778),(1339,467967631384774815498836893713),(1340,29319808829428677921341469),(1341,1085494519024451751),(1342,9335173997667323527222),(1343,1139532215182966941),(1344,10588994084000590200861),(1345,132504104689848),(1347,309514329630174497402702397472),(1349,1558357077675171922),(1350,129755929501835),(1351,76171476657679193709215774),(1352,846779546028163211),(1353,1085473625686147217),(1355,131953610326070),(1356,4612122915974116933661),(1357,1441249191900151840),(1358,132506721984657),(1359,15168258235),(1360,133606502359242),(1361,1067464172697141387),(1365,1085473625417711761),(1367,29319845722916825407619104),(1368,139102986543292),(1370,103366643654795),(1371,12617998490),(1372,12953542810),(1373,121509726724252),(1374,1139547058120122551),(1375,76473449966252761090031648),(1376,30225064158938620204695562),(1377,139104932995303),(1378,1121502422705299632),(1379,1044962122311057582),(1381,93696068076206599713513494),(1384,1121515617918664857),(1385,106115221397657),(1386,75264524642109967362801817),(1387,1121502421899804825),(1388,9298280542512233480376),(1389,1121523865061171353),(1390,11806479192865622130720),(1391,11806479192865622065184),(1392,16980345019),(1394,1089974476467519658),(1395,1974504),(1396,842273746773524627),(1397,102816284008602),(1398,16980344989),(1399,133606166577322),(1401,616566985867709920896671506464),(1402,10551785325185745502233),(1403,1094478076094898330),(1404,6493974576207536177288),(1405,139104597450940),(1406,106115422945456),(1408,19109721485375914416294164928141738016),(1411,37783211921949165929889821),(1412,9187564044322335940742),(1413,16175169681),(1414,123615100291544634567647238),(1415,1974417),(1416,11806479223652350337056),(1417,8296213655892576140887563882962958),(1419,10551929453568162258958),(1421,869298094524833937),(1422,1121502422705299616),(1425,117269494144196338226946082),(1428,15975290227836303171606),(1429,1139547611231699156),(1430,1139543211440177346),(1431,16980517057),(1432,16980517040),(1433,122407096840658888262115334),(1434,1851594),(1435,122105197422654854925770786),(1436,139104597409979),(1438,12617969311018801094687),(1439,702630267789516861),(1440,12886081569),(1441,12987070831177165439005),(1442,16175087786),(1443,7158183480145401471146),(1444,131954280759343),(1445,873801694353686703),(1447,139104865894587),(1448,1139547061408858300),(1450,1135043461848514738),(1451,36574286124867380446691360),(1452,12550815898),(1453,8523143442064859005063),(1454,133606166544550),(1457,127008760971335),(1458,1139543759182545066),(1459,16980517039),(1460,16980394171),(1461,16980394159),(1462,102816082509966),(1463,837748703112208442),(1464,837755298839748666),(1465,1089950282312196193),(1466,1090003060883603553),(1467,9298248963432396005392),(1468,1139547611231781052),(1469,124258371461295),(1472,1089954680358510679),(1474,16175087791),(1475,1121530463741853880),(1476,9298280542513844240568),(1478,1139516821147680944),(1482,16106512414),(1483,139104126099486),(1484,139101174431919),(1485,1089973376754573478),(1486,15503081502),(1488,127555698098265),(1489,106394622530856391981580320),(1490,58639839069350577686372486),(1491,9150454358654328373400),(1493,792729752423243918),(1494,134156727894237),(1495,133606502359217),(1497,1540294300922478614),(1498,1540364119910842390),(1499,1134973634403524694),(1500,1135040155125456982),(1501,85772310077578),(1502,11812593830),(1503,128103306305670),(1504,846779546229465235),(1505,1139543211641413819),(1506,139104395952316),(1507,1139547061408899260),(1509,106115422945455),(1511,103367400738063698075312153),(1512,1597627),(1514,133056746537130),(1519,102815746990234),(1521,1094478076094898346),(1523,103367622207080622914215958),(1525,101167351849095),(1526,9298262511619103187123),(1527,103915594145931),(1528,102816284008587),(1529,824254950485901447),(1530,15168053418),(1531,1040432681274720431),(1533,9298280544163245916344),(1534,1135044011537268920),(1535,103366643802259),(1536,85765866643483),(1537,10552240204141474078734),(1538,132504104698040),(1539,139104395731128),(1540,1139547611231748280),(1542,100065758928919),(1543,136354877866031),(1544,85768014356507),(1545,6862891406993494630427),(1546,102264782405655),(1547,79167052046361),(1548,13087752347),(1549,11806780977473848311855),(1550,11437373169657520111647),(1552,133603280773303),(1553,11806208974138932191257),(1555,710595718614070529746301829142),(1556,15435825199),(1557,9187564043224166629529),(1558,19647110815760756311769105),(1561,56826413437437686773571754),(1562,1099011913835569335),(1563,106115489857681),(1564,130307631538351),(1565,130302866497678),(1566,10551749296938616569873),(1567,86441553675605619815735313),(1568,222108865896524),(1570,123617277192009961460531234),(1573,68725987057750),(1575,1040432681274515591),(1576,837770698042949747),(1577,15089981642828732096546),(1578,6899789433930282745942),(1579,846779546229514387),(1581,65288783485255803557019783),(1583,96768768688267),(1586,20771459311632247167015871874968403999),(1588,15435964502),(1591,1121530463808970936),(1593,124258371362955),(1595,16174915754),(1596,1974447),(1600,96768768655375),(1606,20771215915279992755492794126762762269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbdc1bbca5f1479 0x1bb43b5813f14f2 0x8643b68761119a 0x2aba10cc24300e2) (w 0x111c1dac4130562 0x1c34387871905ee 0x86437387250e36 0x9bc0cf82198486)) (q (w 0x9be029817912ba 0x1e843cf80c90f45 0x15dc26d84dd043e 0x215c2d385a90bc2) (w 0x1d8c3cc8711027e 0x2ebc3d148ed82f2 0x87c3d0879f1662 0x15dc26d84dd0c02))) (q (q (w 0x1e9c2d385a90bc2 0x23bc388813f10ae 0x104c3bd80710f32 0x1c40bc88ed0f4a) (w 0x90c355877b0ec6 0x23b6029826f0f36 0x1e843cf8a190f45 0x136c26e821f0812)) (q (w 0x15dc2d385e10232 0x1e640978a070b52 0x1e62477c7110ec6 0x23bc3d284130232) (w 0x67c38887630de2 0x9bc3cd877b11da 0x14c121807102f2 0x8940f28b4484df)))) (q (q (q (w 0x19240dd85050b96 0x11ac15182a10a66 0x153420481130852 0x1e2c3c484a318de) (w 0xb240bc84db09ba 0x2143c18791088a 0x137453a48ed8e1e 0x8ec47688ef89b6)) (q (w 0x14c13780710d52 0x136c26e8a5091db 0x1e0c5b888ef124f 0x1c4476819f02f2) (w 0x128c3f048ed80a6 0x218a4aec4dd08ca 0xbe44ae813f14be 0x259626e84db11fa))) (q (q (w 0x20cc50e834115a1 0x137423287e10683 0xd061a08806947b 0x11ac1a089c11305) (w 0x218c50588170c7e 0x96c2828a3d027e 0x44c21482a10a66 0x25942a685490812)) (q (w 0x136c164817908a6 0x54a1a0c07109ba 0x152635d86b91256 0x23c440484a31005) (w 0x19bc2bc822505ae 0x6d40dd85a70b56 0x25742888b9b10c6 0xb242a6854b11c2))))) (q (q (q (q (w 0x156a16bc4dd09b6 0x259623288631092 0x270608d895d09dd 0x18fc505c4fd08d5) (w 0x218c0da881705e6 0xb5c20489651382 0xd042a4823b010a 0x1c40bc84db09ba)) (q (w 0xd1c51142d78592 0x238429282510852 0x90c16b81aa8683 0xb5e476826f00a6) (w 0xdda4b2ca5f02e5 0x242451281b5027e 0x1c024e0c071123a 0x288e17b890b1586))) (q (q (w 0x4fc51183770369 0x136c26e89c1141a 0x21844ec437780e2 0xdda511c04304b6) (w 0x14c0bc82d7033e 0xb5e476826f0592 0x23b416b81791405 0x274461442d780e2)) (q (w 0x6d411b823d0fde 0xb240bc87f505f2 0x9bc03883870fba 0x1c6c02982d70f0a) (w 0x8ec2ce42d785ae 0x87454c459d8826 0x1aa40cf86ef0aba 0x11ac32488490b3a)))) (q (q (q (w 0x1df43968179088a 0x2dc2476c4130f0e 0x1e34580843f15da 0x23b43c88a2585f6) (w 0x136c26e878b0f12 0x1df4396807102f2 0x90c3c784130f06 0x210a476c2d700a6)) (q (w 0x249423582bf0882 0x17bc31f83bb076e 0x104c51ec863102e 0x1d0c40987e90d82) (w 0xbe417a87c90ffe 0x1b0463286b294a3 0x8ec10b86ad0d6e 0x104c2bf421789b6))) (q (q (w 0x1cdc3d687e9161a 0x5cc3f386b30fbe 0x17d440b888710ca 0x21fc19280f50bde) (w 0x85e229821714a2 0x1ff43f383e31025 0x14c447384130f8a 0x300452f43e39212)) (q (w 0x24241f1821d1806 0x5e426d8217033e 0x114e18d8b5087c7 0x46c3f0890985f6) (w 0x28f2528c4dd08ca 0x1fe43de8413010a 0xbd440586bb0e7a 0x24ac48486b8947b)))))) (q (q (q (q (q (w 0x244c4848804950b 0x104c505490989ba 0x30fc40b863f1212 0x6d41798a3d150a) (w 0x6d603884dd09b6 0x1afc49580ef0d75 0xc9c2f78817187e 0x1c426d81b5054e)) (q (w 0x262449584f281df 0x294407782370476 0xf8c13781790356 0x136c12182d711da) (w 0x2c2a0dac05300e2 0x29e2484c4650236 0x202c3808a3d8826 0x2a1621f8b0094f3))) (q (q (w 0x104c262890d0ac6 0x1bcc374870505f6 0x242e17982f71216 0x24362ef822105bd) (w 0xc9452f85ef10ca 0x4fc53c8a899216 0x1c426e84db1212 0x119408d84f294f3)) (q (w 0x242c3804a95846e 0x4fc52f82f71217 0x29e410e8c03152a 0x136c26e81b5033e) (w 0xb5c47683e302f2 0x6d602980710486 0x218c10e822110ed 0xf8e17c813f14be)))) (q (q (q (w 0x24f458584530355 0x1fbc26e87ed05f6 0xf8c3fa807109b6 0x5e40da87850fba) (w 0x6d616b805300e2 0x11ee23d84770a75 0x2c0422384530dcd 0x2e5c38f80670e46)) (q (w 0x1c4c384871909ba 0x2a3c229c7250826 0x14c121807102f2 0x1aca16bc1b505ae) (w 0x14ee35f869f147a 0x6d60da82d70e35 0x1a0c0898b090a99 0x44e16482a1053e))) (q (q (w 0xb8456881e518ed 0x44c251825b0a9a 0x136c26e87a10f3e 0x178409f82c90f2a) (w 0x5e43cc8c3f0b4e 0x32343d342d78d56 0x44c251825b10fa 0x136c26e87a10f3e)) (q (w 0x5e416b819f0de2 0x1c43c9872f0f3a 0x6d43bd879b04de 0x18fc25b411380a6) (w 0x30fc30888170f4e 0x1e6c0bc86ab0356 0x8844dd87a68357 0x15f43d1886305f6))))) (q (q (q (q (w 0xf243d0879f1092 0x277c26d84dd0c92 0x67c378844708d6 0x5e43cc813f0356) (w 0x1e94209877b00e2 0x1e6c02982430226 0x14e0da8711036a 0x18fc63785110ba1)) (q (w 0xc0415388d10bde 0x57448885a7102e 0x283407b8b170fd2 0xe743d6818d0ed6) (w 0x8ec26e87e108ca 0x2b42089c0710d66 0xfdc26389350022 0xb242a6887d02a6))) (q (q (w 0x11944ae87e10226 0x44e03884dd0f9a 0x152463787330d81 0x307419282a704fa) (w 0x23442bb85ef0c7e 0x169c2d4881711ea 0x1aec356818d140e 0x96c4a641ab8d72)) (q (w 0x15dc2f78297064a 0x1a420dac5a9102e 0xbcc18986c11306 0x1ae40d58129156e) (w 0x87411186b10d76 0x136c0c689b1010a 0x1d20d5c07109ba 0x11a421c4075888a)))) (q (q (q (w 0x109c40483c909a2 0x1ef407b8075101a 0x136c3ea88150e7a 0x16a445a85a711ea) (w 0x9040388925054e 0x6340b988170bde 0x20433085d284df 0x205c31f853708d6)) (q (w 0x204216bc18d02e6 0x2824268835d1066 0x201c47e854d0812 0x22d407b82d7088a) (w 0x11a60c681730b52 0x1f6c2a6844513f5 0x205c31f84691202 0x10e2234c18d02e6))) (q (q (w 0x12de52783c909fa 0x9bc23482d90682 0x169c47a84dd09b6 0x205c2f78925054e) (w 0x9be0c6807102e6 0x1dcc234c4a30a99 0x9f41378771007a 0x137426d8925054e)) (q (w 0x5cc40b85ef00e2 0x184a137c2f3031a 0x6ec1e484d10812 0x123c24986bd08da) (w 0x51433e83670192 0x3dc2518ab5156e 0x1ac435d86b90d4e 0x137426d82f304de))))))) (q (q (q (q (q (q (w 0x16a445a811300e2 0x9be0c681ab02e6 0x152415480750d81 0x1ac435686a30d4e) (w 0xc8c11d8239054e 0x205c2f7826f064a 0x137426d818d02e6 0x1d60d5811300e2)) (q (w 0x1d40d5c12908ad 0x1534204895480eb 0x1ae42a484a30d82 0x1992137c6b10d76) (w 0x203455a85eb0072 0x17bc19282f309b6 0x6340428173102e 0x11d2247c0710476))) (q (q (w 0x9a401c83d511ca 0x201c1fb82ec898f 0x246426e848f0f6e 0x17bc19282f30592) (w 0x6340428173102e 0x19921fbc0710476 0x246440a8ab5189e 0x17ac25b83f6891f)) (q (w 0x123c457863709ba 0x205c2f7832505e6 0x8ec0c6808502e6 0xfde03884db0592) (w 0xfdc16c890117f9 0x17bc19282f3098e 0x136c0c68173102e 0xb2448c811309ba)))) (q (q (q (w 0x6ac03880850476 0x1d4164891904de 0x63403884db09ba 0x1f3407b876a80eb) (w 0x6343b58a050357 0x104c33088cc87ef 0x12de0c6844508d6 0xaae40984130555)) (q (w 0x6340b98839096d 0x1f143fe8940896f 0x104c46684110816 0x18fc112846b035e) (w 0x6342d588170af2 0x6be22280850476 0x1cac3b2859d0eed 0x7940d78b170ede))) (q (q (w 0x63425b812905de 0x1dca0d7c08507ee 0x45225bc8cd1416 0x248412087fd0e82) (w 0x2494192827d096e 0xb5440b85ef0c7e 0x6bc15584db02a2 0x892120c18d0476)) (q (w 0x7942df82bf038a 0xbbc599894f0b96 0x4a407a84c50c92 0x23343bb8773096e) (w 0x5cc0ba872b0eca 0x6bc1558241162e 0xfdc26e84db031a 0x1f6a0d7c0850476))))) (q (q (q (q (w 0x2c421f8445178a 0x1cd43b487d90faa 0x6340d787a90fa2 0x2e8a0d7c3f709b6) (w 0x71615580f7088a 0x1da43ec89f50fb5 0x7143d487d10e6a 0x57419285f5110e)) (q (w 0x8ec0d782f30626 0x158a0d7c3f7031a 0x10fc4c183131256 0x3dc20982b10ea6) (w 0x6bc35886a70d7e 0x28a20d7c4db031a 0x104c14582a70992 0x63403887e708ca))) (q (q (w 0x108c1ff8a8a838b 0x18424282a7185a 0x111423584130822 0x21445786490c6e) (w 0x2b9a030c18d00e2 0xa9c2098541092e 0x1841ef8813101a 0x22bc34484db038a)) (q (w 0x1860c68071010a 0x7161eb811b0a51 0x202c481856b1009 0x982120c3130f8e) (w 0x71412084130b6e 0x137426d80610626 0x1c404288af0c92 0x30841964061831a)))) (q (q (q (w 0x1f4c3ec89790626 0x13740c680610f9a 0x1860388075035e 0x260c580836b0d79) (w 0x1ae435186ad0d66 0x1af2120c6bf0826 0xa9c5808919098e 0x24ac2b1894f087e)) (q (w 0x1afc20982410626 0x1ac435986ad0d46 0x136c26e81af00c2 0x18603a818d00e2) (w 0x172416b812901b1 0x14c4040854d11fa 0x4c42814075831a 0x30b407b86ed0ef2))) (q (q (w 0x2140c68075054e 0x48203ac4dd09b6 0x124005802d01c2 0x152c29580c50706) (w 0x2f1438040c58a9a 0xf40408119087e 0x205c2ae40d98812 0x249407b85ef0dda)) (q (w 0x386042818d185a 0x31401e8a7701b1 0x44c03a80e1054e 0x2140c6805309b6) (w 0x1af203ac06100e2 0x10e435c83c91432 0x17bc09686bb09ba 0x1024208840b11ea)))))) (q (q (q (q (q (w 0x111c08c85a7102e 0x1a9c34f85450262 0x1acc35686a30d6e 0x1840c6807100ea) (w 0xc0c2fe87da80eb 0x157440b85ef064a 0x1f3437b823b010a 0x63403880750d62)) (q (w 0x111c2c4407580c2 0x15d427540d98dda 0x1ff43a087050232 0xac415682a90f8a) (w 0x2c2070c18d01c2 0x1cd43ec86f7088e 0x63407087a90fa2 0x1afc47d869e8163))) (q (q (w 0xfdc06c80b10d62 0x1840c6807100ea 0xc0c3798a5a80eb 0x14442a9855708f2) (w 0xedc2a6854b11fa 0x11ac20484110816 0x2b0c37f40b18a62 0x102423584470e02)) (q (w 0x136c26e80b1018a 0x44c164818d00e2 0x21445786990c92 0x1f6a058c18d00e2) (w 0x11ac48b8409018a 0x1f3437b84470aba 0x22bc32482c90162 0x2c60c68071010a)))) (q (q (q (w 0x17bc19282f30389 0xeec2278b13102e 0x1eb437c83d7123a 0x8ec0c687df0e6e) (w 0x1c1a062c071010a 0x1ba4382859d111a 0x3660c686f30dfa 0x203c40284711379)) (q (w 0x11ac1e083c90826 0x36409884470872 0x22bc324863709ba 0x314038818d010a) (w 0x1c404288af0c92 0x23fc49240d9831a 0x10741db85ef0c06 0x157423588170842))) (q (q (w 0x1f343ec86f7088e 0x3643d487d10e6a 0x21445786490162 0x9ba058c18d00e2) (w 0xb2448c84db09ba 0xf44427832681b3 0x1a7c223818d043a 0x17dc424855d0d66)) (q (w 0x11ac206864901c6 0x111c06c86bf0826 0x2c435886b30d3e 0x18403a818d00e2) (w 0x186c32f406180a6 0x154c1cc84c3077e 0x2fa03ac5a711a2 0xc9414b868b0602))))) (q (q (q (q (w 0x17dc2ee83630722 0x15cc34c860b0c0a 0xcf43a340b19472 0x27ba06cc3390676) (w 0x28e405886990366 0x128c3fc40b181b2 0x281c09c80b10fee 0x144403a875f01ee)) (q (w 0x10242a6854b11fa 0x634235840b0822 0x1dcc3ae877081c3 0xc9c2f7814d183a) (w 0x2740c680e1054e 0x21c04484dd09b6 0x3860388223043a 0x3640d9847910cd))) (q (q (w 0x144407b82970aa6 0x15342a588fd0ebe 0x44e13e82a7031a 0xa5c19e83c9017d) (w 0xf459e80f7140e 0x9f408981218812 0x22ec4688325064e 0x19042fb88490bba)) (q (w 0x63407086490c7e 0x21c04484dd09b6 0x3860388223043a 0x10ec0d98391139d) (w 0x15dc09482970872 0x169c2d481b511ea 0x51413985808227 0x4b618988e1156e)))) (q (q (q (w 0x17bc0a68c1d14f9 0x102409682a7064e 0x137426d818d08d6 0x6be0388223043a) (w 0x153455b8a6d0ebd 0x9f409084dd09b6 0x22ec1928327054e 0x18fc2fb88490bba)) (q (w 0x38418981af0c92 0x21c04482d5031a 0x4860388223043a 0x6be40688fd15cd) (w 0x158c041c0830ca9 0x11140d783130116 0x1d458b41b5887e 0x15342a5875f0a22))) (q (q (w 0x15dc60e4075831a 0x2c5c48885a90436 0x9060c680f7038b 0x9043b985e50ee1) (w 0x98626e84db054e 0x104403a812d035d 0x2c5c40b863f08d6 0x204130854d0ebe)) (q (w 0x137441b81b50242 0x2740c6807109b6 0x4b62ea8c1c8243 0x19720dac2570a59) (w 0x136c26e87d504ae 0x486038812104df 0x1f842988a490fd1 0x137450686f908ca)))))))) (q (q (q (q (q (q (q (w 0x1044089427380e2 0x9f622389db0232 0x3dc0c686ff0fee 0x1c043fc827c8517) (w 0x38213ec0f7031a 0x9f4251887d0a62 0x87411182730516 0xb540c684db09ba)) (q (w 0x9f603880870112 0x136c26e8a7d01c1 0x1bb4223876b00e2 0x38616a827d0ed6) (w 0x204235841100e9 0x2740c68531035e 0x223403884dd09b6 0x18fc0388241054e))) (q (q (w 0x3840c68b17102e 0x153203ac0610242 0x136c26e875f04c2 0x18fc235840900e2) (w 0x1bb4223855d102e 0x63407080750ed6 0x1c413780610242 0x207460e407580c2)) (q (w 0x255c20982b10fd2 0x2060c680710fce 0x1a2c1e089c7101d 0x182c1c883630e8e) (w 0x159c2b9851111ae 0x44c50381390162 0x102c3fe8741100a 0xb540c684130822)))) (q (q (q (w 0x2c607b844501b2 0x1ff43a0884910cd 0x11ac15882a90c92 0x111406c80b10ea6) (w 0x21c04480f7031a 0x63409683268163 0x1314189856a81b3 0x25d440588051026)) (q (w 0x20405880d90562 0x136c26e821d0446 0x15b443f40e180e2 0xf2421a4113831a) (w 0x19ec302851f0722 0x111451c8113188a 0x169c46888f501ee 0xaa4158818d162e))) (q (q (w 0x44e2058411055a 0x202c18989130ad5 0x48626e880509b6 0x204c222811308d5) (w 0x1ff43a087e70242 0x136c12082b112ea 0x63458b88170c7e 0x2c5c2d488b500a2)) (q (w 0x63403880f701c2 0x6e4599817081c3 0xafc15d86491092 0x634222875308d6) (w 0x131420b856a8243 0x17dc104412d8626 0x3c4324830100b6 0x1114090846b11ce))))) (q (q (q (q (w 0x1dcc3b8812d0ef2 0x63426d84dd043a 0x1dac3b2872b0ede 0x8220d7c0710112) (w 0x3d42b385711646 0x5cc0ba813d0272 0x19242fb88491622 0x8260c6844508d6)) (q (w 0x13743b9812d0ee1 0x6bc104877909b6 0x1d943b588cd0eee 0x1c4070876f0e56) (w 0xe4446b40e180ea 0x5bc0de841d13ba 0x221c14a846b06e2 0x17d4222814d1122))) (q (q (w 0x3cc19387db0bde 0x1ea40c6821d0446 0x4b604387350fa2 0x7940b6416f8f9a) (w 0x28e417782ed1772 0x205c46881730252 0x63419385ef0be2 0x1f6c26d87d10f52)) (q (w 0x291a0b6c41d0842 0x6be26d87d5046e 0xc9c0b682f303c1 0x1f6c26d87d5031a) (w 0x1f343ed8445035e 0x17dc0d7832682db 0x11140b6846b0c92 0x1f340c680f30fb6)))) (q (q (q (w 0x1f64464876902de 0x184038805301c2 0x23a440940e180ea 0x364058825b0562) (w 0x137410e82230b82 0x2c60c6807109b6 0x13b408c81131025 0x1f143fe87410e0a)) (q (w 0x137405882410562 0x634038806b09b6 0x70c32988e88163 0x1c403580b10eee) (w 0x2a043ed406b831a 0x63409680f30aba 0x1da43ec88c90dee 0x1d4070806b0f9a))) (q (q (w 0x123a035c06100e2 0x6d40a389190a46 0x1c426d84570592 0x199423a875880eb) (w 0x23c5f583b10c9e 0x1c426d84dd00ea 0x29a03ac2c91232 0x2c6049804500f2)) (q (w 0x141c47e81611469 0x386164818d0252 0x15342a583a711f9 0x239c2f8840911a2) (w 0x87455b82f3064a 0x14c426e84db031a 0x160c021855c81e7 0x5841734113831a)))))) (q (q (q (q (q (w 0x2adc179811311fa 0x14c4070895101e6 0x137426d82c9031a 0x1c41378273111a) (w 0x1840358075031a 0x7c4177407580a6 0x3ce1878c2081c3 0x1ee4089c4131601)) (q (w 0x4b640288030e76 0x198c31e85ed0225 0x24c0da41138cd2 0x2d6a0b0c465113a) (w 0x11407d8093039a 0x44e096811302db 0x1114403816d0f95 0x51c0a281610226))) (q (q (w 0x3cc22b84dd05aa 0x4b60a38c548227 0x4b412b8a1709e5 0x44c3ea87d302da) (w 0x2d3a089c4db09ba 0x634038811301e6 0x23c61d86568227 0x5220b0c9190292)) (q (w 0x202a0b7c0090016 0x14c0b08155161e 0x55603884db031a 0x1f6c3e9830309c9) (w 0x5543e687d90dee 0x1d4089818d0a62 0x1374029806100d6 0x1d4089888d00e2)))) (q (q (q (w 0x1d6029806100d6 0x44e239816d08e9 0x55650b81f30971 0x9a41338a210226) (w 0x1d4030806b16b2 0x47c1fc899c80c3 0x80c0b1406b824a 0x38203ac30f05de)) (q (w 0xac430340e1861e 0xbb455a88688227 0xa8c017806a823f 0x73a017c0fb0d06) (w 0x2c0a7406b831a 0x11c440a41618012 0x1e2c1f1880c835f 0x6f626d818d08ca))) (q (q (w 0x70e1a383430979 0x73e0388b0f0379 0x1aa0f0c25714dd 0x1ae0308243039e) (w 0xd441d080730029 0x58c0b480df08c2 0x2ac02281ff040e 0x1f2a039c079014e)) (q (w 0x63444d88a507c6 0x169c513803082c7 0x1cf4404885704ba 0x63451d87730ff2) (w 0x137426d854f0a6e 0x29d45068b0f027e 0x136c121818d07ca 0x1ac030807109ba))))) (q (q (q (q (w 0xd6c254854c80d7 0x6f403841cf95a2 0x37c02481268407 0x12656881cf06ae) (w 0x31e1d480c707a5 0x21ac1d0806913f9 0x81c4ff82a3018e 0x13bc25281531612)) (q (w 0xd541ac807d09aa 0x58460c82c90092 0x31e068885e80fb 0x118203ec07d0405) (w 0x6d40de412787f6 0x53c034807d00e2 0xb240308053018e 0x37c62d407d80d6))) (q (q (w 0xb2456881cf0092 0x12940ff8c768093 0x126101804906b2 0x34008801302c5) (w 0x1260388049018f 0x81c1ad8047015d 0x1e40b2816901be 0x11e568854b024e)) (q (w 0x1cc0478beb0029 0x81c252820280e7 0xd6403980dd02ce 0x1c406382c9008e) (w 0x184029807d0092 0xa74092404780d6 0xd6c2f1838313fe 0x2b442a6854b0a56)))) (q (q (q (w 0x117c55840498592 0xd0c59a40738636 0x1245cd407d868e 0xb2418d80730682) (w 0x14c023807d0093 0x9b2023c06b00c2 0x1ae0308047031a 0x2704298818d124d)) (q (w 0x1ce164818d00e2 0x634038837711dd 0x11c03580730592 0xac43a9404780c2) (w 0x1e3c07b84450826 0x6343b087910f06 0xac41f1881280d7 0x1c406c80738102))) (q (q (w 0x31943b54081831a 0x2043b787650ef2 0x1c426d82230442 0xac417c88128103) (w 0x63407b824110fe 0x1de41f1876a815f 0x20405740c7831a 0x902040c071018e)) (q (w 0x20410e821b00e6 0x634038806b018e 0x2afc3c5406b8486 0x1e3c20982b109b6) (w 0x202a039c18d0ec2 0x25d448988050ad6 0x20626e84db0562 0xbcc040886f0481))))))) (q (q (q (q (q (q (w 0x215c40b8a5f0bde 0x1dca040c13f031a 0x136c4ab808110f6 0x1ac12180730382) (w 0x862035c18d00e2 0x28b2035c06b031a 0x484588832701e2 0x224043821d0bee)) (q (w 0x104c23582090c92 0x1e443c1878f088a 0x634396877d0f0e 0x2060c6896480e7) (w 0x6f40398b0f042d 0x2892039c18d00e2 0x1e3c3c587890826 0x2be396877d0f06))) (q (q (w 0x1f1c063c31b0ad5 0x201426d880b1226 0x4fc544807109ba 0x136c0c687e71016) (w 0x294206cc07109ba 0x3760c6807101de 0xdb415f84431085 0x1014193846b07b6)) (q (w 0x17bc31f82f50806 0x16a440b8a5f116a 0x4fc209818d1046 0x136c3de873d0ff2) (w 0x3be0df832681bf 0x79c432866b0449 0x6e40dd856700b6 0xa9c15f82a30ade)))) (q (q (q (w 0x63417982f501de 0x20448685ee80b7 0x16a090c18d064a 0x37c07180f501e2) (w 0x136c3fc873d0f7a 0x37e09f81210826 0x110c2ff8619077d 0x101423583db06da)) (q (w 0x18fc23d80510806 0x16a440b882b116a 0x6d2093c4131046 0xcf402d414f80fe) (w 0x110c46c843d08f6 0xb8423581b103ce 0x178447a882b0c7e 0x21942d385a9102e))) (q (q (w 0x3c4150825b029e 0x37c09380e301ea 0x48417980ef054e 0x37404e8909027e) (w 0x104c03884db031a 0xc9448580c480b7 0x205c2f7863f0326 0x29e429d80851806)) (q (w 0x1cc05780d900b6 0x1c426d84dd00a6 0x184121804700d6 0x15ac382405b831a) (w 0x1f1c489880b100a 0x5aa035c4dd09b6 0x20ac31f806b0826 0x205c17982f7063e))))) (q (q (q (q (w 0x4fc43280810b52 0x2bc02d821d152a 0x1c426d84dd00e6 0x1840238243031a) (w 0x16e4158922808f 0x2de2030c3111841 0x31ba035c4cd0636 0x30b4153807397f6)) (q (w 0x128c038875d0d6a 0x1fbc3f680c9070e 0x1fcc03884db09ba 0x11c3e7876d01ee) (w 0x1ce25180728103 0x13741c387ef0fda 0x214457409d89b6 0x11c164809c815f))) (q (q (w 0xb2448c84c700e2 0x11c3f982f30102 0x1fbc3ae87ec8103 0x67404ec4db09ba) (w 0x11c3f980710102 0x57404e86b48103 0x2043f980f700e2 0x31602387cf0eda)) (q (w 0x1ad41d2886102b9 0x37604e807081b3 0x2043e7807101b2 0x31402387f30592) (w 0x5dc0948a168103 0x6d412b807f09e6 0x67406e87f2818b 0x26ba040c0470102)))) (q (q (q (w 0x3dc0898293043a 0x2b42f78a9a81b3 0x281c0498045102e 0xbb40948145002a) (w 0x1ecc55a80d904b6 0x1c407b8c2d0d6a 0x223408840d9861e 0x14c3b688d301b2)) (q (w 0x160206cc537008e 0x1fc428988f104b6 0x19d43ee87f501e6 0x2d42057c7cf015e) (w 0x14dc057893d01e6 0x228a057c30f00e2 0x2464017893d0cae 0x249418182a70fea))) (q (q (w 0x157440b85ef1836 0x1ad404280af0df6 0x3643ee807100a6 0xbe02387cf0102) (w 0x2ad4451826718ad 0x13743f6816d061e 0xbfc2f840af80e2 0xa9c49983230a26)) (q (w 0x247415a83030146 0x1bec3ee82cf0fea 0xbc057888d122a 0x11c3e7808101b2) (w 0x136c58787ee805f 0x28e0ce808180e2 0x228a017c047005e 0x1fc2057c147028a)))))) (q (q (q (q (q (w 0x87c3f787ed05f6 0x1f7409f84db09ba 0x15dc1f187f50f0a 0x281c2d385a90bc2) (w 0x1e143ee813f00e2 0x11c3e7876d005e 0x88c456832081b3 0x234c6138177043a)) (q (w 0x4fc03882f9013a 0x276023876d0fba 0x24f43f7856b0fd9 0x1fd43d984db09ba) (w 0x3dc06c819d013a 0x1e143e780710eda 0x1f7204ec047005e 0x1ecc02440d987c6))) (q (q (w 0x157c17d852e8093 0x137449e87ef0fda 0x1fd402480dd89b6 0x1e14038805301b2) (w 0x12604e8047005e 0x27615080f907a9 0x12602380a30091 0x1fd406e838700e1)) (q (w 0x12437d817f01b2 0x11c017878500e2 0x36418d87f48093 0x11c017878500e2) (w 0x28e02380a30092 0x20452f8c3f0d69 0xbcc3ee813f00e2 0x12405186fb02fe)))) (q (q (q (w 0xbe023802f0f0a 0x1e40f984c90425 0x1265f6854a808f 0x1d2040c02f0e31) (w 0xa9c37383fd13aa 0xfcc181835f132a 0x1a8430f86970812 0x1c344c787271682)) (q (w 0x19c26d87210946 0x14c03884dd0e3e 0x1c7c25181e1005e 0x1c426d84dd0e42) (w 0x2c3c3464075805e 0x2a3c20980a3833a 0x1c438b80750e4a 0x1c9c0408445005e))) (q (q (w 0x1d6017870f005e 0x19c040c4dd0e3d 0x1c842b5871e81b3 0x1c5426d84dd172e) (w 0xac407781970dce 0x1c5c50d87250826 0x15842598bac81bf 0x37c03840ef8abe)) (q (w 0x1d4017870d005e 0x2c455a864c81bf 0x187c54c819d0dce 0x246438b809b0812) (w 0x187a04dc7270592 0x104c393898f0146 0x26e04d87170e4a 0x286c6108b9716a1))))) (q (q (q (q (w 0x14c01780710136 0x26e01780df0e1e 0x28e00880130c9d 0x1a8411e8b0f0e41) (w 0xbc038809b0476 0x2c606c87228137 0x1c3a06cc66d0e09 0x1d404d802f0622)) (q (w 0x21740cb869680eb 0x1c9c179830f0dce 0x37e01780710136 0x1c9c54c830f0dcd) (w 0x3ce38b87250826 0x65c45582a713cd 0x1c9420987270dce 0x3cc11d86a1061e))) (q (q (w 0xbc03880df0e2e 0x26c18880750136 0x67203ac02f0e1e 0x1c7c50184a303c2) (w 0x26e26d84dd0e42 0x1f7c39b87ad1085 0x1fe43de884281bf 0x26c03840f38e7a)) (q (w 0x146204dc075005e 0x10d401380b90282 0x224432384d10872 0x257c1e4868f1176) (w 0x1c7c22280670e46 0x104c38484dd0e32 0x26c393872505f2 0xb54121802f00e2)))) (q (q (q (w 0x25dc0ce402780ea 0x2cc204dca1b08a6 0x26c03840b9840e 0x1d416a8243005e) (w 0x3542854027804e 0x14142af40758a12 0x83c25c409b85d6 0xbc013871a81ab)) (q (w 0x1e7c26e8748804f 0x12d4258809a805f 0xbe013802e8137 0x43e24a810f0a1d) (w 0x2d22088c1bb16c5 0x1e82089c7a30192 0x1aac090c4db161e 0x49e3a48711010a))) (q (q (w 0x1e8456a8a1d15a1 0x5063ca874909b6 0x2d020a7c84902ed 0x1c443cb8b1703c2) (w 0x13ec147840282bb 0x169c2d4866f116a 0x136c3d084a302ba 0x1d241e4814108da)) (q (w 0x1d8c3cb80f70f32 0x9c0178711024e 0x9c01787490226 0x1bc4062877a8227) (w 0x6045a0813f0f42 0x212458b817709b6 0x1e643a484d10c56 0x1c44093876301ee))))))))) (q (q (q (q (q (q (q (q (w 0x44c3d2841300a6 0x14e013879b0f2e 0xd743028c530c75 0x10141c8836d0786) (w 0x23d445a85c30872 0x1e9c2d385a9088a 0x1e7409f82fb02ee 0x3dc3cc87930e5e)) (q (w 0x31623887970826 0x3dc0bb812902a9 0x11c43b187110f2e 0xf041ae810e8283) (w 0x15dc45a8403080a 0x3143bd81410b52 0x1e8c23884db0f42 0x44c3d2841300a6))) (q (q (w 0x1e6c3cb80f7024e 0x9c38887630e92 0x6043784053805e 0x43e1648c2a818b) (w 0x9c3ca87491692 0x2cc2089c02f00a6 0x145c5e3412783fe 0x1d2426684db0f42)) (q (w 0x2d0409087488283 0x5043d384451602 0x11f43c9872f0f46 0xbc3cb84130f32) (w 0x9c3cd81130f4a 0x1d2417d8b488243 0x9ac4f588a08283 0x5562388c4f013a)))) (q (q (q (w 0x12bc1d584c91541 0x5545aa8299092a 0x44c09084710282 0x9e0138053005e) (w 0xbe186808316a1 0x14e0c0818b0d3d 0x20e3c888630e4d 0x1a82089c1a51555)) (q (w 0x22a2029c053032a 0x5060138121858a 0x29a20aac18113b1 0x684199415d834a) (w 0x18741e741618616 0x28e446b80030a26 0xe23583d90bf6 0x520b1c17d0df5))) (q (q (w 0x596150868301f2 0x4620b3c1d5004d 0xc5c01341198302 0x82c4798b5082d3) (w 0xccc165881503fe 0x59c01381a10c8a 0xe2c4b4416b82d2 0x82c21185630abe)) (q (w 0x6044b84193865e 0x11943808721032b 0x64c16584db01ba 0x9c038816902d6) (w 0x202206ec167004a 0x7fc10589c511e6 0x1c84222813f01ee 0x11943f7878b0ee6))))) (q (q (q (q (w 0xa9c26d881511aa 0x68418a89d30666 0x59c012802700e2 0xb2c021416981ba) (w 0x60417e815509fe 0x1c04390880d01ee 0x11943f7878b0ee6 0x3740b4891d09b6)) (q (w 0x9c038802502ce 0x59e0d08a6881bb 0xbc211809b16d1 0x194186861502c2) (w 0xbe06e8027061a 0x1960d2800712e5 0x9c0388551151d 0xaa04dc053005e))) (q (q (w 0xb2c53480071186 0xbc03884dd09c2 0x10ea015c02701ba 0x234431f8a730006) (w 0xeec2d3881711ea 0x4c4042855d076e 0x1f443e687d90d62 0x1bdc38b87db0f52)) (q (w 0x2474029802b0136 0x1c4270815d02ce 0xe01780dd004e 0xae1658a6715ad) (w 0x2b9204dc309186d 0x58410581f311e6 0xac0ca415d8616 0x1f5400b815d0e02)))) (q (q (q (w 0x136c40a84650e42 0x37401380710006 0x136c3f74003805e 0x1f3c0038a69002f) (w 0x1c406e802f0006 0x111c3734003804e 0xc5c0c9402f8e32 0x9c00182c50c8a)) (q (w 0x57641c8c0281bb 0x5860bc862d00a5 0x1c5a0b3c00714d1 0x128c0404169951e) (w 0x1c3c17e81690ca2 0x44c350816102ce 0x1b9c06e87270e2e 0x9c00182c515a6))) (q (q (w 0xb145694161972a 0x30fc17e804282d7 0x1bdc3ed86b10f02 0x1f603e810e8327) (w 0x1f437f410f8d72 0x14443fb8a3880fb 0x2b6c2a584a311fa 0x11ac19d83c30812)) (q (w 0x234431f843b0872 0xeec2d3881711ea 0x21403e81310aba 0x13840c984dd021e) (w 0x1f6162811300a6 0xe7417e80431805 0x1f43c186f90fd2 0x14d4162811300a6)))))) (q (q (q (q (q (w 0x96c04e407d82d6 0x1aa435c8c8d08e2 0x1ab435b86a307a2 0x184204ec69f0d82) (w 0x1c1c37787050826 0x1e3c17e8490821f 0xf24209880f1026 0x23d431f843908d6)) (q (w 0x15742d388170bc2 0x274042810f0262 0x2ee451c409d89ba 0x108420f88d1021f) (w 0x184412d85a7083a 0x1f6464682fd187e 0x1ea43e886b10f02 0x27437b87db0e6a))) (q (q (w 0xe740ae83d68327 0x14c0c987830f9a 0x131c1798a2a82bb 0x11ac1ec810f04d2) (w 0x23d4468863f0872 0x5cc2d388170776 0x1ea43ed86f70262 0x1f3404287d90fa2)) (q (w 0x57448c81670d62 0x1384089805300fa 0x5ac48e8161058a 0x1f606e80270006) (w 0x584087c1810911 0x9c001807d02d6 0x323417e8a2282bb 0x1ef4380878b02cf)))) (q (q (q (w 0x64e406873d0ff2 0x1f7c39b87ad02cd 0x59e3c186f90fd2 0xb140ae84db0325) (w 0xc0b5891d02c2 0x57603e80dd004e 0x3740ae80650055 0xcd2015c07d004e)) (q (w 0x2740d2815d84a6 0xacc232816b058a 0x5ac48e8161021e 0x1f406e80270006) (w 0x194454402b8056 0xc162807d0056 0x1842015c0dd004e 0x136c35d40658316))) (q (q (w 0x290c12d82fe80fb 0x178447a88d10d26 0x5f461f409d85fa 0x136c3f781130d6a) (w 0x50204ec09d0b4e 0xb1404e8785000e 0x1bec48a891d0f9e 0x1c6c3ee87f502d6)) (q (w 0x374038802b0006 0x61c3674003804e 0x66c3624007831a 0x40c0454027831a) (w 0x2b0c36e402b8a4a 0x1c5c50f897e813b 0xbc50d87190e3e 0xbe26e87090e26))))) (q (q (q (q (w 0x1e8204ec09d0dbd 0x136c300879f018e 0x105420686f109ba 0x1e5c3ca800701d6) (w 0xc3cc87110d9e 0x94c34e40c7842a 0x1c1206ec18b030e 0x69a087c7e7081a)) (q (w 0xcbc198811384a6 0x61c0c086c28283 0x1b140c886e682c3 0x3ac206416182c2) (w 0x119436f87d50e02 0x5ae26d82150006 0xcc41978259034d 0x65617d8bc682fb))) (q (q (w 0x46c4a7419d8dfe 0xc50f810f081a 0x65436e410f842a 0x3ac0ca87d28237) (w 0xa9c0ce810f0236 0x287c18b816b02fa 0x854001802f09ba 0x27420a816a821f)) (q (w 0x43c1638c0705b2 0x137410a8003005e 0x854001816109b6 0x156c594878a805f) (w 0x119436f80eb157a 0x1f5426d82150006 0x8540018a1f165e 0x2bb2087c02f09b6)))) (q (q (q (w 0x1ef420a8809150a 0x27401584650e7a 0x13741638c0705b2 0x56a015c31909b6) (w 0x1c7c2b18067087e 0x1c5c3898b970e12 0xac50f810f0e32 0xc6426e82150006)) (q (w 0x954390402b805e 0xac0bc833301ba 0x31c26d802f0632 0x30da015c2150006) (w 0x57c2b1402f8346 0x27628888f080cf 0x1ac2063c02f0d41 0x46e0b4810f987e))) (q (q (w 0x18fc23584450fb5 0xbc3c0811b102e 0x26e4017869c8237 0x20320adc13f187e) (w 0x11ac26d844503aa 0x1aa20bec8170c7e 0xbc0cac175010a 0x5a40be815b182a)) (q (w 0x46e10a80030236 0x56e37284251025 0x8540018a1f0235 0x30fc02a411b858e) (w 0x1f6c39a87a90dee 0xc0b487810daa 0x1924424891d042a 0x287a02ac91d08d6))))))) (q (q (q (q (q (q (w 0x1b920cec2150006 0x26e411086c31376 0x1bba0dacc1110c6 0x5a40da86cd145e) (w 0x15432488490afa 0x46c48e819d08d6 0x15616382150006 0x15d208dc02f0d65)) (q (w 0x14fc4e1857f0a3a 0x205c41585950c7e 0x3ac04281750b52 0x1f7c3f3811b0f9a) (w 0x1fa439b86d70f5a 0xa9c10a800302d2 0x5520cec055058e 0x1b5c3c186f901d6))) (q (q (w 0x1f3432488490e32 0x67423f82150006 0x8540018055143e 0x31c3734055858e) (w 0x37436281910332 0x154063c1790666 0x1a7202ac2150006 0x37609f8c3f1372)) (q (w 0x37606e8c150329 0x43e3c0810f0e2d 0x1c9c36284150c3d 0x1924424810f01ba) (w 0x1f5206ec2150006 0x43e35883bd04aa 0x260c1de82551019 0x25ba0c8c46b088a)))) (q (q (q (w 0x43c0c8841504aa 0x37610a800301ba 0x1acc1de82550fc5 0xcc40bc81a301ba) (w 0x59a06ec055065e 0x64c410410f923a 0x85400184db02d6 0xcbc06e811282cf)) (q (w 0x85400180550662 0x260c1de889880ab 0x68c12a80dd88d6 0x1b5c3e68141082a) (w 0x1f6a089c32f0662 0x4aa0c8c6e5082a 0x277431b884902e2 0xecc07183850322))) (q (q (w 0x7345f583670546 0xd5c1a984ab002a 0x4a40a389590a66 0x2e8450f826704d2) (w 0x374471837d0812 0x44c19881a7180a 0x44e10a800300aa 0x44c095c1a30281)) (q (w 0x44e10a80030662 0x3742d4825500b5 0x3ac017808502ea 0x1b5c08d87e70f9a) (w 0xc50f846b123a 0x5f4535405b842a 0x1f6c07581f305de 0x11ac02d84450dca))))) (q (q (q (q (w 0xa9c1638169143e 0x15410a80030226 0x26e4042869c80b7 0x30f438b40dd82e6) (w 0x1bc35041138d62 0xdf4094811301ba 0xcbc09582150006 0x212410a80030662)) (q (w 0x3760948ab880df 0x12345bb411b82e6 0x26e44cb89550252 0x1b0434e86b10d7e) (w 0x844054412b943e 0x5ac54e8bbf09e6 0xbc1298ab902de 0x46c03f80850256))) (q (q (w 0xa9c1638169143e 0x190c424882b00de 0x854001805b0c92 0x85400180c700aa) (w 0x1560878718805f 0x59c36284150e2d 0x854001846b09e6 0x35c1ee826280b7)) (q (w 0x155c5218a130d26 0x1c9c362870f0dce 0x224446884f302ce 0x18fc32085a30afa) (w 0x247402a805b0c92 0x14dc18a8207041e 0xbcc10a80030512 0x13cc0b54055805e)))) (q (q (q (w 0x287c18a8207041e 0xc02a805b82d2 0xbc184802f042a 0x854001805a80ab) (w 0x1560178055058e 0xc02a831502c1 0x1b12017c02f042a 0x1a7202ac18b0332)) (q (w 0x15602a86a1030e 0x26e202dc4150db9 0x2ec09f8445136a 0x1dec36787a70f32) (w 0xac0178711000e 0x1e5a037c2150006 0xbc367806f082a 0x1be10a80030056))) (q (q (w 0x26e205dc27f0f4d 0x212418782ed0252 0x21e432486f104d2 0x1054075846b081a) (w 0x1c05d87970f32 0xc36787a70e22 0x1bc015802f042a 0xbe0d18a928057)) (q (w 0xaa037c3191635 0x21439440bb863a 0x134445b8822818f 0x39e0d180e681af) (w 0x1fa2087c385137d 0x4fc3f440838106 0x68c224411b8f22 0x204c64687048257)))))) (q (q (q (q (q (w 0x1e3c3e287410ffa 0xd5c1bf8ad88283 0x59e16388710956 0x1e0a0b4c1fd0979) (w 0x300c0b5c6ef0262 0x137436e417d82e6 0x1c140c081408327 0x27fc0e98b9a832b)) (q (w 0x276441186f88333 0x6d60a289a0833b 0x1f520dec34313d9 0x1e020dfc6df082a) (w 0x1bda0e0c6cd082a 0x8fa0e7c6c3082a 0xa2435241d3842a 0x3860a380e083cf))) (q (q (w 0x2f02073c0e70485 0x95c0234203819e 0x82623c8a5a808f 0x30b2109c4790b65) (w 0xb1c43842178312 0x87e23d842c8433 0x1032023c30f008d 0x65c45542218302)) (q (w 0x8f626c87e2844b 0x4d41c0423f8fc2 0x95e26c87ec8483 0x1fba130c0eb13b1) (w 0x2ec00b426d89b2 0x9ce26d880884df 0x201213ec0510f51 0x99c00a427f89b2)))) (q (q (q (w 0xa3e12b87ee8517 0xaae3c084130f09 0xace0fc8bd1168d 0xad60e4890f0a85) (w 0x1c6a165c0970cd1 0x58e02986b502c6 0xb3e3fa84130fb5 0x231216bc44508d5)) (q (w 0x5ec37d42d9862a 0x8c40f282de85cf 0x5060a087f285bf 0xbd63c484d90f15) (w 0x203417dc4d9100d 0xc54123832e85ff 0xc5626d80708603 0x1c0a190c12f05b9))) (q (q (w 0x1fba196c6e102f6 0xcc640587d50826 0x1c621a0c2ab0f1d 0x2e921a8cc111802) (w 0xd6607e8013019a 0x16a41afc4810f85 0x1c013871086c7 0x1e7c26c87a086d7)) (q (w 0x199426c864e86ef 0xe0e22281008703 0xbba1c3c963117d 0x111c31343998622) (w 0xe660f88398873b 0x1c42176c28b05d9 0x139c41640c5818a 0xe9615383a189d2))))) (q (q (q (q (w 0x3140cb818d0dcd 0x65e18982ec818b 0xe9e450818d0c99 0x208a16fc57d05bd) (w 0x2a4417643a994c6 0xf3e26e8802877f 0x179c191884705b9 0x24c42aa43d18bea)) (q (w 0x79e0f3827087a7 0x224a138c1f70b71 0xf5e1a383450026 0x10e21ecc6210ec5) (w 0x208c31883df827e 0xfce17c810087cb 0x15436c8c170e35 0xfde2fb8ade80ab))) (q (q (w 0xfe661180e91035 0x1242122c2450d71 0xffe2d383fd8bc2 0x1c6a206c4d91019) (w 0x3143cd86fb02fe 0x105e4598170818b 0x19221aac3551575 0x29144ec441d9356)) (q (w 0x262c02a441f85ee 0x216c3d0442182f2 0x112624f8326885b 0x52227c13115e9) (w 0x2f8c57b806d028a 0x51c0a2847488a7 0x8dc1798b4688af 0xfec61a445f8646)))) (q (q (q (w 0x117c19343ef87de 0x1db40c6870c87f7 0x2bdc0368be288bf 0xb744b0895e80db) (w 0x5060a0872488c3 0x31bc25184d317f5 0xcc11a447989e2 0x11fe133829d002a)) (q (w 0x2042242c03317e5 0x79c3864489965e 0x13244e541e7981a 0x123e45b8406891b) (w 0x12460b888231825 0x6a2259c2bd0ae9 0xeca03cc0a900f2 0x3044a144b5896a))) (q (q (w 0x2d44a140c187b6 0x1e405644b787d2 0x42405a817080f3 0x136c3ad40ad81ca) (w 0x26e2072c809016b 0x10d2261c41b14c6 0x71c4254435888a 0x13562688798898f)) (q (w 0x139611380970029 0x33613380cd05e1 0xa8c15081c70515 0x144c45e899689d7) (w 0x14444fc44ed97ce 0x13ee0e4849489e3 0x47a27ec02b0f35 0x444203411f911e)))))))) (q (q (q (q (q (w 0x4462bb88b5052e 0x10f2203c3c90879 0x31c36c44ff8c62 0xf6624f83d8818f) (w 0x140e09f84ff10c5 0x7fc05c8b790799 0x2e62f284c509e6 0x1e6c3c286f50df5)) (q (w 0x6742488782879b 0x1b6448a83f8833b 0xfe2248c79b0eda 0x7e41fd43f9830a) (w 0x141e20d8a5687f7 0x7a2284c25b0061 0x18c1c983890b8a 0x18d417083df087a))) (q (q (w 0x140433a86730afa 0x112c51541e9827e 0x143e0f786668713 0x20a428bc1851371) (w 0x6142fb88490646 0x3560f780d48a33 0x7e41278309168d 0x148e245822e8a3f)) (q (w 0x7e41258a7b045d 0x6b60d687968a57 0x1c5c37b81810f9d 0x6b40bc809b01ce) (w 0x1f3c0c5871681cf 0x1f52073c0e70d62 0x221c16b418b89ea 0x13d64138172835b)))) (q (q (q (w 0x7ac1848247168d 0x10be001842e8a5b 0xaca297c2cd0a99 0x23cc299c20f0416) (w 0x31a401283a303f2 0x150e56888e08a77 0x7fc1058b7915c9 0x14ee29d87d68a8b)) (q (w 0x13dc1d181f916c9 0xbcc5724549804a 0x23ac46884bf0ab2 0x2b4416b838b0c82) (w 0x232407387ab0812 0x1e5c3b482af0daa 0x11141d1802503f2 0x35410385228aa3))) (q (q (w 0x1f3c2a8854d15ca 0x1f6c26c87d30f9a 0x941d181f90a92 0x148e46482a709ee) (w 0x15264bd83af123d 0x24e2291c5230a75 0x15460a6829103f2 0x1eac2aac5ef07f5)) (q (w 0xe8c3cb852301ce 0xc442a84557804a 0x941d187690aae 0x72c11345518a46) (w 0x112c5208b068397 0x1f340e5812d0dee 0x96c3e98aeb0252 0x534448829109b2))))) (q (q (q (q (w 0x1eac0fc83fb0bde 0x148c2a887db01ce 0xe8c3b487970a76 0x1eac2964523804a) (w 0x148e01283a30a46 0x12b403482271109 0x212c11782070452 0x6ec01283a303f2)) (q (w 0xebc25e43a38a46 0x14ee0fc89668a47 0x1f520efc1df0b61 0x1f522a8c3a3170a) (w 0x27322abc3a30496 0x39c3cb88c9105e 0x11145ab455b8a6e 0x1f3c08e87cc8ad7))) (q (q (w 0x7e401a411d91a2 0x154429584728adb 0x14ae1d187d5004a 0x20c22a8cb650049) (w 0x13cc2778237092e 0x940f9855089df 0x940f98ae48aa3 0xf4a2b9c0250612)) (q (w 0x1f6c07382b11772 0x17dc2f4832487a7 0x1f3a2bcc0e70d32 0x1f642bc85591896) (w 0x11cc23e84bf07a6 0xf4e17987970fb6 0x13ba2bcc3ed0fb1 0xf4c2bc82b11772)))) (q (q (q (w 0x1e5c239874f01ce 0x7cc572802487a7 0x1da4295857307a6 0xe8c3ea8551004a) (w 0x14f408e868087a7 0xf4c2958ac6823b 0x14ac3a784dd0fa6 0x144459c8bb887a7)) (q (w 0x47229ec0e709de 0x131408ec7db1772 0x1e5c464853d097e 0x128c3ec8497004a) (w 0x14f61d187d507a6 0x128c3ec84970239 0xcbc15384f3097e 0xe8c3ea83d30612))) (q (q (w 0x1f5427984c5004a 0x1f5429e82550746 0x14ac3a7828d0746 0xe8c59787d4823b) (w 0x232407384ee87a7 0x2bec5bc85110fb2 0xe8c3ea831109a6 0xf4c3cb8025023a)) (w 0x7a7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1425561),(3,864774697848676383),(11,16106913839),(18,12483739734),(19,83569393803297),(21,100611824025647),(23,1085473625686122641),(24,26296202859679909463449626),(26,1035927981665935530),(27,1040455770549117063),(28,1094477526137757831),(30,14564114486),(33,710652844971044110869247524896),(35,132503701790865),(36,623997043402050974995499638963),(40,188022327369750),(41,85771571437601),(42,10201727009),(45,8486186877131357364311),(48,139104529899703),(50,309514329630174494103362068497),(51,9335115454173991379099),(53,139104933011613),(54,1094478076094898315),(55,1139516820946133137),(56,1425454),(57,9298280542513911357624),(58,1099011914909302966),(60,7084342441411500687496),(62,131951059394576),(64,15435423774),(65,10552672619530864033806),(69,1139547611231649980),(77,106115422748817),(78,13651694059681800183858),(81,126456924520550),(86,708186330525489717430808944659),(87,842259452384034912),(88,7650795550),(90,133052584837233),(92,16980582641),(93,106115153797167),(95,282270278373146871828672757766),(96,16617236416925606785221221818539524102),(98,12886179873),(99,25257664634729815379479129654714163217),(100,9187573055923462521006),(101,1121530463943147702),(102,842273747041968275),(106,15168151727),(107,284753715345052498618726211606),(108,9150404801458388541468),(110,12953542683),(111,3320792277422692532264),(112,12550643851),(114,133057014513778),(115,704545),(119,1139544862452318379),(121,72539681625894416395173928),(127,12215058583),(128,4464548965583463874585),(129,1121530462466408600),(135,61356379956211997005307926),(136,1042415336882693115867868577814),(137,10552186175790359248922),(138,307039355139028688265290203164),(139,129757540417736),(140,29319808829440772280672285),(141,1135009369000501275),(142,16241836118),(143,8965991421517195616390),(144,106115154313369),(147,16980517035),(149,12953297041),(150,842259452384034902),(153,136905372827849),(160,76171477058537498595442720),(161,1825580289944514897476308764278790),(165,12483526811),(166,3383607),(167,1950075682826665998),(169,136905372827879),(170,10551974491763392094230),(173,9298275989428407902297),(174,106115221422225),(176,85772108308513),(177,10470162465),(178,7158165463548002771082),(179,76171514204273412018806967),(180,124258371461259),(181,837755296490446875),(182,1040432129505370247),(183,10470252679),(190,10552375365456609140750),(197,127555160899670),(200,1134990677303369817),(201,126454038126616),(202,623996740063539188497021026335),(203,626456299680560257235109888134),(204,8929260061856649109678),(206,10552375365456609140758),(213,100061598179351),(214,15827869418528638173216),(215,133606770761902),(218,56523075042764573104979992),(220,1819509228529057826),(222,13624295558),(223,1080947480969617497),(224,837753100084912186),(225,1597610),(226,1764730584649793254458840997609486),(229,127005338452103),(231,702645111263797276),(233,1080969473349263407),(234,1974465),(236,16309420062),(239,277330306866276256178634104866),(240,16175136913),(243,12215058455),(244,284755831075894770665110487071),(250,4464634531228745654297),(257,103366643605651),(260,4132561611054912176194),(265,4132561606655254790178),(267,2398328957001978265617),(268,9298280542513307066551),(271,62476231120297846563851675032787419202),(272,3579078226246335963158),(274,4612122915974116999197),(275,96218677297287),(276,103366643802266),(286,16106971226),(287,16108011610),(288,29319808829438023770046493),(289,12886425686),(290,8486150854381987700785),(296,76473745663655377353769117),(299,15435964512),(304,86441406101644783734988825),(305,36272091640008663909163026),(306,11289920815357093109778),(310,16106971232),(311,131954348843055),(312,69520134529876093897367686),(313,133057014022191),(314,601696894284350887331099623488),(318,22951780374),(319,136354877866097),(320,114859759342597481028821024),(322,517249969341432039186687935647780430217282),(325,7158178974346951868550),(326,15435743279),(327,16108011616),(341,102262702284858),(345,103366643810479),(346,1040432681274704047),(348,11806208973589042167833),(357,9150373270768673931384),(359,138546787590233),(363,12987070831177367224352),(364,106114617442461),(367,130872714015405558066536474),(371,702614320642777113),(374,58639839069354975732777094),(378,131956831895610),(381,138553901154417),(383,138554573111420),(384,106115221545117),(386,842269348726972551),(387,15435776047),(394,1425521),(400,11584825526706189361181),(404,1116946039942357079),(406,8928926776787827171359),(408,136355548889177),(416,136351924822074),(422,29319845736440270149992480),(423,14794739153262386675778),(424,10469466139),(426,14832705692),(428,6936818041062578905222),(431,15532703502249109282872),(432,1139547611231781084),(433,10588976090494949449784),(436,127008761110663),(437,105563317608481),(443,131956831944768),(445,27506309415048039130251290),(446,106115422945434),(448,1080990364205138054),(449,37783396411922195417628697),(451,124257364689035),(452,1032515441575152628214060523546),(460,139100771532939),(461,2767164743340240486406),(462,284755528844466903997535723542),(464,4464621020978478514208),(465,12214739030),(466,6825840304955759009824),(467,7084207325725359611937),(468,40045447769914318439661676736358326294),(474,299610809352780439751368302624),(479,58639839069354977142194310),(483,61479310120983581738325012151831691298),(486,96721149956649937485103136),(487,133056342933551),(488,1059731987518848873676346228762),(489,16980033622),(490,133605830836370),(491,133603750527158),(492,1116998272919207993),(495,12765561280206010277919),(496,15839346863),(497,37782289463144991374442527),(498,27808651527885493341773846),(502,136905372786877),(503,1094496219781619895),(504,133605831123122),(505,37783396411922745173434393),(506,309519770017737215563647942678),(507,15975443353523980730400),(508,2398346975798534291481),(509,96721223748140275230769184),(510,1032515439619671655611281924127),(511,710651029405472784137509625887),(515,12765664862997775466522),(518,138554572243047),(523,16926990787607296603275286),(526,1589803657770450970),(527,19647221536757595215470614),(528,869298093920813089),(529,1654961),(531,1139547611231740086),(534,8855301932278463569979),(535,119311240331438),(538,12765709902292852555850),(539,127558852468871),(548,96723215973969593341706272),(550,97318524026970),(551,10551947467966604615705),(553,73449401725068868234485894),(555,1022419930287661190),(556,2515266406971510306941989988876316),(559,100059920646177),(560,309521584070553912365539541018),(561,1139544860371943580),(562,16106864687),(563,16979828829),(564,1121528813870317752),(567,1621353595046060072),(569,16242229475),(570,124804368777350),(572,9187568552323835166896),(573,206716307021912),(575,480377259277109102104450097290),(578,824254950485975175),(580,1090003613927833714),(582,1974474),(583,1292580927314640918),(584,475423986966447242110038179871),(588,299613227610234533880162320418),(589,27808651527870649867649038),(590,4464580488031405129753),(591,1116992773347090489),(592,13282160193960348811304),(594,1121528812595069104),(598,103366643761299),(599,1117024664487215270),(601,123616354697175890374443033),(602,124807858708622),(603,16617236399593237087901235419493253126),(608,11437499272096421175318),(609,596723672151622855429420433433),(611,842273747377438855),(613,1974461),(615,13758972074),(616,12618090910408166268950),(618,103370241644737440403423254),(623,213862528630830),(626,7158124924003725492367),(629,58639802162356030840946826),(630,309521584070549423609117614102),(632,1094477526070108243),(634,19647110820264355939172366),(637,1040455772025577647),(638,105565397712943),(639,1292583126337929242),(641,27506087995559712257204238),(643,12618117929806504124441),(644,54102640413455298880331802),(647,11745239182),(650,13872496542212319518776),(651,10551929459065653248025),(652,1072112597870639041122626953241),(655,1085474175777726639),(656,13724936101522781667380),(657,15167996047),(660,139104060145757),(662,106665581437103),(663,9187523502581048852632),(664,138548934877277),(665,15906332847),(666,1121528811319943351),(669,1139543212044017839),(673,76473745663660875314561177),(674,9335174000970892230833),(676,1548463),(682,124526517599276746249011232),(683,100067437830230),(685,475423985822609508949667004445),(686,10551947455322220896270),(690,16980074650),(691,14351864145614343323654),(692,1121528813870129327),(693,309521584107469935555471933472),(694,1035930730847666351),(695,1747451634491129890),(696,14942159955973048975366),(698,1842027226665910306),(699,3449143),(701,3514655),(704,12617998514),(706,12765583798204147130397),(707,163421989087055435124835434502),(711,3318037),(712,3350805),(714,3449113),(715,3514649),(716,3547417),(717,131956831649820),(719,3416349),(720,3514653),(721,3547421),(722,16309346506),(726,34760233285634986286137366),(727,102816283967515),(730,1805998429646946338),(733,25942769225122153478127861994331950864809295323162),(734,14352026281799475060742),(737,12765561280205473407007),(739,127005875372207),(742,3186995),(743,6715317452202982998039),(747,16980516913),(748,132504104698016),(750,3547447),(751,3383611),(752,3416379),(754,16712081639),(763,3547457),(764,3187043),(765,3689727158897085054986),(767,14647165200672710262850),(769,14942313105852063088706),(770,15052993570294320398402),(771,26296202859679909463449614),(772,12987052816778924843040),(774,139104395952285),(775,136904701657289),(777,5050894460773731803735194545209366),(779,106115422871694),(785,309521583664748077786442694688),(787,284755528881373903497283764246),(788,3514711),(791,2842945),(794,3514715),(797,571996609764109550677930729494),(803,12618090910408166268998),(805,138553901154351),(811,15839223947),(813,102816082534554),(818,1080944184179867760),(820,1116972981198831736),(823,3416435),(824,3449203),(833,101167352135815),(834,3579060201952221806617),(842,106114683740217),(845,11437373169657520209951),(855,86441553801713006451875865),(885,309521584070535900715876286496),(890,11806208973589243494429),(901,16175087803),(916,284753715345052483775252078606),(936,1135043453593067613),(938,10551929440923711381518),(939,16926990841650492131713038),(942,136905372786833),(1034,16108011694),(1035,3383583),(1036,2629919),(1037,1445673074652561430),(1039,1292568831210160160),(1041,10551947470165694996502),(1042,86447346525242053827764246),(1045,3449209),(1049,133606233923782),(1050,16175169711),(1052,2892063),(1053,3088695),(1054,1080990364070625377),(1055,131951059804190),(1056,102816082608267),(1058,8965991418767879520390),(1060,3547423),(1061,102816082608270),(1062,1116971880479072353),(1064,828762948495417479),(1065,11806425149669892284448),(1066,1080949679992873053),(1067,86441553801713007995387935),(1068,708131022280062442320593084447),(1073,10551947470165694996494),(1074,86441775180659589822799886),(1076,8965991420966902775942),(1077,873796744135131270),(1078,8357145076113027251948350610014240),(1079,11806208971939372072975),(1081,10551974489564368805902),(1082,16980541611),(1085,16980517009),(1086,16980517096),(1087,19647258394216945615552526),(1088,37783211944482009621430304),(1089,1139513522008596634),(1091,3514721),(1092,2892097),(1093,309517654212945806846964482062),(1094,16980074652),(1096,3383643),(1097,8966135548799832473746),(1098,10588994101595125514272),(1099,2580767),(1103,37783211917454912755327005),(1104,864771402066083904),(1105,80273610948704),(1107,106115557163168),(1108,12953518240),(1112,2810167),(1114,3449175),(1116,26599578080260235488083990),(1117,3383639),(1118,3088727),(1120,1292563332980850710),(1123,139101174358176),(1125,1040432131183337622),(1126,136351656386614),(1127,2892119),(1128,3416445),(1129,1116998272918749241),(1131,14315123807345938333762),(1133,846779546028261515),(1134,58639839069356077190865030),(1135,1121530462130856089),(1136,1139547611231617208),(1139,29319845722916825407553568),(1141,129755929600175),(1145,133606502359210),(1146,3416411),(1147,2842967),(1148,1040432681274695830),(1152,1121524407836917846),(1154,16108011715),(1155,1040432130981970062),(1159,15503745190),(1160,19647110820264355939139598),(1165,10201538649),(1166,16912711773),(1167,1654973),(1169,13873037007704923242552),(1170,11806208971939372072977),(1172,3383667),(1174,79172421296218),(1175,131951059804250),(1179,8523413684433464967315),(1181,136349643120727),(1183,102816149790862),(1186,247607957051741242705001398278),(1187,9335169524304802750481),(1188,13872496542762679066649),(1189,1135043453391888414),(1192,133603213631642),(1193,1425511),(1197,6863008486290155315225),(1203,139104396001450),(1205,139102985822269),(1206,139104597450972),(1213,12685009038),(1214,11585073225236054728730),(1216,11745411214),(1217,1134986277444886544),(1218,1693481561116835896),(1219,134702188167317),(1220,1080959577744744497),(1221,869298093920878737),(1222,1396207697464320022),(1223,138544975421470),(1224,138554908754137),(1225,121510599155912),(1227,13872496542762007986201),(1228,113643639274792352479641625),(1229,7158129430352400441490),(1231,8486326530506415587462),(1232,684627416971264024),(1233,9150454358654328242328),(1234,1094477526070542490),(1235,106115422830746),(1236,111829918476942290041921591),(1238,133605831188693),(1240,6715398548333900587023),(1241,1292581477406097430),(1242,1292586425544015904),(1243,9298239962829606625341),(1244,10551929440923711389721),(1246,1094498968359362743),(1247,27808651491856696322809878),(1249,693282995252667918627511648273),(1251,134156727935186),(1252,1292566082363932698),(1254,11806479192865420607517),(1255,2028466291749516060052333485178886),(1256,136905372786864),(1259,931027632500050764523907579929),(1262,12765709902292852490266),(1263,29319845736440270149648410),(1264,35063091961364546388115530),(1265,85772310036623),(1266,1080949679992332315),(1268,15167996043),(1272,1544765462205054998),(1273,102815746965565),(1275,16926990841650492131721238),(1280,869297544366366874),(1283,10551929453568162258970),(1284,26599578080272879938953242),(1287,2515308503280075497729613917339700),(1288,10588976081698453446681),(1290,16174669966),(1291,15906332826),(1295,16644243545),(1301,1032515441575152628765896966170),(1303,10551947485558790660121),(1304,2312442302471295245170064052396050),(1305,1139540462862344379),(1307,7545972555182002948031948809470034),(1311,1292583676697788442),(1315,1974448),(1317,1139544860908806301),(1318,12618009843415447429145),(1321,57128644878783260614418486),(1322,13318999627365622546498),(1324,849303339624973870246088081440),(1326,13651113095330674655303),(1328,7626953570371634206016490371997718),(1329,86749319432977109074837529),(1330,4021727996733640753158),(1332,132504104689824),(1336,136903694680181),(1337,12765709898993713274909),(1341,1085494519024451751),(1343,1139532215182966941),(1345,132504104689848),(1347,309514329630174497402702397472),(1349,1558357077675171922),(1350,129755929501835),(1353,1085473625686147217),(1355,131953610326070),(1358,132506721984657),(1359,15168258235),(1361,1067464172697141387),(1370,103366643654795),(1375,76473449966252761090031648),(1376,30225064158938620204695562),(1377,139104932995303),(1378,1121502422705299632),(1379,1044962122311057582),(1381,93696068076206599713513494),(1387,1121502421899804825),(1390,11806479192865622130720),(1391,11806479192865622065184),(1392,16980345019),(1394,1089974476467519658),(1396,842273746773524627),(1397,102816284008602),(1398,16980344989),(1399,133606166577322),(1401,616566985867709920896671506464),(1404,6493974576207536177288),(1405,139104597450940),(1406,106115422945456),(1408,19109721485375914416294164928141738016),(1415,1974417),(1416,11806479223652350337056),(1419,10551929453568162258958),(1422,1121502422705299616),(1429,1139547611231699156),(1430,1139543211440177346),(1431,16980517057),(1432,16980517040),(1433,122407096840658888262115334),(1434,1851594),(1435,122105197422654854925770786),(1438,12617969311018801094687),(1439,702630267789516861),(1440,12886081569),(1441,12987070831177165439005),(1442,16175087786),(1445,873801694353686703),(1447,139104865894587),(1450,1135043461848514738),(1451,36574286124867380446691360),(1452,12550815898),(1454,133606166544550),(1458,1139543759182545066),(1459,16980517039),(1460,16980394171),(1461,16980394159),(1462,102816082509966),(1463,837748703112208442),(1464,837755298839748666),(1465,1089950282312196193),(1466,1090003060883603553),(1468,1139547611231781052),(1469,124258371461295),(1472,1089954680358510679),(1474,16175087791),(1475,1121530463741853880),(1476,9298280542513844240568),(1478,1139516821147680944),(1484,139101174431919),(1485,1089973376754573478),(1486,15503081502),(1491,9150454358654328373400),(1493,792729752423243918),(1494,134156727894237),(1497,1540294300922478614),(1498,1540364119910842390),(1499,1134973634403524694),(1501,85772310077578),(1502,11812593830),(1503,128103306305670),(1505,1139543211641413819),(1509,106115422945455),(1511,103367400738063698075312153),(1512,1597627),(1514,133056746537130),(1519,102815746990234),(1521,1094478076094898346),(1523,103367622207080622914215958),(1525,101167351849095),(1527,103915594145931),(1528,102816284008587),(1530,15168053418),(1531,1040432681274720431),(1534,1135044011537268920),(1535,103366643802259),(1536,85765866643483),(1540,1139547611231748280),(1542,100065758928919),(1543,136354877866031),(1546,102264782405655),(1550,11437373169657520111647),(1552,133603280773303),(1561,56826413437437686773571754),(1562,1099011913835569335),(1564,130307631538351),(1568,222108865896524),(1575,1040432681274515591),(1576,837770698042949747),(1583,96768768688267),(1591,1121530463808970936),(1593,124258371362955),(1596,1974447),(1600,96768768655375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c428582e31689 0x1f5408e84dd0fa6 0xd2171c0250746 0xb8c03881f9040e) (w 0x11c406a44ef804a 0xb8c038811d09de 0xc3c2ad86f681ab 0x9448087d90612)) (q (w 0x125c1e987db0746 0x137406ac0d50a22 0xf4e125856c85c7 0xe8c3ea82e300e2) (w 0x35606a847d004a 0x13743e984710e15 0x941d187d5023a 0xb8c5a5807085c7))) (q (q (w 0x9606a80250f56 0x94171824b00e1 0x2b1a012c3a30faa 0x9408e87d308e2) (w 0x155c3a784dd0aae 0xa9c185832e81ab 0x941d1818a823b 0x14e44d4402581aa)) (q (w 0x177407b8b3d0982 0x18cc33888b50c6e 0x19fc4eb40d58792 0xa0c4a2418b8bde) (w 0x2b408481dd0032 0xb8e0ba810b064e 0x27a21d1c9cf0801 0x12b45f1866508e6)))) (q (q (q (w 0xc440fc81c70392 0x5cc03f897a89df 0xa9c4e685ef102e 0xb94390817f0542) (w 0x1e84277880d0252 0x13be18787010612 0x80427789a517a9 0xefa277c1c9041e)) (q (w 0xefe27781c70f7e 0xefc06889e90cc9 0x2f8c0e48473038e 0x51c33243bf89de) (w 0x7ac1df4147828a 0xefe27781eb05d6 0x26442544ef9082 0x13bc1338665077e))) (q (q (w 0xc8a1dfc3bf054a 0x206c19142e385c6 0x1214034866489df 0x1992285c3bf046a) (w 0xbc428581c717de 0x21fa178c3bf019a 0x1aec3d087210312 0x1fc0468237048e)) (q (w 0xa7411a822f08fe 0x38c3df82f305e2 0x1a423f408d877e 0xbbc034c29d046a) (w 0xefc3df808d05d6 0x6ac38c408d83f2 0x1dea178c647080a 0x1e2a1dfc78f0562))))) (q (q (q (q (w 0x1e6a23fc7e3027e 0x229c58e4007800e 0xc24619450b858e 0x14ae5e5824703d6) (w 0x101429cc8b10981 0x15461c78c728a7b 0x2c5a068c0d113c5 0x122247c0f7091e)) (q (w 0x2ff4255835706fe 0x2dec3a6404984d2 0xd5e1a1847509ba 0xa741ab890f0145) (w 0x212a051c267002a 0xa6c0518beb053a 0x1f6042807c86af 0x22a41058067034d))) (q (q (w 0x19e188837d171a 0x124c5fe847316d1 0xec14e826906fe 0x20521bec0a30536) (w 0xdf42a684a9094e 0x1a1bec29b06ae 0xdac36c871b030a 0x5e402a815d000f)) (q (w 0xdae385881482bb 0x129e134847306ae 0x2b842b28a7f0291 0x1f3c2d687dc8953) (w 0x22540b844ab8fe2 0x9ca2a6c7170fb6 0x26222abc54d0b5a 0xbcc10688e7014a)))) (q (q (q (w 0xbbc29882070352 0xac2ab812917be 0x9a412d84ab0176 0x5c26d81be8057) (w 0x2fac07184650056 0x3ec038815d005a 0x128c0f984a90536 0x129c24a849308da)) (q (w 0xa74133835706fa 0x5e051803b001a 0x1e8c015c4d50f2d 0xe345968468805b) (w 0x259c26284bb08e6 0x5c008826903fa 0x7c45a240118536 0x44039803b88e6))) (q (q (w 0x4600b829b04d2 0x122039c1bf0fdd 0x4414d8097120e 0xc92008c01703ee) (w 0x1c6a051c7a1136e 0x2cfc3cd40a5931e 0x83600180fc83e3 0xa7400b800911b6)) (q (w 0xb941cc429b84ce 0x83214dc0170536 0x5c004829b0022 0x6a4053401184ce) (w 0xc5df80e100ee 0x7f41c340178012 0x836137807083fb 0x3840d34017802e)))))) (q (q (q (q (q (w 0x122c0fe426f8a16 0x1f520fec2a31712 0x1c8438086df145e 0x17bc40b84db08ca) (w 0xa9c19380e10537 0x1c427e81d303fa 0x7f6001805504de 0x9a40fe808f002d)) (q (w 0x82c32b40178022 0x1de03b80aa83fb 0x3140e9829b064d 0x2ac04780768157) (w 0x1c40d484fd03fa 0x2ff410c82a701c2 0x5e1348003002e 0x241c11a82990091))) (q (q (w 0x5e00b81f7012e 0x5c13485e50075 0x73405d88a2802f 0x59c00b82a300e2) (w 0x9a416380110a6a 0x1f7201dc52b04ce 0x1b643e7807d0e52 0x94c05d871b0fe2)) (q (w 0x2a0c57e815d00e2 0x9a42958003143e 0x13b43ee40498076 0x1fd436c87cf01d6) (w 0x2ec3f9871b0fe2 0x12415380710006 0xee29582690076 0x12613482c7169d)))) (q (q (q (w 0x12457e825300cd 0xee01d852b0006 0x1602024c1f90971 0x2d5a01dc03b0612) (w 0x10845cc82a70a22 0x10fc5cc82c5143e 0x133418b855f0ac6 0x8c404a884c80cf)) (q (w 0x91c26982051016 0x1abc3f3407780ce 0x11ac32488490e4a 0x5e401d878f00fb) (w 0x1f6421f86e3118e 0x1dc2b18a1f00ce 0x19e5cc82c5062e 0x1f203bc1710e49))) (q (q (w 0x68437187d9143e 0x1f9c22282d902f2 0x19c409803b0f1e 0xedc1e185fa80fb) (w 0x26fc1f2822106e2 0xa8402787d901c6 0x69c12d82c502ca 0x11143e387fd032a)) (q (w 0x204c3f3807d0e0a 0x5e401d878f00ce 0x98a047c7250d7e 0x220406183dd09f2) (w 0x2ee17e84450482 0x23c0d28141143e 0x1f4382828902f2 0x1e3c03388130fce))))) (q (q (q (q (w 0x48450f408f8076 0x2d0c05d841c8187 0x204c17e82890186 0xec3c78705026a) (w 0x2ec0c087248177 0x1f9c03e8705011e 0x934029407d80ce 0x5840bc82c5066a)) (q (w 0x14e038817905b2 0x1e02047c2d900e1 0x2ee01d807d0826 0xf2c0dc858f01b5) (w 0x270c084851b0a3a 0x1b3460a89970a0e 0x4ac0d082a70d52 0x1e1c0a8808f0602))) (q (q (w 0x22ec32485990e5a 0x18fc3c086431056 0x14c3c8844508d6 0x28bc366408f80e2) (w 0x28ac04b88448187 0x214419782f312f6 0xf243c680c3058a 0x23c377813114e6)) (q (w 0x2124320877f048e 0x18fc44887810c92 0x1e4422280bb08d6 0x1c4033807d00a6) (w 0x7bc118408f8076 0x23c38740bb848e 0x246c4da408f8076 0xcbc0ec82c510c6)))) (q (q (q (w 0xebc25e891f08e6 0x1fc12381c9045a 0x1232061c247177a 0x2ec03e80c3075e) (w 0xef4491880c8187 0xa9c4c1815b1056 0xc0409581a10b52 0x30c222891d0106)) (q (w 0x91c03e80670076 0x30a01dc0bb00fe 0x23c01d82d90a62 0xee038806700a6) (w 0x1f8a029c2470b8d 0x19e3f084d918f2 0xee10a803b00a6 0x14e12385491589))) (q (q (w 0x1c643e687550dad 0xee029803a80fb 0x91c3f785c704ad 0x91c279403b8076) (w 0x83401d84c90076 0x17943c5403b83aa 0x20e076840480a7 0x44151408f882a)) (q (w 0x33410082028023 0x11d41a289bc8177 0xa7a061c203002a 0x214c03840118022) (w 0x4860a7862a819b 0x30a0a0c17b04c1 0x14cc024406d80da 0x30e0d88ac08093))))))) (q (q (q (q (q (q (w 0x44a0a7c47703bd 0xba4034411381ce 0x576103854480d3 0x2eaa060c33d0181) (w 0x207c0b941678492 0x2c5a0bdc0850476 0x100a0cac14300b2 0x104c5ab41a994b2)) (q (w 0x6e618885608363 0x45613c81d70229 0x16d20e9c2371901 0x1b620ebc2390502) (w 0x21920efc16105ce 0x1de20fbc2f907fe 0x1fd440986e51292 0x6860d082d883fb))) (q (q (w 0xa84100c00305a5 0xd2101c03b1196 0x9dc05f420d83de 0x8b600180548433) (w 0x202a11cc3bf0ec1 0x8ee3b987a10562 0x5e409582d90459 0x22c1078360845b)) (q (w 0x98e1588adc84c3 0x9be3cd82f907f1 0x9de372818b1019 0x29ea13cc4e50469) (w 0x7ec13c42998456 0x2fdc0e480f910d6 0x25b43d3429b91f2 0x9214ec43f088a)))) (q (q (q (w 0x15ba121c2430076 0xc9419181db0502 0xb6c02f80c2858b 0xb04392405f85ba) (w 0xdc42dd40c38d8a 0x2440228af8858f 0xb6e1e481f48123 0x912172c2d10669)) (q (w 0x30040b5424589b2 0xb9e51f817082d7 0x5fc2e742e98792 0x62a0bbc17d02ee) (w 0x1a544be417d8836 0x15dc2d385e10982 0x25ac4d442fd8b52 0xcd633785e112fa))) (q (q (w 0xd16390817f0e01 0x313a1abc18d07c5 0xb1c23543618592 0x17bc31f83250646) (w 0xbdc2d388170b3e 0x2f400f858686fb 0x10e42e18057013e 0xf442d0863502b2)) (q (w 0xdf40ce855d01c6 0x1fcc22382f7026a 0x1ff43a087c50fce 0x1e3c01d87a5042a) (w 0x281c12140578e0a 0x1e3c09780570eee 0x50437140578e0a 0x1e3c02b87d90006))))) (q (q (q (q (w 0x7e40e140578e0a 0x100a097c3fb013f 0x4d645d814d1596 0x5063b680310e35) (w 0x1d5a0e1c0350005 0xdd425b438780fe 0x14942a18102871b 0xf2406a83de8733)) (q (w 0xefe01d800681ab 0x13f21eec13f0879 0x7fc11943f98076 0x8ce0e382270132) (w 0x1c21ffc03b1142 0x131a1ffc3ff07f2 0x114169441d8132 0x108601d803f0546))) (q (q (w 0x1c8c3eb85170dc1 0x11d62098400887b 0x1c82246c03b1681 0xda2249c6bb010a) (w 0x1b8224ac367096a 0x16b440787230986 0x130c36b44a78a9a 0x129c38c87cd0fce)) (q (w 0x1a0c177825b0252 0x13cc5a782d3040e 0x1ca439044a78076 0x124c36f87d51012) (w 0x1c4253892f09b6 0x1c6a249c003143e 0x1f743f887cf018e 0xb4c15140c78d6a)))) (q (q (q (w 0x12c424942d38076 0x38c01984950766 0xffc50f80c705a6 0x1c424680090016) (w 0xd9c5ae841d0006 0xce1b4846d039a 0x96c28083c908c9 0xbac094843d0226)) (q (w 0xc3c5ef88171252 0x7cc19380ab0bde 0x4425182a71312 0x2d741b4846d0066) (w 0xec0e68367086e 0x1234004800b07fe 0x4620e800300e2 0x522019c47306d5))) (q (q (w 0x9a46108b59061e 0xce00580090066 0xe2008c41d0022 0x1c92055c03b0402) (w 0x203c3f386e3179e 0x141c04040c78fb2 0x22ec0c540818792 0xc1c14683cf0102)) (q (w 0xffc0c983bf143e 0x205460780090016 0x20600180ab00e2 0x2f9c12d85190c55) (w 0x1f8c39085ad0582 0x202440586df0faa 0x287c5ae84db161e 0xda4210846d01c6)))))) (q (q (q (q (q (w 0x2040e6836702da 0x2400583ff00e2 0xc12040c0110126 0x440408093838e) (w 0x67c4c3854a8103 0x10ba055c1250246 0x114055842b0852 0x3400484eb0022)) (q (w 0x20416480fb0542 0x2eec1878580801b 0x11600482a516b2 0x1c8403980eb0b59) (w 0x1f8c36f88090faa 0x11412d826909b6 0x10dc1b484a308da 0x340408033039a))) (q (q (w 0x36008809300e2 0x1b7a008c2330005 0xce390847f0a2e 0x1e24022c4a3086d) (w 0x20626d84dd0f16 0x24e1b381cd16b9 0x26ca055c2330629 0x1b7c01983c901d6)) (q (w 0x1cc40487e30e42 0x2c1ff80110156 0x3412180930012 0x20644114045808a) (w 0x46c4dc409395ba 0x1f82055c6e50e4e 0x192c07dc71f07c6 0xffc022808109ba)))) (q (q (q (w 0x1c400680090016 0x2e400883bf0466 0x4411988148023 0x34c4a84011808a) (w 0x11613489bd07aa 0x9c2040c38f1519 0x72a069c009012e 0x14440d8411383f2)) (q (w 0x22ec2fb886c8237 0xebc11841238c56 0x4962388aef17ea 0x1fb20b6c88915b9) (w 0x1094311405b80b6 0x1d5c08e81a68317 0x1b8208ec179020a 0x202412a811d0006))) (q (q (w 0x96c01d8775016a 0x1d6c39186bd010a 0x136c5348808816b 0x26a05ac75b016a) (w 0x113c3f2411d834a 0x3a414985db0af6 0x94c4e88802833f 0x1d6c26d84dd1012)) (q (w 0x1c0c0cf82b7101e 0x474370809b0346 0x96c01d8775016a 0xc2c017409b8e46) (w 0xadc0c587f0805f 0x13142518811101e 0xbc19684dd1006 0x96427984970e46))))) (q (q (q (q (w 0x1b8401d8775153a 0x3940d380b58fca 0x1f5a08ec75b0006 0x204416b819f9702) (w 0x18fc500815f1786 0x1fc40428873102e 0x1dd40bc811d0e46 0x1af43f286e10076)) (q (w 0x26c00180e5016a 0xc2c2ec40858eb6 0x882042c08501ca 0xec3ba80e9033e) (w 0x1c8c3f887e50dc2 0x21600180850e06 0x1d6c26d8b0f1011 0x2e0403284888137))) (q (q (w 0x136c40480030fae 0x1f943f8809b0d7a 0x1d6c39180850f1a 0x43405980da80cb) (w 0x53c1bc851b0216 0x62c29f858d139a 0x203c14081d70582 0x8dc59889d11022)) (q (w 0x1f943ad87fb0e7e 0x16642fb847d09c2 0x20ac32088d10c92 0x1e8c0cd846b0c86) (w 0x154c408408580ca 0x31bc43e84bf0a22 0xb0440784a302a6 0x23440428327054e)))) (q (q (q (w 0x11ac32486410bee 0x21603287a30336 0x214222887b1021 0x9cc3ad83cf0fca) (w 0x216370819f0eb6 0x21f44c8409b96e6 0x203c2518c6f08d2 0x1943d182a70582)) (q (w 0x2d63ad84dd1006 0x15041f38a5508dd 0x11ac2f2880f0a7e 0x17cc2fa882b110e) (w 0xeec0cf80b5124a 0x66c3fd87c1076e 0x1af403287a30dc2 0x200c04d8809010a))) (q (q (w 0x148205ac75b09ba 0x164433c80db044a 0x2cc29f86050c06 0x42c086880f07d2) (w 0xeec0cf85e508d6 0x6dc3fd87c1076e 0x17cc2ca882b0082 0x200c49285f5110e)) (q (w 0xaf40cd86bd09ba 0x21404d8809016a 0x1943d1875b0dc2 0xe82020c0030fe2) (w 0xadc14a4065884a 0x20e20d8082810b 0xa8204dc24b0081 0x2e1440440b58592)))))))) (q (q (q (q (q (q (q (w 0x11cc020880309b2 0x436291823081cb 0x2dd208ec1ef0081 0x8bc08680950532) (w 0x394020811d0462 0x26e04d80e58fe2 0x1fc45b982490081 0x106072809b1012)) (q (w 0x2d2a04dc1c915d1 0x18bc4ee40e5861a 0x81c175411d95be 0x9e20a7c1c9045e) (w 0x7e40e4879504ce 0x53e0fc814f0076 0xec48380971141 0x1e641e4850282a7))) (q (q (w 0x1aac47981830082 0x108c124820b070a 0x4820c1c71100fe 0xb63cc802d027e) (w 0x3e43cb81830d9d 0x724483822f02a6 0x232c01d814f0ef6 0x54e20a879a8243)) (q (w 0xffa090c1ef0241 0x2609080090016 0x1fc38880eb0059 0x1e5c3bd81c91302) (w 0x1e5c0a9803b029e 0xf240f4402d8076 0x12bc23687110f32 0x7245cd824b0592)))) (q (q (q (w 0x104004825b0ef6 0x1e5c01d8749029e 0xec3a4802d0d9e 0xec3a481c9177a) (w 0x8bc01b8274805b 0x23ca01bc1c90076 0x11c401b81ff0416 0xec3a4802d0012)) (q (w 0x138426d83770013 0xde0ca8170805b 0x1b22090c4d90dbd 0x14bc49d414f89b6) (w 0x2d7402041538812 0x110422188d68307 0x9e01386d88317 0x2a4c4c5814f0dbd))) (q (q (w 0x6561fe8040829f 0x4a412d80310e29 0xa9c0f5822905d6 0x39401d876702f2) (w 0xec012832f0666 0x2d92072c247061a 0x2e9a0cdc03b03e6 0xec43a81ff0a4a)) (q (w 0x5744d1419f861a 0x576186803b0666 0x28cc045820b174d 0xa0d1c30d0076) (w 0x57c0d340e581ca 0x5745c682530346 0x66c072819f134e 0x34402580a88347))))) (q (q (q (q (w 0x844195835502de 0x22c0af81a716f2 0x5740d189a705a2 0x66c072819f05d6) (w 0x1c2054c03b061a 0x3b45da40d18326 0xbf40b840e58db2 0x57e21f833482bb)) (q (w 0x25ec10783af11d5 0xc943d2416f895a 0x96c17582f30612 0x205c2bb85ef052e) (w 0x5bc33441938b52 0x25ec04cc0970132 0x136450a880a8337 0x2640cfc907100a))) (q (q (w 0x66e0cd82288133 0x1ddc0dd819300ed 0x266c11b81290132 0x1de3e3819b02de) (w 0x1dc11382cb0469 0x3dc3ec407782de 0x67c3bb407780ee 0x1e9435f818900ee)) (q (w 0x9e4115852d0492 0x1f1c0b7819b1336 0x7bc09240778e4a 0x1bc408c87988133) (w 0x5be63c8376824b 0x105436780030132 0x1e6c3cb8763024a 0x1c463c87a08133)))) (q (q (q (w 0x1c4404c84fd005a 0xe6400182cc805b 0x157c10584d71696 0x2a41a383110372) (w 0x49601386ce8133 0x2b5a0c4c22d02c1 0x13c44cb4193849a 0x146431586890a0e)) (q (w 0xb720cdc04104d2 0x17a0cfc13f05f2 0x17e0ed825d0552 0x1020d1c8f30081) (w 0x11c402041b18a1a 0x6e64348040836f 0x1020e5c5050081 0x9a402041d78a4a))) (q (q (w 0x83e29380408403 0x11ca108c26b0081 0x20cc020422b89ee 0x9364d680408467) (w 0x102129c3f10081 0x13dc5a740cb8196 0x9a65aa804084cf 0x10201cc0390081)) (q (w 0x2de4020426b97c6 0x9ce61a804084e3 0x10213acc090081 0x308402042799126) (w 0x22e0458040851b 0x10214cc8e10081 0x28ac020425184a2 0xb2e2138040854b)))))) (q (q (q (q (q (w 0x102064c0c90081 0x6bc02041d983b2 0xb4627b8ae4835f 0x10203ac0750081) (w 0x169402040ef81de 0xbf627b8b8885a7 0x1020ccc4f70331 0x114c0204305938e)) (q (w 0x1ae0358040860f 0x102030c0610081 0xfbc020430d87ae 0xcae27b8478862b) (w 0x102196c9a50081 0x2cac020411f823e 0xcd65d680408667 0x1021aac4f717f9))) (q (q (w 0x254402043698712 0x1b603680408713 0x1021d9c4f716c9 0x7dc020426184c2) (w 0xe661cc804083ef 0x102063c4f7018d 0x13dc0724045808a 0xb6016804081cb)) (q (w 0x1e2a020c0990081 0x56c3fa4099885a 0x8dc16f864882b7 0x1f7216fc8e708d6) (w 0x233c32343298652 0xede22384130c12 0xeee4dc83c91421 0x1c321e7c0a90ef1)))) (q (q (q (w 0xf56365876d030e 0x1bb438681810ed9 0x117c16c876287af 0xf541eb81790006) (w 0x1dc426c877285b3 0x1240db877087ab 0x1dcc26d84d90e8a 0xf8e0db804887af)) (q (w 0x1c3a1f3c24b12a5 0x1e0c3c282ab0232 0xaae14480250dde 0x1c6a0f6c1ed18bd) (w 0x144c0fa416182c2 0x1e1407684c083eb 0x29c44d443e98eda 0xfc627e800887df))) (q (q (w 0x6a6313843f0351 0x3921f4c5dd07d1 0xff6314888708d6 0xe821ffc7510fe5) (w 0xfca20dc2b10826 0x15021f9c727014a 0x19220ec403117a 0x13fa032c7250186)) (q (w 0x204a061c823027e 0x13643f042cf859e 0x109e41287a48843 0x10a63b580c30ec1) (w 0x6c2042c0ed0109 0x3dc20f41b18a22 0xe34085417f82fe 0x1c21c6c3970212))))) (q (q (q (q (w 0x1c5429640b18162 0x3dc13e441f8e1e 0xabc437442b8f52 0x2f0c3c9442d80e2) (w 0x11ac21687c9087e 0xc368841505ae 0x1fc3be812916da 0xce42478857140e)) (q (w 0x21242fb87ad067a 0x14445d863f0c56 0xa028c7a901ee 0x1e4c37986d10342) (w 0x1440c68181030e 0x175c19340518f62 0xc2415941818562 0xcf419d83dc885b))) (q (q (w 0x146028871287bb 0x10be19e833b0869 0x1d2a21ac3dd0e25 0x83c2a5443789ba) (w 0x113e107835a887b 0x114e19e833908e9 0x117e3de84db0e95 0x13643dc446f80a2)) (q (w 0x1c4a028c0510f7a 0x23d421a44718856 0x1c4c21587ad0c4a 0x10ac47b8406886b) (w 0xcec38987ad0f52 0x140412d8aeb0252 0xcfc339805107c6 0x11bc21a877d067a)))) (q (q (q (w 0x144314847080a3 0x101e26483e080a3 0x10ae21788f708a5 0x49e0db812712cd) (w 0x49c3e4842b0f61 0x1eb42f287c50f52 0x105446f86d0824f 0x10d602887650812)) (q (w 0x12fc1c5813306b5 0x1a3c1078553080e 0x111421588910f8a 0x1eb419b87b1085e) (w 0x10d41d144078a22 0x10ac31987c5116a 0x1f2420387b1085e 0x1ed41a5833916ce))) (q (q (w 0xd2400280010e62 0x1ee421b87a90f5a 0xeb44c04001824e 0x6dc0e484fb166a) (w 0x136426d87b90e96 0x43de80510eca 0x23e4234845e8003 0x10543e286d10592)) (q (w 0x100422980e30812 0xcf419c87a904fa 0xc82002c0510eca 0x8ac5c2412785ee) (w 0x1d2c26c87bd0002 0x1213ec7b909ba 0xf74190c633116a 0x1eb413e87b10e26))))))) (q (q (q (q (q (q (w 0x2b0c3de43498efa 0xbb21a5c27d09b6 0xc4c09482ed956a 0xedc20986f306f6) (w 0xcec19c834b0f8a 0x1c4c0c6833d066e 0x1eb43d8803b0f26 0x1ea40288765001a)) (q (w 0x10ba19bc0010692 0x1eb419b87c90642 0x12190c27d0f62 0x96c28086730c52) (w 0x1ec4000833d067e 0x74c0ba400184fa 0x74e2fb8849064e 0xa9c0e9862b0009))) (q (q (w 0x44658bf701c6 0xec3c98713031a 0x1443b281c90f62 0x613e83210e96) (w 0x163fa80a90f35 0xd4c12982110029 0x87c0eb87a4802b 0xf0c221829d0f4e)) (q (w 0x11ac16b836d0902 0x105445c802b0806 0x20ac45a863f0f2e 0x208c1bb85a9102e) (w 0x43cf8799027e 0x9f6187826a80a3 0x27ca14ec08d0f15 0xa7c151832500d2)))) (q (q (q (w 0x13d440b82a70bde 0x8bc03f823702e6 0x85400481f91096 0xe1a004c1c9121e) (w 0xc0411886d7054e 0x4fc1a881ef0342 0x432034c25d02ba 0x5c214fc1b703de)) (q (w 0x16410c43019392 0x281c58b8297183a 0x86600088490bba 0xddc17a8a8705fd) (w 0xa8c0f342ff851e 0x256c36642a381c6 0x19242fb8a87064e 0xf8c038432185ae))) (q (q (w 0x1b7c26c84db0dba 0x95e20d8256866f 0x20343f783310359 0xac409782570bea) (w 0x283a0d6c02506ee 0x95e00084430882 0x95a19cc1b704d1 0x15040848373050e)) (q (w 0x1fd40ad81fd08d6 0x56e29b81050ffe 0x201a0c7c18f0de9 0x7f610a84dd0192) (w 0x17bc0a68c1d0049 0xcee111821d064e 0x157a0e2c0f7038a 0x264c267431b8636))))) (q (q (q (q (w 0xa6443a839906fe 0x9d60eb826104ea 0x1f8426c844d0419 0x7bc10581a2867b) (w 0xc3c18341a3853e 0x1c463c81be853f 0x1f4a0dfc4dd09b2 0x6fe0df805b80b6)) (q (w 0x2db20c9c1a50325 0x2c5c503807f0252 0xfec59b8070834b 0x26dc445433f864e) (w 0xd164068721068a 0x84a00bc0170515 0x5641408213873e 0x26dc39e83450693))) (q (q (w 0x76c2d388d10b3e 0x28c380880d139a 0x1c840b988170bde 0x15c46204173863a) (w 0x2f400f839500ba 0x5c4539843b0ab2 0x17c440b889111a2 0x7e000844b0bde)) (q (w 0x29cc21d80bd14c9 0x1a3c1a4405d8896 0x17431b88910b46 0x2cc1cd405d8896) (w 0x22440ac81570876 0x156434c868f0b46 0x156202ec44b00ba 0x23440ac82810426)))) (q (q (q (w 0x1740b885a70b3e 0x24fc0388089010e 0x273405181db046e 0x112c0b9807f003e) (w 0xc7439e880d136e 0x7e3f187010e42 0x14fa02ec8390c11 0x225c09340879076)) (q (w 0x221c1e8408982aa 0xc1c3c540a388d6 0x4c00582f305f2 0xbb2059c03b0f42) (w 0x5140cb40bd861e 0x3e00780130016 0x7a009c8170aa9 0x126200fc72113ca))) (q (q (w 0x1504221844104f6 0xcc416e86090a7e 0x20044cf829d0faa 0x177c40587e30e7a) (w 0x221c2f9882b0bde 0xa8415383230bea 0x1c8401d87a1031a 0x2c10180010fde)) (q (w 0x2d2005c0f90422 0x26da05ac0f90422 0xec3d0880d0166 0x3e410882a08167) (w 0xc6c21f811a824f 0x1f5426682a70ac6 0x1c8401d87a1031a 0xbcc059880b0fde)))))) (q (q (q (q (q (w 0x2ce09380b50016 0x2cc04c808d0005 0x2e01d80b50016 0x1f5403980eb0441) (w 0x1f8c38086df0fde 0x95a04cc00b0e42 0x265c342854106de 0x20ac3fc880b0582)) (q (w 0x18fc16b846b0b52 0x6343ea8517102e 0x3c3c582b904c2 0x11ac16b843f101a) (w 0x145c40b85ef0c7e 0x1b7c04c87d500e6 0xec3d0818d0016 0x2e3f787210fc6))) (q (q (w 0x10fc22282611019 0x9ec12b400f8fc6 0x18fc29f846b05ae 0x16a440b836d1056) (w 0x2665038a090062 0x1fe43d0823b031a 0x95a059c80b0ee6 0x11ac16b827b06e6)) (q (w 0x20ac31f853f0a82 0x5c44fb85a9102e 0x46e0008458816b 0xd3a093c0010bfd) (w 0x430141458002 0x55e00088d682ab 0x159a0acc0010c09 0x414241738002)))) (q (q (q (w 0x65e0008b32831b 0x87a0edc0011601 0x410442038002 0x50e00081428413) (w 0x12da05fc001017d 0x417142138002 0x8ee0008586843f 0xdf2140c001058d)) (q (w 0x401b42858002 0x62e000818a806f 0x102000c0010719 0x75c231824d062a) (w 0x1e82126c3110116 0xb1e3df80a907f6 0xa9c16381af0665 0x17dc126845d04a2))) (q (q (w 0x22c21f846b0c92 0x22e3df880d0622 0xc141e08a8b153d 0x154c25f8116849b) (w 0x183c1268511041e 0x22442228815035e 0xb5c32088d10c7e 0x69439041178116)) (q (w 0xb5c32488490faa 0x45c04687730116 0xfe0e8803e8117 0x90a046c2d50485) (w 0xec1f84117825a 0x5860ef8160825b 0x5da0e8c1df0921 0x3943e7417782d6))))) (q (q (q (q (w 0x1fbc42a81da81cb 0x11f43ea87e30e7a 0x77c0a380bc83bf 0x205ec00d0f7e) (w 0x5cc0ab4147856e 0x55e149851504be 0x154404b89070455 0x1b415041df83f6)) (q (w 0xba201cc2010072 0x1c1c3f4891d0262 0x7ee1588a6080db 0xda126c24b13a1) (w 0x42c0568405003a 0x176c2cb857b0c52 0x50a00ec0e90d36 0x16408580ad0032))) (q (q (w 0x642218212806f 0x42c084846b06ea 0x1642ed8597110e 0x61c3ab829313ee) (w 0x4f400040ad81d2 0x5c4439846b0032 0x165c2bd88870216 0x277a0a1c0e9030e)) (q (w 0x99409e844309f2 0x16342e68173028a 0x2dc1f580db0b16 0x42c08483790036) (w 0x2fa05bc27b030e 0x84221837302ae 0x5c4439846b027a 0x164c2cc88170c92)))) (q (q (q (w 0x150414a827b016e 0x50c34385db1292 0x10940c380e9015a 0xa7410e80708043) (w 0x17d44118175064e 0x61c2c98597102e 0x205bc03b0f42 0x1f5431387290032)) (q (w 0x2dc085873d0ff2 0x1c8409e8425030e 0x640d780448033 0x1c8409f847f053a) (w 0x110c22080f28033 0x18fc193846b03ba 0xdd440b82830bde 0x42400c817109de))) (q (q (w 0x1c840c380b70216 0x6601d87a1084a 0x59a05bc24f05c9 0x5e402a80bf812a) (w 0x96452340e9820a 0x41400380550e42 0x61c074807109b6 0x3ce0db827881d3)) (q (w 0x41621f85630149 0x55e0ff820705dd 0x8bc15381bb0521 0xb8417981e5065e) (w 0x9742ed85e712fa 0x9241238b4082cf 0xe9c1248090830f 0xc0bc80c51682))))))))) (q (q (q (q (q (q (q (q (w 0x97422284608123 0xc6436686e5027e 0xaca062c2f30616 0x88c03841af8616) (w 0x79604a850e83bb 0x29a109c4db00e2 0x8c060404b8096 0x3dc29e8b3d06da)) (q (w 0x18a4018860700b2 0x16612e869b0bb6 0x78c0c584830b79 0x18242a083750036) (w 0x18fc33f810b010a 0x18ac45d85990bba 0x21615b80ed0106 0x1b943ed80eb00d9))) (q (q (w 0x84c34e406d8e4e 0x287a053c6d9077a 0x64405380730172 0x81413541e38db2) (w 0xcd4188855f0082 0x18d407183d08083 0x4fc1ef82f907ca 0x28403c869c8427)) (q (w 0x18dc2fb8327046e 0x4a424d843900fe 0x152c5df82a716b2 0x49436286d70a8e) (w 0x4400b803b0d9e 0x6d45ac40798da6 0x144444f86c301c2 0x84c0e0801700f2)))) (q (q (q (w 0xec00881250d9e 0x153c3698a1f0812 0xf240f186d9088a 0x1e636286d70daa) (w 0x55c50b84f300e5 0xf940e08129014e 0x111436a83c905ce 0x1e40f381e30db2)) (q (w 0x49203cc6c50dae 0x1b6403c80a18312 0x29e0d1807080f3 0x2bcc03981b589b6) (w 0x111401d81bf0d9e 0x1e40f186d90dae 0x138c1044213943e 0x169c1c888d1031a))) (q (q (w 0x1b140f38857137e 0x1b54208840b0db6 0x246c10986cb088a 0x1e40f186d70db2) (w 0x1140db81be831b 0x16c1f384a4837f 0xcdc0f1ca1f0946 0x54c166854b041e)) (q (w 0x7040df86d50da6 0x287c20486d9031a 0x32402d420980f2 0x1c426d84dd00e6) (w 0x1b4c104852d0193 0x6340e081bf143e 0x1b6405086d900f2 0x28605086d880f3))))) (q (q (q (q (w 0x90c2b281171119 0x5840958054831b 0x9840eb8040837f 0x5c20e0c2430083) (w 0x17c42d38323020e 0xa7c0e7830306d2 0x1eac07387170022 0x2d64094803b0f2e)) (q (w 0x64412180250402 0x10543e68a1f0382 0x440c6410780f2 0x8ac59a418d804a) (w 0x2eec4bd809b075e 0x7ac5f882eb0292 0x26e1218b59004a 0x1cc48081e10d61))) (q (q (w 0x1c426d84dd02f6 0x45c0e783030136 0x64400b8b590252 0x1e5c0088717031a) (w 0x9412187ab0076 0x1e450f841501d2 0x2b740c7845a8137 0xae42ba8639057a)) (q (w 0xe4c2f78159024e 0x30c41183e5102e 0x1ce43cd800701d6 0xfba061c71b0fd6) (w 0x5042d382a70cde 0x1c6c09f87cf1046 0xec0df876d04ba 0x106450f84090186)))) (q (q (q (w 0x3ac3ee83c9081e 0x26c3e780790e36 0x23741ac88f8824f 0x136c26c807100b6) (w 0x1ecc18880b90fde 0x24741734141943e 0x5c5ac8129015e 0xec00880070282)) (q (w 0x1f741e487b3143e 0x1f3c03c871b01d6 0x50604d81270f0a 0xbcc187830903a1) (w 0x5ee38d81f305a2 0x4e03880130349 0x26c093817b0f09 0x6fc003409b8282))) (q (q (w 0x1ac15383cc824f 0x28c40cf41418532 0xf2c0a087f515ba 0xec3cd80c30572) (w 0x169c2f087eb0512 0x3ac41188170bde 0x1c6c3c287dd0f9e 0x50413787f48187)) (q (w 0x208c40b85ef027e 0x1e143ee87cf01d6 0x91c0d1820c8283 0x30c3b681410192) (w 0x1f3c20c840f0e36 0x287c2048079020e 0x169a061c1270136 0x24740f889b9054a)))))) (q (q (q (q (q (w 0x804196827d0252 0x1fd43ee87cf0076 0x1c40d1805a8193 0x16e04d84db09b2) (w 0x54c166843d03c5 0x7cc06487cf0f66 0x1c6c06184090082 0x16c0398079020e)) (q (w 0x14220a0c09b143e 0x2a0c1758129054e 0x1cc0a08309134e 0x7cc064876d00b6) (w 0x41c38d87cf00f2 0x287c04d80c30082 0xe5c08d4041824e 0x1ce26887e680b7))) (q (q (w 0x45c3d5831305d9 0x2edc2b540798486 0x144457d409b8fb6 0x111c0808b5705e6) (w 0x26c00680790dee 0xe843ea82430f9a 0x1f3c01d87970582 0x96c04e40798fb2)) (q (w 0xffc38288831496 0xe742138129087e 0x21244dc866f0c4e 0x1c94315862501d6) (w 0xec3f987e7018e 0x6a204dc04100f2 0x166410f409d8792 0x1f8a061c5f71092)))) (q (q (q (w 0xe84064c09d157e 0x46e09681078582 0x1c44028c0510ef5 0xec08d8107024f) (w 0x13b445d8276820f 0x46e160804109a2 0x1fa40a0c2f90dd5 0xb041d0811b0f06)) (q (w 0x4b402841538082 0x10408381530e22 0x2afc38840518076 0x50439341078076) (w 0x1941608721020e 0x3ac01d8c150e22 0x10403c809b00a2 0x1f8c0208abe80a3))) (q (q (w 0x10416083a1013a 0x8ac29d8376820f 0x41c1fc812d00e2 0x26c02080790076) (w 0xdc4dc410780a2 0x1a24424859900fa 0x1c643f48999044a 0xb041d0811b0e6e)) (q (w 0xfd43d3411b8082 0xec083811b0f32 0xb5404d804100f2 0x2945ab405180a2) (w 0x1c841608abf1296 0x144075871100ca 0x26c02080790076 0x4f4061862a80a3))))) (q (q (q (q (w 0x3ac1dd82c10806 0x1f7438d879b0792 0x26c02887390fd6 0x14602080790076) (w 0x2a412d83d90159 0x208c094878f1106 0x212438283ff140e 0x3b431581190c4e)) (q (w 0x1d043bb80c70e4a 0x9402087e70ffa 0x324012406580a2 0xb5408d40798742) (w 0x10424f807902a6 0x1d8203cc1e7004a 0x189c09f8445079e 0xf64386876b0776))) (q (q (w 0x26e0f38025056e 0x11dc214872d0041 0xeec20e8433027e 0x2b61e48627073a) (w 0x176c1fe839700b1 0x1f7c3b587830982 0x134202cc0ad0e6e 0x1c3438c870f0a72)) (q (w 0xe74010405980b2 0x1e6439787630f3a 0x1ffc01040ad8e22 0xe7427687790e86) (w 0x281c01b8b168187 0x2d5c424859908aa 0x1fa44cc85130d12 0xde06187370ed6)))) (q (q (q (w 0x1c3438c894b05b5 0xb5405680a9006e 0x79c03c809b00b2 0x19402880250082) (w 0x212410f8004806f 0x18ac3c285ef0b26 0x7d409f813d026a 0xb6c0f382b701ca)) (q (w 0x1fcc3b683c90776 0x1ce43f587dd0e36 0x1440128041006e 0x18ac00283e8806f) (w 0xadc3ee8bb309da 0x614075803b05b2 0x3a438d87f3000e 0x16020803701ce))) (q (q (w 0xb5a01bc313060d 0x12cc084405182da 0x5140ac858d01b6 0x11ac1e183cb072e) (w 0x18fc1b684030572 0x1a142ca88b50bde 0x109c09f85a9102e 0x1e943a087fd0f1e)) (q (w 0x1f9c07582210076 0x115c1c440598e4a 0x164032c045001a 0x1c9407582210e0a) (w 0x49a02cc7e70fb2 0xec096871101d6 0x3ac00c40798486 0xb0455f40198e42))))))) (q (q (q (q (q (q (w 0xe8412180190137 0x26c3f140ad8582 0xb0402083a1015a 0x17dc41589d6815b) (w 0x30e16b86490c86 0x1040618a630155 0xfcc60a40ab8486 0x62063c24301d6)) (q (w 0xb041d082430156 0x1402c8079015a 0x8c00040198082 0x165409d807d080a) (w 0x4042778a631176 0x2b7417c85ef0be6 0x1c643c187e90fc6 0x31c00c87370fbe))) (q (q (w 0x1e416083a1015a 0x1402080590486 0x14441e082728003 0x111c0988b5713be) (w 0x1f6c17983828033 0x6437b8037060e 0x1e5c3e687170582 0x6602283470076)) (q (w 0x76203cc2c10335 0x1b9a03ec0790136 0x40411282f3060e 0x1e403e80a50e4e) (w 0x6402283470582 0x7e413e4019801a 0x641fc802d00e2 0x1402c803b0002)))) (q (q (q (w 0x261411940018082 0x22e42d4835d1056 0x66075813f1046 0xb043e780598e36) (w 0x1f7401d879b0fe6 0x208c1b188b880fb 0x1fb438d80eb027e 0x1e1403e80ab8f9e)) (q (w 0x1fcc16080050082 0x43ee803b0f36 0x1f403c871a80fb 0x1e6c3f987cf000a) (w 0x61df803b0002 0x201203cc1b70c75 0xd740dd84870306 0x1f609f8a09082e))) (q (q (w 0x1e3c07687e70e4a 0x9400280410eee 0x82056c001093e 0xaac38780c782a2) (w 0x3263b0872d0f0e 0x36e390847f0165 0x36c04d83a90e4d 0xc7401280c900a2)) (q (w 0x1654014814681b7 0x40409d8295011e 0x281c0a688bb0be6 0x298c0be8add05f2) (w 0x1e0c3f1809b0fd2 0x1cdc3ef87190ed6 0xe8400281e701b6 0x127c0208025015a))))) (q (q (q (q (w 0x251c2b140ad8002 0xffc03783190d7e 0xa9c31f846b087e 0x88403e88170e0a) (w 0x3b439287e71046 0x943bb87a50f1e 0x139c24084a080df 0x110c0aa82030cb2)) (q (w 0x100c23582d70786 0x20ac45a863f06da 0x4fc2d488170d0a 0x1dac3b0870d1046) (w 0x1f615b82c30ede 0x16a4342835f0ee1 0x1c34411813f0032 0x6603e876b0ec2))) (q (q (w 0x16a405a882b08f5 0x127206dc823027e 0x214072c481090e 0x2e74058871f042a) (w 0x1f406480db0e3a 0x51a042c0250032 0x42c14a846b0036 0x4ec2cc85dd0c7e)) (q (w 0x23c504862b1176 0x1e407287e08037 0x1c643c1801b06ba 0x6404287370fbe) (w 0x9402081e700fa 0xa1c1ba82568033 0x11ac16b847b132e 0x18fc33f81090216)))) (q (q (q (w 0x23c31588bb0b32 0x64037401b81da 0x2b400080050082 0xa5410d80708033) (w 0x17d42ed844907f6 0x1d043bb87250286 0x127c3e387e70ffa 0x26c061877880df)) (q (w 0x1f61d0876b0ee6 0x165444382d702b5 0x2162f985f51056 0x8843fb873b0041) (w 0x8603880b109ba 0x205c04d81a503b1 0x27c1fd85ef010a 0x6c1ae80790042))) (q (q (w 0x6c2042c2d5004a 0x1a2452689490782 0x7412d85190c56 0x1f8c04d87e9044a) (w 0x1f404287370e32 0x1040f3806f0742 0x6416a8025000a 0x1c200ec001093e)) (q (w 0x5a40dc406f8092 0x1e41b383ab0672 0xf3c3b1407d836e 0x96c4f8808e810b) (w 0x6dc03c826906ba 0x86204dc2b701da 0x23c03880230446 0x212445d81a5162e)))))) (q (q (q (q (q (w 0x1c9416b86490c7e 0x1e9407680a91026 0x23e16a80250eee 0xbc09482291361) (w 0x1bb44dc81750616 0x1c3432482211092 0x21416b83d703ce 0x9400280410ec6)) (q (w 0xbe00e80190002 0x1e7401680c70e21 0x27c29682b70e5e 0x3b416a80410042) (w 0xd7403c82b7004a 0xbc07682b70036 0x940028041011e 0x6e00e80190002))) (q (q (w 0x93c04a81af034d 0x1c428f87e28043 0x26c3f084dd09b2 0x1ebc01280050082) (w 0x2a4000876b0fce 0x6400e801b0f32 0x1e1402c80aa8033 0x1db415b80250fba)) (q (w 0x6dc0e2806e8037 0x1374009401d804a 0x9438d801d0fda 0x29a2009c76d0f66) (w 0x1c43f786170042 0x1f43f684dd09b2 0x1ecc009879b0152 0x6c02087f30eda)))) (q (q (q (w 0x1fcc3b682b701da 0x9400280410032 0x6607480138002 0x136403880b70fdd) (w 0x96c129401b89ba 0x1ec2ee835b0526 0xec4041804b0c56 0x1e41ae836706ca)) (q (w 0x15400d87ed036e 0x1ecc0bc800702c2 0x643f982b701da 0x4012801305b2) (w 0xbb2000c041000a 0x4a43668313001a 0x18ac42481711046 0x1b4c04e84d1093e))) (q (q (w 0x88436186d50dc6 0x1b7a002c0010082 0x80c24b84e710fa 0x100c23583c30886) (w 0x20ac45a863f06da 0x4fc2d488171172 0xda009c54f1046 0x1444043400d801a)) (q (w 0xbbc12d80ef0526 0xf6405a81291106 0x1b34189800d0d96 0x1b4c36d80050026) (w 0x1b0c36786d50dc6 0x402086d70442 0xa9c01c849e800b 0x65c162833f05e6))))) (q (q (q (q (w 0x4e401186cd02e6 0x5d44118405027a 0x22ec4688b1102e2 0x18fc32085f71092) (w 0x111416b86270c92 0x1b6c02080050dca 0x1b5437186d30d8e 0x1600086d70d9e)) (q (w 0x9044ef84670d85 0xf2402086cd027e 0x1b1413380010daa 0x2afc36f400d8002) (w 0xbdc05140198742 0x1b6c2b7401b888e 0x71c068401d8d8e 0x5cc02789a1039a))) (q (q (w 0xa8c1508211003a 0x1b1c15382bf0576 0x3c40f380e30dc6 0x436a86c501ea) (w 0x1040068019003b 0x3600086cf0dc6 0x144c0ed8a5d0c8d 0x24a445d84450792)) (q (w 0x1b0a00cc2d70c7e 0x14411286cd00ca 0x343728019003a 0x1b64013800503ce) (w 0x1b8c36a86c70082 0x436b86c50d9e 0x22d40fd8402800b 0x16a4006c82b0aee)))) (q (q (q (w 0x3540af85a6803b 0x79c42b813f0026 0x1b5402086d70d8a 0x1b6401d86cb0dc6) (w 0x400280a90d9a 0x15418c814e8027 0x14009817902c2 0x53c02a40138002)) (q (w 0x1b1c00c80c502f2 0x1b0c00986e50dc6 0x1b1402086d90232 0xec36586d70daa) (w 0x772010c001000a 0x4a4366821916da 0x208c202807f0046 0x212445d817502e2))) (q (q (w 0x9e16b86490c7e 0x4643618021045a 0x1b6436b86c503ce 0xec36580130dca) (w 0x436a8041000a 0xa9c11286f68003 0x5c5ac82a1022e 0x402080110f9e)) (q (w 0x1f6c3d58243004a 0x8c40668032800b 0xbcc11b807f15f6 0x2124191832702ea) (w 0x1fb2009c8750bee 0x4c324846b036e 0x10fc0818335054e 0x402081d704c2)))))))) (q (q (q (q (q (q (w 0xe3c00a835a8027 0xb4c30783430716 0x200ac011036e 0x7fc24240178bca) (w 0xad45fb80cf01fa 0xfd43c8402191f2 0x2b0c232402f8f06 0xde06b80528067)) (q (w 0x8403884db0066 0x90c07580010082 0x8ac5b581988067 0x136c01b40338066) (w 0x84251807108ca 0xd5412180eb0082 0x66201cc0010066 0xe411582fd170a))) (q (q (w 0x1f8a019c0010066 0x134448885e509d2 0x74c4c0862b00fe 0xa9c00080410392) (w 0x1d743594039825a 0x136c10b803708ca 0x104096803900e2 0xa9c12180eb0002)) (q (w 0xbd405c802e806f 0x1f845c2823c8097 0x12e0258784809f 0x35c3f0804f12a5) (w 0xcc01b822b0096 0x90c07580010082 0x5600a80008067 0x103201bcc7905e9)))) (q (q (q (w 0x10fc130880718f2 0x402082d708d6 0x1fb463c826c8097 0x208c41c804a809f) (w 0xdc027806701d6 0x192a025c243002a 0x1f843c4801306ae 0x1c41fc84dd0fda)) (q (w 0x90c07580150096 0x4f410f40138066 0x21242cc82af1372 0x1dec39687870bee) (w 0x134406b862b0ec2 0x17bc10f401581d6 0x53409d85970af6 0x97426089f70bb6))) (q (q (w 0x1e643b58783055e 0x3ac00a87370fbe 0xce4c681d2802b 0x1e2a025c1270f35) (w 0xe2c2274051836a 0xb4c03a80538c1e 0x156000830d036e 0xc8403882370419)) (q (w 0x1e0c3c4879109ba 0x92c17f40598f0a 0x10419e820d046e 0x137407d81fc80cb) (w 0x1640328071102a 0x3ac02a804b04ea 0x4c00a82cd061a 0x4e00080410486))))) (q (q (q (q (w 0x1200ac0bb01f9 0x82002c001031a 0x179405e40218072 0x3ac010807109b6) (w 0x1040968015000a 0x122002c0010022 0x14115836b0456 0xabc19d40058026)) (q (w 0x11943b987a10e52 0x5d200ac4db004a 0x2474036807f0086 0xb44179830f12f6) (w 0x303400081eb0766 0xcac0ff82d08043 0x4020801507da 0x8ac3854015859a))) (q (q (w 0x840388015102a 0x14009817b059a 0x5627488e6800b 0x1fba010c0050345) (w 0x136c2f284650116 0x4c020802100e2 0x7a010c001000a 0x13c48e82f3002a)) (q (w 0xa34030816f18f2 0x1140088347053e 0x1422008c0010082 0xf5c09482eb055e) (w 0x92c0ab820706ee 0x4401281eb006a 0x4601080050026 0xebc1d580ff007d)))) (q (q (q (w 0x12ec146811f009a 0x132c0f980470266 0x3ac11086ff0992 0x1f4c3dd87ed0fc2) (w 0x44038881509ba 0x1400980410042 0x8c11d40058002 0x1c8405c80a48023)) (q (w 0x403884db03b6 0x1c5c38c871b0e12 0xebc1f040138082 0x560e48c391302) (w 0xa52009c47d0026 0xc9c2608293022a 0x11142fb85dd0646 0x2934313839d0c56))) (q (q (w 0x4c38681e7055e 0x1c4438c871b0792 0x10438b871d0e12 0x2e143904013800a) (w 0x1c7c26e84d900e2 0x4e00280130456 0x2c200fc24b0419 0x1400981d918f2)) (q (w 0x14c0654005800e 0x4ac5b7400785a6 0x35c0ce87850f16 0x94268862b1092) (w 0x133408240138076 0xc5c009871b0c4e 0xec0f380250082 0x1a2009c0a9165e)))))) (q (q (q (q (w 0x11943c18071048e 0x2a400987190ed6 0x4e01d81e7165e 0x189a010c02f0f09) (w 0x82011c71b131e 0x8c06b89b901ba 0x104268862b1092 0x4c01d81e7004a)) (q (w 0x1a40174021800a 0x119403882470a5a 0x1ebc3ee876b0bca 0x10400980210e32) (w 0xec0f380250002 0xec1654013800a 0x24dc07940218002 0x100c1e081b70346))) (q (q (w 0x22e42d4835d116a 0x5c028813f1046 0xec0f380250082 0x6dc5e880068047) (w 0x762003c03b0002 0x1400380170046 0x119405340078026 0x1e0098007002e)) (q (w 0x2054009c2470419 0x95401d820c8047 0xe60ea8004805f 0xe4011c03b0045) (w 0x12003c007000a 0x4a002c007037e 0x2bb436140078076 0x10fc22284470dca)))) (q (q (w 0x1b1c02086d703b6 0x1436a81250db2 0x2dec366401388fa 0xd344ef8385027e) (w 0x111405c86e48073 0x426e80710072 0x1b5c1e486c50db2 0x1b7411580410daa)) (w 0x48400281250026 0x6d400280130dba 0x600280170dbe 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15503720600),(1,1425561),(2,1245209),(3,15436619951),(4,69822365989283343435554842),(5,8855261394934149546010),(6,1042382087327481035551121268758),(7,9187559475297605394525),(8,21460130551746733138894858),(10,15503646895),(12,2535600816706162257166770865717280),(13,30409133005208372273917908122161356826),(14,710614156798999121878155976726),(15,132506587676847),(16,1139537712270999666),(17,16108011713),(18,1491030),(19,1695026795215254386986738404887281123648012310),(21,12618437700773613142038),(22,105563586183232),(23,132506587766959),(24,26296202859679909463449626),(25,8783050934098433166441023749218326),(26,1035927981665935530),(27,126456320876602),(29,1581239),(30,14564114486),(32,1245273),(36,15168135343),(39,15436472416),(40,1080990916645109818),(43,86447346525261846580297759),(45,37480390175752495332655132),(46,10588976087196683132960),(47,52174531559270023069093006316749070382),(53,139104932307058),(56,1425454),(57,103372307702606537484328982),(59,1116995523670524024),(64,15839125643),(68,29318849468124207614500886),(70,704571),(72,7084238855321066151969),(73,309512515282083774287235506198),(76,1349350269887736214376939605601358411091664922),(78,344385862230143264171385650368692571340822),(79,13087760559),(80,10200817688),(82,16912195614),(84,16980123835),(87,842259452384034912),(89,2765619107595204950145381918234197714673066010),(90,1349350269887736214376938461898709597021224982),(95,11745362065),(96,2028471242300489109506482273075206),(105,1035930730847658123),(107,284753715345052498618726211606),(108,9150404801458388541468),(109,164715609056293214607369159134857245483030),(111,3320792277422692532264),(112,12550643851),(134,124256626532522),(135,61356379956211997005307926),(136,1042415336882693115867868577814),(137,127006143799431),(140,29319808829440772280672285),(142,2535541388329872973888874172645402),(145,849264650346164774728439889952),(150,15503646784),(151,11806758476516061282336),(162,1805998431794724936),(165,12483526811),(166,3383607),(171,12550807706),(174,3914940843157395123115444261830678),(177,10470162465),(178,7158165463548002771082),(179,1059735010793124028277760385050),(181,102265050619931),(187,708157924237167049704187617294),(191,26296534919090934823247901),(192,96723400707105666021908512),(195,11879702561),(196,106113073422369),(197,14315123814493904920648),(201,1121502421832638609),(202,1032479775902164654429017956383),(208,106114617417881),(209,15503581298),(210,86445095972907320600690719),(213,100061598179351),(214,2810231495004349389971071324332034306834096160),(222,13624295558),(225,1035927981665894553),(229,134705409581170),(234,1974465),(236,16107061278),(237,2332729673507802052770283804442656),(239,100617059131507),(242,1433745),(243,12215058455),(244,284755831075894770665110487071),(246,11812593803),(251,309519467786282299260091490318),(262,126456052449455),(264,100617327632498),(272,3579078226246335963158),(275,96218677297287),(276,103366643802266),(277,15436898419),(284,9150449853955188408377),(287,16108011610),(288,29319808829438023770046493),(289,1523798),(290,1035907086716248113),(294,136905372786863),(305,96718677800160054364004384),(309,846779546565165170),(312,1139547610761625714),(319,136354877866097),(320,386577386038335460941741772061737450971162),(322,47688082829932397421023843468236267546),(325,7158178974346951868550),(327,16108011616),(333,69822624248208382640726150),(334,1080964527627829306),(341,837755300718526519),(359,138555109113945),(360,846779546498056307),(363,12987070831177367224352),(367,29079742750146929419105613692732178458),(371,27808651527870649867649046),(376,12618392664777339625542),(378,131956831895610),(381,138553901154417),(384,18136064199188913963876374),(404,136345482371159),(408,136355548889177),(414,126456052441178),(416,136351924822074),(424,10469466139),(432,1121523313090437255),(443,131956831944768),(448,1080990364205138054),(466,6825840304955759009824),(474,299610809352780439751368302624),(483,61479310120983581738325012151831691298),(488,1059731987518848873676346228762),(489,1085493966584332463),(490,131956831862838),(491,1080966727120863286),(495,12765561280206010277919),(507,15975443353523980730400),(511,138555109081181),(525,36574175444400187866800160),(527,106114616606750),(528,15435964506),(529,1654961),(534,106115422879919),(575,1080966172666748955),(608,11437499272096421175318),(616,12618090910408166268950),(623,213862528630830),(631,19647258430245742634549270),(634,19647110820264355939172366),(647,11745239182),(660,139104060145757),(662,106665581437103),(664,138548934877277),(676,1548463),(692,1121528813870129327),(701,3514655),(706,12765583798204147130397),(717,131956831649820),(719,3416349),(727,102816283967515),(750,3547447),(754,16712081639),(764,3187043),(765,3689727158897085054986),(772,12987052816778924843040),(774,139104395952285),(777,5050894460773731803735194545209366),(787,284755528881373903497283764246),(788,3514711),(794,3514715),(813,102816082534554),(823,3416435),(1035,3383583),(1036,2629919),(1050,16175169711),(1054,1080990364070625377),(1055,131951059804190),(1060,3547423),(1067,86441553801713007995387935),(1068,708131022280062442320593084447),(1114,3449175),(1120,1292563332980850710),(1126,136351656386614),(1129,1116998272918749241),(1154,16108011715),(1159,15503745190),(1166,16912711773),(1174,79172421296218),(1213,12685009038),(1247,27808651491856696322809878),(1263,29319845736440270149648410),(1264,35063091961364546388115530),(1283,10551929453568162258970),(1307,7545972555182002948031948809470034),(1321,57128644878783260614418486),(1355,131953610326070),(1361,1067464172697141387),(1391,11806479192865622065184),(1398,16980344989),(1419,10551929453568162258958),(1432,16980517040),(1438,12617969311018801094687),(1440,12886081569),(1459,16980517039),(1461,16980394159),(1464,837755298839748666),(1475,1121530463741853880),(1530,15168053418),(1535,103366643802259),(1576,837770698042949747),(1596,1974447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x13640388c790dbd 0x1400086dd09ba 0x1b3405486e48003 0x1b5431380d7088a) (w 0x62401d81e70dae 0x10436c80010d8a 0x9c3724013800a 0x10436281e70042)) (q (w 0x401d86cb0db2 0x1436b80130daa 0x1c401786de8027 0x4c36e84dd09b2) (w 0x140508001000a 0x1600e81a48003 0x4e260831f00bd 0x60200bc819025d))) (q (q (w 0xe94628401d8bde 0x16ba010c3410f1e 0x44c0fc80090516 0x77c63c829d0042) (w 0xc0e4890f025a 0x2743c840098002 0x8e43b0801901ee 0xd043c7877b0e5a)) (q (w 0x12010c0250f06 0x22d4015400581ee 0x3dc0d280050b52 0x76c52982d0800b) (w 0x14013c76b0e56 0x840fc80770826 0x9423e80010006 0x3403940058012)))) (q (q (q (w 0x2645a802b116a 0x3600080150005 0x4fc3fe818b05cd 0x104c20880f70792) (w 0x5604688cd0652 0x17cc13181810fd1 0x35c00487e70f32 0x1de2004c08d01ee)) (q (w 0x64376843f0c1a 0x1cac1e4824103b6 0x54004876b0eee 0x4001821509be) (w 0x14006808d08fa 0x4442d4400989c2 0x3dc12e83c910ae 0x5604688cd0652))) (q (q (w 0x9741e4846d03d1 0x8544668329002a 0x5604680010006 0x1bb421f8aed0ef1) (w 0xf2412081db0032 0x11f43b587770e56 0x106c3f14019811a 0x3dc06b87e70f32)) (q (w 0x3404680150032 0x692002c009000a 0x5406b4009802e 0x400180090f0a) (w 0x1f3c3b680f70fba 0x143cd800d11a6 0xd84487829a800b 0x2600082c90392))))) (q (q (q (q (w 0x11b40dd848b0c25 0x8d41d78422802f 0x43200cc1ef045e 0x6400b802197ea) (w 0x1d841e480f703de 0x5e20480250f06 0xbe0fc854905a1 0x19dc51b4017802e)) (q (w 0x19bc0c581450bf2 0x110422286250772 0xf240ed8b3d0886 0x1e1c39687610f16) (w 0x9c01240398f06 0xe5c06f402783f2 0xf141b682a9055a 0x1344015812f08d6))) (q (q (w 0x17bc31f8b3d05e2 0x6942d48817116a 0x5c01c802701ee 0x24012853708fa) (w 0xbc3c24017849a 0xc0028009002e 0x25ec29440178002 0xe141d7851113c2)) (q (w 0x11b424584bb0a8e 0x640f78b6b099a 0x13a41fb8636804f 0x9c3bc844507be) (w 0x1dac3b187730792 0x9e1268009004a 0x7a42d4846d0221 0x97407b83c910ae)))) (q (q (q (w 0x1fc287892c8057 0xa5c2ed857b162e 0xac3f180190376 0x102401380f704ba) (w 0x9340048025042a 0x2401e8026805f 0x4dc09d8010804f 0x5c458b82f1077a)) (q (w 0x4607b857b0c52 0xaa41568adf078d 0x179c33984c10026 0x1f8c00885f50bb6) (w 0xac3cc87370fbe 0xbc01380f704ba 0x9429b847d042a 0x1db2008c24d0012))) (q (q (w 0x5c00887dd0056 0x140048025042a 0x1b9a002c0010006 0x10fc052844715da) (w 0x1c64384847d03b6 0x1438d87170826 0x20fa004c0050e4a 0xc126871b03ca)) (q (w 0x1600280090002 0x2d0400081e50005 0x82002c0050013 0x9fc198401183de) (w 0x4400140138826 0x16002822b0002 0x1fa43bc88570f21 0x2cc429889de802f)))))) (q (q (q (q (q (w 0x941e4876d119a 0xb9a010c0050076 0x3dc0ae802796e2 0xec01283c90042) (w 0x1e0a010c16b000a 0x843b581ab02ba 0x15a4127842d02d6 0x1401d80010342)) (q (w 0x540c98a968043 0x941e480010482 0x56002803b0eda 0x1d8400a81a10dd9) (w 0x56002803b0002 0xac0d0816b004d 0x854000801501ee 0x1401d80250792))) (q (q (w 0x1404f852c802b 0x5ac123815c804f 0xec3b587830356 0x9c00a81a1000a) (w 0x5601080050002 0x2fc00081a102c5 0xc002801502f2 0xc00280070002)) (q (w 0x91c0b340078002 0xf241a885850c6a 0x1c340d0870f0dce 0xec012871b0e32) (w 0x40018007000a 0xc003841e802b 0x1400a82d50002 0xa1403f8176800b)))) (q (q (q (w 0x233417b844705be 0xc3b7872b0dda 0x1e0b582430002 0x364382841301b5) (w 0x1ff4140401581ee 0x22415883250366 0x5fc17b84470232 0x205c2cf85ef002a)) (q (w 0x1c07b8a070b4e 0x1e0b58243000a 0x1be43f382b102fd 0x5fc37d40158ed6) (w 0x54003876d11a6 0x1ff42fd40078486 0x1d84155878e802b 0x68c0014007800e))) (q (q (w 0xa010c0050002 0x52013c001006e 0xe441e1841300c6 0x8844df830106e2) (w 0x15a00ac44705ce 0xf4400d857b0826 0xbdc121801501c6 0xa3c0b5859b047e)) (q (w 0x4001802718f2 0x463c8002802b 0x25c1c78aa28037 0x2e1c0e581650102) (w 0xb2400289050022 0xc00a801b0002 0x8400380118002 0x1e002802d0296))))) (q (q (q (q (w 0xa00ac01f05e9 0x43a00dc001041a 0x9c425d80f7123a 0x81c0ff820b07aa) (w 0xcf400a801b0496 0xc0108011000e 0x1401682430002 0x108c0f640078296)) (q (w 0x3e4008c381037a 0x6e00c81c70002 0x1415082110021 0x4600d8019038e) (w 0xe0400584d91079 0x14124820b0102 0xc00c81c7009e 0x91427a401b8002))) (q (q (w 0xe0403f80950016 0x1400d81ed0462 0xa9c00c81c703de 0x2e00080030022) (w 0x2c23f813f0841 0x40018c7905ea 0xc63c8377001a 0xca005c00d0002)) (q (w 0xbe40ca400d8bba 0xbe403f82de8023 0x1440983ff03ee 0x6609f80010006) (w 0x19044248011002d 0x4612180050c92 0x1ffc07b82b10169 0x215a00bc2d70ef2)))) (q (q (q (w 0x1d8c3d2844500ba 0x6542d3401b8f4e 0x2334167885905f2 0x5c00c401f800a) (w 0x90c0028011003e 0x46121801b027e 0xa541b680290181 0x4ec0a68405167a)) (q (w 0x13bc2f7812308a2 0xac417c8263076a 0x2cf42188608802f 0x264006862b0c92) (w 0x1e3c11c834101ee 0x1e143b0877b0f0e 0x90c0008003000a 0x136420d88048033))) (q (q (w 0x4c05983d506ee 0x4001801116ce 0x4fc0108243000a 0x1fba008c00b0032) (w 0x136440b87f5003a 0x1fcc07b88570126 0x1e6c3b688d30fda 0x2c12180190022)) (q (w 0xf6c02d40118042 0x101459e860906da 0x5c006862b0c92 0x1e0c3f383290562) (w 0x1f7c3ee876b0356 0xc00887990e6e 0x1c0a882430002 0x1794028400d8016))))))) (q (q (q (q (w 0x40018015000a 0x70c10288348023 0x4e00080030496 0x1de200ac00500d5) (w 0xbea00bc763023a 0x3dc4df800f088a 0x8dc2118385002e 0xcf409f8005041a)) (q (w 0x840098015051e 0x1c005800d0022 0x2412180010006 0x1463c81d8800f) (w 0x1e00380010006 0x684000400983aa 0x8400480228017 0x15241354007800e))) (q (q (w 0x522004c1eb000a 0xd40ab820717fe 0xc0f5800901a6 0x3601080070002) (w 0x141eb81ad0679 0x4001800707a6 0xbac00281cb0abe 0x7ac03b800d061e)) (q (w 0xc00380210012 0x2ffc04880490002 0xd410580e1061e 0x8400681eb0012) (w 0x3e0008003000e 0xa9c0ec803107ad 0xf4c01281cb170e 0x2ffc04882290252)))) (q (q (w 0xc3c175825b01c2 0x34004800f03d6 0x40018021000a 0xc0038049000e) (w 0x230450340058002 0x61c0dd825b01ee 0xd411382eb0eda 0x2bc0f5830f0012)) (q (w 0x1f3c38d865b0252 0x340008003000e 0x32002c0050042 0x400180050016) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h40 h55 h59 h61 h86 h90 h95 h103 h117 h123 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4154,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u86 (R u82 Z1107 82) 86),(R (R Z2191 u47 47) u59 59),Z3637⟩,⟨Z302,(R u18 Z1303 18),(R u55 Z2600 55),Z3859⟩,⟨(R (R Z563 u79 79) u107 107),Z1513,(R (R Z2938 u59 59) u61 61),Z3957⟩,⟨Z781,(R u98 Z1840 98),Z3357,(R Z4054 u107 107)⟩⟩,⟨⟨(R u1 Z100 1),(R u55 Z1145 55),Z2240,Z3706⟩,⟨(R u40 Z363 40),(R (R Z1390 u95 95) u123 123),Z2670,(R Z3897 u79 79)⟩,⟨Z614,(R (R Z1628 u31 31) u64 64),Z2990,(R Z3977 u79 79)⟩,⟨Z815,(R u98 Z1936 98),Z3456,Z4075⟩⟩,⟨⟨Z158,Z1199,Z2330,Z3759⟩,⟨(R u1 Z424 1),Z1413,Z2767,Z3917⟩,⟨Z638,(R u98 (R u65 Z1689 65) 98),(R (R Z3096 u59 59) u64 64),Z4013⟩,⟨Z935,Z2064,Z3521,Z4097⟩⟩,⟨⟨(R u1 Z212 1),Z1256,(R (R Z2376 u109 109) u112 112),Z3817⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1473 u31 31) u61 61),Z2859,Z3937⟩,⟨Z713,Z1766,(R (R Z3226 u125 125) u128 128),Z4034⟩,⟨(R u18 Z985 18),(R u34 Z2128 34),Z3591,(R Z4127 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4162,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u86 (R u82 Z1114 82) 86),Z2223,Z3644⟩,⟨Z317,Z1341,Z2623,Z3864⟩,⟨Z588,(R u86 Z1528 86),(R (R Z2959 u123 123) u125 125),(R Z3961 u79 79)⟩,⟨Z785,(R (R Z1875 u39 39) u53 53),Z3392,Z4059⟩⟩,⟨⟨(R u1 Z104 1),Z1158,Z2265,Z3722⟩,⟨(R Z402 u104 104),Z1395,Z2690,Z3902⟩,⟨Z618,Z1644,Z2997,Z3981⟩,⟨(R (R Z826 u79 79) u112 112),(R Z1955 u104 104),Z3463,(R Z4081 u107 107)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u86 Z1211 86),Z2337,Z3764⟩,⟨(R u65 Z440 65),Z1430,(R u117 (R u86 Z2783 86) 117),Z3922⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1714 34),(R (R Z3119 u123 123) u128 128),Z4019⟩,⟨Z961,Z2076,Z3540,Z4101⟩⟩,⟨⟨(R u65 Z231 65),Z1274,(R u40 Z2446 40),Z3824⟩,⟨Z518,Z1490,(R u55 (R u40 Z2869 40) 55),Z3941⟩,⟨Z721,(R Z1796 u107 107),Z3318,(R Z4039 u107 107)⟩,⟨(R (R Z1046 u22 22) u53 53),(R u34 Z2135 34),Z3596,(R Z4132 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4166,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u86 (R u82 Z1121 82) 86),Z2228,Z3665⟩,⟨Z332,(R (R Z1363 u31 31) u59 59),(R (R Z2642 u119 119) u123 123),Z3874⟩,⟨Z597,(R u86 Z1535 86),Z2965,(R Z3966 u79 79)⟩,⟨Z790,(R u40 (R u34 Z1906 34) 40),Z3420,Z4064⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1179 u95 95) u119 119),Z2283,Z3735⟩,⟨Z406,Z1401,(R u117 Z2732 117),(R Z3907 u107 107)⟩,⟨Z622,(R (R Z1655 u95 95) u128 128),(R (R Z3015 u90 90) u114 114),Z3989⟩,⟨(R u18 (R u1 Z836 1) 18),(R u111 (R u103 Z2002 103) 111),Z3488,(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z195 1),Z1218,Z2343,Z3773⟩,⟨(R u65 Z449 65),(R (R Z1444 u84 84) u90 90),Z2793,Z3926⟩,⟨Z671,(R u98 Z1731 98),Z3196,(R Z4024 u109 109)⟩,⟨(R (R Z965 u81 81) u84 84),Z2089,Z3560,(R Z4116 u107 107)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1283 u81 81) u90 90),(R u117 Z2525 117),Z3837⟩,⟨Z525,(R (R Z1499 u95 95) u125 125),(R (R Z2907 u119 119) u128 128),Z3946⟩,⟨(R (R Z747 u31 31) u47 47),(R u40 (R u34 Z1810 34) 40),Z3325,Z4044⟩,⟨(R u86 Z1057 86),(R u98 Z2151 98),Z3615,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1135,Z2232,Z3691⟩,⟨(R u103 Z345 103),Z1369,Z2655,Z3879⟩,⟨Z608,Z1542,Z2972,(R (R Z3971 u79 79) u109 109)⟩,⟨Z795,(R u40 (R u34 Z1917 34) 40),Z3439,(R Z4069 u109 109)⟩⟩,⟨⟨(R u65 Z128 65),Z1187,(R (R Z2299 u47 47) u61 61),Z3745⟩,⟨(R u1 Z417 1),Z1406,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3912⟩,⟨Z631,(R u34 (R u1 Z1663 1) 34),Z3087,(R Z3999 u112 112)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u40 Z2028 40),Z3495,Z4091⟩⟩,⟨⟨(R u1 Z205 1),Z1228,Z2354,Z3799⟩,⟨(R Z483 u2 2),Z1455,(R u63 (R u55 Z2811 55) 63),(R Z3931 u112 112)⟩,⟨Z695,(R u98 Z1739 98),(R (R Z3201 u61 61) u64 64),Z4030⟩,⟨(R u18 Z972 18),(R u34 Z2119 34),Z3575,(R Z4122 u107 107)⟩⟩,⟨⟨(R u86 Z287 86),(R u18 Z1293 18),(R u34 (R u18 Z2560 18) 34),Z3848⟩,⟨Z541,Z1504,Z2922,(R Z3951 u109 109)⟩,⟨Z777,(R u34 Z1815 34),Z3335,Z4049⟩,⟨(R u117 Z1064 117),(R u98 Z2158 98),Z3620,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4155,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u86 (R u82 Z1108 82) 86),(R (R Z2193 u47 47) u59 59),Z3639⟩,⟨Z305,(R u18 Z1305 18),(R u55 Z2601 55),Z3860⟩,⟨(R (R Z564 u79 79) u107 107),Z1516,Z2946,Z3958⟩,⟨Z782,(R u98 Z1841 98),Z3375,(R Z4055 u109 109)⟩⟩,⟨⟨(R u1 Z101 1),(R u55 Z1148 55),Z2241,Z3716⟩,⟨Z374,(R (R Z1392 u95 95) u123 123),Z2678,Z3898⟩,⟨Z615,(R (R Z1629 u31 31) u64 64),Z2991,(R Z3978 u79 79)⟩,⟨Z817,(R u98 Z1937 98),Z3458,Z4076⟩⟩,⟨⟨(R Z165 u2 2),Z1200,Z2331,Z3760⟩,⟨(R u1 Z426 1),Z1414,(R (R Z2776 u22 22) u53 53),Z3918⟩,⟨Z643,(R u98 (R u65 Z1692 65) 98),Z3111,Z4015⟩,⟨Z940,Z2065,Z3524,Z4098⟩⟩,⟨⟨(R u1 Z213 1),Z1259,(R (R Z2377 u109 109) u112 112),Z3818⟩,⟨Z512,Z1478,(R u55 (R u40 Z2862 40) 55),Z3938⟩,⟨Z718,(R Z1769 u39 39),(R (R Z3227 u125 125) u128 128),Z4035⟩,⟨(R u18 Z986 18),(R u34 Z2131 34),Z3593,(R Z4129 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4163,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u86 (R u82 Z1115 82) 86),Z2224,Z3651⟩,⟨(R Z323 u39 39),Z1344,Z2624,Z3866⟩,⟨Z590,Z1529,(R (R Z2960 u123 123) u125 125),(R Z3963 u79 79)⟩,⟨Z786,(R u117 (R u103 Z1881 103) 117),Z3412,Z4061⟩⟩,⟨⟨(R u65 Z115 65),Z1161,Z2269,Z3724⟩,⟨(R Z403 u104 104),Z1398,(R (R Z2696 u84 84) u114 114),Z3903⟩,⟨Z619,Z1649,Z3003,Z3983⟩,⟨(R (R Z827 u79 79) u112 112),(R u111 (R u103 Z1995 103) 111),Z3464,(R Z4082 u107 107)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u86 Z1212 86),Z2339,Z3765⟩,⟨(R u65 Z441 65),Z1439,(R u117 Z2787 117),Z3923⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1715 34),(R (R Z3120 u123 123) u128 128),Z4020⟩,⟨Z962,Z2077,Z3543,Z4102⟩⟩,⟨⟨(R u65 Z232 65),Z1277,(R (R Z2458 u47 47) u64 64),Z3830⟩,⟨Z519,(R (R Z1495 u95 95) u125 125),Z2872,Z3943⟩,⟨Z722,Z1799,Z3319,(R Z4040 u109 109)⟩,⟨(R u86 Z1051 86),(R u34 Z2137 34),Z3602,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4167,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u86 Z1126 86),Z2229,Z3666⟩,⟨(R u103 Z333 103),(R (R Z1364 u31 31) u59 59),(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨Z598,Z1536,Z2966,(R Z3967 u79 79)⟩,⟨Z791,(R u34 Z1910 34),Z3432,Z4065⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1180 u95 95) u119 119),Z2285,Z3737⟩,⟨(R u1 Z408 1),Z1402,(R u117 Z2733 117),(R Z3908 u109 109)⟩,⟨Z625,(R (R Z1656 u95 95) u128 128),(R (R Z3016 u90 90) u114 114),Z3990⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u103 Z2007 103) u104 104) u119 119),Z3489,(R Z4086 u112 112)⟩⟩,⟨⟨(R u1 Z199 1),(R u86 Z1222 86),Z2344,Z3774⟩,⟨(R u65 Z450 65),(R (R Z1446 u84 84) u90 90),(R u86 Z2794 86),Z3927⟩,⟨Z674,(R u98 Z1732 98),(R (R Z3198 u61 61) u64 64),(R Z4025 u112 112)⟩,⟨(R (R Z966 u81 81) u84 84),Z2100,Z3561,(R Z4118 u107 107)⟩⟩,⟨⟨Z244,(R (R Z1285 u81 81) u90 90),(R (R Z2538 u81 81) u114 114),Z3840⟩,⟨Z529,Z1500,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3947⟩,⟨(R (R Z748 u31 31) u47 47),(R u40 (R u34 Z1811 34) 40),Z3327,Z4046⟩,⟨(R u117 (R u86 Z1058 86) 117),(R u98 Z2152 98),Z3616,(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u55 Z1136 55),Z2233,Z3694⟩,⟨(R Z347 u79 79),Z1370,Z2656,Z3881⟩,⟨Z610,(R u86 Z1546 86),Z2977,(R (R Z3972 u79 79) u112 112)⟩,⟨Z796,(R u40 (R u34 Z1918 34) 40),Z3445,(R Z4070 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),Z1190,(R (R Z2300 u47 47) u61 61),Z3746⟩,⟨(R u1 Z420 1),Z1407,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3914⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),(R (R Z3092 u59 59) u64 64),Z4005⟩,⟨Z917,(R u40 Z2029 40),Z3496,Z4092⟩⟩,⟨⟨(R u1 Z206 1),Z1235,Z2355,Z3800⟩,⟨(R Z484 u2 2),(R (R Z1469 u31 31) u61 61),(R u63 (R u55 Z2815 55) 63),Z3932⟩,⟨Z698,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3220,Z4031⟩,⟨(R u18 Z981 18),(R u34 Z2122 34),Z3578,(R Z4123 u107 107)⟩⟩,⟨⟨Z288,(R u18 Z1297 18),(R u34 (R u18 Z2561 18) 34),Z3849⟩,⟨Z546,Z1507,(R (R Z2933 u59 59) u61 61),(R Z3952 u112 112)⟩,⟨Z778,(R u98 Z1827 98),Z3337,Z4050⟩,⟨(R u117 Z1065 117),(R u98 Z2160 98),Z3632,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4156,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u86 (R u82 Z1109 82) 86),(R (R Z2195 u47 47) u59 59),Z3641⟩,⟨Z308,(R u18 Z1306 18),(R u55 Z2606 55),Z3861⟩,⟨Z565,Z1519,Z2947,Z3959⟩,⟨Z783,Z1852,Z3384,(R Z4056 u112 112)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1150 u31 31),Z2242,Z3718⟩,⟨Z400,(R (R Z1393 u95 95) u123 123),Z2679,Z3900⟩,⟨Z616,(R (R Z1630 u31 31) u64 64),Z2992,(R Z3979 u79 79)⟩,⟨Z820,(R u98 Z1948 98),Z3460,Z4077⟩⟩,⟨⟨Z172,Z1202,Z2332,Z3762⟩,⟨(R u65 Z434 65),Z1426,(R u117 Z2781 117),(R Z3919 u79 79)⟩,⟨Z650,(R u98 (R u65 Z1694 65) 98),Z3117,Z4017⟩,⟨Z941,Z2067,Z3525,Z4099⟩⟩,⟨⟨(R u65 Z225 65),Z1260,(R (R Z2378 u109 109) u112 112),Z3820⟩,⟨Z513,Z1479,(R u55 Z2863 55),Z3939⟩,⟨Z719,(R u103 Z1778 103),(R Z3229 u128 128),Z4036⟩,⟨Z1023,(R u34 Z2132 34),Z3594,(R Z4130 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4164,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u86 (R u82 Z1119 82) 86),Z2226,Z3661⟩,⟨Z329,Z1349,Z2636,Z3868⟩,⟨Z591,Z1530,(R (R Z2961 u123 123) u125 125),(R Z3964 u79 79)⟩,⟨Z787,(R u117 Z1888 117),Z3417,Z4062⟩⟩,⟨⟨(R u65 Z116 65),Z1167,(R (R Z2270 u107 107) u112 112),Z3730⟩,⟨(R Z404 u104 104),Z1399,(R (R Z2697 u84 84) u114 114),Z3904⟩,⟨Z620,(R Z1653 u95 95),(R Z3012 u114 114),Z3985⟩,⟨(R (R Z828 u79 79) u112 112),(R u103 Z1997 103),Z3465,(R Z4083 u109 109)⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),Z1216,Z2341,Z3767⟩,⟨(R u65 Z443 65),(R (R Z1441 u84 84) u90 90),(R u117 (R u86 Z2788 86) 117),Z3924⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1719 34),(R (R Z3122 u123 123) u128 128),Z4021⟩,⟨Z963,Z2086,Z3553,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨(R u65 Z237 65),Z1280,Z2488,Z3833⟩,⟨Z522,(R (R Z1496 u95 95) u125 125),(R u40 Z2878 40),Z3944⟩,⟨Z723,(R u40 (R u34 Z1800 34) 40),Z3321,(R Z4041 u112 112)⟩,⟨(R u86 Z1052 86),(R u98 Z2145 98),Z3613,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1129,Z2230,Z3670⟩,⟨(R u103 Z336 103),(R (R Z1366 u31 31) u59 59),(R (R Z2646 u119 119) u123 123),Z3876⟩,⟨Z603,(R u86 Z1540 86),Z2968,(R Z3968 u79 79)⟩,⟨Z792,(R u34 Z1911 34),Z3434,Z4066⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1181 u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3739⟩,⟨(R u1 Z411 1),Z1403,(R u117 Z2745 117),(R Z3909 u112 112)⟩,⟨Z628,(R (R Z1657 u95 95) u128 128),(R (R Z3017 u90 90) u114 114),(R Z3995 u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 Z2025 40),Z3491,Z4087⟩⟩,⟨⟨(R u1 Z200 1),(R u86 Z1223 86),Z2345,Z3793⟩,⟨(R u65 Z452 65),Z1447,(R u86 Z2795 86),(R Z3929 u107 107)⟩,⟨Z681,(R u98 Z1735 98),(R (R Z3199 u61 61) u64 64),Z4026⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2112 u107 107) u109 109),Z3572,(R Z4120 u107 107)⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),(R (R Z1286 u81 81) u90 90),(R u34 (R u18 Z2551 18) 34),Z3841⟩,⟨Z530,Z1501,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3948⟩,⟨(R (R Z749 u31 31) u47 47),(R u40 (R u34 Z1812 34) 40),Z3328,Z4047⟩,⟨(R u117 (R u86 Z1059 86) 117),(R u98 Z2154 98),Z3618,(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u55 Z1139 55),Z2235,Z3697⟩,⟨Z353,Z1381,Z2664,Z3895⟩,⟨Z611,Z1606,Z2978,(R Z3973 u79 79)⟩,⟨Z797,(R u34 Z1922 34),Z3449,Z4071⟩⟩,⟨⟨(R u65 Z130 65),Z1191,(R (R Z2302 u47 47) u61 61),Z3756⟩,⟨(R u1 Z421 1),Z1411,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3915⟩,⟨Z633,(R u34 (R u1 Z1668 1) 34),(R (R Z3093 u59 59) u64 64),Z4009⟩,⟨Z922,(R u40 Z2031 40),Z3498,Z4095⟩⟩,⟨⟨(R u1 Z207 1),Z1248,Z2374,Z3813⟩,⟨Z486,(R (R Z1470 u31 31) u61 61),(R u63 (R u55 Z2824 55) 63),Z3934⟩,⟨Z700,Z1746,(R (R Z3224 u125 125) u128 128),Z4032⟩,⟨(R u18 Z982 18),(R u34 Z2125 34),Z3579,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R u86 Z293 86),(R u18 Z1299 18),Z2594,Z3854⟩,⟨(R (R Z560 u79 79) u107 107),Z1510,(R (R Z2934 u59 59) u61 61),Z3953⟩,⟨Z779,(R u98 Z1828 98),Z3339,Z4051⟩,⟨(R u117 Z1069 117),(R u98 Z2163 98),Z3633,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4157,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u86 (R u82 Z1113 82) 86),(R (R Z2196 u47 47) u59 59),Z3642⟩,⟨Z314,(R u18 Z1308 18),(R u55 Z2613 55),Z3863⟩,⟨Z575,(R Z1525 u22 22),Z2948,Z3960⟩,⟨Z784,Z1861,Z3385,Z4057⟩⟩,⟨⟨(R u1 Z103 1),Z1156,Z2247,Z3719⟩,⟨(R Z401 u104 104),Z1394,Z2681,Z3901⟩,⟨Z617,(R (R Z1631 u31 31) u64 64),Z2994,(R Z3980 u79 79)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1950 98),Z3462,Z4078⟩⟩,⟨⟨Z185,(R u86 Z1210 86),Z2333,Z3763⟩,⟨(R u65 Z437 65),Z1427,(R u117 Z2782 117),Z3920⟩,⟨Z652,(R u98 (R u65 Z1695 65) 98),(R (R Z3118 u123 123) u128 128),Z4018⟩,⟨Z960,Z2070,Z3539,Z4100⟩⟩,⟨⟨(R u65 Z226 65),Z1273,(R (R Z2379 u109 109) u112 112),Z3823⟩,⟨Z517,Z1481,(R u55 (R u40 Z2865 40) 55),(R Z3940 u79 79)⟩,⟨Z720,(R u103 Z1791 103),Z3317,Z4037⟩,⟨Z1037,(R u34 Z2134 34),Z3595,(R Z4131 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4165,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u86 (R u82 Z1120 82) 86),Z2227,Z3663⟩,⟨(R u103 Z330 103),(R Z1362 u31 31),(R (R Z2641 u119 119) u123 123),Z3873⟩,⟨Z592,(R u86 Z1534 86),(R (R Z2964 u123 123) u125 125),(R Z3965 u79 79)⟩,⟨Z789,(R u117 (R u103 Z1894 103) 117),Z3418,Z4063⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1177 u95 95) u119 119),(R (R Z2271 u107 107) u112 112),Z3733⟩,⟨(R Z405 u104 104),Z1400,(R (R Z2699 u84 84) u114 114),Z3905⟩,⟨Z621,(R (R Z1654 u95 95) u128 128),(R (R Z3013 u90 90) u114 114),Z3987⟩,⟨(R u18 (R u1 Z833 1) 18),(R u111 (R u103 Z1999 103) 111),Z3467,(R Z4084 u109 109)⟩⟩,⟨⟨Z194,Z1217,Z2342,Z3769⟩,⟨(R u65 Z446 65),(R (R Z1442 u84 84) u90 90),(R u117 (R u86 Z2789 86) 117),Z3925⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 (R Z1729 u2 2) 34),Z3177,(R Z4023 u107 107)⟩,⟨(R (R Z964 u81 81) u84 84),Z2088,Z3559,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1282 u81 81) u90 90),(R Z2511 u53 53),Z3835⟩,⟨Z524,(R (R Z1497 u95 95) u125 125),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3945⟩,⟨Z735,(R u34 Z1802 34),Z3323,Z4042⟩,⟨(R u117 (R u86 Z1053 86) 117),(R u98 Z2148 98),Z3614,(R Z4137 u112 112)⟩⟩⟩,⟨⟨⟨Z88,(R u55 Z1133 55),Z2231,Z3690⟩,⟨(R u103 Z342 103),(R (R Z1367 u31 31) u59 59),Z2647,Z3878⟩,⟨Z604,(R u86 Z1541 86),Z2971,(R (R Z3970 u79 79) u107 107)⟩,⟨Z793,(R u40 (R u34 Z1916 34) 40),Z3437,(R Z4068 u107 107)⟩⟩,⟨⟨(R u65 Z127 65),Z1182,(R Z2298 u47 47),Z3741⟩,⟨(R u1 Z414 1),Z1404,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3910⟩,⟨Z630,Z1659,Z3071,(R Z3997 u109 109)⟩,⟨(R u18 Z891 18),(R u40 Z2026 40),Z3493,Z4089⟩⟩,⟨⟨(R u1 Z201 1),(R u86 Z1224 86),Z2348,Z3794⟩,⟨Z460,Z1452,(R u86 Z2799 86),(R Z3930 u109 109)⟩,⟨Z694,(R u98 Z1736 98),(R (R Z3200 u61 61) u64 64),Z4028⟩,⟨(R u18 Z971 18),Z2117,Z3574,(R Z4121 u107 107)⟩⟩,⟨⟨(R u86 Z276 86),(R u18 Z1290 18),(R u34 (R u18 Z2557 18) 34),Z3847⟩,⟨Z531,Z1503,Z2912,(R Z3950 u107 107)⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1813 34),Z3333,Z4048⟩,⟨Z1063,(R u98 Z2157 98),Z3619,Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u55 Z1142 55),Z2236,Z3703⟩,⟨(R u40 Z357 40),(R (R Z1389 u95 95) u123 123),Z2665,Z3896⟩,⟨Z612,Z1617,Z2989,(R Z3975 u79 79)⟩,⟨Z814,(R u34 Z1924 34),Z3452,Z4073⟩⟩,⟨⟨Z139,Z1192,Z2329,Z3758⟩,⟨(R u1 Z423 1),Z1412,Z2753,Z3916⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),(R (R Z3094 u59 59) u64 64),Z4011⟩,⟨Z934,(R u40 (R Z2034 u39 39) 40),Z3505,Z4096⟩⟩,⟨⟨(R u1 Z211 1),Z1251,Z2375,Z3816⟩,⟨Z498,(R (R Z1471 u31 31) u61 61),(R u55 (R (R Z2829 u39 39) u53 53) 55),Z3936⟩,⟨Z701,Z1754,(R (R Z3225 u125 125) u128 128),Z4033⟩,⟨(R u18 Z983 18),(R u34 Z2126 34),Z3589,(R Z4125 u109 109)⟩⟩,⟨⟨Z300,(R u18 Z1302 18),(R u55 Z2595 55),Z3858⟩,⟨(R (R Z561 u79 79) u107 107),Z1512,(R (R Z2935 u59 59) u61 61),Z3955⟩,⟨Z780,(R u98 Z1839 98),Z3341,Z4052⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2174,Z3635,Z4151⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
