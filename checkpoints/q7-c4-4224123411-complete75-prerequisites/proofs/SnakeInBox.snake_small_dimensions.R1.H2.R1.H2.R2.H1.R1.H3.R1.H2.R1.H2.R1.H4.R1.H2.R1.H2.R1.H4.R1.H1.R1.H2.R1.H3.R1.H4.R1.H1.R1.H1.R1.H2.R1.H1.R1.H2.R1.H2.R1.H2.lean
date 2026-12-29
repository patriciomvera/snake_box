import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2570493 : Store4 := (node (node (node (node (node (lf 286731) (lf 1369129474381430828) (lf 121510733373595) (lf 3473761)) (node (lf 9961448981879698046982) (lf 12685041819) (lf 132506789404873) (lf 10469531676)) (node (lf 84628054252200188107210772) (lf 15638012103) (lf 1693419988130267224) (lf 12885450816)) (node (lf 417827) (lf 6241853525) (lf 3260709) (lf 136355548954736))) (node (node (lf 10134560903) (lf 133602945163411) (lf 121510733455517) (lf 3309929)) (node (lf 1204243) (lf 1581121) (lf 1941613) (lf 639006)) (node (lf 120407060603019) (lf 5436448843) (lf 1153058409375531192) (lf 15435874371)) (node (lf 100617059360903) (lf 1540279456911474758) (lf 3277107) (lf 100617059360903))) (node (node (lf 13490135177) (lf 1396146674501730326) (lf 13060754226330580041762) (lf 3424633)) (node (lf 14161240211) (lf 614467) (lf 13577312604388730732592) (lf 1785891)) (node (lf 121508719763613) (lf 44535523106831) (lf 141303889133760) (lf 14362124374)) (node (lf 1400875) (lf 999917878962176150) (lf 3522881) (lf 1400875))) (node (node (lf 11476787339) (lf 66524816023605) (lf 1612345848116068390) (lf 105563317338136)) (node (lf 47832446984211) (lf 127008023060679) (lf 134156727763122) (lf 15704899630)) (node (lf 35736342749213) (lf 47834460741651) (lf 3424537) (lf 16107044960)) (node (lf 26941189316623) (lf 66526963769369) (lf 3457359) (lf 26941189316623)))) (node (node (node (lf 1138823) (lf 16174686383) (lf 120410684874907) (lf 3162467)) (node (lf 9597722761) (lf 12617924762) (lf 16712081641) (lf 10469769244)) (node (lf 6789122479188201341064) (lf 15638143177) (lf 141303956283625) (lf 12885688384)) (node (lf 1315106070263595042) (lf 14564368595) (lf 3309863) (lf 1315106070263595042))) (node (node (lf 11208351879) (lf 4094074931) (lf 121510666272924) (lf 3285391)) (node (lf 1812127763) (lf 1441187618913452064) (lf 132507057873101) (lf 827422)) (node (lf 981870491076804746) (lf 7315628109) (lf 893021) (lf 16643981379)) (node (lf 1035927981531652230) (lf 122610110882003) (lf 3424567) (lf 1035927981531652230))) (node (node (lf 1006739467) (lf 101167352135846) (lf 16242229475) (lf 3539321)) (node (lf 117108525703317) (lf 696397) (lf 141303419347121) (lf 16107044899)) (node (lf 6936696433977169445004) (lf 1504245711217672206) (lf 3227907) (lf 16242098262)) (node (lf 15772016811) (lf 1777753) (lf 3227973) (lf 15772016811))) (node (node (lf 13624500363) (lf 12953526455) (lf 127558852821158) (lf 14630977560)) (node (lf 47832446984199) (lf 126458200129735) (lf 8121131093) (lf 105565330604086)) (node (lf 53330676293663) (lf 133605361361107) (lf 3326235) (lf 1917029)) (node (lf 1360113478899384334) (lf 119311441666201) (lf 3277139) (lf 1360113478899384334)))) (node (node (node (lf 1105927) (lf 1581233) (lf 990912328639266970) (lf 3359079)) (node (lf 14027202703) (lf 1548349) (lf 130307900334283) (lf 131951865233436)) (node (lf 7969822190145161560200) (lf 1486229663507824650) (lf 136905641238713) (lf 131954281152576)) (node (lf 10846928735012479320070) (lf 16443449557) (lf 3359023) (lf 10846928735012479320070))) (node (node (lf 13356032135) (lf 3825639445) (lf 53332555800657) (lf 3457393)) (node (lf 5570256915) (lf 141300197728433) (lf 1974385) (lf 1982494)) (node (lf 51131384569877) (lf 13758980237) (lf 7852499005) (lf 827470)) (node (lf 1908903) (lf 122610110881943) (lf 3211577) (lf 1908903))) (node (node (lf 2885902347) (lf 1515577) (lf 893029) (lf 3391869)) (node (lf 17044108140563) (lf 1745101) (lf 1153054011597390000) (lf 105564793733166)) (node (lf 8117414155484147122316) (lf 53331750412361) (lf 3326211) (lf 15436824678)) (node (lf 3288703019) (lf 66526963769431) (lf 3211591) (lf 3288703019))) (node (node (lf 1171471) (lf 16711622839) (lf 66528037642343) (lf 131951596797976)) (node (lf 118207768879239) (lf 5436416071) (lf 16645005554) (lf 14631223350)) (node (lf 53330676293657) (lf 133605092909203) (lf 3408159) (lf 15705358438)) (node (lf 96768768688270) (lf 1117012018962530504) (lf 3424599) (lf 96768768688270)))) (node (node (node (lf 2617368583) (lf 1466419) (lf 53332555767837) (lf 3506535)) (node (lf 936845489046913160) (lf 4362575917) (lf 129758144512202) (lf 11677319198)) (node (lf 1270030489893355530) (lf 119860459298954) (lf 1153058410180968664) (lf 14362001475)) (node (lf 15503581351) (lf 16443416725) (lf 3506479) (lf 15503581351))) (node (node (lf 13490004103) (lf 31339772796951) (lf 1585320401323098144) (lf 3309941)) (node (lf 10403111059) (lf 1153027620096901280) (lf 1657386792527921232) (lf 12885426211)) (node (lf 121506840682651) (lf 15906611405) (lf 2097374) (lf 1982542)) (node (lf 1515657) (lf 118211661586583) (lf 3408193) (lf 1515657))) (node (node (lf 10403029131) (lf 35737953558553) (lf 57731273482279) (lf 85772107743256)) (node (lf 30238247673863) (lf 56630151028807) (lf 134706483585203) (lf 14631157806)) (node (lf 1288047087694561294) (lf 16174948557) (lf 3514795) (lf 16644784248)) (node (lf 3288702989) (lf 66526963769429) (lf 3293515) (lf 3288702989))) (node (node (lf 25840603750407) (lf 136902151184537) (lf 13282160193960349040712) (lf 10469269532)) (node (lf 819738705199775878) (lf 7047094345) (lf 66528306077785) (lf 15704965174)) (node (lf 12953329817) (lf 1744981) (lf 3522847) (lf 16108044400)) (node (lf 35737416622125) (lf 1117012018828214424) (lf 3318163) (lf 35737416622125))))) (node (node (node (node (lf 548875) (lf 1369155863667154988) (lf 122610245066955) (lf 3490145)) (node (lf 11745222795) (lf 12684976283) (lf 16175145191) (lf 10469621788)) (node (lf 84628054252200188107210760) (lf 13490512009) (lf 1693419988130267192) (lf 12885540928)) (node (lf 811043) (lf 5973385237) (lf 3309861) (lf 16644980856))) (node (node (lf 11208302727) (lf 16308920467) (lf 121510733389981) (lf 3342697)) (node (lf 1543675923) (lf 35738222010417) (lf 7584194637) (lf 14362001438)) (node (lf 14698127515) (lf 6241755211) (lf 958573) (lf 1916995)) (node (lf 127005875364007) (lf 1540279456911474710) (lf 3309875) (lf 127005875364007))) (node (node (lf 1646729) (lf 1396146124410372118) (lf 1594329250314862626) (lf 3449251)) (node (lf 14161436819) (lf 680003) (lf 141303419347177) (lf 786467)) (node (lf 103914386137229) (lf 1504246261309063238) (lf 3162371) (lf 126458199326806)) (node (lf 25841543503883) (lf 972895731106496662) (lf 3547567) (lf 25841543503883))) (node (node (lf 13624270987) (lf 66524816023577) (lf 1612345298024710182) (lf 10201096216)) (node (lf 30238650327047) (lf 118210990497927) (lf 1099011914909499570) (lf 131953073193006)) (node (lf 53328528793629) (lf 1522262859110170642) (lf 3490073) (lf 1982560)) (node (lf 11142049619144025096206) (lf 136903762043093) (lf 3490127) (lf 11142049619144025096206)))) (node (node (node (lf 1204359) (lf 12953460911) (lf 999920078253867210) (lf 3260771)) (node (lf 11879440525) (lf 12617859226) (lf 16175145161) (lf 10469810204)) (node (lf 7969714099905612644488) (lf 14564270217) (lf 141303956283609) (lf 12885729344)) (node (lf 1368103) (lf 14832804051) (lf 3162411) (lf 1368103))) (node (node (lf 13355835527) (lf 3557187605) (lf 121510263619740) (lf 3375473)) (node (lf 3422740499) (lf 1441187618913386528) (lf 16108069098) (lf 15435874334)) (node (lf 1286173) (lf 14027432139) (lf 892989) (lf 14362001486)) (node (lf 1450151) (lf 119311441748167) (lf 3473719) (lf 1450151))) (node (node (lf 1812062219) (lf 101167352135830) (lf 16242262243) (lf 3187075)) (node (lf 116558434312338) (lf 11953940565911115726914) (lf 1153054011597586640) (lf 1982499)) (node (lf 8117288054694580748428) (lf 1712209) (lf 3260675) (lf 136353804124246)) (node (lf 129204361715851) (lf 53332287348821) (lf 3260741) (lf 129204361715851))) (node (node (lf 10537246859) (lf 106115288719513) (lf 127558852591782) (lf 10201333784)) (node (lf 100615582834835) (lf 117661167575174) (lf 8121131061) (lf 12214362166)) (node (lf 35736342732825) (lf 120410819158163) (lf 3391773) (lf 16107044965)) (node (lf 1360112928808026126) (lf 136903762043033) (lf 3293523) (lf 1360112928808026126)))) (node (node (node (lf 1006706695) (lf 16174817457) (lf 999919527894007962) (lf 3408231)) (node (lf 14027202701) (lf 35738221977629) (lf 130307900334251) (lf 16241623068)) (node (lf 1269787) (lf 129207314784459) (lf 141303956185305) (lf 16241918016)) (node (lf 10847144912192639614982) (lf 14564368533) (lf 3408175) (lf 10847144912192639614982))) (node (node (lf 7305658333200028598407) (lf 4094074901) (lf 53332555800609) (lf 3482023)) (node (lf 5570453523) (lf 141300197728417) (lf 62129722695729) (lf 16643981342)) (node (lf 85837127663781805736280084) (lf 14832771277) (lf 7315628093) (lf 15435874382)) (node (lf 1515697) (lf 119311441649815) (lf 3326265) (lf 1515697))) (node (node (lf 5033385995) (lf 35737953558581) (lf 958565) (lf 3416479)) (node (lf 30238247673875) (lf 14228750536) (lf 1153054011328954544) (lf 11677491246)) (node (lf 17044242358287) (lf 62128917192783) (lf 3350935) (lf 1917146)) (node (lf 4094009387) (lf 53332287348761) (lf 3342663) (lf 4094009387))) (node (node (lf 25840603750411) (lf 136901614297241) (lf 62129454243913) (lf 16241590296)) (node (lf 118209782161559) (lf 5973286983) (lf 16443654356) (lf 12214599734)) (node (lf 10805813401) (lf 133605361344659) (lf 3440927) (lf 131956831289446)) (node (lf 96768768655502) (lf 977398781112287384) (lf 3473751) (lf 96768768655502)))) (node (node (node (lf 4764852231) (lf 1378130076700524562) (lf 6510321741) (lf 3539303)) (node (lf 936845490254889100) (lf 4362575901) (lf 129758144512170) (lf 12214255646)) (node (lf 10537361555) (lf 128656552321162) (lf 1153058410180968632) (lf 1785923)) (node (lf 12282290311) (lf 9003002018649834406036) (lf 3522863) (lf 12282290311))) (node (node (lf 10268778631) (lf 31339772698647) (lf 1585320401323032608) (lf 3342709)) (node (lf 12013723795) (lf 1153027620096835744) (lf 1657386792527921200) (lf 548899)) (node (lf 103914386186389) (lf 14832738445) (lf 17249018097) (lf 16643981390)) (node (lf 1908921) (lf 122609976533143) (lf 3440961) (lf 1908921))) (node (node (lf 11476770955) (lf 66524816023607) (lf 57731273252903) (lf 10200793112)) (node (lf 47832447000599) (lf 56630687948871) (lf 133605898215603) (lf 11677728814)) (node (lf 1288046537603203086) (lf 16174948553) (lf 3547567) (lf 827488)) (node (lf 7315267629) (lf 53332287332377) (lf 3342667) (lf 7315267629))) (node (node (lf 43432789794823) (lf 16711622809) (lf 13282196222757368004680) (lf 95667980976156)) (node (lf 963853893275631750) (lf 7047159881) (lf 66528306077753) (lf 131953610063926)) (node (lf 105563922071704) (lf 5973385299) (lf 3178789) (lf 1982698)) (node (lf 62125695688749) (lf 122610379350227) (lf 3375457) (lf 62125695688749))))) (node (node (node (node (lf 286739) (lf 12953460911) (lf 122610245066907) (lf 3514795)) (node (lf 11745222791) (lf 12013887643) (lf 136904835915977) (lf 117658213859356)) (node (lf 119307817394327) (lf 14564335817) (lf 1693419988130136120) (lf 117660629778496)) (node (lf 434221) (lf 7852499029) (lf 3326245) (lf 434221))) (node (node (lf 13355786375) (lf 133053122240658) (lf 121510666338508) (lf 3244397)) (node (lf 1812111379) (lf 35737953509409) (lf 7584194605) (lf 1785886)) (node (lf 14698111123) (lf 7315529805) (lf 958557) (lf 16107044931)) (node (lf 127005338427527) (lf 1540279456911376406) (lf 3326259) (lf 127005338427527))) (node (node (lf 13490135177) (lf 101717107957911) (lf 133606435250403) (lf 3473785)) (node (lf 7748434236364146507923) (lf 811075) (lf 132507057856721) (lf 15435874339)) (node (lf 121508719730837) (lf 1504246261309063182) (lf 3187075) (lf 15705227350)) (node (lf 1342096881098178570) (lf 999917878962077846) (lf 3178821) (lf 1342096881098178570))) (node (node (lf 11476885643) (lf 11511308765289750364184) (lf 128108608643271) (lf 10201186328)) (node (lf 47830836371463) (lf 127007083520135) (lf 133605831098546) (lf 16241770542)) (node (lf 35736342749209) (lf 120410953392339) (lf 3522841) (lf 16643981408)) (node (lf 1360113478899417126) (lf 119311441764505) (lf 3539279) (lf 1360113478899417126)))) (node (node (node (lf 1204363) (lf 132504104607919) (lf 999920078253867162) (lf 3309923)) (node (lf 14026924173) (lf 103366039781530) (lf 16712016073) (lf 126454307012636)) (node (lf 7969822186296669536392) (lf 8560262142083443769480) (lf 141303956283577) (lf 126456722931776)) (node (lf 30239724199943) (lf 16443416787) (lf 3309867) (lf 30239724199943))) (node (node (lf 11208417415) (lf 7852171315) (lf 14967070935) (lf 3408241)) (node (lf 5570224147) (lf 1441187618644951072) (lf 15906717900) (lf 1916958)) (node (lf 51129237069845) (lf 14832738507) (lf 761917) (lf 1785934)) (node (lf 1515687) (lf 119311441748119) (lf 3506487) (lf 1515687))) (node (node (lf 2885804043) (lf 101167352037526) (lf 827491) (lf 3219847)) (node (lf 116558702747794) (lf 1679561) (lf 1153054011597586608) (lf 16643981347)) (node (lf 8117414157133615939732) (lf 53331750412365) (lf 3285391) (lf 1785952)) (node (lf 15771984011) (lf 66526426882133) (lf 3293509) (lf 15771984011))) (node (node (lf 13758603405) (lf 136902151184567) (lf 127008761233574) (lf 126454038577176)) (node (lf 118207768879251) (lf 126457260597382) (lf 13724918087123332661300) (lf 12214452278)) (node (lf 53328528777241) (lf 133605361377491) (lf 3522845) (lf 1982565)) (node (lf 792729753094504590) (lf 136903762026649) (lf 3342675) (lf 792729753094504590)))) (node (node (node (lf 4764803079) (lf 1974449) (lf 1810525) (lf 3424615)) (node (lf 792721504878035080) (lf 4362575925) (lf 130307900137643) (lf 136349911810076)) (node (lf 17044376608787) (lf 120410282221707) (lf 141303956054201) (lf 136352327729216)) (node (lf 12282355879) (lf 16443482325) (lf 3440943) (lf 12282355879))) (node (node (lf 10268778631) (lf 7852236853) (lf 53332287299617) (lf 3506545)) (node (lf 10403094675) (lf 869298094524989600) (lf 62129722499121) (lf 11677319203)) (node (lf 85837127663781805736280076) (lf 15906513101) (lf 1711431637323710524) (lf 1917006)) (node (lf 1450121) (lf 122609976631495) (lf 3350935) (lf 1450121))) (node (node (lf 5033517067) (lf 31339772813337) (lf 1892455) (lf 3506557)) (node (lf 30238650343447) (lf 1630279) (lf 134706483716307) (lf 11677581358)) (node (lf 1288047087694594070) (lf 62128917192781) (lf 3449251) (lf 16107913328)) (node (lf 7315234859) (lf 66526426882121) (lf 3162443) (lf 7315234859))) (node (node (lf 43432789794827) (lf 12953526425) (lf 66527500755017) (lf 136349643374616)) (node (lf 118209782145171) (lf 7047028807) (lf 16645005524) (lf 12214640694)) (node (lf 106113677893785) (lf 981902380739747986) (lf 3473695) (lf 16242229350)) (node (lf 96218677297294) (lf 1117012018962530456) (lf 3490135) (lf 96218677297294)))) (node (node (node (lf 2617434119) (lf 12282388627) (lf 53332555702301) (lf 3178857)) (node (lf 936845490254889096) (lf 12953559197) (lf 129758144315562) (lf 12885426206)) (node (lf 120407060603027) (lf 128657491845258) (lf 1153058410180837560) (lf 786499)) (node (lf 15503646887) (lf 1761367) (lf 3178801) (lf 15503646887))) (node (node (lf 110511187370119) (lf 1396146674501828646) (lf 1585320401054597152) (lf 3252619)) (node (lf 14161207443) (lf 1153027619828400288) (lf 1657386792527724592) (lf 639011)) (node (lf 121506572230805) (lf 15906480269) (lf 17249018049) (lf 14631485526)) (node (lf 1908873) (lf 999917878962176198) (lf 3473729) (lf 1908873))) (node (node (lf 13624254603) (lf 66524279136281) (lf 1612345848116297798) (lf 95667712540696)) (node (lf 30238650327059) (lf 98531217785703672605851654) (lf 134156727894226) (lf 11677769774)) (node (lf 1318945) (lf 131955422757064) (lf 3383707) (lf 15435874400)) (node (lf 7315365933) (lf 66526963769417) (lf 3359055) (lf 7315365933))) (node (node (lf 43433863536647) (lf 1116998273120780440) (lf 13282196226605860028488) (lf 100066027552796)) (node (lf 963870385950048390) (lf 14027399367) (lf 66528305946681) (lf 16241836086)) (node (lf 319523) (lf 7852433491) (lf 3195173) (lf 16644915320)) (node (lf 62126769446959) (lf 122610379350171) (lf 3408225) (lf 62126769446959))))) (node (node (node (node (lf 9518817198302440800262) (lf 1450159) (lf 122610245001371) (lf 3539297)) (node (lf 95667109314694) (lf 12617924778) (lf 16712016103) (lf 14631010332)) (node (lf 119309428007049) (lf 15638077641) (lf 1693419987324829752) (lf 14631305280)) (node (lf 827437) (lf 7852433429) (lf 3162407) (lf 827437))) (node (node (lf 10134610055) (lf 3825639475) (lf 121510666338460) (lf 3309933)) (node (lf 3422724115) (lf 1441187618913452080) (lf 13429734148748914294828) (lf 786462)) (node (lf 14698111115) (lf 5436448781) (lf 958525) (lf 1982531)) (node (lf 127005875298439) (lf 1540278906820018198) (lf 3359031) (lf 127005875298439))) (node (node (lf 1138699) (lf 100617327796375) (lf 15705358563) (lf 3506553)) (node (lf 86321931657363) (lf 696393) (lf 132507057856689) (lf 1916963)) (node (lf 121508719730829) (lf 1504246261309030414) (lf 3195139) (lf 131955757547606)) (node (lf 11745452171) (lf 999917328870719638) (lf 3195205) (lf 11745452171))) (node (node (lf 13624369291) (lf 11511308769138242387992) (lf 127558852821190) (lf 117657945423896)) (node (lf 47832447049751) (lf 127008023044231) (lf 2007157) (lf 136351119769646)) (node (lf 53328528793625) (lf 133605092925651) (lf 3244315) (lf 15435874405)) (node (lf 1360113478899417102) (lf 136903762043081) (lf 3162451) (lf 1360113478899417102)))) (node (node (node (lf 9799024774) (lf 16174686383) (lf 999920078253801626) (lf 3342691)) (node (lf 14027071631) (lf 11946770586) (lf 1117024664621465800) (lf 15704752156)) (node (lf 7969822190145161576584) (lf 1663051) (lf 136905641238745) (lf 15705047104)) (node (lf 56628540203047) (lf 14832836821) (lf 3326251) (lf 56628540203047))) (node (node (lf 13355901063) (lf 4094107701) (lf 14967062742) (lf 3441009)) (node (lf 3422773267) (lf 141300197728441) (lf 16108069068) (lf 16107044894)) (node (lf 51131384569883) (lf 15906480331) (lf 7852630109) (lf 786510)) (node (lf 1368201) (lf 122610110881991) (lf 3522871) (lf 1368201))) (node (node (lf 5033287691) (lf 100617260679318) (lf 860261) (lf 3375485)) (node (lf 1237015) (lf 1745097) (lf 1085497268139327664) (lf 100067235512366)) (node (lf 8117414157133615939724) (lf 62127843434573) (lf 3293443) (lf 1785957)) (node (lf 128654538793098) (lf 53332287348809) (lf 3342661) (lf 128654538793098))) (node (node (lf 112160656171146) (lf 12416639129) (lf 1908841) (lf 15704719384)) (node (lf 100615582834823) (lf 1646665) (lf 136905641320661) (lf 117659958689846)) (node (lf 53330676293661) (lf 120410953375891) (lf 3359007) (lf 16643981413)) (node (lf 96768768688294) (lf 136903761928345) (lf 3359063) (lf 96768768688294)))) (node (node (node (lf 1543626759) (lf 16174817457) (lf 6510321749) (lf 3457383)) (node (lf 936836692953890952) (lf 35738221912093) (lf 129207851638955) (lf 286750)) (node (lf 17044376608779) (lf 129207314768011) (lf 136904835801273) (lf 639043)) (node (lf 11745419399) (lf 14832803989) (lf 3457327) (lf 11745419399))) (node (node (lf 1122439) (lf 1499191) (lf 1585320401323098192) (lf 3539313)) (node (lf 12013707411) (lf 1153027620096901296) (lf 62129454063665) (lf 12214255651)) (node (lf 103914654638235) (lf 14027432077) (lf 2105567) (lf 16107044942)) (node (lf 1908913) (lf 122609976631447) (lf 3375425) (lf 1908913))) (node (node (lf 9597722763) (lf 66524279136309) (lf 57731273482311) (lf 3383707)) (node (lf 47830836387863) (lf 47834058006599) (lf 134706483716275) (lf 117659421818926)) (node (lf 1288047087694594062) (lf 62128917192777) (lf 3482023) (lf 1982682)) (node (lf 4094042157) (lf 66526426882073) (lf 3244363) (lf 4094042157))) (node (node (lf 43433863536651) (lf 16711688377) (lf 66528037642313) (lf 10469228572)) (node (lf 118209782145159) (lf 5973352521) (lf 2039929) (lf 126456051843126)) (node (lf 12953329821) (lf 1089988771796639890) (lf 3490079) (lf 136354877866086)) (node (lf 1450033) (lf 1117012018962432152) (lf 3539287) (lf 1450033)))) (node (node (node (lf 9597689991) (lf 16308953267) (lf 6510321693) (lf 3211625)) (node (lf 936845490254872712) (lf 12886450332) (lf 129207784521898) (lf 548894)) (node (lf 10537361547) (lf 1679437) (lf 1121530463204868280) (lf 827459)) (node (lf 15503515783) (lf 48934106587159) (lf 3309873) (lf 15503515783))) (node (node (lf 1253513) (lf 1396146674501828630) (lf 1859683) (lf 3375481)) (node (lf 12013756563) (lf 581699) (lf 1657386792259289136) (lf 14362001443)) (node (lf 103914386186381) (lf 8707854109071898132620) (lf 17248952513) (lf 14362083414)) (node (lf 1044936280432230536) (lf 8191327264458147414166) (lf 3506497) (lf 1044936280432230536))) (node (node (lf 10403045515) (lf 35737953542169) (lf 1612345848116297766) (lf 100065759117336)) (node (lf 47830836371475) (lf 98531217821732469624815622) (lf 134156727894194) (lf 126455514972206)) (node (lf 18144022470681) (lf 1728595) (lf 3293455) (lf 1917024)) (node (lf 1433647) (lf 53332287234073) (lf 3440975) (lf 1433647))) (node (node (lf 43433863667727) (lf 12685041835) (lf 136905372803303) (lf 105563585773596)) (node (lf 1253401) (lf 14564270279) (lf 66527500640313) (lf 136351656640566)) (node (lf 352291) (lf 5704933397) (lf 3227941) (lf 16242311280)) (node (lf 62126769446957) (lf 121510733439179) (lf 3440993) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4a3c2c3530685 0x195c3084787860a 0x1e2e32b856e8f13 0x1e3e0aa878d8b6e) (w 0x18543c8c6430b29 0x1d7423887648f27 0x1e5e32b85b68f2b 0x185c28185570c89)) (q (w 0x17062ad85c08f33 0x1e6e30a86430ae5 0x15dc15685590b7d 0x1e7e08982888f3b) (w 0x16ec3d0c6430c81 0x1904321862e8f47 0x1e9e22284668f4b 0x16423d4c3e905a5))) (q (q (w 0x190c2ff47ab8cae 0x10f4320c6410f5b 0x10f23d8c5050f5f 0x11c428047b382d2) (w 0x1ede3c585fa8f6b 0x195c31f47b982b2 0x1ef632b85fa8f77 0x11743dfc7890c7d)) (q (w 0x16ea3e0c4710f6a 0x155c30b47c38c86 0x92a3e3c4630f8b 0x1f2e12787c9835a) (w 0x169a3cbc7970b21 0x8f428187cd8f76 0x1f4619587868f9f 0x92a3e9c6570c55)))) (q (q (q (w 0x15e23eac0eb0442 0x1f660ab87d78ab6 0x7923edc1c903e9 0x70414547dd831e) (w 0x55c0f381130fbf 0x15be2ae856f0b22 0x9323f0c21f0495 0x18aa3f1c0ef0342)) (q (w 0x7f415647e58f56 0x165c31985748fcf 0x1fae0e486988fd3 0x9223f6c0f10789) (w 0x1fbe0ce846b0376 0x3a3f8c1a508d5 0x96c11e47f38446 0x1f4e3e986108feb))) (q (q (w 0x1e7a3fbc2fd05d9 0xaa40ab879f8522 0x15742ab85b70aea 0x5622aec5910b2e) (w 0x14822c8c16701aa 0x1e340ac47f987d6 0x180a3fec2ab0ff7 0x20062df87ff8c0a)) (q (w 0x442401c6330bc1 0x18142f1480587de 0x16a2404c599100f 0x1edc21d480b8aaa) (w 0x194432985b8901b 0x474090800e901f 0x46c08f800e9023 0xb2c2a985ce9027))))) (q (q (q (q (w 0xf943d448158b0a 0x205e1b683bc8f53 0x7a440cc5570b2d 0x195c2d3481b8b7a) (w 0x207e3d18504903b 0x904410c81d0b6d 0x20962ac85ac9047 0x17c2413c5770482)) (q (w 0x20ae2b988298c86 0x195c2f7482d874a 0x15ca418c63f105f 0x156c2cd48339016) (w 0x166e41485de8ab7 0x1d2a41ac347074a 0x20de38286ef04b6 0x1bcc37783d10dfd))) (q (q (w 0x20ee41785fa9073 0x15da328c6530ca1 0x96c3b245598ab2 0x15f22bbc6f30e12) (w 0x16c60c485b10c9a 0x160410d854d0b41 0x16062e282ca8a9b 0x154e0c485530b09)) (q (w 0x161616582310b9e 0xa1a41ec1b10a41 0xaaa41fc28900ca 0x71c00748419002) (w 0x7ba422c6db1087 0x72424e48478392 0x212e05f800e9093 0xaaa426c4450935)))) (q (q (q (w 0x195c2ee484f9036 0xd1c429c5fb10a3 0x215e1e483a490ab 0x15d242cc61508c1) (w 0x155442c485b9006 0x1d1c23f874290b3 0x1e463c885a890bb 0x217e1cb81450199)) (q (w 0x15d41d281590d45 0x165c2aa85570be2 0x20b40ac45978b2a 0x218e32185de90c3) (w 0x20d635188350d41 0x1ac2432c1a303e9 0xa6c33d4867843e 0x21ae238846090d3))) (q (q (w 0x1caa3cec79d02b1 0x17c42f083a5068e 0x15cc2ba85550aae 0x9922aac83502b2) (w 0x4f406642658b62 0x56209ec0b5072e 0x134a1cbc1e90fd2 0x87412545b18fee)) (q (w 0xc2426947f781d6 0x155c3184835860a 0x1b5c1e886e690db 0x21c6240830c90df) (w 0x12ea439c335095d 0x18404a47e58fca 0x63c3a8487580b6 0x1ea41df48778de2)))))) (q (q (q (q (q (w 0x21ee26886ae90f3 0x7aa43ec1bb0619 0x192c2a1487f8f22 0x624003857b1103) (w 0x22161f085049107 0x1c3a443c3930199 0xaaa444c77d04b6 0x1a445c1e70f2e)) (q (w 0x141a2a1c5450a86 0x10aa2a2c2410f9a 0xa44154488d8716 0x96412d8674911f) (w 0x1b3c12d86d09123 0x1f7e14887de9127 0x221244ac25d0a09 0x63c231488584ba))) (q (q (w 0x22662ab85aa912f 0x226e0328067093d 0x22760308063093d 0x16f244fc4710a0d) (w 0x1a722abc6310aae 0x1c40f3463184b6 0x1f963f281e69143 0xaa4451c821047d)) (q (w 0x229e092840c914b 0xdda44cc8990c2d 0x1f0c15448a9871a 0x63c11e45a98b52) (w 0x171432585e68f87 0x175632585d48bcf 0x1c52455c82f0c55 0xdb420948ad84ba)))) (q (q (q (w 0x22c63218614915f 0x22ce0168031078d 0x177245ac38f05a5 0x6dc26847bb8f76) (w 0x1e440f248b78996 0x22ee3df845e9173 0x141245ec38b05a5 0x86414748bf87ae)) (q (w 0x230e23785209183 0x231628c81bb0a39 0x79a463c1b70a41 0x22042e248c99032) (w 0x1ce2440c2cb000e 0x6cc15c48cb89c2 0x10fc26f48cd8576 0x234610f824e919f))) (q (q (w 0x622469c21f051d 0x10c1694815902a 0x235617f82ea8087 0x10a2420c8410871) (w 0x18d2213c42705a2 0xdb41e044298c0a 0x1fb63d487ec91af 0x103446cc39509b9)) (q (w 0xf4c21c48db86d2 0x8fc41082ac91bb 0x1b3c36886e71126 0x15362a6818891bf) (w 0x20ac1d148e1845a 0x10e2472c15511c7 0x10540aa88e78f6e 0x10b4457840b0226))))) (q (q (q (q (w 0xcb420648e986da 0x35c0aa48eb8826 0x23be10f84e491db 0xc6a478c44509b9) (w 0x23ce206840b00ce 0x23d611f883302b1 0xaa247bc29b0551 0xce4256481f903e)) (q (w 0x14fc10984cc91f3 0x23f623f84d291f7 0x20ec21e48ff8a6e 0x5d415c4901874a) (w 0x6460c884629207 0x10f2482c0690635 0x24260ab89078f6e 0x11c41f087af0a0d))) (q (q (w 0x35c1e9882c8f5f 0xd9418c490b91da 0x10a4301490d85a6 0x243e10f84de8853) (w 0x244623983570971 0x244e372836d0db1 0x1b6248ac4f509b9 0x111424f8917862e)) (q (w 0x85c2574919839a 0xd0a48dc537057a 0x17d248ec43d10a6 0x247e11f8825904a) (w 0x1b42490c833047d 0x14dc4624923842e 0x146c128823e924b 0x16b430c845d08de)))) (q (q (q (w 0x249e1d285f50c0a 0x24a610c86cf0a6e 0x24a41f680db0cb9 0xf241f186d705b6) (w 0x1374270843f124a 0x24a636f86cf09de 0x1eb62f887ad0871 0x39c33d83a502c6)) (q (w 0x105421082db10de 0x104436b86db0d32 0x1b5449486d9085a 0x24a636789190dbe) (w 0x2492495c90702a9 0x12e2496c4ef07c6 0x10b436c492f86a6 0x249e06d89269263))) (q (q (w 0x24941e483ed0cba 0x14dc27784e10432 0x552499c6cf0dbe 0x24de0738935905a) (w 0x1a6249cc1130d32 0x59c34c493b81ce 0x10bc408867a927b 0x24e4408c69902c6)) (q (w 0x24cc36d86d710de 0x1b3c49886d705b6 0x24a4032849f087e 0x246648c86df0daa) (w 0x11a2494c1cd11a5 0x24e60ce89338906 0x24fe1688445095e 0xaf24a0c3510879))))))) (q (q (q (q (q (q (w 0x58c33d49438422 0x251e4948918928b 0x197449e890b0d31 0x13bc49283ed0db6) (w 0x24fc36f82db0226 0x181430c8190927b 0x17b41b183a10bea 0x15442fc85b50b12)) (q (w 0x39406f80070a9e 0x1a6449a86b50da6 0x1b5416d8113008e 0xde436d886f0dae) (w 0x19424f843f046e 0x1b6a49fc93f0dbe 0x1b5449e893f1022 0x246449886d7128e))) (q (q (w 0x24660b3865c9023 0xa3a408c9171021 0x245e3f984e50926 0x3c48b81250db1) (w 0xbb41e148119022 0x1b44136891a922f 0x242a48dc15d02e2 0x1b6420886990226)) (q (w 0x1b5416d86db1236 0x249c367491b8dae 0x197436a82db1236 0x24941e483ed071e) (w 0x138436b843f0432 0xb44277892d09ba 0x93248dc6df0a6e 0x240a492c19b04de)))) (q (q (q (w 0xd7404c4903853a 0x24b60cd88d0924f 0xa7a2e7c5cf0595 0xa3c124812304d2) (w 0x24b4249802d050e 0x1b3c21788ef043e 0x48c4a28154927b 0x251421c493f8226)) (q (w 0x10424a2c4150842 0x17ec2b98945127e 0x17bc2f886570c86 0x10bc34c80e7074a) (w 0x1b5c16d886f127a 0x246c49886db0daa 0xc6248dc6df1022 0xa7433d493d85a2))) (q (q (w 0x141429a8893083e 0x17bc32b863f0c9e 0x39c14583a50522 0xb6c43788ef0d9e) (w 0x1b5c36d86d50d32 0x1b9c49e842d080e 0x125426e84e709de 0x128436f891b0922)) (q (w 0x24ca327c8110012 0x111448dc4af033e 0x2044327893d85a2 0x204621f849e8c9f) (w 0x11c422e87bf0a0d 0x169e3de85a6928f 0x224c0b4823f0872 0x24024a4c6cf0da2))))) (q (q (q (q (w 0x11724a5c0db02e2 0xd4c4a6c4b90fa6 0x18142fa494f88e2 0x254e0e687f292a3) (w 0xef24aac2750579 0x49c007495785da 0x5524adc0bf12b3 0x256c27047b78f6e)) (q (w 0x1b64209840b072a 0x21bc36d495b8c9e 0x1e963d284b892bb 0x1b7c37184710f6a) (w 0x181c2e088f692bf 0x16be2e185ae92c3 0x229c1ca87f309c5 0x124436c8317001e))) (q (q (w 0xf024adc64f12b6 0x19724b1c3bd005e 0x258421c49659296 0x12bc29d88c492c3) (w 0x1b5416d894e92cf 0xaa24b4c6db0dc6 0x195422e853509f6 0x180c30285bf0c32)) (q (w 0x5bc36a843905b6 0x14e429f86d110d2 0x1b6c33d84a112d2 0x13ee36f89670dce) (w 0x12ba32ac93b047d 0x13ec43785390a76 0x258c26e86d7087e 0x10841c783950db6)))) (q (q (q (w 0x193c168840b082a 0x257a27dc6d912b6 0x207a4afc6e306a6 0x48c34c886902d2) (w 0x87c434c6d11126 0x1b9c437895f0a7e 0x1b6c25084e709de 0x1b541c889630a72)) (q (w 0x124426e84e511b6 0x256c32786d909f6 0xe9431985f289f7 0x12e4214843692b7) (w 0x251449f840c92bf 0x195c32185fb0ae6 0x39c1d285ef0be2 0x90a4a2c6cf0d32))) (q (q (w 0x19c42549678b5e 0xe5436c88db0816 0x111449e84dd09ca 0x255a27dc64f09f6) (w 0x7dc04d464f92c6 0x12f2425c07102ba 0x256c30b493d86a6 0x20f406784630792)) (q (w 0x9c4124824b0316 0x1394142849e92af 0x25a6091867a92b7 0x44c073892b02c6) (w 0x25ac10f86ce92d7 0x1b6c26b88c50792 0x25324b6c6d70d32 0x9ec290896f88de)))))) (q (q (q (q (q (w 0x25ac1e483d30cba 0x1b9c4b689570d9e 0xd4c4ad843f129e 0x1b6c36a869905b6) (w 0x104429b842d0dae 0xcbc25086d90816 0x12a436f86e30672 0x254a4adc4fb05a6)) (q (w 0x121c23384690062 0x1374272849f09ea 0xb4c197895b088a 0x5a434c44fb89f6) (w 0xe824b5c43b12b7 0xd4c16d84b91156 0x21bc23886d51157 0x212c1a3496d8dce))) (q (q (w 0x18ac2ef843d097a 0x17c432b86430bf6 0x17c61a983a10bde 0x1834290844312dd) (w 0xb2c2e685f904f6 0xf3c1e983cb0cba 0x25be07381549097 0x170c30c85790322)) (q (w 0x10ec30186070c0a 0x19ec008841f02c6 0x49c091800f0d32 0x17e430685890886) (w 0xf3c1e582cb0b9a 0x1b541a982db0be2 0x128436e86b50da6 0x1b5c36f837306be)))) (q (q (q (w 0xcf419a831f06da 0x103c08984a90dc6 0xda41698339065e 0x64636d84fb0db2) (w 0xb2c304864b0b89 0x171648984fa8b13 0x17c41e4884b10dd 0xcf436a835305b6)) (q (w 0x1ad4369831f066a 0x13ec1af84a10dba 0x1b8c0c885370dbe 0x25b2425c5c50dae) (w 0xb4c1c4838d118a 0x12842e286d71096 0x14dc36f84fb06be 0x11720c8c6e30322))) (q (q (w 0x64436d45c588e2 0x212e10b89548323 0x5a40b386d10cba 0x20a41d1491382ba) (w 0xda436c496d8bfe 0x13ec0c884a905a6 0x25c613482488323 0x121c23481ad0a41)) (q (w 0x121c0ce846892e7 0x25de0ae809e92eb 0x3a2e4c5c90595 0x121c0328469033e) (w 0xcbc19c849f081e 0x1b641b4837305a6 0x25e60c8844509f6 0x17c416a848708cd))))) (q (q (q (q (w 0x644222835f0942 0xf244b9497b89f6 0x1b5419a833d12f6 0xda436b82d30db6) (w 0x25e429b86d906da 0x1b8c0c8844509f6 0x11a401882ea92f3 0x11b24bec46712f7)) (q (w 0x1b524bfc4670362 0xb4c19a833d0be2 0xdb41b486d710de 0x13ec1af84a10db2) (w 0x25e44bf82d50dc6 0x17c636d8191088a 0x25e623f853b0a31 0x11144c0c48312f9))) (q (q (w 0x12a416983671307 0x6460c884fb0be2 0x3b427dc9190d31 0x33c47445f1801e) (w 0xf2417683c70d32 0x234436749198c9e 0x1a6447480cf01aa 0x193c1e489191166)) (q (w 0x193c1f5865d02da 0xc4c20584230cf6 0x24c436d82d30db2 0x24fc0b1880c91d3) (w 0x1b541a9869901ce 0x102c20a84230cf6 0xb4c36c88eb0626 0x1b6c36786d70dc6)))) (q (q (q (w 0x3bc125491991d2 0x58c485865d04e6 0x49410f800f0d32 0x23ac08986d7024e) (w 0x19ec36a82db05a6 0x1b64189840b0846 0x1b7c47486d705a6 0x10da48cc6db1232)) (q (w 0x8024c2c3a51076 0x18ac21d84bf02d2 0x184425286570bf6 0x1484237845d129a) (w 0x17342fc827b0b3e 0xf4c1e582cb0cba 0x1b4c4c283c9079e 0x80636f86e30dba))) (q (q (w 0x105420f89690821 0xd4c36c80e70402 0x80636f82db0dc6 0x804367821f12ad) (w 0x1b5434c843f05b6 0x1b6418986db0932 0x23a436b82d3063e 0x246429b86df0322)) (q (w 0x167e2e682ca8403 0x160c22e85f905b2 0x13ac26e8189087e 0x18643da84e709d2) (w 0x129430186050c8e 0xd4c238895f086e 0x191e189840a8b9b 0xf242e684150db2)))))))) (q (q (q (q (q (q (q (w 0x1b4c36d86d50c9e 0xc7c36f86dd0d6a 0x80437386e305a6 0x1b5443785cc91d3) (w 0xc4c20584150db6 0x1ad436988e90db2 0xb4c18f86df0dba 0x23a610086e70dc6)) (q (w 0xaa248cc6410a01 0x255e2df88d11126 0x10da4c3c1630871 0x184432b85fb0a5e) (w 0xd4c22e894f0f82 0x1b54437843f05b6 0x1b6418986db0932 0x11c447489310dae))) (q (q (w 0x64437182010dce 0x1342100c2d30dbe 0x15e40ac48e986b2 0x10ea2bcc5c3019e) (w 0xd6445b485390a6 0x14ec24484ca9313 0x18144ab498b86b2 0xfe421c80f10c06)) (q (w 0x1b9c4b188b30792 0x5bc14d84151316 0x102c36d84230cf6 0xc4c29c853f0da2) (w 0x8040c882d30db2 0x23ac0328125001e 0xb4c1898191093a 0x179c16549578db2)))) (q (q (q (w 0x11d4051837f06c6 0x117409983a1074a 0x195c30c856d0bde 0x181c2fd86050b86) (w 0x1b5421c82db0c06 0x5bc4ab86d710de 0x19ec36d86d10536 0x44c20a84230a7e)) (q (w 0x1b4c475840b0a72 0x126421f831f0dba 0x1b644c586e70626 0x1b7c0c882d30402) (w 0xdfe42a843c8147 0x80405185371311 0x193a051c19105a6 0x5a4491420187c6))) (q (q (w 0x17be09384128bcf 0x104a301c0d70d31 0x2592491c49d050a 0x19524abc3c907da) (w 0x1b3c4ab851f04a2 0x186422e846f043e 0x178c31986050b56 0xb6c1a987850bc2)) (q (w 0x10fc491830f0daa 0x13bc270821909ba 0x1b8c36882010dae 0x14e429d853d0db6) (w 0x28c36f81910db2 0x35c0b389008403 0xf241f6865d0bc3 0xb6c37188c506a6))))) (q (q (q (q (w 0x11bc22e45e38dbe 0xd2c30284cb0c32 0x59c1d289010bea 0xf241f6865d01ae) (w 0x1956073823e8beb 0x16ac10c821f0d9e 0x94422e86170c66 0x17d428c851d08de)) (q (w 0x1b5434c82db0bc6 0x1b6421686d70db6 0x138421f82010a6e 0x1b7c0c884ef09ba) (w 0x1eec3da42018146 0x128c4af45198f0a 0xe6e064839a8bc7 0x126c24c80690631))) (q (q (w 0x1b7c2e286e28beb 0x17341a985e28c2f 0xe4432745cd88e2 0x253c29787c08bc7) (w 0x25122e6c2db0b9a 0x18ce36c82db043e 0x138436d886f0daa 0x1b5c36f82010146)) (q (w 0xa1c091829e8f77 0x28c31984e5092e 0x1b6429c853f0dbe 0x1b6c43785190dc6) (w 0x103418786d505b6 0x1eec27383950816 0x1b7c10086e70146 0x1852319c6d70db2)))) (q (q (q (w 0x185c3c2861590c6 0x59c49547bb8dc6 0xb541e380cf0d32 0x197418781130f76) (w 0xe3c3d4840b081a 0x1b5432783530792 0x1b6c10086e705a2 0x10fc05186d90c66)) (q (w 0x25223e0c6e309ba 0x21a434c80d50a4a 0x103432e821f0d9e 0x193c1e4838f0f52) (w 0x1f0429f821905a2 0x14e410086e709c2 0x28c36c86330db6 0x28e05186330bc6))) (q (q (w 0x1ad436985cd0dc5 0x1b7c26e843f0dba 0x18463de86108bc7 0x11bc489845d087a) (w 0x18ce10a86df099a 0x178c45b834b0d32 0x1b5416d86db10de 0x1b5c29b86e70dbe)) (q (w 0x80405184dd087e 0xc3c24c45e38322 0xb6c2e68519087e 0xc3c489891c8a33) (w 0x173634c85370932 0x1a642e6843f0c65 0x146437188b70696 0x1ad436986d505b6)))))) (q (q (q (q (q (w 0x21bc29b86df0dba 0x1b5c2f184e70db6 0x8040c886e70146 0xa22051c0a31262) (w 0xb6c3c24201853a 0x21bc23785008a33 0x3a2e6c6e712fa 0xf044b185e38176)) (q (w 0x195c31f85cd085a 0x1b5418c87850bba 0x25fc16a86e3061e 0xa1446d45cd80d2) (w 0x10b44c045dd89ca 0x173403483190bba 0x1b6c168839109de 0x213427284dd09ce))) (q (q (w 0x28c0c884450932 0xb4c18986d88b9b 0x64422284990b9a 0x14ec29c40a38146) (w 0x177623f84ca8b9b 0xab2319c263103d 0xb4124465784b2 0x2dc06647bd8496)) (q (w 0x218e21688ae8f83 0x11e2434c39509e9 0xafc16f4479889e 0xc46160831085bf) (w 0x11ea0e2c17f0389 0x113c23e447b889e 0x13b622984ec88fb 0x129a10dc1810435)))) (q (q (q (w 0xb0c1b144a788a2 0x64e0be819286c7 0x110216ec2bf05b9 0x60c22144418306) (w 0x22be07789248887 0x252a470c45311c1 0x153c003492387a6 0x15462a880068a9f)) (q (w 0x1a2a3c547000d 0x152c00345498a92 0x152e2bd8188800f 0x6222bdc57d0311) (w 0x160c0c4457d8afe 0x15fe2e382ca8313 0x15aa165c5cb0595 0x190c2b0456b8ca6))) (q (q (w 0x158e30285628ac3 0x15b22b2c5c30ac9 0x192c304456d8b86 0x161e32585868b07) (w 0x151a2c5c64b0b15 0x19342bd45478c9a 0x15fe326857e8af7 0x15f22a4c63d0a91)) (q (w 0x18f42e4457d8c7a 0x171e314860a8b87 0xb2a003c629000d 0x17e42af42cb8c52) (w 0x17262fc85d88abf 0x153a2e5c5f90bd5 0x17e42cf454f8bf2 0x15a62da85688b3f))))) (q (q (q (q (w 0x16922c7c5b50b1d 0x16d42d945a58b6a 0x15462da85508b67 0x110a220c2c50881) (w 0x11342204443858a 0x110e22684428883 0x242a226c18111c1 0xf342cf45b582ce)) (q (w 0xb9c1ba45d987aa 0x13422f5c0c3001e 0x11d440a45f98672 0x182605e87ca8c0b) (w 0x12f2305c1cf051d 0x153c2d146298aae 0x190e1c588d88c7b 0x192e26f838d09c9))) (q (q (w 0xd24326c85b02ad 0x205614c85528ca7 0xdd246cc4ef12f1 0x18a415548e18186) (w 0xab43d185068c53 0x233e10c88ce9217 0xf1a492c8f712d1 0xb541a1493185ce)) (q (w 0x53c04982ba928b 0x3240a6494b853a 0x255e06783c4929f 0xe8a407c80f0a69) (w 0xa4007496581b6 0x18862cf862092d3 0x189e253859f0c4d 0x15ee2bd861f08f1)))) (q (q (q (w 0x258c30fc0b9001d 0x19c00749798782 0x258c205840d0172 0xa4415c49818782) (w 0x262e08981549313 0x26361af830f0815 0x263e1568557097d 0xf1a304c0c30c11)) (q (w 0x11bc26549918056 0x265615486d09327 0x129a4cbc1710551 0x120423344a78c4a) (w 0x244c34c462585c2 0x266e4ad86d09333 0x18924cec2170575 0xd641694625888a))) (q (q (w 0x172e2e5860c933f 0x268629f821709a5 0x24524d1c53f1335 0x111424c49a5888a) (w 0x180e301865c934f 0xd0c02780170aa1 0x2b41b149a9868e 0x17b24d5c3a1074a)) (q (w 0xe9405683631352 0x12043d340ad8742 0xbbc16549ad8322 0x26ac1af85e90146) (w 0x1b9436986dd0742 0xb4c1b480a285df 0x26be172800e9357 0x14be25c852f0a01))))))) (q (q (q (q (q (q (w 0x26c625483130931 0xd1c1a1804f0621 0x26d619880969367 0x13ee2f880f109f5) (w 0x26022f8c0f71261 0x188a498c42d06da 0xc4c4d549818aa6 0x26b424089a7136f)) (q (w 0x18404b49b98f4e 0x10e4007815d00b6 0x17fc18182fd05ca 0x269c24f88290322) (w 0xd7c1b983ff0742 0x10aa4ddc2d5088a 0x10e24dec8630242 0x28a4dfc2a91002))) (q (q (w 0xef24e0c9a5059e 0x28c17087a70612 0xb3416789bc9387 0x26f61b680a3062e) (w 0x27160938317081d 0x10424e3c03f037d 0x176a4e4c127062e 0xc3c1a249a99352)) (q (w 0x103449f86989397 0x20bc49d83a306be 0x24ee30385fb0fae 0x127c0c881cd135d) (w 0x26aa4e6c445134e 0x27341898317135e 0x26be4dc89c106e6 0x269c0c882cd095d)))) (q (q (q (w 0xe8c41885009373 0x1a6421b80e70a4a 0x11bc0d386cf1276 0x3c17287a708da) (w 0x100c18983171356 0x27041af83731372 0x111443786d70dce 0x1b944d786e306a6)) (q (w 0x269c4d689b89063 0x1b5c4e083ff1376 0x11a249dc41510de 0x20c24d6c46d0602) (w 0x10e2418c6e51276 0x20c4370493b92da 0x28c16784f49063 0x87c47784e1088e))) (q (q (w 0x25b449b86ce92db 0x48c33d869902c6 0x1b7c16d840d0226 0x1b5c43786e51062) (w 0x1b94418896c935f 0x12444c9845c92db 0x28c1678915087e 0xd0c371834b0dc2)) (q (w 0x24fc208830f0a32 0x17cc3eb88030f8a 0x1b3c07383a50bee 0x26bc29b869912da) (w 0x1b7c16d86e510de 0x1ed249fc6d71062 0x1e8405683a106fa 0x17ec2ff8851105e))))) (q (q (q (q (w 0x25b616d8353086e 0x264e10f886909c1 0xa3c07382191291 0x14fc48a84970d32) (w 0x10ac09184130a72 0x1b8405182cd059e 0x25b437189930d9e 0x1b9c36b86df082a)) (q (w 0x20c449f86d30d6a 0x134a4a4c86f0dca 0x117421c846f0bce 0x24543e285ff087e) (w 0xb3c2f988290696 0x39c05183a5130a 0x1b5c4c986cf0dc2 0x14dc34c841510de))) (q (q (w 0x10544b686e31292 0x1b9c35a86d3127e 0x1b7c16d86e510de 0x137a2f3c6d71062) (w 0x103c147849709ea 0x107c4c3493f843e 0x2526091867b0d32 0x2724c3c5250871)) (q (w 0xaa4153815d03ee 0x1b4444985050a4e 0x20bc31f85f70b82 0x2640bb806e935f) (w 0xe44d78217013a 0x26ac37180710696 0xc4c28c83490686 0x3c207893f061e)))) (q (q (q (w 0xdcc1b486e7138a 0x1b842f988030dca 0xe8441485ff1292 0x1b7c16d85e706be) (w 0xe643786d71062 0x11bc21e834b0995 0x124c30b845d1226 0x13d414784df087e)) (q (w 0x14dc36f86e7043e 0x224c23789a08c2f 0x14941a585050a02 0x20a42ff8439087a) (w 0x1b9c4cc882f0c7e 0x14bc4b648938a6e 0x224c371835308e2 0x252401c86990c2e))) (q (q (w 0x1b9c35a86d30dc2 0x21b43e286e506d2 0x18fc41485ff0be6 0x179c1af83a1105e) (w 0x20c436f82db10de 0x268c29c40398dae 0x20a42ff84150872 0x10541fd896d0dc6)) (q (w 0x179c1af83a10072 0x1b4c41886df05b6 0x21bc36b86e70d6a 0x269c19685f48073) (w 0xe436c43fb888a 0x14be17383c48073 0x5543c585fb1291 0x28c17f83c7019e)))))) (q (q (q (q (q (w 0x58c08989310792 0x103434c81230cf6 0x1b94370842d06da 0x20340aa45e78072) (w 0xb8c3f9828e8c2f 0x14fc46088de901b 0x13ec26784cb03ee 0xf1c1828309019e)) (q (w 0x125c248880d077a 0x2454215812310c6 0x28c4de82cd059e 0xdb421689930dc2) (w 0x197412e87ae9063 0xef41e383e909f6 0x218c18787bb05aa 0x2454215843f0246))) (q (q (w 0x26f416682cf0dbe 0x1b3c37080a31386 0xdb421686e71326 0x1b9441886e306a6) (w 0xa2a01cc0390bce 0x13ee0e683e9823e 0xdd201cc0390db1 0x1b7a2f3c319001a)) (q (w 0x12bc24c46e78f4e 0x20c625184b88f77 0xc3c207434f869e 0x224e18d840e90df) (w 0x1b6a46fc21f0491 0x108416940398072 0x85c15e49138846 0x126419c84ae842f)))) (q (q (q (w 0x17562ea8580927f 0x25b619189499366 0xd4c28c83cf05b6 0x188423d43818702) (w 0x26be1e4851c9347 0xb4a4ddc31305a5 0x10da4e0c3e707c6 0x25f24e1c4170796)) (q (w 0xb4a4e6c46705fe 0xaf24e7c3ef07da 0xccc3c349d184f2 0x9e42904787871e) (w 0xbec4d149d38a7a 0x47420649a38972 0x275e2a885da93ab 0x14824ecc21d049d))) (q (q (w 0x277624389db84e2 0x277e13d803f021d 0x9ec32e80db0d9d 0xd2c26949e184e2) (w 0x27961d7846693c7 0xbfc4e683ab0145 0xef21d5c7a7088a 0xdb421680a30602)) (q (w 0x12144db89b893cf 0x26de1b984e4890b 0x5524f4c21509a5 0xcbc20549eb81aa) (w 0x33c1e349ed8672 0x27c610f828893df 0xdb41f380a30dc1 0x27ce37286d90072))))) (q (q (q (q (w 0x12624fac3531365 0x17cc3e2845d087e 0x269c36f82db0742 0x6444d5835f0626) (w 0xc2437086d90146 0x1b5c37283c908de 0x178434c49ab93e6 0xf2405183ef0cba)) (q (w 0x26cc48885d493ef 0x10dc4e183230a52 0x200c43685ff0a32 0xd7c1d085f31052) (w 0x1b4c36e835313ee 0x1b7c16d83c90db6 0x1b9401c89ab0756 0x180a2eac9f30dae))) (q (q (w 0xe941af80a307de 0x10f2301c3c90742 0x27de1e489999332 0x17fc4fb834b13d1) (w 0x1b8c29d86031052 0xeac36f82db0baa 0x1b5c37286db0072 0x2b21d5c9ab13e6)) (q (w 0xeac37045d59386 0x180e29e899a8757 0x1b9e16a82db0dcd 0xbbc2eb83cf0b85) (w 0x1b4c36e86e71366 0x266c21882ee9337 0xd844d4499b8dce 0x20bc17789b30742)))) (q (q (q (w 0x257c2fd84a310a2 0x1ad43698437130a 0x2024d4c3530dc2 0x10ec2af801902d2) (w 0x1e243ff860d08c2 0x253431586350886 0x13c4a484a3069e 0x1b4c36e8519068e)) (q (w 0x26a41e583cf06a6 0x1624221401985b6 0x18ac22e834f0103 0x157e2ef88511162) (w 0x139c0ae89890a69 0x1ffc328851d0876 0x18d4316853d04f2 0x64251834f0da2))) (q (q (w 0xf4c32e855f1292 0xb6c4d483cf0796 0x12c41a984850dbe 0x1b5c23786d30dba) (w 0x6637086d913ce 0x20bc3ff83810ba9 0x12e4315863510a2 0x6436f852905b6)) (q (w 0x1224371848506a6 0x1b7423789e70dae 0x1b8436c86b50da6 0x139424b880c8033) (w 0xef44bc87f310c6 0x10b44de89630146 0xc42051c93106da 0x5c164836113ae))))))))) (q (q (q (q (q (q (q (q (w 0xd1c05683a1009e 0x17ec428882f0f0a 0x13e1a98437130a 0x24fa164c27b0a3d) (w 0x2494207841309aa 0x14f430186d10546 0x14d413d85210a6e 0x194425e82c909ce)) (q (w 0x18042fe85c110da 0x256c21d84b10c0e 0x1e144a4830f0946 0xf2c1e783530dba) (w 0xf4c32e89d30da2 0x1b4c35a86e7009e 0x1b6437080a30dae 0x1b941d586db0032))) (q (q (w 0x18044b542c98072 0x274c36882c91006 0xd4c02783d30cba 0x1b5c37386b50da6) (w 0x6437086d90146 0x1b9401c86db0756 0xd864f089848593 0x19721c0c1b309a5)) (q (w 0xd2c1b083d304f6 0x1b8c29d85210702 0x28c36b86e70592 0xeac00c86e10db2) (w 0x28e01c86e50db6 0xc3c48889b90dbd 0x200c43687851292 0x12c437086d30dba)))) (q (q (q (w 0x237c36742c986a6 0x62c2a9825104a6 0x1b4423181ff0552 0x274c25e89a30886) (w 0x1974458862b0c1a 0x177c42885cf0b3e 0x266c1e783d30866 0xb242de85f305de)) (q (w 0x1ad436986dd06a6 0x105c294852d09ee 0x24c436b86e70836 0x1b8436c80a3082a) (w 0xe436d83ab0032 0x17fc4cc42c98dca 0x2652177c2ef1052 0x19742f289d30b82))) (q (q (w 0xf3c1e984331292 0x9441c0834b05de 0xb24371853b0a42 0x106c49886d70dce) (w 0x28c20a852d082e 0x1b7436c86e10032 0x1b6c01c86e50da6 0x238426f40198756)) (q (w 0x160c2a5403989ba 0xb4a164c4430147 0xf4c4b242ef8952 0xe06489840e86c3) (w 0x154a1d5c6410871 0x39c0ac41ff83fe 0x167c31c84ec8867 0x157e19688b4890b))))) (q (q (q (q (w 0x13722c4c1271251 0x180e1b385d589de 0x18b61b981250825 0xfc231cc3710781) (w 0xfc2320c2cd05a2 0x88c147465d8612 0x1b7619688bc8d6b 0x14dc36fc44512e5)) (q (w 0x1b8e1b989d48dc3 0x1482373c9190879 0x12fa406c48704f6 0x1fcc14448bd8852) (w 0x6600c86d491c3 0x148236ac0d511e9 0xe54279491184ee 0x24961c884f29233))) (q (q (w 0x11144bf49318a36 0xb405e800e92b7 0x152c2c581c492cb 0x25e60e6828a92d7) (w 0x76419383830b09 0x1a6a0ecc1350266 0x107c4b0438382d2 0xa6c20f88408b0b)) (q (w 0x261613186fe92c3 0x3a4c4c1c9051d 0x111424f499580ca 0x266e03f86ec9333) (w 0x268e1f08263137d 0xaa24d4c79703cd 0x152a4d5c261052a 0x7e40c449b983f2)))) (q (q (q (w 0x26fe10784d2937b 0x27561c8838909b9 0x7ca4ebc1b103dd 0x54c48049e1810a) (w 0x279e10781f082a7 0x1eca4f9c44513a9 0x14ec2ee49f79076 0x218606b88608bbb)) (q (w 0xc624fcc19908d1 0x27ee24f849b065e 0xfd61fa82cf07ed 0xfde34d81670de5) (w 0xa224fec21112a9 0x11c448549ff8446 0x1efc230490b83fa 0x6f404f47bf8a0e))) (q (q (w 0x148c3d087b49403 0x11c421b895f0bfe 0x280e25789a692bf 0x27cc4e6830905a5) (w 0x1fcc4db4a05888a 0x6640f74a07801e 0xa2c05f82869413 0x7c401481ee9417)) (q (w 0x8b42d1821a941b 0x283e10f8762845b 0x9642bb83eb0cd5 0x284e0c581e89423) (w 0x117a50ac8b108bd 0x62c2a247d38fa6 0x285e233846d08de 0x2866169838f0819)))))) (q (q (q (q (q (w 0xbb2411c8230559 0xf1c1e08a1b85fe 0x140a50fc36f143b 0xdb42724a218f42) (w 0x28960e988829447 0x93250cc8eb1431 0xa441444a278346 0x208e12c88229453)) (q (w 0x1bca515c53f09a5 0x63c0f44a119422 0x28be17082d2945b 0x230612181c11181) (w 0x79232bc1fd0cad 0x207411e47978f2e 0xac50d4a318b6e 0x11b250dc3c70782))) (q (q (w 0x2862519c0290056 0x28661e383c105c2 0x11b251ac2e10789 0xe2c2074a37805e) (w 0xdda51cc5ef06ee 0x63c3ae4a3b8716 0x28fe05e84e0947b 0xbba520c49d0ea5)) (q (w 0x139c40f42ef906a 0x291620185389487 0xcbe24d832f093d 0x291e29c83a90071) (w 0x29264ea84dd0626 0x1c323f2c1fd0fc9 0x1c1438487031156 0x165c0f547e58fca)))) (q (q (q (w 0x1dcc16d80e7031e 0x1cdc3a386fb0d5e 0x27c038815d0fca 0x128419e81910132) (w 0xd7c29c84990752 0x2754169846f0792 0xc240db81bd09ba 0x165e16d83468323)) (q (w 0x9fc15b8a490321 0xb4c28b81c10392 0x137c18481b713aa 0x52c15e829e8323) (w 0x1f9651e86f28a2f 0x2754184832f05a5 0x28f607383a29157 0x1a220c8c1911155))) (q (q (w 0x9ec1f948ab8536 0x1fc3514a49859a 0x1f0e3e180189497 0xdb45248a450f75) (w 0x13740c8851b13aa 0x6464ea84dd148e 0x27323ddc41f0871 0x137429c83a9090e)) (q (w 0x126419a835c948b 0x13741d480390806 0x1e72201c30513aa 0x100c29c4a4781aa) (w 0x146a0c8ca450322 0xb4c24688350366 0x17341d480391362 0x64626e89d50322))))) (q (q (q (q (w 0x2312201c0e711e9 0xd4c1a241918322 0xd4c0fe8702948b 0x126a524c4b90976) (w 0x177a526c32f095e 0x1fc34e485990b2 0x153c2c64a4f8e06 0x294e105871294a3)) (q (w 0x7c40f7805f12d1 0x282e1458a0b14ab 0xf241e883c10d45 0x192c27a4a578a6e) (w 0xcd42564a5989be 0x296e26684d3095b 0x104a1d5c3ab0a09 0x26b41754a5d8186))) (q (q (w 0x2986222846c94bf 0x298e38682db0e09 0x7ba532c44508d1 0x11b2533c1b3035a) (w 0xf8432c4a6985aa 0xf843344a6b8d2a 0xdc450e4a6d8eb2 0x104c475831a94df)) (q (w 0x29c60d0824e8637 0x1a1a539c1bb08d1 0xb6c3764a75883e 0x27419b806e94ef) (w 0x18c4314a79812a 0x29f601f810894f7 0x29fe0e3808303e1 0x1d32540c1c913f5)))) (q (q (q (w 0x7245334a8394ea 0x14f413b82bc950b 0x27fc06084e0950f 0xf044b180f89513) (w 0x2a360cb89e09517 0x3a547c1c7001e 0x7c4548c0850106 0xa2a547ca8f1527)) (q (w 0x81c5064a95853e 0x28c651882a6952f 0xcd418384c506b9 0x9c01681f2898b) (w 0x92454dc5e31533 0x6c428d4a9d849a 0x13cc1c8883c953f 0x1a424c4aa1953e))) (q (q (w 0xd4c21d4aa38936 0xe842cd8342954b 0x2aa623f84cc954f 0x932555c9230cb5) (w 0x156c2fb4aad8762 0x2ac61ad82d2955f 0x21d2559c1230819 0xbfc3d34ab582ba)) (q (w 0x254c2724ab78612 0x121c2344ab9888a 0x11144a9849e9577 0x28662168a18957b) (w 0xc6416885eb1229 0x1a741a98aaa8bd7 0xe6415b86a7021a 0xda446d84dd0a6e))))))) (q (q (q (q (q (q (w 0x111418982d3140a 0x17ac35186a105aa 0x120c0dd81b70d5e 0xb94012802f12fa) (w 0x1fcc142869b05ce 0x1a4222821f04fe 0xbac00583748bd7 0xb9c1b8800e940b)) (q (w 0xb4c1898a049557 0x17d41b9800e957f 0x2aac55f82cd05ca 0x1a42f584e50c96) (w 0x3a24ac445092a 0x179c1b985eb862e 0x2afe40481e88bcf 0xb8417285e71229))) (q (q (w 0x111424a832f059e 0x2ec50c82ea9583 0x3a50cc00b017e 0xc5c1b48a191236) (w 0x2b04169864b0936 0x1a942228495065e 0x111455e864a892b 0x6dc0de80989433)) (q (w 0x2b060e6849e957b 0x2452561c445092a 0x11141738aab1432 0x281448a4a19892a) (w 0x246c4d34a05888a 0xbac502844505a2 0x281624a8ac31432 0x262562c2d11235)))) (q (q (q (w 0xb4c19e8335036e 0xbac5198025158a 0x111424a89a712fa 0x218c0328a18866b) (w 0x125424f8a05066a 0xdcc48a4335888a 0x125427a8038892b 0xb841728ac3001e)) (q (w 0xe62228335059e 0x179c501853b12e5 0x111416682ff05ca 0x25f219ac03909de) (w 0x2aac19a8495890e 0x2ae219ac039088a 0x111424384690062 0x13bc169832f0072))) (q (q (w 0x1fca502c4450072 0xcd42728a0505ca 0xb9424a4335888a 0x137c55580c3001e) (w 0xe4222833509ba 0x11144ba8038866b 0x281629d8a4c892b 0xcbc16982ff12e6)) (q (w 0x2422284ef12a6 0xcba50cc039066a 0x14ec55184af12a6 0x111424a8a190322) (w 0x125601c83350012 0x21cc0d581af0131 0xb842f34a1980b6 0x2424f832f05a6))))) (q (q (q (q (w 0x125432584e5066a 0x227450c45e7888a 0x121c2348069134e 0x111401c83350bce) (w 0xb4c41a89729433 0x6ac50c84a90a76 0x1a44d3848708d2 0xcd424a864b0bce)) (q (w 0xe64ad84450072 0xf241e885210d65 0x12561368520866b 0x179e1e883d70cd5) (w 0x179c33a83d30ec9 0x1cfc1f08666934f 0x1a9c1f0865a9433 0x269c50c874a9557))) (q (q (w 0x19941e9872a9573 0x1acc1f086a69587 0xef4180864e958b 0x1d7c1e9866e958f) (w 0x19cc1e987629593 0x2b3603081ee9597 0x1a7432d853d1589 0x2b3e10582bc958b)) (q (w 0x1a8c076836f14ad 0x3c40874a5787a2 0x2b340f9403b8076 0x2b4601c86b0959b) (w 0xe441774ad38d56 0xbbe2908a5b0a36 0x2b560db81b103e5 0x2ae24f5c15f13d5)))) (q (q (q (w 0x178a56bc3c90a42 0x2b66144828b038e 0x2b6e20a840d1505 0x18ac21b85290979) (w 0x10da56ec8510bf6 0x163c2ed4adf8a52 0x79c02a8311038a 0x129456f86070ab6)) (q (w 0x71256fc4bd0946 0x176c2e1858f030e 0x15420d83110bae 0x1ffc0f389c3086e) (w 0x2b7c31b86350ab6 0xd141a382c105ae 0xae20c3c35315ba 0xae613c829d0a7a))) (q (q (w 0x170e3c585fb0f75 0x1ba31ac8e702b1 0x1fc0ad4add80ba 0x2b861a9843c95bf) (w 0x125240bc42d102d 0x179c50c44958a7a 0xae60ba82b88bcf 0x274250cc53f0a71)) (q (w 0x3dc53849d18a7a 0x28461508a1094e3 0x1782229c4530909 0x1b842e6448587a6) (w 0x1b860b789608bc3 0x2a22302c44f0c09 0x5dc4a549618446 0x268e0b889a29297)))))) (q (q (q (q (q (w 0x25ea4c8c0271321 0x10e24bdc7a7088a 0xb6c2304a898ffe 0x1c40c581f295c7) (w 0x2b9e195831895cb 0x1122574c221049d 0x18c0f84aeb89b6 0x26064c0847a95db)) (q (w 0x2bbe3b884710ef9 0x104a52fca5f08d9 0x134a578c44b09b6 0x7245054af3811e) (w 0x2bde05c812895eb 0x92a57cc0b90511 0x87c52c4afb81e6 0x29640ce844695fb))) (q (q (w 0x2c0610f88df15ff 0x1032581c41f0d4d 0x10b429c4b058f0e 0x2c260d588de960f) (w 0xa22585c38d09e5 0x137252ec12514ba 0xdb44b14b0d86da 0x45c08a8550961f)) (q (w 0x2c4e091840e9623 0x2c5616d8951074d 0x5740b789430d39 0x2c6618b85ee962f) (w 0x7d258dc2db0d41 0x87c1434b1d810a 0x237c016824a963f 0x84415b4b21843e)))) (q (q (q (w 0xf1c17f88b49647 0xb6c1d348b58782 0xa4013824c964b 0xc1c1828520964f) (w 0x2cae04181f49653 0x7d2596c21f09e5 0x83c0f94b2f8342 0x2cce07a824a9663)) (q (w 0x93245dc8bb0f69 0x125c2084b35833a 0x73c27286a50856 0xfcc00680bd059a) (w 0x14e408283b101f6 0x125428d8391124a 0x6c40ca819b053a 0x6ac15e82830496))) (q (q (w 0x734356410584d2 0x11c427388ba966f 0x3ac35784e11556 0x24a400784cd12ca) (w 0x2964580843f0926 0x62c08286b30d62 0x1aac0d881ab0336 0xa0c134824b033a)) (q (w 0x125c31686a4820b 0x3c0e786b114b2 0x41429b853d166e 0x117a082c1950336) (w 0x49c35248bb88e2 0x41414780b9001e 0x4160cd82690496 0x41413488df0d61))))) (q (q (q (q (w 0x2aae4988494820b 0x4124eec93113b9 0x814504410590ce 0x2c5c13a865a9673) (w 0x2c5e14e867702da 0x117c351843f1619 0x2cee27384f907a2 0xaf259ec12514a9)) (q (w 0x1fac0f88a67011e 0x14fc1098a5b0d32 0x10fc58d8462967f 0x2b25a0c0390d56) (w 0x2d0e35080ad85b6 0x64435984e91676 0x63c58386a31682 0x1a9401c86ab167e))) (q (q (w 0x128429a84e70d62 0x1a5c34f84cd14b6 0x84c082869b0522 0x17ec3c4882f10a2) (w 0xd2c21d85fd0ca2 0x1a9c20f853f162e 0x2d0a59dc29d0cee 0x1a8c1e8850109d2)) (q (w 0x1acc35586a5160e 0x2cec23784890906 0x17fc428882f0f42 0x1a7c1a5843b0bf6) (w 0xa7433b841f0d2e 0x13a6353853f162e 0x141c12e81790cb5 0xf4421c85ff0f42)))) (q (q (q (w 0x1acc3528b070d46 0x11bc0dd8489057a 0x41434d84e909a6 0x84c14e8677083e) (w 0x416353853f162e 0xb5416d88170d45 0x13a6290846f08c2 0x25244e9846f069d)) (q (w 0xf2c1e786b30cb6 0x13c1e483d107a6 0x1a9458386a305b6 0x17ec300885110da) (w 0x1a5c34f8353154a 0x107c58b86a10d52 0x1abc14e86770d4e 0x3a1a7c6ab020a))) (q (q (w 0xec1b686019632 0x2b141e88a570d46 0x1ab44af86a50792 0x1acc35886a106a6) (w 0x14dc157853d0566 0x107c15086ab069e 0x1abc14e86770d4e 0xe4356403b820a)) (q (w 0xee01d81058d62 0xd3e28d89250a41 0x2ce24e9c277090e 0x36c2a24a578392) (w 0x218a2a2c25d07ae 0xa9a562c06500d2 0x6541264b179036 0x10b43964b3b84de)))))))) (q (q (q (q (q (q (q (w 0x1ccc0c786ec967f 0x2d0e3c981e89683 0x199a310c62108f9 0x1bba5a2c0e701aa) (w 0x2d1e5a2865f01ae 0x2d260c780d50cd9 0xe5a5a5c80b0bbd 0x20241a24b4d831e)) (q (w 0x63c3bb480983ce 0x22d42064b4f8dfe 0x2d46216836d11d6 0xc061808309102d) (w 0x2d4e17e8305102d 0x190c40b8465158d 0x218c18082d30abe 0xdb4216840d11d6))) (q (q (w 0x119603f87b88603 0x1fc1a44b55954a 0x9025acc2db16af 0x178c1e04b5b81ce) (w 0x127c575828e96bb 0x14dc2f78127039a 0x1d3422a875f15d7 0x1d3418b875e96bf)) (q (w 0xa9a5afcb5f16c3 0x7f40c78b638f2e 0x117c27388ce96cb 0x202c45885030fea) (w 0xdb439f48cf8f42 0xa3c24b88ee96cf 0x14dc092862d06e6 0x2bf4286890e96d3)))) (q (q (q (w 0x7f40b2879c96d7 0x14ec29e87610e12 0x1d8429f870896db 0x2ae4430894702ca) (w 0x1fc16d8b6d0eca 0x19ac3ed86db0e5e 0x9c016873f0d4e 0x94406780f701de)) (q (w 0x3c5908b6b087e 0x1d343af8a0f16d2 0x93a4a3c76316be 0x3c4a38b6d8336) (w 0x283c5af874d16d2 0x25ba4a3c7630ebe 0x58447b8b6f8f1a 0x44c09186890d4e))) (q (q (w 0x1b6c1488b6496e3 0xa3c4c482890382 0x1c24587873f16e2 0x14ec29e85150ec2) (w 0x1d7c3b1874d0a6e 0x2d9612889470de6 0x6ec489835b099d 0xa7c20785410366)) (q (w 0xa2424b8493055e 0x1d343af8537051e 0x13d25b9c76314b2 0xdb458784e10722) (w 0x226422f4b758a6e 0x72436d818f16b6 0xabc3b0828708e2 0x1cfc5b887090a7e))))) (q (q (q (q (w 0x10fc5b986a716ea 0x1d345b2876514b2 0x251c379875f0ec6 0x1fc397489984a2) (w 0x7ac5b9c6a716cb 0x63c11e85ab1032 0x1d7c0e081c90db6 0x86412889470de6)) (q (w 0xc3c4084b759132 0x2dde16d8b5908c6 0x200c3e286a70e5e 0x1b6c0c7823d0b56) (w 0x1bcc3af8b7514ce 0x226410c8251128e 0x41c16a803296eb 0x10fc13e846301e2))) (q (q (w 0x139c3b084dd0a7e 0x18fc283850508e2 0x63c2d5881d0f8a 0xf243ed86db0f86) (w 0xdb458789911166 0x14dc3b28b750e7e 0x1bcc3af87630e9a 0x226410c8251128e)) (q (w 0x9f60e081e4820f 0x16ac14888190516 0x63c0fe823d1462 0x1f0c54286da8f87) (w 0x1c24587873f16e2 0x14ec29e85150ec2 0x94444c8219020e 0x1d7c3b1874d0a6e)))) (q (q (q (w 0x1f6a083c9470de6 0x1f0e1b689911166 0x55a44cc1c9152d 0xaa42db878b16ca) (w 0x1a24353829b02c2 0x133a5bac1130246 0x5943ce849103ee 0x1a9c48a854100fe)) (q (w 0xe3c4e0872f0cd6 0x23ac06780f10f0e 0x218c5a88301081a 0xdb45878a1116ea) (w 0x1c2444c86db0a6e 0x10cc152824096eb 0x156c3eb85af03d2 0x39c03f8b590bca))) (q (q (w 0x1cbc3538b79831e 0x1b6c29b8413061e 0x1cfc37987091132 0x1d8c3af894716ea) (w 0x7f41554b7b8e9a 0x1e2c3b085b716fb 0x58407381550a76 0x1a2435385770536)) (q (w 0x1bcc089812316e2 0x2c943974b718e12 0x5642b98b7f9052 0x2d940738b7b06be) (w 0x1b6c5ba873f16e2 0x1d8c4a386f31132 0x16b25c0c74d0ebe 0xa945ad872f162a)))))) (q (q (q (q (q (w 0x2dc45bd835f031e 0x39c38488990db6 0x251c5ba873f0de6 0x2e043a687630ebe) (w 0x7a45bf8594854b 0x1a9c0738b65054a 0x2dc45bd835f031e 0x226436d8b750e7e)) (q (w 0x251c3b1875f0de6 0x17645b342a58e9a 0x236c3068501122a 0x10fc22183250a46) (w 0x18ac22f84bf0976 0x16543d587a11162 0x1d6c38e8b6503d2 0x11c43b1874d0a6e))) (q (q (w 0x14f43b2853f0ec2 0x1bcc0c786a7054a 0x288c39f4b15928e 0x126c28085d9050a) (w 0xc9425085230c1a 0x12fc25d843f0886 0x1e84458862b08be 0x1d6c38e85950f56)) (q (w 0x11c43af87630e9a 0x14f43b2853f0ec2 0x14045b281e88a03 0x63c35382a5162a) (w 0x1272280c9470de6 0x1bc19e85d98626 0x6fc183848e962b 0x2c5404a809f0052)))) (q (q (q (w 0x5e401a82b50506 0x209c4f54b158246 0x2c5433580d504ba 0x1d9408981230d12) (w 0x70421f8a4c962b 0x20643e281eb08be 0x8f406e844c96cf 0x22d25b8c5030482)) (q (w 0x23ac073873f019e 0x14426d815b081a 0x7040e2828f149a 0x117c30d855b03d6) (w 0x152c307858b0886 0x16ac5b882570aa6 0x2d945b386450aea 0x14040fb81fb162a))) (q (q (w 0x14dc361875b031e 0x1d8c3a68b5f08aa 0x41c4a386f30ebe 0x1d9429f876108e2) (w 0x41e35382a50a7a 0x2832280c5370f85 0x41c36d81c9040a 0x1392083c75f054a)) (q (w 0xdcc35a82a5892e 0x3c3f981250c5a 0x1d343b1875f020e 0xa92083c53716be) (w 0xa9629b862d06e6 0x1f0e12c81650551 0x132624d84c91499 0x92a4a3c19b0499))))) (q (q (q (q (w 0x28fa506c221147e 0xcf42574a3f8bc6 0x9b61368248962b 0x2442554c53b1551) (w 0xe5a488c53d090e 0x6d404b4b5f80fe 0x82c15d4b678136 0x2dd610f84e096e3)) (q (w 0x195e12c88a30cad 0x30c451c0bb0781 0x65c0f94b7b8a6e 0x2e06497872a96ff) (w 0x10fc25084990e89 0xd4c3954b83861e 0x1eac31584bd170b 0x9240c58b8783ca))) (q (q (w 0x10fc10f84df0a1a 0x14ec3a381fd0e7e 0x2e265c1853d0e0a 0x10fc0e0849f0e89) (w 0x63c5c34b8b861e 0x2e0c5c58b890dde 0x14ec3a381fd0e7e 0x1d1a5c3c53d0e0a)) (q (w 0x1e143954b89970a 0x18ac5c484bf08ae 0x7942cc87ab100e 0x1cfc3a3870503fa) (w 0x1bbc0c7853b0a7a 0x1cac1a9873e9717 0x7943d5862b097e 0x1d2c23886ef031e)))) (q (q (q (w 0x13ac10c87ce971b 0x7ec2a9825714b2 0x1afc3a08471171a 0x1f3e3a586ef031e) (w 0x86432485af0fe9 0x13ac52c8503171b 0x10fc221860f0aa6 0x1d2c35f87410e92)) (q (w 0x26aa5c7c53f0e0a 0x183c2a98295101e 0x214c1a1480f8886 0x133c395834b1723) (w 0x5a440784a11706 0x1cfc35f87410d46 0x202407c53f0e0a 0x203c1ec84750836))) (q (q (w 0x1d2c3a0871909f2 0x115e22b846f0e7e 0x13ac52c8b8d0a09 0x1d24221860f0aa6) (w 0x20dc0c78b8f08ae 0x10fc35f87410dde 0x115e29f87050e96 0x1a8a23acafd0e91)) (q (w 0x1c1439f84f982d2 0x7e423a8456901f 0x7dc29f8705087e 0xb2627582c888af) (w 0x25a25c1c29115e9 0x127c0f781f1062e 0x1cf452c81c90446 0x2e3636b89698e92))))))) (q (q (q (q (q (w 0x10fc3a281f708ae 0x105c2cf44578e8e 0x2e4e1318996971f 0x1d1421f820f12d1) (w 0x2ac1204b958e8e 0x28c42db821b103a 0x86452c4b97854e 0xa5440a4a319462)) (q (w 0x183c0c78a31102b 0x1d2422186ef106e 0x10fc35f874108ea 0x115c3a3853f0e0a) (w 0xa9a22bcb950dae 0x13223d1c5070f46 0x20c24b4c9690392 0xf74040483186aa))) (q (q (w 0x2932518c50707b2 0x11d43e78b958382 0x110c30789690dae 0x12c43a2843f0e92) (w 0x724526445788ae 0x139c48787488f9f 0x7cc04287f29733 0x13e41564b9b959a)) (q (w 0x2e7e11189b6973b 0x7945d0c04d0389 0x12f422c81e9094a 0x183c2c78b89097e) (w 0x21b43e786d70886 0x10fc2db85bd0f56 0x115c29d87470e7e 0x1a457544598e8a)))) (q (q (q (w 0x237c3f08965149a 0x2e545c54ba391de 0x1d245c3873d1746 0x1b5c5ce825108aa) (w 0x14f438284590f9e 0x1d1422b853b0e7e 0x1f3c36b4459887e 0x1d1c22c8b8783fa)) (q (w 0x1d1429d853d0e0a 0x173a22bc457087e 0x7a222cc41b082e 0x25025c5c1e51742) (w 0x106c5c7494187ba 0x2e862508aa2971f 0x14dc3e785cd12d1 0x11ea5d1c745087e))) (q (q (w 0x148c25d84bd06ae 0x2e2c0c58aba88f7 0x163c3a1843f094a 0x1d1c22b84410c1e) (w 0xd5c5c74ba58a76 0x11ec5d28535097a 0x1c6427b853b0e8e 0x160c30e860d0e82)) (q (w 0x16dc3d584570882 0x16f443685b90ca2 0x62c4d6447b8dae 0x20dc1b48b9705a6) (w 0x13ac5cc84dd0dde 0x115c3a1843f09ce 0x2e5e3a587490542 0x2e6628183dd08f1))))) (q (q (q (w 0x2e5c57e88370a0a 0x1d2c2a084b11362 0x2e8c3a4873d08f6 0x16943a282a1087e) (w 0x11042c1861d0c1e 0x16ec3d0873f08ae 0x183c35f8741102a 0x93223dc4570882)) (q (w 0xaaa0d3c1a701de 0x13e435f8741102a 0x1104307873f08f6 0x2e1c3a3447b88ae) (w 0x1d1421f8b8c8b4b 0x9845cc881e970f 0x2e1c0fc89b90592 0x160c30e86bf0e82))) (q (q (w 0x1e840fb84570882 0x17343a584b10b76 0x11ec2d2873f09f2 0x187629b843f0e8a) (w 0x2e0c14a89b90dad 0x1d1435f87410c3a 0x7dc22b84410b06 0x68c41b461d88f6)) (q (w 0x7245c181ef0552 0x13e44d589b90dae 0x16942e6873f0e96 0x14dc35f87410c3a) (w 0x1d141508743087e 0x7dc22b84410b06 0x47b88f6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(12,1425454),(28,133606435250206),(29,12953559070),(33,14228750473),(39,2292152473388800991629416713437218),(64,3689794717289609232450),(81,1598832846787936290),(86,56831271399655020895491023859905740834),(130,1892382),(131,17247821920),(158,14832328853),(169,1967611635298214628990811881299983),(195,279803768576640410459081924622),(196,1819509228529090594),(200,77380440032896890051510454),(201,1324114369164140550),(211,1040432681274515591),(226,163830185680906),(236,212523165492200682788326650029407069528578917757329434),(255,123616834470152191827386402),(256,106114818744474),(267,1153054008711512224),(269,168228769128466),(278,222109200965650),(306,297135834677153679078179749912),(310,1121502422369714342),(318,1360181098931675174),(338,77682450086326068219043987),(348,136902150955161),(356,4464639041976339365922),(357,14794739153262386675778),(366,12027736546106405347334),(367,12027736550504451858438),(375,77380440019382792432844976),(384,1094502817254269082),(392,181424519471114),(397,8634076146023963771018),(407,129207784546474),(410,77379812573302132136665118),(423,1153058410046750904),(432,12618009843415447429145),(433,185823102918674),(447,29319698112943135964528654),(448,8191340768109532520602),(449,819708462857895969),(459,14508844000472858901004302),(461,73752592536779443454320793),(469,36574286124867380446691360),(500,103365502804107),(506,136354006220952),(507,100059182276633),(509,8966180598543021744346),(513,26296202859679909463449614),(531,14832844956),(532,3023201),(537,10551929453568162258958),(544,23757373539),(545,2900067),(550,64324853137426),(553,36272091504896278249619508),(555,1157542758891413590),(556,15052993577442286829634),(562,13023757126250176700438),(570,1117016966764617814),(572,1621357445551800392),(573,1157542758622871617),(574,1621361844068098120),(578,3579060207452397232153),(586,1121523865061171383),(595,1783487032405360684),(598,15906717905),(610,15906709713),(612,1157554312018534570),(628,487326889777570693352502436104439022796830),(630,1675405039931916340),(636,963823652343128097),(637,129205234016395),(640,77682450086326070702104711),(651,5192841609280647367183311247147148),(652,100949475365906288218857546),(663,8523395679932774531207),(673,14351864145614343323654),(674,4464580488031405129753),(675,14499438098204019736582),(676,14647012050793696149510),(677,1747451634491162658),(678,3689583029963033165842),(679,14942159955973048975366),(680,15089733908562725388294),(681,1842027226665943074),(682,64680778336666088972140558),(683,3023169),(684,3514655),(685,3547439),(686,91582698169463164836765710),(687,121510599155912),(688,3449113),(689,3514649),(690,3547417),(692,3350811),(693,3416349),(694,3547421),(695,124828527067180799864594446),(699,1116998272918749241),(700,1950141653927059470),(701,277330306866276256178634063906),(702,1787984031137497122),(703,14499591248083033849922),(704,14315123807345938333762),(705,3187043),(706,3579064702804747878429),(707,3186983),(708,1094503916765634699),(709,3186987),(711,3350827),(712,10551974489564368805902),(715,12322888959833724805134),(717,2810191),(719,14942313105852063088706),(723,2892087),(724,1400655222267117600),(727,3547447),(728,77380144830941365928329350),(729,3350841),(730,3579060201952221806617),(736,3547457),(737,1292586425275121693),(738,13208413754460270772294),(739,3285347),(740,3318091),(741,2908499),(742,16712081630),(743,15052993570294320398402),(746,1121529913046376658),(748,1062978719374221482),(750,1121528814205984976),(752,9187573055923731357912),(753,98416425255046),(755,117657945710681),(757,1058466322579603590),(759,999919527894007947),(760,8523395679382683443335),(762,1062978719844090060),(764,9445818454759481909424),(768,8670969634171382808710),(769,1121529913046393045),(770,2454431560583041301546289728946210),(772,14161469587),(773,1053940181017772170),(776,2941281),(778,2941263),(779,29319845686869884500394006),(783,85222285721734),(784,297139463225707137219013705794),(786,8966203116541158547657),(787,277331515718236839119298248748),(788,34156139261156903793066016),(790,1094496769940209811),(792,864757652734271518),(793,36574286084320138514137113),(794,29319845722898681519325198),(796,8966117537701803770003),(798,11326598117525976858630),(800,136354006221005),(801,133605831188693),(803,8670969634721743126733),(805,133605831123122),(806,1508723469435748366),(807,8486502191785355919560),(808,3416445),(809,23879015370781403396653070),(810,11437373169657520209951),(811,279794095952431733781381193750),(814,1117020815256895700),(858,133602072543379),(874,16926990841650492131713038),(878,121510196502728),(879,9445854495652940931288),(880,436897546729029661),(881,8966117539901095518355),(883,36574286156395326617550880),(962,12322934001327489499206),(963,14832836817),(964,3383655),(965,3383583),(966,2629919),(967,1445673074652561430),(968,2548015),(969,2941231),(970,1117019159009239136),(971,1445681871819456550),(972,1616858794464968760),(973,2941215),(974,19647110820264355939139598),(975,11945877531),(976,3449209),(977,36573843362462369485094960),(978,1697919189174255696),(979,1094503917638443206),(980,119311441690777),(981,3383599),(982,1544788004676763680),(983,299615645461932312132019552281),(984,36574286124865180886564896),(985,12986944725439260139551),(986,13872496542763753201752),(987,1589788262728417302),(988,1589788262728384526),(989,1585320401054203933),(990,101167352135815),(991,36573843430029008950460454),(992,116560246309013),(993,11806208974138932191257),(994,3481959),(995,1914086473058533414),(996,100617260687510),(997,12282380438),(998,3088695),(999,131957167767727),(1000,119311240405195),(1001,1661885444017373222),(1002,1094475876802961555),(1003,3547423),(1004,1950076232918056974),(1005,129204361674894),(1006,11142297321521979711530),(1007,10335264811),(1008,133603012305046),(1009,828762948495417479),(1010,1035927976296177703),(1011,11806425149669892284448),(1012,2482463),(1013,129204092256286),(1014,8191322754810400415879),(1015,127006882062514),(1016,1044962120431952007),(1017,133602676392070),(1018,11437526296992653131814),(1019,101167351931027),(1020,9445854489604284416153),(1021,1445673074652528654),(1022,19647258394216945615552526),(1023,3514721),(1024,2892097),(1025,3481935),(1026,75263048690878600000471176),(1027,3514703),(1028,24181431311148993462222862),(1029,3449143),(1030,1153058409308422297),(1031,117660629778465),(1032,129206173646947),(1033,10537361542),(1034,1842027227538497570),(1035,1094495120471548102),(1036,3481903),(1037,1445681871819423758),(1038,3383607),(1039,36574286084320138514333728),(1040,2629943),(1041,19647073926779507122053142),(1042,2810167),(1043,1292563883072208918),(1044,3449175),(1045,2810143),(1046,1292581477405999126),(1047,3383639),(1048,1657386792259428429),(1049,2547999),(1050,1153054010322264240),(1051,9150548936445525671993),(1052,1117010367546597430),(1053,2892119),(1054,1153058408301527207),(1055,12617924747),(1056,29319845722916825407553568),(1057,96218744242310),(1058,770195809622556718),(1059,129204428857510),(1060,129758144315567),(1061,1153054008711315609),(1062,1094504467595583658),(1063,19647258394225192422604814),(1064,3383631),(1065,1508759207657734176),(1066,1589814654229069838),(1067,1540350375411367958),(1068,1508763056686546982),(1069,2744607),(1070,9187528005075795230806),(1071,121508719665298),(1072,26599578080260235488075790),(1073,1094495120404332698),(1074,1040432130981970062),(1075,12282388510),(1076,16645005533),(1077,13208413754460270542886),(1078,3481969),(1079,999920078253408331),(1080,72846304000435343800713352),(1081,16108069073),(1082,792727553399939208),(1083,1035947773276839975),(1084,67103316034431699526033558),(1085,9445795929612371230750),(1086,7969930299079227023496),(1087,1400645325454360590),(1088,2028448957264014187361744988487686),(1089,247607957051759257103510880262),(1090,13872496542762679066649),(1091,119307481817234),(1092,1117021363333701687),(1093,19647258394225192691040270),(1094,121510196510876),(1095,1441255788969918496),(1096,1116976274834137143),(1097,70730351792736861997449354),(1098,13872496542762075086873),(1099,13208332681418425950255),(1100,15772016775),(1101,129207784136843),(1102,129207784038539),(1103,13872496541113814548536),(1104,1360165705768886314),(1105,8191327264458147258515),(1106,19647258430258388293386262),(1107,999920078253867155),(1108,1103514963975757970),(1109,85768349950013),(1110,9150449786876590481433),(1111,12282175623),(1112,3449191),(1113,999917328870465671),(1114,8191349782456284315798),(1115,140753663525072),(1116,1400645875545751590),(1117,13208413754460270772262),(1118,1589832797848731696),(1119,13872496542762007986201),(1120,11437674910281992814614),(1121,1153058408301527145),(1122,140754200461528),(1123,1153058408301527217),(1124,1914056233065988110),(1125,134154512908366),(1126,140750441906336),(1127,8539496118570289373311757392994342),(1128,133602945056918),(1129,133602945089690),(1130,119311374540934),(1131,8966117539351138853014),(1132,9187573055923462799573),(1133,8966135555399117086874),(1134,12986944727638752886809),(1135,133603012305062),(1136,1094478073879937158),(1137,1292581477406097430),(1138,26599578134303431016529942),(1139,1292586425544015904),(1140,1153054011597365424),(1141,999919527894032538),(1142,10551929440923711389721),(1143,133605831098551),(1144,1099011915513651410),(1145,8634076146574324023500),(1146,16926990841650492131688462),(1147,1441187618644819997),(1148,15906717917),(1149,132506990739649),(1150,9445854494553160679600),(1151,9187564043226112983216),(1152,29319698144468883111936022),(1153,1153027619828244633),(1154,128656552321195),(1155,1292586425275514912),(1156,29319698112917294823981070),(1157,299615645461891771489036132384),(1158,7933050323380293140618),(1159,134156727894199),(1160,136904701575361),(1161,121510733349021),(1162,1117026313418997970),(1163,69521204589670402100478086),(1164,16443654365),(1165,1067480120448090247),(1166,29319698112943136233275424),(1167,1544765462205054998),(1168,1292563883072307222),(1169,29319661219450040407744537),(1170,16443654361),(1171,72543076349276516007379080),(1172,1094503914349478027),(1173,29319698112917294823981078),(1174,133602944925831),(1175,13577312604388730871887),(1176,9445854495102983676088),(1177,132506655146150),(1178,26599578080260235488083990),(1179,26599578080272879938953242),(1180,132506655146167),(1181,29319845722928921511723030),(1182,13577312604388260962352),(1183,1080993118353596618),(1184,12987052816778052313120),(1185,140750441873568),(1186,1504311682318065738),(1187,101167351906439),(1188,6774572421017909044438524787998786),(1189,9445723872569230336154),(1190,34156139369264188121284678),(1191,66498779238544706291056793),(1192,3514711),(1193,1094503914081181830),(1194,1153027619291398297),(1195,999917878962077719),(1196,120406926311558),(1197,133606435250374),(1198,1117010367009726510),(1199,36574175471427285001371728),(1200,134156727582867),(1201,999917878962176135),(1202,116009685147786),(1203,1950088878576943126),(1204,77682634553770656021209174),(1205,3689583026114675359754),(1206,55497297295262840561903855236347904066),(1207,10551929453568162258970),(1208,106115154460838),(1209,1153058409308504280),(1210,136904701657271),(1211,936845488912662561),(1212,129205233991819),(1213,8966176093294126874824),(1214,1044962122311319752),(1215,15503999174),(1216,297137347494842340577020051490),(1217,8966203116541158539464),(1218,9150404751430072582169),(1219,1585331396774920224),(1220,129204563075226),(1221,1288114707726852118),(1222,999920078252826699),(1223,34155991687204313848217632),(1224,999917328870269063),(1225,1117026313083437239),(1226,94018647244934),(1227,11806353092076122865689),(1228,1094503917571096746),(1229,819684822149750799),(1230,1153054008711544992),(1231,132505379938504),(1232,132506722107585),(1233,4464548965583463874585),(1234,9150679564477508780242),(1235,136349643120727),(1236,1445681871819456526),(1237,1441218405574549536),(1238,127008761258150),(1239,1153058410180575321),(1240,1085496717980950733),(1241,12323911273100780077126),(1242,7674768884197953224840),(1243,1094498968963268755),(1244,117269494144196338226946082),(1245,1058466323184050376),(1246,122105197422654854925770786),(1247,1153054011328954543),(1248,136903762043084),(1249,1585320400987529296),(1250,1058467972988493963),(1251,1044936280432230553),(1252,1058466873409683595),(1253,1504313881341321230),(1254,1044962122311344342),(1255,136903761952921),(1256,1121502421899804825),(1257,1153058410046742721),(1258,133605831155925),(1259,128104917229738),(1260,100616455241875),(1261,1153058409375531191),(1262,77380440023883643214037175),(1263,1121515065209725078),(1264,96768768655495),(1265,1153054011328692305),(1266,8560329705974935527639),(1267,132502896590990),(1268,140753663492304),(1269,10551785325185745502233),(1270,1067475172176052429),(1271,999917328870719511),(1272,133603280740506),(1273,1094503917571219669),(1274,100957481297870273901068358),(1275,12654903332112488210463),(1276,127558852821167),(1277,1058470171877130378),(1278,140750441676953),(1279,133603280502931),(1280,1049453074199085196),(1281,8966198612941531087050),(1282,1157562009204310186),(1283,1094498968962941062),(1284,127005405601962),(1285,103365905604778),(1286,1099011912090706067),(1287,12282388576),(1288,8006855301971831169081),(1289,1360178899908419598),(1290,1896072624640639014),(1291,571996609764109550677930729494),(1292,16175055041),(1293,8486502191235264069775),(1294,8486502191235264069766),(1295,69521425968616430548181126),(1296,1896081971361939512),(1297,1094498968963571890),(1298,2028404386888390116771249403281414),(1299,1040432681274695830),(1300,11946639421),(1301,1085495067505336496),(1302,11142297321521979711502),(1303,1040449725651321031),(1304,7626485623898296246135487048728632),(1305,127008760782983),(1306,8523395679932774949014),(1307,1040455769877831815),(1308,599230082477750450636423577739),(1309,1089992620221554834),(1310,12617969311018801094687),(1311,9003105565702706249862),(1312,129757003464874),(1313,74051170959814380025741344),(1314,12322934001327489499150),(1315,160949132097932079029763121166),(1316,111228259463236327041671215),(1317,963817604559265807),(1318,131957167767722),(1319,105557411618831),(1320,11031450212346624032774),(1321,133052786663488),(1322,792729753094414482),(1323,129208119992495),(1324,136355751149746),(1325,1153054011463368880),(1326,999919527357022355),(1327,1040455773099180166),(1328,1094503917571063974),(1329,8486466149785069477952),(1330,1094503917638443174),(1331,12416573610),(1332,127008760971335),(1333,9150287705671201398812),(1334,1117012564556652633),(1335,73450730043779953600913542),(1336,968374537145409671),(1337,127008761127078),(1338,119857237205085),(1339,819711762869313590),(1340,6493974575657579004040),(1341,8966104026349072146571),(1342,828750302635278484),(1343,11812593803),(1344,1058470171877171338),(1345,14631010397),(1346,15772098735),(1347,136902151110816),(1348,1932097572630626336),(1349,67103352950441142543122578),(1350,11812593799),(1351,11812593810),(1352,11745247375),(1353,96768768688274),(1354,105564526051482),(1355,11745443975),(1356,96768768532615),(1357,806241102067851402),(1358,6789226074625692450954),(1359,1153058410180575399),(1360,1153058410046357671),(1361,129758144512139),(1362,12987016787981905813536),(1363,26599578134329822517215302),(1364,1121528814205984944),(1365,77380440023883640663900343),(1366,8228225256203448934566),(1367,2810159),(1368,132505379938508),(1369,999920078253867165),(1370,792727551990628385),(1371,1094503917571219657),(1372,136353804386393),(1373,136904701657254),(1374,128107064443020),(1375,1508732266602610702),(1376,129207784521867),(1377,963853889651286094),(1378,1094495120404078731),(1379,8597218688323234226386),(1380,128653061726295),(1381,133051108237399),(1382,96768768655499),(1383,1153027619828392096),(1384,15772475422),(1385,15771418654),(1386,15637799054),(1387,9445777918512933830745),(1388,846772947549085830),(1389,999914576467411037),(1390,112163810410637),(1391,10551893420373029634070),(1392,12987016787981637378080),(1393,13208337187767973437478),(1394,96768767614991),(1395,119860794843274),(1396,1094475325906272403),(1397,9482684926257677287563),(1398,914327493124898955),(1399,1117021365884297321),(1400,70730536269184798213693594),(1401,9445818460804648018063),(1402,129205234172079),(1403,981870491076845706),(1404,103366039625875),(1405,968375087236792473),(1406,136355751149751),(1407,9150679563924531462311),(1408,1117026313955639479),(1409,6241370141),(1410,8191340776356541243546),(1411,17181663447),(1412,133603012305073),(1413,16443654355),(1414,1099011914909573335),(1415,8966117539351138852999),(1416,123615100178952994481725446),(1417,999920078253801629),(1418,16108069005),(1419,19647258430254539801411598),(1420,1058467972921311371),(1421,56630687883294),(1422,96218677297287),(1423,133603280740522),(1424,133603012305031),(1425,140750441906360),(1426,12618036865013211848726),(1427,101167351849095),(1428,1153058407831904440),(1429,96218677297291),(1430,134704402981043),(1431,824254950485901447),(1432,132502896558222),(1433,968375087236792467),(1434,127005942538390),(1435,11476754462),(1436,127006546452650),(1437,100617059246230),(1438,986385087162826907),(1439,14967038030),(1440,1035927975088218151),(1441,1616818657659502606),(1442,963853886832238615),(1443,963870386016215063),(1444,69518842685763405895426071),(1445,2744631),(1446,255032272593907155633241767950),(1447,9150620988537844391975),(1448,1094495120403939478),(1449,1094495120404390089),(1450,279803768724178316658479456278),(1451,12322780866295170981919),(1452,100949106358957323512569887),(1453,11437373169657520111647),(1454,67103352950441142341681286),(1455,23878056036510077672480790),(1456,13624238176),(1457,19647258430254539801444390),(1458,52779712503823),(1459,114359947870348),(1460,77682450086326068554645651),(1461,1157558710065111223),(1462,100617260548231),(1463,11843201538727830872090),(1464,1153027620096827552),(1465,6442835983),(1466,134156727763127),(1467,59489727718065806582250451057600938015),(1468,255041945144283820570123296799),(1469,1157543865919889555),(1470,11806425149670160719904),(1471,96768768458887),(1472,111229071119975570261942358),(1473,129204428857405),(1474,963832449174519889),(1476,1080981564823355473),(1477,11143175519600959127590),(1479,14942313113000029519938),(1480,29319845686895725909688352),(1481,11806461196059701379097),(1482,131957167767595),(1485,1094473127554310310),(1486,96721961212530328882053168),(1487,133605831172243),(1488,129207784005741),(1489,1157542763723251798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570493,get4 s2570493 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570493 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdda2d2caa50e55 0x120c4fc461d8192 0x28c41aa84c093f3 0x2e1e56a84688983) (w 0x128e26084a31461 0x12ea12bc2570aa5 0xbc23785e31742 0x11b4234824d0492)) (q (w 0x2e36525872a8983 0x1b5c52681c103ce 0x1c1429f843f0f9e 0x2e5e3a287ab08f6) (w 0x8f410c8a590e91 0x7040f285951016 0x62c23a86ef149a 0x18fc251846f08d2))) (q (q (w 0x1f3c36b8b970c56 0x10fc3a087190e8a 0x1d1c39f84570e86 0x1c1429e874b0a7e) (w 0x2e540f244a388f6 0x95a5ccc18b172b 0x11bc37784bb094a 0x1afc3a084690982)) (q (w 0x1d1c22b8743087e 0x94429e874b0a7e 0x3c01884668983 0x293425d81cd08de) (w 0x2e7c3778257094a 0x13043a4873d15fa 0x128c3078b970c56 0x1afc3a087450882)))) (q (q (q (w 0x1d1c22b8743087e 0x1c1429e874b0a7e 0x2e340f444a388f6 0x20c44fa872a894b) (w 0x11bc281864510da 0x62c236846905aa 0xb2452c8219047a 0x1b5c2e486ef03f6)) (q (w 0x1d243e7860d15fa 0x1afc3a087450882 0x1cfc22b8743087e 0x14f43a5853f0e8e) (w 0x2074251847b0e0a 0x7ec12b44c190a2 0x2bf430786d70dde 0x1d1422087490f9e))) (q (q (w 0x10fc35f87410982 0x1d2c29f874708ae 0x128c23d87050a7a 0x17264188a308983) (w 0x1cf45018b9f0bd5 0xf642cf831f0e92 0x119c5c784370062 0x11bc23b84b708d2)) (q (w 0x1d14220860d0b92 0x1d0c21f87410e32 0x14fc3a3873f08ae 0x11ec382853d0e96) (w 0x18fc31585fb0946 0x11d437744778982 0x2e8c36b81fb04ae 0x1afc3a084410c1e))))) (q (q (q (q (w 0x14fc3a38457087e 0x11ec382853d0e96 0x1f3a220c4a308ee 0x259222bc7450962) (w 0x2dac3f088df0b12 0x11de3a4873d11de 0x169223dc1230e79 0x2e2425e44a38a52)) (q (w 0x21b43ff84a3096f 0x13e415585bd0b7e 0x11a2251c73f0962 0x63c3a184871732) (w 0x1eac50281c103ca 0x12da260c6ef0dae 0x12c4260862b0a56 0x15043a284a30e7e))) (q (q (w 0x1c14258874508ee 0x14a421d447788ae 0x1ffc2de886d097a 0x48c34244a38b7e) (w 0xa4414d828b096f 0x1cf45c284a30556 0x1c140e4873f09f2 0x28a2260c7450dae)) (q (w 0x128a25bc29b096e 0x169639f84f9170a 0x2c842e4c589001d 0x12dc2d282a704a2) (w 0x1d2439e821f16d2 0x1d0c0c784a48b4b 0x16943778749088a 0x13043d584770e0a)))) (q (q (q (w 0xbcc4d944778e8a 0x10ec20d84590e56 0x176c3a08719087a 0x2c8457c800e85e7) (w 0x94441f84a58fc2 0x87c15582ad0522 0x16961b988a68983 0x2e1425e85330875)) (q (w 0x14ce39f84f90556 0x1c1415684c1106d 0x16dc29987048983 0x11de23b862b0bf6) (w 0x1cf459e86b50e91 0x7c40148083001e 0x1b5c0fb81c903de 0x1d14382847703fa))) (q (q (w 0x72e0e581f088ef 0x26b42368a3305d5 0x115c222874885d7 0x8140f745338e8a) (w 0x18ac3c4845f0316 0x11c40e48b85097e 0x115c2998743088e 0x14f43a5873f0882)) (q (w 0x154422c45db88ee 0x136c58c87f28bd7 0x7bc0f8828f0052 0x112439e81c9167a) (w 0x176c0fb853708ae 0x79a299c7450a66 0x7042ad85db9496 0x11bc25f8a4d0c6e)))))) (q (q (q (q (q (w 0x14cc36b84b108d2 0x1cfc3958353088a 0x70452588088c8b 0x1b5c24c849b061e) (w 0x229e39f83530a66 0x12f431b855b1729 0x19140c588a70942 0x111429986d70962)) (q (w 0x191639f872b06a6 0x179c5a2807f0aa9 0xad40ae81790d46 0xb5452c8a4d04fe) (w 0x1d2c234846d0376 0xd4c29e8afd0dde 0x1114258873f0e56 0x14cc36b84770e92))) (q (q (w 0x3c2578aa28aab 0x119c4bd8031059a 0x2e7c2aa81b1088a 0x12c43a4873d088a) (w 0xf7412b85ce8aab 0x148c4af850307b2 0x12fc25c81fb0a52 0x1e24315863f1062)) (q (w 0x1bbc5c4818f08be 0x1afc3a0871908ea 0x1b5c39f84b10882 0x1d2c3a184710a66) (w 0x1bba12bc4770a7a 0x62c0c7825111be 0x1e243d0845f0a06 0xd4c25f862b0c5e)))) (q (q (q (w 0x11c422085230e56 0x237a23ac4490e86 0x62c0c786ef04d2 0x11c423a84ba8973) (w 0x58c35144758e86 0x94415a829d0d0a 0x148c21d850302ba 0x11c439f84b50a52)) (q (w 0x11d45c0853d0e96 0x1e243ff862b0c7e 0x112425c845f0c32 0x15543a1847104ae) (w 0x14f43a5873f0882 0x148e29986d708ee 0x19122aac41f0d09 0x1d243a2852303ee))) (q (q (w 0x12e43e984748c5f 0x18bc3a1825708e2 0x1d1429181f70e92 0x14f43a5873f0882) (w 0x95e29986d708ee 0x3c23ac31715d5 0x7c459e80290d6a 0x111439e820903de)) (q (w 0x25a40e482570e8e 0x11de12b87470a76 0x7042ed44b98e92 0xd042a882f28a47) (w 0x118c055804d00fa 0x1fd412081e503d2 0x1c643778837031e 0x14ec3a584410d7e))))) (q (q (q (q (w 0x1c1427c84b90dae 0x95c3a3873f0a7e 0x1a8c03f815680fb 0x1f410f828f0226) (w 0x1e243ff872b0a46 0x1e2c3d5881d10a2 0x13e426085b70b7e 0x1cfc29d84450e86)) (q (w 0x95c3a3853f0e0a 0x1caa179c4b90dae 0x20743d5874300fa 0x1ffc2db878910a2) (w 0x2bf441b8b9d0b7e 0x14fc382853b05e6 0x1f612b87470e7e 0x3c23480310f4d))) (q (q (w 0x127c24d83170986 0x1cac39e8b9f0a46 0x2e742db87ab00fa 0x14ec1798afd106e) (w 0x1d1c29f87050e7e 0x1d2425c86d704ae 0x11dc3a2407d8e8a 0xd0609286b485e7)) (q (w 0xa963f9800f054a 0x189c2a984eb0a69 0x10e41a683d90b9e 0x25042dc86510876) (w 0xc32220c5bf0ffe 0x11bc1ad803d128a 0xb4c1e48ab90862 0x207c281830f0626)))) (q (q (q (w 0x2acc130840f06d2 0x116434285530246 0x110420a8525083e 0x21443d087ff1282) (w 0xa942db85bb0b7e 0x1b5c0fc872b0e7a 0x14dc27c807d05e6 0x14fc382853b0e96)) (q (w 0x1c643a086bf0e7e 0xf63a282570e8e 0xaa41288b21106d 0x14ec39e82a5007a) (w 0x14fc382873f09f2 0xf63a282570e8e 0xc5c14784db093d 0x73439e81271632))) (q (q (w 0xf629b8745007a 0x63c3a184451265 0x181423c42a58316 0x2504281834d07b2) (w 0x1ffc31f843b0872 0xa943fa85ad103a 0x86410f86ef0e56 0x149c296873d096e)) (q (w 0x2e0c36b85530c46 0x1afc3a087190e8a 0x13e40fb853b0e96 0xa8c14c82950e7e) (w 0x14fc382803d00fa 0xf63a482570e8e 0x146a03ec37309c1 0x15f4253425788fe))))))) (q (q (q (q (q (q (w 0x11de25485d885e7 0x129e272864b06e9 0x7ba25bc18b0485 0x38c2a144b98316) (w 0x273c46c82d28983 0x130e47f835906b6 0x173a27cc0c701f9 0x1e2c0ab452387b2)) (q (w 0x15f61a987ae8a67 0x1d1c42e82ef1551 0x11f22ecc743007a 0x11f622f846305ea) (w 0x134441a833905a5 0x18be0bb82b48bb7 0x117a260c0dd0981 0x110c23e46458886))) (q (q (w 0x20c60c782428fa7 0x1fd242ec44308c5 0x5e404e48a79172 0x1e4039854e9173) (w 0x23fe5a386a291b3 0x79a499c38f0bb5 0x2e3c4de49458fd2 0x26ce1ac8ab092d3)) (q (w 0x33c3d58a130499 0x27d615587fd0b6e 0x289c1248acd1535 0x6dc4ee4a058346) (w 0x2b3454e49dd8366 0x12041ad84d29427 0x253e4a782d2944f 0xaa2177c2ef0999)))) (q (q (q (w 0x96c33e4a3184b6 0x18f631e821a9497 0x18fc15485310a09 0xaac3ef81e69537) (w 0x1ee63dc843c8fbf 0x9340e0818b03c5 0xa4408980cf0516 0x1f5c155815702b2)) (q (w 0xfa20f1c5c10ab6 0xe7421743e9838e 0xaa42988438953b 0x16dc2fd8aa38a0a) (w 0x2ac62b9878b0f42 0x1ffc2db863f1545 0x2d6a551c5ad103a 0x1ac2572c43315ca))) (q (q (w 0x2a8c5728a8f13fe 0x72437c825b1562 0x27fe10383d10516 0x2bae1038af50df1) (w 0x2ac44b785850ced 0x27fc0898aeb04b6 0x4bc15449ff87a2 0x1ffc2db896f0872)) (q (w 0x4be2d6881d0ab2 0xa224ffc29f13fd 0x7243be4aeb853e 0x2d16103829f1416) (w 0x2e060ae817313fe 0x1c4c22283791229 0x17b4531870f06c6 0xd7c00d8b110e06))))) (q (q (q (q (w 0x25bc51e83a5022a 0x17ec3eb882f0866 0x107c07384390c0e 0x1c5433f86e907a2) (w 0xe7435c87010d3a 0x37c08b854e9707 0x1fc0ac815701ca 0x181c0c487d70dda)) (q (w 0x161421c81f904c2 0x1bac33e841f0dc2 0x2e161e886f50d6e 0x159e2a485670231) (w 0x6345c4c073015e 0x5640aa86810cf2 0x2a8c2c28b5b047e 0x2e1412d80e71562))) (q (q (w 0x96c2c2418d87a2 0xf440c6869b0cee 0x25bc08a88d8970b 0x181c4de87d70866) (w 0x1b842c2843904a6 0x1fc39d48d9883e 0x14d25cbc433172b 0x167c31d832509da)) (q (w 0x7e412989bd0aa6 0x17ec155843b11ee 0x15c43c586510b6e 0x23641e783cb172e) (w 0x1bfc359841f0536 0x1ca43b786cd0d2a 0x2e0c5c08019170a 0x7d2276c17302ba)))) (q (q (q (w 0x3c0e38083032a 0x2e06093842e8c77 0x18ee3f187f70c75 0x1a4a4c5c0cf1315) (w 0x2e765758b99843e 0x1fa60ac87e903d5 0x62c0678ba18382 0x2e8e124824b051e)) (q (w 0x64341807f1732 0x55c03f8682974b 0x2e9e21c86070fae 0x49c0078b210d25) (w 0xf440898ba71506 0x643fb8677174a 0x25e40074ba58c76 0x25e63bd88af053e))) (q (q (w 0x2e9e57587f7043e 0x1db4393854f1379 0x37c125821f0d96 0x5540398079019e) (w 0x2c840074ba982ae 0x2a743588bab824e 0x1f5c5d381131752 0x161421c82610c0e)) (q (w 0x1fdc5d2841f0dc2 0x2e961e8863b0032 0x21525d3c1cd1529 0x215616b894106a2) (w 0x6410f8b951745 0x2e94359863b0f06 0x1d6231dc15d02e6 0x2c840078b95824e)))))) (q (q (q (q (q (w 0x5745d2863b0f06 0x1c4a31dc7f702e6 0x262c5754ba9843e 0x181c3eb8ba90496) (w 0x19fc20f83d10872 0x18ec34e898b8e2a 0x13b60b9815d09da 0x19f433d81b315c9)) (q (w 0x19dc5588aa3170a 0x2eb612883d10b0a 0x14125cec5851739 0x17043d082a90a4e) (w 0x2ebe12886070bfe 0x1a0c03a83510bd5 0x37c5d78439087a 0x44c0aa815701ca))) (q (q (w 0x19e433b8bad173a 0x161455886810d16 0x1c1a2f5c3d104a2 0x139c3898b75080a) (w 0x2bac2ff87a10a0a 0x2e0c20f8ba90872 0xf4412885eb0cfe 0x6cc572895c8bd7)) (q (w 0x9441ce86ff172e 0xc9c024888092bb 0x55c09a80e501be 0x87c575811302aa) (w 0x1ffc21d895d0f06 0xf2c3c5881d0ad6 0x16dc2dc85bf079e 0x23dc20f829b0b0a)))) (q (q (q (w 0x1b3438a86950d66 0x9442f587290ede 0x1260ae817309da 0x8fc089821915d5) (w 0x16dc3c5881d12de 0x1bcc2bb80e711ee 0x13b638486890d4e 0x3bc4228b651745)) (q (w 0x16e63fb828f0496 0x1d32422ca0f15d5 0x92c077800f024e 0x21141378a0f0fee) (w 0x574024817309da 0x257624486fa8093 0xd8c08c85690bd9 0x1408c45ed8162))) (q (q (w 0x173c0c485690002 0x620b841b171e 0x1615f82c3074d 0x6208cc4a30555) (w 0x62c0f0856983e6 0x18f20f0c1f700e2 0x189a31ec181015e 0x10ec0ed84b5064a)) (q (w 0x122426941db8a6a 0x39c490896e864b 0x135c2448a4c896b 0x189e29b851d0a42) (w 0x1f02490c1230d49 0x14dc28e810d09de 0x1be4418877095cb 0x33c0aa85731016))))) (q (q (q (q (w 0x14dc3138ae5101a 0x94c4de46278432 0x167c45282ab101b 0x14b434586790cfa) (w 0x10e4178841f082e 0x20a42db85fb074a 0x23942b9878b0586 0x1bea418c1551256)) (q (w 0x1b8424e81fd0952 0x20c4073867d0df2 0x189c1e489cf063e 0x8640898a970032) (w 0x2fc1128407050a 0x2fc11287f3006a 0x2e04313c0bf0252 0x1240b9815d073a))) (q (q (w 0x239620f86169063 0x4325c0c29f050d 0x6446c803f0792 0x1b0438d87530392) (w 0x2d434386f10e9e 0x2d603281290172 0x1a3a5cec29b0d05 0x29243484ba9888a)) (q (w 0x76a524c29b0a56 0xaac5d6c53508a2 0x122454c80191492 0x1484086846f036e) (w 0x10e41e483cf0796 0x21b42db85fb000a 0x15d43c586511052 0x39c4b785710ae6)))) (q (q (q (w 0x25741774a498a6e 0x25760fb81fd0df6 0x72400c807f1116 0x19f437686f90536) (w 0xd40e085371492 0x2a6616d88969493 0x15cc00c868d1162 0x1a3c4b781c9088a)) (q (w 0x292420f867d0d06 0x139c27780cd087e 0x292627284e1001e 0x8545d7c48905dd) (w 0x185c1a9877f1763 0x1bf439c841f01ce 0x10140928a490d26 0x44c5c08065016a))) (q (q (w 0x57441880b58a6e 0x12413d81730092 0x13c25486ae9063 0x135c28e83c9139e) (w 0x14dc142849f093a 0x2926356869f0d2e 0x94c0fc832705e5 0x4d421d8aa50a6a)) (q (w 0x1ffc32888f70556 0x186430985c10ada 0x1fac0c784630c36 0x138421f84e71702) (w 0x1aac16d8a4909ca 0x1a5c08981050d5a 0x19dc14d8b030d52 0x101c20286b10d42)))))))) (q (q (q (q (q (q (q (w 0x1a6c13d856d953a 0x5cc024815d1062 0xa6c0ed82aa8c27 0x147427386870e9e) (w 0x10e41e483cf0796 0x20a42db85fb000a 0x15c42b9878b0ca2 0x2a0c073853712de)) (q (w 0x292618f82d29063 0x14842c084ef091a 0xf241e783cb0a3a 0xa2c0e4801911b2) (w 0x3c0088543053e 0x1c6c5d38117022a 0x1d4c343874f0d82 0x20c429b8aeb0446))) (q (q (w 0x181c0f089668a87 0x16061e484391082 0x23222a1c5430ead 0x23d4418c5750546) (w 0x72400c807f02b2 0x2106148828b0382 0xd341e5845303b5 0xaac21d843906a2)) (q (w 0x1e2c32885b70bf6 0x72454a41db8ae2 0x10cc03f80191193 0x229412981db12cf) (w 0x1a2c341868f1082 0x2bac10c80e70d02 0xf2c2298bac9083 0xaac21c8327079e)))) (q (q (q (w 0x16dc2fd8135000a 0x1e2c2b586511052 0x25bc30b85710ae6 0x2eb209ac29b01ce) (w 0xf3c1e5851d09ce 0x1415584390792 0x194441485b70bf6 0x14dc2b885730f16)) (q (w 0x1a44dd81ce864f 0xa7c1458ad5091a 0x148427784d90822 0x1c457585370a3a) (w 0xa6c19384330b02 0x13dc57582191082 0xc9c4b3445381ce 0x1a4c39c877b0536))) (q (q (w 0x1a32229c0e708a6 0x72458e458188da 0x1a342618690953b 0x2a7400c818f03fa) (w 0x90c155818b03ee 0x15cc3c5880b0b6e 0x864111800f12ce 0x1a4c0738aeb174e)) (q (w 0x107c341852d0d1e 0x184c0ae854308a6 0x622a1c04902e6 0x56244cc07f1132) (w 0x136c0c84967864e 0x273c189841109b2 0x22644b380cf15ca 0x2e9c111800f006a))))) (q (q (q (q (w 0xa6c20f853715d6 0x1bb437e86f90cfa 0x1240ae85430de2 0x12413d81730c26) (w 0xb4c24685208a87 0x13642088313139e 0x1aba581c53709de 0x146c1e48489009e)) (q (w 0x14dc5758b030a3a 0x1ac4356869f0d2e 0x1aac35286a105b6 0x184c0b98049020a) (w 0x2a7400c4b1d8a86 0x88c0c5818f001e 0x1ac411e86ab174e 0x16dc40e81050d5a))) (q (q (w 0x2bac10c867711ee 0x5cc0ae8b1d04a2 0x19da309c5430c26 0x62c3ed4b1d883e) (w 0x2c74309869a975b 0x10ca2a1c1730a86 0x39c03f88f51062 0x20c61038a8c8c27)) (q (w 0xb5c1e783511201 0x2ece10f8aea85af 0x2e025dac05103d5 0x4a43ab8065043e) (w 0x2ee6457800e976f 0x2edc09382730fee 0x25e25dbc2730fee 0x9cc3fb8bb71766)))) (q (q (q (w 0x1240b9854312f3 0x20a44d783a48a87 0x15cc1288a6309ae 0x55425a8999093e) (w 0xe740898285080e 0x86438180e70a6e 0x146c2448710880f 0x72400c8b0316aa)) (q (w 0x19fc20f8537152a 0x39c203827b0e06 0x225c00c44078d3a 0x22c40e4870d14c6) (w 0x15cc5c0843f088a 0x44c202815509ca 0x1c4c2038aeb0e06 0x1a74073870f0e0e))) (q (q (w 0x5741ce86e902e6 0x2eca202c5430092 0x1c4c203cb2112b2 0x9cc3fb81730e0e) (w 0x10160248543080a 0x217225bc80b096d 0x26e40c782db0b06 0x23dc26182530eba)) (q (w 0x7f445885b70ec2 0x1ff42b9878b03ee 0x1b0c3ad807f0866 0x150e3b180e70536) (w 0x49c361ca970fe5 0x7243b1874d152a 0x7245c0875b8ebe 0x1d7c39785430032)))))) (q (q (q (q (q (w 0x1bcc0b986890d4e 0x1014384804902ba 0x1d345d5876290bb 0x5743538a0f0b72) (w 0x12413987f7080a 0x12dc2b9404990ba 0x12de0388432880b 0x16e612b84d708d1)) (q (w 0x2eba42ec3d10871 0x11fc2dc49af8426 0xe6426e45b98a6e 0xf241af810d134a) (w 0xbc01283a5074e 0x111452f846d05aa 0x111455d446d873a 0xc3c0e0881094bf))) (q (q (w 0x2d640f584631023 0x273254bc18f05b6 0x297c0c8883d0a1e 0x26ba55dc537088a) (w 0x5e402449af8a6e 0x2c0e243846a8093 0x3a5d9c1e10865 0xa2c10381c716fe)) (q (w 0xa6c4b38071053e 0x39c27b82231082 0x2edc464877a976f 0x12341ca8a489193) (w 0xf2c290851d0b9e 0x2c4446c83c9079e 0x1e438b86bd0e62 0xc9c4b3896f00fe)))) (q (q (q (w 0xff420a88410536 0x64073853709ee 0xc9e1fe84151192 0x645aa8bb10e21) (w 0x1c0c3878a950392 0xff420a80e7064e 0x1bea193c537084e 0x1e1c0fb81fd0bb6)) (q (w 0x64572888b071e 0x259c0e081c9019e 0x3c01a8899152a 0x1bb414d8223174e) (w 0x1ba433e86fd0df2 0xff420a815d064e 0x14dc0248173084e 0x6344ff80188bb7))) (q (q (w 0x2d1400c418d9706 0x94c0ed8b971083 0x1cec14d80e7114a 0x1ca43b786950dfe) (w 0x5cc2ed8b83031a 0x864024841502ba 0x254442b84e8831b 0x90c2d585ad0f8a)) (q (w 0x13a635082db0a6e 0x13c19c81f710f5 0xf243c389cf0dc2 0x63c27480cf15ca) (w 0x2e9c00787eb006a 0x1aac16d8223152a 0x41435086ad0d62 0x5cc2b684270cee))))) (q (q (q (q (w 0x12420a853702ba 0x1a7c34b869d0432 0x19da027c18d0d36 0xf4412d858502e6) (w 0x1a7434d804f0d66 0xa22027c15d031a 0x2baa09cc1410272 0x4e609c842707fa)) (q (w 0x9ec027c049009e 0x100c03f8840831b 0x5cc2f586ff0e76 0x13c128815d0432) (w 0x9ec359418d831a 0x5cc33b858507a2 0x94409c818d0d3a 0x13e024815d009e))) (q (q (w 0x13a0c6c3951659 0x262a274c17312f2 0x5cc027815d0c76 0x17ac3c1456d89d2) (w 0x87c0ae856d0bb7 0x4e42748173009e 0x219c02744e98092 0x5e4024813909d2)) (q (w 0x1d6c2a186da809f 0x1c240ae86890e5e 0x13a60b9804f0d4e 0x13a42b6ca0f0de5) (w 0x5cc27644e9809e 0x211231dc04f02ba 0x18ec0b9842707fa 0x4e4024804f09d2)))) (q (q (q (w 0xb4a024c1790092 0x12244f4404f891a 0xff64cd869a8273 0x13a644889850cbd) (w 0x18ee44888ad0cc1 0x196a36dc6c10acd 0x1d6e1ce8b4701b6 0x26f2420c0b10acd)) (q (w 0x1ff4154885784be 0x56243dc52d171e 0x22b606b889980fe 0x2326103819503e5) (w 0x236601f827b0219 0xab24b3c19f1359 0x25e62e087d71766 0x232a4c2c26f0495))) (q (q (w 0x28f4282835f09ce 0x25e410c85f70c92 0xf440978241047e 0x1cec34180e704b6) (w 0x24f2097c6a10dda 0xc5c24e48cb83fa 0x9cc0778946927b 0x262e03f8ba292f3)) (q (w 0xf441d282db0ee9 0x232c2148aa49337 0xd4c45e8aa48853 0x27fe14d87fc917b) (w 0x1d54524c1fd1179 0x15e62bc8606952b 0x1a4254aca950e0d 0x20043f34ae58536))))))) (q (q (q (q (q (q (w 0x10b43a64b45954a 0x2a525cbc73f1707 0x14dc3fc846f0912 0x10bc5418b3f04f6) (w 0x29242448746952b 0x107c29b852108de 0x55c02881c49493 0x156c3eb818f03d6)) (q (w 0x26e430385d90b16 0x94c0fb81fd03f2 0xf242c286e10872 0x107c35f87411492) (w 0x1a8c342827b00fe 0x10b4382872b0dde 0x5cc5cb85d9952a 0x292600c804902ba))) (q (q (w 0x45c071834d1101 0x55c0ac843b022a 0xf641ee878b0ffe 0x161408ac5b70b7e) (w 0x1a1403f88f7083e 0x1bbc351874b106e 0x1d0435f87050e56 0x45447b48818e32)) (q (w 0x1c6c343825b0b0a 0x1fc3ac874f0d82 0x2cfc38386a50de2 0x2e5c440842d1506) (w 0x1240ae8a4902e6 0x15bc2db41158032 0xd34291456f855a 0x250421d84391622)))) (q (q (q (w 0x16fc3c587ff02ae 0x10642e745238b6e 0x1e443fa4419883a 0x1284520441d83d6) (w 0x21b452288cb061e 0x16dc2de81c110a2 0x1fc0fe82ab1116 0x154420c85228b7b)) (q (w 0x1d3c08b86c10e36 0x250405480e30d0e 0x1e2c3ff815702b2 0x96c15485b70b7e) (w 0x1fdc20387488a47 0x124217817304e6 0x6c41264407822a 0x101c07987918ff2))) (q (q (w 0x101e08a853704e6 0x33c520c7c911a1 0x87c00c807f13fe 0x1fdc5d5898a93ff) (w 0x7e422088f704a2 0x1d2410f89ff03fa 0x1d0438c829b083e 0x110600c874b0d7e)) (q (w 0x5cc342842f0d46 0x57439f87050e56 0x1262038049022a 0x15740e0818b03d5) (w 0x101e10f8b1f11a2 0x87c203825115f5 0x44c299440781e6 0x9441548aeb0b6e))))) (q (q (q (q (w 0x87c2038afb0522 0x1a94216807f0eae 0x640ae842d167e 0x1c1c0b981150092) (w 0x165a024c049085a 0x113208ac18f157e 0x29440e244078166 0x27fe23f85208a67)) (q (w 0x27d2132c6f504c9 0x20845ad49f582d2 0x25bc4208a3c9043 0x181c2fd87d7105e) (w 0x1b44e748418872 0x112e249844a9493 0x29460b488210559 0x2a562968525103d))) (q (q (w 0x14841f7897b1249 0x2afe23f853704ae 0x27404a8337009d 0x148428e81b709de) (w 0x27dc51e4b118a6e 0x104404b835f0696 0x273c489831300da 0xfc58883c907de)) (q (w 0x48c12887390e6a 0x128c39b49f780e2 0xaa41a5835903ee 0x1b42968097012a) (w 0x2c441e489cf1082 0x27dc39c827b007e 0x5a4038807900e6 0x210609586bd0e2e)))) (q (q (q (w 0x110c399818f08f9 0x154c2c18abf0c46 0x1af412882531372 0x7e439a84f70e62) (w 0x1cca4fbc1fd0e6e 0x27dc2618b5b031e 0x1f7c0fb81fd0e6e 0x22c440c85b70e72)) (q (w 0x15cc2ba878b1016 0x1cac0b488410866 0xc9c57548418246 0x94c09a811308a6) (w 0x107c27b816904a2 0x25bc0898aea826b 0x22942db82190f16 0x5a414d81350552))) (q (q (w 0x210434186ed01ce 0x6421786ed0e56 0x1e45c441358092 0x2a8c0ac896f047e) (w 0xf4412d812b1562 0x39c09a873b025e 0x1cac38b86bd0dda 0x252097c1690032)) (q (w 0x2b9209ac03f0356 0x1df2193c2a90fce 0x1f02229c745174a 0x1ef408781090726) (w 0x4d21c9c03501de 0x87c46f828f00c2 0x3c39c813580d6 0x9bc09187f7115e)))))) (q (q (q (q (q (w 0x9cc2f5873a8f83 0x49400748418726 0x1cd24fbc127114b 0x1fdc00789f7174e) (w 0x10bc39587c11082 0x21060248169025e 0x9cc39d83d10b09 0x1f04341884104a2)) (q (w 0x124097842f0e56 0x96c201412f82d2 0x121c24487728f83 0x21060c5818f037e) (w 0x7f442088c103d5 0x20642db87df03ee 0x15cc2ba878b1016 0x23060b480e70866))) (q (q (w 0x9924aec53712b9 0x15bc445822f0532 0x1adc0b4828b0382 0x55c028856684cb) (w 0x37c558c5b70f16 0x13dc4ae8264957f 0xaac0728abe84cb 0x2afe0b4888b0ffa)) (q (w 0x1bac132829112ba 0x3fc01f88c10d6e 0x2576091812b00fe 0x29141a8847d05bd) (w 0x8ec02988090692 0x55c0ac80a90ace 0x22c42ac88070886 0x166430785d30c46)))) (q (q (q (w 0x222c0f388150b2a 0x2e2603f81690ade 0x7dc0fe8baf0e8d 0x7045c44b978a6e) (w 0x2e2600880190516 0x1ff415580dd1561 0x445c482911116 0x2e2600c807f02d2)) (q (w 0x42402380c7001d 0x15640ac80cf0982 0x79c14c85990a96 0x15bc0e082531116) (w 0x1d0438c81690516 0x38c5584bab8d7e 0x222c3fe82ab01ba 0x2e5c5c48bab0522))) (q (q (w 0x1d0435f86ef007e 0x1fc0b4895d0e32 0x13dc091812b0032 0x25a40ed495d84f6) (w 0x1b341298abf03b7 0x184c16b87290ede 0x39c21987c10806 0x16624b4c07f02d2)) (q (w 0x2afc0f3852d1512 0x149c1d54a8982d2 0x2d62558c2a30a5a 0x64c054856700a6) (w 0x21440f5815702b2 0x181c2fd855b0fae 0x26e45c785870872 0x2e2603f8169137a))))) (q (q (q (q (w 0x2e5e13084eb103d 0x21545448ab11712 0x1adc37588390dfe 0x8640e089690dea) (w 0x1fc0b482890516 0x10bc091812b0032 0x1b340ed49698022 0xaa412d82530ede)) (q (w 0x1e2c41485b7000a 0x10cc16b87fd0ae6 0x76e03f816901ce 0x71430380510fb1) (w 0x2e245c7858b0872 0x1fc0b489bd1372 0x21545cb87d983f2 0x1bac41c86ff157e))) (q (q (w 0xa440ed86f50d6e 0x1fc0b4801112d2 0x100a4b4c12b0032 0xa243ef82190546) (w 0x1e2c14888190b6e 0x5a421981db0aea 0x13ec3f942a380fe 0x39431a47df8512)) (q (w 0x5a44de87d9171e 0x2afc5cb863580fe 0x1bf437c87df0522 0x1bac41c86ff10aa) (w 0x25a415186f50d6e 0x4ac00c807f02d2 0xa8e217895d0246 0x43c064883507e1)))) (q (q (q (w 0x23d43a380cf0212 0x15bc10c81f703fa 0xfc60b485370512 0x1f661e48a950871) (w 0x1ffc0ac80cf021e 0xaa42db85bf0f16 0x20dc01f83f10522 0x5a415186ef0e96)) (q (w 0x2574091801900fe 0xfc6097842f0092 0xd6c1ac8913129d 0x15bc0fe874709a6) (w 0x253e09181690a6e 0x7ac52282a50e8d 0x38c2b3805100a6 0x1d140ab81590152))) (q (q (w 0x1e2c3d588510e92 0x253c14882a90b6e 0x6cc38c86bf0dde 0xfc412882a30376) (w 0x6403f81690092 0xa8e097842f0256 0xa960fb8875001d 0x10421f8c07f13e9)) (q (w 0x2ca448985170c3a 0x1ac04a809f00c6 0xa441f881f7001e 0x5a44c5821f0fee) (w 0x14dc1398123115e 0x2ca44894517807e 0x1ac030814f012e 0xfc28b828b001e))))))))) (q (q (q (q (q (q (q (q (w 0x14dc13987f7115e 0x1e0a28bc1230032 0xfc4303852d10ba 0xa9403f816903c6) (w 0x5a44c5821f0516 0x18d42e089aa83c7 0x181c36587270eda 0x1ac04f834b0f66)) (q (w 0x1e0c42a83d1001e 0x7dc095807f02d2 0x87c0f1829107e2 0x9bc45787f71316) (w 0x8dc00c8169007e 0x87c3a441e38246 0x9bc0b482a59316 0x48c151851703c6))) (q (q (w 0x4bc21780190092 0x5a431380b483c7 0x2d60f1842f024e 0x1fc01f88c104c9) (w 0x6405a829f01fe 0x176413d81e3025e 0x2d60f1801902d2 0x2e140ed829b0d29)) (q (w 0x1bfa0edc01902d2 0x640b481db170a 0x220405a81e3025e 0x78c00c8169016a) (w 0x76e3fb8958816b 0x21d40db893113b5 0x99629b8273007e 0x1fdc0078ba70ef5)))) (q (q (q (w 0xe4c0ed898b043e 0x1240b48273085e 0x2d40f1812f0032 0x76e1c981da8547) (w 0x9442f588f70d29 0x55c3c585b703b6 0x1fc02481690226 0x2e9c22941db8032)) (q (w 0x1243fb8393001e 0x2d415181db02d2 0xfc6097842f03c6 0xfc4575821f0bb5) (w 0x2d415181db02d2 0x76e097842f03c6 0xe4c00781270549 0x11040b482730fee))) (q (q (w 0x78c05a81db0d0a 0x64024812f085e 0x122429040b582d2 0x1084064814a825f) (w 0x78e59f80b483b7 0x110c0c78b4308f9 0x178430786230ea2 0x14b42148755102a)) (q (w 0x6403f81690a56 0x1d4c360874f0eae 0x1eac51687508547 0xaac3aa85b70bc2) (w 0x1bc43a982a30b7a 0x6403f81690eae 0xb7a151c3eb085a 0xd241a2818f05e2))))) (q (q (q (q (w 0x174c0e0805303d6 0xa6c40a828b0db6 0x1b043a7839d0522 0xa96089842d0e36) (w 0xa921c9c0510db5 0x5640ab80dd01c6 0x156c3eb8807054b 0x110c23e861b0c32)) (q (w 0x1fc40a860f0c46 0x63c21686c10e9e 0x11bc2c1864487e3 0x94412987f91372) (w 0x1e2c45885b70552 0x11060c785370ae6 0x147400084e70a69 0xd34128825305e6))) (q (q (w 0xd241a282a905b2 0x1eac32888070b6e 0x14c0f585930b32 0x7f429b856700a2) (w 0x1762000c18f03f2 0x37407180010256 0xfc4220815902ae 0x1d5c3a985e10ea2)) (q (w 0x1fc1f5839d02d2 0x1bc438d86c10e9e 0xa8c0fe842d0eaa 0x600c80b503c6) (w 0x1e420f1c79303d5 0x14dc00080f304e6 0x2d42168759016a 0x4ac1c981568003)))) (q (q (q (w 0x38c291888b0f16 0x1e7414885b701ba 0x1fc0b4856f055a 0xa92151c25b0e36) (w 0x17ec2ad87d710a2 0x167c1a6843b0c0e 0x2ac44de83dd07b2 0x1fc0b482950a5a)) (q (w 0xa8c38d86c10e9e 0x2cfc21686f1085a 0xa8e05a80010032 0x11bc2bf83d90a0d) (w 0xd343a8846b0ba2 0x62c0c782d505be 0x14c0f58349068a 0x2a4071856700a2))) (q (q (w 0x1ffc0ab81591282 0x1e2c3d588510f42 0x4ac2db85bb0b7e 0x96c15185230552) (w 0x1d3c360871b0de2 0x1fc216839d02d2 0x6405a8001167e 0x1d5c10f89848003)) (q (w 0x2d400080f3085a 0x2d640682a88003 0xa8e41f87bd001d 0x11a455485b90895) (w 0x62c0c7875d08fe 0x7dc0fe82430ec2 0x1d943fe82511016 0x1f0430984030ae6)))))) (q (q (q (q (q (w 0x86403f80e70866 0xa24145856d0382 0x48c397873f0032 0x130c2bb42a5885e) (w 0x1d8454b82a90eba 0x22c440c88030b6e 0x15d43c581f703fa 0x39c21987fd0ae6)) (q (w 0x2e8a16cc07f0de6 0x1d7c16c8a0f04de 0x48c15282910ec6 0x1cbc03f842f0e7e) (w 0x13b2152c0190002 0x1a2400c86f30a86 0x283c15142d98002 0x44c42242df8fee))) (q (q (w 0xaa42db878b02ae 0xb6445582df04a2 0xb6600c807f0002 0x16dc15485430aed) (w 0x1fc37984330f16 0xa0c5c042df8522 0xb6416f88450502 0x6439782a50d12)) (q (w 0x90a152c0010e7e 0x297c3af42d990fe 0x29cc23642df8ec6 0x1d8c3af8951088a) (w 0xb7c2bb823f0b5a 0xb640c5818f0eba 0xa2414582190382 0x1bcc091873f0032)))) (q (q (q (w 0x16ac21f87c685bf 0x86413f8243093e 0xdec02985ec85e7 0x15641d383a502b6) (w 0x7ac2ca85991052 0xc3c179828f0382 0x1fc0c782db16f2 0x9ec55d42f381ce)) (q (w 0x2d8448d87f28727 0x9fc4cc884d065e 0x1d74222839314b2 0xb7c3b1875f05e6) (w 0x48c39f86f301ce 0x1a24397807f085e 0x6400082a502c2 0x3ac494800e85bf))) (q (q (w 0x26143b1875f01de 0x10bc09182df141e 0x415281610d12 0xb7e0358096854b) (w 0x60008b830549 0x4660b7829b0231 0x201c3ff89c30159 0x16542cc83c91052)) (q (w 0x7040f2827b1622 0x48c3ef828b006a 0x1a841a981190cee 0x1ab4358869f0d2e) (w 0xbba152c1050d56 0x14dc10a848904f6 0x1aac0c782a50d5e 0x10bc351869b020a))))) (q (q (q (q (w 0x63c45342a580e2 0x8640e081050d56 0x19dc09182890516 0x1a6c35983d10dc2) (w 0xa96152842f0d46 0x1184179c46f13d1 0xd4c2ca86af1162 0xb6c08a81e90696)) (q (w 0x1a6c08286ab031e 0xa9435085370d46 0xa9602480010d32 0xa8a1c9c33b012d) (w 0xa8e13987f710ce 0x48c144821d1771 0x19dc35684fb085e 0x1a8c35983d10dc2))) (q (q (w 0x3ac00742a38546 0x7344c283dd81de 0xa8a1f8cb1f043e 0x1a92151c2a50002) (w 0x415182a5885a 0x14dc13d812e8547 0x14dc25488e8825f 0x11044e7812e8883)) (q (w 0x214441780ac8897 0x114e2928504815b 0x2b42fd863f086e 0xd2c1ad82d306f2) (w 0x63c3df846f09a6 0x41435086ab05b6 0x2b6359825b07a2 0x1a7c34b85370896)))) (q (q (q (w 0x1ab4220869b0d46 0x434c81fd0d5e 0x2b8a151c2a303ee 0xf442834437831e) (w 0xb6c231446d84b6 0x1ab41f886b088fb 0x415282a30002 0x2545248b108547)) (q (w 0x454038827b007e 0x41433b86b10d56 0x41635083530232 0xf443d1847115a5) (w 0x21cc24c411984b6 0x1c42088b6709aa 0x61c489831300da 0xfbc4e789250246))) (q (q (w 0x146c290829f066a 0x41435081b3036e 0x1ab408c86b30d4a 0xa4434c85370d5e) (w 0x46622586ac820b 0x1a8c34d8105042a 0x153a082c0490002 0x2ac11680e9009a)) (q (w 0x1fd41208b63162e 0x1ac401c86ab031e 0x16ec40e87a10a0a 0x96c1e882a70b6e) (w 0x1a6435681050d66 0x1a6c34f86970522 0x1aba082c0010d46 0x434c81fd0232))))))) (q (q (q (q (q (q (w 0x1104056810503ee 0x7dc0fe86ad0d5e 0x1a5c34f869b020a 0x434c85370d46) (w 0x1e1c0a540ad8546 0x4665258694820b 0x61e376825b0e75 0x2b605680010549)) (q (w 0x11244ee8873013d 0x9940358a4d127a 0x14dc356803f026a 0x9cc3fb8979001e) (w 0x12400086a5015a 0x6ac59682488093 0x4bc177851b07da 0x12429b82730912))) (q (q (w 0xa7c00080ad1242 0x2cdc14740498546 0x9445d2412f90ce 0xf4433b816f0b0a) (w 0x4bc00741358d66 0x9bc45787f71242 0x402486a3026a 0x12600082a5015a)) (q (w 0x1a9a056c5371761 0x2a5a000c0010092 0x1f1434e8703149e 0x17dc2f9855b1006) (w 0x200c3e28b768093 0x90c16c85ab0382 0x165a097c0e7031e 0xb2c30c834d100e)))) (q (q (q (w 0xd8c21f85e91532 0x4bc10c80b309ca 0xe9c1e783cb06be 0x1240738a63074a) (w 0x10b43828703149e 0x1c2c38787070e26 0x1b4434e87090e02 0x12600086e90e1a)) (q (w 0x90a059c0010e1d 0x27344b9412f8432 0x9962438537026b 0x40248707085a) (w 0xa8c22287128547 0xa8e00080b30092 0x14dc4d681ab144d 0xb2e21684451306))) (q (q (w 0xd4c1a382d512b5 0xe940c58a68866b 0x177c2ad882903d6 0x29340e083350bca) (w 0x39c1e882cb0e22 0x1c1c222842d0e0a 0x293c15187150e26 0x1ba436887090e06)) (q (w 0x2cc02480010d3a 0xa8e00087128093 0x9bc59087f70b91 0x2cc151839d085e) (w 0x10b438340498092 0x402480b38e0a 0x1260b1867e8003 0x27f2151c07f0e69))))) (q (q (q (q (w 0x5e410b42cb8a6e 0xa740ba82ba842f 0x38c29943358a6e 0xb2a1f7c0550152) (w 0x107c55242cb82f2 0x6165800087e3 0x11060b481670cc1 0x112e0b481710cb5)) (q (w 0x130e29b89e512e5 0x13560b381630cb1 0x135432d816d0ced 0x22b41a9890689db) (w 0x148e16d87728a2f 0x29b2299cb3f0e55 0x15522a1cab9085a 0x19622aaca83085a))) (q (q (w 0x420f8b1d115a 0x107c34a456d83be 0x15fe20f86828adf 0x2c8a2c9c41f0d21) (w 0x35c29945b984d2 0x55c0aa807f0cca 0x16e629b85b88a67 0x16f6561857f0871)) (q (w 0xfc632c83f10ce1 0xf4c3a385551549 0x84c19243f187e2 0x5dc54345c98a6e) (w 0x5dc15e45d38422 0x9a42ecc5370422 0x6dc46f8aaa8bb7 0x164a2f0c2690356)))) (q (q (q (w 0x10f41a9834b0b92 0x15fa2e4c5bd0872 0x117a2b6c5550ada 0x10fc29a81e50966) (w 0x139439984e70382 0x62c0ce8a9f051e 0xe8c46f821f06be 0x1cac39b873901ae)) (q (w 0x2a8412644b38cca 0x262c0ac821f019e 0x26bc2b684b300fe 0x1e2432885330226) (w 0x17f42ad87d7105e 0x14dc2e486070bf6 0x9a414881df0002 0x10b42dc85db0076))) (q (q (w 0x1fc2bc824c8967 0x2b0c0d8848907e2 0x14dc21684b315ae 0xec13481df0002) (w 0x2a821f8c5b90bb6 0x33c126824b043e 0x2a0c4d7875516aa 0x9a429b83f10e5a)) (q (w 0xfc62dc85db0076 0x93446f80cf1335 0x9a44d081b10906 0xd2c2b988290b26) (w 0xd4c2aa856f0ada 0x176c2de8439087a 0x41f88543085a 0x124c47d44b383be)))))) (q (q (q (q (q (w 0x87c0d8828f14b2 0x9a439c873511be 0x1d2445686728aab 0x9a42aa898b043e) (w 0x14cc089842d07e2 0xec25986070fae 0x15560ef80010b72 0x2964399843f1175)) (q (w 0x237c10f818b033a 0x15b639d87370e72 0x1dfc3a485170ce5 0x15542b6898b043e) (w 0x1f5c3c485330226 0x150c25986070bf6 0x9a40ef8001085a 0x12ce1f885b90076))) (q (q (w 0x1e2c2fd85430871 0x1d5c10f898a8aab 0x9a439685330226 0x12cc54185550076) (w 0x42dc83f10bb6 0x176427643f183be 0x77c000826907e2 0x12ce1e9866c87e3)) (q (w 0x1c3c38984830f4d 0x218438882d514c6 0xe743818a4f0a2e 0x1104330869d07a6) (w 0x77c00083f10d3a 0x2672059c3f10166 0x145c3aa43f18a7e 0xfc60bb83f08a67)))) (q (q (q (w 0x59c39c85170efd 0x14f429c451787a6 0x15b616d88608aab 0x23422bcc44515f9) (w 0x1fc2b645b9804e 0x2cc50c85168adb 0x14cc39645178542 0x24fa299c3d302ce)) (q (w 0x16f6207841309b6 0x3ec5808b690a65 0x1f84590853f0a7a 0xa84059821f0a72) (w 0x145c134839d01fe 0x14ce4ea89148a2f 0x25c2185c30b07f1 0x17c04a45c995fe))) (q (q (w 0x176e15985d980b2 0x2c2441f8929035e 0x14e401e8b33001e 0x87c13488df1642) (w 0x3d407b800e8bd7 0x9a42aa8b008bfb 0x145c15080b30bd6 0x10f41a9857e8c27)) (q (w 0x2cc50c461d8872 0xd4c3dc46278542 0x2cc29c463580fe 0xa7431746458542) (w 0x1a6603f87388c5f 0x187430387d702b2 0x1876108862f0efe 0x1b461348b35019e))))) (q (q (q (q (w 0x3c3ab84750ef5 0x33c1258947043a 0x189c36882690c3a 0x1b46309864502ce) (w 0x204c40189cb081d 0x10542b7857514da 0xd4c03f8b5502b2 0x1e0406780f70e76)) (q (w 0xf244888b351572 0x2b1c39e46db84d2 0xa041c6840d0792 0xadc279826d1232) (w 0x178424a851d1542 0xf2415080b30a7a 0x189c36d878304d2 0x2cc30986d107c2))) (q (q (w 0x145c0b380ff0542 0xe360bb814c84db 0x84c24ac48314b5 0x2e44ca45178a7e) (w 0x178614482870496 0x1ac410f8b210076 0x2352136c26904da 0x85a1d9c02f0766)) (q (w 0x155433a42178a7e 0x184e13682a10166 0x24a2313c19d11bd 0x2c8400785c9172a) (w 0x14f413587f7043e 0x184c322853d0f06 0x1b46108862e8c27 0x184c27b85790cdd)))) (q (q (q (w 0x1b6e136867304da 0x269c22f86110871 0x172452c85eb087e 0x19cc10f88df0316) (w 0x11c43688659083e 0x19b4322853f0ce2 0x13dc15080b30db6 0x17ae134826d0c26)) (q (w 0x1b6e10f85790b91 0x17ac26a82690da1 0x17ae27d800e89ab 0x1dea368c1b708d1) (w 0x9ac3fb829d0bd6 0x271451d8b188bd7 0x18723c8c7570ef6 0x33c079803d07a2))) (q (q (w 0x191429f86db166a 0x1354135861309ee 0x19160bc89428c3b 0x20fa3c9c4d504d6) (w 0x6bc00789290bb6 0x237c5908b090b92 0x9ac3fb84f7043e 0xa740ba82b48b93)) (q (w 0x1e8e0e6800e8bb7 0x1dec3fb88af149a 0x14fc2e484490f73 0x9ac309861d0f26) (w 0x176449445c989aa 0x29645848447035e 0x2c843fb800f0db6 0x574135821f11be)))))))) (q (q (q (q (q (w 0x9ac0d385ea8bb3 0x13dc2ec81630d26 0x69e26a85c90c26 0x11244a1853f0f71) (w 0x17240ae85d9034e 0x184c27b84d504d6 0xec10882b4834f 0x69c32d826b02f2)) (q (w 0xf4c3a341a784da 0x2b243a2426b8ce2 0x13562168b0e84db 0x1d6a12bc53b04ad) (w 0x121c26145c9846e 0x176605d8af88987 0x28fa2f5c22316d1 0x343c846138016))) (q (q (w 0x1b6e22789808c3b 0x16123adc53d13a5 0x14ec177458582de 0x1e460318a3885df) (w 0xddc1c582d11125 0x343c843778636 0x1e4e0d387628f23 0x15e43ae81070a71)) (q (w 0x15e60d387930ebe 0x15e23dccb1b0d55 0x48c14545798aaa 0x1438c47c1853a) (w 0x1f1e0d3875e800b 0x19ba083c1070eb9 0x623efc74507ae 0x65442347e1840a)))) (q (q (q (w 0x211610e800e901b 0x6242ac15f0d11 0xb544ab47938f26 0x220610f877a90ff) (w 0x102a449ca6b0d11 0x15e400c48a786da 0x11243e7877a8af3 0x22ae29c853f0af2)) (q (w 0x22ac134819511bd 0x81450248ab8af2 0x15e62bc88ab04d2 0x2b140f88a5514f5) (w 0x72e04181ca9157 0x242a45dc3530b2d 0x112c34e48c184c6 0x7243bd48d58882))) (q (q (w 0x24a42238a5891d3 0x87c520490b843e 0x87407a87ca9237 0x249653187029243) (w 0x3ac3fb81ad13b1 0x24f60b486b09263 0x58c485811f0cfd 0x242a4a3c69d001e)) (q (w 0x5a40078677023e 0x27624a3c94702de 0x211414447c98f92 0x255e08f8676929f) (w 0x24ea3cbc7970555 0x104c207835f082a 0x31c0b981089277 0x126024869c92b7))))) (q (q (q (q (w 0x25760e4821d051d 0x1240b781690ced 0x1c0c0b486a08093 0x1c340b486aa82df) (w 0x25c608d800e92d3 0x8844db49798092 0x260e0b486b29303 0x279a4c2c2db0e71)) (q (w 0x8743e4498b8106 0x2486490800e8f93 0x7ba4c2c9850ee9 0x266e1048995832a) (w 0x94413187d50cd1 0x184c5368a42933b 0x242c0078931133a 0x87c14482911236))) (q (q (w 0x26762bc87070eae 0xbb24d3c475160d 0x242c00749b78606 0x242c1b989929217) (w 0x2714304800e9327 0x19ca4e1c77b081a 0x3ac1d289251346 0x51414f49c5819e)) (q (w 0x1d22062c21d018a 0x10e42fd882f138a 0xa4406280eb1572 0x2c644a78921001e) (w 0x26744e184150ef6 0x26141d040c58af2 0x24843a483d10f5a 0xd7c1ff849f039a)))) (w 0x1dec4e18415018a 0x62c449133a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14966702233),(2,188030850195478),(3,14794586003383372562438),(12,1425454),(28,133606435250206),(29,12953559070),(30,17248731222),(33,14228750473),(36,105563586043937),(39,136904835760332),(62,1099011914439475347),(64,3689794717289609232450),(81,1598832846787936290),(86,136905372721336),(89,1004403328727646255),(90,67132504405819075231679726134323593248),(98,41210976781975995970726111472006209568),(130,65591937173778705698422924),(131,17248862304),(138,255041945181199821217651351566),(140,9150404801458388541468),(151,1396214294466838550),(154,9445854489605358502102),(156,140754200436944),(158,14832328853),(169,1967611635298214628990811881299983),(183,105559626465313),(195,1116992768381034553),(196,1819509228529090594),(198,134705006960819),(200,77380440032896890051510454),(201,1324114369164140550),(211,106115153797167),(226,163830185680906),(229,129204428857483),(236,212523165492200682788326650029407069528578917757329434),(237,66196547657538609962229900),(240,3288653839),(241,1616818107568144398),(255,123616834470152191827386402),(256,106114818744474),(267,132504104665241),(269,168228769128466),(278,222109200965650),(299,1121530463808970936),(306,1121523315976691926),(309,8855401009271242760281),(310,128657222991961),(318,1360181098931675174),(337,128646014820367),(338,14967037982),(348,136902150955161),(356,4464639041976339365922),(357,14966857881),(363,3579060206902842753046),(364,16624574905800796888285198),(366,12027736546106405347334),(367,7674566196924746129544),(373,1040455773099180175),(375,1121528813937164464),(377,140753663295593),(384,1094502817254269082),(389,1117012018827821193),(392,181424519471114),(397,8634076146023963771018),(402,1153058409979445424),(403,96722920708922994317451296),(407,129207784546474),(410,1004408831588147353),(416,133605361008787),(423,1153058410046750904),(432,12618009843415447429145),(433,185823102918674),(443,599233709365912283561411625098),(447,29319698112943135964528654),(448,8191340768109532520602),(449,819708462857895969),(454,8117436690524915581076),(457,8154397742012795306120),(459,14508844000472858901004302),(461,73752592536779443454320793),(469,36574286124867380446691360),(473,14564253847),(494,100615582834826),(500,103365838348427),(503,1521344144983414478845445878800407),(504,132504104698013),(506,136354006220952),(507,100059182276633),(509,8966180598543021744346),(510,100059182391311),(513,26296202859679909463449614),(514,1292624905967648790),(515,64327000678444),(524,123314123386407213708361757),(526,299601136580997818180438376462),(531,14832844956),(532,279807093454708262015361998880),(537,10551929453568162258958),(539,108202698242195238399959087),(544,864774697848676383),(545,2900067),(549,83569393803297),(550,64324853137426),(553,1693419986586632248),(555,1017931175274881110),(556,15052993577442286829634),(562,13023757126250176700438),(566,113643491624268673533354039),(570,1157554312287314059),(571,1085496717511073962),(572,1621357445551800392),(573,117658281533526),(574,13208332681419566997542),(578,3579060207452397232153),(586,1153054011463360688),(593,11843318655411108053024),(594,8965964397720139874442),(595,8966135553199758000274),(598,15906717905),(601,8486186877131357364311),(602,26296202859679909463449626),(603,10552181672741024563231),(604,96768768688167),(608,117570471175457090184601610),(609,1121523315976691927),(610,15906709713),(612,1157554312018534570),(618,1094495120471548039),(628,1116992773347090489),(630,85772108308513),(636,64684246671374755394920582),(637,129205234016395),(640,77682450086326070702104711),(651,132506856513729),(652,100949475365906288218857546),(657,8855473044873370263623),(663,8523395679932774531207),(665,1117026313419038930),(673,1117015313335722073),(674,4464580488031405129753),(675,14499438098204019736582),(676,14647012050793696149510),(677,1747451634491162658),(678,3689583029963033165842),(679,14942159955973048975366),(680,15089733908562725388294),(681,1842027226665943074),(682,16711925953),(683,3023169),(684,3514655),(685,3547439),(686,91582698169463164836765710),(687,121510599155912),(688,3449113),(689,3514649),(690,3547417),(691,19948530528354027813552134),(692,96768164479022),(693,3416349),(694,255042247670909137507758366745),(695,1116978477548707933),(699,1116998272918749241),(700,14899749047),(701,277330306866276256178634063906),(702,299615645461932311582263738393),(703,85768417288270),(704,8338820125312871612444),(705,3187043),(706,436897546729095197),(707,3186983),(708,1094503916765634699),(709,3186987),(711,3350827),(712,10551974489564368805902),(713,1080949679992873053),(715,12322888959833724805134),(717,2810191),(719,14942313105852063088706),(722,1094496770007457939),(723,2892087),(724,1400655222267117600),(727,3547447),(728,77380144830941365928329350),(729,3350841),(730,3579060201952221806617),(732,1094475325906215047),(734,601711403312841325522302951578),(736,3547457),(737,1292586425275121693),(738,13208413754460270772294),(739,3285347),(740,83568722632727),(741,2908499),(742,16712081630),(743,15052993570294320398402),(745,16711688349),(746,1121529913046376658),(748,12617703571),(749,869295894964707481),(750,1121528814205984976),(752,846777897297789062),(753,98416425255046),(755,117657945710681),(757,9482720957803475165331),(758,378348000310943754),(759,999919527894007947),(760,8523395679382683443335),(762,1062978719844090060),(764,9445818454759481909424),(766,118209782145162),(768,8670969634171382808710),(769,1121529913046393045),(770,2454431560583041301546289728946210),(772,14161469587),(773,1053940181017772170),(776,2941281),(777,1099011909875818634),(778,2941263),(779,29319845686869884500394006),(782,133055806881931),(783,85222285721734),(784,297139463225707137219013705794),(786,8966203116541158547657),(787,133606166429879),(788,34156139261156903793066016),(790,1094496769940209811),(791,106115221553309),(792,864757652734271518),(793,36574286084320138514137113),(794,279803768576604364068803043350),(796,8966117537701803770003),(797,1116998270905163831),(798,2435204432949642608646),(800,136354006221005),(801,133605831188693),(802,140750441873561),(803,8670969634721743126733),(805,133605831123122),(806,1508723469435748366),(807,8486502191785355919560),(808,3416445),(809,23879015370781403396653070),(810,11437373169657520209951),(811,279794095952431733781381193750),(814,1117020815256895700),(844,133044061331471),(858,133602072543379),(865,1094473127487160458),(872,127008761061542),(874,16926990841650492131713038),(877,36271648864101102147436578),(878,121510196502728),(879,9445854495652940931288),(880,436897546729029661),(881,8966117539901095518355),(883,36574286156395326617550880),(941,136905439895745),(962,12322934001327489499206),(963,14832836817),(964,3383655),(965,3383583),(966,2629919),(967,1445673074652561430),(968,73148203427459768584888459),(969,133053860470958),(970,1117019159009239136),(971,19647258394225192691089440),(972,1616858794464968760),(973,2941215),(974,19647110820264355939139598),(975,11945877531),(976,3449209),(977,129204093075590),(978,1697919189174255696),(979,1094503917638443206),(980,119311441690777),(981,3383599),(983,299615645461932312132019552281),(984,36574286124865180886564896),(985,12986944725439260139551),(986,13872496542763753201752),(987,1589788262728417302),(988,126449676247070),(989,1585320401054203933),(990,101167352135815),(991,36573843430029008950460454),(992,120409476645021),(993,11806208974138932191257),(994,3481959),(995,128655813959727),(996,12282151059),(997,12282380438),(998,3088695),(999,131957167767727),(1000,119311240405195),(1001,108816533228413648066371622),(1002,1094475876802961555),(1003,3547423),(1004,106393478558004242907856928),(1005,129204361674894),(1006,11142297321521979711530),(1007,1053959970750406745),(1008,12953460782),(1009,828762948495417479),(1010,1035927976296177703),(1011,11806425149669892284448),(1012,14206428078128464511811598),(1013,129204092256286),(1014,8191322754810400415879),(1015,127006882062514),(1016,1044962120431952007),(1017,133602676392070),(1018,11437526296992653131814),(1019,101167351931027),(1020,9445854489604284416153),(1021,1445673074652528654),(1022,19647258394216945615552526),(1023,3514721),(1024,2892097),(1025,3481935),(1026,75263048690878600000471176),(1027,3514703),(1028,24181431311148993462222862),(1029,3449143),(1030,129204898627759),(1031,117660629778465),(1032,129199260655659),(1033,10537361542),(1034,1842027227538497570),(1035,1094495120471548102),(1036,3481903),(1037,1445681871819423758),(1038,3383607),(1039,36574286084320138514333728),(1040,11843201539279130247199),(1041,19647073926779507122053142),(1042,2810167),(1043,1292563883072208918),(1044,3449175),(1045,2810143),(1046,1292581477405999126),(1047,3383639),(1048,1433735),(1049,2547999),(1050,1153054010322264240),(1051,9150548936445525671993),(1052,1117010367546597430),(1053,2892119),(1054,1153058408301527207),(1055,12617924747),(1056,616549756645688114913227431975),(1057,96218744242310),(1058,100617327558790),(1059,129204428857510),(1060,129758144315567),(1061,1153054008711315609),(1062,1094504467595583658),(1063,19647258394225192422604814),(1064,3383631),(1065,1508759207657734176),(1066,702614320642777113),(1067,1000285777286411089550051131417),(1068,1508763056686546982),(1069,2744607),(1070,12987052816778924843040),(1071,121508719665298),(1072,26599578080260235488075790),(1073,1094495120404332698),(1074,1040432130981970062),(1075,12282388510),(1076,16645005533),(1077,13208413754460270542886),(1078,3481969),(1079,999920078253408331),(1080,72846304000435343800713352),(1081,16108069073),(1082,792727553399939208),(1083,1035947773276839975),(1084,67103316034431699526033558),(1085,239461563727241191395351069539826104671591923464716302),(1086,7969930299079227023496),(1087,999917878961037335),(1088,15704973491),(1089,247607957051759257103510880262),(1090,13872496542762679066649),(1091,119307481817234),(1092,1117021363333701687),(1093,19647258394225192691040270),(1094,121510196510876),(1095,1441255788969918496),(1096,1116976274834137143),(1097,1116978479696125980),(1098,13872496542762075086873),(1099,13208332681418425950255),(1100,10551893420373096783894),(1101,129207784136843),(1102,129207784038539),(1103,13872496541113814548536),(1104,1360165705768886314),(1105,8191327264458147258515),(1106,120406926246022),(1107,8966117539901095993546),(1108,1103514963975757970),(1109,73450324183863695800156299),(1110,86441406191725022686732313),(1111,12282175623),(1112,3449191),(1113,999917328870465671),(1114,8191349782456284315798),(1115,140753663525072),(1116,7674714826158548041864),(1117,100949475365906288218857486),(1118,34155991763780352463994912),(1119,13872496542762007986201),(1120,299615645461891771488432029721),(1121,1153058408301527145),(1122,140754200461528),(1123,1153058408301527217),(1124,12282355854),(1125,111225344855148633803726895),(1126,140750441906336),(1127,8539496118570289373311757392994342),(1128,133602945056918),(1129,133602945089690),(1130,105563317608481),(1131,8966117539351138853014),(1132,1121515064739938452),(1133,8966135555399117086874),(1134,12986944727638752886809),(1135,133603012305062),(1136,1094478073879937158),(1137,1292581477406097430),(1138,29319402748838783467339798),(1139,1292586425544015904),(1140,16241778859),(1141,999919527894032538),(1142,10551929440923711389721),(1143,133605831098551),(1144,1099011915513651410),(1145,8634076146574324023500),(1146,16926990841650492131688462),(1147,1441187618644819997),(1148,15906717917),(1149,132506990739649),(1150,9445854494553160679600),(1151,963870386016665623),(1152,29319698144468883111936022),(1153,1153027619828244633),(1154,128656552321195),(1155,1292586425275514912),(1156,29319698112917294823981070),(1157,74962366969655361618985094),(1158,7933050323380293140618),(1159,134156727894199),(1160,136904701575361),(1161,121510733349021),(1162,1117026313418997970),(1163,69521204589670402100478086),(1164,16443654365),(1165,16308953238),(1166,29319698112943136233275424),(1167,1544765462205054998),(1168,118209782038662),(1169,29319661219450040407744537),(1170,1035945574924869696),(1171,72543076349276516007379080),(1172,1094503914349478027),(1173,29319698112917294823981078),(1174,133602944925831),(1175,13577312604388730871887),(1176,12282175635),(1177,9445818454760085913776),(1178,26599578080260235488083990),(1179,26599578080272879938953242),(1180,132506655146167),(1181,4503237210804313755287719671758870),(1182,133047417053217),(1183,1080993118353596618),(1184,12987052816778052313120),(1185,140750441873568),(1186,1292559484488859662),(1187,5030639290085025961757006457741345),(1188,6774572421017909044438524787998786),(1189,9445723872569230336154),(1190,34156139369264188121284678),(1192,3514711),(1193,1094503914081181830),(1194,1153027619291398297),(1195,85221479530524),(1196,120406926311558),(1197,6789108968389319221384),(1198,1058446529491320979),(1199,36574175471427285001371728),(1200,134156727582867),(1201,999917878962176135),(1202,116009685147786),(1203,127008761258119),(1204,1035933474257379361),(1205,3689583026114675359754),(1206,55497297295262840561903855236347904066),(1207,10551929453568162258970),(1208,86322065784966),(1209,1153058409308504280),(1210,136904701657271),(1211,936845488912662561),(1212,7084247858122005946401),(1213,8966176093294126874824),(1214,1044962122311319752),(1215,15503999174),(1216,1094498968963309715),(1217,1116958684795641889),(1219,1585331396774920224),(1220,129204563075226),(1221,132502896590987),(1222,999920078252826699),(1223,34155991687204313848217632),(1224,999917328870269063),(1225,614091710215587894905177063558),(1226,100617126535338),(1227,11806353092076122865689),(1228,1094503917571096746),(1229,132503433502890),(1230,41210733373252502596295325077430083616),(1231,132505379938504),(1232,132506722107585),(1233,4464548965583463874585),(1234,9150679564477508780242),(1235,1058472370967863435),(1236,1445681871819456526),(1237,1441218405574549536),(1238,127008761258150),(1239,1121528813333258424),(1240,1085496717980950733),(1241,16174973137),(1242,7674768884197953224840),(1243,126457192980614),(1244,117269494144196338226946082),(1245,1058466323184050376),(1246,122105197422654854925770786),(1247,1153054011328954543),(1248,136903762043084),(1251,1044936280432230553),(1252,1058466873409683595),(1253,1504313881341321230),(1255,136903761952921),(1256,1121502421899804825),(1258,133605831155925),(1259,128104917229738),(1261,1153058409375531191),(1263,1121515065209725078),(1264,96768768655495),(1265,1153054011328692305),(1267,132502896590990),(1268,140753663492304),(1269,10551785325185745502233),(1270,1067475172176052429),(1271,999917328870719511),(1272,133603280740506),(1273,1094503917571219669),(1275,14698111110),(1276,132506655146159),(1277,1058470171877130378),(1279,9445854494553160745144),(1280,1049453074199085196),(1281,8966198612941531087050),(1282,1040432681274704047),(1283,1094498968962941062),(1284,127005405601962),(1285,103365905604778),(1286,1099011912090706067),(1287,12282388576),(1288,8006855301971831169081),(1289,828762948562706598),(1290,1896072624640639014),(1291,571996609764109550677930729494),(1292,16175055041),(1293,8486502191235264069775),(1294,8486502191235264069766),(1295,69521425968616430548181126),(1296,1896081971361939512),(1297,1094498968963571890),(1298,2028404386888390116771249403281414),(1299,1153054011261788336),(1300,11946639421),(1301,1085495067505336496),(1303,1040449725651321031),(1304,11806461178467179749408),(1305,127008760782983),(1306,8523395679932774949014),(1307,1040455769877831815),(1308,599230082477750450636423577739),(1309,1089992620221554834),(1310,12617969311018801094687),(1314,12322934001327489499150),(1315,160949132097932079029763121166),(1318,131957167767722),(1319,105557411618831),(1320,240186664156269352916145717279),(1321,133052786663488),(1322,792729753094414482),(1323,129208119992495),(1324,136355751149746),(1325,1153054011463368880),(1326,999919527357022355),(1328,1094503917571063974),(1330,1094503917638443174),(1331,12416573610),(1333,9150287705671201398812),(1335,73450730043779953600913542),(1336,968374537145409671),(1338,119857237205085),(1339,819711762869313590),(1340,6493974575657579004040),(1342,828750302635278484),(1343,11812593803),(1344,1058470171877171338),(1345,14631010397),(1346,15772098735),(1347,136902151110816),(1349,67103352950441142543122578),(1350,11812593799),(1351,11812593810),(1352,11745247375),(1353,96768768688274),(1354,4464530948985931104288),(1356,108202661326189092844003375),(1357,1020159310901253465836785958944),(1358,129204361674887),(1359,1153058410180575399),(1361,93998447024000802773991456),(1362,12987016787981905813536),(1363,26599578134329822517215302),(1364,1121528814205984944),(1366,8228225256203448934566),(1367,2810159),(1369,999920078253867165),(1370,792727551990628385),(1371,1094503917571219657),(1372,136353804386393),(1374,128107064443020),(1376,129207784521867),(1377,963853889651286094),(1378,1094495120404078731),(1381,133051108237399),(1382,96768768655499),(1383,1153027619828392096),(1384,15772475422),(1386,15637799054),(1388,846772947549085830),(1389,999914576467411037),(1390,112163810410637),(1391,10551893420373029634070),(1392,12987016787981637378080),(1394,1080949679992610877),(1395,119860794843274),(1396,1094475325906272403),(1397,105565062922394),(1398,914327493124898955),(1399,1117021365884297321),(1400,70730536269184798213693594),(1401,9445818460804648018063),(1402,129205234172079),(1403,981870491076845706),(1405,968375087236792473),(1406,136355751149751),(1409,136904701427878),(1410,8191340776356541243546),(1411,17181663447),(1412,133603012305073),(1413,16443654355),(1414,1099011914909573335),(1417,999920078253801629),(1418,16108069005),(1420,1058467972921311371),(1423,133603280740522),(1424,133603012305031),(1425,140750441906360),(1426,12618036865013211848726),(1427,101167351849095),(1429,96218677297291),(1430,134704402981043),(1431,824254950485901447),(1432,132502896558222),(1436,127006546452650),(1437,100617059246230),(1438,986385087162826907),(1439,14967038030),(1440,1035927975088218151),(1442,279803768724178326555694850080),(1443,963870386016215063),(1444,69518842685763405895426071),(1445,2744631),(1446,255032272593907155633241767950),(1447,9150620988537844391975),(1448,1094495120403939478),(1449,1094495120404390089),(1450,279803768724178316658479456278),(1451,12322780866295170981919),(1452,100949106358957323512569887),(1453,11437373169657520111647),(1454,67103352950441142341681286),(1455,23878056036510077672480790),(1458,52779712503823),(1461,1157558710065111223),(1462,100617260548231),(1463,11843201538727830872090),(1464,1153027620096827552),(1465,6442835983),(1466,134156727763127),(1469,1157543865919889555),(1470,11806425149670160719904),(1471,96768768458887),(1475,1040455770481934478),(1477,11143175519600959127590),(1478,117653515919375),(1479,14942313113000029519938),(1480,29319845686895725909688352),(1481,11806461196059701379097),(1484,100617327706140),(1485,1094473127554310310),(1486,85767141990461),(1487,133605831172243),(1488,51683312953622706023219214),(1492,1094501718279028764),(1494,129204361478183),(1498,11142045110595588571147),(1500,100615582793866)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570493 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e24580430619 0x267448589930b49 0x107c33f40c5818a 0x226c4528756861b) (w 0x1eb63bd8449018a 0x1392485c1f714a9 0x20fa4a7c0bf0182 0x87c007811f053e)) (q (w 0x1eb63d680c50af2 0x3143d680b90f91 0x1eb61c7864e818b 0x1f2635281690e0d) (w 0x25e6024811f12f1 0x24c646a8931128d 0x15e4062893d0e25 0x3162bc80c51262))) (q (q (w 0x267a498c6430849 0x21d40ed809b0082 0x83c4c5806b0106 0x26e07a8b5080d7) (w 0x7ca0edc1650cc9 0xdc427249478366 0x49c51c49858442 0xc542054993801a)) (q (w 0x267e07a8a1e933b 0x270e18a8127081d 0x206e3f381fd1035 0x12ea4cec99d11e5) (w 0xc5c20549c583fa 0x172447f49cd91e6 0x245436e893e8b93 0x28bc40b46dd8c86)))) (q (q (q (w 0x274e17e83bc91ff 0x1ba24ecc63b0dd1 0x1a74527870d169a 0xac01383c493bb) (w 0x5be0b7872e93cb 0x27d63af81690e1d 0x57c34e49fd8d5a 0x19620afc67f0cc2)) (q (w 0x97450b4a1f82ca 0x1f0c06a878e945b 0xb3416784248f1f 0x28be3e4874c8f87) (w 0xfec22283391261 0x17e619985f887f7 0x22da498c07f0031 0x17e251cc3330672))) (q (q (w 0x2ec48b4a3f8426 0x12244ed49178016 0x59c06a8b549483 0x9dc4638a869487) (w 0x58450f48c78a7a 0x1cb41a98754943f 0x292e13a8ace9493 0x1a9a52fc2e30fd9)) (q (w 0x124384868902c2 0x298e41381548093 0x29a635083530d5d 0x19a2536c0d50fd1) (w 0x5745b84a739486 0x29ce0008a7294f7 0x2a1a544c17716e1 0x5ac33b4a978422))))) (q (q (q (q (w 0x57e0af8a1f0cb6 0x1bea0b5c4e90551 0x29b250fc67104b2 0x19c435786fb1082) (w 0x228e4518a8a9083 0xfa654683e911c1 0x2342470c1a513c1 0x1944b849e181ee)) (q (w 0x2524b8cb1f13e2 0x14ec5204a6d8372 0xa440e0828c9483 0x1fc617387f0851b) (w 0xe4a550c1991605 0x35444c43938666 0x176e13a85da9557 0x282a558c1b703dd))) (q (q (w 0x2aee15481f70522 0x2afe19c832d1091 0x233a549c2091525 0xe2c3d648cf84b6) (w 0x107410c855c8f5b 0x17f4496441d83d6 0xcb424e81cd1242 0x2dd2490c4250672)) (q (w 0x9f2496c38b072a 0xce42fc849d03ee 0x63c37d427d865a 0xe5446245f98ee6) (w 0x2b2621289c1158f 0x2b1c2124ad3957e 0x84c4994a3f947e 0x24ce29b8a3f0f0e)))) (q (q (q (w 0x1b643aa87c91689 0x1eb42128abf1472 0x1f0c383872d082a 0x28fe3a6875307f6) (w 0x19a2549c1c91525 0x1b64000807f0daa 0x138410c82231526 0x28e4212838b072a)) (q (w 0x12e2563c6f10e5a 0x1b640fb88cf0392 0x2a945a2898f0bfe 0x2b1c3aa835308e2) (w 0x1d4451f86a50f92 0x1c1c12d83fb0e9a 0x1bc43968753082a 0x94436a44b98eb2))) (q (q (w 0xadc334807f02ba 0x84c2ed86d90576 0x138410c82231526 0x28e4212838b072a) (w 0x263e14e86f10e5a 0x29ec57a81f71179 0x29cc36c4a39853a 0x263c3aa84711472)) (q (w 0xfec3a687510a72 0x109c20a84b90d4a 0x1d64378872d0ea6 0x1f2403f841c8973) (w 0x1b640e0818f0d4a 0xce41968abf093a 0x1d343a887ad084a 0x1c1c12d87c307f6)))))) (q (q (q (q (q (w 0x1d64378872d0ea6 0x117a20ec4b90a6e 0x7040c7807f03c6 0xcb455f849d0db2) (w 0x11c421f84250672 0x1b7435287510f5a 0x14fc3e183fb0eaa 0x1d6425c8537083a)) (q (w 0x78e378872d0ea6 0x165421f846f1429 0xccc13e84990996 0x213a13ec32d0672) (w 0x1f2403f84290a56 0x107638381fd0d4a 0x10743aa853b04f9 0x105455f86d9031e))) (q (q (w 0x1eb429b8ac884fb 0x1d343a8827d084a 0x1cb43a987c307f6 0x2b4a13ec1e30de2) (w 0x24cc50c43fb8a7a 0xfec36c8a430eaa 0xae435286690e9a 0x105437881e304fa)) (q (w 0x78e3968753084e 0x1d4c0f1892d1241 0x9f6413889883c7 0x19ba1fdcabb0559) (w 0x1d9220ec7710f5e 0xe0c37944259306 0x27c40328b1e8707 0x29c407a800e80cb)))) (q (q (q (w 0x9c5974427849e 0x132e0f880188973 0x1a6a36cc1f716bd 0x21822e4cb470b92) (w 0x13bc46246dd80fe 0x18e607686388f87 0x1bda3e4c82b074d 0x209e3a186ab0806)) (q (w 0x1a8c3778b4d0e85 0x24b629d89fe9243 0x173a43fc87f068d 0xd1a1edc3db07be) (w 0xca425e43df85aa 0xd542fd862b0876 0x24ce34c86b08653 0x29121aec32b06b9))) (q (q (w 0x10b44cf498390b6 0x267e5528738931f 0x25140ac49ff883e 0x2400680fa928b) (w 0x14400e8a24942b 0x55c0f481e70152 0x8bc3eb855b02b2 0x14629d88fc803b)) (q (w 0x674241826f138d 0x2c3048a1c91fb 0xab400e82aa8c13 0x2940aa401d8b82) (w 0x1dd2052c0d10202 0x48c3ab40d18eb6 0x52c3c381108eb7 0x287610885da938f))))) (q (q (q (q (w 0x59c0b186730d26 0x24f649e87130d62 0x1d8a512c27514f9 0xd4c1bf493d927a) (w 0x28e614d8b7c86ff 0x237251fc8150551 0x1e2c2db85fb10f6 0x235445680d705ae)) (q (w 0x69c059807f0ce6 0x1c9c3b686e50002 0x21ee3b186b10d96 0x1c416d88650ee9) (w 0x1f5c4178159074a 0x2032432c6070bf6 0x10f41a9877f0412 0x2b2c06b886514e3))) (q (q (w 0x29ce0e487630ce6 0x2722538ca710ef5 0x22a400784f3072a 0x9cc28e87e30fee) (w 0x14dc1e483d10f06 0x2cea279c42d0e92 0x13cc5388865019e 0x1ce43a486b114e6)) (q (w 0x1d5c3bd842d0392 0x1c4c529833489e7 0x58c0b486730d26 0x1ac43b184f302ce) (w 0x87405c828e866b 0x1f8e10e824b09e7 0xdde10e828506ed 0x1c223fbc2710495)))) (q (q (q (w 0x49421740b38166 0x22a655783a690cb 0x22b24e4c4e913b1 0x19341a249d982ca) (w 0xe9c4c683488c9b 0x15cc2ba88291006 0x13e2538c43301ce 0x6fc088810f005a)) (q (w 0x85413d803f0ff2 0x17d227cc4891482 0x10ea520c4990656 0x5944114a73882a) (w 0x5943c74a7b81aa 0x9c40ca8a128f1f 0x25f417e84669427 0x61e0c3870285fb))) (q (q (w 0x119e1eb80d70745 0x23b2175c2eb170d 0xaa43cf897d82ca 0x1e7e0b285c10fae) (w 0xaf253ec29d1511 0x2a260e4820d14ce 0x9d4333816d0e7d 0xaec15e829d0d0a)) (q (w 0x5b60ae803d0422 0x2b640a480890215 0x5260b6880e8113 0x1d220b6c2751205) (w 0x256c05e85e309ca 0x7240e3800f088e 0x7c45bf81ad0332 0x4103803f03e6))))))) (q (q (q (q (q (q (w 0x2360468104901f 0x1d2427387f300f9 0x5240a68291103e 0xfa43a4407d801e) (w 0x1d2c41b807d028e 0x23404f806d139e 0x1c1401f81730792 0x81c23d803d02da)) (q (w 0x20c042800f018e 0x33c3fd82a880fb 0x444085829104a2 0x3c063807d0112) (w 0x1c40428083085e 0x5cc0a48001101e 0xf40b68705007e 0x134a03ec6a308f6))) (q (q (w 0xd6404f40898906 0xf429c408d80da 0x149c154407d80fa 0xeac082c6070b82) (w 0x2d43fe41478872 0x2d60ac878b0b6e 0xfca0b6c29d0515 0xf409a43598002)) (q (w 0xfa63a28445090e 0x7f43f3807f1351 0x1c41ef846a88f7 0x66450481f5036e) (w 0x1fee000866687bf 0x52452c82190daa 0x1b5c395807f088a 0x1bbc351803d0a72)))) (q (q (q (w 0x1fea407c74507d2 0x1d2c377880f04ba 0xfa601e853907d2 0x7240cc86d11411) (w 0xfa63a2844507d2 0x7244c48b3d0e79 0x2a94294892e8da3 0x1ffc315872b0e7e)) (q (w 0x52422f86190f12 0x2a7c26b86d08ff7 0xf43fd84710e96 0x7bc0c5843f0e86) (w 0x7bc0d684470392 0x115c22381c9040e 0xa40d4445787d2 0x1b460fe8a7a8353))) (q (q (w 0x86a3fdcb8d0dad 0x20745c5823d030a 0x7f43f385b70f56 0x203e01e8942830b) (w 0x153c2c685a30309 0x55c08b84c0830b 0x1c6435f86a31242 0xa5c2a586ef0292)) (q (w 0x199c2ac807d0d0a 0x213c12c82530b32 0x1c140fe881b03d2 0x11540a486bf0e82) (w 0x45e36b86ef031e 0x199c20f8a430e55 0x5dc0bc86a30d0a 0x1bbc08b880f0e7e))))) (q (q (q (q (w 0x1d2208bc7fb0dae 0x45c14bc74307d2 0xfa60618224822f 0x52435185c904f9) (w 0x9d408b44c18dde 0x1bbc0c782968a97 0x130439542978dae 0x94436b854b052e)) (q (w 0xb24281454b822e 0x20743e2863f08be 0x5c0c242c98b56 0x8f4120804d0156) (w 0x207414b881b03ca 0x7f43f385b70f56 0x45c128854b0e0a 0x52438c86bf0dae))) (q (q (w 0x7241fd40178dde 0x5c22b8748809b 0xf6c40a8996802f 0x1a1403e866704b2) (w 0x1afc3a0841b083e 0x252a08bc6ef0e32 0x16820c2c6850246 0x2ac10d84430b8e)) (q (w 0x63c11e824108be 0xfee0008538852f 0x1d2c12e82170ccd 0x5c3a381bb0912) (w 0x13ac14b44578dde 0x1e8440588b10a06 0x1cfc55c87ba8a97 0x152c2ff814902f2)))) (q (q (q (w 0x1d2c23786ef08ae 0xf40dd82bd0912 0x1d1c24187430426 0x115e14e8685002e) (w 0x1d140e4820913ad 0x120c3a1458d8032 0x16ea2ccc0170e8e 0x1c1441b82a90a96)) (q (w 0x16863a586ef0292 0x1664148846f08ae 0x163400b87470912 0xa5a22bc0170e8e) (w 0xa5429382c90f32 0x1b5c0c785a10532 0x1c1441b874515ea 0x120c0dd8743056e))) (q (q (w 0x1bbc35f87410e96 0x11bc00b8747007a 0xc4c589429588ae 0x1d1c2448294852f) (w 0x5c3a38215002e 0x5c10a8746852b 0x1d2c12882ee8593 0x165440587f5047a)) (q (w 0x1d1c5c6818f03d2 0x1bbc1648295002e 0x45c21d44578432 0x5242db85fb0f66) (w 0x7ac1f78344822f 0x1eac428815702b2 0x1a8c39f81170f16 0x1cac5c684d30696)))))) (q (q (q (q (q (w 0x1c6435f845703f2 0x5c3a3803d0292 0x1bbc0c782c9052a 0xfbe10b85c8822f) (w 0x1bbc11e824304a2 0x61222bc0170e8e 0x52421d8415083e 0x134c39f834b007a)) (q (w 0x115c2d687ff0e7a 0xa5400b8747007a 0x86408b87050592 0x130208bc6ef031e) (w 0x1f4395866704b2 0x48c100870500fb 0xd2c21d841f0d0a 0x524303873d09a6))) (q (q (w 0xa5400b8747007a 0x616377818f0592 0x1bbc0c7807d0ddd 0x16364d984d280fb) (w 0x94441b851b09de 0x1c1403e868511ee 0x1d1c3a4803d0292 0x17041648295002e)) (q (w 0x2264351407d830a 0x1d1a11cc1490472 0x13021f7c01707de 0x8e412083ef04ea) (w 0x1bbc0c784570e56 0x6143eb85af00fa 0x1d1203ec1170e7e 0x1f43a18a2712f6)))) (q (q (q (w 0x5c3a38749007a 0xa7a03ec2c9052a 0x3c544828f0236 0x72c0cb808f0fe6) (w 0x7c40f78af509a6 0x1d2414a8a5b0392 0x5c3a382c9007a 0x173a00bc07d0dae)) (q (w 0x220a03ec3cb079e 0x40400981d70466 0x56408182ad014a 0x45e22289fa811f) (w 0x19c43888a7d0001 0x58c0b381690d22 0xaa20c2c7610a6e 0x5a43b0408f811e))) (q (q (w 0x259422388ee83af 0x71c0e488df0346 0x1ac449e84328467 0x110438442398dfa) (w 0x7960fe81e4852b 0x232a164c2091411 0xcac4da43ef8aae 0xfbe1f78b7c8883)) (q (w 0x181a01bc037013d 0x1fc0fe8aa5003a 0x130612c8a4688af 0x1f6a269c3d71181) (w 0x155e0e481f10356 0x166612c81650da9 0xd822d0c06315cd 0x96412045c7905e))))) (q (q (q (q (w 0x7dc0fe85688d7f 0x39c3e484328ad3 0xd34040845c8daf 0x200c3e2834706a2) (w 0x103c44684128103 0xd661d883588ddf 0x9144228b271191 0x1d064398a408e7b)) (q (w 0x1b7616d81670db9 0x1aac3ae81670cd9 0x1a9c0b282948f33 0x1ece46a82958cd6) (w 0x1cf43a4887b0e71 0x1cf642280f7043e 0x18d439c47fb8a72 0x219c3bf867307a6))) (q (q (w 0x14f429d803d11aa 0x3bc067821f0ff6 0x1fee507884501ee 0x643ed83770971) (w 0x2c9c123821f0ff6 0x1cf442280f7048a 0x2b721bbc21f0eae 0x273c07d44b98662)) (q (w 0x12241a7473d9382 0x1fee122853b043e 0x7b2135c26b0ec1 0xddc0e38247040e) (w 0x203e00c83770106 0x16424e84c51579 0x734145805f00ce 0xddc10f834f1102)))) (q (q (q (w 0x2b941554059848a 0xd6429c434f8e22 0x147428d838f0612 0x10b407d43599232) (w 0x2c2c28e438f8002 0xe3c4e1840d0e7a 0xa041ac87570012 0xddc40781df00b2)) (q (w 0x16610f821d048a 0x87644c885b16ad 0x2cb416889cd0ead 0x6341bb85371616) (w 0x1d5a0c6c21f00b2 0x13c28f4281881e 0x17bc4c98421075a 0x18c14087570846))) (q (q (w 0x87c0c6829f00be 0xa2c29e8537048a 0x13e02c837700be 0xa062248a4d0ef5) (w 0x1d5a1acc07f0d55 0x11ac14044c5824e 0xc5449342818766 0x6f40db838100ba)) (q (w 0xece29b8757091a 0xa7a183c30706b9 0x1fec10f828b0766 0xddc02c853d009e) (w 0x13e1bb821f098a 0x87c02782810a3d 0x6343fd8247048a 0x13c0e6877a809f)))))))) (q (q (q (q (q (q (q (w 0x2a0a027c377043e 0x293202cc127023e 0x87c3c9418d839a 0x91e29b8b22848b) (w 0x9fc12282051329 0x72424d4245848e 0x9161348244848f 0x20fc140c5d9001d)) (q (w 0xdde3de85e086bb 0xe3c3a643b3848a 0x7045b287e8891b 0xec0d3848d0fc6) (w 0x6ac15e815d0032 0x1ef429b81950766 0x92c06782490316 0x78a0d3c269048a))) (q (q (w 0x29a2122c537160e 0xece29b834b09a2 0x1b6a246c2710c4d 0x20d41f942f985f2) (w 0x14ec12b892d0722 0xfce06d83a484af 0x69c2bc449b87a6 0x13e027824c834f)) (q (w 0x87c52c84450e69 0x1cec39788af018a 0xe82262c5390a76 0x20bc5ba82d506be) (w 0x207c2db84e70fde 0x3144b882911726 0x16143418171043e 0xf44262866504c6)))) (q (q (q (w 0x14ec39d872f0e56 0x13460d387030a72 0x48c46984971275 0xbc23584470e5a) (w 0x66c0dd88d1019e 0x2c840d3870302e2 0x161434184d115fa 0xf44262866504c6)) (q (w 0x69c381872f0e56 0x131629c853b0e76 0x93c459836d0e59 0x1346262821f01ee) (w 0x1054396836d1565 0x1a0c4b882911346 0x1c0c1f082630b0a 0x9bc57d4579834e))) (q (q (w 0x131426885790cca 0x14ec10f872f0e76 0x6b412744c58a72 0x93e10f8613141a) (w 0x1346018802f11a1 0x111a2bcc0290b71 0x16e610f8b6b0fde 0x9c439984d30e75)) (q (w 0x16e43ed80190fde 0x199439586a102ca 0x87c46880ef01ee 0x1cdc2bc8b2109a2) (w 0x13140cd81a70e06 0xaac485801889a7 0x5543c585b716fa 0x204c34186a102c2))))) (q (q (q (q (w 0x87c279828f0226 0x16e606781a70e06 0x3c3ea81db0d41 0x6ac0fe8797156a) (w 0x7041198019035e 0x1cdc26982910b72 0x92c0c581a70e06 0xd74262821f035a)) (q (w 0x134c10f81ad0496 0x5941eb881e83b7 0x3d435084e70e56 0x69c381800f049e) (w 0x1cec10f835d0522 0x2854562872c849f 0x9bc1388665049e 0x9441ae82910b72))) (q (q (w 0x1cdc0ed88d111be 0x14e426984c5043e 0x93e1418b3c83b7 0x721aec3d10f69) (w 0x13c12444c580fe 0x134e16d8a70809f 0x16e60cd8271009d 0x92a2f0c887021d)) (q (w 0xdb407d46278466 0x1e4e3bd87530e7b 0x1ed63a287df0745 0x67446f826f0f25) (w 0x34004877b1236 0xe3e1c7840e8f7b 0x1e4c13880451009 0x21a40a289130282)))) (q (q (q (w 0x137c3a9838f053e 0x1dec48d87bd088e 0x182c034800d0012 0x10443a940458506) (w 0x23bc223848d10d2 0x1a43bd804516ea 0x643e382830c16 0x1e2c1518156808b)) (q (w 0x5860b082a90b6e 0x9440b082690e1d 0x1a3c00786ad1642 0xa440918127024a) (w 0x11446981130032 0x1d4a022c7530ef6 0x92c279800f024e 0x299c141877b1642))) (q (q (w 0x1ed20b0c0450506 0x139c4178b7506be 0x1f7c154881f0b6e 0x1c3c3be866f02ca) (w 0x9c413786ad084e 0x8cc12881ad04d2 0x246c46980cf038e 0x1dec148804502c2)) (q (w 0xa042bc8946808b 0x194313819511a2 0x5863bd8045163e 0x16dc09188f70d1d) (w 0x25f40b2878b0ea6 0x19bc12881130e1e 0x3dc07787450f8e 0x1944f882810d5a)))))) (q (q (q (q (q (w 0xa8c0f542698ef6 0xa0c151855c8507 0x69c387825113ea 0x9a4468818b0382) (w 0x1140b08019163e 0x19425286ad0ef6 0xa02022c77b008a 0x1fc3f4406580ca)) (q (w 0x9a61b9873c82c3 0xa0610882750569 0x1ab434781630ebd 0x1d4c14481230507) (w 0xe3c14e8282871f 0x34309438f93fa 0x123621688a6884f 0x263a140c1790501))) (q (q (w 0x85447e44a58016 0x15761668a5e89e7 0x26ba0b2c1650981 0xb3c3d644c184ee) (w 0x189e29d83248c27 0x15ea39ec0c3122d 0xb3c021457b889e 0x13e60b984f88087)) (q (w 0x28fa035c17300d5 0x5a422b479382fa 0x1eb60e481f088af 0x1e42062c4f70189) (w 0x344554791824e 0x10e1ad80428f6b 0x18221adc53b09f1 0x14fc54440f581ea)))) (q (q (q (w 0x1ae090806a89f3 0x288c1e382e7088d 0x5c067842d06da 0x1143bd896f02aa) (w 0xfac26a4121871e 0x1ef63dd875e8c13 0x238400c47c78792 0x7dc496877903fa)) (q (w 0x1fbe16d87348fbf 0x1dc4272835f074e 0x39c3e387df088e 0x96c3be8609002e) (w 0x17ec15582a904a2 0x15cc3c588290b6e 0xa6c3c7866f0242 0x1dec387868f0df2))) (q (q (w 0x48c089838f008a 0x1d4c0938125001e 0x1f7e3f787708f8f 0xe9c1e48521090e) (w 0x4842b98829147a 0x1fee29e80e70226 0x1de41e48ae10ebd 0x111c28b89110e6a)) (q (w 0xe3c3fd835f09ca 0x3c090878b0bf6 0x1d4c0898127024a 0x1eea28bc7c70ef6) (w 0x9e43fdc75f04da 0xe743e3838f0a2e 0x3c090878b0bf6 0x1a3c0898127024a))))) (q (q (q (q (w 0x141228bc7530246 0x1d7a203c3a3080e 0x1ef4402c77d07a2 0x1e2c2fd868f0a2e) (w 0x48c089838f0242 0x1d4c0938125001e 0x104416889048a2f 0x203e147886909ea)) (q (w 0x10ca41ac30f0f09 0x3a41bc5670096 0x251241fc60b11c2 0xe3c15187fd051a) (w 0x11437c80e70a2e 0x2aa42568050851b 0x140c1ea8478895b 0x1e4c29384070c46))) (q (q (w 0x96c1548b5b0caa 0x39c22a84ad0efa 0x1de438787690df2 0x15cc414880b0f42) (w 0x1b5a1eac78b0b6e 0x1dc4272835f0fde 0x1dec0ac83d5088e 0x11437c80e7071e)) (q (w 0xa340fe81f903ee 0x1ef2146c2a30e1e 0x20121eac78b0bf6 0x101e1ea83c91222) (w 0x5643f4818f0ee2 0x1a3c0e082a301ce 0xe3c1468201051e 0xa3602286f90a2e)))) (q (q (q (w 0x116223cc78b12dd 0xb5c552825303fe 0x12543af82a90ef2 0x1e2c29b85b70bf6) (w 0x5643fe87350636 0x7cc41f807106e6 0xe3c3bd8199040e 0x1da436380e70ea6)) (q (w 0x71c14482910e46 0x11437c8517051e 0x7fe387828d0032 0x13941b98831001d) (w 0xa3c0e387530ef6 0x1be428b81ff088e 0x7fe1468019008a 0x296454381790ff5))) (q (q (w 0x17ec102838f0ef6 0x1cd416d83a7105e 0x111c3b884e506be 0x1a3c073839d0ef6) (w 0x11437c85170402 0x12b60ff828d0032 0x7cc038840702b1 0x1a3c10284ad0332)) (q (w 0xa3400c81ff0402 0x1be41c7851701ce 0x6dc0f941ff808a 0x3c0d289910fe2) (w 0x14f44078127024a 0xdb4270842d0a72 0x1dec3a98a23088e 0xa3c034860a851b))))))) (q (q (q (q (q (q (w 0xa343a9877b10c6 0x4841e483d480d3 0x494347800f09aa 0x1a408981270246) (w 0x5c3a986f9071e 0x1a63bd804503fe 0x1df431d83ab0ebd 0x23fc1e487a91382)) (q (w 0x23ac2068415072a 0x1be41c780690f8e 0x139c5118447085a 0x5c3a9836d09c2) (w 0x1ab43bd804503fe 0x29c2cf822c80d3 0x4861e883aa814f 0x1a6a0ffc98302b1))) (q (q (w 0x200442e422d8c62 0xa3634e86a70552 0x2d6a1c7c0e71649 0x87c02241e183c2) (w 0xb6c42c8596808b 0x101e16d821c87ab 0x12b627688550cd5 0x155a28bc42d0ea5)) (q (w 0x2a02305ca81113a 0x12bc2fa4631831a 0x12a452088b68c77 0x16740b582028f7b) (w 0x57414881c50b16 0x11c44d80950516 0x266408b85a100ba 0x7ac0f481c103a2)))) (q (q (q (w 0xd1c2f285c10ab6 0x2241a58b3f00fe 0x62c0d781ab05aa 0x120c49c8a650f4e) (w 0x12c44fc80010032 0xe421686030a6e 0x280c0c683188073 0xe6168842d0072)) (q (w 0x45e168842d0c75 0x57a0b5c21f0c95 0x1bc20a6c15d029a 0x1bc20afc07f11ea) (w 0x57c101c66901aa 0x5342c5c6a50633 0x5364e48219050a 0x16764fd889b0515))) (q (q (w 0xadc0ae82510b15 0x16740a682130576 0x6400082190a6e 0x3e41e1414d8c16) (w 0x9fc4fd800905da 0x2cfc3058001029a 0xe439e811702d6 0x27541678245085a)) (q (w 0x13741cc86030c96 0xa74466403986ce 0x57446a84ed022f 0x10b401c8752829b) (w 0x24541da897e8073 0x13b20b5c4c30072 0x12620a5c15d0296 0x21d425c806f067a))))) (q (q (q (q (w 0x6dc0de817b1402 0xbb61018b5480df 0x7aa1ccc74d0e5a 0xe6442044b990ee) (w 0xed4007803300e2 0x9fc27283b706e2 0x12b403782b7031a 0x640008a83054a)) (q (w 0x704287883d0e82 0x14440db81bd149a 0x1be21685370322 0xe660ae8a8711a9) (w 0x5741cc8a870529 0x1b458a85f4852b 0x7fa1ccc0710132 0x156c25c44c38406))) (q (q (w 0x1264250892f0c6e 0x1a9459f84c3061e 0xa543a683991082 0x7040de81b700de) (w 0x400c8a4d0e82 0x1444237816b085a 0x18c2037c5370322 0x1be0378191885a)) (q (w 0xcf619e83310931 0x1d54352847b0e0d 0x9dc14a842d167e 0x29340e082510366) (w 0xadc0bd8036852b 0xcc2ad88a0806f 0x7dc0d581b50c0e 0x2a0c01b814b0872)))) (q (q (q (w 0x254c14280cb02a2 0xebc272822304fe 0x14841e483a90762 0x70419e874d052a) (w 0x14dc52687410c76 0x401c8245085a 0xde03781910032 0x2a0c3aa82ed167d)) (q (w 0x53419e86a502a2 0xa14065874d0c76 0x27ec13f80010032 0x24541b8818d0c62) (w 0x10b429b803714b2 0x13d201bc039048a 0x634487800f0b72 0xde01c8037130a))) (q (q (w 0xb4c4e082e30085 0xdc29b87bd0072 0x88c272406f885a 0x10a0a6c3710297) (w 0xb4c48a82e30752 0xe40a6800f00de 0xdc21685370f7a 0xea41da804280df)) (q (w 0x24544e089da82a3 0xe4169848b02a2 0xdc21685370f7a 0xe40a882d2831b) (w 0xdc21685370f7a 0xf0c0d985b082a3 0x54448a89c10a42 0xb4c245818d01f2)))))) (q (q (q (q (q (w 0x40378009001a 0x14dc3de816b0072 0x10b4305842d006e 0x89c31e40378a2e) (w 0x1be0c286ae8073 0x1aca0a8c4250e29 0x96c3c0416b845a 0x24aa0c2c6fb0e22)) (q (w 0x1d520c6c2030a86 0x12b4152419183fa 0x8b61a98682836b 0x1ad2122c29f15e9) (w 0x3c12281c91026 0x91610381cb1062 0x237a13fc3e30f85 0xa560ca880d0366))) (q (q (w 0x44c14782190631 0x642168b3f031a 0x1a9400089c90f66 0x35413e42ed885a) (w 0x1bcc33587e50633 0x124c176833d8e5e 0x10b429b84cd0d4a 0x272422287b30032)) (q (w 0x28845a743998002 0x7e42b980af089a 0x251444c815f0fd2 0x1cb4101818d00fe) (w 0x1c1c19e82ed0382 0x1ecc00c842d0d4a 0xe6423780011392 0x6361228037088a)))) (q (q (q (w 0x6c4176c1bb11bd 0x204c0cd89e08733 0x133414f849311a6 0xea601b85370732) (w 0x14dc2668493163d 0xdc0c683a90732 0x8542c6418d842a 0x63429b827f0912)) (q (w 0x8541d48b1e831b 0x22da13fc0370926 0x223c14343998a6e 0x57c3c582190b6e) (w 0x1ecc2168b3f02b2 0x1ba42a5871482bf 0x22640af87510ae6 0x1a944e4872d00fe))) (q (q (w 0x1a94101842d0f66 0x1114216846f0912 0x124c12280010032 0xd2c1cc827f006e) (w 0x6341a589e9031a 0x644383415f8a6e 0x1bc40b28668831b 0x10b43528707031a)) (q (w 0x1a9403f8b3e831b 0x400c842d031a 0x2ab20c6c15f048a 0x64629b88c5153e) (w 0x1fdc12483b11079 0x14dc138819109ae 0x19c24e4191806e 0xb442578929039a))))) (q (q (q (q (w 0xedc2fe84e109ea 0x1f2c0af818d0322 0x57e0c6821f031a 0x57c223819d11a1) (w 0xbb4235418d806e 0x111c0ce818d0776 0x1a20c6c03702be 0x111c0cc82071736)) (q (w 0x19ba0c8c03702be 0x1ab437881fd02ca 0x57c3bc842d0e0e 0x6340c880010032) (w 0x1cb403f86ac82cb 0x1fc39b418d885a 0x6340b242458d5e 0x5960af81910032))) (q (q (w 0x59429b82150929 0x57e0af8037088e 0x84c29b8495088d 0x57a0b2c15f006e) (w 0x1c42ab418d853a 0x9fe0ac80190323 0x181c3eb82031132 0x2cfc54185430872)) (q (w 0x594152818d036a 0x10b40af81a70982 0x10f20c6c42d0e9a 0x1cb42a1820308ca) (w 0xd2c0f78019067a 0x6ec47d8a2b0926 0xadc0ae8251035a 0x10b429b818d0576)))) (q (q (q (w 0x13040b284450426 0xa940af81a7006e 0x57a0b2c15f0596 0x211c00c418d8596) (w 0xadc14e8a831486 0x9dc41e8521036e 0x1eb40388590836b 0x181c00c87d7040a)) (q (w 0x6d41e4843d0c6a 0x59c0d382030de2 0x9742be41b58cd2 0x59c0da8759056f) (w 0x1d443aa8a490cd2 0x14dc0d3872d0de2 0x57c0c68165085a 0xa9401b8517088a))) (q (q (w 0xe8201bc42d0e9a 0x28ec209415f85b6 0x18544354165881e 0x20941d3418d868e) (w 0x17ec21d41b58486 0xbb62918736854b 0xcf637b80e70d55 0xd1e38883530e05)) (q (w 0x57a192c2090649 0x10321ccc519131a 0x258c18b83c10c3e 0xea601b848d06da) (w 0x25221d7cb4b16b5 0xec61a183230582 0xe8451e8a770679 0xed61d087b90746))))))))) (q (q (q (q (q (q (q (q (w 0xede570883b02bd 0x10e421e835108b1 0x196c13186b28777 0x76617b81d88787) (w 0x1ac45478b3d0d69 0x77c35286ad0fd6 0x13b435342f7840e 0x1196456827e884b)) (q (w 0x11ee038807f0995 0x19fa044c2130111 0x974131867d034e 0x122e25182ac8427) (w 0x29ba24ac86303c5 0x196224ec00b006e 0x14b405a42138426 0x11144a744a3971e))) (q (q (w 0xd9c1f283c08973 0x27545ae44c3806e 0x13361b380370c96 0x2eb2287c9b10f79) (w 0x7dc4bb451180e2 0x10b41b689908a2f 0xf2409e88d88a47 0x105442e84390e2a)) (q (w 0x1ba209ec4130816 0xd7c2a1c6d711a2 0xc3c3308001027a 0x21400c8b590b6a) (w 0x15d43c588030bf6 0x1a74013807102ae 0x2494381870d0e0a 0xac53087070a46)))) (q (q (q (w 0xe7c21c413d8052 0x21443eb85fb02b2 0xc3c20a83490bca 0xe7e1af8413081a) (w 0xf4c3308a9d0001 0x198404280008a97 0x150c1cf854b10c2 0x9c038813d0226)) (q (w 0x249438187050d3a 0xac53087070a46 0xe209ec7090052 0x56c5ad81b500a6) (w 0x104c073818f06be 0xc3c2bc81230dd2 0x1f5c2d788030692 0x1c0403885f70be6))) (q (q (w 0x4629187050022 0x43c2cb8251075d 0x63c1d283c9086a 0x4446886e901ce) (w 0x1c0c49280190002 0x1c2402487b3010a 0x148c382813d02ba 0x2984386869d0e0e)) (q (w 0x9c014801f0056 0x474007401180e2 0x1fcc4c4411d80be 0x44043c087027b) (w 0x474209806302b7 0x145c0f443af8022 0x642cb818f0696 0x20c020855b1006))))) (q (q (q (q (w 0xe9c3d985f70be6 0x15c03880e70dae 0x15c49486e880af 0xe7434e8703124a) (w 0x3c031838108aa 0x4741d7835f06e6 0x12436b40578022 0xd7c49288d30dd2)) (q (w 0x1c403080630826 0x15c22a839d0d3a 0x17c452405782b6 0x3a02bc01100ae) (w 0x186008805f10ca 0x56e00080830279 0x1e2c2fd88dd0cc2 0x246a1c0c7090022))) (q (q (w 0x10cc0ac86e9019e 0xebc20f8380875f 0x1c433f804900c2 0xe7402b87090d3a) (w 0xd2c179834680c3 0x200c20b85970102 0x1c41d785750702 0x1c2429b87010e16)) (q (w 0xe7422a89250e06 0x18408e80570d3a 0x56c3d940818022 0x15c030811d0102) (w 0x227450340578022 0x4402b870d088a 0x2ec25c8b5080af 0x111444e8a23001e)))) (q (q (q (w 0x18602b87050022 0x17c00780b91435 0x1c141b6842d0022 0x21a030c06100ae) (w 0x1c14030886300c6 0x1d5a008c01100ae 0xb4a02bc42d006e 0x1fca030c9f3156e)) (q (w 0x1eb4034877b151a 0xf441d0408194fe 0x1160228756810f 0x246a08ec1d70d5d) (w 0x87c47784a7017a 0x56e2f38632817b 0x75e1998339099d 0xbce5cc853d15d5))) (q (q (w 0x255c02c822d0c2d 0x14f4179811312f2 0x33c29d86910d12 0x13c5cc824b005a) (w 0x3c14f85d880b3 0x2e64125802d00b2 0x12202cc53d009e 0x2a9434142f38a7a)) (q (w 0x29d42d286928673 0xe063448537082a 0x2df400c89890d1d 0x14ec34882890522) (w 0x1a4a1cec53d0cfe 0x181c2e0839d0fe6 0x2c34483810876 0x1a421c0c53d0092)))))) (q (q (q (q (q (w 0x1a2429d839d845a 0x49434343818702 0xdb434943818702 0x69454e43af8d0e) (w 0x2d5416b84a2882f 0x1a2c33b807f01ce 0x19f434486810cf2 0x19fc29d869100b2)) (q (w 0x105c34744358a7a 0x1a0c02484350032 0x1a141c0800f0a7a 0x25b421d4417875e) (w 0x20bc40185fb0686 0xf2c07383a70be6 0x1241db8677079e 0xb6c1af86810d16))) (q (q (w 0x14f429d869106a6 0x1a1434480590cfa 0x105c3468683075e 0x1a342cb8682875f) (w 0xa44c8846b0d0a 0x15a21dbc53700e2 0x36c15682410316 0xf8c32c868504b2)) (q (w 0x19f429d869107da 0x14f433f804900b2 0x6455f842a87c7 0x621ccca990732) (w 0x140406786590cae 0xe6400b83c707d6 0x23c421f82190d1a 0x1a4c34784dd09c2)))) (q (q (q (w 0xedc1f186830d0e 0x16bc428882f0f12 0x10f430385fb0b82 0x14dc1e485130a16) (w 0x16433e853b0d22 0x19fc1c0800f0092 0xe661d7853d0d12 0x10ac55f89310ced)) (q (w 0x165c28c830f0816 0x14ec34886890a6e 0x23c21dbc68f0d0e 0xedc34687a70a12) (w 0x19da1dbc6930d1e 0x2b6c1f1c11312de 0x22f4294894c882f 0x6c4346856905b6))) (q (q (w 0x147c478843f08de 0x19fc02484ef0baa 0x1a3c349853d0d12 0x258c342853b0d22) (w 0x14dc1d78381001e 0x17ec20b843a886b 0x105e2f288510fae 0x16433e8435076e)) (q (w 0x1a1429e86890092 0xe04007839912c6 0x105a1dbc537075e 0x1a0a20bc6890a6e) (w 0x2ea434943b7876e 0x1a0c2cb868d1466 0x1a1420b83b700e2 0x19f429b839912c6))))) (q (q (q (q (w 0xe04007804900b2 0x3321ccc3af0a7a 0x94017810d086a 0x15a424582590cb2) (w 0x1241cc802b0062 0xe0429d8691001e 0x19fc02c867d0d12 0x2994349402f8a7a)) (q (w 0x144c17f83eb05d2 0x122c12c8659005e 0xac01885690d1e 0x1a4400780490732) (w 0x19f434483810a76 0x1a0c29e867f00b2 0x14ec3488689045a 0x7344cc8474805f))) (q (q (w 0x2b6a02cc6930d0e 0x43629b8a7506da 0x1a1a02cc0590d1d 0xbc174c68f062e) (w 0x62017c02f00b2 0xab419381f714fe 0x94429e867f0a76 0x1ffc19c42ff805e)) (q (w 0x1a2417982ff0b7e 0x2a3217fc53b0d22 0xba19cc02f0366 0x29743ab438184e2) (w 0xce4007829f12c2 0xbc286853d0a6e 0x2d1434142ff85fe 0x19fc01782510d12)))) (q (q (q (w 0x1a4417f80190a7a 0xbfe29e80490a76 0x12342db84790d09 0x19f429686930552) (w 0x14f433f86770702 0x103c089802f04a2 0x105429b868914ea 0x251a17fc2f305fe)) (q (w 0x1c403f8019035a 0xc3c01786830c9a 0x1a2411682ff0cee 0x10ea17fc53b0d22) (w 0x2dec112839d021a 0x20743ff8655007a 0x1a2429d85b70b7e 0x2bac10c851504a2))) (q (q (w 0xbc17982ff0226 0xe0433e86770a7a 0xa4457a868e821b 0xc9c15481f70032) (w 0x14ec179810d055a 0xbc128853d0cfe 0x1661748058805f 0xf2086c3c10079)) (q (w 0xbc52c42e992c6 0x11620a5c14b0186 0xe843fa82f10f26 0x2b6c144835f0432) (w 0xf4429b86810d16 0xf8c01786950d12 0x17043eb85af105e 0x1ec4324863f0522))))))) (q (q (q (q (q (q (w 0x4640908505103e 0x19fc0248afd0cfa 0x1a5434483d10a7e 0xb542c042f1805e) (w 0xe84236818b08b6 0x207441787a10fea 0x14fc33f85b70b76 0xbc34a868907a2)) (q (w 0x116c17a857a85e7 0x1e843fa83a108da 0x17ec2ff85af105e 0xa6429884390c0e) (w 0x19f408c82f30552 0x137410c835f15fa 0xbc427384eb09be 0xbc34a867907a2))) (q (q (w 0x19fc34480490962 0x14cc4b142998a7e 0xbce1b6868685e3 0x52c00782f585e2) (w 0xf429b802f00b2 0xb451b42998532 0xce60fb884685ff 0xa142de88db1375)) (q (w 0xb9452c8a4d0d0e 0x1640a5800f0a6e 0x1a3c4bf8299005e 0x63c3ed867a8703) (w 0x17cc3e284610d1e 0xbd617a803c8733 0x84c32c84ed0f5d 0xbc34a839d01e2)))) (q (q (q (w 0xe641d2439d8d22 0x11c41e8868305b6 0xf21ccc02f0d2a 0xcc0678399073a) (w 0x1e941ae40338d22 0x11c44af85250a52 0x1a541e886910d1a 0xe66116835d805e)) (q (w 0x8b417a835d0d11 0x3c01785370702 0xa6434880590296 0xbcc1e3414b8d12) (w 0xc2a14cc5370042 0xef407684270722 0xa640078371093a 0xa6602c802f0a6e))) (q (q (w 0xa6614c8025136d 0x1a217acba90295 0xbd414c430b8446 0x6f4235835c8533) (w 0x8c01284b1045a 0x93408c422d8d0a 0x2342126c02f04a2 0x217217ac0230042)) (q (w 0x1e243ff863f08a6 0x19ec3418a990c32 0x7c17a867d1662 0xbc34a868507a2) (w 0x14fc33f824d0092 0xa64344822d0d22 0x8c010814b087e 0x7c5d4868c803f))))) (q (q (q (q (w 0x1114185401f8296 0x16400f800f0296 0xab40f084328043 0x8e2e087d70b5e) (w 0x14140f0c3d10d11 0x8b601786850d2a 0x8c33e81b90491 0x139c024822d0c92)) (q (w 0xa6434280bb084e 0x19dc02c801f001e 0x8c32442498cfe 0x19fc3428049045a) (w 0x124011422d8cee 0x28f2126c6770cfe 0xd7c12685f703c2 0x19dc017869509c2))) (q (q (w 0xa6411684e70d0a 0x12456d885c83c3 0x19542d687ff0d12 0x78410c80bf0186) (w 0x19dc1248ae90cfa 0x1a1401786950a6e 0x16400f800f0532 0x1a441cc868883c3)) (q (w 0x1a1401081e10a7e 0xe62010c1af0532 0xa64342814b088a 0x19fc344853f0d22) (w 0x1a5410987d50232 0x94402c801f001e 0x3c1858021005e 0x257a00fc059003e)))) (q (q (q (w 0x105426a80218792 0x14dc316848d001e 0x1a1c02c802f0d2a 0x84c16a87be83c3) (w 0xf243d48033031e 0x135429188b30cf6 0x7c34a85370a02 0xbc2a081a70cfa)) (q (w 0xdb40a584450d1a 0xcc1a0800e8067 0x1a1c0f084970626 0x1a54346847100b2) (w 0x11141ae803d005e 0x12c434183530296 0xf2019c6890d1e 0xf241e88a6b0c72))) (q (q (w 0x78601786950a6e 0x1f6c34686dd0cf5 0x19dc0ed868f088a 0x3bc34286591126) (w 0x246c2fe802d004e 0x1a240a5802f0a6e 0x1114034421380b2 0x84c00780c50442)) (q (w 0x52c01786950a6e 0x122109c0590d12 0x88601986910a7e 0xeac20a85a51505) (w 0x78406084e109ce 0x46434486950a6e 0x14fc33f802f0426 0x207a060c0330d22)))))) (q (q (q (q (q (w 0x1a2434a83ab0a5a 0x19fc01782130232 0x139c01986910a7e 0xf44174422d89c2) (w 0x8b4124c5370792 0x93601786890d2a 0x1a1401185f71479 0x19f4343836d0cee)) (q (w 0x19fc01782130232 0xd7c01986910a7e 0xf44179803c8533 0x3c126829905d3) (w 0x16434486950182 0x1a52060c221005e 0xba6017868905d2 0x207c2df87ff130d))) (q (q (w 0x1a5414482910552 0xbc10981190d12 0xcc348853f0cfe 0xba6060822105d2) (w 0x139c00781e10755 0xba4270824d15b6 0x16434a85370182 0xbc10981190d12)) (q (w 0xcc348853f0cfe 0xf4408640c18442 0x19da086c5370792 0x2b6c21c86070046) (w 0x84c08c867d0a6e 0x434110853f0cfe 0x1a240a580c109b6 0xbc34a80330d22)))) (q (q (q (w 0x44c25a8676849b 0x84c08c867d049a 0x864110853f0cfe 0xbc01986910182) (w 0x5ec10a809c849b 0xc4c48e87a90696 0x26441738683088e 0x102c05f830f001e)) (q (w 0x7c20a8a8315b6 0x434110853f00b2 0x1a5401986910d12 0xf1c16a83c1005e) (w 0x30426d824d007a 0x4340a385370296 0x1a5411080c109b6 0x84c08c86890296))) (q (q (w 0x1a4429f867f005e 0x124551401f8066 0x1a2434a8219047e 0xbc10981190cfa) (w 0xcc348853f0cfe 0x2a6a019c01f019e 0x3062fb882f0b82 0xce01982990459)) (q (w 0xf4086c0f1001d 0xcc1e88a6b03c2 0x1a54344801f0442 0x7e3498059005e) (w 0xbe3f3880115c1 0x1d72019c9d30c9d 0x8143d640598966 0x14fc0dd82bc8233))))) (q (q (q (q (w 0x19ac2a287648297 0x15c50c41e18de6 0x1f3c52b84488427 0x3460c780d08443) (w 0x1ce2116c1791449 0x2b6c3b1877f1486 0xaf431785370a7e 0x19cc0d386fd0422)) (q (w 0x1fc2c88762849b 0x16b42ac82998e72 0x3541268251047e 0x9360d386fd0ce6) (w 0x90a15ec6990da9 0xa642b9880b01a2 0x57415e825d0f06 0x8b433980d5049a))) (q (q (w 0x2fc05d80c3016e 0x8640d386fd0dca 0xf443dd40b78d62 0x34634c81568177) (w 0x2de0d380b70449 0x24f43b189ff0efd 0x8963c585fb0a7e 0xa22126c2130e91)) (q (w 0xa6605b829d0eb6 0x89415ec2750c89 0x342112c2990d26 0x34611286e5127a) (w 0xf94475836f0199 0x33c08781090f52 0x24f411c81590e92 0x1e2c2fd899e844b)))) (q (q (q (w 0x21d453c8071044a 0xac420f8757007e 0x1dfc34982b3055e 0x804144828f0ec6) (w 0xaf429b853f127a 0x2dc0d380d10226 0x39c3a440d18d62 0x1d8c5658634844b)) (q (w 0x14e402b87390e92 0x69c37e80d50a7a 0xd5405342398ce6 0x10f4080838506ae) (w 0x9741f088850872 0x1e0c12e86d50ec6 0x1e842b085fb0472 0x3540ac85730f16))) (q (q (w 0x69c37e876d0e4e 0x1dfc06886b10ce6 0x59c3b140a78dca 0x29c11cc6b10ce6) (w 0x29e372893301a2 0x93214cc29d07e1 0x22b4358424d9596 0x84c30387490fae)) (q (w 0x1d8c126841f0872 0x34411c80a70ce6 0x48c10040a78dca 0x1a4c053873881a3) (w 0x29e3ab80b701a2 0x2a541d585271345 0x19cc0b8826307c2 0x1ac205bc0a70e26)))))))) (q (q (q (q (q (q (w 0x2c1c39c874913b2 0x29c38986e50a76 0x1ce429584288403 0x8043bf821396fa) (w 0x10e430385c10fae 0x29c38981710dca 0x5c410986e48403 0x1dfa109c0a70e26)) (q (w 0x84e2e082130b9a 0x181c2e6899f0efd 0x2b2c3a4842d0426 0x1c4c33981710402) (w 0x80605b8783014e 0x5c4296852907dd 0x1ce437280a70e26 0x62c36c80508427))) (q (q (w 0x11fc21e846b0696 0x21843ba85fb05aa 0x276403f86dd0f16 0x1d2435883d301ae) (w 0x84c3bf853b160e 0x1c4c0b886e50e72 0x1e0c1008673014e 0x1463b18757016e)) (q (w 0x1c9c365841f08ad 0x29c38987630eda 0x291205bc7390dca 0x115c2f2841510de) (w 0x48c39c807f098a 0x1b2c3ab80b70d26 0x24f43b1876d0e4e 0x1c4c0fe80510002)))) (q (q (q (w 0x10a05bc6e5014e 0x23404e82d30056 0x1fa2021c173006a 0xdbc0c7874901ce) (w 0x49406284130dfa 0x24f43b186e50016 0x1dd43ab80510002 0x1dec224849f0382)) (q (w 0x43c0d98042811b 0x5941c581730f52 0x420986ef081e 0x10e2021c051006a) (w 0x17ec29a82a909fa 0x107c14d86510b6e 0x55c34985710f16 0x3c02181130246))) (q (q (w 0x2b0424c84a1011a 0x29c389893d0ec6 0x26c4372873900fe 0x1dfc3ab877b0892) (w 0x21e43a44043816e 0x102432982d505b6 0x144000893d0226 0x26c43ba86e500fe)) (q (w 0x1dfc3ab877b0892 0x1fb2046c30f016e 0x5ce028800f0002 0x5cc171890d0c9d) (w 0x3c02880010f52 0x2d642cd815e82e7 0x1fc16d83d1073e 0xd34302845c82bf))))) (q (q (q (q (w 0xeec21d844307b2 0x25042a98b8f0b06 0x26ac0fc89bd1372 0x21442e084c50bf6) (w 0x1c9c36583490bca 0x1c4c49e87630eda 0x806372807f014e 0x8020b9c36f02e5)) (q (w 0xefc16a83490c2a 0x57c3a487a902e6 0x10c1878317011a 0x144000893d0ec6) (w 0x1dd4372873900fe 0x1d5c3bd84491362 0xe92021c0b70efe 0x2b02046c2db07a2))) (q (q (w 0x3b4007815f862e 0x20a4046874901e2 0x10c06788990ae6 0x1d8c02887750892) (w 0x1ce43bd8757127a 0x15ec28140438dca 0xab4293822903f2 0x1b2c12d88f50552)) (q (w 0x10c22a807f016e 0x25042db85730f42 0x1b9444c878b0bf6 0x1c4c49e87390ec6) (w 0x18740074173814e 0x1bf407780eb01e6 0x14400080cf02e6 0x5cc27986fc81e7)))) (q (q (q (w 0x10c05b877f00a2 0x806279805082e7 0x51e12d8a95028d 0x3c16981cd08ed) (w 0x14bc1b7836505c2 0x51c1e483c1078a 0x144000893d0ec6 0x29c38987570ef6)) (q (w 0x80437e80e70e92 0x5cc05b877f01e6 0x272c0b240438086 0x24242fd811310a2) (w 0xdac3a483d1087a 0x449e876306ca 0x26cc1a5875700a2 0x1dfc021873900fe))) (q (q (w 0xd12053c6e5016e 0x1034187841510a6 0x107c15240f38826 0x48c0ab86930f16) (w 0x1fc05380f30226 0x1b94021834b0e72 0x144000893d0ec6 0x29cc20540438eae)) (q (w 0x19343c5830f0bf6 0x29e079811302ae 0x1e0c29d83fb00a1 0x10e05b877f0086) (w 0x14617d84ff0c41 0x1f6a021c0430d61 0x90205bc02d004e 0xf5c1f9414784ba)))))) (q (q (q (w 0x5ce139824a82cb 0xcd402b82250df9 0x23a402142018086 0x89616480428427) (w 0x8a6021835307bd 0x1ce411482250efd 0x8a65338042844b 0x148423d84c70efd)) (q (w 0xc3c1e486530a32 0x127c1238783126e 0x1dd4224808d05b6 0x20a44018229044a) (w 0x55439c85730aea 0x1dec19a82010dfa 0x84c3b185370086 0x89402b8748844b))) (q (w 0x1c4c5298954844b 0x5740b381690ce6 0x8644c442298086 0x15cc37e880b0486) (w 0x8040ac877b066a 0x7c40f780710316 0x8a411281130086 0x7c610985370ec6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14966702233),(2,188030850195478),(3,14794586003383372562438),(8,8966176086144683466816),(11,14362787926),(12,1425454),(14,71946493676246668789299004826024402958),(15,17248256028),(16,65588690335122859691311184),(17,130869429999517199419834399),(23,279803768576604373966018437152),(25,8486502191785355919569),(27,16309280983),(28,2435226950947779461126),(29,12953559070),(30,17248731222),(33,1982638),(34,15705260215),(36,12886179873),(38,11806974649298175066144),(39,136901547188390),(40,277330306792439746886575341625),(43,1827031),(44,1035911484024758359),(48,1094503917571219660),(50,1094478075826200710),(52,1917106),(53,8892317028064202793099),(55,131956361527329),(62,123314123386405015691821122),(64,11812593806),(67,12618117935304398225478),(68,1153054011261845697),(70,103367622153040725921095702),(71,239478555724302879372056982676053456799775627191435274),(77,8966104026351018393747),(81,1598832846787936290),(82,708186330525489717430808944659),(83,4503237213220062389126429973667854),(86,136905372721336),(89,1004408282301333551),(90,549912921612689062071761653171611609776142),(91,129204361552007),(93,12987052816778588848157),(94,1094498968896454839),(96,103669853562903437662158880),(98,8486502173637977514081),(104,120409476710557),(121,4503237213222165394512579437789198),(122,1035949974515802259),(130,1589834994254544928),(131,17248862304),(134,968358042658816138),(138,255041945181199821217651351566),(139,140750441676957),(140,129205569708174),(142,131948912058401),(144,36574286124867380379582496),(151,1396214294466838550),(154,9445854489605358502102),(156,140754200436944),(158,8966176061952877478022),(163,11437526291493953937430),(164,14362001441),(165,1085495616254378144),(166,133605831139475),(168,136352327729185),(169,1967611635298214628990811881299983),(173,529884280459922632698105167897),(175,129207784661131),(176,23878019120503932116525078),(178,12618117929805699014681),(181,1116998272918429726),(182,106114281873562),(183,12885540897),(185,1121496924475826326),(194,9150666030035837517881),(195,1116998272918601785),(196,1819509228529090594),(198,299615645461855750389538013198),(200,15772016655),(201,1324114369164140550),(211,1581239),(212,1035927981531652239),(218,26297162157928486757777430),(226,163830185680906),(229,129204428857483),(235,1085495068377850032),(236,25942769225122153660669548427196984680334556897306),(237,133605562441806),(240,74960116115554163516694566),(241,133605495619799),(242,11142342363015744405542),(248,133055873679391),(255,279803768244540444497489870862),(257,981884784525697047),(267,132504104665241),(269,168228769128466),(270,23879015370789649801011222),(272,1090003066991157423),(278,106113140965524),(281,8965946382771337650327),(290,131948911910927),(292,9482572284033613176921),(295,986392234055557275),(299,75264524642103368145567896),(306,1121523315976691926),(308,8966104024149914738822),(309,1080981568514555993),(310,128657222991961),(318,195611453197918226425913270294),(319,10552595981365210767382),(320,12953551001),(321,15704752161),(326,475405548486222123813044486174),(330,133606434857135),(331,8670969634721743085725),(332,16174817437),(337,128646014820367),(347,299615645461932311582196629529),(348,136902150955161),(357,14966857881),(363,3579060206902842753046),(364,16624574905800796888285198),(366,12027736546106405347334),(367,7674566196924746129544),(373,1040455773099253926),(374,1080990361923018823),(375,1121528813937164464),(376,74962366951662407680409735),(379,1433630),(380,36271648864106049949761570),(382,1044962122311319761),(383,127008760848519),(384,1094502817254269082),(387,131957033410763),(390,864776896872423488),(392,181424519471114),(396,195611453197918226425913270297),(397,8634076146023963771018),(402,1153058409979445423),(403,96722920708922994317451296),(404,15200626076826045120544),(407,129207784546474),(412,129204361674801),(414,1035927976699158551),(419,1080969470195408960),(423,96722920871102612439957536),(428,1035883994690215951),(429,1121528812863201433),(432,12618009843415447429145),(433,185823102918674),(443,103366442541234),(447,34155733468823776454246414),(449,100059920646177),(454,8117436690524915581076),(455,103366957998188231465033759),(457,995408228329308296),(459,14508844000472858901004302),(461,73752592536779443454320793),(468,8966176086696251818199),(469,36574286124867380446691360),(472,826974172819597133426425659462),(473,8707867602271345451038),(474,12618608874393092939858),(477,1010265461218782103974638534688),(481,1116976274834137118),(490,31435871731116696058249230),(493,123314123386405014953541657),(494,100615582834826),(500,133055068422323),(506,136354006220952),(507,100059182276633),(510,100059182391311),(513,26296202859679909463449614),(514,1292624905967648790),(515,255041945144283810672975011862),(524,123314123386407213708361757),(526,4746653345616207920511946324377632),(530,85772107784222),(531,134156727279763),(532,279807093454708262015361998880),(537,10551929453568162258958),(539,108202698242195238399959087),(544,923349534779752584),(545,2900067),(549,83569393803297),(550,64324853137426),(562,708172730073229147496603918358),(563,12618117929806504124441),(566,113643491624268673533354039),(570,1157554312287314059),(571,1085496717511073962),(574,13208332681419566997542),(578,3579060207452397232153),(582,1094495670428688586),(586,1094496219915960474),(589,12618009843414642122777),(590,1094501167717859475),(594,1035948325248360595),(598,85772107784223),(602,26296202859679909463449626),(603,10552181672741024563231),(604,1094503917570711699),(608,136905372721345),(609,1094492921246458006),(610,71946493708433412669367604883407241247),(612,1157554312018534570),(613,96768432914478),(614,8966135551550423122054),(616,133604018937991),(617,36890539555393089097514834859869331470),(618,1094495120471548039),(628,1116992773347090489),(630,85772108308513),(636,1085496715765997728),(637,129205234016395),(640,77682450086326070702104711),(647,1153054011530428621),(648,129204360634383),(657,1094495120403849351),(675,14499438098204019736582),(676,14647012050793696149510),(678,3689583029963033165842),(679,14942159955973048975366),(680,15089733908562725388294),(681,1842027226665943074),(682,16711925953),(683,15772016782),(684,3514655),(685,3547439),(686,999917328266371207),(687,121510599155912),(688,3449113),(689,3514649),(690,3547417),(691,19948530528354027813552134),(693,3416349),(694,255042247670909137507758366745),(695,1116978477548707933),(699,1116998272918749241),(700,133602944868487),(701,33853797224871843798024226),(703,85768417288270),(706,436897546729095197),(707,3186983),(708,1094503916765634699),(711,3350827),(712,10551974489564368805902),(713,1080949679992873053),(715,12322888959833724805134),(716,2398324455051618361358),(719,14942313105852063088706),(722,1094496770007457939),(723,2892087),(724,1400655222267117600),(727,3547447),(729,3350841),(732,16711606407),(734,601711403312841325522302951578),(736,3547457),(737,1292586425275121693),(738,13208413754460270772294),(739,15237447501882203758617),(740,117659959230487),(741,2908499),(742,16712081630),(743,15052993570294320398402),(745,16711688349),(746,1121529913046376658),(749,106114684526745),(750,1121528814205984976),(752,455610297245877810543606251656),(753,98416425255046),(757,9482720957803475165331),(758,378348000310943754),(759,999919527894007947),(760,8523395679382683443335),(764,8855473083357954695207),(766,118209782145162),(768,8670969634171382808710),(772,9187573043827760636039),(776,2941281),(777,1035949974918717653),(779,29319845686869884500394006),(786,8966203116541158547657),(787,136905372598448),(788,34156139261156903793066016),(790,1094496769940209811),(791,106115221553309),(794,279803768576604364068803043350),(797,1080993118353572044),(798,2435204432949642608646),(800,136354006221005),(801,133605831188693),(802,140750441873561),(803,8670969634721743126733),(807,8486502191785355919560),(809,23879015370781403396653070),(810,11437373169657520209951),(814,1117020815256895700),(858,133602072543379),(863,11437274089914821189654),(865,1094473127487160458),(872,34154552728566677006180377),(875,26297162157928485549760526),(877,36271648864101102147436578),(878,255044967790932804961032200217),(879,9445854495652940931288),(880,436897546729029661),(881,8966117539901095518355),(883,36574286156395326617550880),(962,12322934001327489499206),(963,14832836817),(964,3383655),(965,3383583),(966,2629919),(967,2398346975798534291481),(968,8929224051203584942219),(970,1117019159009239136),(971,19647258394225192691089440),(972,126454038577185),(973,2941215),(974,19647110820264355939139598),(975,130872787406022754229805081),(976,3449209),(977,129204093075590),(979,1094503917638443206),(980,119311441690777),(981,3383599),(982,129204428857486),(985,12886147105),(986,8966104026350548803723),(987,1589788262728417302),(988,126449676247070),(989,1585320401054203933),(992,120409476645021),(994,3481959),(996,1292580927314640918),(997,12282380438),(998,3088695),(999,131957167767727),(1000,119311240405195),(1001,108816533228413648066371622),(1003,3547423),(1004,106393478558004242907856928),(1005,129204361674894),(1006,11142297321521979711530),(1007,128658296201287),(1008,12953460782),(1009,101167352070291),(1010,1035927976296177703),(1011,11806425149669892284448),(1012,14206428078128464511811598),(1017,133602676392070),(1018,11437526296992653131814),(1019,136901480038550),(1020,9445854489604284416153),(1022,19647258394216945615552526),(1023,3514721),(1025,3481935),(1027,3514703),(1028,24181431311148993462222862),(1029,3449143),(1032,129199260655659),(1033,10537361542),(1034,1842027227538497570),(1035,1094495120471548102),(1036,3481903),(1037,34154552733070276633559054),(1038,3383607),(1040,11843201539279130247199),(1041,19647073926779507122053142),(1043,569517102317698549896393785358),(1044,3449175),(1045,2810143),(1046,1292581477405999126),(1047,3383639),(1048,1433735),(1049,2547999),(1050,12323339334091253866566),(1051,389297484450782980684600217586529690861574),(1052,1117010367546597430),(1053,2892119),(1054,1153058408301527207),(1057,96218744242310),(1060,129758144315567),(1061,1153054008711315609),(1062,1094504467595583658),(1063,19647258394225192422604814),(1064,3383631),(1067,1000285777286411089550051131417),(1070,12987052816778924843040),(1071,121508719665298),(1072,26599578080260235488075790),(1073,1094495120404332698),(1074,122609909063827),(1075,12282388510),(1076,16645005533),(1078,3481969),(1080,72846304000435343800713352),(1083,1035947773276839975),(1086,7969930299079227023496),(1087,827011049595584393299989028878),(1090,13872496542762679066649),(1092,1117021363333701687),(1093,19647258394225192691040270),(1096,1116976274834137143),(1098,13872496542762075086873),(1099,13208332681418425950255),(1100,10551893420373096783894),(1103,13872496541113814548536),(1105,67103352950441142543343768),(1108,1364638521352568854),(1110,86441406191725022686732313),(1111,12282175623),(1112,3449191),(1113,999917328870465671),(1114,8191349782456284315798),(1116,7674714826158548041864),(1117,100949475365906288218857486),(1119,13872496542762007986201),(1121,1153058408301527145),(1122,140754200461528),(1123,136903694753952),(1124,12282355854),(1127,1042418959786412277015595376678),(1128,133602945056918),(1129,133602945089690),(1131,8966117539351138853014),(1133,8966135555399117086874),(1134,12986944727638752886809),(1135,133603012305062),(1137,1292581477406097430),(1138,29319402748838783467339798),(1139,1292586425544015904),(1141,999919527894032538),(1142,10551929440923711389721),(1143,133605831098551),(1145,8634076146574324023500),(1146,16926990841650492131688462),(1147,1441187618644819997),(1148,15906717917),(1151,73450766923757856256327884),(1152,29319698144468883111936022),(1155,1292586425275514912),(1156,29319698112917294823981070),(1161,121510733349021),(1162,1117026313418997970),(1165,16308953238),(1166,29319698112943136233275424),(1167,1544765462205054998),(1169,29319661219450040407744537),(1170,1035945574924869696),(1173,29319698112917294823981078),(1175,13577312604388730871887),(1178,26599578080260235488083990),(1179,26599578080272879938953242),(1182,1982497),(1183,1080993118353596618),(1184,12987052816778052313120),(1186,14508844018487257410486286),(1192,3514711),(1196,120406926311558),(1198,1058446529491320979),(1199,36574175471427285001371728),(1203,127008761258119),(1204,1035933474257379361),(1205,3689583026114675359754),(1207,10551929453568162258970),(1209,1153058409308504280),(1210,136904701657271),(1213,8966176093294126874824),(1214,10551929459065653248025),(1215,15503999174),(1216,1094498968963309715),(1220,129204563075226),(1221,132502896590987),(1224,999917328870269063),(1227,11806353092076122865689),(1228,1094503917571096746),(1229,132503433502890),(1230,8634076146574324023435),(1232,132506722107585),(1233,4464548965583463874585),(1234,9150679564477508780242),(1235,1058472370967863435),(1238,127008761258150),(1240,1085496717980950733),(1241,16174973137),(1244,117269494144196338226946082),(1246,122105197422654854925770786),(1247,1153054011328954543),(1248,136903762043084),(1250,13577312604388730609711),(1251,4239479217460481894408915371786376),(1252,1116998272919207993),(1254,8191345281055680200843),(1255,136903761952921),(1256,1121502421899804825),(1258,133605831155925),(1259,128104917229738),(1261,1153058409375531191),(1262,569510453225519528251844984854),(1263,1121515065209725078),(1265,1153054011328692305),(1266,999917878961627271),(1267,132502896590990),(1269,10551785325185745502233),(1270,1067475172176052429),(1271,999917328870719511),(1272,133603280740506),(1274,128655745622047),(1275,14698111110),(1276,132506655146159),(1278,15705047073),(1282,1040432681274704047),(1283,1094498968962941062),(1284,127005405601962),(1285,103365905604778),(1288,8006855301971831169081),(1289,136901480022191),(1291,571996609764109550677930729494),(1292,16175055041),(1294,12953297049),(1295,8855256894083166642233),(1297,1094498968963571890),(1300,11946639421),(1302,571996609764109550677863374870),(1303,14631305249),(1304,11806461178467179749408),(1306,8523395679932774949014),(1308,11806425149669288181789),(1311,123624471422198707850068000),(1313,279803768724178321057532600345),(1314,12322934001327489499150),(1316,131956025860177),(1317,1153027619224289433),(1318,131957167767722),(1319,105557411618831),(1320,240186664156269352916145717279),(1322,792729753094414482),(1324,136355751149746),(1325,1153054011463368880),(1328,1094503917571063974),(1329,16926990787607296603275286),(1330,1094503917638443174),(1332,131947905556510),(1334,833262698825367692),(1338,119857237205085),(1340,6493974575657579004040),(1341,2398324453952576544793),(1343,11812593803),(1345,14631010397),(1346,15772098735),(1347,136902151110816),(1349,67103352950441142543122578),(1350,11812593799),(1352,11745247375),(1354,4464530948985931104288),(1355,16711688352),(1356,108202661326189092844003375),(1358,129204361674887),(1360,136904701427887),(1362,12987016787981905813536),(1363,26599578134329822517215302),(1365,86441110935733452277014553),(1368,128104850079910),(1369,999920078253867165),(1372,136353804386393),(1376,129207784521867),(1377,963853889651286094),(1378,1094495120404078731),(1382,96768768655499),(1383,1153027619828392096),(1384,15772475422),(1386,15637799054),(1391,10551893420373029634070),(1392,12987016787981637378080),(1394,1080949679992610877),(1398,914327493124898955),(1399,1117021365884297321),(1400,70730536269184798213693594),(1401,9445818460804648018063),(1402,129205234172079),(1403,981870491076845706),(1410,8191340776356541243546),(1411,17181663447),(1412,133603012305073),(1414,1099011914909573335),(1417,999920078253801629),(1420,1058467972921311371),(1423,133603280740522),(1424,133603012305031),(1429,96218677297291),(1432,132502896558222),(1436,127006546452650),(1438,986385087162826907),(1440,1035927975088218151),(1444,69518842685763405895426071),(1448,1094495120403939478),(1449,1094495120404390089),(1450,279803768724178316658479456278),(1451,12322780866295170981919),(1452,100949106358957323512569887),(1453,11437373169657520111647),(1455,23878056036510077672480790),(1461,1157558710065111223),(1462,100617260548231),(1463,11843201538727830872090),(1465,6442835983),(1466,134156727763127),(1470,11806425149670160719904),(1479,14942313113000029519938),(1480,29319845686895725909688352),(1486,85767141990461),(1487,133605831172243),(1488,51683312953622706023219214),(1498,11142045110595588571147),(1500,100615582793866)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570493 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7bc10c840502b1 0x2040e4898900e2 0x10a100c0e70ef6 0x1ac40f88213840e) (w 0x312112c5cd03e3 0x10a0d0c1a10346 0x2862110c77b0442 0x269a110c22103e2)) (q (w 0x30c1f4800f0346 0xa439c835301e6 0x2cf403881ef1312 0x7c449e87ad0392) (w 0x30e021877b0eae 0x1bf43fa825b0b51 0x26240c581a10432 0x72459e829103de))) (q (q (w 0x1d5c0f8893d15ea 0x8943c180430ef6 0x88438980c30efe 0x1bf410086b08187) (w 0x7bc014800f12ba 0x1eb40e48791167a 0x7c449e80c30e92 0x84c021877b0eae)) (q (w 0x82450240438ec6 0x1ecc1e986348187 0x3ce34e86610e12 0x13820d0c83702a9) (w 0x10a0d1c3950716 0x80616a81f194c2 0x10a109c44b0cd5 0x1841d442219446)))) (q (q (q (w 0x1b8c1c88a8a844b 0x174c27884f506da 0x84c330842d034e 0x8a42e988688453) (w 0x3e2114c2130cc2 0x1e1c213809d0a46 0x228c5598423116a 0x19cc216836d09c2)) (q (w 0x69c10882b50372 0x8a4109866102ba 0x13b41098661053a 0x11c40f041b98cd6) (w 0x1d943f2875d0ec2 0x8a631a82ec83c3 0x22a211cc4e50085 0x10fc11c424786be))) (q (q (w 0x52c52d424d86be 0x2cac0d58a7e8297 0xa6e3c1828f0d86 0x1fcc3bd42a58392) (w 0xabe006800b00d2 0x10a158c6b50085 0x88c52c42b3893a 0x99601b8264857b)) (q (w 0xe9416a81ad08d5 0x39c32a85ad12a2 0x1a410c86ad0df2 0x14dc28d8251002e) (w 0x99426b821f006e 0xb2624383c900d2 0x2312096c12d0bd9 0x99426b85370592))))) (q (q (q (q (w 0x2a1c4fa426580d2 0x1f5c25b42c982ba 0x2b8400c860703e6 0x3a170c0e70c6a) (w 0x456681f3010a 0xb2417083d30cde 0x6dc24481b10ef2 0x6de39a86ad0ebe)) (q (w 0x1de444c83250031 0x1f5c480834b06a6 0x20f9c3a50bee 0x59c164866f040a) (w 0x1482164c75f13ea 0xf4c337827b036e 0x14dc16481f30792 0x1be4073875f0446))) (q (q (w 0x9943ef87350d5a 0xdc034821f002e 0x6de10289d0806f 0x13b20f9c2130cc1) (w 0x5f416c42658ba6 0x1de20c0c17f0302 0x213402142c995de 0xb861b6804285b3)) (q (w 0x10a174c4df0085 0x138c02142f389c2 0xbee222804285eb 0x10a185c7f30085) (w 0xd9c021432589b6 0xd061b48042866b 0x10a1a2c3730085 0x87c021435789b2)))) (q (q (q (w 0xd762778042843f 0x10a111c2230085 0x23bc021436590c6 0xda646d804286cf) (w 0x10a1b5c9150085 0x2694021436d91a2 0xdce312804286e3 0x10a1c0c7a70085)) (q (w 0x205c02143858c86 0xe4631680428717 0x10a1ccc9d50085 0x2964021439d940e) (w 0xebe4bd8042873f 0x10a1dbc4d50085 0x2c2402143bf961a 0xf8e590804287bf))) (q (q (w 0x10a1f4cb1f0085 0x2dd402143ef91be 0xfce562804287e3 0x10a1fdc5010085) (w 0x2d4c02143018602 0x10265a88042880b 0x10a20bcb6b0085 0x2e7c02144278bd6)) (q (w 0x11164cc8042886b 0x10a224c5a50085 0x246c021444b8b7a 0x115e4c0804288a7) (w 0x10a22cc7b50085 0x78c021409b8136 0x11e6246804283c7 0x10a23dc8ff0085)))))) (q (q (q (q (q (w 0x234c021447f919e 0x8ce11980428917 0x10a246ca650085 0x76c021449993e2) (w 0x196032804283b7 0x10a24ec6090085 0x15e4021426984d2 0x128e2688042893f)) (q (w 0x10a253c5d50085 0x125402143a98752 0x12ce36f8042892b 0x10a0a6c14d0085) (w 0x12e40214295852a 0x1860308042896f 0x10a008c0110085 0x1334021413d827a))) (q (q (w 0x131e2c480428973 0x10a266c8d70085 0xbc402144c38986 0x2f605e804285e3) (w 0x10a268c5230085 0x89402141a38346 0xaf615e8042844b 0xa1a01bc0370085)) (q (w 0x8340a54043864a 0xb8418d414b8a7e 0x12f417c84ba89ab 0x135e1a9891c85f3) (w 0x274226cc1630d35 0xf4c48344db82ba 0x136437944dd915a 0xe0c37444d98cfa)))) (q (q (q (w 0x274270c21109bf 0xad426f44e382ba 0x50e26c815d0286 0x1bc415a813f1609) (w 0xb4c1c183890dd2 0x5740a18111060a 0x24e04984d9066e 0x138c04984e10129)) (q (w 0x11e4378414382ba 0x6fc08783070cba 0xa60ae8029004e 0x3c031840f0de1) (w 0x136c0a2813b0052 0x26cc1c186e9056a 0x50c04880c9018e 0x3a014c15d09b2))) (q (q (w 0x42402f80b9004e 0x5740498029138e 0x27a014c14309b2 0x18ba048c15d0422) (w 0xe0c37480910116 0x9d40a1802909b2 0xa601f83830dd2 0xa429b815d1495)) (q (w 0xa6014800109be 0xa601483f70cbd 0x22e37489c9011d 0x45a048c2fb0f9d) (w 0x139c281409382ee 0x45e21683bc818f 0x4ee34381630e99 0xdaa0a1c8e302b1))))) (q (q (q (q (w 0x23ac22383691382 0x2620bbc05705c2 0xad61a986fb042a 0x17437980291722) (w 0xb5418186ed00c6 0x5dc1db838b001e 0xb4c20a830f080a 0xda4206836511d6)) (q (w 0x88411182e100ae 0x1edc3dd405d888e 0x103433e81130d36 0xf1c06780291566) (w 0x1bcc1e482e100ae 0x2c6402e41778716 0x27041db847b001e 0x88c170805711d6))) (q (q (w 0x8440bd405d8442 0xf1c01280970132 0x5540ab80cf00e2 0x17ec3c5869b0052) (w 0xedc24e83c90872 0x10ac1ce83330676 0x1740898123024e 0xb8402b802906d6)) (q (w 0x1763798385082a 0x1bcc19882b51239 0xe643e882d30dda 0xedc17180250792) (w 0x49c16a839d09a2 0x11e42068177061e 0xb8402b802900ba 0x107c1a9861680bb)))) (q (q (q (w 0xa41fc85dd0df6 0x33c07886f30d36 0x1bb422382e7078e 0xb444f683130656) (w 0x44c23c805d059a 0x2acc33e83b7081a 0x23ca04cc2e100ae 0x170c44c417785f6)) (q (w 0x111c05b86ed0d9e 0x17401480cf02ee 0x15c559867d0792 0x26437982e10d36) (w 0xff43294177876e 0x1bb447987db0d9e 0x2640bb83c705aa 0x11e418780290d36))) (q (q (w 0x22cc268840d0226 0x3a04cc05705c2 0x103403380990892 0x19e170805708f2) (w 0xb9c3678a9d088d 0xa416a837f07fa 0x22cc30b89ef0dda 0xe44093800f0d36)) (q (w 0x15c2af84950226 0xd4c20a805d05c2 0xf2437680670de6 0x257c37b405d8052) (w 0xd4c20a86f900c2 0xb341e486ed0de6 0x1741f386ff00ce 0x2684045405d8df6))))))) (q (q (q (q (q (q (w 0x197c0aa81590096 0x10244e087a9019e 0x1bd4200832d0602 0x17043c386eb0d6e) (w 0x10e430385650fae 0x10541e480290de6 0x22e02e869b00ce 0x22cc1fe8b310d9d)) (q (w 0x44c007815709a2 0x22c24a83910bde 0xb8402b805d0d36 0x1bcc21c86070fae) (w 0x19c20a83c90052 0xedc05c860080bb 0xb8402b805d099a 0x1d42a883da8117))) (q (q (w 0xd2421c834d00f6 0x1e2c40185fb0686 0x4f436740758aea 0x1adc37a80751132) (w 0x19c20a80290dd6 0xe2c37680cf05aa 0x3b432f80a1061e 0xd9418b800f0d36)) (q (w 0xedc02b84cd0116 0x17637c86f300ba 0x712033cac30e5d 0xa7415d407583aa) (w 0x2b340d780948117 0x26602d81750416 0x69c004828101f1 0x12243fc40a1853a)))) (q (q (q (w 0x5ee4e08a8a82ef 0x51a0e2c42303c5 0x21a4208414781b6 0x1f9412c831883ab) (w 0x19ac39787090d4e 0x1c5a0f1c7b30de6 0x39c00242b596ae 0xafc15a42bb8e32)) (q (w 0xc1e403869f0582 0xbca195c1690e39 0x15c217433190d2 0x1c8c17d89f88667) (w 0xe0e40182b48677 0xefc16983950449 0x1c6c17d83731362 0xe0c2f942258e46))) (q (q (w 0x89438c80e7000a 0xb0415f833b0da6 0x3b430042258d3e 0x1c6c17084cd076e) (w 0x14dc1e483e10cc6 0xcee38e853b0e52 0xdac2488215099d 0x10841808365080a)) (q (w 0xb8455981231226 0xcec2c286810e36 0x14fc380853b0a6e 0xe144e6433b8e3a) (w 0xdac178830b05a2 0x111c38d82e10442 0xcee29d85370676 0x63c15383390da5))))) (q (q (q (q (w 0xafc23185270316 0x18fc2828723058a 0x17cc41785c10f8a 0x1c641e883a10bee) (w 0x1ca438e825b0676 0xafc29f853b0e02 0xa9e11287210586 0x11741a5846f137d)) (q (w 0x17cc40187c50686 0xb0415f80e7000a 0x1c8438c82a7058a 0x14442314339844a) (w 0x17cc40187c50692 0xcee16282c1057e 0xce638b83390d3d 0xa9c19c80570a71))) (q (q (w 0x31e23780c6854f 0xb1423183070c31 0xa9c369818f057e 0x225a112c2250e42) (w 0x1a7a153c2c5057e 0x2022183c7010656 0x70438b807f06a6 0x1c7439282c1149a)) (q (w 0xbec112872503fa 0x1b4c391869f0e02 0x94c0e9896a8657 0x1f7418382ad0556) (w 0xa9c30d85c10ab6 0x1aec38f832b0e42 0x1c9438081fd0006 0x1c72001c6d3044a)))) (q (q (q (w 0x872195c8070f0a 0x198c2e4871d02ce 0xb0415f80010d3e 0x155439443398da6) (w 0xafc1a98aa707a2 0xce438e82c30582 0x1c9438b87190006 0x12e211bc237044a)) (q (w 0xbec58c837105e2 0x22c415387230e42 0xb8438e87850bbe 0xafc38d842d0aaa) (w 0x8dc11287250582 0xe36980030e2e 0x21e16182bf010d 0xc1c0ff823b0099))) (q (q (w 0x1f6c2aa80710e02 0x17942e0869f0006 0x89439282c10f0a 0x1ca4391818b057e) (w 0x177c45885c508c6 0xafc02b871d0f0a 0x1c9439082c50582 0xcaa11bc717044a)) (q (w 0x89439282c1057e 0xaec34f423b8e2e 0x1c41a485df1052 0x1c5c00182c10fb6) (w 0x1864231818b046e 0x1c8415f82c50476 0x89404842378e46 0xe11b87230006)))))) (q (q (q (q (q (w 0x5ca112c21f00d1 0x143318729019e 0x2a9c41483d307a2 0xafc3c283530bbe) (w 0xc37582c30582 0x1bac10f87170e32 0x16392871d0006 0xc37582fb12e9)) (q (w 0x1294263800e846f 0x135a11dc0030dd6 0x12741e4866302e2 0x1c0416082bf076e) (w 0x1c7400186eb034e 0x1c8a0b8c725000a 0x5c60b880050476 0x5c60b882370e45))) (q (q (w 0x3c1f983170889 0x17c439182fb08ae 0x5c439485c50e42 0xafc3c285df1162) (w 0xc37582c50582 0xb8402b87250e3a 0x1b4a002c717000a 0x194c03f817193ce)) (q (w 0xb0415f811300be 0x1c0434f8169000a 0x1c7400186eb034e 0x18c10e8170846f) (w 0x8dc2048365019e 0xb0415f869f02d2 0xc37581a70e02 0x1c5c1f980050e3a)))) (q (q (q (w 0x1bac092809a82e3 0x3dc1b6409b8006 0x1bac00788b3046f 0x5c417080570006) (w 0x20ec42e409b8136 0x17340024171810e 0x1bac1048a128477 0x35c10e42098006)) (q (w 0xafc36980010cc6 0x8ec10487170582 0x1bac0d3870102d2 0x1a7c002871d0006) (w 0x1c02104c09b0e32 0xc37581a70182 0x306043817107a2 0x894390833b0e2d))) (q (q (w 0x1406082510186 0x26c38c808702d2 0x69c380871d0d3e 0x1b4a001c0030dd6) (w 0x17cc4018003056a 0x1c6416082bf010e 0xe38e869f0136 0x1c6c00182090e51)) (q (w 0x161ba83708007 0x1c42043c42b11e5 0x27240fb870d04ae 0xf4c2b680f304a2) (w 0x1c0c382827d16be 0x3543d98709085a 0x6405986e90cc2 0xf1204dc18b0666))))) (q (q (q (q (w 0x128c2dc8ab901ee 0x1a92060c3c9001e 0x33c5b640c3926a 0x14e401e82db0186) (w 0x87c05e82fb0ea2 0x76c0d387b3008a 0x3dc5b6403d8666 0x44c19980c1007a)) (q (w 0x3c457800f043e 0xf8c0d98a6c807b 0x4dc09f8813093e 0x46c01e40bd87d2) (w 0x1caa01ec11f0246 0x10ea060c66512fa 0x66c00740c3869a 0xd645a040f3839a))) (q (q (w 0x2d6c02580388237 0x16bc4b784330486 0x123201cc0030fae 0xbec09a411f890e) (w 0x122402b81358a6e 0x20f45588520826f 0x4fe29b8a850392 0xba20b8c2fb073d)) (q (w 0x1a417d848d018e 0x8fc12082190316 0x2562063c80b0f42 0x10241e380bf05ce) (w 0x15c3a9806905c2 0xb4c0308a34817f 0x67c0f8419b80ae 0xcd41e041f185ce)))) (q (q (q (w 0x66e02b80610336 0x66c197814d0f45 0x1b120cdc2fb03e2 0x8260be818308fa) (w 0x10f202cc0590e85 0xf4c21e423b87a2 0x6de0bc81b684af 0x9c44ed81b1009d)) (q (w 0x1fc4648018854f 0x64421942b580e2 0x47c0cf839c8323 0x55208fc1cd05f6) (w 0x15ea0cfc23f1066 0x1c4211ac1f9046a 0x82c38842bb823a 0x73417d8a4c8417))) (q (q (w 0x1abc0b18760857f 0x10b426a42c18d22 0x9740b383aa8587 0xf241f387810ec2) (w 0x59c3b042c5882a 0x125c14742e98d5e 0x104c005830b0472 0xc6c0068125068a)) (q (w 0xc1e1a28125001a 0x914338826b10c1 0x262417680190002 0x10b43a382af023e) (w 0x49403782b10d5e 0xc1c005800d0616 0x104424b82ae80df 0xac4179806f10d2)))))))) (q (q (q (q (q (q (q (w 0x34005830b0472 0x1412037c345024a 0x3b445a411f8f9a 0xcae0c78146860f) (w 0xcbe518878d0865 0xf0219ac06f0ea9 0xc2a4433981da 0x1e00180068677)) (q (w 0x15421a1c0030a9d 0xc2cf43598006 0xdc600185ce86db 0x2e3a1b9c0030a8d) (w 0xc20c43758006 0xe2600185668707 0x721c8c0030c79 0xc1ed401d8006))) (q (q (w 0x23e001808e8733 0x131203ec00300f9 0xc0ec43ab8006 0xeee00183ba83b3) (w 0x682028c00300a1 0x2f424540038006 0x68618a85ee817b 0xb9c00782bf0ef1)) (q (w 0x6843aa42e78446 0xa3a0d0c7a9075a 0x45c4fb83f305ce 0x3e40d0875505c2) (w 0x360d38057001a 0x340d0c335001d 0x27dc1f9828e801b 0x10aa173c1a10eaa)))) (q (q (q (w 0x27dc20688eb0c26 0x1d5411180a105c2 0x15c00682e70342 0x2864fb8408801b) (w 0x11e2006c00d0eaa 0x1ea40bc84410726 0xf1c01283b709a2 0x1eea012c05705c2)) (q (w 0x1d8400683b70792 0x19c44f5878b0bf6 0x340d386fb004a 0x17ec3dd8760804b) (w 0x9406781550f16 0x4a41db82c10792 0x3400580090d22 0x48c3aa40258226))) (q (q (w 0x8fa012c6af004a 0x181c17985af0432 0xb1421c812989ce 0x1d843c082e904ba) (w 0x157c0bd86710d5e 0xf2406780f1082a 0x104c204840d11d6 0x943aa82e1076e)) (q (w 0x69c37d800d0016 0x12c0aa400b80ae 0x1f5c2b2808f0b22 0x10e444886070b82) (w 0x10540bd86fb0ce2 0x23ac06780f701e2 0x1b243b58409081a 0xf2403782e100ae))))) (q (q (q (q (w 0x10e2006c169076e 0x15842fd81010262 0x1e3c4f585730f16 0x960b4825901aa) (w 0x19c424e81850b09 0x44c0918691004a 0x1d840058711001a 0x8dc37d83b70792)) (q (w 0x1abc02b82e11166 0x641038458801b 0x1ea408b82d5043a 0x1cdc357811d01f2) (w 0x33c1f9830f0916 0x284007841311d6 0x1c4402b800d13ee 0x1d5403782e10016))) (q (q (w 0x360d380b28017 0x1332012c53f0111 0x12b42124089885a 0x14622780508143) (w 0x1372059c53b02ed 0xf4c36e411782ce 0x4c606b8464823b 0x5de07387c912dd)) (q (w 0x5ee0b5828d0d65 0xda0c2c2070101 0xe942fb87d70322 0xb8420641a181ce) (w 0xa3610f8376846f 0x2941d280150005 0x158c2ac89510206 0xe06a86550b5a)))) (q (q (q (w 0x40c05280130711 0x83c10540138096 0x40e29f884a802b 0x82e13d89cf0221) (w 0x1fc160c353014d 0xb6c1e98860858b 0x67e06a819e85cf 0x67a107c20f0031)) (q (w 0x14dc09c419f84ba 0x436076810c8273 0xbc2174c09309d9 0xc2c170844b092e) (w 0x34409184fb0516 0xba429f86a50d5a 0xa740b384ed00ae 0x19a2174c26509da))) (q (q (w 0x2bd20dcc2e90372 0x6e43af42e9853a 0x22c2468106862b 0xc5431781bb035a) (w 0x28410881b902ba 0x22a0dcca1d0117 0x33201dc03b0502 0x130c0848409024a)) (q (w 0x15c1708b19021a 0x22c13a803f0276 0x7c0b1875f02ba 0x6e404582750c8a) (w 0x1ea4044403b8076 0x27419b80948117 0x2760cd80be812b 0x1ecc024855d1225)))))) (q (q (q (q (q (w 0x27f205fc03b00ae 0xec0248057052e 0xec3d980bf0f52 0xb4c171887c817f) (w 0x279404b40cd80da 0x43c06480cd0213 0x3c401a80bf0216 0x57402b87b30092)) (q (w 0xd408440bf8076 0xec3d9815d00ae 0x4ee01d87b28213 0x43c08580c90199) (w 0x42409d80f1006a 0x33601d804902ba 0x27a084c9690eb9 0x1b40ae8035042a))) (q (q (w 0xec06680490f52 0x57424f80968277 0x16520dcc04900da 0x63c38381e908fe) (w 0xcfa171c07108e2 0x4240cd831d0956 0xaec0dc802905c6 0x2fc00481c50276)) (q (w 0x7dc1f5815101e2 0x25c0428019013e 0x1ea4036815d006a 0x1ecc066803b0092) (w 0xd43d9406d8076 0x6cc08740978076 0x27942ae82d3012a 0x25c078810b0192)))) (q (q (q (w 0xec02b80490f66 0x2c4c517409582ba 0xf943e887870092 0xec03687b3012a) (w 0x3b4159406d80ae 0x25e4c58018812b 0x104202806305bd 0x23ac1838913001e)) (q (w 0x48c170823706ca 0x1ecc036815d00ae 0xec517803b0092 0x1b60c581ec8077) (w 0x27e4fe8a1d0505 0x27c33781670d59 0x2fe02b8554813f 0x32619d85d70621))) (q (q (w 0x1cd2066c1790205 0x27c3a982e1058a 0x1de435680ed80ae 0x10445c410b819a) (w 0xf24038864f0066 0x1cd41a986e7014e 0x81417083bf09ce 0x27c08580190ea6)) (q (w 0x111c3be80570d5a 0x2fc06682c90ef2 0x17bc1028aec8067 0x3c42f180191086) (w 0x1a404e80ed055e 0x15c50c87790d5a 0xce3a982e10066 0x4ca05fc1b70031))))) (q (q (q (q (w 0x12d41338231045e 0x3364b785710ad6 0x3b61aa82170ef1 0x16c0e782050bb5) (w 0xa74091828b029e 0x1d4c20f868f02ea 0x16cc03e405b882a 0x44c30b80cd01da)) (q (w 0x1a410c8357081a 0x1da400082b90d1e 0x39c07f82a1013e 0x1d4c35681a70df2) (w 0x9e429e851d00b6 0xcc3a283d10efa 0xf443be81b70792 0x1032076c0330e8a))) (q (q (w 0xe8c089835f0596 0x17ec3eb882f12de 0x27c07684390c0e 0x1be4019874501ce) (w 0x16c3a986ad034e 0xc6c04c816c81db 0x3b416588eb0856 0xde41af811300e2)) (q (w 0x12c00385e906c6 0xe94219801b0d8e 0x181c3eb896f0162 0x17ec41783a30ea6) (w 0x39c02d809f0872 0x1d1435681a70df2 0x4bc03440998066 0x6444c82dd031e)))) (q (q (q (w 0x17a41b182c70132 0x2c41b980070ba2 0xe8c1d2804b0036 0x16bc417843312de) (w 0x10e430385fb0fae 0x1d14073809f0d8e 0x1ab40d386f90066 0x44c066400780b6)) (q (w 0x8641ab85b311d6 0x10ac18f806900fa 0x1da400082b90d1e 0x69c37c82a1013e) (w 0x16c3a986ad01fe 0x14f413c851d072a 0xcc3a283d10efa 0x6dc07680070792))) (q (q (w 0x1d1400383d10efa 0x53407c40078066 0xf842aa877c8067 0x2b8202dc0070cde) (w 0x8643bc823f0b4e 0x97404f80691432 0x1be4003866f0efa 0x1d1406d8099834e)) (q (w 0x16c003866f0df2 0x2c1a058c1a70e6a 0x33c04440cd8a7e 0x2c439a805b0132) (w 0x33c04e40b18aaa 0x1de41a9841d0132 0x1df41fa825d019a 0x19bc0d386f9013e))))))) (q (q (q (q (q (q (w 0x2c439a805b000e 0x4a4090405b8aaa 0x149444a40998872 0x1ffc31f885d0163) (w 0x36c11f85ad103a 0x19bc12e809f0e8a 0x8640d386f9000e 0xa1416140cd80d2)) (q (w 0x1c13680cc81db 0x1df2003c05b085a 0x1d4c02d8007006e 0x19ac13281f2800f) (w 0xf2429b82a680b7 0x4e2066c0571572 0x2d5421d826b0696 0x22643c585fb0cd6))) (q (q (w 0xf2401b813f0032 0x196c06685c90cca 0x3fe02b8ab900b6 0x10c42cb84b300b1) (w 0x1fc2ba880301fe 0xdc09f80191132 0xf2429b80cd0b92 0x196c332866b0cce)) (q (w 0x16e02b8ab900b6 0x14dc1e982a7002d 0x16c02b8ab90792 0x3fe29b84b2819b) (w 0x78c21b82771185 0x15cc45880ff00b2 0xdc09f81310032 0x1cbc35382a70de6)))) (q (q (q (w 0x16c55c83c90a6e 0x16602b80cd0e7e 0x1640ae88c70f65 0x16602b8ab90792) (w 0x93202dcaa10031 0x63c54c82430432 0x3fe44c8018819b 0x23b400c81130549)) (q (w 0xb6c416410b915a 0x1cec35987770216 0x4be10c80028253 0x22fc273835f07e1) (w 0x1e7c2fb864908ce 0x265a099c263043e 0xa4415a87fd10ae 0x48c0e484990032))) (q (q (w 0xd442b78375017a 0x16dc2fd82570872 0x1b343b7810b0f16 0x35c39d81a70e2a) (w 0x1df402b874b0d66 0x268a09dc33300b2 0x48c514815b0a4a 0xccc02c85850d0a)) (q (w 0x69c3828263043e 0x48209fc13b00ae 0x98c54a89a30a4e 0x56e2ab8018829f) (w 0x53c006816d8022 0x4ec19981a700b2 0x1640a7400d827e 0x4fc006870f02eb))))) (q (q (q (q (w 0x1a9a006c1a70276 0x1d9402b873f0266 0x1ecc0d3800d0e12 0xbec50b400d834e) (w 0x17ec1af85c68267 0x6204cc4390132 0x2ec009413b8322 0x86448f849a8027)) (q (w 0xbec099839f05aa 0x64206dc25d01b6 0x5a099c04d0f1a 0x4fe37f805702ea) (w 0x15c24182fd0049 0x24431a8018804b 0x1bb417d80250df6 0xd4c00a8080804b))) (q (q (w 0x15b424280710032 0x9437b82db05ce 0x1a6c376813f0dd2 0x15c00680170b92) (w 0x5600686f900b2 0x5c42c286cd025d 0x53c094402581b6 0x5c02c84e9004a)) (q (w 0x5400680570b92 0x126c0c58200804b 0x15cc40588290486 0x5c439d810b0432) (w 0x172400b805901b6 0x20600a800d00ae 0x44386856d02b5 0x62c40581468023)))) (q (q (q (w 0x8340c881ef0ae6 0x2ec34640db8392 0x1e2c10c85fb01a2 0x1fc456811d104e) (w 0x2b84176410b802e 0x1e2c43085fb025f 0x4640c880db00e2 0x974008810b0032)) (q (w 0x10ca085c057002e 0x158c2ac87ff0026 0x2d041958a630b5a 0x4e39986bd04ba) (w 0x15cc39b87a1113d 0x4c00c819101b6 0x97408587030e66 0x16401280810252))) (q (q (w 0x15c19985c9002e 0x10e2009c015001a 0x20bc2fd863f0162 0x1acc56887b90936) (w 0x15c00b80590026 0x4b2009c015001a 0x4041b08895070e 0x20742b189510c7e)) (q (w 0x23d411f804b0b5a 0x2640348219033e 0x5c02c877d04ba 0x5400680570b92) (w 0x4e00986ad0026 0x1d7200ac19101fd 0x141c0a3816508b6 0x1e844058829018e)))))) (q (q (q (q (q (w 0x61400c402584ba 0x15cc219889900e2 0x1d94353872f004a 0x1642e480130de6) (w 0x3602b800d002e 0x1ecc009c0930141 0x752006c00d0a6e 0xfc405c87e3092e)) (q (w 0x92c134800f06ce 0x96263821f07c6 0x19b421c883b0119 0x941288171152a) (w 0x199c33a8059043e 0x84c335866500ae 0x239c00a4025801a 0x9432f89c9152a))) (q (q (w 0x15c333867500b2 0x84c33586650cb6 0x9600686610666 0x9406784530b91) (w 0x24400c402580ae 0x2ec04986588103 0x19d400a878b0bf6 0x4c32d81a70cbe)) (q (w 0x199c29b866b0b92 0x3401281a700ae 0x19ba009c00d0cca 0xe92006c013001a) (w 0x1e2c41485fb025e 0x58400c40138ae6 0x3ec3f181c10466 0x16e4027824b0316)))) (q (q (q (w 0x5c10f800d04e2 0x114a012c0570e56 0x5c0128091819e 0xd04253402580ae) (w 0x1bc0fe87968133 0x3ec3f182ef0382 0xa440c5809b0362 0x13c00c845307be)) (q (w 0xdc14a85b9051a 0xccc006805704e2 0x1bec09b86f680df 0x17ec1d28ae105b6) (w 0x4c42b9878b1052 0x35c00680590dda 0x15c24381348137 0x2b6056800c8163))) (q (q (w 0x4e06b80130261 0x262400c818f0da1 0x1cdc00181230432 0x4c35e87330d06) (w 0x16412c8585015a 0x1c0a056c00d0162 0x278c08b40118022 0x40205dc5370026)) (q (w 0x2bc2a685630456 0x2d6c53181f90b5a 0x1af45a0800314f6 0x2a1400c80bb0e62) (w 0x2b42c281b30376 0x2c4008809b04b2 0x3403780d7006e 0xe02c80250666))))) (q (q (q (q (w 0x4600c82db0341 0x1cbc37981e30eba 0x1bc01b80b10006 0xe02c800d004a) (w 0x13a012c04d0031 0x2b4401b404d832a 0x2402037c003001a 0xf7c06784930766)) (q (w 0x9c43fb84570fc6 0x219c26385b9001e 0x1a9c0068059006e 0xccc02b86a30f72) (w 0x29a2056c06f0006 0x1ee4491834b0272 0x5c34d86a70d3a 0xc0068057015a))) (q (q (w 0xda001c7b300de 0xe2037c00d0162 0xe9400d80191682 0x1f5c41785910322) (w 0x15fa00dc6070bf6 0x4c00d88dd0ba6 0x5c02c84c10136 0xdc00181a700ae)) (q (w 0x15c0d385c9001a 0x189a009c00300de 0x24041a58a690422 0x3402c80130f72) (w 0x69c02b85c9002e 0x42009c00300de 0x1a9c3ae872f0ada 0x16403780130de6)))) (q (q (q (w 0xc0d38017001a 0x174c050401180ae 0xe0088003001a 0x1f8c067807f1741) (w 0x3c3fb80190316 0x87c02685b907de 0x196c0068271098e 0xccc0f980030cca)) (q (w 0xdc00640118006 0x17dc3eb80148027 0x197c2e4801b874a 0x19b416d80130022) (w 0x7cc332865b00de 0xc02b866700b2 0x4c16d801a8023 0x9942e4806f0cda))) (q (q (w 0x69c32f86650cb6 0x3402c866b0022 0xe02b80030cce 0x360bf817d03d5) (w 0x66402b82fb05d5 0x1cea008c0030002 0x612009caa510ba 0x20c185401b9522)) (q (w 0xc0008185010a 0xac2008c01100d2 0x40e4801b10ca 0xe7200dc0570006) (w 0x111c103883114fe 0xccc00180010036 0xd6430740018022 0x12041c040038886))))))))) (q (q (q (q (q (q (q (q (w 0x113c22884ba8023 0xd3420d843a8037 0xe61cc83ba806f 0x13601b825f0aa6) (w 0x16ea02bc1931769 0xb944384059818e 0x2174009878080df 0x113c228892e8027)) (q (w 0xdc41ec83ba8137 0x72056c0371282 0x56200ec07f03fa 0x79436440af81c6) (w 0xe0c06140b182fa 0xa4c0c4855306da 0x1b603680188177 0x30e00080f70189))) (q (q (w 0xf441a9815306fd 0x44ce800e81af 0x3de00082c081b7 0xea207dc0e70119) (w 0x2b8455283c9082a 0x216042801881ff 0xd2419080530191 0x25ca029c0e50b2e)) (q (w 0x14ec17d850f00c2 0x1ee03d80ae8193 0x181c3eb887f02b1 0x2be00085fb10a2) (w 0x36a080c93f081d 0x24ac20a83c9076e 0x2d5a085c2e10c2e 0x43234129861e)))) (q (q (q (w 0x1863208060825b 0x1d7a097c15d159d 0x4080409f813e 0x1e003875e8203) (w 0xa097c277025d 0x450c40038306 0x90411383908263 0x12c0c780790486)) (q (w 0x16bc0aa81590097 0x11dc04541358fae 0xb6c04d83b08117 0xf3c1e58353154a) (w 0x41b783388137 0x17dc2d7832a826f 0x4fe12a85528273 0xf1a0a9c0010789))) (q (q (w 0x429c41558002 0x586000840e82b3 0x102a0b2c0010825 0x447541718002) (w 0x60e000836882eb 0x27b20c2c0010b99 0x42f741898002 0x64e0008ab28323)) (q (w 0x2c620cfc0010635 0x44c841a18002 0x6ce0008af08363 0x112a0dbc0010891) (w 0x406241b98002 0x6ee000899c818b 0x15720e2c00113c9 0x458941cf8002))))) (q (q (q (q (w 0x3d600080f483ab 0x76a0f1c0010aa9 0x426941db8002 0x7ce00082f083db) (w 0xa5a053c001014d 0x404342018002 0x60008236810f 0x620cac1950031)) (q (w 0x69400c41c98392 0x65e0cb8018834b 0x620f7c1ef0031 0x7d400c4205841a) (w 0x71e0e3801883eb 0x62041c0830031 0x81c00c41998332 0x8364248018840f))) (q (q (w 0x62109ca090031 0x295400c42179416 0x8ae3ed8018844f 0x62118c9e70031) (w 0xfec00c423395aa 0x8fe59e8018846f 0x62125c99b0031 0x1ac00c424d88b2)) (q (w 0x72e0e5801880d7 0x6212bc9d70031 0x292c00c425f9312 0x99627c801884c7) (w 0x620d4c1df0351 0xbdc00c41df849e 0x99e5468018849f 0x6209ec13d0031)))) (q (q (q (w 0x46400c42698f9e 0x2de05b80188233 0x62135c29b0031 0x52c00c426d9086) (w 0x9de59c80188297 0x6213cc2e90031 0x4bc00c41338266 0x4be01d81488033)) (q (w 0x5520a4c47108fd 0x90444b82d5019e 0xa0e0c7881d0f12 0x3841be85cb06c5) (w 0xe941d085050886 0x1f144a8863f1532 0x3862d585ad103a 0x1420ecc1d90875))) (q (q (w 0x68c1cd42938796 0x68e1ae834107da 0xa560c5846f0919 0x6f60de81af0919) (w 0x5920d6c1ad021d 0x128417c429786be 0x4de1f581368537 0x3fa009c013002d)) (q (w 0xdc01c42a58ffe 0x97c18b81b8806f 0x7bc11f8197027a 0xe60b681c90fc2) (w 0xa84153c54102b1 0x21409e40398072 0x5a15ac15b0543 0x2e7411b82ab16de)))))) (q (q (q (q (q (w 0x8fc09189f703ee 0x1bb435082b50226 0x5640b684750392 0xad215cc03903c6) (w 0x77405d42c188ea 0xaac10484bd0036 0x170445885fb0c56 0x177c42883cb079e)) (q (w 0xd4c3c284d70bca 0xa44021401b85b6 0x128425786290312 0x7dc13481c9041a) (w 0x1aac19e88e48087 0xd4c021830f0036 0x2dbc1a7401b83ee 0x41c00d86fb0d5e))) (q (q (w 0x7c0078237002e 0x8fc091812503ee 0x72415c82c10226 0x78c0ac816d08ea) (w 0x48c15a401b8072 0x56423a801b0092 0x3a00dc03903c6 0x56423a84270b72)) (q (w 0x93a00dc0390036 0x14f400c403982c6 0xc3c20a81d48033 0x2ee07682208087) (w 0x24da076c20704cd 0x1df43ef83d101ae 0x1de43af87350d5a 0x2ec06bc0170df2)))) (q (q (q (w 0x49600d8447038e 0x1b5c28f80710465 0xf241af835704f6 0x1214480819f0cde) (w 0x1f7c1a980e7050a 0x1d7c39a86ad00d2 0x5c09286f90ef2 0x6c22381c70176)) (q (w 0x5340f9800e8177 0x1c4036412585c2 0x13d41c281ba80db 0x58e1df82e1024a) (w 0x5041c583030415 0x217c04389c105a6 0x40ba800901f2 0xb8414582c30812))) (q (q (w 0x3541a9810a810f 0x19bc3af87350d5a 0x44c093830b093a 0x8840b18099010e) (w 0x111c005805d029a 0x90a07cc0bb0036 0x1f5c073843300da 0xaac387406d8b5e)) (q (w 0x1704036829103ee 0xc3c14b406d8432 0x17942fb8785074e 0x1b6073828b00da) (w 0x1054401883502e1 0x5dc30b857506be 0x2fc036811312de 0xd4c07384850cde))))) (q (q (q (q (w 0x1cd435680690fbe 0x35c37c87790ebe 0x6c05d80f9002e 0x1b400d809e80db) (w 0x13a00dc01b044a 0x1cea036c271032a 0xf443598777071e 0x27e00b83b51072)) (q (w 0x1ab205dc1c900d1 0x17dc3eb86f90866 0x2ec076830a817f 0x83c0ef40bb838e) (w 0x56206bc287051e 0x89c0cb813d08ea 0x35c111820f03de 0x19aa06bc0bb0036))) (q (q (w 0x119c04f8305035a 0x5ec05f84cf0282 0x23e4169842b0262 0xd7c1a0841503ae) (w 0x5c07e819102c2 0x1c4007824d00c6 0x65c0d7826b0522 0x89c10b84cb04ae)) (q (w 0x1a4111820f03de 0x18e00d80bb01ae 0x48c03582a10461 0x72413287b30092) (w 0x3a05fc15d0036 0x83c0cf834504ce 0x1ecc024812300d6 0x18c0ae80bf0296)))) (q (q (q (w 0x61400d40638036 0x724125406380c6 0x6e031801b044a 0x1f8413185db003d) (w 0x6c0e4875280c7 0x65c0e5800e80d7 0x6c3f0875303de 0x1ae153806b0562)) (q (w 0xacc53a85fb0025 0x89c13c878b0172 0x46403887e102ae 0x1a9415381c90226) (w 0x6c3a9806b0036 0x59c03186688027 0x57401c8a2f0d4a 0x6c3a6801b0026))) (q (q (w 0x2bdc05b88128027 0x54c018822a8073 0x3543344031838a 0x18e1e483eb1256) (w 0xe41598031001d 0xe402f815a8073 0x20c007403980c6 0x97c15883250362)) (q (w 0x18e13481c902b6 0x292403181130071 0xe6009801b0de2 0x1cb4031c09b15c1) (w 0x200c2fd87550ea2 0x4ec2ba878b10da 0x6c3788039002e 0xe600d86a50ea6))))))) (q (q (q (q (q (q (w 0x4c00d8019145d 0x4e00d874d0072 0x464132825715e5 0x660e482050a7e) (w 0x11c00787d90061 0x33c06e83590566 0x1ffc13f807b015a 0x16dc2df80170f16)) (q (w 0x1c1c12d80250266 0x1cb43ac86c10e9e 0x4c00c86a50de2 0x6c0c2874d0036) (w 0x204c09e40258026 0x12404b8231010a 0x4c0e48019004a 0x1c0c07d870c8027))) (q (q (w 0x1d4a00cc7150dd2 0x1502009c0130036 0x69c0e481590496 0x4c00d80450026) (w 0x7d2009c01300da 0x9b200dc4cb0356 0x97c034402581da 0xc411180248063)) (q (w 0x941038212804b 0x208415440258026 0xd1419881b68063 0x69404281f48073) (w 0xa9c13b8012808b 0x1324113406b8176 0x4c0ac84b705f6 0x1b411f875280db)))) (q (q (q (w 0x1ac10780250176 0x204157826c804b 0xc2a035c0ed0026 0x1ac00d828f0106) (w 0x1b4015805a80db 0x4c012806b0036 0x17c0cc81f48037 0x4c14f82870616)) (q (w 0x6c01281e31026 0x12fc1a7401b80d6 0x15d43c5886d0b6e 0x1ac022801a8057) (w 0x4e01281850026 0x7940f387dd0235 0xd4c0c6401b83fa 0x11613d80b2804b))) (q (q (w 0x18a02dc0cd074d 0x17e40387ff0c56 0x18e0bf80b10d71 0x18d40ff83230731) (w 0x97408f406b9486 0x19f2036c14707ae 0x107c187841503aa 0x181c2f28a45154a)) (q (w 0x7e40268a3e80e3 0x16dc2fd804d806e 0xd0c2c3805680f7 0x15e00689bd1372) (w 0x20644c882b0119 0x14e05482db00a5 0x113c22889c50ed5 0x13e139804e8107))))) (q (q (q (q (w 0x2402042c15d152d 0x1afc332408d87a6 0xb6c02d40979682 0xbec019819a8137) (w 0x63c13e403383e2 0x1ba4381870d01aa 0x2d0436840a98d3a 0x2a433040b19556)) (q (w 0xff403f80968153 0x7f42db879d103a 0x24444c40978fce 0x45a048c1db0026) (w 0x1c243818661068e 0x2942c283888167 0x1af433280670182 0x1fc5b9878b0ac2))) (q (q (w 0x16dc2dd807300f2 0x17240fe87e70f3a 0x1e743c5807a80cf 0x1dac36486fb0866) (w 0x9143b087370ce2 0x19e2e4801700ce 0x8bc436829b05b1 0x15d40be81c103a6)) (q (w 0x22645af89450ffa 0x4c0fe845500fe 0x199412c86ec80f3 0x29403c8a1e814b) (w 0x2b4400980b300ce 0x1ecc01985c9002e 0x2ca03cc4f7030a 0x19e3d9801700ce)))) (q (q (q (w 0x54059c0c70ae5 0x2b4437487030e2a 0xb3c24183ae816f 0x199205cc2fb06d6) (w 0x159439886bd011e 0x1cc03f85c10fae 0xd7c1d181430bee 0x2ae403380b70172)) (q (w 0x4c3d980791392 0xcc2e4801715a2 0x1e0406386fa80cf 0x22643ce857303fa) (w 0x1f9a039c01300fe 0x1cdc376873b00b2 0x2b4400980b700e6 0x21dc03887e480b3))) (q (q (w 0x170403f881b1692 0x2c437640738fce 0x16dc3c580730cca 0x1a92039c0970fce) (w 0x1cc35086a701fe 0x2a43f385bf0ffe 0x2c3d9801300ce 0x1c1c091800080e7)) (q (w 0x19845218415061a 0x1a7438486e90e06 0x3fa000c00b0026 0x1e2c43b87e50bf6) (w 0x1e6009889916be 0xb8404480f71421 0x7f403c80cf0406 0x294005801300fe)))))) (q (q (q (q (q (w 0x196c12c869a811f 0x1cc000808f012f 0xda000c7b300ce 0x1fa42fd81d10aa6) (w 0x3540c7878b13ba 0x1c34054859104aa 0x1ba43818661149e 0x1a7435c870b0e12)) (q (w 0x1d9c02640738f66 0x9f43f2818f0cda 0x17ec2db807f0f3a 0x197a047c8990f16) (w 0x23c37a86f3009a 0x20642db85fb001a 0x1e7444c85750f16 0x161432c404d80fe))) (q (q (w 0x22420483c90246 0x33c06a866b0cd2 0x23c02e8202811f 0x1f4a047c013009a) (w 0x149c3078623110a 0x19242db82a9102a 0x90409a881d0c36 0x1bb45a0873301aa)) (q (w 0x1cc435e872f0cca 0x23e2588013011e 0x208c120881d00f5 0xa0c21f82208153) (w 0x1a9411e82e10432 0x1aa434b807b103a 0xd62058c013031e 0x1ffc0f4803700ee)))) (q (q (q (w 0xab42db85bf0f56 0x2a406980d90162 0x1a9c34d86ab031e 0x1a5c354865b0d42) (w 0x1bc201bc013011e 0x614274405d80ba 0x1cc3d98001006e 0x2372000c01300ce)) (q (w 0x4d401886070a5a 0x19943768b410e66 0xc6009804d0e5e 0x1a6c355818f0151) (w 0x1aa432d86a10d4e 0xc600980310d2e 0x4c12c809b0cd9 0xde45888291016))) (q (q (w 0x1bcc32f811d0ded 0x4c44c8573006e 0x172401880a5012e 0x1ecc0398001002e) (w 0xfba000c0670026 0x56417d8417033a 0xde25181548063 0x131c17085fd001e)) (q (w 0xb9c38280f50e0e 0x1984527870d03b6 0xc4009869d0e12 0x1ea026c7b30002) (w 0xf434486590d16 0xaa415682910932 0x343c585b711ee 0x1fc04885751032))))) (q (q (q (q (w 0x2f2006c01303b6 0x62c14f81eb0382 0xf600983ef051a 0x206401e82510019) (w 0x76c03f80910aea 0xa942df400d8026 0x19e00987e70d4a 0xb8406280c3006d)) (q (w 0x56429d86a50d66 0xc40ed80670d5e 0x61435940318d4e 0xf4c017814f0d5e) (w 0x1a8a017c01303b6 0x1a9c32d802f0062 0x2f40e08796805f 0xa44357829f03fa))) (q (q (w 0xfbc14681850316 0x3401782510786 0x400987b3009a 0x1662006c70f0003) (w 0x1be4034866f0432 0x4009873500fe 0x4356400d801a 0x60008225001a)) (q (w 0x18fc12082950a0d 0x126c2fb882f0b5e 0xf4c17d8a2d05aa 0xbe4b382d2801b) (w 0x10d40c18313001e 0xc617d82bf0202 0x18ec1668487075d 0x1fc07b403785f6)))) (q (q (q (w 0x1aac399875d009b 0x18d43b240678026 0x19c2039c73b0f02 0x1ee332866b0c6a) (w 0xb540068b7310c1 0x2b440098a2d04ba 0x18d4379400d85f6 0x1ec00686ed0df6)) (q (w 0x5c2e48ab900e6 0x78c56881310066 0x3600081a70026 0xce335804d0cc9) (w 0x4fa039c1e30001 0xc64035818103f6 0x354009807f00f2 0x113c23887950e76))) (q (q (w 0x35409a861b08be 0x10fc0198013031e 0xb840d08067024a 0x2c009800d034e) (w 0xce03980010262 0x1cb43ac825d04f9 0x19a400980d510ee 0x69c00680730066)) (q (w 0xadc35340338002 0x196c35086ab0d66 0x4c4005800d0066 0x69c02e80730002) (w 0x8a424d40338002 0x22b42b9882907a6 0x17404d875c80bb 0x15cc40588291162)))))))) (q (q (q (q (q (q (w 0x15fa02ec013115a 0x4d430388dd0126 0x4c02e87330e5e 0x40d3853d002e) (w 0x2d5420a81ec80cf 0x19c4336866b00fe 0x5c00980670cca 0x1cb2033c001034e)) (q (w 0x5c033866900ba 0x23202ec001034e 0x196c3dc86a714d2 0x1bdc17386f280cf) (w 0x1ae1fe86ed0cbe 0x4c0c2806700ba 0x69c01985c9002e 0x221202ec00d0002))) (q (q (w 0x1e842fd885d0a4a 0x15cc3c5875d0eee 0x2172033c8ad0ada 0x1b409a85250c0e) (w 0x2d04399873b0e5e 0x19aa033c01300ce 0x199433a866d0102 0x40d3801300ce)) (q (w 0x1a9c09c849a80cf 0x196c3dc86ab0d66 0x1a6a033c01300ce 0x17455c806700d6) (w 0x4c01980170b92 0x360068001034e 0x2019c09b0025 0xba006c00d000e)))) (q (q (q (w 0x48c0dc81830626 0xbe17d800101a2 0xbc31d82d10009 0xec17d82bd001e) (w 0x414e84fb001a 0xdac1ff838c800b 0x6e424b81830196 0x3443e081230446)) (q (w 0x1cb2017c29d0532 0xbc3528669023a 0x4c002879903c2 0x21414c81a7025e) (w 0x6000800d0142 0x1ab43af81670cdd 0xc2a000c00d0002 0xb8411081f10342))) (q (q (w 0x7f41cb400585f6 0x1c243f28b730ec2 0xc345aa400d8d4e 0x1fc5a0402f8e06) (w 0x225a02eca510f3a 0xbb43b984330f36 0x1a0a033c6af048a 0xbc31a81fd0dc2)) (q (w 0x15d443684be80d7 0x17a00ac01506a6 0x28a02fc6190f12 0x9f422181d104a6) (w 0x19c07387e916be 0x1b2439b85f90ed6 0x4c3578711048a 0x1b6211820080cf))))) (q (q (q (q (w 0xff4376801d00e1 0x1bd437486f30df6 0x684007401d8d6e 0x424e82e1026e) (w 0x186c405805a80e3 0x10cc09a85730bee 0x293c381870d124a 0x222039c0e70026)) (q (w 0xb840d08001021a 0x1c54040870c80f3 0x8d4282407b8e06 0xf44197846d00ba) (w 0x60416b877704b6 0x22642b987a100fe 0xa4c1d2408581ce 0x63c16d843704fa))) (q (q (w 0xd7c053834d010a 0x15cc41488b1013e 0x39c009807f1132 0x4140904085802e) (w 0x55a044ca950872 0x17ec3eb885100a6 0x70c44540538c0e 0x14b41ac8553137a)) (q (w 0x250442e83bb06ea 0x394044826100a6 0x1bdc1fe808101be 0x1bcc37f88390dda) (w 0x14e35b86f50dd2 0x1eea017c02f0e21 0xd3c2c98ae503b2 0xbc19380831472)))) (q (q (q (w 0x28e43b0402f8026 0x17ec031802f0e12 0x15ac43688190b6e 0x25bc2b885750f16) (w 0x7400f801301ce 0x2b4401881130246 0x1c400b81590026 0xbe0e986da803f)) (q (w 0x6043fe8945022a 0x1fc1a982d7002a 0x5612981fd01ce 0x1e2c40e804b12dd) (w 0x10e2025c0e70026 0x18e296881500fa 0x12c2db832916fa 0x1af41cb81350c0e))) (q (q (w 0x545a087330e62 0x1cc00681fd00ba 0x13dc00980e700ce 0x4c00e800d802e) (w 0x1e5a00ac01f00e2 0x163c40a842900ea 0x1834307807706ea 0x10dc221811508e6)) (q (w 0x63c02f8a9903fa 0x1aac35786a114d2 0x1aa434e869b0d4e 0x5c00f80150d2e) (w 0x5642a0801300e2 0x50c1af80b8802b 0x293c38a83d1003b 0x5c56880130e12)))))) (q (q (q (q (w 0xb4c16a8010803f 0xd7c1a08829074e 0x1fc44c80a70ae6 0x4617d89b10026) (w 0x10e2025c3d10111 0x2d41ba836d0796 0xd343c585fb00c6 0x1cec03f889905ae)) (q (w 0x176073876f0d9a 0x8c16a85f70749 0x39c12d83d1142e 0x1cec02e80108047) (w 0xbec29d80130046 0x2cc219401181ce 0x442bb876516e6 0x2b4400980e7003e))) (q (q (w 0x5429d8005002e 0x74568401182b2 0x98402b401d802e 0x181c025855b0756) (w 0xb4a00fc23b1212 0x2e401a834100de 0x7c1a5815f001e 0x20e400e80df01ca)) (q (w 0x1bcc37f86ed07fa 0x4435b86f50dd2 0x18421a89b1002e 0x115456882fb000a) (w 0x5429d80010026 0x13d4179401182b2 0x1024261808b050a 0xb8404a800f01e2)))) (q (q (q (w 0x56423a853b0002 0x61c025873a803f 0x39c083807b010a 0x5c02980170026) (w 0x4400984b1003e 0x7e0ac80150a76 0x10242c281230ced 0x25400780f10492)) (q (w 0x1acc025801705c2 0x7c34e816b0d4e 0x14ec000801108ea 0x2ee2008c159002a) (w 0x5640088427098e 0x14b442740118002 0xd4c0578877154a 0x4c39681fd00fe))) (q (w 0x2c383800107d6 0x1bc200ac6a50e9a 0x534007400d801a 0xdc00fc2fb03e2) (w 0x52011c011057e 0x3200ac0230022 0x1a9400a80230022 0xd8022)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,152),(1,54427033616390),(2,129208120205527),(3,1917121),(5,16107888752),(6,9187559541823428280352),(8,129207314677792),(9,46),(11,14362787926),(12,6937198172228675830880256253231135),(13,747785303678121312542605565994),(14,41210956511948513938827831254207086606),(15,129208120172682),(16,65588690335122859691311184),(18,299615645461932311583203311630),(20,12214255649),(21,710650125183237498568891039776),(23,297137347494716233740139716642),(24,1080993118689124506),(25,886468442723354571917809344534),(27,9187559541826045821142),(28,136354140143763),(29,1761313),(30,1360192652931686414),(33,120407060095051),(34,136905372655769),(36,12886179873),(37,4464548962834684772384),(38,542281209981927381693565763615),(39,136901479940249),(40,4132543599405718667321),(44,41210936229538909475500667515590410262),(45,59489890163013391590610494728813535254),(48,1117021915708072150),(50,103366375170182),(52,1917106),(53,3894608915349111228849822491729942),(54,129207314784413),(60,129207314874583),(64,2454426607009606124568040807063574),(67,5050899413444273172247348753154194),(72,157242443956255),(74,126458266853523),(76,136904366055637),(78,15503909014),(86,123323420653510604347793440),(87,874050957662197947152369704974),(94,12282314909),(100,136905372819687),(109,8634067138824708964486),(112,51676192762742894082165947239556898863),(121,1058446529222992018),(129,132504104468633),(132,126456722931745),(148,12323339315397743992863),(150,1058466873409683661),(151,704545),(152,1974465),(154,130870020250286612505944086),(155,1121516718168154259),(164,127243907135468945453539366),(166,15168364691),(168,136352327729185),(169,118761685827734),(175,129207784661131),(177,1117021365616730327),(178,120410617757850),(181,1116998272918429726),(183,12885540897),(185,1121496924475826326),(192,247723820377620494),(193,124259512524954),(194,2040049),(200,120410617757835),(201,120960977617053),(205,129208120172694),(208,129207314825355),(209,9187464954135685865625),(211,1581239),(212,1035927981061693487),(214,7969745628951496278152),(217,8634098664021563957402),(218,26297162157928486757777430),(222,15772475529),(231,118210990121095),(237,1499214),(241,2040001),(248,129208120172679),(255,279803768244540444497489870862),(269,168228769128466),(270,23879015370789649801011222),(271,1499315),(272,124259512541362),(273,1466515),(274,1917111),(278,106113140965524),(284,15168323762),(291,1364706691409035286),(318,195611453197918226425913270294),(320,12953551001),(337,128646014820367),(339,16644964544),(343,1917075),(349,131954281152545),(350,16644849811),(351,131957167808651),(368,14698602707),(378,134155586912434),(381,15772475619),(383,127008760848519),(384,128107803238554),(389,12013617286),(417,1823976541990764550),(428,1841990940500246534),(429,1121528812863201433),(457,995408228329308296),(463,16644849842),(474,12618608874393092939858),(490,31435871731116696058249230),(494,100615582834826),(505,120410953048203),(513,26296202859679909463449614),(515,255041945144283810672975011862),(516,120410952908950),(538,15168397459),(550,64324853137426),(575,127243907094936548807204902),(582,129208187412646),(590,1121516718168154247),(609,118211795427478),(616,120410952818823),(637,129205234016395),(684,3514655),(685,3547439),(699,1116998272918749241),(715,12322888959833724805134),(727,3547447),(752,455610297245877810543606251656),(758,378348000310943754),(776,2941281),(791,106115221553309),(875,26297162157928485549760526),(964,3383655),(976,3449209),(980,119311441690777),(988,126449676247070),(994,3481959),(997,12282380438),(1007,128658296201287),(1010,1035927976296177703),(1011,11806425149669892284448),(1018,11437526296992653131814),(1022,19647258394216945615552526),(1025,3481935),(1029,3449143),(1032,129199260655659),(1033,10537361542),(1034,1842027227538497570),(1036,3481903),(1044,3449175),(1049,2547999),(1050,12323339334091253866566),(1083,1035947773276839975),(1092,1117021363333701687),(1100,10551893420373096783894),(1112,3449191),(1117,100949475365906288218857486),(1170,1035945574924869696),(1186,14508844018487257410486286),(1192,3514711),(1215,15503999174),(1238,127008761258150),(1241,16174973137),(1255,136903761952921),(1263,1121515065209725078),(1278,15705047073),(1304,11806461178467179749408),(1319,105557411618831),(1340,6493974575657579004040),(1345,14631010397),(1356,108202661326189092844003375),(1362,12987016787981905813536),(1376,129207784521867),(1384,15772475422),(1391,10551893420373029634070),(1450,279803768724178316658479456278),(1451,12322780866295170981919),(1452,100949106358957323512569887),(1453,11437373169657520111647),(1465,6442835983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570493 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x87200ac0110e0d 0x2b0416a872d061e 0x66c00f80cf12fe 0x1d62011c2fb0026) (w 0x5c073805904b6 0x3456880150046 0x5600886f10022 0x21dc3a881490b75)) (q (w 0x4c3ac825b0fce 0x543aa86f10e0e 0xa7a006c011001a 0x3bc03280f3017a) (w 0x40b9804f01d6 0x3600682a7043e 0x5600680450001 0x1184190837b00a1))) (q (q (w 0x186c2cb86d7074a 0x9f420385e50bee 0x1cb409a807f05b6 0x5c07388770ea2) (w 0x32400984b1002a 0x443788011001a 0x1cb200ac0110d4a 0x90c2d5880316ae)) (q (w 0x864241848d0316 0xee45608239061e 0x33c4bf800f05aa 0x4c0cd81f1029a) (w 0x1fc00e402385f6 0x1d343ac872d07a2 0x5400680110026 0x8c00b80e7002e)))) (q (q (q (w 0x44378800d0022 0x118c30880ac803b 0x3c023800306b2 0xb4c0a981cf05aa) (w 0x8e00084c30f52 0x17fc51888150159 0x133c237847f0b76 0x1b043a780230952)) (q (w 0x38c06e8751042a 0x9f406784c31366 0x4c43b825b0002 0x404a874d0e5a) (w 0x20439640238eb2 0x39c3a687590ea2 0x1bc40118045802e 0x3400880130e0e))) (q (q (w 0x443528015003a 0x2064137803c801b 0x4c048807f0aea 0x1a9400681db0002) (w 0x20cc019400d8022 0x4d430d85f71132 0xc2008c01301ce 0x12438380158246)) (q (w 0x6b200ec185001a 0x3c4d68041005a 0x57c0c182bd05a6 0x574000812300da) (w 0xec03082fb0092 0x743838023801a 0x20a4458805a803b 0x17942ef85af005b))))) (q (q (q (q (w 0x5bc52789251176 0x1c24097803b0026 0x7409780e70212 0xaea018c00d0052) (w 0x340188033830a 0x2d644088a988063 0x156c40187c503d6 0x6452785f70be6)) (q (w 0xa40c7812f02de 0x4240188013001a 0x660068709003a 0x12401d8015006d) (w 0x1d3200ac185001a 0x640b480150046 0x202c0164015801a 0x2dcc16d81e90b2a))) (q (q (w 0x7f4009812f02de 0x1f94014812f01ce 0x54084801902d2 0x340198013001a) (w 0x1541e685ec803b 0x2b7c0f583a5074e 0x5bc5b982db16b2 0x2064401855912a2)) (q (w 0x15dc5ad85ab0b5a 0x4243f2801d02a2 0x39c00c8169002a 0xa4024812b0026) (w 0x6a00ac00d025e 0x5140e08193048e 0x1040888289051e 0x48c00981a305a6)))) (q (q (q (w 0x1ee4000806d139e 0x20d40b2401995a2 0x6d42d5835f1006 0x9ec00c401b8486) (w 0x63c000801b0432 0x1ee409180130d56 0x33c4ef401995a2 0x4bc0ae82bb0032)) (q (w 0x1b44e780290d3a 0xd6c000800d0092 0x403689cf02de 0x54353800d0092) (w 0x2a6200cc0150d4a 0xe7c31f843f0f12 0x7a40fc844d0a0a 0x6e10c8013031e))) (q (q (w 0x139c1af843f05e9 0x22c428283b51532 0x7600987a11052 0x86c31f84eb0a09) (w 0xd0c54c85a30f12 0x6a001c0130006 0x742ca800300ee 0x90410c80ab01d2)) (q (w 0x5bc3dc80e10fea 0x1aac0c7869d0d2e 0x5ac009802915a2 0x4bc00c815107a2) (w 0xe00a86a7001a 0x7343e583dd0001 0x124001821f017a 0x363878003801a)))))) (q (q (q (q (q (w 0x33c0738409002d 0x1cd40268012802b 0xba00cc2e10016 0x1ff44a2802b04a6) (w 0xd4c44c81810806 0x1ac39a83cf00fe 0x7f4034821901ce 0x4c22a84f70ef2)) (q (w 0x6143af8019002e 0x2d5402181fe8033 0x4c3bc873500fe 0x6409180150ebe) (w 0xcb42154015830a 0xb8400780db0322 0xabc04c8001093a 0xc2c1f980868033))) (q (q (w 0x4dc11080191026 0x111c04c8001093a 0x1dc400887348033 0x3400a8019002e) (w 0x3600186f90006 0x1ab400680030ea5 0xc356400d8006 0xb5409481b28023)) (q (w 0x90c0c5846b08d2 0x15cc2ba880b1006 0x49c18082191132 0x33c078800f0e6a) (w 0x1a40008013013a 0xa8c2014015855e 0x86400a80171112 0x34001801300d2)))) (q (q (q (w 0xc3a980030df2 0x1d7c444804a802b 0x5c37c870f0efa 0x54001844702c6) (w 0x440018753001a 0x340018224801b 0x3400189fc801b 0x5e413a810e8007)) (q (w 0xbfc00181bd0002 0x10d4006c00f00c2 0xbec15f800503c6 0xa002c0030262) (w 0xa742f0401183c6 0x9d4140803f045a 0xc0bc81a701fa 0x1400340158002))) (q (q (w 0xe4c09640058006 0x1e426880350f52 0xb8404a81a1001e 0x40018179000a) (w 0x661118038800f 0x6fc0878309091d 0x400981a9004e 0x29e200dc003034e)) (q (w 0x9d4108801b0c5e 0xc0bc8009006a 0x6400a40098002 0x39c04040158012) (w 0x4400380148033 0x40bc8103000a 0x643be40078006 0x1dc439a875f0df2))))) (q (q (q (w 0xc0d380130d5a 0x111c0088163002e 0xc0d38007000a 0x63c03f8024802b) (w 0x1d7c3bc877d0fbe 0xa435687710e6a 0x58c00b8013002a 0x1c00284470022)) (q (w 0xc0988003034e 0xaf400f800c800b 0x4c417d82bf03c6 0x8405740078006) (w 0x1d443968353154a 0x1cb403f87590e9a 0x1400880131506 0x13ec004800e801b))) (q (q (w 0x254005800d053a 0x1c00886a50002 0x1bc40228003000a 0x1400880130d4a) (w 0x600181a7000e 0x21dc3ac847107a9 0xc0d380130ea2 0x1fc3aa874d06a6)) (q (w 0x1cb4352812f0026 0x1c00280110002 0x143a980030262 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h55 h59 h61 h62 h72 h79 h84 h90 h93 h95 h97 h103 h112 h119 h123 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u57 := (R u63 (R u62 (R u61 Z3125 61) 62) 63)
  have u53 := (R u63 (R u62 (R u61 Z3126 61) 62) 63)
  have u45 := (R u63 (R u62 (R u61 Z3127 61) 62) 63)
  have good : Claims4 f s2570493 := ⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z1203 u8 8) u20 20),Z2311,Z3761⟩,⟨(R Z321 u8 8),(R u93 Z1479 93),Z2679,Z3947⟩,⟨Z588,(R u98 Z1828 98),(R (R Z3092 u59 59) u64 64),Z4065⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2128 34),Z3493,Z4163⟩⟩,⟨⟨(R u65 Z116 65),Z1277,Z2362,Z3799⟩,⟨Z406,Z1606,Z2753,(R (R Z3969 u79 79) u103 103)⟩,⟨Z653,(R u34 Z1906 34),(R Z3122 u123 123),Z4091⟩,⟨Z960,(R (R Z2191 u47 47) u59 59),Z3559,Z960⟩⟩,⟨⟨(R u72 Z185 72),(R (R Z1366 u31 31) u59 59),(R Z2511 u53 53),Z3860⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1666 1) 34),(R Z2885 u64 64),(R Z3997 u45 45)⟩,⟨Z713,Z1965,(R (R Z3316 u112 112) u126 126),Z4116⟩,⟨Z1023,(R Z2219 u123 123),Z3619,Z1023⟩⟩,⟨⟨(R u65 Z232 65),Z1407,(R (R Z2619 u55 55) u59 59),Z3925⟩,⟨Z528,Z1780,(R (R Z2961 u123 123) u125 125),(R Z4029 u53 53)⟩,⟨Z780,Z2068,Z3434,(R Z4137 u112 112)⟩,⟨Z1135,Z2242,Z3684,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u84 Z1215 84),Z2320,Z3765⟩,⟨(R u72 Z380 72),(R (R (R u93 Z1496 93) u95 95) u125 125),(R u84 Z2691 84),(R Z3952 u112 112)⟩,⟨Z612,(R u98 Z1839 98),Z3108,(R Z4070 u112 112)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u98 Z2145 98),Z3505,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1293 18),(R (R Z2379 u112 112) u126 126),Z3823⟩,⟨(R u1 Z417 1),(R (R Z1629 u31 31) u64 64),Z2782,(R Z3973 u79 79)⟩,⟨(R Z666 u79 79),(R u34 Z1922 34),(R u62 (R u61 Z3185 61) 62),Z4099⟩,⟨(R Z969 u81 81),Z2197,Z3575,(R Z969 u81 81)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1389 u95 95) u123 123),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3864⟩,⟨Z498,(R u34 Z1723 34),Z2900,Z4009⟩,⟨Z718,(R (R Z1984 u47 47) u55 55),Z3321,(R Z4121 u57 57)⟩,⟨(R u93 Z1064 93),Z2223,Z3635,(R u93 Z1064 93)⟩⟩,⟨⟨(R u65 Z239 65),(R u84 Z1425 84),(R (R Z2642 u119 119) u123 123),(R Z3930 u45 45)⟩,⟨Z532,(R (R Z1793 u97 97) u103 103),(R u62 Z2977 62),Z4035⟩,⟨Z787,Z2096,Z3449,(R Z4143 u53 53)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2258,Z3703,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,(R u84 (R u72 Z1225 72) 84),(R Z2327 u125 125),Z3784⟩,⟨(R u72 Z389 72),Z1500,Z2732,Z3957⟩,⟨Z617,(R (R Z1877 u45 45) u53 53),Z3112,Z4075⟩,⟨(R Z938 u20 20),(R u98 Z2157 98),Z3536,(R Z938 u20 20)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1302 18),Z2446,Z3829⟩,⟨(R u1 Z424 1),Z1647,Z2859,(R (R Z3978 u57 57) u79 79)⟩,⟨Z690,(R u98 Z1938 98),(R u62 Z3196 62),(R Z4106 u103 103)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2203,Z3582,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R u1 Z211 1),Z1394,(R u34 (R u18 Z2560 18) 34),Z3874⟩,⟨Z513,(R u98 Z1739 98),(R Z2909 u119 119),Z4019⟩,⟨Z722,Z2016,Z3327,(R Z4127 u45 45)⟩,⟨(R u18 Z1077 18),Z2229,Z3644,(R u18 Z1077 18)⟩⟩,⟨⟨Z300,(R u84 Z1429 84),Z2652,Z3936⟩,⟨Z547,(R u34 Z1800 34),(R (R (R Z3013 u90 90) u114 114) u126 126),(R Z4040 u45 45)⟩,⟨Z796,Z2106,Z3462,(R Z4153 u53 53)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2270 u112 112),Z3719,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1235,Z2342,Z3791⟩,⟨(R u72 Z402 72),(R u62 Z1515 62),(R (R Z2747 u119 119) u125 125),(R Z3963 u79 79)⟩,⟨(R (R Z643 u29 29) u45 45),(R (R Z1900 u97 97) u103 103),(R Z3118 u123 123),Z4081⟩,⟨(R u84 Z950 84),(R u98 Z2163 98),Z3542,(R u84 Z950 84)⟩⟩,⟨⟨(R u72 Z174 72),Z1344,(R (R Z2458 u47 47) u64 64),Z3848⟩,⟨(R u65 Z443 65),(R Z1655 u95 95),(R (R Z2880 u55 55) u64 64),Z3987⟩,⟨Z701,(R u98 Z1948 98),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),(R (R Z4111 u57 57) u103 103)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2211,Z3615,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u65 Z225 65),Z1400,Z2598,Z3918⟩,⟨Z520,Z1752,Z2948,(R Z4024 u45 45)⟩,⟨(R (R Z749 u31 31) u47 47),(R u72 Z2053 72),Z3337,(R Z4131 u45 45)⟩,⟨(R u18 Z1088 18),Z2235,Z3668,(R u18 Z1088 18)⟩⟩,⟨⟨Z317,Z1439,(R Z2670 u20 20),Z3941⟩,⟨(R Z559 u79 79),(R u34 Z1811 34),Z3085,(R Z4045 u53 53)⟩,⟨(R u72 Z820 72),Z2117,Z3467,(R Z4158 u53 53)⟩,⟨Z1184,(R Z2275 u112 112),Z3756,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1208 u8 8) u20 20),Z2313,Z3762⟩,⟨(R u72 Z329 72),(R u93 Z1481 93),(R u84 Z2680 84),(R Z3949 u103 103)⟩,⟨Z590,(R u98 Z1829 98),(R (R Z3093 u59 59) u64 64),(R Z4067 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2132 34),Z3495,(R Z4165 u57 57)⟩⟩,⟨⟨(R u65 Z117 65),(R u93 Z1280 93),Z2364,Z3800⟩,⟨(R u1 Z408 1),Z1617,(R u62 Z2767 62),(R Z3970 u79 79)⟩,⟨(R u93 Z654 93),(R u34 Z1910 34),(R u62 (R u61 Z3182 61) 62),(R Z4093 u53 53)⟩,⟨Z961,(R (R Z2193 u47 47) u59 59),Z3560,Z961⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R (R Z1367 u31 31) u59 59),(R (R Z2513 u53 53) u57 57),Z3861⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1668 1) 34),Z2896,(R Z3999 u112 112)⟩,⟨Z714,(R (R Z1979 u47 47) u55 55),Z3317,Z4118⟩,⟨Z1026,(R Z2220 u123 123),Z3620,Z1026⟩⟩,⟨⟨(R u65 Z233 65),Z1413,(R (R Z2620 u55 55) u59 59),Z3926⟩,⟨Z529,Z1781,(R Z2963 u125 125),Z4030⟩,⟨Z781,(R (R Z2089 u45 45) u57 57),Z3437,(R (R Z4138 u57 57) u112 112)⟩,⟨(R Z1150 u31 31),Z2252,Z3686,(R Z1150 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u72 Z1216 72),(R Z2323 u125 125),Z3771⟩,⟨(R u72 Z382 72),(R (R (R u93 Z1497 93) u95 95) u125 125),(R u84 Z2692 84),Z3953⟩,⟨Z613,(R u98 Z1840 98),Z3109,Z4071⟩,⟨Z917,(R u98 Z2148 98),Z3517,Z917⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1296 18),(R (R Z2381 u112 112) u126 126),Z3826⟩,⟨(R u1 Z420 1),(R (R Z1630 u31 31) u64 64),(R (R (R Z2801 u86 86) u114 114) u126 126),(R Z3975 u79 79)⟩,⟨Z671,(R u98 Z1932 98),(R u62 (R u61 Z3186 61) 62),(R Z4103 u103 103)⟩,⟨(R u84 (R u82 Z997 82) 84),Z2198,Z3577,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1390 u95 95) u123 123),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3866⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 (R Z1729 u2 2) 34),(R Z2906 u119 119),(R Z4011 u57 57)⟩,⟨Z719,Z2011,Z3323,Z4122⟩,⟨Z1065,Z2224,Z3637,Z1065⟩⟩,⟨⟨(R u72 Z275 72),Z1426,(R (R Z2645 u119 119) u123 123),(R Z3931 u112 112)⟩,⟨Z541,(R (R Z1794 u97 97) u103 103),(R u62 Z2978 62),Z4036⟩,⟨Z789,Z2097,Z3452,Z4145⟩,⟨(R (R Z1155 u31 31) u55 55),Z2259,Z3704,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u84 Z1226 84),(R Z2328 u125 125),Z3786⟩,⟨(R u72 Z395 72),Z1512,Z2733,(R Z3958 u57 57)⟩,⟨Z618,Z1886,Z3114,(R Z4076 u57 57)⟩,⟨(R Z941 u20 20),(R u98 Z2158 98),Z3538,(R Z941 u20 20)⟩⟩,⟨⟨Z139,(R u18 Z1305 18),Z2448,Z3830⟩,⟨(R u1 Z426 1),Z1648,Z2872,(R Z3979 u79 79)⟩,⟨Z694,(R u98 Z1942 98),(R u62 Z3197 62),(R Z4108 u103 103)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2205,Z3587,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R u1 Z212 1),Z1395,(R u34 (R u18 Z2561 18) 34),Z3875⟩,⟨Z515,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2910 u119 119),Z4020⟩,⟨Z735,Z2019,Z3328,(R (R Z4128 u45 45) u53 53)⟩,⟨(R u18 Z1081 18),Z2230,Z3651,(R u18 Z1081 18)⟩⟩,⟨⟨Z314,Z1430,Z2653,(R Z3937 u57 57)⟩,⟨Z548,(R u34 Z1801 34),(R (R (R Z3016 u90 90) u114 114) u126 126),(R Z4041 u112 112)⟩,⟨(R u72 Z814 72),Z2109,Z3463,Z4154⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2271 u112 112),Z3721,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1260 u29 29) u57 57),(R u62 Z2343 62),Z3792⟩,⟨(R u72 Z403 72),(R u62 Z1516 62),(R (R Z2748 u119 119) u125 125),(R Z3964 u79 79)⟩,⟨(R u93 Z650 93),(R (R Z1901 u97 97) u103 103),(R Z3119 u123 123),(R Z4083 u45 45)⟩,⟨(R u84 Z951 84),Z2166,Z3543,(R u84 Z951 84)⟩⟩,⟨⟨(R u84 Z175 84),Z1349,(R (R Z2459 u47 47) u64 64),Z3849⟩,⟨(R u65 Z446 65),(R Z1656 u95 95),(R (R Z2881 u55 55) u64 64),Z3989⟩,⟨Z703,(R u98 Z1949 98),(R u127 Z3295 127),(R Z4112 u103 103)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2214,Z3616,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u65 Z226 65),Z1401,Z2604,(R Z3919 u79 79)⟩,⟨Z522,Z1763,Z2958,(R Z4025 u112 112)⟩,⟨(R (R Z750 u31 31) u47 47),(R u72 Z2056 72),Z3339,(R Z4133 u112 112)⟩,⟨(R u18 Z1089 18),Z2236,Z3670,(R u18 Z1089 18)⟩⟩,⟨⟨Z318,(R u84 Z1440 84),(R Z2671 u20 20),Z3943⟩,⟨(R Z560 u79 79),(R u34 Z1813 34),Z3086,Z4046⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z2119 34),Z3488,(R (R Z4159 u53 53) u57 57)⟩,⟨Z1186,Z2303,Z3758,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u84 Z1213 84),Z2315,Z3763⟩,⟨(R u72 Z332 72),(R u93 Z1490 93),Z2681,Z3950⟩,⟨Z598,(R u98 Z1836 98),(R (R Z3094 u59 59) u64 64),Z4068⟩,⟨(R u18 Z894 18),(R u34 Z2134 34),Z3496,(R u18 Z894 18)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1285 u81 81) u90 90),(R (R Z2376 u112 112) u126 126),Z3813⟩,⟨(R u1 Z411 1),Z1623,(R u62 Z2768 62),(R (R Z3971 u45 45) u79 79)⟩,⟨(R u93 Z663 93),(R u34 Z1917 34),(R u62 (R u61 Z3183 61) 62),Z4095⟩,⟨Z962,(R (R Z2195 u47 47) u59 59),Z3561,Z962⟩⟩,⟨⟨(R u84 Z187 84),Z1370,Z2525,Z3862⟩,⟨Z455,(R u34 (R u1 Z1669 1) 34),Z2897,Z4005⟩,⟨Z716,(R (R Z1982 u47 47) u55 55),Z3318,(R Z4119 u53 53)⟩,⟨(R (R Z1048 u29 29) u53 53),(R Z2221 u123 123),Z3632,(R (R Z1048 u29 29) u53 53)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1418 u20 20),Z2623,(R Z3928 u103 103)⟩,⟨Z530,Z1782,(R (R Z2964 u123 123) u125 125),(R Z4031 u57 57)⟩,⟨Z783,Z2091,Z3439,(R Z4139 u112 112)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2253,Z3688,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1217,(R Z2325 u125 125),Z3773⟩,⟨(R u72 Z383 72),(R (R u93 Z1498 93) u125 125),(R u84 Z2693 84),Z3955⟩,⟨Z615,Z1850,Z3110,Z4073⟩,⟨Z934,(R u98 Z2151 98),Z3524,Z934⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1297 18),(R u127 Z2420 127),Z3827⟩,⟨(R u1 Z421 1),(R (R Z1631 u31 31) u64 64),(R (R (R Z2804 u86 86) u114 114) u126 126),(R (R Z3976 u53 53) u79 79)⟩,⟨Z678,(R u98 Z1936 98),(R u62 (R u61 Z3187 61) 62),(R (R Z4104 u45 45) u103 103)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2200,Z3578,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3868⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1735 98),(R Z2907 u119 119),Z4013⟩,⟨Z720,Z2013,Z3324,(R (R Z4124 u45 45) u112 112)⟩,⟨(R u93 Z1069 93),Z2226,Z3639,(R u93 Z1069 93)⟩⟩,⟨⟨(R u72 Z288 72),Z1427,(R (R Z2646 u119 119) u123 123),Z3934⟩,⟨Z542,(R (R Z1795 u97 97) u103 103),(R Z2989 u57 57),(R Z4038 u103 103)⟩,⟨Z790,Z2102,Z3458,(R Z4147 u57 57)⟩,⟨(R Z1176 u95 95),Z2265,Z3706,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u84 (R u72 Z1227 72) 84),Z2329,Z3787⟩,⟨(R u72 Z400 72),(R u62 Z1513 62),Z2736,Z3959⟩,⟨Z619,Z1887,Z3116,Z4077⟩,⟨(R u84 Z948 84),(R u98 Z2160 98),Z3539,(R u84 Z948 84)⟩⟩,⟨⟨(R u72 Z172 72),(R u18 Z1306 18),Z2453,Z3831⟩,⟨(R u65 Z437 65),(R Z1653 u95 95),Z2875,Z3981⟩,⟨Z695,(R u98 Z1943 98),(R (R u62 Z3203 62) u64 64),(R (R Z4109 u53 53) u103 103)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2207,Z3613,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨(R u1 Z213 1),Z1397,Z2594,Z3878⟩,⟨Z518,Z1746,Z2946,(R Z4022 u103 103)⟩,⟨(R (R Z747 u31 31) u47 47),Z2025,Z3333,(R Z4129 u45 45)⟩,⟨(R u18 Z1083 18),Z2231,Z3661,(R u18 Z1083 18)⟩⟩,⟨⟨Z315,(R u84 Z1437 84),Z2655,Z3938⟩,⟨Z554,(R u34 Z1802 34),(R (R (R Z3017 u90 90) u114 114) u126 126),Z4042⟩,⟨Z815,(R Z2112 u97 97),Z3464,(R Z4155 u57 57)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2272 u112 112),Z3722,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u93 Z1273 93),Z2344,Z3793⟩,⟨(R u72 Z404 72),(R u93 Z1529 93),(R (R Z2750 u119 119) u125 125),(R Z3966 u79 79)⟩,⟨Z651,(R (R Z1904 u97 97) u103 103),(R Z3120 u123 123),(R Z4085 u112 112)⟩,⟨(R u84 Z952 84),Z2170,Z3545,(R u84 Z952 84)⟩⟩,⟨⟨Z176,(R (R Z1363 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3854⟩,⟨(R u65 Z447 65),(R Z1657 u95 95),(R (R Z2883 u55 55) u64 64),(R Z3993 u103 103)⟩,⟨Z704,(R u98 Z1950 98),(R u127 Z3297 127),(R Z4114 u45 45)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z2217 u123 123),Z3617,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u65 Z227 65),Z1404,(R (R Z2615 u55 55) u59 59),Z3922⟩,⟨Z524,Z1769,(R (R Z2959 u123 123) u125 125),Z4026⟩,⟨Z777,(R (R Z2058 u103 103) u112 112),Z3341,(R Z4135 u112 112)⟩,⟨(R u18 Z1094 18),Z2240,Z3680,(R u18 Z1094 18)⟩⟩,⟨⟨Z319,(R Z1443 u90 90),(R Z2673 u20 20),Z3944⟩,⟨(R Z564 u79 79),(R u98 Z1826 98),Z3087,(R Z4047 u57 57)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2125 34),Z3489,(R Z4160 u53 53)⟩,⟨Z1191,Z2306,Z3759,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u84 (R u72 Z1214 72) 84),Z2317,Z3764⟩,⟨(R (R Z352 u79 79) u103 103),(R (R (R u93 Z1495 93) u95 95) u125 125),(R u84 Z2682 84),(R Z3951 u45 45)⟩,⟨Z611,(R u98 Z1837 98),(R (R Z3096 u59 59) u64 64),(R Z4069 u45 45)⟩,⟨(R u18 Z896 18),(R u34 Z2137 34),Z3498,(R u18 Z896 18)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1290 18),(R (R Z2378 u112 112) u126 126),Z3816⟩,⟨(R u1 Z414 1),(R (R Z1628 u31 31) u64 64),(R Z2776 u53 53),(R (R Z3972 u79 79) u112 112)⟩,⟨(R u93 Z664 93),(R u34 Z1918 34),(R u62 (R u61 Z3184 61) 62),(R Z4097 u57 57)⟩,⟨Z963,(R (R Z2196 u47 47) u59 59),Z3572,Z963⟩⟩,⟨⟨Z194,Z1381,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3863⟩,⟨Z486,(R u34 Z1720 34),Z2898,(R Z4007 u53 53)⟩,⟨Z717,(R (R Z1983 u47 47) u55 55),Z3319,Z4120⟩,⟨(R u93 Z1063 93),(R Z2222 u123 123),Z3633,(R u93 Z1063 93)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1420 u20 20),(R (R Z2641 u119 119) u123 123),Z3929⟩,⟨Z531,Z1792,Z2965,Z4032⟩,⟨Z784,Z2093,Z3445,Z4141⟩,⟨(R (R Z1153 u31 31) u55 55),Z2257,Z3697,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u72 Z1218 72),(R Z2326 u125 125),Z3774⟩,⟨(R u72 Z388 72),(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z2694 u114 114),(R Z3956 u53 53)⟩,⟨Z616,Z1852,Z3111,(R Z4074 u53 53)⟩,⟨Z935,(R u98 Z2154 98),Z3525,Z935⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1299 18),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3828⟩,⟨(R u1 Z423 1),Z1645,(R (R (R Z2805 u86 86) u114 114) u126 126),(R Z3977 u79 79)⟩,⟨Z681,(R u98 Z1937 98),(R u62 Z3194 62),(R (R Z4105 u103 103) u112 112)⟩,⟨(R u84 (R u82 Z999 82) 84),Z2201,Z3579,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3873⟩,⟨Z512,(R u98 Z1736 98),(R Z2908 u119 119),Z4017⟩,⟨Z721,Z2014,Z3325,(R Z4125 u45 45)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2228,Z3641,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u84 Z1428 84),Z2647,(R Z3935 u53 53)⟩,⟨Z546,Z1799,Z2994,Z4039⟩,⟨Z793,Z2103,Z3460,Z4149⟩,⟨(R (R Z1177 u95 95) u119 119),Z2269,Z3716,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u72 Z1228 72),(R u62 Z2341 62),Z3789⟩,⟨(R u72 Z401 72),Z1514,Z2745,(R Z3961 u79 79)⟩,⟨Z620,Z1898,Z3117,(R Z4079 u103 103)⟩,⟨(R u84 Z949 84),(R u98 Z2161 98),Z3540,(R u84 Z949 84)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z1341,(R (R Z2456 u47 47) u64 64),Z3832⟩,⟨(R u65 Z440 65),(R Z1654 u95 95),Z2878,Z3983⟩,⟨Z700,(R u98 Z1944 98),(R u127 Z3251 127),(R Z4110 u103 103)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2209,Z3614,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u65 Z221 65),Z1398,Z2597,Z3881⟩,⟨Z519,Z1751,Z2947,Z4023⟩,⟨(R (R Z748 u31 31) u47 47),Z2028,Z3335,(R (R Z4130 u45 45) u57 57)⟩,⟨(R u18 Z1087 18),Z2233,Z3665,(R u18 Z1087 18)⟩⟩,⟨⟨Z316,(R u84 Z1438 84),Z2664,(R Z3940 u79 79)⟩,⟨Z558,(R u34 Z1810 34),Z3071,Z4044⟩,⟨(R u72 Z817 72),(R Z2114 u97 97),Z3465,Z4156⟩,⟨Z1182,(R Z2274 u112 112),Z3724,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u93 Z1274 93),(R u62 Z2345 62),Z3794⟩,⟨(R u72 Z405 72),(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R Z2752 u119 119) u125 125),(R Z3967 u79 79)⟩,⟨(R u93 Z652 93),Z1905,(R Z3121 u123 123),Z4087⟩,⟨(R u84 Z953 84),Z2174,Z3550,(R u84 Z953 84)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),(R (R Z1364 u31 31) u59 59),Z2488,Z3858⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2884 u55 55) u64 64),Z3995⟩,⟨Z705,Z1955,(R u127 Z3299 127),(R Z4115 u112 112)⟩,⟨(R u84 Z1021 84),Z2218,Z3618,(R u84 Z1021 84)⟩⟩,⟨⟨(R u65 Z231 65),Z1406,(R (R Z2616 u55 55) u59 59),Z3923⟩,⟨Z525,Z1770,(R (R Z2960 u123 123) u125 125),Z4028⟩,⟨Z778,Z2064,Z3388,(R (R Z4136 u53 53) u112 112)⟩,⟨Z1129,Z2241,Z3683,Z1129⟩⟩,⟨⟨Z320,(R u93 Z1478 93),Z2678,Z3946⟩,⟨Z565,(R u98 Z1827 98),Z3091,Z4048⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2126 34),Z3491,(R Z4162 u57 57)⟩,⟨Z1197,Z2307,Z3760,Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
