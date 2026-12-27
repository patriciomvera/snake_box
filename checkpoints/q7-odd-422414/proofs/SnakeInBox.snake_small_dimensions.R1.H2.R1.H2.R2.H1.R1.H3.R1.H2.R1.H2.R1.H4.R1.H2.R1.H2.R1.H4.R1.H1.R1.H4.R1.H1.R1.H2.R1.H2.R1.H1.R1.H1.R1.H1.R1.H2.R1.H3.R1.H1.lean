import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 95668115193886) (lf 548875) (lf 548875)) (lf 88521357598865) (lf 14027399367) (lf 62129722695729)) (node (node (lf 1171471) (lf 12483084346) (lf 1171471) (lf 1171471)) (lf 96218878664843) (lf 1712209) (lf 3178765)) (node (node (lf 14161207443) (lf 15705350250) (lf 14161207443) (lf 14161207443)) (lf 132503030849709) (lf 12617996332616565440534) (lf 3162443)) (node (lf 102815008776331) (lf 103916399648923) (lf 106390194929471084095537184) (lf 3359103))) (node (node (node (lf 4764917767) (lf 11678277678) (lf 4764917767) (lf 4764917767)) (lf 1417379) (lf 58829979607051) (lf 1666395641519816786)) (node (node (lf 113809185431691) (lf 983104) (lf 113809185431691) (lf 113809185431691)) (lf 7315234859) (lf 132505178595529) (lf 3440927)) (node (node (lf 47830836371463) (lf 983154) (lf 47830836371463) (lf 47830836371463)) (lf 11289920812058490978322) (lf 14564360392) (lf 3490135)) (node (lf 103914654638235) (lf 12685107381) (lf 57731273252903) (lf 113259361976336))) (node (node (node (lf 110511187370119) (lf 835619) (lf 110511187370119) (lf 110511187370119)) (lf 11342766215) (lf 6241755211) (lf 13872528070710125199448)) (node (node (lf 7600842263877932630150) (lf 13825261646) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1433647) (lf 102157552558725185994768402) (lf 3457327)) (node (lf 6789122479188201341064) (lf 12148170901) (lf 120410617757850) (lf 3309923)) (node (lf 10551960966121102983190) (lf 680003) (lf 132506789159081) (lf 102264782405656))) (node (node (node (lf 13624254603) (lf 11677728814) (lf 13624254603) (lf 13624254603)) (lf 11879653513) (lf 1695823) (lf 8657969217)) (node (node (lf 7674638256168252850316) (lf 15369715802) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 96768768655502) (lf 14832804051) (lf 3350935)) (node (lf 50029859659787) (lf 35737953443865) (lf 995415378645057692) (lf 3375473)) (node (lf 35736342749209) (lf 47834057990151) (lf 1941613) (lf 95667980976156)))) (node (node (node (node (lf 1335431) (lf 113260301500446) (lf 1335431) (lf 1335431)) (lf 88521156264080) (lf 14564335817) (lf 13577380161132188991536)) (node (node (lf 25840603766799) (lf 12483231802) (lf 25840603766799) (lf 25840603766799)) (lf 102816082649227) (lf 62127843434569) (lf 3162391)) (node (node (lf 7748434236364146507923) (lf 1876082) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 48934106603545) (lf 3440975)) (node (lf 120409073868939) (lf 103366643826858) (lf 106993846205060452603936802) (lf 3473791))) (node (node (node (lf 13355786375) (lf 1335360) (lf 13355786375) (lf 13355786375)) (lf 1876137) (lf 120410416455883) (lf 2007157)) (node (node (lf 96217938927759) (lf 786499) (lf 96217938927759) (lf 96217938927759)) (lf 7315365933) (lf 132505178546321) (lf 3178789)) (node (lf 10268893331) (lf 837768498751226002) (lf 51133398212635) (lf 3490139)) (node (lf 121508719730837) (lf 12685058205) (lf 1612345848116068390) (lf 9664503824))) (node (node (node (lf 900812294115631238) (lf 16107044899) (lf 900812294115631238) (lf 900812294115631238)) (lf 3825541159) (lf 7315529805) (lf 15906611389)) (node (node (lf 44533509398541) (lf 13825409102) (lf 44533509398541) (lf 44533509398541)) (lf 25841409253391) (lf 119860996235410) (lf 3277107)) (node (lf 7969822190145161576584) (lf 16443220149) (lf 53332555816989) (lf 3457383)) (node (lf 88521357615247) (lf 11953940565911115726914) (lf 1925227) (lf 10201251864))) (node (node (node (lf 11476885643) (lf 128654538260526) (lf 11476885643) (lf 11476885643)) (lf 8560118009301034123400) (lf 12322848423588720623686) (lf 3195139)) (node (node (lf 1812111379) (lf 14630666330) (lf 1812111379) (lf 1812111379)) (lf 62125695688749) (lf 16443449557) (lf 3473729)) (node (lf 85232590957988797898440714) (lf 11511308765289616048152) (lf 6510338079) (lf 3391859)) (node (lf 53330676293663) (lf 98531217785703672605851654) (lf 13429734148748914294828) (lf 10469687324)))) (node (node (node (node (lf 89070240874630) (lf 10604027934) (lf 89070240874630) (lf 89070240874630)) (lf 417827) (lf 8560262142083443769480) (lf 132506990739664)) (node (node (lf 43432789794827) (lf 14630469696) (lf 43432789794827) (lf 43432789794827)) (lf 6862972516324592599178) (lf 62128917192781) (lf 3490073)) (node (node (lf 99516339658901) (lf 16107044966) (lf 99516339658901) (lf 99516339658901)) (lf 1080961229026328720) (lf 66526426882121) (lf 3244369)) (node (lf 8043618172539944263818) (lf 1548349) (lf 860261) (lf 85771570872336))) (node (node (node (lf 11208417415) (lf 704547) (lf 11208417415) (lf 11208417415)) (lf 1026919682631073954) (lf 129207314800843) (lf 13724904574675183108148)) (node (node (lf 113810124955787) (lf 16107044931) (lf 113810124955787) (lf 113810124955787)) (lf 15906218155) (lf 50033618231379) (lf 3309861)) (node (lf 10671546515) (lf 7852171315) (lf 12765570287405265141786) (lf 3293533)) (node (lf 8117414157133615939724) (lf 35738222010401) (lf 62129454243913) (lf 131951059927056))) (node (node (node (lf 1812062219) (lf 983075) (lf 1812062219) (lf 1812062219)) (lf 7046832169) (lf 14832738507) (lf 15839494332)) (node (node (lf 79724190736521) (lf 1876054) (lf 79724190736521) (lf 79724190736521)) (lf 1360112928808026126) (lf 5973385299) (lf 3277113)) (node (lf 17044376608779) (lf 12013854871) (lf 12839366271999003951132) (lf 3359083)) (node (lf 87971601793166) (lf 1745101) (lf 1630362445917470762) (lf 10201382936))) (node (node (node (lf 9887797121270329483274) (lf 12482773050) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 32438747488267) (lf 114912858300615) (lf 3326211)) (node (node (lf 3422773267) (lf 835680) (lf 3422773267) (lf 3422773267)) (lf 62126769446959) (lf 48934106587159) (lf 3178821)) (node (lf 120407194837147) (lf 33539064487979) (lf 6376054863) (lf 3342709)) (node (lf 53328528777233) (lf 1646665) (lf 15906726093) (lf 15369207836)))) (node (node (node (node (lf 1543626759) (lf 131951999451166) (lf 1543626759) (lf 1543626759)) (lf 1466531) (lf 58829979623499) (lf 132506722107568)) (node (node (lf 43433863667727) (lf 835648) (lf 43433863667727) (lf 43433863667727)) (lf 1417261) (lf 62128917192721) (lf 3391773)) (node (node (lf 17044108140563) (lf 15704408170) (lf 17044108140563) (lf 17044108140563)) (lf 63225878454323) (lf 53332287332377) (lf 3342675)) (node (lf 51131384569877) (lf 35738221977629) (lf 1908965) (lf 95667175669776))) (node (node (node (lf 9740205152083657170950) (lf 786467) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 10846892702916925472774) (lf 981897982156300426) (lf 66528306077785)) (node (node (lf 113811198697607) (lf 119860592590926) (lf 113811198697607) (lf 113811198697607)) (lf 12684992653) (lf 63228026216531) (lf 3309867)) (node (lf 48930482233367) (lf 4094074901) (lf 120410684874907) (lf 3440993)) (node (lf 18144022454295) (lf 11806492703664571285536) (lf 66528037642313) (lf 86871619387416))) (node (node (node (lf 5033385995) (lf 11677491246) (lf 5033385995) (lf 5033385995)) (lf 12416524455) (lf 15906513101) (lf 8658034801)) (node (node (lf 114910844690577) (lf 933974) (lf 114910844690577) (lf 114910844690577)) (lf 96218744414351) (lf 7852466261) (lf 3506491)) (node (lf 50031738724379) (lf 101167016493206) (lf 121510733389981) (lf 3244397)) (node (lf 18144022470673) (lf 1630279) (lf 129758144512202) (lf 10201530392))) (node (node (node (lf 112710479126669) (lf 119859250413626) (lf 112710479126669) (lf 112710479126669)) (lf 90067113590792198824411146) (lf 936862535504150670) (lf 3514795)) (node (node (lf 12013707411) (lf 983136) (lf 12013707411) (lf 12013707411)) (lf 35737416572945) (lf 12617996333166656897094) (lf 3342661)) (node (lf 120407060603019) (lf 1414163272303001626) (lf 53332555800609) (lf 3449251)) (node (lf 53330676293657) (lf 5973352521) (lf 132507057627309) (lf 10469916700))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 102265185058846) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521223381137) (lf 14564270279) (lf 62129722499121)) (node (node (lf 25839664226315) (lf 128655343566906) (lf 25839664226315) (lf 25839664226315)) (lf 129204361732267) (lf 53331750412365) (lf 3162383)) (node (node (lf 12013756563) (lf 16107044965) (lf 12013756563) (lf 12013756563)) (lf 97318524493969) (lf 1777753) (lf 3244363)) (node (lf 120407194820747) (lf 103916399583387) (lf 106390194929471084095471648) (lf 3383707))) (node (node (node (lf 4765048839) (lf 12482723875) (lf 4765048839) (lf 4765048839)) (lf 1482915) (lf 99739700883462732043010058) (lf 1666395641519816754)) (node (node (lf 87420906365063) (lf 13825065027) (lf 87420906365063) (lf 87420906365063)) (lf 4094042157) (lf 114912858284177) (lf 3473695)) (node (lf 10256524826167014998022) (lf 12550840499) (lf 1794139) (lf 3539287)) (node (lf 121506840682651) (lf 103916399599773) (lf 56631493189671) (lf 9664380944))) (node (node (node (lf 92919001391241) (lf 1335398) (lf 92919001391241) (lf 92919001391241)) (lf 11745419399) (lf 7315497035) (lf 13872528070710125199416)) (node (node (lf 7600842271574514024582) (lf 128656685744206) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 26941189349415) (lf 102158438020455122562727954) (lf 3506479)) (node (lf 7969714099905612644488) (lf 16443154611) (lf 1810525) (lf 3342691)) (node (lf 10551960966121102983182) (lf 811075) (lf 131957033566408) (lf 10201071640))) (node (node (node (lf 10403045515) (lf 11677769774) (lf 10403045515) (lf 10403045515)) (lf 15637815465) (lf 44535523139655) (lf 8657838145)) (node (node (lf 7674638256168252850312) (lf 14630568026) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 96218677297294) (lf 16443416787) (lf 3375425)) (node (lf 50031738740763) (lf 66524816023593) (lf 6510338139) (lf 3457393)) (node (lf 53328528793625) (lf 56630151012359) (lf 62129722712141) (lf 102265050841116)))) (node (node (node (node (lf 1204363) (lf 10603905054) (lf 1204363) (lf 1204363)) (lf 1335331) (lf 15638077641) (lf 13577380161132188794928)) (node (node (lf 43432789811215) (lf 548928) (lf 43432789811215) (lf 43432789811215)) (lf 129205167055019) (lf 62128917192783) (lf 3211543)) (node (node (lf 46732801187861) (lf 983141) (lf 46732801187861) (lf 46732801187861)) (lf 132503030800529) (lf 53332287348809) (lf 3457359)) (node (lf 6862900449933387776138) (lf 103366643826842) (lf 106994141352965631956762658) (lf 3506559))) (node (node (node (lf 10134610055) (lf 1335363) (lf 10134610055) (lf 10134610055)) (lf 1482925) (lf 129206509478091) (lf 66528306159701)) (node (node (lf 113810124972175) (lf 1876035) (lf 113810124972175) (lf 113810124972175)) (lf 11879686315) (lf 941365585509941392) (lf 3195173)) (node (lf 87421443301511) (lf 1482805) (lf 12765570287955625001034) (lf 3539291)) (node (lf 6936696433977169445004) (lf 12684992669) (lf 1612345298024710182) (lf 15369109520))) (node (node (node (lf 900812294652502150) (lf 16107462768) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046766631) (lf 5436448781) (lf 16376496348)) (node (node (lf 82209907429036952849072140) (lf 14630469718) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1360113478899417126) (lf 14228807826) (lf 3309875)) (node (lf 7969822190145161560200) (lf 9002857885867424759956) (lf 53332555767837) (lf 3178857)) (node (lf 720663361889681550) (lf 1679561) (lf 59930564976683) (lf 119856968712216))) (node (node (node (lf 13624369291) (lf 131953073193006) (lf 13624369291) (lf 13624369291)) (lf 1400875) (lf 12322848423588720623630) (lf 3227907)) (node (node (lf 1812127763) (lf 14630715482) (lf 1812127763) (lf 1812127763)) (lf 35737416622121) (lf 14564368533) (lf 3506497)) (node (lf 87421711769747) (lf 12416622745) (lf 6376087639) (lf 3424627)) (node (lf 35736342732825) (lf 98531217821732469624815622) (lf 16175177963) (lf 119857237147676)))) (node (node (node (node (lf 1105927) (lf 15369224222) (lf 1105927) (lf 1105927)) (lf 811043) (lf 1663051) (lf 132506990739632)) (node (node (lf 43433863536651) (lf 786496) (lf 43433863536651) (lf 43433863536651)) (lf 8633913991695816810658) (lf 53331750395921) (lf 3522841)) (node (node (lf 117108525703317) (lf 933990) (lf 117108525703317) (lf 117108525703317)) (lf 1080961229026295952) (lf 48934106505241) (lf 3342673)) (node (lf 8043618171440365453450) (lf 35738222026805) (lf 893029) (lf 86871082516496))) (node (node (node (lf 13355901063) (lf 1335382) (lf 13355901063) (lf 13355901063)) (lf 1368103) (lf 120410416439435) (lf 13724918087123332661300)) (node (node (lf 113811198697611) (lf 933955) (lf 113811198697611) (lf 113811198697611)) (lf 12685025453) (lf 63227757764691) (lf 3326245)) (node (lf 10671546503) (lf 4094107701) (lf 121510733439179) (lf 3318163)) (node (lf 8117414155484147122316) (lf 35738221944865) (lf 62129454243881) (lf 9664610320))) (node (node (node (lf 2885804043) (lf 1335416) (lf 2885804043) (lf 2885804043)) (lf 3825541129) (lf 15906480331) (lf 134156258083004)) (node (node (lf 88520417992841) (lf 835670) (lf 88520417992841) (lf 88520417992841)) (lf 97318524510375) (lf 6241820755) (lf 3359035)) (node (lf 32437673631771) (lf 1466535) (lf 14832853205) (lf 3391851)) (node (lf 87971601760398) (lf 1876173) (lf 1630362445917274154) (lf 128653061865496))) (node (node (node (lf 86321394720907) (lf 12482797626) (lf 86321394720907) (lf 86321394720907)) (lf 58827831894059) (lf 114912858300559) (lf 3350935)) (node (node (lf 5570256915) (lf 15704342624) (lf 5570256915) (lf 5570256915)) (lf 62125695688721) (lf 48934106488855) (lf 3195205)) (node (lf 102814874558611) (lf 33539064422427) (lf 6376054815) (lf 3252619)) (node (lf 53330676293661) (lf 5436416071) (lf 15906726061) (lf 10469818396)))) (node (node (node (node (lf 2617368583) (lf 10604134430) (lf 2617368583) (lf 2617368583)) (lf 1859747) (lf 58829979639883) (lf 64329148555347)) (node (node (lf 81605370723237347941498886) (lf 15704342592) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 3288703019) (lf 101553901283135817486237712) (lf 3490077)) (node (node (lf 17044108140551) (lf 15704457322) (lf 17044108140551) (lf 17044108140551)) (lf 63225475784723) (lf 66526963769417) (lf 3359063)) (node (lf 85837127663781805736280084) (lf 35738221912093) (lf 1941733) (lf 102264245534736))) (node (node (node (lf 84122371432583) (lf 1335392) (lf 84122371432583) (lf 84122371432583)) (lf 10847144904496058220550) (lf 1053955576194228362) (lf 66528306077753)) (node (node (lf 113811198828687) (lf 13825212494) (lf 113811198828687) (lf 113811198828687)) (lf 15906349229) (lf 50033618214931) (lf 3326251)) (node (lf 84628054252200188107210772) (lf 7852236853) (lf 120960977617098) (lf 3490145)) (node (lf 18144022454287) (lf 11806492703664302850080) (lf 66528037642281) (lf 10200834072))) (node (node (node (lf 5033517067) (lf 113261375242286) (lf 5033517067) (lf 5033517067)) (lf 11342766217) (lf 15906611405) (lf 8658034785)) (node (node (lf 6493974569610265067656) (lf 983126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 792729753094504590) (lf 5973385237) (lf 3522875)) (node (lf 32437673615379) (lf 1515577) (lf 14832853149) (lf 3309933)) (node (lf 35736342749213) (lf 56630151028807) (lf 129758144512170) (lf 86871887822876))) (node (node (node (lf 112711552966797) (lf 12483035194) (lf 112711552966797) (lf 112711552966797)) (lf 90068884478223274941366282) (lf 114363102478478) (lf 3547567)) (node (node (lf 14161191059) (lf 835685) (lf 14161191059) (lf 14161191059)) (lf 62126769446953) (lf 103366625961301253300994070) (lf 3162439)) (node (lf 120409073885339) (lf 1414163272302936090) (lf 53332555735073) (lf 3187075)) (node (lf 53330676293649) (lf 7047094345) (lf 8855504637150434525356) (lf 10469965852))))) (node (node (node (node (node (lf 1138823) (lf 10603724830) (lf 1138823) (lf 1138823)) (lf 88521290514584) (lf 15638012103) (lf 62129454063665)) (node (node (lf 17043571204103) (lf 131953878499386) (lf 17043571204103) (lf 17043571204103)) (lf 102815948431499) (lf 62127843434573) (lf 3244303)) (node (node (lf 14161240211) (lf 16108003440) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 53332287348821) (lf 3342667)) (node (lf 120409073901723) (lf 102816351084699) (lf 106390194929471083827036192) (lf 3408255))) (node (node (node (lf 9597689991) (lf 12483584058) (lf 9597689991) (lf 9597689991)) (lf 1417385) (lf 99740291179273090748661770) (lf 1666395641519685682)) (node (node (lf 96216999387271) (lf 704579) (lf 96216999387271) (lf 96216999387271)) (lf 3288702989) (lf 132505178595473) (lf 3490079)) (node (lf 10256777027746147745798) (lf 12148170899) (lf 51133398278219) (lf 3359067)) (node (lf 121508719730843) (lf 12685107373) (lf 1612345848116297798) (lf 119856431841296))) (node (node (node (lf 110511187435657) (lf 15704342563) (lf 110511187435657) (lf 110511187435657)) (lf 783718705347707014) (lf 5167996941) (lf 13872528070710125068344)) (node (node (lf 1187857) (lf 131955220676686) (lf 1187857) (lf 1187857)) (lf 26941189349391) (lf 120410819158163) (lf 3522863)) (node (lf 7969822190145161576596) (lf 12685090997) (lf 53332555817045) (lf 3408231)) (node (lf 10551960966121102950414) (lf 630857) (lf 131957033566376) (lf 10201096216))) (node (node (node (lf 11476787339) (lf 15369355310) (lf 11476787339) (lf 11476787339)) (lf 15637881001) (lf 44535523106831) (lf 3162371)) (node (node (lf 7674638256168252833928) (lf 128657491050586) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 14295916693) (lf 3408193)) (node (lf 50031738707987) (lf 66524816023577) (lf 6510338135) (lf 3482023)) (node (lf 35736342749201) (lf 56630687883271) (lf 62129722712109) (lf 10469507100)))) (node (node (node (node (lf 1335435) (lf 119857371365406) (lf 1335435) (lf 1335435)) (lf 319523) (lf 15638143177) (lf 13577380161131920359472)) (node (node (lf 43433863553039) (lf 13825065024) (lf 43433863553039) (lf 43433863553039)) (lf 129204361715851) (lf 53331750412305) (lf 3277079)) (node (node (lf 86321931657363) (lf 1876088) (lf 86321931657363) (lf 86321931657363)) (lf 797232803100295312) (lf 66526963769431) (lf 3490127)) (node (lf 8043492070650799079562) (lf 103366643761306) (lf 15302680738) (lf 3539327))) (node (node (node (lf 11208351879) (lf 13825064995) (lf 11208351879) (lf 11208351879)) (lf 1876141) (lf 129207314784459) (lf 66528306159669)) (node (node (lf 113811198713999) (lf 835651) (lf 113811198713999) (lf 113811198713999)) (lf 12684992683) (lf 1080978823225868432) (lf 3227941)) (node (lf 10671562903) (lf 3825639475) (lf 12765570287955625000986) (lf 3178845)) (node (lf 8117288054694580748428) (lf 851282596235411612) (lf 1908841) (lf 9664512016))) (node (node (node (lf 1138699) (lf 933923) (lf 1138699) (lf 1138699)) (lf 3825606697) (lf 7315628109) (lf 16376496316)) (node (node (lf 82209907429036952849072136) (lf 786518) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1360113478899417102) (lf 14631461010) (lf 3326259)) (node (lf 1269787) (lf 1515699) (lf 53332555702301) (lf 3211625)) (node (lf 720663361889681550) (lf 1745097) (lf 58830516477995) (lf 10201333784))) (node (node (node (lf 13624500363) (lf 11677876270) (lf 13624500363) (lf 13624500363)) (lf 58827026571307) (lf 12322848423588720590862) (lf 3260675)) (node (node (lf 3422740499) (lf 827488) (lf 3422740499) (lf 3422740499)) (lf 62125695688745) (lf 16443482325) (lf 3522881)) (node (lf 87421711769739) (lf 12416524441) (lf 6376087631) (lf 3506547)) (node (lf 53328528777241) (lf 113812943986823) (lf 132507057873101) (lf 10469769244)))) (node (node (node (node (lf 1006706695) (lf 10604036126) (lf 1006706695) (lf 1006706695)) (lf 1368227) (lf 50033081294923) (lf 1085497268139327664)) (node (node (lf 25840603750407) (lf 827456) (lf 25840603750407) (lf 25840603750407)) (lf 8633859947400709554314) (lf 62128917192777) (lf 3244315)) (node (node (lf 954862087519248530) (lf 983142) (lf 954862087519248530) (lf 954862087519248530)) (lf 1080961228892078224) (lf 66526426882073) (lf 3162451)) (node (lf 8043618172539877081226) (lf 35738222026797) (lf 958565) (lf 9663963152))) (node (node (node (lf 13356032135) (lf 14630469667) (lf 13356032135) (lf 13356032135)) (lf 56628003282983) (lf 129206509461643) (lf 16443416757)) (node (node (lf 96217938911367) (lf 983107) (lf 96217938911367) (lf 96217938911367)) (lf 11879686285) (lf 63228026200147) (lf 3162407)) (node (lf 711652314142883974) (lf 3825639445) (lf 121510733439131) (lf 3375457)) (node (lf 8117414157133615890572) (lf 35737953509409) (lf 66527500755017) (lf 9664659472))) (node (node (node (lf 5033287691) (lf 102266258800686) (lf 5033287691) (lf 5033287691)) (lf 7046897705) (lf 13758980237) (lf 1056863)) (node (node (lf 114909770817679) (lf 15704342614) (lf 114909770817679) (lf 114909770817679)) (lf 97318524510351) (lf 7852433491) (lf 3391803)) (node (lf 50029859676187) (lf 1466519) (lf 121510733455517) (lf 3457387)) (node (lf 87421510402190) (lf 1876181) (lf 1630361895557480490) (lf 131951596797976))) (node (node (node (lf 112711552835723) (lf 113262180548666) (lf 112711552835723) (lf 112711552835723)) (lf 58827026554891) (lf 113813078204559) (lf 3416479)) (node (node (lf 5570453523) (lf 16107044960) (lf 5570453523) (lf 5570453523)) (lf 35737416605713) (lf 52232641470535) (lf 3227973)) (node (lf 120407060603027) (lf 32439015923739) (lf 6375989279) (lf 3375481)) (node (lf 35736342700049) (lf 5973286983) (lf 16175177933) (lf 128653330300956)))) (node (node (node (node (lf 4764852231) (lf 10604183582) (lf 4764852231) (lf 4764852231)) (lf 10773348927599370633250) (lf 50033081278475) (lf 64329148555315)) (node (node (lf 87420906365067) (lf 16107044928) (lf 87420906365067) (lf 87420906365067)) (lf 4094009387) (lf 132505178595533) (lf 3359007)) (node (node (lf 47830836387863) (lf 16107061360) (lf 47830836387863) (lf 47830836387863)) (lf 63225878437907) (lf 53332287234073) (lf 3408215)) (node (lf 85837127663781805736280076) (lf 11658617006051033448476) (lf 2007269) (lf 9664200720))) (node (node (node (lf 92918464454791) (lf 1876003) (lf 92918464454791) (lf 92918464454791)) (lf 11745435815) (lf 1053962173263995018) (lf 66528305946681)) (node (node (lf 6420178585566483398790) (lf 13825253454) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906218125) (lf 63227757748243) (lf 3359023)) (node (lf 84628054252200188107210760) (lf 12416622771) (lf 120960977617050) (lf 3514795)) (node (lf 18144022421519) (lf 581699) (lf 108807456308923179341512744) (lf 10939990040))) (node (node (node (lf 10403029131) (lf 11677646894) (lf 10403029131) (lf 10403029131)) (lf 15637749927) (lf 15906480269) (lf 8658034753)) (node (node (lf 7674566190327676371080) (lf 14630518874) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 96768768688294) (lf 7852499029) (lf 3277117)) (node (lf 50029859659795) (lf 35737953542169) (lf 14832803997) (lf 3342701)) (node (lf 53328528793629) (lf 56630687899719) (lf 129758144315562) (lf 10469269532))) (node (node (node (lf 918828891648401546) (lf 12483076154) (lf 918828891648401546) (lf 918828891648401546)) (lf 90068884532266470469812234) (lf 114363102445710) (lf 3383707)) (node (node (lf 10403111059) (lf 1876070) (lf 10403111059) (lf 10403111059)) (lf 62126769446929) (lf 12617996333166656897046) (lf 3211591)) (node (lf 102815008776339) (lf 1414162721943142426) (lf 53332287299617) (lf 3219847)) (node (lf 88521357631641) (lf 7047159881) (lf 1974385) (lf 10603487262))))) (node (node (node (node (node (lf 1204359) (lf 10603749406) (lf 1204359) (lf 1204359)) (lf 88521290514576) (lf 13490512009) (lf 13577380161132188991568)) (node (node (lf 43431850270727) (lf 12483182650) (lf 43431850270727) (lf 43431850270727)) (lf 129205167038635) (lf 53331750412361) (lf 3490065)) (node (node (lf 14161436819) (lf 933989) (lf 14161436819) (lf 14161436819)) (lf 132503030849681) (lf 66526426882133) (lf 3359055)) (node (lf 120409073868947) (lf 846779546229620890) (lf 63229100089443) (lf 3441023))) (node (node (node (lf 11208302727) (lf 524323) (lf 11208302727) (lf 11208302727)) (lf 1482921) (lf 99740291233316286277107722) (lf 1666395090623021106)) (node (node (lf 113809185431687) (lf 14630469699) (lf 113809185431687) (lf 113809185431687)) (lf 7315267629) (lf 132505178579089) (lf 3522847)) (node (lf 87421443301523) (lf 12550824083) (lf 51133398278171) (lf 3391835)) (node (lf 121508719763613) (lf 12685107357) (lf 1612345848116297766) (lf 9664462864))) (node (node (node (lf 110512261177481) (lf 15704809578) (lf 110512261177481) (lf 110512261177481)) (lf 1384489) (lf 6241787981) (lf 13872528070709319761976)) (node (node (lf 44533509398543) (lf 13825359950) (lf 44533509398543) (lf 44533509398543)) (lf 26941189316623) (lf 14631469267) (lf 3162419)) (node (lf 7969822186296669536392) (lf 16443187381) (lf 53332555817037) (lf 3424615)) (node (lf 10551960965571011592206) (lf 696393) (lf 128108407095464) (lf 113259898847256))) (node (node (node (lf 13624270987) (lf 11677777966) (lf 13624270987) (lf 13624270987)) (lf 15637749897) (lf 43435743043599) (lf 3187075)) (node (node (lf 1204243) (lf 131956025983066) (lf 1204243) (lf 1204243)) (lf 35737416622125) (lf 14832836821) (lf 3440961)) (node (lf 50031738707979) (lf 11511056563710483300376) (lf 6510338127) (lf 3506545)) (node (lf 53328528793617) (lf 98530627489893313900199942) (lf 13429720636300764741676) (lf 113260167282716)))) (node (node (node (node (lf 1335443) (lf 10603986974) (lf 1335443) (lf 1335443)) (lf 352291) (lf 14564270217) (lf 132507057660081)) (node (node (lf 25840603750411) (lf 704576) (lf 25840603750411) (lf 25840603750411)) (lf 129205167022219) (lf 62127843434513) (lf 3293463)) (node (node (lf 99516071190675) (lf 15704342630) (lf 99516071190675) (lf 99516071190675)) (lf 1080961229026328744) (lf 53332287348761) (lf 3178833)) (node (lf 8043618172539944263826) (lf 102816283967642) (lf 827491) (lf 83572547584016))) (node (node (node (lf 13355835527) (lf 13825761358) (lf 13355835527) (lf 13355835527)) (lf 1876149) (lf 120410282221707) (lf 66528305913909)) (node (node (lf 96217938911371) (lf 15704342595) (lf 96217938911371) (lf 96217938911371)) (lf 11611234445) (lf 1728595) (lf 3260709)) (node (lf 10268893319) (lf 4094074931) (lf 12765570287955624935450) (lf 3244381)) (node (lf 8117414157133615939732) (lf 35738222010417) (lf 66528037642343) (lf 128652524994576))) (node (node (node (lf 2885787659) (lf 1335410) (lf 2885787659) (lf 2885787659)) (lf 3288670217) (lf 14027432139) (lf 16376365244)) (node (node (lf 82209907429036952849055752) (lf 827478) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1360113478899384334) (lf 1744981) (lf 3211577)) (node (lf 17044376608787) (lf 1515687) (lf 12839352759550854397980) (lf 3342697)) (node (lf 87971601793174) (lf 1876169) (lf 1630362445917470794) (lf 10201374744))) (node (node (node (lf 42333143965709) (lf 11677925422) (lf 42333143965709) (lf 42333143965709)) (lf 58827831877675) (lf 12322848423038629232654) (lf 3293443)) (node (node (lf 5570224147) (lf 1876064) (lf 5570224147) (lf 5570224147)) (lf 35737416622097) (lf 16443416725) (lf 3547567)) (node (lf 102815008792731) (lf 1531963) (lf 6376087583) (lf 3309941)) (node (lf 35736342732817) (lf 13423403142) (lf 132507057873069) (lf 10469810204)))) (node (node (node (node (lf 2617319431) (lf 128653464518686) (lf 2617319431) (lf 2617319431)) (lf 1400995) (lf 58829174317131) (lf 132506990543024)) (node (node (lf 43432789794823) (lf 1876032) (lf 43432789794823) (lf 43432789794823)) (lf 8633913990596238000266) (lf 53331750363153) (lf 3375389)) (node (node (lf 1237015) (lf 131957099724906) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 66526963769429) (lf 3277139)) (node (lf 1286173) (lf 35738222026781) (lf 1876195) (lf 10939924496))) (node (node (node (lf 7305658333200028598407) (lf 14631067738) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628003266567) (lf 129207314768011) (lf 134705476960436)) (node (node (lf 113810124955783) (lf 13825130574) (lf 113810124955783) (lf 113810124955783)) (lf 15906250925) (lf 63227623530515) (lf 3211559)) (node (lf 1253401) (lf 7852204085) (lf 121510733373595) (lf 3408225)) (node (lf 1302559) (lf 11806492703664571351072) (lf 66527500754985) (lf 85772107743256))) (node (node (node (lf 2885902347) (lf 11677466670) (lf 2885902347) (lf 2885902347)) (lf 11879653543) (lf 14832771277) (lf 25636634718)) (node (node (lf 114910844559501) (lf 16107044950) (lf 114910844559501) (lf 114910844559501)) (lf 97318524477583) (lf 6241853525) (lf 3473723)) (node (lf 32437539397643) (lf 1368215) (lf 14832853197) (lf 3178861)) (node (lf 1318945) (lf 125358554317000) (lf 130307900137643) (lf 10201481240))) (node (node (node (lf 95118293082253) (lf 12482953274) (lf 95118293082253) (lf 95118293082253)) (lf 58827831861259) (lf 114363102478534) (lf 3482023)) (node (node (lf 10403094675) (lf 933984) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 47834326425623) (lf 3293509)) (node (lf 102814874558603) (lf 1414163272303001642) (lf 53332555800657) (lf 3424633)) (node (lf 53328528744465) (lf 7047028807) (lf 16175177901) (lf 131951865233436)))) (node (node (node (node (lf 2617434119) (lf 11677319203) (lf 2617434119) (lf 2617434119)) (lf 1384611) (lf 58829174300683) (lf 63228563054643)) (node (node (lf 96216999387275) (lf 933952) (lf 96216999387275) (lf 96216999387275)) (lf 3020251149) (lf 114912858316945) (lf 3408159)) (node (node (lf 47830836371475) (lf 16107110512) (lf 47830836371475) (lf 47830836371475)) (lf 11289668610479358230546) (lf 66526963769369) (lf 3424599)) (node (lf 85837127663781805736230924) (lf 103916399665309) (lf 57731273482279) (lf 9664225296))) (node (node (node (lf 92919001325703) (lf 1335397) (lf 92919001325703) (lf 92919001325703)) (lf 96218610196615) (lf 5436448843) (lf 66527500640313)) (node (node (lf 7600770206283894702214) (lf 15369617486) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8707709976289488486540) (lf 63228026183699) (lf 3408175)) (node (lf 119307280490633) (lf 12685058227) (lf 120960977551514) (lf 3539297)) (node (lf 17044242358287) (lf 614467) (lf 108807751488355205353373736) (lf 95667712540696))) (node (node (node (lf 11476770955) (lf 119858445107246) (lf 11476770955) (lf 11476770955)) (lf 12416589993) (lf 8707854109071898132620) (lf 8657969249)) (node (node (lf 7674638247921714299016) (lf 14630559834) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 96768768688270) (lf 14564368595) (lf 3309885)) (node (lf 32437673615371) (lf 66524816023605) (lf 14832738461) (lf 3285391)) (node (lf 18144022437905) (lf 56630687948871) (lf 129207784521898) (lf 10940022812))) (node (node (node (lf 918828892453707914) (lf 15369453626) (lf 918828892453707914) (lf 918828892453707914)) (lf 102816082665643) (lf 113813011087502) (lf 3293449)) (node (node (lf 12013723795) (lf 15704342629) (lf 12013723795) (lf 12013723795)) (lf 97318524526737) (lf 12617996333166656798742) (lf 3342663)) (node (lf 120407194820755) (lf 103916399648939) (lf 106390194929471084095537232) (lf 3416479)) (node (lf 88521357631633) (lf 5973286921) (lf 62129722695761) (lf 10940039198))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215a491c5930bcd 0x1e72492c2f305fa 0x2496492879905e2 0x249e245856708d1) (w 0x24a61de83c30b49 0x24ae10682130b4d 0x24b623f840108f5 0x1a72497c9250c19)) (q (w 0x24c6371869d8f06 0x24ce47885af11f1 0x1b8a49ac51f0fa1 0x24c41dc49378f06) (w 0x23d428f87d49273 0x58c0e0493b923e 0x22242b181e9127b 0xe2a49fc8eb103a))) (q (q (w 0x127c23d494181fa 0x1bb633d86ec9287 0x24d648a893511e1 0x1b9c3bbc7790eed) (w 0x251e0b1887a928b 0x1ce24a4c7830d79 0x15a42c2494b8ef2 0x16bc320494d83d2)) (q (w 0x1a7634e8734929f 0x254633e87810cad 0x1e024a9c7830e69 0x195c39a89558f06) (w 0x1b4a4acc58512af 0x12643d6495b8f06 0x12643c9495d9222 0x1ccc358495f9032)))) (q (q (q (w 0xf244b0c21d0dee 0x259633b874892c7 0x25543ba49678b56 0x253c4b4c65712ab) (w 0x25b649b86bc92d7 0x1d824b7c4310a75 0x25ce3c089718f06 0x25d624f84a307ad)) (q (w 0x1d624bbc67b0d4d 0x179c35689798ee6 0x25e437a497b843a 0x1a1a2f3c3c90bce) (w 0xa2c17146878e7a 0x25f64a4876092f3 0x1fda4bfc2f10775 0x195a4c0c8e70a92))) (q (q (w 0x19ec3c649838f16 0x1a8a353c6a70cae 0x11fa4c2c6c10eca 0xe5c3fb498787b2) (w 0x262e1ec847c9313 0x232a4c6c12b03a5 0x23724c7c5630aca 0x26464c788cd0ad6)) (q (w 0x7a44c9c1630385 0x24be2d7892e932b 0x200c4cbc2730599 0x7943d349999002) (w 0x14344ac499b83d2 0x267643b887b1112 0x1f242a481fd0fd1 0x160c286851f1196))))) (q (q (q (q (w 0x18324cfc1d70b0a 0xeec2c289a18c7e 0x268e37187350ec2 0x1aa4363c77b0d8d) (w 0x171a4d2c21d0642 0xac432649a7880a 0x256c37149a9855a 0x26ae2f5861092b7)) (q (w 0x1fac3f384310fe9 0x26be2f585d8935b 0x24c61dc89310389 0xe2a4d8c3a710e1) (w 0x4b40e749b3874e 0x26de05d81d0936b 0x2bc4dcc8330021 0x26f61b681409377))) (q (q (w 0x1bac4dfc73d0e75 0x1c2e3b2870a9383 0x1b0c386c73d0e19 0x1c963c187248d87) (w 0x19e436c49c38e6a 0x27163bf86d48db3 0x21ea36cc6d90e51 0x20dc00849c7874e)) (q (w 0x20a64148010906f 0x424e4c83b0021 0x5ac0b68825904a 0x1e1e3c386569397) (w 0x27362ab84290a7d 0xb3c360c6770d81 0x2c445d49cf8dd2 0x2c400849d19392)))) (q (q (q (w 0x27442b28833116e 0x159c2b888cc93a7 0x21824e9c9d313ab 0x223a4ebc8bb0176) (w 0x21724ecc8930aca 0x275c2b288b70176 0x644005818e93af 0x6464a28644831f)) (q (w 0x276e2c785930b9d 0x27762cd859d0c95 0x1a844efc7790e3d 0x1e0c38d46a189fe) (w 0x278e3b2878893c3 0x1c22362c67b0d89 0x155c1eb470993be 0x279e4f0873493cb))) (q (q (w 0x1c6a33cc6790d49 0x1df435546a5926e 0x74238dc21d0d9e 0x2ec16f49e98162) (w 0x2344419823093d7 0x27be37883c893db 0x27c62cd859d0c99 0x19ce10e86730d65)) (q (w 0x1ace1e4833512c1 0x14f24b0c4330a7d 0x2bc0e849f38202 0x27de09381ce93eb) (w 0x159440749f982fa 0x27041dc49fb8ae6 0x27fe0c281d493fb 0x280643d856510ed)))))) (q (q (q (q (q (w 0x20da501c0b11051 0x28160c2818102fa 0x752503c28b05b9 0x282e0c08a09815e) (w 0x42501ca031119 0x1772506c18102fa 0x2ec0ea4a0f8516 0x273e4e783b89423)) (q (w 0x1c1a509c17f0021 0x285639a87838f06 0x1c7450bc77f0e4d 0x1a8a50cc52d0e3b) (w 0x197c47c46a38e16 0x196c4504a1b8cb2 0x197447c4a1d9126 0x11f250eca1d0cc6))) (q (q (w 0x1a840e24a1f8166 0x28861f7847c8d43 0x12e44714a238166 0x1e02513c913144b) (w 0x24de32b83b9126e 0x28a644083970fe5 0x28ae3fc8397110d 0x28b644884b9113d)) (q (w 0xda2517c5af0b51 0x4238dc90b0e36 0x20bc00848219042 0x23342b4880a905f) (w 0x161c40b49fb93f6 0x23ca519c81b1463 0x55446e4a358b0e 0xa2416f4a378fda)))) (q (q (q (w 0x91251dc0b31473 0x102c2e34245842a 0x1fca51ec6170c26 0x28fe440881502a6) (w 0x7123c5c73d0f15 0x196c48f4a418d4e 0x148250dca1b11ea 0x18621e7c3cf07aa)) (q (w 0x1d8a521c409081a 0x143443747638cee 0xf442564a4590ba 0xbbc1dd4a47879a) (w 0x1dae3bc876a9493 0x292e02f806501b5 0x14f42a084510875 0x293e193838a949b))) (q (q (w 0xe2a528c25f0619 0xa52529c33d068a 0x28341c5838f055a 0x1992506c0b1016e) (w 0xc3548a558ef6 0x9b413a8a57843a 0x2966315864484db 0x21d440180ab0f35)) (q (w 0x29763bf876894b7 0x22dc43b80bb1419 0x15942b389fb1066 0x298613982d094bf) (w 0x122506c3271419 0x25b41dc4049881e 0xc5c1ac4a63859a 0xa533c23314cb))))) (q (q (q (q (w 0xfba332c6670cca 0x199e23f847b0802 0x42534c0050866 0x11f2535c1330262) (w 0x27cc0ea4a6d8066 0x5fc4e449f382fe 0x29c6155829694df 0x29aa539c77f0d7d)) (q (w 0x29c41704a6b94d2 0x85c1714a7185c6 0x29c65388a75842a 0x21ba4adc95b06f5) (w 0xf5a53bc88904e6 0x19ec36d4a798942 0x16362cb858c8cf7 0x2dc0e946db8436))) (q (q (w 0x1a403585de94f7 0x29fe218847e94fb 0x184c30b840b0955 0x19403385de9503) (w 0x22ec2b288b69507 0x27544c88431150b 0x1264179860c950f 0x2a2e2f585da9513)) (q (w 0x192a383c9710e0d 0xd417049718c52 0x2a3e14582de951b 0x2a4631483910c9d) (w 0x236a549c5eb0c95 0xb3254ac8f90aca 0x19242ec4a978102 0x2a1c2c685de9533)))) (q (q (q (w 0x19241c582909537 0x2a6c2c685d90be6 0x14fc4e9800f020e 0x2c405b80bb0a82) (w 0x7264c88a870392 0x6140088a8d0521 0x36429f89f314d2 0x17c41eb84ad0aa6)) (q (w 0x85c2cd85f30bd6 0x11ec20085df0bb2 0x154c4f2458d88fe 0x1632534c53b13cb) (w 0x264454381c90db6 0x16364ea8a848393 0x27220e4c9fb0392 0x2a1601989b90aca))) (q (q (w 0x5fc542847f0b19 0x27ec0e881d30306 0x2a360e48991150e 0x5fc2a08101039d) (w 0x2a1c2c680b713a6 0x27ec54681c91322 0x274e1a1864e8393 0x18844b8c5e112e1)) (q (w 0x2a360c3853c950f 0x1b5c3b2c7650ea9 0x19441a4864a9537 0xac415b82de953b) (w 0xab415982de953f 0x2a8e54f86511543 0xb8a552c25705bd 0x2082553ca7100d2))))))) (q (q (q (q (q (q (w 0x1d4a53ac01114ea 0x2a6c2e84aa98efe 0x217454dc27306f6 0xe442f08aa70b0e) (w 0x193c325803511a6 0x61427189b91402 0x14fc265814d0306 0x23644f2853b13e6)) (q (w 0x27ec0e488d511a2 0x11fc23d84011322 0x161c54d4aab8b1a 0x178455388f110c2) (w 0x193c32580350722 0x61427180111402 0x14fc265814d0306 0x279447b853b13e6))) (q (q (w 0x159441d88ef11e6 0x11fc23d84011556 0x16344c889fb0392 0xdec1cb89d89537) (w 0x2aae3aa86770dae 0x2a6c20985870baa 0x5c43f6814d11e2 0x23cc553886104e6)) (q (w 0x7540c28a010392 0xd447b899113f6 0x27ec4f98011150a 0x26442c684331076) (w 0x12941044a859536 0x192c4e383a50bf6 0x4ac26584e30c9e 0x6140e881d50a7a)))) (q (q (q (w 0x271e4f988ef06de 0x534556ca6b03a9 0x1d5433b86d706f6 0xb7c43082730ba6) (w 0xaec14b85fb0c1e 0x193c32583910bc2 0x10cc214841313f6 0x23bc41d89911536)) (q (w 0x2a1423e81c911e6 0x132a557ca010b1a 0x2aac2e94ab189c6 0xb7c43082731557) (w 0x17842fb860f052e 0x163454d84330826 0x724479883b1322 0xacc51e4ab39402))) (q (q (w 0x2acc32883ad044a 0x5c43f6814d11de 0x2abc31a8ab10a7a 0x44542847d138e) (w 0x10a4219883b13e6 0x27ec4c8858d1536 0x1832559c5650392 0x1b4c33e87611266)) (q (w 0x276413982f106f6 0x23cc32a8aa310c2 0x2a1423e84810392 0x28041d683910b1a) (w 0x1d8449986068da7 0x9cc2e987510cfa 0x17842fd8a9f10c2 0x2acc47a86d30ca2))))) (q (q (q (q (w 0x23bc20986550c6a 0x534500848111e6 0x2abc558853d02e2 0x44542847d138e) (w 0x163421484331076 0x2a6c4f985650392 0x18da369c9fb1322 0x2a6c21485fb0456)) (q (w 0x724477858d1322 0x19441a486368ea3 0x1b4c1eb84a10ea2 0x2a1423e89c7155e) (w 0x10a44fd89f30022 0x26442c68a9b0866 0x7242b288ef1076 0x1d46250847c8da7))) (q (q (w 0x20ec36985371559 0x16344c889fb0aca 0x183c2fd46d39536 0x27ec0c28aac938f) (w 0x1b4c41989910b1a 0x2a162c385d493e7 0x2a7e48a85871241 0x26442c68a6b13f5)) (q (w 0x1942535c6d31066 0x2abe1c88aad8bc2 0x1d4c36a837b0ba6 0x8c44e38a9c9567) (w 0xb7c01a823f08fa 0x9cc42e8aa71546 0x20cc46888d504d6 0x2a8c11f89ec956b)))) (q (q (q (w 0x8043d14aa3954e 0xee41b282ef0f92 0x217454f89d9076e 0x178432583491546) (w 0x19dc3aa85d50ba6 0x19541c8837b0dae 0x19d437281d303ae 0x5fc0088ab51566)) (q (w 0x163421484331066 0x7540a689910a6e 0x27cc50089fb14d6 0x104c0e486d311aa) (w 0x178455546779536 0x1fa455a86770ca2 0x5fc0b885370022 0x280453581d5029a))) (q (q (w 0x1b4c46a883313e6 0x2a6c20984290866 0x27ec0e489910b1a 0x1b4e33d83768cef) (w 0x73a36bc97d0599 0x156c08086e58412 0x150409b80ab0a7e 0x2dc008899102fe)) (q (w 0x19dc2c680b11066 0x29cc3a9475593f6 0x1b924bec5d5059a 0x21dc07f838d074e) (w 0x275c135827314be 0x72446a88cd13aa 0x2dc008817f0156 0x19dc2c680b11066)))))) (q (q (q (q (q (w 0x2362372c9fb1322 0x234c0e488d50b0e 0x297e17789d893e7 0x104c37289f312fa) (w 0x235404081370eaa 0x1e8c4ea89d70392 0x27ec33b858d0156 0x1d5650688768dcb)) (q (w 0x19f437183b9072e 0x20432a82cd0d7a 0x23340fd82c10392 0x27544eb89d905de) (w 0x7f43f480ab0f46 0x440bf8127039e 0x16340588833016e 0x1f244fd89910cee))) (q (q (w 0x9cc3aa46558dca 0x2c405b80110caa 0x163446a88330582 0x27ec0e489d513ae) (w 0x6141c746558cee 0x1af62f085ce8cfb 0x1942372c5e10c21 0x1dec38a475589da)) (q (w 0x1d142d685a48e2b 0x1d4c47a86750c32 0x25f42ea82e505e6 0x13d42a0841308e6) (w 0x2ac3d38081095e 0x23dc2c3899102fe 0xb045068a0104e6 0x163405880b70022)))) (q (q (q (w 0x7242b288f31076 0x19542b8867713ae 0x297c16644f593f6 0x9cc05587a70102) (w 0x441608a0d1402 0x20ec2c680b1016e 0x275c0e4856511e6 0x27ec32a85710cee)) (q (w 0x1c063bd87008e8b 0x55c1e484230de2 0xe443f683f106f6 0x14fc326855b13ca) (w 0x178422186290c56 0x17542e886210826 0x19d436a87530ed2 0x9cc27a87450d7e))) (q (q (w 0x283447b8a010b0e 0x23b4454856b152a 0xb040e488f311de 0x440bf857113ae) (w 0x2c42b280b71076 0x19544c886770b1a 0x19542b288f113f6 0x72650988ea82af)) (q (w 0x13d605b80bb1041 0x26322c6c4310a81 0x10141344655816e 0xbbc3d84675880e) (w 0xb04178867790d6 0x19de49286768d7f 0x1b5605b803103a9 0x1d1a3a2c53903a9))))) (q (q (q (q (w 0x2ec23d47478ef2 0xb401a84788ea7 0x223405b8a028ed3 0x185c13185c68ef3) (w 0x9cc43848338c22 0xc4c11283109077 0x22642c3889a8623 0x25f654385ce8627)) (q (w 0x174a4c6c28d05c5 0x1b5c30549918eca 0x275605d847e8daf 0x1bc23dec7bd0021) (w 0x1bc61e4800314aa 0x74210fc21f0021 0xe4432849d7813a 0x27ce274864a93b3))) (q (q (w 0xf5a33ac67507dd 0x1602023c229008e 0x12642c249fb93fa 0x1d9e39e876693fb) (w 0x280e2ab842d0a7d 0x1602506c43108ed 0x702509c1c10d3a 0x1a7a52ac573023a)) (q (w 0x2554322469f8efe 0x255c2c049558cae 0x29ae50b878494bf 0x1bc2539c6570a56) (w 0x10ea20ec415083a 0x2a5629e853b00d6 0xeda54dc3430c6d 0x189a0c8c65d0322)))) (q (q (q (w 0x19021bac5d506ea 0x12a54fc5ad0c52 0x1612025c029080e 0x1c9a4f3c4ff13ce) (w 0x14bc49e869f8d3e 0x12c4378472782c6 0x16b430c44b18976 0xeec32382e51547)) (q (w 0x5542974aab86ca 0x1a742c24ab38836 0x2ad60a981c08d3b 0x11ea552caa505c5) (w 0x160255bc06b00c6 0x1c1255cc52d1386 0xc21286710dc2 0x2af61b286469577))) (q (q (w 0x10ac2f8c5f10bb1 0x2b0610081d2957f 0x74239dc7670e75 0x8040e5476782e2) (w 0x28542344ac3813a 0xe2c42a4ac58b0a 0x2b2635381c0958f 0x1602565c3910719)) (q (w 0x181a38fc71f1296 0x152452f494b8916 0x2b3e2438584959b 0x1c82568c2570489) (w 0x24f23c5c6570f16 0x1e1432b4ad38d4e 0x2b561d387e08f0b 0x1be41e44ad78a92)))))))) (q (q (q (q (q (q (q (w 0x195c4f187488df3 0x1d2643585af0b4a 0x1e063c089530afd 0x1e32390c73d0e41) (w 0x195c1be89538cf6 0x2b66522886093c7 0x11da56dc1f914bd 0x200256ec47b005e)) (q (w 0xfba56fc7990156 0x195a570c47715ba 0x16bc2d2497392e6 0x1ce44ef84fc95c7) (w 0x1bd637a83c895cb 0xdf2573c02d08f9 0x58c2974ae982c6 0x1bde37b83c895d7))) (q (q (w 0x179a576c5430c95 0x92c2df4aef854e 0x2b7a125c5a50b56 0x195a56fc1e903f6) (w 0x2b5442a47818f02 0x1ca256ac16302aa 0x6242a047298e7a 0x254e4a9865695e3)) (q (w 0x219a579c96b10d5 0x2bcc43347498e92 0x1764036843895e7 0x254c1bc4af58bb6) (w 0x191c4a283b692a7 0x2be64ab858295ef 0x29ae32b8a6b0a59 0x249a57dc5ad0c25)))) (q (q (q (w 0xab41484afd87be 0x12042c24aff86fe 0x2c0e04581c29603 0x18da194c2190651) (w 0x85c14846378b3a 0xa4e10b82928523 0xa5214bc217052d 0x16644d34295842e)) (q (w 0x17ee2cd85fa934f 0x170a2e2c5990b89 0x16642e345c38b32 0x13d605884f48b8f) (w 0x2bfa54dc59d1535 0x83c13d4aff8432 0x253e32c894e84f7 0x18c22dec5910b79))) (q (q (w 0x198c4a646318b2a 0xfae1de83ea929b 0x1092213c3bf084d 0xefc2114425877e) (w 0x9f6107827c8847 0x18ca2dfc5910b7d 0x84419046338b2a 0xc7e108831e8643)) (q (w 0x17a211cc20d0471 0xf0426145e98b26 0x13061e084c08987 0x8ea13cc20f04f1) (w 0xef41f4423b841a 0xf9e1de83e687d3 0x16222c5c2130b15 0x166c4e345898426))))) (q (q (q (q (w 0x24f62b7893c938f 0x7224c6c0af1319 0x197c4fe41c990a6 0x26562b4899493fb) (w 0x1c6a4d2c2111349 0xefc55d471b90a2 0x263e4c7899e9577 0x279a136c20f04d9)) (q (w 0xefc20e499f8aca 0x279e33189fa883b 0x12c24fdc5671589 0x158c55c44b18782) (w 0x268e32e89a29573 0xa337c66f0005 0x19a400146718ce2 0x19ae33580028cd3))) (q (q (w 0x872001c66d0005 0x1aac10e466d8d52 0x1aae356821c8d53 0x872356c6af0439) (w 0x1bcc1e4421d8d62 0x1abe3c686568793 0x1a6232bc7890cad 0x1cf434846998efe)) (q (w 0x1a6e39e869a8d23 0x1bea349c6ef0d25 0x1dec34146b18ef6 0x1a263bd86888d07) (w 0x19a235ac77b0d69 0x1df435446698efa 0xf263be83c88d53 0x1aaa335c7730cd5)))) (q (q (q (w 0x1dcc37a46ab8ee6 0xe3af80028ddf 0x19fa356c75f0d59 0x1ccc347467f8e66) (w 0x1bce39987308d1f 0x1bda337c7330cdd 0x1b8435d46f58e66 0x1b3637086cc8d77)) (q (w 0x42338c6e10ce1 0x88c0084215842a 0x86e10d80108447 0x42105c20b0021) (w 0x8640084217842e 0x88611080108433 0x42370c82b0021 0x1ffc00846f7907e))) (q (q (w 0x1cc642180108df7 0x42399c84f0021 0x1f7c008473d9096 0x1dce42980108ebf) (w 0x423bdc8470021 0x2411840118f2e 0x3600682308013 0x162a007c00f0461)) (q (w 0xf0c2c442318786 0x8c62c782308b13 0x269a2c4c58f0b11 0x138c54d458b84ba) (w 0x1dfe22c89c68efb 0x263a393c56f0e4d 0x196449747898cb6 0x1e5e0028a228f1b)))))) (q (q (q (q (q (w 0x1bd23efca011339 0x11ba3ffc5110a0e 0x1c2c2988501037e 0x1e1c32b8a1713be) (w 0x2410c482b8f0a 0xe5c1db483f801a 0x16d42db89629087 0x212e0348294908f)) (q (w 0xe3c1c582ad0529 0x214e0058105109f 0xee2497c9510dc5 0x10a4570498f8dda) (w 0x269e2fa8832933b 0x11bc351c6a30385 0x28060e18800938f 0x11f423b80670879))) (q (q (w 0x193c15d85fa9447 0x2b1608f86709537 0x1e12582c1c50242 0x19414a4b07942e) (w 0xeec4a286469613 0x3c0048820928b 0x1a8c2354b0b801a 0x2c3600381928d47)) (q (w 0x1a8e045848f0d45 0x14f2587c0810385 0x13f40a68b11895e 0x21c1f1846c9627) (w 0x2c5625f841c810f 0x288258bc92f076d 0x193a510c067000a 0xb410a4b1989c6)))) (q (q (q (w 0x2c762f58af49637 0x16f258fc11f0839 0x74a2dec6a90e9a 0x2044c5474d8146) (w 0x2b744104b2189fe 0x2952591c539156e 0x1bfc1f441df83be 0x2a6c3254b258ce2)) (q (w 0x2c9e0a6853e9537 0xd243284b298826 0x19441a486369657 0x7a442b4b2d8c96) (w 0x2cc622885d8965f 0x2cce2e782a10bd1 0x279a432c8651615 0x2b5c3284b0b83e6))) (q (q (w 0x106c5394ad78a86 0xfae00e83ea94e7 0x219a3c0c48b0f01 0x12e459ac4f907be) (w 0x216c3c389df10ba 0xf5a59bc85f10da 0x2cda59cc55d0abe 0x1d7259bc861148a)) (q (w 0x139c4f94b3b8ce6 0xc2c184886493e7 0x2cf61ba853090cb 0x208259fc1f9076d) (w 0x118459b4b4182d6 0x16b43724b378a46 0x2d0e0fc88568dcb 0x18425a2c3cd1659))))) (q (q (q (q (w 0x184a5a3c4050802 0x11a25a4c6170816 0x18c21f5c46b07d6 0x2d2e3208647066e) (w 0x2d362f585f51529 0x12bc2a1885f08c2 0xf7c3c389df09f2 0x111c2208468969f)) (q (w 0x184c43284aa96a3 0x2cb41e683d10c22 0x18a41a486410b5a 0xd2643786510c96) (w 0x11a402a80190ce1 0x2d3c1a4486588da 0x2cdc23087870eee 0x2d3e522885d0a86))) (q (q (w 0x219a5a9c3630439 0x7cc42b4b4f969e 0x130c432871896ab 0x2d5e27c84ff01de) (w 0x20825acc4530875 0x73c03380a30202 0x2d6e0e8853d0a7e 0x1cbe377872f0a9d)) (q (w 0x1d2427c861b16ad 0x216443383df129e 0x217459b886f103e 0x1ddc4ef848b148a) (w 0x21ac4c1870d0f0e 0x13745794749969e 0x21bc5228b4f0e92 0x188407a84c08e93)))) (q (q (q (w 0x15421340f58c46 0x2bba260c46d08d2 0x16bc303860d089a 0x113422085ce95df) (w 0x2a542578b3495e7 0x1ddc1a485eb0bea 0x217c230878713be 0x1e04435885d166e)) (q (w 0x2d543f043498e92 0x217c1a48a5f0ab6 0x16021a4c749166e 0xd223a4c3b71382) (w 0x2b942c04349948a 0x2cd60bd838a95cb 0x26aa585c3971615 0xe3259bc409081a))) (q (q (w 0x2d5e1478b4f82ee 0x132a5aec10d0211 0x14025afc53f020a 0x48420e4b618242) (w 0x2d961ef84f896c7 0x132c429c10710a5 0x2da6209853e96cf 0x14fa1f0c3e10839)) (q (w 0x2c0828b6b8876 0x2bd25b6ca950996 0xeda5b7c5eb0db6 0x1dc2548c9551522) (w 0xd244304b718ce6 0x15642aa83d68693 0x2dce18e86248ab3 0x2d6e0b881ff16b5))))))) (q (q (q (q (q (q (w 0x14fc257841312f9 0x47c280497d8a7a 0x2d7c29d4b75897a 0x10b621685f096bf) (w 0x17c62f983a50ca1 0x267e0f1811d133d 0x24404b86710e09 0xf7c5ba846d0982)) (q (w 0x1e1c3b586208983 0x17cc1d5865096ef 0x2dee021814896f3 0x14c25bec2ab0619) (w 0x12fc3384b7f8826 0x1be442a8b3d04ee 0x218c2a3854515ae 0x17842ea881f10b2))) (q (q (w 0x12d458a4b3d8b9e 0x15245bc87e0962b 0x12e45b24b818a86 0x19325c1c78b16cb) (w 0x115c1eb4b858bc2 0x2e260c2838c970f 0x193206dc07701b5 0x7fc0e84b8b8bee)) (q (w 0x137c4b74b8d8156 0x20427a8a00971f 0x28062148b5e89eb 0x16925c8c2b10521) (w 0x2e561ec8b938b0e 0x208605380a11041 0x1c064f787010849 0x25ba5cbc6db0bb1)))) (q (q (q (w 0x28025ccc4ed09c6 0x5445824a0187a2 0x841f44b9b8386 0x11ea5cec4fd09f2) (w 0x10d42ef8b9f80ca 0x2cdc4f985209743 0x139c5c74ba38bd6 0x2e644f28a92971f)) (q (w 0x1df63be8652974b 0x14fc591c1051645 0x261a5d3c43112de 0x53408284f909ea) (w 0x10c44b7853f095e 0xf261e486fc930f 0x1bf617b82fb0ce5 0x2d025d4cadf10ad))) (q (q (w 0x11ec0e8865500d6 0x7a456f87e11002 0x12043df885703e6 0x16042bf81d71686) (w 0x29141a4885b12ae 0xcb44d247bf90c2 0x2b7e597880092af 0x2cbe0eb811703a6)) (q (w 0x250a5a0c43508f5 0x127453c442b8856 0x2cdc4f983d69287 0xf442904a798bd6) (w 0x10342904b378796 0x25a64b48646881b 0xc7a5a1c1fb10ad 0xc5c3134bab8d92))))) (q (q (q (q (w 0x2ebe37a876e975b 0x53456a8163158d 0x2b562868584958f 0x1cd44bb89e1130d) (w 0x120443085850e7e 0x216c3df8543174e 0x9dc2ea49878692 0x21541938ac6974f)) (q (w 0x2ac40081c31326 0x10d414848558102 0x2e0456b85d90bb6 0x21544104ac78bd6) (w 0x1db6390876c9043 0x1e641ec882108f9 0x16144fe84f90902 0x260c39a86790e42))) (q (q (w 0x1b6c563886b12a2 0x21843df834910b6 0x217c436885d0972 0xf442fa8b2c9043) (w 0x2cf421086708beb 0x841ee80ed0df2 0x297427e84f90c4e 0x1e1439087291552)) (q (w 0x21a443385871306 0x207c42c88631042 0x21843df85450a8e 0x217c436885d0972) (w 0x200240fc861148a 0x53427a81c302fe 0x12044ac44f58102 0x17fc308886a9003)))) (q (q (q (w 0x17841ec85a50b5a 0x13d42e7848108fa 0x19e455487470b0a 0x260c3c287870e6a) (w 0x104c434858712a2 0x218429d853d12de 0xd2442d87bf0a86 0x13d64368867103e)) (q (w 0x16144be84811645 0x1e1439a8aa914ba 0x17fe434858712a2 0x17fc40f898710b9) (w 0x1efc2a1886109ea 0x219c1a4885b103e 0x11641eb44f590da 0x13d656c84f488b3))) (q (q (w 0x17ea2ffc35f0ce5 0x18141dd481f87a2 0x1ddc37185850c8e 0x260c3c38951137e) (w 0x27f439d860c8c0b 0x12e427e473b8932 0x215642e8b2f1043 0x13e242cc16b0399)) (q (w 0x15e442a48638972 0x21844c1872109ea 0x2ea442f886d0f7e 0xd2442d886109ea) (w 0x15e62d7860c8693 0x2b7a3cccb430f31 0xd245aa87e116b6 0x21843df854309ea)))))) (q (q (q (q (q (w 0xd2627a88610f32 0xdea27ac131039d 0x1b3437c46d98db2 0x21ba366c331063e) (w 0xdea3ccc8610cb6 0x1e641a447bf8cf6 0x1e6608384ca8693 0x74a3f0c2b70c99)) (q (w 0x2ac0e94855825a 0x21ae22a807c90d3 0x17724c3c1590a59 0xa241c64a45851a) (w 0x112c26d86b2958f 0x6740cd824d054a 0xd8c199821c854b 0xa2c1c7444b8552))) (q (q (w 0x1ace034821689b7 0xe3a56bc26b05bd 0xd943a44ad9851e 0x57c33847498a3e) (w 0xbac3364adf82b6 0x5843374b2385ce 0x11242f44b2f82ba 0x2c2e2a48b0a967b)) (q (w 0xd761c9835d076d 0x2d0e17382eb0439 0xe345aac33f071d 0x2e061b1867296b7) (w 0x19425d4c17b0719 0xe9c1c64bb1874e 0x2ed605282e09767 0x171a5dbc28b0719)))) (q (q (q (w 0xc0416f4bb984ba 0x5fc09381d49777 0x2efe059847e977b 0x286643184b91431) (w 0x14ea5e0c0551575 0xb725e1c53f020a 0x4743504bc5852e 0x27664ec83b88d43)) (q (w 0x11f25e3c30705c1 0x113c21e4bc98176 0x16044e1852a9797 0x13e25e6c5491387) (w 0x10e238ec5310e3a 0x2f3e2ef85db08a6 0x2d2a5e8ca1508d5 0x198c4c14baf975e))) (q (q (w 0x2f5605682e097a7 0x251617885af1289 0x2f5e1c681030711 0x70a5ecc2b30c2d) (w 0xee25edc1550ade 0x279429e4bdd8722 0x2f863a385a697bf 0x17425f1c4a108ed)) (q (w 0x1aac3814be58bc2 0x3fc015821897cf 0x8941808a3c97d3 0x2fb636282cc97d7) (w 0xee25f7c44f0955 0x3fc10c495b92b6 0x14fc2708b8697e3 0x10062008bf38a82))))) (q (q (q (q (w 0x295a5e5cbcb08f9 0x90c5384bf5853a 0x85c10a82e297ef 0x2fee0fc87ca97f3) (w 0xbbc47a84a50f4d 0x60c5374bfd85e2 0x2ffe2ad87ec94df 0x2e462ef8b910bb1)) (q (w 0x1fa2600c4070285 0x11ea601c3970ab6 0x742200c47f0802 0x10c42ef4c058306) (w 0x30264a788f8980f 0x302e11b823514ad 0x193c326845b0ac1 0x303e179879a981b))) (q (q (w 0xf261de83c907cd 0xb2a1f3ca5d0c49 0xd0c3264c118d8a 0x25b64b682ca9827) (w 0xf5a4e9c33f13a5 0x4040ea4a439486 0x156c29f4c1582fe 0x4c44dc4c1782e2)) (q (w 0xe445274c198266 0x132c270853e949f 0x306e2198af195e2 0x132a54bc26b152d) (w 0xbbc3d14c1d89c2 0x1d461f68750983f 0xf342a98b1917bd 0x2c6611982ca8aa7)))) (q (q (q (w 0xfba610c08103a9 0x12045514c238942 0x309620283ee9547 0x309e33486b70475) (w 0x177a614c5870c45 0x1e4a615c5db08a6 0x1e82616c08d0132 0x30b661688090112)) (q (w 0x1832617c3df08d9 0x2645204c31891e 0x122c5e885849867 0x79c3ce4bd18cbe) (w 0x1f9a61ac893100a 0x30de43a880902a6 0x221440c81530fed 0x30ee0a987ec9873))) (q (q (w 0x11aa61ec5ef0bb5 0xbc44464c3f8916 0x310630386090916 0x1aba4a5c65f1295) (w 0x26440246d38da6 0x19bc35c4c43911a 0x24399427984f2 0xa5a622c909001a)) (q (w 0x2d40e94c47855a 0x27da625c12b1893 0x85416e4c4d82fe 0x313e0068009042e) (w 0xb7c16e80631635 0x2ae625c8ab89637 0xe32628c5430ca1 0x2f5c58d4c538302))))))))) (q (q (q (q (q (q (q (q (w 0x313e0078c4e98ab 0x1bea62acc550719 0x3c4098009001a 0x13b431b4c579026) (w 0x316e3288c598c9a 0x3c4144c5d856e 0x9fc144800918bf 0xd341c44c61912e)) (q (w 0x240068c5e869b 0x2d44144c5f912e 0x49c0be81d498c7 0x318e0578c6298cb) (w 0x20a2633c50d111d 0x1502634c17d0302 0xf7c4474c6b820e 0xdac62f4c6d9132))) (q (q (w 0x31c61a2838898df 0x96612f825905b9 0xe942f98c590be1 0x3166100874c8be3) (w 0x18da639c4e10991 0x17dc5f547558eaa 0xa0c2f985da98eb 0x31e605a81d498ef)) (q (w 0x31ee13f8aa10719 0x231219ec33d18e1 0xb8a638c48d0932 0x5f44e44c7d8486) (w 0x26a263fc87b0302 0xac41568c818eaa 0x23ac28f87ca9907 0x21ec2a487e2990b)))) (q (q (q (w 0x32262f08c50990f 0x11a2645c5eb0c25 0x2bc0084c8d8836 0x752647c0b50152) (w 0x1941c64c918182 0xe2a649c18103a2 0x20825f4c1d117d2 0x324c5f4471f8e3e)) (q (w 0x324e22d85fa97d3 0x2f3a64ac3a10711 0xc40e94bcf8516 0x326614585de992f) (w 0x193a64dc03112f1 0xd1c649c64d1926 0x2ed611f8bb4993b 0x327e052809f0df5))) (q (q (w 0xc0c11f80a505b5 0xac01882e09943 0xc141808c569947 0x2e1e2768b86994b) (w 0x1b6c653c2831879 0x32ae192800f1953 0x32b621b81790a7d 0x5e1ff80170071)) (q (w 0xa7c00b867f0439 0x12aa00bc0cb019a 0x122c2c1403987a2 0x3362d786088197) (w 0xc2c62b43ff85e2 0x1140a1467f8612 0x13e43848468995f 0x2ea61d38ba88e13))))) (q (q (q (q (w 0x32c619680ed063d 0x2cae2f58b2b1525 0x2e1e3268b870ca1 0x106c4c1870d08d5) (w 0x1ac0c54cb38ada 0x32de0ab892e996b 0x14ba65cc41b1019 0x12a41eb4cbb8836)) (q (w 0x32fe0bd853c997b 0x652660c2730ba1 0x10c423d4cc380d6 0x161c4b38656998b) (w 0x236c28f88cc92cf 0x145447c4cc78f92 0x1f32664ccc70a1e 0x332666487d90a1a))) (q (q (w 0x14543b94cc7998e 0x147c3e44ccb8f7a 0x333e28f87b8999b 0x33460bf81830429) (w 0x334e3eb850f11ed 0x228266ac06505b9 0x14344054c6798ce 0xb8266cc81d19af)) (q (w 0x1db43134cd599aa 0xb823b6c4b91042 0x24b266dc26304ba 0xe3a66ec3cb087a) (w 0x4c419381d505b2 0xe341448bf099bf 0x1aec3824ce18716 0x1e4c0fd880e8d77)))) (q (q (q (w 0x18403f499b9336 0x1be4047867099c7 0x18d631a83d699cb 0x21aa3bfc2b70efd) (w 0x266c61a486b80c2 0x2bae2b78aea986b 0x208241fc00f107d 0x4ac62c48218ad6)) (q (w 0x31d61168c7498b3 0x2c0a559c56d1565 0x15bc4c94b038aea 0x2d962b68b649327) (w 0x2f4a5bac57316e9 0x197c0654bd38ad2 0x17c611585f08197 0x2cfa1ffc65907fd))) (q (q (w 0x143c4cf4b3f8cc6 0x1c061df8700933f 0x9e25c1c56d1705 0xf542a94279841e) (w 0x25ae32c896a8aa7 0x1e024cec3cb1339 0x15d435147818cbe 0x1d2632d87488d47)) (q (w 0x310238ec56b0e39 0x8346054c418cbe 0x211e2c888469817 0x1c22350c5730d41) (w 0x15cc58247098ae2 0x2b6e3318ada960b 0x20aa3efca1b0fbd 0x1974555482b8aea)))))) (q (q (q (q (q (w 0x13062ba84c09557 0x30fa431c56b10c5 0x159c0654c3f8ace 0x2c2e2b18b0a8197) (w 0x2faa5e8c56717a1 0x159c3c04beb845a 0x29ce2b68a728f03 0x1d225b7c3cb16dd)) (q (w 0x15ac50c474983f2 0x251633089449433 0x2bba673c57112a1 0xe5c49b4aef8cb2) (w 0x17ee15885fa99d3 0xf7c246808d08d9 0x1a1404d4ceb8aca 0x14dc21e4ced8cd6))) (q (q (w 0x1c0c54cef80d6 0x150c29e418b800a 0x33ce154896299e3 0x2c3267ac5870b4d) (w 0x10c42004b0d800a 0x33e6011823899ef 0x33ee3c8848d0fcd 0xb7466a82b1052d)) (q (w 0x33fe2f5861699fb 0x2752680c44f0871 0xca2611c7531846 0x166c3094d038206) (w 0x89c1224d058b32 0x342615d8bea9a0f 0x13d2685c23d1479 0x33741f74d0d82d6)))) (q (q (q (w 0x344603686669a1f 0x2c6a689c1ed0fc9 0x186c2d24d1580d2 0x1aa436783669a2f) (w 0x1b3e0b681d086cf 0xa4268cc5490f49 0x176c68dc5d900da 0x347e05b87509a3b)) (q (w 0x2fe2690c3dd0961 0x74c691c1310266 0x1e9c24788ba9a4b 0x34a619483589a4f) (w 0x10cc2188bf70df5 0x2cc37d4d2b88f6 0x2e45364d2d8172 0x34c608881b49a5f))) (q (q (w 0x12b4699c4311259 0xb541468d249a6b 0x244c2d789209a4b 0x243c2d7891a9a6f) (w 0x34ee0078bf89a73 0x34f6121813306b1 0x24006800f0ee5 0x10d43334d3f921a)) (q (w 0x10cc2004d41800a 0x351609881d49a87 0x351e46e88211199 0x106c2ea4d4991ee) (w 0x35361458c549a97 0xd6222ec45d00fd 0x11cc2ec4d4f847a 0xe2a6a9c6171aa3))))) (q (q (q (q (w 0x9141ac484b9096 0x19426aac00701fa 0x12e43104d578bee 0x17dc3aa8b8a9ab3) (w 0x34007821a8eab 0x20fa5c5c5970012 0x1ab436e4d5b8646 0xe34035818c8dbb)) (q (w 0x31ac1c54d5d97ae 0x53c3384c6b830e 0x5ec29f414f82a2 0x358618382de9abf) (w 0x356a6b1c0a505c5 0x1c40cf4d658606 0x67e37e86f880e3 0x32725c2cb850ba1))) (q (q (w 0x14544104c9d8456 0x316c40f86369acf 0x14dc6ae481f9926 0x35ae54189789ad3) (w 0x207a6b6ca5d0c45 0x104c2a04c5d98ba 0x33c62578cf09adf 0x207a6b8c5d718b5)) (q (w 0x16bc2d34d738646 0x61c58d4d759466 0x35e61ef88089aef 0x11ba6bdc3a10715) (w 0x2e226bec9830e1a 0x1ef26bfc26b0722 0x1dea6c0c1310266 0x2404007800d0012)))) (q (q (q (w 0x3c00482169b07 0x34004882e9b0b 0x1faa6c3c8bf001e 0x70c4c98d8982a6) (w 0x22ec20d88dc9b17 0x363e25383d69b1b 0x231a6c4c1631b11 0x196c57c4d91811a)) (q (w 0x27242a488369b27 0x244e44d958ebe 0x1e3a6cbc00d001e 0x25626ccc1f103da) (w 0x58c3ed4d9b8cb6 0x5543f14d9d82b2 0xb344c289929b3f 0x365e4778d96930b))) (q (q (w 0x11aa622c00f1889 0x26126d0c2cd0d86 0x304435749858112 0x368e25286189823) (w 0x11ba4e3c575138d 0x2fd26d2c3df0132 0x369e16782cb00a6 0x271a6d4c9230c11)) (q (w 0xac0e749c787be 0x36b617883b89b57 0x87230ac4a50c29 0x36be2ca8249066e) (w 0x22ea6d8c1571305 0x1c846a44db38132 0x36d62a18b2a9a93 0x11ac1ef841b121d))))))) (q (q (q (q (q (q (w 0x249444e4db788da 0x9841874db98d7e 0x2052130c0e101ba 0x35826ddc7d103c2) (w 0x1b642974dbd8152 0x36fe2a181b08db3 0x70a11fc23f05c1 0x26126e0c1630112)) (q (w 0x224405498584e6 0x37161b28b3e9b87 0x371e0e8816d1371 0x1834304849119e5) (w 0x372e0ab89509b93 0x5bc5f4cbe9039d 0x124457785829b9b 0x373e28b851b0df2))) (q (q (w 0x374628b851b0de9 0xcec31886fd0ee1 0xedc32386430a2e 0x366c2f18dd09ba7) (w 0x374632b87630c0e 0x177a13ec05304f9 0x9f41674dd5886e 0x146c567427d8596)) (q (w 0xb3400d823a959f 0x18ac320423b8596 0x2e026ebcdc90a2e 0xee44bf83950726) (w 0x1cc0d54b8185e2 0x376e0b9838a9bb3 0x8ea4fbc16b13ed 0x253a6eec66d0d6a)))) (q (q (q (w 0x1ad452f823b09ba 0x1be433686c50a2e 0x9cc5c083950d5e 0x25fc1b1835f0772) (w 0x2e0607e84da8477 0x1e8c6efc0ad1989 0x12042458499116e 0x378e05481d09bc3)) (q (w 0x16bc5718cf90b4d 0x179e22685e699f3 0x31526f2c28d05bd 0x27c51c4de7874a) (w 0x37a63b285d09473 0x2f0a6f5c0b305bd 0x146c1e44ded8862 0x2e45384def8a2e))) (q (q (w 0x2e412182e09be3 0x37d60b689d69be7 0x70a6fbc43115b9 0x10cc23d4df995be) (w 0x19926fec0a11bf7 0x1efc3574dff82be 0xc1418089ec8f7f 0x15a40f48b169c03)) (q (w 0x37866f088ca9c07 0x11fa702c1e91199 0xbf46184e07806a 0x382e03489b89c13) (w 0x1e8a42cc12710b1 0x328c7054e0d891a 0x2b5a705c0fd05be 0x383e0e1837b0102))))) (q (q (q (q (w 0x383a708c23305b9 0x67a707c9770cf6 0x383c3574e138922 0x38565a489e49c1f) (w 0x18ca4c3c549130d 0x1ad4336463389aa 0x38660ab87849c2f 0x73c0e881271375)) (q (w 0x386e0ab86ae9377 0x371a70eccb7076d 0x26e26e3c8591896 0x371c4dd80af02d6) (w 0xeea4ddc1fd1896 0x371e1728cb7996e 0x382e0e98e0b03a1 0x254a70fc1f31199))) (q (q (w 0x152457c4e2182ae 0x389623588b69c47 0x15fa6ffc15b1bfd 0x9cc3694e278a36) (w 0x38a60f4880a8da7 0x18ce31186330c4d 0x38ae04a808f0cdd 0x72c56180a31371)) (q (w 0x2a0c03484009c5b 0x129c65e40698bbe 0x32f613983768803 0xdec1bb80f112ad) (w 0xf6c243846892af 0x109e38286f9084e 0x1d52234c0bb17dd 0xdac1b689ed1a12)))) (q (q (q (w 0xe44609835897df 0x150c39386d9022e 0xc1416989ed1656 0x21dc0b1826b0bd6) (w 0xd1c1a2864c8e4f 0x331c4008aaa9827 0x1dd437188db0f92 0x55c466866312a2)) (q (w 0x3bc04281249003 0xdcc3138ac90386 0x189a042c5d106e2 0x846ff4d098b0e) (w 0x20433681c50386 0x259c2d382df0b6e 0x1744119826b04de 0xcac51e85e119fa))) (q (q (w 0x2aa43578977044e 0x161c3c387470f0a 0x2cac60188ca9c5f 0xb947008727126e) (w 0x11cc712472790ee 0x28f42408cdb0102 0x104c3938cff1916 0x23442f58a8b0bb2)) (q (w 0x1c9e4c1870d18ea 0x364c1b88b3d0ba1 0x194431485430c46 0x212601c3910c9a) (w 0x1d743478c030bc2 0xe541b18673043a 0x24dc1dd87a30656 0x233c17283071c02)))))) (q (q (q (q (q (w 0x1abc4bb88d71062 0x198c3c28a5d1552 0x33545e2408590ee 0x38bc4f6868f847a) (w 0x1c9c46a8587010a 0x2004371813717de 0x23644698c7512a2 0x233c452880b0db6)) (q (w 0x55c43b883111a2 0x236c46b88cd0cc6 0x1c9e5f78800810b 0x32ac0d185370325) (w 0xb54595835903aa 0x34941828e0105a6 0x2f161468c1911a2 0x2d2466d80a908d1))) (q (q (w 0x2f1467f8c8b147a 0x23442f58a8b0bb2 0x118c4ac44698db6 0x169c611863f116e) (w 0x8cc121841312ce 0x161c2f08cfd0b9e 0x1e1c3a387851552 0x2e1a5e2c8d311aa)) (q (w 0x185c5a48227075a 0xedc1728bc5147a 0x26ec3f4839719d2 0x11a44a888010dc6) (w 0x21439388d918ea 0x55c43b88d111b6 0x235c44788cd0cc6 0x11a61c88936810b)))) (q (q (q (w 0xeea393c54314bd 0x198c37187751ba6 0xe4c3398dce9003 0x26ee32382fb05ee) (w 0x26e25e2c9511345 0x385c67c4bef8252 0x161c17d82f70726 0x20043a383bb076e)) (q (w 0x16bc4a887870dc6 0x198c41888cf11a6 0x25ea400c87711b6 0xeec066849106c6) (w 0x1d844d183950726 0x198c4a889370dc6 0x21dc41888cf1807 0x26ec7014c238b92))) (q (q (w 0x1dd43b087350b5e 0x25624ddc66312a2 0x383c6e781631bc2 0x26ec1af83af0dfa) (w 0x172441888cf114a 0x25443b0873505ca 0x331c55e49bb8cc6 0x2a470582010f92)) (q (w 0xbf440587750f46 0x308c4dd895105ca 0x55c43b88d30b5e 0x236c42e88cd0cc6) (w 0x12546eb88d89377 0x229417289371346 0x1dd43b08831119e 0x25aa55ec66312a2))))) (q (q (q (q (w 0x372432685170c52 0x3341c884950bc2 0x1d842d789371346 0x255a611c66312a2) (w 0x22dc2c380ad15ae 0x374435b848b19f2 0xebc10e86a90f46 0x233c45282f705fa)) (q (w 0xd8c2d7885d1062 0x1d1c357867b06be 0x198c43b81570f0e 0xd7c55e8c23119a) (w 0x234c40085af06c6 0x55c41888cf114a 0x26ec46a88db119a 0x21642e8085111e))) (q (q (w 0x20c44678c0311a5 0x1ade497897e8d53 0x8ac36d8d1b1515 0x200604285eb0582) (w 0x1b414882ad0ea9 0x200436d8a8b0bb2 0xa462f580850582 0x23340ab86a910ed)) (q (w 0x235c17885c911b6 0xa46042888f0522 0x18c2354c957076d 0x1366321864709b2) (w 0xd8c318cb3b0bd1 0x24dc1dd83950726 0x1bba400c9510dc6 0x169445b84cf07b6)))) (q (q (q (w 0x129425383d70eb2 0x2d243d185e90b5a 0xbbc17386130c2e 0x1784221880105ca) (w 0x23642c38cc10baa 0x234446788a50bfa 0x234c13988db1062 0x1e1c3a387851552)) (q (w 0x2334331887702ae 0x124424a823a8c27 0x184c46b82f11346 0x22944a886e30eea) (w 0x198c0ab8831119e 0x235443b88db119a 0x184e22185e88477 0x8ea400c41308f1))) (q (q (w 0x216042888f0522 0x19cc221875d0bd1 0x183211dccc10baa 0x74a148c5af12e6) (w 0x26e242ec9970102 0x26d40e98c5900c6 0x21724abc12d1a1a 0x2aa42ea485d8d8a)) (q (w 0x1e8a4ddc5870f0a 0x202c3f487c912ae 0x7a40f981f903f6 0x223c466808503ae) (w 0x290400f8dfe810b 0x19e404c82d10386 0x255e32b86c11306 0x2d0a55ec0991325)))))))) (q (q (q (q (q (q (q (w 0xe444c74ad79c56 0x263e2c2838d0e7e 0x232259dc289169d 0x16042c1850d091a) (w 0x19ac34a8168969f 0x1a563378b4282d3 0x246a601c48101bd 0x1402611c3df12ce)) (q (w 0xd22655c3bd0782 0x20411982c705c2 0xf6423c4cf985ca 0x2fb65f686ae9a37) (w 0xe72692c2f90775 0x2cc55246dd8dba 0x373e02181469b93 0xb8a6b1c28b1ac5))) (q (q (w 0x14343da4dd18172 0x2b525a7cb4f0b02 0x1ec256ac7fb19f6 0x31c663887a10916) (w 0x11b26e9c48d0f59 0x2564520870d09e6 0x5545094dd79306 0x1264286891e9427)) (q (w 0x24da6f0c5830b02 0x22c5204e0185ca 0x383e24688b89c17 0x9fc70bc2ff05bd) (w 0x30f61438c3c9c4b 0x712717c48d0f49 0x38ce08e8e318132 0x38d6181823d05c1)))) (q (q (q (w 0x361271bc2f1126d 0x134c3974d85801a 0x1ca4278852c9c73 0xe941d08d969c77) (w 0x10fc04a8ce49c7b 0x14bc5ed84bf09a2 0x285c1fc89770a5a 0x1e1457c86af14be)) (q (w 0x872672c1550a92 0xee41b1835f0736 0x20fa71fc2f112fe 0x2482720c3090616) (w 0x242c42887fb19ca 0x21146724e43916a 0x24643fa88ff115e 0x2b362868acc9c8b))) (q (q (w 0x297c4c18e3b1591 0x284e2a48a129c77 0x2b24390852709f9 0x39264c18e4794be) (w 0xe22725c4910de1 0x2424622484b9096 0x39361d28d56988b 0x2b565a7854915a9)) (q (w 0x2f4a5a7c5c10c31 0x175c5ac4e4f8cf2 0x10dc2ee4b5980da 0x2234046879c9ca3) (w 0x248461189149ca7 0x21b45b288669847 0x1d5a42dc85f10b6 0x152c37c48678cca))))) (q (q (q (q (w 0x58c71d4e558a9a 0x16042438e549caf 0x19e44df8b9b129a 0x32261c88c889cb3) (w 0x2fb26abc3ab1aad 0x2fb672781c306e6 0x393e4628cff1185 0x396e3fb8cff0fe9)) (q (w 0x39762ca85910c81 0xd7c1b183950439 0x292449b8e5f8dea 0x17fc1db4e61892e) (w 0x5743784e639caa 0x399e33c8bda9ccb 0x38ec57c815d1c95 0x14ba725c5050a16))) (q (q (w 0x2be450b8e69887e 0x1fa2735c5470f0a 0x233c41888cb19ca 0x6c2736c8d9114a) (w 0x1c0c64e6f80ee 0x356c6bd418d800a 0x34144824e71801a 0x39d61a1883e9ce7)) (q (w 0x6b2737c3ab1cdd 0x15562aa8e778226 0x261273cc1110281 0xea40d7498585de) (w 0x151c4b14e7b8222 0x1bbc388849a9cfb 0x198c7238bd28e23 0x29dc48d4e4783d2)))) (q (q (q (w 0x3a0608f8ac89cff 0x2fb60f4866317d9 0xbc448188b10d29 0x2dee1b68b7a8d2b) (w 0x1e42345c68b0249 0xcb438d4e83872e 0x70c1b989569d0b 0x2f4c5f686791646)) (q (w 0xe4c04c81e90cc6 0x2fb61938dda92af 0x2547158b2f1d01 0xc2c2e08da29bb7) (w 0x3a061958b429b47 0x3a1e0bb81731391 0x5140a0840f1671 0x38de3308e36881f))) (q (q (w 0x1dc14385ef057d 0x7cc0fd87908bdf 0x3a2e67589149d13 0x24842a484b914d5) (w 0x1bea746c8db0ff6 0x121c7134e8f8252 0x14bc58a852c9c4f 0x3a461ef85aa962b)) (q (w 0x33fc2f5840b170d 0x14c3374c8b9916 0x198c0fd89369d27 0x24007875e9d2b) (w 0x2b0c39e4e97801a 0x5b45614e998cee 0x3a760f98ce89d37 0x352a74fc55b0ca1)))))) (q (q (q (q (q (w 0x121c4ac4ea184e6 0x3c39e4ea38a16 0x1f9a752c00d0012 0x198c74e4ea783e6) (w 0x3aa62a286f89d3b 0x26c43f24eab8a8e 0x392e7258a5e9d5b 0x1bc2757c78b1041)) (q (w 0x121c11b8eb18966 0x259c27c841f082e 0x14346d28c2f16ea 0x277c32b870b07be) (w 0x39ac37c4eb38f0e 0x2540de81bf0ce2 0x348427f4eb5811e 0x16d45a54d2189fa))) (q (q (w 0x15143b786f91d6f 0x47c52f8ddb0ce2 0x2540478d21037a 0x277c4a887750a1a) (w 0x6ec7344d218f0e 0x34842a38a5f0afe 0x25443c28735142e 0x7743f241bb8a1a)) (q (w 0x2ba61398ae88aff 0x1942690c5490fc9 0x15245594ddb867e 0x39a621085309567) (w 0x5dc4144eb982c2 0x3af61558d849d77 0x308c4644ebf84c6 0x220c55987e29847)))) (q (q (q (w 0x230c5b2890e9d83 0x3b1628689549d87 0x3b1e44482731235 0x3b264428273122d) (w 0x2ad2607cc0f1109 0x104c3514ecb83ba 0x3b362cd8d1c8d47 0x1b5e13585e10dad)) (q (w 0x3b3e3f985871981 0x2272768c50d14bd 0x1f0a769c7d503f2 0x1ee276ac1e903c6) (w 0x239a76bc1e903f2 0x3922723c8d71c8e 0x317a724c50f023a 0x2441b4ed98752))) (q (q (w 0x3a9276dc00f001a 0x122c34e4ea5920a 0x30cc462469d9c66 0x1a841ef89109c67) (w 0x232234ec0990d3a 0x2562350c7c70a3e 0x8346134edd8916 0xbcc30682cf0b76)) (q (w 0x221455e88e68b77 0x3b6e4708eda984f 0x194276fc51f1111 0x7dc3c84ee18346) (w 0x22626cccd990f6e 0x3b7c3e04ee38b5e 0x1f1c61b8a549dbf 0x1ed474588da9dcb))))) (q (q (q (q (w 0x2b244ef8b129d17 0x3b9e08e8b138f0e 0x1e1c52089df1641 0x3ba62188b909643) (w 0x2c864ac84811641 0x78c52f85431dcd 0x78c34e4ee78a1e 0x13745d7469d8a1e)) (q (w 0x25ac24a84470eee 0x366c52f87870b5e 0x3bae2f58d1c975f 0x1e62776ca831a81) (w 0x156c65f838b0aa6 0x12343d9455382f6 0x2645e84799918e 0x2d165a2883297a3))) (q (q (w 0x3bbe45c85490fcd 0x25a23f0c7e11925 0xd0c1944ef18b5e 0x321e64388789de7) (w 0x122c2c28ce70e69 0x1f8c0aa887899cf 0x16ee00f85ba9deb 0x25ce17989731861)) (q (w 0x912544c5af1511 0x1b4c48d4c31806a 0x56c2dd4ef79112 0x29040e182cf02be) (w 0x79c04482f30932 0x1b1454489830cf2 0x16ee4a886af0ec2 0x1cea77ccc0b1821)))) (q (q (q (w 0x24f43f54efb85e6 0x161c4be4efd956a 0x54c3fc87f512fb 0x2a1277fc14d147e) (w 0x3c0e2098f0184e6 0x24743fb8ce511cd 0x3c1645888491206 0x3a5a783c2170bbd)) (q (w 0x12643fb4e978fe2 0x11f46384f098f22 0x2746024f0b8902 0x1d36099874c980b) (w 0x1cf2786c17f09e9 0x3c3e39887731de2 0x3c463da808d1191 0x7526c8cd910f65))) (q (q (w 0x11446774f138162 0xaf615e845c99df 0x36e222ec0bb1a59 0x4b46c04d2d8582) (w 0x36be1068dae9b03 0x3272617c571185d 0x15b46464c9d868a 0x36e63308e08991b)) (q (w 0x21624c3c563130d 0x15a4765485983fa 0x38262b78eb88ad3 0x25026fac1ff1be9) (w 0x15c46d240ff81fe 0x2506330897e8ae3 0x3324bfc567159d 0x196c71340cd8cb2))))))) (q (q (q (q (q (q (w 0x17be18485ee959f 0x28f2544c6591511 0x8ac3aa4a3d9a0a 0x337e0be8cde8eab) (w 0x179a6aac1031aa9 0x164c31845e78b26 0x1cee32f873a8c63 0x380a6d2c56b1b6d)) (q (w 0x8047164db78cc6 0x284e2b18a129c07 0x37822bac5751865 0x158c38f45658aca) (w 0x154e1d385528e3f 0x35f2619cd690719 0x15cc5cd4d698ada 0x117622e8d2a8ae7))) (q (q (w 0x5a5cdc6611c7d 0x158c6724017841e 0x25fe32d897e8ac7 0x17ba567c567159d) (w 0x15b465d43a38746 0x15be2b78dc08bdf 0x284a2b5c56b0ed9 0x15b458a476d83ba)) (q (w 0x109e2b384268adb 0x23222b1c1dd0ac5 0x123423545679d16 0x2c560338af09427) (w 0x85a01cc3cd0071 0x2daa65dc1330262 0x293426584e107a2 0x22cc43188a496d7)))) (q (q (q (w 0x8641c74ce5877a 0x35f606688e69a57 0x1cca158c2b11b09 0x28146ca89b91572) (w 0x346255cc181029a 0x25644c08f090932 0x115c4194d1994be 0x193427685610796)) (q (w 0x1fd222bc22f0ca2 0x18d2276c7f91d9e 0x27942b0c64f0bea 0x8cc1ac4635845e) (w 0x37862d78efa9b83 0x261a713c2ab0529 0x2c58a4b07960e 0x18343838c2e962b))) (q (q (w 0x35e66bc88148e0f 0x38b63da85150f1d 0x232271fc61f0ba9 0x47455a4e8b87be) (w 0x3b2417987ae956b 0x4cc53d42f384e6 0x332e6658f0e9d73 0x341e19f8d0706b1)) (q (w 0x2084765c3df11c5 0x32ac4524ecf89fe 0x3c2619382189957 0x21de43b850d10f5) (w 0x236a5d5c0031755 0x2cc6a04c239846 0x1fec55a881c9e1f 0x2ad646d87d91112))))) (q (q (q (q (w 0x3c562d380230791 0x35d640c8d751029 0x258e2d985b112c5 0xdea78bc59f1821) (w 0x11ea78cc2df04d6 0x2044c94f1b85aa 0x3c7e36289969e3b 0x35f64718d7d11d5)) (q (w 0x206440e896b1029 0x26664cc88169e43 0x365a03ac07508bd 0x27b64f68d3f0a1a) (w 0x23d2772cee51011 0x3c8e48f88d70a1a 0x2222353c6a71569 0x15244754ab590ee))) (q (q (w 0x3c9e31688469e4b 0x3ca66ce8d891019 0x3612795c1e713f9 0x8f466a4f2d84fe) (w 0x379604f8de49e5f 0x1ef4798c3651289 0x3cce39888290e7a 0x3cd641483650f79)) (q (w 0x3cde76a8ed71009 0x1e7212dc25b0489 0x5f427a4f3983ee 0x250477186469e77) (w 0x1cfc39c86ed0eee 0x208469b4ee38b0a 0x2ae60b78ab89a6f 0xc9c0988cdf06b1)))) (q (q (q (w 0x318c0fd8c8e99bf 0x3cf60fc87bc991f 0x323c0e8818118d2 0x3cdc79d8f3703ae) (w 0x7e43e04f3b83ae 0x3cd46654f3f90e2 0x3cd60ff84f49997 0x3d060568d0f08f9)) (q (w 0x22443e583651de1 0x323c0e94f4391c6 0x27e27a2c1d7025a 0x5bc4da4f478402) (w 0x7a43fb88191e93 0x27e47a24f4b83e6 0x2a45604f4d83ae 0x45c27f80849583))) (q (q (w 0x3d466868f449e9f 0x1cf27a9c0a11a81 0x37d46904f559bea 0x4c44478f330e3e) (w 0x5f455c4f33822e 0xe341d28e709eaf 0x1c7e2a4871e9eb3 0x31861c78d7b18c1)) (q (w 0xe9c59d8bed1051 0x3d6e7a68f3a97db 0x10cc7aecedd1119 0x227c38f889115e2) (w 0x37d43f28f5f911e 0x45c63481311052 0x125404a8e649ec3 0x2904564862b0a8e)))))) (q (q (q (q (q (w 0x39964b58a5f1b36 0x3924446858d1121 0x404427888f0d3a 0x4d4005832701fa) (w 0x3bec3ce8f61100a 0x1f0c28f88990b5e 0x2740ea4f618692 0x22427b2cc691ec7)) (q (w 0x1a74724888d1836 0x3d944028349111e 0x3bec3ce8f611052 0x1f0c28f88990b5e) (w 0x158c448469d8692 0x5dc0c48c1b8fca 0x3d94402869d1ecf 0x209c44a888b1052))) (q (q (w 0x22642d78efb0f3a 0x227c1a487c30a3e 0x2ac0ea469d9ec2 0x2a645e14f6998d2) (w 0xe2c7b5c4311533 0x39244488187109e 0x339c4468f69100a 0x1a740058327111e)) (q (w 0x3bec3ce8f610db6 0x147c44c85af0692 0xe9c5f4469d8f86 0x7b479b87e518d2) (w 0x1a763e1869d03ae 0x2fa63ce8c671df5 0x16bc63489b50402 0x1c9c0d84f619132)))) (q (q (q (w 0x1f941d3820300e6 0x125437c4f5f9ebe 0x366c554862b15e6 0x161c3c2896b14be) (w 0x19c40508d411136 0x339c08f8121111a 0x2254445888f1ebe 0x16bc77d879d104e)) (q (w 0x20a4026889f1132 0x158c7b588909ebf 0xe9c67387e5111a 0xc9c427838b111e) (w 0x22544458f5f0016 0x201444f86db104e 0x3d9a7afc3491ec2 0x3d9e41388951116))) (q (q (w 0x20a40c381731835 0x222c44f8f5f1ece 0x3d844028827112a 0xdb46e74c1b8692) (w 0x3d641428e709b9f 0x306e6338c1a9ce3 0x8645ab8285103d 0xe341c583270646)) (q (w 0x7743f28f59874e 0x3d7e0eb89b5100a 0x7743f281731d75 0x3d7c75dcc69100a) (w 0x1e3a34ec69d1836 0x16bc4a28efb06ca 0x25741b28ee29837 0x230260dcc1b0fa2))))) (q (q (q (q (w 0x39943eb4ee38866 0x1f2c3e287bb0f9e 0xffc2f086529ccb 0x18a42a183911ebf) (w 0x25ac52f89370ec2 0x3d9e1788f6192a2 0x3d9c3e883650d6d 0x244a35bc69d0692)) (q (w 0x20543f988e30ac6 0x158e42088ad11f6 0x8227b4c3911c6d 0x73c04e80651766) (w 0x14346664bb383aa 0x373235bc6b7199b 0x3cdc3db8f6b874e 0x1adc0eb81f303f2))) (q (q (w 0x31c44c746b78d3a 0x298a4c7c0b100ca 0xe3c1c5826b0722 0x1cc46f080109edb) (w 0x2044c78f6d064e 0x4b44da81d50402 0x20324c7c34905e2 0x378640d880b1d5e)) (q (w 0xe2c14782851ae5 0x1a747b48285871a 0xaa41ff4d738692 0x24dc3b085490dba) (w 0x1ff4406895114be 0xd7c1b182f11022 0x25c41ff4f6d928a 0x1ddc3b18971929e)))) (q (q (q (w 0x279c37386e90a86 0xe327b7c3910772 0x1db43af83a7042e 0x85c5f8838e9ee3) (w 0x3ad41664f738252 0x1b1408f84dd092a 0x3dc44b58a5f1b36 0x82c37088370d5e)) (q (w 0x9ac19389b90dee 0x3db47b7838d0716 0x3db61a482f106de 0x1cc419384690715) (w 0x11a61a482f11eda 0xe341c58327042d 0x214c21888c09edb 0x25c42c287310916))) (q (q (w 0x1d8c4df853d0a7e 0x1ba437585430eee 0xe441dc89e70dce 0x263c6b984691eda) (w 0x1adc1a4869d05e2 0x18a42a18f5e88d3 0x25444b58a5f0ec2 0x158c7b486e78692)) (q (w 0xd240c081770312 0x158a374c4690d3a 0x1b9a4b8c73102e6 0xbc47ab89711ede) (w 0x3d8439846e78692 0x11a437486e7030e 0x11a61a4869d05e2 0x1b8c1ac89491631)))))))))) (q (q (q (q (q (q (w 0x9ac6c283b906da 0x35ec4688391074a 0x26e41938f6d071e 0x1a741788d7317de) (w 0x11a428686b70692 0x1ba6736880a8dcf 0xd240c081770312 0x5cc0be86e89293)) (q (w 0x1b9c4a489b9030e 0x11a61a484690a1a 0x1adc4da8f590fb5 0x11a40f481f303ae) (w 0x5dc3ed46b78d3a 0x4b474746e78302 0x5f40b7875e9293 0x1f6c0b986fa92e3))) (q (q (w 0x7a435b86e712e2 0x11a634e846903e6 0x2cfa34ec78b1acd 0xe344a883910dc6) (w 0x1a744738af100da 0xd9400588d7123a 0x2aa42948a848d3b 0x1e1456d8ac9123a)) (q (w 0x2d5c1c6891704d6 0x239c3b687f7074e 0x1a7608b869c8d6f 0x151c2a285b50df1) (w 0x46c56d89690ce2 0x212447386b70232 0xd9402689031162 0x14fc2a18ada8d6f)))) (q (q (q (w 0xe446db46e780da 0x206435b86e7071a 0x1f541b2869d1766 0x11a4488889d1276) (w 0x2bc42198e328d3b 0x4b479188191c8e 0x2c44e8349022e 0xa141c88e948d6f)) (q (w 0x22745618e990f62 0xa12373c4690016 0x3aca142cf05074e 0x245c462876d8132) (w 0x235c57884370866 0x2c48188b11092 0x1b9c40c8285123a 0x24441a4869d0d6e))) (q (q (w 0x175c325428588d2 0x150c4c086290a7e 0x6461b287490322 0x3d1c04086bf139d) (w 0x25b41dc469d83aa 0xf7c60189fa8d6f 0x104c21888c50186 0x1fc35b86bf1532)) (q (w 0x1a7440c8f051406 0x1b6c1198ad104b6 0x1f541b6812906b2 0xe941358d850322) (w 0x235c7918391074e 0x3db4427838f1af6 0xd24142873d064e 0x11a44888905113a))))) (q (q (q (q (w 0x64678288188187 0xd240c081770312 0x5cc0be819084b7 0x30c12d873d030e) (w 0x3b4a061c4690692 0x227406181d71e96 0x3ccc5d740c388d2 0x3bec3ce88951116)) (q (w 0x6461a488990b5e 0x96e446854312c1 0xa164488ce714be 0x38da0c8c0850322) (w 0x37d47b384699452 0xd2466381911836 0x39943dc41918186 0x238a34ec94506ca))) (q (q (w 0x1ade440881515a6 0x3b7c6428ad30f71 0x1a7635b869d0a3e 0x64600581910269) (w 0x21c44028ad30509 0x3d9c35b42858a1a 0x150c57246e78a1a 0x1e2e2a0853f095e)) (q (w 0x23024b6c50d1ecd 0x1e2c219896d1dba 0x21428682850dce 0xd2408b8191025a) (w 0x16bc4b941918186 0x2f1444c87790f3a 0x2c463889250692 0xa1600581d5013a)))) (q (q (q (w 0x19c4373c4951d51 0x147c08c85850b02 0x1cc73782608f17 0x15243f2896d8406) (w 0x16142c084810a86 0x3b416489e292e7 0x146c1e48eb5145e 0x1f0c4b9850d0a2e)) (q (w 0x2af404080950f16 0x19e43a3879d1326 0x1e1c2dd8e6b0e6a 0x58c56989511306) (w 0x226443888051122 0xd244458895104e 0x3d9c1a443c9809a 0x12443c54973999a))) (q (q (w 0x250437589bf129a 0x205447183650236 0x22b447d89350fa2 0xd2434e89731082) (w 0x2845a0411b809a 0xd7c2c98cf28d3b 0x1244494892b06c6 0x268c3a3894107fe)) (q (w 0x1e1c71b86e30ec2 0x146c2d782f112a2 0x25b2375cf670a2e 0x150c24088c10142) (w 0x297c6cd8edd0f5a 0x16ee45683490b76 0x9840228b391cdd 0x16ec3f9493581ba)))))) (q (q (q (w 0x16ee1a482f11616 0x16ec4b6c50d0109 0x1bac440881511c6 0xa141a483c90236) (w 0x96a08dc0c30322 0x96e6338a5f1dba 0xf261a4896d1ecd 0x150c2ad8a2913cd)) (q (w 0x10cc5e888c08b77 0xbc42dd853f0826 0x96c1e4881512da 0xd240c882850236) (w 0x39dc1eb411b8186 0x24d4251849f1672 0x11b20c8c0730142 0x310c446848b18da))) (q (q (w 0x20140ee87e50322 0x2a243ce89d71e6e 0x25444c187610e1a 0x75c1a488971132) (w 0x26d44eb878e850b 0x122c14888148793 0x1f6c40981911012 0x7e41e48f37186a)) (w 0xbc40f981fb03d2 0xa160eb8349050a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,24846642993039092099235815724867576661325478240270),(28,117112015798416),(35,954875282531164297),(36,977373487780929670),(37,109412682498185),(52,71032804635591001771688075),(56,386605299826214757733571640212996262854666),(58,71334740861516989502693515),(66,1523798),(67,100949106390483070995275783),(97,594267742559120006243353895006),(101,12987016787981905813536),(102,13577348635934797389872),(109,53199119357155448965939336),(122,916177787583101432530488442964),(127,103366643605651),(141,326699986076844513642091730512988062072864),(167,123615100178952994481725446),(171,95),(180,1825580289944514897476308764278790),(197,837756402579759239),(198,981871590655615111),(199,981886983952629915),(200,39881464775496879208936795360258564235),(207,18777373889419200718953653516160606242),(221,95792025181533057869450124081160874152893710782947343),(228,5866762749257175728218),(239,10551929440373620023313),(261,80273610948643),(266,91819019944070),(267,94018043199622),(268,98416089710726),(269,124804368777350),(270,14905419600110310195234),(271,92918531571846),(272,95117554827398),(273,99515601338502),(280,194621209362531),(284,1324083581899038726),(285,4036587345214876296287292840751223722029154338),(287,792729753027199111),(290,95668787273862),(293,7302553858654636807934968194465862),(300,101716571013289),(301,4442229030746710827020440943722528),(304,594274089419844137426158207116),(310,2170465435547780508135207559380998),(316,163425616307353245215308726278),(317,10994736874783114616842),(318,747805852612901954708832616486),(322,39880369394146058572808192216359747617),(328,38690090848697360352673840),(329,1053944579064430763),(330,1053937981860438154),(331,1053944578930204810),(338,212523165492200682788326650029407069528578917757329434),(344,1067478468093370536),(350,130302598029450),(377,594281947880267333963476230187),(392,131953275027600),(393,128650578780224),(399,1378133375302656018),(400,1378164161628233746),(404,102266662445202),(414,102816753819818),(420,11677712430),(422,103366643884202),(430,96718788228419618550841369),(435,247607352773352924822072737816),(442,7505387856700126030729720984199195),(465,8892389092256384262289),(487,1876185),(496,16617195862012337906097615703833329682),(499,1878064824006098994),(500,12027736546106405347334),(501,6775131975356348764950071230414920),(511,111225640025577860217970735),(512,1085492868750647441),(518,15638143188),(519,564567457854789595003329101972),(526,2028466290842674116885172300431366),(529,12175256455500821782538),(530,12175328513094859710474),(531,4549806655356813774617112663118893514687528970),(533,1058459725644046478),(534,129207784661197),(549,1000292125770471208420668547106),(555,8892393612899448692892),(556,1067478470241165512),(558,542280608987406333387218239518),(564,460560846890550012302047174688),(600,2028466291749516060052333485178886),(608,31243321878943707634555287773012210295862385197087),(609,12470512453668838203410),(620,931043344366741608341088698420),(621,1058448728716075162),(630,109416420453971355838570524),(634,87971601793171),(681,14698373277),(682,66196547657538609962229900),(684,1026942225773822109),(688,8892357585202746720437),(689,65892287042756499699671087),(690,871582327928887973896339587089),(691,12323352861934109859887),(692,10551974491763392094230),(693,34760233285634986286137366),(694,57491443542417847953778846112267059206),(695,86441553675605619815735313),(696,100949106358957323512569887),(697,8296213655892576140887563882962958),(698,4722722293080878473238),(700,111225898316026437949849648),(703,702614872478982175),(708,194620672491619),(709,15637995687),(710,1058466323049865370),(733,36724365691806026506443886842205306912),(734,2271889873848535090615370251567138),(735,13282196226605859799080),(737,16108036296),(738,16108036264),(739,15638003880),(755,32947139713123221101887532),(756,1639371844329504812),(759,12765628834750780792858),(760,15772115117),(762,16175038669),(765,1080994218401956011),(767,1012671525831125987456742391842),(770,2596448044912654372142095438118944),(777,1639371844329496620),(778,8892393620597305114769),(792,33853944681719847509622818),(793,112443752355270242096021554),(794,1085487920142844085),(795,16443408564),(810,932333094467477639),(811,28455207006),(818,14351864145614343323654),(819,113813010628742),(820,14499438098204019736582),(821,14647012050793696149510),(822,14315123789751604543522),(823,14942159955973048975366),(824,15089733908562725388294),(825,15089887040847405711394),(826,7342632900436203716742),(827,1080959577744744497),(828,3514655),(829,3547451),(830,986391134678106271),(831,8892141388778314014750),(833,3186959),(835,3514641),(836,3186967),(837,14462634676551925514246),(839,8633913992795529773225),(840,3514649),(841,3547417),(842,4867939252799351648780355394158598),(844,3416349),(845,3514653),(846,1058460275534078091),(847,2842911),(848,927825092632322126),(849,61357154665405053803905041),(850,2810177),(851,460561452940105008632413536288),(852,3568546647687712776216950294539733212112158752),(853,14647165183078376472610),(854,14794739135668052885538),(855,28992077918),(856,3187015),(857,94018647244934),(858,3186983),(859,539798078008785524238565244950),(861,2711851),(862,1630433364417462346),(863,1080943079768596527),(864,3481903),(865,2744623),(866,3547439),(867,3186995),(870,2373289537025348956958685693108242),(871,720663362090942603),(873,38689574254271261716135983),(874,932336942758183047),(875,586835264922934209310628372494),(876,232760536037143348928926007322),(877,227),(878,247606446115881701997610811420),(880,80273610948675),(882,132505110683753),(883,8275502922965484606513433308397634),(884,4421956529801308100941623035551776),(885,2596448044912875746585077369659424),(886,3547457),(887,14647165200672710262850),(888,2028448957264014187361744988487686),(889,3318109),(890,14942313105852063088706),(891,80273610948709),(892,15052993570294320398402),(893,711649014735487006),(894,123616834470152191827386402),(896,262473514573395310948597170186),(899,2596428235152164041324071425015822),(900,26599578134329822517215302),(901,3481935),(902,3514703),(904,2271877489007275099306782794203152),(906,3187027),(909,4427475311459307946008),(910,27506309415048039130251290),(911,2596433184796258281169245700333590),(912,3514711),(914,3383643),(915,8154037394664548139040),(916,3514715),(919,247616118703174372530829410332),(920,80273610948710),(921,80273610948722),(925,279805884528897659532103385105),(926,1080944184179867760),(930,8080624275417260540046),(931,3449191),(932,36573585135081779058147353),(934,87971601719431),(936,1085481323139809415),(937,936862535503962271),(938,16174776493),(943,702641815480746012),(945,3481969),(946,3481963),(947,986376289995956366),(948,936862535503896711),(949,3449203),(950,95792025192688875485107523744045484768686151850803231),(953,80273610948728),(955,3449209),(956,716152614697943104),(957,1053922586415644778),(958,1062970472500002995),(959,130307833077937),(960,508960090381549647),(961,3383631),(962,27918336094),(963,28186771550),(964,106393515631670464040673360),(965,144810829538255575224026027499655208966180729988531012631309402118),(966,111227595520068409375907920),(971,936862535369744523),(972,927820695726727249),(990,684627416971264024),(991,4722789854223926640666),(1007,1080966170519486496),(1008,1099010266178748593),(1023,122408203798455938494070850),(1024,936862535235256395),(1039,1080992566047309996),(1040,12618090910408166268950),(1042,837749804301860922),(1044,80273610948672),(1045,316940156329556390618482655263),(1047,927821796849270862),(1049,1085497267870892232),(1051,981864992377716826),(1053,837728358858350635),(1055,1026919683100868776),(1057,96718788228419618752167965),(1059,2454431560583041301546289728946210),(1061,8633923006042299809964),(1063,8633918497494601515146),(1065,1053958323832209555),(1066,87971601784974),(1068,716158662683549838),(1069,103371201285304118458114094),(1070,1072104436920664117441204715567),(1073,12618090910408166268998),(1074,67963555842068352477073370509482319890),(1075,13466420430076284846086),(1076,932333094467453073),(1077,111611974123661),(1083,102262702284858),(1169,1639370194860736556),(1170,95667176218673),(1171,12322934001327489499206),(1172,196819561537603),(1173,196819561537571),(1174,113813011112078),(1175,21542994014),(1176,2596381181642057859973874815516686),(1177,7584161888),(1179,4722789856972772868128),(1180,10589007594799740878880),(1181,131951596798041),(1182,10551947470165694996502),(1183,708167595791306944670606041110),(1184,11806425149669892284448),(1185,1085492868750647503),(1186,299615645461891771489036132384),(1187,837722313356206107),(1188,689133765377703966),(1189,13577312604388730871887),(1190,12986944725439260139551),(1191,13872496542763753201752),(1192,27717009502),(1193,4722789854223926706202),(1194,4722911482202540408888),(1195,136129065564566394709447286690768507650079),(1196,4722803383716452892704),(1197,316932297315501115712523730970),(1198,1080943082252017745),(1199,8855148803293056737310),(1200,990912328437547147),(1201,18777475348516194467834805788690710562),(1202,3481959),(1203,38689869460746878073749542),(1204,4722911475605470642232),(1205,4464634545523806421080),(1206,102262702350425),(1207,1058466873409683663),(1208,6899798441129537486876),(1210,1026937277300465809),(1211,3547423),(1212,1058448728514674830),(1213,269902968788123804504984715298),(1214,916185044975410292786373419111),(1215,12987052816778052313120),(1216,8855419025868775497821),(1217,28723642462),(1218,264946673867810079443064709137),(1219,12765583798204147130397),(1220,8855139778499468304443),(1221,114363101986887),(1222,1058442130840871051),(1224,1914089222441615402),(1225,10551947470165694996494),(1226,86441775180659589822799886),(1227,11142315338119512449038),(1228,747786512751789650465547075598),(1229,86871082803233),(1230,120410483581133),(1231,38689205287875585987829785),(1232,911162559004888571988586995760),(1233,8356652372349728772538716756770848),(1234,34458075442046894512341010),(1235,1085492868482179272),(1236,16375980203),(1237,132506923630800),(1238,7490080713748104462364),(1239,132506923581642),(1240,103914385440826),(1241,102816283861146),(1242,87971601793177),(1243,932341340871843994),(1244,80273610948694),(1245,38689869460746878073782314),(1246,6235720156976914792584),(1247,3514721),(1248,2892097),(1249,2596388618048186549767876863672352),(1250,3416379),(1251,255041945144283802426570653710),(1252,80273610948704),(1253,6862904954082770862138),(1254,120410416455834),(1256,5866722219609308266574),(1257,14765433011),(1258,932356186829086879),(1259,720663361889640587),(1260,96722773423235416013013024),(1261,199018786103370),(1262,1876188),(1263,3449175),(1264,3383639),(1265,4722789853673566847002),(1266,125359158419656),(1267,240188780772721979183956623392),(1268,932333094467485835),(1269,932341891634380959),(1270,98967590600793),(1271,14315123807345938333762),(1272,1876156),(1273,15839469781),(1274,788217906391629963),(1275,720663362091032723),(1276,842261101920067731),(1278,106389641527148872540094481),(1279,986391133402873998),(1280,120960977592525),(1282,842260551895662682),(1283,1058448728581857446),(1284,788217356300238987),(1285,842269348257251467),(1286,1058466322915647686),(1287,1062978718233223343),(1288,932341340804694166),(1289,100948885029553636389298190),(1290,2892111),(1291,3416411),(1292,34760011924706101771681818),(1293,1966209),(1294,129),(1295,936862535235526795),(1296,936862535571275915),(1297,8634058125577939419334),(1298,981847947531182163),(1299,119853613244499),(1300,837755299443515453),(1301,837755300248821821),(1302,119852606578752),(1303,13208413754460270542886),(1304,8633787858466026315806),(1305,1053929181136314398),(1306,1053905541636317280),(1307,981870487116439579),(1308,842269899086766219),(1309,932347939015483531),(1310,132506990280872),(1311,837756402579324955),(1312,4722789838828884639758),(1313,8892357583554284716208),(1314,1062978718233125003),(1315,131955691233424),(1316,96718788228417968880746513),(1317,6494024117452704669832),(1318,8634062630277010899082),(1319,102814673166397),(1320,833263249520951440),(1321,102816753819802),(1322,10551929440923711389721),(1323,2028404384168011861222355525255174),(1324,113643749955256794804297784),(1325,6862832853051513225232),(1326,3416435),(1327,4722803383716721393696),(1328,11142315338119445266446),(1329,316932297315451575566866841614),(1330,101166211055667),(1331,101165136502823),(1332,1026941125658230984),(1333,4722789871818260496410),(1334,936862532081139847),(1335,986375739971518560),(1336,8633913992245169733770),(1337,4722848418613416312911),(1338,657603620183785518),(1339,837765196256469035),(1340,1085496718115152076),(1341,932333094467453063),(1342,129207784136843),(1343,1058466322848465038),(1344,8892393606303452627088),(1345,129207784038539),(1347,13651581469692323971154),(1348,111225640025575111036100625),(1349,132506923581610),(1350,990912328639144083),(1351,1058448728581857422),(1352,6490915805475910866104795175256096),(1353,134156593750236),(1354,8634067138824709456076),(1355,1360181105307025455),(1357,1099010266179010764),(1358,15839494325),(1359,13873055053439984148568),(1360,103915594293390),(1361,132502963167313),(1362,96218677321870),(1363,8633913992245169840270),(1364,3416427),(1365,7626978365443625745080110658355225),(1366,14765490285),(1367,14764843069),(1368,16443400338),(1369,104576031436796394391986205),(1370,12482977850),(1371,114363102093451),(1372,36225256089446624154311837075582418976),(1373,262466865186225991416331452422),(1374,86441553765684210439553055),(1375,129207784562893),(1376,788217356233130129),(1377,5866758253904959512715),(1378,1012661248707141040212998701062),(1379,846779546028163211),(1380,4722789838828884672534),(1381,102815746965565),(1382,316949223642192431604954300445),(1383,12987052816778924777545),(1384,97318457368710),(1385,38689094625413994817773590),(1386,58490210377195468961222999921570537504),(1387,16616688747293212372292601788047179791),(1388,1058448728715903115),(1389,3579091739248066830361),(1390,114363102478471),(1391,123615100291544634567647238),(1392,114363102478536),(1393,13208413754460270772294),(1395,936862535235461255),(1396,94904624852840169098043423),(1397,12765561280205473407007),(1398,16376496221),(1399,500915750973232424705161973518060919259202),(1400,8080583734224185606283),(1401,1630361895557636173),(1402,8707921672962785788108),(1403,316949223900419812743660896288),(1404,4722803383716721328160),(1405,132506990280809),(1406,100949475365906288218857546),(1407,851278747542053002),(1408,106393183441624262893043744),(1409,10551893412126692425745),(1410,8296213655892576140887563882840074),(1411,38689205319406831498911773),(1412,1053937981860438159),(1414,981886983818403975),(1415,10552181676587771748378),(1416,120960977158227),(1417,4462672369229669101747390197784598),(1418,986391133067272331),(1419,4722789856972772933664),(1421,792729753094414482),(1422,8892389113699881304268),(1423,136128068501605072126751667825461470355462),(1424,4198775729925872345012668186484758),(1425,117269494144196338226946082),(1426,2068998919981883390543564107759622),(1427,120960977551387),(1428,120960976511003),(1429,132506923532469),(1430,15839494356),(1431,122407096840658888262115334),(1432,1062978719844114637),(1433,901329760518984575619112189995),(1434,986391685037965469),(1435,1777869),(1436,125359158263965),(1437,846779546028187787),(1438,1639371844329545772),(1439,11806353092076122865689),(1441,122105197422654854925770786),(1442,1085497267870990544),(1443,132506990485703),(1444,132506990485680),(1445,931043344366741608341088960596),(1446,8892398117600668303566),(1447,1085481872895901865),(1448,12322848430735546228806),(1449,1000292125438272184708288053282),(1450,851283146058317978),(1451,1058449279075721355),(1452,130305953980587),(1453,102816485294234),(1454,63475173277808086433841299),(1455,120960977633482),(1456,103366625956794904088928263),(1457,136128068501605072126751667825461470355474),(1458,103367400792108542938767439),(1459,1053958875198742702),(1460,120960977158219),(1461,8634062628074497917066),(1462,8634067138824843673804),(1463,1085496717443973321),(1464,13761721467540317995042),(1465,13651113095329265180691),(1466,12618090908207934595091),(1467,4722888963654916227154),(1468,129207381631133),(1469,7969754636150751019153),(1470,797232803033186448),(1471,12766061181414520012826),(1472,8670811985642087702675),(1473,38689869442725882091987023),(1474,13356541691036068233258),(1475,1062974870412394684),(1476,986391685037899935),(1477,124806650757288),(1478,932332544577454225),(1479,1058466323519676623),(1480,8670987639222433071242),(1481,13208386729564038815814),(1482,13208765036330985783399),(1483,15839617226),(1484,1103511116020621519),(1485,67132504457827065467285634022837059613),(1486,6937391252185562137352696987500616),(1487,936862535503929483),(1488,1058470171206344843),(1489,16175161561),(1490,72846451628437177124905160),(1491,13355924648406880313355),(1492,120409073991837),(1493,163425616528745694349412614150),(1494,1666430276136091730),(1495,174244678749431240544524034151255879729184),(1496,129757137559709),(1497,6899798440580721328267),(1498,792729753027223687),(1499,1058449279075868826),(1500,15638003879),(1501,1085463729074946190),(1502,986375739837407374),(1503,932356186829086859),(1504,262466865186225991416331493382),(1505,120960977551507),(1506,2596448044912654372137697391542304),(1507,1085463728604979342),(1508,936862535235526815),(1509,70730204160228680669446282),(1510,2596388618048149642765631490359325),(1511,71032730812578761746538634),(1513,235301998436383),(1514,932341891634348177),(1515,103366643761299),(1516,1085497266528559277),(1517,10551947455322220896270),(1518,11806767457876792705056),(1519,1026941125658214554),(1520,1896072624640639014),(1521,1085481323207401670),(1522,1630433364417462314),(1523,12212194965348715659298),(1524,2920983929731889362180229329969184),(1525,132506990272685),(1526,842269348122902592),(1527,689133765377704022),(1528,98416425255046),(1529,8412701700842472407194),(1530,16616688737389691836617105506075492358),(1531,8633913992243559088263),(1532,788210208669253766),(1533,8043465016613079097377),(1534,7711671320714378879023),(1535,121510732496924),(1536,65289410746611903719719060),(1538,986376289995858059),(1539,1058470171944542378),(1540,13872474023115677761624),(1541,2089335797133173826439968242941962),(1542,1098998170074448028),(1543,8855274904080005603375),(1544,4722789847626051567654),(1545,15839207605),(1546,986404327542382734),(1547,120410080534685),(1548,87421308977238),(1550,14832787602),(1551,648565629703823407),(1552,87421510402063),(1553,8634004038396106489894),(1554,15637995654),(1555,5801363423756554586020167551287327),(1556,13651113095330943262770),(1557,129207784546474),(1558,927828394320977935),(1559,12322888959833724805134),(1560,109413085282471),(1561,66800641758581733673123996),(1562,10604380193),(1563,7600896314770914394139),(1564,8855274911783164182555),(1565,702614322387607579),(1566,1085496717980688557),(1567,12322934001327489499150),(1568,111228775972070390909116463),(1569,927828388952268815),(1570,98967590600818),(1571,1053946229137170570),(1572,788217906391597191),(1573,788217906391621767),(1574,986376289995923603),(1575,8412526042313250930856),(1576,15839232093),(1577,846779545692659851),(1578,846779546095444138),(1579,810742502202261534),(1580,87421443252359),(1581,15839232180),(1582,1080992566047310001),(1583,98967590600768),(1584,6899884020519587233856),(1585,788217355763310656),(1586,842260551761551502),(1587,6510288960),(1588,842260551895662656),(1589,986399381686542483),(1590,5302181952),(1591,833260500339073088),(1592,1080977169931051089),(1593,121510666330258),(1594,16174669997),(1595,129207784300717),(1596,788217356300238983),(1597,842269349196808334),(1598,96218677100679),(1599,716157561896435770),(1600,1062952878233460907),(1601,12081012907),(1603,981886983817895994),(1604,7315628093),(1605,1085496718114914480),(1606,12322906976431257542726),(1607,6457076578413041164321),(1608,510083890325488161882828259462),(1609,1099010266178748588),(1610,102816485359786),(1611,752189109372567687),(1612,1058470170803527855),(1613,8670811983991209574535),(1614,131957100322997),(1615,6457072074813548388382),(1616,788223404620783751),(1617,96768768532615),(1618,8892141388779454971934),(1619,1085496717980590253),(1620,132506923163821),(1621,188022797131798),(1622,1058466873409249419),(1623,65289410570967669760229521),(1624,1378133375638200343),(1625,4722848418062922276878),(1626,7490215850328657715346),(1627,576496490189815840),(1628,8043492043707663343646),(1629,94018915721354),(1630,11585037196439035723823),(1631,990912328639144093),(1632,13355929156955920621615),(1633,8043694749126906568850),(1634,1058466322915647630),(1635,1245273),(1636,10201276503),(1637,4868154682779227978201945288196183),(1639,5829855740962542395422),(1640,986380138286637190),(1641,83570534850647),(1642,96768768655499),(1643,711635268088307742),(1644,86867928883230),(1645,128104850071694),(1646,8634058125027780444298),(1647,842274297133392019),(1648,6936818041062713122950),(1649,918845935957803149),(1650,188022595977283),(1652,38689094508320405579890717),(1653,100949106403997718168330257),(1654,1582191371073917348503010435743750),(1655,128657693171867),(1656,120406858768467),(1658,13208386729564038815782),(1659,8670996655768945770638),(1660,51680335159311),(1661,7600761199081552486428),(1662,8744810635517526139046),(1663,132506923434160),(1664,981899631557959818),(1665,102266662445211),(1666,16175112368),(1667,6973698021711127167110),(1668,13651108587333000773682),(1669,8892393618396201476263),(1670,87971601817747),(1671,70730204160226477888061574),(1672,932339140640465030),(1673,702614872478982169),(1674,792729752087707787),(1675,108203177911593697836425286),(1676,4868318093886949531325047417536544),(1677,936862535503691847),(1678,8707921672960638042284),(1679,1085481323139948679),(1680,702614874425614400),(1681,788217356098846858),(1682,96718788228417968478093329),(1683,927820695659610193),(1684,6863017556718577172626),(1685,6899847980176219652230),(1686,131951059410991),(1687,936862533691826311),(1688,66497856869815823421874316),(1689,1058466322848489614),(1690,594282251329500161835642519694),(1691,103367327014139447355301910),(1692,128650444619881),(1693,564555066033151200969620537478),(1694,828760199716397191),(1695,98967590600824),(1696,129206508961931),(1697,8412701699739739078795),(1698,87421510377614),(1699,12618554794364461842454),(1700,1932164093352542230),(1701,13355924648408021327914),(1702,1058449279075877039),(1703,828760199716479126),(1704,8707921672962181816463),(1705,72846488553454369823391887),(1706,828758000223346835),(1707,132505916514461),(1708,13651113095330339184727),(1709,1026923531391565992),(1710,65893947393870761792094364),(1711,990912328102273181),(1712,1085463728873414798),(1713,8670811983992216232071),(1714,68915671606559082154393745),(1715,103367622207080622914215958),(1716,4722776353871411855374),(1717,8670987630975357599883),(1718,1878064824006230066),(1719,120410617364555),(1720,1058457525480226987),(1722,108207716346593874064752670),(1723,8080516174183870578843),(1724,927828390495969310),(1725,102816485359770),(1726,13577884622014814830640),(1727,986391133402144811),(1728,87421308977176),(1729,1053941280395296874),(1730,1026919682631098536),(1731,927840490828922958),(1732,981870484633411611),(1733,708167594684214036332414230542),(1734,981897975645864011),(1735,8892357580805304287377),(1736,927820695726317583),(1737,4464548966684787605536),(1738,8043483057952845250653),(1739,98967590600800),(1740,702645114417979425),(1741,4464548966684519170080),(1742,711654509138894875),(1743,6862891406993494630427),(1744,232756908816962640674497576974),(1745,1085481323140030609),(1746,100953939423923432374001678),(1747,3367548648892260790728930442054176270729756678),(1748,7464827993182210142120247191535660),(1749,720663361889624199),(1750,96718788444595699669393440),(1751,1819518574713471015),(1752,3506304),(1753,927794302950825999),(1754,132506923212893),(1755,436884902009831455),(1756,13577312602188029632529),(1757,711652310853885985),(1758,1085463728873529489),(1759,6936696433977169379421),(1760,101167016362023),(1761,711616023278788623),(1762,11806461196059701379097),(1763,797207507151290400),(1764,932341341543014539),(1765,3383424),(1766,846779545021571229),(1767,7969754632302258978961),(1768,932341341542989959),(1769,648574427944591439),(1770,1058470171944239243),(1771,2596388618048002032782592708960270),(1772,56825417187140972093513867),(1773,129757137510579),(1774,50180425894263872336332128754988285986),(1775,8670956117324985655441),(1776,65892286916637017495552022),(1777,788217906391629969),(1778,1058442681200550027),(1779,842269899086995626),(1780,1914089222441812010),(1781,932341891634380939),(1782,1058466873409659027),(1783,2454419179369444230804929025466374),(1784,70729798237268071574225031),(1785,113811266068615),(1786,87421711687819),(1787,1058466322915647623),(1788,67962582286403145218492458612442644486),(1789,986402681496125579),(1790,986402681496150155),(1791,117570471193471488694116358),(1792,6530723914526893768736),(1793,48060483615989428395319382),(1794,47283362340895),(1795,932356184748441735),(1796,12765628834200420605963),(1797,38689094571355955815170065),(1798,648571678427324495),(1799,8043708210992957235217),(1800,96768768688167),(1801,153824247165813226898073070772647151149090),(1802,8892393618399221735600),(1803,788225053955334286),(1804,3408000),(1805,3539072),(1806,576496490458316832),(1807,47283362340893),(1808,576493741612089370),(1809,38689205319406831364472861),(1810,842269349196734606),(1811,1053939631262097546),(1812,711622073210380321),(1813,122406174417886809864421391),(1814,684626314170916880),(1815,8043428987816060264527),(1816,86441664446142054620454934),(1818,96218610016398),(1819,4169387534761486311456),(1820,247616118703169868931202039836),(1821,2596388618048186549767323752063002),(1822,103916399558752),(1823,109412029908191688335450154),(1824,8892357563211104788625),(1825,3164372847091071323663716176887839),(1826,38883083249551649113391369027265495071),(1828,316941969976580766386052390937),(1829,95791294274601008254448141409316267643021149385867270),(1830,132505916629165),(1831,7674773372950952099918),(1832,1062978719373934731),(1833,927820692370874383),(1834,123314123386407213708361757),(1835,2596388618048186549767325564010527),(1836,2629858138232636346417636104266268470634189573042892677134),(1837,7674638253967014707228),(1838,1693423836756484184),(1839,164713282643592123120496317047152742703138),(1840,131646793079676198857823177819074536269908760567160215659140612113),(1841,1961690084333363158372223542786078648862656369849392168989),(1843,15827716260403152658446),(1844,104576031423285595711160331),(1845,38689205319406831163146266),(1847,8117346603139205382289),(1848,1026923530653221003),(1849,15369371760),(1850,1103507265045233832),(1852,55617266144289887205113992),(1853,8117382631936224346265),(1854,136129065544313701107162930590431700123682),(1855,1053944579064004651),(1856,122108185952827929656680482),(1857,5756032705081943482384),(1858,4427475310909552132120),(1859,842259452384034912),(1860,702640713217089569),(1861,927807500848914503),(1862,47152829871938695366139930),(1864,13208332681419566997542),(1865,122406174399872410482499590),(1867,810742502202245148),(1868,326699986178293705604738056551239655104561),(1869,5866771764703841624203),(1870,3579091724402713559069),(1871,129757070459037),(1872,109411734719758510718410799),(1873,38689205319404632274444320),(1874,1080962878159519856),(1875,7600761173241754034209),(1877,123314123386407214983479362),(1878,103908144267292),(1879,38689869402193485445652502),(1880,156546505898354161178027518096747805097990),(1882,95790106771065475211005310197282827682784129258242063),(1883,7627107077052347255529651009388617),(1884,113810192195719),(1885,6899780415183403876385),(1886,1026919682966642856),(1887,1049464069583937707),(1888,7018293135022669957784852675117087),(1889,846821716632224094443428053079),(1890,38690090862204860699959352),(1891,1053944575439527979),(1892,8855491099955487432747),(1893,981834202629136455),(1894,8671001163215454716076),(1895,846816877571543629023542894614),(1896,38690090776634818378260512),(1897,1080947480969617441),(1898,83569393541151),(1899,711652310518341665),(1900,851274898848587840),(1901,981883686357368922),(1902,38689795628729638756933664),(1903,837753100084912186),(1904,1062952876958261403),(1905,986399928153325646),(1906,5801279234161443803774831741747232),(1907,66193411427284663700545561),(1908,71032730817082911062605962),(1909,8892389113697733558444),(1910,129207784562827),(1911,8043708243429020115022),(1912,38690090848697360352739384),(1913,134702658117778),(1914,8043618171433854951451),(1915,579412158159077015415417094191),(1916,1427387905658387964943227540529507236644536330),(1918,708167594684214036332414230550),(1919,503678055356426800436371287143981313679387),(1920,109412029908202683451793455),(1921,109415276571190654321254447),(1923,8670987639219748421766),(1924,102816350814342),(1925,8855328947281171587153),(1926,120407261962387),(1927,129206509232267),(1928,927820696128970767),(1929,932332544376094859),(1930,487301631484064890391735115939970007236679),(1931,316944388160297421617557266474),(1932,94907170881870340119027738),(1933,7674777890848593273003),(1934,10552181674940316254239),(1935,15975362285431414972430),(1936,8855148787899692679198),(1937,16107044953),(1938,981850695974756381),(1939,20106946762928426961919654196513439778),(1940,981871590654828571),(1941,106389641527148872540086289),(1942,8412557569709665771688),(1943,96768768680075),(1944,299615645461891771488432029721),(1946,716158662750658705),(1947,86871619936289),(1948,648571676950536217),(1949,6899870497074039234593),(1950,45944568216195854194188321),(1951,837753100084658209),(1952,579421832517504841945850134662),(1953,539787801032482636317929979992),(1954,6457076582261533188129),(1955,842260551761551505),(1956,842261101920100505),(1958,6899870500923605000225),(1959,12618410698967461068870),(1960,52896408282402276133052449),(1961,129206508986507),(1962,72541415948638605697663088),(1965,6899870500922329931809),(1966,510069985981205402897195991072),(1969,716157013214765195),(1970,56523148807219021582745664),(1973,102815075917981),(1974,846779544618745990),(1977,6899775922032761454726)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275c1e4cf390f85 0x46a49ac1d7136a 0x2ac5f4411b850a 0x1f0c28f8edc850b) (w 0xa14060888d0402 0xd2427a813103aa 0x1612142c5af1052 0x4942868e570dce)) (q (w 0x1e2c33880030d1a 0x19e44c98095011e 0x25444c18e6b0e6a 0x226a373c16315a6) (w 0x14fc20984311e02 0x222c2c08baf0a86 0x2aa44a88735112a 0x22446338f5d0f0a))) (q (q (w 0xd2414288050dce 0x21c441388951116 0x6ba142c82901ce 0x11459c8e6f1db2) (w 0x6aa3c5c8970086 0xdb400780770756 0x4343c5814106d6 0x201409481dd0fca)) (q (w 0x75c27a8f37186a 0x225c44c8829050a 0x502142c11b0186 0xd224b9c10d0406) (w 0x25745e2498f8dd6 0x20524e7c2f11e6a 0x22b442089cf0dce 0x238c073888111f6)))) (q (q (q (w 0x80c3e849cf88d2 0x25744a081af06ca 0x366c37183911452 0x14f407d89511c6e) (w 0x273c4b682f10b76 0x46c061898f0e62 0x20ba2ddc349050a 0x1bec3af8011171a)) (q (w 0x273e1d4800e931f 0x27ee59c8e6f035e 0x280e0868043008a 0x204c3ed812912e6) (w 0x263c27a8f37186a 0xa444b4848b06b6 0xa442be85af03ae 0x1bec4a481ce8afb))) (q (q (w 0x15f440a498f8f7a 0x7a40fc898f09ea 0x16ec0eb81f303f6 0xd2408d828505e2) (w 0x11e45ca889a8237 0x3b74240888d0d3a 0x22544458d9b175e 0xa163c387470b5e)) (q (w 0x1d84544879d18ce 0x18c44c834912a2 0x5ac3f2457d80d6 0x222c3738549100a) (w 0x16ee0738827112a 0x25bc5e18f031135 0x150c44685bb1122 0x222c52f8baf1dba))))) (q (q (q (q (w 0x1e145548105112a 0xd242be882918ce 0x1f0a2bec89910e2 0x74c3f2812d03da) (w 0x7b603181d702da 0xacc0228b390ca5 0x178407080dd04c2 0x1d8414880cd0902)) (q (w 0xba41b345bb92a2 0xcdc31485bb05da 0x225444b896912d6 0x1e7409b85af104e) (w 0xd244a887611512 0x1f940eb8c671132 0x7b479b880503ba 0x7762be805d00c6))) (q (q (w 0x227c04284b9130d 0xba6438816b0fca 0x63c4b980431aa9 0x3f444882e91e6e) (w 0xbb62bf880485d3 0x1e722bfc17f02ea 0x1ca41ad8a8905d2 0x25444c189690ec2)) (q (w 0x7744148c670afe 0xd2444c85af0afa 0x1bd45a9894083bb 0xe541c98545092a) (w 0x297c6cd8e6b0dc6 0x238c174c9511c6e 0x23ec4568841029a 0x46c0ee86eb1102)))) (q (q (q (w 0x11a22bec0c30692 0x774375857d02f2 0x25b41a480c30236 0x2104174457d8186) (w 0x1bac44088fb115a 0x5d423442e98692 0x1cc44b682e911c6 0x46c0ee814d0dd6)) (q (w 0xba62be83490186 0x11a60b6812d0f6d 0x1c844048d1b1e9d 0xa444c184810916) (w 0x18c0358469102a 0x3c8431485ba8afb 0x30d40c788151026 0xbc42be81d31e6e))) (q (q (w 0x7a40f981d70692 0x30c0ee82e903f2 0x15fe08d806300ba 0x15fc0e981790fb5) (w 0xd2417880630afa 0x7e40f481f303ae 0x46c0ee82e912da 0x25243de457d8186)) (q (w 0x299c1bc457f81fa 0x1b1433d8a5b059e 0x1abc1ad83b10916 0x7ec1788ef10522) (w 0x1fca2ddc08103d2 0x74c2dd873102d6 0x15fc0f981d7029a 0x1c022ddc1e903f2)))))) (q (q (q (q (q (w 0x1356297852d09aa 0x1bec3ed81751019 0x1efc138827309aa 0x122c24884950e52) (w 0xa444c183b10af6 0x200c4088f211de2 0x25b42be85bb102a 0x7cc1a482f1029a)) (q (w 0x46c0ee82e903d2 0x1afc730411b8186 0x26042a28df50f62 0x21246cd8a5f088e) (w 0x254437189031162 0x3a743fb41dd91ce 0x26d40968e9903fa 0x13f404242e99276))) (q (q (w 0x12bc0ea83b1822e 0x150c29f853d00ce 0xd241748a5f03ba 0x1c840058885113a) (w 0x1a5477c42e99306 0xdec19780ed072a 0x212448b8ec915d2 0x1abc33d89031162)) (q (w 0x642197c88502c6 0x24ec4c081918406 0x1a74240894d1b26 0x231404a87b1065e) (w 0x309c56989950ade 0x241444e834911ce 0x254439a804d110a 0x11ba26ac9830cf2)))) (q (q (q (w 0x175404c82d10b46 0x10cc48b8ec9118a 0x1efa2bdc413086e 0x70c1cb8e9d058a) (w 0x156c61c857d8fee 0x206426a857b0a7e 0x1c343628aa905d2 0x260c35787850cf2)) (q (w 0x30c442889d0692 0x2d0a174c11b1222 0x66c37a83b7066a 0x145c28d83971d3a) (w 0x5b40ee87f71302 0x1b8c48188b11092 0x239c73589510d2e 0x25b44a6419b829a))) (q (q (w 0x1ec4197869d0902 0x309c2b78095118a 0x66c40c8ac90386 0x221444e834911ce) (w 0x254439a814d009a 0x66e48889830cf2 0x60c0bc857d1031 0xd244c186790336)) (q (w 0xba40a68885113a 0x29220cdc0c30236 0x7f43d887d506ca 0x297a0eec4f51e6a) (w 0xcd64c082e992da 0x2544371889d03ba 0x2d2c1f98d1689ab 0x25b42da8d9b0c82))))) (q (q (q (q (w 0x2bac29885451d6a 0xcbc3b785c91576 0x2540478e2b1cd6 0x309c569899502c6) (w 0x227447384d51032 0x221448188b11092 0x19e44a8877501ce 0x1e1c3a389830e52)) (q (w 0x1afc10087d4865f 0x1fdc1cb8e9d1b8a 0x254437184f503ba 0x245c76489ba83bb) (w 0x15c41ec88c5141a 0x12bc042891d09f2 0x150c29f853d0826 0x1c346cd8a5f0902))) (q (q (w 0x20644b689830e42 0x221444e832f03ba 0x5ac4c041dd8e7a 0x13e4092432f82fe) (w 0x2d2c2d283650c36 0x16d41f989690c82 0x1c3c346849b078e 0x38ac33280030ede)) (q (w 0x22404c8095011e 0xcbc40c8ac90386 0x19e43908747088e 0x1e1c6cd8a5f0eea) (w 0x22c442489511306 0x7744b6814d01ce 0x22741a4819b0e7a 0x30e08d89110186)))) (q (q (q (w 0x1ec440c8d0d1ea9 0x7cc0fd81e90fee 0x46c44e80c303ae 0x224421987528187) (w 0x1c844108481111a 0x260c5d78d9b1dba 0x226444788951116 0x46e05781d5022e)) (q (w 0xe441a88e0105b5 0x66e1448ce1071e 0xf645d78bc91181 0x397465584ff1042) (w 0x3b743ba87210902 0x7764a889831b36 0x150c7a18b1109f9 0x260c52f81dd0e42))) (q (q (w 0x331c08d819b010a 0x2bc0ea8117025a 0x2c44313411b8186 0x150c2a48a5d1122) (w 0x122c2c38d930f0a 0x37246b5888d1136 0x1f9462f889f047a 0xe3c36d83171132)) (q (w 0x3bbc52f419b8512 0x152406541dd9dba 0x135645b88cb0fd2 0x12542b7c6fd1ca9) (w 0x397441688a30fce 0x1dd476e8d9b14be 0x15bc065457b92a2 0x1fa441888a5119e))))))) (q (q (q (q (q (q (w 0x15ec286851b116e 0x1cd451d83b706be 0x24dc4a882e50dc6 0xe9c1d083a50336) (w 0x66e144838d0722 0x12542a2868313dd 0x366c52f89fd0136 0x15be4a887351dba)) (q (w 0x58c00c8e6b18ce 0x22544458ad31326 0x15ee4c1867910e2 0x20142bd825b1121) (w 0x3a743f9425b809a 0xb7c11982e5145e 0x11f403683d905c6 0x77464380b308f6))) (q (q (w 0x120452f87870e8e 0xaa406641dd9b36 0x1be437e8673126e 0x25ac1b1835f09ba) (w 0x16bc494892b1de2 0x39743c387470ec2 0x1ada2bdc9510eea 0x238c4c9856f0032)) (q (w 0x15ec4568881102a 0x297c72e8491092a 0x19e44a887751b36 0x15be026896d1306) (w 0x150c2bd8ee30a7d 0x366c52f8491092a 0x96c2b7896d1dba 0x37520cdc19b0582)))) (q (q (q (w 0x46c0cd425b851a 0xa1468c411b8186 0x22420cdc1dd1132 0x77643887e5160e) (w 0x5b40c1896d0335 0x66e031806b0302 0x12042458ab71119 0x1f9444885491b26)) (q (w 0x15ea2bec18902ee 0x366c52f8491092a 0x143433384d48af7 0x13564a887350af6) (w 0x12042458ab71181 0x238c2a48d930b77 0x6242be84d50fe6 0x1356031806b02ee))) (q (q (w 0x1cd414289fd0f39 0xa1644c8c6712a2 0x36da2bec96d0af5 0x1fcc5148e550bfe) (w 0x268c0bc82fb05ee 0x21044a8856f1b26 0x15f440a88fb115a 0x146c0358063050a)) (q (w 0xa142be85bb1b36 0x30c160819b09aa 0x46e08d806300d6 0x22343ce80ad1c69) (w 0x31846338edd13fa 0x254439a8829064e 0x3c1ad8d4e8337 0x35ec1c883a5076e))))) (q (q (q (q (w 0x23441938f6d17de 0x147c142c9b90f92 0x1b8c0cd857b0a1a 0x1254731419b92a2) (w 0x366c52f86e305ee 0x234a26ac951126e 0x1fcc12384d50a1a 0xe441d383a51b0a)) (q (w 0xc9c7b6838f1af6 0x23ec44c88fd0e62 0x66e0cd8841115a 0x2b8c30d84f90109) (w 0x1e74056847d07b2 0x3b744fe8481111a 0x1cd44b58baf1b36 0x24a44c1872112a2))) (q (q (w 0x22542d787870e8e 0x28a22b7c57d18ce 0x278c1bd831716ba 0x37fc33881c300a6) (w 0x205408e81210fa2 0x134c50889ef0df2 0x13fc27c8117095e 0x2304056847d07b2)) (q (w 0x1204248849512ba 0x3b7433c87210cf6 0x260c3578d9b14be 0x23ec4568841010a) (w 0x25b407388811132 0x30c0cd856f0e62 0xc9c1c7419b8236 0x2c022ddc28b0afb)))) (q (q (q (w 0xf64392847d0e6a 0x199c209871d0a62 0x4043938a8c8bff 0xd641ad8af68ca7) (w 0x194e28683270ca6 0x1cc42bd850d1371 0x348444846839052 0x15ec34eca5f0d2b)) (q (w 0x6434481248af7 0x39ac5ed8ac913de 0x232c46787e91016 0x146c092c9830cf2) (w 0x15ec286851f0a2e 0x16bc3c387471252 0x152476888d28af7 0x5f42bd88e30fe6))) (q (q (w 0x39c0a6818702e6 0x15ee0cd811b0d06 0x23040568a270bfd 0x238c6cd8edd12ba) (w 0x234c0cd896d029a 0x17fe061857b0ade 0x28a474e82fb09a9 0x25b42ff81750fe6)) (q (w 0x22b4420819b0d06 0x15bc440889911f6 0x46e2bd80c30236 0xbb40f981e90fb5) (w 0x2cec0f4898e8337 0x4dc0cd83a717da 0xbb60eb8f3b1e9a 0x75c4eb8dd90335)))))) (q (q (q (q (q (w 0x1356194833f0682 0x13f46f081e91459 0x161c44f456f8a1a 0x15ee6ba81e91136) (w 0x17fe44681e91011 0x169c1ef857b1dda 0x1b6c1ac82330b52 0x1ade2ad853c8d07)) (q (w 0x45c27e856f095e 0x66c61a84d50d06 0x75c4fa80850a1a 0x1e1c3a389830e42) (w 0x1434778835b0b5e 0x2052176c2ed010a 0xbb426ac89903d2 0x263a176c1d713ea))) (q (q (w 0x1bae0f486e783f2 0x75c17687019052 0x1c761d38f6c85db 0x10c02283cf13f5) (w 0x3bc41ad8973028a 0x30d408680850a1a 0x13d479b81290336 0x66c38e84d503ae)) (q (w 0x30c176800b09ea 0x66a176c11b03ae 0x1c9e79d8f4d02ee 0x5b40f981f90f6d) (w 0x228e0058f4503da 0x260c39081170add 0x103c0da495d810a 0xca4117833f0682)))) (q (q (q (w 0x3cdc00581d70d06 0xd6c4ae80850336 0x16bc042850d1de2 0x5e426a87870e8e) (w 0x17439388a30336 0x30c7a28cca867f 0x51402481408683 0x8f40548d990093)) (q (w 0x3dc686835903a6 0xd6c1a0810301fa 0xcfc0eb850d1de2 0xd06061811b05da) (w 0x1cc40f98d0d0fe5 0x3d6c04283411132 0x46c176833f03ae 0x7a437d43418186))) (q (q (w 0x66c75d8173081f 0x103e20788288d07 0x193c2bd85f3139d 0x148459c85a713e6) (w 0x10c0228233079e 0x18a44b98359028a 0x1d1c778896b06b6 0x3cdc0eb85af0f0e)) (q (w 0x25b426a819b186a 0x103c08180fd01ee 0xbb419f83410d06 0x3cf208dc11b0186) (w 0x2312176c8291e8a 0xf641ef84811792 0x235c79184ff1b36 0x260c0ea8721022e))))) (q (q (q (q (w 0x366a19fc911015e 0x28440548c711e46 0xcfc39e813103aa 0x297a19fc11b0186) (w 0x3240ce43419e46 0x254474e8e230d2e 0x4b456087b1072e 0x26041cb87490faa)) (q (w 0x60c44287f711ce 0x53444e818102da 0xf3e33d8f188193 0x1cf40be832f05d1) (w 0x46c061833f0192 0x24dc1728cd48193 0xe347388391047a 0x125c04d42e98512))) (q (q (w 0x19ac37c86851d46 0xcbe00c811f0ce2 0xd744b48395108d 0x254437183651b8a) (w 0x24dc72f83ba867f 0x254437180c7092e 0x4441818ea48af7 0x80c0d68e6f01c2)) (q (w 0x1f542bd87b100e6 0x150c2a28481067e 0x22c44248a5f1b36 0xcd44b680811206) (w 0x239c0b189951cd6 0xba444289830cf2 0x199219ac89d120a 0x27bc00c869781da)))) (q (q (q (w 0x15a42a581c312a6 0x21243fb8c39072e 0x19e440c89031162 0x3722b4c8851306) (w 0xd943ea8203008a 0x133c26e83d712aa 0x25fc2b481970e5e 0x18421788c518e2)) (q (w 0x111c29f80670866 0x297c6cd85430902 0x13448289031162 0x3c8c29189510e6a) (w 0x241444e82e9066a 0xd6219ac8191222 0xd9411e87d51ee6 0xe946db8ea506b6))) (q (q (w 0x3db419383910742 0x1cf440c889d0186 0x10c4b9442f8236 0xea46db8ea506b6) (w 0x80c73781af0722 0x15ec3ea87b1021a 0x26542a28117067e 0x2124473898115a6)) (q (w 0x260c33c89031162 0x297c6cd84470a86 0x161c1ba81c28ad3 0x10c423e89170102) (w 0x13e41ec83df118a 0x104c25788d7123a 0x12042b48bc30a7a 0x19e452f8d9b0a86)))))))) (q (q (q (q (q (q (q (w 0x297455489830e42 0x1cf444e896d0f0a 0x30c19a842f110a 0x46c06488191222) (w 0x6244c08340866b 0xd0619a811b02ee 0x24dc00683911a61 0x38402182e505fe)) (q (w 0x1f543d8820301ba 0x1514240833f0af6 0x212452f8d9b0a86 0x25b448289031162) (w 0x260c7358679132a 0x239c0c78885113a 0x18c02e814d1032 0x3b414d8a5680bb))) (q (q (w 0x254c3df835f06c6 0x1fdc1cb8e9d1b6e 0x70c00c805d02f2 0x22144c18ac90cf2) (w 0x2274061804d0682 0x244448188b11092 0x53408d80c91032 0x260452f405d866a)) (q (w 0x24721a0c173030e 0xcbc02a85310972 0x22c442482c111ae 0x239c7358ac91206) (w 0x260c33c81c30e52 0x239c52f8d9b0a8a 0x3c8c0a680c91032 0x10be08d80c3066a)))) (q (q (q (w 0x70c10e80191d25 0x19e41af83630536 0x2b2474e8db70f7e 0x5d43fb83971306) (w 0x3c8c1a08885085e 0x227402e873d01ce 0x206448188b11092 0xcd40a6811b0192)) (q (w 0x1fdc7a8881880bb 0x75c76981f303d2 0x30c08d889d00ba 0x18cc2f28b7080bb) (w 0x248448d85870ba2 0xccc18b826b051e 0xe444a0838b071a 0x38dc3718aa914ba))) (q (q (w 0x242c42889510f0a 0x24544868e71048e 0x3db2061c91f10de 0x30c71b80c98722) (w 0x39f2061c91f10de 0x2be426b85b30b62 0x1cd424c89fd0c1a 0x369a08dc9510ec2)) (q (w 0x1f6408c83611816 0x26404a88c90322 0x214440e893f1326 0xbc4486890b116a) (w 0xe54026891f10de 0x23ac44488a10726 0x6440ff89d68323 0x2144475811b0f6a))))) (q (q (q (q (w 0x260c33c890b116a 0xe4c1ca86af0d8a 0x222474e87fb1c6e 0x2544371894105e2) (w 0x64643788a1123e 0x249c2ea85a31821 0x10dc464891b1cfe 0x156c29f84130866)) (q (w 0x1c3455487fb0322 0xbc44c187851d3a 0x2224450891f10de 0x17445080c3122a) (w 0x16cc53b8da88323 0x302c3ad821d0596 0x264c735808f1c56 0x1ed479a881d02c6))) (q (q (w 0x242c45a88510236 0x19e44a8876101ce 0xe5435786c51306 0x3a743fd8e370726) (w 0x228443782f11112 0x246c73f89ba8237 0x236c57e88c90862 0x156c5e184131242)) (q (w 0x1c343fd811b11d6 0x21bc17889831d3a 0x6443b988891142 0x228448a891f0186) (w 0x8f473840c380ba 0xbf43da809f05b6 0xe341c8893705ca 0x17448f88a1121a)))) (q (q (q (w 0x34fa08dc0c30512 0x2b47128e351af6 0x32c24c88c90f6a 0x254439a854915f2) (w 0x64438e87fa8323 0x6463b98327123e 0xcac1ac823d001d 0x3b9c3ec871b0252)) (q (w 0xd6c66f881d11b6 0x24dc1db82f705f6 0x3db41c7839104fe 0x2544371819111d6) (w 0xc9c450891f121a 0x30c02e811b0ee6 0x1344196819e8237 0x297c7358953092a))) (q (q (w 0x5647118987076e 0x1b8c1cb85491d3a 0x6464c1872912a2 0x7f43da8cc713f9) (w 0x25620cfc9f5171a 0x14c42a284f1065e 0x58c4c98e571cd6 0x104c0cf881d127e)) (q (w 0x13416088db0cce 0x1ca433c89510e6a 0x23ac0c887fb1306 0x214445a890b1112) (w 0x16cc38d419f8166 0x247c0cf80c2848f 0x67e02e88a10236 0x18342a3854512c5)))))) (q (q (q (q (q (w 0x67c464848b0196 0x214449b83950726 0x1cd4450890b116a 0x247c48a89510ec2) (w 0x174475811b1112 0x1aac1958d3e833f 0x38d416f86850502 0x242c42884610136)) (q (w 0x1ed404f804d0582 0x3a8c58f8afc8137 0x32c2a289830e1a 0x232446d89510e6a) (w 0x24fc4c980190136 0xbec3da8df5103a 0x67c17282fd05ee 0x214447581910ff6))) (q (q (w 0x30c450890b116a 0x46c44489830cf2 0x26e02e891f122a 0x30c48680b31a85) (w 0x236a0cfc09b00ba 0x150c29f841315fa 0xf7c5a8872e866b 0x135c4c1870d1d46)) (q (w 0x3b744a887350196 0x11342d8872e8683 0x32a217c60b0c1a 0x26c0cf88c9066a) (w 0x25444c187350e1a 0x26e02e891f122a 0x28420cfc55b0ff5 0x12e449043358262)))) (q (q (q (w 0x20433384130a62 0xcd440e81631326 0x236c04d87730186 0x23ac4c187290cf2) (w 0x15a602e811b1112 0x149420e80190a01 0x30bc57e80cb0a0a 0x122c76e8ea307be)) (q (w 0x214447585691192 0x26c3b980e71216 0x1c344a8873511b6 0x247c48a89830e42) (w 0x259c490452580ba 0x246c53883d90466 0x1ed40568cc508fa 0x1cd457c85650902))) (q (q (w 0x13e22b2c91512a2 0x2b423e83d91622 0x120424c85770f6a 0xcb437e45698a86) (w 0x54c72a8db712a6 0x311a196c3971d3a 0x199c16f81af0862 0xbf43da80ad0406)) (q (w 0x1fec217810d05ca 0x331c282850b065a 0x15942a1856912b2 0x22d44288335103a) (w 0x1dcc06188a11216 0x25443b088db0136 0x46c44489830e42 0x148c02e891f122a))))) (q (q (q (q (w 0x2ef440e40c38a4a 0x32c6638081065a 0x3b747518c2f0682 0x148c06188c90916) (w 0x260c39a870d0a4a 0x22d442888db12a2 0x247c48a88a11216 0x26c3b9811b1112)) (q (w 0x10c4333409b80ba 0x2b240908e4a8187 0x242c45a885111b6 0x20743fd88eb0a92) (w 0x247c0c081770312 0x26c026814d00ba 0x125428589588237 0x47c2a286f0865b))) (q (q (w 0x207449f8e570242 0x64473587fb02da 0x242c45a885111d6 0x260c33c804d029a) (w 0x3a121a0c889065a 0x36dc17bc2f705f6 0x29541cb8e9d12a6 0x60c0bc881d0ff6)) (q (w 0x236c4c186790682 0x26c08d8889029a 0x46e02e891f1142 0x152417dce3b11b5) (w 0x61c40e87fb11d6 0x1dcc0a6817d02e6 0xd0604d805d0236 0x278c25c83930641)))) (q (q (q (w 0x15402985310f7e 0x1bd437c86cb0ce2 0xbec4c981210a8a 0x1fec0b5881d127e) (w 0x39ac19686790e52 0x214446d89830322 0x39c0a6890b116a 0x228448f88eb1112)) (q (w 0xd0404d811b0ee6 0x4dc17b42fb80ba 0x1a9c74e8db712a6 0x22243fd8397103a) (w 0xd0417d817f02ea 0x228448f811b0ee6 0x26e04d814d00ba 0x46e0be81810ee5))) (q (q (w 0x20404c80c31191 0x34346fa87728187 0x7a43fd87b5103a 0x26c0eb81f303f6) (w 0x216a02ec05d1142 0x1e74058877919d6 0x754505878313c2 0x160408b87351eca)) (q (w 0x226400585490e3e 0xe1a04dc891113e 0x45c2b583171362 0x2c433381d500da) (w 0x106c38442f786de 0xbdc4468c6d091a 0x223c25c88990b0e 0x2d5a17bcdf50f3a))))))) (q (q (q (q (q (q (w 0x226a17dc36f1362 0x26c3f282fb05ee 0x227c448888f0a1a 0x13fc55587c88137) (w 0x1bb44f0877707b2 0x1cfc39a873908fa 0x331c1048581094a 0x7440ea8117025a)) (q (w 0x380c70642f78162 0x143466388b7025a 0x2c17b8d9314be 0x218c058898a85ef) (w 0x2e0c39084810fce 0x1fe428689831b36 0xbee2a487f30fd2 0x2aac0ea812d0f95))) (q (q (w 0x8045d943218162 0x123408b87a5039e 0x120419088b91d9e 0x366c37187750e42) (w 0x23a44a8850d1306 0xbde17b82fb1196 0x6ca190c28f1515 0xd0c31b805f09de)) (q (w 0xe9c327838d0716 0x26d202fca5f0a86 0x331c02f432d83fa 0x17404d82f7065a) (w 0x26e4978a4880bf 0xf6477685f51445 0x1c84240854310c6 0x20244c18d9b14be)))) (q (q (q (w 0x202c40d850d1706 0x1b6c02f8815101a 0xf64511405f80ba 0x1db443185f50fce) (w 0x397424087dd0ff2 0x366c2a1854919ca 0x143452f87210eee 0x260c3c385631c8a)) (q (w 0xbde1a481b70dd2 0xd064478acd0fc9 0xd0e2a487f105d1 0x297c28688d105d1) (w 0xc8417b83410686 0xf7475542f78db6 0x47c43185810ce2 0x223c28688210242))) (q (q (w 0x22544138899113e 0xd0e4df87211116 0x10be10882130c4d 0x47c1ee86f90ce2) (w 0x12e441088630242 0x15962f085d28a4b 0xe34328852904d6 0x24640dd83a70386)) (q (w 0x1c8433c8525109a 0x39743c28aa90ed6 0x15142a187870eee 0x260c4df85810a8e) (w 0x47c1f986f08ad3 0x244c41088630242 0x366c39085691082 0x15143c387771cba))))) (q (q (q (q (w 0x260c4df85810a8e 0x15ae1358be48ad3 0x161c1d3838d0ca2 0x15a446988d911aa) (w 0x1c842c08ce50a86 0x1e145548983137e 0x89c2b58c5a8ad3 0x161c73883a7071a)) (q (w 0x234446c88d50ad7 0x2aa42b4850d11a6 0x15a602683490f0a 0xc842b483a71675) (w 0x1b6c02f805d05ee 0x19c41f88e5485ef 0x288c090811f07de 0xd243b688b91642))) (q (q (w 0x150c24082e90bea 0x1fac4728a5f1b36 0x1b6c026805d0642 0x238441a88df114e) (w 0x17c44888e911c6 0x15a617b88cb0a1a 0x11ec24d83f11441 0x1c4c0e180810112)) (q (w 0x48408f867102d2 0x17f43b688b91642 0x20d446f88a7009a 0x297c57989830cf2) (w 0x2aa447288e30b0e 0x14346cd84810f0a 0xba442f41699196 0xc84470836f02d2)))) (q (q (q (w 0x22444748569032e 0x17c02e86db05ee 0x227c2b5889a80bf 0x2e7a0b4c8971132) (w 0x27c42b542e980da 0x27c6b042f7874e 0x15a65298d068643 0x223c3f284b91799)) (q (w 0x3b444dc456b913e 0xc9c42745a39b2a 0x34222d9c5a30b63 0x1c742d946378972) (w 0xb9472d45b380be 0x15ac2a48481126e 0x307a2b5ca5f1b36 0x319c37489371e8e))) (q (q (w 0xe442b5850d198e 0x104c10b871d1eda 0x172454585eb0bb2 0x1b6c02e85fd0b66) (w 0x34aa2b5c05f0692 0xd022d9c5bb0516 0xd6c33a434197da 0xedc182823d1446)) (q (w 0x3a5c37684810fce 0x1abc6cd8b830722 0x1fe43f98f6d1af6 0x15242fa83270fd2) (w 0x31d452f85431b2a 0x17c02e85b30682 0x19d602f871d0ad6 0x143428f892f0509)))))) (q (q (q (q (q (w 0x15ac1a086750d0b 0x17ac5a2434180be 0x366c2a18481109e 0x174465850d14be) (w 0x17c41b832711c2 0x4a41ac456b8682 0x3c3e5823d06da 0x120463a8d7b1556)) (q (w 0x1ddc19388e11b36 0x19d64a886e30f0e 0x15ac33a850d1195 0x224402f883700ba) (w 0x1de423f405f8682 0x201444683d90826 0x2d9443182731376 0x21c444f889b0686))) (q (q (w 0x1c84026800b1132 0x1f1a1a0c0850a1a 0x14943f38809065a 0xcb440a434396ca) (w 0x1fcc46087d1157a 0x17d451183431102 0xd0e026886307b2 0xcb440d81bb1325)) (q (w 0x221c42687f90fae 0x19e455583431226 0x33944a886e30ed6 0x15242a285430e42) (w 0xd046cd84810a8e 0x1e1c3bb8e5d1306 0xd24042850d14be 0x20220ddc05d00be)))) (q (q (q (w 0x20521a0cb650a4a 0x12c21a1c8c1157a 0x13f442683e507e6 0x752258c82109fe) (w 0x244a2b5c6db1506 0x3baa258c8210962 0x1a9e3fc867596f2 0x1a9c1a086750ac5)) (q (w 0x1b6c026856b1742 0x397425881170a1a 0x15242a3848119ca 0x1ddc3b585430a8a) (w 0x1e1c52f8d9b0e42 0x14341a4804d1306 0x17402f81bb010a 0xd041ec8a1e8377))) (q (q (w 0x13440b881b12ce 0x15ae19789928ac7 0x19e42928887109a 0x1e1c3b589830e42) (w 0x19d652f85470a8a 0x8cc05982e905c5 0x19d440d85630682 0x260c39082c1009a)) (q (w 0x151c2a287870ed6 0x22022b1c48114be 0x158c40a88410ad6 0x397425881171412) (w 0x1ddc2a2854719ca 0x297c6cd86790e42 0xb0402689830f0e 0x34922b1c0850a1a))))) (q (q (q (q (w 0x17c2b1456b86c6 0xa3454545638376 0x17436d81bb0ac6 0x8444f188228377) (w 0x269c1eb4211841e 0x2a4c54f89aa8ac7 0x366c3bb85430902 0x3cba353c78714be)) (q (w 0xfcc36646ab860a 0x12e4431862716ee 0x1e1c3b589830e42 0x15142a380850d97) (w 0x254439a85810b0a 0x161c073887310fa 0x209455a88811106 0x10844dd46cd910e))) (q (q (w 0x209c44d866504e6 0x27bc34481231556 0x2084431802107e6 0x1ba667284811cba) (w 0x1fe4555832d0fad 0x2b4c6f046fd913e 0xd0470488088e13 0x1c4e25c8b651d86)) (q (w 0x1c4c40d8abd118d 0x39c511882e8e3f 0x218c5b286e907b2 0x12040db86fd0902) (w 0x218c4c9881a8dfb 0x288c33383d90102 0x10f437e871f0e4f 0x1ca433c86e30bea)))) (q (q (q (w 0x6ec36687870ed6 0x150c02e87751cba 0x16042a385490a8a 0x254439a85850902) (w 0x260c3908ce5010a 0x14c237ec05f0692 0x19945ce8167083e 0x841f989ef0d62)) (q (w 0x243c073882110c6 0x21043988913144e 0x1c840428ce50dfa 0x6ec36689830e52) (w 0x15143ba8e5d0b0a 0x254439a85810a8e 0x1c7c1a1416780be 0x21467287270687))) (q (q (w 0x17c4b681668dfb 0x20a4105833e82cf 0x45c0988d811956 0x1d52105c9830e42) (w 0x3bac19fca8b055a 0x59c02f86db0e3f 0x161c365416780ba 0x221c44180e70d97)) (q (w 0x1bea39cc881104a 0xf64196847d1e3a 0x2e0c43187bd105e 0x1cc439985a31556) (w 0x25443ba86e31052 0x12044c187210cf2 0x22322d1c50d12b2 0x6dc19a81231556))))))))) (q (q (q (q (q (q (q (w 0x114c419474981ce 0x288c23b83cb07a6 0x2e0c3a487128edb 0x208443180211cba) (w 0x2aac70481228e27 0x1c4c42088990cca 0x27bc344876d1d86 0x218c1ec802107e6)) (q (w 0x397424084b91042 0x35843d9468981ce 0x206c4c980810af6 0x1fe455587d7065a) (w 0x168c344889f109a 0x120472e8ce50e72 0x1dac2a285490a8e 0x1dd433c87210e52))) (q (q (w 0x1e1c52f89590dc6 0x31d414b89511306 0x59c042850d00ba 0xb820b3c05f0376) (w 0x6ee182823d1aa6 0x27742fa800f0872 0x10e62f585d91656 0x21428686a702cd)) (q (w 0x158a0b3c05d00be 0xca22bdc3d1093a 0xf7c45c45a39bb6 0x16b461285a508ee) (w 0x104c2f088e30c22 0x9cc2c389bb0ba2 0x23943a38aa90902 0x1a9c3c3878512b2)))) (q (q (q (w 0x1434474887911c6 0x125c37a8dae8d13 0x211c3d289690b4e 0x1744135826f0642) (w 0x189c31185e10966 0x237c45383170b46 0x1dac3a3850d106a 0x21e43c28aa90f0e)) (q (w 0x22e22d1c8e90b0e 0x4b4767880d1642 0x1c4e4c18721022e 0xf641ef876d1171) (w 0x1c4c1ac823312ce 0x1f2c195836b0b46 0x1a9c5558edb11ca 0x150c223848118ea))) (q (q (w 0x297c4ac86e30eea 0x23a4471889112a2 0xd2441b86ab0a1a 0x168e02e80850d12) (w 0x1c4e182823d05b9 0x10f41ef8ae11171 0x131c2fa8967079a 0x43c1ac81090466)) (q (w 0x1c4c007832506d6 0xa5c47287cb0252 0x120463a86a71556 0x256437187750a86) (w 0x2384448895114be 0x21428688e911c6 0x1a241a485a30016 0x17c0b3805d010a))))) (q (q (q (q (w 0x33041d78f1680bf 0x18a42f08ec50c82 0x14341c8864f0ca2 0x1e1455489510eea) (w 0x1b8c548416784e6 0x2c578432592a2 0x2e247b6864180da 0x216e5638f6c8e93)) (q (w 0x16ec2d9843715e1 0x1b470082de8b77 0x217e0058af100ce 0x19067b686410719) (w 0x228e42783271051 0x2aa4482c97d1135 0x1e1435385430ed6 0x226444f8a5f0f0e))) (q (q (w 0x4b427e87c8924f 0x393a497c1d5022e 0xf0c2c38673084e 0x231a213c6270426) (w 0x109c46c881b0ae2 0x1fcc04c8e58884f 0x22b446988c1102a 0xc5c49784271082)) (q (w 0x19c219806d071e 0x1c843868523009a 0x86442744278826 0x132c2678426925f) (w 0xb9c0368ba9095e 0xe341c8893705ca 0xd8c1b2892f00da 0xc9472e885306be)))) (q (q (q (w 0x1dd43b5853d0a7e 0x1e1c2a184470902 0x297c4ac89511306 0x17c1a489270bfa) (w 0x109e02e86a700ba 0x161c2408cff11a9 0x1c5472a80f515f2 0x18f41af8b230ce6)) (q (w 0xbac371876b076e 0x25443c382e505ce 0x1fa44678391126e 0x234c41888a511b2) (w 0x143429186410aa6 0xd24633851b0a2e 0x3d602e805f084e 0x2d3a213c6491c29))) (q (q (w 0x131421d83d71286 0x109c29e853f0bea 0x317c18286ab1052 0x34142134641912e) (w 0x150c4f382e50c93 0x194c10f47158722 0x313c14285ad04ba 0x1b8c17283650c32)) (q (w 0x254449b83250902 0xe4442f83a112b2 0x190442d871513ba 0x31d442d83a10b76) (w 0x1a1402e805f01ea 0xe842dd864110be 0x3d463a885b0722 0xeb207ac05f00ba)))))) (q (q (q (q (q (w 0x17dc683872f032e 0x132c325864f099e 0x2d3a142c5431562 0xd642b1824515a2) (w 0xfcc1428107098a 0x148c04284f9077a 0x150c4ee84470902 0x12bc1ad83b1095e)) (q (w 0x39742a1853d064a 0x17c4938a5f12b2 0x260c39089510eea 0x3d44b680f500ba) (w 0x2824508843a850b 0x2264482889e8763 0x3bfc1d481b28b77 0x70c4358d830c83))) (q (q (w 0x204056871301f6 0x10cc23e82970ef6 0x25f444188171186 0xf6429f853d07be) (w 0x199426789ee8ca7 0x1a16005804d0996 0x2e740408df90dfd 0x1a1421d846108fa)) (q (w 0x21044408815023e 0x13e401083d9077a 0x3a342c4af09fa 0x1c4c0e1886b0c82) (w 0xa5c04080ad01f6 0x231c219847d0e66 0xf7c32988871036 0xf641f983b10d0a)))) (q (q (q (w 0x12bc27e84f9022e 0x14f429f85f513ba 0x150c24084471cba 0x19e4390876b1552) (w 0x1a9c52f89590eea 0x25444c187870f0a 0xa14042850d18ea 0x17e07a805f00ba)) (q (w 0x39c207acc6d1119 0x11c20842858d56 0x14943ed40478b82 0x33943fc87e90fe6) (w 0x17521d8c5450a92 0x9b404c87030846 0x48408f832f0cd6 0x161c56481c30a96))) (q (q (w 0x239440687eb1196 0x229c41a88e311d2 0x260c39086790762 0x1e1455487870ed6) (w 0xec652f8959088e 0x3974192836306be 0x254452f87750a86 0x1340c081770d3a)) (q (w 0x382429245c1829a 0x1c84394876b0a8a 0x297c25c86fb1cd6 0x26e455c89830f0e) (w 0x1ccc37b86e10e62 0x5342e0877b106e 0x29f410b452580be 0x17c02e85251516))))) (q (q (q (q (w 0x1b2c3fa45258db6 0x15243fc87e90fe6 0x22e22e0c4470a8a 0x259c1ec83df1446) (w 0x238c47488e51196 0xec411980010b82 0xd6c1b1835f06b2 0x120472e85f5064a)) (q (w 0x297c4ac87750a86 0x1a74073836f12a2 0xe0c22b8c5a8003 0x436d85eb1516) (w 0x40c07e817d02e6 0x17c0a6805d0a4a 0x1ca4077852c8003 0x260c09285491592))) (q (q (w 0x232c45287e91016 0x26e40c08177024b 0x147c286805f029a 0xec6000851b0a2e) (w 0xec40be81730249 0x147c286805f029a 0x6000851b0a2e 0x854092c35b06b1)) (q (w 0x45c2a183250432 0x26e42868ac914be 0x61c0c486fb1052 0x17c0a68001030a) (w 0x64c17d85a28003 0xbee52f805f0002 0x120427c83d90ed9 0x256425c882f0e42)))) (q (q (q (w 0x1cc44dc8b831306 0xbec0b688370e66 0x230217dc05d00be 0x3b0c1a085310836) (w 0xd0c33a43418972 0xd04489881b110e 0x12c42a28ce50cce 0x330c0a680850b46)) (q (w 0x17c0ca8063009a 0x260c39487210cf2 0x256422387870ed6 0x25443ba8e5d14be) (w 0x44b6800105f6 0x3a742768348832b 0x337417285e10176 0x30941f786190c22))) (q (q (w 0x1ba43f942fb8eda 0x1a242a485450ff2 0xec62238c87010a 0x2b5422bce0f0f49) (w 0xd2463a82971b7a 0x321c24082fb0762 0x1cd43ba87211552 0x1e1452f89590dc6)) (q (w 0x21434e89511306 0x2c02e816b036e 0x17c0ca896d01ce 0x1bf439c42fb8002) (w 0xf04269843d0e5e 0xfbc27c83cb07e2 0x1c8433c808507b2 0x1e1c3b589830e52))))))) (q (q (q (q (q (q (w 0xd0a1d8c4470902 0x214366854519ca 0x260c39487210cf2 0x1db422387870ed6) (w 0x1dd472e83490762 0x63c0cb8a5f12a2 0x25b44ac84810016 0x417d805f032a)) (q (w 0x1741a4868900ba 0x1c9a1a1c001010a 0x1db41f783cb087a 0x227c5c1888c8763) (w 0x39a41a044b19132 0xcba1a0c4b91d86 0x206c46389930122 0x1ce438483b10682))) (q (q (w 0x19e4108854519ca 0x1dac4c187290e42 0x256422384810f0e 0x25443ba8e5d14be) (w 0x16ac27b8b768683 0xb8c1a582330c52 0xea43e5808106d6 0x2aac56481c30b0e)) (q (w 0x23a440688e51db6 0x1c4c1a0889111c6 0xd0c1608c75052e 0x1dd433c87470902) (w 0x260c3c389590dc6 0x3dc005814d12a2 0x40c17d818f12da 0x21402e805f032a)))) (q (q (q (w 0x304c1ac41958002 0x28f429782d31db6 0x2bd439a81bb0e4a 0x14342a184510b02) (w 0x21408180fd0872 0x17645f58413042e 0x17ac545871f14fa 0x1b6c02f814d032a)) (q (w 0xd620cac00100ba 0xedc18b835b19a2 0xe5c371820b12a6 0x297c4a8854b0a9a) (w 0x209441487310ebe 0x6ee0a6818302e2 0x1cc413981670f7d 0x59e3bd88251052))) (q (q (w 0xeb437a8e81126d 0x3d41f985f70722 0x13e4325864f077a 0x2d7c2578ab1099e) (w 0x1ac0bc8ab70a76 0x534108808502ce 0x12044c187210a86 0x397452f8959088e)) (q (w 0x2fe20b3c9510eea 0x53455b845d161e 0x18645dc8cfc8417 0xe4407a893705ca) (w 0x12bc419864f09f2 0x2db454a83cd09c6 0x27740b383490416 0x19e439084810bea))))) (q (q (q (q (w 0x297c4c189590a86 0x65402e805f0376 0x26ea0b3c001010a 0x21c444f889b04e6) (w 0x2b4430c41bb9132 0x40c6aa835904ba 0x6ec192835b01fa 0x9dc19741bb8692)) (q (w 0x26ec58981c30a96 0x227c44d88050fca 0x214445889910e2 0x260c33c85430422) (w 0x82e52f8959088e 0x2c4c0e18053065d 0x1f8c40189bb0a96 0x21cc44088871106))) (q (q (w 0x260c33c85430422 0xbee52f8959088e 0x173c74e82a70c61 0xcbe51988170fb6) (w 0xfc467483c11c71 0xf641f782e509f2 0x20521a0c47d05be 0xd0404081c3065e)) (q (w 0x82c192836305f6 0xa5c389800f0656 0x104c0dd82c118ea 0x17d44ee8a951cba) (w 0x2aa424084471786 0x150c3ba86790e42 0x25444c1878512b2 0x4140bf817514be)))) (q (q (q (w 0x17f410881670016 0x148c02e805f029a 0x4160008085032a 0x59e03580630ccd) (w 0x416000896d0209 0x2cac32881750759 0x17645f58537042e 0x17ac545871f14fa)) (q (w 0x1b6c0008195020a 0x1e3a000c05f00ba 0x275c02fc1fb03f2 0x4160eb8935025a) (w 0x15bc6f08e05111d 0x223a0cac117020a 0x12c444841bb9c52 0x26d40dd420b83d2))) (q (q (w 0x8460eb850d198e 0x205440d82f7102d 0x73c0cd816903d2 0x1e144ef8aa9032a) (w 0x5a610881d70f0e 0x75c0b486eb1145 0x101c1f741698002 0x1294050876d01ba)) (q (w 0x206c5c1880885ef 0x82e105880d102a 0x30d40cd807305ee 0x1740ca81cf03ae) (w 0x214286800103ae 0x1c040b4878713be 0x30020b4c00103ae 0x12943b683ef0806)))))) (q (q (q (q (q (w 0x4a4086850d0416 0x3cdc61a819b0376 0x75c02e816909ea 0x1b9c41441698002) (w 0x6dc27a81cf020a 0x2dec6c2410583ae 0xe7c26383d509be 0xc9c7b6838f0212)) (q (w 0x1c7c08681290746 0x14341058f53081e 0x75c02e81690376 0x66c61a8f370db6) (w 0x25c20b4c001020a 0x65675d818103e6 0x74c0f981f908d1 0x6ee0eb806303da))) (q (q (w 0x442bf8869105d 0x1ccc0fd81f91706 0x25b44148731106e 0x6ec0ca81b703ae) (w 0x224425c81dc83db 0x2ac3f341dd913e 0x1fe43f987911706 0x7740f981fb0fd6)) (q (w 0x143407e816b03a6 0x40ca81d703da 0x5a40008195010a 0x66c0bb8682832b) (w 0x101c07b814283bb 0x1db420783ef0806 0x45c252871f02ce 0x2142b7850d0416)))) (q (q (q (w 0x30d479b86db03ae 0x6540ee878713be 0x3de000805d02d2 0x20a40b881f30ebd) (w 0x75c78681050376 0x155426586b682d3 0x66c0eb8f3700e6 0x3dc0b48c35081e)) (q (w 0x2c38e41958002 0xbde0b4819b03db 0x1b6c2ad871f0b75 0x1e1c3c2876b1552) (w 0x65417b81690336 0xbee02e800101ee 0x156c38f897d102d 0x1e143b58aa91036))) (q (q (w 0xbdc17d81e90f0e 0x66c02e86db032a 0x407b816909aa 0x5e40ba840e832b) (w 0x5a40cd819505ef 0x352a07bc00101ee 0x226c44681958b0e 0x202217dc89f1122)) (q (w 0x203440b8a331a96 0x1e1455482fb03d2 0x379413580e1094a 0x75c1908073013e) (w 0x30d418384d50336 0xcae38e819a85f7 0x82c5d184a51e81 0x1e2c04282110286))))) (q (q (q (w 0x4340948c3503ae 0x4140cd8f37081e 0x3dc08282fb0656 0x262a197c05d0002) (w 0x218c0568341894a 0x30d404282110416 0x206c406878713be 0xbec195832f03d2)) (q (w 0x17400080f7020a 0x1f940f8879c85f7 0x74c054832f9d12 0x6ec17680fd02d6) (w 0x1141f741bb83ae 0x2b4252847d01c6 0x3cdc0eb80850416 0x7744b68c35060e))) (w 0x3dc00082fb0376 0x1bb80ba 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4944303939033427066912),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,24846642993039092099235815724867576661325478240270),(28,117112015798416),(35,4888595568657767060404891605606545),(36,455612715245090992391564951686),(37,109412682498185),(46,1080937586438709342),(47,684626314707607585),(52,71032804635591001771688075),(56,386605299826214757733571640212996262854666),(58,71334740861516989502693515),(66,1523798),(67,100949106390483070995275783),(77,38689094508318756245340177),(97,71032472179812072717279247),(100,842257801975742525),(101,12987016787981905813536),(102,13577348635934797389872),(109,53199119357155448965939336),(122,13825007680),(123,6420070490377856753758),(127,103366643605651),(130,716157012140630049),(141,842260551895662712),(146,97867676172345),(167,123615100178952994481725446),(171,95),(179,113809856487558),(180,986375738561929249),(197,837756402579759239),(198,981871590655615111),(199,981886983952629915),(200,1427401516953125719047006921411474070568173597),(202,109412029908202684592807978),(205,86871888371745),(207,121510732693532),(221,8043383968864297295966),(228,5866762749257175728218),(239,10551929440373620023313),(246,842259452317032582),(264,693620869578825761),(266,91819019944070),(267,94018043199622),(268,98416089710726),(269,124804368777350),(270,14905419600110310195234),(271,92918531571846),(272,95117554827398),(273,99515601338502),(280,194621209362531),(284,1324083581899038726),(285,4036587345214876296287292840751223722029154338),(287,792729753027199111),(290,95668787273862),(291,297139765457175536830171676696),(293,7302553858654636807934968194465862),(300,101716571013289),(301,1058470171944280203),(304,594274089419844137426158207116),(310,2170465435547780508135207559380998),(316,163425616307353245215308726278),(317,10994736874783114616842),(318,747805852612901954708832616486),(322,8892357567059126861963),(328,38690090848697360352673840),(329,1053944579064430763),(330,1053937981860438154),(331,1053944578930204810),(338,212523165492200682788326650029407069528578917757329434),(344,1067478468093370536),(350,130302598029450),(372,114363102224523),(377,594281947880267333963476230187),(379,66194518502178602175176737),(392,131953275027600),(393,128650578780224),(399,1378133375302656018),(400,1085463728873414795),(402,544732307376330441674763730976),(404,102266662445202),(405,56523111931741424046579745),(406,87421711761561),(407,85771571437601),(410,932341340804694163),(414,102816753819818),(415,132506923581613),(416,1085481319381712967),(420,11677712430),(422,103366643884202),(430,96718788228419618550841369),(435,247607352773352924822072737816),(442,7505387856700126030729720984199195),(465,8892389092256384262289),(484,684626314707599393),(487,130872714015405558066536474),(496,16617195862012337906097615703833329682),(499,1878064824006098994),(500,12027736546106405347334),(501,6775131975356348764950071230414920),(511,111225640025577860217970735),(512,1085492868750647441),(518,15638143188),(519,5829828728713110102049),(526,2028466290842674116885172300431366),(529,12175256455500821782538),(530,12175328513094859710474),(531,8892357585753777610928),(533,1058459725644046478),(534,129207784661197),(535,203417369329699),(549,1000292125770471208420668547106),(555,8043708236831950323793),(556,1067478470241165512),(608,31243321878943707634555287773012210295862385197087),(609,12470512453668838203410),(618,86868264493089),(620,931043344366741608341088698420),(621,1058448728716075162),(634,87971601793171),(681,14698373277),(682,66196547657538609962229900),(684,1026942225773822109),(688,8892357585202746720437),(689,1085492868750639304),(690,1630433364417265706),(691,12323352861934109859887),(692,57128644874321996278841478),(693,96718788480624495413166097),(694,57491443542417847953778846112267059206),(696,100949106358957323512569887),(697,8296213655892576140887563882962958),(698,4722722293080878473238),(700,111225898316026437949849648),(701,1085492868415070408),(702,102815746965651),(708,194620672491619),(709,15637995687),(710,1058466323049865370),(728,8633918495294236024970),(729,8670811983991410868358),(734,2271889873848535090615370251567138),(735,13282196226605859799080),(737,16108036296),(738,16108036264),(739,15638003880),(755,32947139713123221101887532),(756,1639371844329504812),(759,12765628834750780792858),(760,15772115117),(762,16175038669),(765,1080994218401956011),(767,927828391167115297),(770,2596448044912654372142095438118944),(777,1639371844329496620),(778,8892393620597305114769),(792,33853944681719847509622818),(793,112443752355270242096021554),(794,1085487920142844085),(795,111829881547431942942285874),(804,1085489020929548464),(810,932333094467477639),(811,28455207006),(818,14351864145614343323654),(819,113813010628742),(820,14499438098204019736582),(821,14647012050793696149510),(822,14315123789751604543522),(823,14942159955973048975366),(824,15089733908562725388294),(825,15089887040847405711394),(827,1080959577744744497),(828,3514655),(829,3547451),(830,986391134678106271),(831,8892141388778314014750),(835,3514641),(837,14462634676551925514246),(839,8633913992795529773225),(840,3514649),(841,3547417),(842,981870487184056384),(843,117570471157442691138142214),(844,3416349),(845,3514653),(847,2842911),(848,927825092632322126),(849,61357154665405053803905041),(850,2810177),(852,3568546647687712776216950294539733212112158752),(854,14794739135668052885538),(855,28992077918),(856,3187015),(857,94018647244934),(858,3186983),(859,120410617389210),(861,2711851),(862,1630433364417462346),(863,1080943079768596527),(864,3481903),(865,2744623),(866,3547439),(867,3186995),(871,720663362090942603),(873,38689574254271261716135983),(874,932336942758183047),(875,586835264922934209310628372494),(876,232760536037143348928926007322),(877,227),(878,247606446115881701997610811420),(882,132505110683753),(886,3547457),(887,14647165200672710262850),(888,2028448957264014187361744988487686),(889,3318109),(890,14942313105852063088706),(892,15052993570294320398402),(899,2596428235152164041324071425015822),(901,3481935),(902,3514703),(904,2271877489007275099306782794203152),(905,132502896591017),(909,4427475311459307946008),(910,842259452316958854),(911,1085496717980680366),(912,3514711),(916,3514715),(919,247616118703174372530829410332),(921,80273610948722),(925,279805884528897659532103385105),(926,1080944184179867760),(930,8080624275417260540046),(931,3449191),(932,8080520683829738029190),(934,87971601719431),(936,1085481323139809415),(937,936862535503962271),(938,16174776493),(943,702641815480746012),(945,3481969),(946,3481963),(947,986376289995956366),(948,936862535503896711),(949,3449203),(953,80273610948728),(955,3449209),(956,716152614697943104),(957,1053922586415644778),(958,1062970472500002995),(959,130307833077937),(960,508960090381549647),(961,3383631),(962,27918336094),(963,28186771550),(964,106393515631670464040673360),(966,111227595520068409375907920),(971,936862535369744523),(972,927820695726727249),(990,684627416971264024),(991,4722789854223926640666),(1007,1080966170519486496),(1008,1099010266178748593),(1023,122408203798455938494070850),(1024,936862535235256395),(1039,1080992566047309996),(1040,12618090910408166268950),(1042,837749804301860922),(1044,80273610948672),(1045,316940156329556390618482655263),(1049,1085497267870892232),(1051,981864992377716826),(1053,837728358858350635),(1055,1026919683100868776),(1057,96718788228419618752167965),(1059,2454431560583041301546289728946210),(1061,8633923006042299809964),(1063,8633918497494601515146),(1065,1053958323832209555),(1066,87971601784974),(1068,716158662683549838),(1069,846779546028163206),(1070,1072104436920664117441204715567),(1073,12618090910408166268998),(1074,67963555842068352477073370509482319890),(1075,13466420430076284846086),(1076,932333094467453073),(1077,111611974123661),(1083,102262702284858),(1169,1639370194860736556),(1170,95667176218673),(1172,196819561537603),(1173,196819561537571),(1174,113813011112078),(1175,70729060313450381449445510),(1176,2596381181642057859973874815516686),(1177,7584161888),(1179,4722789856972772868128),(1180,10589007594799740878880),(1181,131951596798041),(1182,10551947470165694996502),(1183,708167595791306944670606041110),(1184,11806425149669892284448),(1185,1085492868750647503),(1186,299615645461891771489036132384),(1187,837722313356206107),(1188,689133765377703966),(1189,13577312604388730871887),(1190,12986944725439260139551),(1191,13872496542763753201752),(1192,27717009502),(1194,4722911482202540408888),(1195,136129065564566394709447286690768507650079),(1196,4722803383716452892704),(1197,316932297315501115712523730970),(1199,8855148803293056737310),(1200,990912328437547147),(1202,3481959),(1203,38689869460746878073749542),(1204,4722911475605470642232),(1205,4464634545523806421080),(1206,102262702350425),(1209,55616380669045303061651592),(1210,1026937277300465809),(1211,3547423),(1212,1058448728514674830),(1213,269902968788123804504984715298),(1215,12987052816778052313120),(1216,8855419025868775497821),(1217,28723642462),(1218,264946673867810079443064709137),(1219,12765583798204147130397),(1220,8855139778499468304443),(1222,1058442130840871051),(1224,1914089222441615402),(1225,10551947470165694996494),(1226,86441775180659589822799886),(1227,11142315338119512449038),(1228,747786512751789650465547075598),(1229,86871082803233),(1230,120410483581133),(1231,38689205287875585987829785),(1232,911162559004888571988586995760),(1233,8356652372349728772538716756770848),(1234,34458075442046894512341010),(1236,16375980203),(1237,132506923630800),(1238,7490080713748104462364),(1239,132506923581642),(1241,102816283861146),(1242,87971601793177),(1243,932341340871843994),(1244,80273610948694),(1245,38689869460746878073782314),(1246,6235720156976914792584),(1247,3514721),(1248,2892097),(1249,2596388618048186549767876863672352),(1250,3416379),(1251,255041945144283802426570653710),(1252,80273610948704),(1253,6862904954082770862138),(1254,120410416455834),(1256,5866722219609308266574),(1257,14765433011),(1258,932356186829086879),(1259,720663361889640587),(1260,96722773423235416013013024),(1261,199018786103370),(1262,1876188),(1263,3449175),(1264,3383639),(1265,4722789853673566847002),(1266,125359158419656),(1267,240188780772721979183956623392),(1268,932333094467485835),(1269,932341891634380959),(1270,98967590600793),(1271,14315123807345938333762),(1272,1876156),(1274,788217906391629963),(1275,720663362091032723),(1276,842261101920067731),(1278,106389641527148872540094481),(1279,986391133402873998),(1280,120960977592525),(1281,564549020739889268130908872841),(1282,842260551895662682),(1283,1058448728581857446),(1284,788217356300238987),(1285,842269348257251467),(1286,1058466322915647686),(1287,1062978718233223343),(1288,932341340804694166),(1289,100948885029553636389298190),(1290,2892111),(1291,3416411),(1292,34760011924706101771681818),(1293,1966209),(1294,129),(1296,936862535571275915),(1297,8634058125577939419334),(1298,981847947531182163),(1299,119853613244499),(1301,837755300248821821),(1303,13208413754460270542886),(1304,8633787858466026315806),(1305,1053929181136314398),(1306,1053905541636317280),(1307,981870487116439579),(1308,842269899086766219),(1310,132506990280872),(1311,837756402579324955),(1312,4722789838828884639758),(1313,8892357583554284716208),(1314,1062978718233125003),(1315,131955691233424),(1316,96718788228417968880746513),(1317,6494024117452704669832),(1318,8634062630277010899082),(1319,102814673166397),(1320,833263249520951440),(1321,102816753819802),(1322,10551929440923711389721),(1323,2028404384168011861222355525255174),(1324,113643749955256794804297784),(1326,3416435),(1327,4722803383716721393696),(1328,11142315338119445266446),(1329,316932297315451575566866841614),(1330,101166211055667),(1332,1026941125658230984),(1333,4722789871818260496410),(1334,936862532081139847),(1335,986375739971518560),(1336,8633913992245169733770),(1337,4722848418613416312911),(1338,657603620183785518),(1340,1085496718115152076),(1341,932333094467453063),(1342,129207784136843),(1343,1058466322848465038),(1344,8892393606303452627088),(1345,129207784038539),(1347,13651581469692323971154),(1348,111225640025575111036100625),(1349,132506923581610),(1350,990912328639144083),(1351,1058448728581857422),(1353,134156593750236),(1354,8634067138824709456076),(1355,1360181105307025455),(1357,1099010266179010764),(1358,15839494325),(1360,103915594293390),(1361,132502963167313),(1362,96218677321870),(1363,8633913992245169840270),(1364,3416427),(1365,7626978365443625745080110658355225),(1366,14765490285),(1367,14764843069),(1368,16443400338),(1369,104576031436796394391986205),(1370,12482977850),(1371,114363102093451),(1374,86441553765684210439553055),(1375,129207784562893),(1376,788217356233130129),(1377,5866758253904959512715),(1378,1012661248707141040212998701062),(1380,4722789838828884672534),(1381,102815746965565),(1383,12987052816778924777545),(1385,38689094625413994817773590),(1387,16616688747293212372292601788047179791),(1388,1058448728715903115),(1389,3579091739248066830361),(1390,114363102478471),(1391,123615100291544634567647238),(1392,114363102478536),(1393,13208413754460270772294),(1395,936862535235461255),(1396,94904624852840169098043423),(1397,12765561280205473407007),(1398,16376496221),(1399,500915750973232424705161973518060919259202),(1400,8080583734224185606283),(1401,1630361895557636173),(1402,8707921672962785788108),(1404,4722803383716721328160),(1405,132506990280809),(1407,851278747542053002),(1409,10551893412126692425745),(1410,8296213655892576140887563882840074),(1412,1053937981860438159),(1414,981886983818403975),(1418,986391133067272331),(1419,4722789856972772933664),(1421,792729753094414482),(1422,8892389113699881304268),(1425,117269494144196338226946082),(1426,2068998919981883390543564107759622),(1427,120960977551387),(1428,120960976511003),(1429,132506923532469),(1430,15839494356),(1431,122407096840658888262115334),(1432,1062978719844114637),(1433,901329760518984575619112189995),(1434,986391685037965469),(1435,1777869),(1436,125359158263965),(1438,1639371844329545772),(1439,11806353092076122865689),(1441,122105197422654854925770786),(1443,132506990485703),(1444,132506990485680),(1445,931043344366741608341088960596),(1446,8892398117600668303566),(1448,12322848430735546228806),(1450,851283146058317978),(1451,1058449279075721355),(1452,130305953980587),(1453,102816485294234),(1455,120960977633482),(1456,103366625956794904088928263),(1457,136128068501605072126751667825461470355474),(1459,1053958875198742702),(1460,120960977158219),(1461,8634062628074497917066),(1462,8634067138824843673804),(1463,1085496717443973321),(1465,13651113095329265180691),(1466,12618090908207934595091),(1467,4722888963654916227154),(1469,7969754636150751019153),(1470,797232803033186448),(1471,12766061181414520012826),(1472,8670811985642087702675),(1473,38689869442725882091987023),(1474,13356541691036068233258),(1475,1062974870412394684),(1477,124806650757288),(1478,932332544577454225),(1479,1058466323519676623),(1480,8670987639222433071242),(1481,13208386729564038815814),(1483,15839617226),(1484,1103511116020621519),(1485,67132504457827065467285634022837059613),(1486,6937391252185562137352696987500616),(1490,72846451628437177124905160),(1491,13355924648406880313355),(1492,120409073991837),(1493,163425616528745694349412614150),(1494,1666430276136091730),(1496,129757137559709),(1498,792729753027223687),(1499,1058449279075868826),(1501,1085463729074946190),(1502,986375739837407374),(1503,932356186829086859),(1504,262466865186225991416331493382),(1505,120960977551507),(1507,1085463728604979342),(1508,936862535235526815),(1509,70730204160228680669446282),(1511,71032730812578761746538634),(1513,235301998436383),(1514,932341891634348177),(1515,103366643761299),(1516,1085497266528559277),(1517,10551947455322220896270),(1518,11806767457876792705056),(1519,1026941125658214554),(1520,1896072624640639014),(1521,1085481323207401670),(1523,12212194965348715659298),(1527,689133765377704022),(1528,98416425255046),(1529,8412701700842472407194),(1530,16616688737389691836617105506075492358),(1531,8633913992243559088263),(1532,788210208669253766),(1533,8043465016613079097377),(1534,7711671320714378879023),(1535,121510732496924),(1538,986376289995858059),(1539,1058470171944542378),(1540,13872474023115677761624),(1541,2089335797133173826439968242941962),(1542,1098998170074448028),(1543,8855274904080005603375),(1544,4722789847626051567654),(1546,986404327542382734),(1547,120410080534685),(1548,87421308977238),(1550,14832787602),(1552,87421510402063),(1553,8634004038396106489894),(1554,15637995654),(1556,13651113095330943262770),(1557,129207784546474),(1558,927828394320977935),(1559,12322888959833724805134),(1560,109413085282471),(1561,66800641758581733673123996),(1562,10604380193),(1563,7600896314770914394139),(1564,8855274911783164182555),(1565,702614322387607579),(1566,1085496717980688557),(1567,12322934001327489499150),(1568,111228775972070390909116463),(1569,927828388952268815),(1570,98967590600818),(1572,788217906391597191),(1573,788217906391621767),(1574,986376289995923603),(1575,8412526042313250930856),(1576,15839232093),(1577,846779545692659851),(1578,846779546095444138),(1579,810742502202261534),(1580,87421443252359),(1581,15839232180),(1582,1080992566047310001),(1583,98967590600768),(1585,788217355763310656),(1586,842260551761551502),(1587,6510288960),(1588,842260551895662656),(1589,986399381686542483),(1590,5302181952),(1591,833260500339073088),(1592,1080977169931051089),(1593,121510666330258),(1594,16174669997),(1595,129207784300717),(1596,788217356300238983),(1597,842269349196808334),(1598,96218677100679),(1599,716157561896435770),(1600,1062952878233460907),(1601,12081012907),(1604,7315628093),(1605,1085496718114914480),(1606,12322906976431257542726),(1607,6457076578413041164321),(1608,510083890325488161882828259462),(1609,1099010266178748588),(1610,102816485359786),(1611,752189109372567687),(1612,1058470170803527855),(1613,8670811983991209574535),(1614,131957100322997),(1615,6457072074813548388382),(1616,788223404620783751),(1617,96768768532615),(1618,8892141388779454971934),(1619,1085496717980590253),(1620,132506923163821),(1622,1058466873409249419),(1623,65289410570967669760229521),(1624,1378133375638200343),(1625,4722848418062922276878),(1626,7490215850328657715346),(1627,576496490189815840),(1628,8043492043707663343646),(1629,94018915721354),(1630,11585037196439035723823),(1631,990912328639144093),(1632,13355929156955920621615),(1634,1058466322915647630),(1635,1245273),(1636,10201276503),(1639,5829855740962542395422),(1641,83570534850647),(1642,96768768655499),(1643,711635268088307742),(1644,86867928883230),(1645,128104850071694),(1646,8634058125027780444298),(1647,842274297133392019),(1648,6936818041062713122950),(1649,918845935957803149),(1653,100949106403997718168330257),(1654,1582191371073917348503010435743750),(1655,128657693171867),(1656,120406858768467),(1658,13208386729564038815782),(1659,8670996655768945770638),(1660,51680335159311),(1661,7600761199081552486428),(1662,8744810635517526139046),(1663,132506923434160),(1664,981899631557959818),(1665,102266662445211),(1669,8892393618396201476263),(1670,87971601817747),(1671,70730204160226477888061574),(1672,932339140640465030),(1673,702614872478982169),(1674,792729752087707787),(1678,8707921672960638042284),(1679,1085481323139948679),(1681,788217356098846858),(1683,927820695659610193),(1684,6863017556718577172626),(1686,131951059410991),(1687,936862533691826311),(1689,1058466322848489614),(1690,594282251329500161835642519694),(1691,103367327014139447355301910),(1692,128650444619881),(1693,564555066033151200969620537478),(1694,828760199716397191),(1695,98967590600824),(1696,129206508961931),(1697,8412701699739739078795),(1698,87421510377614),(1699,12618554794364461842454),(1700,1932164093352542230),(1701,13355924648408021327914),(1702,1058449279075877039),(1704,8707921672962181816463),(1707,132505916514461),(1708,13651113095330339184727),(1709,1026923531391565992),(1710,65893947393870761792094364),(1711,990912328102273181),(1712,1085463728873414798),(1713,8670811983992216232071),(1714,68915671606559082154393745),(1715,103367622207080622914215958),(1716,4722776353871411855374),(1717,8670987630975357599883),(1718,1878064824006230066),(1719,120410617364555),(1720,1058457525480226987),(1723,8080516174183870578843),(1724,927828390495969310),(1725,102816485359770),(1726,13577884622014814830640),(1727,986391133402144811),(1728,87421308977176),(1729,1053941280395296874),(1730,1026919682631098536),(1731,927840490828922958),(1732,981870484633411611),(1733,708167594684214036332414230542),(1734,981897975645864011),(1735,8892357580805304287377),(1736,927820695726317583),(1737,4464548966684787605536),(1738,8043483057952845250653),(1739,98967590600800),(1741,4464548966684519170080),(1742,711654509138894875),(1743,6862891406993494630427),(1744,232756908816962640674497576974),(1745,1085481323140030609),(1746,100953939423923432374001678),(1749,720663361889624199),(1750,96718788444595699669393440),(1751,1819518574713471015),(1752,3506304),(1753,927794302950825999),(1754,132506923212893),(1755,436884902009831455),(1756,13577312602188029632529),(1757,711652310853885985),(1758,1085463728873529489),(1759,6936696433977169379421),(1760,101167016362023),(1761,711616023278788623),(1762,11806461196059701379097),(1763,797207507151290400),(1764,932341341543014539),(1765,3383424),(1766,846779545021571229),(1767,7969754632302258978961),(1768,932341341542989959),(1769,648574427944591439),(1771,2596388618048002032782592708960270),(1774,50180425894263872336332128754988285986),(1775,8670956117324985655441),(1777,788217906391629969),(1778,1058442681200550027),(1779,842269899086995626),(1780,1914089222441812010),(1781,932341891634380939),(1782,1058466873409659027),(1783,2454419179369444230804929025466374),(1784,70729798237268071574225031),(1785,113811266068615),(1786,87421711687819),(1787,1058466322915647623),(1789,986402681496125579),(1790,986402681496150155),(1791,117570471193471488694116358),(1795,932356184748441735),(1796,12765628834200420605963),(1797,38689094571355955815170065),(1800,96768768688167),(1801,153824247165813226898073070772647151149090),(1803,788225053955334286),(1804,3408000),(1805,3539072),(1806,576496490458316832),(1807,47283362340893),(1808,576493741612089370),(1809,38689205319406831364472861),(1810,842269349196734606),(1811,1053939631262097546),(1813,122406174417886809864421391),(1814,684626314170916880),(1815,8043428987816060264527),(1816,86441664446142054620454934),(1818,96218610016398),(1819,4169387534761486311456),(1822,103916399558752),(1823,109412029908191688335450154),(1824,8892357563211104788625),(1825,3164372847091071323663716176887839),(1828,316941969976580766386052390937),(1830,132505916629165),(1832,1062978719373934731),(1833,927820692370874383),(1834,123314123386407213708361757),(1835,2596388618048186549767325564010527),(1838,1693423836756484184),(1843,15827716260403152658446),(1845,38689205319406831163146266),(1847,8117346603139205382289),(1848,1026923530653221003),(1849,15369371760),(1850,1103507265045233832),(1852,55617266144289887205113992),(1853,8117382631936224346265),(1855,1053944579064004651),(1857,5756032705081943482384),(1859,842259452384034912),(1861,927807500848914503),(1862,47152829871938695366139930),(1864,13208332681419566997542),(1869,5866771764703841624203),(1870,3579091724402713559069),(1871,129757070459037),(1872,109411734719758510718410799),(1873,38689205319404632274444320),(1874,1080962878159519856),(1875,7600761173241754034209),(1878,103908144267292),(1879,38689869402193485445652502),(1880,156546505898354161178027518096747805097990),(1883,7627107077052347255529651009388617),(1884,113810192195719),(1886,1026919682966642856),(1887,1049464069583937707),(1888,7018293135022669957784852675117087),(1891,1053944575439527979),(1892,8855491099955487432747),(1893,981834202629136455),(1894,8671001163215454716076),(1897,1080947480969617441),(1898,83569393541151),(1899,711652310518341665),(1900,851274898848587840),(1902,38689795628729638756933664),(1903,837753100084912186),(1904,1062952876958261403),(1906,5801279234161443803774831741747232),(1907,66193411427284663700545561),(1908,71032730817082911062605962),(1910,129207784562827),(1912,38690090848697360352739384),(1913,134702658117778),(1914,8043618171433854951451),(1915,579412158159077015415417094191),(1918,708167594684214036332414230550),(1923,8670987639219748421766),(1924,102816350814342),(1925,8855328947281171587153),(1926,120407261962387),(1927,129206509232267),(1928,927820696128970767),(1929,932332544376094859),(1930,487301631484064890391735115939970007236679),(1933,7674777890848593273003),(1935,15975362285431414972430),(1937,16107044953),(1938,981850695974756381),(1939,20106946762928426961919654196513439778),(1940,981871590654828571),(1941,106389641527148872540086289),(1942,8412557569709665771688),(1944,299615645461891771488432029721),(1946,716158662750658705),(1947,86871619936289),(1948,648571676950536217),(1951,837753100084658209),(1955,842260551761551505),(1956,842261101920100505),(1961,129206508986507),(1969,716157013214765195),(1973,102815075917981),(1974,846779544618745990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77640981e9112d 0x155407080451b1d 0xc84039809f1496 0x66c0ee832b060e) (w 0x6ec0b48f37186a 0x17400081d701ee 0x2b4252847c8417 0x13e41ec80f505db)) (q (w 0x277c35b84af010a 0x66a17dcc670f0e 0x40dd81690d6e 0xf7c17688088657) (w 0x12bc04284f907b2 0x7a43c389df0656 0x30d40cd84d505f6 0x5a4105805d01ee))) (q (q (w 0x410880010376 0x6ec0b4819b05ee 0x331c41040018002 0x2c40ea8117025a) (w 0x277c38588db0ace 0x23ac49087870cae 0x3de000886f0ee6 0x1f64663854915b5)) (q (w 0x275c6fa82010ff6 0x1dcc47588a101ee 0x3abc49040f78002 0x236c08b812d198e) (w 0x23ac3b980f71412 0xd6c6e040f78002 0x9ac1db82d102d3 0xc9c7b6838f0722)))) (q (q (q (w 0x1c7c73f41bb8016 0x82e43782ef059a 0x7fc3fd81591d19 0x6ec444820b0f6a) (w 0x254435786e30d8a 0x23ac082805d0db6 0x4c40ea808109ea 0x443788a101ee)) (q (w 0x11b41fa841c8423 0x1c342a28a13010e 0x21444c18af912b2 0x448a80e71216) (w 0x2a446487b5091a 0x7540408211066a 0x447580f70262 0x10cc7454087820a))) (q (q (w 0x45c46d8af109fe 0x27410081d5198e 0x1c8417787b513ae 0x1d241c88983126e) (w 0x3de43788a10ee6 0x3c443fd8433182d 0x1ed4177820b1d3a 0x1992108c88910de)) (q (w 0x13f459183e5097a 0x236c74e835d09fe 0x1fec3ec8cc7022e 0x2746fa820103aa) (w 0x1c84362821113ae 0x25444c186af0dc6 0x1b6c49080f71112 0x242c45a885100ba))))) (q (q (q (q (w 0x1dcc0268087020a 0x448a886f1142 0x84625e8eb081ef 0x13fc27e83e507ba) (w 0x256452f8721088e 0x22d442889211306 0x236c02689151216 0x28240968cc7022e)) (q (w 0x414000877301ee 0x1b8c36281ba81ef 0x75404089510d5e 0xbb643788a10262) (w 0x331c7518e5514bd 0x19cc48588b511b6 0x3a741ae82e705d6 0x2ac3fd87d91192))) (q (q (w 0x82c3da81ff0402 0x254435786e30d8a 0x17436d82ed1112 0x3c34082890b10a2) (w 0x4c40ea8081010e 0x443788a101ee 0xd6c1c88b16810f 0x4144508cdf1eda)) (q (w 0x30bc04241058016 0x20408289830e1a 0x2a43da848d122a 0xcd4464813103aa) (w 0x21e00080f7010e 0xccc11a829d0e35 0xb3c16688db023a 0xbbc04d8a41126e)))) (q (q (q (w 0x3de35786c50112 0x140446480810681 0x260c39085751482 0x3742038a20820b) (w 0x1294050866708fa 0x105428289ee85db 0x23242b88b831d46 0x47c090866505da)) (q (w 0x39243ec8203020a 0x22d442888db0972 0x1c34490804d1216 0x245472180731306) (w 0x23ac02e80f70f6a 0x24543b9881d03d2 0x21bc00088a1010e 0x15c446440f78002))) (q (q (w 0x236c57884130866 0xbb62528dfc820b 0x260c38681050ee5 0x82a082c91510de) (w 0x1892105c86f0112 0x1be419b83190966 0x3a8c582871b087e 0x214408e85711bae)) (q (w 0x1dac386890b116a 0x19e471880990f0e 0xc6460542f79306 0x39fc77b82d105f7) (w 0x1abc362890b116a 0xb9c38f888910de 0x255c0e1893702b6 0x1ed417688c90132)))))) (q (q (q (q (q (w 0x1b1408288890416 0x1744c186af0cf2 0x7a448588b510a2 0x1344508087103a) (w 0x1b6c48a886f0ee6 0x3de07b80011242 0x2dfa082c90d0509 0xa1646d86670972)) (q (w 0x1dcc05989830e52 0xbb644481631242 0x379413581951235 0x2c0c3da83070642) (w 0x260c3c286791552 0x22240b182ed1192 0x7a448a88eb020a 0x1dcc4508087103a))) (q (q (w 0x4490805d01ee 0x10cc0598666820b 0x199400d8b0485db 0x92c5ba874b0e9e) (w 0x236c6118ea307be 0x161c48588b510a2 0x1d1c4c187210cf2 0x248448d89150f0e)) (q (w 0x41412d82ed1192 0x20740f485fd0db6 0x1dcc02688a1010e 0x13602e80f70002) (w 0x20740f48e4303da 0x4450808710de 0x11ec2bd843c81ef 0x232438f8cdd094a)))) (q (q (q (w 0x265455e87b50102 0x1b1407b88890416 0x23ac4c186af0cf2 0x20740f4890d00ba) (w 0x13400588a1010e 0x3de00086db10de 0x1f6409480c30375 0x236c1568ee7052a)) (q (w 0x7a41938f6d071e 0x3dc026800b103a 0x1abc36289510dc6 0x4450808710de) (w 0xb3417286148187 0x199c23b8081184a 0x26ec66084130bc2 0x21bc48d8e7f0b0e))) (q (q (w 0x12944448921122a 0x1b1436d800b1dd2 0x4163c28aa90d5e 0x93417382f711b5) (w 0x70c6db893702be 0x414464809912ae 0x30c444820b0f6a 0x260c35786790d8a)) (q (w 0x242c45a885100ba 0x2284043881d03d2 0x1b6c48a886f009a 0x30e07b80011242) (w 0x1b2400183e516c1 0x38243138331063e 0x2ddc39087290ed6 0x246c2c389830f0e))))) (q (q (q (q (w 0x22d4428836f0b66 0x20414240f78972 0x58c33c8729132a 0x236c07b888917a6) (w 0x2284043881d122a 0x30c02680e70016 0x30e00088eb1242 0x14144158b630a01)) (q (w 0x12e45c18ea307be 0x232446d89830e42 0x242c42889210186 0x21c40e81e9122a) (w 0x23ac02680e71142 0x97c18a404d8002 0x30e1218df0810f 0xb84171825f1e59))) (q (q (w 0x165c1168ecc81ef 0x6ee05d8bf8820b 0x2bc20f6c289071d 0xdea105c00b0312) (w 0x60c4b0424d84e6 0xbb6145830c850b 0xbde2cc859b0c21 0x82a18fc355071d)) (q (w 0x7d43ea420b8866 0xad403f43218f62 0xbb2195c0dd01c6 0x176c30882630556) (w 0x60439e42ed8c2e 0x2a0c0e8433582fa 0xd0605b81d4866f 0xd0e3e081eb0fc5)))) (q (q (q (w 0x1e421a5ccfd0c2d 0x14b21d8c1e503b6 0x22ea1eac15702c6 0x7a444d43f18bfe) (w 0x7a4448440791e6 0x22340fd87a0882b 0x7ec3d744399176 0x117607689a488a3)) (q (w 0x205a20ac4151019 0x2fec4484469880e 0x226c0fc87d28963 0x114622888f289db) (w 0x17c3e681f50f4d 0x13de0fc89c880bf 0x1dea20ac41511b9 0x122c47345259bea))) (q (q (w 0x13b4479454d9172 0x1fb40ed880e89db 0x2d220cdc19b1126 0x122c40c45558bd6) (w 0xd7c33645679012 0x15fe11980368adf 0xf2602f83c91125 0x22322d1cae31029)) (q (w 0x262444e45bb9d4e 0x17fe6fa87bc8b83 0x1e1a30ac289042d 0x7bc3c9464182ae) (w 0x16ec45d464b8fb6 0x1fdc0f988f48b77 0x23e40f4881c8ca7 0x1a0e6e587348ceb))))))) (q (q (q (q (q (q (w 0x205a342c15714d5 0x2e1c41946899972 0x192a34ec9f10bd6 0x55c0e043b18762) (w 0x7160ab81c48383 0x161227cc15709f1 0x55c2c0458582ae 0x70e0ab81c28b03)) (q (w 0x14ba0e3c157038d 0x55c296452f82ae 0x14ae0ab852a8a5b 0x13fa2c1c1570b05) (w 0x55c28044ff82ae 0x13f60ab84fc8a03 0x13ea298c1570a61 0x55c4d144fb82ae))) (q (q (w 0x11ae0ab846a8c97 0x11ba236c15708d9 0x55c498446f82ae 0x1aae0ab8a408d4f) (w 0x279a357c15714bd 0x55c4fe46c982ae 0x1b360ab89548d97 0xfaa32bc1570cad)) (q (w 0x55c43243eb82ae 0x1b9e0ab89e28dc3 0x2d42374c1571591 0x55c1a446eb82ae) (w 0x1bde0ab8b9c8693 0x259a37dc15712b1 0x55c5bb46fd82ae 0x1c260ab8af88e03)))) (q (q (q (w 0x368238ac15712d5 0x55c6c5472582ae 0x1cc60ab873a8e4f 0x366a36cc1570db1) (w 0x55c6c9473982ae 0x1b4e0ab86d28e77 0x388a3b6c157126d 0x55c4dd478582ae)) (q (w 0x1e2e0ab8c108f0f 0x33e23dec1571cad 0x55c73547eb82ae 0x1efe0ab87be905f) (w 0x3a7242fc1571c15 0x55c724486582ae 0x21ce0ab8e3690df 0x284a451c1571de1))) (q (q (w 0x55c77e48a782ae 0x249e0ab8968920b 0x26a000c1570001 0x55c02e409b82ae) (w 0x24c60ab8edc80bb 0xa42302c1570c09 0x55c569429182ae 0x24de0ab8f2a926b)) (q (w 0xc920c8c1570321 0x55c4e1432582ae 0x1360ab804c92a3 0xd4410c802b05c5) (w 0xac63e4157864e 0x254e7338db08433 0x13fa4aac7291b61 0x369446a49578e42))))) (q (q (q (q (w 0x24f46cf49598836 0x370c3d1495d8382 0x258e04581c492c3 0x1be24b3c0890389) (w 0x161228cc5190a3a 0x182a28ec3bb1382 0x1cd43b08583089a 0x17e403a49698922)) (q (w 0x120c2a3858280eb 0x6ce07d81b292d7 0x4d24b7c1530385 0x1bc24b8c0050016) (w 0xb2a079c4d301e6 0x9245fa497d8492 0xb340758057003e 0x1b140e281c3059e))) (q (q (w 0x2f624c1c33312ee 0x28542c149898bee 0x263e13989229317 0xee24bec97d1bb9) (w 0x260e37683bb1306 0x46409d80e90381 0x73c0b5873281d3 0x268e74d8c590233)) (q (w 0x2696051809d0e65 0x1fe40fd89a30f65 0x206c0fc87d703e6 0x1cca4d1c1d703d2) (w 0x268c093812b1bea 0x206c3eb87f90f66 0x7a40fc81f303f6 0x4ac09387329347)))) (q (q (q (w 0x26c623b88c6934f 0x6d24d1c9a3113d 0x25dc70d40d781ae 0x27060c08ad89377) (w 0x34524d1c9a311ed 0x4fc07249c38016 0x275e03c89cf835a 0x1b9a4f1c2e50ed9)) (q (w 0xfec5a549e784e6 0xd7c33987710df2 0x1dd422382e705d6 0x1bec357876d064a) (w 0x241c4d186631b96 0x133c281884d1166 0x13a4273864f0722 0x1fe24f8c92111ee))) (q (q (w 0x7cc0c849f383fe 0x100c50641918cbe 0x80c0a144038812 0x27ee32d89208813) (w 0x2f3c50583551381 0x90c4bc49c18db6 0x284e410889093fb 0x285619380fd071d)) (q (w 0x226250fcbcb08fd 0x4045264a218b0e 0x44504a29830e 0x2a9463d800c945b) (w 0x3642564a3b8512 0x1a1625c86849483 0x3ab2525c72110c5 0x14c252dc16302aa)))))) (q (q (q (q (q (w 0xd143274a5f8972 0x29ae2c3891a94cf 0x17a234fc69f0a61 0xb3c1a4486790ce) (w 0x340048d3a94ef 0x37c03082bc801b 0xe5c3f6406188f6 0x10f478d8294950b)) (q (w 0x3442155c2ab05d2 0xa4c14b80050166 0x2c240028d108527 0x161c47b4a91852a) (w 0x5d40d9853c9533 0x2a7e3ab85e88367 0x219e13b826f10cd 0x2ae615482a106f5))) (q (q (w 0xbea55dc2ef0f69 0x264a17dc0f100b2 0x70a55ec1630d3e 0x12e42964ac78112) (w 0x2b3625c85009593 0x1ba2568c0b11bf5 0x12e43804ad3829a 0x21ec42187ec95ab)) (q (w 0x21e256cca1d1126 0x2e1a482c90512ba 0x143c37d495d8bd6 0x7d60fa809a95b7) (w 0x113e2ec844f15e9 0x1902126c1590499 0x2bc63118ae58ed6 0x195a57bc3650f8d)))) (q (q (q (w 0xf742d24af98ec6 0x2c0613185c495fb 0x182a582c3910ed9 0x1d8c4d04b0785fa) (w 0x9ea4d0c657196e 0x385a13dc4250d76 0x1c8428044258506 0x2c261788cb68d77)) (q (w 0x38624acc95908d5 0x2c2e25c83e787ce 0x2c3e10782130ba9 0x1402588c099038d) (w 0x2c4e29881c708ce 0x14ba58bca1d0ed9 0x25840e14b198826 0x3d1c4dc4b1f9016))) (q (q (w 0x223a590cc591bea 0x264432b4b3b9c3e 0x1f24590880a9323 0x1fa446681f903d2) (w 0x2c86042888f1676 0x1e8c46681fb111d 0x4bc4de4b219642 0x260c70d403f807e)) (q (w 0x1e425380e4937b 0x89c115830e894f 0x2d063b286569677 0x2c225a2c3911c39) (w 0x150c3844b498cc2 0x187e30f8530969f 0x36c22dec2510b79 0x2ac23e4b518e1a))))) (q (q (q (q (w 0x264620d899096a7 0x12e45aec41b0a61 0x2d8e360865696c3 0xb3c16882f3181d) (w 0x2d9621f842285e7 0x295a5b8cae31131 0xdec029801904de 0x36c433c86e90386)) (q (w 0x1be2029ce19138a 0x2aaa5bbc5050a16 0x3032555c6e30eea 0xc1411f4b79948e) (w 0x2e1e1cb8b1696ff 0x255c6d84b8983de 0x2cb25cec3df172b 0xce452b4b9f8bd6))) (q (q (w 0x4ec12780150546 0x71409e83bb01d2 0x3a62f58a0e802b 0xedc17a82f90add) (w 0x125c4f7413d8772 0x32d429e41c58926 0x1f8462a424f8a76 0x161c3b586230c52)) (q (w 0x177c50e89170c82 0xc5c48e86db00d6 0x24445eb83890e7a 0x1c0217ac24310b6) (w 0x239c25c82f98b0e 0x28740c388d7123a 0x245c649873d0c52 0xbd4145827f0512)))) (q (q (q (w 0xbd6121885b1222 0xbd41d083a51d49 0xd4c1c742f5847a 0x5cc0bb873c8673) (w 0x22740f28b048927 0x20643d8885b143a 0x282c04f806305ca 0x1417a82e305ba)) (q (w 0xacc75244978512 0x9661a282dd04b2 0x207a1a2c34d06b1 0xd3650382dd06fe) (w 0x206446281e5138d 0x2d405c814d0826 0xa2c5db85df0102 0x1b6c4888c5d12f2))) (q (q (w 0x271e0f2876c8adf 0xdfc17180b51032 0xc0c3d8856f0722 0xd36112834d05ca) (w 0xacc15b85db18b9 0xd34752827f05ba 0xc8c17a86db11ae 0x287424b83270e7a)) (q (w 0x9641a2434d913a 0x96617a834d06b2 0x1b8c1db83a70ca5 0xe4450e8dcb113a) (w 0xd3417a835906b6 0x125e64e881e868b 0x964145827f068a 0x96617a834d06b2)))))))) (q (q (q (q (q (q (q (w 0x19e43718015076d 0x372c37480510d22 0x20640f086ab1b62 0x287448188491162) (w 0xcd40f64015913a 0x96409881330e7a 0xbd60f086aa83db 0xb8c10c80630e79)) (q (w 0x76c374421984b2 0x1fdc40c8a1d113a 0x53410c82430926 0x285408b81ed071e) (w 0x79435341ed84b2 0x1ec450e889d1032 0x20404f82e5015e 0xd4417182dd02ae))) (q (q (w 0x96408b839103da 0xb8c031815683db 0x7b41c4838d06a2 0x7a447a415784b2) (w 0xb84172876d03db 0x28741c8881906ae 0x55c1448cbb113a 0xbd444e421984b2)) (q (w 0x1cf409487d5143a 0x45c10c80810056 0x9641448cbb1032 0xd9400a421982ae) (w 0x4bc3ea8515113a 0xe2c46b80fd0e7a 0x32ec48f811706aa 0x55c10c82590512)))) (q (q (q (w 0x55e50e8e18802b 0xc3a10ccb410ba9 0x1fea12cc221043e 0x224a17ac8a103b6) (w 0x38441a443359daa 0x8643a382730b4e 0x23d450d89330c82 0xd164788587147a)) (q (w 0x316a1a6c22b1901 0xacc15b83558456 0x15be54c88f08927 0x1784329ccc110c1) (w 0x18a44d4864d05ba 0x1a4652e8aa90c46 0x169c3aa85af11e9 0x386447c86910466))) (q (q (w 0x1a4650e865712ca 0x19942f082770ba1 0x16dc47a866d147a 0x1bf42d383e50b5e) (w 0x20e44548299044a 0x386455488f911da 0xf96478865712ca 0x316c2f08cfd0ca5)) (q (w 0xc6418e83e50466 0x15bc46688f10d22 0x3864554836f0456 0xf964798493143a) (w 0xdea2b7c75511e9 0x218413986d305f6 0x25942d3823305ba 0x386432b8933138a))))) (q (q (q (q (w 0x28f41a2858711ea 0xa641128a1d11e2 0x124c47988ed1152 0xf9415682bb0722) (w 0x17841ff856e8577 0x1d8c44983a506aa 0x287447c88610cae 0x379c47882bb10f6)) (q (w 0x320c24982bb10f6 0xb2a15dc8f70456 0x9cc3c542fb85e2 0x1aa21a2c8871232) (w 0x7c6ff8b230726 0xb440e182e705d6 0x1b8c13989970d56 0x19ec4bb86c51b96))) (q (q (w 0x177a1aaca1d1c36 0x250a1f2c435051a 0x1a2249c4a1174a 0x214c52640698862) (w 0x357a2b7c00b030e 0x80c65746538ab6 0x33fc13189aa8d23 0x1a9e1d38e9e84c7)) (q (w 0xa2c16f825712f1 0x207e0978bee8d53 0x34e0a380d30289 0x314a0d5c1730355) (w 0x36406b428f851e 0x214e04c846e81af 0x1902430c1e512cd 0xc0441f496797c2)))) (q (q (q (w 0xc8c38982dd1353 0x282e2c38af0940f 0x230c4608637116d 0xcd2507c8b9118e) (w 0x1f3440781e183c2 0x28d447843359e6e 0x1abc67884fc942b 0x2b3250dc64113be)) (q (w 0x11546714a3587be 0x37c157829488ab 0x284e509888e94af 0x23a454ccc2911c9) (w 0x2bc650e8db0959b 0x12e4566495792ae 0x19dc3b646258c4a 0x287444e8321159b))) (q (q (w 0x7760ee88ee8643 0x2d066388d2711e9 0x55a5d0c6e9101d 0x206c40a8a331ada) (w 0x2e9614585da9747 0x20625d7c9bb1325 0x1bb44bb89410382 0x2ede247846c9767)) (q (w 0x2ec4db80fd03a5 0x2f1601a8a1e9773 0x2f2e05d8f0f1a45 0x313a0b3c00502cd) (w 0x277c320468f8d1e 0x9146188ae6979b 0x2247168960848b 0x2f4625784f895cf)))))) (q (q (q (q (q (w 0x30d40fb8d8114f5 0x2f660eb80050f3a 0x22423c6c78d1039 0x2264447889f0c6e) (w 0x104c3c34be19136 0x2264505889e97cb 0x2802505ca1d1136 0xe0c6bb4be98aae)) (q (w 0x155e2ab85f497d7 0x16025f6cab11535 0x14342c24bef8a1a 0x2d409981d497eb) (w 0xd62600c18517f7 0x300e097824106da 0x38406f803b0409 0x30360538750840b))) (q (q (w 0x66a158c59b0561 0x25041a44c0f8d6e 0x2cd61d38b349823 0x1f9440281d90f39) (w 0x4bc4a441d98762 0x78609b81e09293 0x36b2609c16b1e69 0x196c00046618cc2)) (q (w 0x25a632f89688003 0x16c2514c00b1451 0x19742b545b18016 0x306e17b88328ad7) (w 0x16f2516ca1d1459 0x2c8458f45bd8b22 0x2b9e0db8ae6963f 0xa420f1c1e310dd)))) (q (q (q (w 0x6043a442918cb2 0x11e1e680468e93 0x28ea079c3c101e5 0x80c4eb486f8302) (w 0x8461e0821093af 0x219a302c6630c09 0xa844c74663841e 0xc9632e832490cf)) (q (w 0x228a32eca1d0771 0x62458a46598cb2 0x197e32f89309147 0x21ba023c4a9008d) (w 0x24e40e144a9815e 0x24c61f683d690df 0x31e211fc0b9047d 0xe845c5412b8256))) (q (q (w 0x116423d4939874a 0x3b2c4654459925a 0x36fa4acc95908da 0x263e298852b029a) (w 0xbbc3d38adb0f1d 0x1e9a3c7c05f0eda 0x28544b34a3b85de 0x289a4b3c8f111ee)) (q (w 0x2c561f38a5d0c4a 0x1aa25c5cf3f10f5 0x274c41f4c1f9506 0x274e60f8bce907f) (w 0x113c30b8ebf0c21 0x113e58e8c2b0bda 0x17b63e083651111 0x70a5aec16316b9))))) (q (q (q (q (w 0x2fa393c7271dea 0x228205fc0070016 0x26ec0e14c1f8cea 0x23e432f891e9377) (w 0x36cc4074c239192 0x23243508f30984b 0x1a8646088c50f8e 0x2312613c365196d)) (q (w 0x16f2614c8190132 0xd1c53345bd908e 0x211e18289a8868f 0x1e924d4c3df09f1) (w 0x7fc3a64a6785de 0x14fc60e85409857 0x11f42028832983b 0x17ac1318b7d05aa))) (q (q (w 0x225c54589ab19fe 0x176415885de9067 0x1de436788288563 0x20a25bec4611a1a) (w 0x20a2618c18302fe 0x1d12095c12b177a 0x1d1605d847b1a5e 0x1dfc2998bb10411)) (q (w 0x328c53889d501b2 0x1d1450886d50066 0x14ce05d8c151052 0x61429c8e0714e1) (w 0x2ec60a88290a66 0x36435b82088a67 0x26dc0958d2f1946 0x1bea36ac0bb1422)))) (q (q (q (w 0x1204449877f98ce 0x2874538803508fa 0x1b540eb81850176 0x10c44968a689763) (w 0x2ec605d88971762 0xc40198a7f14e1 0x6145d88a7b177b 0x286a36ac0bb0daa)) (q (w 0x1f0c44788930a1e 0x26dc095811703ae 0x287436a8c311422 0x29fc29946d58176) (w 0x20a4508812b0066 0x4ae36a80bb182a 0x2e5a256ca010959 0x29c406c84ad0c1e))) (q (q (w 0x24b423f803505c2 0x1b5429c85350e8a 0x2ec0c28c310306 0x12b46a1812a895b) (w 0x2ef2095c0bb112e 0x74c0c28c310306 0x4ae05d812b03a2 0x2df20fbc1f70df5)) (q (w 0x1f9461a81d717b2 0x7c6449879d03e2 0x2a942ee82b70629 0x340c1ac44ad8176) (w 0xb4c18a822704be 0x284406c84ad0506 0x13f2141c0bb03a6 0x7bc3d344ad998e))))))) (q (q (q (q (q (q (w 0xcbe19787ed1126 0x14ce44e848b1119 0x14d63dc83651039 0x315a152c3f90549) (w 0x194229cc2ff0606 0xec06d460f857a 0x16bc38346d5814a 0x1d160458e828e0f)) (q (w 0x227444c85791141 0x25542f74579943a 0x195c385846e92ab 0x2df620d846a9403) (w 0x2e5e1ef858715c5 0x8a411682f70629 0x5546ce87e29763 0x22325decd8910f2))) (q (q (w 0x2aaa5ecc7e7072e 0x9cc3df4c158a2a 0x22440f287a49863 0x203456a881a988f) (w 0x1ec40f2898295ab 0x240c4588a1d1a5a 0x2462627c89d1092 0x26464c888d51616)) (q (w 0x206440e8d790b45 0x20640ed87f68b47 0x2c1e2478b069617 0x239c48b86371221) (w 0x182a629c8d7123a 0x2e5c4714c6185e2 0x31c647588e51196 0xad615a80dd0621)))) (q (q (q (w 0x1ee640e85150f71 0x395263ccf150b49 0x25362c1894d0a16 0x320647c81fb0f69) (w 0x72e0eb81cb0152 0x1bec67d854908ad 0x7fc3da44578d5e 0x11242e74c838ff6)) (q (w 0x9242d34c85887e 0x7cc3e14c8784aa 0x1fb2649c7b70f9a 0x161c4404c9d83d6) (w 0x143437d4cab9106 0x29e265ac81d195f 0x100c1eb4a798aae 0x49c3594403971e))) (q (q (w 0x2b046f18dbd1896 0x16fe3a785be8d67 0xc323a7c70d08dd 0x28025c7ccff04c6) (w 0x226c20d8a1d18da 0x2cc458e4a019122 0x5ac4144b1d8bd6 0x1a544494b31839e)) (q (w 0x32e620986bc98db 0x2e3a661ca891125 0x177a665c5eb1aa2 0x206236bc5d90dae) (w 0x333644e87b103ca 0xb82668ccf71121 0x12340fb4ce39a16 0x5c46d5876683ef))))) (q (q (q (q (w 0x1f0c19a8ada8ecf 0x224c0db8a1d025e 0x28740f08ada99cb 0x169c300857883c3) (w 0xdc2c382330b9e 0x7843e1803b1132 0x195c3b089650eca 0x224c2098a1d1b96)) (q (w 0x786053889d19ca 0x80c7378d5b0715 0x150c34a824110e2 0xdc0a6816314b6) (w 0x1ca401d85310a56 0x12e40f18db10f86 0x78444d84311122 0x224c2098897143a))) (q (q (w 0x1294053889f19ca 0x29c23f847d0902 0x1b942e741e19052 0x195c4b287650b4a) (w 0x10222bcca1d0b0e 0x5543e187e50226 0x14042988503023a 0x36c4390872910c6)) (q (w 0xf5c204c8910972 0x15e444d842b198a 0x28742528add0826 0x226444f888f112e) (w 0x104c2044579814e 0x29c50e8add198a 0x373c6374409913e 0x176427285f3028e)))) (q (q (q (w 0x225c1eb840314d2 0x319c5e688628be7 0x267c3e185f31122 0x102424084711126) (w 0x225c50e842b07ae 0x29c36d889f111e 0xf641f680290066 0x259457188a08813)) (q (w 0x102444d85870cae 0xcc44c8579113a 0x7841ec83ed0052 0x227c4478829143a) (w 0x9cc5f28adc83c3 0x3ba437d889b0902 0x4ac0c2834910e2 0x2862204c89f143a))) (q (q (w 0x1b6c20488910d2a 0x53444f83d91132 0x223c62c87c30a1e 0x10ae24086fa8813) (w 0x224c287840908fa 0x31641a081d70f86 0x20140998eb91856 0x20a40538a1d03c2)) (q (w 0x3ae419a41e1911e 0x58c298440983ae 0x7c43bf45798972 0x2b742408a1d1126) (w 0x1b9606183488be7 0x9cc10c8a21113d 0x226c2098a1d10e2 0x1b9641485f30dca)))))) (q (q (q (q (q (w 0x20143bfc1330681 0x3b824cfc14d02c6 0x3ae450881930342 0x90c6e885d70266) (w 0x3af2510c8290862 0x4bc601835906d6 0x77c1be87c3062e 0x9ac44b89770cf6)) (q (w 0x2b6e4028a5b9c36 0x10c4448899f1442 0xb84438879d143a 0x20a41218dd10172) (w 0x287452d4a218dca 0x2e417088710f3a 0x296e41482431ba2 0x143c6da8a19113d))) (q (q (w 0xc143e188931d7a 0xf640c9828303fa 0x3ae44ea87531422 0xb846e888970266) (w 0x224441480b90486 0xa0c52d88048507 0x2b6a141ca210dca 0x1e7450e82830256)) (q (w 0x90c1708dd110e2 0x3342141c8290172 0xa0c44b814d133e 0x1b9443888290172) (w 0x286636d8ee88507 0x1ca429884130be5 0x21c44cf8a1d1b62 0x2864448889f0972)))) (q (q (q (w 0xa0e41486e50506 0x22822f9caf90c19 0x1d843ce889d1986 0x1b9650e88991b96) (w 0x1612419c4811065 0x20cc44981f118ce 0x1b6c6e587350dca 0x1b960f08a1d0692)) (q (w 0x1b94419c0b913f9 0x223c0f082831052 0x76456388048dcb 0x1e740a6817b030a) (w 0x13c42c08892933f 0x28746e587350d56 0x22440281f10a86 0x12bc29e877f100a))) (q (q (w 0x267c42783170c4e 0x297457886790f3a 0x22642c38a1d1c32 0xa0c1a4889f1052) (w 0x1b9444d888f03c2 0x5bc636868483e3 0x2014278c77f029a 0x223c4488a1d0112)) (q (w 0x2874278499f913e 0x71a278c89f1122 0x38245d580f1023e 0xcc44cf84f1100a) (w 0x2f8444884b90e02 0x297444c858703e2 0x2bc470c86790e52 0x222c50e8349113e))))) (q (q (q (q (w 0x1e744148013104e 0x223c0f0828306de 0x1a120f8c6e51136 0x174407885e115da) (w 0x195c21087651756 0x227c30e88990f0e 0x223c413888b143a 0x224444d836f0026)) (q (w 0x374413583310c52 0x2b945f044f18486 0x2262278ca1d09e2 0x226c50e889f05f2) (w 0x224444f84b909e2 0xdac07b42f9911e 0xcc0ef83590f86 0x307423f814d070a))) (q (q (w 0x1e1c6d884130cf2 0x4ac402889f1132 0x90c6e8826b05f2 0x1b9444d81f10172) (w 0x20a40f0879d0506 0x77e50e8897111e 0x294c0bd83b1196d 0xb9450e835b01ee)) (q (w 0xd9428e40f785c2 0x1f4448a88f103c3 0x1f4c0f088f283e3 0x33240f887871236) (w 0x11fc24084131336 0xd6409780331a5e 0x37441358a1d0646 0x20cc05c82e105ca)))) (q (q (q (w 0xcc1ac41e18486 0x2e460e847f070a 0x31720f8c2431ba2 0xbe61ac828386fe) (w 0x24543e88dbb184d 0x12043068d390f0e 0x1d8417c812f1a5e 0x3418280151b96)) (q (w 0x9fc1358a1d03c2 0x2e417082e51ba2 0x31720f0c2431066 0x4bc1ac8323108e) (w 0x1db41b283910fae 0x7844d18921196e 0x287407b81f10826 0x90c17082e51802))) (q (q (w 0x7c207bc8330172 0x7862098cb706b6 0x2404409878703ca 0x28743d5890911fa) (w 0xb946e8826b1802 0x20cc05c824305c2 0x23640f0878683e3 0x3dc46988d51642)) (q (w 0x20cc13582e503e2 0x2e41218dd105c2 0x2f9c21140f7943a 0x7862c984430552) (w 0x161c4be839b0fe5 0x9240f085d10b1e 0xb343c58055041a 0x195c3b28e1b0d8a))))))))) (q (q (q (q (q (q (q (q (w 0x111406741f18666 0x94c5b284230f5a 0x19c41368705190e 0x188c3138595097a) (w 0x173413a8389062e 0x25940f8820f04d6 0xccc70c8a5d0cae 0xefc3b68391196e)) (q (w 0x7c60448982819f 0x2134129c81b0f66 0x386c1df80cf120e 0x22cc12940cf8762) (w 0xe2425e8bac84a7 0x1e1c643826b04da 0x297432b89650b0e 0x7c440a437f9c32))) (q (q (w 0x32dc1998e1b06fe 0x1d94587876d0722 0x2b1c40343bf8cae 0xdfc3d643bf877e) (w 0x386c12983bf0f3e 0xe4465b8333163e 0x195c3b28b0f0eda 0x2c7c1d880cf13b6)) (q (w 0x148c0a6817b030a 0x94a067c6570eca 0x164c1e1897d06fe 0x174c10c829912c2) (w 0xe341358295059a 0x32dc3b683330722 0x2c3c70d86c50692 0x30d450e86570eca)))) (q (q (q (w 0x33c60e877f0826 0x19e43438013143a 0x77c07b834915e2 0x23c56240cf88c2) (w 0x1e4c4a686e90386 0x1e9c24083b10f22 0x2b740a6817b030a 0x1e7c3d48013183a)) (q (w 0x169a1bfc7a30f2a 0x173c16185e115f6 0x161c1bf84130f0e 0x1afc17787b30f5a) (w 0x26fc33c80cf05ca 0x195c3b2896515e2 0x28740ef80f70692 0x7c617781f0819f))) (q (q (w 0x7c21dfc1850efd 0x21143d7881703ca 0x386c06788af11fe 0x3dc1a483bf143a) (w 0x2241bf40cf83be 0x2bc433c89bf0386 0xec40a68349143a 0xdfe2188c1d02f6)) (q (w 0x206436b80811a69 0xdfc3c982ef0926 0x1b6c21685d90b36 0x33c2188add0902) (w 0x77c50e80f70692 0x2e6432740cf877e 0x166c22c838313ca 0x307436d85d90bbe))))) (q (q (q (q (w 0x3de05384311a66 0xdfe4f28bed14d1 0x247c47a8f230e71 0x129424f8a9a8787) (w 0x1bec60488f0888b 0x304225ecdcb0eea 0x51c01b835b0486 0x12f4663812f0076)) (q (w 0x13bc65f819b0786 0x11143148ab109d2 0x1bb424080a7077e 0x27944ba8a1d1c36) (w 0x111625180f7094a 0x3dc222847106fd 0xdfe24f84a3094a 0x7a4384854313b9))) (q (q (w 0x28741bf881311de 0x50a1bfc481077e 0x389c52b444589be 0x11c4565887288e3) (w 0x3174030449f8692 0x17f424f838118b6 0xd8c1af826c893f 0x245c48f8b750f0e)) (q (w 0x247440c891111ae 0x18225ec8b11206 0x18617b8c1b1c82 0x1c84160849f0979) (w 0xa0c17042f79b62 0x18417b83491ba2 0xc8c2a9832b03ae 0xd4014803306b2)))) (q (q (q (w 0x4c50e83d907da 0x2b7421480f7077e 0x29c0ef837f06b6 0x1860028007019e) (w 0x11f2141c9dd107d 0xdfc56e841300c2 0x1c06780a703be 0xe6456b4061800a)) (q (w 0x235c3fb811f0386 0x22c448188491032 0xd240a689411766 0x1fc1578dd1071a) (w 0x38741728391040a 0x29c1df819b196e 0x140ef837f00c2 0x1bb46d8867917d2))) (q (q (w 0xbde0038a1d1c36 0xbdc5d485fb0d4d 0xbde5f4800701ee 0xaf40cd8dc70409) (w 0xbdc6068c1b0aa6 0x18405383bf143a 0x1c00281df06fe 0x37c619860e840b)) (q (w 0xeec1db82e50722 0x386c19586ed03ae 0x9c3b484711752 0xdfc5f482050486) (w 0x287405380f700c2 0xefc002800703be 0x9e0038005019e 0x1860eb8eb91869)))))) (q (q (q (q (q (w 0xbb400485d70679 0x12845f1843d187a 0x171c00283cb07da 0x171413285990db6) (w 0x2062067c02704ca 0x176c2f08609189e 0x1b143b082cd04d6 0x386c6e58081016e)) (q (w 0xd2433b847d1446 0x8fc1e583ed0816 0x28742e285c31602 0x7c207bc5ad0db6) (w 0x1eb4456884111f6 0x241c6ac88ce840b 0x8fe2ca858f11be 0x13f419880ed1755))) (q (q (w 0x14342c38e090c42 0x1e9c3d784b90c6e 0x1e8c3d987a50f6a 0x814494892b03e2) (w 0x712076c23f143a 0x18dc3158cb10d8e 0x2b545248cb51042 0x203c40e8cd9101a)) (q (w 0x206c40b88151466 0x3b43c988071016 0x36c439487211336 0x195c4b28e1b0dda) (w 0x287470c8a5d047e 0x244c513862681db 0x143443141c58b4a 0x13e2102c8e3122a)))) (q (q (q (w 0x161c30d891b0a1a 0x81650a82050c4a 0x23dc3fc854917dd 0x71410288e91242) (w 0x23645c988d4838b 0xf6418b81c511a6 0xdc1ac81d702de 0x3b40998eb90efe)) (q (w 0x1c844df896514ba 0xd246d886571c32 0x171c12e826719b6 0xdbc0098a1d19ba) (w 0x1400381df0b5a 0xd220e2c027019e 0x71405b80b901da 0x77c2d6836f0026))) (q (q (w 0x3b60138005000e 0x20c440582ef1379 0x7163d188cf114a 0xe4457f8c030f1d) (w 0x1d44240895d0b8e 0x28745458ccb171e 0x30f41a48599000a 0x20cc36d802701ee)) (q (w 0x1400381df01da 0x8144b081c4840b 0x1c0ef8a1d1336 0x3b44198349000a) (w 0x9741338036838b 0x2dc0998d1f0b8e 0x1c0ef80f7038a 0x2a2a0e2c027000a))))) (q (q (q (q (w 0x81636d877f070a 0x145458aff0d39 0xfb401a803306b2 0x3dc0768833038a) (w 0x9c002800703be 0x2032067c0cf0db6 0x18465b40ed988e 0x1c0ef8a1d1a5a)) (q (w 0x21a07bc35b000a 0x90c6e882e104fe 0x21e07b83490172 0xbe207bcb151c31) (w 0x287c18a8033044e 0x374441982e104fe 0x9c00280b90486 0x9b45c241c5810e))) (q (q (w 0x188c3138629097e 0x161c64383910666 0x232c46a809b10e6 0x1e8c4698b21114a) (w 0x1400381df0026 0x195c3b289650692 0x386452e8c53047e 0x9760138a1d038a)) (q (w 0x193c6778b7915b9 0x5bc0eb88730722 0x2b72133ceb90efe 0x178421e8c610902) (w 0x2874327864d08b6 0xec433042bd800a 0x99c15e8391074e 0x372c3b08e1b0dda)))) (q (q (q (w 0x97407b8629143a 0x1400381df0692 0x71470c8a5d18a6 0x1ffa12ec027143a) (w 0xffc38a8b9b0bc6 0x1fe413386291242 0x2464129877f02de 0x22cc48989a311b2)) (q (w 0xd24629825d109a 0x1400381df0cee 0x372c3b08e1b0dda 0x71470c8a5d047e) (w 0x1e2a12ec027143a 0xd64119838904d6 0xcc50f4267943a 0x2f1215ec0050056))) (q (q (w 0xc5c15e8359005a 0x21c013800504ba 0x17846308ccc84bb 0x9ac0eb85db1d72) (w 0xe443c584810eda 0x99c1198241048a 0x19dc1a486db06b2 0x91650e8dcb0ec2)) (q (w 0x28741c880610ed9 0x53452f42bd8cee 0xbb62ef838d0826 0xbde209886b131d) (w 0xac423f802904d1 0xb3404082f70053 0x12e4176826b050e 0x2c844d181d901da))))))) (q (q (q (q (q (q (w 0xd2404380cf03ae 0x36c439483110cee 0xc8c50e8e1b0d8a 0x71412e82bd06a6) (w 0x1c0ef80270db6 0x35c401440ed800a 0x1b1413582cd0102 0x213412940299c36)) (q (w 0x53458f8d7d05da 0xa42ed838d0bc2 0xd2404380cf01da 0x19e470d83110cee) (w 0x372c3b08db10e52 0x287470c8a5d047e 0x97415e83530646 0x77c01386db038a))) (q (q (w 0x2482014c005000e 0x3b6489891d07fe 0x234c46b83ff11b5 0x17846be80ed05da) (w 0xa43bf83850bb6 0x19dc1a486db057a 0x1ca4002800703be 0x7146e587611b62)) (q (w 0xa612e8027143a 0x182c1c483910641 0x3b650e85e10bae 0x2263d880891031) (w 0x1e920ecc78d1029 0x7644308ae71a6e 0xb344b080890be6 0x120407685db04d6)))) (q (q (q (w 0x4bc019847d08fe 0x91408b802b0266 0x1b143b0825d0052 0x386c6e586790e42) (w 0x7141a486771b62 0x1c0ef8a1d010e 0xa636d8027000a 0x21e6d886fb1a91)) (q (w 0x11f42408061198e 0x45c015812f0066 0x23c2044c027143a 0x3b6469891517ea) (w 0x11fc13382050879 0xd6c1ec8391016e 0x26c431876d101e 0x20e447b8bfd03e2))) (q (q (w 0x1bec3d388dd1152 0x224002800703be 0x1c8470d849d0902 0x386452e823f1b62) (w 0x9c50e802900c2 0xe4418b8266838b 0x18f43b6835b07ce 0x23e45fe809b0972)) (q (w 0x28743d388dd11ee 0x1fec0b7877e83b3 0x21440f88549103a 0x143445a87b511d6) (w 0x77c0e281d90e12 0x12040448005000e 0x386452e823f1c36 0x2260138a1d00c2))))) (q (q (q (q (w 0x7c440587891d71 0x229441888db119a 0x297411f80890f46 0x36c470d8e19137e) (w 0x1400381df143a 0x2260308481004e 0x114c18682630879 0x2b7430c8611056e)) (q (w 0x9c00283490112 0x365a044c029019e 0xc8c69f89ed0e72 0x287465b835b06b2) (w 0x1c0ef8481019f 0xaaa0e2c2e5000a 0x1d440e28bb10af6 0xb841828dd104fe))) (q (q (w 0x1450f80330486 0x20cc03080b9004e 0x32da014c0290112 0x251447a40898cee) (w 0x3cc43e641c591f2 0x1bec1e188f111f2 0x12042528409198e 0x1400381df143a)) (q (w 0x7120ecc3490052 0x71647c87cd06ca 0x212415184dd1e4d 0x32dc322891d1162) (w 0xd943238f311b8a 0x372c3ba8e1b0dda 0x81637d86af088e 0x152440e8c2b0ff5)))) (q (q (q (w 0x236c47581e383c6 0x1400381df040a 0x9c50e86af0052 0x125437a844a840b) (w 0x151443983ff0c0a 0x1f643dd87c50faa 0x1abc22382050f96 0x1c0ef81c50df6)) (q (w 0x8fc6e58761000a 0x9c50e8e1914ba 0x18120e2ccc70812 0x244447887d106ca) (w 0x102466381c5122a 0xd24002800703be 0x111c2a28710838b 0x218c37d86af07ba))) (q (q (w 0x1c842048cc70f9a 0x1f443e287d715e2 0x11843e587c90f9e 0x9c01480c5143a) (w 0x372c55542058bfa 0x81450e8409198e 0x916002800703be 0x23ac47c81e30d5d)) (q (w 0x1024663824511b6 0x28740ec81c5040a 0x10f20e2c0270052 0x2b7460d84530bd6) (w 0x29c01380050ea2 0x24c20ecc029094a 0x2dec01b8b3709d6 0xc3c1148257007e)))))) (q (q (q (q (q (w 0xec09780e3056a 0x35c423841e3814e 0x2cec1018c591aba 0xb9456e876d0722) (w 0x9c002800703be 0x7640f181d7143a 0x71401480a70076 0x91622a8adc840b)) (q (w 0x91415c82af0719 0x80c0c6820501be 0x76462c802703c6 0x71401480a70076) (w 0x17cc1998246831b 0xbc443989410522 0x2bc44df80ed0786 0x78e50e8e1b0dda))) (q (q (w 0x17cc14884d51265 0x81633a8a1d05e2 0x7b610281ed1031 0x78c43982a918c1) (w 0x63424081ed0786 0x7646e5876118b2 0x77c50e81c5026e 0xd240148005000e)) (q (w 0xd641e98d5a831b 0x32dc240835b0556 0x77c50e8409019e 0xb947128dd1000e) (w 0x287c0198e3505c2 0x90c6b18027000a 0x33e01480a7031a 0x3af46ad836b06b1)))) (q (q (q (w 0x23844f68862838b 0x71411788d11212 0x4bc01d803707b2 0x38946d88721019e) (w 0x90c6e88e3505c2 0x29c0138a1d031a 0x7c470d40298052 0x6360158a6c819f)) (q (w 0x39e20ecc09b0f4d 0x139c06b41e386d6 0x3744ba81130286 0x36e06d80770566) (w 0x44c06ec3ed0a41 0x90401f8b7b006e 0x7740f180db0012 0x29c01d8eb90336))) (q (q (w 0x18609781d700c2 0x1ec15f845b0361 0x36e272844480f7 0x1042061c0050185) (w 0x1022020c3ed0082 0x89c08a406180c2 0x10d45224115828e 0x9fc18082dc828f)) (q (w 0x118c2e941b18486 0xbc44d0873883e3 0x4c4099875e840b 0x5b404e81cc848b) (w 0x5b40b58772839b 0x12a41448b54848f 0x204547425399c2 0x84c6a5884484af))))) (q (q (q (q (w 0x255445d425d841e 0x123447c426791e6 0xaae0c08732850f 0xabe6c88b630599) (w 0x74215ac3d90afd 0x27e44d28c590556 0xade28689208557 0x3ba215ccc4d0e65)) (q (w 0x60c4f4406980d2 0xaf632a8c4d0e66 0x7e450e8b0910d9 0x1a0a15fc89f06ca) (w 0xfec2de42ed943a 0x249c19d82a309ba 0x111c70e8cb70d9a 0x213417685810b0a))) (q (q (w 0xd940fc8a1d1166 0x1f5c15f851f113e 0x121c37c42a39242 0x146435786fb0a8a) (w 0xafe6d889bf12d6 0xbb61758361196d 0x172151c2a311ed 0x9e47b8a1d004e)) (q (w 0xbde24082051241 0x26446385fd004d 0xbc44598e1b1306 0x2874483884d1346) (w 0xbda013c86d113e 0x21b44d188f7143a 0x1a5c4f342f7913e 0x9243368dff0dd2)))) (q (q (q (w 0xbdc6628919068a 0xccc0138887072a 0x23c0408b0910e6 0x260c04c88c7012a) (w 0x268c17888b31c36 0x227c50e8907109a 0x92422e402790da 0x241c48c834515d2)) (q (w 0x268c443893510da 0x125463042f7943a 0x19943ad89ef1246 0x14c42a280ef1c56) (w 0x172423d841315d6 0xe5449a816305ee 0x1d8c6d88729110e 0x25a470c89c50cae))) (q (q (w 0x21cc19988f71b96 0x25404780811612 0x386c4c18099118e 0x21344d182f11166) (w 0x21b444f8a1d120e 0x874124827c85ef 0x3bc298427d8d72 0x2cbc33782f98dd2)) (q (w 0x172423d841304fa 0x195c3608db10e52 0x1ba408f88d884fb 0x23a44d18a1d02ba) (w 0x18242e5852e861b 0x9542a481550596 0x246410e839d0492 0x36c439488f704fa)))))))) (q (q (q (q (q (q (w 0xccc32b86c10ec6 0x23c0408b0910e6 0x260c04c88c7012a 0x268c17888b31c36) (w 0x227c50e8907109a 0xbdc1b786df10da 0x104086825884fb 0x114281814b01c6)) (q (w 0x133c2a283d70d5e 0x98437c807900e6 0x182410184950b5a 0xe6c15487f918c2) (w 0x242448388b30532 0x1d8c43985fd0546 0xbc46e589690cae 0x21b4584835b11ee))) (q (q (w 0x9f450e889f1346 0x254047867111d2 0x231c013830d1c56 0x386c4c180810132) (w 0x241c4d182f11166 0x2134436889f143a 0x133c1fe89ee80f3 0x12044ba85f30df6)) (q (w 0x9c186866500f2 0x2640478095118e 0x372c70d89691306 0x241c459884d05e2) (w 0x23dc50e886d1212 0xbe2013c89f1346 0x1e66d8872902ba 0x23dc0a5c2b711b1)))) (q (q (q (w 0x23dc15bc6fb04fb 0x2482165ca1d1346 0x23dc2bb88d917de 0x28746d889bf1346) (w 0x1ddc5a5892085ef 0xf1c1fd8a1d0c82 0xbdc2c084470936 0x38ac332876f0e1e)) (q (w 0x36c44df80c511ee 0x254047802708c2 0x268c70d88b31306 0x227c50e8907109a) (w 0x13fa17bc2cb10da 0xbdc13e88d9023e 0xf6450e8db10e42 0x9c48e84a508fa))) (q (q (w 0x1fe465f888685ef 0xc047857306aa 0x331438b87191232 0x22cc42688e90986) (w 0x227c4d1886d120e 0x159448c42f9895e 0x70c67f8617058a 0x48426982f90a4e)) (q (w 0x21b427f84f9023e 0x195c3b287210cf2 0x11f41ec847b0826 0x23dc2c0854305ca) (w 0x268c50e8db1137e 0x9c48e84a511b2 0x6aa13ec27d05ee 0x34c068835b168a))))) (q (q (q (q (w 0x1fe4101810d0286 0xa8c4ca8bdb110e 0x1ccc6d8867911ee 0x1aac08b80a1014e) (w 0x227c4d1827d0102 0x15640d641ab943a 0x4340a1869101a2 0x163442742f78406)) (q (w 0xd6c06980f901f6 0x25bc44380c91b6e 0x6ac47482f70ff2 0x1ccc15188f71212) (w 0x1aac08b80a1014e 0x9f404081c3029a 0x36c433c889f1346 0x27c452140c9943a))) (q (q (w 0x24242a488e9139a 0x23dc281858110da 0x34e44f89a3143a 0x3446db835b12e5) (w 0x4340d781ad0722 0x150c06987f90406 0x53406485030b02 0x70c39982e5022e)) (q (w 0x29c05089830d56 0x22cc426827d0102 0x23dc151886d120e 0x9c48e889f1346) (w 0x36c44df86791c36 0x44c20640c9943a 0x311401f836d04d2 0xb407281e300ee)))) (q (q (q (w 0x34615182030076 0x38a069c203139d 0x43409f873301a2 0xf5a068c2a30406) (w 0x2d0c02286f5099e 0x36dc1ad835f0282 0x1cc06881af0722 0x24244eb892101a6)) (q (w 0x260c1728575022e 0x241c4268e1b1166 0x21b404c81c3029a 0x120415182030cf2) (w 0x231c37d84870906 0x23dc2c085430192 0x268c50e8db1137e 0xd6c5a240d1913e))) (q (q (w 0x3112069c145035e 0xf5c0178077008e 0xec25380e301ca 0x117a017c2031212) (w 0x10c1eb8c450bf2 0x3840728067008a 0x444017873300e6 0x344069810d0226)) (q (w 0x1bec2c084810a86 0x9c48e88f71212 0xb942ba8117137e 0x213470d88b31306) (w 0x2640e1814d120e 0x268c43680c9118e 0x28746d88679113e 0x1d2023c2a30406)))))) (q (q (q (q (w 0xf5c622807b0352 0x19403380450086 0x1ccc03980e101ca 0x44c0888401005e) (w 0xbe1018909021a 0xbc3488b3901a5 0x242410180470a06 0x45c013891d0546)) (q (w 0x22cc4c182e50aea 0x534483884d1c36 0x32446380990386 0x19e444f89a310da) (w 0x1c2017ca1d1b62 0x2d0c340810b0732 0x19bc33286f91caa 0xfcc0108483029e))) (q (q (w 0xb9c04c885308d6 0x2d9a022c15101d6 0x150427089e50aaa 0x221c02284130a7e) (w 0x1fe40aa896f11d2 0x70c172814d005e 0x231c04c85751306 0x1a6c33c870d0192)) (q (w 0x22cc4268db11c36 0x28744368909120e 0x31444f89a311ee 0x11aa013c027123a) (w 0x14f420985431316 0x2134067402f8a82 0x268c50e89071166 0x21b401387b3113e)))) (q (q (w 0x2e3c4c48754804f 0x227c4d18b16808b 0x17ac5a78650808f 0x12044d188f7143a) (w 0x150c5568c6080e3 0x247432b87090ec6 0x23dc50e886d00e2 0x1c6240889f1346)) (w 0x28741248f490689 0x9c40d81fd10da 0x758546 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8993579105),(1,14794586003383372562438),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,657604719695413264),(10,131953946124400),(11,24846642993039092099235815724867576661325478240270),(19,11677876255),(20,13893066887),(23,4442367684564582541099148157124622),(28,117112015798416),(31,761196308224704647),(32,70125667467950870095929479),(34,1085496716772622480),(35,7650902064),(36,455612715245090992391564951686),(37,109412682498185),(38,981869390155743329),(41,11693206324639258850398830625206598190873434079250),(46,131950388969569),(47,83572547919905),(48,13892640801),(52,71032804635591001771557038),(56,1058460824015061106),(58,70728580621521275129823273),(60,4722776351119813894163),(66,1523798),(67,8043356925273548521494),(68,72541969292404120854396960),(77,4722659247634904252433),(95,927828394523099279),(97,1053956124741853319),(101,12987016787981905813536),(102,13577348635934797389872),(103,2596396037224945202379067945639953),(107,66498631664601462463430801),(109,7859263322892843270280),(110,977397681265107079),(116,1085496716370075823),(118,1585337444424351776),(121,2028471242300489109506482273075206),(122,13825007680),(123,70730203804396475780882482),(127,103366643605651),(130,129207985717422),(138,4381525416582241217224683948228744),(140,48362899556348220757033074),(141,842260551895662712),(146,97867676172345),(149,986402129592967232),(158,64474048483590812123112580156039102481),(163,1062978718568669323),(165,7651205209),(171,416),(179,13892804747),(180,97866601668647),(197,837756402579759239),(198,114363102060679),(199,981886983952629915),(200,2292159902540304564310505339240477),(202,109412029908202684592807978),(205,10604478497),(207,121510732693532),(216,1085470326278955143),(217,8117553784115227156620),(221,7637740263871517638790),(224,1288047087694594070),(225,1288047087694594062),(226,4624852432708587556999389030588566),(227,1288046537603203086),(228,5866762749257175728218),(229,52896371366392280071544865),(230,5903674262249538723979),(236,43526052304990822048587808),(238,15369224225),(239,113809252499520),(240,2211005499581924213504224828604426),(241,6678442016945168629896),(246,8855148768106536886305),(248,109411771653773557225807914),(250,4722659247634904195089),(251,4722803380417313579025),(258,316949224232501746713751838752),(261,120410416308363),(264,2332724718724998253256490438705158),(266,91819019944070),(267,94018043199622),(268,576519582752784426),(269,124804368777350),(270,14905419600110310195234),(271,92918531571846),(272,95117554827398),(273,99515601338502),(280,194621209362531),(284,1324083581899038726),(285,4036587345214876296287292840751223722029154338),(287,24832065637),(290,716158112793444380),(291,716158662817661048),(293,7302553858654636807934968194465862),(294,94904624852840719457837085),(295,66499000698567076326113426),(297,564557181653276972079543050374),(299,1058448728581857295),(300,8855234388181939994758),(301,1058470171944280203),(302,1630431714076123171),(304,594274089419844137426158207116),(305,132506923434153),(307,70729761082527710091894810),(310,2170465435547780508135207559380998),(316,163425616307353245215308726278),(317,262466865186225998015146319882),(321,120958292951208),(322,990912328437588107),(323,65976134131729),(327,1058449279075737739),(328,544997684231667760),(329,1053956124741828779),(330,1053937981860438154),(331,1053944578930204810),(337,11678187634),(338,25942769225122153660669548427196984680334556897306),(341,6899802946929194836082),(343,62264992948970058536050730),(344,1058470170803470504),(346,5534662808035803062311),(347,576523430976421920),(348,66194592298160997025235058),(349,15704891488),(350,8080606237379251085426),(351,8275540061166663158907882950623257),(357,933968),(372,114363102224523),(374,4722659242686699274265),(377,747788327911460538984306098190),(378,85769960300575),(381,11142342363015744405542),(393,128650578780224),(399,102815746965655),(402,8117112376369988698144),(404,102266662445202),(406,87421711761561),(407,10470162465),(410,10604445729),(411,8670987616130876784779),(412,102815747072154),(415,132506923581613),(416,932332544376094855),(417,6862891440529069260833),(419,14765465781),(420,1425454),(421,72846414644858892733243558),(422,129754989961387),(430,96718788228419618550841369),(435,247607352773352924822072737816),(442,7505387856700126030729720984199195),(465,8892389092256384262289),(484,10201727009),(487,130872714015405558066536474),(490,12765561280206010277919),(496,16617195862012337906097615703833329682),(498,1058470171138973835),(499,576524531696025650),(500,12027736546106405347334),(501,827042477460455760500823244872),(504,113260301500449),(511,111225640025577860217970735),(512,1085492868750647441),(513,8670996655769617293516),(515,128649974259743),(518,15638143188),(519,5829828728713110102049),(522,119857371365409),(526,2028466290842674116885172300431366),(529,12175256455500821782538),(530,1058442131310518414),(531,8892357585753777610928),(533,941322697374892064),(534,129207784661197),(535,203417369329699),(540,113259361976353),(551,72846451628441025751138484),(552,1053921484755968033),(554,111611974221965),(555,539804122564168692977491443744),(556,8744783628215493673102),(564,128653464518689),(565,1504246261309063182),(566,1504246261309030414),(567,1504245711217672206),(585,8892389114799460065487),(587,1080992566047350956),(598,1540314641283563542),(600,981868288160776225),(608,31243321878943707634555287773012210295862385197087),(618,86868264493089),(620,931043344366741608341088698420),(621,1058448728716075162),(630,128653061865505),(634,87971601793171),(635,5387070839943407607833),(636,1540279456911474758),(637,12617969311018801217558),(638,1540279456911474710),(639,1540279456911376406),(640,1540278906820018198),(658,70728027219216661935603818),(661,1558296054712647754),(662,1558296054712647706),(663,1558296054712582170),(664,1558295504352788506),(665,1080977166776803392),(666,711652308370792478),(668,6641625099887354978334),(678,8855419053355559501905),(681,14698373277),(682,132506923376816),(683,16175030477),(684,1026942225773822109),(688,8892357585202746720437),(689,1085492868750639304),(691,8855364983771751915550),(692,57128644874321996278841478),(693,11806461178465904492561),(694,57491443542417847953778846112267059206),(695,8634062628076712738963),(696,100949106358957323512569887),(698,4722722293080878473238),(700,104576326557677776622018591),(701,1085492868415070408),(702,102815746965651),(704,12987084341976316444704),(705,12987084341976316379168),(706,12987084341976047943712),(708,194620672491619),(709,15637995687),(710,1058466323049865370),(721,108207716220493082955276318),(728,1053945128820097171),(729,8670811983991410868358),(733,113260167282721),(735,15053083657681976754216),(736,1080949679992578107),(755,32947139713123221101887532),(756,1639371844329504812),(758,837753097937174585),(759,12765628834750780792858),(760,15772115117),(761,576522881690370096),(762,16175038669),(767,48060594291948071934803992),(770,36574175444400737622622240),(777,1639371844329496620),(778,842269349062525062),(783,104576326593708772664172570),(792,33853944681719847509622818),(793,112443752355270242096021554),(794,1085487920142844085),(795,111829881547431942942285874),(800,3440768),(804,1085489020929548464),(805,1020099166546597742856454406176),(809,120410080764061),(810,932333094467477639),(811,3473536),(812,544997684231733304),(814,1441187618913386528),(815,508960090113040416),(817,2271899778879121177442568313651206),(818,14351864145614343323654),(819,113813010628742),(820,14499438098204019736582),(821,14647012050793696149510),(822,14315123789751604543522),(823,14942159955973048975366),(824,15089733908562725388294),(825,15089887040847405711394),(828,3514655),(829,3547451),(830,986391134678106271),(831,8892141388778314014750),(834,4722884447410435317786),(835,3514641),(836,8634058098081557733406),(837,14462634676551925514246),(839,70730573000521916825854124),(840,65289410557456870878118033),(841,3547417),(842,981870487184056384),(844,3416349),(845,3514653),(846,132506923368636),(847,1292583126337929242),(848,594273484144939775810951569440),(849,61357154665405053803905041),(850,2810177),(852,1058448728514699406),(853,576478346570022926),(854,14794739135668052885538),(855,576514084792107040),(856,3187015),(857,8892118861434395500689),(858,3186983),(859,120410617389210),(861,1932092074401251350),(862,1630433364417462346),(864,3481903),(865,2744623),(866,3547439),(868,29319845722916825407553568),(869,12987016787981636993041),(871,720663362090942603),(873,4722848401019082522671),(874,435807790716356108556700885127),(876,27808651491857247890653210),(877,227),(878,247606446115881701997610811420),(880,8296332496021207130562548075782162),(883,576493191252230170),(884,576478346570055702),(885,1504253408134668358),(886,3547457),(887,14647165200672710262850),(888,2028448957264014187361744988487686),(889,3318109),(890,14942313105852063088706),(891,846849518089030855946956030024),(892,15052993570294320398402),(893,576514084523606048),(894,4722884455657577693222),(896,576524531696156754),(899,2596448044912875701541385454092302),(900,576514084792041504),(901,3481935),(902,3514703),(905,132502896591017),(906,544999334170386520),(909,4427475311459307946008),(910,842259452316958854),(911,1085496717980680366),(912,3514711),(914,24181431311148993462222862),(915,86446239720617418101612558),(916,3514715),(919,247616118703174372530829410332),(920,34155991763778151360233489),(921,80273610948722),(924,544988887132012576),(925,544988887400448032),(926,1080944184179867760),(930,386280816501423103579768741903),(931,3449191),(932,8080520683829737906310),(934,87971601719431),(935,1932087675817869326),(936,1085481323139809415),(937,936862535503962271),(938,16174776493),(946,3481963),(947,986376289995956359),(949,3449203),(950,576496490458251296),(953,80273610948728),(955,3449209),(956,716152614697943104),(957,1053922586415644778),(958,1062970472500002995),(959,113810125045895),(960,508960090381549647),(961,3383631),(962,4722803382066648186909),(963,4722884455657577725994),(965,576487143736950822),(971,936862535369744523),(972,927820695726727249),(988,711652309981650974),(990,316941969902793790093026131999),(991,576493741612023834),(1007,1080966170519486496),(1008,1099010266178748593),(1013,3288653839),(1024,936862535235256395),(1039,84122774093910),(1040,12618090910408166268950),(1042,837749804301860922),(1044,80273610948672),(1045,316940156329556390618482655263),(1047,4722803382066446860314),(1051,981864992377716826),(1053,837728358858350635),(1055,1026941673333424296),(1057,96718788228419618752167965),(1061,8633923006042299809964),(1063,8633918497494601515146),(1065,12322780866295170981919),(1066,87971601784974),(1068,716158662683549838),(1069,846779546028163206),(1070,1072104436920664117441204715567),(1071,4722722284834474082321),(1073,12618090910408166268998),(1074,436884901942657053),(1075,13429720619805338624043),(1076,932333094467453073),(1079,316932297315451567319791386638),(1081,508942496047685664),(1083,102262702284858),(1105,120409073770635),(1107,12322861933837510909966),(1154,86446239720617418101612566),(1169,1639370194860736556),(1170,95667176218673),(1171,576527279736946744),(1173,196819561537571),(1174,113813011112078),(1175,70729060313450381449445510),(1177,7584161888),(1178,4722776342873476685846),(1179,12987016787981636984849),(1180,124807254859944),(1181,131951596798041),(1182,10551947470165694996502),(1183,708167595791306944670606041110),(1185,1085492868750647503),(1187,837722313356206107),(1188,84122774093854),(1189,13577312604388730871887),(1190,4549831159342548215935526802287553986666160157),(1191,13872496542763753201752),(1192,316941969902793790644325793824),(1193,4722776328030002585614),(1195,48384350666774),(1196,12323479003402921959438),(1197,316932297315501115712523730970),(1199,8855148803293056737310),(1201,10551893412126692392977),(1202,3481959),(1203,1053912688528982054),(1204,15200626076826045120544),(1205,106390194929469433955590176),(1206,102262702350425),(1207,10551803340134145040398),(1208,86871620378763),(1210,1026937277300465809),(1211,3547423),(1212,1058448728514674830),(1213,269902968788123804504984715298),(1214,50180425894265383641185104880162127906),(1215,12987052816778052313120),(1216,8855419025868775497821),(1217,589390329183402365469699661432475378507790),(1218,264946673867810079443064709137),(1219,12765583798204147130397),(1222,1058442130840871051),(1224,579394628291916700679833796650),(1225,10551947470165694996494),(1226,86441775180659589822799886),(1227,11142315338119512449038),(1228,747786512751789650465547075598),(1230,120410483581133),(1233,933921),(1235,716156463526002802),(1236,12618036865563303231567),(1237,132506923630800),(1238,7490080713748104462364),(1239,132506923581642),(1240,936859786455957582),(1241,102816283861146),(1242,87971601793177),(1243,932341340871843994),(1244,80273610948694),(1245,576478346570055694),(1247,3514721),(1248,8670951612624504479903),(1249,96768768565387),(1250,3416379),(1251,4722659249833994608657),(1252,80273610948704),(1253,6862904954082770862138),(1256,5866722219609308266574),(1257,71032730812578761746538665),(1258,932356186829086879),(1260,96722773423235416013013024),(1262,1876188),(1263,3449175),(1264,3383639),(1265,797207507151323168),(1266,125359158419656),(1267,4722848400468722704410),(1269,932341891634380959),(1270,98967590600793),(1271,14315123807345938333762),(1273,725166960912777244),(1274,788217906391629963),(1275,720663362091032723),(1277,8657977441),(1279,986391133402873998),(1280,1053962164874248206),(1281,564549020739889268130908872841),(1282,842260551895662682),(1283,72846193189350567685996710),(1284,788217356300238987),(1285,128650645602354),(1286,1058466322915647686),(1287,13651644576718465384498),(1288,932341340804694166),(1289,12618554794363924774934),(1290,128650578780256),(1291,3416411),(1293,542264285573855104046893105174),(1294,129),(1295,8634058125027579117706),(1298,981847947531182163),(1300,8634062628076712550547),(1301,837755300248821821),(1302,8993382464),(1303,13208413754460270542886),(1304,8633787858466026315806),(1306,103367400792108542871592982),(1307,981870487116439579),(1308,842269899086766219),(1309,648571127261962287),(1310,132506990280872),(1311,837756402579324955),(1312,8855378519866314465441),(1315,131955691233424),(1316,96718788228417968880746513),(1317,15827824379233628250182),(1318,8634062630277010899082),(1319,102814673166397),(1320,833263249520951440),(1322,10551929440923711389721),(1324,113643749955256794804297784),(1326,3416435),(1327,12765664862997775466522),(1328,11142315338119445266446),(1329,316932297315451575566866841614),(1330,101166211055667),(1331,8043428983966091583535),(1332,1026941125658230984),(1333,1053908291220725859),(1335,986375739971518560),(1336,8633913992245169733770),(1337,4722848418613416312911),(1338,657603620183785518),(1339,1360182748199043086),(1340,1085496718115168473),(1341,932333094467453063),(1342,129207784136843),(1343,1058466322848465038),(1344,8892393606303452627088),(1345,129207784038539),(1346,702614322790506555),(1347,13651581469692323971154),(1348,111225640025575111036100625),(1349,132506923581610),(1350,990912328639144083),(1352,1053956123936522411),(1353,134156593750236),(1354,8634067138824709456076),(1355,1360181105307025455),(1356,916146359274931756155043266610),(1358,15839494325),(1359,1747458235386396716),(1360,103915594293390),(1361,132502963167313),(1362,96218677321870),(1363,8633913992245169840270),(1364,3416427),(1367,14764843069),(1369,104576031436796394391986205),(1370,12482977850),(1371,114363102093451),(1372,1414190210337841178),(1373,648584321401495599),(1374,27506087995559712257204238),(1375,129207784562893),(1376,788217356233130129),(1377,5866758253904959512715),(1380,12765664863547799822362),(1382,72541969292404120854429728),(1383,12987052816778924777545),(1384,986402681496264843),(1385,698128313134342166),(1388,11806753962473153822752),(1390,114363102478471),(1391,123615100291544634567647238),(1392,114363102478536),(1393,13208413754460270772294),(1396,94904624852840169098043423),(1397,12765561280205473407007),(1399,500915750973232424705161973518060919259202),(1400,428),(1401,1630361895557636173),(1402,8707921672962785788108),(1403,7600743172037384085561),(1406,13208337187768711700553),(1409,10551893412126692425745),(1410,851250702679670816),(1411,111225898279994890541080593),(1413,8855148809891133005857),(1414,981886983818403975),(1415,199018785882147),(1416,10551893420373029634070),(1417,57496048109911269118111202800784588822),(1419,35738154827808),(1420,1558357077675171866),(1421,792729753094414482),(1422,8892389113700082729166),(1424,704545),(1425,117269494144196338226946082),(1426,2068998919981883390543564107759622),(1427,120960977551387),(1428,120960976511003),(1429,132506923532469),(1430,15839494356),(1431,122407096840658888262115334),(1432,48362899556348220757033024),(1433,901329760518984575619112189995),(1434,120409074057373),(1436,125359158263965),(1438,1639371844329545772),(1439,11806353092076122865689),(1440,131955220938833),(1441,122105197422654854925770786),(1443,132506990485703),(1444,508942495779250208),(1446,8892398117600668303566),(1448,2744448),(1449,936862535235395729),(1451,1058449279075721355),(1452,130305953980587),(1453,102816485294234),(1454,104576031409769848825667615),(1455,120960977633482),(1456,104576326629737570555781146),(1460,120960977158219),(1461,8634062628074497917066),(1462,8634067138824843673804),(1463,1085496717443973321),(1464,13208413754459934998592),(1465,13651113095329265180691),(1466,12618090908207934595091),(1467,123314123386405015691821122),(1469,7969754636150751019153),(1470,12322906976431257542670),(1471,1085463728806281351),(1472,8670811985642087702675),(1473,38689869442725882091987023),(1475,292766414593589277),(1476,292766414593564689),(1477,102264782405665),(1478,932332544577454225),(1480,8670987639222433071242),(1482,576509136654090262),(1483,886401642377635721902182555727),(1486,4722830402015615115286),(1487,132506923532500),(1488,5829747640823227564054),(1489,1053929182008328222),(1490,1062978719843836079),(1491,13355924648406880313355),(1492,120409073991837),(1495,4722776342873476685838),(1498,792729753027223687),(1499,12322933991431280402446),(1500,932341340871843987),(1501,1085463729074946190),(1502,8043618172539943247899),(1503,932356186829086859),(1504,262466865186225991416331493382),(1505,120960977551507),(1507,1085463728604979342),(1508,936862535235526815),(1509,1058459723630895255),(1511,71032730812578761746538634),(1512,1540347076943732806),(1513,235301998436383),(1514,932341891634348177),(1515,103366643761299),(1516,927827290380279867),(1518,11806767457876792705056),(1519,1026941125658214554),(1525,8080525187430506422427),(1527,106390195037559124419862560),(1528,98416425255046),(1529,8412701700842472407194),(1531,8633913992243559088263),(1532,788210208669253766),(1533,96217939001479),(1534,7711671320714378879023),(1535,121510732496924),(1536,986391134476689543),(1537,97867877523591),(1538,986376289995858059),(1539,1058470171944542378),(1541,2089335797133173826439968242941962),(1542,1085481323139833991),(1543,986403777719517217),(1545,87421711704209),(1546,1020135437826175645975857856537),(1547,120410080534685),(1548,87421308977238),(1549,132506990543048),(1550,120410080493714),(1551,10604183585),(1552,87421510402063),(1553,1080977168320364576),(1554,927828391099752463),(1556,8855364983772758269967),(1557,87421711687815),(1558,927828394320977935),(1559,12322888959833724805134),(1560,4722848401019082498074),(1562,10604380193),(1563,7600896314770914394139),(1564,8855274911783164182555),(1565,702614322387607579),(1567,12322934001327489499150),(1568,111228775972070390909116463),(1569,927828388952268815),(1572,788217906391597191),(1573,788217906391621767),(1574,986376289995923603),(1576,15839232093),(1578,846779546095444138),(1579,810742502202261534),(1580,87421443252359),(1581,15839232180),(1582,1080992566047310001),(1583,98967590600768),(1584,111225898279994890608189487),(1585,788217355763310656),(1586,842260551761551502),(1587,6510288960),(1588,842260551895662656),(1589,986399381686542483),(1592,108207494913583755475763279),(1593,121510666330258),(1594,16174669997),(1595,129207784300717),(1596,59485062437019639940397353020015870024),(1597,842269349196808334),(1598,96218677100679),(1599,716157561896435770),(1600,79172890796065),(1601,725166959234351120),(1602,1630361895557537869),(1603,1612345298024603689),(1604,7315628093),(1605,1085496718114914480),(1606,12322906976431257542726),(1607,6457076578413041164321),(1608,510083890325488161882828259462),(1609,85772107784216),(1610,102816485359786),(1611,752189109372567687),(1612,1058470170803527855),(1613,8670811983991209574535),(1614,702614322790277145),(1615,6457072074813548388382),(1616,788223404620783751),(1617,96768768532615),(1618,8892141388779454971934),(1619,1085496717980590253),(1620,132506923163821),(1621,1053944575104409658),(1622,1058466873409249419),(1623,4722911471756710117408),(1625,4722848418062922276878),(1627,576496490189815840),(1628,1630433370859987042),(1629,94018915721354),(1630,11585037196439035723823),(1631,990912328639144093),(1632,13355929156955920621615),(1634,1058466322915647630),(1635,1245273),(1636,10201276503),(1639,5829855740962542395422),(1641,83570534850647),(1642,96768768655499),(1643,711635268088307742),(1644,86867928883230),(1647,842274297133392019),(1648,6936818041062713122950),(1649,8892393618396201476238),(1653,100949106403997718168330257),(1654,1582191371073917348503010435743750),(1658,13208386729564038815782),(1659,8670996655768945770638),(1663,132506923434160),(1664,981899631557959818),(1669,8892393618396201476263),(1670,87971601817747),(1671,70730204160226477888061574),(1673,702614872478982169),(1678,8707921672960638042284),(1679,1085481323139948679),(1681,788217356098846858),(1684,6863017556718577172626),(1686,131951059410991),(1687,936862533691826311),(1689,1058466322848489614),(1690,594282251329500161835642519694),(1694,828760199716397191),(1695,98967590600824),(1696,129206508961931),(1697,8412701699739739078795),(1698,87421510377614),(1699,12618554794364461842454),(1701,13355924648408021327914),(1702,1058449279075877039),(1707,132505916514461),(1709,1026923531391565992),(1712,1085463728873414798),(1713,8670811983992216232071),(1714,68915671606559082154393745),(1715,103367622207080622914215958),(1716,4722776353871411855374),(1717,8670987630975357599883),(1719,120410617364555),(1723,8080516174183870578843),(1724,927828390495969310),(1725,102816485359770),(1727,986391133402144811),(1728,87421308977176),(1729,1053941280395296874),(1730,1026919682631098536),(1731,927840490828922958),(1734,981897975645864011),(1736,927820695726317583),(1738,8043483057952845250653),(1739,98967590600800),(1745,1085481323140030609),(1751,1819518574713471015),(1752,3506304),(1754,132506923212893),(1755,436884902009831455),(1756,13577312602188029632529),(1758,1085463728873529489),(1762,11806461196059701379097),(1764,932341341543014539),(1765,3383424),(1766,846779545021571229),(1767,7969754632302258978961),(1769,648574427944591439),(1774,50180425894263872336332128754988285986),(1775,8670956117324985655441),(1777,788217906391629969),(1778,1058442681200550027),(1780,1914089222441812010),(1781,932341891634380939),(1782,1058466873409659027),(1783,2454419179369444230804929025466374),(1785,113811266068615),(1786,87421711687819),(1787,1058466322915647623),(1791,117570471193471488694116358),(1796,12765628834200420605963),(1801,153824247165813226898073070772647151149090),(1804,3408000),(1805,3539072),(1806,576496490458316832),(1808,576493741612089370),(1813,122406174417886809864421391),(1815,8043428987816060264527),(1818,96218610016398),(1822,103916399558752),(1823,109412029908191688335450154),(1830,132505916629165),(1832,1062978719373934731),(1833,927820692370874383),(1834,123314123386407213708361757),(1838,1693423836756484184),(1847,8117346603139205382289),(1848,1026923530653221003),(1849,15369371760),(1850,1103507265045233832),(1853,8117382631936224346265),(1855,1053944579064004651),(1859,842259452384034912),(1864,13208332681419566997542),(1872,109411734719758510718410799),(1883,7627107077052347255529651009388617),(1884,113810192195719),(1886,1026919682966642856),(1888,7018293135022669957784852675117087),(1891,1053944575439527979),(1892,8855491099955487432747),(1897,1080947480969617441),(1899,711652310518341665),(1900,851274898848587840),(1903,837753100084912186),(1906,5801279234161443803774831741747232),(1910,129207784562827),(1913,134702658117778),(1923,8670987639219748421766),(1924,102816350814342),(1925,8855328947281171587153),(1926,120407261962387),(1927,129206509232267),(1928,927820696128970767),(1929,932332544376094859),(1935,15975362285431414972430),(1937,16107044953),(1938,981850695974756381),(1940,981871590654828571),(1948,648571676950536217),(1955,842260551761551505),(1961,129206508986507),(1969,716157013214765195),(1973,102815075917981),(1974,846779544618745990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be4368851b06d1 0x22cc42686730d5a 0x23dc1518137120e 0x1d63fc80750666) (w 0x1d41ca8dcd110d 0x151c2a487f903fa 0x26c38486fb09ae 0xbbc023839100e2)) (q (w 0x268c47b8a1d10da 0x9c40d82a3113e 0x269c08c40718902 0xa8c62c82011bea) (w 0x1fe203ac0271036 0x1c43d980750f0a 0x12044d188f7143a 0x316460282b880e3))) (q (q (w 0x9c40d82a30402 0x3134265802e80f7 0x221c5c487f8805f 0xe4017818502e2) (w 0x287415e88c71b22 0x206c15189a311ee 0x1ecc1778481004e 0x227c03888e900f6)) (q (w 0xbbc5c4402f90da 0x11c6bf82ae818b 0xbbc50e80c5110e 0x1c4474807b0f66) (w 0x7f43fc886d113e 0xa8c013881b005e 0x11cc4d381d48193 0x150c0c2853f050a)))) (q (q (q (w 0x287402387091456 0xbbc24089a311ee 0x1c4474807b0f66 0xbc0fe886d113e) (w 0x32415180271036 0x1fe41268886805f 0x80403a867b0556 0x33fc3d989191c36)) (q (w 0xa8c50e82e505de 0x23a401780271036 0x21b44d18873123a 0x268c50e876d113e) (w 0xbbc3b64047913e 0x21b4023807b0f66 0x11e44f89a3143a 0xe32038c543155e))) (q (q (w 0x28ac4ff8185152e 0xaf456881fd134e 0x386c36282cb0f32 0x21b403d87b305de) (w 0xa8c44f88f7143a 0xe4401780271036 0x269c610407b808e 0xe3413582e9059a)) (q (w 0xbc013881b0546 0x386c36280470722 0x2c62064c86d143a 0x1ccc3fc8add0a92) (w 0x53455b817d02de 0x9c40d88f70192 0x36c439488e9005e 0x1cca064ca1d00f6))))) (q (q (q (q (w 0x20432a88590d9e 0x221c515899703fa 0x206c151889f0192 0x1b1448c8047004e) (w 0x3264368a1d1c36 0x80403a82ab1455 0x9c40d82a3113e 0x36445be4027808e)) (q (w 0x23a447b88c70f32 0x21b46d8870d004e 0x322023ca1d00f6 0x227c01387b305de) (w 0x11e48c804710da 0x1c243b0807118c1 0x11448e84991b96 0xbc01387b3008e))) (q (q (w 0x287444f88f71346 0x11244bd402790da 0x11e0b689f4805f 0x1ccc5f8817d09b5) (w 0x2d464d4071804e 0x1eca038c02700e2 0x197c0fb891d178e 0x1d64fd8027118e)) (q (w 0x334c03a842b0319 0x9c05a803111b2 0x269c3eb89fb1346 0x12041ec8bc880eb) (w 0x268c01386fb172a 0x236466989fb022e 0x27cc6f1407b934e 0x7dc47487b30a92)))) (q (q (q (w 0x1ec4638a290d5e 0x1ccc0be88d919a6 0x269c03887d700ea 0x1c64fd89a3004e) (w 0x14013890904a5 0x2b4a038c0710302 0xe1a03ac9fb1346 0xd4403dc89f17ba)) (q (w 0xb941718dcb0dc6 0x27ec4d18deb0166 0x206c03a80270512 0xee203ac11700e2) (w 0x32c245860b1912 0x28e448e82e5113e 0x1cd43b080811ac2 0x372c35587b30dc6))) (q (q (w 0x268c03a88c710be 0x1c440d89fb022e 0x1ea03ac0270512 0xb8c172803117e2) (w 0x1b8c0a6808105be 0x9c6e586e90d56 0x174a03dc9fb022e 0x104c48e87090c06)) (q (w 0x2a342a084270a86 0x1fe4172815511d2 0x33841c883a70eda 0x195c3748765113e) (w 0x242439980fd0202 0x24644fd8117004e 0x206c03a807b04d6 0x2472064c9a300e2)))))) (q (q (q (q (q (w 0x231c3cc80cb060e 0x9c38484811a5e 0x27ec6e587351346 0x17844ec889e81a3) (w 0x150c29f84130ba6 0x1b8c3b2814d01a2 0x45c6e586570dd2 0x1ec135891913f6)) (q (w 0x268c038881b00ea 0x9c0648ca305ca 0x121c1ed8c8c81a7 0x1d0410c89ef0462) (w 0x151429488c70cca 0x287c0ae8547165e 0x241c459884d11d2 0x27ec6d8870d1232))) (q (q (w 0x1aac068805101a6 0xcc0158ca30dd2 0x45c01380c90026 0x1d403d826b13f6) (w 0x1c64d180711036 0xc6018802b12f1 0xc43998bf11701 0x23dc013807500e2)) (q (w 0x13c037827a8063 0x6741bd852f053e 0x13e34c89c5142e 0x25dc17282570385) (w 0x2a4a037ce1b0eda 0x47c5894071884e 0x13cc23640758976 0x1e1203dc65f0916)))) (q (q (q (w 0x1b450f40c983e6 0x27ec15b40d188fe 0x9ac16d40d39346 0x3e61b1892081c3) (w 0x274c46382a91321 0x18a418b8d5b11d2 0x193c1ac85530052 0x248400082430db6)) (q (w 0x3e436e8299053a 0x2424483884d032e 0x1db41998391004e 0x268c4fd8cb706b6) (w 0x244a018c03106de 0x19cc37a87711d6e 0x22cc4268363043a 0xccc3208777120e))) (q (q (w 0x24844d18cb70eda 0xc43fc854b0736 0x1abc22385430eda 0xc606989fb1346) (w 0xd64113822b107d 0x1c09782431a52 0xd943eb800101f3 0x1abc2a180311242)) (q (w 0x32dc1ad80271212 0xc60a589a313f6 0x8cc1ec8a2f1225 0x1ecc0568bd508fa) (w 0x9c2458499118e 0xb400040fb8902 0x9ac0f888c681fb 0x16a407e82df08fa))))) (q (q (q (q (w 0x1d94013858b1226 0x16b430b85e10cae 0x248407d891d0c32 0x12044fd86410e8e) (w 0x118c4d840fd81a6 0x42e209848107b2 0x174c08585a91225 0x9c07e82dd04d6)) (q (w 0x185c2f086570eca 0x18642d68cff1232 0x1d1c49080fb123a 0x34c24089fb0c82) (w 0x1e6207ec03105ca 0xb840008029014a 0x33fc07e82330696 0x9c49080fb123a))) (q (q (w 0x12044fd86410e8e 0x9e01882e501a6 0x227a018c2430001 0x255a013c8f7004e) (w 0x34b44cb40d38a2a 0x3f6209837481f7 0x1adc2ad84af0a7e 0xc6c25b86268217)) (q (w 0x1d5c3ac86650dde 0x94430085e90c62 0xfdc02a801d054e 0x1b1467a82d10f16) (w 0x297432b89651c36 0x161c10c84431c32 0x4665a88c8c8223 0x4fe32183b50c19)))) (q (q (q (w 0x5162a2854713dd 0x324c3a68d0d0bfd 0x75c02f87cd1dae 0x1ed404588c88297) (w 0x207439c880e829f 0x1ed40f388f882a3 0x196c2c2418d903a 0x6a6209847e833b)) (q (w 0x20020d5c59d1ce9 0xb5449641e787b2 0x27d20f8cc070862 0x1bc450422b8306) (w 0x287440e8bd70722 0x9266878a1e8463 0x36c433c81c30102 0x2c003814d0462))) (q (q (w 0x28740be881d030e 0x5cc0be881d05ea 0x1bf464c891a8463 0x8cc1ec80270db6) (w 0x2cc03582e3177e 0x1dca126ca1d122a 0x386a126c24d0052 0x2c145eb4253943a)) (q (w 0xb7445081e505ca 0x20746e480b90ee6 0x2a9405687b50176 0x15f212bc23d143a) (w 0x2e411042318462 0x34fc1598aa11bd6 0x8c412b8b5b071a 0x95c118824c84af))))))) (q (q (q (q (q (q (w 0x246c65988ea8463 0xb9416e424d943a 0x2944e387b484af 0x95c5fd881d18fa) (w 0x28741c882431142 0xc9c3b94257871a 0x18dc46d425784ae 0x39c411e8d6b1236)) (q (w 0x243447586410ed6 0x245401383170db6 0x335213dca1d04ae 0x8f447c81f313c6) (w 0x24345d48e710ff6 0x2874450838d0722 0x95e1c7825704f6 0xbfc18181ab0fc1))) (q (q (w 0x17f42e4838918aa 0xe2417f8d648357 0x24340d5891b1a9a 0x6ac1c8806e8357) (w 0xbd4450814d0516 0x98a037ca1d103a 0x353407489391a02 0x1bc48f83071aee)) (q (w 0x95a037c28b0462 0x1a8c64c40e98516 0x228436d891f03ca 0x29440e87b5140e) (w 0x35343b982d7016a 0x53448683810206 0x8c446480e900c6 0x79443741038516)))) (q (q (q (w 0x2fc58d82e51142 0x5341188081103a 0x40c1c4839101d2 0x2fe50e87b50516) (w 0x2f3a081c0b50235 0x1dcc0b9818700de 0x8c403180bf014a 0x1be07481030516)) (q (w 0xd6c0e58a4f1c39 0x1dcc0818cdf0262 0x228450e80af016a 0x3a6143824c817f) (w 0x307c50e8125076d 0x372c1c882d90dc6 0x28a4083838b071e 0x2c0c388a1149a))) (q (q (w 0x40e50e806f017e 0x27e052809f0ee5 0x19e44538b291605 0x195c6d885430e16) (w 0x23e450e848d0e12 0x1ed4464881d0102 0x2fc081809f031a 0x232404080e88207)) (q (w 0x307a074c10300de 0x13443574107817e 0x19940a289ef14e6 0x11bc0e1802102c2) (w 0x121c241870b0cf2 0x93432b8db10d56 0x214448588b50102 0x23ac20d80bf103a))))) (q (q (q (q (w 0x2324037891b0206 0x3a43da809f01ce 0x1be47c8a1d020e 0x287440e818d0d55) (w 0xdb41b58d84813f 0x4743ec832706b2 0x207446d8117121a 0x8c416c827f017e)) (q (w 0x1bc05980b90ee6 0x2fc03780ad013e 0x2c2c3b6406f8102 0x2874442889d0b82) (w 0x18341da8926813f 0x372c3b085b90912 0x2644dd40b3943a 0x52c3e140bf943a))) (q (q (w 0x20a40fd801081d3 0x41e50e85f28207 0x227203ac15d00e9 0x333c40e411b96e2) (w 0x52e50e83ba824b 0x16020c6ca1d0b09 0x287432341ab943a 0x79650e86428397)) (q (w 0x181a126ca1d0c15 0x2874304427b943a 0xa1e50e858284fb 0x183214cca1d076d) (w 0x2874355429f943a 0xaae50e8a588547 0x20aa157ca1d0d5d 0x28746e542b3943a)))) (q (q (q (w 0xae650e8640856f 0x29ca15eca1d0cad 0x287437342cb943a 0xb6650e86e885af) (w 0xd7216fca1d1705 0x287453142f5943a 0xbe650e86fa85ef 0x1c0217fca1d0df9)) (q (w 0x2874384430d943a 0xc4650e8e20861f 0x1b4a18aca1d1ad1 0x287426c431b943a) (w 0xc9e50e87868643 0x1ef2195ca1d0f15 0x287472e4331943a 0xd1650e8a48867b))) (q (q (w 0x20ba1a5ca1d0ae9 0x28743df4351943a 0xd5650e892686a7 0x17204dca1d0135) (w 0x287449a405d943a 0xd8650e895086bb 0x25aa026ca1d0099 0x28744c14369943a)) (q (w 0xdfe50e868486d7 0x7d21c3ca1d196d 0x287402941f5943a 0xe6e50e884280a7) (w 0x2e7209eca1d0279 0x28744a9439d943a 0x86650e82188763 0x286a1daca1d17dd)))))) (q (q (q (q (q (w 0x28745d043b7943a 0xeee50e89668773 0x115a1dfca1d07cd 0x287456643c3943a) (w 0xf7650e8e1c8797 0x2c1a1f3ca1d0e0d 0x28744f343ed943a 0x102650e8bae87fb)) (q (w 0xbb2205ca1d1299 0x287406742ed943a 0x104650e8c30819f 0x99a0ecca1d03b1) (w 0x28740764267943a 0x22650e808881db 0x3da102ca1d0409 0x287415f40f7943a))) (q (q (w 0x7de50e81f6857f 0x1e2043ca1d010d 0x28744ad4079943a 0x32650e80c8884f) (w 0x442215ca1d195d 0x287408c4111943a 0x4fe50e813e8233 0x221221ac92514ed)) (q (w 0x7e479c44458b82 0x114e4998db88897 0x73c055816b065d 0x23e222bc1d703a6) (w 0xc3a22dc7fb1e4a 0x282222ec88d091a 0xf3c39f445f82da 0xf3e36481ab05ca)))) (q (q (q (w 0x37a2231c22f0ac1 0x23aa238c2bd0b0e 0xefa239c8dd0a1a 0x19ec18c8cbd0676) (w 0x16bc67a433b84a6 0x122624a8e12877f 0x15b224dc097038d 0x2bc439489bf159e)) (q (w 0x127e4ef82b8893b 0x15452f44a79042 0x51433281610386 0x48439c82af07e6) (w 0x1ca433c84a7023e 0x1cd40c644a995e2 0x12ee0f9887a896f 0x1f8a25ecc811141))) (q (q (w 0x116a25dc8710976 0x37aa22dc30f0856 0x394c50042818502 0x1dc07244bf911a) (w 0x143432c40e58612 0x284c0fc8d468613 0x2e341f088ba8987 0x14b4295814d02ca)) (q (w 0x20e439087290a02 0x12e402f8af111da 0x144c28488dd1126 0x156c59080e90a1e) (w 0x130a0b2c3350a86 0x156c0748165093e 0x3b4c5b7889a82cb 0x12c444687810596))))) (q (q (q (q (w 0x115c0e6882887c3 0x12e41eb83e100c2 0x7e422584b1112e 0x23c20e6c33503ae) (w 0x17c43488bb05be 0x4e40e688dd1126 0x75c5c58165022e 0x156c2af8b2101d2)) (q (w 0x17e19a85430aba 0x17c19a81d71ed5 0x4e60fc8c9c80bf 0x3a409c8d131125) (w 0x1fca02fc05f0273 0x596478889903e6 0xbc44928c591051 0x168444c41cd8582))) (q (q (w 0x1b143868435176e 0x34b41298af1020e 0x1e7424788570bfa 0x1de40518c630102) (w 0x172c2ee889a87c3 0xb34126846b0bc2 0x2bc436287610e1a 0x17f46968253056e)) (q (w 0x2743ce848f10ae 0xf84414806700ca 0x196040877918c6 0x19e25984dd0619) (w 0x1bda04ec3fb15f9 0x137c26343e18972 0x2d464789c887f7 0x17c15740af815e)))) (q (q (q (w 0x10d61b2809a80bf 0x204a225c6a50689 0x27b415744b1936e 0x58c25881048967) (w 0x2bd4209826b0db2 0x165c11782b10bb6 0x19341c883d30452 0x27742a1859b0b3a)) (q (w 0x33b2082c8e110fe 0x640778421018e 0x24f41ea8aeb132a 0x77462b8b17061e) (w 0x22ac41e8461136e 0x8a462f839111de 0x55c50b825312ee 0x69c47081051202))) (q (q (w 0x156c2a1887f034a 0x1934116822f075a 0xb044ee859b0b3a 0x20445387aa818f) (w 0x2bac40981d11bc6 0x23bc06388bf0836 0xaf43858157142e 0x69c47081051202)) (q (w 0x156c2a1887f034a 0x1934116822f075a 0x31e4ee859b0b3a 0x265c17282f11ce5) (w 0x58c40981d10102 0x1b1406383490822 0x2384082890104a6 0xeb40d281a70ab6)))))))) (q (q (q (q (q (q (q (w 0x8a4117887f18be 0x16743268391045a 0x12ca063c9dd0b36 0x1fc40f989dd0a86) (w 0x166c2ce864d074e 0x8a40638c5f11de 0x2063c22d045e 0xbf412641058186)) (q (w 0x103c4e441a58932 0x28661a80a1034f 0x13320eec9490f71 0x440e420b8416) (w 0x13f2114c12f101e 0x8a44b881dd093e 0x77640584af022e 0x8a649e81630d3d))) (q (q (w 0x8b64428b4910e1 0x21415c89df0959 0x12bc08b81350052 0x27b427e41358202) (w 0x87c25782b913be 0x4bc40f82230442 0x4d60808117026a 0x30d423c84a317e5)) (q (w 0x10cc0cd81790142 0x11fa117c0c7000a 0x30d403981ad00d6 0x66c0eb80050142) (w 0x8bc63984c909ca 0x6b608084cc80d7 0x132c2708b2705b1 0x10cc0ee806b022e)))) (q (q (q (w 0x1ae0808135035a 0x12bc09ac6bb15e1 0x45c105808507b2 0x26e20d6c06b0202) (w 0x6b41ec84af026a 0x40408b806b0066 0x224c21588a08067 0x6b649f88a080d7)) (q (w 0x3062068c0d105c5 0xcc08080850416 0x27ac140829283bb 0x31c6a184c8845f) (w 0xf4452087968503 0x7441178281079a 0x2fe45e5820b02ce 0xcc09981010176))) (q (q (w 0x40414284cc8417 0x31c019897509c2 0x13240c18280845f 0xcc080822f148e) (w 0x143c0fc82f8845f 0x4046c081df1392 0xa160ee80330266 0x120414280b1045d)) (q (w 0xf6409a422f8066 0x774257811708fa 0xa4e019822f0162 0x37c07181ff08a9) (w 0x2ac23e847b0096 0x96414284990022 0x2724110821f0e7a 0x404105822f0526))))) (q (q (q (q (w 0x82e0198133025a 0x912110c3650ee5 0x440cc80e303fe 0x2cfc1a2813b05ca) (w 0x1a4c39a81ab0296 0x13ec39189e10dda 0x45c1ec804b08ea 0xd2410f812d095e)) (q (w 0x7e40ee850f0376 0x4cc6c081df0442 0x42025c1010066 0xd240258b5303ea) (w 0x36040ef82210376 0x12e08080330266 0xf64008844b09f5 0x12c23d84770156))) (q (q (w 0x6ec1a484af022e 0x8840fc81dd0a1e 0xcc0998d8103be 0x1bb41a2404b8202) (w 0x12940c680110e7e 0x7e4110804b0902 0x36040ef83490a1e 0xcc09981010376)) (q (w 0x132008c20b03ba 0xfbc0b3847f0866 0x4cc0b38281079a 0x40401980110162) (w 0x12e21984cc8023 0x77425781170269 0x12c23f40e387b2 0x444e889c901c6)))) (q (q (q (w 0xcc08084610266 0xce0fe80468023 0x2792025c0c707ad 0x31c00740e3818e) (w 0x260638008801f 0x2ce2080c0c70ab1 0x31c534413b818e 0x7760638bde8333)) (q (w 0x356a0fac0c71285 0x31c685420b818e 0x8860638d84843f 0x15ea117c0c70ac5) (w 0x31c7384245818e 0xa06063840084b3 0x3af2006c0c70019 0x31c4ba4285818e))) (q (q (w 0xac606384928527 0x281a1a2c0c70d1d 0x31c22c43ad818e 0xf4e0638cf687a3) (w 0x338a1eac0c7089d 0x31c0e243d7818e 0x1a60638068838b 0x100a038c0c700e1)) (q (w 0x31c53c43ef818e 0x3e606380f88803 0x280a201c0c71915 0x127c27c40c7818e) (w 0x22d21dec3c1077a 0xef445243c18a1a 0xef645488a50782 0x440e0814d0b19)))))) (q (q (q (q (q (w 0x2d5c7b641c1822e 0x16cc0c382148783 0x70a10ac24304b6 0x86212dc09102c2) (w 0x20a2207c5c90626 0x10866098c2b1bea 0x752140c2810c2d 0x1e0c25b444b8146)) (q (w 0x14dc54e444f88d6 0x31ec5ad800c88ab 0x194222cc28b0d52 0x49402f44758a6e) (w 0x147c157405f8a86 0x124e07984fc88f3 0xa9c17882eb0c61 0x1c6098c90854f))) (q (q (w 0x127e098816b0016 0x15320f5c1eb0735 0x128e15782f90a92 0x1440ae801d1649) (w 0xa8c16c81350a16 0x5761de84b9094e 0x2caa256c00110f5 0x44e444b1963a)) (q (w 0x14437586f08967 0x107418a852b0a62 0xef425c85110a0e 0x84c7488840896f) (w 0x14340ce4213841a 0x130e215881c833b 0x632263c42b1191 0xfd408c44c98a1e)))) (q (q (q (w 0x4661de8577028a 0x6ca1eac4b107a9 0x32520d9c55b0752 0x23d21fac0090416) (w 0x11141ee44b180ba 0xb144b744cd913a 0x2bc404f83530cf2 0x11143fb88851032)) (q (w 0xbe204fc89d1616 0x23d2222c95708ca 0x1c25844d183f6 0x135e2c3891689a7) (w 0x2c00381730e39 0x106c5998d4a89b3 0x9b61de826c89bb 0xa26fc3bd0cd5))) (q (q (w 0xef43374003877a 0x139e1de867089c3 0x1cba274c3bd15dd 0xef437a44ef877a) (w 0x13ee1de89ee89e3 0x1992283c3bd0df1 0xef43344509877a 0x14561de86e08a27)) (q (w 0x2b7a260c3bd0981 0xef413c4519877a 0x14761de8c0a84f3 0x37fa290c3bd1c55) (w 0xef42f34527877a 0x14ae1de8e548a53 0xdaa0c8c3bd0321 0xef4331436b877a))))) (q (q (q (q (w 0x14e1de80528a5b 0x33b2297c3bd16ed 0xef42444531877a 0xa961de82a48913) (w 0x33a205c3bd0815 0xef415f40cf877a 0x4461de8110857f 0x12a20a2c3bd0289)) (q (w 0x6dc5de43bd877a 0x14de1ad814a8953 0x151632e83730599 0x19e437686c50386) (w 0x26622a3caf104a6 0xd24402879305de 0x15660a983528aa7 0x59c219800b1839))) (q (q (w 0x15746f68f068abb 0x86e5e1855d0436 0x9e22afc50909f5 0x106c6a585cf0542) (w 0xbbc04682cc8ac3 0x33d44b282bc8ac7 0x15b6375852e8acb 0x3ce1f9844701e5)) (q (w 0x70a2b9c0a5178d 0x11bc6bc83df147e 0x20244b787e688df 0x2992237c46f10ea) (w 0xde614c837906b6 0xb84694825f0019 0x27e61c809e84bf 0xc8220fc41f174d)))) (q (q (q (w 0x1dc423885d10b3e 0xe4c1d78673054e 0x3302190c2bd0eca 0x18bc0f2859f0bd2) (w 0x14743ab84fb06be 0xc6c20880f10a12 0x226a078c2bd0eca 0x10c410d41e59076)) (q (w 0x325c0dd421b9bee 0x15d6183889c8637 0x4222bdcc4b1661 0xeac0da410987f6) (w 0x444238407780ee 0x142c282841c8223 0xb7c25c80750566 0x1ca4390867907be))) (q (q (w 0x1d3c57841b595e2 0xa3472842b387be 0xeae1c88426851b 0x15425a851b0abd) (w 0x261c0d58287087e 0x1ca44df81c315d6 0xa921fdc5490cf2 0xc3c6db8b170d36)) (q (w 0x10760aa8bd3055e 0x4ee1d4813b08c5 0xc3a192c5430649 0x1c34241846b0882) (w 0x58c43843a995e2 0x14240a244279122 0x118e289868a887f 0x3a289c36b04a5))))))) (q (q (q (q (q (q (w 0x94a03bc10d00ee 0x15f6479887b1e3e 0x22643d681fb11e1 0x15fe538834883f7) (w 0x274226ac4d511e1 0x75c0e984570206 0x36f41a4410388c2 0xb6e16d83488b03)) (q (w 0x16bc62083ff1125 0x161618383488b07 0x14922c5c2f10a25 0x1dea292c1cf024e) (w 0x3164292816d02d6 0x13b422881f30fea 0x11460eb889b08d2 0x13a2234cbb90691))) (q (q (w 0x5341db44ed8a36 0xbe455183548a4b 0x6c00e82fe86ab 0xf161e284228037) (w 0x15e02b80590431 0x108e08f84f30a29 0xd22180c3010691 0x6c41a4427f84fe)) (q (w 0x145635483488363 0xa8a192c325055d 0x11641a44445888a 0x2f4c1de8a4a88b3) (w 0x163613b8508877b 0x7402884470925 0xa8c157872107e6 0x2374578895705b2)))) (q (q (q (w 0x129c41a88df010e 0x22f441680f2810f 0x7422282af05f2 0x13f416c82a300a2) (w 0x22ec27f8af10e42 0x76578839d0e42 0x74460844511e1 0xf84358814481e7)) (q (w 0xbe4390886307e6 0x20321f0caf1055e 0x202c40a880905be 0x3cc6bc8956888b) (w 0x124e5dd834881e7 0xaca27fce090a11 0x84404881c300b2 0x1c2c37584871352))) (q (q (w 0xbe4090897713be 0x94c15c82bd055e 0x2372243c3df073a 0x2f040e14597928e) (w 0x1ca433c835114be 0x208c243459995e2 0x222443a887710fa 0xf7c37584c08b37)) (q (w 0x2454260c0cb0916 0x1cf22cec50d1e46 0x167432f459f89a6 0x2bc4390870d0426) (w 0x121a2d0c2b90e8e 0x16842ce89111206 0x2bc4390870d0426 0x200a2cec2b90e8e))))) (q (q (q (q (w 0x139a2cdc0850b36 0xd44297811f0242 0x38220aec3e102ba 0x576578815d0e52) (w 0x8422d0c2df1c5d 0xf7c04b81350dd6 0x2324428890b0196 0x1c3415b87351e46)) (q (w 0x144285850d15e2 0x2442028c2a305b2 0x121a2d4c8c10cbe 0x16b615c87470426) (w 0x13cc211856d0195 0x2324428890b0916 0xadc39a8f2300a2 0x1462868af10e1a))) (q (q (w 0x243c440816302b9 0x205442088e3144a 0x47c09084fe82bb 0x214425c8331028a) (w 0x11cc0d6881d1236 0x214285850d156a 0x21141de889a835b 0xef4473433191ca)) (q (w 0xefa211c89d1092 0x108c18487151b5e 0x161c033809d09e2 0x111c15c87470662) (w 0x238a27fc2af05f2 0x125417c43e187c2 0x83c10682d08adb 0xa0618382808b73)))) (q (q (q (w 0x1ed2024c2070091 0x19e440e88c912c6 0x11b2103caf10856 0x13cc40e88c9029e) (w 0x81c17c842b0e1a 0xed4464414f95e2 0x143419242078196 0xcf619e890a88db)) (q (w 0x141a0f5c36503d5 0x6dc20a44f38a2e 0x170e1b183868b7b 0x17160428ab50779) (w 0x192a2e3c1b707e1 0x9f22e6c2fd0932 0x25f22ebc5910b26 0x138c0ee45dd84e6))) (q (q (w 0x100c2aa804b00e2 0x18ac5b940718aae 0x142428382d901de 0x297433686730a4e) (w 0x125404a808f072a 0x55c1af83630922 0x2d24102858b10e6 0xac4071821a812b)) (q (w 0x155601d80da8923 0x21ec442848b0e75 0x247a2f3c8751112 0x162a2f9c3b5040e) (w 0x164c4a545f9984a 0x38fc1fe45fb8b22 0x7740cc814d0826 0x17e20eec4af04e6)))))) (q (q (q (q (q (w 0x17e64768839036e 0x2122292c52505b1 0xd22106c20d05f6 0x2642c545ff87ae) (w 0x16e42938b228c03 0x21ea2a2c1c30a8a 0x180e43c88751d82 0x1042133c26711b9)) (q (w 0x1fd2303c0bf17b2 0x23cc48d884507f6 0x363452f43fb91ca 0x145fb460991ba) (w 0x181c1a48609009a 0x21411f811f07f6 0x6dc0c782b90ed6 0x241400c80810952))) (q (q (w 0x1ca430186790e4e 0x14243ab418f95e2 0x426e80790026 0x32ac1b4841b04b6) (w 0x21d4444887b1106 0xadc39a88791046 0x11ca1fdcaf10cf2 0x19e40db80f3127a)) (q (w 0x2d8446440f395e2 0x134000814d11d6 0xfcc217843e89bb 0x102443184b9011e) (w 0xae43b58af10e42 0x22e21f9c2f9055e 0xfcc41a88e3090e 0xcc448d443f8692)))) (q (q (q (w 0xa0c1a383588663 0x10fc12187130012 0xcc426e8005052e 0x6b415785431aae) (w 0x2bc43948679036e 0x45c15c876b047e 0x214079811f0242 0x23ca079c6db07aa)) (q (w 0x21407985970c12 0x1b6c1ea8af10e52 0x55c554818f07f6 0x3ce2fe86db07aa) (w 0x2ad4045848d089d 0x401885730f36 0x22e43a888910f6 0xc1c58b874517b1))) (q (q (w 0x11bc04083d705ca 0x6dc57886790e1a 0x2142f585d90826 0x85a0c7c6db0e3e) (w 0xc142558175176a 0x138c1108c1b0d6e 0x2e7c5498b2b079a 0x2a2c2ab818f0ab6)) (q (w 0x1c7c2f5828d194e 0xe5c2ac418f8db6 0x104c0c7808a8507 0x1b6c2f5871f0bb2) (w 0x166c440408b81e6 0x3c20c7c1b710f6 0x29844bf8321046e 0x1fbc17382eb04e6))))) (q (q (q (q (w 0x16e42a387f50ff6 0x28fc0a9815f0752 0x1cd40db80bf0132 0x94c36282b70eea) (w 0x230c61b860681e3 0x3c461d4321836e 0x121a078c321017e 0x1fec3f783218a1a)) (q (w 0xfee0db8a3f02a6 0x246c47f8321121d 0x161c642852e8643 0x24543fd84870816) (w 0x84c15b87351216 0x29c2205c2b90e8e 0x102c0008031000a 0x20404884e70642))) (q (q (w 0xb640e18121023e 0x2bc433c821307f6 0x84e04282b90e8e 0x4018812f06f1) (w 0x23245ec8c371dca 0x19e415b86e30426 0x2aa4129867b15e2 0x84e04281b702ae)) (q (w 0x2e1c4b787eb0b55 0x23c445d87ed07be 0xd240428213142a 0x2bc433c85fd01e2) (w 0x22c0c782b90e8e 0x246c19d8b2281e3 0x8400085091216 0x104c21d8853000a)))) (q (q (q (w 0x57c0ad85470a7e 0xd2c05f8099029a 0x1dac2178af10e1a 0x2a1c238415b8572) (w 0x230c46082730b0e 0x12bc15c876b02b6 0xb9458b415b952a 0x4ec32783450722)) (q (w 0x355c5b683cd09c6 0x15120afc55b152a 0x309419d8a61046e 0x56c47988ed11e2) (w 0x2a54257815f0692 0x1b8c0db80f10ab6 0x1b145788679056e 0x155c045818f04a6))) (q (q (w 0x36d41b0408b81e6 0x21455a800d0972 0x329c00080b916fe 0x10c443c84130e3e) (w 0x21ec44486db135e 0xd62079c08b01e3 0xc5c17282d30a6e 0x20408b837d07ae)) (q (w 0x2af411486ed0cf6 0x58c2bc84b90e56 0x12a41e7415b84d6 0x2cac09d83910a86) (w 0x2dfc3a8800d0d3a 0x237423980010172 0x2a2c042815b11d6 0x104c2f5871f194e))))))))) (q (q (q (q (q (q (q (q (w 0x3cc36d89af0862 0x32e460d40f38116 0x1e6c2528c0d15c2 0x40618349019e) (w 0x220c444882310fa 0x21ec65581571552 0x14b20adc0f30116 0x6410c85cf00f2)) (q (w 0xbe20c7c35d0812 0x104c23d8481035a 0x19e43948aa9031e 0x161c0ab83510102) (w 0x246c0b1840915e2 0x6dc48588eb122a 0x10ac04242138bfa 0x10f423d82298902))) (q (q (w 0xc860028751048a 0x29c4c98a670a8d 0x2bc433c83210102 0x84c00080c30692) (w 0x84e0ad80f30116 0x173c575844d031d 0x8e435a84fa831f 0x16944c2856b0b6a)) (q (w 0xf643d384cf05fe 0x11ec23f84a503ea 0x2aa40c784130832 0x1bb404080190e8e) (w 0xd7415c81570e52 0x23c457882530812 0x237447988ed11f2 0x22c10985fd142a)))) (q (q (q (w 0x1fea0c7c15b01e6 0x2a74172855b170e 0x1c4c63a8d3f147a 0x173c1358e7f0bc2) (w 0x14fa0fac91b0432 0x67e0a68153033e 0x1c0c1ec83c50495 0x142426f847f0e96)) (q (w 0x48408f808100aa 0x2140cf82d90386 0x148c23085fd0826 0x2bc433c88511216) (w 0x2aa40fa82b90e8e 0x245448d858702ae 0x44c01f8d8280ab 0x12bc127813b0406))) (q (q (w 0x30542fb84f90fa6 0x38c60d83d90a1a 0x303423e822f010a 0x33c3d784a5014e) (w 0x400380c30692 0xadc0db88ff108a 0xfa2067caf10e42 0x9bc27c83c7064e)) (q (w 0x19b437f84af0a9e 0x149c28c853d0e5a 0x150c291814d02a6 0x19b42c685d281c7) (w 0x38c02983950c62 0xd7c1b18121023e 0x111c19e83250a4a 0x214215850d076a))))) (q (q (q (q (w 0x1cd423085fd161e 0x2bc439082b70eea 0x2b740004053819e 0x104c042842b0902) (w 0x1540ab8aa900a6 0x22c079815b031e 0x15625780fc80a7 0x5340a9810b0fd9)) (q (w 0x43c0d98048819f 0x3584007834f00fa 0xa5c4e48a71154a 0x1262ae8c750186) (w 0xe54221875b0bd1 0x104466085210432 0x1f34024834904e6 0x17f40428a55023e))) (q (q (w 0x55c554883911e6 0x20416c8117036e 0x33c57886790386 0xae40ab876b1552) (w 0x155c0298a1511e6 0x22c079815b031e 0x208c43e85c48093 0x14e43c887b1112)) (q (w 0x102400c81b511b5 0x23ac48a88c9127e 0x19e40db890b10a2 0x20b41de407d95e2) (w 0x14342a684230cbe 0x1dac042823f0856 0x12403e808b8572 0x26a41ef84b681c7)))) (q (q (q (w 0x25c042811f0972 0x23c445d840906ba 0x237441c88ed11f2 0x1ca4390870d01c6) (w 0x47c2cc40e395e2 0x58c204801911b6 0x6dc42888eb127e 0x3ce2308af10cf2)) (q (w 0x12242bc886509dd 0xd7c31584131256 0x253c56e84950b5e 0x111c21183e10c0a) (w 0x10ac28683b50902 0x1cd40008085047e 0x2bc439482b70eea 0x118415c876b0e8e))) (q (q (w 0x11045e040f381e6 0x641bf8579023e 0x20e4204835d010a 0x118407988dd0b2e) (w 0x124578872901c6 0x212071c0530b92 0x245442888c90982 0x1c3415b8735123e)) (q (w 0x37ca079caf10e42 0x1740cc84e501ae 0x34cc66283d10ab6 0x2043da87fb0722) (w 0x70c0d2828306a6 0x177c0cf85e104d6 0x3cc03484310bb2 0xadc57887610cf2)))))) (q (q (q (q (q (w 0x1b6c44488f9123e 0x13b206bc5230b92 0x179c32f87610a2e 0x21d4245887d056e) (w 0x38c06b85c9110a 0x377a079c8810092 0x173413d879b0902 0x17642f082b70ec2)) (q (w 0x16bc07980690862 0x35c36d88851102 0x212079c04901c6 0x1cd446280fd8b3a) (w 0x3e43e3410b856e 0x19642a1811d06b6 0x14342f988c1003a 0x76000808501fa))) (q (q (w 0x122c45e882d0129 0x145c2744095840a 0x122c32f80cb12fe 0x741a440fd8bf6) (w 0x148c2e4810b012a 0x1cd402480e301ae 0x37da00ec0f3056e 0x35c00e80010452)) (q (w 0xaca00ec04901c6 0x12bc2098135037e 0x1fb42ad86b70a7e 0x2561ef814d02a6) (w 0xe543ab84851245 0xde42848107019a 0x45c09080910fd6 0x8cc04a82d90386)))) (q (q (q (w 0x2141ef8b75145e 0x23c42d788390b92 0x21ec15b87610dc6 0x1d1c57887210cf2) (w 0x22ec129867b0572 0x12447a80e301ae 0x156c10d40f3803a 0x9ec14184810fda)) (q (w 0x17642ef85e104d6 0x16bc3b080f30862 0x21ec47888f5056e 0x12436d80d7003a) (w 0x1f4444401d81c6 0x13fa03ec0490116 0x330447588e70bca 0x47c2c3805307e6))) (q (q (w 0x5740d680870662 0x30c1a48085047e 0x1ca433c805d0026 0x2aa415c876b15e2) (w 0x12400e81b702ae 0x13ea029c07d08c2 0x2bcc03c8509096a 0x363420f8b5d07b6)) (q (w 0x2bc439488bb04ce 0x23b441c88f311ba 0x21e18e851c80fb 0x2ba404785e50726) (w 0xd22045c3ff10e6 0x1f404580d181a2 0xf6401180810466 0x23d45718409077e))))) (q (q (q (q (w 0x21ec47688f911e2 0x285446e859711e6 0x1d1c15b876100a6 0x2aa4129867b0572) (w 0x14e024801d02ae 0x245461180510109 0x22e2d6808480fb 0x231448189111e46)) (q (w 0x65c31584ee81af 0x12542d4833d129e 0x10ac286818b088e 0x35c0428b6b0be6) (w 0x174002800700fa 0xadc3ba8735036e 0x14c2918049003a 0xb240f0821880fb))) (q (q (w 0x21cc1af8363011e 0x8b42c583ff077e 0x220c44288811956 0x1d8443e88231112) (w 0x35e15c8747056e 0x23c1c98c8703c1 0x21cc5a482190ba2 0x247c73f858b0b0e)) (q (w 0x242c42889151236 0x38e1a482b90e8e 0x2ae415385c30c61 0x14fc257814d0676) (w 0x174420984430a76 0x3b242c3855b0432 0x21244888917013e 0x55c55482530cf6)))) (q (q (q (w 0x23ec42085dc813f 0xc7416b40f3921e 0x1d74293850910ce 0x24ac2c986730cda) (w 0x23c07985af07fe 0xe542a3896906c6 0x21cc1788b490726 0xd2406b80e3013e)) (q (w 0x1d8402e80130186 0x1b1415c8747056e 0x6dc0ab8aa904a6 0x78204fc4610a46) (w 0x8d410c8393011e 0x7404f807c811f 0x38203ec0530092 0xd2414f85d505ca))) (q (q (w 0x22ec2fc846508ce 0x27e04082b70ec2 0xffc139808f10e5 0x15742bf82b70ec2) (w 0x8cc040809f08c2 0x2b8c1df89330386 0x23e447888f5019e 0x2854479887b1072)) (q (w 0x2aa4029852300fa 0x55c33c87470ed6 0x12400e8af10572 0x8cc7488084803b) (w 0x4141a4404986b2 0x1744309821880a7 0x1d743b8863306e2 0x1dac1c983950ce6))))))) (q (q (q (q (q (q (w 0x7c1ce407d8572 0xbfc2d282390c7e 0x8ea00fc58707be 0x1f743f7858704e6) (w 0xba047c7f50fe6 0xebc066829f0552 0xbe2d7835f06c6 0x1f543e787bb0fa2)) (q (w 0x178c13d409f86ca 0x7c444840cf990a 0x150c3ce8aeb08ba 0x100c34e86510aea) (w 0x26bc20985eb0bfa 0x1f941828ed881af 0x534213815300e2 0x9ac06b839106a6))) (q (q (w 0x1b6c38f8a8b1952 0x74578872910e2 0xdcc52a808481af 0xaa431840e188e2) (w 0x1f0c23c8af301c2 0x19e44508871104e 0x321c0ab8aa915e2 0x7444c82b90e8e)) (q (w 0xa741b340e18666 0xae43a38c8708e2 0x113439d40e38666 0x38c1548631190a) (w 0x209c19980e1026e 0x55c55488a1112a 0x226415c8747190e 0x22c44640e1803a)))) (q (q (q (w 0x22e44c8895020a 0x103c0a68b69084d 0xd24139841101c7 0x147c23c85430116) (w 0x226c45088710f86 0xed404240f3803a 0x109a082c2b70e6a 0x2085c14d0a7e)) (q (w 0xd24082854301f2 0x55c55488711982 0x43e44d831306b6 0x21c415080e31571) (w 0x18b418c8a0a81c7 0x150c57980e30c62 0x384079810f020a 0x35c189889b190e))) (q (q (w 0x22644508871104e 0x19ec15c87470bfa 0x740ab8aa904a6 0x224a070c01d1126) (w 0x72a06bc01d01ae 0x138410e85b712da 0x189c00c862d01de 0xdc416c81c31416)) (q (w 0x11c402d8373053a 0x21c444a88270b9e 0x19e415b87751132 0x2aa415c876b15e2) (w 0x16e44d831302ae 0x145c079c4f10eb5 0xabc64283f9167a 0xaa46288105861e))))) (q (q (q (q (w 0x22541c8805b0bc2 0xc4c0ab8aa90bfa 0x319c045405b9136 0x2aa44388cc10692) (w 0x22e44d831302ae 0x109c0a9855b0fc9 0x38e4388ab901c6 0x54c2a784cf1659)) (q (w 0x43e2a1887102c6 0x70c00c831d0a59 0x43c16c83530622 0x2bcc2f4875b0de6) (w 0x22c2f080e3020a 0x2284438889500b6 0x19ec57886790bfa 0x3840ab8aa904a6))) (q (q (w 0x7406b889b0626 0x224200cc01d1126 0x11f450680810812 0x9ec2268dee80b7) (w 0x1204035873b0e72 0x169c1ec802300b6 0x22742d788950236 0xadc3b088991142)) (q (w 0x223444982b90e8e 0xf4c05680688117 0xb5a06bc14d084e 0x9ac44884270c3e) (w 0x17642ed84130862 0x386578872910e2 0x35c51787eb0385 0x126402d879d07b2)))) (q (q (q (w 0x1784066827b0902 0x3f4446808b01c2 0x16bc43886db1126 0x1cd444c88a1113a) (w 0x2bc433c82b70ec2 0x172400c82b90e8e 0x154085405b803a 0x54c3f2855b0d6e)) (q (w 0x1dac438814d084e 0x1560ab8aa90572 0x514298851b126d 0x2bac13982770a12) (w 0x2254413840f00f2 0x2bc439482b70e6a 0x21c407a84610352 0x169c01183d91136))) (q (q (w 0x1d1c44c85af0626 0x103a011c0810572 0x15fa045c0810352 0x3d42ae808b04e6) (w 0xf6443880231122 0x16bc2d382330236 0xae43a38899113a 0x226c02a81c30102)) (q (w 0x224c57886790626 0x74450801900b6 0xbc5a44019804e 0x120460d401d90e6) (w 0x8e000819d0ea2 0x202ac4051835 0x1544d5405b8642 0x30c1a440558bd6)))))) (q (q (q (q (q (w 0x30e14083488117 0x6742a184810435 0x2941a440cd876a 0x35e6f98348814b) (w 0x1d451a8121096d 0x1c3433c82df07be 0x1d657887290e42 0x3d4c33380ad1721)) (q (w 0x71a056c061186a 0x1cb4284801b0242 0x3824033831d0aa2 0x2b44798a150c6e) (w 0x104c220807507e2 0x19e4394876b14be 0x76c57882b906fe 0x307c43d84d50db6))) (q (q (w 0x7a44768839036e 0x165c00c8b210972 0x640f481b7082a 0x1444059401b804e) (w 0x1040d340ad9642 0x43413282930096 0x140c0a1814901b6 0x13f4021855d0022)) (q (w 0x12bc6cb83f10852 0x39ec73780950a7e 0x2c840eb8bff181e 0x66c19a8af10e42) (w 0x6e40a681b7186a 0x7a40db84d503b6 0xc1c5a683d68083 0x14040408349095e)))) (q (q (q (w 0x1c8433c81c71622 0x5e401d81a68087 0x14fc5e1853b01b6 0x6f4159841316be) (w 0x2bc40eb8043022e 0x10461a819b066a 0x6c0ed8bff10f6 0x13540f488bb07be)) (q (w 0x10e00c8b21036e 0x84430d8485027d 0x71c24d85010122 0xadc3ba87611642) (w 0x2b457887210cf2 0x2b62aa81a6812b 0x104c5af8bc30a76 0x25408b81bd0566))) (q (q (w 0xcd40eb8a15195a 0x23b441c8c350336 0x16bc0f481db17fe 0xf7c15c874715c6) (w 0x9c59081b709aa 0x307c45d804311ea 0x7a443d8041036e 0x1da020c01b0032)) (q (w 0x4a473d814106da 0x69c0ba810d018e 0x66c19a81d700c2 0x2ffc020855d186a) (w 0x6c0f481b703b6 0x184516401b8032 0x103413440419126 0xdb41208b7b09d6))))) (q (q (q (q (w 0x78c62f803f0616 0x1204299803b01ca 0x45c0de8c2f145a 0x75c578839d0e1a) (w 0x6dc61a83351132 0x2c8445088930a1a 0x6c0db819b111a 0x6c00c80410032)) (q (w 0x1b142dc836a8033 0x109471a800c8037 0x1c3403d82a2807f 0x10b4540404395e2) (w 0x114447940778bd6 0x25628b8c7880f7 0x30fa059c51b0ad9 0x24604881c300b2))) (q (q (w 0x2ec5dc831b154d 0x12643ef40c7936e 0x283206dc79b110a 0xac424885eb168e) (w 0x38e53e833681c3 0x2c0c184371839 0x4162b384c281eb 0x42e08c86b107d5)) (q (w 0x10c405d8d350ea5 0x44e2b38150821f 0x189c2578d6f0431 0x7da08cc2b90ed6) (w 0x1f043cd88751dbe 0x47e11e8348823b 0xd22090c28b0691 0x2e41a441358486)))) (q (q (q (w 0x2d605a83488173 0x2f2060c2c10181 0xb741a440bd8582 0x5061708348827f) (w 0xa520a1c3050691 0xb8c1a441518582 0x56e144834882a7 0xd22054c0a90691)) (q (w 0xb541a440bb8176 0x58e181834882bb 0x29420bac2d30691 0x27541a441798582) (w 0x63e4c683488317 0x213a0cec2c11721 0x312c1a4419f8582 0x6b663a83488353))) (q (q (w 0xd220d9cca50691 0x2c6c1a441b59942 0x6f65e783488373 0xd220dfc9790691) (w 0x348c1a441c79422 0x78610f834883b7 0xd220f4cd3d0691 0x2f241a441f19946)) (q (w 0x7de160826083eb 0x3472108cd770691 0x358c1a442138582 0x876160871e8437) (w 0xd22034c2c100d1 0x27d41a4421f8e26 0x8be42d83488453 0x15a211ac2c1125d)))))))) (q (q (q (q (q (q (w 0x3c3c1a442398582 0x8f62d983488477 0xd22120cde50691 0xb0454842439382) (w 0x3600683488497 0xd22127c9c30691 0x31dc1a4426189b6 0x9a616085b084cb)) (q (w 0xd22137c2c11095 0x2e941a44015802a 0x9ee1f2834884ef 0xd22140c2c10add) (w 0x2fac1a442839802 0xa2e1d683488513 0xd22149cac10691 0x4ac1a442959796))) (q (q (w 0xa7e16083ca8257 0xd22150cc9f0691 0x14e41a442b18daa 0x51e0a3834885a7) (w 0x112044c2c10111 0x1acc1a440458582 0x11e023834885ab 0xd2207cc0f90691)) (q (w 0x1bc1a4425784ae 0x8c6118834880df 0xd22018c0310691 0xcc1a442d78c2a) (w 0x6ee0dd83488067 0xd2216ec45f0691 0x8541a440af815e 0xb86160849e842b)))) (q (q (q (w 0xd22160c2c10aa5 0x97c1a442e38af6 0xa36146834884bf 0xd22181c5730691) (w 0xfc1a443059892 0x57e0af8348807f 0xd22063c0c70691 0x43c1a4422b8456)) (q (w 0xc1e0588d40821f 0x632188c72915e1 0x7f40ff8f0b1276 0x7c40a081d3006a) (w 0x1b8c39a814b05ca 0xf644f08bd08297 0x34cc53f87350332 0x3362868431019a))) (q (q (w 0x23d415b814b0999 0x2bc53a414b816a 0xaa615485288333 0x2c5a02ac05503e9) (w 0x27dc19741f58722 0xb8c09388288637 0x1fac61741278352 0x16542c7862285c7)) (q (w 0xb5610082d48643 0x49a095c12b1009 0x4e2019c03303fa 0x3072093c32f05aa) (w 0xbc413e43318862 0xcde0bf81c684fb 0x246c46180fd121d 0x1d8439a88f3122e))))) (q (q (q (q (w 0x135c48840fd856e 0x20d40ca882c8677 0xc6c1e44345841e 0x2be05481d7015e) (w 0x132a18dc20f0419 0x1adc0d784e5021a 0x172c23541af8ab6 0x158c1f6808d091e)) (q (w 0x1234095888c8693 0xb54019879d0d2a 0xbc58b4033900a 0x2143b082e50612) (w 0x203c02e82b701ae 0x207440287fd1022 0xb5600c8819102a 0x4d40f4834704bd))) (q (q (w 0x5ac32781bb1de6 0x2ec0e981a10346 0x2c34516416b838e 0x4ae00c88930256) (w 0x331433380d901ad 0xa540e98431021e 0xc4452f40d98176 0x17433388dd0826)) (q (w 0x2140b580d9161a 0x1b6c13d8abf04ca 0xa540e3814d0176 0x203a06cc5c905aa) (w 0x14e00c881d00a6 0x15fc0c5843301a1 0xefc2d2823307b2 0x23e450a88f31266)))) (q (q (q (w 0x22c02e88f511e2 0xae43a380530176 0x297a068c02701b2 0x1dac578872906ea) (w 0x12e40ab8aa90572 0x76c19b8a7481b3 0x2722087c0bb0aba 0x6402e880f08d2)) (q (w 0x62e068806103ae 0x62a0d0c29503a5 0x59c11441a38476 0x75c0c580530377) (w 0x31a068c1a301a2 0x682063c1d70376 0x3ca4027418b8176 0xe442a187370fb6))) (q (q (w 0x2cac011813b101a 0x11842f580cd0d3a 0x6cc05c87510b92 0x4181879301ae) (w 0x344042881d0062 0x6440780191006 0xeac095404f80a6 0x9ac0a682e50d3a)) (q (w 0x17fc07884a102d6 0x15454581c7028e 0x2ec36d82950bd6 0x15606881ad009e) (w 0x285446e80d911e5 0x104c0b3804d10f6 0x22c04286670492 0x154045810f0176)))))) (q (q (q (q (q (w 0x203a027c027009e 0x207403080558002 0x2e60eb818b0117 0x13c05c80c700a5) (w 0x1d84017404f8032 0x20544398b49056e 0x20743fe8811100a 0x2c32029c0191032)) (q (w 0x2e6099844b1856 0x224c544805d0f3a 0x2ee44e88991142 0x23d4476801d11e1) (w 0x1b1418d82b70ec2 0x27c14f40c784a6 0x74c0ff81fd0112 0x1409983410326))) (q (q (w 0x2ec063805d000e 0x1b6c03482b70ec2 0x2dc02785c900a6 0x1d8405d80c700ba) (w 0x14c36d8069056e 0x1b2a04fc04f0b92 0x74c3da81fd198e 0x1fec09980b71856)) (q (w 0x23ac47c819100ba 0x27c444890b123e 0x172402980bb0636 0x2bc44df86db00d2) (w 0x94c36282b70ec2 0x1c0ef4053809e 0x39c28e409f800a 0x31e00c808a8177)))) (q (q (q (w 0x359c3b940cd80a6 0x4cc0988d81106e 0x29ec08140d1822e 0x1b6c03480d110d2) (w 0x2bc43908b2103ae 0x14c0668307009e 0x133c06e4053804e 0x80c28380370292)) (q (w 0x257c059803b025e 0x178c040880f00ba 0x1f6c3398233132e 0xcac3b086c504fa) (w 0xe541ad853506c6 0x16bc1488b870726 0x2d2413982b704a6 0x201440a82f110e6))) (q (q (w 0x200c3fe8811102e 0x13c00c8819103a 0x12040f3403780a6 0xa445718273064e) (w 0x23c450a88f305e2 0x224c43d88f511f2 0x13c15c874700a6 0x245c00e890e80d3)) (q (w 0xc6c15b876111fe 0x1a2066c2530d8a 0x2ec41240d180ba 0x265c13a887d1102) (w 0xa7c0668333053a 0xb3476381e50112 0x2ac05882f31a5a 0xdc02980d10102))))) (w 0x22602782530d8a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8993579105),(1,1805962143481282566),(4,98967590600839),(6,810742502202130478),(7,98967590600851),(8,14161666199),(10,131953945608238),(11,24846642993039092099235815724867576661325478240270),(12,1523743),(13,1072086299564922611997035716622),(14,61146942257474661218891827074820227104),(15,487333201014085295931335507339718292783144),(17,7140004938918584491409244942950432),(19,114),(20,13893066887),(23,61146942257474661218891827075759939618),(24,91817341886510),(25,596733343927240781666825125918),(27,1080977722505936928),(28,117112015798416),(31,1058444878210514990),(32,13892059169),(33,34155733464320174276730894),(34,1085496716772376623),(35,720663362090917934),(36,886421289968147899413468823631),(37,14228750536),(38,119857103290465),(39,13893058606),(40,4868288370933004258518469649367071),(41,131957167612090),(42,86870412173342),(43,58830448975883),(45,4888640136312533088931350263373856),(46,16107225185),(47,8154172532891348377630),(48,13892640801),(50,716152614698229824),(51,517967839459205205),(52,8855369502767562252384),(53,47834125041696),(55,102813934747694),(56,1085496717510836378),(58,2454456319384417372527687511588895),(59,72846451619429977400148112),(60,409868250168680467),(61,15704342561),(62,4036598235580089173313597255656979784693776418),(66,1523798),(67,19109741775203183226652356906829799434),(68,8855369502767025381408),(69,113810056945694),(71,492767750384736262115044990740048287957020),(72,827030388608137522873677111307),(74,3991998104484624557561922432643043381241020488),(77,292764765259038737),(78,13208332681419567013961),(79,13892640832),(80,7637663695530825400353),(82,79724190687278),(84,87420906364974),(86,35394975372388326405099088443415281697),(87,87420771352609),(89,544997683828957216),(90,87420772081710),(92,981886984019648647),(94,5829819724262903169071),(95,355810211233259546),(96,7600707155339020124207),(97,1085497266796634158),(98,292766414526455825),(99,113811937017889),(100,436899197003243549),(101,12987016787981905813536),(102,72544182798098079943090208),(103,111234531356220838533414989),(105,544983388365463574),(109,8855274904082622922784),(112,132506923524303),(113,1058470167984726155),(114,72845455256526777952116872),(116,10200817688),(118,193520892248096),(121,1643868845209387080),(122,129207314407563),(123,8634058074994229567538),(124,8117405163128232140846),(125,91282754466637057448337422),(126,1080992567254663200),(127,103366643605651),(128,121510733349021),(130,72543149947058192094855198),(131,62129386946608),(132,65894463857650686101717139),(133,30510039908002542827154213493213548028575454150728),(135,986402128519020590),(136,2332742054721878693805620354924578),(137,72543149947058192161964062),(138,4381525416582241217224683948228744),(140,66194370739048437453832234),(141,13208949687213638598720),(142,7600896311471574360122),(143,11342766126),(144,129205167022126),(146,711652310518538270),(147,1085454931840057377),(154,11208286254),(156,10470228001),(158,7870367244415686452791706793541649),(159,96768433111086),(160,96768164479022),(161,132503030800430),(162,14315123814493904920648),(165,4868238866630797518229910208233504),(167,62265509529852373210103840),(168,1053936882281431087),(169,93469629595694),(171,416),(173,102815813951534),(174,97318255845422),(175,40047739999147849575922443076273291296),(177,97318121644078),(178,10469818401),(179,13892804747),(180,97866601668647),(186,97318256042030),(188,833263249386504239),(198,1585320401054597152),(199,1058437182568620078),(202,109412029908202684592807978),(204,5866722216860528787489),(205,10604478497),(206,8670987639222432776239),(207,8633918497493259206703),(210,13577312604388260847633),(211,711649014735487009),(212,720663361822449710),(213,1585320401323098144),(214,16174653486),(215,8080520668986196836505),(216,1085470326144426030),(218,765704855117422638),(220,792727003308638254),(222,71032730812578761746235438),(223,1058448727910498350),(224,86446867058562757462065183),(225,1288047087694594062),(226,463043076006700339415737376918),(227,932332544376094766),(228,5866762749257175728218),(229,1693419987324829752),(230,48060446690969484299477039),(236,5313094674530464817184),(238,896334784510454822244691959855),(239,113809252499520),(240,1085497264380895278),(241,6678442016945168629896),(242,1053944571681431595),(245,11806461178467112427545),(246,8855148768106536886305),(248,96767157788718),(250,103908211294240),(251,594274089346003109689253003311),(253,9664512033),(258,36574175444396339576037408),(259,106393072693605826090950688),(261,102816351092904),(262,11142914320168420458531),(264,8080516174183534911534),(265,8707921672960638025775),(266,8670987648568348958766),(267,94018043199622),(268,58830449360938),(269,8670811979043004538926),(270,1085496717980680239),(271,132502561038382),(272,98967590625448),(273,99515601338502),(277,986376289995808814),(278,8855274856800871374880),(279,846779544618713134),(280,932347938612379694),(282,70729060223373990318620719),(284,57128644874311000893997103),(286,8670811972445465002030),(287,24832065637),(288,1058442679187234862),(289,8670951612624504348718),(290,132505044361416),(291,716158662817661048),(292,8634058125023820988550),(293,1053956123802296367),(294,1657386792527724592),(295,96767426256942),(297,432),(299,842266599142391854),(300,102815612747915),(301,10551947481160811274251),(302,1630431714076123171),(304,1058448728715903022),(305,132506923434153),(306,129207784284206),(307,8634058124470977789978),(308,1053945127477862447),(310,264949393471234821048244518918),(311,8633923006042299793455),(315,1062978719843835950),(316,17531121683048928624328710),(317,1058470171138678830),(318,13577312604388730609711),(319,102815948431406),(320,8634062628076712517679),(321,986391133402751022),(322,98967926169768),(323,1585320401323032608),(324,8080525187430506258478),(325,8892172915076022714414),(326,1062978719373680686),(327,1058449279075737739),(328,544997684231667760),(329,716156463458951214),(331,1053944578930204810),(332,1441187618913452064),(335,8855085709465080946720),(336,5829828732562004361246),(337,17594266599438),(338,3166841946426044148029137236295895989476368410),(339,32946032782360415232712738),(340,4021867640762111950909),(341,13872496542212319518776),(343,53332488683552),(344,435807185773817442327222870062),(345,463918595677175822),(346,5534662808035803062311),(347,413),(348,420),(349,15704891488),(350,424),(351,123314123386406114666217497),(352,747786512751717585174860644366),(357,481935743771099215),(361,6641625090540632915998),(363,842267148361449518),(364,17594266632214),(365,792727004046802990),(366,716158662482157614),(367,4243215057748501389391),(368,927828944950026287),(369,100949106358957873603944487),(372,114363102224523),(374,292759817054060569),(378,11806208973589042167833),(379,19647258394225192691040270),(380,53332220182560),(381,11142342363015744405542),(383,517972787932479526),(384,132503030833198),(385,1085458779393286190),(386,720663361621123118),(387,129206509101195),(390,63779392733266),(391,53332488618016),(393,128650578780224),(394,409871001766641678),(399,102815746965655),(400,203417369485362),(402,4464548963384440586272),(403,517972787932512298),(404,102266662445202),(405,26391433527334),(406,87421711761561),(407,10470162465),(408,1058466322848104594),(410,10604445729),(412,102815747072154),(413,1080992561147805795),(414,25233760344),(415,132506923581613),(416,932332544376094855),(417,6862891440529069260833),(418,109415830383344830013825059),(420,7464753769368126177029977337618449),(421,355810211233259542),(422,129754989961387),(425,32989308600346),(426,72844274430684240670031904),(436,12986944727088460570656),(437,8782530966035846037480816169443342),(444,6491148549689161584471945764929562),(447,517964540790104090),(451,35737886392352),(461,11806208973589243494429),(462,463919145969901590),(465,8892389092256384262289),(468,436892599731879950),(472,409845160357371918),(474,12987052816778924843040),(475,66194370657973198062354454),(476,711621519830368278),(477,128649840558118),(478,164715775270654772721044123430213499748383),(479,108203325485551235583762470),(480,8670816494188309463174),(481,65894057930196371574030368),(484,10201727009),(489,1058466322848104590),(490,1085496717980942542),(494,35738154893344),(499,299615645461887276137289482254),(503,1058466323519627468),(504,113260301500449),(506,842267699728154759),(510,481917599077490714),(512,132506923524313),(515,128649974259743),(519,517972785986273322),(520,481918149437284378),(522,119857371365409),(526,16617317568851475312581878785771823133),(527,13355924648407215857675),(528,87421711687744),(533,544988887064903712),(538,4464404825654161514513),(540,113259361976353),(546,8043708244529739661342),(549,716157013214765191),(553,13577312597789983121425),(554,1062969922207260827),(555,932332544107634721),(556,1058448727105191982),(557,8043483031011387375648),(561,25993159608410576154345478),(566,4464548962834684772384),(568,517973337956999210),(570,1062969922207318171),(572,544988887400054809),(579,19109741775214669350266416369177460767),(585,1085462629361762350),(587,1080992566047350956),(590,20106906160968600222581326019588997126),(593,72543592885088743304986653),(595,517963990832963606),(598,102263574962234),(600,16107225200),(601,80273610948729),(605,102265050841121),(606,9664659489),(607,8634058124474198786095),(611,7600495455366315360288),(612,12986944724889504055321),(616,1080925487582421009),(617,16107331696),(618,10604036129),(620,12550643859),(622,856720401243314251467718402135),(627,1841990940500246534),(632,1824012830304206920),(633,123314898163171308555829320),(634,87971601793171),(635,5387070839943407607833),(636,1540279456911474758),(637,1747451636638908488),(643,1837523629186318408),(644,1751918947952836614),(649,247607654672743911656362598414),(650,1058448728111824942),(654,255045873156951779398740230154),(661,15052993577442286829597),(665,1080977166776803392),(666,711652308370792478),(683,16175030477),(686,14698537099),(687,247613398103517339262421909510),(688,60149737269758787654810196241998233606),(689,11142189240628413808657),(690,517972787999858726),(691,8855364983771751915550),(693,11806461178465904492561),(696,100949106358957323512569887),(702,8633913948806540812302),(703,8633913987295756763182),(704,1085460979356147758),(705,111228776008101936975634479),(706,132503030603822),(708,194620672491619),(709,279804674422274725315143262222),(719,131950657454192),(720,4421921855087796122036992874258511),(721,108207716220493082955276318),(724,8855364952985426395168),(732,166029410197518),(733,113260167282721),(734,119852807495711),(735,15053083657681976754216),(736,1080949679992578107),(739,113254932422687),(747,202317723639856),(758,837753097937174585),(759,12765628834750780792858),(760,15772115117),(762,16175038669),(764,62263849106695362365882399),(765,1657386792058101839),(768,279804674938864631319263182879),(772,856720401243228678676013572122),(794,1085487920142844085),(795,111829881547431942942285874),(804,1085489020929548464),(809,120410080764061),(812,544997684231733304),(814,1441187618913386528),(815,508960090113040416),(819,113813010628742),(822,14315123789751604543522),(825,15089887040847405711394),(828,3514655),(829,3547451),(830,986391134678106271),(831,8892141388778314014750),(835,3514641),(836,8634058098081557733406),(840,65289410557456870878118033),(842,981870487184056384),(845,3514653),(848,594273484144939775810951569440),(858,3186983),(859,120410617389210),(862,1630433364417462346),(864,3481903),(865,2744623),(866,3547439),(877,227),(886,3547457),(901,3481935),(902,3514703),(909,4427475311459307946008),(912,3514711),(914,24181431311148993462222862),(916,3514715),(920,34155991763778151360233489),(924,544988887132012576),(925,544988887400448032),(926,1080944184179867760),(931,3449191),(932,8080520683829737906310),(934,87971601719431),(936,1085481323139809415),(938,16174776493),(946,3481963),(947,986376289995956359),(949,3449203),(953,80273610948728),(958,1062970472500002995),(959,113810125045895),(1024,936862535235256395),(1042,837749804301860922),(1066,87971601784974),(1070,1072104436920664117441204715567),(1074,436884901942657053),(1075,13429720619805338624043),(1081,508942496047685664),(1105,120409073770635),(1177,7584161888),(1180,124807254859944),(1196,12323479003402921959438),(1202,3481959),(1211,3547423),(1215,12987052816778052313120),(1216,8855419025868775497821),(1227,11142315338119512449038),(1230,120410483581133),(1236,12618036865563303231567),(1238,7490080713748104462364),(1239,132506923581642),(1241,102816283861146),(1242,87971601793177),(1244,80273610948694),(1247,3514721),(1252,80273610948704),(1253,6862904954082770862138),(1280,1053962164874248206),(1282,842260551895662682),(1285,128650645602354),(1287,13651644576718465384498),(1290,128650578780256),(1302,8993382464),(1304,8633787858466026315806),(1307,981870487116439579),(1309,648571127261962287),(1327,12765664862997775466522),(1333,1053908291220725859),(1335,986375739971518560),(1341,932333094467453063),(1342,129207784136843),(1344,8892393606303452627088),(1345,129207784038539),(1346,702614322790506555),(1349,132506923581610),(1354,8634067138824709456076),(1356,916146359274931756155043266610),(1359,1747458235386396716),(1364,3416427),(1369,104576031436796394391986205),(1370,12482977850),(1373,648584321401495599),(1377,5866758253904959512715),(1380,12765664863547799822362),(1388,11806753962473153822752),(1390,114363102478471),(1392,114363102478536),(1393,13208413754460270772294),(1400,428),(1401,1630361895557636173),(1403,7600743172037384085561),(1409,10551893412126692425745),(1419,35738154827808),(1424,704545),(1434,120409074057373),(1438,1639371844329545772),(1440,131955220938833),(1441,122105197422654854925770786),(1444,508942495779250208),(1452,130305953980587),(1461,8634062628074497917066),(1462,8634067138824843673804),(1475,292766414593589277),(1476,292766414593564689),(1477,102264782405665),(1483,886401642377635721902182555727),(1489,1053929182008328222),(1492,120409073991837),(1505,120960977551507),(1528,98416425255046),(1534,7711671320714378879023),(1537,97867877523591),(1539,1058470171944542378),(1545,87421711704209),(1547,120410080534685),(1549,132506990543048),(1551,10604183585),(1556,8855364983772758269967),(1557,87421711687815),(1558,927828394320977935),(1559,12322888959833724805134),(1562,10604380193),(1569,927828388952268815),(1574,986376289995923603),(1580,87421443252359),(1581,15839232180),(1582,1080992566047310001),(1586,842260551761551502),(1587,6510288960),(1588,842260551895662656),(1589,986399381686542483),(1592,108207494913583755475763279),(1599,716157561896435770),(1601,725166959234351120),(1621,1053944575104409658),(1629,94018915721354),(1631,990912328639144093),(1632,13355929156955920621615),(1635,1245273),(1636,10201276503),(1643,711635268088307742),(1644,86867928883230),(1653,100949106403997718168330257),(1658,13208386729564038815782),(1670,87971601817747),(1679,1085481323139948679),(1686,131951059410991),(1695,98967590600824),(1698,87421510377614),(1699,12618554794364461842454),(1725,102816485359770),(1731,927840490828922958),(1734,981897975645864011),(1738,8043483057952845250653),(1739,98967590600800),(1745,1085481323140030609),(1762,11806461196059701379097),(1767,7969754632302258978961),(1769,648574427944591439),(1774,50180425894263872336332128754988285986),(1786,87421711687819),(1822,103916399558752),(1830,132505916629165),(1833,927820692370874383),(1859,842259452384034912),(1872,109411734719758510718410799),(1884,113810192195719),(1891,1053944575439527979),(1903,837753100084912186),(1910,129207784562827),(1924,102816350814342),(1926,120407261962387),(1928,927820696128970767),(1929,932332544376094859),(1937,16107044953),(1955,842260551761551505),(1969,716157013214765195),(1974,846779544618745990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8b42f68c5901b5 0x2d240b482fa8177 0x2740798b3c81a3 0x244419d847100ce) (w 0xff41ca831701a2 0x111c05d827306f6 0x14341da842b067a 0x14c066808500d2)) (q (w 0xadc3ba8af1137e 0x1d1c129867b0d8a 0x53405b804f0572 0x22404f81330682) (w 0xc5c0684067806e 0x247c763891b07fa 0x53404f80671112 0x1b1404481330682))) (q (q (w 0xdc029804f04a6 0x2ac07d4037804e 0x10401b40678102 0x2264e5834280d3) (w 0xf244e48df50fd9 0x2242088397013b 0x21540e88131029a 0x17447981d703a6)) (q (w 0x13c00c808b00d2 0x1f8a044c053006e 0x1e6c41281ef1a1a 0x22405580b100ce) (w 0x1b140eb805d11e6 0x14c01b808b04a6 0x3ae4034804f0032 0x6401b81d70116)))) (q (q (q (w 0x14e36d821c806f 0x306a033c037009e 0x2b7420985d30bc2 0x214215848100d3) (w 0x40ab8aa90ea2 0x9cc40e8037101e 0x200c0278067102e 0x29c16040898032)) (q (w 0x403380890102 0x207412986c5101e 0x6aa044c019009e 0x15240ac80c9054a) (w 0x1a6c1cb88650736 0xadc3718af1137e 0x29e5168892813f 0x1fea05dc4ad1111))) (q (q (w 0x21444758247013e 0x27e000804d1216 0x2040558abb132d 0x15740e487731a8a) (w 0x404f891b0a46 0x9a064c2530d8a 0x9cc3338413064e 0x2ec06488f311e2)) (q (w 0x13c04480a700ce 0x35e51d857c819b 0x3b1c3da82ef0599 0x20405580d681b3) (w 0x22405d80c9019a 0x2ee0278067014e 0xbbc5c481fd0ff5 0x10ac26487b50fb2))))) (q (q (q (q (w 0x2bc44df8481094a 0x8c65586bc8193 0x220c57889bf004e 0x10ac2408add0826) (w 0x2dc43d8889010a 0x19c0ab8aa90112 0x26b2011c0370176 0x9c291817103ba)) (q (w 0x2aa468f846100b6 0xde41cb8add02ae 0x534129867b006a 0x13e415b86e30682) (w 0x32423e83d90a1a 0x1c00281df0046 0xdc0998a7b010a 0x1c8404480bb016e))) (q (q (w 0x16e027806715e2 0x16c76380691235 0x4cc53d8d1f0192 0xdc04481df010a) (w 0x2aa405d8007000a 0x8c027806702ae 0xe54043832a80b7 0x9cc1fe808306be)) (q (w 0x1e9c06b81d9162e 0x2ff407688f311da 0xd040a68481094a 0xdc04481df0266) (w 0x26fc05d8007000a 0x8c027806715e2 0x2a141bc404f80b6 0x11f421e803502e2)))) (q (q (q (w 0x9c122804f15ba 0x4cc1a0814d1a3e 0xdc04480b703be 0x1b8c05d8007000a) (w 0x19c129867b056e 0x16c47c805b0046 0x1fea01ac0c70047 0x7cc25e87731826)) (q (w 0x115a01bca2d0002 0x75c75c89c90262 0x59c0e8404f806e 0x13e75c804f0162) (w 0x8e01181d7006a 0x9f4083844910cd 0x1d742c486230c76 0x377433983710e86))) (q (q (w 0xd8c3b086c50ed6 0x94c15c8393072a 0xbc44398b49056e 0x16e123832c806b) (w 0x2e2c25d89cb0659 0x1a62ae859e80cf 0x13a041c39105ed 0x414042404f83ae)) (q (w 0x21e0118019101e 0x2264468c670cbd 0x2bda05bc023113a 0x1745a0865918b2) (w 0x2324263850d1182 0x21c05b80850046 0x6941548b168177 0x4b414987b505fa)))))) (q (q (q (q (q (w 0x10ac66385050a16 0x81c05d848b0cbe 0x8c15b87350ec2 0x172404380b7010a) (w 0x4d405a857e818f 0x1f52064c05d000a 0x52c5a0836518b2 0xc40c7873d0856)) (q (w 0x324063891f09a6 0x2dc0438023010a 0x31e0968292816f 0x33243e683650395) (w 0x114c49987a7018e 0x22ec44980c791f2 0x21415b87750ec2 0x8c04388f50193))) (q (q (w 0x8c04440b7816e 0x143c1ca871a8113 0x41c12a8333156a 0x2d24439865f040a) (w 0xbc404280bb0916 0x1f52044c0b70112 0x30ac62c85c11b8a 0x10ac5a0805d113a)) (q (w 0x247c15b86e3010a 0x2240118087110a 0x217401780348113 0xd943e6812d03fa) (w 0x94c178883911da 0x1fb415b87611692 0x23d447c8873072e 0x2dc044887b1126)))) (q (q (q (w 0x3d8a01ac027010e 0x8c06440878306 0x2de09983048113 0xac401f829705b5) (w 0x1415082d30062 0x4bc01d81e3000e 0x159c02e81ed03ae 0x203c19a819b186a)) (q (w 0x20740118805006a 0xab41a6403f8032 0x160c2f085db0426 0x23e436d82b70ec2) (w 0x174044802311e2 0xd401f81d70e9a 0x2bc0e683e68177 0xcb442a816d0102))) (q (q (w 0x12f40fd8b411a1a 0x8c21c832f0792 0x32601a8b2103ae 0x45c09680d301d1) (w 0x94c1ef82f110ba 0x22ec47c88f10112 0x174033807b1126 0x75c064874d0176)) (q (w 0xd4011803f1642 0x75c3a684b0807f 0x19e01a80191032 0x227403384d10f61) (w 0x27201ac03f006a 0xc4181403f83f2 0x22666c82f880cf 0x300c00480e50902))))) (q (q (q (q (w 0x78c0038329006a 0x203c000803b025e 0xd52004c019103a 0xe1c172880f024a) (w 0xd44028535103a 0x260048019013b 0x6400482030139 0x64044880e8013)) (q (w 0x8c404880f091a 0x6400480898f26 0x19e03380008013 0x2074044809d901e) (w 0x13ca044c019006a 0x14ac39d82af0906 0xb9c339880f12fe 0x2c5c4df835f06c6))) (q (q (w 0x1ff440e8af107ba 0x200c40283971022 0x1f6c01180191012 0x2600c80890012) (w 0x207401a809d1869 0xd4a044c0090032 0xb3415983b300b2 0x1a3400182710126)) (q (w 0x1b144d480ef0246 0x2bc4129839d0e42 0x428680131642 0x1ff4401881d101e) (w 0x2c840118809100a 0x6440a80890012 0xe0048335026e 0x85c0ea817f07a9)))) (q (q (q (w 0x1b6c01182411976 0x2a40a081350b02 0x2601a85850006 0xa5c127835703a9) (w 0x6601a8141035a 0x6202cc09f1459 0x160405485850012 0x752004c0350006)) (q (w 0x32ec0a1800d08aa 0x2a2c146807702ba 0x6b42f583d5135e 0x3601a80030046) (w 0x6a468684b3048d 0x4b416e81fd065a 0x23242468c828033 0x73c0ea80b50002))) (q (q (w 0x65c0c683b7022e 0x1de15b873502e2 0x3600486db0019 0x1ebc044c48d0855) (w 0xed2049c91b1186 0xd4450806b0066 0xd6c2a180f88067 0x1cd423683b50002)) (q (w 0xb8c17f409d856e 0x1ed41ef8865091a 0x222446489150ff6 0x1cd40498033013a) (w 0x8c15e870b056e 0x4f435a801e8067 0x23cc3d3839706c6 0x23e43f688f115b2))))))) (q (q (q (q (q (q (w 0x23b441c88931176 0x6dc042803310f6 0xaf44b282b70dc6 0x12200cc0190046) (w 0x43b9401f862e 0x2dc1158f0d0067 0x12601180770412 0x1f340af81eb0fd9)) (q (w 0x12443d889311f2 0xd42ab8085198e 0x6401182b70dc6 0x1260018009001a) (w 0x4d405a829702a5 0x16408e4077800a 0x17840f040598046 0x9ac2e782e5027e))) (q (q (w 0xd940ca841b070e 0x28543e688dd11e6 0x224c45d88f911e2 0x64024807700b2) (w 0xc0048035035a 0x3401182bd0eca 0x361af82a68013 0x31640438c4d0065)) (q (w 0xd200cc12d0402 0x24019c6db043a 0x152c18e855e8093 0x25fc23c841f15e6) (w 0xc4c3f2889b07fa 0x209c44a888d0f86 0x1d9457889bf10e2 0x1f4a02cc023057a)))) (q (q (q (w 0x1de44187f503d6 0x21e2f68edf0649 0xe5c3db82ed011d 0xff42088319072a) (w 0x53402c8077010e 0x4c0998c2b0896 0x1b8c01a85fd0002 0x16615e8765056e)) (q (w 0x1f420b82a70cb9 0x11c417682f50baa 0x1f6448d8ec70b0e 0x228442888c9122a) (w 0x17f402c88891216 0x1d9415b86e3006a 0x6600c8023057a 0x1fb456c800d170d))) (q (q (w 0x224c41c887b182e 0x9cc2ea8413082e 0x23e450a88f31982 0xadc371887b1176) (w 0x16601182bd0eca 0x11c417285e11501 0x394c0f2889b132e 0x8c01a88711132)) (q (w 0x1ce41af801680ef 0x26c2b58563059e 0x1e6c04682ef091a 0x1a1c011887d10ea) (w 0x1b1415b86e315e2 0x3143fa401784a6 0x3143f3407d8f5e 0xd6c00f40878f42))))) (q (q (q (q (w 0x161c1cb839b06ee 0x21c2b187ad0f22 0xadc371807d04e6 0x2594129867b0d8a) (w 0x5a00fc023057a 0x1dc00f811d026e 0x14099843b182e 0x8c12986c50002)) (q (w 0xd42ab80590032 0x228478880d8802f 0x6400b801f8046 0x12412986c500b2) (w 0x246a00bc0030012 0xd410e800109ba 0x2bc439480850db6 0x23ca00cc0b90046))) (q (q (w 0x23740298a151d42 0x1d9401a887b1176 0x12fa024c023057a 0x168444040538046) (w 0xd5202cc02310ea 0x217420882e5075e 0xd419681fd029a 0x1e8203bc13304a6)) (q (w 0x374a03ec7c7086a 0x1dc03e40878b42 0xf0c0298059010e 0x24c000850d0856) (w 0x12400c8033003e 0x5c04282530d8a 0x2600180230012 0x66200bc4f11685)))) (q (q (q (w 0xc05b8d0d008e 0x49c01a401983ae 0x6600480190006 0x2c844498ceb1131) (w 0x10843ce8023111a 0x640018af10e1a 0xfc074401f8012 0x75c3b38171065a)) (q (w 0x14340434033832e 0xacc209819d01ae 0x28c21c81fb185e 0x21540b680810966) (w 0xcc59081d7065a 0x2bc4386802305c2 0x37d427b40338db6 0x75c1e480e90e9a))) (q (q (w 0x16c05184bc806b 0xd401981d710aa 0x64001802305c2 0x1ea00fc01f0012) (w 0x29bc3048413033a 0x1b6c0b280010566 0x1d3401185bb1642 0x18c040814d065e)) (q (w 0x75c09c89b510aa 0x2bc4394803711f2 0x1d344da885500c6 0x75c001832f0272) (w 0x9c00f80190012 0x1cc2004c36f0007 0x30d43ce82e518ce 0x174018821b027e)))))) (q (q (q (q (q (w 0x228444988990b5e 0x660018121002a 0x5ec172819b162d 0xe241c783910512) (w 0x2d0200fc0030242 0x1d84105824d02c6 0xb9400a82b7003e 0x178409f84310006)) (q (w 0x9dc10a85df04ca 0xc00c81210db6 0x1ac04a82f88033 0xf6406784770902) (w 0x46c05985af0826 0x224c44c8313081e 0x226c4508895113a 0x1d944b282b70ec2))) (q (q (w 0x1df200fc461057a 0x2cd42ad86b716b2 0xc0bd83a70ca6 0xc619180028047) (w 0xa019c3a10005 0x4840014037873e 0x11e0c48002807f 0xa024c1870005)) (q (w 0x614001405382f6 0x16e0c0800280b3 0xa031c3850005 0x5dc001406b8702) (w 0x1f60b7800280ef 0xa042c17d0005 0xe24001408782e6 0x23e1c68002811b)))) (q (q (q (w 0xa04ac38b0005 0xe3c001409b874e 0x27e13f8002813b 0xa054c15b0005) (w 0xe0c00140b9874a 0x31650280028177 0x9e2064c19f0005 0x2463f40cd8012)) (q (w 0x34e6348002819f 0xa06bcc650005 0x17c400140d9837a 0x3760df800281b7) (w 0xa072ccbf0005 0x82c00140e79752 0x3b607f800281d3 0xa077cc6b0005))) (q (q (w 0x84400140f19af6 0x3e671e800281e7 0xa07dc3a30005 0x228c00140ff9d0e) (w 0x41612c80028207 0xa083c22f0005 0x8e4001411b846a 0x48611e8002823b)) (q (w 0xa091cf470005 0x90c00141259eda 0x4ae1308002824f 0xa09bc31f0005) (w 0x9bc001413b84d2 0x5600a8002827b 0xa0a3c5150005 0xce400141498502))))) (q (q (q (q (w 0x56614780028297 0xa0adcb350005 0xa0c001415d9272 0x58e145800282bf) (w 0xa0b2c1c50005 0xa400141699c9a 0x5ae0d880028053 0xa0b6c2570005)) (q (w 0x8c4001406f80de 0x5c633e800282df 0xa0b9c7490005 0x854001417785ae) (w 0x5f6784800282f7 0xa0bfc4590005 0xfd400141818782 0x61626c80028307))) (q (q (w 0xa004c0090ac1 0x2c5c29940039366 0x179414d829d049a 0x33606682b70ec2) (w 0x15041ad801106b1 0x8cc1c8841307ba 0x28541dd80950432 0x5f402488f31266)) (q (w 0x7c014817700ba 0x2a41358015004e 0x1c0548b6a803f 0x125c1ac418780ba) (w 0xb6466381128313 0x2ec0c48117025e 0x27c0c3814d00c6 0x2332089c05d026a)))) (q (q (q (w 0x23cc4788187972e 0x22ec01382bd12ca 0x6400f811311f2 0x12404e401f802a) (w 0x5bc014817d0966 0x2d0417c41138aba 0x17460181b5198e 0x62405c81828313)) (q (w 0xb6a05cc05d011a 0x53c405418998ba 0x20405281c31682 0x1ac0c4825312ee) (w 0x2e40188b6b029a 0x1740028007026a 0x22ec0c388f280d7 0x259403588f911e2))) (q (q (w 0x44c0138015057a 0x66a00fc019003e 0x9ac089406b82b6 0x161c5cb811907e2) (w 0x307c0358317004e 0x66c029807b002a 0x135459082bd12ca 0x14fa00cc019003e)) (q (w 0x88421d81430c92 0x2a401f80330aae 0x1784061879c803f 0x201444685d11606) (w 0xfc13583131136 0x1ae53589148067 0x5ea052c15d1515 0xfc09581630db6)))))))) (q (q (q (q (q (q (q (w 0x3a4052808c8173 0x87c05c80f30602 0xc9c47940a5807e 0x2f0c000841311e2) (w 0x50c0a0864900de 0x294078800f023e 0x9ac083817d004e 0xa40898217013e)) (q (w 0x2daa04fc0190aba 0x2a400f843b01de 0x52c09f40b98aae 0x2e605281ad0172) (w 0x3a404e801f0129 0x7e05c83010286 0x44a04fc019013e 0x201205cc029042e))) (q (q (w 0x70c407880b08da 0xd64040806f06b6 0x5dc09a81f10282 0x66c0a681b900c6) (w 0x124129897700a6 0x17c1dc4063813e 0xd6408b812f05b2 0xcc5b6838706b6)) (q (w 0xa140bb8635079a 0x66c0a680bb02ea 0x1d94129897700a6 0x11c02480b9057a) (w 0x3a417280a5013e 0x155c03181430602 0x12cc3b940338032 0x17c019818280bf)))) (q (q (q (w 0xc0404f80470092 0x9c00c80630286 0x1fec2a4841c8033 0x214448583910136) (w 0x11e2fd88bc8067 0x1f9a031ca7d01b1 0x2204fc4a30cbe 0xc5c00140a580f2)) (q (w 0xa4000816e8007 0x18c002804c8173 0x30e01f80b901b2 0x3e41d88081028d) (w 0x3fc046819b0fda 0xa413d812102fa 0x237440786db007e 0x2a0c0bf403f8032))) (q (q (w 0x30c01f80d900c6 0x92201fc0190db6 0x2e400080a900de 0xec43f640638052) (w 0x12cc12481850102 0x27205cc8dd0052 0xc5c05c80a902ce 0xae43b588cd0c6e)) (q (w 0x2a647988dd11e2 0x66c31b80ff0005 0x23cc47c80a91642 0x18c40788f111ba) (w 0xfc01482b90ed6 0x31c445c40a98032 0x2e600a82bd12ca 0x223445b80510779))))) (q (q (q (q (w 0x24403c80cc80a3 0xd14028841b032a 0x2bc4386825312ee 0x5402382bd0eca) (w 0x17400982b70ec2 0x122c286810a80a3 0x23042d4841b0196 0x1c3439a80b300a2)) (q (w 0x1d8400a804715e2 0x2440524051856e 0x144464806b0836 0x2bc4386825312ee) (w 0x4c00a82bd0eca 0x202a028c0b900ba 0x205440e8809172e 0xaf44b280fd00a2))) (q (q (w 0x2e5c60f4051802a 0x2c8403d84d507e2 0xaf44b2801500a2 0x1ae04988d480a3) (w 0x22e43d280891195 0x22dc28683bc80f7 0xb2a044c82d111a 0x14242838145096a)) (q (w 0x96c4bf807909ce 0x22420d825d06d2 0x25dc11f806b00f6 0x1d9415b873504a6) (w 0x1ee15c876b057a 0x4c03d8cd70889 0x88a03dc00100ce 0x34fc09a8077010e)))) (q (q (q (w 0x87c0a9816d0926 0x654559826b0ff6 0x245447588c91236 0x2bc4394881d00de) (w 0x1ea037c2bd0eca 0x1440378067186a 0x146054803f0032 0x2404b83e30629)) (q (w 0x1d4590807904b6 0x23e450a8d8d1176 0x23b441c88dd11e6 0x1d94028880f11e2) (w 0x2a412982bd12ee 0x260138019007e 0x17ba00cc54906fd 0x1dd4063403f8a92))) (q (q (w 0xadc44988cd0ec2 0x7c00a805d1176 0x240af8059021e 0x1b6c0618062803f) (w 0x4b466384a680a3 0x233406781c7022e 0xa4013805111ba 0x4cc05a81d480a3)) (q (w 0xfc3f44063809a 0xfe46a88cb116e 0x6645c80190fcd 0x504104814302c9) (w 0x540b5830302a6 0xfc22d80190916 0x9c06e8af10e52 0x4cc05a8135016e)))))) (q (q (q (q (q (w 0x1f402d808500be 0x560288063029a 0xb7c2d286390619 0x9c2c389650972) (w 0xf7c46e88f3057a 0x49c031c8cd11e2 0x14400a88f91176 0x4e200ac009003e)) (q (w 0x34c098801f806a 0x2dc0e9885503a2 0x2400a81d7015e 0x5601180e68013) (w 0x2b22011ca011119 0x1f40a680c51b2a 0x1e9201ac08500b6 0x14624687cb18b2))) (q (q (w 0x23a033c0351371 0x14c0cd406f84d6 0xcd404d81ae80a7 0xa6203bc1d70336) (w 0x316c1c88b17001a 0x11c410c85e10886 0x6a006c2b70dc6 0x2a7a00dc2c90586)) (q (w 0x86411b84430a12 0xaf436082d108e2 0x94427385be80f3 0x1594167802107ee) (w 0x200410c407b85fe 0xa4416483d90902 0xaf44b283bf15c6 0x1b0416640878102)))) (q (q (q (w 0x2ec23a4089857a 0xf5454585eb135e 0x24e08882fe8123 0x25e107820d104d) (w 0xbe460802f1191 0x58427382bf08c5 0x10c44740a581d6 0x22744468c431126)) (q (w 0xd7c1cc82988087 0x175c300802e8153 0x1d845a4887305e2 0x121c488402f856e) (w 0x231447a88d71e46 0x1b1404b802f1206 0x172400482530086 0x202466c865e805f))) (q (q (w 0xbc407802f1032 0xec15a85a4805f 0x161c1df85af025e 0x23243508081185a) (w 0x25c300858b1182 0x1d843a3804700ba 0xadc15c85f90d8a 0x2402180fd04a6)) (q (w 0x145c155403b805e 0x142433684fb06be 0xcec02e80570026 0xb9c17580eb12fe) (w 0xa8c05f89bf0eea 0x2bc415b85130752 0x227447a8917123e 0x240c4248c29118a))))) (q (q (q (q (w 0xee01780090076 0xae43a385a31015 0xec40b88150b0e 0xb0c03d402f805e) (w 0x3ac2c3805700f2 0xee12986c50b72 0xb942b886c30599 0x104c1358071111e)) (q (w 0x26bc545809107aa 0x282a021c88d0012 0x142418b84fb0c56 0x25fc00280130192) (w 0x22544138a2d0752 0x224c57889bf1142 0x2fc02b814d01d6 0x10c44d83130696))) (q (q (w 0x226444680090db6 0x10e004802f1886 0xe4413180e90129 0xb9439282f70902) (w 0x244038841304d6 0xcfc00489af1516 0x18ac00b404787aa 0x26402340178c5a)) (q (w 0x3c203dc0090db6 0x2ce6c380af81d2 0xc2c62d8c2d0105 0x9ac17280b3044e) (w 0x2442f583d500e2 0xbc19f807b1516 0x1ee02180090db6 0x24541b582e70075)))) (q (q (q (w 0x2fc1a5890b1236 0x94c36280990b72 0x2ce0028b6a8077 0x2fc0a6813b0002) (w 0x9b41f182fe816b 0xb9c17580790a3a 0x1fb41b580570152 0x23b447988f1142a)) (q (w 0x16e43768015016a 0x3ac12986c50132 0x2a601d834b017e 0x3dc0528a9911c5) (w 0xc5c190836b002e 0x25fc00280130192 0x2bc44df80010752 0x16e41a582b90ed6))) (q (q (w 0x53412986c50132 0x1bc0ca40a5817e 0x23c451b88dd0136 0x2aa405480a511e6) (w 0xec05f814d02ae 0x9b201dc0090bfa 0xc5c01086230c5a 0x9ac161809d05fe)) (q (w 0x15c17382eb00f2 0x70c1b5814d01d6 0x2bc433c82530546 0x862c382b90ed6) (w 0x15e16282c70125 0x3431d801b19e9 0x4f418b80310c46 0x2c5c1c383910eaa))))))) (q (q (q (q (q (q (w 0x230c2c3802100ae 0x230445e882d1192 0xae43a3876b0076 0xbc2fe807b04a6) (w 0x19fa00dc0430012 0x1c4616830b015e 0x201404883d5008e 0xcfc004801b1012)) (q (w 0xaba01dc02f0db6 0x2a542a1880f19b2 0x2054518830d095e 0x25fc1d480168087) (w 0x201440887fd101e 0x202457889bf103a 0xec01785570086 0x203a00bc0090036))) (q (q (w 0x18f43278543055e 0x5c58b83870722 0x20142ab80430c52 0xbc01d801b103a) (w 0x1a24159880a802f 0x2054404803b002e 0xb2467a40178036 0xc45d1800d0c76)) (q (w 0xe443aa813d062e 0x5c02b8b17070e 0x201440887fd005e 0x1d1c5188817103a) (w 0x2054004803b0572 0x9f4481400d8036 0x32200bc5910b26 0x242ae801b82fa)))) (q (q (q (w 0x23d400e88f8805f 0x7615b876111e2 0x9ac10b80ed01a1 0x244398391011a) (w 0x17444988f502fa 0x1b6c77682530d8a 0x17444940318052 0x162c17880868077)) (q (w 0x23d447988f9142a 0xadc3b0801711e2 0x1b1404b805d0076 0x34018800904a6) (w 0x3a018c00d0052 0x129408e8ae11b46 0x85c05e804901de 0x10c40e08c070cce))) (q (q (w 0x3bb4014833f0012 0x1fec0aa8a5e801f 0x297a01dc8db11d6 0x446e88cd146e) (w 0x104c10b81850076 0xa477689af1516 0x1b6c018800f0db6 0x3457887290cf2)) (q (w 0xbc024805e801f 0x1d5409e403b8aba 0x23ac31b8033062e 0x246c46d891511f2) (w 0x232019c2b90ed6 0x92c02b831703ea 0x233415d80210c6e 0x20e447888f311ba))))) (q (q (q (q (w 0x8fc2fe80330002 0xa405382b90ed6 0xc400780290076 0x152007c00d0012) (w 0x3c006881d0052 0x340298076801b 0x105403a8c1e801f 0x1dac11f84d507e2)) (q (w 0x1b142dc8b210572 0x171c04c800f04a6 0x2b2010c00d0012 0x12c07284c50022) (w 0x30d42ae81d70202 0x7da008c3350336 0x12040398105044a 0x7b40d380a101fe))) (q (q (w 0x18402081850002 0x30d401081d70012 0xc60068c1f0336 0xfbc094810d0d21) (w 0x267401783310022 0x307c00080ff094a 0x66c0188c35066a 0x46006802100c2)) (q (w 0x4346cb81091b9d 0x12cc0be80370252 0x1b6c77680fb0302 0x18da019c00101fe) (w 0x16f401984070006 0x307c00080ff0022 0x135403082b90ed6 0x84590819b066a)))) (q (q (q (w 0xe0068031186a 0x2074286800f0889 0x345908003101e 0xe001800d0116) (w 0x5c404a826b0105 0x3e032889c801b 0x26e2006c0810019 0x1ca401a401186fe)) (q (w 0xcbc09c8af118b2 0x86590805900fa 0x2c09180c101ad 0x1e9c0968ac28017) (w 0x23cc1b283490f9a 0x56402e88bb11f2 0x1b143b08391024a 0xadc5a488730e1a))) (q (q (w 0xc0048af104a6 0x32018c4b1014e 0x1a40be83d305e2 0x36004855d005e) (w 0x2443983910249 0x1204174808e805f 0x4b46638d4705f2 0xe440178f13022e)) (q (w 0x2457888730e42 0xc0538031001a 0xe44037400d8962 0x34b4040829f0112) (w 0x4cc0ea800f0896 0xc004800d000e 0x14cc34a830e801b 0x116c46d402f9126)))))) (q (q (q (q (q (w 0x331c62c8b41040a 0x182400e4031813e 0x25c00b8031119a 0xadc39486c50ec2) (w 0x5340048af104a6 0xbc02d808500be 0xc006805900fa 0x239c4c0849c802f)) (q (w 0x240c42488f5123e 0x1640a68017118a 0x21402f801300fa 0xa4001800d00b6) (w 0x3402d808500be 0x7c007400d8006 0x75c0e884f5136a 0x3600680030042))) (q (q (w 0x82411080d504c5 0x5c408e82ad03aa 0x13d409882e10016 0x2402f817d024a) (w 0x5e401c81148017 0x82436d85db02ca 0x100406d8071008a 0x3400480150bd6)) (q (w 0x940168003039e 0x1c099844b03aa 0x3400180f50016 0x2e36d83d4800f) (w 0x236a003c00d000e 0x23e2000c001076e 0x43e683dd06ca 0x45c0968cc7014e)))) (q (q (q (w 0x5cc1c8810303aa 0xc00481490236 0x2400381490166 0x3e03188f88003) (w 0x1e8a009c04d1176 0x12343d687a50c6e 0xae43b58a0f00d6 0x1dac5078959001e)) (q (w 0x20457882b90e1a 0x112c06481d5062e 0x2400980050266 0x600380010006) (w 0xc098830700bd 0x13451d80a6800b 0x38404e826b0112 0x7540be80810156))) (q (q (w 0xc00480051e26 0x46c0044005801a 0x4da003c0030262 0x1c058866700da) (w 0x1e00080050006 0x140038f130035 0x1dfc00080030012 0x32000c0030002)) (q (w 0xc00080590016 0x21402d8066800b 0x143c028400780b2 0x6ac01f837f0032) (w 0x26fc3948267050e 0xc2c06f400b95e2 0x15dc1e180a3007a 0x1ca401f845b0902))))) (q (q (q (w 0x1824466400f95e2 0x1fc007401391e6 0x5a40a881830bea 0x1c00585430026) (w 0x240028af10e52 0x1f402d814d001a 0x16001800100b2 0xa40628d950021)) (q (w 0x16403e8085000a 0xc000814d00b6 0x2fc465d809c8003 0x74401586db01c6) (w 0xc00081d7039e 0x5240818b6a800b 0x13d44da801e800f 0x20400280070046))) (q (w 0x75c001800903a2 0x400180210002 0x9c0018001009e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h31 h55 h59 h61 h91 h95 h96 h97 h112 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3963,(R u1 Z14 1),(R u1 Z14 1)⟩,Z808,(R u98 Z1826 98),Z2872⟩,⟨⟨Z300,(R Z4059 u115 115),Z300,Z300⟩,Z1052,Z2011,Z3372⟩,⟨⟨(R u65 Z447 65),Z4144,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1212,(R Z2196 u59 59),Z3661⟩,⟨Z658,Z1479,Z2458,Z3880⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3982,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z902 82),Z1872,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z330,(R (R Z4077 u96 96) u124 124),Z330,Z330⟩,(R u18 Z1083 18),Z2043,Z3463⟩,⟨⟨Z530,(R (R Z4165 u121 121) u124 124),Z530,Z530⟩,(R Z1259 u27 27),(R (R (R Z2270 u107 107) u112 112) u124 124),Z3722⟩,⟨Z700,(R u126 Z1533 126),Z2604,Z3906⟩⟩,⟨⟨⟨Z176,(R Z4005 u115 115),Z176,Z176⟩,(R u91 Z951 91),(R u34 Z1910 34),(R Z3092 u59 59)⟩,⟨⟨Z349,(R Z4108 u115 115),Z349,Z349⟩,Z1129,Z2086,Z3540⟩,⟨Z612,(R u82 Z1322 82),(R (R Z2328 u111 111) u125 125),Z3773⟩,⟨(R Z747 u31 31),(R u34 (R u1 Z1668 1) 34),Z2692,Z3924⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4025 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1008 82),Z1958,(R u63 Z3273 63)⟩,⟨⟨Z403,Z4126,Z403,Z403⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),Z3613⟩,⟨Z633,Z1411,(R Z2377 u112 112),Z3826⟩,⟨Z783,Z1764,Z2753,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3969,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z829 u96 96) u112 112),(R u98 Z1836 98),(R Z2881 u55 55)⟩,⟨⟨Z308,(R Z4063 u124 124),Z308,Z308⟩,Z1063,Z2017,Z3422⟩,⟨⟨Z455,(R Z4148 u121 121),Z455,Z455⟩,Z1224,Z2227,Z3683⟩,⟨Z664,(R (R Z1495 u95 95) u125 125),Z2511,Z3884⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3988 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z909 82),Z1880,Z2965⟩,⟨⟨Z334,(R Z4085 u112 112),Z334,Z334⟩,(R u18 Z1094 18),Z2056,Z3488⟩,⟨(R u91 Z541 91),(R Z1286 u121 121),Z2285,Z3739⟩,⟨Z716,(R u126 Z1545 126),(R (R Z2619 u55 55) u59 59),Z3910⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4009,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z972 18),(R u34 Z1917 34),(R u126 Z3223 126)⟩,⟨⟨Z369,(R Z4112 u124 124),Z369,Z369⟩,Z1141,(R (R Z2112 u97 97) u107 107),Z3559⟩,⟨Z616,(R u82 Z1332 82),Z2333,Z3789⟩,⟨Z752,(R u34 (R Z1729 u2 2) 34),Z2700,(R Z3929 u107 107)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4029,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1021,(R Z1979 u55 55),Z3319⟩,⟨⟨(R u1 Z411 1),(R Z4130 u121 121),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1186,(R u98 Z2157 98),Z3617⟩,⟨Z643,(R Z1418 u27 27),(R u63 Z2392 63),Z3835⟩,⟨Z787,Z1769,(R Z2779 u62 62),(R Z3950 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3973,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z838 1) 18),Z1850,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z315,(R Z4069 u96 96),Z315,Z315⟩,Z1070,Z2025,Z3437⟩,⟨⟨Z497,(R Z4154 u115 115),Z497,Z497⟩,(R Z1232 u96 96),Z2231,Z3691⟩,⟨Z668,Z1500,(R u34 (R u18 Z2557 18) 34),Z3896⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3995 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R Z916 u66 66) 82),Z1892,(R Z2990 u62 62)⟩,⟨⟨Z341,Z4095,Z341,Z341⟩,(R u82 Z1109 82),Z2065,Z3495⟩,⟨(R u91 Z550 91),(R u18 Z1297 18),(R Z2302 u61 61),Z3747⟩,⟨Z721,Z1618,Z2653,Z3914⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4013 u124 124),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z983 18),(R u98 Z1936 98),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨Z380,(R Z4117 u107 107),Z380,Z380⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2119 34),Z3585⟩,⟨Z620,(R u91 Z1381 91),(R Z2355 u62 62),Z3801⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),(R Z3934 u115 115)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4050 u96 96),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1037,Z1985,Z3327⟩,⟨⟨(R u1 Z423 1),(R (R Z4135 u112 112) u115 115),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1191,Z2174,Z3632⟩,⟨Z648,Z1452,(R u63 Z2399 63),Z3849⟩,⟨Z792,Z1799,(R u126 Z2787 126),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3977,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z864 65) 82),Z1860,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z320,(R (R Z4073 u96 96) u115 115),Z320,Z320⟩,Z1076,Z2031,Z3452⟩,⟨⟨Z513,(R Z4159 u121 121),Z513,Z513⟩,Z1242,Z2236,Z3706⟩,⟨Z690,Z1512,(R u98 (R u82 Z2583 82) 98),Z3900⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3999 u112 112),(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z938 u27 27),(R Z1900 u97 97),Z3085⟩,⟨⟨Z345,Z4104,Z345,Z345⟩,(R u82 Z1119 82),Z2076,Z3524⟩,⟨Z572,(R u18 Z1305 18),Z2320,Z3760⟩,⟨Z725,(R Z1630 u31 31),Z2664,Z3919⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4020,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z998 82),(R u98 Z1943 98),(R u63 Z3269 63)⟩,⟨⟨Z399,(R (R Z4121 u107 107) u121 121),Z399,Z399⟩,Z1167,(R u34 Z2131 34),Z3595⟩,⟨Z628,(R (R u91 Z1388 91) u95 95),Z2364,Z3813⟩,⟨Z779,Z1746,(R (R Z2747 u119 119) u125 125),(R Z3938 u124 124)⟩⟩,⟨⟨⟨Z288,Z4055,Z288,Z288⟩,Z1044,(R Z2006 u111 111),Z3337⟩,⟨⟨(R u65 Z440 65),(R (R Z4139 u112 112) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1199,(R Z2191 u59 59),Z3641⟩,⟨Z653,(R (R Z1470 u31 31) u61 61),Z2448,Z3861⟩,⟨Z796,(R u34 Z1810 34),Z2795,(R Z3958 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3965,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z814,(R u98 Z1827 98),Z2875⟩,⟨⟨Z303,Z4060,Z303,Z303⟩,Z1053,Z2013,Z3382⟩,⟨⟨(R u65 Z449 65),Z4145,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1214,Z2223,Z3665⟩,⟨Z659,Z1481,Z2459,Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3985,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z903 82),Z1874,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z331,Z4079,Z331,Z331⟩,(R u18 Z1087 18),Z2044,Z3464⟩,⟨(R Z533 u27 27),(R u91 Z1262 91),Z2276,Z3724⟩,⟨Z701,Z1534,Z2610,(R Z3907 u107 107)⟩⟩,⟨⟨⟨Z184,(R Z4006 u115 115),Z184,Z184⟩,(R u91 Z960 91),(R u34 Z1911 34),(R Z3093 u59 59)⟩,⟨⟨Z352,Z4109,Z352,Z352⟩,Z1130,Z2089,Z3542⟩,⟨Z613,(R u82 Z1323 82),Z2329,Z3774⟩,⟨(R Z748 u31 31),(R u34 (R u1 Z1669 1) 34),(R (R Z2694 u115 115) u124 124),(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4026,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1009 82),Z1959,(R u63 Z3274 63)⟩,⟨⟨Z404,(R Z4127 u115 115),Z404,Z404⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),Z3614⟩,⟨Z634,Z1412,(R u63 Z2385 63),Z3829⟩,⟨Z784,Z1765,Z2756,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3970 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,Z830,(R u98 Z1837 98),(R Z2883 u55 55)⟩,⟨⟨Z309,(R Z4065 u96 96),Z309,Z309⟩,Z1064,Z2019,Z3424⟩,⟨⟨Z478,(R Z4149 u124 124),Z478,Z478⟩,Z1227,Z2228,Z3684⟩,⟨Z665,(R (R Z1496 u95 95) u125 125),Z2512,Z3885⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3991,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z910 82),Z1881,Z2968⟩,⟨⟨Z335,Z4088,Z335,Z335⟩,(R u82 Z1103 82),(R Z2059 u112 112),Z3489⟩,⟨Z543,Z1288,(R Z2297 u61 61),Z3741⟩,⟨Z718,(R u126 Z1546 126),(R (R Z2620 u55 55) u59 59),Z3911⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4010,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z974 18),(R u34 Z1918 34),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z377,(R Z4114 u107 107),Z377,Z377⟩,(R (R Z1151 u31 31) u55 55),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3560⟩,⟨Z617,Z1337,Z2342,Z3793⟩,⟨(R Z771 u95 95),(R u98 Z1735 98),Z2710,Z3930⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4030,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1023,(R Z1982 u55 55),Z3321⟩,⟨⟨(R u1 Z417 1),(R Z4131 u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1187,(R u98 Z2158 98),Z3618⟩,⟨Z645,(R u91 Z1423 91),(R u63 Z2394 63),Z3837⟩,⟨Z789,Z1770,(R u126 Z2781 126),Z3951⟩⟩⟩,⟨⟨⟨⟨Z88,Z3974,Z88,Z88⟩,(R u18 (R u1 Z840 1) 18),Z1852,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z316,(R (R Z4070 u96 96) u112 112),Z316,Z316⟩,Z1071,Z2026,Z3439⟩,⟨⟨Z498,(R (R Z4155 u115 115) u121 121),Z498,Z498⟩,(R Z1233 u96 96),Z2232,Z3696⟩,⟨Z669,Z1501,(R u34 (R u18 Z2560 18) 34),Z3897⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3996 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,Z917,Z1893,(R Z2991 u62 62)⟩,⟨⟨Z342,(R Z4097 u121 121),Z342,Z342⟩,(R u82 Z1113 82),Z2067,Z3496⟩,⟨(R u91 Z555 91),(R u18 Z1299 18),Z2307,Z3756⟩,⟨Z722,Z1620,Z2654,(R Z3915 u121 121)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4014 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z984 18),(R u98 Z1937 98),(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨Z384,(R (R Z4118 u107 107) u115 115),Z384,Z384⟩,Z1156,(R u34 Z2122 34),Z3589⟩,⟨Z621,(R u123 (R u91 Z1382 91) 123),(R u126 Z2361 126),Z3803⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),Z3935⟩⟩,⟨⟨⟨Z275,Z4051,Z275,Z275⟩,Z1038,Z1988,Z3328⟩,⟨⟨(R u1 Z424 1),(R Z4136 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1192,Z2179,Z3633⟩,⟨Z650,Z1455,(R u63 Z2401 63),Z3854⟩,⟨Z793,(R u34 Z1800 34),(R u126 Z2788 126),(R Z3955 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3978 u121 121),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z866 65) 82),Z1866,Z2920⟩,⟨⟨Z323,(R Z4074 u96 96),Z323,Z323⟩,(R u18 Z1077 18),Z2034,Z3456⟩,⟨⟨Z517,(R Z4160 u124 124),Z517,Z517⟩,Z1245,Z2240,Z3716⟩,⟨Z694,Z1514,(R u98 (R u82 Z2586 82) 98),Z3902⟩⟩,⟨⟨⟨Z172,(R Z4000 u112 112),Z172,Z172⟩,(R Z941 u27 27),(R Z1901 u97 97),Z3086⟩,⟨⟨Z346,(R Z4105 u112 112),Z346,Z346⟩,(R u82 Z1120 82),Z2077,Z3525⟩,⟨Z588,(R u18 Z1306 18),(R (R Z2323 u111 111) u125 125),Z3762⟩,⟨Z726,(R Z1631 u31 31),Z2665,Z3920⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4022,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z999 82),(R u98 Z1948 98),(R u63 Z3270 63)⟩,⟨⟨Z400,(R (R Z4122 u107 107) u124 124),Z400,Z400⟩,(R Z1176 u95 95),(R u34 Z2132 34),Z3596⟩,⟨Z630,Z1394,(R u126 Z2365 126),Z3816⟩,⟨Z780,Z1752,(R (R Z2748 u119 119) u125 125),Z3940⟩⟩,⟨⟨⟨Z293,(R Z4056 u112 112),Z293,Z293⟩,Z1046,(R (R Z2008 u111 111) u119 119),Z3339⟩,⟨⟨(R u65 Z441 65),(R Z4141 u115 115),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1200,Z2192,Z3642⟩,⟨Z654,(R (R Z1471 u31 31) u61 61),Z2450,Z3866⟩,⟨Z797,(R u34 Z1811 34),Z2802,(R Z3959 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3966 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z826 u96 96) u112 112),(R u98 Z1828 98),Z2878⟩,⟨⟨Z305,Z4061,Z305,Z305⟩,Z1057,Z2014,Z3385⟩,⟨⟨(R u65 Z450 65),Z4146,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1215,Z2224,Z3670⟩,⟨Z660,Z1490,Z2460,Z3882⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3986,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z906 82),Z1875,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z332,(R Z4081 u107 107),Z332,Z332⟩,(R u18 Z1088 18),Z2047,Z3465⟩,⟨(R Z536 u27 27),(R u91 Z1264 91),Z2281,Z3733⟩,⟨Z707,(R u126 Z1535 126),(R (R Z2615 u55 55) u59 59),Z3908⟩⟩,⟨⟨⟨Z185,Z4007,Z185,Z185⟩,(R Z966 u115 115),(R u34 Z1912 34),(R Z3094 u59 59)⟩,⟨⟨Z353,Z4110,Z353,Z353⟩,Z1132,Z2097,Z3543⟩,⟨Z614,(R u82 Z1325 82),Z2330,Z3786⟩,⟨(R Z749 u31 31),(R u34 Z1719 34),(R (R Z2695 u115 115) u124 124),Z3926⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4027,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1011 82),Z1965,Z3317⟩,⟨⟨Z405,Z4128,Z405,Z405⟩,Z1182,(R u98 Z2152 98),Z3615⟩,⟨Z637,Z1413,(R u63 Z2388 63),Z3830⟩,⟨Z785,Z1766,Z2757,(R Z3946 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3971,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),(R Z2884 u55 55)⟩,⟨⟨Z310,(R Z4067 u96 96),Z310,Z310⟩,Z1065,Z2020,Z3427⟩,⟨⟨Z486,(R Z4150 u124 124),Z486,Z486⟩,(R Z1229 u96 96),Z2229,Z3686⟩,⟨Z666,(R (R Z1497 u95 95) u125 125),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3993,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z912 82),Z1886,Z2969⟩,⟨⟨Z336,(R Z4091 u115 115),Z336,Z336⟩,(R u82 Z1107 82),(R Z2063 u112 112),Z3491⟩,⟨(R u91 Z544 91),(R u18 Z1290 18),(R Z2299 u61 61),Z3742⟩,⟨Z719,(R Z1547 u96 96),Z2647,(R Z3912 u115 115)⟩⟩,⟨⟨⟨Z194,(R Z4011 u121 121),Z194,Z194⟩,(R u18 Z981 18),(R u34 Z1922 34),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z378,(R (R Z4115 u107 107) u112 112),Z378,Z378⟩,(R (R Z1153 u31 31) u55 55),(R (R (R Z2116 u97 97) u107 107) u121 121),Z3561⟩,⟨Z618,(R u123 (R u91 Z1371 91) 123),Z2344,Z3794⟩,⟨(R Z772 u111 111),(R u98 Z1736 98),Z2719,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4031 u121 121),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1027,(R Z1983 u55 55),Z3323⟩,⟨⟨(R u1 Z420 1),(R Z4133 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1189,(R u98 Z2160 98),Z3619⟩,⟨Z646,(R u91 Z1428 91),(R u63 Z2396 63),Z3840⟩,⟨Z790,Z1779,Z2782,(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3975 u115 115),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R u65 Z859 65) 82),Z1854,(R Z2908 u119 119)⟩,⟨⟨Z317,(R Z4071 u96 96),Z317,Z317⟩,Z1072,Z2028,Z3445⟩,⟨⟨(R Z510 u66 66),(R (R Z4156 u115 115) u124 124),(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1234 u96 96),Z2233,Z3697⟩,⟨Z670,Z1502,(R u34 (R u18 Z2561 18) 34),Z3898⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3997,(R u65 Z130 65),(R u65 Z130 65)⟩,Z924,Z1894,(R u126 Z3010 126)⟩,⟨⟨Z343,(R Z4099 u124 124),Z343,Z343⟩,(R u82 Z1114 82),Z2070,Z3498⟩,⟨(R Z560 u107 107),(R u18 Z1302 18),Z2309,Z3758⟩,⟨Z723,Z1623,Z2655,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4018,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z985 18),(R u98 Z1938 98),(R u63 Z3235 63)⟩,⟨⟨Z388,(R Z4119 u107 107),Z388,Z388⟩,Z1158,(R u34 Z2125 34),Z3591⟩,⟨Z622,(R u123 (R u91 Z1383 91) 123),Z2362,Z3806⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),Z3936⟩⟩,⟨⟨⟨Z283,Z4053,Z283,Z283⟩,Z1039,Z1997,Z3331⟩,⟨⟨(R u1 Z426 1),(R Z4137 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1196,Z2181,Z3635⟩,⟨Z651,Z1464,(R u63 Z2402 63),Z3858⟩,⟨Z794,(R u34 Z1801 34),(R u126 Z2793 126),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3979 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R Z900 u2 2) 18),Z1867,Z2921⟩,⟨⟨Z328,(R Z4075 u96 96),Z328,Z328⟩,(R u18 Z1081 18),Z2040,Z3460⟩,⟨⟨Z519,(R Z4162 u121 121),Z519,Z519⟩,Z1254,Z2241,Z3718⟩,⟨Z695,(R Z1525 u62 62),(R u98 (R u82 Z2587 82) 98),(R Z3903 u96 96)⟩⟩,⟨⟨⟨Z173,Z4002,Z173,Z173⟩,(R u91 Z948 91),(R Z1903 u97 97),Z3087⟩,⟨⟨Z347,Z4106,Z347,Z347⟩,(R u82 Z1121 82),Z2080,Z3536⟩,⟨Z590,(R u82 Z1316 82),(R (R Z2325 u111 111) u125 125),Z3763⟩,⟨Z729,(R u34 (R u1 Z1663 1) 34),Z2670,Z3921⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4023 u107 107),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1000 82),(R u98 Z1950 98),(R u63 Z3271 63)⟩,⟨⟨Z401,(R Z4124 u112 112),Z401,Z401⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2134 34),Z3602⟩,⟨Z631,Z1406,(R u126 Z2374 126),Z3817⟩,⟨Z781,Z1754,(R (R Z2750 u119 119) u125 125),Z3941⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4057,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1048,(R (R Z2009 u111 111) u119 119),Z3341⟩,⟨⟨(R u65 Z443 65),(R Z4142 u115 115),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1202,(R Z2193 u59 59),Z3644⟩,⟨Z656,(R (R Z1473 u31 31) u61 61),Z2453,Z3868⟩,⟨Z804,(R u34 Z1813 34),Z2859,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3967,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z827 u96 96) u112 112),(R u98 Z1829 98),(R Z2880 u55 55)⟩,⟨⟨Z307,(R Z4062 u121 121),Z307,Z307⟩,Z1058,Z2016,Z3397⟩,⟨⟨(R u65 Z452 65),(R Z4147 u121 121),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1218,Z2226,Z3680⟩,⟨Z663,(R Z1494 u95 95),Z2499,Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3987 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z907 82),Z1877,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z333,Z4083,Z333,Z333⟩,(R u18 Z1089 18),Z2053,Z3467⟩,⟨Z539,(R u91 Z1273 91),Z2283,Z3735⟩,⟨Z713,(R u126 Z1536 126),(R (R Z2616 u55 55) u59 59),(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z186,Z4008,Z186,Z186⟩,Z970,(R u34 Z1916 34),(R Z3096 u59 59)⟩,⟨⟨Z363,(R Z4111 u121 121),Z363,Z363⟩,Z1135,(R (R (R Z2111 u97 97) u107 107) u121 121),Z3553⟩,⟨Z615,(R u82 Z1329 82),Z2331,Z3787⟩,⟨(R Z750 u31 31),(R u34 Z1720 34),(R (R Z2697 u115 115) u124 124),Z3928⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4028 u115 115),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1012 82),Z1971,Z3318⟩,⟨⟨Z406,Z4129,Z406,Z406⟩,Z1184,(R u98 Z2154 98),Z3616⟩,⟨Z638,(R Z1415 u27 27),(R u63 Z2390 63),Z3831⟩,⟨Z786,Z1768,(R Z2778 u62 62),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3972 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1840 98),Z2901⟩,⟨⟨Z314,(R (R Z4068 u96 96) u107 107),Z314,Z314⟩,Z1069,Z2021,Z3428⟩,⟨⟨Z488,(R Z4153 u115 115),Z488,Z488⟩,(R Z1230 u96 96),Z2230,Z3689⟩,⟨Z667,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3895⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3994,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z914 82),Z1887,Z2981⟩,⟨⟨Z340,Z4093,Z340,Z340⟩,(R u82 Z1108 82),Z2064,Z3493⟩,⟨(R u91 Z546 91),(R u18 Z1293 18),(R Z2300 u61 61),Z3745⟩,⟨Z720,Z1617,Z2652,Z3913⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4012 u121 121),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z982 18),(R u98 Z1932 98),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨Z379,(R Z4116 u107 107),Z379,Z379⟩,(R (R Z1154 u31 31) u55 55),Z2117,Z3582⟩,⟨Z619,(R u123 (R u91 Z1376 91) 123),(R Z2354 u62 62),Z3800⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z3932⟩⟩,⟨⟨⟨Z262,(R Z4032 u124 124),Z262,Z262⟩,Z1032,(R Z1984 u55 55),Z3325⟩,⟨⟨(R u1 Z421 1),(R Z4134 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1190,(R u98 Z2163 98),Z3620⟩,⟨Z647,Z1447,(R u63 Z2398 63),Z3848⟩,⟨Z791,(R (R (R Z1796 u97 97) u107 107) u115 115),Z2783,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3976,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z862 65) 82),Z1855,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z318,(R Z4072 u96 96),Z318,Z318⟩,Z1074,Z2029,Z3451⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,Z1235,Z2235,Z3703⟩,⟨Z671,Z1503,(R u98 (R u82 Z2577 82) 98),Z3899⟩⟩,⟨⟨⟨Z139,Z3998,Z139,Z139⟩,Z936,Z1898,(R (R Z3015 u121 121) u124 124)⟩,⟨⟨Z344,(R Z4103 u107 107),Z344,Z344⟩,(R u82 Z1115 82),Z2074,Z3500⟩,⟨Z565,(R u18 Z1303 18),Z2311,Z3759⟩,⟨Z724,(R Z1629 u31 31),Z2656,Z3918⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4019 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z997 82),(R u98 Z1942 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z395,(R Z4120 u107 107),Z395,Z395⟩,Z1161,(R u34 Z2128 34),Z3594⟩,⟨Z626,(R u123 (R u91 Z1387 91) 123),(R u126 Z2363 126),Z3810⟩,⟨Z777,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2736,(R Z3937 u121 121)⟩⟩,⟨⟨⟨Z287,(R Z4054 u107 107),Z287,Z287⟩,Z1043,(R (R Z2005 u111 111) u119 119),Z3335⟩,⟨⟨(R u65 Z437 65),(R (R Z4138 u112 112) u121 121),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1197,Z2185,Z3639⟩,⟨Z652,(R (R Z1469 u31 31) u61 61),Z2446,Z3860⟩,⟨Z795,(R u34 Z1802 34),(R u126 Z2794 126),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3981,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z901 82),Z1868,Z2932⟩,⟨⟨Z329,(R (R Z4076 u96 96) u121 121),Z329,Z329⟩,(R u18 Z1082 18),Z2041,Z3462⟩,⟨⟨Z525,(R Z4163 u124 124),Z525,Z525⟩,(R Z1256 u27 27),Z2242,Z3719⟩,⟨Z697,Z1532,Z2598,Z3904⟩⟩,⟨⟨⟨Z175,Z4003,Z175,Z175⟩,Z949,(R u34 Z1906 34),Z3091⟩,⟨⟨Z348,Z4107,Z348,Z348⟩,Z1126,Z2083,Z3538⟩,⟨Z606,(R u82 Z1319 82),(R (R Z2326 u111 111) u125 125),Z3764⟩,⟨Z735,(R u34 (R u1 Z1666 1) 34),Z2673,Z3922⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4024,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1007 82),Z1955,(R u63 Z3272 63)⟩,⟨⟨Z402,Z4125,Z402,Z402⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),Z3603⟩,⟨Z632,Z1407,(R u126 Z2375 126),Z3823⟩,⟨Z782,Z1763,(R (R Z2752 u119 119) u125 125),Z3942⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4058,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1051,(R (R Z2010 u111 111) u119 119),Z3357⟩,⟨⟨(R u65 Z446 65),Z4143,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1211,(R Z2195 u59 59),Z3651⟩,⟨Z657,Z1478,Z2456,Z3875⟩,⟨Z805,(R u34 Z1814 34),Z2871,Z3962⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
