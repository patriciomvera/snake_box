import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1319549 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1540279456911474758) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 119307817394327) (lf 8855486620552901755048) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751783081) (lf 3178821) (lf 106114751783081) (lf 106114751783081)) (node (lf 56630151028807) (lf 1875998) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 1138699) (lf 136904298930389) (lf 1138699) (lf 1138699)) (node (lf 106113677861009) (lf 132506789224625) (lf 106113677861009) (lf 106113677861009)) (node (lf 12685090997) (lf 3473761) (lf 12685090997) (lf 12685090997)) (node (lf 14564335817) (lf 737338) (lf 14564335817) (lf 14564335817))) (node (node (lf 82209907429036952849072140) (lf 1585320401323098192) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1368103) (lf 2039929) (lf 1368103) (lf 1368103)) (node (lf 106115288719529) (lf 3473779) (lf 106115288719529) (lf 106115288719529)) (lf 1504246261309063182)) (node (node (lf 17044108140563) (lf 1908965) (lf 17044108140563) (lf 17044108140563)) (node (lf 94569476931722) (lf 16443613373) (lf 94569476931722) (lf 94569476931722)) (node (lf 483359) (lf 123155503644696) (lf 483359) (lf 483359)) (lf 132506252353741))) (node (node (node (lf 1335435) (lf 118761685926086) (lf 1335435) (lf 1335435)) (node (lf 17044376608787) (lf 1630361895557480490) (lf 17044376608787) (lf 17044376608787)) (node (lf 132504104607917) (lf 3408207) (lf 132504104607917) (lf 132504104607917)) (node (lf 127008023060679) (lf 933918) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 13624500363) (lf 1558296054712647754) (lf 13624500363) (lf 13624500363)) (node (lf 319523) (lf 132506722107568) (lf 319523) (lf 319523)) (node (lf 9002857885867424759956) (lf 3408231) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15638012041) (lf 15435874362) (lf 15638012041) (lf 15638012041))) (node (node (lf 1812127763) (lf 1585320401054597152) (lf 1812127763) (lf 1812127763)) (node (lf 100617059360903) (lf 136905641238713) (lf 100617059360903) (lf 100617059360903)) (node (lf 136902151184553) (lf 3449251) (lf 136902151184553) (lf 136902151184553)) (lf 114363102478534)) (node (node (lf 47832447000599) (lf 1612345848116297798) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906218155) (lf 3482023) (lf 15906218155) (lf 15906218155)) (node (lf 106115557105825) (lf 286750) (lf 106115557105825) (lf 106115557105825)) (lf 63228026200147))) (node (node (node (lf 4765048839) (lf 1777753) (lf 4765048839) (lf 4765048839)) (node (lf 8117414157133615890572) (lf 16175177901) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 100617462112403) (lf 3473751) (lf 100617462112403) (lf 100617462112403)) (node (lf 963883583378350214) (lf 1335354) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 918828891648401546) (lf 1810525) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1466531) (lf 2007157) (lf 1466531) (lf 1466531)) (node (lf 101167352135846) (lf 3359083) (lf 101167352135846) (lf 101167352135846)) (node (lf 50033081278475) (lf 16643981370) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 12013723795) (lf 123709622460577) (lf 12013723795) (lf 12013723795)) (node (lf 3825541159) (lf 136905574121656) (lf 3825541159) (lf 3825541159)) (node (lf 12953559221) (lf 3219847) (lf 12953559221) (lf 12953559221)) (lf 62127843434513)) (node (node (lf 118209782145171) (lf 127558852821158) (lf 118209782145171) (lf 118209782145171)) (node (lf 97318524477583) (lf 3522841) (lf 97318524477583) (lf 97318524477583)) (node (lf 106115489988768) (lf 475166) (lf 106115489988768) (lf 106115489988768)) (lf 14564368595))) (node (node (node (lf 11208417415) (lf 66526963769369) (lf 11208417415) (lf 11208417415)) (node (lf 53328528744465) (lf 1657386792527921232) (lf 53328528744465) (lf 53328528744465)) (node (lf 12416622771) (lf 3490139) (lf 12416622771) (lf 12416622771)) (node (lf 14027399367) (lf 12885426234) (lf 14027399367) (lf 14027399367))) (node (node (lf 96216999387271) (lf 15101305037) (lf 96216999387271) (lf 96216999387271)) (node (lf 1482921) (lf 16712114357) (lf 1482921) (lf 1482921)) (node (lf 1515577) (lf 3457393) (lf 1515577) (lf 1515577)) (node (lf 13758980237) (lf 16644874360) (lf 13758980237) (lf 13758980237))) (node (node (lf 29139004497941) (lf 1013430876934635680) (lf 29139004497941) (lf 29139004497941)) (node (lf 15637749927) (lf 2007261) (lf 15637749927) (lf 15637749927)) (node (lf 12684992669) (lf 9664151568) (lf 12684992669) (lf 12684992669)) (lf 123709085573321)) (node (node (lf 48932092846089) (lf 66528037642343) (lf 48932092846089) (lf 48932092846089)) (node (lf 96218677297294) (lf 3211559) (lf 96218677297294) (lf 96218677297294)) (node (lf 1745097) (lf 14362001438) (lf 1745097) (lf 1745097)) (lf 16443449557)))) (node (node (node (node (lf 1204359) (lf 1540279456911474710) (lf 1204359) (lf 1204359)) (node (lf 7969822190145161576596) (lf 9150634525732254580904) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106114751783057) (lf 3195205) (lf 106114751783057) (lf 106114751783057)) (node (lf 56630687948871) (lf 15435874334) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 5033385995) (lf 136904298930377) (lf 5033385995) (lf 5033385995)) (node (lf 123708011454617) (lf 132506990739664) (lf 123708011454617) (lf 123708011454617)) (node (lf 16443187381) (lf 3490145) (lf 16443187381) (lf 16443187381)) (node (lf 15638077641) (lf 15033172026) (lf 15638077641) (lf 15638077641))) (node (node (lf 82209907429036952849072136) (lf 12986944727638820388896) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 10846928731713944436742) (lf 1693419988130267224) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 106115288719513) (lf 3506547) (lf 106115288719513) (lf 106115288719513)) (lf 1504246261309030414)) (node (node (lf 17044108140551) (lf 1941733) (lf 17044108140551) (lf 17044108140551)) (node (lf 1417261) (lf 134156258083004) (lf 1417261) (lf 1417261)) (node (lf 450591) (lf 136349643374616) (lf 450591) (lf 450591)) (lf 132506252353737))) (node (node (node (lf 1335443) (lf 118761685926038) (lf 1335443) (lf 1335443)) (node (lf 50029859676187) (lf 1941613) (lf 50029859676187) (lf 50029859676187)) (node (lf 132504104607913) (lf 3440975) (lf 132504104607913) (lf 132504104607913)) (node (lf 127008023109831) (lf 16643981342) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 15944059559947) (lf 1558296054712647706) (lf 15944059559947) (lf 15944059559947)) (node (lf 417827) (lf 64329148555347) (lf 417827) (lf 417827)) (node (lf 1499191) (lf 3424615) (lf 1499191) (lf 1499191)) (node (lf 1663051) (lf 868410) (lf 1663051) (lf 1663051))) (node (node (lf 10134659219) (lf 123709890961617) (lf 10134659219) (lf 10134659219)) (node (lf 127005875364007) (lf 136905641107641) (lf 127005875364007) (lf 127005875364007)) (node (lf 136902151184537) (lf 3506553) (lf 136902151184537) (lf 136902151184537)) (lf 114363102478478)) (node (node (lf 100615582834835) (lf 1612345848116297766) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685025453) (lf 3514795) (lf 12685025453) (lf 12685025453)) (node (lf 106115288670369) (lf 1335326) (lf 106115288670369) (lf 106115288670369)) (lf 63228026216531))) (node (node (node (lf 10134610055) (lf 66526963769431) (lf 10134610055) (lf 10134610055)) (node (lf 10551681742394114621454) (lf 15906480301) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 98968060313746) (lf 3490135) (lf 98968060313746) (lf 98968060313746)) (node (lf 1035941177416278150) (lf 1425466) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 1171471) (lf 53332555816989) (lf 1171471) (lf 1171471)) (node (lf 1859747) (lf 66528306159701) (lf 1859747) (lf 1859747)) (node (lf 101167352135830) (lf 3391851) (lf 101167352135830) (lf 101167352135830)) (node (lf 113813212455051) (lf 123159664394326) (lf 113813212455051) (lf 113813212455051))) (node (node (lf 14161207443) (lf 123709823844560) (lf 14161207443) (lf 14161207443)) (node (lf 2751782921) (lf 136905573990584) (lf 2751782921) (lf 2751782921)) (node (lf 106115557073053) (lf 3416479) (lf 106115557073053) (lf 106115557073053)) (lf 62128917192721)) (node (node (lf 118209782145159) (lf 127558852591782) (lf 118209782145159) (lf 118209782145159)) (node (lf 96768768688294) (lf 3522847) (lf 96768768688294) (lf 96768768688294)) (node (lf 106115221553312) (lf 12885426206) (lf 106115221553312) (lf 106115221553312)) (lf 14832804051))) (node (node (node (lf 13355901063) (lf 123709622509781) (lf 13355901063) (lf 13355901063)) (node (lf 106113677893785) (lf 1657386792259289136) (lf 106113677893785) (lf 106113677893785)) (node (lf 12685058227) (lf 3318163) (lf 12685058227) (lf 12685058227)) (node (lf 14564270279) (lf 548922) (lf 14564270279) (lf 14564270279))) (node (node (lf 113811198697611) (lf 14832803997) (lf 113811198697611) (lf 113811198697611)) (node (lf 1482925) (lf 136905641074869) (lf 1482925) (lf 1482925)) (node (lf 66524279021593) (lf 3506545) (lf 66524279021593) (lf 66524279021593)) (lf 14832771277)) (node (node (lf 99516339658901) (lf 63229100089443) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416589993) (lf 1941725) (lf 12416589993) (lf 12416589993)) (node (lf 532539) (lf 10200793112) (lf 532539) (lf 532539)) (lf 132505178595529)) (node (node (lf 84628054252200188107210772) (lf 136905372803303) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1450033) (lf 3309863) (lf 1450033) (lf 1450033)) (node (lf 1745101) (lf 737310) (lf 1745101) (lf 1745101)) (lf 16443416725)))) (node (node (node (node (lf 1335431) (lf 1540279456911376406) (lf 1335431) (lf 1335431)) (node (lf 7969822186296669536392) (lf 9150666052578913616040) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132504104607919) (lf 3490125) (lf 132504104607919) (lf 132504104607919)) (node (lf 56630151012359) (lf 868382) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 13624254603) (lf 136904298930329) (lf 13624254603) (lf 13624254603)) (node (lf 123708011454609) (lf 132506990739632) (lf 123708011454609) (lf 123708011454609)) (node (lf 12685058197) (lf 3514795) (lf 12685058197) (lf 12685058197)) (node (lf 14027399305) (lf 827450) (lf 14027399305) (lf 14027399305))) (node (node (lf 82209907429036952849055752) (lf 1585320401323098144) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 100617059377319) (lf 1693419988130267192) (lf 100617059377319) (lf 100617059377319)) (node (lf 136902151184567) (lf 3375481) (lf 136902151184567) (lf 136902151184567)) (lf 114912858300615)) (node (node (lf 47830836387863) (lf 2007269) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992683) (lf 3162371) (lf 12684992683) (lf 12684992683)) (node (lf 106115557171377) (lf 10469228572) (lf 106115557171377) (lf 106115557171377)) (lf 1728595))) (node (node (node (lf 89070240874630) (lf 118761685827734) (lf 89070240874630) (lf 89070240874630)) (node (lf 50031738724379) (lf 62129722466349) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466419) (lf 3359063) (lf 1466419) (lf 1466419)) (node (lf 127007486173319) (lf 1425571) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 24740957921293) (lf 1558296054712582170) (lf 24740957921293) (lf 24740957921293)) (node (lf 1368227) (lf 1666395641519816786) (lf 1368227) (lf 1368227)) (node (lf 101717107859607) (lf 3457383) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033081294923) (lf 16107044922) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 12013707411) (lf 123709890961569) (lf 12013707411) (lf 12013707411)) (node (lf 8486285992611741450374) (lf 136904835801273) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 3959775259) (lf 3539321) (lf 3959775259) (lf 3959775259)) (lf 114363102445710)) (node (node (lf 100615582834823) (lf 1612345848116068390) (lf 100615582834823) (lf 100615582834823)) (node (lf 15906349229) (lf 3547567) (lf 15906349229) (lf 15906349229)) (node (lf 106115490054320) (lf 1425438) (lf 106115490054320) (lf 106115490054320)) (lf 63228026183699))) (node (node (node (lf 11208351879) (lf 53332287348761) (lf 11208351879) (lf 11208351879)) (node (lf 1318945) (lf 1080994217999302828) (lf 1318945) (lf 1318945)) (node (lf 1482805) (lf 3359067) (lf 1482805) (lf 1482805)) (node (lf 1035945575462789254) (lf 1876142) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 43431850270727) (lf 51133398229021) (lf 43431850270727) (lf 43431850270727)) (node (lf 10773348927599370633250) (lf 66528306159669) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 101167352037526) (lf 3375473) (lf 101167352037526) (lf 101167352037526)) (node (lf 7315497035) (lf 136353804124246) (lf 7315497035) (lf 7315497035))) (node (node (lf 14161436819) (lf 123709823844512) (lf 14161436819) (lf 14161436819)) (node (lf 11879653543) (lf 1121530463204868280) (lf 11879653543) (lf 11879653543)) (node (lf 12953559213) (lf 3383707) (lf 12953559213) (lf 12953559213)) (lf 123709085573325)) (node (node (lf 963853893275631750) (lf 127008761233574) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 96768768688270) (lf 3178789) (lf 96768768688270) (lf 96768768688270)) (node (lf 614467) (lf 548894) (lf 614467) (lf 614467)) (lf 16443416787))) (node (node (node (lf 22541666230281) (lf 123709622509769) (lf 22541666230281) (lf 22541666230281)) (node (lf 106113677893777) (lf 132507057856721) (lf 106113677893777) (lf 106113677893777)) (node (lf 12148170901) (lf 3375457) (lf 12148170901) (lf 12148170901)) (node (lf 15638012103) (lf 13825065018) (lf 15638012103) (lf 15638012103))) (node (node (lf 113811198697607) (lf 14832738461) (lf 113811198697607) (lf 113811198697607)) (node (lf 1876141) (lf 16443416757) (lf 1876141) (lf 1876141)) (node (lf 106115288719541) (lf 3539313) (lf 106115288719541) (lf 106115288719541)) (lf 15906513101)) (node (node (lf 954862087519248530) (lf 15302680738) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1400875) (lf 1941693) (lf 1400875) (lf 1400875)) (node (lf 532511) (lf 10201022488) (lf 532511) (lf 532511)) (lf 132506252353743)) (node (node (lf 84628054252200188107210760) (lf 136905372803273) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106114751783085) (lf 3309875) (lf 106114751783085) (lf 106114751783085)) (node (lf 125358554317000) (lf 15033171998) (lf 125358554317000) (lf 125358554317000)) (lf 9003002018649834406036)))) (node (node (node (node (lf 1204363) (lf 119311441649815) (lf 1204363) (lf 1204363)) (node (lf 7969822190145161560200) (lf 1630362445917470762) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106114751766673) (lf 3359055) (lf 106114751766673) (lf 106114751766673)) (node (lf 118211393167559) (lf 16107044894) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 11476787339) (lf 8265118743802991411352) (lf 11476787339) (lf 11476787339)) (node (lf 1008894837687255184) (lf 132506990543024) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 16443220149) (lf 3359079) (lf 16443220149) (lf 16443220149)) (node (lf 15638143177) (lf 1876026) (lf 15638143177) (lf 15638143177))) (node (node (lf 114909770817679) (lf 1585320401323032608) (lf 114909770817679) (lf 114909770817679)) (node (lf 127005875314855) (lf 1693419987324829752) (lf 127005875314855) (lf 127005875314855)) (node (lf 136902151184565) (lf 3424633) (lf 136902151184565) (lf 136902151184565)) (lf 114912858267791)) (node (node (lf 47830433718279) (lf 1892455) (lf 47830433718279) (lf 47830433718279)) (node (lf 11611234445) (lf 3293443) (lf 11611234445) (lf 11611234445)) (node (lf 106115557171361) (lf 10469457948) (lf 106115557171361) (lf 106115557171361)) (lf 63227757764691))) (node (node (node (lf 4764803079) (lf 118211594469526) (lf 4764803079) (lf 4764803079)) (node (lf 8117414155484147122316) (lf 16175177933) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 92484965266054652776169490) (lf 3408215) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 127008023044231) (lf 475171) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 42334217707533) (lf 1558295504352788506) (lf 42334217707533) (lf 42334217707533)) (node (lf 1400995) (lf 1666395090623021106) (lf 1400995) (lf 1400995)) (node (lf 828762948696850582) (lf 3506535) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 58829979639883) (lf 933946) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 10403111059) (lf 123709890896033) (lf 10403111059) (lf 10403111059)) (node (lf 8486322021408760414342) (lf 136905574121688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115557138589) (lf 3187075) (lf 106115557138589) (lf 106115557138589)) (lf 1712209)) (node (node (lf 118209782161559) (lf 1612345298024710182) (lf 118209782161559) (lf 118209782161559)) (node (lf 97318524510375) (lf 3522833) (lf 97318524510375) (lf 97318524510375)) (node (lf 106115490054304) (lf 12214255646) (lf 106115490054304) (lf 106115490054304)) (lf 14228807826))) (node (node (node (lf 13355835527) (lf 66526426882073) (lf 13355835527) (lf 13355835527)) (node (lf 53328528777233) (lf 1974385) (lf 53328528777233) (lf 53328528777233)) (node (lf 7852171315) (lf 3391835) (lf 7852171315) (lf 7852171315)) (node (lf 4899528713) (lf 12214288438) (lf 4899528713) (lf 4899528713))) (node (node (lf 43432789811215) (lf 15101305045) (lf 43432789811215) (lf 43432789811215)) (node (lf 1417385) (lf 16712114389) (lf 1417385) (lf 1417385)) (node (lf 100617260679318) (lf 3441009) (lf 100617260679318) (lf 100617260679318)) (node (lf 100344827939109294114947084) (lf 136354475212896) (lf 100344827939109294114947084) (lf 100344827939109294114947084))) (node (node (lf 15944596496403) (lf 123709555343520) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416524455) (lf 136904768684216) (lf 12416524455) (lf 12416524455)) (node (lf 12953559197) (lf 9663922192) (lf 12953559197) (lf 12953559197)) (lf 132505178595533)) (node (node (lf 31337759301641) (lf 1908841) (lf 31337759301641) (lf 31337759301641)) (node (lf 96768768655502) (lf 3195173) (lf 96768768655502) (lf 96768768655502)) (node (lf 11953940565911115726914) (lf 13825064990) (lf 11953940565911115726914) (lf 11953940565911115726914)) (lf 14295916693))) (node (node (node (lf 900812294115631238) (lf 136904298930391) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 123708011454621) (lf 132507057660081) (lf 123708011454621) (lf 123708011454621)) (node (lf 16443154611) (lf 3440993) (lf 16443154611) (lf 16443154611)) (node (lf 13490512009) (lf 14362001466) (lf 13490512009) (lf 13490512009))) (node (node (lf 927820697673220230) (lf 1843297) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1026919682631073954) (lf 1117027413064843444) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 136901614297269) (lf 3359091) (lf 136901614297269) (lf 136901614297269)) (lf 1695823)) (node (node (lf 1237015) (lf 1876195) (lf 1237015) (lf 1237015)) (node (lf 96218878664843) (lf 16443613405) (lf 96218878664843) (lf 96218878664843)) (node (lf 483383) (lf 117657945423896) (lf 483383) (lf 483383)) (lf 132505178595473)) (node (node (lf 88520954929289) (lf 136905372803241) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030849709) (lf 3547567) (lf 132503030849709) (lf 132503030849709)) (node (lf 1630279) (lf 827422) (lf 1630279) (lf 1630279)) (lf 1761367)))))
set_option maxRecDepth 65536 in
private def p1319549 : Prog := (q (q (q (q (q (q (q (q (w 0xd1a1ddc355064d 0xd2418f43bd8692 0xd1e124831f868e 0xd121dfc2790585) (w 0xba419643c18776 0xf0e1aa8334865b 0x922176c2ed05e5 0x722179c1d30132)) (q (w 0xf0c19341c98366 0xdca14cc299064f 0xc9419143c582ae 0xf260af8370878f) (w 0x3218ac3550629 0x8dc0be43918722 0x32c07942398472 0xf360ea817c8797))) (q (q (w 0xdca186c3550619 0x5c21e7c15b02c2 0xc721e8c15501fa 0xc8c12343d3861a) (w 0x3f405f424785d6 0x2c409b42eb8202 0x4140b643d5815a 0xf661aa830687af)) (q (w 0xc3c18bc353062d 0x5540848170861f 0x2b4058813087b7 0xf7e08d813087bb) (w 0xe4e1b681610725 0xf7406583df05d5 0x9ce065827287bb 0x3fc15380e901e5)))) (q (q (q (w 0x9e413643df83ba 0xa6a136c383070e 0xe1c13c826d064e 0xe34006426d8706) (w 0xf561ea800c871b 0xf861c4825b0709 0xe2a02ec11d00b9 0x2b4066411d84da)) (q (w 0xa940d18282819b 0x47c089426d854e 0x31408080f687c7 0x98413282d087cb) (w 0xba6174833887cf 0x732198c3550661 0xd5419f418d831a 0xb961a782e48673))) (q (q (w 0xbd605a800105ea 0x5f219fc01b0399 0xf0c18341db83b6 0x7e60fc82be860f) (w 0x3d21a7c105070d 0xcca075c0e501d6 0xa7c14a433386a6 0x61c10d817c853f)) (q (w 0x8321a9c20f0416 0x8321aac21d030e 0x7c40f98253038a 0x7161aa835302fa) (w 0x5f2195c3490655 0x5f210dc21b043a 0x43409b421d8446 0x7ce0f9817c8447))))) (q (q (q (q (w 0xc020ecc1d90799 0xb960bb800105ca 0x6420f1c1e302f9 0x74c12441918336) (w 0xd26192833a8603 0x4ca1a9c13d05d5 0xbae17583530222 0x7600e813b00f9)) (q (w 0x6b60d681b105c9 0x922085c10b0549 0x8720d8c20507a6 0x7840f1421d8442) (w 0x8641a382c683c3 0xd2419141e384f2 0xb9610c82448443 0xb1a191c1cf04a5))) (q (q (w 0xd1e13c82690782 0xb3a14cc29904d1 0xc9c1344349853a 0xc4e1928312864f) (w 0xd4e104801b0415 0x4c409980190199 0xd261a4825286ab 0x9221e0c27904d1)) (q (w 0x51409a43c3812a 0x36606c8280879b 0xfa610283d30481 0x9aa18cc3250631) (w 0x51416943eb8182 0x136026805c87db 0xafa02ec0b10225 0x2cc12e411384ca)))) (q (q (q (w 0x38605780e08167 0xa52067c0ad019d 0x984140425d84c6 0xa1613082848503) (w 0xf8a141c2610505 0x9940fc42958162 0x2ae055810e83f3 0xa7a054c0a90185)) (q (w 0x5941ee40c384c6 0x99600582ea821f 0x20bac1750359 0xbdc05a400185ce) (w 0x5de1818176816b 0x6b61928305036d 0xbc20dbc2ff05dd 0xd4405a429f85fe))) (q (q (w 0x5de1a88176816b 0x32000c31b0001 0x2bc00640ad815a 0x2c6058800c815f) (w 0x2fa006c36b0019 0x2405f4005800a 0x2e00580be8013 0x30a059c25f0165)) (q (w 0xc5c18440bf837a 0x2400280b08187 0x97e00082fc837b 0xe3215fc15302e1) (w 0xb9e004800b000a 0xd601a81850385 0xb9a0bac1ed02e9 0x6161ca81470292)))))) (q (q (q (q (q (w 0xb9a0f6c14505ad 0x8f40be42e7872a 0x14c0f7423b8476 0x6740f7c20d0412) (w 0xa9c0d182a4847b 0x9d40ce827085d7 0x63e0c7820c85df 0x6660bc819903dd)) (q (w 0xbc60bc818903dd 0x17217bc14502d9 0x46609b81350232 0xb420c7c073031d) (w 0xbea17ec2b9027e 0x7a40ba40018002 0x5e40c381ee82eb 0x7a618f824482f3))) (q (q (w 0x76a122c14502dd 0x48c17341d783ae 0x76e18983428247 0x74c18082210535) (w 0xbfe0f5820285f7 0x872180c2b905a5 0x6e401841d583aa 0x6e6046822a8063)) (q (w 0xc0e00c80530159 0x3ca182c10501e5 0xc3c100430981c2 0x41c15f4201845e) (w 0x8be0fa8112820f 0x83207cc0c101f1 0x9b2104c2090606 0x3d207fc0b701fe)))) (q (q (q (w 0x14405842a18542 0xc0e0658134857f 0x72a187c3e70771 0x67410643138366) (w 0xccc194419d834e 0x88a18bc26f0512 0xb417a42238182 0x74414d402b8056)) (q (w 0x6840d182d4805b 0x40407e81bc85ab 0x3cc07280e085eb 0xe04005431b82da) (w 0x1405780f2863f 0x2400280ad0012 0x240028390864b 0x140064329874e))) (q (q (w 0xc7e18f83810012 0x702199c3c906dd 0x744061c22d0186 0x5841cb422d835e) (w 0x2c194434382c6 0xd461a183328653 0x2c192436b8286 0x70618381c0864b)) (q (w 0xc1e1b583cf06e1 0xf3c183815d0731 0x91c1a5430786d6 0x36c06b80f2848f) (w 0xdbe14880fe86d7 0xaa20cec19d0505 0x74c0f1428383c2 0x8cc1b341e38132))))) (q (q (q (q (w 0x6bc0e0438d8746 0xe5605982708383 0x66009801901ed 0xb4416981a701b1) (w 0x3dc01380e08773 0x36c06b80b706d6 0x35e0f58378816f 0x9fc16b80b706d9)) (q (w 0x8e41a482e2816f 0xb4c0a383ce81b7 0xdc405b831f0572 0xf3c0a883d6816f) (w 0xb3418f83498726 0x2de05b837104fe 0xdc4199813d0691 0xec01e82be86d7))) (q (q (w 0xdb607b8131026a 0x4d40988039057d 0x564171403981ee 0x51409841598476) (w 0x20e18380828477 0xf261d8821706b9 0x4f41eec155063d 0x5ba1f1c17302e2)) (q (w 0xc7c1f7c13d02a2 0xd440b083e301fa 0x84c10b836087c7 0xd8c10a83b686c3) (w 0x8641af436186c2 0x5040b9435f8766 0xd441f183638202 0xa8414043b3879e)))) (q (q (q (w 0xd7c1da41a38346 0x40c1ab42a186c2 0xd8608f813086bf 0x82c1a980710019) (w 0xd04196826a876b 0x3f40aa816c8683 0x9e01380f2876f 0xc7c06283e50072)) (q (w 0x5a41e28155014e 0x40407e831e8073 0x51415c803902da 0xdf410c838b07da) (w 0xf5a01cc35b0422 0x17205bc0b702aa 0xf1609a813100a2 0xf1406283b7063d))) (q (q (w 0x8441f1c3ed0572 0xfc60b083cf06a2 0xfce1e280c5063d 0x32c08e82d90645) (w 0x4c407d817f0182 0xaf408f816d03de 0x5841f98349024e 0x5841f94323876e)) (q (w 0x97417143f5876e 0xb8a0bdc17b046e 0xb205fc253017e 0xddc13c83e1064e) (w 0x8e40c481870706 0x5ec0f7817f017e 0x5b407d83870702 0xc8c1fa834902a2))))))) (q (q (q (q (q (q (w 0xde40b0838b076e 0x8441f8838b042e 0xe4052835706b6 0xf3c1d9815b06a2) (w 0x37c01f417b82c2 0x32c07b80f307be 0x6e20c4c36f031e 0x82c19781e50632)) (q (w 0x63e060812d04d6 0x3a41da822f05c5 0x71c0c940df81be 0x3cc00a812d041a) (w 0x94c0cc80df01ea 0xddc019822c802b 0x8e40c7817901ee 0x9e41f080150462))) (q (q (w 0xdec04683810706 0x560b083850716 0x32c178828504e1 0xe1c18f80b3002a) (w 0x85c1bc818902c2 0x4f40a0838b063e 0x5ec0a2816b02ce 0x29404f835706ca)) (q (w 0xf3c1c0835b0072 0x5840ad82110766 0x95a00ac39306a2 0x21c036801f034a) (w 0x40c18f81250106 0x5bc0b9810101fa 0xe2a01cc3070146 0xde40d4821303da)))) (q (q (q (w 0x21c036806f003e 0x40c18f81250106 0x5bc0b9810101fa 0x84401c837d060e) (w 0x84c106837880db 0x6a40cf81ed0716 0x1fc108803906fa 0x56c1b9839300da)) (q (w 0x20e00a81610666 0x4d406280c9003d 0x284183807f0106 0x56c1b9839300da) (w 0x7e0b08333002a 0xe2c109820b06f1 0x1340fb81fb07da 0x1361088133010a))) (q (q (w 0xde410983e30715 0x26c00f804d00de 0x84401c837d00da 0xdcc1998015060e) (w 0x561c9815b02c2 0x7e0a9814f063d 0xaba013c02701ed 0x1360f582ff03b6)) (q (w 0xc2036c1830361 0x98406c4025804a 0x1fe00581bc8063 0xee2041c0bd06dd) (w 0x2f40ac408587ce 0x23605e80fe810f 0x45c055802304bd 0x8ac114804900ce))))) (q (q (q (q (w 0x7ac17f82af055a 0xe9c194402384b6 0xd4406481188093 0x3b419282e680cf) (w 0x26e15482a704c2 0x2ae09e815102d9 0x3cc01380e901c1 0x50409e832481b3)) (q (w 0x364062832481bf 0xe04153829106d6 0x3861a881610726 0x4ca07fc3cf039e) (w 0x37c192816d0236 0x3ac17b826c822f 0xf9407a80bd01d2 0x332075c0f70196))) (q (q (w 0xa9202ec05d0006 0x9ba066c26104c6 0xc2c060832b07c2 0x60c13681c301b2) (w 0xcc0a080ff04ce 0x5841c080df01d6 0xce1a883cf0726 0xfc0b88047054d)) (q (w 0x3cc01380e501d2 0xcc1c180f58196 0xe0406f80eb06ee 0xd441e7839302c2) (w 0x2cc0e382748067 0x32c07980e9054e 0xde40198083024b 0x5841c080df01d6)))) (q (q (q (w 0xce1a883cf0726 0x75c10781f10411 0x67415480d9038e 0xe0401d812504da) (w 0xe0404180de82b3 0x5841a883cf0726 0x504019815901ea 0x5841c080df01d6)) (q (w 0xce1a883cf0726 0x19a07ac24906f9 0xe4c01980678006 0xf7c1e380f48067) (w 0x11c163803f0696 0xa94153809504ee 0x9c07280e902e2 0xcc009812d01e6))) (q (q (w 0x5409c80df01d6 0xe041e780ff06a2 0xce0b0838b0726 0x3b407283cb0119) (w 0x32c062826c81eb 0x3dc1b6803e82b3 0x4c09a415b804e 0x3dc023815b02f7)) (q (w 0x3641c082a702b2 0xf3c1c9803302e6 0xc920acc16106a2 0x3d40ac80c506d6) (w 0xf3c1a8803302da 0xce1c981610702 0x58412880b705ad 0xcc0a281730726)))))) (q (q (q (q (q (w 0x9aa05bc3cf06a2 0xe0c13b815987c2 0x3b406080cb054a 0x5b41c983f3078a) (w 0xdf4124831d0776 0x3fc00a8161016e 0xcc0a28173012a 0xe0a076c3cf06a2)) (q (w 0x9dc13d80c102b2 0x49c08d82d10262 0x92418e83bb01da 0x3fc00a80b706fa) (w 0x5cc04a816d02c2 0xf3c1a88033028a 0xcc07083ce8067 0x4c406580308067))) (q (q (w 0x49c08d82d105aa 0x5ec028800c8063 0x9c05bc1350262 0x32c04240e181ee) (w 0x31409383dc81db 0xbdc1c980e101da 0xcc0b083cf028a 0x3b409a40e186a2)) (q (w 0x9c4177828481ff 0x5040bdc0b302b7 0x38401981350313 0x4c20c7c351079e) (w 0x63c00982bf0312 0xcc1a880f7004e 0x5da0c4c3cf01c2 0xde417c820303ce)))) (q (q (q (w 0x34c0cb80710152 0x17c009807d001a 0xdd41a8815f002a 0x4e008816106fe) (w 0xabc10780d706f5 0x4dc08c810d00aa 0x6d40b880950026 0xce41358289050e)) (q (w 0xa7c18683bb0662 0xb1c0bf834d068a 0xf841c28279068e 0xe2c1ad83830712) (w 0xd4400a8161070e 0x4e41e780e10066 0x9c0c480e5060e 0xc7c07980dd01ee))) (q (q (w 0xd440b08141027a 0xd440b080b7079e 0xc7a009c02701ee 0x4e41db816d02a2) (w 0xcd41dd815880ab 0x32c1f08382816f 0x31402a83ce81a7 0x1560b083510026)) (q (w 0xd141dd80d304d5 0xe0c13c8055058e 0x30406583870716 0xd4400a81610026) (w 0x112009c0e10066 0xbe405440338056 0x4e0098392808b 0xf3a02ac111025d))))) (q (q (q (q (w 0x4c0b081d306be 0x7ac10040d38726 0xf401d800c81af 0x28c03a818d01bb) (w 0x4c409a816f0222 0x4f41c080cb021e 0x38608080fd063e 0x4a201ec03d067d)) (q (w 0x5a4088804b05b2 0xe412b825300ea 0xc7c09e81950336 0x4c1c9810101fa) (w 0xe61e7835102c2 0x3c401d82bf0261 0x4f401e8039039a 0x38408080fd063e))) (q (q (w 0xd440098393079e 0x53418b403982c2 0x6ac06b838507c2 0x7340e5838902fe) (w 0xe409a80c101e2 0x7fc1bd80e10706 0xc7c09e81cf002a 0xddc1a8810101fa)) (q (w 0xf3c081835703a2 0x34c1be83930026 0x6cc0e2403b82c2 0x3c4064800d0396) (w 0x4f41c0813504ca 0x32608080fd063e 0x81c0be823704a5 0x7340e581b3030e)))) (q (q (q (w 0x1c401e80dd001a 0xddc01d83790192 0xdf4081835703a2 0x73c06983cf0702) (w 0xe4c009835102c2 0xa407c811c8077 0x81c006828103da 0x58403881870316)) (q (w 0xec14b80fb06a2 0xe4c00983cf0202 0x72c01c800d82fe 0xa61c9803d039a) (w 0x3c406e81110261 0xc7c09e80290073 0x4c1c9810101fa 0xa61e7835102c2))) (q (q (w 0x3f418f813d0071 0x58400983930202 0x24201cc3cf06a2 0xd941ad801f00b6) (w 0x25404b80990462 0x341bc81b107d2 0x7340e5817f004a 0xf4014837d0072)) (q (w 0xd5c01d801500be 0x40407e831f0206 0xe4c0b08013079e 0x47c042811c801b) (w 0x3ec09a81330182 0x4f4181803b052e 0x4c08080fd063e 0xd441c983cf02c2)))))))) (q (q (q (q (q (q (q (w 0x340e6817f004b 0x3c402a80dc8053 0xc7c09e800d0052 0x4c1c9810101fa) (w 0x361e7835102c2 0x2541b2801f02dd 0x5412082490466 0x40407e831f027a)) (q (w 0xd440b080130726 0x9cc1c1401f879e 0x92014c17f0306 0xa4012c20500be) (w 0xc34174829b04ee 0x58400f831d0642 0x4c07d8351002a 0x5ba00fc03b0726))) (q (q (w 0x7c1bd40298786 0xbf41c5401f82c2 0x9cc01cc38304f2 0xc84174829b04ee) (w 0x54037835b05e6 0x40c1ab803b01f6 0xe4c08080fd063e 0xd441e781610026)) (q (w 0x9e4168838a80ab 0x2dc14d405b84ee 0x47c060805b010b 0xc0c09981350706) (w 0xc7c09e803b01f6 0x4c1c9810101fa 0x16e1a883cf02c2 0xe0c048c0cb0729)))) (q (q (q (w 0x9dc0f6838b04f2 0xbcc19082e90536 0x1bc02a835b040e 0x5400f837900b6) (w 0x40c1ab803b01f6 0xd440b080130726 0x2441c9401f879e 0x3f418f803906a2)) (q (w 0xd4400983930202 0xe613b83cf02c2 0x16e0b083e104d1 0xbc11a828d0359) (w 0xabc05a817702ea 0x27c08682f906ca 0x5bc1bd81310152 0x9ac0a880c101a2))) (q (q (w 0x6041c483e10566 0xe2c1df82c700b6 0xda41ba815f002a 0xc7c09e811506fe) (w 0xdf41a8810101fa 0xce41dd833b003e 0xf6401a8337077a 0x3ec01c829b066a)) (q (w 0x4c1e7810306ae 0x58400683770726 0xaec11e402f8076 0x87c0f683ed0502) (w 0xde40c1802480b7 0x54133802f00b6 0x3f418f829706a2 0xdf41c983cf0202))))) (q (q (q (q (w 0x5840068377003e 0xe414d8335061a 0x9601d801301f6 0x87c1bc82ff06f5) (w 0xe240bd805f07da 0x32c1818131023e 0xcd418680250706 0x7c1be80390536)) (q (w 0x3ec00a800d06ee 0xc7c09e803b052e 0x4c1c9810101fa 0x361e7835102c2) (w 0xa5c1a880cb02f5 0xf3c00983930202 0x94412780be803f 0xac4012c15102de))) (q (q (w 0xa6c19b83bd0586 0x5400f838304f2 0xc7c09e803b01f6 0x4c1c9810101fa) (w 0xe2c00683cf06a2 0xaac161401f82c2 0xeec1de820304d6 0xde419a8337061a)) (q (w 0x5fc13c80550536 0x304065811d0706 0x4c07d8351002a 0xe2c01d82970726) (w 0xa2017c05f02c2 0xc7c09e803b002a 0xdf41a8810101fa 0xe4c00983cf02c2)))) (q (q (q (w 0x9e40bd8382802b 0x5419082e90536 0x3ec01781310236 0x3f418f813d0076) (w 0xdf4080838b06a2 0xa5c00983cf003e 0x7e0b083890726 0xe0c06082790109)) (q (w 0x3ec00f8303026a 0x3f418f813d0076 0x5841c583510202 0x7e1c98013079e) (w 0xdf4113820700a9 0x7b412881a10102 0x3bc07681a30576 0x4cc09880f10196))) (q (q (w 0x7c006803102de 0x3f418f813d052e 0x58400983930202 0x52014c3cf06a2) (w 0x9dc128829b0442 0xa408f82d107da 0x3ec00f803102de 0xc7c09e803b052e)) (q (w 0x4c1c9810101fa 0x341e7835102c2 0x341a783ce801b 0x360b080130726) (w 0xb1a009c1c7007d 0x7d4105401583d2 0xa60068370803f 0x54c18d80c50091)))))) (q (q (q (q (q (w 0xbe0068167029e 0x73c1188247058d 0xa94153808f04ee 0x4b407980d901ce) (w 0xf5c1d8813901be 0x414066802f05ee 0x254025804f000e 0xd74038839f042a)) (q (w 0xea2017c00d00d6 0x3dc1ce80cb00da 0x340e7804703be 0x54404d4031812a) (w 0x414062812d07ae 0xc401cc2a701b2 0xe8c10a802f014e 0x1c41ae839f020a))) (q (q (w 0xbe006806b00be 0xf5a018c1050071 0xf9406f8049024e 0x78401f81fd01d6) (w 0x340ee824f04a2 0xc40528105019a 0x1c0828019005e 0x1e1a8804b00a6)) (q (w 0xd0c06f814501e9 0x414066817302e2 0xc60138390805f 0x640068039825a) (w 0x1c1db803b820a 0x122025c029005e 0xe4401380c502a2 0xf5c0828019001a)))) (q (q (q (w 0xa401780070076 0x45a003c3510096 0x3140038105019a 0x20a00cc3b706a2) (w 0x32c00c80df028a 0x661a88105019a 0x37c09280e90119 0x3cc09a8105019a)) (q (w 0x4d201dc10501ee 0x12e00383510032 0xa9c0238067007d 0xec02580df01d2) (w 0x1c014802f019a 0x9c07b80f306a2 0x641e681050032 0x4ca003c00706a2))) (q (q (w 0x1c1c9401980de 0xbe065815a800f 0x5b201dc00b0159 0x85c17f403f8202) (w 0x87c11280748097 0x11605a8044809f 0xb1c15a80770065 0xcdc0db83bd0586)) (q (w 0xe4a019c29b067a 0xc14173405387ae 0x2400280ad015e 0x554160830f0016) (w 0x42a02ac05302a2 0x15413f805305c2 0x14e02a827f05a2 0x2b405783050309))))) (q (q (q (q (w 0xa44004800b000a 0x14c0a4814704c6 0xb3411c825480ab 0x59c152826104fa) (w 0x36a02dc05302ca 0x984164827d059a 0xb8c12582a280d7 0x5ac12a406d859e)) (q (w 0x1b416582d9054a 0x16e029805b00d6 0x784141816b04b1 0x87416782b705be) (w 0x14c02d8263051e 0x8e40b3825880d7 0xb2413e829d01b6 0x98c147821d00d6))) (q (q (w 0xc9202dc05300b6 0x51c1738105019a 0x29a035c0530292 0x33c04380f7008e) (w 0xf4c12140038006 0x1a6034821505fe 0xc2036c1f306a5 0x1a41cf806d019e)) (q (w 0xe8c1ae83970742 0x254001800d075e 0xe4c11881bb02e2 0x9ec16681cf05c6) (w 0xa9417582a70592 0x14c0a4814b028a 0x55408480bd00b6 0x48a001c05500d6)))) (q (q (q (w 0xa9417181050212 0x4141c940318216 0x15600683b080a7 0xd4202dc00d0745) (w 0x1a6131839301be 0xd741b88065073d 0xa44029806880cb 0xb7415240318062)) (q (w 0xa92035c16500d3 0x1ac01882db00a6 0xc4034816c8063 0x574014403180a6) (w 0x314013830880a7 0xa040d382d280d3 0x4c2035c2fd0572 0xf12036c11b0242))) (q (q (w 0x2b40984075818a 0x20606383c480ef 0x1fa03bc0b100ed 0x274083407f861e) (w 0x50405c8080810b 0x24002803a8103 0xeb40f183588077 0xe82043c3b10752)) (q (w 0x7c089408d871a 0x81c0c8401f83f2 0x1741e2401b8036 0x21c1ae405d86aa) (w 0x23e0068390810f 0x8a012c0bb0049 0x19c1c94023801a 0x24613c82fa80cf))))))) (q (q (q (q (q (q (w 0xc3418a83390045 0xe8404682e5063a 0xebc1c783b106ba 0xeac1cf839b0752) (w 0x8e11f82a1001a 0xe7a04bc291054d 0x2c04740998792 0xe8a002c0050012)) (q (w 0xe8a004c00d0046 0xeb41d483590122 0x84c1d1400b801a 0x8e006800b073e) (w 0x561d880150745 0xb0a047c3eb0261 0xef402182c500f2 0xb419e8337036e))) (q (q (w 0x224015404383a2 0xf640498041006a 0xcd415a82ed036e 0x74414d8043067a) (w 0x2e403a402b806e 0x21c0428048806b 0xd60a080348083 0x10e00680230761)) (q (w 0x10c02480fb0155 0x55c01f4043801a 0xedc04a80a70086 0x341d180870272) (w 0xfc04e8008807f 0x1a2004c0950256 0xedc011804301f6 0x25400481430142)))) (q (q (q (w 0x23a004c00d0762 0x134188810d065a 0xebc12d83a10096 0x8e1d682790756) (w 0x9ac02c800f0089 0x7403d807d040a 0x38c14f830d0776 0xb1c002834d068a)) (q (w 0x8c09c813d0282 0xd74032809906b2 0x27c05180a506ce 0xeac12d82790012) (w 0xeb41d2838f0752 0xec41d3839f075e 0x2541c9812b001a 0xd8c0068048800b))) (q (q (w 0x14004c3ef07a2 0x40c00540058726 0x23400a400b81f6 0x1241db81390082) (w 0xec41d482790746 0x3c0a183b6801f 0xec400580ab0092 0x2541c98035001a)) (q (w 0x3e00683ac8017 0x2e1c980090016 0x7940608341055d 0x641058135021a) (w 0x96c13c806f0286 0xebc1d483ab06ba 0x2c1088219001a 0x9ba005c05b000a))))) (q (q (q (q (w 0x7940bf82af0446 0x15200ac20b041a 0x2005c00f0016 0xe4405480570042) (w 0x1cc038801d00f6 0x9ac00a801100be 0xa7c1dd83390782 0x4ac163834d068a)) (q (w 0x61c7839b04f2 0x94c01282bd03b1 0xca008c1790472 0x744015806100c6) (w 0x2ac07d8011073a 0x4e409d83b70092 0xe9c13c80350002 0x96c1c7839b074a))) (q (q (w 0xb8a000c3ab075e 0x1240fc81550526 0x81c0e48076802b 0xc4a00cc07300e2) (w 0x4d413283d501e2 0xb200cc01900ce 0x760e880370382 0xe8400e80190739)) (q (w 0x5409e80ab01f6 0x4128824d0436 0xd741b8836706b2 0x27c04a83a70756) (w 0x9e401a80a50146 0x341d44001801a 0x140058001002b 0xe2000c0550726)))) (q (q (q (w 0xa6200cc07300e2 0x834171817f0516 0xedc07e8019003e 0x96c01a804902aa) (w 0x2aa00cc3ab075e 0x73c00c813d0022 0xe9c0bc823904a6 0x8c405580188023)) (q (w 0x6bc00e80c301f6 0xd9c1d583a10116 0x7441b88037013e 0x41088011073a) (w 0x2941ac8393000a 0x15413c800d0016 0x3c1c98009002a 0xc940a080748003))) (q (q (w 0x41404180cd0156 0xba000c0010726 0x41c980b3006a 0x5c0238012800b) (w 0x9c07b83db012e 0x32c055832504ea 0x2cc1308393020a 0x400280310102)) (q (w 0x3402983988003 0x260598274800b 0x2e09f836105a5 0x2007c0d50789) (w 0xf2008c0050476 0xbec1d1804f03aa 0x9141088277012a 0x1b400582d106b2)))))) (q (q (q (q (w 0xbd414a80fb0206 0xe9c008836d00a2 0x341ce8007075a 0x1400081450726) (w 0x51415c80ec8017 0x1400383930002 0x4e1db80488023 0x51400580c50022)) (q (w 0x141c9800d0002 0xa40b1800d072e 0x47c06280128017 0x51407f81350266) (w 0x2c1a883930002 0x1e0068005000e 0x3a005c13f00d5 0x3605c8001028a))) (q (q (w 0x4c2007c1450789 0xb04187807f0076 0x22008c001028a 0x2ac00740098036) (w 0x24005400f8002 0x1c0df80b90602 0x1e0008145026a 0x3c00880c50725)) (q (w 0x417b80ab02aa 0x441db805c8013 0x40a2800d0016 0x1c00840098012) (w 0x341c983b70196 0x1e0048001028a 0x2ac0aa80810021 0x4004800705ee)))) (w 0x141a880010006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1319549 : (runProg 5 (evenMask 217) (s1319549,get4 s1319549 0) p1319549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  intro h23 h31 h55 h59 h61 h79 h95 h97 h119 h125 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s1319549 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z2191 u47 47) u59 59),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z598,Z2696,Z598,Z598⟩,⟨Z1213,Z3632,Z1213,Z1213⟩,⟨Z1752,(R Z3974 u79 79),Z1752,Z1752⟩⟩,⟨⟨Z194,Z2261,Z194,Z194⟩,⟨Z820,Z2904,Z820,Z820⟩,⟨(R u82 Z1325 82),Z3761,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1836 98),(R (R Z4055 u93 93) u109 109),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z377,(R (R Z2456 u47 47) u64 64),Z377,Z377⟩,⟨Z917,Z3071,Z917,Z917⟩,⟨Z1425,Z3839,Z1425,Z1425⟩,(R (R Z1982 u47 47) u55 55)⟩,⟨⟨Z513,(R u98 (R u82 Z2583 82) 98),Z513,Z513⟩,⟨(R (R Z1074 u93 93) u117 117),(R u126 Z3221 126),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z3931,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,Z2051⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z2217 u111 111) u123 123),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z619,(R (R Z2726 u55 55) u61 61),Z619,Z619⟩,⟨Z1223,Z3682,Z1223,Z1223⟩,⟨Z1780,(R (R Z3978 u79 79) u121 121),Z1780,Z1780⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z2297 u47 47) u61 61),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2910 u119 119) u128 128),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1337,Z3786,Z1337,Z1337⟩,⟨(R u98 Z1841 98),(R Z4059 u93 93),(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z2460 u47 47) u64 64),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z960,Z3112,Z960,Z960⟩,⟨Z1438,Z3861,Z1438,Z1438⟩,(R (R Z2005 u111 111) u119 119)⟩,⟨⟨Z522,(R (R Z2615 u55 55) u59 59),Z522,Z522⟩,⟨(R u82 Z1109 82),Z3335,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1646,(R Z3961 u79 79),Z1646,Z1646⟩,Z2070⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2223,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z723,(R u126 Z2794 126),Z723,Z723⟩,⟨Z1264,Z3721,Z1264,Z1264⟩,⟨(R Z1794 u97 97),(R Z3986 u93 93),(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨(R Z296 u66 66),Z2329,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2965,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3801,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1867,(R Z4063 u93 93),Z1867,Z1867⟩⟩,⟨⟨(R u65 Z446 65),Z2479,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u18 Z972 18),(R (R Z3119 u123 123) u128 128),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u126 Z1539 126),Z3868,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2021⟩,⟨⟨Z554,(R (R Z2642 u119 119) u123 123),Z554,Z554⟩,⟨Z1161,Z3439,Z1161,Z1161⟩,⟨(R (R Z1656 u95 95) u128 128),(R (R Z3965 u79 79) u93 93),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,(R u98 Z2145 98)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2242,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z795,(R (R Z2880 u55 55) u64 64),Z795,Z795⟩,⟨(R u82 Z1316 82),Z3739,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1826 98),(R Z4050 u93 93),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z332,(R u126 Z2369 126),Z332,Z332⟩,⟨(R u82 Z907 82),(R u126 Z3004 126),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1394,Z3829,Z1394,Z1394⟩,⟨(R u98 Z1938 98),Z4150,(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩,⟨⟨Z471,(R Z2487 u128 128),Z471,Z471⟩,⟨(R u82 Z1000 82),(R u126 (R u125 Z3209 125) 126),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u126 Z1546 126),(R Z3902 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2042⟩,⟨⟨Z585,Z2652,Z585,Z585⟩,⟨(R (R Z1181 u95 95) u119 119),Z3500,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 Z1736 98),(R Z3970 u79 79),(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R u98 Z2157 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2193 u47 47) u59 59),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z614,Z2697,Z614,Z614⟩,⟨Z1216,Z3633,Z1216,Z1216⟩,⟨Z1763,(R Z3975 u79 79),Z1763,Z1763⟩⟩,⟨⟨(R u1 Z212 1),Z2266,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z822,(R (R Z2906 u119 119) u128 128),Z822,Z822⟩,⟨(R u82 Z1329 82),Z3762,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1837 98),(R Z4056 u93 93),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z378,(R Z2457 u47 47),Z378,Z378⟩,⟨(R Z938 u23 23),(R (R Z3092 u59 59) u64 64),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1426,Z3840,Z1426,Z1426⟩,(R (R Z1983 u47 47) u55 55)⟩,⟨⟨Z517,(R u98 (R u82 Z2586 82) 98),Z517,Z517⟩,⟨Z1076,(R (R u126 Z3229 126) u128 128),Z1076,Z1076⟩,⟨(R u63 (R u31 Z1572 31) 63),Z3938,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,Z2054⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2219 u111 111) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z622,Z2753,Z622,Z622⟩,⟨Z1226,Z3683,Z1226,Z1226⟩,⟨Z1789,(R Z3979 u79 79),Z1789,Z1789⟩⟩,⟨⟨Z249,(R (R Z2299 u47 47) u61 61),Z249,Z249⟩,⟨(R u18 (R u1 Z838 1) 18),Z2920,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1341,Z3787,Z1341,Z1341⟩,⟨Z1852,(R (R Z4060 u93 93) u117 117),Z1852,Z1852⟩⟩,⟨⟨(R u65 Z434 65),Z2472,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z961,Z3113,Z961,Z961⟩,⟨Z1439,Z3863,Z1439,Z1439⟩,(R (R Z2008 u111 111) u119 119)⟩,⟨⟨Z541,(R (R Z2616 u55 55) u59 59),Z541,Z541⟩,⟨(R u82 Z1113 82),Z3337,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1649,(R Z3962 u79 79),Z1649,Z1649⟩,Z2076⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2229,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z746 u47 47),(R u126 Z2799 126),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R (R Z1286 u93 93) u121 121),Z3722,(R (R Z1286 u93 93) u121 121),(R (R Z1286 u93 93) u121 121)⟩,⟨(R Z1795 u97 97),(R (R Z4018 u23 23) u93 93),(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨Z300,Z2333,Z300,Z300⟩,⟨(R u82 (R u65 Z866 65) 82),Z2968,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3803,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1882,Z4115,Z1882,Z1882⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2482 u111 111) u128 128),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u18 Z973 18),(R (R Z3120 u123 123) u128 128),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1540,Z3875,Z1540,Z1540⟩,Z2031⟩,⟨⟨Z558,(R (R Z2645 u119 119) u123 123),Z558,Z558⟩,⟨(R (R Z1177 u95 95) u119 119),Z3467,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z3966 u79 79),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,(R u98 Z2148 98)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2250,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z815,(R (R Z2884 u55 55) u64 64),Z815,Z815⟩,⟨(R u82 Z1319 82),Z3756,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1827 98),(R Z4051 u93 93),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z342,(R u126 Z2374 126),Z342,Z342⟩,⟨(R u82 Z910 82),Z3007,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1414,Z3831,Z1414,Z1414⟩,(R u98 Z1942 98)⟩,⟨⟨Z497,Z2499,Z497,Z497⟩,⟨(R u82 Z1007 82),(R u126 (R u125 Z3211 125) 126),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z3919 u79 79),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,Z2043⟩,⟨⟨Z588,Z2678,Z588,Z588⟩,⟨Z1182,Z3505,Z1182,Z1182⟩,⟨(R u98 Z1739 98),(R (R Z3971 u79 79) u109 109),(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R u98 Z2163 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2195 u47 47) u59 59),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z615,Z2699,Z615,Z615⟩,⟨Z1217,Z3677,Z1217,Z1217⟩,⟨Z1765,(R (R Z3976 u79 79) u117 117),Z1765,Z1765⟩⟩,⟨⟨(R u65 Z227 65),Z2268,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z823,(R (R Z2907 u119 119) u128 128),Z823,Z823⟩,⟨(R u82 Z1331 82),Z3763,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u98 Z1838 98),(R Z4057 u93 93),(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨Z379,(R (R Z2458 u47 47) u64 64),Z379,Z379⟩,⟨Z948,(R (R Z3093 u59 59) u64 64),Z948,Z948⟩,⟨Z1427,Z3858,Z1427,Z1427⟩,Z1985⟩,⟨⟨Z519,(R u98 (R u82 Z2587 82) 98),Z519,Z519⟩,⟨(R u82 Z1107 82),Z3317,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1643,(R Z3940 u79 79),Z1643,Z1643⟩,Z2064⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z2221 u111 111) u123 123),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z628,Z2769,Z628,Z628⟩,⟨Z1235,Z3716,Z1235,Z1235⟩,⟨Z1791,(R Z3982 u23 23),Z1791,Z1791⟩⟩,⟨⟨Z261,(R (R Z2300 u47 47) u61 61),Z261,Z261⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2933 u59 59) u61 61),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1375,Z3789,Z1375,Z1375⟩,⟨Z1854,(R Z4061 u93 93),Z1854,Z1854⟩⟩,⟨⟨(R u65 Z440 65),Z2474,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z966,Z3117,Z966,Z966⟩,⟨(R u31 Z1461 31),Z3864,(R u31 Z1461 31),(R u31 Z1461 31)⟩,(R (R Z2009 u111 111) u119 119)⟩,⟨⟨Z546,(R (R Z2619 u55 55) u59 59),Z546,Z546⟩,⟨(R u82 Z1120 82),Z3339,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z3963 u23 23) u79 79),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,Z2083⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2230,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z777,(R Z2802 u117 117),Z777,Z777⟩,⟨Z1288,Z3733,Z1288,Z1288⟩,⟨(R Z1796 u97 97),(R Z4027 u23 23),(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨Z307,Z2338,Z307,Z307⟩,⟨(R u18 (R Z900 u2 2) 18),Z2969,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3826,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u34 Z1911 34),Z4122,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2484 u111 111) u128 128),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z997 82),(R Z3121 u123 123),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u126 Z1541 126),Z3881,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2039⟩,⟨⟨(R Z560 u79 79),(R (R Z2646 u119 119) u123 123),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3488,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z3967 u79 79),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,(R u98 Z2151 98)⟩⟩,⟨⟨⟨Z158,Z2254,Z158,Z158⟩,⟨Z817,Z2897,Z817,Z817⟩,⟨(R u82 Z1322 82),Z3758,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u98 Z1828 98),(R Z4053 u93 93),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z345,(R u126 Z2375 126),Z345,Z345⟩,⟨(R u82 Z912 82),(R u126 Z3010 126),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1421,Z3832,Z1421,Z1421⟩,(R u98 Z1943 98)⟩,⟨⟨(R Z510 u66 66),(R (R (R Z2539 u97 97) u117 117) u121 121),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1023,(R u126 (R u125 Z3212 125) 126),Z1023,Z1023⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z3924 u93 93),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,Z2045⟩,⟨⟨Z590,Z2690,Z590,Z590⟩,⟨Z1210,Z3560,Z1210,Z1210⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3972 u79 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩,Z2166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2205,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z617,(R (R Z2722 u55 55) u61 61),Z617,Z617⟩,⟨Z1222,Z3680,Z1222,Z1222⟩,⟨Z1777,(R Z3977 u79 79),Z1777,Z1777⟩⟩,⟨⟨(R u65 Z232 65),Z2271,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z825 u79 79),(R (R Z2909 u119 119) u128 128),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R u82 Z1332 82),Z3784,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1839 98),(R Z4058 u93 93),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z388,(R (R Z2459 u47 47) u64 64),Z388,Z388⟩,⟨Z952,(R (R Z3096 u59 59) u64 64),Z952,Z952⟩,⟨Z1433,Z3860,Z1433,Z1433⟩,Z1991⟩,⟨⟨Z521,Z2594,Z521,Z521⟩,⟨(R u82 Z1108 82),Z3325,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1644,(R Z3945 u93 93),Z1644,Z1644⟩,Z2067⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z2222 u111 111) u123 123),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z722,(R u126 Z2793 126),Z722,Z722⟩,⟨Z1256,Z3718,Z1256,Z1256⟩,⟨Z1792,(R Z3985 u93 93),Z1792,Z1792⟩⟩,⟨⟨Z263,(R (R Z2302 u47 47) u61 61),Z263,Z263⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2938 u59 59) u61 61),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1388 u95 95),Z3791,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z1866,(R (R Z4062 u93 93) u121 121),Z1866,Z1866⟩⟩,⟨⟨(R u65 Z443 65),Z2476,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z967,(R (R Z3118 u123 123) u128 128),Z967,Z967⟩,⟨Z1538,Z3866,Z1538,Z1538⟩,Z2011⟩,⟨⟨Z548,(R (R Z2620 u55 55) u59 59),Z548,Z548⟩,⟨Z1156,Z3399,Z1156,Z1156⟩,⟨(R (R Z1655 u95 95) u128 128),(R Z3964 u79 79),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,(R (R (R Z2115 u97 97) u109 109) u121 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2233,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z792,Z2859,Z792,Z792⟩,⟨(R u18 Z1297 18),Z3735,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u34 Z1803 34),(R Z4034 u93 93),(R u34 Z1803 34),(R u34 Z1803 34)⟩⟩,⟨⟨Z309,(R u126 Z2367 126),Z309,Z309⟩,⟨(R u82 Z906 82),(R u126 Z3003 126),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3828,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1929,Z4139,Z1929,Z1929⟩⟩,⟨⟨Z460,(R (R Z2486 u111 111) u128 128),Z460,Z460⟩,⟨(R u82 Z998 82),(R (R Z3122 u123 123) u128 128),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u126 Z1542 126),(R Z3897 u79 79),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2040⟩,⟨⟨Z573,Z2647,Z573,Z573⟩,⟨(R (R Z1180 u95 95) u119 119),Z3489,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z3969 u79 79),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,(R u98 Z2152 98)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z2255,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z819,Z2901,Z819,Z819⟩,⟨(R u82 Z1323 82),Z3760,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1829 98),(R Z4054 u93 93),(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨(R Z348 u79 79),Z2435,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z3015 u121 121),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1424,Z3833,Z1424,Z1424⟩,Z1958⟩,⟨⟨Z512,(R u98 (R u82 Z2577 82) 98),Z512,Z512⟩,⟨Z1052,(R u126 Z3220 126),Z1052,Z1052⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3929,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,Z2047⟩,⟨⟨Z596,Z2691,Z596,Z596⟩,⟨Z1212,Z3620,Z1212,Z1212⟩,⟨Z1746,(R Z3973 u79 79),Z1746,Z1746⟩,Z2170⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1319549 ok1319549)
