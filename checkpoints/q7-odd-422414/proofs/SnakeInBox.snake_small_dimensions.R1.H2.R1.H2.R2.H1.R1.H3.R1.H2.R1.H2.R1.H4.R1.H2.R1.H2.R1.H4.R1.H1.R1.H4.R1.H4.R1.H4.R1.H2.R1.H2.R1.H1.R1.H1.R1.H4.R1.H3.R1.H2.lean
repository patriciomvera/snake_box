import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 12416639155) (lf 129207851638955) (lf 119857237147676)) (node (lf 3422773267) (lf 1876169) (lf 66528305946681) (lf 15369453626)) (node (lf 102815008776331) (lf 113813011087502) (lf 3424567) (lf 16644964472)) (node (lf 15637749927) (lf 1679517) (lf 3539315) (lf 15637749927))) (node (node (lf 9597689991) (lf 8120639541) (lf 132507057627309) (lf 119857371365406)) (node (lf 47830836387863) (lf 118211393151111) (lf 14020102025498824900668) (lf 119860592590926)) (node (lf 10671546511) (lf 133604958691475) (lf 3178821) (lf 10671546511)) (node (lf 15906349229) (lf 133606435250403) (lf 3408255) (lf 15906349229))) (node (node (lf 2885902347) (lf 12550758555) (lf 1666395641519685682) (lf 14362632278)) (node (lf 118208171532423) (lf 58829174317131) (lf 3326211) (lf 136353804124246)) (node (lf 417827) (lf 12617996333166656897046) (lf 3539287) (lf 417827)) (node (lf 92487031301390908245950482) (lf 1612345848116297766) (lf 1876112) (lf 92487031301390908245950482))) (node (node (lf 43432789794823) (lf 1532087) (lf 68727329415221) (lf 113261912113206)) (node (lf 50029859676187) (lf 630859) (lf 3522847) (lf 16241279077)) (node (lf 1026919682631073954) (lf 14698569931) (lf 3506535) (lf 1026919682631073954)) (node (lf 4094074901) (lf 136904835915977) (lf 119856968712216) (lf 4094074901)))) (node (node (node (lf 1335431) (lf 12416639127) (lf 129207784521898) (lf 128653330300956)) (node (lf 10403111059) (lf 125358554317000) (lf 136905641238713) (lf 133053390143546)) (node (lf 8043492070650799079562) (lf 63228026200147) (lf 3359035) (lf 138555109113976)) (node (lf 1400875) (lf 1135026967093543068) (lf 3375481) (lf 1400875))) (node (node (lf 11208351879) (lf 136901614297241) (lf 16175169768) (lf 128653464518686)) (node (lf 47832446984211) (lf 963883583378350214) (lf 1056863) (lf 128656685744206)) (node (lf 10671595665) (lf 133605361344659) (lf 3408207) (lf 10671595665)) (node (lf 319503) (lf 827491) (lf 3539327) (lf 319503))) (node (node (lf 10403045515) (lf 4094124061) (lf 134706483585203) (lf 15435874339)) (node (lf 7896026205551422750854) (lf 120410416455883) (lf 3514795) (lf 126458467762266)) (node (lf 1466531) (lf 14430126278) (lf 3440987) (lf 1466531)) (node (lf 133603213631667) (lf 127558852821190) (lf 16241524850) (lf 133603213631667))) (node (node (lf 113809185431687) (lf 499769) (lf 136905641320661) (lf 15369420854)) (node (lf 32437673615379) (lf 1679563) (lf 3260709) (lf 16912449637)) (node (lf 6912532487) (lf 1794261) (lf 3342697) (lf 6912532487)) (node (lf 12685090997) (lf 132506789159081) (lf 128653061865496) (lf 12685090997)))) (node (node (node (lf 89070240874630) (lf 12282290327) (lf 139104396091627) (lf 138548935098396)) (node (lf 14161436819) (lf 98530627489893313900199942) (lf 136905574121656) (lf 14362001475)) (node (lf 1286299) (lf 63227757748243) (lf 3522875) (lf 1286299)) (node (lf 10994736881380117200906) (lf 6376054863) (lf 3219847) (lf 10994736881380117200906))) (node (node (lf 13356032135) (lf 1531963) (lf 16175169768) (lf 138549069316126)) (node (lf 47832446984199) (lf 7047028807) (lf 1056889) (lf 138552290541646)) (node (lf 1302673) (lf 5973385299) (lf 3244369) (lf 1302673)) (node (lf 63225610018867) (lf 1876195) (lf 1179683) (lf 63225610018867))) (node (node (lf 13624369291) (lf 4094074909) (lf 134156727763122) (lf 1966243)) (node (lf 10330573028832560988168) (lf 129206375243915) (lf 3244315) (lf 136354072559706)) (node (lf 1417379) (lf 118211594469526) (lf 3318163) (lf 1417379)) (node (lf 8929043885775664726162) (lf 127008761233574) (lf 86871619387416) (lf 8929043885775664726162))) (node (node (lf 711647915559436422) (lf 614467) (lf 134706483601589) (lf 133053121708086)) (node (lf 50031738740763) (lf 1695823) (lf 3162411) (lf 133056342933606)) (node (lf 127005875314855) (lf 16980336853) (lf 3244397) (lf 127005875314855)) (node (lf 31339772796967) (lf 1925227) (lf 138548666662936) (lf 31339772796967)))) (node (node (node (lf 2617368583) (lf 3825655833) (lf 139104127639725) (lf 102265185058846)) (node (lf 17044108140563) (lf 127008023060679) (lf 1711438235534524524) (lf 1966147)) (node (lf 1288081172555055126) (lf 133605092925651) (lf 3408193) (lf 1288081172555055126)) (node (lf 837764100167843978) (lf 63229100089443) (lf 3441021) (lf 837764100167843978))) (node (node (lf 900812294652502150) (lf 1414163272303001626) (lf 64329148424243) (lf 12483584058)) (node (lf 118207768879239) (lf 15638012041) (lf 3227907) (lf 126458199326806)) (node (lf 1253521) (lf 2007253) (lf 3359063) (lf 1253521)) (node (lf 63225878470707) (lf 1892455) (lf 13825605710) (lf 63225878470707))) (node (node (lf 1171471) (lf 139100906021045) (lf 68727597867123) (lf 16912449571)) (node (lf 1269787) (lf 129207314768011) (lf 3408159) (lf 15704342629)) (node (lf 1876137) (lf 1558297154224275530) (lf 3342691) (lf 1876137)) (node (lf 4094074931) (lf 1621361843598295112) (lf 102264782405656) (lf 4094074931))) (node (node (lf 1812111379) (lf 827477) (lf 9150688575524852891828) (lf 113262180548666)) (node (lf 120407060603019) (lf 13893189830) (lf 3162419) (lf 133056611369066)) (node (lf 1035927981128999074) (lf 16980336797) (lf 3359091) (lf 1035927981128999074)) (node (lf 1396146674501828646) (lf 1630361895557480490) (lf 100066027552796) (lf 1396146674501828646))))) (node (node (node (node (lf 9518817198302440800262) (lf 101717107957927) (lf 129758144512202) (lf 10469810204)) (node (lf 5570256915) (lf 1745101) (lf 13872528070710125199416) (lf 126456320278586)) (node (lf 120407194820747) (lf 22549200968) (lf 3473719) (lf 16913399932)) (node (lf 12416524425) (lf 2072733) (lf 3277173) (lf 12416524425))) (node (node (lf 11208302727) (lf 8120639513) (lf 8855504637150434525356) (lf 10604027934)) (node (lf 47832447000599) (lf 127007486173319) (lf 16980549869) (lf 13825253454)) (node (lf 1302679) (lf 133605361377491) (lf 3227973) (lf 1302679)) (node (lf 15906218125) (lf 1053968771944571042) (lf 3441023) (lf 15906218125))) (node (node (lf 5033385995) (lf 846779546229620890) (lf 1666395090623021106) (lf 14630469667)) (node (lf 118209782210711) (lf 58829979639883) (lf 3350935) (lf 138552827412566)) (node (lf 811043) (lf 12617996333166656798742) (lf 3178841) (lf 811043)) (node (lf 92487031319405306755432466) (lf 1612345848116068390) (lf 15436218470) (lf 92487031319405306755432466))) (node (node (lf 5301723143) (lf 1532063) (lf 68727597867061) (lf 117659958689846)) (node (lf 32437539397651) (lf 7315497035) (lf 3178789) (lf 16242221170)) (node (lf 1368103) (lf 14698569883) (lf 3539303) (lf 1368103)) (node (lf 7852236853) (lf 136904835915945) (lf 10201374744) (lf 7852236853)))) (node (node (node (lf 1204363) (lf 12282388647) (lf 1941613) (lf 16107405340)) (node (lf 12013723795) (lf 1630279) (lf 16712106216) (lf 136351925076026)) (node (lf 1286173) (lf 63227623530515) (lf 3391803) (lf 1286173)) (node (lf 3959775243) (lf 6376087639) (lf 3424633) (lf 3959775243))) (node (node (lf 13355835527) (lf 136901614280857) (lf 16175169768) (lf 16107421726)) (node (lf 30238650327047) (lf 1035941177416278150) (lf 25636634718) (lf 16107814990)) (node (lf 1302685) (lf 981902380739747986) (lf 3440975) (lf 1302685)) (node (lf 166029074677774) (lf 860261) (lf 10201727000) (lf 166029074677774))) (node (node (lf 11476787339) (lf 8389107771) (lf 133605898215603) (lf 15436374118)) (node (lf 1253401) (lf 129206509478091) (lf 3547567) (lf 128657491050586)) (node (lf 1859747) (lf 118211594469526) (lf 3473755) (lf 1859747)) (node (lf 133602945163411) (lf 127558852821158) (lf 16644178040) (lf 133602945163411))) (node (node (lf 113810124972175) (lf 1056829) (lf 136905641320629) (lf 126456051843126)) (node (lf 50029859659795) (lf 15906480331) (lf 3309861) (lf 16913309820)) (node (lf 56628540137479) (lf 1794253) (lf 3391851) (lf 56628540137479)) (node (lf 16443187381) (lf 8855486620552901755048) (lf 16107372568) (lf 16443187381)))) (node (node (node (lf 1105927) (lf 828762948696850582) (lf 132507057873101) (lf 10603487262)) (node (lf 7748434236364146507923) (lf 118211393167559) (lf 16712007864) (lf 14630469699)) (node (lf 1548445) (lf 102157552558725185994768402) (lf 3277117) (lf 1548445)) (node (lf 129205167038635) (lf 6376054815) (lf 3375485) (lf 129205167038635))) (node (node (lf 7305658333200028598407) (lf 33539064487979) (lf 1990771) (lf 12214255651)) (node (lf 118207768879251) (lf 7047159881) (lf 3162371) (lf 119861129461846)) (node (lf 10537345169) (lf 7852433491) (lf 3277139) (lf 10537345169)) (node (lf 63225878454323) (lf 1908965) (lf 1335440) (lf 63225878454323))) (node (node (lf 13624500363) (lf 8389107765) (lf 1099011914909499570) (lf 16241279011)) (node (lf 12416393367) (lf 129207314800843) (lf 3391773) (lf 138553095848026)) (node (lf 1482915) (lf 66526426882073) (lf 3514795) (lf 1482915)) (node (lf 8929061900174174208146) (lf 1908841) (lf 10200834072) (lf 8929061900174174208146))) (node (node (lf 9731956873) (lf 680003) (lf 139104933028053) (lf 136351656640566)) (node (lf 50031738707979) (lf 43435743043599) (lf 3309867) (lf 136354877866086)) (node (lf 127004935774343) (lf 14698586269) (lf 3342701) (lf 127004935774343)) (node (lf 31339772796951) (lf 1630362445917470794) (lf 86871887822876) (lf 31339772796951)))) (node (node (node (lf 4764852231) (lf 8120639543) (lf 130307900154029) (lf 10603749406)) (node (lf 30238247673875) (lf 118210990497927) (lf 14020102025498824900668) (lf 16241279043)) (node (lf 1288081172555055118) (lf 118211795902611) (lf 3440961) (lf 1288081172555055118)) (node (lf 1053936882281627786) (lf 106993846205060452603936802) (lf 3539325) (lf 1053936882281627786))) (node (node (lf 1812062219) (lf 1414163272302936090) (lf 63228563054643) (lf 13825064995)) (node (lf 118209782161559) (lf 127556839325832) (lf 3260675) (lf 128657222615126)) (node (lf 86871888822416) (lf 1745045) (lf 3408215) (lf 86871888822416)) (node (lf 63225610002451) (lf 57731273482279) (lf 14362476630) (lf 63225610002451))) (node (node (lf 2080497675) (lf 139100906021037) (lf 66528306159701) (lf 16912769148)) (node (lf 17044376608787) (lf 981897982156300426) (lf 3440927) (lf 15705350250)) (node (lf 1482925) (lf 1558297154224275482) (lf 3359079) (lf 1482925)) (node (lf 7852171315) (lf 136905372803303) (lf 10201096216) (lf 7852171315))) (node (node (lf 1812127763) (lf 11953940565911115726914) (lf 9298262528114529304756) (lf 117660227125306)) (node (lf 120409073885339) (lf 113813011087502) (lf 3277107) (lf 136355146301546)) (node (lf 1035920284480454790) (lf 2072789) (lf 3391859) (lf 1035920284480454790)) (node (lf 1396146674501828630) (lf 130307900334283) (lf 102265050841116) (lf 1396146674501828630))))) (node (node (node (node (lf 1138823) (lf 101717107957911) (lf 129758144512170) (lf 15369207836)) (node (lf 5570453523) (lf 1876173) (lf 13872528070710125068344) (lf 128655343566906)) (node (lf 120409073868947) (lf 1728595) (lf 3506487) (lf 136355683172466)) (node (lf 15637881001) (lf 16980287645) (lf 3342709) (lf 15637881001))) (node (node (lf 13355786375) (lf 136901614297269) (lf 9298226494919463764140) (lf 15369224222)) (node (lf 30238650327059) (lf 127008023044231) (lf 16980549821) (lf 15369617486)) (node (lf 1302671) (lf 120410953375891) (lf 3293509) (lf 1302671)) (node (lf 352295) (lf 1089997568963535010) (lf 3473791) (lf 352295))) (node (node (lf 11476770955) (lf 1548349) (lf 134706483716307) (lf 14631067738)) (node (lf 118209782145159) (lf 50033081278475) (lf 3449251) (lf 14630559834)) (node (lf 1368227) (lf 12617996332616565440534) (lf 3359067) (lf 1368227)) (node (lf 133602945179827) (lf 1612345298024710182) (lf 15704653930) (lf 133602945179827))) (node (node (lf 5301854223) (lf 1499295) (lf 112434676557187076642734132) (lf 119858981978166)) (node (lf 32437539397643) (lf 893005) (lf 3195173) (lf 16643981413)) (node (lf 3691307015) (lf 14698504347) (lf 3178857) (lf 3691307015)) (node (lf 12416622771) (lf 136905372803273) (lf 15369175064) (lf 12416622771)))) (node (node (node (lf 1335435) (lf 12282388631) (lf 1639370194860933196) (lf 133051376877596)) (node (lf 14161207443) (lf 56630687948871) (lf 136905574121656) (lf 138550948364346)) (node (lf 1279055281468424212) (lf 63228026216531) (lf 3473723) (lf 1279055281468424212)) (node (lf 7181131819) (lf 6376087631) (lf 3449251) (lf 7181131819))) (node (node (lf 11208417415) (lf 136901614182553) (lf 1974508) (lf 133051511095326)) (node (lf 47830836371463) (lf 1035945575462789254) (lf 8658067577) (lf 133054732320846)) (node (lf 10671562897) (lf 1089988771796639890) (lf 3457359) (lf 10671562897)) (node (lf 1466419) (lf 893029) (lf 10470162460) (lf 1466419))) (node (node (lf 13624270987) (lf 33539064504349) (lf 134156727894226) (lf 15704342563)) (node (lf 48929945346069) (lf 113813212455051) (lf 3383707) (lf 16107913306)) (node (lf 160535408967714) (lf 14430126230) (lf 3490139) (lf 160535408967714)) (node (lf 133603213598867) (lf 1044962122311188646) (lf 16912613500) (lf 133603213598867))) (node (node (lf 113810124955787) (lf 175930450870328) (lf 139104664576213) (lf 128655075131446)) (node (lf 32437673615371) (lf 1941709) (lf 3326245) (lf 128658296356966)) (node (lf 10847144912192639614982) (lf 2072795) (lf 3457387) (lf 10847144912192639614982)) (node (lf 16443220149) (lf 9150634525732254580904) (lf 133051108442136) (lf 16443220149)))) (node (node (node (lf 1006706695) (lf 1515577) (lf 132507057873069) (lf 10940039198)) (node (lf 86321931657363) (lf 127007486189767) (lf 2072701) (lf 15435874371)) (node (lf 1302559) (lf 102158438020455122562727954) (lf 3350935) (lf 1302559)) (node (lf 129204227498123) (lf 6375989279) (lf 3391869) (lf 129204227498123))) (node (node (lf 84122371432583) (lf 33539064487963) (lf 64329148555347) (lf 12215148598)) (node (lf 118208171548823) (lf 15638012103) (lf 3187075) (lf 14362124374)) (node (lf 1286297) (lf 1745107) (lf 3293523) (lf 1286297)) (node (lf 63225475784723) (lf 1941733) (lf 12214992950) (lf 63225475784723))) (node (node (lf 95117487743115) (lf 8389107741) (lf 133605831098546) (lf 16643981347)) (node (lf 12416393353) (lf 120410416439435) (lf 3522845) (lf 15435874405)) (node (lf 1417385) (lf 12691900403601361141784) (lf 3162467) (lf 1417385)) (node (lf 1482805) (lf 66527500755017) (lf 10939990040) (lf 1482805))) (node (node (lf 79724123619464) (lf 811075) (lf 139104933028021) (lf 138550679928886)) (node (lf 85232590957988797898440714) (lf 12322848423038629232654) (lf 3457327) (lf 138553901154406)) (node (lf 127005875298439) (lf 16980336845) (lf 3285391) (lf 127005875298439)) (node (lf 31339772698647) (lf 1630362445917470762) (lf 10469269532) (lf 31339772698647)))) (node (node (node (lf 2617434119) (lf 66524279136281) (lf 139104396091597) (lf 113260301500446)) (node (lf 17044108140551) (lf 127007083520135) (lf 1711438235534524476) (lf 16912449603)) (node (lf 1288081172555022350) (lf 133605361361107) (lf 3522881) (lf 1288081172555022350)) (node (lf 12684992683) (lf 106994141352965631956762658) (lf 3359103) (lf 12684992683))) (node (node (lf 2885804043) (lf 1414162721943142426) (lf 1666395641519816786) (lf 13825761358)) (node (lf 118208171532435) (lf 1663051) (lf 3285391) (lf 16107880534)) (node (lf 319523) (lf 1761367) (lf 3424599) (lf 319523)) (node (lf 63225878437907) (lf 56631493189671) (lf 14630912090) (lf 63225878437907))) (node (node (lf 5301723147) (lf 139100905971869) (lf 66528306159669) (lf 102266795671606)) (node (lf 17044376608779) (lf 1053955576194228362) (lf 3473695) (lf 1966181)) (node (lf 1876141) (lf 1558297154224209946) (lf 3424615) (lf 1876141)) (node (lf 3825639445) (lf 132506789404873) (lf 113259898847256) (lf 3825639445))) (node (node (lf 3422740499) (lf 1679561) (lf 9298276040562678857908) (lf 119859250413626)) (node (lf 102815008776339) (lf 13893189774) (lf 3309875) (lf 138554169589866)) (node (lf 12416524455) (lf 1745053) (lf 3424627) (lf 12416524455)) (node (lf 1396146674501730326) (lf 130307900334251) (lf 113260167282716) (lf 1396146674501730326))))) (node (node (node (node (lf 1204359) (lf 12416639143) (lf 129758144315562) (lf 126454307012636)) (node (lf 14161191059) (lf 1876181) (lf 13872528070709319761976) (lf 16107651130)) (node (lf 120409073868939) (lf 50033618231379) (lf 3522871) (lf 138554706460786)) (node (lf 15637749897) (lf 16980222109) (lf 3252619) (lf 15637749897))) (node (node (lf 10134610055) (lf 136901614297257) (lf 9298240007367613317292) (lf 126454441230366)) (node (lf 47830836371475) (lf 1035945575865450695) (lf 139104597409980) (lf 126457662455886)) (node (lf 10671546511) (lf 133605092909203) (lf 3211591) (lf 10671546511)) (node (lf 352271) (lf 1089999767986790562) (lf 3506559) (lf 352271))) (node (node (lf 13624254603) (lf 4094124085) (lf 134706483716275) (lf 1876131)) (node (lf 6715326495144419672198) (lf 58829174300683) (lf 3482023) (lf 15369715802)) (node (lf 1400995) (lf 118211661586583) (lf 3391835) (lf 1400995)) (node (lf 133603213615283) (lf 128108608643271) (lf 1966224) (lf 133603213615283))) (node (node (lf 113809185431691) (lf 12483739806) (lf 139104933028083) (lf 12214640694)) (node (lf 50031738724379) (lf 7315496973) (lf 3227941) (lf 16644874360)) (node (lf 6912663591) (lf 120410617757850) (lf 3309929) (lf 6912663591)) (node (lf 16443154611) (lf 136905372803241) (lf 126454038577176) (lf 16443154611)))) (node (node (node (lf 1335443) (lf 100617327796375) (lf 1639378441399468108) (lf 136349911810076)) (node (lf 14161240211) (lf 47834057990151) (lf 16712106168) (lf 13825065027)) (node (lf 1279055281468424204) (lf 50033618214931) (lf 3506491) (lf 1279055281468424204)) (node (lf 7181000715) (lf 6376087583) (lf 3187075) (lf 7181000715))) (node (node (lf 13355901063) (lf 833265998702641304) (lf 1974504) (lf 136350046027806)) (node (lf 47832447049751) (lf 1646665) (lf 1056893) (lf 136353267253326)) (node (lf 1302681) (lf 1089990970819895442) (lf 3490127) (lf 1302681)) (node (lf 32439284441139) (lf 958565) (lf 10604380190) (lf 32439284441139))) (node (node (lf 11476885643) (lf 68723570860061) (lf 134156727894194) (lf 1966115)) (node (lf 10330573028832560988180) (lf 129207314784459) (lf 3375385) (lf 133055537627226)) (node (lf 1384611) (lf 14430027926) (lf 3539291) (lf 1384611)) (node (lf 6863008549520194945170) (lf 127558852591782) (lf 85772107743256) (lf 6863008549520194945170))) (node (node (lf 113810124955783) (lf 581699) (lf 139104664576181) (lf 16107618358)) (node (lf 50029859659787) (lf 15906480269) (lf 3211559) (lf 16108011622)) (node (lf 100616656707719) (lf 1794205) (lf 3178861) (lf 100616656707719)) (node (lf 1499191) (lf 9150666052578913616040) (lf 136349643374616) (lf 1499191)))) (node (node (node (lf 1543626759) (lf 3825655861) (lf 139104127639757) (lf 100066161770526)) (node (lf 1237015) (lf 113812943986823) (lf 68727329366077) (lf 15704342595)) (node (lf 17044242358287) (lf 120410953392339) (lf 3375425) (lf 17044242358287)) (node (lf 129205167022219) (lf 1859683) (lf 3416479) (lf 129205167022219))) (node (node (lf 756688309946753158) (lf 1414163272303001642) (lf 64329148555315) (lf 12482723875)) (node (lf 100615582834823) (lf 13490512009) (lf 3195139) (lf 15369683030)) (node (lf 1286289) (lf 16443416787) (lf 3342675) (lf 1286289)) (node (lf 32439284424723) (lf 2007269) (lf 12483428410) (lf 32439284424723))) (node (node (lf 918828892453707914) (lf 11658900734477227950108) (lf 2007157) (lf 16644333688)) (node (lf 828746454143238280) (lf 129206509461643) (lf 3359007) (lf 15436914790)) (node (lf 1482921) (lf 1794139) (lf 3309923) (lf 1482921)) (node (lf 3825639475) (lf 1621353597059760200) (lf 100065759117336) (lf 3825639475))) (node (node (lf 1204243) (lf 827469) (lf 136905641074869) (lf 12482797626)) (node (lf 120407060603027) (lf 113813078204559) (lf 3522863) (lf 16108044394)) (node (lf 819747502366670982) (lf 14698520733) (lf 3482023) (lf 819747502366670982)) (node (lf 30239992635415) (lf 1630362445917274154) (lf 10940022812) (lf 30239992635415)))) (node (node (node (lf 4764917767) (lf 3825639449) (lf 139104396091565) (lf 117658348077086)) (node (lf 30238650343447) (lf 127008023109831) (lf 1711438235534458940) (lf 117661569302606)) (node (lf 10671579279) (lf 120410819158163) (lf 3547567) (lf 10671579279)) (node (lf 15906218155) (lf 106994141370980030466244642) (lf 3383707) (lf 15906218155))) (node (node (lf 5033287691) (lf 12550824107) (lf 1666395641519816754) (lf 14362001443)) (node (lf 118209782145171) (lf 50033081294923) (lf 3293443) (lf 133055269191766)) (node (lf 352291) (lf 12617996333166656897094) (lf 3490135) (lf 352291)) (node (lf 92484965266054652776169490) (lf 1612345848116297798) (lf 1179749) (lf 92484965266054652776169490))) (node (node (lf 2080497671) (lf 851282596235411612) (lf 68727329415253) (lf 12214362166)) (node (lf 32437673631771) (lf 1053962173263995018) (lf 3490079) (lf 1966309)) (node (lf 1876149) (lf 12765570287405265141786) (lf 3457383) (lf 1876149)) (node (lf 7852204085) (lf 132506789404841) (lf 117657945423896) (lf 7852204085))) (node (node (lf 5570224147) (lf 1745097) (lf 2039929) (lf 12483076154)) (node (lf 120407194820755) (lf 13893157006) (lf 3359031) (lf 16242311282)) (node (lf 11342766217) (lf 2072781) (lf 3506547) (lf 11342766217)) (node (lf 1396146124410372118) (lf 130307900137643) (lf 117658213859356) (lf 1396146124410372118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x156a385c3230691 0x167c26b455b8b3e 0x464387c5170e1b 0x1c4e02582fc8e23) (w 0x147238ac0f10231 0x16342c5451d8996 0xbfa38bc51b0b17 0xe841e44719804e)) (q (w 0x13342ce84aa8e37 0x16762cf859c8e3b 0x13aa284c59f0a11 0x9ec0a685250aa2) (w 0x1c86263855e8e3f 0x16742c44723878a 0x120a392c4ab0b3b 0xd1c17c47278b12))) (q (q (w 0x1cae14f82f88e53 0xbfa396c18107dd 0x12417e472f809a 0x1cc616582fc8093) (w 0xbfa399c4cb09c1 0x1114201473580d2 0x1ce601482fe8e6f 0x16a239dc5a70955)) (q (w 0x138627084ab0996 0x1cf627a857709b9 0xbfa39fc2490c15 0x1ac17f47418516) (w 0x1d0602c87408e87 0x46a3a2c0b9069d 0x734008474781e2 0x163c27c47498292)))) (q (q (q (w 0x5340e084e309f3 0x1d3610d81f88e97 0x73a3a7c1eb08f9 0x142428b475183ca) (w 0x1d5613682370ea7 0x122a3abc4110851 0x1904008475987ca 0x133626685928eb7)) (q (w 0x14ba296c5770a59 0x1314280452f8aa6 0x133626684d6898b 0x135e2ca85970a31) (w 0x1512280c38b0c41 0x132428745458b3e 0x142e2cb850a8ebb 0x1d742a6475f89b2))) (q (q (w 0x191632280108ebb 0x423b0c5450b25 0x18e4008465b8cb6 0x168e2d184aa8c73) (w 0x1d8e1bf837b0511 0x1d961c683910d65 0x129a3b3c4c709e9 0x57c1da83b704be)) (q (w 0xe4c361476982ba 0xe4c34f476b8c62 0xe4430f476d8c3a 0x423b6c76d072a) (w 0x167c27f46478c8e 0x1c5e38b848489ff 0x8e23b7c4ff0a2d 0x13242824771835a))))) (q (q (q (q (w 0x14f2282c4df03fa 0x1dce26d853d8b1a 0x14e62c4859f0a71 0x169231ac6350021) (w 0x13d625584f50aee 0x1b0227bc4cb09ed 0xa223bac6630436 0x165c2ca477786ea)) (q (w 0x132626484de8ef3 0x13a40e184bd09f5 0x1adc3208160897b 0x53426184ec89bf) (w 0x13b6233848e8987 0xd32320c2630cb9 0x119c227477b864a 0x1dfe1d084048efb))) (q (q (w 0x14ec3c0c5970a8d 0x18ba3c2c35b0f07 0xf943b147878962 0xbfa3c5c4930f13) (w 0xa4c17f478d853e 0x1e4625886c08f1f 0x13723c9c4670915 0xf6c35c47958a5a)) (q (w 0x107421647978d7a 0xbe402680708f33 0xe4c35b479b85fe 0x1634295479d8c4a) (w 0x1406280861e8a57 0x14041c9838f0d65 0x1e7e18686c88a03 0x1e8612582490c21)))) (q (q (q (w 0x1e8e34182490c0d 0x1e96317838f0da1 0x1e9e31783950d5d 0x1ea631783930d81) (w 0x18a231ec63d0021 0xedc22647ab8732 0xc6c1a647ad8762 0x5ee0a2817a8637)) (q (w 0x169a3d7c181085d 0x138408e45a78aa6 0xecc1db848c8f63 0x1ed615182fe8f67) (w 0x8ea3dbc3d3085d 0x15f23dcc24f031a 0x167c2bc457d8b1a 0x167e205842c8af3))) (q (q (w 0x9b23ddc2a105fd 0x10923dec49d09ae 0xbc17f4425876a 0x1f062c784b28f7f) (w 0x1f0e0a6800309c6 0x116431747c5831e 0x15ee2cb857a8f8f 0x18c23e4c18d0355)) (q (w 0x12cc00147c78f8e 0xb5417e44b3896a 0x86410d85ee896b 0x9b43a9823a8f97) (w 0x5e60a281788ea7 0x7f23e6c18d0d15 0x132c28847cf82ce 0x14460b383c48997)))))) (q (q (q (q (q (w 0xe960a583b10749 0x1022263c4c70a05 0xbf23e8c04f00a2 0x13420447d385a6) (w 0x1044202404b8096 0x1f5e0dc84428fab 0xd9a3bbc3710eed 0xbe23ecc105064a)) (q (w 0x1dbc0fd47db8526 0x2cc1a5476f84da 0x1f762bb856c8697 0x7e4263c4c70abd) (w 0x6e411c455f878a 0x15ae2cb856a8fbf 0x8da3f0c29505fd 0xf7421447e38996))) (q (q (w 0xf360b183cc8fcb 0xd3a3f3c2d306cd 0xcd414447e98526 0x1fb63f4834d0fd7) (w 0x15723f7c32306cd 0xdac144458d8b1a 0x1fce15083508fe3 0x122c24981eb08f5)) (q (w 0x1fc61b487f08feb 0x12123fbc12505f9 0x131c0fe47f986a6 0x115c24544c78786) (w 0x1ff60f2822e8ff7 0x122c247818507d5 0xbee01382fa8fff 0x14822eac5d50021)))) (q (q (q (w 0x148613d80030f82 0x6be0d781b70f85 0x113a0a7c14f0021 0xe2c34f47c1872e) (w 0x1a923b2c7650d42 0x16e2400c6b70722 0x1782401c5bb0722 0xe8a402c5df0716)) (q (w 0xc8c1a643a38762 0x202619c844c900f 0xb4c17c480b863a 0x122c0c2848e901b) (w 0x12f625e814c830b 0x462407c2e906cd 0x1362408c3930142 0x167424248138b2e))) (q (q (w 0x16822cec4590956 0x12ac1ac88158f02 0xafc1628520902f 0x206e1d0844c9033) (w 0x2076257825504d9 0x1c5e258871704d9 0x60c01282b70071 0x20861ed842e903f)) (q (w 0x1c542a3c8130a8d 0x1482409c0f106ba 0x121a187c30f060e 0xd72290c2230f6e) (w 0x152a411c2c301c2 0xfe41ac856d0aee 0x37c08c456d8586 0x209614f83508aef))))) (q (q (q (q (w 0x15fa024c0510091 0x1462a6843d0aa6 0x15fe16584170805 0x5c4413c3df0795) (w 0x12ac2d3853e9053 0x20ae27087148b4f 0x1682416c5a10955 0x165625585950b2e)) (q (w 0x5cc41345a18932 0xd32413c161084e 0x19c17e482f841a 0x14fe2a9853e9063) (w 0x12aa419c1970e91 0x132c2d445a58b4a 0x20de255823d106b 0x16a4283c51f0a0d))) (q (q (w 0xd3241cc4ab03f6 0xbe241dc349005e 0x123a41ec2fd0056 0xa8417d483f8452) (w 0x79424742fb8fe6 0x210612782388fe7 0x210e41d82ab0691 0x211617c883d0559)) (q (w 0xa22423c0af0231 0xaf4204484985da 0xf2c0be84929097 0x804227484d87c6) (w 0xf8c0b883ca909f 0x11ac0e2844e90a3 0x148e291827a90a7 0x21561e580310551)))) (q (q (q (w 0xa8c1e848578792 0xf2439683d090b3 0x216e1ed848a8e5b 0x2176151873907a1) (w 0x8f242fc713080d 0xb2c422423d81e2 0xd72431c28910c3 0x149413d486581e2)) (q (w 0x11540f3847c84f7 0x1c942434525889a 0x1c961ec83be890f 0x15323f9c7f308a1) (w 0x41c1b3454d8aa6 0x20d641a84aa8aa7 0x8e2433c0af03f5 0x14c16d4835906a))) (q (q (w 0x217a434c4050806 0x14ac2ae485f85ae 0x12ac40a835a8a57 0x205614f83488abb) (w 0xe8a435c3db0851 0x5240e943a38296 0x5de0a2817683a7 0x11ea23cc3b708f1)) (q (w 0x52c1d3447b876e 0x7460a481d0874f 0x66a0ccc1470331 0x5240e7419b828e) (w 0x1d3e1db874e839f 0x108a23ec3b708f9 0xecc1f54423876a 0xfbe1d983ee87d7))))))) (q (q (q (q (q (q (w 0xfb2213c3b5084d 0x5243a843ed8766 0xf5e1d583d68ea3 0xf620c8c13f0321) (w 0xebc23243d98756 0x70e0a081c288cb 0x6fa0e0c1410381 0xeb420741bf8282)) (q (w 0x10361d6840c881f 0xc4a18ac2730629 0x4f40b6431384e6 0xa46137829082db) (w 0xe6a1cec1430739 0x50c1cf439b8286 0x1c561c78714873f 0x1f123a5c1410e95))) (q (q (w 0x9c440c47c5827e 0xc3e139830e9033 0x209a3c5c7b30f15 0x12fc00148278012) (w 0x13062608002897f 0xa25bc4b70005 0x12ec00144b98972 0x12ee271814c8007)) (q (w 0x532271c4e50299 0x13a40a644e589ce 0x536275814c89cf 0x134a255c5a90955) (w 0x147c26a44d38b2e 0x13a62c7855489ab 0x12da275c58f09e1 0x164427144b78b22)))) (q (q (q (w 0x12e62c384b889c7 0x148a272c58709c9 0x15d400144f18b0e 0x139e2ba84e68007) (w 0x12fa28fc5510a69 0x154413d44bf8aa2 0x130628a84c084f7 0x420a2c1450021)) (q (w 0x52c008415382a6 0x51e0a380108297 0x420a4c1490021 0x1854008415182a2) (w 0x148e32580108a2b 0x4229ac6510021 0x195c00845518bee 0x462d980108aab))) (q (q (w 0x582004c00902c1 0x3c0b0400d801a 0x58613a839c801f 0xe7a1cdc2750735) (w 0xea40b0439d84ea 0xe6e1d4839a82c3 0xe9a1cec3a90739 0xe4c423439f8762)) (q (w 0x15d61c78812874f 0x10ba2c3c3b5104d 0xfb6212815507da 0x39c420458f885a) (w 0x165e10287508b23 0x16a600680090291 0x88c2d9c24904d9 0xcac048844e8bef))))) (q (q (q (q (w 0x192e176842c8c2b 0x145a1eac3d50e3d 0x12fc27e46518e3a 0x1c7e12582388caf) (w 0x14e624285390681 0x924409c0df0471 0x21061648844904f 0x1152404c3351011)) (q (w 0x46a423c44f066e 0xb7a436c2f50f2a 0xbfc17c886f809a 0x21ce15e82fc90e3) (w 0x14da43ac4e10231 0xc1422845378982 0xf4c0b183ce90ef 0x21ee070881090f3))) (q (q (w 0x14e23e0c1ad0f81 0x15342b045398146 0xb0c14683bf06b2 0x1946328826c90fb) (w 0xbd243fc59f093d 0xab417f48818a5a 0xb7c441c04d000a 0x164421c835a910b)) (q (w 0x67c2134439893a 0x100c443c4090b23 0x14e610e85389113 0x123a445c2490ca1) (w 0xb4c444488d8412 0x2246182834c911f 0xefa21cc0e70871 0x3841ad4893851a)))) (q (q (q (w 0x1460288358912b 0x100a44bc02b06a1 0x103c1f9489985d2 0x205e16188169137) (w 0xe161c283870511 0xd221c3c4c30ae5 0xcba44ec28b060a 0x227e1a78349011a)) (q (w 0x15c420648a18532 0x228e1ee83c8881b 0xf22452c1230699 0xad421448a78532) (w 0x22ae18c834c9153 0x100a456c3a10a49 0xc6422648af8742 0x2ec1a748b188da))) (q (q (w 0x22d6237844e9167 0xc4a45bc1f3037d 0x22e621f843d010a 0x22ee20982cf0805) (w 0xd2245ec4c30ad1 0x3e43f748bf8532 0xf4415a83ca81f3 0x7b60f6847c9183)) (q (w 0xe8445782e910d1 0x2316152834e9187 0xd2214dc29b0511 0x6b40fd48c79152) (w 0x231e20888c69193 0x113a465c4a31151 0x129a466c46f038e 0xcaa467c869088a)))))) (q (q (q (q (q (w 0xcfa468c2db0016 0x9fc45048d3851a 0x23561ee842e9143 0x110246bc0971121) (w 0xf741d248d9860a 0x236e208875710d2 0xa2246ec189046d 0x16421bbc37706e6)) (q (w 0x1646201840905da 0xf2c1e4803102ed 0x238610a848e91bf 0x2134249820711bd) (w 0x104c21448e38796 0xc44053834491cb 0x239e20984028623 0xf22474c3e50511))) (q (q (w 0xf8445348eb87c2 0x23b619c87f4914f 0x1fd2477c3db10b6 0x210a478c27f07ca) (w 0x105c14448f38fd6 0x23de125826c91eb 0x23e623a82250919 0x122c47dc3d30785)) (q (w 0x23fe112848e91fb 0x10aa480c2270925 0x11ea215c41107ce 0x1d8a481c3eb02ae) (w 0xc3446949059142 0x11ac47f45a78b4e 0x23fe42688de91a7 0x238a483c32908a9)))) (q (q (q (w 0x27c08c48e38742 0x11ac0e384509213 0x243620f84a69217 0x12ea30ac6150899) (w 0xbe2487c39d09d2 0x93c21c49118596 0x244e20982888873 0x66248ac2cb0511)) (q (w 0xe641df4917833e 0x11dc24749198516 0xa8438c834e88ef 0x9fc23987fe8e33) (w 0x247616a82f89237 0x35a48fc2d30b21 0xbe156802f004a 0x248623081b1087d))) (q (q (w 0x248e13f8293113d 0xb5c389c7130811 0x249e14a82f8924b 0x1272473c2cb11cd) (w 0x2bc08e492988b2 0x24b60eb874a9257 0xbfa497c28b077d 0xf4c1e7493180b2)) (q (w 0x2246448835a9267 0xbf249ac2b505f1 0x2fc1a6493785ae 0x11a42264939864e) (w 0xd9a49ec3191277 0x10ba49fc329020a 0x250e144894187ca 0x238a4a2c3270699))))) (q (q (q (q (w 0x9f4430494787b6 0x1cac43782fe90c3 0xf1c217486f853e 0x252e14988709293) (w 0xfb621682eb07d9 0x1faa4a6c4110859 0x13ec0df494f85d2 0x254e0d6844e92a3)) (q (w 0xf3a42cc17510b1 0x20524aac1750546 0x255e14f834f011a 0x25661f1822d0925) (w 0xf2a475c29511d5 0xa5c17f495b8f5e 0xcfe186833e852f 0x257614983270691))) (q (q (w 0x1e0e1ac87830689 0xd223aec75d0475 0x257e14982f906c2 0xc8c4b0c2930691) (w 0x2596251848a92c7 0x259e3b183e50852 0xa224b4c475091d 0x132c11d496b8672)) (q (w 0x25be073835a92db 0x512396c3a10e59 0xd3a4b8c02d011a 0xca41b349738542) (w 0x25de111867292eb 0x127a4bcc3a10811 0xb0c332497b849e 0x884129826c92fb)))) (q (q (q (w 0x9b40ef849c92ff 0x3bc25f41df84a6 0xdf4144498181d6 0x87c13649838702) (w 0x3431a4985848e 0x261e0048669001e 0xcfe19f830d0f09 0x18d23c2c669130d)) (q (w 0xe8444340498092 0x1d244834887915e 0x11ac22749878c6a 0x2240244989838e) (w 0x3841c7811a8093 0x263614a82889317 0xa8439a437586ea 0x23b6476848a8e6b))) (q (q (w 0x240e3fa89030ffd 0xd3a248c4570921 0x1f3a4c7c34912e2 0x6941fa47cf8a0e) (w 0x12a410c876e9323 0x264e04581488edf 0x115422681e7039d 0x265e1918454932b)) (q (w 0xc8c22681e708a9 0x26640e784549333 0x6040bb499b8646 0x109a1e4c3c907a2) (w 0x245c201499d85da 0xa7c1e849178812 0x268614c8288933f 0x10224d1c29f0791)))))))) (q (q (q (q (q (q (q (w 0x5a43e149a585a6 0x26a61cc843c934f 0x11024d5c1b90881 0x6e40fc44418af6) (w 0x9d41d487c2935b 0xed421486de935f 0xad41a749b18766 0x26d60d282369367)) (q (w 0x8ba4dbc24f0c15 0x7a6247818503d2 0xa6014802b07a1 0xae21782b505fd) (w 0x16f24dcc3db0795 0x26ee1c585010262 0x1d8a4dec457091d 0xe8440449bf852a))) (q (q (w 0x119c1bd86149383 0x271615a82ac9387 0x129a4e3c3e50851 0xecc2d4841904b6) (w 0x614245875103ca 0x113c2268091091e 0xbac20449c988ce 0x1942d749cb880a)) (q (w 0x1ec24e7c5b9139b 0x1943d849d1813e 0x187406f85fc93a7 0x37c30549d58cf2) (w 0x10124ebc6870c56 0xaa41e449d9882a 0x5224edc2db000a 0xc744ed82d710ba)))) (q (q (q (w 0x27643ff8289127a 0x1d440c984091396 0x61424781e50b52 0x1134048848b0766) (w 0xd8430a485d889e 0x12bc38149db889a 0x26cc069822e93bb 0x102442e827f13b6)) (q (w 0x7942d487510326 0x122c1d98185091e 0x796227844d0122 0x12aa088c1110711) (w 0x217612587e38fc6 0x1894004800d0a29 0x1d3a4edc625001e 0xf424efc44f108e))) (q (q (w 0xe841e549e18742 0x156e2ad83c093c7 0x11e24f2c3350655 0x106420244798672) (w 0x130c2ac816093cf 0xd9c40782dc82c3 0x27a60c2822e85bb 0xd6414588810a95)) (q (w 0x173422c85c89103 0x27b623384a693d7 0xc3a4f7c3990cd5 0x108a162c2c5057e) (w 0x115c43b430f85da 0x9f413f83888847 0xc3e18784a690ef 0x27c61a6883b018d))))) (q (q (q (q (w 0x14524f9c19f13b5 0x256a4fac06700d2 0x111c1d2495b87d2 0x75c03e88b6888f) (w 0x11d412c84a6916f 0x27e61f3842e93ef 0x1d8a4fdc4750915 0x276c4fd83e50c4a)) (q (w 0x15ac1fa49fb93f2 0xd724fec18d105a 0x14ac1df49ff8586 0x227c00382aa8a57) (w 0x80424742ab865e 0xfec0f2844f0403 0xe8442781e4865f 0x28060c683f4909f))) (q (q (w 0x5c40e7800b122d 0x11ac41989db1407 0x28161d0844d08aa 0x22ba503c84d13b5) (w 0xf2a504c2cb05da 0x20cc4ed83df1406 0x22bc2048887033e 0x20241444a038742)) (q (w 0x189414a8a091417 0x14c0cc4a098742 0xad41a682a8941b 0x22c506815511be) (w 0xe8400380910396 0xffc4614a0f9412 0xb3c5054a119412 0x145414e8a111427)))) (q (q (q (w 0x14c1d08625141e 0xe843128a12941f 0x283c3a4829d1186 0x283e02983ff1412) (w 0x284615480070655 0x284e15283270a29 0x285614482cf1421 0xa7443483290a29)) (q (w 0x211c5098a1504fa 0xffc0298a0f08aa 0x283e50483a10c4a 0x234419482d90a29) (w 0x1134251852491a3 0xa6414e88d1142f 0x1014504862504fe 0x282c1d08a0f1396))) (q (q (w 0xe843128a0f1396 0x11342388a029417 0xa0c42383191162 0xaa44248a038742) (w 0x22bc5048625000a 0x23d42924a0f9416 0x18941528a131406 0x23d650588af0742)) (q (w 0xa2450884170a49 0x283c47a89c10742 0x282c4578a090c4a 0x11c423685869383) (w 0x161e141831d089a 0x161c14488bb0c55 0x67c50486250552 0xe845058409115e)))))) (q (q (q (q (q (w 0x13c47a42a99382 0x10244e082a90fde 0x16ba154c3a11416 0x12c022858780ea) (w 0xaa415b8a0b0812 0xca450b48f58742 0x280e1a985389383 0x283e45784110c55)) (q (w 0x14e430b8261122d 0x21c06b85d106a6 0x1d3c256830512e2 0x115c50786310a4a) (w 0x23d428a89c10c2a 0xadc460861f0eda 0xaa413f8299053a 0x18943178a0b115e))) (q (q (w 0x281a154ca090742 0x23444578409033e 0x28241d0827d053a 0xa76154846b08d2) (w 0x272c45783e313e5 0xa741448a1510ae 0x28241d086251426 0xa76154846b08d2)) (q (w 0xf8c1e580311409 0xe84457819f13b6 0x72c28a42b78552 0x14e61e588df0062) (w 0xa244e582e9056d 0xaa423584690c4a 0x55429c42b78742 0xadc1f08a070742)))) (q (q (q (w 0xe84235829d08aa 0x7140f2429d8552 0x14e61d082b7889e 0x113c0488201039d) (w 0x79242bc3a1089a 0x113c29c88570392 0xa7615483a1053a 0x654202832f0811)) (q (w 0xcbe1d082a9053a 0xf8446082030925 0x272c19784690512 0x71442889db032a) (w 0xe84154829d0c4a 0xa241f088fe865f 0x11ac0e788331396 0x141d0862508d2))) (q (q (w 0xcbc154829d0016 0xaa41d0832f03ca 0x276c0bf8586839f 0x2342022c19f008a) (w 0x10244e582890532 0xa740028a090c4a 0xe840e7884708aa 0x22bc025804482ff)) (q (w 0x276c1f183cb00a6 0x11ac14e817f032a 0xe8415481cf089e 0x104c1ee8288808b) (w 0xfbc13e88868097 0x11ac0bfc46f0096 0x276c0e2844f108e 0x14c0ca88af0792))))) (q (q (q (q (w 0xf440c08625000a 0x656022871b0742 0x6620e7c9890331 0x5fa14ec44f038e) (w 0x276c0e7829d08e2 0x604312819f07fe 0x11438d83a107a2 0x9840cc417f832a)) (q (w 0x73e03e84bc832b 0x18aa14ec1fd03f2 0x12a0bfc17f085a 0x1c6c312862b1012) (w 0xe840bf8405008a 0x5fe1f08288808b 0x1692108c211069d 0x1e0a154c3990e46))) (q (q (w 0xd4c2eb432f861a 0x2440e943e38ce6 0x1152238c1e70892 0xad44214539860a) (w 0x2ec30f45878692 0x1e0e022862c8e47 0x20ce1a482b50925 0x214613082650c31)) (q (w 0x203242bc0650cc1 0xcf44dd48d1852a 0x26ee03589f491eb 0x16a2432c38f10c9) (w 0x12b449445a9801e 0x208e1c688229253 0x1d1a44ac38f1129 0xa044784747871e)))) (q (q (q (w 0xc461c983108503 0x24aa478c4ad12fd 0x50c4d7492b8726 0x12e1da804a92ff) (w 0x246a292c7ad0a49 0xe342d34287850e 0x1676256859c8b4f 0x21022b6c38d0ad9)) (q (w 0x12bc3de484184fa 0x77e25781de8f7b 0xf5248dc13d134d 0xe4443e43d58756) (w 0x1486258852090fb 0x236a40bc38d102d 0xe2c19f48db84fa 0x2176257885c867f))) (q (q (w 0x113a197c38b065d 0x225a1c5c84708fa 0x9543de4897804e 0x1a324d7c68d134f) (w 0xe8442a49c186da 0xe641e048558e36 0x27d614683c293e7 0xa14502c3b510d1)) (q (w 0x283420142858762 0x272c2134a07880a 0x3c2aa4427880a 0x28263738009001a) (w 0x282e35f84590d85 0x10b2506c2d31079 0x1d8424e4a0f883e 0xae401c4761912a))))))) (q (q (q (q (q (q (w 0x15e17780568073 0x10f2177c7230ba1 0x11e44864723861a 0x1b8c22c86ea921b) (w 0x3c0a54a118dce 0x284e1d88009001a 0x11ea50ac00f0289 0x139c2894337866e)) (q (w 0x144e22c867288f7 0x240a1f1c3e30cc5 0x24d41f549038672 0x285e191844c926b) (w 0x154a50cc3231075 0x11e4253455385b2 0x12b42ca892888f3 0xd6c211849c8b2b))) (q (q (w 0x1c742a685930847 0x167c24d4a1b8e76 0x287e1ef842e943b 0x18a2510c28d0c39) (w 0x1fba022c62d008a 0xbfa027c04f00a6 0x289614a8a23824a 0x177c1c981250ba1)) (q (w 0x289c01585ea944f 0xdac2f283690512 0x28a61b082f8944f 0xda4144895f144d) (w 0x1fb2513c36b0bca 0x49409182fd05d2 0xe3c2e888050bca 0xd3a402ca270bc2)))) (q (q (q (w 0x48614982ff0242 0x1744513c1310b55 0x201640285dd072a 0x51a26bc4d71251) (w 0x18f2494c00f0012 0x1a94007800d0012 0x1a9c0b386608c7b 0x28b606f86009457)) (q (w 0x237a517c11b0e8e 0xed42144a3187b6 0x119c2464a338766 0x28b60788a2c946b) (w 0x28de057809f0bbd 0x17ca263c167098d 0x187251cc0e701e2 0x17ea51dc38d071e))) (q (q (w 0x28433d4a3d81c2 0x198a51fc5d90c32 0x290651b85d70142 0x290e0b3809f0bcd) (w 0x148a522c7811045 0x1b5c006800f0012 0x292615a870a948f 0x22c0a482d50b0d)) (q (w 0x28643858451078e 0x292414483391012 0xc8c40788070fde 0x21b61ca886c9497) (w 0x2422526c0af03f9 0x115c3e0490981be 0x1634241874d0782 0x279a3e0c58b098a))))) (q (q (q (q (w 0x86413649e78326 0x6de0db81fe949f 0x122a4d5c30d1355 0x1c02528c3b70766) (w 0x12bc3b04a538962 0x724228476184aa 0x2956045834c8393 0x127a3aec75d06b9)) (q (w 0xad42174a57895e 0x1adc17c828914b3 0x1164231890e94b7 0x297e12984c294bb) (w 0x58622c846302c1 0xb544184a618936 0x298e03487b49063 0xfd2439c05910e5))) (q (q (w 0x3b42594a658fba 0x12361ed848c94cf 0xbf2206c4e50819 0x10ba272c42d07fe) (w 0x12aa534c6bd0f2e 0x9fc52d496d92da 0xb2c2034a5b908a 0x164c50e4a6b8826)) (q (w 0x104c1678406943b 0x1db4169850094db 0x1154423832a94df 0x1de43c0842294e3) (w 0x29ce05584b28847 0xa2253ac5471045 0xccc2324a77852e 0x236622b88d888cb)))) (q (q (q (w 0x245a53cc36d0a01 0x29ee16987138e26 0xf6247dc28b11f5 0x29f61e083c50562) (w 0x99c53fc1310b75 0x1c4e1d087129503 0x2a0e0d5811703fd 0x12ec533c0e914cd)) (q (w 0x29ce0528a72950b 0x1af23f1c18d0fc5 0x11942214a87929a 0xe844e44465887e) (w 0xe6c22e843e9513 0x12fa22ec557029a 0x17fa545c05f00b6 0x1d8a546c2490706))) (q (q (w 0x187a547c42f07ba 0x99430f4a919482 0x89411384de9527 0x10bc21088e8844f) (w 0x63411b4421885a 0x8dc040892c91d3 0x71445a4a958476 0x2a6654a826c952f)) (q (w 0x103a1c3c387081d 0x28041fc8a9b85c6 0x8ec071874a953b 0x1f7454e4a9f846e) (w 0x17fc2b98a9f0a1a 0x2a5c12e84c3072e 0x7bc31f86b503aa 0x19ec0c684951502)))))) (q (q (q (q (q (w 0x10743f5425d8866 0x11bc12e8451094e 0x1adc50f84df038a 0x17fa12ec8d51502) (w 0x1fae35b8249070a 0x19ec3f58a0f04b9 0x8543aa425d91aa 0x19ec3be84ed035a)) (q (w 0xb8c2b9840e8eab 0x1fae50083f90986 0x20b43f1856b0366 0x1ad43aa86bf0732) (w 0x19ec0c684950c7e 0x107c50f84de8eab 0x2a041ed88f910d6 0x20b42b583f891f3))) (q (q (w 0x15a453e4a9d8732 0xf02550c4c3153f 0x2a540c681a514ba 0x102c1e9849b08b2) (w 0x9b435e842d085e 0x145c2c984cb0b1a 0x1ae438e84ab0b46 0x2a040f7863f0d6a)) (q (w 0x1b0433d824b095e 0x37c1b785fe94bb 0x2024489842c9547 0x1af41d086b711aa) (w 0x2984500491394ba 0x143428487dd0b26 0x63412584af0476 0x1acc1bb85fe8a13)))) (q (q (q (w 0x99430f80f101be 0x1af446a859f0a12 0x1adc35a89130d76 0x1b0433d8a810c7e) (w 0x244e3618a5d0772 0x282c35e871d1439 0x1b0c12584af1226 0x1af2489c6c10cf6)) (q (w 0x1c4c50ec84114b6 0x994537876d0a02 0x1492389c9131502 0x210452d880906c2) (w 0x2a04132876d0a02 0x1c4c48986bd0746 0x187c551850094bb 0x1ad42cf850904ca))) (q (q (w 0x1af433d8a810c7e 0x1c4c35d8a5d0772 0x142648986c10d86 0x177a389c2650a01) (w 0x9b42dd82230272 0x135e12584af09ae 0x1afa489c3690511 0x1b0c360850909ae)) (q (w 0x1943a344d78cf6 0x297609b85ba8a13 0x153c39981a70235 0x1acc07888650eba) (w 0x218452d82bd05a6 0x13843a348618496 0x218434f8065095e 0xf94209891289c3))))) (q (q (q (q (w 0x1384359842f085a 0x135c361867b0d6e 0x138654082650c3e 0x1adc270894711dd) (w 0x29a2270c6bd09ae 0x1db42808a1d0772 0x135c270826514de 0x108426f44e19502)) (q (w 0x27e41d188531012 0x1adc53486bd0772 0x214e27084d71502 0x10b41cc840b13f9) (w 0x12bc35f86bd14d2 0x1aec26b867b0d86 0x1082429c85309c2 0x29fc280486186d2))) (q (q (w 0xee442084249227 0x1af4534842d10c2 0x99448986b70eda 0x2a0426b84e110a6) (w 0x53226bca87084b 0x6f43a384e19516 0x1cec41b84c90366 0x12c431f86b50d22)) (q (w 0xa22429c0f1031a 0x2a5c40484df07d2 0x1e6412e841f0746 0x1afc35e842d085e) (w 0x19ec54086b710a6 0x109436084d70d76 0x241a12eca811526 0xdb435948538396)))) (q (q (q (w 0x219212ec42504ba 0x19434f82fd057a 0x99430f874700b2 0x15143868a810cf6) (w 0x2186212836d0d66 0x1af43aa88f90d71 0x29742ff47558d76 0x10941cf87550492)) (q (w 0x219612e84d70cf6 0x8541d1848d0d79 0x119c546826d0eaa 0x135c212867b10ca) (w 0x123612e88610a2e 0xbfc35c83d31231 0x19434f886b0852 0x1c84264874700b2))) (q (q (w 0x3c411d850d0a1e 0x89c3c5450d831a 0x1f941d14227883e 0x143e35b89c30ec6) (w 0x1aec33d850d1525 0x89c28786bf0d66 0x109426b86bd1502 0xdb412e848d04d6)) (q (w 0x236c3b14227884a 0x89c3898a8084bb 0xfda113c42506da 0x9943b6426b90e6) (w 0x123610d85f8884b 0x3d20e1c6570385 0x6aa07ac4b909a2 0xd1225cc11d0e7a))))))))) (q (q (q (q (q (q (q (q (w 0x70a268c26f04e6 0x95a0e1c1410102 0x106c203425788f6 0x11ee12a85fc8837) (w 0x79226bc28d0a21 0x106a224c4490896 0x164495441b8326 0x143e18688948a1b)) (q (w 0x185a32bc05f1301 0x25dc2eb467b90ae 0x190c07a473d8f96 0x290405185d08eab) (w 0x64c4ec4857867a 0x2196032811c90c3 0x3449448738142 0x241e48a840291f3))) (q (q (w 0x244e2e5821b0b69 0x245630582550e05 0x246630580e10d99 0x262a494c0410321) (w 0x1c3c40e497794ea 0x27f60d688349387 0x287635080e70bf9 0x25b426481a70e8d)) (q (w 0x296e078824b0e76 0x18bc30b821b0ca1 0x29861ed849294bb 0x422534c4c91315) (w 0x16a2084c005000e 0x3c432e4a6f83ce 0x1f363e686fa951b 0x296a549c0811515)))) (q (q (q (w 0x14c41814a5b895e 0x6e441a430389e2 0x2a5e1cb83c48a63 0x2a8e115846b091d) (w 0xf124fac16713e9 0xf425f4aa5851a 0x1236246860e807b 0x2a9e330821b0d5d)) (q (w 0x34004800f0aa1 0xa2420b89068aa3 0x8f60c6823c920f 0x29c2554c16713e5) (w 0x63437b4aab8b52 0x19430c4aad8d0e 0x37c2d64aaf8cf2 0x284c5554ab18b6e))) (q (q (w 0x243224aab801e 0x17ba007c00f001a 0x275443a4ab38142 0x3e363800e956b) (w 0x2ade4bc819f115d 0x27562ee89d51021 0x184435880651315 0x2aee16989169573)) (q (w 0x2ad255ec5a90ef9 0x10445034ab593a6 0x1d3e19c874e940f 0x1b4a55fc33908f9) (w 0xbfa560c68d01e2 0x15403a4ac380ce 0x16f407885b680ab 0xa7c1a74ac58232))))) (q (q (q (q (w 0x1a340c686fc958f 0x2b2e0cb84089593 0x2600680091429 0x19f20e9c1e703a5) (w 0x5ea50ac5fb01c2 0x2a2c27e4acd8062 0x15dc38a8600959f 0x1546302855095a3)) (q (w 0x15a01cc1870071 0xecc52540578346 0x215e0f788569497 0x582486c15b1219) (w 0xeb420641618286 0xe461c88872881b 0xe1a3aac6930ea9 0x5040d74387875a))) (q (q (w 0x10860ae8420835f 0x27fa439c39513a5 0xebc0b049d3871a 0x67e0cf88f882c3) (w 0x189a4ffc15f0eed 0x2842bb4a219442 0x2b56073861095a7 0x2542268c4d10d21)) (q (w 0x2b4c30549518006 0x1af434385eb0c56 0x204e127881295a7 0x5b245fc8bf0511) (w 0x138c3a584ef0002 0xeb450040018282 0x6ac0ec80010752 0x1d9c0c6823d0476)))) (q (q (q (w 0x136426e850b0ad6 0x275430e400181e2 0x28e4516862082db 0x109e0a3842689bb) (w 0x5ea271c0bf0ef5 0x1d3c55f821302ae 0x1d3e19c845089df 0xe8a4eac067126d)) (q (w 0x72c19484550fce 0x25c43a82ee957f 0x2b5e18c845085df 0xf60a680170079) (w 0x243256cc7990511 0x67650387d5033a 0x54c0a487d50715 0x10b2486c14b028e))) (q (q (w 0x281e43882f905d6 0x14e23fcc2230ff1 0x2fc4034539835a 0x2b76406839e95b7) (w 0x2b7e31583930d79 0x28ec31083950d41 0x29da570c2651477 0x1e744208a7786d2)) (q (w 0x9943b687b50eda 0x2b8c03485ae95c7 0x89c1c982650eda 0xb2441e4ae384c2) (w 0x2b9e062897295cb 0xe543524ae995c6 0xc5c14d4aeb8c4a 0x1a9a14dc83b069e)))))) (q (q (q (q (q (w 0xa6a41dc627072a 0x3145748aeb06d6 0xe54355429b95c6 0x99414d4ae38c56) (w 0x17441ca85dc8537 0x1c4e14d871295d3 0x2bb6364838f0c4d 0x2bbe369838f0c61)) (q (w 0x31414d89731475 0xe3c363429b8e26 0x99414d47138c4a 0xe361c685bc8537) (w 0x17ea578c7a111d1 0xe5435849af935e 0x1e843de4af38c62 0xe3c32249af935e))) (q (q (w 0xe3c31546458a2a 0x11b456b4af58d9a 0x2bde39782f895af 0xe3c2e84af98526) (w 0x1cbc3944afb8bc2 0xe3c33e4729868e 0x57412f830e8e5f 0xe4c28a425f8ec6)) (q (w 0xda4196430f8eb6 0xa6c29a432d86ce 0x18a2271cadf09c6 0x201257ec6cb071e) (w 0x138c57a4aff8272 0x2b7c3ed828889c7 0xdac27182d50dbe 0xe5435644e386d2)))) (q (q (q (w 0x18a41ca86a89603 0x2c06580862c9607 0x26ba271c4e315c5 0xe3c31649af8446) (w 0x138c57a4b058d9e 0x271421744e384ca 0xc3c16a82f9160f 0xc3e28084e30536)) (q (w 0xac4d78aff00e1 0x2bfe1b7862d0f8e 0x2afc228808909dd 0x1ea457f81cb0652) (w 0x1dac187800b0536 0xa2413082270726 0x138c4208a7906d2 0xa244a0879d0a02))) (q (q (w 0x1404420879d06d2 0x257c144430f89c6 0xda421783b309df 0xc3c271895f86d6) (w 0xd24394864494f3 0x1fa414980bf0c8b 0xa6c389830f0ec6 0x98439788508e53)) (q (w 0x10b4176858e8e5f 0xd32428ca070526 0x223619a8339111a 0x2144446864b1285) (w 0xc3c53c87290e26 0xb5c4864abf89c6 0x1f6c49180bf15ff 0x88c57d4b098fd2))))) (q (q (q (q (w 0x14741a6826d0176 0x127c144859b066a 0x2c24216840b0826 0x92c38984a90f4a) (w 0xa6c3948aef0e5e 0x2afc271830f14f2 0x2afe09b879a8e5f 0xa2257dc29310ee)) (q (w 0x223457d8b098c96 0x29e438987290e5e 0xc3e18784e30536 0x3603380550019) (w 0xc3a02aca330ec5 0x1096212830f84ca 0x20cc22b89af0f4d 0x8341048ae908a2))) (q (q (w 0x984191834d0176 0xc3c5798a3b084a 0x8364d9842e8413 0x11644d788050176) (w 0x82458082810f4e 0xda41b5828909c6 0x2bcc1b7842515d6 0x9841878a3b06da)) (q (w 0x2354144420984ca 0x1e7456f836b06d2 0x24da187c2090a02 0x994187442580da) (w 0x263c0a5899e861f 0x134271c29f12ae 0x1cac14f872985fe 0xa6e18782090536)))) (q (q (q (w 0x2ba422c8261135d 0xd3c38580bb1602 0xdbc57982890532 0x1e9c1b6836b06d2) (w 0xa6c187820915d6 0x1c2c476472f84ca 0xda4144829907c2 0x1cbc528836d06d6)) (q (w 0x16e2104c30f0412 0x824570430f871a 0x8441e742098536 0x198214dc3dd0532) (w 0xe361048617072a 0xe4c33143958436 0x18b2397c2090c2e 0x1dac50584590726))) (q (q (w 0x185c1c78664911b 0x1c64271438f8412 0xe3a49bc72b05ae 0x86c39749578436) (w 0x267e42b8a908e5f 0x1cac43782cd09c5 0x1e9c1408ae2859b 0x2b8a4d7c39509c7)) (q (w 0x161c2174a7991aa 0x2b863db84829523 0xc144d485790b12 0x11642548ae31522) (w 0x2c0c41d836d15e6 0x2bac1b4828914f2 0x26bc58084e306d6 0xdac57583690512))))))) (q (q (q (q (q (q (w 0xe942c844e386da 0x20cc249836107c2 0xdb41ca87a70502 0x2bac1b4836b0512) (w 0x5da1cac21509c6 0xf3c15d87af0046 0x21e4241402387ba 0x15e4283858903fa)) (q (w 0x16441cb843d0b02 0xc141b080970046 0x12a414c8349069e 0x2b820bbc36d0412) (w 0x102c24c85990b16 0x12a454883610806 0xdb4579845902ee 0xdac57583690512))) (q (q (w 0xa2c2634579871a 0x16661a68349012e 0x5dc1d2857915c5 0xda41b58289071a) (w 0x11641ca84e315d6 0x5de580836d15e6 0x161c1d283610b21 0x1e9c14087f507c2)) (q (w 0xdac144836d02ee 0x5de2718aeb06d2 0xdac4af86df09dd 0x10ba0bbc17706d2) (w 0xda41b582891492 0x2b8c0bb83230f5a 0x1eb44b18288871b 0xdac0bb838d0646)))) (q (q (q (w 0xe4c2f9417786d2 0xe360bb836f0bfe 0xe343b5872f134d 0xe360bb836d111a) (w 0x1ea41b6828115bd 0xda41b58289071a 0x14921c6c1770f3a 0x10bc1d182b51452)) (q (w 0xe4e1b4836d11aa 0xe4c1caca591019 0xdac3ce82890eda 0x2b7c0bb838d06d2) (w 0x60c117438d82ee 0x124c24581eb01aa 0x82414a83e10576 0xe344a18ade8307))) (q (q (w 0x5dc1b4836b0f3a 0x1cac174886e82ef 0x28ec280838d90a2 0x1d8c57a84e382ee) (w 0x1c4c2808a3b1246 0x1f3c2cd44ef82ee 0x10b404b840b0932 0x24dc1a6895715da)) (q (w 0x12a43258289066a 0x2bbc22c838f0a02 0x28ec3d287130ec6 0x248c2778af502ee) (w 0x5dc58285011476 0x12a614987628933 0x138c3b1837f1295 0x5dc3898a3b0a02))))) (q (q (q (q (w 0x157a271c17715ea 0xe5c14581ad02ce 0xce4404834908a2 0x1c4c32582890632) (w 0x2bb43d28957071e 0x28ec24c84e3126e 0x1642271c1770a02 0x5dc57a44ef929e)) (q (w 0x1c6432244e389c6 0x138c149895d0fd2 0x5dc51d85010932 0x123c19c8b088933) (w 0x5dc3898499042a 0xd3419a8b0889c7 0x158c28381fd012e 0xe3c38981670782))) (q (q (w 0xe6427181770a02 0xf4c57e8aed160a 0xb34389876311da 0x140451d84990e32) (w 0x240c3ff44e382ee 0xb34389876309c6 0x140451d84990e32 0x192c57a44e382ee)) (q (w 0xe8c27188090512 0x140451d8719059a 0x100a271c1770e26 0xa24174856385da) (w 0xcd42cc45798672 0x123c10a864b0512 0xe94576838f0af2 0xf4c51d84e3126e)))) (q (q (q (w 0x1d8c280849911da 0x157a2ccc1770e26 0xe5c1458215035a 0x20241a4848f08a2) (w 0x192c14483190672 0x2bb41c7871302ce 0x140451d8499126e 0x2bd4271859902ee)) (q (w 0x13b443b438f82ee 0x31a271c13501a6 0x25743f484e30e32 0x28ec104838f1246) (w 0x5de0bb85010932 0x1c5a1c7c1670e99 0x1bac508860504aa 0x1406097873c8933))) (q (q (w 0x1d322afc1770412 0x28443de45998362 0x1bac3028a1704aa 0xdbc14483b1076e) (w 0xdb42af836b06d2 0x5dc098830e8abf 0x1d922cdc55f061f 0x166e2cd88010fe2)) (q (w 0x4c42cd838d0b8d 0x98c12f438d82ee 0x1d8c02a815f076e 0x1560bb838d0706) (w 0x97e337838f0ddd 0x25121c6c1310b95 0x19160bb838f817a 0x5240a987630715)))))) (q (q (q (q (q (w 0x1c64322814b0c8e 0x191e0bb859b084a 0x16b2389c8a502ed 0x1c5e4f585cd134e) (w 0x192c14483350e25 0xe9427787128e5f 0x191c3978763126e 0x4c42e0859b00aa)) (q (w 0x544213405582ee 0x1562af805482a3 0x23d4213c2631501 0x13be0bb820900aa) (w 0x9543b789530931 0x1bac30280a306a6 0xedc35b86e70cd2 0x13bc1b687f10762))) (q (q (w 0x4ac097873d100a 0x15602a81770412 0xc3a24cc26302ed 0x109c02a81770242) (w 0x48647a81770412 0x5dc277c1231365 0x166e09885c68abf 0x1542af842f02ee)) (q (w 0x5460a581508abf 0x157c0bb81311005 0x157c1c981208abf 0xe54090439380aa) (w 0xe4e1c980550abe 0x157c02a8a2502ed 0x4941b082fc872b 0xdb413f81770a4a)))) (q (q (q (w 0x157c02a83950746 0x25d40a543958242 0x223c212883d023e 0x9f40bb82d30fa6) (w 0xe54090855f00aa 0x47e090836d0726 0x1540bb81250055 0x4943e940558abe)) (q (w 0x4c409587168727 0x8240bb812f0e7a 0x4841b680550e02 0x201c4014055823e) (w 0xc3c0bb81230262 0x4864d0870a823f 0xc64247875108a5 0x1b4008439588d2))) (q (q (w 0xe541c482e905fa 0x5dc09581310412 0x1c6416683a30c8a 0x1fb2008c055023e) (w 0x5440a5812311ce 0x1c6424c8011084a 0x191408f8a5102ee 0x5dc104842700aa)) (q (w 0x250c2e3401191ea 0x5dc1b4836b0262 0x46008805514a2 0x123c0c287fd089d) (w 0x56411787b2859b 0xfec17c436b82be 0x1d8c0c182b50746 0x122c0f482cd094e))))) (q (q (q (q (w 0x8240bb812f06d6 0x47c008805508ce 0x23b427787f08023 0x4bc187836d06d6) (w 0x4c4401820902ee 0x47e008805502ee 0x248c389894f0fed 0x5dc097836b023e)) (q (w 0x109c00880550412 0x60e47a81770412 0x23b43f882b51445 0x5dc097836b0022) (w 0x47c0c1836d0412 0x28cc4a1401180aa 0x47e4fc8a3080ab 0x3f607e81010a69))) (q (q (w 0x21a2080c6df0511 0x2b5436941778822 0x8260088a5c8307 0x16f2187c4ad0e01) (w 0x18a21b5c0111056 0xe56310861d102e 0x151c00880f106b5 0x25c18284258e2a)) (q (w 0xb0c51c875c884f 0x93c3ae44538022 0x286a24cc01101ce 0xe222afc01113fa) (w 0x230c1d082ed1012 0x93c257855e8b83 0x1a8409585fd143a 0x12642d646058d62)))) (q (q (q (w 0x16f42e282c3031a 0x1d7224cc6050262 0x60c56482c30f42 0x181424c86fd0da6) (w 0x126609580110462 0xcd4302c64b0711 0x21dc322c5c11086 0x296a24cc4990256)) (q (w 0x1a8430e86478022 0x28e42af47138d62 0x114a38bc4af0496 0x126438b4453831a) (w 0x1ee43af8a2e8e2f 0x18040088a2d00ca 0x1c4c38b86210d96 0x1e8422947178932))) (q (q (w 0x1c4c38b86d30dfa 0x114e43b86450932 0x44527809f0e21 0x1c4609b85b88c8b) (w 0x28122afc24b0abd 0x1dc421147138762 0x3c428484d90a16 0x4412584af0b5e)) (q (w 0x1c442e681370b7a 0x114e2298499026e 0x1d7224cc305102d 0x151c4e947178586) (w 0x59c27a81aa8e5f 0x10544ed44f58022 0x1d76217842d07ce 0x166a3b2c3e71201)))))))) (q (q (q (q (q (q (q (w 0x1dae229862b08a6 0x157a3b6c7ad117d 0x114c187876b01e2 0x122a187c4530d9a) (w 0xdf41c08a5102fe 0x123c10a88f682ff 0x14742afc49d08ae 0x4441687790956)) (q (w 0x165a187c30f0496 0x29443ff45978116 0xc3e257830e8ed7 0xd2424583c70899) (w 0x114c18787028edf 0x88c0c68752861f 0x17f42ee86a90492 0x1822229c6af143a))) (q (q (w 0x1d4e008881712de 0xe3c1a680c31329 0x20b43c08752871f 0xc142de87538022) (w 0x1e761d1838f0ee3 0x114c3ce87710ed9 0xdfc09782310262 0x114e187838306f6)) (q (w 0x1dc61e782110045 0x22423cec3dd0532 0xdac41680970f02 0x443508a1d0c3a) (w 0x1774111888a86d7 0x1e9600886af0bfa 0x18a41a6809715a1 0x28e43a989d3060a)))) (q (q (q (w 0x1cec264882d0f02 0x17dc30047538022 0x14743a986d10bc2 0x17de3d280110956) (w 0x4e41b587530b79 0xc3c1c184530bee 0x114e25886ae86d7 0x1f3407382490e2d)) (q (w 0x8c4258860f0df6 0x12c436845f78022 0x26cc21385868e2f 0x17de2fb8716884f) (w 0xc3c1c1836b08a6 0x1d4e008871c86d7 0xec40ac83b311bd 0x265404584548f4b))) (q (q (w 0x141408c47a7869a 0x13bc3ab47a98022 0x1cf439f826c89df 0x99400884ab0a3a) (w 0x1da414484ef025e 0xdac118837f06f6 0x86c3a547b3861e 0x1da427787628f73)) (q (w 0xc3c11887b314a6 0x88c17747b386d6 0x18bc1248a5d04da 0xd3404b882b0be6) (w 0x1e0428e835b060a 0x28e419e882d0956 0x109a177c7b30022 0x1da43ab876307ba))))) (q (q (q (q (w 0x1ecc1778a530f0e 0xe0c1b5830f0462 0x7743dc42ef861e 0x147403e810d04da) (w 0x12ac43a883509a6 0x7760088249105a 0x1b1c3b184ef0d99 0x28b40ee433d861e)) (q (w 0xe0c300833d0c42 0xbbc36286d10e2e 0x7761b5830f0866 0x138c22782050599) (w 0x1d8c1f089b30746 0x119c2458a5109da 0xb3618781dd040b 0x18aa177c467109d))) (q (q (w 0x25c09186cd084a 0x29443b183e51366 0x161c18284670916 0x122c27682cd05de) (w 0x77618781dd08ce 0xb363d3876d0745 0x23041a7802d0791 0xa22177c3a10532)) (q (w 0x104438988cf118e 0x1eb424c86da861f 0x12c4384433d8d4a 0x29144164427895e) (w 0xd244a488428933 0x21dc30283351012 0x194600886508ed3 0x109c130873d122a)))) (q (q (q (w 0x18c453a8ab88f4f 0x1eb635886110dfa 0x1da40ee87a70d0d 0x17f440b86088f4f) (w 0x20b43c0835b01c2 0x1ac23d9c011072a 0x4e42e3447b88f6 0x1e9e3b487a70f73)) (q (w 0xa16142864b11e5 0x20723e6c3351085 0x127422b848f042a 0x153c2a2851d0b26) (w 0xb0c257825506b2 0x19e4342868d0bf6 0x1eca3e7c0110cfa 0x1fd6421830504c6))) (q (q (w 0x207409c82190bc1 0x199438e85170b7a 0x443fa86d30c02 0x210c18287cf04c2) (w 0x21dc3d381dd1042 0x98c25787ac8c03 0x1fd625786d28e3b 0x7743e786010e3a)) (q (w 0x21dc4108843060a 0x225430e46018f4e 0x2254314471d8bfa 0xd6438e82c30c12) (w 0x98c343471d8022 0x17ac10c866e8f9f 0x115c3b747f7903a 0x1de438e849d060a)))))) (q (q (q (q (q (w 0x1fdc28b85190a8a 0x1eb4257860b04aa 0x1a1c2e3813904c2 0x1e9c30081dd0f9e) (w 0x20b22a2c6010d9a 0x1e043818011095e 0x210c18287cf0e3a 0x21dc0ee85450d9a)) (q (w 0x59c2da45458c02 0x1d8431546018b86 0x1da439b876a8e3b 0x1f344a7838905da) (w 0x29442a285c11086 0x27c22a2c8770f4e 0x2e446245c194aa 0x1d3e19a874e8e6f))) (q (q (w 0x1e923b0c8d51305 0xe0446a828904c2 0x1cbc08d476986fa 0x1a043b0472f8022) (w 0x22023b0c1dd0a8a 0x441a6834f060a 0x15143b487608edf 0x19e440b86848ec3)) (q (w 0x1ec404b820c8ed3 0x4dc4e78011084e 0xcf44c1812b072a 0x202429283050a8a) (w 0x8363b084270746 0x29443d3c9411305 0x8362a2820d0f5b 0x1f41c581d50979)))) (q (q (q (w 0x13143a681fd035a 0x19942d1821b02ce 0x1b1421986d104c2 0x1fd4364867d0c86) (w 0xe8c10687ad0022 0x8362a281dd0ec2 0x187433089d10bb9 0xe043b647618022)) (q (w 0x62412147cf86fa 0x1aac40b86f68fef 0x15143e78305084e 0x229c4c147cf841a) (w 0x5fc3b68a51088a 0x21920bfc37d0702 0x19bc31585eb013e 0x5fc3e744458022))) (q (q (w 0x5fe10686cd0a8a 0xb0c40b889d05e9 0x25c43247cf8022 0x1942a7876f0e66) (w 0xe56008839506b2 0xc1422a81350b81 0x98c37b82c3072a 0x77434386ab0746)) (q (w 0x27742a2820d02fe 0x8340ee868704c2 0x16da0bfc20d0d9a 0x7742a2820d826e) (w 0x112c4258358872b 0x4412185c1060a 0x16d452188728897 0x112c0c481ab0b5e))))) (q (q (q (q (w 0x16943b087810ece 0x4dc00889cf105a 0x4442138113026a 0x9844c1826305de) (w 0xdf41ca817f0e26 0x1f02088c5450702 0x290c31341138436 0x20e40fc817f82ce)) (q (w 0xdf600885a3098a 0x25041c0c1370b8d 0x4442a28a511306 0x1bbc0b3866e8223) (w 0x112e09b85bc872b 0x205a088c1110a8a 0x19f4102868b0962 0xdec16683050d0a))) (q (q (w 0x13bc13342cd86fe 0xf9434344ef8d0e 0x13bc3b145458916 0x44433c82cd0d02) (w 0x27c30e42cd83ba 0x4e409881fd0bba 0x28ac25585b90a0e 0x1aac00886610f3a)) (q (w 0x1a942298aa70ec6 0x1e743b144ef8222 0x12c419e45c18f4a 0x168a19ec6c70dce) (w 0x14b43e745a38022 0x14e41be46e78b4a 0xd3a1bec3a30f66 0x6b404b844f1196)))) (q (q (q (w 0x59c262874d03fa 0xdf409c85c30b46 0x21921bec21b0746 0x16f2282c0110a0a) (w 0x141404f85e10272 0xdf431086c902ce 0x194397437d8436 0x183c37d862f01c2)) (q (w 0x13bc131837d0da2 0xb342e0833d0ec6 0x12c42e5433d8222 0x25dc37d437d8262) (w 0x14e603284b10c1e 0xcf438b837d0f0e 0x48c30b433d89de 0x1e041828823069a))) (q (q (w 0x19b4258882d102e 0xcf433286730bf2 0x1b3219ec01109de 0xc1452986f7102e) (w 0x13bc1bd837f0eda 0x23222e0c111067a 0xd3422a8507012e 0x4440b83050956)) (q (w 0x1c4e1d1821b0dee 0x183c37d84990c5d 0x1b3452987130022 0x13bc19e82cd04c6) (w 0xcf619e866f0b82 0xdfc1da82ef0511 0x4441d088c31162 0x1d5c1f48a1285df))))))) (q (q (q (q (q (q (w 0xc3c434825904b6 0xdec1bf8411050a 0x1ee42f542858222 0x141424cc09f061f) (w 0x1bbc315821b02ce 0xa14355859b0e02 0x19bc19e82ef059a 0xcf417782cd050a)) (q (w 0x44e0b38112850b 0xa1608883830509 0x157219ec0110dcd 0x284c55e44ef8022) (w 0x44410282848abb 0xff40848242840b 0x7a409189ed018e 0x26cc193844909c6))) (q (q (w 0xb343b1848b0b0e 0x27241d882ef08ce 0xe0c0888285040a 0x12c43b441098222) (w 0xe3c55741e98d16 0x7a41d18305067a 0x1a1434584b10f3a 0x1a043b186870cf2)) (q (w 0x7a60ee867d0222 0x7a60f482610211 0x7a4088894d0d0d 0x7a6084826103ba) (w 0x1a0423385450ec5 0x98408881e903ba 0x1f3415541098212 0x462088c1091086)))) (q (q (q (w 0x4408e41198022 0x46e008811a823b 0xd6a0eec01106b9 0x441ac41e98022) (w 0xa160088342840b 0xd02155c0110689 0x441af42cd8022 0xbd600882f485df)) (q (w 0x167219ec0110f61 0x442bb43418022 0xd1600888388687 0x20b21acc0110955) (w 0x4439d435b8022 0xd7e00885a486bb 0x280a028c01100a1 0x4441b438f8022))) (q (q (w 0x112600888748763 0x217221cc0110871 0x444b744ab8022 0xaa600882a889c7) (w 0x28ba2a2c0110b41 0x442ca45778022 0x167600888348b2b 0x1f8a2d0c0111211)) (q (w 0x4421145a58022 0x17060088a9c8847 0x14c2340c01112d9 0x4425c45318022) (w 0x1b9e0088ad08973 0x2b12389c01115a5 0x44243473b8022 0x1d860088ab4890f))))) (q (q (q (q (w 0x20aa268c01109a1 0x4443247698022 0x1db6534835c8023 0x12bc411854d06b9) (w 0x211417588848edf 0x1b8c4b342eb885a 0x4463f881108dc7 0x1b8e37184af0e0d)) (q (w 0x185a3cec53f0509 0x1b0a3d2ca41133e 0x12bc31847b1895e 0x1f0625786748f67) (w 0x1bd23e6c4af0be1 0x12bc37547cf895e 0xa3429582f48dd7 0x1f8e25786b08a57))) (q (q (w 0x1f323fec4150859 0x2bc05087c10452 0x10a423488488fff 0x12bc37e48018916) (w 0x1ff43f98a129007 0xe244048469066a 0x21dc40083e70c96 0x1fce37186eb0216)) (q (w 0x1fcc1d188091611 0x42c43b880107b6 0xd22085c6e30dd6 0x18423f9c2f9129e) (w 0x1bac3d384af0216 0x1dce3b982aa8217 0x1bac08589410fe1 0x1e9e3c4848a8217)))) (q (q (q (w 0x42c400c46714a2 0x1c5451e46e38dc6 0x235c17748058232 0x7ae0f5822e9057) (w 0xc6a416c9c70ec5 0x26cc1f5431b817e 0x20d606f811a87d7 0x26406780790231)) (q (w 0x20de264835c80f3 0xd6a41cc1390b91 0x6341d8483b8ef2 0x136c2628a4c9093) (w 0x15b61cb856c9097 0x18ba427c30d09dd 0xe6437d485193f6 0x21962a382ee90bb))) (q (q (w 0xc3a437c39910f9 0x1bac476487590f6 0x109c4ee810b0866 0x4ec3ff802e90f3) (w 0xa2419d89830f66 0x1fd4145832f05d2 0xf9442282bd0fe2 0x1bac47787b110f2)) (q (w 0x2774213810b0866 0x28c13287c0805f 0xcbc017812f0f9a 0x1fc415e87f50516) (w 0x10cc37588ef108a 0x1ec443c83e50216 0x17ea017c9dd084e 0x15dc4c587c104c2)))))) (q (q (q (q (q (w 0x1eca19dc7f51256 0x260c02c833b024a 0x109c43c83e50fe2 0x1d219dc9dd0dd6) (w 0xbfc4e2802f004a 0x1ccc21680570676 0x220c18682050a9e 0x1fc442287f5057a)) (q (w 0x23bc43c83e51306 0x277408584330dd6 0xb6a012c7b1084e 0x4bc3d9402f85d2) (w 0x15e05180af0f9a 0x158a19dc4af0d19 0x10cc37588ef074a 0x158e21389dd0216))) (q (q (w 0x3343e0883f0f99 0x14f408687df0556 0x153c2a484d50996 0x18440c184e3067e) (w 0x1fd418684af0f42 0x33621389dd0216 0x2ae43d981310b99 0x15043998025095e)) (q (w 0x9843e080570556 0xa2419c80cd0676 0x1f3c146802f0ac6 0x1f8c21986eb11de) (w 0x1fd41868877004a 0x109c4ee810b0f62 0x33422b89aa821b 0x14ec2bd8acb0676)))) (q (q (q (w 0x15c19782ab057a 0x277408587f5061a 0x15e40664057884e 0x15c3e082610676) (w 0xa341d28877021a 0x10cc37588ef0f9e 0x1f8c21389dd0216 0x1fc202bc7b1004a)) (q (w 0x10cc37580570502 0x15e21389dd0216 0x1bac02b82811305 0x109c4ee810b0866) (w 0xc34437880280af 0xf4c1f287f10fea 0x943f187b1085e 0x10cc37588ef0f9e))) (q (q (w 0x15c21389dd0216 0x9419a88a4804b 0x1c64257865a80af 0x10cc14088ef0222) (w 0x109c4ee86eb0216 0xc6c112800d004a 0x1fcc40f88ed07ce 0x15c09d88ef0222)) (q (w 0x123c19a834d01a6 0xa0437589830672 0x109c0858433004a 0x131c3e0400d93ba) (w 0x123c04b8215001a 0x1f3c19a8339069a 0x1fcc14588ed07a6 0xa0437588ef0222))))) (q (q (q (q (w 0x109c0858433004a 0x260c3f8860513ba 0x1bac08584330502 0x21c2006c9dd084e) (w 0x25743ed829315fe 0xdb41bf87631246 0x960068a330e32 0xdb440089230ec5)) (q (w 0x96012800d14a2 0xbfc17c804d0a69 0xd241a7808d0e32 0x945298a510952) (w 0x12c43454025801a 0x15e2168a52809b 0x21c2066c4b10e09 0xdb402b841114b2))) (q (q (w 0x28cc006876306fe 0xc34366405794a6 0x26fc438410b8d7a 0x60e5198966821b) (w 0x171c02bc00d00ae 0xcbe1b6800c844b 0x282219dc4b10df5 0x12c42f7433f8962)) (q (w 0x12a6258860e884f 0x13b448581c913d1 0xc1408586ff08ce 0x204426c878103d2) (w 0x1b34529800d0d7a 0xf8449a41c98bd6 0x1bfc2338793030a 0x10942ba810b057a)))) (q (q (q (w 0x1af40e480a10d0e 0x17ac31580e1004a 0x182c36681390262 0xe0c02b8a530202) (w 0x341b6837b06fe 0x28c3394025844a 0xcfa02bc4b10bde 0x4060af815902ba)) (q (w 0x1bca0acc4b10ce5 0x94355415f8962 0x1bbc1cb87248393 0x119c40d844d0ace) (w 0xafc37f827b051e 0xc140858307058a 0x208c0f481dd0dee 0x136426d87810b1a))) (q (q (w 0x166c315891910ea 0x193c529847f0d7a 0x1d8c15786dd0d32 0x182c1b686cd0dbe) (w 0xc0a085c00d0706 0x13643c081dd057e 0xc241a680970232 0xabc36e8699060a)) (q (w 0x9408486ff0d9a 0x246436f810b0ec6 0x341c1836d0c56 0xe6443486f6844b) (w 0x7a42a4857d087a 0xdfc3158919044a 0x1bbc37f83830d9a 0x128c22b88a1074a)))))))))) (q (q (q (q (w 0x42444f82b50916 0x1d8c1bd836d004a 0x34529810b0dbe 0x128c218410b8b36) (w 0x9ee2c3848a844b 0x22943c8428f90b6 0x1e2c2448224855f 0x941478225801a)) (q (w 0x42c18682af14fe 0x1b8c1be42af860a 0x1c5a157c10b055e 0x122a15fc00d06da) (w 0x29443b183e5044a 0x42c15782bf001a 0xabe1da8788844b 0x2592162c03b0965))) (q (q (w 0x10a4006810b055e 0xecc3b142af8216 0x3408582af07ca 0xe642cf83f2855f) (w 0x8142a587dd0216 0xf32181c2250586 0x15c15581fd0516 0x1e4413281590e7a)) (q (w 0xc0c0af83dd1142 0x153c2a485070a7a 0xcec1cf82c3040a 0x894012876311b6) (w 0x340858101025e 0x56615787170866 0xc0e25187e50ec5 0xabc0ac8357057d)))) (q (q (q (w 0x1c5c2b6861482b3 0x34181836d06f6 0x1340c68101044a 0x42c0ac80cd04c6) (w 0x201c1b542bf855e 0x1344a6833b057e 0x42c01282630246 0xabc0ac80cd001a)) (q (w 0xe0c1b685f6857f 0xabc026800d055e 0x99402b404d84c6 0xefc2b0853f0556) (w 0x4241cb8791051a 0xdb41bf83d302ee 0xafc0af804d0eae 0x8940128159019a))) (w 0x3408582af025e 0x9b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910599196686),(1,14794586003383372562438),(4,1026919682631073959),(6,2064513),(7,981883686357368922),(8,157235464626198),(17,1085494517279801526),(18,1695873),(20,127008760782983),(21,132505044328590),(23,119860593516682),(28,128103306305670),(30,247607957051754753504219119631),(34,1040418382992457758),(36,7637771786870221488182),(37,8892398125847945208020),(38,10671366223),(39,1094495120404078731),(40,4280162592939940921418),(42,136905372631244),(60,86448526675474818955157523),(122,1825580289944514897476308764278790),(124,8966104026352293486731),(126,1080966725577695366),(128,16644874369),(132,133605294268622),(133,16107184207),(134,76473192207308664249901260),(136,1035953273050874056),(137,127248408208586823216980023),(140,157232243359766),(141,157232243359758),(142,157232243326990),(143,1121528813870399670),(144,73450766964291902170104012),(162,91819019944070),(163,94018043199622),(164,98416089710726),(165,124804368777350),(166,222108060123170),(167,92918531571846),(168,9298240006262598221958),(169,99515601338502),(175,136354877939814),(176,563016481727365219),(182,708163969013848120577982390350),(187,76473450479738995181469900),(188,126456052383911),(189,126455112851590),(191,8486213926214093299735),(193,16980582641),(194,16712106153),(200,1342130966965346314),(202,100616858067082),(204,102266125508746),(205,128654404575370),(206,76473708765689471985008826),(207,1067478468093370536),(215,30225580726326077035724806),(219,11437247068317056942099),(223,11289668611578937106450),(224,11289920813158069854226),(225,282270278373146871828672757766),(228,16107184206),(231,34458075469069042502090775),(232,1089971177462849682),(233,1103514962096447634),(238,190221619118106),(239,208928685137973),(242,9187577560622870315190),(244,190221619183642),(245,1103483625746530456),(246,1135043461982617789),(256,136905573720243),(258,190221619183690),(260,9150404802562128052254),(262,12483534906),(264,118210789040295),(275,14362820694),(286,11585037213481465954335),(299,37480390031619712922959900),(302,76473487400253688838308046),(303,11438062316066542919730),(309,13356375013869389955087),(317,9187577553474702426318),(320,1135044011537342665),(322,1540279456911376406),(323,1139547611030405333),(327,9187577559522016379086),(328,12027664488512367419398),(331,113812943519879),(333,1085494518219350199),(334,6287829257686260463036423767113762),(340,4722884455657577693222),(341,1540278906820018198),(347,9187577560622870315189),(354,117570471080877648846643206),(358,1540279456911474710),(366,8634062630277010899082),(373,72846414743955679271837896),(375,1558295504352788506),(378,1504245711217672206),(381,968389382498762887),(391,1966104),(392,12618090908207934595091),(393,12470404365078758055954),(394,12470512453668838203410),(397,118211795673235),(406,8929210537655118545042),(407,1794177),(411,1135041812513841332),(413,136355146375274),(414,70370824732686),(416,563016481593032760),(417,1288061931101593622),(418,576491542320398358),(421,968389381894381715),(428,3539072),(429,3408000),(430,3506304),(431,3473536),(442,76473081513328474905501895),(443,125359024046237),(448,1966237),(450,139103523373213),(451,558506282278354978),(453,9298276039463032750258),(454,16644300920),(455,38690090862199362336251929),(456,1288077327485624345),(457,129207314800799),(458,131956831862823),(461,194620672491619),(462,194621209395299),(463,16242262243),(465,15705358563),(466,16242229475),(467,1288077325875011610),(472,576493191252230170),(484,1040455772025569414),(490,299613227610234533880162320418),(491,197919140266056),(492,197920146923592),(497,9150548930945954291766),(501,8855486620552029077654),(502,76171477306278366437531848),(503,1117024664621220008),(518,490950638600355874),(519,200119438647372),(525,1058458625931436205),(528,136905372631213),(529,1032515441575166157706720935962),(531,136349643448344),(533,1139547611097555113),(540,7708172398800220013494626989596701),(544,1878064824006098994),(546,10552618574138595016783),(547,134705611301043),(548,70370824765462),(549,14631018586),(553,136353267327054),(558,8195009592078595304595242908794914),(562,921139219441970303187357696050),(568,134704335896755),(571,136903493353653),(572,9335169527061367193780),(573,1135020366264647741),(574,1135043461982617780),(579,576527279736946744),(582,1116992773615460380),(584,136904768422005),(588,131945086574615),(596,136349911883804),(597,68723436568618),(601,14351864145614343323654),(602,120410415939723),(603,14499438098204019736582),(604,189172077151043598),(605,213311967100962),(606,34458075469069042502090770),(607,14942159955973048975366),(608,15089733908562725388294),(609,224856839192610),(610,3449143),(612,3514655),(613,3547451),(614,3121439),(616,188030850195478),(617,3416349),(619,13208332681419566997559),(622,981871590654828571),(623,963869287847886934),(624,30225580694789333429927951),(626,1085496716705489038),(627,220458792681506),(628,3187043),(629,3186987),(630,139104933011640),(631,70374851756058),(632,14647165200672710262850),(634,576517380843585550),(635,3547439),(636,3186995),(639,3383607),(640,136351656960057),(642,2914837795464362057750),(643,3547447),(644,1288079526509109279),(645,3416379),(646,1288108114348269599),(647,12765664862997775114269),(648,1612345298024710199),(649,9150404784419448447030),(650,711649014735487006),(654,3547457),(655,3318099),(656,1693485959163346969),(657,1035908187906162790),(658,9298276039463033012434),(661,31435871780660140250316814),(662,3481935),(663,3514703),(664,4722884429816101527578),(666,131951194357894),(667,12507189738243388162054),(668,74962034594965971379281951),(670,3449175),(671,3514711),(674,70377133736044),(675,2842911),(678,3514715),(680,810742502202245148),(681,1058466323049701515),(682,1116972981198831736),(685,1860043827621675046),(686,76473745663674068514472104),(687,114859759901063630058651707),(693,3416427),(699,10552519480646496935950),(701,3416435),(702,3449203),(703,1139539913509298381),(707,1049465171444646094),(709,3449209),(710,3449191),(711,76171477306278366437540040),(712,1135039063265132746),(714,68727597850684),(715,102266997989527),(716,11437526324480443850790),(717,1966239),(718,576493741612089370),(719,1974381),(720,10551803352778528759833),(721,3440768),(722,576519580202524722),(723,38689869442725882091987023),(724,1026919683100868776),(729,1441222253462618141),(736,4722884455657577725994),(746,684627416971264024),(768,126456052187175),(770,1135039611879981212),(778,9003105606939157643476),(794,819735405792378934),(796,837749804301860922),(798,927840490828922958),(800,100066228912182),(802,4722636729085937795097),(803,68725584125983),(805,1974477),(808,8590426168),(811,122407096840658888262115343),(813,1134987379708313724),(829,927841589400092687),(832,576493741612023834),(881,136905371951218),(883,10552519480646496935958),(901,133605361377478),(902,3383583),(903,2629919),(904,13825712206),(905,86447051503473952019415192),(906,1288079525166702614),(907,136354072633434),(908,14430101639),(909,1094503917638443206),(910,72541378911018773903982621),(911,1414199006430904346),(912,3481959),(913,13651113095330339184727),(914,891425031574011810672575840326),(915,15200693644017212915768),(916,8523364149786775699590),(917,127008023109834),(918,614091710584585833374241325254),(919,3948013102772724645902),(920,129206509478030),(921,3547423),(922,118211392708743),(923,127008022667399),(924,113812742398087),(925,10552519497144875606038),(926,136351656902713),(927,131951864815675),(928,13892116495),(929,113812742332561),(930,118210788794503),(931,1288079525166702606),(932,1094477525801844870),(933,4206308038458818846738),(934,1396182408629731366),(935,16309199026),(936,837771247731761298),(937,3383424),(938,539769060099315557196938428422),(939,139104396075240),(940,136905574195401),(941,963850593868234838),(942,9187564045422250147870),(943,2580767),(944,62266542610603334072262678),(945,16980410568),(946,136905372393641),(947,3481903),(948,576510784042164246),(949,1121530463741853896),(950,576510782163099662),(951,4612167953620597465117),(952,8892375605649576894662),(953,1292580927314640918),(954,1117010367546572857),(955,139103523528904),(956,3416445),(957,120410952876179),(958,1139547611231699122),(959,1094504467595583658),(960,3416411),(961,1058472916629209118),(962,819754099772031030),(963,136350046101534),(966,127008023109774),(967,118211393167502),(968,136353804197974),(969,139104933011688),(970,2744607),(971,1121524414682021974),(972,16980517069),(973,932353985121222790),(974,1932092624492609558),(975,8486484121853924925523),(976,138548934582331),(977,1035930179346415677),(978,963870386419859479),(979,1139547611298930916),(980,2066283055127776673814),(981,8633787858466026315806),(982,16712081565),(983,16174620839),(986,127007485706375),(987,1974377),(988,1966233),(989,118211392684167),(990,68727261855800),(991,113809588076679),(993,30225580694789332557447174),(994,32342455320772237928316934),(995,9298275992726473170974),(996,1360145915297710094),(997,136349642858551),(1000,129207784136843),(1001,129207314800782),(1002,1139543212648317098),(1003,13651108582383788974135),(1004,986406529451647123),(1005,118211393175753),(1006,3481963),(1008,127007486189710),(1010,132506990731465),(1011,1058466323049865370),(1012,118211393167510),(1013,7342539317994102932668354847391778),(1014,1026938926433665174),(1015,1094495120404332698),(1016,15302615240),(1019,846779546229489707),(1020,13872528070710125060121),(1021,16712007797),(1022,16175161517),(1024,139104933011697),(1026,10552375365460568563734),(1027,133605361377430),(1028,16309305557),(1029,133605831172309),(1030,129207314800838),(1031,120410617782426),(1032,1288077324264357913),(1033,11585118260681968443421),(1034,127008023134415),(1035,576519582283087951),(1036,2028466290842674116885172300431366),(1038,175930249510941),(1040,16712081639),(1041,12765628834200219279389),(1042,1040449725517127830),(1043,1414162721943052317),(1044,1085494518957400233),(1045,12766115222959639707671),(1046,1139547611097563364),(1047,118211594346675),(1048,120410415964299),(1049,1121514518809747640),(1050,1288061931101593614),(1051,2351232),(1052,16241598578),(1053,3121280),(1054,13893189767),(1055,136905573720217),(1056,1035948325181448397),(1057,1035946125889749192),(1059,133605831123122),(1060,576519580135342106),(1061,10588822942266880737311),(1062,136904701657257),(1063,576523980329639962),(1064,9335137963375833579550),(1065,1094498968963309715),(1066,73450914556265487358607560),(1067,711652309847171095),(1068,1040455772629557383),(1069,136905574195431),(1070,9150638968851158327395),(1071,129758144356491),(1072,1085496717980688557),(1073,71032878431571747421151432),(1074,1292583126337929242),(1075,11437373169657520209951),(1077,136905372827879),(1078,2914918868503522131982),(1080,1053962173465329862),(1081,70374046031894),(1083,138553096478876),(1087,1711500358142894140),(1091,76171292834334579537576138),(1092,9298240006267967471818),(1097,13208337187768711700559),(1099,118211594018951),(1100,129758144512205),(1101,110025605586145804856950858),(1102,14429085767),(1103,1089990971021230278),(1104,1089998118048161993),(1105,1085494518957547718),(1108,132506990485703),(1109,133605092925590),(1110,623996742166823858302160109778),(1111,1094504467595583690),(1112,1139544311555875029),(1113,118210789040281),(1114,1139544311555596466),(1115,1378133375638200343),(1116,916177787583101432530488442964),(1117,1085496717980950733),(1118,198468560125986),(1120,127008761258150),(1121,8966180598543021719758),(1122,127008022642823),(1126,1139544311555645621),(1128,1058472920723611849),(1129,136905506611381),(1130,16175128777),(1131,14429085719),(1132,1666466566462398514),(1133,76473487400253688167121097),(1134,1414224295265525810),(1135,1044962122311057576),(1136,16712106041),(1137,1121529913650512103),(1138,132506923630797),(1139,1085496717980852429),(1140,1414189110893436978),(1141,1121523315976560841),(1142,1135044011537268964),(1143,9298280542513911357668),(1144,175930250043445),(1147,1441222257891827768),(1148,1026919682631098536),(1149,1612416773058781222),(1150,13208990287230585585702),(1151,1121523866068074678),(1154,9335142499415752392919),(1155,76473229087284912872612040),(1157,1121529911972421813),(1158,74962367019223544285446278),(1159,4206335085348504633378),(1160,129206509478086),(1161,136351656837177),(1162,138554572505149),(1163,1058470170803519626),(1164,1080983767805583387),(1165,31133529501157608485175306),(1166,120410416398475),(1167,9298240006267967594703),(1168,13651153627726985224245),(1169,1089990971021189321),(1170,129207784562827),(1171,127007486197961),(1172,1342130966965346331),(1173,1288077325875011598),(1174,4206308040108220506130),(1175,1612398074985767010),(1176,13893156879),(1177,127006881923177),(1180,133605092679827),(1181,1121529913046376658),(1182,1121529913046393045),(1183,1094495119531794579),(1184,16712081609),(1187,1121529914053189863),(1188,132506655154375),(1190,16980517099),(1191,125358487199944),(1192,1338782651207984607975840436797446),(1194,1044962121035997319),(1196,136904701190297),(1197,1085494518957547689),(1198,1094492920844198035),(1200,118211594543305),(1201,1094495120404373705),(1203,139104932995300),(1204,139104932528309),(1205,134705476894920),(1208,116009685147786),(1209,118211392749703),(1212,1094503917571096746),(1213,14020102025498287628317),(1214,8043600130098720235574),(1215,445884951620042758),(1216,122407096840658888262115334),(1217,15302459549),(1218,1441222253462593561),(1219,601707171482019217629267410998),(1220,1121529913046163637),(1221,1288079523287638030),(1222,8523422699330979070151),(1223,118210788909194),(1224,1630362445917470759),(1225,98416425255046),(1226,8966135548799832473746),(1227,1094498968963571890),(1228,1094498968963571893),(1229,73450582456316567458594962),(1230,138554573168812),(1233,8523413693780991590534),(1234,1058470171944542378),(1238,11437499272096421175334),(1240,229),(1242,1414163272303001639),(1243,1080949680864993339),(1244,1121528813870399654),(1245,932325396946477086),(1246,16711614581),(1248,120409006506042),(1249,157788307652637),(1251,136905372827849),(1252,9335174031210683580598),(1253,129207784546474),(1254,86871082917903),(1255,113260302041103),(1257,1558304301049831450),(1258,129206508986507),(1259,1080966175754780699),(1260,1085496717980573866),(1263,9298276039463032791218),(1264,1094503917571063974),(1265,1094503917638443174),(1266,119861130453138),(1267,1139539913509134509),(1270,1139547611231781052),(1271,8486321992267675230262),(1272,7933045807683017572498),(1273,13208386729564038815782),(1274,13208337187767973437495),(1275,1139547610761617589),(1276,16712081577),(1277,9335174030106943537182),(1279,139102919393461),(1280,1630362445917470779),(1283,1085496167688167622),(1284,1116991675178483832),(1285,9298249001915302977622),(1286,129207314800775),(1287,16980517037),(1289,124806650757288),(1290,8043618171433854951451),(1291,1099011914909573335),(1292,133605361377415),(1295,16175128745),(1296,8486430102296889712670),(1299,10671554584),(1301,1035941176207327271),(1302,981870484633411611),(1306,1139547611231748280),(1307,963853886832238615),(1308,711654509138894875),(1311,7896044219949998620695),(1312,963870386016215063),(1315,1035926881885814886),(1316,1094502817254269129),(1317,1094502817254269082),(1318,11437373169657520111647),(1319,1441222253529718809),(1320,2040037),(1322,118211594313875),(1323,208915598770236),(1327,1842040973782655010),(1328,136905372786872),(1329,127007485730951),(1330,1914089222441812010),(1331,117570471193471488694116358),(1333,1085496716705767594),(1334,1085496717511073962),(1335,1103507265045233832),(1336,8966135553199758000274),(1337,117570471175457090184601610),(1339,8412701699743094521991),(1341,1058470171944542394),(1342,13283268087715086483494),(1344,117660227911766),(1345,767614100285683726121861111835),(1346,247607957310049702933336121350),(1347,139103993249878),(1348,9335174031210683621558),(1349,14942159955973921456143),(1350,6863008500583537827867),(1351,139104396042468),(1353,122406174435901208373977103),(1354,777460802746696892727100358698),(1355,1612413468081176614),(1356,6491148538203038290185648475652138),(1357,200119438647371),(1359,15054155518791203438630),(1360,886401339703400408729478545442),(1361,136905506594969),(1362,13208332681419566997542),(1363,1117005969499996217),(1364,13208386729564038815799),(1365,73450656238788712510881960),(1366,131957100331051),(1368,837755302261809179),(1369,9150269673679834308631),(1371,1094503917571096749),(1373,8670987648569691291786),(1375,932353985121329286),(1376,9298140900131283918875),(1377,113812742217867),(1379,127008023109782),(1380,1135035761441079339),(1382,126457193234599),(1383,11326598117526849339407),(1387,1139544310817661106),(1388,1139543212178440392),(1389,1094495120404177043),(1390,1089995919091949766),(1394,120410416455815),(1395,118211393020039),(1400,11585690271164783878194),(1403,13893157003),(1404,118211393167499),(1411,1085493968396411014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e202bc36d04b9 0x1d8c38b810911b6 0x1e1c012836d0706 0x340858101009a) (w 0x109c09a84a8819b 0x56608e898b0142 0xf4c1cb889302bd 0x15c3ab81771186)) (q (w 0x16341bf80250822 0xdb438b815909b6 0x42c08080cd0f22 0x15e0268787001a) (w 0x15c19d88230951 0x1c5c0ac84d90f02 0x1343c3836d0706 0x1940668791001a))) (q (q (w 0x271a02bc04d0f0e 0x18944288763083e 0x134085800d00ca 0xe7a066c05708fe) (w 0xf9c3c9884d0856 0x42c4fc80568203 0x107c4e3805682b3 0x1d8a0afc10b001a)) (q (w 0x5760af800d02ba 0x57e1d987570db5 0xdec0af89c70511 0x1d64144415f86fe) (w 0x57c112c3b50946 0x8920afc37b06fe 0xdec0064225883a 0x340858057044a)))) (q (q (q (w 0x15ec3fd843c844b 0x14ac17a83d30a52 0xc341618399051a 0x3c4432874684bb) (w 0x291c4fb8682855f 0xafc078872e857f 0x1344fd815f10d6 0x894066815902ba)) (q (w 0xafe006810b00ae 0xabc113889d10d9 0x974161823101e2 0x1344fd815f057e) (w 0x33408586e302ba 0x17ea12ec00d00ae 0x3841c1855113ee 0x57c112825d0e5e))) (q (q (w 0x134006815d13f6 0x42c02b8159019a 0x15c23a87a6809b 0x42c197804d0d8e) (w 0x1b1c41640cd801a 0x564066800f083e 0x134006810b00ae 0x1a944b3400f865e)) (q (w 0x7240128453001a 0xba441e400d801e 0x9618682aa801f 0x13637388050cf9) (w 0x100c029836d005d 0xb32017c7d50822 0xaaa029c3530142 0x11041ad40578a7e))))) (q (q (q (q (w 0x42e15e81dc819b 0x13240acc00d06b9 0x1af20afc11902bb 0x1d4c28b41c9885e) (w 0x9763878118844b 0x122a157c08f02a5 0x7ac24942bf878e 0x1f741af41eb8916)) (q (w 0xbfc164898c8607 0x38422442c985fa 0xc260ec84bc860f 0x11fc3ba87530e4d) (w 0x7c60f88a7c865f 0xcee35e894d073d 0x10bc00683d3065d 0xcec35e86c11416))) (q (q (w 0xcee35e83a51042 0xca19fca0b065d 0x86404b85df006a 0x6ec3ad81f903fe) (w 0x18c2dd897f00ee 0x7541e0805900ba 0x59c27a82a702f2 0x1e5c1ed83e509be)) (q (w 0xf4c19f86c107ce 0x141c35f86bd0cc6 0x1a7c1af872106b2 0x6240cb8193085e) (w 0xce54386bd1502 0x127c21b826903f1 0x141c3a985930a8a 0x1e5c0b383c106b2)))) (q (q (q (w 0x198c1e9833f0d82 0x1b0c1af87210d7e 0x102c35e8a87085e 0xce19d8033080a) (w 0xb0c40b843507e5 0x137c19789ff0d66 0x1e5c50f83dd0d82 0x102c20f8aa90d72)) (q (w 0x198c217842d07a6 0x1c8435d86bf0d7a 0x1a7c019835f0fba 0x2aa43cb86c0806b) (w 0x1afc33183d3067e 0xd4217835f0e42 0xce35e80330d76 0xf4c19f86b7151d))) (q (q (w 0x1af40e483db0d82 0x2aa42c685a2806b 0x46a0bcc6bf0d76 0x462153c4f51252) (w 0x17c5458981014a 0x13ac3a1861f054e 0x137c0ea814d0976 0xf9c21685bb082a)) (q (w 0x18fc35a833f0d82 0xfc454082310d22 0xa2c40686b30e66 0xcc1af87210786) (w 0xf4c0bc8359129a 0x1ae433181670392 0xce00686bd006a 0x8543ba83e71469)))))) (q (q (q (q (q (w 0x1af201ac0330d7a 0xfa42174179941e 0x137c216841d0512 0x1af435b846f08da) (w 0xcaa153c1790066 0xcbe19a8363011e 0x66c005836d0655 0x114419a832f0486)) (q (w 0x129c208803302f2 0x66e35e8a81054e 0x722153c6b70ec5 0x137c35e82a707d2) (w 0xcc540819b038e 0xf9c3c9419b82f2 0xf7c08986b8854f 0xa9c36081c907a6))) (q (q (w 0x137c01a826d0a36 0x5e40cd824504b2 0xcc35e8663001a 0x89440e40359502) (w 0x5e63618113801a 0x5e20cdc48f0ee9 0x4cc2dd4179806a 0xd120bcc1790bfe)) (q (w 0x534224833d1526 0x118c0e142a791e2 0x7f4241803b0032 0x162c08c811d03f6) (w 0x145c28d870d09fe 0x187c0bc87a5054e 0x1a4431f86b504c6 0xcc21982310cc6)))) (q (q (q (w 0x2a0401a86c3001a 0x5e63ba86c107a6 0x156a0fdc1670539 0x64c4ec8517072e) (w 0x75412984df04da 0x243c1e0429d801a 0xa740fd85030e42 0x59c118863f0d6a)) (q (w 0xf9c3cb88e107e2 0xd436183d302f2 0x198c35e80330866 0x108426f40359502) (w 0xd4235846903f7 0x5e435e83e70066 0x7e410a819a806b 0xcc331844f035a))) (q (q (w 0x1af41f381fa8337 0xd64283819b08d2 0x59c01a83a31312 0x2a0400680330cc6) (w 0x5e43cb86bd07b6 0x20ec24f40338392 0x46c01e823a806b 0x142c1ae84c90892)) (q (w 0x1624290417986b6 0xa343ce835c8337 0x540f087c28393 0x4740688079019e) (w 0xd61258034802b 0x1bba03cc4590a89 0x35401b40cf8732 0xbfc0be80730042))))) (q (q (q (q (w 0xa5424982bb079e 0x54136402187c2 0x2fc0628534802b 0x1ce006835a806f) (w 0x1a2a05fc30307f1 0x3c434340d18436 0x6e41d840d58d9a 0x7863af881282fb)) (q (w 0x7ee38a80f11055 0x1d401c812d04cd 0x1ccc0fd423b885e 0x3403983590f02) (w 0x1b3c11d82650c5a 0xbf415e8831008e 0x11e17f86890542 0x63411dc59f07ed))) (q (q (w 0x2aec0fd86ce853b 0x15ac399829d0df2 0x3403983590f02 0xbf415e82650c5a) (w 0xbfc14f8689074a 0xa763db83c283f7 0x59c00685a30b1a 0x1bc414581fb0ce2)) (q (w 0x1bfc02382ff053e 0x86411285b2808f 0x4bc09585ed0c1a 0x98c34482650ce2) (w 0x102c01a41fb801a 0x7045678746844b 0xec439980a7048e 0x6341ac87690d02)))) (q (q (q (w 0x1be2153c0f1001a 0x11c35f82a7129a 0x99c0f786530d36 0x1a2437f86470e0e) (w 0x1d1a023c1fb0c5a 0x11c02c82a7906e 0x3434481fb0c5a 0x20344a483a4808f)) (q (w 0x2a6215dc8311576 0x7453384bb048e 0x63419e81ab0236 0x1ccc27b87530a2e) (w 0x7600683590996 0x16417e82bd0475 0x6341ad856b003a 0x11c36782bb0df2))) (q (q (w 0x1b8434d826703de 0x1a240fd862d0ca6 0x72023c6ff001a 0x20dc08d401d83de) (w 0x11e02385c88477 0x253421682250e0d 0x99a112c6ff001a 0x89437c8065003a)) (q (w 0x1b8434d80470d5a 0x1a240fd862d0ca6 0x11e04380d6803b 0x7f2043c06505e9) (w 0xa3401240d78432 0x8963ce8158804b 0x21a15dc2d1080d 0x16b2168c0110f2a))))))) (q (q (q (q (q (q (w 0x20d4318430384aa 0x46a19dc68d0c22 0xa12000c0f10002 0x14f42d142858146) (w 0x7860f08342867f 0x5ee0bd8acd0e71 0x67a1b1c29f15ed 0x2b0c3cd419f876a)) (q (w 0x5be0b7817a86d7 0x23da0bdc4670899 0x2944476437d895e 0xdae002836a8763) (w 0xd203cc4ad00f1 0xec4954035895e 0xa2c15543b581ea 0x96450943c785fe))) (q (q (w 0x86c30b425984b6 0x268c014878c84b7 0xf3e2648712879b 0x11421f4c83b0939) (w 0x30c45544058b2e 0x7a42a3811a883b 0x107e209842c83d3 0x10962f0809f0cc9)) (q (w 0x109e2ec82230d15 0x187435080f10cf1 0x15dc50a811a8853 0xc9c0e684548857) (w 0x10d60eb81c2864f 0x1972220c25b0c5d 0x86c38040d181a2 0x86c1be444f8cde)))) (q (q (q (w 0x1aaa237c6d108a7 0x127e315848980ca 0x1a32049c0b30125 0x12a63d085fb04aa) (w 0xb5c1958971008d 0x67c204404785a6 0x844b544038806 0x12be1ed88e510b6)) (q (w 0xada07cc2d901f1 0x12ea15bc40308d6 0xd4c0e4446b83be 0x12c62e8861f0f4a) (w 0x21fa263c2550b29 0x18ba26ac0730ef2 0xc341c744c7898e 0x1d8c2638630871f))) (q (q (w 0x18b431289830be6 0x3422b83e8898f 0x260c2f9825507d3 0x137e31287630c62) (w 0x137c24782150ca1 0x17cc12a800d098e 0x18943b186311306 0x18c412a84d4898f)) (q (w 0x18944c185f30ec6 0x17ea26ac62b001a 0x28b433e80e11472 0x616233818489bf) (w 0x1a020cdc3530335 0x2a3433244e3831a 0x140e0c2855c89ff 0x1acc36887f90bc1))))) (q (q (q (q (w 0xd4c2e8451b801a 0x1ca439545218c5e 0x92434045298e32 0x10cc14040e781ce) (w 0x14e610b84ba8a57 0x14ee0c5805d09e9 0xfca0dbc0a9036d 0x2302170c2e105ca)) (q (w 0xb961d08299131e 0x1a0a011c2990045 0x19b21f9c6850732 0x341ac454193de) (w 0x151e2b483d88a8b 0x6422a7c52f05e9 0x57408d455189e6 0xcfe006833e8ab7))) (q (q (w 0x5de208889902ed 0x1de4250840b138d 0x85422b826d0a32 0x1bbc1f284930916) (w 0x1fc437a860704aa 0x3436b836d06de 0x15761e9892e8943 0x181a2b0c0f105dd)) (q (w 0x1ad22b1c6f504aa 0xea436286e10e46 0x9c3df456d875e 0x15de25587028aeb) (w 0x18ac06a88110bd5 0x261454288108af3 0x1a6436e864f0c56 0x165e1ac851d0bd6)))) (q (q (q (w 0xc74234820108a1 0xecc1f08ae50512 0x21641518add12aa 0x278400788708403) (w 0x3e10082a302ea 0x260c19c883f0275 0x9944888a630512 0xf841d9800f073e)) (q (w 0x3e151895510b2 0x2dc007816f0425 0xba41c440b78452 0x5ec49d883d026a) (w 0x2dc223847103a6 0x3c0038229091e 0x137c09b873a816f 0x340ac84490992))) (q (q (w 0x18c4560881082df 0x102c01a41d38be2 0x4c2cb8201885a 0x8a600681590992) (w 0x8a40e981830b2d 0x3400981590992 0x1862009c0b7044e 0x2dc0098a3f02de)) (q (w 0x29da009cae704ca 0x21042e380690dbe 0x2b9c1308013001e 0x21041b48054816f) (w 0x2b9c1308013016e 0x191c364400f801e 0x61c1f740138c4e 0x284c4dc40b78572)))))) (q (q (q (q (q (w 0x1e34019416f8012 0x74e14f8528830f 0x101424742298212 0xa7e18c8469069a) (w 0x1ff40cc42b98512 0xafc1a443b394d6 0x7160e28a70857f 0xd7c19e87dd04d5)) (q (w 0x101604f801084d7 0x7633882610039 0x343a944478432 0x4dc089860c88e3) (w 0x1bfc2e4894d0e0e 0x1942089c5ed088e 0x12cc25d821f04a2 0x27409b860d01ba))) (q (q (w 0x194439811b0132 0x7ec31685c90e66 0xd64329869b0dc2 0x9aa04ec5ed001a) (w 0x7210fc33d034e 0x10b4205821f013e 0x18b404e86ad0dfe 0x17b408986f903f6)) (q (w 0xbba00ec839001a 0x1534075844900fe 0x8740fe409d86ba 0x7ee1a982848227) (w 0x112432882350689 0xd4c112421f801a 0x6d41858442844b 0x15bc2b884b309e2)))) (q (q (q (w 0xfc00d840f070e 0x13dc4f981ab0562 0x15ec1af872106b2 0xe6405f82e306b6) (w 0x9ae1da8118836b 0x173c142c1370b55 0x1d4c2c9849d04aa 0xc2e2f785f1095a)) (q (w 0x141c3a681cf03f9 0x1164231873d06b2 0x178c2e981670616 0x8c42f785f1095a) (w 0xc2e2f382610bae 0xd6428e873d06f9 0x17642f785f1095a 0x2be42ea43538616))) (q (q (w 0x275409d435992ba 0xbb41c4858f083a 0x2be421689830fe2 0x2b9c2f289390baa) (w 0x165400e413b86a6 0x17c412585ef0276 0x10c209dc30b0bb2 0x102c00e81091492)) (q (w 0x4ec08880350b2a 0x17c412585ef0bca 0x174201ac30b0bb2 0x270c008413b8246) (w 0x173c40380970bba 0x201c09d810906de 0xa042498109042a 0x17c42f2811107ca))))) (q (q (q (q (w 0xd64140413b806a 0x2074070825c8503 0x85404b81230ba2 0xcd419c834d091e) (w 0x260c2f085cf0c0a 0x4ec38c82810fe2 0xd62f885e5006a 0x1dc209dc70b0451)) (q (w 0x4ec44f87f107ba 0x1e209dc349066a 0x23bc2f7842d0816 0xa643f88229003a) (w 0xd42f885e50276 0x1e61b68228806b 0xdb4084871906b1 0x4ee2f280350ec6))) (q (q (w 0x48c2e8800d060d 0xe0c2e785e1012e 0xf52091c03506da 0x17bc17081db08b6) (w 0x15f424583bf0886 0x152422b87210fba 0xc1410280510a96 0xe641618123069a)) (q (w 0xad42ee88db0bd2 0x174c44f89230516 0x1d8c2f3801d0bb6 0xd42f2836d0bc2) (w 0x14601a837b0276 0x2412091c36d0069 0x48c02880350bca 0x48201ac5eb0276)))) (q (q (q (w 0x1461b1810906d2 0x1ca091c24b0abd 0x76e4e9813b8f02 0x72102c9e10039) (w 0x26d44d6425d9392 0x265c00e42818372 0x17ac051866e85c3 0x4361b6810c860f)) (q (w 0x1e94185c09f0069 0xd661db8a6e86a7 0xac1adc3ed05f9 0xd8e07087a886bb) (w 0x10ec1dac4550039 0x1fc21dbc305072e 0x721dfc1091492 0xc2c51b43d59186))) (q (q (w 0x4361bf810c87db 0x8ee00680650475 0x1ac435086470cf1 0x1076078871e881f) (w 0x72218c77f0039 0x71c00e43238646 0x10ee226801c838f 0x72223c4510039)) (q (w 0x1d2400e43a18742 0xe7e219839e8893 0x720e8c43303a1 0x11b400e444d88ce) (w 0x1156006848488a3 0x7222dc00d0905 0xc7400e43198632 0xc86190801c863b)))))))) (q (q (q (q (q (q (q (w 0x126a194c3290039 0x3424e4463801a 0x11a6234801c88cf 0x720e6c1cd0039) (w 0x3413641cb8396 0xcf6006833c84db 0xe92236c7ef0039 0x202c00e43a58866)) (q (w 0x1216292801c8907 0x721a2c00d0689 0x22c400e449b915a 0x12b638d801c893b) (w 0xd7a278c00d0b45 0x202400e435f801a 0x1526423801c8a4b 0x7221cc00d0871))) (q (q (w 0x10cc477454b927a 0x15c64a3801c8abf 0x22822c7c8af0039 0x1c2c00e45978866) (w 0x168e471801c8b3f 0x722d5c6150039 0x234c00e45bb9272 0x175649f801c8b93)) (q (w 0x722d3c00d0b4d 0x258c00e45db8e5a 0x179621989228bbf 0x722f6c00d1309) (w 0x266400e45f79336 0x7960f2801c8bf7 0x722ffc8870039 0x261c00e46059312)))) (q (q (q (w 0xec621983b08c1b 0x72154c00d0551 0x1df400e461593be 0xe2e1c5801c8c4b) (w 0x72316c8550039 0x285c00e463f9432 0x198e4f6801c8ca7 0x11e2338c8b50039)) (q (w 0x242c00e44798866 0x1a6e4ca801c8d13 0x1672027c04f0039 0x34527459d801a) (w 0x1ab6525801c8d4b 0x72359c8070039 0x342d246b5919a 0x13b6276801c8b4b))) (q (q (w 0x7235bca710039 0x72211c00d0846 0x25e400e46b99512 0x170600685c08d77) (w 0x21ca104c00d0411 0x3434046bf801a 0x1b0655b801c8d03 0x121a298c00d0a61)) (q (w 0x344bd4487801a 0x1b1e00687608d87 0x72364c8530039 0x10cc0ce46cf95ae) (w 0x1b5e0068768833b 0x7236dc90d0039 0x3432246df95b6 0x426084801c8c8b))))) (q (q (q (q (w 0x7227ac00d09e9 0x3427741218242 0x1b86006884e89df 0x72371caab0039) (w 0x1e4c00e417b82f6 0x1bae400801c8dcf 0x16ca19bc433066d 0x340be45b3801a)) (q (w 0x5e6006817882fb 0x7200ac00d0029 0x340e446f193c6 0x1be6006876c8393) (w 0x33205fc00d017d 0x24ec00e40cd801a 0xcb6219832c8dff 0x39a281c5030039))) (q (q (w 0x3432840e7801a 0x12c600684b08ca3 0xa9a382c00d1091 0x61400e42a7801a) (w 0xe3e006838e830b 0x72263c433098d 0xc9c00e40f981f2 0xade15b801c864f)) (q (w 0x7229dc00d0a75 0xb9400e42298452 0x7160e2801c85cb 0x15b2271c00d09c5) (w 0xa7c00e44338866 0x15b6455801c853f 0x6d204ec00d0139 0x1d3c00e41b5801a)))) (q (q (q (w 0x1e603c801c8e0f 0x48a028c0510039 0xae400e400d801a 0xae61df801c8247) (w 0x1a1a00ecaa30039 0x1edc22d43bf8e7e 0x1c4e10c86508e17 0x1c5e1af839914c9)) (q (w 0x189c31487ab1401 0x23a40f180cc8e37 0x78e2a284cb0366 0x19bc10c81b90689) (w 0x6e4382471f8bd6 0x190612786408e47 0x1c9e04b8ac70f49 0x16d22adc0d90ab5))) (q (q (w 0x1de42314729826e 0xdbc08445198a32 0x1cb63fb80be8e57 0xd7a397c8a91145) (w 0x92432847398e42 0x119239dc5fd0cf2 0x130c2c1856903e2 0x8ea0f8c21709ce)) (q (w 0x141c2a244e781c2 0xb8404586b28b07 0x19043de408b8bee 0x124c10a80d313e2) (w 0xdb42fc8675090a 0xc8c35684830e52 0xb840e6865308ae 0x18d42a983a30116)))))) (q (q (q (q (q (w 0x1acc407863f0242 0x22c17081cd0646 0x18fc30640d38cd2 0x34a083c08b020e) (w 0x1f9a069c1070a4a 0xc8c40a83a30092 0x126359863f01a6 0x1de4361836d0ce9)) (q (w 0x101c1a1840b09b2 0x13c32e86170bf2 0x18d42a9810301f2 0x25c31f83650112) (w 0x185a027c3230d66 0xb640a580bd05a2 0x34c027846d057a 0x25c2cf828b0c7e))) (q (q (w 0x12602486610d66 0x34c1d182990fe1 0x12602486690b3e 0x5f2027c0070791) (w 0x15f4278408981e6 0x3ce08081ea81a7 0xd7a080c21b04d9 0x26ec2d741078a5a)) (q (w 0x14f41e34121811a 0x25c182861f09e2 0xcfc16641218242 0x145457c84d482fb) (w 0x486090808d15ce 0x48404b89310679 0x15e02b81588243 0x15a0f5c261044d)))) (q (q (q (w 0x7ac182833f8516 0x4860908347012e 0x48404685750191 0x7ae1d083c88193) (w 0x1c21b2c44d0ed5 0xbfc01380c70272 0x3241a38121011a 0x9c1a3836a804f)) (q (w 0x23613280278192 0xca064c36113c9 0x25c14583470556 0xbfc0ac853f060a) (w 0x9e013808d024e 0x9c1a4408d92c2 0x49e4d889828243 0x7f21a3c3e70925))) (q (q (w 0x26c4144436b8b06 0xf1e4d887628513 0x1dda1f3c9b10fd9 0x26c443145159362) (w 0x126e4d8849a8a5b 0xdda29ec9b10abd 0x26c42ed43779362 0x15d64d885a88abf)) (q (w 0x253a1bac9b106e9 0x26c447c45839362 0x176e4d88ad88b53 0x1b8a2fbc9b10fe1) (w 0x26c4547460d9362 0x4464d881108c83 0x241a164c9b10591 0x26c400446699362))))) (q (q (q (q (w 0x140e4d885028013 0x12ba1c2c9b10709 0x26c40b744af9362 0xae64d882b882df) (w 0x48a028c9b100a1 0x26c408641239362 0x12cc12684ba821b 0x6e407280e30b4a)) (q (w 0x44a071c1650e46 0x14dc18a40e58146 0x72402b83310106 0x57c01d8061051a) (w 0x98432f4113867a 0x1a4405784d08393 0x9c40c680be849b 0x186a18ac67704ea))) (q (q (w 0xc54297808704c6 0x1a3c138826f02b2 0x186c0e9824c8663 0x98c19881590a7e) (w 0x9d43eb424d862a 0x41c043431584e6 0x9cc1388560820f 0x34e06983148663)) (q (w 0xbe617c82950bed 0x41e138826f020d 0x9cc13780af00ad 0x9c40e9869084e3) (w 0x9c4083868e84e3 0x9c62928288820f 0x1a5c1d0872f083e 0x1ebc3784273849a)))) (q (q (q (w 0xe841c5857507be 0x12a18ac4150822 0xc540ab88df0a4a 0xe840f782730ae2) (w 0x34e069824d0d2e 0x186c06982630ced 0x1ce41e240d3820e 0x1a5413a826f02ce)) (q (w 0x11a414440d381a6 0x9360b98204820f 0x1a62137c2f10211 0x4ec19840d381a6) (w 0x167c14c85f68277 0x72606981c884e7 0x1a7213ac9410bed 0x98433b836d0402))) (q (q (w 0x806069865f0d32 0x1ff43b285c91425 0x6560ad819485e3 0x197c132813b0c35) (w 0x1a4c0e4867701a6 0x1ed416d40d38402 0x79c11f84031396 0x60421d83b50d36)) (q (w 0xa40038005095a 0xa610281750742 0x10b209dc3a10a49 0xcac172855f0096) (w 0x1c25680290276 0xba41444029800a 0x7941f082b708d2 0x12b40c083a10052))))))) (q (q (q (q (q (q (w 0x7ac014c20502ea 0x5d617f82da8097 0x8141d0820b0769 0xe8410585488393) (w 0xcaa0f3c04b040a 0x8140e481e70422 0x146a0e4c00b0096 0x137c26d81e90b16)) (q (w 0xe0c3c180470856 0xe2c1828265040e 0x5d40ad83b500b2 0x66422b81cb05b6) (w 0x9842d58145122e 0xfbc05b898f04fa 0xa425681810742 0x11e0e482050096))) (q (q (w 0xadc10585830769 0x2de0c083a107c2 0x82c4a681950715 0x8141d080b7008e) (w 0x11e0e4804b095a 0x2de2a481cb0289 0x9942518abf0711 0x272c16d85290b56)) (q (w 0x2dc02384310d76 0x814014804b0392 0x106424d40298742 0x5c410183590926) (w 0x272c14488c10862 0x23fc24d40478742 0x1adc19580470946 0xa6416d85ab0016)))) (q (q (q (w 0x10c41448295056a 0xa41d089cb0d76 0x16aa023c3a10a4a 0x12e29284a30212) (w 0xe84025829504e1 0xa22025c029082e 0x2de1ea82950596 0xa4025837b0b1e)) (q (w 0x163c05b80288097 0xa2205bc3a10a4a 0x4ee09d80b705da 0x9f415a842f0bfd) (w 0x2dc1ff804b0052 0x9b2014c13b008e 0x1a7a023c1190e1e 0x1a92025c5dd1022))) (q (q (w 0x11b205bc4050e1e 0xec21a413b85a6 0xe9c49581ff149a 0x51606987330a0e) (w 0xa941a883230051 0x5d6359802882e3 0x12ca0c0c44f0ca1 0x656069806300ba)) (q (w 0x34c11d804114e5 0x726131862a8333 0x6ac11986870332 0x1f40ec84bb032a) (w 0xe5422781fd03f2 0x1aac36e864f0cde 0xd7c3b384f1098a 0x98c1df41998302))))) (q (q (q (q (w 0x4a60c085c70252 0x2a2c0d580410235 0x534094862b14e6 0x7f403e81d90976) (w 0x13143b384c904be 0x13c41af81590302 0x19bc32786dd072a 0x4a6069844f0e02)) (q (w 0x24ac04b8ac70065 0x564264866f067a 0x29cc0ec84ba83cf 0x6a402d81fd03f2) (w 0x13c40c084c503ce 0x113c337864f0dba 0x5120c0c0d30252 0xcf42a2805f0352))) (q (q (w 0x195c08c4145815e 0x150a0f3c0d3023a 0xd5417a82ef058a 0x19220f4c0d31032) (w 0x7ae09e8143154a 0x5c401682a50409 0x5c64998486805b 0x295a0e4c09f0391)) (q (w 0x18ac48a811b099a 0xb9c20642018e06 0x193c100810f03be 0x13643bc84d3122a) (w 0x1c3428b860b0e06 0x1942087c62b0236 0xefc32241df877e 0x80e0d388348403)))) (q (q (q (w 0x18ac0ac86810992 0x8161df860b0d0e 0x3dc07f810501b2 0x6cc01e883481ef) (w 0x57c2ce86810992 0x18ac36e864f02b2 0x34c1df860b0d0e 0x3fe057815e807b)) (q (w 0x9b201bc0370699 0x81e28e84cb152a 0x18ac1b789d70401 0x1acc05e80b30bd6) (w 0x80622b8466817b 0x6b43bc820b888e 0x2bc1a181e109b2 0x166c31541e1849e))) (q (q (w 0xdb4305870303c2 0x1af4343832906de 0xfa205ec66f017a 0xca40e584470496) (w 0x2f41b686870e06 0x91405b830e817b 0x1004355862b0486 0x98433787e704c6)) (q (w 0x2f40038449076a 0x2c07b832906ce 0x7861cb872c816f 0x784252802103d9) (w 0xe8c22383390512 0xed405b86f705ba 0xd9c15e80bd0892 0x3dc0058007101e)))))) (q (q (q (q (q (w 0x15a41eb40218652 0x209c099860a816f 0x18ac039850b0b8e 0x2f61328687035a) (w 0x4b431580af0021 0x56426485c70d56 0x2f635e80bd0cde 0x2952096c9930699)) (q (w 0x2ab42e040918122 0x7863f386f70dde 0x127c0f6c0af0679 0x143417f42118c56) (w 0x97e264823f8c56 0x13242fb8295047d 0x8fe13186bd0cde 0x101c12784cb11b9))) (q (q (w 0x182c17687030b02 0xddc14485150886 0x2c55d88d1072e 0xc7c18280210d0e) (w 0x125c381424f86c2 0x182c021837907ee 0x110c0b280e312fe 0x1d9c3ee857b0f92)) (q (w 0xd7c03980cd03c6 0x1bdc55687230b4a 0xd8417e8059049e 0x1b743278077060a) (w 0x34c01086870372 0x1f9c1cf804e81c7 0x3dc1b382f70042 0x1f241308686809f)))) (q (q (q (w 0xbdc02783d102c6 0xe7c37b836700b2 0x3dc3f3835f0ece 0x10dc233404f8042) (w 0xdcc38184a915e2 0x142c164868706e2 0x11c403980bf0b26 0xd9c15e804f155a)) (q (w 0x1f9c13080210dee 0x275c01e41e381ee 0x8407b81e0807b 0xd9c15e826103c6) (w 0x26dc38141e181ee 0x13c3f0851506ee 0x1bdc2d280e30d0e 0x13e01086870372))) (q (q (w 0x3dc027824f0fcd 0x13e01086870372 0x2bc19e874100ad 0x1af4131862b060a) (w 0x38e130866f064a 0xd7c3b384e10f91 0xdbc01e41e381a6 0x84071807704ca)) (q (w 0x13c0678442849f 0x15ec127866f0372 0x1a1c18286f700e6 0x43a027c02101c6) (w 0xdd414a837713ae 0x203402c806b074a 0x13c1f887d31576 0x2c18f80e30b8e))))) (q (q (q (q (w 0x1ae0f0804f8042 0x16941df83790aed 0x2ab4035866f0372 0x13c3f386f70042) (w 0x97a035c68701ee 0xe54154828b04c6 0x1bdc35e823f0dde 0x56403582610cde)) (q (w 0x8407b804f0fce 0x19bc12286a4819f 0xd2c2f584710a2e 0x1bbc1ca82a90516) (w 0xe7c00382611346 0x1ac3f386f70042 0x38e067804f01ee 0x624071812d0485))) (q (q (w 0x268c3778399017e 0x9841b382bd019e 0x1f9c37b839f00d6 0x3dc0058007009e) (w 0x19bc108804f8042 0x1ae35e826304c2 0xc941a680970d7d 0x1aac131862b00d6)) (q (w 0x28435f406b809e 0x1af405e80cf8bd6 0x1ac02786ab0122 0xe6437b40918c56) (w 0x1af406786aa817b 0xf2027c62b009e 0x1ac03b804f026a 0x2c01b404f8042)))) (q (q (q (w 0xdda01bc04f064a 0x85410e87011066 0x27c2d083450c16 0x564264862b0bd6) (w 0xf2067c66f0372 0xdc0678093012a 0x1ac34380f700ee 0x13c19280910042)) (q (w 0xf63bd86bc806f 0xda027c12f006d 0xc1c01e403784ca 0x13c01b871f012e) (w 0x86010806b0d0e 0xd3201bc2c31135 0x34c3e2403d8166 0xe0698002809f))) (q (q (w 0x1302035c0d3097d 0x34c259409181a6 0x25606984b68127 0x246a067c0d31301) (w 0x34c54540e381a6 0x43e0698a7281ef 0x299a096c0d3035d 0x34c07a41af81a6)) (q (w 0x70e06981c281eb 0x520bcc0d302f1 0x34c4a8401581a6 0x6d606981b483c3) (w 0x44a108c0d304d5 0xe541b540d381a6 0x8fe10c81138cde 0x72633781c90cde))))))))) (q (q (q (q (q (q (q (q (w 0xa2c168424f84c2 0xa2c16886aa84bf 0xaf42fb83490bbe 0x57a135c32306ce) (w 0x9ae04b826b01b2 0x203c2f580510391 0x30407e80b50a6a 0xc8c135862b0186)) (q (w 0x1112028c6b30042 0x1aac0ac84c904c6 0x17ac12781d304c2 0x3060288108816b) (w 0x1c0c305812f0e39 0x1dac1b2812708ae 0x74c3f482610252 0xc1402886cd0182))) (q (q (w 0x2a5a028c0b5069a 0x6b41a483b50516 0x13c4262858d03fe 0x9c04b86ef072a) (w 0x74c130866f00a2 0x45426f40518182 0x30608a8352816b 0x20d2061c1150d8d)) (q (w 0x16bc2d685b702ba 0x12d402c806701fb 0x4a6132826106de 0xe9a0e4c0df0d01) (w 0x1bea127c0af0ee6 0x1bf4336868508a6 0xcf405785b484d7 0x1b4033862b0066)))) (q (q (q (w 0x10bc09484b500b2 0x1f6c2fb891d056a 0x7fa033c2d50bee 0x1ba40bc406d8376) (w 0x1ce44f941298cb2 0x104c42f83b284e3 0x1b4c153863084fb 0x1b4c153868c854b)) (q (w 0x167215ac63104c2 0x12a4328809d125a 0x16417e82bd026e 0x1a340f786e9056a) (w 0x18c41308ac10da6 0x1a3403282a4856b 0xad435882610c62 0x1762152c2650b9a))) (q (q (w 0xad633c86190722 0x1eec3dc83cf02b1 0x1bc03480fc858b 0xfec292406980b2) (w 0xa5c014852d085a 0x99416287d305fa 0x812034c0690f76 0x10411c406f93ae)) (q (w 0x7cc0af40fd846e 0x6141f542058b3a 0x24c25d42378dce 0xb265318534858b) (w 0x1c5a168ca130805 0x153c0ac41b5836a 0x104c14442d5851a 0xb961d088de85bb))))) (q (q (q (q (w 0x1c2a04ac0950a4d 0xa6414442e78b12 0x52c0a4838a85d3 0xbd61d1848485df) (w 0x111a17bc4dd0a61 0xc5618c830f88d2 0x90a046c08d0fd1 0x54c17741d183a2)) (q (w 0x57c46b84ee85df 0xcae1228100863f 0xaa2075c0eb02bd 0x2fa00cc0190036) (w 0x1c4a00dc0410086 0x6b41db43318496 0xce60b384d703fe 0x1bfa0bbc3a102ed))) (q (q (w 0xb2c083431d863a 0x6e4186867c820f 0x14d21a4c43f087a 0x143c2fc434b8042) (w 0x6aa1a8c7290cca 0x17e21a9c13f027a 0x92c10443558e52 0xd86425892a86b3)) (q (w 0x15121acc3590c61 0x92c0c68365840e 0x76411a81c286cf 0xe74048855886d7) (w 0xdd611185b286e3 0x10aa1bcc4a90ca1 0x5642648065041a 0xdee0ac84c90a12)))) (q (q (q (w 0x10aa1c5c1350bc1 0x56426480650896 0x1b84113437b86f6 0x3c415380590f1a) (w 0x10443f283c6873b 0xede07b814c8767 0x132c11e81bd0366 0x19e43548545054e)) (q (w 0x8f61bd86a30c76 0x8f21dfc1390b6d 0x103a11ec3b3021a 0x4e42ec43b386f6) (w 0x14c1e8c5b7079f 0x56429f868b00a7 0x74c113830d073a 0x1ac211ec23d0766))) (q (q (w 0x19e4357866108a6 0xece32386fc873b 0xc6618c882f0d9d 0x13f21eac23d0211) (w 0x7640e083d781ee 0x1c1427180a707d3 0xf5411386d7054e 0x10a433c863b03de)) (q (w 0x8f40bb86a9022a 0x8c113417786f6 0x1cec10f80af070a 0x19e40bb8661154e) (w 0x8f4114402386f6 0x16dc0cd83ce82ef 0x5dc113868b08e2 0x8c4a6810c82ef)))))) (q (q (q (q (q (w 0x8a608a82668047 0xdec33c86470d61 0x1b0416843858046 0xe8400582d7038a) (w 0xa541ee84ac838b 0x1b6c0e585490512 0x216447381d3038a 0x17620e2c3a11052)) (q (w 0xfa427141cb8336 0x3c432c8705013a 0x16417e82bd0c8e 0xecc1dc81ef0002) (w 0x8c1c281c502ee 0x1782000c229047a 0x11c42de819b0272 0x1a8436881d3044e))) (q (q (w 0x12ea000c37b0002 0x4dc4e74023821e 0x1be1c0806e82ef 0x4e42dc419b822a) (w 0x6000819a838b 0x46c0cdc1a70d01 0x66e125819a847b 0x12ea1bdc06b09e5)) (q (w 0x194405681af0442 0x1ab21c0c6bf0476 0x83c4c986f10fa2 0xe840ba802d05c2) (w 0xa6e14d85f6841f 0x1a321c2c0010e02 0xdbc1b684a90b2a 0x25c11180468767)))) (q (q (q (w 0x22cc1a780df006a 0xdb414c860b0952 0xecc00085f706de 0x11e00083850536) (w 0x172c35f81391565 0x17da14dc2270d5e 0xecc14d438591aa 0x214dc001008e)) (q (w 0x4cc2f543b3870a 0x37c05085c70c16 0x11c113823b0d7e 0xecc355829b0766) (w 0x126a023c11504ce 0xe841b485910192 0x83c36483b306da 0x28602383a10002))) (q (q (w 0x99a064c3a10905 0xbe2050c1150142 0x4050820f85a6 0x92410285b28143) (w 0xa6e238851701be 0xbe60a4814b05c1 0x81a1b4c0ab0239 0xdbc30743cf831a)) (q (w 0xdb400043d581be 0x4740bb80c287d3 0x30e0ac84c9022a 0x46c1a981af0975) (w 0x6be09c85ee82ef 0x81a025c1390095 0x1c0c36e8aad0496 0x15141c282078d0e))))) (q (q (q (q (w 0x11c0f780a107d2 0x21641a540478002 0x11c1cf800100ce 0x1512000c3b30142) (w 0x405081ef040e 0x45413383e90766 0x75c03e81788003 0x209c1a186670c66)) (q (w 0x194424680df0536 0x132c0ac84c90952 0x9240e440478a8a 0x41d2819c8143) (w 0x6cc07181e282f3 0x138c2d280ed01d2 0x3a637d86550dca 0x62405083830c1d))) (q (q (w 0x2fa076c3a50faa 0x119411983f51536 0x91c26185730b0a 0x3a40cec4f10afa) (w 0x1bec1cc86550dca 0x1a2c38480ed0de6 0xe640ce865081d3 0x1cc2b580e881db)) (q (w 0xfc03540e98002 0x57c08d80bf002e 0x11940de82350466 0x91c261814d0b0a) (w 0x13c42be81590992 0x3a60748700802f 0x6ce30381350bcd 0x72625481370b99)))) (q (q (q (w 0x184419d81a70141 0x194411185f1026a 0x4540ac84c90392 0xb2c1f341e38d1a) (w 0x5e40f1420785fa 0x69438b417981d2 0x10b41e9840b04e2 0x1a0c34281e3885e)) (q (w 0x8d600081790467 0x180c1cc818d0fd5 0xb2e30486070bea 0x5e412482470706) (w 0x8d400080730ad6 0x28610180a0848f 0x8840ac84c90596 0x8d412383830ca2))) (q (q (w 0x3a400080730ad6 0x6f4094417982f2 0x4d430880df104e 0x194411082230be2) (w 0x1a342a284cb0392 0x1a1c074c0e902f2 0x56426480a08253 0x5e609c85ac8143)) (q (w 0x4a41c180a10c15 0x3a6074870301d2 0x183c323836f0da1 0x1c2a050c68b0142) (w 0x11c422c8589084e 0x12a42ca412981d2 0x28424a8129026a 0x92c2ca412981d2))))))) (q (q (q (q (q (q (w 0x3a40508129037b 0x4a628c826c8143 0x6f434341c98816 0x28607480a10e02) (w 0x3a656083830169 0x87a0dec2ff0d5d 0x80e24685f9015e 0x37c1b6836f0c21)) (q (w 0x34a074c0e91382 0xf1a10fc2d5022e 0x1a3408482358fd2 0x28fa123c15f012e) (w 0x45412382cb877e 0x91e07480a102be 0x176a19dc78f0511 0xe8c24e8a070526))) (q (q (w 0xd2e0d785ca8687 0x16e21d9c7310511 0x56411d84c90096 0x2be4144404b8212) (w 0x16ec57383190db6 0x170a18cc34304fa 0xfa62f383e78272 0xbf416f8005160d)) (q (w 0x1644a68a070f32 0xc640ac84c90236 0x405082290096 0x574244811a800b) (w 0x19ba025c0e9000a 0x25c11a415d8932 0x4543dc85788453 0x5642648229044e)))) (q (q (q (w 0x12c074800502be 0x1405082a4800b 0x17c409985cc8097 0x19d414d809f0c22) (w 0x3a4002815f0096 0xa5c2ed4005848e 0x2704002404b88a2 0x10ec02581488453)) (q (w 0x25c359404b876a 0xc430a82128293 0x1b24382865b035a 0x1f4c17f83a30dfa) (w 0x16403286b100ce 0x57c26480970236 0x4114836d02b2 0xc600280e90142))) (q (q (w 0xe9c109c1390b69 0x45435982270f4a 0x132404b80a1000a 0x3a4018815f02b2) (w 0xc6050826e800b 0x3a633982050ca1 0x142c20e81ad0845 0x3c4125871509b2)) (q (w 0xdf403e892c8453 0x1c342858517083a 0x160c1a6423589b2 0x1641a7829305fa) (w 0x8a404b82350236 0x1a2c36880f10dca 0x28401886af03de 0x92c36880f101d2))))) (q (q (q (q (w 0x24b2114c0050d16 0x57c2ce8651014e 0x3a40f78229044e 0x1a2c368824b01e2) (w 0x8a600280a10dca 0x8d605a878f024d 0x47404b87e9024d 0x132405a823500b2)) (q (w 0x454137842902b2 0x46c02c8206846b 0x5640af84c9012e 0x1d2a103c2350cf2) (w 0x191c03e81d70d8a 0x7bc0af859d0ca2 0xc4103824b046a 0xeca103c0a1000a))) (q (q (w 0x25c1a782930ada 0x46c02c8031073a 0x145c264823502be 0x1254103847102b2) (w 0x72a018c0a1000a 0x89c06ac0d5026a 0xe2a0e5c0b508e2 0x72c078837d0446)) (q (w 0x11c428b8229016a 0xb2a0e5c0050062 0x46c0cd815f022a 0xc40ac84c90396) (w 0x5ac0e14031800a 0xe9c526886701de 0x1a0c33e865d01a2 0x1a1a08ac0a10002)))) (q (q (q (w 0x76c33c87e906b6 0x57c08d809700b2 0x1a140ac84c9046a 0x1424a80010cfa) (w 0x2d20b5c0a10062 0x194411185e1026a 0x66e12580f10da2 0x75c0e083d70235)) (q (w 0x1674264814100fa 0x66c0ac865102be 0x7bc002816b0496 0x35405a41c18142) (w 0x1a1a06ac4710d16 0x1640ed867906ba 0x19f434280d50236 0x12540ac84c9044e))) (q (q (w 0x92c0cd823c81ab 0x7040ac84c901aa 0x35601880050002 0x3c627f80f108dd) (w 0x9ac0b5824b09c6 0x1424a84710a2e 0x452018c0d50062 0x1ca208ac68b11e2)) (q (w 0x45402380f1074e 0x13242628031044e 0x11c40ac84f10a2e 0xc6002849501aa) (w 0x2ec213836f06f1 0x24c23540478d66 0x34c021807b015a 0x164c28b8357043e)))))) (q (q (q (q (q (w 0x1a431c40d588e2 0x19c3f3832906de 0x1214182805280d3 0x19e403483a30906) (w 0x364023822701aa 0x2840188005092a 0x1a0c34586370cfe 0x11e00081590a7e)) (q (w 0x11c428b88f1076d 0x1acc11380a700a7 0x11c0af811b012e 0x28400281590992) (w 0x1a2c31b867f0062 0xdcc16c82f4808f 0x1942034c60f0aaa 0x31403480350446))) (q (q (w 0x1b7c359846d0176 0x118a01ac0d90646 0xe02034c3af075a 0x1a4278858d03d6) (w 0x2ee12584710b26 0x3162fe81350bb9 0xc14166848108cd 0x1f4c1d18483090a)) (q (w 0x14fc24a833d00b2 0x356238859302b2 0x35408b80ad02ed 0x88c03480bb018a) (w 0x132427b83d50442 0x5642a286510b26 0x37c01a822708e2 0xc405084950002)))) (q (q (q (w 0xd600280470496 0x1de411c81ad0415 0x462056c3230a16 0x92c05684d90292) (w 0x75c034874a815b 0x57c2ce8593014e 0x2b411384710ca2 0x7bc023824b006a)) (q (w 0xd601880050142 0x4ec33c825f0b3d 0x11b41d18097057a 0xc4000808b0d66) (w 0x11e06c80350142 0x19441a280810611 0x2840238227015e 0x34432e86370cfe))) (q (q (w 0x5240af8047806a 0x89a053c0310142 0x197402380a701fe 0x2cc2aa4047806a) (w 0x123407c86b30172 0x22c14d84530746 0x145c12586510092 0xd7422740a788e2)) (q (w 0x34c02c86af0fa6 0x1bcc33980af1256 0x13241ab84950caa 0x1cf4053822702b2) (w 0xd4023824b0ca2 0x2840188001000a 0x2b42298728815b 0x11c428b80df0406))))) (q (q (q (q (w 0x194439e80a7044e 0xc401a80470496 0x600080a1000a 0x57c110807d0e95) (w 0x407482050b3a 0x11c4328859300d2 0x1401a80470496 0x1fa414440018142)) (q (w 0xda2018c56d000b 0xc5c421403580c2 0xc8c226828e808f 0xc8c226827a80c3) (w 0x28625586f480d3 0xba2053c2990a29 0x2b61a6834f062e 0x123a059c1730011))) (q (q (w 0x58c0b840b988d2 0xf744ad82e48177 0x9c4c983b4818b 0x3161d080c481a3) (w 0x110c21f83330625 0x1afc51581fe81a7 0x37e0a1837081ab 0xb72074c7310675)) (q (w 0x3c6217842d07ca 0x25414840f98172 0x25605780ab014a 0x17c0dd81b1009d) (w 0x13c4262833d03fe 0x7f40eb81c281ff 0xec0b3805f03fe 0x10403585508077)))) (q (q (q (w 0x294055811709ea 0xa4c0908004822b 0xec08e40058512 0xee39985070232) (w 0x1a0c33e80250cf1 0x466558815e804b 0x2c08182d90659 0xf6192803c8207)) (q (w 0x37c058833900ad 0xa3426b853b036e 0x151428383f102ce 0x145202bc4f10b1a) (w 0x10e42f040df924e 0x23426a411d8b9e 0x17640518024811b 0x4ee1f282888243))) (q (q (w 0x1aa05dc28b0175 0xe0c2f941498162 0x7bc22086510492 0x7bc000861906b2) (w 0xe0c10d81de82d7 0x4ac2544171929a 0x5ac10d865102e7 0x5de380817182e2)) (q (w 0x1c240cdc50106f9 0x7bc2388517129a 0x5c4000862f0d16 0x23642c3417182ee) (w 0x4220bbc493091e 0x7bc133406980d2 0x179414382888383 0xebc1d4843e8387)))))))) (q (q (q (q (q (q (q (w 0x6dc05880928397 0x8540bb803283b7 0x86409785ea82ef 0x7043438395135a) (w 0x7ae2a2850703de 0x13b410a838303bd 0x12420efc17103d6 0xc141e180cd07a6)) (q (w 0x25c1a7834d0516 0x16342a2850703fe 0x80e01981eb89e2 0x171c38981390bd5) (w 0x7040ef812b0952 0x8162cd81c083bf 0x15e37a80570d61 0x2c4049818b0111))) (q (q (w 0x8540f58033036e 0x59c4d681ff0a72 0x7bc32c86f50da6 0x6e40e585450a0e) (w 0x12044c4f10afa 0xa843a24207853e 0x2e409d84928417 0xfb406b85d88173)) (q (w 0x15142db85070272 0x35e341861902ce 0x22412587ad05ed 0x5c40ef818301ae) (w 0xf4206bc3a514f6 0x47209dc4a90e26 0x164c265854d0662 0x4bc238854502b2)))) (q (q (q (w 0x35c095813b0112 0x77c1d2818314f6 0x1d4424740d782e2 0xab42348707000e) (w 0x4ac43b82ff0712 0x60c1338393024a 0x7bc06b827d040e 0xa2206bc17103be)) (q (w 0x7fa023c52b008e 0x14e208ec53903b6 0xb544d681b7032a 0x1ac432c86f502ce) (w 0x6dc0a481fe824b 0x4fc0c581a5029a 0x4941be84ab042e 0x11c428b81b90396))) (q (q (w 0x13c42be85450a0e 0x1444145859e824b 0x13c42c6808b072e 0x14ac088413b83de) (w 0xbe1d2802f0293 0x95409c87130bb1 0xd418882110b6e 0x14fc2a28733015e)) (q (w 0xd61ab863702b2 0x4ac2ec84a90e25 0xd430c818b825e 0x117c23340358d1a) (w 0x4d415984a903d2 0x169c05180b10152 0x19f40128121061a 0xcc4fa828d006a))))) (q (q (q (q (w 0x1a0c33c802f0d1a 0x11fc0f786370cfe 0x11c42c981df129a 0x5642a6853f0a5e) (w 0x5c406b84f10b1a 0x7040818916804b 0x5240198125057a 0xe940ef894d03de)) (q (w 0xbe0b880d7004a 0x3f409f81a50239 0x22412584ab06fa 0x72c0a48033005e) (w 0x132c2be80250372 0x151427885170a0e 0x5c40f7894d08e2 0x422012c0d703be))) (q (q (w 0x1edc4fa402f8276 0x13c42c6802f0066 0x77c06b86830cf2 0x42201ac02503de) (w 0x3e2017c02f0942 0xcc02b837d042a 0xd42388517005e 0x5c40f780250dd6)) (q (w 0xa02012c0d703be 0xbe12585070996 0xafa01ac36d0051 0x165c1448473066a) (w 0x13c42be834880af 0x2446083c68113 0x28e1f083c68013 0x213400484750916)))) (q (q (q (w 0x55405188de8013 0x115c04440098012 0xcc1e383e10916 0x5c4004839700ae) (w 0xdfc1b681ef004a 0x2564115816e8013 0x241d8405794c2 0x8140b8802507b6)) (q (w 0x79408382b68013 0xa241f085a28113 0x32442682b7059e 0x5c4051c3a10052) (w 0x1bba004c009004a 0x9a44d64025817a 0x2f60dc85a502ce 0x2860dc818d0142))) (q (q (w 0x16da05dc0bb03f5 0x16b2064c1c10262 0x3242d983830262 0x11c428b821b0382) (w 0x3241c681c08193 0x35e0d882568193 0x7e207cc8bd07b1 0x1514283865101ae)) (q (w 0x35c1288aa081af 0x12541f981f10ca2 0x59c33f863708fe 0x324278857d0b1a) (w 0x422081c0090d06 0x9a407e406180c2 0xcc05881b70126 0x7fc326853903d6)))))) (q (q (q (q (q (w 0x141c0f78167017a 0x6e40e585450996 0x2c610a84f10afa 0x19442e181370f45) (w 0x151428389ad02ce 0x9242d240bd8206 0x86405886ed0366 0x2408181b9017a)) (q (w 0x32410286eb0192 0xf6c02b80f2817b 0x81450781ef017a 0x26f421f40578192) (w 0xba05ec4f10afa 0x12a2017c6ed0162 0x11c428b826d041a 0x2d418f40b180ae))) (q (q (w 0x7cc05e40b585d6 0x176409a81390232 0x405882150432 0x2f600483f30c32) (w 0x32634581730201 0x2f602b818b0179 0x28437e802f04d5 0x11c428b81ef017a)) (q (w 0x2402b85450a0e 0x123c2548200805f 0x85410c85d9026a 0x11c42c980010162) (w 0x73a050c0570d1a 0x9b40fc81fd04a6 0x151428384710a2e 0xbfc145829c8163)))) (q (q (q (w 0x2840978618817b 0x59c05882190bb2 0x18dc33f86830d1a 0x7e2050c057005e) (w 0x18c0ca812d0a72 0x2f40db86b10a76 0xe8c0f7808b0066 0x13c42c68507005e)) (q (w 0x59c3748659040a 0x13d402c85450142 0x2402b8ac90dea 0x22e4208054805f) (w 0x4ac36980e70c21 0x2402b8ac9005e 0x289a004c1c10142 0x7040048331025e))) (q (q (w 0x49c25440098142 0x322017c7090202 0x5ac02b84710a2e 0x2840cd802e8143) (w 0x240f7816b11aa 0x15c10284710a2e 0x87405d80e4805f 0x56429f85450a0e)) (q (w 0x28652f80b680af 0x8140048821005d 0x9e01382368013 0xbe28085b30bf1) (w 0x2de29584770511 0x2ee295831b0511 0xc3a064c8350b9d 0x4dc2d740e58642))))) (q (q (q (q (w 0x4e42d740e78002 0x17cc1ba85d101e7 0x145c30c862f01ce 0xba000c00108e2) (w 0x145c32e80010e52 0x4132800908e2 0x37e16980de805f 0x2ea00bc399002d)) (q (w 0x39e1d2818311ce 0x1cc411380bb0cb5 0x173402c86e113aa 0x3c56086d3054e) (w 0x1bc0c18a7b04ce 0x138a05dc02f074a 0x1ba456086f5002e 0x5e017847f0cb2))) (q (q (w 0x3f60378183005d 0x99c01782f114f5 0x3441a7410380de 0x16ec57c82930296) (w 0xbc133800f0246 0x17dc0c1852a81a3 0x28fc09b804c820f 0x4e44ea863901ce)) (q (w 0x3c2a287330b6e 0xbc133806f020e 0x1de428b800c801f 0xbc05d807308e2) (w 0x8cc037400f801e 0x5c37e404d801e 0x191c0f186ca802f 0x41c0c180170026)))) (q (q (q (w 0x134007802f00de 0x3e037802f1042 0x1d942e487fd0c19 0x99c13e810301a2) (w 0x2d2009c06f005e 0x19f421783e5024e 0x3c017801304ea 0x1b141e7401780de)) (q (w 0x1514323824b0d96 0x9d415280170012 0xbc13380fd0026 0xbc410800f00de) (w 0x1eb42f9400f80de 0x132c31887810872 0x18840c1859300e6 0x5e08384710a8a))) (q (q (w 0x18a2026c24b06c9 0x3f4009863106ce 0x188c30c8009002e 0x3e017806f001e) (w 0x4e00481310b69 0x3e0078265001e 0x1ba00bc0090cdd 0x32200bc01704ca)) (q (w 0x712017c39100ca 0x20d40bc406f801e 0x1ccc1df806f00ca 0x1ac2037c1350a8a) (w 0x3c33c8183001a 0x11c42c98517002e 0x1cac1c1852a801b 0x2d600b800f0222))))))) (q (q (q (q (q (w 0x3c088836d0a55 0x2d421540bb802e 0x564264800d00ca 0x2ec191400d8002) (w 0x30c04b834d001a 0xa12006c00f0002 0x564264802f0722 0xbc388816c805f)) (q (w 0x3c0ac84c9056a 0x36037800d044e 0xb042d281d7070d 0x63407683f9033a) (w 0x253431487ab0e36 0x186423f8017092a 0x189c30e86230c26 0x52400780730ad6))) (q (q (w 0x722017c00f002e 0x122c4e3821508ae 0x44415c824b0926 0x3c01780610c62) (w 0x40068619002e 0x5c4a084c6805f 0xf12030c00d0002 0x6340d285ed121e)) (q (w 0x18c409c804d0ba2 0x1c8403086eb0b5e 0x2884238835f0a2e 0x188c313802f044e) (w 0x2400686190c26 0x260008017001e 0x5c00488210001 0x2611083868003)))) (q (q (q (w 0x413280130001 0x364f2817a8003 0x2007c2310001 0x64c0004013838e) (w 0xbe0cb8000802f 0x2026c4490001 0x3ec0004061820a 0x2d6121800080df)) (q (w 0x6fa05dc00f0321 0x98400040c3801e 0x34613180008193 0x2073c2410001) (w 0x175400040ed839a 0x3f6302800081f7 0x2081c00f116d 0x154c000410593ee))) (q (q (w 0x4463448000820f 0x95a08cc6b50001 0x106c000411d801e 0x48e00787548243) (w 0x207ac00f01e9 0x279c000412584b2 0x4ae00784bc824f 0x2096c8610001)) (q (w 0x3c0f0412f864e 0x4ee3ec80008263 0x20a2c00f0289 0x744000405180a2) (w 0x45600781148003 0xea0a4c00f0611 0x3c06b403b801e 0x3e00780b081af))))) (q (w 0x1f403f85410885 0x149423e407d814a 0x10f203fc5fb0ca6 0x2c62a086750a26) (w 0x1c920aac85d0de5 0x5ae08780950aca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,56826228947471803238989939),(1,1805962143481282566),(2,118211728761036),(4,4575337525763365085218),(6,76473745587107379572523122),(7,37783138170996720241262626),(8,157235464626198),(9,12148170866),(10,435608955238972847604334823372807269957642),(11,15772000427),(12,517972787932028935),(13,58830448975883),(14,136901345615986),(16,16107921555),(17,30225174866419711819833354),(18,1080992568865349731),(19,626472924366146531271623958642),(20,129208120197234),(21,132505044328590),(22,1058472920454586482),(23,15771984011),(24,968387733029568626),(25,14362787926),(26,139103993389170),(27,901329760961706433389148102732),(28,128103306305670),(29,15975393834818532007958),(30,120410952900755),(34,1040418382992457758),(35,5111783787106052186673450977951859),(36,986406528108871734),(37,5132046385134865543614059080925298),(38,98415552807026),(39,3948053620326769246214),(40,16107888754),(41,37783396425401655936303119),(42,136905372631244),(43,8522940745993075220505),(48,14698111123),(51,14698537099),(52,9335174024062515658866),(53,1823976541990764550),(54,11437499269896189689875),(55,14698127515),(57,416),(60,139103724822642),(62,916146359717950851494646571027),(63,9298276030116714438770),(67,1504245711217672223),(68,616565172294882412766738841714),(69,75264524637602519310827727),(70,118211392815134),(72,1841990940500246534),(73,1751918947952836614),(74,193140409412957761349448032266),(78,50032745373715),(80,37782806138634783120924706),(81,136904970133618),(83,1139537714016346311),(86,1040451924875903126),(88,7505115550092952816780514607906870),(89,1040430481513177223),(90,103366039781530),(91,76171514199750018095030387),(92,1121528812058116210),(93,163834346430474),(94,13208954238095219023910),(95,58830449360938),(96,819738698756382743),(97,1378131176279400466),(98,8892389116447519326322),(100,183),(102,63779392602162),(103,14942272545964605792262),(104,159),(105,916177787546131378791088799762),(106,767592345192441855355444781078),(107,307043890049689275323918860316),(111,1139539913844941007),(113,3800479667736824397834),(114,1121513417150193778),(115,1400987),(116,1058464124160827534),(117,50029859618835),(118,12013690994),(120,136905372819668),(121,10604453918),(122,27202085446041802861789190),(123,1823976542863245327),(124,4427691510631579942946),(125,120410080436338),(126,136904365744242),(127,284758551490908690920688050198),(128,175929981108279),(129,168229104672791),(130,139104932954293),(131,129207314825355),(132,119861197521010),(133,190229135450138),(134,139103926280399),(135,14351814606019314769930),(136,136903292002418),(137,1080990366620385302),(138,32040334496783530580992023),(140,139103388999794),(141,157232243359758),(142,4575242923781300437020),(143,1121528813870399670),(144,129206375235757),(145,65889777709046191922167814),(146,139103456174248),(147,139103993348269),(148,563013732343971896),(149,4206308037359239970834),(150,132506923581613),(151,124259243548786),(152,16322417255883433553510406),(157,120410953302163),(162,62678001704991),(163,94018043199622),(164,4206308042307042295826),(165,124804368777350),(166,222108060123170),(167,92918531571846),(168,9298240006262598221958),(169,99515601338502),(170,9150639029324633497699),(172,428),(174,131953609400343),(175,2080587798),(176,563016481727365219),(181,3991996743188942522148337431290417021144195082),(186,1058472920454709362),(187,7505108117011517682355288492417074),(189,1139547610090717298),(190,48384350765078),(191,8486213926214093299735),(192,1117024662876241951),(193,16980582641),(194,139104932405362),(195,1040445325591035990),(202,1751943688038268943),(204,1117024664419942582),(207,130304208887976),(215,136349173612568),(218,2515303549404408924402198767779874),(222,1117001568769474638),(225,5132066196407472397690141375299699),(233,15503909071),(238,190221619118106),(243,14943150779228225789974),(246,47832447049742),(248,503677388511116232133760281814015020556322),(257,5050775608254090963024653404487718),(260,1116992773749702686),(261,118211392774279),(263,129208120205519),(265,12215066678),(274,544983388365463574),(285,5301854234),(287,8855473083354129309718),(294,8671010155020405497970),(295,3210102802481504575514),(301,819742001720664094),(302,9335174026812032729202),(310,21475328056),(312,517972787999858726),(313,127008291610738),(324,14228750536),(340,517972787932479526),(341,1540278906820018198),(343,950359037580492934),(349,1062978718434410635),(354,3689583020615439302662),(356,8855477600703759917194),(360,1058456975187476648),(362,463918595677175822),(368,1017933926738837618),(371,1855615545748914232),(375,9298275986130812846194),(380,8080642258478279213170),(381,968389382498762887),(385,85771571667005),(387,1080963976328306711),(389,968357486459609111),(392,12618090908207934595091),(394,1121514519010885746),(398,1121520566727778418),(401,120410953375858),(405,175934545010743),(407,14363025563),(411,1135041810433212531),(412,886458763679773548575596142614),(414,2080555022),(415,109407246106646),(416,563016481593032760),(417,626470506293146374778295804018),(418,30790016974870),(419,136905372401833),(421,16643981336),(424,104580126996799920915529759),(425,20267163662),(426,12214255644),(430,76171477306278366437564558),(431,424),(432,3209985700643714883598),(433,27505128679287941501263894),(437,4206132396422405898246),(443,14698479773),(445,1346594981489491974),(450,16175128795),(455,36574286205931623916429337),(458,131956831862823),(461,194620672491619),(463,15705333875),(464,129208120270962),(465,15705358563),(466,15436898419),(467,1288077325875011610),(475,3689583020616311783439),(484,1040455772025569414),(486,1040455773166624950),(497,9150548930945954291766),(499,15436292198),(500,15435874328),(501,8855486620552029077654),(528,136905372631213),(530,8043600154838469697559),(537,1666451723256750181),(544,1116992773749678110),(550,139104933027954),(554,1693419988130136120),(557,1693419988130267192),(558,8195009592078595304595242908794914),(563,208915598835772),(564,136905641074802),(568,413),(572,9335169523759611019379),(573,1135020366264647741),(577,124259512524914),(580,131955220013071),(582,1116992773615460380),(591,131955221053455),(592,136904634490982),(599,1121528814138876111),(600,529893348768790964247219265566),(604,189172077151043598),(605,213311967100962),(610,3449143),(612,3514655),(626,1085496716705489038),(627,50033080918045),(628,3187043),(629,3186987),(630,139104932528242),(632,420),(634,56628540162062),(635,3547439),(636,3186995),(641,1139547607003398258),(642,2914837795464362057750),(643,3547447),(648,1612345298024710199),(649,9150404784419448447030),(650,16980336840),(654,3547457),(655,3318099),(656,9150296712869919252510),(657,1035908187906162790),(663,3514703),(666,131951194357894),(670,1135044011470151795),(671,3514711),(672,8634112154473641828406),(674,432),(675,224308425990216),(676,124259109585010),(677,1121520566459342962),(678,3514715),(685,10402127886),(686,1612416773058781282),(689,1135033560404377661),(693,3416427),(698,98968060395688),(701,3416435),(702,3449203),(703,1139539913509298381),(710,3449191),(714,68727597850684),(716,11437526324480443850790),(724,98967590625448),(763,1794248),(768,126456052187175),(786,1139547610090455154),(790,71032952232058840738758770),(794,819735405792378934),(798,927840490828922958),(799,120410952753266),(800,16980517095),(805,1974477),(808,491576),(817,1139547610761625714),(820,9335110971468507898056),(824,1139534962686836850),(829,927841589400092687),(857,120410952876146),(860,9335174026812368273522),(863,5301854230),(877,74962293205176722878677106),(885,139104932995186),(892,50029859676174),(901,1693485959163576376),(902,3383583),(905,4026982425),(907,517973337956999210),(908,14430101639),(912,3481959),(915,8523328107242841112599),(916,12215099446),(920,129206509478030),(921,3547423),(922,118211392708743),(923,127008022667399),(926,136351656902713),(934,1396182408629731366),(942,9187564045422250147870),(947,3481903),(949,1121530463741853896),(951,4612167953620597465117),(956,3416445),(961,1058472916629209118),(962,819754099772031030),(966,127008023109774),(975,8486484121853924925523),(978,963870386419859479),(981,8633787858466026315806),(987,1974377),(988,1966233),(989,118211392684167),(995,9298275992726473170974),(997,136349642858551),(1000,129207784136843),(1001,129207314800782),(1002,1139543212648317098),(1006,3481963),(1011,1058466323049865370),(1022,16175161517),(1031,120410617782426),(1038,175930249510941),(1040,16712081639),(1041,12765628834200219279389),(1042,1040449725517127830),(1064,9335137963375833579550),(1067,711652309847171095),(1071,129758144356491),(1083,138553096478876),(1092,9298240006267967471818),(1099,118211594018951),(1116,916177787583101432530488442964),(1117,1085496717980950733),(1120,127008761258150),(1122,127008022642823),(1130,16175128777),(1136,16712106041),(1141,1121523315976560841),(1144,175930250043445),(1149,1612416773058781222),(1150,13208990287230585585702),(1161,136351656837177),(1164,1080983767805583387),(1167,9298240006267967594703),(1168,13651153627726985224245),(1170,129207784562827),(1173,1288077325875011598),(1176,13893156879),(1190,16980517099),(1204,139104932528309),(1209,118211392749703),(1214,8043600130098720235574),(1215,445884951620042758),(1224,1630362445917470759),(1230,138554573168812),(1234,1058470171944542378),(1253,129207784546474),(1254,86871082917903),(1255,113260302041103),(1258,129206508986507),(1272,7933045807683017572498),(1276,16712081577),(1283,1085496167688167622),(1284,1116991675178483832),(1286,129207314800775),(1287,16980517037),(1289,124806650757288),(1296,8486430102296889712670),(1312,963870386016215063),(1315,1035926881885814886),(1318,11437373169657520111647),(1329,127007485730951),(1333,1085496716705767594),(1334,1085496717511073962),(1342,13283268087715086483494),(1345,767614100285683726121861111835),(1359,15054155518791203438630),(1360,886401339703400408729478545442),(1363,1117005969499996217),(1364,13208386729564038815799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x5b6217855d05fd 0x3841aa416f8732 0x17e4411866081c3 0x5c633287290cda) (w 0x96c318881d0be5 0x1acc3d241738c5e 0x11a43b54179812e 0x11ec38985dc8317)) (q (w 0x19943b785f8831b 0x185c33686750cc2 0x64e10d83608323 0x13140fc817f0689) (w 0x6040cc417f89e2 0x46a0ccc62b032f 0x2d208ac33d022a 0x676122819b835a))) (q (q (w 0x29340f382170299 0x1b340e18033015e 0x16424f857f0fa6 0x13c426484c5022a) (w 0x193c0cc83a502b2 0x1bbc337862b0dba 0x13a0d6c3f1072a 0x194403e80ab04a2)) (q (w 0x6d40f880d70226 0xd7c154857b0e42 0x6b401286f700e6 0x18ac33786ef072a) (w 0x11fc24a864f0dba 0x85c0fc40d78332 0x2741db41ad8362 0x1cc43668889057a)))) (q (q (q (w 0x45402c849f123e 0x1b74315864f07e2 0x6de0128aa08367 0x1c8426281ad0366) (w 0x5641af84f10992 0x1b7433786ef072a 0x11fc1d280d70c9e 0x6e64a680d78332)) (q (w 0xcf40dfc09f07d1 0x3da0e0c1670352 0x1b640a6874d0376 0x18ea0e2c64d0df6) (w 0xeac15e81b50602 0xaa413880bf0516 0x16403281c50732 0x13c426281ad09ea))) (q (q (w 0x9c41d5804e838b 0xcf408a807d0156 0x6b42be81590992 0x69c09f84f1098a) (w 0x3dc0d541c5838a 0x6ec0a680ab009e 0x1bb410d874d03fa 0x71432486d50de6)) (q (w 0x1d9c24a81c1035a 0x70627884c506be 0x11e4122800904d9 0x1c5c05f840b05c6) (w 0x262388517092a 0x6940e3c7b70781 0x19ac1af87210a82 0x1504339866d0012))))) (q (q (q (q (w 0x7060e086330cd6 0x7e412281890335 0x8243d581670012 0x185c317862904b6) (w 0x13140e086130c4e 0x2606b81b909e2 0x220cdc22d068d 0x8a004c0d70306)) (q (w 0x4540d681fd00b6 0x1c2432c86e90436 0x13c426281590992 0xd4c08a41b982ce) (w 0xd7c3b381590992 0x15d419580b4822b 0xeac02941c18b52 0x7e422d80a50282))) (q (q (w 0x4542c4821b03fa 0x13c4262816707e2 0x43c0fe41c988e2 0x1a8c31d81ad0976) (w 0x19427884c5154e 0x11640e441cb80b6 0x7261f880090372 0xa2c04e897f0789)) (q (w 0x1b4417e82ff057a 0x72435781ad0fa6 0x16402f806500b6 0x1c841f88167022a) (w 0x72627884c506be 0x116c050c2b30141 0x116410d81010682 0x192436a86f30dea)))) (q (q (q (w 0x11c428b85890392 0x28422a41c98012 0x145c2c4810108b6 0x11c417340a18436) (w 0x7243e3862f04b6 0x2a9a0e4c0d70012 0x116c33280870fce 0xeec1de80cf0086)) (q (w 0x199c319816901c6 0x10405d41cd8ce6 0xc140e681cf8356 0x13e406180cd087e) (w 0x1ec0a684bb09d6 0x18cc1f8833d0236 0x56429784c90cce 0xd7c3b384710b12))) (q (q (w 0x272061c4f10afa 0x1f4c33282fd057a 0x16433d8053013b 0x11c428b88f10186) (w 0x185c33a86730a26 0x72431986670cd6 0x8c07f40cd8012 0x1bf415481b5031e)) (q (w 0x59c2cc86590dd2 0x532011c4f1098a 0x63c554806b0756 0x13d408a807d0156) (w 0x1c843b3833d06a6 0x59c2cc857d06be 0x2f207fc4f1098a 0x2a7a05ec35f0e42)))))) (q (q (q (q (q (w 0x1f4055818f0122 0x13c42be833d09ea 0x7261af872102ce 0x14c0e6c3ab08b5) (w 0x11c42c4807d0436 0x3fc22c84f10afa 0x86c0fe81f90282 0x59c27884c50046)) (q (w 0x16403281bc8047 0x1bec28881c90516 0x1c84011865502aa 0x1164050402386be) (w 0x1b5437986f501ff 0x55623880230c92 0x2fc00c803f0589 0x1edc554401989ea))) (q (q (w 0x1c840aa86270c52 0x7642ca403f86be 0xaa2042c0850262 0x6c0428169003e) (w 0x564264833d0236 0x216278857d087e 0x21402c835d0cf5 0x150433985130cda)) (q (w 0x19ac30b80b10cea 0x13c42be803f0c66 0x2fe00480d7019a 0x7fc10a80af0405) (w 0x13c4262816703f2 0x4c60b38a7c819b 0xd3c19b828b11f9 0x25c0578033069a)))) (q (q (q (w 0xea425d415582ce 0x3dc04985670262 0x45402d805f08fe 0x3340d881bb07e2) (w 0x3340a0835f0e42 0x4c44fc8a468263 0xe9406b80bf025a 0x4c606b80bf0eba)) (q (w 0xd4c08a83990391 0x2f20dec35f0ece 0x6205ec05902ce 0x7fc04081d7009e) (w 0xac40b5815f03fa 0x18ec1cc8aa90552 0x16c05e86a90d46 0x59c0de805f00ca))) (q (q (w 0x13141af872108fe 0x4cc2b1401989e2 0x123c10a86510b86 0xcc2f3834d066e) (w 0xcf44958097013e 0x2f600c81590992 0xe4156803d05bd 0x403a80070016)) (q (w 0xa0c0d0819f0346 0xbf417f842f085a 0x170c523802b0842 0x16403289f90d4e) (w 0x3e2000c019017a 0x2aa428882b11242 0x189c31486310f56 0x15f400086130c46))))) (q (q (q (q (w 0x4c41af84f10e42 0x35c05f847f0012 0x4b44fc87848003 0x40c0ec826c800f) (w 0x199c0718461087e 0x13c42be84710a2e 0x18cc0b4800309f6 0xac404885468017)) (q (w 0xae1548271003e 0x46c03e801b0016 0x19d4319847f067a 0x13c42be81590992) (w 0x2e33685410cd6 0xe602c816f0cf5 0x1c84003866d0016 0x4335861706be))) (q (q (w 0x35c1d28009017e 0x7f404b83ea8003 0x55c4b482150916 0x2384526400788ea) (w 0x13140b380070066 0x65c377847509e2 0x13240d940078002 0xe9400386ef02b2)) (q (w 0x19bc315800103aa 0x261588094800f 0x11fc32786dd036d 0x1c840ea81670332) (w 0x1c33786ef06be 0x8ac05b40078002 0x7dc06780d28017 0xcf4495811b014a)))) (q (q (q (w 0x132428f81650352 0x1d6278857d02b2 0x16c07b810f00d9 0x1d9c26280750356) (w 0x13a41cd835f09e2 0x40ea814d0976 0x189c36a864907e2 0x27c0d3833c80eb)) (q (w 0x6244e5800b0bce 0x1c00083a500ea 0x104408240758c4e 0x1d6003800100ea) (w 0x106020837b0175 0x24622c84710141 0x1bcc36a86490dea 0x1d6003894d00ea))) (q (q (w 0x25621788fb1261 0xa2c0dd897f0a21 0x40ea8931019a 0xfc408a805b00be) (w 0x2de03a835f0e42 0x3dc08781bb01a9 0x18ec351814d0976 0x131400081d5016e)) (q (w 0x45402d806509e2 0x1b205bc3f100ea 0x24c40e5406d814a 0x1b44bf83c50516) (w 0x45402f805b016e 0x59c1f8800103aa 0x13c4262835f0e42 0x6740bf40b780ea))))))) (q (q (q (q (q (q (w 0x2c2e882190e26 0x5da05ec3a51396 0x6ec0ff81f90152 0x164272861d032a) (w 0x12ec05e818909ea 0x59c003800103aa 0x1d4278857d098a 0x1d605b86230c26)) (q (w 0x18bc22087c70e15 0x162400380b700ea 0x1d6003894d08e2 0x22ec02a827f06ed) (w 0x33c06e86650bf2 0x18cc1d2816901c6 0x1ec0e7866b0cce 0x13241f8833d0236))) (q (q (w 0x1561af876702b2 0x15433d81a90129 0x7540a684bb09d6 0x199c31980070002) (w 0x19ac1af87210c2e 0x27407b405580ea 0x30c0a680590cf6 0x75433a80550a26)) (q (w 0x185c33386330002 0x1c4a680750cd6 0x374099860680ab 0x46c04f810f0bce) (w 0x19240ac84c9067a 0x6a403680f680eb 0x53425d85c300ea 0x13c4262800103aa)))) (q (q (q (w 0x1d631386d50c92 0x17c02d897f038d 0x1c840ea806d037a 0x59c27884c506be) (w 0x188c3d58aa080db 0xfc23f806d0c26 0x1c84003800103aa 0x1d40b3805506be)) (q (w 0x6ec00f804e807f 0xaa43a681fd036a 0x188c31488510882 0x12540c181c50c26) (w 0x56c03a8167007e 0x1314003800103aa 0xe201fc05509e2 0xe6336835f0e42))) (q (q (w 0x75423f80e30055 0x212015c6670c66 0xac33980b10a26 0xcf408d807d0036) (w 0x56426486750072 0x19ac31984f10afa 0xae33685410c2e 0x1ac071801f0789)) (q (w 0xcf408d807d0036 0xd7c39081590992 0xf1200dc4f10afa 0x6c0d481a7036a) (w 0x19b40158495029a 0x199c33586170a82 0xd7c390803f0c66 0x40ea800700aa))))) (q (q (q (q (w 0x93a003c55b0003 0x1dc1db401b8f3e 0x6c01987350a46 0x170c3e982ff0516) (w 0x1f440ea800700b2 0x1a9c36a8649074a 0x1e00080d90476 0x291c4fc80910de5)) (q (w 0x192436a86f5000e 0xd32003c3a5025a 0x172a00dc7bb055e 0xae2d885bf00a6) (w 0x45402c87d10035 0x3640af809707e2 0x2c07389ca8037 0x177431d80530d5e))) (q (q (w 0x8ec00d86b10d46 0x29404f83f1022a 0x6ba005c0d902be 0x14440a183a900a6) (w 0x6e401582ff0516 0xfc408a805902aa 0x29404f835f0e42 0x66c357401b82be)) (q (w 0x177431d863d00a6 0x2c00d86b10d46 0x2bc04f80a50066 0x8ec003811502be) (w 0x4b41f8800101b2 0x7743104007874a 0x36420489a5057a 0x1392005c3a50002)))) (q (q (q (w 0x2c0c484f500b2 0x11c0b9400b8c4e 0xb6c16a806f0066 0x6244e58409057a) (w 0xe9400087d109ea 0x2c30e84710a2e 0x1c31381590a9a 0xe619c82aa8037)) (q (w 0x288401c813910ad 0xb6a01cc61d0c4e 0x39c4e58409008e 0x1aa01fc3a50fa2) (w 0x11040a681f90376 0x18c01c8033007e 0x187400d89cd00ba 0x1c8426281ad0016))) (q (q (w 0xd7c278853f0a9a 0x188c313816702b2 0x1e00080070c26 0x1f4c17e810b0cc9) (w 0x13242a6811b00b2 0x185c11d81590cc2 0x1e00080d9000e 0x25cc0a8808f0699)) (q (w 0xcc0af80970fa2 0x3640ac84c9074e 0x3641d2811b093e 0x1c0ac84c90002) (w 0x1c33780070c56 0xe9407387d4800f 0x26943dd81468017 0x1f442bf81c300c2)))))) (q (q (q (q (q (w 0x2bc0198181074a 0x132408d805902be 0x364003800b02b2 0x132408d849f0002) (w 0x406c800b02b2 0x2534315401b800e 0x19ba00dc0070036 0x6c00080070016)) (q (w 0x144400483c0800f 0xd7c390864f004a 0x6fc0af400982ce 0x64011400b81b2) (w 0x2400080070016 0x57c08d805b0016 0x132400080d90476 0x13a005c00702b2))) (q (q (w 0x3e422c843f0376 0x13c42be892109ea 0x2aa40b382a90562 0x7f200cc35f0e42) (w 0x3e400c825b003e 0x24843118613098a 0xaa415884f10afa 0xd7c3908aa902ce)) (q (w 0xbcc0d383f88033 0x6402c82ff0c3a 0xd7c31887ab0fba 0x59c31482a90516) (w 0x2e003800b0c4e 0x71200cc1b50551 0x240b384950306 0x46c04f805b07d2)))) (q (q (q (w 0x1ccc06c815f0476 0x7c03540098a8a 0x86c3a681fd0376 0x141c0d6814d01f2) (w 0xac400c818f0a8a 0xaa4278858d1552 0x184c311862902ce 0x2c24a80090c4e)) (q (w 0x19ba004c0070002 0x46c330805902da 0x150430b866b0476 0x13c4399858d0012) (w 0x400380d90a8a 0xcc3c686aa8003 0x1ccc0328059074e 0x4dc48c40078a8a))) (q (q (w 0x60447585150013 0x4003839f0b8e 0x1b940a6400b8912 0x6a40fe81ad0436) (w 0x47c2a2850701ee 0x244a00cc117073e 0xd1424687cb0266 0x45c00c808101b6)) (q (w 0x61a00cc39f023e 0x6e2a28733074e 0x4fc0a0813d1505 0x13dc02c801b0032) (w 0x72a00cc5450a0e 0x6a40fe401f8352 0x47c00c801e8047 0x2e1cf80010016))))) (q (q (q (q (w 0x282200cc15d0679 0x10c4bf81d50382 0x10b420583f507ee 0x58c0d283cb07be) (w 0x22e2012c0d9141e 0x1a8c2b78533006e 0x25fc1d7827704f2 0x63c027810f0006)) (q (w 0x125401281ab035a 0x145c1cf8019023e 0x13c42be850708e2 0x2ac05280730ad6) (w 0x1ccc08d84f706a6 0xe19e80af0a8a 0x962f481390b89 0xcc01283cd0005))) (q (q (w 0xe7c19e809f015e 0x190431580010016 0x25f404340038002 0x2e1a7828b014e) (w 0x25c00581391481 0x1c9a005c5b5067a 0x16d400586610272 0x40ac833d0a5e)) (q (w 0x2e001866d0c2e 0x4005810d0cf5 0x2e4a680038006 0x2c00c80258c56) (w 0xde0f680328033 0x2e005849f0031 0x37c2e380090035 0x74c0c1803700b2)))) (q (q (q (w 0x2c01280010006 0xe60e980008033 0x6400581810049 0x6628380228017) (w 0x2a011c7cb0a8a 0x19ba005c003129a 0xe0058003129a 0x2674005c02f0575)) (q (w 0x2b429a82cf0242 0x27c01085eb0e6e 0x2482012c33d012e 0x33c2ab814d0736) (w 0x1c0c36e86cd005f 0x15f4055864f0236 0x1514278833d0e66 0xee40f68033004a))) (q (q (w 0x18ac001800107e2 0xfe02081aa804b 0xc140d581f70885 0x29b440783970312) (w 0x15f42a284f71176 0x10604b80ad09e2 0x40408e81b108b9 0x1b4c38484e7019e)) (q (w 0xbc36840438dd2 0x73407f402f8dca 0xbc023c21b08b2 0x10c358402f8b12) (w 0xd4c06c8041005e 0x147427b857d0236 0x11c427880ab0992 0xee419e81590a8a)))))))) (q (q (q (q (q (q (q (w 0x4410803707e2 0x2017c0250006 0x3fa012c0251042 0x18bc23886230c26) (w 0xbc31880250083 0x9600180010772 0x94001853d093d 0x9400f802f8002)) (q (w 0x18c40178040804b 0xc00083b9004a 0x12ec10b881c804b 0xb0c08780f5005f) (w 0xd3c1458087058e 0x25c1a986dd0dee 0x147429780ab014a 0x24ac01987030236))) (q (q (w 0x13dc19e81590992 0x1aac00180250a8a 0x4e42f84043893e 0x15619e85cd013e) (w 0x147440e81330c1d 0x13c0d5405d8a8a 0x172c02e821703ea 0x29437d86e50bde)) (q (w 0x13dc19e80ab013e 0x16241dc80470a8a 0x151427b835308e2 0x7c1cf811f00aa) (w 0xc0008043023e 0x18ac00fc025073e 0x10608f80408087 0xe7c00083b90086)))) (q (q (q (w 0x7c0018631004a 0x110c0fb803e803f 0xf344128397060a 0x2ac08d864f0066) (w 0x15f404b80a5015e 0x13c419e84c909ee 0x961f881590a8a 0x941cf83cd006d)) (q (w 0x43c6801e804b 0x242e3403780b2 0x9402c80070fa6 0xb22004c001003e) (w 0xcfa010c0670042 0x298c36683c9061a 0xcc08b85c70042 0x241cf83cd000e))) (q (q (w 0x1e000801f004a 0xcf405781d30065 0xba004c001003e 0x190c36981230126) (w 0xcc18882ab061a 0x1f4c01b828b0866 0x14742be81171262 0x1514278801b0a7e)) (q (w 0x4001801f02b2 0x2402f805b00b2 0x173409c80228013 0x16f4075802a8037) (w 0xe1400d80230272 0xc003811f067a 0xe7c1e68033015e 0x1e000801f0012))))) (q (q (q (q (w 0x83c00f40098c56 0xe400f401b8002 0x102c12a81288043 0x4d42f98441085a) (w 0x1f1c317838f0ba2 0x1884010861f095e 0x18c400f80090036 0x6e00380010006)) (q (w 0x6c1cf80410011 0x41dc80070c62 0x2c31a40038006 0x231405683250826) (w 0x84c5204007869a 0x198435f8097000e 0x1ca437c85f8800f 0x1e33780070cca))) (q (q (w 0x153446a85f702e1 0x19ec003866f02b2 0x1e00186170002 0xd42004c0030cdd) (w 0x5642a688d50bee 0x1c0e980330012 0x600080030c2e 0xe110825104d9)) (q (w 0x38c27580bb0355 0x1e27b83530976 0x4ea000c0c90001 0xc0c2e6400985a6) (w 0x344000400b8ca2 0xff419780b48003 0x8bc25380130222 0x11342768185024a)))) (q (q (q (w 0x1ae4034801b84ba 0x31a00fc0010192 0xb41d08175025e 0x8e00080348043) (w 0x96000836d0211 0x1c0433783950325 0xcc4a6862b093e 0x32400f8023004a)) (q (w 0x177410c8660803f 0x1e0c35f86aa8047 0x4c2ba40258002 0x18b414483df0a92) (w 0x9409688bb018a 0xe8401087a50052 0x86430b40138002 0xec2a240218ba2))) (q (q (w 0x1ca440e85f88057 0x4dc2b1402f8cea 0xbc28281670c02 0x44386851704da) (w 0x17e427386648023 0xde3948049006b 0x400880c11482 0x1a9c060802a8023)) (q (w 0x7c00080110cc2 0x59c00740118026 0x185c31386310073 0x400886130c46) (w 0xd2008c013003e 0x1afc06081790e52 0x8400880230002 0x1982008c0c90022)))))) (q (q (q (q (q (w 0x1e9400086bf028a 0x30435f40138066 0x8627385f8803f 0x8e000801f006d) (w 0x1a9a01ac00100f1 0x198406080350056 0x642011c0010046 0x63201bc0490e52)) (q (w 0xdc00f85b9026e 0x4c01180110002 0x52404d81fc8023 0xd4313817f02ce) (w 0x42a287130a0e 0x174410c86230c26 0x15c31740138c2e 0x12c4313401f8dd6))) (q (q (w 0x1bac3178521003e 0x400980330c56 0x4e30b85d10c3a 0x16bc12a81370be5) (w 0x174400986310e26 0x34406480110c2e 0x4e000801a8023 0x42200dc3070225)) (q (w 0x4139401f8002 0xde00080508047 0xa5446080b30791 0x19c42a481270cd2) (w 0xfe00080c90742 0x1342ba82a30499 0xfc08c8925024e 0x6a01fc0010742)))) (q (q (q (w 0xdc01980130e7a 0x2534008803f0192 0x6e0e980108027 0xb8402588970099) (w 0x4bc1a180670646 0x401b801b0746 0x18aa01fc0130022 0xfc019866f028a)) (q (w 0x512020c0010192 0x60c02040438002 0x175c1128672808f 0x1744112862e8097) (w 0x281c145804b0086 0x1e94020804706da 0x324009803f0066 0xe8448f40138022))) (q (q (w 0x18ac021866e807f 0x32400d80418066 0xc8c17d401b9042 0x3ec5068150808f) (w 0x12e033800105a6 0x4c025404f8022 0x4bc4f8404b8022 0x15600080c90646)) (q (w 0x32402583a30082 0x53c16840418036 0x1ff407d8a0d02a6 0x12e000806705a6) (w 0xe8c18e80550115 0x4400080410096 0xac2f340418036 0x19bc11f85ea80ab))))) (q (q (q (q (w 0x406480510f4a 0x16c1b540518036 0xcf40af834500be 0x15400082190e26) (w 0x1e1202ac30b0002 0x407e854b0842 0x13407280f080af 0x15c1d189d50c6a)) (q (w 0x1542da873513f2 0x6c02880010192 0x146008808d0022 0x32402ac1450065) (w 0x86401c40578002 0x188c2e886270c62 0xe600080570c26 0x185c33280e102bd))) (q (q (w 0x10402887a50072 0x6e00980c90036 0x133c399805b0029 0x199c2eb83e30a2e) (w 0x11c42a2833d0c66 0x74c01987a5028a 0x44064801b0e7a 0x5844c840158002)) (q (w 0x2842b5800f092e 0x18c4104847100e6 0x188c30b80450c5e 0x4c1dc80150c26) (w 0x4064801b0e7a 0x13c02386da802b 0x403382d30012 0x6419e40098022)))) (q (q (q (w 0x3ac02940198a8a 0x19943398675067a 0x2400c86330cce 0x32400d873d0026) (w 0x32406080488013 0x46c07780068033 0x1514328873304a6 0x19cc33a809900a6)) (q (w 0x18cc33385d70cd6 0x2400c84250616 0x5439e801307e2 0x1e00080c90036) (w 0x60419e805906b9 0x174c0a440098192 0x27c052817f0bc6 0x145c004802f0002))) (q (q (w 0x4c00384710ca2 0x32400d80150e7a 0x20c02940078022 0x19d419e815f02fa) (w 0x18cc333867307c6 0x1c01987a50086 0x1e064801b0026 0x43118613001d)) (q (w 0x189c31881670c2e 0x1cf400a80070c2e 0x34400980c90036 0x1afc01d86a6800f) (w 0xaa004c0010a8a 0x41c026400f8002 0xe8419182e1005a 0x31414440118002))))))) (q (q (q (q (q (w 0x41d084831176 0x49420c86628027 0x400e81850a06 0x56000825d000e) (w 0xbe200cc27f0315 0x18fc191803d020e 0x2200dc001000e 0x92004c033015e)) (q (w 0x13418a4025815e 0x101c105800505ae 0x1c00b841514d6 0x405140178002) (w 0xb63dc80068057 0x8540c48a6d0171 0x12c4e783610972 0x2bc2508167005a))) (q (q (w 0x1c09c802b0002 0xcc00381390b6a 0x217c038401b8036 0x3a438c82ed0272) (w 0x400c801f000a 0x284a002c0070056 0x7c43b8089002e 0x7400281350336)) (q (w 0x1600380150002 0xcc057800f07cd 0x6c003802b000a 0x19ba002c0070426) (w 0xcc009803f004a 0x461b680010022 0xc8c01e810705dd 0x4e00380010c7e)))) (q (q (q (w 0x170c0b381930695 0x1c0658139139e 0x269200ac0070426 0x3ec50681470296) (w 0xcc00a82d300ce 0x41b680110026 0x7c0044011800a 0x2600080110052)) (q (w 0x199439480210cc1 0x16b2004c0110012 0x16f4300891306c6 0x25c00785c28027) (w 0xdc09c864b0062 0x240008029000e 0x4e400340098022 0x4d409c8012801f))) (q (q (w 0x1c0048033015e 0x40088029000a 0x1a002c0070426 0x16064800501e6) (w 0x3b400680270211 0x26000862502f6 0x16d4000803500a9 0x22006c0070272)) (q (w 0x16d2004c18306da 0x1d32008c0330086 0x16b400180a50256 0x4c30085b10b7e) (w 0x11c428b80010b96 0x16d4001c4f1098a 0x341d1800906da 0xe0c0038139000a))))) (q (q (w 0x2600381390b5e 0x8c006c00f0021 0x340e980010212 0x115c13484668023) (w 0x2c2e68215091e 0x1cc3bc8007026a 0x32005c00f0012 0xe8c004800100fe)) (q (w 0x6008800b000a 0x1c09a81390005 0x84c008800b0002 0x32400380f3000e) (w 0x1a2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h23 h24 h32 h40 h55 h59 h61 h95 h97 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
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
  have u110 := (R (R u112 (R (R (R Z2482 u104 104) u108 108) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2486 u104 104) u108 108) u111 111) 112) u128 128)
  have u16 := (R u80 Z777 80)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u95 Z1368 95),Z2745,Z3951⟩,⟨(R u1 Z423 1),(R u98 Z1737 98),Z3087,Z4058⟩,⟨Z658,(R (R Z2010 u111 111) u119 119),Z3575,(R Z4163 u56 56)⟩,⟨(R u82 Z1000 82),(R u112 (R u110 Z2370 110) 112),Z3841,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1407 32),Z2795,Z3971⟩,⟨Z519,Z1790,(R Z3203 u46 46),Z4104⟩,⟨(R u80 Z755 80),Z2100,Z3632,(R u80 Z755 80)⟩,⟨(R u82 Z1120 82),Z2525,Z3882,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u95 Z1487 95),(R (R Z2935 u59 59) u61 61),Z3996⟩,⟨Z556,Z1855,Z3327,Z4122⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2193 u59 59),Z3724,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1259,(R (R Z2616 u55 55) u59 59),(R Z3911 u8 8),Z1259⟩⟩,⟨⟨Z318,(R u127 (R u95 Z1592 95) 127),Z2972,Z4038⟩,⟨Z622,(R u40 (R u34 Z1906 34) 40),Z3467,Z4147⟩,⟨(R u82 (R Z916 u66 66) 82),(R u110 Z2307 110),Z3791,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1305 18),Z2681,Z3930,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u95 Z1373 95),(R (R Z2752 u119 119) u125 125),Z3956⟩,⟨(R u65 Z443 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3112,Z4062⟩,⟨Z666,Z2070,Z3589,Z4167⟩,⟨Z1023,(R u110 Z2380 110),Z3858,Z1023⟩⟩,⟨⟨(R u65 Z126 65),Z1430,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3976⟩,⟨Z528,(R Z1794 u97 97),(R u63 Z3235 63),Z4109⟩,⟨(R u80 Z805 80),Z2109,Z3682,(R u80 Z805 80)⟩,⟨(R u24 (R u23 Z1135 23) 24),(R u34 (R u18 Z2551 18) 34),Z3886,(R u24 (R u23 Z1135 23) 24)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1503 32),Z2948,Z4005⟩,⟨Z564,Z1880,Z3337,Z4127⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3737,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1274,(R (R Z2641 u119 119) u123 123),(R Z3915 u8 8),Z1274⟩⟩,⟨⟨Z333,(R u32 (R u24 Z1617 24) 32),Z2994,Z4043⟩,⟨Z630,(R u110 (R u98 Z1936 98) 110),Z3493,Z4151⟩,⟨(R u23 Z936 23),(R u112 (R u110 Z2356 110) 112),Z3800,(R u23 Z936 23)⟩,⟨(R u82 Z1325 82),Z2692,Z3935,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u95 Z1384 95),Z2781,Z3960⟩,⟨(R u65 Z452 65),Z1768,(R (R Z3121 u108 108) u123 123),Z4081⟩,⟨(R u110 (R u80 Z701 80) 110),Z2080,Z3596,(R u110 (R u80 Z701 80) 110)⟩,⟨(R Z1048 u22 22),(R u63 Z2399 63),Z3868,(R Z1048 u22 22)⟩⟩,⟨⟨(R u65 Z130 65),Z1447,(R (R (R Z2911 u88 88) u104 104) u128 128),Z3980⟩,⟨Z532,(R u34 Z1802 34),(R u63 (R u32 Z3271 32) 63),Z4113⟩,⟨(R u112 (R u80 Z812 80) 112),(R u34 Z2119 34),Z3691,(R u112 (R u80 Z812 80) 112)⟩,⟨Z1239,(R u98 (R u82 Z2577 82) 98),(R Z3898 u8 8),Z1239⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1512 32),(R (R Z2961 u123 123) u125 125),(R Z4010 u56 56)⟩,⟨(R Z590 u16 16),Z1888,Z3445,Z4131⟩,⟨(R u82 Z902 82),(R (R Z2222 u111 111) u123 123),Z3756,(R u82 Z902 82)⟩,⟨Z1285,(R (R Z2646 u119 119) u123 123),Z3919,Z1285⟩⟩,⟨⟨(R Z347 u87 87),(R u34 (R u1 Z1666 1) 34),Z3001,Z4047⟩,⟨Z634,Z1958,Z3517,Z4155⟩,⟨Z952,(R u110 Z2361 110),Z3813,Z952⟩,⟨Z1343,Z2700,Z3939,Z1343⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1400 32),Z2788,Z3965⟩,⟨Z513,Z1780,(R (R Z3198 u46 46) u61 61),(R Z4095 u56 56)⟩,⟨(R (R Z747 u16 16) u31 31),Z2093,Z3615,(R (R Z747 u16 16) u31 31)⟩,⟨(R Z1070 u87 87),Z2499,Z3876,(R Z1070 u87 87)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1470 u31 31) u61 61),Z2922,Z3986⟩,⟨Z547,(R u98 Z1841 98),Z3321,Z4118⟩,⟨(R u112 (R u80 Z821 80) 112),(R u110 (R u98 Z2160 98) 110),Z3716,(R u112 (R u80 Z821 80) 112)⟩,⟨Z1248,Z2594,(R Z3906 u8 8),Z1248⟩⟩,⟨⟨Z300,Z1533,Z2966,Z4015⟩,⟨Z618,Z1898,Z3462,Z4143⟩,⟨(R u82 Z909 82),(R (R Z2297 u46 46) u61 61),Z3774,(R u82 Z909 82)⟩,⟨(R u18 Z1293 18),(R (R Z2673 u20 20) u56 56),Z3924,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z411 1),(R u34 Z1726 34),Z3015,Z4053⟩,⟨Z653,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3553,Z4159⟩,⟨(R Z965 u87 87),(R u110 Z2365 110),Z3833,(R Z965 u87 87)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2726 u55 55) u61 61),Z3944,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1369,(R (R Z2747 u119 119) u125 125),Z3953⟩,⟨(R u1 Z424 1),(R u98 Z1739 98),(R Z3093 u59 59),Z4059⟩,⟨Z659,(R (R (R u40 (R Z2037 u8 8) 40) u48 48) u56 56),Z3577,(R Z4164 u56 56)⟩,⟨(R u82 Z1010 82),(R u112 (R u110 Z2371 110) 112),Z3847,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1413 32),Z2802,Z3973⟩,⟨Z522,Z1791,(R u110 Z3220 110),Z4106⟩,⟨(R u95 (R u80 Z756 80) 95),Z2102,Z3635,(R u95 (R u80 Z756 80) 95)⟩,⟨(R u82 Z1121 82),(R Z2537 u97 97),Z3883,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1498 u125 125),(R (R Z2938 u59 59) u61 61),Z3997⟩,⟨Z557,Z1866,Z3328,Z4123⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2195 u59 59),Z3725,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1260,(R (R Z2619 u55 55) u59 59),(R Z3912 u8 8),Z1260⟩⟩,⟨⟨(R u23 Z319 23),(R u127 (R u95 Z1595 95) 127),Z2978,Z4039⟩,⟨Z624,(R u34 Z1911 34),Z3488,Z4148⟩,⟨Z917,(R u110 Z2309 110),Z3792,Z917⟩,⟨(R u18 Z1306 18),Z2682,Z3932,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u95 Z1378 95),Z2753,(R Z3957 u56 56)⟩,⟨(R u65 Z446 65),Z1746,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4063⟩,⟨Z671,Z2074,Z3591,Z671⟩,⟨(R u23 Z1037 23),(R u63 Z2394 63),Z3860,(R u23 Z1037 23)⟩⟩,⟨⟨(R u65 Z127 65),Z1436,(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z3977 u56 56)⟩,⟨Z529,(R Z1795 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4110 u56 56)⟩,⟨(R u112 (R u80 Z807 80) 112),(R Z2112 u97 97),Z3683,(R u112 (R u80 Z807 80) 112)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u34 (R u18 Z2557 18) 34),(R Z3895 u8 8),(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1504 32),Z2958,Z4006⟩,⟨Z565,Z1881,Z3339,Z4128⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2218 u108 108) u111 111),Z3738,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1277,(R (R Z2642 u119 119) u123 123),(R Z3916 u8 8),Z1277⟩⟩,⟨⟨Z335,(R u32 (R u24 Z1621 24) 32),Z2995,Z4044⟩,⟨Z631,(R u98 Z1937 98),Z3495,Z4152⟩,⟨Z937,(R u112 (R u110 Z2357 110) 112),Z3803,Z937⟩,⟨(R u82 Z1329 82),Z2696,(R Z3936 u56 56),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1391 u123 123),Z2782,Z3961⟩,⟨Z455,Z1777,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4083⟩,⟨(R u110 (R u80 Z713 80) 110),Z2086,Z3602,(R u110 (R u80 Z713 80) 110)⟩,⟨Z1058,(R u63 Z2401 63),Z3873,Z1058⟩⟩,⟨⟨Z139,Z1452,Z2912,Z3983⟩,⟨Z542,(R u34 Z1813 34),Z3317,Z4114⟩,⟨(R u80 Z814 80),(R u34 Z2125 34),Z3703,(R u80 Z814 80)⟩,⟨Z1242,(R u98 (R u82 Z2583 82) 98),(R Z3899 u8 8),Z1242⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1513 32),(R Z2962 u123 123),Z4011⟩,⟨(R u80 Z597 80),Z1892,Z3452,Z4132⟩,⟨(R u82 Z903 82),Z2233,Z3763,(R u82 Z903 82)⟩,⟨Z1286,Z2647,Z3920,Z1286⟩⟩,⟨⟨(R u80 Z384 80),(R u34 (R u1 Z1668 1) 34),Z3003,Z4048⟩,⟨Z638,Z1971,Z3524,Z4156⟩,⟨Z953,(R u110 Z2362 110),Z3817,Z953⟩,⟨Z1344,(R (R Z2721 u55 55) u61 61),Z3940,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1401 32),Z2789,Z3967⟩,⟨Z515,Z1781,(R Z3199 u61 61),Z4097⟩,⟨(R (R Z748 u16 16) u31 31),Z2094,Z3616,(R (R Z748 u16 16) u31 31)⟩,⟨(R Z1072 u87 87),Z2511,Z3879,(R Z1072 u87 87)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1471 u31 31) u61 61),Z2932,Z3993⟩,⟨Z548,(R (R Z1850 u104 104) u108 108),Z3323,Z4119⟩,⟨(R (R u80 Z824 80) u96 96),(R u110 (R u98 Z2161 98) 110),Z3718,(R (R u80 Z824 80) u96 96)⟩,⟨Z1251,Z2598,(R Z3907 u8 8),Z1251⟩⟩,⟨⟨(R u23 Z314 23),Z1535,Z2968,Z4016⟩,⟨Z619,(R Z1900 u97 97),Z3463,Z4144⟩,⟨(R u82 Z910 82),(R (R Z2299 u46 46) u61 61),Z3784,(R u82 Z910 82)⟩,⟨(R u18 Z1297 18),Z2678,Z3926,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z417 1),(R u34 (R Z1729 u2 2) 34),Z3016,Z4054⟩,⟨Z654,(R (R Z2006 u104 104) u111 111),Z3559,Z4160⟩,⟨(R Z966 u87 87),(R u112 (R u110 Z2367 110) 112),Z3835,(R Z966 u87 87)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2732,Z3945,(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1370,(R (R Z2748 u119 119) u125 125),Z3954⟩,⟨(R u1 Z426 1),(R u98 Z1740 98),(R Z3094 u59 59),Z4060⟩,⟨Z663,Z2064,Z3578,Z4165⟩,⟨(R u82 Z1011 82),(R u110 Z2374 110),Z3849,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1424,Z2804,Z3974⟩,⟨Z524,Z1792,(R u110 Z3222 110),Z4107⟩,⟨(R u95 (R u80 Z758 80) 95),Z2103,Z3639,(R u95 (R u80 Z758 80) 95)⟩,⟨(R u24 (R u23 Z1130 23) 24),(R Z2538 u97 97),Z3884,(R u24 (R u23 Z1130 23) 24)⟩⟩,⟨⟨(R u65 Z226 65),Z1500,Z2946,Z3998⟩,⟨Z558,Z1867,Z3333,Z4125⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2196 u59 59),Z3733,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1265,(R (R Z2620 u55 55) u59 59),(R Z3913 u8 8),Z1265⟩⟩,⟨⟨(R u23 Z320 23),(R u127 (R u95 Z1598 95) 127),Z2991,Z4040⟩,⟨Z626,(R u40 (R u34 Z1917 34) 40),Z3489,Z4149⟩,⟨(R u23 Z934 23),(R u110 Z2311 110),Z3793,(R u23 Z934 23)⟩,⟨(R u82 Z1316 82),Z2690,Z3933,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u95 Z1379 95),(R (R Z2776 u22 22) u56 56),Z3958⟩,⟨(R u65 Z447 65),Z1763,(R (R Z3119 u123 123) u128 128),Z4064⟩,⟨(R (R Z694 u16 16) u46 46),Z2076,Z3594,(R (R Z694 u16 16) u46 46)⟩,⟨(R u23 Z1038 23),(R u63 Z2396 63),Z3861,(R u23 Z1038 23)⟩⟩,⟨⟨(R u65 Z128 65),Z1440,(R (R (R (R Z2909 u88 88) u104 104) u119 119) u128 128),Z3978⟩,⟨Z530,(R Z1796 u97 97),(R u63 Z3265 63),Z4111⟩,⟨(R u80 Z808 80),(R Z2114 u97 97),Z3684,(R u80 Z808 80)⟩,⟨Z1235,(R u34 (R u18 Z2560 18) 34),(R Z3896 u8 8),Z1235⟩⟩,⟨⟨(R u65 Z233 65),Z1506,(R (R Z2959 u123 123) u125 125),Z4007⟩,⟨Z569,Z1882,Z3341,(R Z4129 u56 56)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3739,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩,⟨Z1280,(R Z2643 u119 119),(R Z3917 u8 8),Z1280⟩⟩,⟨⟨Z341,(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2997,Z4045⟩,⟨Z632,(R u110 (R u98 Z1948 98) 110),Z3496,Z4153⟩,⟨(R Z941 u20 20),(R u112 (R u110 Z2358 110) 112),Z3806,(R Z941 u20 20)⟩,⟨(R u82 Z1332 82),Z2697,Z3937,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1394,Z2783,Z3962⟩,⟨Z486,Z1778,Z3177,Z4091⟩,⟨Z724,Z2089,Z3613,Z724⟩,⟨Z1059,(R u63 Z2402 63),Z3874,Z1059⟩⟩,⟨⟨Z172,Z1453,Z2920,Z3984⟩,⟨Z545,(R u98 Z1828 98),Z3318,Z4116⟩,⟨(R u112 (R u80 Z816 80) 112),(R u110 (R u98 Z2148 98) 110),Z3704,(R u112 (R u80 Z816 80) 112)⟩,⟨Z1245,(R u98 (R u82 Z2586 82) 98),(R Z3901 u8 8),Z1245⟩⟩,⟨⟨Z276,(R u32 Z1516 32),(R (R Z2964 u123 123) u125 125),Z4013⟩,⟨(R u80 Z608 80),Z1893,Z3458,Z4141⟩,⟨(R u82 Z906 82),(R Z2249 u48 48),Z3765,(R u82 Z906 82)⟩,⟨Z1288,Z2655,Z3921,Z1288⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R u34 (R u1 Z1669 1) 34),Z3004,Z4049⟩,⟨Z643,(R Z1984 u55 55),Z3540,Z4157⟩,⟨Z963,(R u110 Z2363 110),Z3823,Z963⟩,⟨Z1349,(R (R Z2722 u55 55) u61 61),Z3941,Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1404,Z2793,Z3969⟩,⟨Z517,Z1782,(R (R Z3200 u46 46) u61 61),Z4101⟩,⟨(R (R Z749 u16 16) u31 31),Z2096,Z3619,(R (R Z749 u16 16) u31 31)⟩,⟨(R u82 Z1107 82),Z2512,Z3880,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1473 u31 31) u61 61),(R (R Z2933 u59 59) u61 61),Z3994⟩,⟨Z551,Z1852,Z3324,(R Z4120 u56 56)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2170,Z3719,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1254,Z2610,(R Z3908 u8 8),Z1254⟩⟩,⟨⟨(R u23 Z316 23),Z1545,Z2969,Z4034⟩,⟨Z620,(R Z1901 u97 97),Z3464,(R Z4145 u56 56)⟩,⟨(R u82 Z912 82),(R (R Z2300 u46 46) u61 61),Z3787,(R u82 Z912 82)⟩,⟨(R u18 Z1302 18),Z2679,Z3928,(R u18 Z1302 18)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1735 98),Z3017,Z4055⟩,⟨Z656,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3560,Z4161⟩,⟨(R u82 Z998 82),(R u112 (R u110 Z2368 110) 112),Z3837,(R u82 Z998 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2733,Z3949,(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u95 Z1372 95),(R (R Z2750 u119 119) u125 125),Z3955⟩,⟨(R u65 Z441 65),(R u98 Z1742 98),(R Z3096 u59 59),(R Z4061 u56 56)⟩,⟨Z664,Z2065,Z3579,Z4166⟩,⟨(R u82 Z1012 82),(R u110 Z2375 110),Z3854,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1429,Z2805,Z3975⟩,⟨Z525,(R Z1793 u97 97),(R (R Z3225 u125 125) u128 128),Z4108⟩,⟨(R u95 Z767 95),Z2106,Z3644,(R u95 Z767 95)⟩,⟨(R u24 (R u23 Z1132 23) 24),(R Z2539 u97 97),Z3885,(R u24 (R u23 Z1132 23) 24)⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1501 32),Z2947,Z4004⟩,⟨Z559,Z1868,Z3335,Z4126⟩,⟨(R u82 (R u65 Z862 65) 82),Z2211,Z3735,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1268,Z2623,(R (R Z3914 u8 8) u56 56),Z1268⟩⟩,⟨⟨Z330,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2992,Z4042⟩,⟨Z628,(R u34 Z1924 34),Z3491,Z4150⟩,⟨(R u23 Z935 23),(R (R Z2328 u111 111) u125 125),Z3799,(R u23 Z935 23)⟩,⟨(R u82 Z1323 82),Z2691,Z3934,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1381,(R (R Z2779 u22 22) u56 56),Z3959⟩,⟨(R u65 Z450 65),Z1764,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4079⟩,⟨(R (R Z695 u16 16) u46 46),Z2077,Z3595,(R (R Z695 u16 16) u46 46)⟩,⟨(R u23 Z1039 23),(R u63 Z2398 63),Z3866,(R u23 Z1039 23)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1441 u96 96),(R (R (R (R Z2910 u88 88) u104 104) u119 119) u128 128),Z3979⟩,⟨Z531,Z1799,(R u63 (R u32 Z3268 32) 63),Z4112⟩,⟨(R u112 (R u80 Z810 80) 112),(R Z2115 u97 97),Z3686,(R u112 (R u80 Z810 80) 112)⟩,⟨Z1236,(R u34 (R u18 Z2561 18) 34),(R Z3897 u8 8),Z1236⟩⟩,⟨⟨(R u65 Z237 65),Z1510,(R (R Z2960 u123 123) u125 125),(R Z4009 u56 56)⟩,⟨(R Z588 u16 16),Z1886,Z3432,Z4130⟩,⟨(R u82 Z901 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3741,(R u82 Z901 82)⟩,⟨Z1282,(R (R Z2645 u119 119) u123 123),Z3918,Z1282⟩⟩,⟨⟨Z344,(R u34 (R u1 Z1663 1) 34),Z2998,(R Z4046 u56 56)⟩,⟨Z633,(R u98 Z1950 98),Z3500,(R Z4154 u56 56)⟩,⟨Z951,(R u112 (R u110 Z2359 110) 112),Z3810,Z951⟩,⟨Z1341,Z2699,Z3938,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1395 32),Z2787,Z3964⟩,⟨Z512,Z1779,Z3195,Z4093⟩,⟨Z735,Z2091,Z3614,Z735⟩,⟨Z1069,Z2488,Z3875,Z1069⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1469 u31 31) u61 61),Z2921,Z3985⟩,⟨Z546,(R u98 Z1829 98),Z3319,Z4117⟩,⟨(R u112 (R u80 Z818 80) 112),(R u98 Z2151 98),Z3706,(R u112 (R u80 Z818 80) 112)⟩,⟨Z1247,(R u98 (R u82 Z2587 82) 98),(R Z3902 u8 8),Z1247⟩⟩,⟨⟨(R Z298 u66 66),(R Z1525 u22 22),Z2965,Z4014⟩,⟨(R Z615 u108 108),Z1894,Z3460,Z4142⟩,⟨(R u82 Z907 82),Z2276,Z3773,(R u82 Z907 82)⟩,⟨(R u18 Z1290 18),(R (R Z2670 u20 20) u56 56),Z3923,(R u18 Z1290 18)⟩⟩,⟨⟨Z406,(R u34 Z1724 34),Z3007,Z4051⟩,⟨Z651,Z1997,Z3543,(R Z4158 u56 56)⟩,⟨(R Z964 u87 87),(R u110 Z2364 110),Z3830,(R Z964 u87 87)⟩,⟨Z1355,(R (R Z2724 u55 55) u61 61),Z3942,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1406 32),Z2794,Z3970⟩,⟨Z518,Z1789,(R (R Z3201 u46 46) u61 61),Z4103⟩,⟨(R u80 Z752 80),Z2097,Z3620,(R u80 Z752 80)⟩,⟨(R u82 Z1109 82),Z2513,Z3881,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u95 Z1484 95),(R (R Z2934 u59 59) u61 61),Z3995⟩,⟨Z554,Z1854,Z3325,Z4121⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2191 u59 59),Z3722,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1256,(R (R Z2615 u55 55) u59 59),(R Z3910 u8 8),Z1256⟩⟩,⟨⟨(R u23 Z317 23),(R Z1547 u96 96),Z2971,Z4036⟩,⟨Z621,(R Z1903 u97 97),Z3465,(R Z4146 u56 56)⟩,⟨(R u82 Z914 82),(R Z2302 u61 61),Z3789,(R u82 Z914 82)⟩,⟨(R u18 Z1303 18),Z2680,Z3929,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1736 98),Z3071,Z4057⟩,⟨Z657,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3572,(R Z4162 u56 56)⟩,⟨(R u82 Z999 82),(R u112 (R u110 Z2369 110) 112),Z3840,(R u82 Z999 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2736,Z3950,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
