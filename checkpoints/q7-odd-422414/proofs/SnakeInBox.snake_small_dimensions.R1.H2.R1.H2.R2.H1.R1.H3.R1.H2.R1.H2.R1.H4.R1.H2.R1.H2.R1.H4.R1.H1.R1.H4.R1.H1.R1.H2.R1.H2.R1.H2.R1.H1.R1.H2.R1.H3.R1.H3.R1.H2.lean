import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15704342563) (lf 155655) (lf 155655)) (lf 1417385) (lf 5436448843) (lf 2007157)) (node (node (lf 1140973575) (lf 136354877866086) (lf 1140973575) (lf 1140973575)) (lf 3288686631) (lf 133605361344659) (lf 3227941)) (node (lf 954862087519248530) (lf 3691307031) (lf 778271) (lf 3318163)) (node (lf 8043618172539944263818) (lf 827477) (lf 9150666052579048063144) (lf 119856431841296))) (node (node (node (lf 4764917767) (lf 131953610063926) (lf 4764917767) (lf 4764917767)) (lf 127004935774343) (lf 44535523139599) (lf 8121032793)) (node (lf 113810124972175) (lf 7583703085) (lf 14564352199) (lf 3309875)) (node (lf 12282175639) (lf 33539064487979) (lf 106994141370980030466244642) (lf 3178857)) (node (lf 18144022421519) (lf 13490512007) (lf 129207784521898) (lf 119856968712216))) (node (node (node (lf 110511187435657) (lf 15704342595) (lf 110511187435657) (lf 110511187435657)) (lf 1044931881915957384) (lf 7583965263) (lf 3162371)) (node (lf 7674566190327676371080) (lf 63225610002451) (lf 16711885013) (lf 3522881)) (node (lf 7969714099905612644488) (lf 846779546229620890) (lf 1612345848116297798) (lf 3506545)) (node (lf 2214846489) (lf 15638012103) (lf 1974385) (lf 126454307012636))) (node (node (node (lf 11476885643) (lf 131956025983066) (lf 11476885643) (lf 11476885643)) (lf 1417261) (lf 1080978823360118928) (lf 3375377)) (node (lf 10403111059) (lf 434227) (lf 12765570287405265141786) (lf 3457359)) (node (lf 50031738707987) (lf 851282596235411612) (lf 62129454243881) (lf 3359103)) (node (lf 88521290481808) (lf 99740291233316286277107722) (lf 1990771) (lf 131951999451166)))) (node (node (node (node (lf 1204359) (lf 16241279011) (lf 1204359) (lf 1204359)) (lf 1876141) (lf 7315529805) (lf 13724918087123332661300)) (node (node (lf 2080497675) (lf 133057014022256) (lf 2080497675) (lf 2080497675)) (lf 166029477363750) (lf 6241820755) (lf 3162407)) (node (lf 30238650343447) (lf 100617260679318) (lf 6241853521) (lf 3490145)) (node (lf 85837127663781805736280084) (lf 1876169) (lf 1925227) (lf 128652524994576))) (node (node (node (lf 13355786375) (lf 113262180548666) (lf 13355786375) (lf 13355786375)) (lf 1035927981061849222) (lf 12322848423038629232654) (lf 16712106216)) (node (lf 927820697673220230) (lf 132503030800529) (lf 14497235142) (lf 3359035)) (node (lf 12282224791) (lf 11584825526706189451290) (lf 1089999767986790562) (lf 3391851)) (node (lf 10551960966121102950414) (lf 15503777927) (lf 13429720636300764741676) (lf 128653061865496))) (node (node (node (lf 1138699) (lf 119860592590926) (lf 1138699) (lf 1138699)) (lf 58827831877675) (lf 5436416017) (lf 3293443)) (node (lf 7674638256168252833928) (lf 92487031319405306755432466) (lf 16711884953) (lf 3227973)) (node (lf 972865490711117960) (lf 4094124061) (lf 128108608643271) (lf 3424627)) (node (lf 2214830105) (lf 14027399305) (lf 1657386792527921232) (lf 136349911810076))) (node (node (node (lf 9887797121270329483274) (lf 15436914790) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7315234859) (lf 63228026200147) (lf 3277079)) (node (lf 14161240211) (lf 434197) (lf 14698561690) (lf 3244369)) (node (lf 120407194837147) (lf 12483739806) (lf 108807456308923179341512744) (lf 3473791)) (node (lf 417827) (lf 129207314784459) (lf 1666395641519816786) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 102266795671606) (lf 1335443) (lf 1335443)) (lf 3691323431) (lf 14027432139) (lf 16443662517)) (node (lf 43432789794823) (lf 1450033) (lf 7852499029) (lf 3359023)) (node (lf 87421443301523) (lf 991287) (lf 1585318752055656528) (lf 3309923)) (node (lf 103914386186389) (lf 1630279) (lf 1630362445917274154) (lf 85772107743256))) (node (node (node (lf 11208417415) (lf 126456320278586) (lf 11208417415) (lf 11208417415)) (lf 401449) (lf 114363102478534) (lf 136905574121688)) (node (lf 82209907429036952849072136) (lf 131953274978448) (lf 14094483606) (lf 3522875)) (node (lf 5972893719) (lf 1414162721943142426) (lf 958565) (lf 3244397)) (node (lf 10805829775) (lf 5973286983) (lf 132507057873069) (lf 86871887822876))) (node (node (node (lf 2885902347) (lf 128656685744206) (lf 2885902347) (lf 2885902347)) (lf 58827831861259) (lf 114912858316945) (lf 3482023)) (node (lf 3422740499) (lf 133602945163411) (lf 1794139) (lf 3211591)) (node (lf 32437673631771) (lf 11658617006051033448476) (lf 127558852821190) (lf 3342709)) (node (lf 270361) (lf 1663051) (lf 132507057856721) (lf 102265185058846))) (node (node (node (lf 95118293082253) (lf 16108003440) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 12470512450370236071954) (lf 3522845)) (node (lf 10182981059645284720658) (lf 12148170901) (lf 6241869909) (lf 3359067)) (node (lf 120407060603019) (lf 401441) (lf 132506789404873) (lf 85771570872336)) (node (lf 1466531) (lf 120410416439435) (lf 134706483716307) (lf 13825064995)))) (node (node (node (node (lf 1543626759) (lf 12214640694) (lf 1543626759) (lf 1543626759)) (lf 6912532487) (lf 14027432077) (lf 9150688575524852891828)) (node (lf 87420906365067) (lf 7583703081) (lf 16443449557) (lf 3506479)) (node (lf 100615985504407) (lf 335897) (lf 1859683) (lf 3424615)) (node (lf 846764701413228684) (lf 13893181639) (lf 129758144512202) (lf 100065759117336))) (node (node (node (lf 9740205152083657170950) (lf 136351925076026) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637749927) (lf 113813011087502) (lf 1999036)) (node (lf 114908697059469) (lf 63225878454323) (lf 8120901705) (lf 3375425)) (node (lf 84122774184073) (lf 103916399648923) (lf 2007269) (lf 3375473)) (node (lf 1318945) (lf 7047159881) (lf 16175177901) (lf 102265050841116))) (node (node (node (lf 13624254603) (lf 14630559834) (lf 13624254603) (lf 13624254603)) (lf 129204227498123) (lf 132505178579089) (lf 3293449)) (node (lf 5570453523) (lf 8929043885775664726162) (lf 50033349713947) (lf 3293515)) (node (lf 50029859659795) (lf 12685107373) (lf 127008761233574) (lf 3449251)) (node (lf 88521357598865) (lf 50033081278475) (lf 132506990739632) (lf 10604027934))) (node (node (node (lf 918828892453707914) (lf 16644874360) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685025453) (lf 133605361361107) (lf 3490079)) (node (lf 117108525670547) (lf 16443154581) (lf 6241755165) (lf 3539291)) (node (lf 120409073868947) (lf 680003) (lf 136905372803273) (lf 100065222246416)) (node (lf 10773348927599370633250) (lf 1053955576194228362) (lf 134156727894226) (lf 1335397))))) (node (node (node (node (node (lf 286727) (lf 15704809578) (lf 286727) (lf 286727)) (lf 1482921) (lf 6241755211) (lf 66528306159701)) (node (node (lf 2080514063) (lf 131957099724906) (lf 2080514063) (lf 2080514063)) (lf 3288686607) (lf 1089990970819895442) (lf 3260709)) (node (lf 1237015) (lf 1396146124410372118) (lf 6376087631) (lf 3375457)) (node (lf 8043618171440365453450) (lf 11953940565911115726914) (lf 8855486620552901755048) (lf 9664503824))) (node (node (node (lf 9597689991) (lf 133053121708086) (lf 9597689991) (lf 9597689991)) (lf 127005875298439) (lf 12322848423588720623686) (lf 1693419988130267224)) (node (lf 113810124955787) (lf 7583703081) (lf 14564352151) (lf 3424567)) (node (lf 10671546515) (lf 33539064487963) (lf 133606435250403) (lf 3211625)) (node (lf 17044242358287) (lf 15503843527) (lf 1941613) (lf 10201374744))) (node (node (node (lf 110512261177481) (lf 16107044931) (lf 110512261177481) (lf 110512261177481)) (lf 1400875) (lf 5436465169) (lf 3187075)) (node (lf 7674638247921714299016) (lf 63225878437907) (lf 14564368537) (lf 3547567)) (node (lf 972865490711134356) (lf 1548349) (lf 1612345848116297766) (lf 3539313)) (node (lf 2214846481) (lf 13490512009) (lf 62129722695761) (lf 128653330300956))) (node (node (node (lf 13624369291) (lf 133055537627226) (lf 13624369291) (lf 13624369291)) (lf 3288703019) (lf 1080978823360086160) (lf 3490065)) (node (lf 12013723795) (lf 4094074931) (lf 120410684874907) (lf 3490127)) (node (lf 50031738707979) (lf 1532087) (lf 66527500755017) (lf 3383707)) (node (lf 1335331) (lf 120410416455883) (lf 64329148555347) (lf 133051511095326)))) (node (node (node (node (lf 1335431) (lf 16241680498) (lf 1335431) (lf 1335431)) (lf 1876149) (lf 5436448781) (lf 16712114419)) (node (node (lf 43432789794827) (lf 136355548954736) (lf 43432789794827) (lf 43432789794827)) (lf 166029477363726) (lf 7852433491) (lf 3211559)) (node (lf 30238650327059) (lf 450613) (lf 6241853473) (lf 3514795)) (node (lf 85837127663781805736280076) (lf 1745101) (lf 59930564976683) (lf 131951059927056))) (node (node (node (lf 10134610055) (lf 119859250413626) (lf 10134610055) (lf 10134610055)) (lf 1384489) (lf 114912858300615) (lf 16712106200)) (node (lf 927828394254614662) (lf 97318323159184) (lf 118761350283414) (lf 3391803)) (node (lf 12282159239) (lf 1414163272303001642) (lf 827491) (lf 3441003)) (node (lf 10551960965571011592206) (lf 1035941177416278150) (lf 13429734148748914294828) (lf 131951596797976))) (node (node (node (lf 1812062219) (lf 13825253454) (lf 1812062219) (lf 1812062219)) (lf 3959775243) (lf 7583965201) (lf 3326211)) (node (lf 1204243) (lf 133602945179827) (lf 136903762026649) (lf 3293509)) (node (lf 1269787) (lf 33539064504349) (lf 128108608643239) (lf 3539315)) (node (lf 2214830097) (lf 15638143177) (lf 1657386792527921200) (lf 10603487262))) (node (node (node (lf 86321394720907) (lf 15704342629) (lf 86321394720907) (lf 86321394720907)) (lf 4094042157) (lf 63227623530515) (lf 3375389)) (node (lf 14161436819) (lf 958517) (lf 14698496154) (lf 3277139)) (node (lf 102814874558611) (lf 499761) (lf 108807751456828358694338600) (lf 3506559)) (node (lf 811043) (lf 120410282221707) (lf 1666395641519816754) (lf 12482723875)))) (node (node (node (node (lf 89070240874630) (lf 12214362166) (lf 89070240874630) (lf 89070240874630)) (lf 6912548903) (lf 15906480331) (lf 16712114389)) (node (lf 5301723143) (lf 401453) (lf 14564368595) (lf 3408175)) (node (lf 100615582834835) (lf 8120623129) (lf 1585318752055656480) (lf 3342691)) (node (lf 6936696433977169445004) (lf 56630151012359) (lf 1630361895557480490) (lf 86871619387416))) (node (node (node (lf 13355901063) (lf 128655343566906) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 936862535504150670) (lf 16443613373)) (node (lf 82209907429036952849055752) (lf 1466419) (lf 1777753) (lf 3277117)) (node (lf 5972893717) (lf 12685107379) (lf 1876195) (lf 3309933)) (node (lf 10671579279) (lf 7047028807) (lf 15906726093) (lf 10469269532))) (node (node (node (lf 5033385995) (lf 131955220676686) (lf 5033385995) (lf 5033385995)) (lf 90068884532266470469812234) (lf 132505178595529) (lf 3514795)) (node (lf 5570224147) (lf 133603213598867) (lf 51133398278219) (lf 3342663)) (node (lf 50029859676187) (lf 103916399665309) (lf 127558852821158) (lf 3252619)) (node (lf 270353) (lf 50033081294923) (lf 132507057660081) (lf 10603749406))) (node (node (node (lf 112710479126669) (lf 16241279077) (lf 112710479126669) (lf 112710479126669)) (lf 11879686315) (lf 14698586323) (lf 3359007)) (node (lf 86321931657363) (lf 16443154611) (lf 6241869901) (lf 3391835)) (node (lf 120409073885339) (lf 175925887369248) (lf 132506789404841) (lf 86871082516496)) (node (lf 1859747) (lf 129206509461643) (lf 134706483716275) (lf 13825761358)))) (node (node (node (node (lf 2617368583) (lf 15369420854) (lf 2617368583) (lf 2617368583)) (lf 88859811120682653817520134) (lf 15906480269) (lf 2039929)) (node (lf 113809185431691) (lf 401425) (lf 14564368533) (lf 3522863)) (node (lf 10671562903) (lf 991273) (lf 63229100089443) (lf 3457383)) (node (lf 846763051944411276) (lf 127007486189767) (lf 129758144512170) (lf 102264782405656))) (node (node (node (lf 84122371432583) (lf 13825065027) (lf 84122371432583) (lf 84122371432583)) (lf 11879653513) (lf 1712209) (lf 1933500)) (node (lf 88520417992841) (lf 63225475784723) (lf 5973286937) (lf 3408193)) (node (lf 119307280507029) (lf 12550824107) (lf 1892455) (lf 3408241)) (node (lf 2214846493) (lf 5973286921) (lf 132507057627309) (lf 113260167282716))) (node (node (node (lf 10403045515) (lf 15369715802) (lf 10403045515) (lf 10403045515)) (lf 129205167022219) (lf 132505178546321) (lf 3178765)) (node (lf 10403094675) (lf 8929061900174174208146) (lf 12765570287955625001034) (lf 3342667)) (node (lf 32437673615371) (lf 12685107357) (lf 1908841) (lf 3187075)) (node (lf 88521223381137) (lf 58829979607051) (lf 132506990543024) (lf 15369224222))) (node (node (node (lf 1171471) (lf 128658296356966) (lf 1171471) (lf 1171471)) (lf 15906250925) (lf 16309248211) (lf 3522847)) (node (lf 99516339658901) (lf 1499191) (lf 12839352759550854397980) (lf 3244381)) (node (lf 120409073868939) (lf 811075) (lf 136905372803241) (lf 102264245534736)) (node (lf 1384611) (lf 1053962173263995018) (lf 134156727894194) (lf 1876131))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044899) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876137) (lf 7315497035) (lf 66528306159669)) (node (node (lf 43432789811215) (lf 133056611369066) (lf 43432789811215) (lf 43432789811215)) (lf 3288653839) (lf 1744981) (lf 3309861)) (node (lf 17044108140563) (lf 12282388631) (lf 6376087583) (lf 3440993)) (node (lf 8043618172539877081226) (lf 1679561) (lf 9150634525732254580904) (lf 15369109520))) (node (node (node (lf 10134560903) (lf 136351656640566) (lf 10134560903) (lf 10134560903)) (lf 819747502366670982) (lf 12322848423588720623630) (lf 136905641238745)) (node (lf 113810124955783) (lf 7583703057) (lf 14564253847) (lf 3506487)) (node (lf 12282159251) (lf 33539064422427) (lf 1053968771944571042) (lf 3309929)) (node (lf 10551960966121102983190) (lf 13893165191) (lf 62129722712141) (lf 15369175064))) (node (node (node (lf 900812294115631238) (lf 16241279043) (lf 900812294115631238) (lf 900812294115631238)) (lf 3959791659) (lf 7583965261) (lf 3195139)) (node (lf 7674638256168252850316) (lf 92484965266054652776169490) (lf 16711885001) (lf 3178821)) (node (lf 972861642219094152) (lf 4094124085) (lf 1612345848116068390) (lf 3359091)) (node (lf 2214846481) (lf 14564335817) (lf 62129722695729) (lf 131951865233436))) (node (node (node (lf 13624500363) (lf 136354072559706) (lf 13624500363) (lf 13624500363)) (lf 4094009387) (lf 1080978823225868432) (lf 3277077)) (node (lf 14161207443) (lf 7852171315) (lf 14698561738) (lf 3539279)) (node (lf 87421711769747) (lf 1532063) (lf 66527500754985) (lf 3408255)) (node (lf 319523) (lf 129206509478091) (lf 64329148555315) (lf 136350046027806)))) (node (node (node (node (lf 1204363) (lf 16643981347) (lf 1204363) (lf 1204363)) (lf 1026919682631073954) (lf 7315628109) (lf 136905641320629)) (node (node (lf 5301723147) (lf 136355683172466) (lf 5301723147) (lf 5301723147)) (lf 166029477330958) (lf 6241853525) (lf 3162411)) (node (lf 30238650327047) (lf 450601) (lf 6241787937) (lf 3539297)) (node (lf 85837127663781805736230924) (lf 1876173) (lf 1630362445917470794) (lf 133050571571216))) (node (node (node (lf 11208351879) (lf 12483076154) (lf 11208351879) (lf 11208351879)) (lf 3288670247) (lf 114912858300559) (lf 136905574121688)) (node (lf 1187857) (lf 131953275011240) (lf 14497235094) (lf 3473723)) (node (lf 6715326495144419672198) (lf 1414163272303001626) (lf 860261) (lf 3457387)) (node (lf 10805829787) (lf 1646665) (lf 16175177963) (lf 133051108442136))) (node (node (node (lf 2885804043) (lf 15369617486) (lf 2885804043) (lf 2885804043)) (lf 7181131819) (lf 101553901283135817486237712) (lf 3350935)) (node (lf 5570207763) (lf 102816485367955) (lf 136903761928345) (lf 3342661)) (node (lf 17044376608787) (lf 4094074909) (lf 128108608413863) (lf 3277173)) (node (lf 270365) (lf 15638012041) (lf 1657386792527724592) (lf 10940039198))) (node (node (node (lf 112709673787531) (lf 15705350250) (lf 112709673787531) (lf 112709673787531)) (lf 3288702989) (lf 63228026183699) (lf 3391773)) (node (lf 7748434236364146507923) (lf 7852236853) (lf 120410617757850) (lf 3178841)) (node (lf 120407060603027) (lf 499745) (lf 108807751488355205353373736) (lf 3539327)) (node (lf 1368227) (lf 129206375243915) (lf 1666395641519685682) (lf 12483584058)))) (node (node (node (node (lf 1105927) (lf 113261912113206) (lf 1105927) (lf 1105927)) (lf 3691307015) (lf 13758980237) (lf 16712114357)) (node (lf 5301854223) (lf 7583703085) (lf 16443416787) (lf 3440943)) (node (lf 10268893331) (lf 434201) (lf 1585318752055590944) (lf 3359079)) (node (lf 720662262378037388) (lf 12027628456416746422278) (lf 130307900334283) (lf 10200834072))) (node (node (node (lf 13356032135) (lf 131953878499386) (lf 13356032135) (lf 13356032135)) (lf 860201) (lf 114363102478478) (lf 1999084)) (node (lf 79724190736521) (lf 32439284441139) (lf 8120901717) (lf 3309885)) (node (lf 5972893705) (lf 12685107371) (lf 1908965) (lf 3342701)) (node (lf 10671546511) (lf 5973352521) (lf 15906726061) (lf 10940022812))) (node (node (node (lf 9597722763) (lf 133054732320846) (lf 9597722763) (lf 9597722763)) (lf 102815948431499) (lf 114912858284177) (lf 3547567)) (node (lf 3422773267) (lf 6863008549520194945170) (lf 51133398278171) (lf 3162443)) (node (lf 50031738724379) (lf 12685107381) (lf 1044962122311188646) (lf 3375481)) (node (lf 88521357631641) (lf 58829174317131) (lf 132506789224625) (lf 113260301500446))) (node (node (node (lf 112711552868493) (lf 16242221170) (lf 112711552868493) (lf 112711552868493)) (lf 12684992683) (lf 16309199059) (lf 3408159)) (node (lf 117108257235091) (lf 12685058197) (lf 6241869853) (lf 3473755)) (node (lf 120407194820755) (lf 581699) (lf 136904835915977) (lf 9663963152)) (node (lf 368681) (lf 129207314768011) (lf 134706483585203) (lf 14630469667)))) (node (node (node (node (lf 4764852231) (lf 126456051843126) (lf 4764852231) (lf 4764852231)) (lf 100616656707719) (lf 1062963875027697804) (lf 66528306077785)) (node (lf 87420906365063) (lf 925745) (lf 16443416725) (lf 3162419)) (node (lf 100615582834823) (lf 991257) (lf 106993846205060452603936802) (lf 3506535)) (node (lf 846764701413179532) (lf 113812943986823) (lf 1062978719843958954) (lf 10201096216))) (node (node (node (lf 110511187370119) (lf 14630469699) (lf 110511187370119) (lf 110511187370119)) (lf 15637815465) (lf 5436465229) (lf 16376496316)) (node (lf 97317584773263) (lf 32439284424723) (lf 8120901657) (lf 3473729)) (node (lf 119307280490633) (lf 12550824091) (lf 57731273482311) (lf 3457393)) (node (lf 2214846493) (lf 14027399367) (lf 15906480301) (lf 119857237147676))) (node (node (node (lf 11476787339) (lf 126458467762266) (lf 11476787339) (lf 11476787339)) (lf 837764100167843978) (lf 1080978823360118984) (lf 3162383)) (node (lf 12013707411) (lf 8929061901273685835922) (lf 12765570287955625000986) (lf 3359055)) (node (lf 50029859659787) (lf 12685058205) (lf 66528037642343) (lf 3219847)) (node (lf 88521290514584) (lf 99739700883462732043010058) (lf 132506722107568) (lf 126454441230366))) (node (node (node (lf 17043571204107) (lf 131956831289446) (lf 17043571204107) (lf 17043571204107)) (lf 15906349229) (lf 14698569875) (lf 3178789)) (node (lf 117108525703317) (lf 3691405351) (lf 778331) (lf 3277149)) (node (lf 6862900449933387776138) (lf 696397) (lf 132506789159081) (lf 9664225296)) (node (lf 1417379) (lf 1053962173398212746) (lf 134156727763122) (lf 15435874339))))) (node (node (node (node (node (lf 1138823) (lf 16107462768) (lf 1138823) (lf 1138823)) (lf 1482925) (lf 6241787981) (lf 13724904574675183108148)) (node (node (lf 5301739535) (lf 136355146301546) (lf 5301739535) (lf 5301739535)) (lf 2886000655) (lf 5973385299) (lf 3326245)) (node (lf 17044108140551) (lf 12282290327) (lf 6375989279) (lf 3473761)) (node (lf 1286173) (lf 1745097) (lf 9150666052578913616040) (lf 126453501706256))) (node (node (node (lf 11208302727) (lf 12482797626) (lf 11208302727) (lf 11208302727)) (lf 1035920284480454790) (lf 12322848423588720590862) (lf 136905574121688)) (node (lf 711647915559436422) (lf 132503030833297) (lf 14161600663) (lf 3522871)) (node (lf 10671546503) (lf 32439015923739) (lf 1089997568963535010) (lf 3342697)) (node (lf 10551960966121102983182) (lf 127007486173319) (lf 62129722712109) (lf 126454038577176))) (node (node (node (lf 900812294652502150) (lf 16643981379) (lf 900812294652502150) (lf 900812294652502150)) (lf 7181017131) (lf 7583965257) (lf 3260675)) (node (lf 7674638256168252850312) (lf 92487031301390908245950482) (lf 14564270233) (lf 3195205)) (node (lf 972865490711134344) (lf 4094124077) (lf 1612345298024710182) (lf 3391859)) (node (lf 270367) (lf 15638077641) (lf 62129454063665) (lf 133051376877596))) (node (node (node (lf 7453250302387237781643) (lf 15435874405) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3020251149) (lf 1728595) (lf 3211543)) (node (lf 12013756563) (lf 499765) (lf 120410617757850) (lf 3178833)) (node (lf 87421711769739) (lf 1499295) (lf 66528037642281) (lf 3441023)) (node (lf 352291) (lf 113813212455051) (lf 63228563054643) (lf 12214255651)))) (node (node (node (node (lf 1335435) (lf 16644333688) (lf 1335435) (lf 1335435)) (lf 1368103) (lf 6241755149) (lf 16443662549)) (node (lf 2080497671) (lf 166029074677774) (lf 5973385237) (lf 3309867)) (node (lf 10256632912558071889926) (lf 450585) (lf 5973352481) (lf 3162467)) (node (lf 86322065875085) (lf 125358554317000) (lf 1630362445917470762) (lf 136349106503696))) (node (node (node (lf 13355835527) (lf 15369453626) (lf 13355835527) (lf 13355835527)) (lf 335911) (lf 113813078204559) (lf 16712007896)) (node (lf 82209907429036952849072140) (lf 131953275011216) (lf 14497136790) (lf 3506491)) (node (lf 1253401) (lf 1414163272302936090) (lf 893029) (lf 3178861)) (node (lf 10805829783) (lf 5436416071) (lf 132507057873101) (lf 136349643374616))) (node (node (node (lf 5033287691) (lf 126457662455886) (lf 5033287691) (lf 5033287691)) (lf 7181000715) (lf 132505178595533) (lf 3449251)) (node (lf 1812127763) (lf 133603213615283) (lf 1117012018828214424) (lf 3162439)) (node (lf 17044376608779) (lf 4094009373) (lf 127008828350631) (lf 3309941)) (node (lf 2214797329) (lf 8560262142083443769480) (lf 1657386792259289136) (lf 100066161770526))) (node (node (node (lf 95118293049483) (lf 16107044965) (lf 95118293049483) (lf 95118293049483)) (lf 7315267629) (lf 12470404363979179180050) (lf 3490077)) (node (lf 46732801187861) (lf 12685058227) (lf 120410617757850) (lf 3211609)) (node (lf 102814874558603) (lf 4094042145) (lf 136905372803303) (lf 83572547584016)) (node (lf 1400995) (lf 129207314800843) (lf 1666395090623021106) (lf 1335363)))) (node (node (node (node (lf 2617319431) (lf 119858981978166) (lf 2617319431) (lf 2617319431)) (lf 6912663591) (lf 15906513101) (lf 16443416757)) (node (lf 81605370651179753903570950) (lf 401449) (lf 14295916693) (lf 3457327)) (node (lf 87421443301511) (lf 991285) (lf 1585318751787155488) (lf 3408231)) (node (lf 846764701413228692) (lf 12027736542807803314182) (lf 130307900137643) (lf 10939990040))) (node (node (node (lf 7305658333200028598407) (lf 133053390143546) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653543) (lf 114363102445710) (lf 16376496316)) (node (lf 97316511015053) (lf 63225610018867) (lf 5973385241) (lf 3350935)) (node (lf 88520954929301) (lf 12685107355) (lf 1941733) (lf 3285391)) (node (lf 720663361889681550) (lf 7047094345) (lf 16175177933) (lf 100066027552796))) (node (node (node (lf 10403029131) (lf 136353267253326) (lf 10403029131) (lf 10403029131)) (lf 129205167038635) (lf 132505178595473) (lf 3383707)) (node (lf 5570256915) (lf 8929061901273753084066) (lf 51133398212635) (lf 3244363)) (node (lf 32437673615379) (lf 103916399599773) (lf 127558852591782) (lf 3424633)) (node (lf 88521357631633) (lf 58829979639883) (lf 132506990739664) (lf 119857371365406))) (node (node (node (lf 918828891648401546) (lf 16643981413) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218155) (lf 14295916691) (lf 3473695)) (node (lf 99516339626131) (lf 16443220149) (lf 6241820701) (lf 3490139)) (node (lf 120407194820747) (lf 614467) (lf 136904835915945) (lf 10939924496)) (node (lf 434221) (lf 981897982156300426) (lf 133605898215603) (lf 14631067738)))) (node (node (node (node (lf 2617434119) (lf 128655075131446) (lf 2617434119) (lf 2617434119)) (lf 127005875314855) (lf 1695823) (lf 8121131113)) (node (lf 113809185431687) (lf 7583703057) (lf 1098997070630109332) (lf 3277107)) (node (lf 10268893319) (lf 1531963) (lf 106994141352965631956762658) (lf 3539303)) (node (lf 1302559) (lf 15503794375) (lf 129758144315562) (lf 113259898847256))) (node (node (node (lf 92919001391241) (lf 15435874371) (lf 92919001391241) (lf 92919001391241)) (lf 15637749897) (lf 5436465225) (lf 3129438)) (node (lf 6493974569610265067656) (lf 63225878470707) (lf 12691900403601361141784) (lf 3506497)) (node (lf 720660063086346376) (lf 12550758555) (lf 56631493189671) (lf 3482023)) (node (lf 2214846489) (lf 14564270279) (lf 8855504637150434525356) (lf 10469810204))) (node (node (node (lf 13624270987) (lf 128657491050586) (lf 13624270987) (lf 13624270987)) (lf 1053936882281627786) (lf 941365585509941392) (lf 3293455)) (node (lf 14161191059) (lf 1482805) (lf 12765570287955624935450) (lf 3408207)) (node (lf 50031738740763) (lf 12684992669) (lf 62129454243913) (lf 3416479)) (node (lf 88521290514576) (lf 99740291179273090748661770) (lf 1085497268139327664) (lf 128653464518686))) (node (node (node (lf 1140973579) (lf 133056342933606) (lf 1140973579) (lf 1140973579)) (lf 15906218125) (lf 16309182611) (lf 3195173)) (node (lf 954862087250813074) (lf 3691405335) (lf 778319) (lf 3342685)) (node (lf 8043618172539944263826) (lf 827469) (lf 136904835670185) (lf 113259361976336)) (node (lf 1482915) (lf 1679437) (lf 133605831098546) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16a2447c47b0951 0x13fc21148918a5e 0x150244ac4411127 0x150a44bc37506f6) (w 0xe3a44cc1e503d6 0xef421a489b878a 0x1d8c38a489d8872 0x19ce3b18672913f)) (q (w 0x1d6434a48a18d72 0x12f43d348a38e32 0x229e3b186b8914b 0x22a644584bd0f55) (w 0x71c455c15f0349 0x21943f2883909fa 0x22be02e80a6915b 0x1b02458c4510869))) (q (q (w 0x229444046c18caa 0x22ce3ac8756914b 0xe3a45ac5230aa1 0x1d8c34848b7898e) (w 0x1d5c3ac87049173 0x71c28085168e0b 0x22ee2ae86228eaf 0x18fa45ec6730e05)) (q (w 0x1d8232bc6570ec2 0x18fc38188bf8ec6 0x1aa2461c5171183 0x112c3c346a98ec6) (w 0x112c3b948c590fa 0x1c0434248c78fc2 0xe0c464c1f90d96 0x1c6e328871a9197)))) (q (q (q (w 0x22fc3aa48cd8a8e 0x1a4245dc8bb0c7e 0xfbc2724691914e 0x233e11c8586917f) (w 0x226a468c02b086d 0x234e21b889b8822 0x1d8446ac7630e71 0x114422a838e91af)) (q (w 0x236e1f3838e91b3 0x166a46ec6550cf5 0x1d4c39848df8486 0x7e42d4868111c3) (w 0x16a447086c891c7 0x1c2c33145a98706 0x238610b82888cc7 0x1f12472c8b90e71))) (q (q (w 0x18fa473c86109ea 0x19543b6476b8ed6 0x19da33dc67b0c7e 0x1f12474c6970e7e) (w 0x47c25748eb8692 0x23be0af81a691db 0x234c21c48f1838e 0x13f428087d691a7)) (q (w 0x23d6126828a91e7 0x18842e748f78fa2 0x1c0c39c851711f3 0x7c4169801291f7) (w 0x23fe1d1885c91fb 0x19f434ec75b0d39 0x12ba480c1f9058e 0x1c52481c3bd078a))))) (q (q (q (q (w 0x113c1c7471591aa 0x69a46ac3bd0756 0x9dc31b490591d2 0x1aa435c490784ea) (w 0x242e2d685d69213 0x226a486c5ad0b3d 0x1324317490f8926 0x244e30585fc9223)) (q (w 0x1afc48ac70b0e11 0x1b8639f86e0922f 0x1a64371c70b0dc5 0x193e32786a29233) (w 0x1bc2351c8bd0a29 0x246e38186f18ec6 0x19d448ec75f0d55 0x1fde3fb8012923f))) (q (q (w 0x59c3f6c7ed0025 0x1cdc341492182ca 0x3c607881f90cca 0x18fa332c3a30861) (w 0xf8c27547678ece 0x22de26188b69247 0x212248bc91706e5 0x1a5a492c7f70146)) (q (w 0xd8431b49278ca2 0x82410585370a72 0x604006817e9253 0x6063fd801282ff) (w 0x13f442d47fb871e 0x1a9632986a49257 0x24b629b85390c69 0x24be2e786550e85)))) (q (q (q (w 0x1a9633c86a50605 0x1da23f4c7e90025 0x1a5e31f86970e7e 0x195434d4931851a) (w 0x19e632986789267 0x145249ac4c90c55 0xe0a329c6530e12 0x14e431b49378d8a)) (q (w 0x193434349398a6e 0xba4464464d83f2 0x182c31546878706 0x24ee23e84ac9193) (w 0x17ea49ec5b70bad 0x148c2cd493f8c16 0x1c0c3b186dc9283 0x250e3af86f28dbb))) (q (q (w 0x189a4a2c399086d 0x1b8433b49478c16 0x252e2db85da9293 0x10dc218805f014d) (w 0x253e1f884e4929b 0x18fc1b988a70ec1 0x20c41a487c08ec3 0x1f1c1a48836914f)) (q (w 0x1fce3f9801292a3 0x1f7a4a9c5010fb9 0x255e3f189558a36 0x14043ed49598a02) (w 0x257628087cc92b7 0x257e29985390bf1 0x258614688e90351 0x12b24b1c8d50bb9)))))) (q (q (q (q (q (w 0x89a4b2c4c308ee 0x8e42ee422783da 0xf1c2c24967846e 0x6a24b4c5db0bb2) (w 0x14e4314496b8cf6 0xf2c2ee496d8a6a 0x1044232496f878a 0x25c621b8439078a)) (q (w 0x14a24b9c6510e79 0x167a4bac0630b3e 0x11924bbc27504fa 0x10da232c3870716) (w 0x1d643a44979874e 0x1d163b187448e93 0x217201bc3a5006d 0x10da3b1c817042e))) (q (q (w 0x1d6c320497b8876 0x7e4002867d12fb 0x2606123824f12ff 0xa3a3a3c75f0e8d) (w 0xc444434983849a 0xa2c3488372930b 0x190c32080048d23 0x190e01984368c83)) (q (w 0x1a4a4c3c90906e5 0x1eba355c6ab0ebe 0xcba4c4c30f0622 0x93441c49099212) (w 0x263627f88549317 0x215a4c7c4ff1029 0x13fc424499189fe 0x114c1c7499389fa)))) (q (q (q (w 0x195632a86b0932b 0x149a358c2170a8d 0x1682293c1f30a66 0x10e24cbc06100c6) (w 0x17c2d0499987de 0xa7c2e7499b80ba 0x16b42cd499d8896 0x194632886bc933f)) (q (w 0x268627f85010fa9 0x18d24d1c8f307de 0x194439e49a58c02 0x1cf61a186388ca3) (w 0x1e4a4d3c5ad0c69 0x14043e749a98a02 0x26b615f85ee9357 0x4a4d7c61d0bd1))) (q (q (w 0x126430c495d92ba 0x26ce17986389363 0x26d62f485a31349 0x13a24dbc6010c71) (w 0x14043ef49b982f2 0x1cb639f872c9377 0xbdc31a46ad8d5a 0xafc196473f8c76)) (q (w 0x26fe1268590937b 0x163a394c75f0e51 0x10da356c32f0d5a 0x146c2c949c188a6) (w 0x27162d1863a9387 0x195419549c78686 0x272e2b885d69393 0xa7c4ce88e50515))))) (q (q (q (q (w 0x29427e892491cb 0x20aa492c993083e 0xa442ee49cd89fa 0x274627e885c939f) (w 0x26424e9c4fd10bd 0x1d6c36a49d58622 0x275e1f784ee8dab 0x1e2a4ecc6130c71)) (q (w 0x10da4edc29d0536 0xe6425749dd8736 0x1c663ac871893bf 0x1d6614488a30a89) (w 0x10c2451c3a30871 0x243c25749e18732 0x176c11e8584921f 0x12641c745858bae))) (q (q (w 0x27961d284b093c7 0xaba4f3c3bf071d 0x1632157c2b10402 0x156c31742b1936a) (w 0x173c38a854493d3 0x27ae11e862e8e2b 0xa2a4f6c72d0b21 0x24bc34d49ef924e)) (q (w 0x1e5e3cb80128d37 0xe0c002897d0d89 0xad415e897e8d8b 0x7ee0fd8012856b) (w 0x177a15ec55b0c51 0xd0c31d45df8522 0x25f624c8634925f 0xe3a292c5330a49)))) (q (q (q (w 0x2142021c2050086 0x245c28949f189fe 0x27d6225851693e7 0x1d024fbc0630871) (w 0x11ec25647418e16 0x27ee1f484ea93f3 0x13a2476c8b711d9 0xfbc21849fd88f2)) (q (w 0x12c41df84ac93ff 0x280e04187789403 0x28160d288bd0a25 0x19d22a7c54f0a4d) (w 0x23042894a078ebe 0x136c4a187649183 0xf643624a098c7e 0xef42ab43d387a6))) (q (q (w 0x18c1fc43d9878e 0x1862505c4e909ca 0x17ba506c2f30bea 0x188a507c593064e) (w 0x11a508c55b0c02 0x1772509c0290786 0x281c3794a158ade 0xf5c0a984de8de7)) (q (w 0x22f645e8516940f 0x285e0428443034e 0xfda50cc1510349 0x11a50dc38f08e6) (w 0x8e06480c50046 0x10d250ec3a30961 0x144a50fc06300b6 0x1b6a48dc4dd1236))))))) (q (q (q (q (q (q (w 0x141ef864b0d6e 0x28862d985988db7 0x1d043844a2387ca 0x145c36e84228e13) (w 0x22f645e81a48e83 0x154a512c4410b91 0x145a513c21f0ae6 0x8dc1134a29887e)) (q (w 0x19ee33d88aa9457 0xe0a3b2c7650c7d 0xec09f46cd8d9a 0x28be18284ac945b) (w 0x1db2518c5d10c4d 0x18fc1988a338caa 0x1a9e36186a6946b 0xce25480330959))) (q (q (w 0x10c251bc1d11181 0x10e251cc435005e 0x27941d28a3b8056 0x28fe3538302947b) (w 0x290601983ab0951 0xe3a521c4410b99 0x235c31f4a458b66 0x291e2ae854091af)) (q (w 0x154a524c5770c5d 0x17ea525c577043e 0xe0a526c60d0596 0xe9c2ac46c98d92) (w 0x15444678558949f 0x29462b78626919f 0x17e2529c02d086d 0x182c31a4a558c16)))) (q (q (q (w 0x29660af833094af 0x137a52dc2390b05 0x4842674a5d82be 0xe0a52fc4a90962) (w 0x1da431f46cb8d96 0x298613785a88ed3 0x1bda382c7050c45 0x28cc31f46f78e16)) (q (w 0x298e2ad85409467 0xcb224fc0fd093d 0x1941fb4a339466 0x12a2532c59b0b32) (w 0x15bc2eb4a678746 0x14960f9852494d3 0x89216dc1f105b5 0x7b4114422583da))) (q (q (w 0x186629c86188453 0xb62294c1f30a51 0x7bc12e42d983e2 0x97e0f7825e84bb) (w 0xb5a16ec1f105b9 0x7c416a42d783e2 0x16fe29b85be85ab 0x160a2c0c5350b01)) (q (w 0x14d42c345838a6a 0x249649288f28b0f 0x28324d8c5391361 0x14b42b44a0d8a72) (w 0x181e29886068ad3 0xf821cbc375072d 0xddc1ef43e186ee 0xf761bb83dc87bf))))) (q (q (q (q (w 0x15aa129c1e704a5 0x14b42b6456b8a5a 0x182629886088adb 0xb1a164c1e90591) (w 0x7a416242c783d2 0x16ae29785aa858b 0x11c2237c37908dd 0x79410d447186f2)) (q (w 0xe561ba83948437 0x147228fc1eb0a3d 0x7ac290451d83d6 0x259608a89648a43) (w 0x23c2455c5051155 0x7a448048f18a02 0x1b6e1bb86da9203 0x26024bac1f312e9))) (q (q (w 0xddc1e9498183ce 0x1d0627f874087a7 0x22f250bc507142d 0x13f448d48bd8a02) (w 0x192632480049237 0x12325c64b0009 0x191c00246458c8a 0x191e33e81f8800b)) (q (w 0x7e233ec67f03f1 0x1a0c0fc467f8d02 0x7e634281f88d03 0x18fa1c1c6c70705) (w 0x1d7c336463f8eda 0x19be385866e8cdb 0x1c3a338c6c30ce1 0x1d6c36746838eb6)))) (q (q (q (w 0x19763ad865c8d0b 0x1a32344c75b0d11 0x1d74322468d8eb6 0x19f63ae867c8c8b) (w 0x19fa1c1c75d0705 0x1d4c364467f8ea6 0x1639b80048d87 0x1962340c7370d01)) (q (w 0x1c0432f46598e02 0x1b1e38086d88cbf 0x1b2a324c7010c91 0x1adc32546c98e02) (w 0x7b60f680128c97 0x4a0ffc1ff0025 0x78c00941f383e6 0x7be0f7801283c7))) (q (q (w 0x4a0f8c1f10025 0x1fbc00941fd83fa 0x1b2e3fc80128d6f 0x4a367c7cd0025) (w 0x202c00946d98ffe 0x1c2e40380128e03 0x4a387c7b50025 0x200c0094737901e)) (q (w 0x4e3bb80128ea7 0x832005c00b0419 0x44106400f801e 0x8361bd851e8023) (w 0x148228ec37b0a39 0x14ac106451f86f6 0x1476295851c841b 0x14a228fc52b0a3d)))))) (q (q (q (q (q (w 0x125450645218a66 0x1d6e03089748a53 0x10c23aec1c5142d 0x2c0f8475f8722) (w 0x19442e6476d801e 0x1ed632486a08eef 0x17fa3e6c5b70b09 0x69a3f7c5fb092a)) (q (w 0xfea3fcc4291292 0x10dc21887ff80be 0x18e413e85be9007 0x202e4b985cc900f) (w 0xaaa3bbc77706e5 0x176c31d857304f2 0x12c2407c5b70bae 0x19e40d249498752))) (q (q (w 0x11b41e949758ed6 0x285e3708428941b 0x18e2535c4950c71 0x18042f44a6d86b6) (w 0x29c62d68a6494df 0x184c403c8070c69 0x29d60a584ea94e7 0x12b253bc6130c69)) (q (w 0xbdc31d4a7988ce 0x29f617b861894f7 0x6740cc80db01fd 0x2a0601784b094ff) (w 0x29f631a8a7d0c75 0x16aa541c43b0bad 0x27ca542c58d04d2 0xf5c5044a87839a)))) (q (q (q (w 0x2a2611a85689413 0x127a545c11b0959 0x1cd224fc60f08ea 0x25f453e4a8d8c9a) (w 0x12a40728482951f 0x2a4e1cf8a91895e 0x2a561cf85710aa1 0x29f2549c3871525)) (q (w 0xe7c2a84a97870e 0x2a6e09084ae9533 0x175a54ec39f095d 0x176254fc3c1077a) (w 0x12ba550c5db078e 0x88c2ac4aa38236 0x148c2cc4aa58752 0x2aa61488760954f))) (q (q (w 0x17e2175c2eb0c0d 0x87c2ab460788ea 0x181e30786069557 0x17ea175c2eb0c45) (w 0x2abe1658aad8c22 0x2ac62d685b71415 0xfe2559c31b03f1 0x2a243114ab58826)) (q (w 0x2ade17f82c49513 0x1bee36186fb09f5 0x17ac2f480d908dd 0x16bc1f4859888df) (w 0x2aee20a80c09573 0x252255ec1db0181 0x103453049498256 0x29862ae85c90b9e))))) (q (q (q (q (w 0x155a55fc64d0e4d 0xe7c2b88a01060e 0x2b0e13a825c9583 0x902562c3f509d5) (w 0xf042a94ac7807e 0xcdc31d4ac98ab2 0x97e032825e9597 0x12ba543c349150d)) (q (w 0x2a7c2544acd8752 0xf141e5890a959f 0x2b3e2d68acf15a3 0x2b4e30882cf0bf5) (w 0x29e256ac35b0331 0x119c2f64ad78206 0x2b6e1e884ea95b3 0x12ba56ec1271599))) (q (q (w 0xb0c2f64adf824e 0x194e329876a95c3 0x18d2571c0350449 0xf441584ae58b6e) (w 0xac627484eb08ce 0x2b8e2a98ae30aa1 0x2b9e1cf84c5095d 0x2ba62d784590bad)) (q (w 0xe3a575c5af0b31 0x13041c74aed8af2 0x15d42a84aef898a 0x2a662ba8a9895e3) (w 0xe3a579c12b1599 0xcba265c4cd0996 0x25dc31d4af582a2 0x5b427449778b6a)))) (q (q (q (w 0x2be62b7862e95ef 0x288257dc6150c51 0xd6431d4a2187d2 0x18541aa863895fb) (w 0x27ec2d98aca95ff 0x1d9c3a485e89597 0x2c0e2ad85449603 0x16d4582c35f0c75)) (q (w 0x2c262bd862e960f 0x2832585c03f028d 0x18343154a0d88d2 0x2c3624085fe8c1b) (w 0x18da587c27d0c71 0x104c2724b118b46 0x11ec5778a571627 0x1d7e1e8875e962b))) (q (q (w 0x154258bc5af071d 0xf941c74b198746 0x2c7613b825c9637 0x23461d288d1095d) (w 0x10e258fc6130c55 0x1b541ef4b218136 0xb943044b23926e 0x22fa592c5e90bde)) (q (w 0x29cc1c74b27892a 0x29de53b838e9653 0x113c1c78499134d 0x12544d34b2b878a) (w 0xe1c1cc8a90965b 0x2cc602e8434965f 0x269a599c3f30b42 0x113c229838f164e)))))))) (q (q (q (q (q (q (q (w 0x2bae1f28aea964f 0x139207ac0f501d9 0xa8c3264b358856 0x10ec4854b378542) (w 0x2cee17089009673 0x10d259ec02d0449 0x4942564b3f87e6 0xf944584b4188fe)) (q (w 0x199420985d69163 0x10c25a1c44f0ade 0x113c4ca4b4587ca 0x278622989e0932b) (w 0xe3a5a3c47f0959 0x2d262d68ad112fa 0xe8c33287ff086d 0x2d2e1cc88028fff))) (q (q (w 0xb125a6c5ad1541 0x1b243a74b4f8d3e 0x2d4e384851696a3 0x293a5aac56f1631) (w 0x120457b4a4f8446 0x2d66249848296af 0xe8c25780e514cd 0x2d76209863a96b7)) (q (w 0x2d7e24a849914cd 0x2d8607480e11439 0x2d8e2a883cb119d 0x29f2382c7050a2d) (w 0x2bc253ec38b0b6e 0x8dc1124af18736 0x2c965a88b2496cb 0x18a25b3c417071d)))) (q (q (q (w 0x9943264b698aee 0x16fe1c585be96d7 0x10da384c7090b9d 0x22dc5514b6d873a) (w 0x2dbe0b281b69547 0xe141df8ad11005 0x1a7634e82c895a3 0xcba5b8c6150c55)) (q (w 0x18942eb4b738caa 0x161a5bac5b70c6a 0x1da5bbc3cb047a 0x55426e4b79882a) (w 0x2df629188ce96f7 0x2dfe01880e503d9 0x1eda5c0c3a5095d 0x3c25c1c4f506b6))) (q (q (w 0x4cc24782e9019a 0x62426e823104da 0x19c437883730316 0xd2438687030d82) (w 0x102c2478686819b 0x62c0c4823104da 0x4ce0b287e881e3 0x11f4258842f09dd)) (q (w 0x62e18e88248313 0x12f4136c11b0f31 0x148c2d042e9904a 0xe9427184388817) (w 0x124c469448f93ca 0x19c64f283a5095e 0x205a099c1670265 0x56c325468787ae))))) (q (q (q (q (w 0xa5c32346f182ae 0x5743244b858526 0x13d45434b8782b2 0x252e22c894a9713) (w 0x2e2e149829703f1 0x206c008800f0fd1 0x2d960168b64971b 0x17e25c6c00b1719)) (q (w 0x148c5c7c4990926 0x2e4e2a485d69723 0x153a5cacb491041 0x3a4272454f8bc2) (w 0xd7431c4b9789d6 0x2e6e20883fa9733 0x2e762cd841307ed 0xbaa5cfc6dd0849))) (q (q (w 0x206c5c64b5196a2 0x2e860b58196971b 0x304062823b1425 0x2e8607b8ba09427) (w 0x36e0cc80db0339 0x32411f83cd0045 0x9e413d863a9747 0x27c04d87e8974b)) (q (w 0x2ea61e5838e974f 0x69a5d5c2790bb5 0x26a25d6c1530a0a 0x2bbc45b87e50626) (w 0x23cc4d0895b07c6 0x90c4724baf8a02 0x113c20b859f0fc2 0x1dcc1c785210ab6)))) (q (q (q (w 0x11cc48185590aae 0xac016809f08f6 0x1ec02d895d147a 0x2d8433283a30872) (w 0x140447989a112b6 0x16644818b6691cb 0xd8c4d54a3d93fe 0xa7c47b828d042e)) (q (w 0xe3c3b9844f0fc2 0x10e4481807b013e 0x28f44dd89531472 0x11cc472847b0a4e) (w 0x23cc28083a513ca 0x17a25d8c95b1342 0x25643a5c74b134a 0x254c2938933147a))) (q (q (w 0x13ac20b88e51762 0x1f8c51c8903071e 0x2794233847b08e6 0x23cc4d0895b074a) (w 0x19541a1832e92a7 0x12c23a5c74b0c76 0x11cc2724b35966a 0x256c479838f1763)) (q (w 0x257409589aa9767 0x12a427480e1175e 0x2cd45d983f10856 0x256c1c784731342) (w 0x2684228845511e6 0x2ece070895c966b 0x29ba5dac4e511e5 0xd0c39586390e92)))))) (q (q (q (q (q (w 0x168c12686ad0b1e 0x52c0bd841d0fa2 0x26c21a472b88ce 0x10ca5dbcb351342) (w 0x2ed25dcc3a5013e 0x25725dac8f308fa 0x26845dc8bb5176e 0x27c21b4bb5966a)) (q (w 0x7745094bb7874a 0x18e42c2827d00f2 0x5b42568aef0932 0x25941d1847d01c2) (w 0xf8c21b8399071e 0x2cd45db895d12b6 0x26844798bb507e2 0x2edc4ae847d09d2))) (q (q (w 0x26845da83f1166a 0x384274407991e6 0x11f403c842f0962 0xfc459a8bb712ba) (w 0x1e64d088f3176a 0x12a457783130fc9 0x23cc4d08bb507c6 0x4ac4ae442f92b6)) (q (w 0x10bc4d54bbb824a 0x12c426389a91776 0x23cc5da83f10952 0xac2217c9a10732) (w 0x26aa5dec7290e8e 0x2edc4ae4bbf9776 0xfc459a842f08fa 0x10be5da89a111e6)))) (q (q (q (w 0x12a42588baf177d 0x2cd64d088f307e2 0x1c5c394824d0b25 0x181c4ac855d0a82) (w 0x1c5e4dd853b0a4a 0x1f9438b83a30fb9 0x26e425687d10982 0xe441d2895d01c2)) (q (w 0xe3c23984e9166a 0x268c1e8895b085e 0x23cc5da83f107c6 0x1e603c87e11342) (w 0xfc421c805b09cd 0x139e300862c885f 0x2cca4a9c02b12a5 0xe644ae838f082e))) (q (q (w 0x26842cc895b074a 0x1744ae4bb59346 0x2ed451e84390056 0x11ec23985270b42) (w 0x256c4d188bf08fa 0x13aa51ec8f31342 0x10e44a9895d00b6 0x2ed6479847d1342)) (q (w 0x173236bc67f0dad 0x105c3a54bbf8b46 0x15c0a584670e56 0x13ac0bd87d1049a) (w 0x11ec4ac87e31376 0xe944ae853b147a 0x2ed41cc838f08fa 0x256c47984731342))))) (q (q (q (q (w 0x18ec1a183728e57 0xa7c2e685a30e97 0xc743f24bb58896 0x114c46884c51783) (w 0x1aec39d8bb50fc2 0x23b44d481cf177a 0x138c1c7895d0732 0x256439583e307e2)) (q (w 0x11f423d84730fc6 0x1e43b989a112b6 0x14ec51e89bb11e6 0xe945d984ac8d77) (w 0x13942748b35175e 0x1cae47989a1129e 0x280421b802b1299 0x1ab2229c39908a6))) (q (q (w 0x9343d885a30692 0x12b43e8816d12fa 0x2eec1b1895d12b2 0xe3c4d583a50c0e) (w 0xfc4395814b166a 0x114c27284e907c6 0x23cc03c89a112b6 0x14ec51e85251376)) (q (w 0x1c5c3e844538d76 0x2ca41c781790fca 0xe441d2839912ba 0x13a41e883e3166a) (w 0x26844ad894f09ca 0x1aec29d8a3d11e6 0x26aa229c4530fc2 0x28742178bbb0e56)))) (q (q (q (w 0x268422987dd0746 0x2a545b1442f91e6 0xf8c2908aef071e 0x1f741d1895b1346) (w 0x11cc23d89a108a6 0x239427546ad91e6 0x23cc22987dd0d5a 0x1ce45df46ad885e)) (q (w 0xa3429088b90b3e 0x83c3f08b19053e 0x1741ec89e1078e 0x1ec491895d071e) (w 0x10e447289530876 0x1e43b9895b0cca 0x268422987dd0746 0x10bc239847b08fa))) (q (q (w 0x2dfc564407991e6 0xf8c1f88521071e 0x1ab425780791346 0x256c217847b08e6) (w 0x114c3ee83a311e6 0x2dfc25740799342 0x140403c442f8952 0x114e499828a80f3)) (q (w 0x117a34dc69b0519 0x24241b9445f8822 0x1aee5ac84ae8d5b 0xb5238bc0e303e1) (w 0x17fc2fc872b85e6 0x23965cd84368e77 0xeaa479c90f086d 0x242625884ad077e))))))) (q (q (q (q (q (q (w 0x11ec2ff495388fa 0x17e417985fe92b3 0x9944bf495b88f6 0x256c16a85fe92bb) (w 0x48c3fb49a188f6 0x8e411249a3824e 0x1e824d4c5510ab2 0x10dc2088aa3061e)) (q (w 0x13243d049ab8872 0x26ee188830f10ca 0x205c4d581b5095e 0x104c21a49ab86ce) (w 0x219251ec8d50b0a 0x205a59ac4c90622 0x6da4ddc3671376 0x24943fb810102ce))) (q (q (w 0x50c24a80df05f2 0x18ac3d0811b1516 0xe941b38817061e 0x24ac4c989bb1356) (w 0x205c188886500f2 0x1e82492c07906ce 0x1aac19749bb83a2 0x279424984ae8d57)) (q (w 0x13f44924b9b874a 0x2ebe28c8592924b 0x26a25d9c0a512f1 0x2c742cc4bb5873e) (w 0x6cc03c4b1d8b42 0x2a8c57789888367 0x9344f884eb07d2 0x26dc2f649f180f2)))) (q (q (q (w 0x1a4434983430e8e 0x263415f89f10516 0x74c14d846708f6 0xbc3bf84b1095e) (w 0x213403d8925013a 0xd944148367131e 0x1a4e27f80790366 0x11f43f9805f09d5)) (q (w 0x1a4c27f81b3124a 0x6d40d9892509d2 0x48c3cb41b380f2 0x26de1d185588d27) (w 0x1124f8c1b500f1 0x132425781470732 0x7ec05083110e6e 0x1fa403c80a3014a))) (q (q (w 0x1e40d980a50146 0x28c3cb836713e2 0x11603c81b3014a 0x1140c4c1750311) (w 0x27c403c81b3124a 0x6cc0c48924808b 0x1fa20c4c9f100f2 0x28c1b389f1861e)) (q (w 0x1140c48079014a 0x11cc08040458366 0x1cdc2648a8b0286 0x7fc18783110f2e) (w 0xa40a341898fd2 0x1e7c4c884c9095e 0x123c4c7830f0622 0x5a41b384ff0312))))) (q (q (q (q (w 0x11449281b702ee 0x5dc275418980f2 0x1a4c4f881b387e2 0x49c0d981290236) (w 0x123e187879e8367 0x6cc4c7811b09fe 0x62403c8129124a 0x6ce1cf838e8313)) (q (w 0x6240ba8123036d 0x1164928079008a 0x16820c4c3a31351 0x84c4bf492587de) (w 0x6b403c49918432 0xa7c3bd4bbb808a 0x2efe1f884ea977b 0x13a423e86710f2e))) (q (q (w 0x2a8a5e1c7a10f4a 0x13ac1f1838f0732 0x191a5e2c4e908e6 0xfc43f4468d8d1a) (w 0x13a433884eb08fa 0x205c0d783671036 0x2eec1b3804509fa 0x1d1c2f64bc780f2)) (q (w 0x2f2e49982889793 0x1e825e6c4fd0f01 0x6bc0224bcf89fa 0x2f125e9c07917a3) (w 0x24a61b281d51252 0x1344494830f1785 0x21944f487149253 0x112c1888391166a)))) (q (q (q (w 0x7645e684fd1356 0x24a4495830f179e 0x2f1c0228217053a 0x1c5603c8bbb17a6) (w 0xe3c36c81ed1591 0xfbc1f183f10a42 0x13ac23d847308fa 0x21a2494c67109d2)) (q (w 0x26ae29985351632 0x1144d581af1251 0x6be38a80791776 0x2872494c4fd102d) (w 0x228c21b8bd3121e 0x26ac0d789d10746 0x23cc50e41af8e2a 0x234a38ac3a31146))) (q (q (w 0x2182479c4930942 0xc3c5e7490f89fa 0x243c1c78a3d0992 0x24a438a8671035e) (w 0x23cc50084b106ce 0x262251ec0791256 0x24a451e84c30982 0x2f3a51ec07906ce)) (q (w 0xa6c1878bcd03b2 0x1e402281b906e6 0xc4427e8864966b 0x227c2a2855b0c4e) (w 0x125439e8b350d72 0x156c3ac489f842e 0x176c2eb824d0522 0x10d41f2841313a6)))))) (q (q (q (q (q (w 0xe6444f838f11aa 0x28f425684af0722 0x273438a89d1042e 0x24a449583650ce2) (w 0x6bc487807906ce 0xdec295897e8eb3 0x243e1e88592913f 0x1d6603c8bd10eb1)) (q (w 0x11cc47989df0ff5 0x1762494c18109d2 0x14dc43884570556 0x10dc10282090a6a) (w 0x24a2102c3a50ce2 0x13a423e8bbf1246 0x6bc3ac8bd3040a 0xf0425741af9776))) (q (q (w 0x76424742058796 0x1e7a155c29b0efe 0x2754187862b0992 0x1d163a285ed0c02) (w 0xd243cf81d50f75 0x1d1435c8373061e 0x13fc41482bf0556 0xd9c4c783650372)) (q (w 0x13a423d898d08ce 0x264c03c8045035a 0xfac27541ad835e 0xaae17789b2835f) (w 0x6c40d6474585b6 0x1562022c04500f2 0x2d2a03cc02d005e 0x17ba0d6c3851206)))) (q (q (q (w 0x25bc1c741b18e8e 0x24a60b484ea8eb3 0x24ae2d1843b0b99 0x27024c6c9c50b21) (w 0x27f41c7498f873a 0x26ce2b785529327 0x217a4e0ca630c4d 0x1a2c10d49cd8a36)) (q (w 0xccc31c49d18c8a 0x18a24e9c60b0bf6 0x274c16a820b1752 0x17ec2fc80eb0c56) (w 0x16cc31a49d38c16 0x18ac5c789d293ab 0x16824e9c60b13aa 0x1dca4fec59b0826))) (q (q (w 0x1dfa51ec087012a 0x28f651e87d50106 0x145a531c09512d5 0x1eea59ac441173e) (w 0x2d2e41487d502a2 0x20d43f081510f89 0x2ea62208424973f 0x18b25ddc29d0b95)) (q (w 0x18fa5e1c3c5078e 0x2c38049c99392 0x1fb25e2c875001e 0x44417800f0016) (w 0x2c00786ce978f 0x2f363ed80110fb6 0x18d25e7c5230ab1 0x16d42cd4b0f961e))))) (q (q (q (q (w 0x110c225885297a3 0x219425e87a097a7 0x2f5e27a87b897ab 0x108a5ecc5ad0bb1) (w 0xf5c2124bdb87ae 0x2f7e23f890897bb 0x1bd25f0c3910851 0x1bd626d8391142e)) (q (w 0x18da50bc477071d 0x146c40e4be38c16 0x18ac1e58a5a97cb 0x5c42754a5b8c52) (w 0xe25f4c3f517cf 0x7e200bc3bb002e 0x2c413380170cb2 0xd7c31b4017815e))) (q (q (w 0x11841c284628073 0x26c04f86ce815f 0x99e22085148163 0xa741ddc55d0b95) (w 0xa9c1548bcc88c3 0x1966020814088c7 0x2ade17080d1156d 0x17742dc82371799)) (q (w 0x2d7c4ca4beb8bae 0x16b453d89a696bf 0x2fb62b785d894f7 0x18ea5d5c5b91755) (w 0x9e45504bef8b72 0x1f7a5f8c5b917de 0x117c348824d12ee 0x72c1ac87d10686)))) (q (q (q (w 0xa6c51e835f0f62 0x16e45f8863b0ee6 0x18d45af89688397 0x1a463ed844f14ee) (w 0x55428a80cd1181 0x1a440e540cd89ea 0x2fc431d82790402 0x1f2c06641cb8b72)) (q (w 0x5f2066c1cd0fb2 0x5f627284e900c6 0x1c1425e879312ca 0x18043f285d90ab6) (w 0x1f5c53b8635092a 0x1141c781cd019a 0x1f443d881cb08b2 0x18ec1ac835f04f2))) (q (q (w 0x16e43ed843b17e2 0x18541aa8636819b 0x1a463a485ee8397 0x1e4a382c045146d) (w 0x1f6c2db84cb061e 0x2a0c28b4a378f9e 0x2a0e02286bf122a 0x2a0c1b982910bb1)) (q (w 0xd0c1ad87b1039a 0xd8c2598a370c76 0x2f342bd862f0af6 0x16b431b4a3795fe) (w 0x2c245b88bcc9507 0x18d42db8aee96bf 0x2fc65af86250fb6 0x9343b287290b1d))))))))) (q (q (q (q (q (q (q (q (w 0x168c3ee804512ae 0x14842eb8beb0aa6 0x242c3ef86290c16 0x245c28b4beb8fa2) (w 0x18ec1a1804503a6 0x174c3b9843b0966 0x174e5f5829108c6 0x16dc1c786130c51)) (q (w 0xf143ed85d30bb2 0x2fc45af8a3717d6 0x245e30a86348ba7 0x174e5f88afb0ba5) (w 0x13a251bc45b071d 0x241d54b5f82e6 0x163a5f5c4831522 0xefc45a4bf1849a))) (q (q (w 0x1b8444a43cb8796 0x8042c38ae297e7 0x2fde032825c97eb 0x165c5fb82750c75) (w 0x11fc367433b8676 0x19419d85ff0752 0x181c1c7433b8a46 0x1f6c19d89fd073e)) (q (w 0x148c303433b8a46 0xcec55387db148a 0xc4e18987928677 0xe7c19d4bf9828a) (w 0x16d448389408677 0x17ec1658a4b179a 0x241e291860b13a6 0x9644d48aaf1799)))) (q (q (q (w 0x148c2ac8239000e 0x97212cc33b116a 0xb3e30885fb059e 0x156411c8277179a) (w 0x96419d88b50a46 0x148c10382ce9283 0x250431d425984b2 0x8e412c8bcd04ea)) (q (w 0xcec45a85230ab2 0x26a40188bf884b3 0xb2c17887cf0ab2 0x2f341e686110bf6) (w 0x16d43f2858716c6 0x8e43ed89070b5a 0x166c19d88b50ab2 0x61212cc52304b2))) (q (q (w 0xc1c25742cb80c6 0xbc61f78434859f 0xc1e28d88cd0ed1 0xb6a19dc3c70b0d) (w 0xbce17985f501d6 0x290245ac4670bfd 0x1caa466c4a90782 0x12b42fc80e3060a)) (q (w 0xc163f78b8f08ea 0x2272395c2590fc5 0x1f42483c38507f6 0x1dca4a0c36306ce) (w 0x2e625fcc1c703a6 0x16cc31d4bfb8c22 0x2084220881497fb 0x300620b863a97ff))))) (q (q (q (q (w 0x192a601c0951029 0xe3a602c6cd0112 0x105c4f14c078c2e 0x278e1e2863b0c72) (w 0x302608881170fd1 0x106c03983610c75 0x2de602c8b789817 0x3022058c0a10161)) (q (w 0x183c31a41198232 0x29762828a5c9813 0x1db25d0c3531741 0x14cc3ad476d8022) (w 0x281e2818a068eb7 0x23ba24fc4c3093d 0x131454948ef8a0a 0x2b461e28ad0981b))) (q (q (w 0x227a280c5010ed5 0xddc591489f83d6 0x296e4b68a5a9647 0x302a4c8c1e51321) (w 0x1314597407580ea 0x2ea627f8ba89817 0x2e22133c4ff04cd 0x13fc59a4b8989fa)) (q (w 0x28262818a08966b 0x2f1a607c3490ec1 0xac5404bc7905e 0x304613888ca9503) (w 0x13aa609c51b0a85 0x14dc2ec4c1587de 0xeac2574c178a6a 0x306e30586289833)))) (q (q (q (w 0x161a52dc60b14b5 0x15022c3c5531592 0x2fdc2cc45e38bc6 0x2afc2b54bf78b36) (w 0x296052898e983b 0x2c00780110e6d 0xf5c2c94c1f90f2 0x308e24a84ac9843)) (q (w 0x1e4a1e6c3cd008d 0x440f94c258242 0x309e299800b001e 0x1aca614c01103d9) (w 0x11ec2fc46b38d02 0x30b623d80329857 0x30be0a7814d0c95 0x13aa618c1070c95))) (q (q (w 0x1a40c64c3382e6 0x63659b86cc80d3 0x1862294c5290c71 0x16fe31c863b0b7e) (w 0x18ba59bc3a90aad 0x1dca61ac3c7078a 0xf442774c37853e 0x1f8c12c87de89df)) (q (w 0x1dac371842884b3 0x30ee09386929873 0x1e9400780110f2d 0x1d4a61ec7a50016) (w 0x21b4008800f0016 0x4400581ee987f 0x3c00587f29883 0x2052621c84d0022)))))) (q (q (q (q (q (w 0x1ef2622c84f042e 0x69c4778c4782a2 0x2b8e2b78ae29893 0xe3a625c51b10b9) (w 0x57c6234c4d88b2 0x2044126881e988f 0x314608184ac989f 0x314e38784f50fed)) (q (w 0x6740cb805700ed 0x5540af87b080ef 0x315e0a987b898ab 0x2f7640f8bdd1029) (w 0x316614588e911dd 0x3c008800b0db1 0x445e24c5b90d2 0x20c10b8960978b))) (q (q (w 0x1dec41887d10212 0x24642124c5d8f36 0x20c62c49198516 0x2f2e5e5863e98b3) (w 0x317e41282171101 0x13a2630c4570bb9 0xf144474c6388f6 0x141c3fc4c65877a)) (q (w 0xa24026895c8ff3 0x22442e54c67851a 0x2f4612b8bd098d3 0x7ba635c29d06e5) (w 0x2582636c115023e 0x85c43d4c6f812a 0x31c614688f5103e 0x314060823b0559)))) (q (q (q (w 0x9fc13d80c48477 0x57c04181a698e7 0x31661268c5898eb 0x94a63bc0450cad) (w 0x31e6144828d009a 0x86a514c4b91451 0x1a24144828b0036 0x1ec21b46898c8e)) (q (w 0x16a620685a898f7 0x2e5a63ec72d0b1d 0xfc45bf4c7f87de 0x320e1f78a389903) (w 0x321604d83f10869 0x18a2643c15b0c81 0x2dcc31f4c898ade 0x322e1f2859e96e7))) (q (q (w 0x4343204c8d8b5e 0x32462b98bd8991f 0x281a649c4450319 0x1143b04c958de6) (w 0x2dea64cc349192f 0x122c3044c9b89ea 0x327602287648c13 0x2b6264fc32d123a)) (q (w 0x11431f4ad98c02 0x328e30586389943 0x2c0a652c4f50ca5 0xecc2b64b038722) (w 0x18ba653c5430a8e 0x32ae1c78ca98aea 0x32b614781a30605 0x191c643c157190d))))) (q (q (q (q (w 0x323e0858c8e995f 0x26524e4c24d1391 0x18242f74cb18c26 0x1d4428e86098bd6) (w 0x32ce323864d0d06 0x17aa65ac52313a5 0x1c440fc851d0c0a 0x23c0448648996f)) (q (w 0x32ee12282889973 0x15aa65ec0eb05a9 0x9c42e685cb076e 0x16b42ed4cbf84d6) (w 0x330e474828a9983 0x33162d0806109d5 0x1bbe1c186ef097d 0x331e139827b0b3d))) (q (q (w 0x176c2ee85bb15d9 0x28de22c8a3695db 0x9341954aed95da 0xcac06a8b3a9993) (w 0x1c40624b3b865e 0x333618d88e29997 0x333e02283430ec1 0x334614885ad0c76)) (q (w 0x272a669c27517dd 0xdac59d4cd588b6 0x2a342d54cd78526 0x336620285aa951b) (w 0x336e2b8845b0bb9 0x333a66ec3d10865 0x1d443044ccf853a 0xa743b04cdf8586)))) (q (q (q (w 0x338e30a863899c3 0x146c3b287290b25 0x25ac00f8c8699cb 0x19e404a828f034e) (w 0x339e3b489270ed6 0x23ba58bcb170bb5 0x32e45c54ce9812a 0x2c361688b0c99d7)) (q (w 0x26fa676c36b0775 0x1aac47a4cef87ae 0xc443db46ab849a 0xb263da82c899e3) (w 0x2e2a3dac57318c1 0x15ec4104cf38c92 0x3541644cf5971a 0x114c31f42c983d2))) (q (q (w 0x1ace359835088a7 0x18ba67bc30b0c8d 0x33e61c7857f8afe 0x33ee13e827917d9) (w 0x2f4c3bf84410f15 0x28160a98a0497a7 0x177267ec08f170d 0x33fe22b857b0552)) (q (w 0x1e62601cc030f9d 0x6a20c5c9890316 0x3c6204d01812a 0x322e2d98c8a9883) (w 0x173a58dcb1b0b31 0x291458d48d791ae 0x24c610b8930948b 0x121c200808f1809))))))) (q (q (q (q (q (q (w 0x137426f8bad08da 0x23044a183b511ba 0x13d43b286530c7e 0xaa43b64b1b82a6) (w 0x13d45024c05854e 0x2f1643a8bc4940b 0x340e3c783110ef1 0x19da682c3730536)) (q (w 0x165c55a4d079016 0xa745214ab580ca 0x342e320872e9a13 0x1b3264acc951759) (w 0x2eb227bc4f909ee 0x19e428044f991ba 0x69c19284529a1b 0x14b431144539a1a))) (q (q (w 0xc941454d0f8a62 0xdcc141832e9a23 0x1f3a357c6bf0d5e 0x1372689c7e50622) (w 0x5643624d158a12 0x332e1538cca9a2f 0x194c4a1840109bd 0x662200c4f30eca)) (q (w 0x57c4084d1980e2 0x347603981949a37 0xb2a68cc35f1a31 0x652165c41d01b6) (w 0x1ec05f4d1f81fa 0x348e07d813e9a43 0x65a62cc29b18b1 0x1fca692c0fb06ba)))) (q (q (q (w 0x232a693c17102da 0x262c4434d2989e6 0x114e0e384529a57 0xa74437884319e5) (w 0x34b62b985dc99e7 0x339a697c667021d 0x19e45c281a7064a 0x2540e3850108a6)) (q (w 0xaa43da4325868a 0x1ed603580c088a7 0x28ca165c2cb0331 0x74c3b84ce7857e) (w 0x283426e4771839a 0x16b431d4a0d89be 0x33c667887c89a63 0x34ce40a831110ad))) (q (q (w 0x34d65c68311183d 0x34de1af835d178d 0x1c2a69cc0fd0285 0x34ee007800b0022) (w 0x232a607c1cd181d 0x34f642c87f5107a 0x192269fc4f10d99 0x33e20b0c16102c6)) (q (w 0x119c2764163963e 0x192c20086cc89db 0x22404781a10346 0x29661268a5899f3) (w 0x281a6a0c5b714d1 0x9cc6204a0789ea 0x281c3dc4273847a 0x85c6094d439066))))) (q (q (q (q (w 0x6f427c86f89a8b 0x31d43c444f9940e 0x1dfa37cc8330fbe 0x2eb2503c7d518ea) (w 0x1f82351c4f50d46 0x9344414c37986e 0x2543e84d47906a 0x2ef441a4d499052)) (q (w 0x1be637c885e977b 0x1eaa6a5c51b17e1 0x7443c94d4d83a2 0x33a43c94d4f838e) (w 0x35463cf87a10f36 0x44007800b0fed 0x34ee4388d3a9aa7 0xa342b381e513a1))) (q (q (w 0x21822b3c29f0b9e 0x354a4e8c83519d2 0x12f441c4d5390b6 0x73c3c94d558f36) (w 0x7043b741cf838a 0x2c720e7c1cf0ee6 0x1db449f4d5787de 0x356e2488b509ab3)) (q (w 0x230a6aec5ad17ed 0x104c2ed4d5f8882 0x12ba6b0c7ff0cca 0x57c3bd4d6396c6) (w 0x6a40d280830f02 0x359e1c584ce9acb 0x35a6092812b03e5 0x281e4148a071091)))) (q (q (q (w 0x358a6b5c0951669 0x2c826b1c3a31356 0x32043324b2187e6 0x233c19d8a671526) (w 0xe8c4d58b1916c6 0x358a640c5870a76 0x14d42a84d638a76 0x299c24a8a909adb)) (q (w 0xe8c2574d6f8746 0x35ce12d85a09ae3 0x20e46958af50f91 0x3c0058c2895eb) (w 0x2a5e54b85849853 0x2546a4815f1091 0x17e26bac1a9034a 0x35de30588c90946))) (q (q (w 0x12b425883bf099d 0x35e61d188d2899f 0xe3a5ebcbd71055 0x308c30c4d7b879e) (w 0xe4452f4c239362 0x11142238d5a9afb 0x230c46088bb0eaa 0x20aa6adc55d0cae)) (q (w 0x1cda6bfc7b902a6 0x7c2b34d8182da 0x26762ae899c8acf 0x235a6c1c035044d) (w 0x272443d48d78aba 0x27244434d859062 0x55c2b34d879072 0x25ac0d3828d02b6)))))) (q (q (q (q (q (w 0x714041829f0896 0x24cc4ce876b0cf2 0x159e32b863f0e72 0x1ef26c4c9911795) (w 0xac250cca191156 0x7bc2d042b18a36 0x2416482828a9b17 0x11a6c6c17718c5)) (q (w 0x11e05f80c50792 0x30ea1e6c23f0799 0xd6c69b4c3b8236 0x2f6e2818bda9a6f) (w 0x31ba64dc4fd1935 0x13fc5144c6f8a0e 0x25a660b896889ff 0x16a2514c52d1839))) (q (q (w 0x14bc54645a98a5e 0x258e60b8962951b 0xad260bc1f5197d 0x82457642b583d2) (w 0x281627e8a0495db 0x1a8a283c50714c5 0x140c61c46a389fa 0x2d466878b5094c7)) (q (w 0x2c6a00bc1e7002d 0x141463a44fd89fa 0x2bb61538aec8a0b 0x1a8a502c1bd1409) (w 0x140c50646a3837a 0x13f60de84fc8a07 0x1aea506c4430849 0x310235dca81005e)))) (q (q (q (w 0x125431a4b1b84ee 0x30e62d18d4a983b 0x188a63ac1550f85 0x179c2c9453d8a7a) (w 0x1f040aa885c8bcf 0x2d3e0028b4e997f 0x232a369c6d30729 0x3202465c5610abe)) (q (w 0x2c644db8d630472 0x352e23d84e49903 0x86a53cc4b314f1 0x19f4480868b0002) (w 0x14bc5f8400183d2 0xb8c11680010a56 0x2964197828f04d6 0x249c000c24d11ea))) (q (q (w 0x19d433b891d0e52 0x22ec3ee422d82be 0x1f7a135c7e10fca 0x2c441dd48f791ee) (w 0x363e27a88649ac7 0x364604a822d19d1 0x133a6c9c1c513e9 0xb4409285fd0932)) (q (w 0x24ea6cac47f1682 0xa741444d97824a 0x366e0e8879a9b33 0x71c46b83670fb9) (w 0x345a287c29d0a1e 0x180c2798447011e 0x2304461896b12ea 0xc743d34d179176))))) (q (q (q (q (w 0x23ec33981a89b3b 0x367e14e8441012a 0x1e543d18d170f59 0x118268bc7a10f3a) (w 0x248c1c74da19622 0x18046d04da38732 0xd0c32b88bb0e72 0x1e8c3ce8d5a9b43)) (q (w 0x345c3c94da5863a 0x345e6d2831d0bc2 0x20c43ee867b10b9 0x2f5433d87929b4b) (w 0x369468b84bd1aaa 0x2efc6cf879e9a2f 0x345c081831d0f26 0x40c024836306ce))) (q (q (w 0x367e6d08ce09a2f 0x34fa68bc1211a2d 0x145c289864b088e 0x8ea69fc4bd020a) (w 0x76c0358da19a32 0x23ec37b8d149b4f 0x57c32b876b08ce 0x35545ea8793095a)) (q (w 0xa746cf84b3097a 0x2d4c2e74d159b3a 0x2cfe04d8b3e96a7 0xc6c18b852f1821) (w 0x118422288971132 0x338439c88fb0e32 0x157414e86570ece 0x30466cf84b50972)))) (q (q (q (w 0x213c6cec09b1b4d 0x230c6af87870876 0x23122b3c83f0ace 0x1f026cec43b1b3a) (w 0x159e14e8b890ace 0x21ec37b86af0d55 0x367459f84dd114e 0x20c421d8509118a)) (q (w 0xa7432b88fa8d57 0x1104355884e9b3b 0x12cc25684671b3a 0x1f7442e815f0ace) (w 0xa7468a8c111062 0xd8c68b836705f6 0xfc46b5884e8acf 0x3672355c4eb07a2))) (q (q (w 0x11cc6d1884f0882 0x1aac25984ad095e 0x159c60888690fba 0xe3a2b3cd1706ce) (w 0x368422a84511a3e 0x1f72355c06b0136 0x1aac3ea844111ae 0x353c5fc87b10fb6)) (q (w 0xa740e681c706ce 0x43a2b3c5670372 0x22469f80050cd2 0x1c0c33c88ef011e) (w 0x19ec32b876b0802 0x48449d4d1582be 0x3cc0ed813e9277 0xd9c68a87dc9a2f)))))))) (q (q (q (q (q (q (q (w 0x219c41f87fd05f6 0x345642e80cb1062 0x1e9a68fc8a719c1 0x23140cb831d03b6) (w 0x33844618343114e 0x2292462c4e901be 0x345446284b31276 0x159c1b18c110db2)) (q (w 0x23161b386ce914b 0x34640cb835d0021 0x345c49dc0f3007e 0x2fe43ed87b10226) (w 0x6e446283671a9e 0x159c45281cd038e 0x229625984ac8acf 0x31411d82790c79))) (q (q (w 0x235c1dd843b0b46 0x2aca31ec6570e72 0xd1427884470d92 0x23044618401068e) (w 0x287c42748c599c2 0x30446ce843b0882 0x1ff44624d158ace 0x30444188867107e)) (q (w 0x21740b68d1e918b 0x38407488a5118a 0x159c0a58c110db2 0x18f2462cd1506c6) (w 0x2fe43ee826b0c02 0x71c0dc829d06ce 0x159c02d8057118a 0x2c8a31ec8c50a1e)))) (q (q (q (w 0x122e26f84dd0916 0x1b3c3d8816d0fad 0x2dcc125824d0916 0x110422284470dee) (w 0x235c3b5836d0a1a 0x1f743e887d904d6 0x52c287863d06ce 0x23140e381cd053a)) (q (w 0x3622135c3630ace 0xb8c068834719e6 0x220c6a38a59065e 0x19544378843100a) (w 0x122e41a815f0c7e 0x239c287c1db0d55 0x10ec3ab86531152 0x23c3c5848b167e))) (q (q (w 0x19ec478850510a6 0x20d4438886113a2 0x19e432b87030092 0x14fc21445678ed6) (w 0x214c2c98095051e 0xfd41f888831a8e 0xa0c5b9463d87a2 0x1f140d38349181e)) (q (w 0x159c31e84ea8d57 0x24cc39483670fc2 0x1dac31f87650dc6 0x159e135887d06c6) (w 0x1d5c1c784751149 0x168421d84550a4e 0x1e2c2458b3f1162 0x1414081808f10a6))))) (q (q (q (q (w 0x1f844ba81a713a2 0x20d4438886106ce 0x16c031814b0092 0x19e432b870300c2) (w 0x1f8231ec87d0ed6 0x18f40bb81710d56 0x52c41a876b0cf2 0x159e1b1826b0ace)) (q (w 0x188c17583af0bc5 0x33e445285631186 0x297427084f108ce 0x122c3a785890db6) (w 0x23c0448cb90802 0x19ec478815f0206 0x21841b387e113a2 0x20d44378843100a))) (q (q (w 0x19e432b87550196 0x1d9c38c876b0dee 0x158e23e84e88917 0x239a245c70b0916) (w 0x43a2f1c17502ca 0x2240028669063a 0x1f844ba81a7011e 0x1dac46086790bc6)) (q (w 0x52c0658843100a 0x122c07080e9114a 0xd8c17d85670e16 0x1f82245c26b10fa) (w 0x9ac24581c706ce 0x35544558bd484d7 0x122e08181210f26 0x159e08189751849)))) (q (q (q (w 0x1ec22f1c4750bf9 0x1f5231ec1cd038e 0x71c3ee4669838e 0x1b6e0e386ce8d57) (w 0x34a2454c0d10c81 0x194c24685610abe 0x1c0c22589f50b9e 0x319a462c6570e72)) (q (w 0x1ebc08283191322 0x25404788570a1e 0x20343f288ad11de 0xa7443c8877108e) (w 0xd141a380491116 0x1e3c1b388651072 0x211c4068865118a 0x24cc3b5867910ee))) (q (q (w 0x33841a283470c7e 0xa7441c8c0f0f92 0x14fc5e548c59116 0x221c69588950b26) (w 0xf441f883f510ae 0x1b8c39488c509d6 0x222c14e876b0eca 0x14fe13583631102)) (q (w 0xa242b0898b18d1 0x32e44c8873303f2 0x57c47784010112 0x211c40683670fca) (w 0x195c39c80cb10ee 0x18fc499876b0cf2 0x20e46708345068e 0x158c43248c5853a)))))) (q (q (q (q (q (w 0xd8c29f8737118a 0x14fe13588811116 0x111c24382e10319 0x326c46084011466) (w 0x13d46078155194a 0x6363b586f70692 0x173c1a383451195 0x1b04462c97306e6)) (q (w 0x232e28b870d0e0e 0x19da4c5c3470c99 0x231633986b9118a 0x1bdc4608a7909b9) (w 0x25d408189d18ed6 0x274409487e49467 0x14fc0a588651466 0x3444c84a7984d6))) (q (q (w 0x29645e58347068a 0x211c695829d19c2 0x18fc32a867b10ee 0x1684608c8871072) (w 0x18c02488810a4e 0x1f94445836300c2 0x29e427a87c902ce 0x31a6135853f10ca)) (q (w 0xd8c0248c111101 0x1f240b387e51116 0x219453c853f09ea 0x12cc6284c1184d6) (w 0x23144658475115a 0x22742d9843b071e 0x211c406859f143e 0x16c031887910ee)))) (q (q (q (w 0x33a2465c83900c2 0x232c42b8441118a 0x21dc423880d053a 0x30443f288651072) (w 0x13cc3e4816718d2 0x219453c84f109ea 0x222c29f83631102 0xa744c348c584d6)) (q (w 0x20e43e4834915ea 0x222a465c7e51116 0x5c43e4834919c2 0x9ac1b18839118a) (w 0x33e447748c58a7e 0x19e42788447130f 0x1dac51988c30cf6 0x52c43b8847101a))) (q (q (w 0x12cc1b387e50196 0x222c07080e9095a 0x231439b883910ca 0x28ce29f836304d6) (w 0x5b446588bf1211 0x3a41b18a3302ea 0x9ac462873701c2 0xd9c3f2453f8a7e)) (q (w 0x14fe135853f038e 0x120c1c384931831 0x7a40f585ee918b 0x1960328b309197) (w 0x159c3cd815f0f25 0x4a4519c121063a 0x168c60e848294f3 0x255c45b8bf1095a))))) (q (q (q (q (w 0x343ef87930fa2 0x187c2a04af5925a 0x12bc23383911602 0x1e6c28d88b7095a) (w 0x24b43b387191066 0x93448784349663 0x243e3d48d510a36 0xe1c1e884350755)) (q (w 0x12bc233848309c2 0x1ec48788b7095a 0x2bd4598815f11de 0x29f44968367063a) (w 0x1bdc33c800d14f2 0x10ec3b287290ed6 0x3692487c53f1186 0x120a598c1030252))) (q (q (w 0xcbc256834314d6 0x1e9c535c15f116e 0x29f41b3831d0fba 0x20c443d824d1662) (w 0x1eb2598c00d10d2 0xc7412687e314d6 0x21d44428a7d06ce 0x2cc453c890f106e)) (q (w 0x18fc32a800d0a7e 0x29ae094848a921f 0xa144c88159034d 0x225c2a085450a56) (w 0x1d8414983170c42 0x1dac33c804915ea 0x1d9439487670e32 0x188625984af0722)))) (q (q (q (w 0x36943ee82c3130d 0x20fc433883110fe 0xd0c3108d850ffa 0x12541b3838b0c72) (w 0x12e453588a50906 0x19e448784bd096a 0x18861b1800d0ed6 0x29e444bc8c51211)) (q (w 0x34461843b1666 0x2cb424148c58a4e 0x231425e8a6b114a 0x3429f876b0cf2) (w 0x23d2310c3630c42 0x352421448c58536 0x135c4c6490f87ae 0x9344e48a350686))) (q (q (w 0x1f341c749878566 0x12bc1eb8be08f9b 0x6b426388291a92 0x20cc18e879b0f9a) (w 0x261c37c498d905e 0x28ac00782a90612 0x8142eb85dd0b72 0x2634557892d0f9a)) (q (w 0x23044618a330876 0x1b8c33c85250a7e 0x261e3b287290ed6 0x1f340d6890f1051) (w 0x1b8c417883311aa 0x1f32417c3910ed6 0x1f6c3ea890f835a 0x2744504843b02be))))))) (q (q (q (q (q (q (w 0xaa400749d18ca6 0x2a7c2ee8a070b72 0x23543e68205035a 0x2744284892d17b6) (w 0xe443b586e30cf2 0x3024e8c4b3095e 0x1040ed88ef00f6 0x1f7c46a87cd00d6)) (q (w 0x21b43e187a90df2 0x20bc64d8aaf13a2 0x29ac45284af08ce 0xc144c384b3097a) (w 0x1dac33c86f706ce 0x14fc1b186210a4a 0x269c508890a90db 0x1d9c46188b30876))) (q (q (w 0x14cc46a80649167 0xeac1f985990b3e 0x22942578475153e 0x19e425984bd14d6) (w 0x14fc2d6876b1166 0x14ce1b1862110da 0x1e6c09289651319 0x1c0c28b843b063a)) (q (w 0x18863b586e30cae 0x122c4b2882f095d 0x188425984bd1aaa 0x19e429f87ed06ce) (w 0x25943e6448b8ed6 0x23bc05887db0f26 0x10d403d80a7063a 0x28ac18440b1835a)))) (q (q (q (w 0x11dc3e682050bba 0x2c444b890901d6 0x24b453e83fb1466 0x14fc28b843b06ce) (w 0x1dac33c86570e06 0x2c61b185330916 0x1d4c3808c390c69 0x29f41c78477092a)) (q (w 0x18863b28729125a 0x120c6a880df0289 0x12bc1c38b2f0786 0x1b6453e8a1690db) (w 0xd9c436862110d2 0x12cc25e8a6b114a 0x1dac33c848b0162 0x2c61b185330a7e))) (q (q (w 0x122e168847f0bfd 0x1fca310c5250fda 0x11fc434c6cf19d2 0x24b43e681ad1402) (w 0x18841b383051466 0x14cc29f85170876 0x195c38180b10a4a 0x18861b1876b0cf2)) (q (w 0x1fb44348995121d 0x29ac5a083050302 0x188425984bd06ce 0x14cc29f876b0cf2) (w 0x2c605883630a4a 0x35740c0ccd3133d 0x2c41b185270c43 0x7bc4cf48698a7e))))) (q (q (q (q (w 0x113c2c2486d83e6 0x257c45b84c70b5e 0x2d040928d951212 0x2c4434886d08fe) (w 0x1612058c5330a7e 0x10c41c2838d0826 0x113c3e6438d9006 0x10ec54b45338716)) (q (w 0x163c2d1885b1186 0x146c3b28729049a 0x149c415862110be 0x21a6431885d0a7e) (w 0x225c36a841f07b9 0x12d425c8a6b126e 0x1fdc0248869097a 0x163c202876b0cf2))) (q (q (w 0x146c3b287290b26 0x218c310885f049a 0x149c41e885910ba 0x18d2434c82b0a7e) (w 0x21a4092873f1846 0x93428d858f0b46 0x1d94394862110be 0x149c415885d0a7e)) (q (w 0x21a61b180b110c6 0x21242ee83251551 0x1f343eb81ad040a 0xc743d0812106ce) (w 0x10ec45985250c0e 0x1fd442c883d1186 0x25447a48b390b6 0x1774424885f0522)))) (q (q (q (w 0x1f5c10283991216 0x11d446a83670f9a 0x12f453588a5095e 0x19e449988b30966) (w 0x20ac42d876b0c7e 0x2c4434885b8a7e 0x8e418440b186c6 0x28ac2d68bd912d2)) (q (w 0x9d46ae48b38612 0xac43d4495f933e 0x89a4c6c7a70f5a 0x3ac3a24a0792ce) (w 0x26340908a070612 0x230c21d84e9063a 0x1ca43b387490162 0x14fc29386210eca))) (q (q (w 0xbe4611474586c6 0xdcc1a18639028a 0x12bc4b183c30522 0x26341c78121040a) (w 0x13a42398a7d125a 0x1ca43a284b3097a 0x1d9c3b286b90e92 0x149c29f86210cae)) (q (w 0x2c463180b106c6 0x15f402183ce8163 0x15f64ca84308087 0x1d1625e8a6b1149) (w 0x3840738a070611 0xc742b38308914b 0x287c1b381f103da 0xc742b349638296)))))) (q (q (q (q (q (w 0xd0c2948308931b 0x281c2ee82910ec2 0x52c4c68529840a 0x258c5058473071e) (w 0x22944968a7d06ce 0x21a405888c30876 0x14a41c748a58a7e 0x11cc53e892d11aa)) (q (w 0xd9c2b384ad095e 0x52c45284b3097a 0x1884434853f0162 0x14a629f852706c6) (w 0x159e07380e90bfd 0x181c1b389870309 0x14a4058836310b6 0x2af437c48698a4a))) (q (q (w 0x1f344e88d510786 0x24b446a8a1f105e 0x61402b805b155e 0x11d4257836702fe) (w 0x23743a28a6b08ce 0x1494058853f0c7e 0x12cc1b1852910b6 0x2c42b38869097a)) (q (w 0x139225ec5250a52 0x11ec4ac81f100c6 0x14a429284bd0ace 0x18448644bd8162) (w 0x14fc058886d00c6 0x3844594529897a 0x2c429f852901ce 0x7443b740b1897a)))) (q (q (q (w 0x115c2c244bd83a6 0x164c1eb87d5035a 0x1f445f8824d0b46 0x1f5c3ed89570fbe) (w 0x18840e387650e52 0x2fe4355812106c6 0x2c429f83671a9e 0x115c59f41ad8a4e)) (q (w 0x1be622b890e8a53 0x18d421186010a79 0x164c2d1850b0a1a 0x119c1eb8cef1412) (w 0x93437c89090faa 0x1ca432b87550fbe 0x1f5c3b486e10eca 0x81448544238fb6))) (q (q (w 0x240c626450b8f9a 0x1f4424f84230a16 0x14fc09081c70fb6 0x1aac31e8bf91a9e) (w 0x6b41b180b106ce 0x108e0e6870e835b 0x1f8c31082b10fbd 0x1d9c3b287490e52)) (q (w 0x14fc2938363038e 0x2c40d683670d56 0x1b6a158c1ad18c6 0x18f4158817102da) (w 0x2c605881ad06ce 0x1f6a0d6c493071d 0x115c21b42b1838e 0xa2c3108d2a8a17))))) (q (q (q (q (w 0xf444e1453d8536 0x115c21a88871a56 0x1ec3c788570c42 0x20e4478850519d2) (w 0x1d9433c872906c6 0x71c29f88650ed6 0x149c44083670fca 0x321232bc0b1111a)) (q (w 0x20c29e46f988ae 0xa3c15c89908a7b 0x21dc4238d2b1b0e 0x188441c863f1266) (w 0x69c3b081570526 0x1be442b8095064a 0xd8c41c853d0f1e 0x1dac31f86791266))) (q (q (w 0x21dc423880d0a7e 0x1241b387e5038e 0x223429388810e6e 0x22d2192c6570162) (w 0xf4452c84e10566 0x14a421a8525110e 0x1ec3c7885708ae 0x57c478850519d2)) (q (w 0x1bdc32a83631072 0x14fc3b5863f0cf2 0xc941b387e5038e 0x318c058873710ca) (w 0x14cc1fd4325864a 0x18844838457086a 0x33a43c7807b10ae 0xd8c41c853d11e2)))) (q (q (q (w 0x1dac31f86791266 0x71c43c853f10ca 0xc9400683670fca 0xc92282c0b10a4e) (w 0x1f32282c5050ac6 0x3b4500849b132a 0x14fc23f81251682 0xc9428282d110f2)) (q (w 0x343467445298162 0x20e429488570a7b 0x1f940e3886506c6 0x13a2294c0b106ce) (w 0xc9428285290902 0x2c741d38526864b 0x141600383ef1332 0x2792294c24d1109))) (q (q (w 0x18fe0048b9b0906 0x178a32bc0090d75 0x17c21b45e38c1e 0x1d161f584e48d77) (w 0x14d629a85370bad 0xeaa3b0c12512a5 0x35b45b147658782 0x10bc0f989b68edf)) (q (w 0x26e23edc3a316b6 0x1d14505482f88fa 0xb3e16785568e8b 0x282a42dc1031439) (w 0x6da434c38b08f2 0xc4441048798146 0x22ce0918b46914b 0x161e0f681fb0b0d)))))))))) (q (q (q (q (w 0x223a45ac1771589 0xe9456f41b38366 0x241e1de84a8911f 0x12ba438c871071d) (w 0x1dfa486c02f0056 0x344480490f83a6 0x254e0e387d69203 0x1ef24abc1c70fbd)) (q (w 0x1a5c14749638376 0x354a34bc045042e 0x205a4c3c2a9054e 0x9742cf498d8622) (w 0x212422088609387 0x281e1d088ec93a3 0x1ef2508c98d10c9 0x4540a047bd839a))) (q (q (w 0x1ac5094a1781e6 0x28ce08d818a9457 0x2eea452c8a51115 0x11046a64a6b8ca2) (w 0x1e1c10b877894f3 0xa9c1548bc6952f 0x12bc23386f4953f 0x220a37ac045095a)) (q (w 0x10a421383d70882 0x85c4104aa9808a 0xc444084abd90fa 0xc4441c4ac59072) (w 0x2bd6188888a95bf 0x1f3a596c1c70fc9 0x2cb41888b31838e 0x2d6e6138d58968f)))) (q (q (q (w 0x6925b1c57b0bad 0x1140d441a5808a 0x145e02285168353 0x69a289c0450a25) (w 0x1140d541a7808a 0x137e02284de8357 0x136a26ec04509b9 0x11428a44db808a)) (q (w 0x144602285108a2b 0x23ea270c04509c1 0x11421248fb808a 0x109e0228426884b) (w 0x25aa214c0450851 0x1144b0496b808a 0x230602288c092c3 0x27d24f9c04513e5))) (q (q (w 0x1143b349f5808a 0x1dae022876a8ecf 0x28d23b4c0450ed1 0x1144ba4a35808a) (w 0x230e02288c292eb 0xc1a5bdc04516f5 0x1145804307808a 0x2a1e0228a869603)) (w 0x22ea329c0450ca5 0x1145ee48bb808a 0x2466022891897bb 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4036862325767564787853464871448049600101040142),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,24846642993039092099235815724867576661325478240270),(17,515043509127709532471063355532),(25,14497235079),(27,7637699726526800527495),(28,134156257697949),(33,4888595568657767060404891605606545),(34,95),(35,435805674616520401644369838214),(50,114363102224523),(52,386605299826214757733571640212996262854666),(58,923340190273118349),(59,61662153550824910076674192),(60,127008760782983),(82,1085481323139948679),(87,131955422773392),(88,9150620989088540336222),(102,1085482420772519966),(109,846764701413171340),(120,25942769225122153660684405521167819130019365756954),(122,64383048328715367900954771),(140,716156463526002742),(153,6715331001493094449206),(176,122407096840672632358789126),(177,1121521666038005929),(190,8080619762471717273746),(191,981886983952629915),(192,132506923581613),(196,1040455772629549190),(197,16644489368),(198,2292159901633610199596233245589533),(210,1288047087694594070),(211,1288047087694594062),(212,1288047087694561294),(213,1288046537603203086),(214,1026940026213728456),(215,120410281820299),(216,1878064273109434418),(217,73450766964291902237212876),(229,136905036882101),(231,86871620321313),(241,80273610948643),(246,91819019944070),(247,94018043199622),(248,98416089710726),(249,124804368777350),(252,14905419600110310195234),(253,92918531571846),(254,95117554827398),(255,99515601338502),(258,15638012054),(262,194621209362531),(269,10847144912192706764806),(274,100066833784966),(275,126455112851590),(276,126456052375686),(278,5821333838919515698717910599196686),(285,72543223797119520225738892),(297,10994736881380184383498),(300,1040418382992457758),(302,102266125508746),(303,128656484958379),(307,1585329197416046624),(309,74962256289190918019293278),(310,819742553489719320),(313,1049464069583937707),(341,1482931),(343,16107577488),(344,15369224225),(346,2028404386284037923462673126735878),(350,16712106089),(354,11289668611578937106450),(355,11289920813158069854226),(356,282270278373146871828672757766),(357,39216647955993635042601702099306913932),(359,1044962121640100023),(362,837769598330101906),(363,1089973376620331187),(364,1089971177462849682),(365,1089973376486105234),(366,1089973376620322962),(372,9150404803113427607606),(373,113652751966364216383438932),(376,1058466322915647630),(377,134704335896755),(386,133605831123130),(387,517972787932479526),(393,711652312128872478),(402,9150620989089882619998),(413,1117024664621293736),(449,14499591248083033849922),(454,614091105900292572028834799814),(458,1468216364308684806),(459,1468229558448218118),(477,13577348635934797389872),(485,1094503917571219657),(486,128103306305670),(489,2028466290842674116885172300431366),(492,127007620407462),(494,12175256455500821782538),(495,12175328513094859710474),(496,12175328519691929477130),(512,423388397919535130),(517,1094503917571096746),(529,702641815480746017),(530,1504246261309063182),(531,1504246261309030414),(532,1504245711217672206),(535,118760544723082),(553,1085494517682217105),(559,941365585442832528),(560,1657391190910009447),(561,8892141388778314014750),(562,131955691233424),(567,111838108835827811588194388),(568,1522279351851835410),(581,133605830877331),(583,113259898847287),(591,133604958249113),(606,10201727009),(613,1121521666105114777),(615,1117009269914534038),(621,1558296054712647754),(622,1558296054712647706),(623,1558296054712582170),(624,1558295504352788506),(627,136904768684149),(630,120410080493651),(631,120410617364555),(635,15052993575241854238749),(636,3948013102772724670478),(638,34760307072599182939512861),(639,1585333594590093344),(640,3506207),(641,57491443542417847953778846112267059206),(642,73148683042801838890008711),(643,43432857034774),(645,1085481322938507406),(647,594280135266359762144453599371),(648,193520221225040),(649,193520221224992),(650,193520221159456),(651,193519952724000),(654,194620672491619),(655,194621209395299),(656,16242262243),(658,15705358563),(659,16242229475),(660,1089999760335003691),(665,74962293182703809349656776),(666,16175112400),(670,409871000759697439),(671,9150666050926625734750),(679,124807925784691),(689,14698102931),(691,133605830647955),(692,13282160193960348811304),(693,13282196222757367775272),(694,13282196226605859799080),(702,8892357580805170086086),(703,136903694819497),(704,1117024664621465768),(705,1080992019110232232),(706,74962293209726508034818248),(707,74962256293718157952106630),(724,32947139713123221101887532),(725,1639371844329504812),(735,74962330121231250302075052),(745,1121528809910419486),(751,1085497268139327537),(753,16309199026),(755,109412029908191688335450154),(771,16309305557),(772,112443752355270242096021554),(774,136905506881717),(780,1117027414004367540),(784,132506923581626),(798,10604478497),(799,1089990970483851399),(800,14351864145614343323654),(801,936862532081139847),(802,14499438098204019736582),(803,14315123789751604543522),(804,14942159955973048975366),(805,15089733908562725388294),(806,15089887040847405711394),(807,3449143),(808,3023169),(809,6174670880),(810,3547451),(811,1089990966658588807),(812,65289410570967669760229521),(814,3186959),(815,3318031),(817,3514641),(818,127007553347786),(820,113260301500449),(822,3416349),(823,3514653),(824,1026934524561440903),(825,3383583),(828,3514655),(829,3468397745861227175958),(830,14499591230488700059682),(831,14647165183078376472610),(832,14794739135668052885538),(833,3187043),(834,3187015),(835,8043600130098720235574),(836,50180425894264476946820392258879422498),(838,11031603344631304355874),(840,1896078671618916402),(841,5866749245605387747352),(843,56628540162062),(845,4169432579003291844622),(846,14352080331592878678034),(849,409871548636438542),(850,1292563332980850710),(851,3547447),(852,3383611),(853,126454441230369),(854,2213875027614258954266),(855,15790683175510759129103),(856,1612345298024710199),(857,247606446115881701997610811420),(859,80273610948675),(861,936862535571259531),(864,3547457),(865,14647165200672710262850),(866,2028448957264014187361744988487686),(867,3318091),(868,14942313105852063088706),(869,80273610948709),(870,15052993570294320398402),(871,711649014735487006),(873,1837511533753065478),(874,3187019),(875,12212194965348715659298),(876,1035908187906162790),(877,711649014735487009),(878,2892111),(880,3481935),(881,3514703),(887,297135835857880420980431011864),(888,123615100291544634567647238),(889,2842911),(890,65287528696793287098974222),(891,3514715),(892,1085487920612253835),(893,247616118703174372530829410332),(896,1089951383434608754),(898,6174736409),(900,1589832797848731696),(901,1080944184179867760),(903,702641815480746012),(906,1040456872140914830),(907,98416425255046),(908,3449191),(909,3481959),(916,3416427),(917,1058472916629209118),(918,3481963),(923,1116972981198831736),(925,8966135548799832473746),(926,1998909),(927,1933493),(928,3246987288378746650656),(930,1053962723422486667),(931,3416435),(932,3449203),(933,175937698529312),(937,1053922586415644778),(939,193519952723999),(940,8892357583554284716208),(941,1090000867430719627),(942,396360199998488593),(943,114363101438023),(944,8486488675486767669382),(945,1035947773277192231),(946,1049465170840576134),(947,420),(948,424),(949,428),(950,1026919683100868776),(951,9150666051479267909830),(952,10470162465),(955,4169450593402606714912),(971,684627416971264024),(986,62870046285209169762017416),(990,119857237147681),(998,74962293182703809685225672),(1005,1040450275071049862),(1012,819735405792378934),(1014,837749804301860922),(1015,133605831123122),(1017,927821796849270862),(1019,981864992377716826),(1020,23879015370781403396653070),(1021,7822338331537795268742),(1023,8634116677870720508108),(1025,8634058125577939419334),(1027,134156526633164),(1029,1914091971287842864),(1031,1085494517749620880),(1047,14698373267),(1069,127007687565335),(1076,1094503367010066638),(1078,1085496712611577990),(1080,1080980472493310064),(1084,7637672709877644050571),(1095,118761148637319),(1096,1639370194860736556),(1097,1504246261309063238),(1098,1504264403250921542),(1099,73148498570856949995421830),(1100,196819561537571),(1101,1026940026280878283),(1102,113813011112078),(1103,29922832695026112912244742),(1104,2629919),(1105,127007486197902),(1106,136355549462640),(1107,1035930179346415677),(1108,117570471157442691138142214),(1109,10551947470165694996502),(1110,86447346669393529881427990),(1111,770202407363797126),(1112,1058459725644046478),(1113,133605159592083),(1114,129207314407563),(1115,125358889861273),(1116,3383599),(1117,544999334170386520),(1118,3246987262537337356310),(1119,129207314825423),(1120,6174736416),(1121,5906235424),(1122,1360145915297538062),(1123,1080950781651853342),(1124,16712098008),(1125,203417369329699),(1126,1049465171511754958),(1127,74962256293719262832951494),(1128,118761216139399),(1129,8412692695292820635790),(1130,72846267160992591470190726),(1131,4464621029226762076208),(1132,1026937277300465809),(1133,8412670174545636294795),(1134,3547423),(1135,129758144512043),(1136,1360143716006101034),(1137,269902968788123804504984715298),(1138,70730204160228680669446282),(1139,1080983767806247005),(1140,2482463),(1141,1080949679992578107),(1142,1026932878515314823),(1143,10551947470165694996494),(1144,1288079525166702606),(1145,1026940026213752974),(1146,1360145915297792014),(1147,91282533294887394091450382),(1148,13577348635933522133040),(1149,15200662114419358433312),(1150,1094477525801844870),(1151,981898531575742554),(1152,282280554095039643588122443799),(1153,14027399318),(1154,28411527837543640338743310),(1155,118761350373577),(1156,1035943376841785478),(1157,132506923630800),(1158,14496686215),(1159,113259361976353),(1160,16712007833),(1161,136905506832562),(1162,3514721),(1163,16712040629),(1164,2951834876849242325006),(1165,3394610785512663023642),(1166,3416379),(1167,2580767),(1168,6862904954082770862138),(1169,120410416455834),(1170,1058470171944542378),(1171,3481903),(1172,120410080534685),(1173,1657454969026912304),(1174,229),(1175,1933373),(1176,463922442357047310),(1177,3547439),(1178,16712106137),(1179,14315123807345938333762),(1180,1876156),(1181,564549020739889268130908872841),(1182,132506722107597),(1183,136905506963634),(1184,12281397278),(1185,3416411),(1186,114363102470286),(1187,136905507012824),(1188,127007687368839),(1189,132504909906065),(1190,7674777888648294695046),(1191,120410617798795),(1192,1089973374874959933),(1193,119857371365409),(1194,8633787858466026315806),(1195,128653464518689),(1196,133605831172274),(1197,133605831172277),(1198,16616688737389691836617105506075492358),(1199,1085496717980704954),(1200,1771058585456223633422),(1201,981870486713802783),(1202,14295441555),(1203,132505111175335),(1204,9150670557827942449320),(1205,17594266599438),(1206,2040037),(1207,132505715417264),(1208,8855414550312466382990),(1209,3481969),(1210,17594266632214),(1211,15772237997),(1212,1040445877024571527),(1213,113812742193233),(1214,15839469781),(1215,2028404384168011861222355525255174),(1216,264949393987766173110248816646),(1217,1360145915297710094),(1218,136355146186807),(1219,8892312527214696603738),(1220,16644243511),(1221,123616354679162591376637986),(1222,119858982232154),(1223,1085481323139809415),(1224,255045873673483131460744527882),(1225,8966144560948097646746),(1226,1085492868750647503),(1227,129207784136843),(1228,1058466322848465038),(1229,129207784038539),(1230,1657391190909968401),(1231,132506923581610),(1232,8966135553747634798738),(1233,981872140075745370),(1234,1933429),(1235,16376537323),(1236,1040455772025569414),(1237,15369625702),(1238,13651108582383788974135),(1239,111830102944390724457275474),(1240,1117027414004408500),(1241,1121528813870399654),(1242,1666395091361349714),(1243,127008761307302),(1244,120410617634963),(1245,119856968712225),(1246,11585073225236054728730),(1247,1630362445917274171),(1248,108208048433055081740124230),(1249,8707921659766498492554),(1250,1540205),(1251,892989),(1252,481936841202163762),(1253,1085497268072218825),(1254,8634058074443668545626),(1255,132506722107441),(1256,1080983771161509969),(1257,1121529913650462902),(1258,16376488141),(1259,1058466323049865370),(1260,16711852220),(1261,16107307057),(1262,1040445877025054862),(1263,118761148981398),(1264,132505044336841),(1265,125358889902268),(1266,115462613680263),(1267,1026940026280837319),(1268,16711876713),(1269,136903694622889),(1270,1914089222441615402),(1271,233649442471950),(1272,819735405792378905),(1273,414379548256632864),(1274,1585329197147226129),(1275,932353984919879819),(1276,133605361385622),(1277,129207314784410),(1278,129207784546474),(1279,1058466322915647686),(1280,14094508182),(1281,819734300642762767),(1282,409875946682949654),(1283,1026932878716641415),(1284,481935743771099215),(1285,1053962723422486732),(1286,12322848423038628798478),(1287,7505387856700126030729720984199195),(1288,136354073067610),(1289,62871485144761566481203340),(1290,1121528813870252208),(1291,7969714102104837218440),(1292,708167594684214036332414230550),(1293,68916557171886655438127242),(1294,127007687565462),(1295,114363102093451),(1296,129207784661197),(1297,129207784562893),(1298,1657386792527921231),(1299,1085494518957400233),(1300,297137347494716228791800496162),(1301,515043206305909274460646654091),(1302,5903647236803349586055),(1303,118761350160563),(1304,9187577559523492823249),(1305,136351656960151),(1306,32438948806682),(1307,1085492868750647441),(1308,114363102478471),(1309,932356186828890247),(1310,113260302041103),(1311,1950088878576943126),(1312,1035946675645563080),(1313,1657386792527716400),(1314,8670996659617572446408),(1315,13208413754460270772294),(1316,136904701575337),(1317,1121523315976364201),(1318,1121529913046130869),(1319,1040455772629557383),(1320,1121530463808970968),(1321,936862535235461255),(1322,136905506963666),(1323,16712098028),(1324,11585037213481465954335),(1325,1121529913986039975),(1326,12765561280205473407007),(1327,9150539939143084458167),(1328,500915750973232424705161973518060919259202),(1329,409871001766641678),(1330,8707921672962785788108),(1331,127008090243279),(1332,1121528814205984976),(1333,176479200444520),(1334,16376094877),(1335,1666466560019808338),(1336,8892389113699881304268),(1337,1121528264315805900),(1338,14698496027),(1339,1121526064889823432),(1340,1080947478889095201),(1341,16175161525),(1342,136355684163789),(1343,64080005226082965445083276),(1344,14094033031),(1345,134156593750204),(1346,901329760518984575619112189995),(1347,414379548189523997),(1348,931039717331005828323848421448),(1349,118761349963929),(1350,33853944681719847509622818),(1351,136355684122841),(1352,1089990971088339142),(1353,1089998118048170185),(1354,132506655146185),(1355,1035927979517337616),(1356,136904701657289),(1357,118760544854169),(1358,127008090169494),(1359,8892168412026620747834),(1360,132506990485680),(1361,1026932878515363993),(1362,127008761110663),(1363,1094504467595583690),(1364,100954161428869262558674958),(1365,1044962120432017577),(1366,133605830860978),(1367,133605830877365),(1368,1085497817022742734),(1369,14905514202091300945954),(1370,130305953980587),(1371,168229171781655),(1372,1085496717980950733),(1373,62871706699349633019265160),(1374,1080990366620844071),(1375,13318999609771288756258),(1376,1085494517883805879),(1377,103916332474506),(1378,136351925583930),(1379,8560081976655523029137),(1380,127008761258150),(1381,129207314784443),(1382,127008089751687),(1383,132506923450569),(1384,1085487371528036553),(1385,133605830910133),(1386,842261101785858188),(1387,14496194583),(1388,1666466566462398514),(1389,14698102859),(1390,127008089825415),(1391,136351924568119),(1392,13651113095329265180691),(1393,9187564043226314096808),(1394,16376537293),(1395,136904701452438),(1396,1085496718383489169),(1397,1085496717980852429),(1398,1121528812594897041),(1399,136904500256972),(1400,1121523315976560841),(1401,127008090022023),(1402,136355548889143),(1403,120410617389203),(1404,136905372786904),(1405,16712007861),(1406,15839223981),(1407,16711639221),(1408,63779392733266),(1409,1612416773058781222),(1410,15839109277),(1411,15772000413),(1412,136905372663977),(1413,7969754636150751019153),(1414,1094498968963309715),(1415,1999021),(1416,16376103021),(1417,130306826453197),(1418,1121529913180643545),(1419,72846451628433328498606256),(1420,127558852821199),(1421,1067478468093370536),(1422,1058470170803519626),(1423,16711876821),(1424,1058459725174284427),(1425,262473514573395310948597170186),(1426,61479228978961233119319965065135325250),(1427,8892389114799460065487),(1428,9187559541276088565960),(1429,8892389114799325847759),(1430,136350046027809),(1431,1089990971088298185),(1432,100066161770529),(1433,1058470171206344843),(1434,4169360520861242884110),(1435,127558852329607),(1436,132506923630673),(1437,6368958896100940945218756199923752),(1438,100066833784975),(1439,1058460275534078091),(1440,133605159788691),(1441,1121528813870244045),(1442,1058460275534569670),(1443,136351656951841),(1444,1085496718115152076),(1445,7600896314770914394139),(1446,132506923376816),(1447,1338782651207984607975840436797446),(1448,7626485626920758319577906935300162),(1449,34155991750267354625736736),(1450,1121528813870399695),(1451,133605360902291),(1452,1089990971155439762),(1453,9187573048773214306472),(1454,13758980284),(1455,120410617634973),(1456,127007485812883),(1457,1121528814205796521),(1458,100067437764751),(1459,1067478470241165512),(1460,136905574113449),(1461,123616354679158742481960994),(1462,936862535436583047),(1463,5903674262249538740366),(1464,16711876789),(1465,423371354281426970),(1466,1121528812930728141),(1467,1117024664621359281),(1468,111611974123661),(1469,12765561280206010277917),(1470,614091710584585833374241325254),(1471,116009685147786),(1472,118761148563591),(1473,6973711533054328791094),(1474,1747451634491203618),(1475,122407096840658888262115334),(1476,409875948562153501),(1477,1819509228529131554),(1478,819754099772031030),(1479,133605831155925),(1480,1094503917571219669),(1481,8892393620048891740359),(1482,71032804595050357109686326),(1483,14698496147),(1484,16376045725),(1485,117111881121927),(1486,71032730812578762820239498),(1487,8855274911783164182555),(1488,842272646859301011),(1489,70427603630808318149271692),(1490,1450157),(1491,7637771781922016583734),(1492,1504264403250921486),(1493,132505111339181),(1494,10551947455322220896270),(1495,1630427866859126826),(1496,14698586314),(1497,1040445877024710791),(1498,1040455772226896006),(1499,114363102011527),(1500,936862535503716487),(1501,202317723697256),(1502,1080966174814453809),(1503,120410416038027),(1504,136350045290521),(1505,136905573933257),(1506,1089970077414260850),(1507,837768498281513018),(1508,1878064824006098994),(1509,51680268075046),(1510,810742502202261534),(1511,1094503917571063974),(1512,129207784399021),(1513,131955220938833),(1514,1117012564556595289),(1515,981886983817895994),(1516,132506923630768),(1517,12322906976431257542726),(1518,827014676003959742973000204302),(1519,8966153560996902494342),(1521,136905507045564),(1522,8486321992267675230262),(1523,120410080518283),(1524,129207314391179),(1525,599232500292505204447992463560),(1526,1121528814205984944),(1527,16174776493),(1528,1630362445917470779),(1529,1914091969341636678),(1530,74962256293718161576345773),(1531,1062978719843827884),(1532,10604380193),(1533,16308936861),(1534,15772262588),(1535,1080977172481056822),(1536,14027432124),(1537,927841589400092687),(1538,8892357563211104788625),(1539,1103507266723184821),(1540,16309387477),(1541,1121529362753642697),(1542,1121529363626148041),(1543,51681006321693),(1545,13208386729564038815782),(1546,129207314800794),(1547,111234457600773039487164461),(1549,16712098024),(1551,1116991675178483832),(1552,13355924648408021327914),(1553,1117027414004105366),(1554,824245603361079320),(1555,124806650757288),(1556,1026919682631073959),(1557,134156727894235),(1558,133605361385607),(1559,123615100178952994481725446),(1560,1012654900665982928595003260938),(1561,120410080764061),(1562,16711819465),(1563,1080950781651591198),(1565,87421308977176),(1566,810742502202212376),(1567,1053941280395296874),(1568,1026919682631098536),(1569,927840490828922958),(1570,1035941176207327271),(1571,981870484633411611),(1572,708167594684214036332414230542),(1573,8486484121854260568154),(1575,1053944579600334891),(1577,8043483057952845250653),(1578,711654509138894875),(1579,6862891406993494630427),(1580,3948013091777675517969),(1581,1035926881885814886),(1582,38219077798237607465094493431413473312),(1583,1117019163639873575),(1584,1085495067438088337),(1585,16309248154),(1586,133605361328329),(1587,411077715929231053555777610326019267510278),(1589,175929444237344),(1590,94018513068170),(1591,2914801757321091604502),(1592,91282533493058972573630478),(1593,8744693534779314937998),(1594,8633778846318163615771),(1595,413),(1596,91284894117785883143143462),(1597,114363102445583),(1598,1914089222441812010),(1599,129207314800787),(1600,9150675063626660593871),(1601,1058466322915647623),(1603,117570471193471488694116358),(1604,136905574195431),(1605,129206509478058),(1606,1085496716705767594),(1607,117570471175457090184601610),(1608,1085496718316142761),(1609,2292159898610926742703633380810786),(1610,264946977058585738679398146062),(1611,4026925088),(1612,32438814507037),(1613,1558295504352665629),(1614,416),(1615,32989308665882),(1616,432),(1617,16712097980),(1618,423388398120861725),(1619,891425031574052344718489354278),(1620,136904701575369),(1621,9187519005580102107340),(1622,767614100285683726121861111835),(1623,16616688732437931716369072554770653190),(1624,9187582063122516156623),(1625,503637843795665278203456558679590902759458),(1626,1121529913650503862),(1627,549957784193497929607120731413282958934050),(1628,14942159955973921456143),(1629,1360119526280503334),(1630,950361788171845811),(1631,8486484144393913065499),(1632,132506923434160),(1633,157783140155406),(1634,1058470171944501387),(1635,129206173704365),(1636,1414189110893436978),(1637,72845455256526777952116878),(1638,299614436646806670544692674594),(1639,12684501024),(1640,132506923180064),(1642,1085497268072161425),(1643,777460802746692386378156949544),(1644,1639371844329496620),(1645,1085494517279621265),(1646,936862535235256395),(1647,1010270902122921203043815292947),(1648,62128715694112),(1649,16711647413),(1650,4243233078744483184682),(1651,4243174508307478405146),(1652,10551947481162623221791),(1653,247607957051781775102520213519),(1654,13577348635934797389885),(1655,13355929156955451023419),(1656,136351656935452),(1658,75264229273503114548084790),(1659,14315123791400871985186),(1661,1121528813870096557),(1662,122407096840658888262115343),(1663,1121528812259319953),(1664,10551960991959693385750),(1665,136351656837136),(1666,11807033199946923212832),(1667,1292595222710714416),(1668,202317723697231),(1669,13466420430076284846086),(1671,206716307021912),(1672,11142108172536653242382),(1673,136351656951838),(1675,5792966772361025167496),(1676,779210707002671249),(1677,6863008500583537827867),(1678,7563885732483294199953),(1680,6493974569610130817039),(1681,6678442016945168629896),(1682,815239504021635225),(1683,8080601732130087682126),(1685,1117021362931564587),(1686,1085494517749383337),(1687,14462490561363849658374),(1688,16175161532),(1689,136353267761230),(1690,1116992775227015336),(1691,103915124400186),(1692,7969952794534623781014),(1693,1080962878159519856),(1694,539769061058762446553242501160),(1696,1121528813870252237),(1697,856725236208822013031818412063),(1698,13208386729564038815799),(1699,1080992565912535083),(1700,927843788423381007),(1701,16309248202),(1703,10604445729),(1705,981883686357368922),(1707,8670987648569691291786),(1709,2454453846526764071804398448689184),(1710,1085496717980680364),(1711,508958440845598752),(1712,72846414748459278496555184),(1713,111230178262397112317435952),(1714,708167595791243879977809338390),(1715,1117012018358452376),(1716,124806851911818),(1719,9039994594235728462031),(1720,127008090218646),(1721,1058470170803527819),(1722,5801308950768048777618012655312918),(1723,136905506963607),(1724,8523422702080093708430),(1725,574473094970082798742581854344),(1726,9150539939143084335175),(1727,8043618171433854951451),(1728,74961481197161656525832312),(1729,126457193234599),(1733,8670987639219748421766),(1734,133605360918667),(1735,1117012562409136157),(1736,2312459644815663563120083932020767),(1737,12987016786332369543185),(1739,120411020255379),(1740,166033839439910),(1741,102264782405665),(1745,8412701702492075384986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31725f0c0451891 0x1144e44c11808a 0x30660228ca49393 0x2f2a60ec04519c9) (w 0x1144984bcb808a 0x100602284009263 0x303a5b9c04516e5 0x1146704c0f808a)) (q (w 0x31260228ce69873 0x2412626c0451ab5 0x1145064905808a 0x28660228a18941b) (w 0x35d2628c0451ac9 0x1145a94c5d808a 0x2c602280b096a7 0x9aa29fc0450a7d))) (q (q (w 0x1146af426b808a 0x235e02288d698d3 0x340233dc0450cf5 0x1146c94c85808a) (w 0x636022818c994b 0x2042022c0450649 0x331c2ed43259822 0x32543dc45b18b62)) (q (w 0x304641588291066 0x315e0d288ab18ad 0x173c2e682711451 0x26c57787da992b) (w 0x331e451866508a2 0x1f6a32bc02b0cad 0x1ac0ca4cd3921a 0x2b5e56b84e099c3)))) (q (q (q (w 0x1b32528c61314a1 0x109a672c4b70976 0x93448c4ce78722 0x16dc5f64cf387ae) (w 0x228645081a699f3 0x772680c09b086d 0x208a686c0c300e2 0x10342e64d1586c6)) (q (w 0x111438187390a2a 0x2e060958b809a3f 0xbca694c095084d 0xbce315830906c6) (w 0x34fe21e84f30a29 0x69a2c1c2050b05 0x4143254d4d82a2 0x330e66181a89aa3))) (q (q (w 0x145a6aac3671045 0xa226acc6730e06 0x8bc4ae4d5b845e 0xa2c0678051003e) (w 0x24cc0d481a7051a 0x28724aec2e711ba 0x34340634d5f88fa 0x87c2b98ac69a1b)) (q (w 0x29a413d8a14843f 0x35961268890958f 0x1a22514c2351451 0x8e42c14d6b9ab6) (w 0x35b6256862f05e6 0x2576360895d06e5 0x7e26b6c4c91ad9 0x91412586490616))))) (q (q (q (q (w 0xa341458211042a 0x2d468b4d759266 0x6dc6c2c0f3032a 0x1f1c0e9878d02ca) (w 0x6e40e887ad039a 0x1c026c3c1c70fc6 0x3026c4c09d0132 0x3f40c78d93946e)) (q (w 0x18ea6cac875027e 0x63c0c880c11256 0xa7463b8739027e 0x1c0401d8d951112) (w 0x361c6c481b702ce 0x7343e381d30f1a 0x71c3f181d10f5a 0x4ec0ca492b8372))) (q (q (w 0x156c188888d0c5e 0x143c42a84410b9e 0x6e443a8c770e72 0x59c0e9878d00d6) (w 0x1eb408881170e02 0x1f1c0e387e303a2 0x4ee444829d039a 0x65409c80fd1b25)) (q (w 0x1c0403581670276 0x24ac08881171b12 0x1f1c3c683671046 0x7340e987e30f5a) (w 0x6e443a81c703a2 0x4ee46e8ca0822f 0x105c2cf450f8356 0x1ed604d87b49257)))) (q (q (q (w 0x1cc0ca813d0191 0x1ac0b381949b0f 0x186426680fe9b13 0x93451a44cd85f2) (w 0x1eb41878d549b27 0xedc1754d558992 0xc5c32687510d9a 0x1d542038293052e)) (q (w 0x31dc46188c1192e 0x20244228873022e 0x18e41a184850966 0x2bbc44642eb8932) (w 0xbae1c5887505d6 0x30e26cac875071e 0x367631d8343022e 0x36541e283bf0861))) (q (q (w 0xf142d98d9c878b 0x16b45958a68878b 0x2cac1e288889657 0x21d457743c590ea) (w 0x2cac1f283c49657 0x23964728438878b 0x221a595c5d30fc9 0x1bcc2704d958a36)) (q (w 0x342e68585aa8de7 0x367637288dd034d 0x31d26cfc2bf1069 0xda263ac85f1992) (w 0x1cbc2d54da18612 0x9441248d0a9b4b 0x9c4134832e84a3 0x369e05481b69a17)))))) (q (q (q (q (q (w 0x1092313c8cd0c4d 0x28c431a4d9d9b3a 0xf440a587f89463 0x2c126d4c4e509d2) (w 0x1d7c2c64b058b72 0x327438c87290a82 0x24fc5e2851b0ece 0x309c3b68c3f18b6)) (q (w 0x14d42d185b90b5a 0x1d7e317857b0ab6 0x10dc5e3807b11e9 0x85c1c88cf506c6) (w 0x24cc38c85430a82 0x146c2ad8ca10ece 0x309c3b6893f178a 0x310462d899f0ea6))) (q (q (w 0x309c008800f0016 0x18bc2bd85350b82 0x31063af85db0522 0x204267ac083034d) (w 0x31c663888311262 0x1d7c6208bab0c75 0x310603d896a8ebf 0xcba3afcb710ebd)) (q (w 0x2be43af491f923e 0x286462b882a8ebf 0x28c429c8cb09433 0x104453245398ebe) (w 0x84c5e5475f8b32 0x164c2028a8d052e 0x3274394824d17e2 0x1d9c3a485eb0572)))) (q (q (q (w 0x215428d87f11052 0x17040c0885106c6 0x2dc46218261109e 0x182c29386011612) (w 0x28c629c8af90c56 0x213c62289e90a85 0x28c457c87670e32 0x232442a851b0a72)) (q (w 0x299657c8539109e 0x14e453289a710a1 0xa444878c9698af 0x15ec5b18bd9146e) (w 0x18ec1a182751886 0x267c62b86150c26 0x299442885ad109a 0x2324293484d8a72))) (q (q (w 0x692426caf9109a 0x29960dd8089191e 0x23e262bc9730ed1 0x327247cc76912e6) (w 0x7ac2c94bc99792 0x115c2ed4cb183ce 0x27b64f687689b57 0x6526d6c95d1941)) (q (w 0x11640644daf8172 0x3cc0ca4db180e6 0x30465eb8c109b67 0x23226dac72d0ed1) (w 0x3ac16c4db78996 0x115622a89dc81d7 0x329a4eec4410a2d 0x1b8c3b54db985fa))))) (q (q (q (q (w 0x14826dec4251b77 0x2d9421b4dbf9a62 0x370638c876696cb 0x27b26e1c0a1086d) (w 0xcf427449ed87ae 0x97c27545f58bea 0xf5c270425f8682 0x371e49387689b8b)) (q (w 0x34c243804f0d89 0x1bdc2008b7b14ba 0x1dac33c81a70032 0x23041da815112ea) (w 0x9244bf44878ca6 0x69c197804d0032 0x24743b5867912ea 0xd6469d46c5993a))) (q (q (w 0x36d42c9497f86aa 0x7f40fd82ac96f7 0x21840af88349b93 0x28fe51f8ca09b97) (w 0x25a610085b912d1 0x30da6e6c2bf1469 0x24cc46e828b0352 0x37465a4884c9b9f)) (q (w 0xddc1bd858d1081 0x22ac0af8ad69ba7 0xf340ec836895af 0x318663080c3018a) (w 0x85c63082911795 0xbac56b4c619046 0x32844a188dd15af 0x31841b387e3193a)))) (q (q (q (w 0xf9c02c8863071e 0xf4408b88750df2 0x20dc1cc83a5086a 0x318621b83a310fe) (w 0x2241738347113d 0xa2c64b82190426 0x176c2ad82910a8a 0x2dec2c885a30bae)) (q (w 0x249c3b38719049a 0x2b5c1c74dd58ed2 0x22146ab8aeb10c6 0x250c39488dd1baa) (w 0xd9c3f18c9d1942 0x10d41e8811710ea 0x20dc29383990722 0x1c0406583a310fe))) (q (q (w 0x223256bc437074a 0xa9c1888bc515f6 0x15142ad85dd0552 0x208c10b87670e32) (w 0xe8c43f839115ae 0x14a46304ad7886e 0xe8c2938ad71666 0x2232294c837086e)) (q (w 0x33b41c78ad793b2 0xd0c31d85a30826 0x21d43b48c3912e6 0xe6429488891667) (w 0xe8c43f8117086a 0x45c5994529886e 0xe8c43f8399086a 0x14e44464b33886e))))))) (q (q (q (q (q (q (w 0x2c5e51b8b1698c3 0x33b61b383111045 0x22326eac43b1185 0x27226aacced1aaa) (w 0x23404982b506d6 0x2f2c34b8293052e 0x21cc4228885049a 0x21fc3108217106e)) (q (w 0xd9c41183650a4e 0x33b44468d55109a 0x33b44468d5515f2 0x19463288d089aab) (w 0xa742d18c570b99 0x15aa6ebcd551112 0x1b242d4872503ea 0x99c20683b9091a))) (q (q (w 0x24542e685cf0a2e 0x31ac35e86bf12e6 0x11046eb863b0686 0xa746768873108a) (w 0x162408b8d551112 0x9d42cd41f58a76 0x27646554dd78c76 0x21d461c834317fa)) (q (w 0x22340fa8855078a 0x45c6aa888919da 0x2f1413f863a83eb 0x7542bb814b0332) (w 0x338c3d685530662 0x1954187820f05fa 0x32845e587c70686 0x22141268c991872)))) (q (q (q (w 0xd9c41181f50a42 0x222414e8ced111a 0xd9441b81171aaa 0x22141268bca83eb) (w 0x15fc5e2427f906e 0x1eb430a84cb071e 0x18e45fe89d9160e 0x30e41a18951061e)) (q (w 0x45c676888d10ea 0x7d443f821704fe 0x222414e83671046 0x290a0fac3651aaa) (w 0xd0c31d83c58b46 0x15fe03d8dac8aa7 0x31dc64b87390aa5 0x2cca2a9c11710aa))) (q (q (w 0x168c2e6843b0afe 0x325c39c83430c76 0x2024439884518ee 0x154c0fa87e3022e) (w 0x57c60a88628aa7 0x15fe0fa87e30296 0x14a22a9c29d0aa5 0x14a62a9888908ae)) (q (w 0x1ec446c13b11dd 0x7d43f181170a52 0x15244854529906e 0x115c6ab89ff0a4e) (w 0xd1459d49518df2 0xa5c00f8c87170a 0x25ac14781a70526 0x2374499824d11ea))))) (q (q (q (q (w 0x2f124ffcca10caa 0x36ac15482a70e7e 0x10d41e885910b46 0x327439489ff00f6) (w 0x218c4a88885049a 0x115c1b482fb0a52 0x45c4048873108a 0x222441b81f50fc6)) (q (w 0xbec4ff45298aa6 0x27fe1b4808312a3 0xc341a38caf034d 0x325c46e810d0616) (w 0x191a521cca112d6 0x68c647832d068a 0x25d46438cf69667 0x328432a82b51666))) (q (q (w 0x21144ff88849667 0x1f8c08b880910e6 0x14a43c6883703ea 0x7d404187e293ff) (w 0x32ae09d81a697fb 0x1f8c08b857f17fa 0x14a43c689ff03ea 0xd0c6984529906e)) (q (w 0x2fa450d84e88aff 0x2d3458b84eb0716 0x52c0a8878d0f8e 0x69c148829b10c6) (w 0x328446e895d19d2 0x20244398845012a 0x7d43f1811710ea 0xda24ffc8551112)))) (q (q (q (w 0x2cca4a8c09512a2 0xd1c186808b0122 0x31dc35c83731486 0x27fc4a888849487) (w 0x21142a9852910aa 0x1f8c08b880910e6 0xdca294c83703ea 0x341c0d345539142)) (q (w 0x3312450c0830896 0x104455d495187de 0x2aee084867a93ff 0x1f8a328c65118d5) (w 0x76c32c41f583ea 0x1f8e4d3845c8cb3 0x2c5e660823d1215 0x50a503c385140d))) (q (q (w 0x324205dc1450176 0x5ac0c94bfd8522 0x184c4f3862e9923 0x25421446298c52) (w 0x3316041896093cf 0x24aa676c3d114e9 0x1254241492b8822 0x341e14e885299ef)) (q (w 0x35565ac8cf70c55 0x18f45fc816f19c1 0x2543ee4dad8372 0x26c4ed8c969bb3) (w 0x228c1f985209bb7 0xedc5144ddd936e 0x10e420884369bbf 0x89c6c18a529bc3)))))) (q (q (q (q (q (w 0x11fc09284b0844f 0x11cc2744a538746 0x378e57785389b07 0x17f229bc5371635) (w 0x253223cc60f08f2 0xa746a34b1b9a02 0x1d826f2c28f051a 0xaa410f47618012)) (q (w 0x133624d84cc843f 0x1d126c4c1d71b11 0x14d42c24745929e 0x31760cf8c5c8b0b) (w 0x10a58dc0071635 0x16dc31d4043870e 0x361e0ed8d869bcf 0x3592128c1e704a1))) (q (q (w 0xa7c4504d6584d2 0x6360e6818c9143 0x6a433986b906e5 0x2c630d80b09bd3) (w 0x10a1c4c389140d 0x186c135404388b6 0x116e0908d6c84d7 0x154a000c15f0001)) (q (w 0x69a2a9c0830536 0x17c0db4a0794ca 0xd546134a659252 0x14b42a14d6d86b2) (w 0x2b741d4876e9bd7 0x37b646c8bb68edf 0x10ba19bc33709d1 0x1e41d180071af2)))) (q (q (q (w 0x10d26bcc189136e 0x66244ec89d16ce 0x175a6f7c4e10296 0x16bc3af85db04e6) (w 0x1d7e538827393fa 0x6140bf80570339 0x1e6c18e883882ff 0x21240af882894e3)) (q (w 0x57c6e24df18faa 0x2f846bf81a69b8b 0x11fc16985fe97c3 0x35fe02d818485a7) (w 0x37ce18182e10591 0x18f26dec3d71b79 0x121a6fac1b90332 0xc4c3f2448789ea))) (q (q (w 0x31a444543138f9e 0x28f44ed89049bef 0x328c13e8a569bf3 0x35666ac81a69bf7) (w 0x285a6fec1151a2d 0x22dc50b4dff83b6 0x1f8404a88529c03 0x381608a80ec9c07)) (q (w 0x1e020bfc17f032d 0x1c642a34e078536 0x382e28c8e098ece 0x14de2cc85370b41) (w 0x167a706c36717f1 0x29e42884ac39586 0x110441a4a798a26 0x2d8e2d78b629c1f))))) (q (q (q (q (w 0x1c5c07081f30bfd 0xcc1fa84ad09d2 0x17f2708cd4b08f6 0x6b630882ab035a) (w 0x309c00887ef0ff5 0x6b4007876d0016 0x1e4e5e08792835b 0x3c2094c1291849)) (q (w 0x1aec4f040f1876a 0xe3a35dc399132a 0x3cc64847fb9bce 0x294c29285fe9783) (w 0xbca612c2d108fe 0x48425784ad0a9a 0x32464c2881e8a9b 0x1ee2709c3d70849))) (q (q (w 0x311c415815318aa 0x272e2dc89ca988f 0x2dca62ac3490f75 0x346c40b4e15849a) (w 0x1e2c0e1895c9a37 0x2014437884313b6 0x1f840dd87c48387 0x385e14e85cc8377)) (q (w 0x199421b805f0fb5 0x37dc42b4e1991a2 0x145407885129bef 0x19b435c870306e6) (w 0x19b61a486750ce6 0x386e0aa834916e5 0x2f7a70ec1d30f1d 0x32ec3234bdf8012)))) (q (q (q (w 0x32ee185830d170a 0x236125808d0d2d 0x387e11a822f0a85 0x12b22dac5b51bad) (w 0x2b226ebc4750986 0x148c1cf83cb085e 0x309c3088638885f 0x2a544e5855712ce)) (q (w 0x379c1c7839f0ae2 0x9ca2b8c93913c6 0x7343c842739572 0x20cc28d88308f23) (w 0x259e5f2881e9273 0x2d224e5c24d11c1 0x113c5a24be594fa 0x388e34782529c43))) (q (q (w 0x25aa712c47b1501 0x2b8a713c07b1a9e 0x38a64d98bed046e 0xf2e5c883cb071d) (w 0x319423d845f09c9 0x3fc17a81989723 0x201a715c00d00d6 0x57c2704e2d892a)) (q (w 0x315e62b85ce9c5f 0x101413886d707b9 0x20c4ae43dd8a5e 0x20c3f046d78536) (w 0x71c3f04e318f16 0x105c2098a389c67 0xb6c6db860b0c6a 0x36de4b680090556)))))))) (q (q (q (q (q (q (q (w 0xc2271ac6d71941 0x36de08e83631b6e 0x30d4315849d071d 0x37844b684cb028a) (w 0x88c016811d044e 0x36dc0138035043a 0x5161b38d4e804f 0x2d6210ec02b0c85)) (q (w 0x2bbc1f1841314ae 0x2e0409589e51472 0x2bba113c0090a6a 0x12cc518449d92da) (w 0x9c0a288c3083e 0x295a113c2270876 0x2e044b68aef0826 0x1e1229ac43b1472))) (q (q (w 0xf8c1c788710896 0x10ec51c85350c7e 0x2e04262812b1736 0x2e0425988c3044e) (w 0x27c0958670844f 0x512113c22712da 0x2ee2013c227004e 0xe9447688d913fe)) (q (w 0xd9c158803b013e 0x383408e8b9b0372 0xac64ca838c844f 0xf61ce803d079d) (w 0x27921c6c29d16a5 0x89c0a2439d8256 0xfcc032859e828b 0x14d602d8c14844f)))) (q (q (q (w 0x19a321c3ef1146 0x287c1f3806d00ca 0x23e446140658136 0x2640db4785853a) (w 0x28438a4a3182ce 0x30a461389b296a7 0x26dc2ea8b649737 0x19c25b2c3a31632)) (q (w 0x26dc0c48b3d0062 0x2ee66f0838e967b 0x9726dbc4c91515 0x113c64683e50b62) (w 0x241e4838a409c1b 0x35e2518c1d71461 0x26ac5dc4a419356 0x326c3e149ab8746))) (q (q (w 0x299c23a89aa9773 0x152407184b09937 0x2002071c5f90bfa 0x38de0f381eb1842) (w 0x32ba384c7090a29 0x4242834caf862a 0x355e4a88d569c73 0x38ee1b1830f1045)) (q (w 0x2fba294c31f0a51 0x38ec41b4e3d86b2 0x1b32294c7ad0a52 0x230446184f1087e) (w 0x1dac48a8d3f19ca 0x339420780b28f5b 0x198c32988c3026a 0xd8c16c40b38ed6))))) (q (q (q (q (w 0x1c407980fb04be 0x76c0b98199032e 0x190209ac173182a 0xc343238a07029a) (w 0x23643c28ad684bf 0x97c68a440f8876 0x14a409a87c7069e 0xb9c1a1876b0cf2)) (q (w 0x215404780891872 0x2114650895d012a 0x21cc4048117053a 0xd0c43a840e84bf) (w 0x364a207c1171872 0x191c64389751152 0xbc4442827f045e 0x97c41b8347081e))) (q (q (w 0x22403d8c3905ce 0x257404a8855011e 0x45c14e88451942 0x240212fc8731012) (w 0x9fc52c822f0602 0x20dc33d8873110a 0x111c70b427f822e 0x190439989371122)) (q (w 0x138427880d31972 0x162421a83d114ba 0xd1c33d815f04fe 0x25cc3b586f7106e) (w 0x347c64e891d0ed2 0x1ec61c82e718ee 0x25442a808f0112 0xa744228ca112ba)))) (q (q (q (w 0x9fe4398809022e 0x1a3c0fc822f18f1 0x25d406984e0881f 0x103c5c386490cc7) (w 0x1bdc2c4843507a2 0x103e3b489270ed6 0x18fc38a845b0a7d 0x25d4081810b1046)) (q (w 0x14a408b887502b2 0x162c26f473390c6 0x13d40a982890b96 0x7e41a8822f046a) (w 0x1dac37b840f110a 0xb9c3b4892712e6 0x23c044807b1872 0x32844ae809510aa))) (q (q (w 0x202408b829d108a 0x9fc18f86b510e6 0xf40798dc8845f 0x1042598149018e) (w 0x1214278838f1182 0x8ec366807300d6 0x172c0ed84470ab6 0xd3c13887c71c2e)) (q (w 0x21d4439884504c2 0x25cc61c85c10a52 0xa7463b8d1f0ed2 0x192c431822f022e) (w 0x1ccc65c808f0112 0x1ec04a885504be 0x2114650895d0b82 0x20244398117053a)))))) (q (q (q (q (q (w 0x12141dc8936807b 0x10ec46c8c571186 0x97c3998641007a 0x254044808f10aa) (w 0x328468f895d00f6 0x20242e0829d18ee 0x45c43a8873108a 0x1bdc0ac8662807b)) (q (w 0x2edc380422f8ed6 0x32c11788630df2 0x115c21a83d104bf 0x9fe08b803d1112) (w 0xbc441b89bf1109 0x10343e38863026a 0x211449b84f709e6 0x1da4396852910e6))) (q (q (w 0x4d608b8c970686 0x192c09a84b918c1 0x12cc246827f0c82 0x1dac48a85151186) (w 0x222422b843507a2 0x25740478089007a 0x202408b8ca1108a 0x2c4411413590e6)) (q (w 0x12fc1d183a50622 0x11341be8529025e 0x1642097c41f076a 0xa1c4c8851f04e2) (w 0xe8c43f85450a82 0x144c203844d076e 0x1c4437386ed025e 0x24540568cb90c82)))) (q (q (q (w 0x1cb43b387190ed6 0x10d41e8841f0ed2 0x222422b84370722 0x22464b82e7007a) (w 0x3284422895d011e 0x4d44398809022e 0x10d41e8811704be 0x4be01e888908ae)) (q (w 0x16dc062806b07f5 0x1f1c66085db03b6 0x115c21a84d109ea 0x25941c741358a52) (w 0x21d41d283990e02 0x10d437c83e30a52 0xd0212fc457086e 0xd4c16685db0b2e))) (q (q (w 0x1ac3808bc507f6 0x31401d803f00e6 0x1f1c0ed8ccb018e 0x137c41b814b02a6) (w 0x97c431813514ba 0x10d41e8812f0522 0x115c3b586f70a52 0x2ea097c03d1112)) (q (w 0x14a45d687c701e6 0x27c380876b0cf2 0x1ec4b581030136 0x65209ac117025e) (w 0x76c0798141016a 0x2ec06f89b88283 0x5043e38d4d106e 0x1c04294813510c6))))) (q (q (q (q (w 0x25ac081809b013e 0x4bc03d81a70296 0x2ee3b58679022e 0x218c49182eb0eb1) (w 0x12cc289887509ea 0x76c6c24135822e 0x52c05d81350f8e 0x69c38082910206)) (q (w 0x27c04d895d12d6 0x2114404812f00f6 0x222408b852910e6 0x245433c8ca1007a) (w 0x361c45b40bb8ed6 0x21144ae829110ea 0x52c43988091942 0x14a433c8095034e))) (q (q (w 0x2ec42a88c30876 0x2f12097c1170ed6 0xe3c01780710086 0xec6d880c70192) (w 0x1072021c1db10ea 0xfc1c78bc50b76 0x314064805f0082 0x10e021870100d6)) (q (w 0x50c07980fd01f6 0x21d4461843b025e 0x141c081803d1112 0x3284422895d0522) (w 0x215404a88731012 0x14a40ed81170176 0x3ec51b8042825f 0x76c43a80f301fa)))) (q (q (q (w 0x76c09784b30286 0x40c01e88890a52 0x21144ae82910a0e 0x25443988091942) (w 0xf608b80bb10aa 0x196c077834d00d1 0x190436684f71716 0x8421e8c2f0c92)) (q (w 0x2544f38425075e 0x2b6c0a780cf0526 0xf43e3815310c6 0x141c4ae81a70296) (w 0x1b8c05d8855012a 0x1dac650866f0cf2 0x45c43988451012 0xf44272403d815a))) (q (q (w 0x13a40a58d9d0087 0x21144048e3480d3 0xf43c6811710e6 0x1024471403d83ea) (w 0x2ee55a863a815b 0x3062077c4d31125 0x35446724117839a 0xe142db8584825f)) (q (w 0x13ac1e88a0e826b 0x5060a584e908ce 0x1b0c15d846b0bdd 0x2a3439787310c82) (w 0x9bc11985c50b56 0x2f2c1d9804f003a 0x32844998c13051e 0x32743a387690e36))))))) (q (q (q (q (q (q (w 0x53e28d8b7b080a 0x10920fac3870d75 0xe8c70c425f89ae 0xaee6dd8bda84ff) (w 0xbae1a1836b1ac5 0x137a178cbcf0079 0x2f2a1a6c8930a1a 0x24da1a7cb7306de)) (q (w 0x14421a8c4f109e6 0x140c01e40ef81de 0x146421f850d0e76 0x85c1c8854701de) (w 0x6dc3cc814b0962 0x49c04e836706ca 0x6e43d187950012 0x36432040ef88ce))) (q (q (w 0x85c04683031976 0x24246cd87990206 0x1e743ca836506ce 0x14ec20f84670f46) (w 0x353c65086a71266 0x245437b86e301de 0x353c3b4871b0ed6 0x330453c408d897a)) (q (w 0x134c21d82910f52 0x10a4213828d07ae 0x23404982190726 0x328437189151266) (w 0x6d4515408d8ed6 0x12b425489071876 0x1e4429d808d0966 0x119c0dc84bd1a9e)))) (q (q (q (w 0xd1c15a408d883e 0xd3c5b98a350422 0x136404980670486 0x1b8c449842707a2) (w 0x3622033c0490ed6 0x10ec03340939c56 0x1e8c3ce83911426 0xd9c3cc83651b36)) (q (w 0x353c04c81670372 0x19e3c884bd00d6 0x59c6c4849b1c55 0x119c03384a901b3) (w 0x353c0dc84bd0f22 0xdbc26c8c9e80cf 0x32843718d750852 0x2c72077c2bf0ed6))) (q (q (w 0xf441eb87a90a46 0xf43b586e30852 0x5940db807b01de 0xe441d487970196) (w 0x1e640338c3b0962 0x1e541b283671b36 0x353c3c887a30f3a 0x2343d384670372)) (q (w 0x28242868e1280cf 0xa743d58d310f52 0x1e743ca8ca11aea 0x328c01e408d8f46) (w 0x1dac371808c81df 0x32c34981b700f6 0x2366a781b90f2e 0x23404e8c3b036d))))) (q (q (q (q (w 0x353c0dc83670f32 0xdbe0358198811b 0x1eaa046c1b9011a 0x18ec2d185ad1a12) (w 0x1bdc27083d70f52 0x52c63b876b0e72 0xafc5e4408d811a 0x295c31a803d0c02)) (q (w 0x1ce468485a30316 0x1254483437d98ee 0x17641c785730932 0xe1e55085db0c6a) (w 0x168c2d68cef0f51 0x1eac154894b070e 0x107c3cc87a506fa 0xd7461e87690e5a))) (q (q (w 0x2346a7836706be 0x1e4403383651b36 0x284a033c4bd1a9e 0x2362288de100e6) (w 0xe441d186b10f4d 0x12a406c8c3a86fb 0xc1428c837d0962 0xd941b3879908ea)) (q (w 0xe3c1cc8dc2860b 0x2dbc3cb438791b2 0x2edc509806b1876 0x1ea21dac0a11b86) (w 0x1e9c293851b0b32 0xf41d1837d0856 0x238446f87a886fb 0x103e58c87a71396)))) (q (q (q (w 0x149c1f98c3b0e29 0xdf421c840f0a42 0x315c70b855b0b46 0x10ec22b87ab053a) (w 0x1e941c38305076a 0x1ce465089330f32 0xd9c3b4871b18ee 0xf2046c0a1011a)) (q (w 0x2346cd430593a6 0x1e44033879f06ca 0x19e0dc84bd1a9e 0x1e5a046c3711ae9) (w 0x13a40db847d013a 0x360c04943719876 0x19c3d0816906e2 0x6e425e8d4f0f22))) (q (q (w 0xdc64ac803c8127 0xf21becd590fa9 0x184401e43b58bfe 0x10ae3a48cb2881f) (w 0xcb2192cbbd0649 0xf21a5c34b0572 0x2bbc0b1446b9226 0x175419d416392da)) (q (w 0x219224dc551086e 0xf225fc8871b7a 0x6ec64b450d97be 0x32aa288c83511d6) (w 0x74c0094529812a 0xafc1438a3e8b17 0x11ec01e45979b9a 0xb6e2f082da88f7)))))) (q (q (q (q (q (w 0xf22ccc5fb0079 0x17f401e45ab8bf2 0x148e291803c8b77 0xf22e2c5e10c31) (w 0x178429045f991fa 0x17ce2f9803c8a43 0xf22fbc5f70079 0x178416c45f18be2)) (q (w 0x120e2f0848285b3 0xf22fdc60b0079 0x11d401e45fd8c1e 0x1206240803c88eb) (w 0xb7223fc47f0079 0x178416b42dd8bc2 0xb46168803c85af 0x149a2ffc5e10eb5))) (q (q (w 0x17844d845278bc2 0x183e52b803c8c17 0xf2308c5e11521 0x127c01e46078c0e) (w 0x18663f7803c893f 0xf232dcc090079 0x17845494663954e 0x1ad658a803c8d27)) (q (w 0xf235dcb410079 0x1784606460d8c1a 0x1bb62f08b2e8dcf 0x29f237cc5e1151d) (w 0x2df401e47018bc2 0x1cce5c7803c8e23 0xf23acc5e11815 0x268401e475b96ae)))) (q (q (q (w 0x1e464ad803c8f1b 0xf23cac9930079 0x30b401e47a3927e 0x1f1e615803c8f4b) (w 0xf23f7cbe30079 0x17842df4809955a 0x208e60d803c8b7f 0xf239dc73b0079)) (q (w 0x318c01e483798ca 0x2156569803c908b 0xf2431c8c90079 0x293401e4873955e) (w 0x21fe65a803c90eb 0x3202205c40b0079 0x178461148858bc2 0x22a62f08d6e9113))) (q (q (w 0xf2464ca5b0079 0x122c01e48df9b1a 0x23f6586803c8917 0x195a2f1c5e30079) (w 0x178431f46578bc2 0x225e2f088968c7f 0xf2282c5e10a09 0x21a401e45678ace)) (q (w 0x241e6a5803c90d3 0xf20d9c1b30079 0x178426648b39166 0x244e2f08bea899b) (w 0xf249fca550079 0x35dc01e4947928e 0x17d62fa803c92b3 0x35524adc5e11b7d))))) (q (q (q (q (w 0x17845ac496d8bc2 0x11e623c803c9327 0x33da4d0c5e11bb9 0x294c01e49b18bc2) (w 0x26fe6fd803c9373 0xf24e9cb5b0079 0x2fec01e4a079c22 0x284e612803c9413)) (q (w 0xf2169c2d30079 0x15c401e41ad835a 0x10be217803c8ae3 0xf2071c0e30079) (w 0x326c01e43cb8796 0x27e64fc803c9457 0xf2526cdd70079 0x17840754a539722))) (q (q (w 0x17862f08be481d7 0x238201ece250079 0x1c940fc856b04d2 0x173c20683b90d92) (w 0x20344b989271c2e 0x9a614e8877108e 0xd1c194826306e5 0xc3418582ff0c8e)) (q (w 0x20d2194c6550d82 0x76c0ca48eb91d6 0x15362a6891094ab 0x308252bc45b0992) (w 0x16dc6034a5b8a36 0x82e105863b0c72 0x29763b4851b18f9 0x163a53cc84f10a2)))) (q (q (q (w 0x1da439689ed1896 0x20a44f6882a94fb 0x20cc1838830951f 0x1f7c4aa8bf09523) (w 0xbb45e44a938fba 0x328432a82b91992 0x36c0c2819885db 0x2a9e2ae8c12830b)) (q (w 0x2ab62e68ddf0b95 0x20cc4188d451021 0x2ad62238c92955f 0x19a01cc5bd0071) (w 0x1d34304406783a2 0x2b5e220874095a7 0x1f3a586c2bf1b25 0x205258ac1bd06ca))) (q (q (w 0x2084250843118d2 0x16dc20b84131626 0x206c57784b30c76 0x16dc61c8820965f) (w 0x177c4104b418686 0x230c61c8c970876 0xd0c5a086350c4a 0x206c57784b3165e)) (q (w 0x205c27a88c08bbf 0x1e640e484b30bbe 0x23020e4c7b70992 0x2e9c21b4b2f8966) (w 0x112c40a87790746 0x1e625a0c43b18d2 0x208438088b7063a 0x205c41788c31682))))))))) (q (q (q (q (q (q (q (q (w 0x12cc40d8b2f09ea 0x2c540e488250f6e 0x22dc0c5482f8f6e 0xbaa597c81b162b) (w 0x22ec61c87390c02 0x2cbc380882118ee 0x2094417881d039a 0x7263db84b30392)) (q (w 0x30e4175c7011041 0x2cbe4088349105f 0x297418a82931519 0x38a440e8c0f0632) (w 0x20443f385c10b6e 0x2cbc290881f07fe 0x20525a0cc4f039a 0x52c48a892313ba))) (q (q (w 0x2e2435686bf102e 0x2d04410829d18d6 0x73459784c90f32 0x20443db83490966) (w 0x1aba597c1c9189e 0x2cd440b891502aa 0xf441f4882113ba 0x167c495890b102a)) (q (w 0xd8413a86251916 0x12cc39f863b0c6a 0xd240e6882f0b66 0x72459788110f6e) (w 0x206c5778b148393 0x359a0e4c1c906c3 0x31a4410482f870a 0x2e6407f4b15902a)))) (q (q (q (w 0x105406f838f099a 0x5cc40d8199032e 0x2d7c1ad84930392 0x2b5207fc1c91866) (w 0x206c45b84eb082a 0x3fe07f81c902e6 0x2e9c0b9c13d0181 0x1de403980db033a)) (q (w 0x20844ee8ca5102a 0x230421d8b830e02 0x1dac48a81c71186 0x12cc40d88b70992) (w 0x2b5640b87cf0392 0x20bc0398aff14fd 0x2e62597c35b0716 0x40c26744cd899a))) (q (q (w 0x13340cb814b12ea 0x3fc1ad8ba11326 0x206c1c787990382 0x126430581c9165e) (w 0x7060e4835b0c72 0x206c0e08b2f15dd 0x106c53f41c18392 0x2bbc260863b15fe)) (q (w 0x81c03b44cd86b6 0x20bc31c860b05f2 0x206c1ad81c1099a 0x1f3c07f8ad50392) (w 0x2c0428c888480ef 0xd1c32686cd0912 0x171c40e881506e6 0x206441088bb13ba))))) (q (q (q (q (w 0x1ae440888130fce 0x23042038c770e06 0xc6c18b83b70966 0xdca07fc8250c3e) (w 0x111c55a86cd1316 0x17940a088168383 0xd1c5b9832b02be 0x4d445b41418492)) (q (w 0x205403d81030e2a 0x13ec21f88f10cf6 0x1a0432686fd0d9a 0x20844d3881f0282) (w 0xc6c30086030382 0x2064311818b062e 0x61c40d88130fce 0x1ae441288110392))) (q (q (w 0x1d243b586790eaa 0x1cb465086550ece 0x2304203843b0ed2 0x31dc38184b30eae) (w 0x259a09ac7cf038e 0x122429d8b011216 0x193439186cd1512 0x204c3f388190cfa)) (q (w 0x170463b87550966 0xd1c4e783728283 0xc5c18d80ff0282 0x4d42ad83b70c3e) (w 0x1d5c460843b080e 0x31dc35c8703038e 0x20443e784b3104a 0x176c410407780ee)))) (q (q (q (w 0x12cc461843b18d2 0x281c5a4845c81ff 0x20dc23d84111416 0x7443cc4135920e) (w 0x30403581188283 0x36cc3f441c1836e 0x2e404c809d0266 0xbe608d81b68173)) (q (w 0x278c0a340b98172 0x2e40b381910232 0x46409f40b99036 0x2e605c8d89027f) (w 0x704035818f027d 0x1fa205cc0b90182 0x26404e81191a2e 0x34945c640b98172))) (q (q (w 0xec01f81331a32 0x6e459881198172 0x4fc0e687b6827f 0x74c3bc413f8282) (w 0x9e44b4413f827e 0x1dc41a18d048283 0xbec5d58a37160a 0x16e432d863b0412)) (q (w 0x63e4df8ca10d82 0x24e460982fd0bd5 0x1d2438c88311066 0x52c27641c18ece) (w 0x70415f8c490bda 0x1d243008bab0822 0x15e453b855b0ece 0x33ec13a8527133e)))))) (q (q (q (q (q (w 0x38f42dc863b0686 0x17645878209031e 0x7062dc863b04f2 0x5060e0814117dd) (w 0xcac22ec3111a55 0x328415f84cd8caa 0x7045f783590686 0xd6417d8ac5031e)) (q (w 0x12a2276c1c117de 0x15244d3838f092a 0x1764276859b0bc2 0x9e413a81411542) (w 0x63c0e0870117de 0x1f220a0c5b90412 0x1ec498418f839a 0x63e188818e8383))) (q (q (w 0x63a104c1d31a05 0x1ee20c7cbef06be 0x272463a44ed839a 0x149c15f8c4912be) (w 0x328432a84ed137e 0xd7c67d83430282 0x16e431d818f06b2 0x8061008ae2831f)) (q (w 0x15e641c89cb1101 0x18222e3c0831261 0x19343a687271b72 0x1766185830d0d02) (w 0x9842e0882d0fd6 0x17963b387490e32 0x7a42ec82fd1bd5 0xd6431b86010bd6)))) (q (q (q (w 0x16e413085c10bca 0xd663b387490e32 0x16e41ac8afd1271 0xd6629381810c36) (w 0x17962dc8afd1589 0x17941ac8afd1061 0x31221acc5b905f6 0x32fc3e085e58692)) (q (w 0x267c4e685d88bdb 0x5540f3824310b2 0xd244de832b0622 0xafc29382610b82) (w 0x1d2438c8ca10caa 0x2c141ac85ed0ece 0x146c3e1460b8282 0x9d44cf83110bb2))) (q (q (w 0x182c3d987bf17de 0x1d9c38c87490bda 0x9842e0852706b2 0x2fb21acc141160a) (w 0x17b664b8cf10522 0x1464305c9a50bd5 0x117233ec7670e92 0x9d4195867d133e)) (q (w 0xafc5f7834319f6 0x19541ac85b9063e 0x33ec4ad42759942 0x9d456242018402) (w 0xbec1ac820115fa 0x363c2f642018b72 0x50417d86530622 0x176c21d8b05031e))))) (q (q (q (q (w 0x8044df85b912d2 0x50413c863a8283 0x5062dc892f0b72 0x204440b888d0f9d) (w 0xa9c03880c8831f 0x9d60e280128403 0x83c10b8ac90fb9 0xd662cb850e8657)) (q (w 0x24a22ec367027d 0xa6414645ed83a2 0x68464786470422 0xa665358c6a8423) (w 0x159e3c685671089 0x159c1b885f50f8d 0x25e421d88bc8beb 0x13a40a585231416))) (q (q (w 0x1d042208b948cfb 0xea440a852507d2 0x4fc25889e50722 0xf442fa847b1036) (w 0x1bf63d284b3120e 0xfa440a89dd1729 0x12cc483881b07de 0x69433987030f4a)) (q (w 0x40c09f81270f9e 0x11ec274814b0dfa 0x29a44ee88208e4f 0x25e4589882f102a) (w 0x10ec39385250cfa 0x6943398703117a 0x40c08f81270f9e 0xf43d284b30dfa)))) (q (q (q (w 0x13a40a585f5027e 0x2b5c410467d88f6 0x20541d585490bae 0x226c1c78b1307c6) (w 0xe441df84b30932 0x39c25889f90b76 0x18c33e87e901c2 0x4fc48384e907a2)) (q (w 0xefe2fa847b1036 0x20522ddc5ad0c1d 0x17d61c5881b1af2 0x20842db8a690e01) (w 0x10ec29085f50882 0x17d609f84b31186 0x10ec33ecb750e01 0x4fc63488211186))) (q (q (w 0x2a541c746fd8966 0x148437e86fb090a 0x61c40d88131032 0x208446084070392) (w 0x12cc09f88c318d2 0x8d417386b28dfb 0x3424635838d04e2 0x25cc38686c10882)) (q (w 0x2052359c9dd0e0e 0x259c28d86fd1482 0x13441b0838b103e 0x17a428c8a210a32) (w 0x206437d84910912 0x7241ff81871026 0x12cc46084d106c2 0x12463b38749027e))))))) (q (q (q (q (q (q (w 0x1244223867d1041 0x4fc25988c30876 0x52c6ac449186c2 0x76c08c80768cfb) (w 0x1de1b0882f0392 0x1dc3bc844b05d5 0xd8409f84b31186 0x1d242698b248233)) (q (w 0x1d9c5bd844909e2 0x20644b388c31182 0xbae40f813f1026 0x21c28b86dd17b9) (w 0x14ec52088150886 0x4fc2908c4f05d6 0x10ec5b1882085d7 0x1afc48a851713ea))) (q (q (w 0x2e341a1829b06e6 0x16cc583873f0c76 0xffc1c582eb027e 0xaa407f42eb8c36) (w 0x16dc31d835d171a 0x4fc2208821160a 0x2dea07fc3610392 0x207c62785f512ce)) (q (w 0x11261b083d107ca 0x16cc40f8c4f14b9 0x199420e881d0b46 0x10ec07f88150892) (w 0x12cc175877900e6 0x72424888170232 0x4fc25988c306c2 0x1f9c40c86b281ff)))) (q (q (q (w 0x163208cc31f027e 0x32743948b0109a6 0x4fc2ef88171182 0x259c40f85a30c02) (w 0x29b408c88150cca 0xe141c587fb1042 0x104c25981871036 0xd6c31d85b3082e)) (q (w 0x4661b081c901fe 0x230c22580770ef1 0xd6c3fd88210232 0x206c09f84b301fe) (w 0xd841c583850392 0x3fe17782d680ef 0x1d9a08cc13f1629 0xd1c65941c98e92))) (q (q (w 0xbae4a18c9c85af 0x18fa1b0c29d11c1 0xa942e644498256 0xa7c2e344918896) (w 0x2fe404d86da8b8f 0x2cc5b58dce8bbf 0x376c18c88c7062a 0x1ec239857d1942)) (q (w 0x17c3e587d30fb2 0x24b43b981d30536 0x2cc4b688628167 0x40c25184a70252) (w 0x39405887e50d9e 0x22a431540b38056 0x4a418e87e50c86 0x2cc01584a30d9e))))) (q (q (q (q (w 0x156c34d45f581ca 0x2d5458c820f0fc2 0x17d4290463f936e 0x4a418e87e50c7e) (w 0x1b3c02f86650876 0x1dcc14d80b30056 0x1f94431807b01ca 0x23642518129063a)) (q (w 0x1e4a059cb1b0872 0x128c24a81210c56 0x17d646c8d008253 0x24b40fa88db0af9) (w 0x18fe431853e83eb 0x7d45c088d904fe 0x1e143f24643925a 0x18fc13f83c7128e))) (q (q (w 0xe3c2418643118e 0x4846a783e707e2 0x1b3c09481f50fc2 0x129c07284a31702) (w 0x2364219463f925a 0x18fc05944338136 0x2e0425386cf0252 0x2ce49680e50946)) (q (w 0x2cc09081031c4d 0x57c37941298872 0x1e043bd8c510c7f 0xf4400983f106c6) (w 0x1b76041896a8c87 0x28aa321c4670c86 0x1bce29d89a107b2 0x2e040948bf90c85)))) (q (q (q (w 0x40c07280b30946 0x18fe31f88aa8c87 0x10dc46c84571c59 0xfcc1f386430136) (w 0x25aa04dc92d0252 0x11cc46c83e798f6 0xd8c3f6863f0fee 0x190c04d8797037e)) (q (w 0x2e04090812907a2 0x39423381030946 0x65204dc92d0166 0x3142059c05900c6) (w 0x310421c41298276 0x10ce4968432837f 0xdca31fc1db19c1 0x129c04d464393b6))) (q (q (w 0x1e1c6a287888137 0xa7c66246fd8ef2 0x267c4e98580853f 0x7fc1c78041079e) (w 0x7bc0fd81f303fa 0x9fc6808b45025a 0x26c07288d91bda 0x24b423a84a70946)) (q (w 0x16042168d7a879f 0x7cc43685a113fa 0x10b649681ef03f6 0x21843b181c5053d) (w 0x2af214fc7d70f02 0x6a44b086771016 0x71449887868b03 0x160603d8581027e)))))) (q (q (q (q (q (w 0x1f9410b855d0d35 0x16043e787dd0fc2 0x10ec2d189db00f6 0x7d402e84310b3e) (w 0x10b623a842d07e6 0x167a218c5231351 0x22bc1f983c916ce 0x10b449680a7129a)) (q (w 0xf3c23a80e50206 0x128c253811f0862 0xf1c4a3442d8136 0xfcc2cf8417071e) (w 0x11d4053894d115e 0x129c251842d125a 0x2282053c11f079e 0x19ec3f683410296))) (q (q (w 0x166c2cc86330b46 0x1fdc00982750e16 0x1b3c0f781f30e2e 0x10e421b83f3132a) (w 0x394081811f014e 0x24b41e78475094e 0xc9433d829e814f 0x2a14fc313039e)) (q (w 0x2154157824117a2 0xc4e4968305053e 0xabc1208d6d0c6d 0xc4c14f85f10b2a) (w 0x941e78103128e 0x265421c803105e2 0xac6f0838f078e 0x4b44688475094e)))) (q (q (q (w 0x128c072809b014e 0x269c2324025925a 0x26c404d812d11a2 0x129c012861101ca) (w 0x11944a640a78946 0x26c4053811f134e 0x129c012861101ca 0x25ec2e440a78946)) (q (w 0x168c2ae873900f6 0x166c39b8c7712d6 0x7cc4d38b1f0e16 0x7f40ff87db18b6) (w 0x47c63686cf03f6 0x184407289b10206 0x90625184a7004a 0x26c1208b1f0315))) (q (q (w 0x128c25380250c22 0x353c08f86da804b 0x1382012c0e5004a 0x2c8401242418dee) (w 0x2662012c4a7014e 0x7cc2d040a78a6a 0xfbc01580a703de 0x129c07280251332)) (q (w 0x1b3c36d81a8804b 0x394081807b0056 0x1b642e38012814f 0xa7e36787e90e16) (w 0x1dac33c80a70871 0x27a43f242af894e 0x1f744ce8c570627 0x1dcc3f088c7186e))))) (q (q (q (q (w 0x2c04273878e864b 0x1bf428d8aa70ab6 0x1d9c38c85c70f12 0x7140d443cf842e) (w 0x1b72216c78b1c62 0x25aa0e2c787038a 0xf3c09f84319406 0x19e4192842d038a)) (q (w 0x62463b876b0e72 0x15f415780070866 0x128c04d84670206 0x11ec2908473094e) (w 0x10c2157c92d004a 0x10b408f83cf039e 0x119c081829f038a 0x1dac33c84a301ca))) (q (q (w 0xabc1f88b7f136e 0x11ec04d80250a42 0x10dc13a8c40838b 0x40c0e28995043a) (w 0xfc423984a701ca 0x10da0e2c92d055e 0x23643b58679014e 0xfc423984a7038a)) (q (w 0x201a053c92d055e 0x25544c78b010c02 0x29c36787dd0056 0xfc41c78b7f136e) (w 0x11cc29082af07c6 0x94072846708f6 0x1e8c68940a7925a 0x85c18141c58a4a)))) (q (q (q (w 0x1a9c08181c50566 0x943e787dd1942 0x18b43f241c58136 0x3514553855b043b) (w 0x1f840e289b1042e 0x1c643ef84a301ca 0x26c3e787dd0ece 0x8720e2c025014e)) (q (w 0x2c046a2855b0c3e 0x1f7c23389b112aa 0x1b3a10ec7670e32 0x11d40fa899511a2) (w 0x3943ee81c5043a 0x29c01284a70946 0x716496809b0f9e 0x2dfc66983d91355))) (q (q (w 0x129c2518e190a76 0xb84193869c843b 0x136c18180d506a2 0x2dec37b86a709c2) (w 0x2c6428c876b1942 0x83c1e883ad078e 0x119c37988a31356 0x14ec3eb87d30fb2)) (q (w 0x371c146429f88ea 0xd0c1a042af841e 0x155c2ad8c56864b 0xa7c03d8c37055e) (w 0x265446c87e1043a 0x1f3c053810308ea 0x10ec01287df0136 0x71425384a31c32)))))))) (q (q (q (q (q (q (q (w 0x2ca4442421d925a 0x24b41c585210dda 0xa7c2e88634853f 0x18444d885210aa2) (w 0x3940e28e19043a 0x29c01284a70946 0xc40c48228838b 0x87601285210136)) (q (w 0x8a60dc80b30c79 0xa7e628863f1431 0x2cc157c0550871 0x165c5eb40b3832a) (w 0x311c4b181ab09ba 0xa7c0dc813f0166 0x6ae02d89f68167 0x1dac33c86f70166))) (q (q (w 0x119c0818007025a 0x184424b80e5038a 0x26c05384a3094e 0x1d9c15f86908167) (w 0x1d4c36c87ed0a36 0xfec51d87e9053f 0xe2c07284670166 0x29c25184a70c22)) (q (w 0x94290821d136e 0x40c0df40b38136 0x18441c583fb038a 0x9405384a3094e) (w 0x6fc51d86da837f 0x18441c580e507f6 0x9405384a3094e 0xd0c22b8d04837f)))) (q (q (q (w 0x201c31c8803109a 0x36b420f8c770d72 0xe2c24b80b3037e 0x26c07286111362) (w 0x9405384a70946 0x1df454b8df28167 0x1245018083011e 0xd6c0cd41bf863e)) (q (w 0x1ec0df88a300b2 0x32844ba896b0d4e 0x40c0b7863f02de 0x26c003812d038a) (w 0x6fa02cc0b301ca 0x32844ba896b0d4e 0x6fe49685f48337 0x14ec51583c90291))) (q (q (w 0x17dc19241499c32 0x1740c489db1bd2 0x1c0ef814900f6 0x66c0d5847503ea) (w 0x128c0818059037e 0x129c0598475038a 0x39404d8007025a 0x89419d855680b3)) (q (w 0x80c0cd8e190c1a 0x7d40038101037e 0x2de4157410188ea 0x5bc1ad819900de) (w 0x1bc46c87b480df 0x16409b81390202 0x71425384a30206 0x1c09680b308ea))))) (q (q (q (q (w 0x16649680e50136 0x4a2037c10307cd 0x1bc496847511b2 0x714053810300b2) (w 0x2fe202cc4a70166 0x164059847511b2 0x1662538b1b125a 0x26e13a811f039d)) (q (w 0x26c4b5807b11c9 0x29c25380e50206 0x9602c81c5004a 0x23640e284a700dd) (w 0x24b40598475004a 0x2364253843680b3 0x24b40598475004a 0x9401585de804b))) (q (q (w 0xa7a012c05901ca 0xd9c01240599352 0x3944f88c3a80df 0x26e012812700de) (w 0x62c072896d12b1 0x62a053c06f0a4a 0x14842f88a2b1786 0x29c29d827f0312)) (q (w 0x28c251812700de 0xfc41f980250136 0x1642cc409b8136 0x1660f987e906ca) (w 0x26e012811b0135 0x10e2053c24d0d2d 0x9404d84a7036a 0x129426188d2804b)))) (q (q (q (w 0x94254409b925a 0x4062bd89108167 0x4a6575892d04e5 0x2352096c92d071d) (w 0x24b445b4137925a 0x66e49688ec8293 0x233a0d5c92d1435 0x24b400841b5925a)) (q (w 0x3e496800e8023 0x29da005c92d0015 0x24b459441bf925a 0x73e4968b48838b) (w 0x132a0efc92d0d69 0x24b438841f5925a 0x8764968aa28407 0x1c52112c92d0ce1))) (q (q (w 0x24b43b64273925a 0x9fe496879484eb 0x265214fc92d11e5 0x24b44f142af925a) (w 0xcee49687cc864b 0x368a1c7c92d0a65 0x24b460243ad925a 0x6ce49681b2878f)) (q (w 0x331a1e4c92d146d 0x24b446c43cf925a 0xf9e4968b2687b3 0x2912216c92d1ba1) (w 0x24b46f64431925a 0x11964968c288867 0x35e2251c92d0c51 0x24b46f144a5925a)))))) (q (q (q (q (q (w 0x136e496889c8997 0x1fea26ec92d13a5 0x24b40d64533925a 0x14d6496875e835b) (w 0x2cf21e5c92d0795 0x24b45cd4557925a 0xac649682b08af7 0x17822bec92d16a5)) (q (w 0x24b41c34581925a 0x1656496893a870f 0x380209ac92d0269 0xd8c4094597925a) (w 0xa344b583010b37 0xa746e388f5104e 0x171e6dd89e68b43 0xa6c3be8dab1076))) (q (q (w 0x168c1bb83750522 0x29242bd45c99086 0x20fc3ce84c90396 0xc44498830f108e) (w 0x210c2d181410b92 0x16246da8dd30b42 0xddc1268b7a8397 0x35c22d0c82706f6)) (q (w 0x1f4a2e4ca67004a 0x1b8c4f385d186ca 0xddc1ba876b0b42 0x20c0e545e19076) (w 0x175c22b877d17f2 0x12742e441cb8fa6 0x72a2facb430baf 0x1ca46e985a30ade)))) (q (q (q (w 0x72e2c485e1193a 0x72c2f0c311108d 0xf2a0e5c5a106ca 0x26b2306c52315d6) (w 0x38ba314c37906f6 0x18a2316c37906ee 0xdd42e341c98392 0x38840e745c786ee)) (q (w 0x72c42083a30b92 0x18ce2e3883a8c53 0x2fda2e8c5d10c52 0x21042e885230282) (w 0x72c42085ad0396 0x73c5a186f88397 0x72a314c5c90b5a 0x174441341cb8392))) (q (q (w 0x72441341cb8396 0x20fc10b8e088393 0x72e1bd83750396 0x17461bd83750d61) (w 0x1724264830f0f39 0x1c6441d85d1107e 0xd943e987670b8e 0x21fc41f45c78bc2)) (q (w 0x18fe11082f08bc3 0xddc1ba8bf30ed1 0x1a760e588430ce3 0x355a0e4c5c70391) (w 0x17442f046b58a46 0x72417d87670e32 0x17862e385a11082 0x1b3e291876f0311))))) (q (q (q (q (w 0x1b3c41f8dc10ba1 0x16840e488410bc2 0x20ec2e381cb05f6 0x1ccc25241cb8d3a) (w 0x22fa2f0c5230b92 0x1bdc316883d08f6 0x178441f85d10e3a 0x1f4c2d081c91082)) (q (w 0x209c34e883b0396 0x18b20e4c2fb0b8e 0x19c441d41cb85d6 0x104e209812c85d7) (w 0x211a2cdc1c90b35 0x1c6c1a18a4701de 0xdec1ba87691872 0x204c1b387d3038e))) (q (q (w 0x1ad442045c78392 0x20fc2cd82eb0b42 0x253a175c8430b8e 0x2543fc45c788f6) (w 0x71c1bb83750296 0x171c41d88450fa6 0xfa40e7437591be 0xdde48382eb140e)) (q (w 0x10543be83c70185 0x1e443ae80290822 0x12c441d83f906e2 0x4ac1ce85250966) (w 0x204c01e89490f4a 0xbac3e983750392 0x11ec274814b120e 0x10445c9403d86ee)))) (q (q (q (w 0x1d841fc84b11626 0x1adc509812511fa 0x204c4838377007a 0xdd423d82eb0392) (w 0xf60e4881306ce 0x30e0e483671025 0x1272175c3670fa5 0xdd62fd886315ca)) (q (w 0x72440981cb05d5 0x20f42cd88270397 0x166c2d0403d807a 0xdec0d88c9c85d7) (w 0xc220d8c03d06f2 0xf403d89990a9e 0x69a01ec1c91026 0x19e4159803d14ea))) (q (q (w 0x1f4c0e385010362 0x72c41e83ef0186 0x275c0a58974807b 0x71c01e810300de) (w 0x72440980c30fa6 0x20f46ab81cb107a 0x1f4c31988270396 0x72440983630186)) (q (w 0xf41758840807b 0xe6c1f2812c807b 0x30e0ae81a680df 0x41461841b18116) (w 0xf242ed41c9807a 0x8c13c82ac8397 0xcc1c481aa8047 0xdde239812c85d7))))))) (q (w 0x4b21bccdd91889 0x181c096437b9762 0x3d623b80f48a9f 0x6922cdc457176d) (w 0x357a2d0c15f123e 0xa5c5464125824a 0x2e3c26f053a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,492781045625923436017268661065435742199822),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(11,24846642993039092099235815724867576661325478240270),(17,4868293348386008226625727820341388),(18,14161666199),(19,136903090692231),(25,14497235079),(27,7637699726526800527495),(28,134154177323165),(30,67),(33,14698561611),(34,1117019163707261062),(35,435805674616520401644369838214),(44,40546200445566456864005416337816993874),(50,936862535705043083),(51,10201292833),(52,66196436616743308373516302),(55,8671010162719537586375),(58,923340190273118349),(59,119309226369078),(60,127008760782983),(70,8782530966338483356782892159221774),(73,10200817688),(77,977394928861765774),(82,1085481323139948679),(83,481941788937347086),(86,269902968788146322503121567778),(87,131955422773392),(88,126456119214201),(89,118761148956823),(92,450658537199434769933775470646),(93,113263322300587),(97,10551947455322220773387),(102,1085482420772519966),(108,65590129388355882400751755),(109,846764701413171340),(113,9003060573691125588082),(117,950359589014364275),(119,16711647346),(120,3166841946426044148030950735705782375495737370),(122,7859114700806605160595),(127,851282596369686643),(128,136905372278937),(139,6107562013),(140,1080977172481114166),(146,1040451924338860179),(148,1085496717980836020),(150,14228750536),(151,16617155269953007911884985071055224838),(153,6715331001493094449206),(154,120410550681714),(155,8892366588004559020166),(157,287),(159,12214255649),(160,16174653495),(162,113811735502881),(164,14564294809),(167,19109863487005265641663498873737625634),(176,122407096840672632358789126),(177,16711778473),(185,537328847096122236276697055372),(190,8080619762471717273746),(191,539798683504857145659517730962),(192,132506923581613),(194,539798683504857145659517665418),(196,1040455772629549190),(197,16644489368),(198,34155844162791870029905949),(199,65893320177534707198853134),(205,112163474841735),(210,1288047087694594070),(211,1288047087694594062),(212,1288047087694561294),(213,7785453852792479875210),(214,8006805772276635861106),(215,120410281820299),(216,10551947481160811274251),(217,8523382169133691535474),(218,9150666051479267770566),(221,1080950782457413665),(223,136905037021384),(224,78621994049584),(225,15975961310915394265102),(226,1121528264315732168),(228,15089589791725851959306),(229,1085497266796888209),(231,132506923507916),(239,136903896277106),(241,80273610948643),(246,91819019944070),(247,94018043199622),(248,98416089710726),(249,124804368777350),(250,136903761952921),(252,14905419600110310195234),(253,92918531571846),(254,95117554827398),(255,99515601338502),(256,72845455256526777952116872),(257,74962256311735308865028210),(258,15638012054),(260,136351656837153),(261,132504574460085),(262,194621209362531),(264,3367566349224661081091790306551469954692210698),(269,10847144912192706764806),(270,112163474890905),(271,8892371075658583056529),(274,113809520967815),(275,1062978718636040331),(276,914317595708055585),(278,5821333838919515698717910599196686),(279,409868250168680467),(285,72543223797119520225738892),(288,1932094273424539674),(296,2271899778879121177442568313651206),(297,10994736881380184383498),(300,1040418382992457758),(302,102266125508746),(303,100948737442090797922213902),(307,1585329197416046624),(308,578521232267633675277685002300273474306088),(309,1080990366688133241),(310,819742553489719320),(313,127007485771918),(314,98968060395688),(319,986400482003206258),(332,508966138500579360),(335,119311173279886),(341,1482931),(343,132505379938511),(344,614091105900292572029103235270),(346,2028404386284037923462673126735878),(349,481935193277063238),(350,16712106089),(354,11289668611578937106450),(355,11289920813158069854226),(356,282270278373146871828672757766),(357,39216647955993635042601702099306913932),(359,1044962121640100023),(360,100617327632498),(361,124257364500594),(362,837769598330101906),(363,4125801216374089959042716460785138797541392418),(364,819754100241612915),(365,837768498751094899),(366,837769598262722675),(372,9150404803113427607606),(373,65289595236594278451986567),(374,517972786523103285),(376,1058472919313989746),(377,9187451442237627744406),(380,720663361889706126),(386,1121525514999611506),(387,517972787932479526),(393,972864388984545310),(402,14564335804),(404,8783244030076981202545581972733975),(405,8338833631706928701470),(411,120410617651387),(413,9150670554528199868616),(421,11585073224685896048666),(422,856755455849084218238610710554),(423,265735470309449754),(424,14315123812294747291714),(428,4243016879569862082582),(432,1360149216785522730),(439,6936696433977169420427),(440,124259512238194),(442,16712081522),(443,120410684883144),(444,69520835506141546326319119),(445,120410215104712),(446,510079052002438738937011978254),(449,14499591248083033849922),(451,954876934147530897),(452,13490135175),(454,508963938403745824),(455,9150670554527864299720),(458,1468216364308684806),(459,1468229558448218118),(462,115462613950599),(470,986404880519848090),(474,124258908258418),(477,13577348635934797389872),(479,120408737988662),(482,1657454962584182832),(483,1085466478256726161),(484,132505379938449),(485,1058472920589369458),(486,128103306305670),(487,9187518994034289942662),(489,2028466290842674116885172300431366),(492,116562259992721),(494,2211005499581924213504224828604426),(495,12175328513094859710474),(496,12175328519691929477130),(499,1085496717511106767),(512,50032946708506),(517,1058472919582457970),(519,16443154546),(521,130306356633800),(529,702641815480746017),(530,1504246261309063182),(531,1504246261309030414),(532,1504245711217672206),(533,573055446647536724749984978595671617896482),(534,1121528814138654798),(535,1058472919515086962),(536,1058470171474780360),(537,116562125267079),(548,981898530502271091),(553,1085494517682217105),(554,1040445326866129038),(557,1121528264047124633),(558,10670751777),(559,941365585442832528),(560,1657391190910009447),(561,8892141388778314014750),(562,98967590600871),(565,136903291977842),(567,111838108835827811588194388),(568,1522279351851835410),(570,14295916658),(572,120410818887794),(573,14698569842),(575,14161174642),(576,120410684416114),(577,981901281160478835),(579,247615513354708236595070492701),(581,124257096065138),(583,113259898847287),(584,202317723697169),(589,614088083290492036487918715022),(590,16711885004),(591,117108525703282),(593,136904768585927),(594,1040455772965298358),(606,10201727009),(607,74962034874184199735730190),(613,136905372590284),(614,1072131036055869354087543136306),(615,1117009269914534038),(621,1067469673812541582),(622,1121495274805854322),(623,1558296054712582170),(624,1558295504352788506),(627,136904768684149),(630,102265050841121),(631,120410617364555),(635,15052993575241854238749),(636,3948013102772724670478),(638,34760307072599182939512861),(639,1585333594590093344),(640,3506207),(641,57491443542417847953778846112267059206),(642,71032472508611135775236211),(643,43432857034774),(645,1085481322938507406),(646,1035941174060408946),(647,17044175241230),(648,8855274911783164182576),(649,193520221224992),(650,193520221159456),(651,193519952724000),(654,194620672491619),(655,194621209395299),(656,15705333875),(657,129208120270962),(658,15705358563),(659,15436898419),(660,43432857034778),(665,132505379864764),(666,8892389113699881304244),(667,1058470170803470504),(668,136905372664015),(670,409871000759697439),(671,1117024664419754118),(678,1121523315305275545),(679,124258505785458),(681,270233571908861969),(683,1040455772629549224),(689,14698102931),(691,1017933924792713330),(692,13282160193960348811304),(693,13282196222757367775272),(694,13282196226605859799080),(696,8892371094353166696562),(700,747790745615525802462866235440),(701,9187564043223227007144),(702,1040445324047597713),(703,16175161405),(704,1117025214511390835),(705,1080992019109970070),(706,9150670557827942711496),(707,74962256293718157952106630),(709,657604719695413281),(714,48362825755862776908226697),(715,7526992244335807979656),(716,134155586650226),(717,132505043869831),(720,27505276271257128777539606),(724,32947139713123221101887532),(725,134155586912370),(728,1085496716772851885),(730,15772434605),(733,136905372819570),(735,74962256307208068395270259),(738,1117027411990839411),(739,490934144315301922),(740,15503917263),(745,1121528809910419486),(747,136904701501644),(748,503677388429974213412066381604505008832546),(751,7637663695530825400353),(753,14295646322),(754,517946396431851546),(755,109412029908191688335450154),(758,1245217),(760,134705409843314),(761,134705409581170),(762,136905372786895),(763,124808731189362),(764,842271545871089778),(765,16712114290),(766,16443416690),(767,1062974317032202355),(771,15168348274),(772,112443752355270242096021554),(773,1666461612217483314),(774,8892389116448593272946),(775,16712040562),(776,981903480251269235),(780,124259109585010),(784,132506923581626),(787,9187577553474769535182),(788,1085496718316396659),(798,10604478497),(799,8671010155020405497970),(800,14351864145614343323654),(801,1441283831818059808),(802,14499438098204019736582),(803,14315123789751604543522),(804,14942159955973048975366),(805,15089733908562725388294),(806,15089887040847405711394),(807,3449143),(808,508966136822857760),(809,6174670880),(810,3547451),(811,119856365101171),(812,65289410557456870878118033),(813,15839436914),(814,3186959),(815,3318031),(817,1062978720179503218),(818,127007553347786),(820,113260301500449),(822,5821299172063615574813113483239450),(823,3514653),(825,3383583),(828,3514655),(829,409860003831472150),(830,5718887023599782453262),(831,14647165183078376472610),(832,14794739135668052885538),(833,3187043),(834,3187015),(835,8043600130098720235574),(836,50180425894264476946820392258879422498),(838,11031603344631304355874),(840,1896078671618916402),(841,1040451375187173491),(843,56628540162062),(845,4169432579003291844622),(849,409871548636438542),(850,1292563332980850710),(851,3547447),(852,3383611),(853,126454441230369),(854,2213875027614258954266),(855,15790683175510759129103),(856,1612345298024710199),(857,279804675270969081088132251676),(858,8671010166567828144242),(861,118759537926258),(864,3547457),(865,14647165200672710262850),(866,1193225992035504769351963476334033625973735442),(867,3318091),(868,14942313105852063088706),(869,80273610948709),(870,15052993570294320398402),(873,1837511533753065478),(874,3187019),(875,130869909619354619324129297),(876,1035908187906162790),(877,711649014735487009),(880,3481935),(881,3514703),(883,1121523315439640691),(887,297135835857880420980431011864),(888,123615100291544634567647238),(890,65287528696793287098974222),(891,3514715),(892,136355281313907),(893,247616118703174372530829410332),(896,136355616759923),(898,6174736409),(900,4169432585602509176864),(901,1080944184179867760),(903,702641815480746012),(908,3449191),(909,3481959),(916,3416427),(917,1058472916629209118),(918,3481963),(923,1116972981198831736),(925,8338874179505261527154),(926,1998909),(927,1933493),(930,128657559011467),(931,3416435),(932,3449203),(933,175937698529312),(937,1053922586415644778),(939,193519952723999),(940,1121516167875862643),(941,120407060537458),(946,1049465170840576134),(947,420),(948,424),(949,428),(952,10470162465),(955,4169450593402606714912),(962,66528037437472),(969,136350046289950),(971,684627416971264024),(977,136904365719666),(982,123314123359377918959812633),(986,62871780292669494613074056),(990,119857237147681),(1009,9003069568795484455112),(1012,819735405792378934),(1014,837749804301860922),(1015,136905036890226),(1017,927821796849270862),(1019,981864992377716826),(1023,8634116677870720508108),(1027,134156526633164),(1028,124256962101362),(1031,1085494517749620880),(1041,16712007794),(1047,136354006147224),(1058,14698102898),(1062,136905372663886),(1066,124257364779122),(1069,127007687565335),(1073,16711876722),(1076,1053962723623813234),(1078,1085496712611577990),(1080,1080980472493310064),(1081,124257096343666),(1082,1121520564311597170),(1084,7637672709877644050571),(1087,1121525515335155826),(1090,9150666051479267827827),(1092,1117027409843110003),(1094,409860003831472142),(1095,118761148637319),(1096,1639370194860736556),(1097,1504246261309063238),(1098,1504264403250921542),(1099,69521278336081311319507059),(1100,196819561537571),(1103,29922832695026112912244742),(1105,127007486197902),(1106,136355549462640),(1107,1035930179346415677),(1110,86447346669393529881427990),(1111,770202407363797126),(1112,1058459725644046478),(1113,118757927313522),(1114,129207314407563),(1116,3383599),(1117,544999334170386520),(1119,129207314825423),(1120,6174736416),(1121,5906235424),(1122,1360145915297538062),(1123,1080950781651853342),(1124,1121528264046993522),(1125,203417369329699),(1126,1049465171511754958),(1131,544997684231667760),(1134,3547423),(1136,1360143716006101034),(1137,269902968788123804504984715298),(1139,1080983767806247005),(1140,2482463),(1141,1080966175620202557),(1143,10551947470165694996494),(1146,1360145915297792014),(1147,91282533294887394091450382),(1148,544997683292143664),(1149,15200662114419358433312),(1150,1017933924591100018),(1151,981898531575742554),(1152,282280554095039643588122443799),(1153,14027399318),(1154,1771076599854733148174),(1155,14698496114),(1156,1035943376841785478),(1157,132506923630800),(1158,14496686215),(1159,113259361976353),(1160,16712007833),(1161,569518312498392242719450267763),(1162,3514721),(1163,16712040629),(1164,2951834876849242325006),(1165,3394610785512663023642),(1166,3416379),(1168,6862904954082770862138),(1169,120410416455834),(1170,1058470171944542378),(1171,3481903),(1172,120410080534685),(1173,129206643695786),(1175,1933373),(1176,56628540211214),(1177,3547439),(1178,16712106137),(1179,14315123807345938333762),(1180,8634112156672665083962),(1182,132506722107597),(1183,136904365981810),(1184,12281397278),(1185,3416411),(1186,114363102470286),(1188,127007687368839),(1189,132504909906065),(1192,1058470171944542347),(1193,119857371365409),(1194,8633787858466026315806),(1195,128653464518689),(1197,132506386399347),(1198,1072086299601816092997629239310),(1199,1085496717980704954),(1200,1771058585456223633422),(1202,14295441555),(1203,8634112154473641828406),(1204,1117025214175510701),(1205,17594266599438),(1206,1121516168143847539),(1207,132505715417264),(1208,8855414550312466382990),(1209,3481969),(1210,17594266632214),(1211,15772237997),(1214,15839469781),(1215,1080967826968477808),(1216,264949393987766173110248816646),(1217,1360145915297710094),(1218,136355146186807),(1219,8892312527214696603738),(1220,16644243511),(1222,119858982232154),(1223,1085481323139809415),(1224,255045873673483131460744527882),(1225,981904029939548275),(1227,129207784136843),(1229,129207784038539),(1231,132506923581610),(1233,981872140075745370),(1235,16376537323),(1236,1040455772025569414),(1237,8523350638987691802726),(1239,111830102944390724457275474),(1240,1103501769634365555),(1241,1121528813870399654),(1242,1666395091361349714),(1243,127008761307302),(1244,1040445325658185842),(1245,119856968712225),(1247,16711524466),(1248,108208048433055081740124230),(1249,8707921659766498492554),(1250,1540205),(1251,892989),(1252,58827899101234),(1253,11142315362309506523184),(1256,1080983771161509969),(1258,16376488141),(1260,16711852220),(1261,16107307057),(1262,1585329197147611168),(1263,118761148981398),(1264,132505044336841),(1266,115462613680263),(1267,1504245711217672223),(1268,16711876713),(1269,136903694622889),(1270,486447589735653418),(1271,233649442471950),(1273,414379548256632864),(1277,129207314784410),(1278,129207784546474),(1279,7564079388915934544008),(1280,14094508182),(1281,819734300642762767),(1282,409875946682949654),(1283,129207314874482),(1284,12147990642),(1285,1053962723422486732),(1286,1504245711217238030),(1287,7505387856700126030729720984199195),(1288,136354073067610),(1290,1121528813870252208),(1291,7969714102104837218440),(1292,86446239720617418101612566),(1294,127007687565462),(1295,114363102093451),(1296,129207784661197),(1297,129207784562893),(1298,1657386792527921231),(1299,1085494518957400233),(1300,36271648864101102147436578),(1302,5903647236803349586055),(1303,118761350160563),(1304,716158662482206859),(1305,136351656960151),(1306,32438948806682),(1308,114363102478471),(1310,113260302041103),(1311,30239925518358),(1313,2028436574840827119644608366379039),(1315,13208413754460270772294),(1316,136904701575337),(1317,1121523315976364201),(1318,117108257243250),(1319,1040455772629557383),(1320,1121528813870317781),(1321,986403231184846962),(1322,5792971277609987088524),(1323,136905305284761),(1324,11585037213481465954335),(1325,109412029908202684592807978),(1326,517973337956999210),(1327,9150539939143084458167),(1328,500915750973232424705161973518060919259202),(1329,409871001766641678),(1330,66194592298163197122363531),(1332,1121528814205984976),(1334,16376094877),(1335,1666466560019808338),(1336,136351925338170),(1337,1121528264315805900),(1338,14698496027),(1340,70730646877534465519370282),(1341,16175161525),(1342,69521277926230652866912298),(1343,64080005226082965445083276),(1344,14094033031),(1345,134156593750204),(1346,901329760518984575619112189995),(1347,414379548189523997),(1349,118761349963929),(1350,33853944681719847509622818),(1351,65894058065284569856688170),(1352,70730646787462470421659686),(1353,896339319089276680710371368990),(1354,132506655146185),(1356,136904701657289),(1357,118760544854169),(1358,127008090169494),(1359,8892168412026620747834),(1362,127008761110663),(1363,108203325485551235583762470),(1364,100954161428869262558674958),(1365,1044962120432017577),(1366,7464223873909382567507512227364898),(1367,886435798775119776134854410298),(1368,1085497817022742734),(1369,14905514202091300945954),(1371,168229171781655),(1372,1085496717980950733),(1373,3357573164031870754841),(1374,1080990366620844071),(1375,13318999609771288756258),(1376,1085494517883805879),(1377,8707921659766699933834),(1378,136351925583930),(1379,1121528813870252205),(1380,127008761258150),(1381,129207314784443),(1382,127008089751687),(1383,132506923450569),(1384,1085487371528036553),(1385,120906233092572646318964786),(1388,1666466566462398514),(1389,14698102859),(1390,127008089825415),(1391,136351924568119),(1392,13651113095329265180691),(1393,9187564043226314096808),(1394,16376537293),(1395,136904701452438),(1396,1085496718383489169),(1398,1121528812594897041),(1400,1121523315976560841),(1401,127008090022023),(1402,136355548889143),(1403,120410617389203),(1404,136905372786904),(1405,16712007861),(1407,16711639221),(1408,63779392733266),(1409,1612416773058781222),(1410,16174653597),(1411,15772000413),(1412,136905372663977),(1413,7969754636150751019153),(1414,517972784979566618),(1416,16376103021),(1417,130306826453197),(1419,132506923434153),(1420,127558852821199),(1421,936862535235387531),(1422,1058470170803519626),(1423,16711876821),(1425,262473514573395310948597170186),(1429,1085462078800461854),(1430,136350046027809),(1433,1115127104275570395223909618900013957127421958),(1435,127558852329607),(1436,132506923630673),(1437,6368958896100940945218756199923752),(1439,1058460275534078091),(1443,136351656951841),(1445,7600896314770914394139),(1446,132506923376816),(1447,1338782651207984607975840436797446),(1448,7626485626920758319577906935300162),(1454,13758980284),(1456,127007485812883),(1458,8892371099300633428145),(1460,136905574113449),(1462,936862535436583047),(1463,5903674262249538740366),(1464,16711876789),(1465,32989308600346),(1466,1121528812930728141),(1467,1117024664621359281),(1469,58830449360938),(1472,118761148833927),(1474,1747451634491203618),(1475,122407096840658888262115334),(1476,409875948562153501),(1477,1819509228529131554),(1478,819754099772031030),(1483,14698496147),(1484,16376045725),(1486,71032730812578762820239498),(1487,8855274911783164182555),(1489,70427603630808318149271692),(1490,1450157),(1491,7637771781922016583734),(1492,1504264403250921486),(1495,1630427866859126826),(1496,14698586314),(1497,1040445877024710791),(1498,1040455772226896006),(1500,104580717175511741775888443),(1501,202317723697256),(1503,120410416038027),(1504,56826413324833400894414988),(1507,837768498281513018),(1508,63779392602162),(1509,3221569574),(1510,810742502202261534),(1513,131955220938833),(1514,1117012564556595289),(1515,981886983817895994),(1516,132506923630768),(1517,12322906976431257542726),(1518,827014676003959742973000204302),(1520,86446239720617418101612558),(1523,120410080518283),(1524,129207314391179),(1527,16174776493),(1528,1630362445917470779),(1530,74962256293718161576345773),(1531,1062978719843827884),(1532,10604380193),(1534,1085496718316085297),(1535,1080977172481056822),(1536,14027432124),(1537,927841589400092687),(1543,3959816221),(1544,4746623651378161906545765124399118),(1545,13208386729564038815782),(1546,129207314800794),(1547,111234457600773039487164461),(1550,517972787932512298),(1551,1116991675178483832),(1552,13355924648408021327914),(1555,124806650757288),(1561,120410080764061),(1562,16711819465),(1564,7583793184),(1565,87421308977176),(1567,1053941280395296874),(1569,927840490828922958),(1570,1035941176207327271),(1571,8043618172539943247899),(1572,517946946456313882),(1574,299615948062349129858532524064),(1575,1053944579600334891),(1577,8043483057952845250653),(1578,927827290380279867),(1579,62129386946608),(1580,3948013091777675517969),(1581,1035926881885814886),(1582,86446239810705903323439126),(1583,1117019163639873575),(1587,411077715929231053555777610326019267510278),(1588,62128313196576),(1589,175929444237344),(1591,2914801757321091604502),(1592,91282533493061179851276302),(1593,8744693534779314937998),(1595,413),(1596,91284894117785883143143462),(1599,129207314800787),(1601,1058466322915647623),(1602,1288072926284996630),(1603,117570471193471488694116358),(1604,136905574195431),(1605,129206509478058),(1606,1085496716705767594),(1607,117570471175457090184601610),(1608,136355146809450),(1610,500915584819723041118006952914951292125218),(1611,4026925088),(1612,32438814507037),(1614,416),(1615,32989308665882),(1616,432),(1619,891425031574052344718489354278),(1620,136904701575369),(1622,767614100285683726121861111835),(1623,16616688732435513717128867459444711430),(1624,199018785882147),(1625,503637843795665278203456558679590902759458),(1627,549957784193497929607120731413282958934050),(1628,14942159955973921456143),(1629,117276946786431952537042978),(1630,950361788171845811),(1632,132506923434160),(1633,1771076599854733115406),(1634,1771058585456223633425),(1636,1414189110893436978),(1637,72845455256526777952116878),(1638,299614436646806670544692674594),(1639,12684501024),(1640,132506923180064),(1642,1085497268072161425),(1643,777460802746692386378156949544),(1644,1639371844329496620),(1645,1085494517279621265),(1646,936862535235256395),(1647,1010270902122921203043815292947),(1649,16711647413),(1650,15052993573043099418649),(1651,1504311682318065678),(1652,10551947481162623221791),(1653,247607957051781775102520213519),(1654,14697455643),(1655,13355929156955451023419),(1656,136351656935452),(1657,32342123342444150420537358),(1658,1288047087694594065),(1660,1121528813870227632),(1661,1121528813870096557),(1662,122407096840658888262115343),(1663,1121528812259319953),(1664,936862535235281035),(1665,136351656837136),(1666,11807033199946923212832),(1667,131955220398129),(1668,202317723697231),(1669,1414190210337841178),(1670,515036255462066339858967806088),(1671,206716307021912),(1672,11142108172536653242382),(1673,136351656951838),(1677,8043618185727237677083),(1678,7563885732483294199953),(1679,1855545174051389472),(1680,6493974569610130817039),(1681,6678442016945168629896),(1683,8080601732130087682126),(1684,1504246261309030431),(1685,1117021362931564587),(1686,1085494517749383337),(1687,14462490561363849658374),(1688,16175161532),(1689,136353267761230),(1690,1116992775227015336),(1691,103915124400186),(1692,7969952794534623781014),(1693,1080962878159519856),(1694,539769061058762446553242501160),(1695,1585317101915709472),(1696,1121528813870252237),(1697,856725236208822013031818412063),(1698,13208386729564038815799),(1699,1080992565912535083),(1700,927843788423381007),(1702,10551803340134145040398),(1703,10604445729),(1705,981883686357368922),(1707,1058470171944542394),(1708,3246987262537337356302),(1709,166029477363753),(1710,1085496717980680364),(1712,72846414748459278496555184),(1714,1639370192847331371),(1716,124806851911818),(1717,6125540270295956658547411164413986),(1718,124807254859944),(1720,127008090218646),(1721,1058470170803527819),(1722,8782530966338483356790588807725070),(1726,9150539939143084335175),(1727,8043618172539877081231),(1728,74961481197161656525832312),(1729,14698586266),(1731,537328848756432790100636803217),(1733,8670987639219748421766),(1736,2312459644815663563120083932020767),(1737,58827831918618),(1738,9150638968851158327395),(1739,120411020255379),(1740,166033839439910),(1741,102264782405665),(1743,8855274888140710928435),(1744,837767398367150230),(1746,1747458235386396716),(1747,510079659085119510680716787846),(1748,66196436612234760943820814),(1749,1085497266461343889),(1751,63172277740117775260721295),(1752,72845344589573134576918664),(1753,5903665253401217884300),(1755,136903291822233),(1757,335),(1760,359),(1762,104576031409769848825667615),(1763,303),(1764,1080961227147001990),(1765,8855419042361449373723),(1766,517946396431958042),(1770,14026473504),(1776,113813212414094),(1778,11142914413086481104910),(1779,16174915772),(1783,856711332602670283501880361034),(1784,8043708259925788049435),(1786,846763601700159521),(1787,9150666037728257966112),(1788,594273484366512354084528578586),(1790,707149264002883720),(1791,7969700589106529181832),(1793,1080977170870697999),(1794,7748434236364347834515),(1795,119856431841329),(1797,124801482539046),(1798,8892389103253648261258),(1799,1080966170586767418),(1801,12322906976431257542670),(1802,58827899101210),(1803,202317723697232),(1805,50031738830877),(1806,136349106503713),(1807,196819494387753),(1809,14905446625006609326090),(1812,9187564045975429071030),(1817,131951999451169),(1818,3689646071011162185745),(1819,1630431714076123171),(1820,355814609279770649),(1822,16174768301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174609683cb1539 0x16b431d833512bd 0x27f411183050406 0xea421783cb05e2) (w 0x80e2918007159a 0x230446184f513a1 0xe140c08bf4860b 0x7bc169848b17ee)) (q (w 0x16cc33183ed0c1e 0x148c30385d113fa 0x31ac45243ed8406 0x2572217cc770d72) (w 0xa340f283011032 0x249c6508507012a 0x235a245c03d0ed2 0xa74412881d0882))) (q (q (w 0x99c24682688ba3 0xc441868df70882 0x24543b482e70ba2 0x2294699842f0ed6) (w 0x17461b288ea84d3 0x2dba2f0c10304e5 0xc64326462d83ae 0x692319c03d0f5a)) (q (w 0x198e01e81a919fa 0xd42338c3ff0259 0x19e421f81b1191e 0xf43b588c31182) (w 0xd441d882ba8d3b 0x14d235bc03d0a12 0xea4178453594f6 0x1eaa018c2030062)))) (q (q (q (w 0xbc62648203861e 0x1392367cdbb1a51 0xa0c6a646dd87d2 0x1dac2888b730cf2) (w 0x23ac3e288350fc2 0x5d40bc814b0376 0x22fc292416d82da 0x39c07083710a1a)) (q (w 0x8c459d40e181d2 0x39e360865506e6 0x13a2288c3671041 0x371c47a416d82da) (w 0x33ac5e546ed9106 0xf43b489271306 0x5b623e816c8de7 0x23237ec51b1105))) (q (q (w 0xf40dc81b700f6 0x76405081b6811b 0x7542e886428e23 0x45a0ecc1b903b2) (w 0x239c0aa830501e2 0x21bc40287c511d6 0xc1601e883510c2 0x361a2e8c5951bfd)) (q (w 0x3cc2e881491b5e 0x234148816d060a 0x1ec0548ca11aea 0x7641b281b7106a) (w 0x2463b86b90cd6 0x21bc40280cb001a 0x2a601e88210222 0xd943208cbb1069))))) (q (q (q (q (w 0x24c4493807f0102 0x35c443e8abd0ed2 0x44443788050196 0x229203fc03d1042) (w 0x276c03f80818992 0x44405487110f16 0x204256407f86ce 0x44403f836701d2)) (q (w 0x1fe1b388210406 0x3ba040c3150c65 0x2a1461040a98686 0x3644441411187ae) (w 0x21844dc83ed10a6 0x1f840e382fb02da 0x208a0ecc53b00fe 0xc2446487a30a96))) (q (q (w 0xc1608982d10407 0x20d408981d90a7d 0x44e182800906c6 0x80a0ecc31d1115) (w 0x1eac0ec846b01ca 0x1132072c2d10226 0x323c37481b100fa 0xf427883510d86)) (q (w 0x44e07288a480fb 0x1eac26481150959 0x208423f8113061e 0x11fc70240e581ca) (w 0x76601e89808227 0x1922002c03d0009 0xf43254203807a 0xc1601e8a6085a3)))) (q (q (q (w 0x1b22226c03d0df5 0xf449b454b807a 0x18ce01e86cc8ba3 0x19021c1c03d0705) (w 0xf43224641807a 0x191601e8b868c87 0x2d42324c03d0de1 0xf44c8464b807a)) (q (w 0x1b0e01e8c668cd7 0x323a364c03d1971 0xf415a46cd807a 0x1ba601e8c86856b) (w 0x13da2d4c03d0b51 0xf427e44f7807a 0xb2601e82c889fb 0x31320b0c03d02c1))) (q (q (w 0xf40c646f1807a 0x1bee01e895c831b 0x94238ac03d19c9 0xf43624251807a) (w 0x1c5e01e8b328d8b 0x1bba38ec03d1485 0xf424346ef807a 0x3c601e80f0890f)) (q (w 0x38d2336c03d0cd9 0xf43d64727807a 0x1b5e01e86d68e67 0x2d3a3a0c03d195d) (w 0xf40a7474d807a 0xd4601e8350829f 0x842097c03d025d 0xbc4410403d807a)))))) (q (q (q (q (q (w 0x8462fd862b06c6 0x22923aec86304d1 0x311a108c21106c6 0x1704135475f833e) (w 0x6f60de848684d7 0x37e2175c00705d5 0xb0c6c94487833e 0x1d8e68883728ec3)) (q (w 0x19e43608933034e 0x23da3b6c76b1942 0x1f823b7c7730536 0x1e2a3bec1771872) (w 0x1df40a585531872 0xabc1ec863b0686 0x11cc31e8a1f09b6 0x5c41b383f109ca))) (q (q (w 0x50a26dcbbf00b6 0x241a0a1c493092e 0x154e1f889510a4e 0xfc421a8bb1055d) (w 0x159a3becbbf00b6 0x2efc0bd85530a4a 0x271c197478d89b6 0x207c627881117e2)) (q (w 0x328432a814b12ce 0x2efc0bd8c9d0e52 0xc1a3c8c55309b6 0x85c168855f0da6) (w 0x20d441887eb155e 0x17943e146d3961a 0x1e4408586d31066 0x19e438c81a70032)))) (q (q (q (w 0x1e343b5876712ea 0x5c40a58049083e 0x2efc0bd85530efa 0x2c342b345e589b6) (w 0x14943e787df0fa2 0x1e5616083028f23 0x20cc04782170da6 0x1a9c1ac850f1062)) (q (w 0xd663b387191942 0x1f0c14a834b0079 0x31c4400886b1066 0x42c08681a10da6) (w 0x24cc32a871906b2 0x6ec3c68ca10ece 0x1df43c885e5027e 0x136c024841f0aa6))) (q (q (w 0x5dc0bd81710296 0x2efc02d88a3177e 0x31fc6c5403d87e2 0x2e5c01e81f3007a) (w 0xa6c043828a8093 0x6ee6e08c128343 0x113c2d782271c19 0x8d41a28c94844f)) (q (w 0x31dc62b8c970e72 0x4ae0958224852b 0xd2e64f82ff12e9 0x320c024c3ef0091) (w 0xfc60e387d086b3 0x1a226dcc270a6d 0x53c52e450f8882 0x43e399810e829f))))) (q (q (q (q (w 0xc4a2a9cd9f1041 0x31a462b88fb0966 0xee4514431398ee 0x1c0c1b989dd05ce) (w 0x19bc07845af8d72 0x14044608653192e 0x82e1ae820a8a03 0xa4414e8a1510a5)) (q (w 0x109420186528bcb 0x100e3b586e3087a 0x140a369c2a91a59 0x2942281c1a70122) (w 0x4c40d4477d8982 0x16a4512478d91ba 0x15ae15182a10ad6 0x173c2e682710b5d))) (q (q (w 0x1ae42b583730b9b 0x69c1cb86730006 0xe0c26b86850e46 0x384c69f85150ba2) (w 0x1c343a18427084a 0x12ec25b878d0dca 0xc5416240038882 0xe0e0828202858b)) (q (w 0x342425b84bb0b51 0x1c343a189dd0a2a 0x110404a829d0df6 0x2aa44e88426872f) (w 0x97e12f86528a2b 0x25d40d3807d0a05 0xec4320835080fb 0x135c4498425003a)))) (q (q (q (w 0x34ba212c1b102b2 0x12d42e845038c86 0x19e40d886cd0d3a 0x110403e456b8ed6) (w 0x1bdc33c843d087e 0xec0a3407d8ed6 0x91412582b4887f 0x328432a832d16e6)) (q (w 0xcb636481f8856b 0x28b2339c6430da1 0x13244314685823e 0x1e362648b708e47) (w 0x26e139809b0b91 0x24323c8c39f0259 0xc4409f479d8992 0x1e741b382088f4b))) (q (q (w 0x264c2584209813a 0xc4470e479d895e 0xcc3e3c4c90f5b 0x12840a34033827e) (w 0xce0dc80290066 0x12ba3e6c1d30f0d 0xd9c09f80330f8e 0x6e4093843f024e)) (q (w 0x1f1e18888808067 0xdb418688770569 0x1f4e09f8ac50622 0x1f6e0638419017d) (w 0xcc26480150fa5 0x6dc0a5836506ce 0x17b40dc81270412 0x8261a185708067))))))) (q (q (q (q (q (q (w 0x2a0427183c50839 0xaa4691800a878b 0x1ce408f83c51c66 0x138c20e827b18ee) (w 0xa4404f86691502 0x52403980c90182 0x353c01d81b90c7a 0x38ca1e2c03317f2)) (q (w 0x1b8c27583d11752 0x9e400582a90ed6 0xf1452a819901f6 0x32403d809f0cd2) (w 0x6e40a480730182 0x353c5fc803b0c7a 0x47c01d81470066 0xcc0dc8d4f17f2))) (q (q (w 0x138e0198d4e878b 0x138c08f843f17f1 0x1a1221fc0330372 0x804154800b01f6) (w 0x1cc0dc803b0192 0x10fc5fc863d0292 0x27241f842018066 0xacc2fb89fd12ae)) (q (w 0xd0c13c830904ba 0xb40038363030a 0x1cc0dc80c10192 0xfc213ccbf90c7a) (w 0x17c449988f514da 0xfb42aa89571942 0x9e409f81c10d56 0x2a0432b820116ee)))) (q (q (q (w 0x1ec264811f078a 0x324148802f005a 0x1cc0dc803b0182 0x10fc5fc863d0292) (w 0x8060198d4f0066 0x10fc0a484170c69 0x9e601982011a9e 0x156c63b87550c45)) (q (w 0x2cb425982210aaa 0xcc6a7843f0992 0x1aac1d484b10be2 0x17141af800b1176) (w 0x18f413c860105ee 0x132459684b3023e 0x10fc26183c91c66 0xcc1008bf91a9e))) (q (q (w 0x10fc10081491802 0x2bda019c0331a9e 0x1b6a100c63d08fa 0x18f4019820117ce) (w 0xafc1958a3e84f3 0x48448c813f012a 0xa440a3824d0206 0x10406080bf0876)) (q (w 0x255c2908149025a 0xfac42280fd0cd2 0xf40b883f500be 0x80436d806b0452) (w 0x18f46a780330372 0x9e41e883f117f2 0x8a60ba85628403 0x1c2c10e8ab900b1))))) (q (q (q (q (w 0x7cc2148ba90722 0x1b8c3008adb06ce 0x1ec233876b1792 0x1c440db84e90fe6) (w 0x4c0498c3b057e 0x7442b3813f05ba 0x7cc3f6836703a6 0x8040dc82290066)) (q (w 0x6e408d8a6480b3 0x4fc187809283a3 0x80402c81d106ce 0x6dc04c842280b3) (w 0x1642f687710236 0x8040dc82290066 0x5dc0b4842280b3 0xcc100822900b2))) (q (q (w 0x13240e68cf080b3 0x3a42f683671516 0x232049c0590306 0x32840e687b30f7e) (w 0xd9c09f84230196 0x46c27680330126 0xdb462440938bda 0x10d20c1c14b02ef)) (q (w 0x16dc11d41cd87b2 0x4b420e8c7303a3 0x6320e9c0c10082 0x7a46a387c310d6) (w 0xd0c64f8b731c2a 0x4b420b859f0c76 0x29340e989030792 0x13b402c87bd0306)))) (q (q (q (w 0x18c0a58367027e 0x2640db806100ae 0x17b408d87710126 0x12cc2e440618372) (w 0x60e03389ba8127 0x63608d80671345 0x6340dc84c31a71 0x74e03080590306)) (q (w 0x74c518811b0305 0x1d4a0e9c06100b2 0xd3c1c3824d1162 0x1b640a58921042e) (w 0x28c42be81b70c5a 0xd9c09f80330372 0x1941c342018142 0x164100818d07b2))) (q (q (w 0x63608d85ec80cb 0x36ca0c1c0590305 0x137469a420182ca 0x6740a583431892) (w 0xd9c09f81b9032a 0x27b211dc0330fda 0x1d4c20e824d0b46 0x1fb43f989fd07fa)) (q (w 0x8043fb81f303de 0x19402c80330372 0x328213cc0731462 0x2724400886b011a) (w 0x9e40c1408d857e 0x60e03081d3031a 0x6e43f682011b35 0xd0c561808c84f3)))))) (q (q (q (q (q (w 0x6e4065816501b6 0x37246908e1281b7 0x2a2c3b5813d0dc6 0x19c2ce823b187e) (w 0x7fc0fe81fb0906 0x1fdc0f981ef0fe6 0x16401981b901b6 0x28c40328367027e)) (q (w 0x6dc0c8863a81b7 0x30fc14e8cf300f6 0x7ec385859d0476 0x7bc3f981ff03fa) (w 0xcc0dc87f703e6 0x11aa09eca3100b2 0x11fc0ca882f01ba 0x4f40b282011166))) (q (q (w 0xf2420b827901b6 0x1cc0c1843b0822 0x63451880330372 0x36e03081d300ca) (w 0x2c743b385190d21 0xafc0cb8343011a 0x2804233847f01be 0x6e40658165025a)) (q (w 0x1641fb8367027e 0x2804096408d9462 0x5241e1814681bb 0x1fdc033821d025a) (w 0x16401981b9011a 0x165a032ca3100ca 0x366c13c862d016a 0xcc0dc80650fda)))) (q (q (q (w 0x1840e9818d1462 0x59c43c406581b6 0x6e40b28da680cf 0x46c019858b0066) (w 0x1b8c28a408d897a 0x2d63ce83910ed6 0x16dc05a87230f59 0x4fc487800d0b66)) (q (w 0x46c0db807b06ce 0x2340b38059097a 0x2d603081b900ca 0x340c56288c51309) (w 0x4fc1ba8ca11266 0x1742cf807b06ce 0x17c05a841d015e 0x6e40b381b700aa))) (q (q (w 0x18404684bd0236 0x36dc44440db80ca 0x2bc57280db1362 0x17c00680b5083a) (w 0x1540ca819905ea 0x16425e811b036e 0x6e4032808d02ce 0x17744ed40af80c2)) (q (w 0xe7c3e689310522 0x4b410e8903040a 0x1540ca80fd015e 0xd9c0db813f00f6) (w 0x46c0dc808d02ce 0x1560308065097a 0x12b41cc81430259 0x52408d81b9043a))))) (q (q (q (q (w 0xa442ed89da811b 0x2bc0e08434815f 0x106c20c86650f9a 0x2342c58201082a) (w 0x1540338367027e 0x18403284bd0236 0x120a02ac0330372 0x1861c584191b66)) (q (w 0x120c4d8838b0fc5 0x285c074859480cb 0x19603283ec80cf 0x2361af835d001d) (w 0xf5c36f89431bde 0x1ac032895717b6 0x128458580670db6 0x18f421d81b908ce))) (q (q (w 0x19a402c895317f2 0xef401983ab0722 0x19602a8d4f0242 0x1644a9843b0575) (w 0x19e02a83910cd2 0x19c4ab86f907d9 0x12b40a484c9082e 0x1546a7812100ca)) (q (w 0x1961de80330756 0x18603080e90905 0x196032805506d1 0x353c26480330a7d) (w 0x18d42f881b480cf 0x184188813f00ce 0x131c31e81b90962 0x2fe41e484c9165a)))) (q (q (q (w 0x353c0a484170986 0x18409087a480c3 0x1324596806500b2 0x12a2030c0551a9e) (w 0x2a6c1b4406788ea 0x19402a80611a9e 0x71c29f8d1280c3 0x5242e48033163e)) (q (w 0x2fe4228845707b2 0x18603080551a9e 0x15401980b106d1 0x18ca032c055165a) (w 0xfc04640af8c9a 0x6746bf80b58182 0x233448840db832a 0x244a09ec4c912da))) (q (q (w 0x3cc4b289090cb2 0x18f4019813d022a 0x4f66a784c917f2 0x12b409680e91a39) (w 0x50e08a80f312ca 0x12bc4d883911381 0x2340bf4147895a 0x1c640a381390307)) (q (w 0x255c01f851b0ece 0x50c36d8b3f0f6a 0x18f4019813d0eb2 0x353c26486ab17f2) (w 0x15403080650372 0x353c264886300b2 0x1962032c06500aa 0x2ac0e8413d898e)))))))) (q (q (q (q (q (q (q (w 0x2ae01981b904fa 0x1dac37186f70699 0xe44055841d07a2 0x2d844a984b10cd2) (w 0x6540ce814b01d2 0x6e409e812d00e6 0x34030805500b2 0x3cc0328965022a)) (q (w 0x15431e805517f2 0x52c0468198801b 0x29242a6813f02ee 0x1b6c03583f10372) (w 0x2fe431e8033001a 0x60a055c05500ca 0x2c2c256848301fa 0x18f402c81b90242))) (q (q (w 0x15400686db17f2 0x2ac5a3413d8066 0x36a055c13d00aa 0x1ac02c80610372) (w 0x18f4019800d0db6 0x33ca06dc05517f2 0xaa44ab86ed0882 0x17c02e808d0816)) (q (w 0x324060829100f6 0xfc403081b90272 0x1724334805912a6 0x3436d806b00ca) (w 0x36c0558bf90066 0x23202ec0550c7a 0x1b6c0dc805d1616 0x18f45fc8033001a)))) (q (q (q (w 0x9ec165405d80aa 0xfc020800f025a 0x37d46bf80c1018a 0x36c07d80fd00ba) (w 0x18f45fc86db00d6 0x15402c80330372 0x5ca020c00d00c2 0x6e46fa819d1afe)) (q (w 0x1640308bf90c7a 0xcc00686db00d6 0x1540208bf90c7a 0x16cc677895680bb) (w 0x3274394841d0b46 0x2fe431e806b07e2 0x1842ef805f0cd2 0x131c096805912a6))) (q (q (w 0xcc00686db0986 0x17405a80550082 0x18f45fc86db00d6 0x15401981b9001a) (w 0x3602a8d4f00c2 0x340dc816f06dd 0x5ac07981128083 0x3401986db0bf2)) (q (w 0x10202cc63d1a9e 0x18f402c8bf906b6 0xd6c6fa4041801a 0xd4c0c9405982de) (w 0xb641a0405d81f6 0x5bc12a836300c3 0x1c41ab8bc10db6 0x3401981b9040e))))) (q (q (q (q (w 0x1045fc863d1a9e 0x18f402c800c8083 0x4401f8dfc80b3 0x16436d816b00ba) (w 0x353c00680330372 0x1660208bf90c7a 0x4b400882cd01e9 0x4540798659007e)) (q (w 0x1b6c0a4859702d6 0x10402c806b00e6 0x6e46a7863d17f2 0x341b2800d0066) (w 0xa541d884268023 0xc4414e844118d2 0x30ea019c76b0dc6 0x1d94257403f861e))) (q (q (w 0x34d44888ae30992 0x1c2c04087970083 0x7cc008829d0526 0x7fc3f981e30d96) (w 0x12b202cc1fd03f6 0x1e5c26487a312da 0x5a4188830f0e6e 0x1760f881f30fd2)) (q (w 0x1e5c01980410e15 0x1fa4008830f1262 0x7fc3f981e303e6 0x13aa019c1fd03f6) (w 0x72c2ee82050826 0x1fdc27484730792 0xa4414e80590e16 0x1740db807b0066)))) (q (q (q (w 0x1fb43f481d7007e 0x2c0c257403386ce 0x34d43cb84c91222 0x1c6401f87e9061e) (w 0x7ec0fe82170ece 0xcc0c486d903fe 0xd941b387e903e6 0xfdc2ad8ae88067)) (q (w 0x97428c859f0a86 0x85c0a08d5d0b5a 0x1e7c63487aa807f 0x4431789110966) (w 0x58c11e87da8083 0x9a40208583047e 0xd0c29940598022 0xb5415a879d0bc6))) (q (q (w 0x1514105852b0722 0x85c2ad82050a86 0x147a02ec7670e32 0x1a0c1b583750af2) (w 0xe4465d82b50f3a 0x150c2a288990a56 0xc3418882170a76 0x1d9c38c8ca11266)) (q (w 0x324448887a880cb 0x14b415a836b1396 0x16401f805d00ca 0xc3c29d814b002a) (w 0x1c646508933061a 0xd941b382250ece 0x75c09381b702d2 0xbaa01fc033013a)))))) (q (q (q (q (q (w 0x252c3cc859f039e 0x313c14880810b5a 0x325c4108243048a 0x20643f38c3916e6) (w 0x2e202cc011102a 0xd1c04087990076 0x20543f3881900b2 0xd9c008803f102e)) (q (w 0x5a40a5822506ca 0x2740eb8127036e 0x3bc699403f8066 0x1661eb8e150686) (w 0x220c66586d30015 0x230c6348a090876 0x44270805910a2 0x1dac37b814b06ce))) (q (q (w 0x6dc1128add0966 0x12c4233809d03ae 0x274202cc1270752 0x217c4618e150412) (w 0x1e74258847500b2 0x4456e83a90966 0x6dc0b4814b044a 0x16604e81d7024e)) (q (w 0x9344f689c71c29 0x164427885d10f6 0x75c0db814b02d2 0x176093809d044a) (w 0x18ec07785ad04d1 0x2c11582b50686 0x540088a09160e 0x90c5ce8b1c8017)))) (q (q (q (w 0x219c0058dcd0a4e 0xea43ce83ec8017 0xfc1b3805d0016 0x75c0db814b02d2) (w 0xcc093809d044a 0x1dc1f6400b86ca 0x2c40e8add00b2 0xcc093803f06ce)) (q (w 0xfe2d9860e8017 0x20cc3b583d70481 0x1e74258803108ce 0x16641581270752) (w 0xdd41e4896f0675 0x1acc5048835153e 0x12bc25884b30926 0x20b43f581870022))) (q (q (w 0x30422c875c80bb 0x128423a812d00e6 0x27411281d70022 0xe840148367024e) (w 0x194705873a80cb 0x20c410b805d0722 0x5a4112882900b2 0x75c09381b70296)) (q (w 0x1761b38811013a 0x2a4458e89ff07ed 0x1e7429383910052 0x164418821700ba) (w 0x5a400588111052 0x49c11281b70296 0xd9c0eb8033013a 0x34741fb400b86ca))))) (q (q (q (q (w 0x81468e812c8053 0x1fa019c3c90bba 0x31c41488033053a 0x32844998029163a) (w 0x2424293847701be 0x8a400483670a1a 0x28403d816503ae 0x65a014c1230c5a)) (q (w 0x4403f8c390686 0x16606f816503ae 0x16401980b70329 0x5940eb847701be) (w 0x16600581230c5a 0x1cc1e382ef0325 0x15ea019c0dd0066 0xf2450a8aed0552))) (q (q (w 0x3cc07b80f9099e 0x2dc07185dc80bb 0x12640cb819501fe 0x1740768daf0066) (w 0x18b41b2836703ae 0xce09184ad02ca 0x65c07f83ed100d 0x37202ec38b0932)) (q (w 0x12b4076805d1a3a 0xc3c634879e80bb 0x1fc02e80f30232 0x16425684b30066) (w 0xd941b380110052 0x18b4050816503ae 0x362005c00b0246 0xf34317402983ae)))) (q (q (q (w 0x3042ea862e8067 0x28ca02cc033017e 0x1760058a3106ce 0xa6518811b0051) (w 0x1c0eb805900b9 0x28c408d806b0132 0x10ba02cc00b0052 0x1ac00881990686)) (q (w 0x1761b381d702ce 0xcc05f89eb0119 0xa402c819900ba 0x28c40b3806b0236) (w 0x75c00580070132 0xa7437d8ca08017 0x12bc14f84b08053 0x16625c83048067))) (q (q (w 0x15aa02ec11f13c9 0x31dc381867b1a7e 0x10942b5897480cb 0x194c33c86e309e6) (w 0x31a4220876b0972 0x44435880110a2 0x1c942b4406b9106 0x5644ba40718a96)) (q (w 0x6c00e830680ff 0x1440298b7a8037 0x14e1188d5a803b 0xdca040c3471ad5) (w 0x148c29a408d868e 0x2760b6870a8133 0x1c82055c4471185 0x79414740b58c82))))))) (q (q (q (q (q (q (w 0x1bc441240b783ce 0x2a0a05cc81d1032 0x324205fc40f06ba 0x343c43b40c196f6) (w 0x194c21084de818b 0x1f0c27a866c8193 0x1d7c608800110d6 0x2dc33a8729123a)) (q (w 0x18f45f08677124e 0x629d8099033e 0xd7c1b98bfd183d 0x366698834306ba) (w 0x1ada06dc15f1589 0x2094443869d0d9a 0x1dac33c81b110ee 0x14ac088886a81bf))) (q (q (w 0x8453140e38e5e 0x2a3c1eb82df03b2 0x168c2dc8833178e 0x107c2ed8cc11a5a) (w 0x12d431940ed905a 0xa5c21d80ec81e7 0x20b437d825f0522 0x14a462e88ef02b2)) (q (w 0x1dac3718679083e 0x32844998095016e 0xc4410d40ed8022 0xa5c00f86430d16) (w 0xf8401089e6803f 0xc9c65b86c70406 0x7c4c180f5851e 0x56c0ab82970526)))) (q (q (q (w 0x100c2948c5d0ec6 0x21644a9882b10ca 0x24cc04a80b701da 0x1d1c33c86e30d82) (w 0x67c64e876b1942 0x190207bc41f0a76 0x17441eb80f9845e 0x19e40d88819103e)) (q (w 0x1b3407140fb8ed6 0x13c427f80fb00ca 0x245469f80c901be 0x2444ba81b11c6e) (w 0x1963b58679034e 0x93437d829719ad 0x24744c682fb012a 0x26442f8c9d1942))) (q (q (w 0x20ac42c87f5083e 0x3b40cf895310ca 0x40c1f640c981ee 0x82c44489a681c7) (w 0x1fc442584fd0f76 0x28f466a89750206 0x67c4148df1111a 0x114c69b40ed8b5a)) (q (w 0x1ee43938d310ef6 0x3de41687eb09fa 0x223407ec07b0bc1 0x3b407b80ff8cf6) (w 0x1b2455940ed8192 0x385416182b9068e 0x3284446865514b2 0x20a46f8885710a2))))) (q (q (q (q (w 0x3240cf884b0fe2 0x1cc05e818481ef 0x1ffc6b0849b1a02 0x1dec69b84570746) (w 0x1fac27e87270f72 0x3dc513819f105a 0x3dc07f80ed0a42 0x37546b0407381da)) (q (w 0x14842e48b650966 0x32403980ed1a66 0x2f648a86ae80e7 0x3b623a8a2f0bc5) (w 0x40c2f8873d0b41 0x4b207bc4af0952 0x3dc1cf8549127a 0x4b4153894a81ef))) (q (q (w 0x21cc5138a951886 0x3de07683c901ee 0x44e5828a09184d 0x13d435789150a25) (w 0x1cc00087bb18aa 0x3240cf8df11052 0x145c1a180bc8003 0x2f621d832506fa)) (q (w 0x282405e86d31885 0x67c6f88001160a 0x31643bf80f705f6 0x20a404c8851049a) (w 0x3dc25980c900e6 0x20a462c877f049a 0x324039809910a2 0xb1c36486a08003)))) (q (q (q (w 0x3240008d3281ef 0x4662b98aaa8003 0x48e5828a09178d 0x246c502846710b5) (w 0x48c3af8bd70f72 0x172425983a30232 0x4039819f06d2 0x314c543870e8247)) (q (w 0x3584407809f0522 0xe8c3ff8b1b086e 0x25f2093c5c90966 0xabc19281ad04fa) (w 0x7b44db4139889e 0x203c04f8113027b 0x1ffc58d8437024e 0x2b444dc860d0272))) (q (q (w 0x44e1d181190b92 0x48a093c5230c41 0x1cc000819f0226 0xb8c06880f68003) (w 0x67c1b440738cf6 0x23ba000c0010247 0xa446b04139845a 0x24cc3c0828908ae)) (q (w 0x83c6508727049a 0x18a4290885f136e 0x260a0a3c8590fea 0x156421b820f00f6) (w 0x21240a3882a82c7 0x67c08980c90002 0x32400088491056 0x1e12000c1c70246)))))) (q (q (q (q (q (w 0x44e41a80c98882 0x8ba0a3c8291072 0x140c36a824d07be 0xd1c49986471ad6) (w 0x23c18e83170636 0x19ec65084010112 0x59614e80291872 0x214c42587f110ae)) (q (w 0x57c17d853b0a7a 0x2194064886082cf 0x40a381671092 0x5a6366864682cf) (w 0xd1c1a2804d0546 0x28d438e888d0cf6 0x209444582bf193e 0x5be0af8877101a))) (q (q (w 0x50c241849702fd 0x50e0ed84ad0d26 0xf4a0b9c0011149 0x2894296861d15c2) (w 0xaec44a88cb0b52 0x12bc256839108ce 0x1d1c04881030542 0x12d447c86e30e72)) (q (w 0x19ec32984b30972 0x1dac63b8c9d111a 0x5bc0b9844118d2 0x59c5628d330002) (w 0x50e1a1814282df 0x59e0b3816f1421 0x5be152844b11f5 0x25ac03d809b14e1)))) (q (q (q (w 0x5cc0d1802882e7 0x69a0b9c7eb105a 0x19e40b9897501fa 0x59c00088350ed6) (w 0x112c03d8d5882e7 0x5de259878f12e2 0x144c55684f10b51 0x1bec223870d0e86)) (q (w 0x35a20bfc29d1ab2 0x60e13988a307e6 0x221207ec0fd0cf5 0x3fc0b341838306) (w 0x1214037418582e6 0x10d469e885f00df 0x10ec223824d086e 0x1ec18d8d6b1a3e))) (q (q (w 0xd14014829d0f0a 0x1b044998c6b068e 0x59c29d8ca118ee 0x21643fa817305f6) (w 0x614000886110ca 0x59c0c28a1082cf 0x1ec04d4167838e 0x372c294885282e7)) (q (w 0x173a0c3c001030b 0x152a0c6c4410b5e 0x20e20c8c1f909e2 0x10920c9c8570a7a) (w 0x31a432988dd0dc6 0x11042948ca10ed6 0x65629e882d0fd6 0x1fc44148df102c9))))) (q (q (q (q (w 0x67c0c981951096 0x21920b2c2fb0a76 0x5960b289d10f0a 0x37e40680e301bd) (w 0x119c07d8dc500d5 0x13fc1f684ad1c6e 0x99c259848d01be 0x2440af8c690802)) (q (w 0x1c0c33d8103111a 0x1ca43b586f718ee 0x61c0b28ac5193a 0x594699800102ce) (w 0x5945088001030e 0x228a035c1870002 0x293c38583f31336 0x4e2048c0e50a46))) (q (q (w 0x220c6c98e1500e6 0x20d44028dcb0122 0x3e2039c2fb0a76 0x111c27883511646) (w 0x23040478089088a 0x20e404980290f0a 0x162420f882d0fd6 0x244071867a8123)) (q (w 0x834132858e8123 0x31ac341864d0b86 0x1ca42e886330c96 0x111c27886c10eaa) (w 0x327418b831b088a 0x230c4608ca118ee 0x1fac41c80931066 0x1db206fc53b105a)))) (q (q (q (w 0x24406f829d01fa 0x1ac0b3800100e6 0x14b429785ca80e7 0x10d40378d3c8123) (w 0x10ec2228447086e 0xc5c18d834700f6 0x30e414e876d0f0a 0x35aa037c86110ca)) (q (w 0xd1414e80df849a 0x1b044998c6b068e 0x39642f80e39942 0x1ac17d853b00de) (w 0x218441588590fea 0x2b14000c00100e6 0x1bc07f806a80df 0x60e380011422))) (q (q (w 0x14a40428ced1419 0x1dac37188290ef6 0x55c00f80f480d7 0x25ac3b586e302b6) (w 0xa5c6508933016e 0x1e0c20185290526 0x1db414d877f0f1e 0x32743a3806b147a)) (q (w 0x1624268853b033e 0x1254274406b8002 0x1c045a6812d134e 0x52c6a486fb0522) (w 0x20b43f588290a52 0x2dca037cca1033e 0x325c0a581a70506 0x18ec24a834309d2))))))))) (q (q (q (q (q (q (q (q (w 0x16b466a812d134e 0x1bc65088dd0e02 0x215a035c00100d6 0x1ac0a3406f8a52) (w 0x21639c818c80e7 0x203429d834718ee 0x54468540f59116 0x123420685a9089a)) (q (w 0x173c13389dd0772 0x1afc3548973122a 0x31ac3bb86b90d7a 0x21dc2c484d101ea) (w 0x222c14e888b0882 0x1cc04a876c81eb 0x2e2c3028b0081f3 0x192410187130a3a))) (q (q (w 0x2fa4233870b002a 0x56c0ab8b9f09d2 0x67c2c4853b0296 0x14a40b6886f100a) (w 0x1cc035800101f2 0x1ac00080f50192 0x180c57040f580e6 0x1904319897501a6)) (q (w 0x1d1c323864d0dd2 0x111c0478089068e 0x327418b831b088a 0x3e63c280291872) (w 0x214c42587f110ae 0x1ae039806b01ea 0x6ca039c0950051 0x148c51083cb0c0e)))) (q (q (q (w 0x212035c06b0002 0x270a042c6b9011a 0xfbc2d683e70b62 0x1ac000808d807a) (w 0x1ec21d867c81eb 0x60c33284b3182a 0x360207dc3ef0b92 0x1ec3e484eb0a0a)) (q (w 0xfbc14e8029181e 0x20e44068877007a 0x3d407d40fd9116 0x229207dc00100d6) (w 0x3f41ac843b0f0a 0x403580fb01ea 0x71c000806b0d6a 0x20d4220865280d7))) (q (q (w 0x11cc00040f59052 0x3ec54a812c81f7 0x148400087011416 0x6bc1bb40fb80d6) (w 0xa2a07ec17109d2 0x25414e80851172 0x215c41c888b1a56 0x44c4144139901a)) (q (w 0x220c00f89828227 0x2dc0ad8157053a 0x25429485070eda 0x7e65089330a76) (w 0x212c3f880f910a5 0x4e4089801f02cb 0x71c07d806b0a76 0x293c0928736803f))))) (q (q (q (q (w 0x1ac000803d0a42 0x2c642b9855681f7 0x3ee035852101f6 0x188c18d83b700e1) (w 0x26dc09281ec80e3 0x7c092ca4f007a 0x4e6000806b0a42 0x4e42e4831100ed)) (q (w 0x1484442801f01f6 0x364a00fc01f00d6 0x13940a583d10bce 0x3ee233824d09d2) (w 0x2544348d7d1b51 0x287209cc47b1582 0xf423d81251ad2 0x5441a4834a824b))) (q (q (w 0x25d40a5884482cf 0x60e09c800082e3 0x61e0358829003e 0x67c23d8d4900d1) (w 0x61c41a84411052 0x61e000801f1052 0x60e00f806b0305 0x2d2c0c9cc551c29)) (q (w 0x1ac0cf818310a2 0x349c4224183830e 0x252403581830272 0x4e600f800108f6) (w 0x1a4220816d02f9 0x1ab20bec19f012a 0x3154429824d053a 0x67c0be88511696)))) (q (q (q (w 0x7c40f9837082fb 0x5f423d875b0e8a 0x1ac000847b1292 0x71c09c8187003e) (w 0x252c0a5827e80d7 0x1ac091413999b6 0x5f628c859880d7 0x7c03581250001)) (q (w 0x7946cc88048003 0x60008122803f 0x11ec258810302e1 0x1cc445406b8746) (w 0x49643b880d10ae 0x1fac41a8d490051 0x2e120b8c19f105a 0x69c3b180b70dd2))) (q (q (w 0x20ac6a188288307 0x6565dc885e830f 0x6540c9c5290325 0x40c3af84ad08ce) (w 0x1bdc0c386791432 0x6f43e141958ed6 0x3140c9885f1002 0x1d7c0c381950966)) (q (w 0x1dac37b8c770eaa 0x54320872e818b 0x6c40588111045e 0x204449c8d3f07ae) (w 0x1fac41488391066 0x19e463b87031056 0x33a442841878ed6 0x64e3b5867910be)))))) (q (q (q (q (q (w 0x3a602280e9112d 0x26c45cc82db0611 0x12b40748009006a 0x3a44844035895e) (w 0x168c53e8a7881d3 0x264c500824d0b0a 0x230c21d80e90012 0x317408180350966)) (q (w 0x14d43b586790326 0x192004c0010a4e 0x2440b88151a36 0x1bdc39480c5030e) (w 0x149c29a876b193a 0x1882004c5c10002 0x31600080358a4e 0x1c1fc8a750a51))) (q (q (w 0x20a441c88110162 0x221c1768b8481d3 0x84058864110ee 0xf441fc89e7000e) (w 0x56c0ab876d09d6 0x141c29480950296 0x1d24465876b0dc6 0x26d452e41878ece)) (q (w 0x2144427824d0a36 0x119c3b38749030e 0x1c0406280e91416 0x1b120c3c0010012) (w 0x168c52e831b064e 0x180431c86350686 0x17bc2f482c30572 0x207c4b38a0b08ce)))) (q (q (q (w 0x207440c88250fce 0x1d9c3a480e9030e 0x40048701018a 0x1bdc0af80648013) (w 0x25405340658ed6 0xbec032885d10be 0x1ca417d8adf1a66 0x2202032c001193a)) (q (w 0x17bc18889850a36 0x1d9c3a48a0b08ce 0x1943808adf057e 0x17040008009018a) (w 0x1c9c2cd877a8013 0x20e43f5882d0162 0x27841bd4065958a 0x240008064814f))) (q (q (w 0x1634117825081d3 0x19ec446801916f6 0x4bc1dc86ee830f 0xe4446184850a82) (w 0x10d421c843b055e 0x1ca40c383d107b6 0x100403d80190e32 0x19ec28d8767193a)) (q (w 0x2204443815f111a 0x443b880d10ca 0xe9421c412f8b82 0x1c4c7838f07f6) (w 0x23bc703876c8327 0x19e40c9807b013e 0x409780b10ed6 0x65607480c50012))))) (q (q (q (q (w 0x230c2a084d3135d 0x10e421d83910ca6 0x1ca40c383d1086a 0x327420087190e92) (w 0x259c0c7807b0ece 0x207440b8d1b103e 0x40cf812f032a 0x3a406280090b82)) (q (w 0x195415f8a58830f 0xc4409741959942 0x3a40c380c50012 0x221c6958b7a825f) (w 0x29e1e880a6830f 0x2204443851b030e 0x1e220c3c7010002 0x200405887270b36))) (q (q (w 0x140a0cbc81f10d6 0x6660588015063a 0x259c2558467141d 0x6a4081819900ee) (w 0xabc1d6843700f6 0x52c0ad81571b06 0x1d9c3a4876b0cf2 0x4ac05841999962)) (q (w 0xc741618502833b 0x18d439f8888835b 0x6744b3858d0b46 0x25d40d3810300f6) (w 0x65c3b586790332 0x1ca41888701014e 0x4bc0c38001193a 0x2600480c501d2)))) (q (q (q (w 0x13c447c826f0b51 0x277451284ff0882 0x20d441c882901ea 0x29e63b87390e06) (w 0x2b14135809f0339 0x31dc0b7877b014e 0x20d4418882b0aba 0x162400480011072)) (q (w 0x37c40648dca814f 0x14a40b240c5833e 0x2409280c5818a 0x3a617d82688193) (w 0xca2095c12b0a7d 0x3734085804d0c82 0x6403d812b104a 0x2194456815f111a))) (q (q (w 0x32840cf8877101a 0x2c2026c76b0cf2 0xd1c666412b8892 0x10042178461068a) (w 0x1f9c40b8d1b1042 0x31dc39c881d1032 0x13409583110002 0x162400480c90002)) (q (w 0x13cc319404d814e 0x149c6ab8124814f 0x1ce425a80588193 0x20b463b80f518d2) (w 0x162441a88290882 0x20c4004804d0192 0x1342938d570002 0xc5428140598002))))))) (q (q (q (q (q (q (w 0x14a40c1815b02ae 0x2c400a85071c06 0x31dc35c819f05f6 0x3284499876b0cf2) (w 0x3d6437880510a6 0x3e2095c00104d2 0x1e14220884b0fe2 0x134064812b01f3)) (q (w 0x355c00080590012 0x136000804d0a4e 0x2409280c50225 0x24224853e80b3) (w 0x209202cc0590002 0x3164328887032a 0x6c52c80890359 0x1f9c40b818f0cf6))) (q (q (w 0x19540cf881f103a 0x16456280c51942 0x3141888001009a 0x1660268059158a) (w 0x3e409280f5028d 0x240008147024a 0x316000800904d2 0x22414383dd16f5)) (q (w 0x2a9c61c83170636 0x20c449c802908c2 0x1fac41c8833106a 0x1c6463b8739105a) (w 0xf72064c0010ece 0x163c04483451c3e 0xa428d8c3916f6 0x2204443888b1a56)))) (q (q (q (w 0x1d9c38c8877101a 0x342c18d8a8c81eb 0x13ac233814b05da 0x163c1e8840509ca) (w 0x220c6a3851b16f6 0x328432a880510fa 0x37a07ccc9d0e52 0x37e43d88670ffa)) (q (w 0x19046b282c31469 0x193432387350dd2 0x157423088990a5e 0x347c18d808901be) (w 0xa741a283470eda 0x32407a80f91872 0x1ce417d853f002a 0x24cc3b3871918ee))) (q (q (w 0x464e87291942 0x201a064c41f09a2 0x180423384e507c6 0x146c15f85eb0bde) (w 0x1d244408887104a 0xc4440e40f58ece 0xd1404483dc81f3 0xa4230821316f6)) (q (w 0x259c5538c4f085e 0x107c39c881f1032 0x3e42ae889918ee 0xc4400087670e32) (w 0x32456280f5114a 0x4004804d018a 0x1bca004c05909a2 0x33645bd404d8cd6))))) (q (q (q (q (w 0x1d4430483210b1e 0xd141a3864d0e6a 0x163a02cc7670e92 0x80a062c24904de) (w 0x69c5bd8019009e 0xb0c191832112ea 0x19340fc87510c12 0x1dac33c8345068e)) (q (w 0x2b2064c7670e92 0xdac1dd85cf04e2 0x2b62ae83170636 0x327c06882b90d89) (w 0xfdc56140f592ea 0x44e4a58d311b56 0xb4462e8667021d 0xbec05880150c86))) (q (q (w 0x20a406d876b0cf2 0x57441c87eb105a 0x194000882b02b2 0x109413340658002) (w 0x2e0405840db8882 0x36c4148ac5021f 0x1946e586f10966 0x20c441c87eb105a)) (q (w 0x19e463b87031056 0x4004876b0dc6 0x1e044c3811280cb 0x346c05880070e4e) (w 0x1d7c2d68311017e 0x39a05fc8590fea 0x2540c181f7068a 0xbec0588015049a)))) (q (q (q (w 0xc4468d40db9266 0x1ae4650885901b6 0x217c3b5867918ee 0x1e0206dc15f017e) (w 0x2c40c98727013e 0x37c443288590fea 0x346c0cf80bf01b6 0x2fe0af88650622)) (q (w 0x174452683890ce1 0x12d425c8bd50242 0x1ba405f88610de2 0x21643fa80b1002a) (w 0x219442e83111a36 0x24000806502be 0x1960048844802b 0xefa05fc2af086d))) (q (q (w 0x52c03240db8622 0x17c44af4015802a 0x39e2d689a70c76 0x1424486eb08e1) (w 0xf4411784df09c2 0x2243bd8457086a 0x1fac0cf8cf51a92 0x69c00c807b0dee)) (q (w 0x44e4ba876b0cf2 0x43a090c82b02e2 0x20b409086f10966 0x20ac08988351062) (w 0x540048ac51072 0x2514096410f8002 0xabc50f411387b2 0x2e04076804510da)))))) (q (q (q (q (q (w 0x11611381cf0d76 0xac4076c3990675 0x4862928607055e 0x4ae0378045808a) (w 0xe94445843302ed 0x14fc1ce8b8108ea 0x3b2095c12b024a 0x1ec03780bf055e)) (q (w 0x59c3e4849f111a 0x20944328abb0f5e 0xa8438b406f8256 0x22e38e808b0546) (w 0x322c12182ff1469 0x40c0198399025a 0x2fc6958360817f 0x1bc445808b10ae))) (q (q (w 0x1ec3e487af093e 0x59c55d8933021a 0x20946508975111a 0x203444088650256) (w 0x54004800110ee 0x1c09b406f821e 0x4b42088a5f1586 0x18ec56785fd0b0a)) (q (w 0x1e2d680e7134e 0xd141a380d10099 0x93470a8d930112 0x214442587f1034e) (w 0x25d42948679109e 0x1e003808b8ed6 0x1a05fc3c10b09 0x40048123008a)))) (q (q (q (w 0x16b405f890a800f 0x212c3f880ac808b 0x380c2948c6b109e 0x31dc39c86b9033e) (w 0x162409d81a7017f 0x39c000808a81cf 0x43c03780070002 0x1ec0ce408b802a)) (q (w 0x22c3b58679034e 0x39e00a800100de 0x44a076c31b1201 0x42445887a7149a) (w 0x44e081881d0f0e 0x291c28c8a230a9d 0xe64452816f0226 0x1c6463b80330722))) (q (q (w 0x19e40d3807b0ece 0xce4ba81030ed6 0xd141a380ed1469 0xc442178c4f1032) (w 0x1bc00380090066 0x39c4ba808b021e 0xcea003c0150002 0x3522019c5fd16da)) (q (w 0xe743f6406f833e 0x1bc01e847b01c2 0x1943b58679034e 0x2400380150002) (w 0x16b4567858480cb 0x4d4558858480df 0x25d4081847b1402 0xe740f883708117))))) (q (q (q (q (w 0x39e47e803d08f6 0x7c2046c08d0a4a 0xce1da85ab0066 0x492045c08d0115) (w 0x19e40d38589017e 0x24bc64f408d8ed6 0xfe41b88b130566 0x1394031808d0a4a)) (q (w 0x39a046c84508f6 0x18c046839d03e6 0x11ec42280e109ca 0x2400080650116) (w 0x1492031c007002a 0x159c48380dd07d2 0x1f243d7849f08f6 0x40c41281670212))) (q (q (w 0x544ba8ac501b6 0x4004800700c6 0x11ec529806e8003 0x5244ef812c800f) (w 0x200aca4d0013 0x33445ec4001838e 0x196000856f00c7 0x242c31a86130791)) (q (w 0x2944096408b8b5a 0x23a45f0408d893a 0x78451e8a7f051a 0x245c2328cfb1222) (w 0x16dc20c8291046e 0x2341c58cf91a82 0x83c2b7819f1532 0x19429080011366)))) (q (q (q (w 0x1b4c57d857a80cb 0xf22046c56f158e 0x4032808d0efa 0x2362b7882280cb) (w 0x23205fc5f31b41 0x70a032c00100ca 0x32844ed8a3d18ae 0x1945e9819f0ab6)) (q (w 0x1bea06dc0010c5e 0x230a070c933016e 0x2f4c06d80e78966 0x21bc03e40db80ca) (w 0x27446e58853100a 0x1eec0a1879e80fb 0x59c55d8c490206 0x11044148df10cf6))) (q (q (w 0x1f64e8819f00fa 0xc54326871502fd 0x2e9468640ed8632 0x984076810f80f6) (w 0x1fc46f88c430f3e 0x67c22084451096 0x15dc21d853b0c36 0x42c4806513a2)) (q (w 0x3b606d8065030a 0x2144126810f1209 0xa744148df11886 0x3b421d819f0882) (w 0x15342bb8af3079a 0x36c03e8bff16e2 0x1940c2800100ca 0x11046e5852880fb)))))))) (q (q (q (q (q (w 0xe45cc8c4281b7 0x179424e8b890f76 0x10ec4e880db1052 0x431284b30aee) (w 0x4317807d00ca 0x27cc12281908073 0x13c448d407d8d5a 0xd1c326863308d2)) (q (w 0x1e7c18c831500fa 0x212c41487f11be2 0x11042228447053a 0x12cc4e88185033e) (w 0x401c84c900ca 0x1e6c00186b28073 0x25441687eb106a 0xe4458f86108007))) (q (q (w 0x33a433b86e1084e 0x14ec30d86a30006 0x330a001c0950a9a 0xa741cb8131049a) (w 0x1e844308261071a 0x20ac3fa88591aa6 0x2dc452480950006 0x193405340038a9a)) (q (w 0x12dc18c83150e12 0xe3414e82610976 0x214c3f8879f1886 0x292400188491096) (w 0xe4f4854d16e2 0x67c6e58e031ab1 0x35ac39a8d6480fb 0x2243f8879f0392)))) (q (q (q (w 0x9c40708d49012a 0x31ac70b852d05ce 0xffc03e829d071a 0x23744b98c5d093a) (w 0x1c3438386c11266 0x1324259819f0eae 0xbec29d800300fb 0x403280390246)) (q (w 0xe670788288007 0x12746c8803f1105 0x214c17d853b10c6 0xd0c15e8298814f) (w 0x17ec30780ef0b46 0x274401c80a701b7 0x3b669b80ee814f 0xbec053807d10c5))) (q (q (w 0xbc4431407d8a76 0x218c264848e814f 0x29e5ff80a70882 0x1f405380e710c5) (w 0xe00080650006 0x1904032c39313cd 0x34fc0d881110e5e 0x1c0c33c86e30e52)) (q (w 0x1dac1eb8c9d045e 0x20a449c883318ee 0x3d203ec7eb1062 0x1c643948e1f00b2) (w 0x21443b38c9d0a36 0x186c427884b0fe2 0x1f40af85290002 0xdd429385c10a6a))))) (q (q (q (w 0x2a3203ec0010006 0x33245f882b90806 0x3146508655012a 0x146c70f8059192e) (w 0x170430d853510be 0x212442c87f51056 0x21743b387190a4e 0xc0008c9d0e52)) (q (w 0x55c335400380fa 0xc1ba407d82b6 0x14f40b840038002 0xc641a3832c814f) (w 0x1e7c6358315020a 0x19ec44686b914ae 0x212c42987f118ee 0xc0008171014e))) (w 0x21240398860814f 0xc05387f510b2 0xfc24e88628007 0x7f)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,8043708259927465394207),(2,1805962143481282566),(3,614091105937186060725874983026),(4,954876934147481750),(5,10671595665),(6,1523745),(7,98967590600843),(8,33),(9,657604719695413264),(10,932357283320610930),(11,24846642993039092099235815724867576661325478240270),(13,517972787932028935),(14,58830448975883),(15,166042362265635),(17,4868293348386008226625727820341388),(18,14161666199),(19,136903090692231),(20,4169414539314941124622),(24,129208119517298),(25,337600155644457797560260334780218801733746),(26,1085496718249115763),(27,7637699726526800527495),(28,1080977172749492282),(30,14698537099),(31,16712032370),(32,1121528264181530648),(33,14698561611),(34,9150670557278186897607),(35,435805674616520401644369838214),(36,129207314800774),(38,145657968880994446161649843402404968677386),(41,20267221033),(42,12483551265),(44,492748808054210104164257477494990757494818),(46,115462613704839),(48,465521978768795551508016021619),(49,132506923630624),(50,12322888955435275247623),(51,118761551609970),(52,66196436616743308373516302),(53,8523382164179311132703),(55,9150670557278186914000),(56,62476170260689030679343862227705405516),(58,923340190273118349),(59,119309226369078),(60,127008760782983),(62,255045873415228714428810911771),(63,409845160357314579),(64,50180425894266592825286160888082284578),(66,8356649896469834601653363630424096),(69,1121528814138884241),(70,136905372786802),(72,202317723639856),(73,15503843417),(76,8892389116448660373618),(77,127007485796494),(78,1080984316354281584),(82,1085481323139948679),(84,16711041085),(85,62128313147424),(86,911160443089524823708710445090),(87,247613398103517349159771635746),(88,126456119214201),(89,118761148956823),(90,1625818158386462726),(91,20267163662),(92,614087779435304772843621236768),(93,113263322300587),(94,4401800405194343048591808200441882),(95,74055082110966301847634034),(96,9150639002934877700138),(97,10551947455322220773387),(100,163354645944955315847611964280853858877471),(102,1085482420772519966),(108,792356587435848599388837314592),(109,136896848994336),(110,116562327077014),(111,6125867125758188055375005291511852),(112,15975330754185635553294),(113,279806791407756816896328220704),(114,38884340721807665523239063332728356896),(116,9150666050928168591392),(117,950359589014364275),(118,1121488676729012282),(119,16711647346),(120,386577386038335467288713005502982875488282),(121,15053088154683460649032),(123,282266651374322586111426314255),(124,126456051998822),(125,13356429060913209434171),(126,120409946300555),(127,8523328057208417288223),(128,136905372278937),(136,901329760518984575620118863948),(139,6107562013),(140,1085494517078352041),(144,74962293200719308108980338),(145,12483739679),(147,1085496718316224626),(148,1085496717980836020),(150,14228750536),(153,6715331001493094449206),(156,72846304013928546737995803),(158,8523413689378851078278),(159,12214255649),(160,16174653495),(162,113811735502881),(164,14564294809),(167,284758551601791832739608313890),(176,14942272559708702466054),(177,747785607533317614725862613051),(180,2028377149487147582856308617043978),(182,131956093378672),(183,1855549574513688593),(184,8855364999162297057311),(185,127007485796367),(190,134152364900451),(192,132506923581613),(196,1040455772629549190),(197,16644489368),(198,68462706006797076615649057241429196832),(200,2028471244718340748745637368234018),(205,112163474841735),(206,1035941726030774393),(208,166031557738513),(210,1288047087694594070),(211,1288047087694594062),(212,1288047087694561294),(213,7785453852792479875210),(217,8523382169133691535474),(221,517972787999858726),(223,136905037021384),(226,1121528264315732168),(229,1085497266796888209),(230,954876934013198478),(236,32342455257716895141478406),(239,136903896277106),(241,80273610948643),(247,94018043199622),(249,124804368777350),(250,136903761952921),(252,14905419600110310195234),(257,1823976541990764550),(258,15638012054),(261,132504574402717),(262,194621209362531),(264,131953945624688),(271,8892371075658583056529),(274,113809520967815),(275,1085496716705767610),(297,10994736881380184383498),(300,1040418382992457758),(308,9150666050928169631776),(310,819742553489719320),(313,127007485771918),(314,98968060395688),(341,1482931),(343,132505379938511),(354,11289668611578869784594),(356,34456525915544701768908806),(359,1044962121640100023),(360,1841990940500246534),(361,124257364500594),(363,4125801216374089959042716460785138797541392418),(372,9150404803113427607606),(374,517972786523103285),(377,9187451442237627744406),(380,720663361889706126),(387,517972787932479526),(393,47756739199269914879983646),(402,14564335804),(411,120410617651387),(440,124259512238194),(442,16712081522),(444,69520835506141546326319119),(449,122404993754203550075928582),(454,508963938403745824),(458,1468216364308684806),(479,120408737988662),(484,132505379938449),(487,9187518994034289942662),(492,116562259992721),(494,2211005499581924213504224828604426),(513,43435876941838),(533,573055446647536724749984978595671617896482),(534,1121528814138654798),(535,1117024661197520928),(536,1058470171474780360),(553,1085494517682217105),(554,1040445326866129038),(557,1121528264047124633),(558,10670751777),(559,941365585442832528),(560,1657391190910009447),(561,8892141388778314014750),(562,98967590600871),(567,111838108835827811588194388),(572,120410818887794),(573,14698569842),(575,14161174642),(576,120410684416114),(579,72543149883977557050908698),(581,819698566112215071),(584,202317723697169),(590,16711885004),(591,117108525703282),(593,136904768585927),(594,1040455772965298358),(607,74962034874184199735730190),(613,136905372590284),(614,1072131036055869354087543136306),(621,1058456975187476648),(623,1558296054712582170),(627,136904768684149),(630,102265050841121),(631,120410617364555),(635,1837523629790265373),(636,3948013102772724670478),(639,1585333594590093344),(640,247615815364689620277586534426),(641,16321753051493542756696070),(643,43432857034774),(645,1085481322938507406),(647,66196436765362096076742670),(648,131952066560054),(649,193520221224992),(654,194620672491619),(656,15705333875),(657,129208120270962),(658,15705358563),(659,15436898419),(660,43432857034778),(665,132505379864764),(666,1085496717980942542),(667,1058470170803470504),(668,136905372664015),(671,1117024664419754118),(681,8855274924974552252467),(683,1040455772629549224),(691,1017933924792713330),(694,13282196226605859799080),(696,8892371094353166696562),(700,747790745615525802462866235440),(703,16175161405),(704,1117025214511390835),(706,9150670557827942711496),(707,74962256293718157952106630),(717,132505043869831),(730,15772434605),(733,136905372819570),(735,74962256307208068395270259),(739,490934144315301922),(740,15503917263),(742,560846487607681651635434110030870636412960),(745,1121528809910419486),(747,136904701501644),(748,503677388429974213412066381604505008832546),(752,127007485706263),(753,14295646322),(760,134705409843314),(762,136905372786895),(764,842271545871089778),(765,16712114290),(766,16443416690),(767,1062974317032202355),(771,15168348274),(772,112443752355270242096021554),(773,1666461612217483314),(775,16712040562),(776,981903480251269235),(780,124259109585010),(784,132506923581626),(787,9187577553474769535182),(788,1085496718316396659),(793,1837523629186318408),(798,10604478497),(799,8671010155020405497970),(800,1751918947952836614),(801,1769933346462318598),(802,14942272545964605792262),(803,14315123789751604543522),(806,15089887040847405711394),(807,3449143),(808,508966136822857760),(809,6174670880),(810,3547451),(811,119856365101171),(813,15839436914),(814,3186959),(815,3318031),(817,122414291183437625738649622),(818,127007553347786),(821,31133529438102815655477258),(823,3514653),(825,1472695771055865862),(828,3514655),(831,14647165183078376472610),(832,14794739135668052885538),(835,8043600130098720235574),(836,50180425894264476946820392258879422498),(838,11031603344631304355874),(841,1040451375187173491),(843,56628540162062),(845,4169432579003291844622),(846,2028466292051599846406918072688663),(850,1292563332980850710),(851,3547447),(853,126454441230369),(856,1612345298024710199),(858,8671010166567828144242),(864,3547457),(865,50180385232885341968700090921890496518),(868,1823976542863245327),(869,80273610948709),(870,14351814606019314769930),(871,43985767284767),(875,15975330746489054158865),(876,1035908187906162790),(878,129207314825421),(880,3481935),(881,3514703),(883,1121523315439640691),(890,65287528696793287098974222),(891,3514715),(893,130869909538289826031460366),(894,8855491060922825105507),(896,136355616759923),(898,6174736409),(901,1080944184179867760),(904,7637668203529170501777),(908,3449191),(909,3481959),(913,16711360626),(915,450378656582459409),(916,3416427),(917,1058472916629209118),(918,3481963),(921,15052993574142812094489),(928,2028387050589462625693412484128774),(931,3416435),(932,3449203),(933,175937698529312),(934,143617366974359995321851920390),(937,1053922586415644778),(939,193519952723999),(940,1121516167875862643),(944,517972784979329043),(945,96725207668329622987300878),(947,420),(948,424),(949,428),(950,265738768441663502),(951,91282533294887400533901326),(962,66528037437472),(966,16711590041),(968,127007821758663),(969,136350046289950),(970,11437499269896189689875),(977,136904365719666),(995,136354877718583),(1012,819735405792378934),(1014,837749804301860922),(1015,136905036890226),(1017,927821796849270862),(1028,124256962101362),(1031,1085494517749620880),(1041,16712007794),(1058,14698102898),(1062,136905372663886),(1066,124257364779122),(1073,16711876722),(1080,1080980472493310064),(1082,1121520564311597170),(1087,1121525515335155826),(1090,9150666051479267827827),(1095,118761148637319),(1096,1639370194860736556),(1103,29922832695026112912244742),(1106,136355549462640),(1107,1035930179346415677),(1111,770202407363797126),(1112,1058459725644046478),(1114,129207314407563),(1120,6174736416),(1121,5906235424),(1123,1080950781651853342),(1126,1049465171511754958),(1131,544997684231667760),(1134,3547423),(1136,1360143716006101034),(1137,269902968788123804504984715298),(1146,1360145915297792014),(1150,1017933924591100018),(1151,981898531575742554),(1157,132506923630800),(1160,16712007833),(1162,3514721),(1163,16712040629),(1166,3416379),(1169,120410416455834),(1170,1058470171944542378),(1171,3481903),(1172,120410080534685),(1173,129206643695786),(1176,56628540211214),(1177,3547439),(1178,16712106137),(1180,8634112156672665083962),(1183,136904365981810),(1184,12281397278),(1189,132504909906065),(1194,8633787858466026315806),(1197,132506386399347),(1200,1771058585456223633422),(1203,8634112154473641828406),(1204,1117025214175510701),(1205,17594266599438),(1210,17594266632214),(1211,15772237997),(1214,15839469781),(1215,1080967826968477808),(1218,136355146186807),(1220,16644243511),(1227,129207784136843),(1231,132506923581610),(1235,16376537323),(1236,1040455772025569414),(1237,8523350638987691802726),(1243,127008761307302),(1247,16711524466),(1250,1540205),(1252,58827899101234),(1253,11142315362309506523184),(1258,16376488141),(1260,16711852220),(1267,1504245711217672223),(1268,16711876713),(1271,233649442471950),(1277,129207314784410),(1278,129207784546474),(1281,819734300642762767),(1283,129207314874482),(1286,1504245711217238030),(1294,127007687565462),(1295,114363102093451),(1296,129207784661197),(1297,129207784562893),(1306,32438948806682),(1308,114363102478471),(1310,113260302041103),(1315,13208413754460270772294),(1316,136904701575337),(1317,1121523315976364201),(1318,117108257243250),(1323,136905305284761),(1325,109412029908202684592807978),(1326,517973337956999210),(1332,1121528814205984976),(1334,16376094877),(1335,1666466560019808338),(1337,1121528264315805900),(1338,14698496027),(1341,16175161525),(1344,14094033031),(1350,33853944681719847509622818),(1353,896339319089276680710371368990),(1354,132506655146185),(1356,136904701657289),(1362,127008761110663),(1363,108203325485551235583762470),(1365,1044962120432017577),(1366,7464223873909382567507512227364898),(1367,886435798775119776134854410298),(1371,168229171781655),(1375,13318999609771288756258),(1377,8707921659766699933834),(1378,136351925583930),(1379,1121528813870252205),(1380,127008761258150),(1381,129207314784443),(1383,132506923450569),(1385,120906233092572646318964786),(1388,1666466566462398514),(1389,14698102859),(1391,136351924568119),(1393,9187564043226314096808),(1394,16376537293),(1395,136904701452438),(1400,1121523315976560841),(1401,127008090022023),(1402,136355548889143),(1404,136905372786904),(1405,16712007861),(1407,16711639221),(1412,136905372663977),(1413,7969754636150751019153),(1414,517972784979566618),(1416,16376103021),(1419,132506923434153),(1420,127558852821199),(1423,16711876821),(1429,1085462078800461854),(1435,127558852329607),(1436,132506923630673),(1443,136351656951841),(1446,132506923376816),(1454,13758980284),(1460,136905574113449),(1464,16711876789),(1466,1121528812930728141),(1469,58830449360938),(1477,1819509228529131554),(1478,819754099772031030),(1483,14698496147),(1487,8855274911783164182555),(1489,70427603630808318149271692),(1490,1450157),(1491,7637771781922016583734),(1495,1630427866859126826),(1497,1040445877024710791),(1498,1040455772226896006),(1501,202317723697256),(1508,63779392602162),(1509,3221569574),(1510,810742502202261534),(1513,131955220938833),(1516,132506923630768),(1518,827014676003959742973000204302),(1527,16174776493),(1528,1630362445917470779),(1531,1062978719843827884),(1535,1080977172481056822),(1537,927841589400092687),(1543,3959816221),(1546,129207314800794),(1547,111234457600773039487164461),(1550,517972787932512298),(1555,124806650757288),(1561,120410080764061),(1562,16711819465),(1564,7583793184),(1567,1053941280395296874),(1569,927840490828922958),(1570,1035941176207327271),(1575,1053944579600334891),(1579,62129386946608),(1581,1035926881885814886),(1583,1117019163639873575),(1589,175929444237344),(1591,2914801757321091604502),(1595,413),(1596,91284894117785883143143462),(1602,1288072926284996630),(1604,136905574195431),(1605,129206509478058),(1606,1085496716705767594),(1608,136355146809450),(1611,4026925088),(1612,32438814507037),(1614,416),(1616,432),(1619,891425031574052344718489354278),(1620,136904701575369),(1622,767614100285683726121861111835),(1625,503637843795665278203456558679590902759458),(1629,117276946786431952537042978),(1630,950361788171845811),(1632,132506923434160),(1634,1771058585456223633425),(1639,12684501024),(1645,1085494517279621265),(1646,936862535235256395),(1647,1010270902122921203043815292947),(1649,16711647413),(1651,1504311682318065678),(1658,1288047087694594065),(1663,1121528812259319953),(1666,11807033199946923212832),(1667,131955220398129),(1673,136351656951838),(1679,1855545174051389472),(1681,6678442016945168629896),(1684,1504246261309030431),(1685,1117021362931564587),(1688,16175161532),(1689,136353267761230),(1693,1080962878159519856),(1696,1121528813870252237),(1698,13208386729564038815799),(1699,1080992565912535083),(1700,927843788423381007),(1703,10604445729),(1707,1058470171944542394),(1712,72846414748459278496555184),(1714,1639370192847331371),(1718,124807254859944),(1721,1058470170803527819),(1729,14698586266),(1737,58827831918618),(1738,9150638968851158327395),(1739,120411020255379),(1740,166033839439910),(1746,1747458235386396716),(1748,66196436612234760943820814),(1749,1085497266461343889),(1752,72845344589573134576918664),(1765,8855419042361449373723),(1776,113813212414094),(1778,11142914413086481104910),(1779,16174915772),(1793,1080977170870697999),(1802,58827899101210),(1805,50031738830877),(1807,196819494387753),(1809,14905446625006609326090),(1812,9187564045975429071030),(1820,355814609279770649),(1822,16174768301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136a001c0030245 0xf441c889770232 0x1bec3728a0d1a52 0x2bec148877b0876) (w 0x20b45ec808b1216 0x1272039c56f0fd6 0x88c59b408b87d2 0x35240398000814f)) (q (w 0x2be2039c829033e 0x15441c88da90942 0x35242b780c58a42 0x1cc0008829033e) (w 0xc0b88001011a 0xe4425982ce80e7 0x1b943868d290eae 0x234360874a811b))) (q (q (w 0x2f6448582910876 0x15bc04a80c50b5a 0x2f2062c0010006 0x12746a0841114ea) (w 0x67c062884d0966 0x2f603980010006 0x25da062cba50559 0x1c2c69d80e787ea)) (q (w 0x3d60b68af316e2 0x43e24e862513a9 0x2dc40f980e7184d 0x15dc0878af31b2e) (w 0xfa403a841c81cf 0x2f4c317849d0b66 0x21c2089cafb0876 0x1d8c57389fb053a)))) (q (q (q (w 0x32140d381030296 0x11cc360893311ba 0x1cc0898069011a 0x1ce0008003012a) (w 0x14dc00781ab0a1d 0x2dc451085b501ea 0x15d42bb810f01ce 0x4001809500e6)) (q (w 0x1b40ee8ba2801f 0x2a94062870b01fa 0x10ec5e9844102da 0x7142908a4b14ae) (w 0x1b6000819f0aea 0x16c02b8047090d 0x3f42758b9f03ba 0x67c6a3870b07d6))) (q (q (w 0xbcc2538558808f 0xe3434d84b3041e 0x2a940628047053a 0x11f400081c51496) (w 0x15d403680690006 0xc04a8a570ab6 0x405e800f0a42 0xd7c0ee8022808f)) (q (w 0x71403a85bd0c76 0x15e262862e8047 0x2f4c22080231a75 0x128431740238876) (w 0x15c01180690aa2 0x1484525804715f6 0x67c52b8095001e 0x3e05e80010006))))) (q (q (q (q (w 0x43c2da8b711885 0x2aaa011c57701ce 0x17fc62185b30946 0x2bec1fa84eb12ee) (w 0x365c0458b96808f 0x11c525853680af 0x2bec02b87f307ea 0x310a011c023014e)) (q (w 0x333c671863b0b7a 0x14845258853038a 0x3c01185211532 0x3e0018001017a) (w 0x3c00081df10c5 0xb94546400f8006 0xf442f485ef0b1a 0x24e427484eb08ce))) (q (q (w 0x360c1e48cc11066 0x1d9c3a487eb0b82 0x1dec14882970526 0x1c9c37d84030296) (w 0x20b40cf8d490a52 0x32743948ca10fd6 0x1c141c084fa8047 0x140c25986ff0e82)) (q (w 0xe4401084af05a2 0x2dc27583d113ce 0x55c08182970526 0x24cc0a5815102b6) (w 0x141c3b684030dc6 0x13443b58ca10a52 0xc04a802305f6 0x41c3a04023801e)))) (q (q (q (w 0xa5c149886f0f56 0x141c05b876d053a 0x24cc22d80950a52 0x8c0b880011942) (w 0x3ec5374023801e 0x12744288ae50a36 0x149c414884d0c42 0x1ca43b38749109e)) (q (w 0x11e0018001193a 0x1d040fc838312e9 0x22418c8345068e 0xa461c879f011e) (w 0x1fc4425800108b6 0x8c02388531052 0x77c3134023801e 0x8c000847b0bf6))) (q (q (w 0x48c001c00f0006 0x1ce42e68c96801f 0x2c7c096402398ee 0xc3c2ad8040808f) (w 0x7940f587fd0a86 0x4b202bc7670e32 0x2b6c4f3405b8aea 0x11cc3c840698722)) (q (w 0x1192036c4ad095e 0x7cc09e40738442 0x172426089aa80eb 0x47c03a408b8a76) (w 0x18045e44075822a 0x29e25c80aa811b 0x34417180f7034d 0x364c70a89750cf2)))))) (q (q (q (q (q (w 0x19cc1ca40ab8ed6 0x76205ec10d0216 0xc0c04782c1056e 0x3163b3864f12d6) (w 0x23c18182e10591 0x388a073c04b042e 0x24c402882630406 0x42c08681a30d2e)) (q (w 0x524059800880a3 0x181c004c12d0732 0x39c0d440b39446 0x39e46e86a7034a) (w 0x2c4207ac0931181 0x135c5e485910c02 0x3de64e872909aa 0xae417684d90661))) (q (q (w 0x1d8207ecca10caa 0x3f40fc866b02c2 0x29742c985a707b6 0x1ca43f3881912ce) (w 0x207410c8213193a 0x14640218b7a81fb 0x10e126856708f6 0x24fa083c7590115)) (q (w 0x2dea087c7a3197a 0x1d242f7846709de 0x7cc2c341138ece 0x3a600880e8822b) (w 0x646b28491012d 0x19fc181865d0e62 0xd1c190824b1976 0x1ce468f89330d4e)))) (q (q (q (w 0x24c45e5830d0616 0xbec63b8ca1085e 0x203420f8001053a 0x317c008888b10ee) (w 0xbec56f83111102 0xf2403740e981d2 0x16b432d800708f6 0x150c2ad8062800f)) (q (w 0x220462f87670e32 0x188428c82fb0622 0x11421b406381d2 0x46622b80a1008b) (w 0x22031c01100c5 0x233208fc49d163e 0x48e317862b15b2 0xda2092c08f0d85))) (q (q (w 0x1274023412b85f6 0x288c098c759025f 0x18c2938d57026b 0x17aa09bc063007e) (w 0x19fa09dc5310a56 0x1024448873100ae 0x315c2e5852f04e2 0x31dc39c80410ab6)) (q (w 0x30e418682e7053a 0x13240914041861e 0x1042a9830f0f56 0xfc3b3874905f6) (w 0x1060318589026e 0x10202bc5a30c1d 0x156c27340418022 0xe4423385451792))))) (q (q (q (q (w 0xc0c08184af095a 0x1d9c38c8ca10d4e 0x52c38841238992 0x107c113842c826f) (w 0xd601a8040827b 0xd403185bb0081 0x1060ba8c14806b 0x10aa031c35d1799)) (q (w 0x1d9c186830b068e 0x203443b888b1872 0xd429d85890622 0x50e0088adf057e) (w 0xc3418582931965 0x162406c87c9181e 0x4ec63b86b90a76 0x203415f87670e92))) (q (q (w 0x50c01a8adf0622 0x238c55640d98022 0x10bc39c8d1f068e 0xa7443b880d18ee) (w 0x20e4186830b1116 0x188429d85890622 0xbec01a80d90a46 0x152430840d98022)) (q (w 0x132449a89110c26 0x51e65480468287 0x54601a80d9093a 0x2b0a0a3c1f5028d) (w 0x16cc1f4863b116a 0x4ba0a8c12b02a2 0x16d45fb41598b66 0x36401a86e702b2)))) (q (q (q (w 0x1a4c097415982a2 0x50c3cd412f893a 0x50e06c8035061e 0x16cc0a182bf0c15) (w 0x3643b38749025e 0x5440ac8519006a 0xe414e8022825f 0xe63f588351052)) (q (w 0x30e4186830b05ad 0xd443f80d88287 0x21f201ac12f05f6 0x133465040d98dfa) (w 0x2b4a097c2bf006a 0x5460ec86810582 0x37946cc82650036 0x15742b08c6b0616))) (q (q (w 0x2abc4198835042e 0x1fac41688311272 0x24cc63b86b905f6 0x1d9c3a487191942) (w 0x85c0914159806a 0x56415f887b0f52 0xc441878887006a 0xdac4e5415f806a)) (q (w 0x2ab20b2c2bf1392 0x21f407c829d138a 0xd0c1a2834702ca 0x57c12689c9003e) (w 0x1ce417d8159057e 0x44650893318ee 0x7e0f3801e81f3 0xe2c29d84a50071))))))) (q (q (q (q (q (q (w 0xc3c3cd8ac5028e 0x3e429082fb0622 0x248c0e24039806a 0x83c4db8d3282b3) (w 0xa741888d99031a 0x7c63b87390a76 0x10bc1a38ca11266 0x324457a824d05f6)) (q (w 0x220a0afc52105f6 0x1d2415f813b0286 0x3284499801f0ece 0x35c04686368287) (w 0x85402585a30c82 0x366447a8647155a 0x31dc39c829d061a 0x7c3b387490276))) (q (q (w 0x2c341268ca11266 0x27241a383450686 0x3dc07a404b857e 0x1484578815910c2) (w 0x2c3c5408d8296 0x1f1404688530342 0x27241a183490096 0x186c0a1824d161a)) (q (w 0x3284499853b02be 0x4ac01a80f9057e 0x338a01cc0110072 0x12e3d1810f05de) (w 0x1942046c03905f6 0x2b7a02bc0a900ae 0x2a641a803901b6 0xd4292808d15bd)))) (q (q (q (w 0x17ec5b480ec81af 0xe427680d715be 0x5841ee40a98152 0x8346c980c1003a) (w 0x7e4389821505fa 0x19340428d99155a 0x21dc695830b068e 0xc4461c8c91061a)) (q (w 0x1ce4499801f053a 0xd417d8c771942 0x3a429d80a90072 0x21600882fb114a) (w 0xd0c64b830b0b8d 0x164c2d184050fde 0x36c4418d4717e2 0x32744998729003e))) (q (q (w 0x146401c80a91942 0x4401a8085011a 0xa6c005878e8073 0x386c0218864810b) (w 0x22040b280850f92 0x20e409582fb0af2 0x32844998d2b110e 0x34ca021c0350622)) (q (w 0x6840c588f502e6 0x24cc005878f0536 0x20e409582fb1942 0xd41888d2b110e) (w 0x4e443240858086 0xa440978d051c2a 0x1f2460783491c36 0x31dc35c8043010a))))) (q (q (q (q (w 0xc4441c88871a56 0x10e01c803505f6 0x27245f882b302f9 0x18e431a83430b46) (w 0x252c09685fd010b 0x44021408d99b6 0x2a655f856c8087 0x306123829311c1)) (q (w 0xe42e089390bb1 0x1c6441687eb0c36 0x24cc06087670e92 0x20cc41880431942) (w 0xbec292804b006a 0x292206bc043006a 0x38a457185b7093a 0x3a4290882281d3))) (q (q (w 0xbec06b80ed8ade 0x35e0218039006a 0x85c0b281230f51 0x3de15f8ca11266) (w 0x8543fe889f00b1 0x55c0ad8cad068e 0x21ec1268d931392 0x1a9c499861b01ee)) (q (w 0x4ec64e87291942 0x3e63b38749057e 0xbe207bc30f01ed 0x229c47a81d500f6) (w 0x364c4e4814b06d6 0x174c07b887b0f4e 0xc2c187830d01f2 0x5042e08035057e)))) (q (q (q (w 0xe406b8ca11266 0xbec292804b0086 0xbec0768043006a 0xd60218039006a) (w 0x22a01cc0c10bb1 0x29ca021c5d7070a 0x514058408b8716 0x1ce405640d78fca)) (q (w 0x3de63b842f01db 0x2072076cc7701d9 0x3e641280f781ee 0x1f9c40c813f1042) (w 0x30e2087c589006a 0x1f2c3ec87dd01da 0x3b600087e10fca 0x355c01e804103e5))) (q (q (w 0x16241b380ec8083 0x406b40ed821e 0xd9c08780ed01af 0x307405c40ed821e) (w 0x18cc04b84b5009e 0x169432f80a702de 0x2eec32681f911ea 0xd141a387391266)) (q (w 0x32842ae82190426 0x10bc14e8bcb18ee 0x313c412881d103e 0x1f9c40c813f1042) (w 0x420f80351022 0x47401b404f81da 0x1ec29f88c70076 0x2f2c499820f11ea)))))) (q (q (q (q (q (w 0x93465088d70f26 0x1f443ef87dd053a 0x3b400087e10fca 0xde0278367009e) (w 0x1f92022c43b0089 0x401a87cf033a 0x149c05f8636809f 0x325c31085ad0686)) (q (w 0x27c01687730536 0xdc058804f0056 0x401a87cf0fca 0x16442d185848057) (w 0x1dba016ca3907a2 0xac027807b013e 0x1f9465089330162 0xae00080350f9e))) (q (q (w 0x4cc0db81d50315 0x3c4289404f806a 0x303c27a8155022e 0x1dac48a866f0692) (w 0xba402288c2812f 0xdc04b87b7009e 0x205c40c87e71022 0x10601a802b0082)) (q (w 0x385468281370f31 0x13c3db8349063a 0x1ae401a88251022 0xc74136404598ee) (w 0x10440f8045104a 0x19aa020c0350056 0x32c145828d0496 0x1fa414d8345068e)))) (q (q (q (w 0x28405187791a0a 0x1ae4499804100f6 0x20440158c771942 0x10601a881d1032) (w 0x1ae408c857f1a09 0x12cc447404598ee 0x207c016843b1186 0x1ca40528045189e)) (q (w 0xdc01a8c9d0082 0xae01583670056 0xd401580d7027d 0xd4015813f06ce) (w 0x315c2048d648057 0x14742f5861f1776 0x193419087130e6a 0x1ce449987490d12))) (q (q (w 0x1d9c1a283470636 0xa7461c8c771942 0x1f84314872a805b 0x1f642c4872b005a) (w 0x1f4401a853b0f96 0xde000802b0fca 0x30e449983450101 0x2eba020c29d1942)) (q (w 0xe8c332816307a2 0x24cc394843b049a 0x1f7c6508c9d1186 0xac04987d1006e) (w 0x204201bc0110002 0xd440c87e7005a 0xc6c2038190805b 0x1e1407a8245068a))))) (q (q (q (q (w 0x205c0208c39014e 0x162429d802d0d6a 0xd440c87e71022 0xac01a8821104a) (w 0x1722016c03706ce 0x11601a802b00ee 0xb6016802b024e 0xb60168367006d)) (q (w 0x1fa4240817509d1 0x1804038404f807a 0x13c40b84f1010a 0x1ca421d84071766) (w 0x31dc64e88c30eaa 0x204429d804101ea 0x24c01b88190fce 0xac0228035104a))) (q (q (w 0xb401a8c4f103e 0xdc22e803706ce 0x355c09a802b806a 0x36c015402d8a4e) (w 0xac016803e806f 0x322c1e788ae808b 0x1242eb810707ca 0x13e07f88608093)) (q (w 0xac1b480270091 0xf942eb4071808a 0x148c52588750a6e 0xac1b4804500e2) (w 0x1d343a78608808b 0x1c604780890d92 0x30e4014874705ce 0x24e43f680cb193a)))) (q (q (q (w 0x186c01a87eb105a 0xac013809d008a 0x128a049c03d06d2 0x10dc1f1812d0782) (w 0x13204fc3d9039a 0x4c3c1824d0196 0x7c06f809f0f12 0xd1c03d80830112)) (q (w 0x30e43b68933068a 0x27414e80351942 0x22c1b4803d004e 0x4e049802b008a) (w 0xd0c3e889c51525 0x327461c80130e52 0xac013809d008a 0x17ba009c03d06d2))) (q (q (w 0x1c403f846d01a2 0x30e4014874705ce 0x1f4449c882b193a 0xd43f5882d106a) (w 0x136022802b0c36 0x151462b83af0729 0x1c6433581f90ac2 0x1b2432186d10ece)) (q (w 0x1ce40488089011e 0x116c3d4408b98ee 0x55c6c98975020a 0x37a049c02b0586) (w 0x1db417383470116 0x107c01a829d1872 0xcba045cca11266 0x3646e580530192)))))))) (q (q (q (q (q (q (q (w 0x22c4378d471106 0x2474499801f0126 0xac30d8c9d1942 0x4c026804506d2) (w 0x193466f866a80a7 0xd1c109874707b6 0x2f2c64e8b7b05ce 0x1f7c14e824d192e)) (q (w 0x1f843ee89550fae 0x13402987cb0fb2 0x4c022802b0c36 0xd141a3807c8027) (w 0x30e412680ab1796 0x1b640f186cb053a 0x23f404e87530fda 0xac0138035007a))) (q (q (w 0x36c41a404d8a4a 0x372c51a40538056 0x1e8c15980db1a8e 0xac02680530a4a) (w 0x136009804506d2 0x4c02680db0fc1 0x1ec02140138056 0x20b441a8029009b)) (q (w 0xac6508933003e 0xa74026876c80a7 0xac013803d013a 0x24407f80e4804f) (w 0x1ce429d8035053a 0x14c013804f18ee 0x4c6508933003e 0x1f7a013c369008a)))) (q (q (q (w 0x1f2c3ec87e101c6 0x4c29d80270fa2 0x4e0088045006a 0x230c21d8b750939) (w 0xac00985390966 0x250440840138022 0x9e009819f006a 0x3f41e88929102d)) (q (w 0x32645e58b7b0f6e 0x259c627881f053a 0x11600980351042 0xb402283670025) (w 0xdc2884027804e 0x9e0138013006a 0x322c31789d900b5 0x10461c82430686))) (q (q (w 0x2044015853b00ee 0xd441088190fce 0xd9c013802b10fe 0x313c020402d8026) (w 0x20443f388191042 0xb4013853b006a 0xaa013c01306ce 0x3224292402d827a)) (q (w 0x213403b85fb0096 0xb401a802b083e 0x11740098367004e 0x1f3a009c0350026) (w 0x9e0098035001e 0x1f84220829d0625 0x9c001802b8faa 0x27a462b40038026))))) (q (q (q (q (w 0x1e144128077053a 0xd4410801317fe 0x1e144068022804f 0x9a011c441053a) (w 0x2092013c00306ce 0x4c01a8bff0f0a 0x2052016c00306ce 0xb4009803500ae)) (q (w 0x14440018367004e 0xe0088003006a 0x168c585897d0395 0x18844b48a93179a) (w 0x348c23187d10a4e 0x1f3c058803b023a 0xc64e8729006a 0xf22013c0010fca))) (q (q (w 0x66a016c003149a 0x9c01680c7005e 0x47469184631b62 0x1f9400180b10076) (w 0x9e01a80010f9e 0x14845e68a950415 0x1f3c10f8d3117de 0xb60008003006a)) (q (w 0x87c016835f00c5 0xd400087cf004e 0xb7c040402d8006 0x2341488463192e) (w 0x32743b48729124e 0x1f643e58003006a 0x1f4412c824d0a76 0x1e4c0008027005a)))) (q (q (q (w 0x76c3c940278002 0x2ba013c001004e 0xc6c1a384b9096a 0x100c64b88c3062e) (w 0xa6c3ec87cb0fca 0x1dcc51e87d50886 0x9c00087d10026 0x230421e80f2804f)) (q (w 0x193427f84f70ca6 0x245418b831b0526 0x1f2c3f2876b192e 0x1f543e883490fb2) (w 0x9c3d880130002 0x3a000c0110002 0xb84546400f8026 0x164c02c83d51392))) (q (q (w 0x2554549824d1c3e 0x174c31082610fbe 0x1f4430d80030b82 0x1f743ea87d90f96) (w 0x1da438d8c9d0e52 0x3c00085270026 0xc4df85d2804f 0x9e00780270002)) (q (w 0xc2e980cd158d 0x440078001004e 0x3e18b85c68003 0x205c49487b7181e) (w 0x164c52d840507a2 0x259c40f8c4f17e2 0x20943b4872d0c42 0x20443f38815103a)))))) (q (q (q (q (q (w 0x4c2938003006a 0x1b2013c00106ce 0x1dc380818b0236 0x9c0008003006a) (w 0x2f72013c00106ce 0x21c22183431a62 0x1edc00587791a0a 0x1da404b86b90dc2)) (q (w 0x206440a881718ee 0x4c01a88110fce 0xd9c01380030002 0x2006c00d0002) (w 0xb609f802786ce 0x12bc043844319cd 0x2054005811b0ef2 0x403b80350026))) (q (q (w 0xbe01a87690dc2 0x164c20285c7192d 0x207c6278bf100b2 0xc6418a862112ce) (w 0x1da4396802f0f32 0x15430d85c10a4e 0x440c87e71022 0xbe01a8003001a)) (q (w 0xc01a807715f1 0x3457c802e806f 0xd9c01a80770006 0x3ec2f4402f8002) (w 0x18043108967103e 0xc04b88170c56 0x1dc40c87e70a4e 0x1d9c3a487690e5a)))) (q (q (q (w 0x34408802f0f6e 0x41b38035027e 0x41b38036805f 0x230a006c02f001a) (w 0xd14146831d002e 0xa6c18d84430342 0x20643bc8d05010e 0x31dc33086b9104a)) (q (w 0x20440058ca11266 0x401a8013102a 0x3401a83be8017 0x204404b88168027) (w 0x4c01a88190fce 0x9c01a800b0f6e 0x16ec005c035005a 0x212001c003001a))) (q (q (w 0x207c3b4872d0bf6 0x2044006800b0006 0x60008367006a 0xd540004003863e) (w 0x3612b80008017 0x2009c25b0001 0x5ec00040178bf2 0xb60bc8000804f)) (q (w 0x2017c3390001 0xd04000403582d6 0xee1ad8000806f 0x2020c00304a5) (w 0xd94000404586c6 0x13619e80008097 0x2027c33f0001 0xcd400040538666))))) (q (q (q (q (w 0x166565800080ab 0x2ada02dcaff0001 0xc63c40638006 0x20642a800080fb) (w 0x2042cd730001 0x35b40004087866e 0x23616980008117 0x2049ca6d0001)) (q (w 0x30cc00040979c7a 0x27e4bf8000813b 0x2050c2110001 0xc162400180c2) (w 0x146001805080c3 0x1c2051c00301cd 0x2ec04e40038006 0x259c2f740718076))) (q (q (w 0x27608580d101a6 0x29606e8b5d09c9 0x1402055cd951101 0xec3e484f502a6) (w 0x2c640688770686 0x19e40d3801912e9 0x9c36c40198ed6 0x18f42174027805a)) (q (w 0x3da05dc3430076 0x7c0488c5f0622 0x31dc39c829d1b32 0x90c05fc769124e) (w 0x1aaa063c8a50b12 0x249c121829d11c2 0x2294063813f0ed2 0x18ec13b85be818f)))) (q (q (q (w 0xde205dc0c70176 0xa746cc828b11c2 0x32603f889e818f 0x2292028c051034d) (w 0x3362c480bf817e 0x492028c05112d5 0xa7401482e7050e 0x32c11588a50276)) (q (w 0x42da82b304ea 0x79c2178343006e 0x344c3a38927019a 0x2ec2938c9d0ed2) (w 0x7e411a8bba819b 0x16fc31d82610b46 0x23c04480cb0406 0xb9c04880290002))) (q (q (w 0x10bc14e801f0686 0x1da44938c770e72 0x2ec0668d13114a 0x288c08f40bb968e) (w 0x149c47080c70f4e 0x32c36140cd853a 0x90c14380d18002 0x2ec187830d019a)) (q (w 0x23c61c82e70686 0x249c00f8ca10df6 0x1ce414e80910ed2 0x305409840cd98ee) (w 0x33440a80d79446 0xa7405d85270916 0x994346807c819b 0x85c470830d00fb))))))) (q (q (q (q (q (q (w 0x162406687dd0f9e 0xb9c3b48927003e 0x1ce414e80911872 0x169c06440cd98ee) (w 0x18045dd885d0bd6 0x47c49a855b1246 0x23c61c82e71222 0x7c65086fb0112)) (q (w 0xa740488769124e 0xc0417e8c770e72 0x3664063887b0f4e 0x1da4493824311c2) (w 0x31e186830f053a 0x1c940fc8217182d 0x406582030d86 0x2ec30d830d018e))) (q (q (w 0xb9c1a18c9d0e8e 0x22404780cd1872 0x249c00f8ca10df6 0x1ce414e80910ed2) (w 0x35408940c798ee 0x44ba88170486 0xc065809d00fe 0x1bec0638967103e)) (q (w 0x1d1c65080bb0c36 0x1da4493801f193a 0x24461c82e70686 0x33463b8739053a) (w 0x90c00d80d08007 0x85c4708931061a 0xc3ee87cf0fbe 0xd0c1738091019a)))) (q (q (q (w 0x249c61c829d003e 0xe63b87690e72 0x19e402880d71c05 0x201405d85270ed6) (w 0xc43e88210fc2 0x1c6c01c407f8b12 0x32743b48747124e 0x21f403f80d91106)) (q (w 0xc402886f1042 0xe00880bb0c36 0x267c2d680550c75 0x317a01cc0030a4e) (w 0x10e43f8407f8622 0xe4429683d1029e 0x146c18381bb16f6 0x1a5c03d8095130a))) (q (q (w 0x6ec29681d88177 0x14404e810d052e 0x1dac33c896b1262 0x79c3b3830b0e92) (w 0x21dc05585d8818f 0xa0c64b831104ca 0x170405d81e7018e 0x1d9c3a487690e36)) (q (w 0x2ee03f87c70157 0x18ec1a1800f192d 0x29745bd85a3080a 0xa1c14080e0801f) (w 0x1a7c03085ea8193 0x76400285030c0a 0xa0c4b5809d0042 0x93c3f387670e92))))) (q (q (q (q (w 0x150c2b28547103e 0x259c65088190192 0x18640e87690e36 0x1bec40a807b0a15) (w 0x151c1c880610916 0x1b5c3bc800f0192 0x20744b38825103e 0x328405d87e71032)) (q (w 0x344c007c7690e36 0x2d3201cc0030072 0x10b40df848b0522 0x60409485ad0ba6) (w 0x30fc67f885080c3 0x36ac3ba40bb8f12 0x14b40a785a30fe2 0x2ec6a2830714ba))) (q (q (w 0x238404a80830522 0x1762066c2170d2e 0x146c6a280c10a5a 0x31c04a80830176) (w 0x170410b80cd03ce 0x1da438d89270c36 0x1e9a041c7670e92 0x33fc4278e390202)) (q (w 0x219c62d86d70f0e 0x32840a080830ffa 0x10143208da48107 0xa3c52e8b7b0432) (w 0x2d205dc769124e 0xa041838ca70726 0x7414b82930176 0x141c04a848b019e)))) (q (q (q (w 0x259c40f884d0a52 0x20c3f3881d00ee 0x1da438d861b0b82 0x1f3c0a08b2a8107) (w 0xe430d80610106 0x142001c0030a4e 0x249c3b58679016e 0x25469940398ed2)) (q (w 0x8cc12380a880a3 0xa030c9310d2e 0xa0c05f40038022 0xaac01b40a98b12) (w 0x2c0548bcb0486 0x162401c82170006 0x7c43b86c28073 0x16c01c87c68153))) (q (q (w 0x1f46cc40398006 0x1f614e8c39061a 0x1f643ee87e1042e 0xc16f80390f96) (w 0xe62c48769124e 0x168c318855b0b95 0x2b441289170c2a 0xa7461c88190fce)) (q (w 0xe440e80771042 0x31dc39c80030b12 0x2d61d980bc8073 0x3146a28307049e) (w 0x36641b5841f0122 0x229400f830d1922 0x2c671842f04d2 0x1c6c4938c770e72)))))) (q (q (q (q (q (w 0x2202048c2170ed2 0x30e4188834319c6 0x17ba048c09110fa 0x764160830301a6) (w 0xa746cc89310036 0x255410b8d450ac2 0x1f643ee87e10fbe 0x1c6c49382df0122)) (q (w 0x1d9c3a4864f0ed2 0x10ec66e8b7a8123 0x291c46b82870722 0x1ec3b4871b154e) (w 0x2ec67188248177 0xa414e83431806 0x20844b3881f1872 0x1f9c40c881d0f9e))) (q (q (w 0xe600180390122 0x1e52048c9ef0ed1 0x29ec00140bf8216 0x16c3e340c58072) (w 0x2ac68940c78006 0xc063821700b6 0x19aa063c0c50072 0x25ac1278247013a)) (q (w 0x1da44938091051a 0xc1a066c7670e92 0xf441c885930192 0x280c22b8435086e) (w 0xb7c066807b1806 0x20643b4872d1942 0x207c4b387cf103a 0x19ac01085468193)))) (q (q (q (w 0x69c04e801d0406 0x1c6c3b5867912d6 0x763b387490ed2 0xa14141814f0a8d) (w 0x3241498b8b003a 0x20743e78967103e 0x1c6c06387e71032 0xb7c01c80c50ed2)) (q (w 0x338c5a3401d8006 0xe001801d0016 0x76293804f133d 0xc3418583010d85) (w 0x21f4635829d0043 0x7ba01cc7fd10ce 0x4c40168925044a 0xb629389971446))) (q (q (w 0xc4414e830d0151 0xb4452842f0616 0x1ae400c8039042e 0x40c3b4892718ee) (w 0x69c03d89750216 0x52c00e876b0cf2 0x994020404f8006 0x1b243478d9918d6)) (q (w 0x13c6228e030fe2 0x249c08581a70112 0x1da44ba86790d72 0x14a400e876b18ee) (w 0x1062c480030296 0x604027c3111655 0x249c185807d0fc2 0x1f643e585890ed2))))) (q (q (q (q (w 0x149c02087dd042e 0x2b401688248083 0x40c0d3807b1872 0x25d440a86790e72) (w 0x52c294876b18ee 0x1f3c40c87e70b12 0xc00e8821103a 0x157c05e401d8082)) (q (w 0x150a016cd45060e 0x201406c86b1016a 0x10610b87690e36 0x137c27a80350f81) (w 0x9c1e888ff0db2 0x166c21a8437143e 0x213c3c3803908ae 0x53c18340278296))) (q (q (w 0x2ac02d8082806b 0x85c0164039842e 0x21ac185807c805b 0xe4020801f005a) (w 0x1ec0448027042e 0x14a400c81a7013a 0x1ae40a5897519ea 0x328446e893318ee)) (q (w 0x1d2438c876b0dee 0x8d40a840198ece 0x35143a4801b0622 0xd412387670e32) (w 0x18200dc2170616 0x6c146829d0622 0xecc65089330616 0xc1c3b387191a8a)))) (q (q (q (w 0x1f643ef8955042e 0xc00c87dd0f96 0x2ec3044019803a 0x30e414e806305ce) (w 0x3a00dc7670e92 0x259c00d88210a72 0x205440f881d00ee 0x1b243a786a10a52)) (q (w 0x1d9c3a48975013a 0x2374001814b034e 0x1f3c3f3801d1942 0x8461c40038032) (w 0x9cc42588531a0e 0x1ec4ba81030216 0x24cc00f8095011e 0x10c442400f9942))) (q (q (w 0x1c9460b81f88033 0x403887ba8037 0x198c065814d1092 0xd0c671801b0d92) (w 0xc4461c830d0616 0x25442588531a66 0x7c46e8c770e72 0x68c0a58ca11266)) (q (w 0x76322801a8003 0x14ec00780190001 0x603d85210006 0x21dc0ec8b8b0511) (w 0x861858311061a 0x84013c20f136d 0x3284499808f0d92 0x2fa010c52101d2))))))))) (q (q (q (q (q (q (w 0x32843538021004e 0x17844ba40218a42 0x7a40f28cac804f 0x1ec013802103ce) (w 0x324465086a71266 0xc00080e900a2 0x1e40c440018a42 0x2e2a00cc0190043)) (q (w 0x80c14e830b10de 0x42c147828d049e 0x24cc05b896b021a 0x9e4b583011942) (w 0x9c441886b0051 0x9e6508933016e 0x11ba016c3010519 0x212c39786eb0222))) (q (q (w 0x227c298837f0702 0x93c0ec86cd000a 0xa5c180828f0616 0x9c2e0802d0526) (w 0x327439487670e92 0x24cc05b810d0216 0x9ca002c96b1942 0x40c64880050042)) (q (w 0x9c29080e912d6 0x344a000c0030002 0xc000852101d2 0x64000802b000b) (w 0x62908003000a 0xe44034868713cd 0x25ac0818077095e 0x2c30b8638800b)))) (q (q (q (w 0x16e42db8b8d025a 0x1440a84531b56 0xa440d38cdb0296 0x38433c86e30ef2) (w 0xc3b58ca10e4e 0x207c40c87e70f9e 0x1f9c01440058002 0x66410800b9032)) (q (w 0x1600087cf000a 0x1dc00285c91805 0x13a000c0030002 0xbf465940058282) (w 0x24cc3a4826500fa 0x1d9c048830d0616 0xa741888ca11872 0x1f643e585890a76))) (q (q (w 0x143f080030002 0x16002802a8043 0x1ec00280431a25 0x34ca002c0030042) (w 0x160403640218a0e 0x21dc65940278e02 0xc2c17f8749101a 0x1d9c14982970622)) (q (w 0x14ec69985890916 0x400280030042 0x4b402a892a8057 0x18d4309895b186a) (w 0x16b401580e914d2 0xda01ac0030002 0x3ac04f8d3b001a 0x13243c68a49095a))))) (q (q (q (q (w 0x69c14e814b0f56 0x23740818109005a 0x4650896b1266 0xac0018035000a) (w 0x51c02c8848801b 0xc2c00d879f0cc6 0x23740d1830d061e 0x32840078c390e72)) (q (w 0x212c30d853b18ee 0x3470180950fe2 0xc00080350056 0x16432b400d800a) (w 0x402185d70092 0xb200dc00d0006 0xa744b58ca11266 0x26c4c4402b914a))) (q (q (w 0x4314802b00f6 0x6c00680050006 0x2c24045863a800b 0x2c41085ad01d2) (w 0x1f3c03b80011806 0x11a005c003000a 0x1ec50188b108aa 0x2c29c88210052)) (q (w 0x20643f387cf00ee 0x2e0018001000a 0x14d436785491671 0x40c25780270722) (w 0x205460180190a0e 0xc00087cf00ee 0x1dc2e480050016 0x1bd2000c003000a)))) (q (q (q (w 0x8e42ab40038966 0x140a002c9b71632 0x33c0ae82d10e66 0x602280008017) (w 0x14b42978bbb10dd 0x661f98084801b 0x34ca000c0110001 0x46134853b0046)) (q (w 0x2ed2000c04b0001 0x117a00dc0010a46 0x2c5c567859f0792 0x309c2fe85f100aa) (w 0x29ec04b89a70c76 0x42d680070a6a 0x1e7c1878814800f 0xdd402b80a08047))) (q (q (w 0x353c011818b0002 0x2a542f884a88047 0x24c2b88533073e 0xae0518ca0804f) (w 0x8e02580450045 0x62c016c001007d 0x1cc4d44035808a 0x16d4218839b1592)) (q (w 0x11429188090c32 0xe9c31f40378002 0x642da801704ea 0x429180370102) (w 0x1fbc02a8c8c8033 0xde00085ad0996 0x242c03780250409 0x178a012c5ad0b0a)))))) (q (q (q (q (q (w 0xabc698803980a6 0x640008037004a 0xde022818a804b 0xdc00080db0141) (w 0xabc01c8324806f 0x17d40c540398002 0xfe0118037008a 0x5a020c00106e9)) (q (w 0x11ec1b880331502 0xabc0208121007a 0xfc2928607011a 0xd40118001006e) (w 0x213a011c04b1a9e 0x465085070146 0xae000802a8067 0x52201ac001140d))) (q (q (w 0x423d80350dba 0x317c63740358046 0xde14e8d330622 0x454096801313f9) (w 0xc404686070036 0x4e01680010a46 0xe440a480670011 0x1e3c03d85471162)) (q (w 0x28c66289610e3e 0x4011888118be 0xdc05985190622 0x6e000829d0046) (w 0x378405e807b0185 0x151c2a183910abe 0x1a5434c87190cf2 0x203462f886511c2)))) (q (q (q (w 0x90c188841f1102 0x2cc00a85191916 0x400d81030022 0x4c01680350046) (w 0x206407c4015853a 0x4c2c480150fce 0x22940168d13005a 0x183a009c045005a)) (q (w 0x26200ac5ad0002 0x5400380010032 0x71c0098035004a 0x1e022802d1a26) (w 0x1c8a009c03b01dd 0x4200ac0230002 0x4600080a100d6 0xc2c047801d001d))) (q (q (w 0xc44014830d10ca 0x1ce4006842f0a76 0x1da4493801f18ee 0x3e00a8011114a) (w 0x2872008c001077d 0x17c5d3807508fe 0x8c00086650136 0x10ec5ff844b0ef2)) (q (w 0x3c41288210f0a 0x134274400f802a 0x6ca00cc00108f6 0x11e404385711bce) (w 0x3c000847b0032 0x1bd428484be8033 0x15c404a83d70d3a 0x221c43280b110ae))))) (q (q (q (q (w 0x29341888877101a 0x8400080230206 0x3c00c8007002a 0x22c154880e8037) (w 0x130c2b880391ac2 0x8c00285c90292 0x1c00d80058002 0x4400cc019001e)) (q (w 0xec24f80268023 0x300c40a84f90f6e 0x207c0008023000a 0x640088817000e) (w 0x1a946424005801e 0x211401780a4801f 0x1fc00740118206 0x41b882b31a66))) (q (q (w 0x11ec00880070a4a 0x149400083710c0e 0x3e0028015000e 0x3c01e805d002d) (w 0x8c000847b06e2 0xefc00380050a4a 0x1424001400f8002 0x25425f83d70d3a)) (q (w 0x2034443886510ae 0xcc188810310ee 0xac06081688007 0xc34440830b0112) (w 0x3400f83110052 0xc09080a11922 0x249c63b87390002 0x5400280070ed2)))) (q (q (q (w 0x1940054003801e 0x20540d3896b07ae 0x1b8440c87e71806 0x169c057400b8ed2) (w 0x29c05c8461096a 0x2841ff831b062e 0x181c00581210012 0x1f9c29280230002)) (q (w 0x205c412881f1032 0x19e463b8739103a 0x1400380030ed6 0x54689800f002a) (w 0x40094003808a 0xa000c0030c7a 0x1140008d13038e 0x96))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h23 h28 h32 h48 h55 h59 h61 h95 h96 h97 h107 h110 h112 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4007,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z906 82),(R u34 Z1906 34),Z2965⟩,⟨⟨(R u23 Z306 23),Z4156,(R u23 Z306 23),(R u23 Z306 23)⟩,(R u23 Z1130 23),Z2109,Z3491⟩,⟨(R Z510 u66 66),(R u28 Z1349 28),(R u63 (R u48 Z2392 48) 63),Z3756⟩,⟨Z668,(R u34 Z1726 34),Z2695,Z3908⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4046,(R u1 Z103 1),(R u1 Z103 1)⟩,Z953,Z1962,(R u28 Z3091 28)⟩,⟨Z335,(R u32 Z1197 32),(R u107 Z2198 107),Z3560⟩,⟨(R u107 Z548 107),Z1452,Z2513,Z3793⟩,⟨Z729,(R u107 Z1781 107),(R (R Z2752 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨Z185,Z4093,Z185,Z185⟩,(R Z1021 u92 92),(R u48 Z2019 48),Z3317⟩,⟨Z401,Z1251,(R u107 Z2252 107),Z3619⟩,⟨Z613,(R Z1498 u125 125),(R (R Z2615 u55 55) u59 59),Z3831⟩,⟨(R u48 Z784 48),(R u98 Z1828 98),Z2859,Z3955⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4129,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1076,(R Z2061 u112 112),Z3392⟩,⟨(R u65 Z443 65),(R u28 (R u18 Z1290 18) 28),(R Z2302 u61 61),Z3684⟩,⟨Z637,(R Z1547 u96 96),Z2654,Z3880⟩,⟨(R (R Z828 u96 96) u112 112),Z1877,Z2912,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4011,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z912 82),(R u34 Z1917 34),(R Z2991 u62 62)⟩,⟨⟨(R u23 Z314 23),Z4162,(R u23 Z314 23),(R u23 Z314 23)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u34 Z2122 34),Z3498⟩,⟨Z518,(R (R Z1391 u92 92) u123 123),(R u48 Z2446 48),Z3762⟩,⟨Z694,(R u98 Z1737 98),Z2700,Z3913⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4053,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z969 u87 87),(R Z1984 u55 55),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R Z349 u87 87),Z1227,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3589⟩,⟨(R u107 Z557 107),(R Z1468 u31 31),(R Z2539 u97 97),Z3803⟩,⟨(R Z749 u31 31),(R u107 Z1792 107),(R Z2778 u62 62),Z3935⟩⟩,⟨⟨⟨Z194,Z4104,Z194,Z194⟩,Z1032,(R u48 Z2029 48),Z3325⟩,⟨Z405,Z1260,(R u107 Z2259 107),Z3635⟩,⟨(R Z617 u92 92),(R u32 Z1503 32),Z2623,Z3837⟩,⟨(R u48 Z790 48),(R u98 Z1838 98),(R (R Z2880 u55 55) u64 64),Z3959⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4142,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1083 18),Z2070,Z3427⟩,⟨(R u65 Z450 65),(R u28 (R u18 Z1302 18) 28),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3691⟩,⟨Z648,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2670,Z3884⟩,⟨(R u18 (R u1 Z838 1) 18),Z1886,(R (R Z2933 u59 59) u61 61),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4034,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u23 Z922 23),(R u98 Z1932 98),(R u126 Z2998 126)⟩,⟨Z318,Z1182,(R u34 Z2134 34),Z3536⟩,⟨Z539,(R u32 (R u28 Z1401 28) 32),(R (R u48 Z2456 48) u64 64),Z3773⟩,⟨Z703,Z1746,(R (R Z2724 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4059,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u28 (R u18 Z981 18) 28),(R (R Z2005 u111 111) u119 119),(R (R Z3123 u92 92) u128 128)⟩,⟨Z378,(R (R Z1233 u87 87) u96 96),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3596⟩,⟨(R u28 Z575 28),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3813⟩,⟨(R u95 Z758 95),(R u34 Z1801 34),Z2783,Z3940⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4109,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1043,Z2041,Z3335⟩,⟨(R u1 Z420 1),Z1277,Z2276,Z3644⟩,⟨Z621,(R Z1525 u62 62),(R (R Z2641 u119 119) u123 123),Z3849⟩,⟨(R u48 (R u32 Z796 32) 48),Z1852,Z2897,Z3965⟩⟩,⟨⟨⟨Z287,Z4146,Z287,Z287⟩,(R u18 Z1094 18),(R Z2088 u43 43),Z3458⟩,⟨(R Z483 u2 2),(R u82 Z1322 82),(R u48 Z2330 48),Z3733⟩,⟨Z653,(R u32 (R u28 Z1623 28) 32),Z2679,Z3896⟩,⟨(R u82 (R u65 Z864 65) 82),Z1893,Z2946,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4042,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u23 Z936 23),(R u98 Z1944 98),Z3015⟩,⟨Z328,(R u23 Z1189 23),(R u98 Z2157 98),Z3542⟩,⟨Z544,(R u32 (R u28 Z1411 28) 32),Z2488,Z3787⟩,⟨(R Z721 u110 110),(R u107 Z1777 107),(R (R Z2747 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4063,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨Z383,Z1242,(R u48 Z2240 48),Z3614⟩,⟨Z593,Z1479,(R u98 (R u82 Z2587 82) 98),Z3826⟩,⟨Z777,(R u34 Z1813 34),(R u126 Z2794 126),Z3945⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4125,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1059,Z2053,Z3357⟩,⟨(R u1 Z426 1),Z1285,Z2294,Z3668⟩,⟨Z631,(R u126 Z1535 126),(R (R Z2646 u119 119) u123 123),Z3861⟩,⟨Z808,Z1867,(R (R Z2907 u119 119) u128 128),Z3973⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4150,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1113 82),Z2096,Z3465⟩,⟨Z492,(R u82 Z1334 82),(R u48 Z2344 48),Z3741⟩,⟨Z663,(R u34 (R u1 Z1668 1) 34),Z2690,Z3901⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1901 u97 97),(R (R Z2959 u123 123) u125 125),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4008,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z907 82),(R u34 Z1910 34),Z2968⟩,⟨⟨(R u23 Z308 23),Z4158,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u23 Z1132 23),(R Z2115 u97 97),Z3493⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),(R u63 Z2396 63),Z3758⟩,⟨Z669,(R u34 (R Z1729 u2 2) 34),Z2696,Z3910⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4047,(R u65 Z115 65),(R u65 Z115 65)⟩,Z963,(R Z1979 u55 55),(R (R Z3092 u59 59) u64 64)⟩,⟨Z341,(R u32 Z1200 32),(R u107 Z2200 107),Z3575⟩,⟨(R u107 Z551 107),Z1453,Z2525,Z3794⟩,⟨Z735,(R u107 Z1789 107),Z2753,Z3932⟩⟩,⟨⟨⟨Z186,Z4095,Z186,Z186⟩,Z1023,(R u48 Z2020 48),Z3318⟩,⟨Z402,Z1254,(R u107 Z2253 107),Z3620⟩,⟨(R Z614 u92 92),Z1500,(R (R Z2616 u55 55) u59 59),Z3832⟩,⟨(R u32 Z785 32),(R u98 Z1829 98),Z2871,Z3956⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4130,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1077 18),(R Z2062 u112 112),Z3397⟩,⟨(R u65 Z446 65),(R u18 Z1293 18),Z2320,Z3686⟩,⟨Z638,(R u127 (R u95 Z1592 95) 127),Z2655,Z3881⟩,⟨Z830,Z1880,Z2920,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z914 82),(R u34 Z1918 34),(R u126 Z2992 126)⟩,⟨⟨Z315,Z4163,Z315,Z315⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R u34 Z2125 34),Z3500⟩,⟨Z524,(R u32 (R u28 Z1395 28) 32),(R u48 Z2448 48),Z3763⟩,⟨Z695,(R u98 Z1739 98),Z2710,Z3914⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4055,(R u65 Z125 65),(R u65 Z125 65)⟩,Z970,Z1985,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R Z352 u87 87),(R (R Z1229 u87 87) u96 96),(R (R u107 Z2218 107) u111 111),Z3591⟩,⟨(R u107 Z558 107),(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3805⟩,⟨(R Z750 u31 31),(R Z1795 u97 97),(R Z2779 u62 62),Z3936⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4106,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u23 Z1037 23),(R u48 Z2031 48),Z3327⟩,⟨Z406,Z1265,Z2265,Z3639⟩,⟨Z618,Z1506,Z2624,Z3841⟩,⟨(R u32 Z791 32),(R u98 Z1839 98),(R (R Z2881 u55 55) u64 64),Z3961⟩⟩,⟨⟨⟨Z275,Z4143,Z275,Z275⟩,(R u18 Z1087 18),Z2074,Z3451⟩,⟨(R u65 Z452 65),(R u28 (R u18 Z1303 18) 28),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3703⟩,⟨Z650,(R u32 (R u28 Z1617 28) 32),Z2671,Z3885⟩,⟨(R u18 (R u1 Z840 1) 18),Z1887,(R (R Z2934 u59 59) u61 61),Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4036,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u23 Z924 23),(R u98 Z1937 98),(R u126 Z3003 126)⟩,⟨(R u23 Z319 23),(R u32 (R u23 Z1184 23) 32),(R u98 Z2145 98),Z3538⟩,⟨Z541,(R u28 Z1404 28),(R (R u48 Z2458 48) u64 64),Z3774⟩,⟨Z718,Z1765,(R (R Z2726 u55 55) u61 61),Z3919⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4060,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R Z2006 u111 111),(R u126 Z3221 126)⟩,⟨Z379,Z1235,Z2223,Z3602⟩,⟨(R u28 Z581 28),(R u95 Z1474 95),(R u98 (R u82 Z2577 82) 98),Z3816⟩,⟨(R u95 Z764 95),(R u34 Z1802 34),(R u126 Z2787 126),Z3941⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4110,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1048,Z2043,Z3337⟩,⟨(R u1 Z421 1),Z1280,Z2281,Z3651⟩,⟨Z622,Z1532,(R (R Z2642 u119 119) u123 123),Z3854⟩,⟨(R u48 (R u32 Z797 32) 48),Z1854,Z2901,Z3967⟩⟩,⟨⟨⟨Z288,Z4147,Z288,Z288⟩,(R u82 Z1103 82),(R u107 Z2091 107),Z3460⟩,⟨Z486,(R u82 Z1323 82),(R u48 Z2331 48),Z3735⟩,⟨Z654,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2680,Z3897⟩,⟨(R u82 (R u65 Z866 65) 82),Z1894,Z2947,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4043,(R u1 Z100 1),(R u1 Z100 1)⟩,Z941,(R u98 Z1950 98),Z3071⟩,⟨Z330,(R u32 (R u23 Z1190 23) 32),(R u98 Z2158 98),Z3543⟩,⟨(R u107 Z545 107),(R u32 (R u28 Z1412 28) 32),Z2499,Z3789⟩,⟨(R Z722 u110 110),Z1778,(R (R Z2748 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨Z172,Z4079,Z172,Z172⟩,(R u82 Z1008 82),Z2011,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨Z384,Z1245,(R u48 Z2241 48),Z3615⟩,⟨Z595,(R u95 Z1484 95),Z2594,Z3827⟩,⟨(R u32 Z780 32),(R u34 Z1814 34),Z2795,Z3949⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4126,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1069,Z2056,Z3372⟩,⟨(R u65 Z437 65),Z1286,(R Z2297 u61 61),Z3670⟩,⟨Z632,(R u126 Z1536 126),Z2647,Z3866⟩,⟨Z814,Z1872,(R (R Z2909 u119 119) u128 128),Z3974⟩⟩,⟨⟨⟨Z300,Z4153,Z300,Z300⟩,(R u82 Z1115 82),(R u107 Z2102 107),Z3467⟩,⟨Z497,Z1341,(R Z2354 u62 62),Z3745⟩,⟨Z664,(R u34 (R u1 Z1669 1) 34),Z2691,Z3902⟩,⟨(R u82 Z901 82),(R Z1903 u97 97),(R (R Z2960 u123 123) u125 125),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4009,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z909 82),(R u34 Z1911 34),Z2969⟩,⟨⟨Z309,Z4159,Z309,Z309⟩,(R u23 Z1135 23),Z2117,Z3495⟩,⟨Z513,(R u95 Z1379 95),(R u63 Z2398 63),Z3760⟩,⟨Z670,(R u98 Z1735 98),Z2697,Z3911⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z964 u87 87),(R Z1982 u55 55),Z3111⟩,⟨Z344,(R u32 Z1202 32),(R u107 Z2205 107),Z3578⟩,⟨(R u107 Z554 107),Z1455,(R Z2537 u97 97),Z3799⟩,⟨(R Z747 u31 31),(R u107 Z1790 107),Z2756,Z3933⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4097,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u23 Z1025 23),(R u48 Z2025 48),Z3319⟩,⟨Z403,Z1256,(R u107 Z2257 107),Z3632⟩,⟨(R Z615 u92 92),(R u32 Z1501 32),(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨(R u48 Z786 48),(R u98 Z1836 98),Z2872,Z3957⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4131,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1081 18),(R Z2063 u112 112),Z3417⟩,⟨(R u65 Z447 65),(R u18 Z1297 18),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3688⟩,⟨Z645,(R u127 (R u95 Z1595 95) 127),Z2656,Z3882⟩,⟨(R u18 (R u1 Z833 1) 18),Z1881,Z2921,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4013,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1922 34),Z2995⟩,⟨⟨(R u23 Z316 23),Z4165,(R u23 Z316 23),(R u23 Z316 23)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R u34 Z2128 34),Z3517⟩,⟨Z529,(R u32 (R u28 Z1399 28) 32),(R u48 Z2450 48),Z3764⟩,⟨Z697,(R u98 Z1740 98),(R (R Z2721 u55 55) u61 61),Z3915⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4057,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z971 18),Z1988,(R (R Z3121 u92 92) u123 123)⟩,⟨Z353,(R (R Z1230 u87 87) u96 96),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3594⟩,⟨Z559,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨(R u95 Z753 95),Z1799,(R u126 Z2781 126),Z3937⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4107,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u23 Z1038 23),Z2034,Z3328⟩,⟨(R u1 Z415 1),Z1267,Z2269,Z3641⟩,⟨Z619,(R u32 Z1512 32),Z2630,Z3847⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1841 98),(R (R Z2883 u55 55) u64 64),Z3962⟩⟩,⟨⟨⟨Z277,Z4144,Z277,Z277⟩,(R u18 Z1088 18),Z2083,Z3452⟩,⟨Z455,(R u18 Z1306 18),(R (R Z2327 u110 110) u125 125),Z3725⟩,⟨Z651,(R u32 (R u28 Z1618 28) 32),Z2673,Z3886⟩,⟨(R u82 (R u65 Z859 65) 82),Z1888,(R (R Z2935 u59 59) u61 61),Z3986⟩⟩⟩,⟨⟨⟨⟨Z88,Z4038,Z88,Z88⟩,(R u23 Z934 23),(R u98 Z1938 98),(R u126 Z3004 126)⟩,⟨(R u23 Z320 23),(R u23 Z1186 23),(R u98 Z2151 98),Z3539⟩,⟨(R u107 Z542 107),(R u32 (R u28 Z1406 28) 32),(R (R u48 Z2459 48) u64 64),Z3784⟩,⟨(R Z719 u110 110),(R Z1768 u43 43),Z2732,Z3920⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4061,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 (R u18 Z985 18) 28),(R (R Z2008 u111 111) u119 119),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨Z380,Z1236,(R u48 Z2235 48),Z3603⟩,⟨(R u28 Z585 28),(R u95 Z1475 95),(R u98 (R u82 Z2583 82) 98),Z3817⟩,⟨(R u95 Z767 95),(R u34 Z1810 34),(R u126 Z2788 126),Z3942⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4111,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1057,Z2044,Z3339⟩,⟨(R u1 Z423 1),Z1282,Z2283,Z3661⟩,⟨Z628,(R u126 Z1533 126),(R Z2644 u123 123),Z3858⟩,⟨Z804,Z1855,Z2904,Z3969⟩⟩,⟨⟨⟨Z289,Z4148,Z289,Z289⟩,(R u82 Z1107 82),(R u107 Z2093 107),Z3462⟩,⟨Z489,(R u82 Z1331 82),(R u48 Z2333 48),Z3738⟩,⟨Z657,(R u34 (R u1 Z1663 1) 34),Z2681,Z3898⟩,⟨(R u18 Z890 18),Z1898,Z2948,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4044,(R u1 Z101 1),(R u1 Z101 1)⟩,Z951,(R Z1955 u110 110),Z3085⟩,⟨Z331,(R u32 (R u23 Z1191 23) 32),(R u98 Z2163 98),Z3553⟩,⟨Z546,(R u32 (R u28 Z1413 28) 32),Z2511,Z3791⟩,⟨(R Z723 u110 110),Z1779,(R Z2749 u119 119),Z3926⟩⟩,⟨⟨⟨Z176,Z4083,Z176,Z176⟩,(R u82 Z1009 82),(R u48 Z2013 48),(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨Z387,Z1247,(R u48 Z2242 48),Z3617⟩,⟨Z606,(R u95 Z1485 95),Z2597,Z3829⟩,⟨(R u48 Z781 48),(R u98 Z1826 98),(R u126 Z2799 126),Z3951⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4127,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1070 u87 87),(R Z2058 u112 112),Z3382⟩,⟨(R u65 Z440 65),Z1287,(R Z2299 u61 61),Z3680⟩,⟨Z633,(R u126 Z1545 126),Z2652,Z3868⟩,⟨(R (R Z826 u96 96) u112 112),Z1874,(R (R Z2910 u119 119) u128 128),Z3975⟩⟩,⟨⟨⟨Z302,Z4154,Z302,Z302⟩,(R u82 Z1120 82),(R u107 Z2103 107),Z3488⟩,⟨Z498,(R u28 Z1343 28),(R u63 (R u48 Z2385 48) 63),Z3746⟩,⟨Z665,(R u34 Z1723 34),Z2692,Z3904⟩,⟨(R u82 Z902 82),(R Z1904 u97 97),(R (R Z2961 u123 123) u125 125),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4010,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z910 82),(R u34 Z1916 34),(R Z2990 u62 62)⟩,⟨⟨(R u23 Z310 23),Z4160,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u23 Z1141 23),(R u34 Z2119 34),Z3496⟩,⟨Z517,(R u95 Z1384 95),(R u63 Z2402 63),Z3761⟩,⟨Z671,(R u98 Z1736 98),Z2699,Z3912⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z966 u87 87),(R Z1983 u55 55),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z347 u87 87),Z1224,(R u107 Z2211 107),Z3579⟩,⟨(R u107 Z556 107),Z1464,(R Z2538 u97 97),Z3800⟩,⟨(R Z748 u31 31),Z1791,Z2757,Z3934⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4099,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u23 Z1027 23),(R u48 Z2028 48),Z3323⟩,⟨Z404,Z1259,(R u107 Z2258 107),Z3633⟩,⟨(R Z616 u92 92),(R u32 Z1502 32),(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1837 98),Z2878,Z3958⟩⟩,⟨⟨⟨Z244,Z4141,Z244,Z244⟩,(R u18 Z1082 18),Z2064,Z3424⟩,⟨(R u65 Z449 65),(R u28 (R u18 Z1299 18) 28),(R (R Z2324 u110 110) u111 111),Z3689⟩,⟨Z646,(R u127 (R u95 Z1598 95) 127),Z2665,Z3883⟩,⟨(R u18 (R u1 Z836 1) 18),Z1882,Z2932,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4014,(R u65 Z29 65),(R u65 Z29 65)⟩,Z917,(R u34 Z1923 34),(R u126 Z2997 126)⟩,⟨(R u23 Z317 23),(R (R (R u23 Z1155 23) u31 31) u55 55),(R u34 Z2132 34),Z3524⟩,⟨(R Z536 u43 43),(R u32 (R u28 Z1400 28) 32),(R u48 Z2453 48),Z3765⟩,⟨Z702,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2722 u55 55) u61 61),Z3916⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4058,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u28 (R u18 Z972 18) 28),Z1997,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z377,(R (R Z1232 u87 87) u96 96),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3595⟩,⟨Z565,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3810⟩,⟨(R u95 Z756 95),(R u34 Z1800 34),Z2782,Z3938⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4108,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u23 Z1039 23),Z2040,Z3333⟩,⟨(R u1 Z417 1),Z1268,(R Z2275 u112 112),Z3642⟩,⟨Z620,(R u32 Z1514 32),Z2636,Z3848⟩,⟨(R u48 Z795 48),Z1850,(R (R Z2884 u55 55) u64 64),Z3964⟩⟩,⟨⟨⟨Z281,Z4145,Z281,Z281⟩,(R u18 Z1089 18),(R Z2086 u43 43),Z3456⟩,⟨Z478,(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3726⟩,⟨Z652,(R u32 Z1620 32),Z2678,Z3895⟩,⟨(R u82 (R u65 Z862 65) 82),Z1892,(R (R Z2938 u59 59) u61 61),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4040,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u23 Z935 23),(R u98 Z1943 98),(R u126 Z3010 126)⟩,⟨Z322,(R u32 (R u23 Z1187 23) 32),(R u98 Z2152 98),Z3540⟩,⟨Z543,(R u32 (R u28 Z1407 28) 32),(R (R u48 Z2460 48) u64 64),Z3786⟩,⟨(R Z720 u110 110),(R Z1770 u43 43),Z2736,Z3921⟩⟩,⟨⟨⟨Z139,Z4062,Z139,Z139⟩,(R u82 Z997 82),(R (R Z2009 u111 111) u119 119),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z382,Z1239,(R u48 Z2236 48),Z3613⟩,⟨Z592,(R u95 Z1476 95),(R u98 (R u82 Z2586 82) 98),Z3823⟩,⟨(R Z772 u111 111),(R u34 Z1811 34),(R u126 Z2793 126),Z3944⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4112,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1058,Z2047,Z3341⟩,⟨(R u1 Z424 1),Z1283,Z2285,Z3665⟩,⟨Z630,Z1534,(R (R Z2645 u119 119) u123 123),Z3860⟩,⟨Z805,Z1866,(R (R Z2906 u119 119) u128 128),Z3971⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4149,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1109 82),(R u107 Z2094 107),Z3464⟩,⟨Z491,(R u82 Z1332 82),(R u48 Z2342 48),Z3739⟩,⟨Z659,(R u34 (R u1 Z1666 1) 34),Z2682,Z3899⟩,⟨(R u18 Z894 18),(R Z1900 u97 97),Z2958,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4045,(R u1 Z102 1),(R u1 Z102 1)⟩,Z952,Z1958,(R u28 Z3086 28)⟩,⟨Z333,(R u23 Z1192 23),(R Z2166 u110 110),Z3559⟩,⟨(R u107 Z547 107),Z1447,Z2512,Z3792⟩,⟨Z724,(R u107 Z1780 107),(R (R Z2750 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨Z184,Z4091,Z184,Z184⟩,(R u82 Z1012 82),(R u48 Z2016 48),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z400,Z1248,(R Z2247 u43 43),Z3618⟩,⟨(R Z612 u92 92),(R u95 Z1487 95),Z2610,Z3830⟩,⟨(R u32 Z783 32),(R u98 Z1827 98),Z2802,Z3953⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4128,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1072 u87 87),(R Z2059 u112 112),Z3388⟩,⟨(R u65 Z441 65),Z1288,(R Z2300 u61 61),Z3682⟩,⟨Z634,(R u126 Z1546 126),Z2653,Z3875⟩,⟨(R (R Z827 u96 96) u112 112),Z1875,(R Z2911 u128 128),Z3976⟩⟩,⟨⟨⟨(R u23 Z303 23),Z4155,(R u23 Z303 23),(R u23 Z303 23)⟩,(R u82 Z1121 82),(R u107 Z2106 107),Z3489⟩,⟨(R Z509 u66 66),(R u28 Z1344 28),(R u63 (R u48 Z2390 48) 63),Z3749⟩,⟨Z667,(R u34 Z1724 34),Z2693,Z3906⟩,⟨(R u82 Z903 82),Z1905,(R (R Z2964 u123 123) u125 125),Z4006⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
