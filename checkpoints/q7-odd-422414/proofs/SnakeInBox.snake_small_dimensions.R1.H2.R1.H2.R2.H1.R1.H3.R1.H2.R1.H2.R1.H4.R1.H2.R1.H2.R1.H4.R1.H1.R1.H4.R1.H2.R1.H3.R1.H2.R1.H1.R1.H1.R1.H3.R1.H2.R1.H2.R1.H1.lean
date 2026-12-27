import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2546772 : Store4 := (node (node (node (node (node (lf 155659) (lf 1433647) (lf 53332287348761) (lf 3318163)) (node (lf 96217938911371) (lf 1396146674501730326) (lf 1859683) (lf 100066027552796)) (node (lf 10671595675) (lf 127008023060679) (lf 1958119) (lf 131954281152576)) (node (lf 1400995) (lf 62127843434513) (lf 3350935) (lf 1400995))) (node (node (lf 13355835527) (lf 62125695688721) (lf 1117015867454554312) (lf 3375473)) (node (lf 7674638247921714299016) (lf 35737953443865) (lf 1612345848116068390) (lf 10603937822)) (node (lf 1288047087694594062) (lf 15638077641) (lf 1085498367919390896) (lf 15369683030)) (node (lf 96218610196615) (lf 132506252353681) (lf 3522847) (lf 96218610196615))) (node (node (lf 10403029131) (lf 132504104607913) (lf 68725987057741) (lf 9663873040)) (node (lf 14161240211) (lf 1392794) (lf 132506789404841) (lf 737315)) (node (lf 53328528793625) (lf 15906480331) (lf 136905641320629) (lf 133055940280416)) (node (lf 7046897705) (lf 6241853525) (lf 3359031) (lf 7046897705))) (node (node (lf 25840603766799) (lf 16308920467) (lf 53332555800657) (lf 10469212184)) (node (lf 100615985488007) (lf 811075) (lf 130857723248842) (lf 105565330604086)) (node (lf 123705863954589) (lf 114912858300559) (lf 136904768684216) (lf 123705863954589)) (node (lf 1417387) (lf 122610110882003) (lf 3162443) (lf 1417387)))) (node (node (node (lf 1335431) (lf 1360112928808026126) (lf 53332287234073) (lf 3490145)) (node (lf 113811198697607) (lf 100617327796375) (lf 827491) (lf 10469720092)) (node (lf 10671579275) (lf 127008023044231) (lf 16040911023) (lf 1015875)) (node (lf 1384611) (lf 132505178595533) (lf 3547567) (lf 1384611))) (node (node (lf 7305658333200028598407) (lf 106114751783085) (lf 6241869851) (lf 3506545)) (node (lf 1812111379) (lf 106115288719529) (lf 131407143526567) (lf 131951999451166)) (node (lf 122606218076303) (lf 15638012041) (lf 134706483716307) (lf 14362312790)) (node (lf 127004935774343) (lf 8855446076609906933904) (lf 3309861) (lf 127004935774343))) (node (node (lf 11476787339) (lf 8855301943827497320616) (lf 123160135106764) (lf 95667175669776)) (node (lf 1237015) (lf 68723839311901) (lf 136905372803241) (lf 16107044899)) (node (lf 18143888220177) (lf 14027432077) (lf 2039929) (lf 16108003440)) (node (lf 12416589993) (lf 16443416787) (lf 3522871) (lf 12416589993))) (node (node (lf 43432789794827) (lf 7852171315) (lf 1585320401054597152) (lf 12885426200)) (node (lf 819742003734659206) (lf 1876169) (lf 130857051963562) (lf 12214550582)) (node (lf 106113677893777) (lf 122609439694991) (lf 8389566573) (lf 106113677893777)) (node (lf 1400971) (lf 122610110881943) (lf 3490127) (lf 1400971)))) (node (node (node (lf 89070240874630) (lf 1071953480082866318) (lf 136903762043093) (lf 3359079)) (node (lf 7600842271574581174410) (lf 100617260679318) (lf 1876195) (lf 133051376877596)) (node (lf 720662262378037388) (lf 5973352521) (lf 1657386792527921232) (lf 13825253454)) (node (lf 1876137) (lf 123709085573265) (lf 3522841) (lf 1876137))) (node (node (lf 109962438189190) (lf 97318524493969) (lf 12765561280206010400794) (lf 3252619)) (node (lf 3422773267) (lf 136902151184553) (lf 1044962122311188646) (lf 11678277678)) (node (lf 999886538786652302) (lf 13893214411) (lf 134156727894226) (lf 15435874394)) (node (lf 127005875298439) (lf 50033618214931) (lf 3359023) (lf 127005875298439))) (node (node (lf 13624500363) (lf 12282405043) (lf 15101321431) (lf 117657408552976)) (node (lf 47830836387863) (lf 1441187618644951072) (lf 8855486620552901755048) (lf 1015843)) (node (lf 53328528777233) (lf 1695823) (lf 1693419987324829752) (lf 1876092)) (node (lf 15637881001) (lf 16443482325) (lf 3473729) (lf 15637881001))) (node (node (lf 43433863667727) (lf 12416622771) (lf 123710025179297) (lf 15033171992)) (node (lf 963870386419851398) (lf 125358554317000) (lf 16175177933) (lf 136351656640566)) (node (lf 1008894837821505680) (lf 8781650092566125297806) (lf 1958111) (lf 1008894837821505680)) (node (lf 4094042157) (lf 999917878962176198) (lf 3359063) (lf 4094042157)))) (node (node (node (lf 2617434119) (lf 35737416622125) (lf 136904298930389) (lf 3539303)) (node (lf 114908697059469) (lf 66524816023607) (lf 1892455) (lf 100066161770526)) (node (lf 990878240020267148) (lf 14027399367) (lf 132507192074449) (lf 136353267253326)) (node (lf 1026919682631073954) (lf 132505178579089) (lf 3408159) (lf 1026919682631073954))) (node (node (lf 5033287691) (lf 106114751766673) (lf 68725987057755) (lf 3539321)) (node (lf 10403111059) (lf 12013887643) (lf 66528037642343) (lf 12886237248)) (node (lf 35736342749213) (lf 7315497035) (lf 2007157) (lf 1015898)) (node (lf 8486322021408760414342) (lf 133605092909203) (lf 3522863) (lf 8486322021408760414342))) (node (node (lf 112711552966797) (lf 133602810945683) (lf 14967038111) (lf 126453501706256)) (node (lf 47832447049751) (lf 12953452704) (lf 15906660523) (lf 123156980039726)) (node (lf 53330676293657) (lf 1504246261309063182) (lf 136904835801273) (lf 136355548954736)) (node (lf 1342096881098178570) (lf 1540279456911474758) (lf 3178821) (lf 1342096881098178570))) (node (node (lf 96216999387271) (lf 1499191) (lf 1013431976714764448) (lf 16643981336)) (node (lf 50029859676187) (lf 56630687948871) (lf 1974511) (lf 12885639232)) (node (lf 352291) (lf 62127843434573) (lf 3260675) (lf 352291)) (node (lf 11879686285) (lf 999917328870719638) (lf 3539287) (lf 11879686285))))) (node (node (node (node (lf 9518817198302440800262) (lf 1360113478899417126) (lf 66526426882121) (lf 3375457)) (node (lf 113811198697611) (lf 1396146124410372118) (lf 13060808269526108487714) (lf 105563585773596)) (node (lf 10537361555) (lf 118210990497927) (lf 1958095) (lf 136352327729216)) (node (lf 1466531) (lf 62128917192781) (lf 3449251) (lf 1466531))) (node (node (lf 11208417415) (lf 62126769446957) (lf 6241869907) (lf 3441009)) (node (lf 7674638256168252850316) (lf 66524816023577) (lf 1612345298024710182) (lf 123155906297886)) (node (lf 1288047087694561294) (lf 14027399305) (lf 1085498367650955440) (lf 126458199326806)) (node (lf 127005338443943) (lf 8855446076609906966728) (lf 3178789) (lf 127005338443943))) (node (node (lf 11476770955) (lf 132503030800529) (lf 68725987057693) (lf 85771570872336)) (node (lf 14161436819) (lf 11946770586) (lf 136904835915977) (lf 1335386)) (node (lf 35736342749201) (lf 13758980237) (lf 134706483601589) (lf 136354475212896)) (node (lf 11879653543) (lf 7852433429) (lf 3424567) (lf 11879653543))) (node (node (lf 43432789811215) (lf 8929043885775664726162) (lf 1585320401323098192) (lf 10603446296)) (node (lf 118208171532423) (lf 11953940565911115726914) (lf 130857723248810) (lf 12214362166)) (node (lf 106113677910161) (lf 122609573945543) (lf 1024115) (lf 106113677910161)) (node (lf 11745452171) (lf 119311441748167) (lf 3359055) (lf 11745452171)))) (node (node (node (lf 1204363) (lf 97318524510375) (lf 66526963769369) (lf 3514795)) (node (lf 113811198828687) (lf 101167352135846) (lf 860261) (lf 123155772080156)) (node (lf 711654513434574986) (lf 963883583378350214) (lf 16040714415) (lf 117661569302606)) (node (lf 1482915) (lf 123709085573321) (lf 3375385) (lf 1482915))) (node (node (lf 92918464454791) (lf 97318524526737) (lf 6107586635) (lf 3539313)) (node (lf 3422724115) (lf 136902151184567) (lf 127008828350631) (lf 133051511095326)) (node (lf 999887088878043286) (lf 8560262142083443769480) (lf 134706483716275) (lf 15033172058)) (node (lf 100617059360903) (lf 8855446076609772716176) (lf 3326245) (lf 100617059360903))) (node (node (lf 13624270987) (lf 8855234388183685070992) (lf 123160135106716) (lf 100065222246416)) (node (lf 17044108140563) (lf 1581121) (lf 132506789159081) (lf 16107462768)) (node (lf 35736342732825) (lf 15906611405) (lf 1693419988130267224) (lf 16242221170)) (node (lf 11879653513) (lf 14295916693) (lf 3350935) (lf 11879653513))) (node (node (lf 43433863536651) (lf 4094107701) (lf 123710025212121) (lf 13825064984)) (node (lf 963857191810515078) (lf 1745101) (lf 1941613) (lf 123157516910646)) (node (lf 123705863938193) (lf 8781650092566125297862) (lf 8389566557) (lf 123705863938193)) (node (lf 3288703019) (lf 119311441649815) (lf 3539279) (lf 3288703019)))) (node (node (node (lf 1006706695) (lf 1071953480082833550) (lf 123709622509769) (lf 3424615)) (node (lf 7600842271574581174406) (lf 1515577) (lf 1908965) (lf 136349911810076)) (node (lf 8117288054694580748428) (lf 7047094345) (lf 1657386792527921200) (lf 15369617486)) (node (lf 1482925) (lf 132505178595473) (lf 3244315) (lf 1482925))) (node (node (lf 109962438246537) (lf 132503030849705) (lf 1810525) (lf 3375481)) (node (lf 5570256915) (lf 864792845495992488) (lf 1071984270166769830) (lf 12214255651)) (node (lf 1318945) (lf 13758980235) (lf 134156727894194) (lf 16107044954)) (node (lf 6715398561535624495238) (lf 102158438020455122562727954) (lf 3440943) (lf 6715398561535624495238))) (node (node (lf 86321394720907) (lf 133602945179827) (lf 15101321423) (lf 9664413712)) (node (lf 30238247673863) (lf 106115288670369) (lf 9150634525732254580904) (lf 1335420)) (node (lf 53330676293661) (lf 44535523139655) (lf 136905641238745) (lf 131956831289446)) (node (lf 15637749897) (lf 14832803989) (lf 3506497) (lf 15637749897))) (node (node (lf 87420906365067) (lf 16443154611) (lf 123710025113761) (lf 1875992)) (node (lf 84628054252200188107210772) (lf 1630279) (lf 16175177901) (lf 12214829110)) (node (lf 1008911880453079196) (lf 8781650092566125265038) (lf 1949918) (lf 1008911880453079196)) (node (lf 11879686315) (lf 999917878962176150) (lf 3424599) (lf 11879686315)))) (node (node (node (lf 9597689991) (lf 35737416622121) (lf 136904298930377) (lf 3342697)) (node (lf 114908697043081) (lf 31339772715033) (lf 57731273252903) (lf 105563719991326)) (node (lf 990879889489035404) (lf 14564270279) (lf 132507057856721) (lf 13825441870)) (node (lf 1368103) (lf 132506252353737) (lf 3440927) (lf 1368103))) (node (node (lf 2885902347) (lf 132504104607917) (lf 53332555816989) (lf 3187075)) (node (lf 12013723795) (lf 11946770586) (lf 108807751456828358694338600) (lf 13825064995)) (node (lf 53328528793629) (lf 7315628109) (lf 68727597867123) (lf 15369764960)) (node (lf 1384489) (lf 117661972979858) (lf 3277107) (lf 1384489))) (node (node (lf 918828891648401546) (lf 12282388627) (lf 14966972575) (lf 131951059927056)) (node (lf 100615985488019) (lf 106115221553312) (lf 15906463915) (lf 15369355310)) (node (lf 53330676293649) (lf 1504246261309030414) (lf 136905574121688) (lf 16107143280)) (node (lf 11745468587) (lf 1540279456911474710) (lf 3227973) (lf 11745468587))) (node (node (lf 113809185431687) (lf 11437233557518980268054) (lf 1013431976714698912) (lf 1015832)) (node (lf 10404368996933625331722) (lf 56630687883271) (lf 16175194343) (lf 123158187999296)) (node (lf 417827) (lf 53331750412361) (lf 3285391) (lf 417827)) (node (lf 15906250925) (lf 1777753) (lf 3277145) (lf 15906250925))))) (node (node (node (node (lf 1138823) (lf 1360113478899417102) (lf 66526426882073) (lf 3440993)) (node (lf 96217938911367) (lf 101717107957927) (lf 16309346531) (lf 113260167282716)) (node (lf 10537361547) (lf 127008023109831) (lf 1958063) (lf 12885917760)) (node (lf 1859747) (lf 62128917192721) (lf 3482023) (lf 1859747))) (node (node (lf 13355901063) (lf 62126769446953) (lf 6241869899) (lf 3457393)) (node (lf 7674638256168252850312) (lf 106115288719541) (lf 128108608643271) (lf 15369224222)) (node (lf 1288046537603203086) (lf 15638143177) (lf 1990771) (lf 131955757547606)) (node (lf 100616656707719) (lf 8265082710607389065360) (lf 3227941) (lf 100616656707719))) (node (node (lf 13624254603) (lf 132504104607889) (lf 123709890928797) (lf 86871082516496)) (node (lf 99516339626131) (lf 68723839311925) (lf 136904835915945) (lf 15033720928)) (node (lf 53328528793617) (lf 14832771277) (lf 1103514964915290292) (lf 15033401440)) (node (lf 12416524455) (lf 14564368595) (lf 3473719) (lf 12416524455))) (node (node (lf 43433863553039) (lf 1482805) (lf 1585320401323098144) (lf 1335320)) (node (lf 118209782210711) (lf 1679561) (lf 130857723052202) (lf 113261912113206)) (node (lf 123705863954577) (lf 122609439695047) (lf 1024091) (lf 123705863954577)) (node (lf 1433771) (lf 119311441748119) (lf 3440975) (lf 1433771)))) (node (node (node (lf 1335435) (lf 792729753094504590) (lf 103972048137830297449857048) (lf 3539297)) (node (lf 7600770206283894702214) (lf 101167352135830) (lf 893029) (lf 15369207836)) (node (lf 1286173) (lf 1035941177416278150) (lf 1974385) (lf 13825163342)) (node (lf 1417385) (lf 132505178595529) (lf 3424537) (lf 1417385))) (node (node (lf 110512261111943) (lf 132503030849709) (lf 6107586587) (lf 3309941)) (node (lf 1812127763) (lf 136901614297257) (lf 1071984270166999238) (lf 136350046027806)) (node (lf 999887088878043278) (lf 1663051) (lf 134706483585203) (lf 827482)) (node (lf 127005875364007) (lf 1728595) (lf 3162411) (lf 127005875364007))) (node (node (lf 11476885643) (lf 1466419) (lf 123160135041180) (lf 105562780467216)) (node (lf 30238247673875) (lf 1441187618913452064) (lf 136904835670185) (lf 16241680498)) (node (lf 53328528777241) (lf 14832738445) (lf 1693419988130267192) (lf 16644874360)) (node (lf 15637815465) (lf 14832836821) (lf 3375425) (lf 15637815465))) (node (node (lf 25840603750407) (lf 4094074901) (lf 123710025212113) (lf 14362001432)) (node (lf 963870386419851410) (lf 1876173) (lf 68727060930605) (lf 15369420854)) (node (lf 123708011454621) (lf 8191291231262545068174) (lf 8389566525) (lf 123708011454621)) (node (lf 4094009387) (lf 122609976631495) (lf 3162451) (lf 4094009387)))) (node (node (node (lf 4764803079) (lf 1071952929991475342) (lf 136904298930391) (lf 3457383)) (node (lf 7600842271574514024582) (lf 31339772813337) (lf 1941733) (lf 10469998620)) (node (lf 990879889489084564) (lf 5436416009) (lf 1657386792527724592) (lf 126457662455886)) (node (lf 1876141) (lf 132506252353741) (lf 3326235) (lf 1876141))) (node (node (lf 1812062219) (lf 106114751783057) (lf 53332555817045) (lf 3424633)) (node (lf 5570453523) (lf 1116994424628740264) (lf 1071983720075411622) (lf 12215148598)) (node (lf 18144022470681) (lf 13893197963) (lf 134156727763122) (lf 16241279066)) (node (lf 8486322024707362447522) (lf 133605092925651) (lf 3457327) (lf 8486322024707362447522))) (node (node (lf 95118293082253) (lf 12148170899) (lf 15101321375) (lf 123154966773776)) (node (lf 47832447000599) (lf 12953518256) (lf 9150666052578913616040) (lf 105564793733166)) (node (lf 35736342700049) (lf 43435743043599) (lf 136905641238713) (lf 136354877866086)) (node (lf 8560118009301034123400) (lf 16443416725) (lf 3522881) (lf 8560118009301034123400))) (node (node (lf 96216999387275) (lf 12416622741) (lf 123709890961569) (lf 15435874328)) (node (lf 84628054252200188107210760) (lf 47834058006599) (lf 15906480301) (lf 113262583201856)) (node (lf 1008911880453079184) (lf 1712209) (lf 3162371) (lf 1008911880453079184)) (node (lf 11611234445) (lf 972895731106496662) (lf 3473751) (lf 11611234445)))) (node (node (node (lf 10134610055) (lf 35737416622097) (lf 1008925627905638600) (lf 3244397)) (node (lf 6493974569610265067656) (lf 66524279136281) (lf 1612345848116297798) (lf 113260301500446)) (node (lf 1302559) (lf 15638012103) (lf 1085498367919587536) (lf 14362034262)) (node (lf 56628540203047) (lf 123709085524113) (lf 3473695) (lf 56628540203047))) (node (node (lf 5033385995) (lf 132503030833297) (lf 68725718605853) (lf 3416479)) (node (lf 14161207443) (lf 1458346) (lf 136905372803303) (lf 13825761358)) (node (lf 18144022437905) (lf 14027432139) (lf 112434676543674628493180980) (lf 126458870415456)) (node (lf 3825541159) (lf 133055135768722) (lf 3309875) (lf 3825541159))) (node (node (lf 918828892453707914) (lf 16308953267) (lf 1008928926440472734) (lf 136349106503696)) (node (lf 118208171532435) (lf 614467) (lf 16040878251) (lf 131953073193006)) (node (lf 88521357631633) (lf 1504245711217672206) (lf 136905574121656) (lf 16241361010)) (node (lf 11745468587) (lf 1540279456911376406) (lf 3293509) (lf 11745468587))) (node (node (lf 96217938927759) (lf 1396146674501828646) (lf 1013431976446263456) (lf 86871887822876)) (node (lf 87421711769747) (lf 127007486189767) (lf 16175194319) (lf 12885729344)) (node (lf 811043) (lf 62128917192783) (lf 3293443) (lf 811043)) (node (lf 15906218125) (lf 53332287348809) (lf 3359067) (lf 15906218125))))) (node (node (node (node (lf 1204359) (lf 1360113478899384334) (lf 53332287332377) (lf 3473761)) (node (lf 113810124955783) (lf 101717107859607) (lf 1089997568963535010) (lf 117658213859356)) (node (lf 10671579283) (lf 127007486173319) (lf 16040911055) (lf 737347)) (node (lf 10773348927599370633250) (lf 123709085573325) (lf 3514795) (lf 10773348927599370633250))) (node (node (lf 13356032135) (lf 62126769446929) (lf 51133398212635) (lf 3482023)) (node (lf 7674638256168252833928) (lf 136901614297269) (lf 128108608643239) (lf 126454441230366)) (node (lf 88521357615247) (lf 14564270217) (lf 7852679219) (lf 136353804124246)) (node (lf 127005875314855) (lf 8855378520966094717072) (lf 3260709) (lf 127005875314855))) (node (node (lf 10403045515) (lf 7084346957107568115856) (lf 123709890863261) (lf 10939924496)) (node (lf 116560313360530) (lf 68723839311917) (lf 136905372803273) (lf 15436374118)) (node (lf 53330676293663) (lf 15906513101) (lf 1117027413064843444) (lf 16107044965)) (node (lf 15637749927) (lf 14832804051) (lf 3506487) (lf 15637749927))) (node (node (lf 25840603750411) (lf 3825639475) (lf 1585320401323032608) (lf 12214255640)) (node (lf 118209782145159) (lf 1745097) (lf 129757540335786) (lf 117659958689846)) (node (lf 123708011454623) (lf 113813078204559) (lf 942171) (lf 123708011454623)) (node (lf 11745452171) (lf 122610110881991) (lf 3457359) (lf 11745452171)))) (node (node (node (lf 1335443) (lf 1071953480082866342) (lf 123709622509781) (lf 3342691)) (node (lf 7600842263877932630150) (lf 101167352037526) (lf 958565) (lf 126454307012636)) (node (lf 121506840682651) (lf 1035945575462789254) (lf 62129454063665) (lf 123159127523406)) (node (lf 1482921) (lf 132506252353743) (lf 3490073) (lf 1482921))) (node (node (lf 110512261177481) (lf 106114751783081) (lf 6107521051) (lf 3342709)) (node (lf 5570224147) (lf 136902151184565) (lf 1071984270166999206) (lf 10604216350)) (node (lf 999887088878010510) (lf 12175256454401242972170) (lf 133605898215603) (lf 1876058)) (node (lf 127005338427527) (lf 50033618231379) (lf 3244331) (lf 127005338427527))) (node (node (lf 13624369291) (lf 11289920812058490978322) (lf 121510263619740) (lf 113259361976336)) (node (lf 30238650343447) (lf 1441187618913386528) (lf 9150666052579048063144) (lf 16644333688)) (node (lf 35736342732817) (lf 15906480269) (lf 1693419988130136120) (lf 1015909)) (node (lf 12416524425) (lf 16443449557) (lf 3440961) (lf 12416524425))) (node (node (lf 43432789794823) (lf 7852171285) (lf 123710025179345) (lf 737304)) (node (lf 963870385950048390) (lf 1876181) (lf 13429788191944442740780) (lf 131953610063926)) (node (lf 123708011454609) (lf 8781587041621250719886) (lf 8389369917) (lf 123708011454609)) (node (lf 7315234859) (lf 122609976631447) (lf 3342675) (lf 7315234859)))) (node (node (node (lf 1543626759) (lf 1450033) (lf 136903762043081) (lf 3506535)) (node (lf 1187857) (lf 35737953558553) (lf 2007269) (lf 10940039198)) (node (lf 990879889489084556) (lf 7047159881) (lf 1657386792259289136) (lf 131955220676686)) (node (lf 1876149) (lf 123709085556881) (lf 3359007) (lf 1876149))) (node (node (lf 2885804043) (lf 132504104607919) (lf 53332555817037) (lf 3449251)) (node (lf 10403094675) (lf 1116998273120764072) (lf 1908841) (lf 12885426211)) (node (lf 18144022470673) (lf 113263389532298) (lf 133605831098546) (lf 16643981402)) (node (lf 8486285992611741450374) (lf 133604958691475) (lf 3506479) (lf 8486285992611741450374))) (node (node (lf 112710479126669) (lf 16308936883) (lf 14967038159) (lf 15369109520)) (node (lf 30238650327047) (lf 12953518240) (lf 15906660555) (lf 11677679662)) (node (lf 53328528744465) (lf 1504246261309063238) (lf 136905641107641) (lf 15436054630)) (node (lf 1400875) (lf 1761367) (lf 3547567) (lf 1400875))) (node (node (lf 87420906365063) (lf 16443187381) (lf 1013431976714764496) (lf 16107044888)) (node (lf 1269787) (lf 56630687899719) (lf 1080994217999302828) (lf 117660629778496)) (node (lf 319523) (lf 53331750412365) (lf 3227907) (lf 319523)) (node (lf 15906218155) (lf 999917878962077846) (lf 3490135) (lf 15906218155)))) (node (node (node (lf 11208351879) (lf 62126769446959) (lf 1117012018962530504) (lf 3285391)) (node (lf 7674566190327676371080) (lf 35737953542169) (lf 1612345848116297766) (lf 117658348077086)) (node (lf 1288047087694594070) (lf 14564335817) (lf 1085498367919587504) (lf 123159664394326)) (node (lf 100617059377319) (lf 132505178546321) (lf 3490079) (lf 100617059377319))) (node (node (lf 9597722763) (lf 106114751733905) (lf 68725987057749) (lf 3383707)) (node (lf 12013756563) (lf 1458330) (lf 132506789404873) (lf 14362632278)) (node (lf 35736342749209) (lf 14832738507) (lf 136905641320661) (lf 131956428636256)) (node (lf 3288670217) (lf 1744981) (lf 3326259) (lf 3288670217))) (node (node (lf 1171471) (lf 133602945163411) (lf 1843297) (lf 9664692240)) (node (lf 118209782145171) (lf 680003) (lf 15235375275) (lf 11677958190)) (node (lf 106113677910173) (lf 114912858300615) (lf 136905573990584) (lf 16644014200)) (node (lf 11611234443) (lf 1540278906820018198) (lf 3342661) (lf 11611234443))) (node (node (lf 113810124972175) (lf 1396146674501828630) (lf 1013430876934635680) (lf 10940022812)) (node (lf 87421711769739) (lf 113812943986823) (lf 16175194287) (lf 126456722931776)) (node (lf 1368227) (lf 53331750412305) (lf 3326211) (lf 1368227)) (node (lf 1062946280693907596) (lf 66526963769431) (lf 3391835) (lf 1062946280693907596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d8611082270da9 0x1d84324821f0c99 0x1d8e18f82f08c93 0x165a308c63f0c21) (w 0x1d962e685978c7e 0x18dc2d94767823e 0x1d0a3b5c6130ed3 0x19d23b6c73d0972)) (q (w 0x1dc625c876f8816 0x19da3b9c63f0b99 0x1dd63ac873f0816 0x166a2eac5890ba9) (w 0x1cf23bbc6130c6e 0x174a3b7c7550ede 0x1de62cf82d10b0e 0x18d23bdc0f7057d))) (q (q (w 0x1dfe2e7877d8c6e 0x16c23c0c4850959 0x165c31947838c7e 0x18dc30247858246) (w 0x1e1e23486358c6a 0x165c30147898a9e 0x18ca3c6c1230f17 0x161430a478f8c7e)) (q (w 0xa440e2828c8f23 0x16c63b985b08f27 0x19b23b9c78f0b81 0x71c26a478f8816) (w 0x1e5e19e87628f2b 0x16823ccc63f0c41 0x18c430e479b8b12 0x13be17184ef0bb6)))) (q (q (q (w 0x80a2edc1e50429 0x1014338461d833a 0x1e7e07b82c08f3b 0x16723d0c21f05a1) (w 0x19ba3d1c5b50c4e 0x55c23447a581a2 0x50c32a47a7870a 0x98400847a9828e)) (q (w 0xa6413e47ab8306 0x1ebe13b85468f5b 0x1ec618c831f07ed 0xc64186838905e1) (w 0x84402584e48f67 0x1ed60ee822d09e6 0x4823dbc7a30241 0x16d42c2859d0ef6))) (q (q (w 0x50406781228f73 0x11540b3812e8f77 0x1efe0d684ae8f7b 0x1d9616787650245) (w 0x18223e0c38f08f9 0x1f162e987c38c16 0x11f23e3c6270bcd 0x182c2f447c98736)) (q (w 0x170a3e5c5b70bd3 0x18fc2fe45838b06 0x1b0e36180108bfb 0x423e6c103020a) (w 0x1ae400847cf8da6 0x1b1636280108d73 0xb623e8c30506d5 0x16142da47d383f6))))) (q (q (q (q (w 0x1f562e882070b6b 0x17021c3c38705e1 0x1dfc2a745c18c7e 0x1f662e085cc8faf) (w 0x161c2e347db8502 0x1f7e2cf82810fbb 0x166c2f9c6370be5 0x17c23f1c3dd0fc3)) (q (w 0x1f9e31987e58c7e 0x18aa3f4c5830b35 0xa0a3f5c5170b12 0x423f6c59f0fba) (w 0x16242dc46b58d6a 0x1fbe3f286028b13 0x6622c3c5870b3d 0x15ec2dd459f838e))) (q (q (w 0x6622bdc5a7049e 0xb8a2d3c7210d7e 0x1b4c0cc45bb8bb2 0x16042d545d98ea2) (w 0x11c10a4581830e 0x1afe22885728b57 0x1b4e16a81f30579 0x158424b85410b3d)) (q (w 0xaf22cfc17f0abe 0x180a3f8c2bf009a 0x1b0a3f9c2070f06 0x83a3fac109020e) (w 0x79427247f783ca 0x1fee24284e28ff3 0x178a3fec4530ae5 0x200630187ff8c7e)))) (q (q (q (w 0x16722ffc63d0bfd 0x1da42e1463d8f8e 0x1da611d82d88b87 0x1aaa401c7e30245) (w 0x2016357856304ba 0xb023bcc7790245 0x16ae2b881e30b56 0x42358c6b10021)) (q (w 0x3e439546bd8d7a 0x125c29848078d16 0x1e8c09148098922 0x1ecc291480b840e) (w 0x6de0bf81b68f67 0x148428f832109a5 0x203e12882bc901b 0x204624984970ab9))) (q (q (w 0x204e18f83250a45 0x139240ac5850c49 0x10f43954817809e 0x13da21ec68b0e8a) (w 0xeaa40cc495068e 0xb421d5c2e705d6 0x12404e481b843a 0x72412340438086)) (q (w 0x207e0e281b4903b 0x2086374819d0e61 0xafa411c24d0579 0x18ec2ba482584e2) (w 0x15d60c380030b46 0x194a413c4b70a99 0x153a414c7f500ee 0x16c4167482b8816)))))) (q (q (q (q (q (w 0x1dcc2a8482d840a 0xa6433c47738502 0x5fc0da482f852e 0x20c61c682f0836b) (w 0x20aa419c29d0a9d 0x674251482b853a 0x6142488486906b 0x21e043812e890f)) (q (w 0x13a241bc5850b89 0x13a241cc04d009e 0x178a41dc0490096 0x16142e845e38f32) (w 0x17c10245858c4a 0x1e6614b86708c4b 0xb3441ec7d904fd 0x21060e18210907f))) (q (q (w 0x9f230ac8370c29 0x18ec2f64837833a 0x178631d85e08bdb 0x11da421c0d50ce1) (w 0x12dc2a84845871e 0x212619380a6908f 0x1b7636e821d0cb5 0x1b72425c201043e)) (q (w 0xa7438146dd8c92 0x213e18d830c909b 0x184a428c3f907e6 0x141c3e846138c6e) (w 0x214e1e682f08fa3 0x147429081cd09a5 0x103c20982f090ab 0x106e20d82f090af)))) (q (q (q (w 0xbc242cc18d056d 0x9dc2a2485b878e 0x153a42ec55b0ac2 0x1854140485f880a) (w 0x74426846158942 0x1582430c55b0abe 0xe2c1c34863839a 0x1f4e3e98818870f)) (q (w 0x6da2dcc7eb0b71 0x423f5c28d038a 0x92c16c46658cca 0x27a432c18f0326) (w 0x1cc051823f0062 0x6260c4801090cf 0xb5c434c1c90569 0xe6c178486b85b2))) (q (q (w 0x21be039812c90db 0xa42438c4810a65 0xd1423c487384ba 0xbac20f887588fa) (w 0x2e43de487785ca 0x9741614879825a 0x11ec18f847890f7 0x1cc0b2812c90fb)) (q (w 0x64401782f090ff 0x220618d830a805f 0x112e22582eb0899 0x18a2226c38508d1) (w 0x97415f46298c16 0x22161e885309107 0x157a443c1e90581 0x61a444c55b03a2))))) (q (q (q (q (w 0x9a4293857b8af6 0x1fee28087fa8a4f 0x222e08f87e107b5 0x14da446c0d1023d) (w 0xe5c23d488f84ba 0x1214298489182de 0x1fa63f481229127 0xb24166489584fe)) (q (w 0x1f5e3eb82cc912f 0x11dc23c816b074d 0x147a44cc2eb05ce 0x12f4291489b8482) (w 0xf743f78468913b 0x106e20c841a913f 0xaf2436c39510d9 0x1e2c23448a184e6))) (q (q (w 0x1542451c1210f17 0x1e1e25c840b0f0e 0x229632081370cc1 0x29c051801b0061) (w 0x210642082148037 0x18a430448a78a16 0x18a612e85328c13 0xb02454c5650dbd)) (q (w 0x22b627488ab809e 0x22be234880106ad 0x9fc3eec7dd0bed 0x47c21683da9163) (w 0x175c31f85a10be2 0x48a2d0c60d0c06 0x47a2f8c3db0fc2 0xdf4288463f8f16)))) (q (q (q (w 0x22a645486d69167 0x1f8e06c87e3023d 0x12ba43dc1e910f5 0x97429a48b58982) (w 0x22e612e82bc916f 0x136415e48bb809a 0x177c17148bd84ba 0x13dc0d488b48bbf)) (q (w 0x140c2b948b58332 0x3540ac889e917f 0x17de30585f69183 0x225a461c1e90f55) (w 0x1722462c60d0baa 0x941f945c98bae 0x841b548c787e2 0xc341f848c986e2))) (q (q (w 0x232418748c7918e 0xdf428a436b86d6 0x232e20a88609193 0x6da466c41508ed) (w 0xa2c14681b78046 0xa340c781b6919f 0x13e42b941b78516 0x234e06c811e91a3)) (q (w 0x14f42ee86010c59 0x12e424e462d85c6 0x235605e828c893b 0x131425781c50ac1) (w 0x23660d384ae91af 0x236e19b80050615 0xc2a46ec5010ae5 0x12b446fc4af004e))))))) (q (q (q (q (q (q (w 0x12b43ca84b491c3 0x238e25e855a8f2b 0xa32472c0b90585 0xcc41b548e78aae) (w 0xdae1788503070e 0x14d2474c1c709a1 0xb8a475c54104a6 0x9cc2a342e38bba)) (q (w 0x21d22eec5310a6e 0x105446348ed82ce 0x189c2ce812091df 0x36413f45e78bce) (w 0x215627c88548c4f 0x1192478c40f118d 0x14419b48c5918a 0x11f2479c4e309c2))) (q (q (w 0xafa47ac47b079a 0x114c42248f78202 0x23e61ba8468908b 0x1472182c30507e1) (w 0x11c09748fb897a 0x48247ec5710256 0xa5c16848ff80c6 0xa34011828a9203)) (q (w 0x241602783369207 0x6ca483c2ab0abd 0x125c2a241b382fe 0x98e0c182628a8b) (w 0x1eba0dcc17f0371 0x125c2a347af892e 0x133e24984ce8a8f 0x1352268c49309a1)))) (q (q (q (w 0x125427b44d58926 0x134e24984d289ef 0x1b723e8c4570fa1 0x5fc40f46dd8596) (w 0x23b622a88ec903f 0x14f2466c4511199 0xb74197453d891e 0x5e60bc81d885bb)) (q (w 0x93a0ecc48b0975 0xb7c1d9424f82f6 0xcbe0be848285bf 0x1ed21d9c45510fd) (w 0x424443448389fe 0x1ed622288988977 0x2302293c48f0a4d 0x2445a487f8802))) (q (q (w 0x15f62be8002910f 0xa2bfc57f0005 0x15e400145778aee 0x15e62d181868007) (w 0x61a2d1c5a5030d 0x18dc2c641878b52 0x163e305858e8b1b 0x16b22c8c5d70b21)) (q (w 0x18c42bb45a58c76 0x168e31885a28aef 0x15f2001c61f0005 0x1804171457d8c02) (w 0x16562e5859485c7 0x15fa2d4c5cb0b7d 0x5fc008457f8b96 0x62e0c5801082ff))))) (q (q (q (q (w 0x420c2c1850021 0x60c00841818302 0x16b634b80108307 0x422dfc6c70021) (w 0x1b2c00845cb8d9a 0x180633f80108baf 0x42305c6cf0021 0x240cc40118c8e)) (q (w 0x3600681988013 0xcba007c00f0331 0x149a0ccc48905c2 0x13440b42e182f6) (w 0x122624a8886865f 0x30c0c183090775 0x3400481828a4f 0x18c61a585208c3f))) (q (q (w 0x145231bc10b057d 0x16f231dc2cf0b0a 0x1df42a8457d8afa 0x191e07c88d28b7b) (w 0x14da33fc3c71109 0x15ca1e4c5330792 0xb1c2c046978a0e 0x38406d81848d8f)) (q (w 0x1b3605e83ba8d97 0x111c1cb816b08f5 0xb443bf85508d9f 0x205e27d85728eff) (w 0x3400780090d61 0x179e2f38358910b 0x2232443c0630702 0x934438489981f2)))) (q (q (q (w 0x221e09e888690e3 0x36e12f80db0519 0x138245ac0d11115 0x7dc27b48c189d6) (w 0x5fa485c4e91213 0x1dc097490d803e 0x244622988be921f 0x161616885850a2d)) (q (w 0x46c08b80b7018d 0x1b6e36d8884816f 0xb32442c2eb0841 0x2f41de491382b2) (w 0xafa05ec3f707e2 0x91416c491584e6 0x246618084ac922f 0x148a3c0c5010f01))) (q (q (w 0x12142ee491b848a 0x247e24284e0923b 0x5c2bf49218a02 0x17bc1ad83570072) (w 0xf641ee80af05be 0x2be0b482d8802f 0xd6c1ab803905b9 0xb762c0861a8073)) (q (w 0x119230dc30107e1 0x249616689238f8a 0x249e25a831d095d 0x6de2a387af036d) (w 0x121448f833f11e5 0x24ae18483f69253 0x9fa442c2e51109 0x414160492d853a)))))) (q (q (q (q (q (w 0x11ea498c1e9125f 0xbe41ec493390da 0x24d60f082c087b3 0x1144499840f08f1) (w 0x24de12e828a9267 0x14c429982610775 0x13a41a589089273 0x17842dd490989c2)) (q (w 0xc0c1fb40398072 0x24ee15582d48bc3 0x12bc25680270365 0x24fe27884e0927b) (w 0x250620b841105e1 0x24624a1c4c30959 0xc6c47049198986 0xf4442e4945895a))) (q (q (w 0x1d8a42ec4bd11c6 0x231a3b1c3cd068a 0x13c428e494790b6 0x71414381b29293) (w 0xa1e1fb84b10046 0xaf416080bf04c5 0x12c619688c084c7 0x157a460c25b0521)) (q (w 0x94415f494b854e 0xcf419f88cc929b 0x22060128880929f 0x14ca4a4c86d1291) (w 0x15044a548e791ce 0x2546067811e9297 0xb944a9c2eb0839 0x150412b853492ab)))) (q (q (q (w 0x256612e88ce92af 0x4b24adc2710579 0xbc24aec07f02ba 0x8f4290495f89e2) (w 0xc842ad496189e6 0x140c198893e92c7 0x18d631a8464927f 0x88e11182250b01)) (q (w 0xb5a112c0d90245 0xcfc42949658556 0xee406f83f290a7 0x25a629f853092cf) (w 0xe24418496b876a 0x20c60e485228713 0x216a12cc2590a69 0x1824234485b867e))) (q (q (w 0x15ca4b7c51112db 0xbf44a1497188ae 0x182428b49438a0e 0x25d61c2844d12e7) (w 0xa021b9c2ff06e5 0x344091497781aa 0x25ee067889492f3 0x25f6178834b0a39)) (q (w 0x15162ae83cf0a89 0x4c23cac4850f29 0x1594374497f81c6 0x231622188c49303) (w 0xb0a4c1c2a30de1 0x1214274498583ca 0x26260f482c2930f 0x249620582a31249))))) (q (q (q (q (w 0xbc24c5c5b10409 0x61a4c6c447088a 0x1ad20c3c2190436 0x24376800f001a) (w 0xf3c1e28530931f 0x264e06886669323 0x26424cac1e50581 0xf141dd4997890a)) (q (w 0x229c0dc82149333 0x200e0688802914f 0x252620c89490835 0x4b24cdc1a3095d) (w 0x267622a810102c2 0xaf2366c3c50d99 0xd0419b499f84ae 0x268e27489a189c6))) (q (q (w 0x263a4d2c80106b1 0xe4423d46ed8dda 0x269e11c82d8931f 0x1bca4d4c261057d) (w 0x26b637489ab8aca 0x31606281030229 0x1dfe10f84b90efd 0x29c0e983290035)) (q (w 0x26c60e381b8935f 0x242e48f84851215 0x247e12b85410a65 0xaf24d9c16305b5) (w 0x4824dac2c1017e 0xce428849b781f2 0x185c2f4837906ae 0x19f219cc6110c42)))) (q (q (q (w 0x184c24f437982a2 0x12dc0cd87728a23 0x60a4dcc4ad096a 0x20324ddc0bb003a) (w 0x81a4dec18d045a 0xa2416145b98b72 0x1f6e3ed82d0937f 0x60a4e0c0e30d89)) (q (w 0x1df42a649c38176 0x271e0f68574938b 0x8524e4c1ad051d 0x1f6a4e5c18102fe) (w 0x71c0d947db852e 0x19ba0d9c4ad096a 0x1e6437549cd82b2 0x273e18484b48f33))) (q (q (w 0x1d324e8c0dd0255 0x16942bc49d39022 0x169610f87da8af3 0x80a480c21f1201) (w 0xc741fb45b18b62 0x170413e49d5864a 0x84427427d8b9a 0x1cf21fcc3f907e6)) (q (w 0x12f4257484f833a 0x2766429847a93af 0xc3a4afc81312bd 0x131c28e430f8636) (w 0x138c1a084e893b7 0x27761f089388683 0x1c432249df8ae6 0x18432749e180ca)))))))) (q (q (q (q (q (q (q (w 0x277a4f0c9e10d3a 0x5ca4efc5311322 0x29402b8939082a 0x17c4f089910142) (w 0x27962b2870493c7 0x159439549e78df2 0x145c1be89e98e8a 0x87c10287830c42)) (q (w 0x159438649eb93ce 0x27ae4f589ed8e36 0xbe41ad49ef882a 0x12dc4f7893893e3) (w 0x13440e981cd13c6 0x124c4c8832505e2 0xe141be864e93c7 0xe0428b49ef8a2e))) (q (q (w 0x27d6387865513e7 0x1cca4f1c9e31151 0x27e63ad89f78aca 0x38c36649e393c6) (w 0x1bec480867093f7 0x27bc49c84150dd6 0x8143c185cd0c42 0x17c25b89f90c92)) (q (w 0x4ac099813100ee 0x22a4298899113f6 0x277c2b8850313c6 0x79415c88c305aa) (w 0x13440e6855903ae 0x25ba4efc533064a 0x27b44fc89e906fa 0x213e42786ea92df)))) (q (q (q (w 0x26961be89a508d1 0x87c3bc49e393d2 0x19c437d8799019e 0xcb44d286a30dd6) (w 0x27e44b784eb09ce 0x17c09388a913da 0x24c40b9412787f6 0x49c01481890212)) (q (w 0x24e420a83e507c6 0x14cc29880c31322 0x62617c8802824f 0x49a3ccc19d0fb5) (w 0x49e1a085030a0a 0x42a4d2c9911271 0xcfc1a183330236 0x140c4b784eb09ce))) (q (q (w 0x13ac4b743338682 0x27e44f1832d09ce 0xccc097805f13da 0x269420a83e5018e) (w 0x23a425b83fb024e 0xb54281857103a6 0x14cc061818f0582 0xd042ac84d1039a)) (q (w 0x264419282f113be 0x1d5a093c4930a62 0x674199c7310aca 0x25be3158589040e) (w 0x27bc4fa49a5935a 0x196c0ad873e93c7 0x279c36e89a513c6 0x29a4d2c05f00ee))))) (q (q (q (q (w 0x2694048810b00ae 0x269609980470306 0x1aa434c896f13c5 0x279c4f086dd0f52) (w 0xf944d280a5025e 0x30c4c88939082a 0x4cc45485330a62 0x1a6c0a2864c92df)) (q (w 0x25bc09349a58df6 0x140c2b881d3096e 0x13440e682c105aa 0x277c1a085050ab2) (w 0x124c4c8832505e2 0x156641b88a8824f 0x1a840958829025d 0x4cc33787a70282))) (q (q (w 0x1abc080812a8f4f 0x10ec33d86950282 0x11a409987a70872 0x118e4fc837d08c6) (w 0x27b23d3c5650e35 0x171c3e189e908c6 0x187a231c3fb0ab2 0x20a613889350562)) (q (w 0x14144d684630665 0xf941f08573117e 0x15741498939082a 0x14cc298824d024e) (w 0x110c23241279322 0x14c44ee88dc906f 0x2774298496f9322 0x33c3bc49df9322)))) (q (q (q (w 0x19d410f815913c7 0x1dc39e87530d4e 0xa423186ff00be 0xa4c40f89ad1052) (w 0x118a414c415049a 0x1d4c33b8701052e 0xb5402f89eb0dde 0x12dc47481cd0052)) (q (w 0x187c01588290aba 0x247c46182b903c2 0x141429980c3049a 0x14c41f183e50ae6) (w 0x139c0eb82ed0752 0x10541d18347067a 0x277c45f89911272 0x22a44b78127063e))) (q (q (w 0x49e4ef85730a0a 0x23421d4c1c90ab9 0x14c44c8812713ba 0x13e427984e2824f) (w 0x20a620088b488c7 0x159433786a10e3a 0x19ec41486ae92df 0x4cc4f4896f0e52)) (q (w 0x244422d810b0236 0xb0407b804f066e 0x138c0fe84e9075a 0xbc41e5867f12d6) (w 0x9c430f81e10682 0x14cc061855f1112 0x14c4093855b0926 0x115c48243cb8ae6)))))) (q (q (q (q (q (w 0xb9c49c85730582 0x7841a084e90796 0x22242af82710c3e 0x30c093855b0926) (w 0x1baa1e5c5330a62 0x225437286ef1166 0x4cc090859d102a 0x31c050811b13c2)) (q (w 0x3a4002801d0216 0x3dc06482931152 0x159435040e98892 0x3a607488298d5e) (w 0x11dc23e810f089d 0x9c412680e892df 0x424071818281d3 0x13ac160896f01d2))) (q (q (w 0x140c28284b703fe 0xc8419482e705ca 0x118c280886113aa 0x157c138861f03c2) (w 0x14cc29880c31112 0x15c4093855b0926 0x241416040e98796 0x24160f081fb09ce)) (q (w 0x7f42738045066d 0xb94281890501d2 0x118c1e5850110c2 0x157c138861f03c2) (w 0x14cc29880c31112 0x3a6093855b0926 0x2782482c37d06b1 0x24e24b7c05f0142)))) (q (q (q (w 0x140443082e701d2 0x187c0f084630796 0x22242ad82710926 0x14c406181270abe) (w 0x1c434d40e98a66 0x242e541278dea 0x221e5c74b001a 0x187a2e5c22f0452)) (q (w 0x6e24eac22f0452 0x836108820d0a12 0x84410780471219 0x21e22d8086921b) (w 0x277616089b51219 0x342d649df83b6 0x1a9400786a50012 0x13fc116890c93d7))) (q (q (w 0x14cc1e487ae93df 0x27d627f820e8f5f 0xc2a2a7c6350a9d 0x121425a49fb924e) (w 0x1bfc17c86f693fb 0x27fe24284ae8def 0x28060e481c5041d 0x1c5a4dec4ff1379)) (q (w 0x1a52501c37f070a 0x1b1221dc4390876 0x2032502c109020e 0x19ba503c19509e6) (w 0x148a504c7370816 0x3f44e84a0b90da 0x21461dc885081fb 0x274622c810713a1))))) (q (q (q (q (w 0x1ce2506c5051345 0x283e21d86890886 0x4b4508c0490581 0x21d42274a138212) (w 0x9c415d487588f2 0x4b44dd82be8577 0x19432549bb9426 0x28360f28a0c942b)) (q (w 0x13a22edc5050bb5 0xb9c2274a1783ca 0x283c21e4a1985ca 0x21f650c887c887b) (w 0xb6a500c1e51401 0xe741784a1b8562 0x8c1094a1d872e 0x270c2b88a1f803a))) (q (q (w 0x118a510c28f0516 0xc944744a2383ba 0x11f2474c55d0abe 0x289628b813306ea) (w 0xafa513c2eb0749 0x28a613988a1009a 0x144a515c37d08cd 0x14ac2434a2d8972)) (q (w 0x12f427d851e945f 0x1a6414b86629463 0x28d60ac86629467 0xa3a51bc2b105a9) (w 0xe7c1784a3987d2 0x23be22888ee9477 0xef405e80070619 0xc3621c86a0817b)))) (q (q (q (w 0xef633e814d0cc5 0xc6e192831b0f01 0x24f251ec5650d5d 0x1c1dd4a3f89aa) (w 0x1f2c1034a418616 0x29160f484e89487 0x12fe27884bf05e1 0xdba523c4c305e1)) (q (w 0xa2a1b6c36d0ae2 0xaac2b0436f8556 0x1cec1ff89d29493 0x1e761ff879c9497) (w 0x1e7433c84010e85 0x1e3e3c7871e8f3b 0x293617382eb074d 0x1c9e3ce878f0e4d))) (q (q (w 0x1e3e33584010e15 0x83a3cec22905a9 0x14142b94a4f8092 0x293e527821294a3) (w 0x294e120823b13d5 0x295615882af13d5 0x15842ae83cf12bd 0x295e06a866292bf)) (q (w 0xafa4a8c13512a1 0x10742ad425584aa 0xba424b82ef0926 0x2966284857285d3) (w 0x1ea4322815b0d45 0x296e022805c8f53 0x1bb611c823f0dd9 0x103e23d840f070d))))))) (q (q (q (q (q (q (w 0x92a52ec85708f9 0x1b9252fc86d143a 0x264c3734a6180e2 0x264e1be84688dcf) (w 0x1fe21f2c3e50d99 0x13ec47d46cd8a0a 0x1ea63d489a48ff3 0x2572182c4570609)) (q (w 0x3c30f48fb88b6 0x226609a88988c3f 0x177225fc495097d 0x13e44a445dd9012) (w 0x142e28588a69293 0x219a453c81111d1 0x114c1b54867800a 0x244002809286d7))) (q (q (w 0x3b400380f08123 0x3b6280890a8127 0x219a078c1951379 0x1404494486782c6) (w 0x242e0ac892491d3 0x14ca3cac5010f29 0x21e2492c3c90a8e 0x121446f487988aa)) (q (w 0xdfc32f48df8f02 0xbe425049298e36 0x257619e83368943 0x23ca4a9c9530749) (w 0x26f617689a5892a 0xa9436d4a638922 0x1df442346db8552 0x124c24a851e908f)))) (q (q (q (w 0x1c6c17c875694cb 0x29a60a6868294cf 0x12be257892709a9 0x29ae3ab84b90ebd) (w 0x1c3a0ecc2dd03b1 0x198a16ec6550702 0xd0427b4a6d82ae 0x3c4e54a6f89c6)) (q (w 0x8a411785cb001a 0x34007860a8b97 0x12d24e5c74d0012 0x18d42a849fb93f6) (w 0x29c605c810a8c6b 0x24ea194c3290061 0x2e415f493b8476 0x29d612e87ae94e7))) (q (q (w 0x24da53bc44710ad 0x1d424acc9590386 0x1d363a6874b0a76 0x182c3e7853b0795) (w 0x1d34004800d001e 0x3400781848a77 0x187a305c4910012 0x3c0bf474d84a2)) (q (w 0xac411782d494f3 0xb04027810a94f7 0x14144ee4a7d936a 0x1e410a4a7f83ca) (w 0x8e411f874c80f3 0x24dc011828c9503 0x1d341464a8384ba 0x177a542c023034a))))) (q (q (q (q (w 0x9dc29942238446 0xc8418f8560950f 0xbfe17f836c9513 0x138a545c50509d1) (w 0x1912546ca6f03f6 0x37c1464a8f8442 0x2a4e25c849e9523 0x151626485451491)) (q (w 0x5a54ac0e7051d 0x3543b9401785f2 0x182a3b9c29d080a 0x157a54bc2a7055a) (w 0x3c3324a998566 0x19cc0048673001a 0x3c00481809537 0xaa43058924953b))) (q (q (w 0x115c3864a9f8556 0x3400486bc9543 0x1b92551c713001e 0x81a552c715033a) (w 0x60415e476b8ed6 0x3c0068009154f 0x364067866c9553 0x18560ce86148cdb)) (q (w 0x3400780090d89 0x5440a686409557 0x454020805a82a3 0x19b43734aad8236) (w 0x4f40a086548cdb 0x1cee39d8aaa8dcf 0x202a1e5c00f0795 0x1f2c1ac4aab833a)))) (q (q (q (w 0x6743aa47cb840a 0x1c43c647558de2 0xa02558ca2b155f 0x58c16c4ab381b2) (w 0x127c29c8870956b 0x160c309854d0f5a 0x78445c47ad8efa 0x2ade0eb820290e3)) (q (w 0xb3a55cc01d0255 0x4fc3384abb843e 0x2afe06a87da957b 0x2b0614b813f0599) (w 0x5fa561c34f09ed 0xa340118a2914e6 0x28a613982770516 0x202a562c0710e1d))) (q (q (w 0x2af437d4ac780e2 0x87403087789593 0x16a62d4862e9597 0x18be24b84930ab5) (w 0x192642586490e01 0x28c04f81cb0491 0x19d409f86a6813f 0x212e11a82d88493)) (q (w 0x2b3615e8285041d 0x20f614b883d1201 0x48242cc19310b1 0x10fc1714acf80c2) (w 0x1b1e16286c685c7 0x5e24ddc9bb0255 0x10fc2ef4ad1806e 0x2b441034ad38882)))))) (q (q (q (q (q (w 0x11041714ad18406 0x2b56336869e85c7 0x26ea47dc10111f5 0x13ba56bc10102c2) (w 0x12c4482433b8676 0x1c409044b19166 0x3fe07f886e89df 0x2b66080815f1375)) (q (w 0x1c7256dc4bd0ab9 0xe4423e4add8aca 0x111450e4adf88a6 0xeea570c47d08f2) (w 0x6e2571c5370792 0x17c1094ae58386 0x2ba60cd820e95cf 0x2bae2a082af0abd))) (q (q (w 0x209a057c235015d 0x7c4d848278a72 0x2bbe2638a0a95db 0xbc23c3c37d0f0d) (w 0x2bc629088130696 0xb5a3e0c4530f81 0x111c20d4af3855e 0x148257ac47b08fa)) (q (w 0x5bc4c74af789f2 0x2bc61e68af0931f 0x27ea57cc7a30409 0x7ec27249fb890a) (w 0xe6451d4afb83e6 0x293c50f89c28733 0x270e0d689c90516 0x23624e4ca4f1441)))) (q (q (q (w 0x74428f48d983a2 0x28ee20d84789443 0x48c0cd80c9051d 0x257e4af851e95fb) (w 0xaac25e8237119d 0x1cd62b1873495ff 0x1cda2bec57d049d 0x11a2580c75f0872)) (q (w 0x78c497478d8f1a 0x2c0e2b28652925f 0x24006817f0521 0x462582c74d001e) (w 0x164c07d4b0783ea 0x1e8c10445778aee 0x1e8e0eb85938246 0x17ba584c1f70581))) (q (q (w 0x2cc16f80fb0b2a 0x5ec058857c8167 0x15f6030865281f7 0xb022cac4c90a45) (w 0x108c44545ef960e 0x13d627a84e48847 0x1a12445c5650e69 0xbe441a4b078592)) (q (w 0x2c2e264895e906b 0x79403c4b0d8486 0x14b429780e880f3 0x10ec2218688961f) (w 0xff41bd889e8887 0x78427a42f585ea 0x2c2e1208b0a87fb 0x280c327837d0cb5))))) (q (q (q (q (w 0xb540f982c09407 0x1ce42b3875c9623 0x43c15f475d9116 0x2c4e1a784e09117) (w 0x11a421c837f0e19 0x15943374b1588ca 0x2c66192841c962f 0x2c6e0ed822b0421)) (q (w 0x199a530ca610d31 0x19a2333c82f1306 0x295a417c82f109a 0x19ea426c3d70cda) (w 0x118a4c1c66f0aca 0x1c40914a5783c2 0x84a58fc0d1163b 0x2a72590c231033e))) (q (q (w 0x22243054a9d801a 0x3c006810a9647 0x1ee63dc8208964b 0x15c426482430a3d) (w 0xf2e3a583ca964f 0x15c43058a9d09c5 0x874032882c9653 0x232610f88c8905b)) (q (w 0x34595c17f0515 0x18245154b2d8012 0x25cc51546099192 0x10e439948c986fa) (w 0x10e432949738eb6 0xc343574b2f8cbe 0x284023810a861b 0x28ac3e287a0808f)))) (q (q (q (w 0x2a7459282c29663 0x2cce0cd8208964b 0x27c2348c5670d21 0x20a2521c19d1486) (w 0x7341234b3588b6 0x123c245854a848f 0x152e25e8560891f 0x2b8c59bc7f10309)) (q (w 0x1ba259cc25d1506 0x145a59dc71d01b2 0xfec2308561096e 0x108a59ec62b08c3) (w 0x15ac3eb44238852 0x108c232456b8ade 0x61457144238b42 0xb022d0c25d1506))) (q (q (w 0x1c08541df83be 0x187c59247d7800a 0xb040fa8110964b 0x13142648752967f) (w 0x2d060cd819d03aa 0x14725a1c2730c3d 0x91e2b88521048e 0x2caa596c61f1659)) (q (w 0x12144e74b2b8306 0x1fc44818180939f 0x15c44b04b45857a 0x41408186c492c3) (w 0x2d2622d86a0968f 0x15c44d14b4b8e1a 0x2d3624084a29347 0x12825a7c5410abd))))))))) (q (q (q (q (q (q (q (q (w 0x182c4d144a1833a 0x2d4622d8a9d001a 0x2d4e37282990e31 0x34004800f0c01) (w 0x2d5e262855c96ab 0x2c3640885711619 0x34004800f0bad 0x2d6612682828baf)) (q (w 0xaf25adc5410ab9 0x230c1a04b5d96b2 0x2d86172879496bf 0x2a725b1c13b0d05) (w 0x2d9e0e68b6583e6 0x2da609d81450c85 0x484547ca8f0d51 0x2dae2c4879b040e))) (q (q (w 0x2cb25b6c61f15c5 0xde43224b2d801e 0x884327437996d2 0x15945504b698e2e) (w 0x16241024b6f8e36 0x268c4de8a9c96e3 0x197a4dec60b0ae2 0x4dc3454b739606)) (q (w 0x2dde2b2872e96eb 0x2de615f87f10215 0x2dee0a381410cd1 0x108a51ac1471469) (w 0x2d5a211c0d10802 0xa944e54b57855a 0xb6416b8239047e 0x182c5b64b7d82d2)))) (q (q (q (w 0x243614b6d801e 0x2a6a007c00f001a 0x5140a086410472 0x1fc4538828c96ff) (w 0xb5c0b88a81057e 0x4ec3304a7185aa 0x175a1dec3bd0282 0xbe43a945d78e92)) (q (w 0x19ac20587189503 0x2e0e08787689703 0x3a5c2c169134d 0x2bf4103400f8e5e) (w 0x190257ec5890f36 0x2e041bf865d0816 0x2ad25c3c46508ce 0x55c3214b898472))) (q (q (w 0x2ce20a8c1510cc2 0x248259cc45901b6 0x19125c5c98703ee 0x17625c6c9eb170a) (w 0xdfc5978439170a 0x169a5c7c46908ca 0x1d7a2d3caa308ae 0x2a6a5c8c67b0816)) (q (w 0xa945c28b7d0816 0x2a843854b7d8556 0x3c5c286529543 0x2e5621e84649727) (w 0x24a25cbc0610245 0x2e6623484650872 0x8ec57f82731659 0x9ce4838a491022))))) (q (q (q (q (w 0xc343ad8afd1679 0x9cc50184670872 0x85c4f08b9907f6 0x292657e86a0920f) (w 0x2bfe550837f0ca5 0x11841fd82730e65 0x2bfc315846908ce 0x11864f082171492)) (q (w 0x1194597844d12e5 0xf5e1eb845c92e7 0x2822524c45f15fe 0x292423483fb04e6) (w 0x28241eb846095ff 0xf5e22f8aff12e6 0xb5c0b4845f1729 0x28243178a7088c3))) (q (q (w 0xf5c0b4846107f6 0xf5e16a82d708be 0x11865c384391721 0x1d22483cb99120e) (w 0x10ec53887131456 0xf5c4838169048a 0xf5e16a82d708be 0x1d344a681031689)) (q (w 0x25cc11d800f0e93 0x1c74538840102d2 0xb5c22f872f0cde 0x1d242ec490785aa) (w 0x9cc39347498ea2 0x1d2421c846507f6 0x9ce16a845f0476 0x1d2633d84010e51)))) (q (q (q (w 0x9cc4b98aff8aca 0x115c48382d702e2 0x1c82139c45f07ae 0x10ec53884651496) (w 0x115c483827302d2 0x9ce22f82d707ae 0x175a1ebca4908d1 0x25c5c94245848a)) (q (w 0x91611c82448baf 0x11941eb85d7141d 0x9cc15582a51412 0x11862308b9887af) (w 0x10ec21c8b8f0e35 0xca4023490788ca 0x7dc0fe87d7136a 0x29942908b251612))) (q (q (w 0x1dd412283751236 0x2e0421d8a2b08ce 0xf5c230890716fa 0xaac152845f0ae2) (w 0x211c291404784e6 0x48c4b9859b0476 0x1c740688b8500c2 0x19bc0078b930e6e)) (q (w 0x10f423483750ae2 0x91622f872708ca 0x10e433d84230e51 0x2cd43938465048a) (w 0xa94155804708ae 0x11e22f82730526 0x91616b816914e1 0x1a94389807115f9)))))) (q (q (q (q (q (w 0x91616a8217048a 0x9ce40781d716e1 0xca610b8afd14a5 0x4140cd8a950305) (w 0x1b4c588820704b6 0x117413983290496 0x80412289e102e2 0xb5410b82d70b12)) (q (w 0x5a42be8122848b 0x19bc38e8a7101a2 0x115c16b8b490e5e 0xa3448180ea84e7) (w 0x9464a682510206 0x2a6c32b80d1172d 0x8ec2d38b2d14a6 0x223403086408653))) (q (q (w 0x2b3c34f43d78242 0xf5c402443b8ca2 0x1b4c58880f70876 0x5c412883290496) (w 0x1c820b8c45f0402 0x1a94339868d1132 0x9cc0b8816914e2 0xb54122835108ae)) (q (w 0x5c63cd845f05ae 0x91607b81210d41 0xafc12e87350e71 0x18343cd82450497) (w 0x1d2c5824245808e 0x48c53a80c90ace 0x28f2128c9eb0c16 0x94449a80f70242)))) (q (q (q (w 0xaac152879b048a 0x2784023860d02e2 0x2a8c0388250848b 0x1e6c5c28b8d0bae) (w 0x18340b882ab054a 0x25e1228097008e 0x1c433580d11541 0x1aaa122c121023e)) (q (w 0x914357856310e2 0x1e6c007824b01ee 0x11c3068171054a 0xafc12e8690848b) (w 0x92e09089b701ee 0x28f4125807116dd 0x117c04b824508ba 0x25e023860d0f36))) (q (q (w 0x169c53a853b10bd 0xa4c54d860b1396 0x92e438875c848b 0xaac04b8351048a) (w 0x18143be8171054a 0x1d72023c0470c1a 0x5c60e18097926e 0x11e02382a905aa)) (q (w 0x27ac0ab82390c89 0xa941548b7f0cc6 0x11c09982d705b2 0x9162b183ca808f) (w 0x286a128c2410b29 0xb6a139c23f02d2 0xf2e11f832982d2 0x1a5438d8071136d))))) (q (q (q (q (w 0x10ee2b28b9087af 0xdf43ba453b9412 0x117c23284671702 0x16560a28a6c8afb) (w 0x165432281410c81 0x169e2b285d88b2b 0x175e38680650ca5 0x194c2eb8221040d)) (q (w 0x21c454f46578e66 0x1d7459c825d054a 0x2532023c9e7008e 0xf4c06346738202) (w 0x280a08bc111022e 0x245a348c2390476 0x2e4441469f82d2 0x974541828d01d6))) (q (q (w 0x1aae00e88728d4b 0x2c520c4c0710311 0x118459787391412 0x187c54f4461970e) (w 0xd142244713854a 0x1cd61528a9e8e43 0x1cd446e895905a9 0x6123a5c25d10e2)) (q (w 0x1d2a06fc0df01ce 0x1d2e16580470402 0x1e323bac2450bb1 0x15123c6c07106fa) (w 0x1d722a2c2a9031e 0x2453c474b8e96 0x70c16a4805801a 0x452423c28b119e)))) (q (q (q (w 0x188428b489982d2 0x241e1108974919f 0x2d523dbc7b70409 0x7a4595468d8d1a) (w 0x25362b286c29237 0x27405183230061 0x2760fe8ac28063 0x261a051c2010c91)) (q (w 0x9e442641fd8a02 0x77e08281de8647 0x2e2a324c45716dd 0x14243df484d8a02) (w 0x25ce229898e8f7f 0x237a07fc15d01fd 0x2ec539415d8a02 0x25d628489c291bf))) (q (q (w 0x2dea4c3c5711391 0x2994406498f96fe 0x76624581d8901b 0xcea4dac2e715dd) (w 0x50c565433b891a 0x1ece53287b29387 0x21e24afca6512bd 0x141403c487982ce)) (q (w 0x27265328af080f3 0x2c2a462c1531189 0xb9c51349cb8322 0x2cac084887a944f) (w 0x2a7251ec0db1506 0x13745714a4983ee 0x97445c82bf020e 0xa9416b4a4b8ae6))))))) (q (q (q (q (q (q (w 0x1d042b3872a94a7 0x159e52581670e96 0x97443887350d49 0x1a722b3c5670eba) (w 0x191454789f30a06 0x1d0607f86c48d4b 0x107e23e88f5083d 0x21a43bc877074e)) (q (w 0x4f4337408781c2 0x190a070c6a10ca6 0x22943314a4b827a 0x1abc09a8694914b) (w 0x229409a8a4a94db 0x22e40f987349497 0xe044f84a7184ba 0xb6453882d694e7))) (q (q (w 0x25622b3c75d0ace 0x212400d4a7191ba 0xaa416b401b88fa 0x67c28287f69093) (w 0x159c52888a894f3 0x25d64ba88a88acf 0x1c6c53380631005 0x1ca4357865f0cf6)) (q (w 0x19545ba86a2951f 0x1414271437986f2 0x2a5609a868a89c7 0x1ab435384b90d49) (w 0x8845b946a58d52 0x18ac352880b13f2 0x27a40b789e116d6 0x3dc45481330e96)))) (q (q (q (w 0x66c16d80c910f6 0x28f4548828d02fe 0x1cd4541893714e2 0x15cc12e88bf10e2) (w 0x237452885670eba 0x186e30d82f08acf 0x29e22b3c8d10acd 0x52432246a5845e)) (q (w 0x229652588a50cfa 0xaf251ec25b1521 0x292e3a6828b0416 0x1dfa538c25f1521) (w 0x28d434d4a918546 0x55c3264a9f96f6 0x9743f588729543 0x61453a8b2a9547))) (q (q (w 0x96c3f588c09587 0x424082867c8fd7 0x16c62d882ce9183 0x19a24b6c96d0a2d) (w 0x2d8c34d4aa19542 0x54c0a3867c9597 0xa8c33741539596 0x62c0c189249597)) (q (w 0x15943e74acf830a 0x8cc0cf820e95df 0x13cc0784af189fe 0x30e06188d481e3) (w 0x1bd246ac87b1585 0xbc19546f78dee 0x30429b44cb8996 0xd8419b40bf817e))))) (q (q (q (q (w 0x56c0ac864086c3 0x2b0e33f844882b7 0x2bf63548a910cc5 0xfda584c13f0cd5) (w 0x14fc4654b0b804e 0x97c1dc85369623 0x1e8410f87d4962b 0xc8e1918ad4964b)) (q (w 0x19fc2ee885b1211 0x2b560a786409213 0x190a487c0e3121d 0x1982595c14b02aa) (w 0x5540084ad595aa 0x59c23c40118cca 0xf4418288ca9673 0xc1620a862f078e))) (q (q (w 0x1ef2285c1e30a15 0xfc2077c87901de 0x93449648798632 0x2cf608483b2925b) (w 0x2b525aac1e90301 0x20bc3704ad59656 0x1bfc55586e0905f 0xfda555c69b024e)) (q (w 0x1c825b1c021003a 0x1b9c3514721944e 0x1be22cac5950ce2 0x1a22373c6a1028e) (w 0x1a6a5b7c66f0296 0x1a0e3418669026a 0x1be25b8c13f0cc1 0x18c3dd49cd939a)))) (q (q (q (w 0x2df614e89b896eb 0x2dfe4c681610f91 0x12141a5867f089d 0x33c3b34b8791d2) (w 0x12444d247679582 0xb941738448934b 0x238e2a088e29583 0x56c33881550ca9)) (q (w 0x12141a58ac282b7 0xd143184ac391d2 0xd141a588548c63 0xcfc57d86309717) (w 0xb4c5a7860a971b 0x18c427082410476 0x1cea169c4f90696 0x202430d4b4f95e6))) (q (q (w 0x2e3e09f86408c37 0x11f25c9c4810939 0x5842288b95873a 0x65c2488924972f) (w 0x18bc523855a9733 0x2bd2523c445088e 0x1164465816112c6 0x218631788609737)) (q (w 0x2e760a080cf1561 0xc845cfc16d15e9 0x18bc465855b1432 0x218c50d4ba188a2) (w 0x142448c48638562 0x2e52143c561050e 0x4e45b84ba382d6 0x2e961178a1a96e3)))))) (q (q (q (q (q (w 0x2e9e386837d0e65 0x12440c884931279 0x1a2c09c86a29753 0x1a8a09cc1530df6) (w 0x2a7c0a9c6fb157a 0x2eae3ef811e957b 0x124c40483ed0959 0x17825d6c5710922)) (q (w 0x282423245e181ce 0x2ebe08f85970c06 0x1bea1a9c3531725 0x164a0adc15b1542) (w 0x8c0d94aa1819e 0x1214180892707ee 0x5bc5ca43f78a02 0x2e565ce866e9727))) (q (q (w 0x16525d8c0cf1755 0x22a2425c1331096 0x8fc50d4b95972a 0x18a412e81b69767) (w 0x199459e8640976b 0x2caa0a7c14b029e 0x198430088c10766 0x19f20a7c11d029e)) (q (w 0x2b521d9c6630296 0x53c071812f00ee 0xeca0a7c9d108a2 0x1c6a1d9c68316e2) (w 0x215c4a34601960e 0x13e453184511716 0x11441e388f08cfb 0x21cc5858aa28d07)))) (q (q (q (w 0xa8c1c085849183 0x4cc0b2867b16e6 0x10c41a9851691e3 0x17fc309881509ce) (w 0x16642cd859d03ae 0x3e403883d70f6e 0x29ac10f88f11052 0x1a543af87050eae)) (q (w 0xeb42b289f90e36 0x10cc0998475118e 0x1b34454867d08a2 0x1a0c227834b067e) (w 0xd4e50c844b170e 0x19ea1ebc45110e9 0x1d5c43a83fb1522 0x15944fc875f0e0a))) (q (q (w 0x1b34454867d08a2 0x1a0c227834b067e 0xd4c50c844b170e 0xecc0a789e488eb) (w 0xd4e225835308ea 0x153223ac14b0cdd 0x205451685691596 0x2aec2e785d10efa)) (q (w 0x1b34454821f08ea 0x113c25c834b067e 0x19f434187310e66 0x1a2437c82c9170e) (w 0x28641a987390e6e 0x1ebc16b43538896 0x156424f824d0902 0x18e431985c90c22))))) (q (q (q (q (w 0x1bcc0ce829d0aa2 0x1d7c3ab8a6b0cf6 0xf5c1fd856513f2 0x22a4228856702ce) (w 0xd2c1a9867d0d9a 0x2e1c341844f067e 0x254223aca190896 0xa745d8454d81f2)) (q (w 0x3e40ce867b026a 0x1a543af87570de6 0x22a423a85651052 0x113c19f834b0d9a) (w 0x114450c85670d06 0x11d65c383530896 0x32436180770f79 0x172432b828110ce))) (q (q (w 0xa742a886390b12 0x27441eb83fb0cde 0x67439984b902ce 0x88446740778e62) (w 0x195c32987830702 0x15421ebc7330e1a 0x4d414e80cf0f0a 0x5bc43a83fb0cde)) (q (w 0x1dc350807107ae 0x1b3425c88a9033a 0x1a2439887330dd2 0xcfc23a870d0e6e) (w 0x159c1a2834b069a 0x2e1c33e8683089e 0x112c2288a1906a6 0x19dc14b86ee80ef)))) (q (q (q (w 0x11d622888d086a7 0x67432545598896 0x20b42d885698cb2 0x39446045998592) (w 0x1be2072c44b08a2 0x159438686890b32 0x1943ea45998146 0x19ec32f819d1202)) (q (w 0x1c143ab875b0de6 0x28c07285990e36 0x112c454813302ca 0x16660f4863681cb) (w 0x2a82072c1d701ca 0x19dc35486ef1682 0x39447685988b63 0x14a427084e70a0a))) (q (q (w 0xd2c2ac88610a5a 0xee442d844f10ea 0x18bc5c388ef0d06 0x112c2288077082a) (w 0x76c30f40779432 0x43c44582c104ae 0x134081818081cb 0x270a026c8b91106)) (q (w 0x239a2acc2930192 0x21b423e43e587ca 0x1666228841502da 0xa1a2ffc1030309) (w 0x14a44c684c30602 0x1054523861b0c5e 0xa1e2288445088e 0x142418481af0969)))))))) (q (q (q (q (q (q (q (w 0x5644918900835f 0x1bd438b86e50cd6 0x4142ff46138e1e 0x186e0678b1c8bff) (w 0xf9612e83e5111d 0x25fa31bc45915b1 0x85c4ee46578202 0x1a0e28286be8cfb)) (q (w 0x1e161a5833f0d99 0x26c403a87210a45 0x27d410881a102fe 0x1414078861f0466) (w 0x3c60a38a2a80eb 0x1abc0a3867d1191 0x27e4382874514d6 0x1ef622c86490aca))) (q (q (w 0x1d43de89d513b9 0x14d4463825704c2 0xf1c1e883cd116e 0x2b0c3c28449134a) (w 0x79428286831582 0x29dc1fb47bd8866 0x14042428ba91212 0xa643d647d588a2)) (q (w 0x188c51287a08f5b 0x67414c87ad0b9e 0x1bcc3af8a6b043e 0x15944fc87050eae) (w 0x11d43ea84511152 0x188e03b8a770f7a 0xb6416b886510d1 0x188c0b68b930fab)))) (q (q (q (w 0x11443de8a77131a 0x1d4223ac47500ee 0x235223ac4750aca 0x26344b385e10bfe) (w 0x23745cc8bb514ee 0x1144222847504ba 0x231a23ac7bd00ee 0x1ee22ffc3c7079a)) (q (w 0x195c3578071028e 0xee42978acf16c6 0x674210871b118e 0x1c143ab87450de6) (w 0x13840eb81e90aca 0x11241a5833f09ca 0x13e456080770bfe 0x11d456187bd1152))) (q (q (w 0x28d4038897a8c47 0x1bcc357867b0cce 0x19242b287050e8a 0xf1c1e88535049a) (w 0x188c22c8b8b0892 0x2b0c56087bd1152 0x136442a462388ea 0x43c0b482c10e42)) (q (w 0x19fc29a825710d6 0x2e2c22483c707a2 0x2b0c56080770c46 0x2d8c32b410f88ea) (w 0xafc29784e71186 0x188e0808421118e 0x1bbc37580f10d31 0x51c46440f18dca))))) (q (q (q (q (w 0x1d14357821f14d6 0x15944fc871b0e0a 0x11241a5833f0c46 0x2b0403b84330bfe) (w 0x22a423a810f1586 0x2e7433d41478f7a 0x195e3a286f30d5e 0x1164324856513f2)) (q (w 0x10cc45481470e43 0x51e08784750f7a 0x1c6a416c9e10409 0x195e2b289f90cae) (w 0x22a423a810f0866 0x1ef403b81470c6e 0xbb41778448821f 0x37c21088c0828f))) (q (q (w 0x22e2210c4e503d2 0xcfc210885b89ba 0x17fc2248bb50696 0x22da210cac31582) (w 0x1a8a432c3c707a2 0x2dac3db860d0afa 0x3dc3d480a313c2 0x66c00f8883013e)) (q (w 0xfbc0eb8aa310e6 0x22a45c583fd09ca 0x10842b884591116 0x51c56080770866) (w 0xcfc1a6834b068a 0x21940db88b70892 0x2d1204fc25d1586 0xee404f88710e6a)))) (q (q (q (w 0x97443281b7116e 0x11d45618147021e 0x13cc40e410f8f7a 0x276c4da856102d6) (w 0x13e443684c70f92 0x14b416144218c5e 0xc6404783f103d2 0x2bd45cb812b003a)) (q (w 0x584080899d1736 0x18bc4c6828708a2 0x50c47f4161882a 0x28741ac8b73085e) (w 0x240433d42c386ea 0x17341618af50266 0x16dc3c185870bd2 0x87c0ce8071040e))) (q (q (w 0x1c143ab86f30d5e 0x5842b289f90e36 0x111422888a90842 0x1054317898d050e) (w 0xb0e087868300ee 0x7cc2738a2f0579 0x2e8452f833703f6 0x218c49882d915ea)) (q (w 0x1a0c161816d0b32 0xa1c223844508a2 0x43c20a862f00ee 0x7cc2f0804c83e7) (w 0x114420a862f131a 0x2ada0f9c10f00ee 0x13e431884e5042e 0x602161c33f0696)))))) (q (q (q (q (q (w 0x67437743f191be 0x14a443044758ea6 0xa5c59844c7918e 0x1bcc33d852d82b2) (w 0x27e438d87050e8a 0x22a421988d10aca 0x2b0c2ff84490f0a 0x22a22ccc1f31582)) (q (w 0x294431b88d10cae 0x7cc03b84330b32 0x182c4f78b3e8b33 0x14d4444826101ca) (w 0xf4c1e8867f12ae 0x1e142248941078e 0x2a62072c14703ca 0xf1c1e889571112))) (q (q (w 0x16de12b877a87a7 0x91c2728b271539 0xf841fe834b12ae 0x15c442989410ec6) (w 0x67406787da848f 0x1abc33d8217146a 0x1c143ab87450de6 0xf4c22485650c62)) (q (w 0x1dc07288a9048e 0x15c422c81471582 0x43c0f98ac30b32 0x195e1e88860848f) (w 0x51c56084491282 0x1e1439088a88e6b 0x10cc12387218e6a 0x16640f98ac3021e)))) (q (q (q (w 0x904579860a848f 0x18c427083fd05a6 0x24d2169c34b067e 0x255c59147bd9706) (w 0x11241e383d10cfe 0x90459442d385a6 0xf844e4834b12ae 0x1ef416989410ec6)) (q (w 0x1c840a3c571028e 0x1dc2198599048e 0x91e0f98ac3021e 0x2562169c4f91719) (w 0x18c416984e1152e 0x1e1419f834b09f2 0x39c5aa84e685a7 0x131e46084c712ce))) (q (q (w 0x15cc263885b07c9 0x1e1419f834b1582 0x91c432844905a6 0xf9608781f31586) (w 0x2a5c5418a3d1235 0x15c427084e507fa 0x11241a5833f07ca 0x91c0f9810f10ca)) (q (w 0x194c06789c2821f 0x2dfc0b586a10cde 0x7ce397898d0f92 0x1ccc25c8ba307ad) (w 0x1b5c398819d03e6 0x29dc4c6868307ee 0xa64397807708a2 0x7ce08786e90df2))))) (q (q (q (q (w 0x1b5c39986e71661 0xcfc3c28b8b0c46 0x10cc2ff84490696 0x1be4386872f00ee) (w 0x43c3958ac31582 0x1d60f28074848f 0x1b5c038897b0cdd 0x93412b826100ea)) (q (w 0x11241e383d10a6a 0x1ba4386872f1716 0x2ba21f2cac31582 0x1b5c10b87ad03ca) (w 0x28ac59885850c0a 0xf94399837d0972 0x15c422c86a10dce 0x2b0c3958731048e))) (q (q (w 0x10cc37c829903e6 0x43c39b86e90e1a 0x67425c83d683e7 0x2e4c36b87330e62) (w 0x263434188d111ba 0x1cbc03b845114ee 0xa4c4bd4247821e 0xb5433780710266)) (q (w 0x1d412086d705b2 0x93412b82610c3e 0x11241e383d10a6a 0x1c343978b8b0f7a) (w 0x1d65618ac10dd2 0x212c53f82171191 0x1d439984b9172a 0x91c561872b0e62)))) (q (q (q (w 0x10cc0f986370d42 0x1cdc374870d00ee 0x15643294075821e 0x1cbc50e8a890f62) (w 0x240433741f388a2 0x17340f98af50266 0x87c03882070f06 0x6740b087330d42)) (q (w 0x1a0c39886d70842 0x111420a8287131a 0x1c34397807708a2 0x43c37c80750dd2) (w 0x120425b851082c3 0xb0c270851d0b66 0xcfc1a5834509f2 0x1be4296866e83e7))) (q (q (w 0x91c0f98732848f 0x10cc3c286d7033a 0x11244a083d283e7 0x2b0c395873103e6) (w 0x1ba4386872f02c2 0x202a0b0c075021e 0x175c070819d042e 0x1cc45c986d705b2)) (q (w 0xa1c4c6868302da 0x33c3978451082a 0x1a8437480750cde 0x43c03b81610c6e) (w 0x1e14072873483e7 0x1ccc0a388d081cb 0x1cac07286d7173a 0x1a8433781f31586))))))) (q (q (q (q (q (q (w 0x1ba403a81610c6e 0x43c38680770866 0x1f3443d86c280eb 0x29dc4c689670bc2) (w 0x2b42072c72f08a2 0x168c2c4819b0b5e 0xa7c30684ed126e 0x28ac30482930542)) (q (w 0x1cca0a3c21f1662 0x19bc4e6814705a6 0x1cb421986f9013e 0x2b0c39587390d82) (w 0x11243c286d70e1a 0x1d4432807701ca 0x1e1436b874b021e 0x2194072872b0892))) (q (q (w 0x1d603b810f00ea 0x16e203bc7df1639 0x33c03b409f80ca 0x43e099814e81cb) (w 0x220a0a3c67d05a1 0x17fc05e414f9176 0xa3205ec075118e 0x586582874d12b6)) (q (w 0x7ce33683230d31 0x2222123c0711005 0x1f841ef42878a7e 0xb0e0ce80768543) (w 0x23ca169c01f0371 0x842191c3950a36 0x48a1a2c9f515da 0x29f454543c780c6)))) (q (q (q (w 0x10242ef43d383ca 0x1f1423443d7880e 0xe2c182838687cb 0xa4c10b8974860b) (w 0xfde1678abb059a 0xd6a203c9c908f9 0x18f4482440980e2 0x10ce57c81228843)) (q (w 0x6f44e3444580c2 0x814056803b0032 0x16240918121040e 0x227200cc26b0f36) (w 0x1fe40fd803b89f6 0x6f60e081d8815b 0x17541688019059d 0x3cc054811e8033))) (q (q (w 0x4244c440a98196 0x14140f288408197 0x70602f88a90213 0x93a0ecc37d07c9) (w 0xd82127c53d0b52 0x6ac2ed4361867a 0x11261d688b687cb 0x12d212dc25b11c9)) (q (w 0x14e422444c78a12 0x13b6156828c8893 0xf4a023c0470df5 0x114c22a8a0d125e) (w 0x1446150812487a7 0x15c426483a90a45 0x146e09f867a8753 0x48229ec667105d))))) (q (q (q (q (w 0xcf4479455981ee 0x4fc3ed459989c2 0x256c2af45a9819e 0x16e609f87668b67) (w 0xab42efc19f130d 0x17fe22989ec8bc3 0x12b2311c1e5028d 0x176a318c8e10632)) (q (w 0x12ac18c830b0042 0x18de2b88a008957 0x1bd231ec16f05b5 0x3441ed466796a6) (w 0x12141e9466d880a 0x18f611f863c87a7 0x1dec33ec13f1119 0x292c16a46838f36))) (q (q (w 0x65c352c79d0d4a 0x1c8603881248dcf 0x190c33080d1078d 0x1582321c13302de) (w 0x1ca239ac28f1102 0x188c454476795ba 0x2ae44ce46239036 0x11923bdc4550202)) (q (w 0x13ec29147858872 0x115456b47b18982 0x76c11489dc8f7b 0x1f261578b5a8f8b) (w 0x262a3efc485123d 0x1fe610f87a100e2 0x14dc1e480c10775 0x20be12b881b857e)))) (q (q (q (w 0x83a425c1fb14fd 0x16a2107c21105a6 0xe1423342d3843e 0x7942828146870b) (w 0x16a61cc8522828f 0x216e3508b3b0249 0xb5c432c1c916c9 0x1004234486785b2)) (q (w 0x85442081b890d3 0x7c413685748373 0x2a407981bf0026 0x6fe09180f505a2) (w 0xb320f8c4851345 0x2dec37d41bf837e 0x15d610f8202842b 0x2b32373c2a50dcd))) (q (q (w 0x15c43ce822903b6 0xe8e3da83a283b7 0x278a015c02b014d 0x9c4433479d852e) (w 0x75c3db47b585ae 0xafc15e80f71083 0x12e02583609103 0x2eba1b0c21f1101)) (q (w 0x12e430a48818282 0x186030880a8c2b 0x674038876b1069 0x222e14b82808ed7) (w 0xa8606c82a10449 0x1d7244ec505142d 0x28c41648bb84ba 0x15c440c8598905b)))))) (q (q (q (q (q (w 0xbe40a082469183 0x1cf40a08674848f 0x4fc10a48cf8d4e 0x1cf42118674842b) (w 0x1c8e39886a70e46 0x19ec32f88870e35 0x5ac51d48878eb6 0x296a46ac98d0d9e)) (q (w 0x13ec4eb48e18686 0x239e4a080ea91cb 0x23be3ad821f0e09 0x1cfa186c30d0d45) (w 0x23c650182dd85ba 0x23fe35384450cb1 0x24262b881e91159 0x2cb2271c1e509c5))) (q (q (w 0x62a373c6e7033e 0x2cb440781e911be 0x203e155854913a6 0x240c40781a7108d) (w 0x274c36986e7051a 0xaac45d836f0a92 0x1b143a586b0908f 0x240c14687f111be)) (q (w 0xa2c36986e71176 0x18a412246b19176 0x64436981970922 0x22ec35884970ea2) (w 0x65431487748323 0xaa41528491092e 0x76c55442458322 0x1b6a0edc2a9054a)))) (q (q (q (w 0xaa4152873b0e96 0x1ac60f082bc854b 0x22ec12281db054a 0x25c403a41918322) (w 0x25e433741db8ae2 0x91622b8b490e3a 0xd6a152c9e11015 0x142458d46d38702)) (q (w 0x1c403188a90c96 0xc4c0de46db80be 0xc4e2958290837b 0xf3c409886d0839) (w 0x299456d854b0076 0x3541ee403b89f6 0xdaa3bac401079f 0xdae1c3850306e6))) (q (q (w 0xc3a1b9c41b0ac1 0xa9434e430f87d6 0x4cc3878b6902ce 0xfae0c88a50854b) (w 0x15cc3a585030e1d 0xfae1f588a90322 0x159c15588110d49 0x159a352c3eb0bfe)) (q (w 0xdba3a5c3eb0bfe 0x22fc152436f9176 0x117c45d828d0192 0xaac35288a90bfe) (w 0x66c1f5896502de 0x13e4152c74b06de 0x15cc238819087d7 0x2594155859f07d6))))) (q (q (q (q (w 0xfae152893b06de 0xa341f58545101d 0xdbc49d88bb150a 0xa9615282ab1022) (w 0xaae14688df1689 0x21ca152c2a50e95 0x1aaa1b7c027004a 0x2c2434e401f803e)) (q (w 0xfc61f888b887d7 0x2fc28284a91545 0x1c46f82911106 0x21c430544a984ba) (w 0x7142b984dd12b6 0x151612e8291051a 0xa440e288710011 0xa342998277092e))) (q (q (w 0x53c0bf46a584ba 0xa442b984a90d4a 0x206a254c25d0a8a 0x151645c825d09ba) (w 0x1a9615b84dd150d 0x53c1f880e70a89 0xd82254c5730952 0x9f43d0436180e2)) (q (w 0x132427f852284fb 0x69415680968a8b 0x53e0a783f08d57 0x22a21f8c4951491) (w 0x52c33d44958f42 0x202e28089fe8e97 0x266a3bdc1670ef5 0x1c3f545098a12)))) (q (q (q (w 0x1e7609f879c8fd7 0x272a271c84b09c5 0xaa4389480f8562 0x1c4e1738b108553) (w 0x29721a2c4ff0689 0x504211481188a2 0x132e17384ca8847 0xe8a191c5190645)) (q (w 0x233c39143a385ce 0x941878ade8a33 0x5941b8812f0a0e 0xe4403f836d08b6) (w 0x7942828210804b 0x596177871280ff 0xc8a187c39f0995 0xbac1d14323871e))) (q (q (w 0x2f622880bc86e3 0x8921b5c45306d5 0x15ca1cfc577006a 0x2ac12743a389ba) (w 0x3cc13f82690786 0x101406a829d1066 0x18cc2fc85c90b22 0xffc2a7424f8fca)) (q (w 0xf0e210812284d3 0x15ea210c21715cd 0x5b423c40ab8156 0x6460c885668997) (w 0x141e0c881671051 0x11440b686430d0d 0x22a2321c133136e 0x66c373825b0f46)))))))))) (q (q (q (q (q (w 0xa3414580eb0192 0x97403182a91206 0x1d745b98a6310e2 0x59c09982a506a2) (w 0x11442b8850702de 0x1e92075c1910ace 0x5be09981230c86 0x6464de8a630019)) (q (w 0x3a01fc03f022d 0x22e43ae41178b4e 0x294c0ca886704b7 0x212408b419581d6) (w 0x3ae0758a53032a 0x197a08bc5710321 0x1c403286af02c6 0x3ae42380ea8323))) (q (q (w 0x15c446c81c50625 0xef454a8670832b 0xaa622c8828854b 0x2a32189c83b0211) (w 0x20ec3fd820d097e 0x60c0d681a303ce 0x14cc0d78781098e 0x12141dc83ed076a)) (q (w 0x28320c1c5711126 0x130428441a38626 0x1392106ca23022e 0x120c116852112ba) (w 0x2832189c4f303ba 0x13dc47944839212 0x131e5468210897f 0x2d9c28e45079076)))) (q (q (q (w 0xd0427885990a42 0x159e48489a28a13 0x115c47984f703ee 0xf222d3c57105d6) (w 0x4541d9464384ba 0x22544d646878266 0x33c37446e780e2 0x33c37947138cde)) (q (w 0x1c8e38985650cf6 0xae434388290dce 0x153a343c53d049a 0x10f43a2875f1722) (w 0xe9438988990aca 0x74441485230dce 0xb6416a81330526 0x159c15c86870482))) (q (q (w 0x45c0d188a9049a 0x19242b888f309e6 0x116422b85a70c86 0xbac17381db08a2) (w 0xf5429c896b0792 0x1bca1eac3b50a62 0x1d143af867b1056 0x16ac57289dc8b4f)) (q (w 0x2a7a0f1c1e30ae2 0x6ca2d5c13310d6 0x17742a383ed0306 0x60e12e83d50ae2) (w 0x2464178857116bd 0x2eb41ea85710306 0x16545c282148307 0x33c2a68b1d0d16))))) (q (q (q (q (w 0x1bea10ac6a30ce2 0xa4c14b821705aa 0x160c2da827b040e 0x33c10a859b0b3a) (w 0x1c3c375867100e2 0x2c7210ac6a30e56 0x33c0a0824d0fda 0x3dc02a811884f7)) (q (w 0x153408f89e10d0a 0x2d642e385870f76 0x115c067827b0e1a 0x12d40cd81db08b2) (w 0x7c213dc1410ae2 0x16742da820903ae 0x1a0407b85ee8c87 0x1b6c32189b70242))) (q (q (w 0x50413d86e50dd2 0x66c12e81db08ae 0xb0213dc571096a 0x1540fa85950ab2) (w 0x3dc099812083eb 0x7d60fa81190236 0x7d41de89b70cc1 0x19bc33580710c86)) (q (w 0x31c00281db04f6 0x187c10a826107aa 0x12d40cd8bad0352 0x6bc45485710612) (w 0x1144126825d0306 0x1164414845708b2 0x20e40f081f08307 0x71c40282bf0ae2)))) (q (q (w 0x14dc1f684ad096a 0x2eb422b85710306 0x4cc08983bc8307 0x23cc1f885668227) (w 0x15c40c684d105ca 0x3e44648684835f 0x1edc2d88713100e 0xa9405189e10866)) (q (w 0x2384589805c83eb 0x5cc0fa89af0086 0x7340e981d7096e 0x22a421e82a905aa) (w 0x7342b88a6f1182 0x3a42aa81af022e 0x115c22c84510306 0x87))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,98967590600794),(8,5387097863744825860129),(11,3813882065134531181969828853543102339344777250),(12,71946493676246668789299004826024402958),(13,557140120736047996191108112524),(15,133602944868487),(18,1013423729169129617),(21,62870636635070970534658183),(23,954875282531164297),(24,53198934889708114599313542),(28,55497297287835200326191574136708972610),(29,9187564043225508806832),(31,54407565547911713609867403),(33,338961617621981929676405475554350809333916),(35,8265145753304180457519),(37,14027415695),(38,133602944983174),(48,14508844000472858901004305),(58,133605495595214),(59,195611453197918226425913270294),(60,96218408689799),(63,11812593806),(67,932345738918355079),(72,927837191354318991),(73,117659959279767),(75,12349530278),(78,16108069005),(79,279805883901640785041268457489),(81,1080969473349263407),(84,708186330525489717430808944659),(85,282280554021248159845097685013),(86,1121528813870252205),(87,106114617417873),(89,34457706651298199509360650),(91,8117522254519990460556),(94,69521536658088626178605256),(95,133605830647955),(97,116010826260627),(98,990891434562527379),(101,11946680459),(109,1094475876803010707),(111,1022435325195247754),(112,86871083008033),(114,195611453197918226425913270297),(116,1121530463943147702),(117,1581239),(118,1094506666350182602),(119,68009973429081233077420166),(120,7140002459411691748480985925689398),(125,34456821063449881121734662),(126,8191322730618527391891),(127,999886538987937931),(132,11745435790),(135,8302003194510826807329),(137,66496749943567612698697761),(139,1004415978682286248),(147,7600923336362504347663),(156,1008911880251736097),(163,1441248092388524064),(167,133602944934022),(168,85771571437601),(169,1008911880251244577),(173,123158188392481),(174,8966162581944348033224),(176,8412539550912774209686),(178,75264598469620858474914005),(183,5801326287066791774228020914806798),(184,101167352127657),(188,163830185680906),(191,91819019944070),(192,94018043199622),(193,8966158075596545646772),(194,124804368777350),(195,122105197422654854925770786),(196,255042247670909137507758366745),(197,99515601338502),(200,7121168360166916481039),(202,606664070016778089910758613142),(204,23757471843),(209,1071980969953976489),(215,594281647272495294132558135469),(217,71939609680754869359984774),(218,1035927981531660455),(219,74962440756647601322213550),(220,71939572589095693147291782),(222,297137347494756763937762803746),(223,239478555724302879372056982676053456799775627191435274),(224,11341774863),(236,11843318655411645177888),(237,133605629862103),(239,11611119755),(241,8486506676690600681606),(248,8966158073946136985738),(249,117659959279639),(254,133606166577322),(262,72846304045479586747023535),(263,71939572589096243238879400),(273,18777373889419200718953653516160606242),(274,10551929453568162258958),(290,10552542026684260679694),(291,255044967790932804961032200217),(292,1035914782559445025),(293,1499309),(295,849264348114804446112893894681),(296,9187564047073396924585),(298,12147966099),(300,1099011913835520147),(301,1499306),(305,133053122248874),(308,36574286124867380379582496),(313,1121502421430018193),(318,279794095989347741577211330592),(323,1121529912375287977),(336,26297162157928485549760526),(338,1008893188418838559),(340,14967037982),(341,12349530290),(349,101716973666458),(353,255039526444008785631066185750),(361,34154552728566677006180377),(366,8855446074956477890641),(367,12470512453668838203410),(368,526949196901974034),(369,122408351372412926619615298),(372,136904567423190),(378,3579060206902842753046),(383,7674777890850203615367),(386,616566683526024983688425119951),(390,123155906273310),(391,72845750544066088493457553),(393,1085498365905854637),(397,133606166700233),(401,1085495618469372113),(404,869295894964707473),(407,130857722667147),(409,1884262),(412,13245271208861257801798),(413,37480722217142522764345388),(416,130857051988138),(418,72846377850447738093035690),(425,1080963973643771961),(432,53801368292831764477640735),(437,569521335144991680368236150919),(438,936862535504150670),(439,133604018937991),(440,72543740504141109051113629),(441,9187523509180333392056),(444,1008893188419747873),(450,12987016787981905428497),(451,1026944424327389391),(452,1085492868750647503),(460,1085492868750647441),(463,3189129079498663876464937027514075718768279558),(465,15235530923),(468,9187577559522553233577),(469,1080987070167130256),(473,105563720744993),(478,86871888371745),(481,279803768244540444497489870862),(483,10551893412126692392977),(484,133605831123122),(485,869295894494945425),(487,12617969311017995788313),(489,1094501718145360047),(490,8966135555948604465332),(491,123314123386405014953541657),(492,12618036865563303231567),(498,100617059156103),(501,927828389891940385),(504,130304208887976),(507,96722588789153246367678496),(508,69521425950599287017750671),(510,130855642677421),(515,596759038323855116733842325664),(516,12322785372643577421855),(519,564568668182832008201582010528),(525,1121521666642092236),(527,74961702850856957110714528),(528,1071952929722081295),(529,436899197472727065),(537,14508844018487257410486286),(541,136345952149593),(542,15033663581),(545,85770296369245),(546,14508844018487257410486289),(548,133602944655443),(549,15034196124),(550,12987016787981636993041),(560,12987624833858474352672),(561,132506319167658),(570,8855473083357954695207),(577,124259780903087),(579,16242229475),(580,589331096078066865362450088071),(583,206716307021912),(586,11806699895636045004832),(590,13208413754460270772294),(592,108202698242195238399959087),(596,16309272759),(597,69823841868439532024160431),(599,74962256325246109491724454),(600,7464753750029482054391912708300814),(605,1302667),(607,8855509136350538989740),(611,8855509136348458336398),(613,8302034753247350628509),(615,1117024664621465768),(616,1080992019110232232),(617,1117020816129196200),(618,1117024664621220008),(625,15168037037),(630,1121496924475957398),(631,10551893420373096783898),(634,1071969424813433002),(635,131957301805228),(643,8855509136348458336395),(644,72846562308905467203133620),(645,69520872399639042279432326),(648,26297162157915291007500302),(652,1035951073960116326),(653,68174083268639),(659,8523350641186648252554),(662,279803768724178326555627741209),(669,16643792985),(670,136352328237113),(674,9187564030578574876841),(675,136355885252788),(677,1121528813870317752),(678,10551947467966604615705),(679,36574286124867380446691360),(684,1288114707726852110),(691,124259780903082),(692,8486322008206566809616),(693,37783396393906147640672288),(698,11142342363015744405542),(699,222849155601896803509655912454),(700,11031603344631304355874),(701,282280554021248159845097685010),(702,106394622792125094088638496),(703,15089733908562725388294),(704,15089887040847405711394),(705,3449143),(706,34155991687204313848217632),(707,3514655),(708,3547439),(710,3449113),(711,3514649),(712,3547417),(713,14206428078128464511811598),(714,123155906691105),(715,3383583),(716,1071986468854571214),(719,9187573042176412975271),(720,8966081491310451245194),(721,14647165183078376472610),(722,279794095952418218034696757270),(723,13873068559294687838324),(724,72846562326920965626658961),(725,9150404814658769526817),(726,711649014735487006),(728,22747295570864065900159207174052491719712086163470),(729,1121530462130839722),(730,3481903),(731,16308936731),(732,2398346975798534291481),(733,14315123807345938333762),(734,1896081970556502072),(735,1035908187906162790),(736,3383607),(737,2548015),(740,3547447),(741,71939498851661743459262606),(746,3547457),(747,927820694115704847),(748,98967590600828),(749,11745411214),(750,1117026313418997970),(751,8228076619823022727337),(752,9187482952041386860713),(753,3023183),(755,24181431311140196295327758),(756,3514703),(758,3187027),(760,26599578134303431016497166),(761,3449175),(763,3514711),(766,3383643),(767,15101321294),(768,927827290380312637),(772,279807093454708262015361998880),(773,124806650757288),(776,3383655),(777,4868332964280764831693917704011823),(778,299615645461810701747874029590),(781,86441110935733452277014553),(782,11142297321521979711530),(783,1026919683100868776),(785,11806988099623313473553),(786,1360165705768886314),(787,11437373169657520209951),(788,134156727894199),(790,2515308503280075497729613917339700),(791,16711983320),(792,71939646596776410226499790),(794,36573843403009611417452576),(795,122607963070633),(797,34156139261156903793066016),(798,1013416031379857553),(799,29319698112917294823981078),(803,86441553801710807428620317),(804,14967038030),(811,75264487744115471537578184),(818,80273610948632),(819,9150512907648506642489),(822,12618117929806504124441),(825,100617461948573),(830,10551929459065653248025),(831,133605831188693),(833,15975682056399261786137),(838,810742502202245148),(840,7600927850414807457873),(843,15503966415),(847,132504104444049),(850,614091710547498665150722171048),(853,136901479964807),(856,1458349),(858,819735405792378934),(860,864771402066083904),(862,927821796849270862),(863,15973753047),(865,80273610948698),(866,1008886590141939808),(867,123617277192009961460531234),(869,1022417731398590602),(870,15839346863),(871,1013431975707648145),(873,12322933991431280402446),(878,1080959577744744497),(883,450634052651076351066990960662),(886,7121262966551994310710),(891,8486466157489234174016),(905,100061598179351),(912,10551893420373029634070),(913,12214067223),(915,136354475982937),(922,616564265157791339876579729574),(925,1008905284121591904),(928,554664238849610735929219137632),(932,117656066465881),(933,68174083268637),(934,1026921332368310440),(938,9150620988537844391975),(942,242),(944,864786793550454801),(945,125359158403281),(946,19647258394216945615552526),(947,1753174),(948,132504104575136),(949,255045269985458178479815516191),(950,9150621011627119288416),(951,1117019166458298457),(952,8486047271590759768153),(953,4464580488031405129753),(954,12618009843414642122777),(955,2941215),(956,19647110820264355939139598),(957,1013416029702037639),(958,3449209),(959,299615645461891771489036132384),(960,133606233923782),(961,3383599),(962,12987070831177367224352),(963,299615645461932311582263738393),(964,36574286124865180886564896),(965,1292586425275514912),(966,279803768576604364068803043350),(967,963883576465236046),(968,3481959),(969,100617260703894),(970,74962367014717751138255046),(971,1026940026280878283),(972,255035295166715121084143968278),(973,3547423),(974,2398324453952106733582),(975,1392667),(976,11806425149669892284448),(979,13825171534),(980,1008911880251637793),(981,133602676392070),(982,1042418959786412277015595376678),(983,1117026313418776754),(984,1085494517749383337),(985,596759038582145557614388707462),(986,1026926829926441120),(987,14508844018487257410519054),(988,53798933155966004190502926),(989,10551974489564368805902),(990,15100797085),(991,1044962122311065775),(992,1085491219751624864),(993,3514721),(994,130854837149869),(995,3481935),(996,1121529913448865973),(997,24181431311148993462222862),(998,86322065752154),(999,80273610948732),(1000,1040449725382910154),(1001,1080994216724144288),(1002,74962256122557184735445136),(1003,86871888846983),(1004,2629943),(1005,19647073926779507122053142),(1006,2810167),(1007,136905507004597),(1008,2810143),(1009,26599578080272879938953242),(1010,3383639),(1011,3088727),(1012,1400637078378823694),(1013,1035928531287326867),(1014,1292563332980850710),(1015,2892119),(1016,1458315),(1017,1589797059895279630),(1018,87421577379930),(1019,130853696299174),(1020,279798327561762288056119066655),(1021,133606502359210),(1022,15973753039),(1023,3383631),(1024,2892111),(1025,26599578080260235488075790),(1026,1026919682631073959),(1028,16309330130),(1029,133606233923750),(1030,74962293218737005958398120),(1031,1121528814339891369),(1032,8412728725739174199456),(1034,3481969),(1035,16175128798),(1036,131957301846188),(1038,7084382987553988771984),(1039,1035929631336022183),(1040,1035927975893524519),(1041,1392691),(1042,12416622746),(1043,1693488165703065656),(1044,1294366),(1046,747788326878469900157426458666),(1047,133605831131317),(1048,8892402627796627038377),(1049,13872496542762075086873),(1050,108202661326189092844003375),(1051,12987070831177165439005),(1054,279794095952431733781381193750),(1055,19647258430258388293386262),(1056,51683349887643250088689678),(1057,1008859098928046103),(1058,1085491220020134095),(1062,133606166577325),(1063,8486511180284925698087),(1064,601708380518645410685210747014),(1065,1026942225639629000),(1066,74962293209726508034818248),(1067,1026944424662982860),(1068,136352328261805),(1069,86446092128651533319618574),(1070,75264561580636860640370904),(1071,13872496542762007986201),(1072,9187577558973267247304),(1073,1121515067424448672),(1074,1026922431947088043),(1075,1026926829993549984),(1076,12986944724889504055321),(1077,1116998822675251360),(1078,1085492869623087313),(1079,8191075032088930558091),(1080,16308953261),(1081,133602945056918),(1082,8302034751048058667164),(1083,5030631860934739919246071394730128),(1084,8191327264458147504329),(1085,133602944958603),(1086,1013431975439237276),(1087,29319661219450040407744537),(1088,614047579331280521680648347670),(1089,16308953242),(1090,136354476007629),(1091,72543149884022639846219802),(1092,136905573990569),(1093,11437274089914821189654),(1094,10551929440923711389721),(1095,133605831098551),(1096,8302034753246612430993),(1097,134156727935186),(1099,11806479192865420607517),(1101,8892402629997260972201),(1102,15168258223),(1103,29319698144468883111936022),(1104,16443154602),(1105,29319698112917294823981070),(1106,86871888756769),(1107,9187577558973266985127),(1108,1425454),(1109,13624492171),(1110,130857051701387),(1111,29319698112943136233275424),(1112,1544765462205054998),(1113,13577312604388730871887),(1114,26599578134303431016529945),(1115,134156727763127),(1116,16308953258),(1117,1499315),(1118,133606569435319),(1119,1818831),(1120,8855455091505944445100),(1121,133602676662406),(1122,4612122915974116999197),(1123,69521425955105635693084872),(1125,616567892894588977933727752392),(1126,1121520017039089872),(1127,1035951070201561121),(1128,1974494),(1129,10551929453568162258970),(1130,75264044999740253053100177),(1131,9187550532427432263849),(1133,7896134317234737184967),(1134,1892574),(1137,9187573055923462799541),(1138,1121528813870399654),(1139,616563056342643159948204327046),(1140,1094504467327066318),(1141,1121529911972389045),(1142,1013428677173059743),(1143,1080969472007086127),(1144,1080987069696835665),(1145,1071986468854546636),(1146,1013431976244936864),(1147,11946680477),(1148,1585381974309797920),(1149,113810125070481),(1150,1076448282543308939),(1151,4665345441417391235791046412861462),(1152,96718234826095207838384153),(1154,12322934001327489499150),(1155,34155991763778151293124625),(1156,15168430219),(1157,4464548965583463874585),(1158,8781442908838840983698),(1159,8191322730618527293575),(1160,1843407),(1161,11806353092076122865689),(1162,16443154586),(1163,132504104468625),(1166,9150679562278284198098),(1167,136905506963637),(1168,133606502359242),(1170,1117026313418735794),(1171,1071983720075436198),(1172,927820696397815889),(1173,8523395679932774531207),(1174,11437787536557365993494),(1177,8892357587952868188320),(1178,1417370),(1179,133603012305062),(1180,1099011914909532372),(1182,71939646596776408078729384),(1183,132506319446221),(1184,1121521666105204940),(1185,1121523315976560841),(1186,71939646596776410427867342),(1188,9187564043776204480729),(1189,1121529912375042229),(1190,80273610948733),(1191,1121520016703463627),(1193,67707852749232456777400464),(1194,123159866687693),(1195,136905506832565),(1196,8966153548904489427118),(1197,12416622762),(1198,114912791191690),(1199,9187564047075007463600),(1200,1085490119702847633),(1201,1121530462131069129),(1204,1121529913046376658),(1206,34155991763778153507848224),(1207,515045322516393907422360887311),(1209,1013430876330533009),(1211,11437373169657520111641),(1213,16926990841650492131713038),(1214,596759038582136555363808968904),(1216,12214837302),(1217,24),(1218,11946811546),(1219,8228076619823022727334),(1222,1026944424931295389),(1223,6641625096034969722911),(1224,133605831155925),(1225,12987016787981637378080),(1226,1433754),(1227,133606166700245),(1228,119311374639250),(1230,123705729720462),(1231,16308936874),(1232,8781668105864854454410),(1233,1017936125158047882),(1235,106114483224721),(1236,16308715667),(1237,12214558774),(1238,1490998),(1241,869295894964723857),(1244,4827785482278861670450123736801302),(1245,122056529404058),(1247,824252201505603735),(1248,67707778714526292569571424),(1249,2398328957001978265617),(1250,1896081971361939512),(1254,105559626563617),(1255,8966189603542179037319),(1256,118208238706835),(1260,564568668182818492454092210336),(1263,130853696299181),(1264,927828394320977935),(1266,12885647424),(1267,1572928),(1268,1835104),(1269,810742502202261534),(1270,1687630),(1272,12322888959833724805134),(1273,13577312602188029493265),(1274,1085464278964977830),(1275,16107151472),(1276,1966192),(1277,73451025232216983602512006),(1278,1094505566838505638),(1282,1008893738108371040),(1283,74962293218733703799611560),(1284,136345952141401),(1285,72846562326920966499369136),(1287,10469777501),(1288,10335936651),(1289,122056529404043),(1290,6715263404610951700495),(1292,14832705692),(1293,1121502421899878560),(1294,1026944424327389329),(1295,1071953480082710663),(1296,8892402629994106716329),(1299,1008923428546789520),(1300,16443170997),(1301,12987016787981905813536),(1302,13577348635934797389872),(1303,134705611301043),(1304,1121528814205984944),(1305,819741997962567710),(1307,136902151110825),(1308,8228225256203448934566),(1311,5030631864864080928426838770172072),(1312,7896161342680993431751),(1313,255041945181199821217651351566),(1314,130857051963531),(1318,1080981022584717456),(1319,1071953480082833547),(1320,1818799),(1322,9187347845151808798750),(1323,16175087789),(1324,15503966383),(1328,7600878300365559554063),(1329,15973785806),(1331,1035941172315086919),(1332,7084252339176946802713),(1333,1117019159747502185),(1334,711654511353274393),(1335,1080994767620636842),(1336,1094492919300546707),(1337,100949475365900790123339790),(1338,1117026313418776759),(1340,100617126535337),(1341,136902151102633),(1342,111611840020636),(1343,1441967),(1344,8855473044873370263623),(1345,133603012305031),(1346,8412544060559849742471),(1348,136903225057464),(1350,1080994767620677802),(1351,569517103203394515397063147552),(1352,299615645461891771488432029721),(1353,13208413754460270772262),(1355,1121521114201645228),(1357,98967590600728),(1358,1026919682631098536),(1359,105563720261665),(1360,136187610749469958703415500814),(1361,8966153548354129412230),(1362,8486430115490425069607),(1363,97866333896838),(1365,38219483530618670629929661365341126678),(1366,66498447125093785481150608),(1367,13023757126250176700438),(1368,279803768724178316658479456278),(1369,11437373169657520111647),(1370,106114684543121),(1374,123158188507169),(1375,26296534901072137126412313),(1378,8265069139324829949967),(1379,23878056036510077672480790),(1380,1008911876089978911),(1385,123315045737123898500644930),(1388,122058743996573),(1391,1013428677307007121),(1392,68917073752784907527233681),(1393,1094498968627724434),(1397,1121529912375124149),(1399,80273610948699),(1400,1085468127255675049),(1401,136902151151776),(1402,75264044999740253589995677),(1403,132506990543024),(1405,130855441146029),(1406,4868169530502621550888429625278494),(1407,117654254477401),(1408,136347495702621),(1409,9664700432),(1414,9187564038825448906897),(1415,1121529912039489715),(1418,1094498968694874259),(1419,1024024),(1420,1049461873044013268),(1421,1071952930192629902),(1422,10551893420373096783894),(1423,86441406191725022686732313),(1424,8781474434036165386382),(1426,34154552733070276633559054),(1431,79171347521552),(1432,279803768724178326555694850080),(1433,1360178899841269774),(1434,14966972446),(1435,124806516326534),(1436,8302034753247350628511),(1437,963870381855465495),(1438,123705729622155),(1441,1103507265045233832),(1442,101167352135826),(1443,1008892638596743264),(1445,122601586933790),(1446,1612413468081176614),(1447,75263897281644985362677856),(1448,8412719699296049758367),(1451,1121530463137489065),(1454,1396209346664513558),(1456,74962367014717751138296006),(1462,8966144558197707735208),(1463,85767947296801),(1465,1179664),(1466,86441775126610894857117713),(1467,1876093),(1468,97867139350674),(1470,4827785482278861670450123669446678),(1472,1117005963795832910),(1474,106114483200145),(1476,106114483216529),(1479,648554082684100624),(1480,136347764138073),(1487,75264044999740253590266013),(1490,1121502421832769696),(1491,1080977166776877137),(1493,16926990787607296603275286),(1497,1121502421430042769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546772,get4 s2546772 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546772 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1760998a1b153d 0x4cc02e8a1b02a5 0x54e2b2874480bb 0x181c3ff88150961) (w 0x19242b88a2b0c06 0x11444f4805d0b62 0x27447941f588b2 0x17c4f080a100ae)) (q (w 0x1edc214871280af 0x2765978221088a 0x1f2c389843911dd 0xdf404e82730786) (w 0x4842138820813b 0x18ac2c4879b0412 0xcb427084eb1166 0x7d41868649013a))) (q (q (w 0x1744f480570b62 0x75c0e981cd0086 0x6bc53788c1022e 0x60c22b85711152) (w 0x155425b845908a2 0x774107404381d2 0x120a050c11700af 0x15c405041af88ae)) (q (w 0x10e0d780428143 0x15c41a7834309c1 0x15c44328a8c83a7 0x27421286f883eb) (w 0x27a4186843d0ff2 0x2cc44f3409d93f2 0x27a432489f9013a 0x1744b7845908a2)))) (q (q (q (w 0xa4c0e781f50562 0x2304531845108b2 0x12fc0e98a6f03ae 0x2762b88457031a) (w 0x18342c4802b1059 0x17416a817308ca 0xa42c486248057 0x85c0e181cb0c1a)) (q (w 0x10f4015811308ca 0x230c15c80c70232 0xfa41f3853704c2 0x2742b083fb07c2) (w 0x12fc0eb81d313d2 0x15c40c68a6f1182 0x11441ea81db08ae 0xae22c81af1152))) (q (q (w 0x192448288011455 0x115c0f0811680bb 0x10c015809d8ace 0x1594389402b88ae) (w 0x27e432485a71562 0x10f42be86050efa 0x16ac0e988290232 0xae406389e9097e)) (q (w 0x120c4d188a903c2 0x24942ee83b91212 0x116422b85710056 0xae22883d503b6) (w 0x6dc0f086ab1539 0x97431489a30302 0x115c2b88a631212 0xac58a818307aa))))) (q (q (q (q (w 0x141c4d1402b835e 0x10bc38940438ae2 0x1c4558812100ba 0x18343cd89f90c92) (w 0x10f415483bd0afa 0x97415c811913d2 0x11440ed845908ae 0x12fc44481d31152)) (q (w 0x14cc2b88a6f022e 0xf5422b80c707c2 0x14e40d785310772 0x63404e402b8056) (w 0x151a015c4570056 0x2c5431481810d56 0xaa4557846680bb 0x19240648aad087a))) (q (q (w 0x2440ba83750052 0xc3c195881f153e 0xb4181856113d2 0x31c40782f11282) (w 0x11440c181db000e 0x268c02e84591152 0x13cc08b84c907aa 0x15c4531850911e6)) (q (w 0x2a8204ec4570056 0x19940ce80710282 0x1b142df86bd0b5a 0x98429b41138d6a) (w 0x162459941198772 0x2444f0860d0052 0x27a418785ab08c2 0xb418183e107de)))) (q (q (q (w 0x44c04e82f10bba 0x268c0eb805d0232 0x13cc08b818307aa 0x15c4531850911e6) (w 0xac454845108ae 0x22b40f4802d88b2 0x45c0d1802d0ae2 0x298c28488f309e6)) (q (w 0xae2b8802b08ae 0xb6003800b0119 0xb7202ec0f90d01 0x23616a82390d22) (w 0xb204ec26701f5 0x8cc10883450b52 0x1c4c504863e81f7 0x19a4093897a8227))) (q (q (w 0x1e1c38041198dc2 0x1bd437f87030cd2 0x16ac56441738df6 0x78a0c1c5ab0d46) (w 0x1ab2085c10b0fae 0x5d408d41af95fa 0xcdc1758175818e 0x7e457d81df0397)) (q (w 0x277c3e2810b0456 0x182c22884570ae2 0xac0ed845904c2 0x165c27741cf84ba) (w 0x5cc16885cd0c92 0x114441484570a7a 0x179c324417388b2 0x5cc0468b8513c2)))))) (q (q (q (q (q (w 0x31c08d81331052 0x29f417282eb10aa 0xcb4027895d066e 0x85c0fd81f915f6) (w 0x3dc22c84570ae2 0x27e2046c4510582 0x5cc08c81d3843e 0x14f422c84571052)) (q (w 0x23416a8183140e 0x15c40e788a9056a 0x934305849108a2 0xac22c825d04c2) (w 0x121416080f703b6 0x13c0e5408d8056 0x7e42428afb0216 0x15c44ef87c50456))) (q (q (w 0x984305845108ae 0x76c015845904ba 0x25840ba410b8582 0xcf4268834314fa) (w 0x2504208841709ea 0x15c4159855f0aba 0x257208cc45108b2 0x7fc29084e50082)) (q (w 0xa2020c23b09e6 0x24401983e907ce 0x6141728b8510c2 0x115c027833714fa) (w 0x20a2019c2c108b2 0xfd406486490dce 0x21841498133063a 0x250416a82d90ab6)))) (q (q (q (w 0x10401983fd15f6 0x15c424281b50232 0x934305849108ae 0xb0412e82610a5e) (w 0x14ac08588a9011a 0x78422c81db0056 0x182c358802b0c16 0x2e142ca40338056)) (q (w 0x13e3ce86708083 0x29fa046c5710fed 0xd12048c0330462 0x15c457b852309b2) (w 0x46620882868217 0x89c0b9c79d0cf5 0x1c6c3ad865f00c6 0x5d622b80910aca))) (q (q (w 0x18c113879d0cdd 0x5d438687330ca6 0xaa422b89e7135a 0x72449b41758122) (w 0x5d40c1c19f14f2 0x136451041758066 0x15c40cf8af1130e 0x7944fa419f8466)) (q (w 0x3243f48282836b 0x2614126852f07ea 0x243402f831f135a 0x13c407d8211074a) (w 0x147c3d9882909b2 0x6d40cd81c70342 0x11643d484910ae2 0x8cc0cf810b144e))))) (q (q (q (q (w 0xac242803302ea 0x246228809108ae 0x18342ea862316e5 0x10ec45140fb88c2) (w 0x1c43cf810b8226 0x116455e88a90c92 0x44e22c882908a2 0x1bac338884f01c9)) (q (w 0x136408980e58e1e 0x115c2b8851f1052 0x121422c8abd1152 0x1d520bac4510a7a) (w 0x166c05882e1138a 0x2c7437385930432 0x1c408580710866 0x44c0eb89ed0e46))) (q (q (w 0x115c41489e701ca 0x14f422c8abd1152 0x6ec0ba84b708a2 0x24401584850066) (w 0x71c0e889368163 0x15c445e851e8217 0xac01980b10216 0x72424289588163)) (q (w 0x279c39187788217 0x42c29e8abd1052 0x2c410b824313c2 0x1144015803308ae) (w 0x2c622c80911152 0x1e5c07b884109c9 0x2504278851d057e 0x15742b089e10a56)))) (q (q (q (w 0x15c410b81c90486 0xac248845908ae 0x42e01981190992 0xfd406489c316e5) (w 0xbc444483190a52 0xa4c1cc84f11282 0x42c4af85230a3e 0x12442b8882913ce)) (q (w 0x24455e88a90056 0x464264845908a2 0xaa058c0b10066 0x73428e410b917a) (w 0x1b9a089c5710a42 0x114455e86491046 0x1164414853d08b2 0x22a426488290e46))) (q (q (w 0xac26c84590122 0x2c41ba81130216 0x3ec32641198066 0x14f441480e506fe) (w 0x25042b040fb957a 0x724121864901f6 0x13c408581190a46 0x15c405883750226)) (q (w 0x1214019849108ae 0x114404888a90056 0x87c4fb40b188b2 0x182207dc9e711de) (w 0x42e4fb863b0ade 0x1baa089c1730de5 0x1e7458b404f809e 0x6430680f08233))))))) (q (q (q (q (q (q (w 0x1ba437186b30872 0x13c085848d0232 0x20a44f380fb0226 0xdf44fc4019957a) (w 0x1cfc10f804e81e3 0x6407886a30df6 0x116422884570c92 0x13e56286a28033)) (q (w 0x6441480710c91 0x2e04548401988b2 0x1c5438b866b0e32 0x24400c88a881e3) (w 0x229c51c40198162 0xfa42cf40919112 0x24429584ed0516 0xcc0c6802b152e))) (q (q (w 0x13dc197887a8123 0x37c29a854705d6 0xcc0c6857107de 0x121405880190122) (w 0x6401987930056 0x1c6a00cc01904ba 0x1c438b40918872 0x70409140b18d52)) (q (w 0x1c8c557846881bf 0x22a407289ed0a76 0x148c26c837513ea 0xa4c0e281d11136) (w 0x115c16c82d50266 0x203c242824108a2 0x3ac2b8802b0066 0xb52072c2a90032)))) (q (q (q (w 0x3ee1588561039a 0x8bc03f805f0f75 0x1e3430688a90f36 0x1ba407d83fb08d2) (w 0x19bc0a080eb0e26 0x44e14e87868217 0x19bc0a0810b0e6e 0x1ba43988733174e)) (q (w 0x22a2085c0eb0e1a 0xfec3c6811994f6 0x504089875f01f6 0x19ec38d8757019e) (w 0x42c2b286f30eb6 0x6407580e508ae 0xaa401584850066 0x27a200cc45113d2))) (q (q (w 0x15043af402b88a2 0x2bac1f089568067 0x22a207dc01901cb 0x7945d58757033a) (w 0x14cc15e80f7090a 0xa740678257057e 0x1bcc33d86af0282 0x6422c80fb0ebe)) (q (w 0x5a421e40fb8056 0xa743c4854f1252 0xb5c099867b1722 0x150413b80330de6) (w 0x114422b80fb0a72 0x1cda019c02b0032 0x16dc44040fb8aca 0x22a43c687328217))))) (q (q (q (q (w 0x10f40b480af122e 0x33c20585650216 0x260407d8b170282 0x19bc5ba86528217) (w 0x18343cd85650dd2 0x27b4085859508c2 0x114422b80e51052 0x1164019802b0032)) (q (w 0x641dc82588067 0xafc038855881cb 0x17543cd81471152 0x95c23289e70c1a) (w 0xac00c86490a76 0x14f415484590272 0xae228843d0066 0x1504072825716f1))) (q (q (w 0xae22c80190056 0xccc0ce89ab1041 0x8240cd89cf01cb 0x1c4090859d0b6a) (w 0x62c4548abd1052 0x3dc08181d703ca 0x19243f882bf057a 0xcc00c84510ae2)) (q (w 0x6412b802b08b2 0xce048870c8057 0x20a43dc807113d9 0x1340eb81ab1152) (w 0x64c0c7845702c2 0x11440758abd032e 0xfbc148819b08b2 0x2de400c802b04a6)))) (q (q (q (w 0xac00c82530772 0x29c45a2404d88b2 0x94c026853504ee 0x13a200cc0190056) (w 0x2b7a015c4e107e2 0x21f41c8802513b2 0x35433a402588b6 0x2461d583ba809b)) (q (w 0x25f2085ca810e2d 0x1bd2089c3cd0ec6 0x195a09cc70106fa 0xe045214161879a) (w 0x121446b802a82d3 0x5d6119854482e7 0x1d4a015c91f0055 0x1c620cbc7171486))) (q (q (w 0x14541be8715145a 0x264c3f783d8833f 0x11a41bd8ad28343 0x8cc2ef41b588ca) (w 0x2bd41ce88d48383 0xaf412b875c8397 0x28741d08370839f 0x1b3c40888570722)) (q (w 0x13ec089885c83b7 0x278452141e3897a 0x290c32741f58442 0x290a0fcc64b0cb2) (w 0x1d720ffc0650442 0x51c24a421580ea 0x37a113c6690cee 0x101445a40df963e)))))) (q (q (q (q (q (w 0x90e292875c8477 0x1cc439b82f90939 0x966075886a84a7 0x6560d38195051d) (w 0x98633782970df1 0x99e37c81430ca5 0x36459d805d0241 0x1760388767163a)) (q (w 0x4861ae842b0541 0x17cc1ef842d0249 0x9ee2f585e50f36 0xa1e15e852b0acd) (w 0x1bd2150c0eb10b1 0x6442842a987d6 0x95c43342dd800e 0x2fa12bc2bf0582))) (q (q (w 0x6440b40bf890a 0xc0e0a5868a85c3 0x11a186c50113f9 0x40bc430f88aa) (w 0xc7e21785108003 0x1d72197c7ab1309 0xe040fa43438032 0x193438086ff0dc2)) (q (w 0x1a9c521869883eb 0xbc21a2c1430702 0x2af21a7c9970636 0xdc60758133010e) (w 0xdee1c8816b11e9 0xe460758453008d 0xe441ccc4a90eb9 0x2241f243919152)))) (q (q (q (w 0x3ac35c8391074b 0x1d5c164868e8723 0x134c19287c08757 0x21c3d44325899e) (w 0x1952043c0eb0266 0x194c32286410846 0x7443a643c38ca2 0x2164249828f0522)) (q (w 0x1d721e6c0eb051e 0x6c4183830d861a 0xa9c125800887ab 0x20121ecc6ab012e) (w 0x1aac54182a710e2 0xba41ecc3d90eba 0xf0c22281ae85d3 0x136428f86dd11fe))) (q (q (w 0x22e439388a903ae 0x15c415b87930192 0x2074003825d15c6 0x2a0c07582e910b2) (w 0x147c048836c835f 0x28a426c84df116e 0x2b8c40e81af12b6 0x2a0c12e836f10b2)) (q (w 0xba42b880eb003e 0x114c04383a507aa 0x1c1c8839908b6 0x135c17f4087800a) (w 0x134c267880d071a 0x21640e8881d15c6 0x7c541825d010e 0xe941ea82e90eba))))) (q (q (q (q (w 0x3ac1cc857108a6 0x137c45c401f800e 0x21e1b7807b06da 0x2463a1877f0e7d) (w 0x1aa439284230e65 0x18342ea87a1044e 0xe4c28c809108d2 0xdc4393808706ea)) (q (w 0x116c229829315c6 0x3ac2548a8304ba 0x7c00280070722 0x4fc35640879152) (w 0x21c3ae40918cf2 0x6ac03c408787aa 0x1d7200fc01f010e 0xf6400f40799506))) (q (q (w 0x21e314875c803f 0x7e00f8491092e 0x7e00f8457117d 0x220a0d7c21f12d9) (w 0x9744478ae30182 0xba60f282bc844f 0x121412e80b90fd6 0x1ab205cc019044e)) (q (w 0x220a17fc7370846 0x89c59b84a90172 0x7c254825d0032 0x20c28540b98eba) (w 0x7643d04083800a 0xdb62718a6e83b3 0xdbe1ba88cd11e1 0xdc6402860b11c9)))) (q (q (q (w 0xe3626488310ac1 0x1fa1c8c879118d 0x116407e439380be 0x131c4cf848681fb) (w 0x141403f82370b96 0x178c4f9423783ca 0x21d41e8855a874b 0x1dcc3a143c388f2)) (q (w 0xa0a1e8c6eb0ce2 0x5ac0ed43d58fb2 0x246048870283b7 0xdb60f2850506d9) (w 0xf6622a81671375 0xe121f0c3ff106d 0x106a1c2c2210fe6 0x219a1f2c4791122))) (q (q (w 0x101c23d43e795e6 0xbe41ff83dc87d3 0x8c00e85da87d7 0xfb614e8280803b) (w 0x22821e7c405079d 0x1e6c06f43ef83ca 0xff629f8a1c87eb 0x3ac36a81e504b5)) (q (w 0xf1e09e83c687ff 0x27ea1d2c3a50da5 0x3ac18744078a02 0xfe01f812c861f) (w 0x2a6a08fc39f023d 0xe7e1398b8515e6 0x1c3a208c5f70ee9 0x1bac32a873f03fe)))))))) (q (q (q (q (q (q (q (w 0x105e47886d90e7a 0x2d72212c0eb0fa9 0x164c2cd81d70b06 0xf42213c19d0246) (w 0x213c39e873f0972 0x108c37443d18e86 0x10be42186ea8853 0x227a214c4290d31)) (q (w 0x1d721bfc2f906fe 0x1940cb44399016 0x65e1a886ef0cb6 0x18bc05e807503c5) (w 0x2f6067898280eb 0x78e22c83f90261 0x1d721a8c4971685 0x121454643f98a6e))) (q (q (w 0x111624284d08877 0x29ca22bc8e90eb9 0x182c1b6446180c6 0x3bc00e812e8907) (w 0xabc43e88770116 0x8a411a82d70906 0x760758455045e 0xaf41d187af0eb9)) (q (w 0x115416b82af04e2 0x3be5bb87508117 0x72415a82bd07ce 0x81a11ac08b01d6) (w 0x17142da88dd01ca 0x85c4d680d504fe 0x28521f3c0eb0526 0x120e07586e50dda)))) (q (q (q (w 0xf742eb856514cd 0xf0c30f83fb134e 0x237458784d11012 0x120c13f85c70bee) (w 0xf9c02f812f0192 0x74454876704c6 0x3ac0e482b50526 0x8d4126845510fa)) (q (w 0xf6200ec10d0116 0x7611a801d0572 0x22e38685d702d1 0xb5a086c38103fd) (w 0xbbc227401d803a 0x4be012897305da 0x1d7207dc0fb0ebd 0x238c1b8416985ba))) (q (q (w 0x159434441ff815a 0x279c2dc866e846b 0x22a2131c8290dd2 0x165c126805d130a) (w 0x98444b85cd107e 0x1ba459d826301ee 0x279c1d982c90aca 0x98e11a80191052)) (q (w 0x17ec14c82970819 0x22a40018311028e 0x1c4034806f06ae 0x48421583b1075e) (w 0x17cc3e385cd07be 0x1f8c2cd859d0b2e 0x299c07c80d90c8e 0x1c2434a87390de6))))) (q (q (q (q (w 0x279c1d982630da2 0x1d9c414845308be 0x16e433540038032 0x1c3434286e501f2) (w 0x114c4f380030c02 0x79445c40039052 0x53c55140698006 0xc44187d700d2)) (q (w 0x121400c82268007 0x77402140698006 0x298c5b084be8087 0x2db207cc4850ae2) (w 0x644178a570982 0x74c1024121890a 0x7c42ce81d70b6a 0x17fc484807100ba))) (q (q (w 0xf4c45484850032 0x70c3d8405d88a6 0x4845b6880b0c62 0x64417805d14ae) (w 0x12142b8845314c6 0xecc414800300d2 0x2c642ae400393ce 0x50452a82d68033)) (q (w 0xef42ca8041073e 0x218202ec45f0266 0x18bc2b8817307fa 0x21b2034c39d0742) (w 0x2c920a7c46f0c5e 0x65c1a2817381ca 0x278405181f503f2 0x114c2ff80a11152)))) (q (q (q (w 0x28e228876708aa 0x2224430843b0061 0xbc400280510a7e 0x1a44ae804b008a) (w 0x15c41d0839d072e 0x11bc317847308a6 0x21c43b482b28063 0xc42398453149a)) (q (w 0x18bc228888916da 0x21b4222404588de 0x222419080451272 0x11bc31784510ab6) (w 0x114c0f08286808b 0x16c00580c68097 0xc05b8349155a 0x14fc0258b6d10c6))) (q (q (w 0x11b422a8451008a 0xc4237862f08e6 0xa40c240318eba 0x14c04c809b0182) (w 0x46c08a84a7094a 0x115400185330a6a 0x21843ae847308da 0x9d413882af0742)) (q (w 0x115422882a70126 0xc413b855b0642 0xc3ae402988de 0xe9c1a4811b008b) (w 0xabc239846d08a6 0x156c190845504ea 0xa4237803104ee 0xe54556804480b7)))))) (q (q (q (q (q (w 0xabc13a802900b6 0x11b422a80310326 0x14fc3ae402988e6 0x11bc2af814f0063) (w 0x11cc16b405b8052 0x1541d340698052 0x114c5b680b700b2 0x18bc239846d08a2)) (q (w 0x14fc2a0805b1512 0xc23780290abe 0x15622a875d00d2 0xbe403187610749) (w 0x27e41998b730d9a 0x11541d3833d1052 0x17fc25b8a8908a6 0x63440c84c500d2))) (q (q (w 0x158402a876700b6 0x156228846f0052 0x1d7429f862f1439 0x15423780290abe) (w 0x1565c786448053 0x1540aa81430cc5 0x1214191815c80ab 0x1a606c89aa80b7)) (q (w 0x24e17c89f104f6 0xe6c3ae805b0665 0x2dcc031809300b7 0x114c1ba84510ece) (w 0x26e13d835a8133 0x1d74199884d01f1 0x24244ae40c188a6 0x1d7419980c1090a)))) (q (q (q (w 0x24c229809b05e6 0x1d9c0148b7300c6 0x1a404c837508a2 0x2ca034c4510ece) (w 0x8941ef803d026e 0x17943cd85f310b6 0xbe44f883bf0bd6 0x1d9c1ba805b10da)) (q (w 0x2cec374872f00c6 0x1cc201ec7390ac6 0x1b3449088a9021a 0x213414c80a280b7) (w 0x7ec37c8193031a 0x1ccc02d87d31032 0x1154229832d007a 0x1d7439b876706ea))) (q (q (w 0x11445b980690dd2 0x99a01ec4730052 0x216c11280f704ae 0xf41ac85eb0f36) (w 0x1a439786e90eba 0x11cc1ba845500c6 0x20a45b984510ece 0xf622989ed08aa)) (q (w 0x18e4336844910bd 0x1d7412e86830bf2 0x1bd4335805b8546 0x115434e870b0e32) (w 0x3ac014845108a6 0x3ac4f34069807a 0x1efc25584b28127 0x11442298571079a))))) (q (q (q (q (w 0x26601e81ad0052 0x194432e805b0c81 0x299c04d40a388a2 0x89c39480d1090a) (w 0x18c3ae85651306 0xf403480930146 0x114c22883750052 0x287c01686c28137)) (q (w 0x6b404c8a4f0426 0xbe445482170e62 0x34440189c30ef2 0x19bc20282a300c6) (w 0x26c38e87370ca6 0x114c2b8809300aa 0xf4014845508a2 0x1154414402d80d2))) (q (q (w 0x268a016c02d007b 0x1f4c0fb800303be 0x11542b885991182 0xb41d0847308a6) (w 0x11443b340038eba 0x1a6129871c80c7 0x1ca43af8a670939 0x1a619980690aca)) (q (w 0x17c10b807f1151 0x299c4f885170812 0xe203fc72914d6 0x5c25c83390806) (w 0x1cb438386c105f2 0x1fc2b2871d0e6e 0x18442f485f70c42 0x121419980690c2e)))) (q (q (q (w 0x12043ae89f90a4a 0xc2488a1d077e 0xb41d085ff007a 0x114422983750052) (w 0x24742a188928007 0x3c11c85d6802f 0x15a40328aa48053 0xe63fd875c805b)) (q (w 0x197c11c80651605 0xa201ec23900ca 0xf40c681930f4e 0xf62a0875c8053) (w 0x1d7203fc5330eb9 0x14d43ae40938a62 0x26e242875c8133 0x1d72051c7ab0eb9))) (q (q (w 0x14a43ae40b38a56 0x31e1da875c8183 0x1d7207cc3b70eb9 0x97c3ae41158772) (w 0x4de2cf875c8237 0x1d720a1c5dd0eb9 0x23ac3ae414f90e6 0x65e48e875c830b)) (q (w 0x1d720d6c7810eb9 0x19fc3ae40db81b6 0x7761e4875c83a7 0x1d720efc9210eb9) (w 0x252c3ae41f19272 0x7de3ca875c83eb 0x1d720fdc9910eb9 0x3b43ae40e981d2))))))) (q (q (q (q (q (q (w 0x84e48f875c81db 0x1d72129c9a90eb9 0x29d43ae425d8636 0x98e492875c84bf) (w 0x1d720aec15d0eb9 0x255c3ae426792b2 0xa66571875c850f 0x1d720fec1fd0eb9)) (q (w 0x21343ae42af8b42 0x5960b2875c856b 0x1d7215cc7ad0eb9 0x2db43ae42dd961e) (w 0xbbe575875c85db 0x1d72188c82f0eb9 0x1f243ae431b87a6 0xc8e441875c8643))) (q (q (w 0x1d72196c6a50eb9 0x95c3ae433992d2 0x6560ca875c84af 0x1d720c1c1830eb9) (w 0xb843ae402b8056 0x2fe05f875c85c3 0x1d721a2c34f0eb9 0x89c3ae432f865e)) (q (w 0xd26203875c844f 0x1d720ffc1ff0eb9 0x12c3ae41218242 0x5e00b875c8097) (w 0x18721a7c7df0eb9 0x11642b9435783de 0x85423c43598a0a 0xd6e22c8167082a)))) (q (q (q (w 0x1404081e70371 0x6f428940058a0a 0x5644c140818a2a 0x6f648787408373) (w 0x1e2a0f3c37d115d 0x2b821b8cb1f0802 0x103c265438182d6 0xe2c408439582da)) (q (w 0x5b41ca898d088e 0xe2e1b6893c82db 0x1a8a059c0b30579 0x32152c2a5077a) (w 0xb6416b81c904ea 0x3fc48786b8801b 0x270207fc45901fa 0x564181427581ba))) (q (q (w 0xc0c53486fa8607 0x116448743039306 0xe5e3c7870e872b 0xea023c04707fd) (w 0x7bc0bc403b847a 0x8f63f3855082f3 0x18212bc0ef04ad 0x1ccc41081450442)) (q (w 0x19ea030c6a10ca6 0x1bcc3ab87050f32 0x76a1cdc8ef028b 0x3bc28441db81de) (w 0x3bc178439d927e 0xe1e077838685e3 0x232a1cfc0ef10ad 0x3bc20d43a581de))))) (q (q (q (q (w 0x65e0778196875f 0x24ca004c0ef0011 0x3bc4a443b181de 0x7de07781f6876b) (w 0x28721dbc0ef0c3d 0x3bc1c443b981de 0xef607788528713 0x2a121dfc0ef1415)) (q (w 0x3bc54e43c381de 0xf360778b508793 0x26321e9c0ef10a9 0x3bc17643d981de) (w 0xf9e0778b9e85db 0xdaa1fec0ef11cd 0x3bc089436b81de 0x9607780248227))) (q (q (w 0x72a1b9c0ef06e5 0x3bc1a241cb81de 0x8de0778236868b 0xf921ffc0ef0f69) (w 0x3bc09043e581de 0xc1607783048243 0x7fa00bc0ef002d 0x3bc1c041ff81de)) (q (w 0x5b6077816c8703 0xfb2006c0ef0019 0xf0c04b40ef81aa 0x1c1a0c9c193054e) (w 0xbc21f6c7090aca 0xd0c46e44038062 0xb442108122880f 0x2942204c5d50f36)))) (q (q (q (w 0x1aac1e4440d8686 0x12c1a841938326 0xb9c09081f686a3 0xd0c14c835103e2) (w 0x71c04d85010ae6 0x7de003830d035a 0xcfc23b83510531 0x154c178833d129e)) (q (w 0x3a4261802b0062 0x71c04d850103ee 0xc340d88007035a 0x26c52c81b2800f) (w 0x6cc18d80070a02 0x1e003809b0a02 0x1c04d8343044d 0xdcc0cb400791ba))) (q (q (w 0xd041788927050a 0xe2a015c09b0a02 0xac0cb88d703fe 0xcdc00582990776) (w 0xbf418c831d0602 0xd041a281fd05e2 0xae003809b0a02 0xce4018808705b9)) (q (w 0x21e04d802b03ba 0x9c0bf833502b9 0x13dc0c684af09aa 0x236a013c09b0a02) (w 0x3e40638027108a 0xd041a281fd0072 0x74c17380070a02 0x31e043809b0056)))))) (q (q (q (q (q (w 0x211424482e10615 0xd041a2803908c6 0x74c17380070a02 0x31c00b809b0056) (w 0xa241c540f9810e 0xd0c1f984af09aa 0x3e427b8027031a 0xd041a281fd0072)) (q (w 0x77417380070a02 0x31c043809b0056 0x8440c68a3e804f 0xd9c42284f7151a) (w 0x9c005811b066e 0xd041a281fd0072 0x77417380070a02 0x21c04d802b03a6))) (q (q (w 0xae1c38598804f 0xbc2043c3e31481 0x572063c2fd0662 0x24c0cb88cd0aa6) (w 0x21e003809b010e 0x11dc176804b03e1 0x140410988d7119a 0x62a049c0870136)) (q (w 0x29041318309022a 0xb9404981970a4e 0xac06388f308ae 0x144003809b0a02) (w 0x11da015c02703be 0x74c479845306be 0x77c01582eb03f6 0xae003809b0a02)))) (q (q (q (w 0x11dc1a1812102b9 0xbac076884505ce 0x74c013802b09b6 0x15ca028c09b03f6) (w 0x14628080510006 0x65c520834308ed 0xd2c1a380870126 0x144015800705e2)) (q (w 0x82c113893c810f 0xc0407683bf0386 0x14041728927063a 0xac26d80070136) (w 0x21a003c051004e 0x1e28080070ffa 0x76a013c3b91199 0xcc309402b88a2))) (q (q (w 0x14635580088067 0x4140818aef0f99 0x24e1a1845c810f 0x2e404983a3044d) (w 0x6941968572818f 0x31c073c0e70522 0x1e445d80b90126 0x3ac0f081810326)) (q (w 0x22ec1a180e6818f 0x3ac0f0819300f2 0x494068876680f3 0x1c403486190f36) (w 0x262034c5ff13f2 0xf4c17383bb036e 0xc414898300d2 0x120426c84dd0ae6))))) (q (q (q (q (w 0x31c0038079044e 0x64c45d80b901ee 0x79445481e10302 0x404082810304b6) (w 0x19ac33e870a80d3 0x4fc14b807680f3 0x7841e18180818f 0x64416d40e783d2)) (q (w 0x67430e8209042e 0x38c06e87ce81db 0x15e0c6805681bb 0x1fd406d80e7137d) (w 0x1441568097051a 0x1460c6818f1176 0x22a402883610d41 0x22ec0c186f90e1a))) (q (q (w 0xfe2028c0eb0172 0x180c1d68611169a 0xbe439589930342 0x1c743508b4b08aa) (w 0xfd433740e78686 0x1c7417c83dd0bf2 0x1b404e40f987f6 0x8941418ab300ce)) (q (w 0x26143cd85c91152 0x1f8c1ee80f70bf2 0xd404e410387da 0x234c11282831566) (w 0x2761f6879b0b92 0x143c05a83d5059d 0x1be42f6849f05be 0xfe41e585bb0902)))) (q (q (q (w 0xe0c5b9843f0ade 0x113423283ad0d12 0x18641ed883708d2 0xbec04e85f90c1a) (w 0x17fc395810305ee 0x1cb40738b3b01f2 0x1ce40cd83430e3a 0x1ba40e3856107f6)) (q (w 0x2d61f681c500a2 0xb5437c826104f9 0x934517836d1152 0x66c2868731016a) (w 0x1ba40e3855d0386 0x107205ac1c500a2 0xc405a800704ba 0x71c0e285610aba))) (q (q (w 0x131421c40b58686 0x18422d808a81cf 0x1f6c4f3823f0ca6 0xc9c06a81d5042e) (w 0x22a420e88210cde 0x1ba4398850d0e3a 0x2cc1b640618e56 0x14341a1806103ca)) (q (w 0x1a8405e80f880c3 0x22e37484550bfe 0x1574045803100c1 0x39c398834300a2) (w 0x20842d24061816a 0x18dc454808b8dd2 0x1be4374866f01aa 0x1582059c2b1055a))))))))) (q (q (q (q (q (q (q (q (w 0x2d407380b300c2 0x892030c3430e3a 0x18343cd809d00da 0xca43508689106e) (w 0x241c37c86531366 0x19bc06a84010116 0x1ba41a1871d0e56 0x48a045c8a91042)) (q (w 0x1c42508b3b0eee 0x22c22a85ff0d42 0x73404688a90e72 0x14403086e9096e) (w 0x2d407387310166 0xe32028c3430e3a 0x13242b88003076a 0x1f0c47c852280c3))) (q (q (w 0xa043ed85c7042e 0x1ba4410826101aa 0x19bc20086f90ae2 0xab4133895e8117) (w 0x13241a1871d0116 0x15c40288733101e 0xd8c3d8408b8dae 0x6b40e188d7128a)) (q (w 0xd0c2b884390136 0x22c39540b38992 0x2cc028873300c2 0x2aa045c0510e66) (w 0x9fc39c82c5058e 0x16442e4891301e6 0x354234860d0baa 0x1cac33782610802)))) (q (q (q (w 0x5d437483750006 0x1be404582330bc2 0x15c40288733101e 0x1c7439686c10376) (w 0x115435040518686 0x19bc4e6813f0e56 0x1154395408b8df2 0x8fc32980e102ae)) (q (w 0x19bc04582b105b6 0xb5a028c0510266 0x1a6a055c1330562 0x154334864d027a) (w 0x279409f882880ab 0x260c05ac4550167 0x84029809481f3 0x133419580a5014e))) (q (q (w 0xc422383d9005e 0xc22a888908fe 0x3e4028402188a6 0x5644f2402f8156) (w 0xbc4c1805102a6 0x4a4197402f8156 0x32414781f2812b 0x69c39a84b2814b)) (q (w 0x29e2628571055a 0x22a2055c1c902e1 0x159454781450462 0x2942b083fb0156) (w 0x85c0e181c9039a 0xd0c229802f00a2 0x82052c455000e 0x2dcc1ae816b0726))))) (q (q (q (q (w 0xf7c23083fb0856 0x16742f987c707ba 0x18406f89f90b36 0x1ca438d8a6701a2) (w 0x15944c188290666 0xd0c229802f00a2 0x29422a8045000e 0x27e408686f28043)) (q (w 0x1862b2833316e6 0x2e9423881370119 0x236158818d045e 0x22a412880610bfd) (w 0xac431e8767011a 0xc003802101d6 0xe02883430ae2 0x1c6a010c571101d))) (q (q (w 0x1d12030c56500c2 0x2362b289830846 0x39c030845b1052 0x14451b81c3047e) (w 0xc01080eb0ece 0xe6a010c1190686 0x15944c186f301aa 0xbc02886371152)) (q (w 0x25541a280210ece 0x1bca030c3430006 0x15944c180e512ee 0x13644fa88a9014b) (w 0x3a41a280610a3e 0xc4aa80510ae2 0x74414983430ece 0x17042ab81c9038a)))) (q (q (q (w 0x9b4111875a80c3 0x3d407983a9062a 0xb4421b843506ea 0x119423480d51226) (w 0x1d3c3a2867b0e0a 0x1442b283ed0da2 0xd0c3b38003005e 0x1bca055c2930042)) (q (w 0x180c05586eb0f0a 0x155c03085cd0b16 0xc1fd802f00a2 0x2ae2b2805080c3) (w 0xc1a189550689 0xdf458689f881bf 0x299c1bf887f16e6 0x108c357845b0e36))) (q (q (w 0x1c1406a80df0eae 0x26ac05587450cf6 0x1441a1876700c2 0xfec0108003005e) (w 0x68421581e680c3 0x257c0e082668157 0x299c055875b0992 0x108c357845b0e36)) (q (w 0xfec01780510ae2 0xc3a28061055a 0xd0c39487570cf6 0x22ec06582ae805f) (w 0xa2c05d83fc8157 0x69c0ca845b003e 0x255401780a716ae 0x18415683430006)))))) (q (q (q (q (q (w 0x2aa00fc0510aca 0x25a017c0db0686 0x7c0c682ad026e 0x21fc0738a6680c3) (w 0x15841ba8389038a 0xc42b884c9071a 0x26c46b40979112 0x1d6c1be887f14ce)) (q (w 0x20a422d871b012e 0x19ec38286f3011a 0xd0c3b385710e8a 0xc010801f00c2) (w 0x7e028856500a2 0x18b2010c24f079d 0x1461f68437086a 0xe6a030c09b04c5))) (q (q (w 0xb2c13c88dd11a2 0x25e39480d502b2 0x299c05287dd0ee9 0x23ca053c2790e72) (w 0x295c1ce87cf0912 0x93441e875b0976 0x26c39480d50532 0x2ac05f82528157)) (q (w 0x116c053809b0622 0x1ca404686af0ae2 0xa5c0ac873908be 0x22fc5334097812e) (w 0x180c3f2877511ba 0x283c34a814d08ca 0x117c04686af15b2 0x24b413140ab8e72)))) (q (q (q (w 0xd0417840bb8ebe 0x45c01884c303c2 0x15c400f80e9127a 0xbcc20840318136) (w 0x1d7c05d8b7d0b8e 0x90c04d83110062 0x15c410080d504f2 0x25c38280ab08b6)) (q (w 0x1ca404686af0e92 0x268a05fc73908be 0x75c12684810196 0x1e440768283106a) (w 0x17e42fa85890b92 0x39405387750526 0x1c6c05f875714ce 0x25c38280ab08b6))) (q (q (w 0x117c04686af0e92 0x1ca406a82790e72 0x12c36f8745012f 0x7c07485d909c6) (w 0x9e412183110176 0x252025c72901aa 0x128c0cd85db010a 0x299c3ba85f50f22)) (q (w 0x1abc454845b000a 0x1ce43948423012e 0x1022002c75704f2 0x2bc3828297027e) (w 0x128c34a8b730336 0x1e6c3c8854d078e 0x15c439c85f90bea 0x8b41158886810b))))) (q (q (q (q (w 0xa1c00f85d90142 0xeb4216842b0ebe 0x1ce404283df079e 0x1d5c06a82790486) (w 0x5ba042ca670e36 0x186438282db0f36 0x20d40638293042e 0x394052876b00e2)) (q (w 0x1abc38d80850dbe 0x143a2845508a6 0x9e439c804b0902 0x2563ab872901aa) (w 0x1c6c04288350dbd 0x115422987910d5e 0x1d5c04a87450b8a 0x1ca4240809b000a))) (q (q (w 0xda40d140058686 0x227427182ed0212 0x2161a183110ae2 0x299c390842d07bd) (w 0x114c00386af0e36 0x1b7c04b874508aa 0x171c2c385f7010a 0x1ca406a80050096)) (q (w 0xc7a002c7390686 0x1c413d835d0856 0x216448839e8097 0x1d143828b731672) (w 0x29b40a6814b0292 0x1cc5b940958d2a 0x4ac096815501ba 0x4cc56c81010e0a)))) (q (q (q (w 0x1d140ed8b7280e7 0x1abc04bc141027a 0x28610a809500e6 0x934053c2e91151) (w 0x17e42e4827f014a 0x1ca453383cf01aa 0x9e439c80050142 0x29b2052c75f053a)) (q (w 0x2dca04bc6af012e 0x5242258705025e 0x1cc34a80950296 0x1ce09980a1012e) (w 0x23442ec801d1435 0x945c480a515e6 0x2b6434a814916e6 0x1c00280730266))) (q (q (w 0x72c47d80a4803b 0x52c0aa869516e6 0x4cc003801d0e0a 0x2b64382401d800a) (w 0x1d140a681590d2a 0xdaa00ec005003a 0x294043837b00f6 0x1c145b981cb04ae)) (q (w 0x23409f813d000e 0x1ca400e86af14da 0x4cc39c800500e6 0x10e4413807e803b) (w 0xa04126819b0136 0x962c1877d04fe 0x7841e482131109 0xd141a0830d0352))))))) (q (q (q (q (q (q (w 0x1c280809b1256 0xf3203dc3430612 0x26c1a7820d0086 0x2652021c01f08b6) (w 0x22a203fc8d301ee 0x21e1688147030e 0x1ec01183090619 0x7a445581fc8047)) (q (w 0x2560ce80ee80f7 0xb8a050c3ed0afd 0xfb419d40a587da 0x2ee1f685768157) (w 0x6fa05fc3ed07ad 0xfb40da40c787da 0x3761f6811e81b7 0x11206fc3430621))) (q (q (w 0x3ac023404588aa 0x39e22a8b38808f 0xc12076c45102d9 0x5041b840f9871e) (w 0x15e28280568207 0x91a021c2430085 0x13fc18941058802 0x2e005803e8213)) (q (w 0xf742fc879b00fd 0x30c4cc403f81b2 0x30e0fa8185054e 0x456075851b0e09) (w 0xeb435f823b0e51 0x9dc26e867b0132 0x22ec12585d912b6 0x71412f875f022a)))) (q (q (q (w 0x45e19180f7029e 0x22d42b983430e51 0x19ec5c88099075a 0x22ec4ad827709ba) (w 0x71407582b704be 0x46619180f7029e 0x82421883550945 0x1c6c2c485fd0c22)) (q (w 0xeb405c860d0c06 0x75c5c8809908ca 0xa842ec895b04ee 0x10f43e781ab1152) (w 0x32c08381010e72 0x26c3ab81190d5e 0x66c12f84811176 0xc8c07b814f038a))) (q (q (w 0x324025410788be 0x1ca439c811714ce 0x1d6c46883430126 0x22ec05c871b06c2) (w 0x97c04d80eb0e0a 0x12e45d80a7023a 0x41c3a284550731 0x12c35780cb0d96)) (q (w 0xaaa025c8bb04be 0x92c2ec40a79176 0x29c02582a7055a 0x4043a58694814f) (w 0x29c08a86af0646 0x112053c0eb0e0a 0x1a6075832300d2 0x40447b83ff0581))))) (q (q (q (q (w 0xf7400a80dc820f 0x161c2fb80f50152 0x33c31385c70b1e 0x2a400980ba802b) (w 0x20a2009c03501ea 0x41c34440358282 0xd0c039856501bb 0xd601a814d0266)) (q (w 0xb5c2ca8b8514a9 0xd601a898280e7 0x3f607e83430379 0x4ac0968a1104e9) (w 0xd409983430202 0x281443786c4822b 0x19541ca834313a2 0x4cc08a868b0292))) (q (q (w 0x2a9a08ac0351306 0xeda08bc39513a2 0x2ad416b823f04e2 0x2cf40998b89022e) (w 0x1f441924117822a 0x105408983bd0482 0x13f41d883e90826 0x44e1a1838f0f82)) (q (w 0x8042a481330849 0x8541d84119822e 0x4cc08a81190226 0x1a4c0a4865c8227) (w 0x286403a83a68233 0x39c476847d01f2 0x260c1a18119082a 0x44c0998115022e)))) (q (q (q (w 0x12415d800a80eb 0x1dec07682d7011e 0xd0c03a899d0202 0x45c10081150266) (w 0x2c1ac88a88017 0x12609982d88017 0x36029800d0221 0x2d1c00682550d89)) (q (w 0x3611c823f0e76 0x14e30e85c30501 0x75c011873d109e 0x1d0c14e800d039e) (w 0x33c10b80eb15e6 0x22a4015873b0d46 0x12411c823f1306 0xd407589ad0266))) (q (q (w 0x24f2006c40d0016 0x11e2011c5010136 0x25a01ac343010a 0x344148135046a) (w 0x3600589830686 0x3404b856501c1 0x2e1a189830016 0x1a344f5813b0e75)) (q (w 0x40408789e6801b 0xd0c1ca812b02b6 0x126071800b0266 0x1d61d9802b00a9) (w 0x2c55e80490016 0x1d455e40498092 0x2c18140758016 0x4cc1a18a12810b)))))) (q (q (q (q (q (w 0x4435c408f80ea 0x2c099807513a2 0xac08740118092 0x4cc03a89d10d72) (w 0x23c00880490016 0x3fa015c0850023 0x260c0ad80fd02b2 0x2c03a80110056)) (q (w 0xfc412d400b8266 0x1d243384011854e 0x1c72015cb170686 0xac200834315fe) (w 0x24542af402b93d2 0xfbc2d94049904a 0x18c015407583ca 0x21420280fa810b))) (q (q (w 0x23e00286f2810b 0x38e03480978aca 0x39e0848075001d 0x194a076c071084d) (w 0x1ccc3e3822b08c2 0x39c2ce820f05da 0x22a403f81e500ea 0x1c34003833301da)) (q (w 0x15c406880e30dd2 0xc03184530686 0x214414807580d2 0x90c015845507f6) (w 0x2e1417640d19306 0x22c070868905de 0x34422a83fb0686 0x25c121802b0006)))) (q (q (q (w 0xac0428069026a 0xac22a882901a2 0x2c74454402b9306 0x2e605c8092810b) (w 0x1cdc068c565014d 0x11e151804681c7 0x1a24073c1010645 0x29c2b288c501f3)) (q (w 0x2e4071804713ce 0x9a2023c0eb0056 0xa8c2b5890b0ada 0xbc2b2804a814f) (w 0xd0c38f805b0d46 0x1cac07586fb0e86 0x19cc305402f808e 0x1f459082271636))) (q (q (w 0xd0c2b8830f1152 0x3ac55e830302b6 0x2af40738302808f 0x26e2017c0eb005e) (w 0x142025c5710136 0x123c42f826f062a 0x3cc07a84650f0a 0x1f942c886030c66)) (q (w 0x3543ba889f0bf2 0x1d9c05386f280a3 0x1d9c05380050686 0xbc07d802b0686) (w 0x18452280a2800b 0x12c06f830706ca 0x20ca030c5710136 0x1df41d680990a72))))) (q (q (q (q (w 0x2242cd85f10146 0x20c11b807f00be 0x4a03ec3430ece 0x161c3e1824507c2) (w 0x2545d585c70b1e 0x146403e88a901ca 0x1b0437c873900c2 0x10a414e88290846)) (q (w 0xac04981f305fe 0x141a1802f0ece 0xbcc0258a668027 0x1bcc06a829d00a2) (w 0x1461a187670aca 0xbcc12688b10ee9 0x26c02580df04c6 0x1192030c29d01aa))) (q (q (w 0x27e4301869f0886 0xdfc3c387e516e6 0x1ce4030873107d6 0x1ba437c80d5053a) (w 0x4c22d80510e1a 0x1d9c00280fb0486 0x161a1802b005e 0x16f2009c15f020d)) (q (w 0x234c5d5859b0936 0xbe4387845b0d46 0xbcc216804b0e7a 0x159412783cf07b6) (w 0x1bac06a829d0e56 0x90c01580050e86 0x161a1802f0ece 0x22a025c07f0109)))) (q (q (q (w 0x4cc00e856501ba 0x20a40a6802f135a 0x164f480050282 0x20a2017c0970dd1) (w 0x3ac4f3845500b6 0x1403180fb005e 0x12c3f083ce80a3 0x20a4199870d05f2)) (q (w 0x9e42298455012e 0x14400380fb01aa 0x22a028c00500c6 0x115402880eb0166) (w 0x25c045405b800a 0x27e430a88a880c3 0xbe4344869f015e 0xccc070870d026a))) (q (q (w 0x1d9c22980971052 0xa7422a834303e6 0x3ec02d8061135a 0x260c0028051000e) (w 0x1461a18766800b 0xec2a58a8912a5 0xee0028343015a 0x30a02dc11d0171)) (q (w 0x1a402d40638686 0x20941e2801880b7 0xeb445a80f70092 0xf40158343050e) (w 0x3144cc4019800a 0x1d4143846b08e2 0x141a18019008a 0x5201ec0510486)))))))) (q (q (q (q (q (q (w 0x1ce413088c51046 0x1b0437c872b0dd2 0x144015808d03c2 0x16c01e834305da) (w 0x560028243003e 0x106405b8059075d 0x11403a846b08e2 0x7c01e82ed002a)) (q (w 0x5612180050686 0xf645482f9007d 0xfe4a183310805 0x12022c0151051) (w 0x12dc0d74049869e 0xac02188a90046 0x34404b4023800a 0x85c0088a3080b3))) (q (q (w 0x21a430685d505a2 0x2b401d83750526 0x1cac0288005003e 0xfdc16480f88023) (w 0x1ccc4c9860d0baa 0x2d2c01587390022 0x8a008c4550e56 0xacc01d8733174e)) (q (w 0x16437c872b0022 0x11422a8049079a 0x90c00a8005003e 0x18c12582ec8023) (w 0x90c002801f0686 0xee04b86a08047 0x180c04380a508c9 0xbd42fc87e50baa)))) (q (q (q (w 0xbe406a82970eea 0x1b0439687310dd2 0x279c04785651696 0x8c1a187670056) (w 0x27a413280150022 0x54011803b08aa 0x2e9c4b08b72808b 0x35443f837f06ea)) (q (w 0x2d2c39886e905f2 0xac4f3808f0aca 0x5400880230ece 0x7c1a1804505da) (w 0x11544f48243000a 0x2cd401180150076 0x5640a94011802a 0x184008808b008e))) (q (q (w 0x4404580b50022 0x159421186ae8023 0xad401f80e8802b 0x7c02482ed0136) (w 0x44075845d0486 0x1a8a011c343000a 0x1fb201fc72b011a 0x22a4446824d1042)) (q (w 0x7843e280f7057a 0x1a8400c800f126a 0x1d9c2b88429002a 0x7c075834303e6) (w 0x4401180050486 0x3e1a18767007e 0x116c1a780430061 0x3ac00280158486))))) (q (q (q (q (w 0x245a00cc00f0022 0xdfc5d38b7302c6 0x1ba417c80d5113e 0xccc2b2872b0e1a) (w 0x3c22d8019011e 0x4407587670056 0x66003800f8686 0xccc38681890079)) (q (w 0x64017803b012e 0xac007845508a6 0xd0c00880eb0ece 0x661148056801f) (w 0x16540208273169d 0x44002805d054a 0x52011c00f0266 0x14008802301d6))) (q (q (w 0x445798004802b 0xbb2015c00f0266 0x4cc01583430ed2 0x14121801f001e) (w 0x3ac00c402f8022 0x105c0ab81f88033 0x85c014823911e2 0x6416c88a901d6)) (q (w 0x443b3800f0266 0xac176801508b6 0x90c002801f0686 0x2dca00ac02f0046) (w 0x4f401582ed134e 0x5422a80030076 0x3ac00781330486 0x260c00283430022)))) (q (q (q (w 0x664050860e8007 0x3e0868b72800b 0x2372008c00314a1 0xc46840158006) (w 0x7e1e786688033 0x8e1bb844108cd 0x1604014c0bf01b5 0x22a2015c023053e)) (q (w 0x123445940118022 0x35c091402f8916 0xee00186968063 0xc201ec0030ae5) (w 0x5f4002403180de 0x1cdc5498732800b 0x172404a403f8e62 0xc23d40418bf2))) (q (q (w 0x11600181308087 0x21f2023c003117d 0xc20f40498006 0x6e001801a80a3) (w 0xe6202bc00307cd 0xc0e540598006 0x176001839080b7 0xfa2030c00307c9)) (q (w 0xc1c040638006 0x1a6110809e8007 0xd3417682390035 0x13441dc844f0642) (w 0x2ecc024821502c2 0x6ca00dc05b00c2 0x80420b40618402 0x1d6005876680df)))))) (q (q (q (q (w 0x8f200fc6f7003d 0x1f617c83cf080a 0x87403183a10cb1 0x5ac02d4063842e) (w 0x20e4d081fc80ff 0x3c2040c4eb0101 0x854013408583b2 0x8c014402782ca)) (q (w 0x20a40a089828047 0x27401886668053 0xc606c85c91566 0x1c0a043c9630749) (w 0x15e40bc401f803e 0x40c334408983de 0x1b1c166408b8272 0x8c10c821b0056))) (q (q (w 0xa011c5cd0c06 0x269c006400387f6 0x1cea006c13306f2 0xb642ca8239131e) (w 0x4cc5d9813315e6 0x2ecc006402b8b2a 0x1cc0998af306f2 0x222c335400d8266)) (q (w 0x58c1ca4073954a 0xc45308122811b 0xbcc1ee85f90f36 0x20a41a480610336) (w 0x90c00885010136 0x33c16140318ece 0x1a6c37086f50dfe 0x186c55282d280c3)))) (q (q (w 0x1860308668811f 0x1704530807100e5 0x1e8410f85cd0ef2 0x1bec04586f480e7) (w 0x2a446280ba8117 0xe5c38d842300f2 0x165c2c686bb0cd6 0x19c0368071009e)) (w 0x1e843bc85cd0b9e 0x13e0f98767043e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163830185680915),(1,123705595404377),(2,513464784553852934),(3,1892577),(4,98967590600839),(5,1761313),(6,9187487461137363247134),(7,43525498934205904325107759),(8,46),(9,12953313437),(10,231),(11,136354945712309),(12,241),(13,616566683599811951735449321617),(14,68173412179993),(15,6937198172229487595758117332713527),(16,307045703955067151167474892825),(17,560806111901621871709627116021657440092185),(18,15533198908101577072662),(19,75264487744117670493667473),(20,10603995169),(21,9187487461137363247135),(22,69520835506133846053937167),(23,1657386792058101839),(24,337598493784894989714295423386594847227926),(25,4868332964280764831696666483081263),(26,8302025743297773043857),(28,15839584426),(29,1892559),(30,238),(31,108208011521560232057323558),(32,103669853607938883508887577),(33,123709823778976),(34,87421510402190),(35,207),(36,123708548317340),(37,86441406191729420733243414),(38,1035883995227152407),(39,304928561788675146046066942554199881416735),(40,9150598488137800417440),(41,255032575083620988169172074518),(42,105563720646689),(43,1121520016233603229),(44,183),(45,1121520013012082833),(46,8486475169637500330190),(48,4665464298171224442130086152757280),(49,4888650043460288796488506221666351),(52,34155991687212009825550353),(55,4868347825001918953385699486392367),(57,313094008879944619041602842264573061619734),(58,704545),(59,195611453197918226425913270294),(61,1892491),(62,299612925378793142670347132953),(63,136904298438801),(64,61149295034321960945753504327458455586),(65,8781690634858308911242),(66,337599989490908777523657967781327644516384),(67,616567892894588976283856330961),(68,32946918167524209728962570),(69,594278926303804248515204735007),(70,968380033428234375),(71,389321247241059441214543249674799543476249),(72,1116998271308333089),(77,1892579),(83,309521583406453126157295681561),(85,4575283473772280610860),(88,8855364983772758269967),(94,3691241495),(96,16443531475),(99,29233222134314316329594321042099601097795785900042),(101,11946680459),(114,126456051392551),(117,1581239),(118,31132754688364167534206998),(119,11437526309087280939033),(120,5030631862445306370962464950312992),(125,2031736),(130,31133418915283602346598425),(133,8855473096552094556231),(147,7600923336362504347663),(161,136354610184402),(168,85771571437601),(174,1044962121505947848),(180,1035946125620854931),(185,569507428365324317504663977998),(207,911198830801286066893874798640),(220,6510092321),(231,1482922),(236,279803768576604373966018437152),(241,69521167673662054769836182),(249,117659959279639),(252,38219483505848382429570116017480400910),(265,16711958709),(266,14832820430),(274,10551929453568162258958),(289,115),(292,1035914782559445025),(300,136352395329696),(338,123155906789409),(340,927847086958428193),(348,127243907094936548807204902),(366,136903359119539),(374,117659825176744),(409,1884262),(425,1080963973643771961),(427,91277921235013572783104045),(429,9187491976834841059487),(439,75264487699076176057335889),(450,279803768724034196522601160718),(459,1008923978100318286),(469,1035913683047817277),(473,105563720744993),(484,98967590625448),(488,614090803521236674385374011439),(515,1892567),(535,1008906378532282391),(537,14508844018487257410486286),(542,15033663581),(570,8855473083357954695207),(607,8855509136350538989740),(662,279803768724178326555627741209),(670,136352328237113),(692,8486322008206566809616),(698,11142342363015744405542),(701,282280554021248159845097685010),(702,106394622792125094088638496),(705,3449143),(706,34155991687204313848217632),(708,3547439),(712,3547417),(713,14206428078128464511811598),(714,123155906691105),(715,3383583),(721,14647165183078376472610),(740,3547447),(746,3547457),(748,98967590600828),(760,26599578134303431016497166),(763,3514711),(776,3383655),(781,86441110935733452277014553),(782,11142297321521979711530),(794,36573843403009611417452576),(847,132504104444049),(905,100061598179351),(913,12214067223),(915,136354475982937),(946,19647258394216945615552526),(947,1753174),(950,9150621011627119288416),(951,1117019166458298457),(952,8486047271590759768153),(953,4464580488031405129753),(956,19647110820264355939139598),(961,3383599),(963,299615645461932311582263738393),(973,3547423),(976,11806425149669892284448),(990,15100797085),(993,3514721),(1005,19647073926779507122053142),(1034,3481969),(1044,1294366),(1063,8486511180284925698087),(1106,86871888756769),(1126,1121520017039089872),(1127,1035951070201561121),(1150,1076448282543308939),(1152,96718234826095207838384153),(1160,1843407),(1190,80273610948733),(1198,114912791191690),(1217,24),(1235,106114483224721),(1237,12214558774),(1238,1490998),(1241,869295894964723857),(1249,2398328957001978265617),(1264,927828394320977935),(1267,1572928),(1268,1835104),(1270,1687630),(1276,1966192),(1301,12987016787981905813536),(1305,819741997962567710),(1313,255041945181199821217651351566),(1323,16175087789),(1333,1117019159747502185),(1365,38219483530618670629929661365341126678),(1374,123158188507169),(1375,26296534901072137126412313),(1379,23878056036510077672480790),(1401,136902151151776),(1408,136347495702621),(1422,10551893420373096783894),(1426,34154552733070276633559054),(1463,85767947296801),(1465,1179664),(1476,106114483216529),(1497,1121502421430042769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546772 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x8943bc85970045 0x1d1c364875b0dde 0x2c439f87170cee 0x8e0f98767009e) (w 0x9ac40a80810071 0x16740bb81d703da 0x2c7456384330eca 0x4410f849900e2)) (q (w 0x19ac14b86e48073 0x13c01c8352809f 0x20a4008808b0046 0x2af420381f30ece) (w 0x22a01cc5490032 0x8e55e87670046 0x1c0c02580250b35 0x9641486e10dea))) (q (q (w 0xb9c00484c102b9 0x26c52b8143002e 0x1aec063866a8013 0x17543cd85910e22) (w 0x17c42fc806700e2 0x9400483ad07b6 0x14f439380310046 0x20a40088abd0072)) (q (w 0x1c20381f30ece 0x5e03881728013 0x5c335808f0dc9 0x20a43d085cd0b2e) (w 0x2af4008800900c2 0x394563401793f2 0xa5c4d540238022 0x87c01189830e26)))) (q (q (q (w 0x28cc02789f90022 0x2af4004801713ce 0x42bd40178032 0x160c2d182830b5e) (w 0x2aac2cd859303d6 0x2f414a861b033a 0x49c37f80610536 0x1bf437086f50cd2)) (q (w 0x44121869b0d6e 0xeac0b580628003 0x11d40ce856909f2 0x173416689ad00ee) (w 0x1cc4e187790b2e 0x443918071163a 0x2400b800113da 0xa5c4c140239052))) (q (q (w 0x240008023135a 0x1bfc020801e8003 0xc1ee401f8cd2 0xbe414085c70bee) (w 0x24400f8249033a 0xaa40f9805b0a7a 0x1d41d989ad00aa 0x5c00081330016)) (q (w 0x602c80110012 0x3944c187db1359 0x87c00580c90007 0x27a429689ac8013) (w 0x5e080843d1306 0x101c0f182dd057d 0x4400480170002 0x420389f913ce))))) (q (q (q (q (w 0x13140ae400993da 0x78425f83c905ca 0x20c04d82130a02 0x7e280809b00f6) (w 0x6e4008821f0005 0x132001c9e913ce 0x10bc1be89ad1486 0xc064804500be)) (q (w 0x279c0008011043e 0xe5c019400393f2 0x5c4fc40238e1e 0x1d9c00f80230006) (w 0x444f380010012 0x2ac1ab86f08007 0x1dbc1e083170ee2 0xdf40ec819f0b0a))) (q (q (w 0x17343c1821f0afa 0x174c3e185d1102a 0x1db415c40098f42 0x1bac427873d0e86) (w 0x1e1c58040178022 0xccc4c1857d01e2 0x174c3e18015002e 0x2c4fc87a10b9e)) (q (w 0xc29e801113ce 0x42c0108758802f 0x3c400486ef0cee 0x2600883d10486) (w 0x21433b80a70eb1 0x541e881b90012 0x14f400b87670e4e 0x6400889e70006)))) (q (q (q (w 0x15d401682048007 0x13ac4ae84e703ae 0xb7406085150196 0x21c02e8783102a) (w 0x23341b785cd0ba2 0x9c10a8901043e 0x279c4c1841513f2 0x440018019002a)) (q (w 0x87c55f40098002 0x1d9c4fc80e51306 0x6400a89e70012 0x1fc34440098022) (w 0x52c0aa856516e6 0x279c0048983003a 0x29aa004c9ad0006 0x1401f849f0aca))) (q (q (w 0x2c9406680d3006e 0x39419987db0406 0x1e842e687830c22 0x4400389f9043e) (w 0x279c4c180190486 0x16004853d0006 0x1c3439b84b900f9 0x744fc83330aca)) (q (w 0x1ef45b7400780ea 0xc4f3801d0aca 0x26b400289830002 0x27b2000c04700b2) (w 0x4400a833301da 0x26b44c18829019e 0xe023800101d6 0x85c11089b316e5)))))) (q (q (q (q (q (w 0x18740358088800b 0xa540028515040e 0xbc0bd82930536 0x172440a82830502) (w 0x28ac30686070b12 0x1941c2400586fa 0x2bcc4a685d88013 0x2e240468bb311fa)) (q (w 0x5a40048b7302c6 0x10f44f480050192 0xccc4f6898301ca 0x4c075801113f2) (w 0xf428180150006 0x12004c0010032 0x10f44fc89e901aa 0xccc4f6898301ca))) (q (q (w 0x140c00c80090ece 0xc00980eb0022 0x1600a8001007a 0x12e414e840b0c69) (w 0x3ec4c1843d13d2 0x4c00c89f90666 0xc00280150002 0x26023835a800b)) (q (w 0xccc4f6800f13f1 0x6400487670036 0x540b38011008e 0xdd403440098002) (w 0xd402184b916e6 0x8544f689f901f6 0x244400c833301ca 0x540b380eb0022)))) (q (q (q (w 0xbe44f6400f8002 0x17dc4fc83dd071e 0x14420285c70972 0x3ec06a80ef0ee6) (w 0xccc4c180e50092 0x54004800f0ece 0x59c00980eb0022 0xc00280098002)) (q (w 0x165d982ec8007 0x407580031359 0x36015800c8007 0x20a44c1810513d9) (w 0x4400a88cf07a2 0x3434f80eb00ea 0x400182a50b2a 0xec01483d0801f))) (q (q (w 0x1a7c07580750022 0x400682a50b2a 0x260a006c00f0006 0x85c0fc8829027a) (w 0x278402b82d906ea 0x244400c801b114a 0x1d40998011002a 0x400680eb0006)) (q (w 0x2bcc4d38004801b 0x75c1498052800b 0xb640e782d7042e 0x67400581f30266) (w 0x40758003135a 0x5412c83330022 0x3400080030266 0x140a8806e801b))))) (q (q (w 0x4cc0088019008e 0x3400980750016 0x5400080eb0006 0x3ec14e8006800b) (w 0xc02389ad1306 0x1400a800101d6 0x3ac4d680090032 0xd0002)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h61 h76 h93 h94 h95 h97 h109 h117 h123 h126 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546772 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1129,Z2230,Z3756⟩,⟨Z340,(R (R Z1366 u31 31) u59 59),Z2488,Z3944⟩,⟨(R u93 Z647 93),Z1780,(R u127 (R u117 Z2843 117) 127),Z4075⟩,⟨(R u82 (R u65 Z862 65) 82),Z2021,Z3328,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1192,(R Z2275 u76 76),Z3826⟩,⟨Z402,Z1411,(R (R Z2619 u55 55) u59 59),(R Z3971 u109 109)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1837 98),(R Z2909 u128 128),Z4117⟩,⟨Z949,Z2057,Z3467,Z949⟩⟩,⟨⟨(R u65 Z225 65),Z1226,Z2343,(R Z3895 u76 76)⟩,⟨(R u65 Z450 65),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2680,(R Z3997 u109 109)⟩,⟨Z784,(R u98 Z1937 98),Z2995,Z4138⟩,⟨(R u18 Z985 18),(R u34 Z2128 34),Z3572,(R u18 Z985 18)⟩⟩,⟨⟨Z308,(R u93 Z1280 93),Z2446,(R Z3918 u76 76)⟩,⟨Z555,(R u34 (R u1 Z1669 1) 34),(R (R u117 Z2747 117) u125 125),Z4035⟩,⟨Z807,Z1988,(R (R Z3122 u123 123) u128 128),Z807⟩,⟨(R u117 (R u93 Z1058 93) 117),Z2197,Z3661,(R u117 (R u93 Z1058 93) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1155 u31 31) u55 55),Z2241,Z3762⟩,⟨Z345,Z1381,(R u34 (R u18 Z2551 18) 34),(R Z3951 u109 109)⟩,⟨(R u93 Z658 93),Z1792,(R u127 Z2850 127),(R Z4101 u126 126)⟩,⟨(R u82 Z901 82),Z2040,Z3339,(R u82 Z901 82)⟩⟩,⟨⟨Z139,Z1210,(R u61 Z2286 61),Z3831⟩,⟨(R u1 Z411 1),Z1425,Z2633,Z3977⟩,⟨Z765,(R u98 Z1841 98),Z2946,(R Z4123 u126 126)⟩,⟨Z953,Z2062,Z3495,Z953⟩⟩,⟨⟨(R u65 Z232 65),Z1230,(R (R Z2376 u109 109) u126 126),Z3900⟩,⟨Z512,Z1516,Z2691,Z4009⟩,⟨Z788,(R u98 Z1944 98),Z3071,Z4146⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3579,(R u82 Z1007 82)⟩⟩,⟨⟨Z315,(R u18 Z1297 18),(R (R Z2460 u47 47) u64 64),(R Z3925 u76 76)⟩,⟨(R Z559 u76 76),(R u98 Z1737 98),(R (R u117 Z2752 117) u125 125),(R Z4040 u109 109)⟩,⟨Z817,Z1999,(R u61 Z3182 61),Z817⟩,⟨(R u117 (R u93 Z1069 93) 117),Z2203,Z3686,(R u117 (R u93 Z1069 93) 117)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1179 u95 95),Z2252,Z3784⟩,⟨Z350,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3958⟩,⟨(R Z718 u94 94),(R u34 Z1810 34),(R (R Z2880 u55 55) u64 64),Z4106⟩,⟨(R u82 Z909 82),Z2046,Z3439,(R u82 Z909 82)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1214,(R Z2298 u47 47),Z3854⟩,⟨(R u1 Z423 1),Z1438,(R Z2644 u123 123),Z3982⟩,⟨(R Z776 u95 95),(R u117 Z1881 117),(R (R Z2959 u123 123) u125 125),(R Z4127 u109 109)⟩,⟨Z963,Z2077,Z3536,Z963⟩⟩,⟨⟨(R u65 Z239 65),(R u93 Z1262 93),(R u127 Z2414 127),Z3907⟩,⟨Z519,(R (R Z1631 u31 31) u64 64),Z2696,(R Z4015 u126 126)⟩,⟨Z792,Z1958,(R (R Z3096 u59 59) u64 64),(R Z4152 u126 126)⟩,⟨(R u82 Z1011 82),(R u98 Z2160 98),Z3617,(R u82 Z1011 82)⟩⟩,⟨⟨Z320,(R u82 Z1316 82),Z2468,(R Z3931 u76 76)⟩,⟨(R Z563 u76 76),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u117 Z2782 117),Z4048⟩,⟨(R Z825 u76 76),Z2008,(R u127 Z3260 127),(R Z825 u76 76)⟩,⟨(R u18 Z1087 18),(R Z2217 u123 123),Z3716,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1184,Z2261,Z3792⟩,⟨Z383,Z1401,Z2594,Z3964⟩,⟨(R Z722 u94 94),(R u98 Z1826 98),Z2891,Z4112⟩,⟨(R u82 (R Z916 u66 66) 82),Z2053,Z3462,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1222,Z2332,Z3864⟩,⟨(R u65 Z443 65),(R u93 Z1490 93),Z2652,Z3988⟩,⟨Z780,(R u34 Z1911 34),Z2965,(R (R Z4132 u109 109) u126 126)⟩,⟨Z967,Z2106,Z3543,Z967⟩⟩,⟨⟨Z293,Z1271,(R u127 Z2427 127),Z3912⟩,⟨Z531,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u117 Z2733 117),Z4025⟩,⟨Z796,(R (R Z1982 u47 47) u55 55),Z3117,Z4163⟩,⟨(R (R Z1048 u29 29) u53 53),(R (R Z2191 u47 47) u59 59),Z3632,(R (R Z1048 u29 29) u53 53)⟩⟩,⟨⟨Z332,Z1341,(R Z2484 u128 128),(R Z3938 u76 76)⟩,⟨Z622,Z1763,(R u127 (R u117 Z2834 117) 127),(R Z4069 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2014,Z3323,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1114 82),(R Z2222 u123 123),Z3724,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1151 u31 31) u55 55),Z2231,Z3758⟩,⟨Z342,(R (R Z1367 u31 31) u59 59),(R Z2513 u53 53),Z3946⟩,⟨(R u93 Z650 93),Z1781,(R u127 (R u117 Z2846 117) 127),Z4077⟩,⟨(R u82 (R u65 Z864 65) 82),Z2025,Z3333,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1197,(R u61 Z2282 61),Z3828⟩,⟨Z403,Z1413,(R (R Z2620 u55 55) u59 59),Z3972⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1838 98),(R Z2910 u128 128),Z4118⟩,⟨Z950,Z2058,Z3488,Z950⟩⟩,⟨⟨(R u65 Z226 65),Z1227,Z2345,Z3896⟩,⟨(R u65 Z452 65),(R (R (R u93 Z1499 93) u95 95) u125 125),Z2681,(R Z3998 u109 109)⟩,⟨Z785,(R u98 Z1938 98),Z3001,Z4139⟩,⟨(R u82 Z997 82),(R u34 Z2137 34),Z3575,(R u82 Z997 82)⟩⟩,⟨⟨Z309,Z1285,(R (R Z2456 u47 47) u64 64),(R Z3919 u76 76)⟩,⟨Z556,(R u34 (R Z1729 u2 2) 34),(R (R u117 Z2748 117) u125 125),Z4036⟩,⟨Z811,Z1989,(R u63 (R u61 Z3125 61) 63),Z811⟩,⟨(R u93 Z1063 93),Z2198,Z3680,(R u93 Z1063 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1156,Z2242,Z3763⟩,⟨Z346,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3952⟩,⟨(R Z666 u109 109),(R Z1794 u97 97),(R u127 Z2852 127),Z4103⟩,⟨(R u82 Z903 82),Z2042,Z3432,(R u82 Z903 82)⟩⟩,⟨⟨Z173,Z1211,(R u61 Z2293 61),Z3832⟩,⟨(R u1 Z414 1),Z1427,Z2636,Z3978⟩,⟨(R Z773 u95 95),Z1850,Z2947,(R Z4124 u109 109)⟩,⟨Z960,Z2063,Z3496,Z960⟩⟩,⟨⟨(R u65 Z233 65),Z1231,(R (R Z2378 u109 109) u126 126),Z3901⟩,⟨Z513,Z1606,Z2692,Z4010⟩,⟨Z789,(R u98 Z1948 98),(R (R Z3092 u59 59) u64 64),Z4148⟩,⟨(R u82 Z1008 82),(R u98 Z2152 98),Z3613,(R u82 Z1008 82)⟩⟩,⟨⟨Z316,(R u18 Z1299 18),Z2462,(R Z3928 u76 76)⟩,⟨(R Z560 u76 76),(R u98 Z1739 98),Z2753,Z4041⟩,⟨Z818,Z2005,(R u61 Z3183 61),Z818⟩,⟨(R u18 Z1077 18),Z2205,Z3688,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1180 u95 95),Z2254,Z3787⟩,⟨Z351,Z1394,(R u98 (R u82 Z2583 82) 98),Z3959⟩,⟨Z719,(R u34 Z1811 34),(R (R Z2881 u55 55) u64 64),Z4107⟩,⟨(R u82 Z910 82),Z2047,Z3445,(R u82 Z910 82)⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z1215,Z2329,Z3858⟩,⟨(R u1 Z424 1),(R Z1441 u76 76),(R Z2645 u123 123),Z3983⟩,⟨Z777,(R u117 Z1888 117),(R (R Z2960 u123 123) u125 125),(R Z4129 u109 109)⟩,⟨Z964,Z2089,Z3539,Z964⟩⟩,⟨⟨Z275,Z1265,(R u127 Z2416 127),(R Z3908 u109 109)⟩,⟨Z520,Z1649,Z2697,(R Z4016 u126 126)⟩,⟨Z793,Z1959,Z3111,Z4154⟩,⟨(R u82 Z1012 82),(R u98 Z2161 98),Z3618,(R u82 Z1012 82)⟩⟩,⟨⟨Z328,(R u82 Z1323 82),Z2470,(R Z3933 u76 76)⟩,⟨Z588,Z1746,(R u117 Z2783 117),(R Z4049 u126 126)⟩,⟨(R Z826 u76 76),Z2009,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z826 u76 76)⟩,⟨(R u82 Z1103 82),(R Z2219 u123 123),Z3719,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1187,Z2266,Z3800⟩,⟨Z392,Z1402,Z2604,Z3966⟩,⟨(R Z723 u94 94),(R u98 Z1827 98),Z2897,(R Z4113 u126 126)⟩,⟨Z917,Z2054,Z3463,Z917⟩⟩,⟨⟨(R u1 Z211 1),Z1223,Z2333,Z3866⟩,⟨(R u65 Z446 65),(R (R (R u93 Z1494 93) u94 94) u95 95),Z2671,Z3993⟩,⟨Z781,(R u34 Z1922 34),Z2966,Z4134⟩,⟨Z970,(R (R Z2112 u97 97) u109 109),Z3559,Z970⟩⟩,⟨⟨(R Z296 u66 66),(R u93 Z1273 93),(R u127 Z2428 127),Z3914⟩,⟨Z550,(R (R Z1657 u95 95) u128 128),(R u117 Z2736 117),Z4027⟩,⟨Z797,(R (R Z1983 u47 47) u55 55),(R (R Z3118 u123 123) u128 128),(R Z4164 u126 126)⟩,⟨(R u93 Z1051 93),(R (R Z2193 u47 47) u59 59),Z3635,(R u93 Z1051 93)⟩⟩,⟨⟨Z333,(R Z1362 u31 31),(R Z2485 u128 128),(R (R Z3939 u76 76) u126 126)⟩,⟨(R Z643 u29 29),Z1766,(R u127 Z2837 127),Z4070⟩,⟨(R u18 (R u1 Z838 1) 18),Z2016,Z3324,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1115 82),Z2223,Z3729,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1153 u31 31) u55 55),Z2233,Z3760⟩,⟨Z343,Z1369,(R u117 Z2525 117),Z3949⟩,⟨(R u93 Z652 93),Z1789,(R u127 (R u117 Z2847 117) 127),(R Z4078 u126 126)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2031,Z3335,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1200,(R u61 Z2284 61),Z3829⟩,⟨Z404,Z1421,Z2623,Z3974⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1839 98),Z2912,Z4120⟩,⟨Z951,Z2059,Z3491,Z951⟩⟩,⟨⟨(R u65 Z227 65),Z1228,Z2368,Z3897⟩,⟨Z491,Z1513,Z2682,Z4000⟩,⟨Z786,(R u98 Z1942 98),(R Z3016 u126 126),(R Z4140 u126 126)⟩,⟨(R u82 Z998 82),(R u98 Z2145 98),Z3577,(R u82 Z998 82)⟩⟩,⟨⟨Z310,Z1288,(R (R Z2458 u47 47) u64 64),(R Z3921 u76 76)⟩,⟨Z557,(R u98 Z1735 98),(R (R u117 Z2750 117) u125 125),Z4038⟩,⟨Z812,Z1995,(R u63 (R u61 Z3127 61) 63),Z812⟩,⟨(R u117 (R u93 Z1064 93) 117),Z2200,Z3683,(R u117 (R u93 Z1064 93) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1176 u95 95),Z2249,Z3764⟩,⟨Z348,(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3954⟩,⟨Z671,(R Z1795 u97 97),Z2859,(R Z4104 u109 109)⟩,⟨(R u82 Z906 82),Z2043,Z3434,(R u82 Z906 82)⟩⟩,⟨⟨Z177,Z1212,(R u61 Z2295 61),Z3848⟩,⟨(R u1 Z417 1),Z1429,(R Z2641 u123 123),Z3979⟩,⟨(R Z774 u95 95),Z1852,Z2948,(R Z4125 u109 109)⟩,⟨Z961,Z2064,Z3517,Z961⟩⟩,⟨⟨(R u65 Z237 65),Z1235,(R (R Z2379 u109 109) u126 126),Z3903⟩,⟨Z515,(R (R Z1629 u31 31) u64 64),Z2693,Z4012⟩,⟨Z790,(R u98 Z1949 98),(R (R Z3093 u59 59) u64 64),Z4150⟩,⟨(R u82 Z1009 82),(R u98 Z2154 98),Z3614,(R u82 Z1009 82)⟩⟩,⟨⟨Z317,(R u18 Z1305 18),Z2463,(R Z3929 u76 76)⟩,⟨(R Z561 u76 76),(R u98 Z1740 98),Z2768,Z4043⟩,⟨Z819,Z2006,(R u61 Z3184 61),Z819⟩,⟨(R u18 Z1081 18),Z2207,Z3697,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1181 u95 95),Z2255,Z3789⟩,⟨Z352,Z1397,(R u98 (R u82 Z2586 82) 98),(R Z3960 u126 126)⟩,⟨(R Z720 u94 94),(R u34 Z1812 34),(R (R Z2883 u55 55) u64 64),Z4108⟩,⟨(R u82 Z912 82),Z2051,Z3449,(R u82 Z912 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1216,Z2330,Z3860⟩,⟨(R u1 Z426 1),(R Z1444 u76 76),(R Z2646 u123 123),Z3984⟩,⟨Z778,(R u117 Z1894 117),(R (R Z2961 u123 123) u125 125),(R Z4130 u109 109)⟩,⟨Z965,Z2093,Z3540,Z965⟩⟩,⟨⟨Z287,(R u93 Z1267 93),(R u127 Z2418 127),Z3909⟩,⟨Z522,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2699,Z4019⟩,⟨Z794,Z1971,Z3112,Z4156⟩,⟨Z1021,(R u98 Z2163 98),Z3619,Z1021⟩⟩,⟨⟨Z329,(R u82 Z1328 82),Z2474,(R Z3934 u76 76)⟩,⟨Z590,Z1751,(R u117 Z2789 117),Z4067⟩,⟨(R Z828 u76 76),Z2011,Z3317,(R Z828 u76 76)⟩,⟨(R u82 Z1108 82),(R Z2220 u123 123),Z3721,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1190,(R Z2271 u76 76),Z3813⟩,⟨Z400,Z1404,(R (R Z2615 u55 55) u59 59),Z3969⟩,⟨Z724,(R u98 Z1828 98),(R Z2906 u128 128),(R Z4114 u109 109)⟩,⟨Z935,Z2055,Z3464,Z935⟩⟩,⟨⟨(R u1 Z212 1),Z1224,Z2339,Z3875⟩,⟨(R u65 Z447 65),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2678,Z3994⟩,⟨Z782,(R u98 Z1932 98),Z2990,Z4135⟩,⟨(R u18 Z972 18),(R (R Z2115 u97 97) u109 109),Z3560,(R u18 Z972 18)⟩⟩,⟨⟨(R Z298 u66 66),(R u93 Z1274 93),(R Z2430 u109 109),Z3916⟩,⟨Z551,(R u34 (R u1 Z1666 1) 34),(R u117 Z2739 117),Z4030⟩,⟨Z805,(R (R Z1984 u47 47) u55 55),(R (R Z3119 u123 123) u128 128),(R Z4166 u126 126)⟩,⟨(R u117 Z1053 117),(R (R Z2195 u47 47) u59 59),Z3639,(R u117 Z1053 117)⟩⟩,⟨⟨Z334,(R (R Z1363 u31 31) u59 59),(R Z2486 u128 128),Z3940⟩,⟨Z645,Z1778,(R u127 Z2840 127),Z4071⟩,⟨(R u18 (R u1 Z840 1) 18),Z2019,Z3325,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1121 82),Z2228,Z3733,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1154 u31 31) u55 55),Z2236,Z3761⟩,⟨Z344,Z1375,(R Z2538 u97 97),Z3950⟩,⟨(R u93 Z656 93),Z1791,(R u127 Z2849 127),(R Z4083 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2039,Z3337,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1202,Z2285,Z3830⟩,⟨Z405,Z1424,Z2624,Z3975⟩,⟨Z752,(R u98 Z1840 98),(R u61 Z2919 61),Z4122⟩,⟨Z952,Z2060,Z3493,Z952⟩⟩,⟨⟨(R u65 Z231 65),Z1229,Z2370,Z3899⟩,⟨(R (R Z509 u66 66) u76 76),Z1515,Z2690,Z4006⟩,⟨Z787,(R u98 Z1943 98),(R Z3017 u126 126),Z4145⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3578,(R u82 Z1000 82)⟩⟩,⟨⟨Z314,(R u18 Z1290 18),(R (R Z2459 u47 47) u64 64),(R Z3923 u76 76)⟩,⟨Z558,(R u98 Z1736 98),(R (R u117 Z2751 117) u125 125),Z4039⟩,⟨Z813,Z1997,(R u63 (R u61 Z3136 61) 63),Z813⟩,⟨(R u117 Z1065 117),Z2201,Z3684,(R u117 Z1065 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1177 u95 95),Z2250,Z3774⟩,⟨Z349,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3955⟩,⟨Z701,(R Z1796 u97 97),Z2878,Z4105⟩,⟨(R u82 Z907 82),Z2045,Z3437,(R u82 Z907 82)⟩⟩,⟨⟨Z186,Z1213,(R u61 Z2296 61),Z3849⟩,⟨(R u1 Z421 1),Z1433,(R Z2642 u123 123),(R Z3980 u126 126)⟩,⟨(R Z775 u95 95),(R Z1877 u53 53),Z2958,(R Z4126 u109 109)⟩,⟨Z962,Z2065,Z3521,Z962⟩⟩,⟨⟨(R u65 Z238 65),(R Z1260 u29 29),(R (R Z2380 u109 109) u126 126),Z3906⟩,⟨Z518,(R (R Z1630 u31 31) u64 64),Z2695,Z4014⟩,⟨Z791,(R u98 Z1950 98),(R (R Z3094 u59 59) u64 64),(R Z4151 u126 126)⟩,⟨(R u82 Z1010 82),(R u98 Z2157 98),Z3616,(R u82 Z1010 82)⟩⟩,⟨⟨Z318,(R u18 Z1308 18),Z2466,(R (R Z3930 u76 76) u109 109)⟩,⟨(R Z562 u76 76),(R u98 Z1742 98),(R Z2778 u53 53),Z4046⟩,⟨Z823,Z2007,(R u61 Z3187 61),Z823⟩,⟨(R u18 Z1083 18),Z2209,Z3706,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1182,Z2257,Z3791⟩,⟨Z353,Z1400,(R u98 (R u82 Z2587 82) 98),Z3962⟩,⟨(R Z721 u94 94),(R u34 Z1813 34),(R (R Z2884 u55 55) u64 64),Z4110⟩,⟨(R u82 Z914 82),Z2052,Z3460,(R u82 Z914 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1217,Z2331,Z3861⟩,⟨(R u65 Z437 65),(R Z1446 u76 76),Z2647,Z3987⟩,⟨Z779,(R (R Z1900 u97 97) u109 109),(R (R Z2964 u123 123) u125 125),(R Z4131 u109 109)⟩,⟨Z966,Z2100,Z3542,Z966⟩⟩,⟨⟨Z288,(R u93 Z1268 93),(R u127 Z2425 127),Z3911⟩,⟨Z529,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u117 Z2732 117),(R Z4024 u109 109)⟩,⟨Z795,(R (R Z1979 u47 47) u55 55),Z3113,(R Z4157 u126 126)⟩,⟨Z1023,Z2170,Z3620,Z1023⟩⟩,⟨⟨Z331,(R u82 Z1329 82),(R Z2482 u128 128),(R Z3936 u76 76)⟩,⟨Z618,Z1754,(R Z2805 u126 126),Z4068⟩,⟨(R u18 (R u1 Z833 1) 18),Z2013,Z3321,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1109 82),(R Z2221 u123 123),Z3722,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1191,(R Z2273 u76 76),Z3823⟩,⟨Z401,Z1406,(R (R Z2616 u55 55) u59 59),Z3970⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1836 98),(R Z2907 u128 128),Z4115⟩,⟨Z948,Z2056,Z3465,Z948⟩⟩,⟨⟨(R u65 Z221 65),Z1225,Z2341,Z3881⟩,⟨(R u65 Z449 65),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2679,Z3996⟩,⟨Z783,(R u98 Z1936 98),Z2994,Z4137⟩,⟨(R u18 Z982 18),Z2117,Z3561,(R u18 Z982 18)⟩⟩,⟨⟨Z300,Z1277,Z2435,(R Z3917 u126 126)⟩,⟨Z554,(R u34 (R u1 Z1668 1) 34),(R u117 Z2745 117),(R Z4033 u126 126)⟩,⟨Z806,Z1985,(R (R Z3120 u123 123) u128 128),(R Z4167 u126 126)⟩,⟨(R u93 Z1057 93),(R (R Z2196 u47 47) u59 59),Z3641,(R u93 Z1057 93)⟩⟩,⟨⟨Z335,(R (R Z1364 u31 31) u59 59),(R Z2487 u128 128),Z3942⟩,⟨Z646,Z1779,(R u127 Z2841 127),Z4073⟩,⟨(R u82 (R u65 Z859 65) 82),Z2020,Z3327,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1126 u94 94),Z2229,Z3735,(R Z1126 u94 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
