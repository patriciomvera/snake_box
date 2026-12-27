import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1353263 : Store4 := (node (node (node (node (node (lf 155655) (lf 7046832169) (lf 7852499029) (lf 3391803)) (node (lf 87420906365067) (lf 106114751783057) (lf 1827023) (lf 113259361976336)) (node (lf 101715094462613) (lf 136901614297241) (lf 1941613) (lf 1335386)) (node (lf 53328528777233) (lf 7047159881) (lf 942139) (lf 13825253454))) (node (node (lf 10134560903) (lf 58827026554891) (lf 14161600663) (lf 3342663)) (node (lf 7674566190327676371080) (lf 133602945179827) (lf 1013430876934635680) (lf 10201284632)) (node (lf 32437673631771) (lf 4094124059) (lf 1657386792527921200) (lf 102266795671606)) (node (lf 106113677893777) (lf 5167996941) (lf 3285391) (lf 133055940280416))) (node (node (lf 92919001391241) (lf 1360113478899417126) (lf 16711950553) (lf 3359079)) (node (lf 29139004497941) (lf 16443187381) (lf 131407277777063) (lf 10469720092)) (node (lf 86322065875085) (lf 1441187618644951072) (lf 134706483585203) (lf 12482986042)) (node (lf 1400995) (lf 8781650092566125297862) (lf 3211543) (lf 1400995))) (node (node (lf 9887797121270329483274) (lf 35737416622125) (lf 53332555817045) (lf 3375481)) (node (lf 87421443301511) (lf 35737953558581) (lf 136905372803303) (lf 10604027934)) (node (lf 999887088878010510) (lf 1745091) (lf 2039929) (lf 136352327729216)) (node (lf 100617059377319) (lf 132505178595529) (lf 3162407) (lf 100617059377319)))) (node (node (node (lf 1335431) (lf 12416589993) (lf 14832836821) (lf 3440961)) (node (lf 96217938927759) (lf 132503030833297) (lf 53332287299617) (lf 9664544784)) (node (lf 119309428007061) (lf 106115288604825) (lf 15906480301) (lf 1335402)) (node (lf 53330676293649) (lf 15638012103) (lf 16443613405) (lf 133054732320846))) (node (node (lf 11208351879) (lf 102816082649227) (lf 118761350283414) (lf 3539279)) (node (lf 7674638256168252833928) (lf 133602945163411) (lf 133056142262434) (lf 131951596797976)) (node (lf 50031738740763) (lf 12550815914) (lf 132507191877809) (lf 113261912113206)) (node (lf 123705863905425) (lf 15906480331) (lf 3449251) (lf 16241279077))) (node (node (lf 1138699) (lf 97318524510375) (lf 16711884953) (lf 3342697)) (node (lf 954862087250813074) (lf 1396146674501828646) (lf 127008828350631) (lf 131951865233436)) (node (lf 990879889489084564) (lf 12953452704) (lf 134156727763122) (lf 131953878499386)) (node (lf 1384611) (lf 8781650092016033906830) (lf 3359007) (lf 1384611))) (node (node (lf 112710479126669) (lf 62125695688721) (lf 12839352759550854397980) (lf 3539321)) (node (lf 10268893319) (lf 66524279136281) (lf 136904835915945) (lf 133051511095326)) (node (lf 18144022470673) (lf 116561924391106) (lf 1693419988130136120) (lf 1597530)) (node (lf 127004935774343) (lf 123709085556881) (lf 3440943) (lf 127004935774343)))) (node (node (node (lf 1597579) (lf 15637881001) (lf 16443416725) (lf 3547567)) (node (lf 113811198697607) (lf 132504104607889) (lf 1585320401054597152) (lf 85772107743256)) (node (lf 6789122479188201341064) (lf 7084382990303170461848) (lf 16175194287) (lf 16643981347)) (node (lf 88521357598865) (lf 15638012041) (lf 1933532) (lf 15435874394))) (node (node (lf 13356032135) (lf 4094042157) (lf 66526963769429) (lf 3318163)) (node (lf 10403094675) (lf 1482805) (lf 958565) (lf 10469269532)) (node (lf 102814874558603) (lf 35738222026781) (lf 1085498367919587504) (lf 126456051843126)) (node (lf 8265006124671624773784) (lf 14832738445) (lf 3383707) (lf 136354877866086))) (node (node (lf 5033517067) (lf 131403519221903) (lf 136904298930377) (lf 3441009)) (node (lf 17044108140551) (lf 101717107957927) (lf 1071984270166769830) (lf 95668115193886)) (node (lf 1302559) (lf 811075) (lf 16712114419) (lf 13087801408)) (node (lf 1482921) (lf 62128917192783) (lf 3490079) (lf 1482921))) (node (node (lf 25840603766799) (lf 62126769446929) (lf 123709890863261) (lf 3383707)) (node (lf 12282159251) (lf 106115288719541) (lf 132506789159081) (lf 12215148598)) (node (lf 35736342749209) (lf 15503794375) (lf 136905641107641) (lf 1597546)) (node (lf 127005875298439) (lf 132505178546321) (lf 3244337) (lf 127005875298439)))) (node (node (node (lf 1105927) (lf 32438747504683) (lf 14967054535) (lf 3260741)) (node (lf 82209907429036952849072140) (lf 8855301943827497287824) (lf 1013431976714764496) (lf 102264782405656)) (node (lf 7969822190145161576584) (lf 9150449853405299277976) (lf 1080995317645164718) (lf 11677679662)) (node (lf 123705863954577) (lf 58829979639883) (lf 3187075) (lf 16643981402))) (node (node (lf 84122371432583) (lf 15906218125) (lf 15101272277) (lf 3490145)) (node (lf 14161207443) (lf 7852236853) (lf 1612345848116297766) (lf 105563585773596)) (node (lf 1286173) (lf 1581121) (lf 1990771) (lf 136351656640566)) (node (lf 352291) (lf 1504246261309063182) (lf 3293453) (lf 136355548954736))) (node (node (lf 11476787339) (lf 1071953480082866318) (lf 6241869899) (lf 3539313)) (node (lf 10256632912558071889926) (lf 101167352135830) (lf 66527500755017) (lf 13087522846)) (node (lf 88521357615247) (lf 1859779) (lf 16443662517) (lf 12885729344)) (node (lf 56628540153895) (lf 62128917192721) (lf 3227941) (lf 56628540153895))) (node (node (lf 43433863536651) (lf 132503030849709) (lf 1008927826794610844) (lf 95667175669776)) (node (lf 12282159239) (lf 106115288719513) (lf 1117020816129196200) (lf 1597603)) (node (lf 53330676293663) (lf 15503777927) (lf 136905573990584) (lf 16643981379)) (node (lf 1384489) (lf 1089987672217763986) (lf 3424567) (lf 1384489))))) (node (node (node (node (lf 9518817198302440800262) (lf 11879653543) (lf 14564368595) (lf 3277117)) (node (lf 96216999387275) (lf 132504104607919) (lf 1826975) (lf 9664413712)) (node (lf 101715631349911) (lf 106115288703129) (lf 13429720636300764741676) (lf 15033720928)) (node (lf 53330676293661) (lf 5973286921) (lf 876635) (lf 126457662455886))) (node (node (lf 11208302727) (lf 90068884532266470469812234) (lf 14966907031) (lf 3359055)) (node (lf 7674638247921714299016) (lf 133603213615283) (lf 1859683) (lf 123155503644696)) (node (lf 50029859676187) (lf 3959775259) (lf 1657386792527724592) (lf 105565330604086)) (node (lf 123705863938193) (lf 6241755149) (lf 3293443) (lf 136354475212896))) (node (node (lf 110511187435657) (lf 1360113478899417102) (lf 15101272217) (lf 3424615)) (node (lf 86321931657363) (lf 1499191) (lf 128108608413863) (lf 123155772080156)) (node (lf 121506572230805) (lf 106115288670369) (lf 133605898215603) (lf 123157785346106)) (node (lf 1466531) (lf 8191291231262545068174) (lf 3424537) (lf 1466531))) (node (node (lf 9887797121271134789642) (lf 35737416622121) (lf 53332555816989) (lf 3424633)) (node (lf 100615985504407) (lf 35737953558569) (lf 132506789404873) (lf 126454441230366)) (node (lf 999886538786652302) (lf 1679561) (lf 66527500640313) (lf 13825065027)) (node (lf 96218610196615) (lf 123709085573265) (lf 3211559) (lf 96218610196615)))) (node (node (node (lf 1597575) (lf 11879653513) (lf 16443449557) (lf 3473729)) (node (lf 113811198697611) (lf 106114751733905) (lf 1585320401323098192) (lf 131951059927056)) (node (lf 101715631349897) (lf 136902151184553) (lf 131957301805228) (lf 16107044899)) (node (lf 88521357631641) (lf 14564335817) (lf 16376496348) (lf 136353267253326))) (node (node (lf 13355835527) (lf 783720904639398026) (lf 122060287819926) (lf 3211609)) (node (lf 1204243) (lf 133603213598867) (lf 827491) (lf 133051108442136)) (node (lf 85232590957988797898440714) (lf 12550815898) (lf 132507057856689) (lf 12214550582)) (node (lf 123708011454617) (lf 14832771277) (lf 3482023) (lf 16643981413))) (node (node (lf 2885804043) (lf 97318524510351) (lf 136904298930389) (lf 3178861)) (node (lf 954862087519248530) (lf 1396146674501828630) (lf 1071984270166999238) (lf 136349911810076)) (node (lf 990879889489084556) (lf 106115221553312) (lf 133605831098546) (lf 133053390143546)) (node (lf 1417379) (lf 1712209) (lf 3408159) (lf 1417379))) (node (node (lf 918828891648401546) (lf 62126769446957) (lf 15101305045) (lf 3187075)) (node (lf 12282175639) (lf 66524816023605) (lf 128108608430249) (lf 136350046027806)) (node (lf 35736342749213) (lf 1630279) (lf 1693419987324829752) (lf 15033983072)) (node (lf 100617059360903) (lf 132505178579089) (lf 3457327) (lf 100617059360903)))) (node (node (node (lf 1335443) (lf 15637749897) (lf 9003002018649834406036) (lf 3178821)) (node (lf 113811198828687) (lf 8855301943827497320616) (lf 12986944727638820388896) (lf 86871619387416)) (node (lf 7969714099905612644488) (lf 9150449853405433594008) (lf 16040911055) (lf 16644333688)) (node (lf 106113677910169) (lf 8560262142083443769480) (lf 1958111) (lf 868442))) (node (node (lf 7305658333200028598407) (lf 11879686315) (lf 66526963769417) (lf 3375457)) (node (lf 12013707411) (lf 4094074931) (lf 1892455) (lf 10940022812)) (node (lf 102815008776339) (lf 35738221977629) (lf 1085498367919390896) (lf 12214681654)) (node (lf 8265006124671624773776) (lf 15906480269) (lf 3178761) (lf 16107044970))) (node (node (lf 9597722763) (lf 131403384971431) (lf 123709622395033) (lf 3457393)) (node (lf 30238650343447) (lf 101717107957911) (lf 1071983720075411622) (lf 100066161770526)) (node (lf 1288047087694594070) (lf 1630403) (lf 136905641320661) (lf 113262583201856)) (node (lf 1482925) (lf 53331750412305) (lf 3522847) (lf 1482925))) (node (node (lf 43432789811215) (lf 91882494582086001678942224) (lf 15101304989) (lf 83572547584016)) (node (lf 100615985488007) (lf 101717107974297) (lf 136904835670185) (lf 12482723875)) (node (lf 53328528793625) (lf 13490512007) (lf 136904835801273) (lf 16107044931)) (node (lf 6715398561535624495238) (lf 8265082710607389065360) (lf 3162419) (lf 6715398561535624495238)))) (node (node (node (lf 2617319431) (lf 58827026571307) (lf 14967054487) (lf 3293509)) (node (lf 82209907429036952849072136) (lf 1466419) (lf 1013431976714764448) (lf 105563317338136)) (node (lf 1269787) (lf 1531963) (lf 1974385) (lf 123156980039726)) (node (lf 123708011454623) (lf 112163810721930) (lf 3195139) (lf 126458870415456))) (node (node (lf 92919001325703) (lf 1433647) (lf 16711885013) (lf 3514795)) (node (lf 12013756563) (lf 12416622771) (lf 1612345848116068390) (lf 10469531676)) (node (lf 51131384569883) (lf 35738222010417) (lf 7852679219) (lf 105565599039546)) (node (lf 417827) (lf 1504246261309030414) (lf 3457297) (lf 417827))) (node (node (lf 13624270987) (lf 1071953480082833550) (lf 6241869851) (lf 3309941)) (node (lf 87421443301523) (lf 101167352037526) (lf 66527500754985) (lf 113260301500446)) (node (lf 122606352326811) (lf 696393) (lf 16712114389) (lf 12885770304)) (node (lf 56628540203047) (lf 123709085573325) (lf 3260709) (lf 56628540203047))) (node (node (lf 43432789794823) (lf 106114751783081) (lf 1843423) (lf 100065222246416)) (node (lf 6715326495144419672198) (lf 136902151184567) (lf 1117024664621220008) (lf 13825064995)) (node (lf 35736342732825) (lf 8486430125394151096454) (lf 136904768684216) (lf 16644595832)) (node (lf 3288670247) (lf 1744981) (lf 3473719) (lf 3288670247))))) (node (node (node (node (lf 1138823) (lf 12416524455) (lf 14832804051) (lf 3350935)) (node (lf 87420906365063) (lf 106114751766673) (lf 14966972575) (lf 123154966773776)) (node (lf 119307817394327) (lf 136902151184565) (lf 16175177933) (lf 15436374118)) (node (lf 53328528744465) (lf 14027399367) (lf 876603) (lf 13825294414))) (node (node (lf 13355786375) (lf 102816082665643) (lf 122060287918278) (lf 3457359)) (node (lf 7674638256168252850316) (lf 102816619585683) (lf 106994141370980030466244642) (lf 126454038577176)) (node (lf 50029859659795) (lf 11584825526706189451290) (lf 1657386792259289136) (lf 12214362166)) (node (lf 123708011454621) (lf 14027432139) (lf 3326211) (lf 868453))) (node (node (lf 110512261177481) (lf 1360113478899384334) (lf 16711885001) (lf 3457383)) (node (lf 99516339658901) (lf 31339772698647) (lf 131407143526599) (lf 10469810204)) (node (lf 720662262378037388) (lf 12953518256) (lf 134156727894226) (lf 12483076154)) (node (lf 1859747) (lf 8781587041621250719886) (lf 3244315) (lf 1859747))) (node (node (lf 86321394720907) (lf 35737416622097) (lf 53332555767837) (lf 3449251)) (node (lf 10671562903) (lf 35737953558553) (lf 132506789404841) (lf 10604068894)) (node (lf 1318945) (lf 1745097) (lf 1693419988130267224) (lf 13826023502)) (node (lf 127005338443943) (lf 132505178595473) (lf 3309867) (lf 127005338443943)))) (node (node (node (lf 1204363) (lf 15637815465) (lf 16443482325) (lf 3506497)) (node (lf 96217938911367) (lf 132504104607913) (lf 1585320401323098144) (lf 133050571571216)) (node (lf 119309428072601) (lf 136902151184537) (lf 16175194343) (lf 16107462768)) (node (lf 88521357631633) (lf 15638077641) (lf 1999084) (lf 15033172058))) (node (node (lf 11208417415) (lf 4094009387) (lf 122059885166742) (lf 3277145)) (node (lf 1812127763) (lf 8929043885775664726162) (lf 860261) (lf 136349643374616)) (node (lf 102815008792731) (lf 12550750362) (lf 132507057660081) (lf 123157516910646)) (node (lf 123708011454609) (lf 15906513101) (lf 3514795) (lf 15435907174))) (node (node (lf 2885902347) (lf 131403519221931) (lf 123709622493337) (lf 3285391)) (node (lf 1237015) (lf 1396146674501730326) (lf 1071984270166999206) (lf 10603487262)) (node (lf 990878240020267148) (lf 581699) (lf 2007157) (lf 136351925076026)) (node (lf 1482915) (lf 53331750412365) (lf 3440927) (lf 1482915))) (node (node (lf 918828892453707914) (lf 35737416572945) (lf 123709890928797) (lf 3219847)) (node (lf 100615985488019) (lf 66524816023593) (lf 136905372803273) (lf 11678277678)) (node (lf 53328528793629) (lf 12027736542807803314182) (lf 136905641238745) (lf 15436636262)) (node (lf 127005875364007) (lf 132506252353737) (lf 3506479) (lf 127005875364007)))) (node (node (node (lf 1597587) (lf 8560118009301034123400) (lf 14967054547) (lf 3195205)) (node (lf 7600842263877932630150) (lf 8855234388183685070992) (lf 123710025212113) (lf 10939990040)) (node (lf 7969822190145161576596) (lf 9150418326558640242840) (lf 16040911023) (lf 105564793733166)) (node (lf 123705863954585) (lf 50033081294923) (lf 1949918) (lf 16107044954))) (node (node (lf 9740205152083120300038) (lf 15906218155) (lf 66526963769369) (lf 3440993)) (node (lf 10403111059) (lf 7852171315) (lf 57731273252903) (lf 100066027552796)) (node (lf 102815008776331) (lf 35738221912093) (lf 1085498367650955440) (lf 131953610063926)) (node (lf 8265006124671624741008) (lf 44535523106831) (lf 3227913) (lf 16241279082))) (node (node (lf 10403029131) (lf 792729753094504590) (lf 136903761928345) (lf 3482023)) (node (lf 30238650327059) (lf 100617327796375) (lf 1908841) (lf 102265185058846)) (node (lf 1288047087694594062) (lf 1663171) (lf 136905641320629) (lf 12885639232)) (node (lf 98967590600866) (lf 62127843434513) (lf 3178789) (lf 98967590600866))) (node (node (lf 43433863553039) (lf 106114751783085) (lf 14832803997) (lf 85771570872336)) (node (lf 10671546503) (lf 136901614297269) (lf 1117024664621465800) (lf 12483584058)) (node (lf 35736342749201) (lf 15503843527) (lf 136905574121688) (lf 16107724912)) (node (lf 8486285992611741450374) (lf 16309199059) (lf 3277107) (lf 8486285992611741450374)))) (node (node (node (lf 2617434119) (lf 32438747488267) (lf 14967005383) (lf 3342661)) (node (lf 114909770817679) (lf 92487031319405306755432466) (lf 1013431976714698912) (lf 13087473688)) (node (lf 17044376608787) (lf 33539064422427) (lf 62129454063665) (lf 11677810734)) (node (lf 88521223381137) (lf 1679437) (lf 3219847) (lf 15033253984))) (node (node (lf 110511187370119) (lf 26941189316623) (lf 14564368537) (lf 3539297)) (node (lf 14161240211) (lf 12148170901) (lf 131407277777123) (lf 13087506460)) (node (lf 85837127663781805736280076) (lf 1441187618913452064) (lf 134706483716307) (lf 13087752250)) (node (lf 811043) (lf 1504245711217672206) (lf 3490065) (lf 811043))) (node (node (lf 11476885643) (lf 1071952929991475342) (lf 6107521051) (lf 3342709)) (node (lf 100615582834835) (lf 100617260679318) (lf 66528037642281) (lf 10603937822)) (node (lf 999887088878043286) (lf 11953940565911115726914) (lf 16712114357) (lf 131954281152576)) (node (lf 88859811084653856798556166) (lf 132505178595533) (lf 3309861) (lf 88859811084653856798556166))) (node (node (lf 43433863536647) (lf 97318524493969) (lf 15101321423) (lf 102264245534736)) (node (lf 1253401) (lf 101717107875993) (lf 7315742819) (lf 13825761358)) (node (lf 53328528777241) (lf 1646665) (lf 942187) (lf 13825163342)) (node (lf 3825541159) (lf 6241853525) (lf 3506487) (lf 3825541159))))) (node (node (node (node (lf 1204359) (lf 15637749927) (lf 16443416787) (lf 3375425)) (node (lf 96216999387271) (lf 132504104607917) (lf 1843297) (lf 126453501706256)) (node (lf 101715631349909) (lf 136901614280857) (lf 16175177901) (lf 868387)) (node (lf 53330676293657) (lf 14564270279) (lf 745531) (lf 131955220676686))) (node (node (lf 10134610055) (lf 102815948431499) (lf 122060287918230) (lf 3490127)) (node (lf 7674638256168252850312) (lf 133603213631667) (lf 126459072495778) (lf 10201415704)) (node (lf 50029859659787) (lf 102816351084699) (lf 132507192107185) (lf 13087719478)) (node (lf 106113677861009) (lf 14832738507) (lf 3350935) (lf 16107044965))) (node (node (lf 900812294115631238) (lf 1360112928808026126) (lf 14564270233) (lf 3211625)) (node (lf 117108525703317) (lf 11437233557518980268054) (lf 131407143526567) (lf 10469851164)) (node (lf 8117288054694580748428) (lf 12953518240) (lf 134156727894194) (lf 12483117114)) (node (lf 10773348927599370633250) (lf 8781650092566125265038) (lf 3391773) (lf 10773348927599370633250))) (node (node (lf 95118293082253) (lf 62126769446959) (lf 53332555702301) (lf 3473785)) (node (lf 100615582834823) (lf 66524816023607) (lf 136904835915977) (lf 131951999451166)) (node (lf 18144022470681) (lf 1745101) (lf 1693419988130267192) (lf 737347)) (node (lf 127005875314855) (lf 132506252353741) (lf 3359023) (lf 127005875314855)))) (node (node (node (lf 1335435) (lf 12416524425) (lf 14832803989) (lf 3522881)) (node (lf 113810124955783) (lf 132503030800529) (lf 1585320401323032608) (lf 136349106503696)) (node (lf 119309428007049) (lf 136901614182553) (lf 16175194319) (lf 16241680498)) (node (lf 106113677910173) (lf 15638143177) (lf 1999068) (lf 827482))) (node (node (lf 13355901063) (lf 3020251149) (lf 1777753) (lf 3244381)) (node (lf 3422740499) (lf 8929061900174174208146) (lf 893029) (lf 86871887822876)) (node (lf 102814874558611) (lf 102816283967642) (lf 1085498367919587536) (lf 12214640694)) (node (lf 8264866511433774596240) (lf 15906611405) (lf 3547567) (lf 131956831289446))) (node (node (lf 5033385995) (lf 97318524477583) (lf 136903762026649) (lf 3375473)) (node (lf 17044108140563) (lf 1396146124410372118) (lf 1044962122311188646) (lf 10940039198)) (node (lf 990879889489035404) (lf 614467) (lf 13724904574675183108148) (lf 12885450816)) (node (lf 1417385) (lf 53331750412361) (lf 3473695) (lf 1417385))) (node (node (lf 1171471) (lf 62126769446953) (lf 15101305037) (lf 3416479)) (node (lf 10671546515) (lf 66524816023577) (lf 136905372803241) (lf 12214255651)) (node (lf 18144022437905) (lf 13893181639) (lf 136905641238713) (lf 868419)) (node (lf 127005338427527) (lf 123709085524113) (lf 3522863) (lf 127005338427527)))) (node (node (node (lf 873787397950750854) (lf 1400875) (lf 14564352151) (lf 3227973)) (node (lf 1187857) (lf 8855301943827497320592) (lf 123709890896033) (lf 100065759117336)) (node (lf 7969822186296669536392) (lf 9150449853405433495704) (lf 16040714415) (lf 13087653934)) (node (lf 106113677910161) (lf 58829174317131) (lf 3162371) (lf 16241279066))) (node (node (lf 9740205152083657170950) (lf 15906250925) (lf 12691900403601361141784) (lf 3473761)) (node (lf 12013723795) (lf 4094107701) (lf 1612345848116297798) (lf 102265050841116)) (node (lf 711654513434574986) (lf 11658617006051033448476) (lf 1085497268139327664) (lf 133053121708086)) (node (lf 319523) (lf 1504246261309063238) (lf 3244301) (lf 16643981418))) (node (node (lf 10403045515) (lf 1071953480082866342) (lf 9150593986187708924056) (lf 3506545)) (node (lf 30238650327047) (lf 101167352135846) (lf 66528037642343) (lf 105563719991326)) (node (lf 1288047087694561294) (lf 1728707) (lf 16443662549) (lf 123158187999296)) (node (lf 1368103) (lf 53331750395921) (lf 3195173) (lf 1368103))) (node (node (lf 43432789794827) (lf 97318524526737) (lf 14832738461) (lf 86871082516496)) (node (lf 12282224791) (lf 106115288719529) (lf 1080992019110232232) (lf 12886237248)) (node (lf 53328528793617) (lf 13893165191) (lf 136905574121656) (lf 16241942642)) (node (lf 8486322021408760414342) (lf 16309182611) (lf 3359031) (lf 8486322021408760414342)))) (node (node (node (lf 4765048839) (lf 58827831894059) (lf 14967005335) (lf 3211591)) (node (lf 6493974569610265067656) (lf 102816619602099) (lf 1013431976446263456) (lf 113259898847256)) (node (lf 17044376608779) (lf 4094124075) (lf 1657386792527921232) (lf 131953073193006)) (node (lf 106113677893785) (lf 6241755211) (lf 3227907) (lf 131956428636256))) (node (node (lf 110512261111943) (lf 11142049619144025096206) (lf 15101272265) (lf 3260771)) (node (lf 14161436819) (lf 16443154611) (lf 128108608643271) (lf 113260167282716)) (node (lf 121506840682651) (lf 1441187618913386528) (lf 134706483716275) (lf 113262180548666)) (node (lf 1368227) (lf 131405532684431) (lf 3522833) (lf 1368227))) (node (node (lf 13624369291) (lf 1450033) (lf 1810525) (lf 3252619)) (node (lf 10268893331) (lf 1515577) (lf 108807456308923179341512744) (lf 123155906297886)) (node (lf 999887088878043278) (lf 1646787) (lf 1117027414004367540) (lf 133053792796736)) (node (lf 88859811120682653817520134) (lf 123709085573321) (lf 3326245) (lf 88859811120682653817520134))) (node (node (lf 43433863667727) (lf 132503030849705) (lf 15101321375) (lf 105562780467216)) (node (lf 84626873552489231146975240) (lf 136901614297257) (lf 7181262891) (lf 737315)) (node (lf 35736342732817) (lf 5973286983) (lf 942171) (lf 123159127523406)) (node (lf 2751782921) (lf 7852466261) (lf 3522871) (lf 2751782921))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6e34282690e35 0x1c52257c4af0a05 0x19fa281c26904e2 0x140e281867904ce) (w 0x190233cc38b06d1 0x19c42e446418ce2 0x54c3ddc6070e2b 0x1efe33285e88f7b)) (q (w 0x1f063cd84d70f45 0x135c3e1c4350d49 0x1f1e33886068f8b 0x1ee43cf84350d51) (w 0x183e2d7860e8f93 0x1ec63d887c30f35 0x17441a085ad0c19 0x1f2e08d832a8f87))) (q (q (w 0x18243e6c6650cc5 0x19423e8c5670f9f 0x115a328c6630cca 0x111c1b447d38716) (w 0x1f5e33885e68fab 0x18d23ecc7150cc1 0x1244331c6630cca 0x12423eec5690fb7)) (q (w 0x135c2b247df82f2 0x1f8638a86328acb 0x18c42ee47e382ae 0x1f961ae81c70c36) (w 0xb62322c5ab0c89 0x1f1c2f347e7840a 0x1fa610384fa8f8f 0x152a3f5c3a50cf1)))) (q (q (q (w 0x16bc2e947ed8176 0x16f631d85bc8ba7 0x46c3f7c2170659 0x17242f381550486) (w 0x99c1a045b18b62 0x1e5423186c88b93 0x17ac32a85ce8bcf 0x1fce074842a8fe3)) (q (w 0x1fd62c185850e81 0x5e43fbc12902a9 0x1b5410f82428ff3 0x5d434247fb8da2) (w 0x158c29247fd82f2 0x18cc32783410922 0xaac00b45638c0e 0x19ac2f947ff8386))) (q (q (w 0x200607b81628be7 0x10aa401c2e70591 0x7d2402c3850716 0xda2403c03106e2) (w 0x1fc40aa480987ba 0x552406c2471017 0x17ac2d585cf0f96 0x5cc0698156901f)) (q (w 0x204e11a858c9023 0x75240ac4490af5 0x114c24f48178606 0x167431584369033) (w 0x11f428b85948b3b 0x206e07281608c57 0x183440ec63b0c71 0x1892410c48f103f))))) (q (q (q (q (w 0xa341a546258caa 0x20961f6849e9047 0x17b4313c63b0c4d 0x16a62d485f8904f) (w 0x1802414c7e1091d 0x1c0400b46018cde 0x4bc09887018ed2 0x1bdc00b482b8e82)) (q (w 0x1dac00b46f78ea2 0x1bd400b47038e06 0xf7c1b446f58e7a 0x126c24f846f08d6) (w 0x20b61ba83c08e7b 0x20be237846b06d1 0x20c62c882370691 0x1f5240bc309102d))) (q (q (w 0x16ac2f547d5887a 0x20ce30582450bd7 0x17da1edc3db06d1 0x20d630385f78ce2) (w 0xb3441bc5ad0bf9 0x16a42e648398ba2 0x174441b82ce9077 0x1c9c3788016906f)) (q (w 0x16be2d785ee8de3 0x16522f7c2750691 0x16b42e847278a2a 0xa742d085f48b5b) (w 0x184c1ae45a18bb6 0x7040e183288ba3 0x169c2ef4817902e 0x15c12e45a7838e)))) (q (q (q (w 0x4cc06d815c8bbf 0x20f62a8857881b7 0xca241fc47b0b29 0xca2420c3450466) (w 0xb72421c32b00ba 0x1c02422c1bf0386 0x10b2423c1350266 0xd12424c35306ae)) (q (w 0x15442a3484b8506 0x213e23e8594909b 0x18cc311c6710c45 0x214624783bb0ce3) (w 0x173a429c5510ae9 0x215e1dd88558c4a 0x17e242cc5050a65 0xa1c1a445f98f7e))) (q (q (w 0xd742ce86148f7f 0x1d1c2c387928b3b 0xd6426947f58fea 0x135c25d485b86a6) (w 0x1f0e3e181568977 0x164c11485df0659 0x1bb438b80168bbf 0x212442280168ddb)) (q (w 0x103c0a180ca8e2f 0x1bf400b41438162 0xaf4065440f8eca 0x1b0c091878c857b) (w 0x9143f881568dfb 0x7d60df81f4908b 0x14cc298838d09f1 0x217e14f832890bb)))))) (q (q (q (q (q (w 0x218606e82a505b1 0xe2e1c5838f0a69 0xc4a431c5ab0ca5 0xc52189c31703a2) (w 0xd0218bc1cf03a6 0x62c0ae486584ca 0x76c3c8418b81ca 0xa6c19448678e56)) (q (w 0x198c2494869842e 0x21ae15d832a8927 0x1754436c66b0b2d 0x884437c1c70006) (w 0x214341421b8436 0x10d42b44221908e 0x90c3e3833e90e3 0x16642cb80028f8f))) (q (q (w 0xb9417386ac8b2f 0x21ce14683448b33 0x91a43ac3e106d1 0xba42b4487783b6) (w 0x21c6174887090f3 0xfca249c4350926 0x21ee2988533071a 0x182a43ec2e70681)) (q (w 0x103423c45ab8b56 0x16ae2d5865290ff 0x157a329c54d0b1d 0x20d416548818816) (w 0x221617b83449107 0x1642296c52d0a15 0x138c29748878a02 0x222e0ed82c89113)))) (q (q (q (w 0x148a446c40d0b21 0x14d43ae488f84be 0x1c7c132868a9123 0x224e11d82670e3f) (w 0x1d8238fc5030e3d 0x1994321489585d2 0x1f9e3f381f48c87 0x225e28983750791)) (q (w 0x10b2416c5131059 0xda244cc02d0062 0xc41e1489b8812 0xdbc1e0489d8052) (w 0x14cc10684f8913f 0x10fc1b448a18a5e 0xddc21648a38872 0x229e2288368914b))) (q (q (w 0xa5a454c1cf0631 0xc4214bc299039e 0x84427b42998576 0xf6a455c5750af2) (w 0x24c1e443db87be 0x1f9c16e43df8a2e 0x1a7434a8016915b 0x74c14a83488d2b)) (q (w 0x21b430948af83a2 0x129a309c35d0006 0x72400b486d8a2a 0x94612883488393) (w 0xd241a382090629 0xfb61f683689163 0xb72251c4a30a8d 0x6640af48b3854e))))) (q (q (q (q (w 0x1141b448b58102 0x22de1ec8490808b 0xcaa31dc63b0cad 0x1f543f948b9854e) (w 0x22ee20685448fe7 0x13ce27984450ae9 0x22f62ba82110af1 0x71a41ac8350681)) (q (w 0xad429d85a18b42 0x14ee2c18794856b 0x22fe1d583b10145 0x23060a987e10919) (w 0x55a461c2a70a95 0x157a41dc2cb1076 0x14c2462c2bf0a82 0x138429a48c7851a))) (q (q (w 0x67c1a348c98b26 0x114c22683689197 0x233e26a8534919b 0xfb2225c44b114d) (w 0xafc19443e787ce 0x5543f0849087db 0x234603983d3114f 0x135c21a87db0ad5)) (q (w 0x12041ba842c8fb7 0x23560c8816091a7 0x151a31cc63b0c71 0xf4428f463b854e) (w 0x23661e7849091af 0xd7246dc20303e9 0xf2c247461d8c3a 0x147e328851e91bb)))) (q (q (q (w 0x109a2ffc6110bfd 0xd1a46fc425005e 0xdec21248e18356 0x10bc21248e391be) (w 0x1f863f0815491cb 0x7d2473c3d10a45 0x23a616b82d9005a 0xb5a25bc4d7096d)) (q (w 0x8142bd48eb85ee 0xd72476c4e9099a 0x1fa426946178c2e 0x13842ba47e98996) (w 0x23c62a8858c91df 0x13da2c5c5510b15 0x3ac22b48f3840e 0xd7247ac425085a))) (q (q (w 0x14fc194461b8c36 0x19c424748f78b1a 0xf4c0bb80730772 0x23ee22c83b891f3) (w 0xeea209c0c70825 0x4b419546278c4e 0x23fe108834491fb 0x240624083750849)) (q (w 0xeea481c07302a9 0xb941a0490586d6 0xb6401682d6920f 0x1cc42b81549213) (w 0x242e17d857890af 0x129a15ec0b30579 0x70c15744a7838a 0x7ce0df81f2855f))))))) (q (q (q (q (q (q (w 0xab2254c1c50951 0xd5c1fc42ad8386 0x8ae0e0822a87f3 0xdea0fbc1bf03ed) (w 0xd541cd437b86a6 0xd561aa87ea8737 0x1c7a3f5c4811059 0x12141ef471f8672)) (q (w 0x12160e2886c87bf 0x137a403c1bf100d 0x12c42a744df895a 0xdb61a6836c8a9f) (w 0xa72111c1b90445 0x6dc0ef429d8376 0x7760db81dc83bf 0x22920dec1bd0949))) (q (q (w 0x11fc45a44a58902 0x1cf623e873c905b 0x86a15ac4b10569 0x168c001421b8372) (w 0x16962d280028b47 0xa2cdc59b0005 0x17540e340038b3e 0x17562eb81c68b3f)) (q (w 0x71a2ebc5d9038d 0x17740e345d98bb6 0x176e30a835c838f 0x171a1aec61906b9) (w 0x19942e145c78cde 0x16ee32a85ba8b87 0x17822dfc6110b7d 0x19b42cd45dd8cd6)))) (q (q (q (w 0x175633685d48b37 0x16d22edc66d0bb5 0x197c00145b58cbe 0x175e32f85d68007) (w 0x18fa2f0c65f0c2d 0x19342ec46118c9a 0xd76326835c8bb3 0x168a2dcc6310b71)) (q (w 0x18c430d45a38c62 0x169630285a48c2b 0x5a0dfc1bf002d 0x71400b41cd839a) (w 0x7060e08016838b 0x5a0e1c1c3002d 0x1b3c00b41cb8396 0x185e38280168c0b))) (q (q (w 0x5a30cc70f002d 0x1acc00b461b8e1a 0x18fe38980168c63 0x75200bc709002d) (w 0x3c0ea40098012 0x4e00981d4801f 0x6f20eac6f903a9 0x129a0dec4ab06a2)) (q (w 0x101c462435186b2 0x7161ac81c48957 0x1812296c3ad0a59 0x1db430b46058db2) (w 0x18663bb86188c2f 0x18c230dc7750c35 0x1dec31f46318d7a 0x5e3b880168c7f))))) (q (q (q (q (w 0x234215ac1bb0569 0x2dc213464d82ee 0x1c742c187188cab 0x3c00481c28cbf) (w 0x19ae1d785328ccb 0x22b2336c05d0455 0xcaa337c0070172 0x141445046b3817a)) (q (w 0x1b3e20288ba8d7b 0x165237cc85502a9 0x16c1cd47058a1a 0x165202dc3c70782) (w 0x154c4774709898a 0x1c3643185228aa7 0x11c41f481a30939 0x1c3e02c822a8347))) (q (q (w 0x20fa389c5130b29 0x1f3c2b5471d8a1a 0x14bc12f84d50682 0x24376476d8a66) (w 0xc623bac00f0026 0x1dde45982d903ce 0xf5437cc6f90771 0xa6c251477b80e6)) (q (w 0x1f3e0b7877a8947 0x165242ac3f70859 0x1404447486d8a1e 0x228601481be911f) (w 0x1984452c6530ad1 0x175432384de916b 0x22ee04281608c8f 0x79e08b81e7008d)))) (q (q (q (w 0x16ae1a085ab0a49 0xa52462c2fb0af5 0x2fc33748d185ee 0x23be015842c8cdf) (w 0x109a486c45f0b21 0xda2487c48301ca 0x1644488c47508ee 0x155c1fa84129227)) (q (w 0x109405c83f88827 0x138c26549158856 0x132a48bc3710a1a 0xe34298491986e2) (w 0x394215491b8a66 0x247e1488534923b 0x1512490c2a105b1 0x151a491c55707ea))) (q (q (w 0x18bc23449258ab2 0xdc421244698bc2 0x134c1c484cc8bc3 0x249e03b86128c5f) (w 0x10aa494c3790855 0x20a40a9492b86e6 0x15641518546925b 0x24c6098832c925f)) (q (w 0x1aca499c0bb05b1 0xe1448a46b3817e 0x24d615382d6922b 0xd1249bc0f51251) (w 0xc40f9493985f6 0xaba49dc4cd0996 0xaee16e82db0576 0xd5249ec0f303e2)))))) (q (q (q (q (q (w 0xf3449343558806 0x111421d8368924f 0x24662738918927f 0xda24a0c0f91251) (w 0x19e222ac455089e 0x163a33cc4090756 0x2ec15649438aba 0xa9416e4945865a)) (q (w 0x101c2618428928f 0x3ac2bd857905b6 0xa7c19549498602 0x253620c84ca9297) (w 0x15224a7c0d302a5 0x16322aac5550546 0xa9c47449518a0e 0x255610684f692a7))) (q (q (w 0x12e24abc36508f1 0xd1a26dc4db03b2 0xb7c164495985f6 0xfdc078842692b7) (w 0xa9c3f388b292bb 0xf761ee887492bf 0x109a1f0c3e1113d 0xdbc02d487587ee)) (q (w 0x231e27288c6913f 0xfe24b0c2ab065d 0x12042ca44038806 0x2f405a88d292c7) (w 0x259e282859092cb 0x25a6274830f0af5 0x142a4b5c20303e5 0xae42b3496d86ce)))) (q (q (q (w 0x25c63ec887092df 0x22dc4b9c6390a49 0x1f5448e48b787b2 0x256e2ff895a923b) (w 0x5724bac7ff0655 0x15742bc497781da 0x1274228882e92f3 0x34c41d4451893e)) (q (w 0x25f62c4857492f7 0x20ba4bfc5590b1d 0x8dc2c6443f887e 0xb405c81be9303) (w 0x96c0f784a68173 0x260e1bb842a894f 0x10aa4c2c5830e65 0xbbc39c49878886))) (q (q (w 0x262631e848e85df 0x10aa428c36b10a1 0x702482c623120a 0x10c43f2498b80ba) (w 0x49409385a2931b 0x11c423683688b47 0x11c61f5885888db 0x21661308263038d)) (q (w 0x263e009800f0de1 0x25aa4c8c3d30cf5 0x263a127c029049e 0x21c12d496b8012) (w 0x264e0f284cc931f 0xee21d2c3a50735 0xc241a546718ce2 0xc0c1a349958516))))) (q (q (q (q (w 0x26661428348932f 0x53a4cdc2ab0655 0x16420a5c14b0162 0x79412b499d846e) (w 0xcb405d8328933f 0x268e09181549343 0x148a0c0c1810d5d 0x2e421549a58a02)) (q (w 0x9c0e149a7884a 0x9e442e49a9816e 0xf84404485d839e 0x100c21543c18782) (w 0x100e05b81c287c3 0xf1a3f6c3f70fd9 0xd5421543a5874a 0x12941ef8355878e))) (q (q (w 0xe1c1bd43c786ee 0x1296216842707bf 0x21ba404c7cd0acd 0x7b416d486f845a) (w 0x7040df825c9357 0x24c07a83c6935b 0x81c0f940938a2e 0x5721e3c4cb09a6)) (q (w 0xdd426949af81de 0x81415782d89363 0x26ce15d81f503a2 0x16344dac3af08f1) (w 0x99c48349b78b1e 0x225c1aa88d2920f 0xa1c1a2435586ea 0xe3c1c4842a86eb)))) (q (q (q (w 0x181c2fb82c8912f 0x109c01583de9373 0xa415d43df885a 0x201444f49b39366) (w 0x15342b2489f86c6 0x26f60ed879a9377 0x1642467c3cb119d 0x130c0fa49bf8a12)) (q (w 0x166c2f181de9383 0x27162a8863a9387 0x271e03a807f0ced 0x271c36d80710d01) (w 0x27261ea8524938f 0x12424dec9bd0e59 0x1f0a338c3d10ce2 0x5dc33f49cb84ce))) (q (q (w 0x197a4e6c7570dae 0xf441dc488b9116 0x1d4c03f86d6939f 0x3c004861893a3) (w 0x2436280890c8c33 0x274e13d82750011 0x275613d82750cc9 0x1bd600780090de9)) (q (w 0x240e081bf04ad 0x22824ebc1d5001e 0x228612c825700ae 0x1bd2482c9050c65) (w 0x268445046f58026 0x275e00989d69143 0x894450c8a10659 0x276e20283f893b3)))))))) (q (q (q (q (q (q (q (w 0x4c004800f0c09 0x3c00986f693bb 0x144442e49df8012 0x2786086816090bb) (w 0x15224f1c5510559 0x64445d49e5817a 0x2236446855e9177 0x8ac1d785110a15)) (q (w 0x279e409858f0b1a 0x8d428585110455 0x279c1b3840d0b22 0x27a605d82dc86cf) (w 0x1e1a42ec50710b9 0x269a4f5c3d307b2 0xb74018802913c2 0x17409983270382))) (q (q (w 0x38e07184831092 0x1a424f0c4850a8d 0x1a824f6c6cb086a 0x13e24f7c799086a) (w 0xf9c29a49f1912e 0x27d61ec87da93e7 0x27d24fbc50d0715 0x145425249f5830a)) (q (w 0x27ee1cc83b893f3 0x26be2418133135d 0xf8644c803107c1 0x224fec1eb05b9) (w 0x1c5a4ffc3050616 0x3dc2418081010a 0x100c04a81629403 0x57c02c832c9407)))) (q (q (q (w 0x14341a84a05826a 0x57c4d4832a940f 0xebc285415f940a 0xb044d4c58f0b1a) (w 0x27964f2899a9413 0x3ea504ca09068d 0x263a505c42711be 0xfbc1b44a0d83c6)) (q (w 0xb412d43e987d2 0x20bc23c4a0f804e 0x284620689110756 0x15dc2bc838f11e5) (w 0xe0c00d803691e7 0xfb402e832a8037 0x8dc12b4037857e 0x123a1c1c593046a))) (q (q (w 0x135c29043ed87a2 0x284e02181128a43 0x2856374857f0db9 0x22224c3c47b130d) (w 0x28442c848898a1a 0x160c3724a118b1a 0x1b542c386dc942f 0x14dc28684f89433)) (q (w 0x285c36e44f98a66 0x286e2be86e8942f 0x27ca50ec3e70931 0x163a4f9ca1d0b26) (w 0xe6436e4a1d905e 0x28861f88368943f 0x15cc108838f09f5 0x288e15089248ae7))))) (q (q (q (q (w 0xf12512c3f70a95 0xb5a1e1c3c30b26 0xbdc1a543c585f6 0x3b44f48976944f) (w 0x150405f82ae93d3 0xb642138a29857e 0xb5a515c2fb1216 0x9d41a24a2d857e)) (q (w 0x28c602c8256945f 0xb6c16b80b7055d 0x2476241891c9467 0x28d601d80e90231) (w 0x1aa518ca3104b5 0x53c2c880550766 0x1fec3724a378292 0x2772368c6d1138e))) (q (q (w 0x1c5a3fdc28d050e 0x3dc40081350266 0x253e0b3894e9473 0x27fc0078013002d) (w 0x100a4ffc30b060a 0x100e195832d0452 0x1ff433b81890dbd 0x1ff644385228313)) (q (w 0x12a2443c3d1114d 0xd6424244a986b2 0x14b611b852c890b 0x276a05cc3570171) (w 0x120c40048a7817a 0x6260c489cc9003 0x231a00dc1ff0035 0x4c33248c78a1a)))) (q (q (q (w 0x267e28a899e8ccb 0x26c2070c0e11175 0x3e44fe48bb8a26 0x104e21e84129363) (w 0x27e2049c4810125 0x2c3f9443d8b26 0x24f6003893c8fe7 0xd5244fc481113d)) (q (w 0x74c50443558902 0x252621d8948939b 0x1992253c485094d 0x11d4209466583aa) (w 0x10f628b843c8827 0xd5223ac2ab13c9 0x120c51c43558a26 0x129e00584a693b7))) (q (q (w 0xd124f2c2350a15 0x17c1cd49f9862e 0x23be01388ee80bf 0x275c4fec2f10689) (w 0xbdc178877493af 0x282601382da8eeb 0x151251cc1ed11e5 0x28e416d4417882e)) (q (w 0x133431784fa9477 0x28f607881c08c5f 0xf5436f81ad0ced 0x24cc4bb4a3f87a2) (w 0x63c1a340ed81da 0x1a141ea877e9267 0x26b600989ac92ef 0x9ec0ea89d3001e)))))) (q (q (q (q (q (w 0x4c31f49d384ea 0x2122520c009001e 0x1f72521c0f70906 0x101c2134a458a9a) (w 0x291e05a8136880f 0x1b2524c5110b29 0x2d4195406d8766 0x19b6336832a9497)) (q (w 0x2212526c1d310be 0x3ac16c4a4f851a 0x294e283859094a3 0x2956283888d12a1) (w 0x24d252bc2350651 0x274a4a9c9530406 0xb44194424b8496 0x4c0e2425584aa))) (q (q (w 0x199252cc009001e 0x4c0df4a5b853e 0x17662ec860294bb 0xc2c301c27b0689) (w 0x298626b856694bf 0x298e08f811d0b49 0x296a532ca5b1499 0xca2533c2850516)) (q (w 0x3c416c4a69854e 0x198e331856494d7 0xa9c49a802d05b1 0x2236446858c94db) (w 0x29be25588a70b1d 0x10b442483871135 0x29c62c7889b884e 0xd8c16089e50b19)))) (q (q (q (w 0x29ce10884fb062a 0x26a4446896d0abd 0x12141bc84d092db 0xa45044a7586a2) (w 0x29de1528a6a9413 0x29e64b682371119 0xb5a53dc2690ced 0x144c4274a7d83da)) (q (w 0x8d428a822a909f 0x2a06188857894ff 0x2400780130d29 0x3c00480169507) (w 0x78416d4a858026 0x240e04a8785fa 0x12043be4a898026 0x3c004840e9517))) (q (q (w 0x76c3944a8d8026 0x16143c24a8f8f06 0x14ac2bb4a918e7e 0x4843604a938b1a) (w 0x2a5e0aa87f7152b 0x24ea549ca930689 0x15f454244e189c2 0x157454cc0130c32)) (q (w 0xa1c4398a930aa2 0x15442bb4873868a 0x1dfc1cc878c9527 0x16142be874a9537) (w 0x1ed42c087468e97 0x4a454a474b8e96 0xd5c1a98424952b 0x2a7e2b7858c953b))))) (q (q (q (q (w 0x125629784950b29 0x164c1a18529093d 0xd2424b85368a53 0x15c42c884950a52) (w 0x12564398a9f0b1a 0xf9c4f983430941 0x112c2ba855b0b12 0x125428381d50a0a)) (q (w 0x112e43983050616 0x112c2b784ed1439 0xc1424a850703aa 0x2a62225c8730616) (w 0x141c52c8665109a 0x125643983050616 0x213430c857d13fd 0xc2c0ea8a590386))) (q (q (w 0xc140048873060a 0xc2c00788730616 0xc140098873060a 0xfca185c8730616) (w 0x125e1d588f1122a 0xd2424b81a108f1 0x14dc2c9850f0756 0x15bc2b8855b0a62)) (q (w 0xa1c22588730b1a 0x12542c884950616 0x1c0c23187008617 0x3c00980090c62) (w 0x4c00487028897 0x1540354495801e 0x1a9202ac14f0292 0x1ca2035c1db01a6)))) (q (q (q (w 0x1a120a4c73313f6 0x1fda0b7c16f02e6 0xee224bc2430fe2 0x125a294c243104e) (w 0x1fc3f1456f80e2 0x12c437461987da 0xd22025c2450482 0x15342514631832e)) (q (w 0x190c2b388030972 0xcf2251c7cd0b52 0x70225cc2e502e2 0x6fa321c0df01d2) (w 0xb6401680371496 0xde15f82c105ae 0x1f0a352c16b1395 0x1d723f1c26500e2))) (q (q (w 0xa4a281c8930a06 0x28605280a10416 0x95a052c2810691 0x29a2149c32905a2) (w 0xc3c54647f1844e 0xa9c2a44827860e 0xb94441890690df 0x220e242822a90e7)) (q (w 0x22a20cac1951031 0x7b41c1481983a6 0x22a60f1825a9127 0x241e094807102a9) (w 0x57248ac21f0add 0x10cc46c415f82be 0x123c08d87e091b3 0x11f41f1849e8fc3))))))) (q (q (q (q (q (q (w 0x272e10181f687c7 0x232a4f9c06f04b5 0x35c2cb49fb8606 0x11542a9836893ff) (w 0x154e46483eb07e2 0x141c2c8891b1221 0x148c486848e9193 0x182c3068863103a)) (q (w 0x2876218861c921b 0x126c24e844d07d1 0x126e2a8858e889b 0x13b41c5897d1235) (w 0x2a66162815692fb 0x122a4ffc0d513fd 0x14141b4448b8866 0x28861f58a20953f))) (q (q (w 0x2552550c2c10b19 0x255641e8a93071e 0x2a4c24d838f1221 0xfc44444aa3907a) (w 0x15ac1ff854e9113 0xfc429a43ff8ace 0x22244894aa589c6 0x244e03f87f69113)) (q (w 0x55c0eb80cd05b5 0x11360d4844c954f 0x21f2554c023022d 0x75c11f487d84ca) (w 0x33419682db042e 0x174c0aa81570236 0x8a4498423f8b5e 0x3c0df82dc9263)))) (q (q (q (w 0x296c0ea80130012 0xc2e2812a9557 0x4ae11a832c8007 0x5522e2c0711089) (w 0x96c32f4aad8f76 0x97c03781d7047a 0xb8c1368340955f 0xcde2ec833684db)) (q (w 0x28322ecc27d1151 0x1341234ab184fa 0x2ad6048825c9567 0xb6409880e70e05) (w 0x1a2a073c8610656 0x1a2e4f5868107a2 0x2ade1a282330659 0x184a55cc1231181))) (q (q (w 0x4fc19543d787ae 0x89413b82589577 0x1664177869684ef 0x166444a869a85df) (w 0x1a5e37f80028b33 0x2a2244ac07f02ad 0xab2544c1d5001e 0x4bc09f89430936)) (q (w 0x204c2a887b4957b 0x15741838578957f 0x8d4006822a860f 0x2b0624d8591055a) (w 0xab415e80b7022d 0xc3c45e883d0ab6 0x2afa156c3070082 0x199255fc57f0b06))))) (q (q (q (q (w 0x23c2156c307055a 0x45a561c49b136a 0x4da020c041061e 0x1ed2562c013001e) (w 0x1ba2563c57f0b06 0x259c1b446e98afe 0x15ec2ad84ed1222 0x166c2e049678af2)) (q (w 0xa3c33240d981b2 0xb7c432459b8512 0x1706132860f047e 0x2b2617e82f31555) (w 0xb62565c0370b19 0x118c55c4ac99592 0x2b362c1879c9573 0x2b3e153857f0f41))) (q (q (w 0x8d417e82f30929 0x2aec19480e70b22 0x10cc1eb40e7959e 0x123424781270862) (w 0x35438a881d02aa 0x1f8c303860d01ae 0xcaa1ebc07110fa 0x8d44a247e39582)) (q (w 0x19b4194494583a6 0x1df42c187848cdb 0x1c3638685ce9583 0x99c1e8890d0b91) (w 0x239e13388e6959f 0x3c568c1bf05ad 0x4ac4464ad38012 0x2b561958665054e)))) (q (q (q (w 0x25ce1e8897307d9 0x25ca56bcacd0f19 0x104415e4ad984ce 0x14cc1d583f295b7) (w 0xf4c4104add9236 0x2b7e02b81369043 0x2b8636481230f29 0x207e1f6881f0b91)) (q (w 0x1994571ca890651 0x219454c824495cb 0x99430785af0ba6 0x2b14332832a9533) (w 0xf5e17383d695cf 0x263247dc62911f5 0x26224c6c333079a 0x1a224c4c3d31532))) (q (q (w 0x2bae3418ae98b06 0x7f419b4aed9312 0x9140fec2b7045a 0x16bc432833f0486) (w 0x994247863d0c1e 0x1cbc377867b07a6 0x2bbe576865e856f 0xb84116c22d066d)) (q (w 0x2194136833f0486 0x123c31e860f0b5e 0x1b8433b83d304ca 0xc6c15b8aef0d9a) (w 0x1d6a136c65f138e 0x188c1dc8aef8732 0x19fc1e9848f0c66 0x197c4e3826d0eaa)))))) (q (q (q (q (q (w 0x1ea42bf878e84db 0xdfc21b862d06ba 0x12441a7839f07fa 0x18a431e83b90776) (w 0xcb21aec3d31532 0x295c33644378fc6 0x164421b8abd0c5b 0x4e4560826d08be)) (q (w 0x112424183070366 0x552136c48102ca 0x181c38a843788b6 0x1e0434083d710fa) (w 0x1d4c3c587630df6 0x271c54586db0e52 0xc6c57682b687af 0x11741dc42b78272))) (q (q (w 0x18cc2e9862302aa 0x19fc1e9848f0c7a 0xade32f82b70eaa 0x1bac33b882110f9) (w 0x271c15b86d70da6 0x11a215bc65f07ae 0xdfc22c86fb8f1e 0x12441a7839f07fa)) (q (w 0x18a431e83b90776 0xff657583d31532 0x8b20a4c6290291 0xcfc12182ed05d6) (w 0x8b630785af10ca 0x1ce41e982650292 0x1cbc377867b0e56 0x174c21b414987fa)))) (q (q (q (w 0x1d5433f83d311f6 0x183c47d41498292 0x1b7433b887d07a6 0x52436b86d30dd6) (w 0x271c09c83d7056e 0x197c18d81650366 0x526240826d0906 0x2b5a136ca9b0f39)) (q (w 0x16c430341498292 0xb142d7804a85db 0x186431e80d501ae 0x1c32025c3d1091e) (w 0x4ec2c881550a02 0xb8c19f804b08be 0x1fc567890d05c2 0x295a025c26707a2))) (q (q (w 0x15fc3c4413b928a 0x12fc45542c59516 0x1b3c1fa842912a2 0x15d4561849b06ca) (w 0x20f408188270aa2 0xb16224819d058a 0x2a2406f80b10081 0x210c194832b026e)) (q (w 0x1062248307055a 0x2b6422f813b0b21 0xb7c40a883d09aa 0x1eca058c449159e) (w 0x11e206fc7950b06 0x156c09dc53307d6 0x294c4a885070512 0x160c3ad42ad8b26))))) (q (q (q (q (w 0x2c4171c75505c3 0x10602082ad01be 0x1d54058c57f0ebd 0x59402082c4855b) (w 0xb1656b8191033a 0x2872176c2ed0681 0x123c2468a63079a 0x1c5440e815511b2)) (q (w 0x18721ebc6070c1a 0x1b2a1f5c46708ca 0x1de43d587110096 0x158a025cacf05ce) (w 0x1ad439c89a30e2a 0xf44133804b0e56 0x2634246404b80fe 0x98c19e88d9091e))) (q (q (w 0xbb4303863304c2 0x55423182e70e2a 0x1e5438587a70f72 0x1b2439a877315c2) (w 0x103409d43fd80fe 0x164c4a8850714a6 0x10de2c186c68277 0xa2409d44658d82)) (q (w 0x1e642c187b68277 0xcb44d0813688cf 0xccc19e455b8456 0x268a2d8c3d70b3e) (w 0x12b43c785670fb2 0x165c2d8467b8962 0x1d9c2c1876e8b63 0x91c2fc88028d6b)))) (q (q (q (w 0x6e60dc81b70bf3 0x163c1e784331489 0x16c42d2845f07d6 0x12433d81b90d6a) (w 0x20ec06a80d70ab6 0x984131866d0536 0x119423382e705da 0x12609d865f00fe)) (q (w 0x1242adc9850e55 0x285c32f804b07fa 0x10c42e8404985c6 0x27fc247848d079a) (w 0x1ac4360812708b6 0x12e46c86bb0d8a 0x1d9c2d283eb07ad 0x19ec4d1811f0dfe))) (q (q (w 0x236405680d70096 0x1c5440e815502ae 0xb9c19e86070c1a 0x2b040248ad68097) (w 0x5240ce8191058a 0x52624081650cbe 0x25240638aa903e9 0x3ac16d82070892)) (q (w 0x123a0c8c301102a 0x259c27b42c588be 0x10a41a988070986 0xb6c103819107f2) (w 0x3ac40a81b3054e 0x21842418a510892 0x10a20c8c1490602 0x25241ebc4c307f2))))))))) (q (q (q (q (q (q (q (q (w 0x2b6c08b803903ea 0xa9c2bc82db040e 0x294422480eb102a 0xc044308191033a) (w 0x16941f541918292 0x85c0eb824687f3 0xa9c53488b3101e 0x1e241538a5087fb)) (q (w 0x994176857f05be 0x271c3408a8b0db6 0x1672261c65f0906 0x12441bf839f08c2) (w 0x18f41dd83b9091e 0x1e641e985c10c52 0x1eac3d1868f0dd6 0xf4c575437f8ef2))) (q (q (w 0xb7c11f863d091e 0x3ac1fe423f85da 0x1a0c2bf868c87fb 0x130c1fe823f04ca) (w 0x8fe32f8483138e 0x31c01881e706f5 0x22042af842906ca 0x294416d829f0956)) (q (w 0x141c38f40c781d6 0xbf417982ed1556 0x16442c780c705be 0x3ac1fe823f08be) (w 0x31e32f8483138e 0x123a0f3c2650459 0x79c116c63d11f6 0x1b7433b83d303cf)))) (q (q (q (w 0xc6c06386cd0dc2 0x130c09c8483138e 0x39c3c640c78cbe 0x3f4261837f018e) (w 0x6cc0c8814902ca 0x197c2408483138e 0x1d7c08d88b8818f 0x18f42e9857f02aa)) (q (w 0x64652b8ac881cf 0x2c211fc36b0c4d 0x117c2c88191054e 0x1d541e980e7091e) (w 0x1d5c3a9867f0dae 0x12040b289c7018e 0x52407584830cbe 0x8cc45f887e8163))) (q (q (w 0x29a42c8858d00de 0x644564810b07fa 0x15fc3c482a714a2 0x197c0b28a8b0db6) (w 0x31e0ce80eb0906 0x2b1c3cb857d0f25 0x1fc0c8c3fd0217 0x1e842bf878c85fb)) (q (w 0xbf617e865e86ff 0xb7c567813b01bd 0x3ac1538a511592 0xbf436f86dd0dd2) (w 0x197c2408165018e 0x2c40ce81490906 0x154c3d640b185c6 0x31e3b887b30f6a))))) (q (q (q (q (w 0xd720a4c2030a61 0xbf64c4845f0936 0x17b21aec56101fa 0x28a41228429047e) (w 0xb6c16c857903ae 0xd7439080eb0602 0x1cfc1e982650892 0x79c3a6423f8902)) (q (w 0x1d0433e83d3047e 0x59437987450e7e 0x6cc09c8481138e 0x161c54541e78906) (w 0xbf62b082fc847f 0xbf439589150e65 0x1a0a17ec0fd04ca 0x8fc17e835d8b0e))) (q (q (w 0xbf62418481138e 0x81c21480311381 0x20542bc82db1452 0xbf4075830114a2) (w 0x1fe217ec65f0892 0x2a2c340887d0f76 0x12044e387290f16 0x10c437d43fd8906)) (q (w 0x23643ef839f08c3 0x2a64314863d0772 0x1e6439587671312 0x16d42db439f87a6) (w 0x123c1d180630036 0x18cc04d8099048a 0x87410c85bb0bd6 0x125c32685cf0e2a)))) (q (q (q (w 0xf4c1cf81291226 0x271c1fe835d04ca 0xb6a00dc4830902 0x91443281d705be) (w 0x173c38a85eb0c0e 0x1a043fc8265073f 0x120c24089c71516 0x1f7c1d1846087fb)) (q (w 0xe8e04c88d9091e 0x173c38a85bb0c66 0xe8a230c76707a6 0x1d9c1e985bd103a) (w 0xcfc18e82428747 0x5541d1860d0bda 0xc76132879908c2 0x99418e839f1225))) (q (q (w 0x6c07583fd06ba 0x59407e81e705fa 0x2c432f8481138e 0x6e24181b30272) (w 0x79e3a185870f19 0x1d1a00dc0b10036 0x8fa17ec7410b06 0x20f43cb431d80fe)) (q (w 0xcc419e82df0b02 0x1c5422486070d82 0x197c2c3831d152e 0x8741e6806086bb) (w 0xfac192848f027a 0x21642d3829b0b72 0x98c16f82eb14a2 0xcfc19e872b04c2)))))) (q (q (q (q (q (w 0x236419881210096 0x1e3c37f87670d82 0x18042e387991516 0x1c5431986070b96) (w 0xd742c3831d152e 0x2c432f816505fa 0x79c00d819d012e 0x120c0588a190162)) (q (w 0x1cec2c387548037 0x2a2200dc0b10036 0x1992030c32914ae 0x132a04bc061128a) (w 0x1642058c35906a6 0x19b204bc49b012e 0x113c56141218546 0x25bc19b413d907a))) (q (q (w 0xbae113832c843b 0x4da17eca5b11d1 0x25a18ec005000e 0xafc33240979286) (w 0x3c2708616864b 0x164c004801314b2 0x244422a8a128663 0x19c061814b08ee)) (q (w 0xd7623b89be8187 0x2b421cfc66515a5 0xc942c743a38386 0xfae2408ac0864b) (w 0xb7c1fec83d0215 0x5e4224807f05da 0x30c4f1444f8cbe 0x25a442d8a891026)))) (q (q (q (w 0x140c3d78ae1060e 0xc1c19840c38b26 0x14cc29a812b09de 0x46c12f80c30b26) (w 0x76c39280d88187 0x75c0db801d0186 0xcb41958217048e 0x46c066844901fa)) (q (w 0x30e2778096803b 0x30c40a830f012d 0x22f44a8896a8187 0xcc622483fc81b3) (w 0x10404b897d1221 0xcc418787690b26 0x5e40a887950d06 0x113c132826704be))) (q (q (w 0x91a020c65f07d6 0x16a42f582c910d2 0x2bb204bc5cd0b9e 0x76c061845f018e) (w 0x197c03f8179012e 0x1cdc2a880d88187 0x2afc1878a88818f 0x55408d832d0662)) (q (w 0xcec18380c70186 0x97c03f844902f2 0x15fc2c1865f04ce 0x116c46e801c8187) (w 0x55c0aa8127024a 0x183438a87d7103a 0xcc416f833d0c0e 0x1042c187b30186))))) (q (q (q (q (w 0x5e400d844f04ce 0x7632f83eb00fe 0xa9c20883d703e9 0x46408a82070046) (w 0xb6443088150af2 0x74075830105b6 0x6e233801b0892 0x1fc00ec17905d9)) (q (w 0x2a7c444402385ce 0xa020c593154a 0x17ec0aa85eb1566 0x35418d8803012e) (w 0x30e173883b01ae 0x1e4402084130215 0xcdc15980c303b6 0x5e40a880490272))) (q (q (w 0x1bfc3c7807f0636 0x1a0c13087690ece 0x98c133879504ca 0xfac395802304be) (w 0x8e00d85610cbe 0x13542ed84310ad5 0xf343c884d10c3e 0x75c0ed836b06da)) (q (w 0x13c12383bd0772 0x2b406b8003009a 0x20740aa815711b2 0x1c543eb86230f9a) (w 0x4e430386090c1a 0xb9c011804b067a 0x1e3c37f87670e56 0x1fc18d81790b26)))) (q (q (q (w 0xe32f801b07d6 0x5e417682e71309 0x159a011c65f00fe 0x174c3e6822d119e) (w 0x122025c5930b9a 0xae419b86890272 0x102024c31b0962 0x164c20987ad10b6)) (q (w 0x11940858481056e 0xa6c2fc81d703b6 0x116c196832b042e 0x12c4d181550236) (w 0x15840bc81510092 0x160c3d9826500fe 0x99c13082630676 0xfac001802304be))) (q (q (w 0x6e2011c01b0cbe 0x1fc01180418376 0x261432f801b07d6 0x21dc1b640238006) (w 0x16942f286210446 0xd3409281270b46 0xef400e82610082 0x55c46c845d01ae)) (q (w 0x1f5c311881d02aa 0x160c303860d0e2a 0xc6c0bc82e7067a 0xc011898500fe) (w 0xe32f801b07d6 0x197c03f81790321 0x2942001c3eb0006 0x1fd200dc2f30542))))))) (q (q (q (q (q (q (w 0x164c23840038006 0xe0018ad6803b 0x712011c4ff0771 0x285a020c35103e2) (w 0xf3c24540498906 0xe00180488097 0x2a4053805300d9 0x4c30d40498a66)) (q (w 0x1f92026c00f0012 0x14e3c786ff0ece 0xf4c29982890cfd 0xb82036c5930796) (w 0xe00187550006 0x1ae2056c29b059d 0x141c03640c382da 0x2a22036c3d10eba))) (q (q (w 0xa3433240c78466 0x48c3bd40d992da 0x4963c681158732 0x1d1c37289070d11) (w 0x1fc0b68a96824f 0x1d043be86dd0d82 0x118c41489a28323 0x83410184cc8373)) (q (w 0x5b40bb86748377 0x8b60e989a88447 0x76c0bb80971205 0x1eb43728689012f) (w 0x25c34142618e66 0x160c36e87910e56 0x2b0424189c704c2 0xe440168112812f)))) (q (q (q (w 0x18bc2b984fb03e6 0x50c29f80971276 0xcb4194858d0236 0x20c41428233046e) (w 0xc2418188170f7e 0xd1c1a482df061a 0x19b204bc65f0b26 0x48414682870cca)) (q (w 0x2b745294143850e 0x50c1a288170a0e 0x11643c941438b26 0x90c4e783ed09fe) (w 0x195c2d78623103a 0x1e42130c6590c9e 0x135c150c7ad0b06 0x2b0423382610a4a))) (q (q (w 0x8c121426181be 0x18f431985af0c46 0x271c0b282608047 0x97c345865f0326) (w 0x69c0a1834512aa 0xc08587f5012e 0xa5429f81ba856f 0x6ee2c9866d1352)) (q (w 0x14fc18e81f30c5d 0x210455b82370b1a 0xadc09e81bb039e 0x64c0cf8593068a) (w 0x1fd404b81a70286 0x2baa09ec0030216 0x271c13080df04d2 0x29ec37341bb8d16))))) (q (q (q (q (w 0xdac29e842884c3 0x188c27d83bb1276 0x123c23c863306c6 0x16442c6845f0aae) (w 0x117c42842b78b26 0x14fc2a1858f0852 0x4ac18e81f30c5e 0x4ae2c982b700c2)) (q (w 0x2a2c36d81b90d7d 0x40c40b81bb0256 0xc341848303021a 0x271c0a1868b027a) (w 0x5940cf81a70326 0x1fd4085865f012e 0x268c0c840978006 0x25e04b8ad68257))) (q (q (w 0x4f60ea8013073d 0x50e0e881d30529 0x19da0c8c2c50b21 0xd1a0c0c2230302) (w 0xd120ddc2f90326 0x293409e41d185f2 0x744143828d14b6 0x1fd4001809705f2)) (q (w 0x1b6c1f686e68447 0x46c2c8815508be 0x2adc11b85ad103a 0x80c1228a5b0bda) (w 0x3ac16c82db03ae 0x5940d38193138e 0x197c1a2834704be 0x1fd4001809705f2)))) (q (q (q (w 0x299424a42238446 0x1d0c0e88287051a 0x7463ce80030b0a 0x125215bc3450005) (w 0x69c4ca8285132e 0x1a140b481248573 0x1b0c36f82b70572 0x7443cf88cb0376)) (q (w 0xbe4111877f0f3a 0x1ada001c003012e 0x179a04bca970256 0x18cc247845f0ffa) (w 0x4962e7871510c6 0x1b0a095c1a71329 0x49c3c941bb82d2 0x74c2ac89a8824f))) (q (q (w 0xcac421813683a3 0xe24080028447 0xade0bc81730d35 0x1a4a15cca530649) (w 0x1a4a0c3c179030e 0x1a7c35086991226 0x164c4a688ec858b 0x3c004870085db)) (q (w 0xa1454142f38026 0xc060bb81730ce6 0xcac4218a4705b1 0xd141a381af14ce) (w 0x5cc0b686908607 0x1a4c0be86ae861f 0xa440d7417d861e 0x37a148c347068a)))))) (q (q (q (q (q (w 0xc3e560807f110e 0x4ee3df813b035d 0xc9634f84350f15 0x1fc1e881b913dd) (w 0xcc64f687c9064a 0x2b9c08d813b061e 0x121c11d800315aa 0x1cfa09dc2f705e2)) (q (w 0xf442f3423f847e 0x1c54319848d0922 0xc3e11f807f012e 0x123422f8a530895) (w 0x1fc04b87150c66 0x8fe243830f047e 0xc3e3db84350d4d 0x8fc19dc9ef0b06))) (q (q (w 0x121c11d80030276 0x1c0209dc2f705e2 0x248211fc0170b06 0x15fc55c8789019a) (w 0x12321a6c6bf1516 0x49431983d10bce 0xd3403f80970e2a 0xa14145813d0662)) (q (w 0xd1418181af04be 0x8ec0018291068e 0x26d204bc13b090e 0x242c2c7858d0876) (w 0xa14145813d0aba 0xbec1a38345035e 0x121c11d8003012e 0x8ec001817d142e)))) (q (q (q (w 0x6843454097890e 0x296c15c81259062 0x124422f859100c2 0x55438a8633091a) (w 0x2b5408d8ac100fe 0xb4c25584288277 0xdac2c8858f00c2 0xf441f683bb08be)) (q (w 0x294c09f87be8573 0x18cc15c87c915ca 0x5542e787150c4a 0x4ec217832500fe) (w 0x8ec0018ad50236 0xbdc17d82f1090e 0x124422f81248277 0x6844cc4125891a))) (q (q (w 0x49414388c88573 0x271c0aa87150c66 0x1cfc54581290572 0xc0e2c98765151a) (w 0xcc633e89130d05 0x91426e81b71385 0x1e520dbc2690a4a 0x6da1a6c7491226)) (q (w 0x4a43a641b78fb6 0xcc41a681b70f32 0x33c068804f069e 0xb140ab81550772) (w 0x16bc2e9862310c6 0x1a2c31e86330c6e 0x8ec00182b9024a 0xbca067c07f090e))))) (q (q (q (q (w 0x124431e85d31226 0x33c37a804d07a2 0xa1c43d404d8606 0x164c1ae82b90a0e) (w 0x1bd42c382f2819f 0x136243804d019e 0xb1448984350e99 0xc3a068c9ef064a)) (q (w 0x33c34583b90732 0x49619284870572 0x49454184351481 0x1fc06885cf0c4a) (w 0x4ec026832513de 0xb7c17882fb05ee 0x121c11d80030586 0x4fc2c8404d812e))) (q (q (w 0x4f411b8ab701a3 0x912092c345068e 0x4ee2d785d3154e 0x33c11b868b0321) (w 0x108c2654191890e 0x156416c88e90952 0x16442c7852b057e 0x10d433941b78b26)) (q (w 0x123c19283d30d1e 0x117c0db42c5891a 0xa54185813d058a 0x644243823b0006) (w 0xd141a381a10c7a 0x16444d287c8836f 0x123c217845f0af6 0xa34106868b0922)))) (q (q (q (w 0x4ec31e8659036e 0xd140d0825f138e 0x8ec001804d068e 0xc02026c097090e) (w 0xd1c1a482f105ee 0x8ec001804d02ca 0xe64372404d890e 0x1b744e386e70ce2)) (q (w 0x1bac15c80cf086a 0xbc417d82f713ba 0x8ec0018693012e 0x33e02686db090e) (w 0x64431e85af0da1 0xd1c0d0813d024a 0x22da092c34504be 0x1bac371843509ae))) (q (q (w 0x106c211857b09a2 0x80c10682db0b26 0x1a4c3fd86e7024a 0xd1412f84870006) (w 0x4961a381a10cee 0xe8403185b9038d 0xee4028822f03fe 0x914121809b0132)) (q (w 0x18cc2d785bf0c46 0x1bac21a84910c7a 0x49415881430616 0x97c4e3867707a6) (w 0x33c1a383450342 0xc34980970272 0x1b8436684870476 0x2772028c04d0db6)))))))) (q (q (q (q (q (q (q (w 0x19dc17882f7050a 0x5940c283470692 0xc026869300a2 0x1d52026c4870476) (w 0x18cc31183b915de 0x117c24d82ac80a3 0xc640368051091e 0x8ec00182b713be)) (q (w 0x22cc39d4063890e 0x55c3fb875f019a 0x25e31e85d30afe 0x164c1e583d11121) (w 0x124404b87548133 0x8443b084350132 0x1a6c17f8209040a 0x121c11d8003056e))) (q (q (w 0x26e3fb873a812f 0x1d5431e80e70ba6 0x1d8422f8435091a 0x18c16082f50b1e) (w 0x274434d8753012e 0x120402686d7056e 0x18e243823b0006 0x163c3b085510559)) (q (w 0x123c248845f086a 0x1a6c3a9806d00a2 0x13436b82b713a2 0x121c11d80030902) (w 0x252c04d875480a3 0x1d2a04bc1550236 0x117c2c78559006e 0x1d8201bc751091a)))) (q (q (q (w 0xdc217843512f2 0x1a6c04b87150c66 0x13436b82b713a2 0x121c11d80030902) (w 0x1fbc39d403780c6 0x1d540eb87f7048e 0x554066811b05b6 0x25e2d785d302ae)) (q (w 0xda41fd858308d1 0x26400e84f10eb6 0xf3c3ae867f051e 0x12341e683d107a6) (w 0x1d643a787530922 0xc36b82b70ea2 0x20f4156401d890e 0x7421784350ec2))) (q (q (w 0xdc4ef80970c7a 0x1a6c09c806300a2 0x13436b82b713a2 0x121c11d80030902) (w 0x1460dc8754803b 0x8ec00182b700da 0x84c0244063890e 0x1d7433f828f0132)) (q (w 0x164c1e583d107a6 0x18c01b89df00a2 0xadc00e86b90362 0x13436b875313a2) (w 0x121c11d80030902 0xde1428630803b 0x72024ca5b15c5 0xf443e4401d8906))))) (q (q (q (q (w 0x121c246848f064a 0x5dc0c28692809b 0x19dc0b9867280a3 0xbdc411405180a2) (w 0x1df403a868280c7 0x1e1c4fa878280db 0x1d634f878b0d02 0x295204bc0cd0c31)) (q (w 0x2934544409983a6 0xc2c04c8a5b0652 0x10b401884a48137 0x3e40e240cf85b6) (w 0x496263835081cf 0x1c5a073c0f101cd 0x293209dc2bb03e2 0x15cc2674185853e))) (q (q (w 0x89c38b83791252 0xcac19682a505a2 0x14dc4028a108323 0x22b20d8c507050e) (w 0x6c40dbc6650012 0x27c44248a071446 0x6c62ca850d0616 0x16440e3c13f0639)) (q (w 0x70411587bf0a0e 0xcac1ab866f00ba 0x1fd415388c30652 0x8ec2ca850d140e) (w 0x29720ffc339003a 0x8be00781d50012 0x26a14fc1ff0e95 0x7fc14f809b949e)))) (q (q (q (w 0x105c16d41ff8476 0x2a4c41e84c1097a 0x248c22b429f8aa2 0x109c2168387098a) (w 0xaee4c089a8855b 0x109c216838708ad 0xbfe2a888f285a3 0x1f4c1b1839b1139)) (q (w 0x141bb89a708ae 0x2204203855e8603 0x6fc35982d08607 0x1fc459876503e2) (w 0x174c0a98155019a 0x23c422f848d0c7a 0x121c53f83670b22 0x46c19c801d0b2a))) (q (q (w 0x29a4153832b00ba 0x25744a0863e861f 0xc3c478842f086a 0x3f411d851914fe) (w 0xce400e859502e6 0x29a4153832b00ba 0xd240e381c0861f 0xd5c33781c78b22)) (q (w 0x8ac46182350466 0x174187851306a2 0x16541538a690656 0x7fc19c801d0476) (w 0xc0c53841ff8fea 0xca419682d314de 0x22341a28509046a 0xcb2187ca7912da)))))) (q (q (q (q (q (w 0x80c52d40d181a2 0xc961a282d905b6 0x42a0dbc2f7036d 0xcc650c81ff83fe) (w 0xca416c80b51315 0x1b641538a6d0656 0x7fc198834d942a 0xd240b287dc869f)) (q (w 0x29a44f382330a9a 0xf442ca86eb0fe2 0x1c1437387130db6 0x71a1aec6e51436) (w 0xcac1198235017a 0xa9c3f88a691186 0xd741a88a1b038f 0x1bac4ee84350dca))) (q (q (w 0xb7c17882fb05ee 0x7fc36c8331069e 0xa520ffc339003a 0xddc0fa4331846e) (w 0x3ac067842d05b6 0xd3e415832a819f 0x2a22121c80b0485 0x254c26389251082)) (q (w 0x1654153893514d2 0x8cc068435d868a 0xd7404d82950662 0x26e1a381af068a) (w 0x26c10189350215 0xce400e84870476 0x1f8204dc7f5068a 0x8cc2c8832d08be)))) (q (q (q (w 0xa54198868b138e 0x7411d87050e26 0xd1c0b283450672 0xdd417e40d18fea) (w 0xcb445380ce8407 0xa5419882330b22 0x8ec1ae80d10406 0x26c1a28339003a)) (q (w 0x3ac19240cf8fea 0x1fd4067809b039e 0xa2c0c28a828137 0xd1c04d81a7050a) (w 0x1fd40ff823b068a 0x33e13482428137 0xcac10b86a90236 0xa9c53481c7140e))) (q (q (w 0x346038869d0b2a 0x3440d3c57d0d55 0x1a9c19c801d02ee 0x1fd417b82f11506) (w 0x3460ff809b05f2 0x117c34f80971165 0x1aa42c88713098e 0x71c503823506a2)) (q (w 0x69c34e859514d2 0x34433982b902fa 0xbe417b8a830d4e 0xce400e809b05e2) (w 0xd3204bc7f503fe 0x1fd404b869305f2 0x282438b409783fe 0x3462a184ce8137))))) (q (q (q (q (w 0x15c04a89650e2d 0x1c0fa89e8812b 0x69c4d98160834f 0xe9c02f41f581ee) (w 0x7fe09882ea80bf 0x2a920cac47f0329 0x145c55a42858a1a 0xbae27482ec852b)) (q (w 0x2382176c0b71495 0x11ac2c742fd8612 0xd763b38696869b 0x4521b6c7670df5) (w 0x120c0fa411582d2 0x64c241881a82d3 0xd362ab834c83eb 0xee20dcc16d0371))) (q (q (w 0xf844ed437587a6 0x14621c3c0f702b2 0xa940c88717011e 0x1654195870f00b2) (w 0x23e40080f7065a 0x29e20c8c2351511 0x50c4fe43918286 0xe86119822a873f)) (q (w 0xd1a1d3c28b144d 0x229c44d43cd85e2 0x163c1a283af011e 0xc0c1c8888d0952) (w 0x1462047c39f01ee 0x4cc38b81f10602 0x29a4195805d06ce 0x165404782a71166)))) (q (q (q (w 0x64c0cb8a4301ee 0x121c04b87f5011f 0xc0619c801d0476 0x2620dbc1b70649) (w 0x1c140db81cf0362 0xc043fa81b7830a 0xce400e809701ee 0xe1c55b43018476)) (q (w 0xb6c16c8325054a 0xefc2ca430381ee 0x2fc4008a03085a 0xabc003800d0176) (w 0xbec16c8a430606 0x65c185839f01ee 0x165414f82fe817f 0xbec18582db017e))) (q (q (w 0xce400e823b0602 0x234205fc09701ee 0xd1c1a482371402 0xa7e1e6888d135e) (w 0x5a44d982f701d9 0x4a157c0f702c2 0x4ec04a8037074e 0xf3414f82af127a)) (q (w 0x3dc0ae816100ae 0x15c076809a8027 0xde07b815d02c2 0x15042c683310691) (w 0x1c5c477802905ba 0x5740b080571402 0x15e01b82f701ee 0x15c1fb82ad034d))))))) (q (q (q (q (q (q (w 0xbdc07b80130b2a 0x5a2009c03705f2 0x6c401b82f70e0a 0xbdc07b8013036e) (w 0x2fc01b82fb006e 0x8ec243801d012e 0x135429b40138672 0x8d406c8884803b)) (q (w 0x2234196832b0322 0x71c09282dc806f 0x8ac09b8015016a 0xa9c534832b00ba) (w 0x15e1ab8544802b 0xca44d081310385 0x8cc0244095865a 0x25e1e68a690692))) (q (q (w 0x26e29086510ac9 0x2d60f685150c5d 0x60434281bb0dbd 0x3660b386c2817f) (w 0x3b61a9836111e9 0xcb209dc5e106d1 0x614187415d8236 0x71c0cd808e82c3)) (q (w 0x230c0e78357012e 0xcac02e83510456 0x59e0b082a714d2 0x26402482f10405) (w 0x3cc0db4099949e 0xd5c33781c1038e 0xcac2a5805d0456 0x2641538a6906a2)))) (q (q (q (w 0x93442f409982ce 0x29bc1ef40f394f2 0x644194825505a6 0x27f417b888d006e) (w 0x165428b80f3068a 0x21744eb40378132 0x3ce52782830a22 0x94c11288eb0091)) (q (w 0xa9c5348351124a 0x26407980370b2a 0x14f421640378fea 0x1dac0e384c501ce) (w 0x279c047865f0026 0x29a4195805d0456 0xdc2ca8161054e 0x197c00981e68093))) (q (q (w 0x25a024c049011f 0xd241a38a7905ee 0x1240478099879a 0x165400a81608093) (w 0x5602481a50336 0x19f439f81150e81 0x1d243a386d50d6e 0x98450f8528811f)) (q (w 0x271c37386db147e 0x1a0a079c19b035a 0x160c3ca8a95019e 0x6940b2821f01e6) (w 0x33e0cd81ad138e 0x13740ef85dd0c95 0x148c122801f095e 0x215c10c83951392))))) (q (q (q (q (w 0x15bc3e788630bd6 0x4a42e7826907aa 0x1e1437286a70d12 0x1e4c09387b30f6e) (w 0x213c4e3808f019e 0x6ac0d680150cbe 0xb0c0b2819b034a 0x5602480370966)) (q (w 0x5600a80990fe9 0x12741a4852d0b21 0x1c9c00a401f88e6 0x5601b8705006e) (w 0xde16b82490651 0x3b2024c2251511 0xda047c35f06ae 0xaa4535403794b6))) (q (q (w 0x152420582d0819f 0xfdc4ae82a901e2 0xadc0c386d681db 0x49e075871681e7) (w 0x251a044c08911a9 0x57a094c2a50fce 0x30c36b4161825a 0x59e28b83c88187)) (q (w 0x1a520b4c3f50a91 0x3f418c4127824e 0x49c1d181c9039a 0x5e4357408f811e) (w 0x1812061c0c30306 0x44a093c6f702f2 0x1af41b441818366 0xcaa0d3c89f030b)))) (q (q (q (w 0x1141c941b18386 0x6d402a404589e2 0x6de02e8a6880ab 0x12200fc1a5003d) (w 0x12612d825d0412 0x28920b4c55702d1 0x39c42a41bb8552 0x16aa073c4a9038a)) (q (w 0xa1c54441c784e2 0x7361b7882e8393 0x2220efc1031079 0x3bc43a408981ca) (w 0x22f414c854681cb 0x228c39e40ef8af2 0x86609a882c8407 0x1a9a10fc5990e45))) (q (q (w 0x5bc36f423b85d2 0x1d6a028c0510d46 0x1d520b7c79d02f2 0x5c4351424982f2) (w 0x92612486dc84ab 0x1b02130c16f0dc9 0x1ef2134c6dd02d6 0x240a14cc4b901a6)) (q (w 0xbca14fc3d31052 0x19aa144c28f0512 0xfbc24f428f8756 0xaa62418936854b) (w 0xabe2ba84bf0a89 0xe1448e42c3884a 0x6a424f4195832a 0xdcc3f942d187de)))))) (q (q (q (q (q (w 0x1b040c1878c85ff 0x5ac36f43018eaa 0x30e06187570d86 0x1632181c31b0fe9) (w 0x296416e853f1126 0x3ac54381ed016a 0x6e23d80030036 0x1c0205ac83902a5)) (q (w 0x19741ff430f80ca 0xcc61b18956864b 0xd8636d83d10dcd 0x1b021b3c0f91255) (w 0xca1c3c7550306 0x3ba1c8c08703ae 0x11440ef854705a6 0x139c1c6889706a2))) (q (q (w 0x15442ba883d105e 0xabe157842883bf 0xb4e27c88ff0a6d 0xa921cac2870a6d) (w 0x16242a442a5835a 0x3ec0f980b7118e 0xdc421484d1005a 0xc241859309c6)) (q (w 0x34c05a439f88f6 0x59405280508747 0xe9e1778340814b 0x19ca1cac5070729) (w 0x5ec0bf86950432 0xefe1ea85aa8433 0xe8a1e4c123129d 0x89433243cd85d2)))) (q (q (q (w 0x195450543cf8546 0xf7e498897487af 0xcaa1f0c47b1491 0x263a1e7c32d079e) (w 0x120c38243eb83de 0x7c407c88b287eb 0x17409781c087fb 0x62a203ca691172)) (q (w 0x5820c5c12d0906 0x11ec393440b831e 0x104e09781c48823 0x14541bc81ef09a5) (w 0x4bc0e08328882f 0x24c41ef812f8ffe 0xcb409887fe87bf 0x4c4209442d8652))) (q (q (w 0x4c409744138656 0x7fe0ff800e825f 0x2252097c12f12e9 0x1cd437386a901a6) (w 0x102e241840a8877 0x2282225c13f0691 0xb9c251444f84be 0x101420488e288a3)) (q (w 0x1014206886e88ab 0x155445e8a8088b7 0xc92230c405081a 0xccc3e681d90b4e) (w 0xa642e680b5066a 0x5ac173894f01a6 0xfb4066890483b3 0xa7a192c3d10c32))))) (q (q (q (q (w 0x11a647c817708ba 0x2ba2238c5830f59 0xcaa245c60910fa 0x160c00b8497826a) (w 0xa6c066842b06e6 0x122c2d48803059a 0xb84072847103b6 0x994419887c81cb)) (q (w 0x1e4434181db0947 0x119c072875500da 0x11ec0ca81990b32 0x59421f882f08de) (w 0x1a9c09183a280db 0x76c2c186c70dca 0x203c12240e588e2 0x162429b8a1704be))) (q (q (w 0x200c26a829b0a8e 0x122c0ed85a908a2 0x39416889c708e2 0x5941a883e10cbe) (w 0x396173847b104a 0x1a0a1d1c8391129 0x34c35082d10946 0x1e4403f81db0746)) (q (w 0x197c17380e50dba 0x11ec412816507c2 0x2b0403682e308ce 0x209423583e70cbe) (w 0x1c7421f847b105e 0x1b62ad87f507c2 0x396439829b0655 0x5c3d98219026a)))) (q (q (q (w 0xf9e363875b0d4e 0x1a84423821901c9 0x160c36087550f2a 0x197c0ca82a907ce) (w 0xdc421580cd0e4e 0x1a943d940e588f6 0x1a943ca42198d8e 0x1fc10c85830d82)) (q (w 0x3941718a1705ce 0x10ac06687270cbe 0xfdc233847b06e2 0x11bc417843f0276) (w 0x11ec0368ac108d6 0x1a22072c55b0fea 0xf2c1ea849f0332 0xfbc0cc849e8433))) (w 0x8640bd81c687cf 0x1ecc353868909ae 0xe3c6c70f5a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,123160269013145),(4,98967590600839),(7,98967590600843),(9,106115153797167),(10,136354341593271),(11,80273610948714),(13,74962367014717750802571417),(14,1085497266528452713),(15,123709957873821),(17,106691651544554202632413198),(27,56524071293059089365827752),(32,1022417731935420554),(34,40047374898444427758836872034806734993),(36,71937986182618902122774670),(37,12987052816778924777545),(38,871584749913088801011032358944),(40,1008893188151312417),(41,27203930336646697224339496),(42,37222846517228018622968136861435986064),(43,134156727894211),(45,8781650092566125314246),(47,14832722075),(48,1067455928105058472),(49,1085473625350676640),(53,69518842685763405895426071),(54,41210997091621188583226382211582705820),(58,5030631862445306618696730487144504),(68,999895335215243409),(71,614085967522666196054358179974),(73,113811198828679),(74,873801143456866438),(75,8965986917367544086688),(76,9150666030585929457824),(77,36574286196933771584536624),(80,4868293345967603203088656224075916),(82,8265010635967833505825),(86,1396214294466838550),(88,130857454854339),(90,16926990787607296603275286),(92,116009685147786),(95,1008893188419747873),(97,1008911880251736097),(99,98967926169768),(103,133603012305043),(104,73450803871286449283686566),(108,8264843959342521901081),(109,8191196629828960985235),(111,1966192),(112,999886538719502471),(113,56524108186543937176166553),(114,41210997066862387797518776713600221340),(115,8375821717445345886342),(118,74962366942655206277709971),(119,616567893005251421378190950552),(121,864778000075071521),(133,242),(138,34156102417216046910119953),(144,1094477525936357548),(146,16040878247),(147,58034269170230913495998497),(148,69520134534379144305860742),(149,106114214731921),(151,8965991420965426380934),(157,69823657410007643719303362),(158,828762948831117480),(161,1080963428250927248),(164,8892402629997260775591),(165,990879889489027212),(174,12550750235),(175,8191228169869826711706),(176,8191228169869826711709),(179,8191286724913870004366),(180,16309199026),(183,1008911876761067551),(190,711654513232846881),(192,37222765357868766613652257921465188488),(194,614091106047866521319976272066),(195,711652310518341665),(196,1008911880251637793),(197,102815008792729),(200,130304208887976),(202,8301953678007220822169),(209,1013431975707648145),(211,5030634340744122542653246090526870),(216,7158178958401818673286),(219,1094477526070419595),(220,3579078221848289452046),(221,133605830877331),(222,194621209395299),(223,873790146729820294),(224,873792345753075846),(225,873796743799586950),(226,124804368777350),(227,179610332790394023787220042594916871739555604876238904),(228,8892199937224012554408),(229,873793445264703622),(230,1013431426086396098),(232,16309420213),(234,107214464712872),(236,1349350270552471929002987655059153351614873625),(238,10847144907794660253702),(239,616567590109695719419233714368),(243,15033909344),(249,819750800968704134),(250,106113543643278),(251,1035927981128999046),(254,247606446115904219445924741148),(255,842272097640358027),(257,1013423729303634080),(269,2170465435547780508135207559380998),(270,511804786532145901127382703466076384280604),(271,9150449851754151936057),(272,6899798441129872670736),(273,842270997457633426),(277,95669055742090),(278,16376529077),(279,98967590600871),(285,684613670927802423),(287,9799024774),(289,14508844018487257410519054),(292,864777996384026657),(293,8781519472781755277483),(295,100067437764751),(296,1076466425558990991),(298,8264825944946159919135),(304,1008911880251326497),(308,711654509071835169),(310,123159127523403),(315,8781492448434943303822),(322,1085494517279621265),(324,1085466478122246234),(327,1085498366912733360),(328,72846045642422323411910808),(329,71937986182620551457398954),(330,932341341542989959),(331,1080969475564880016),(332,19647258425742143007178777),(334,11289920815357093109778),(335,29319845682366284873023505),(336,1884262),(338,8302034751047320739985),(340,127008089825415),(342,5030639292806548086617042710626454),(343,75264635376620353927921814),(346,4316799350066922192914),(347,864774697848676383),(348,106114483200145),(349,16376529073),(350,116560246309013),(353,75264635376620354330624210),(354,871584748658467005220858331168),(360,8302034751047320412305),(361,74962293209714411527741616),(368,12885647424),(369,1572928),(373,1121523315976691881),(374,12550594707),(375,1116992773347090489),(377,98967590600794),(382,123708011520153),(383,999911280952418439),(384,1008911880116977697),(385,59),(387,136903694655641),(389,16712081601),(391,5792935244414451761242),(393,1116998273120780440),(395,1116994424628682904),(398,86871888846983),(402,36890458163309572958070535187536797710),(408,123160135016604),(411,247606446115881701997610811420),(413,136349643186265),(422,16309297365),(423,6899884010621700358202),(424,1884387),(426,127007485771918),(430,27202970889757340920266758),(432,8855364983771751915550),(435,999917878022430855),(438,3431499767861029175324),(442,12322861933837510909966),(445,1035941177416278150),(447,16242180192),(449,1067475718978773158),(451,864776896872398881),(453,1085498366644265136),(456,59848285106969610317520935),(458,1085495067505336493),(461,13691871370),(463,330794508326314013579249966160329752101038),(464,97318457401482),(465,195611453197918226425913270294),(466,71939277553795899520565386),(467,96723215973969593341706272),(479,279805883864684250897179738129),(480,596759038213129608598327443650),(481,936862535504150670),(482,1121502422369714342),(483,71939609680754869359984774),(484,10551947467966604615705),(486,36572035356345020692250649),(487,1094477525533655194),(491,67103352927907751042203800),(493,1013426478418354370),(494,1085484072456282306),(495,8965991420966634496134),(496,16175079599),(497,1013428677307007121),(499,8302034751047320461457),(500,1013426478418247825),(501,8781690607368437637255),(502,12987016787981905813536),(506,16175128735),(508,16617317571321613030285861654378921990),(510,1094501715594895495),(511,113652751966364216383176756),(513,7158178969947227742342),(515,8965991420967171367046),(517,873804443132616861),(519,927821796849270862),(520,15503990959),(521,1022419931696963718),(523,127008761045127),(534,8965991420966298951814),(539,10469728284),(541,5801363412875189371982506428325920),(542,1076475771407745158),(543,123709890961602),(549,995401632333406363),(550,8302034753245873905809),(551,8781523980229539086385),(552,1042418959786412277015595376678),(554,69521425977622534049824962),(557,1094496219781619895),(560,5050921696969480116896857270435992),(562,1277980),(563,2031736),(564,3579082731498452017169),(566,1013431425616593053),(568,15435874395),(570,134156727574675),(578,16040878255),(585,299616551934913576221182001177),(586,1008905284121591904),(587,102816283877515),(589,16712098012),(594,8486502188486216564870),(595,1022413884181561479),(603,13208413754460270772294),(605,13208413754460270542886),(621,13208413748962376736809),(623,13282160193960348811304),(633,136905573867689),(636,74962293209714411527602344),(655,1697919189174255696),(656,13577348635934797389872),(662,15906513073),(669,16107044971),(679,1675403390463148084),(685,1490998),(689,1020099166546597742856454406176),(690,13872496542763753201752),(709,136905507045596),(715,14351864145614343323654),(716,1116998270905163831),(717,1085466478256726161),(719,14315123789751604543522),(720,2312442300355490579888528234397714),(722,15089733908562725388294),(723,15089887040847405711394),(724,3449143),(725,34155991687204313848217632),(726,3514655),(727,3547439),(737,3449113),(738,14508844000472858901004305),(740,11806425149669892284448),(745,3547423),(746,14499591230488700059682),(747,14647165183078376472610),(748,8781438401939000901767),(751,1004405532986228875),(757,3481903),(759,106114617548960),(761,3186995),(763,3383607),(767,3547447),(769,106115221545129),(770,711649014735487006),(775,3547457),(776,3285347),(777,2028448957264014187361744988487686),(778,14942313105852063088706),(782,15052993570294320398402),(785,3383631),(786,3481935),(789,15101190319),(790,130304678707374),(796,3023201),(797,1099011914909311159),(800,3383655),(801,873792346222944394),(802,3481959),(803,2271889873848535090615370251567138),(806,3579064710499651502097),(809,1802357),(815,1425454),(817,13023946315373113827416),(818,98968060395688),(822,102816284000428),(828,121510599205058),(837,1080977169931051089),(858,67),(886,783706608773414958),(888,819735405792378934),(892,24181431311140196295327758),(894,1008892084880662555),(896,80273610948698),(897,1008886590141939808),(898,16175128798),(900,127008828539079),(902,1292595222710714416),(903,95669055742095),(905,15503966415),(906,3383583),(909,8264925050529462878257),(911,1080959577744744497),(915,15503966383),(950,4888650045273050160963861810184224),(954,7121276478999942758446),(955,41210997066852412905024768521708699798),(984,9150621011629736509529),(991,132504104575136),(992,9150621011627119288416),(993,19647110820264355939139598),(994,69518842983037269615321177),(995,19647258394225192691040270),(996,9150666047626010296409),(997,12550815771),(998,3449209),(999,34155069322960336895287313),(1000,1445722008624889912),(1002,119310703411353),(1003,3383599),(1005,299615645461932312132019552281),(1006,36574286124865180886564896),(1012,74962256325246109491986630),(1013,127007553347786),(1014,133605830647955),(1017,999911280751091847),(1018,186),(1023,8965991420966902775942),(1025,11437526296992653131814),(1026,122059818082454),(1028,1896081971361939512),(1030,14206428078128464511844366),(1031,11179569179656989171726),(1032,10551974489564368805902),(1035,869297544836251801),(1036,1116998273120706712),(1038,3514721),(1039,279803768724178326555694850080),(1042,8892344075504450085024),(1045,707150362641645626),(1047,123709890822338),(1048,120959232483488),(1049,1445681871819423758),(1050,1400655221998616608),(1051,1292563332980850710),(1053,16926990841650492131688462),(1054,136905506881720),(1055,1949921),(1056,869297544769192109),(1057,12550815883),(1058,14508844000472858901004302),(1059,842260551895662682),(1061,132504104665263),(1062,136905506963634),(1065,136905507012824),(1067,24181431293125797785845777),(1069,130857387450534),(1070,1117025214175502509),(1073,3481969),(1074,11806208971939372072977),(1075,1035927975893524519),(1077,102816753819802),(1078,16175055055),(1079,1099011913835569335),(1080,13872496542762679066649),(1084,13872496542762075086873),(1086,96718529974000387191210001),(1089,1076485117055426698),(1093,11437765008663691845682),(1094,136355684122804),(1095,1657454966879428688),(1098,10551893420373096783894),(1099,128108004450454),(1100,122059884912775),(1101,999920627405652118),(1104,8781523980229606236330),(1105,123709622419650),(1106,1693474414291255352),(1108,8781442908838773768327),(1109,9187577558973267247304),(1111,8855306449626147848336),(1112,9150454355355659141272),(1113,1094477526070509718),(1114,1855604000876593208),(1116,133603213631642),(1117,127008761307302),(1118,136905573990569),(1119,8154384215269987958920),(1120,29319845722898681519357974),(1121,1094498968359362743),(1122,1121523865061171383),(1125,106115221397657),(1126,1013429226861772953),(1129,127007687565462),(1131,13577312604388730871887),(1132,12987052816778052313120),(1133,1035925232752582790),(1135,122060287918215),(1137,69521425955102886645530818),(1138,122059885166681),(1139,111225344855148633803726895),(1140,8486331036855090659496),(1143,122059884716167),(1144,16712098028),(1147,1094504467058352298),(1150,102816283877533),(1152,127008090243279),(1153,10551893412126692425745),(1156,101167352135815),(1158,11843318655411108053024),(1159,118761349963929),(1160,121509458231453),(1163,132506655146185),(1164,1121527164602958025),(1165,1085498367919333552),(1167,8892402627796627103889),(1169,16309305557),(1170,133605830860978),(1171,1115169303443433507736411460740919381498912774),(1174,29319845686869884500394006),(1175,133605830910133),(1176,102816082534539),(1177,106115221414045),(1178,1094477526137757862),(1180,136902151168176),(1183,136903761952962),(1187,842273746773524627),(1191,10551785325185745502233),(1192,16376537261),(1193,73450729886136926427553966),(1194,9187573055373639614641),(1196,136902151168160),(1197,1950160347168391206),(1199,73450729886136376067539078),(1200,1094477525197996179),(1201,1949903),(1208,10588976097642378879001),(1209,34155991763780352463994912),(1210,8965991420965225054342),(1211,8265069165717538734161),(1213,16926990841650492131713038),(1215,16309256373),(1217,999917878424813703),(1219,123708346933398),(1221,873792346357121158),(1224,6715263414508368551990),(1225,8781695141208057569449),(1228,106114483224721),(1229,133603213394067),(1230,14765400237),(1231,1040428282691272873),(1232,12550750355),(1233,10551947455322220896270),(1236,16376529068),(1237,1040432681274695830),(1238,4827693860812459306241722286162054),(1240,100617260753031),(1243,134155452711068),(1244,1445686270402904102),(1245,13873054991866326212696),(1246,8486511180284925698087),(1247,14765629613),(1250,1121529913046163639),(1251,927828394320977935),(1253,1035927981732978822),(1254,131954348826784),(1257,8781519472781755277454),(1258,58640023505268317957251218),(1260,8781523980229606236333),(1264,9003105614084372316335),(1266,131957301805227),(1267,134156459008138),(1269,1080977166776803345),(1271,1116976276981891161),(1273,1071953480082833423),(1274,36574175471427282584936465),(1275,1085494518353567920),(1276,9150454355355390812312),(1277,106115020071065),(1279,117570471175457090184601610),(1282,999901932352168075),(1283,16175194339),(1286,8781442908838773792903),(1287,1071953480082710663),(1288,129756399468738),(1291,1294366),(1295,711627570298839070),(1296,1085484072456175761),(1298,133605830836371),(1300,134704335896755),(1301,75263823598263028034232470),(1302,1103483076057931942),(1303,106115221545133),(1304,1071953480082833547),(1305,8929061902373466046630),(1306,7969822195093433688199),(1307,8117342099539577962640),(1308,75264635363083714307678375),(1309,75264635363083714307678358),(1310,7158160953349493571718),(1315,711654513434615946),(1316,16175055023),(1321,16175038637),(1323,130304678707373),(1324,124806650757288),(1327,136902151102633),(1328,13872496542763753201720),(1332,133603213631658),(1334,1094477526137757831),(1337,74962256302702819634667672),(1338,1044959919865118855),(1339,102816686727315),(1342,1040432681274720431),(1343,1076490618572988554),(1346,98967590600810),(1348,98967590625448),(1350,927840490828922958),(1351,8486430115490425069607),(1352,13825949774),(1358,14899937475),(1360,15839207605),(1361,1121529910898655389),(1366,1445673074652561422),(1367,130845172359183),(1368,1071952929924194439),(1373,995398333932773533),(1376,1687630),(1378,6641602578040927518875),(1381,1062956177238188213),(1382,15033172059),(1387,1835104),(1389,134702188167317),(1391,711654513434574991),(1393,842272098311569576),(1394,102816418201768),(1395,6899893026069574566044),(1396,9664421904),(1397,1179664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1353263,get4 s1353263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1353263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5fc10cc271077d 0x1e443ca868309ae 0xb8c0e385830d82 0x6542cc83e708ce) (w 0x10fc417846f08f6 0xb4410c8688838f 0x48c26b81d90d4e 0x1b943d687b302d6)) (q (w 0x160c38387a50d8e 0xb8423d853905ce 0x9c43e143bf88ce 0x13f4290407380e6) (w 0xed43208863096e 0x16ac3e186070c16 0xe9e26b82e7074e 0x17321dac3d70a95))) (q (q (w 0x25ec0ab82b51012 0x170c304415781a6 0xccc060833d01fe 0x165c2d9859f006a) (w 0x9ac137815700f6 0x47408f8073074e 0x1e3c35080d303b2 0x135c0b582e70dfe)) (q (w 0x86434140358f32 0x5ac26b803505a2 0x1b743c8879505ce 0x1b043c987990eaa) (w 0xc0c29c81c7077e 0x2b0403686b508f6 0x394417837d087e 0x3542d240358ab6)))) (q (q (q (w 0x54c30e807700f6 0x48c21884331346 0x1e94372879d0e2a 0xd042c186070e0e) (w 0xebc147876d04be 0x1b6173839d0756 0x123c06b80d5124d 0x20740a989a30096)) (q (w 0x48c303860d0e2a 0x9cc03f81b88097 0x175c29a85f10796 0x254454281f909ca) (w 0xd0419e83350666 0xa7c344859b0096 0x1e94372879d0246 0x5a415185830e0e))) (q (q (w 0x1b423c83fb081a 0x1ad41fa850d0a36 0x119c21b82e708be 0x1fd41fa80c305c2) (w 0x1a0a025cac1006a 0x123c15883d30512 0x196c3e6881d07fe 0xd0430a86090c1a)) (q (w 0x97c26a84330862 0xebc147852f0eda 0x1d9c22f839d0756 0x28c43ff406d8f1e) (w 0xc1bc828900e7 0x27bc21384290d06 0x12340eb80cd07a6 0x207440182cb091e))))) (q (q (q (q (w 0x1434303860d0bee 0xa6c3cc82e70f1a 0x137c1ff407b8546 0x1f7431a84330f9a) (w 0x19741e5854f091e 0x13942d385350c92 0xccc4a882f303f2 0xd0419e825f066a)) (q (w 0x5a420482a300f6 0x11e41fd8405081a 0x1d543c682e700da 0x1e3c37f86c10f32) (w 0xfd40618ac10096 0x14e422f851b0a1a 0x12e25980350fea 0x160c3d9881f0f39))) (q (q (w 0x1c9c32f406d85ce 0x1ee241845f00da 0x160c36381830f39 0x1c9c38c407b80f6) (w 0x1e543c68183103e 0x119c173807b0d82 0x2b04171848308be 0x167a03dc04b006a)) (q (w 0xcf4135826f0666 0x1dc30789ff0682 0xfb449681b90c7a 0x1b943d9812307a2) (w 0x160c38387a50d8e 0xb8423382e7159a 0x552060c6b50186 0xa7408d8803155e)))) (q (q (q (w 0x17cc0e080ab1336 0x22842cf83eb0452 0x9ac13783330d06 0xd0419e825f04e2) (w 0x145430785d30bfe 0x207c1f687190c7a 0x1b743ca878d05ce 0x1bfc36087990eaa)) (q (w 0x30406185390f1e 0x117c025807b1582 0x156c01a87f50606 0x7600e84508097) (w 0x1e405784310c25 0xb3426c848d00fa 0x114440e82451006 0x182430687d70bee))) (q (q (w 0xb9c0ed83410c0e 0x2044b0801680f3 0x2a43878159010a 0x1a2410981cf117e) (w 0x97c132853709f2 0xeac1ce845f00f2 0x1c1c32f83b1075e 0x1eb43ad87b70f4a)) (q (w 0x60c3ad407b8b06 0x2ae2c1807d8d8e 0x6c203dcacd00f6 0x1c3c042808112c2) (w 0x84c0e788bf0442 0x99429b84f90d06 0x1e340c1807904be 0x1b043cc87550f22)))))) (q (q (q (q (q (w 0x1fd403d878f0dfe 0x197c56086b5073a 0xebc19881850a22 0xd4449184790756) (w 0x1ee025803508be 0x268c12f801d0b99 0x1eb403f81db00f2 0x1c1c3d286c70dca)) (q (w 0x1ad42338acd0b06 0x91c199821a803b 0x114430485e9067a 0x35c06a853709aa) (w 0x1e41d1825f04c6 0x1e34173807f03b6 0x1e4c3cc86dd0f22 0x743c786ff0d82))) (q (q (w 0x156c03d80c305c6 0x144432f8ac10d6a 0xe7422f8331030a 0x248c23c83af0756) (w 0x7601a804b06a2 0x9c435380890d11 0xf444b9865f0fb6 0x1ecc26b82e700da)) (q (w 0x160c3db875b0f5a 0x1b60608483159a 0xccc219843100a5 0x183c3e6833d0ad6) (w 0x18f431a826b04de 0x135c17383ed12e6 0x1d543c887950f1a 0x14e03686c10f32)))) (q (q (q (w 0xc042c1807d1599 0x248c23c839d00a6 0x12c00e8ac106a2 0x762ad845f006a) (w 0x114201ac0d30745 0x1e6c3e0860903b6 0x12e173881f0b92 0x285a029c44f0681)) (q (w 0x181c3eb824500fe 0x37a036c2e70682 0x2b5c23382e7103e 0x11cc22f8ac10e0a) (w 0x156c393865f003a 0x21f4445868680f3 0xb1431e860f0bfe 0x57c195818d0536))) (q (q (w 0x197c22f812d0316 0x194097407b85ce 0x67402182ff0152 0x34c34488050d4e) (w 0xe8c12f8265019a 0x1b943d681db00da 0x1f61738a490cbe 0xfdc17f830f0151)) (q (w 0x226c350819d0086 0x3340698683100a 0x1b41d1825f04ca 0x160c3c886dd03b6) (w 0xb9c56b807b00fa 0x197c488847308ee 0x7456084671492 0x1a9a03dc7f500f2))))) (q (q (q (q (w 0x1a8203ec7ad0fb6 0x1f42c187910fb6 0x119c56b80df07a2 0x12c06f40818b32) (w 0xf7c32f846708be 0x1ec560808105fe 0x1fd4488847308ee 0x12e2ad8079003a)) (q (w 0x58456b8179142d 0x11cc02587f502ca 0x23da025c2e3003a 0x74400482250706) (w 0x105c53a84e309d6 0x2baa03cc3df03de 0x1ee12f8265050a 0x75c03d806d08cd))) (q (q (w 0x120c2c984e309a2 0x174c21d406d86e2 0x13440f863d00f7 0xbbc241806d15ae) (w 0x197c0018ac10ab6 0x11741ae406d80f2 0x188c0aa83b9009e 0x123c31e86330ba6)) (q (w 0xa6c41d80d515ae 0x162416f8547142e 0x246c03782150796 0x22a40f1803f0a6a) (w 0x217400484f104fe 0x120c2c9830308be 0x6600c8351125e 0x37c2c183d100f9)))) (q (q (q (w 0x11441c88688807f 0xfb426b84690c6a 0x285c2c187b30f5a 0xb9c01f80e9007a) (w 0x87419e403d86e6 0x9ac137860f0f9a 0xfb44b9863d0c6a 0x1bfc3c8879509ae)) (q (w 0x119c173803d0f1e 0xf7c09c801915ae 0x2444181806d1582 0x74239804b0906) (w 0xf62ad845f0fea 0x1a9c01ac1db0069 0x1a82027c6e50f5a 0x160c3c886dd006a))) (q (q (w 0xbbc560855b009e 0x1b401e865f0006 0x2444241847308be 0xd600e87f50096) (w 0x9dc49785d90011 0xf7c03c808706a2 0x95436f403d8b26 0x62401e8003030e)) (q (w 0x24442418473006a 0xb8c00e87f50096 0xd603a877e803b 0x1a2c01f89ef0fb9) (w 0xb7c01a8ad708ce 0x1504194824d068a 0x115c45888e3032e 0x15342ca8485125e))))))) (q (q (q (q (q (q (w 0x64c12881f4807b 0x22c40b2803c807f 0x1654242892f007e 0x8a418e81c0807b) (w 0xfdc2a083290656 0xd140868348807f 0x115c15589d50097 0xf401f88e30a96)) (q (w 0x121422a892f136e 0x20bc2ca87271492 0x27e201ec7f5003a 0x1a82036c9a90576) (w 0x156a03ac6a70b06 0x20623380750926 0x22c40cb868b02ca 0x2b5c036854d0ab2))) (q (q (w 0xca2042c70508be 0x13ec1bc88ef01a2 0x205c18481cb0466 0xd241a38a05049e) (w 0x2140c981f501b6 0x1fd400e882f0e0a 0xa341438ae4810b 0x11e41d583af05a6)) (q (w 0xd4422a8519125e 0x1ea044c82f0b2a 0x134040863d07a2 0x1564458816515ae) (w 0x1ee560806d0a9a 0x1ecc03f83d10371 0x2be2c186c70dca 0xc94011825f0095)))) (q (q (q (w 0x1b741e883ed00fe 0x2bc56b87930f2a 0x205a011cad71582 0x59405f83471332) (w 0x1c14042807b0046 0x20bc01e865f0112 0x8e3fa801d08be 0x66c0ca88af1161)) (q (w 0xc74195403d86c6 0x12e03680fb0a82 0xaec1c6853d099d 0xbf41a4849f03e6) (w 0xf402581ab05fe 0x1c1409d842b07ee 0xa941b283710e4e 0x22c201ec3631146))) (q (q (w 0x12e1b1819b032a 0x1b6c34f81230799 0x1e2c35f8729151e 0x8ec027407b8efa) (w 0x13e23385830e66 0x76c06982e90745 0x1cac3cc87910d42 0x6ac03d8a17009e)) (q (w 0xf84412865f02ca 0x24bc02583631146 0xed2027c03d06a2 0xf3a01fc06d007e) (w 0x6ac17e85ef158a 0x12c0278519007e 0x228c01e8351125e 0x165401183630662))))) (q (q (q (q (w 0xb22011c01d0fea 0x88a01ec83b00d6 0x133a01fc3f70a82 0xf5c07d838f1132) (w 0xcac29f8541055a 0x1564458813f1336 0xdc4239859500da 0x8cc216404b8e0a)) (q (w 0x232c17f8349102e 0x102c23b804b033e 0x26441dd404b9222 0x18cc2ff8623007a) (w 0x285c56b82c50c7a 0xdac01ec9c71582 0xd1407d82df0856 0x16344f38527000a))) (q (q (w 0x22c40b283b50a82 0x165414d8351125e 0x1cc2027ca490cbe 0x15ac4088247096a) (w 0x1d42d785d30f9a 0xb1431e863508ce 0x271c50b8ad7007a 0xa341a282df007b)) (q (w 0x19e41c783950cca 0x292432f804f085e 0x266c0d081651222 0xcac14d832d042e) (w 0xd4449788b1027e 0x8c239840b0096 0x13e22f801d0fea 0x119c56b868b0fb9)))) (q (q (q (w 0xf5c16f842f00d7 0x9342a68541068a 0xcac027851900da 0x59409f81a1065a) (w 0x102c23985951162 0x8c0258351125e 0x252025c7f5003a 0xbfc1a488170466)) (q (w 0x2444025819f1196 0x1fd400e802308ee 0x1fc50f86e48047 0x2b5a025c3bb076e) (w 0x12c3118633091e 0xdac12d865f1582 0x247c26883cb013a 0xa8c33284e5040a))) (q (q (w 0xd0c147847902d2 0xc5c22f8165035e 0xa0c090404b8522 0xc5c02583491162) (w 0x120c23d85930522 0xeec0aa83608097 0xdac195806f0236 0x81426887ff0092)) (q (w 0xfac18a8a730452 0x59414083451142 0xf44040404f9162 0x188c027865f0876) (w 0x13431e86330ba6 0x2b5c2a68165035e 0x7440368ac11162 0x1fd400e845f0096)))))) (q (q (q (q (q (w 0x8c241847b0b26 0x2041e880de8097 0x15340b2818515ae 0x11e44db88b10756) (w 0xd445608923125e 0x1fd400e845f0096 0x8c23d83310b26 0x1364ec88168097)) (q (w 0x2b9a027c84b0506 0xd1203dc27504f6 0x13c0e8807b009a 0x1fd400e804b0006) (w 0x8c241847b0b26 0x11ec00c855a8097 0xf7c03c80a51582 0x4e4011848308f6))) (q (q (w 0x1fd400e804b1222 0x64414689f68033 0x14fc2a1858d073e 0x4fc55d832d0546) (w 0x1efc090404d922e 0xa340e4404f9162 0x2b5c19d803c80f3 0x85c03c834505be)) (q (w 0x134196829b0546 0x59409f81a11576 0x117c00c865f009e 0x2444011848308f6) (w 0x663fa801d0096 0x68456b868b0101 0x1b4458854d02ca 0x11ec22f801903a2)))) (q (q (q (w 0x6600e804b0046 0x232c00185ef102d 0x1fd40258019033e 0x66011847b003a) (w 0x1b7a00ec44103bd 0x1e743cf8685022a 0x1182011c78d0d86 0x1fd401ec9b70812)) (q (w 0x12e00c801d0aa2 0x642a88455136d 0x10144db404d8662 0x12c224804d0586) (w 0x7600c8551003a 0xf623d85510079 0x89447882371141 0xc1c00188bd15ce))) (q (q (w 0x11ec241803d0892 0x15443fa801d0b26 0x3ec44b401d8032 0x11ec0cd882f063a) (w 0x120c18e80fa807b 0x22ac20282c3055e 0xd2401e8331136e 0x64415d832d1342)) (q (w 0x15d445e8305061a 0x16341d7893f107a 0x15443fa801d0616 0x4c40a2401d8032) (w 0xbfc08081030386 0x2284001403d912e 0x3bc155803d0b26 0x27941a88239109a))))) (q (q (q (q (w 0x13b455189a90576 0x154449f857509ce 0xf6488847708e6 0x64415d844b0659) (w 0x15d4276803d060a 0x244449f8aa309e6 0x154400e847711e2 0x262a00cc7f50032)) (q (w 0x10fc45c8a6906ce 0x26a200ec1bb105e 0x14f449a80eb1032 0xdc409d84c70856) (w 0xd44503882f087e 0x165422d846f003a 0x206200ec7f50032 0x8ac09b8a6d01c6))) (q (q (w 0x22e4534805d011e 0x16545248a070376 0x12e0db88b8807b 0x741fe804d811e) (w 0x132027c0190fea 0xa9c02785191362 0x1fd400e803d0b2a 0x1314252403d8032)) (q (w 0xfdc06e81bb01ce 0xf4003800d01da 0x3600c8595003a 0x9e453e8aa115cd) (w 0xc6406781ca803b 0xc5658ae71086 0x14bc1fe84e5003a 0x116c153828f030a)))) (q (q (q (w 0xeac241847b0b26 0xa9c3bb401d875e 0xf40788136807b 0x6c565804b12ea) (w 0x11e41d7848307fa 0x4da00dc45b08f6 0xd440dd88b90096 0xcc423c801d0036)) (q (w 0x116c006847b0906 0xbfa006c0190fea 0xda411588190006 0x29a402589b114da) (w 0x3423b8473080e 0x643fa82a708b6 0x3400a8018801b 0x7622b84288037))) (q (q (w 0x251c17c83510992 0xfc53b80f10376 0xa9c4db83310446 0x18c04b403d88b6) (w 0x120c01e8abb0132 0xa9c006801b08f6 0x712006c0190fea 0xfdc4e283fd0096)) (q (w 0x27141a8855110de 0xf61d788f08037 0x64006801b0fe9 0x1da42c18770801b) (w 0x28f2006c00d0033 0x197a00dc2dd1362 0xd6402b403f8092 0x15442828369009b)))))))) (q (q (q (q (q (q (q (w 0xa40fb404f8b16 0x15e03281468053 0x18e17a8a2d0af1 0x19624080f91305) (w 0xd02036c07f0775 0x145c4b14079921a 0x206462801480f7 0x2162e687cd1149)) (q (w 0x9141a081fd067d 0x173c38a85eb0c0e 0x99c03f81550486 0x6a446684a08113) (w 0x20e0418276811f 0x22e14a808b0385 0xf0a04ac3a502cd 0x1fc01f405f80be))) (q (q (w 0x26b201fc59300de 0x87a007c00f0012 0xfa424e409785de 0x9e44ec40998332) (w 0x5c414c409d8a22 0x43c23684a0814b 0x10e03380a90086 0x2be2c989d304b5)) (q (w 0xd12060c2f70c05 0xde51780c1006e 0x3061f2850f0a65 0x33e0438039014d) (w 0x29c0a080270225 0x1242053c0390152 0x18cc2b583410a3a 0x173438a87cd0c0e)))) (q (q (q (w 0x89413a88a08153 0x964014825681a3 0x20bc22982d08053 0xf4424840db889a) (w 0x396100864681bb 0xd241a38209018d 0x2e41a888c281cf 0x2e6114893503da)) (q (w 0x1d5a075c2690ea9 0x99c12040ed856e 0x3c6178803681df 0x28bc13a82250525) (w 0xc843e340ff8b26 0x2ab419f41018486 0x1fc080831f0646 0xd8c17f410184ce))) (q (q (w 0x24cc43580e68207 0x43e096832d031e 0x45617388351005 0x230205dc0bb15bd) (w 0x1e3208ec17313de 0x47e075824908e6 0x2192090c47d0005 0x1c613280711066)) (q (w 0x3b2091c2a70215 0x11bc4df40ed82e2 0x6240988056825b 0x4f202bc1650186) (w 0x1bb2078c0f103c2 0x210c17687030026 0x210416c890901e2 0x48c17d83c501e3))))) (q (q (q (q (w 0x48c07882d6825f 0xbc407f8ae281e3 0x4c3ba40ff85ee 0x4ee17b82f1092a) (w 0x22cc09484c90851 0xc7422b80bd0fda 0x2aec1988223148e 0x163444685910aae)) (q (w 0x56c17c82351086 0xca4178832b01ce 0x3c409180ff0276 0x258c00640bd825e) (w 0x2f43fa40f18b26 0x4a617d8a2e81ff 0x4be3ce83990df1 0x1a1438d80510b89))) (q (q (w 0x3fc2ca413b82a2 0x2f209ec5170c56 0x4f4252413f88f6 0x28ec4d581eb1452) (w 0x5417d82db05b2 0x4a60948014828b 0x78451c855d1519 0x4a6094801505f6)) (q (w 0x15dc1c7872709ed 0x9ec4ea8063057e 0xf1405b876505f6 0xbec0948345002a) (w 0x18e09e8145002a 0xd2c05bc1ad03cd 0x4ec07b86de8253 0x1104066865f0f3e)))) (q (q (q (w 0x81c04081050252 0x144c46d88e90696 0x197c009801505f6 0x165416a802d03ae) (w 0x4c05b89588103 0x154415d40b7802a 0x24e40a18a3301ef 0x20405b801505f6)) (q (w 0x110451540818cbe 0x4c0f38081002a 0x18e0318a910cbe 0x28bc546855d0459) (w 0xc2c00a408185f6 0x11ec07f406380c6 0x297c040406380c6 0x18c05e813d002a))) (q (q (w 0x1c4c4a9837e8103 0x4c17d89390efe 0x197c03180bd002a 0xbec01b40138102) (w 0x4c23d8063002a 0x4c23d8014806f 0x20609180628027 0xdc04088410cd9)) (q (w 0xc2c031801305f6 0x4e031813f002a 0xde2ca850f1581 0xbe018802f1165) (w 0x7040e283571185 0x257a031ca6905da 0x22e43f68485098e 0xa9c00382ed05ba)))))) (q (q (q (q (q (w 0xb7409285948103 0x11dc18e40b7854e 0xc643f980e30b22 0x64428c80650ae2) (w 0x165401781f114d2 0xb0416e82051172 0xbe15382d90a8e 0x4c017804b037d)) (q (w 0xb742ca8081006e 0xa9c05b88c306ae 0xbc1298a68805f 0xbe2ca82a705ba) (w 0xde02580f900c5 0x1f442e4402f805e 0x2064dc85c880cb 0x2de138870d1205))) (q (q (w 0x71205ec50f0781 0x18ec23a835107fa 0x3e6085804b0582 0x19b407c80b905b1) (w 0x2e60e9810b14d2 0x89454281e10035 0x29a402580b90ee2 0xdc085401b8216)) (q (w 0x1fc0b2880c806f 0x4e10b801301ce 0x1ecc03f80c10f09 0x1eca07cc0ef048e) (w 0x1fc2e487850182 0x3e43eb880f0c0e 0x2842038c0710d12 0x1b1c344804307de)))) (q (q (q (w 0x5c40b581750d4e 0x1dc4038816502de 0x46c009875b05be 0x12c1d082171172) (w 0x8d401b88b303ae 0x6c32f866d14d2 0xc62021c10b0172 0x23c40718483002a)) (q (w 0x22e405c80430dca 0x6c3368235039e 0xb6200dc10b14d2 0x12c00d8a6d00c6) (w 0x12c031401b8216 0x10e0858a6d05b2 0x12e497884d0631 0x18e03f880f048d))) (q (q (w 0xbc56081210631 0x8d403181d311e2 0x1b740eb865f0456 0x814534805d042e) (w 0xdc45c80431166 0xbe00d85830216 0x7b454483511249 0xdc4598205044a)) (q (w 0x1642031c0430216 0x8ac11a802f023e 0x29a403188b900ba 0x4c085801b0b06) (w 0x18c115865f03a6 0x160c36e8a6900ba 0x46c45981d70036 0x4e08580371172))))) (q (q (q (q (w 0x38c24180150095 0x4cc5348041109a 0x22e41028013026a 0x42c02180371166) (w 0x2ac1c340138fea 0x9242c18260802b 0x1fd4243801511fa 0x52c55880168037)) (q (w 0x164c42180610cda 0x23c06d812d00d2 0x155c353868907d2 0x163c0b881750ab2) (w 0x23f423985910dca 0x1dc43fa81650216 0x1a2423f80da805f 0x5ec0bf86e50d4e))) (q (q (w 0x1d6c01786c702d6 0xbe00d8ad70ee2 0x5fc03a80db0d05 0x3ac360847f02f6) (w 0x33a01bc7550ed2 0x1a0c1f4866d04fa 0x20ac11a819100ea 0x5c40ba85590aae)) (q (w 0x1b742c7832b0652 0xdc47e84730b22 0xbc2c187690eaa 0x594085801b15ae) (w 0x273200dc7f50636 0x1741d080e70506 0x6c19483490656 0x151200dc7f502ca)))) (q (q (q (w 0x3f4076402f8aa2 0x10e28a89928083 0xa7a025ca9d11c5 0x754007406182ee) (w 0x18e28b8094801f 0x392038c47f0131 0x674053408f895a 0x1161b28044812b)) (q (w 0x47204cc3d5016d 0x40404440a781fa 0x1161f880448113 0x13d204cc1750131) (w 0x160c00b40ab86c6 0xd2205bc133108e 0x2e6085830b01ee 0x8cc1d088830495))) (q (q (w 0xda401e858e8183 0x14c201ec55109ce 0x294c52c84e504fe 0x174c44a40cf8a0a) (w 0xf4432987dc81b7 0x8c40fd833681c7 0x197a072c3410566 0x12342e48ad70822)) (q (w 0x12cc1ad8401011e 0x151c32e83510a9e 0x15a4100854d0b4e 0x14e431986610ad6) (w 0x3ae00d83410216 0x152c3fa83f70445 0x8f40ee84b306a2 0x17542d085e30592))))))) (q (q (q (q (q (q (w 0xbca076c10b0a72 0x14ec3fa8357013a 0x6f42a589250b06 0x14e425984db06a2) (w 0x3a04ec1f90216 0x24943fa835713b2 0x2a22007c10b0a96 0x3419489d912fe)) (q (w 0x3c1ac810b0fea 0x27415083550a2a 0x197c14e85f50c22 0x7ec13782631006) (w 0x35c03780ed03f2 0x54c0aa80cd01aa 0x3ac38a85f70c82 0xd04199833504be))) (q (q (w 0x42c00d8539067a 0xfe2007c1510272 0x123446c84630ece 0x197c4f0883f15ae) (w 0xd54560807700fe 0x15342a3804d06a2 0x33406a80d700de 0x20740a981550ad2)) (q (w 0x182430687150f9a 0x42c00d800f0c0e 0x1e942c1878e801f 0x4c181855b001e) (w 0x172400081dc801f 0x175404785a10bc6 0xe041008333066a 0xb2c19e8341095a)))) (q (q (q (w 0x1f342d486070ace 0x54c05a85cd0e2a 0xeec12f89f28003 0x173c38a86250ac6) (w 0x6cc08c407787a2 0x974063827d0416 0x554037803f04b6 0xda406780df00ee)) (q (w 0xdac1b884c915ae 0x1d42c9847b0006 0x33406984270852 0x2404560800d0002) (w 0x15641ac83510966 0x14e42a4854b0a9a 0xce408581690036 0x4c2ad81510272))) (q (q (w 0x3c21787f50636 0x54409c82228003 0x78c0df400f8fea 0x96412d8a890452) (w 0x69a03bc51110ba 0x3a047c50f07ba 0x6085800107ee 0x438385830dfd)) (q (w 0x4c173855a8003 0x2b5c0388aea801f 0x14f44728568813b 0x18243e6858f0a9a) (w 0x131432f800d0b92 0x37c2ca87270a26 0x42c24183510e0a 0x356007801b019f))))) (q (q (q (q (w 0x164428088d70139 0xd04560800d04e2 0x197c30788630126 0x159c03286690cce) (w 0x19b2049c10b09ae 0x3404ec5910a0e 0x24c06f8a49011e 0x42c0b4801b01ea)) (q (w 0x285c241800f0ac2 0xcba047c2a10fea 0x125c06bc1c1016e 0x23e3fa8a17011e) (w 0x58c0eb8421099d 0xcbc10b805901de 0x10bc15480d7026a 0x18243eb87cd0ad2))) (q (q (w 0x1942e484d50c0e 0x1c1439380df0cbe 0x15341ab83f7011e 0x120c06a85470a96) (w 0x6c00087f5142e 0x1192000c00f0216 0x152a02cc7f511fa 0x1963fa810b0826)) (q (w 0xfdc00b81310655 0x1963fa810b00ca 0x23e11582350b21 0x1a24288827f1419) (w 0x3561e883d301be 0x1a2406bc45900c1 0x160c03780870df2 0x9fc03c80de81d7)))) (q (q (q (w 0xeb404a40ed84be 0x3b442b83690d12 0x3ac019836b06e6 0x10d403a80e90076) (w 0x1dc406a87dd085e 0x1ec56081e30b06 0x2640d18688812b 0xf8423d80df13ca)) (q (w 0x1ec560809515ae 0x14042a685590012 0x89419585910b1e 0x42c0b4801b011e) (w 0x19400287f5001e 0x16450b84650b06 0x263fa83290002 0x10d406f80a902a5))) (q (q (w 0xe6c03a80bd01a6 0x3c41bb810315ae 0x34488847308ee 0x1dc403280050012) (w 0x42c0b4801b0b06 0x285c009855b001e 0x26000846500b2 0x2b5c03a80d3014d)) (q (w 0x117c48884730206 0x39416540658ed2 0x173438a85a90c0e 0x34c0528153016a) (w 0x18c3168590811f 0x10bc042815500de 0x12041bb80650856 0x3a400284650ac2)))))) (q (q (q (q (q (w 0x1bfc3c7808f00ea 0x285c3fa831b0012 0x3c000855b00b2 0x31a032c0130036) (w 0x27c0a7827d018a 0x1f540894085833a 0xcac042814100d2 0x197c0ce80390652)) (q (w 0x240c037807f0d06 0xe6074876902aa 0x1dc2b384d701bd 0x249420b854d0542) (w 0x158408584a70a8e 0xdb2034c0070fea 0xdd446c8431072e 0x1a0c56b80610c9a))) (q (q (w 0x1bc0158087130e 0x3a43b4879300d2 0x173c31285cd0f9a 0x181c1a0825f0c66) (w 0x2b0400680390e2a 0x1e3c047807500ca 0x242ad831b0dfe 0x402c8a1708ca)) (q (w 0x6c009810b0fea 0x27406f400f801e 0x34007865f0112 0x1e3c08580651582) (w 0x285c3fa80090dfe 0xd3c00d800100b2 0x1fd418d84650012 0x25c44a740018002)))) (q (q (q (w 0x205c41f807515ae 0xd142c8823514fe 0x156446980c1001a 0x1fb42a483510a9a) (w 0x285c3608a4707ee 0x42c423882b0e02 0x17418d80130ab6 0xb8c3fa83290656)) (q (w 0x21b406f40098002 0x1f741e983d91582 0x65c56b868313de 0x15342ac80e70336) (w 0x42c241859513ce 0x21c456b400f8ac2 0x164c4f3801f0a9a 0x3c43298870803f))) (q (q (w 0x7c41f859515ae 0x34c0a985cd0f9a 0xba40078a17063a 0x3e02e810b00ea) (w 0x7e4fd819f01cd 0x1c3c07387bf115d 0x7d40c980e1011a 0x7c11180398906)) (q (w 0x6c0048007001e 0xcac19480130ab6 0x1e3fa800105c6 0x2600f80390639) (w 0xd142c88235102d 0x156446980c1001a 0xfdc3f6854906a2 0x42c3218009002e))))) (q (q (q (q (w 0x1fd4194832b00ba 0x20fc56b40098ee2 0x1f342c8887114fe 0x153446985cd001a) (w 0x34c2a4835102a6 0x285c1fb82ed0fda 0x42c00d80b7002e 0xcac02e80130ab6)) (q (w 0x2403a87f50652 0x417180070b06 0x2b5c21a864c801f 0xc740d081a50d12) (w 0x27ac03e4017942e 0x292456b868901be 0x5c241819b032e 0x2b041088a750086))) (q (q (w 0x78c13d807b068a 0x6c11a81910cda 0x2403a82e90656 0x3c2ad80070b06) (w 0xb8c3fa832901ce 0x2102007c0130002 0x15640074017862e 0x1ec006858f0b22)) (q (w 0x160c00480170cda 0x42c3fa82e3000e 0x600085610026 0x110424d8477136d) (w 0xd4401e8853127e 0x119c426855106b2 0x1f2c08581690002 0x292428540018fea)))) (q (q (q (w 0xa9c3fa4007945e 0x36435140098026 0x12408b400f82fa 0x10a4012802b0062) (w 0x272c450401381d2 0x5e11485930bbe 0x6e0b288b101e5 0x10c106885b00e5)) (q (w 0x524266401f83ca 0x294c282866509ca 0x10d407140258b26 0x37c560855b05d2) (w 0x120401cc07508ce 0xda201ec2a701e2 0x3c401e8917004a 0x120c153801b1246))) (q (q (w 0xd5c1a9801c8037 0x248c23d801b06be 0x120c15582a701f6 0x762b684288037) (w 0xd5c1a980b1009a 0x742a240258b26 0x10542a08578803b 0xf1c0688311003a)) (q (w 0xbac33285930996 0xaac15380fb004a 0x1074017401d8906 0x60200dc01b003a) (w 0x7fc04182bd008e 0xd5c20f87ff01a2 0x24642248665005e 0x248c241859305d6))))))))) (q (q (q (q (q (q (q (w 0x7623d801b0006 0x442c8823713b1 0x11ec00180f10b26 0x294c3f440258cca) (w 0x943ff835f06a6 0x6c07885930cca 0x6c001801f003a 0x267a00dc47b0b26)) (q (w 0x9400ec043041a 0x6c38180030452 0x14a00fc2ab08f6 0x1dac068875705ca) (w 0xdac13683bc804b 0x9432f83c700fe 0x173c38a86250c0e 0x89c37e800f02a6))) (q (q (w 0x1dfc2c9866503fe 0x34c15587030902 0xa9c396801f0d46 0x11ec241801b0dbe) (w 0x5944588056801f 0x11ec241865f112a 0x8a400e402581e2 0xb2c2fe85ad004a)) (q (w 0x3c17587a305d2 0x7c35180c901a6 0x1b7c3bf872d0e06 0x11ec24184810036) (w 0xaac153829b1246 0x14415c8040801f 0x34c1e488950d86 0x1d5a00dc6df0d46)))) (q (q (q (w 0xb7c172825f068a 0x16a42f582c7048a 0x34c00d85cd0b9e 0x1dfc39686a300fe) (w 0x225200dc6df0f1a 0x34c0b9829b106e 0x46c033814c803b 0xf240a989c70d7e)) (q (w 0x2b42fe85ad1022 0x1204069801d0efa 0x134c0eb80f10906 0xa9c2ad81730b26) (w 0xaac49180c900ea 0x75c0f486650036 0x197c2c9837909a6 0xa9c00784170006))) (q (q (w 0x1204241847b0536 0x1642007c483142e 0x81c117801b94ae 0x152c20e84cb09a6) (w 0x1fd40788593001e 0x2b6c51280ca801f 0xfdc155854a803b 0x3240598a24803f)) (q (w 0x16444478344804b 0xf6078849a805f 0x2020c0f10b1d 0x152020c0410a82) (w 0x73c2828369008a 0x19dc17489f48087 0x1b4c37586930dce 0x2982022c6df0dc6))))) (q (q (q (q (w 0x1f743d887c50a3e 0x1a3c06b87ce808f 0x11402387990d5a 0x1ee43e487dc808f) (w 0x11e3458035008e 0x1b7c3c6812f0efd 0x28841c283f2809b 0xd4c29885350a0a)) (q (w 0x1561d6859080a7 0x15e1a9838506d2 0xc083801300e5 0x152c3fa847b0b26) (w 0xdec1b1850a8027 0x25dc0264059800a 0xcb408d80470f3e 0x15c00980a3138e))) (q (q (w 0x248c078847b02ca 0x1534461803d001e 0x197c1a982df0a8a 0x1fd424085930092) (w 0xd2418940138906 0xecc11580130006 0xdcc01583690092 0xd4c02980590ffe)) (q (w 0x3c491847b0b26 0x230c2a5803d0902 0x1cb2009c5010fea 0x1144e380471076) (w 0x33408d8a470342 0x8ac196404782ca 0x120423d8483008e 0x140416f800f0fea)))) (q (q (q (w 0xf418988b10cbe 0x285c41d855a808f 0x11c29a8a21138e 0xc4c32f88b102ca) (w 0x164c00580e9141e 0xa6c24089230906 0x1fd4461854d0a96 0x3342a282df007a)) (q (w 0x20ea023c0130852 0x1bc440b803f024e 0x3ec3818605081e 0x120423d8483008e) (w 0x230c2a5829b003e 0x10a406682df0fea 0xc07d403f8026 0x10a401f80050bbe))) (q (q (w 0x84410785910026 0x11ec2418209040a 0x230c0e7801f01e2 0x8fa009c7f50082) (w 0x5a01fc7f5003e 0x3a401f80118022 0x230c007847b0006 0x142a00bc7f50082)) (q (w 0xcb452380430156 0x8542c881cf0456 0x11ec2c9834504b6 0x4c007803d01e2) (w 0x1449180250846 0x84013802d0016 0x104461801701f6 0x1624187f5003e)))))) (q (q (q (q (q (w 0x10e0b2803915ad 0x6141d982970142 0x164c296839306d2 0xf4240892308f6) (w 0x11e0788591001e 0x271c42280391379 0xa341458165008a 0x3c423d80471162)) (q (w 0x3c01e81cf0902 0x9c0058423019a 0x230c00b80fb0042 0x83412f87f5003e) (w 0x120c020865f000a 0x8e01c80228043 0x1440da8035146e 0x2bc13f827d012e))) (q (q (w 0xb401380050042 0x120c00b802501f6 0x120449180f108f6 0x10446181cf003e) (w 0x16007803d0fea 0x14401a814d0045 0x22a412e827d064e 0x1ffc1d980310056)) (q (w 0xd4c0e780590a16 0x5e04b85910b26 0x9fc1b484f100a5 0xd12010c3530a0a) (w 0x8400b802393aa 0x120c1a985930b22 0x7c24080f108f6 0xf43fa88c30a96)))) (q (q (q (w 0x142148013001e 0x5e49180250082 0x285c4bd807f1581 0x25c03a80f30ab6) (w 0xa34021402595ae 0x197c01288b1068a 0x11ec2418481002e 0x230c2a5829b01e2)) (q (w 0x104009803d0fea 0xb9c3458078802f 0x2b5c233855b01be 0x97c13e802785c6) (w 0xac51a825b02ca 0x8402c87ff0062 0x230c0e780f10b22 0xc0118593001e))) (q (q (w 0x10a41a9847b002e 0x1042a58013000a 0x12043fa801f007a 0xc7400840059246) (w 0xb7c0354011826e 0x21c28281b30222 0xec0f180330faa 0x11ec061803f0016)) (q (w 0x153420c841b085e 0x12040788591007a 0x8a44918545003a 0x10544618011065a) (w 0x120c007801f000a 0x205c30140118fea 0x97c0134013839e 0x4240a640178312))))) (q (q (q (q (w 0x5c4508215064e 0x21c28283b309ea 0xec0f180330faa 0x44498803f0016) (w 0x11ec24184470026 0x106420d803d001e 0x1420a88c30a96 0x12043fa80f10b22)) (q (w 0x9fc1c5400b8b26 0x2c22b83630a16 0xf4491847b0b26 0x3c42c88005039e) (w 0x164c1c5850a8017 0xd8c0788591039e 0x248c005800308ae 0x46002847b007a))) (q (q (w 0x92009c1cf0a15 0xd8c0088013051a 0x2c001865f08ae 0x152c461829b0b22) (w 0x11ec2418005082a 0x1fd4240892301e2 0x31c1944005807a 0x2c4ce86648017)) (q (w 0x197c1a280248017 0x414d82a7062a 0xa2001c0030016 0x8941538591046e) (w 0x140018ae50036 0x164c00787f5007a 0x3c423d84830902 0x1629f858e8007)))) (q (q (q (w 0x2005c2e701c5 0xe00180f1000a 0x1623783571145 0x75c0ed88bb0541) (w 0x5fc1f18ae8801f 0xb8c2328165006e 0xb7c2bc84668023 0x99c0088081022a)) (q (w 0x46000829b05c6 0xdbc0cd80bb00bd 0x20bc1ed8203065a 0x3c008858d13ca) (w 0xd5c2a08543000a 0x11cc237846b001a 0x242ad87f50002 0x734212400581be))) (q (q (w 0x194c43c4009953a 0x4153855b0cc2 0x163a008c7f50216 0x4e08580010a82) (w 0x10f413880930d0d 0x141438f80df0e4e 0x19a430785910682 0x4c2a2854d0ad2)) (q (w 0x66c41f82e3019e 0x3340698a1700e2 0x59400885f70596 0x10bc15180030536) (w 0x110c03a82e90872 0x42c00082a70ab6 0x10fc22084670fea 0x127200bc0191146))))))) (q (q (q (q (q (q (w 0x10fc451801700aa 0x415180030032 0x1200bc7f50216 0xdbc32f805b0a1e) (w 0x20bc03d83db0012 0x64006846f08d6 0x1fd400082a30006 0x1644002c0170216)) (q (w 0xe141a683688013 0xa8c0018499084a 0x126400483ad0026 0xc00c8017000a) (w 0x42c3fa80010546 0x262388866800b 0x46c201401783b6 0x285c44a81530cbe))) (q (q (w 0x19844388075121e 0x642fe85f70b5a 0x2b0446f82a70ab6 0xd442a2854d06de) (w 0xe24429846706e2 0xc21380cd084a 0x42c3fa80010546 0x146200dc00515ae)) (q (w 0x165400383450a4e 0x156c16f82e705c6 0x1fd40858001054e 0x197c1ef8464800f) (w 0x122450b806d02da 0x19840b28569140a 0x17ec2fb801b0c4a 0x15342c880070596)))) (q (q (q (w 0x2b04429854508ce 0xdc41b7838906a2 0x2b5c153855b0536 0x6446f81c3000a) (w 0xdac21380cd0556 0xa8c0018013084a 0x7608587f50002 0xda4491870906a1)) (q (w 0x640098425003a 0x1fd400082a30006 0x3c32f40138216 0x4153855b0a32) (w 0xa8200ec7f50216 0xb3c2fd86450976 0x12c03d865f001e 0x334153855b0536))) (q (q (w 0xc212836b084e 0x42c3fa80010546 0x1d4184802e803f 0x1984473887105c6) (w 0x156c2fd85f710c6 0x119c3fa8001054e 0x163c2a6810b0936 0x861e885910a02)) (q (w 0x196450b80bf01b5 0x232c017812b121e 0xb9c17482e300ea 0xf4401082cb05be) (w 0x1c9c3f5865f1582 0x37c33280cd003e 0xeb42828509084e 0x119c2a0853f0752))))) (q (q (q (q (w 0xd8c24d858f0b22 0xa8c001829b0026 0x42c00082a70ab6 0x4e0028ad70fea) (w 0x540bc8161142d 0xb8c00c87f502ca 0xd442a18900802b 0x8e045825c8043)) (q (w 0x1ffc048837700c5 0xaac00c80230452 0x1fd400082a30006 0x1ec00640238216) (w 0xc2ca40258216 0x42c3fa80010546 0xda41d7858c804f 0x109c215854106de))) (q (q (w 0xa6c00c82cf019a 0xa9c2ad82a30006 0x3401089230fea 0xa608580010026) (w 0x23c42a0801f08cd 0x841b183af0b1a 0x143c06f85130002 0x7e0858013001a)) (q (w 0x16340a989e502b9 0x10ac2a08a17019a 0x11e41b7801b021e 0xc00c801f06d2) (w 0x248c00287f50546 0x9c28780010042 0x16b40858013001a 0x119a00dc0290bfa)))) (q (q (q (w 0x20417382df107a 0x156c14d801b05c6 0x197c3fa8001054e 0x9c28780df004a) (w 0x6e0858013001a 0xaec1b785410849 0x5400f834906d2 0x9c287801b02ca)) (q (w 0x1fd415180030032 0x84491800515ae 0x42c0008013001a 0x197c28b80228037) (w 0x8400d81d7001e 0xa9c2ad8013001a 0x3e3fa810b0002 0x156c005849b08cd))) (q (q (w 0x343fa8001054e 0x2b04007842f0216 0xe2005c00515ae 0xbc2a88349021a) (w 0x2c171858f13aa 0x6406e863710c6 0x415382a30556 0x34007842f0fea)) (q (w 0x144406f83d10216 0x4e560800515ae 0x59400a89d50691 0xc15580190026) (w 0x42c3fa80010546 0x22c2009c00515ae 0x19942a883470612 0x59400a88310b1e)))))) (q (q (q (q (q (w 0x42c00082a70546 0x824332401b8fea 0x7e41883470692 0x43401c850d0011) (w 0x4c32f81db001e 0x2b5c00d82a70ab6 0x1fd41518003000a 0x3401380010936)) (q (w 0x18e401740098216 0x149c06f83d101ba 0x10bc00f8009068a 0x2b5c00d8ac1001e) (w 0x41518003000a 0x3401385910fea 0x5c2ad40098216 0x1fd40858001054e))) (q (q (w 0x2c00482e2802f 0x6c00b870501be 0xc00680130cbe 0x42c3fa80010546) (w 0x26013800515ae 0x145c28783510039 0x2601380090a26 0x97c334895b0689)) (q (w 0x14042a6809b0aca 0x126c2c8858f08ce 0x4153855b0536 0x119a009c7f50216) (w 0xd2405c82bb1376 0x2074330848d02ca 0xb7c16485fd0bee 0x4153855b0536)))) (q (q (q (w 0x4c22f87f50216 0x198c246401781be 0xaec0b284670a9a 0x5c1a2834712aa) (w 0x37c085801308be 0x112403a40138542 0x20417382e508ce 0xc14d82e3002a)) (q (w 0x4153855b0546 0x1456b87f50216 0x197a00bc009001e 0x5400b800b0a2e) (w 0x4151800305c6 0x1456b810b0fea 0x434431802e8017 0x7c24880390c6e))) (q (q (w 0x341e8801b0936 0x2c00985131582 0xa8c00182a701be 0x2b5c08587f50002) (w 0x24007842f000a 0xb242fb8010800b 0x14143ea800700ea 0x64185859108ce)) (q (w 0x10bc153855b0536 0x342868009001e 0xa8c00180050a1e 0x1e08587f50002) (w 0x200c17385f71169 0x119c222804e8017 0x3400382e30016 0x14503850f1246))))) (q (w 0x4153855b0536 0x3c21787f50216 0xa8c00185950012 0x8587f50002) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h55 h61 h94 h95 h107 h109 h114 h117 h123 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1353263 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z983 18),(R u34 Z2134 34),Z3591⟩,⟨Z328,Z1216,(R u127 (R u107 Z2425 107) 127),Z3906⟩,⟨Z594,Z1430,Z2753,(R Z3998 u109 109)⟩,⟨Z792,(R u34 Z1813 34),(R u63 (R u61 Z3137 61) 63),Z4106⟩⟩,⟨⟨(R u65 Z116 65),Z1039,(R u107 Z2211 107),Z3651⟩,⟨Z401,Z1265,(R Z2487 u128 128),(R Z3930 u109 109)⟩,⟨Z621,(R u61 Z1457 61),(R (R Z2881 u55 55) u64 64),Z4034⟩,⟨Z817,(R u34 Z1912 34),Z3324,Z4138⟩⟩,⟨⟨Z184,(R (R Z1151 u31 31) u55 55),(R u107 Z2255 107),Z3784⟩,⟨Z471,(R u82 Z1329 82),Z2627,(R Z3951 u109 109)⟩,⟨Z702,(R (R Z1631 u31 31) u64 64),Z2948,(R Z4055 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2005,Z3424,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R Z270 u2 2),Z1184,Z2330,Z3858⟩,⟨Z543,Z1395,Z2678,Z3973⟩,⟨(R Z775 u95 95),(R u98 Z1732 98),Z3071,Z4077⟩,⟨Z948,Z2043,Z3498,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1007 82),(R u98 Z2154 98),Z3616⟩,⟨Z334,Z1224,Z2453,(R Z3913 u117 117)⟩,⟨Z607,Z1437,(R u126 Z2799 126),(R Z4008 u117 117)⟩,⟨Z797,(R u98 Z1828 98),(R u126 Z3220 126),Z4111⟩⟩,⟨⟨(R u65 Z126 65),Z1063,(R (R u107 Z2220 107) u123 123),Z3688⟩,⟨Z405,Z1277,(R (R Z2539 u114 114) u117 117),Z3936⟩,⟨Z634,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2895,Z4038⟩,⟨Z821,(R u98 Z1937 98),Z3333,Z4147⟩⟩,⟨⟨Z194,Z1156,(R u107 Z2259 107),Z3800⟩,⟨(R Z509 u66 66),(R (R Z1363 u31 31) u59 59),Z2636,Z3957⟩,⟨(R Z720 u94 94),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2961 u123 123) u125 125),Z4061⟩,⟨(R u82 Z901 82),Z2010,Z3460,(R u82 Z901 82)⟩⟩,⟨⟨Z288,Z1192,(R Z2354 u62 62),Z3864⟩,⟨(R u107 Z547 107),Z1404,Z2682,Z3978⟩,⟨Z779,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z3094 u59 59) u64 64),(R Z4084 u109 109)⟩,⟨Z953,Z2052,Z3539,Z953⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1011 82),(R u98 Z2163 98),Z3620⟩,⟨Z345,Z1228,(R (R Z2460 u47 47) u64 64),Z3918⟩,⟨Z612,Z1441,(R u127 Z2841 127),Z4013⟩,⟨Z808,(R u98 Z1841 98),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1087 18),Z2235,Z3756⟩,⟨(R u65 Z437 65),Z1288,(R u34 (R u18 Z2561 18) 34),Z3941⟩,⟨Z652,Z1503,(R Z2907 u128 128),Z4044⟩,⟨Z826,(R u98 Z1949 98),Z3341,Z4156⟩⟩,⟨⟨(R u1 Z213 1),Z1165,Z2266,Z3828⟩,⟨Z517,Z1369,(R Z2645 u123 123),Z3963⟩,⟨Z724,(R u34 (R u1 Z1669 1) 34),(R u126 Z2992 126),Z4066⟩,⟨(R u82 Z907 82),Z2019,Z3465,(R u82 Z907 82)⟩⟩,⟨⟨Z308,Z1202,Z2370,Z3881⟩,⟨(R u107 Z554 107),Z1421,Z2692,Z3984⟩,⟨Z783,(R u107 Z1780 107),Z3113,(R Z4094 u117 117)⟩,⟨Z963,Z2056,Z3547,Z963⟩⟩⟩,⟨⟨⟨Z88,Z1025,(R u107 Z2201 107),Z3637⟩,⟨Z377,Z1233,(R Z2482 u128 128),Z3924⟩,⟨Z616,Z1446,(R Z2855 u117 117),(R Z4024 u109 109)⟩,⟨Z812,Z1866,Z3318,(R Z4131 u109 109)⟩⟩,⟨⟨Z172,(R u82 Z1121 82),(R u107 Z2250 107),Z3762⟩,⟨(R u65 Z447 65),(R u18 Z1306 18),(R (R Z2616 u55 55) u59 59),Z3946⟩,⟨Z671,Z1606,Z2912,Z4048⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1982 u47 47) u55 55),Z3378,Z4163⟩⟩,⟨⟨(R u65 Z232 65),(R Z1179 u95 95),(R u61 Z2284 61),Z3832⟩,⟨(R Z536 u43 43),(R (R Z1390 u95 95) u123 123),Z2655,Z3968⟩,⟨Z752,(R u98 (R u65 Z1695 65) 98),(R u126 Z2998 126),Z4071⟩,⟨Z926,Z2031,Z3491,Z926⟩⟩,⟨⟨Z316,Z1212,(R Z2377 u109 109),Z3900⟩,⟨(R u107 Z558 107),Z1426,(R Z2697 u114 114),Z3992⟩,⟨Z787,(R u107 Z1792 107),(R (R Z3120 u123 123) u128 128),Z4099⟩,⟨Z970,(R Z2115 u109 109),Z3575,Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z997 82),(R u98 Z2145 98),Z3602⟩,⟨Z329,Z1217,(R u127 (R u107 Z2427 107) 127),(R Z3908 u109 109)⟩,⟨Z597,Z1432,(R Z2778 u62 62),Z4000⟩,⟨Z793,(R u34 Z1814 34),(R u63 (R u61 Z3138 61) 63),Z4108⟩⟩,⟨⟨(R u65 Z117 65),Z1048,(R u107 Z2214 107),Z3680⟩,⟨Z402,Z1268,Z2488,Z3931⟩,⟨Z622,(R u61 Z1467 61),(R (R Z2883 u55 55) u64 64),Z4035⟩,⟨Z818,(R u34 Z1923 34),Z3325,Z4139⟩⟩,⟨⟨Z185,(R (R Z1153 u31 31) u55 55),(R u107 Z2256 107),Z3787⟩,⟨Z486,Z1341,Z2630,Z3952⟩,⟨Z704,Z1649,Z2958,Z4056⟩,⟨(R u82 (R u65 Z864 65) 82),Z2006,Z3434,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R Z272 u2 2),Z1187,Z2333,Z3860⟩,⟨Z544,Z1399,Z2679,Z3975⟩,⟨(R Z776 u95 95),(R u98 Z1735 98),Z3091,Z4079⟩,⟨Z949,Z2046,Z3500,Z949⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1008 82),(R u98 Z2157 98),Z3617⟩,⟨Z342,Z1225,(R (R Z2456 u47 47) u64 64),Z3914⟩,⟨Z608,Z1438,(R (R Z2802 u114 114) u117 117),Z4009⟩,⟨Z804,(R u98 Z1836 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4112⟩⟩,⟨⟨(R u65 Z127 65),(R Z1072 u117 117),(R (R u107 Z2221 107) u123 123),Z3726⟩,⟨Z406,Z1280,(R u34 (R u18 Z2551 18) 34),Z3937⟩,⟨Z643,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2898,(R Z4040 u109 109)⟩,⟨Z822,(R u98 Z1942 98),Z3335,Z4149⟩⟩,⟨⟨(R u1 Z206 1),Z1158,Z2261,Z3810⟩,⟨(R Z510 u66 66),(R (R Z1364 u31 31) u59 59),(R Z2641 u123 123),Z3959⟩,⟨(R Z721 u94 94),(R (R Z1657 u95 95) u128 128),(R (R Z2964 u123 123) u125 125),Z4062⟩,⟨(R u82 Z902 82),Z2011,Z3462,(R u82 Z902 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1197,(R u126 Z2367 126),Z3866⟩,⟨(R u107 Z548 107),Z1407,Z2683,Z3979⟩,⟨Z780,Z1746,(R (R Z3096 u59 59) u64 64),Z4086⟩,⟨Z960,Z2053,Z3540,Z960⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1012 82),Z2166,Z3632⟩,⟨Z346,Z1230,(R Z2461 u64 64),Z3919⟩,⟨Z613,Z1443,(R u127 Z2849 127),Z4014⟩,⟨Z809,Z1850,(R u127 Z3260 127),(R (R Z4128 u109 109) u117 117)⟩⟩,⟨⟨Z139,(R u82 Z1103 82),Z2240,Z3758⟩,⟨(R u65 Z440 65),(R u18 Z1293 18),Z2594,Z3942⟩,⟨Z656,Z1512,(R Z2909 u128 128),(R Z4045 u117 117)⟩,⟨Z827,(R u98 Z1950 98),Z3351,(R Z4158 u117 117)⟩⟩,⟨⟨(R u65 Z221 65),Z1168,Z2267,Z3829⟩,⟨Z518,Z1370,(R Z2646 u123 123),Z3964⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 (R u65 Z1689 65) 98),Z2994,Z4067⟩,⟨(R u82 Z910 82),Z2020,Z3467,(R u82 Z910 82)⟩⟩,⟨⟨Z309,Z1205,(R u126 Z2371 126),Z3895⟩,⟨Z555,Z1423,Z2693,Z3985⟩,⟨Z784,(R u107 Z1781 107),Z3117,Z4095⟩,⟨Z964,Z2059,Z3553,Z964⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1027,(R u107 Z2203 107),Z3639⟩,⟨Z378,Z1235,(R Z2484 u128 128),Z3925⟩,⟨Z618,Z1447,Z2859,Z4025⟩,⟨Z813,(R (R Z1903 u109 109) u117 117),Z3319,Z4135⟩⟩,⟨⟨Z175,Z1129,(R u107 Z2252 107),Z3763⟩,⟨(R u65 Z449 65),(R u82 Z1316 82),(R (R Z2619 u55 55) u59 59),Z3947⟩,⟨Z681,Z1617,(R u61 Z2919 61),Z4050⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1983 u47 47) u55 55),Z3395,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1180 u95 95),(R u61 Z2286 61),Z3848⟩,⟨Z539,(R (R Z1392 u95 95) u123 123),Z2656,Z3969⟩,⟨Z754,(R u34 Z1720 34),(R u126 Z3003 126),(R Z4074 u117 117)⟩,⟨Z935,Z2039,Z3493,Z935⟩⟩,⟨⟨Z318,Z1213,(R u127 (R u107 Z2414 107) 127),Z3901⟩,⟨Z559,Z1427,(R Z2699 u114 114),Z3993⟩,⟨Z789,Z1795,(R (R Z3122 u123 123) u128 128),Z4100⟩,⟨(R u18 Z971 18),Z2117,Z3577,(R u18 Z971 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z998 82),(R u98 Z2148 98),Z3613⟩,⟨Z331,Z1222,(R u127 Z2428 127),Z3909⟩,⟨Z598,Z1433,(R u126 Z2793 126),Z4006⟩,⟨Z795,(R u98 Z1826 98),(R u63 (R u61 Z3139 61) 63),(R Z4109 u117 117)⟩⟩,⟨⟨(R u65 Z118 65),Z1051,(R (R u107 Z2217 107) u123 123),Z3684⟩,⟨Z403,Z1273,Z2513,Z3934⟩,⟨Z631,(R Z1468 u31 31),(R (R Z2884 u55 55) u64 64),Z4036⟩,⟨Z819,(R u98 Z1932 98),Z3327,(R Z4143 u117 117)⟩⟩,⟨⟨Z186,(R (R Z1154 u31 31) u55 55),(R u107 Z2257 107),Z3789⟩,⟨Z497,Z1349,Z2632,Z3953⟩,⟨(R Z718 u94 94),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2959 u123 123) u125 125),Z4057⟩,⟨(R u82 (R u65 Z866 65) 82),Z2007,Z3445,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z275,Z1190,Z2342,Z3861⟩,⟨(R u107 Z545 107),Z1400,Z2680,(R Z3976 u117 117)⟩,⟨Z777,(R u98 Z1736 98),(R (R Z3092 u59 59) u64 64),Z4080⟩,⟨Z950,Z2047,Z3524,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1009 82),(R u98 Z2160 98),Z3618⟩,⟨Z343,Z1226,(R (R Z2458 u47 47) u64 64),Z3915⟩,⟨Z610,Z1439,(R u127 Z2837 127),Z4010⟩,⟨Z805,(R u98 Z1837 98),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R Z4124 u109 109)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1081 18),(R (R u107 Z2222 107) u123 123),Z3729⟩,⟨(R u1 Z417 1),Z1285,(R u34 (R u18 Z2557 18) 34),Z3938⟩,⟨Z647,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2901,Z4041⟩,⟨Z823,(R u98 Z1943 98),Z3337,(R Z4153 u117 117)⟩⟩,⟨⟨(R u1 Z211 1),Z1159,Z2262,Z3823⟩,⟨Z512,(R (R Z1366 u31 31) u59 59),(R Z2642 u123 123),Z3961⟩,⟨(R Z722 u94 94),(R u34 (R u1 Z1663 1) 34),Z2965,Z4063⟩,⟨(R u82 Z903 82),Z2013,Z3463,(R u82 Z903 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1199,Z2368,Z3868⟩,⟨Z550,Z1412,Z2690,Z3982⟩,⟨Z781,(R Z1770 u43 43),Z3111,Z4092⟩,⟨Z961,Z2054,Z3542,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1021,(R u107 Z2197 107),Z3633⟩,⟨Z349,Z1231,Z2463,Z3921⟩,⟨Z614,Z1444,(R u127 Z2850 127),Z4019⟩,⟨Z810,Z1854,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4129 u109 109)⟩⟩,⟨⟨(R Z164 u2 2),(R u82 Z1109 82),Z2242,Z3760⟩,⟨(R u65 Z443 65),(R u18 Z1297 18),Z2604,Z3944⟩,⟨Z658,Z1514,(R Z2910 u128 128),Z4046⟩,⟨Z828,Z1965,Z3353,(R Z4159 u117 117)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1176 u95 95),Z2269,Z3830⟩,⟨Z524,Z1381,Z2647,Z3965⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 (R u65 Z1692 65) 98),Z2995,(R Z4069 u109 109)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2021,Z3488,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨Z310,Z1210,(R u126 Z2374 126),Z3896⟩,⟨(R u107 Z556 107),Z1424,(R Z2694 u114 114),Z3986⟩,⟨Z785,(R u107 Z1789 107),(R (R Z3118 u123 123) u128 128),Z4096⟩,⟨Z966,(R u107 Z2093 107),Z3559,Z966⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1037,(R u107 Z2207 107),Z3641⟩,⟨Z388,Z1260,(R Z2485 u128 128),Z3927⟩,⟨Z619,Z1455,Z2878,(R Z4029 u117 117)⟩,⟨Z814,Z1905,Z3320,(R Z4136 u117 117)⟩⟩,⟨⟨Z176,Z1135,(R u107 Z2253 107),Z3764⟩,⟨(R u65 Z450 65),(R u82 Z1322 82),Z2621,Z3948⟩,⟨Z695,(R (R Z1629 u31 31) u64 64),Z2946,Z4052⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1984 u47 47) u55 55),Z3397,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1181 u95 95),(R u61 Z2296 61),Z3849⟩,⟨Z541,(R (R Z1393 u95 95) u123 123),Z2665,(R Z3971 u109 109)⟩,⟨(R Z773 u95 95),(R u34 (R Z1729 u2 2) 34),(R u126 Z3004 126),Z4075⟩,⟨Z940,Z2040,Z3495,Z940⟩⟩,⟨⟨Z319,Z1214,(R u127 Z2416 127),Z3902⟩,⟨Z565,Z1428,(R u61 Z2705 61),Z3994⟩,⟨Z790,Z1799,(R u63 (R u61 Z3135 61) 63),(R Z4104 u109 109)⟩,⟨(R u18 Z972 18),(R u34 Z2128 34),Z3578,(R u18 Z972 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1000 82),(R u98 Z2151 98),Z3614⟩,⟨Z332,Z1223,Z2435,Z3912⟩,⟨Z603,Z1436,(R u126 Z2794 126),(R Z4007 u117 117)⟩,⟨Z796,(R u98 Z1827 98),(R u63 (R u61 Z3140 61) 63),Z4110⟩⟩,⟨⟨(R u65 Z125 65),Z1057,(R (R u107 Z2219 107) u123 123),Z3686⟩,⟨Z404,Z1274,(R (R Z2537 u114 114) u117 117),(R Z3935 u117 117)⟩,⟨Z633,Z1490,Z2889,Z4037⟩,⟨Z820,(R u98 Z1936 98),Z3328,Z4145⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1155 u31 31) u55 55),(R u107 Z2258 107),Z3794⟩,⟨Z498,(R Z1362 u31 31),Z2633,(R Z3956 u117 117)⟩,⟨Z719,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2960 u123 123) u125 125),(R Z4060 u117 117)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2009,Z3452,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z287,Z1191,Z2344,Z3862⟩,⟨Z546,Z1401,Z2681,Z3977⟩,⟨Z778,(R u98 Z1739 98),(R (R Z3093 u59 59) u64 64),(R Z4083 u109 109)⟩,⟨Z952,Z2051,Z3536,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1010 82),(R u98 Z2161 98),Z3619⟩,⟨Z344,Z1227,(R (R Z2459 u47 47) u64 64),Z3916⟩,⟨Z611,Z1440,(R u127 Z2840 127),Z4012⟩,⟨Z806,(R u98 Z1839 98),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),(R Z4125 u109 109)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1082 18),Z2223,Z3745⟩,⟨(R u1 Z420 1),Z1286,(R u34 (R u18 Z2560 18) 34),Z3940⟩,⟨Z650,(R (R Z1499 u95 95) u125 125),(R Z2906 u128 128),Z4042⟩,⟨Z825,(R u98 Z1948 98),Z3339,Z4154⟩⟩,⟨⟨(R u1 Z212 1),Z1161,Z2265,Z3826⟩,⟨Z513,(R (R Z1367 u31 31) u59 59),(R Z2644 u123 123),Z3962⟩,⟨(R Z723 u94 94),(R u34 (R u1 Z1666 1) 34),(R Z2990 u62 62),Z4065⟩,⟨(R u82 Z906 82),Z2016,Z3464,(R u82 Z906 82)⟩⟩,⟨⟨Z300,Z1200,(R u126 Z2369 126),Z3875⟩,⟨(R u107 Z551 107),Z1413,Z2691,Z3983⟩,⟨Z782,(R u107 Z1777 107),Z3112,(R Z4093 u117 117)⟩,⟨Z962,Z2055,Z3543,Z962⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1023,(R u107 Z2200 107),Z3635⟩,⟨Z353,Z1232,Z2476,Z3923⟩,⟨Z615,Z1445,(R u127 Z2852 127),Z4021⟩,⟨Z811,Z1855,Z3317,(R Z4130 u109 109)⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1115 82),(R Z2247 u43 43),Z3761⟩,⟨(R u65 Z446 65),(R u18 Z1299 18),(R (R Z2615 u55 55) u59 59),Z3945⟩,⟨(R Z666 u109 109),(R Z1525 u62 62),(R Z2911 u128 128),Z4047⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1979 u47 47) u55 55),Z3375,(R Z4160 u117 117)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1177 u95 95),Z2275,Z3831⟩,⟨Z529,(R (R Z1389 u95 95) u123 123),Z2652,Z3966⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 (R u65 Z1694 65) 98),(R u126 Z2997 126),Z4070⟩,⟨Z917,Z2026,Z3489,Z917⟩⟩,⟨⟨Z315,Z1211,(R u126 Z2375 126),Z3897⟩,⟨(R u107 Z557 107),Z1425,(R Z2696 u114 114),Z3988⟩,⟨Z786,(R u107 Z1790 107),(R (R Z3119 u123 123) u128 128),Z4098⟩,⟨Z967,(R u107 Z2106 107),Z3572,Z967⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1038,(R u107 Z2209 107),Z3644⟩,⟨Z400,Z1262,(R Z2486 u128 128),Z3928⟩,⟨Z620,(R u61 Z1456 61),(R (R Z2880 u55 55) u64 64),Z4030⟩,⟨Z815,(R u34 Z1910 34),Z3321,Z4137⟩⟩,⟨⟨Z177,(R Z1150 u31 31),(R u107 Z2254 107),Z3771⟩,⟨(R u65 Z452 65),(R u82 Z1323 82),Z2623,Z3949⟩,⟨Z701,(R (R Z1630 u31 31) u64 64),Z2947,Z4053⟩,⟨(R u82 (R u65 Z859 65) 82),Z2003,Z3399,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1182,Z2329,Z3854⟩,⟨(R u107 Z542 107),Z1394,Z2670,Z3972⟩,⟨(R Z774 u95 95),(R u98 Z1730 98),(R Z3015 u114 114),Z4076⟩,⟨Z941,Z2042,Z3496,Z941⟩⟩,⟨⟨Z320,Z1215,(R u127 Z2418 127),Z3903⟩,⟨Z586,Z1429,(R u61 Z2720 61),(R Z3997 u109 109)⟩,⟨Z791,(R u34 Z1801 34),(R u63 (R u61 Z3136 61) 63),Z4105⟩,⟨(R u18 Z973 18),(R u34 Z2131 34),Z3579,(R u18 Z973 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
