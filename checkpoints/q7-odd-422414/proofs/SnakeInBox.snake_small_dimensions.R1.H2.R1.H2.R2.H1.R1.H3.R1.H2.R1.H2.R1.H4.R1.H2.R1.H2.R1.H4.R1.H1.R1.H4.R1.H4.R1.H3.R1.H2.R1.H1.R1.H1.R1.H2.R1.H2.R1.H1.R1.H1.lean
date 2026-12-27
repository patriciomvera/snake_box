import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2399824 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16241279077) (lf 90119) (lf 90119)) (lf 15906218125) (lf 16174948497) (lf 66528440295481)) (node (lf 113810124972175) (lf 65424633258023) (lf 14832787659) (lf 3350935)) (node (lf 7895918115861830975622) (lf 95509714830349899516968988) (lf 127008828350631) (lf 113259898847256)) (node (lf 1859747) (lf 14027399367) (lf 62129722695761) (lf 117659421818926))) (node (node (node (lf 10134610055) (lf 138554706460786) (lf 10134610055) (lf 10134610055)) (lf 62126769446959) (lf 7852466261) (lf 1121530463204868280)) (node (lf 114908697059469) (lf 35737953558553) (lf 16980353237) (lf 3293509)) (node (lf 32437539397643) (lf 4228341791) (lf 1117024664621465768) (lf 113260167282716)) (node (lf 56628540137479) (lf 13758980235) (lf 65428660183091) (lf 133053121708086))) (node (node (lf 9597722763) (lf 8855234388183685070992) (lf 4353854987594686316566) (lf 139104664527069)) (node (lf 10403111059) (lf 101717107875993) (lf 1802456) (lf 3252619)) (node (lf 121506572230797) (lf 12953551024) (lf 130307900334283) (lf 126454441230366)) (node (lf 11879653543) (lf 15906611405) (lf 66528306159701) (lf 117660629778496))) (node (node (lf 918828892453707914) (lf 1482805) (lf 14564384981) (lf 974943)) (node (lf 87421443301523) (lf 67623924883483) (lf 958565) (lf 117657408552976)) (node (lf 18144022470673) (lf 98530627489893313900199942) (lf 139104127393965) (lf 15435874339)) (node (lf 58827831894059) (lf 936862535504150670) (lf 1135043461982863540) (lf 126457662455886)))) (node (node (node (node (lf 1138823) (lf 131956831289446) (lf 1138823) (lf 1138823)) (lf 279249568330465294) (lf 14430150867) (lf 4722911483303528562744)) (node (lf 113811198697611) (lf 4353710854812276670486) (lf 14765670602) (lf 3227941)) (node (lf 7896026205551422750854) (lf 139101174472877) (lf 66528037642343) (lf 128653061865496)) (node (lf 1482915) (lf 15638077641) (lf 576522881958805552) (lf 133052584837166))) (node (node (lf 13355901063) (lf 62126769446929) (lf 14832836821) (lf 8255332459)) (node (lf 114910844559501) (lf 35737953542169) (lf 16980353181) (lf 3342667)) (node (lf 87421711769739) (lf 1581121) (lf 1925227) (lf 131951865233436)) (node (lf 127005875314855) (lf 1053955576194228362) (lf 4501537041969656250418) (lf 548922))) (node (node (lf 13624270987) (lf 63225878470707) (lf 118211661586583) (lf 139104597410012)) (node (lf 14161240211) (lf 136902151184565) (lf 1859683) (lf 3342715)) (node (lf 990878240020267148) (lf 680003) (lf 68727060930667) (lf 136350046027806)) (node (lf 12416589993) (lf 423382350740144142) (lf 68727597867061) (lf 133053792796736))) (node (node (lf 43432789811215) (lf 7852204085) (lf 16711885015) (lf 8658067577)) (node (lf 118208171548823) (lf 4501284809600976371738) (lf 531481937547378758) (lf 133050571571216)) (node (lf 35736342749201) (lf 127008023060679) (lf 1974507) (lf 16107044899)) (node (lf 783720904639398026) (lf 62127843434513) (lf 8121147507) (lf 136353267253326)))) (node (node (node (node (lf 1335435) (lf 131957099724906) (lf 1335435) (lf 1335435)) (lf 11879702695) (lf 16309215443) (lf 136905641238713)) (node (lf 7600842263877932630150) (lf 828762948696850582) (lf 14094516378) (lf 3162407)) (node (lf 119309428007061) (lf 864795044384964764) (lf 66528037642281) (lf 138548666662936)) (node (lf 98967590600866) (lf 15638012041) (lf 16175145137) (lf 105565330604086))) (node (node (lf 92919001325703) (lf 106114751783057) (lf 14832803989) (lf 2072701)) (node (lf 936845489248256140) (lf 66524816023577) (lf 14832738461) (lf 3162467)) (node (lf 10671579283) (lf 4722659250934311747632) (lf 67627146567755) (lf 10940039198)) (node (lf 6715398561535624495238) (lf 7315529805) (lf 133605898215603) (lf 15435874362))) (node (node (lf 7453250302387237781643) (lf 92487031319405306755432466) (lf 972895731106496662) (lf 1139544861982818492)) (node (lf 117108525703317) (lf 136901614182553) (lf 106994141370980030466244642) (lf 9663963152)) (node (lf 1302559) (lf 1745097) (lf 68727060930637) (lf 12215148598)) (node (lf 15637881001) (lf 14027448523) (lf 136905641320661) (lf 14362001475))) (node (node (lf 43432789794823) (lf 12685090997) (lf 16711885013) (lf 8658034753)) (node (lf 100615985488019) (lf 35738222026781) (lf 15638257891) (lf 86871619387416)) (node (lf 35736342700049) (lf 127008023044231) (lf 1925351) (lf 16643981347)) (node (lf 7315365933) (lf 14027448521) (lf 7986896999) (lf 128657222615126)))) (node (node (node (node (lf 4765048839) (lf 133057014022256) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 1089988771796639890) (lf 136905574121656)) (node (lf 1187857) (lf 101167352037526) (lf 1810645) (lf 3277117)) (node (lf 972878684850667656) (lf 4362592303) (lf 136904835915945) (lf 100066027552796)) (node (lf 56628540153895) (lf 12175328511995280900106) (lf 1085497268139327664) (lf 12214640694))) (node (node (lf 900812294652502150) (lf 106114751733905) (lf 52232641470487) (lf 4722929499901061333084)) (node (lf 5570453523) (lf 136901614297269) (lf 6376054815) (lf 3342697)) (node (lf 2213753419977885646860) (lf 106115557171377) (lf 549498535348355114) (lf 105563719991326)) (node (lf 1384489) (lf 15906480331) (lf 1099011914909499570) (lf 16643981370))) (node (node (lf 112710479093899) (lf 819754100241744018) (lf 66526426882133) (lf 1056831)) (node (lf 30238650343447) (lf 33539064487979) (lf 133056612294818) (lf 9664151568)) (node (lf 10671571086) (lf 56630151028807) (lf 139104127639757) (lf 13825064995)) (node (lf 32438747504683) (lf 13893198023) (lf 139104933028053) (lf 16643981379))) (node (node (lf 113809185431691) (lf 16443220149) (lf 14564270233) (lf 3195139)) (node (lf 118208171532423) (lf 68723570860061) (lf 15638257831) (lf 100065759117336)) (node (lf 811043) (lf 1646665) (lf 1892527) (lf 11677417518)) (node (lf 11879686285) (lf 16174948557) (lf 7986798647) (lf 138552827412566))))) (node (node (node (node (node (lf 155655) (lf 16643981413) (lf 155655) (lf 155655)) (lf 1433647) (lf 8855378520966094717072) (lf 66528306077753)) (node (lf 113811198713999) (lf 4353710855362368127014) (lf 14832787611) (lf 3293453)) (node (lf 7896026205551489900690) (lf 106115557138589) (lf 15503777959) (lf 117657945423896)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 62129722695729) (lf 126455514972206))) (node (node (node (lf 11208351879) (lf 138555109113976) (lf 11208351879) (lf 11208351879)) (lf 62125695688721) (lf 14564368595) (lf 8389615731)) (node (lf 97316511015049) (lf 66524816023607) (lf 14832803997) (lf 3342661)) (node (lf 32437673615379) (lf 4228309039) (lf 1080992019110232232) (lf 117658213859356)) (node (lf 88859811120682653817520134) (lf 15772278987) (lf 4501537042520553046098) (lf 136351656640566))) (node (node (lf 10403029131) (lf 1466419) (lf 119311441748167) (lf 139104664527037)) (node (lf 12013723795) (lf 136901614297257) (lf 1802448) (lf 3187075)) (node (lf 121508719730837) (lf 12953518256) (lf 15772442827) (lf 128653464518686)) (node (lf 12416524455) (lf 14832738445) (lf 68727329415253) (lf 126456722931776))) (node (node (lf 1171471) (lf 4094074931) (lf 136903762043093) (lf 974911)) (node (lf 100615582834835) (lf 4501284810151336230954) (lf 1892455) (lf 126453501706256)) (node (lf 35736342749213) (lf 118211393167559) (lf 1080994218401956012) (lf 15436374118)) (node (lf 58827026554891) (lf 1712209) (lf 1117027414004367540) (lf 128656685744206)))) (node (node (node (node (lf 1204359) (lf 133056342933606) (lf 1204359) (lf 1204359)) (lf 279249018239107086) (lf 133605092925651) (lf 4722911483303528431672)) (node (lf 96217938911367) (lf 101717107957911) (lf 120960373571738) (lf 3260709)) (node (lf 1253401) (lf 139101174472861) (lf 62129454243913) (lf 131951596797976)) (node (lf 1417385) (lf 14027399305) (lf 576522881690370096) (lf 136351119769646))) (node (node (lf 13356032135) (lf 106114751783085) (lf 16443449557) (lf 8255332411)) (node (lf 114910844559497) (lf 66524816023605) (lf 16980353237) (lf 3162451)) (node (lf 10671595675) (lf 35738222010417) (lf 59930565173323) (lf 133051376877596)) (node (lf 100617059360903) (lf 1679437) (lf 134706483716307) (lf 13825065018))) (node (node (lf 11476885643) (lf 63225610002451) (lf 118761685926086) (lf 139104597409980)) (node (lf 14161436819) (lf 106115288604825) (lf 63229100089443) (lf 83572547584016)) (node (lf 990895282651873428) (lf 811075) (lf 62129722712141) (lf 138549069316126)) (node (lf 11879653513) (lf 423382350740111374) (lf 112434676543674628493180980) (lf 136352327729216))) (node (node (lf 43433863553039) (lf 12416622771) (lf 14564384921) (lf 8658067569)) (node (lf 100615582834823) (lf 1548349) (lf 531481937547378726) (lf 136349106503696)) (node (lf 18143888220177) (lf 118210990497927) (lf 1974503) (lf 16107462768)) (node (lf 1053936882281627786) (lf 62127843385361) (lf 8121147495) (lf 138552290541646)))) (node (node (node (node (lf 1335443) (lf 133056611369066) (lf 1335443) (lf 1335443)) (lf 11879702671) (lf 14430134419) (lf 136905641107641)) (node (lf 7600842271574581174410) (lf 101167352135846) (lf 1810525) (lf 3211559)) (node (lf 828746454143238280) (lf 1135011022027194524) (lf 108807751456828358694338600) (lf 86871887822876)) (node (lf 1368103) (lf 8560262142083443769480) (lf 16174948529) (lf 12214362166))) (node (node (lf 110512261177481) (lf 132504104607919) (lf 9003002018649834406036) (lf 68727732084797)) (node (lf 936845489248256136) (lf 66524279021593) (lf 16980353181) (lf 3260771)) (node (lf 10671579275) (lf 4722659250934311747616) (lf 67627146371115) (lf 95668115193886)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 134156727894226) (lf 15704342586))) (node (node (lf 1155085) (lf 100617462112403) (lf 118761685827734) (lf 1056891)) (node (lf 954862087250813074) (lf 7084382990303170461848) (lf 133606435250403) (lf 10939924496)) (node (lf 52228882915343) (lf 1745101) (lf 68727060930605) (lf 475171)) (node (lf 15637749897) (lf 114912858300559) (lf 136905641320629) (lf 15435874371))) (node (node (lf 43433863536647) (lf 12416622741) (lf 14564368537) (lf 8657969217)) (node (lf 118208171532435) (lf 68723839311931) (lf 128108608643271) (lf 10200834072)) (node (lf 319523) (lf 963883583378350214) (lf 1925327) (lf 16644333688)) (node (lf 11879686315) (lf 114912858284177) (lf 7986896983) (lf 131955757547606)))) (node (node (node (node (lf 9597689991) (lf 136355548954736) (lf 9597689991) (lf 9597689991)) (lf 62125695688749) (lf 1744981) (lf 136905573990584)) (node (lf 2951695242168969052172) (lf 100617260679318) (lf 1810637) (lf 3350935)) (node (lf 972878684850651272) (lf 4362592287) (lf 136905372803273) (lf 10469457948)) (node (lf 30239724199943) (lf 13893214411) (lf 1990771) (lf 126456051843126))) (node (node (lf 1138699) (lf 132504104607913) (lf 4353854988144777773126) (lf 4722929499901061333052)) (node (lf 10134659219) (lf 106115288719529) (lf 6375989279) (lf 3244397)) (node (lf 103914386186389) (lf 106115490054320) (lf 549497984988561450) (lf 10603749406)) (node (lf 3825541159) (lf 14832771277) (lf 133605831098546) (lf 16912449594))) (node (node (lf 95118293082253) (lf 1089971177462849698) (lf 66526426882121) (lf 1007735)) (node (lf 47830836387863) (lf 67624059232307) (lf 827491) (lf 105562780467216)) (node (lf 10671538318) (lf 56630687948871) (lf 139104127639725) (lf 13825761358)) (node (lf 58827026571307) (lf 113813078204559) (lf 139104933028021) (lf 16912449603))) (node (node (lf 87420906365063) (lf 1499191) (lf 16711884953) (lf 3285391)) (node (lf 118209782210711) (lf 68723839311925) (lf 128108608413863) (lf 10201022488)) (node (lf 1368227) (lf 5436416071) (lf 1695919) (lf 105564793733166)) (node (lf 15906250925) (lf 14027432081) (lf 7986667575) (lf 15435874405))))) (node (node (node (node (node (lf 155659) (lf 16912449637) (lf 155659) (lf 155659)) (lf 279249568330498086) (lf 1728595) (lf 70926620893241)) (node (lf 96217938911371) (lf 4353710855362368126998) (lf 14832722075) (lf 3178789)) (node (lf 7896026202252887867526) (lf 139101174472885) (lf 1044962122311188646) (lf 10201374744)) (node (lf 1384611) (lf 15638012103) (lf 576522881959002192) (lf 128654538260526))) (node (node (lf 13355835527) (lf 62126769446957) (lf 14832804051) (lf 8389615723)) (node (lf 114908697059465) (lf 31339772715033) (lf 16980353229) (lf 3211591)) (node (lf 32437673615371) (lf 4228309023) (lf 1117020816129196200) (lf 126454307012636)) (node (lf 100617059377319) (lf 13893197963) (lf 4501537042520553046066) (lf 138550679928886))) (node (node (lf 10403045515) (lf 32439284441139) (lf 119311441748119) (lf 139104664395965)) (node (lf 14161207443) (lf 136901614297241) (lf 1769680) (lf 3219847)) (node (lf 121508719730829) (lf 581699) (lf 1062978719843958954) (lf 131951999451166)) (node (lf 11342766217) (lf 1695823) (lf 68727329415221) (lf 128655746220096))) (node (node (lf 25839664226311) (lf 7852171315) (lf 119311441764505) (lf 778303)) (node (lf 87421443301511) (lf 4501284810151336230938) (lf 65427989127267) (lf 128652524994576)) (node (lf 18144022437905) (lf 127007486189767) (lf 1135037413930401964) (lf 15704342563)) (node (lf 58827831861259) (lf 62127843434573) (lf 1135041812513849524) (lf 131955220676686)))) (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 11879702699) (lf 16309199059) (lf 4722911483302723125304)) (node (lf 113810124955783) (lf 101717107859607) (lf 14765670554) (lf 3309861)) (node (lf 101715094462613) (lf 139100905971869) (lf 62129454243881) (lf 133051108442136)) (node (lf 1482921) (lf 15638143177) (lf 16175177937) (lf 138550143057966))) (node (node (lf 7305658333200028598407) (lf 106114751783081) (lf 14564368533) (lf 8255266875)) (node (lf 792713258540826760) (lf 35737953443865) (lf 14832803997) (lf 3342675)) (node (lf 10537361555) (lf 70922862469153) (lf 67627280851019) (lf 136349911810076)) (node (lf 127005875364007) (lf 5436448843) (lf 134706483716275) (lf 14362001466))) (node (node (lf 13624369291) (lf 63225878437907) (lf 972895731106496662) (lf 139104597278908)) (node (lf 7748434236364146507923) (lf 136902151184553) (lf 106993846205060452603936802) (lf 85771570872336)) (node (lf 990895282651873420) (lf 11953940565911115726914) (lf 62129722712109) (lf 11678277678)) (node (lf 15637815465) (lf 423381800648753166) (lf 112434676557187076642734132) (lf 138551351017536))) (node (node (lf 43432789794827) (lf 12685058227) (lf 136903762043081) (lf 8658067521)) (node (lf 118207768879239) (lf 35738222026805) (lf 531481937547149350) (lf 138548129792016)) (node (lf 35736342732825) (lf 127008023109831) (lf 1974479) (lf 16241279011)) (node (lf 1417261) (lf 14027448525) (lf 8121147479) (lf 14362124374)))) (node (node (node (node (lf 89070240874630) (lf 136355146301546) (lf 89070240874630) (lf 89070240874630)) (lf 11745419407) (lf 133605092909203) (lf 136904835801273)) (node (lf 7600842271574581174406) (lf 101167352135830) (lf 68725718556701) (lf 3162419)) (node (lf 972861642219094152) (lf 4362592315) (lf 136905372803303) (lf 10940022812)) (node (lf 30239724216359) (lf 1663051) (lf 132507057856721) (lf 113261912113206))) (node (node (lf 110512261243017) (lf 106114751766673) (lf 1761367) (lf 68727732019261)) (node (lf 936845489248239752) (lf 106115288719541) (lf 139103053717661) (lf 3309923)) (node (lf 711654513434574986) (lf 4722659250934311682080) (lf 549498535348551754) (lf 100066161770526)) (node (lf 8486322021408760414342) (lf 14027432139) (lf 134156727894194) (lf 16107044922))) (node (node (lf 9887797121270329483274) (lf 133602945179827) (lf 118211594469526) (lf 1056887)) (node (lf 954862087519248530) (lf 9150418326558640242840) (lf 128658297348258) (lf 95667175669776)) (node (lf 87421577519247) (lf 14228750536) (lf 110016824868412175078228012) (lf 1335354)) (node (lf 8560118009301034123400) (lf 14027448519) (lf 139104664576213) (lf 15704342595))) (node (node (lf 43433863667727) (lf 16443187381) (lf 136903762026649) (lf 3162371)) (node (lf 118209782145171) (lf 68723570860085) (lf 128108608643239) (lf 10939990040)) (node (lf 352291) (lf 1035941177416278150) (lf 1925295) (lf 16912769148)) (node (lf 12684992683) (lf 16174948559) (lf 7986896951) (lf 133055269191766)))) (node (node (node (node (lf 10134560903) (lf 138554572243056) (lf 10134560903) (lf 10134560903)) (lf 62125695688745) (lf 5973385299) (lf 1121530463204868280)) (node (lf 2951695242168969052168) (lf 1515577) (lf 2072797) (lf 3178821)) (node (lf 1269787) (lf 4228341815) (lf 136905372803241) (lf 105563585773596)) (node (lf 56628540203047) (lf 113813212455051) (lf 65428794531891) (lf 128655075131446))) (node (node (lf 5033287691) (lf 132504104607889) (lf 4353854988144777773078) (lf 4722929499901061201980)) (node (lf 10403094675) (lf 106115288719513) (lf 14832836817) (lf 3285391)) (node (lf 121506572230805) (lf 106115490054320) (lf 15906726115) (lf 113260301500446)) (node (lf 3825606697) (lf 15906513101) (lf 2007157) (lf 12885450816))) (node (node (lf 112711552966797) (lf 1089970077883973778) (lf 66526426882073) (lf 1007711)) (node (lf 47832447000599) (lf 67624059232299) (lf 860261) (lf 9664225296)) (node (lf 87421510402190) (lf 47834057990151) (lf 139104396091597) (lf 14362001443)) (node (lf 58827831877675) (lf 13893197967) (lf 136905641074869) (lf 117661569302606))) (node (node (lf 113809185431687) (lf 31339772796967) (lf 136903761928345) (lf 3293443)) (node (lf 118209782145159) (lf 68723839311917) (lf 15504007367) (lf 105563317338136)) (node (lf 1400995) (lf 7047028807) (lf 1080992568866095278) (lf 11677491246)) (node (lf 12684992653) (lf 16174948553) (lf 2039929) (lf 15704342629))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128658296356966) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 279249568330498062) (lf 12470512450370236071954) (lf 4722911483303528562776)) (node (lf 113810124955787) (lf 4353710855362368028694) (lf 14161633435) (lf 3195173)) (node (lf 7896026205551489900678) (lf 106115557073053) (lf 1908841) (lf 126454038577176)) (node (lf 1417379) (lf 14564335817) (lf 576522881959002160) (lf 131953073193006))) (node (node (lf 11208417415) (lf 62126769446953) (lf 16443416787) (lf 8389615675)) (node (lf 114908697043081) (lf 66524279136281) (lf 14832738461) (lf 3162443)) (node (lf 87421711769747) (lf 4228243487) (lf 1117024664621220008) (lf 128653330300956)) (node (lf 100616656707719) (lf 15772246155) (lf 4501537042520552914994) (lf 12885426234))) (node (node (lf 11476787339) (lf 32439284424723) (lf 119311441649815) (lf 139104127525053)) (node (lf 12013756563) (lf 106115288703129) (lf 14765719760) (lf 3277179)) (node (lf 846763051944411276) (lf 614467) (lf 1941613) (lf 133051511095326)) (node (lf 15637749927) (lf 423382350740144198) (lf 68727597867093) (lf 131954281152576))) (node (node (lf 25840603766799) (lf 4094107701) (lf 14564384969) (lf 576527830432333886)) (node (lf 100615985504407) (lf 4501284810151336165402) (lf 65427989127207) (lf 131951059927056)) (node (lf 35736342749209) (lf 113812943986823) (lf 1135039063399170220) (lf 15704809578)) (node (lf 96218878664843) (lf 62127843434569) (lf 1135043461982617780) (lf 133054732320846)))) (node (node (node (node (lf 1204363) (lf 138553901154406) (lf 1204363) (lf 1204363)) (lf 97318524477583) (lf 14295916691) (lf 136905641238745)) (node (lf 113811198828687) (lf 100617327796375) (lf 14765605018) (lf 3326245)) (node (lf 119307280507029) (lf 139100905906333) (lf 66528037642313) (lf 136349643374616)) (node (lf 1482925) (lf 14564270217) (lf 16175145169) (lf 12214288438))) (node (node (lf 84122371432583) (lf 97318524493969) (lf 16443482325) (lf 13946297033705831350330)) (node (lf 936828446616682632) (lf 66524816023593) (lf 16980353229) (lf 3318163)) (node (lf 10537361547) (lf 2398355985748246003744) (lf 59930564976683) (lf 138548935098396)) (node (lf 127005875298439) (lf 6241755211) (lf 134706483585203) (lf 827450))) (node (node (lf 13624500363) (lf 92487031301390908245950482) (lf 118761685926038) (lf 139104060407996)) (node (lf 46731190542357) (lf 136902151184537) (lf 106994141352965631956762658) (lf 86871082516496)) (node (lf 990895282651824268) (lf 1679561) (lf 68726792478765) (lf 12214255651)) (node (lf 12416524425) (lf 114912858300615) (lf 139104933028083) (lf 13825065027))) (node (node (lf 43433863536651) (lf 16443154611) (lf 119311441666201) (lf 8658034801)) (node (lf 118209782161559) (lf 35738222026797) (lf 531481387455791142) (lf 85772107743256)) (node (lf 35736342732817) (lf 118211393151111) (lf 1974447) (lf 16241680498)) (node (lf 4094009387) (lf 114912858316945) (lf 8121147447) (lf 126458199326806)))) (node (node (node (node (lf 2617368583) (lf 138554169589866) (lf 2617368583) (lf 2617368583)) (lf 792729753094504590) (lf 16309182611) (lf 136905574121688)) (node (lf 7600842271574514024582) (lf 828762948696850582) (lf 68725718491165) (lf 3277107)) (node (lf 972878684850667668) (lf 4362592311) (lf 136904835915977) (lf 95667980976156)) (node (lf 56628003282983) (lf 58829174300683) (lf 132507057660081) (lf 117659958689846))) (node (node (lf 900812294115631238) (lf 132504104607917) (lf 52232775721031) (lf 70926889558077)) (node (lf 1204243) (lf 101717107974297) (lf 6376054863) (lf 3342691)) (node (lf 1286173) (lf 4722659250934043246624) (lf 549498535348551722) (lf 10603675678)) (node (lf 8486322024707295297670) (lf 14832738507) (lf 134156727763122) (lf 16241279034))) (node (node (lf 86321394720907) (lf 133602945163411) (lf 1777753) (lf 1056863)) (node (lf 1237015) (lf 9150449853405299277976) (lf 133056343859362) (lf 100065222246416)) (node (lf 10671571094) (lf 1630279) (lf 139104396091627) (lf 12886237248)) (node (lf 1400875) (lf 14027448463) (lf 139104664576181) (lf 16107044931))) (node (node (lf 87420906365067) (lf 12685058197) (lf 16711885001) (lf 3187075)) (node (lf 100615985488007) (lf 68723570860077) (lf 15638257863) (lf 95667712540696)) (node (lf 417827) (lf 1035945575462789254) (lf 1892559) (lf 100067235512366)) (node (lf 12685025453) (lf 14027448465) (lf 7986798679) (lf 136353804124246)))) (node (node (node (node (lf 13355786375) (lf 136355683172466) (lf 13355786375) (lf 13355786375)) (lf 35737416622097) (lf 7852433491) (lf 136904768684216)) (node (lf 97316511015053) (lf 31339772813337) (lf 1810589) (lf 3195205)) (node (lf 32437673631771) (lf 4228341807) (lf 136904835670185) (lf 10469531676)) (node (lf 56628003266567) (lf 15772262603) (lf 67627817787443) (lf 131953610063926))) (node (node (lf 5033385995) (lf 8855301943827497320616) (lf 4353854988144777674774) (lf 4722929499900524331068)) (node (lf 12013707411) (lf 136902151184567) (lf 14765719760) (lf 3342709)) (node (lf 103914386186381) (lf 12953551032) (lf 15906726091) (lf 117658348077086)) (node (lf 7046897705) (lf 14027432077) (lf 68727597867123) (lf 113262583201856))) (node (node (lf 918828891648401546) (lf 1089971177395601554) (lf 66526426767385) (lf 1007679)) (node (lf 47832447049751) (lf 67624059232283) (lf 893029) (lf 113259361976336)) (node (lf 18144022470681) (lf 56630687883271) (lf 139104396091565) (lf 14362632278)) (node (lf 32438747488267) (lf 13893165199) (lf 1135043461982863572) (lf 13825253454))) (node (node (lf 96217938927759) (lf 65424767508531) (lf 9150562459341049888920) (lf 3326211)) (node (lf 6715326495144419672198) (lf 68723839311901) (lf 15504007335) (lf 10201096216)) (node (lf 1466531) (lf 4899528713) (lf 1974385) (lf 113261375242286)) (node (lf 15906349229) (lf 14027399313) (lf 66528440393833) (lf 16107044965))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dea412c4110895 0x1b6a413c2230452 0x209e41386d50442 0x20a61a2834b09d1) (w 0x20ae0b9817909d5 0x13a2416c38706a9 0x209c2c5482f8bd6 0x20ce03382069063)) (q (w 0x13ba41ac21f066d 0x8a419b4837833a 0x11be23783549073 0x20ee28485eb0c0d) (w 0xa5241ec2b1066d 0x17ac333483f8386 0xc5c15182829083 0xa4c0c984ea9087))) (q (q (w 0x211e1d18488908b 0x20b2424c29d0529 0xe7400a484b876a 0xe761b1836f06aa) (w 0xfbe1f783f306a9 0x155434486c10d75 0x15560ce820487e7 0xcda344c3e30b15)) (q (w 0xbc439446bb8442 0x213618f877a8d83 0x213e18a83170f1d 0x21462f585ed0fdd) (w 0x214440685f70fed 0x1e2c2f6878090a7 0x17b42fd87a290ab 0x1fdc2f7879690af)))) (q (q (q (w 0x17bc3cd485990ae 0x17e4406485b8bd6 0x20c242dc85b0f46 0x784103485d8a12) (w 0x2186399873710bf 0x218e18c83150ef1 0x93c34286c30d29 0x3ec0ae424f8306)) (q (w 0x219617983308d2b 0x812433c2750bcd 0x18ea434c31f0442 0x21ae33485c905ea) (w 0x21b610e85110b0d 0x21be1c0838708a5 0x21c62f5850909d9 0x19a4439c5090c19))) (q (q (w 0x9ac12c48758bd6 0x21e6179833290ef 0x212a43dc49d0f99 0x123426084c30846) (w 0x173c2db487d891e 0x220618d833490ff 0x46a441c2c70321 0x11e4262488588f6)) (q (w 0x1eec18587a6910f 0x222e1fa84c49113 0x55a446c0e902b5 0x3a43cb488f81d2) (w 0x52448c15701ce 0x225604288938ebe 0x225e23580e90229 0x22663bb808f0f29))))) (q (q (q (q (w 0x1d4444dc0850029 0xb04089489d8eee 0x228618a8334913f 0x1312451c23b0685) (w 0xc7439b48a587fa 0x4b40978014914f 0x12cc185814e9153 0x22b63ba80149157)) (q (w 0x52457c7570029 0x7dc18948b18eaa 0x22d619f83431167 0x1a3c1a686810d45) (w 0x22e61f88354916f 0x130426284af0956 0x22f624d88b89177 0xd5425783ed0985))) (q (q (w 0x22fe45d847908e6 0x230625784ab06a9 0x193c461c1fb0681 0xb2c44148c58612) (w 0x12941cd848e9107 0x1196232846e918f 0xa1a237c49d10f9 0x15ec3bd48c9853a)) (q (w 0xfb41aa48cb8f7e 0x1fe2467c7bf119b 0x1f72468c74b0972 0x1f02469c73d0972) (w 0x1cfa46ac7390972 0x234e46984bb096e 0x235e09881330029 0xb9246cc4b70ebe)))) (q (q (q (w 0x212c24448db8486 0x208a46ec49d0986 0x192246fc7f90bda 0xd542f188e1877a) (w 0x2396124828891c7 0x239e3f485ef0f29 0x23a618a83210e71 0x44a3a8c7510029)) (q (w 0xd02475c2bd01ce 0x23be18488ed8456 0x1f043cb82a30fed 0x23ce0d6829a91e3) (w 0x56247ac49906a9 0x22fc3d248f7810e 0x8ac0c848f98f2a 0x23f63ba878d11f7))) (q (q (w 0x1a5a47fc6230c79 0x94634582510cf6 0x19ee47e822d0f19 0xd3234bc75f0321) (w 0x1dd40c8469d8d3a 0x1eb42f687b88eeb 0x1cfc2f6874891fb 0x11ac23d88589203)) (q (w 0x60c340868e9207 0x1a3e1d2848e8d03 0x55a482c08502b1 0x173c30d490781c2) (w 0x23ea485c47b1213 0x104c22748fb845a 0x243e04388ae921b 0x244604380850efd)))))) (q (q (q (q (q (w 0x244e0bd817f0535 0x1efa48ac08502b9 0x23c0ae490f921e 0x1f2c2f487c8922f) (w 0x1e442f787ca9233 0xfce1f981829237 0x226a48ec5cf0b69 0x226e0ab815901e6)) (q (w 0x1f2a48fc13102ad 0x12fa490c66d0cd2 0x146c460835507f2 0x248e30d861f0bb2) (w 0x2072442c2cf1109 0x185a492c7eb07ea 0x19cc3e549278b9e 0x7340c849298cde))) (q (q (w 0x7dc30d861f04f2 0x24b611b83409257 0x5fc149492f8612 0x11ec495893182f6) (w 0x24ce15e833f0686 0x9dc218814301a9 0x1ccc25c87808287 0x24de1368292926b)) (q (w 0x24e649888fb0422 0x130449dc0bb0285 0x1de249ec11b0232 0x1cda49fc7330642) (w 0x24fc4a0c327063e 0x6b449b88fa927f 0x4ec06a49319262 0x10b413b8937817a)))) (q (q (q (w 0x39c475893d02ae 0x1cca475c2bd067e 0x122249ec77f0976 0xbc43974943874a) (w 0x188c333494585e6 0x1ec41788724928f 0x1cac17887b69293 0x1c5c17f878c9297)) (q (w 0x1d2425d87e88e2f 0x1d2425c87f6929b 0x254618d8336929f 0x243a3a6c74d0029) (w 0x524a9c8d90262 0x4f406a49139226 0x5209ec0bd0862 0x132c3a149558eb6))) (q (q (w 0xc9c10449578e8e 0x256e0bd81b292b3 0x25762fb85f10fe9 0x1ec43a0811f0e49) (w 0x159e1de856692bf 0x16224b0c5bf0c15 0xa1a4b1c5490cae 0xbfc199496581ba)) (q (w 0x25a60f082e692cf 0x63c16a496b85f2 0x1174305496d8316 0x25c612482e492df) (w 0x16124b9c5490a6d 0xb24bac5490a12 0x152431c497786de 0x197412485a492f3))))) (q (q (q (q (w 0x25f6138831292f7 0x25fe07c80f30029 0xb9a4bac65712e9 0xbe431f498185f2) (w 0x23960ce88e49307 0x19d24c2c1e10415 0x60c00386850d86 0x76e0ed81e3130f)) (q (w 0xa120f1c5bf0e91 0x199432e85a70872 0x262621680d48873 0x81a0f1c1e30e95) (w 0xa424c5c665043e 0x19d400342918486 0x152431f46758cee 0x26362de863a8cef))) (q (q (w 0x9242df82a70871 0x26462df85a6931f 0x264e332865d05cd 0x21e24cac2a7050d) (w 0x1c3a43cc6650cae 0xcf24cbc2a10546 0x266e11d89998626 0x26763dc81e10f15)) (q (w 0x182a4cfc19d050d 0x30400a49a1854e 0x92417449a38042 0x82a4d2c6650cba) (w 0xbe431e49a7833a 0x135e0c084d69353 0x18ea4d5c08d02b5 0x16fc21c49ad8a8e)))) (q (q (q (w 0x26c61518336935f 0x19224d9c19d0505 0xbc419949b58b7a 0x26e63328657136f) (w 0x1932141c2490505 0x19224ddc5bd05d6 0xa8c39c49bd8aae 0x270612485a8937f)) (q (w 0x5624e1c5470b11 0x81a4e2c04b008e 0x230424449c78446 0x272e46b84909393) (w 0x178a4e6c665134d 0x67410449cf8856 0x274e124828493a3 0x26924eac2330e89))) (q (q (w 0x9e432449a583c2 0x9e42f149d78c9e 0x192a4ecc64f0c92 0x10624edc5470b7a) (w 0x8e405649dd884e 0x165e2cb856293bf 0x278607280e10029 0x168a4f1c5470c9d)) (q (w 0xbac19a49e58cba 0x27a6217864e93cf 0x182a355c6c30d55 0x1b0c35349eb8b7a) (w 0x22f624c88bc8d4f 0x12fa4f6c4c1098a 0x23c3a649ef87ea 0xe3c05a49f1811a))))))) (q (q (q (q (q (q (w 0x199432b883893e7 0x27de10c858893eb 0x27e646a808f0ef5 0x27ee3c3821f0dcd) (w 0x27ea4fec45d0c19 0x27ea4ffc2030442 0x195c43949fb904e 0xbe433b4a018cc2)) (q (w 0x32409988ae9407 0x1efa502c489091e 0x281e3e084b70ae6 0x256c06580c5107d) (w 0x243c2bb8491036e 0xfc41f0808f12a6 0x281424c849b06aa 0x12dc3df88d50eae))) (q (q (w 0x141c30b49538f82 0x217642e858b0f96 0x209c3d381e10409 0x15ec46583f70f8e) (w 0x254c04683e10ada 0x1efc46a81930cca 0x281c3e287c1096e 0x12dc3df83df12a7)) (q (w 0x179c2da43df8f82 0x63420c861f1413 0x256c062828f051a 0xf7c2bd815d036e) (w 0xe0c1c2849d0922 0x126c1aa836509aa 0xac46b848f0932 0x1f0425b87bf11aa)))) (q (q (q (w 0xd963ab8a0712a6 0x23521efc2a70f95 0x6da4a9c02702b6 0x3c4503c57b0aee) (w 0x254c46b801502ba 0xd941d288d50eae 0xf743e084b70f7e 0xd943e084b70f7e)) (q (w 0x254e230835486cb 0x282e22a844f06c6 0xe6c00a8a0d8826 0x22ba507c757074a) (w 0xd9450780f5074a 0x3ec46b8156941f 0x1efc508c4bb0e72 0x283e50783650eae))) (q (q (w 0x284e233836308a5 0x109425f83cf08a5 0x284c50583550846 0x285e1cd8354942b) (w 0x114c22a842308ce 0x283c01383650056 0x286e243815c9433 0x1efa50ec4bb0e72)) (q (w 0xac22a8a1d1432 0xd945078023004e 0xf8443788ce941f 0x108c0118a0f078a) (w 0xd94015845308aa 0x56c39c4a19804e 0x28643df8a1d8976 0x124250cc023004e))))) (q (q (q (q (w 0x15242c44a1f8822 0xd943ab8a109443 0x20fc4ad4a119432 0x1efc1f888ce907f) (w 0xd5424d84be9447 0x289620483630886 0x7141aa84670725 0x123c4ad849b038e)) (q (w 0x28941f080890aee 0x110c25f4a258812 0x2894241804507c2 0x104c20488af1446) (w 0xd8c1aa44438f7e 0x250c022849b07c2 0x126c1aa4a258922 0x118424c84be944f))) (q (q (w 0x28ae24d84889453 0x289400a80f51416 0x12642604a259452 0x289451184611453) (w 0x286450887bf0886 0x283e1b28757141e 0x1222508c2f90e39 0x14243044a198932)) (q (w 0x6da516c2a7144b 0x112c1b68a2f8af6 0xf1451184610eae 0x1132518c365141e) (w 0x118451880270056 0x28c61e283651446 0x28ce013802b08a9 0x272a51ac42906a9)))) (q (q (q (w 0x28ba4e5c7391466 0x28be2bb8a0f0eae 0x28de011802b07c1 0x272a517ca31145e) (w 0x1d5c51787bf0976 0x284c3df49cb86ca 0x1efc046890e945f 0x272c2048364921f)) (q (w 0x288c51b84429463 0x28c44e583650f7e 0x226e46b889a8887 0x187437e89950f95) (w 0x179406a889701ae 0x70c0e381c508a6 0x6dc0d88369031a 0x12741aa84671136))) (q (q (w 0x1984502849b093e 0x1e440c987570cca 0x12ec39c8a31141e 0x272c22184110826) (w 0xa0c3d341c586ca 0x11a437e87cb054e 0x64c332866108d6 0x10443e48a0f0f22)) (q (w 0xac22983651396 0x7161b281c5004e 0x1f2a221c13102b9 0x226e2de85bf0c2e) (w 0x1f1c30f88710f95 0xe0c1c2856f0386 0x1f0c1ba81b7036a 0x64c3ab850307b2)))))) (q (q (q (q (q (w 0xac1ab81c5141e 0x26561c1844e836f 0x12ec3df8461142d 0x115422580f30e72) (w 0x6dc0e283650826 0x1d5c0e28049002a 0x104c233844a9397 0x540db83651396)) (q (w 0x272e3ab81c50092 0x272c1b2897f0885 0x1efa221c757002a 0x110c39c84bb140e) (w 0x21f2221c757141e 0x6dc233844b0902 0xd940e28443009a 0x1024230844a9397))) (q (q (w 0x6dc1b283a106aa 0x110e0e284431396 0x1f2c4e5c2a71401 0x115c23584690dfa) (w 0x15b422987c30f8e 0x283c3c883650aee 0x6de2218027036e 0x7141b28a1b1465)) (q (w 0x1ce422180270046 0x6de0db87bf0976 0x716332865d1301 0xd521b2c5470a71) (w 0xe3c1aa44438856 0x19741b249818856 0xea21b2c7c5072a 0x281e02683b507a2)))) (q (q (q (w 0x285401688d711a9 0x6dc3ab83a91302 0x281c25f8649009a 0x12dc3df839b090a) (w 0x260624384550f82 0x281e02683d90751 0x141c0fb85990f8d 0x181c18887c31076)) (q (w 0x9e41b884570f96 0x235c25f84690b7a 0x1ce43e086490c9e 0xf643df84bb096e) (w 0x260450383b7076a 0x1d5c330865706ca 0x1184233835486cb 0x121c3e0844f1077))) (q (q (w 0xe7c1d187bf096e 0x1342bd83a89303 0x7dc1884a079302 0x19243278279042e) (w 0x1dec50383b70772 0x6dc1b281d703c2 0xd963d389810f8a 0x130a507c9690ef5)) (q (w 0x283a50ac3b5076e 0x1f3417c8a15140e 0x199432e871d06ca 0x1e9c4c087c5023a) (w 0x26061b7845486cb 0x121c09588a911aa 0x12ec3df48a98eae 0xd9409588a90e72))))) (q (q (q (q (w 0x12ec0ae873886cb 0xe3c4bb48a986ca 0xe741aa88af08a6 0xe943ab84090826) (w 0xe6c0db8a0b0736 0xd521cec8a90f7e 0x25de21188a988ee 0xd941ce815d11a9)) (q (w 0x20c21cec3dd06cb 0x14143e3850707d2 0x1b6c0db86570ad6 0x281e0c582d69063) (w 0x16f42df86490f99 0x20c43e184cb13ca 0x1ec04587c509b2 0x22bc1dc839f0f96))) (q (q (w 0x120441d84690f92 0x114c20284110826 0x1243ab866108aa 0x1f0425d873906ca) (w 0x20c61ce87bf096e 0x20ec4f2c3b70919 0x235c00a8413089e 0x1243ab8831004a)) (q (w 0x1f0425d873906ca 0xd961ce87bf096e 0x288a1cec83b08a5 0x1e9a418c4c3143a) (w 0x15c426b4a0f83c2 0x7843e28a158a8a 0x1dec413820703ae 0x1994502808b0f4e)))) (q (q (q (w 0x1f1c39c806306ca 0xfe41de83fb0976 0x104441884c31446 0xd942448409073a) (w 0x1efc4d58a049063 0x20c43e088d5096e 0x126c1ce483186ca 0x27443c8439d9062)) (q (w 0x124441380cb0536 0x15b409887c30f8e 0x27e448780810aee 0x288c1f0857b00c6) (w 0x235425b87bf0932 0x1994418839d0f82 0x17921cec365036e 0x20c630b861f04ea))) (q (q (w 0x1ce446a84bb145d 0x285e17c87a693f3 0x5743e084b7121d 0x286e2418411082e) (w 0x1f041b384b70f7d 0x1d5c248844f11ae 0x28761ce838306ca 0x286c3e4889b0c79)) (q (w 0xe144fc8a17143a 0x126c38e83550706 0x124c43d849f0932 0x27e61ce865d0cae) (w 0xc420e2c1e10389 0x27e42614a1784da 0x286e1b2848893f3 0x1dea50ec499144d)))))))) (q (q (q (q (q (q (q (w 0x195c42e41c5838a 0xf543df485d904e 0x85a1eac39d13f2 0x15244c981d713ee) (w 0x264e0db865705f2 0xc440fb81f5042d 0x1f34324864f04f2 0x6dc3e2857d1326)) (q (w 0x264e3e3871d0f4e 0x209c0eb806b040d 0x264c2ba85450ef6 0xfec1fc86db0f8e) (w 0x102426b8355077a 0x941b88a1b0822 0x199408e88d70256 0xe041f183650eae))) (q (q (w 0x1f041e2839d13f2 0xd9424783d5096e 0xfb42048a0a86cb 0x235425d87bf1446) (w 0xd964fc83650e72 0xe041b283bb11e9 0x13aa1b2c39d13f2 0xfc4262439d833a)) (q (w 0x126c41d849906aa 0x19844bd87a687ab 0x141442e87c292f7 0x1f1c2ef897b0992) (w 0xe241fe88311136 0x1f240db84c507c6 0x217626587c48bbf 0x177e03b80850bbd)))) (q (q (q (w 0x198432e82490b4d 0x27de14e82849327 0x177c25d81590e71 0x127443d84490822) (w 0x126c41d849906aa 0x25fc09980fb0f22 0x1efc25d87390eae 0x25ea2efc36507aa)) (q (w 0x226c24883a710ba 0x2176099887b0f92 0x16ec2d9826f04b1 0x217450f83a709aa) (w 0x112c1c283690f86 0x3cc3c881330bbe 0x12ec39c80fb12fe 0xd5441d83d50f7e))) (q (q (w 0xd943ab84990936 0x20ec1cd87be87ab 0xa439c844b0976 0x13406088af12fe) (w 0x1d5c2088489091a 0xf822efc3d506ca 0x118441d88cf0736 0x22bc014844b08ce)) (q (w 0x1efc3ab89a30182 0xf3e1e7844a90bb 0x233e1cd883b097e 0x12ec3df885d0916) (w 0xd943ab897f0e72 0xf54246485d87aa 0x7160e287c492f7 0x21744bd804d0911))))) (q (q (q (q (w 0x288c1f0485d87aa 0x11439c84bb0f7e 0x168a4bdc04d0266 0x226e330865d1136) (w 0x187c2ed81c905a5 0x14242a387cb0c92 0x86432b858b0b12 0x15f410b889b0f9a)) (q (w 0x132c3e383e3036e 0xff428287c50f86 0x3a425f81b70712 0x136425d873901f6) (w 0x1241d387bf06aa 0x123c1d283a1009e 0x1f241ea875712f6 0x111422484050bbe))) (q (q (w 0x13e42e840906ca 0x1ce425d8a23097d 0x1114204804f12fe 0xd943ab83d510ba) (w 0x141c2de8616809f 0x197432b85870c72 0xa74283861e836f 0x177e284858687ab)) (q (w 0x185c30d81d10a45 0x21760e6861e8c73 0x130a44dc2190b15 0x1efc242897b87a2) (w 0x25fe02787c1096e 0x12dc3df83dd02b1 0x13c3e0897f11aa 0x197432b863e92ff)))) (q (q (q (w 0x13042118a229347 0x1224014802107c2 0x21ee3df887b140a 0x15cc3d381c50e39) (w 0x123c08e812b0af6 0x12dc4bf887b0f7e 0xd9402788d50f82 0xf841c184c4838b)) (q (w 0xd541b280c5121e 0x71424c8a230936 0x1f0425b87bf11aa 0xf8243dc97f009e) (w 0x27e646b81550052 0x288c4fc887b0921 0xd943ab81c50932 0x1f0425b87bf11aa))) (q (q (w 0x1612027c97f009e 0x22e41f041c58a92 0x124424481550936 0x1d5e1f888cc86cb) (w 0x126c1aa838306c9 0x28643ab84c3098a 0xd042b6824086cb 0x624244849d0626)) (q (w 0x4ac46b8185030e 0x2336332885e90f7 0x234047808110f5 0xd961b2815b02ae) (w 0x21ee1fb808107c1 0x159e2b381ff1185 0x31c41fc83f0535 0x52461c0f102ae)))))) (q (q (q (q (q (w 0x27ac2db46f58dea 0xd0c138834091ab 0x6340c7824112ff 0x8e401c80ae93f3) (w 0x1eaa502c0770162 0x1f8c3bf87e7134a 0x9b419f49a58f2a 0x135250cc87704b2)) (q (w 0x261a50dc5790aea 0xe72511c245048e 0x9e42f3439d8a12 0x286c2da4a2f8c8a) (w 0xe72518c9f904da 0x1094260439d8cc2 0x5251cc44f1467 0x84c1a04185830a))) (q (q (w 0x238c0ad80910626 0x1d5c222846907f6 0x130c260883b070e 0x235c24181870312) (w 0x102420881330256 0x16fc4c9875491af 0x1d44456876f0ee6 0x72416a4755802a)) (q (w 0xd0a4c9c341067e 0x264c189896d03ee 0x28f61fe83549477 0x1dc51d8a3f93f2) (w 0x1d560ac8755010a 0x1d54418838906a9 0x130424f849d0936 0x3ec0748445098a)))) (q (q (q (w 0x102420988d702ae 0x5623aac4050822 0xe041aa48d780ee 0x126c24c84c50896) (w 0x29063aa849b1076 0x13041da838712a5 0x1d5452084890986 0x28ec12e829a8eab)) (q (w 0x20ec1fc89f911c6 0x4ac20884830986 0x11ac234842302ae 0x9422a845308ce) (w 0x56c045802300f6 0x1d54005800d01f2 0x13141dd84c08eab 0xd3c1a9847f12a7))) (q (q (w 0x10ac2b186489483 0x14242c54a4386aa 0x564060815a948b 0x29261ff8354948f) (w 0x1e543f089cb0fd1 0x1fda525c7010fca 0x1fcc3cb87031396 0x11dc52584b70fde)) (q (w 0x2924262845706aa 0x15c42ba85690122 0xedc1ee84990752 0x3c40708491091a) (w 0x4c40ab8159018a 0x272e3aa800b001e 0x292e261884b0981 0x12dc4494a4d86a2))))) (q (q (q (q (w 0x55c0108a4f92aa 0x272c0248a4d090a 0x195c3064a4d8eaa 0x22cc19f4a518cc2) (w 0xcfa529c28b04aa 0x6441898a558576 0xad40d9829294af 0xa745284a59831a)) (q (w 0x7dc3f2833f0a12 0x138c52c8a57046e 0x23343f14a5b8eb6 0x294c52d87e10ae2) (w 0x1f82529c7ab0432 0x29443f185090ae2 0x16643f28223119a 0xd0414e897d03fe))) (q (q (w 0x1fa43d58a530686 0x11e423b838d020a 0x2802528c457070e 0x185c14e87e908ba) (w 0x6cc2d885ab0526 0x1f8c2b885450fc2 0x1eac52b818b119a 0x12dc3ad81050e02)) (q (w 0xe743f041b38446 0x16d43f184c90ae2 0x1d6c3d58a19119a 0x23ac3f485e70f2a) (w 0x159c11181b3110a 0xe241fe80d50fca 0x29442628a3f0716 0x1dc02389110dbe)))) (q (q (q (w 0x18c25b8955010a 0x127c0ab8021069e 0x124420c887d093a 0x1d544e58351149a) (w 0x15c41ce87ee808f 0x23342da87f10992 0x179c11187ad1432 0x35444287f30fee)) (q (w 0x131451f838b07fa 0x272c07384791122 0x127c0ab8351069e 0x1e043af887d093a) (w 0x60a0d9c7550dc2 0x195c52248b7916e 0xd0c495833e9223 0x24ae1a78977057e))) (q (q (w 0x25de1a181f7067d 0x1fc451fc5710fdd 0xfa4466891114a3 0x15ac26a49118446) (w 0x16d448887f30ad2 0x295c2f389770516 0x1fdc3d6875f06a2 0x27e42b58a589223)) (q (w 0x414495891104aa 0x1dc3c086e10366 0x1d7c3ee8893010a 0x127c24e8419008e) (w 0x55c43e84910042 0xd443aa80631396 0xfa42c44047949a 0x1fc43f985490446))))))) (q (q (q (q (q (q (w 0x6ce32b85710ad6 0x88c488c3e91489 0x25a43f8492b8cae 0x2916332865d0ad2) (w 0x185c526c5bd0c79 0x131426083890926 0x1fcc49587f708ee 0x1b840d987ef148a)) (q (w 0x22c03d82f90f02 0x224c39187f90f5a 0x1d5432e86570fba 0x4ac099811d1396) (w 0x236c14d4a45808e 0x15c43f0819d0f2a 0x81c10481e10fc6 0x18c332865d0446))) (q (q (w 0x8c3d58155023a 0x1ec36f808b0efe 0x12dc09989cb12aa 0x15a44b487e291b7) (w 0xbe43bf88db0fca 0x1c843f587ab0116 0x197452284b712aa 0x4cc08e89cb0cca)) (q (w 0x1302023c0470256 0x12744b4c4c3070e 0x193a023c047148b 0x236c1de8a5385d6) (w 0x130c02387e50806 0x272c25b895500f6 0x295e24e887d0266 0xd5452cc42b0c91)))) (q (q (q (w 0x44a2c6c3f90b1a 0x10642e78a411106 0xef446e80d50c92 0x6c4fc840306a6) (w 0x1d7c449808b00f6 0x554095858d14ae 0x130c260887d0266 0x1d544e5849d118a)) (q (w 0x25dc0f44883808e 0x295e2d586130a8a 0x18644bb81cd0481 0x27443cb4a5b8686) (w 0x106452b8a5b057e 0xd4c1da87f70912 0x100c2be82231256 0x130433285670fe6))) (q (q (w 0x6cc3f7875f0986 0x1f743fc87810dc2 0xea421184888acf 0x24ae1fc856906aa) (w 0x224c045807b0acd 0x24ac44180631396 0x130c260887d0266 0x236a2b3c755008e)) (q (w 0x1fac3d587e505f2 0x24ac2b384b70e42 0x130443e81330256 0x287444180470986) (w 0x11dc5044047808e 0x541aa817f0302 0x108c20c849d0936 0x27e41b284c3098a))))) (q (q (q (q (w 0xf741eb8087011a 0x11c2bd856d0102 0xd92023c9cb0eaa 0x1d5a2b3c4850906) (w 0x13041e883650846 0x11c0ac85670986 0x1f8c25b87f086cb 0x1b8425b86de8acf)) (q (w 0x296c0ce88c89107 0x1f8c2b88a570fc2 0x3943ca8a3b12c6 0x25543ad87eb01ee) (w 0x27e406b86650cc2 0x27443f748db8446 0x1fe407b81b30f2e 0x236c25b88d900d6))) (q (q (w 0x6ce44186650446 0x236e3bf84b70f01 0x258e3f984b70fc9 0x6ce4b182030365) (w 0x174c30988fb0685 0x286c50c8a410b6a 0x1d6c47dc0f701ca 0x1d7c47d4a3b92aa)) (q (w 0x56c51d84b711b2 0x106402381590266 0xe1c21183551396 0x1d541b284c30982) (w 0x39446c875a91f7 0x173c32449e193c2 0x23ec46d81b31477 0xed452084890832)))) (q (q (q (w 0x272c1a983fb077a 0xe1c49583e30256 0xd944f084c30982 0x11c0ac815b0266) (w 0x23943cb41b38eaa 0x1eb43f787f501ee 0x199433084b711b2 0x263c3ca48e581ae)) (q (w 0x1fa438087e701ee 0x25543ee87ab0fd6 0x236c2d9864911ca 0x15c42ba85430a7e) (w 0x108c21584890752 0x27840d9835508e2 0x198426184c1070e 0x564099815b1396))) (q (q (w 0x6ce3aa8365008e 0x6743f085711349 0x3dc3ca82490512 0x19844aa87ab0fce) (w 0x4cc08e89cb0cca 0x11c0ad80d702b2 0x131247dc20306ca 0x14141c6892b8712)) (q (w 0xa42b8835509b2 0x2364472875f004e 0x5640ad88fb096e 0x126c24c8755008e) (w 0x29342db48e58366 0x23ee07b82f91432 0x1d7c39187f90f5a 0x197432b84b711b2)))))) (q (q (q (q (q (w 0x1d54095815b1396 0x6cc241849d0926 0x1d7e472804702b2 0x1eac39088fb0fd5) (w 0x23943af89550eb6 0x4cc4e5865d0cae 0x124c1b2815b0256 0x5640d98483093a)) (q (w 0x280c3d6475b808e 0x195c25b87230ff2 0x280c3f5475f8cba 0x159c3af87ab0e42) (w 0x236c2b7857512c6 0x6cc249849d0eb6 0x11c0ac812b06ca 0x11e32e86570eaa))) (q (q (w 0x15b4441821f11b5 0x1dfa0d9c04f13f6 0x27ec2b686df043e 0xce019835486cb) (w 0x287c3aac0c50209 0xe0c1b9475b8922 0x2396208844e8ebf 0x23ee252839f091d)) (q (w 0x12344c7c42f0b65 0xbc445049a5881a 0x197c32983329397 0x280e24e864c93c3) (w 0x293630b81d10c35 0x1b5a4cac99508a9 0x60a52bc77700ce 0x946132859f04a2)))) (q (q (q (w 0x99632e865b0879 0x4d22cfc9e50921 0x94c14a49e5818e 0x296e1fd84c284a7) (w 0x16ca52ec5e90ccd 0x47c1734a5f89a6 0x298e234844e94c3 0x1234244804d0751)) (q (w 0x259e336896694cb 0x299e13785af0bc5 0x1592534c6710665 0x19cc33345658782) (w 0x18942a4853494d7 0x29be239835494db 0x11c44544a7188f2 0x28f61fc8a3c9153))) (q (q (w 0x29ce36581610ddd 0x2d4058801b0071 0x29de1b6845494eb 0x10fa53cc12b02b1) (w 0x37c21f4a7b81ae 0x29fe0e0895a94fb 0x10fa540c30b067d 0xb0414c4a8386b6)) (q (w 0x1a8c1a64a85834e 0x2a1e31386668d47 0x20ba544c3250eed 0x1e0c3c38a8b8a12) (w 0x2a3e043815c951b 0x2a32548c5950c2d 0xd6c1e34a8d8992 0x2a5602481589527))))) (q (q (q (q (w 0x2a5e2258029089d 0xd0a4d0c45d1341 0x23043264a99853a 0x2a7638b8a689537) (w 0x112a54fc4570981 0x1612550ca9706ea 0x11a431c4aa38a0e 0x2a9e23484be954b)) (q (w 0xa54554c02712b5 0x36c21f4aab8526 0xa540c68aa8955b 0xee42444aa98526) (w 0xef425f4aaf8782 0x115c21d4ab18782 0x2a4654884be9567 0xa5255ac2bb0525))) (q (q (w 0x9542da4ab7818a 0x145430b4ab98ba6 0x2af621386169577 0x28ea55fc31d0ef1) (w 0x2b06335878d1182 0x148a515c39f1455 0x28ac1aa4ac3838e 0x2b1e2578a3a958b)) (q (w 0x179a350c6a10699 0x2b262d985bb04de 0x181a417c35b105d 0x2b2e28485eb0cde) (w 0xf22566c4691541 0x1a41e54acf80d2 0x18e4214848895a3 0x17442d985690a86)))) (q (q (q (w 0xd6c2744ad3958a 0x2b5e21584c095ab 0x161256ccac5085e 0x150c2444adb8aa2) (w 0x2b1421485b315bb 0x14244174ac595b2 0x1dfc55087870f02 0x1e2c3c185730ad2)) (q (w 0x2b642d984c915a6 0x5b44dc482f958a 0x1cce5448732958b 0x1754544c4ab0c91) (w 0x1a2610c868895a7 0x2b6626184290989 0x192256fc499108d 0xdb42254ae19182))) (q (q (w 0x20be2b8882e95c7 0x56a572c66b0ccd 0xf2a573c157008a 0x2acc4a94ae986ae) (w 0x236c1aa835b0bee 0x1014208840d0f02 0x15cc3bf8783105e 0x2b04337878a905f)) (q (w 0x2b0615f861a9567 0x97226ac18109a9 0x5ec0d8425d82fe 0x13660c084d88363) (w 0x7aa0f4c17d03d1 0x5ec0da41eb82fa 0x97e0bf825e836b 0x96212dc17f04b5))))))))) (q (q (q (q (q (q (q (q (w 0x5fc43b425982fe 0x27ee19489fa90ef 0x286a4f8c08713e1 0x10bc5174a1b8302) (w 0x2afe1918abe945f 0x21aa2e5c4e10b95 0xd1c1cc486b8c4e 0x144e26e85128733)) (q (w 0x101a2e6c4e10b99 0x5cc0d144078692 0xd861a283608347 0x1332267c179099d) (w 0x5e426844cd82f2 0x2bae15e878e89a3 0x2a121b2c32906c9 0x19bc4364a8581d6))) (q (q (w 0x219618a886490db 0x93a50cc17f1431 0xce4498424f82ee 0x10e62fa84389263) (w 0x25aa4d7c5ed135d 0x12b4260496b8c4e 0x946270825095db 0xa22270c93f10c1)) (q (w 0x5d40ed4861863a 0x2bbe192828483b7 0x29822c6c4bd0b19 0x17ec53e4a618642) (w 0x2b4625d8ad094fb 0x28c2578c5fb0ccd 0x19f40034a318312 0x19fe33f80068cfb)))) (q (q (q (w 0x60a003c679000d 0x1a1c0c146798d0a 0x1a1e34581828d0b 0xd320c1c68d0305) (w 0x1b1c317434d8d3e 0x18be364862e8d17 0x1a42346c6c30d61 0x1b1400346918d86)) (q (w 0x1a163628684800f 0x1aca1a6c6c50699 0x1af4343469f8d7a 0x1a0e35786828d0f) (w 0x1a8233ec6af0cf9 0x1a6c33f46a18d5e 0x5ee0bd80148cff 0x520c4c1890029))) (q (q (w 0x5f400a41818302 0x5fe0bf801482fb 0x520c3c1870029 0x1d8c00a469b8e62) (w 0x1ac63b780148d5f 0x52359c76b0029 0x1dcc00a46bd8e2a 0x1b163b380148d87)) (q (w 0x64200ac6d30029 0x440c8400d801a 0x4e00981908023 0x13320c8c34b099d) (w 0xd2c26844cd8696 0x64626d8190899f 0x133a266c4db0999 0x109c53344cf89b6))))) (q (q (q (q (w 0x165e1de859689a3 0x210a363c66d10c9 0xce449c46c98bde 0x1c5618f896a8da7) (w 0x1632128c17704a1 0x12e453e458d87fa 0x1d8e13c8a308e63 0x1d9e22d84590d41)) (q (w 0x20ba3b5c6b5099d 0xafc3bb476f8ae2 0x21da3b9c31d0ef6 0xcac304482f8516) (w 0x21962c3863b1087 0x10ac49cc3d1097d 0x12642d9848914ca 0x1dbc26a8355081a))) (q (q (w 0x44006817e92d7 0xfe41f6857c9463 0xcfc3bd4a678986 0x31441f4a7d90c6) (w 0xbcc4504af38016 0x2bde1d0848e95eb 0x25ac24d876f14cd 0xfe4559878692d7)) (q (w 0x2afc3bb4a67877a 0x263e212898e9567 0x2be62da84270b75 0x1e1a577c0df15dd) (w 0xf145324afb8ad6 0x2bf63b783550932 0x1dfa57fc2b10665 0x25ac57e8b018aee)))) (q (q (q (w 0x2c0e0ff856295fb 0x2a265448b058c9a 0x2bf61aa840d15f9 0x1d7c012802902b5) (w 0x2c2642a8666960f 0x522585c5d11575 0x2c3609481590082 0x2b3a587c3070681)) (q (w 0x9dc0694acf87d2 0x55c0a4814d0176 0x2c4e0d782989623 0x1dec3bb82bf01ee) (w 0x1de4431874d063a 0x11ec5888129024e 0x64433f86b6962b 0x2c662588a5a962f))) (q (q (w 0x1d3258dc2ff0c7d 0x2c760088013001a 0x2c7e12b80f10529 0x2c54120818d0625) (w 0xfec1dd83bf07f2 0x2c560fb893f06a6 0x2122590c4f50525 0xaf458948498486)) (q (w 0x4cc520874d01ce 0x105c2478ab3127e 0x2c4e24d84890822 0x29f44a98b150685) (w 0xef45898a3b057e 0x130c24d8ab3076a 0x126c4b588630ef6 0x2ace316866694fb)))))) (q (q (q (q (q (w 0x29f43b787850ef2 0x1224208885515fa 0x215657e849b076a 0x2bf4589c49b0985) (w 0xa4a42ac855162b 0xbac4c64b238382 0x864283833d0c32 0xfa42a485890b0a)) (q (w 0x15dc2b5877f0f0e 0x199c2fd8777057e 0x189424d8a5b0daa 0x27ec510498d8f0a) (w 0xf8c1fd83f90f0e 0x1dec589878d0f0a 0x12224c6c78d131a 0x2a9c2088b13876a))) (q (q (w 0xef42614b258936 0x2634594ca3b164f 0x29f442a8b250f02 0x2bf44b5876f0936) (w 0x21562bb88da8edf 0x3e44c6c37108a9 0xe6c49e81310e9a 0x10442cf84890742)) (q (w 0x2bf43b7849b10aa 0x11c4585476f92d6 0x2bf45338b1490ab 0x132c2d1476f8ede) (w 0x1dec38b863c92d7 0x299e17583408e2f 0x25e43c24a7d8432 0x1de4431877295fb)))) (q (q (q (w 0x2c2e2a385848ee7 0x2c5622e80db0879 0x168a595c2ff0c79 0x26ec30545a38b7a) (w 0xf642254b2d8666 0xf4424443d98912 0x2cc647a84c0965f 0x2b2c599c5710f05)) (q (w 0x1e1c2df83d114ca 0x1ec0ad4b358912 0x2b7c07b8403166f 0x231409885630e9a) (w 0x2cd43c6893f0c92 0x115c3b787890986 0x1ddc244804d0856 0x1234431877b157e))) (q (q (w 0x23d41aa8b310846 0x2cd62df8aca95bf 0x2a8256fcadf0f15 0x2a4c3bf4b398812) (w 0x1e0c26183e307ea 0x1e0424483950ad6 0x2b7c26084610846 0x199a549c8f506aa)) (q (w 0x1d3256fc7850c52 0x1342278a970182 0xcda59dc489091a 0x15a45324b3d853a) (w 0x1e242f48946967f 0x2d063158666928f 0x1e2c54985e90ef2 0x18ea549c76f0f12))))) (q (q (q (q (w 0x3dc0ad4b438a92 0x12244bd88da968b 0x2a4c26084610846 0x22da4bdc8f506aa) (w 0xd0a549c5530aa2 0x226e14e86031136 0xd0c19f81f70481 0x181c44d860c968f)) (q (w 0x18ec175833e9137 0x4cc098874c9693 0x25ec2388b308e9b 0x163c55e497b86aa) (w 0x2c1658286489663 0x17643244b4b8bb2 0x10141ca8488969b 0x2d462de861a969f))) (q (q (w 0x193a579c0cb15e5 0x43c0a44b5384f2 0x2f40694b5582ae 0xd5c22a4b57829a) (w 0x7dc0e5824096b3 0x23ac15e833f0686 0x2d76012845496b7 0x29625afc0e9089d)) (q (w 0x2d864ec8a598852 0x114a5b1c23d0681 0xadc14a4b6581d2 0x2da62698ac896cf) (w 0x2dae2ea840b0b65 0x16d25b6c0ef08a5 0x2dc612a8b6f8bae 0xf2c1e3803d0731)))) (q (q (q (w 0x263607e898c96e7 0xebe1d983af0a69 0x1ae21d9c4111675 0x7d40f44b3b8d02) (w 0x2dde2df897896eb 0x2aa62f388671551 0xd525bcc37108a5 0x32420c4b7b86d6)) (q (w 0xe7c5158b7d891e 0xa525bfc3530936 0x28f42614b81818e 0x2e1622b860c9707) (w 0x24ec08d4b878562 0x1de249dc33f0232 0x1e345848b898c4e 0x2b6e1f28ada9613))) (q (q (w 0x2e2e5c184610981 0x12fc1fe83f912f5 0xd5c1b48a8c971b 0x1e2c2088ac90896) (w 0x10142d34a8d86a2 0x1e2c4a3878c8b4f 0x13141c08824928f 0x15a45464b8f88ce)) (q (w 0x2b24225836909aa 0x1dbc1a884670822 0x27624a3cb09128e 0x25ec546c3bd06a6) (w 0x251c24e89690986 0x3241d4848e9613 0x2e465328419001e 0x2e4e2de82eb1405))))))) (q (q (q (q (q (q (w 0x251a5cac29d0c19 0x251e584876f148a 0x46408d80bb01a9 0x26ee4dd83329613) (w 0xd525cbc11d05c9 0xd0a5ccc4a70946 0x3e45bc4b9b847a 0x2e7e2f88666973b)) (q (w 0xe144184ba18f06 0x1e242b88ba09747 0x2dcc353869c9743 0x2e96167893a96e7) (w 0x9725d3c2bf0679 0x2ea614d829904d6 0x2ba25d5c0f7035e 0x2ba60ae845300c6))) (q (q (w 0x118e236846306a9 0x2de25d6c04b03d1 0x11d41aa4baf81fa 0xb3c1a1447588fa) (w 0x2ece21788309763 0x20b621483bb1059 0x2ed61a8851b1061 0x12225dbc5171061)) (q (w 0x4b42464b7d96fa 0x70c14681b09773 0x6c62298505004e 0x2eee2ed82b90c31) (w 0x6c61b481b10c3d 0xd445dec3891061 0xd4c5518830977f 0x12fc1f18bbf12f6)))) (q (q (q (w 0x2e843c28549128e 0x2a8e5c687870f1a 0x2edc3c18b9f0f11 0x2a8c24c849b12f6) (w 0x12742604aa3928e 0x1e32551caa3171b 0x1e245518623171a 0x17cc5bf8ade9547)) (q (w 0x2a8c45484690f02 0x186a551c789128e 0x17922eec5dd0572 0xc3c3274adf84f2) (w 0xb0c30f4b9f8ab6 0xd441a9897a9743 0xed41db8aa6976f 0x148c0c685e49783))) (q (q (w 0x1e042fb8b329787 0x2f1620b85ba9667 0x118a5e3c1ff0c99 0x118c5638411155e) (w 0x1dbc23b892a958f 0x1c5a495c9471546 0x1e0c2fc8777057e 0x1e341d98571093e)) (q (w 0x11dc30f86170b7a 0x1e3457e8b330ede 0x11dc49586170b7a 0x199c4a38aa30ede) (w 0x1c5e24f84c08767 0xece3c68b890765 0x1e1a495c3e30989 0x1dbc23b83b3114a))))) (q (q (q (q (w 0x13021d9c9471546 0x1dbc23b83b30926 0x12fa1d9c9471546 0x185c1c48afd893a) (w 0x2a8c3b784770b9e 0x2df21d9c3b3128e 0x148a4a3c8470846 0x108c4234aa3839a)) (q (w 0x2e261cd8b7c9667 0x2f261a885d90c71 0xd525e5c55b0c95 0x2d341aa4b4b9696) (w 0x15644ec4b4d9182 0x10a45994bcd86aa 0x23fe2df88fe9667 0x2c721a6c34d0d49))) (q (q (w 0x1a02352c309060a 0x2c2a112c225044e 0xafc19f422787c6 0xede1db8a34979f) (w 0x2f4620a80f5089d 0x113a5e9c5d10b65 0x9b412c4bd5882a 0x2f66051803697af)) (q (w 0x2ee25edc40f0919 0x30453b4bb9882e 0xef45814a778192 0x14ea581c64d0c92) (w 0x11945b24bdd8322 0x2f7e429866696cb 0x2f861b184150895 0x2e225f1c0f102ad)))) (q (q (q (w 0x126c5be4be58936 0x112a5f3c8a908d2 0x2f325f4c41106c6 0x1a9419f4bcd9182) (w 0x2fb62ed861a97d7 0xd525f7c5db0c99 0x11dc4604bf1885e 0x19325f9c4c50986)) (q (w 0x108c5324bf58bae 0x15742ab835517ef 0x2fee24d8b8297f3 0x1e1c3c588a908e2) (w 0x2d825fec66b0cd2 0x2fe624e876f17f2 0x1e345ffc49d0985 0x2df2600c3b317fa))) (q (q (w 0x22a42348471076a 0x2fe433787869807 0xe1c3b78c030f16 0x2ff43c6849d1802) (w 0x15b43c34bf98766 0x2e22600c66b17fb 0x11a4238849d0ede 0x30043c684771152)) (q (w 0x22a25c4cbf90766 0x19bc5fe4c0187da 0xecc5fc8b890f16 0x28f25fcc4c51713) (w 0x1e3433587871452 0xece5fc8b890766 0xeca5fcc2cd0c3d 0x27ba1d9cb89171a)))))) (q (q (q (q (q (w 0x7ec3254b89893a 0xcfc2178ade97fb 0x10ac2f24c038c36 0x1862602c6190bcb) (w 0x39c0ad4c0784f2 0x302e26985b49813 0x30362e485c71525 0x114a5a8cb510c79)) (q (w 0x189c3c74c0f86de 0x304e23584529823 0x104c22a83db0921 0x305615887a287b7) (w 0x2a4a60bc2b10d8d 0xcd260cc50f0a22 0x189433b4c1b8452 0x307603a82068cef))) (q (q (w 0xcca60fc2210669 0x1d4217dc2ab05f6 0x308600680130022 0x308e21584230b65) (w 0x2bd2612c5710f35 0x9b43264c27843e 0x251e1d189469853 0x1222513c429144d)) (q (w 0x1932615c48f0192 0xa41bb4c2d861a 0xfdc2614c2f8706 0x30ce16583429863) (w 0x2c3a61ac2c7067d 0xc0c19f4b0f846a 0xc1c1818c20986f 0x53405e814e9873)))) (q (q (q (w 0x74c1c88a749877 0x7f402f41d3816a 0x1e7202fc1490296 0xfa436b43918ae2) (w 0xbe433b4c3d8f3e 0xb1c1658c20987f 0x310e0f085369883 0x18e25d9cbb30c2d)) (q (w 0x162a5e1c8311786 0x10a42464c458452 0x31260f0853a988f 0xd524c5c1e11315) (w 0xa841994c47988e 0xbc433286571897 0x313e061817e989b 0x16ec2d9826f04b1))) (q (q (w 0x314e079891e98a3 0x113c62ac38306e9 0x31662098c5788aa 0x16ea62dc4110b75) (w 0x317620885b304de 0x104462e82590b75 0x311e2cf8c4698bf 0xa62630c22915e9)) (q (w 0x265c1994c63835a 0x3132632c6650cae 0x5bc4e54c4d82da 0x319e0b889f49397) (w 0x2d12634c3950a75 0x195c19a4c6b811a 0xad412e4c6d8cca 0x1bd2637c29b0532))))) (q (q (q (q (w 0x1c8a638c70301e6 0x4cc0ac4c738952 0x31de1b4835498eb 0x6340e1825d0529) (w 0x261a63ccba912b6 0x22820cfc19f032e 0x88c36c4c7b8442 0xd141a6836098fb)) (q (w 0xd8610c8204869b 0x2b7a63fc06b0411 0x7841714c818c8a 0x113c0128c549907) (w 0x8c5d44c5588aa 0xda46234c8598f2 0x81a643c455089e 0x10642484c898442))) (q (q (w 0x4ac254848e9917 0x3dc0788892991b 0x1064212848e991f 0x2400781049923) (w 0x3256647815c9927 0x14e264bc6571141 0x9244d74c99872a 0x326e22e8aca935f)) (q (w 0xa6414980f7189d 0x62c0e08998993b 0xa4c07b895b031a 0x90c1714999852a) (w 0x91417a82e2993f 0x12b43ab4ca1863a 0x1312652c4c51947 0x132c29b4ca78eae)))) (q (q (q (w 0x32ae6008bf29953 0x2582656c16f1371 0x130a657c6610cae 0x32ce2608cb19802) (w 0x25ae32e866112d5 0x56265ac38306ed 0x195c41e4cb78252 0x132c2d2483d8cca)) (q (w 0x15645eb864a9973 0xe3443b86189977 0x16cc0658cbb06aa 0x32ee61185cf0b6a) (w 0x32ec65ec8770c35 0x173c2da85b30196 0x19cc1f48c449977 0x2b461f48ad0988b))) (q (q (w 0x32fe3d586d90e6e 0x330603580750d9d 0x330439e80670dbd 0x330e23488d29983) (w 0x123a662c35b0795 0xfa42c54cc78936 0xc9c19187349993 0x37c2fd843c9997)) (q (w 0x333e1cf8cc6999b 0x334623b8a270985 0x1eac39e811f0e41 0x1d1408f872899a7) (w 0x63c0f44cd58f6a 0x123c2a2804b04b2 0x12f4454884b077a 0x308c2da85b30196)))))))) (q (q (q (q (q (q (q (w 0x2072668ccd10aea 0x10442d94cd78ce6 0x20241ad83cc99b3 0x120425f4cdb8fca) (w 0x32c6688cbc99bb 0x1ac265ec5b50b66 0x32668c011001a 0x334266fc22d0456)) (q (w 0x28c2670c22d0456 0x7aa671c22d0456 0xc845754ce583ea 0x344584ce7864a) (w 0x33ae0098ce98022 0x22c2676cc21063a 0x21444e8cef863a 0x80c0ab815901ca))) (q (q (w 0x33ce045815a99e3 0x33bc3a84cf581ca 0x33c467a813319df 0x229e453873499e3) (w 0x33c467bc131120d 0x339e15e8ce7114e 0x2afc575831f0eed 0x15e40da4aeb857a)) (q (w 0x339c57541b5842e 0x339e2bd8a6495d7 0x33c619283210f1d 0x229a399cccb0e65) (w 0x4434d4ccb99e2 0x1cda67cc013001a 0x22ba67dcaeb11d2 0x19645124cfd8026)))) (q (q (q (w 0x4467e4cff8cc6 0x2be44334cfd801a 0xc6c3d34d018b6a 0x33ee57588e919f6) (w 0xa6a681c08b115d 0x2146814d05818e 0x55c0ad80c91a07 0x34261ad84ee9a0f)) (q (w 0x56c4d5808f12b5 0x213642687a69a17 0x343614d80c717c5 0x343e3e1835b0f81) (w 0x12442cf808f0751 0x27a64f485e29a23 0x34125e3cbc70c91 0x33d40ad88af042a))) (q (q (w 0x39c18f877b15ce 0x2bac3d3831d0f22 0x1e44073815719f6 0x33ec57587a7063a) (w 0x344e0ab8cfa95d7 0x57267fc5bf19fd 0x22740ac4d158116 0x344c07380e501c2)) (q (w 0x2bac18b831919f6 0x7240e182169a27 0x17864f485e09a2f 0x22c24f4ccf519f5) (w 0x27a468cc1330262 0x33ec6898aeb062a 0x33ee4c68c5493d3 0x27a657589e910c5))))) (q (q (q (q (w 0x2bae07d81311225 0x2132689ca1b0b69 0x4cc575484d90c6 0x346e2bc8c5695d7) (w 0x55a68ec41318a9 0x348607d8d1f95d6 0xb5c0d5826b0535 0x7aa691c9e9109a)) (q (w 0x213404582170aea 0x62c15d81c90386 0x104467d4d258012 0x2c63789ab02b6) (w 0x3ec6908d251a46 0x31bc011815a98df 0x16ca637cd2101f6 0x104467dc44f0c26))) (q (q (w 0x21340d58ba91436 0x34840058c6f057e 0xc743c84c6f81f6 0x33ba427c84f0f4e) (w 0x56c693c08b010a 0xc746104d2998de 0x3e46944ce999d2 0x8ac10b81e719de)) (q (w 0xb241668d2719d2 0x315a694cc6f109e 0x57406485790af6 0x3472695c0f30016) (w 0x3cc695808f0af2 0x3245314d1d9a52 0x9c0ad4d2982ae 0x34a2696c1b51a57)))) (q (q (q (w 0x6d2694cd2701e6 0x33a4677822b03ce 0x34a40ad80f3004e 0x213c16482cd1a3a) (w 0xc7c3c74ce998de 0x31bc6748abf0ee6 0x1e6c48887948ee7 0x1e7c36b85790af6)) (q (w 0x6d410c82330462 0x3e4677804b1a2e 0x19640ad815901e6 0x1ddc3b987a3109e) (w 0x33a618e8c6f063e 0x3cc0ab80c91a35 0x33a4045889d011e 0xc74637831f0eee))) (q (q (w 0x1a0435b8190913b 0x130c1df814e99d3 0x120c0ac4cef8962 0x21bc22580f31a4e) (w 0x13142018d1b8702 0x15bc04c84c112a6 0x22743c78abf0af6 0x105462b4d1d98de)) (q (w 0x19645c28d1c9a53 0x1ec4284829d0cc6 0x1ed43b987b90af2 0x31bc3c78abf0ade) (w 0x345c0da4773913a 0x3e4458804b036b 0x1fc0ad815901e6 0x2afc3b986d90462)))))) (q (q (q (q (q (w 0x31bc427889d0f1e 0x1fc04280148ee7 0x167c1d4489d8116 0x3e468a4b858922) (w 0x34760d5829a9a2b 0x34be16482cd0019 0x3ec03b807b1225 0x1bb42df86e89a63)) (q (w 0x34d622b860a9a67 0x34de2b4856b09a9 0x1e6a69cc5cf0c95 0x19642c54d3b8996) (w 0x34fe03586d69a7b 0xc408c89890225 0xf042b1498981ca 0x350e0e581129a83))) (q (q (w 0x35160ab80c51709 0x35126a3c4570989 0xb341a14d45801e 0x197c32c863a9a93) (w 0x15243a14d4b8a92 0x192c6a0864c9a9b 0x351a6a7c2751a83 0x2a5c07f4d4787c6)) (q (w 0x15c43a140ff889e 0x29261fd8a489aa3 0x2b0a6a9c8c10c9d 0x355630c861b071a) (w 0x355e1d3812f091d 0x356603c807d0d35 0x26f26adc2210bbd 0x4d25a9c55716a6)))) (q (q (q (w 0x15ac2924d5d809a 0x28f425f45258b32 0x358616686189abf 0x7126b1c5f109d1) (w 0xe3429341c58cd6 0x359e30a81d11acb 0x199a2e5c6bf0b95 0x189c3a54d6991a6)) (q (w 0x19ac5a14d6b8e6e 0x35b615f82929687 0x35be2b685770a45 0x1bea6b8c9e9022d) (w 0x1be26b9c7b908ba 0x1e926bac7a308ba 0xd0417586450c7a 0xb242de8c210456))) (q (q (w 0xe2430f8617059a 0x1304249865f0cb2 0x15e431c4d77898a 0xd5421786170b1e) (w 0x254c26284c11aee 0x1ddc18a879108ae 0x149a6bbc31d063e 0x346c66545278712)) (q (w 0x346c2bd84029a37 0x13041a182330462 0x1e5c3b98953098a 0x1ddc6658d771aea) (w 0xc7c18a84570f22 0x83c1a14d1b863a 0x3ec637815b0532 0xd0c146821698df))))) (q (q (q (q (w 0x1bd422e86c29aef 0x13044a988f49af3 0x35da6bdc45711eb 0x33fc3a341e783ce) (w 0xc2439f874b104a 0xad43a48cf908ba 0xd0c1a0829d057e 0xcfa6bbc74108ae)) (q (w 0x35fe15a8d7d8da6 0x1d146bb822b19f2 0x187a6bbc5790de2 0x4c6bc4d81857e) (w 0x35fc66f80110d2e 0x360e19f834303ee 0x22c07b81ab0059 0x361e0988be29b0b))) (q (q (w 0x440ad822b03cd 0x35e444941e7810a 0xad46c28d8703ce 0x35dc6378d811b06) (w 0xff41c483810716 0xc8422b84c51af6 0xaec1a14c6f9a36 0x31bc6bcc22d1aef)) (q (w 0x254c1aa4c6f9a36 0x2e842e8851f1af7 0x1f0422e87cb0c36 0xa4c07880fb04ba) (w 0x360e0c684570532 0xb0c3e0845d0f95 0x360e0d28d830ee6 0x36164578d0318e9)))) (q (q (q (w 0x3612686c0f11a19 0x3434681815b01ee 0x18c66287be9b0b 0xa343e1815b1a16) (w 0x13141f18d85035a 0x199422b87730f82 0x13041c48bf09a17 0x113a5f8c4c512a6)) (q (w 0x187a683c0fb1a0e 0x1f2c6c2c61b17e2 0x342c68387c108ba 0x31bc47486fd1b06) (w 0x31be68d831508ae 0x9bc2d780cb04b9 0x342e10c8cc89a0f 0x360e1a883530805))) (q (q (w 0x20c65d98831097e 0x3626098813302f5 0x85a6c5c26f0525 0x113a6c6c1a5045a) (w 0xe842454d8f8192 0x15ec39e4d918936 0x112c1c28aa09b27 0x365e1f481c49b2b)) (q (w 0x366611583090679 0xa6414980c304b9 0x36761f184be9b37 0xd4c25585630ca1) (w 0x1e0407d886e9b3f 0xe246c0878b08ba 0x2edc4a984c506aa 0x213449f86f708ae))))))) (q (q (q (q (q (q (w 0xc7c32c8d1b18de 0x346e1c5803698df 0xd0c49d822d0462 0x55c05e8d029b43) (w 0x213c073815b1ae2 0x13146d084c09b47 0x36864f48cf51b46 0xd546d1c38b0989)) (q (w 0x1ddc5db895311d6 0x196422b8da1109a 0x31bc18e831f062a 0x3ac6d180369b43) (w 0x33e413b8d710236 0xd0c116822b0462 0x31bc22b89e9067e 0xc541908739114e))) (q (q (w 0x33e2453cda1127e 0x2292637c3070606 0x16226b8c34f14e2 0xb3c19f4da18452) (w 0x4400986c49b47 0x34be16682c91a5e 0x369622583850c3d 0x30826d3c9e30b11)) (q (w 0x30826d4c23b046e 0x21f26d5c2350472 0x11843ab4dad893e 0x20ec2624daf8986) (w 0x36ce08f87149b63 0x36d651e8a490481 0x36de17c811f05c9 0x289a6dcc0750f29)))) (q (q (q (w 0x3943a84dbb88ce 0xc443274dbd81c2 0x165e0fd85969b7f 0x323a640c42f1901) (w 0xaf46204c8f81f6 0x35660408d589883 0x2bd26dec0e71b79 0x19ac5104af58cda)) (q (w 0x28c60098a309443 0x23fa650c6271941 0x19ac33b48ff8cd2 0x333625c8ccc8cef) (w 0x332a6e0c0e5166d 0x3f468e4d279a4e 0xbee33482fa9a3b 0x310a64ac6951929))) (q (q (w 0x19bc6ad4c438c5a 0x36962368da49ab7 0x2eaa6e1c62916ed 0x19cc6304bab8016) (w 0x322618c8c8898c3 0x26224d0c5fb1341 0x4c46a24989831a 0x339e2ba8ce69a8b)) (q (w 0x2972502c0091409 0x12ec5674dc58cd2 0x2c5625c8b14959f 0x2a4a6e3c66d0c79) (w 0x137460c4a9389be 0x137e26f8c0c9833 0x67a606c319040d 0x12e4556419f82e6))))) (q (q (q (q (w 0x372625b843a955b 0x2f9a6e5c4b71505 0xc6435d4be788e2 0x226e337889a9b9b) (w 0x252432c66910c9 0x41a049c0930012 0x2b6a04ac1030016 0x19bc6e141038cd6)) (q (w 0x2b6e3368c26820f 0x37124c4c00b1311 0x17b458a4c278c46 0x370e3398dcc962b) (w 0x2d72504caf91411 0x6ac5d44b5d8042 0x2400581349b8b 0x373e17f8dc69b9b))) (q (q (w 0x12545494dd18f76 0xc1438c87a511fe 0x15e4662879a892b 0xc7418f87770cca) (w 0x84c1a187730f2e 0xc7c3bb80631132 0x374e4278ccb063a 0x152410c8a670c75)) (q (w 0x1e8c2e787a51442 0x1e742da85bd1596 0x15d450d8a190f36 0x19642b7879f0af2) (w 0xc7c3bb88a70cbe 0x56c0ac80c1063a 0x299e6e98ccb109e 0x1e4c17583030929)))) (q (q (q (w 0x1e9224ac2610e9e 0x9d4305864b0b7e 0x144424a833f053a 0x229c33186590a1e) (w 0x12562a3831d109e 0x9c2ba8ce5042d 0x27a43b981051926 0x56406083430682)) (q (w 0x3396665884f02b6 0xb2430c85db0f49 0x12543ce87a31442 0x162453387a10aea) (w 0x141c115822d19da 0x1e7c67282190b16 0xc7c3bb8dd30ade 0x125632c831d109e))) (q (q (w 0x339411882331879 0x1ddc427857b0f2a 0x213e24a831d063e 0x1b5c1f4856f0f3d) (w 0x1254427889900fe 0xc7418f8ccb0eee 0x14941c684c4863b 0x15bc58e81ff0b32)) (q (w 0xd044bf82bb057e 0xf8c18e831f0686 0xafc306878a892b 0x14963318659053a) (w 0x213e15a83050679 0x24fa44cc8a91581 0xbe447f4a678ade 0x94e0788252987b)))))) (q (q (q (q (q (w 0x1254672c56f1099 0x3446688815c892b 0x374e15d82b51639 0x15bc0ad80f70e99) (w 0x1d3618e831f02b2 0x375612e800b12b5 0x203a6e4c35b1b91 0x33926ebc7eb06b6)) (q (w 0x33143c04ce58686 0x1e0c3bf8ce50ee6 0x18c2b5856f0ada 0x125418f86650e9a) (w 0x1d360108298892b 0x2f8a24ac49514cd 0x6b46aa477f824e 0x376606485ba99cb))) (q (q (w 0xd0a6edc01102f5 0x377e18e8ddd857e 0x8540d58d8902b9 0x34460638d109bc3) (w 0x34426f1cce50531 0x344668180850196 0x23a418e829b02b6 0xc546ef884d0aea)) (q (w 0x2134474831d1bc2 0x2a0c3e04de19bbe 0x1f0c6f080d701f6 0x23a442688cb0af2) (w 0xc7c33286631bbe 0x377e18e8315114e 0x3dc64e8d251a45 0x4cc09888af0356)))) (q (q (q (w 0x2134474831d062a 0x19943318a7a9a47 0x15e43e1835b114e 0xc5418f88cb109a) (w 0x854688829a9197 0xc7469188cb02ba 0xc54426857511d2 0x854691815c94f7)) (q (w 0x1f043b980fb0532 0x2134474831d14f6 0x29ee6ef884d862a 0x229c331865910e5) (w 0x2b9c04586b29a23 0x12c10b4d2382b6 0x2a0a692c08502b2 0x1abc541c6650cc6))) (q (q (w 0x35c07b8c8f12aa 0x5fa6f0c31d114e 0x378414d815b0116 0x15e418e8d0d1a4a) (w 0x2e541a14d258af6 0x1d143a487410a12 0x198c32c85791a4a 0x377c24a88a70642)) (q (w 0x34443a44b9594f6 0x1d0424a87451bbe 0xc8418e8b95035a 0x4a692ca7b1532) (w 0x1424411425384a6 0x2e045f14de1901e 0x21465b4de581e2 0x37a61a18a7a9bcf))))) (q (q (q (q (w 0x37a4146821502b5 0x856692831d172a 0xd4c2128403097d 0x39c0ab4b9586a2) (w 0x125468887869a4b 0xc7c6ef82150f16 0x37a633b87849a23 0x25ec4b484930ae2)) (q (w 0x27a43b982eb1482 0x34443c183430682 0x1e1c49f8a7b0cb2 0xc7c6ef8215092a) (w 0xd041848dd2892b 0xc7424a878d0686 0x2a6418f821514f6 0x2cec289421594f6))) (q (q (w 0x85410c8a20892b 0x25ec1f48b0092f7 0x1e1618f85710f0a 0x229c33189eb0c95) (w 0xcfc15f878b053a 0xc543bd8659063a 0x1b543c2878d063e 0x8540fb823503f6)) (q (w 0x1b5618f83150ef6 0x7046cd8a450edd 0xc7410a86a5060a 0xc7c18a877b067e) (w 0x1e1627f85b48d4b 0x1e3419f82eb1bd1 0xc543bd8dd30d4a 0x1a962b8831f063a)))) (q (q (q (w 0x6343c6c1c11b35 0x130c4b4876f1b6a 0x1b546e986a50926 0x1dec10a8659176e) (w 0x2bec18e831f062a 0x10c50246a5863e 0xc7445385248dab 0x149618f83150ef6)) (q (w 0x2fac19f826d1331 0x2c7461b86a5114f 0x85411b8dd30476 0x24fc18a877b063a) (w 0x30dc453497b863e 0x1492453c18d056a 0x149615f878b0a12 0x266610a82191a79))) (q (q (w 0x1dbc471846916f9 0x130c4b484c11096 0x242471c49d060a 0x2c444f8874d0082) (w 0x4ac53c88eb17c6 0x8e40e581c1093e 0x229c0fb8b1d0626 0x2edc292833f11c6)) (w 0xc7432c897b0f0e 0xc543bd893f042a 0xc7e18f86a50f06 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019736582),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(25,954875282531164297),(35,12953313375),(39,12885680192),(47,66498447057536491931697290),(73,927837191354318991),(74,963870386419859607),(127,65289927304997658451706002),(129,563012082808250445),(131,4612231017211802509404),(158,121508115734677),(161,121508719665298),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(200,194621209362531),(207,2089335797133173826439968242941962),(209,10847144912192706764806),(216,616564265785070719723181252782),(217,7896071250343319298097),(218,55919534564749182701256838),(219,616559426170573551440482762800),(226,563012083009781840),(233,8597119583838369095820),(237,2170465435547780508135207559380998),(241,9298275992726473170974),(243,58337423115480986845175947),(244,95669055742090),(245,128654404575370),(266,11811676219),(274,123616834470152191827386402),(275,1067468019242770536),(295,282280554095039643588122443794),(296,37178785752499914044407826),(297,6789226072426199376019),(300,100067639189650),(301,133053122248883),(302,133052988022930),(303,133053122240658),(306,553991138517336086),(321,35667554709024130099240998),(328,828762947891413043),(381,4612230989720588820512),(398,12214329403),(399,11677458491),(422,247614002861602096447494873094),(432,797171222059499558),(434,783705505234690097),(456,127005807689782),(460,1486246156249423882),(462,36574175471427834958241839),(471,549497984988717133),(473,95663820357678),(475,121510599155912),(487,7969961829225159319755),(490,136903694032953),(492,990910679707435215),(493,7933032281490435760271),(495,9150449786876590481433),(503,116562259992721),(505,2515288693821595256373964144181282),(515,1522279351851835410),(540,35063091947850996377903154),(545,134704738697416),(561,136903762043084),(562,119311441690777),(567,2072730),(570,136903761952921),(586,2434149150677748454006948261855266),(614,194620672491619),(615,194621209395299),(616,136355885244595),(618,15705358563),(619,16242229475),(620,16242262243),(623,2535600817311215543840439949131810),(624,6420178565219142057998),(649,13282196222757367775272),(659,1117024664621293736),(682,3800308532600855978026),(690,1135037413930541228),(691,1053959974374162527),(710,139104395927761),(715,130307833077937),(719,14094540954),(721,9039454100151123853394),(723,7785075503138941591602),(741,15053101674829869383732),(742,13724936103172250435636),(750,1121515068766740661),(751,4722911480554212614192),(752,9150688575525389566132),(754,1135041812513890484),(791,15053101678128404447290),(796,9187577558973267247304),(826,14351864145614343323654),(827,563012083009683516),(828,14315123789751604543522),(829,9298028306845622304814),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,3318029),(834,14499591230488700059682),(835,14794739135668052885538),(836,941349637490352232),(837,14757953772949051621434),(838,3187043),(839,120960171851915),(840,3186983),(842,968374535870169230),(843,963869287847886934),(845,711649014735487006),(846,14315123807345938333762),(847,3285347),(848,14942313105852063088706),(849,15052993570294320398402),(851,3187019),(853,3187027),(855,1035908187906162790),(856,1089951383434608754),(857,1080944184179867760),(861,38689795484596856347287584),(862,702641815480746012),(864,8855139778499468304443),(865,1116972981198831736),(866,1053922586415644778),(867,562985691509096496),(868,544971292731129894),(873,869298644213702831),(874,515043509754858295831762706571),(890,684627416971264024),(906,4612167936026263920666),(907,1769629),(920,396364600662482975),(921,100067236364351),(934,828762947891355783),(936,819735405792378934),(938,7896156823134823178374),(939,14228791503),(941,73449696845934305800806534),(943,977398780709625990),(945,8966198589848968142992),(947,122408203798455938494070850),(949,222109000089699),(951,133604085973038),(953,118209916428351),(954,1135006073687965820),(959,100615985537171),(962,1099011915244781735),(966,8929052894624254140585),(1042,133605160050886),(1043,864786795631353905),(1044,64878166204483),(1045,64878166204451),(1046,14832836817),(1047,101716839293074),(1048,623997044361407792359121993872),(1049,2287612463763440263185),(1050,38688024583651682209234961),(1051,4353895526037841174575),(1052,38689795484596856347164689),(1053,14564384972),(1054,4464539943539661078553),(1055,8486326530506415587462),(1056,4722915988551550877758),(1057,316949224417054769037907042353),(1058,55617340012309531570528354),(1059,129207381934287),(1060,100615380738099),(1061,119311240405195),(1062,136352327262267),(1063,1139516820879220912),(1064,126458199482487),(1065,136354878636151),(1066,1121529914053157077),(1067,136351656632407),(1068,136353804632183),(1069,136354878374007),(1070,1121515066820534441),(1071,3947882487389555646478),(1072,4353697344013394558998),(1073,11677474879),(1074,2535603294400404433204096216662081),(1075,1135043461982617785),(1076,4169256927072885227558),(1077,563016481123033141),(1078,544997684566941737),(1079,118211527385238),(1080,544997684231585830),(1081,38690090871220856651710520),(1082,4612231016111619637304),(1083,101717040849042),(1084,4612113896130075885600),(1085,932356186828955793),(1086,1802394),(1087,1139547611231568050),(1088,4722659249833994616863),(1089,963883579619401744),(1090,1121502420356202632),(1091,13960290457),(1092,851266649557827642),(1093,16175005903),(1094,118208171548814),(1095,118208171557017),(1096,716157013415608374),(1097,963850593868234838),(1098,64683988425961073888247894),(1099,968361341327933576),(1100,1121530461325631671),(1101,58335135439958580807794768),(1102,788217355763310608),(1103,6752269523437428572296),(1104,4722659249834732945440),(1105,132504104665257),(1106,16175005897),(1108,16711885004),(1109,1139516819134120076),(1110,1134987379708313724),(1111,864771402066083904),(1112,80273610948666),(1113,1135011022027235484),(1114,1135013221318951068),(1115,2028448957264014187371642338213922),(1116,116562259992780),(1117,16980312271),(1118,14832771279),(1119,16980238489),(1120,16980353224),(1121,8486326528306385674374),(1122,139102986444973),(1123,139102114128026),(1124,6825826766117115576342),(1125,864774147422019643),(1126,3948031106177258872846),(1127,990910129616052427),(1128,1135024764445753439),(1129,117661569892447),(1130,601702334265841999153923293240),(1131,87421510361227),(1132,7895922621109584519247),(1133,963883581632667694),(1134,139102785274066),(1135,1135043459901522039),(1136,1139544860908986573),(1138,133605160050838),(1139,1117005969500332110),(1140,105563719983163),(1141,869295344068010120),(1142,106115489980589),(1143,139101174358189),(1144,9150548936445525671993),(1145,1040432131183337622),(1146,1769672),(1147,113810125045899),(1148,819739253143093302),(1149,139103993176218),(1150,136353804116026),(1151,563016481593065532),(1152,1117010365936230430),(1153,119309226680439),(1154,96217939001483),(1155,87421510426771),(1156,1139547611231617208),(1157,1139547611231355033),(1158,118761685434515),(1159,7084265876919165763648),(1160,38690090848697359345778705),(1161,824241204979908742),(1162,788217356300238987),(1163,932341340804694166),(1164,1117025761380720704),(1165,1116998272918937664),(1166,1139547611231699122),(1167,10671538323),(1168,136352327803005),(1169,1139547611097399480),(1170,1135022013384884302),(1171,1139547611231748312),(1172,136352327802993),(1173,1769553),(1174,132504104698029),(1175,139104395731117),(1176,8523265060698026549423),(1177,136902151168153),(1178,963865988372881454),(1179,954867036932235413),(1180,120960776265931),(1181,8154433764214355206280),(1182,927837191353917486),(1183,11678236735),(1184,10603716655),(1185,120960373612683),(1186,1134992872366907451),(1187,8929282598548698480847),(1188,1035913683047817277),(1189,1089956879381569597),(1190,1117005967889727583),(1191,1117010365936238687),(1192,4722659247634971361311),(1193,1769677),(1194,927821796849270862),(1195,8929278060856559296542),(1196,216198623187427342),(1197,1035923583082487942),(1198,133055269232743),(1199,1035914786183626779),(1200,38690238458686994794610744),(1201,1080981572138434655),(1202,35666521691354353029660697),(1203,4611978786491785805853),(1204,1802441),(1205,4280162597888548659282),(1206,1116994424628682904),(1207,38690090871222504845148185),(1208,36876480528639309231087642),(1209,4612235519711515525162),(1210,37783396483988588099002448),(1211,12953518253),(1212,38690238463189494776291420),(1214,1135011022362738844),(1215,12953493680),(1216,968389382498336903),(1217,38690238463185095320100893),(1218,3947882487389488463886),(1219,2028404384168011861222355525255174),(1220,6789163014883785252999),(1221,32342270848831749764554766),(1222,1040449725516931207),(1223,133605831188693),(1224,37783433413511580656222258),(1225,9150454358654328406168),(1226,118211594494102),(1227,1116976274834137143),(1228,508963937866735675),(1229,623994624701735413707848360092),(1230,1116988373153439787),(1231,35667111987164711735386134),(1232,4722911482202070376473),(1233,563009333425307708),(1234,133605831123098),(1235,3800308532600788828174),(1236,38690238463189493366611997),(1237,113810125013127),(1238,8744333220418295857212),(1239,309521584070567438007828676663),(1240,38690090632502035633012768),(1241,35667111987164711735410735),(1242,139104060407925),(1243,38688024583653332080656413),(1244,3505174140419945267229),(1245,626464155521374663467902369824),(1246,1139544862318485724),(1247,7084261359569871495198),(1248,36876591447815424003498039),(1249,1067423488014942256),(1250,11476918411),(1251,4169243409676597600270),(1252,139102315430088),(1253,4722659249284238778385),(1254,3800457151388492054542),(1255,1117027414004408500),(1256,3800308532600855977998),(1257,35667554709024130099240982),(1258,7121240445803803050014),(1259,139104060407989),(1260,9335169527061367455956),(1261,139100838338669),(1262,1103514963975757970),(1263,7121204400513036157064),(1264,553978492321464352),(1265,139102986403949),(1266,806231205188165770),(1267,6973445756352802979872),(1268,12416393279),(1269,9039481123398356762680),(1270,1769679),(1271,132505916866767),(1273,8006823787225169404044),(1274,4169392038360845123601),(1275,6825826766117115674646),(1276,1080970025589129360),(1277,1080959577744744497),(1278,38690090871215907775381529),(1279,1080943079768596527),(1280,4464621029226829250616),(1281,16980541628),(1282,515043509754858294182025461899),(1283,9150449853405299318936),(1284,9298276039463032750258),(1285,968389382498779286),(1286,968387733029568659),(1287,864749956622573611),(1288,7084252354570109820987),(1289,118211393167510),(1290,1090000867967975594),(1291,864795044317855900),(1292,106115087360146),(1293,1859759),(1294,1810632),(1295,133605092835482),(1296,563012083009585200),(1297,16616688732438838669006218255830958086),(1298,38690090871222506590363704),(1299,14832836808),(1300,1769685),(1301,15772303565),(1302,316949224417054773988259455001),(1303,136355885326525),(1304,98968060395688),(1305,14497259731),(1306,121510599164104),(1307,936862535503896711),(1308,118761685950614),(1309,1139547611231781084),(1310,16174973137),(1311,129206978396246),(1312,136353804820632),(1313,626470204061646434574234353836),(1314,2072777),(1315,10671513742),(1316,14228791441),(1317,14765686987),(1318,136905573990569),(1319,7896134285344537362527),(1320,117654858547286),(1321,139104060407869),(1322,106115490046121),(1323,6715398548333900587023),(1324,139104060383445),(1325,14765629585),(1326,4722915988552356184126),(1327,1099011915513651410),(1328,4501275802401184669725),(1329,136903627784342),(1330,1053963273178300620),(1331,16174530623),(1332,4464404833902378024992),(1333,4501537040869876047934),(1334,563012083009732682),(1335,119310703460505),(1336,14564294809),(1337,5756068777307792465944),(1338,62871522110316104501043340),(1339,1040449725315375251),(1340,10671595662),(1342,12952510513),(1343,1035925232752582790),(1344,139101174431901),(1345,3800425643785434161174),(1346,100616656593031),(1347,4722929497700561305659),(1348,76473561182725833756418252),(1349,544997684231815238),(1350,9335169527060293624013),(1351,932332544376094859),(1352,9187577559523492856024),(1353,2535581007851665260734022372622370),(1354,111611101790347),(1355,118761685926023),(1357,139104597115068),(1358,5111598070406463628974812142354464),(1359,1802329),(1360,8486475169637500305608),(1361,1080992019110232241),(1362,9187577558973267239112),(1363,136903963369680),(1364,623996742240588306150480822446),(1365,8486331036855090659496),(1366,4353827965996116467737),(1367,15906521293),(1368,15906570445),(1369,4722897966455855759419),(1370,869295345343209638),(1371,950360688727310483),(1372,1121529913046130869),(1373,1121530463808970968),(1374,1121523865061335251),(1375,11677458487),(1376,1121530462130938039),(1377,1080992019110232231),(1378,3505174140419945242649),(1379,1139547611231625431),(1380,9298276039463033012434),(1381,544999334170386520),(1382,9187514494833246453960),(1383,508950193568473105),(1384,508950193300037649),(1385,139104530301141),(1386,4353900032388126924879),(1387,16443474133),(1388,1745104),(1389,4611978784841914384401),(1390,129207851778258),(1391,1135041812513849533),(1392,139104597409992),(1393,1040450275608510671),(1394,4612235522460697215038),(1395,10671538315),(1396,534855082600846817326495563855),(1397,968374535870177414),(1398,14497259677),(1399,4353823445353052389407),(1400,4722915973707069898807),(1401,1035943925054292115),(1402,562985691509030944),(1403,120960037634187),(1404,133605831123122),(1406,16980312272),(1407,38690090632502035968426009),(1409,9335151511563212128465),(1410,9335151511563212128460),(1411,977398780709626015),(1412,65289816507438526236926088),(1413,1067423488015138896),(1414,990879339733221515),(1415,106114483200145),(1416,66498742214450520209424524),(1417,120960373629133),(1418,544983389170819097),(1419,282281160218219458583758716934),(1420,13758603409),(1421,38690238463185095320150045),(1422,810743601982406702),(1423,1094475876803010707),(1424,8597223194669492920498),(1425,828762948696940713),(1426,136905506873549),(1427,15906603213),(1428,1139547611231649997),(1429,38690238463189493366661149),(1430,42041297813759992265004813484311380000),(1431,120960373629135),(1432,9187564034979104710865),(1433,129207180632271),(1434,4612231017211802476632),(1435,87421241925767),(1436,8486475169637701632200),(1438,6825871803763126566944),(1439,1085488470569894092),(1440,4722897970853902270523),(1441,4612235521361185693756),(1442,100615985414279),(1443,8855306451275415355536),(1444,58337459774754462762958956),(1445,76473745650166570851860680),(1446,1139547610761756872),(1447,14764630091),(1448,616559428347356915480281186364),(1449,1139543212648267957),(1450,66498926681891257304948876),(1451,544757697290793402271456731276),(1452,118211594076231),(1453,72542670444344602361274512),(1454,118211594018951),(1455,972895731106177177),(1456,9335169527061367455961),(1457,132504104698001),(1458,968386083359547545),(1459,824258249557745814),(1460,76171477315286115515269330),(1461,1139544311555875029),(1462,972895730301067417),(1463,1139544311555596466),(1464,1139544311555612853),(1465,17614299417868618262716115117912145986),(1466,103915527168138),(1467,316950433490470860305430569052),(1468,1040450275608019079),(1469,968390481809039495),(1470,1089992070465749194),(1471,133056679297229),(1472,828762947153215635),(1473,16175038676),(1474,1053957775351300234),(1475,65588948625576935450746905),(1476,139104395919567),(1477,16175038679),(1478,2072792),(1479,16309215433),(1480,73148646153821141134328012),(1481,16979501117),(1482,8855410050012246818960),(1483,5719040136093387677746),(1484,14832697501),(1485,132504104665233),(1486,1040450275608092807),(1487,1139539913106366621),(1488,1121523865061089449),(1489,76171514204260216671379655),(1490,9187473962985214648456),(1491,1121502422705299632),(1492,1089971726278901906),(1493,1089998115698892935),(1494,95669055742107),(1495,1040450275608289415),(1496,136902151110809),(1497,9298280542513307295960),(1498,9298280542513911234761),(1500,133605428011155),(1501,1139547610493149365),(1502,76171514204260216671445193),(1503,9298280542512233455817),(1504,136903627743435),(1505,623997044361407791259610415304),(1506,133605830836371),(1507,139104597278893),(1508,9335174029561080512725),(1509,1139544861915447469),(1510,9335169527061300281544),(1511,136902151209143),(1512,1094493471136735379),(1513,1121529913046376658),(1514,1094493471136465043),(1515,103916064104594),(1516,7379494858986439647366),(1517,120960574505107),(1518,106994436554917855330123818),(1519,74961887282221612415041598),(1520,8966090515553747280019),(1521,100615985512595),(1522,1089988771796607181),(1523,136905439781066),(1524,1094493471136932041),(1526,1139547609419415733),(1527,1139547609687883957),(1528,16443580632),(1529,16980582608),(1530,1139544311153000629),(1531,8634067137725399154892),(1532,1121523865061171369),(1533,16174973133),(1534,1139544858761240749),(1535,2072784),(1536,136903761993935),(1537,76171514204262965718819000),(1538,76171514204269013099806900),(1539,1121523863249158325),(1540,100615985504398),(1541,1099011915513651378),(1542,292760367212609550),(1543,972895730904776839),(1544,100063947743286),(1545,118210788794518),(1546,9150404751430072582169),(1547,4612230989720387452953),(1548,2535600816102142132265419658395682),(1549,38689795484596856615600145),(1550,2914864813214439653407),(1551,38689795484596856615723040),(1552,819754099772031030),(1553,133605831155925),(1554,129204830912566),(1555,563016481593081918),(1556,1139544860908757171),(1557,14765605011),(1558,1139544860908757149),(1559,1035947225669755031),(1560,14765645969),(1561,106114684625049),(1562,106115490029721),(1563,106115221594269),(1564,7121294492848293650486),(1565,990895282651816076),(1566,4612231017210392829981),(1567,38690238422652148917952541),(1568,869296444452053046),(1569,486447590205251631),(1570,508963937799643153),(1571,119311106113690),(1572,4501487493026295537711),(1573,38688024583653881769361433),(1574,3505174140419878133785),(1575,98416425255046),(1576,1094498968359321746),(1577,14429708435),(1578,8486470663288824971407),(1579,8486470663288824971398),(1580,8486470661086043594886),(1581,133605831139506),(1582,133605831139509),(1583,1094498968694866066),(1584,4612194960923368357905),(1585,1040432681274695830),(1586,74959009054183119290556448),(1587,4169392038360845066257),(1588,914297801746956330),(1589,113811735699591),(1590,427877702755024928),(1591,7121294485151041167390),(1592,48060409819999336426815512),(1593,1139532216121606172),(1594,10671472779),(1595,1040449725651321031),(1596,73148498413213370851410054),(1597,38689795484595757036986400),(1598,648580472641036335),(1599,2914864813214439620625),(1600,134706416558269),(1601,36876185380734129878220847),(1602,73148498413213370851410063),(1603,1040449725516693654),(1604,508942495175229454),(1605,8929188018557470064786),(1606,139101778206877),(1607,824246153117778006),(1608,8929188018007714250898),(1609,963870386017198219),(1610,6752224487990373728342),(1611,3505174140969902538784),(1612,914297801814138922),(1613,4464634545523806363673),(1614,828762947891486858),(1615,6604483851631446155306),(1616,562982392705753130),(1617,121510062317725),(1618,121510532079773),(1619,14497251535),(1620,4501523527323087593514),(1621,139104932798671),(1622,3505174140419945242641),(1623,4612231017210594394168),(1624,136903963386063),(1625,16711909583),(1626,1035947225669755014),(1627,87421711663243),(1628,36876591452328371157786674),(1629,9335174031210683580598),(1630,9187577560622870315190),(1631,7600770206281880879162),(1632,927828394320977935),(1633,1121515618052587615),(1634,3800452665383265624078),(1635,13758972058),(1636,4722875446807444717585),(1637,12215107647),(1638,396364601467789343),(1639,15772262554),(1640,8929034874177625145458),(1641,927828395126538267),(1642,1080950782457413659),(1643,1135039056150757441),(1644,134156727894231),(1645,594280739692173386338611576846),(1646,118761417474251),(1647,869293696008708231),(1648,73147133340642768407642226),(1649,7121253958802984001682),(1650,75264635363083714307678375),(1651,120960373588143),(1652,282281160255261575416230772770),(1653,98967590600762),(1654,819754099772031039),(1655,112712559599764),(1656,12214329375),(1657,96217938968711),(1658,96217938993287),(1659,10671562899),(1660,810742502202261534),(1661,75264598406562216347639958),(1662,864790096045736000),(1663,37783396492999085888364600),(1664,9298276039463032791218),(1665,7084337941660231131200),(1666,824250001677009043),(1667,16443400371),(1668,4353895526038982221862),(1669,6530723924974871633937),(1670,100616455315603),(1671,8486466149785069477952),(1673,134156727500975),(1674,968370137823658119),(1675,833262149740863630),(1676,87421577379898),(1677,941344690761965702),(1678,968374537145409671),(1679,968374535870136454),(1680,118209782210694),(1681,8855225372736616546416),(1682,100615985512601),(1683,819751349247926335),(1684,73450730012249808406995078),(1685,91819892392071),(1686,450663373493067593852149555342),(1687,9187532497135450030186),(1688,7932924197847889485967),(1689,9298248963432396005392),(1690,8006463455270622101560),(1691,1974499),(1692,1139547611231781052),(1693,8486321992267675230262),(1695,6715263404610951700495),(1696,9335151511563211866284),(1697,6789199049178161004692),(1698,128656686178451),(1699,729169),(1700,136902151110825),(1701,4612208498113751015484),(1702,8633787863964255625246),(1703,76473413581726355199271084),(1704,127004197077022),(1705,139104060244156),(1706,9187577558973266985127),(1707,129207381500043),(1708,932325396946477086),(1709,4464621031976145002543),(1710,914317596245057682),(1711,132505916866772),(1712,1121530463204679849),(1713,517971138665267270),(1714,1117024664621359272),(1715,131957033476281),(1716,64685132119580147239010366),(1717,138549069307934),(1718,1121502422369714342),(1719,128106997809320),(1720,16174882969),(1721,1116976276444995642),(1722,9150404799260976144438),(1723,106115154444457),(1724,106115154436265),(1725,14497251528),(1726,869295895434633391),(1727,869295345544601775),(1728,1121523865061171383),(1729,1080981022584717456),(1730,16711876792),(1731,12282224787),(1732,91819892498566),(1733,1103483076057931942),(1734,7121267467402373046414),(1735,972895727415115923),(1736,115462479495307),(1737,96217871269918),(1738,8597218685024632193230),(1739,4612194984016132825105),(1740,1139516820946280621),(1741,1089972277175812262),(1742,14765719633),(1743,76473561182725833286451372),(1744,4722875449006535221265),(1745,136902151209113),(1746,1121514518809747640),(1747,76472675504764833776664624),(1748,8892199938323725557814),(1749,7121262966551994310710),(1750,1286298),(1751,120960843440335),(1752,14430109900),(1753,4612167936026263937053),(1754,7822360836893427728552),(1755,37783433147766762685849629),(1756,7600878243190485016591),(1757,14832836823),(1758,716156463526002742),(1759,76473265944725569427308700),(1760,87421443252359),(1761,508942495779250208),(1762,8929048386624566739079),(1763,4612235521359776063548),(1764,4353895520541424107599),(1765,4353895520541424082966),(1766,86871888846983),(1767,4612235521359776063517),(1768,76166828163743761809489949),(1770,73148498399705322359160999),(1771,9298194954321929101383),(1772,1094498966211616915),(1773,6641602578041531416710),(1774,136902151168176),(1776,9298276032309361516649),(1777,75264635363083714307678358),(1778,101167351980179),(1779,96217939026059)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2399824,get4 s2399824 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2399824 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149664e81ab02f5 0x56c52380f70029 0x22741078d0c8d4b 0x34344aa46a58d4a) (w 0x23e045808f041e 0x56c52380f712a9 0x1a941f4808f0af6 0x23e18f8215063a)) (q (w 0x56c07880f7115d 0xc54047823100fe 0x23e18f8215063a 0x2bc01c838f0989) (w 0x1efc1f486db045e 0x56c02180e70af6 0x21400483e302b2 0xc7c10a831d062a))) (q (q (w 0xc746bf81e68087 0xc7c0478043045a 0x1fc0ad4043842a 0x1b3c1f48d92811f) (w 0xc8402188e90462 0xa52021c31f042a 0x1d220f3c61904de 0x8be28385090c32)) (q (w 0xa4a352c579063d 0x1d04117826f0422 0x8ac67c82b50d4a 0xc7410a831f045a) (w 0x19642c588e90642 0x8be10a80430432 0x1a964058509103d 0x1e0e40385091029)))) (q (q (q (w 0x26623c3c3110c99 0x4c357489d8086 0x8b41158cdf0022 0x238e3e182b5114f) (w 0x3400880130d85 0x8ac15a82bf12f7 0x28843e649998392 0x2ea42ba8d390f8a)) (q (w 0xc7445781ab01ee 0x7ec0fb80430432 0x8bc18a831f042a 0x1f04465815c8087) (w 0xc5411787731197 0xc7c68180430266 0xc7415c8cfd045e 0x10e10a83150392))) (q (q (w 0x84c1088d0502b9 0x1f2c02189f181e2 0x85418e83151332 0x2e02021c22f063e) (w 0x3c40ae4a7b81e2 0x32740bd820f1b12 0x83c0058524841f 0x4cc34a88ca841f)) (q (w 0x8bc18f8085063a 0x85418e820f062a 0x83e021822f063e 0x8bc18f808518e9) (w 0x232c12985249197 0x8ac021822f063a 0x85418f820f045a 0x10c2fe884c8087))))) (q (q (q (q (w 0x18f426f863e841f 0x1fd42df87f8845f 0x15e44718d7c84a7 0xc7c107831d062a) (w 0x10c44e8509042a 0x83e15a833e8087 0x27c407b86b30022 0x1b4c109820d1b1a)) (q (w 0xc543e3822b063a 0xc7c2b78043042a 0xc742b789f11a46 0x836021831f042a) (w 0x10c10689d511d1 0x10e1908215063e 0x193a106c0ef0529 0x12c441d4215893a))) (q (q (w 0xc761f48a20862b 0x334218fc3eb1525 0x4c36188ad0b7e 0x602190c00d0022) (w 0xfae00680110026 0x44369c01302f5 0x1ba41f487e6909b 0x232e26585a8913b)) (q (w 0x238e40e85bf1031 0x12fa474c5790f35 0x1e5a4eac39b1152 0x104454b49f19aea) (w 0x2bee2de8cd89533 0x1b3a580c2ff0ced 0x63c6a74b3b9992 0x11541c18a349703)))) (q (q (q (w 0x10445ae4a35889e 0x2fae0218736976f 0x187a3a6c0230e99 0xf8266fc389070e) (w 0x22a430f436786ce 0x34160e68d489a07 0x34462848b3b0e79 0x352a691c2231991)) (q (w 0x88c3674d3d8b7e 0x353e6028d809a97 0x24ea6bacb350e89 0x35fe1a184c10396) (w 0x152433585bf0c75 0x259615389649b1b 0xfaa6c9c6230b49 0x358630c8d610592))) (q (q (w 0x374e15c82c307d5 0x364e2fa82491b25 0x1c2c37e85491635 0x1974334856d008e) (w 0x1c2425c86f10926 0x1c0c25b87010ae6 0x306e17f8c1a9637 0x13144548b1b0e1d)) (q (w 0x1c4424d849f0dde 0x6dc3874b1b893a 0x1e43658223020e 0x15241f080210dea) (w 0x1c2c37b80c50902 0x15b42bd8a130896 0x20942b9870d0e12 0x1c4458d883b06c6)))))) (q (q (q (q (q (w 0x126424d849d06aa 0x5bc60d41b78926 0x6da58dc6650cae 0x2a5424841b7917a) (w 0x16fc6e74c1b8266 0x20c4023870f0dfa 0x12ec378865d0926 0x1274388849f0dde)) (q (w 0x1c3452483fd0712 0x12641aa8381104a 0x12dc381849b1076 0x20ec26281b70e02) (w 0x1c0425b87030936 0x3e463841b7836e 0x4741744831886a 0x1b12638c043091e))) (q (q (w 0x377e0098011001a 0x5f6009800d02f9 0xafc15d83eb1411 0x4400689549bd3) (w 0x6743ca4deb8026 0x10c1734ded8fc2 0x1de602187789bdf 0x10c42f4df18766)) (q (w 0x37d61248cb89be7 0x15a458e8c831bbd 0x92431580430ade 0x24746688ceb05d6) (w 0xc2400983eb1462 0x308258ec33f060a 0x340bd8b1d0526 0xc240088a310026)))) (q (q (q (w 0x186258ec33f060a 0x18b41734df78b9e 0x25c631589709bf3 0x2c746fdc23b1a91) (w 0x185c25e8648963b 0x37f42ec8a3c9bfb 0x146c5704dfd8b32 0x2c7419c8dfd0c22)) (q (w 0xd042c984c49bff 0x2c746ff864b0c26 0x17643208d5e8c97 0x192c2ae88a90c2e) (w 0x165446084c6963b 0x15744548b1d0a36 0x1ac3f345958c96 0x18ac31487b28c97))) (q (q (w 0x37fe2fc880a963b 0x380606f80d90e05 0x380e0ce85f909d9 0x38163c781e10f39) (w 0x1eb2141c0430505 0x381e37d873701b6 0x380437c80db0f2d 0x382e02182069c13)) (q (w 0x44009800d0d5d 0x383e182833e9c1b 0x2562668c01319a1 0x28d42464e11833a) (w 0x2092709c4110b3e 0x209270ac385071a 0x365270bc381070e 0x13cc061817f074a))))) (q (q (q (q (w 0x263c54c88250b6e 0x38541aa83b7085e 0x12342cf8e13143e 0x12ec1e64e198822) (w 0x387606f82869c37 0xcc270fc04305c9 0xd6c70d4e218442 0xbac7104e2380ea)) (q (w 0xb61ab802c9c43 0xcca712c02102ad 0x38a61508e2782ce 0x2562715c51917f1) (w 0xc6c5f5495980ea 0x17d42fd87f48637 0x361623d8d849c5b 0x1cfc717c11f1c3d))) (q (q (w 0xe2c05280369c63 0x27fc41387c6814b 0x1e740ce88069c67 0xcc271ac20910be) (w 0x206a71bc6c719ae 0x310a71cc6730ce2 0x12c45384e3b8a92 0x38fe23587231c7b)) (q (w 0x2eb2720c2310681 0x1eaa5d6c5450aea 0x10ac23f4e438086 0x391e11a83409c8b) (w 0x161a503c18f140d 0x224a300c6550c02 0x161a724ccf50252 0x23c419944e589ca)))) (q (q (q (w 0x81c00b81a29c97 0x69434b4017840a 0x161c301863a9c9b 0x241e09389068c07) (w 0x5e33c8691002d 0x562727c5090fdd 0x137c2c24e5180fe 0x20c03f88d29ca7)) (q (w 0x395609488d68107 0x395e0ce856b0fdd 0x19d272cc08b1125 0x10c5434675824a) (w 0x39760218e4a9cb7 0x29a272fc47b0c35 0xcca730c7f711e2 0xbcc3368e638086))) (q (q (w 0x399e2ba87f09ccb 0x1e5c0218e290e05 0x39ae02186669cd3 0x25ca736c11f0e45) (w 0x15ec6b449738c4e 0x1f0433686270086 0x1fba737c7ad1ad3 0x1e5c73785f90af2)) (q (w 0x26b62de89ac9cdf 0x2922738c3f70989 0x1314739c4c1095a 0x39de58c8a711ceb) (w 0x1fca73cc6e10e46 0x18ec2a48e7b8ade 0x189c26a85b50b7a 0x14a43e082f30cda))))))) (q (q (q (q (q (q (w 0x19da733ce670af2 0x15ec4694e7d8926 0x1e5c7168d689cff 0x39e26b4c7ad1cce) (w 0xb9273cc16902c6 0x39e4381427f84fe 0x241c3914e7982ce 0x224c0b8816f0e06)) (q (w 0x1fc04580850dc2 0x399e73387ac9d03 0x132c6c985bd1cbd 0xa8438185750fe2) (w 0x1f04732829d11e2 0x1fbc3d687970fea 0x3a0e08e8e1e9b27 0x1e5c1248e8102b2))) (q (q (w 0x1eb417986270f5a 0x15e43fa87c11b26 0x1c8a6b4cd691cce 0x5c40b787031c92) (w 0x3a040ad81590182 0x3a045cb81589b27 0x399e18386969c93 0x47408f8dad0e45)) (q (w 0x1fbc2fc8e5a9d03 0x39ea742c7970af2 0x39fc3d68e850cd6 0x2b9657287f29d0b) (w 0x15e43f7856f0bf2 0x25fc6a48e669d0f 0x3a041724e898682 0x2f961a98be49d17)))) (q (q (q (w 0x1f72733c3031ccd 0xb2430d4e8d8aee 0xbe433b4e8f8ba6 0x10c0238e869d23) (w 0x3a1e3d686270f2e 0x13126b4ce851ad2 0xfb45384e939492 0x312e62587029d2b)) (q (w 0x55c0ac8085189d 0x189c0218b9719ea 0x1f041798d690486 0x4125cbce6f0f5a) (w 0x2e5c6254e978116 0xbcc33687970086 0x29e25cbc7ad0f82 0x2e5a74cc6e100fe))) (q (q (w 0x90c31380431c92 0x1eb43e082f31ad2 0x10c6db4b979cde 0x10c7454d698c4e) (w 0x3a147438b969b6f 0xc341878696972f 0x279e02189e69c93 0x1302559cab30fe1)) (q (w 0x28ec7254e6f94e2 0x2e5c3fc87ad0086 0x1fba742c7c10ce6 0x39ba605c5091816) (w 0x3a1e31687f10ab2 0xbac74286431a25 0x15bc3f98b970ff2 0x3a165cb87f90952))))) (q (q (q (q (w 0x15e4745ca250fdd 0x173c3fb885911e2 0x2e5c3fc864d0b7a 0x12a43e087f30ce6) (w 0x2e5c3fc8e850ade 0x3a6e2e78e4a9d0b 0x276e30489db0b0d 0x39ac42c89030c35)) (q (w 0x7fc18882711d0e 0x1eb45cb87f90c92 0x1fe40218e9a9d3b 0x1c8c3e082f1172e) (w 0x127474e4e9b8f5a 0x19cc5cb87f91d36 0x22fc469856f0fe6 0x3a143e08b970ff2))) (q (q (w 0x3a6e42c8e6a9d0b 0x193c3268e870b9e 0x15bc3f98673093a 0x1eb474288bf11a6) (w 0x3a163e08b970ff2 0x1e5c38182a11cc5 0x39ee3398e7a9d3b 0x3a7e3d682eb1d3a)) (q (w 0x10c33382db0509 0x21643388e9d1cfe 0x3a7c32685cf0fee 0x1e5c15087f90966) (w 0x3a14381873f1c12 0x39fe3d68b970f82 0xbc40218e7b1c51 0x3a143818e7f0e46)))) (q (q (q (w 0x1cfc3e087970f5a 0x39fe1de8a709c53 0xcda742c55909a9 0x1d5c25f4e9d8ce6) (w 0x19342e78e609d3f 0x107e20f85cc9cc3 0x1fd43158e2d1cd5 0x3a8645f88d28b9b)) (q (w 0x3a8473d85cd0f2d 0x1eb45cb87f90f82 0x3a863158e6a8b9b 0xb92751ce290b99) (w 0x18ac7184ea58c56 0xbc43cb87f50492 0x39743d64e318f82 0x14647424ea78f82))) (q (q (w 0x32c6fb84750b66 0x392412c82d1149a 0x173c51d864d061a 0x3a8c3fc85cd1d4e) (w 0x39743e042d1972e 0x285e0ff8a16861b 0xc342e78a3b0c9a 0x1fe416887231c62)) (q (w 0xb463d68b971d46 0x17342e78a911475 0x19cc3f98b970ff2 0xb4433887f708f6) (w 0x2fc0a542d18f82 0x97e12f830d818e 0x16b4683830d18a1 0x1c8c12f830d8c9a)))))) (q (q (q (q (q (w 0x3a8c16882eb05e2 0x1f045cb87f90f5a 0x92471487f484bf 0xb463cb87ad0486) (w 0x10c73486550509 0x1e5c39f8e090542 0x16f42d345cd8e06 0x38b44e945a7891a)) (q (w 0xc347144a918fea 0xbc439182eb0ff2 0xb4412f87c10b9a 0xa8454887ad172e) (w 0x10c12f87031c12 0x1cfc3e087970f5a 0x242c75287f484bf 0x10c199829d11e2))) (q (q (w 0x1c8c73d811f0f82 0xc3639f87c10952 0x1f0418682f118e5 0x47c4f082e4861b) (w 0xa84254872305e2 0xb4412f830d0e06 0x1fe43cb87ad0086 0x39e439f87c1172e)) (q (w 0x224a12fc7c10e7e 0x33dc53c8cf50092 0x173c68942d1991a 0x564070889485cb) (w 0xb443fc430d82ae 0x10c625825f172e 0xb463e087970f5a 0x17365c184710981)))) (q (q (q (w 0x19c433987f70fe6 0xb446c98e98912b 0xb4612f87c1112a 0x55c0ad81271cb1) (w 0x49c05d814a912b 0x22c0428893112a 0xb44175825f14f2 0x2256216814e85a3)) (q (w 0x2922485c04312e1 0x25c626084c308e6 0x56424680210ea9 0x1fc23aac11d02ae) (w 0x26d43044a918c5a 0x26d62ef85090a8e 0x392c1728a171475 0xbc45cb87f90086))) (q (q (w 0x1f043d682d10e46 0x33d4741830c85cb 0xc343aa8e1e861b 0xb943fa862b0492) (w 0x1c8c178825f0f2e 0xb963e087ad05a2 0x2e5c3fc80431cc1 0x1eb4168872305e2)) (q (w 0x1932186c2e50f82 0x18ac70f811d0b4e 0xc343fa8e2d0492 0x2e5c3fc879705ca) (w 0x1eb4168872305e2 0x173c32642e58f82 0x169e73d87c0861b 0x5b437089710e05))))) (q (q (q (q (w 0x1f042d382e51b26 0x97e168872304be 0x1fe213fc27f0665 0x97c168cb97093a) (w 0xc1413a833e84bf 0xcfa172c3050c9a 0xb9434b45a7853a 0x1fe424e822b045a)) (q (w 0x39aa172c25f172e 0x89c3244a178c5a 0x182422b85bd097e 0x1fcc33785090c1a) (w 0x21642bc87ef0ade 0x1a5c6198703054e 0x2e5c3fc83050612 0x1e5c3fb825f05ca))) (q (q (w 0x16f43378a24844f 0x15bc32687ef0fe6 0x21645cb87f90af2 0x97c11387f70b4e) (w 0xb9631587f4844f 0x2e5c3fc849d044d 0x1a5c1828bee844f 0x1a5a5f7c22d0456)) (q (w 0xd046a48c4b8612 0x2e5c3fc8bef12fe 0x1882113c22704be 0x191434b82cd0a3e) (w 0x230423b83050612 0x89e168822684bf 0x1fc43fa855b1a71 0x2bd2168c62d0c56)))) (q (q (q (w 0x15ac3f946218442 0x3a6a5f7c7ef172f 0x15a43f94d938c4e 0x1b1c718c2211c53) (w 0x89c3fc87c10f02 0x1592724c8f10f5a 0xe3c2cc80b50402 0x2e0c2628a27071a)) (q (w 0x1b84100c40115b2 0x1fcc3638219043e 0x7843fc819d10d2 0x8845cb48698fe2) (w 0x21a43f786c71c97 0x1e043cb88f11c92 0x1eb411387f90f82 0x392624c8a3c90d3))) (q (q (w 0xa741508d850e05 0x74c2cc4e598d8e 0x22a423d83c10786 0x1b8420084c50986) (w 0x864110821f0fe6 0x1f044348e5903a7 0x1fe411387810f2e 0x10c17148698f5a)) (q (w 0x19d272ec2491cb3 0x19e417486758246 0x10c0cd8281032a 0x17e451f4e618416) (w 0x39ee08f890a9cd3 0x1cfc74086271bdd 0x364a741c7f90f5a 0x1eb43fc87f70cd2)))))))) (q (q (q (q (q (q (q (w 0x88c51087f09b27 0x1d5c3f986e11666 0x13041f183f507ee 0x364c469849f0986) (w 0x1eb474182f90e46 0x2cce3fc82270f02 0x234a741c6691cb5 0x1fc47418e858ae6)) (q (w 0x1fdc42c8b3303c2 0x1eb411387f90f02 0x82c0ce8bee9667 0x3a6611b86969d07) (w 0x1e5c333866b1d05 0x39c458c88a89d37 0x19c3ee86e11d47 0xbe43918e9b00ea))) (q (q (w 0x3a04313804305ce 0xbd47304e9b8e7e 0x189c0218def05ee 0xbd403a8e8c85eb) (w 0x1f4474d85f90fde 0x3a043cb875d0fda 0x126c45442f58e7e 0x39c4746ccb31cc3)) (q (w 0x81c1118e829d37 0x3a9624f8cb29d07 0x3a6c37080671d05 0x1e5c02182f511a6) (w 0x65451142f58e7e 0x3a0e0ec81df0336 0x10c333866b1c51 0xbd40f087f10c4e)))) (q (q (q (w 0x1e043d687f91666 0x39a43cb4e9b844e 0x39a47428e9a9cd3 0x2ccc17a81e10fe2) (w 0x1eb411387f90f02 0x2cce6db873e85eb 0x1a5c6dbc2c9067d 0x3a2411d82371cce)) (q (w 0x21a40238d929cd3 0x87426f4d9385ea 0xd0c06b88c89d37 0x814031821902b6) (w 0x11c5724ea78416 0x2b9631380430ad2 0x3a9e0f080431d4d 0x2b960ce8ae50fe2))) (q (q (w 0x1fbc72d866b172d 0x22a42624ae595ca 0x12b42588757172f 0x1fe40238ae49d53) (w 0x1b8400e80ac95cb 0x25f4111810503fa 0xd0c5f7815b148e 0x18c74483411762)) (q (w 0x10c102820b0432 0x1fbc2b887f103c2 0x1e5c6c98ae50bf2 0x1e043d682f510d2) (w 0x10c1718281044e 0x1fc40f087f90c4e 0x2b942fc87ef0ae2 0x1eb417a88690f2e))))) (q (q (q (q (w 0x22a2140c2270f02 0xb8e26184c50962 0xb8c5f7c3e31441 0x1c8c10c8e690fe6) (w 0xa0417582f90682 0x17e43f785710fe2 0x1e043cb8d9315ca 0x21a43d687f9044e)) (q (w 0x11c735428185ea 0x21a6718833085eb 0x392c572c0430661 0x392e64187f09b27) (w 0x107e2d2841f0b51 0x1a0434686bf099a 0x134c65d45a98cf2 0x3a26254830c9cd3))) (q (q (w 0xfc29c84a913c5 0x312e1828c4a93c7 0x6443f9854d1885 0x19f451186b50ad6) (w 0x1f4439181210d6b 0x166c3f7875d0fda 0x278c35a4121848e 0xb9c3f881210616)) (q (w 0x1f441238e830ae2 0x166c021875d0fda 0x4860ca819b0fde 0x1a5a35ac5091c51) (w 0xb241668c4b05a2 0x278e065825885a3 0x39aa714c5d50c99 0x21a43f84eab8ce2)))) (q (q (q (w 0x2302434c6710086 0x131426180b3071e 0x10044e68ead80c6 0x88410f87f30dc2) (w 0x21a40f083310432 0x21a675586710086 0x8141108b830fe5 0x1fd432685d5139b)) (q (w 0x674021824905b2 0xbc439184b305d6 0x1004261486990d2 0x67443486c89d57) (w 0x1fbc3388d9290d3 0x21643e088f110d2 0x89c3c082810fee 0x28fa6c9c7ad0f2e))) (q (q (w 0x1fdc42c88f110d2 0x1e5c3e082270f02 0x2732757c2810f5a 0x64462149cd8086) (w 0x27340ca86790d1a 0x151c2ea8eaf0fe2 0xb643fa864f0c9a 0x21a43ae87ed0492)) (q (w 0x1e043fb885911e2 0xbbc1758797044e 0xbc439184b305da 0xa043e087ad1b26) (w 0x21a64348a508323 0x193c2a38c9918e1 0x382439f49cd8966 0x21a40f089cc94a3)))))) (q (q (q (q (q (w 0xbac17887230322 0x1eb43e088f11b26 0xa0411387810f2e 0x288a0c8c8590fee) (w 0xfdc3ee807300de 0x88c10e86e11d5a 0x8642b487f30436 0x1fb43e8820b040a)) (q (w 0x28fa037c0430eba 0x12744da4073833a 0x21a63f885690fe6 0x182434084210b95) (w 0x1ad4434821d1402 0x39ac2b487f3147e 0x1fc4039806f03b2 0x914318875d0fda))) (q (q (w 0xb9a037c7970492 0x3a9c735873f02a6 0x54e0f080430416 0x67412481210fe9) (w 0x1be3cb806f02a6 0x1cfc03a856d0fb9 0x784021820b1d4e 0x1fcc2b487f11cae)) (q (w 0x1be3cb806f0cde 0x1cfc46988bf1c11 0x115c25f4121808e 0x16f42ea860b0eae) (w 0x54e469849d1406 0x54a173c2370fe5 0x10c3fa8667008e 0x1e5c124806f05d6)))) (q (q (q (w 0xd041658e9882a7 0xd02210c33f186a 0x395c175804306c2 0xb640a9866f0fe6) (w 0x1e5c42c87f700de 0x10c1b0834280df 0x33243704153853a 0x8643f782390d6a)) (q (w 0x169c1a185711896 0x7843f885690fe6 0x1f7413e829d02a6 0x54e1538703117e) (w 0x1fcc21088a31895 0x1c0c14e81530cde 0x1e5c3d6806f054e 0x1fdc14082270f02))) (q (q (w 0x26cc3f7406f8322 0x9f617a8b3282a7 0x19bc3f985691c95 0x39aa13ec04304fa) (w 0x1e5c02182850242 0x1fcc2b581528243 0x1e5c02181210cde 0x1eb413e82eb0b4e)) (q (w 0x1fdc14082270f02 0x1be037819110b2 0x2d82090c49d0ea9 0x127426184c11cfe) (w 0xbc4639830c82a7 0x1004370419185d6 0x9f6197817117e6 0x30ec32885db01a5))))) (q (q (q (q (w 0x11c467783bf077a 0xb8c26088a908f6 0xbac17887230966 0xbd646084c085b3) (w 0x1c0a197c47b1ae2 0x19cc3f9832f04fa 0x1e040e9804315ca 0x11ec5c641d385b2)) (q (w 0x1f040e982a10e06 0xa0411387970f5a 0xb3c72f41d380de 0xb346258a0284fb) (w 0x105c12c432f8b9e 0x146426a891d0b66 0xc342ac83051896 0x22a423b84af15c2))) (q (q (w 0x173c19789091bee 0xcbe0e9806f0502 0x1cfc740890b0f2d 0x38242d389d286c3) (w 0x1cfc1b082eb1b46 0x13021b0c7970086 0x97e23d8da304be 0x108632686130981)) (q (w 0xd8412f81211215 0x169e3fa87971c5a 0x172e2b884d90a09 0xa0c0c9819d0fde) (w 0x108446083890702 0x2fcc2d382eb067e 0xa0e3fa87971c5a 0xcfc09082eb1215)))) (q (q (q (w 0xd8412f8283053a 0x74c19787f51c5a 0x1e043cb87ad00de 0x2b92037c281044e) (w 0x18b43f88e310ca6 0x1e0403987968243 0x1bc31687f1044e 0xb6c36440738f5a)) (q (w 0x1fdc47880730242 0x1eb403787c10f2e 0x28ea039c2270f02 0x1fc40398cbb0a7a) (w 0x127431587f50c5a 0x1ce3d6806f0502 0x302a090c067138d 0x1fd4305860d0b7a))) (q (q (w 0x280c182825883a7 0x182c0e985bd018e 0x15a43f9865b0ca6 0x18b43f8862b00e6) (w 0x115c14087ad00de 0x2eb20e9c87d0982 0x212c46e83090b56 0x130c5698ae10c9e)) (q (w 0x3a1c43e84c112d2 0x18ac3fa862d0fe2 0xa9c0e94227893a 0x1c0c24e87970fee) (w 0xa040378073044e 0x156445441d38f5a 0x74c1688a3b1212 0x1fc43fa849d00e6))))))) (q (q (q (q (q (q (w 0xa04037862d0c56 0xb0c34b406f8f5a 0x26b42cc40738572 0x95455541d38c32) (w 0x97e3108780844f 0x1eb2140c4cb12e5 0x39346cd42839142 0xcbe2f487f485a3)) (q (w 0x2f7a071c0e31125 0xe3455143618086 0x186a210c9091bee 0x2eec2ed8523071a) (w 0x176c1368d408b4f 0x134c5b84651831e 0x93435f841e8d6b 0x6ec01e819f0d02))) (q (q (w 0xcdc29d885f040a 0x1f443fa895d0996 0x18b4021875d0fda 0xbb43918e8903c2) (w 0x1fbc45082ef05e2 0x1fcc11085fd0c62 0x176c6a0403d8fe2 0x145c23e861e833f)) (q (w 0x9c4149424d858a 0x2bd43d6441f84da 0xac443c447d8f82 0x1b262ff85868d7f) (w 0x1fe23aaca71097d 0x1564201447d88fa 0x130c4b48e770aae 0x1c0c259864f117e)))) (q (q (q (w 0xbac17882b10e46 0x19c402188a1066e 0x21a63388a168fdb 0x2f123f6ce310fd9) (w 0x1cc49148f184ae 0x157e2ae855f1152 0x17ac28488430bbd 0x6946cd48438ce2)) (q (w 0x1bc03982d09247 0x10c2b58bde80e7 0xb463d6866d0c4e 0x1eb4336862706c1) (w 0x15e463d878092e7 0x25cc3d682f30cda 0xb463e082d10fe6 0x2bd410c82010365))) (q (q (w 0x1fe43e0856f0ad2 0x25ce2bd825e8403 0x56446cc0f711b1 0x8a43708083011e) (w 0x234c3ee806f15ea 0x97c3d687c112e6 0x1eb416882010fe6 0x1302041c7c10ff2)) (q (w 0x97e1fd82019152 0x74c28e8c9f1555 0x1b842008333053a 0x78457a8219043e) (w 0x15ac2b487810fe2 0x189c03780430ade 0x1fe404182f30cda 0x13120e9c7ad0f82))))) (q (q (q (q (w 0x28a2168c4c31cc2 0xb441fd8a491152 0x130a4d6c6e112e7 0x25cc041425f84be) (w 0x1f0423e82290dc2 0x26b2041c1d30fe6 0x1fb43fb41d38452 0x97c1ff88c088fb)) (q (w 0x279c01e47ed97e6 0x2aca01ec7f30ce6 0x15e42ba89b390a6 0x26d63fb86710086) (w 0x10c2b585691365 0x26ce3fb86710f5a 0x11f64da847d0f01 0xcda434c8690f59))) (q (q (w 0x193c2a388690c02 0x11f43f88c7b05d6 0x26d43c089b30fe6 0x20c24e87ad0086) (w 0x11f63e087f70ce2 0xac41998b930c11 0x142437089710e06 0x1fcc3f788530452)) (q (w 0x1274021856f0af2 0xd82300c7f70ce2 0x1fcc3f8856b0c5a 0x18043c082211c62) (w 0x1eb43fb867108fa 0x2df223ec0830f82 0x1fd42ec84cb18d2 0x28ec324862d03c2)))) (q (q (q (w 0x157c3c087ef0fe2 0x1eb42b7856b0ad2 0xa0a300c49d00de 0x158403942838ce6) (w 0x193c2ec85db1722 0xa0c17581911406 0x1f043d6857b0aea 0x11f430087f3093a)) (q (w 0x14fc5be40738106 0x644501864f0bb2 0x1eb4141849d05d6 0x11f430087f30f82) (w 0x1ac4d641918106 0xf42bb87dd10be 0x1cc3c081910fe2 0x1f043d680430c02))) (q (q (w 0x12fa01ec47d0106 0x37f4324858f0c1e 0x74c3f940738abe 0x11f401e821900e6) (w 0x20c3e0806f093a 0x1ce0358c0c807b 0x12740f08eab0dc2 0x15a43c087dd0fe2)) (q (w 0x130a0c8c56f0ada 0x14242c581d387c6 0xa0e32b85790fde 0x356c2a389e70c9d) (w 0x1e0432b85770fde 0x6443f9849d0506 0x1eb43e08083007a 0xa0e095887c8323)))))) (q (q (q (q (q (w 0x234c45082f10e46 0xf424e86570322 0x64604187ad0f82 0x6443fb82d91141) (w 0x195c04187c10f5a 0x12747554191807a 0x11f62b781b305b3 0x23c24e88d910f9)) (q (w 0x1e042bd87dd11a6 0x1fcc11482210dc2 0x20c01e819108fa 0x1c0a01ec7c100de) (w 0x28f4171408382e2 0x20c3704191895a 0x20e260825f08f6 0x1c0c3708a49110d))) (q (q (w 0x1c8c1aa816d02de 0x11f624f84990936 0x1b840b7812b0e45 0x55a2afc9711122) (w 0x2c3464786018256 0x11fc0b6842d0e46 0x9ec2af460f8e06 0x1f0401e8e790e7e)) (q (w 0x1304041860f00de 0x39e439f806f12d2 0x1f0423e803d0f82 0x391c34b403d807a) (w 0xf415a82bb1cce 0x8e4733408380de 0xf4041833f0686 0x14541198aaa8107)))) (q (q (q (w 0x312c723447d857e 0xf415a82bb0d2e 0x8e4625455f80de 0xf42af833f0686) (w 0x183e15183328abf 0x207a3c0c2a30e31 0x220242fc5ed0be6 0x188c4094869843e)) (q (w 0x15ac40748d98c4a 0x26ce2fd8aee935b 0x1e924dac40504c9 0x320430d49cd8c4a) (w 0x17ec2fb879a93a7 0x28fe6dc873493cf 0x2a8e4cb8c150df1 0xf7e4cb83df0df9))) (q (q (w 0x10d470480dd0de1 0x1bf418c86f6932f 0x5f6008817c9567 0x1ca572c2a30d75) (w 0xa8c36b4073843e 0x5ec1494aef8dd6 0x1efc03586da9667 0x2e4e17f88809723)) (q (w 0x2eee39482ff1039 0x387a05cc0b904a1 0x6a46cd42518486 0x2f7e57a87ea978b) (w 0x302e40e86270f69 0x2cca606c62b0fcd 0x267440a4b3382fe 0x30ee14e8330982b))))) (q (q (q (q (w 0x1b32621c5e90fcd 0x9541064c6985e2 0xd1c70d4c71856e 0x19c45724c73868a) (w 0x306660c858a95cb 0xcbe42f832f0fed 0x217e40e86251021 0x31ee3f185490fc9)) (q (w 0x1cb264cc82d0291 0xa8c3f447818f02 0x17e43cb4c9f8f2a 0x202a4f3c9e70fde) (w 0x25764ae87ef0be6 0x1d026c9c3190669 0x1aca6dcc7490bd6 0x37f6008800d0026))) (q (q (w 0x186248dc91b0ccd 0x16b430c4e318ba6 0x393631587a69c97 0x1e6a72bc1f302f9) (w 0x1e8273cc5f50be2 0x377a6ffce791bfe 0x204a73fcceb0c5a 0x3a0658e87b70c5a)) (q (w 0x18a440b4e878cce 0x1eac31687e28c53 0x1ed451287b89d13 0xc141f54e998f62) (w 0x78440a4ea78612 0x7845304ead8f72 0xc241828e7e9d5f 0x1ee431688149d63)))) (q (q (q (w 0x1d0c31687369d67 0x63c1828d409d6b 0x352e6a587449d6f 0x1eca75cce6b19d5) (w 0x18943dd4ebb8c4e 0x18b43ce4ebd8c5a 0x7844084ebf8f1e 0x17bc4114ec18f6a)) (q (w 0x18943a54ec38f4a 0x88c3764ec58e86 0x30d61828c349d8f 0x3b260c6818f0481) (w 0x3b2e3d580750e6d 0x3b363a58a210e89 0x201a63ecc7d0f69 0x88c36f4ecf8be2))) (q (q (w 0x18ac3a34ed18fca 0x3b56543881c9da7 0x3b5e67586270ee9 0x3b6631586271041) (w 0x3b643dd86230f6d 0x1e3c2f787b89db3 0x3b762f687e89db7 0x612736ce6d0f59)) (q (w 0x175c6a04edf874e 0x17bc40d4ee1831e 0xad44bd4ee38f3e 0xd0419f82350472) (w 0x23f44ce8a609dcb 0x20224cec65b0bda 0x39fc3334ee786b6 0x3bae1848e469dd3))))))))) (q (q (q (q (q (q (q (q (w 0x228a776c5ed0d2d 0x3b743ee48a38576 0x1fe42fb880e9dbb 0x1cb42f687229ddf) (w 0x3bce6138cd09de3 0x3bd63f985ed1035 0x206277bc41f1b35 0x3b5c3334ef98ad6)) (q (w 0x25043334efb9282 0x3bfe11a833a9dfb 0x3bf275dcebd1d75 0x15dc4294f018c4e) (w 0x3c16518891c9e07 0x1ed2783c57712b9 0x2082784c8110c5a 0x205a314c8d90c52))) (q (q (w 0x199c46ccebd1d76 0x1ec431688069d7b 0x11540158c569e17 0x13c47254f0d8532) (w 0x140e28184549c97 0x3c3e1a8842b1541 0x13f4433842b1049 0x3c462088d010b6e)) (q (w 0x2992787cf0f10cd 0x3c4e4338353085e 0x37a615a8a311bd1 0x115277fc3071dfd) (w 0xc0c6ed4f158a02 0x1ee26edceff067e 0x135277fc7b10bd6 0x3f40c04f1789fe)))) (q (q (q (w 0x3bcc4bd4f1981ea 0x17ac4054ef38eea 0x17c440f4f1b8bd2 0x3c7e2f486ea9e3b) (w 0x15cc62b4f218dd2 0x207461388189e47 0x1eec0f088169e4b 0x3ca62f48a869e4f)) (q (w 0x205460a82811035 0x1ee4411881f101a 0x2ea40d789128503 0x2ea40158c789e57) (w 0x6345e24f2d95e6 0x3cbe2b48628978b 0x3c6e78d8f1d1019 0x199a78ecf251035))) (q (q (w 0x17a440d4f259e36 0x1fa2799c8191e63 0x17c44044c439886 0x2a4654887ac9e6b) (w 0x3cde518800d107d 0x1eb279cc1e11bdd 0x34369436186c2 0x2ff46a046d38022)) (q (w 0x2f2e1848bca97fb 0x178c2b0842714c9 0x2f2a6a0c64d0c9e 0x1786184855b0bc2) (w 0x1d1a743cf1b1d0d 0x5ec6b64f3b94ba 0x13e430c4f3d8026 0xa4223875e9e7f))))) (q (q (q (q (w 0x7ee0fd82409e83 0x3d0e6688a5d12f5 0x3bf27a2ca5d1041 0x3b643334f47865e) (w 0x306660c85889e93 0x21027a5c26d1555 0x3b6479248418c4e 0x8e411383129e9b)) (q (w 0x89e19f834312ee 0x37565558dd51b35 0x1b627a7c5eb1cd5 0x39ac3d84f519cd6) (w 0x3d5673587b89ea7 0x206440888e31971 0xa640d48a309973 0x836077820d18e2))) (q (q (w 0x1eb2638c56b1e35 0x15ac38542e585ca 0x3cbe79786669eaf 0x1fc27acc5730e01) (w 0x266a7adc8070bee 0xe94599499b8316 0x20242fb87f29ebb 0x1c942fb87229ebf)) (q (w 0x3d8e101857c9ec3 0x2cca4e2c9c503d1 0x55c0ad81290e9a 0x3d9407b8b329ecb) (w 0x31d258fce55163e 0x6bc64e4f6580ee 0x3dc59b4c9d9666 0x3da607d815a9ecf)))) (q (q (q (w 0x15b47874d319a62 0x15a426a8cd90822 0x3dae0998e129e1f 0x14127b6c5eb1029) (w 0x29dc4894f6f8b62 0x343253bc0450122 0x244a7b8c00b12b6 0x55c0ad8045176e)) (q (w 0x61c6f44bb781f6 0x3d9c7b28d870576 0x2c41c580389ee7 0x10c61340b1815a) (w 0x1b0c45888ad1eeb 0xc1c4964f778d62 0x55c53b815a925b 0x32140ad4a7781f6))) (q (q (w 0x3dee07d8f711ef3 0x3df6375806b0fd1 0x292325c64b0dd1 0x18c475d40a58036) (w 0x38ce1018e329d77 0x265a418c0e91061 0x10c174499784f6 0x37e60218df885d3)) (q (w 0x2e02662c4b71989 0x63c2f04b8184e2 0x79e15c81e68bc3 0x25ba70ec5fb1c39) (w 0xb2c6bf4f7f8bda 0x1aee33986ba9aff 0x177a23ec51d08f9 0xc6441a45df8cde)))))) (q (q (q (q (q (w 0x320e3168c82906b 0x2a224c1c6271305 0x137424a4a898956 0x2e562118b94892b) (w 0x38da4b2c5ef12c9 0x5dc7414e378086 0x274619189d09d07 0x2b92434c16910d1)) (q (w 0x17dc56a4ae58646 0x38d60218e3495ab 0x26c27c0c3190661 0x5dc51149b1862e) (w 0x3e0e25d86669447 0x18327c2c3230511 0xafc6a74f878bd6 0x32e62f58cb89a9f))) (q (q (w 0x387260cc6691831 0x10c6414e1d864a 0x2a262ea8a889907 0x26c25dfc387177d) (w 0xc9c7c149b18ce2 0x36363128d8c9f13 0x32e25d6c5591759 0x217e40d880910be)) (q (w 0x206c3f988e31efd 0x2ddc3584cb98e16 0x1b0c36286b3115a 0x33ac7508cd096ef) (w 0x1ac2f686e09d43 0x1baa7c5cedd1efa 0x25ea7c6c6e10bda 0x88c6f94eed9dda)))) (q (q (q (w 0x3e463f887f31f1f 0x17b440d8f8f1029 0x23f47c58f8d1f22 0x3e3e29e84d49f17) (w 0x383a6bbc2391aed 0x39fc7354e0f856a 0x37927c8cceb1dda 0x56c7bd8c850576)) (q (w 0x1d344894f7b81f6 0x55c0ad80451bca 0xacc18f4f9381f6 0x161c2c585c90b8e) (w 0x1f9a159c6070c1a 0xd6c3d5431f8ae6 0x88c18e45c78f62 0x15dc3f987dd0c0f))) (q (q (w 0x1f762b887f10ad6 0x3e56374862b0db1 0x3e5e386862b0df5 0x3e66384862d0df5) (w 0x123424482571ab9 0xd6c5684f9b8b76 0x3e7e2bb8f8a9f3b 0x1b927d0c06b1989)) (q (w 0x3e8e0f08ec10446 0x32727d2c5490bbd 0x37844fe4fa79bca 0x1174352860c93fb) (w 0x11fa7d4c81f1032 0x100c7d5c4c515b2 0x3e943f84fad9482 0x3ebe3fc87ef0fe6))))) (q (q (q (q (w 0xd0c5a38ec90f19 0x28843d94fb18406 0x3ed673587b49f67 0x1c427bacf7518f9) (w 0x3ede3fc89fd93fa 0x1ec47dccfa50f65 0x27f67d789fd1cd6 0xa044fe8f751d8d)) (q (w 0x80c65c8ed9065e 0x27f601081868503 0xe9c0ac815717c6 0x7ec0f98a15090a) (w 0x35cc3d641f38482 0x5644fe81569973 0x151424283a71ee2 0xd044be81f503fe))) (q (q (w 0x3eb44b4849f03e6 0x80c5ad82810ae6 0x3ec415d829d09ae 0x1c347d487f483e7) (w 0xcbc7d8829d03e6 0x2d1a0f9c20316b6 0x1246454281978a 0x15dc7d6809106a2)) (q (w 0x3dda26bcb5b02b2 0x80c5d584d70266 0xd0a0f9c1f31b0e 0xaf4475815b0146) (w 0x39ac3dd40a381ce 0x3d946c38f7689af 0x3ae20f9c1f31ece 0xda4feced9065e)))) (q (q (q (w 0x23ac0ad801b0146 0x28e45180e71ae2 0x56a645c0450121 0x242763c0f70e9a) (w 0xfd423f842d161a 0x127c26184c112d2 0x306c0c44f7794f2 0x122a56ccad90832)) (q (w 0x13040248c1b8846 0x28f4099849902b2 0x1242454fa99162 0x108c0c4813302b2) (w 0xff472484c108fe 0x8f47bb831315b2 0xcfc1a18ec703ee 0x122e6c380a30406))) (q (q (w 0x13142cc838d1f55 0x1fe466289ac95b3 0x309c376892500d6 0x26b656c83e30afe) (w 0x12641ca8c1b0981 0x306e51e83c90266 0x26b47be87e90d86 0xfd41f18fa90086)) (q (w 0x2eac7bc49ad95b2 0x306c3f34ec781ee 0xf8c4d686b10c96 0x3b1c2008ad907ea) (w 0x8dc1a081ff15b2 0x361c24582b513fa 0x80c0f988a30146 0x18346138de083e7))))))) (q (q (q (q (q (q (w 0x12b444a84c08917 0x26b60b286cc912b 0x1bc20f9c1f31e8d 0x212c5be49fd94e6) (w 0xc0c4bd4a738986 0x1cb4613cb0f1837 0x3d1e53884c49d8f 0x3bca0f9ced903e5)) (q (w 0x57c4d64ef3856a 0x11cc5c149ad93fa 0x3cf27d4c4c11eef 0x46518800d0022) (w 0x3cf60c681cd1a9d 0x366c00680131bb5 0x3cfc5554ddb8626 0x376c1368279083e))) (q (q (w 0x2f3c0fb8203168e 0x7cc15f83431e7a 0x9e423e86189bb7 0x375223ec2bf04da) (w 0x376c23e8d4f0a2a 0xafc5e783431e7a 0x55a0f9c20303e6 0x331228ac15b1916)) (q (w 0x1e341a14c8b87c6 0x13023c6c1f31c1e 0x3a826a7c49d16c2 0x383c19f83090f1a) (w 0x19323c6c32f03e6 0x12746edc4c1139e 0x3a8279fc1f31c1e 0x1e3415d8f3f0612)))) (q (q (q (w 0x1e3619781f31c1e 0xc246cd81c10da5 0x1e3415f8bcf0686 0x3ae20f9c1f31c1e) (w 0x1eaa369c2b51dae 0x1ec42bb878d863a 0x1ed43dc87b310ea 0x10c36c87ad1ae6)) (q (w 0x1ec448887aa9d43 0x3a842b885731daf 0x1ee43dd87b50db2 0x136c6744ea18086) (w 0x152471d886d10d6 0x1ed476b86d889b7 0x2444380486d8f72 0x3312488c6cb0e0e))) (q (q (w 0x3df43f48ce987d2 0x1faa76bc6eb101a 0x3cfe3768de11992 0x3b547d7c6670c4e) (w 0x3af42b8857310da 0x86436982351d42 0xd0419f829d057a 0xc7476e4ea194aa)) (q (w 0x237c3f88f031dab 0x3c0e7c688530ae2 0x17b440a85771da9 0x214c2b888df1e06) (w 0x3bb411a8ef51f1a 0x86415a8a551d42 0x3ae2750c33f0682 0x236415a82371dda))))) (q (q (q (q (w 0x3a842b4833f0682 0x3ee43dd4a5594aa 0x1c2422e82b29d43 0x285c40b87650faa) (w 0xd847a985091d42 0x23647a88f550432 0x19dc3d942b39aee 0x1f5411743618f76)) (q (w 0xd8450b88170eca 0x3eb41bc89690926 0x3d540dc82b30aee 0x29541758d7711b2) (w 0x1ed450b88108567 0xacc5ad8efc8ecb 0x80c46c8d770eca 0x107c3c28aaa8567))) (q (q (w 0x7dc675825504f2 0x7cc52a83390ecb 0xacc46c8e6b0406 0x214c6bb8f9e8567) (w 0x9e43c2841e96b7 0x2d6c7768ea184aa 0x29540fb82b310a6 0x124c11742b383e6)) (q (w 0x2a1a117c37912d2 0x3cfc021857110a6 0x15c42b98d7710da 0x3312436c2190566) (w 0x1ac1ad843f1a8e 0x1fcc37388090fca 0x70414c80d710da 0x15cc52a83391aee)))) (q (q (q (w 0x21b6159857110a6 0x89c12a8b1f1df5 0x214c4368b471556 0xce40fb82b30ae2) (w 0xace52a81f30406 0x3eb41b0849312d1 0x3dcc77e486d8f6a 0x21d43d8857710da)) (q (w 0x1ee446c829d05d6 0x1eb46b987b50f76 0x29541598343057a 0x10c75e486d83e6) (w 0x214a436c86d150f 0x24023eecf8d0fba 0x1f7476e8f73183a 0x198c3f881e10aee))) (q (q (w 0x1f7646f88fd10a6 0x3dcc2bb8ed51f19 0x2054396899d0e92 0x214c10187dd0bda) (w 0x36cc48047dd91be 0x23f43f887231ee6 0x3dcc3a44b1f91be 0x17b440a872d133a)) (q (w 0x1f741118f8d163e 0x21b477683071dea 0xaec4bf82eb0406 0x7cc52a82b30686) (w 0x35cc43987b08fbb 0x21b642987ad0f72 0x1f4c3b084df1efd 0x1444284850f0e0e)))))) (q (q (q (q (q (w 0x29d2288c5890b16 0x393a4cec4c513e6 0x26741f1858b0a22 0x2dca288c8531f6e) (w 0x106c2c585510a16 0xd6c1f18a490b12 0x208c40687e9133a 0x14443ec87f71006)) (q (w 0x7f443680431f5e 0xaf415d829d0da6 0x14a452a82b30686 0x1f742b888530ae6) (w 0x1b441178fac8a23 0xaec6f446d18dba 0x60c24b86a08da7 0x1d84392886b1306))) (q (q (w 0x142428785830fa6 0x1bcc549449789ba 0x116c22e85c90dfe 0x125c30686090b0a) (w 0x26741f18a490836 0xa74369830703fa 0x125e1a182bd0576 0x18241f1845f1ca5)) (q (w 0x8bc2848fab0c1a 0x1c0c3ae87d10fde 0xbac31386d1092e 0x214c1a182bd053a) (w 0xd0c15e829d1f6e 0x3d9c3a4422f90a6 0xf2c03180750162 0x7f41ad899d07c6)))) (q (q (q (w 0x25ec40687e90dd6 0x86c436822f0fee 0x25fc2888223043a 0xd0c15e82bb053a) (w 0x15c42b98a550566 0x1ed2117c1f30fba 0x214c117881d1cb6 0xd0a117c7dd0ae2)) (q (w 0x8bc4518a550eca 0x1302159c20303e6 0x15ac26a8c23131e 0x33ac0ff8ad9147a) (w 0xacc15a82bd0672 0x8bc451856914aa 0x15ac42942b383e6 0xacc1178569150e))) (q (q (w 0x1fc422e8708845f 0x308c52283548567 0x15f445f88bb1482 0x3eb224bc20309aa) (w 0x16c44e444dd948a 0x1d7c25785051496 0x2a142398a7108f2 0x7346bb84dd1afe)) (q (w 0x70455a84970aee 0x7cc11782bb0686 0x1ee47bf86fa892f 0x2ff42de829d0f5a) (w 0x8bc19f82bd0682 0x144624e88c48a1f 0x383c28780431dd2 0x3e2a287c22f092e))))) (q (q (q (q (w 0x214c7768577046a 0x125c70783410a1e 0xc247c8450f845e 0x8bc70784970a1e) (w 0x143e488870a892f 0x272420185b11759 0x127476f848f0986 0x13746bf8a8508f2)) (q (w 0xd0c0e08ab504ae 0x15cc0c582bb1aee 0x137611781f3092e 0x1fa43f08c9b0e01) (w 0x3df467445838fca 0x172640d880d0dd6 0x160c2e4896f0a1d 0x1fdc74587f28a1f))) (q (q (w 0x2f2c2de88530a1e 0x143e10c82030482 0x280c2ea8db517fd 0xa7415e850f046a) (w 0x15c42b9833f0682 0x80c11781f3092e 0x292c2a2450f89ba 0x2be42da8643145e)) (q (w 0xc24753817d1462 0x7cc24b84dd0a1e 0x2e0a0bec22f1c1e 0x34dc5188af9093a) (w 0x383c0be892f1146 0x32a20bec1f3045e 0x1fcc3f887ef0a92 0x7ce31487f90fea)))) (q (q (q (w 0x8be306848b0d49 0x1ec2245c5bf0e21 0x1ecc3dd87b51f4a 0x13762b987e8892f) (w 0x46a287c56f1be1 0x23622c1c4c51a36 0x15ec3d545c98aea 0x1a866be83428c53)) (q (w 0x1eec3dc8875053a 0x10c3d88cb90f6a 0x37c42bc817d1be2 0x172433346d182fa) (w 0x214c368817d1be2 0x8b41158c1a8da3 0x23b2369c343067e 0xaf435046dd860e))) (q (q (w 0x5f46f885790da2 0x1a840be850e8d43 0x13ac00c834c8a1f 0xd360b286ea8033) (w 0x1b8a350c83b0981 0x37f2368c8090446 0x8644538ddf1f4a 0x38323aec22b045a)) (q (w 0x37f419086090a12 0xac60943219e36 0x3bc14c81c112b6 0x366c0e08dd48ebf) (w 0x1d940c68f4a8ecb 0x19ea3eec343067e 0x125a33dc2030eba 0x236479244978086)))))))) (q (q (q (q (q (q (q (w 0x1fa224bc219092e 0x2054375831d0af6 0x8c424b88231036 0x1eca24bc7dd0432) (w 0x10c3db87b51a7a 0x32c5ac84ec8ebb 0x366c12e8193051e 0x1d74333425d84da)) (q (w 0xa3e78d88d905d6 0x3784265825d1089 0x208440e8817101e 0x142c45b425d9e36) (w 0x3bdc0c984eb0a1a 0x17142e183af03ba 0x132c31d863f0a6e 0x20343dc88150a92))) (q (q (w 0x1dc43ec88031036 0xbac12e828f103e 0x143c78d88d9067a 0x1dcc49f425d892e) (w 0x1ed467f87b0851f 0x199c02187bb0f6e 0x3c6c12e829d11b2 0x97646c8f1b1eaa)) (q (w 0x18ea1d7cf93127d 0x13b6175849795f6 0x8642ef450b867a 0x236426a850b0a92) (w 0x1eec3d9854904ba 0x2364333850f0086 0x2d22285c8d91ea6 0xbe424b450d8bfe)))) (q (q (q (w 0x152428685868b87 0x14362f588070432 0xcf41758549092d 0x17ac40788070a1a) (w 0x236426a850f0a16 0x17ac7da449784ba 0x236424b850b9012 0x19ec1478666892f)) (q (w 0x125c15a88d90a1e 0x166c17b84da8a1b 0x1b2431d42f78ec2 0x37c42a485eb05ee) (w 0x203c3d88807114e 0x236410c850d0bd6 0xbde24b82b504ba 0x135428784ed0681))) (q (q (w 0x152417b825d11b2 0x136c73587b289b7 0x136e46c84d711b2 0x1c941a083071c19) (w 0x1ec440385490b86 0xbdc26d85eb101e 0x97446c84d50a1e 0x142c24b82bb056a)) (q (w 0x170c39642f791b2 0x136e46c8f54892f 0x1ee446c84970a1d 0x208c40d88150a92) (w 0x37c42728e3a892f 0x1ee41a186d30432 0x1396411881b0a92 0x18c0338f690e91))))) (q (q (q (q (w 0x26646f884ed9be6 0x2c3c37583410432 0xad415d897b060e 0x205426d849709ca) (w 0x97417b880d0f72 0x2aaa12ec50f09aa 0x704189826d0aea 0xcfc1a18ef703ee)) (q (w 0x27e418942f784ba 0x15d419f822712ee 0x3a62113c25d05ee 0x3c6c14e87b70b7e) (w 0x10c7a64227844e 0x3a6c2c24227844e 0x20a441586090b16 0x89c26b42f78a12))) (q (q (w 0xbda113cf1b1db2 0x115c22f84c507c6 0xd5222fc5eb10e6 0xbdc1bc8aa10816) (w 0x115c262895307c6 0x20ec55042f790e6 0x2e3c24bc4111456 0x89c26bc50f0ae6)) (q (w 0x21043da422784ba 0x63449144db9012 0xc0c2ba876489cb 0x974113833f0686) (w 0x1b7422f8df08a17 0xa743d886fb19d6 0x8bc22b871688bf 0x89c78d845f0086)))) (q (q (q (w 0xaec15e82b5053a 0x3b6478d8fb50a16 0x1d941168774845f 0xcfc1a183070606) (w 0x1314344834088bf 0x18341908457060e 0x117c14e82b50576 0x3c6c117881d1bc2)) (q (w 0x332436c422f844e 0x33ac3d585090472 0x142190c2190f62 0x75c08e8053072a) (w 0x396470f809b0792 0x3f462783e902ca 0xa6437180930486 0x1d40e082390526))) (q (q (w 0x1c1c3f08e0d0e82 0x37c419086271082 0xc0c1758f93075e 0x1461a18219067e) (w 0x20243da85eb1e01 0xd0c4bb875f00a2 0xbda028cdf11f26 0x2d5c67740538bd6)) (q (w 0x225438b883b0962 0x3834183834103f2 0xa746f8857300a6 0x15d415d82bd056a) (w 0x14414784db0a1e 0x15d42878573044e 0x1bb2028c25d045e 0x8643ba82391992)))))) (q (q (q (q (q (w 0xcfc1a189770606 0xd0468586ec80a7 0xaec6f48307161e 0x20746f087eb00a6) (w 0x89c117857300a2 0x10c792405184ba 0x14441187b90c4e 0x204a028c25d09ae)) (q (w 0x17a47908c430c0e 0x24e52e8cd080a7 0x3e0a029c0531e91 0x1fac3a5809b8bd2) (w 0x3b642bb80531042 0x89e15d8bc480a7 0x3b32117c4110911 0x352c367873d07d2))) (q (q (w 0x1e3436c425d8e86 0x16cc27e845485ef 0x10447888f130516 0x117e2b885770643) (w 0x135e77e89591885 0x136e386815f0e55 0x37c42bb84d71e75 0x3b641d78ef70326)) (q (w 0x3e4c19f83430432 0x140a1d7c0510a1e 0x29dc6988d0d0192 0x135e5d580fb02ae) (w 0x3cea029c0531e39 0x1d46f9450b9db2 0x377c6f58ceb0a1b 0x171610c82350b87)))) (q (q (q (w 0xfec524883b1471 0x12402284908bff 0x14140588449012e 0x149c2ff828d01fa) (w 0xd044be81fd133a 0xaec15e82b50b8a 0x135c26c85771be2 0x14426b80530a16)) (q (w 0x37c428783af051e 0xc4a029c0510ae2 0xcfc1a181f71d42 0xa3e17b87b2851b) (w 0xa3215ec5710641 0x143c029828d88be 0x14e028857900a2 0x1dfc0ab81291225))) (q (q (w 0x204a17bcbab01f6 0x25041478df31e52 0x88c374428f9982 0x3d146f8828f1eea) (w 0x250476c85771e3a 0x37c4287805305ee 0xa3e028857100a2 0x83e637820f19f1)) (q (w 0x3bcc19f83030125 0xbdc4a082271db2 0x2c3c6f8850f00a2 0xa6a049c053051e) (w 0x6bc1b88d671ede 0x56c4898b5d16f2 0x3e4c3bf81570252 0x2bb4564428f81f6))))) (q (q (q (q (w 0xbde28284470892 0xf8c08e8e1f1f65 0x12c402c84c30292 0x112c230883b01a6) (w 0x236417b84fd0b62 0x3c9c70540598486 0x3b0470542f78f76 0xbdc02c87b50643)) (q (w 0x3f42bb8b331982 0x734106829904ae 0xc0c10c81a9156a 0xd0c5a382eb060e) (w 0x37c41478571067e 0x114c4a98c7680b3 0x143c22f8058841b 0x8642e1405980a2))) (q (q (w 0x2c3c19f83430606 0x2c3c1078577057a 0x15c414780591aee 0x1442878df10126) (w 0x14e028857900a6 0x1bac7728db31d8d 0x15dc3a487e90c0e 0x1e2c40d84d7102a)) (q (w 0x16641187b9044e 0x162049cbab14ed 0x14c028850f0ae2 0x83e11184ec80b3) (w 0x143c028828d00b1 0x1bac7728d77184e 0x15c440a87b9041e 0x206c028850f0f16)))) (q (q (q (w 0x146028857900a6 0x14e78d8a671e5d 0x14202cc2b5186d 0x15ac2878f7b00a6) (w 0xaec4cd405380a2 0x263c564420f831a 0x3e4a146c4111f36 0x15a426a828d1e1e)) (q (w 0x14e02880530a1e 0x33ac4bd8f4f1c19 0x228c029892d00b2 0x14e028856911b2) (w 0x93c34980030345 0x14a001c1770d0a 0x1442b780510ad6 0x14e15d84e480a3))) (q (q (w 0x1d0a0bbc49d1a81 0x12ac1ec424f89c2 0xa3e4e785e3084e 0x5f47bd893f1d0d) (w 0x14244ed42bd9be2 0xaec6fe8e0d12f6 0x383c19f8219053a 0xaf42f08f1b0682)) (q (w 0x1d941a142f780a2 0x33ac5a08cd0875f 0x3dec49f83af0576 0xaf42f082f7060a) (w 0x37c40be80511e36 0xbde24e8f9a857b 0xbda1d7cb231555 0x34443a042f78822))))))) (q (q (q (q (w 0x16d21ecc7450e92 0x117e5e583eb1462 0xbda1eccd4b07b1 0x135e208849d15ba) (w 0x130a270cf71176d 0x22ec3ab84671182 0x5f426a857d16d6 0x13b602882bd1be2)) (q (w 0x27f4389816b0d9d 0xc2c26b450b935a 0x1447c9833f0a1f 0xaf46f8817d09da) (w 0x130c52481fa8b87 0x175426b84b30c9e 0x13b4707834108be 0xaf42e182bb09c2))) (q (q (w 0x143c0288df102fa 0x13b42e182bb09c2 0x1446f8817d057a 0x117e7698736857b) (w 0x135e675862b19a1 0x202c270c62b0f61 0x143e31587b489db 0x18ac3dc45c39032)) (q (w 0xaca2f0c81f0b8b 0x178e65c8eb30c5a 0x25ea31fc22d0685 0x383473f8ceb1e9e) (w 0x383c4778d790cf7 0xaf602882bd0aea 0x228c707892f0cf5 0xaf615e80510ad2)))) (q (q (q (w 0x5da33dc06b1be5 0x3c820bbcceb0612 0x7843338f33138e 0x37c46608e81127e) (w 0x1f8c04d87428d0b 0x26e34288151026 0x13f40268f1908a9 0x127417b848d0912)) (q (w 0x3bac00946858822 0x5f470780931a62 0xaf411380511be2 0x12cc1858dda8127) (w 0x3d0c775809a8d13 0x15dc049893f02ee 0x15c47078e81044e 0x3432049c051057a))) (q (q (w 0x3ec5db84150a06 0xd042cb864e8137 0x5de259830b0986 0x5f4049809b0d0a) (w 0x14415e85711be2 0xaf42b582bd0af2 0x26e2848f868127 0x370a0bec0f51219)) (q (w 0x1acc37a82bd8562 0x4cc2474685915e 0x32c5d446c9874a 0x3bc07146d38536) (w 0x1d7660687aa81c7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2312447264809442618846977190068263),(3,14499438098204019736582),(6,98967590600839),(8,9187347844052834156712),(9,98967590600851),(10,657604719695413264),(11,138851822311333313209921278889463568990242),(12,160630559239963965466895492805472524238919),(22,6124994650490130194503),(25,954875282531164297),(30,14362869846),(33,516155),(35,12953313375),(39,12885680192),(40,9298276011972355948638),(41,1089977224978096297),(44,106115154485405),(47,66498447057536491931697290),(55,14362787926),(57,355820107844632593),(65,117658281451606),(71,96217938968721),(73,1116998822741934174),(74,963870386419859607),(77,4722911480553876947000),(81,1085473625350594713),(82,114910240563337),(88,53198934853679317580349574),(92,37178785865093753489162280),(113,6752197464743073595478),(127,65289927304997658451706002),(129,563012082808250445),(131,4612231017211802509404),(144,4169243409676597714961),(158,121508115734677),(161,121508719665298),(169,139104865894553),(187,139103925969053),(189,91819019944070),(190,118761685704851),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(200,136905372704925),(207,76473745650166568704188588),(209,10847144912192706764806),(216,616564265785070719723181252782),(217,7896071250343319298097),(218,55919534564749182701256838),(219,121506236194840),(226,563012083009781840),(233,1802321),(237,2170465435547780508135207559380998),(241,9298275992726473170974),(243,1121523862846480534),(244,95669055742090),(245,128654404575370),(249,623994928667409467765816999978),(253,8855504605810728960144),(256,16711909580),(262,1040450275608526998),(263,9298244486774964691100),(266,16980476092),(274,123616834470152191827386402),(275,1089998116370178217),(279,133605428486346),(294,1121523314298642585),(295,8633859939695872688142),(296,806211407535628314),(297,9298249001915302977622),(300,100067639189650),(301,133053122248883),(302,5111761502068839147028747504705566),(303,16711909521),(306,553991138517336086),(318,136905573802137),(319,21270122681179676152408391236133847066),(320,599235523086565988750905950352),(321,14765252765),(326,623996742166783317106400411804),(327,76473708779200819280601268),(328,828762947891413043),(345,8634040080387332194393),(350,4464621008332886638617),(360,2040016),(364,16980517009),(369,16711811229),(370,133055269265494),(371,7896075755594160406614),(372,549471593488007194),(378,16980312264),(379,76473524226176843710185628),(381,4612230989720588820512),(390,1139547611231649980),(394,121510599254173),(397,10603733055),(398,4612194984014454849553),(399,133056678477902),(400,72544182757539843632652302),(407,136355683942519),(422,9150233644879191466009),(432,9298212917591000186938),(434,783705505234690097),(435,7674777890850203615367),(456,127005807689782),(460,1486246156249423882),(462,36574175471427834958241839),(471,8486331036855090684078),(473,95663820357678),(475,121510599155912),(487,7969961829225159319755),(490,136903694032953),(492,5030631862445306645718330331488286),(493,7933032281490435760271),(495,1116998270905163831),(501,124806650757288),(503,116562259992721),(505,2515288693821595256373964144181282),(515,1522279351851835410),(527,103916131229862),(528,76473745663680668939780273),(540,35063091947850996377903154),(545,134704738697416),(559,133051511169054),(561,136903762043084),(562,119311441690777),(567,2072730),(570,136903761952921),(574,75264524470952838343073969),(581,9297843626821280489496),(586,297137347494716228791800496162),(587,8966176092193541439688),(614,194620672491619),(615,194621209395299),(616,136355885244595),(618,15705358563),(619,1089970077414260859),(620,16242262243),(621,8928926776787827171359),(622,136355213410382),(623,2535600817311215543840439949131810),(624,126452092526694),(626,1089972277175771305),(630,133056343007334),(641,1040449725516800150),(645,711654513233231905),(646,3947959048583220944927),(647,131949650665584),(648,16980123821),(649,13282196222757367775272),(650,7600842272124739649670),(658,6789226074074862731402),(659,1117024664621293736),(682,3800308532600855978026),(687,139102583398486),(690,1135037413930541228),(691,1053959974374162527),(705,65288783417697960520188038),(710,139104395927761),(714,139104932995265),(715,130307833077937),(719,14094540954),(721,9039454100151123853394),(723,626472924366146514227314466984),(724,11327998198126752551818059643479550248442963230754),(737,133057014095984),(738,136347697217651),(739,1035941169831927866),(740,16912867451),(741,1089998668676251814),(742,16712081628),(750,1121515068766740661),(751,544997684567400496),(752,136355683197048),(753,9150639020530688024665),(754,1135041812513890484),(767,118211526967441),(768,10671595670),(769,2596457951153937278612136033460272),(771,4612194984014454841361),(775,38690090632502035968614432),(784,4612194960923368480800),(788,11744690234),(791,15053101678128404447290),(796,9187577558973267247304),(799,106115221545129),(805,8929151952371149299727),(808,9335174029561348661427),(826,117570471193471488694116358),(827,563012083009683516),(828,14315123789751604543522),(829,3947959048583220944913),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,3318029),(834,4868253719796054703968757376999456),(835,14794739135668052885538),(836,9335169527058481447069),(837,14757953772949051621434),(838,3187043),(839,120960171851915),(840,3186983),(842,968374535870169230),(843,963869287847886934),(845,711649014735487006),(846,14315123807345938333762),(847,3285347),(848,14765711564),(849,15052993570294320398402),(850,9150675058121249792105),(851,3187019),(853,3187027),(855,1035908187906162790),(856,1089951383434608754),(857,1080944184179867760),(858,9335147005214604058805),(861,4169256928722756689952),(862,702641815480746012),(863,37783396402900702108844057),(864,8855139778499468304443),(865,1116972981198831736),(866,1053922586415644778),(867,562985691509096496),(868,120960171892875),(872,8855473062466562695215),(873,1089987120582672534),(874,515043509754858295831762706571),(878,106114617548957),(890,684627416971264024),(906,4612167936026263920666),(907,1769629),(920,396364600662482975),(921,100067236364351),(934,101167351849095),(936,819735405792378934),(938,120960239370393),(939,14228791503),(941,73449696845934305800806534),(942,133054732394574),(945,8966198589848968142992),(947,122408203798455938494070850),(949,222109000089699),(951,133604085973038),(953,118209916428351),(954,1135006073687965820),(956,11677458478),(959,100615985537171),(960,9150404801458388541468),(961,9150639029324163661929),(962,1099011915244781735),(963,76473561092630748780134556),(1014,16980582545),(1042,133605160050886),(1043,864786795631353905),(1046,14832836817),(1047,101716839293074),(1048,968361341193633816),(1049,2287612463763440263185),(1050,4722659247634904252433),(1051,4353895526037841174575),(1052,38689795484596856347164689),(1053,14564384972),(1054,4464539943539661078553),(1055,8486326530506415587462),(1057,36574286196933771584348221),(1059,129207381934287),(1060,100615380738099),(1061,119311240405195),(1062,810742502202335366),(1063,1139516820879220912),(1064,126458199482487),(1065,136354878636151),(1066,1121529914053157077),(1067,136351656632407),(1068,136353804632183),(1069,136354878374007),(1070,1121515066820534441),(1071,623996742129952889802278699058),(1072,4353697344013394558998),(1073,11677474879),(1074,2535603294400404433204096216662081),(1075,1135043461982617785),(1076,4722659249833927499793),(1079,118211527385238),(1080,544997684231585830),(1081,38690090871220856651710520),(1082,4612231016111619637304),(1083,101717040849042),(1084,4612113896130075885600),(1085,932356186828955793),(1086,1802394),(1087,1139547611231568050),(1088,4722659249833994616863),(1089,963883579619401744),(1090,1121502420356202632),(1091,13960290457),(1092,851266649557827642),(1093,16175005903),(1094,118208171548814),(1095,118208171557017),(1096,716157013415608374),(1097,963850593868234838),(1098,117110606110860),(1099,968361341327933576),(1100,1121530461325631671),(1101,58335135439958580807794768),(1102,8929151952371149840465),(1103,6752269523437428572296),(1104,4722659249834732945440),(1105,132504104657065),(1106,16175005897),(1108,16711885004),(1109,1139516819134120076),(1110,1134987379708313724),(1111,864771402066083904),(1112,80273610948666),(1113,1135011022027235484),(1114,1135013221318951068),(1116,116562259992780),(1117,16980312271),(1118,14832771279),(1119,16980238489),(1120,16980353224),(1121,8486326528306385674374),(1122,139102986444973),(1123,139102114128026),(1124,6825826766117115576342),(1125,36876591447820373215297586),(1126,3948031106177258872846),(1127,990910129616052427),(1128,1135024764445753439),(1129,117661569892447),(1130,601702334265841999153923293240),(1131,87421510361227),(1132,16913350779),(1133,963883581632667694),(1134,139102785274066),(1135,1135043459901522039),(1136,1139544860908986573),(1137,9298249016208954138736),(1138,133605160050838),(1139,1117005969500332110),(1140,100067303014454),(1141,869295344068010120),(1143,139101174358189),(1144,133605830877331),(1145,1040432131183337622),(1146,1769672),(1147,113810125045899),(1148,819739253143093302),(1149,139103993176218),(1150,136353804116026),(1151,563016481593065532),(1152,1117010365936230430),(1153,119309226680439),(1154,96217939001483),(1155,87421711753363),(1156,1139547611231617208),(1157,517946946456313882),(1159,7084265876919165763648),(1161,824241204979908742),(1162,788217356300238987),(1163,932341340804694166),(1164,1117025761380720704),(1165,614076294640081489209449775166),(1166,1139547611231699122),(1167,10671538323),(1168,136352327803005),(1170,1135022013384884302),(1171,1139547611231748312),(1172,136352327802993),(1173,1769553),(1174,132504104575133),(1175,139104395731117),(1176,8523265060698026549423),(1177,136902151168153),(1178,963865988372881454),(1179,954867036932235413),(1180,120960776265931),(1181,8154433764214355206280),(1182,927837191353917486),(1183,11678236735),(1184,10603716655),(1185,120960373612683),(1186,1134992872366907451),(1187,8929282598548698480847),(1188,1035913683047817277),(1189,1089956879381569597),(1190,1117005967889727583),(1191,1117010365936238687),(1192,4722659247634971361311),(1193,1769677),(1194,927821796849270862),(1195,8929278060856559296542),(1196,355810761995763743),(1197,1035923583082487942),(1198,133056343752823),(1199,1035914786183626779),(1200,38690238458686994794610744),(1201,1080981572138434655),(1202,4464503913093844484121),(1203,4611978786491785805853),(1204,1802441),(1205,4280162597888548659282),(1206,1116994424628682904),(1208,14765203601),(1209,2039953),(1210,37783396483988588099002448),(1211,12953518253),(1212,38690238463189494776291420),(1213,1116991675178483832),(1214,1135011022362738844),(1215,12953493680),(1216,968389382498336903),(1217,4722929492202868924445),(1218,3947882487389488463886),(1219,2028404384168011861222355525255174),(1220,6789163014883785252999),(1221,32342270848831749764554766),(1222,1040449725516931207),(1224,37783433413511580656222258),(1225,9150454358654328406168),(1226,118211594494102),(1227,711652309847171095),(1230,7674638260566769148044),(1231,35667111987164711735386134),(1232,4722911482202070376473),(1233,563009333425307708),(1234,133605831123098),(1235,3800308532600788828174),(1236,38690238463189493366611997),(1237,113810125013127),(1239,309521584070567438007828676663),(1240,544971292731113504),(1241,391843957598208031),(1242,950327147246575638),(1243,38688024583653332080656413),(1244,3505174140419945267229),(1245,626464155521374663467902369824),(1246,1139544862318485724),(1247,7084261359569871495198),(1248,36876591447815424003498039),(1249,1067423488014942256),(1250,95669055742111),(1251,4169243409676597600270),(1252,139102315430088),(1253,4722659249284238778385),(1254,1135007169910759478),(1255,1117027414004408500),(1256,463901001410535438),(1257,9187568541327712297144),(1258,1121517267454648523),(1259,139104060407989),(1260,9335169527061367455956),(1262,1103514963975757970),(1263,7121204400513036157064),(1264,553978492321464352),(1265,116010692018355),(1266,806231205188165770),(1267,126458199982199),(1268,12416393279),(1269,9039481123398356762680),(1270,1769679),(1271,132505916866767),(1272,9150548930945954291766),(1274,4169392038360845123601),(1275,6825826766117115674646),(1276,1080970025589129360),(1277,1080959577744744497),(1279,1080943079768596527),(1280,4464621029226829250616),(1281,16980541628),(1282,515043509754858294182025461899),(1283,1116998273120706712),(1284,9298276039463032750258),(1285,968389382498779286),(1286,968387733029568659),(1287,864749956622573611),(1288,7084252354570109820987),(1289,118211393167510),(1290,1090000867967975594),(1291,576525630670880827),(1292,106115087360146),(1293,1859759),(1294,1810632),(1295,133605092835482),(1296,563012083009585200),(1297,2028404386284037923462673126735878),(1298,38690090871222506590363704),(1299,14832836808),(1300,1769685),(1301,15772303565),(1302,316949224417054773988259455001),(1303,136355885326525),(1304,98968060395688),(1305,14497259731),(1306,995413729243398294),(1307,936862535503896711),(1309,1139547611231781084),(1310,16174973137),(1311,7600878300365559554063),(1312,136353804820632),(1313,626470204061646434574234353836),(1315,10671513742),(1316,14228791441),(1317,14765686987),(1318,136905573990569),(1319,7896134285344537362527),(1320,7896026205551489368087),(1321,139104060407869),(1323,6715398548333900587023),(1324,139104060383445),(1325,14765629585),(1327,1099011915513651410),(1328,4501275802401184669725),(1329,136903627784342),(1330,1053963273178300620),(1332,4464404833902378024992),(1333,4501537040869876047934),(1334,563012083009732682),(1335,119310703460505),(1336,14564294809),(1337,1089992070667092180),(1339,69823399006950929938382982),(1340,10671595662),(1341,828762947421692051),(1342,12952510513),(1343,1035925232752582790),(1344,139101174431901),(1345,3800425643785434161174),(1346,100616656593031),(1348,9335147007963584700620),(1349,544997684231815238),(1350,9335169527060293624013),(1351,932332544376094859),(1352,128657222754390),(1354,111611101790347),(1355,118761685926023),(1356,133605160050823),(1357,139104597115068),(1358,5111598070406463628974812142354464),(1359,1802329),(1360,8486475169637500305608),(1361,1116992773347090489),(1362,9187577558973267239112),(1363,136903963369680),(1364,623996742240588306150480822446),(1365,8486331036855090659496),(1366,4353827965996116467737),(1367,15906521293),(1368,15906570445),(1369,864786796167815192),(1371,950360688727310483),(1372,1121529913046130869),(1373,1121530463808970968),(1374,1121523865061335251),(1375,11677458487),(1376,1121530462130938039),(1377,1080992019110232231),(1378,3505174140419945242649),(1379,1139547611231625431),(1380,9298276039463033012434),(1381,544999334170386520),(1382,9187514494833246453960),(1383,508950193568473105),(1384,508950193300037649),(1385,139104530301141),(1386,468430992672743503),(1387,16443474133),(1389,4611978784841914384401),(1391,1135041812513849533),(1392,139104597409992),(1393,1040450275608510671),(1394,4464621008333423632416),(1395,10671538315),(1396,534855082600846817326495563855),(1397,968374535870177414),(1398,14497259677),(1399,9150404794861318774800),(1400,4722915973707069898807),(1401,1035943925054292115),(1402,562985691509030944),(1403,120960037634187),(1404,133605831123122),(1405,133605831139445),(1406,16980312272),(1407,38690090632502035968426009),(1408,4612194984015327404061),(1409,9335151511563212128465),(1410,9335151511563212128460),(1411,977398780709626015),(1412,65289816507438526236926088),(1413,1067423488015138896),(1414,990879339733221515),(1415,106114483200145),(1416,66498742214450520209424524),(1417,120960373629133),(1418,544983389170819097),(1419,282281160218219458583758716934),(1420,13758603409),(1421,4612194977416445403153),(1422,15704481907),(1424,8597223194669492920498),(1426,136905506873549),(1427,15906603213),(1428,1139547611231649997),(1429,38690238463189493366661149),(1430,42041297813759992265004813484311380000),(1431,120960373629135),(1432,9187564034979104710865),(1433,828762946549137542),(1434,4612231017211802476632),(1435,87421241925767),(1436,8486475169637701632200),(1437,391232578466561740325857394718),(1438,6825871803763126566944),(1439,1085488470569894092),(1441,4612235521361185693756),(1442,100615985414279),(1443,8855306451275415355536),(1445,76473745650166570851860680),(1446,1139547610761756872),(1447,14764630091),(1448,616559428347356915480281186364),(1449,1139543212648267957),(1450,66498926681891257304948876),(1455,972895731106177177),(1456,9335169527061367455961),(1457,132504104698001),(1458,968386083359547545),(1459,824258249557745814),(1460,76171477315286115515269330),(1461,1139544311555875029),(1462,972895730301067417),(1463,1139544311555596466),(1464,1139544311555612853),(1466,103915527168138),(1467,343045836833112709593250365733031795179612),(1469,968390481809039495),(1470,1089992070465749194),(1471,133056679297229),(1472,1139542662825058485),(1473,16175038676),(1474,1053957775351300234),(1475,65588948625576935450746905),(1476,139104395919567),(1477,16175038679),(1478,2072792),(1479,16309215433),(1480,7600923328665922953231),(1481,38690238206446927184388125),(1482,1080981022718935184),(1483,16711811276),(1484,14832697501),(1485,132504104665233),(1486,1040450275608092807),(1487,1139539913106366621),(1488,1121523865061089449),(1489,76171514204260216671379655),(1490,9187473962985214648456),(1491,1121502422705299632),(1492,1089971726278901906),(1493,1089998115698892935),(1494,76473229078266168074403995),(1495,1040450275608289415),(1496,136902151110809),(1497,9298280542513307295960),(1498,9298280542513911234761),(1500,133605428011155),(1501,9298239962829606625341),(1502,76171514204260216671445193),(1503,1135044011537080521),(1504,136903627743435),(1505,623997044361407791259610415304),(1507,139104597278893),(1508,9335174029561080512725),(1509,1139544861915488429),(1510,9335169527061300281544),(1511,136902151209143),(1512,1094493471136735379),(1513,1121529913046376658),(1514,1094493471136465043),(1515,103916064104594),(1516,7379494858986439647366),(1517,120960574505107),(1518,106994436554917855330123818),(1519,76169927045596515364372512),(1520,8966090515553747280019),(1521,100615985512595),(1522,133055269953741),(1523,136905439781066),(1524,1094493471136932041),(1525,10603716638),(1526,1139547609419415733),(1527,941321049181347888),(1528,16443580632),(1529,16980582608),(1530,1139544311153000629),(1531,8634067137725399154892),(1532,1121523865061171369),(1533,16174973133),(1534,9335151511563211866289),(1535,2072784),(1536,136903761993935),(1537,76171514204262965718819000),(1538,76171514204269013099806900),(1539,1121523863249158325),(1540,100615985504398),(1541,138554572234864),(1543,972895730904776839),(1544,100063947743286),(1545,118210788794518),(1546,1117021362126258219),(1547,4612230989720387452953),(1548,2535600816101219682461846952345634),(1551,38689795484596856615723040),(1552,819754099772031030),(1553,133605831155925),(1554,129204830912566),(1556,1139544860908757171),(1557,14765605011),(1558,1139544860908757149),(1559,1035947225669755031),(1560,14765645969),(1561,106114684625049),(1562,139101174407321),(1563,106115221594269),(1564,7121294492848293650486),(1565,6825871803763126665264),(1566,4612231017210392829981),(1567,38690238422652148917952541),(1568,869296444452053046),(1569,1117025762320244814),(1570,508963937799643153),(1571,119311106113690),(1572,4501487493026295537711),(1573,9335016377732847435862),(1574,3505174140419878133785),(1575,98416425255046),(1576,1094498968359321746),(1577,14429708435),(1578,8486470663288824971407),(1579,8486470663288824971398),(1580,8486470661086043594886),(1581,133605831139506),(1582,133605831139509),(1583,1094498968694866066),(1584,4612194960923368357905),(1585,1040432681274695830),(1586,74959009054183119290556448),(1587,4169392038360845066257),(1588,5756032705081943482384),(1589,113811735699591),(1590,427877702755024928),(1592,136355684163703),(1593,43435205845006),(1594,10671472779),(1595,1040449725651321031),(1596,73148498413213370851410054),(1597,8855491110951476633678),(1598,1080943079298834479),(1599,2914864813214439620625),(1600,134706416558269),(1601,481918149437308975),(1602,73148498413213370851410063),(1603,1040449725516693654),(1604,508942495175229454),(1605,941308952808382478),(1606,139101778206877),(1607,824246153117778006),(1608,8929188018007714250898),(1609,963870386017198219),(1610,6752224487990373728342),(1611,3505174140969902538784),(1612,8006828266634064593036),(1614,8523224525001234464906),(1615,9150512902143969075257),(1616,562982392705753130),(1617,121510062317725),(1618,121510532079773),(1619,14497251535),(1621,139104932798671),(1622,3505174140419945242641),(1623,4612231017210594394168),(1624,136903963386063),(1625,16711909583),(1626,1035947225669755014),(1627,87421711663243),(1628,1117010365533331514),(1629,9335174031210683580598),(1630,9187577560622870315190),(1631,7600770206281880879162),(1632,927828394320977935),(1633,1121515618052587615),(1634,463918595744325646),(1635,13758972058),(1636,4722875446807444717585),(1637,12215107647),(1638,396364601467789343),(1639,15772262554),(1640,1089970077414260850),(1641,927828395126538267),(1642,1080950782457413659),(1643,1135039056150757441),(1644,134156727894231),(1645,594280739692173386338611576846),(1646,118761417474251),(1647,136903225057464),(1648,73147133340642768407642226),(1649,7121253958802984001682),(1650,75264635363083714307678375),(1651,120960373588143),(1652,4169428079254035374094),(1653,98967590600762),(1654,819754099772031039),(1655,112712559599764),(1656,12214329375),(1657,96217938968711),(1658,96217938993287),(1659,10671562899),(1660,810742502202261534),(1661,75264598406562216347639958),(1662,864790096045736000),(1664,9298276039463032791218),(1665,136904768585912),(1666,136904835604649),(1667,16443400371),(1668,4353895526038982221862),(1670,100616455315603),(1671,8486466149785069477952),(1673,134156727500975),(1674,968370137823658119),(1675,833262149740863630),(1676,87421577379898),(1678,968374537145409671),(1679,968374535870136454),(1680,118209782210694),(1681,4722875446807444709393),(1682,100615985512601),(1683,819751349247926335),(1684,73450730012249808406995078),(1685,91819892392071),(1686,450663373493067593852149555342),(1687,9187532497135450030186),(1688,968374535870103697),(1689,9298248963432396005392),(1690,8006463455270622101560),(1691,1974499),(1692,1139547611231781052),(1693,8486321992267675230262),(1695,6715263404610951700495),(1696,5132063721132004319691746017968301),(1697,6789199049178161004692),(1698,128656686178451),(1700,136902151110825),(1701,8855148803289835233310),(1702,8633787863964255625246),(1703,139104865894636),(1704,127004197077022),(1705,139104060244156),(1706,9187577558973266985127),(1707,129207381500043),(1708,932325396946477086),(1709,4464621031976145002543),(1710,914317596245057682),(1711,132505916866772),(1712,9187577554575019221164),(1713,517971138665267270),(1714,1117024664621359272),(1715,131957033476281),(1716,562982392370028573),(1717,138549069307934),(1718,1121502422369714342),(1719,128106997809320),(1720,16174882969),(1721,1116976276444995642),(1722,594258976039088327015111786526),(1723,106115154387089),(1724,106115154436265),(1725,14497251528),(1727,118760209195161),(1728,1121523865061171383),(1729,1080981022584717456),(1730,16711614617),(1731,12282224787),(1732,91819892498566),(1733,1103483076057931942),(1734,4612231017211802509372),(1735,972895727415115923),(1736,115462479495307),(1737,4722659249833994739744),(1738,8597218685024632193230),(1739,4612194984016132825105),(1740,1139516820946280621),(1741,1089972277175812262),(1742,14765719633),(1743,76473561182725833286451372),(1744,4722875449006535221265),(1745,136902151209113),(1746,1121514518809747640),(1747,76472675504764833776664624),(1748,8892199938323725557814),(1749,7121262966551994310710),(1750,1286298),(1751,120960843440335),(1752,14430109900),(1754,7822360836893427728552),(1755,136902151209141),(1756,1117019162029252638),(1757,14832836823),(1758,716156463526002742),(1759,76473265944725569427308700),(1760,87421443252359),(1761,508942495779250208),(1762,8929048386624566739079),(1763,4612235521359776063548),(1764,4353895520541424107599),(1765,4353895520541424082966),(1766,86871888846983),(1767,4612235521359776063517),(1768,76166828163743761809489949),(1769,1121521114201645228),(1770,73148498417721920294600872),(1771,9298194954321929101383),(1772,1094498966211616915),(1774,136902151168176),(1775,1053941280395296874),(1776,9298276032309361516649),(1777,75264635363083714307678358),(1778,101167351980179),(1779,96217939026059),(1781,927840490828922958),(1782,8486430115490425069607),(1783,549472143847800858),(1784,11677712430),(1785,481917598943272974),(1786,302093037177474016524588507191),(1787,1139547611231748280),(1788,481918149437243418),(1789,136905372475561),(1790,1080962878159519856),(1791,133056343490679),(1792,963853886832238615),(1793,468430990793433135),(1794,1053942371987087403),(1795,963857191876902935),(1796,963870386016215063),(1797,265738769448386574),(1798,1035926881885814886),(1799,139101174423733),(1800,3800277003555106447374),(1801,133605092442262),(1802,133606300901577),(1803,133605092892873),(1804,133606300901530),(1805,355825057190371342),(1806,391843957598109727),(1807,549472143847866394),(1808,57126467852216594332057647),(1809,3800421135787424604191),(1810,87421510344839),(1811,38688024583653881836462105),(1812,1139544311153205436),(1813,1121523315305357481),(1814,133055269232695),(1815,4501275802401721540637),(1816,1121529913448792245),(1817,1080969473349263407),(1818,70730646769417284110114830),(1819,76171181365643983679062064),(1820,136355549028417),(1821,4612194984015730008111),(1822,121510598779033),(1823,995414824928854044),(1824,106115489980561),(1825,13825065023),(1826,9150688561780017922200),(1827,106115489964177),(1828,16175046865),(1829,9187573050425635963059),(1830,105561371598912),(1832,96217939001489),(1834,87421711687819),(1835,98967926169768),(1836,549472143847866410),(1837,576529479699775547),(1838,4501523500931586908202),(1839,136905573728409),(1840,16711917785),(1841,4722659249834733010976),(1842,562985691509096480),(1843,7896075762190894997590),(1844,9335174031210683621558),(1845,576527830432333883),(1846,963856087935868955),(1847,14765621401),(1848,14497210513),(1849,118761282838673),(1850,14496800913),(1851,10537345169),(1852,126456051982451),(1853,4243021385370123362333),(1854,995364244709793852),(1856,16242262139),(1857,247607957310063223079140941863),(1858,129206978855007),(1860,128656685883470),(1862,16711885007),(1863,1121529912375124149),(1864,4612194984015327354909),(1865,14497251473),(1866,119311039062169),(1867,529893349396011804996387618959),(1868,614090803520804293638116294712),(1870,4169256928722756698144),(1871,120960776306895),(1873,136903090479249),(1874,16711803037),(1875,1139535513248047272),(1876,136904030412957),(1877,16175038609),(1878,1117021358501781547),(1879,36876185371726380062203933),(1880,9335106449725394845819),(1881,136355146326136),(1882,128653464657950),(1883,9335151511563211907253),(1885,15704498299),(1887,128655075270710),(1888,1080992560945946667),(1889,1135043457754038391),(1890,1135035759562022942),(1892,1080963428250927248),(1893,927828388549615631),(1895,1053968764628787306),(1896,8855364976073895190575),(1899,614087780320883600220469518383),(1900,16913416315),(1901,136351656632378),(1902,1117010369157455950),(1904,9335147007963584495797),(1905,1117024661198004336),(1907,8855473044873370263623),(1909,139101174341777),(1911,1135033564296872055),(1912,1117010365802012700),(1914,1117024663345487984),(1915,1089975026022015142),(1916,133056410042480),(1919,136354877857850),(1922,76473745663672969002844328),(1923,133055269953655),(1924,131957099815024),(1925,128658296496230),(1926,69521167673662056447795350),(1930,8523418197380820164758),(1931,15705333927),(1932,1022435325195247754),(1933,136355684073591),(1935,1116971880411979792),(1937,8671005660769378549894),(1939,1135035757279698987),(1941,8929264563804727033994),(1942,73148498539327906527953046),(1944,1117024656970113136),(1946,1080990362393010288),(1947,69519986946915757223903382),(1948,4501487472134567878682),(1950,76171514204247570341306537),(1952,119310837670039),(1955,13960315033),(1957,69520208325863988654358696),(1963,127003794472984),(1964,129202817450008),(1965,1053968771004162154),(1966,7637866378407462453382),(1967,1080990368768385136),(1968,1035945572509343772),(1969,1080992568866095151),(1970,10671497355),(1971,100615985438855),(1973,1094492917622554763),(1974,1117021358435156071),(1979,132505916874905),(1980,73148498413213371455422610),(1983,4722911482202070384665),(1984,4722659249834531618863),(1985,4722915986900672561183),(1986,4353679326865904680982),(1988,4722915986900672438303),(1990,1117010364996706320),(1991,15906685155),(1993,118209849516191),(1994,133050571644944),(1995,133051108515864),(1996,128653062004760),(1998,4169428079254035488785),(2000,3800421136337515962385),(2001,72544182901655031775617067),(2003,1040432681274564746),(2004,16175038617),(2005,1117010369292337304),(2006,74962256217145972794523792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2399824 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7e0f0824305d1 0xdd23b2c4a90919 0x1884411477190de 0x1f7607889168f1b) (w 0x16ea128c25118b5 0x2ada414c25715e6 0x2bcc63c482b8196 0x21161378c289083)) (q (w 0x171a435cd0f0f7d 0x37622e3cdd70c4e 0x189c3f5486d818e 0x35ac7658075114f) (w 0x23b61ca8e1a916f 0x387a486c0f51c25 0x2eba424c3331092 0x2b14380491188d2))) (q (q (w 0xf425b87210f56 0xa7415f82c5009e 0x15dc4698c9d0256 0x244600580091222) (w 0xc3248bcea51b99 0x325c1758945093a 0x1e1e5e387869247 0x3de248bcc6b122d)) (q (w 0x234c07b89110016 0x5bc4914911922e 0x1c843d586df06ca 0x11c027803d096e) (w 0x234c7b3812b1222 0x234c07b8cf3122e 0x22a44f64911922e 0x2ea2491cbe5122f)))) (q (q (q (w 0x2a64229802b0016 0x244648880fd08d2 0x25be48880f702ad 0x263e3a184b90fe1) (w 0x123a4ccc39b1151 0x1c54391499b93aa 0x26b625c8e6d0f5a 0x1c4c39b8e910e89)) (q (w 0x127424f88d1135a 0x26943ab899b0926 0x24e4247499b91a6 0x263c4cd89229273) (w 0x24442b984d50ada 0x25bc469857b126a 0x248e4b788d30aee 0x331a48bc91711a5))) (q (q (w 0x10241b583551782 0x3f4234844f08a6 0x325a488c9111246 0x13c7b385750366) (w 0x25be679857c9247 0x25bc2b781b318d9 0x1eac178816f1246 0x13c01e84b70e42)) (q (w 0x3d9c44180f7008e 0x1c8465687aa8367 0xa74027803d096e 0x2409581b3193a) (w 0x11c7b388830016 0x10620d9c0f702ae 0x251464b4923972a 0x3dc4d581b292df))))) (q (q (q (q (w 0x130c61187568367 0x127c469899b93da 0x276e1108c6c93ab 0x2cc05781f9047d) (w 0x1b3c378802f150a 0x1d5c4ed816f02da 0xbc42b984d5134a 0x13c49a8dcd0e26)) (q (w 0x234c2b687450e6e 0x8fe0d9803d0972 0x8fc2b984d513a9 0x234211fc1b311a6) (w 0x15dc11f49d59c76 0x1bc211fc1b311a6 0x1d2c0a988bb170e 0x15b43a285091c76))) (q (q (w 0x198432b87410996 0x1d1c488894f11a6 0x15dc0d9898f0972 0x12e439b823f0ae6) (w 0x24d4469804f007a 0x12041b3423f8366 0x266c24e8a271592 0x37344d2875713da)) (q (w 0x15cc2bb84d51222 0x266a1b3c1b311a6 0x13541b389db893e 0x6cc46985730aee) (w 0x1234211841886cf 0x1066469849d1272 0x106446882f91b19 0x263c0058dcd0e26)))) (q (q (q (w 0x1d1c39b88d30ae6 0x16434489d49273 0x1d043a384cb1272 0x24444a787370e8a) (w 0x6cc4698573131e 0x373420c81f29273 0x7ce46985730016 0x1a241f1897511a1)) (q (w 0x7cc24f80590986 0x1fbc3d687f303c2 0x253c2b689390972 0x15cc4c789351222) (w 0xd9c0d988d3047e 0x7ce0d988d30aee 0x1d143a0845710e9 0x23441aa89ad0726))) (q (q (w 0x2694247849d0936 0xf7426a89db1b9a 0x15dc290898f07ae 0x24444a782bb0ae6) (w 0xa74012801b126a 0x845d4856d0e9a 0x234c00581f30046 0x23344c7423f8366)) (q (w 0x38cc25c87370ae6 0x1f42b6823f007a 0x234c49a81f300c6 0x6cc469857b0366) (w 0x6ce21b8d6280fb 0x336423088dd0bcd 0x24442088a9918ba 0x2c9c4ec41f380fa)))))) (q (q (q (q (q (w 0x2dea1b3c353047f 0x20ec54b84530812 0x1d0425d87e08727 0xf760b3870087af) (w 0x244424e83670725 0x13540f9807d01fa 0x202c4b0880e86cf 0x198432b885f1402)) (q (w 0x2054465881e8833 0xa741218419101a 0xf8451b874d0536 0x198441d83ed0736) (w 0x13540f989110cba 0x115c4c0840506ce 0x1f407e836f08a6 0xa74500885e86df))) (q (q (w 0x6ac68e82990486 0x253407e84570afa 0x1f9220cc3d71222 0x254a21bc7450976) (w 0xd9c1b783930832 0x13540f9807d01fa 0x1f407e89aa86cf 0x10660058dc486df)) (q (w 0xdbc2be852181fa 0x13540f9807d06ce 0x1bc425d870083e7 0xe4c1a98bfa86cf) (w 0x7ce0f9807d01fa 0xdbe3dd89b90e5d 0x14142b58d670531 0x2ebc1b8841109b2)))) (q (q (q (w 0x3f40f981af131a 0x28ac1c941f380fa 0xc1c677485f8822 0xd4c02c8f3701a6) (w 0x21d4719820890eb 0x64c0d38c131982 0x2ea47968b19127a 0x333c5158dcd0ae6)) (q (w 0x217c00586650726 0x15d403e80fd03e6 0x142462241a783e6 0x69c2908f788727) (w 0x3f40f9885f0016 0x15c40f9856900fa 0x1564570407d83e6 0x289c4cd41a7869e))) (q (q (w 0x1f408089ed08f2 0x7ce26a857b1052 0xe0c1d2808707c1 0x184c16b847f030a) (w 0x25e4362452184ea 0x197432b86b3115a 0x19746e8871a90bf 0x1f429089ec90eb)) (q (w 0x1d5c02380e701e2 0x7cc26a85b515f2 0x2ccc6c488f68a43 0x3c403e85210526) (w 0x4cc47b452183e6 0x1f4290817f1197 0x12fa0f9c1f301e2 0x1143ab83e1196a))))) (q (q (q (q (w 0xe944a1848f081a 0x1cdc61f87128a43 0x127c46889ad0e8a 0x5fc2908493093a) (w 0x195c49a8829107e 0x13544c7857b00fa 0x4cc547452183e6 0x1f40bf883e9053)) (q (w 0x7cc290857b1052 0x25520f9c4d511e2 0x148603e8c8f096e 0x148409989050af9) (w 0x7cc46984d511e2 0x24460f9857c919b 0x244452781331229 0x23c40f988d3119a))) (q (q (w 0x1cda0f9c07d09aa 0x15cc0f948cd8d8e 0x24e64a28dc69223 0x5c425b8bdf0f55) (w 0x12740db803d0452 0x4cc46b848f1106 0x3c40738521074e 0x14864698047009e)) (q (w 0x1f412b8575107d 0x25e45738a4e92f3 0x244446989630a42 0xd520f9c07d03e6) (w 0x126456485219b4a 0x3d74244849d0936 0x16ec478807d0516 0x126c4a149118822)))) (q (q (q (w 0x1f44888a0b02fe 0x244620885bb11e2 0x25e634d84bb12a9 0x20ec24e861f1591) (w 0x38642cf848d134a 0x1484146499b8822 0x122417b849b0932 0x25e44cd804d025e)) (q (w 0x244462b80fb0516 0x104403e88f10b76 0x1d2c25d87ea851b 0x13c49c887485ef) (w 0x2aa2290c65d1b02 0x16dc2de85210aea 0x38542498a1f025e 0x12641aa836305ee))) (q (q (w 0xe9c244849d104a 0x3ec03e8bd10302 0x1354515883b089e 0x14860f98411051a) (w 0xa2c30e8a8b1299 0xd5c26485210b5a 0xd8c21b83d71c2a 0xe9c244849906aa)) (q (w 0x209403e8bd10302 0x28ac41d844f01f6 0x7cc208828d09aa 0x14862e88aa483e7) (w 0xfb43ab840b1415 0x95c20a85ba8c3b 0x24462b984d490eb 0xccc4fa8c690db1))))))) (q (q (q (q (q (q (w 0x1d046ba87469273 0x1fcc59a87f49337 0x23444cd84b90fde 0x304062848d093a) (w 0x29c44548101129e 0x26e64698be508ae 0x275644984b90d35 0x1fbe3f784b90e81)) (q (w 0x276e3f984b90e89 0x26e44f9c9ed11a5 0x6ca4fec07d03e6 0x1d1c4ab899b0a12) (w 0x245c4d6894f0e7e 0x123424e849f11a2 0x24d441f8af3018e 0x7cc4698be500fa))) (q (q (w 0x245e4c789db0fde 0x255c0f181b31595 0x253c25c85090e8e 0x234c2bd89168367) (w 0x245e2658a6c83c7 0x1f44ea89fd03c5 0x27b20f1c8d30ae6 0x1f42bd8c791372)) (q (w 0x7cc0f188d3001e 0x24d62bd8c7883c7 0x231a4abcc910921 0x19342b1830b026a) (w 0x61c0c4828f0c92 0x4d603e8979093a 0x62407782d71665 0x4d4489807d030a)))) (q (q (q (w 0x4d603e81e303e6 0x11a45e48757154d 0x78c03e8979026a 0xe6c5054135893a) (w 0x3d42098c2b18ae 0x78c03e849d026a 0x10242228e9e826b 0xe5448b428f8912)) (q (w 0x217c2498913051e 0x1b1435988ad0b7e 0xf3c244485f80fa 0x1b0c23489ec879f) (w 0x1ac4357897910be 0x4d40f181f300fa 0x217e1cd8a0c826b 0x315c42f8dbb1855))) (q (q (w 0x4d407a841302fa 0x25e209ac1e300fa 0x104c791485f8ae6 0x78c03e885f01ea) (w 0xa3c49a4135826a 0x3c03e83a5051f 0x2abc5b0485f893a 0x231e24e84451076)) (q (w 0x158c0c781ff1a81 0x1274532840913b2 0x231c25f8a8d122f 0x330c26048c7893a) (w 0x4d442f849d118e 0x2ffa463c1f303c6 0x8fc48b4935877a 0x231c62b8409093a))))) (q (q (q (q (w 0x7cc09a885f00fa 0x1dc4229423f83c6 0x231c11f8cc3154e 0x7cc03e849d10be) (w 0xa3a11fc13503c6 0x3c0f181f300fa 0x36c2147c135074a 0x126424d81e30eae)) (q (w 0xe84244428f851e 0x231e222883b0ee3 0x1f8a4cdc4bb0fcd 0x1d1a4d6c7430976) (w 0x25d44d6499b9336 0x2efc59c8bc292eb 0x12fc1f18975129a 0x25d617b843707ae))) (q (q (w 0x8fc09a81e3118e 0x25aa4dcc28f03e6 0x25d4234894d0b7e 0x1f44dc8c57080a) (w 0x266c11f82f703c6 0xa3c1eb89ad03e6 0x26e65df84c492eb 0x126424d83551076)) (q (w 0x25d42498107129a 0xbdc4d681f31336 0xa3c0f18437047e 0x28542ac86a0847f) (w 0x7cc24e848f0096 0x78c09a823f074e 0x210446384c0851f 0xe9c03e84890aea)))) (q (q (q (w 0x78c09a823f03e6 0x1a8624d8db0826b 0x162a420c1e3026a 0x29241ec84bb1da2) (w 0x2534284884107c6 0x126421b83d70cae 0x4d42ba8573127a 0x20ec1aa89b9047e)) (q (w 0xa3c09a849b0932 0x2a2a09ac1e303e6 0x197429a41e38996 0x7fc4e78a02847f) (w 0xa3e24e8b61031e 0x2d8414789470ac5 0x27b41eccbe5093a 0x2f6a4a3c1f31083))) (q (q (w 0xf6c48949758262 0x3ec575885f192a 0x4d40f9807d086a 0x2df242fc94707b7) (w 0x22a45e484bf07a2 0x7cc1ed8be510be 0xee45be43d1893a 0x4cc52743db86a6)) (q (w 0x1c0242fcc2b12ae 0x14fc2b1483d907a 0x217c5b0828f07b6 0x7cc09a849d07a2) (w 0xa3e24e84c100fa 0x158e3fb84b70fd1 0x123c20980491225 0x3ec5758c5702ba)))))) (q (q (q (q (q (w 0x4c44158b8482bb 0xe843248a4f0c26 0x217c4548b7f0772 0xa3c260807d093a) (w 0x1f424e83d102ba 0xb5a0aec13503e6 0x5fc599829b01ce 0xa3e0c4818502f6)) (q (w 0x4c43ee8af30919 0x1b2403e8047051e 0x195c5bb43a1826a 0x361c09a43d18cba) (w 0x4cc1d289568fbb 0x1f43ee83d110bf 0x7cc0ae8573026a 0x1f469083a10926))) (q (q (w 0x20f43f443a1826a 0x31d409a43d1896e 0xe8403e87dd149e 0x20f40248956907b) (w 0x1f43ee8a4f0266 0x34841d0813503e6 0x32cc1d0c13500fa 0x11c580804e8fbb)) (q (w 0x1af42b986c5107b 0x127c24988ad0d66 0x7cc03e87dd10be 0x4d46c3815d026a) (w 0x20a40be89128fbb 0x1f43ee80fb08d2 0x268a3eec3a1026a 0x1fac3908c7b05fe)))) (q (q (q (w 0x1c8c58d87f890bf 0x127c1d3885f096e 0x12344ab804f0926 0x217e0998963008e) (w 0x217a489cbbf0805 0x4cc46b88831246 0x7cc03e8d87149e 0x217e3ee815d026a)) (q (w 0x114c2048ba306e9 0x217c07d846918ae 0x1f40ae83a10fba 0x24e209ac13503e6) (w 0x4d20aec6650cae 0x262c3d541f38ada 0x220c031803d096e 0x293c09988d702b2))) (q (q (w 0x15a42b3807d1b0e 0x13c09a856f11b6 0xe860f988d3008e 0x1eaa3eec13315ed) (w 0x12dc3f587e9182e 0x3d462c485f807a 0x12fc4638c789247 0x15bc03e892312f2)) (q (w 0x7cc09a8d37051a 0x334c38a48c78742 0x1cda49cc7210f56 0x24e425d87131352) (w 0x15bc49e865d0cae 0xbdc2df8569135a 0x4d469b828d1336 0x2ed44a681f30742))))) (q (q (q (q (w 0x126424f883b06aa 0x231c249849d0936 0xe8409a8d37051a 0xe8403e8d2103e6) (w 0x28f441d8b38851b 0xfe41fe83a103e6 0x15dc09ac135051a 0x13a146c8d303e7)) (q (w 0x236c027822110be 0x258c09a8579008e 0xd5444381b7093a 0xa340f9849b0932) (w 0x11dc262428d8986 0x126c24c8355051a 0x2a54247428d8986 0x1f46c38a4f0266))) (q (q (w 0x4d42b5828c8743 0x217e1cd883a851b 0x12ec7688df30f55 0x33044d6843704ba) (w 0x1dc63b88a6484bb 0xa3626186a10519 0x1222463c56b0269 0x25e449cca65074e)) (q (w 0x20ec24c840902fa 0xff41fc88d306aa 0x251e146807d07ea 0x24f42308a4904b9) (w 0x4d42bc84c10ae2 0x9764698947051a 0x11a441d83bd16c1 0x9744abc4c1127b)))) (q (q (q (w 0x5f212ec8d3051a 0x1341da89791076 0x974208848d0912 0x97603e88d3051a) (w 0x253408385711359 0xd5470b8bbf1336 0x127424d849905ee 0x234c21b825d0926)) (q (w 0x7cc4a3828d026a 0x3ec03e8d1e83e7 0xe840f9425d83e6 0x34c453b425d84ba) (w 0x1eac0b88c608743 0x220c69287010fd6 0xf45248133096e 0x15e41d08963149e))) (q (q (w 0x97424e84991b0e 0x13c463828d00fa 0x15dc0f98135008e 0x12ec3ca407d826a) (w 0xbda09ac07d0e6a 0x28941eb41f392c2 0x198432b8d3484bb 0xa9c5b081f2851b)) (q (w 0x20ec4a68367077a 0x195c22b846908d6 0x4d44cd88d30cc2 0xd9e5898a6483e7) (w 0xf5e4ec8ab1122d 0x25e20f9c1f30985 0x28ac24689390182 0x12ee4698a97089e)))))))) (q (q (q (q (q (q (q (w 0x13020ebc1d71429 0x28f41eb41f383e6 0x1cd425c879687af 0x12e43a348c780fa) (w 0x1524265823e8973 0xfb441d83ce847f 0x1d5a2a4c1f30986 0x7cc26185490812)) (q (w 0x94c2df84b88a93 0x15dc0f9425391a2 0x8fc5a7896a8973 0xfd44ed81b30fea) (w 0x94c46881f30986 0x6ce2a4898f129e 0x15240d984b90fdd 0x6cc2b981f28367))) (q (q (w 0x7cc59784c28367 0x103c4ee8638847f 0xfd41f884b9047e 0x7cc2618c010eae) (w 0x21020d9c1b30a92 0x7cc261854907ea 0x15cc5a5423f8366 0xfc41f681b3047e)) (q (w 0x6ce0f984c307ea 0xe54536856b086d 0x13540d984110912 0x29941a98ac90992) (w 0x6cc20889ad05ee 0x7cc42f84be83e7 0x7ce0d984110912 0x7cc1b3885f079d)))) (q (q (q (w 0x7ce0d984110912 0x130c3ab840d165d 0x7ce0f988d30366 0x6cc20883670985) (w 0x6cc2088489119e 0x15dc04d87ee847f 0x265c52842538cae 0xfb45448756881f)) (q (w 0x234c26184b987ea 0x7ce0d981f3047e 0x11a455383cf06cd 0x32cc469423f8822) (w 0x7ce0f981b3047e 0x211c515883b0975 0x3a140f981b30822 0x41c21b41b383e6))) (q (q (w 0x26b40d984930ad6 0x1a840d9410785ee 0x8fe17f8d9283e7 0x195c411872d0f16) (w 0x20ec5f48354879f 0x6dc49d804e8977 0x12f414e82a70546 0x126424d83550716)) (q (w 0x15c4083899a8a93 0x25342df854904ba 0x266c3308657177e 0x10dc24e82f7026a) (w 0x126424d8355147a 0x6cc45e81f30366 0x385c1aa410783e6 0x126424d81f3020e))))) (q (q (q (q (w 0x4d64f981078366 0xa9c09a8a71036d 0x41c46381b30936 0x15b412989da826b) (w 0x253c09a88d308ae 0x4d608389f3020e 0x126c09a88bd172d 0x41e08388d30366)) (q (w 0x1c2c5dd816d14d1 0x6ce17f87ba826b 0x5bc36541f3928a 0x97607c8b3684a7) (w 0x28aa17bc1271621 0x11845e6883b0822 0x1bbc35f871a886f 0x5b44b345498e5e))) (q (q (w 0x1a8615386650cc3 0x41a35fc047009d 0x36ec261478b808e 0x210663386ec8fdf) (w 0x2992463c7ef0989 0x130a467c353081a 0x8a41e848d1943a 0x234e62687aa87a3)) (q (w 0x1b3248bc4b70fd5 0x28224a3c16d02e2 0x13a4a6c17f0312 0x3cc5ea494f8f16) (w 0x25324b5c10712c3 0x94c377494d8302 0x1b9c0b8870a84a7 0x1bb46e786cc92f3)))) (q (q (q (w 0x4d24c5c65d1a66 0x19942a48a9d057a 0x15264b5894c826b 0x1baa4a6c0e51355) (w 0x245c3fc496b9316 0x1c8c25b8720922f 0x7e60fc80609317 0x263e3fa84b70fcd)) (q (w 0x6dc4c58661122d 0x25a4233849d093e 0x221c0278aa3098a 0x41c03e8665008e) (w 0x266e2bb899791a2 0x265a1ecc3d915f9 0x2343ad49a38ada 0x120c240815902ae))) (q (q (w 0x25a426a849d1592 0x41c03e8573110e 0x266c4cb88d106a2 0x121624283e08eb7) (w 0x265c083899b82b2 0x2344262838312d2 0x251c09a83ce9353 0x2a8c4d4808106ca)) (q (w 0x25a4027849f036e 0x41c03e857b008e 0x268c4cb83c511a2 0x231c1ec8996826b) (w 0x4d21b2c75b1346 0x4d64688365110e 0x1e521b2cc771049 0xf3e03e8797096e)))))) (q (q (q (q (q (w 0xf6638084b70e05 0x1e7438c87150f1d 0x1bc25b88d28eb7 0x4d23cbc3cf00fa) (w 0x19746e7413585a2 0x234e482810685a3 0x225c08b81cf0149 0x12f408380e9111a)) (q (w 0xf7c6334897826a 0x11ac2604997809e 0x42c55189f49347 0x4d24d4c17100fa) (w 0x2b8c55244b98972 0x26ae2348425085e 0x26b61148bef0269 0x385c2088a1d06cd))) (q (q (w 0x28745c549b9826a 0x1ca24e7c13507fa 0x2756249849f05a2 0xbac5dd812b0299) (w 0x29241df897914d2 0x130423584611076 0x206c15188e313aa 0x1f433289cf0f3e)) (q (w 0x5364dc8135020e 0x5360a689cf1039 0x253a4e7c3810895 0x319c386414d829a) (w 0x319c38749db8dd2 0x1f45518caf0dd6 0x25aa4f9c9db13bb 0x2d940db8aa318ce)))) (q (q (q (w 0x127c50e8a490702 0x1f424983bb0932 0x26e40a68135020e 0xa8c4d189da92d7) (w 0x27d603e87a1103e 0x2a8a4feca9f195d 0x27f64fe807d1346 0x1cb4500c16f18c1)) (q (w 0x4ac4fe86eb0f72 0x102452489f510fa 0x4d4083896b06ce 0x1b124b5c14d1372) (w 0x25ac35f49b98266 0x2d94632496b820e 0xe04376816f03e6 0x127c50e8a490e5e))) (q (q (w 0x4d408383bb0932 0x21024fac07d0f4a 0x130438884611492 0x208c15181351346) (w 0x25ac03e87a513ea 0x53608386bf029a 0xd0c1a0896d12f9 0x102449e83d69083)) (q (w 0x53424e83670822 0x20ec4f6414d826a 0x53409a83d787da 0x287470b8bbe829b) (w 0x13044b5c135093a 0x258a0a6c14d08d2 0x245c24c8a3d107a 0x5344c58567093a))))) (q (q (q (q (w 0x41c09a8493093e 0x4d41dd84991172 0x22e64d787aa907b 0x28f4260842306cd) (w 0x13024fac83d026a 0x280444149fd8846 0x26bc4c788cf1492 0x5341e781350546)) (q (w 0x262c25b87ab0d7e 0x1f443e812b00de 0x258c2b1883d020e 0x3ce24fac14d13ea) (w 0x193c3d588db05d6 0x293c1de84b719ea 0x4c4099835500de 0x21f4211847f023a))) (q (q (w 0x245c1b389690982 0x1f432e856713ea 0x20f40a68135020e 0x7842bd876e86cf) (w 0xbe46f7813507e2 0x47409587b50e52 0x204432e840d091a 0xfc41aa83c5124a)) (q (w 0xfd4083883d07da 0x1afa32ec13506ce 0xfd43cf81070546 0x1ed23b7c07d026a) (w 0x197440c876f135e 0x5343f983c5124a 0xfd403e879f1036 0x1ed232ec13506ce)))) (q (q (q (w 0x20642de84390492 0x197425c8b050ede 0x1f43f9881b0f3e 0xfd41f6883d029a) (w 0x27ca21cc13506ce 0x10e409a836707ee 0x26b436544b98546 0x251c43c86d88cbb)) (q (w 0x1234095865d18ce 0x41c09a83f7081a 0x4d41f883ed06aa 0x1b944d487088cbb) (w 0x4d41fb82a30cba 0x197641e83670872 0x197436b8c670df1 0x1f43c5804f1546))) (q (q (w 0x10e409a836707ee 0x1dbe072815a8cbb 0x122462883d30302 0x1f43ab8975081a) (w 0xf4e08386c9026a 0x19761b3883d0cba 0x2496387878b132d 0x19743d186eb07a6)) (q (w 0xd9c1fb883d00fa 0x276a1e9c439026a 0x12e45518d73135e 0x10e409a836707ee) (w 0x12e603e814d00de 0x12e44ed89f113b9 0x1f43c5804f1546 0x4d41b383f7029a))))))) (q (q (q (q (q (q (w 0x13021e9c3d30872 0xfc41f6883d14de 0xf4e1e9813506ce 0x1f43d189250871) (w 0xd9c1fb83d30dd6 0x25d4361894d026a 0x1b2409a83d30eae 0xf4e41e810706ce)) (q (w 0xfdc37689a90871 0x253c1e98367026a 0x22b44a683d30e22 0x4d41e9875712ea) (w 0x20f408383670d92 0x2c1456b875687a7 0xd9c1f683f507a6 0x233a1b3c135107a))) (q (q (w 0x4ac6d643d3943a 0xf643cb87210873 0x53403784b7020e 0x22f465944b980fa) (w 0x12e432ec13506ce 0x28ea25cc1070d7e 0x2e9402746c9877a 0x28f41c589631602)) (q (w 0x159c48b898b06aa 0x124c4a9814d026a 0x130424f8499093a 0x197425c836708f6) (w 0x251c1e8806e829b 0x292470b89631106 0x4d403e8a1d147a 0xd9e24f8499036e)))) (q (q (q (w 0x206c40e88e313a9 0xf4609a8499147a 0x57225cc7971315 0x4d452483d1128e) (w 0x127c03e8aa3036e 0x22e20aec3670932 0x158c4c784b7054e 0x1f41e7891700de)) (q (w 0x41c0ae86be836f 0x13c2de82d082bb 0xe2408380470c2e 0x245c4c58a1d026a) (w 0x12f40ae849f12d6 0x15220aec1350926 0xe7c1d3883b1532 0xf3a168c14d045e))) (q (q (w 0x41a1b3c5630d42 0x37b44b242838506 0x1f4332823311b6 0x236a1e8c4b7079e) (w 0x258c201839d0462 0x28642dc84c907a2 0x10ac3f08131081a 0x290443e896908fe)) (q (w 0x13c26088410ae2 0x53409a810706ce 0xa0c4c58563079e 0xb4403784b7122e) (w 0xb441ec807d02ba 0x7cc53442d182ba 0x199443c87b90e36 0x1184524894706de))))) (q (q (q (q (w 0x41c43e84c10256 0xb440db815d026a 0x41c35f807d1546 0x2a8c14684c0836f) (w 0x1afc03e870f0b7e 0xb440db87110e1a 0x13020dbc15d020e 0xa8433041f388d2)) (q (w 0x41c023804f0cca 0x7cc141898b079e 0x5740f9891707b2 0x2dfc100415d836e) (w 0x7ce2b9814c836f 0xa364d1815d82ba 0x113409e80250311 0x55c0228483112e))) (q (q (w 0x41c0748cf702b6 0xa360ae828d08d6 0x364a150c5690299 0x236c24f898b02de) (w 0x234c24788271106 0x195c0998f65074e 0x258c027814d020e 0x5bc4b742d1851a)) (q (w 0x220c0ab812b1316 0x37040728cf5104e 0x41c023804f02ba 0x1f403784b70f56) (w 0xd9e14682a112c6 0xa841b382d112a9 0x245c023804f05e6 0xa3403784b70f56)))) (q (q (q (w 0x5740838cf700fa 0x4d20aec14d0ae6 0x125a146c15d12ae 0xa860a681351c2e) (w 0x4d44de85d51479 0xb460ae814d093a 0x41c0238c4d009d 0x1bc25b87ab079e)) (q (w 0xa841ec82831316 0x53424e807d0ae2 0x1274146407d82ba 0x12e2141c07d02ba) (w 0x11c027887d0256 0xf640ae849d020e 0x7d42a240478506 0x193c2d58bad009f))) (q (q (w 0x237442583bd034e 0x130443e8d830806 0xb4403e897112d2 0x5740a6849d026a) (w 0x268c0db815280fb 0x57424e807d008e 0x94a023c1f3029a 0x5b438d407d928e)) (q (w 0x11c33341078df6 0x5361ef8790826b 0x57633786691039 0x6de012802108a5) (w 0x7ce334866b1035 0x94e0b481630d99 0x1f82141c0690dd9 0xdd2146c7e90bd6)))))) (q (q (q (q (q (w 0x3ec34a8453036e 0xb461818db68543 0x1c7437e815f0e71 0xdbe0b386ee86cf) (w 0x39aa1cec5f90269 0xa745a843cf808e 0xf660f089a687a3 0x11363e585eb0f85)) (q (w 0x274225bc3ff0989 0x30c41744b98446 0x19ac33687c68a8b 0x185c27985b28a93) (w 0x158e6a6874489e7 0x159e40485f90f3d 0x195e166885d1a91 0xdba0aec15d1045))) (q (q (w 0x17ac404436f82c6 0x19861168d488cbb 0x201a31fc2cb0c7d 0x38e43e346659eda) (w 0x11c48d46679252 0x314406185ba8d43 0x197440d46bf889e 0x1e2e1788e628cbb)) (q (w 0x1e5e3f4866f0fc9 0x20be40a866f1021 0x20f63a4866f0e89 0x2176406866f1011) (w 0x1f1a43cc4671181 0x19c43e646c18d82 0x1c4a441c9211046 0xd9c1b786f102da)))) (q (q (q (w 0x3304719820686cf 0x225e18c8c1e86df 0x1b5a0aec1f302b9 0x2b20f9c6e3033a) (w 0x335c3e640ad839e 0x10a455045498a92 0x6743cf48b9884a 0x10bc31c48d39012)) (q (w 0x238e114895091b7 0x245e36d8e3318fd 0x246e389816f0d9d 0x1b5a490c9f91325) (w 0x724210492595a2 0x251e1f58f049253 0x246a4a7ceff1d31 0x17d440f425384a6))) (q (q (w 0x17a43d1491b8bde 0x10ea4aac91b0f42 0x11c21f443b808e 0x11060238440887f) (w 0xf2221ec0470879 0x11c1e543c9808e 0xf1e02383c68797 0x2bc21e6c0470799)) (q (w 0x11c5744957808e 0xece02383b292c7 0x285a4b5c04719b5 0x11c6f8496f808e) (w 0x263e0238e5a9317 0x24a4cbc04714d5 0x11c0284093808e 0x1465da8a1c808f))))) (q (q (q (q (w 0x269e3fa8469154e 0x37ec49682d119a1 0x26a628e8bf8925b 0x2cc23b801d0071) (w 0x37ec5d8815b098a 0x1d411e84010e8e 0x26b63f380630c96 0xafc3d083d90f6d)) (q (w 0x15a440986590686 0x1e244d6856b1016 0x26a21ecc56d0ade 0x63428e82cd180a) (w 0x320430c49a98b2a 0x130c66882c9067e 0xf642c98591046e 0xff417a43d99352))) (q (q (w 0x19b44108bf30b1a 0x1cd21ecc3d90f92 0x1f02207ce09081e 0x1f0a2c6c7f90cda) (w 0x28c22c8c80f0cda 0x37421f459384aa 0x196479382069353 0x1fac03586ec935b)) (q (w 0x1efa4d7cb910cda 0x11024dec7eb0cda 0x11c425f49d5880a 0x163c30b49db9706) (w 0x2e0c23885d113b6 0xbe464143d987b2 0x1f343e2871d0f4e 0x2776336881693b7)))) (q (q (q (w 0xf1a4f9c56f0765 0xd6c22049f5872a 0x7242b2859893f3 0x11dc4524a018316) (w 0xf661ec8a0b943a 0x283639282f90f61 0x14250bc8a51439 0xf642cd85951cc2)) (q (w 0x163c55e8a6480a3 0x15b46af84bf06a6 0x11a4539458f8ad2 0x1442c78471144b) (w 0xf22028c3d90b36 0x1c9251bc489072a 0x28e63d8874114c2 0x81a4e9c9d3097d))) (q (q (w 0x19ac3ba4a458cb2 0xb341648a4f9bfa 0x11dc2bc852294a3 0x7c424a4a558c32) (w 0x1ba224ac58b0b12 0x39dc395458991c6 0x299e69186e894bb 0x196c331865504fd)) (q (w 0x1304212820c84ff 0x10961148880841b 0x55c06480450d61 0xa7471b4a6b82b6) (w 0xeca537c2210c36 0x9d41694a758af2 0x3e407986b085a7 0x2872542ccb702b6))))))))) (q (q (q (q (q (q (q (q (w 0x13145c684c1177e 0x246e48d8e2d08d2 0x15ac4ae84691719 0x28f45988acc950f) (w 0x11a45438bb507ea 0x2a9a546c56b12ba 0x2a344d34a8f943a 0x15ac40585f7150e)) (q (w 0x269e24f8aa69017 0x26ae1f889ab0ead 0x202c23484c1098a 0x2a361118a74950f) (w 0x29d2543ca871e0d 0xdfc1e54a93912e 0x99c1568495013a 0x1d432a88e310d2))) (q (q (w 0x141c622409d8442 0xb1423d837f8c3e 0x1ba444e809d0e1a 0x17f448d87a10eda) (w 0x2a1c3f3880b1032 0x14bc1cc409d8e8e 0xf9c1f285130b0e 0x41ae83cb079a)) (q (w 0x1aa435c86910346 0x81c0f786810cf2 0x22044a881bb04ce 0x2004110807512b2) (w 0x246c33186550eda 0x1f9c40588190bfa 0x138c3fa8747150e 0x17740c98d9a8003)))) (q (q (q (w 0x2e642638a490412 0x1cac12682c508f6 0x40b381630e1a 0x1d448d87a10cc6) (w 0x8843a38a870fce 0x272000c80b1032 0x1d1c00086e902d2 0x127c395400189c6)) (q (w 0x7be0b184c1013b 0x208424f8b930e55 0x88432a8b8d0982 0x11a40f7880b1032) (w 0x198c53a87470002 0xae46c5861a8003 0x8640c9895883df 0xafc5e78343083e))) (q (q (w 0x1e843e485790f12 0x2a1c3f380011236 0x7dc668424d8e8e 0xafc6bb8bcf0686) (w 0xa0615f828087cb 0x1e840008bcf0f91 0x25640c98ef71236 0x9341f286e9151a)) (q (w 0x1f2415f85790f12 0x246c3d086630002 0x1f9c3a3880b1032 0x14c2914001950e) (w 0x360415f89d319be 0x338410881ee80a7 0x20ac4058053174e 0x1e844ae8469057e))))) (q (q (q (q (w 0x2f3c3d040539236 0xf9453342119236 0x14c3c4821104f2 0x360456085071b2a) (w 0x206448d87a10caa 0x11a454387e71016 0x1ba2029c00112ba 0x36542138d231492)) (q (w 0x186c30f89d30a0e 0x11a440588190caa 0x2a1c3f3800112ba 0x84414e8f808423) (w 0x202c40c86550442 0x84617580530f92 0x1e841628e270e19 0x198c32a87471236))) (q (q (w 0xa7417580530f92 0xe242728522849b 0xecc126861f13a6 0x246c3d086630422) (w 0x44ae84691016 0xd541de8d528423 0xf9666f8bc3049b 0x127c4108b2b0e55)) (q (w 0xf945538493093a 0x187c2de8d95084e 0x202c32d86550c36 0x44ae8469150e) (w 0xf9610880530f92 0x127c41089670e55 0x84433186111406 0xb143868167053a)))) (q (q (q (w 0x1d1c48d87a107ca 0x2eca108c0530f92 0x25742348211093a 0xffc2c442118002) (w 0x20e437443e78caa 0x2b3455284271492 0x59c1088aa707ce 0xf9414e82c50e1a)) (q (w 0x44ae80530f92 0x198c32a8747150e 0x202c40c891b0f42 0x3240158ba88003) (w 0x109c3ab82a106ea 0x114c405886f154a 0x246c3d080fb089e 0x13144ae84690002))) (q (q (w 0x113a015c95d08d2 0x5c441a4053841a 0x23045d9420d8caa 0x83437484b70982) (w 0xb1438685790f12 0x360430f87c9053a 0x836015891b0f42 0x1f2417f8a6f0f6d)) (q (w 0x2e6456088210e56 0x13045f887891182 0x1e844058819011e 0xac28b80011236) (w 0xcdc0b8870c8423 0x198c32a829d058a 0xa86114891b0f42 0x64c3c4864b0411)))))) (q (q (q (q (q (w 0x8a4150829918c6 0x1ba448d87a10cc6 0x1f245f88ac08543 0x206410682110542) (w 0xac48d87a11016 0x318c0d78514841b 0x44058d670532 0x834015891b0f42)) (q (w 0xa860228fa68423 0xf9615f815702b6 0x23042b08a531b25 0x6a43c485e519a2) (w 0x195414c8c630c32 0x8440f388a908ee 0x5c440588190452 0x401583e50f92))) (q (q (w 0x1c34374891b0f42 0x5c459e820d08f6 0x198c32a86e90452 0x11ec386880b1032) (w 0xac1f287c9041a 0x79e48d87a10002 0x884410816d047d 0x2c643c48bf30e56)) (q (w 0x1f240f3808f07f6 0x11ec454870d07ca 0x246c3d08655041a 0xac000880b1032) (w 0x15e444b878883cf 0x3954395816d1296 0xac40588190caa 0x1c3407b80f10d62)))) (q (q (q (w 0x448d87a101ce 0x84657a87b6841b 0x93211fc3bd0c9d 0x20845f98d8319be) (w 0x225c14e82eb0422 0x8a43318655066e 0x1ba40b8880b1032 0x79c073870d041a)) (q (w 0x29d4000891b0f42 0xa02106c02b0cc6 0x2f3c1a189311eca 0x1ac410687c9057e) (w 0x202c0f380f701e2 0xac000891b0f42 0x34c2000c02b0aee 0x30ec7c9402b9a1a))) (q (q (w 0x195404987c90cc6 0x4197891b0f42 0x3c6c1148ef883cf 0x1e8432a80930f92) (w 0x140a106c0011236 0x1ba47b3802b14d6 0x1e8407d8f1b041a 0xae000832f1236)) (q (w 0x836698877f1295 0x2c68681ad14ed 0x56c0ab80451e56 0x79c10680fb1e36) (w 0x195404987c90056 0x246c3d08001065e 0x3bc23580528057 0x1e84000832f1e36))))) (q (q (q (q (w 0x463840539236 0x198c6e18a7483cf 0xac3a381671e36 0x195404987c90562) (w 0x440f891b0f42 0x79c40c80530e1a 0xae07e8c0e8003 0x315a029c1bb0409)) (q (w 0x5a0f3c00b15e6 0x1dc358401780a6 0x409a405380f6 0x39407086b0840b) (w 0x4fc4ef8cd0841b 0x334209fc3070606 0xb1c66842118472 0x49c029424d8596))) (q (q (w 0xd0a140c15b02ae 0x8465878c370422 0x27e04f8339028d 0xc8c0a3c66b0269) (w 0x3aac0a280b487cb 0x3b641f241458802 0x20840e781451032 0xd044bf830b19a2)) (q (w 0x2ec07887a1013e 0x55403f80530f12 0x27e1088b0f0002 0x29e205dc66f0269) (w 0x27e3a38281013e 0x50625e8141015d 0x2a626180a9029d 0x5065cc838f0281)))) (q (q (q (w 0xd020a2ced90269 0x130c524842d0152 0x73c66840a99cea 0x5040548303027e) (w 0xb435840a99cea 0x96c0e180cd0e62 0x15c053830319a2 0x10b421181490296)) (q (w 0x1fd422b84c31492 0x19bc04987a11076 0x2c6473a88a9103e 0x2544b680a9093e) (w 0x20ec0a8866f0126 0x39d4454881f013e 0xe3c7d5402d9632 0x206411e84010166))) (q (q (w 0x39d4454883b005a 0x2c3c2b2402d9632 0xe3425985690b32 0x8f42008fab0986) (w 0x29e24f84c280af 0x28421688ab0289 0x401680a71492 0x2064337809319e2)) (q (w 0x22a440f883b00ae 0xb604f8b191cea 0x207c40c866f0409 0x19bc0498cf11db2) (w 0x22a4540881f1032 0x15c0168b191cea 0x27c73a883b1152 0x1984668402d9632))))))) (q (q (q (q (q (q (w 0x3eb202bc6dd05a2 0x1ac204fc3870af6 0x21404583bf05ee 0x27c542883b08c2) (w 0x1ba40b2874700ae 0x20b42bf870d005a 0x4ac5884057814e 0x1d1c41d8461077e)) (q (w 0x29c416870d02ca 0x17a04fc02d0dd2 0x2a62168b0d0256 0x5943a38a4108fe) (w 0x29c1c3882d0e1a 0x27e04f802d0dd2 0x37cc4e28a151025 0x34c3db8cef060e))) (q (q (w 0xefc3258b11024e 0x11c460083b5077a 0x5943a382d11152 0x88c053882d0e1a) (w 0xb437480570f12 0x29040544057813e 0x20644968b8b1706 0x1ba40b2874700ae)) (q (w 0x2802016c70d005a 0x15e11d83430ad2 0x75a016c49f0059 0x192c1e48207072a) (w 0x27e3f386e90446 0x1eda016c02d0e2d 0x33610280a98086 0x255a09fc6311db2)))) (q (q (q (w 0x24c3fa87a10152 0x130c5f988790283 0x11840a04145898a 0x292425584c108e2) (w 0x1cac0b586e9028a 0x506410870d005a 0xd0c03080530159 0x135c11c8f6512ea)) (q (w 0x1304215864d060a 0x3bac52483fb0956 0x1c34395816b0dd2 0x2ffc01684db0e8e) (w 0x14e09f88210282 0x19ac40f87ed1041 0x5ac37480530cde 0x14e386802d0e56))) (q (q (w 0x74402b86470b31 0x7f44ce40578686 0x25fc02b8cd1015b 0x8f42008eab16c6) (w 0x5ac37480531032 0xb6386802d0e56 0x14e0168d7111a1 0x15e08b80e50b05)) (q (w 0x14c51e84731451 0x2ec40f4053805a 0x130409e8114827f 0x50644388d0827b) (w 0x4d401681531db1 0x27a4167881f0cde 0x14c40c802d0002 0x2c320a5c977028b))))) (q (q (q (q (w 0xc4c538810f0962 0x24141208ec91afe 0xcfc1a1813311ae 0x834029814b049a) (w 0x73e0168153005a 0x24ec0a180ab00ad 0x11ec26084c51afe 0xcfc1a180e1039e)) (q (w 0x15e016814b049a 0x13146bf80a51275 0x6c5ec40e18982 0x73e66882770226) (w 0x6340e589370225 0x38423c8473039e 0xcfc02b815b02ae 0xb40a5824d0686))) (q (q (w 0x1a2476c820480af 0x207c193872b0cde 0x1ba423d878902c2 0x63411c8d7f045a) (w 0x1d1c0298819005a 0xf3a016c34300ae 0x1edc4108ed90cd6 0x7dc0168cd1060a)) (q (w 0x5140008343067e 0x272016c0531032 0x1ba401687c902de 0x1ac202bcf6500a7) (w 0x370402b820d123e 0x58c52e405780a6 0xb43e480570e8e 0x15e4b8805380a6)))) (q (q (q (w 0x5a43a383bf16a9 0x15c374816f0e56 0x1f2402984c114e2 0x38602984c3005a) (w 0x192c6f9809f1025 0xfe41de83ed1032 0x130c26083e314e2 0x87c3db804300a6)) (q (w 0x4a43588cf50f12 0x5bc39580e1024e 0x15c37481690e8e 0x332029c02d0f92) (w 0x15e01687c9065a 0x22a45b086731385 0x130c260881907c6 0x1ba458c84b31d56))) (q (q (w 0x1c340b6872b02e2 0x27e01687c900a6 0x162c40985710d49 0x20641f188a91442) (w 0x2c6475584c30982 0x5b439581710dd2 0x1f2433680530e1a 0x1b1c3db40cd805a)) (q (w 0x2924171881f0562 0x27c41080cd095a 0x5c4374816d0e56 0xb43e480530e1a) (w 0x5b404e405780ae 0xb43e480530e1a 0x3b640958764813b 0x130c524842300ae)))))) (q (q (q (q (q (w 0x1ba43958e75013a 0x59c0b8816d0e8e 0xb43e480530e1a 0xc2c57f87c8805b) (w 0x280c386881f05d6 0x197c329847308e2 0x14e76c802d0856 0x193a02bc84b0985)) (q (w 0x26ec7bf409d8ab2 0x27e158865f0ca6 0x2cb202bc05300ad 0x20ea066c65f0ca6) (w 0xaf440c40e1873e 0x51623285690e1a 0x20ea0a5c5750765 0x3b64185864f0ab2))) (q (q (w 0x14c02b8b7d1d02 0x118c0a2881e839f 0x5142ac8a14828b 0x15d4740878903d2) (w 0x2df40e787c9173e 0x14c02b8ed91d02 0x355c740402d805a 0xc644cb402d805a)) (q (w 0xe61c7803880a7 0x386a02bc8ed0911 0x73e1ca814580ea 0x11a0e8c2ff112d) (w 0x250409041d79266 0x36741e3412182a2 0x8360b286fc840b 0x84606d845d087d)))) (q (q (q (w 0x3dfa126c3e90795 0xe541e642778b7a 0xaf602187a68503 0x2f9a168c56d0a91) (w 0x220c1ec82f78b36 0x87c4d6432d8a92 0xecc75586ed135e 0xedc3e686590ade)) (q (w 0x220c2a4832d08ee 0xf642cd8b7f05a2 0x152444188a908d2 0x26bc2b7877a865b) (w 0x19b423b8a1d1d56 0xede4418549065a 0x26f41ec828105ed 0x11a443583b70a92))) (q (q (w 0x15ac196866d1106 0x11a44548be50a92 0x220c2a483d90b36 0xbde4ee87c48503) (w 0x1222196c2090765 0x2ecc2c743b793ea 0x15241ec82810b36 0x141c56a43e59106)) (q (w 0x164417b84cb07ca 0xb444de856b0ad2 0x220c2a483d90b1a 0x357c59884be85a3) (w 0x15b42b58aa1143a 0xb441ec859b176a 0xa062a488830502 0xb461408b890ccd))))) (q (q (q (q (w 0x27bc6fe867319f9 0x293430d8bc704e2 0xa042ec84a10c9a 0xbdc24e8e9e85ef) (w 0x199a168c2d10502 0x1d5c26142f788ee 0xb44655866687cb 0x12f459f856d0502)) (q (w 0xb4651e842307f2 0x242a0a6caa30299 0xb4426143e785e2 0x130a168c281093a) (w 0xae464e44019492 0xd542578a24884f 0xb4417b866708e2 0x13c426a44958502))) (q (q (w 0xd542578b288943 0xb4417b866708e2 0x1302168c4950502 0x2e3414042f78966) (w 0x12dc17a428185a2 0x125612482e885a3 0x280a256c06b0295 0x140e2ed84db84e2)) (q (w 0x2aec289cd950c2d 0xbd645282f48a2b 0xf322a4c49d1abd 0xf3606f8441169e) (w 0xaf22b0c5f70269 0xa0409a45838636 0x2c07b8ba88b0f 0x16363088aaa8b13)))) (q (q (q (w 0x1efa2c7c5711d11 0x19ac3f54591993e 0x179623b85228bbb 0x11a308c3ff1439) (w 0xd0c15f87f70cd2 0x1bc2af823d0ff2 0x75c3814047807a 0x19ac391806f02be)) (q (w 0x224a325c7f30ff2 0x3d9c15f8de51eca 0x19ac325873f0126 0x1bc041855f0ff2) (w 0x11e01e80470fe6 0xf4041c8eb00dd 0x157e072815b0036 0x1fcc337809300dd))) (q (q (w 0x11cc71f87f71706 0x1c5c325c13708f6 0x157c39f81690f82 0x20a2afc0470dc2) (w 0x1cfc072815b0036 0x1c8c0b781610f82 0x20e02386e10abe 0x24c34b866f05cd)) (q (w 0x2f3c15d80e58fee 0x1bc02c8341067e 0x5ac39181710f82 0x11c37080830e06) (w 0x399c15d874c85cf 0x1bc647815b05ce 0x5943e087230e7e 0x20c381817102d6)))))))) (q (q (q (q (q (q (w 0x20e02386e10012 0x187c25e8d831621 0x104043809305c6 0x224c3358cb7008a) (w 0x1c8c185877f0ff2 0x1b84475870302d6 0x228c3f98083008e 0xaec1a181cd0396)) (q (w 0x1c0c3258d7e8107 0x1cfc0b081650e46 0x20e02386e10106 0x28c499815d03ad) (w 0x5840b5873f0e06 0x20c7338c4b0e46 0x392023c0470dc2 0xcfc5e782bb056a))) (q (q (w 0x11e03780470682 0x20e6b88b991f51 0x227a023c0470079 0x3262018c03101d6) (w 0x10c406a40a18142 0x1fc42fd879c8147 0x3961388c0681ab 0x187a0ebc2c91c61)) (q (w 0x12da169c61705a6 0x25c446082e788f2 0x233c4b483548863 0x28b22afcc3114b6) (w 0x63c0cf464b8cde 0x16f42a38842833f 0x199e1518a688cc3 0x2fda336caad0e69)))) (q (q (q (w 0x1e3a344c355143a 0x3e8c63e46918086 0x4d234bc2090416 0x216c43946a58cd2) (w 0x1aa63d1866f0f36 0xd0419f81c91cad 0x161e19485868d63 0x130a35cc3bf0291)) (q (w 0x131461786e99336 0x1ba2381c57702b6 0x13140ad8703088e 0x287423b815c8dd3) (w 0xf8c26184c5093a 0x1c364bb82808e07 0x123221bc467086d 0x26da391c4891aba))) (q (q (w 0xc6e0a8831b02c6 0x1aca395c2bf0125 0x1e9a3a3c0f501fa 0x289a3b6c7b90546) (w 0x1dee738897105ce 0x1e263e581630e59 0x15923dbc4111bfd 0xf3a2b2c1ff0c8e)) (q (w 0xa9c37546478bea 0x11744d447f58d96 0xd2c29a87d48fef 0x17c40004801868e) (w 0x20ae1c685229017 0x101a25cc0670971 0x101e21f8441083a 0x110220ec49d1db1))))) (q (q (q (q (w 0xf6440f483981be 0x210e33586691032 0x1d410382dd1141 0x10403048738ca6) (w 0x21ca020c0b3016a 0xb7444b40618442 0x8843298043040e 0x18602180608167)) (q (w 0xd52016c02d0981 0x12a4016409d813a 0x2d62ba81e8805b 0x27a0f4c35b076d) (w 0x10ac57643b782ce 0x276254809c9103 0x3a0404e88810c99 0x14fc247409d8952))) (q (q (w 0x3e5a440ce810952 0x29c417285e1076e 0x121c219883b1152 0x4ac22f83530952) (w 0x27f424443b79102 0x190c440813b076e 0xede31888890952 0xd4c1db8b4d1a9d)) (q (w 0xb6016862b013a 0x15641cf80b51429 0x274187802d06aa 0xb625489691d02) (w 0x3e5204ec4a912d1 0x196c06640b59b42 0xede25984c2819b 0x2f32071c0eb01c5)))) (q (q (q (w 0x380a219c47308f2 0x5a421244878a12 0x160c1b744258ce6 0x178659d874486df) (w 0x802321c5f30001 0x4d2100cb991632 0x32ac45d46438c86 0x118c23a81009103)) (q (w 0xc6618c82bc88eb 0x186a441c281026a 0x21a4371488988d2 0x21a614087c30e82) (w 0x4d2449c25516cd 0x189c407489d91b2 0x24a46cd489f8f62 0x11ec30f48ab8382))) (q (q (w 0x8c41a148d7858a 0xdec1be858491d7 0xdf651087ba86f7 0x23b655f857b1c85) (w 0x10c3a680451161 0x24c0ad82bf14f6 0x13ec43d491b8cb2 0x11f4072895b1d92)) (q (w 0x13445a818d083e 0x1eac45888810252 0x246c07b8bcf0686 0x24c15f804314f6) (w 0x23dc458487b8cb2 0x10c07b80f10f56 0xc6443d815710f6 0xc6447686908633)))))) (q (q (q (q (q (w 0x1eac2bd877917d6 0x111c65a43198086 0x544314893e888f 0x1f8a18cc0430632) (w 0x15ec3f287eb1686 0xcf42e482eb0aea 0x9bc518822b1b32 0xa546f181a50b7a)) (q (w 0x18a604982bf0532 0x24c15f822b0685 0x202c18c81348ef3 0x37ac2ed85d30b92) (w 0x6b40d28ce50fc2 0x6b63bc8093057e 0x338c0f7826f14a9 0x35b406182bf045a))) (q (q (w 0xafc0d683430126 0x6b62bd86290126 0xafc2bb8a7f0685 0x21320f7c0270126) (w 0x9be6bb834303ee 0xd0c77b81f70b25 0x35b415f8d77179e 0x2ff22e4c0930b27)) (q (w 0x124c65846298b9e 0x17dc4b747798c7a 0x1eec40b880f0ff2 0x23642bb84690ef2) (w 0x15cc30c8df70b7a 0x195c1758ef7039a 0x17245e78343168e 0x7be04982bf03de)))) (q (q (q (w 0x7042e4c1f71461 0xa645e7826d0686 0x7bc04982bf052a 0x3bac7078a3083df) (w 0x7045a347799aee 0x9b42e4480b8686 0xafc5e783431aee 0x387c08e81488b93)) (q (w 0x2e6431382e3077e 0x22a406987eb0626 0x95c6fb847108ee 0x3bdc0fb81cd0cae) (w 0x2f3c5a3880b05d6 0x7bc49987ab057e 0x3b241218093035a 0x34e0d680931bba))) (q (q (w 0xafc069880b1ad9 0x296a069c1ad0126 0x37ac13c88990936 0x2f3c1a18d7703ee) (w 0xafc0d681ef01a6 0x9bc5e740d38126 0x19ac3f581499c1e 0xeba0d6c2bf0fca)) (q (w 0xafc47583430aee 0x52615f814883df 0xa5401381ef0359 0x6b606982bf1ada) (w 0x7be6fe866f12f5 0x5746bb8e0f1dd6 0xc2411a8ba684df 0x9bc2e481ac8627))))) (q (q (w 0x69440541ad81a6 0xd0a0d2c2bb035a 0x6946cd8df7039a 0x1f920d2c2bb031a) (w 0x1d5c17143af8bba 0x195c45a8471075e 0xaec0c680d3034a 0x17263ab8bfe834b)) (q (w 0xd4c2b98a891b35 0x6341a181c10b92 0x6943cb815d0576 0x14446fe41a581a6) (w 0x25ea2e4c15d1c1e 0x383c2e4866f0a22 0x17260d280d302ba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16241320050),(1,2312447264809442618846977190068263),(3,14499438098204019736582),(6,98967590600839),(8,9187347844052834156712),(9,98967590600851),(10,657604719695413264),(11,138851822311340741454767479436266256547874),(12,160630559239963965466895492805472524238919),(21,972895730905047175),(22,1139543757168918651),(24,824251650810216583),(25,954875282531164297),(28,977373488317800582),(30,14362869846),(32,62871669684270893469147272),(33,516155),(35,14362001441),(39,8707921672961711906989),(40,136905372475521),(41,549504033309073455),(43,8117513191789357686798),(44,106115154485405),(47,66498447057536491931697290),(48,304567404733485990960005644319),(55,14362787926),(57,355820107844632593),(62,702645114417717281),(65,16174522521),(71,96217938968721),(73,136352395354240),(74,963870386419859607),(77,4722911480553876947000),(78,16980189341),(79,626464155336925249224145371161),(80,65591937160266257146192015),(81,995394484165582994),(82,114910240563337),(83,1704093),(84,16241279039),(86,62871116281949232743776401),(88,53198934853679317580349574),(89,37178638210076920007360526),(90,599206505066550667454932713537),(92,37178785865093753489162280),(93,549505682912452670),(102,626464155336925249773901381664),(105,1080970025722970190),(106,1053959972763656298),(112,129207180648651),(113,824242854582894678),(114,136904768463029),(127,65289927304997658451706002),(129,563012082808250445),(131,702645109116059681),(144,508932599234945041),(154,70376932425790),(158,7969804172997873025160),(159,74962329589742717631340606),(160,1704089),(161,121508719665298),(162,355825057190502431),(163,563017031550378046),(164,76473745438469347261685894),(165,15771090990),(166,1116998272919207993),(169,139104865894553),(174,138555110064257),(187,139103925969053),(189,91819019944070),(190,118761685704851),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(200,136905372704925),(207,9335174029561348718773),(209,10847144912192706764806),(210,1080970025723306062),(211,139104597401805),(214,1080970025723109454),(216,616564265785070719723181252782),(217,1134942844319383581),(218,55919534564749182701256838),(219,118761685377159),(226,563012083009781840),(231,914274159763513375),(232,38690238422629056153649181),(233,1802321),(235,1121529913448865973),(237,2170465435547780508135207559380998),(241,4464630041924447559750),(243,69521167655635012883234963),(244,8117513204984638472271),(245,128654404575370),(247,9150666023438097121409),(249,8486322008206566809616),(252,918831641232777354),(253,8855504605810728960144),(256,136902620717201),(258,990910670579515462),(262,7084234306634415071249),(263,9298244486774964691100),(264,4464643538427194892313),(266,16980476092),(274,123616834470152191827386402),(275,1089998116370178217),(279,133605428486346),(287,1139531666031222972),(294,508950193299922958),(295,8633859939695872688142),(296,73450582438251033201696794),(297,711654512695713825),(300,100067639189650),(301,133053122248883),(302,118208171483271),(303,16711909521),(306,553991138517336086),(311,9150666030585660711041),(315,9039481123396276125721),(318,136905573802137),(319,35967941480513217115717658),(320,1572993),(321,9297807599670978142223),(326,1117019165250478158),(327,74960485190077466081837190),(328,828762947891413043),(336,8523224525001234538639),(345,8634040080387332194393),(350,12885426239),(360,16980312209),(361,75264192533143952200892568),(364,16980517009),(369,16711811229),(370,133055269265494),(371,13490135185),(372,549471593488007194),(378,16980517080),(379,16980312221),(381,4612230989720588820512),(390,1139547611231649980),(393,9335174003719402791057),(394,121510599254173),(396,639039),(397,4722659249284775665693),(398,4612194984014454849553),(399,133056678477902),(400,72544182757539843632652302),(406,783660423244464142),(407,136355683942519),(422,9150233644879191466009),(432,9298212917591000186938),(434,8966158070098450612428),(435,864778000343957537),(439,72543150100214118355427370),(445,576522881958748231),(446,9297667978736748150832),(447,75263602093174967797030929),(456,127005807689782),(457,4464621029225755320337),(460,1486246156249423882),(462,576527829425438775),(464,69823399006950929938399366),(471,1135039061318180942),(473,11677450286),(475,16980246685),(483,43985767317574),(484,43985767317518),(485,43985767284750),(486,544729283807335244198890954766),(487,70376932425787),(488,616559426281308066774648324153),(489,1094503366607356104),(490,136903694032953),(491,14430118095),(492,136905371951218),(493,1090001416717254861),(494,7600743148397011410975),(495,1116998270905163831),(498,14765686991),(499,4243043903368260198426),(501,124806650757288),(503,116562259992721),(505,2515288693821595256373964144181282),(512,14765686929),(515,102158585702495751690698770),(519,963870386419859479),(524,1089971726882881671),(526,16242155643),(527,103916131229862),(528,76473745663680668939780273),(530,508942496047554577),(531,75264155491030968220926090),(536,16979796113),(537,9335169527061300322457),(539,1139547060938940631),(540,1302685),(541,531473140380483654),(542,531473140380483606),(543,531473140380385302),(544,531472590289027094),(545,134704738697416),(547,1035947224662728838),(550,1117019164310954048),(559,133051511169054),(561,136903762043084),(562,119311441690777),(567,2072730),(570,75263639076759851607670918),(574,75264524470952838343073969),(578,8154397743114857177230),(579,4464621029225151258671),(581,9297843626821280489496),(586,4501523500381562552346),(587,8966176092193541439688),(592,15705383139),(598,1058389347302252559),(603,14497161361),(604,4169428061659701960721),(605,1094492921179791564),(614,194620672491619),(615,194621209395299),(616,136355885244595),(618,15705358563),(619,1089970077414260859),(620,16242262243),(621,139104596992181),(622,136355213410382),(623,2535600817311215543840439949131810),(624,126452092526694),(626,1089972277175771305),(630,133056343007334),(633,75264635376620353927921863),(641,139104932536501),(645,711654513233231905),(646,3947959048583220944927),(647,131949650665584),(648,16980123821),(649,75264635318065312367788238),(650,75264635367604908268863694),(656,75264598469620857803808968),(658,6789226074074862731402),(659,1117024664621293736),(674,12416606359),(676,139104395919572),(682,3800308532600855978026),(687,133606368051345),(688,576527829425643582),(689,8855491084563197567006),(690,130307833176253),(691,1080990366620901488),(705,12886196287),(707,67078128672830),(708,1089971726278975623),(710,616568194867789439816921628840),(711,127007418441806),(712,9150512907648506642489),(713,1121502422369616017),(714,139104932995265),(715,130307833077937),(719,14094540954),(721,9039454100151123853394),(723,626472924366146514227314466984),(724,11327998198126752551818059643479550248442963230754),(737,133057014095984),(738,136347697217651),(739,9298194954321861992519),(740,1117024661936726094),(741,1089998668676251814),(742,16712081628),(751,544997684567400496),(752,594258976740096120964541448222),(753,9150639020530688024665),(754,9187559540726467076264),(767,118211526967441),(768,10671595670),(769,2596457951153937278612136033460272),(771,4612194984014454841361),(775,38690090632502035968614432),(776,14832771217),(782,1094492920978464918),(784,4612194960923368480800),(788,76473745663680669208248497),(791,15053101678128404447290),(796,9187577558973267247304),(799,106114617516185),(801,1089941486755831870),(803,576527830230720567),(805,36574359997423614083653657),(808,9335174029561348661427),(811,136903694753961),(814,1117024664419229808),(816,74055450753084659509764157),(818,1117021365884346474),(819,4464404833902378016800),(822,450657931223581163911798767641),(826,117570471193471488694116358),(827,563012083009683516),(828,14315123789751604543522),(829,3947959048583220944913),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,3318029),(834,4868253719796054703968757376999456),(835,14794739135668052885538),(836,1053961623642407112),(837,14757953772949051621434),(838,3187043),(839,120960171851915),(840,12214329398),(842,968374535870169230),(843,72544182901656680908767246),(845,711649014735487006),(846,14315123807345938333762),(847,3285347),(848,74960485185556822413017150),(849,15052993570294320398402),(850,563017031751745598),(851,3187019),(852,74961887138098175719964726),(853,3187027),(855,1035908187906162790),(856,106115490021547),(857,1080944184179867760),(858,9335147005214604058805),(860,8117508757464802345108),(861,4169256928722756689952),(862,702641815480746012),(863,8966135552100313743542),(864,8855301932278463569979),(865,1116972981198831736),(866,1053922586415644778),(867,562985691509096496),(868,9335174031209676808397),(872,8855473062466562695215),(873,1089987120582672534),(874,515043509754858295831762706571),(878,106114617548957),(884,114363102126222),(890,684627416971264024),(897,16107184209),(902,12349448321),(906,4612167936026263920666),(907,1769629),(913,990907377346904210),(917,106115288719488),(920,396364600662482975),(921,100067236364351),(931,8855405529915917942896),(934,101167351849095),(936,819735405792378934),(938,120960239370393),(939,14228791503),(941,70728875764928901967896602),(942,133054732394574),(943,6604483876370390573082),(945,8966198589848968142992),(946,139102315061402),(947,122408203798455938494070850),(949,222109000089699),(950,1116998264596930615),(951,87421443227783),(952,1053963273178300555),(953,118209916428351),(954,1135006073687965820),(956,1139516820879204497),(957,13892788369),(959,100615985537171),(960,9150404801458388541468),(961,9150639029324163661929),(962,1099011915244781735),(963,9335151500565276950684),(964,9150449837458353037343),(965,4722659249284775673885),(966,623996737628375285744263356448),(971,1117024662808698958),(987,1035946125956661367),(1006,120960037675147),(1014,16980582545),(1015,14564384976),(1018,9150269686871960772624),(1019,4464643538427195088921),(1024,128651048616003),(1029,8855306451275415347344),(1042,133605160050886),(1043,864786795631353905),(1044,113810125013131),(1045,1080992019110371496),(1046,14832836817),(1047,1117024664687747178),(1048,968361341193633816),(1049,2287612463763440263185),(1050,4722659247634904252433),(1051,4353895526037841174575),(1052,4353823459647710224415),(1053,14564384972),(1054,1117024659587473438),(1055,8486326530506415587462),(1056,76171477090076993397162136),(1057,133049565028466),(1058,139102986346675),(1059,129207381934287),(1060,30409133081970023036149760904057323546),(1061,119311240405195),(1063,1139516820879220912),(1064,126458199482487),(1065,136354878636151),(1066,1121529914053157077),(1067,136351656632407),(1068,136353804632183),(1069,136354878374007),(1070,1117024664419311718),(1071,119311441715403),(1072,4353697344013394558998),(1073,11677474879),(1074,2535603294400404433204096216662081),(1075,1135043461982617785),(1076,69520318889213394820759599),(1077,8486466157489234174016),(1078,133605830647955),(1079,118211527385238),(1080,544997684231585830),(1081,2494931995422694782970579491487775),(1082,1094498968694874259),(1083,101717040849042),(1084,139103053750487),(1086,1802394),(1087,1139547611231568050),(1088,16980582607),(1089,105561304514607),(1090,1121502420356202632),(1091,13960290457),(1092,136905573982392),(1093,16175005903),(1094,118208171548814),(1095,118208171557017),(1096,716157013415608374),(1097,1094475326912929942),(1098,117110606110860),(1099,4722875425365692899360),(1100,1121530461325631671),(1101,58335135439958580807794768),(1102,1135035757548716094),(1103,138553901146214),(1104,4722659249834732945440),(1105,132504104657065),(1106,16175005897),(1107,1135020364050055227),(1108,16711885004),(1109,5132066196407472244550160046497961),(1110,1134987379708313724),(1111,864771402066083904),(1112,80273610948666),(1113,1135011022027235484),(1114,1135013221318951068),(1115,9298086841542525706255),(1116,8486497687635838484680),(1117,16980312271),(1118,14832771279),(1119,16980238489),(1120,16980353224),(1121,8486326528306385674374),(1122,139102986444973),(1123,1761488),(1124,6825826766117115576342),(1125,13892837515),(1126,5829734112983526015006),(1127,1094503367077175502),(1128,1704136),(1129,8855473083357954695207),(1130,601702334265841999153923293240),(1131,136904768413849),(1132,16913350779),(1133,75264487744115471537578184),(1134,139102785274066),(1135,1135043459901522039),(1136,1139544860908986573),(1137,38689795484593556201660433),(1138,133605160050838),(1139,1117005969500332110),(1140,100067303014454),(1141,106115221545105),(1143,139101174358189),(1144,133605830877331),(1145,1040432131183337622),(1146,1769672),(1148,819739253143093302),(1149,139103993176218),(1150,136353804116026),(1151,563016481593065532),(1152,1117010365936230430),(1153,119309226680439),(1154,96217939001483),(1155,87421711753363),(1156,1139547611231617208),(1157,517946946456313882),(1158,1094492919233200275),(1159,7084265876919165763648),(1160,15436898511),(1161,623997044361407779714067169424),(1162,788217356300238987),(1163,594269252609342146939411882022),(1164,1117025761380720704),(1166,1139547611231699122),(1167,10671538323),(1168,614090802156015483349516877968),(1169,8486470661088258187398),(1170,55011437963709049100222495),(1171,1139547611231748312),(1172,76473745663680668939722921),(1173,1769553),(1175,139104395731117),(1177,136902151168153),(1178,16980484301),(1180,990907380568522891),(1181,8154433764214355206280),(1182,9335142493367700218065),(1183,11678236735),(1185,120960373612683),(1186,1134992872366907451),(1187,9335174031206992150696),(1188,1035913683047817277),(1190,113810125037703),(1191,74962256289160680241053752),(1193,1769677),(1194,136355683680375),(1195,576527828351696951),(1196,355810761995763743),(1198,133056343752823),(1199,1035914786183626779),(1200,1094493471136538771),(1201,65289927075298683755561039),(1202,4464503913093844484121),(1204,1802441),(1205,72544035606954758604668942),(1206,1116994424628682904),(1207,70376663900219),(1208,14765203601),(1209,2039953),(1212,8855121781696299016225),(1213,1116991675178483832),(1214,1135011022362738844),(1215,12953493680),(1216,968389382498336903),(1217,4722929492202868924445),(1218,3947882487389488463886),(1219,2028404384168011861222355525255174),(1220,6789163014883785252999),(1221,1425454),(1222,1040449725516931207),(1223,70377133752379),(1224,37783433413511580656222258),(1225,9150454358654328406168),(1226,118211594494102),(1228,136903761977547),(1230,7674638260566769148044),(1231,35667111987164711735386134),(1232,4722911482202070376473),(1233,14765711513),(1234,133605831123098),(1235,136903627767965),(1237,9187559534128390611151),(1240,544971292731113504),(1241,391843957598208031),(1242,950327147246575638),(1244,8633792384058772209770),(1247,7084261359569871495198),(1248,36876591447815424003498039),(1251,4169243409676597600270),(1252,139102315430088),(1253,4722659249284238778385),(1254,1135007169910759478),(1255,972895731106586825),(1256,463901001410535438),(1258,950324398400258070),(1259,139104060407989),(1260,9335169527061367455956),(1261,76170960576725028734124079),(1264,553978492321464352),(1265,116010692018355),(1266,806231205188165770),(1267,126458199982199),(1268,12416393279),(1269,9039481123398356762680),(1270,1769679),(1271,132505916866767),(1272,9150548930945954291766),(1273,16173744174),(1275,6825826766117115674646),(1276,4353895519991332724758),(1277,1080959577744744497),(1279,1080943079768596527),(1281,16980541628),(1282,515043509754858294182025461899),(1283,1116998273120706712),(1284,9298276039463032750258),(1285,16712081629),(1286,1035913684591624253),(1287,864749956622573611),(1288,7084252354570109820987),(1289,118211393167510),(1290,1090000867967975594),(1291,16175046872),(1292,106115087360146),(1293,1859759),(1294,1810632),(1295,133605092835482),(1296,563012083009585200),(1297,2028404386284037923462673126735878),(1298,1121529362887942356),(1301,15772303565),(1303,136355885326525),(1304,98968060395688),(1305,14497259731),(1306,995413729243398294),(1307,990907372111781902),(1308,69519064501597088688603178),(1309,1139547611231781084),(1310,16174973137),(1311,7600878300365559554063),(1312,136353804820632),(1313,626470204061646434574234353836),(1314,580990743364321294),(1315,10671513742),(1316,14228791441),(1317,14765686987),(1318,136905573990569),(1319,9298239976027773534337),(1320,76171514195240371220742273),(1323,6715398548333900587023),(1324,139104060383445),(1325,14765629585),(1327,1099011915513651410),(1328,4501275802401184669725),(1329,136903627784342),(1330,1053963273178300620),(1334,563012083009732682),(1336,14564294809),(1337,1089992070667092180),(1338,15502655534),(1340,10671595662),(1342,12952510513),(1344,139101174431901),(1345,3800425643785434161174),(1348,9335147007963584700620),(1349,544997684231815238),(1351,136903627768008),(1352,128657222754390),(1353,69820188958170200666505248),(1355,118761685926023),(1356,133605160050823),(1357,139104597115068),(1360,8486475169637500305608),(1363,136903963369680),(1367,15906521293),(1369,864786796167815192),(1372,1121529913046130869),(1375,11677458487),(1376,1121530462130938039),(1377,1080992019110232231),(1379,1139547611231625431),(1380,9298276039463033012434),(1381,544999334170386520),(1383,508950193568473105),(1384,508950193300037649),(1385,139104530301141),(1389,4611978784841914384401),(1391,1135041812513849533),(1392,139104597409992),(1393,1040450275608510671),(1394,4464621008333423632416),(1395,10671538315),(1397,968374535870177414),(1399,9150404794861318774800),(1402,562985691509030944),(1405,133605831139445),(1409,9335151511563212128465),(1410,9335151511563212128460),(1411,977398780709626015),(1412,65289816507438526236926088),(1413,1067423488015138896),(1414,990879339733221515),(1416,66498742214450520209424524),(1418,544983389170819097),(1419,282281160218219458583758716934),(1420,13758603409),(1422,15704481907),(1424,8597223194669492920498),(1426,136905506873549),(1436,8486475169637701632200),(1439,1085488470569894092),(1442,100615985414279),(1443,8855306451275415355536),(1445,76473745650166570851860680),(1446,1139547610761756872),(1449,1139543212648267957),(1455,972895731106177177),(1460,76171477315286115515269330),(1461,1139544311555875029),(1462,972895730301067417),(1463,1139544311555596466),(1464,1139544311555612853),(1466,103915527168138),(1470,1089992070465749194),(1472,1139542662825058485),(1473,16175038676),(1474,1053957775351300234),(1477,16175038679),(1478,2072792),(1479,16309215433),(1480,7600923328665922953231),(1483,16711811276),(1484,14832697501),(1485,132504104665233),(1486,1040450275608092807),(1487,1139539913106366621),(1488,1121523865061089449),(1491,1121502422705299632),(1492,1089971726278901906),(1493,1089998115698892935),(1494,76473229078266168074403995),(1496,136902151110809),(1497,9298280542513307295960),(1500,133605428011155),(1502,76171514204260216671445193),(1503,1135044011537080521),(1507,139104597278893),(1509,1139544861915488429),(1510,9335169527061300281544),(1511,136902151209143),(1512,1094493471136735379),(1513,1121529913046376658),(1515,103916064104594),(1518,106994436554917855330123818),(1520,8966090515553747280019),(1521,100615985512595),(1523,136905439781066),(1526,1139547609419415733),(1529,16980582608),(1530,1139544311153000629),(1534,9335151511563211866289),(1535,2072784),(1536,136903761993935),(1537,76171514204262965718819000),(1540,100615985504398),(1541,138554572234864),(1544,100063947743286),(1546,1117021362126258219),(1548,2535600816101219682461846952345634),(1552,819754099772031030),(1554,129204830912566),(1557,14765605011),(1558,1139544860908757149),(1560,14765645969),(1561,106114684625049),(1562,139101174407321),(1563,106115221594269),(1564,7121294492848293650486),(1566,4612231017210392829981),(1568,869296444452053046),(1569,1117025762320244814),(1570,508963937799643153),(1571,119311106113690),(1572,4501487493026295537711),(1575,98416425255046),(1576,1094498968359321746),(1577,14429708435),(1578,8486470663288824971407),(1579,8486470663288824971398),(1581,133605831139506),(1582,133605831139509),(1583,1094498968694866066),(1584,4612194960923368357905),(1589,113811735699591),(1593,43435205845006),(1594,10671472779),(1596,73148498413213370851410054),(1598,1080943079298834479),(1600,134706416558269),(1602,73148498413213370851410063),(1603,1040449725516693654),(1604,508942495175229454),(1605,941308952808382478),(1606,139101778206877),(1609,963870386017198219),(1616,562982392705753130),(1617,121510062317725),(1618,121510532079773),(1619,14497251535),(1624,136903963386063),(1626,1035947225669755014),(1628,1117010365533331514),(1629,9335174031210683580598),(1630,9187577560622870315190),(1631,7600770206281880879162),(1632,927828394320977935),(1634,463918595744325646),(1636,4722875446807444717585),(1637,12215107647),(1638,396364601467789343),(1639,15772262554),(1642,1080950782457413659),(1644,134156727894231),(1646,118761417474251),(1647,136903225057464),(1650,75264635363083714307678375),(1651,120960373588143),(1652,4169428079254035374094),(1653,98967590600762),(1654,819754099772031039),(1655,112712559599764),(1657,96217938968711),(1658,96217938993287),(1659,10671562899),(1660,810742502202261534),(1661,75264598406562216347639958),(1664,9298276039463032791218),(1665,136904768585912),(1666,136904835604649),(1667,16443400371),(1668,4353895526038982221862),(1670,100616455315603),(1673,134156727500975),(1674,968370137823658119),(1675,833262149740863630),(1676,87421577379898),(1678,968374537145409671),(1681,4722875446807444709393),(1682,100615985512601),(1683,819751349247926335),(1684,73450730012249808406995078),(1685,91819892392071),(1686,450663373493067593852149555342),(1687,9187532497135450030186),(1688,968374535870103697),(1691,1974499),(1692,1139547611231781052),(1693,8486321992267675230262),(1695,6715263404610951700495),(1697,6789199049178161004692),(1698,128656686178451),(1700,136902151110825),(1701,8855148803289835233310),(1704,127004197077022),(1706,9187577558973266985127),(1707,129207381500043),(1708,932325396946477086),(1709,4464621031976145002543),(1711,132505916866772),(1712,9187577554575019221164),(1714,1117024664621359272),(1715,131957033476281),(1716,562982392370028573),(1717,138549069307934),(1718,1121502422369714342),(1719,128106997809320),(1720,16174882969),(1721,1116976276444995642),(1723,106115154387089),(1724,106115154436265),(1725,14497251528),(1727,118760209195161),(1729,1080981022584717456),(1730,16711614617),(1731,12282224787),(1734,4612231017211802509372),(1735,972895727415115923),(1736,115462479495307),(1738,8597218685024632193230),(1739,4612194984016132825105),(1740,1139516820946280621),(1741,1089972277175812262),(1743,76473561182725833286451372),(1744,4722875449006535221265),(1745,136902151209113),(1747,76472675504764833776664624),(1748,8892199938323725557814),(1749,7121262966551994310710),(1750,1286298),(1751,120960843440335),(1752,14430109900),(1754,7822360836893427728552),(1755,136902151209141),(1756,1117019162029252638),(1757,14832836823),(1758,716156463526002742),(1759,76473265944725569427308700),(1760,87421443252359),(1761,508942495779250208),(1764,4353895520541424107599),(1765,4353895520541424082966),(1769,1121521114201645228),(1770,73148498417721920294600872),(1774,136902151168176),(1775,1053941280395296874),(1776,9298276032309361516649),(1779,96217939026059),(1781,927840490828922958),(1783,549472143847800858),(1785,481917598943272974),(1786,302093037177474016524588507191),(1787,1139547611231748280),(1788,481918149437243418),(1789,136905372475561),(1792,963853886832238615),(1794,1053942371987087403),(1795,963857191876902935),(1797,265738769448386574),(1798,1035926881885814886),(1799,139101174423733),(1800,3800277003555106447374),(1801,133605092442262),(1802,133606300901577),(1803,133605092892873),(1805,355825057190371342),(1806,391843957598109727),(1807,549472143847866394),(1808,57126467852216594332057647),(1809,3800421135787424604191),(1810,87421510344839),(1812,1139544311153205436),(1813,1121523315305357481),(1815,4501275802401721540637),(1817,1080969473349263407),(1818,70730646769417284110114830),(1822,121510598779033),(1824,106115489980561),(1826,9150688561780017922200),(1827,106115489964177),(1828,16175046865),(1829,9187573050425635963059),(1830,105561371598912),(1832,96217939001489),(1834,87421711687819),(1835,98967926169768),(1836,549472143847866410),(1838,4501523500931586908202),(1839,136905573728409),(1840,16711917785),(1842,562985691509096480),(1844,9335174031210683621558),(1847,14765621401),(1848,14497210513),(1849,118761282838673),(1850,14496800913),(1851,10537345169),(1852,126456051982451),(1853,4243021385370123362333),(1854,995364244709793852),(1856,16242262139),(1857,247607957310063223079140941863),(1860,128656685883470),(1862,16711885007),(1863,1121529912375124149),(1864,4612194984015327354909),(1865,14497251473),(1866,119311039062169),(1867,529893349396011804996387618959),(1870,4169256928722756698144),(1873,136903090479249),(1874,16711803037),(1875,1139535513248047272),(1876,136904030412957),(1877,16175038609),(1878,1117021358501781547),(1879,36876185371726380062203933),(1880,9335106449725394845819),(1881,136355146326136),(1882,128653464657950),(1883,9335151511563211907253),(1885,15704498299),(1887,128655075270710),(1888,1080992560945946667),(1889,1135043457754038391),(1890,1135035759562022942),(1892,1080963428250927248),(1893,927828388549615631),(1895,1053968764628787306),(1899,614087780320883600220469518383),(1900,16913416315),(1901,136351656632378),(1902,1117010369157455950),(1904,9335147007963584495797),(1905,1117024661198004336),(1907,8855473044873370263623),(1909,139101174341777),(1911,1135033564296872055),(1912,1117010365802012700),(1914,1117024663345487984),(1919,136354877857850),(1924,131957099815024),(1925,128658296496230),(1926,69521167673662056447795350),(1930,8523418197380820164758),(1931,15705333927),(1932,1022435325195247754),(1933,136355684073591),(1935,1116971880411979792),(1939,1135035757279698987),(1944,1117024656970113136),(1946,1080990362393010288),(1948,4501487472134567878682),(1950,76171514204247570341306537),(1952,119310837670039),(1955,13960315033),(1957,69520208325863988654358696),(1963,127003794472984),(1964,129202817450008),(1965,1053968771004162154),(1967,1080990368768385136),(1968,1035945572509343772),(1969,1080992568866095151),(1970,10671497355),(1971,100615985438855),(1973,1094492917622554763),(1979,132505916874905),(1984,4722659249834531618863),(1985,4722915986900672561183),(1986,4353679326865904680982),(1988,4722915986900672438303),(1990,1117010364996706320),(1991,15906685155),(1993,118209849516191),(1995,133051108515864),(1996,128653062004760),(1998,4169428079254035488785),(2000,3800421136337515962385),(2003,1040432681274564746),(2004,16175038617),(2005,1117010369292337304),(2006,74962256217145972794523792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2399824 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d1a2eec57b168d 0x172415f81a5035a 0x176e2ed8eb6909b 0x15ec15f8d991bd6) (w 0x17240d2884d0aea 0x21342ee83ae909b 0x6b40d285c9057e 0x107c19f40d381a6)) (q (w 0x19a43ba41a5856a 0x15b406941ad92f6 0x17264218820883f 0x37aa2eec3f517fd) (w 0x34c451892f1c1e 0x19a43f44843883e 0x8dc6f5484d8126 0x228c5e7834308fa))) (q (q (w 0x210c3f5884d057e 0x2b0a069c41f01a6 0xf7439e441f89f6 0x13ee28f858c87bb) (w 0x2a6a28fc40919cd 0xf322c6c3510bb2 0x183a1e6c65b06b6 0x29ca2ecc65f0ca6)) (q (w 0x13045ff842b127a 0x71c27c882a8c1f 0x35b44848df70b2a 0x24720e3c093057e) (w 0x13e646c8e811e2e 0x20ae3d3862d0f89 0x3ec01e82770f09 0x23640e3882b0562)))) (q (q (q (w 0xa540738f990ca6 0x3a0414984f91d66 0x135413b85b48f0b 0x13e475982b10f0a) (w 0x3ec073803d1f32 0x71c4158293052a 0x9de3298e8111b2 0x70c16b8f1716dd)) (q (w 0x194c74088d9038e 0x1e1608585fd04ee 0x196c21e840511a9 0x3ec01e8277053a) (w 0x23640e387850536 0x136a3c2c6531d02 0xa6c0e182d70bae 0x194c74088d9038e))) (q (q (w 0x178c3c241c384ee 0x42c0e180d701f6 0x115c5c6410b8bfa 0x135226dc8d90387) (w 0x1e1662d84111e2a 0x13fc421c9eb0b69 0x13fe073829b053a 0x136c27f84d51085)) (q (w 0x3a0432d810b1f32 0x42e13b829d0ca6 0xf413bc4570879 0x101420880d7124e) (w 0x13542db829b09e2 0x3acc48e85cf09f2 0x196c32981c70216 0x992085c8d91d02))))) (q (q (q (q (w 0x182c75940db81b6 0x71e2db85bd0b9e 0x196c32980db080a 0x42c75a88d91d02) (w 0xf420881c684cb 0x3a0432d865304ca 0x71e14e8f9911b2 0xdb41b488c10ee1)) (q (w 0x2a6441284d50302 0x3a0462d841117a2 0x145c460436991b2 0x249c26a8bc706db) (w 0x178c48e85cf1ba6 0x1cac0e3845706d2 0x71e46c8e810ca6 0x37dc48e8b2109a9))) (q (q (w 0x71c46c8e8109b7 0x9961588264838f 0x24a27cc3051dc1 0x178c13244ff8ca6) (w 0x20ac7598f991522 0x27aa132c1c709fe 0x10441b485b708ae 0x13fc41582b104ca)) (q (w 0x196c32981c71d66 0x136a0e3cf991d02 0x71c46c8e81058a 0x175420685b6838f) (w 0x1b6431686e484cb 0x136e5ff88d886d3 0x8a421282eb1b4d 0x292451e83691e12)))) (q (q (q (w 0x20ac26d83e3093a 0x42c75a86530126 0x3a0446c8265038e 0x1014666806e8217) (w 0x3a0442588dd045e 0x127426084571d7e 0x99474041c791b2 0x26240c2426591b2)) (q (w 0xa8c4158eb1084b 0x16f430588d9053a 0x193c57087dd0256 0x30ac52083bd1d6a) (w 0x212c1aa81c7045e 0x196c3298eb304ca 0x25a40858ebf1d02 0x127443e84c108ae))) (q (q (w 0x1b24454410b91b2 0x3a0424e84c10216 0x42e46c8bff11b2 0x1c7439c81610db5) (w 0x173c2d941c784a6 0x146028828084cb 0x2a22137c26f0501 0x126c3ee44db86a6)) (q (w 0x1b26005892289ff 0xa02395c673112d 0xc8c2aa47dd94a2 0x210e02189848aab) (w 0x26421e0c3c107b5 0x250c3b843db8bd2 0x21364a189388ee3 0x20e20e8c67303a1)))))) (q (q (q (q (q (w 0x2a0c18c48398bf6 0x225e1cf8bac90f7 0x82a451c327040d 0xd4429048d5864e) (w 0x230e00588c28a43 0x22e2192c325050d 0x19cc47148b986a2 0xc9e193883291c7)) (q (w 0x10fa2c3c0430b0d 0x10c43948ed8be6 0x10ce23d843290e7 0x183227dc51709f5) (w 0x19cc54948f78cde 0x246e10c83428ce7 0x245a350c2810d41 0x10c4244917857a))) (q (q (w 0x19c633881349093 0xcd2491c8c1146d 0x2e8219ac3290502 0xb0c14c85051e82) (w 0x6a628c81a90aee 0x572223c029088d 0x188c1ed47dd8fba 0x26e337809a87b7)) (q (w 0x164a471c16911c5 0xae42d341498292 0x10de23484368573 0x24f20f3c0f503cd) (w 0xaf435045a7897a 0x10f405c860a8d43 0x3205cc65b0ca6 0x1e7221ec2cb058e)))) (q (q (q (w 0x87c193460b939a 0x24c61ad8838925b 0x1ea249bc51909a9 0x236249cc7d50c5a) (w 0x117406d493d893a 0x25064df873481b7 0x115409883710301 0x250e2088f6b1c26)) (q (w 0x16624a5cf4b1169 0x13141c6894b0672 0x574107856b0aca 0x8dc0d645658126) (w 0x57419f8341056a 0xd54724820f0aca 0x57424d849f0932 0x5742b78093093a))) (q (q (w 0x5742b48093093a 0x1a220d6c093093a 0x130406983c50ad2 0x5745c1835312d2) (w 0x1b9a107c1ad0126 0x2cfa15ac6eb0cde 0x2ffc5c183f90846 0x202c26882928acb)) (q (w 0x237415d8d790c92 0x100c6c181ef077a 0x383c4b4856504de 0xf145ff88c50982) (w 0x6b4107809301a6 0x6b61828bf48127 0x83e3dc86690f75 0x1ee2137c8530269))))) (q (q (q (q (w 0x22aa15dc7b50cde 0x16660c68093057e 0xafc28c8df7044d 0x4404942278126) (w 0x166611385988023 0x1a261a18e0f0022 0x1d2a1c2c385083d 0xafc34442838506)) (q (w 0xf0c200441f8126 0x1ac3734689815e 0x22ae32c82089017 0x36d445580630d11) (w 0x11c401c83b3168e 0x2b0444c8ce5004e 0x9b413c8193052a 0x22d4499818d034a))) (q (q (w 0xd0c3868219083e 0x24c15f8137179e 0x19ac39440278cb2 0x4402c80398e5e) (w 0xd0c38681c1083e 0x1a260138093057e 0x366c19e81fb1a71 0x62c1848d990626)) (q (w 0xc4e04982bf031e 0x24c0c685790571 0x1a24189841e867b 0x22660358ce8883f) (w 0x19ac37687f9101e 0x1fcc7d088089157 0x6a445586e70e06 0x18641d984690b5a)))) (q (q (q (w 0x34c0e68d790cae 0x164c1a18d6d0cb2 0x107c01c80591b36 0x24c15f8689004e) (w 0x164c38680108b27 0x9c20f803900b2 0x1b52013c093057e 0x1cfc0ac8fa71b6a)) (q (w 0x9c03180750c86 0x11a41c680d31266 0x33945a3898b08e2 0x6946aa84f51572) (w 0x4413c8ac101ca 0x2f3c15f834303ee 0x2ae476c82090126 0x33944c58d5509ea))) (q (q (w 0x6940c980e504f2 0x8645e781f70022 0x16604982bf0686 0x36d445483c31409) (w 0x24cc49f84011f4e 0x2b0423880e5071a 0xd0c0fb801104f2 0x1640498bcf057e)) (q (w 0x9e46aa8ce5168e 0xd0c0fb8011034a 0x1660498bcf057e 0x202402186270ac1) (w 0x6963da881d0fe6 0x181c4548a2b100d 0x24c2b0880f0dc6 0x28ac45443c381a6))))))) (q (q (q (q (q (q (w 0x28ac3f8441f91b2 0x1fe437086071152 0x262c6bb841f0786 0x6a40d28d071af2) (w 0x35b40e686190b5a 0xafc1a181c11e7a 0x24c02c865708d2 0x1eb21e1c0d3004e)) (q (w 0x107e36c87b11132 0x69420f80430785 0x35b430c85ad0352 0x3cf40e6898b08d2) (w 0x35dc6bc86570382 0xafc069834300b2 0x1eca013c0270126 0x15c446c40598aea))) (q (q (w 0x6966ee809281a7 0xae40088d991ba9 0x24c15f84210b32 0x2d1a0d2c027034a) (w 0x24c15f81af0292 0x5260138599034a 0x35b418987790481 0x9c2cc80930292)) (q (w 0x366419e80108293 0x24c15f85990292 0x89c0084149804e 0x5245d3884f0612) (w 0x9e0498027034a 0xd0c0fb847d0021 0x24c15f8bcf1bf6 0x17dc39f4011804e)))) (q (q (q (w 0x15a446c40278e82 0x5262fb88688127 0x13ca0d2c5450b6d 0x4466541a98ba2) (w 0xac43dc42278b06 0x17bc09a42418df6 0x38cc66088a28573 0xc4e06c8324857f)) (q (w 0x1e3a19ec9410e91 0x10ac2f343c38eda 0x1e3c2fc87b0883f 0xc340ff8a3a88fb) (w 0x1d1411486ce83ff 0x1c6a27ac73909e7 0x30b20d9c9450366 0x4c445745938bae))) (q (q (w 0x3b9c3f245998266 0x135c16683108baf 0x18ac3d045e784e2 0x355c01646898f1e) (w 0xb676c8e810952 0x2df450a855908c5 0x122424784230096 0x2dd450a46d5874e)) (q (w 0x1b861cf85590c9e 0x15d445484a50daa 0x3a0236aced91d02 0x15d4370473f8ae6) (w 0x285425288fb0096 0x3a041cf8ed90ab2 0x1b542818bec8097 0x2c2c5a644a59db2))))) (q (q (q (q (w 0x107425f83e30712 0x12c36a8ed90ca6 0x193a1c4c5070b86 0x156c0fa8503883a) (w 0x3b6474084a509ae 0x1db62b88e808dc3 0x1b543bcc41d097d 0x135c2ad8b4d0702)) (q (w 0x12c76c8e81094a 0xc2407682d28703 0x1204209864f030e 0x1de2169c4530896) (w 0xd6c1ca83c707c6 0xb9474083a30eba 0x1db4276838105a6 0x28541d383890daa))) (q (q (w 0x129426b855b0dc2 0x1f22169ce811db2 0x193a172c7a70c56 0x197c329841d1c42) (w 0x15d41d982e51db2 0x170c32f82d30022 0x3b6425284d70ab6 0x1b5430f829d1d02)) (q (w 0x140c76c42d38712 0xffc1f180b48703 0x193c2a38653097e 0x16341aa86d50b86) (w 0x3b64016818b0bce 0xb4c16682e50096 0x185c3208380816b 0x62c2f383890daa)))) (q (q (q (w 0x2d476c802d05a6 0xd601a8b08816b 0x1b541c480b50c3d 0x1e9205ace810ad2) (w 0x189c3e642d39822 0x236432f84ac85cb 0xe2624e80928703 0xf601e801100dd)) (q (w 0x39429186b51cd1 0xe3448444a5831a 0x1c4431386fa895b 0xf4236882489db) (w 0x2d41ab85710b8e 0x229c3d5450391b2 0x10a621488da8b1b 0xf2069c49d01a5))) (q (q (w 0xe041f48cc5171e 0x302c05a84b70dda 0x11dc2c686270712 0x1274069889f143a) (w 0x171c412803c8b87 0x15cc2e145e786ae 0x9322e1c49d11b2 0x12dc36c858d0a06)) (q (w 0x1b642b9858d0702 0xe2460588d9096e 0x127450e849b1152 0x372444f43898b86) (w 0x32f22e1c4050cb6 0x28aa2e9c5d31572 0x163422b88a90b86 0x23642b888d90ae6)))))) (q (q (q (q (q (w 0x1b6431386ec8b87 0x8bc1cf84628c83 0xe2405a85c3007a 0x6042dd45c391b2) (w 0x113c2468c4f0182 0x8bc2088a97074e 0x1ad62a188d88cbf 0xe542e183890409)) (q (w 0x140c46c83a30b1a 0x1ad45e9820586aa 0x23641d1839f016a 0x140c20682048a07) (w 0x23641d1839f016a 0x1c6c313872e840b 0x16341c0824c8a07 0x29243ab8c0b0c82))) (q (q (w 0x12fc244840d1abe 0x81405a83890b86 0x15c42b985e6840b 0x2d446c85c3040a) (w 0x147449a8b4a840b 0x293451d8df7071a 0x7fc08588451462 0x2d410285cf0712)) (q (w 0x21dc5dc83108703 0x28c41c082cd0586 0xc340ff810b108a 0xe061028389016a) (w 0x15642e788a91499 0x2d41028a3b0702 0x12b4252438d8712 0xe344a3827101ca)))) (q (q (q (w 0x28ec18683810aae 0x2d41c4820503fe 0x1354070865e816b 0x47470f824318b6) (w 0x386208822f091a 0x5fc42d84631531 0x167c1d380c31e32 0x387c08e8a1f1c26)) (q (w 0x16cc2db84d50486 0x384249863d0b7a 0x38632a86270822 0x81637882b10e91) (w 0xe064b882e71439 0x80617183ff0401 0x23421c4ce810269 0x25a4221438d85ce))) (q (q (w 0x39ca221c4b305ee 0x129658c8db11076 0x94c1b3847b1ce1 0x12b61628e5e84a7) (w 0xb2c53880351181 0x12bc25584b3031a 0x31044f886a8806b 0x4d228ec29d0022)) (q (w 0xd6c0f145579e36 0x464139811483c7 0x3bac49782b48233 0x8e4019804084e7) (w 0x10642c81348067 0x1efa2e1c5cf1499 0x1f8a2f3c72105e2 0xc2c4c946a983c2))))) (q (q (q (q (w 0x5a436b46b58022 0x170c4a346d58f22 0x84610886fc8dc3 0x13123aec3e91b41) (w 0x1bc2293cd650a4e 0x13a222ec74908ba 0xf743df40198032 0xd7c0d084ee87bb)) (q (w 0x2c694435f8caa 0x1db65388b8c89df 0x14d61d683b10a69 0x6ee0df81bb09d5) (w 0x24242e18271128d 0x30447941bf861a 0x134c436427184ae 0x12d625a8e2889d7))) (q (q (w 0x2dc40ff83110619 0x1ecc26587b08b87 0x1e8669d879c8ef3 0x1e9a3d6cb990985) (w 0x17dc6e442e585ca 0x6fe0ff81be8f93 0x1b8c17384291491 0x15fc0b6816f0e0e)) (q (w 0x15b433b880883ff 0x1fc64078573100e 0x203c5cb81ff03a1 0x126c24f8725093a) (w 0x744452880883a3 0x74624d8a1d1152 0x8320ffc6d50e69 0x1b2a106c6db0106)))) (q (q (q (w 0x8340b381690106 0x4ac7128a78841b 0x1fe62bb87c28dab 0x443e0884f8bee) (w 0x15cc41581348f83 0x4414083c50632 0x229e41583ce914b 0x229a3e0c7c11149)) (q (w 0x203a452c7a70502 0x220a453c7b10c42 0x11a401548ab8022 0x3a8c4a48a3891a3) (w 0xecc0f0892d0dc6 0x9c7ad87b10af6 0xf41e283190bee 0x1f046358135016a))) (q (q (w 0x4414085770ae6 0x234405a83c50632 0x115c01585e28f83 0x3e6415888f70f82) (w 0x1424008882b0cb6 0x15b478487c11d66 0xac2bb8f0a8057 0xac45f88d88057)) (q (w 0x178e07e89808057 0x42a015c5730055 0x1b12468c2570ae6 0x2344458862d0ae6) (w 0x1e1a015c73f0056 0x42c46c825509a2 0x1224247812f0ae6 0x24f41d280b50022)))))))) (q (q (q (q (q (q (q (w 0xae2b9802b0e7e 0x11ac0e385ff0989 0x441b380ef06ce 0x71c3bd836689a3) (w 0x137a39fc0110bff 0xb9c47a4197832e 0x188c2f480ba85cf 0x15c439340bb8e5a)) (q (w 0x130c74a84c089bf 0x3e407986c28ef7 0x250c0988c5e91a3 0x20ec41248db9c26) (w 0x317c208859f09fa 0x236c07988d10266 0x17d4000885b0bde 0x234613d85fb00de))) (q (q (w 0x49e09481270d85 0x23462f788d10e91 0x2f5a13fc2f304fd 0x11a426248f38186) (w 0x1afc2b484d491ef 0x15ac42d84690822 0x413d85fb00de 0x69430d48fb8bea)) (q (w 0xff42058aa0834b 0x2a821fec469147a 0x2834070492d939e 0x1354407865f093e) (w 0x298c0d286bf0b9e 0x17ec037841108d2 0x9ec42d85f50002 0x4cc0c040e18bf2)))) (q (q (q (w 0x236c2cf80f901e6 0x54446884630822 0x1bc2fa800101c2 0x321a0d2c27b0bf6) (w 0x104462f813101e6 0x17d400081a501c2 0x69613d85fb00de 0xc0e18183070025)) (q (w 0x118c1aa81a90895 0x241404588b08353 0x22c5a246bf82b2 0x24165f186be91b7) (w 0x207a497cabf0d21 0x205431684d504a2 0x160c14085570b36 0x94640a862d0022))) (q (q (w 0x10444d287651591 0x155e08e811f0e5a 0x193c37585470eb9 0x1fa440d84b3094a) (w 0xbac140857b0ade 0xbcc41182f10e5a 0x155c12880110f96 0xc4a128c74909aa)) (q (w 0x39246d84313854e 0x172409a45579716 0x225402d8d9e9267 0x130c58c8a490886) (w 0x36dc358405b8966 0x207c44088208d63 0xe2240fc66f0cd6 0x35fa1c4c0a90002))))) (q (q (q (q (w 0x14a41c4482188f6 0x35c450e8fa88713 0x17262e48388912b 0x1924211853f0911) (w 0x183c4b48bcd0982 0x3a0476c80b5083a 0x2064454813e926b 0x19242b285a70782)) (q (w 0x12743078bff0982 0x24d449980a90002 0x600080a9078a 0xc7a054ca0b0b99) (w 0x207c1c4413f8002 0x17742e4431f9026 0x1f9c409831f1032 0xfca000c13f0002))) (q (q (w 0x25a47d6413f8762 0xe263568406863f 0xa1d8c2a70135 0x37cc1058263043a) (w 0xe0f08def05d2 0x1a4c0928123000d 0x87410d81a30006 0xe0f088a311aa)) (q (w 0x4407e80f5115d 0x2f342458aca800f 0x230442f822e8247 0x1a92092c70108ce) (w 0xc6409287110c4a 0x1c3c38385eb0e12 0x151c4ec412588d2 0x6454588c106f6)))) (q (q (q (w 0x2b2c2df85c10e22 0x10d4382866f0a12 0x20ec1d5846708ae 0x11a438785eb08c2) (w 0x132c2b6870b0002 0x1c0438381250002 0x3d6438085770e12 0xf1423384968033)) (q (w 0x48c00041258032 0x119c22b81250e1e 0x48e234870708c2 0x15c409185690e15) (w 0xc8c00886f88247 0x4962bc86f71566 0x48c0928f990269 0x4741798f388347))) (q (q (w 0x15e462386fd0dee 0x437c84110022 0x1c3c0d185e90bde 0x3e6437d870908d2) (w 0x23720d1c4670246 0x11842f480010822 0x49409a84690e1e 0x68c38881231f32)) (q (w 0x4943378f56824b 0x2b2a092c4690e1e 0x48c26a845715f6 0x49438384690e1e) (w 0x10c37d41a38e16 0x15340ee85368437 0x2a2c1ac86a30d02 0x2b2c13481bb0b82)))))) (q (q (q (q (q (w 0x3a0426586fb0c1a 0x19bc28481a30002 0x1c1437f86f30e16 0x1c2441d83ab08ae) (w 0x1c1c2f580190246 0x66234870f024a 0x1c1c2f586a50e21 0x1bec7cc80430e1e)) (q (w 0x11a409181250347 0x4960ce88428247 0x119c09188c11715 0x15a40d140198032) (w 0x357c205892c8247 0x24b20d1c9ef097e 0x645538d5f0812 0x15b400c8a170246))) (q (q (w 0x642a441238ad6 0xd4459c41bb8246 0x48c0dd84ab13de 0x2091c56b0032) (w 0xdb449341bb943e 0x385c50e41bf837e 0x9a607d8962843b 0x1c1c6f985710e11)) (q (w 0xfa413486f913a2 0x1b2c38086f713f6 0x1dc0438085008a 0x1c2c00c8c7500c6) (w 0x9a637d86fd0246 0x9a4174c83102ad 0xdb66c786f486b3 0xdee134883102b5)))) (q (q (q (w 0xd641bd81b706d9 0x9a600c82691062 0x197a1accf970269 0xf44732436d893a) (w 0xdb4276437b85e6 0x1c221b6c0191f32 0xd9c33b872b0296 0x86c091870b093e)) (q (w 0x1c4424982690dfa 0xbfc24f86ee84d3 0x127437e871104d2 0x23d2134c0190982) (w 0x87426042ff896e 0x6426043ab8032 0xeec24e89128783 0xf4425b8a1c87a3))) (q (q (w 0x48c00c83ab0782 0x13121d5c019098a 0x26ac26043c18032 0x6409183ab0782) (w 0x19bc10d83588033 0x1be400c870f0bde 0x48c38582690022 0xd641b6813486b3)) (q (w 0x48c385866f0436 0x1be400c870f0bde 0xd9200cc2690022 0x48e25384a308c6) (w 0x210dcc5b0001 0x1a43ca43599216 0x44490436d8dae 0x1c2c06e879e8757))))) (q (q (q (q (w 0x31c065848c8783 0x42c24e884504b2 0x3540f0878e87e7 0x305206ac06f0bf6) (w 0x10141868ccd0c0a 0x4dc2d287230002 0x1adc05b8301099a 0x1a042de867d0d32)) (q (w 0x99c50181830d0e 0x5d40a8863105d6 0x21f209bc6530ffa 0xca409b8e1f023a) (w 0x76451180d500de 0x4470281e10ffa 0x356329898b03be 0x65470e81bd0411))) (q (q (w 0x1f5424e80d4826f 0x4439983b303c2 0xa244d9819d02a2 0x1ff40ef81d91446) (w 0x1ccc1d981e10faa 0x10d432a81510022 0x1f8c45f870881ab 0x4dc70e8075054a)) (q (w 0xecc0f080d5032a 0x3560a880110e66 0xfdc5f985dd105d 0x1d403387e30dca) (w 0x242443c830c826f 0x16a406a800100de 0x6742fe86551e4e 0x19d43298e1f05d6)))) (q (q (q (w 0x5d40ec81950cf2 0x1f543fe8e830336 0x19641d98e0503c2 0xf6206ac2810022) (w 0x19ac31b8ec10b4a 0x19d42668e1f01aa 0x194c34086790d6e 0x6540ec81750caa)) (q (w 0x1ff4741819d0336 0xecc70281e10faa 0x35614080110cb2 0x2e2a0bac0511021) (w 0xbd20dec2f510f2 0x99e24e85dd0aca 0x3742b5899f100d 0x195415381bd00de))) (q (q (w 0xa04008879d0cb2 0xbd44608f76837b 0x3c9c0de87091ae2 0x80c0ba8c150cd2) (w 0xa7c06a41759022 0x136c52440d5853a 0x92474180010d2e 0x1ff4008879d0cb2)) (q (w 0x2fcc14087b30faa 0x19ac40b857f105e 0x35414241bd82ea 0x4dc06c81bd0512) (w 0x1e7410186590caa 0x19ac40b87b30022 0xa040ba857f105e 0x172c2348b0681ab))))))) (q (q (q (q (q (q (w 0x37dc0358e351c56 0x8e40e081cd0dca 0x1c3419f83051bbe 0x1f8c008891b0686) (w 0x205c2bf882f1102 0x34ba09bc2810cd6 0x3543a181370a22 0x20bc14087b30e12)) (q (w 0x5d433588170afe 0x130401a8b4681ab 0x354167847b0862 0x15fc335882f102e) (w 0x356101828102ea 0x3540f082670575 0xef451d8b7c826f 0x360c20184691096))) (q (q (w 0x127412f89690982 0x4dc2ca888117e6 0x32c41d741378502 0x6f629783c882eb) (w 0x1b9a0e0cc030501 0x1e7a17ac6ed0cd6 0xa0400887a50cd6 0x92c1af81da8603)) (q (w 0xa1c144829f054a 0x1ebc32c865501ba 0x76e0ce81e10f52 0x1eac263806b1915) (w 0x2e6c44581c10db2 0x76c37d82cf08f6 0x83c1ec859b0502 0x2e2a0e0c1e10f62)))) (q (q (q (w 0x1bc23481db942e 0xf642b587790382 0x3c9c107866b0f6a 0xa0400881371c0a) (w 0x201206ac0d503c2 0x1d1209bc7ff0cd6 0x38420e0c74b0cd6 0x19c40e880f0446)) (q (w 0x1e7c33787a28497 0x2912144c2810022 0x1554706429f8432 0x441358da90ad6) (w 0x8dc11d821901aa 0x19a43d142378502 0x8dc19f42a58f4a 0x19ac38842378502))) (q (q (w 0xd7e06c80188653 0x55a1ecc6591065 0x442a28877018e 0xbd41ec81c10817) (w 0xa0419f87dd046a 0xf6611b80d50432 0x443148db704b5 0x20cc15a448b8502)) (q (w 0x7bc4198272894f 0x20f419f826b0392 0x35414086590916 0x7261ec82370432) (w 0xa040e4840b067d 0x8de1a082808393 0x35a440e41c98392 0xbd4451822318fa))))) (q (q (q (q (w 0x2e6435c835484e7 0x26721ecc2e319be 0x122e7498a4908f6 0x292426184af0065) (w 0x19ac40444cb8502 0xc0c01c44cd901e 0x445eb82731a92 0x7040ae82430502)) (q (w 0x75400f837284e7 0x146423b8505003f 0x1f745278e4b1c56 0x7562bb815d0502) (w 0x3c5d880970161 0x7f45eb82730016 0x3e140c981d50316 0x4432a806f01be))) (q (q (w 0x9b412182030502 0x70403a830102ba 0x185a04bc577075e 0x298c22985af09ee) (w 0xa0400888f308d2 0x102c1a140b182ba 0x2c404b41d58502 0xa04008825b03aa)) (q (w 0x37c7c2409784da 0x30c0658a6300de 0x25c266819d17ae 0x57418081d50382) (w 0x35414080110caa 0x99204bc1c90486 0xaea058cdf7126e 0xc245188d491cb2)))) (q (q (q (w 0x3541408653012e 0x72413682eb0486 0x2c4253883c812f 0x32c0ab8a310472) (w 0x2f5c12d80c3018e 0x9b406a80110cb2 0x7dc14083390432 0x340a058c1c9012e)) (q (w 0x31c05f83d906a6 0xa040088bd7116a 0x57452781cd04da 0x25c19c81f70162) (w 0x1440e4826d0502 0x194c72c820e812f 0x724175824301aa 0x441524097812e))) (q (q (w 0x127424640b18502 0x2f5c06580c7017f 0x72414080970022 0x72672e8000812f) (w 0x20fbc6531cb9 0x35405881f71a02 0x2a427184d5012e 0x2a410741f785d6)) (q (w 0x7de140834303ee 0x83e40786691019 0x8dc0fb80510ad6 0x83e2aa820e83ef) (w 0x212dccc500dd 0x86410742738b76 0x2a40fb80b101aa 0x35414f40b18ad6)))))) (q (q (q (q (q (w 0x2c613380b083ef 0x8da107c3d30001 0x18a4000429f83ee 0x205c3358810854b) (w 0x9241238b168607 0x6740cd81730f6a 0xdce1cb87d70602 0x14dc1b98e590f69)) (q (w 0xbac06a86530a72 0xdce05883af0606 0x924346803f17b9 0x37bc72c86791446) (w 0xdcc2a787b51942 0x35432987d7103a 0xc0c09b829f05d6 0x15dc0cd819502e6))) (q (q (w 0x2c4180819d099a 0xbd406a8659138e 0x1264245403f8162 0x1f740fe825f032b) (w 0xfc0fb83431a92 0x2c40ae829f0502 0xf0406e8328807f 0x66e18082810022)) (q (w 0x35432c803f0415 0x24742508df6807f 0x86400f85ca83ef 0x196410582070326) (w 0x38ac0fb846908ee 0xfc04b80d5059a 0x72200fc5770502 0x33ac7538c21123a)))) (q (q (q (w 0x3540088653003e 0xc1418482eb012e 0x7e140829f007e 0x30846ef81251c19) (w 0x88c469412599d6 0x1964105820703e6 0x2c406a82810022 0xb3430c86451862)) (q (w 0x4400f857d024a 0xc1418480b10406 0x7e140829f007e 0xc240088d050249) (w 0xa0414f803f060a 0x18545a34125803e 0x23045a5895314b6 0x7c09285190a2e))) (q (q (w 0xa0401f80b10406 0x49608e846e803f 0xfc00f82bb1bde 0x354329829f05d6) (w 0x1ac3cb401f8162 0x290c52d83ed056a 0x25a446284c10986 0x2c40ae801f0502)) (q (w 0xfe058815d093a 0xfc14082cd067d 0x7ce44081c08393 0x7cc033888105e9) (w 0x191430741f39982 0x300437441f783ee 0x7dc17a806b075e 0x8e432b861903e6))))) (q (q (q (q (w 0x18c0588097039a 0xfc14082cd003e 0xbd403381c0839b 0x7240e6834280cf) (w 0x72601f8281059a 0x33e403a88811bd5 0x7c05882810bb6 0x35ba0e6c1c9007e)) (q (w 0x3941d7861b08ee 0x293c19f807504f2 0xa040e687dd0382 0x72401f801f0162) (w 0x97c730861a81cb 0x293c19f8b4704f2 0x20e6c2810fba 0x30841f5891d092a))) (q (q (w 0x4740e685db19d6 0x194c0e480e502b2 0x35410182810022 0x7c03180b1012e) (w 0x14441404097807e 0x300421484c081ab 0x15dc37483f10eae 0x8d40fe819481cb)) (q (w 0x1ac17a825f1c8e 0xa0406a80e5075e 0xfc00f80630162 0x2b206ac0970316) (w 0xebc1a08bb107ee 0x7040338075046a 0x7ca033c18b0502 0x35403382811dd6)))) (q (q (q (w 0x2c400f803f012e 0xc2418281ee803f 0x19ac3dd403f8502 0x27dc60140678f6a) (w 0xa0432c86550982 0x25e00083010492 0x174c23b84d30a45 0xa040c681d71d1e)) (q (w 0x287410e8bbc815b 0x130426285731172 0x1b82058c4690ae2 0x2f2c3248bf3097a) (w 0x32ec2e780ad0a7a 0x2f9a056c2810022 0x22042608d831096 0x2b424e8bff0fda))) (q (q (w 0x5d422b8dca815b 0xeba06ac6550982 0xbd41f187571f42 0x126423b84b7172e) (w 0x66c06a8a1d0936 0x2b426680b100de 0x7c14080110ae2 0x15c400f405180a2)) (q (w 0x2c644b8cce815b 0x57206ace151439 0x144072c01f0ad2 0x656337870a82eb) (w 0x8da0e4c70f0ad2 0x7220e6c281060a 0x2d4a0e4c01f00a2 0x7ce0ba801f093a))))))))) (q (q (q (q (q (q (q (q (w 0x196432a88c9067d 0x36c403780dd0502 0x4425784ab1b6a 0xa240e48305031e) (w 0x73410181f300a2 0x39120c7c28102ea 0x296c4b4864d1076 0xc14028818f0982)) (q (w 0x73410181f31d92 0x7a0c7c28102ea 0xd5c70d41c98ad2 0x6742b8885c839b) (w 0x72400f818f0512 0xfc4c9418f80a2 0xa040088051031e 0x144072801f0ad2))) (q (q (w 0x63e0ca870e81cb 0x288c15a80650411 0x1f6440182190472 0xa1c14e82a70686) (w 0x6e414086590caa 0x7640ef8289033a 0x195432988611bde 0xa24056885d033a)) (q (w 0x264c15d812505d6 0x3940c682810022 0x3152032c17500a2 0x56c1ac85730822) (w 0x36406e883d00de 0xaec092806501ae 0xa04008899305d6 0x5d414480ad003e)))) (q (q (q (w 0x63c02880e5031a 0x14600f80510ad2 0xd4260846b04b5 0x1c0c15a806b0022) (w 0x10c414088bf0f2e 0xd642e805102ba 0xb1c0f7855b0429 0x57401f82810676)) (q (w 0x80c0fd821480cb 0x10c401a803f00ca 0x15c400f805102ba 0x45a00fc1c9003e) (w 0xdc005801d0286 0x131449d80ab0716 0x368c5d88d7f0982 0x14400f82cf08f6))) (q (q (w 0x21fc000401d8502 0x196400e89f2803f 0x16f46fa8000806b 0x21745fe882f09f2) (w 0x195432985790aea 0x8ac11681ef0512 0xecc11b82330576 0x1461408659003a)) (q (w 0x67a032c35f1c01 0x184c50140ab8b2a 0xa04028833f171a 0x196400e814a80a3) (w 0x23043078648815b 0x10845f98cdf0b2e 0x8b419c803f0af2 0x196400e83b30466))))) (q (q (q (q (w 0x396056828100a2 0x130c30988e11151 0x39424e83430982 0x24c43cb41178502) (w 0xecc2b7885d107a 0xd0a0a1c659003a 0xfa0bac28101ca 0x196400e83b30ade)) (q (w 0x316c7d6403f80a2 0x21dc6898a2f12d2 0x2b42bc84d50022 0x196400e83b30af6) (w 0x1ba0c6c28100a2 0x32420a81570286 0x15ec265818d018a 0x10140ba856f09b6))) (q (q (w 0x14418583090022 0x45c01f8c33015a 0x741d9857901ca 0xc7a0a1c2810cb2) (w 0x132c517854509de 0x15ec2d985bb18a2 0xc24008856f09b6 0x15e426a80510616)) (q (w 0xa0432c801d0766 0x30cc0a18343015a 0xa040728117007e 0xbac092890a807f) (w 0xfe01f800100a2 0x8b401a8d490511 0xecc008803f1842 0xc141848659003a)))) (q (q (q (w 0x29d201fc28100a2 0xaea028c659003a 0xecc01f81170ade 0x57201fc659003a) (w 0x741d9803f0ade 0x282400040ad8cb2 0x45e2da800081cb 0xcfc13c861b0159)) (q (w 0x1d8c51241258502 0x4942388477143a 0x8c452787dd067e 0xecc119822d0456) (w 0xfc1408659003a 0x34b410b4143815a 0x741d98d490022 0x57605682810cb2))) (q (q (w 0xd6c04b845711d9 0x286c2dd84cd0002 0x314079806f0af2 0x15ec1d781d501ae) (w 0x61c03380ad0022 0x1f740ae808b010a 0x196400e83b30686 0x61c48f803f0502)) (q (w 0x1f740ae808b010a 0x741d981c10686 0x50c01f82810cb2 0x196400e83b30ade) (w 0x7946398986810b 0xc0c1d781990342 0x15d42bd8063099a 0x85c12282470af2)))))) (q (q (q (q (q (w 0x64c0b98def1c3e 0xe4033811f064a 0xbac03281ed0dba 0xd045d8829d0fba) (w 0xecc32a86530686 0x2b41408659003a 0xd409b8301010a 0x1f7461b4065807e)) (q (w 0xd401f822b149e 0xecc1408065045a 0x3a3a045c659003a 0x293c05681d70bca) (w 0x8b401a803f0456 0x741d9828100ca 0x19a028c0510cb2 0xe418082eb1cf6))) (q (q (w 0x14400080850116 0x1f7419f8035007e 0xecc14080650456 0xfc01a8659003a) (w 0x8b40928e568073 0xecc0fa87dd0686 0xe41408659003a 0x1ac401c4051807e)) (q (w 0xd414080ad00a2 0x11ec0cd843e806b 0x15bc26683af06b6 0x195403785790af6) (w 0x741d982810022 0x115c056803f0cb2 0xd40568469006a 0x34fa01ac041003b)))) (q (q (q (w 0xe600887951b56 0x201fc01d0269 0x11ec173404189de 0x134401e85ed0f12) (w 0x1461b381c70e72 0x71c028890305cd 0x11ac173405186ce 0x10c44c787cc80cb)) (q (w 0x14400e8367038e 0x71c173836680a3 0x71c524838c80cf 0x19e1b3806708e6) (w 0x21639c88cd0e95 0x1e9a045c01d12ad 0x742b0405180a2 0x2b600e858a812f))) (q (q (w 0x49636781670d95 0x4940b881690de1 0x4de00e8f88824b 0x1ec20a1c7831021) (w 0x201a0aec7b51516 0x203c3d887150ae6 0xe941a884091392 0xddc1fb83e082eb)) (q (w 0x1e4004835102ea 0x5d62bd83b3074a 0x12da0c6c01d04dd 0xf840048377196a) (w 0xe94392817507de 0x14720bac7e100f2 0x191a0c7c01112da 0xc8c09a4195803a))))) (q (q (q (q (w 0x202c3f24135803a 0x67e00e82b88337 0x20d0c4110001 0x16cc00041b984aa) (w 0x7262db80008383 0x20eac5b90001 0x166c26c41d789a6 0x77e2d6800083b3)) (q (w 0x20f2c5b10001 0x7419b41ed8b56 0x7ce00e833083df 0x20fbc5cf0001) (w 0x7430641fb8baa 0x81e00e860883fb 0x2105c40d0001 0x10540004215882e))) (q (q (w 0x8de2d78000846b 0x18ea11cc01d0b09 0x7431e4245803a 0x9262e88000848f) (w 0xcca12ac2570001 0x744504257803a 0x9be2cd891884b7 0x2140cac90001)) (q (w 0x2b4c00042879476 0xa7e26d80008513 0x215acb250001 0x215400042b996d2) (w 0xbd65b580008577 0xf3a180c01d1341 0x20940004303803a 0xc8e2cd8baa863f)))) (q (q (q (w 0x2df2194cac70001 0x166c5df43318b36 0xcde2cd8bcc8667 0x219ccbe10001) (w 0x317c000433b9772 0xd7e2cd8c7886b3 0x2ea21b9cc5d0001 0x166c56f43978b36)) (q (w 0xf0600e89ca875f 0x2eca1e7c59b1909 0x166c64043d38b36 0xfae67d800087b3) (w 0x21f6c01d1991 0x747c0440b923a 0x104600e896e881b 0x220aca990001))) (q (q (w 0x34e4000441799b2 0x10a662880008843 0x2229ce170001 0x166c0a9446f9c26) (w 0xc36186800082a7 0x263a238ce690001 0x747c1448b803a 0x128600e8834892b)) (q (w 0x2572197c59b065d 0x744a744a78b36 0x132e2cd8f1a8957 0x348a266c59b1885) (w 0x297c00044d1803a 0x13662cd8ed889a7 0x224bc4970001 0x744c144db971e))))))) (q (q (q (q (q (q (w 0x13be7b5800089c7 0x2272c59b09c9 0x21d400044f78a42 0x147647880008a33) (w 0x212226bc59b09ad 0x12ec0004521803a 0x14de2cd86d28977 0x117a29cc61d0001)) (q (w 0x166c2d3445f8b36 0x151648680008a7b 0x25522a4c86d0001 0x233c000454d8b36) (w 0x8be11780008a9f 0x21b2c3650001 0x24a4000455592c2 0x15862cd85888ab7))) (q (q (w 0x22b2c59b0b95 0x7418d426584ca 0x157e2af80008637 0x1e2a20ec59b0839) (w 0x743214585803a 0x742f045898b36 0x165e2cd860e8b17 0x10ca2d2c7850001)) (q (w 0x7444e44338b36 0x12e2cd804a8b4f 0x22d4c65f0001 0x164c00041ad835a) (w 0x16ae2cd86888b27 0xb22d6c01d0eb9 0x12d4000402d8b36 0x13ae2758000896b)))) (q (q (q (w 0x21cec01d0739 0x94400041a98352 0xff61fe800084a3 0x220cc59b0831) (w 0x9c400045af91ca 0x16c62e1800084e3 0x20d1c1a30001 0x74301421d843a)) (q (w 0x6fe0df80008b67 0xf4200ec01d06f5 0x48c000437b8b36 0xf4627c80008247) (w 0x206ac0d50001 0x209c19640019126 0x13e657786da865b 0xaf22cdc6c10f69))) (q (q (w 0x17d401f4317862e 0x16de2de82468b6b 0x5ea2dcce79007d 0xfa2ddcd15122a) (w 0x1dcc11345c18be2 0x1726348803e8b87 0x1b5a2e5c5751639 0xc0a2e7c16b14b6)) (q (w 0x11a43c785ab0a9a 0xd3c23483368ba3 0x2c7401f433786a6 0x175604b879a8ba7) (w 0x370467b8f650ea1 0x177621886d68bb7 0xcc624484230661 0x17cc34885ab007d))))) (q (q (q (q (w 0x1e3a2d5c5d100de 0xefc58845d185f2 0x28402f43bf86aa 0xd4c230842d1926) (w 0x130c0ac8157077e 0x17e095849f12d2 0x29941aa84610b51 0x8bc22981a1076a)) (q (w 0x1e6c28482388143 0xa2414f854709a6 0xf8c2d5842b0846 0xb44200879f0f46) (w 0x127475587ed0986 0xc2c221864c885b 0x29c40888cee8887 0xc2c37c84c1067e))) (q (q (w 0x127439a81ff02ca 0x1ad2229c42d0dae 0x33bc30982750222 0x127418584c10c9a) (w 0x110e24e84431502 0xbdc239884b1919 0x1e440b886f90986 0x1b5c24e84530886)) (q (w 0x37cc3ce4443885a 0xe4662879b0ae2 0xd0c31f82190eee 0x23143c78c411842) (w 0xf8c2358c3500de 0x1dec47c84c30982 0x5ac0b786f90f22 0x10b436b84430e32)))) (q (q (q (w 0xeca01cc631093a 0x714111850911d2 0xe43d286911442 0x1e6c2b8879d038b) (w 0x11ec3d1889b0a12 0x1be41f1879f1206 0x130c5c186d708ae 0xd4c20089530b9e)) (q (w 0xe4420442d8e32 0x3062221c5db04be 0x110c10c8dab04c2 0x106c3cf83e30f46) (w 0x100475584c304be 0xe43d287930e9e 0x5ac73786f884bf 0x10b438c825f0dae))) (q (q (w 0x1be44b886d684bf 0x97c39a815f02c2 0x98624d825f8e32 0x97c20dc611172d) (w 0xffc019442d84c2 0x25b416a8a1d0932 0x97c1a1897f085a 0x1e6a019c2610702)) (q (w 0x8242718247032e 0x1e3c1698d450572 0x85410c87930e9e 0x1e7c3d185d111fe) (w 0x20434880390f4a 0x2bc031807b0ea2 0x12dc1ff81f9071e 0x287424c8f6506f2)))))) (q (q (q (q (q (w 0x98438c825f0926 0xcc1188777047a 0xce12f82610836 0xe2c01b80a50edd) (w 0x11ec16784c51276 0x4cc6de40379042 0x5ac37c815b02b2 0x20638c80330dae)) (q (w 0x5ac37c849b1e8d 0x1c6412f80330dae 0x65e612879c815f 0x1e543cf81c5198a) (w 0x1e8c03788bd112a 0x2041f18063006e 0x5ac37c825f015e 0xde38c80330dae))) (q (q (w 0x10d4074813d1121 0x29449d82c7006e 0x204057882d1afe 0xcc36b816b0df2) (w 0xb9a019c71904be 0x1be40b086d7105a 0x1b5c12f838d02be 0x1cd40af86f902c2)) (q (w 0x1be2019c7190066 0x5bc36b816d0702 0xce38c80330f22 0x31c0e440379cee) (w 0x296169803e8103 0x2c340e58dbd0225 0x181c0cb40af9866 0xf8c0378cc50227)))) (q (q (q (w 0x130c3cf846b0f2a 0x295c04184c10ef6 0x18fc3bb80af0e6a 0xe43d2833f1872) (w 0x2be01b86d70066 0xc1c0a7805d1cdd 0x17601980af1882 0x2b43ce85091849)) (q (w 0x8a43d180af9442 0x130c3cf847b07c6 0x1743c880830982 0x1b5c01980390f4a) (w 0x1b1c3c7405d806e 0xe2c114811b053a 0x2e643cf8479110e 0xe43d287910106))) (q (q (w 0x17401b86d70066 0x1ddc11180ae829f 0x221462087a30dba 0x1e7c201838b0236) (w 0x53c01980390f4a 0x20b41f180370dae 0xcc041805d0776 0x2be02e80331946)) (q (w 0x44a08dc4b11e8d 0x44e11d879f19d2 0x46a0a7cdbd0c01 0x176019805d015e) (w 0x65a057c14f0065 0x1e7c1f18a2119d2 0x1e9410f8083098a 0xdc36b806b0072))))) (q (q (q (q (w 0x43c4488de70eee 0xcc094805d02ae 0xd0c0898c38821f 0x4340878791067e) (w 0x1ddc03581571122 0x1e940578de70252 0xdc36b80330072 0xca057c79500ba)) (q (w 0xc740cb410d8e2e 0x1bc1a1821919d2 0x1e94086846b0222 0x7fc1b6805d0072) (w 0x2bc39a80830f3e 0x1e5401980370dae 0x17406883e4806f 0x1d5c08d80370066))) (q (q (w 0xdc019805d01a2 0x80442c85c8806f 0xe41698033094a 0x17620281c08073) (w 0x1b5a019c4390065 0xcc39a81650072 0x1752019c0370df2 0x15c410740378d22)) (q (w 0xde2d582d3006e 0xc2c3c8814d04ad 0xfdc01b84b505d6 0x1a4401983871492) (w 0x1294100806f1cee 0xde0538e750b56 0xe645d89691c89 0x29e1e28319007d)))) (q (q (q (w 0xe618580390c99 0x323420280db0e69 0x19c41f983a3108e 0xc643d180390f22) (w 0x127c03786f9078a 0xe61e28319014a 0x36c2052cdaf0981 0x2945cc84b107e2)) (q (w 0x15dc42d40398072 0x212c11740398072 0x118418a85ab0986 0x19b403740a590b2) (w 0x2bc1ad8c24815f 0x8ba057c45700de 0x16ac057883b073e 0x2bc75f803e815f))) (q (q (w 0x1a4424f87950df2 0x296052803900be 0x1722057cca50981 0x16ac38b40d19cf2) (w 0x1ddc001879c81b7 0x1d3c3cc85790ae2 0x9341ae879b0f26 0x1304234806f19d2)) (q (w 0xdb436b80db0d22 0x1e5421c8735006e 0x1e3c3cf8ea5093e 0x15ac4f34003816a) (w 0xc05a8691007e 0x357c15d81a2821b 0x36c0868469093e 0x38f405740038006)))))))) (q (q (q (q (q (q (w 0xc01c80af8ef6 0x43624f89a28073 0x127c260846b0149 0x1a4431380350006) (w 0x29c2087c0030f1e 0x5dc4c9864f0ab2 0x446259830b0982 0x7b418780b11d7d)) (q (w 0x19243278923092a 0x29453883e3077a 0x1a444b484c10986 0xdb406d84b30f2a) (w 0xe408787a5006e 0xc42b84390e6a 0x29405084be806f 0x1e9406d84b30072))) (q (q (w 0xdc0378003021e 0x12cc01b806f1346 0x2c72001c10f0f4a 0x10c3d840398ad2) (w 0x2c63158194814b 0x43e375816f0e59 0x86c2a480c308dd 0x2e5c140411386b2)) (q (w 0x125c26a411b893a 0x11544c0836b06e2 0x1c8a094c1130342 0x2c09480f90006) (w 0x13f41ba41298342 0xe0c21583550736 0x31c22a85af0392 0x13409487510182)))) (q (q (q (w 0x44c0d0822f091a 0x2b8c488404d9b76 0x4a602681130342 0x1b5a0a7c493048d) (w 0x3fc51f8381049a 0x6ec06087510266 0x1e7c3bb84d50a86 0x1e5469b8a1b09fa)) (q (w 0xc7c2d783570252 0x684089804d082a 0x33a42ee89f0809b 0x4dc16980b5087e) (w 0x1bc3cd835b13ce 0xe0449240ff80ea 0x1ddc1ad80ff081e 0x15d43cd87950f3e))) (q (q (w 0x1bc2b885730ad2 0xc0207fc04d02a2 0xac425041298b7e 0x1ee409486fa826f) (w 0x33dc35f41298086 0xcfc13c88b482bf 0x6cc50887cc82ef 0x65e2358b5e832b)) (q (w 0x1dd20e0c0fd0831 0xfbc1f041c58cee 0x188445641cb80f2 0x10242228ca683f3) (w 0x187c11b84fa83ff 0xbc4395420f8c36 0x4043e0818c8477 0xac06283c50632))))) (q (q (q (q (w 0xac053423d83fe 0x38c35785f7049b 0x15dc062823d01d6 0x1f0c4a4886881c7) (w 0xc642bd83b30aee 0xc6401f85f7078a 0x3ae1d281cb078a 0x3ac097849f091d)) (q (w 0xf401580110416 0x38e07183a503fe 0xac07185f3014d 0x83a053c1ff007a) (w 0xddc65a818d058a 0xf1418c857b0aee 0x17cc22040e38056 0x101406b803d01c6))) (q (q (w 0x314014810106ae 0xcd2053c0a70892 0x174c10540e393f6 0x3ae1e283190eae) (w 0xf84240839b0ea9 0x15cc04a80eb031b 0x42442c80210052 0x1302075c0a7018a)) (q (w 0x3ac23d818d117a 0x4240108029012a 0x1bb2010c0a7018a 0x25630586250496) (w 0x1b9440384b91021 0x42c01f40eb8f3a 0x6540d987a68213 0xc642bb85b8831b)))) (q (q (q (w 0x68458e80a7078a 0x2742010c0210ae6 0x2246ac83b31a96 0x2261e2831900c6) (w 0xf820cac0e108f9 0xcf435d41cb99ba 0x28ca107c7450e72 0x41211ec7570846)) (q (w 0x72a082c0c50282 0x23401489e704ee 0x7fc03781050aee 0x8f4010840501ae) (w 0xfc2fb87f08053 0xa3a046c3c50632 0x41600883a51332 0x2ffc0d984930389))) (q (q (w 0x6140c486c50d66 0x21c487848f030e 0x15b408283e102aa 0x15dc2b98439088e) (w 0x4406283c5098a 0x316010802901ee 0xf1418c85890415 0x3ec01e41058056)) (q (w 0x4143ab40218042 0x8601480c50042 0x962014c7b713cd 0x31608588d9108a) (w 0xd2c1a38c491315 0x4163d485291272 0x27020a0c1450e75 0x5561a4834b0c56)))))) (q (q (q (q (q (w 0xd142b788370ef9 0x15ac3e985f90696 0xd2c1a28836830b 0x62654587d8830f) (w 0x2a2a0c3c1870fa5 0x1f5c0e2c34b068a 0x4d609a877c8397 0xd141e383e317e5)) (q (w 0xf8c47b41ff868e 0x1f641a38345078e 0x75c0c3423d8bde 0x1f543be827b0226) (w 0x8f40aa823d020a 0x17ec09a41558f52 0x10ea09ac1550fa2 0x17ec1a483450386))) (q (q (w 0x4d431387db0fa2 0x1f3a09ac7a902aa 0x4143ea81350ae6 0x6220aac57b026b) (w 0x15d44004187816a 0xd1427483c70b02 0x1f3c09a834b068e 0x6143eb87d302aa)) (q (w 0x1f4c1a58345030e 0x4d42bc81850fae 0x17e42bc87d282ab 0x1f5209ac13502aa) (w 0x15e40aac571020a 0x61e2b781ca830b 0xa1c2a389391001 0xd1c53687db093a)))) (q (q (q (w 0x61c3ec87d50696 0x6143e9856f0fae 0x7143e941878aea 0x1f6c31087a88313) (w 0x10e438f816d03fe 0x1f643be80110f7a 0x1e4c0c281870312 0x15cc3e78141026a)) (q (w 0x141c46b86ff068e 0x1f4c1a2877d09d2 0x61c0c487d90696 0x70e09a8793030a) (w 0x12ec07d81410f9d 0x68427b82b514c6 0x1f640e185f70fa2 0xd1c1a2857f0312))) (q (q (w 0x61c3be81350f26 0x1f5a0a0c1850fa6 0x4120a0c1410ad2 0x4160a087d5030e) (w 0x50609a88ab0f25 0x1f4a0c3c2f11c5d 0x15c458e41c38b82 0x4142f88140838b)) (q (w 0x5063be81550fa6 0x1f6201cc1050072 0x1f3c3ed818903fe 0x4140a0802b0c46) (w 0x1e4c01c87d702aa 0x6140e14039826a 0x172c08287a90086 0xe2201cc1050072))))) (q (q (q (q (w 0x292426341058cfe 0x5066e1850e826b 0x8d422a83630081 0x1b6c0b2873882ab) (w 0x162a092c1250dfa 0x296c41d416589ea 0x16a4515883a830b 0x5b42c241898342)) (q (w 0x442b7892e8387 0x7fe008892e8397 0x12745ff853d0981 0x8b61168cec847b) (w 0x4419f8343060a 0xd4c28f425f9b32 0x170c4444261875e 0x223467b8d2684ef))) (q (q (w 0x1b6213cc0111996 0x16fc325428787da 0x72c3da86630f72 0x1ec437d80110f1e) (w 0xf6413042b98086 0x1eec2bc82b904ee 0x7fc13c8043047a 0x24ba0ffc5c3067e)) (q (w 0x8b211ec0110aea 0x8ae008892f0456 0x24bc6a488ef19d9 0xb52116c22b0022) (w 0x440c58d9913d2 0x21ec2bc80a48317 0x30cc37d8cb901ba 0x8ac116818b19da)))) (q (q (q (w 0x7fc3c7892f00de 0x2e02052c0110086 0x97c0e580a5047a 0xdf4052c011125e) (w 0x10c3da831907d2 0x8c436c80590396 0x10c49783430432 0x4a43dd40598022)) (q (w 0x1e3c0ff806f014a 0x85a052c0430022 0x1afc6938d191a56 0x33b41a081f51a8a) (w 0x29416482cd0456 0x10c4978319078a 0x15d402c82270022 0x346202cc011125e))) (w 0x24bc02c815f19ea 0x16611380110086 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,824258247879999602),(1,12215099446),(3,968374535333167168),(6,98967590600839),(8,1581239),(9,98967590600851),(10,657604719695413264),(11,138851822311340741454767479436266256547874),(12,14429650968),(14,616559426170614075039022538784),(15,1139547609016713330),(16,14161666199),(19,1035945572643561502),(20,126457998655607),(21,13893034107),(22,10537099379),(24,824251650810216583),(25,12214255649),(26,1117010367546867774),(27,100066094932022),(28,67),(30,1753174),(31,8188248126),(32,8486470661086043594866),(33,516155),(35,14362001441),(37,13758324851),(38,118209714733110),(39,8707921672961711906989),(40,864778000343236641),(41,549504033309073455),(43,8117513191789357686798),(44,12952952895),(45,9335133493863080239249),(46,134155586125907),(47,977381185369120920),(48,304567404733485990960005644319),(50,14429659281),(51,105563720744993),(55,14362787926),(57,355820107844632593),(62,702645114417717281),(64,1098993768202395762),(65,16174522521),(66,9298023791143246233630),(68,4868290859810622017319693820813342),(69,67076048273463),(70,76170813070307743649947708),(71,96217938968721),(73,16913408123),(74,41875550224955184732820908373239521311),(75,67077122220094),(77,544997684231733304),(78,16980189341),(79,626464155336925249224145371161),(80,990910129548935282),(81,995394484165582994),(83,950373333110866071),(84,2040049),(85,9335174026260062372021),(86,62129386946608),(87,13892821145),(88,7718002743),(89,37178638210076920007360526),(90,2039931),(92,20439334824658866588895419905951989782),(93,74959156763271189135605788),(95,16980263066),(98,1053963271298760827),(102,626464155336925249773901381664),(104,1035927978041565238),(105,15503958139),(106,128107937456242),(109,100066095161398),(112,126451823632439),(113,72541969292369486036828192),(114,9298276030114096889970),(117,594281949503751995968826236959),(127,1058445975641047071),(129,563012082808250445),(130,19608425347945050888382260181614018566),(131,702645109116059681),(132,128654806794302),(133,15704932475),(134,14429692057),(135,9150287701274698194977),(136,9335169500119708369053),(137,124259243835506),(139,134155586650226),(140,972877035583225992),(141,68312463223985711676489842),(144,508932599234945041),(145,9187519001731743850610),(146,864778000075456545),(147,9150301219222755262584),(154,120960776306833),(155,4464404825654161514513),(158,7969804172997873025160),(159,2515288693821595278891962281033762),(160,72540087593869578066059296),(161,9150666053128802877545),(162,355825057190502431),(163,563017031550378046),(164,569510452340436139719323516975),(165,15771090990),(166,1116998272919207993),(167,995364245313847356),(169,139104865165427),(170,8486470658337264525426),(174,8855473049821910712378),(178,72542633438249967891898398),(186,4665484094330155487073866736975898),(187,1135041809225285788),(189,91819019944070),(190,118761685704851),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,120960843440273),(195,4501298320399858393117),(196,129207381975154),(198,138551351279677),(199,614087780616252217518308859958),(200,136905372704925),(202,126456051982391),(203,118211594150041),(205,8855364976076176875535),(207,67078329974839),(208,14430134386),(209,8892366592403075424370),(210,977368538300244023),(211,139104597401805),(212,75264155635162102235725938),(214,1139531664957284466),(216,616564265785070719723181252782),(217,138548934615101),(218,55919534564749182701256838),(219,118761685377159),(220,100617462112370),(221,118211057238130),(222,4021872137214577958926),(223,1139547610426310770),(224,968374536943755379),(225,292766415130435609),(226,15503155315),(227,864778000343892001),(228,134154512908402),(230,896259761522335758),(231,914274159763513375),(232,9187514498124532424751),(233,1802321),(234,1099002567986659442),(235,129208120270962),(236,15705333875),(237,16175005911),(239,134705409581170),(241,36574249303445074409611343),(242,124808731189362),(243,8486470661088258408595),(244,8117513204984638472271),(245,128654404575370),(246,134705409843314),(247,292768064398032928),(249,292768064666533936),(251,139104933027954),(252,5111528740324577290933934536122400),(253,139104664330354),(254,545000433077911608),(256,16711393425),(258,9150296712868308394014),(259,545000433883349048),(261,14295916658),(262,8892195420977785741343),(263,5030631850959625915618729700622366),(264,475414918731374919897097699359),(266,14161174642),(269,124259243802738),(270,121510464987250),(274,123616834470152191827386402),(279,120960709116018),(282,118211661160562),(283,134704335839346),(284,62129655578704),(285,4169256927072885145629),(287,1139531666031222972),(288,1116976274834145337),(290,563017031416119356),(291,563017031415988284),(292,136905641074802),(293,623994323835069286799552798737),(294,13893034102),(295,8633859939695872688142),(296,41210814522697051137272983079187529787),(297,75263270087835182223073313),(298,100617327632498),(299,292768064666533920),(300,100067639189650),(301,292766965087731744),(302,118208171483271),(306,1139547610090717298),(307,2072817),(308,118210386133016),(311,1116998268691046464),(312,8523220017003292156018),(313,124258908258418),(318,136905573802137),(319,37783322480813119646203930),(320,9298276030116244635762),(321,9297870661063897899023),(323,5313171257166150451248),(324,139104060350578),(326,1117019165250478158),(327,74960485190077466081837190),(328,828762947891413043),(335,1139542662825287794),(336,8523224525001234538639),(338,76473745650166568704155762),(345,8634040080387332194393),(346,136903627743346),(350,12885426239),(351,594273485620954057567661015071),(360,16980312209),(361,138550679920694),(364,16980517009),(369,16711811229),(370,138551351009344),(372,968361341394960408),(378,1139534964968824946),(379,16980312221),(381,4612230989720588820512),(383,1769617),(385,8188248123),(390,1139547609687883890),(393,4464643520832861364249),(395,12885418039),(396,639039),(397,292766415130451997),(398,4612194984014454849553),(399,118761685827698),(400,72544182757539843632652302),(401,1040432129907941491),(402,4353683833213707083798),(403,216198623455862801),(404,1139547609486778482),(406,58034859457020324219240462),(407,136353804116083),(408,990911229396074611),(409,1135044009322422387),(410,292768064666468384),(411,9335110966520906883187),(412,7969961827575354515570),(413,120956816351346),(414,9150449851754554531870),(422,9150233644879191466009),(431,69519986919880963575038067),(432,9298212917591000186938),(434,8523368657785053610098),(435,864778000343957537),(436,128652525133840),(438,7600878292668978028559),(439,72543150100214118355427370),(441,124259243827314),(445,75264487703576477149823091),(447,75263602093174967797030929),(448,1253521),(450,131957033328807),(456,127005807689782),(457,4464621029225755320337),(459,824250001341431923),(460,1486246156249423882),(462,67077122015287),(464,69823399006950929938399366),(469,74962256122560483270262928),(472,4464621029226359218201),(473,11677450286),(475,16980246685),(479,544757698065646726459652522136),(480,292766414593564689),(481,1116998272918437945),(483,43985767317574),(484,43985767317518),(485,43985767284750),(486,544730795554941606588886278158),(487,69519986919880963575111795),(488,9335133493863415980146),(489,9298280537015010918515),(490,136903694032953),(491,14430118095),(493,563016481592983602),(494,7600923336368410181665),(495,1116998270905163831),(499,4243043903368260198426),(501,75263971167721363864731762),(505,139103925878907),(510,75264524637600319951978610),(512,14765686929),(515,102158585702495751690698770),(517,1139547610090455154),(518,292766964886405167),(520,7919722555),(523,134155586953330),(526,14832066675),(527,1135043461982658740),(528,1139547610761625714),(530,55616823417927968792658058),(531,75264155491030968220926090),(532,1017928976721657970),(536,16979796113),(537,1139539912904876147),(539,139103993274583),(540,1302685),(542,869296444452053127),(543,531473140380385302),(550,1117019164310954048),(558,9150296712869919252510),(559,86869673926686),(561,136903762043084),(562,119311441690777),(567,118207835979890),(568,9335174026812368273522),(570,75263639076759851607670918),(574,126456051982394),(578,8154397743114857177230),(579,4464621029225151258671),(581,8389574715),(587,8671005660769110524018),(594,14429692049),(595,126458199466099),(597,9150666050922128818232),(598,136905573720217),(603,14497161361),(613,136354877857907),(614,1117005965272440910),(615,194621209395299),(616,508963937799495697),(618,15705358563),(619,810742502201974899),(620,16912441459),(621,14430052466),(622,136355213410382),(623,127004062859292),(624,126452092526694),(626,828762948495548531),(629,1058472916428152946),(630,138548666654744),(631,968361341126533234),(633,8855148803290908991518),(636,9150449851753615007760),(639,13758619787),(641,138548935090204),(645,711654513233231905),(646,3947959048583220944927),(647,131949650665584),(648,16980123821),(649,75264635318065312367788238),(650,75264635367604908268863694),(652,1017931725567844466),(654,124257096065138),(656,453131393597983050157349142554),(658,6789226074074862731402),(659,136355549880488),(666,549497984988618829),(667,950360137830416499),(668,968388832742522994),(670,1139530017166467187),(674,968374535534567538),(676,124255217016946),(678,136351656632435),(679,1053963273379627122),(682,972895727683526770),(683,16174997708),(685,76473745650164368942637170),(687,128657625587826),(688,824250001945321587),(689,8855491084563197567006),(690,1044962120431878259),(691,1080990366620901488),(705,12886196287),(707,67078128672827),(708,67077927526462),(709,72541378996580568948670494),(710,138552290533454),(711,127007418441806),(712,9150512907648506642489),(713,1139531664151781490),(714,139104932995265),(715,139104664387699),(716,864778550032515136),(717,1080969474155085885),(719,14094540954),(721,9039454100151123853394),(722,8634044598283698094194),(723,138554169540670),(725,119309226369078),(726,508966136822898705),(727,118761685434482),(728,626472923849592648565219623026),(729,309521886523464346887868850224),(730,67077927321655),(731,1103450636370542652),(733,64986219916900675764797586),(738,136347697217651),(739,9298194954321861992519),(741,11745058931),(742,16712081628),(747,8855473096552094556231),(748,4538444013425616412704),(751,544997684567400496),(753,968389382498607239),(755,7600923335263932358715),(767,932350686586437665),(771,4612194984014454841361),(773,1135035761172635702),(784,4612194960923368480800),(791,15053101678128404447290),(796,9187577558973267247304),(799,106114617516185),(800,138548129783824),(808,9335174029561348661427),(814,1117024664419229808),(816,74055450753084659509764157),(818,1117021365884346474),(819,4464404833902378016800),(825,8522904704549994856480),(827,563012083009683516),(829,3947959048583220944913),(832,15089887040847405711394),(833,3318029),(834,4868253719796054703968757376999456),(837,14757953772949051621434),(839,120960171851915),(842,968374535870169230),(845,711649014735487006),(846,14315123807345938333762),(847,3285347),(848,1116998272918962240),(849,15052993570294320398402),(851,3187019),(852,8634004010904221769771),(853,3187027),(855,1035908187906162790),(857,1080944184179867760),(862,702641815480746012),(863,788217356300206138),(865,1116972981198831736),(867,562985691509096496),(868,1035946125621125267),(872,8855473062466562695215),(874,10671595655),(907,1769629),(913,990907377346904210),(917,508942496047685664),(920,396364600662482975),(927,932345738784112673),(931,8855405529915917942896),(934,101167351849095),(939,14228791503),(941,70728875764928901967896602),(943,6604483876370390573082),(946,139102315061402),(947,122408203798455938494070850),(949,222109000089699),(950,16980213913),(952,128657626120331),(959,100615985537171),(960,9150404801458388541468),(961,9150639029324163661929),(963,9335151500565276950684),(966,623996737628375285744263356448),(976,8634112154473641828406),(982,13960282269),(992,136903090692231),(996,463919145969926223),(1014,16980582545),(1015,14564384976),(1018,9150269686871960772624),(1019,4464643538427195088921),(1020,113812339212352),(1044,113810125013131),(1045,128655746359360),(1052,391858252256043039),(1053,14564384972),(1055,8486326530506415587462),(1056,76171477090076993397162136),(1059,129207381934287),(1061,119311240405195),(1062,120960373588107),(1063,932350683968626752),(1064,126458199482487),(1065,136354878636151),(1068,136353804632183),(1069,136354878374007),(1073,11677474879),(1074,2535603294400404433204096216662081),(1075,1135043461982617785),(1077,8486466157489234174016),(1079,118211527385238),(1080,544997684231585830),(1081,304557128347483404903075020831),(1084,139103053750487),(1086,1802394),(1089,105561304514607),(1094,118208171548814),(1095,118208171557017),(1098,1974425),(1099,9335110971468037849243),(1100,4169428079254035619857),(1103,138553901146214),(1106,128655746318400),(1107,76170812646958381748576288),(1108,16711885004),(1110,1134987379708313724),(1111,864771402066083904),(1112,80273610948666),(1113,1135011022027235484),(1115,9298086841542525706255),(1117,16980312271),(1118,14832771279),(1119,16980238489),(1120,16980353224),(1121,1035928531287400595),(1122,139102986444973),(1123,1761488),(1125,13892837515),(1128,136347428249630),(1132,16913350779),(1133,100617059295367),(1134,139102785274066),(1135,1135043459901522039),(1137,508942495779119121),(1139,1117005969500332110),(1141,106115221545105),(1143,139101174358189),(1147,16711868624),(1149,16174211127),(1150,136353804116026),(1151,563016481593065532),(1152,1117010365936230430),(1154,824254949747802170),(1155,87421711753363),(1157,517946946456313882),(1160,15436898511),(1163,72542633375163836296192038),(1173,1769553),(1174,8486475169637500330190),(1175,12215238719),(1176,3800421137437027655711),(1188,1035913683047817277),(1190,113810125037703),(1193,1769677),(1196,355810761995763743),(1199,1035914786183626779),(1202,4464503913093844484121),(1204,1802441),(1205,72544035606954758604668942),(1208,14765203601),(1209,2039953),(1212,8855121781696299016225),(1214,1135011022362738844),(1220,6789163014883785252999),(1221,1425454),(1222,1040449725516931207),(1226,118211594494102),(1235,136903627767965),(1240,544971292731113504),(1241,391843957598208031),(1242,950327147246575638),(1244,8633792384058772209770),(1252,139102315430088),(1256,463901001410535438),(1258,950324398400258070),(1259,139104060407989),(1261,76170960576725028734124079),(1264,553978492321464352),(1265,116010692018355),(1266,806231205188165770),(1267,126458199982199),(1270,1769679),(1276,4353895519991332724758),(1277,1080959577744744497),(1279,1080943079768596527),(1281,16980541628),(1283,1116998273120706712),(1287,864749956622573611),(1289,118211393167510),(1292,106115087360146),(1293,1859759),(1294,1810632),(1296,563012083009585200),(1301,15772303565),(1306,995413729243398294),(1310,16174973137),(1312,136353804820632),(1315,10671513742),(1316,14228791441),(1317,14765686987),(1324,139104060383445),(1328,4501275802401184669725),(1329,136903627784342),(1330,1053963273178300620),(1336,14564294809),(1340,10671595662),(1342,12952510513),(1344,139101174431901),(1349,544997684231815238),(1351,136903627768008),(1360,8486475169637500305608),(1363,136903963369680),(1367,15906521293),(1381,544999334170386520),(1383,508950193568473105),(1384,508950193300037649),(1389,4611978784841914384401),(1392,139104597409992),(1394,4464621008333423632416),(1395,10671538315),(1397,968374535870177414),(1399,9150404794861318774800),(1402,562985691509030944),(1409,9335151511563212128465),(1410,9335151511563212128460),(1418,544983389170819097),(1422,15704481907),(1462,972895730301067417),(1474,1053957775351300234),(1477,16175038679),(1478,2072792),(1480,7600923328665922953231),(1484,14832697501),(1486,1040450275608092807),(1487,1139539913106366621),(1507,139104597278893),(1535,2072784),(1540,100615985504398),(1541,138554572234864),(1546,1117021362126258219),(1552,819754099772031030),(1557,14765605011),(1560,14765645969),(1561,106114684625049),(1562,139101174407321),(1566,4612231017210392829981),(1568,869296444452053046),(1570,508963937799643153),(1575,98416425255046),(1577,14429708435),(1578,8486470663288824971407),(1579,8486470663288824971398),(1584,4612194960923368357905),(1589,113811735699591),(1598,1080943079298834479),(1603,1040449725516693654),(1604,508942495175229454),(1605,941308952808382478),(1631,7600770206281880879162),(1632,927828394320977935),(1634,463918595744325646),(1637,12215107647),(1638,396364601467789343),(1642,1080950782457413659),(1647,136903225057464),(1652,4169428079254035374094),(1657,96217938968711),(1658,96217938993287),(1665,136904768585912),(1667,16443400371),(1668,4353895526038982221862),(1670,100616455315603),(1675,833262149740863630),(1676,87421577379898),(1678,968374537145409671),(1682,100615985512601),(1688,968374535870103697),(1697,6789199049178161004692),(1698,128656686178451),(1700,136902151110825),(1701,8855148803289835233310),(1704,127004197077022),(1709,4464621031976145002543),(1711,132505916866772),(1712,9187577554575019221164),(1715,131957033476281),(1716,562982392370028573),(1717,138549069307934),(1720,16174882969),(1721,1116976276444995642),(1725,14497251528),(1729,1080981022584717456),(1730,16711614617),(1731,12282224787),(1734,4612231017211802509372),(1736,115462479495307),(1738,8597218685024632193230),(1739,4612194984016132825105),(1749,7121262966551994310710),(1750,1286298),(1752,14430109900),(1756,1117019162029252638),(1757,14832836823),(1759,76473265944725569427308700),(1761,508942495779250208),(1776,9298276032309361516649),(1779,96217939026059),(1783,549472143847800858),(1785,481917598943272974),(1788,481918149437243418),(1794,1053942371987087403),(1795,963857191876902935),(1797,265738769448386574),(1805,355825057190371342),(1807,549472143847866394),(1809,3800421135787424604191),(1813,1121523315305357481),(1817,1080969473349263407),(1824,106115489980561),(1826,9150688561780017922200),(1830,105561371598912),(1832,96217939001489),(1834,87421711687819),(1851,10537345169),(1852,126456051982451),(1854,995364244709793852),(1860,128656685883470),(1862,16711885007),(1864,4612194984015327354909),(1865,14497251473),(1867,529893349396011804996387618959),(1870,4169256928722756698144),(1875,1139535513248047272),(1876,136904030412957),(1877,16175038609),(1878,1117021358501781547),(1879,36876185371726380062203933),(1881,136355146326136),(1882,128653464657950),(1885,15704498299),(1887,128655075270710),(1888,1080992560945946667),(1889,1135043457754038391),(1890,1135035759562022942),(1892,1080963428250927248),(1893,927828388549615631),(1895,1053968764628787306),(1899,614087780320883600220469518383),(1901,136351656632378),(1902,1117010369157455950),(1905,1117024661198004336),(1909,139101174341777),(1911,1135033564296872055),(1912,1117010365802012700),(1914,1117024663345487984),(1919,136354877857850),(1924,131957099815024),(1925,128658296496230),(1926,69521167673662056447795350),(1932,1022435325195247754),(1935,1116971880411979792),(1944,1117024656970113136),(1946,1080990362393010288),(1955,13960315033),(1967,1080990368768385136),(1968,1035945572509343772),(1969,1080992568866095151),(1970,10671497355),(1971,100615985438855),(1990,1117010364996706320),(1991,15906685155),(1993,118209849516191),(1996,128653062004760),(1998,4169428079254035488785),(2005,1117010369292337304),(2006,74962256217145972794523792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2399824 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2960088579125d 0x1ec41ad866313a9 0x1e3c37d80dd0632 0x1354089806f0086) (w 0x10a40088059014a 0x2c02c80a509aa 0x332c4978cf50022 0x351435f40598022)) (q (w 0x24bc18c83c50086 0x16468c80111996 0x15d402180111996 0x346202cc011125e) (w 0x1e3c2c1890511b6 0xaf443183170086 0x16604b804380b2 0x22a04bc043007d))) (q (q (w 0x17ec181408b8086 0x37605a8096814b 0x5cc0bc8d090ec1 0x86c28c817e8253) (w 0x17c42fc803d009a 0x10c142415f8bee 0x5e64ca849682e7 0x14ea0c5c2a703f9)) (q (w 0x13241d983951d82 0x3b8c28c8271045e 0x204408580970bd2 0x298c41d881b1456) (w 0x3242278995143a 0x37e20e5c043018e 0x47427588111d82 0xecc096859b0f6a)))) (q (q (q (w 0x72c3f941ff8086 0x25c06085f30397 0xc6a0ffc1ff038a 0x443e38295053a) (w 0x1ed43a280c70182 0x4b609681310e52 0x10c10bc50f007d 0x4b42b38216844f)) (q (w 0x2444020422b8086 0x8b606380c10436 0x175c03680710209 0x42c24e88470fca) (w 0x1fcc06f803f1816 0x31c3b480b7045a 0x1e7c09887450192 0xe4115812d0ace))) (q (q (w 0xf343f2406d8086 0x2722038c49d108e 0x10405bc1550746 0x302c08580710fe6) (w 0x31c060806d007e 0x202409887450192 0x8ac09685670f3e 0x17d410b40418086)) (q (w 0x104275810880db 0x72a038c043018e 0x10406080710bf6 0x1e7c03680110f3e) (w 0x7fa036c0430022 0x106020806d0af2 0x37bc2bc8ec10765 0x75c0fb881d05e6))))) (q (q (q (q (w 0x151428e81c91dea 0x196c020821504aa 0x10c00887c70f6a 0x104c3a38c8680db) (w 0x1b42f980718fe6 0x1b6020800f0f3e 0x167c0eb85770751 0x1fcc10a81130376)) (q (w 0x1b413d85fb0bea 0x1512036c041001e 0x1047af85671e6a 0x196c0a7833a8183) (w 0x7dc40e82f30b7a 0x3bd410a82550392 0x443e380410a8a 0x48c19d40c78f6a))) (q (q (w 0x1e7c77185fb0fe6 0x1e7a063c0c1018e 0x1c62fa85f300e2 0x3c0368cd5018e) (w 0x1b60a880c10082 0x304020800f00e1 0x6942aa87f280e3 0x15dc5c240c78bf6)) (q (w 0x31c3cf851d03ae 0x304020800f042a 0x1c403687450f6a 0x1d140a2814a80db) (w 0x1f945c283570086 0xd546dd83390896 0x3cc06181c9085e 0xe542cf800f08de)))) (q (q (q (w 0x854020848d0922 0x2d4036803e80e3 0x10c01a403f8086 0xd424e8c0a806b) (w 0x9ec10a8041091a 0xbcc2db403580e2 0x4412a87c70392 0xd2038c81d042a)) (q (w 0x1c201ac79f007e 0x124c24e87b51816 0x85401a8041091a 0xfe0218588806b) (w 0xd601a806d044d 0x1ca020cf35012d 0x10c333406d9d82 0x36c425784c280e3))) (q (q (w 0x29243ab84028183 0x13144a98cdf0492 0x30e23d82cf04fa 0x7ba063c0430411) (w 0x10c19a40c98086 0x42602181f2820b 0x1d9a091c04304ad 0xe434e412d8072)) (q (w 0xe601c86a28297 0x25920aac04305f5 0x10c74e41a58086 0x5e02180168397) (w 0x51a0f7c0430ce5 0x10c2d341478086 0x67e021819e83e7 0x2ea0ffc0430739)))))) (q (q (q (q (q (w 0x10c0ba40bb8086 0x826021832c82eb 0x38a107c043041d 0x10c2da40e38086) (w 0x85e0b787288087 0x652113c57b1315 0x446d5419584f6 0x8b60a8873e8457)) (q (w 0x1fda055c3050155 0x4450c423d8bda 0x95e00885b08493 0xa3a0c8c1910b99) (w 0xfd41fe425f8022 0x9c6008884084c3 0x25a13bc151057d 0xac2bb82799ebe))) (q (q (w 0x1b441e086e284fb 0x1ec43e1872502ea 0x4bc08e8011078a 0x17dc2bb857b1316) (w 0x276a0bac1a1007a 0x341c0dc878700a6 0x15dc2b9883f0486 0xac004827d02ea)) (q (w 0x232c0978483014e 0x6842bd898b0022 0x3abc38e40a78ada 0x5d63e287390f4e) (w 0x6ec01e884f0499 0x232126c011074a 0xf4249802b0aee 0x93424f81b30376)))) (q (q (q (w 0x2361d2848f093a 0x4bc39187570235 0xd441a788cb001e 0x29c2b9857709aa) (w 0xd843da411b811a 0x15b413982431c3e 0x474015857309aa 0x232c00787230926)) (q (w 0xe9408d89c9031a 0x2340978011014e 0x1044372408d8aee 0x46e10681c6814f) (w 0x17c42bb88a71e69 0x15b4046802b012e 0xc0a0d9c57b1316 0x17c43fc420d8056))) (q (q (w 0x2340d987a7041a 0x4409985ff0022 0x83613780968367 0xd7a126c03f0079) (w 0x24248827d8042 0xa1604683a5001e 0x15ec0d9828f8aee 0xa1609782848367)) (q (w 0xa1214ac4a7012d 0x6ce0d9857b0aee 0x2872142c4cb012d 0xe1c22542a79426) (w 0x120c4608363090a 0xae413e84888573 0xe9400780090aee 0xa3c02281b3011a))))) (q (q (q (q (w 0x15ec046802b049a 0xe9424c848e8013 0x3b1441c860a811b 0x20a4153806f012e) (w 0xa42028021093a 0xd5c2bb8491091e 0xe94046875707c2 0x25a014c5730012)) (q (w 0x39e404b408d963a 0x93602180328367 0x262c0758095012d 0x2243a0409593ce) (w 0x15b42b980950e6a 0x1e42bd8009001e 0x21c3478577093a 0x8415340298052))) (q (q (w 0xe9434780290922 0x120c06280968053 0x24007808d0852 0x3e2b984d50052) (w 0xa673c811313cd 0x242b984d5001e 0x68424640098aee 0x1e62f88096801f)) (q (w 0x2632043c4d50501 0x31a044c4d503ca 0x25a04ac0ad09ce 0x31e40788230bd6) (w 0x48a075c5751315 0x214c04b427d853a 0xa9e2f68096851f 0xae64c582210a19)))) (q (q (q (w 0x32215dc2a70f95 0x10c415942bd853a 0x16f402e42b391b2 0x1f1202ecacb0f92) (w 0x15bc4c542bf941e 0xb264f38096858f 0xb3638585d70479 0x25a167c49d0359)) (q (w 0x9ac0e442d58a9a 0x21e40c2426b84ea 0x2c4089427585a2 0x314c68c818105cf) (w 0xbee12e80110066 0x3cc0c082e71161 0x4401982fb02ae 0x1c6a079cf6504ba))) (q (q (w 0x25a173c6d902d6 0x5ac39442fb91a2 0x26c37143018dce 0x11a42bb86eb0fea) (w 0xc0e1eb84c508ae 0x15dc39683b10e49 0xf5c262845708d2 0x15b4180830302d6)) (q (w 0x3cc00c80110066 0x181c26f87248607 0x1ac111872f13a2 0xcdc20887268447) (w 0x212c4688223045e 0x1b34234883b097a 0x15fc4638d830e42 0x130424e8222860f))))))) (q (q (q (q (q (q (w 0xcc3668721060e 0x3cc17381510022 0x1baa111c3030032 0x12741bd86ed187a) (w 0x13042628493043a 0x9c476488b2860f 0xcdc053430b8756 0x21e4060884b045e)) (q (w 0x11a441d88d10616 0x88c0b5830708c2 0x54400880330afe 0x6407982e70406) (w 0x36ec0ed40a78606 0x6405383011716 0x4402f40a781e6 0x29e05380f38e2e))) (q (q (w 0x76e376816b0e5d 0x88e396816b0dd5 0x2ea181c3331439 0x9c41198301187a) (w 0x12740ed83030446 0x262c07982e7043a 0x124c2628019014e 0xb9e3f782338982)) (q (w 0x86451085751371 0x291c18081db04e2 0xfcc04b421982b2 0x3e410c85750603) (w 0x11a40a888d102b6 0x44019801901e6 0xfe41f180a71316 0x866119883b05ce)))) (q (q (q (w 0x442ba83f3033d 0xb9c109827085cf 0x8cc23482230432 0x64008803301e6) (w 0x6d2079c0a71316 0x129413a897d03ea 0x23ac720823100fe 0x29c4c580f304ba)) (q (w 0x119c25b407f8022 0x28740c284c0814f 0x127c28540f3814e 0x1d220c2c07f01e6) (w 0x14f40d641b5869a 0x6b623480110222 0x67c0d684d9045d 0x11a441d83b5036a))) (q (q (w 0x142c0c284c10986 0xcc00c807f01e6 0x2ec394407f8022 0x30f436c40bb8e5e) (w 0x3ce0b086eb0dda 0x1d243a58c3d0e6d 0x131418180bb01e6 0x11ac260849d0926)) (q (w 0x287205dc07f021a 0x11ac26080bb1ae2 0x87426040bb80fe 0x2ec079c46b098a) (w 0x15e44c540bb80fe 0x1fc03280ba82c3 0x2ee26c809680cb 0x61626c80110499))))) (q (q (q (q (w 0x242a0cfc0f300fd 0x1abc45889d114fa 0x350a0d6c98b0aee 0x2f40098c330596) (w 0x18c4a681ac8027 0x223c08e888d008a 0x345408988817b 0x4c05e8091087a)) (q (w 0x223c446804501d2 0x44019849d118a 0x67c03f8065186a 0x18fc26b8096817b) (w 0x67c2fa80bd11de 0x1fc61a80110066 0x964058821a817b 0x3bac00981811162))) (q (q (w 0xcc61a80bd04ba 0x223402280e90022 0x4e03f8065111e 0x604032c17f0435) (w 0x20611a808080ff 0x2c60c0817f01c9 0x67a05ec46b0279 0x2f2009c013030a)) (q (w 0x2f607c81570036 0x3e405e846b0231 0x3bfc04b40bd8036 0x6160ca809681cb) (w 0x2f607c80bd02b5 0x7f43e581710dd5 0x642348507029a 0x56c03d80230aca)))) (q (q (q (w 0x2f400980330bea 0x3e41b88b9d08ae 0x68422a407b8646 0x1ee03d80f906e2) (w 0x2f624e84370981 0x120c0ab419f89b2 0x6b607c84510982 0x132c046819f012d)) (q (w 0x1ec01281ad08d2 0x1b6c0b5871c833f 0x67c0ad41ad80fa 0xed4117419f81f2) (w 0x8744378b8b0806 0x67c12e80f90a72 0x11a42308086836b 0x16bc0d08dbb0312))) (q (q (w 0x1ec0cf81b50182 0x1294092407b81f2 0x130207cc3670183 0x4940e3846b1732) (w 0x231c1c5807b0026 0xbc2528366833f 0xbe03d8013033e 0x1ee03d801301f1)) (q (w 0x28c26040f9821a 0x11ac08c811501f2 0xbc005807b01da 0x4c08680c08017) (w 0xbc0098066805f 0x127c02f84c0805f 0x76c47f822280bf 0x22f410e8a4906f6)))))) (q (q (q (q (q (w 0x131424984990aae 0x1ee00c84c112a6 0x10046c8807d115d 0x1ec230883b1b76) (w 0x17c05f8c530016 0x4c0ab80e901f6 0x3a407d805f031a 0x17e00980bf02ae)) (q (w 0x1af401983e70225 0x2bac2cc8d190302 0x17c08e81330256 0x17e629800b0026) (w 0x346435e83e70065 0x4cc0958aeb0b32 0x314c0058013023a 0xba203dc05f0342))) (q (q (w 0x314c00586bd02da 0x223c7b2807c8147 0x3d9436d40a38146 0x22bc447801902d6) (w 0x2c00980a30e3a 0xefc3d6400b98a6 0x2c447849f12d2 0xbc02f840900f6)) (q (w 0x343428082728017 0x1c6c0b187368027 0x540b488ae8033 0x216c04b40158d36) (w 0x187c1c28396805f 0x17e0778b6d058a 0xb431580191c99 0x6a41a883648033)))) (q (q (q (w 0x2c74021407b88c6 0x30619780968147 0x7ba074cebf012d 0xa941a040ed85e6) (w 0x129c06e40f98612 0x45622f8096821b 0x3fa08cc2eb0209 0x8a427c40ff81be)) (q (w 0x1ba082c1050246 0xac40e141638116 0x67e4d9803c82d7 0x1cb20d4c2290191) (w 0x10c4252814d0636 0x1e8c42c827f1d86 0x5e00b8dc2829b 0x46a0dac18d00e1))) (q (q (w 0x1f3208dc1511d56 0x15c404641c38916 0x1dc40c08280811b 0x1fa0edc54f0676) (w 0x684254833b0ee2 0x7d6153803c80ff 0x7f642c85ef0099 0x84e60a80751911)) (q (w 0x206c2bc82199316 0x8762f484cd0ad6 0x25a111c6210fd5 0x8342b88b1d043a) (w 0xa5a106c571163a 0xc4407a85a5140e 0x193c235872313ca 0x2abc25f807f13ae))))) (q (q (q (q (w 0x3c532898d0ee2 0x28624e81a10142 0x3b7477a85ed0425 0x15e44c580a1007a) (w 0x15ac0a8820d0ae2 0x126c6dd836481eb 0x219c14b42138932 0x3c6412a80810b4a)) (q (w 0x1dc40ed82810e46 0x2634109854f001e 0x3b446f40818342 0x3d404088fd1dea) (w 0x54410685710ad6 0x27ec218870a81db 0x33207ac98b0442 0xf22066cd730482))) (q (q (w 0xda41f485ad0a5a 0x1843d980cd0702 0x3acc7448f0900ea 0xf44c5856b012e) (w 0x15c424e80a10af2 0x7cc0768151041a 0x202076c57101da 0x1f2c41581f50142)) (q (w 0x15c40a8820d01da 0x165c5818bfe8103 0x302050c49d04ce 0x2040058571163a) (w 0x4ec018800c8183 0xef400a864f061e 0x29241aa847f025e 0x25a417b85931b5a)))) (q (q (q (w 0x127c19d800b17fe 0x15e415c401580ce 0x3b7447e8ef5102a 0x2c02381f30bda) (w 0x127c08d854f002a 0x204060815100ce 0x5446c82bb0ae2 0x304033849f0a9e)) (q (w 0x544040800b008e 0xb5400ac5770ae2 0x232018c571163a 0x53437540818a9a) (w 0x3c1ca811d159e 0x7f47718213045e 0x5447388591db6 0x4d2018c56b0062))) (q (q (w 0x54180408d88ae 0x7ca060c0310ae2 0xc606080310ae2 0x15c4018882b0d41) (w 0x7ca018c577002a 0x2c42c80c18602 0x562b880150062 0xc60578c310249)) (q (w 0x25a057c0150509 0x3b600a84cb0b8a 0x177c05681f1027d 0x142415582af0656) (w 0x4ee02d86e2826b 0x8e209fc5470471 0x12aa0a6c5350a96 0x19342de862b0482)))))))) (q (q (q (q (q (q (q (w 0x1b620edc4d9083a 0xbac0ed8431188a 0x2c7426c85730f56 0x138428785090c56) (w 0x10c407a828683b7 0x48c12082b10b96 0x15a4287850903b6 0x138426c85730f56)) (q (w 0x3b40578b1d0c56 0x64c14840af802a 0xd5c202887107b6 0xf40778b6d089e) (w 0x15442a98183025a 0xa741e18241055e 0x115c103886502aa 0x1ec43da8acb0a12))) (q (q (w 0x188c26587af0ea6 0x393414240ed8b7e 0x392057c0af002a 0x198432640e5802a) (w 0x25a47d541558c9e 0x12cc21884a51492 0x12a4007828e83b7 0x47c08e88230e5a)) (q (w 0x203c3b2895e83e3 0x47442885eb0342 0x54407281f1012e 0x262a0f8c0af002a) (w 0xac2ba87ab1c46 0x81e03080ea83eb 0x1eec08e81a1017d 0x12740e7848e841b)))) (q (q (q (w 0x1eec08e856f1316 0xf401587ab06b6 0x1ec405781f1041a 0xee458241cf802a) (w 0x7d408582370c92 0x2fc24e848f072a 0x1ec43dd811d039e 0x2bc0f8820d007a)) (q (w 0x15a41f941cf802a 0xe8c49887aa83eb 0x12741f98405091e 0xf40e7878f017e) (w 0x543dd87b1041a 0x73e0f8811d015e 0x1f8c755807306d1 0x15bc4c5849d0ad2))) (q (q (w 0x83601582e10c5a 0x3aac4c580730dd9 0x1cbc2c6849f0ade 0xac170811f041a) (w 0x123c24e8a4a841b 0x47405f849d0416 0x2364103858c817f 0xac10680bf103a)) (q (w 0x2fe0e781f1015e 0xb4a106c78113c1 0x1fa210ec8230bb2 0x1e8c1d180df13f2) (w 0x8c632d880d1d66 0xf411885d90005 0x1d94247800f080a 0x2fc106821d0952))))) (q (q (q (q (w 0x7c40e7811f05be 0x2fe0578015023a 0x1b620aac2eb02a9 0x1d404a41a98352) (w 0x1b8a0e7c0970442 0x3aa0f8c7070862 0xb6c0b9420d80ea 0x86a0b9c65b0246)) (q (w 0x15a426a86650ebe 0x15bc4c5809710a6 0x6842f18064843b 0x622032c51d0012) (w 0x8ce4298231893a 0x8660a882510431 0x3f41ca81cd08a9 0x1c94254807f045e))) (q (q (w 0x86c12181a1030e 0xbac09d407f89aa 0x90c0c38e1f0e4a 0x1fc03484d50436) (w 0xa3411982190bd6 0x1a6429821d0cba 0x13540c08f19016d 0x1a400485e300ca)) (q (w 0x5fa034c8530342 0x25a03fc2730ee2 0x5407280c700d2 0x5401780bf015e) (w 0x3f424e807e805f 0x15a034c4d50342 0x265422a88c106ae 0x262c03a856900d2)))) (q (q (q (w 0x1c8a02bc1a10ade 0x311436c849d094a 0x15c3da850902a2 0x1ec43dc81a10d92) (w 0x33202bc02b0f56 0x1cc36c849d0862 0x386c2b487b30a66 0x1ee42b7898b00ea)) (q (w 0x1eac02b803d06b6 0x1a2a034c7b10056 0x57429884cf0d3e 0x27c7cc407f9c36) (w 0x262c2ba849d0862 0x1ed465f807f1d96 0x15c01e835b00d2 0x5443dc87b10f56))) (q (q (w 0xb6437240578056 0x15a47448873043e 0xac2b7898b0c5a 0x382c16e825a80d3) (w 0xbc034805680ff 0x2722034c015015e 0x2cc07540b7873e 0x3d205fc81b0167)) (q (w 0xe542448405162a 0x18403f849d12d6 0xac05f85751316 0x1f92030c231007a) (w 0x18601580610166 0x8846e1813504b5 0x1f7c3ac85751316 0x8343f487e50fc2)))))) (q (q (q (q (q (w 0x15c316802b00c2 0x2b2c24e808c80c3 0x135420b82f50b7a 0xacc02e407f9e16) (w 0x3114372807f007a 0xac7448f0b09aa 0x1847598f090286 0x5402b862d00d2)) (q (w 0x207202bc0af005e 0x23642c68093040e 0xbc01580570f76 0x15c0fa802e80af) (w 0x18605b846480bb 0x3e741ef843115dd 0x1ee440d87a302e6 0x15c0178015101a))) (q (q (w 0x25c4082406980ba 0x1e6c3cf86f902aa 0x18bc131822480ff 0x26cc06487af0f6a) (w 0x1fc151807102e6 0x4a4034849d013e 0x54118803d01fe 0x2bc02b802f0cb6)) (q (w 0x1c0202ec52900ba 0x3642d7899500c2 0xa8c3d5817301ae 0x1860d0804d0ae6) (w 0x1eac2c880ff02e5 0xf42b980af0f2a 0xbc02e84dd00c2 0x67a02ec0af00ae)))) (q (q (q (w 0x3afc08982430546 0x18626a8eb30216 0x36401e80f30e21 0x1e94151817301be) (w 0x18402e87bb1046 0x2bc00a802f00ae 0x40c096876a805f 0x14243d7843f02ba)) (q (w 0x15e2b78c0b0f62 0x3bc0c682410245 0x6245158a35093e 0x39475d86310342) (w 0x101a02ec0af005e 0x1a9c3558399000a 0x386c66283ad0296 0x22dc02b898a800b))) (q (q (w 0x10fc22d8459000a 0x18943d887af02a2 0xac31885c70f56 0x1cac31a8d5a800b) (w 0x15d44c588951816 0x381c75d87b10c62 0x39402e803d000a 0xbc00a87b91dfe)) (q (w 0x21a002c151015e 0x1cb436184a3074e 0x17ac24f895e80af 0x3c07e8057012e) (w 0x6842a2846f0376 0x5408f828f023a 0x189c0a880af0c62 0x622007c02f000a))))) (q (q (q (q (w 0x72426a85bd029e 0x189c70f82430436 0xa3c17980578342 0x540028627001e) (w 0x12aa002c02f015e 0x25c09186330ad2 0x13541e1885b005e 0x5400280af0226)) (q (w 0x12ac0418d72801f 0xbf431981990172 0x25c0918325031a 0x3c01e80df1366) (w 0x1ee43d8878f0786 0x1442d802f0c62 0x216c245400f802a 0x540178005001e))) (q (q (w 0x1b6c2188210800b 0x8c401e886b15a2 0x16401e400f8f7e 0x1660d08178805f) (w 0x1e9c057800f0385 0x1f1c00a844d0f96 0x22942b980050ad2 0x1600a8005089a)) (q (w 0x1400a800b051d 0x1766d68066801f 0x225a030c1f1113d 0x2374034c1a703da) (w 0xbdc5cf8d8306aa 0x19045ff896900ba 0x64033849f06d2 0xf7410581e880e3)))) (q (q (q (w 0x2ffc21881db07c6 0x19c24f800b008e 0x1ee4313882280ff 0x1fc73b84ec8107) (w 0x19c24f811b00e2 0x3c0a880610032 0x54002816902ce 0x544033849f0062)) (q (w 0x1a4515400f800a 0xd5409f828880c3 0x1745cf83e300c2 0x189c3e68bff12d2) (w 0x142404b80191056 0x214c24f811b0f8e 0x1f0c3e587a70016 0x140078051002a))) (q (q (w 0x3e06e800582a2 0x25a00ac0b500f1 0x5447658221012a 0x2d40d940518f6a) (w 0x1a623681b080bb 0x1452038c2c309c9 0x21e0d081f70652 0x11d40a28357063d)) (q (w 0x11bc2cf839501fa 0x2360d081510922 0x6840fb83290a25 0x27e01480968127) (w 0x18e4057c4050b45 0x17d406e40b39542 0x2e602682c8816f 0x2362040c0110101))))))) (q (q (q (q (q (q (w 0x75c06040bf87e6 0x31e04080110226 0xe5461585710189 0x4425f83e30792) (w 0xe540e983c8818b 0x115c66684050912 0x262c03a80d3018a 0x25c2c7803d0af2)) (q (w 0x2b3c3754075818e 0x12240eb83950abe 0x3b8c0d081130426 0x23ec0fe88e710b2) (w 0x1d6040801100ea 0x31604b85711d7d 0x20403a87a303fa 0x20605b80758022))) (q (q (w 0x1ee0d082b500f5 0x1c6408f85710eb5 0x381409040c78f1e 0x165423886d70f3e) (w 0xdc06387a50fda 0x262c03d803d0116 0x1d405a80110af2 0xe42040c081006f)) (q (w 0x2a9c1f183c90a5e 0x37bc12382450926 0x47c6b482f90b3a 0x3812045c0db0e32) (w 0x1e7c4c581210ae2 0xbfc36b85950af2 0x1e92063c0110b56 0x17cc01e80c70116)))) (q (q (q (w 0x1e3c17f836d012e 0xdc04085ab0f2a 0x15dc0088075016a 0x846278272806f) (w 0x130c4b484028043 0x20600881b280eb 0x202045c4d5013d 0xdc0c24081806e)) (q (w 0x27c04080b8813f 0x1e3a040c0370022 0x1bea04fc011013e 0x25641898c7d0702) (w 0x1eac2ba898b033a 0x27c05a87b90ae6 0x443d8847d0f1e 0x16401e409f806e))) (q (q (w 0x442b980d701fe 0x92c32040b9806e 0x8c42ba80a71316 0x18ac3138037092e) (w 0x29e2b98081013e 0x171c063c2cf0221 0x127c26084570e62 0x32605a80370022)) (q (w 0x1d422b89b51455 0xa0c64540cd8982 0x12747a3889f0b1a 0xdc1c080cd0936) (w 0x29c01e81510c4e 0x27c31580b90ae6 0x15040ea40cd8102 0x213424489e501a7))))) (q (q (q (q (w 0x391423f8ae10416 0x290443e84c112d2 0x3660a880d7893a 0x20c2e3823d09d9) (w 0xf406480cd01b2 0x18ac05a8037014e 0x29e2b98081013e 0x2b4422b82ff0dad)) (q (w 0x13401e835b087e 0x29c3cd879f0f2a 0x196c01b80110ae6 0x20404f862b0172) (w 0x27e00880c68103 0x302040c5690101 0x4404084d50052 0x32c1244029806e))) (q (q (w 0x352201bc40b04ca 0x3e3c2108ea70ab6 0xa417d4081806e 0x13c407c8d60814f) (w 0xde01b81f70102 0x992040c6070dad 0x58205cc40b13c6 0x2d40c240c78c0e)) (q (w 0x1bc422b818a8193 0xa40ca88bf1176 0xa40ca81148197 0xf444c80ea819b) (w 0x1d0421886cf01e6 0x8c406b40d98052 0x1cf4066809f01b2 0x1d143a085090196)))) (q (q (q (w 0x4406080290e92 0x14fc198409f832a 0x127426085970c92 0x34c24440cb817a) (w 0xd547228a590846 0x4c4030825914e2 0x13044b4887d118a 0x2f4008849d059e)) (q (w 0x4406080cb013e 0x125a04fc0c9032a 0x65405d40bd89b6 0x19041c084ec8177) (w 0x262c0ce8899034a 0x20c605858d0aea 0x2f401e8185113e 0x27e04f80bb0ae6))) (q (q (w 0x1eec3d58d970db1 0x65400880c08177 0x27b204fc09f0197 0x3a5c0ac40cd9d1a) (w 0x184c260848302ae 0x924214811702ee 0x44089857d1a8a 0x32404f40d789aa)) (q (w 0x27c2b480ca813f 0x6542b481f2813f 0x330412740cb8b2a 0x262a06cc98b1a96) (w 0x80c04840db8356 0x37e50d898a8123 0xf3a072c20306bd 0x33d44c540ef8406)))))) (q (q (q (q (q (w 0x3d668b898a81e7 0x262a07ccd1d1315 0x23c4c540fd8a4a 0x3fe101824e811f) (w 0xe82081c2031185 0x80c0f341058406 0x44e6f3898a8223 0x82208ace511315)) (q (w 0x16ec4c541178406 0x38e10180e28237 0x262a08fc5cb1315 0x80c034412199e6) (w 0x1c6038898a80d3 0x362094c1c11315 0x2c02340d98406 0x4b60358094808f))) (q (q (w 0x27a098c577013d 0x2fc053409f8ae2 0xc72053c011013e 0x4d63da86d918fa) (w 0x27c05f8043006d 0x582021c0a70022 0x29c0648973026a 0x27c3d980430f76)) (q (w 0x29a021c1310f56 0x29403740b7816e 0x27c05f80b700f6 0x10c05380c90022) (w 0x10c2b580ca8087 0xc141154043814e 0x9d40c78343067e 0x1e5426886d70862)))) (q (q (q (w 0x1e6c28480eb0ae6 0x10c00887a30f3e 0x1e941698146813f 0x216c021879f013e) (w 0x1e9204fc5690022 0x13042498c3d0142 0x4400187190b56 0x216c04f80e8814b)) (q (w 0x1ba04fc0110086 0x342053c6d71132 0x44021809f016a 0x25cc05e80a6816f) (w 0x15cc00887950f36 0x10c3cf80b701d6 0x29e2b4809f0022 0x29c04f80a1006d))) (q (q (w 0x16ac73e84c0816f 0x30c06b40bd8022 0x1c643c782f9017a 0x1e7c05b87a50006) (w 0xa439a80a70f3a 0x33404f80110086 0x27e04f80a9013e 0x310421240a78ae2)) (q (w 0x21f47d68c210266 0x1344b48401118a 0x44001849d1a8a 0x27c2bb829f07a2) (w 0x1cd43d180a7014a 0x10c008878f0052 0x2de2bb809e8053 0x19dc36b84930abd))))) (q (q (q (q (w 0x1c6417c879d018e 0x2dc3ca80110006 0x1e7c05280290f4a 0x29c3d1809f0f1e) (w 0x27c2b580110086 0x2ac2888c208053 0x1e92052ce2b0022 0x130424980a51d22)) (q (w 0x1e7c00187190b56 0x296008879d0ad6 0x444b9808102c1 0xdc3d280b70f2a) (w 0x1e7c053879d014a 0x1e3c04f80290ad6 0x220c008c0110086 0x140ff87408053))) (q (q (w 0x13cc0e540378022 0x280c38981fb03b6 0x1d1409182eb05e2 0x35ac22f85690087) (w 0xcf439c8737006e 0xde13d8011000a 0x25a403f80610805 0x2ffc2b98dad173e)) (q (w 0x35ac033849d04ce 0x1d0401b80970032 0x660088005032a 0x22fc21889170f7d) (w 0x1fe0d487b4806f 0x1bc0d280370df9 0x1f0c726819d0462 0x1ba01bc27b0022)))) (q (q (q (w 0x27fc2188231059a 0x9ec0a089b10442 0x3ac2b980370546 0xb92040c569030a) (w 0x10e40da409f8022 0x614040809f0022 0x3cc35940818032 0xb43b68106814b)) (q (w 0x13a016c04b0c56 0xe7c030864f03da 0x12740d385591456 0x122413680d28097) (w 0x108c144864d0f0e 0x12c3b683551c8a 0x10e443e84c112d2 0xb42025c011093a))) (q (q (w 0x2c025404f88ae 0x3ac01b802d00c3 0x15a400c8081030a 0x15cc2e38486805b) (w 0x11c0c2889f1816 0xde075802d0102 0x10e4276816d0a05 0xdc0c2809f112a)) (q (w 0x6600c8081005a 0x171404182310095 0x440028749030a 0x660ca80dd0032) (w 0xb63a286210e95 0x62018cea90061 0x10cc5c640198ae2 0x3cc48388ac806f))))))))) (q (q (q (q (q (q (q (q (w 0x5bc37640818226 0x2d401440838e5e 0x29e11187e4813f 0x16a055cc610dc5) (w 0x33a437240b785d6 0x28a05ec7e3100e 0x194405c40a38032 0x6413d80b98816)) (q (w 0x13c04d40c38146 0x58411487b10db2 0x1e9c3dc83c31362 0x58a027c27b0022) (w 0x30c26a81bf08d2 0x9ec05f804f018f 0x13e3da80190146 0x7ca065c16108f9))) (q (q (w 0x9ec065804f0032 0x32e0ca8052809f 0x2fc57280c70f71 0x1e9c00c80a304f6) (w 0x31e02787b50022 0x1e9c00c88d90195 0x1ec03740cb8022 0x32c02985fb019b)) (q (w 0x31c46c8ae50f72 0x64051827b009e 0x13e3da80110f4e 0x16b403583e90379) (w 0x9ec18040c780e6 0x11c2fd80cb8032 0x11c2fd81f3009e 0x292027c019009e)))) (q (q (q (w 0x1417d40a58226 0x29601a80a481a3 0x30e061816109a9 0x4400288d103e5) (w 0x1ee03d80e081a7 0x9ec00c80bf01a1 0x6406180bf8022 0x34600c80d30187)) (q (w 0x30e00c80c303e5 0x30c2fd80cd01c1 0x13c051827b01a2 0x44002820e8187) (w 0x374061c0c304f6 0x28c03d804e81a3 0x3442fd806f0186 0x32c0f9406f84f6))) (q (q (w 0x1bb2061c01900f7 0x2342065c817018e 0x30c2fd80e1019a 0x28c13d806f02a2) (w 0x2747d6404f809e 0x1c42037c00b00fa 0x85a04ec6ed02e2 0x28e4bc86e7014a)) (q (w 0x1d2040c0810105 0x20e25983b7047e 0x13c02385fb00f5 0x32405f40198032) (w 0x27200cc0190ad6 0x5c4384404f8102 0x3afc441407b8dca 0x89c008801910b6))))) (q (q (q (q (w 0x4415f40818ae6 0x2040158284814b 0x25c0328852817f 0xac2b984d5017e) (w 0x2e2015c5770102 0xac05a84d50366 0x18842bb80190f4a 0xcc3c787910ae6)) (q (w 0x89c00c879f0022 0x1e43e140658ada 0x1e601580b50022 0xc32040c0dd0055) (w 0x17c402940b98232 0xac05a87b50f62 0xbbc00b40bf844e 0x1d843fd825b05da))) (q (q (w 0x3b3c2f8822103c2 0x15cc00c80811e6a 0x5e03c80bf044e 0x2428e815f0d5d) (w 0x135401580650f82 0x15dc04080170ae6 0x95410a801e802f 0x1e60c6872a803f)) (q (w 0x8b201fc03f008d 0xac03280110062 0xc41294065802e 0x4400b80650e72) (w 0x5a018c56d0056 0x7e435940178ada 0xc11d871880cb 0x1e443c7879f0007)))) (q (q (q (w 0x3612040c0190022 0xfc00b40bf858a 0xa6a015c02b016a 0x6040bd817f0042) (w 0xac63580091b0e 0x5c01880190066 0x5e28b80688013 0x3ec3648aeb0235)) (q (w 0x4a40048c570a6e 0xf54056402181f6 0x1aa43d5402b9b86 0x179c12d40318012) (w 0xfe00480110f56 0x3d2034c11d0a41 0x2b650382d703d6 0xfac075808901f1))) (q (q (w 0x2260d08f0d18ae 0x684237898d15d5 0x3c2404b40c381f6 0x47c04b40c981d6) (w 0x3ac3e240cd8996 0x1efc3e187cb03c6 0x34601e80090022 0x1fc3dd81530481)) (q (w 0x34e00887b901da 0x34e069862b0b0d 0x1eac3d883930db1 0x2c1206bc0090f72) (w 0x12fc199892d015e 0x2be23480b3069e 0x4e200ac0150199 0xde401c8055019e)))))) (q (q (q (q (q (w 0x141c29185a1029a 0x1a0430f8e1f0d06 0xa7415482ad0306 0x1c946f7812303ba) (w 0x264252895f1292 0x443e18469016a 0x3743fd87610f62 0x238c14e837e8073)) (q (w 0x201c01d80390dc6 0x1d043e187e10d5e 0x17c13480eb002a 0x11a4038801102fa) (w 0x33405a81b30252 0x33405a82950012 0x5606680b50082 0x124c24e801d0f49))) (q (q (w 0x1e3c73c87a1015e 0x11a401080eb0f22 0x2d400480190022 0xefa00ac015019a) (w 0x25a42618d2506a6 0x7624f812b00ea 0x5606680150219 0x3dc07881330d5d)) (q (w 0x372010c08f022a 0x1cd4026800513ce 0x25a01cc0190022 0xee00880051b72) (w 0x86c6ca828b1a05 0x11a404481a1056a 0x127412b404181be 0xec020802e80ab)))) (q (q (q (w 0xbe00480150072 0x2d400280eb1d69 0x1d02017c011005e 0xa4a007c011001e) (w 0xa74121810101b6 0x252418d81870a42 0x8041c0895f1ec2 0x643cd87b10f86)) (q (w 0x443a08005016a 0x203c24f80b88073 0x8a41e08c610e4a 0x147400780390dc6) (w 0x1ec4002804101be 0xbc3cd87410f86 0x5400480190022 0xbe0208278801f))) (q (q (w 0x1e7c3a28005016a 0x2400c8011001e 0x117404d400f802a 0x2b201cc749040a) (w 0x315402c84ef04d6 0x68407d81971e1a 0x2400c8011009a 0x17e07580c080b3)) (q (w 0x23c08a80f70b31 0xf1c2958a8a80e3 0xfa407587c50472 0x21ac28480710db6) (w 0x443df87c30f96 0x97a038c0590012 0x23c08a80f70266 0x1db427f80fc80eb))))) (q (q (q (q (w 0x1fc05d829d0482 0x243dc87b30a12 0x135428e807500e2 0x164429805f01d6) (w 0x311203fc00f002a 0x18b41b48e890f06 0x1c403f8009012e 0x3ac26a851d00ea)) (q (w 0x5402c885300be 0x3c2c04b405f801e 0x16442980eb00be 0x214c0648015001e) (w 0x166007801500b2 0x2aa02fc0b50115 0x3bbc3e187b10042 0x10e401e80550bee))) (q (q (w 0x37c00480110082 0x3ac02f802f01ba 0x540048059016a 0x3dc090400f801e) (w 0x1dfc089825f002b 0xbe040800e8043 0x1ce43a2845f00a5 0x3c00880050996)) (q (w 0xaa029c0dd0083 0x11a4553822107c6 0x3cd425387c303a2 0x4402080530be2) (w 0x10c42c54041801e 0x14241108043040a 0x1ce439e8745005a 0x143a487410e6e)))) (q (q (q (w 0x10400780090022 0x146dc402d81ba 0x63412340438022 0x16f4553812f0926) (w 0x144c49687cd000e 0x1b2404985af011a 0x17dc01e84690342 0x4439c87bf0f86)) (q (w 0x1e021865b0012 0x1ec436c83e900a1 0x243da87370f56 0xbac0a44051801e) (w 0x44049830d007a 0x10c100849f0012 0x1564968aa680a7 0x203a02cc4690342))) (q (q (w 0xf42fb8af500a6 0x804719805100b2 0x10c32d8011093e 0xbc020802d000e) (w 0xf2028c009001e 0x73c2fb83e311ee 0x1ed439b87ab0f62 0xb400380430cb6)) (q (w 0x24007802f0082 0x44049807880b3 0x8ec7b0405f8012 0x207202fc04300be) (w 0x3d7c66a809300ae 0x10400480110b36 0x164028802d0086 0x104016800700be))))))) (q (q (q (q (q (q (w 0x164028800f005e 0x3d947b388ae805b 0x134436d40419b0e 0x1f0c3e585090082) (w 0x2400887c70f7e 0x19421886848083 0x3d947b386c31162 0xb402080111b0e)) (q (w 0x104069800f005e 0x10e007802f005a 0x361c7b28f6704bd 0x15e06b87b480a3) (w 0x12747b181890095 0x14402b8009014e 0xbc01680410086 0x1240484043801e))) (q (q (w 0x4ac53c86d5091e 0x1ac6444049893e 0x1cac16e82f10d9a 0x15c021800f012e) (w 0xbc02880490082 0x10e004800f005a 0x124021859b01c5 0x24008804100a2)) (q (w 0x374017802d001e 0x214c15e8f928087 0x1974110802d005e 0x10c008844d001e) (w 0x15e4a4872a8097 0xf47af85f70f86 0x4410081031a62 0x10c017802d001e)))) (q (q (q (w 0xfa404a40598096 0x1efc3e186db1722 0x4471980090f8e 0x1b641f4812c80bf) (w 0x19600487ab0f62 0xf423480fb0b5d 0x203a03ac5f10bee 0x1cac17582f30106)) (q (w 0x44719806500be 0x12c03a8059001e 0x24017802d0086 0x1d402c805f00ae) (w 0xbc01680430096 0x12c03a8809001e 0x3e016802f0086 0x64062402d82c2))) (q (q (w 0x15c475a402f801e 0x10e0088005012e 0x3022014c0290059 0x3a025cd250542) (w 0x292c24440578ae2 0x6e400e8787046e 0x42c14f849d00a2 0xa40e2805711b2)) (q (w 0xbc00480110086 0x5ac3854029801e 0x395403b87291812 0x1b6406387b2805f) (w 0xb404f80288087 0x1c4c178840c8053 0x1661c084a5040a 0x354402c8cc11be5))))) (q (q (q (q (w 0x1d1439b87390442 0xa400780091202 0x1660168011000a 0x443c880030f1d) (w 0x30c01e40038032 0x4413787cb0bda 0xa401680590006 0x1e343dc405f801e)) (q (w 0x1cc78f40658bd2 0x1942b882751d5a 0x242f484cd065e 0x8d4009845480cb) (w 0x23f2009cd3104aa 0x4a03ac0030186 0x16c778401381f6 0x1cac46f82eb05e2))) (q (q (w 0x1d400180130c42 0xb402c805f00ca 0x4e02b800f0052 0x16e39383c10dc9) (w 0x1cac178867b0d99 0xfe110803f00b6 0x359c14d81e50a09 0x6dc0128023131a)) (q (w 0x1dfc0ad81051f26 0xfe00780fb007e 0x17b40358df31029 0xfc01e8edd1f1a) (w 0x19403a80570026 0x24001805f0442 0x1640168029001e 0x3cc40618ef48007)))) (q (q (q (w 0x6402c80030f3e 0x2992001c029001e 0x2a9c52483fb0812 0x5c0018009143a) (w 0xb4007857103b2 0xc01485f3007a 0x23dc1bd84c08027 0x17cc01e801308d2)) (q (w 0x4e00180290012 0x5e395801102e9 0x196c00881bf031a 0xb400985710052) (w 0x63201fc00f0006 0x16600882eb061a 0xfc23b8a1d002e 0x15c4014865b0402))) (q (q (w 0x4c0078003005a 0x1ce40528276802f 0xaa01fc0090022 0x5c01f80111c66) (w 0xb400780030ae2 0xc9c36f402b9256 0x10c018c0090062 0xbac18680ca8087)) (q (w 0xc402181ef15ea 0xac23b8a1d01fe 0x5c7198cc1007e 0x4c2b880090022) (w 0x5e0078003005a 0x440c688c100b1 0x33542cd8dee8057 0xc32d80110402)))))) (q (q (q (q (q (w 0x15c76080290f6a 0x3b041b7802d002e 0x5c016801100ae 0x25cc00140178012) (w 0x1f1430387cc8053 0x2400887bf0db6 0x6342b880318e56 0xc0b08439037e)) (q (w 0x440078013002e 0x3814039403f8052 0x1e443ca86d70ae2 0xa400480190022) (w 0x1e1a021c00f02c2 0x440fb801f084e 0x13fc02185710062 0x11dc4548a1d0056))) (q (q (w 0x3c21c8161007e 0xa400980170006 0x3c2b8806c8007 0x243f280110f8e) (w 0xb400180290dce 0x11c1c080388007 0x4400287410e72 0x2439e81650006)) (q (w 0x143a487410a12 0x4e2b8800f8022 0x81408480b70109 0x14001873906ce) (w 0xbcc2d940178022 0x10c43a580850ac6 0x3ad40b08221002e 0x1ce439b87490026)))) (q (q (q (w 0x5e0078011000a 0x5c00980d902c1 0x440028009001e 0xc0198051001f) (w 0x10401940138032 0x1ba00bc0030032 0x49c087401f806e 0x302403180bd1b1a)) (q (w 0x1b0a014c0471a4a 0x1f46c6877f0226 0x13c179802900f6 0x2406880d70142) (w 0xc01980150016 0x1c401940298032 0x97a015c0030032 0x39c6928ae70a92))) (q (q (w 0xa4010802b00fa 0xcc00a80eb09aa 0x4c001800f0032 0x2440c98560802b) (w 0x30240318045022e 0xc01980091a4a 0x1342010c0110032 0x1c1c36587010a12)) (q (w 0x27436380298562 0x7c06b8ed70042 0x38cc0018009008e 0x5400b80110026) (w 0x184001401f801e 0x1fac26886ec8043 0x2406b86c71bc2 0x2c43a6829d0057))))) (q (q (q (q (w 0x34946048001008a 0x64019810301ce 0xac0148ed68003 0x11c00f80210002) (w 0x4c71980030012 0x3c00a80170022 0x600480151ec6 0x563bf8e5504bd)) (q (w 0x141446081df178d 0x5e09e852708f2 0x3b7446f831d1029 0x5c0f985ed1f1a) (w 0x6c006829b0ae2 0xadc19181af004a 0x12c02280910582 0x2c0738d251812))) (q (q (w 0x5847198009008e 0x64019800f0002 0x3600880130006 0x4437e801d0359) (w 0x6400180330012 0x5c024807c802f 0x40098161001a 0x60018009001e)) (q (w 0x1f1c7b3802f0d65 0x1d1401a881b0f6a 0xc0198011000a 0xedc40e400d8032) (w 0xa741e586c707c6 0x1ca435980230532 0x3494604816f008a 0x1b9c0cd8e3301ce)))) (q (q (q (w 0x175c00680a312f2 0x1f943da87c7008e 0x143a280350012 0x6400180330022) (w 0x30240b6870a801b 0x1acc00a80770e52 0xc82007c0351ece 0x28c0cd8e330ae2)) (q (w 0x1ed43a2800d001e 0x4400280010f8e 0x6400180330012 0x25c42178e928003) (w 0x8041b3847b095a 0x360c66f8d7a801b 0x494171847b058a 0x40048011038e))) (q (q (w 0x3400c80030066 0xc01980010022 0x25cc000400d8032 0x34004801c801f) (w 0xc00780190066 0x1f40d686fc801b 0x3c05f800d0027 0xc01980110002)) (q (w 0x15a475a40018032 0x4400280010076 0x162b580008007 0xb1c00040038006) (w 0x3e06e8002801b 0x2a3c24e851b07a5 0x42048a3d1abe 0x74402a401588d2)))))))) (q (q (q (q (w 0x1f0c2348009002a 0x1a00ac5f10022 0x634026861f04fa 0x9840d189a701aa) (w 0x11a40078015010e 0x400180190022 0x220a003c009001a 0xc05a8011094e)) (q (w 0xa007c007001a 0x2b6c7774015813e 0xc10080530dc6 0x17dc3e187b1001e) (w 0x1c01e800d002a 0x15a440340178022 0x3d8402c8a6103c2 0xc05a81d1002e))) (q (q (w 0x443e1800f0002 0x3400a85f70f62 0x372007c007007a 0x3c0038003004e) (w 0x6440334007800a 0x40088003000e 0x1e2b480008007 0x440038b1d1105)) (q (w 0x42b5800d0996 0x3e44a8012800f 0x15ac009c05d000d 0x15ac07240158002) (w 0x5e3bf800101f6 0x5c01e85f3013d 0x340018015000e 0x3dc077815a802f)))) (q (q (q (w 0x543bf80170646 0x1a00ac003001a 0x1a434a401781ba 0x1f0c3d8894901de) (w 0x129c2f880fb0222 0x2d40048011002e 0x4c003800d002a 0x2c14a400d8006)) (q (w 0x1400380b5001a 0x25c2b48ebe800b 0x1e00c885b0002 0x3e6441581371d65) (w 0xb1c2b4809706d2 0x1c0088051112a 0x36fa005c0010006 0x3c3420f855d140e))) (q (q (w 0x105c1b98dbb1076 0x10e444a85af0342 0x15a426a80090022 0xc07d8001000a) (w 0x15ac003800b10a6 0x14400740058002 0xc00080110872 0x2a400c80050066)) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h80 h93 h95 h97 h109 h111 h112 h114 h123 h125 h128 h143
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2399824 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4147,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1121 82),(R u112 Z2057 112),Z3080⟩,⟨Z335,Z1356,(R u109 Z2307 109),Z3328⟩,⟨Z560,Z1526,Z2636,Z3928⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1826 98),Z2871,Z4023⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4166,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1191,(R u34 Z2131 34),(R Z3123 u128 128)⟩,⟨Z383,Z1400,(R u109 Z2361 109),Z3639⟩,⟨Z626,(R u63 Z1569 63),(R Z2695 u114 114),Z3949⟩,⟨Z937,(R u109 Z1887 109),Z2927,Z4047⟩⟩,⟨⟨(R u65 Z221 65),Z1231,(R Z2196 u171 171),Z3220⟩,⟨(R u65 Z443 65),Z1428,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3854⟩,⟨Z706,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2732,Z3975⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),Z2968,Z4068⟩⟩,⟨⟨(R Z298 u66 66),Z1288,(R u112 Z2250 112),(R u63 Z3242 63)⟩,⟨Z539,Z1467,(R u34 (R u18 Z2561 18) 34),Z3907⟩,⟨Z779,Z1768,Z2799,Z4005⟩,⟨Z1038,(R Z2006 u111 111),(R Z3013 u114 114),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4154,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1154 u55 55) u151 151),(R u109 Z2091 109),(R Z3093 u188 188)⟩,⟨Z342,(R Z1367 u155 155),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3491⟩,⟨Z564,Z1541,Z2652,Z3935⟩,⟨(R u82 Z903 82),(R u98 Z1837 98),(R (R Z2883 u55 55) u184 184),Z4031⟩⟩,⟨⟨(R u65 Z129 65),Z1202,(R u98 Z2154 98),(R u63 Z3135 63)⟩,⟨Z395,Z1406,(R u109 Z2365 109),Z3670⟩,⟨Z646,Z1606,Z2700,Z3957⟩,⟨Z952,(R Z1901 u97 97),(R Z2938 u185 185),(R Z4051 u93 93)⟩⟩,⟨⟨(R u65 Z233 65),Z1248,Z2211,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z450 65),Z1433,Z2488,Z3872⟩,⟨(R Z719 u80 80),(R u34 (R u1 Z1668 1) 34),Z2755,Z3979⟩,⟨(R u82 Z1007 82),(R (R Z1982 u55 55) u167 167),Z2978,Z4076⟩⟩,⟨⟨Z309,(R u18 Z1303 18),(R u112 Z2255 112),(R u63 Z3265 63)⟩,⟨Z545,(R Z1473 u157 157),(R (R Z2615 u55 55) u179 179),Z3915⟩,⟨Z785,Z1780,(R u127 (R u119 Z2834 119) 127),Z4009⟩,⟨(R Z1070 u93 93),Z2021,(R u63 Z3019 63),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4158,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u119 Z1162 119),(R u109 Z2102 109),Z3112⟩,⟨Z349,(R Z1388 u95 95),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3498⟩,⟨Z607,(R Z1547 u93 93),Z2665,Z3939⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1841 98),(R u119 Z2892 119),Z4035⟩⟩,⟨⟨Z175,Z1216,(R u98 Z2161 98),Z3177⟩,⟨(R Z403 u80 80),Z1413,(R u112 Z2370 112),Z3765⟩,⟨(R u109 Z657 109),(R Z1628 u160 160),Z2717,Z3962⟩,⟨Z964,(R u34 Z1917 34),Z2958,(R Z4059 u93 93)⟩⟩,⟨⟨Z244,Z1260,(R Z2220 u123 123),(R Z3229 u128 128)⟩,⟨Z498,Z1440,Z2513,Z3898⟩,⟨Z724,(R u98 Z1736 98),Z2767,Z3984⟩,⟨(R u82 Z1011 82),(R u119 Z1987 119),Z2994,Z4081⟩⟩,⟨⟨Z318,(R u82 Z1325 82),(R u112 Z2261 112),(R u63 Z3271 63)⟩,⟨Z550,Z1503,(R u119 Z2621 119),Z3919⟩,⟨Z794,Z1792,(R u127 (R u119 Z2843 119) 127),Z4013⟩,⟨(R u18 Z1094 18),(R u112 Z2042 112),(R u63 Z3029 63),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4162,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,(R Z2114 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨Z353,(R (R Z1392 u95 95) u123 123),(R u112 (R u109 Z2356 109) 112),Z3602⟩,⟨(R Z616 u80 80),(R u63 Z1562 63),Z2682,Z3944⟩,⟨Z926,(R Z1877 u45 45),(R Z2911 u128 128),Z4042⟩⟩,⟨⟨(R Z191 u66 66),Z1225,Z2183,(R Z3198 u190 190)⟩,⟨(R u1 Z426 1),Z1424,(R u63 Z2401 63),Z3800⟩,⟨(R Z692 u142 142),Z1643,(R (R Z2724 u55 55) u181 181),Z3966⟩,⟨Z970,(R u98 Z1937 98),(R Z2963 u125 125),(R Z4063 u93 93)⟩⟩,⟨⟨Z282,(R Z1282 u93 93),Z2226,(R u63 Z3236 63)⟩,⟨Z518,Z1452,(R (R Z2539 u97 97) u114 114),(R Z3902 u93 93)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1752,Z2787,Z3993⟩,⟨Z1025,(R u119 Z1996 119),Z3003,Z4099⟩⟩,⟨⟨Z330,(R u82 Z1332 82),(R u112 Z2267 112),Z3319⟩,⟨Z556,Z1510,(R u119 Z2627 119),Z3923⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,(R u127 (R u119 Z2850 119) 127),(R Z4018 u93 93)⟩,⟨(R u82 Z1114 82),(R u112 Z2051 112),(R u63 Z3036 63),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4149,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1129,Z2060,Z3086⟩,⟨Z336,(R Z1363 u155 155),(R u109 Z2309 109),Z3378⟩,⟨Z561,Z1538,(R u119 Z2639 119),Z3929⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2872,Z4028⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4167,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1192,(R u98 Z2145 98),(R u63 Z3125 63)⟩,⟨Z385,Z1401,(R u109 Z2362 109),Z3641⟩,⟨Z630,(R u63 Z1571 63),(R Z2696 u114 114),Z3950⟩,⟨Z941,(R u109 Z1892 109),(R Z2933 u185 185),Z4048⟩⟩,⟨⟨(R u65 Z225 65),Z1235,Z2198,Z3221⟩,⟨(R u65 Z446 65),Z1429,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3866⟩,⟨Z716,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u119 Z2738 119),Z3976⟩,⟨(R u82 Z998 82),(R u98 Z1949 98),Z2971,Z4073⟩⟩,⟨⟨Z300,(R u18 Z1293 18),Z2252,(R u63 Z3243 63)⟩,⟨Z541,(R Z1469 u157 157),Z2594,Z3912⟩,⟨Z780,Z1777,(R Z2802 u114 114),Z4006⟩,⟨Z1039,Z2011,(R Z3015 u114 114),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4155,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1155 u55 55) u151 151),Z2093,(R Z3094 u188 188)⟩,⟨Z343,Z1370,(R (R u109 Z2324 109) u111 111),Z3493⟩,⟨Z565,Z1542,Z2653,Z3936⟩,⟨(R u82 Z906 82),(R u98 Z1838 98),(R (R Z2884 u55 55) u184 184),Z4032⟩⟩,⟨⟨(R u65 Z130 65),Z1210,(R u98 Z2157 98),(R u63 Z3137 63)⟩,⟨Z398,Z1407,(R u112 Z2367 112),Z3697⟩,⟨(R u109 Z648 109),Z1617,Z2706,Z3958⟩,⟨Z960,Z1905,Z2946,(R Z4053 u93 93)⟩⟩,⟨⟨(R u65 Z237 65),Z1251,(R (R Z2217 u111 111) u123 123),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z452 65),Z1437,Z2499,Z3895⟩,⟨(R Z720 u80 80),(R u34 (R u1 Z1669 1) 34),Z2756,Z3980⟩,⟨(R u82 Z1008 82),(R (R Z1983 u55 55) u167 167),Z2990,Z4077⟩⟩,⟨⟨Z310,(R u82 Z1316 82),(R u112 Z2256 112),(R u63 Z3266 63)⟩,⟨Z546,Z1500,(R (R Z2616 u55 55) u179 179),Z3916⟩,⟨Z788,Z1781,(R u127 (R u119 Z2837 119) 127),Z4010⟩,⟨(R Z1074 u93 93),Z2030,(R u63 Z3023 63),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4159,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u119 Z1165 119),(R u109 Z2103 109),Z3113⟩,⟨Z350,(R (R Z1389 u95 95) u123 123),Z2329,Z3500⟩,⟨(R Z612 u80 80),(R Z1551 u93 93),Z2671,Z3940⟩,⟨Z917,Z1850,(R u119 Z2895 119),Z4036⟩⟩,⟨⟨Z186,Z1217,Z2166,Z3184⟩,⟨(R Z404 u80 80),Z1414,(R u112 Z2371 112),Z3771⟩,⟨(R u109 Z659 109),(R Z1629 u160 160),Z2720,Z3963⟩,⟨Z966,(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125),(R Z4060 u93 93)⟩⟩,⟨⟨Z247,Z1264,(R (R Z2221 u111 111) u123 123),(R u63 Z3232 63)⟩,⟨(R Z509 u66 66),Z1441,Z2525,Z3899⟩,⟨Z739,(R u98 Z1739 98),Z2768,(R Z3985 u93 93)⟩,⟨(R u82 Z1012 82),Z1988,Z2995,Z4091⟩⟩,⟨⟨Z319,(R u82 Z1328 82),(R u112 Z2262 112),(R u63 Z3273 63)⟩,⟨Z551,Z1504,Z2623,Z3920⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1794 u97 97),(R u127 (R u119 Z2846 119) 127),Z4014⟩,⟨(R u82 Z1103 82),Z2044,(R u63 Z3030 63),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4163,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1186,Z2117,(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z377 u136 136),(R (R Z1393 u95 95) u123 123),(R u112 (R u109 Z2357 109) 112),Z3613⟩,⟨(R Z617 u80 80),(R u63 Z1563 63),Z2690,(R Z3945 u93 93)⟩,⟨Z934,(R u109 Z1880 109),Z2912,Z4044⟩⟩,⟨⟨Z194,Z1226,(R Z2191 u171 171),(R Z3199 u190 190)⟩,⟨(R u65 Z434 65),Z1425,(R u63 Z2402 63),Z3813⟩,⟨Z703,(R (R Z1653 u80 80) u95 95),(R (R Z2726 u55 55) u181 181),Z3967⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),(R (R Z2964 u123 123) u125 125),(R Z4064 u93 93)⟩⟩,⟨⟨Z287,(R Z1283 u93 93),Z2231,(R u63 Z3237 63)⟩,⟨Z519,Z1454,(R u34 (R u18 Z2551 18) 34),Z3903⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1763,Z2788,Z3994⟩,⟨Z1027,Z1997,Z3004,Z4101⟩⟩,⟨⟨Z331,Z1341,(R u112 Z2268 112),Z3324⟩,⟨Z557,Z1513,Z2630,(R Z3924 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1800 34),(R u127 (R u119 Z2852 119) 127),Z4019⟩,⟨(R u82 Z1115 82),(R u112 Z2052 112),(R u63 Z3037 63),Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4151,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1151 u55 55) u151 151),Z2064,Z3090⟩,⟨Z340,(R Z1364 u155 155),(R u109 Z2311 109),Z3488⟩,⟨Z562,Z1539,(R Z2644 u123 123),Z3932⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),(R (R Z2880 u55 55) u184 184),Z4029⟩⟩,⟨⟨(R u65 Z127 65),Z1197,(R u98 Z2148 98),(R u63 Z3126 63)⟩,⟨Z386,Z1402,(R u109 Z2363 109),Z3644⟩,⟨Z632,(R u63 Z1572 63),(R Z2697 u114 114),Z3955⟩,⟨Z948,(R u109 Z1893 109),(R Z2934 u185 185),Z4049⟩⟩,⟨⟨(R u65 Z231 65),Z1236,Z2200,Z3222⟩,⟨(R u65 Z447 65),Z1430,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3868⟩,⟨Z717,(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125),Z3977⟩,⟨(R u82 Z999 82),Z1958,Z2972,Z4074⟩⟩,⟨⟨Z306,(R u18 Z1297 18),Z2253,(R u63 Z3246 63)⟩,⟨Z543,(R Z1470 u157 157),Z2596,Z3913⟩,⟨Z782,Z1778,(R Z2804 u114 114),Z4007⟩,⟨Z1043,Z2014,(R Z3016 u114 114),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u119 Z1159 119),(R u109 Z2096 109),(R Z3096 u188 188)⟩,⟨Z344,Z1375,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3495⟩,⟨Z594,Z1545,Z2654,Z3937⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),(R u119 Z2888 119),Z4033⟩⟩,⟨⟨Z139,Z1213,(R u98 Z2158 98),(R u63 Z3139 63)⟩,⟨(R Z400 u80 80),Z1411,(R u112 Z2368 112),Z3706⟩,⟨(R u109 Z651 109),Z1626,Z2708,Z3959⟩,⟨Z961,(R u34 Z1906 34),Z2947,(R Z4054 u93 93)⟩⟩,⟨⟨(R u65 Z238 65),Z1254,(R Z2218 u111 111),(R (R Z3226 u125 125) u128 128)⟩,⟨Z455,Z1438,Z2511,Z3896⟩,⟨(R Z721 u80 80),(R u34 (R Z1729 u2 2) 34),Z2757,Z3982⟩,⟨(R u82 Z1009 82),(R (R Z1984 u55 55) u167 167),Z2991,Z4078⟩⟩,⟨⟨Z315,(R u82 Z1319 82),Z2257,(R u63 Z3268 63)⟩,⟨Z547,Z1501,(R (R Z2619 u55 55) u179 179),Z3917⟩,⟨Z789,Z1789,(R u127 (R u119 Z2840 119) 127),Z4011⟩,⟨Z1076,(R u112 Z2039 112),(R u63 Z3024 63),Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4160,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u119 Z1174 119),Z2106,Z3117⟩,⟨Z351,(R (R Z1390 u95 95) u123 123),Z2348,Z3553⟩,⟨(R Z613 u80 80),(R u63 Z1557 63),Z2678,Z3942⟩,⟨Z922,Z1852,Z2897,Z4038⟩⟩,⟨⟨Z187,Z1222,Z2170,Z3186⟩,⟨(R Z405 u80 80),Z1421,Z2374,Z3773⟩,⟨(R Z665 u93 93),(R Z1630 u160 160),(R (R Z2721 u55 55) u181 181),Z3964⟩,⟨Z967,(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125),(R Z4061 u93 93)⟩⟩,⟨⟨(R Z270 u2 2),Z1265,(R (R Z2222 u111 111) u123 123),(R u63 Z3233 63)⟩,⟨(R Z510 u66 66),Z1444,(R (R Z2537 u97 97) u114 114),Z3900⟩,⟨Z761,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2778,(R Z3986 u93 93)⟩,⟨Z1021,(R u119 Z1990 119),Z2997,Z4093⟩⟩,⟨⟨Z320,(R u82 Z1329 82),Z2265,Z3317⟩,⟨Z554,Z1507,Z2624,Z3921⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1795 u97 97),(R u127 (R u119 Z2847 119) 127),Z4016⟩,⟨(R u82 Z1107 82),(R u112 Z2045 112),(R u63 Z3031 63),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4164,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1189,(R u34 Z2119 34),(R Z3121 u123 123)⟩,⟨(R Z378 u136 136),Z1394,(R u112 (R u109 Z2358 109) 112),Z3632⟩,⟨Z618,(R u63 Z1566 63),Z2691,Z3946⟩,⟨Z935,Z1882,Z2916,Z4045⟩⟩,⟨⟨(R u1 Z207 1),Z1228,(R Z2193 u171 171),(R Z3200 u190 190)⟩,⟨(R u65 Z437 65),Z1426,(R u112 Z2472 112),Z3823⟩,⟨Z704,(R (R Z1654 u95 95) u128 128),(R u119 Z2727 119),Z3969⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),Z2965,Z4065⟩⟩,⟨⟨Z293,(R Z1286 u93 93),Z2233,(R u63 Z3239 63)⟩,⟨Z522,Z1456,(R u34 (R u18 Z2557 18) 34),Z3904⟩,⟨(R (R Z776 u95 95) u111 111),Z1764,Z2793,Z3995⟩,⟨Z1032,(R u119 Z2000 119),Z3007,Z4103⟩⟩,⟨⟨Z333,Z1343,Z2269,Z3325⟩,⟨Z558,Z1515,(R u119 Z2632 119),Z3925⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),(R u119 Z2855 119),Z4020⟩,⟨(R u82 Z1119 82),(R u112 Z2054 112),Z3071,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4153,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1153 u55 55) u151 151),(R Z2089 u45 45),(R Z3092 u188 188)⟩,⟨Z341,(R Z1366 u155 155),(R u109 Z2320 109),Z3489⟩,⟨Z563,Z1540,Z2647,Z3934⟩,⟨(R u82 Z902 82),(R u98 Z1836 98),(R (R Z2881 u55 55) u184 184),Z4030⟩⟩,⟨⟨(R u65 Z128 65),Z1200,(R u98 Z2151 98),(R u63 Z3128 63)⟩,⟨Z392,Z1404,(R u109 Z2364 109),Z3661⟩,⟨Z645,(R u63 Z1573 63),(R Z2699 u114 114),Z3956⟩,⟨Z951,(R u109 Z1898 109),(R Z2935 u185 185),(R Z4050 u93 93)⟩⟩,⟨⟨(R u65 Z232 65),Z1247,Z2205,Z3223⟩,⟨(R u65 Z449 65),Z1432,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3870⟩,⟨(R Z718 u80 80),(R u34 (R u1 Z1666 1) 34),Z2753,Z3978⟩,⟨(R u82 Z1000 82),(R (R Z1979 u55 55) u167 167),Z2977,Z4075⟩⟩,⟨⟨Z308,(R u18 Z1299 18),(R u112 Z2254 112),(R (R u63 (R Z3247 u55 55) 63) u191 191)⟩,⟨Z544,(R Z1471 u157 157),Z2603,Z3914⟩,⟨Z783,Z1779,(R Z2805 u114 114),Z4008⟩,⟨Z1052,Z2017,(R Z3017 u114 114),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4157,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1161,(R u109 Z2097 109),Z3111⟩,⟨Z346,Z1381,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3496⟩,⟨Z595,Z1546,Z2664,Z3938⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),(R u119 Z2891 119),(R Z4034 u93 93)⟩⟩,⟨⟨Z172,Z1214,(R u98 Z2160 98),(R Z3149 u45 45)⟩,⟨(R Z401 u80 80),Z1412,(R u112 Z2369 112),Z3756⟩,⟨(R u109 Z653 109),(R Z1627 u160 160),Z2710,Z3960⟩,⟨Z963,(R u34 Z1910 34),Z2948,(R Z4057 u93 93)⟩⟩,⟨⟨(R u65 Z239 65),Z1259,(R (R Z2219 u111 111) u123 123),(R (R Z3227 u125 125) u128 128)⟩,⟨Z472,Z1439,Z2512,Z3897⟩,⟨(R Z723 u80 80),(R u98 Z1735 98),Z2762,Z3983⟩,⟨(R u82 Z1010 82),Z1985,Z2992,Z4079⟩⟩,⟨⟨Z316,(R u82 Z1323 82),Z2258,(R u63 Z3269 63)⟩,⟨Z548,Z1502,(R (R Z2620 u55 55) u179 179),Z3918⟩,⟨Z791,Z1790,(R u127 (R u119 Z2841 119) 127),Z4012⟩,⟨(R u18 Z1081 18),Z2041,(R u63 Z3025 63),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4161,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1176 u95 95),(R u109 Z2109 109),(R (R Z3118 u123 123) u128 128)⟩,⟨Z352,(R Z1391 u123 123),Z2349,Z3559⟩,⟨(R Z614 u80 80),(R u63 Z1560 63),Z2681,Z3943⟩,⟨Z924,Z1868,Z2901,Z4039⟩⟩,⟨⟨(R Z190 u66 66),Z1223,Z2175,Z3190⟩,⟨Z406,Z1423,(R u63 Z2399 63),Z3774⟩,⟨Z671,(R Z1631 u160 160),(R (R Z2722 u55 55) u181 181),(R Z3965 u93 93)⟩,⟨Z969,(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125),(R Z4062 u93 93)⟩⟩,⟨⟨Z275,Z1277,Z2223,(R u63 Z3235 63)⟩,⟨Z512,Z1446,(R (R Z2538 u97 97) u114 114),Z3901⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1746,Z2781,Z3988⟩,⟨Z1023,(R u119 Z1994 119),Z2998,Z4095⟩⟩,⟨⟨Z328,(R u82 Z1331 82),(R u112 Z2266 112),Z3318⟩,⟨Z555,Z1509,(R u119 Z2626 119),Z3922⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1796 u97 97),(R u127 (R u119 Z2849 119) 127),Z4017⟩,⟨(R u82 Z1113 82),(R u112 Z2046 112),(R u63 Z3035 63),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4165,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1190,(R u34 Z2125 34),(R (R Z3122 u123 123) u128 128)⟩,⟨Z382,Z1397,(R u112 (R u109 Z2359 109) 112),Z3633⟩,⟨Z621,(R u63 Z1568 63),Z2693,Z3947⟩,⟨Z936,(R u109 Z1886 109),Z2919,Z4046⟩⟩,⟨⟨(R u1 Z212 1),Z1230,(R Z2195 u171 171),(R Z3201 u190 190)⟩,⟨(R u65 Z440 65),Z1427,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3849⟩,⟨Z705,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u119 Z2729 119),Z3970⟩,⟨(R u18 Z985 18),(R u98 Z1944 98),Z2966,Z4067⟩⟩,⟨⟨(R Z296 u66 66),(R Z1287 u93 93),Z2243,(R u63 Z3240 63)⟩,⟨Z531,Z1457,(R u34 (R u18 Z2560 18) 34),Z3906⟩,⟨Z778,Z1766,Z2794,Z3996⟩,⟨Z1037,(R u119 Z2003 119),(R Z3012 u114 114),Z4106⟩⟩,⟨⟨Z334,Z1345,Z2273,Z3327⟩,⟨Z559,Z1516,(R u119 Z2633 119),Z3926⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1803 34),Z2859,Z4022⟩,⟨(R u82 Z1120 82),(R u112 Z2055 112),Z3073,Z4145⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
