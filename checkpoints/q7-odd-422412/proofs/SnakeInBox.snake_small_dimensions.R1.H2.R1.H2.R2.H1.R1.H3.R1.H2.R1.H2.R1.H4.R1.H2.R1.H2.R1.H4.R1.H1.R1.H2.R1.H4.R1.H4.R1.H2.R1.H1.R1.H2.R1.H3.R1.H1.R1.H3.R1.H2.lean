import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2535828 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 123155503644696) (lf 548871) (lf 548871)) (lf 32438747488267) (lf 1695823) (lf 1958095)) (node (node (lf 647175) (lf 136351656640566) (lf 647175) (lf 647175)) (lf 133603213631667) (lf 5973385237) (lf 1711436585663037500)) (node (node (lf 101715094462613) (lf 14630559834) (lf 101715094462613) (lf 101715094462613)) (lf 1548349) (lf 999919527894007962) (lf 3408183)) (node (lf 8117414155484147122316) (lf 13893165191) (lf 133056612294850) (lf 3309929))) (node (node (node (lf 11208417415) (lf 119857237147676) (lf 11208417415) (lf 11208417415)) (lf 129205167022219) (lf 62127843434569) (lf 7852679219)) (node (node (lf 3422740499) (lf 13087801408) (lf 3422740499) (lf 3422740499)) (lf 3825655847) (lf 5973401671) (lf 3260675)) (node (node (lf 7969714099905612644488) (lf 16912449637) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16980091067) (lf 123709890977997) (lf 3506497)) (node (lf 53328528777241) (lf 15638143177) (lf 130857454583974) (lf 3539313))) (node (node (node (lf 221195) (lf 15704342563) (lf 221195) (lf 221195)) (lf 97318524510375) (lf 132506252353743) (lf 139104933028053)) (node (node (lf 10182981059645553156114) (lf 14631329882) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 35737953558553) (lf 53332287234073) (lf 3375389)) (node (lf 6107127819) (lf 106115489988768) (lf 8265136760400524181660) (lf 3342667)) (node (lf 123708011454617) (lf 129207314784459) (lf 1630361895557480490) (lf 3506557))) (node (node (node (lf 86321394720907) (lf 131953073193006) (lf 86321394720907) (lf 86321394720907)) (lf 11879702673) (lf 63228026200147) (lf 8121032793)) (node (node (lf 5838921751) (lf 123159127523406) (lf 5838921751) (lf 5838921751)) (lf 1531963) (lf 1558296054712582170) (lf 3162407)) (node (lf 51131384569883) (lf 696397) (lf 123710025212113) (lf 3490139)) (node (lf 10846928731713944436742) (lf 6241787981) (lf 16175177963) (lf 128652524994576)))) (node (node (node (node (lf 1597575) (lf 133051108442136) (lf 1597575) (lf 1597575)) (lf 10994520702000933650442) (lf 122609573945547) (lf 62129722499121)) (node (node (lf 5436088337) (lf 13087752250) (lf 5436088337) (lf 5436088337)) (lf 133053122240658) (lf 14564368595) (lf 139104664527037)) (node (node (lf 119307817394327) (lf 136354072559706) (lf 119307817394327) (lf 119307817394327)) (lf 33539064504349) (lf 68725987057755) (lf 3359035)) (node (lf 1318945) (lf 7047028807) (lf 958565) (lf 3457387))) (node (node (node (lf 1122313) (lf 131951865233436) (lf 1122313) (lf 1122313)) (lf 1400973) (lf 62128917192781) (lf 134706483716275)) (node (node (lf 5570453523) (lf 123158187999296) (lf 5570453523) (lf 5570453523)) (lf 11437233557518980268054) (lf 12617969311018801217558) (lf 3449251)) (node (node (lf 7969822190145161560200) (lf 138554169589866) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139101174472861) (lf 121510733455517) (lf 3195205)) (node (lf 35736342700049) (lf 1663051) (lf 62129453998121) (lf 3211639))) (node (node (node (lf 5033385995) (lf 16912449571) (lf 5033385995) (lf 5033385995)) (lf 130853696299174) (lf 123709085556881) (lf 138555110105300)) (node (node (lf 116558702747794) (lf 15704342595) (lf 116558702747794) (lf 116558702747794)) (lf 35737953443865) (lf 123709622493337) (lf 3359007)) (node (lf 120407060603027) (lf 614467) (lf 15101321435) (lf 3490127)) (node (lf 1008911880453062808) (lf 120410416439435) (lf 1071986469458690250) (lf 85771570872336))) (node (node (node (lf 10537279629) (lf 102266795671606) (lf 10537279629) (lf 10537279629)) (lf 132503030849681) (lf 102158438002440724053245970) (lf 136905641238745)) (node (node (lf 83573018345606) (lf 133054732320846) (lf 83573018345606) (lf 83573018345606)) (lf 1414163272303001626) (lf 122610379350171) (lf 3244331)) (node (lf 85837127663781805736280076) (lf 1745091) (lf 123710025113761) (lf 3375457)) (node (lf 12282290311) (lf 7315496973) (lf 139104396091597) (lf 138548129792016)))) (node (node (node (node (lf 106662426919046) (lf 95667980976156) (lf 106662426919046) (lf 106662426919046)) (lf 11745452171) (lf 1071971074416656582) (lf 1657386792259289136)) (node (node (lf 936836693155217544) (lf 123157785346106) (lf 936836693155217544) (lf 936836693155217544)) (lf 4094107701) (lf 14832836821) (lf 139104060407996)) (node (node (lf 119307817394325) (lf 131956428636256) (lf 119307817394325) (lf 119307817394325)) (lf 68723839311925) (lf 68725718605853) (lf 3522875)) (node (lf 6509830173) (lf 7047159881) (lf 16040927399) (lf 3309933))) (node (node (node (lf 110511187370119) (lf 11677319203) (lf 110511187370119) (lf 110511187370119)) (lf 1941681) (lf 62128917192721) (lf 134156727894194)) (node (node (lf 14161191059) (lf 133053792796736) (lf 14161191059) (lf 14161191059)) (lf 100617327796375) (lf 53332287348809) (lf 3383707)) (node (node (lf 3959660571) (lf 136355683172466) (lf 3959660571) (lf 3959660571)) (lf 1441187618913452080) (lf 139103322218709) (lf 3342661)) (node (lf 88521223381137) (lf 50033081278475) (lf 16712016073) (lf 3342711))) (node (node (node (lf 13624254603) (lf 11677491246) (lf 13624254603) (lf 13624254603)) (lf 62125695688745) (lf 132505178546321) (lf 942167)) (node (node (lf 1677910023) (lf 16241279043) (lf 1677910023) (lf 1677910023)) (lf 106115288719513) (lf 136904298930329) (lf 3490079)) (node (lf 120409073868947) (lf 1663171) (lf 1843297) (lf 3359063)) (node (lf 352291) (lf 8043708269824413548682) (lf 1071985919098699946) (lf 102264245534736))) (node (node (node (lf 139275) (lf 113261912113206) (lf 139275) (lf 139275)) (lf 132504104607889) (lf 981901281160872082) (lf 136905574121688)) (node (node (lf 1253401) (lf 15033172054) (lf 1253401) (lf 1253401)) (lf 103916399648923) (lf 122610245066907) (lf 3408175)) (node (lf 121506572230805) (lf 116561924391106) (lf 1013431976714764496) (lf 3514795)) (node (lf 2751782921) (lf 13758980237) (lf 1135039063399416012) (lf 100065759117336)))) (node (node (node (node (lf 319495) (lf 10469531676) (lf 319495) (lf 319495)) (lf 15771984011) (lf 1712209) (lf 1085498367919390896)) (node (node (lf 7674638256168252833928) (lf 133053390143546) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7852236853) (lf 14832803989) (lf 3162371)) (node (node (lf 101715631349897) (lf 15704342629) (lf 101715631349897) (lf 101715631349897)) (lf 12953559227) (lf 53332555702301) (lf 3375425)) (node (lf 4362346513) (lf 13490512009) (lf 15235342503) (lf 3408241))) (node (node (node (lf 109961364504713) (lf 13825064995) (lf 109961364504713) (lf 109961364504713)) (lf 1062952877965000844) (lf 114912858316945) (lf 112434528969722038816768052)) (node (node (lf 12013756563) (lf 13826023502) (lf 12013756563) (lf 12013756563)) (lf 100617260679318) (lf 66526426882073) (lf 3375385)) (node (lf 50031738724379) (lf 106115288670369) (lf 139103322218653) (lf 3162443)) (node (lf 123705863938193) (lf 99740291233316286277107722) (lf 59930564976683) (lf 3375485))) (node (node (node (lf 909820593553113227) (lf 119858445107246) (lf 909820593553113227) (lf 909820593553113227)) (lf 35737416572945) (lf 8855446076609772716176) (lf 2039929)) (node (node (lf 3691175955) (lf 16912449603) (lf 3691175955) (lf 3691175955)) (lf 105565532897432) (lf 50033349713947) (lf 3227941)) (node (lf 981886983818403986) (lf 630851) (lf 1585320401323032608) (lf 3293529)) (node (lf 1315106070263562274) (lf 1679437) (lf 68727060930637) (lf 9664380944))) (node (node (node (lf 5301985297) (lf 12214640694) (lf 5301985297) (lf 5301985297)) (lf 32439284424723) (lf 6241820755) (lf 136904768684216)) (node (node (lf 84628054252200188107210760) (lf 16241279062) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103366643826858) (lf 8191345281055680184474) (lf 3162419)) (node (lf 6936696433977169445004) (lf 12027628456416746422278) (lf 1013430876934635680) (lf 3309923)) (node (lf 7046832169) (lf 15906611405) (lf 16175194287) (lf 13087473688))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10201374744) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831894059) (lf 5436465227) (lf 1958063)) (node (node (lf 647215) (lf 138550679928886) (lf 647215) (lf 647215)) (lf 133602945163411) (lf 7852499029) (lf 1711436585662906428)) (node (node (lf 119307280507029) (lf 128657491050586) (lf 119307280507029) (lf 119307280507029)) (lf 35738222026805) (lf 1810525) (lf 3424567)) (node (lf 8117414157133615890572) (lf 927851487757353094) (lf 827491) (lf 3342697))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (lf 1053944579064422538) (lf 62128917192783) (lf 7718330419)) (node (node (lf 5570224147) (lf 113262583201856) (lf 5570224147) (lf 5570224147)) (lf 3825655831) (lf 5973401623) (lf 3293443)) (node (node (lf 7969822190145161576596) (lf 131957099724906) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 139100906021021) (lf 139103322218715) (lf 3522881)) (node (lf 35736342732817) (lf 14564270217) (lf 130857051930790) (lf 3277173))) (node (node (node (lf 352267) (lf 16107044899) (lf 352267) (lf 352267)) (lf 1071953480082866342) (lf 123709085573265) (lf 138555110105330)) (node (node (lf 86321931657363) (lf 15033172035) (lf 86321931657363) (lf 86321931657363)) (lf 66524816023607) (lf 66526963769369) (lf 3391773)) (node (lf 6107389979) (lf 106115221553312) (lf 9298167940976811344028) (lf 3359055)) (node (lf 123708011454609) (lf 120410282221707) (lf 131407546245323) (lf 3539325))) (node (node (node (lf 9731940491) (lf 133052584837166) (lf 9731940491) (lf 9731940491)) (lf 16174686383) (lf 63228026216531) (lf 8121032761)) (node (node (lf 84023517546404981246148614) (lf 13825253454) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 33539064487979) (lf 1558295504352788506) (lf 3211559)) (node (lf 85835946946058649289785356) (lf 11953940565911115726914) (lf 123710025212065) (lf 3539291)) (node (lf 100617059360903) (lf 7315529805) (lf 139104127639757) (lf 131951059927056)))) (node (node (node (node (lf 1204363) (lf 136349643374616) (lf 1204363) (lf 1204363)) (lf 10994736874783047434250) (lf 122609573945543) (lf 1657386792527921232)) (node (node (lf 44533509398541) (lf 113262180548666) (lf 44533509398541) (lf 44533509398541)) (lf 133053390676114) (lf 14832804051) (lf 139104597410012)) (node (node (lf 101715094462601) (lf 138553095848026) (lf 101715094462601) (lf 101715094462601)) (lf 68723570860085) (lf 53332555816989) (lf 3391803)) (node (lf 2214830105) (lf 5973352521) (lf 16040927459) (lf 3506539))) (node (node (node (lf 40134926082057) (lf 133051376877596) (lf 40134926082057) (lf 40134926082057)) (lf 1941675) (lf 53331750395921) (lf 134706483585203)) (node (node (lf 10134659219) (lf 12885729344) (lf 10134659219) (lf 10134659219)) (lf 101717107957927) (lf 1777753) (lf 3482023)) (node (node (lf 1269787) (lf 133057014022256) (lf 1269787) (lf 1269787)) (lf 16980091037) (lf 139103053766861) (lf 3227973)) (node (lf 53328528744465) (lf 50033081294923) (lf 13282196222757233557544) (lf 3252619))) (node (node (node (lf 5033517067) (lf 100067235512366) (lf 5033517067) (lf 5033517067)) (lf 130853629149350) (lf 132505178579089) (lf 991347)) (node (node (lf 1237015) (lf 15705071722) (lf 1237015) (lf 1237015)) (lf 66524816023593) (lf 136903762026649) (lf 3408159)) (node (lf 102814874558603) (lf 680003) (lf 15101321423) (lf 3211601)) (node (lf 1008911880453062800) (lf 129206509461643) (lf 1071986469458690218) (lf 9663963152))) (node (node (node (lf 112710479126669) (lf 105565330604086) (lf 112710479126669) (lf 112710479126669)) (lf 12953460881) (lf 133605361361107) (lf 136905641238713)) (node (node (lf 100065759912082) (lf 136353267253326) (lf 100065759912082) (lf 100065759912082)) (lf 1414163272302936090) (lf 121510733439179) (lf 3309867)) (node (lf 85837127663781805736230924) (lf 1679561) (lf 123709890961617) (lf 3408225)) (node (lf 100067236438150) (lf 14027432139) (lf 16980517101) (lf 85772107743256)))) (node (node (node (node (lf 1105927) (lf 100066027552796) (lf 1105927) (lf 1105927)) (lf 15772016811) (lf 1071978771065200842) (lf 132506789224625)) (node (node (lf 936845489248239752) (lf 12483076154) (lf 936845489248239752) (lf 936845489248239752)) (lf 3825639445) (lf 16443449557) (lf 1139544861982818492)) (node (node (lf 101715094446217) (lf 133055940280416) (lf 101715094446217) (lf 101715094446217)) (lf 68723839311901) (lf 68725987057749) (lf 3277117)) (node (lf 2214797329) (lf 14027399367) (lf 15637995687) (lf 3342701))) (node (node (node (lf 110511187435657) (lf 12214255651) (lf 110511187435657) (lf 110511187435657)) (lf 1548429) (lf 101553901283135817486237712) (lf 134156727763122)) (node (node (lf 10403111059) (lf 136352327729216) (lf 10403111059) (lf 10403111059)) (lf 101167352135846) (lf 66526963769431) (lf 3244301)) (node (node (lf 6107144219) (lf 138554706460786) (lf 6107144219) (lf 6107144219)) (lf 1441187618913452064) (lf 123709890928797) (lf 3211591)) (node (lf 106113677893785) (lf 58829174300683) (lf 136905372803273) (lf 3449251))) (node (node (node (lf 11476885643) (lf 13087653934) (lf 11476885643) (lf 11476885643)) (lf 35737416622097) (lf 132506252353681) (lf 942135)) (node (node (lf 3691192343) (lf 16241942642) (lf 3691192343) (lf 3691192343)) (lf 136902151184567) (lf 136903761928345) (lf 3522847)) (node (lf 120409073868939) (lf 1728707) (lf 53332555800657) (lf 3424599)) (node (lf 417827) (lf 8634004080183119200394) (lf 1941613) (lf 105562780467216))) (node (node (node (lf 139271) (lf 12214517814) (lf 139271) (lf 139271)) (lf 1080969475564880016) (lf 1089987672217763986) (lf 136905574121656)) (node (node (lf 48929945346069) (lf 827478) (lf 48929945346069) (lf 48929945346069)) (lf 103916399583387) (lf 122610245001371) (lf 3457327)) (node (lf 121506572230797) (lf 1630279) (lf 1013431976714764448) (lf 3539297)) (node (lf 7046766631) (lf 14832771277) (lf 16175194347) (lf 102264782405656)))) (node (node (node (node (lf 581639) (lf 13087506460) (lf 581639) (lf 581639)) (lf 102816082649227) (lf 53331750412365) (lf 1085498367650955440)) (node (node (lf 1204243) (lf 136351925076026) (lf 1204243) (lf 1204243)) (lf 7852171285) (lf 16443416725) (lf 3187075)) (node (node (lf 119309428072601) (lf 16107044965) (lf 119309428072601) (lf 119309428072601)) (lf 106115557187741) (lf 68725987057693) (lf 3408193)) (node (lf 6509830161) (lf 14564335817) (lf 130857454813382) (lf 3457393))) (node (node (node (lf 1138699) (lf 704547) (lf 1138699) (lf 1138699)) (lf 1433647) (lf 123709085573321) (lf 139104933028083)) (node (node (lf 14161240211) (lf 704579) (lf 14161240211) (lf 14161240211)) (lf 1515577) (lf 66526963769429) (lf 3424537)) (node (lf 3959644179) (lf 869298094524989600) (lf 139103053717661) (lf 3195211)) (node (lf 123708011454621) (lf 120410416455883) (lf 1630362445917470794) (lf 3391869))) (node (node (node (lf 1155085) (lf 123156980039726) (lf 1155085) (lf 1155085)) (lf 62126769446953) (lf 1728595) (lf 8121131113)) (node (node (lf 5838659603) (lf 16913031292) (lf 5838659603) (lf 5838659603)) (lf 136352328261814) (lf 1558296054712647754) (lf 3260709)) (node (lf 981886983818403978) (lf 696387) (lf 1585320401054597152) (lf 3359067)) (node (lf 1368103) (lf 5436448843) (lf 13429788191944845590604) (lf 119856431841296))) (node (node (node (lf 385035) (lf 128655075131446) (lf 385035) (lf 385035)) (lf 63225878470707) (lf 7852433491) (lf 2072701)) (node (node (lf 84628054252200188107194376) (lf 16643981398) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103366643826842) (lf 999920078253867162) (lf 3309875)) (node (lf 8117288054694580748428) (lf 13893181639) (lf 1859683) (lf 3342691)) (node (lf 7046897705) (lf 14832738445) (lf 1958123) (lf 113259898847256))))) (node (node (node (node (node (lf 1138823) (lf 128653061865496) (lf 1138823) (lf 1138823)) (lf 58827026554891) (lf 1504246261309063238) (lf 16040714415)) (node (node (lf 1187857) (lf 105565599039546) (lf 1187857) (lf 1187857)) (lf 133603213598867) (lf 6241820693) (lf 1711436585126035516)) (node (node (lf 88520954929289) (lf 131956025983066) (lf 88520954929289) (lf 88520954929289)) (lf 35738222026781) (lf 53332555817045) (lf 3522871)) (node (lf 221207) (lf 1646665) (lf 860261) (lf 3359083))) (node (node (node (lf 13356032135) (lf 10469810204) (lf 13356032135) (lf 13356032135)) (lf 1450155) (lf 53331750412305) (lf 7718199347)) (node (node (lf 3422773267) (lf 12885606464) (lf 3422773267) (lf 3422773267)) (lf 3691405351) (lf 5839151175) (lf 3326211)) (node (node (lf 7969822186296669536392) (lf 133056611369066) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12953559197) (lf 123709890977949) (lf 3547567)) (node (lf 53328528777233) (lf 15638012041) (lf 1908841) (lf 3309941))) (node (node (node (lf 614411) (lf 16241279011) (lf 614411) (lf 614411)) (lf 1071953480082866342) (lf 132505178595473) (lf 136355885498580)) (node (node (lf 117108525703317) (lf 15033983072) (lf 117108525703317) (lf 117108525703317)) (lf 35737953542169) (lf 103972048106303450790821912) (lf 3490077)) (node (lf 85232590957988797898440714) (lf 1597507) (lf 9298167940976811278492) (lf 3408207)) (node (lf 864779649611399312) (lf 129206375243915) (lf 130307900334283) (lf 3383707))) (node (node (node (lf 10537246859) (lf 136351119769646) (lf 10537246859) (lf 10537246859)) (lf 106114751783057) (lf 50033618214931) (lf 8120901689)) (node (node (lf 100615582834835) (lf 128656685744206) (lf 100615582834835) (lf 100615582834835)) (lf 33539064422427) (lf 122610379350227) (lf 3309863)) (node (lf 85837127537679366701088780) (lf 1646787) (lf 123710025179345) (lf 3244381)) (node (lf 12282355879) (lf 5436448781) (lf 16980484331) (lf 133050571571216)))) (node (node (node (node (lf 1597579) (lf 138548666662936) (lf 1597579) (lf 1597579)) (lf 10994736881380117200906) (lf 8781650092566125297862) (lf 1657386792527921200)) (node (node (lf 97317584773257) (lf 12482953274) (lf 97317584773257) (lf 97317584773257)) (lf 3825639475) (lf 16443416787) (lf 139104597409980)) (node (node (lf 119307280507017) (lf 15033213024) (lf 119307280507017) (lf 119307280507017)) (lf 68723570860061) (lf 68725718605909) (lf 3473723)) (node (lf 2214830097) (lf 7047094345) (lf 15638225095) (lf 3539307))) (node (node (node (lf 84122371432583) (lf 136349911810076) (lf 84122371432583) (lf 84122371432583)) (lf 1548465) (lf 62128917192777) (lf 133605898215603)) (node (node (lf 10403094675) (lf 128655746220096) (lf 10403094675) (lf 10403094675)) (lf 101717107957911) (lf 53332287348821) (lf 3514795)) (node (node (lf 1946378259) (lf 136355548954736) (lf 1946378259) (lf 1946378259)) (lf 1581121) (lf 121510733389981) (lf 3260741)) (node (lf 53330676293657) (lf 58829979623499) (lf 16712081641) (lf 3277175))) (node (node (node (lf 10403029131) (lf 102266258800686) (lf 10403029131) (lf 10403029131)) (lf 1450033) (lf 132506252353737) (lf 991319)) (node (node (lf 1677910035) (lf 16107044931) (lf 1677910035) (lf 1677910035)) (lf 66524816023577) (lf 136904298930377) (lf 3440927)) (node (lf 120407060603019) (lf 811075) (lf 14967070927) (lf 3162451)) (node (lf 1008911880453030032) (lf 129207314768011) (lf 1071986469458493610) (lf 95667175669776))) (node (node (node (lf 13758505101) (lf 12214362166) (lf 13758505101) (lf 13758505101)) (lf 16174817457) (lf 133604958691475) (lf 136905641107641)) (node (node (lf 100065759912070) (lf 138552290541646) (lf 100065759912070) (lf 100065759912070)) (lf 1414162721943142426) (lf 121510733439131) (lf 3326251)) (node (lf 121506840682651) (lf 1745097) (lf 123709890961569) (lf 3473761)) (node (lf 3288670247) (lf 14832738507) (lf 16175177933) (lf 10200834072)))) (node (node (node (node (lf 73735) (lf 102265050841116) (lf 73735) (lf 73735)) (lf 12550758539) (lf 1071978771065200838) (lf 1085498367919587536)) (node (node (lf 936845490254913676) (lf 128655343566906) (lf 936845490254913676) (lf 936845490254913676)) (lf 7852204085) (lf 14564368533) (lf 1958111)) (node (node (lf 119307280490633) (lf 136354475212896) (lf 119307280490633) (lf 119307280490633)) (lf 11658900734477227950108) (lf 53332555767837) (lf 3309885)) (node (lf 4362346521) (lf 14564270279) (lf 16040878279) (lf 3285391))) (node (node (node (lf 109960827576454) (lf 12482723875) (lf 109960827576454) (lf 109960827576454)) (lf 1941693) (lf 123709085573325) (lf 133605831098546)) (node (node (lf 12013723795) (lf 138551351017536) (lf 12013723795) (lf 12013723795)) (lf 101167352135830) (lf 53332287348761) (lf 3277077)) (node (node (lf 32437539397651) (lf 138555109113976) (lf 32437539397651) (lf 32437539397651)) (lf 1441187618913386528) (lf 139103322218701) (lf 3293511)) (node (lf 123705863938201) (lf 99739700883462732043010058) (lf 136355549880520) (lf 3187075))) (node (node (node (lf 13624369291) (lf 113261375242286) (lf 13624369291) (lf 13624369291)) (lf 62126769446959) (lf 8265082710607389065360) (lf 712759)) (node (node (lf 5838675991) (lf 16643981379) (lf 5838675991) (lf 5838675991)) (lf 136901614297241) (lf 1008925627771322520) (lf 3178789)) (node (lf 837755303000948874) (lf 1859779) (lf 1585320401323098192) (lf 3539287)) (node (lf 811043) (lf 8634058123378647646346) (lf 68727060930667) (lf 13087408144))) (node (node (node (lf 385041) (lf 119858981978166) (lf 385041) (lf 385041)) (lf 1466419) (lf 1744981) (lf 136905573990584)) (node (node (lf 48932092846103) (lf 15704342614) (lf 48932092846103) (lf 48932092846103)) (lf 102816351084699) (lf 120410684874907) (lf 3506479)) (node (lf 121508719763613) (lf 47834058006599) (lf 1013431976714698912) (lf 3162467)) (node (lf 3825606697) (lf 15906513101) (lf 1974511) (lf 105563317338136)))) (node (node (node (node (lf 10134560903) (lf 113260167282716) (lf 10134560903) (lf 10134560903)) (lf 129205167055019) (lf 62127843434573) (lf 1990771)) (node (node (lf 1543675923) (lf 138550948364346) (lf 1543675923) (lf 1543675923)) (lf 1499191) (lf 9003002018649834406036) (lf 3195139)) (node (node (lf 119309428007049) (lf 16241279077) (lf 119309428007049) (lf 119309428007049)) (lf 139101174472891) (lf 105181121531399715324264476) (lf 3440961)) (node (lf 6510092321) (lf 15638077641) (lf 130857454813350) (lf 3482023))) (node (node (node (lf 106507) (lf 14630469667) (lf 106507) (lf 106507)) (lf 3288719403) (lf 132505178595529) (lf 136905641320661)) (node (node (lf 14161436819) (lf 1597526) (lf 14161436819) (lf 14161436819)) (lf 35737953558581) (lf 53332287332377) (lf 3522841)) (node (lf 6107127827) (lf 106115490054320) (lf 139103053652125) (lf 3244363)) (node (lf 106113677861009) (lf 129206509478091) (lf 1630362445917470762) (lf 3416479))) (node (node (node (lf 42333143965709) (lf 11677769774) (lf 42333143965709) (lf 42333143965709)) (lf 62126769446929) (lf 50033618231379) (lf 8121131097)) (node (node (lf 3691175943) (lf 13825130574) (lf 3691175943) (lf 3691175943)) (lf 136351858475160) (lf 12765561280206010400794) (lf 3309861)) (node (lf 981886983751221386) (lf 630857) (lf 12986944727638820388896) (lf 3391835)) (node (lf 30239724216359) (lf 6241755211) (lf 139104396091627) (lf 123154966773776))) (node (node (node (lf 647179) (lf 131953610063926) (lf 647179) (lf 647179)) (lf 92487031301390908245950482) (lf 5704933397) (lf 68726792364093)) (node (node (lf 88520954929301) (lf 16912449622) (lf 88520954929301) (lf 88520954929301)) (lf 103366643761306) (lf 999920078253801626) (lf 3326259)) (node (lf 8117414157133615939732) (lf 113812943986823) (lf 13060808269526108487714) (lf 3178857)) (node (lf 7046766601) (lf 15906480269) (lf 16040943823) (lf 10201251864))))) (node (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 58827831861259) (lf 114912858300615) (lf 1974385)) (node (node (lf 3288604689) (lf 12482797626) (lf 3288604689) (lf 3288604689)) (lf 102266796662930) (lf 7852433429) (lf 139104664527069)) (node (node (lf 101715631349911) (lf 133055537627226) (lf 101715631349911) (lf 101715631349911)) (lf 68723839311931) (lf 53332555817037) (lf 3211577)) (node (lf 157232310468630) (lf 5973286983) (lf 893029) (lf 3391851))) (node (node (node (lf 891803995751907463) (lf 128653330300956) (lf 891803995751907463) (lf 891803995751907463)) (lf 1548459) (lf 62127843434513) (lf 134706483716307)) (node (node (lf 5570256915) (lf 119859653066816) (lf 5570256915) (lf 5570256915)) (lf 3691405335) (lf 5839151127) (lf 3350935)) (node (node (lf 7969822190145161576584) (lf 136355146301546) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16980123837) (lf 139103053766869) (lf 3178821)) (node (lf 53330676293661) (lf 8560262142083443769480) (lf 66528037642281) (lf 3342709))) (node (node (node (lf 2885902347) (lf 16643981347) (lf 2885902347) (lf 2885902347)) (lf 130853696299178) (lf 132506252353741) (lf 138554908754132)) (node (node (lf 116558434312338) (lf 1597541) (lf 116558434312338) (lf 116558434312338)) (lf 66524816023605) (lf 136904298930389) (lf 3522845)) (node (lf 102814874558611) (lf 581699) (lf 9298154428528259072156) (lf 3457359)) (node (lf 1008894837687255184) (lf 129207314800843) (lf 130307900137643) (lf 83572547584016))) (node (node (node (lf 13758472331) (lf 138550143057966) (lf 13758472331) (lf 13758472331)) (lf 132504104607919) (lf 63228026183699) (lf 66527500640313)) (node (node (lf 100615582834823) (lf 131955220676686) (lf 100615582834823) (lf 100615582834823)) (lf 1414163272303001642) (lf 122610379350219) (lf 3162411)) (node (lf 85837127663781805736280084) (lf 1679555) (lf 123710025179297) (lf 3318163)) (node (lf 11745419399) (lf 7315628109) (lf 15906726093) (lf 136349106503696)))) (node (node (node (node (lf 1597587) (lf 10469269532) (lf 1597587) (lf 1597587)) (lf 12550791339) (lf 999913480378728646) (lf 1657386792527724592)) (node (node (lf 792721505079361672) (lf 119859250413626) (lf 792721505079361672) (lf 792721505079361672)) (lf 7852171315) (lf 14295916693) (lf 139104597278908)) (node (node (lf 101715631349909) (lf 128657893703776) (lf 101715631349909) (lf 101715631349909)) (lf 35738221977629) (lf 68725718605901) (lf 3506491)) (node (lf 4362346525) (lf 5436416009) (lf 15638225063) (lf 3244397))) (node (node (node (lf 110510650499207) (lf 138548935098396) (lf 110510650499207) (lf 110510650499207)) (lf 1450125) (lf 53331750363153) (lf 134156727894226)) (node (node (lf 12013707411) (lf 131954281152576) (lf 12013707411) (lf 12013707411)) (lf 101717107859607) (lf 48934106603545) (lf 3547567)) (node (node (lf 1946378251) (lf 138554572243056) (lf 1946378251) (lf 1946378251)) (lf 35738222010417) (lf 139103053766813) (lf 3293509)) (node (lf 53330676293649) (lf 58829979639883) (lf 16175145161) (lf 3309943))) (node (node (node (lf 11476770955) (lf 105564793733166) (lf 11476770955) (lf 11476770955)) (lf 35737416622121) (lf 123709085524113) (lf 991287)) (node (node (lf 47830433718291) (lf 16107724912) (lf 47830433718291) (lf 47830433718291)) (lf 94300641405253634983526424) (lf 123709622395033) (lf 3473695)) (node (lf 120409073885339) (lf 1630403) (lf 123160269373646) (lf 3277139)) (node (lf 319523) (lf 8634058124478226456770) (lf 1062978719843958954) (lf 100065222246416))) (node (node (node (lf 13758603405) (lf 13087719478) (lf 13758603405) (lf 13758603405)) (lf 16174686353) (lf 133605361344659) (lf 136904835801273)) (node (node (lf 100065692762246) (lf 14630469718) (lf 100065692762246) (lf 100065692762246)) (lf 103916399648939) (lf 122610245066955) (lf 3359023)) (node (lf 86322065875085) (lf 1745101) (lf 123709622460577) (lf 3490145)) (node (lf 3825541159) (lf 15906480331) (lf 16980484301) (lf 95667712540696)))) (node (node (node (node (lf 188423) (lf 105563585773596) (lf 188423) (lf 188423)) (lf 15772115115) (lf 1071978770998051014) (lf 1085498367919587504)) (node (node (lf 936845490254913672) (lf 131953878499386) (lf 936845490254913672) (lf 936845490254913672)) (lf 4094074901) (lf 16443482325) (lf 1949918)) (node (node (lf 119309428007061) (lf 138553498501216) (lf 119309428007061) (lf 119309428007061)) (lf 11658900736126696718364) (lf 68725987057741) (lf 3350935)) (node (lf 6509830169) (lf 15638012103) (lf 16040878247) (lf 3375473))) (node (node (node (lf 109961364447366) (lf 12885426211) (lf 109961364447366) (lf 109961364447366)) (lf 1941645) (lf 132505178595533) (lf 2007157)) (node (node (lf 14161207443) (lf 13825065027) (lf 14161207443) (lf 14161207443)) (lf 101167352037526) (lf 48934106505241) (lf 3211543)) (node (lf 32437539397643) (lf 1441187618644951072) (lf 123709890863261) (lf 3342663)) (node (lf 106113677893777) (lf 99740291179273090748661770) (lf 1925227) (lf 3219847))) (node (node (node (lf 13624500363) (lf 11677646894) (lf 13624500363) (lf 13624500363)) (lf 62125695688721) (lf 8855378520966094717072) (lf 1684412238985347126)) (node (node (lf 47830433718279) (lf 16644595832) (lf 47830433718279) (lf 47830433718279)) (lf 136902151184537) (lf 1794139) (lf 3195173)) (node (lf 981870491076804746) (lf 598083) (lf 1585320401323098144) (lf 3211609)) (node (lf 434217) (lf 8634058124478159274122) (lf 62129722712141) (lf 113259361976336))) (node (node (node (lf 647185) (lf 123157516910646) (lf 647185) (lf 647185)) (lf 32439284441139) (lf 5973385299) (lf 1121530463204868280)) (node (node (lf 84628054252200188107210772) (lf 16107044950) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 846779546229620890) (lf 999920078253867210) (lf 3522863)) (node (lf 121506572181645) (lf 47834057990151) (lf 1013431976446263456) (lf 3195235)) (node (lf 3288670217) (lf 14027432077) (lf 16175194319) (lf 10201096216)))) (node (node (node (node (lf 11208302727) (lf 10469687324) (lf 11208302727) (lf 11208302727)) (lf 129204361715851) (lf 53331750412361) (lf 7852679267)) (node (node (lf 1812111379) (lf 12885450816) (lf 1812111379) (lf 1812111379)) (lf 3825655859) (lf 5973401683) (lf 3227907)) (node (node (lf 6789122479188201341064) (lf 16643981413) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685107357) (lf 123709890978005) (lf 3473729)) (node (lf 35736342732825) (lf 14027399305) (lf 127558517047462) (lf 3506545))) (node (node (node (lf 2885787659) (lf 15033172003) (lf 2885787659) (lf 2885787659)) (lf 1360113478899417126) (lf 114912858284177) (lf 139104664576213)) (node (node (lf 46731190542357) (lf 14630469699) (lf 46731190542357) (lf 46731190542357)) (lf 35737953558569) (lf 66526963769417) (lf 3244315)) (node (lf 3959644171) (lf 106115490054304) (lf 9298167940976811344076) (lf 3293515)) (node (lf 123705863905425) (lf 113813212455051) (lf 1630362445917274154) (lf 3473789))) (node (node (node (lf 1207006482650996746) (lf 128654538260526) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 12953460911) (lf 47834460741651) (lf 8121131065)) (node (node (lf 5838659591) (lf 119860592590926) (lf 5838659591) (lf 5838659591)) (lf 136352328261784) (lf 1558296054712647706) (lf 3326245)) (node (lf 1286173) (lf 696393) (lf 123710025212121) (lf 3473755)) (node (lf 30239724199943) (lf 7315497035) (lf 132507057873101) (lf 9664503824))) (node (node (node (lf 385031) (lf 133053121708086) (lf 385031) (lf 385031)) (lf 102816619585683) (lf 7852466261) (lf 1711436585663037532)) (node (node (lf 84122774184073) (lf 123159932829786) (lf 84122774184073) (lf 84122774184073)) (lf 102816283967642) (lf 990912328639266970) (lf 3359031)) (node (lf 8117414157133615939724) (lf 13490512007) (lf 16309379299) (lf 3211625)) (node (lf 1400875) (lf 8707854109071898132620) (lf 16040943791) (lf 119856968712216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213a49bc5870bb5 0x1f4a49cc25704ba 0x24e649c87cd04aa 0xdc249dc4230809) (w 0x1064209493d8736 0x105c1c98412927f 0x1b263e286c89283 0x25160c389438e32)) (q (w 0xcd24a3c7c50e31 0x61a4a4c1871286 0x226c0ce894b8286 0x1abc391494d9212) (w 0xcdc35687208e47 0x4ac17d494f8da2 0x254e0a1889092a3 0x1bba4aac57f0b35))) (q (q (w 0x6742ad49578f8a 0x256e364876892b3 0x1b724aec7c50e11 0xd8c0ec872f0ece) (w 0x1bbe4a386ee92bf 0x10524b0c3eb1279 0x1f143cb496387d6 0x10e421f837092cb)) (q (w 0x1b4e35786d292cf 0x176c39587ab0f1d 0x87412545db86c6 0x25ae0ff82fc92d3) (w 0x25b607381e3056d 0xad24b7c255066d 0x32c15a497181ca 0x2194326885692e7)))) (q (q (q (w 0x193432a888092eb 0x23ec327887292ef 0x6643ee497992ee 0x199c308497b833a) (w 0x1da43cb83370ab6 0xa1400846678e32 0x1b543da86f892fb 0xcc237cc1d904fa)) (q (w 0x169c306497f860e 0x98c30b45a784a2 0x260e13182469303 0xc044a849858426) (w 0x89c115868c930f 0x262e4ae87189313 0x674183833305ce 0x263e2ee8614931b))) (q (q (w 0x15cc2ba848912c1 0x26462a484fd09f6 0x18ca4c9c1e50b39 0xc6c44e49958c76) (w 0x133c2bb4997916a 0x1ad43ca872c9333 0xc8c44246b586c6 0x1daa4cbc9970652)) (q (w 0x15da4cdc7bb0f7a 0x22f4008499d89a2 0x268635887b8933f 0x1c844d1c7710edd) (w 0x1d1a4d3c559134b 0x11342bb47478f3a 0x1d263b887489353 0x1562354c6a90e05))))) (q (q (q (q (w 0x1ef438d470392b6 0x53400849ab8f76 0x1f143ad49ad8292 0x1c3a4d8c769135f) (w 0x1ef438549b38d5a 0x1d824dbc6cb136b 0x26b444749b39366 0x230400849ad9112)) (q (w 0x53c0a3814b1373 0x26bc3dc49ad935a 0x26f646d80109377 0x424dfc8a10021) (w 0x222400849c1918a 0x271611683429387 0x10ec1b849c7867e 0x15cc2bb85350a62))) (q (q (w 0x14d421a85749393 0x272426784c906e2 0x14c41b849c98a96 0x8c41a049cb8a6a) (w 0x273e19389cd8d22 0xcd24e8c1e50485 0x1aac37949d3934a 0x56c00581588de7)) (q (w 0x56e21a837082b3 0x556006800f02a9 0x27561a8835309ed 0xba237fc7c50dfd) (w 0x1ecc3a949d784ea 0x1d463e287508ea7 0x276647e864d1269 0x21aa4edc0b301dd)))) (q (q (q (w 0x277e45289dd8caa 0x1bda4f0c86f0021 0x84412346f78d5e 0x279612f834093c7) (w 0xb0c47d49e7864e 0x220a4f4c8a510e6 0x79415c49eb8caa 0x27be295837093db)) (q (w 0x1eea4f8c7510ed1 0x1ab436847bb8f7a 0x1c1c3db86d68da3 0x193448a49f383b2) (w 0x1dbc2ac49f591e2 0x1c9c1b146ad8d5a 0x2234326889a93ef 0x27ee268897893f3))) (q (q (w 0x1a9e0ec86a70dbd 0x92a36fc21b0495 0x27f610782f90556 0x13444ffc63b0ce9) (w 0xcf411282f89403 0x14c17c4a038632 0x86c4e04a0585f6 0x19444584a0790b6)) (q (w 0x1a5a505c8a51413 0x26d43804a0d8c0a 0x283e31d86308e03 0x172a4d0c9a10e85) (w 0x152c34b4a118afe 0x28560f282489427 0x1da450bc7c50e85 0x286e3de875c9433)))))) (q (q (q (q (q (w 0x19c250ec5ad125d 0x16b447b4a1f8c76 0x104c1f685749443 0x289613683409447) (w 0x13da513c1c1138d 0x180c2d04a298792 0x7941254a2b83ca 0xc1c182882e945b)) (q (w 0x20ac1828898945f 0x204418988669463 0xd3c1aa85a29467 0x27ce4f982ce946b) (w 0x1a5436f4a37923e 0x28e642980108dbf 0x2b424c81710191 0x28ee45c801082e3))) (q (q (w 0x23fa51ec52d02f5 0x91a51fc8230266 0x17b430a4a418436 0x39413f82b49487) (w 0xe6c1d0861a948b 0x2926355879a948f 0x3402a85cd0b01 0x215c25988649497)) (q (w 0x245c28888fe949b 0x8d42e64a4f9046 0xdbc22c4a51844e 0x1f143c24a5386da) (w 0xc3410182ea94ab 0x2966129833694af 0x1e1252dc24d0491 0x16f43068a5d92ca)))) (q (q (q (w 0xccc4a3878494bf 0x29864d583328f0b 0x91a531ca550f71 0x262c1744a65841e) (w 0x1a62534c33314cf 0xc36a8a6b8f6a 0x8161028a6d83b2 0xa537c4950191)) (q (w 0x1e6234cc69b0d32 0x18dc340469b8f76 0x29ce00f824894e3 0x219253ac98b05d5) (w 0xdc253bc89b0406 0x1abc3884a79887a 0x1c464ae87b88d5f 0x174253dc51b0cfd))) (q (q (w 0x172a53ec05300aa 0x25943a14a7f8bba 0x1e6c355871e8e87 0x1e6e29389ee8d57) (w 0x1e224b2c0750fb9 0x2a0638689ef8f3a 0x89c541c22d048d 0x2a1e10185be950b)) (q (w 0x11ca3c3c7bd0f0d 0x174c3484a89891a 0x2a3624b86909517 0x2a3e1a883530a01) (w 0x1d3639387b50e99 0x1c9c39cc7b50e71 0x15c2548c363076a 0xc743474a938882))))) (q (q (q (q (w 0x218412987e2952b 0x17543424a979272 0x2a6e2d286709533 0x183a54ec37b0829) (w 0x14841b84a9f8baa 0x2a8e18688169543 0xdc2552c49106e1 0x18141254aa78926)) (q (w 0x2aae2fb86969553 0x2212556c4cd06e1 0x122c1b84aaf8406 0x2ace32386709563) (w 0x104a550c51f1541 0x18dc3384ab580aa 0x7ac2ce4ab78b4a 0x56e21d815a9573))) (q (q (w 0x1ac635887b90d09 0xd8c0018a6b0e4d 0x9dc13c8a6c94d7 0x2af616e833e9577) (w 0xae255fc44d06e1 0xfcc2b94ac18502 0x16943394ac38aee 0x2b1e14082fe958b)) (q (w 0x23d2564c31905f9 0xe6c2b94acb8bf6 0x124c3454acd8aea 0x23bc09c881e959f) (w 0x2b4e1ca838295a3 0x15124e9c9d30aad 0x156a2a1c54306de 0x1dc43cf45458862)))) (q (q (q (w 0x2b5e24b862e95ab 0x103256cc46b09f6 0x1f3a56dc5fd078e 0x24a56ec84b00ea) (w 0x28421fdc3f307f6 0x256c2ab4a118bf6 0x13ea570c18715bf 0x61a571c50107da)) (q (w 0xa0431a4ae581aa 0x2ba63de86ca95cf 0x2bae0e184490ae9 0xeae1d583b114d5) (w 0xec61ce83930b41 0x2b944dbc9b705d5 0x8d43454aed8262 0x13dc02a83d295df))) (q (q (w 0xc4c1994af189f6 0x15cc0dc845695e7 0x2bd61b7836d0ae2 0x1ac626d86b10eb5) (w 0x186a57bc5d50b75 0x2bee34a8af98b5a 0xcfa57ec4a30aad 0x2ba43ae4aff8366)) (q (w 0x50c270894b0ebb 0x119422e8a6a95d3 0x133c264837088cb 0x2ab62638aac9603) (w 0x138255fc447157d 0x1852581c3af0266 0x1d7a582c61b0462 0x423c4c7890f3a))))))) (q (q (q (q (q (q (w 0xdc2108c1e70422 0x1e7652386170bda 0x61a583c95b0ab5 0x14242704b098262) (w 0x2c361d484129617 0x2c3e26f89b10aad 0x1d02588c939066d 0xc1db86a50e2e)) (q (w 0x1dbe56a876e9627 0x192256ac2810c61 0xaac33c8b158bca 0x1674317863503d6) (w 0x2b4c1b6839708e2 0x15fc34a85cb0706 0x2c5e2f085b495a7 0x19d458b4b198c7a))) (q (q (w 0x18bc31884890556 0x11c258bc3711632 0x2c543174b1b90a6 0x2c5c1b685b11636) (w 0x214c2cd85a303d6 0xf14569857f0d2a 0x17442e583cb079a 0x2c2bf869510a6)) (q (w 0x156c50c840495a7 0x2c5603b87cc9433 0x182a583cb07030d 0x8645694b178846) (w 0x2c7620f855a9637 0x1a5458fc22b0ba1 0x193c4254b218afe 0x18f443280110506)))) (q (q (q (w 0x214c2e2862f0c6a 0x20422e2cb1b1642 0xc6c57f4b1b8646 0x1cc639883629643) (w 0x1672591c32915fd 0x2c642cd8b25804a 0x1a542e2857f0c5e 0x2c662fe86968b8b)) (q (w 0xccc593c9ab0d09 0x2134594c307035a 0x2cb60df85769657 0x2bca597c95b030d) (w 0x1c12598c7730e46 0x106430547058e4a 0x2cd616a86749667 0x2cde305876f0aa9))) (q (q (w 0x213259cc1c1067d 0xc041868b3b85f2 0x2cfe0c48574967b 0x17162fd85c50d2d) (w 0x1f325a0c4ab0cf1 0x21c0c4824d012a 0x2d0e2f38370810f 0x15622e2c8530b8a)) (q (w 0xc1c59d4b459362 0xb543f74b3b8602 0x2d260708186968f 0x1c9a5a5c1bf0fdd) (w 0x1c9e1b187750f6a 0x6240ce8341109d 0x2d3e05b82b4969b 0x2d0a5a8c5fb0d2d))))) (q (q (q (q (w 0x1fba5a9c675091a 0xb54140884f1656 0x2d4c31882bb05a6 0x212c5a18489091a) (w 0x214c28488570caa 0x2cae2bf85c50ba6 0x1714429846b1685 0x2bbe577868e96ab)) (q (w 0x178c31d83710916 0xf4400283828bc7 0x8ac15585d10b46 0x12242468b530c62) (w 0x19544258b4306de 0x17ec2bf854b10ae 0x2d0e42985c516aa 0x195425a8b471095))) (q (q (w 0x2d0c595885a968f 0x2d5442c85e310ce 0x17162e2885316a2 0x19fa2f1c72b06c5) (w 0xe0a395c60b0d36 0x2cae2cd859d004a 0x166a5a1c3810b45 0x17144ba4b538b6a)) (q (w 0x2d562d686708b8b 0x1a2a5abc3cb0825 0x1da42ac4b598c76 0x7fc1d485cc96b7) (w 0x2d7e0a182ec96bb 0x2d861e0852109ed 0x1f325b1c6370d05 0x112458a4b658372)))) (q (q (q (w 0x19cc16a84d496cf 0x2dae0a184e096d3 0x10642138b650af1 0x1cbe397836296cb) (w 0x104a5b6c6490c5d 0xdc42f983bd086e 0x4cc58d884c96df 0x1d341b14b1b8286)) (q (w 0x213c13887cc8e9b 0x19d25b8c19d0336 0x1dc43b04b738996 0xccc4a3875a8ec3) (w 0x149e293868a8eb7 0xf424a3cb310aad 0x2cc62e585c900ae 0x18fc5bac5310d15))) (q (q (w 0x1424345886696ef 0x272c3454b798a06 0x2df62da8b2a96f7 0x4414185b51571) (w 0x18f45a98b7d0702 0x2ae602b86350c5e 0x214c1e885490d2d 0x152c5494b7d80ae)) (q (w 0x125c55c8b7d1527 0x18bc429836f0926 0x16b45a58a969573 0x1c64365833515ca) (w 0x1c2438587c50f7a 0x213c0a1830705da 0x85c0c4833d109a 0x19a43358579044a)))))) (q (q (q (q (q (w 0x219c5b688571656 0xef41f588590d22 0x2ae41b883c107da 0x18bc13a81ff10a6) (w 0x18d42fd85c9044e 0x1c262e28a110afe 0x18bc385c63d12e9 0x1a0a55cc57f0f8b)) (q (w 0x213c18382e70e22 0x89410b833d109a 0x9d431b81ff0cd6 0x4414181ea9697) (w 0x2d2c2cd859d004a 0x1a444338b6d0a12 0x18d402b82270c5e 0xfb4384885b1422))) (q (q (w 0x2ae41b883c110b2 0x17142bf85c910a6 0x16b430a47098bf6 0x213c0e187cc9573) (w 0xad401082b29697 0x2dfe169867496fb 0x11c25c0c0af0191 0xd3c1c1447186a6)) (q (w 0xf461a883d08707 0xf52239c35308e5 0xd441e943d586a2 0xf3e1a883ce87a7) (w 0x25821ebc35107ad 0xcb454b496186a2 0x2a261a98a88952f 0xee2105c1d10415)))) (q (q (q (w 0xd241db43b98692 0xed61a483b4876f 0x16aa106c1d10419 0x162431c45ab8b0a) (w 0x9f60e9827c8c73 0x822234c34b08d1 0x73c0f0420983a2 0xde61a3837883c3)) (q (w 0x29020eac1d50af9 0x1534514457d8c0a 0x29062fc89849453 0x28da0e9c1d30df1) (w 0x14cc57a46f9908e 0x2bd61a48b12946f 0xeaa102c1d10409 0xd2c23243ab8692))) (q (q (w 0x1a8e351800288cb 0xa352c6a50005 0x1a7c001469d8d3a 0xe35080028d3f) (w 0x762350c6d503b1 0x1b640ec46d58dae 0x1b6636d81d88daf 0xd8a0ecc6dd03b1)) (q (w 0x1cb41b146db8e52 0x1b763d6865686c7 0x195a394c7a90cad 0x1ec432b472d8f5e) (w 0x1b0e3de86c28caf 0x1b1235dc7b30d75 0x1c9435e46c58ee2 0x1b1e39286c68d7b))))) (q (q (q (q (w 0x1b82392c7b50ee9 0x1ed437346e18f6a 0x1dc63db87768dcf 0x1a7239dc7b70e75) (w 0x1edc36a469d8f6e 0x1b6e3db86da8dab 0x1b5a34fc7ab0d3d 0x1eac2f146d78f56)) (q (w 0xe3ca80028bc7 0xd8a36cc7950db1 0x1d9c39a43638f2a 0x1cfe3b3873e8e6b) (w 0x1a8a3acc7670eb1 0x1d9c39746a38ece 0x1bb638b86ec8e5f 0x1a9237ec7170df9))) (q (q (w 0xd340ea46a58e2e 0xd5400841d58b06 0x1c5e1a280108b07 0x423b3c8c70021) (w 0x233c008477591a6 0x1e5640d80108eef 0x423d4c8d70021 0x1f5400847ab9196)) (q (w 0x1ebe0298a4a8f5b 0x11c23d8c18b15d9 0x89c34847b3817a 0x7ac15a866b0c92) (w 0x2f41c186310b46 0xfb42388007016e 0x152459583d106de 0x172402b8b510a96)))) (q (q (q (w 0x1c242bf8a110bf6 0xba23dac8530b8a 0xab414347b7936a 0x1f5638886808f7b) (w 0xcca463c5030ae9 0x1dc42a4a4b860a 0xbea589c7cd15db 0x2e1617f8b83844e)) (q (w 0x1aac3074b878176 0x1d745724b89866a 0x2e2e3f781331606 0x2e3613e86a30df5) (w 0x2c4a5c7c1db056d 0x204427e81b90776 0x3545728b090256 0x104a589c1890a42))) (q (q (w 0x1edc3654b918776 0x2b5e2458ad68f6f 0x2e4e318848d0c69 0x140c29b8b031021) (w 0x152442c854b10aa 0x2e5e1388b14972b 0x25d4338858b0d2d 0x2e6e30086969733)) (q (w 0x17d434b4b9d90aa 0x2b5a5d0c861173f 0x2e8e24884971732 0x2e645d2caad12e9) (w 0x214c1b8870b10a6 0x214c1b887c50e17 0x2e6611a868e8f8b 0x14443584b7596ea)))))))) (q (q (q (q (q (q (q (w 0x219c4278a2f0baa 0x2dd4169884d1022 0x19d41408861146e 0x19544ba884b16aa) (w 0x215c42f8855075e 0x1c2c5c98b9b1746 0x11ac244848d10b2 0x214c1b887c508b6)) (q (w 0x298c57b448d8f6a 0x1c2e51983348d63 0x4e434289bb09c1 0x2d523e2c30d0a22) (w 0xdd45354a378c7a 0xc941a0437786ee 0x2e8e51b897494c7 0x2e9e18386ab0669))) (q (q (w 0x15ec581878915ed 0x140c2998ad71022 0xaac2d14ba9875e 0xdcc2bd884b1726) (w 0x29542028af70caa 0x16943058797142e 0x25d431e86750ce2 0x217c43085d510ae)) (q (w 0x6fc2888b8a9757 0x15e43e688110312 0x2eac20c842716ca 0x214c1b888611752) (w 0x21541d788570d2a 0x12342a488590a96 0x2c0a246c7b510be 0x2e8c2464b658a22)))) (q (q (q (w 0x2dd2246c85306e2 0x123443389cb0c7e 0x214c5d2885306e2 0x2e2e524860e891b) (w 0x2d2a5d1c3ed0825 0x1ee434280770626 0x2b0c2ea8b03135e 0x2e8429b88110a06)) (q (w 0x2d2c5b385709697 0x29542bd85ba9697 0x217c5a5848c96cf 0x2e8c2b84b4b8f6a) (w 0xcd25d0c4350c02 0x2e8442a4b27964e 0x2cf25a5c48d1696 0x1a140ff884b0502))) (q (q (w 0x1ee442685bf0caa 0x1d7c4d787c513de 0x14dc5ca8811167b 0x21541d788570a06) (w 0x2cf45814b958a96 0x15e259ec3af0a22 0x1dc3e684490372 0x17545ca8b3d1022)) (q (w 0x152c42a8857091a 0x2e563da885f1696 0x2c145d0c5ad12e9 0x18525d2c4470d2a) (w 0x215c59e85d31742 0x2ea60dc8b149743 0x2d2c5ca8ba510c1 0x7a415b4b4b891a))))) (q (q (q (q (w 0x754352877a972b 0x20403e80cd174b 0x1b4c4f7818715ee 0x2c0c0c587630ebe) (w 0x2eae1d785110266 0x14dc22481b90ae9 0x2eac4088b15175b 0x21444ba84d10fde)) (q (w 0x217c430861d1062 0x2ebe32a884a9757 0x123234dc69b0d01 0x2e743da8b4b1756) (w 0x1e263c484e29757 0x2ec6180812b02fd 0x271c42b82d3175d 0x2eac5a589750ace))) (q (q (w 0x2ece1268334975f 0x1f34180806b012a 0x2b94095807705f6 0x2ed60ca87230da6) (w 0x15ec59586690c61 0xa045da878d15ee 0x2ed642a885710a6 0x2a414781f503a5)) (q (w 0x138c34083350666 0x286c3dd871905d2 0x252c36586c9136a 0x2ed44268143060e) (w 0x213c0ca86551096 0x13443f780d5175e 0xebc59e881112ea 0x15942b3885710aa)))) (q (q (q (w 0x17545d586950a96 0x123430e885d10c2 0x2a65a587b510be 0x116c3194b3d973e) (w 0x2bea5d7c2751757 0x152c42a8975172e 0x2a459e848d088e 0xcd45d88ae4972f)) (q (w 0x16ec3c687230da6 0x174c1fe857b032a 0x1854595824d0fde 0x25d42d68afb09a2) (w 0x2e844088b97109e 0x157c42b8855075e 0x111c59e854b0ace 0x214c5a580a90bea))) (q (q (w 0x2a63da885f091a 0x25d459ec5ef16b1 0x123405488670a6a 0x2d2e2f786908153) (w 0x2b925cbc2df0569 0x163c1594ba18266 0x2ed62d68b049763 0x186c2e9824d164d)) (q (w 0x28e2593c5ad0c2a 0x54c5dbc2b303d2 0xc743484bb98502 0x2bb43008b909777) (w 0xc1c0a7884c95db 0x2e4657983331022 0xaca5dec2d3138d 0x19e433a85910c56)))))) (q (q (q (q (q (w 0xb4c34b8bbd0ade 0xfac27b86551096 0x1f3457685490a42 0x15be290854915d6) (w 0x164609581a915c9 0x2b0c0c481b50e15 0x1b4c2c887ef09a2 0x175430787a10e46)) (q (w 0x1f3427e8861152e 0x106422483eb088e 0x219c290854910be 0x1a04241895e888f) (w 0x21341ba83070d0a 0x21743008bb910aa 0xb2434b883110a2 0x12a45c882bb058a))) (q (q (w 0x1b243dd87530e32 0x35457286cb0d9a 0x13f422d846f0256 0x18dc317459189ee) (w 0x28cc2bd86810e17 0x1e1c3dd81b915ee 0x2b9403b86cb0f9a 0x6242a48ae30256)) (q (w 0x2b1a571c8670baa 0x27da575c2811706 0x1a1434087250906 0x12a40ea8375060e) (w 0x1e1c3dd875315ee 0x217458986cb0d9a 0x17542a483d910a2 0x2bac4264aed81aa)))) (q (q (q (w 0x2b8c22d84f515da 0x16441d483bb10aa 0x21842ea86551096 0x219c1ec885f0c3a) (w 0x15c425585750312 0x1fbc5cf85490a42 0x213c223857109a2 0x2cf429085490ade)) (q (w 0x2164290897510ae 0x2a624687b50152 0x1a0a223c4c7146d 0x2684202448d8f76) (w 0x13d62ea83af0cfe 0x1486431865110ad 0x1d7426f456f8152 0x61c4a183328b23))) (q (q (w 0x182c3a184048f6b 0x26862e9860a8e87 0xd02571c27512e5 0x182a576c26d0632) (w 0x152c58c4b138baa 0x19042f2868a967b 0x2ee63208aee9707 0x13f25dfc12b030d)) (q (w 0x18425e0c3a90256 0x137a5e1c3370d56 0x2bfa5e2c1330a22 0x2b40634bc785a2) (w 0x2de25e4c18302fe 0x1a425e5c5031732 0x69c4e94bcd8656 0xfcc1168618979f))))) (q (q (q (q (w 0x17a42fa868b0d1a 0x1d363a6846897a3 0x2f4e29d853d06e1 0x2c6c4088bd58d22) (w 0x2f5e27088530266 0x116c2e483a909b5 0x2f66384857f0bf6 0x29aa567c491159d)) (q (w 0xcca5edc46108ce 0x175433f4bdd835a 0x2f8622d84de97bf 0x213a5f1c2710681) (w 0xe4c30a4be58652 0xe7430b4be7872e 0x17ec4aa4be98c32 0x2fae2bf8b6c92ab))) (q (q (w 0x10400d80a71749 0x6e27084db0b76 0x285c4d78a55080a 0x2e961d785550ed2) (w 0x18625f6c5af1609 0x25ac4264bef84de 0x2fc62bf85c892d7 0xfbc1e94bf38bf6)) (q (w 0xdc4235870897eb 0x6dc1a04bf790a6 0x2fee138834297f3 0xee620280450771) (w 0x263a5fec3f10121 0x1a9c3c1498f8be6 0x2fde1e08bf68f07 0x2ffe19989a50aad)))) (q (q (q (w 0x30062bf8b1f17e1 0xdfc2d14c038bf6 0x15fc1418a3903d2 0xe5c2ce4c058bf6) (w 0x53c17d4c078b46 0x2f3e1828bce9813 0x15fc5f883ed1661 0x1c0e381818697e3)) (q (w 0x302e1cd83a1131d 0x11ca606c14b05f9 0x15d2607c4fd0176 0x2f45c34c11957e) (w 0x2c562278b14970f 0xbf2609c2170ba1 0x17643054c15842e 0x15c4226856e982f))) (q (q (w 0x2fb62fa8bec889b 0x2a260cc2810565 0x2ac0644b15962a 0x61a60dc1270252) (w 0x1a9c3d345918b22 0x307e15d8332983b 0x3086296852906e1 0x19ca58fcb1f0b91)) (q (w 0x1a0c15d8c238c6e 0x1dac39187bb0666 0x2c9c20c85590ee6 0x1b5c374820a964f) (w 0x2c9e2d68b268dd3 0x1a12612c2d30679 0x146c18685591336 0x166c01281ea984f))))))) (q (q (q (q (q (q (w 0xa2c15c4c298b3a 0x30b62fa8bb49857 0xcda617c4ab0ce9 0x9bc22a4c318576) (w 0xdc2619c6170c2a 0x16c42cd4c358b66 0x144c2568554986f 0x166c1ca8b2a9873)) (q (w 0x30c63918c309877 0x30f626984cb06e1 0x65c61fc0d5160d 0x132c27f87ef0256) (w 0x2bfa620c4ab0912 0x311616b8c43864a 0x24f2623c2d70685 0x2aca49ec49107e6))) (q (q (w 0x13da624c36d0b66 0xb5c33c4c0f981e 0xcdc136884e9897 0x313615d8be9049a) (w 0x13ea627c3070665 0xc1c19a4c518292 0x31562d68c3a98a7 0x1a4262bc6a30dc9)) (q (w 0xa2262cc5e50642 0xbe462dc2fd0172 0xdb41ce8ab298bb 0x317e13f82b89567) (w 0x292433f8ab70c15 0x2ade3b587bb0eda 0x15ba5e6c5e51799 0x2e9c308456f86da)))) (q (q (q (w 0x2c46588884e974f 0x30ca356c4190d59 0x2adc2ac4c338bea 0x318e2c782b698c3) (w 0x242632c30713a5 0x19bc6314c678312 0x108c3b5855498c7 0x16b45ec88611436)) (q (w 0x12ac2848c698b8a 0xf045f94c6b8742 0x12241b88c6b10b2 0x214c1d087090b8a) (w 0x15fc2fd8c3a98d7 0x10046358c6d90a6 0x1562635c9750a42 0x29243b58611010e))) (q (q (w 0x1d7c50d83f107d6 0x17145ec84231662 0x16b42d888611806 0x1004429857f0bf6) (w 0x1694433850909ae 0x1a0a043c52112ea 0x85c17c4a6194c2 0xc1c4268c6f8502)) (q (w 0x1fbc0d68a610602 0xaec16982d5109e 0x15fc2fd8c2898e3 0x19c433c863718e2) (w 0x14844ba8509010e 0x300a043c86718d6 0x17425fbc5b117ee 0x13bc51c8c718432))))) (q (q (q (q (w 0x1a5c155863508de 0x11bc31a4c738cf2 0x16740f48c7298eb 0x1954425857f0bf6) (w 0x21c42c8bf710ae 0x216c4ba886718d6 0x2de463440878a42 0x31b425583a10b8a)) (q (w 0x2d625bcc63b0802 0x17ec2d885c517e2 0x135c5bc867110a6 0x2de631d885b0802) (w 0x214c2e2879b16b1 0xe541d0895497ef 0x31ae2d8867098d3 0x2de442c8bf718d2))) (q (q (w 0x25d429080870c76 0x108c2ea8b36810f 0x2fde2d6886096f3 0x1d6a636c5a516f2) (w 0x17545d2475b860e 0x2c9a5d2c5090846 0xe6c5f64c73860e 0x135c2a78b9e98ef)) (q (w 0x217c2558ba510c2 0x148442888310c3a 0x100442d808710ce 0xccc4d2855a974b) (w 0x24ec25284da934b 0x15543b48a17135e 0x21845e58c798846 0x31346194c7b8b5a)))) (q (q (q (w 0x17d45e885eb0e46 0x31e42ab88610ee6 0xb4c42781ad0802 0x31ec33982d50fde) (w 0x18ec42f83af0956 0x195442589750a42 0x216c0438ba510ae 0x14845d2863b1796)) (q (w 0x15625d2c85b12ea 0x10645824bd18ede 0x31e425087429867 0x16b443084230baa) (w 0x128628483af0b4a 0x2134270828112a1 0x1da41808307135e 0x12d40d6855714c2))) (q (q (w 0xb5416987ef109e 0x19c433c86370576 0x128428489750a42 0x219c42b86551096) (w 0x128642f83af12ea 0x26bc52489a117ad 0x254621187690eda 0x204419381a7109d)) (q (w 0x2d9c56b49a18656 0xfe430583710f2e 0x2684347868d0ba6 0x108c2d889510ab2) (w 0x19c42d283af10a6 0x2fdc4ba85210c76 0x128431d867110be 0x18ec5e589750a42)))))) (q (q (q (q (q (w 0x25d42908ba50942 0x16aa250c08710b6 0x1e8c3bf863906be 0xa641afc6d90daa) (w 0x183c33f868503f2 0x1db43b58a490f76 0x108c2ea8b790aaa 0x34c0c349518c3a)) (q (w 0x12ac32c89509343 0x21341408c0892a3 0x2c9c18083071466 0xb4c3f7884f035a) (w 0x219c290897505aa 0x2cec4e94b678bea 0x9b41128b71109e 0x18f4314879d049a))) (q (q (w 0x17d461d8b670ce6 0x2174429895110c2 0x212c29084011062 0x215c4338c6d0caa) (w 0x217c25584a110b2 0x25464ba885b010e 0x2d6421185d3166d 0xe842d6879b10c2)) (q (w 0x2cde25588530b4a 0x8dc1d18093152d 0x1a343cd893d0bd6 0xccc12683010d1e) (w 0x155c3b98723066e 0xb4c3f7884f035a 0x2cdc33982bb05aa 0x195442589510c76)))) (q (q (q (w 0x216c4ba885310ae 0x12ac29084a110b2 0x310407384d492a3 0x13fc0a68c631472) (w 0xa0c2bd8af70752 0x215c42d86330c5e 0x75259bc6690742 0x2bdc1ba87278e4e)) (q (w 0x2e521bac5d50e86 0x2cee51c874381ce 0x13544ac8c43109d 0x29544d18b370912) (w 0xe8430587970f3e 0x212c25585a50cde 0x146c40888570caa 0x128442c89510a06))) (q (q (w 0x216c21189750a42 0x2cde043885f0baa 0x21340d683071349 0xb4c14087ef109e) (w 0x19cc31982bb05aa 0x13524d2c9750a42 0xdac0a681491676 0x18f44298af109f6)) (q (w 0xf4c27f4b3b8cda 0x3a41b5800b0292 0x5340bd43d389aa 0x4241b88a3900de) (w 0xf4c26980e50206 0x18a415a82b303d2 0x19b459d86951876 0x100442989a50c7a))))) (q (q (q (q (w 0x215c32a884b0956 0x2544281851b1022 0x148404384a110b2 0x2cdc42d842312ea) (w 0xc1c1d982089677 0x29541998af70b7a 0x1dcc3b481d50e46 0x1cbc2ad86ed0ef2)) (q (w 0x213c1c281ad0e62 0xb5416987ef09aa 0x1874428885d0576 0x212c28b85130956) (w 0x14844a888570caa 0x175442d842312ea 0x3a21d9c08710be 0x13f41e1837109a6))) (q (q (w 0xacc0f48a39029a 0x18ac61d8695056a 0x11bc1d986730c4e 0x10044298b3b0912) (w 0x204442b86551096 0x21644a885030a36 0x216c4ba85210942 0x268c3c543b3966e)) (q (w 0x2cde0d6855a8ddb 0x424116822f0305 0x7a41e9879d0206 0x19b431482b50566) (w 0x212c25589a50c7a 0x16b42fa8c3b0caa 0x204442b83b310c2 0x21644a885030a36)))) (q (q (q (w 0x148442d80870942 0x30cc429840112ea 0xecc43085f50b5a 0x2da21e9c97510ce) (w 0x31dc1e984890c4e 0x21842d685f51876 0x215c32a884b0766 0x1484200885310ce)) (q (w 0x2e645ac43b392ea 0xecc4d2c63b07a7 0x14844ba89510a06 0x25461f983708767) (w 0x12d431b8b350fdd 0x108c2d28c6d0e56 0x2cee2d688610baa 0x213c5b3c19515c9))) (q (q (w 0x4ac16a82d30fde 0x8c31485a296d3 0x2da433a82b70566 0x5340a48a3903d2) (w 0x140c27b84ff0d2a 0x145c40883750752 0x214442e8b3b0a36 0x1e8436985210c3a)) (q (w 0x268c61c879714aa 0x16942ea860b0f3e 0x25d42d688610846 0x213c25a8b3686eb) (w 0x2cde16a82d30fde 0xad25b4c14d176d 0x6040bf80c701fa 0x18ac340830116d2))))))))) (q (q (q (q (q (q (q (q (w 0x204403786750c6e 0x1eec59d85030a36 0x11ac1b8846f0f32 0x268c59b88530b62) (w 0x16942ea860b0f3e 0xdd42d688610846 0xbea1bac52112ea 0x2da64268b3b8502)) (q (w 0xccc5c88301060e 0x213c3b981ad0e46 0xb541698b370fde 0x2cde29089750576) (w 0x212c1ba84230cf2 0x219c4ba88570caa 0x30cc59b4b7190be 0x2dc443085f50cf2))) (q (q (w 0x215c32a884b06ea 0xdd642f897510ce 0x19c42d8879b07a5 0x21641d983750c76) (w 0x148442980870942 0x2c4a043c85b12ea 0x1a404743758846 0xf4e11682f88767)) (q (w 0x18c2250c5eb0d19 0x2a259bc62f0f66 0x25d429080870b62 0x2de618c833c96e3) (w 0x2d425c8c3930b35 0x2cc41e885c715a6 0x15fc2fd8c0306fe 0xdac200885312aa)))) (q (q (q (w 0xdfe29080870152 0x1ee44d78a550035 0x17541d784f50cfe 0x20c4428837f10be) (w 0x19c431b88670c3a 0x148405484cd16e2 0x6e42c8975010e 0xdfe4278a3314c1)) (q (w 0x298227ac54916a1 0x1b542bb83110312 0xb4c4278939089e 0x19542d5884b0efe) (w 0x292430781f910ae 0x1754395867f0f7e 0x20c442e84f510be 0x18dc43383850cb2))) (q (q (w 0x2dc433c82bb0ce2 0x25d429080a9099a 0x6e043801b0a92 0xf4402882310125) (w 0x17ec60183991662 0xdac42989550afe 0x2bdc22e87269467 0x1ee44d78a5509b6)) (q (w 0x217c2ea83af0cfe 0x1004428885d1466 0x18dc43383850c3a 0x2dc442b88590ce2) (w 0x148404380a9099a 0x1f3420e841912ea 0xdfa519c01b084e 0x15dc0c481b90386))))) (q (q (q (q (w 0x109c3e68a330a92 0x18dc433801b0832 0x2dc433c82bb0ce2 0x148404380a9099a) (w 0x6ec588401b92ea 0x2afc5f6437f8312 0x214c00d88611467 0x21c29080a90ade)) (q (w 0x15cc227837e8037 0x2ea42bc437f8ae2 0x24e45c54ad3962a 0xdfc22781bb0e3e) (w 0x2b4a1bfc5710ae6 0x20442818975099a 0x148404380a90a22 0x24e600d886710b2))) (q (q (w 0x16cc22686951609 0x13342b78853157e 0x13d449c444d8152 0xb4c0e244f5810e) (w 0xdfc32a884b05aa 0xaec27a885f0baa 0x10641ce844f0cf2 0x15242b8857310ae)) (q (w 0x140c22688611272 0x2a426688670036 0x6e4ba80870a42 0x6c0e2c63b18d5) (w 0x148404380a9099a 0x21e5ce801b92ea 0x30f2054c04b1521 0xef41b8437f8bd2)))) (q (q (q (w 0x7b60f6895e889b 0xeda27ac48b1705 0x30a239cc9f70e72 0xdc249cc67905aa) (w 0xf1c2094ad39772 0x2c563b7860e9623 0x2d5a598cc2109f9 0x180420a4b578bfa)) (q (w 0x2e0e1b6854096e3 0x20425c5c25b0d4d 0x17145ec4b9597ca 0x2e6614681d28b8b) (w 0x116c3848c050c69 0xf1c1e5885909b6 0x212c2bf8c030752 0x11b41b84b9d8caa))) (q (q (w 0xe041bd8a390e12 0x7e41af4ba590a6 0x7e614c860b0c1e 0x18e21afc2d3067d) (w 0x2a925d4c72f0f4a 0x10a45d44bb787da 0x1a1433f81f90532 0x21745ce885f0baa)) (q (w 0x6c42a883110a2 0x26bc43388610c3a 0x1eec3b68a490ed2 0x7a44254b9d8ed6) (w 0xdc42368a390caa 0x25542d185b10e12 0x300c1de83cb174a 0x1c2630088530afe)))))) (q (q (q (q (q (w 0x2ea251ccc1d0c71 0x18ba14cc29908fe 0xa6433f447f8c7a 0x2c9c42742998d0a) (w 0x18541f78412974b 0x19a459b4bb986e2 0x29e621b8a7897af 0xdc421e85b31609)) (q (w 0x10dc5214b058bee 0x214c2d68a37160a 0x2b3c1b84a438bee 0xbfa567c5dd1816) (w 0xfb45584b05850a 0x6c38488549563 0x25ac2de470990ae 0x2c3c2bd812b0286))) (q (q (w 0x2e7423a847b166e 0xc0431b81f9085a 0x29243dd86850cfe 0x1da43b6876b14aa) (w 0x215c418885d0aae 0x21842ea861d10b2 0x10410441f990ce 0x7544a581870b7a)) (q (w 0x1de437586d314aa 0x19fc39787c30f72 0x19d42ac86370852 0x21742518b47173a) (w 0x175432c861d10a2 0x12c4255886710c2 0x1c2442f81f9095a 0x153442c88570cb2)))) (q (q (q (w 0x7e64ba801b10aa 0x21545218c690b89 0x155c3b489af0036 0x11ee2558a428413) (w 0x82600d88550412 0xbfc2bd81ff0b81 0x4ac26c828115ce 0x129c4a58187109a)) (q (w 0x29543b986d308b6 0x136632a884b0ed2 0xbec180831b1749 0x50c408884d0502) (w 0x13645878bc50256 0x1da44d786551096 0x82442f88670aae 0x153442c852103f2))) (q (q (w 0x1a5400d885510ae 0x215423d885b010e 0x21c29081f90036 0x2d320fcc97510b6) (w 0x213c0cd87cd04d6 0x31144ba4209833a 0x6443f7884f1022 0x216c0fc8197033a)) (q (w 0x18bc27a8b3683f3 0x14844ba863b0afe 0x7e400d88550a9a 0x50c5b4447b810e) (w 0x2c3c425812b1636 0x13662ab84d90caa 0x293431d8b470ce9 0x11ec42f84d90956))))) (q (q (q (q (w 0x21542a6885910ae 0x21c0fc85210036 0x2e54104408790b6 0x7e4043819d0322) (w 0x1dbc2ad408790b6 0x156a104c60b03f3 0xed42dd447b8966 0x13d60f48b4289b3)) (q (w 0x31422e2c1e90b41 0xe042d0470988de 0xe045b847cd83d2 0x20462a68b9a8fdf) (w 0x142442c801b10aa 0x20c6043885b10ce 0x30da426c1410d49 0x1a5a42ec60106f6))) (q (q (w 0x18ec5e548618a9a 0x21c418852112ea 0x2154408885910b6 0x1dbc30840878036) (w 0x20c621885450a43 0x2a7242cc97d05f5 0x26cc175496b8a96 0x2154509808692eb)) (q (w 0x6c42a86010036 0x21e13a82b28037 0x290e345893d0ce1 0x29361b883f90c29) (w 0x185254ec4351559 0x2c6e2f4868b0cd2 0x191a5a1c2310d19 0x2d363398b478926)))) (q (q (q (w 0x2c562188b150a89 0x137a5b4c3a10b69 0x16943084b718272 0x425cac6791492) (w 0x92205bc021016e 0xc8c4094b9d83ce 0x2e96284850b1106 0xbf25e5c50918c9)) (q (w 0x146c4a34bd98436 0xc4c28d89d2928f 0x2fb62ea887a97cb 0x314a5fbc0791095) (w 0x1742602c509134e 0xc343424c098afe 0x30760ff82469817 0x1aac54f4c3385d6))) (q (q (w 0x30e60418870986f 0x310609d813f0d49 0xc4419982950d05 0xc1c53a8c52988b) (w 0x4f40a086a2989b 0x15644d884dc98a3 0x14dc299837089bb 0x2f3a636c57118cb)) (q (w 0xb141994bcf8a16 0x93c0ec4c778606 0x31ee03b87ce98f3 0xbf263ec2cb0d4d) (w 0x12243174c7f829e 0xc8c17e4c818926 0x321603b88709907 0x3202643c269048d))))))) (q (q (q (q (q (q (w 0x12242384c898afe 0x924112824a9917 0x323e1348248991b 0x266e2ad899b0d01) (w 0x136a648c5030aad 0x324e2ab89b19362 0x17442e583ef07a1 0x325e1358a62992b)) (q (w 0x60a64cc28505f5 0x1a4264dc17f015a 0x327e1168c9d8462 0x21bc4f0897d18e9) (w 0xbf405c82f89943 0x5ec119817c9947 0x9161268244994b 0xc3452b87111531))) (q (q (w 0x329e11582468e23 0xcd2654c3eb08a9 0x2d40084a7594ea 0x13f424589509957) (w 0xa1c31a45018a02 0x97461b8c5292a3 0x32b62fc8246986f 0x13e2657c1e5056d)) (q (w 0xbec4464cb187e6 0x168a659c301060e 0x11143ed4cb583d6 0x32de12a8253120a) (w 0x68e18281a30669 0x1f7265cc0c30245 0x9541298911088a 0x32f61d085a09977)))) (q (q (q (w 0x105c20983930a01 0x2a7c3b7855c8727 0x15761fc85408a03 0x173265fc51b0e21) (w 0x1a6c3064cc18ba6 0x19e433a85a50c6e 0x330e25586708d37 0x1bbc11f4cc58c6e)) (q (w 0x331e1d485c08ddf 0x332634f86b300bd 0x3302665c32105f5 0x21a660c60f03fe) (w 0x1abc11f82e703b6 0x16b42ce40878dee 0x9dc18582e6999b 0x3346299815a999f))) (q (q (w 0x288c5564cd38aee 0x17dc2d986149447 0x170c277869699ab 0x1794190868c8b87) (w 0x18c431780bd050e 0xfbc2e84cd78c76 0x1d43eb4cd98b96 0x33760498cdb8106)) (q (w 0x1f4a104c4230411 0x207266fc8a90336 0x20a2670c88b0262 0x23c2671c8970262) (w 0x146c2ab4ce58caa 0x33a632a8a2099cf 0x17ec59b84ef1801 0x33ae640862f16a2))))) (q (q (q (q (w 0x33b62f985e10b95 0x183443e8b491441 0x1c6438f86c91492 0x277c2d28a97066e) (w 0x23ba677c1890576 0x1f1a678c8750caa 0x1b4c3ec8cf395ca 0x2c2c26e87630862)) (q (w 0x23f226eccf10a12 0x137626e8cf593d6 0x137467bcce510ed 0x1374674887c89bb) (w 0x24c0c48cef05ae 0x168c0ab801f0306 0x2cf42048381048e 0x4ac02a801107a2))) (q (q (w 0xea422d8cd705fa 0x8dc11a85d30ba2 0x2b5c67685cb0462 0x33641b8848f08d6) (w 0x2f433a8287042e 0x33ac33883530c62 0x2cda00fc6970c5e 0x7c1b6862f0b86)) (q (w 0xa1c10b85d10b96 0x7e318862f017a 0x7a26eccdb0035 0x8d417e401f8bf6) (w 0x20c45145c38b96 0x33ae301824699d3 0x1912677c1e30495 0x260a67cc68d092e)))) (q (q (q (w 0x39c15c49838bf2 0x2e4c3244cfb83c6 0xd40904cfd8c62 0x340654282fc99ff) (w 0xe0a681c381004d 0x15fc2d14d05980e 0x179467c8c589a0f 0xc8462e4cf98642)) (q (w 0x342e24584709a13 0x1a42546ca8d0c89 0x17942e54d0d8456 0x3402687c5ff0426) (w 0x2a343214d01841e 0x109421888e68c87 0x1424285882e951b 0x2f465e886109a23))) (q (q (w 0x186a689c605048d 0x142c40a4d15957e 0x177430b4d179122 0x346e1d784049a33) (w 0x14dc2ba83f70305 0x347e212855a9a3b 0x1682690c5ff1929 0x146c4854d238bf6)) (q (w 0x1a32692cd111042 0x18f40ad4d278c76 0x49c537811e9a53 0x34ae0f3824a94df) (w 0x3482696c5a50b39 0x17fc4b44d21843a 0x34be31b8baa92d3 0x34c61b5836d0a8d)))))) (q (q (q (q (q (w 0x34b2527cd25149d 0x15ec2de4d2d8af6 0x34d62a484709a67 0x34de224844f06e1) (w 0x150269cc0210491 0x2f4c1f989cb0f36 0x17fc5324d3b892e 0x2a0c17c4d3d8462)) (q (w 0x34fe1098cec9507 0x15626a0c36f08a9 0xc8c63f4d438846 0x351618e833c98ff) (w 0x28ce1b683651465 0x1a426a3ca7919b5 0x185a69dc68d1a76 0x352e2d68d498bea))) (q (q (w 0xdc26a6c3af09c1 0x53c27d4d4f88a2 0x19be3378b689aa3 0x1bec0f081d704f9) (w 0x6405286a30dca 0x257411f82e705d6 0x80c198871912ae 0x257402082ea8dcb)) (q (w 0xcc4372871916d3 0x80c5b446e58406 0x354e10185bc96d3 0x11c26aac5b51851) (w 0x24a6abc383000e 0xadc1434d59849a 0x301c15586789ab7 0x140c3484d5d8b62)))) (q (q (q (w 0x35862d883709abf 0x10426b1c05502b9 0x186a207c40f0d2a 0xb4c5bc44118bee) (w 0x2f4c19586929acb 0x359e1ce85b48d27 0x20026b4c2d30cf1 0x245225cc4b30972)) (q (w 0x35ae25c880b096a 0x130e47884c30ff9 0x35b61b6836f08ad 0x185e1318ca70c2d) (w 0x329e6b584c311f5 0x23726b5c3af1251 0x28b26b7c7fb096a 0x12d44894d718c06))) (q (q (w 0x2d41454d739012 0x1a5a145c2b70566 0x89c4e84d758bfe 0x35e610982469aef) (w 0x26a26bdc21f048d 0x336a4d4c36b1602 0x26826bec44108a6 0xb5c59c49a18316)) (q (w 0x360630186969aff 0x1b8436d800103c1 0x7cc2d5877d0efe 0xc6c19f40018b0a) (w 0x108c438477d85ae 0x14944c84d8390fa 0x1cc403d86a49b0b 0x362664287ce9b0f))))) (q (q (q (q (w 0x13526c5c4230ab5 0xd542c04d8d86de 0x2de1a980b68b03 0x337a55cc5f51571) (w 0x12e42614cdf92f6 0x130e1a88bb68973 0x1df2558c3531561 0x18fc293477d8366)) (q (w 0x2c662a68b188a4f 0x346221ec43d19a9 0x62c5d04bb78be6 0x33562ff8d7a9743) (w 0x1d32578c9d515e1 0x16245d4474d8696 0x1ce61a487389753 0x2e725f2c1a717c9))) (q (q (w 0x15341c94b9d8c06 0x2c9e2fa8b268727 0x3ae075800701d9 0x17242e5805707a1) (w 0x2d862a48b6081db 0x2fc256dc54d15b5 0xb745bc4bf18bf6 0x1a6416486a09a33)) (q (w 0x363e1898a609af7 0x25542bf8b250705 0x364616e833c964b 0x146c6c9c9a30aad) (w 0x23b421287e89b2b 0x1f24212881c9b2f 0x1f161d787c49b33 0x11526cdc3eb07a1)))) (q (q (q (w 0x1eec54c4d8d9b1a 0x16f26cfc76b1b3b 0x68440b4da18baa 0x167460385b48343) (w 0x369654283409b47 0x28426d3c0690129 0x2fc4af4da9844a 0x1e0e3c185aa817f)) (q (w 0x103a6d5c49b018d 0x109c4704dad8752 0xc9419f44278fba 0x36c60f282b29b5f) (w 0x23c2682cd050b45 0x36d64898db38ca2 0x260a6dbc3af0b81 0x2cc0ab4db9841e))) (q (q (w 0x2f144dd86829b77 0x36fe1d280369b7b 0x35926e0c54909f9 0x2cc17d4dc384da) (w 0x2e1c10a81569b8b 0x33f26e3c2fb05f2 0x371c3194dc98502 0x17ac3484dc78502)) (q (w 0x17ac32184a09b97 0x373e11582f89b9b 0xbe26e8c54b0ae9 0x97c5bc4dd383fe) (w 0x375e1d484e09bab 0x328c17e805502ad 0x376e3028a129bb3 0x304e1aa83511825)))))))) (q (q (q (q (q (q (q (w 0x350a6eec599081d 0x2d8c33a4d9f9b3e 0x17e46434ddf8f76 0x378618f82fc990f) (w 0x5aa6f1c5fb0b99 0xa0417c416b80be 0x306401082b49bcb 0x1dbc54f4de78502)) (q (w 0x37a65c587308edf 0x9226f5c20f0495 0x190c3464ded83c6 0x37c618082f89bdf) (w 0x55a6f9c21b1ae1 0xe6c33c4df58a72 0xdf42074df7873a 0x37e6140864686fb))) (q (q (w 0xad26fdc54b19b5 0x9fc17b8dfd8166 0x37fe2ff85d085ef 0x172a700c2311bdd) (w 0x34bc3414e038462 0x1d843dc8d2f89be 0x2d365a68d689c0b 0x19e2588c54d1621)) (q (w 0x284a703c673168e 0x2e1c3194e098c02 0x38361078ca29c17 0x19ca707c1311041) (w 0x9b419e4e118b5a 0x308e2d28c229c27 0x19ca70ac3271c25 0x50c7074e178c76)))) (q (q (q (w 0x38661d78ae89c1f 0x386e2d685f51851 0x38760ed81ff0485 0x1ff26a4c26d1a91) (w 0x352270fc0e101a6 0xc9c70a868d0cd6 0x1c041764d498bd6 0x385632588088e03)) (q (w 0x3886438865311d1 0x2052711c07711bd 0x3544464e258266 0x3544394e278fe6) (w 0x1f7270fce1f0fe2 0x1f42714c193032e 0x194446e4e2b80ea 0x11142084e2d91d2))) (q (q (w 0x34007815c8823 0x38c609889a09c5f 0x2382719c1e312d1 0x7fc11f4e358106) (w 0x38e612a83349c6f 0x38ee16081950665 0xb9c17480470415 0x38fe2e98a109c7b)) (q (w 0x5f40bc806b0a7d 0x390e2a68e349c83 0x9f431c86fd0f4d 0x14bc34746fd851e) (w 0x391647e88ef103e 0x391e329865511f1 0x155c617c637185d 0x17546a94e498d06))))) (q (q (q (q (w 0x14dc45e8b009c97 0x2c1434e4d903e 0x70c13283409c9f 0xbe415582429ca3) (w 0xd4c1b48b6c9ca7 0x8546f24e5586aa 0xc4c2888dbc9caf 0x396614086329b7b)) (q (w 0x138272dc26b0681 0x17f4588497592ea 0x397632688ee9623 0x25272fc65310e5) (w 0x1f62730c2370462 0x62420c8089012a 0x398e03a87d88113 0x144c3974e6590ae))) (q (q (w 0x305e2148c169ccf 0xb9a106c0430419 0x2e2c3d34c1d983a 0x836106823e8f4f) (w 0x145c28982951751 0x175454c86810666 0x145c28987309cd3 0xa543d386389cd7)) (q (w 0x1eec2ac86810a26 0x182c3cf87991346 0x39b61e685d08f4f 0x399a25fc4bf1639) (w 0x2e2c3bd4b1d8a2e 0x39be0fd87829ccf 0x78611f801903c1 0x144c30f842d0e4d)))) (q (q (q (w 0x2a643408a9f0a2e 0x1c6c38f87bb1492 0xe442ad461f866a 0x187a393c42d0c16) (w 0xc0c63e461f8baa 0x31f612a833512de 0x2a42738c08311b9 0x142428b85130846)) (q (w 0x39ce10d8a829523 0x2a6454f87271521 0x1c843dd8a491346 0x175419a871b0e3e) (w 0x39d60a3899e9523 0x1b8635086e103c1 0x25a273bc0cb030d 0x2b6c46e4e7983ca))) (q (q (w 0x256256dc4190846 0x15fc7234e7b8956 0x192c2bf88f89cfb 0x19842ad4e7f91f6) (w 0x1c8452489a30c22 0xebc47746618e3e 0x176e1f385da9d03 0x146c4778709103d)) (q (w 0x1562741c5030a12 0x1eec4d186850c12 0x3a16199871b0e42 0x25a743c5090ab1) (w 0x146c40f4e89874a 0x3a360d880969d17 0x364a747c65d0d05 0x1a0c53087c10cca)))))) (q (q (q (q (q (w 0x197c32e8bfe9d23 0x2f042e0465d9d22 0x197e4ae8a5505d6 0x19d25e0c13f0d31) (w 0x84c47a4bff89a2 0x3a4e03b88dc9d23 0x23dc74ac22b1a95 0x3a6647b82631d2f)) (q (w 0x39a274dc4530c31 0x268c3cb87b90e4e 0x1e343c58a550e46 0x3a64734c5d50b7a) (w 0x3a760ff88bb033a 0x264274bc2251d2d 0x140c477881f036a 0x1ff409581430262))) (q (q (w 0x1ee471d82eb1532 0x1e3452a87230d5e 0x23c474b85d50b7a 0x15ec4bc864f1d3a) (w 0xc1c43988bd0c62 0x223474881ff114a 0x399c4bf4e978c3a 0x333c2de829f03aa)) (q (w 0x1c8c3578a5505ce 0x175434087c30f72 0x3a5c31b89791d32 0xc1c439883b11e6) (w 0x223474881ff114a 0x333e4398e470c3a 0xf1c47781431615 0x9341234e678752)))) (q (q (q (w 0xccc04484049d23 0x1c8c50b83730576 0x8c446e89550cf2 0x16c43e187b9046e) (w 0xdc4340885d18d2 0x2e4c31b85d30752 0x7c66c85cb0ba2 0x21cc45e89791cfa)) (q (w 0x23d42ff88a5060e 0x152c2218576880b 0x3a5e72388728ba3 0x14cc69b4405880a) (w 0x2eb458085770ae6 0x25642558a369d33 0x22f45da841914f2 0x144c28480a89d3b))) (q (q (w 0x2bdc73487270a2e 0x3a7447b85d51532 0x187447988bb0802 0x39ec5aa40a9833a) (w 0x1a043ec8637084a 0x2ae430d85d304d2 0x352a734c5ad0c06 0x18dc34085d304c6)) (q (w 0x10644ac84ab16aa 0x33144ac4e699cd2 0xdd421186810b4a 0x331673488f70baa) (w 0x15ec2ea8a710c61 0x237474e80a911ee 0x1eec52489a3198a 0x1c6c38f872114aa))))) (q (q (q (q (w 0xccc4bc864f0e32 0x180c43988f1033a 0x29545868af68153 0x2c3645e815b0e32) (w 0xccc3fe81891339 0x11ac0ad8b0d1c76 0x22f431886330af6 0x111c2208bb8933b)) (q (w 0x152c3018a330b5a 0x140c59f894a961b 0x26bc17484df054e 0x2ee60a186c912ba) (w 0xccc54c8189118d 0xc1c5dc87190f72 0x1f640cc8c36918f 0x23ba5dcc4190886))) (q (q (w 0x18cc4ce845b118e 0x26765dc854b060e 0x1ff40c489fb0aed 0x1f0c3918e3b0666) (w 0x2ee44ce86370d02 0x152c58688f70baa 0x180c1838873117a 0x1dc3ec499d92f2)) (q (w 0x111c68a8269161b 0x2ee630188bd0b5a 0x4ac2688e1f030d 0xea42818dc10ae2) (w 0x29543dd8af71532 0xccc38c871b0d92 0x15dc72687fc9cd3 0x6240ca818f0aea)))) (q (q (q (w 0x21cc46388ef1cd2 0x2a6a463c979060e 0x292469b860b098e 0xccc61b871f0fb2) (w 0x10642ea8307117a 0x1f6474c881e9537 0x6640c787fd1c9b 0x231c54d8189032a)) (q (w 0x16ea463c979117a 0x23bc0a183af0f12 0x15ec22d88c70a92 0x1e262ea86310c66) (w 0x26429b803306e1 0x207c69b80690af2 0x63c12689fb0fb2 0x25fc3fe81890332))) (q (q (w 0x1f0c3918e3b0666 0x1e2431b863d0d02 0x23745dc88f70baa 0x22f40548979133a) (w 0x2ed2054c30710e6 0x2ae23c4c8bd14f2 0x4ac27f48c78bda 0x231c20c8961160e)) (q (w 0x23bc3c48c3b0c4e 0x142431e84ab187a 0x2c9c70886790a06 0x67430188bd0b5a) (w 0x19cc2c7824a8f13 0x2bda125c6030c62 0x2c5c60b81d5076a 0x1043c1877b0e82))))))) (q (q (q (q (q (q (w 0x252c0c387271716 0x295452489a3066a 0x1efc3e087230da6 0x18dc34087c30f72) (w 0x1e2447b85d50496 0x23cc478819d0546 0xaec30e83071076 0x1ff415e82bf0586)) (q (w 0x1524740424b8582 0x7542bb88dd15ee 0x295469b81bf0ba2 0x2e2c3dc87d90ef6) (w 0x175434d868104ba 0x19e431b863d1442 0x1ff412584d10cea 0xaec4f482bd0582))) (q (q (w 0x20ec479861d0152 0x22941838873117a 0x21cc6678e47080a 0x367447b40a9911a) (w 0x14241998b270e36 0x3934478424b833a 0x6240ce8199031e 0x10160ca87fd117a)) (q (w 0x1d0631a8b9308e1 0x387c57f82d719f9 0x137c3b186d31296 0x50c33d863508b6) (w 0x387c0d989e48f13 0x11dc1c58ba88f7f 0x155c13b83db118f 0x2c2c26f86830ab2)))) (q (q (q (w 0x286c3dd876905d2 0x142436586c9136a 0x1c3c4ae8e0484ef 0x9dc4a582a705d2) (w 0x50c30e85090c9e 0x26762238abe92c3 0x2a6e3dd8a1b1a5d 0x39425dac1bb14c5)) (q (w 0x1a5403b87d9150a 0x25844788ddb11ba 0x25866c088bb10e6 0xbb23dfc7bf1295) (w 0x1d342dc827984f2 0x39f423b829911ea 0x137c2ab83db0716 0x142458585590f12))) (q (q (w 0x50c30e88f31176 0x27923c4c8730c9e 0x26d43c488f10376 0x1da436587bb1436) (w 0xc3440f87bf0d92 0x1e2647789610602 0x26423dfc1b314c5 0x4c440f85250376)) (q (w 0x2c324b0c8bd0256 0x6dc531499184ca 0x264403b87d914c7 0x2234098881f1773) (w 0x311c4bc4ccf8152 0x387c3ec81bd1a5f 0x2ea26cec18700ee 0x1a0c1f1838b090e))))) (q (q (q (q (w 0x155c342855902ce 0x26d46194e058a36 0x333c4c88d9d0d96 0x360434a854d11ba) (w 0x264644680a90f12 0x36042a68bb911b9 0x2234186881f0152 0x2a444687891322)) (q (w 0x26463578c328f13 0x174c2ea8ab911ed 0x10644bc864f0532 0x155c2ac83ad0716) (w 0x23cc45d85091616 0x97c3df43ad90e6 0x21cc3c48e468f7f 0x207c3df87fc8f13))) (q (q (w 0x36925dcc191032e 0x2a412f81890c06 0x258447740a98f12 0x10c474347898286) (w 0x333e2a68e9292c3 0x36415f82bd14d9 0x1b4438c81870666 0x1c3c4ae807300e2)) (q (w 0x23ba6cec30705d2 0x367409581431b0a 0x23cc45d8e990fb2 0x15da726c8bd1076) (w 0x39f47014e519a6e 0x180c66288f51cd3 0x39ec43088dc9cf7 0x21cc47889790c06)))) (q (q (q (w 0x1c7c524871b0f76 0x93419a87211346 0x1c241434e818312 0x207c74085490a4a) (w 0x50c09881ff11de 0x1c644ae82e905ce 0x2a413a824d066a 0x62444688a5060e)) (q (w 0x23bc66786968e13 0x9d43ec8d9d0286 0x22ec479883b10e6 0x2a3461b88f49d03) (w 0x17e430285ff11ee 0x31cc74182869d0f 0x3a1c7404e83911a 0x6d40d888f10fb2))) (q (q (w 0x3a1e0c4888d0152 0x180c1548e1d05cd 0x38ec38c86ff12ba 0x21cc3fe8e1f0582) (w 0x36743ec46ff860e 0xaf470288f1037e 0x1c643dc83330586 0x1c3c4ae86c51346)) (q (w 0x3a1c40f813105d2 0x22ec0c487090dfe 0x9d4439883b11e6 0x187445283070152) (w 0x187c57b4709911a 0xe4c1d483c711ea 0x180c2a68e8311ee 0x22ec4bc8e7b11ba)))))) (q (q (q (q (q (w 0x295443988bd11e6 0x1c7c524871b0f76 0x7fc09587211346 0xba40a188ef05ce) (w 0x93419a871912ba 0x22340548275060e 0x36746c288f09b3b 0x50c09888ef103e)) (q (w 0x1c644ae82e90256 0x9d445e824d066a 0x361644683070152 0x7fc1518e851899) (w 0x2c9c123894b11ee 0x23bc0a1850904ee 0x9de32783071176 0x114461e8a3706e1))) (q (q (w 0x23d26cecafb0896 0x331430781ff1c7e 0x1eec52489a305ce 0x1c6c38f872112ba) (w 0x108c18383350e32 0x1c644ae8c1c9c0b 0x331471e4c1d860e 0x26d43dd8a490ed2)) (q (w 0x8ec36586cf0d92 0x20434c4cc5860e 0x33140c3813b027e 0xaf415186a10dce) (w 0x381412d8c1d0666 0x153446e8d9d11ee 0x3a044bc869704ee 0x22f441d88f31176)))) (q (q (q (w 0x1874183827510e6 0x1c64151833284ef 0x180c13b4c1d9296 0x22343848d850152) (w 0x15247264277914a 0x25743688c1c998b 0x23bc0a182e90e1e 0x19d42818b62983b)) (q (w 0xaec4f484d10ae6 0x257438c87b90666 0x152440f813105d2 0x307413b88f1198a) (w 0xc1c054827510e6 0x9de384888d114a 0x4840bd803318c9 0x2d405c80af00d2))) (q (q (w 0x1f6440f89fb050e 0x6740cc818f11e2 0x229405488bd04ee 0x361437f42778e12) (w 0x1c2413b87fd032a 0x22940548275111a 0x29aa13bc8731c8e 0x121c04e80170716)) (q (w 0x156434183e5007a 0x5a40b381870aae 0x1b1436889a30f72 0x146c174870f12ba) (w 0x2fe204ec30d0262 0x333c47746ff84ca 0x27ee1328a628e13 0x286c3dd87690759))))) (q (q (q (w 0x2bea531c6cb0d92 0x106421888f704ce 0x50c284870296c7 0x36045b1870917f3) (w 0x387c4fd87d912f2 0x2ee404e881f0f7e 0x20ec44680a904ea 0x1c2613b88bb11e6)) (q (w 0x1e263c487b7030d 0x6ec70f89e50602 0x2a413a888d0f7e 0x27ee38488f104ee) (w 0x279412f822719d5 0x9dc3c48e1f0382 0x207c186870911e2 0x2a413a888d13f6))) (w 0x62c69787fc8153 0x62412f8bb5103e 0x9dc38488f10152 0x153)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,14794586003383372562438),(13,1425454),(15,9187577560622870315190),(67,1072111691360620170398830813226),(68,792710506003177505),(78,2535548817783202240660741470552093),(84,837769597994115158),(91,116009685147786),(95,16616891588724640790009755555990806549),(117,12215058583),(118,71939794188743398680805580),(170,107214867234971),(172,119859250954395),(173,1013426478418354370),(181,47193029763942231168594837016538120202),(184,14832328853),(208,7084252339176946802713),(209,11806208973588706598929),(226,1139547611231617225),(233,34458075451054643992657938),(234,23757471843),(236,1819509228529057826),(240,91284746309640615218200616),(246,2028448957264014187371642673750050),(252,1661881594719895584),(258,2170465435547780508135207559380998),(260,34156139369260888915304480),(261,1342130966160039946),(262,91284894117785883143168038),(264,873794546454290578),(290,1071952929991475249),(293,5050629508661432033548069880954936),(316,11584821020907001823251),(318,11289920813158069854226),(325,1089973376754573478),(332,517249969341432039186687935647780430217282),(379,6936818046012461760659),(431,1121502422705299616),(433,14794739153262386675778),(442,111225787599529900205940815),(443,16617114724944771795730637837180223498),(444,1468216364308684806),(446,936862535504175239),(447,76473745654671819545264281),(449,113263121064070),(457,8781636581217151762586),(469,2028466290842674116885172300431366),(470,4237620762786245604013287165601483000146821146),(472,130855911104678),(473,792721505884709000),(474,12175256455500821782538),(475,12175328513094859710474),(476,827043686533867342118183862342),(487,1053962173398221003),(488,981897982156300426),(489,102816284025002),(490,1053962173263995018),(491,1053962173398212746),(509,995408229403074696),(514,122051562577953),(519,114363102478534),(520,1085495067438088337),(531,8265069165717538734161),(542,1121528814205788361),(547,1121529914053107925),(550,8670924591577570017474),(562,2028466291749516060052333485178886),(564,12470512451469814947858),(568,119860996235410),(569,133055135768722),(573,12987052816778589241376),(575,1121529913046376658),(582,1878069771875614780),(592,139104597450940),(604,123155503849561),(607,12987052816778052313120),(609,121510599155912),(620,7343049349592778218679346689310730),(622,13825851536),(634,1071980970021150855),(640,2535581007247682056356713288040480),(656,1589832797848731696),(659,1139544312226996437),(673,1135030266232520860),(674,12987016787981636993041),(686,8744765618765524795548),(695,123709353738286),(702,932347939015483531),(704,16242262243),(705,124804368777350),(712,3394610782210772647958),(723,13577348635934796931113),(725,1621361843598065704),(737,8781708649255543324826),(738,1071984267952054407),(744,1013428677307007121),(749,307042076882518961542083969090),(753,14647165200672710262850),(779,132507124957359),(783,170159960976375139191470882493631566315552),(796,13724918087124272185396),(801,1117027414004564156),(811,1837534626315943990),(814,37783396411922745173442592),(815,8377184878184582828580199610146858),(816,97020761645099918557577248),(819,1020099166546597742856454406176),(823,131957033476281),(841,9335151509361906958493),(844,14351864145614343323654),(845,616559428347343398083389521968),(846,14499438098204019736582),(847,14647012050793696149510),(848,1747451634491129890),(849,14942159955973048975366),(850,15089733908562725388294),(851,1842027226665910306),(852,3449143),(853,3023169),(854,1932159145617358880),(855,3547451),(856,14056981996249688064074),(858,10219946622982417875010),(861,3449113),(862,3547417),(865,3416349),(866,3514653),(867,3547421),(868,3383583),(872,3514655),(873,3547423),(874,1769969632627982370),(875,1787984031137464354),(876,1805998429646946338),(877,14499591248083033849922),(878,1801505829296980022),(879,1004405532986228875),(880,6125535304633078786466832821059618),(882,155186539079191546771280519075977541050402),(883,3186987),(884,262473513392659556898819031050),(886,2974049),(887,1445681871819456550),(889,3481903),(891,3547439),(892,74957828291419568188227608),(894,36272091640008663909163026),(895,869298093920854161),(896,1400651923061030938),(897,3579082725447983906838),(898,3547447),(901,133605831098485),(904,309519165923766777377276010522),(907,80273610948675),(913,3547457),(914,3187043),(915,111234162421339913628229664),(916,1765477032278016054),(917,37783212016548400826384464),(918,1819520227806462006),(919,14942313105852063088706),(920,15052993570294320398402),(922,3318087),(924,262473514573395310948597170186),(925,3219787),(927,3318091),(928,1094498968896159890),(929,101167351931015),(931,3481935),(932,3514703),(934,282280555275775397087943393298),(936,3383639),(937,3449175),(940,3318105),(941,12802603372845937917984),(942,2842911),(944,3514715),(947,80273610948709),(951,13023964328121953026096),(952,3219811),(954,1089951383434608754),(955,1080944184179867760),(958,1121502422637977753),(961,36271648855093902892662818),(962,1634842402890383392),(963,3416427),(970,702641815480746012),(973,1139532216458084546),(974,72846562326914918312853680),(979,766337575508001344960132722651792917652743708906667393056),(980,1116972981198831736),(981,1053922586415644778),(982,657604719695413264),(983,8929296118144344219787),(984,3210003717241516040217),(985,119860996235443),(986,2398346976348357214230),(987,1292566082363998234),(989,3416445),(990,837771247530205330),(991,106114617417881),(994,37782916841612276182507549),(998,1071984268556034183),(1002,1418702609883955260),(1015,122059751022727),(1032,1794255),(1048,34155991763778151360233489),(1062,123616022660273517168312326),(1068,73449401725068866288173190),(1070,136904365957321),(1072,15973703887),(1123,2434178864865062983163352722194484),(1179,1639378441399517260),(1180,75264413966149124732862617),(1181,12322934001327489499206),(1182,121510599205058),(1183,1071978770998050897),(1184,1071978770998051017),(1185,2629919),(1186,176473763954710),(1187,37782510927659966457446429),(1188,2398346971950310703126),(1189,1288079525166710806),(1190,708176663915671775896394014742),(1191,1292568830941724704),(1192,8966135548799832473746),(1193,1008908577555570715),(1194,133606435258566),(1195,3383599),(1196,1585320401054597185),(1197,2892063),(1198,3383611),(1199,247613398103517356856889901090),(1200,106390084321065885076029457),(1201,8781650092016235274438),(1202,123154966773807),(1203,954878033860771985),(1204,129205167055014),(1205,1071980420332642505),(1206,828762948495417479),(1207,11806425149669892284448),(1208,828762948696744083),(1209,101167352135703),(1210,27808651491857247890653210),(1211,16644489303),(1212,2031798),(1213,123154966519841),(1214,8965991420966902775942),(1215,11806479192865622130736),(1216,1085498367919587503),(1217,16174669994),(1218,132507124981935),(1219,102816283074587),(1220,16980541611),(1221,2629947),(1222,37782510824073876493189162),(1223,1139543212648366288),(1224,130875001416192439620165658),(1225,1071984269831102639),(1226,1139547611231568050),(1227,851266649557827642),(1228,8302034746649273958553),(1229,309520072655047510439846445088),(1230,9187573055923060089026),(1231,80273610948694),(1232,1288059731944095769),(1233,3514721),(1234,139104933011676),(1235,1445708812874547232),(1236,72846082666524208289546393),(1237,3121473),(1238,707150362641645626),(1239,3383643),(1240,1589821252104241226),(1241,2842939),(1242,3416379),(1243,1292566082363932698),(1244,981864992377716826),(1245,3121499),(1246,1134987379708313724),(1247,864771402066083904),(1248,1008886590141939808),(1249,837749804301860922),(1250,106115557163168),(1251,12953518240),(1252,9335065925025665384601),(1253,1139534415615557826),(1254,1139531664957341856),(1255,139102986444960),(1256,1071957328440713386),(1257,29319845722916825407553568),(1258,122060556427459),(1259,1414228693312036890),(1260,16913465468),(1261,100065961238662),(1262,105565330792512),(1263,12886392896),(1264,819735405792378934),(1265,130853696299147),(1266,106115489980576),(1267,139101174358176),(1268,1116998272918667321),(1269,138550679928919),(1270,100617260753046),(1271,3481963),(1272,2892119),(1273,297135834677153679077911314456),(1274,16644833376),(1275,14315123807345938333762),(1276,16644522042),(1278,8781496958632446058671),(1279,1139547611231617208),(1280,9335174031210012147865),(1281,106115422945458),(1282,103366643826827),(1283,67706745750898610778406958),(1284,133053792575552),(1285,16241918016),(1286,14899863727),(1287,1139547611231699122),(1288,133606502391978),(1289,15973753039),(1290,130854166069423),(1291,3383631),(1292,29319698112943136233275424),(1293,3416411),(1294,1135044010932404336),(1295,1139547611231748312),(1296,136904834941014),(1297,5050909318778234461660817913299104),(1298,132504104698016),(1299,123708011643033),(1300,990912328639307915),(1301,127556637876399),(1302,130854166061226),(1303,1134992872366907451),(1304,8929061886975671803965),(1305,16175079625),(1306,15973507238),(1307,1121529914053034197),(1308,297140974715023048830643142690),(1309,927821796849270862),(1310,66196252509633430609363084),(1311,1008926173768187931),(1312,16175161519),(1313,76473745668182069678317762),(1314,842274297670213779),(1315,1085498366644265136),(1316,3481969),(1317,11806208973589243494429),(1318,596759038582105025218346549442),(1319,1135030266030686301),(1320,130857655943357),(1321,1080987070167130256),(1322,3383659),(1323,94905289007684416478355482),(1324,11806208971939372072977),(1325,130853629116465),(1326,3023211),(1327,34156139382775536758947882),(1328,37783211921949166198521888),(1329,47689746056851189699685453314801270810),(1330,130854434504879),(1331,1445688469694595098),(1332,19647258443769736931311642),(1333,2028448957264014187361744988487686),(1334,247607957051741242705001398278),(1335,55616491363022193669849224),(1336,1711502556964683836),(1337,1071953480082595975),(1338,19647258443765338347929626),(1339,9150422825756194070571),(1340,1085484072456282306),(1341,14020088509751603503133),(1342,1071985919098314891),(1343,9335137999664885547178),(1344,2974011),(1345,1071959527598186666),(1346,15973458095),(1347,13355929156954310008879),(1348,134706416476306),(1349,139102986403949),(1350,1080977166776803345),(1351,122060489121946),(1352,1393950400318465135298120220238428231199621130),(1353,1085491220020134095),(1354,1139544860908855483),(1355,1080959577744744497),(1356,14020088508102268911676),(1357,1032515441575152628765896966170),(1358,9187491977934554128578),(1359,13577366650333239574576),(1360,1013431426891710658),(1361,7084252354570109820987),(1362,995414828352340162),(1363,1103501219409232066),(1364,113811198918822),(1365,16175055055),(1366,1121520016837673154),(1367,7084387452663326171179),(1368,121510196502728),(1369,9298280542512233455817),(1370,8781650092566124912779),(1371,874060931337305936670510252112),(1372,136905372827856),(1373,2028404386284037923460473700827142),(1374,9150454358654328242328),(1375,1085491219483205826),(1376,1094477526070509718),(1377,1013431976446238880),(1378,136905573728361),(1379,1094477526070542490),(1380,106115422830746),(1381,16039886934),(1382,1013431976714641568),(1383,9335137998014409965762),(1384,981870486445580315),(1385,9335174018564219273410),(1386,1099011914909311159),(1387,133605831188693),(1388,8966135555399117086874),(1389,71032472468038603934187601),(1390,100067236249654),(1391,1292586425544015904),(1392,3579082729846030417942),(1393,101167351095319),(1394,1288077324331466777),(1395,1094498968359362743),(1396,3394610777814538125334),(1397,133603213631642),(1398,132504104689824),(1399,16980541660),(1400,70730351792736862400528588),(1401,11806479192865420607517),(1402,262466865186225991416331452422),(1403,13356005721448725102666),(1404,1121528814340014256),(1405,1121528813333381296),(1406,12986944727638752886807),(1407,869298094524833945),(1408,1013429226861772953),(1409,12765628834750780792861),(1410,1094477525197996179),(1411,3579064711049474424854),(1412,1288061931168702486),(1413,12765709902292852490266),(1414,9664381007),(1415,29319845736440270149648410),(1416,129207314809039),(1417,13577366650333239771216),(1418,34156139337730741036646417),(1419,13577312604388730871887),(1420,15772377295),(1421,626472924403076050965243756749),(1422,122408351372412926619615298),(1423,130857656139978),(1424,869297544769020057),(1425,1139516820946133145),(1426,8966189605742343471304),(1427,616566981956874076480680198176),(1428,309517654397557380915957006361),(1429,8781695138457936527554),(1430,8302034751047790174353),(1431,194065949999126),(1432,67103463572353292891824282),(1433,1657439569421631592),(1434,1121530462130856089),(1435,1099011914909565140),(1436,1013416031648415897),(1437,1094478076094898330),(1438,15772426447),(1439,1013431976714698785),(1440,136904768421977),(1441,139104597016753),(1442,1562802403186180128),(1443,138554908754137),(1444,1288077325875019802),(1445,139102986543292),(1446,76171514204269011489194167),(1447,950360688727310483),(1448,1925342),(1449,9150666055327558467782),(1450,136905574195416),(1451,1058467972183089291),(1452,1139547611231781084),(1453,1855536378965262368),(1454,1071986469457453099),(1455,1414180314733232170),(1456,1058469622188753101),(1458,12765709907790410670109),(1459,1288077326546059289),(1460,15237492523033526919179),(1461,1558296054712582203),(1462,9298276039463033012434),(1463,72846451601411730667274434),(1464,12765561280206010277917),(1465,1121530461929537689),(1466,1139544861244621013),(1467,1139544312227045589),(1468,106115422945456),(1469,9335151509363584729282),(1470,101167352135815),(1471,1121530462130938039),(1472,116560246309013),(1473,8265136760399987286172),(1474,12550815898),(1475,14161502355),(1476,34156139261156903793066016),(1477,123616834470152191827386402),(1478,2312358119223893354409706884513798),(1479,101167351906343),(1480,1071984269831315657),(1481,133605831123122),(1482,128457555785481739334975536),(1483,9150449852305653301398),(1484,34458075464566542386397202),(1485,1818831),(1486,11812593799),(1487,1974494),(1488,1288079527045734425),(1489,8781650099713018028237),(1490,57128644878783260614418486),(1491,309519165813032273038830600224),(1492,297140974714950986839901093940),(1493,134156727500883),(1494,1013431975707648145),(1495,134156726722611),(1496,1049463520096608434),(1497,1441249191900184608),(1499,1139543212648366256),(1500,869290941860200481),(1501,1139540462862344379),(1502,136902151168160),(1503,157240564908054),(1504,117570471193471488425607174),(1505,34155991687204313848217632),(1506,1558314196654506013),(1507,869298094457725081),(1508,66498742345056558871937164),(1509,309514329630174497402702397472),(1510,139103993299101),(1511,29319808829428677921341469),(1512,34155991763780352531103776),(1513,1139532215182966941),(1514,9335115460773275992221),(1515,75264598438093461590319316),(1516,846779546028163211),(1517,19109680905698706004960229466862338054),(1518,11806353092076122865689),(1519,14020088509751939129436),(1520,1558361475721682970),(1521,1085473625686147217),(1522,4612122915974116933661),(1523,1085498367919333575),(1524,1085498367919333552),(1525,9298276039463636992210),(1526,8633895950355312517174),(1527,1085498367919390865),(1528,73450951463258936370118850),(1529,133606502392010),(1530,1067481768373346442),(1531,819750794995089425),(1532,37782510941179011878092822),(1533,1085473625417711761),(1534,7674768884197953249416),(1535,1121530462734844057),(1536,133606636609738),(1537,16309379274),(1538,309514329630138468605683433504),(1539,130857051955366),(1540,1094505567106973866),(1541,14020088505352482938909),(1542,846779545692643467),(1543,8929224051753676865738),(1544,72846082666534654858248352),(1545,130857655886011),(1546,129205234262170),(1547,13577366650333038387277),(1548,1094477526137757862),(1549,65289816507427531120648328),(1551,1441253589946695712),(1552,995415927595483293),(1553,136901546647657),(1554,1121502422705299632),(1555,37782916796570231252451357),(1556,1071984269831094446),(1557,8929061901822569136274),(1558,16712081616),(1559,136901546647641),(1560,1950160347839463456),(1561,94909458282657221672656922),(1562,9187564044324886380738),(1563,309519165923712737481087778833),(1564,113261911916591),(1565,8781695138458674774210),(1566,1121515617918664857),(1567,29319698144468880561750041),(1568,15089733922307694616582),(1569,106115221397657),(1570,114859759342597481028821024),(1571,1121502421899804825),(1572,9298280542513911234761),(1573,1121523865061171353),(1574,37781330205425513064038426),(1575,11806479192865622130720),(1576,14942272563556993163270),(1577,11806479192865622065184),(1578,75264524673635164821766338),(1579,10883876259756947619846),(1580,139103993299131),(1581,8929070911221921112234),(1582,1089974476467519658),(1583,842273746773524627),(1584,5050854819189338533401534304747552),(1585,9187528012229667905686),(1586,1013431425616593053),(1587,936828446482432033),(1588,133606435135689),(1589,136905573990601),(1590,68010268680583500262817949),(1591,1094503914685292727),(1592,1071985919098699915),(1593,5050916750343899878843975983390752),(1594,1094498968963268755),(1595,11806208973589042167833),(1596,122105197422654854925770786),(1597,100065222451254),(1598,67963271955192637887850520033454473248),(1599,1139531114798727325),(1600,133605831155925),(1601,1139513521471725722),(1602,113261911916561),(1603,132502896590993),(1604,133606435135701),(1605,119861331779730),(1606,15973343398),(1607,1085498363825406097),(1608,1585388571379564576),(1609,29319845736440270149992480),(1610,71939757254718455763255434),(1611,106113610784913),(1612,1094478076094660755),(1613,8117414157133615882380),(1614,139102986404017),(1615,16980345009),(1616,601707171482019217629267410998),(1617,103366643761299),(1618,990879889489084564),(1619,136354475475033),(1620,8265082710607321956496),(1621,873796744135131270),(1622,132502963740842),(1623,101167352111254),(1624,67103463608387038451679386),(1625,6567734513308464062525),(1626,8781668101465398689926),(1627,65894168840314705865482287),(1628,65288783381671362860073107),(1629,67707557569739948162424879),(1630,1071976021816295590),(1631,309519165923789295375412863002),(1632,911195808671186456657644617771),(1633,136905574121561),(1635,1630414672719790122),(1636,188186834501861113768557232134),(1637,139100771729562),(1638,1121528814340161702),(1640,8302030243599805333661),(1641,557140121215843507535409840285),(1642,129204428857483),(1643,9335174031210683580598),(1644,1071985919098724522),(1645,13825605679),(1646,7674773372952831393839),(1647,123158188392481),(1648,927843788289327131),(1649,1080966175620202523),(1650,15033172023),(1651,12987070831177165439005),(1652,113262583087151),(1653,11812593834),(1654,132506923581610),(1655,1071957328373563527),(1656,14631223386),(1657,86443804561210570940039184),(1658,16912924796),(1659,15033876576),(1660,1139547061408850107),(1661,824256600088977543),(1662,1135043461848514738),(1663,534850549165912247018506551430),(1664,130854434496666),(1665,932336392398241927),(1666,1071980969953902726),(1667,1094505567106941094),(1668,1139543759182545066),(1669,121510666330258),(1670,139102986404011),(1671,139103993348271),(1672,1134992874514653275),(1673,113811266068650),(1674,72846562326919316359364784),(1675,8264979100320718872634),(1676,9150454358104572559512),(1677,12322906976431257542726),(1678,68010268631032906560807060),(1679,12986944725439192760337),(1680,71032730812578761746538634),(1681,129208187142310),(1682,1135026963334570077),(1683,1139547611231781052),(1684,75264672270105202342355138),(1685,130853629149319),(1686,130853024637027),(1688,1135028616763613340),(1689,1630427866926506026),(1690,1013432525933666450),(1691,1013426478418247825),(1692,1071953480082710663),(1693,9335115465721481019580),(1694,130307900006575),(1695,132506923581615),(1696,8265100726655300206736),(1697,12987016787981905813536),(1698,1139516821147680944),(1699,8892285521560991825967),(1700,139104932995265),(1701,136905372827824),(1702,12765628834750780792858),(1703,8892285521561663324305),(1704,8191345281055680061597),(1705,13355929156955920621615),(1706,74962256325243358967939246),(1707,8043735295270669844679),(1708,936828446482432049),(1709,6863017556168821358738),(1710,75264413939122028403941555),(1711,139104060145757),(1712,1121524414548639938),(1713,981896331680506002),(1714,1121502422638190768),(1715,136355549880529),(1716,1121523865061171383),(1717,9298212923638247186507),(1718,1080981022584717456),(1719,927825092632322126),(1720,12282355882),(1721,8929233021562488823895),(1722,15772401839),(1723,1071960627445366959),(1724,130857655730351),(1725,16616688747294723640189032772942249990),(1726,132506252353583),(1727,1121520015226929305),(1728,1818799),(1729,8855364996965891448886),(1731,2028448957264014187368892887875590),(1732,113261912653878),(1733,12987016787981637378080),(1734,67707852726712808970059920),(1735,37783211921949165929889821),(1736,9150454358654328373400),(1737,1932097572630626336),(1738,15827869418528436387869),(1739,9298086833846011830353),(1740,7600761199081552486428),(1741,981899631557959818),(1742,616567590699996018531475071121),(1743,309519165923789313519502458912),(1744,13356005721448725102634),(1745,1117024664956977318),(1746,1071962825998852256),(1747,936845490255011985),(1748,133606502391985),(1749,134700376170642),(1750,114363102445643),(1751,106115221422237),(1752,101167352135855),(1753,15033327712),(1754,16242180192),(1755,13355924648408021327914),(1756,16174768303),(1757,981870491076845706),(1758,4612208486017445404701),(1759,128103306305670),(1760,1013430877135913114),(1761,1121528811319943351),(1762,846779546229465235),(1763,73753441096000287909798044),(1764,9298276039463032807607),(1765,139104395952316),(1766,1139547061408899260),(1767,130304745889970),(1768,1013430876397756576),(1769,103366643826731),(1770,106115422945455),(1771,1558357077675171866),(1772,8043694750228364476572),(1773,15101190319),(1774,1022431478515581095),(1775,126039704146252481790967868),(1776,102815746990234),(1777,129758144315562),(1778,1094478076094898346),(1779,1094477526137757831),(1780,18777373889419200718953653516160606242),(1781,130854434496678),(1782,1071957328440713351),(1783,1139547061408858300),(1784,102816283967549),(1785,102816619552907),(1786,76472860120873839417770122),(1787,136903225057464),(1788,9298262511619103187123),(1789,123710024581167),(1790,828762948696760467),(1791,1058470170803429546),(1792,1139547061408465073),(1793,1071985919098495146),(1795,1135044011537268920),(1796,1843407),(1797,1099011912291991699),(1798,103366643802259),(1799,119857236893723),(1800,136905574195384),(1801,132504104698040),(1802,133051108499480),(1803,1139547611231748280),(1804,32342160285471893740584982),(1805,1121528813534494894),(1807,12215058455),(1808,133054732877902),(1809,119860592590865),(1810,837755298705260571),(1811,102264782405655),(1812,123154966257689),(1813,102264245534767),(1814,16242032718),(1815,119859855179931),(1816,1288061932712206361),(1817,1058448729051619463),(1818,123159127523375),(1819,1360181098931675174),(1820,11806425149670160719904),(1821,1441187618913443865),(1824,41875225666782005104206695762565955729),(1825,1008928926775115823),(1826,9002857852875968266268),(1827,1982519),(1828,7708187234437712904646561622360096),(1829,109412398870107956040917039),(1831,102266796662923),(1832,68010268680585698883141777),(1833,589316285113278448538756702378),(1834,138555110088899),(1835,1094478076094898315),(1836,1099011913835569335),(1837,106115489857681),(1838,14630723674),(1839,12214755414),(1840,130306087846033),(1841,9664380975),(1842,11678122070),(1843,856725539215251855660305530939),(1844,1071985915810103351),(1845,123315045737123898500644930),(1846,8781708649257690808459),(1847,36271648855093903228305442),(1848,13825130543),(1849,1071959527598186635),(1850,6899789433930282745942),(1851,157240296472602),(1852,129205167120559),(1854,15772442679),(1855,136355214286934),(1860,8597119597583875178641),(1861,702630267856855126),(1862,7674638254519522304136),(1863,14020088512499308765244),(1864,130853629149233),(1865,13825130513),(1866,136905372336299),(1867,16241836118),(1868,68010268581477917295583377),(1869,8892402629996791070865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2535828,get4 s2535828 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2535828 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ac3488be917a5 0x1c2619588fc84ef 0x183c2ac85d31abd 0x1c7c3908a491346) (w 0x1a3c1fc8c3c8f13 0x27a431d86751a4e 0x10c43c483370576 0x934384826311ee)) (q (w 0x229405488fd117a 0x1c26054870893f7 0x1a3c5b1c63b12f1 0x2f865f08632976b) (w 0x23c44fd82610fb1 0x23f41958c9d0a72 0x2c042b949fb8152 0x4a406180ee983b))) (q (q (w 0x2ed447e4cc5824e 0x10a46f44ccf8152 0x361669389789a5f 0x2f8225dc4bb0e61) (w 0x26241234be19436 0x333c6c286870c06 0x2a447e89fb0e12 0x10b42408a6a93f7)) (q (w 0x274c06c80dd007a 0x23c458487890852 0x1b2441d88f31176 0x4c40b381690e32) (w 0xc1419a871b0d86 0x28c23e874c8903 0x23bc02e8b711296 0x272c29187d9070a)))) (q (q (q (w 0x5a40b38481037e 0x26bc3618c9d0a06 0xcd438c871b0d92 0x23cc116826311ee) (w 0x23f430e8873117a 0x4c445283050152 0x93444689fb103e 0x37423e83aa80bb)) (q (w 0x2c245b88b6b01b2 0x59c46e838511de 0x1b0c4e489cb0a46 0x1c6c24086c9135e) (w 0x327419a85030e32 0x174116826311ee 0x22f441d88f3049a 0xc1405488fd10e6))) (q (q (w 0x27ec40f8131114a 0x180c542405d911a 0x122c27285408147 0x1a341fc86970c66) (w 0xeae3018b63176a 0x18ca240c5ad1c2d 0x18ec5d549c989ca 0x26443b1897916e2)) (q (w 0x2ed4281852311de 0x28c1d586030262 0x27ec40f830500ba 0x229405488fd111a) (w 0x252c5f086ca80bb 0x140c29788ef0286 0x22343848b630d1e 0x17470f80a911fa))))) (q (q (q (q (w 0x1b2438c8e3a8147 0x207c18281311342 0x223402e87fd0146 0x25a02ec8a510e6) (w 0x142c5b840a38066 0x1c2609882e88757 0x23f474b89a512f1 0x17447c49fb8152)) (q (w 0x21cc446827504f6 0x11dc1ed8a6a80bb 0x36406e80451757 0x2dac26f85570ab2) (w 0x1b443b089a31296 0x23c40a182e90e1e 0x2f4c29c88ef070a 0x20ec47988bb0a5e))) (q (q (w 0x299a5f0c503117a 0xf434c4a678262 0x1a8458480d901ba 0x1c3c36286d102d2) (w 0xccc15f82bd05d2 0x21cc41d88f31176 0x299c0988503114a 0xaf64398be1103e)) (q (w 0x36406e80431755 0x2dac26f85570ab2 0x26bc4d1818705da 0x1c6439086c912ba) (w 0x26cc5b546c58286 0x1a64021804505da 0x50c0c380d901ba 0x155c23084c4808b)))) (q (q (q (w 0x1b2450d876909be 0x27fc47c80450d96 0x134c35081d90eb2 0xaec4f482c3057e) (w 0x21cc41d88f31176 0x22940a1838501e2 0x6c422880a281bb 0x96412d87d911ee)) (q (w 0x23cc45d80450d42 0x10ca022c24d1076 0x1d2c1058259075e 0x1b6c37581d91716) (w 0x11dc1ed872f0e62 0x137c2ab85590096 0x286c3b482ed16d6 0x11436586c9136a))) (q (q (w 0x50c36280dd066e 0x14e4477838511e2 0xc0c40f852f17a6 0x23cc45d82bd060a) (w 0x8ec43988bd1076 0x7b2022c503114a 0x137c154855708ee 0x1da463b833707b6)) (q (w 0x1b143818a1b0d52 0x2ba436586cd0d92 0xe1447881431296 0x14bc5e9853911de) (w 0x22f441d88f31176 0x38c2025c2c10a06 0x207c18281310f6e 0x1143fe8e1f0096)))))) (q (q (q (q (q (w 0x21cc446805d13f6 0x11645280a911fa 0x12e15d8a0113d1 0x207c29c832b199d) (w 0x23c405488fd031e 0x391c4528045033a 0x12540c1404590e6 0x15d42648d3680bb)) (q (w 0x18ec34740a38ae6 0xccc14f82e881bb 0x2a419388fc83db 0x10c4381420b808a) (w 0x6dc47787d90286 0x344a15ec5030a5e 0x108c31d88dd1312 0x4c472f870311f2))) (q (q (w 0xb5c70f82bd103e 0x97c1058341067a 0x23dc44688f11772 0x140c02289791a92) (w 0x82e05488fd13f6 0x97c1a085631b01 0x2a447e820b064e 0x392a022c9fb008a)) (q (w 0x2a612a83070c3e 0x80c11f82a51319 0x89474b8a1111ea 0x215c43982bb0462) (w 0x934629871912ae 0x2ae2105c8a5033a 0x1a044ac85d30832 0x384433c86370956)))) (q (q (q (w 0xb9a15ec8f71442 0x7fc161c23f054a 0x23d42fd8e7d1c06 0x268c10582bd0152) (w 0x255c4ae8a550f76 0x314c38c871b0e42 0x21cc47988bb049a 0x67447e830710ae)) (q (w 0x12ac5aa420b914a 0x106434089590c6e 0x352c2fa861b0ba6 0x30a2219c8f71442) (w 0x17ec73e801f0cd6 0x268c21980a911ea 0x1c6c3908a550f76 0xaec1998e970e32))) (q (q (w 0x215c43988f31176 0x1186452819d060e 0x187e33c84930f39 0x23dc5108e110bea) (w 0x2c6473846a9917a 0x18dc341850911de 0x2a447a8e7d003e 0x1c6c7238a550f76)) (q (w 0x1aa412a8c530e32 0x6744bc820b08c2 0x21cc47988bb11e2 0x23f4452830710ae) (w 0x11862a58e708417 0x17ec73446c5880a 0xb0c0ff820311ea 0x314c38c895712ba))))) (q (q (q (q (w 0x23f4183885710e6 0x215c45286c5049a 0x1bae022888d0416 0x288422385f51a29) (w 0x29c23a5c8bd11ee 0x39f4508801f0ba6 0xb0c0ff820311ea 0x1c6c4ab895d0f76)) (q (w 0x1d2c12a8c530e32 0x1b1418388731c8e 0x23f44bc88a50dd6 0x114446820b10ae) (w 0x1b162d886788417 0x1bae4ab895d0585 0xe4a3a5c2710821 0x20c46e85fd1cce))) (q (q (w 0x50c477812b117a 0xdc41de8b1e8eb3 0x20c46e885d0f3b 0x39f42fd801f0c7a) (w 0x21cc0228857117a 0x23dc51084108f6f 0x1de439f83b49367 0x2a640ea83dd0a12)) (q (w 0x27bc3dc8e4b0b7e 0x2aec173870d12ba 0x9344d985d504a2 0x237441d88f31176) (w 0x392c696860c8e7f 0x27bc13589b30baa 0x8fc16181db0e1a 0x1bac3cb88dd0c02)))) (q (q (q (w 0x75466383928587 0x50c62088ef0ef6 0x26d43c382eb0256 0x180439f82c30de2) (w 0x20c03a88dd0fb2 0x1edc47a807b00fe 0x215c45e883b1176 0x82c44688fd008a)) (q (w 0x2f02161c8730c3a 0x175430643938276 0xe4c38082a88e7f 0x94470f86a11576) (w 0xcec4d982bb05ae 0x23cc45d823f049a 0x26ca19dc8731076 0x1c344f7826b1c96))) (q (q (w 0x1c941c981d505da 0x22ec15281dd0d42 0x237403f883b11e6 0x1c0603a87d90106) (w 0x1c9647b82711365 0x1dec3518c4104f1 0x1c9472581d50ef2 0xcec37889b50f0e)) (q (w 0x23743ec81b70e02 0x1ec03f808300ea 0xc2c40f87b711ea 0x22ec1618301061a) (w 0x11442b88731076 0x1874105888d11fa 0xdc42d88c2884f3 0x17ec31e8cd90587))))))) (q (q (q (q (q (q (w 0x80c47a8e7d003e 0x223445e827903fe 0x23c4022885710e6 0xc2e1c986a084f3) (w 0x21cc4bc82791c8d 0x17445d68aac84f3 0x1742380c54b0677 0x18040e184431446)) (q (w 0x1d446e87d90a96 0x215c4bc88bd0106 0x82e022820b04f2 0x2ab213cc5d31a95) (w 0x1c962ba85770a6e 0x93412a8d4b11ed 0x80c2de823f0ba6 0x1ede2bd857f11ea))) (q (q (w 0x1bae37587190661 0x291c24485e906e1 0x23dc2fa8b551a96 0x80c375824d04aa) (w 0x283c3198e7d11ea 0x18ec45e8275053e 0x21cc73e8cd6853f 0x2d544d98c3a93d3)) (q (w 0x23dc51087d90bea 0x1edc126825504a6 0x1c3437989ef047e 0x27a447a820305ce) (w 0x18ec43988bd053e 0x352c1bf87fc8f6f 0x1c6447b8bdd16aa 0x1bac4ae824d04aa)))) (q (q (q (w 0xa8447a820305ce 0x18ec3db829f13d2 0x215c439888d117a 0xa7e478820b008a) (w 0x391a150c64114f1 0x335a14fc873053e 0xa7c4bc437f8afe 0x364c3c5429f914a)) (q (w 0x23d43fe8d53035a 0x15ec2bf84ab187a 0x14bc2d88b370ce2 0x140c29d8bd30a7a) (w 0x18ec69380dd0ba6 0x391c29dc8f1117a 0x25e4182881f0602 0x21cc44688a5053e))) (q (q (w 0xa7e105804510ae 0x20c46e83c7163d 0x1bae2bf85fb10ae 0x12ac2ab80890aa9) (w 0x16c43c586711346 0xdc46a98231046e 0x140c1fc848b0ba6 0x15ec193868f1a4e)) (q (w 0x18ec45e8a0f0c66 0x174c693408991ea 0x27ee2bd83271aa6 0xdb41b78ad715a5) (w 0x288e05e82869403 0x27bc4fd8a678c5e 0x18ec13a82e70e1a 0x82c1bf88f50406))))) (q (q (q (q (w 0x2240228857111a 0x82c478829f06fe 0x25e4446804510ae 0x1a8a386c8731c8e) (w 0x764538c07f00f6 0x23cc45d823f04a2 0x9466a488f71076 0x23d44fd8a67141d)) (q (w 0x215c446837f0c76 0x25e414f820b008a 0x391c13a808893f7 0xa4404d8250941f) (w 0x1c1404482a9050e 0x23c450782ed030a 0x27a447a82030d5e 0x391c4fd878d0dee))) (q (q (w 0x1c344bc820b10e6 0x22340228857053e 0x4dc09a86a28113 0x76436c8713062e) (w 0xc240a18e44826b 0x2240ef81dd026a 0x80c3578a0f05da 0x18ec4fd88f50f1a)) (q (w 0x22ec4bc8e4713d2 0x21cc446883b11e6 0x82c33d804510ae 0xc0414f832d11e2) (w 0x17cc30c40898e1a 0xcac72241358bba 0x19ec0988143103e 0x14e440f41378c76)))) (q (q (q (w 0x776180830501ba 0x77443982a50f6d 0x17ac2d98b7a83bf 0x18ec45e84d10ce2) (w 0xb0402587fc84a3 0x23da025c8a510e6 0x38ec12a87fd04a2 0xba44ae87190662)) (q (w 0x4dc0ee804b03be 0x223472388a510e6 0x82c022885710e6 0x2ffa022c9790112) (w 0x2ab4635404b85ae 0x349c06e85ef1396 0x82c31d88bd064e 0x11602289790112))) (q (q (w 0x4de69185810b3d 0x2a6a022c0451d2d 0x35c20eec5090286 0x20462041df83fe) (w 0x77c4c6420b830e 0x82c06582b904ea 0x153446e84bf1cd6 0x79428488ef1b02)) (q (w 0x1c8436489a30cba 0x22ec0ce83330e32 0xc1c478883b11e6 0x94602288fb111a) (w 0x92214fc79706e9 0x2a447b42a584c2 0x22ec5a88b9f11ea 0x33f2054c88d11e6)))))) (q (q (q (q (q (w 0x263432f82750af6 0x23bc37588f50406 0x23ec32e85030a12 0xccc38c825110ae) (w 0x223447e8307033a 0x153473842a991e2 0x142418bc8ef0613 0x23c40ce82a90cba)) (q (w 0x215c47d888d060e 0x25d2128c8fd04a2 0x192c47c42a9875e 0x94647d8251097f) (w 0x18b427f80571ae1 0x39c6558d05029a 0x15340f28caf1b62 0x142428d88ef103e))) (q (q (w 0x360434a865d0a06 0xaec4468307117a 0x11447d82cd0ffa 0x23da32fc8f1033a) (w 0x2e7c52a88f5053e 0x237433180a916a2 0x197c42b86970c02 0x94447888fb033a)) (q (w 0x1424477830911fa 0x67432f88570cba 0x223447e830711e2 0x23ea054c8fb04a2) (w 0x12fa128c8f90c96 0x772054c8fb0152 0x25740eec14313ae 0x231a14fc7190e36)))) (q (q (q (w 0x1a0c3428c4507be 0x2dac26f85570ab2 0x26443b187730f86 0x50c14f8c53049a) (w 0x28342a688ef0a12 0x23f418388bb0c0a 0x18740548659111a 0x330a184c8f1033a)) (q (w 0x2c5c2ad86370b4a 0x1eec52489a30d02 0x108c38d871f0e42 0x1f64134861887bf) (w 0x23dc20c84250ba6 0x1eec6a185590d0a 0x197e39089a30e36 0x1b72375c6951af1))) (q (q (w 0x934308839106c6 0x23dc211855b0dd6 0xa7447988bb130a 0x1c7c524861d0cb2) (w 0x144c28b87211346 0x1ff2382c6950cbe 0x31040bf80d10362 0x1f6403482350416)) (q (w 0x107c21286191cd6 0x20ec47988bb0832 0x4ac28d881f0a06 0x82c0688c408e1b) (w 0x2c32105c4c11cd6 0xdc42e986190896 0x18dc31e85b30d02 0x1ff416a86750cf2))))) (q (q (q (q (w 0x1c342ad84ab0416 0x23cc45d82631866 0x1b2402288bd1076 0x1c6c3dd871912ba) (w 0x223432f87211346 0x23dc2ea83de8417 0x82e38288f50416 0x223447e83070666)) (q (w 0x23c40ce80450152 0x360434a830911ba 0x1a54105804487bf 0xaec30386a88417) (w 0x36041058c53049a 0xc1c054830911ba 0x2234478819d11fa 0x1d5c262465f87be))) (q (q (w 0x308c34044c58db6 0x314c12686ea8e0b 0xc2446e8d810416 0x23c40ce88fd060e) (w 0x266a375c0a9111a 0x19e433984ab0c6e 0x23d42ea87a70b4a 0x197c47b84230dd6)) (q (w 0xf7c15d820b18a6 0x23cc18488dd1b02 0x223447e83071076 0x67430e80a90cb2) (w 0x8c42e6420b91e2 0x2a442df4309844a 0x295410185d516d2 0xc1c12a83350e32)))) (q (q (q (w 0x313420c8cc087bf 0x1c644d787591622 0x95419a871f1492 0xf1c2fe819d060e) (w 0x23bc1ef88f50bfb 0x23dc12a8335053e 0xc1c47988bb1556 0x23c40ce888d11fa)) (q (w 0x1aa232fc20b10ae 0x314c15d824d04aa 0x1534477829f0666 0x223447e83070cbe) (w 0x215c478819d0152 0x17b461a429f8416 0x353a32fc6190c36 0x1c3632f86eb8896))) (q (q (w 0x39c23abc02d1d19 0x82e1058857053e 0x1f6214fc20305cd 0x2e6203cc07904de) (w 0x1d6617582e7014a 0x1c843dd89a30579 0x268c21942bd8e36 0x23c438d87210f76)) (q (w 0x1e9e3038433860e 0x1e9c19982bb0d51 0x223447e830704c6 0x1e9e30388570152) (w 0x25844778b191d25 0x274447882610fb2 0xccc10987211346 0x223447e83070576)))))))) (q (q (q (q (q (q (q (w 0x1e9c47b804510ae 0x9d40ef82e68f6f 0x1c644ae81e50566 0x223447e8307066a) (w 0x93450a41df808a 0x215c3db81df118f 0x16944c941df808a 0x1c7c524860d0f6f)) (q (w 0x1144468307066a 0x1754105858110ae 0x23dc47e81df11ea 0x11442b88c70f4e) (w 0x82e1378e6283bf 0x1e9e47b88a503be 0x1e9c05485e11a95 0x2bd22f0c8a511ee))) (q (q (w 0x1fc03d80a10852 0x30145b58d4305d2 0x1b2428481431296 0x268c38c89af12ba) (w 0xc1c12a83350e42 0x231e1e38e708f4f 0x16dc3d385fd11dd 0x20ec44688f111fa)) (q (w 0x22940ef85e11ce2 0xccc10584328bc3 0x223447e83070576 0xcd2219c8f70152) (w 0xaf618388f1057a 0x10cc15e824d0d51 0x77c44680a911fa 0x22ec2f088f507be)))) (q (q (q (w 0x23f4478888d11e6 0x23da054c8a503be 0xf7c56541df8bea 0x2a4301885703be) (w 0x23c444688f31176 0x22940ce88a511fa 0x2b8c17440a991e2 0x1b244ae894b03bf)) (q (w 0xaf60a183350e32 0x23dc02282631429 0x17865f48d3a8867 0xcdc33186651061) (w 0x9843ec84310cc2 0x11447d8a15049a 0x215c21988f1114a 0x1141098d708bfb))) (q (q (w 0x3741d08bd28cc3 0x1842331c9ff1c2e 0x10c42c08a490f6e 0xcdc3ec8d270e3e) (w 0x9341308231045a 0xaec0f28249008a 0x20c43ec46a9808a 0x385c13084ab0b4a)) (q (w 0x2854145824d13fe 0x17f433086a903ca 0x23c402288570866 0x3732219c0a9114a) (w 0x17746d485fd845a 0x89c73f8a7e8cc3 0x198409a8be91a76 0x2842330c8bd0bba))))) (q (q (q (q (w 0x368c2f281db1c6e 0x1c644ab84bf0afe 0x198447b825512de 0x1382330c8fb0576) (w 0x25744d782eb16ba 0x207c18283350e32 0x1e6c5e988ef15a2 0x34ea354c503117a)) (q (w 0x284409a8be9044e 0x1e9e2ee88bd1b52 0x163c14545fd8bfa 0x2fa469d822714fe) (w 0x1e9c2fe8135176e 0x198402288bd0bba 0x4d645280a90866 0x31f4214842d0975))) (q (q (w 0x268c38c86670aae 0x1a4437a89570a06 0x76c0ff8227047e 0x15fc2f28da31422) (w 0x223441d88f31176 0x12fc47b825511f6 0x2a445288f1026a 0x1d6209ac8fb0866)) (q (w 0x1b9438c82cb12ba 0x9da25dc203066a 0xc04182881f0416 0x23cc45d861d0976) (w 0x11414e88bd1076 0x23ec25f888d11f6 0x16bc228861a8417 0x17a431f837084ef)))) (q (q (q (w 0x207c5e986910d1e 0x114645e8301060a 0x23bc56885030551 0xdc431f85270d16) (w 0x1114225832b11ba 0x11442f586191a76 0x9dc4468203117a 0x93412987d9097e)) (q (w 0x82e47a88fb0416 0x9de12a864b0975 0x174c3328c910d21 0x268c38c8d53066e) (w 0x1bc437a89570f0e 0x1dec37181d503c2 0x187410186a70daa 0x17041bd8dac8553))) (q (q (w 0x368c348857b17a6 0x169c46e81db0ba6 0x292420c8423047e 0x1c7c3c4895714aa) (w 0xaa416583370e32 0xc0412a8203117a 0x9dc182881f0606 0x11414e88fb11ee)) (q (w 0x22ec479883b111a 0x4d447a820b097e 0x2a447888a511f6 0x1e446e41358866) (w 0x290c32088bd14f2 0x22f42ee898f176e 0x187432b40798b5a 0x2942ce86a50b02)))))) (q (q (q (q (q (w 0xbac17381db0032 0x255c4ae8b69047e 0x82e10183350e32 0x82c12685eb1a95) (w 0xa74446883b1176 0x23d402285ad0cb2 0x2cac150869284ef 0x166c2f58ab917ce)) (q (w 0xc1440f853b0b02 0x16b403c82770602 0x284203cc88d117a 0x223213bc5e5044e) (w 0x23ba150c81f0262 0xba431283ab118e 0xcac528881f0542 0x25744d7827711f2))) (q (q (w 0x223418083350e32 0x1e447b825511e2 0x2a421988a5026a 0x10c39c8b6a84ef) (w 0x12f40ed88ef047e 0xdec3fe85a115b6 0x10a433c88dd05aa 0x12ac4ab89af0846)) (q (w 0xcd44e987190f12 0x954022888d11e6 0xaa62d883850b6e 0x804172873909c1) (w 0xdec2d081db047e 0x10a42ab88dd097a 0x255c4d789a30846 0x1ff438c87210f12)))) (q (q (q (w 0x23cc15d82d5066e 0xe1412a8045111a 0x375c2e642018b62 0x26bc11f81ff05ca) (w 0x1dcc3b481db0dee 0x12ac1ca85570b42 0x14bc47782010cf2 0x16c41548305103e)) (q (w 0x179434885030d52 0x23c444685b704ee 0x4d403c88f704aa 0x80621988a50152) (w 0x108c40f81390769 0x184419585c10bae 0x1cb42d286230c1a 0x1a8c34f873d0416))) (q (q (w 0xbac1738019014a 0x29545b48a49047e 0x1c6438f895712ba 0x20ec45d8301066a) (w 0x9540228659053a 0x9de44688f50406 0x188c2e081430769 0x1a8c34f872d0e7a)) (q (w 0x6405285d70846 0xbac173860d0c22 0x29545b48a49047e 0x1c7c2d2895712ba) (w 0x95419a820b0e32 0x326c4cf420b8406 0x10641ff81b1077e 0x156c5e9806f0fb2))))) (q (q (q (q (w 0x30ec26a83710a8a 0x19e432084ab072a 0x1c6419b82bb0ce6 0x8fc37a89571346) (w 0x16742cd81db03d2 0x95402288f1117a 0x2f52154c07911ee 0xaa645e82a90b62)) (q (w 0xcdc30687271cdd 0x255c4d187190f2e 0x30c414542cb8dea 0x16742d2860d0f42) (w 0x174c165823f03b6 0x207c29d85810552 0x9dc10583050606 0x95410088f50406))) (q (q (w 0x4d432c807911ee 0x20ec47988bb0866 0x23c4022829d111a 0x19e203cc0a9114a) (w 0x4d616a85b109a6 0x2294478819d00f1 0x806301885680f3 0x804105c6011ce1)) (q (w 0x2a6a03cc0790403 0x79415242778a22 0x1dc04187d910ae 0x1e42a588dd008a) (w 0x7fc64340798d2e 0xaa61d78a86854b 0x215a1d5caad0ae5 0x80403c43b58106)))) (q (q (q (w 0x28e0df80a280f3 0x60a100c2691429 0xfc664443380d2 0x1a1406680d107d2) (w 0x1eec584816905d6 0x1dac36986c70d5e 0xfe098830d0ee6 0x396a228cc9700f1)) (q (w 0x12fe03c84bb864e 0x149e32686511261 0x1dc451453b8502 0x9240f187a88b4f) (w 0x153c03a88650afa 0x1dc475457d948a 0x15f6326857d0a9a 0x24122dbc0750035))) (q (q (w 0x155c2a2850904c6 0x17f610d8c0c8baf 0x39c311c6510ee9 0xbf41408241056e) (w 0x1dd2312ca4505f6 0xad415b828103c6 0x61c26f80cb08c6 0x291428486250256)) (q (w 0x153413188e68c4b 0x15142ad85d7084a 0x26e42a68a3a8baf 0x29142fe862500ee) (w 0x1b4c4d7822d12da 0x175e2eb87730ed2 0x86c312c14b1bc1 0x25b42eb89bd0cc3))))))) (q (q (q (q (q (q (w 0x15f62be85b7148a 0x29144b686610f51 0x25dc2be84b30b6e 0x1f9a2bec1890396) (w 0x15f62be85d78c9a 0x602330c31f13f9 0x199e6f086658452 0x19860e586610b6d)) (q (w 0x23aa333c31f0ccd 0x155c2ac84b3084a 0x1aa632688b28d17 0x175c2be866112ed) (w 0x19861308a648afb 0x257a371c4291751 0x1afc0a2477b87ca 0x8ac17e41458d3e))) (q (q (w 0x149a3d3c2350d7f 0x2a6c36547a995d6 0x32c0a981871212 0xa046f382b50022) (w 0x1ea4293812b11ae 0x24d4416851b0626 0x29140d881890c9a 0x1ea62be89770d52)) (q (w 0x36c1f2803d14d5 0x4ac0c3816901be 0x25dc2938281170a 0x1b2436189a30ab2) (w 0x1c6c39084b1095a 0x146c18989470e32 0x22cc49a882d15e6 0x193446a891f108e)))) (q (q (q (w 0x15f40d887a90576 0xc7c17d403d8312 0x1ea603b88e08afb 0xf44fa47b78a9a) (w 0x1b2c3dd8e48807b 0x6a42bc6c90ed2 0x15343ed48658492 0x2cba463c07519b6)) (q (w 0x257e5878557094e 0x257c24f84a30b21 0x33c44c6c509130b 0x2ada4c7c12b029e) (w 0x85c218896117da 0x142433c85ad10fa 0x264408886649323 0x1f3c0c4831f05fa))) (q (q (w 0x3212332ccf10362 0x264632a87cf0a9a 0x2644332810f0ccd 0xf40c48655131e) (w 0x6a087c9eb0362 0x61c03a80cb195e 0x1d0c3ba46658256 0x266e14089918ca2)) (q (w 0x26424e8c2d5148a 0x39c05b858315ce 0x52c4e882b50566 0x199a05bc2d5148a) (w 0x44616a86750222 0x4446fc80c50ccd 0x43c01e80b70afa 0x43e2bf8cd8816f))))) (q (q (q (q (w 0x21fa088c5e70b99 0x61a4e8c6550ca2 0x257c18984a310ae 0x275e32a8cf11026) (w 0x1dea4f4c0830035 0xccc0b4829303ea 0xa4e1808167066a 0x1c3400d8255125d)) (q (w 0xc0419a822d048e 0x340400d477b85f2 0x2040a249fb8106 0x4cc4eb414580fa) (w 0x275e409851b10ea 0xcd462281f513e5 0x1dac39187bb15e6 0x2c9c43e8d430ee6))) (q (q (w 0x19644eb854d10e2 0xc4c28d883310f2 0x18b400f49d79026 0x19544eb49f38c56) (w 0x2dc01e80f10312 0xa6c097816a93af 0x178c5d481870d66 0x1a0c1f186510946)) (q (w 0x1eec4d185590d0a 0x1c6c39086c90d86 0x2bcc25884ad0e32 0x204c28d8313128e) (w 0xaec32a887910da 0x6240e5808513ae 0x5ae05b803d0cb2 0xf8e11a822d1a95)))) (q (q (q (w 0x20aa0b5c16b13d5 0xc4c6f289d78ca2 0x377c38d4a0d8602 0x283e5f283350956) (w 0x1944251895f120d 0x61c06582b50502 0x55c0298a0d10ae 0x2836095854d149e)) (q (w 0x20743ca896d13d1 0x266c15a4a43948a 0x291442b81870196 0xc4c28d812b05aa) (w 0x28342a781531486 0x6244cdc2d5148a 0xbec14089d6941b 0x257a521c3010626))) (q (q (w 0x241c09981870946 0x290c4eb88570ca2 0xb540c4854d149e 0x28b2521ca0d15d6) (w 0x264447489e90436 0x290c16a8a450ca2 0x24ca506ca0d15d6 0x290e1408a2d8ca2)) (q (w 0xbe407380531379 0xa4a533ca45056a 0x15642ab84750962 0x1c643b4877b149e) (w 0x1b2400681530d86 0xbcc0c389bd0d96 0xad453380cb01ce 0x236416a8a450312)))))) (q (q (q (q (q (w 0x4ac41788491242 0x28345218a0d0396 0xa4c5758a2c8527 0xf405b816b141a) (w 0x5ae10b8110816f 0x2772149cce90035 0x52c33342f3816e 0xad407e80e7137e)) (q (w 0x282a07ec2d5148a 0x72c07e86678502 0x3f605b82f3007a 0x61c0298df110ad) (w 0x32c073812b137e 0x62433382b5170a 0x205c28d82d5148a 0x3f4333c8b50362))) (q (q (w 0x2de01e80b705e6 0x2dc07ec65510ed 0x2f14231891285e7 0x118e3658a1b1536) (w 0x25b44e08a070c49 0x291405b80750036 0x1896179803d05aa 0x72a3bdc6511225)) (q (w 0x189605b87dd0c4a 0x1a0a4b6c2810ef5 0x18dc0a987bb149e 0x61c33a89c10d96) (w 0x32c08480e70256 0x6244b682b5170a 0x208c18982d5148a 0x277648b88a90362)))) (q (q (q (w 0xbcc01e80b70c4a 0x2de03a87e2807b 0x1fa2179c65515b9 0x3754179462580ea) (w 0x1f9a521c2d7037a 0x1a2e34585570966 0x299e4168d9908f5 0x146c49a8d9708f5)) (q (w 0x25da23dc68b14ce 0x1dc40e468b9486 0x108c3f14a438f92 0x241a533ca8d0fae) (w 0x2a1e1408a7f8ca2 0x1f92546c6511255 0x370c5464a918ca2 0x2b22555c28112c2))) (q (q (w 0x199455dcb79044a 0x2a4455587730da6 0x6f40c48281150e 0xb44501466585a2) (w 0xa043328a2c950f 0x2aea332c68b150e 0x97c00d4a8785a2 0xbc46128aab99b6)) (q (w 0x280c2a681bd150e 0x199634582d10cca 0xf2543c0770fc9 0x375400d46658cca) (w 0x14ec5014acb80ea 0x2b6e0998ae095a3 0x1a2c168866515a1 0x2b4607e8665807a))))) (q (q (q (q (w 0x1f7456882d11595 0xf601e81bd0cca 0x23a2332c20f0b6d 0x19543e74acb80ee) (w 0x5b417e866515a3 0x199601e81cb02ea 0x23aa570c08311d1 0x5b417d4ae38106)) (q (w 0x13a45c24ae982ea 0x21c2586cae90a86 0x1534274865513f6 0xf433281b10a86) (w 0x27ee24b8df88ccb 0xa0416a82151321 0x5d417e866504fe 0x1f9a58cc03d02da))) (q (q (w 0x2c642934b2f80ea 0x199a58cc6650502 0x28b40e58665141a 0x199e58c86650502) (w 0x2c34333853b0cc9 0x13a455d4665807a 0x6cc345854305a2 0x281a332c03d0cca)) (q (w 0xadc17e801b03c6 0x4240ba816d00ea 0x277433a81cb0fba 0x21dc13f89fb05aa) (w 0x27d401e86650caa 0x5d601e8b0d0cca 0x150c333c7b70fb9 0x19940ba81b3037a)))) (q (q (q (w 0x125433a403d807a 0x2bc06382890c7a 0x1fc20bac2290302 0xe8426a41b38caa) (w 0xa2633a86730922 0xbf22a1c03d0399 0xbd40ba4665931e 0x1a2e01e81890cca)) (q (w 0x8540088381081d 0xd9c1f983ed0f6f 0x125c323853f050a 0xc7c34586650512) (w 0x153401e818913d6 0x328400482c287e7 0x14a432386290caa 0x8540ba82890a5a))) (q (q (w 0xfcc2a7814f05fa 0x150c330831f007a 0xb0e32a8c3882eb 0x25dc01e82d902e9) (w 0x5d401e81c882eb 0x19e42498df882eb 0x7621f9c5ad1c22 0x31e419b85438592)) (q (w 0x1c8c3dd8c4514e2 0x155c09e87730ed6 0x1534483850912be 0x194448e884511a2) (w 0x282c0c4801b15c2 0x199614086511266 0x202433286610399 0x5d414086511ae6))))))))) (q (q (q (q (q (q (q (q (w 0x20c3fd4175807a 0x1a2e03a87e48ccb 0x2efa4c7c0750fa5 0x262438c82fd0d92) (w 0xaec43e896f0642 0x128c31d89ff16aa 0x12ac32a89df13a2 0x1a5401e801b0312)) (q (w 0x27ae31d8b3693bb 0x157606e855d1a4d 0x2b724fdc50301b9 0x4cc4af4a078362) (w 0x33c450388130a16 0x15340c489dd0caa 0x343417c495f81fa 0xc8c503cae913bb))) (q (q (w 0x2ba610a82fc941b 0xb5452289910296 0xc8c4af8281161b 0xc8c5038695007a) (w 0x1732503c695007a 0x1a5410b85e51bb2 0x17ac30c4b198a9a 0x2da6099898496bb)) (q (w 0x20ac4838b6b8a16 0x15340c486511226 0x2e664af8281140e 0x332a5d5c3211409) (w 0x281c5cc8bab02ae 0x15344af82d5148a 0x398a4afc695007a 0x2e6600d8a078362)))) (q (q (q (w 0xa8c4a38c2f14c1 0x23c42858857030e 0x298640f83130266 0x1ec06c83e515e9) (w 0x2c2c0b4855900fe 0x1b0c4d1824b030e 0x1c6c39086c9135e 0x298415d83330e32)) (q (w 0x4cc478850b1076 0x283a125c81f0626 0xf961f988f704aa 0xc4c125887305aa) (w 0x2294200818911fa 0x23bc478881f0a16 0xc842ae43f38a9a 0x153472389ff0996))) (q (q (w 0x1aac3064a0f90e6 0x169412a896f14c3 0x2d5433885d311ee 0xc84723863b1a4e) (w 0x21cc50782bb0236 0x11dc262411b8312 0x286c3b484df0aae 0x1c0c36586c9085a)) (q (w 0x23409280cb030e 0x1a441f687b70472 0xf6421c85ef00da 0x19045c083710642) (w 0x19640c480f10cea 0x142c45e88f31176 0x9fc16a881f0266 0x1b609a854d11de))))) (q (q (q (q (w 0x236071869d0d6d 0x1b4c0c3807f00f6 0x155c587877308ce 0x142c078806d0956) (w 0x207c47c829d0266 0x22ec41d854d11de 0x26ca036c2810312 0x1b4262c8f704de)) (q (w 0x2e640e583f30236 0x257c47888a50036 0x624503824a80db 0x153447788a50802) (w 0xfce0958b848237 0x28141808857030e 0xad45be80cb133e 0x46c43982d5148a))) (q (q (w 0x6c0c488fd0a12 0x257c478854d11de 0x349c723411b80da 0x21cc19082f90456) (w 0x2df45d5899e8f6f 0x46c3db82d5148a 0x25dc036c95f00da 0x373a08dc06d0a76)) (q (w 0xc8458c453b8642 0x257e32689088f6f 0x20b24d9c06d0a9a 0x2b6a503c18916d6) (w 0x19345034a0f8a16 0x1b408d89b3141a 0x1b44fa8695007a 0x1976189865c8237)))) (q (q (q (w 0x1d43ec81b1103e 0x22940c488fd0a12 0x1b44bc49b391f6 0x6c08d8e62940f) (w 0xcd402d8d58941b 0x1b0c38c830102d2 0x1b2c3648419140a 0x3940c38703133e)) (q (w 0x624065810501ce 0x6c440f81330a16 0x150202dc54d11de 0x379431f822507f6) (w 0x14ec6e381190d22 0xa0402d82b50642 0x28340d8864b11f2 0x23bc47d89b3140e))) (q (q (w 0x1b408d88f1114a 0x37202dc54d0036 0x1e6c19a806d8602 0x8243d088b90e46) (w 0x169425584d30c1a 0x18ec2e9867313fe 0x2bbc27482fc820b 0x41208cc3210456)) (q (w 0x18ec08c410584aa 0xc841158c5a8237 0x46e34a803d0236 0x153a1fdc0831171) (w 0xc84693411b8236 0xf408d89d11367 0xf208dc05b0d2a 0x281e08d86950a76)))))) (q (q (q (q (q (w 0x283634884e905f5 0x272631d89c916b1 0x153c08d8a0713a2 0x46e02d8695007a) (w 0x1afa503c3211829 0x178432f46bf8642 0xbf425082250c82 0x178634a83210d7e)) (q (w 0x13a432fc3211b95 0x46c4bb45e18bc2 0x15c2e38bf48237 0x3743488a8909fe) (w 0x14bc191814f0d1e 0x194447444ff98fe 0xb540c481051513 0x4142f088e6820b))) (q (q (w 0x6c041801b1172 0x39c10a8caa820b 0x30f41b88033024a 0xbf406483fb05aa) (w 0x2834274852b092e 0x291427f86910d1a 0x6c082832105aa 0x72c71a801b19d2)) (q (w 0x46c16a8a4509fe 0x1a5401e801b0a9e 0x1afc6f7410580b6 0x46e19082fb0502) (w 0x20c092c64d11d5 0x16c27fc01b07f7 0x9546744105820a 0x2b424d80c88d7f)))) (q (q (q (w 0x108c2908d4295b7 0x2bd615181868a43 0x2c6649785091209 0x2e663f485090fb5) (w 0x2e025dbc31310ad 0x16c7384bb98936 0x24ba02dc01b020a 0x1502082c8290626)) (q (w 0x1cc2225c6190896 0x112a28ac5190a2a 0x12842f5865f092e 0x242a225c26f0d2a) (w 0x261228cc8210cba 0x1954434465d8286 0x2f0603a8b98977f 0x16c179c2f300f1))) (q (q (w 0x2efc32e8cf097ab 0x2f8632a881297bb 0x2efc678865d0a16 0x2f9e03c80fd0a9a) (w 0x16c0c48bd50362 0x2fa6041888a97ab 0x1e45ea82c30035 0x142c4c24bd580b6)) (q (w 0x25dc03c4bed8286 0x30362a68ce897eb 0x305602d8e2b0035 0x2da2611cb691029) (w 0x15344478c2f9a2e 0x2fa440a80790312 0x16c00d8c150362 0x231c5cc865c982b))))) (q (q (q (q (w 0x30ce2a6801b00ea 0xaf418080dd1521 0x194424087e49523 0x19742818a91152e) (w 0x6c0c48075118e 0xd5459b448185aa 0x27fc31d86630996 0x6242408c329523)) (q (w 0x30545ea805b00f2 0x9d44b98b088903 0x242c04e897390ae 0x240441e88bf1042) (w 0x30d65278a2f0cba 0x1b244ae81df1611 0x77e18283350e32 0x2bec4824c5b8262))) (q (q (w 0x6c1268255196e 0x15344108c5b0a9a 0xc0406e89d698b7 0x111457d4c79857a) (w 0x31e412682551052 0x316c32e85030a16 0x12040d88c3518b7 0x1e400d81890a9a)) (q (w 0x30545ea82d500b6 0x146c57e8b088903 0x23b440e86c91346 0xcd404187190e42) (w 0x146c6394afd945e 0x1a54476881d11ce 0x2bf657e82550106 0x77a63cc48109b9)))) (q (q (q (w 0x20c16a881d19c2 0x19446ce88e883bf 0x93404188e71172 0x6c40efc1df04aa) (w 0x6c0c4848118f2 0x30545ea805b00f2 0x30561958dca8903 0x31e646f81391039)) (q (w 0x32ec12a8afb1221 0xc1c63ec2bd049a 0x23fc16a8189122e 0x2d744884c7f8a9a) (w 0xaf41268cbb04aa 0x25940d88823060a 0x1a542a688ff18fe 0x2f5416a801b0312))) (q (q (w 0x38d402d84811122 0x27e2240c4810036 0x24225eac48100b6 0x193459745198a32) (w 0x3216326882c98ff 0x6c44af865d0a16 0x6c0c48bd518fe 0x1534240805b00f2)) (q (w 0x1e25eac48113ea 0x2f54240805b09fe 0x1a542f58bee8903 0x2fb440b4bd5888a) (w 0x1534453898f0362 0x1e400d8ce90312 0x16c24088851152 0xcd411e82ea80b7))))))) (q (q (q (q (q (q (w 0x19e211ec7210e1e 0x28142c144818b5a 0x2fbe1408de70e82 0x6c03a8ad10fb1) (w 0x29145f78b0c95a3 0x1d418f87d905aa 0x2b462a6801b15a2 0x16dc2ebc5d70fb1)) (q (w 0x2b4600d8cdb15a2 0x18ec4ff8c8b1cb1 0x1f6c5b587c8990f 0x6742a685b70fb2) (w 0x2b4600d8ad119b6 0x2dae1aa834f0b35 0x7c42e863d0f39 0x304e34a8c130afe))) (q (q (w 0x25bc73084190f11 0x15346784c918576 0x32de1378da69943 0xde4660c4650951) (w 0x1da421684290ea2 0x330e28485570a02 0x12b44fb842918c1 0x1cdc66184ab0962)) (q (w 0x4f42ea86990d4a 0x1424609898510f6 0x1fc436883310f2 0x349a39bc01b00f6) (w 0x220c1918a911922 0x67400d82550e6e 0x274432a8ca10a9a 0x31862228cb68e6f)))) (q (q (q (w 0x14245d280dd1105 0x1cdc43e4ba58a06 0x2e944c2818518c2 0x674650865513a2) (w 0x194c53181868e6f 0xb40474a6390e6 0x326410a82250022 0x324618f806905fa)) (q (w 0x324264cc06b0121 0x298c47a4c91917a 0xc0454888fd1826 0x1c644b783350576) (w 0x23bc0ce81870d92 0x318447b82550a9a 0x6c7238c910256 0x304c47a4a6390e6))) (q (q (w 0xeb62a688ef075a 0x30f421f85b1074d 0xc8c06e853d17a6 0x1eec4d183ad11fa) (w 0x1c6438d8721135e 0xe0453182a312de 0x52c0a3899f005a 0x318447b8c910256)) (q (w 0x67400d8e470ca6 0xe9e39b8873117a 0xeb64ff84cb0ab9 0x25bc4e982bb0602) (w 0x155c3b9872304aa 0x204c5d28b688abb 0x67432a89d119e2 0x16c56883a70a9a))))) (q (q (q (q (w 0x349c20c8e608e6f 0xaec190896f0f12 0x9542ae84ab13fe 0x1314477881f0a16) (w 0x21cc12588fd1c8e 0x16c1d3873711de 0x1534568819d0036 0x1954438424b92f2)) (q (w 0x92c2aec8dd074f 0x379c2c187408497 0xc7c5f747378502 0xc7c5864a63948a) (w 0x153416a8a6394c6 0x30f421c8090961b 0xb4073812700d2 0x8546f04ba585aa))) (q (q (w 0x267c648c14b1827 0x291458688bd174a 0x245d24b0d85aa 0xc040658948974b) (w 0x6741408bef056a 0x266c4c2890a9293 0x266e0958d25033a 0x2545f7c4190e05)) (q (w 0x252415a824d0196 0x15344cd49498502 0x241c5b4882a9337 0x266c5758b698ca2) (w 0x92c5868d25033a 0x266e2a6805b15a2 0x61c06583e50569 0x23f40998bb70626)))) (q (q (q (w 0x34944cd88ef103e 0xb542a6819d0036 0x16c568824b161a 0x266e2a68b6887cb) (w 0x1944483850b1055 0x266e2a6819d1336 0x286c26f807f17b5 0x61c38186cb085a)) (q (w 0xdc409183d90196 0x67433a864115b6 0x2321ecc50b0266 0x283c587846700fe) (w 0x142c099829d033a 0x23425583d8811b 0xec26282d501e2 0x207c09a88bd02ae))) (q (q (w 0x23bc47c883b1176 0xb545228c8711e6 0xc84574408d8a9a 0x2343a1899f07b3) (w 0x2c341f28c871336 0x6c02d82d5148a 0x2362a6824b15a2 0x39c1f2c1e91a05)) (q (w 0x52c73a4467805a 0x1d042338582898b 0x51c0a5854d0502 0x2b6e20c80909337) (w 0x266c574c52704a1 0x15f6140857c9337 0x266c2be82510a4e 0x1400381569337)))))) (q (q (q (q (q (w 0x2ede1408baa961b 0x257a4a4c19d1291 0x944692819d130a 0x254356872097b7) (w 0x3794180822d0666 0x349428c46ad8576 0x55c02689488a33 0x2526095854d148a)) (q (w 0x1ab6029804d0d59 0x416199896f0209 0x11142ac87730e46 0xdbc1ea840f0832) (w 0x39642bf85990c92 0x55c0728c5f0176 0x252415d8dc90d5a 0x67400d8d2517b6))) (q (q (w 0x2d4a356c54d0256 0x37bc730840b087e 0x1edc19085810896 0x55c5db854d0d2a) (w 0x102e2a686ad148a 0x2b9c21c83ed1bb9 0x39462f80bb0a82 0x14ec31f81570d22)) (q (w 0xc841408dc71756 0xaac6d145418a9a 0x15042c08def0a76 0x102c3db83210896) (w 0x266c2a686950d5a 0x16c568824b011a 0x1e9c10b85ca8817 0x12545c0444b8d2a)))) (q (q (q (w 0x39c5be8127023e 0x321440f4495805a 0x2f6c28c81330a83 0x15340ce8b850502) (w 0x2b44125808d1336 0x234205811b0816 0x894047408d8496 0x102e0168de100d2)) (q (w 0x53c46e857d1511 0x125416a81248a33 0x54c0a88a3a892b 0x2e141408a888afb) (w 0x146424a857d11ba 0x2b44125854f11ba 0x5e2046c08d00b6 0x92e18f82fd0452))) (q (q (w 0x23224ac0ef0245 0x1c0ae408d93d2 0x26344414519800a 0x42356c65519e2) (w 0x14fc1b383ed00b2 0x8b40bc817f018a 0x24404a802d044a 0x50c434494980d2)) (q (w 0x1ab632a8cf10d5a 0x26364dc865d1385 0x1e40ce854d0d59 0x23403c83a7011a) (w 0x33c44fd89849337 0x67403c832b13a2 0x2424fdc54d0256 0x2632568cbd30066))))) (q (q (q (q (w 0x2b424c6c009001a 0x140c4c68bd3087e 0x1a40bc817f0186 0x26362a6819d0656) (w 0x2632568c06b02f5 0xe9c03c82f313f6 0x23403c805b1336 0xdc42d9867885e7)) (q (w 0x20c179498d987a 0x30cc71542f38036 0x358a4cdc19d0036 0x25c24fdc3ff1936) (w 0x3141b849718172 0x103c11683970306 0x2fe44994b53812a 0x32c3288899120e))) (q (q (w 0xdc4062863d0246 0x2ede61e8419087e 0x2d4c5edc4970a7d 0x30f433c8675176e) (w 0x240a5a9c54d05aa 0x22fc485890507be 0x140c4c2888f1202 0x10e40888e6107fe)) (q (w 0x6c34a8c6116a6 0x1344cd854d033a 0x25c40ae8d6300a6 0x1e402d812b1c5e) (w 0x153417982d5011a 0x25c6284865c8223 0x3c4de89b91386 0x2d4e0ce8009001a)))) (q (q (q (w 0xdc421f80330131 0x5ec0bf80c5045a 0x30f433a8bdb00d2 0x30c4a4443f8a9a) (w 0x10e4034854d02f6 0x25262a68948976f 0x234448e83df1255 0x194449288991266)) (q (w 0xa0c386819d0036 0x390415a822d14a2 0xfb44a480c301ca 0x10fc1b78439176e) (w 0x15345a982d50d2a 0x1e402d81111336 0x28ea088c2f3011a 0xb540a681490e86))) (q (q (w 0x23a46d48094887f 0x194447285d30832 0x9541ef869b174e 0x22dc0ce801b11ce) (w 0x1694445830711c6 0x3140bd49498cf2 0x2522294c5291337 0x22e416a8c3d131a)) (q (w 0x252408a808e931b 0x28f40bf822d0e1a 0x10fc294898d0a5a 0x22e416a869500d2) (w 0x4442a788ed09ba 0xbcc046807900b6 0x190409a83708223 0x45616a8c3d0cea)))))))) (q (q (q (q (q (w 0x10fe195853d1695 0x3c4c84115822a 0xcac08a8a91001a 0x452195c54d05aa) (w 0x1e4088832b1172 0x6c04182f3011a 0x4440ce8be68223 0x1e400d82c3011a)) (q (w 0x308c44742f3811a 0x67461a8d25033a 0x67457e888a8657 0x6c195854d13d2) (w 0x2fb43e4432b85aa 0x6c71580750fb6 0x2052294c54d033a 0x316c0ce888f185e))) (q (q (w 0x67400d854d0a52 0x2fa400d452985aa 0x14a426e81df0a7b 0x6c08882f30656) (w 0x4460468079033a 0x193448489711269 0x15340ce81df93f2 0xcae2168d8685e7)) (q (w 0x184419b81fb0b55 0x1b3c3648a490e32 0x154c397894d0f02 0x247c46a84b10946) (w 0x14a648485070a0a 0x183419b81fb03b1 0x10b452487190e5e 0x253458386cf0d92)))) (q (q (q (w 0x211c48f88d5033a 0x252653b89268f03 0x1be40f7823f179a 0xcac3c446f9853a) (w 0x37c06d86f9066e 0x1a442e982cb0f02 0x247c46a83010606 0x141c2828143108e)) (q (w 0x140c294850b105a 0x6c0ce89090cba 0x1b945e6892681bf 0xa740ce82bd0576) (w 0x24b2165c84711aa 0xc0406f86910bd6 0xbcc07886510596 0x142c41685030036))) (q (q (w 0x1534484819d0cba 0x24b42228b5c81bf 0x1a5406f824d04aa 0x193400d82f318fe) (w 0x4445fa807913f2 0x2b8c00d40df811a 0x44406f84fe8597 0xeda046c08d00f2)) (q (w 0x1e9c30c40498092 0x44632588e881bf 0x1b244da871903d9 0x28144e041ed8d96) (w 0x194448987430502 0x390c00d42f3948a 0xede0468cf68657 0xc041db82d505e5))))) (q (q (q (w 0xbce04688f1122a 0x13fe16a8a6311e1 0xad40658463030d 0xb5448b8a4f12da) (w 0x118e51f882311fe 0x13fc2318c870ef5 0xb5452282f311e2 0xcac1db808d122a)) (q (w 0xe345d442f3811a 0x1a04307850f0a1a 0x1e9a231c6850c1a 0x32444e044ff8256) (w 0x143e16a8a45174a 0x53c2058c131381 0xb54522850f0a9e 0x63c4bd8823076e))) (q (w 0x23402d891505e6 0xbce04688f10c9a 0xc1c4fa82d518f9 0x452205c54d11fe) (w 0x45648b89f5118a 0xbcc448801b0816 0x287c3b7011a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,14794586003383372562438),(13,1425454),(15,9187577560622870315190),(30,623993719151244479538979348567),(31,58654720843010786032086032583292559376),(34,12483739734),(36,12175328513094859710491),(37,1121530462734917785),(45,8265145753303577272473),(46,66498926925102680015872140),(54,1139547611231649853),(60,12886425686),(67,1072111691360620170398830813226),(68,123157786050646),(70,67708074011062904478769217),(78,2535548817783202240660741470552093),(81,8302034753245873905809),(84,1135030264286101590),(91,131951059927087),(95,16616891588724640790009755555990806549),(110,1139547611231649980),(111,8892402614601078145178),(117,12215058583),(118,71939794188743398680805580),(126,123157516910679),(130,792357796324418850233786949664),(135,1094505567106998442),(136,133054732378190),(138,8264965590075619377248),(140,9335151509913206481083),(141,1139547057717436570),(146,136353266982990),(154,136902688039065),(155,133056477839526),(162,222853085791537283609668050962),(170,107214867234971),(172,119859250954395),(173,1013426478418354370),(181,1071985917689413819),(184,14832328853),(186,41875509635375061392716696427816558679),(208,7084252339176946802713),(209,11806208973588706598929),(217,100065759387672),(226,1139547611231617225),(233,34458075451054643992657938),(234,23757471843),(236,1819509228529057826),(238,1032536902406527520764768780347),(239,76171477202669177802514464),(240,91284746309640615218200616),(246,86742825904327642453377050),(252,1661881594719895584),(256,1085498364362350737),(258,2170465435547780508135207559380998),(260,34156139369260888915304480),(261,16039723055),(262,91284894117785883143168038),(264,873794546454290578),(286,129357461045743320324898842),(290,1071952929991475249),(293,842261101785858196),(296,16644980822),(315,1032515441575152628214060523546),(316,136905372336237),(318,11289920813158069854226),(324,9187577550176569983128),(325,1089973376754573478),(329,113262583988288),(332,517249969341432039186687935647780430217282),(335,11585037196439035723823),(336,102265051070491),(338,132502896386091),(340,109411771653779054783848495),(350,455617246170867498827846647840),(353,113261912186927),(357,136353267695736),(377,67708074011070052714094657),(379,6936818046012461760659),(388,130857655943345),(389,247607957310049706232072331270),(395,122601586999343),(405,1008928926775754848),(413,616562149832759420304114294929),(431,1121502422705299616),(433,14794739153262386675778),(442,111225787599529900205940815),(443,16617114724944771795730637837180223498),(444,1468216364308684806),(446,936862535504175239),(447,1139547611231772854),(449,113263121064070),(457,14351864159359312551942),(467,113261912186958),(469,75263934305763912670789792),(470,5132066197313945401457383790837913),(472,130855911104678),(473,792721505884709000),(474,11677646927),(475,67708074011067303935025217),(476,827043686533867342118183862342),(487,1053962173398221003),(488,981897982156300426),(489,102816284025002),(490,1053962173263995018),(491,1053962173398212746),(492,139100771532939),(495,20771479611373918284407259527203119136),(497,16712081597),(498,932345738247078023),(505,12550815771),(509,136353266982959),(514,122051562577953),(517,304930057190455288049439787477659363434528),(519,114363102478534),(520,1085495067438088337),(531,8265069165717538734161),(537,8117414157133615890577),(542,1121528814205788361),(543,16980222109),(547,1121529914053107925),(549,1058470172212813978),(550,8670924591577570017474),(552,837757502158413910),(560,123710024106031),(561,4237642504136547623886238370175586962428559408),(562,2028466291749516060052333485178886),(563,932345738448478343),(564,12470512451469814947858),(568,119860996235410),(569,133055135768722),(573,7140032177226189398194071995605024),(575,1121529913046376658),(576,136905372663992),(582,1878069771875614780),(586,534845714274322054591687049350),(592,139104597450940),(604,123155503849561),(605,139101174235281),(607,1139512971044724822),(609,121510599155912),(610,842259452384034902),(620,7343049349592778218679346689310730),(622,13825851536),(634,1071980970021150855),(639,15906332699),(640,2535581007247682056356713288040480),(647,4543811935044490953060810649772064),(650,123314123386407213708361757),(652,119859250946183),(656,34155991763780352463994912),(659,16644980823),(669,139104127246514),(670,113262181335098),(672,16644276252),(673,122105197422657603906060313),(674,12987016787981636993041),(686,13825917006),(695,123709353738286),(702,8080601748622762098766),(704,16242262243),(705,124804368777350),(712,3394610782210772647958),(723,113262583087121),(725,1621361843598065704),(731,1425425),(737,8781708649255543324826),(738,1071984267952054407),(744,1013428677307007121),(747,16644177936),(749,307042076882518961542083969090),(752,76473745654664123098087611),(753,14647165200672710262850),(766,846779546028187787),(779,132507124957359),(783,616568195162973400732402122928),(785,1089951383434608727),(786,138548129792047),(796,13724918087124272185396),(801,1117027414004564156),(811,1837534626315943990),(814,3579082731498989117472),(815,139104395952315),(816,130854434496657),(817,76473745663655377353769117),(818,113259898593304),(819,1008928926775509088),(823,131957033476281),(837,133050571571247),(841,9335151509361906958493),(844,14351864145614343323654),(845,616559428347343398083389521968),(846,14499438098204019736582),(847,14647012050793696149510),(848,1747451634491129890),(849,14942159955973048975366),(850,15089733908562725388294),(851,1842027226665910306),(852,136352327458880),(853,3023169),(854,76170370253907368130306080),(855,3547451),(856,14056981996249688064074),(858,10219946622982417875010),(861,3449113),(862,3547417),(863,927847083938291759),(865,3416349),(866,136903694819512),(867,3547421),(868,3383583),(872,3514655),(873,3547423),(874,1769969632627982370),(875,1787984031137464354),(876,1805998429646946338),(877,14499591248083033849922),(878,1801505829296980022),(879,1004405532986228875),(880,6125535304633078786466832821059618),(881,19940793260981850029514220887196844084),(882,155186539079191546771280519075977541050402),(883,3186987),(884,262473513392659556898819031050),(885,1085484072456175761),(886,2974049),(887,1445681871819456550),(889,3481903),(891,3547439),(894,36272091640008663909163026),(895,869298093920854161),(896,75263934238195621655978129),(897,3579082725447983906838),(898,114857140170669537115316284),(900,1414163272303001629),(901,133605831098485),(902,75264524673627466696622225),(904,309519165923766777377276010522),(907,80273610948675),(913,3547457),(914,75263934305757314929655965),(915,111234162421339913628229664),(916,1765477032278016054),(917,37783212016548400826384464),(918,1819520227806462006),(919,14942313105852063088706),(920,15052993570294320398402),(922,3318087),(923,73450287164279157398061194),(924,262473514573395310948597170186),(925,3219787),(927,13577366650333239771184),(928,1094498968896159890),(929,101167351931015),(931,3481935),(932,3514703),(933,1085495067438227601),(934,282280555275775397087943393298),(936,3383639),(937,3449175),(939,7674638254519522304135),(940,6368958896100940945220406138454056),(941,12802603372845937917984),(942,2842911),(944,3514715),(947,80273610948709),(951,13023964328121953026096),(952,3219811),(954,1089951383434608754),(955,1080944184179867760),(958,1121502422637977753),(961,36271648855093902892662818),(962,1634842402890383392),(963,3416427),(970,702641815480746012),(973,1139532216458084546),(974,71939757254715157295726786),(979,15906332826),(980,123159127523345),(981,1053922586415644778),(982,657604719695413264),(983,8929296118144344219787),(984,3210003717241516040217),(985,119860996235443),(986,2398346976348357214230),(987,9335110969818904748188),(989,3416445),(990,837771247530205330),(991,106114617417881),(994,37782916841612276182507549),(998,1071984268556034183),(1002,1418702609883955260),(1015,122059751022727),(1032,1794255),(1048,34155991763778151360233489),(1062,123616022660273517168312326),(1067,710652844971044110869247524896),(1068,73449401725068866288173190),(1070,136904365957321),(1072,15973703887),(1074,130853696225326),(1123,122605210910767),(1179,1639378441399517260),(1180,75264413966149124732862617),(1181,12322934001327489499206),(1182,121510599205058),(1183,1071978770998050897),(1184,1071978770998051017),(1185,2629919),(1186,176473763954710),(1187,37782510927659966457446429),(1188,9150639005139001606187),(1189,1288079525166710806),(1190,708176663915671775896394014742),(1191,1292568830941724704),(1192,8966135548799832473746),(1193,1008908577555570715),(1194,133606435258566),(1195,3383599),(1196,1585320401054597185),(1197,2892063),(1198,3383611),(1199,136354072313943),(1200,106390084321065885076029457),(1201,8781650092016235274438),(1202,123154966773807),(1203,954878033860771985),(1204,129205167055014),(1205,1071980420332642505),(1207,11806425149669892284448),(1208,4612122917624860860448),(1209,338951813409148234472520526028236055117853),(1210,27808651491857247890653210),(1211,16644489303),(1212,2031798),(1213,123154966519841),(1214,8965991420966902775942),(1215,11806479192865622130736),(1216,1085498367919587503),(1217,16174669994),(1218,3579082731498988896282),(1219,102816283074587),(1220,16980541611),(1221,2629947),(1223,105562780467247),(1225,1071984269831102639),(1226,1139547611231568050),(1227,851266649557827642),(1228,8302034746649273958553),(1229,66498779112442267255906444),(1230,9187573055923060089026),(1231,80273610948694),(1232,1288059731944095769),(1233,3514721),(1234,139104933011676),(1235,1445708812874547232),(1236,72846082666524208289546393),(1237,3121473),(1238,707150362641645626),(1239,3383643),(1240,1589821252104241226),(1241,1139547611231781051),(1242,3416379),(1243,1292566082363932698),(1244,981864992377716826),(1245,3121499),(1246,1134987379708313724),(1247,864771402066083904),(1248,1008886590141939808),(1249,837749804301860922),(1250,106115557163168),(1251,12953518240),(1252,76473745663678469447049394),(1253,1139534415615557826),(1254,1139531664957341856),(1255,139102986444960),(1256,16241836119),(1257,29319845722916825407553568),(1258,122060556427459),(1259,133051376656412),(1260,16913465468),(1261,100065961238662),(1262,1139531664621789362),(1263,12886392896),(1264,819735405792378934),(1265,130853696299147),(1266,106115489980576),(1267,139101174358176),(1268,1425487),(1269,9335174031210079535316),(1270,100617260753046),(1271,3481963),(1272,2892119),(1273,9187573052623585460403),(1274,16644833376),(1275,14315123807345938333762),(1276,16644522042),(1277,321263112565330333312722423503567870713996),(1278,8781496958632446058671),(1279,1139547611231617208),(1280,9335174031210079494338),(1281,106115422945458),(1283,139103993028762),(1284,133053792575552),(1285,16241918016),(1286,76473265958251212253388978),(1287,3579078226246403072022),(1288,133606502391978),(1289,15973753039),(1290,130854166069423),(1291,3383631),(1292,29319698112943136233275424),(1293,3416411),(1294,1135044010932404336),(1295,1139547611231748312),(1296,136904834941014),(1297,116010960470195),(1298,132504104698016),(1299,123708011643033),(1300,990912328639307915),(1301,127556637876399),(1302,138554706460759),(1303,1134992872366907451),(1304,8929061886975671803965),(1305,16175079625),(1306,15973507238),(1307,1121529914053034197),(1308,297140974715023048830643142690),(1312,16175161519),(1313,113260167823388),(1314,842274297670213779),(1315,1085498366644265136),(1316,3481969),(1317,11806208973589243494429),(1318,596759038582105025218346549442),(1319,1135030266030686301),(1320,130857655943357),(1321,1080987070167130256),(1322,3383659),(1323,94905289007684416478355482),(1324,11806208971939372072977),(1325,130853629116465),(1326,3023211),(1327,34156139382775536758947882),(1328,1445717610041507888),(1330,130854434504879),(1331,1080977169931051089),(1332,19647258443769736931311642),(1333,2028448957264014187361744988487686),(1334,247607957051741242705001398278),(1335,55616491363022193669849224),(1336,1823994136123162642),(1337,1071953480082595975),(1338,19647258443765338347929626),(1340,1085484072456282306),(1341,14020088509751603503133),(1342,1071985919098314891),(1343,133055537430615),(1344,2974011),(1345,1071959527598186666),(1346,15973458095),(1347,133050571571279),(1348,133054732099662),(1349,139102986403949),(1350,133057014005847),(1351,122060489121946),(1353,1085491220020134095),(1354,1139544860908855483),(1355,1080959577744744497),(1356,14020088508102268911676),(1357,1032515441575152628765896966170),(1358,9187491977934554128578),(1359,13577366650333239574576),(1360,1013431426891710658),(1361,7084252354570109820987),(1362,995414828352340162),(1363,1103501219409232066),(1364,113811198918822),(1365,113262651121808),(1366,1121520016837673154),(1367,7084387452663326171179),(1368,121510196502728),(1369,9298280542512233455817),(1370,8781650092566124912779),(1371,874060931337305936670510252112),(1372,136905372827856),(1373,106115422945434),(1374,9150454358654328242328),(1375,1085491219483205826),(1376,1094477526070509718),(1377,1013431976446238880),(1378,136905573728361),(1379,1094477526070542490),(1380,106115422830746),(1381,133054732320785),(1382,1013431976714641568),(1383,9335137998014409965762),(1384,66498483964537087903039633),(1385,9335174018564219273410),(1386,1099011914909311159),(1387,133605831188693),(1388,8966135555399117086874),(1389,720655664368648273),(1390,100067236249654),(1391,1292586425544015904),(1392,133054732320815),(1393,136353267253295),(1394,1288077324331466777),(1395,1094498968359362743),(1396,2031858),(1397,133603213631642),(1398,132504104689824),(1399,16980541660),(1400,70730351792736862400528588),(1401,11806479192865420607517),(1402,1288060833200603162),(1403,13356005721448725102666),(1404,1121528814340014256),(1405,1121528813333381296),(1407,869298094524833945),(1408,1013429226861772953),(1409,12765628834750780792861),(1410,1094477525197996179),(1411,3579064711049474424854),(1412,1288061931168702486),(1413,12765709902292852490266),(1414,119857237680263),(1415,29319845736440270149648410),(1416,129207314809039),(1417,13577366650333239771216),(1418,34156139337730741036646417),(1419,13577312604388730871887),(1420,9298239996914467348573),(1421,626472924403076050965243756749),(1422,122408351372412926619615298),(1423,130857656139978),(1424,869297544769020057),(1425,1139516820946133145),(1426,8966189605742343471304),(1427,616566981956874076480680198176),(1428,309517654397557380915957006361),(1429,8781695138457936527554),(1430,8302034751047790174353),(1431,136349106503727),(1432,67103463572353292891824282),(1433,1657439569421631592),(1434,1121530462130856089),(1435,1099011914909565140),(1436,1013416031648415897),(1437,1094478076094898330),(1438,15772426447),(1439,1013431976714698785),(1440,136904768421977),(1441,139104597016753),(1442,1562802403186180128),(1443,138554908754137),(1444,1288077325875019802),(1445,139102986543292),(1446,76171514204269011489194167),(1447,950360688727310483),(1448,1925342),(1450,136905574195416),(1451,1058467972183089291),(1452,1139547611231781084),(1453,1855536378965262368),(1454,1139543212849496240),(1455,1414180314733232170),(1456,1058469622188753101),(1457,139104664576182),(1458,12765709907790410670109),(1459,1288077326546059289),(1460,73148055569716076792700960),(1461,15973810371),(1462,9298276039463033012434),(1463,72846451601411730667274434),(1464,12765561280206010277917),(1465,1121530461929537689),(1466,1139544861244621013),(1467,1139544312227045589),(1468,106115422945456),(1469,9335151509363584729282),(1470,101167352135815),(1471,1121530462130938039),(1472,116560246309013),(1473,8265136760399987286172),(1474,12550815898),(1475,14161502355),(1476,34156139261156903793066016),(1477,123616834470152191827386402),(1478,2312358119223893354409706884513798),(1479,101167351906343),(1480,1071984269831315657),(1481,133605831123122),(1482,128457555785481739334975536),(1483,9150449852305653301398),(1484,9298140877039728304144),(1485,1818831),(1486,11812593799),(1487,1974494),(1488,1288079527045734425),(1489,8781650099713018028237),(1491,309519165813032273038830600224),(1492,297140974714950986839901093940),(1493,139100771729547),(1494,1013431975707648145),(1495,134156726722611),(1496,1049463520096608434),(1497,1441249191900184608),(1498,1139544311153000630),(1500,134702188167317),(1501,1139540462862344379),(1502,136902151168160),(1503,102266795909178),(1504,9298140877039728304175),(1505,34155991687204313848217632),(1506,1558314196654506013),(1507,869298094457725081),(1508,66498742345056558871937164),(1509,309514329630174497402702397472),(1510,139103993299101),(1511,29319808829428677921341469),(1512,34155991763780352531103776),(1513,1139532215182966941),(1514,1139543211842855057),(1515,75264598438093461590319316),(1516,846779546028163211),(1518,65893320177501174644793376),(1519,14020088509751939129436),(1520,100066027823132),(1521,1085473625686147217),(1522,4612122915974116933661),(1524,113262180384815),(1525,9298276039463636992210),(1527,7711175922554130087958),(1528,73450951463258936370118850),(1529,133606502392010),(1531,819750794995089425),(1532,37782510941179011878092822),(1533,1085473625417711761),(1534,7674768884197953249416),(1535,1121530462734844057),(1536,133606636609738),(1537,16309379274),(1538,309514329630138468605683433504),(1539,130857051955366),(1540,1094505567106973866),(1541,14020088505352482938909),(1542,1004423126312288303),(1543,8929224051753676865738),(1544,72846082666534654858248352),(1546,139104395952285),(1547,13577366650333038387277),(1548,1094477526137757862),(1549,65289816507427531120648328),(1550,68010268698595699346112665),(1551,1441253589946695712),(1552,995415927595483293),(1553,460560846300209164299276861472),(1554,1121502422705299632),(1555,37782916796570231252451357),(1556,1071984269831094446),(1557,8929061901822569136274),(1558,16712081616),(1560,1950160347839463456),(1563,309519165923712737481087778833),(1564,113261911916591),(1565,8781695138458674774210),(1566,1121515617918664857),(1567,29319698144468880561750041),(1568,15089733922307694616582),(1569,106115221397657),(1570,114859759342597481028821024),(1571,1121502421899804825),(1572,9298280542513911234761),(1573,1121523865061171353),(1574,37781330205425513064038426),(1575,11806479192865622130720),(1576,14942272563556993163270),(1577,11806479192865622065184),(1578,75264524673635164821766338),(1579,10883876259756947619846),(1580,139103993299131),(1582,1089974476467519658),(1583,842273746773524627),(1585,9187528012229667905686),(1586,1013431425616593053),(1587,936828446482432033),(1588,133606435135689),(1589,136905573990601),(1590,68010268680583500262817949),(1591,1094503914685292727),(1592,1071985919098699915),(1593,5050916750343899878843975983390752),(1594,1094498968963268755),(1595,11806208973589042167833),(1596,8043708243427744768027),(1597,100065222451254),(1600,133605831155925),(1601,1139513521471725722),(1604,133606435135701),(1605,119861331779730),(1606,15973343398),(1607,1085498363825406097),(1608,12550643851),(1609,29319845736440270149992480),(1610,71939757254718455763255434),(1611,106113610784913),(1612,7674768860558251925640),(1613,8117414157133615882380),(1614,139102986404017),(1615,16980345009),(1617,103366643761299),(1618,990879889489084564),(1619,136354475475033),(1620,8265082710607321956496),(1621,873796744135131270),(1622,132502963740842),(1623,101167352111254),(1624,67103463608387038451679386),(1625,6567734513308464062525),(1626,8781668101465398689926),(1627,1085481870144282769),(1628,65288783381671362860073107),(1629,67707557569739948162424879),(1630,1071976021816295590),(1631,309519165923789295375412863002),(1632,3813563557017258452111071658619218261641871366),(1634,534845714274322056791045767302),(1638,1121528814340161702),(1640,8302030243599805333661),(1641,557140121215843507535409840285),(1642,129204428857483),(1644,1071985919098724522),(1645,13825605679),(1646,7674773372952831393839),(1647,123158188392481),(1648,927843788289327131),(1649,1080966175620202523),(1650,15033172023),(1651,12987070831177165439005),(1652,113262583087151),(1653,11812593834),(1654,132506923581610),(1655,1071957328373563527),(1656,14631223386),(1657,86443804561210570940039184),(1658,16912924796),(1660,1139547061408850107),(1661,824256600088977543),(1662,1135043461848514738),(1663,534850549165912247018506551430),(1666,1071980969953902726),(1667,1094505567106941094),(1668,1139543759182545066),(1669,121510666330258),(1670,139102986404011),(1671,139103993348271),(1672,1134992874514653275),(1674,72846562326919316359364784),(1676,9150454358104572559512),(1677,12322906976431257542726),(1678,68010268631032906560807060),(1679,12986944725439192760337),(1680,71032730812578761746538634),(1682,1135026963334570077),(1683,1139547611231781052),(1684,75264672270105202342355138),(1685,130853629149319),(1687,153824247165813226898073070772647151149090),(1688,1135028616763613340),(1689,1630427866926506026),(1690,1013432525933666450),(1691,1013426478418247825),(1692,1071953480082710663),(1694,130307900006575),(1695,132506923581615),(1696,8265100726655300206736),(1697,12987016787981905813536),(1698,1139516821147680944),(1699,8892285521560991825967),(1700,139104932995265),(1701,136905372827824),(1702,12765628834750780792858),(1704,8191345281055680061597),(1705,13355929156955920621615),(1706,74962256325243358967939246),(1707,8043735295270669844679),(1709,6863017556168821358738),(1710,75264413939122028403941555),(1711,139104060145757),(1712,1121524414548639938),(1713,981896331680506002),(1714,1121502422638190768),(1715,136355549880529),(1716,1121523865061171383),(1717,9298212923638247186507),(1718,1080981022584717456),(1719,927825092632322126),(1720,12282355882),(1721,8929233021562488823895),(1722,15772401839),(1723,1071960627445366959),(1725,16616688747294723640189032772942249990),(1726,132506252353583),(1727,1121520015226929305),(1728,1818799),(1729,8855364996965891448886),(1730,1139544312226742454),(1732,113261912653878),(1733,12987016787981637378080),(1734,67707852726712808970059920),(1735,37783211921949165929889821),(1736,9150454358654328373400),(1738,15827869418528436387869),(1739,9298086833846011830353),(1740,7600761199081552486428),(1741,981899631557959818),(1742,616567590699996018531475071121),(1743,309519165923789313519502458912),(1744,13356005721448725102634),(1745,1117024664956977318),(1746,1071962825998852256),(1747,936845490255011985),(1749,134700376170642),(1751,106115221422237),(1752,101167352135855),(1753,15033327712),(1754,16242180192),(1755,13355924648408021327914),(1756,16174768303),(1757,981870491076845706),(1758,4612208486017445404701),(1759,128103306305670),(1760,1013430877135913114),(1761,1121528811319943351),(1762,846779546229465235),(1763,73753441096000287909798044),(1764,9298276039463032807607),(1766,1139547061408899260),(1768,1013430876397756576),(1769,103366643826731),(1770,106115422945455),(1772,8043694750228364476572),(1773,15101190319),(1776,102815746990234),(1777,129758144315562),(1778,1094478076094898346),(1779,1094477526137757831),(1781,130854434496678),(1782,1071957328440713351),(1784,102816283967549),(1785,102816619552907),(1786,76472860120873839417770122),(1787,136903225057464),(1789,123710024581167),(1790,828762948696760467),(1791,1058470170803429546),(1792,1139547061408465073),(1793,1071985919098495146),(1795,1135044011537268920),(1796,1843407),(1797,1099011912291991699),(1798,103366643802259),(1799,119857236893723),(1800,136905574195384),(1801,132504104698040),(1802,133051108499480),(1803,1139547611231748280),(1804,32342160285471893740584982),(1805,1121528813534494894),(1807,12215058455),(1808,133054732877902),(1809,119860592590865),(1810,837755298705260571),(1811,102264782405655),(1812,123154966257689),(1813,102264245534767),(1814,16242032718),(1815,119859855179931),(1817,1058448729051619463),(1818,123159127523375),(1820,11806425149670160719904),(1821,1441187618913443865),(1827,1982519),(1829,109412398870107956040917039),(1831,102266796662923),(1832,68010268680585698883141777),(1833,589316285113278448538756702378),(1834,138555110088899),(1835,1094478076094898315),(1836,1099011913835569335),(1837,106115489857681),(1838,14630723674),(1841,9664380975),(1842,11678122070),(1845,123315045737123898500644930),(1846,8781708649257690808459),(1848,13825130543),(1849,1071959527598186635),(1851,157240296472602),(1852,129205167120559),(1854,15772442679),(1855,136355214286934),(1860,8597119597583875178641),(1861,702630267856855126),(1863,14020088512499308765244),(1864,130853629149233),(1866,136905372336299),(1867,16241836118),(1868,68010268581477917295583377),(1869,8892402629996791070865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2535828 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0c23182950d01 0x1b942ea80870f42 0x954183829d0406 0xad40728740810f) (w 0x27041e58c7088c7 0x1a542bf84630506 0x3672294c2d50a9a 0x21c48886f984de)) (q (w 0x244c2338529121e 0x6c32c82d50ca2 0x23c446288c3107e 0x4544fa854d11fe) (w 0x22441db850f12f6 0x3392043c08d05e6 0x95415e4115811a 0x1d43ee8bd51222))) (q (q (w 0x153447f801b05aa 0x208c0c78891060a 0x21dc205891713ea 0x21c411818f022a) (w 0x23417988910036 0x21e046801b1c6a 0x3252046c9fb02fd 0x7a42c141158d2a)) (q (w 0x23942ea88e685e7 0x102e4eb881e876f 0x143e26580c50245 0x14a634a82270b95) (w 0x1dee3178a230c61 0x19cc265858f166d 0x8d42e547818cea 0x25b604382928f13)))) (q (q (q (w 0x25ee31d8a01166d 0x277a37cc8a10df1 0x1944452498d810e 0x275e31486729323) (w 0x2d7a4fdc191102d 0x6445074a018406 0x32c21f8817140b 0x25ec2558c3d18c6)) (q (w 0xb5450589ff1c2e 0x19fa4bdc8a71142 0x137c2ea845b0e16 0x1be43b087b9115e) (w 0x280466f870f12ba 0xa0444281430cba 0x229416a846304ea 0x153445388a90a12))) (q (q (w 0x1be637c898e8e17 0x9d45008a811c95 0x263e60c82b3110a 0x15540338adb19bd) (w 0x3944d189bf0aae 0xad4255810d0f82 0x18a433c867f06e2 0x1e042c786370c7a)) (q (w 0x1be445785d5131e 0x1424505870b0af6 0x4d4454897b116a 0x22844c682d50e86) (w 0x229c456884f00b6 0x16e043896d0a9a 0x26fc1e582191811 0x282c2bf84630506))))) (q (q (q (q (w 0x1d0c4b6854d00b6 0x2634043869505aa 0x22cc32688a480b7 0x19fa02dc08700b6) (w 0x6f466d40879376 0x15561128c5c821b 0x1f7237cc3271b99 0x1d43f0470b8f52)) (q (w 0x1ea604188e48f03 0x1f223e0c08311bd 0x239a3f0c1910336 0x4641d6496d8106) (w 0x28324bdc63b1a4e 0x9c426e498d8a76 0x20b40988a56931f 0x311a506c89b126a))) (q (q (w 0x288e16b833f045a 0x16c086897900b6 0x1dc3d6410d8036 0x28f60de8bfa9477) (w 0xb4451fc1bd138d 0x6c66d805b021a 0x298e0c88b08821b 0x208a53bc0770fd1)) (q (w 0x3940084a81831a 0x1f22548c2b516fa 0x338c12b87d10262 0x2d4e0c486ac95fb) (w 0x2f825afc2d712f1 0xc9435680890322 0x3f42a68089064e 0x1ab6086808900b6)))) (q (q (q (w 0x2c8a5d2c1bd12c9 0xeb44e84bb796be 0x2d7c086854d12ee 0x22402d8bb700b6) (w 0x2d7c19f4bb78d5a 0x15340448b5317ab 0x16c3568bb701fa 0x25e2044c10d0112)) (q (w 0x155419e46ad8efa 0x25e418e82d712f6 0x155602d80890d5a 0x1ab60de803d1cc5) (w 0xc645af8695067e 0x1554044805b0036 0x155634a86ac8113 0x3a5a356c3191cb5))) (q (q (w 0xeb45b4497b93a2 0x274632e8c22875b 0xeb43218de5118e 0x140c19f81bd0312) (w 0x2c8c19386910d1a 0x8c4112801b05a2 0x4342a68327067a 0x399402d808905a2)) (q (w 0xb44193833f037a 0xcfa1d6c05b0112 0x2241688327174a 0xeb61d6885b00b6) (w 0xf634a803d15d9 0x398a321c2d11885 0x216e3f088c713a2 0x28f442d803d1cc5)))))) (q (q (q (q (q (w 0x2243218a4f05a2 0x4342a683ad00b6 0x216e1358342807b 0xb4432181890fc2) (w 0x298a591c05b0112 0xc344b94b538196 0x20a444b8973813a 0x24bc421891b119a)) (q (w 0x20f445f897296bf 0x223c410890b1202 0x23cc4b9888c974b 0x207c47e883b1176) (w 0xb445918ba513a2 0x16c0448643149e 0x25ce086854d075a 0xeb44b985551445))) (q (q (w 0x6442a0497380b6 0x257c32189d09647 0x9d473f846292bf 0x32fc04e88f504a2) (w 0x23cc47b888d0542 0x207c47e883b1176 0x293c1688b2312be 0xeb402d80890c86)) (q (w 0x25cc01e810d0a9a 0xf42aa89c6807b 0xeb402d808905a2 0x1d451f87dc807b) (w 0x6c01e808905a2 0x65c3fa403d80b6 0xa2406e405b833a 0x265c59d40898c76)))) (q (q (q (w 0x261432e812b110a 0x140c4d288b2821b 0x19ec505810d0c9a 0x35425a8a0f102e) (w 0x229c3fa805b114a 0x15342a8823b007a 0x398c328868a821b 0x8ec01e808904a3)) (q (w 0x1d43e340898aa2 0xcfc0db8088875b 0x396a044c32905a6 0x19345978463836e) (w 0xca423145558652 0x202a2aac5551cc6 0x1552321c7fd0c9a 0x9ac3e340898112))) (q (q (w 0x71a2aac19b032e 0x25ce19f895f84d6 0x15441698327184a 0x2424507882c932f) (w 0x207c50788ee947f 0xcf251fca3f0c9a 0x354405497392e6 0x17c0b24b238c9a)) (q (w 0x1d3c234836108fa 0x1ec34f80030d66 0x2c3c3b986c700ea 0x344099850b0aae) (w 0x23bc41d88bb019a 0x28fc59187fd103e 0x265c6538ae90c3a 0x17e2a8823b007a))))) (q (q (q (q (w 0x17a0b2cdbb0569 0x1faa02fc54d0112 0x17c1b0c1970322 0x154411d803d0112) (w 0x1934496405f821a 0x4361fd8e708113 0x432234c26b0679 0x154411d803d132e)) (q (w 0x1a7e1408ae888fb 0xca4359c46319b5 0x6dc66d447d88fa 0x17c23e8ce88e9f) (w 0x49609288dc80bf 0x135c0ef84631cc5 0x1d401f447d85a6 0x23f441d88bb103e))) (q (q (w 0x8ec01e888d0ffa 0x155c26b8551149e 0x265e26b8551149e 0x154411d803d194d) (w 0x265e4e88996947f 0x135c23e8a4f147e 0x1f6a23ec2d30aa2 0x153451fc07508c6)) (q (w 0x329a359c47d0d66 0x3a2c47e4bb78aa2 0x1fec6708ae497b7 0x208406a8a6297cf) (w 0x2f9c2a687ff111e 0xc5c3b986d30106 0x2fb62a8823b007a 0x2fd640e851b11d9)))) (q (q (q (w 0x293c2a68bfb8106 0x2edc3598bed0aae 0x154411d803d08fa 0x15541a0447d85a6) (w 0xf423e85558312 0x33ca23ec5510476 0x38ac0a186b380ea 0x135c0ef8e629827)) (q (w 0x1b4c6098e6283bf 0x154411d803d0ee6 0x308e2d68d689827 0x2f0626b8bc10aad) (w 0x201c40689610f8d 0x2f0425584b51846 0xf40ef8c131cc6 0x1f620efc5510476))) (q (q (w 0x231a4b0c8dd084a 0xcfc0c481b703be 0x2fec2ab41df88fa 0x231c0418d6e918f) (w 0x304e0418be69783 0x257a5d2ca4f1749 0x11f419f833d03be 0x77e2a8823b007a)) (q (w 0x15345cc85451631 0x11f62ad855714ce 0x336a1bec3d506f9 0x6dc4b9446988d2) (w 0x6dc136847c8a8b 0x1ffc4778973096a 0x257e19e833f0aa2 0x25ce40684b511f9))))))) (q (q (q (q (q (q (w 0x1d8c58cc6d3030d 0xea44b98b999616 0xe0415b840f0196 0xda4529801103d2) (w 0x4ac0a58b7f0c8e 0x12ac653827f0502 0x384c23e8a031576 0x15344af833f038e)) (q (w 0x8ec01e81df08d2 0xf419f85450aa2 0x37a234c5510476 0x153c0a7826d0d2a) (w 0x154423e896108f6 0x37e2ad841905a6 0x155c06f846317f5 0x154411d803d176e))) (q (q (w 0x37e23482d303be 0x329c2ab8a3f149d 0x11ee2a8823b007a 0x155c23d850913b1) (w 0xb4c06f854d194e 0x154411d803d08d2 0x4ac3598e6281bf 0x154411d803d1576)) (q (w 0x8ec01e833f0a8a 0xbea234c6d30aa2 0x444475447b8d3e 0x1fec06a88dc8223) (w 0x11ec09581870106 0x1b4c2a8823b007a 0x37c3b9846905a6 0x135c2a7447d83be)))) (q (q (q (w 0x1ace72e89088a8b 0x23f447b8bdf11e9 0x18dc2c7874b130a 0x31bc6e48dc71582) (w 0x2ba42a88a4f05a6 0x11ec09581870196 0x1acc03a85d708c6 0x11a4169847d0a9a)) (q (w 0x1dcc3b586d30f76 0xf42aa81df01be 0x155a06fc5510476 0x2f020efcd6f17ea) (w 0x118e2a8823b007a 0xc5a234c5511749 0x118c3b986d31826 0xc942a8823b007a))) (q (q (w 0x284352431781be 0x298c398807b00fe 0x207442b84bd013a 0x1fec41c88b71116) (w 0x350c21488ed11c6 0x10641c5861916be 0xf434a85570ab2 0x118e68885510476)) (q (w 0x80c1d48a510f51 0x2fa40a182eb09c2 0x1dcc3b486af135e 0x8d418b8d1108c6) (w 0xc0434a8325045a 0x2edc463431781be 0x154411d803d17da 0xc5c231c3250a8a))))) (q (q (q (q (w 0x11a218bc0df0aa2 0x3cc0b344698a9a 0x207c150894b01e7 0xf44e887fd111a) (w 0x1f0c36385510476 0x2dfc42b86370d06 0xf42ab84ab12e6 0x37c18085510476)) (q (w 0x223401f881e8543 0x1ff447e883b1176 0x154411d803d13a2 0xd0c0e380850542) (w 0xc941168a4f08d2 0x37c2a8823b007a 0x155a01fc3170a9a 0x15441928a4f17da))) (q (q (w 0xc9452789968543 0xfc150cca70542 0x8ec01e83170a9a 0x37c18c80df0aa2) (w 0xc5e2a88462807f 0xf418b854d0541 0xb4c18c85510476 0xd8201fc0df007e)) (q (w 0x8ec01e803f064a 0x1f1a01fc0df0aa2 0x23da06fc19b032e 0xedc34240898112) (w 0xfc67442a191da 0x2b7c572431780be 0x229c05481430a12 0x1fd445a83170a9a)))) (q (q (q (w 0x17c01f805b110a 0x2a62a8823b007a 0x1fd405484b51149 0x8ec01e805f007e) (w 0x8a40bf40a98aa2 0x229417d82fd02ea 0x229c40b831f029e 0x154428185090a36)) (q (w 0x2b920bac8b50d2a 0xc7c17d83178256 0x1dcc40b82810da6 0x3542ab8a0f1412) (w 0x303445288a7096a 0xf43fa805b02ea 0x17c01f85510476 0x1264063403f8152))) (q (q (w 0x271a02fc17902fe 0x9b453340a9836e 0x1d3c1a0417584d6 0x3c40ef8175064a) (w 0x336a0bac55b0106 0x20c0788be70152 0xfea0efc7730da6 0x2e6c0ba81df05a6)) (q (w 0x9ac1d94175832e 0x18ec14489a483bf 0x15441fd82d315c2 0x1a5c300865101e2) (w 0x12d40ba832d007e 0x2e6a0bac32d007e 0x280a1fdc32d007e 0x11a616984638502)))))) (q (q (q (q (q (w 0x4340ba865115c2 0x352437c417587f6 0xcb401f8b5088f7 0x5d60ba8e7088fb) (w 0x5d2228c1b708a1 0x165c67e417587f6 0x151604b8cda87f7 0x155644e81431215)) (q (w 0x207c0dbc1b7192d 0x23dc6538d8a8d8f 0x61c364876911ba 0x2e7c18c82fb0256) (w 0xa042a880cb08d2 0xb4c2cb8dc888d3 0x1be614082b51582 0x1a5c37c8b9b08d1))) (q (q (w 0x146c098871088d3 0xcb401f8b9e8df3 0x1f9432587e68e23 0xb4c5a6474b80ea) (w 0x1ea611b8cdc8e9f 0x155c2ad842317e9 0x231e1358d6490af 0x39c24afc26b16f1)) (q (w 0x365438749619736 0x1be405487ea930b 0x201440380750f8e 0x5d44cbc7f3101a) (w 0x1f4437c87c893a3 0x1894504c5d5162a 0x9340de80b70f02 0x2de57f8c2506be)))) (q (q (q (w 0x338c414898514ad 0x24bc44b8923064a 0xad43698b528f03 0x2742ab82750ee6) (w 0x246419288270a36 0x225449488c91082 0x1f4465f87c89083 0x1894504825715fa)) (q (w 0xc941168c47037a 0x274405b87811082 0xcb401f8b9f16a2 0x24664e2835e816f) (w 0x199205bc0b70312 0xfc0ba86659736 0x2e6c66d4985865a 0xcfc504c1bd13a3))) (q (q (w 0x39c2507c32d007e 0x1dcc3578a0d0c9a 0x2e6c3c0832510ae 0x26145078841173e) (w 0xcb401f8b51016e 0x1e060c489c6816f 0x1be441640b7816e 0x2d32420c92d124e)) (q (w 0x8b41af48578b5a 0x1a5a496c1bd188e 0x2742506c32d007e 0x24b4507c32d007e) (w 0x5d423e8711132e 0x2cbc2598e62925b 0x24d4420889a932f 0x23f437c888c9083))))) (q (q (q (q (w 0x12cc47a88f7103e 0x2dc4cb80a91082 0x2a6496847d0e22 0xb4405bc1b70759) (w 0x155a1d6c1750152 0x25744d187b91d1e 0xc3428d8a570e1e 0x20242bf8cfc88fb)) (q (w 0x9d423e88050c96 0xd843f5809d0262 0x1fcc406880b075a 0xb4c40187ed0fee) (w 0x2a60ba80a905a2 0x5d41948bc7016d 0x1dc3f340b78152 0x1e6c4d243ad91d6))) (q (q (w 0x132c3178b3706a6 0x27fc31d85b10b16 0x2b8a23ec2d11c2e 0x11f4196803f1736) (w 0x2614196803f0d2e 0x2e6c086447d8152 0x1964196803f0967 0x28f4597447d88fa)) (q (w 0x194428589068df3 0x6f425f471196d2 0x12fe20587111cc6 0xcf2388c65115c1) (w 0xc9c09a879b193a 0xb4457484bf117a 0x12fe50686010e22 0x2106584894b1041)))) (q (q (q (w 0x2dc4c2847d097d 0x261416887810152 0x118c42b86f88153 0x93429040b785a2) (w 0x146c3a78b790b4a 0x1c4447e88f711ba 0xb44054877d0816 0x11f6196803f1736)) (q (w 0x2a4168895f165d 0xb4423180b708fa 0xd7a05bc0a9130a 0x6241b0880b0636) (w 0xd7e18c835e88c7 0xb441af8b211059 0x2dc0c4819108c6 0x11a205bc0a902ea))) (q (q (w 0x2a4196803f0c9a 0x5d405b8e15016e 0xd840db87c686bf 0xd7e0ba835f0336) (w 0xa0460c83fb0d2d 0xfec4af874a87f7 0x2dc1af865905a2 0x2de196803f0152)) (q (w 0x2a46a2826b141d 0xb4433240a9816e 0x5d4196803f0152 0xd441e580108153) (w 0xd441e48010816f 0x365c28d8d9882eb 0x201c25a88f686bf 0x118e54c890487f7)))))))) (q (q (q (q (q (q (q (w 0x11a63f984b51119 0x207a23ec5d5184d 0x146c25fc7eb096a 0x1be601a81268ccb) (w 0x23c04a839f006d 0x1d2e1928a248e23 0x1e23c0c5fb1811 0x180c4c9445188a2)) (q (w 0x223634a8dec90af 0x3712496c5fb1649 0xd944d4495f816a 0x264e3018a14930b) (w 0x2dd24cbc6950491 0x16143c149a98a62 0xa161428e0a8b0b 0x3a622c3c5870bb5))) (q (q (w 0x2a3c59845db8362 0x2760c8809c8f07 0x26a2506c57f0c5d 0xe6c559463f8c7e) (w 0x1c36137870c8737 0x31ca4a3c1a7128d 0xdb46a049a98bea 0x289654688f6941f)) (q (w 0x28f633c864109a9 0x2c2251fc5d5121d 0xc343d84a8d81aa 0x2b7e1a9862e9567) (w 0x176299805d0ae5 0x15da571c18b1051 0x13246084afd9602 0x8941a044c98ae6)))) (q (q (q (w 0x2c8618e8de515ff 0x2c9634b86030035 0x368a598c27f0021 0x20a25a6c1e50c06) (w 0x6a5a9c807151a 0x1eec6054b5f9326 0x1f8454087dc96d3 0x12ce2598b248fc3)) (q (w 0x2a0647b8b53112d 0x27925a9c25f1325 0x2b8c40349e5864a 0xba45d78b7095c7) (w 0x1c225b8c95d135e 0x274400d4b75861a 0x2e96168834296ff 0x222c5d7c0770fa1))) (q (q (w 0xd045908e00976f 0x12ec26e4b21863a 0x14e419489cc8977 0x91c1148710939b) (w 0x6ae0d587d29783 0x1e0a35fc6bf047d 0x2cc417d4bc7829a 0x1bbe377833497db)) (q (w 0x1fd20fcc1f90c21 0x87c73641ab8356 0x30260d8817897f7 0x228a4fdc19d13f5) (w 0xc8c5f64c0b833a 0x30460ce89be981b 0x1c42611c94905d5 0xa0c63a4c278392))))) (q (q (q (q (w 0x2f665ec8bec985f 0xbaa5a7c0bd169d 0x2ec31a4c33860a 0x6b43e340b98172) (w 0x10d41ea4c35835e 0xa7a21ac417082a 0x6ec4e64c4384ea 0x316e3028c8c939b)) (q (w 0x34dc66d4c6183c6 0x31c60ca87fa98c7 0xbfa639cb810241 0x29245994c758436) (w 0x3400787769667 0xf2455a84fc98fb 0x321612a860c98ff 0x2dd640e8b751115))) (q (q (w 0x321e57883cd09ed 0x32560ff8df10d01 0x325e048822f012d 0x303a64ec3131531) (w 0xb6433c4c0f878e 0x32fe1ea84169943 0x21a2661c8cf06e1 0x2542663c7cf186e)) (q (w 0x33261aa8353001e 0x3b2665c0c90241 0xfb41e74ccf8bba 0x118e2318902879f) (w 0x1f1266bc0770f91 0x22b445188b50baa 0x1f164578817114e 0x1f2266ec24909b9)))) (q (q (q (w 0x1f6a671c199031e 0x50c26f4cf380ee 0x200267bc94b0eba 0x238206fc0df1c52) (w 0x6744564c0b9816 0x6744534d01921e 0x228c0d787d69a07 0x50c4ba41af91c2)) (q (w 0x63c4104d11875e 0x205c0c587f49043 0x345e0ca87ea9a27 0x348e09c830d12e9) (w 0x6544504d2d875e 0x34461018d109a77 0x34e71d80d31289 0x1f726a0c0770fa5))) (q (q (w 0x6a661a88010352 0x23fa61ac03d0d2d 0xaec6274d039a06 0xba44c58c4e9a9f) (w 0x2a45a9801a9317 0x1ef605a87bc9ab3 0x21e2ea80871a99 0x26ee54c89bb1a99)) (q (w 0x18ba0eec9b503b9 0x1c922c6c6710b1a 0x20c5924d658376 0x345e0c78d169ad3) (w 0xaa251fca3f1221 0x108c48242a98baa 0xebc57b4d7991be 0x2cb62278b2c9b0f)))))) (q (q (q (q (q (w 0x27ec454818f1045 0x364e1268b5e93f7 0x1a825c1c36b1705 0x95419842c7858e) (w 0x36562d889ca8663 0x22a26cec63b0ce2 0x28520d4c1a90356 0x6a0d5c69504be)) (q (w 0x4e45b84a159456 0x2dc668b8d128273 0x344e417818f1169 0x36a640e818b0ff5) (w 0x20726d6c1331341 0x26ac71c4dc5978a 0x371e10782fc9357 0x219a42cc5fd10b1))) (q (q (w 0x51c00848678106 0x372e4be8b849b93 0x379459d80531b91 0x375e0a385829b9f) (w 0x23b447283b70b79 0x17f46e488589bbb 0x37260a58dd690b3 0x2a6251fca3f122d)) (q (w 0x3a4419b49ab9356 0x377e0ce88769baf 0x346618e8b431a31 0x18626f4c25f14c9) (w 0x9d45344def8456 0x79465782b90576 0x37e66f5801a9be3 0x3806474808310c5)))) (q (q (q (w 0xdc456fc35515bd 0x17a65ac863b0bd2 0x348a702c355157d 0x9bc26e4d238a22) (w 0x1d2e0dd874a9c17 0x222a0aac155151d 0x23b440e87fb1566 0x159e2b38674951f)) (q (w 0x2ace0c3894b1c49 0x376610e8dd91bfd 0x311a6ffc5850c21 0x5840c34e1384be) (w 0xa8c39186d3066a 0x18442908bc30f42 0xc4c3414e158846 0xa9c1518a689c3b))) (q (q (w 0x38965a8858094d3 0x38a625e84c10e61 0x38c6126825716bd 0x364e19a8e391b25) (w 0x1a9a71bce0915c1 0x8946b84e3b8592 0x391c43f8e3d9326 0x38de71b801b1c7f)) (q (w 0x39065a885810b45 0x37aa721c1e90702 0x39263018e4583ca 0x21fc05482551161) (w 0x393671b89131c8e 0x11de23b849f0e99 0x1d360c38b950d9d 0x24cc1918d0d05f9))))) (q (q (q (q (w 0x38dc48985030a12 0x34360fd8584972b 0xcdc19a86110522 0x1dcc3b687231492) (w 0x1df44588b950ab2 0x50c09988991056 0x66c422874d0256 0x120449584311c62)) (q (w 0x244c723887f05aa 0xf243ba474d9c6e 0x153430084130fde 0x11640ba8cb08793) (w 0xf2452984730762 0x2b2c71b86010a9a 0xacc0738cab00a6 0x6c0f28d71195e))) (q (q (w 0x1f943a6890700ea 0x21fc16a848111a6 0x87c2c041759c8e 0xacc0738cab1a0a) (w 0x180c0f28d71195e 0x234c47480830036 0xdc210fce4710fe 0x19d409a8641087e)) (q (w 0x142c284882b1266 0xb5471b891311a6 0xa2a22cce4710fe 0xf42c98d710436) (w 0x19e43008413081e 0x1cfc499428b85aa 0x218c3208a491c9a 0x24946b883710ebe)))) (q (q (q (w 0x2dc02b83bf09b6 0x391c43f88d30752 0x393430840b78eea 0x35c43af88631492) (w 0x249439c821909b6 0x24cc39585d50bb2 0x106421c83710c82 0x169431b80b70516)) (q (w 0x234c33c8675026a 0x12044958e37123a 0x116401d840105aa 0x391c43f84670eea) (w 0x5d424f8811120e 0x149c6b984ad0946 0x193471b89130962 0x35cc16a821f0956))) (q (q (w 0x149c723887f1c6e 0x15641f3860e8077 0x2de21487690f2e 0x2c2441581b11971) (w 0x1a644fb80b70d92 0x234448e807f00f6 0x291444c809b108a 0x674240892b1c9a)) (q (w 0x32bc43180a91162 0x391c43f82d501ca 0x218c3458e371226 0xb5401d80e5195e) (w 0x149c6b984ad0946 0x244c723887f0962 0x244a01dc4ab1c6e 0x21fc4588e371ab2))))))) (q (q (q (q (q (q (w 0x89467740b79c8e 0x87e3018c8c82eb 0x1a92145c2370301 0x38fc70043bf819a) (w 0x1400580e887cf 0x38dc0ce89128873 0x10445704459816e 0x16b41378e3f10c6)) (q (w 0x29c254447395d2 0x37fc0ec838914e2 0xe2614881f903f6 0x29c41bc845f0951) (w 0x117e03f87350e5e 0xf241b98cc1120d 0x202401e80e5082a 0x10a422f81d90592))) (q (q (w 0x1fc03d8389085a 0xcdc19a81870522 0x1c8c36987511492 0x24743b987690eda) (w 0x391c43f884511a2 0x1804726864d016e 0x116401d808311d2 0x244c71f88630196)) (q (w 0x29c53545279c6e 0x4f448340a788f2 0x1054399854d0d3a 0x2114468837306f2) (w 0xf24483437991d2 0x8fa04dc09b027a 0x764172847983de 0x29c43898e6b062a)))) (q (q (q (w 0x58404d80030d4a 0x1bdc19b83350522 0xde425487550e46 0x61c03f807b014e) (w 0x2dc42288d1123a 0x20c47486011c9a 0x155c71f88630196 0x149c2ad8429085a)) (q (w 0x38dc48984590076 0x241c50283148007 0x19f449b83c90406 0x2024306823f01ca) (w 0x76416481fb03de 0x247422f87150f22 0x391c43f884511a2 0x155c065808311d2))) (q (q (w 0x149c2ad8429085a 0x1d4c71b89130076 0x1b3c3798a490d9a 0x1c6419a83370522) (w 0x218c72680030d92 0xe05b84591c7e 0x292419b83890669 0x1da43b687230ea2)) (q (w 0x10642ad8b070ee6 0x11cc4958e4d0006 0x247447c864d0076 0x38dc489884511a2) (w 0x32c71f8863016e 0x27c535400388b2 0xc34540a7890a 0x23e2001ce3f10c6))))) (q (q (q (q (w 0x2474350869901b6 0x8fa0b0c84511a2 0x30d440441ef971e 0xcdc71f8e370592) (w 0xb962fb80b70e46 0x1a84583809b0d31 0x23a422282e502c2 0x1f9403f808300f6)) (q (w 0xcdc19a829100ea 0x2dc42288d1123a 0x1dcc3918e3f10c6 0x26e71b89130ab6) (w 0x93457485ad0821 0x38fc43182530fca 0x26c5708315816e 0x2be204dce3f10c6))) (q (q (w 0x218448343798bea 0x5840ec818718a2 0xa4403f807b05ca 0x1b4c18a89d3066e) (w 0x24742ab87730e46 0x38dc489884511a2 0x17dc71f8863016e 0x17ac55c416187ce)) (q (w 0xc56408890685cb 0x2ba417289330a12 0x26c20c8e371226 0x23e204dc16107ce) (w 0x26e04d803b8076 0x38420b0c64116a9 0x156c24987731862 0x24da172c41914f2)))) (q (q (q (w 0x1a321c4c20318a6 0x8342ea8933147a 0x218c7268e3705c2 0x22645c785d31c7e) (w 0x1c1c16780f10712 0xe141ae86e70f26 0x37fc35086a70daa 0xa440fd83010dc2)) (q (w 0xcdc19a860f0576 0x1db439186f71492 0x7e42ad85a50ee6 0x391c43f8845123a) (w 0xc05b8e371226 0x218c04d892b1c9a 0x324a0fdc9311c7e 0x834282845d0b72))) (q (q (w 0x1a8435386e70e62 0x1754499420d847e 0x2ad45ab83d9124a 0x8341648809007a) (w 0x244c42288d1123a 0x24ac72680b71c6e 0xb8471f88630136 0xc15d82b703b6)) (q (w 0x1832106ce4710fe 0x241c106835d9a1a 0x9fc3ba83c911f2 0xa4415b82b503d2) (w 0x393400188450576 0x10b420c8e3f10c6 0x108c47486010852 0x24ac71b891303f6)))))) (q (q (q (q (q (w 0x836723887f0136 0x24cc415814b07b1 0x1dd448385090a16 0xadc17b81e90792) (w 0x21fc0018e371226 0x121453542f79c8e 0x3e407d80cf01ae 0x23e417b82d51012)) (q (w 0x7cc11f804303fe 0x2114468891d03fa 0x24c47268e4710fe 0x23a4214842d0832) (w 0x1c7435d81fb0846 0x25bc39089a30aae 0x38fc431809b1256 0x35e71b8913016e))) (q (q (w 0x1dfc36d85050629 0x234448e80d70b56 0x108c4748429085a 0x268c2ab830103f6) (w 0x26c495896f0e42 0x244c05b8e3f10c6 0x1a4449940d79c6e 0x140c18085d30cfa)) (q (w 0x7cc06b860c83e7 0x25bc39089a30aae 0x218c72680b7041a 0x24ac71b89131c7e) (w 0x7fc17b40d78136 0xaec15b81db047e 0x1c8c4d183370aae 0x2dc06b87a10f3e)))) (q (q (q (w 0x38fc4318e4d0006 0x7ec21188e90832 0x26c4958e371226 0x35e723887f0602) (w 0xcdc0f9829106b9 0x268c38c87970aae 0x211406b86f512ae 0x38fc4318e4d016e)) (q (w 0x38dc48981fb085a 0x183206bc09b1256 0xcdc68681f39516 0x2dc42289570e32) (w 0x218c04d892b1c9a 0x80c0f741fd9c7e 0x391c43f8bcd124a 0x38fc4318e4d0006))) (q (q (w 0x1ad406041ef9132 0x3ec47c80cf090a 0x1b8411f81f101f2 0x2f3435d89250406) (w 0xb544b788090e3a 0x24740fe81ef0576 0x391c43f884511a2 0x10b471f88631c9a)) (q (w 0x38dc48981fb0852 0x28c4180809b1256 0xc1c4998303060a 0x24c405b80d71132) (w 0x11e437040c18a06 0x80c5e68924819f 0x1c8c37b8337019e 0x247428180c10f42))))) (q (q (q (q (w 0x218c7268e47108a 0x28c404d892b1c7e 0x226418389330606 0x1b5a060c0b701ae) (w 0x4d43c788090592 0x7bc3068bd30712 0xcdc15d8d0d019e 0x1db439186f71492)) (q (w 0x24cc06085570ee6 0x226451883070606 0x211448e88d301ae 0x393405b8e4710fe) (w 0x10b44988e3f10c6 0x38dc48981fb0852 0x241a060c09b1256 0x161c6f18505078e))) (q (q (w 0x174c49288d10cf6 0x241c1e38de281af 0x174c06b89331796 0x393405b8e371226) (w 0x24940ff809b1256 0x35e71f88630406 0x2f3c4998bcd1055 0x249458889071796)) (q (w 0x218c72680b70406 0x108c47484191c7e 0x24ac71b891303f6 0x2e3207dc5030136) (w 0x1bbc02080a50032 0x234407d82eb05ce 0x244c4e98e47108a 0x1c644ae8e4d1c6e)))) (q (q (q (w 0x26c49580b71c72 0x315a07dce3f10c6 0x78402080a50032 0x6617582e70dde) (w 0x1414483854d181d 0x16ac3bf86db08ea 0x80c06b89250c1a 0x247407d81d70032)) (q (w 0x10b4723884511a2 0x7ec21188e90852 0x38dc48989d30a06 0x1c644ae89571c9a) (w 0x2dc71c871f1492 0x38fc431809b1256 0x419081f28033 0x241c28485051266))) (q (q (w 0x1bbc0ed8c5f0792 0x39340018e371226 0x38e438f8a490a06 0x218c04d892b016e) (w 0xe723887f1c7e 0x2b94415812b1905 0x23e440489071742 0x38dc5cd803d0a9a)) (q (w 0x2f43ba40419c7e 0x354463f87ef05fe 0x20ac483854d029e 0x1044998be50a12) (w 0x6444c800303fe 0x274c38c85030d92 0x23a430080c11c72 0x1064211842d0852))))))))) (q (q (q (q (q (q (q (q (w 0x2dc71b891303f6 0x218c04d892b1c9a 0x196457440039c7e 0x61a001c03b0006) (w 0x6606680f7013e 0x244c05b819d0005 0x5cc04840039c6e 0x15cc0b881208077)) (q (w 0x6fc58085788083 0x27e1898e388137 0x2ce2052c4eb163d 0x142426d40b785a2) (w 0x9fc05982fe817b 0x35e0f285a28183 0x153a07dc03f1151 0x17f46ec417182a2))) (q (q (w 0x5ce2a585491a42 0x1a540ebc0831bf1 0x7be3ae84e283c3 0x340078a3b1171) (w 0x2ee409141f18012 0x7ee1f683d083e7 0x32b20fec43d16dd 0x17d45b5420d83fe)) (q (w 0xc8c06e42f78b5a 0x14e40dc857285ff 0xd7655f8ab8862b 0x16b41c4cb6b1655) (w 0xd760b0835c878f 0x1c844d18d5f0ab1 0x6bc131885514b2 0x352c20c87d711c2)))) (q (q (q (w 0x30b438683e306ba 0x2dac0b088a30bd6 0x120415d85ad0bea 0x6bc53c8c2c835f) (w 0x5842d685f516d6 0x2104559888e82c3 0x17241f580ec835f 0x34e0ca80d286bb)) (q (w 0x4921e4cb911655 0x31942bc43e78a96 0x1a404c8033023a 0x15fc54281728133) (w 0x9ec438411d8d2a 0x9ee2a58e2c82e7 0x18ec1938b430681 0x237416983a6887b))) (q (q (w 0x23b222cc54b07ce 0x313c180845d81ba 0xb543fd445f8666 0x11ce5a48ae510e2) (w 0xc1447685391039 0x1c641998c4f08be 0x117e15d84730d92 0x11ce3fd82d5074d)) (q (w 0x1164451845f032a 0x222c0a183e711ba 0x9ec2a4854b11be 0x18ec2b3843c88b3) (w 0x117e0dd8dae887b 0x2dd413a82e31535 0x14444458143136a 0x1b2c5f342e3903a))))) (q (q (q (q (w 0x117c54782e31b52 0x237c078843d11da 0x15242a583e711ba 0x35fa078c45904f6) (w 0x1fea21ec1c1138a 0xf9c2a5843d01e2 0x1c646c940f188b2 0x34c57288710d92)) (q (w 0x28441db40d3832a 0x1a54087443d8ba6 0x21544c98870821f 0x1a6c1018655049a) (w 0x7fc21e810f11ca 0x6d4046445f91ce 0x89c114881d07d6 0x10f4281851117e6))) (q (q (w 0x1a0434185d3076e 0x117c175895d0f72 0xdc418380d30ff6 0x18ec31e866911da) (w 0x237447388b90c6e 0x152446f888b0286 0x3c4451845904f6 0x2361f385b10a96)) (q (w 0x34c180830708b9 0x19d45ff855f0ff6 0xf9c46e88e7011a 0x152446f888b0286) (w 0x3c4451845904f6 0xc1c069408d8a96 0x385c26888ed0ff6 0x3c4451808d0cf2)))) (q (q (q (w 0x222c0a1827b08b2 0x23742a488df11ce 0x322a046c3e70a96 0x19544388e59050a) (w 0x152c2a4866d11ba 0x34e13d83e7011a 0x1b4c199898716cd 0x3772078c1950e46)) (q (w 0xedc3c687c3192a 0xb4c438443d91da 0x237407886551146 0x15fc314843d0576) (w 0x287c33886370af6 0x2341f3827b01a6 0xf9c46e84730a96 0x195446e40d38a96))) (q (q (w 0x2e1c3a0443d8a96 0x21c422cc28115ce 0x152c13d80d3087a 0x372a069c08d0a92) (w 0xad421c80e90166 0x23a41d386291bce 0x19cc2688c3b0ca2 0x22e434a80d30cf2)) (q (w 0x2341f3854b11ba 0x21c42c78c1881a7 0x237404680d30caa 0x131c5eb427b8a96) (w 0x2d3c69a443d8a92 0x18f432a887115ce 0x237413d843d0cea 0x34c04683e70a96)))))) (q (q (q (q (q (w 0x10f61908b4a84f7 0x22e42d889cb15a6 0x34c04683e70a96 0x237413d8a8888bb) (w 0x63c40e427b8a96 0x117e180831f0666 0xc438857f15a9 0x152c46e86510caa)) (q (w 0xf9c13d866b011a 0x1174476447381a6 0x11d62a5855c88bb 0x37146ee831f1ba5) (w 0x1d8c3c6845d0cf6 0xa042bd845b01e2 0x19440018ad51cb2 0xb4c16a88a30ff6))) (q (q (w 0xaec335847308ea 0xf9c04680d304f6 0x15242a588df11ba 0x4ac28184de81a7) (w 0xc8429d82fb0d22 0x9ee3918d9281e3 0xebc0c784e30ec6 0x24bc494882f116a)) (q (w 0xc04190831f0632 0xa046fe873687cf 0x3c46b584e288bb 0x249a078cb850256) (w 0x24a469384738c9a 0x1d7c4f78db711ea 0xbe40ff822b01e2 0x2e1409580d307ce)))) (q (q (q (w 0x1afa078c57b0502 0x2b04491885f03b6 0x83c5908dbb1b6e 0xbe42b1853903fe) (w 0x2eac29d86911a4e 0x152c06985490642 0x1d8c37b8281170a 0x364a1f3c75f13de)) (q (w 0xc6441788b5031e 0x7fc17c8301063e 0xf9c49789291b6e 0x1d8c3af872313de) (w 0xf9e2bd828101a6 0x1b2423ac4a7030d 0x22d40c78d930e32 0xc0418f8319105e))) (q (q (w 0xbe4107886688f3 0x23f45c2812b08f2 0x217a23cc0d3125e 0x140c1078d4d0106) (w 0xc8429d869105f2 0x34c07883e708f2 0x3c61408b850256 0xc8429d8d270d65)) (q (w 0xf9e14085491216 0xf9c07880b90e81 0x3c62a48281170a 0x34c1908e0d13d1) (w 0x11e60e186ac87cf 0xf9c242ca2d11f9 0x14ec6fa869087cf 0xf9c24283211756))))) (q (q (q (q (w 0xf9e5c280f10a92 0x2ba2242ca7f11dd 0x55c00689cb18d6 0x1a3c17e855f0a72) (w 0x149e19085491312 0x194445e8d5d1395 0x15762af86950006 0x1e522b3c6951ab9)) (q (w 0x2400688cb1606 0x14c42ae86448b0f 0xf9c13f85270b02 0x27a2078c67b01e2) (w 0x15ba1f3c695048e 0x1a541b882470106 0x8ac11885ef01a6 0x234a293c3210d22))) (q (q (w 0x149c2aec8bd0ca2 0x1a5410987888a4f 0x16ae6d889e88adf 0x1bfa2dcca270a9d) (w 0x17dc30c431b8636 0x2e9402245d9888a 0xc645f145f780f2 0x6246dc85f68bfb)) (q (w 0x17f445245f784d2 0x17dc3fe8189032a 0x1146bb8be28bef 0x17e413485f700f2) (w 0x62c3fe45f78312 0x9c440f834305a2 0x62403c804508a2 0x9c40c486ac84e3)))) (q (q (q (w 0x9c40ca88a484e3 0x19f60c788a48bfb 0x319404d468b84e2 0x25404b83fd0066) (w 0x1a5401e84530c32 0x1ff4345881f080a 0x17dc0c488bd0bfa 0x25e1378271114a)) (q (w 0x271a138c19d11e1 0x6240c587fd05a2 0x1ab4228881f008a 0x17de33e84518312) (w 0x17f62af8ad11601 0x267c061824b00f1 0x114445281950ffa 0x32440c485f7103e))) (q (q (w 0x11442fb881f00f2 0x92c0168c668497 0x6543fe80c51a6e 0x17dc40f8451114a) (w 0x5dc04d467d917a 0x31469b867d00d6 0x1ff42fb881f117a 0x5de22888a5032a)) (q (w 0x17f4090802103c1 0x1ff4125802d02ee 0x22f4202819501a6 0x229403c80970312) (w 0x5de2fb881f08a2 0x1594090802103ad 0x25c06986950312 0x6543fe802d080a))))))) (q (q (q (q (q (q (w 0x207c0bb84c5114a 0x8622880790bee 0x22f40108c990135 0x6543fe802d0312) (w 0x207c0bb84c5114a 0x8622880790bee 0x62401085610075 0x6543fe802d080a)) (q (w 0x207c0bb84c5114a 0x8622880790bee 0x3140b78d370121 0x6543fe802d0042) (w 0x62445e8177098a 0x207c22888a500f2 0x114445282710bee 0x22943df8e648043))) (q (q (w 0xee01087d90332 0x1f6401d818d103d 0x64c3fe403b8042 0x8601087d90076) (w 0xee4c28c650991 0x1c0a04bc5090aad 0xf204dc0cb15b6 0x3220b7c6950cc2)) (q (w 0x195443d41778932 0x26cc47e41d791ea 0xcda125c5d30baa 0x169415d824b14c2) (w 0x9c601086710cea 0x10421c6c38d0b09 0x75a202c5ad04de 0x349c10b8cf51b42)))) (q (q (q (w 0x25e418f87a705fa 0x114618f80448823 0x114417e81ff0821 0x1de40ea840511ee) (w 0x36b40958c51103e 0x1fc3648a55030e 0x1d419b87d90e32 0x1ff470f8cf10582)) (q (w 0x180434b803d0a9a 0x20ec04188dd1c12 0x194c4bc80211176 0x8ec02288731c8e) (w 0x23d42bf844a8477 0x23f417f881e880b 0xbfe28185090a16 0x33d42ac84ab156d))) (q (q (w 0x1f646938431162a 0x91c12582610462 0xea4601820f03ae 0x4ac301802109c2) (w 0x391c11d801b1b8e 0x1046022897910e6 0x1c8c3698af5066d 0x371c09584110ec6)) (q (w 0x6c4398021008a 0x36423b44118476 0x10a409984df030e 0x11442ac881f085a) (w 0x1c8436489af1346 0xc0419a89d30e32 0x194c01088f30822 0x32ca06cc8f110e6))))) (q (q (q (q (w 0x33d461d812b0c52 0x385c33c8673030e 0xcdc19a82bb0546 0x1dcc2d287230da6) (w 0x153446e8d430a42 0x8445e80d911de 0x6c6c0860312f2 0x23c44398e470476)) (q (w 0x3646dc88f681b3 0x36611d801b008a 0x6a208c6610fb1 0x112e022823b1b72) (w 0xcdc4ac82bb1681 0x1e843cf87231346 0x2a7c0a7840488a3 0x174c5ac8cf517b6))) (q (q (w 0x237421185030c1e 0x25e417f88ef0a9a 0x21cc72380451b02 0x207c0a78dc6880b) (w 0x169419a8e150602 0x10143d084510e46 0x237422588f70846 0x36417f88ef0a9a)) (q (w 0x36044bc802111e2 0x391c022823b0036 0x4ac6e340d990e6 0xcd41518301030e) (w 0xbfe39186d3066e 0xbfc3d0824b0c19 0x391c01085a51442 0x33d4286867e85ff)))) (q (q (q (w 0x9c450f872f0c6e 0x15ec0ea8c3b0ef2 0x183c2dd8421083a 0x22ec45e88f30496) (w 0x23741d786030ca6 0xbfc2a48cf11c12 0x360406c811d03ae 0x25e411d801b1c8e)) (q (w 0x1f0c3c6804510e6 0x111c1318d1484e3 0x23da202c603117a 0x75c17f840504e2) (w 0x6c06c8d81023a 0x25e44398e470476 0x13443fe4271808a 0xb0615d82c10cf2))) (q (q (w 0x1c7c3918a4904e1 0x75c17f82c1066e 0x6c6c080d9023a 0x391c4bc80210476) (w 0x37a206cc04510e6 0x13fc583423b8c06 0xf420c8d4b1c3e 0x845cf8c2d04da)) (q (w 0x9c62a8804512f2 0x6c160c8111ce1 0x2c540db87d885ff 0x23dc502824b103e) (w 0x23c401e82711c3e 0x8404188dd1c12 0xbfc67884ab0036 0x391c06c88a50476)))))) (q (q (q (q (q (w 0x2584022897910e6 0x2294022823b0036 0x92c2de42ff81b2 0x352c36588f70f0e) (w 0x7fc1158225030e 0x18a45c282f90256 0x258434a8c290af6 0xbfc3388c4b1c3e)) (q (w 0x8ec00d80210632 0x21cc72380d9114a 0xed217fc04512f2 0x1b1c73143b58476) (w 0x33c401e87fd1b5a 0x382430088110d2e 0x8ec00d83b511ba 0x92c30687a10da6))) (q (q (w 0x25e417f85a51442 0x229402288731c8e 0x43c1b842ff81b2 0x22f461485b1042e) (w 0x229411d85fb16a2 0x7c31e804501b2 0x391c17f88f50afe 0x135206cc97910e6)) (q (w 0x974208410f807a 0x8ec4528db911ee 0xbfe06c80450c06 0x26840498b330d9d) (w 0x2b2411c812b0ba6 0x36fc4cf821500c6 0x16943fe81b7103e 0x1eec14c8cf4876b)))) (q (q (q (w 0x13044c486090852 0x281417e87030d96 0x55c099850b1b5a 0xed400282c119e2) (w 0x22ec479866b050a 0x391c329864f0042 0x6dc40f831910e6 0x2de416b8e1f0ffa)) (q (w 0x70c4788979049a 0x95c3ec80450d5a 0x6c06c8255114a 0x2044477428585fe) (w 0xb060418a0511ba 0x1f0c09586d31341 0x18dc3148a7b170a 0x92c50f867119ea))) (q (q (w 0xa146148e7d03ae 0x23c416084ab0ffa 0xb5c70f86ad0386 0x207c4bc824d16f2) (w 0x1f6412a88a5036e 0xbfc00d80d904ae 0x82c02288731c8e 0xb62105c2ff0036)) (q (w 0x159461e88f104e2 0x18a45aa86730956 0xf8c11585ed05f2 0x2e7c70d8d4b15f6) (w 0x22f410588f71442 0x1144398e4712f2 0x11617f80d9049a 0x34a06cc63d1ac1))))) (q (q (q (q (w 0x30f44ff420b8106 0x95e2678b2c8497 0x3172138c0a31396 0xa1611282311a4e) (w 0x3452160c1e71551 0xbfe4e585310b5e 0x120201dc1b50075 0x11c21dace11168e)) (q (w 0x101624584ed0176 0x1cc2208caa10ae5 0x21aa20ec4ad0962 0xa5c5364421986e) (w 0x6407b81f7002a 0xb1a14bc0f9066e 0xb1e19a833304b2 0x25aa225c57f0229))) (q (q (w 0x63c52544518c02 0x12662ff85ca88ef 0x306214bc2970665 0x208445344c183ca) (w 0x130c2218dd08993 0x20b2261c5d1099e 0x104a267c8b3031e 0x130c221854b0c02)) (q (w 0x24140a188968827 0x13b602d88a88987 0x394a11fc255047d 0x375412f820f0632) (w 0x177c0fe44ff8d2a 0x14361f58bfc83fb 0x2a922c2c48f0301 0x47e08f81230746)))) (q (q (q (w 0x8e46f1805103f5 0xe8e10b85e518b2 0x352a2d7c54b0079 0x2a44e045df844a) (w 0x17f6328899e8bef 0x182613f82810eea 0x1a5430481751119 0x71c0b686908c9f)) (q (w 0x2aec6a289c70462 0xe8409b467d8642 0x182401182b10502 0x149a1d0c2ad0d8a) (w 0x244e585278cbe 0xed4105468b8502 0xa0415683a10d16 0x1a2e32786090036))) (q (q (w 0x16c400819509d9 0x62406f885b09db 0x1e6c5e981568d37 0x25a35acc59140e) (w 0x1b1647e818712b6 0x1b14363c6510005 0x274c0478a968d8b 0x8b40e483010466)) (q (w 0x4ac6f082fd1a4a 0x36d4054803f0d8a 0x4cc25f403f8502 0x61a362c12b1bc2) (w 0xea45cc46d78d92 0x1da42ac8419081e 0x25cc28486c50dae 0x153c242803f1b6a)))))))) (q (q (q (q (q (q (w 0x8c00e80cb0502 0xab4073801b0d36 0x12163288e70807f 0xfc2a6869b8006) (w 0x16b410b801b0d6a 0x1a2c2d181370b02 0xa0434a864f0742 0x8c00482b104fe)) (q (w 0x12d43e3403f8c12 0xe8612a8a9e826f 0xfc72086010d35 0xa0415886090046) (w 0xeaa01fc03f164a 0xeae6328bad0372 0x10f2304c2290125 0x17d4666443d8a6a))) (q (q (w 0x193e15882810b02 0x378c1e28acf0901 0x3432782210bba 0xa041da82ad007e) (w 0x28fc64243c5855a 0x24422eec8a91222 0xc4c4d5464f87f6 0x23d445288fd103e)) (q (w 0x2b4a345c6c71442 0x19a4087828906de 0x1b5e1ba85dc8d8b 0x6c373cdf3007d) (w 0x1bfe10a82388deb 0x1a6e37a82810d35 0x1bd649782551169 0x2442389c03d01d1)))) (q (q (q (w 0x1dba213ca67084e 0x1a6a38ac55904aa 0x34c38947339736 0x1a6c20086e70e66) (w 0x9fc01f8005078a 0x1024184868a807f 0x293c0e48091011e 0x1a54648806313f6)) (q (w 0x152c01e8dbf0a9a 0x1cfa1e2c01b000a 0x2014406840984aa 0x102447a468b900e) (w 0x170a204c8fd11ee 0x88634a822114fa 0xf1646382810789 0xa041e282510035))) (q (q (w 0xbf43d7859c878b 0x85434a822d0462 0x18e03187108b3b 0x18c12845c3800a) (w 0x324400d81c90b3a 0xf14703874f0556 0x152c0028281007a 0x9bc66d40639be6)) (q (w 0x16417886fe878b 0x115465485ed00ce 0xf146be81c90b86 0x6c64882150736) (w 0xed416a806305a6 0x36fc3d440598502 0x1434a861b0c32 0x6c02c83c505aa))))) (q (q (q (q (w 0x1661408063076a 0x16602c821b1305 0x27a033c1e50dbd 0x288447e84090d56) (w 0x229436385a50816 0x7ca04fc01b0d8e 0x27ec5b88bff09a2 0x381c01f809f0312)) (q (w 0x9ac26e409f8502 0x163c110809f16f2 0x18c14082ab1c0e 0x16602c80671922) (w 0x1b1c033c1e111b9 0x166140806300b2 0x17da031c58f1c0d 0x16415b801b03d2))) (q (q (w 0x13fc13f82d3007e 0x16046d1409f8d3e 0x1a5415582d319f2 0x19f20f0c28108f6) (w 0xf40f08b7904d6 0x126204fc09f09fe 0x27c50141e1843a 0x2a44fa409f85a6)) (q (w 0x13fc00d809f03e7 0x18bc2728b36813f 0x108c6b7421b95ae 0x354478421d8c9e) (w 0x6ac19542219296 0x62442d80de85e3 0xba438786d10442 0xbc447f88010286)))) (q (q (q (w 0x6ac44882d3007a 0x9ac4b24221813e 0x6ac00d8301184a 0x14a4508806285e3) (w 0x1b2c4da8a57121e 0x8d40988b09122e 0x208c0c48327044e 0x9ac0db8343067a)) (q (w 0x27c448801b12ca 0xad406582b30356 0xb4c178822104ea 0x7cc0d5801b0152) (w 0x2222031c1ab0036 0x1b1c3918ae712fe 0xd4c1aa83a10f42 0x18bc36341ab84aa))) (q (q (w 0x6ac20c85770cda 0xd4c1aa81b90576 0x232c46d8c7d117a 0x6ae00488531142) (w 0x2eb40d58aad1ca1 0xda41d541ab8372 0x22b20d5c1ab06da 0x182c37a82550baa)) (q (w 0x11d45e241f38c22 0x8864d786c90266 0x3794140805302c9 0x314c18088151676) (w 0x41412a8e390576 0x177a082c67b1052 0xc1c40a8de50456 0x187c70841658602)))))) (q (q (q (q (w 0xccc19a82bb049a 0x17d42d682f702ca 0x4ac5754105820a 0x1c643648ae5035e) (w 0x205c41680d5020a 0x19545b888130fd6 0x59626b864d0d8e 0x20ca178c2210e31)) (q (w 0x1e8c36c88431b26 0x162431b86391c22 0x59c70e8c45090e 0x4cc11086c10f72) (w 0x144432686510caa 0xc4c19a81f50576 0x121c51c432b95e6 0x1ee40b38e1d188a))) (q (q (w 0x211c09982210d82 0x1934328832b123e 0xc4c19a81f50a22 0x348c442432b95e6) (w 0x15fc0ff83a915aa 0x3e21cdca1117e6 0x12ac3fa80d50056 0x38445aa82bb05aa)) (q (w 0xe6c45685d5115e 0x18e45d487a30db2 0x121c14d85d30c6e 0x59c342868307d2) (w 0x20dc459851102d2 0xae09988ab113e 0x18dc4568bdf115d 0x894319857f1a96)))) (q (q (q (w 0x55c05d80b90456 0xa046f28b3b1cae 0xac180830d110a 0x88435c86c10f72) (w 0xbc419588b310d6 0x1b1c32a815f0a22 0xae26b864d0ca2 0x29e40afc5a70fa5)) (q (w 0x22120b3c8a10dd6 0x12242848e590cba 0x111c31e8a371152 0x17544578ab902ce) (w 0x358c0c041678ba6 0x2cdc247846d0916 0x2ac20b4c57f141a 0x2c4674818110ba))) (q (q (w 0x88626b84710176 0x1d840c384a709c5 0xbb438786d10537 0x18f4110863504ea) (w 0x6c442814302d2 0x84c10b8229044e 0x15fc110c1ff0752 0x59c4568a1117e6)) (w 0x22cc26b86c70ba6 0x21ac01588170c9a 0x1678caa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,1982578),(12,86448526675474819022266387),(13,1425454),(15,9187577560622870315190),(16,704545),(21,7084112724291506929693),(29,8892344075502973329561),(30,123160269013145),(31,1121499123834839191),(32,557140121031123836629127708808),(34,1491030),(36,12175328513094859710491),(37,1121530462734917785),(44,76171514118675878886400139),(45,105563317608481),(46,68010268667061703579771020),(47,56825417187140972361957516),(49,123160269168823),(51,1004415979151999062),(54,1139547611231649853),(60,12886425686),(67,309520072839559989372977274906),(68,16644964464),(70,1080987620593844302),(75,12987070831177367224352),(76,4564057202517696902920782967152785),(77,3245559438304858114588407809441818),(78,309515236545801054768156917789),(79,1008928925031030967),(81,8302034753245873905809),(82,8781708649257825427667),(83,16617236399593237087901235419493253126),(84,106115153797167),(91,1013416031648407705),(92,133605830647955),(94,12765709902292852555850),(95,16616891588724640790009755555990806549),(96,842273747041968275),(103,6125535305539846956169048141152290),(105,131956496654414),(107,1071980969417171119),(108,9187582064222363287746),(110,1139547611231649980),(111,123155504037921),(117,12215058583),(118,71939794188743398680805580),(120,626470204061668955872046833847),(121,5760432135305116150217077826986007),(125,8265145753304180457519),(126,123157516910679),(130,435602806809335369598260161832425443557404),(134,16644685871),(135,8265145767050023076014),(136,136355683876942),(138,71032730835103358228185226),(140,9335151509913206481083),(141,1139547057717436570),(142,8966176089445299085487),(143,547231159739103878495264227476),(146,16644685902),(154,136902688039065),(155,5608458770086332391440),(156,1022612225890252600466699935773),(162,222853085791537283609668050962),(170,999919526887243932),(172,119859250954395),(173,1013426478418354370),(175,113262583742528),(176,9335174030109896605774),(178,475416128800924194493820166172),(179,58033051518463020775243808),(180,4949509653182535875366422599409804),(181,1071985917689413819),(183,1008928924628099217),(184,8265145761001031032979),(185,7600878276727670267955),(186,1071957328507822215),(187,121506505072786),(208,7084252339176946802713),(209,11806208973588706598929),(212,1008911879848984609),(213,2810232856133898285077960847248837532429033617),(215,10552519497145680920598),(217,100065759387672),(219,12953297041),(226,1139547611231617225),(233,34458075451054643992657938),(234,23757471843),(235,15704965226),(236,1819509228529057826),(238,126039482375448200147861563),(239,869282699550007432),(240,1062978719843836079),(246,86742825904327642453377050),(247,1292583126337929242),(248,13826023568),(249,7464550728467797665528642026471471),(252,34155991763778153507848224),(253,995415378242396298),(254,616566986015720788630431178946),(256,1085498364362350737),(258,2170465435547780508135207559380998),(260,34156139369260888915304480),(261,131956496654383),(262,132502963740715),(264,873794546454290578),(269,1099011914909606109),(270,72543814246047864993816657),(271,1433766),(272,22747329091406778153887576614661796707327457886240),(285,12953542831),(286,129357461045743320324898842),(287,11142342363015744405542),(290,1071952929991475249),(293,76473745663660875314561177),(296,16241524783),(299,1013431975439179921),(312,9335065933272002535569),(315,1032515441575152628214060523546),(316,136905372336237),(317,15975704588691050037280),(318,11289920813158069854226),(322,9335174000970892230833),(324,9187577550176569983128),(325,8744747586220979339412),(329,113262583988288),(331,29233222134314316329596799643072931738253458063370),(332,517249969341432039186687935647780430217282),(333,129667846101154540663603226),(335,11585037196439035723823),(336,940910601039015841510602686524),(338,132502896386091),(340,896306371543924372040243961903),(350,455617246170867498827846647840),(352,113811198918791),(353,113261912186927),(355,7870367244415686452791706793541649),(357,136353267695736),(369,8458366505848381863178694665289771),(370,338961284848428135698095045796399273082912),(377,1022417731935420554),(379,16712081603),(383,76473450493249244508995760),(388,130857655943345),(389,247607957310049706232072331270),(394,9335065933273478963345),(395,1288114711417847833),(397,869297544165040273),(408,11806425149670160793647),(413,616562149832759420304114294929),(430,71939794188743398680830158),(431,76169927396920719559073873),(432,85772108308513),(433,14794739153262386675778),(442,111225787599529900205940815),(443,16617114724944771795730637837180223498),(444,136905372598448),(446,579421832517504857892526833799),(447,1139547611231772854),(449,113263121064070),(452,1071984269831291080),(454,4427691500184877203490),(457,14351864159359312551942),(464,111225787599529898595065903),(465,76473229042237919871852720),(467,113261912186958),(469,75263934305752916883120273),(470,136353267449976),(472,130855911104678),(473,792721505884709000),(475,8855491110951476633678),(476,827043686533867342118183862342),(479,123615100178949695544049670),(483,9187564047074604990664),(484,8781695138458137903298),(487,1053963823470985419),(488,981897982156300426),(489,102816284025002),(490,1053962173263995018),(491,1053962173398212746),(492,139100771532939),(495,20771479611373918284407259527203119136),(497,16712081597),(498,932345738247078023),(499,122607359049807),(505,12550815771),(509,1080947480969617497),(514,14832787611),(517,16241623068),(519,114363102478534),(520,68010268694098697191440544),(521,1013423726350508177),(526,123314123386405015691821122),(528,31905163606905011477421262028679675921),(531,1080987069696835665),(537,8117414157133615890577),(538,589330189162323218805938503818),(540,10201784459),(542,139103322087611),(543,16980222109),(547,1121529914053107925),(549,73450914515725943349526666),(550,8670924591577570017474),(552,123709018464457),(556,1094498968896233655),(558,73450287164279157398134922),(559,96721666479011841457004600),(560,123710024106031),(561,940906974040123966614305194044),(562,2028466291749516060052333485178886),(563,932345738448478343),(564,837753100084912186),(568,119860996235410),(569,136355146186839),(571,1441187618846343197),(572,123708011667601),(574,309519165923789306921090285597),(575,1121529913046376658),(576,136905372663992),(578,13825368111),(582,1878069771875614780),(586,534845714274322054591687049350),(592,139104597450940),(601,2031838),(604,123155503849561),(605,1139523968375832736),(607,702645111263797276),(608,1094477526137757871),(609,1080983769819512859),(610,842259452384034902),(612,981890282352754721),(615,1116998271174115361),(620,7343049349592778218679346689310730),(622,13825851536),(630,123158188458017),(634,1071980970021150855),(640,2535581007247682056356713288040480),(646,923349534779777160),(647,75263491412736369298186390),(650,123314123386407213708361757),(652,119859250946183),(656,34155991763780352463994912),(659,76473487328189497193595067),(660,1062978719844131005),(669,139104127246514),(670,113262181335098),(672,16644276252),(673,122105197422657603906060313),(674,7674773372954173571119),(682,1135026965348057115),(686,1982659),(691,75263971203753460492591283),(695,1058470172212830383),(702,8080601748622762098766),(704,16242262243),(705,124804368777350),(706,66498779342142890883367052),(707,856725236540863436596032790607),(710,9187577560621595115719),(712,3394610782210772647958),(725,101167352135759),(727,122609439457433),(731,1425425),(732,8228229754855877968025),(738,1071984267952054407),(744,1013428677307007121),(747,16644177936),(748,1085497266461343889),(749,8302034738949739716753),(750,7464550728467797809687260811755567),(752,76473745654664123098087611),(753,14647165200672710262850),(756,76473745663681218024734920),(766,80273610948723),(772,936845490993111176),(779,132507124957359),(785,1089951383434608727),(786,138548129792047),(796,13724918087124272185396),(799,139104530211029),(801,16644243480),(807,1080987066072694873),(811,1837534626315943990),(814,3579082731498989117472),(815,139104395952315),(816,130854434496657),(817,76473745663655377353769117),(818,5756068766866727477337),(819,1008928926775509088),(823,131957033476281),(837,7464550728467797485379706511810584),(841,9335151509361906958493),(844,14351864145614343323654),(846,14499438098204019736582),(848,1747451634491129890),(849,14942159955973048975366),(850,15089733908562725388294),(851,1842027226665910306),(852,136352327458880),(854,106115422748817),(855,3547451),(856,14056981996249688064074),(857,16644784218),(858,76473228961166529441972362),(861,3449113),(862,3547417),(863,91281500304216125042147366),(865,3416349),(866,344407132271714632725539524128721899733144),(867,1982551),(868,3383583),(872,3514655),(873,3547423),(874,1769969632627982370),(875,4103680161037077476063644573151854575995183151),(877,14499591248083033849922),(878,1801505829296980022),(879,1004405532986228875),(880,6125535304633078786466832821059618),(881,19940793260981850029514220887196844084),(882,155186539079191546771280519075977541050402),(884,262473513392659556898819031050),(885,1085484072456175761),(886,2974049),(887,19647258394225192691089440),(889,3481903),(890,9298239982621621100591),(891,3547439),(892,534850550051387489403358281862),(894,36272091640008663909163026),(896,75263934238195621655978129),(897,3579082725447983906838),(898,114857140170669537115316284),(900,1414163272303001629),(901,123159127916640),(902,9187564047073665368209),(904,6493974573458757091462),(906,2535581007247682056352314234888224),(907,80273610948675),(913,3547457),(914,75263934305757314929655965),(915,111234162421339913628229664),(916,1765477032278016054),(917,37783212016548400826384464),(918,1819520227806462006),(919,14942313105852063088706),(920,15052993570294320398402),(925,3219787),(928,1094498968896159890),(929,101167351931015),(931,3481935),(932,3514703),(933,132506252222621),(936,3383639),(939,7674638254519522304135),(940,6368958896100940945220406138454056),(941,12802603372845937917984),(942,2842911),(944,3514715),(947,80273610948709),(952,3219811),(955,1080944184179867760),(957,1099011914909302966),(958,1121502422637977753),(960,133606435012778),(961,8191340768109532520602),(962,1634842402890383392),(963,3416427),(964,1071985919098593450),(973,1139532216458084546),(974,71939757254715157295726786),(979,15906332826),(981,1053922586415644778),(982,657604719695413264),(984,3210003717241516040217),(985,119860996235443),(986,2398346976348357214230),(987,9335110969818904748188),(989,3416445),(990,102266997989527),(991,106114617417881),(992,119860592590895),(994,5111761502069282085085689812615227),(998,1071984268556034183),(1002,1418702609883955260),(1008,123155772473377),(1015,122059751022727),(1032,1794255),(1048,34155991763778151360233489),(1062,123616022660273517168312326),(1067,127558516924591),(1068,73449401725068867697614982),(1070,136904365957321),(1074,130853696225326),(1164,1121502422436864160),(1174,1094503917638238408),(1180,75264413966149124732862617),(1181,12322934001327489499206),(1182,121510599205058),(1183,1071978770998050897),(1184,1071978770998051017),(1185,2629919),(1186,176473763954710),(1187,4612122915974116999197),(1188,9150639005139001606187),(1189,1288079525166710806),(1190,708176663915671775896394014742),(1191,1292568830941724704),(1192,8966135548799832473746),(1193,1008908577555570715),(1194,133606435258566),(1196,1585320401054597185),(1198,3383611),(1199,103366643605651),(1201,8781650092016235274438),(1203,954878033860771985),(1204,129205167055014),(1206,131955220676655),(1207,11806425149669892284448),(1208,4612122917624860860448),(1209,1134990677303369817),(1210,27808651491857247890653210),(1211,16644489303),(1212,2031798),(1213,1982646),(1214,8965991420966902775942),(1216,1085498367919587503),(1217,16174669994),(1220,16980541611),(1221,309504657079788838461712367642),(1222,9335056924423077978290),(1223,1085480772847411374),(1224,12885844032),(1225,12282364079),(1226,1139547611231568050),(1227,122607359090854),(1228,8302034746649273958553),(1229,66498779112442267255906444),(1230,9187573055923060089026),(1231,80273610948694),(1233,3514721),(1234,139104933011676),(1235,1445708812874547232),(1236,616566981956874076480680189984),(1238,707150362641645626),(1239,3383643),(1240,1589821252104241226),(1242,3416379),(1243,1292566082363932698),(1244,981864992377716826),(1245,309519165923766794971609792538),(1246,1134987379708313724),(1247,864771402066083904),(1248,1008886590141939808),(1249,837749804301860922),(1251,12953518240),(1252,76473745663678469447049394),(1253,1139534415615557826),(1254,139103321989277),(1255,139102986444960),(1256,14899347503),(1257,29319845722916825407553568),(1258,122060556427459),(1259,9187573050975391776947),(1260,16913465468),(1261,100065961238662),(1262,1139531664621789362),(1263,12886392896),(1264,819735405792378934),(1265,130853696299147),(1266,106114617442461),(1267,139101174358176),(1268,1425487),(1269,9335174031210079535316),(1270,100617260753046),(1272,2892119),(1273,9187573052623585460403),(1274,16644833376),(1275,14315123807345938333762),(1276,16644522042),(1277,123158188490785),(1278,8781496958632446058671),(1279,1139547611231617208),(1280,11585037213481465954351),(1282,436899197539819542),(1283,139103993028762),(1284,999905230954111023),(1285,16241918016),(1286,134156727967954),(1287,1008923428546789520),(1288,133606502391978),(1289,15973753039),(1290,127556637876270),(1291,3383631),(1292,29319698112943136233275424),(1293,3416411),(1294,1135044010932404336),(1295,1139547611231748312),(1297,136902150979737),(1298,16242311280),(1300,990912328639307915),(1301,127556637876399),(1303,1134992872366907451),(1305,16175079625),(1306,15973507238),(1307,1121529914053034197),(1311,9298240005718076661856),(1312,16175161519),(1313,113260167823388),(1315,1085498366644265136),(1316,3481969),(1317,11806208973589243494429),(1318,596759038582105025218346549442),(1319,1135030266030686301),(1320,130857655943357),(1322,3383659),(1324,11806208971939372072977),(1325,130853629116465),(1326,3023211),(1327,34156139382775536758947882),(1328,1445717610041507888),(1329,1288082823701569558),(1330,130854434504879),(1331,1080977169931051089),(1332,19647258443769185967489047),(1335,55616491363022193669849224),(1336,1823994136123162642),(1337,1071953480082595975),(1338,19647258443765338347929626),(1339,138548129792079),(1340,1085484072456282306),(1342,1071985919098314891),(1344,86447051377356669375610912),(1345,1071959527598186666),(1346,15973458095),(1347,133050571571279),(1350,10551929455767185498137),(1351,623984046342433252482201796650),(1352,7158165463548002771082),(1353,1085491220020134095),(1354,1139544860908855483),(1356,14020088508102268911676),(1357,1032515441575152628765896966170),(1358,9187491977934554128578),(1359,13577366650333239574576),(1360,1013431426891710658),(1361,7084252354570109820987),(1363,1103501219409232066),(1365,113262651121808),(1366,1121520016837673154),(1367,7084387452663326171179),(1369,10552375365460568571926),(1371,874060931337305936670510252112),(1372,136905372827856),(1373,106115422945434),(1374,9150454358654328242328),(1375,1085491219483205826),(1376,1094477526070509718),(1377,1013431976446238880),(1378,136905573728361),(1379,1094477526070542490),(1380,106115422830746),(1382,1013431976714641568),(1385,9335174018564219273410),(1386,1099011914909311159),(1387,133605831188693),(1388,8966135555399117086874),(1390,100067236249654),(1391,16376553667),(1393,1080949682677350433),(1394,1288077324331466777),(1395,1094498968359362743),(1396,2031858),(1397,133603213631642),(1398,132504104689824),(1399,16980541660),(1400,70730351792736862400528588),(1403,13356005721448725102666),(1406,68010268644552503817666713),(1407,106115489947808),(1408,1013429226861772953),(1410,1094477525197996179),(1411,3579064711049474424854),(1412,1288061931168702486),(1413,12765709902292852490266),(1414,119857237680263),(1415,29319845736440270149648410),(1417,13577366650333239771216),(1419,13577312604388730871887),(1420,238046415110166),(1421,626472924403076050965243756749),(1422,122408351372412926619615298),(1423,130857656139978),(1425,136349643104279),(1427,616566981956874076480680198176),(1428,309517654397557380915957006361),(1431,136349106503727),(1432,7158178974346951868550),(1434,1121530462130856089),(1435,1099011914909565140),(1437,1094478076094898330),(1438,15772426447),(1439,1013431976714698785),(1441,139104597016753),(1442,1562802403186180128),(1444,1288077325875019802),(1446,1117024664151318703),(1448,1925342),(1449,12953510063),(1452,1139547611231781084),(1453,1855536378965262368),(1454,1139543212849496240),(1455,12282363950),(1456,1058469622188753101),(1457,139104664576182),(1458,12765709907790410670109),(1459,1288077326546059289),(1460,15385147566806989758493),(1461,15973810371),(1462,9298276039463033012434),(1464,105563586494497),(1465,1121530461929537689),(1467,1139544312227045589),(1469,9335151509363584729282),(1470,101167352135815),(1471,14899593360),(1472,116560246309013),(1473,1008927827197239452),(1474,12550815898),(1476,34156139261156903793066016),(1477,123616834470152191827386402),(1481,133605831123122),(1483,9150449852305653301398),(1485,1818831),(1486,11812593799),(1487,1974494),(1488,1288079527045734425),(1489,8781650099713018028237),(1491,309519165813032273038830600224),(1492,297140974714950986839901093940),(1494,1013431975707648145),(1495,102264245706810),(1496,1049463520096608434),(1497,1441249191900184608),(1498,1139544311153000630),(1499,113262181089338),(1501,1139540462862344379),(1502,136902151168160),(1503,102266795909178),(1504,71937580309202287578980486),(1505,34155991687204313848217632),(1507,8191340768109532520587),(1508,66498742345056558871937164),(1510,139103993299101),(1512,34155991763780352531103776),(1513,1139532215182966941),(1514,869298094390640793),(1516,58639839069354977142194310),(1517,1134992874514653270),(1518,65893320177501174644793376),(1519,14020088509751939129436),(1520,100066027823132),(1523,708163969013839111175342243872),(1524,113262180384815),(1525,9298276039463636992210),(1526,58639839069354975732777094),(1527,7711175922554130087958),(1528,73450951463258936370118850),(1529,133606502392010),(1530,9298086840441269624910),(1531,819750794995089425),(1532,37782510941179011878092822),(1533,8781708649257690849419),(1535,1121530462734844057),(1536,133606636609738),(1537,16309379274),(1538,309514329630138468605683433504),(1539,130857051955366),(1540,56825306493165181198278796),(1541,1008919579114192929),(1542,626456299680560257235109888134),(1544,7084207325725359611937),(1545,708163969013839111175341989920),(1546,139104395952285),(1547,13577366650333038387277),(1548,1094477526137757862),(1549,65289816507427531120648328),(1550,68010268698595699346112665),(1551,1441253589946695712),(1552,995415927595483293),(1553,6369290704535133481679323430084634),(1555,554655172533148424415441158278),(1556,1071984269831094446),(1557,8929061901822569136274),(1558,16712081616),(1559,1094498968963309715),(1561,11584848044703789326362),(1564,113261911916591),(1566,1121515617918664857),(1567,29319698144468880561750041),(1568,15089733922307694616582),(1569,11585361481450796834863),(1570,114859759342597481028821024),(1571,1121502421899804825),(1572,9298280542513911234761),(1574,37781330205425513064038426),(1575,11806479192865622130720),(1576,14942272563556993163270),(1577,11806479192865622065184),(1578,75264524673635164821766338),(1580,139103993299131),(1581,13892968614),(1584,113811735830663),(1585,8301989711203091890223),(1586,1013431425616593053),(1588,133606435135689),(1590,68010268680583500262817949),(1591,1094503914685292727),(1592,927825091357057057),(1593,534854176644378894203255701640),(1594,842270998598467723),(1595,11806208973589042167833),(1596,8043708243427744768027),(1597,100065222451254),(1600,133605831155925),(1603,67103500542408132340056203),(1604,133606435135701),(1606,15973343398),(1607,1085498363825406097),(1608,12550643851),(1609,29319845736440270149992480),(1611,114359947894920),(1613,8117414157133615882380),(1614,114852565058373786924490781),(1615,16980345009),(1616,9187523502581048852632),(1617,103366643761299),(1618,990879889489084564),(1619,136354475475033),(1621,873796744135131270),(1623,101167352111254),(1626,8781668101465398689926),(1627,1085481870144282769),(1629,67707557569739948162424879),(1630,1071976021816295590),(1631,589330189051624733917656432778),(1633,1080980472493310064),(1634,534845714274322056791045767302),(1635,30908242657111673064529238687224348704),(1636,133603750527158),(1637,534854175943384603354314457224),(1639,626470506440742849764356899020),(1640,8302030243599805333661),(1641,557140121215843507535409840285),(1642,129204428857483),(1643,85771571290140),(1644,1071985919098724522),(1645,13825605679),(1646,1071969972824359056),(1647,123158188392481),(1648,927843788289327131),(1649,85771571175457),(1650,15033172023),(1651,12987070831177165439005),(1652,113262583087151),(1653,11812593834),(1654,132506923581610),(1656,14631223386),(1657,119856431841359),(1658,16912924796),(1659,3394610782212584636438),(1660,1139547061408850107),(1661,824256600088977543),(1662,1135043461848514738),(1663,534850549165912247018506551430),(1664,1053965470992777249),(1665,1008926176184057889),(1666,1071980969953902726),(1667,1094505567106941094),(1668,1139543759182545066),(1669,121510666330258),(1671,139103993348271),(1672,32342160285471893807915055),(1673,1135012669683630113),(1675,85772108046369),(1676,76473708774670279739097240),(1677,12322906976431257542726),(1678,68010268631032906560807060),(1679,12986944725439192760337),(1683,1139547611231781052),(1684,75264672270105202342355138),(1685,130853629149319),(1686,309517351981630540618521722909),(1687,153824247165813226898073070772647151149090),(1688,1135028616763613340),(1689,1630427866926506026),(1690,1013432525933666450),(1691,1013426478418247825),(1692,1071953480082710663),(1693,107215268880409),(1694,130307900006575),(1695,132506923581615),(1696,105562780590144),(1697,12987016787981905813536),(1698,1139516821147680944),(1699,8892285521560991825967),(1700,139104932995265),(1701,136905372827824),(1702,12765628834750780792858),(1703,11806749441829015871520),(1705,13355929156955920621615),(1706,74962256325243358967939246),(1707,8043735295270669844679),(1709,6863017556168821358738),(1714,75263934305757314929926301),(1715,136355549880529),(1716,1818703),(1718,1080981022584717456),(1719,927825092632322126),(1720,12282355882),(1722,15772401839),(1724,8855419053355559501905),(1725,16616688747294723640189032772942249990),(1728,1818799),(1729,8855364996965891448886),(1730,1139544312226742454),(1731,109412398870107956041179215),(1732,113261912653878),(1733,12987016787981637378080),(1734,67707852726712808970059920),(1735,37783211921949165929889821),(1736,9150454358654328373400),(1737,11806740428032691372064),(1738,9335174025712454312130),(1739,9298086833846011830353),(1740,7600761199081552486428),(1741,981899631557959818),(1742,76473745663672421998854338),(1743,309519165923789313519502458912),(1744,13356005721448725102634),(1745,1117024664956977318),(1746,1071962825998852256),(1747,936845490255011985),(1749,134700376170642),(1752,101167352135855),(1753,15033327712),(1755,13355924648408021327914),(1756,16174768303),(1757,981870491076845706),(1758,4612208486017445404701),(1760,1013430877135913114),(1761,1121528811319943351),(1763,103366643802266),(1764,1022419930287661190),(1766,1139547061408899260),(1767,73449401725068868234485894),(1770,106115422945455),(1771,96722847007572817363796000),(1773,15101190319),(1775,1008906376451637281),(1777,129758144315562),(1778,1094478076094898346),(1779,1094477526137757831),(1780,130854837248175),(1781,130854434496678),(1782,1071957328440713351),(1783,1085498366040080555),(1784,453138950417373309717425946650),(1787,136903225057464),(1788,130854434422830),(1789,123710024581167),(1793,1071985919098495146),(1794,1085492319867273425),(1796,1843407),(1797,132504977023150),(1798,103366643802259),(1799,119857236893723),(1800,136905574195384),(1801,1121502421832695961),(1803,1139547611231748280),(1804,32342160285471893740584982),(1807,12215058455),(1808,133054732877902),(1809,119860592590865),(1810,16242204894),(1811,102264782405655),(1812,123314123386405014953541657),(1813,102264245534767),(1814,16242032718),(1815,119859855179931),(1817,1058448729051619463),(1818,123159127523375),(1820,11806425149670160719904),(1821,123616354697175890374443033),(1822,1499311),(1825,8929296110446420877447),(1826,130854434562223),(1828,12550856879),(1829,109412398870107956040917039),(1831,102266796662923),(1832,68010268680585698883141777),(1834,138555110088899),(1835,1094478076094898315),(1836,1099011913835569335),(1845,123315045737123898500644930),(1849,1071959527598186635),(1851,157240296472602),(1852,129205167120559),(1860,8597119597583875178641),(1866,136905372336299),(1869,8892402629996791070865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2535828 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22cc2bf82211805 0x88636384d70c9a 0x16c442e88570525 0x31bc0b4863d06e2) (w 0x172c66c8237046a 0x17ec2bf8c030442 0x193445984d70d8e 0x886450865510d6)) (q (w 0x1e343c586d30535 0x1804149429b8b7e 0xeac3e942938c06 0x152c1d480751282) (w 0x20c10188a30536 0x50c450864d1166 0x794646429b8526 0x213c32a886b05e3))) (q (q (w 0x25c414988a90536 0x34cc3a04293915a 0x2cec6f2814703fe 0x1fd214dc6c70502) (w 0x1e3416a86d3062e 0x2cec6e7829b1bce 0x22b41498885063e 0x21ac45081670442)) (q (w 0x1b1c32a88b3102e 0x59e01584d70c9a 0x10643278959147d 0x180420b840f01a6) (w 0x36846db83a911ce 0x7fc33d829b0b82 0x2b04011857b1bca 0xa043a0858303d2)))) (q (q (q (w 0x395c59d814709ae 0x25144b742218d8e 0x1dcc3c682211246 0xb5456080cb1632) (w 0x160c6f381e90576 0x8943a0801b1a96 0x4ac0a3820f0456 0x31bc59d8e571bca)) (q (w 0x1b1c14084d7063e 0x27b47398dba8443 0x1b2473b42938c06 0x41416a8719056a) (w 0x4ac149801b02ca 0xac26b8221170a 0x416363828102ce 0x7a416f80e71581))) (q (q (w 0x235c18f8dcf1bce 0xac3268105105a 0x36e443e41058d8e 0x1f3c52c825d0036) (w 0x59619b824d0766 0x371c0bc806915b9 0x88618f81870256 0x884364871902c9)) (q (w 0xaec08381010216 0x21da083c0eb0196 0x26c04881290ad6 0x4ac4ed8503003a) (w 0x3ac0d881790306 0x20c130801a8137 0x2444b388710217 0x26c06280ff011e))))) (q (q (q (q (w 0x3ac43780690362 0x4ac6e385b6811f 0x26e28484310e06 0x31942b9807701a5) (w 0x26c43b86790b62 0x21bc081848110fa 0x21da07fc0cb063e 0x4a424f84d1012e)) (q (w 0x286c3b4801d09be 0x1b2409589db0a06 0x8840bc81830d96 0x1f3c07580cb01fe) (w 0x220418f8107011e 0x19e207fc6550c9a 0x26c43b8bff01b2 0x8dc61e8d4b10fa))) (q (q (w 0xc7c437806f045e 0x120404d887c81b3 0x3fc0da810910ee 0x41c04787cf01b2) (w 0x220436380cb01d6 0x23e18f864d0caa 0x26c43e8db915b9 0x132c16c4085810a)) (q (w 0x1c3431e8a371c22 0x1cf4024409b8bea 0x178c26d84df0baa 0x10b4256849f0532) (w 0x15642ab8d430852 0x19443b187730f86 0x195443c886d0c9a 0x2e8c29f40498a12)))) (q (q (q (w 0x5bc287817f12ce 0x76416487f10362 0x21c415d82910c02 0x20c4b78e3914e2) (w 0x4ac09e8dc70036 0x12439186d3030e 0x1f3c034809b10fa 0x1b1c33d84d7010a)) (q (w 0x20cc436864d1102 0x23c18f886f10f2 0x21dc0b3802b1026 0x2c3a024c655020a) (w 0x128c2538085830a 0x41443b85090092 0x267461640498caa 0x3663018660811f))) (q (q (w 0x20c03b801b0f9e 0x3fc704887081ff 0x12632a81050092 0x81462880db030d) (w 0xcd418886e103b2 0x3fe39186f70da6 0x1e841d0838d0c19 0x1754326865501fe)) (q (w 0xdbc65f40ff84aa 0x19541598868820b 0x4263148674820f 0x596326889b0d8e) (w 0x38244d180971121 0x9543068be90f3e 0x21a42d28e3d0036 0x225c33984ab0caa)))))) (q (q (q (q (q (w 0x594326889b1c22 0x18a470888970baa 0x2254326889b020e 0x16f2083c6c70afe) (w 0x1af452a82970086 0x1dcc3b487230da6 0x20d428484690aae 0x10e3f98893110e)) (q (w 0x1c8c36986bd052d 0x156438187730282 0x1064448850908d2 0x20d44448c2d011e) (w 0x5063f98893110e 0x1c8c4b7821f0035 0x2a7c122801a82cb 0xea4300893f0742))) (q (q (w 0x2bdc046888b03fe 0x1e343d08d870b7a 0x1754021889102ca 0xb547138141112e) (w 0x15ec0b381070576 0x193444d857f112a 0x1b1c024865510d2 0x22442a581aa820f)) (q (w 0x1f442ea804317d2 0x389c0a08075112e 0x15ec0b382bb05aa 0x193444d857f112a) (w 0x1b1c33d802b102a 0x21a408381e50036 0xcea0a0c0490caa 0x59620081b9011a)))) (q (q (q (w 0x10c16282c901fd 0x224c44388350fe6 0x106438a40438baa 0x1424021803d082a) (w 0x1fc3e881651122 0x193444d888900ea 0xad2021c6070036 0x21a402180cb13ae)) (q (w 0x15ec326889b0caa 0x2fa4363857f112a 0x1bac6a340438036 0x225c6168e110c7a) (w 0x166400d81410086 0x41c0f2858f0b2e 0x195443481670d8e 0x226c444802b102a))) (q (q (w 0x30b2021c0490c9a 0x16b42fa88890792 0x11a412982e481ff 0x22443e88a37187a) (w 0x23c2228a79086e 0x215c00d80ff185a 0x172a07fc8890b5a 0x140430788950ba6)) (q (w 0x41e2ab876d1492 0x10b423280850951 0x1ec0ff81070852 0x1d4419b80cf00fe) (w 0x1da418887230dee 0x14242ab89d30ee6 0x166c1b98893106a 0x225c42b801b04aa))))) (q (q (q (q (w 0x21a4326889b01fe 0x38aa042c6c70caa 0x12ac042889102ca 0x193444d80ff1112) (w 0x215c00d86010d8e 0x31b2083c65510d2 0x100404686711a52 0x21449c8468811b)) (q (w 0x215c083808d1122 0x195443480ff1112 0x226c42e86010d8e 0x38f443440858c9a) (w 0x134433c408d8caa 0x2145f4410785aa 0x195443488570036 0x12b425886e2810b))) (q (q (w 0x142404b85590cfe 0xc443e881651122 0x268c3dd8d9300ea 0x1e843cf87990e46) (w 0x195443486510c1a 0x221c326889b1112 0x5a20a0c89704aa 0x8a411383710c7a)) (q (w 0x225460185cb077a 0x180444485d30baa 0x504046801a82cb 0x169407f889702ca) (w 0x193444d80850b62 0x1b1c26b865510d2 0x21471e853c810b 0x12443488150086)))) (q (q (q (w 0x10e0b3802b0caa 0x124c5238abf09a9 0x17d4708848106f2 0x21655686788093) (w 0x2d0a046c963082d 0x36045bf40ff8c76 0x5040e189188283 0x6c0548b9b11c2)) (q (w 0x50625982d31b02 0x596169826d0685 0x192c36582e311d1 0x23ac1688a8f17ce) (w 0x1f5c0b28343031a 0x23b446e84530ad2 0x152c2a488df103a 0x1b2a0b2c14100c6))) (q (q (w 0x2dc0c48be716d2 0x18642e982350682 0x1a54476851102ca 0x23742a488df1116) (w 0x18c2a5874b103a 0xbfc34840b78282 0x1a5405b83270bd6 0x504031854b1172)) (q (w 0x2dc133898e816f 0x2de0a080630a96 0x50405b80d300c5 0x2a45cd88e080c7) (w 0x375400d8063013e 0x18c04f84b305a6 0x12cc1698dd48153 0x2de05480d300c6))))))) (q (q (q (q (q (q (w 0x59605480d30965 0x274201fc03f056d 0x70c05b801b01a6 0x2a60b280a9177a) (w 0x44405bc0631b86 0x504031809f0a96 0x15a46f78de48223 0x27c576826d0632)) (q (w 0x18c08880a90d2a 0x2b02031c0b70966 0x257a04fc0250046 0x2b9a054c0c1044e) (w 0x2de008858306a6 0x165c05c411192be 0xa0405482b915d6 0xae42cb86968153))) (q (q (w 0x7a415c41418502 0x36f440e41658502 0xc8446f88a311da 0x395c0a581530c02) (w 0x2a403181650022 0x116c1a98aeb0d2e 0x504318863715ce 0xaec6f341418502)) (q (w 0x1c6446f845f0afa 0x61c36586c904ee 0x228c40e88ed031e 0xc7c5c2812b0602) (w 0x180403183210502 0x52e0a086970196 0x9540ca894f16cd 0x239c45187fb11ba)))) (q (q (q (w 0xaec6c0801b0c02 0x4ac0888de701ce 0x5040a58b3b1cae 0x5060318b9f0d2e) (w 0x301a0a5c22b1a11 0x186a0b2c60303ce 0xfc159416784d2 0x205c0c687d2807f)) (q (w 0x17fc5fd416999c6 0x70e31d862e8357 0x11420b0cd4902c1 0x62c54642058876) (w 0x23e17b808e843f 0x321a088ce570221 0x144469642219452 0x6fe0df8412848b))) (q (q (w 0x2a020f0cd3d03c1 0x2dac1e4425395c6 0x7460e886e884cf 0xa12136c00f0b0d) (w 0xbdc04d4285845a 0x52e0a585f08137 0x3152148c5f3199d 0x9845e0429385ee)) (q (w 0x2660d880988533 0x31d214dc3bb1b81 0xc8434742d182a6 0xb8e0dd857285a7) (w 0x3692172c0770bad 0x79426e42ff84be 0x18e4f480628623 0x18a18bc42308f9))))) (q (q (q (q (w 0x1ef4319406396a6 0x25cc28487fe8657 0xcee2ad8559096a 0x33f21a1c63d0b19) (w 0x784687844b1c9e 0x15fc69f8b4d0426 0xe366f7824686e7 0x1a5408a8a7d05f9)) (q (w 0x56402681828737 0xc844ee404d82ba 0xed6109844a82b3 0x17221ddc6951919) (w 0xf1634a83fd07e2 0x382a1e4ca7d02b9 0x1a5430b43e984c6 0xff6555834087e3))) (q (q (w 0x37a204ccdb1bf1 0x5fc4fd4413807a 0x27a447044158312 0x6dc4f284128863) (w 0x3d40c344138312 0x7941dd44378666 0x29ba225c03d0877 0x1a5453944518396)) (q (w 0x2054189889c88ab 0x1340be445f945e 0x17241f680ec809b 0x5f62bb86950af2) (w 0x1196248893d1499 0x1e603c80630089 0x18ba23ac2550035 0x108c44b40a5814a)))) (q (q (q (w 0x1c9422783aa88f7 0xc545668aa68757 0xb545ff43158a72 0x121e3ae8ba088fb) (w 0x122e63d8653150d 0x15741b844939c42 0x327c29a85310b62 0x126611682311a4e)) (q (w 0x8b41188d270d8d 0x353410288dc8967 0x13841d48de311ea 0x8419b8719135e) (w 0xaec0228063114a 0x272c17e86790256 0x12cc45e807911de 0x148c2818225049a))) (q (q (w 0x327c118822d0932 0x15242a58e228933 0x1f6c0198c968967 0x152446089cb0966) (w 0x31ca259c5630ac2 0x158464b44cb8f7a 0x1b1c03c44db8ac6 0x175c09a87ce89ff)) (q (w 0x140603b87d90caa 0x136c2a581f11396 0x98c00d450f81a6 0x136c2a5850f19b6) (w 0x158c2988c1a8a1f 0xb6a29fc5390abe 0x34c4f6848b132a 0x1a54123822b0c32)))))) (q (q (q (q (q (w 0x32405881010ac2 0x37ec00d85310a72 0x21ac52588688193 0xaec15786551026) (w 0x2acc364871919ba 0x132c06481210196 0x152c34a80790a7e 0x12cc2af85630a62)) (q (w 0x143c29c84db02d2 0x4062a584dc8193 0x324080869514c9 0x137a064c4db0a1e) (w 0x1b244d781af094e 0x50c03c85030a92 0x292c52141af8a72 0x14e42a581af0e32))) (q (q (w 0x57c2a58bb70576 0x272c0afc03302d2 0x32425985390a96 0x50c40a41af801a) (w 0x287c16d42af8266 0x129e45089ca8917 0x132e29c881b1395 0xd5445c8b1f04d9)) (q (w 0x292c38c89cb135e 0x14e4281854b0d2a 0x22244e5426d8996 0x136c0c7826c89b7) (w 0x7ec0af84a70996 0x15242a582bb035e 0x57e06484b30a72 0x222c26d8033175d)))) (q (q (q (w 0x14020d7c0c90a96 0x1b1a136c0c90066 0x1a1c0d187190272 0xc1430d8615049a) (w 0x9b440e80d30fae 0x14e4281854b0d2a 0xcc1d284b30ac2 0x4e60d780790192)) (q (w 0x34444ba82a50035 0x50c14888cb075e 0x188a136c8b906aa 0xd413685b513fe) (w 0x272c004800d001e 0x14d428185490a96 0x2dac4e5426d8abe 0x132c182826d0d2a))) (q (q (w 0x1e406484b30272 0x350209cc1af02be 0x4e445184a70066 0x125209cc0c90a96) (w 0x1b1c05b89eb05b6 0x55c19082fb1702 0xd54006800f117a 0x14e42a4802d1396)) (q (w 0x4e42af85630a62 0x152c0f8415f8192 0x4020afc15f1396 0x4401983211c1a) (w 0x4e40af83650062 0x33e407841af8192 0x19e40778de51b9a 0x5dc1d2855f023e))))) (q (q (q (q (w 0xc400582150642 0x14e429a856306ca 0xc6064813902be 0xcc34a89fd0201) (w 0x32409c815f0642 0x47c2458d08823f 0x157c0d782150062 0x3240af83a50272)) (q (w 0x3264f384ba8063 0x47e70782af111d 0x3262b1854b0191 0xe8c07840318062) (w 0xc845748c2d0932 0x152c27f86c7008a 0x3c62a4855f0ac2 0xd4c57389eb12f1))) (q (q (w 0x395c22e413986aa 0xc8416f89790236 0x4e44e5855f038a 0x152429880310192) (w 0xfa430c411b81e2 0x15842a586950bd6 0x27e470c89268273 0x1e432686b31646)) (q (w 0x18ec56f8d9482bf 0x4e4069815f143e 0x3245b8855f0a06 0x14e408d80f10062) (w 0x15fc0be40318a92 0x15842a580310bca 0x1524078855f0ac6 0x32632880788063)))) (q (q (q (w 0x3c640e83051145 0x120208dc20311c9 0x2a144f4413989a2 0x22820afc0d30d2a) (w 0x364a0bbc81b031e 0x8c41f341af860a 0x34c0af86910456 0x7162f5815f8062)) (q (w 0x2afc51a83111991 0x2ddc11686191d36 0x13fc0af81c50d22 0x57e018854b0d2a) (w 0x71603c854b074d 0x1f3a0f8c9a50d8d 0x21ba10ac86b0332 0x31ea136cd370caa))) (q (q (w 0x191457742918caa 0x27c1c142a586da 0xb6e0c78828855f 0xbee17c86290735) (w 0x57c0ac82810a4d 0x2ed40a543118062 0x1a4462c865f087a 0x52e0af80310642)) (q (w 0xd941528aad0acd 0x52c14083110b02 0x57c62c8159087a 0x52e6b480318062) (w 0x52e0a58e091c59 0x55a0acc03116a1 0x8ac34885390a46 0x379472b8b3b0152)))))))) (q (q (q (q (q (q (q (w 0xc4190814b0d2e 0x8bc04882728153 0x2ba401f80788123 0x31c4451414b8d8e) (w 0xa9616a874282bf 0x8ce11982291bc9 0xbf2188c61d1891 0xdbc0fe436595fe)) (q (w 0xe6e2bf80b883fb 0x29a1d1c19f1045 0x17ec68340a7871e 0xfa612b8aa0874b) (w 0x92c4ff8aad0511 0x6643f1448b8c76 0x31a41b84495915e 0x18043e644999912))) (q (q (w 0x34e412688308967 0x3ec454801b096a 0x22bc2d286010a96 0xa943fa84b30b5a) (w 0x1a5c031864d1166 0x1fd401c819307ca 0x12cc2d88601054a 0x18c3e9864d1166)) (q (w 0x12d4376855a8073 0x80c45484ed0b82 0x6c20c84430752 0x1fbc20b8885191a) (w 0x168c2bd84010282 0x22b423387f50c02 0x18c1c081e9074a 0x3ec646801a87cb)))) (q (q (q (w 0x7a401c83e50a96 0x26fc4528a0b0c02 0x18c276403980c6 0x105e0a184e287cb) (w 0x37aa221c60109e9 0x48225dc1e30c0a 0x89430441218912 0x5043008e428913)) (q (w 0xe741be44db8802 0x60a1bec00506d6 0x10142478dbb063e 0x8cc5608b8508e2) (w 0x19ac2c08e590502 0x7a42598443007e 0x18c25d803d039a 0x152c4088005000e))) (q (q (w 0xb7c6f344df89b6 0xf403184430b02 0x137c26d84f58a96 0xe9457444bb8976) (w 0xe041d2825089b7 0x12ec719801b03d2 0x12ee0ca880a84a3 0x94425984451acd)) (q (w 0x1fbc26d84f4888b 0x11160f48381088a 0x323c259837d0b69 0x111430281e312d2) (w 0x9420f1c2511022 0x1c045b8437d88ce 0x24031818907ca 0x119e0a08e24888b))))) (q (q (q (q (w 0x17740f983fb0ab5 0x85c4c484890832 0xc7c3b987a105f2 0x2e140958dbb1632) (w 0x18c15c80cb003a 0x21320f9c01b000a 0xea42708e29027a 0x103c60b8509012e)) (q (w 0x23bc47887fd11fa 0x268c47988bb1076 0x1b1c20c89af1492 0x2f0c38c871f0e42) (w 0x1ad4512825512de 0x152c0f982810b02 0x16b433582bb08ce 0x110c2d8803f0b4a))) (q (q (w 0x11140f483810966 0x1c01c80130012 0x78c1288811000a 0x25e200801b06fa) (w 0x94404b86050cc1 0x19d424d8370812f 0x2d9c403413d9bee 0xc2c57241e38986)) (q (w 0x246c421889718ee 0x12ca0f9c807119a 0x7ce0f982518b5a 0x4c4b78337049e) (w 0x1e400280070072 0xa94630801b012e 0x4c12a81f2849f 0x10c331889c8027)))) (q (q (q (w 0x1fbc2a6888f023e 0x169444b81f90832 0xc0436384b304a2 0xb245728013066a) (w 0x18c3f9889108d2 0x1400380390012 0x318400d809700f2 0x4e12782bb054a)) (q (w 0x18a41b7810f0ce9 0x103c2a68b7d07aa 0x16940fc84190fde 0x12cc22185b1074a) (w 0xe412a81e90702 0x318400d8005000e 0x1b411e410f8aa2 0x13b432e86d10a06))) (q (q (w 0xa94488801b03c6 0x1c01c806318c2 0x1e43638897000a 0x94404b84c3120a) (w 0x10341f78cc280db 0x152c31f8b7b02b6 0x1804004863b00da 0x1b1c1c082510b62)) (q (w 0x1b6259809700f2 0x152c1c086010119 0x1804002854b197e 0x13b44b8408d8702) (w 0x24bc04682a51222 0xe041d2806300da 0x225c03c86c703d2 0x1b61288905012e)))))) (q (q (q (q (q (w 0x2364888c3f100d 0x14152810509a9 0x12cc2d883810c02 0x2a743f741059022) (w 0x7a41d28009020a 0x43c03641058702 0x152c3a183e50956 0x94433781051022)) (q (w 0x2e9c48b410f8966 0x43c44889111976 0xdbc1ea840f0832 0xf9426a801b0d8a) (w 0x4142a58743191a 0x16c430080090cde 0xe404b84b30b4a 0x1400382511022))) (q (q (w 0x4161c081e9074a 0x4c629833b122d 0x1e7c39186d31346 0x169412a86110f42) (w 0x1400380390966 0x318400d809700f2 0x2044152806309da 0x193c261808c8027)) (q (w 0x18c4ff84ed0026 0xa94082809700f2 0x2f0a009c2511022 0x12cc2d280130576) (w 0xe412a82a507ca 0x318400d8005000e 0x7a408482b28027 0x9a046c1050886)))) (q (q (q (w 0x12d415680f90052 0x1a2c2ee863301aa 0xfb41b789a508e2 0x1694031840f07aa) (w 0x7a41d2809700f2 0x1aec259866b0702 0x25bc38f8a490e3a 0x4c20c808d0576)) (q (w 0x6c00280070072 0x204415283e518c2 0x4e408806d04a2 0xe94009854b0869) (w 0x141c081e90c02 0x25c03c86c71022 0x313c4a1894a8027 0x20342aa8ae48053))) (q (q (w 0x1b624781208073 0x1042046c25503f1 0x9c2082c54904ae 0x6fc67141098062) (w 0x207419689fb1a2e 0x192c06882ce821f 0x1b540e986a30e0e 0x486050828d03b2)) (q (w 0xa5444082790d01 0xc1c34c86a1058e 0x934436883310f2 0x36c03c41bf84b2) (w 0x1c643dc81bf837e 0x484174807312ba 0x21e418382e1040e 0x74e12c886d1066))))) (q (q (q (q (w 0x1ee40388073037d 0x74c175895d0e32 0x38a0dfc30705c2 0x1bec35b827d0ca2) (w 0x484351869d0592 0xba403980a1051a 0x313438c820712ba 0x21e418381bf066a)) (q (w 0x2602071c86d1066 0x16b414786810ba6 0x1e4328897704fa 0x196c37e41218c0a) (w 0x1884241825d0c1a 0x21f42ea8a990d02 0x28435186fb0242 0xba4438807100e6))) (q (q (w 0x25743dd8a4900ee 0xb8438c871b0e3e 0x20cc18380750036 0x38c43e407190da) (w 0x1c4629833304ba 0x83443e4071860e 0xbac629824d04ba 0x1b2c36489b50e32)) (q (w 0x1d400d8071030e 0x29a40c34071860e 0x1c6183807103da 0x28614e86550089) (w 0x7b2071c4471c09 0xa8c4c54121860e 0xc1c090894b054e 0x1eac1ef89be837f)))) (q (q (q (w 0x26f43bb87670e2e 0x7b6195867683a7 0xe4a06bc60301ad 0x172039c18700e6) (w 0xc42ba8d3700d2 0x31dc185405d8a72 0x7e62a4803c83e7 0xad2103c5f9191d)) (q (w 0xefc714420d85aa 0x93e0e08afc847b 0x264a128c5250ae5 0x2974589427184c6) (w 0x38f442742799b42 0x9d46d8427d80c6 0xa9e6ce89a4852b 0xfa156c5390ae5))) (q (q (w 0xe9400142b983ca 0x141428389f6858f 0xc2e0ce8800859f 0x2a520eec1dd0005) (w 0x25ea195c4050c56 0x18ec6c8433b80c6 0xc740318989044a 0x2d8c1538d1886fb)) (q (w 0x55c00680630ada 0x2b2418e8ca3139a 0x2af21c0c33b06fa 0xc740318341050a) (w 0x3741188d90850b 0xe9618e80631776 0x148c19d82850702 0x1021c0c33b074a))))))) (q (q (q (q (q (q (w 0x93c4e58b01073e 0x55c586800d01de 0x2bfc29c85231946 0x18c0e08365139e) (w 0xe0421e8031063a 0x18c18e8bd48083 0x8ec01e801b1412 0x8c46c241578082)) (q (w 0xc7419d80631a8a 0xdc5f780928477 0x140c19c8b83161a 0x71c70f8d27046e) (w 0x4ac16e80dd02da 0x62411d80411592 0xcec0ab837d050a 0x9a19cc063063a))) (q (q (w 0x160c2ca8597005e 0x54c27486970f36 0x3ac56f8ca30672 0x70c31d816d038e) (w 0x2b2416e80dd0656 0xbe4142823b0082 0xc7419d815706fa 0x11402080fd00c6)) (q (w 0x80c434402780c6 0xbe022865503ae 0xa020c6350005 0x15fc70140eb81fe) (w 0x55e5f8800281ff 0xa0b6c9950005 0x179c0be41c7960a 0x1f1469b83710afe)))) (q (q (q (w 0x4d42e881050c7a 0xb54268847d0272 0xb8403c864d099e 0x5a445081090312) (w 0xc4ef89fb16e2 0x134408241399322 0x4ac575811e820b 0x13245f88827010e)) (q (w 0x206c08781091a26 0x5a40c785d116e2 0x414281818913f6 0x34dc1b8857907f2) (w 0x4d423e86370c7a 0x8426886551026 0xb6c0c7881b0a82 0x27ec5b881690312))) (q (q (w 0x27ec2298c2c821f 0x1934267411f82d2 0x47e08f817d8042 0x41c22c858f007d) (w 0x5f408289df05aa 0x43c4508139110a 0x2dc40b48189023e 0xac45a410593f6)) (q (w 0x22942a48031114e 0x3ee07d827c821f 0x414087811f93be 0xac46e410f902e) (w 0x4e647688df103a 0x23dc00d82010fb1 0x23d44dd808300ee 0xac1898511008a))))) (q (q (q (q (w 0xbc400d417d8266 0x33d4100c6950106 0x5f6018869502fa 0x43c0be820119e1) (w 0x152c2a480310272 0x804409417d820a 0x4e40be881f0caa 0xc42a4854b020a)) (q (w 0x414100813882fb 0x4e62a480310a96 0x33d4678802b1025 0xc409c80450caa) (w 0xb62015c1050a92 0x17bc532848b007a 0xc84169868d0462 0xc401383550d2a))) (q (q (w 0x8ee34a8de88273 0x47a142c30b0fe9 0xbfa16ec285035a 0x36466f42f18d2a) (w 0x9943f040d98aa2 0x62406c8c470efa 0xc6c06f40d98aa2 0x36416e855106c2)) (q (w 0xf416e40d98aa2 0x104c1b040df8aa2 0x37e01e80df05ff 0xbfa06cc55101b2) (w 0x91443442ff8aa2 0x33c467a802f1026 0x37a122c65503ae 0x154416e40df8aa2)))) (q (q (q (w 0x62470942dd85fe 0x8432a8dde8637 0x37c16e831b023e 0x98466f431d8aa2) (w 0x154418d831d1326 0x311a06fc2dd01be 0x1a54600426584ca 0x34dc02a899a85bb)) (q (w 0x11241a883d100a2 0xbc13c887c8637 0x11432a81d719ea 0x38c542802f8036) (w 0x3143bd804d0af6 0x12c2d2817d1922 0x1a5431e847d0ce2 0x15a42b285610832))) (q (q (w 0x12e00580310a92 0x1a5410589e30035 0x114c105404d88a6 0x13602682610036) (w 0x91c54282290305 0x9e606284dd0d2a 0xdb434a8581078d 0x5f218ec54b1ada)) (q (w 0x152c2b0831d04f2 0x137213cc569188e 0x35b413c831d9482 0x260c08042798a96) (w 0x152c6b68279044a 0x2afc3098b6a84f3 0xa44069432b8d2a 0x9e41958107008a)))))) (q (q (q (q (q (w 0x163c20482868673 0x152434a8b370c66 0x1143638d350a96 0x2cc0568cfe86c3) (w 0x15a42b28361000e 0xac24940b3873a 0x19ac11680b302fe 0xfdc2b4856105ae)) (q (w 0xcac19c839d08ae 0xeea059c54b04f2 0x21621b0c9510b1e 0x326c69a83611a56) (w 0x894323822d0056 0x1584018869504e6 0x115c1fb83670ad2 0x2ffc2dc854b073a))) (q (q (w 0x9e419585490a96 0x35a059c0b30672 0xe0c6d886470c52 0x11f416a874304e6) (w 0xce41ce80b300c6 0x9e4018854b0656 0x9ce3148bb08167 0x9cc31a82b10b45)) (q (w 0xe0c37c80e51a6a 0x15942a586950e86 0xc4323839d0ad2 0x41c16a847d04f2) (w 0x1a5469c84dc8563 0x115426e432b8a96 0x15a4059832b024e 0x3312093c54b0aca)))) (q (q (q (w 0x311c0158127006a 0x37dc15885690166 0xc45ff86470aca 0xac44bd412784f2) (w 0x163c6fd88648657 0x152434a866b166e 0xd8664d82108673 0xe0c2d08247150a)) (q (w 0x15a42b0836b07ee 0x1a542a58b6b0056 0x2a14114836086cb 0xd941b883b1048e) (w 0x2dac01585690ac2 0xec41c143618d2a 0x1a541b081eb0b42 0x1a5466e43618a96))) (q (q (w 0x79c26e43658a96 0xcac19c836106ca 0x2cc62382790a96 0x2ce09382b10ad2) (w 0x25ea093c2d512f5 0xb40268cab1522 0xda424d81230252 0x2cc2b480310c8e)) (q (w 0xb62b2812717fe 0x22f432a820110dd 0x34c5ff863d1a6e 0x13601680b308a6) (w 0x572091c26d0089 0x60c236831f0096 0x18f4062849d02f6 0xc6c03482dd0246))))) (q (q (q (q (w 0x13416a82d70056 0x15242a580b3005a 0xb62b285690ac2 0x163c12182450035) (w 0x1ab41a0877b044e 0x11416c826b036e 0x34c01685690d2a 0x152422986710062)) (q (w 0x804069404b8aca 0x18f40258453009b 0x2b7c3358b6a8097 0x12e34a804b1a6e) (w 0x1402b80ff0e21 0x12c16e8d9b00a2 0x15a42a4854b0d2a 0x8640ae404b805a))) (q (q (w 0x2ce64d823902fe 0x12c2a5831d1ad9 0x3fc2bf8b3681ff 0xd0401540ff8a92) (w 0x5ac1848a510166 0x1a541fa83eb07ee 0x2ce2b485610a92 0x15a42a583fd0055)) (q (w 0x154032817e8247 0x8dc2e640559b36 0x48c02a8bc90452 0x15842a4854b0d2a) (w 0x335426e40558ad2 0x1541168a511b36 0x1562a585490d2a 0x19618f83190055)))) (q (q (q (w 0x15242a5821705f6 0x18f401680548247 0x2f2202ac0ff0096 0x116411980e31ada) (w 0x15242a5802b05b2 0x12c01685690ac2 0x15a403283fd00ca 0x2f22071c54b0096)) (q (w 0x3fe1928341045e 0x6a093c24500f1 0x34c07f812705e2 0x15242b48561157e) (w 0x18c664802d0062 0x49e2238d6c81ff 0x154025854b01fe 0x152c093405581c6))) (q (q (w 0x16b45b5404b8096 0x12c0268695157e 0x12e016805505b2 0x3924080405589fe) (w 0xcec016805505b2 0x194402240558096 0xcea07fc06301c7 0x37b414c404b8096)) (q (w 0x34c2b489e90d2a 0x15402582d908a6 0x114c069810b005a 0x1594240804b80aa) (w 0x163c1dd802e80ab 0x18d45c280b30af6 0x2b4058813d056a 0x31c00780ab015e))))))))) (q (q (q (q (q (q (q (q (w 0x169401684190062 0x19d431e867900aa 0x31ea016c5650096 0x11432a886f1a6e) (w 0x6c7178c62805f 0x9cc22c8e3d194a 0x15a42b0854b005e 0x19e42a4805501a6)) (q (w 0x159402586750c7a 0x271c015402d805a 0xb60258569005a 0xbe0f2820b0035) (w 0x1b1c03c8045007e 0xb602a804b005a 0x12e117822d1791 0x25e202ac02d05c9))) (q (q (w 0x6543e340ab805a 0x15409240ad8332 0x11202ac54b005a 0x99a059c07908b2) (w 0xb42a586950b6a 0x31e02a844f08a6 0x4060a1830705d1 0xb4063857f15d1)) (q (w 0x359c1058a148217 0x113c03c8045055e 0x152c016805508a6 0x49e063810b0b02) (w 0x16840f480651b9d 0x18c157802b1ace 0x114c016854b0d2a 0x16041aa8055089e)))) (q (q (q (w 0x129468d4129818e 0x50c3a4876109c6 0x361c1d789f90f16 0x15ec055812908e6) (w 0xb402a845301a6 0x49c063810b0832 0x2242a4802d0d66 0x2764016805508a6)) (q (w 0xbaa016c031005a 0x284400140ab860e 0x42e3178002818f 0xa093c57f0005) (w 0x18742c0412992fa 0x5763148002827b 0xa0b5c62d0005 0x18ec001417b8c4e))) (q (q (w 0x82e235800283cf 0xa10cc46d0005 0x18ac001423988de 0x99e1408002848b) (w 0xa136c63d0005 0x2b6400142738506 0xa065b6800284f3 0xa141cb590005)) (q (w 0x2fac00142999582 0xac651b8002855f 0xa16bc9550005 0x2e4c00142dd95ae) (w 0xbc65f9800285cb 0xa17dcb370005 0x187461543099902 0x7e00f80028633))))) (q (q (q (q (w 0xa18dcc030005 0x24b4001431d99fa 0xce66f380028657 0xa19dcad50005) (w 0x306400143419bca 0xd96693800286c3 0xa1b3ce550005 0x385c001437d9cb2)) (q (w 0xe764a880028703 0xa06ec0dd0005 0x2a6c001439f8e82 0xdfe1bf8002874b) (w 0xa1d8c7810005 0x187457443bf9392 0xfb630e840a87ab 0xa1f7ca0d0005))) (q (q (w 0x2e400143f5985e 0xfde72b80028173 0xa1fdcdcf0005 0x27cc00143fd9992) (w 0x10265638002880b 0xa205c9eb0005 0x2b7c00141c38386 0x104650f8002881b)) (q (w 0xa209c5e90005 0x1174001424b8496 0x47608e8002886b 0xa21ec4c10005) (w 0x50400144439676 0x26e04d80028283 0xa10dc21b0005 0x9dc001408f811e)))) (q (q (q (w 0x2de05b800284ef 0xa222caeb0005 0x27c00141118222 0xd0e1a18002813f) (w 0x52a223c47f0005 0x2694001414b8c3a 0xed61da80028893 0xa227cc010005)) (q (w 0x8cc00140a5814a 0x114e24580028467 0xa1cdc39b0005 0x7b400144558932) (w 0x115e22c800283db 0xa153c2a70005 0x43c0014105820a 0x5f60be8002821f))) (q (q (w 0xa1b9c3730005 0x4e4001402b8056 0x19603280028273 0xa091c1230005) (w 0xfa405140038166 0x15cc02a85788167 0x221450088ac80ab 0x10b469743e9914e)) (q (w 0x11762f7869288b3 0x10ca185c1ad0615 0x4243e744338652 0x11a60c5881288cf) (w 0x1fc40cb88770a72 0x634233887688d7 0x11ac0c8c86f0322 0x11b60cd887688cf)))))) (q (q (q (q (q (w 0x11be23388130a72 0xcc6ef81df10d5 0x2f4c29c846f0f9e 0x21bc23584671026) (w 0x44c1d940338312 0xca419f843304d6 0xcc0c48ddf10d6 0x204a084c86f0212)) (q (w 0x1fc2084c1090322 0x1a3a089c10908d2 0xc45d68329062a 0x65c0ca887710d6) (w 0x21bc08487f10226 0x3472084c0330312 0xcfc0188b01022e 0xca43f8887700aa))) (q (q (w 0x21bc10a81930336 0x4243e780330312 0xcc0c688128067 0x311a019c1090f9e) (w 0x6343e7897904d6 0x204c0c4818b0fe2 0x4240c7886a8213 0x377c43541099026)) (q (w 0x45e61c884a8227 0x62e084886f0bb5 0x377c0c6c1b710d5 0x21da0c5c1090316) (w 0x60c037819b183a 0x4240c4886f064a 0x62c10a818b0f9e 0x60e0c5821480df)))) (q (q (q (w 0x60c08487bf17ed 0x646438818b0f9e 0x644668846d0f9d 0x1bc0c5810910de) (w 0x11b429b824e832f 0x21bc0378183032e 0x1be0c587cf0212 0x314437815b167d)) (q (w 0x60e0c8810900de 0x56c0c1899918c9 0x1bc062818910de 0x1f3c23681910212) (w 0x2794435406f8316 0x6242d7854b1bbe 0x2792062c06f0212 0xf408981090312))) (q (q (w 0x3146c4411380de 0x2ee05d8d348307 0x60c13080c5022d 0x44c01681831b4e) (w 0x1be084818900de 0x1fc408481950319 0xeac4bc40c580de 0x3140c987ce8213)) (q (w 0x262037c06f0fe2 0x2794650409990de 0xb40dc8099018b 0x319474489790cf2) (w 0x21bc01681b90af2 0x44e2d88ca08133 0x25204cc2610131 0x264556806b04c2))))) (q (q (q (q (w 0x25e401681b910de 0x422035c54b022e 0x1ae437806b0372 0x334c02a40999b12) (w 0x7c136879c80ab 0x4261028601024e 0x4ac0a1829b10e9 0x3741808334822f)) (q (w 0x1c436488830e32 0x21ac12e8117030e 0x2ab454e8e1f1aca 0x38c037886f09a2) (w 0x152c43e806b0f9e 0x220c20c84208307 0x60c1538c6d05c6 0x814632810910f6))) (q (q (w 0x38c434806f10de 0x152c43e806b0f9e 0x359454e80548213 0x362202ac54b0376) (w 0x3282084c06b0212 0xee01d8c6d0b66 0x220c03881fd10f5 0x131c2b68413022e)) (q (w 0x1c9401d84cd155a 0x152c02a844110d6 0x1ac3e781090132 0x21a4071806f10de) (w 0x784614403b92f2 0x1ac6ed8adc80ab 0x3602035c06b1b12 0x304446240718062)))) (q (q (q (w 0xca04cc009001a 0x194401040338ca6 0xce03180328213 0x32f208bc5b10821) (w 0xcc2764183872a 0x6b41d1418b8a72 0x6340d088a8831b 0x62c5b8418d850a)) (q (w 0xcc0b4418b8066 0x63c01984a68323 0x62c01882570996 0xcc4fd418b8322) (w 0x2c402040338316 0x38e412a8a608163 0x5240a689e08317 0xdd42ea87048293))) (q (q (w 0x1dac3dd876d1492 0x6461348378831f 0x1fa46cb81a50ab1 0x7944cb4197922e) (w 0x68632887fc8337 0x365c50e8167125d 0x4dc3ee41678832 0x10641bc8426826f)) (q (w 0x1064616821c834b 0xbdc13780488377 0xf1c149831083bf 0x117c55188b483c3) (w 0x8160dc825083fb 0x156210acc111381 0x50c0f7421d9362 0x23fc44881ef9296))))))) (q (q (q (q (q (q (w 0x94661189f8849f 0x7f60fe845f1109 0x21a212bc94d1165 0x12a212ec87503de) (w 0x342a135c55b13e2 0x2540d4429389d6 0x95439183370312 0x8dc6a989110f1a)) (q (w 0x22a400d82310bd6 0x195443b80631456 0x102c1b8857b072a 0x124449e8c3d11e2) (w 0x23141c086710576 0xfe42e9890f03ce 0x6a118c0dd06ca 0x63412483050316))) (q (q (w 0x224403182d51152 0x162c07e88230ba6 0x23c422982dd0b1e 0x24440758bd306e2) (w 0x8c42d285ad0b62 0xd941fc8891118a 0x29c07c40eb81ba 0x22ea053c3e101ee)) (q (w 0x20c42840f78caa 0xd2c1a484168317 0xd2c1a480bc831b 0x69c50b8b5a817b) (w 0x230c40c893b0846 0xd1c28185230a5e 0x193446a41a78692 0x7a4603837104da)))) (q (q (q (w 0xfbc5b082210e2e 0x17ec45d8549068a 0x3dc436812707ea 0xdc41e08b1e8443) (w 0x1c5c0f48c070463 0x49c1fa85fb068a 0x3702124c0f710da 0x82c12483cd14fa)) (q (w 0x88609385fb0442 0x147c12483cd163d 0x8862fd81270442 0x3272124c0830281) (w 0x28cc40c88cd0d62 0x2a84291852511b2 0xd341a283490a06 0x3dc4368063113e))) (q (q (w 0x924436429b9192 0x2362124c85101ee 0x297c2e985d50506 0x1e3437b823f0002) (w 0x92444382030b82 0xd641a6834904aa 0x18c44f835b06ae 0x232442880f710da)) (q (w 0x23c466400191aa 0xa6c32688d50002 0x360445d85490442 0x204445b40018a92) (w 0x174c0d382828443 0xd3457b85bb11b2 0x3dc4368063113e 0x230c49d87450f0e))))) (q (q (q (q (w 0x61a383490002 0x301c1b8820b088d 0xf041e6871703d2 0x17ec09383f5163e) (w 0x235411080011192 0x21b41a288bb0c9a 0x2e7c000c8cd01ee 0x15340c588b6834f)) (q (w 0x21b400081a704e2 0x193445d400181ee 0x2f42848b448317 0x1c3420c88c30352) (w 0x236416a8c2d011e 0x16b415884110902 0x3dc4368063068a 0x2f62fa8001117e))) (q (q (w 0x69e1a583490439 0x142c46c8c151031 0x445f85030a12 0x6a40ce81a68353) (w 0x3dc4368063113e 0x23520d3c001117e 0x2f605e818b8316 0x62a0d4cc2d0315)) (q (w 0x2f41a28abf098e 0x230c20c81a6817b 0x1fda05ec1a9017a 0x21b425584b5166a) (w 0xc2417d41a781ee 0xc2c25a8a188353 0xd241a388c30846 0x3dc4368063113e)))) (q (q (q (w 0x8763fb80bd119a 0x138c180812b0885 0x1e2c39187610662 0x2a446c8af70f1a) (w 0xd8415d82d5043a 0x115c301859710a2 0xd341a488c91176 0x22fc031889f0696)) (q (w 0x50405e88cd0002 0x2a607b886d0d2a 0x1a5c054869516a1 0x3dc100886c8153) (w 0x140c169421d8152 0xd240f381a71926 0x445d88bf0696 0x21b4031889f033a))) (q (q (w 0x87406988c301ee 0x23620d3c0a9017a 0x230c0ce81a70086 0x22ec054821d01a6) (w 0x445f8063113e 0x3dc43682e1017a 0x79462d40a98316 0x69e07b886d0317)) (q (w 0x17043c587610319 0x221c1a683490406 0x87600088bf0152 0x1c5c1b8827305c9) (w 0x217458f83cb077a 0x214410e88c9024e 0x23540098601034e 0x21b41a288bb0c9a)))))) (q (q (q (q (q (w 0x2aa0d3c8b701ee 0x1c46b888d903fe 0x1abc0a18063113e 0x233449d88c30ec6) (w 0x1d1c0418851017a 0x445f818d0ebe 0xd1c0d380a9110e 0x607b886d0692)) (q (w 0x1c22038c6511175 0x1c400040a9860a 0x1c8c52d83368003 0x2ae091828680e3) (w 0xbec1b783d1163d 0x2cf434b839f0156 0xb1c0f481270bf6 0x32d2055c005000e))) (q (q (w 0x2ac2fd81271aea 0xe7c2028372817b 0xed207bc127073a 0x152c08e80f70016) (w 0x49c2fd8cb5017a 0x2c40c040bd8156 0xf1429482730172 0xf440fd85c70022)) (q (w 0x2c658f811506a2 0x3de69a82930b09 0x5fc0c081b51b55 0x31942d88648822b) (w 0x3dc085811505ba 0x2c7c02880570f12 0x2c4006800b14fa 0x17ec2a580310056)))) (q (q (q (w 0x18c05582d7024e 0x42028cb51017a 0x15e1b482e504e6 0xaac04285e5055d) (w 0x33641b88c07018e 0xe72042c1270bf6 0xe7c238808500aa 0xdec1cb83d10016)) (q (w 0x17ec66c83b106e2 0x156028834f024e 0xf2434b81810055 0x123c19d823700c6) (w 0x9b43c48219080a 0xb942fd80c7088e 0x216093805505ba 0x9400883cb0655))) (q (q (w 0x49c2fd8da30b6a 0x49c67640ab869e 0xdb402883b10156 0x3552055c08500aa) (w 0xf445498e03048e 0xec4055800b04e6 0xd3c2fd8cd908aa 0xb74172836d00a2)) (q (w 0x156042812700aa 0x1132042c15b06b9 0xcaa055c34f06f6 0x355c08582af0cd2) (w 0x2c60ac8051024e 0x94011866b1ab5 0xcac0918041000e 0x15c417d8d570706))))) (q (q (q (q (w 0x8e0588051024e 0x8c15787b30639 0x2ac076815706d6 0xd3c09385fb010a) (w 0x8e178815900a2 0x3b42a584070ae1 0x8c1b7830905ba 0x14409385fb05e2)) (q (w 0x1462fd8b1e8047 0x15401185c70635 0x88c22b81ea8047 0x319409a805e80ab) (w 0x89c01581150ac6 0x84434b81eb00c6 0x14c02784710502 0xbec002800d0016))) (q (q (w 0x115c0f28222800b 0xffc632802a809f 0x16c433583711576 0x8ac11480091852) (w 0x13c01682fb00aa 0xbd41778dc70046 0xe7c2388281073a 0x13c34b8a1307ae)) (q (w 0xaa029c023000a 0xffc3358c65067a 0x21601683710712 0x2ae2b181790a8d) (w 0x166c1cc80930521 0x2ae406980850b62 0x8ac1148a850c92 0x1c00780550482)))) (q (q (q (w 0x1a5c016804f00a6 0x8c509800507ae 0x21a002c2fb0006 0x26e43d589c30286) (w 0xe740f48777137a 0x2ac1178cea809f 0x16c406285370186 0x3c13981eb06e2)) (q (w 0x30b4069804f000e 0x18dc01180410502 0x157c2b18503005a 0xe22029c2fd0a6e) (w 0x34c44e386490cd6 0x152c2a486950056 0xea02ac21b0ac6 0x2442a2403b8caa))) (q (q (w 0x6c2d8859b0732 0xec03181e5063a 0x71c02a8c651466 0x2ec0038d05000a) (w 0xb741a98471048a 0x158c2a5802d0d2a 0xee2a4821b0006 0x1540028a8500a5)) (q (w 0x2e41398d0503d6 0x152c2a480070016 0xb7401d821b0082 0x301c042400b8d2a) (w 0x141128229146a 0x152434a82fd0f4e 0x2c32002c0650a96 0x14e6038d0518ca)))))))) (q (q (q (q (q (q (w 0x3194335833f0055 0x158c2a586950712 0x9409440558436 0x34c42d88c910b36) (w 0x152c2a4805300aa 0x236a012c69500ca 0x230446588cf010e 0xe74002812b004a)) (q (w 0x18dc2a583cf0a06 0x30b4069821b0082 0xb416e803b0502 0x1600585490046) (w 0x3194006804f1469 0x18c22b85670056 0x30b4069800b000a 0x18dc01d80410502))) (q (q (w 0xb410d855f0046 0xb7428186950a92 0x21dc4a38812800b 0x2c22005c65519ea) (w 0x2c43488130946 0xccc38c86c90caa 0x1e40fe810f020a 0x9611680948017)) (q (w 0x6a01dc31f0681 0x26dc0c3404f92da 0x1562a587c080a7 0x1f4a032c65500dd) (w 0x21605687f50326 0x262048cd3b0ff1 0x19540354093801e 0x67c52540998056)))) (q (q (q (w 0xd94021892e8157 0x22443e83410456 0x23dc19686510caa 0xbca056c8970602) (w 0x110c22b8299028e 0x2c5a058c0e707ee 0x2ee2e98689158a 0x2f634a82630719)) (q (w 0x2bc2e5828b0015 0x44109856f0576 0x16c40b286790252 0x13cc13683710082) (w 0xd441e084e709de 0x49c227801f0356 0xfea005c69506fe 0x37c4b8401f863e))) (q (q (w 0x142432e8078815f 0x18c07d830b0187 0x384444b40c58aa2 0xaec6c980c513f2) (w 0x142434183330c6e 0x154403180fb0616 0x1dac3dd87730e46 0x3141838042818b)) (q (w 0x18c07d830b00f2 0x25bc05640c58aa2 0xb8474a820f0036 0xb7c15d8337049a) (w 0xfdc1a08443086a 0x2b626b80630602 0x99c05683f30749 0x1dcc3b58723018a))))) (q (q (q (q (w 0x18c07d830b0a12 0x12f41b140ad8aa2 0x12e447986dd0ffa 0x10a062c0010aa2) (w 0xe2c14e80c5015e 0x1064616864f0852 0x2b42ac8557194e 0x154403180fb0616)) (q (w 0x152433340ad8a12 0x1e432683ac815f 0x193403c40c58a9a 0x9d405488a2818f) (w 0x32c438820d00c6 0x1b4c3578a631692 0x12ac0b08bf481db 0x18e207bc55b0ab2))) (q (q (w 0x18dc1478b3502e6 0x1e941868683013a 0x154c0b0872f032e 0x238c32c84ab095a) (w 0x1f5c217842b1072 0x2c6c61e41158002 0x155c476850302c2 0x3dc20c811519ce)) (q (w 0x3de45c881d0d2a 0x156428181f117e9 0x1dcc3e180f7084e 0x222c40e8ce101da) (w 0x15243f080790a9a 0x335a076c0c5015e 0x7c407bca770a36 0x109c2ac81158a06)))) (q (q (q (w 0x4762a487e10a9a 0x2bc062811501d9 0x98c5ae411580f2 0x194431c41238d2a) (w 0xc3404e8683051e 0x1cbc3d28123032e 0x106c3e887cb0fbe 0x12b420c8d99084a)) (q (w 0x4542ab85590962 0x1e42a687c3023a 0x2bc2a4803d0fc2 0x407680c50cb2) (w 0x32c1068d88822b 0x4c453182751692 0x1f443e587df013a 0x46cc84251b2e))) (q (q (w 0x27407b8558813b 0x15243f080790a9a 0x1b4c07680c5015e 0x140c0f8409d822a) (w 0x15243f080790ab2 0x3de04e80c5015e 0x3dc20c812314cd 0x152401e854d013a)) (q (w 0x9d4054409d815e 0x3624031820d0fa6 0x4c45318b490196 0x3b2054c7d10f92) (w 0x1b4c35780a900ee 0x2bc062809d0ee6 0x153403c85490fc2 0x2a603b8be6813b)))))) (q (q (q (w 0x2743f080790a9a 0x12d42ad40af8a92 0x96405f8162818b 0xc140d18c770116) (w 0x1b2438c86cb0d86 0x3524451408b8002 0x10ac21788ed0116 0x33840628a6719ce)) (q (w 0x1fec47188391116 0x153403b88e11ade 0x2742a487e100f2 0x22e05786c90ed2) (w 0x208c6cc80c50fd5 0x2bc36487690116 0x15243f080790a9a 0x314385408b813a))) (q (q (w 0x1e42a487e10a9a 0x1c2c2128124815f 0x1524045854d015e 0x1dcc36980a8815f) (w 0x2743f080790a9a 0x347c3fd40a98a92 0x329c05480af1002 0x15243f0854d0116)) (q (w 0x2ecc0d2408b813a 0x175c6a487d3060a 0x1c643b4855706be 0x87c58386c9084e) (w 0x1f443e4813101aa 0x22c3ee81370f8e 0x15242a687e1013a 0x8b80f2)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,124259444605014),(2,9298176950375424958578),(5,41376988289726907981621288456202608754),(9,136903090692231),(12,86448526675474819022266387),(13,1425454),(15,7158178974345475440754),(16,704545),(17,129207717544050),(18,936852637080494220),(19,16980123835),(20,37782289463144991978422294),(21,1013432524591038578),(22,15101321425),(23,1080987620593819815),(24,16980386015),(25,1139532212229529633),(28,708177872841491408119566884896),(29,842273747042017394),(30,123160269013145),(31,1121499123901980838),(32,124258908258418),(33,7084112724291507142688),(34,1491030),(36,9187564022882530361496),(37,8117522252870723018904),(38,131956496654519),(39,131955221184624),(40,15772434634),(41,2213875024315052933142),(42,1013432526335328303),(43,8338887688651923308658),(44,76171514118675878886400139),(45,105563317608481),(46,76472859999260157139984529),(47,56825417187140972361957516),(49,1581239),(50,12214525985),(51,1004415979151999062),(53,123707273224246),(54,7859263322892843270280),(55,12214255649),(56,130875001411683892525989920),(57,963203791195364248659031146513),(60,1523798),(66,105563317993505),(67,309520072839559989372977274906),(68,16644964464),(69,1004423125910388880),(70,279805884528870633537433624608),(71,136905372737650),(72,107215269855265),(73,123158390112289),(75,113812004331655),(76,8302039241451532861527),(77,9187564021782884262002),(78,8228234247457905778832),(79,896319142465953906),(80,55),(81,8302034753245873905809),(82,73753256705141637482504306),(83,209530010150096005081521412084636491548285924710367238),(85,11806208973589243469849),(86,67404366636462424674017371),(88,539798683541854216048341999730),(89,8302034752696118091921),(91,6899906522572792053874),(92,124255217016946),(93,7464553207068069997414784109912143),(94,132506118127791),(96,842273747041968275),(97,6862751798705795850272),(98,12986944724889504055321),(99,1523833),(100,1523827),(103,6125535305539846956169048141152290),(105,131956496654414),(107,124258102993071),(108,1121518915311902753),(110,1139547609687883890),(111,136904163729441),(113,1491059),(117,5132066194593862307324468281622624),(120,7600923335263932358715),(121,5760432135305116150217077826986007),(125,1008928924963889216),(126,123157516910679),(127,1581171),(128,11585118278275161350194),(130,105563586183201),(131,1121523865665069209),(132,942113),(133,134155586912370),(134,16644685871),(135,1004408280489803840),(136,6936818045460558168178),(137,9187451436740673716376),(139,1139547609419554930),(140,9335151509913206481083),(141,8634004010904221769771),(143,123160269160512),(144,86745039536134485736423450),(147,15772442738),(148,7158178972145177116786),(154,136902688039065),(155,8264825971336050040848),(156,626472924513706977458853953650),(158,15705333875),(160,999901933895303246),(162,222853085791537283609668050962),(164,8080493645739030790198),(165,101167352037491),(170,999919526887243932),(174,134705409581170),(175,927847086555775009),(176,1139547611097399374),(178,124258304254087),(179,5111783786198472180038523345969233),(180,105563586428961),(181,124808731189362),(182,1139547609016713330),(183,1008928924628099217),(184,8265145761001031032979),(186,1071957328507822215),(187,107215269888033),(189,134705409843314),(190,8634089659020661194866),(193,130856447975590),(197,13893034159),(199,7160307139843803676287237167374396),(200,1121528812326477969),(205,122607828861103),(208,10201489432),(212,1099002568523849842),(213,1058470171944280203),(215,96720817586443807652839453),(217,100065759387672),(219,12953297041),(221,75263897340180780636905553),(223,37782289463144991911313434),(225,1139547610090717298),(226,1013432524188598350),(227,842266599142613106),(232,32040223802814887316750346),(233,343044507442738779007729504566237886537760),(234,23757471843),(235,15704965226),(236,1819509228529057826),(238,126035128894307208792604731),(239,1121528810715676817),(240,76171514199768712611479667),(241,708174246064032564231237460033),(243,139104933027954),(246,616567892599378012461369319538),(247,3357676757270472687638),(249,435578046347548528560779874498830705827846),(252,122610244763801),(254,1135012671697158205),(256,14966775887),(258,8302034752697594519697),(259,132502896558225),(260,34156139369260888915304480),(261,120410819158130),(266,8265006116423945207841),(269,1099002568859426930),(271,1288077326143430681),(280,71939757254719005921968322),(281,102816619274354),(284,120410684416114),(285,122608500039855),(286,16617317561419301641822431885672923142),(293,76473745488014991617630322),(295,554663030919640546513952964630),(296,777501306705948911337808035866),(297,10552618576337484054640),(299,708176663915698833779585720342),(302,539798078894022058797917536278),(306,9187347839653445312657),(307,102816619585650),(309,240186967199498103152342990870),(310,136905641074802),(313,100617327632498),(315,1032495794575179479080858001434),(316,8338928240844812271730),(317,15975704588691050037280),(318,12281446446),(321,1139547610761887858),(322,1008911879848075288),(324,9187577550176569983128),(328,100065222516815),(330,101167352111155),(331,29233222134314316329596799643072931738253458063370),(332,842273746773524594),(335,11585037196439035723823),(336,940910601039015841510602686524),(338,136901479833735),(339,9335174021313803599986),(340,896306371543924372040243961903),(342,9335065933273478987933),(344,1121528812863660146),(348,1121499123901980847),(350,455617246170867498827846647840),(352,113811198918791),(353,113261912186927),(355,129205905178738),(357,136353267695736),(359,117269494288334069109948482),(360,986391134678147211),(365,1080949679992610849),(379,16712081603),(383,1004408829977042977),(395,309519165923789306371334471709),(396,6863013045421294633075),(397,15772237938),(412,842274297670066290),(416,846779546565165170),(417,9187451443338951581810),(434,1139547610761625714),(435,138555109695602),(443,16617114724944771795730637837180223498),(444,136905372598448),(446,1098993770350174322),(447,1139547610694467698),(449,113263121064070),(452,1071984269831291080),(457,14351864159359312551942),(461,129203019341938),(462,8338874179505261527154),(464,111225787599529898595065903),(467,113261912186958),(469,75263934305749616066535569),(475,8855491110951476633678),(476,827043686533867342118183862342),(477,14966710438),(479,76473745632146124961103986),(489,102816284025002),(490,2031731),(492,139100771532939),(495,20771479611373918284407259527203119136),(497,16712081597),(498,123157584478241),(499,122607359049807),(500,777497074875311477968066723887),(502,10469924892),(504,132506722230447),(506,1017933924591100018),(509,58639839069354975934070898),(510,107214867447922),(516,842273747041992818),(518,16376160370),(519,114363102478534),(520,1139547610493419634),(522,67707963330606158870315041),(526,123314123386405015691821122),(531,1080987069696835665),(536,123159128162400),(539,792368066622559034005006794777),(540,10201784459),(541,14966775983),(542,842274297670393970),(543,16980222109),(545,846779546565034098),(546,102816619380850),(547,1121520566325100658),(548,139104932823154),(549,123160269086873),(552,4543735175809403536546901127200904),(553,76473745564581683512410226),(554,1058465223135477874),(555,1017933375104016498),(556,18777373921608059924054163248659177506),(558,9335151492319476727965),(560,123710024106031),(561,940906974040123966614305194044),(562,72846562326917117671702722),(570,95665095450673),(571,1441187618846343197),(572,123708011667601),(573,8855274878243026100282),(574,1121530462734835865),(576,136905372663992),(578,13825368111),(579,1562799104315334681),(580,114360686092424),(582,1878069771875614780),(586,1080969473349779489),(592,139104597450940),(605,1116976278525190177),(607,702645111263797276),(610,842259452384034902),(620,7343049349592778218679346689310730),(630,123158188458017),(646,923349534779777160),(650,123314123386407213708361757),(652,119859250946183),(656,34155991763780352463994912),(669,139104127246514),(670,113262181335098),(673,122105197422657603906060313),(682,1135026965348057115),(691,75263971203753460492591283),(705,124804368777350),(712,3394610782210772647958),(725,101167352135759),(731,1425425),(738,1071984267952054407),(747,16644177936),(748,1085497266461343889),(749,8302034738949739716753),(752,76473745654664123098087611),(753,14647165200672710262850),(766,80273610948723),(786,138548129792047),(801,16644243480),(807,1080987066072694873),(811,1837534626315943990),(814,3579082731498989117472),(815,139104395952315),(816,130854434496657),(818,5756068766866727477337),(844,14351864145614343323654),(848,1747451634491129890),(850,15089733908562725388294),(851,1842027226665910306),(852,136352327458880),(855,3547451),(857,16644784218),(861,3449113),(862,3547417),(863,91281500304216125042147366),(865,3416349),(868,3383583),(873,3547423),(875,4103680161037077476063644573151854575995183151),(877,14499591248083033849922),(879,1004405532986228875),(882,155186539079191546771280519075977541050402),(887,19647258394225192691089440),(889,3481903),(890,9298239982621621100591),(897,3579082725447983906838),(902,9187564047073665368209),(913,3547457),(914,75263934305757314929655965),(915,111234162421339913628229664),(916,1765477032278016054),(917,37783212016548400826384464),(918,1819520227806462006),(920,15052993570294320398402),(925,3219787),(939,7674638254519522304135),(940,6368958896100940945220406138454056),(941,12802603372845937917984),(952,3219811),(961,8191340768109532520602),(962,1634842402890383392),(963,3416427),(973,1139532216458084546),(982,657604719695413264),(984,3210003717241516040217),(986,2398346976348357214230),(987,9335110969818904748188),(989,3416445),(992,119860592590895),(1002,1418702609883955260),(1032,1794255),(1067,127558516924591),(1070,136904365957321),(1182,121510599205058),(1185,2629919),(1187,4612122915974116999197),(1188,9150639005139001606187),(1189,1288079525166710806),(1193,1008908577555570715),(1196,1585320401054597185),(1198,3383611),(1206,131955220676655),(1207,11806425149669892284448),(1208,4612122917624860860448),(1209,1134990677303369817),(1211,16644489303),(1212,2031798),(1220,16980541611),(1222,9335056924423077978290),(1224,12885844032),(1225,12282364079),(1227,122607359090854),(1231,80273610948694),(1233,3514721),(1235,1445708812874547232),(1236,616566981956874076480680189984),(1238,707150362641645626),(1239,3383643),(1242,3416379),(1245,309519165923766794971609792538),(1246,1134987379708313724),(1247,864771402066083904),(1257,29319845722916825407553568),(1258,122060556427459),(1260,16913465468),(1263,12886392896),(1264,819735405792378934),(1268,1425487),(1270,100617260753046),(1274,16644833376),(1275,14315123807345938333762),(1276,16644522042),(1277,123158188490785),(1278,8781496958632446058671),(1282,436899197539819542),(1283,139103993028762),(1287,1008923428546789520),(1291,3383631),(1297,136902150979737),(1316,3481969),(1319,1135030266030686301),(1322,3383659),(1330,130854434504879),(1336,1823994136123162642),(1338,19647258443765338347929626),(1340,1085484072456282306),(1345,1071959527598186666),(1346,15973458095),(1359,13577366650333239574576),(1360,1013431426891710658),(1366,1121520016837673154),(1367,7084387452663326171179),(1371,874060931337305936670510252112),(1377,1013431976446238880),(1385,9335174018564219273410),(1390,100067236249654),(1394,1288077324331466777),(1399,16980541660),(1400,70730351792736862400528588),(1411,3579064711049474424854),(1412,1288061931168702486),(1413,12765709902292852490266),(1417,13577366650333239771216),(1422,122408351372412926619615298),(1423,130857656139978),(1425,136349643104279),(1427,616566981956874076480680198176),(1428,309517654397557380915957006361),(1431,136349106503727),(1432,7158178974346951868550),(1448,1925342),(1455,12282363950),(1458,12765709907790410670109),(1464,105563586494497),(1465,1121530461929537689),(1473,1008927827197239452),(1474,12550815898),(1476,34156139261156903793066016),(1477,123616834470152191827386402),(1483,9150449852305653301398),(1485,1818831),(1486,11812593799),(1487,1974494),(1492,297140974714950986839901093940),(1494,1013431975707648145),(1495,102264245706810),(1503,102266795909178),(1507,8191340768109532520587),(1510,139103993299101),(1512,34155991763780352531103776),(1513,1139532215182966941),(1516,58639839069354977142194310),(1517,1134992874514653270),(1518,65893320177501174644793376),(1519,14020088509751939129436),(1520,100066027823132),(1524,113262180384815),(1526,58639839069354975732777094),(1532,37782510941179011878092822),(1538,309514329630138468605683433504),(1539,130857051955366),(1540,56825306493165181198278796),(1541,1008919579114192929),(1542,626456299680560257235109888134),(1545,708163969013839111175341989920),(1551,1441253589946695712),(1552,995415927595483293),(1555,554655172533148424415441158278),(1558,16712081616),(1561,11584848044703789326362),(1564,113261911916591),(1566,1121515617918664857),(1568,15089733922307694616582),(1569,11585361481450796834863),(1570,114859759342597481028821024),(1575,11806479192865622130720),(1576,14942272563556993163270),(1584,113811735830663),(1586,1013431425616593053),(1595,11806208973589042167833),(1596,8043708243427744768027),(1606,15973343398),(1607,1085498363825406097),(1608,12550643851),(1619,136354475475033),(1621,873796744135131270),(1623,101167352111254),(1627,1085481870144282769),(1635,30908242657111673064529238687224348704),(1637,534854175943384603354314457224),(1645,13825605679),(1647,123158188392481),(1650,15033172023),(1652,113262583087151),(1656,14631223386),(1657,119856431841359),(1658,16912924796),(1659,3394610782212584636438),(1661,824256600088977543),(1664,1053965470992777249),(1665,1008926176184057889),(1666,1071980969953902726),(1697,12987016787981905813536),(1703,11806749441829015871520),(1705,13355929156955920621615),(1716,1818703),(1718,1080981022584717456),(1724,8855419053355559501905),(1725,16616688747294723640189032772942249990),(1728,1818799),(1729,8855364996965891448886),(1731,109412398870107956041179215),(1732,113261912653878),(1733,12987016787981637378080),(1734,67707852726712808970059920),(1735,37783211921949165929889821),(1737,11806740428032691372064),(1743,309519165923789313519502458912),(1752,101167352135855),(1753,15033327712),(1755,13355924648408021327914),(1756,16174768303),(1763,103366643802266),(1764,1022419930287661190),(1771,96722847007572817363796000),(1773,15101190319),(1780,130854837248175),(1781,130854434496678),(1784,453138950417373309717425946650),(1787,136903225057464),(1788,130854434422830),(1798,103366643802259),(1800,136905574195384),(1807,12215058455),(1811,102264782405655),(1818,123159127523375),(1820,11806425149670160719904),(1821,123616354697175890374443033),(1822,1499311),(1826,130854434562223),(1829,109412398870107956040917039),(1832,68010268680585698883141777),(1845,123315045737123898500644930),(1852,129205167120559),(1869,8892402629996791070865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2535828 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3ec23b8c771c75 0x246c28a887d00c6 0x10642a48c2d1086 0x155c38c841f0846) (w 0x1e432a86c90ed2 0x30b444b40a98002 0x2a621184190152 0x2be04181910035)) (q (w 0x106404580a904a6 0x2bc41440a98846 0x108c20c808b0152 0x201c13783788153) (w 0x22c20c84230152 0x7fc61987f48153 0x9bc70f83e700c6 0x1fcc3f581311612))) (q (q (w 0x1b4c10f40af8116 0x2efa05fc55b0ee6 0x20c00d82691326 0x2f82076c08b00f2) (w 0x20c00d8c8f03ca 0x1a5405780ed017e 0x1abc369808b00f2 0x2be054855b0ee6)) (q (w 0x31dc14b80811af5 0x20c13e813b027e 0x203c40980d5160e 0x1c8c03c8825102a) (w 0x156c3b986bd0da6 0x6bc07d40bf8002 0xc3c6bd40ed80c6 0x4b40978081052e)))) (q (q (q (w 0x2c1c03180fb1b26 0x224c41a8e2710d2 0x1c8c2a480bf043e 0x1b4c03c86550d7a) (w 0x2fe000855b0ee6 0x1fcc3f580ed0fe1 0x2bc1298655017e 0x156c3b987230da6)) (q (w 0x2a603c85490152 0xdda057c1bd04c9 0x152405940bf8002 0xccc0fa87588167) (w 0x3b639186af066a 0x3de28489a7189d 0x178a08ac0010d49 0x44fb411d8002))) (q (q (w 0x49600087308247 0x1a62096c0010db5 0x45d4412f8002 0x55e0008c50828f) (w 0x1b920acc0011881 0x458e415b8002 0x5ce0008e6a82c7 0x29c20bcc00107bd)) (q (w 0x41c941818002 0x5160008144831b 0x10720c8c001052d 0x422c41938002) (w 0x67e00081f2832f 0xb3a039c00100e5 0x411e41a38002 0x600080a6834b))))) (q (q (q (q (w 0x1e2053c4c500f1 0x18c07d41a7863e 0x6be0f4831881f7 0x75c67a8cc710f9) (w 0x6f6022865513be 0x108c4ec816713d1 0x67a0b3c69511da 0x1af40c880810592)) (q (w 0x1dcc09f87230da6 0x3540b38959160e 0x2124490880d12e6 0x674170807911da) (w 0x7e20b3c063116a 0x362c497419f9c7a 0xaec0388db90ee6 0x22d447681e5007e))) (q (q (w 0x22744f4869500c6 0x67c02d897302ce 0x15344768cf500c6 0x16e4ec8549122e) (w 0x110c1fd814f0161 0x414406803b044e 0x18c45a88db032a 0x3340c0872c80e3)) (q (w 0x1c6440686c915ca 0xccc3da865905aa 0xa7442482bb13b2 0x153a058c063116a) (w 0x2e7c2fa85d91d36 0x54c38c83350dea 0x3040c389bd0d92 0x2c419c82b50196)))) (q (q (q (w 0x8b45c2812b0c4a 0x22d41338227046a 0x2c6180801b00c6 0x99c19c81110569) (w 0x152c00f8c268183 0x23b40a087e90026 0x894119808300ea 0xd0406089d905aa)) (q (w 0x18c46d801b0162 0x27b2060c43d0163 0xc0409587b50196 0xaec10782f90812) (w 0x18c45a82670182 0x27a2038c0710162 0x7a40698695191a 0x1e432684ba8163))) (q (q (w 0x14c64689488183 0xf543268b230046 0x1e42a486950182 0x2cba029c14303d2) (w 0x2f40da801b196e 0x39c0d7802b0c9a 0x1c031830700a6 0x14e0588079005a)) (q (w 0x152c0318ce904f9 0x2f402989d8817b 0x81c5d740538062 0x152c44581e90162) (w 0x14c44589e900a6 0x152402a40538a96 0x6c1038cf280ab 0x7a402988df00aa)))))) (q (q (q (q (q (w 0xa94058854b0a92 0x1a4012805e80a7 0xb466d80070372 0xac02985190a96) (w 0x152403c865100c6 0x7a434a8c8d0036 0x962a58484800f 0x14e0f4865100cd)) (q (w 0x1c34a80251bf1 0x1a546f5402583d2 0x336a02ac00703d2 0x7402a801b0912) (w 0x9414c802b0076 0x152c016806303d2 0x11c1744007800e 0x176c403401d85ce))) (q (q (w 0x12540ce81951222 0x9645788cf05b6 0x22b2000c0150001 0x49c1ce4047955e) (w 0x17e0ce888480ab 0x22f2058c19d1169 0xff400840bd8caa 0x35c02882228183)) (q (w 0xd3c2c1865310de 0x88a028c01106a2 0x14406080d70636 0x441a8834f0b06) (w 0x1442fe80b680a3 0x14405e89e080a3 0x14bc0aa40518022 0x3c02840bd93aa)))) (q (q (q (w 0x89411682fc80a3 0x61c1ed81a48183 0x4cc2ab855909c2 0x1c644d786c90a16) (w 0xfc2069c7211346 0x97c66f40e78b5a 0xf0c3c1411184c2 0x17e02f88908267)) (q (w 0x26fa058c0b1122d 0x22ca0aac7ad0332 0x1a9c09241678976 0x67e0408158832b) (w 0x20044b9865103cd 0x19720d7c7fd194e 0x140c3fe8063050a 0x20044b981af15de))) (q (q (w 0x7ae3fe81b30fe6 0x1a3409c822b0681 0x1ffa09cc21b0642 0x2bbc0d0813903d6) (w 0x329c4008973035e 0x7c62d8879a83d7 0x6bc3388aef03d6 0x1fe465384ab12e6)) (q (w 0x16459841af9002 0x7ae17f828480b3 0x1ff44b880630085 0x20043ff87fd0366) (w 0x18c0d941f3835e 0x1ff40f9828503eb 0x7ae0f5880083e7 0x26a43b9827b0c9d))))) (q (q (q (q (w 0x7e61838ca70ab2 0x4dc627894300e5 0xac4240870d0576 0x67c0c340738956) (w 0x193c6c987190d92 0x145c0b9812300e6 0x1a5425181bb03f2 0x12b43fc87ed1006)) (q (w 0x1fec3fe88010962 0x6840f981eb0a9a 0x18c3fa8307194e 0x1ff40d987f3035e) (w 0x53c332870280e7 0x128c0dd8b850256 0x15340d788010ffa 0x99c65381f303d6))) (q (q (w 0x1ff40d980730342 0x4de6f489e880e7 0x11434a89fd0571 0x29c3db419f80f2) (w 0x103a0d7c079140e 0x10fc3ec81c90a1a 0x2f441b880750832 0xfc2d286410b26)) (q (w 0x95445e86790cea 0x1e4190819f0036 0xfe0228063114a 0x4ac03acc911819) (w 0x1b24069818707da 0x25bc38c807b00fe 0x20ec45e803f0576 0x67c00d88ef11e6)))) (q (q (q (w 0x18c45280790642 0x6bc09e885d006e 0xde022854f0026 0x1564214807b0349) (w 0x3d44b787211346 0x23cc41d803701a2 0x1e4190819f0036 0x5843278063114a)) (q (w 0x329c2a780450802 0xde03984b50956 0x140c34885ef15a5 0x6bc09e885d006e) (w 0x22f4022854f0026 0x1cc25a80790642 0x29c03a4037994e 0xfe45e8079008a))) (q (q (w 0x61a01bc03712e5 0x1c6c36486c301e6 0x2c9c3278d930e32 0x4ac05384bf0626) (w 0x153c0098059170a 0x229445e8079194e 0x142433d804500c6 0xdc03984b511de)) (q (w 0x1d60a983d8806f 0x1d44cf854d00a5 0xdc190898d04fe 0x12d4022807912e6) (w 0x54c008407f80e6 0x34602c8b8502a2 0x3440f4854d00cd 0x22f401b807f0cf6))))))) (q (q (q (q (q (q (w 0x12d40228079194e 0xde0848db300e6 0x19e22481e70271 0x1b2c21b407f80f2) (w 0x12fc18982770e36 0x842a78013003e 0x4ac03188a5117a 0x1e40228267170a)) (q (w 0x23bc653807f12e6 0x363a069c073096a 0x12fc5ed82bb0c6e 0x13c40a7833906fa) (w 0x1fc4b980d301a2 0x18c13388a5170a 0x840228079117a 0xdc0398ca7096a))) (q (q (w 0x1a9c1648c4e80ff 0x31dc2248125122e 0x93c38c850307ba 0x50c24f86c90b22) (w 0x243441f80d51296 0x224447f84af096e 0xdc47880631152 0x3f403f8ca700e6)) (q (w 0xd92039c07f11e2 0x23c2069c3210a76 0x18c17088ff0086 0x1cc13380d3122e) (w 0x3f403f8ca7006e 0x104201bc07f11e2 0x2382039c44903e2 0xdc2a680d38402)))) (q (q (q (w 0x1fc672887700fe 0x23c403283e5006f 0x147201bc07f006e 0x1d941648c4f0156) (w 0x49408e8c770d4e 0x33dc36483dd0e32 0x1fe06a81ef1296 0x26ec47a8e7913d1)) (q (w 0x144403c8c2d11ee 0x18c452881f0626 0x1645c2812b014e 0x23bc46e88fd0157) (w 0xc40168079117a 0x1c1ea85490a96 0x3ce0718651006e 0x3d6003801f0055))) (q (q (w 0x11403c88bd00c6 0x228c24f807e834b 0x80447188391116 0x12bc25b854b0aa2) (w 0xdc0798063034a 0x1fc10088de80ff 0x1fe01b85490a96 0x127c0eb83af04b9)) (q (w 0x15240d280230caa 0x35403f81c519e2 0xdc0798549034a 0xac6e48b8480ff) (w 0x18c003826708ae 0x11e414841af8a92 0x195467a804310e2 0xb840d2854b0062))))) (q (q (q (q (w 0x15240ddccf1035e 0x3cc01b807f035e 0x195410087f080ff 0x1fc079c7fb0ffa) (w 0x25da03fc0370a96 0x8040af41af80c6 0x1fc01b854b00c6 0xde03f802100ca)) (q (w 0x1c8c36986bd0321 0x3145838773027e 0x64619183fa80ff 0x207c50280cb172d) (w 0x25c05688fd0322 0x22f403180370a9e 0xf5403c826711de 0x252419780ce838b))) (q (q (w 0x211c48f801b04a2 0x36c413980e88393 0x2f340e48c61195e 0x6520e4c29d0576) (w 0x3e419b838f03ee 0x1bcc38c8c770392 0x141c28289b50d76 0x20b458389d90a06)) (q (w 0x1b2c36686cf0d92 0x28140a189710cba 0x47c48f884704ae 0xdc32686b313f2) (w 0x3541ea854f00c6 0x6444164195838a 0x1acc0218a0500e2 0xd5417080630c9a)))) (q (q (q (w 0x3540ca809708ae 0x7141ea80370a9e 0x264c13087e6812f 0x23ac041801b00ee) (w 0x65604b854d0323 0x36c20e2c6951c89 0x23744f4806305be 0x25c03c82670a9a)) (q (w 0x27d40ca864d07aa 0x3ec0d689f4812f 0x8a04bc979012e 0x3ee04b854907aa) (w 0x7fc18087851b6d 0x5f401d83fb0af6 0x2294166864b0006 0x237447a8063000e))) (q (q (w 0x23ec03c88bd11de 0x152c2a48021008a 0x25c07d86510007 0x6c126819a8077) (w 0x6561838083057a 0xd9c0ca801f1135 0x65644089351212 0x65415d80290085)) (q (w 0x15244848881000e 0x152c4758031126a 0x19540be88b301aa 0x3ec001803b02ce) (w 0x3ec00181af012e 0x3ec001864d012e 0x1ed2001c643012e 0xbe4095803b8602)))))) (q (q (q (q (q (w 0x16ac15d8217170a 0xc4022800700b2 0x341204bc079117a 0x25c09e81e1005e) (w 0x10042a78031000e 0x2fb2017c0450d2a 0xfb405381a71922 0x152c00988f1140a)) (q (w 0xdc26b802f11ba 0x22f403c80450006 0x178403c402f8ca2 0xc845ec4097917a) (w 0x2c1c00d812b00a6 0x25c47b84230106 0xc45e8079006e 0x23c42a688dd008a))) (q (q (w 0x194401788ef0a92 0x3ee02980d0812f 0xbc477854d012e 0x22f403c80450006) (w 0x2e0c232402f8ca2 0x5842d6803f0cbe 0xc445e80790d2a 0x25bc0c08542812f)) (q (w 0x274c3b9830f0e46 0x6c28582550aae 0xfc0cf88f7103e 0x153c2008013012e) (w 0x23cc41d803711de 0xc44788003008a 0x2cc201fc0790642 0x153403a898d00a6)))) (q (q (q (w 0x1e40228321007e 0x194401780cd117a 0xb400380aa80a7 0x114001854f11ba) (w 0x23bc47e88bd00f2 0x25e4a3881e80eb 0xad405380ab8576 0x4c4788059170a)) (q (w 0x11400180370a96 0x16647e88bd00f2 0x14c02c80fb00e9 0x1e445e802f0196) (w 0xc3288991008a 0x4c00f881e805f 0x694478854f140a 0x114001803711de))) (q (q (w 0xefa029c8bd00f2 0x99c00181e70232 0x2aa03ac04500f2 0x3445c28339029e) (w 0x1524478807500e2 0x22f4001803700a6 0x14e022807904ce 0x3342a7803f00b1)) (q (w 0xfe02980cb034a 0x1d40a7809700e1 0x69415d88f1007e 0x14c0658445056a) (w 0x11403c88a504ce 0x6a01fc02f006e 0x128412381e312de 0xccc19b8301049a))))) (q (q (q (q (w 0x262434a87230da6 0x3ac0a1803a80a7 0x155c47f8891024e 0x86c15d80530ee6) (w 0x79c22485030512 0xdc201dc003006e 0xd441de83cb00ae 0x4c093831b10ba)) (q (w 0xcdc71d812480a7 0x30b44978197085a 0x10641f0850518ee 0x1b24583865d0e32) (w 0x248401c8555113a 0xc01b80ad1092 0x9b453c403981aa 0x32aa02bcc2d1c22))) (q (q (w 0x6c6578db10872 0x4c02b890502f2 0x3e202cc8c11202 0x1aec61684630002) (w 0x1c7409f84190f76 0x313c3da807f0e36 0x242c18380590576 0x20f4480888f1206)) (q (w 0x14c06a80370072 0x364c48840018006 0x1b2415d871900ae 0x245c4a583070052) (w 0x446288ff1122 0x35408f854f0076 0x6001802f007e 0xc000808f0099)))) (q (q (q (w 0x155c47f4001805e 0x19c0388a4f0086 0x4ac57286c90ed2 0x153c009801f170a) (w 0xb84001803f006e 0x422b835504ce 0x115c1aa80f5005e 0x1ca000c02f0002)) (q (w 0xa240b682ab0306 0x103422484e50f36 0x1524001869503ce 0xe62b383708027) (w 0x13bc22a8041088e 0xee093831b0782 0x734507893d0095 0x30b402484810116))) (q (q (w 0x15242a6800303be 0x2d40ba80e88093 0x1a5465789931b62 0x239c0bc88e4809b) (w 0x6c04188e31116 0x1362a68049009a 0x6444588350289 0x1c8c36986bd189e)) (q (w 0x3540628b070ee6 0x5407c4019928e 0x1c740b986bb02b2 0x313c2168b290f6a) (w 0x222c47383b7060e 0x30b410088e31072 0x13415d80190832 0xbc00180370076)))))))) (q (q (q (q (q (q (q (w 0x153426b803f01aa 0x1360e9801a802b 0x222417b8e3d163e 0x24006800f06a2) (w 0xc34a801506aa 0x15242a680d300b6 0xbc0098549023e 0x19ac2e240158002)) (q (w 0xdf42c18339013e 0x54427881530082 0x400a8267170a 0x601780030d2a) (w 0x112200ac9710085 0x14e0f382d90512 0x21d443b801519ea 0xaa02bc0030caa))) (q (q (w 0x14c001405980d6 0xfc32a800100b2 0xb140e84053805e 0x64076813f0592) (w 0x108c3b9818f160e 0xc1c041887d1b16 0xc01b88690092 0x135c43b886f10f2)) (q (w 0x21c4029805b05b2 0x16406a80570a9a 0xfc32a802f13be 0x37dc6c640198002) (w 0xc61681df0902 0x83c06083e68093 0x20c583801b0256 0x64024887d0846)))) (q (q (q (w 0x15c2a6887105b2 0x1954000805910ee 0xfc06a802f006e 0x6628184488003) (w 0x1b7c121812907a5 0x2a017c20f0d2a 0x115422380410072 0x2c7c1a883c109de)) (q (w 0x2e2a48695024e 0x25201cce3d0035 0x1a42bc84c70096 0x31941008112807f) (w 0x152c0af803f0abe 0x2dc40428091005a 0xc000818909da 0x140c5ee80ea8003))) (q (q (w 0x9c1bf8449064e 0x204a013c063008a 0xfe0228655140a 0x25c44348de915b9) (w 0x11434a865519ea 0x6dc01f404b80c6 0x9c67880630096 0x18c0228e1f0ca2)) (q (w 0x3f401b80030002 0x9e0008063008a 0x2a201fc0ff0001 0xc01b8695026e) (w 0x1534000806310e2 0x21c403b87cf036e 0x403180450caa 0x11407e80270a9a))))) (q (q (q (q (w 0x2d92013c00100c6 0x1ac4388813090e 0x33c432a8cf503ae 0x152c0188023008a) (w 0x152401f800100c6 0x18c0228065004e 0x9e0d080018002 0x140c09c865d0fe5)) (q (w 0x20043fe81e70892 0x9c00087ff050a 0x54406403f8006 0xa1440087fd007e) (w 0x110a00ac0010ffe 0x1c8c62787f3029e 0x25644a387730fd6 0xf8c02484190576))) (q (q (w 0x1fd44008037185a 0x542a68001050a 0x1fca01fc003004e 0xc1c126801b14ca) (w 0x29246c98a9f0742 0x362c3b9876d0e46 0x203401f88070846 0x1a5401d88050026)) (q (w 0x20043fc8003006e 0x1fec01382850fea 0x6cc00080150a9a 0x1ff40fa80010ffa) (w 0x152c07940038002 0x52a000c0010006 0x401e82d503ca 0x254c47f400387aa)))) (q (q (q (w 0xe00180e28027 0xf5400ac2d50571 0x9e328800100f2 0x9c00d84610005) (w 0x2001c0e30ca2 0x25dc03c40278896 0x1e201dc027006f 0x64441403f977e)) (q (w 0x45a024c9710cba 0x112421f8bd3187a 0x122025c0030002 0x3f467880030caa) (w 0x9c01d803f00f2 0xeec0f28064807f 0xfc0008079007a 0x4073803c807f))) (q (q (w 0x14e21381bc8093 0xf401f81c512f1 0xc03340578002 0x19e0ae8a8280b3) (w 0x83c00186950ce2 0xaec033867280d7 0x155c3b987231bae 0xbc2c7806b0956)) (q (w 0x43c082869506aa 0xc2a7820f0582 0x401e8059149e 0x111a017c03f00ae) (w 0x40778ccb00da 0x2e40e340678006 0x19b40d4406b8006 0x72c01a806708a2)))))) (q (q (q (q (q (w 0xc107806b01de 0x198401f8001007a 0x83c160802f10ba 0xf400a86950a9e) (w 0xbe02b8001007e 0xb044d680431379 0x114170854f01b2 0x83c00a80591922)) (q (w 0xf418f8e0d1b8e 0x15c01f802f0002 0xf40e280fc802b 0x54478803f0002) (w 0x411d803c802b 0x265a00ac03f002a 0xf401b81e504c2 0xbe00a8001013a))) (q (q (w 0x9844c980030135 0x30f201ac001007a 0x403984490a56 0xc5c43e403f8006) (w 0x21c4434881310f6 0xfc02d865500af 0x2c4c983fd006a 0x153401e8261005e)) (q (w 0x414000809d00f2 0x3f2017c0150006 0x27401782611326 0x1e400a8001007a) (w 0x37c0248052805f 0x12c000803d0016 0xbc001802707fa 0xfe01d80150a9a)))) (q (q (q (w 0x14b42ac8c3d156d 0x5fa024c0010a06 0x17542118049150a 0x75c438887d0292) (w 0x6c401e86950caa 0x542a680690002 0xfc1308b9d006a 0xf4005807901be)) (q (w 0xff4025805b0002 0xec0178003004e 0x1e401380fd002a 0x9e00180b68017) (w 0x33ec01381710889 0xf4001826705a2 0x9e00a854d0002 0x2c01382910089))) (q (q (w 0xbc0b78000805f 0x542a683a70016 0x2e0058027008a 0x9e005806312f1) (w 0x9c05786551b11 0x542a68001007a 0x2e0058063008a 0x43200ac43b006d)) (q (w 0x5400d800b0a96 0xdc409a8098802b 0x14299853706aa 0xb400a84d10af2) (w 0xac0da803100f2 0x1600580010006 0x7040318a2312f1 0x6002800b0002))))) (q (q (q (q (w 0x7a002c0990089 0x1524003845706aa 0x400280030016 0x16001800b0056) (w 0x2c2a480030375 0x600280630002 0x84002806300c9 0xe6b480018002)) (q (w 0x37c2002c001173d 0xaec14a40078196 0x1b2c4da80290202 0x50c18380071296) (w 0x2e0708078800f 0x1e200ac00116a1 0x6e402e401f8caa 0xa60008b9a804f))) (q (q (w 0xe2015c5db02cd 0x46c0402d8106 0x642018c01b005f 0x25ba01ac979018e) (w 0x6c4a48255019e 0x1c646c983030316 0xa7436786c90de6 0x23201bc847123e)) (q (w 0x68c350842d0b52 0x1ec53a812f0606 0x128c32e80db04aa 0x38f403c801b1292) (w 0x245401b8257002e 0x27e40a1891f108e 0x5400280350112 0x16dc3f34017818e)))) (q (q (q (w 0x24d441680271bb6 0x235c1808307060a 0xbac71e8948804f 0x9c6c9871912ba) (w 0x2244fc80c70286 0xf5400280170046 0x5e4bc86b3006a 0x5e00b80c71165)) (q (w 0x27d42eb88d70055 0x67408280210c9a 0x5c1ea80010332 0x5e00b80210d52) (w 0x8620d85170ab1 0x152013c0010d2d 0x49c13c820b0736 0x35c00d402b8002))) (q (q (w 0x46c082ca806b 0xdc4088016806f 0x40124017818e 0x245c00389e8804b) (w 0xde44888e111fe 0x222a01cc25b066d 0x6432e403b88f6 0x38d45f480790f82)) (q (w 0x13a00cc02f0036 0x1c6a01ec92f000e 0x23b41838d9303ba 0x35e401d803d0846) (w 0x6c2d28856807f 0x2e2c5f481270a42 0x1eec6c38c45112a 0x1dac0ea872314aa))))))) (q (q (q (q (q (q (w 0x15643b887730ed2 0x142402187290cae 0x20d444e888b112e 0xa7400b86591126) (w 0x1c23a8c048087 0x1c01688ec800f 0xee2003c043007a 0x4b41c383911626)) (q (w 0x6340c3402d8e76 0x12c425180810246 0x84289802d0e52 0x29244d189590ab2) (w 0x1c7c39086c9142e 0x24141838d930e32 0x20f448088df1216 0xdc01f8007111e))) (q (q (w 0x32400c8659053a 0x2c2a003c017000a 0x252c20182a30eb6 0x50c211892f0242) (w 0x484005894a8043 0xec01088ed0286 0xe2010cd831af2 0x55c0ec402d857e)) (q (w 0x2c3814037988a 0x1eec0168081006e 0x15643b9876b0e46 0x222c44b88690a12) (w 0x2e4498835113a 0x2fe2016c0c31105 0xb467a80f70546 0x33c400c80210016)))) (q (q (q (w 0x1c00b80050192 0x245c0df88768017 0x2c44888ff0026 0x5c0648019000e) (w 0x2e017853c800f 0x301c1b8820b0685 0x115400881e9058e 0xfd458f83c1079a)) (q (w 0x4ca009c5fb024e 0x13200cc001029a 0xbdc05e80d70636 0xd3c006800f06a2) (w 0x8600083550012 0x140c29780f113a5 0x12ac00d82550892 0x1362016c073005e))) (q (q (w 0x1cf414781d5003a 0x58c08e81470ef2 0x1a0439385170a26 0x1eec52489a30542) (w 0x1c7c390895d14aa 0xedc6c987190e36 0x239c01688ed060e 0xc47288e3000a)) (q (w 0x2c06480210026 0x1c26b80170cb2 0x4ac3ea82e88017 0x42c27d82750c6e) (w 0x9aa00ec0010082 0x6140ac80bf0326 0x8603e80810276 0x2e2c4da828d05d1))))) (q (q (q (q (w 0x61c3da81930d96 0x3604218402d960e 0x11da005c00b0002 0x14ac22988130576) (w 0x307c05d402f8a5e 0xbc06e82830602 0x1dcc3b687231492 0xbe03984ab1b16)) (q (w 0xfac01687571c3d 0x13dc578812b0292 0x934419887909f6 0x353c33b40378002) (w 0x8243b985a50e46 0x8401684a31b16 0x145c01b845b02f6 0x367c5c485030a26))) (q (q (w 0x49c0eb80570baa 0xc1c6c4883310f2 0xff443e802f1106 0x21c46c1807910d2) (w 0x18dc246876a806f 0xe628180a51a86 0x41ce839b09f5 0x440b282308077)) (q (w 0xac01c803b0472 0xc1c43e83fd0356 0xae30188691106 0x5cc2d283850711) (w 0x36c25181150412 0x7422d8021005a 0x2e2428185130a2e 0xac0eb85d51b3e)))) (q (q (q (w 0x220c183883310f2 0x21a41fe887d005e 0x6c301807d0102 0x21c46c180791872) (w 0x313c15d818e803b 0x12ac6c587730e46 0x74093803703ae 0x21f40178883060e)) (q (w 0x195443483fd10e2 0x2c0038079000a 0x21c2003c0170192 0x4031801f1ad2) (w 0x761368b728017 0x2e0008b9b0015 0x230440d852509f1 0xd4c09581430262))) (q (q (w 0x15da00fc00106a2 0x42b940218002 0xb600084fc8057 0x2eb2017c0011585) (w 0x405140378002 0xee00087248073 0x394201ec0010281 0x41d5403f8002)) (q (w 0x10e00082048083 0xab2024c001178d 0x44400d40018002 0x2400680508037) (w 0xac01981048097 0x2dc2000c1890002 0x13445568085006e 0x134404840338002)))))) (q (q (q (q (q (w 0x33a2000c0330002 0x6e402040338016 0xd4402585ce806f 0x2c003404b86aa) (w 0xc4013860119d2 0x9c3008e350016 0x2c02340078062 0x92c09a845c804f)) (q (w 0x222a023c2d503ce 0x29d2026c0290236 0x222c63c804d01e2 0xaca026c0290016) (w 0xaec0ed895d1886 0x38e40ad86ef0e32 0x30e2027c20304aa 0xca028c0a10052))) (q (q (w 0x2c00b40338052 0x13c0e786ee80a7 0x8a027c20304aa 0x1ec440b40138026) (w 0x2c44287f5004e 0x1c643648c128047 0x7f4011c0231c72 0x1e4014800b054e)) (q (w 0xc402880c90026 0x7f2013c00700a6 0x8c005830101ba 0x2cc01384cd1542) (w 0x4c03c8029006e 0x1c029803100a2 0xc40148cdb0192 0xdc041804c8047)))) (q (q (q (w 0x4c011803304aa 0x324003805300a2 0xa40188cdb0062 0x1c4b68030800f) (w 0xc1c46d40078052 0x232c328804f0386 0xd40298079002a 0x21bc4508889119e)) (q (w 0x1c1aa8353069e 0x424003c0a10016 0xe424b803e8027 0x1045b884d108fa) (w 0x37dc01783708047 0xec26882d51ada 0x2c66f8169010a 0x1bc02981890052))) (q (q (w 0x2d7a013c0a1000e 0x284003806f0036 0x30842d881ec8037 0x302420a83e90206) (w 0xa7c0958301060e 0x354c3c686af05da 0x2c42bd816b02ba 0x1bc27689fb008e)) (q (w 0x17c68082030142 0x1b5a017c2750016 0x340c1548a550f2e 0xdc42cf80190b4a) (w 0xbc09a801d0706 0xacc072801100c2 0xa4605805f056e 0x1754152801b05aa))))) (q (q (q (w 0x11c05880151a02 0x9c01289fb0026 0x14c050806f09da 0x2f7a008c0070016) (w 0x134c28186770c6e 0x534024802d0b62 0x340c1d483f5042a 0x392c15485bf0af6)) (q (w 0x1afc37887870f76 0x80c2ea801103b6 0x17c15280151a02 0x6c16a80291816) (w 0x27ec00980470162 0x28403784ed004a 0x8c003800b00a6 0x14c0c4800b004e))) (q (q (w 0x46050800700de 0x1cac46585d30095 0x230420c8503010e 0xac31b85a511b6) (w 0x41c00080430042 0x5c00f84d108fa 0x24c0bb809102aa 0x1c03781890016)) (q (w 0x22e446788890142 0x240078029001a 0x601e80050022 0x1601484850061) (w 0x600280030001 0x401882c30089 0x52 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h15 h59 h79 h86 h90 h95 h107 h115 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2535828 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3931,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1037,Z1958,(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨(R u15 (R u7 Z318 7) 15),Z4048,(R u15 (R u7 Z318 7) 15),(R u15 (R u7 Z318 7) 15)⟩,Z1274,(R u34 Z2132 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z594,Z4125,Z594,Z594⟩,Z1500,(R Z2328 u125 125),Z3574⟩,⟨Z722,(R u115 Z1791 115),(R (R Z2539 u81 81) u114 114),Z3799⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1069,Z2017,(R u59 Z2916 59)⟩,⟨⟨(R u1 Z420 1),Z4066,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u59 Z1350 59),(R u59 Z2178 59),Z3323⟩,⟨⟨Z613,Z4151,Z613,Z613⟩,(R u86 Z1535 86),Z2357,Z3618⟩,⟨Z790,(R u98 Z1839 98),(R (R u115 Z2645 115) u123 123),Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4007,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1156,Z2045,Z3003⟩,⟨⟨(R Z484 u2 2),Z4084,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1400,Z2241,Z3451⟩,⟨(R u15 Z633 15),(R (R Z1656 u95 95) u128 128),Z2377,Z3670⟩,⟨Z822,Z1886,(R (R Z2726 u55 55) u61 61),Z3878⟩⟩,⟨⟨⟨Z275,Z4030,Z275,Z275⟩,(R u86 Z1211 86),Z2070,(R u59 Z3079 59)⟩,⟨⟨(R u15 Z531 15),Z4105,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1447,(R (R Z2300 u47 47) u61 61),Z3498⟩,⟨Z681,(R u34 Z1723 34),Z2463,Z3739⟩,⟨(R Z941 u51 51),(R u34 Z1916 34),(R u86 Z2783 86),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3937,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1044 u22 22),Z1986,Z2875⟩,⟨⟨(R u7 Z362 7),Z4052,(R u7 Z362 7),(R u7 Z362 7)⟩,(R (R Z1285 u81 81) u90 90),(R u98 Z2145 98),Z3221⟩,⟨⟨Z598,Z4131,Z598,Z598⟩,Z1506,Z2332,Z3589⟩,⟨Z777,(R u34 Z1802 34),(R u34 (R u18 Z2561 18) 34),Z3806⟩⟩,⟨⟨⟨Z141,Z3957,Z141,Z141⟩,(R u86 (R u82 Z1108 82) 86),Z2025,Z2947⟩,⟨⟨(R u1 Z426 1),Z4070,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1362 u31 31),(R Z2192 u47 47),Z3333⟩,⟨⟨Z617,Z4161,Z617,Z617⟩,Z1542,Z2362,Z3633⟩,⟨Z794,Z1852,Z2666,Z3852⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4015,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1180 u71 71) u95 95),Z2052,(R (R Z3017 u90 90) u114 114)⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4093,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,Z1411,Z2262,Z3460⟩,⟨Z651,(R u34 (R u1 Z1666 1) 34),(R u127 Z2411 127),Z3686⟩,⟨(R Z826 u79 79),Z1893,(R Z2747 u125 125),Z3896⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4034,(R u86 Z287 86),(R u86 Z287 86)⟩,Z1218,Z2088,Z3111⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4111,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,(R (R Z1470 u31 31) u61 61),Z2306,Z3521⟩,⟨Z695,(R u98 Z1732 98),Z2470,Z3758⟩,⟨(R u115 Z963 115),(R u34 Z1924 34),Z2793,Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3943,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u86 Z1052 86),(R Z2007 u71 71),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z401 u71 71),Z4056,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u18 Z1299 18),(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z604,Z4137,Z604,Z604⟩,Z1513,Z2339,Z3596⟩,⟨(R u15 Z781 15),(R u34 Z1813 34),(R u115 Z2627 115),Z3816⟩⟩,⟨⟨⟨Z176,Z3981,Z176,Z176⟩,(R u86 (R u82 Z1115 82) 86),Z2031,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4076,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1381,Z2228,Z3341⟩,⟨⟨(R u15 Z621 15),Z4165,(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R Z1628 u31 31) u64 64),Z2367,Z3641⟩,⟨Z814,Z1867,(R u115 Z2681 115),Z3857⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4020,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1189,Z2056,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u15 Z517 15),Z4097,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1426,Z2268,Z3465⟩,⟨Z663,(R u98 (R u65 Z1692 65) 98),Z2435,Z3716⟩,⟨(R u18 (R u1 Z836 1) 18),Z1900,(R Z2752 u125 125),Z3902⟩⟩,⟨⟨⟨(R u15 (R u7 Z302 7) 15),Z4038,(R u15 (R u7 Z302 7) 15),(R u15 (R u7 Z302 7) 15)⟩,Z1228,(R Z2112 u107 107),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z565,(R Z4115 u107 107),Z565,Z565⟩,Z1479,Z2315,Z3538⟩,⟨Z704,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2482 u128 128),Z3763⟩,⟨(R u18 Z973 18),(R u98 Z1938 98),(R Z2800 u114 114),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3947,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u86 Z1059 86),Z2011,(R Z2909 u128 128)⟩,⟨⟨Z405,Z4062,Z405,Z405⟩,(R u18 Z1306 18),(R u98 Z2161 98),Z3317⟩,⟨⟨Z608,Z4143,Z608,Z608⟩,(R u86 Z1528 86),Z2344,Z3614⟩,⟨(R u15 Z785 15),(R u98 Z1829 98),(R u115 Z2636 115),Z3827⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z3993,(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,(R u86 Z1126 86),Z2041,Z2989⟩,⟨⟨(R u65 Z449 65),Z4080,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1393 u95 95) u123 123),Z2233,Z3432⟩,⟨Z628,Z1649,Z2371,Z3661⟩,⟨Z818,Z1877,Z2710,Z3873⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4024,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1199,Z2063,Z3071⟩,⟨⟨(R u15 Z524 15),Z4101,(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R Z1441 u84 84) u90 90),Z2294,Z3491⟩,⟨(R Z667 u79 79),(R u34 Z1715 34),(R (R Z2459 u47 47) u64 64),Z3730⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z1905,Z2767,(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4042,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1247,(R u34 Z2122 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z590,(R Z4121 u107 107),Z590,Z590⟩,(R (R Z1495 u95 95) u125 125),Z2324,Z3553⟩,⟨Z718,(R Z1769 u51 51),(R Z2487 u128 128),Z3773⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),(R u127 Z2841 127),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3932,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1038,(R u7 Z1962 7),(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨(R u15 (R u7 Z320 7) 15),Z4049,(R u15 (R u7 Z320 7) 15),(R u15 (R u7 Z320 7) 15)⟩,Z1277,(R u34 Z2134 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z595,Z4128,Z595,Z595⟩,Z1501,Z2329,Z3575⟩,⟨Z723,(R Z1794 u107 107),(R u34 (R u18 Z2551 18) 34),Z3800⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3952,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1075 u81 81),Z2019,(R u59 Z2927 59)⟩,⟨⟨(R u1 Z421 1),Z4067,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u59 Z1351 59),(R u59 Z2180 59),Z3325⟩,⟨⟨Z614,Z4158,Z614,Z614⟩,Z1536,Z2358,Z3619⟩,⟨Z791,(R u98 Z1840 98),(R (R u115 Z2646 115) u123 123),Z3847⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4009,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1177 u95 95),Z2046,(R (R Z3013 u90 90) u114 114)⟩,⟨⟨Z486,Z4085,Z486,Z486⟩,Z1401,Z2242,Z3452⟩,⟨(R u15 Z634 15),(R (R Z1657 u95 95) u128 128),Z2378,Z3680⟩,⟨Z823,Z1887,Z2729,Z3879⟩⟩,⟨⟨⟨(R u86 Z276 86),Z4031,(R u86 Z276 86),(R u86 Z276 86)⟩,(R u86 Z1212 86),Z2076,(R u59 Z3080 59)⟩,⟨⟨Z536,Z4106,Z536,Z536⟩,Z1452,(R (R Z2302 u47 47) u61 61),Z3500⟩,⟨Z692,(R u34 (R Z1729 u2 2) 34),Z2465,Z3741⟩,⟨Z960,(R u34 Z1917 34),Z2787,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3938,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1046 u22 22),Z1989,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z369,Z4053,Z369,Z369⟩,(R (R Z1286 u81 81) u90 90),(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z599,Z4132,Z599,Z599⟩,Z1507,Z2333,Z3591⟩,⟨(R u15 Z778 15),(R u34 Z1810 34),(R u115 Z2621 115),Z3808⟩⟩,⟨⟨⟨Z161,Z3958,Z161,Z161⟩,(R u86 (R u82 Z1109 82) 86),Z2026,Z2948⟩,⟨⟨(R u65 Z434 65),Z4071,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1369,Z2223,Z3335⟩,⟨⟨Z618,Z4162,Z618,Z618⟩,(R u86 Z1546 86),Z2363,Z3635⟩,⟨Z795,Z1854,(R Z2671 u51 51),Z3854⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4017,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1181 u71 71) u95 95),Z2053,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z512,Z4094,Z512,Z512⟩,Z1412,Z2265,Z3462⟩,⟨Z652,(R u34 (R u1 Z1668 1) 34),(R u127 Z2416 127),Z3690⟩,⟨(R Z827 u79 79),Z1894,(R Z2748 u125 125),Z3898⟩⟩,⟨⟨⟨Z288,Z4035,Z288,Z288⟩,(R u86 Z1222 86),Z2096,Z3112⟩,⟨⟨(R (R Z561 u79 79) u107 107),Z4112,(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,(R (R Z1471 u31 31) u61 61),Z2307,Z3524⟩,⟨Z697,(R u98 Z1735 98),Z2472,Z3759⟩,⟨(R (R Z964 u81 81) u84 84),(R u98 Z1932 98),(R u86 Z2794 86),Z3918⟩⟩⟩,⟨⟨⟨⟨Z88,Z3944,Z88,Z88⟩,(R u86 Z1053 86),(R Z2008 u71 71),Z2904⟩,⟨⟨(R Z402 u71 71),Z4057,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u18 Z1302 18),(R u98 Z2157 98),(R Z3229 u128 128)⟩,⟨⟨Z605,Z4138,Z605,Z605⟩,Z1516,Z2341,Z3602⟩,⟨(R u15 Z782 15),(R u98 Z1826 98),(R u115 Z2630 115),Z3817⟩⟩,⟨⟨⟨Z185,Z3983,Z185,Z185⟩,(R u86 (R u82 Z1119 82) 86),Z2034,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),Z4077,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1389 u95 95) u123 123),Z2229,Z3375⟩,⟨⟨(R u15 Z622 15),Z4166,(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R Z1629 u31 31) u64 64),Z2368,Z3644⟩,⟨Z815,Z1868,Z2690,Z3861⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4021,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1190,Z2057,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u15 Z518 15),Z4098,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1427,Z2269,Z3467⟩,⟨Z664,(R u98 (R u65 Z1694 65) 98),Z2446,Z3719⟩,⟨(R u18 (R u1 Z838 1) 18),Z1901,Z2753,Z3903⟩⟩,⟨⟨⟨(R u15 (R u7 Z305 7) 15),(R Z4039 u107 107),(R u15 (R u7 Z305 7) 15),(R u15 (R u7 Z305 7) 15)⟩,(R Z1233 u84 84),(R Z2114 u107 107),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z569,(R Z4116 u107 107),Z569,Z569⟩,Z1481,Z2317,Z3540⟩,⟨Z706,Z1746,(R Z2484 u128 128),Z3764⟩,⟨(R u18 Z974 18),(R u98 Z1942 98),(R u127 Z2834 127),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3948,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1063,Z2013,(R Z2910 u128 128)⟩,⟨⟨Z406,Z4063,Z406,Z406⟩,(R u18 Z1308 18),(R u98 Z2163 98),Z3318⟩,⟨⟨Z610,Z4145,Z610,Z610⟩,Z1529,Z2345,Z3615⟩,⟨(R u15 Z786 15),(R u98 Z1836 98),(R (R u115 Z2641 115) u123 123),Z3829⟩⟩,⟨⟨⟨Z194,(R Z3995 u107 107),Z194,Z194⟩,Z1129,Z2042,Z2992⟩,⟨⟨(R u65 Z450 65),(R Z4081 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1394,Z2235,Z3434⟩,⟨(R u15 Z630 15),(R Z1653 u95 95),Z2374,Z3663⟩,⟨Z819,Z1880,(R (R Z2721 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨Z247,Z4025,Z247,Z247⟩,Z1200,Z2064,(R u59 Z3073 59)⟩,⟨⟨(R u15 Z525 15),Z4102,(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1442 u84 84) u90 90),(R (R Z2297 u47 47) u61 61),Z3493⟩,⟨(R Z668 u79 79),(R u34 Z1716 34),(R (R Z2460 u47 47) u64 64),Z3733⟩,⟨Z917,(R u34 Z1906 34),(R Z2778 u22 22),Z3908⟩⟩,⟨⟨⟨(R u15 (R u7 Z314 7) 15),Z4045,(R u15 (R u7 Z314 7) 15),(R u15 (R u7 Z314 7) 15)⟩,Z1248,(R u34 Z2125 34),Z3177⟩,⟨⟨Z591,(R Z4122 u107 107),Z591,Z591⟩,(R (R Z1496 u95 95) u125 125),(R Z2325 u125 125),Z3560⟩,⟨Z719,(R u115 Z1778 115),Z2488,Z3774⟩,⟨(R u18 Z985 18),(R u98 Z1949 98),(R u127 (R u115 Z2843 115) 127),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3935,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1039,(R (R Z1979 u47 47) u55 55),(R u127 Z2852 127)⟩,⟨⟨Z353,Z4050,Z353,Z353⟩,Z1280,(R u34 Z2135 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z596,Z4129,Z596,Z596⟩,Z1503,Z2330,Z3579⟩,⟨(R u15 (R u7 Z735 7) 15),Z1799,(R u34 (R u18 Z2557 18) 34),Z3801⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3953,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u86 (R u82 Z1103 82) 86),Z2020,(R u59 Z2928 59)⟩,⟨⟨(R u1 Z423 1),(R Z4068 u107 107),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u59 Z1356 59),(R u59 Z2184 59),Z3327⟩,⟨⟨Z615,Z4159,Z615,Z615⟩,(R u86 Z1540 86),Z2359,Z3620⟩,⟨Z792,(R u98 Z1841 98),Z2647,Z3848⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4011,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1178 u71 71),Z2047,(R (R Z3015 u90 90) u114 114)⟩,⟨⟨Z498,Z4086,Z498,Z498⟩,Z1406,Z2247,Z3456⟩,⟨Z643,Z1659,Z2379,Z3682⟩,⟨(R Z824 u79 79),Z1888,Z2732,Z3881⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4032,(R u86 Z281 86),(R u86 Z281 86)⟩,Z1216,Z2077,(R u59 Z3081 59)⟩,⟨⟨Z541,Z4109,Z541,Z541⟩,Z1455,Z2303,Z3505⟩,⟨Z693,(R u98 Z1730 98),Z2466,Z3745⟩,⟨(R u115 Z961 115),(R u34 Z1918 34),(R u86 Z2788 86),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3939,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1048 u22 22),Z2005,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z396,(R Z4054 u107 107),Z396,Z396⟩,(R u18 Z1290 18),(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z600,Z4133,Z600,Z600⟩,Z1510,Z2335,Z3594⟩,⟨(R u15 Z779 15),(R u34 Z1811 34),(R u115 Z2623 115),Z3809⟩⟩,⟨⟨⟨Z172,Z3959,Z172,Z172⟩,(R u86 (R u82 Z1113 82) 86),Z2028,Z2958⟩,⟨⟨(R u65 Z437 65),Z4074,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1370,Z2224,Z3337⟩,⟨⟨(R u15 Z619 15),Z4163,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1606,Z2364,Z3637⟩,⟨Z796,Z1860,(R u115 Z2678 115),Z3855⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4018,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1182,Z2054,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u15 Z513 15),Z4095,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1413,Z2266,Z3463⟩,⟨Z653,(R u34 (R u1 Z1669 1) 34),(R u127 Z2422 127),Z3697⟩,⟨(R Z828 u79 79),Z1898,(R Z2750 u125 125),Z3900⟩⟩,⟨⟨⟨(R u86 Z289 86),Z4036,(R u86 Z289 86),(R u86 Z289 86)⟩,(R u86 Z1223 86),Z2100,Z3113⟩,⟨⟨(R (R Z563 u79 79) u107 107),Z4113,(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,(R (R Z1473 u31 31) u61 61),Z2309,Z3525⟩,⟨Z701,(R u98 Z1736 98),Z2474,Z3761⟩,⟨(R u18 Z971 18),(R u98 Z1936 98),(R u86 Z2795 86),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3945,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u86 Z1057 86),(R Z2009 u71 71),(R Z2906 u128 128)⟩,⟨⟨(R Z403 u71 71),Z4060,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u18 Z1303 18),(R u98 Z2158 98),(R u127 Z3260 127)⟩,⟨⟨Z606,Z4139,Z606,Z606⟩,(R Z1525 u22 22),Z2342,Z3603⟩,⟨(R u15 Z783 15),(R u98 Z1827 98),(R u115 Z2632 115),Z3823⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3985,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u86 (R u82 Z1120 82) 86),Z2039,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z446 65),Z4078,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1390 u95 95) u123 123),Z2230,Z3417⟩,⟨⟨Z624,Z4167,Z624,Z624⟩,(R (R Z1630 u31 31) u64 64),Z2369,Z3649⟩,⟨Z816,Z1874,(R (R Z2699 u84 84) u114 114),Z3866⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4022,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1191,Z2059,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R u15 Z519 15),Z4099,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1430,(R Z2271 u107 107),Z3488⟩,⟨(R Z665 u79 79),(R u98 (R u65 Z1695 65) 98),(R (R Z2456 u47 47) u64 64),Z3724⟩,⟨(R u18 (R u1 Z840 1) 18),Z1903,Z2755,Z3905⟩⟩,⟨⟨⟨(R u15 (R u7 Z308 7) 15),Z4040,(R u15 (R u7 Z308 7) 15),(R u15 (R u7 Z308 7) 15)⟩,Z1235,Z2117,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z575,(R Z4119 u107 107),Z575,Z575⟩,Z1490,Z2320,Z3542⟩,⟨Z713,Z1751,(R Z2485 u128 128),Z3765⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),(R u127 (R u115 Z2837 115) 127),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3949,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1064,Z2014,Z2912⟩,⟨⟨(R u1 Z408 1),Z4064,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1341,Z2166,Z3319⟩,⟨⟨Z611,Z4147,Z611,Z611⟩,Z1530,Z2355,Z3616⟩,⟨(R u15 Z787 15),(R u98 Z1837 98),(R (R u115 Z2642 115) u123 123),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3997,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u7 Z1132 7),Z2043,Z2994⟩,⟨⟨(R u65 Z452 65),(R Z4082 u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1395,Z2236,Z3439⟩,⟨(R u15 Z631 15),(R (R Z1654 u95 95) u128 128),Z2375,Z3665⟩,⟨Z820,Z1881,(R (R Z2722 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨Z262,Z4026,Z262,Z262⟩,Z1202,Z2065,(R u59 Z3074 59)⟩,⟨⟨(R u15 Z529 15),(R Z4103 u107 107),(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R Z1444 u84 84) u90 90),(R Z2298 u47 47),Z3495⟩,⟨(R Z670 u79 79),(R u34 Z1719 34),(R Z2461 u64 64),Z3735⟩,⟨Z922,(R u34 Z1910 34),Z2781,Z3909⟩⟩,⟨⟨⟨(R u15 (R u7 Z315 7) 15),Z4046,(R u15 (R u7 Z315 7) 15),(R u15 (R u7 Z315 7) 15)⟩,Z1259,(R u34 Z2126 34),Z3197⟩,⟨⟨Z592,(R Z4123 u107 107),Z592,Z592⟩,(R (R Z1497 u95 95) u125 125),(R Z2326 u125 125),Z3561⟩,⟨Z720,Z1779,(R Z2512 u51 51),Z3793⟩,⟨(R u18 Z986 18),(R u98 Z1950 98),(R u127 Z2846 127),(R Z3929 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1043,Z1985,Z2859⟩,⟨⟨(R u7 Z361 7),Z4051,(R u7 Z361 7),(R u7 Z361 7)⟩,(R (R Z1282 u81 81) u90 90),(R u34 Z2137 34),Z3220⟩,⟨⟨Z597,Z4130,Z597,Z597⟩,Z1504,Z2331,Z3582⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u34 Z1801 34),(R u34 (R u18 Z2560 18) 34),Z3803⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3956,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u86 (R u82 Z1107 82) 86),Z2021,Z2946⟩,⟨⟨(R u1 Z424 1),Z4069,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u59 Z1357 59),(R u59 Z2186 59),Z3328⟩,⟨⟨Z616,Z4160,Z616,Z616⟩,(R u86 Z1541 86),Z2361,Z3632⟩,⟨Z793,Z1850,Z2665,Z3849⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4013,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1179 u71 71) u95 95),Z2051,(R (R Z3016 u90 90) u114 114)⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4089,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,Z1407,Z2261,Z3458⟩,⟨Z650,(R u34 (R u1 Z1663 1) 34),Z2380,Z3684⟩,⟨(R Z825 u79 79),Z1892,Z2736,Z3895⟩⟩,⟨⟨⟨(R u86 Z283 86),Z4033,(R u86 Z283 86),(R u86 Z283 86)⟩,Z1217,Z2083,Z3091⟩,⟨⟨Z546,Z4110,Z546,Z546⟩,(R (R Z1469 u31 31) u61 61),Z2304,Z3517⟩,⟨Z694,(R u98 Z1731 98),Z2468,Z3756⟩,⟨(R u115 Z962 115),(R u34 Z1922 34),(R u86 Z2789 86),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3941,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u86 Z1051 86),(R Z2006 u71 71),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R Z400 u71 71),Z4055,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u18 Z1297 18),(R u98 Z2152 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z603,Z4136,Z603,Z603⟩,Z1512,Z2337,Z3595⟩,⟨(R u15 Z780 15),(R u34 Z1812 34),(R u115 Z2624 115),Z3813⟩⟩,⟨⟨⟨Z174,Z3960,Z174,Z174⟩,(R u86 (R u82 Z1114 82) 86),Z2029,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4075,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1375,Z2227,Z3339⟩,⟨⟨(R u15 Z620 15),Z4164,(R u15 Z620 15),(R u15 Z620 15)⟩,Z1617,Z2365,Z3639⟩,⟨Z797,Z1866,(R u115 Z2679 115),Z3856⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4019,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1187,Z2055,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z516,Z4096,Z516,Z516⟩,Z1418,Z2267,Z3464⟩,⟨Z654,(R u98 (R u65 Z1689 65) 98),(R (R Z2430 u79 79) u107 107),Z3703⟩,⟨(R u18 (R u1 Z833 1) 18),Z1899,(R Z2751 u125 125),Z3901⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4037,(R u86 Z293 86),(R u86 Z293 86)⟩,(R u86 Z1224 86),Z2109,Z3117⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R Z4114 u107 107),(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,Z1478,Z2313,Z3536⟩,⟨Z702,(R u98 Z1739 98),Z2479,Z3762⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),(R u86 Z2799 86),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3946,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u86 Z1058 86),(R Z2010 u71 71),(R Z2907 u128 128)⟩,⟨⟨(R Z404 u71 71),Z4061,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u18 Z1305 18),(R u98 Z2160 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z607,Z4140,Z607,Z607⟩,(R Z1526 u22 22),Z2343,Z3613⟩,⟨(R u15 Z784 15),(R u98 Z1828 98),(R u115 Z2633 115),Z3826⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z3987,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u86 (R u82 Z1121 82) 86),Z2040,Z2965⟩,⟨⟨(R u65 Z447 65),Z4079,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1392 u95 95) u123 123),Z2232,Z3424⟩,⟨Z626,(R (R Z1631 u31 31) u64 64),Z2370,Z3651⟩,⟨Z817,Z1875,Z2700,Z3868⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4023 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1192,Z2060,(R u59 (R Z3042 u51 51) 59)⟩,⟨⟨Z521,Z4100,Z521,Z521⟩,Z1439,Z2276,Z3489⟩,⟨(R Z666 u79 79),(R u34 Z1714 34),(R (R Z2458 u47 47) u64 64),Z3726⟩,⟨(R u18 Z891 18),Z1904,Z2756,Z3906⟩⟩,⟨⟨⟨(R u15 (R u7 Z309 7) 15),Z4041,(R u15 (R u7 Z309 7) 15),(R u15 (R u7 Z309 7) 15)⟩,Z1236,(R u34 Z2119 34),(R Z3121 u123 123)⟩,⟨⟨Z588,(R Z4120 u107 107),Z588,Z588⟩,(R Z1494 u95 95),(R Z2323 u125 125),Z3543⟩,⟨Z715,Z1764,(R Z2486 u128 128),Z3767⟩,⟨(R u18 Z982 18),(R u98 Z1944 98),(R u127 Z2840 127),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z3950 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1065,Z2016,(R u59 Z2914 59)⟩,⟨⟨(R u1 Z411 1),Z4065,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u59 Z1345 59),(R u59 Z2173 59),Z3321⟩,⟨⟨Z612,Z4149,Z612,Z612⟩,(R u86 Z1534 86),Z2356,Z3617⟩,⟨Z789,(R u98 Z1838 98),(R (R u115 Z2644 115) u123 123),Z3831⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3999,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1151 u31 31) u55 55),Z2044,Z2997⟩,⟨⟨Z472,Z4083,Z472,Z472⟩,Z1399,Z2240,Z3445⟩,⟨(R u15 Z632 15),(R (R Z1655 u95 95) u128 128),Z2376,Z3668⟩,⟨Z821,Z1882,(R (R Z2724 u55 55) u61 61),Z3877⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u22 22),Z4029,(R (R Z270 u2 2) u22 22),(R (R Z270 u2 2) u22 22)⟩,(R u86 Z1210 86),Z2068,(R u59 Z3075 59)⟩,⟨⟨(R u15 Z530 15),Z4104,(R u15 Z530 15),(R u15 Z530 15)⟩,(R (R Z1446 u84 84) u90 90),(R (R Z2299 u47 47) u61 61),Z3496⟩,⟨Z671,(R u34 Z1720 34),Z2462,Z3738⟩,⟨Z934,(R u34 Z1911 34),Z2782,Z3910⟩⟩,⟨⟨⟨(R u15 (R u7 Z317 7) 15),Z4047,(R u15 (R u7 Z317 7) 15),(R u15 (R u7 Z317 7) 15)⟩,Z1273,(R u34 Z2131 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z593,Z4124,Z593,Z593⟩,(R (R Z1499 u95 95) u125 125),(R Z2327 u125 125),Z3572⟩,⟨Z721,(R u115 Z1782 115),(R u115 Z2525 115),Z3794⟩,⟨Z1023,Z1955,(R u127 Z2847 127),Z3930⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
