import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2401217 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 548899) (lf 155655) (lf 155655)) (lf 6715398561535624495238) (lf 1712209) (lf 1056893)) (node (node (lf 113810124972175) (lf 16643981379) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849709) (lf 68725987057749) (lf 3211577)) (node (lf 12282159239) (lf 8120639529) (lf 62129454243881) (lf 3309929)) (node (lf 10805829775) (lf 680003) (lf 1990771) (lf 9664503824))) (node (node (node (lf 11208302727) (lf 16643981347) (lf 11208302727) (lf 11208302727)) (lf 15637815465) (lf 132505178595473) (lf 3449251)) (node (node (lf 97317584773263) (lf 133055537627226) (lf 97317584773263) (lf 97317584773263)) (lf 63225878437907) (lf 53332690034767) (lf 3227973)) (node (lf 50029859676187) (lf 1414162721943142426) (lf 58830516477995) (lf 3457393)) (node (lf 2214830097) (lf 7047094345) (lf 133605831098546) (lf 119856968712216))) (node (node (node (lf 5033517067) (lf 16912859260) (lf 5033517067) (lf 5033517067)) (lf 1417261) (lf 7852433491) (lf 3522845)) (node (node (lf 14161191059) (lf 128658296356966) (lf 14161191059) (lf 14161191059)) (lf 7852204085) (lf 15101304993) (lf 3162451)) (node (lf 102814874558603) (lf 68723570860061) (lf 68727060930605) (lf 3424633)) (node (lf 123705863905425) (lf 120410416439435) (lf 139104933028021) (lf 113260167282716))) (node (node (node (lf 10537279629) (lf 123157785346106) (lf 10537279629) (lf 10537279629)) (lf 11879702699) (lf 12765570287955625001034) (lf 3326247)) (node (lf 17044108140551) (lf 1396146674501828630) (lf 1892455) (lf 3473761)) (node (lf 103914386186389) (lf 1532079) (lf 62129722695761) (lf 3441023)) (node (lf 1482915) (lf 44535523139655) (lf 14020102025498824900668) (lf 113260301500446)))) (node (node (node (node (lf 1335431) (lf 14630469667) (lf 1335431) (lf 1335431)) (lf 3288670247) (lf 62128917192783) (lf 8657969249)) (node (node (lf 113810124955783) (lf 13825253454) (lf 113810124955783) (lf 113810124955783)) (lf 132503030833297) (lf 12839492372788973043740) (lf 3522875)) (node (lf 10330428900450345598996) (lf 136901614297269) (lf 66528037642281) (lf 3441003)) (node (lf 18144022470681) (lf 1630279) (lf 63228563054643) (lf 133050571571216))) (node (node (node (lf 13355835527) (lf 12215238710) (lf 13355835527) (lf 13355835527)) (lf 58827831877675) (lf 132506252353681) (lf 3383707)) (node (node (lf 7674638256168252850316) (lf 126458870415456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133603213615283) (lf 6376087631) (lf 3342663)) (node (lf 32437673615371) (lf 12550824107) (lf 1630361895557480490) (lf 3359091)) (node (lf 53328528744465) (lf 58829979639883) (lf 66528306159669) (lf 128653061865496))) (node (node (node (lf 10403045515) (lf 119858981978166) (lf 10403045515) (lf 10403045515)) (lf 7315234859) (lf 1728663) (lf 3473695)) (node (node (lf 12013756563) (lf 138553901154406) (lf 12013756563) (lf 12013756563)) (lf 12416622771) (lf 63229100089443) (lf 3359067)) (node (lf 120407194820747) (lf 8389107757) (lf 139104396091627) (lf 3539321)) (node (lf 319523) (lf 1712331) (lf 66528306077753) (lf 126454307012636))) (node (node (node (lf 17043571204107) (lf 131953878499386) (lf 17043571204107) (lf 17043571204107)) (lf 11879702671) (lf 120410684874907) (lf 3326251)) (node (lf 10256632912558071889926) (lf 12282388631) (lf 1612345848116068390) (lf 3162467)) (node (lf 8117414157133615939732) (lf 1433759) (lf 13577380161132188991568) (lf 83572547584016)) (node (lf 98967590600866) (lf 43435743043599) (lf 139104664527037) (lf 126454441230366)))) (node (node (node (node (lf 89070240874630) (lf 15435874339) (lf 89070240874630) (lf 89070240874630)) (lf 3288670217) (lf 53331750363153) (lf 3187075)) (node (node (lf 1187857) (lf 133054732320846) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 16980353243) (lf 3408193)) (node (lf 10805780631) (lf 33539064487979) (lf 136905372803303) (lf 3178861)) (node (lf 18144022437905) (lf 12027736542807803314182) (lf 1666395090623021106) (lf 86871619387416))) (node (node (node (lf 92919001391241) (lf 14631157850) (lf 92919001391241) (lf 92919001391241)) (lf 129204361732267) (lf 12470404363979179180050) (lf 3457297)) (node (node (lf 1812111379) (lf 136354475212896) (lf 1812111379) (lf 1812111379)) (lf 133603213598867) (lf 70925010313297) (lf 3293515)) (node (lf 50031738707979) (lf 1548349) (lf 129758144512202) (lf 3539315)) (node (lf 88521357631633) (lf 12175328519691862294538) (lf 68727597867061) (lf 138548666662936))) (node (node (node (lf 13624369291) (lf 128655075131446) (lf 13624369291) (lf 13624369291)) (lf 11879686315) (lf 2039961) (lf 3195173)) (node (node (lf 46732801122323) (lf 138554169589866) (lf 46732801122323) (lf 46732801122323)) (lf 12416622741) (lf 133606435250403) (lf 3490139)) (node (lf 6862900449933387776138) (lf 139100906021045) (lf 139104127639725) (lf 3391869)) (node (lf 1368227) (lf 1810641) (lf 1693423836756508728) (lf 136349911810076))) (node (node (node (lf 43432789794823) (lf 13825065027) (lf 43432789794823) (lf 43432789794823)) (lf 1450033) (lf 120960977551514) (lf 3309875)) (node (lf 100615985504407) (lf 3825655861) (lf 127558852821190) (lf 3408231)) (node (lf 1302559) (lf 3825606689) (lf 132507057660081) (lf 10939924496)) (node (lf 10846928731713944436742) (lf 12322848423588720590862) (lf 139104060407996) (lf 136350046027806)))) (node (node (node (node (lf 2617368583) (lf 16107044899) (lf 2617368583) (lf 2617368583)) (lf 11342766217) (lf 16174948559) (lf 3285391)) (node (node (lf 79724190736521) (lf 14630559834) (lf 79724190736521) (lf 79724190736521)) (lf 63225878454323) (lf 15101304989) (lf 3522881)) (node (lf 12416393365) (lf 11584825526706189451290) (lf 131957033582760) (lf 3285391)) (node (lf 53328528793617) (lf 15503777927) (lf 134156727894226) (lf 100065759117336))) (node (node (node (lf 2885804043) (lf 15704899690) (lf 2885804043) (lf 2885804043)) (lf 129205167022219) (lf 16309182611) (lf 3490073)) (node (node (lf 5570256915) (lf 16107044965) (lf 5570256915) (lf 5570256915)) (lf 3825639475) (lf 106390194929471084095471648) (lf 3490127)) (node (lf 87421711769739) (lf 8389107771) (lf 1941613) (lf 3342709)) (node (lf 123705863954577) (lf 15772377291) (lf 112434676557187076642734132) (lf 11678220316))) (node (node (node (lf 86321394720907) (lf 138550679928886) (lf 86321394720907) (lf 86321394720907)) (lf 15906250925) (lf 51133398278219) (lf 3326245)) (node (node (lf 99516339658901) (lf 136355683172466) (lf 99516339658901) (lf 99516339658901)) (lf 31339772796967) (lf 827491) (lf 3318163)) (node (lf 1286173) (lf 139100905906333) (lf 16175177901) (lf 3539325)) (node (lf 368681) (lf 1810573) (lf 136905574121656) (lf 11678236702))) (node (node (node (lf 113809185431691) (lf 15435874371) (lf 113809185431691) (lf 113809185431691)) (lf 7583703081) (lf 68725987057755) (lf 3408183)) (node (lf 10671546515) (lf 66524279136297) (lf 127008761233574) (lf 3539303)) (node (lf 10551960966121102983182) (lf 1441222253261226016) (lf 1085497268139327664) (lf 9664225296)) (node (lf 127004935774343) (lf 936862535504150670) (lf 25636634718) (lf 12214255651))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335363) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486285992611741450374) (lf 53331750412361) (lf 8658034801)) (node (node (lf 113811198713999) (lf 16912449603) (lf 113811198713999) (lf 113811198713999)) (lf 97318524493969) (lf 53332555767837) (lf 3359035)) (node (lf 1253401) (lf 8120639513) (lf 66527500755017) (lf 3342697)) (node (lf 10671546511) (lf 811075) (lf 64329148555347) (lf 126453501706256))) (node (node (node (lf 13355786375) (lf 16644333688) (lf 13355786375) (lf 13355786375)) (lf 15637881001) (lf 16175079633) (lf 3482023)) (node (node (lf 6493974569610265067656) (lf 136354072559706) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 92484965266054652776169490) (lf 6510338139) (lf 3293509)) (node (lf 50031738724379) (lf 12685107371) (lf 1630362445917470794) (lf 3482023)) (node (lf 53328528777233) (lf 5436416009) (lf 2007157) (lf 123155503644696))) (node (node (node (lf 9597722763) (lf 102266795671606) (lf 9597722763) (lf 9597722763)) (lf 3288703019) (lf 7852499029) (lf 3359007)) (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 4094074901) (lf 15101206689) (lf 3277139)) (node (lf 120407060603019) (lf 4094074909) (lf 13429734148749317144620) (lf 3449251)) (node (lf 1008894837821505688) (lf 129206509461643) (lf 136355885498548) (lf 119857237147676))) (node (node (node (lf 11611021453) (lf 12483076154) (lf 11611021453) (lf 11611021453)) (lf 97318524510351) (lf 12765570287955625000986) (lf 3162411)) (node (lf 30238650343447) (lf 1396146674501730326) (lf 57731273482311) (lf 3490145)) (node (lf 103914386186381) (lf 1532063) (lf 62129722695729) (lf 3473791)) (node (lf 1417385) (lf 44535523139599) (lf 14020102025498824769596) (lf 119857371365406)))) (node (node (node (node (lf 1204363) (lf 14631067738) (lf 1204363) (lf 1204363)) (lf 3825541159) (lf 53331750412305) (lf 1056881)) (node (node (lf 113811198697607) (lf 126457662455886) (lf 113811198697607) (lf 113811198697607)) (lf 132503030800529) (lf 15101305051) (lf 3277117)) (node (lf 10330428900450345598984) (lf 1116994424628740264) (lf 108807456308923179341512744) (lf 3457387)) (node (lf 18144022470673) (lf 56630151028807) (lf 1666395641519816786) (lf 136349106503696))) (node (node (node (lf 11208417415) (lf 12483674170) (lf 11208417415) (lf 11208417415)) (lf 58827831861259) (lf 1728595) (lf 3178765)) (node (node (lf 7674638256168252850312) (lf 128657893703776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133602810945683) (lf 6376087583) (lf 3375433)) (node (lf 50029859659787) (lf 12550824091) (lf 130307900334283) (lf 3391859)) (node (lf 6509830169) (lf 50033081278475) (lf 68727329415253) (lf 131951596797976))) (node (node (node (lf 11476787339) (lf 123157516910646) (lf 11476787339) (lf 11476787339)) (lf 4094042157) (lf 14094483606) (lf 3490079)) (node (node (lf 14161240211) (lf 131957099724906) (lf 14161240211) (lf 14161240211)) (lf 12685058227) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 120409073901723) (lf 8389107741) (lf 16175177963) (lf 3187075)) (node (lf 352291) (lf 1810635) (lf 1693423836756607080) (lf 128653330300956))) (node (node (node (lf 17043571204103) (lf 133053390143546) (lf 17043571204103) (lf 17043571204103)) (lf 11745452199) (lf 120960977617098) (lf 3211569)) (node (lf 87421443301523) (lf 12282290327) (lf 1612345298024710182) (lf 3309923)) (node (lf 8117414157133615939724) (lf 102266796621982) (lf 13577380161132188991536) (lf 85771570872336)) (node (lf 1368103) (lf 12322848423588720623686) (lf 139104597410012) (lf 128653464518686)))) (node (node (node (node (lf 1105927) (lf 15436374118) (lf 1105927) (lf 1105927)) (lf 7046832169) (lf 62128917192721) (lf 3195139)) (node (node (lf 26940249612303) (lf 136353267253326) (lf 26940249612303) (lf 26940249612303)) (lf 32439284441139) (lf 14832853149) (lf 3440961)) (node (lf 10268893321) (lf 33539064487963) (lf 132506789404841) (lf 3244397)) (node (lf 2214846489) (lf 15503843527) (lf 134706483716307) (lf 10200834072))) (node (node (node (lf 92369178402950) (lf 15033811040) (lf 92369178402950) (lf 92369178402950)) (lf 129204227498123) (lf 12470512450370236071954) (lf 3211543)) (node (node (lf 3422740499) (lf 138553498501216) (lf 3422740499) (lf 3422740499)) (lf 6863008549520194945170) (lf 53332555735073) (lf 3342667)) (node (lf 85232590831888008332066826) (lf 4094124085) (lf 129758144512170) (lf 3228021)) (node (lf 123705863954589) (lf 14698537163) (lf 66528305913909) (lf 86871887822876))) (node (node (node (lf 13624500363) (lf 131953610063926) (lf 13624500363) (lf 13624500363)) (lf 12684992683) (lf 16711950489) (lf 3227941)) (node (node (lf 29139004497941) (lf 133057014022256) (lf 29139004497941) (lf 29139004497941)) (lf 16443187381) (lf 128658297348258) (lf 3244381)) (node (lf 8043618172539944263826) (lf 139100906021037) (lf 15906726061) (lf 3416479)) (node (lf 1400995) (lf 1941713) (lf 13872528070710125199416) (lf 138548935098396))) (node (node (node (lf 9961593089371192508422) (lf 14630469699) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 3288702993) (lf 120410617757850) (lf 3326259)) (node (lf 10671562903) (lf 3825655849) (lf 127558852821158) (lf 3424615)) (node (lf 18144022454295) (lf 1441222253529727024) (lf 132506789224625) (lf 11678122000)) (node (lf 10847144904496058220550) (lf 12322848423038629232654) (lf 1139544861982818492) (lf 138549069316126)))) (node (node (node (node (lf 4764852231) (lf 16107462768) (lf 4764852231) (lf 4764852231)) (lf 15637749927) (lf 14027448465) (lf 3293443)) (node (node (lf 114908697059469) (lf 126458467762266) (lf 114908697059469) (lf 114908697059469)) (lf 32439284424723) (lf 139103322218653) (lf 3547567)) (node (lf 6789122479188201341064) (lf 1414163272303001642) (lf 136355080093864) (lf 3375473)) (node (lf 6509830175) (lf 126457663250566) (lf 134156727894194) (lf 102264782405656))) (node (node (node (lf 5033287691) (lf 16107552880) (lf 5033287691) (lf 5033287691)) (lf 6862972516324592599178) (lf 133605361344659) (lf 3244315)) (node (node (lf 5570453523) (lf 16241279077) (lf 5570453523) (lf 5570453523)) (lf 4094074931) (lf 12987084341976450596896) (lf 3539279)) (node (lf 120407194837147) (lf 33539064504349) (lf 68727060930667) (lf 3252619)) (node (lf 88521223381137) (lf 14698504331) (lf 139104933028083) (lf 100066027552796))) (node (node (node (lf 95117487743115) (lf 12482797626) (lf 95117487743115) (lf 95117487743115)) (lf 12684992653) (lf 51133398278171) (lf 3162407)) (node (node (lf 98966248267922) (lf 138554706460786) (lf 98966248267922) (lf 98966248267922)) (lf 31339772796951) (lf 860261) (lf 3375457)) (node (lf 85837127663781805736280084) (lf 851282596235411612) (lf 16980484269) (lf 3359103)) (node (lf 10773348927599370633250) (lf 1941645) (lf 2072701) (lf 100066161770526))) (node (node (node (lf 87420906365063) (lf 15704342595) (lf 87420906365063) (lf 87420906365063)) (lf 7583703057) (lf 53332555816989) (lf 3424567)) (node (lf 12282159251) (lf 66524279136281) (lf 1908841) (lf 3178857)) (node (lf 10551960966121102950414) (lf 11806492700915523780640) (lf 132506990543024) (lf 113259361976336)) (node (lf 127005875364007) (lf 114363102478478) (lf 8658067577) (lf 12215148598))))) (node (node (node (node (node (lf 1138823) (lf 13825064995) (lf 1138823) (lf 1138823)) (lf 8486322021408760414342) (lf 62127843434569) (lf 8658034785)) (node (node (lf 113810124955787) (lf 119860592590926) (lf 113810124955787) (lf 113810124955787)) (lf 132503030849705) (lf 68725987057693) (lf 3391803)) (node (lf 31337759301653) (lf 66524279021593) (lf 66527500754985) (lf 3359083)) (node (lf 720663361889681550) (lf 598083) (lf 64329148555315) (lf 128652524994576))) (node (node (node (lf 10134610055) (lf 16912449571) (lf 10134610055) (lf 10134610055)) (lf 15637749897) (lf 15101206673) (lf 3514795)) (node (node (lf 7674566190327676371080) (lf 138553095848026) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 92487031319405306755432466) (lf 6510338127) (lf 3342661)) (node (lf 32437673615379) (lf 103916399648939) (lf 1630362445917470762) (lf 3506545)) (node (lf 6509830173) (lf 12101532530700077023240) (lf 68727597867123) (lf 10201374744))) (node (node (node (lf 10403029131) (lf 12214362166) (lf 10403029131) (lf 10403029131)) (lf 4094009387) (lf 6241820693) (lf 3408159)) (node (node (lf 12013723795) (lf 133056342933606) (lf 12013723795) (lf 12013723795)) (lf 7852236853) (lf 123709823778976) (lf 3293523)) (node (lf 120409073885339) (lf 8389107765) (lf 13429788191944845590572) (lf 3473785)) (node (lf 1008894837821472912) (lf 129207314768011) (lf 138555110105268) (lf 123155772080156))) (node (node (node (lf 11611119757) (lf 126456320278586) (lf 11611119757) (lf 11611119757)) (lf 11879702695) (lf 12765570287955624935450) (lf 3244331)) (node (lf 30238650327059) (lf 1396146124410372118) (lf 1612345848116297798) (lf 3514795)) (node (lf 6936696433977169445004) (lf 1499311) (lf 62129722499121) (lf 3506559)) (node (lf 1482921) (lf 44535523106831) (lf 14020102025498287898684) (lf 123155906297886)))) (node (node (node (node (lf 1335435) (lf 15033172003) (lf 1335435) (lf 1335435)) (lf 7046766631) (lf 62127843434513) (lf 1056865)) (node (node (lf 113811198828687) (lf 128656685744206) (lf 113811198828687) (lf 113811198828687)) (lf 797232803100295312) (lf 139103322218715) (lf 3350935)) (node (lf 84122774184073) (lf 1116994424494424216) (lf 108807751456828358694338600) (lf 3506539)) (node (lf 2214846493) (lf 56630151012359) (lf 1666395641519816754) (lf 138548129792016))) (node (node (node (lf 13356032135) (lf 1425475) (lf 13356032135) (lf 13356032135)) (lf 10994520700901422022666) (lf 63228026200147) (lf 3211535)) (node (node (lf 7674638256168252833928) (lf 131956428636256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133603213631667) (lf 6375989279) (lf 3195211)) (node (lf 50031738740763) (lf 12550758555) (lf 130307900137643) (lf 3424627)) (node (lf 6509830161) (lf 58829174300683) (lf 68727329415221) (lf 133051108442136))) (node (node (node (lf 13624270987) (lf 12214640694) (lf 13624270987) (lf 13624270987)) (lf 7315267629) (lf 2040033) (lf 3522847)) (node (node (lf 14161436819) (lf 133056611369066) (lf 14161436819) (lf 14161436819)) (lf 16443154611) (lf 106994141352965631956762658) (lf 3440987)) (node (lf 120409073868947) (lf 95509714816837451367415836) (lf 132507057873069) (lf 3219847)) (node (lf 417827) (lf 1941707) (lf 13872528070710125199416) (lf 131951865233436))) (node (node (node (lf 43432789811215) (lf 136351925076026) (lf 43432789811215) (lf 43432789811215)) (lf 11745452175) (lf 990912328639266970) (lf 3162419)) (node (lf 10268893331) (lf 828762948696850582) (lf 128108608643271) (lf 3342691)) (node (lf 8117414155484147122316) (lf 4094107697) (lf 13577380161132188794928) (lf 86871082516496)) (node (lf 56628540153895) (lf 100948774286038799349235726) (lf 139104597409980) (lf 131951999451166)))) (node (node (node (node (lf 1006706695) (lf 15704342563) (lf 1006706695) (lf 1006706695)) (lf 7046897705) (lf 12396716465226540187664) (lf 3227907)) (node (node (lf 44533509398537) (lf 138552290541646) (lf 44533509398537) (lf 44533509398537)) (lf 63225610018867) (lf 139103053766813) (lf 3473729)) (node (lf 12416393367) (lf 33539064422427) (lf 136904835915945) (lf 3309933)) (node (lf 53328528793625) (lf 13893165191) (lf 134706483585203) (lf 10939990040))) (node (node (node (lf 1138699) (lf 1425509) (lf 1138699) (lf 1138699)) (lf 129205167055019) (lf 16309248211) (lf 3375385)) (node (node (lf 5570224147) (lf 15435874405) (lf 5570224147) (lf 5570224147)) (lf 8929061901273685835922) (lf 12987084341976450695248) (lf 3359055)) (node (lf 85232590957988797898440714) (lf 4094124077) (lf 129758144315562) (lf 3277173)) (node (lf 88521357598865) (lf 15772278987) (lf 112434528969722038816768052) (lf 10469269532))) (node (node (node (lf 7453250302387237781643) (lf 133053121708086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218155) (lf 16644833432) (lf 3260709)) (node (node (lf 46731190542357) (lf 136355548954736) (lf 46731190542357) (lf 46731190542357)) (lf 16443220149) (lf 133056343859362) (lf 3277149)) (node (lf 8043618172539944263818) (lf 139100906021021) (lf 16980517101) (lf 3441021)) (node (lf 1466531) (lf 1712269) (lf 16712114409) (lf 10603487262))) (node (node (node (lf 87420906365067) (lf 15033172035) (lf 87420906365067) (lf 87420906365067)) (lf 7583703085) (lf 1810525) (lf 3391797)) (node (lf 10268893319) (lf 3825655833) (lf 1044962122311188646) (lf 3457383)) (node (lf 17044242358287) (lf 1441222253529727008) (lf 132506990739664) (lf 100065222246416)) (node (lf 127005338443943) (lf 113813078204559) (lf 1139544861982818492) (lf 1425443)))) (node (node (node (node (lf 2617434119) (lf 16241279011) (lf 2617434119) (lf 2617434119)) (lf 12416589993) (lf 132506252353743) (lf 3326211)) (node (node (lf 97316511015049) (lf 128657491050586) (lf 97316511015049) (lf 97316511015049)) (lf 63225878470707) (lf 16980353181) (lf 3178821)) (node (lf 1269787) (lf 1414163272303001626) (lf 136355549880488) (lf 3408241)) (node (lf 2214830105) (lf 5436416071) (lf 134156727763122) (lf 10201096216))) (node (node (node (lf 2885902347) (lf 16241770610) (lf 2885902347) (lf 2885902347)) (lf 8633913990596238000266) (lf 133055538421906) (lf 3293467)) (node (node (lf 10403094675) (lf 16643981413) (lf 10403094675) (lf 10403094675)) (lf 7852171315) (lf 12987084341976316379168) (lf 3244369)) (node (lf 102814874558611) (lf 68723570860085) (lf 62129722712109) (lf 3375481)) (node (lf 123705863938201) (lf 15772246155) (lf 136905641320629) (lf 102265050841116))) (node (node (node (lf 9731940491) (lf 113262180548666) (lf 9731940491) (lf 9731940491)) (lf 15906349229) (lf 51133398212635) (lf 3211559)) (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 30239992635415) (lf 893029) (lf 3408225)) (node (lf 103914654638235) (lf 1135011022429913260) (lf 1135039063399415980) (lf 3383707)) (node (lf 1384611) (lf 1062970472298791052) (lf 68727329366109) (lf 102265185058846))) (node (node (node (lf 96216999387271) (lf 16107044931) (lf 96216999387271) (lf 96216999387271)) (lf 11216124826914660876304) (lf 68725718605909) (lf 3506487)) (node (lf 10671546503) (lf 3825639449) (lf 66528037642343) (lf 3211625)) (node (lf 88521357615247) (lf 581699) (lf 132506722107568) (lf 119856431841296)) (node (lf 127005338427527) (lf 114363102445710) (lf 8658067569) (lf 12482723875))))) (node (node (node (node (node (lf 1204359) (lf 13825761358) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 44535523123217) (lf 1056889)) (node (node (lf 113811198697611) (lf 123159127523406) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849681) (lf 12839366271999406669852) (lf 3506491)) (node (lf 31337759285257) (lf 94300641405253634983526424) (lf 66528037642313) (lf 3391851)) (node (lf 1318945) (lf 1459221260487163970) (lf 64329148424243) (lf 131951059927056))) (node (node (node (lf 11208351879) (lf 16912769148) (lf 11208351879) (lf 11208351879)) (lf 1400875) (lf 16174948497) (lf 3547567)) (node (node (lf 7674638247921714299016) (lf 15033213024) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133602945179827) (lf 6510338079) (lf 3211591)) (node (lf 50029859659795) (lf 103916399648923) (lf 1630362445917274154) (lf 3539313)) (node (lf 2214797329) (lf 1663051) (lf 66528306159701) (lf 126454038577176))) (node (node (node (lf 13624254603) (lf 113261912113206) (lf 13624254603) (lf 13624254603)) (lf 3020251149) (lf 1728711) (lf 3440927)) (node (node (lf 14161207443) (lf 136354877866086) (lf 14161207443) (lf 14161207443)) (lf 93091568025198314593337364) (lf 1859683) (lf 3342675)) (node (lf 120407194820755) (lf 4094009373) (lf 13429788193594314358828) (lf 3506553)) (node (lf 1335331) (lf 1053962173398212746) (lf 2039929) (lf 10469810204))) (node (node (node (lf 1171471) (lf 128655343566906) (lf 1171471) (lf 1171471)) (lf 97318524477583) (lf 12765570287405265141786) (lf 3309867)) (node (lf 30238650327047) (lf 12282388647) (lf 1612345848116297766) (lf 3539297)) (node (lf 8117288054694580748428) (lf 1499295) (lf 62129454063665) (lf 3539327)) (node (lf 1482925) (lf 52232104534087) (lf 139104664527069) (lf 10604027934)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (lf 3825606697) (lf 62128917192777) (lf 3162371)) (node (node (lf 6420178585566483398790) (lf 131955220676686) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1080961229026328744) (lf 123709890977949) (lf 3375425)) (node (lf 10268893333) (lf 1531963) (lf 108807751488355205353373736) (lf 3539307)) (node (lf 53328528793629) (lf 12027628456416746422278) (lf 1666395641519685682) (lf 85772107743256))) (node (node (node (lf 84122371432583) (lf 13825851470) (lf 84122371432583) (lf 84122371432583)) (lf 10994736873683535806474) (lf 63228026183699) (lf 3244303)) (node (node (lf 1204243) (lf 133055940280416) (lf 1204243) (lf 1204243)) (lf 133602945163411) (lf 1843297) (lf 3244363)) (node (lf 50031738707987) (lf 102816351084699) (lf 129207851638955) (lf 3506547)) (node (lf 88521357631641) (lf 12175328513094792527882) (lf 68727597867093) (lf 136349643374616))) (node (node (node (lf 11476885643) (lf 126456051843126) (lf 11476885643) (lf 11476885643)) (lf 7315365933) (lf 1843353) (lf 3178789)) (node (node (lf 7748434236364146507923) (lf 136355146301546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685090997) (lf 106994141370980030466244642) (lf 3473755)) (node (lf 120409073868939) (lf 103916399665309) (lf 16980484331) (lf 3375485)) (node (lf 811043) (lf 1663117) (lf 1693423836756607032) (lf 133051376877596))) (node (node (node (lf 43432789794827) (lf 138550948364346) (lf 43432789794827) (lf 43432789794827)) (lf 792729753094504590) (lf 120960977617050) (lf 3277107)) (node (lf 87421443301511) (lf 1515577) (lf 128108608413863) (lf 3359079)) (node (lf 8117414157133615890572) (lf 4094107681) (lf 13577380161131920359472) (lf 9663963152)) (node (lf 56628540137479) (lf 12322848423588720623630) (lf 139104597278908) (lf 133051511095326)))) (node (node (node (node (lf 1543626759) (lf 15704809578) (lf 1543626759) (lf 1543626759)) (lf 11879653543) (lf 15101206735) (lf 3260675)) (node (node (lf 82209907429036952849072140) (lf 123159932829786) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 32439150206995) (lf 16980386013) (lf 3506497)) (node (lf 10268876937) (lf 32439015923739) (lf 136905372803241) (lf 3342701)) (node (lf 2214846481) (lf 127007486173319) (lf 133605898215603) (lf 11678187544))) (node (node (node (lf 1812062219) (lf 15436464230) (lf 1812062219) (lf 1812062219)) (lf 129204361715851) (lf 14698569875) (lf 3424537)) (node (node (lf 3422773267) (lf 15704342629) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 12987084341976450695200) (lf 3457359)) (node (lf 87421711769747) (lf 4094124061) (lf 129207784521898) (lf 3309941)) (node (lf 123705863954585) (lf 13893197963) (lf 112434676543674628493180980) (lf 10940022812))) (node (node (node (lf 1206988891270258698) (lf 136351656640566) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 12685025453) (lf 1794139) (lf 3309861)) (node (node (lf 86321931657363) (lf 138554572243056) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 133056612294818) (lf 3342685)) (node (lf 8043618172539877081226) (lf 139100905971869) (lf 139104396091565) (lf 3506557)) (node (lf 1859747) (lf 1941725) (lf 16712114361) (lf 10940039198))) (node (node (node (lf 96216999387275) (lf 827459) (lf 96216999387275) (lf 96216999387275)) (lf 3288670225) (lf 53332555817045) (lf 3359031)) (node (lf 12282175639) (lf 8120639543) (lf 127558852591782) (lf 3506535)) (node (lf 10551960966121102983190) (lf 1441222253529661472) (lf 132506990739632) (lf 102264245534736)) (node (lf 127005875314855) (lf 114363102478534) (lf 1056863) (lf 1425571)))) (node (node (node (node (lf 4765048839) (lf 16241680498) (lf 4765048839) (lf 4765048839)) (lf 11879653513) (lf 123709085573265) (lf 3350935)) (node (node (lf 114908697059465) (lf 131956025983066) (lf 114908697059465) (lf 114908697059465)) (lf 63225610002451) (lf 1135030266232520860) (lf 3195205)) (node (lf 32437673631771) (lf 1414163272302936090) (lf 1925227) (lf 3441009)) (node (lf 53328528777241) (lf 7047028807) (lf 1099011914909499570) (lf 113259898847256))) (node (node (node (lf 5033385995) (lf 16644423800) (lf 5033385995) (lf 5033385995)) (lf 8633913991695749628042) (lf 6241820755) (lf 3375389)) (node (node (lf 12013707411) (lf 16912449637) (lf 12013707411) (lf 12013707411)) (lf 4094107701) (lf 15101305041) (lf 3260753)) (node (lf 120407060603027) (lf 68723570860077) (lf 68726792478765) (lf 3408249)) (node (lf 123705863938193) (lf 129207314800843) (lf 139104664576181) (lf 10469531676))) (node (node (node (lf 95118293082253) (lf 119859250413626) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486540) (lf 50033349713947) (lf 3309863)) (node (lf 17044108140563) (lf 1396146674501828646) (lf 958565) (lf 3440993)) (node (lf 86322065875085) (lf 1532087) (lf 1974385) (lf 3408255)) (node (lf 1417379) (lf 1695823) (lf 14020102025498824900700) (lf 10603749406))) (node (node (node (lf 113809185431687) (lf 16241279043) (lf 113809185431687) (lf 113809185431687)) (lf 97318524526737) (lf 68725718605853) (lf 3522871)) (node (lf 12282224791) (lf 8120639541) (lf 62129454243913) (lf 3260777)) (node (lf 10805829787) (lf 614467) (lf 1085497268139327664) (lf 123154966773776)) (node (lf 127005875298439) (lf 113813011087502) (lf 8658067553) (lf 12483584058))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfaa46fc27b0ee5 0x228c44984a10812 0xfaa250c8d51162 0x1392470c409094a) (w 0x139a471c37d0706 0x1bba472c1c9039e 0x1d7432148e78eba 0x5dc474c68f0c87)) (q (w 0x22a427e88b091d7 0x23be3ae868e91db 0x66c478c12d02ed 0x228c3f8886d0946) (w 0x23d6025808e91e7 0x20c47bc41b07f5 0x1a66313869891f3 0x192c1bc86250d2d))) (q (q (w 0x23f63a1874091f7 0x24062e688ff8d26 0x9ec1bc490386f2 0x241e0968860920b) (w 0x1b7a484c4d109e1 0x12ec3a0c7410e86 0x129c25d490b8b9e 0x13f42e5490d8336)) (q (w 0x226c0968864921f 0x244e32186da9223 0x2456314875b0bf1 0x1d6a48bc75d0e79) (w 0x17e436d89198eba 0x1cf248ec4bb1237 0x243c272891f91ce 0x1d74341492189fa)))) (q (q (q (w 0x1fb4209876c9247 0x1a8c36c8656924b 0x12ea493c38703b6 0x188c37a4929835a) (w 0x1cf2496c4eb1257 0x24be2fc89199232 0x11aa48bc9170ced 0x86c28e4931877e)) (q (w 0x24d621a846a9267 0x168249bc3c907f9 0x189c32649398192 0x194c39d87129277) (w 0x1d942fc45458a8a 0x17e431387668ecb 0xcdc3e6464d8c9a 0xdd419b87c2927b))) (q (q (w 0x104c0d484ba927f 0x250e09681789283 0x24dc1ff49458336 0x128c25387e2928f) (w 0x225c25587e49293 0x65c3bf49499292 0x1b6c25d494b8336 0x7541588010929b)) (q (w 0x254620f83fc929f 0xb7a336c74b0cd9 0xce41b9495385ee 0x255e16985c492ab) (w 0x5ea4acc4190735 0xaca4adc19501c6 0x9542f642c98592 0x248c347495d84a6))))) (q (q (q (q (w 0xce41ba831b12bf 0x15d24b0c5ff0336 0xf2426249638a92 0x1d4c36e496588e2) (w 0x1b9437149678ea2 0x12e44b5c69712d3 0x1ade39186b692db 0x1b9435c496f8ec6)) (q (w 0x1886310867a8d73 0x1a4233dc9130971 0x424b8c7510ea6 0x1b224b9c13f0286) (w 0x25de36d89758eba 0x1a124bcc6250d0d 0x25ee32286858ea6 0x21824bcc9790da1))) (q (q (w 0x1804459497d8c1a 0x2606306889692ff 0x25ce3ff897310bd 0x504405c80b0021) (w 0x4f64b98145027a 0x420a0c9750e9d 0x203c0084973904e 0x1ffe3ff80109307)) (q (w 0xfda4c2c61f0d49 0x1d842fc49878726 0x262e20b84c49313 0xecc238498d892e) (w 0xdda4c8c491131f 0x2c0a9499392d6 0x524008415382aa 0x1d7433b4155828e)))) (q (q (q (w 0x265647f85ce8cef 0xc724cbc6770d1d 0x188432349998522 0x1fee3fd80109337) (w 0x1d424cec7230ec5 0x1894325499f8ea6 0x212c17b88b08c4b 0x1a043a686508c97)) (q (w 0x1864337468183b6 0xe1a30cc655054a 0x209c0f449a18d3a 0x76c30f8658904f) (w 0x196611a85348c3f 0x12f22a2c54503b5 0x16ec2cd44bd92ce 0x269602780109347))) (q (q (w 0x1ad24d3c4d10a65 0x26a636d86b58eba 0x19224d5c7530d95 0x182445849ad8d6e) (w 0x15542bd49af8c06 0x183430388b09363 0x7d428984f69367 0xfdc026808e936b)) (q (w 0xf2c1fb49b787fa 0x26ee20b89b9898a 0x26f641784ad0fb1 0x1f4a4dfc3c108d5) (w 0x1d6a4e0c339066e 0x270e2fc837711de 0x271643283370f91 0x271e3e7833710d5)))))) (q (q (q (q (q (w 0x27263dc834b1081 0x272e3f884ab1145 0x224a4e6c4fd09d1 0x5ea4e7c7f1095a) (w 0x1a0418348fb91f6 0x1fdc0084307917a 0x201e40380108d03 0x1fbc4e8c4c90fd5)) (q (w 0x275626488aa93a7 0x275e4e984a7115e 0x203e40784a70fad 0x80a4ecc49302cd) (w 0x86c2be420383a2 0x146c2bb49db842e 0x1fa408f87c893bb 0x19340bd49df90ca))) (q (q (w 0x22b430288d493c3 0x188c39049af935e 0x22cc23f889693c7 0x97429a49e58f8a) (w 0x1d7438249e784a6 0x1cb24f5c73d13d3 0x1d7439449ed8e86 0xff24f7c68f0e53)) (q (w 0x23bc38249f1872a 0x78c0f3830a8e0b 0x178c4b8837491df 0x27d6394871a93e7) (w 0x27de39587530cf1 0x17424fcc39507fd 0x424fdc6290e7a 0x1cfa4fec0fd01f2)))) (q (q (q (w 0x27fe2e685df133e 0x28061ba895f0639 0x193c501c74b0c1d 0x173a502c1db0006) (w 0x16943f84a078b4e 0x1cae3a9872a9413 0x15ea505c7290e79 0xbdc4674a0d84e2)) (q (w 0x282650487f2941f 0x183e308860f0005 0x163a308c99f0e39 0x51c4c1471d8b4a) (w 0xbd417b87ae9423 0xdd44af831e9427 0x20a250ac5f70672 0x189c3444a1785ee))) (q (q (w 0x12141a085e28c4f 0x75c26a4a198bee 0x13c028853689ab 0x28761df83fe9437) (w 0x287e025804d0a6d 0x1742510c2f706f1 0x15242994a2389fa 0x188e3118694944b)) (q (w 0x289e25284a70fc1 0x289c44384ad0fc9 0x28a64a483bf144f 0x2802515c5a30bd5) (w 0x1c82500c5f7066e 0x15b41bc86238c46 0x28be19885ee945b 0x15242f54a318b46))))) (q (q (q (q (w 0x280614e8a009467 0x28d63c884a70f45 0x28de42584a70fb5 0x11aa51cc29d0b21) (w 0x203c0084a3b8922 0x162c29c8a2a901f 0x20cc25387d8947b 0x29060a6846e947f)) (q (w 0x290e45584a70fd5 0x17aa522c7230e15 0xc72523c5f105aa 0x1d4c3834a49853a) (w 0x1cb43a187088e0f 0xc6a396c58b0a46 0x14e42ba4a4b8c4e 0x293e138857c949b))) (q (q (w 0x1a74360c74b0d81 0x294e2d185ce94a3 0x1a0252ac5a51129 0x11ca52bc089011a) (w 0x17dc4824a59877e 0x296e46f883a920b 0x1792511c5f71445 0x10d42394a5d8a76)) (q (w 0x298629d856c94bf 0xffa531c7430de5 0x122c2384a658726 0x29a602483fa94cf) (w 0x112a535c48b08d5 0xfea015c02b005a 0xf2c2374a6d811a 0x15ec110851a94df)))) (q (q (q (w 0x95c1ad451b8aea 0x29ce1ca844a94e3 0x131253aca0b0b9d 0x282c2c74a778302) (w 0x237a53cc5a50b9e 0x111c2354a7b8102 0x29fe0c083fa94fb 0x148a540c3d108e1)) (q (w 0x29142934a3d947a 0x107c04083f89507 0x2a1e20e83f6950b 0x17923cac7950021) (w 0x1a72314c6290e9e 0x1a761c380031406 0x280e149829b1409 0x2a2644984a91145))) (q (q (w 0x211a0eec1dd0021 0x1e82545c8490952 0x15fa546c79f0952 0x189c18e4a8f84e2) (w 0x20a417a87969523 0x20bc25288329527 0x2a5e4c984b6952b 0x1c9254cc4130975)) (q (w 0xefc1fb4a9b8dca 0x2a7e24685ee953b 0x76a550c5ef1081 0xc8c2f646198c32) (w 0x2a961e685ea9547 0x2a9e0bb8913096d 0x297c235811d08ea 0x29bc2394aa9886a))))))) (q (q (q (q (q (q (w 0x2aae1a0831e94df 0x5e2556c7530c89 0xce40cb831d12f6 0x22b422688d492f7) (w 0x173a557c60d0c0e 0x1694558c5f91232 0x2ad648d84b69567 0x118455bc9ab0ebd)) (q (w 0xeac34e4ab98bf2 0x2aee26885988757 0x5ea55ec25d0bd5 0xdd255fc2e11336) (w 0xdd2560c6010696 0x16424cac607132a 0x1b22561c529062e 0x2b1623086c98c52))) (q (q (w 0xca563c53b0a45 0x14442be40338046 0x1b2e55686ca9593 0x2ab6096846511e2) (w 0x2b2e13884fb0af9 0x2b3618183790ba2 0x2b3e1d4812108c9 0x1b3a568c3d70ae9)) (q (w 0x14a4230870b0e46 0x244c25d46cf8752 0x1b420581790e17 0x2b4e08f81769227) (w 0x119256ac3930895 0x9c4db4ad788f2 0x1445344ad987fa 0x2b6e4bb84b694d3)))) (q (q (q (w 0xc0c2e84add88c6 0x153c2984adf8f2e 0x1b8a571c3b515c3 0xab42cd4a9b9536) (w 0x13fc207856895cb 0x2ba621a883095cf 0x1672575c18706e9 0x26a41f54aed8522)) (q (w 0x168c5764aef8976 0x20ec2a4884095db 0x5da578c6030bf6 0x10242b44af38e16) (w 0x7dc28984f295eb 0x2be620184ba95ef 0x2bee25d84091075 0x1ee257ec1950f2d))) (q (q (w 0x1934478416d82da 0x2c0636e84b695ff 0x2ad2581c75f0bf1 0xd543dc4b05890a) (w 0x11e423d8841160f 0x2a8623c8aa11613 0x2a82585c4791569 0x1d4c3af4aa188ea)) (q (w 0x2c362fc875f8ea2 0x1a941c34b0f8bbe 0x2c463a785e08d4b 0x1d92589c64d02ed) (w 0x1bd258ac6d10dca 0x13f427285f9133a 0x3dc3cb499d9076 0x139448f85d0962f))))) (q (q (q (q (w 0x2c6641b883b09fa 0x17e24b8c9710bc9 0x2c763918b1b8ec6 0x20aa4cec99d106d) (w 0xce43144b1f8672 0xd8c2fc882b0eb6 0x1d7c2f246298fb2 0x8e44a7475f8bf2)) (q (w 0x4b419c8a909643 0xd9c2fc87d90ece 0xacc005823a9523 0x2c9631387669647) (w 0x2b02593c5f90642 0x2cae3738b298d32 0x1d9c33fc69b0cfd 0x1ee2596c5f905c2))) (q (q (w 0x6ac55a4b2f8682 0xfec01483f69663 0xe5401283fe9667 0xd8c58f4b3594e6) (w 0xd0418e4b1f8fb2 0x15a454d84b4966f 0xcbe197823a9673 0x5b259dc5a3161d)) (q (w 0x1f6406480bf031e 0x1dcc03c80810022 0x12d42f284130662 0x1d6c3ae86db0e9e) (w 0x17f43fb85f9156a 0x2043ec416d9076 0x5b41fd4b3d8ee6 0x1b6c25a416d966a)))) (q (q (q (w 0x2cfe2fc875b0eba 0x20bc204883b0bfa 0x128c41d816d1683 0x2cec2ce416d88f2) (w 0xf5c1e6853902da 0x20ec2fe83db07a6 0x210423c84a30a96 0x2c8411d416d8a9e)) (q (w 0x29ec3ec4b3b8096 0x1d8c2b585f90956 0x1bd43ae87230e36 0x20fc27e84e50dde) (w 0x2cec29b84c7089a 0x1bbe41b883b0fee 0x131c2268921107d 0x1bbc2ce85a10b46))) (q (q (w 0xfdc1fd8b330712 0x210441b883b0bfa 0x1cf450b85d08ddf 0x1bd62fc875b0eba) (w 0x2a44415476389fa 0x113441f8763055a 0x20dc41d85fd0522 0x1bbc41784a91082)) (q (w 0xf4c2a9816d1066 0x14e41e6854f0a96 0x29ee497890e8ec7 0x16742d1844d107e) (w 0x1bbc41784a90ec6 0x154c1e983cd0a72 0x152c41b883b0bfa 0x5b4419854f1082)))))) (q (q (q (q (q (w 0xcbe027832e82db 0x20c2377ca6309c9 0xf5c1e6816d08d6 0x7dc5908b2282db) (w 0x145427884f3005a 0x14dc16681e90b8a 0x5b426885990b42 0x1fdc1e6854f0aa6)) (q (w 0x104c0cc84b882db 0x1d743b987d90db6 0x443ad8079010a 0xfec59984390bf2) (w 0x2d0441d86090fee 0x1f623b1c83b02da 0x11e43b14a918336 0x128c2a783d31082))) (q (q (w 0x1c8658e87208ec7 0x1d8c4194b1d8ad2 0x6643ec47638a96 0xf343b14b238ee6) (w 0x11343b1c16d15d2 0x2d0622383f695d3 0x17e43ad830313f5 0x1e5a4fdc44f0f2e)) (q (w 0x174446f83030382 0x2d0e38d873d0ad6 0x2d0441784a913f5 0x20ec27e84351062) (w 0x5b41e683d3106e 0x2ba441f8af10ec6 0x1b6439b47638a96 0x27ee1c385b70d46)))) (q (q (q (w 0x2ba62e585d10582 0x182438d873d15ce 0x13f42724af189fa 0x16f42a981e8968b) (w 0x2d262268832968f 0x2d2e28a81f709e5 0x2d362de82a70b35 0x104c0c380ad0ee5)) (q (w 0x1d4c36e84b5096e 0x128c23c85df0ea2 0x10ec4d284708ea3 0x86410b87511062) (w 0xf6c279853703f2 0x14541e683d707a6 0x168c2dd8b471082 0x13440b685390fee))) (q (q (w 0x111c27842198ec6 0x20bc2048b3909f6 0x14e41e683d3130e 0x11e40b6876309a2) (w 0x11c23a8c83b0946 0xf5c2a98537065e 0x166c41884d1079a 0x1d8c26882190ea2)) (q (w 0x1fdc2a788411076 0x1a841c342199692 0x154e2048b3e865f 0x1a862b486110bbd) (w 0x13e23a8c39709f1 0x5b2499c4f11266 0x134410c8933088e 0x20ea0b6c54b0ec6))))) (q (q (q (q (w 0x153c42085fd0a96 0x4b458f416d82da 0x1d8e2dd85ea8433 0x21044d2c479167d) (w 0xfec20083d10ec6 0xed429a84a30096 0x8ec0f18202968f 0x16742eb835f05da)) (q (w 0x1e5a101c2af01f6 0x2d460ca8b4f88a2 0xfec3b980810fb2 0x1b6c25a84010826) (w 0x2ad42fc875b0eba 0x2d4e251883b08f2 0x16ec551895d0475 0x1fdc5a38b531082))) (q (q (w 0x1f624aec3b50a6a 0x27f40768aa395fa 0x1dca4fec7f70022 0x5b44ae4afd835a) (w 0x102425189a492bb 0x2ad24d2c83b105e 0x11d424e87b9033e 0x26944208b478ec6)) (q (w 0x128c4ae84510f2e 0x38c3cb495d82da 0x63c22888291552 0x443ec8a3f0406) (w 0x2cd4534853502aa 0x20aa0aac4af0fee 0x14d4113832d1556 0x12d437186e50d0e)))) (q (q (q (w 0x5544178a950812 0xf4424887b91082 0x47423584750926 0x25744188a6f0772) (w 0x2d2441d816d095e 0x20ac096832082ab 0x20cc24b87628407 0x25762fe86091082)) (q (w 0x20c44d2c3b914d5 0x13140df877294d7 0x1192554c401081a 0x25740aa4aab825a) (w 0x23d20aac83b02da 0xe244a383f70836 0x1d843a186f309ca 0x115247acb350bf2))) (q (q (w 0x13941c4844b01e6 0x17e43b087430de6 0x14c4263853511ea 0x115247ac16d076a) (w 0x23d25a9c44b01ee 0x13f430188f58946 0x17125aac833107e 0x32411d859d03ce)) (q (w 0x29bc0278011029a 0x2cd429a8b551062 0x176c0b687f7076a 0x1a8e351838696ab) (w 0x195c27286d90716 0x83c2cc81db098e 0x15bc2d185af0b62 0x1bdc392890f0ba2)))))))) (q (q (q (q (q (q (q (w 0x150437186e50e8e 0x13f43018b39096a 0xee423546e38812 0x1b8c23a84791062) (w 0x20cc5aa882f152a 0x20dc41a87f5105a 0x1b8e0aa883f1076 0x2c64392c3030f2d)) (q (w 0x1d1e41d8603089e 0x1d1a58cc4ab0bf1 0x14c41fb84c70712 0x17423a3c3b5082e) (w 0x246617d8b191232 0x168c59cc4c70b31 0x1bcc48784e516ab 0x1d843ae87430e7a))) (q (q (w 0x2d5e27e86030eb6 0x16642d082cd0b89 0x180c5ab85f896b3 0x2d5e41b883b107e) (w 0x7c41c389850cc1 0x174427385af060a 0x1d0c39e86f3121e 0x2c643ad87610eba)) (q (w 0x1fd441687d91232 0x20fc27e8603106a 0xc162ed8b59098e 0xbec330c92f0ba1) (w 0xc1407f88290de7 0xe241c5838d0896 0x13f430184a916ae 0x29ac41b883b107e)))) (q (q (q (w 0x1d1c417844f0f2e 0x55441f816d0dc6 0x1b8e47a8832860b 0x12d448784751455) (w 0x245430186db0e7a 0x128c371882f0812 0x13f4301816d1066 0x20dc41d8155107e)) (q (w 0x8ea371c3051082 0xf741fd83230086 0xed420b853513ce 0x12a449785ca8087) (w 0x17c42d18043105e 0x1fdc37184970bd6 0x20fc27e860302da 0x210441b883b02aa))) (q (q (w 0xee451d4043860a 0x554021883082ab 0x172a021c3051082 0x16f42ce43058e82) (w 0x145c12881e91676 0xfec59985750af6 0x1b8e1da84190a6a 0x12a42288b310f2d)) (q (w 0x1d0623c85ff105e 0x1394275820d0a1d 0x10c3718740841b 0x1b8e5a487f702da) (w 0x1d060cd81ad1679 0x5b428d8401167d 0x128c23c88330086 0x1b8c41f85fb1066))))) (q (q (q (q (w 0x1d86211851a8e8f 0x10c0b686e30e8e 0x15d428b81e88dc7 0xf2c1e882cb13ce) (w 0x16ec3b1859d0bda 0x285c0d683748e8f 0xc7c09687d906ce 0x1d7434d868f0d12)) (q (w 0x20ac2fc875b0ece 0x89c19186050662 0x20cc54a85f10ee6 0x108c1e884270a6a) (w 0x20fc28d84190792 0x1fdc37188410e8e 0x12e2344c04302da 0x1b8e03683ef1352))) (q (q (w 0x4b40908b071055 0x8ec128857a8e8f 0x11ac196804f07a2 0x5b429a87f714de) (w 0x1a2441883b90086 0x1a2652883868087 0x1f623adc6e50da1 0x246641588f586c6)) (q (w 0x20ea4c2cb250bf1 0x80a528c83714f6 0x80e14882270652 0x80c4158b1f0635) (w 0x80e14882270652 0x246609081231231 0xc72535cb2b096d 0xc0c58b4a95930a)))) (q (q (q (w 0x17ac4204b17942e 0x2c9623a84791633 0x2ade2fc8ab708c5 0x8ea595c4970bd5) (w 0x2d62192c32504a6 0xf2c2f88b3b889a 0x16842988053064a 0x5b402189a709a2)) (q (w 0x86456b4b3d8fee 0x1b943a786d10bc6 0x20ac34186870eba 0x11e425183290406) (w 0xf2c41885f11082 0x168c59e88330772 0x14c19283a70b32 0x269c26885a10a62))) (q (q (w 0x8663fb816d0086 0x20ec341c5110ae9 0x17c44208b590bfa 0x14c19283cb0792) (w 0x14c410c87f70b42 0x5b402184d1134e 0x86603689e08087 0x2652368c96f0bf1)) (q (w 0x1b40bc475d8606 0x2574301883e8fef 0x134e0eb84d292bb 0x135a100c1d10401) (w 0x74c11d44d783ae 0x8f60e9823c8477 0xad2102c1d10409 0x75415942b583aa)))))) (q (q (q (q (q (w 0x8fe0e9823e8567 0x295a164c1d50591 0x182c557496f810a 0xc960ea832494af) (w 0x243a117c1cb045d 0x136c285490f8c06 0x16de26f85b68a17 0xe42486c60d1219)) (q (w 0xdfc1d8439186fa 0xebe1bf83ae8763 0x143a286c4db0a19 0x137c2dc450f89b6) (w 0x16d626f85b48b73 0xa8a152c1cd0549 0x7240f842a3839a 0x151e26e854683e3))) (q (q (w 0x10c22a1c4dd0a85 0xe0421944318702 0x8b60e5822c8867 0xe3a0f9c1c903e5) (w 0x73c266438f86fa 0x132e0e784ca899b 0x256a267c1cf099d 0x12ac478495b894e)) (q (w 0x2abe2518ad691e3 0x24824a0c6091281 0x182454c49218c06 0x251625389449533) (w 0xeaa183c821060d 0x183454b43ab86fe 0x2b5e2528aee952f 0x2c2a489c4ad1225)))) (q (q (q (w 0x129c5794aef8946 0x2b762518adc95e7 0xa4a6c6071299 0x1874001461b8c36) (w 0x184e30980028c3b 0xa30ac6150005 0x193c0ed40038c2e 0x193e32881da8c2f)) (q (w 0x76a328c65303b5 0x195c0ed46538caa 0xb1e33a82c683b7 0xe921c3c69f070d) (w 0x1d9c2fc43a58d56 0xb1e3a982c68bf3 0x18c231bc7430c6d 0x1b9431c46318e46))) (q (q (w 0x190634d86408c73 0x196a32ac74b0dd1 0x1d2c33146578e96 0x198e3a686ac8cb7) (w 0x193a309c74d0c25 0x1d341c3464f8e9a 0x19d639d8732870f 0x194230ac73b0c29)) (q (w 0x1cec19746518e76 0x1a6e38c86be865f 0xa34fc7190dfd 0x1c6432940038e32) (w 0x18f636c863c8ca7 0x1b12355c6d90d61 0x1b6430d46ad8db2 0x1a8e36c86a28c37))))) (q (q (q (q (w 0x19ca334c68d0cd1 0x1a3430e46738d1a 0x7460e880108c3b 0x420f0c1e10021) (w 0x71c00841d783ae 0x74e0e98010838f 0x420eac1d50021 0x200c00841df83be)) (q (w 0x1ac63eb80108d1b 0x4235fc8130021 0x206c00846c5903e 0x1b963db80108db3) (w 0x42374c8230021 0x1dc400846ff902e 0x2600481e88023 0x7a2006c00d03d1))) (q (q (w 0xe0c266400f801e 0x132e1c184ca83d3 0x7a2266c383099d 0x136426541e989b2) (w 0x133626c84cc8997 0x2ab2267c60112a9 0x66448947198956 0x1cce2ff8aee8e47)) (q (w 0x14cc42089850405 0x5b42ca85971656 0xbb441442038086 0x17440f582ef05f6) (w 0x1d8441d459789ce 0x298c47e859709fa 0x112441f87971312 0x131c41b844d089e)))) (q (q (q (w 0x80c021816d0b36 0x146c528883e8407 0x164c29883c9089a 0x80c021816d0b46) (w 0xed44b783fa8407 0x12ac41787d9082e 0x113c56f45978952 0x1d0e1c483f68e77)) (q (w 0x10c21c85970405 0x108c226851a8407 0x5b4101895d1076 0x80e02184351062) (w 0x13e40f381ff0565 0x75419483990476 0x9c44814597819a 0x13ec0ff857b142e))) (q (q (w 0x74c27884f91266 0x113441f8439088e 0x61c2cb859b0b46 0xf2c1e48053098a) (w 0x13442988043134e 0x752101c20302da 0x20fa2cbc0cd0732 0x1d36226874b8c0e)) (q (w 0x2cac42042038406 0x13f42b485390a76 0x2cda3a9c2031072 0x134c2cc47678246) (w 0xdb42e647718406 0x3400481d48f6f 0x108c3a9883a8faf 0x1ee424c84c50802))))))) (q (q (q (q (q (q (w 0x2c0c4f186850ece 0x38c47a47539636 0x20ba3b3c2fb165a 0x200e41884a91376) (w 0xa4415687671051 0x2cac1e984c48ecf 0x20ac3a98841092e 0x113c3cb88030ece)) (q (w 0x1d4e1488831088e 0x2b041ba8a2f1081 0x38c3ec81b30f72 0x61c4148a17165a) (w 0x20ba3b3c5f90d32 0x19c1d383a907f2 0x204e096817908ce 0xc0c40bc33706e9))) (q (q (w 0x204c3ec81b30f72 0x1a643b382ad1056 0x1d942fc86250eb6 0xff2156c1870522) (w 0x20bc3b3c7d912de 0x1e5c15684a90956 0x111c22784c30982 0x134c2cd80cd0ea6)) (q (w 0x20dc41882031072 0x113441f87710856 0x1d4e1eb857a855b 0x20ec3b8c5551655) (w 0x206e2fd86031082 0xab440d844d107d 0x1d5447e85ca855b 0x2944254882e8eab)))) (q (q (q (w 0xde240dc423082e 0x1e5c0dc88df0606 0x1d2422787d90d32 0x20ec528890f0956) (w 0x207e0c38831106e 0x207c411c5550a35 0x2d6424b881b098a 0x20fc2d1820309a6)) (q (w 0x249a40fc831055a 0x207a47ac5030a0a 0x2cbc2f1481f889a 0x1a3a481c4750932) (w 0x1c842b64913922a 0x173c255892e92ab 0xd7c1b18a170fb2 0x20c415685a3107e))) (q (q (w 0x24542238802925f 0x125c42089030e9e 0xd9c3ec48038982 0x285c22388131207) (w 0x1cf44d586250b9e 0x10ac48a8b030eca 0x1d9a409c187107e 0x12ac4178439088e)) (q (w 0x200c26288130952 0x20fc40d892f1056 0x168c10188391062 0xab622682ad103e) (w 0x210441d85550ec1 0x113441f85fb0c06 0x1d9e30d86708ec3 0x1a02156c7610559))))) (q (q (q (q (w 0x1d743cb4761876e 0xc9c0ae8151036e 0x20fc5ac85f10662 0x16642d185a10192) (w 0xf24262844d030e 0x29bc23583bb079a 0x80c21a848b09a6 0x26b40bc415d855a)) (q (w 0x1f623aec3f3055b 0x291458d480382f2 0x204e41c883b158e 0x119240dc3490c3d) (w 0x11fc09185e50282 0x11fc567481f8682 0x148c2158b38925f 0x278c2b6495d88ce))) (q (q (w 0x28be2638932930b 0x27a41f585230712 0x237c2b6871b0d6a 0x2b3a556c401084a) (w 0x1ee44e4847f0d92 0x103451646c98bb6 0x1e5c3b988df0606 0x28b60c381bd037e)) (q (w 0x118c58b842b15a9 0x1d3c34c89751582 0x11fc09085e50eb2 0x20fc2ed87b91392) (w 0x13ec56c84f695bf 0x1a544f1856b0726 0x1e5c46f830306f2 0x1f6456f81bd037e)))) (q (q (q (w 0xdda56fc187107e 0x131c2d0497192e2 0x2c2e0df84c495df 0x187a58bc499084a) (w 0x1b243ec4b2f8426 0x56440f882b06c6 0x2a4c1b946c98752 0x2ab439384530d32)) (q (w 0x6cc46f84c50ada 0x1b43ec8b1f06ce 0x2c5c3b986d107de 0x1b243dc84991552) (w 0x20ec29d815d0752 0x261a364c2031072 0xd2c2f24a93882e 0x246423289750e9e))) (q (q (w 0x244c1bc491988fe 0x6cc2268ade9553 0xf2c26289190f72 0x20bc20b8a93074e) (w 0x20ec29d815d0d92 0x20ba364c2031072 0x2a4e1d383a9130e 0xde4556c8ff0ba1)) (q (w 0x15ec2ba827109f6 0x2c5c10c877295bf 0x24644c387b9105e 0x38c56f8539079a) (w 0x64c18184231526 0x10cc30e86c69233 0x5c06f822b08fa 0x5e418f846508ce)))))) (q (q (q (q (q (w 0x190c491897502ee 0x4b419c83750d1e 0x2464414835f1056 0x16043fa882d0326) (w 0x246618184231526 0x1cf42678acb0e75 0x113441f83030d1e 0x20ac48a844f0f2e)) (q (w 0x1e5c48c87d906c6 0x20e4226844f107e 0x1b24211815d0406 0x3c00486808d93) (w 0x10ac2ce4919801a 0xfba59bc2911597 0xab63a3806d055a 0x240a59cc2fb1561))) (q (q (w 0x2ce441481a7055a 0x168c1d4844f0f2e 0x1dcc59585f1105e 0x100421283d3082e) (w 0x20fc24b82031072 0x1a72156c6c91082 0x5c06f843f0a0e 0x119423385d300de)) (q (w 0x25d447e817902ee 0xdd434786930c86 0x17c42d183310e8e 0x1fd441688351656) (w 0xc0c3648841092e 0x25d44f4895c8ba7 0xcc42f483750d1e 0x10ac57745e98a72)))) (q (q (q (w 0xc7423385230522 0x1a3c491897513d2 0x2576415833706ea 0xff4321806702f1) (w 0x20bc1ba83930d1e 0x17c42e983310e8e 0xc0c26281871526 0x20fc101883902ba)) (q (w 0x125c156844f0f2e 0x25722e9c6c91082 0x168c59c882906be 0x1ee409085e90bde) (w 0xf344c3882f145a 0x61c54985d30a72 0x20e40ae8303098a 0xab42278797107e))) (q (q (w 0x20ec3648841092e 0x237c55445d38406 0x20ec2e987d90372 0x20fc18184c5030e) (w 0x125c156844f0f2e 0xdd22e9c6c91082 0x168c19884fb1202 0x155459585f10aea)) (q (w 0x61c3cb83030ba6 0x20fc15684c5089e 0x11343648841092e 0x174e1148926855b) (w 0x20e441d853b0ebd 0x1b262888ad08bd3 0x15f429c827112e1 0x24d23afc5110aea))))) (q (q (q (q (w 0x255246fc3c90916 0x237c41849018a76 0xf342f84955855a 0x144c12b828c92bb) (w 0x15542ba857b0be2 0x28b656f881292e3 0x2a4e07d81010d01 0x21045ac84c71459)) (q (w 0x1a02516c187107e 0x20ea577c44b0732 0xcc44ca4b398aea 0x2cfe2f88b3d8b46) (w 0xe9c1e68a2d1656 0x10d43cb846b0606 0x80c2628187089e 0x20fc15688310916))) (q (q (w 0x10ac237420392aa 0xf2423542ad823a 0x80e226820292ab 0x3e4516c4390895) (w 0x105c1c983fd12de 0x12a4255882f0fb2 0xe642254b499062 0x51c34080fd16af)) (q (w 0x11ac1dd83b3137a 0x2d24245843514de 0x5763a6815d0406 0xfaa101c42f0755) (w 0x2c342f143ab8712 0x14ec1d48ac48e9b 0x2d264898374958b 0xdee3ac869906f5)))) (q (q (q (w 0x1f623acc5870bc5 0x1a8c38a4b5b82ee 0x1bf42854b5d8a86 0x27ac5634b5f8c9e) (w 0x27ae2d284c9121e 0x11a45348b330d01 0x20ac1af882896c3 0x2d962a0892696c7)) (q (w 0x2d9e0a481470d01 0x2da618183391329 0x15ba5b5c3a708d5 0x2c625b6c3790c46) (w 0x17c258cc5a30b4a 0xb542e14b6f85aa 0x2dce4f686cc96e3 0x5bc0b580bd01b5))) (q (q (w 0x2dde014844a96eb 0x2de62e584fb0ae9 0x1b3623086cd11fa 0x2dc62f58b710be1) (w 0x6c1c386a70721 0x172c47083ef0a0e 0x26243b288fd0d72 0x25dc2334b7b8812)) (q (w 0x20ac3ec812d121a 0xfba5bec35f06ce 0x296c1d480a900ce 0xf4c2b6883904e2) (w 0x2c9429c83db0a9e 0x1ae44b4871b096a 0x20ec2048765122a 0x2e061e5853096ff))))))))) (q (q (q (q (q (q (q (q (w 0x9c42138afd06ed 0x1b325c1c5770aea 0x151a366c3a70792 0x14a45c2c5230492) (w 0x1dcc4b48928970f 0x15d45c184270d2e 0x246428985750802 0x17c42df833106b2)) (q (w 0x1ee423a8555164a 0x69454b492988f6 0x15ec3dc82711713 0x17b41e8849d0662) (w 0x10ca5c5c5550bd6 0x2c242f846898d12 0xea455c4b0988ea 0xe4600d83909573))) (q (q (w 0x2e3620483ef11c2 0x20ac1988243063d 0x16a455085ef03b6 0x11d43fa88350b46) (w 0x2e3c22c858a971f 0x2e341d4845d0996 0xe1c35186a70dd6 0x15b427e85090a0e)) (q (w 0x11dc41688350ad2 0x27b42fc86270812 0x1c6c3b286b91312 0x7ac2794b8d922a) (w 0xa742e8895309f6 0x2e464b484b4971f 0x172c285c2150a15 0x13242c18b939562)))) (q (q (q (w 0x1c4c5c3898911fa 0x10b41c3832f0dfa 0x2c0c38383a91572 0x20ac14e8828970f) (w 0x12742f84b9586ce 0x4843a387b9172f 0x14c41d384609733 0x2e6e02184d10856)) (q (w 0x20ca5cec42b0895 0x20ca5cfc83b0aa6 0x20bc41d883f171a 0x2e3429c8b70971b) (w 0x2dea5c6c4750b02 0x24545bf8af10b46 0x20ec420882d106a 0x14e40b688390752))) (q (q (w 0x269a578c83d107e 0x117441c831f044e 0x17e45bd86270752 0x138423b882d106a) (w 0x20ac2d1833114a2 0x2bc45848b250be2 0x11d423b8b8d107a 0x20fc419883b173e)) (q (w 0x2102578c841105e 0xd5c2f64b7b8aaa 0x172c0d285a30f72 0xa2c14484fb1232) (w 0x102c3b9857b0aea 0x25a447e84b50802 0x21043b28989156a 0x20fc4198b7b171b))))) (q (q (q (q (w 0x2e860d584b6973f 0x20ba5cdcb9b0a35 0x2e7e4188af1173e 0x16045d1c55516e1) (w 0x172c27d8b82974b 0x17e44c4869911fa 0x2c942f885a30662 0x2bc45cf847516f6)) (q (w 0x2104418883f1066 0x2e0e561846695e3 0x2e1e25a8403170d 0x17325cfc1ab06e9) (w 0x2e9e284856f041e 0x154a5d4c53b0bbd 0xf7c5784bab88f2 0x2eae5d58457095e))) (q (q (w 0x2eac5d6c1870975 0x2eae204876512d2 0x2e322a1c7130a85 0x29325c6c8410a92) (w 0x172c2ef8a4d89f6 0x262447e8b8d0b4a 0x12d42008b03133e 0x76a5c6c76512d2)) (q (w 0x178c15f82150a7e 0x2acc35185cb0bbe 0x2ae45c3842d0b4a 0x12d42018b8d1072) (w 0x2c0c4b488fd133e 0x20b441a87651312 0x2eac41d883f0fea 0x2e36263858c970f)))) (q (q (q (w 0x1dcc0dd8acd0f2d 0x61c25d84010816 0x115c25783df15e2 0x2ebe41f876512d2) (w 0x2ec6257818715e1 0x262434c88fd175d 0x11e423d87b90bf2 0x2e1e5d5883b170e)) (q (w 0x1baa5d5c6c30865 0x1ab60f484330d5a 0xe461f7839107d5 0x2dea0b6c16d1079) (w 0x1a2429c84410bbe 0x119425a80b90806 0x1d944d5899f12d2 0x20e41d48ab91606))) (q (q (w 0x5b6416883502da 0x25a425a84011735 0x5b458187651356 0x154c41d8b87107a) (w 0x1a242208b789737 0x12d405c84010806 0x23f44d5896908ca 0x2ae44c48b030eca)) (q (w 0x5b45cd88390752 0x2e1c41f882d106a 0x2d620b6c5531076 0x66c4814b7989a2) (w 0x2e6e0798184970f 0x16da5d7c4d10a61 0x2bc22dbc5d10582 0x10243b28969175a)))))) (q (q (q (q (q (w 0x115c25783df1076 0x13da578c16d08f2 0x16dc2e541f783ee 0x2dee23c8b7a8b6f) (w 0x12ec1bb8401151d 0x168c2e584fb1762 0x2dec2f88b250662 0x1d9434c88fd12d2)) (q (w 0xf7c57885f91312 0x210423a8457107e 0x166a0b6c16d08f2 0x76a547c2a70b7e) (w 0xde415b83470602 0x9c4145891906ee 0x2e4a1a3c7f5106a 0xe1c37e898911fa))) (q (q (w 0xd1e144834695e3 0x142e2e5850b0b9d 0x8ea063c0c70d01 0x131c299825106c6) (w 0x11c421583c50b16 0x66c3ec813b08de 0x15d42bb84010976 0x15b412585e096f7)) (q (w 0x163415c81db0a82 0x141c35186eb0996 0x16945598ba70b96 0x267c4c488fd13da) (w 0x2e4e58d89e31606 0x12225d3c3711565 0x10c2369c32f0da6 0x2eb62c6858b0176)))) (q (q (q (w 0x152c5d8c3b90a61 0x2dee2a58b7a9767 0x11c421b81430d01 0x13c41cc8bb588d6) (w 0xfac1d38b7b09ae 0x172c20184fb073e 0x20d42c085a515e2 0x262447e89ed105a)) (q (w 0x157c3b289690d72 0x3d42254b7b89c2 0x1a0422a8399176f 0x11ac23783bb027e) (w 0x20fc5bd883d086a 0x5b44188475095e 0x2dee24287b90902 0xd242f0824d06ed))) (q (q (w 0x20d425982ff03b6 0xec1d84bb98fea 0x13241d8c3f107d6 0x1b045dc8bad09c6) (w 0xcbc35189a10d5e 0x16942e585050a06 0x1a6441688351566 0x262447e89ed0bf2)) (q (w 0x1d9435c8b03133e 0xf3c05243f18902 0x8c3cb81bb09c7 0x37430e844b01be) (w 0x5e40bb806700de 0x100420184b30d4a 0x12043fa882d106a 0x1abe00984850f72))))) (q (q (q (q (w 0x6541c48bb70f2d 0x1dcc35784bb07d6 0x4fc3ec86810e46 0xe9c08e813b00a2) (w 0x11d421a846b08de 0x2bc2357c4850f72 0x20d4201840907e2 0x2bc62d28481105a)) (q (w 0x20fc5bd83f1106d 0x1ae44b486af107a 0x20c42fc893b0eca 0x2e9c2b643f182da) (w 0x20ec4878b930a76 0x169457884bb07e2 0x20d424086af107a 0x20c441f87f5105a))) (q (q (w 0x23f42fc893b02da 0x1d944b486b91312 0x2e8a1f8cb1b13c6 0x16041f8884108ea) (w 0x2dee1b8856c95e3 0x2e4e28381a50da5 0x23f441688350b96 0x1d944b484bb1312)) (q (w 0x14e45c98568974f 0x20b441a8ba71632 0x12ec58d89e308ea 0x2e4e3b289690812) (w 0x281c5b8853916f5 0x20ec20484bb1726 0x11d441f858115e2 0x1d944b4898911fa)))) (q (q (q (w 0xfc44208b1b13c6 0xd1c2bf4af182da 0x1cdc2db84fb0aaa 0x20b441a86d30d46) (w 0x6ec05243479082 0xf3c22584550046 0x5e40bb806701ba 0x4fc09d86810fb2)) (q (w 0x1dcc1a384830f72 0x102420584b31076 0x12bc41f84010806 0x11bc2358051023a) (w 0x20c441e843508ea 0x3f407a8aa2868f 0xe2422584b393fa 0x1441a384bb07d6))) (q (q (w 0x10d4235846f074e 0x25a41f88af1107a 0x1a6449d88fd0d72 0x11d42fc89890eca) (w 0x1a021a3c16d1062 0xdbc2f143f1886e 0xdbe581899f1562 0x2ac40cd8903142d)) (q (w 0x3242598aee8b6f 0x240e235846f0776 0x29bc1ec80490149 0x13b422584b30226) (w 0x6ac3cb890315a2 0x134a481c435030e 0x16642ce89030086 0x168c2d2883d086a))))))) (q (q (q (q (q (q (w 0x12d42008ab506de 0x15d21b7c76512d2 0x168c5c545e78bce 0x1dcc1b788410b6e) (w 0x2ad44b484b50816 0x20fc2a9883b0eca 0x5b60b68831068e 0x2ea21a3c967096d)) (q (w 0x1ec0c2436f8b4a 0x1ee43b980ef0276 0x6ac0d281ad0f2e 0x2e222dbc7d9030e) (w 0xb542e24903866e 0x27f6200857492cf 0x17c250bc3cb175d 0x19ec0bb4327864e))) (q (q (w 0x2a8e34783788cf7 0x2bbe07a80ed0d01 0x2662578c4230989 0x2dee237859d023a) (w 0x2e2613c8301099d 0x2aca5c5c3391385 0x9d40ed47258e4a 0xc0413c83729727)) (q (w 0x178c2d885af16ca 0x113c3924ba78bca 0x20f40b688330e4b 0x20cc0ae883f1082) (w 0xe9c2384ba982da 0x2eee265858a9773 0x13145dec3d316e1 0x5b44198ba9092e)))) (q (q (q (w 0x1a8c2d48b92977f 0x141c5038ab106f2 0x20d45a183030a12 0x24540c387f5105a) (w 0x17e434c898911fa 0x2e4e5d18ba89687 0xc0c39d856306f1 0x113c3cb81871686)) (q (w 0x17e434c898911fa 0x20cc5c9883b0e77 0x2efc41f883d02da 0x5b44198bbf0982) (w 0x5b60b6883302ba 0x28c65588a3106e9 0x19c0c280ef018d 0x11c41d383c507de))) (q (q (w 0x1ee43cb813b08de 0x31e0c381a50356 0x17625a1c3d70a61 0xdd42f182ef0b46) (w 0x1b9c36e8699133e 0x1d7e3af84010972 0x19963288665045d 0xf410782f10486)) (q (w 0xc6c18e837506ee 0x2c0c2fc86850d32 0xd9c4158829053a 0x1fd441a8b1f06c6) (w 0x210428f87d9107a 0x2e4c0d58b4e9727 0x14443af4b4f82da 0x2e4e48d84b88ebf))))) (q (q (q (q (w 0x11c25a7cb4f1065 0x95c1ad813b0792 0x17c42ba85770b82 0xd8c2a48a330a22) (w 0x2efe204891c9753 0x1f645d48bc19076 0x15245d84bc382da 0x13543b2896915f6)) (q (w 0x31a5d8c8311786 0x2ea441d84090da2 0x8ea368c16d0fb2 0xf1412981a5160e) (w 0x15242f885310a66 0x20ec20480c6960f 0x135458d86b7160e 0x20c43ec8bb10da2))) (q (q (w 0x20c44198b4f0922 0x11c41e489da818f 0xd9c0168b670402 0x1b4628884f109e6) (w 0x1642583c16d1782 0x20a414e831d055a 0x2c7c1b183671056 0x177429142ad8fb2)) (q (w 0x10ac1d3858b169f 0x1ee409d846f08e2 0x1a141564ba9890a 0x13244c48b0313da) (w 0x20c45838bb1906e 0x2c1e42088390fb2 0x20f25e0c44708d9 0x31c26b8833160e)))) (q (q (q (w 0x20ec3688bb0960f 0x20e43ec816d0812 0xdc416f4bc39082 0x1784414858503d6) (w 0x2c7c1b382ad09e6 0x15a42b684fb0fb2 0x27b4342899f13c6 0x26245818b1b0c42)) (q (w 0x1b4441c883b0a76 0x2f0c42087d902da 0x2c1c42088391762 0x135c4198831107a) (w 0xb410042ad818e 0x13c41b389db0da3 0x17aa583c51109e6 0x16342d18bb18aaa))) (q (q (w 0x2e561b18b949787 0x11c421583a71479 0x2e545e14a3d88de 0x20dc264898913da) (w 0x1004204883b160e 0x13c2583c16d1072 0x2472368c4f30da2 0x2c1e26b883d160e)) (q (w 0x10ac2c785a31549 0x2e545b3846f08e2 0x26244f687d90b6e 0x20cc1568b07107a) (w 0xab606388310fb2 0x15dc368828b0ee5 0x14e4288875f035a 0x2c7c1b386290bd2)))))) (q (q (q (q (q (w 0x210423a816d0fb2 0x4742158a6e8bd3 0x2e54415831d0b22 0x13243ec8b1f06c6) (w 0x2c0c342898913da 0x21042f48839106e 0x1ee40d28ab48bd3 0xab423a85e9092a)) (q (w 0x20cc41e80c709ae 0xb41f840c79062 0x15d2156c4f109e6 0xab429583f18792) (w 0x14442378471078a 0x152c2138574855b 0xab408e87230ee6 0xab6419816d0a22))) (q (q (w 0x20ec2048b510975 0x20cc0b682ad0a57 0x14c2156c76512d2 0x13545d945e98a96) (w 0x1d944b482ad0a56 0x20c4063883302da 0xcb4027823a855b 0x25a40cd84b68a57)) (q (w 0x15d2314c4750eca 0x18a4419475f8a96 0x17c2156c0c7055a 0x14da314c55113ce) (w 0x14ae23886290a56 0x11ba583c33906e9 0x1a0421b8b1f827e 0x12143dc8bb50776)))) (q (q (q (w 0x13c41cc8841156a 0x2d9e0b684d70a22 0x2d9a5dac33906ed 0x5b42288797032a) (w 0x111c5b58ad696cf 0x15a427d84f10712 0x102425d86e113c6 0x2f0e5a8816c96d7)) (q (w 0x2d9c41d853b16d6 0x2d9e420883909ae 0x8b42d682990b19 0x1fd441a86690c3e) (w 0x12042d585de8b5b 0x90c28085ad0d4a 0x2b9c29285690ada 0x204c204853b075a))) (q (q (w 0x132441688351076 0x27b448a874f0e36 0x20e458187071312 0xf845a78bac8a03) (w 0x268438086c1041a 0x2ad420184810d46 0x245436d84c90976 0x1c1c4c489ed14c6)) (q (w 0x14042af8b511606 0x20d44208b67106e 0x20f40b685c7105a 0x20e406388331062) (w 0x15541f8420d855a 0x1444278844708d6 0x10245e184ba87e3 0x170418485d88a03))))) (q (q (q (q (w 0x20ec48d85008b5b 0x1a921f8c16d07e2 0x162c201861d087e 0x2ad407080df00de) (w 0x2c4c0bc85a30976 0x20b441a85eb0336 0x189448a86db0fea 0x14064c489ed0eca)) (q (w 0x14040ca855515f5 0x114451e8797023a 0x2c0c36d89ed0e0e 0x20dc26489151312) (w 0x20f40b6820d07e2 0x135c06388331062 0x2ad2106c2ad1072 0x83423a816d16a2))) (q (q (w 0x2b82063c0c71066 0xd442f7420d8772 0x196c11642ad8b82 0x162a1f8c617045b) (w 0x31a280c98913da 0x17aa063c16d089a 0x2e542c785a30a9e 0x196e1ac85f08bbf)) (q (w 0x9441464ae18aa2 0x14ec2c186a095f7 0xea441d88130812 0x20f406384791572) (w 0xf434e45839072 0x1394294838d0716 0x160c28888370992 0x1d6c5318707155e)))) (q (q (q (w 0x2624581842d085e 0x20b441a8ab90eca 0xea441e816d0fea 0x13ec06384791072) (w 0xd5c1ac89188b07 0x8ac217861c8d43 0x2c24352882b1706 0x1fd4416883508ee)) (q (w 0x204e29185390a52 0xeaa5a7cb990fb1 0x20ec2ba84f10802 0x80e21682028757) (w 0x11443cb81ab0e65 0x2d9e0638b5182da 0x3fe06e80ff16b5 0x17ba5adc339152d))) (q (q (w 0x11d423d87b90d42 0x11ec57087b896d7 0x1a842fa4ae188ea 0x11d423d85390f72) (w 0x1c6c20485530ad2 0x144428a89151076 0x210406384fb0baa 0x20ea5cac16d16ce)) (q (w 0x2e66200840912c6 0x11443cb81ab1239 0x21045e1cb9902da 0xeaa5e2cb9516ce) (w 0xe2448c88e10ab6 0x5b42d684f11696 0x1ae45ca8b671082 0x10042be43ab8eca)))))))) (q (q (q (q (q (q (q (w 0x23841f5883b0b5b 0x13cc3688389042e 0x1d9435c83ab09e2 0xeae5ca8bc509ae) (w 0xeac1d48bc31071 0x2e545b38841018e 0x2d4441943ab9066 0x2e825a8c0c71233)) (q (w 0x11442a78797164a 0x31c48a86db1066 0x5b45a888410baa 0xe2c4098ba096cf) (w 0x132442084e5071a 0x2d9c41c85830752 0x245436d883309f6 0x26244f68a630eb6))) (q (q (w 0x11443cb8b030e0e 0x31c1d588370eca 0x12ea2c1c16d107a 0x2d444208b990356) (w 0x1e5c48a86db1066 0x160e2c1816d08a2 0x245436d8ba11065 0x5b45b3c4510f2e)) (q (w 0xe341c58812972b 0x204a5ccc4c90752 0xfcc27584030032 0x21045ca8b9907d6) (w 0x20e41d484c916a2 0x298c4f687070b06 0x262458186b90eb6 0x20cc1d588370eca)))) (q (q (q (w 0x1d7a063c83d018e 0x113406343ab8846 0x10042bd40c782da 0x1d7e21d85a08b07) (w 0x2df25a8c4910ec5 0x38c0bb4b7d8812 0xf5c1e6846a9733 0x2cc25e1c4351743)) (q (w 0x1b6c31286b90d5e 0x11443cb89150eca 0x2464418883302da 0x1e5a357c841018e) (w 0x20cc228854f168e 0x246606386af02da 0x145441d8b6b0aa5 0x5b42dd88330a22))) (q (q (w 0x2baa5a3c0c70d5e 0x24a42f78b7f0662 0x17641778b9508ea 0x5b42dd8833168e) (w 0x245434780c70d5e 0x20ec5be82b295d7 0x2a845b5855503ca 0x10ac21c8ab9164a)) (q (w 0x2bac26985990b36 0x1abc0b685bb1066 0x246441c83a9018e 0x2a865e18b509233) (w 0x31c35789191062 0x155c2f6416d82da 0x31c0ae816c8d5f 0x5b61d38742818f))))) (q (q (q (q (w 0x8ea48cc39309e1 0x25bc4014aeb8646 0x95411d480380ce 0x2d1e3a083fa964b) (w 0x9f613e864f0cd5 0x19ae03f80790d01 0x162c2c882bd0b71 0x2df60bd87d896d7)) (q (w 0x11c25bfc11d1005 0x60c5be4b958926 0x2dc25bec06701ba 0xed45a34bc38a9e) (w 0x20bc25a8ab50802 0x20cc3b28969018e 0x2f1602583fa968f 0x17a25e3c3c30a6e))) (q (q (w 0x10dc5bf45e9876a 0x2f261df893108e2 0x11c45b0c0cb16c1 0x1b325e5c3bf1262) (w 0xf2c5a9842b1632 0x9c4998201079a 0x2d9c41f898707fa 0xe4c27c821b107a)) (q (w 0x20bc5a384d71232 0x24ca366c831018e 0x2d9c1c98b198832 0x20bc5a384d70d9a) (w 0xecc4c346cd818e 0xe4c3668b1916a7 0x20bc5a384d716ce 0x16942f146cd818e)))) (q (q (q (w 0x7c353838e9633 0x103c2d384e7070e 0x20ec4ce8a5109fa 0x20dc063882d106a) (w 0x2e725e6c98914c6 0xe9c02684610966 0x2bf2259c3f707fa 0xe9c3ec83fb0102)) (q (w 0x146c29c85230336 0x20bc55a84b5179a 0x245436d84c9018e 0x20fc41b8b030e0e) (w 0xecc1fb4b9d907a 0x2f3e20084b4979b 0x2e7648a86db173a 0x14f42b582430a49))) (q (q (w 0x139c351820b03b6 0x103c2d385a90ba2 0x20d441d8a5109fa 0x1c6c26487f5105a) (w 0x262453189150e7a 0x2f4641b8b030e0e 0x1a9a5cecb9d1071 0x1b345ce46a7870e)) (q (w 0x1b365b38833168e 0x2d1e13a82790c3d 0x2e7628281ed09cd 0x5e25e9c2d90b99) (w 0x8025eac7d9023a 0x1cdc2da4bd7804e 0x2d9c41f4bd98d46 0x2b545be894696cf)))))) (q (q (q (q (q (w 0xd8c5484bdb8726 0x12d420084b297bb 0x2f325efc6db0eb6 0x20c448a86db179e) (w 0x1d945ef8ab4979f 0x20bc1c98833122a 0x20cc1c98bcf018e 0x1bd25e7c0c7105e)) (q (w 0x13f448d84b7170e 0x267237ac83b106e 0x1bd248dca5116aa 0x1bd64198b67179e) (w 0xfea4cec06707f5 0x294633586810786 0x15d25aac3b511ed 0x10642888987079a))) (q (q (w 0xed45a08042979f 0x2f861da83f697bf 0x1dcc36e8199096d 0x25bc33589ab0fb2) (w 0x2b54215843908c2 0xedc1d98aef1062 0xe4c4c38947074e 0x26ac259883095df)) (q (w 0x2c0c55a8447086a 0x115457784d316b2 0x20bc366883317be 0x10645b385c7018e) (w 0x12ce063882f0dea 0x146a577c2cb0565 0x15545a74bdf879a 0x10e4418896f1006)))) (q (q (q (w 0x24ec5be844b086a 0x20bc1fe84b70dce 0xe4c4114b4f818e 0x31c4178b4f16fb) (w 0x31c41784190b8e 0x10e4076844a969f 0x10845be83fd0cd6 0x6ac0d687970ee6)) (q (w 0x31c41785c7169e 0x20cc37a8b670966 0xa442cd44b38d9a 0x1bd61d983fa8d9b) (w 0x2d3e22583f508d9 0x263a1cbc39707fd 0x1bd40338179023a 0x1b6c31284bb0802))) (q (q (w 0x20c423a89150eca 0x210441984b308f2 0x14a237ac0c7105e 0x4ec4c74b678456) (w 0x12143dc86f50fb2 0x20c4063882f08ea 0x20cc259884108f2 0x1c1c3958ba88deb)) (q (w 0xefc41c84c91606 0x12143dc813b08e2 0x12cc23c883108ea 0x263e063882f1066) (w 0x2c7a5bec1ff0ea1 0x10f45ed4b1f8876 0x31c41786e71276 0x250c4ad8b629753))))) (q (q (q (q (w 0x2f8e1da898696c7 0x23a5f2c0c7105e 0x10ac4a3841b0bbe 0x2f941c9883d17b6) (w 0x1ca45d480070016 0x11d437386db1276 0x1bd4063882f0966 0x12ec2008be28bbf)) (q (w 0x20cc063882f0bbe 0x10044ae89868bbf 0x86c36d86a10976 0x135c27c84f1122a) (w 0x20c423d87b90bbe 0x12cc23a86f51066 0x177e063882f0726 0x257606580c315a9))) (q (q (w 0x27c6528866b13e1 0x1d1c06b81bb02d1 0x1f645b181790f2e 0xfea3a3c0670102) (w 0x27c43a38a51876a 0x11ec3dc86f508ea 0x1894063882f0966 0x1dcc25d84010eca)) (q (w 0x20ec48a86db1532 0x7c2724b639066 0x148c409856109ce 0x13245e88b6b08b2) (w 0x1d943ad88370bb6 0x298c581872b0e0e 0x103c35187371312 0x11dc41688351076)))) (q (q (q (w 0x294239bc4b31066 0x4743ec817900ce 0x20e44f88b63026e 0x2a6420087730e6e) (w 0x1d9436d86250976 0x1ee437a883b122a 0x20bc41984b308f6 0xf0c11d4737818e)) (q (w 0x2b8458485310a66 0x7c30e48138a92 0x139c2728717085e 0x13ec2a38b830456) (w 0x2c242ba82491056 0xe9c2aa85230a52 0x176c3fa882d07ee 0x20e4264855f1062))) (q (q (w 0x20ae2aa85748feb 0x1fd41c484e509f6 0x1cac53184bb0802 0x262436d875b0e0e) (w 0x132448a87651606 0x135439b88131072 0x20c441e85df106e 0x20bc25986f51066)) (q (w 0x1cf42e545df818e 0xc1618284ba8e6f 0x19ac0408bd50e8d 0xcc41bb474780ce) (w 0xffc3858bc88feb 0x20cc5e583bf0802 0x20bc1c984b308ea 0x3fc1004a51818e))))))) (q (q (q (q (w 0x11bc56a802b023a 0x26445bf83fe8057 0xe4c01584370766 0x2d4c10d84010e16) (w 0x294426b891909f2 0x12cc23a88330726 0x31c41786f50bbe 0x5e40a387d88057)) (q (w 0x3fe033811d1006 0x2ce2385c2170401 0xe2427284fb0ac2 0x148c20083fd0a72) (w 0x1c1c53184bb01fe 0x2c0c4c486db0c4a 0x20e426489150eca 0x11ac2378931074e))) (q (q (w 0x20bc25984751066 0xac41b85df018e 0xefc29540ff907a 0x28f42008b608a57) (w 0x1b6c383872b0976 0x20e426489151606 0x12cc23a88330a56 0x31c41785df0dea)) (q (w 0x20f4015883709aa 0x164c519402b81fe 0x1dcc209883b1026 0x11d4021843913e2) (w 0x246c41f40438802 0xff455283890b76 0x2a643b9874707f6 0x11d4063882f1076)))) (q (q (q (w 0x11ec3dc86f50056 0x20cc25d84010966 0x1b6c02184ba81ff 0x12cc063882f122a) (w 0x20c437a802b1066 0x15943fa85f08087 0x7a41d385230a72 0x26843a3865507f6)) (q (w 0x2a64200840f0ee6 0x25a434787070976 0x1d9448a8b030c4a 0x20bc41688351076) (w 0xac2c08475018e 0x11ec3dc84770dea 0x24a441c88330966 0xac259804309c2))) (q (q (w 0x10e41988310dea 0x1d820f4c3cd07ed 0xff41fd8439072a 0x3fc54c87730e8e) (w 0x11ec3dc84751076 0x20bc25986f50056 0x20cc25d8401018e 0x15543b1851a81ff)) (w 0x25a425d840101fe 0x11d402187650c4a 0x20cc25986f50056 0x439062)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(21,8929233033658056294432),(25,109412682498185),(33,8265123225406748213280),(99,95666102321231),(158,707150362641645626),(160,3121499),(169,981886983952629915),(170,139103993290962),(174,16309297326),(182,114363101438023),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(244,130306088231110),(248,1324087979945549830),(249,1324114368224616454),(251,1044962120432017577),(256,819750800968704134),(257,2332724719933924086383570313297926),(258,1035927981128999046),(262,139103993348315),(268,38689094571355955815170065),(278,1751932143837470730),(279,1342130966025822218),(285,837765199746654346),(286,1053944578930204810),(287,1053944579064422538),(318,277328793864097631546246447120),(337,11289668611578937106450),(338,11289920815357093109778),(342,1139547609687875765),(345,837769598330101906),(346,1089973376620322962),(355,126034796609696959604080660),(356,837771247731761298),(386,316949224343213745701196005408),(387,614054529363309102598229131288),(402,851278747542053002),(403,9335115471767922434203),(407,1787984033285210178),(419,14056995498251604688928),(439,940873120095347694268727517276),(445,14056995477908089077792),(451,1769969634775728194),(455,1468216364308684806),(456,827042477460491789297842208840),(459,1040445326933213319),(466,15200585535083281694728),(469,132506923630817),(471,1486246156383641610),(472,827043686533885362014318616646),(504,247605539200120032794440384522),(536,1522266157712302098),(537,1522279351851835410),(592,6774938898422957770335480774737990),(601,1008901982633312348),(606,14056995498251470372896),(613,194620672491619),(614,194621209395299),(615,1441220604195176496),(617,15705358563),(618,16242229475),(619,16242262243),(625,7674759853358191853704),(640,4722888963654916227154),(645,931039717589282765553613455432),(646,13282196222757367775272),(647,13282196226605859799080),(653,1117025214578606288),(673,1783487032405606444),(674,307042076882518938999410982946),(675,1639378441600868396),(681,4722875442960161013839),(705,132506990280785),(715,1040447525755445386),(726,132506721845329),(730,13724918087124272185396),(731,8080457604843490779166),(732,13724936103172250435636),(745,17780452892579304667063722362439794722),(755,9335156015712461103312),(756,132506923581647),(764,28992077918),(775,14351864145614343323654),(776,3121521),(777,14499438098204019736582),(778,14647012050793696149510),(779,14315123789751604543522),(780,2312442300355490579888528234397714),(781,14942159955973048975366),(782,15089733908562725388294),(783,15089887040847405711394),(784,3449143),(785,3023169),(786,3514655),(787,3547451),(788,1139539913106604205),(792,3481873),(795,3449113),(796,3514649),(798,3318043),(800,3547421),(801,3383583),(805,1117015865104793657),(806,19261292638),(807,14499591230488700059682),(808,14647165183078376472610),(809,14794739135668052885538),(810,3187043),(811,3186983),(812,1062978718233223343),(813,1139540462862180509),(816,576527279736995896),(817,3219787),(818,262473513392650549699564290058),(820,3350827),(821,932340790176391311),(822,3186995),(825,3350835),(826,3252597),(827,3383607),(829,2596388618048186500197491214073878),(831,3547447),(832,95667310641286),(833,1121528814205984976),(834,3416379),(836,34458075586179676653502482),(838,80273610948675),(844,3547457),(845,3285329),(846,247613397955916365074981273606),(847,3285353),(848,1139514621251879069),(849,1824012830304174146),(850,1837523629186285634),(851,1472732059369275458),(853,3318091),(854,4206317070399232958482),(855,1139544862318100653),(856,711649014735487006),(858,3383631),(859,3481935),(860,3514703),(863,1035908187906162790),(864,3187027),(866,1089951383434608754),(868,1121528813870358736),(869,2842911),(870,134156727894067),(871,264948790558054204299589312554),(872,8560329705972183711912),(873,307039356319764441765111152668),(876,1080944184179867760),(881,21269615559050743809829540848082346001),(882,702641815480746012),(884,1116972981198831736),(887,1896072624640639046),(889,4722911475605470371865),(895,1053922586415644778),(898,2974017),(899,3416427),(901,819752450638798982),(908,27808651491856696322809878),(910,13651153631026661179442),(912,24764219486),(913,4722803375466290036753),(914,68008497396790021902458974),(916,3383667),(917,3416435),(918,35063092006408789468790858),(921,68725987041312),(923,1855553423341944936),(925,557125611892002479088656588894),(928,932340789974671393),(929,114363102478407),(933,16644423809),(934,4722929496601049923644),(936,1040455772629418119),(937,132505983910064),(938,1715941834893459560),(940,940873120095320660024565923891),(941,3514715),(942,232756606401022273084432007182),(943,1094498968963268755),(945,1139547611231781084),(946,28723642462),(947,11326598117525976858630),(952,139104597450977),(970,684627416971264024),(987,113643749955257345633656881),(1003,810746350761476242),(1019,86441664446133808216096785),(1021,819735405792378934),(1023,837749804301860922),(1027,927821796849270862),(1029,981864992377716826),(1031,8264852994036614611039),(1035,11806492700365767835677),(1037,123617277192007761833295906),(1039,316950432973840415854866948125),(1041,1139547061341700304),(1043,1135006073687965820),(1045,139104396050640),(1135,133605764063441),(1136,12322934001327489499206),(1137,196819561537603),(1138,196819561537571),(1139,3383655),(1140,2629919),(1141,11843233051280771596310),(1142,9150621011627119288416),(1143,136351858475181),(1144,10551947470165694996502),(1145,708176663915671796788658708502),(1146,2454431560583631633385445453561890),(1147,113813010653326),(1148,113813010899089),(1149,316941061880069820791631560718),(1150,3449209),(1151,3088705),(1152,38690238422652149052342320),(1153,3579091739246120534045),(1154,11806425166162566578193),(1155,8264979067335235330075),(1156,1094503917638443206),(1157,316949224343182218853597249568),(1158,193520556703775),(1159,1693419988130340967),(1160,8486484160886587252763),(1161,21542994014),(1162,27717009502),(1163,3088695),(1164,127558852821199),(1166,576514084926259232),(1167,3088743),(1168,4464634545523806453830),(1169,3383611),(1170,8855148803293056737310),(1171,247613397955916374972330999842),(1173,3481959),(1174,1914086473058533414),(1175,856692290065372727563801321501),(1176,1058466873409683663),(1177,1117024664487215302),(1178,133605428519114),(1179,113813078196366),(1180,1094498968359100563),(1181,3547423),(1182,1080949679992578107),(1183,792347517355773034457127649312),(1184,12987016787982039588881),(1185,86441664500191847218667534),(1186,10551974509357457203214),(1187,13893157006),(1188,123159933337695),(1189,123154966257695),(1190,15200662105624205197344),(1191,1094477525801844870),(1192,1013423728900579470),(1193,1396182408629731366),(1194,120960977617105),(1195,138555110105273),(1196,1085493968060866694),(1197,10551974489564368805902),(1198,127007485812883),(1199,2629947),(1200,37782510797050629058805791),(1201,1139543212648366288),(1202,1013430877135569050),(1203,138555110105277),(1204,3514721),(1205,2892097),(1206,97021019827457707991498784),(1207,113810124980367),(1208,76473450461721297465753744),(1209,1134987379708313724),(1210,3383643),(1211,2892123),(1212,2842939),(1213,309513421755047010233657466894),(1214,123157785616442),(1215,138553498542176),(1216,123159933100122),(1217,1008886590141939808),(1218,15680308985535077679152),(1219,127007553347786),(1220,28186771550),(1221,123709823770784),(1222,139103322103968),(1223,554649731739644744443043307614),(1225,1589841041232887840),(1226,544999330613231648),(1227,2629943),(1228,1414228693312036890),(1229,2547999),(1230,114363102478351),(1231,3416445),(1232,1747451636638875714),(1233,1139547611231699122),(1234,129207717552338),(1235,1094504467595583658),(1236,2892111),(1237,3416411),(1238,2744607),(1239,136355549806721),(1240,139104395854000),(1241,16644833409),(1242,1085494517078286505),(1243,62871780463815627174445190),(1244,1013424279260807328),(1245,123708951281824),(1246,113261375897695),(1247,990912328639307915),(1248,138548934582331),(1249,576512433376854048),(1250,1035930179346415677),(1251,1089973374874959933),(1252,138550143320125),(1253,1117012564959494239),(1254,13208413754460270542886),(1255,1117005967889727583),(1256,8633787858466026315806),(1257,8929278060856559296542),(1258,8634085096041432768608),(1259,73148646171804746002489439),(1260,8080394566547161645196),(1261,132505111175335),(1262,9150670557827942449320),(1263,8486340030308973068315),(1264,4722789838828884639758),(1265,3481969),(1266,9298167939323382202461),(1267,129206173802669),(1268,3383659),(1269,37783396492999086157127754),(1270,3449203),(1271,3039553),(1273,38690238436154699315347488),(1274,3039601),(1275,3039543),(1276,113813010628743),(1277,307044495029306091031178526772),(1278,132506990739537),(1279,316950433453554850310979813432),(1280,284754923200821343185275166746),(1281,16616688732438838669006218255830958086),(1282,2028404384168011861222355525255174),(1283,13872528070710057934904),(1284,9298275992726473170974),(1285,3088755),(1286,132506990542897),(1287,1117021357562339383),(1288,67707926288481080732336224),(1289,136349642858551),(1290,37782437010074333683646490),(1291,1094504467595583709),(1292,114852565071879088449740829),(1293,129207784136843),(1294,1058466322848465038),(1295,129207784038539),(1296,11806492734450561318944),(1297,13872496541113814605880),(1298,1139543212648317098),(1299,123159128031327),(1300,1058469071358771295),(1301,139104060407925),(1302,133603951558803),(1303,1117024664486985827),(1304,792358097817877920942007975968),(1305,1139544862318485724),(1306,1008893188150911000),(1307,1008906382693097526),(1308,13651108582383788974135),(1309,139102919475402),(1311,123156980547679),(1312,990912328639144083),(1313,1053965468711075935),(1314,3481963),(1315,139104060407989),(1316,11585073225236054728730),(1317,1950091627960090666),(1318,132505110683753),(1319,132506722107441),(1321,1693488158656634936),(1322,9298086821201158496334),(1323,1966209),(1324,1058466323049865370),(1325,131953073455153),(1326,114852675792884724251983932),(1327,133605361270938),(1328,111225898334040836727767088),(1329,3449191),(1330,127007486197902),(1331,123709756620954),(1332,114363102093451),(1333,316950432568012046781804445725),(1334,936862535503962271),(1335,14698561690),(1336,851282596235452572),(1337,115462613680263),(1338,1670905838619754552),(1339,1013430876397363343),(1340,38690238458685343312314418),(1341,4722911482203815600222),(1342,120960977551559),(1343,936862535503847583),(1344,120410550648986),(1345,1914089222441615402),(1346,8301967189356127182993),(1347,1085491219147604166),(1348,1117012568180719711),(1349,981897980679020598),(1350,981897978665754648),(1351,1139544311555612853),(1352,95668115611681),(1353,100616992120970),(1354,4722789854223926706202),(1355,3579091739246187642912),(1356,12987016787982039646225),(1357,3023201),(1358,1058466322915647686),(1359,1139544861244612796),(1360,139104933011675),(1361,1855553418979311648),(1363,316941969976585239749042847766),(1364,576512433108418592),(1365,104575551798932479471476767),(1366,1445725857251131448),(1367,12765709902292852490266),(1368,576527280542302264),(1369,4722929499351238295608),(1370,576514084926357536),(1371,4722789871818260496410),(1372,38689574254288856049926223),(1373,1099011915513651410),(1374,1139544860908822701),(1375,232749654376493142173167042574),(1376,1441220603993653277),(1377,7505387856700126030729720984199195),(1378,21270183513565901537836806884918157372),(1379,13356005721448725102666),(1380,1121528813870252208),(1381,134156727500883),(1382,931027632500442599685479464985),(1383,856686849419560108616812060701),(1384,132506722214096),(1385,86441664356061815668711446),(1386,127007687565462),(1387,38689205256349839109177376),(1388,62871780463815627778539664),(1389,12802616901239355179040),(1390,38689205310399632243949594),(1391,72846488431803298042282016),(1393,139103993348303),(1394,1099011914909311159),(1395,111225898279994892151955529),(1396,62476312257366017395436925937101897794),(1397,851275998628765834),(1398,133604756594739),(1399,851282596369686674),(1400,132506252443808),(1401,38689205256323997699883030),(1402,111225898279994892219064399),(1403,1085494518957400233),(1404,106390194929471083222999072),(1405,797232803033186448),(1406,95667176087585),(1407,38689094625413994817773590),(1408,15348267583411273302048),(1409,27918336094),(1410,4722929486155688968221),(1411,11806492736649853075488),(1413,1013430876397346961),(1414,25569525854),(1415,4722929496601989464156),(1416,15200693646216236204092),(1417,4722789838828884672534),(1418,23287824478),(1419,15100780689),(1420,114852675792889122835365948),(1421,28455207006),(1422,4722875449008146071632),(1423,1094495670428213395),(1424,8966176068551625236614),(1425,783713206245531681),(1426,1067455377946534026),(1427,4722789853673566847002),(1428,1950127361886519325),(1429,139104597410017),(1430,4722789852024635015190),(1431,123616539322239865447612450),(1432,576514084926357529),(1433,114363102478471),(1434,115462614106247),(1435,134156726722611),(1437,1135040711928586450),(1438,1103485820675227680),(1439,76473598058191879439581216),(1440,116012437070026),(1441,129207784677578),(1442,13208413754460270772294),(1443,15089945614031377539106),(1444,576512433376919584),(1445,1121523315976364201),(1446,1121529913046130869),(1447,66499000698578620929720463),(1448,1139547611231781083),(1449,127008291553487),(1450,129206508986510),(1451,127007687098503),(1452,1135043461848514770),(1453,37782510954696407830102048),(1454,277331515939669829995897307180),(1455,2271889873848535090615370251567138),(1458,20771479616325677961960456857401491490),(1459,13355924648406880313355),(1460,4612231017757933830169),(1461,921139219441970303187357958226),(1462,38689795660247137419395104),(1463,1139545411738632373),(1464,1139547061408858332),(1465,3039579),(1466,66497856865312223794495628),(1467,115458788417671),(1468,9298276039463637147858),(1469,777500098112323837167787278395),(1470,1040455772629557383),(1472,129758144512221),(1474,901329760961728956335557001259),(1475,100616991678497),(1476,11806479223655571611689),(1477,4722929484504072847392),(1478,1666456664482406450),(1479,62480003920864785225875750683276673079),(1480,15827882929327721644112),(1481,4722803383716721328160),(1482,120410080518298),(1483,139104060145821),(1484,86441664338047417159204889),(1485,720663361889706126),(1486,13208413748962376736809),(1487,11806492721256757395481),(1488,15906595026),(1489,1139547061408899292),(1490,1139547061341618291),(1491,4237577170420660731499775367793933014593404962),(1493,1801502528748806162),(1494,111838108835827811588194388),(1495,1094504467595583690),(1496,139104597450972),(1497,132506923581659),(1498,11806492736649853009952),(1499,115462009725063),(1500,120960977158219),(1501,111838699131638170830815314),(1502,1139547061408727249),(1503,4722875442960160907296),(1504,990912328102371482),(1505,1139547061408850140),(1506,936862535503929483),(1507,1058470171206344843),(1510,120410483581126),(1511,136905372786895),(1513,930969599633468175430514532391),(1515,819750800968704143),(1516,297140974715023048831985532980),(1518,102816014934049),(1519,1117025214175772875),(1520,129206576603334),(1521,129208120115407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2401217,get4 s2401217 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2401217 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ec2e8856706f1 0x24544b488fd0d1e 0x11aa07fc7651312 0x11d421a852b8766) (w 0x20bc021802b0966 0x2a6c2b7402b818e 0x20c2021c4131532 0x20cc259847916a6)) (q (w 0x177e42080c7105e 0x177c41b898f1521 0x20cc0158841107a 0x20bc0d687730836) (w 0x177e419802b018e 0x19ae335896f1645 0xff41e083950d01 0x177c58f866b07f6))) (q (q (w 0x11e441884850f72 0xac25984751082 0x177e063882f1066 0x31c417841b0ee5) (w 0x20cc01581ad0bbe 0x29410f86a08bbf 0xf341e785f10152 0x61c23a874107f6)) (q (w 0x177c259847b0f72 0x31c41788330056 0x31c41788310836 0x177e419802b15fa) (w 0x3ac335c3c10d01 0x4ec0c285b708e2 0x2e1c0c3836b0336 0x20bc0d5879717ba)))) (q (q (q (w 0x12cc23a85df018e 0xac3a088330056 0x1ee4063882f1066 0xae419802b034a) (w 0x2652259c15d1079 0x1c9441f45b78b4a 0xac259802b089a 0x25e418f44b39082)) (q (w 0x1a86226802a8bbf 0x20fa37ac4971785 0x12cc24b84c50e76 0xac063882f082e) (w 0x31e41e86a11076 0x12cc392c4971745 0x57406386a10056 0x38c38c402b8056))) (q (q (w 0x12ce3068832818f 0x2afa350c3d10bd5 0x1134259471981c6 0x12cc3a5802a8967) (w 0x1ae4386402b8056 0x1cee313831e8967 0x15542f585d50ae9 0x1d1e09184628e83)) (q (w 0x17323a5c4d11265 0xd543dd47618c96 0x1dce23c847b10b2 0x14d23dcc47916b5) (w 0x4dc3fd47f5846e 0x204e2428a6a9007 0x10dc22583f508e5 0xc0c42b43f5828e))))) (q (q (q (q (w 0x11e44b68bb4906b 0x246e1a588589073 0x29cc1ca846907fd 0x24a61ca894688d3) (w 0x25b6283850916c9 0x2982401c1391005 0x4a430e46238c46 0xd141ba4979824a)) (q (w 0xb042f1498f85fe 0x186a4c8c34506ea 0x240a4f8c1270256 0xbf41ba4a3d88f6) (w 0x109c4d84a518666 0x29ae1da88f89363 0x2a46007800d0ff5 0x126424b891b0f75))) (q (q (w 0x9c133870a9237 0x2a6e134857a8e17 0x1f6a548c0091521 0x37456a4aa586d2) (w 0x2bf604383fe95c3 0x11aa584c2610af5 0x167a065c4710196 0x7d4279459f8556)) (q (w 0x160e29c85829647 0x25de25b897708c1 0x1d9259cc41f0989 0x87c0194b5b8c1a) (w 0x5ba019c0a50152 0x81205ec16b017a 0x1e43fd421f8436 0x253c3af4b6180fe)))) (q (q (q (w 0x16f42cd4b638ff6 0x95c2bd4b7f8552 0x89c1eb85349707 0x134c18f89311452) (w 0x22bc34785a11246 0x4742fb8a0106ea 0x289c21b895d0192 0x1f1419b87e5031a)) (q (w 0x25240a68861027e 0x2ea622887a2970f 0x2e1c5e1c2f50c96 0xecc5134a37946e) (w 0x22c51f4b879292 0xffc024880f1793 0x2f2e513895d0726 0x289c1ca8bc907fd))) (q (q (w 0x11b4061880e9793 0x2f56235894897a3 0x2f6e51388f9147d 0x15e25eec4731291) (w 0x28625f2c27109f6 0xc7c2d189230e9e 0x14d426a82270b3a 0xe5403f83fc9433)) (q (w 0x2fa6248846e97cf 0x2f6a5f5c365147d 0x2f6e4a48a270766 0x25245138b3517a1) (w 0xf44024846c97a3 0x2fb61e083f707fe 0xfdc5f683d117a1 0x2524513844b0766)))))) (q (q (q (q (q (w 0x104c25e8a5c97a3 0x12f454d87ec897b 0x17dc0a687dd0682 0xf4423a8a430fe6) (w 0x252424987b30346 0x11cc5ed876d0fca 0xf441fd808f07ae 0x203c5ed894917aa)) (q (w 0x23e5138bd1072a 0x289c5ee83d114d1 0x289c04789bf011e 0x289c4a483b31292) (w 0x68e14e858c811f 0x13f42c589f50ad1 0x27d62fb87f11412 0x2a6e043808b101d))) (q (q (w 0xfec5eac087147d 0xe544078959076e 0x2524047843709c2 0x2f344a44959944e) (w 0x256420c8bcd944e 0x121425e4959944e 0x50c3ee87b30682 0x28d440781a9029e)) (q (w 0xf4423884511792 0x1f9451385f70766 0x10dc3f98bdb0eda 0x27d45e687ed1292) (w 0x1f945ed876d0826 0x1fb452187f30a76 0x10d43f789d712b2 0x111c047842b1292)))) (q (q (q (w 0xf4c5e3408f811e 0x289c2988395101e 0xf4c54e41a99452 0x10d426a85310352) (w 0x28a44a48a27086e 0x24c41e88a9c8353 0x289c1e88930897b 0x286429849599292)) (q (w 0x3243ee83411742 0x2564534880f029a 0x11cc08e84930f66 0x28a40d48931166a) (w 0x252451387f3011e 0x2a02047c4e10fca 0xffc5e4880f0092 0x252421b8a2707ee))) (q (q (w 0x95c102826e8353 0x17044acc35b03c6 0x17ac5b885f106ca 0x50c51f8a6907a6) (w 0x11c40278049029e 0x6a41ca880f0922 0x10dc04784e1144e 0x289c1d98949086a)) (q (w 0x2e1c23541a99292 0x23c0d484911292 0x10dc236408f9292 0x252401383d1101e) (w 0x289c1c983ff130e 0x23c3f48b871796 0x2f2421b880e8353 0x6a427c84d7097a))))) (q (q (q (q (w 0x2f2c52f8a270726 0x25245c3808f0fd2 0xe4c5c383ff17aa 0x23e513808f0fd2) (w 0x27720d4cbeb146d 0x203a25ec1e30502 0x11ac1e88a690352 0x2f441d98473072a)) (q (w 0x2524513808f094e 0x289c54d8946811f 0x23c2238949086e 0x10641fb408f947e) (w 0x203e06281d48353 0x16842cc82cd0565 0x24e621c89389293 0x112a4ebc53f0bc1))) (q (q (w 0x10d42d049f58736 0x166416685a09433 0xacc2d04a27886a 0x2ed2513c435144e) (w 0x23a311c27b0c46 0x86c1004a2986d2 0x20c2278c4f109f2 0x11443d04a359452)) (q (w 0xcdc0d08376946f 0x290e5e1884a947f 0x20ca54dc1a71209 0x28d65148a350946) (w 0x20ca508c1491421 0x2c942984b359452 0x28a44174b258a6e 0x1e7a5c3cb35094a)))) (q (q (q (w 0x3e43ca4bc388a2 0x2f261c984f8978f 0x23a4b7c96f011d 0x114437441838306) (w 0xfd44b78b869797 0x60c0478b87146a 0xbdc5e587948307 0x69450043f585ea)) (q (w 0x75c51386c507ea 0xfd63fd87ff0dca 0x28a41fa8469105d 0xd8c1b38b35094a) (w 0x6140a4813b023a 0xfd60478183146a 0xfea234c38909d5 0xf040a487959502))) (q (q (w 0xfd441780fd0d02 0x129451a8a29011e 0x6121fac183166a 0x60c1fa814701f2) (w 0x13c20c1ca35011e 0xf5c2f643f58726 0x13242c546818bde 0x60c0bf808e92df)) (q (w 0xdf4353838e946b 0x1a9e48f8a22871f 0xb7a48fc72b0b1d 0x10dc3354a81853a) (w 0x24a44188a6f0f2a 0x28d451488330946 0xe4c49b8a648cd7 0x24de22389469067))))))) (q (q (q (q (q (q (w 0x290a514c3390ffd 0x19ac5c34a3586ce 0x112c014839a8cd7 0x9c01484f8966b) (w 0x2f2e3958590970f 0x60c04781810cd5 0x60628884f2811f 0x60e149833d0635)) (q (w 0xcf645085a51149 0x1632335c4c91139 0xf3429b4bcd8992 0x111c2784bd18a66) (w 0x13e25eac005046e 0x8ec0e981fd0b2e 0x33419482b303ce 0x7942a5851917aa))) (q (q (w 0x3345e883290566 0x15ec27c85188b2f 0x8ec223826104d6 0x165c29883bd0792) (w 0xb240f281e70bb2 0x3345e883290566 0x23a0f2c59b0b32 0x10342b742c9889a)) (q (w 0x14661dc8a668653 0x1f022cbc4350b31 0x299e42e87e1023e 0x21a43f6811f0f99) (w 0x2f6e20483ee97ab 0x17e257ac60915e9 0x1ffa525c3391496 0x214a5eec00d0012)))) (q (q (q (w 0x3c5ee4beb8af6 0x2400686b097bb 0xdec52e4bed801e 0xdee1a581a108fe) (w 0x13e24abc9570b35 0x13442794bef89a2 0x12f62ab84bc97e3 0x2fce2058413111d)) (q (w 0x2fd623c847b0fa5 0x2fde430847b0f79 0xfaa5fcc5490aed 0x10e44fa4bfb8752) (w 0x163e394858e97fb 0x2fd43e184851149 0x2ffe52a889097eb 0x1e22600c5a51199))) (q (q (w 0x17b2601c78d0b4a 0x13244274c058b76 0x2b2e2d18aca980f 0x11c24f2cbf513c9) (w 0x30261e28bf58286 0x302e03c807f0d61 0x15aa606c4090971 0xa2c5f64c0f89fa)) (q (w 0x2dbc5194c118512 0xf442f84b6f8a92 0x305628885769827 0x247260bc5571705) (w 0x108c04787e50c1a 0x1ecc3b681a10802 0x30662ab8c1306b2 0x306260dc47b1569))))) (q (q (q (q (w 0xd442f64c19884e 0x27b42c843518b82 0x2cc63068b30983b 0x307e15683d706a1) (w 0x145c10e85550afd 0x179c2ec4c2187a2 0x179e28b83d11842 0x1a5c4b489fd0975)) (q (w 0x15da4fec4af011e 0x6944fe837704e2 0x17c419883550f66 0x179c28b860d0aaa) (w 0x1f94211874093fb 0x307c5f685e713fa 0x27f62ea8bb08bcf 0x1ecc2aa8a0d1479))) (q (q (w 0x124424e83d10fc6 0x1dc404787e513fa 0x179e2f387dd0baa 0x1dc62f383d11055) (w 0x6b430689930975 0xcc421182c90fca 0x15c43b684011826 0x15c63a082711822)) (q (w 0x179c2b885550aed 0x17042f545718ee2 0x1dc42b885550bcf 0x1dc61d487e28ae3) (w 0x11ba415c3a908c9 0x14ec58e4993828a 0x23c3dc4a0d8bfa 0xd5c2f747b9895e)))) (q (q (q (w 0x2c7623c87e2947b 0x23843c8844f0fc9 0x2c6c55886b705f6 0x12a435882af0fb6) (w 0x2ebc3f183a7077a 0x2d64301854f041a 0x16842cc85a30fe2 0x14542794c1189a2)) (q (w 0x8c428e86d0983f 0xe246084c2183c6 0x144c3f683930fc2 0x2fb411d81f509e6) (w 0x2d62608c05309a2 0x30441298a170be2 0x134400380cd0556 0xe643584c118a5a))) (q (q (w 0x253a608c0531822 0x30460298c110732 0xe64611c4390d61 0x14c60885a1184b) (w 0x30462688bd109a2 0x2ebc2a7844716b1 0x8ea608c4d11822 0x13cc01681f51642)) (q (w 0x30442688bed0a2a 0xb415786b09643 0x8c42ea84f30da2 0x16f45e88b2103c6) (w 0x309426885a11822 0xb46128598805b 0x8dc3ec402d89a2 0x2c842688bd09643)))))) (q (q (q (q (q (w 0x152c28e402d805a 0xa9c2cd85bd1643 0x8cc5d784f117da 0x86c0028053046e) (w 0xb448484d109f2 0x3340fe86b09823 0x2dfc2cc859b0476 0x7f411d4b7f8b7a)) (q (w 0x166c06682a90d62 0xd7c11d40cd8b32 0x7f461142a983f6 0x3342df8b590fb2) (w 0x134427c81e716fe 0x1682066cc11005a 0x30642bd4b7f8872 0x2fb411887d89823))) (q (q (w 0x134427c821b019a 0x13445e8802d1212 0x3360288156805b 0xfea118c3bf07f5) (w 0x25fa60cc41f0106 0xbd4554497f8c1a 0x2c6a611c1ab0c1a 0x15a2496c4c9125a)) (q (w 0x1d6c3a34c258e36 0xb43f74c278856 0x2e660c48b989853 0x1f72334c6690d65) (w 0x1f92359c35f06ce 0x252e4a5876d035a 0x211a615c54f0be1 0x2592616c8530812)))) (q (q (q (w 0xf4c29a4c2f891e 0x113c3cc4c318792 0x304a61ac84b1867 0x122c5454c3787a6) (w 0x1fea61cc08f07be 0x302a075c0eb01de 0x3c407540ef8102 0x3c63008bb481d7)) (q (w 0x2982555c4ab1555 0x3c3eb4a618bfa 0x2c662fd8b188faf 0x2b3a52ec5fd14b9) (w 0x12b43fb4acf8952 0x24be254892e8fef 0x263a4a1c4ab1285 0x129c5ad498f8bf6))) (q (q (w 0x2ed63048c0c96b7 0x1a225cfc60d173d 0x137c5ec46898702 0x188e305862297b3) (w 0x2aca53dc60314f5 0x12a43674ab38bf6 0x154e30485528d9f 0x2d924f9c60113e5)) (q (w 0x128c41c4b6589ba 0x25b626d896c9073 0x23d24c8c6011321 0xaa417648f589b6) (w 0xdee305837a8553 0x2b7a182c6050609 0x181c5664adf8c0e 0x2b9e3048ae6959b))))) (q (q (q (q (w 0x2ed25edc4a517b5 0x180c1b74bb5894a 0x154e252855286df 0x20e255cc4a91571) (w 0x18045c548398c1a 0x292e3008a4a9717 0x270a1bdc27b06f5 0x18bc0394c0b866e)) (q (w 0x17142cd462f8c2a 0x2dde0128b768b8b 0x139a606c34b13e5 0xefc3ca4c3b8992) (w 0x30fe29e8926987b 0x310646484fd11b9 0x14cc29880530475 0x311632e81f09887))) (q (q (w 0x221a623c2d50bb1 0x2362624c77f081a 0x1ba2625c8c509fa 0x3136004800d001e) (w 0x15d2627c3a90a51 0x155c6084c5187b6 0x314e2e186ae9823 0x24006800f03ad)) (q (w 0x315e00781d098ab 0x31663c4840d1121 0x316e46b85a511a5 0x31763e8847f1145) (w 0x1a2a62fc24507e1 0x169442b468b8ca6 0x318e27e85cc98c3 0x11c21cbc08b072d)))) (q (q (q (w 0x18445304c65828a 0x278c530461194ba 0x31a65a386a498cf 0x3112635c5c30bd9) (w 0x2c3458c4c6d8c9e 0x2b2c2f14c6f8bf6 0x1d6c3a78acb88c6 0x1faa638c765122a)) (q (w 0xb82016c7ef005a 0x29b43cb4c73853a 0x2a341e584ab0f22 0x23a63ac4bf0f42) (w 0xda43cb4c778916 0x31dc63a808e98f3 0x2f1e07e8bc698eb 0x74a55ecabd0bdd))) (q (q (w 0x201a63dc00f0012 0x31f6007800d0012 0x250c63fc11f0f85 0x14443684c8182f2) (w 0x320e2dd85d88da3 0x321644383a9112d 0x2ad263fc12d18fd 0x321e04788610c0a)) (q (w 0x1b944c1847b1015 0x3c00489829913 0x181448e4c8b801a 0x48c09687b2991b) (w 0x12a425587e0991f 0x324e09087bc9923 0x29ba64ac00d0021 0x12b43ae4c97886a)))))))) (q (q (q (q (q (q (q (w 0x32662fe8b1a8ebb 0x326e17a819306e9 0x2352147c21d051d 0xaca64ec60b0c0e) (w 0xbdc5544c9f8016 0x328623a816a9553 0x1a8a651c699173d 0xd1440d4ca58902)) (q (w 0x329e5a387389037 0x16d2654c4810d49 0x1b32653c2c1194e 0x7f43a846cd8b46) (w 0x32ae00e81f28ea3 0x1782656c0b30549 0x8c2657c56b0b92 0x10ec5204cb18106))) (q (q (w 0x185c32b81f28877 0x32d652285249967 0x2cca65bc3bf0195 0x4a43074cb9877e) (w 0x32f628885d89977 0x150a60fc1f5183d 0x32d464c45438ca2 0x10a42bd46518a76)) (q (w 0x1cee39d85f8997f 0x3306253819b1691 0x152c661c3b50a69 0x152c1dc8534998b) (w 0x332613483fa998f 0x2b2a194c27b0651 0x183a565c99f1356 0x89c1374ccb81ce)))) (q (q (q (w 0x4b423c867a999b 0x2fe2667c5ff094e 0x19c6664cd18a26 0x335661b84c499a7) (w 0x185a66bc4410b71 0x168c5194cd98cae 0x337621284c499b7 0x292266fc5bb0bdd)) (q (w 0x1fda670c68f1246 0xe7c287464d8c9a 0x32ea275c4e709d6 0x32ee30b850f824a) (w 0x1312665c0e51995 0x335c2c84ce38932 0x1ce42658cd78b1a 0x339630b861f0caa))) (q (q (w 0x76c26585a90b19 0xe842864ce78dd6 0x92c127856d0ad6 0x33a62a4857a8a1b) (w 0x2b2a675c4291615 0x1e52565c479025a 0x287e29b8a1f009e 0x266609689991595)) (q (w 0x2b2e12882590a69 0x156621385590af5 0x33b623a83310be9 0x2a3a677c49d19bd) (w 0x1c0c2754cf189a2 0x1d7e157875e99e7 0x181c27e87b7181d 0x33d60e08cdc8f6f))))) (q (q (q (q (w 0x1f4a633cc670d29 0x1eea67bc7cf0b4a 0x1d9c1524cf985ee 0x237423c88a28ecf) (w 0x185431d813499f7 0x73405b8766826b 0x185613b8378816f 0x1a2c1a6463b85e6)) (q (w 0x185a345c2bb069b 0x1c409a476785e2 0x95c60a4cfd80de 0x10243c34cff84ba) (w 0x2a9a5f9cbf30ef6 0x145427b4aa78242 0x1d3623c874c9a03 0x108428b828b0af9))) (q (q (w 0x284c41a87989a07 0x31ee0068c7a906b 0x14c2661c54f1985 0x1c842b74d05876a) (w 0x2a9e23d8aa68e43 0x341e3c582f70ee9 0x14d22d6c4fb0b59 0xea45574d09878a)) (q (w 0x2c7658e87f2955f 0x342e3e6834b11ad 0x34363e68121113d 0x21ea687c60f0e21) (w 0x34461c088731572 0x2d22689c2911529 0x34563f887db05ee 0x5aa68bc47912e5)))) (q (q (q (w 0x206c654405f80be 0x240078c949a33 0xb3616687d6992b 0x346e3e8834b11b9) (w 0x210a68ec73310b1 0xd6402f4d1f825a 0xf7405e80cc80bf 0x3641ab8168819b)) (q (w 0x3a631980e89a43 0x18ce1be837f0eb9 0x5aa3aec3a117b1 0xa7454a40cd819a) (w 0x6940d6876a97b3 0x349620184b49a47 0x80e232820308c5 0x349e446853b111d))) (q (q (w 0x1f42694c3d102cd 0xbdc4494cf999f2 0xbdc6264d2b908e 0x12542f84d2d9522) (w 0x34c60d287c09a5f 0x34ce30681a51815 0x206445c887d124d 0x34d603380a8924f)) (q (w 0x96e1ae825b02cd 0x1a0a69bc1310c35 0x4bc69b4d398792 0x34ee2aa86829a6f) (w 0x31ea69ec47b159d 0x35061108d3f84a2 0x34f64338d3d0f79 0x21944348c6310d9)))))) (q (q (q (q (q (w 0x21bc4a187f298c7 0x35160c78ad29a87 0x1e426a3c1ab0f55 0x17926a4c19b0356) (w 0x2c92693c8951a4e 0x110c5744d4b877e 0x35362a48c4295d3 0x22926a1cd431149)) (q (w 0x15ea6a7c86f025a 0x354e4c38d51879a 0x355607d810103ad 0x355e46b8ab311a5) (w 0x11c26acc3931265 0x355c46a4d5b879a 0x340048c569aaf 0x357627e866098af))) (q (q (w 0x30925fbcbf710bd 0x29ec2a989150bba 0x2f222eec40909fa 0x103c5744ad995b2) (w 0x323455a8a7b0e7a 0x1e7a574c4fd122a 0x48442f4c258812 0x13f43904d5f8f7a)) (q (w 0x300629d8c008e43 0x1f0a6b0c41314c1 0x14da6b1cad311e2 0x104c3e64d6583a6) (w 0x297444f4d678ed6 0x321e643886c9ad3 0x2fea5e3c0f3178d 0x182c1944bfb8952)))) (q (q (q (w 0x35162538d448653 0x303a57cc4a515f1 0x18146924c0f8c06 0x314e0f38c529a4b) (w 0x317a1f8c1cb07e1 0x13745ae4c5f8396 0x150e26e854296bb 0x19ea485c6051215)) (q (w 0x182402144a7894e 0x19ee3068cc08087 0x280a0ecc1d90a19 0x17fc3a6450d839a) (w 0x280e2518aa68e9b 0x1932409c5ff1025 0x128c4cc464d895a 0x2a9e3058ba69333))) (q (q (w 0x2be25d3c4a31835 0x129469246058c0a 0x20ae254882a894b 0x2402554c6071551) (w 0xa242ac49018bfa 0x128e251874c8ab3 0x204a3a6c18f1405 0x12a41014813834a)) (q (w 0x26662ff89988407 0x31ea501c43d16ed 0x14ec4554af984aa 0x306e09187d296ef) (w 0x330642f847f0f79 0x34963308ab31881 0x35ae3f981890fa5 0x6263f681890f99))))) (q (q (q (q (w 0x35b63e481231135 0x312a6b7c48d0989 0x1ec2625c6611a4a 0x312c6ab4d258b4a) (w 0x6260c487aa9897 0x355e273801f071d 0xfea6b8c5a7071d 0x2c62131c53504c6)) (q (w 0x2cdc3a34cc19982 0x35ce4918975063a 0xc726bac4351349 0x35e61a08d77823e) (w 0x2b661c9841d15b1 0x1f8a6bdc47b1145 0x20aa6becc8f18fe 0x66454c4d7f8246))) (q (q (w 0x360e0e98bd09b03 0x32a6c2c1ab0f35 0xaa6c3c3bf1686 0x6ec08d4d8986ca) (w 0xd5c0074d8b81ae 0xc424e805f02d2 0x6ec0b24d8d81ae 0x6940cd87b29b1f)) (q (w 0x364e0cd87e09b23 0x1fa26cac49508dd 0x66c3584d978336 0x366e19a861e9b33) (w 0x16426cec4950fa1 0x2f126cfc1cd039e 0xc0430a4bc580a6 0xabe1578b7e8c2b)))) (q (q (q (w 0x208a5bfcbdf07ed 0x1a3c5184da18832 0x94c6a64a31922a 0xc0c53a4d4d944a) (w 0x368e1df8d6494eb 0x1da26d2c30104f9 0x1b926d3c1ad0356 0x134c5ac4da9834a)) (q (w 0x1a1419c89989b57 0x2af41ad85ee9b5b 0x1f8c25688849b5f 0xecc5994c919922) (w 0x36c61b289bc9667 0x2cce04784171665 0x36ce3f484ad1115 0x223a599cb331b61))) (q (q (w 0x2cca6dac7ed095a 0x12b43cf4b3386ce 0xd2c2db4db78f22 0x21044e485b69b73) (w 0x35d404749c9907a 0x14d4565823a9b77 0x13f455689049b7b 0x1fa2556c3030bee)) (q (w 0x1fca6dfc89b0956 0x5726e0c8a50956 0x29cc21e808f06ca 0x4045998c91000e) (w 0x226c254888a9667 0x280e0038a029b87 0x2caa599c3671665 0x12a44474dc58a9e))))))) (q (q (q (q (q (q (w 0x12a43be4dc7913e 0x2ffc254833c9b93 0x27be4f7871c867b 0x23c0ea848b137d) (w 0x10d42d0875f1666 0x1ac425688068ebf 0x1d7c17489f4937f 0xba621a8b330b42)) (q (w 0x1d7e3f984ad1129 0x10d417489a509a5 0x12ac4054dcb811e 0x12ac3f646b18d62) (w 0x12ac3ec480b913e 0x12ac3c847d99062 0x12ac42f4dcd8f42 0x37461b287d89b9f))) (q (q (w 0x1fb26e5c3671b96 0x374e3f487ef13d6 0xd6a549c3651525 0xc342f7898d037a) (w 0x2a4c17685c306be 0x7540f081d11b96 0x23c24681dd03be 0x23c2268b33137e)) (q (w 0x32c1d989f483bb 0x12340ee80fb086e 0x7766e8808f1666 0x77e27e85f70ea9) (w 0x77c2f0835f1451 0x25cc29d85f70b4a 0x78659986ff0db2 0x1afc0f0844d0dd1)))) (q (q (q (w 0x372c599808f0d8a 0x122c06541dd83ba 0x3ec21b89f50766 0x776599808f03ba) (w 0x27ac6e984ab1141 0x1faa0f0c80b1b7e 0x3742176c89d0956 0x368c4df41dd83ba)) (q (w 0xc3421b89a4861b 0x372c26a8b33011e 0xd94592430d83ba 0xc3464883b506be) (w 0x7766e584d503ba 0x11c4024841707f5 0xc36047848d0782 0x12342248ba116e1))) (q (q (w 0xc346d84755811e 0x105c534430d83ba 0x7741e08471011e 0x77e0ef836e931b) (w 0xdbe047848b1319 0x11244c6c3bb08d5 0x2a4e25688909453 0x27a456389d30992)) (q (w 0x17dc29d85690e36 0x1fac256888c93a7 0x2a4e54987ee964b 0x11ac394842b12dd) (w 0x274c2b483a70e36 0x14ec2fb84fd0b4a 0x7724e9ca93164a 0x282c4874a299452))))) (q (q (q (q (w 0x11344e785a512de 0x27d4215890f811e 0x1d7c6da8b331452 0x2c946e58a93061a) (w 0x77a186c36f1b66 0x31dc18641df8b4a 0x135450d8470861b 0x7741868dcb078a)) (q (w 0x135418683c51686 0x7766e881dd1b96 0xc3645084ab0fdd 0x7720b6c16d1241) (w 0x113441141dd86ce 0xf16047836f883a 0x2f7c0478a7d150d 0x23c20e844d0982))) (q (q (w 0x122c2624a0b83ba 0x774047841d1416 0x28a61e281dc9417 0x29f61af8dcf0d65) (w 0x61c59d85b70619 0x134c5bf84c5088e 0x146c181854b07ae 0x113422789cb1b9a)) (q (w 0x368e6e0808f083a 0x368a6e5c3d70a35 0x28a46e08a7d0672 0x282e1b381dd1416) (w 0x11c2514c34b1329 0x25ba53ec3bb029e 0x17dc5d0842b14ea 0x2c941748a930b4a)))) (q (q (q (w 0x146c3af854b09a6 0x273c2278db71046 0x36cc04781dd089a 0x217a174ca0b1922) (w 0x2252505c85d0952 0xba253ac8a50952 0x23c0ee842306ce 0x75c6aa8a2c83bb)) (q (w 0xd9c56c42e989ae 0x2f240fd8d530142 0x2f84174893315e2 0xff4026844d0796) (w 0x2ccc04789870726 0x10dc52041dd83ba 0x24ca0fdca7d137e 0xba621a844709ae))) (q (q (w 0x1f720eec1dd1b61 0x772516c85d095a 0x12a441841dd86ce 0x37243bd482f905e) (w 0x1f0425487c29063 0x29f62268bbc9483 0x105c6d84ad98ebe 0x23a0eec08f03ba)) (q (w 0xd9c0ee4b33897e 0x1f6c256884683bb 0x61c5b444ad83ba 0x36dc3af85a5098a) (w 0x23c22689cf089e 0x28b41b089bc96d3 0x11345498ba316d2 0x38c3d94b69811e)))))) (q (q (q (q (q (w 0x28b409f8c730682 0x29bc4c681fb137e 0x19fc49982e90732 0x1cfc4cf85e10e92) (w 0x113c6db82fb0b9e 0x2c9429d84ad011e 0x273c2d285f71b6a 0xba45d041fb8ebe)) (q (w 0x135c5b481fb16e2 0x7ee047844d1526 0x162c2638bb31265 0x16942e7873d0e52) (w 0x26943af842b088e 0x2a4c2fb81fb0dea 0x273c2278db705f6 0x7ee256808f089a))) (q (q (w 0x25bc2158bdf08d5 0x16942e7873d0e52 0xbec2fb8ba30ebe 0x11344e7844f1b6e) (w 0x2a4c59284ad011e 0x22241c742e99b66 0x27ac1ce83e1087e 0x7c4e981df121e)) (q (w 0x1cf447384e7168a 0x113c6db82fb1446 0x132427e84ad011e 0x35c21c7ca93164a) (w 0x25bc1f3839d09be 0x14e421585230ad2 0x1d7c3aa8b710896 0x139c1c4801f071e)))) (q (q (q (w 0x27a439489e3168a 0x288c39e874511ce 0x13241748db509fa 0xbec54985f7164a) (w 0x11344e7844f1b6e 0x7ec6d984ad011e 0x28b41968bd085d3 0x1cf4394871d053a)) (q (w 0x1d7c2158db51446 0x1bd44d285191766 0x7ec6d984d505d2 0x2a4c2278db705f6) (w 0x23c22689cf095a 0x1cf4215858e83f7 0x23c2fb85cf134a 0x10ac53c875e85d3))) (q (q (w 0xf4c17d846b16e2 0x113c4e78db70792 0x2a4c04785f7089a 0x24cc6d9432d895a) (w 0x23c226890f088e 0x2c945498db50856 0x7ec4aa842309ae 0x23c0fd8ad9011e)) (q (w 0x28b411a89bc871f 0xf241e9829d0a6a 0x7ec2568a93065a 0xbdc25641fb871e) (w 0xa744f784ce846b 0x2d04235432d85ee 0x24c21c7c1fb0766 0xcb21f0ca9d088e))))) (q (q (q (q (w 0x105c1c7432d84f6 0x15ea0fdc08f03f6 0x2f2441983cd0e16 0x12ac424438f930e) (w 0x317a1f3c1dd0fb6 0x1784291804109b6 0x149414e829509ca 0x2f341c48539173a)) (q (w 0x36fc5bf851b0992 0x27a4394899f071e 0x173c39e873f11ce 0x17dc2278dcd05f6) (w 0xf9c64881dd011e 0xbb418689cb0b4a 0x78214ac4d703f6 0x202c2d28c9102da))) (q (q (w 0x35641868dbf0992 0xbb44e58c91052a 0x2f320b6c4d703f6 0x1ca447e84e717a6) (w 0x15a438d871f11ce 0x14ec6df84fd0992 0x100420e880b1ab2 0x17dc17684d702da)) (q (w 0x16941f38c91011e 0x5b60fd830d1396 0x261c0f0c54b0a35 0x9b429b4295876a) (w 0xed43ec83fb0957 0x32445f184d51922 0x5b60fd8dc102da 0x5b228cc2f707cd)))) (q (q (q (w 0x7ec648808f082e 0x35620b6c08f089a 0x2dc21c7c4d7071e 0xe241fb858f879a) (w 0x288c39e88e7168a 0x36fc26483c51016 0xc340ee8519071e 0x272c176816d1922)) (q (w 0x105c047844d03f6 0x7ee0fd808f1922 0x7ec047844d0de9 0x61c56f416d82da) (w 0x26fc06e8b5683f7 0x167414880c905c2 0x19fc47e85cf0b46 0xbec2fb870f0e12))) (q (q (w 0x12b4047844f1b6e 0x36d40fd8af08a33 0x36dc17d8519158e 0x1441d3808f089e) (w 0x5b421a846f08d6 0x2d6426384d3095a 0x2c944e7875f1742 0x11ac1d9816d086a)) (q (w 0x10d44aa816d086a 0x8d459e44ad82da 0x13142f585f1030e 0x12b44e789551742) (w 0xecc0b68435011e 0xb240b6843508d6 0x8d46dd816c846b 0x261c1e681fa846b))))))))) (q (q (q (q (q (q (q (q (w 0x12b62238b3a83f7 0x7ec26983c516fe 0x7ee04784c5089a 0x744171843915c1) (w 0x13ec27b81eb004e 0x1c2433f88fd0ba2 0x14661c985f70e1e 0x370438ecb3f0bd5)) (q (w 0xedc2638519158e 0x20cc49983a7079a 0x5b464889870726 0x272c2278dcd05f6) (w 0x13140c383e7089a 0x146611a880b011e 0x306407189050ed9 0x1684148815d05c2))) (q (q (w 0x5b464883f7088e 0x288c3a4867f0d32 0x272c2278dcd05f6 0x8d41f3808f089a) (w 0x1ac404587d88e3f 0xedc5ac8439126e 0x14646df84d30e3e 0xbec0fd880b05da)) (q (w 0x272c1f3844f1b9a 0x13140c3816d089a 0x1c7411a8c91011e 0x13140c3871f079a) (w 0x14642698dbf1016 0x113c6e682fb03f6 0x23c22689cb07ce 0x8d4176816d1922)))) (q (q (q (w 0x8d4648808f082e 0x1f6426384aa82db 0x288c39e88e7168a 0xfdc17d8dbf0712) (w 0xed46e6898707f6 0x202c4e583e7089e 0x3244226816d052a 0x324420b8235011e)) (q (w 0x31dc0b6c08f046a 0x372c1e5898683f7 0x5b4047841d046b 0x36fa255c1fb1922) (w 0x12ac4058d5903be 0x272c23a82ed09ae 0x324424b8dc1061a 0x77e0fd808f02da))) (q (q (w 0x5b4176c3cb1685 0x32440ef8be309aa 0x5b404784bf03f6 0x261c2238daa83bf) (w 0x324426083cb1376 0x23c0b6849703be 0x17dc4ff430d83f6 0x23c25f830c8957)) (q (w 0x13040b6430d82da 0x1a9c5a24519811e 0x26ec63a838905f6 0xf9c0b6808f089e) (w 0x36fc0fd8c911396 0x202c17684c709a2 0x77c0b68519046a 0x12fc0fd8c91061a))))) (q (q (q (q (w 0x23c226816d011e 0x20a20efc17f02db 0x36e446441fb83ba 0x2722176c8c50f92) (w 0x23c0b681b3030e 0x113c0fd8a13107e 0x103431141fb811e 0x211c42887751086)) (q (w 0x2652186c85310b2 0x6cc0c38c5b1a16 0x7ea1f3c08f02da 0x356a0fdc16d06d2) (w 0x5b40fd8b7102fe 0x29ba0bfc08f098a 0x13140bf843503be 0xcf4514417f811e))) (q (q (w 0xda441741df94ea 0x5720bfc16d02fe 0x7ee0b6808f06d2 0x27041a5836310dd) (w 0x9ec4c2433d82da 0x2ffc6018695081a 0x14662fb899506ea 0x2b7a353c1a10ed1)) (q (w 0x35d437a46b18a96 0x2de422389088e3b 0x113c54682fb03be 0x2a240ee8a8b011e) (w 0x174451184fb1b86 0x674560869311fa 0x113c54682fb0bee 0x2a240ee8a8b011e)))) (q (q (q (w 0x30e442341df94ea 0x3444438471f83ba 0x297440a47558bee 0x2b7c6e3475f92da) (w 0x16bc1eb87550ebe 0x267c2f289950b62 0x17441a584750d22 0x674560869311fa)) (q (w 0x125c53a84991482 0x31dc54482fb0bee 0x1c7c047844f18ea 0x1ac46e3475582fe) (w 0xbec0ce875503be 0x125c2278c751512 0x31dc04784991482 0x14620bfc17f0e3e))) (q (q (w 0x61c1a589951802 0x1466047816d0372 0x281c2b685a9187d 0x278c28485070b9e) (w 0x1a4c34a8b6d11fa 0x225413d8a9b081a 0x209444188bf0f1a 0xf9c28c88db11a2)) (q (w 0x5b40dc81870bee 0x10346334509811e 0x1e3c3e5827b1536 0x1f343e987c10ed6) (w 0x6740d3876a8d63 0x6dc41a8ac08e3f 0x5b40ee808f030e 0x1d7e1b4816c8eab)))))) (q (q (q (q (q (w 0x316c466837b1141 0x1f6667b85a51806 0x1f2429d84fd0955 0x27cc1a58d0b0f96) (w 0x2f7c53f44ab8fb2 0x1e223ecc16d02fe 0xe9c3c2878d13d6 0x272434c8a6d120a)) (q (w 0x1f641f38a230e92 0x6e441a838f05da 0x23c0c381b3036e 0x7ec0bf816d03ba) (w 0x2a14040803285db 0x12aa019c16d011e 0x11d41ec80330e3e 0x77441a884118ea))) (q (q (w 0xf2c24c816d14da 0x1314227838f046a 0x5fc0ee808f05da 0xe3c28d403383f6) (w 0x23544cf85e50a72 0xd2c3aa837b0d22 0x1f4462e878b1426 0x17dc0d981b70372)) (q (w 0x7ec0bf816d011e 0x23740ee88571146 0x20fa11ac033119e 0x8d426283cb14da) (w 0x5fc0b6808f0066 0x5b4536883a8067 0x288c41b42358b1e 0x296c1bc869311fa)))) (q (q (q (w 0x8d43af883f0bee 0x6e41c783c5106a 0x125c262844f030e 0x5fc0b681dd011e) (w 0x1e3a019c03303f6 0x69c3d542358d4e 0xf5c68242ed8f0e 0x29dc0fd84d502fe)) (q (w 0xed40b683fb130e 0xce019808f02fe 0x11c4223817d07f1 0x122c262816d08d6) (w 0xcc0bf808f0766 0x224425488a08067 0x5fe0eb8d8282fb 0x21a4437834b14b9))) (q (q (w 0xca1bdc7bd10ce 0x2ccc019c08f089a 0xf163af882e871f 0x100413d8c671535) (w 0x23f45c743e78066 0x17dc34786930cee 0x12a6227808e87f3 0xf9c4678aad1181)) (q (w 0x17dc13d8b6d1882 0x40c41a80330802 0x105c01944ab83ba 0x12aa353c08f0b1f) (w 0x163c1e244ab834e 0xd2c3c7458f811e 0x1a64482837705ea 0x10042fb8a610e4e))))) (q (q (q (q (w 0xca393c27b0066 0x23a3a4c08f0986 0x2bc23aac03311be 0x30323afc08f0916) (w 0x10943e687870342 0xcc0478475091e 0x342c09d816a8fb3 0xf5417685b70662)) (q (w 0x316c3ec844f084a 0x214c46a88d305ee 0x5b40ee808f0ebe 0x1d242c781fb0066) (w 0xbb421188d685db 0x1ac2176c033011e 0x6e40db81b30a32 0x14662af808f02da))) (q (q (w 0x146446787270f15 0x77441a8187061a 0x5b40dc81b70366 0x5b41b1855f011e) (w 0xf9c3d6430d85da 0x1dda1f3c789119a 0x1784530833904f6 0x1cfc3a2899f13c6)) (q (w 0x10042fb85a50b9e 0xf9a28cc53b0066 0x215446c82f70952 0xcb443343e783ba) (w 0xcb60ee88510f0a 0x17de0ee84a91069 0xcb62fb85190659 0x14662c78965011d)))) (q (q (q (w 0x21b43e881a10c45 0x4ec19688cf0f16 0x10941f385190296 0x23c1c789550856) (w 0x163c019840102da 0xc3617681fb061a 0x6dc3e985090f61 0x157c0b6808f0366)) (q (w 0xcb60ee885905ee 0x1e3454d83f90955 0x23c25487b1084a 0x216446e82f70066) (w 0x135c46d886f03ba 0xf9e17681fb061a 0xcb41f3814b0a31 0xbb42c7816d071e))) (q (q (w 0x7ee18688dd03f6 0x12344aa843514f9 0x163c019808f03f6 0x7ee047844d0d4e) (w 0xbb60d38aad1b85 0x1d2457881df1b8d 0x77e52081fb011e 0xf4c4188baf05d9)) (q (w 0xcc04783c9084a 0x6cc5788dc703f6 0x2a240b6808f03be 0x10940d3883083bf) (w 0xbec019808f0b6e 0x29d419c81dd1516 0x2a340ef817d1512 0x23c2268a0b071e))))))) (q (q (q (q (q (q (w 0x16da0efc75502fb 0x21b43de886b067a 0x280446d42ed942a 0xbb442c87d310de) (w 0xf4c29a871f044e 0x47409d83c9084a 0x5b4047874912ca 0xe3c0be81fb0066)) (q (w 0xbb60ee883503be 0xba2060c0c101b5 0x1ebc2d281fb106a 0x1eb40ee8799053a) (w 0x77c17687b10f36 0x5b41b182c902fa 0x36e047844f0d4e 0xca0b6c3d30a61))) (q (q (w 0x5f606d808f14fa 0x23c0fd8d750789 0x36c246817c83bb 0x105c0ee83c5011e) (w 0x8d2019c08f0066 0x6743de408f8e3e 0x17ec46b40db8f36 0x306c452417d8c06)) (q (w 0x77e6b4889c83bb 0x23520fdc0331a29 0x1daa11ac5fb0bfa 0x1faa164c197031a) (w 0xba63f187e11572 0xbb6019812d08c5 0x1f92186c06d0f19 0x22ac3d18c85018e)))) (q (q (q (w 0x364c44340c79096 0xcf60cd88aa865b 0xe3e44381ad0ef5 0x29721e2c1ad0ef9) (w 0x1f9419c8aab0282 0x22b444b88ab190a 0xfe60cd87e287cf 0x1f0a19ec33d0fd5)) (q (w 0x1e3a254c7e3031a 0x1bcc3dd44ab8326 0x142601987d10f1e 0x149c415831514b9) (w 0x2454522875b0e9e 0x14ec2fe8c990eca 0xce40ef43158066 0x14665c8875683bf))) (q (q (w 0xcc44f81df0812 0x221419687b883bf 0x2ad22c7c4af112a 0x146452e45f78066) (w 0xce40cd87ed0812 0x12bc2fb833d0066 0x1a9e58a87468a33 0x1ac60198d1318e1)) (q (w 0x38c47546f38246 0x2e2a38fc0331936 0x69c3bf47278066 0x1ac239fcda70f46) (w 0x12943444745825a 0x1d1e1fc88968d13 0x21223a4c3d7142d 0xf443a9475586ca))))) (q (q (q (q (w 0x4bc2d786888eaf 0xba435884a312d2 0xcc3f385810eca 0x4b42ef82ec85d3) (w 0xf2c56587568bbf 0x1d7e19c8d268d13 0xc523dcc3390d61 0xcc56243158752)) (q (w 0xc7436685e28fb3 0x1bce1a086f28d9b 0xbe617c81ed05c5 0x226c355838b0761) (w 0x15042d88a1703b6 0x17942f184050a72 0x267c35c8b89154e 0x17e458187650d32))) (q (q (w 0x2264439851f08ea 0xcc19c88851012 0xec6451889f046a 0x50652e81411055) (w 0xaa355c6851331 0x20be019880b86d2 0x20c64178c8f0f71 0x20c2255c18d0955)) (q (w 0x244c58348318c02 0x1e843e18303033a 0x113c23a88311146 0x1264019844d0c02) (w 0xd9c69586609063 0x15d413884fb0b1e 0x163e01988930ea6 0x221c2c78b0d0ebd)))) (q (q (q (w 0x25fc1eb83d108ea 0x163e01988310e92 0x1fc43f2833905d1 0x25fc3dc812d105e) (w 0x20c42c7874908ea 0xf9e28c83e685d3 0x1fc46d6819b1601 0xbdc33045199162)) (q (w 0xfe41b388490b1f 0x15d413884fb152e 0xcc45184750ea6 0x221444b833903be) (w 0xf5c1e8847505d2 0x77e418874912fe 0x1e7c3af81ab068d 0xba6019897f110e))) (q (q (w 0xf9a1a3cb771159 0x114436482e91016 0xf4423a874903be 0x77e019883112fe) (w 0x2c0c4cf851b0ebd 0x22aa174c03312fe 0x230218ac8ad062a 0x2ae401988cb0bba)) (q (w 0xce43ec4315862a 0x146c18a88d5119e 0x1ec0ea431592fe 0x168c0c2859b00ea) (w 0xf1436685e3023a 0x1a144cf818707f2 0x225c19c8b03156a 0x112421c82e9062a)))))) (q (q (q (q (q (w 0x25fc2698b590856 0x10e40bf42e98066 0x61459a807500f6 0x1ac455a811d071e) (w 0xce4443897f08ea 0xc560d780f30066 0x1f841968dad1601 0x25fc23a8887062a)) (q (w 0x28d46ae43158066 0xe3e01988a9115a 0x1d4120823b0a69 0x6143c38b5d06d2) (w 0x6b42d785e5094a 0x21f44cf8969023a 0x1d943588ab50946 0x147c18785531606))) (q (q (w 0xce44bf838f0066 0x23542a988b0871f 0x6bc079851b071e 0x1f920d7c45508ea) (w 0xcc28c438f8e8a 0xe3e19c838e878b 0x17745818dad0fd9 0x146c1c787331b2e)) (q (w 0x6bc019897f078a 0xf5c1e88475062a 0xec20d7c4550796 0x11d417481af0a36) (w 0x20c41eb83d1093e 0x362442541af83be 0xce409681930e3e 0x25fc44b87e50f46)))) (q (q (q (w 0x2ad20efc03308a2 0x114441781df1a92 0x20c423a897f035e 0x102444f41af8066) (w 0xea456341df910a 0x35cc47e8a5285d3 0x6741ba868f0d26 0x11d44e086070606)) (q (w 0xcc0ee87d3114a 0x113c24c88dd0f62 0x163a0eec1af089a 0xd9c2ba885909f6) (w 0x2aaa18ac03311ba 0xe3e019819b15b6 0x1fcc18a855311ad 0x225446883a9071e))) (q (q (w 0xc5645288b312fe 0x1d242a9851b11ad 0xf4444a8475062a 0x7740d783d71166) (w 0x114459887b0862b 0x774459831508ea 0x24520d7c033035e 0x35fc3e241dd8066)) (q (w 0x1f140c687e4862b 0x2aac3f2438f9b22 0x25a425b88ab190a 0xcc58187651356) (w 0xf1617f86168763 0xf9e01986a70f89 0xc72252cc130a35 0x26cc1d84519991e))))) (q (q (q (q (w 0xbdc56f43b1871e 0x285c1d888a31092 0xda41b2838f1046 0xac1eb83d108ea) (w 0x127401981af092e 0xc5444343b1835e 0x2c0c24b89ab1156 0xc560d7803308ea)) (q (w 0x34c42a981a50f99 0xc542c7c033156a 0xc561d88c9d08ea 0x10ac53d8aed1529) (w 0xf9c4548123066e 0x327445887c5115a 0xc543a4858f0066 0x125c1d88c9d08ea))) (q (q (w 0xbdc3aa4315835e 0x1b9c015869906ea 0x1f0c0d28337096e 0x125c18a88a3112e) (w 0xec464e81af08ea 0xc560d7849d0066 0xd941b4838f018d 0xcc228844d0056)) (q (w 0xd6c12b8752818f 0x1a0c26989a30596 0x6bc2dd8681061e 0xec618a83d707a2) (w 0x12d469884091a8d 0xf9e019860d096e 0x323c28c8b3708c5 0x1b6c4ba86e70c4e)))) (q (q (q (w 0xf9c01583690066 0x31c22883b108c7 0xc542dd86810662 0x31e0198475035e) (w 0x67c54b82710ead 0xcc444b84750f86 0x11340d785bb0d02 0xcc18a84510f42)) (q (w 0xbd46c488488763 0x163e3738699173e 0xcc423a8981096e 0x67c0d785bb0d02) (w 0x225c22887a10f86 0xcc18a844d018e 0x1a1a063c1af093a 0xb2c18f859d184e))) (q (q (w 0x14d44f38c8b044e 0xcc42dd89630a2e 0xe920cfc0330246 0x1a94202838b09fe) (w 0xddc1ba8b47020e 0x3540cf88ad14ae 0x1a3c31f815b01a6 0x22a4091819d1ae6)) (q (w 0x203444387a30f8a 0x16ec22688a710ea 0x34e019833108a2 0x13c0c28187152d) (w 0x984146823b00ea 0x10ac22485df0ae2 0x315411382cb0b3a 0x14c429a89e704e2)))))))) (q (q (q (q (q (q (q (w 0xc3c4b18ce90a2e 0x118c01983310b76 0xcc422885bb01a6 0x163c1f340d38066) (w 0x11443d083310762 0xf5c1e580d3112e 0x1d242dd868107a2 0x113423a81af018e)) (q (w 0x6bc24e8033062a 0x35601989c2818f 0x41e300860711b9 0x210c4ba8acf0d65) (w 0x9c45608aa90d1e 0xc0c01984750eae 0x246c5548d1a833f 0xd7c3ab827101aa))) (q (q (w 0x67a0d7c033020e 0x1ef4436879b01b6 0x67e42e886710de 0x12ac284819d0f21) (w 0x2b441af81af09f6 0x113c0cf810706c6 0x67e24f80c7097e 0x2d640d7c4c705d1)) (q (w 0x1f643a7842b13d2 0x1ef4434834b06f6 0x41c42e886710de 0xc560198b4885d3) (w 0x31c174836102b9 0x67e24f819f08ea 0x12ac3c8819d0f65 0xdee260849e85d3)))) (q (q (q (w 0xe962fc82f71651 0x5e21d8c0331086 0x24ec13887771a6a 0x4842fc89c30c9a) (w 0x21741d883670fba 0xec601987bd0696 0xf641d8844f01b5 0x31c437849f07a2)) (q (w 0x41c063886d06f6 0x36c32c815c81b7 0x127c0cf83d70796 0x57622782e881b7) (w 0x228c1af83a51091 0x217c45281070066 0x67e06d87c3018e 0x67c0c683630fc5))) (q (q (w 0x36c3e180c710be 0x1b8a06dc49f089a 0xd8442f419f8816 0x67e019819e86f7) (w 0x21841d2c73310dd 0xda43ee43b18932 0x126443083b10336 0xdec1b080c701b6)) (q (w 0xa2c5ee40db818e 0xcc015437b8512 0x340206dc0db0763 0x7f427c43e783ea) (w 0xd1c45944638732 0x67e0cc819e868f 0x36a24fc1970fed 0x69464344ab892e))))) (q (q (q (q (w 0x12743de44c190c2 0x328a260c4750982 0x1e6c373833105ea 0x11d422884b70d02) (w 0xcc43087bd034a 0x12742dd897d1086 0x31c25580db0982 0x12ae019898881b7)) (q (w 0x20a2260c0331551 0x6843b644f986c2 0xd8401545098f66 0x36e01980db0057) (w 0x1fc2015c0330055 0x1f6a2c7c8b10336 0x2ada2eec84b0336 0x1dc43f5463f8066))) (q (q (w 0x12962a484a48cb3 0x36c353c0331b11 0xb26164850881b7 0x19c284c1eb04dd) (w 0xde40bd82e304e2 0xcc34c893b0cfe 0x5de01981768d63 0x12ea0bdc03302f5)) (q (w 0xcc25b44bb8066 0x5e60198178896f 0x1192359c0331281 0xcc23044658066) (w 0x12e601984b888c3 0x119a25ac0330969 0xcc4a644678066 0xfbe01983ee8d9b)))) (q (q (q (w 0xfaa1f6c03307d9 0xcc1f943eb8066 0x1b8e01989e087e7 0x2afa3a2c03311f5) (w 0xcc4bd47498066 0x1d7e0198a988eab 0x2b4a3b8c0331565 0xcc59647b98066)) (q (w 0x202e0198ab08fb3 0x2c0a2fcc0330bf1 0xcc3b248318066 0x20de0198b1a8ecb) (w 0x2c9a1c8c0330721 0xcc589483b8066 0x207e019881e9083 0x292a460c0331239))) (q (q (w 0xcc50648df8066 0x23ae019892c91cf 0xc12280c0330a01 0xcc48543058066) (w 0x24160198c2291f7 0x240a485c0331815 0xcc5c949038066 0x244e0198a7a921f)) (q (w 0x2c3a48ac0331731 0xcc640491b8066 0x24b60198c6e923b 0x2a52021c0330085) (w 0xcc64649418066 0x25560198c98929b 0x2402328c0330ca1 0xcc40949018066)))))) (q (q (q (q (q (w 0x1cee019873a9027 0x34ca10cc0330431 0xcc38c49658066 0x25be0198bd88e33) (w 0x312a4bdc03315d1 0xcc6ae49858066 0x26660198d629313 0x2c12330c0330cc1)) (q (w 0xcc5df49bb8066 0x3fe01980fe937b 0x2bfa390c0330e41 0xcc6c049bf8066) (w 0x27260198a309387 0x15ea019c03312ed 0x324a2a6c54d1596 0x5ea4bbc17711e2))) (q (q (w 0x23a40bc49cb80da 0xff24e7c11f147e 0xf0436249d380f2 0x10e27d80428d8b) (w 0x21524f0c11f02f1 0x2c434e49e786ca 0x10dc56a4445888a 0x26a64d484b88d3b)) (q (w 0x96634182591591 0x37c08480b102ed 0x27be0ee86da8163 0x27ce3f783691079) (w 0x24ec2fc49ff8336 0x281e24d8cd49403 0x2c5c3e7818d13e5 0x20c24ffc9ff115e)))) (q (q (q (w 0x45c0564a0b933e 0x17e2506c06102ce 0x65c4f94a138d32 0x59a4f9c9ff0f12) (w 0x121a4ffc0590272 0x92c30f4a158dae 0x16445b984669447 0x15c62b887f09453)) (q (w 0x151a365c6cb08cd 0x11340834a2d9a1e 0x24ec0bc410792fe 0x183464546bb8d76) (w 0x183430588ac92ff 0x6a41e58bb08c17 0xf2c4ce891c9463 0x24ec5d8849d0922))) (q (q (w 0x28c41c484e50df2 0x22a408388af0992 0x15d42ea84fb179e 0x1be6226860b0832) (w 0x166c5478c170fad 0x175408386f9180a 0x182c20c85750a2e 0xf2c66446f9889a)) (q (w 0x1be40838bb106d6 0x15ec2ba84d30baa 0x22ac3f28419179e 0xc3c226860b0c1a) (w 0x1aba187c44d1296 0x145c1b4828d182e 0x15ec2ba830f0baa 0x182c08384190aaa))))) (q (q (q (q (w 0xd4c4bf430f889a 0xd4608383510bda 0xed434482630519 0xd444be830f1466) (w 0x15ec2ba85d50a2e 0x113430584190aaa 0x9a44b8430f820e 0x125c41985550af6)) (q (w 0x26cc64e841d1046 0xd42187c107061e 0x183445443518a2e 0x1f5e30688aa8df3) (w 0x17c45238c1712fd 0xa74434499d820e 0x28d630688ae9463 0x20ca51fc6071899))) (q (q (w 0x32742aa857b0142 0xc3c2628107089a 0x41c1b78c9c9483 0x2672520c44d1482) (w 0x182c68181070aaa 0x267652089b3061e 0xc3c210841f0c15 0x292e14383b09483)) (q (w 0xc3c520899d0ea6 0x29044ce84970c16 0x113464e430f820e 0xc3c3068886933b) (w 0xcbc203877e9483 0x119c21f84b10702 0xadc66b83171056 0xa1c140867512fe)))) (q (q (q (w 0x8a42a383b10e26 0x1c1c3958bfb189e 0x1bdc37886b90eb6 0x171c08385db09ca) (w 0xea4305855f1366 0xc5e26e84c91482 0x183c69b842f08cd 0x8a42a387110e2a)) (q (w 0x1c1c62781cb0456 0xea437b86f10eb6 0x10bc1508a28880f 0x8ac1148a2c885f) (w 0xc7c676882a8963 0x1c34313875b0ceb 0x10bc2588c4f0e1e 0x162a378c3a90bb6))) (q (q (w 0x1c2436789ed0886 0x12c44d08c4f085a 0x1bc4098812f0c1e 0xe2c1c6840711ca) (w 0x176c26e831706fa 0x2904305855f020e 0x110c39643178992 0x1c244f6845b16d6)) (q (w 0x1834453438d8a46 0x4c41158674880f 0x4be097842e8263 0x10b4233838d08c1) (w 0x4bc30e87390d4a 0x139400f838b0262 0x1d6c47188e509ce 0x1c24386862714c6))))))) (q (q (q (q (q (q (w 0x145c18b85230e1e 0x15ec2ba84fb0baa 0x41c2ed84c90aaa 0x101c4d985c70c16) (w 0x2ec2097ca410752 0x4bc51a85bb018e 0x26cc18781071302 0x12443a040c78c16)) (q (w 0x26cc08387d7018e 0x1352063c6f90c16 0x17b4298898101a6 0x11d424e83cb0922) (w 0x15244b187410baa 0x26cc1878107018e 0x17541a840c78c16 0x155430589b30aea))) (q (q (w 0x182c08380c712fa 0x182c4d981071a76 0xa142f3897e818f 0x182c4d981070502) (w 0x34c4fe857681a7 0x31c1e883b107a6 0x31e08389b30c16 0x138441140d38846)) (q (w 0x41c063844d01a6 0x4c630388c6825f 0x4c42898c17147d 0x31c22680d3025e) (w 0x15d408385f1148e 0x125c083855501a6 0x3372069c0c7020e 0x34c4ce41078372)))) (q (q (q (w 0x108c2ba40c7818e 0xfbc4d687f681a7 0x4c635d83ee825f 0x250a187c5570cb5) (w 0x2a8a18bc12d0d96 0x205c3e2435183ba 0x217a1c6c0c710c2 0x304a203c99912ee)) (q (w 0xf24298442f8a92 0x1a2412985f08c17 0x12e232dc557144a 0x64c38f467588ea) (w 0x1aee4f188368d13 0x1bca367c27b0ad9 0x19a4117447f88fe 0x119c1228041075e))) (q (q (w 0x189c3ad8321063a 0x4b42c887310e5e 0x1bc648f88308cd3 0x1bce0e581cf0a51) (w 0x1bde03e802f0155 0x2bc237cca83106d 0x11e425b47098932 0x175c169830a8e1b)) (q (w 0x67e1d4819e85a7 0x15f2185c09b1a51 0x35c0b345d78a26 0xb3e1678c468e1f) (w 0x2c42389ca45106d 0x17f629d85fd03ba 0x186238ac49719e9 0xb7c17182bb0166))))) (q (q (q (q (w 0x9d434c867f06ea 0x1c7e1a885f904f2 0x12ea30cc2bb0c31 0x1704340472d8812) (w 0x1f5e13d8d608e5f 0x1ede2d185390f6d 0x1c22471c21316bd 0xb64275491f837a)) (q (w 0x25fe38583fc92fb 0x11ba37cc3a90df1 0x119a195c5950656 0x282c2f245958752) (w 0x26660c380d49303 0x281249fc0c7127d 0xc7c01c80170452 0x1d94312884102f2))) (q (q (w 0x186a4cec8310d0a 0x23845ed80370036 0x26ce24b8b70935b 0x2b32097c06d025d) (w 0x1a924fec68f0e7a 0x12144874a0b880a 0x1d4c2624a298bfe 0x92c1618a048ea7)) (q (w 0x2c40848211002a 0x8460bd810b06f2 0x246a161c3391301 0x9dc1e2491b8b4a) (w 0xf161bb837504e6 0xfea4c0c4111341 0x2540854a058796 0x28b60c68816812b)))) (q (q (q (w 0x1b62108c21106e9 0x20c2080c0fb0202 0x1c4c2944a35818e 0x28fe17b886c8e27) (w 0x24fa520c0c706a1 0x21a249fc85f0952 0x2772529c89f025a 0x20ea4eec1e30aae)) (q (w 0x265c5834a57853a 0x148c43d499798e6 0x198252dc37f0706 0x29b617b8a61818e) (w 0x236427e836510aa 0x107c07f88ae94eb 0x29d4462839307fa 0x20c4f988d905ee))) (q (q (w 0x23161b28855018e 0xecc07189bf1141 0x106c1fd84510f5a 0x31c04189f3118a) (w 0xd84435836510aa 0x8f2462c3690fde 0x9bc5e282550a5a 0x15f42bd8393043e)) (q (w 0x87e5f383fb07fa 0x23144698421050e 0x956041836506c2 0x104c460452d8762) (w 0x27cc22688af0c12 0x279a462c52d0f12 0x236413d883d0982 0x27cc2968789118a)))))) (q (q (q (w 0xbd422887ac8a5b 0x21542fc8699160e 0x19ea462c9f306ce 0x114445787ad05ea) (w 0x215446287ef089a 0x1eb641e833906ca 0xb0c2f084430b69 0x23160ee874f0672)) (q (w 0x14ca4f3cbb5115d 0x17da299c5f104a6 0x236c24d88af13e6 0x31c43589c70672) (w 0x31c4f980d508ea 0x316458588ae94eb 0x14e42b684010812 0x1c6c19889c70be2))) (q (q (w 0x1c9c0ee80d511b6 0x31c43589f31122 0x22ba296c52d14ea 0xbc40ed8b17135a) (w 0x22be40e88bb10fe 0xc4c30b8ccb0fb1 0xe9c45783750666 0x4a409284710f9e)) (w 0x22ec43f811d023e 0x20bc3f789f3103a 0x1d9435c81dd0d1e 0x8af818e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(21,187),(22,1040418382992457758),(25,38689205310399632244293664),(33,8596691698436079353873),(47,76472675437228434505547921),(71,85772108693537),(74,693270904813916180415372247057),(88,86448526531346436739768339),(91,282270278373146871828672757766),(94,8117414157133615882380),(96,116010557571221),(99,129),(101,120960977551507),(102,39216688545572549826014866463673000076),(105,132506990739681),(106,70372771102752),(109,133605495619790),(116,14462490561363849658374),(117,716156463526002742),(119,932325396946477086),(120,1441220604195110944),(127,4722911480553474031648),(128,1080964526017429616),(131,123709823377553),(151,24181431311140196295327761),(152,24181431311140196295327758),(154,1825580289944514897476308764278790),(158,707150362641645626),(160,309519165923766794971609792538),(169,981886983952629915),(170,139103993290962),(174,123705662603297),(182,129207784579274),(187,1288047087694594070),(188,1288047087694594062),(189,1288047087694561294),(190,138554572284025),(191,129202415288454),(192,1121528813870399654),(193,11585118260682304167978),(196,8855148809893817745441),(207,316944992401814773203051208721),(209,13651113095330338922551),(212,132505044336838),(215,109416162059945487457017935),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,911232676960712175905661231149),(237,14905419600110310195234),(238,3383424),(239,8855419053355559501905),(240,1117025214511497424),(242,9187577560622870315190),(244,130306088231110),(248,1324087979945549830),(249,1324114368224616454),(251,1044962120432017577),(253,74960116142588953004081182),(256,819750800968704134),(257,57491443542417847953778846112267059206),(258,1035927981128999046),(262,139103993348315),(264,29233222134318968870970959371553380270423580786698),(268,4722722284834474082321),(271,4888575760105169463970026289766542),(278,1751932143837470730),(279,1342130966025822218),(280,1058466322915647630),(282,136355549028477),(285,837765199746654346),(286,1053944578930204810),(287,1053944579064422538),(298,1089984921022374002),(300,1121528813870252205),(301,5111711970866114490478215791067284),(305,71335294263840300300902575),(318,277328793864097631546246447120),(327,1080965627274182828),(330,1117025214511317199),(337,11289668611578937106450),(338,11289920815357093109778),(340,571983915489858026226276548746),(342,1139547609687875765),(343,133605830877331),(345,837769598330101906),(346,1089973376620322962),(353,576529479028670523),(355,126034796609696959604080660),(356,86871888756769),(358,134702188298408),(359,136904768463029),(361,134702591033512),(372,86871888822305),(374,12765561280206010277919),(380,11437526317883373985814),(386,4464634540575601328160),(387,614054529363309102598229131288),(389,63172277740117775260721295),(390,9297807599670978142223),(391,1139543211641249949),(394,70372771168288),(395,27506087995559712257204238),(402,851278747542053002),(403,9335115471767922434203),(404,1657386792259280913),(405,9039999091788108751027),(406,1008919576832491553),(407,1787984033285210178),(414,1053965468711075873),(419,9298240005718076661856),(422,2515266397298923014271456770277404),(424,70372502667296),(439,1139543212312764623),(445,8892168412026620747834),(451,1769969634775728194),(454,96722330548270654896406560),(455,123155906789409),(456,100957333674368742474727496),(459,1040445326933483655),(466,9297996736012726255648),(469,132506923630817),(471,1486246156383641610),(472,174),(482,7870367246532081557994390608412689),(496,1058466873409667279),(499,1121523314097250473),(501,1504246261309063238),(502,12322785372643846045710),(503,1504246261309063182),(504,30225285546889652440727562),(505,1504245711217672206),(506,8523413689381267292294),(508,981871586695659553),(515,86446239720617418101612566),(535,1139543212648177852),(536,1522266157712302098),(537,1522279351851835410),(541,1094495670428459155),(546,2028471238975573999544143318171654),(560,1558296054712647754),(561,127008761045127),(562,1558296054712582170),(563,1558295504352788506),(564,1612398074918617126),(575,8965694149300729634845),(591,1288072926217846801),(592,6774938898422957770335480774737990),(593,563013731606028348),(594,9335169526511544615100),(595,316941969902744220258676195350),(596,981871590655082529),(597,3440768),(598,1135040711928586439),(600,20605305834445074782220036534379364358),(601,2974031),(602,1585337444088905808),(603,1585337444088905760),(604,12987084341976316379168),(605,1585337444088807456),(606,9335169526511208620205),(608,66524144861216),(613,194620672491619),(614,194621209395299),(615,1441220604195176496),(617,15705358563),(618,16242229475),(619,16242262243),(625,7674759853358191853704),(629,891425031574052344718489354278),(632,8523413684433464967302),(636,12550848566),(640,576524531696156754),(644,792729753094307879),(645,931039717589282765553613455432),(646,2028404386284037923462673126735878),(647,117570471193471488694116358),(652,94906506713487256108621874),(653,1117025214578606288),(661,120960977617103),(662,1089973372056379440),(665,9335115480016877224109),(673,33853944816827836330737698),(674,307042076882518938999410982946),(675,1639378441600868396),(678,1085496716772851885),(681,62128917282895),(684,16174653585),(696,9335137963375833579550),(705,132502963200081),(711,1117015863494377505),(714,12765628834200420999194),(715,134156727894235),(719,9003105606938620502163),(726,132502963167313),(730,13724918087124272185396),(731,4612231017208245321760),(732,13724936103172250435636),(738,9298276039463032750258),(745,17780452892579304667063722362439794722),(747,1085494517749383337),(750,1008906382692761633),(751,27808651527886044909617183),(755,1139547610761887925),(756,132506923581647),(763,70375254491168),(764,3539072),(766,563013732679901244),(770,12987052816778052313120),(773,129758144512209),(775,14351864145614343323654),(776,37783101309053563100954672),(777,14499438098204019736582),(778,11806492734449621663761),(779,14315123789751604543522),(780,2312442301262406305528384630046738),(781,14942159955973048975366),(782,15089733908562725388294),(783,15089887040847405711394),(784,3449143),(785,37783101309046964621672465),(786,3514655),(787,3547451),(788,1139539913106604205),(791,193138594659002634868287946758),(792,3481873),(793,2914887322415409610766),(795,3449113),(796,3514649),(797,11806492698165737947153),(798,3318043),(799,576511335945879578),(800,3547421),(801,3383583),(805,1117015865104793657),(806,4722722284834474115089),(807,14499591230488700059682),(808,563012083009732650),(809,14794739135668052885538),(810,3187043),(811,3186983),(812,8634058098081557733406),(813,1139543212648317101),(816,70376865202232),(817,3219787),(818,262473513392650549699564290058),(820,2332739577330310856690096788619295),(821,8634058074443668545626),(822,3186995),(825,3350835),(826,12987503193784427610144),(827,3383607),(829,53330340937759),(831,3547447),(832,16980541628),(833,1121528814205984976),(834,3416379),(836,4722636729085937795097),(837,2515266397298923009767857142906908),(838,80273610948675),(844,3547457),(845,3285329),(846,1040451924338589843),(847,3285353),(848,139104597410001),(849,1824012830304174146),(850,1837523629186285634),(851,183),(853,1032515439619671655611281924127),(854,4206317070399232958482),(855,1139544862318100653),(856,8782716688778993129001801920798742),(857,1585329197751148561),(858,3383631),(859,3481935),(860,3514703),(861,3022976),(863,1035908187906162790),(864,3187027),(866,73148092692946082948235378),(868,1121528813870358736),(869,1292583126337929242),(870,1855549573440340000),(871,13577380161132188794897),(872,75264524642109965081100456),(873,307039356319764441765111152668),(876,1080944184179867760),(881,576478346570022926),(882,702641815480746012),(884,1116972981198831736),(887,1896072624640639046),(888,576524531696025650),(889,199018785882147),(890,1139547061408850145),(891,62870636662092568835793031),(892,4722852930459380867114),(895,1053922586415644778),(898,2974017),(899,3416427),(900,132506251952285),(901,100067437764751),(902,12987084357369814802464),(903,66496823744058005826723980),(905,576519582752784426),(906,139103321661585),(908,16926990841650492131713038),(910,1139547060939006171),(911,21269960407058144420950095176262762528),(912,4722911480553876881456),(913,4722803375466290036753),(914,1139547061408899297),(915,68723436552224),(916,3383667),(917,3416435),(918,12987084350772744937504),(919,139104932561077),(921,68725987041312),(923,1855553423341944936),(925,576493741612023834),(927,123155504037921),(928,1139547611097432272),(929,114363102478407),(930,38687692479194765440761870),(931,1008926173902356513),(932,16926990841650492131688462),(933,9150679567226556440774),(934,4722803382063359827990),(936,1040455772629491847),(937,1085491219214500000),(938,37781108803954884980383758),(939,16175046832),(940,940873120095320660024565923891),(941,3514715),(942,297140974715045566830726365236),(943,1585329197751205905),(944,7626800096939074717809861051875424),(945,1139547611231781084),(946,3506304),(947,117269494108169190139822114),(952,68727597850680),(953,57128644878783260614418486),(970,986402131404865678),(982,9187568490194314084411),(987,931042139757982528365619109949),(988,10551803340134145040406),(1003,13577366650333239713809),(1004,576491542320398358),(1018,1062978718233125003),(1019,10551893412126692425745),(1021,819735405792378934),(1023,837749804301860922),(1025,6715331001493094449206),(1027,927821796849270862),(1029,70376865300536),(1031,98416425255046),(1033,68725986754589),(1035,11806492700365767835677),(1037,15089999657227509891106),(1039,38690238400125353480118301),(1041,1139547061341700304),(1043,1135006073687965820),(1045,12765628834750780792858),(1047,159),(1048,3408000),(1049,15503843470),(1050,136351656902713),(1051,3473536),(1052,37782510941179011878223904),(1053,576493191252230170),(1056,576478346570055702),(1111,2698689653895653442262755219920304539693285403),(1120,70375254392864),(1122,921066079466777105720622407732),(1135,68723436568618),(1136,12322934001327489499206),(1137,2271889873848535090615370587144226),(1138,196819561537571),(1139,563012083009781840),(1140,2629919),(1141,4722884455657577693222),(1142,9150621011627119288416),(1143,136351858475181),(1144,10551947470165694996502),(1145,708176663915671796788658708502),(1146,299613227610234528381664591906),(1147,113813010653326),(1148,113813010899089),(1149,4464634536726169583648),(1150,3449209),(1151,3088705),(1152,563012083009585200),(1153,436899745349632029),(1154,53330005327897),(1155,8264979067335235330075),(1156,1094503917638443206),(1157,576493191117930525),(1158,193520556703775),(1159,576514084792041504),(1160,8486484160886587252763),(1161,66528239034471),(1162,10551785325185745502233),(1163,3088695),(1164,127558852821199),(1165,4722929499351238410332),(1166,86446239585456102966550542),(1167,132506251927705),(1168,4464634545523806453830),(1169,3383611),(1170,8855148803293056737310),(1171,72539681625892216029675560),(1172,13892698247),(1173,3481959),(1174,563016481593065532),(1175,104576695564619044209549341),(1176,1058466873409683663),(1177,1117024664487215302),(1178,133605428519114),(1179,14161666190),(1180,133605830647955),(1181,3547423),(1182,1080949679992578107),(1183,96722109187342873920225336),(1184,576493741612089370),(1185,10551947470165694996494),(1186,10551974509357457203214),(1187,13893157006),(1188,8966135548799832473746),(1189,123155906691105),(1190,66526963695648),(1191,1094477525801844870),(1192,1013423728900579470),(1193,1396182408629731366),(1194,28455182449),(1195,9298276039463032791218),(1196,38219138714800128892264596842663231622),(1197,10551974489564368805902),(1198,127007485812883),(1199,2629947),(1200,37782510797050629058805791),(1201,1139543212648366288),(1202,53330273763357),(1203,138555110105277),(1204,3514721),(1205,2892097),(1206,2535600816102142132265419658395682),(1207,4722884429816101527578),(1208,76473450461721297465753744),(1209,1134987379708313724),(1210,3383643),(1211,86445058993852977741291542),(1212,123615100291544634567647238),(1213,21270163250965454835942612282781483040),(1214,59822521210098784730594229708680224808),(1215,7674777888649905578151),(1216,117269494288329120636485649),(1217,1008886590141939808),(1218,623996742129952887596410413112),(1219,127007553347786),(1220,576527280341049400),(1221,123709823770784),(1222,120960977617035),(1223,1441220608355901472),(1224,14020966716625668972576),(1225,990912328639144093),(1226,544999330613231648),(1227,316950433231937187657113927702),(1228,88519276462128),(1229,2547999),(1230,11693206324639258850398830625206598190873434079250),(1231,3416445),(1232,1747451636638875714),(1233,1139547611231699122),(1234,129207717552338),(1235,1094504467595583658),(1236,12359895043470191624224),(1237,3416411),(1239,136355549806721),(1240,139104395591825),(1241,1139547061408858337),(1242,1085494517078286505),(1243,62871780463815627174445190),(1244,1013424279260807328),(1245,576529478289981469),(1246,576522881220599840),(1247,4722776342873476685846),(1248,138548934582331),(1249,1585329197751197713),(1250,1035930179346415677),(1252,9335043363591919435808),(1253,10551893412126692392977),(1254,13208413754460270542886),(1255,316930483483928229463072055310),(1256,8633787858466026315806),(1257,936862535235281035),(1258,8634085096041432768608),(1259,114852675792886373519163437),(1260,8080394566547161645196),(1261,132505111175335),(1262,9335169526511208628397),(1263,8486340030308973068315),(1264,10551803340134145040398),(1265,3481969),(1266,1135030266030686301),(1267,871582935933649216102034169888),(1268,3383659),(1269,37783396492999086157127754),(1270,3449203),(1271,2891904),(1272,122407096840658888262115334),(1273,16241279009),(1274,1035943376841785478),(1275,3039543),(1276,113813010628743),(1277,307044495029306091031178526772),(1278,15201202598604196544537),(1279,66496823753066854013345931),(1280,2351232),(1281,133055537864839),(1282,121509995208846),(1283,1139534413400637597),(1284,9298275992726473170974),(1285,123314603015258981840576578),(1286,544756487922161857880839626897),(1287,1117021357562339383),(1288,8265127720761850642528),(1289,2629760),(1290,15052975560844552863772),(1291,1094504467595583709),(1292,133605831172274),(1293,129207784136843),(1294,1058466322848465038),(1295,8670987648569691422859),(1296,11806492734450561318944),(1297,123616354679158742884614178),(1298,1139543212648317098),(1299,8966135553747634798738),(1300,563003285104230429),(1301,139104060407925),(1302,11806492700365767827485),(1303,1117024664486985827),(1304,8855274888140710928435),(1305,1139544862318485724),(1306,416),(1307,136903828127768),(1308,13651108582383788974135),(1309,139102919475402),(1310,1139544860908757149),(1311,1116994966062047287),(1312,3758489632),(1313,123157516910649),(1314,3481963),(1315,139104060407989),(1316,11585073225236054728730),(1317,16174686353),(1318,132505110683753),(1319,132506722107441),(1320,11806492700365566509081),(1321,8855419042361449373723),(1322,9298086821201158496334),(1323,4722884429266077171738),(1324,1058466323049865370),(1325,199027308986435),(1326,14020088508102268911676),(1327,133605361270938),(1328,8121024568),(1329,3449191),(1330,127007486197902),(1331,7600896314770914394139),(1332,114363102093451),(1333,129206509232273),(1334,8121024567),(1335,14698561690),(1336,851282596235452572),(1337,115462613680263),(1342,1139543761732993233),(1344,11437499272096421175334),(1347,1085491219147604166),(1351,1139544311555612853),(1352,819754099772031030),(1358,1058466322915647686),(1359,1139544861244612796),(1360,139104933011675),(1362,100067302621214),(1365,12765561280205473407007),(1367,104576695564622343550132250),(1373,1099011915513651410),(1374,139104597278893),(1377,7505387856700126030729720984199195),(1379,13356005721448725102666),(1380,1121528813870252208),(1384,132506722214096),(1386,127007687565462),(1387,38689205256349839109177376),(1390,38689205310399632243949594),(1391,8892393607397393236000),(1392,127007687565335),(1393,139103993348303),(1394,1099011914909311159),(1395,13577312604388663763017),(1397,851275998628765834),(1399,851282596369686674),(1400,132506252443808),(1401,38689205256323997699883030),(1402,13577312604388730871887),(1403,1085494518957400233),(1404,130304208887976),(1405,797232803033186448),(1406,932356186829086859),(1411,11806492736649853075488),(1412,1085497266528444587),(1419,15100780689),(1420,14020088512500852293692),(1422,9298140884736309698590),(1423,1094495670428213395),(1424,1117023015488266408),(1425,1044962122311000233),(1429,139104597410017),(1431,123616539322239865447612450),(1436,1013430876330262673),(1441,129207784677578),(1442,13208413754460270772294),(1443,15089945614031377539106),(1445,1121523315976364201),(1446,1121529913046130869),(1447,66499000698578620929720463),(1448,1139547611231781083),(1449,127008291553487),(1450,129206508986510),(1452,1135043461848514770),(1453,28723388447),(1456,7637771781922016583734),(1457,601707171482019217629267410998),(1458,2535581007851665260734022372622370),(1459,13355924648406880313355),(1463,1139543212648267957),(1464,1139547061408858332),(1466,66497856865312223794495628),(1468,9298276039463637147858),(1469,777500098112323837167787278395),(1470,1040455772629557383),(1472,129758144512221),(1473,1085497266528559277),(1474,901329760961728956335557001259),(1475,127008760782983),(1478,1666456664482406450),(1482,120410080518298),(1483,139104060145821),(1485,720663361889706126),(1486,13208413748962376736809),(1488,15906595026),(1489,1139547061408899292),(1490,1139547061341618291),(1491,576514084724539421),(1492,136904230830104),(1493,1801502528748806162),(1494,111838108835827811588194388),(1495,1094504467595583690),(1496,139104597450972),(1497,132506923581659),(1499,115462009725063),(1500,120960977158219),(1501,111838699131638170830815314),(1504,990912328102371482),(1505,136903022723096),(1506,114363102224523),(1507,87421308977176),(1508,127008761307302),(1509,1878064273109434418),(1510,13651113095330943262770),(1511,136905372786895),(1512,15772434602),(1514,8855274911783164182555),(1515,819750800968704143),(1517,12322934001327489499150),(1518,837768498281513018),(1520,129206576603334),(1522,1085497266527871025),(1524,139102919475354),(1525,8707800051580771631158),(1526,810742502202261534),(1527,1094503917571063974),(1528,1094503917638443174),(1529,1080977169931051089),(1530,990912328102027403),(1531,8265123232005697019962),(1532,1139543212648366256),(1533,12322906976431257542726),(1534,8966153560996902494342),(1538,1139547611231781052),(1539,8486321992267675230262),(1540,1058466873409249419),(1543,13577348635934797389872),(1544,9335137965575863779358),(1545,139104060317884),(1546,1121528814205984944),(1547,1139543210836074669),(1548,1013423729169260689),(1550,1896078671618916402),(1551,1121523315976298665),(1552,614090803705735664514888999083),(1554,7600743167640612773912),(1556,1058472916629209118),(1557,139103993299132),(1558,8855364996965891448886),(1559,1013430323420307610),(1560,15772295338),(1561,123707272380440),(1562,100062001020952),(1563,16980254908),(1565,13208386729564038815782),(1566,1058466322848104590),(1569,8707921672960638042284),(1570,1765440743427858438),(1572,8265069165717538734161),(1574,1116991675178483832),(1575,13355924648408021327914),(1576,132506722107533),(1577,9335169527061702738093),(1578,124806650757288),(1579,98967590600871),(1583,30225396254380090508771338),(1584,9150404784419448447030),(1585,7626800101776549144912080545464376),(1586,990912328102273181),(1588,279804675123363607700318855202),(1589,9335169527061367193780),(1590,247604330274300416515931127814),(1593,11437499272096421175318),(1596,10671554584),(1597,98967590625448),(1598,927840490828922958),(1599,981870484633411611),(1601,1139547611231748280),(1602,8265123242997524987979),(1604,67707889381477186628796509),(1607,711654509138894875),(1610,810742502202146832),(1611,16309248154),(1613,11806492700915456532505),(1615,837769598330101899),(1616,6936696433977169379421),(1618,122408351372412926619615298),(1619,2434178864865948503441732438204450),(1620,123315045737123898500644930),(1621,1324114368224616471),(1622,11289920815357093109783),(1623,63145794043468081231188187460934246448),(1624,8670956117324985655441),(1625,252569993078367505851036745734),(1626,1914089222441812010),(1627,1058466873409659027),(1628,1058466322915647623),(1629,16616688732437931716369072554770653190),(1630,1121530463808970936),(1631,1085497267669303441),(1632,7707855447465569746147547103592506),(1633,139103993192618),(1634,132506923425962),(1635,132506923524266),(1637,117570471175457090184601610),(1638,792729752825872427),(1639,309514329630138465305336471574),(1640,9335137998015349260457),(1641,792729752825061391),(1643,921139219441970303187357696050),(1644,10884029392041627942946),(1645,1139543212648267893),(1647,1139547611231649980),(1648,11843327642267988451354),(1649,123709018079389),(1650,4125806661722910743014263376384913609589063714),(1651,549957784193497929607120731413282958934050),(1652,1139543212648169648),(1653,1085491220019650705),(1655,1139547611231387805),(1656,9335147005214604058805),(1657,1010267275345448851108805279782),(1658,123709823328401),(1660,1116992773615460380),(1661,9298276025712023183453),(1662,14955417426364607916704153666395979791),(1663,1121528813870096557),(1667,1116992772810154000),(1668,1062978719373934731),(1670,8855419025868774957083),(1675,76167713706561583562072155),(1676,2535548817784198423396314847182882),(1678,9297978721614216740896),(1679,6863008500583537827867),(1680,76472675473257231524511897),(1681,85771571437601),(1682,9297843626821280489496),(1685,1117005969499996217),(1686,9150404814659709632569),(1687,1139540462795194525),(1692,1121528814205984971),(1693,1139547611097522384),(1694,7018293135022669957784852675117087),(1695,98967926169768),(1696,128105185681579),(1697,708177872841491411418101317646),(1698,10551974491763392094230),(1700,86871619936289),(1701,71032730817082911062605962),(1702,76473450479738993235148974),(1703,9298140900131283918875),(1704,132505111453872),(1705,1085494517749637296),(1706,124806851911818),(1707,7261360160768999016160686342996039),(1708,1117024664487215311),(1709,130306893635738),(1711,8043618171433854951451),(1714,8670987639219748421766),(1715,8855139796093801996316),(1717,9297870667660967288857),(1718,8486484144393913065499),(1719,1139534415481405600),(1722,133606435201243),(1723,11584825526706189361181),(1724,11585118260681968443421),(1725,9150566911255912357917),(1726,981871590654828571),(1730,837753100084658209),(1731,1058470171944542355),(1733,55616380669045303061651592),(1734,626446022704158281875865084041),(1735,56825306493165181198278796),(1738,1139531116342124698),(1739,1035914782559707169),(1740,5829828728713110102049),(1741,123616354679162591376637986),(1742,9335169515515353694236),(1743,203417369329699),(1744,1139547061341700303),(1746,2454448890835900699883448677187600),(1748,5756041752418271895585),(1751,9335151500564874297500),(1758,71335294236807155986841738),(1762,139104597401825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2401217 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc744d6c33303b5 0x39c037850d0c36 0x24ec420817901ca 0x271e06385f90c4e) (w 0x22bc247847513cd 0x4b408f88a10f9e 0x1b6c12a8891138e 0x207445d887f03ba)) (q (w 0x31c41787ef13e6 0x20f43c4836510aa 0x14b413c827b04ea 0x20c10f425590d6) (w 0x87e2108365050e 0xec2296ca011285 0x1f3e12a88d3043e 0xcd4457ccbb02f1))) (q (q (w 0x24ec07382f105e6 0x17e4371835101aa 0x10dc36249e7818e 0x47453789290f2a) (w 0x24ec4a181791142 0x20bc3f789f30bf2 0xccc30b46c5818e 0x28060ba8ccb063a)) (q (w 0x21043ec850f0ecd 0x17e4313850d1402 0xcd406a450d818e 0x1a3c31d850d04e6) (w 0x1a403580c703ba 0x207445d887f0d8a 0x1b1641787ef13e6 0x24ec073850f02f1)))) (q (q (q (w 0xccc30b85f90dc6 0x21fc1bc837504e6 0x20bc3f7881d1176 0x1d9e06389f30c76) (w 0x24ec0738273115d 0xbc42fc86e313ce 0x27cc40e88bb10fe 0x1d9c063882f0fde)) (q (w 0x215406389f30c76 0x1b140338a1306ca 0x21ac1d8836510aa 0x1b163e78789018e) (w 0x1d9e1e182370a6d 0x1eb617b87ad11b1 0xf241e5868316e1 0x289426a85490a6a))) (q (q (w 0x305426a860a8f9f 0x28ca457cce90a92 0x4b42d188a10922 0x248c47e831f0b9a) (w 0xbdc1ba868f0d26 0x10bc19888af11b2 0x9845fc8ce909f6 0x1fbc4f987cf044e)) (q (w 0xd9442a80c7105e 0x22be12685428f9f 0x27cc34787ad160d 0x1f3c46d81dd018e) (w 0x234c063836510aa 0x2ee445047ad8762 0xc7c37c8527023a 0x189c1258243049a))))) (q (q (q (q (w 0x149e41887070bf2 0xbcc03780710a19 0xddc1bc89e7066a 0x1be606381dd0d1e) (w 0x1e2458389b111b5 0x1a3c4e387f7041e 0x31c2fc893b03ba 0x20bc3f786f904e2)) (q (w 0x21fc45d881d13e6 0x11c41e48d508f13 0x1e2408e812d1142 0x9c406387570a4e) (w 0x27cc41787ef0df2 0x149e43f88bb103a 0x83c16f831106e9 0x21523c4c0c70412))) (q (q (w 0x233441e83650a4e 0x234c36288910f5a 0x287a12ac86b04aa 0xf242714527877e) (w 0x1b1607189be89c7 0x1d1617a80e30e89 0x1eb624d81bd0989 0x1c623e7c42f19d1)) (q (w 0x1f9238cc2f50326 0x1fbe6a487a30326 0x227240ec9d51151 0x2f343e54855979a) (w 0x21fe063876490d7 0x22b2448cb1d0fc9 0x252a450cbf31892 0x1fca45dc1870146)))) (q (q (q (w 0x233643787d313c2 0x338a0cfc479033d 0x32f2469c1bf083e 0x15a2184c3090b7a) (w 0xff21cec39d073e 0x3ec22548d98106 0x2e8a4e3c3930872 0xecc1ff49d58922)) (q (w 0x15f24f3c08b072a 0x145c2be49f3850e 0x280653e8d6e8a2f 0xe3a4e9c9d3136d) (w 0x16ec2cc4a139b2a 0x29d63008b06943f 0x1c324ffc1b113fd 0x1824396470d8bfe))) (q (q (w 0x1d160c987448e5b 0xa5230ac6070c29 0x72c3324295883a 0x273e0c689ce8ccb) (w 0x265a471c4db11c5 0x114c37a49978c02 0x274e00289d294ef 0x1c822ffc5ff1375)) (q (w 0x15542f847218c06 0x28360dd8a0c9377 0x12c207fc60d01fd 0x18342fb44b18396) (w 0x5f60be89848c1b 0xdda303c6071391 0x190c3478985818e 0x180c4c449c982f6)))))) (q (q (q (q (q (w 0x246e2fd891a9313 0x26f2161c6010585 0x113438e46098c12 0x12fe25f8a7c8e3b) (w 0x30120bec5c702f9 0x1f6a4dec5ef07ae 0xf4c1fd4a7985ee 0xcfe19f89d694f7)) (q (w 0x26ce2468d5b1365 0x32824ebc0dd02f5 0x11862338461023a 0x4ba186c30d0fe5) (w 0xf7c44b8c85025a 0x11c409e87bc825f 0x4f622b8475090a 0x2182097c12f0efd))) (q (q (w 0x4140ad4a7d9b0a 0x15ec6a08574820b 0x56e5e8854b0c16 0x1f8c3f287330fe5) (w 0x1e84071884894ff 0x54c022816e9507 0x96c0b4404582ae 0x1e6c181886c82a7)) (q (w 0x1f7441c87f284b7 0x4b442e48398fc6 0x1652542c7e1110a 0x1b144304a89825a) (w 0x1f9444b884b0f46 0x2a3664f823a9517 0x247648e8d5f02f1 0xac621c82b10b41)))) (q (q (q (w 0x2182549c04902ad 0x1f9444388ab025e 0x2a5602683c6825f 0x6660cc840b121d) (w 0x2a5e0c3816b071d 0x22b445888ed0ec1 0x29e43f84761935e 0x28fe51f8842935f)) (q (w 0x2a6642982f711a9 0x1d8a54dc60911a9 0x29d2551ccdf04ba 0x2aa64518aa785ee) (w 0x12ce29184b307dd 0x211c42e86c50f3d 0x1db2556c7e1110a 0x20e4558c7ed04f6))) (q (q (w 0x2ace0768d8a9073 0x225255ac27b01a9 0x31c4f74ab788f2 0x2ae6033895a93df) (w 0x21ba067c0ed019d 0x27064e087bd0696 0x5a255fc5bf1479 0x2adc4424045808a)) (q (w 0x14c457c8536956f 0x2b1620e8bc49583 0xc8419c829d11b5 0x6843bf48db863e) (w 0x21a2565cd230f8a 0xa1428b4acd8812 0x16f45a681e48a2f 0x12ec2018ca8959f))))) (q (q (q (q (w 0x93430b4ad3896e 0xdd410785e51322 0x90c332437786ee 0xc7418d803d15b3) (w 0x1ecc19b851895b7 0x26ee24e89ba95d3 0x2bb660c83cb19e9 0x24b257cc99f1469)) (q (w 0x2884467434b8696 0xea41f74a2190a2 0x48464787bc95ff 0x1f02090cc7f10be) (w 0x326c3d74b01866e 0xbd43d04b03818e 0x2c1e68f8848960b 0x1f32585c28519a1))) (q (q (w 0x1b3a0c6c7ed031a 0x355c27246cf881a 0x224c54d88b0961b 0x297e52f80da9537) (w 0x1e3a587c00717f9 0x82c2734b118606 0x1544299420b842a 0x30541e98ac889cf)) (q (w 0x154626889388a67 0x2c4e1e5898701b5 0x30dc2aa85f10922 0xde42678a7c962b) (w 0x6943d14b1b818e 0x6743e24b1d8f1e 0x219258ecb1d0356 0x2142592c8670992)))) (q (q (q (w 0x31c2fc4b27980e 0xe8e1d184449653 0x20d2222c6b907e5 0x15245c04b2d86ce) (w 0x1e1c0cb87ec9663 0x10be21789629667 0x15ba59ac12d08cd 0x9c41a846bb8d76)) (q (w 0x26f62dd89bc86a3 0x19412f83d702d5 0x1fd61e187f480cb 0xf0e1e18bc50a69) (w 0x1520aec15d071d 0x29a41db805d178a 0x1594161405580f2 0x246a02ec727121e))) (q (q (w 0x77436d84b50ac2 0x158440d85e0896b 0x29a610a87b50f8e 0x17842b682bf1445) (w 0x288e15c8ce68adb 0x15b429d854112da 0x141c6548ca514d2 0x1f1c48985cb042a)) (q (w 0x12042d287bf0f6a 0x7743a7873d0e36 0x15b630184ab13da 0x1f442b687710fa1) (w 0x12d439b456d8f8a 0x180c3e2856d03ba 0x1cf225ac7d10b4a 0x113c25a456d83ba))))))) (q (q (q (q (q (q (w 0x12d45888770896b 0x21144ce44b58fa2 0x72c05982db109a 0x250442082770572) (w 0xce439383150e76 0x1d40c246018c02 0x9ec3c247378272 0x315c62a818094d3)) (q (w 0x2f242b9897e966f 0x24a22b9c3931232 0xfd65e483f517ae 0x8ea4bfc3d11625) (w 0x152c2a6857b04c6 0x153620c8cc5076a 0x2bba2cfc4390b3d 0x16ec50f859b0872))) (q (q (w 0x10e407c8ad495df 0x20cc044808503ae 0x2260d88736810b 0x112a07ccaef19bd) (w 0x16642ce84ed018a 0x100452640c58baa 0x73c62788148363 0x1ce446247378396)) (q (w 0x237c5a38585118b 0x291429d81830a4a 0x17f42fc862712aa 0x2d1c4624a4d8672) (w 0x25040b982e0918b 0x1a64178829314ea 0x2bbe19c85f90cfe 0x103c6bc812d090d)))) (q (q (q (w 0x1b5c352829d1492 0x17e43138b47118a 0x121e57782c30672 0x29342c2875d0ad5) (w 0x278c0c1852511be 0x17e43138955148a 0xb0c19c85fd0886 0xe842e941838a76)) (q (w 0x24042b582f30306 0x1a644aa89e3099e 0xce42fe84430bf2 0x224a0c1c53b0586) (w 0x1ae429083eb1ab2 0x116405c8430899f 0x231c2678591158e 0x2204352839f09fe))) (q (q (w 0x25545228765117a 0x157c11a88310e56 0xb0c19c85fd0886 0x159c363886d0a76) (w 0x8d429d88c5168e 0x22f4410886d0abe 0x11661b487f0873f 0x135c1cf88e7090e)) (q (w 0xec42c0829d1492 0x20840c18a4d118a 0x17e431388bd1102 0x17f4221855f046a) (w 0x233c29d82c30672 0x116441f418390da 0x8d40c18aef073f 0x143a0c1c86d0abe))))) (q (q (q (q (w 0x8d60bd817700d6 0x11660e581cf0a49 0xc162b185650609 0x952243ca511975) (w 0x149c6a5425586c2 0x11dc20186a4899f 0x772290c5f71182 0x174e347856b818e)) (q (w 0x49c42080b508cd 0xfba36bc7650eb6 0x11bc1d384751352 0x19d4235475d88e6) (w 0x4c432183a70db6 0x4c63ae811d02f2 0xb8212ac2551079 0x19fc07188410626))) (q (q (w 0x1024514446b8bf2 0x17f416083148ceb 0xc523aecb471036 0x238a3b2c81b05ee) (w 0x32942fb48318742 0x1854139841103b6 0x17de0ee868f131e 0xefc1ca808b07fd)) (q (w 0xffe20b8be0872b 0x210418a83130fb1 0x172418a483d818e 0x6444e5483f818e) (w 0x11c41d38ac29203 0x26a66ca84950856 0x34944894a29823a 0x29363d785810dea)))) (q (q (q (w 0x20dc263892b09c9 0x2baa577c5db16b2 0x18a429a83c304da 0x1ec424b854f0be2) (w 0x13f4526825515de 0xfec1c484470f4e 0x180c1da8be1130e 0x29363cf844d0f5e)) (q (w 0x1664595844703d1 0x134c20b89130b46 0x1ebc3cf836f0f56 0x20d20f4c7a7089a) (w 0x1ebc4c4836f8d4e 0x146c3d54599889a 0x105c22683cd0b32 0xfda575c7a70f3e))) (q (q (w 0x105c0f48aeb095a 0x2d120f4c4d30f3e 0x180c41b892b0e86 0x11343d7879f082e) (w 0xafc12288f4895b 0x29142e585e10a4a 0x20dc21f873d0e9e 0x1dc448d850103ba)) (q (w 0x1ec429c85a50bf6 0x1e743c98da10a36 0x1d0e3d384c90f5e 0xf2c1e68b710f61) (w 0x1eac48984ad0b4a 0x7a412a84c90e86 0x105c22687af0f4e 0x26da0f4c7a90f3e)))))) (q (q (q (q (q (w 0x1c2c13380a106ce 0x35645e48d5315e2 0x11342c084d71406 0xecc41983cb0726) (w 0x1e7c20b81e9130e 0x354c13483b08143 0x1e7c20b81e91066 0x61c4eb8ad484cf)) (q (w 0x1ec459589b90b26 0x131c0428ac70f22 0x291413387ab1266 0x11342fc88371276) (w 0xf341d383930f52 0x7a44c3883300ce 0x28412a879f082e 0x29343d54085818e))) (q (q (w 0x1e7c20b8085052a 0x16643d34085889a 0x1eac21181e08143 0x1e62050c44d0142) (w 0x984621835f0982 0x152c26889a704a2 0x172a0f0c18704e2 0x16942fd81e98ada)) (q (w 0x78412a86f50f62 0x13ec22687af15e2 0x108c2a5857b0756 0x16940f441e18142) (w 0x1ec44bf85fb04aa 0x13ec0f084970916 0x28422687af0756 0x285c1a5825483c3)))) (q (q (q (w 0x12641eb87b10f1e 0x2eea0f4c475092e 0x25b430b842d0caa 0x1a92128c5a5049e) (w 0x94448d847d1036 0x1e943ce8793057e 0x85430184ab13da 0x1a8c51142518a0e)) (q (w 0x178423e854112da 0x1e743c982510bc6 0x7743a785a50f4a 0x85430184ab13da) (w 0x28bc2c542158a0e 0x1e844d2842b088e 0x1cf44f685cb042a 0x16943b881dd0956))) (q (q (w 0x284270851f04aa 0x1eac22687af0c06 0x111c5bc421583c2 0x11342ed82150e96) (w 0x26520f0c1e10142 0x13141b28187106a 0x139c1de83230476 0x14c44d383310c16)) (q (w 0x153c2f884d10b46 0x7843d886f51b8a 0x11343d780a103d2 0x7861b087968143) (w 0x168c0f4c43516f5 0x1eac29c80d2842b 0x172c2fe85e109f6 0x16940f4825481a7))))) (q (q (q (q (w 0x11343d780d30b46 0x17e4313848b0f36 0x7840ee874f0e7a 0x1e6c19c80a10f52) (w 0x10d45f440d383c2 0x9520f4c44d1366 0x20d414e880b042a 0x25041d883650f32)) (q (w 0x8562fc86270f5e 0x2c5c3d586cf0ed1 0x17c43c785390aaa 0x1c6c10a8331066e) (w 0x1e6c042844d03ba 0x7a408e848b03c2 0x34e06380d30f62 0x20dc1c486b717f5))) (q (q (w 0x157c301840d1266 0x20d41b2879683d3 0x1e4210ac7af0c0e 0x1b40498373165a) (w 0x30dc1f787690662 0x61c2628401084a 0x20dc34c86b7042a 0x1e841d4844d0bf2)) (q (w 0x2843d4808501a6 0xc52049c0c7092e 0xce41d88365106a 0x1ec42fd81e10f36) (w 0x61c22687af0126 0xd04496421595e2 0x1264589878f04aa 0x1ebc211821508ea)))) (q (q (q (w 0x34c0f0879b089a 0x6ba10ac0930f62 0x17ec41b81e9148a 0x207c3c78b170ed2) (w 0x17ec10a87ab0a76 0x1e841d480930f62 0x1ebc0f0879b01a6 0x21405087a9089a)) (q (w 0x34e2d285fc8127 0x16bc3528b47181d 0x244c202871b0582 0x14ec47381dd0cc2) (w 0x1ea43d2879d0f26 0x13f430180a1010a 0x24c3d3844d0f5e 0x1da458b8dae835f))) (q (q (w 0x168c1948ae5151e 0x1984489871b106a 0x6bc3d8849703ba 0x180c05084d3010a) (w 0x11343d787ab09fa 0x26620d7c0930f4e 0x1a9419884c5168e 0xe2c24b8681097e)) (q (w 0x16942d38b450f62 0x244c53182c10b46 0x1e743c984ab0cc2 0x13f430180850f4a) (w 0x132422687af0f56 0x24c3d381af04aa 0x178a0d7c0a10f52 0xa6447a8339087e)))))))) (q (q (q (q (q (q (q (w 0x27b42e5833f0b1a 0x12ac280873d0e9e 0x1ec42fd85a503ba 0x1e4c12a84c91046) (w 0x7a63d787a70f3a 0xce42f085390a35 0x1d3c0d784230bf6 0x24c3cd85fb03ba)) (q (w 0x29d210ac44d0f5e 0x36c578818706de 0x1a6410a85a30b2e 0xf7c3d885fb0bf2) (w 0x1e6c0f487af09a6 0x21404981af0846 0x208c22680a10f52 0x6bc211844d0126))) (q (q (w 0x65c393408583c2 0x116c378409384f6 0x169414e892d12de 0x6be5f782548143) (w 0x35220f0c4771341 0x9520f4c7a318f2 0x286412a4215937a 0x94635582548477)) (q (w 0x211a133c0850f45 0x224a14ac77500da 0x2bc215fc78b00da 0x12345784329892e) (w 0xdbe07180848697 0x15ea1d5c6fb09d5 0xfbe2aa83d79826 0x952206c48d08dd)))) (q (q (q (w 0x108c2bd44258b42 0xcec14c831c88b7 0x11f650b82548677 0x1f42256c0db0ec5) (w 0xdba25fc39f023e 0x2c3c12a4541923e 0x162e5588a408adb 0x1d3c3ac4599935e)) (q (w 0x31c0ee89410c7e 0x15bc1b886608b43 0x77438d8507080a 0x2d9465741dd818e) (w 0x31c1b982ff0602 0x1aea202c6a5168e 0x64c3b445e3818e 0x65c3c845f98eda))) (q (q (w 0xc722fcc5f9034e 0x21922fdc12d0672 0x2b6a301c869168a 0x18fe107829d05e2) (w 0x2b3a32ac9a704a9 0x12142a9466189a2 0x214c3dd88591096 0x38c5e14485908e)) (q (w 0x10d621a82548aa7 0x952153c2a704a9 0x16f412a42ab8556 0x16fe2df82548b7b) (w 0x9522cdc59b04a9 0x134412a459d8b3a 0x170e2c085c289a3 0x135a340c94f04a9))))) (q (q (q (q (w 0x164c12a44d78b02 0xde606383788b27 0x10f21b9c0c706e5 0x31c25d443d8b02) (w 0x12de06384b68977 0x173a2ddc5bb04a9 0x31c2e845cf818e 0x172e06385ca8ba3)) (q (w 0x9522e6c0c70b99 0x31c2b444398872 0x179606385e48ad3 0x12e22f0c0c70bc1) (w 0x160415a44b9818e 0xdd60638374856b 0x1b8a2b7c0c70add 0x160426a46a3818e))) (q (q (w 0x1aae5ac825489ab 0x1c8a35dc0c715ad 0x31c3ec46e3818e 0x1bee3b182548deb) (w 0x2b72385c0c715e5 0x2de412a4723818e 0x1d662c08b708e87 0x202a3b1c90904a9)) (q (w 0x31c2854797818e 0x12ae06384aa8a17 0x20ea3ecc0c7106d 0x31c420480b818e) (w 0x20de5d78254903f 0x95241dcaa104a9 0x31c528474b8e96 0x239e58f82549083)))) (q (q (q (w 0x95247aca2704a9 0x31c46041e583ca 0x24265b182549183 0x1402475c0c711d5) (w 0x255c12a4501818e 0x253e4d182549267 0x242a2e2c5c504a9 0x165c12a490b818e)) (q (w 0x243e063890e8b2f 0x314a253c0c7094d 0x301412a49578b02 0x26662c08c6a92db) (w 0x9524d1cc8304a9 0x2d4412a49499292 0x25060638940934b 0x9524d3c0c71935))) (q (q (w 0x31c06a49b3992e 0x26de66f825481ab 0x9524dcccef04a9 0x2d3412a49bd99e2) (w 0x76606381d893af 0x193221dc43b04a9 0x31c0fd464d818e 0x1d36063874c83f7)) (q (w 0x18ea39dc0c70e75 0x31c10c463b818e 0x280e0638c628433 0x25ea4b7c0c712dd) (w 0x16040be497b818e 0x285e55d825482fb 0x95250ccd7504a9 0x31c4df42af855e)))))) (q (q (q (q (q (w 0x27562c089d4937f 0x952019c0c70065 0x31c34449399272 0x36e06d82548d13) (w 0x1ac249ac93504a9 0x31c23f46b1818e 0x1604392447f84aa 0x287e50f82548e4b)) (q (w 0x273a511c0c71459 0x31c52b49cf818e 0x2676063899c944f 0x1b1238fc0c70e3d) (w 0x31c3a246c5818e 0x205e06388168e8b 0x952108c0c70421 0x31c1e24a2d97e2))) (q (q (w 0x1c4e0638712878b 0x2e9a195c32b04a9 0xc2412a4a4d818e 0xe76063839c8613) (w 0x29da500c5811401 0x31c3784a518b02 0xcfe063833e8de3 0x9524e3c9c704a9)) (q (w 0x31c0cf4a579546 0x297e52f8254833f 0x2ad253bcabf04a9 0x31c18a4a8f818e) (w 0x1b3e06386ce862b 0x14b22c0c58111b5 0x31c569452d818e 0x2a860638aac91b7)))) (q (q (q (w 0x952545c0c71515 0x31c1bb42b18562 0x28860638a2086ef 0x9524bfc97f04a9) (w 0x31c1a84aa3962a 0x3e607c825486a3 0x952556cb1304a9 0x154412a459f8b3e)) (q (w 0x176063805c8aa3 0x14820ccc0c70331 0x31c2434521818e 0x231606388c4890f) (w 0x11aa062c0c504a9 0x31c098446b818e 0x1b5e06386d68263 0x1d923aec0c70eb9))) (q (q (w 0x31c2fb4765818e 0x28606380a08bef 0x952063c4ad04a9 0x122c67a42558cc2) (w 0xc641218984895b 0xbc416d8617066a 0xc66313869905e6 0x2762330c93d10d1)) (q (w 0x35ec45849d98376 0x2aee2648c4e956b 0x3255fc2f50629 0x32d2141c28304fe) (w 0x1782567c7d90992 0x267c2f24ad38672 0x219c475886495af 0x2f40ab816a95bb))))) (q (q (q (q (w 0x2bae27e8c3a95cb 0x11dc577c40f18d1 0xc54460860d0666 0x102435d4af39482) (w 0x2c3e304885c8d77 0x1bd2589c86910c2 0x2c7e17a8b15853a 0x212a595c4750c19)) (q (w 0x17fc41a8b2d889e 0x2cee42b87bb0ee2 0x214a59ec8350c0d 0x120c4248aef13aa) (w 0x183446082ff08f6 0x213442b831512ca 0x210c19b88450ff2 0x214a59fc7bb034a))) (q (q (w 0xbf457784010e82 0x213418a89651182 0x69419b88450ff2 0x1eec421848308ea) (w 0xac59f84510f32 0x47c0828d448907 0x24ec3208375154a 0x120c25b86e70d32)) (q (w 0x69459f84510f32 0xac42187bb066e 0x20d40ce8314820b 0x212c226844f010a) (w 0x1eec19b83b1020a 0x41642c802b1086 0x4143dd81a50bfd 0x2140ce8b3a8907)))) (q (q (q (w 0x120c425844d089e 0x214a082c7bb020a 0x1c543ba44838c12 0x259622788348c83) (w 0x215a59dc5c70ee2 0x2cf259dcb3b089a 0x64422688570936 0x2cec42c8b170eea)) (q (w 0x113c3cc87db020a 0xf3c0b54b3b905e 0x59a59ec105028a 0x2cf41a780c1079e) (w 0x4140a28c651326 0x212c3cc81951656 0x2f9442940c19676 0x34c0cd80d50b96))) (q (q (w 0xcc41aa885918c2 0x15ac428816b0e7a 0xf241dc83cd079e 0x11442498b9510ae) (w 0x4140a28b3b1096 0x66c42540c18182 0x45c052434f9676 0x2f40b78b611327)) (q (w 0x270c423877500c2 0x1dcc5d288530e5a 0x183442c840108ea 0x25a41a78733129a) (w 0x414228885710fe 0x21243ed8b3b1096 0xab41ed8b74817b 0x11541aa849d0be2))))))) (q (q (q (q (q (q (w 0x65468e8b3b020a 0x30442480bd0f32 0x2f63ed8b3b1096 0x11d459d860d1095) (w 0x1f6c59d884b0336 0x14042638d588183 0xcd430f86a5087e 0x159c4278847130a)) (q (w 0x213442989130e5a 0x1a3c42188450ff2 0x212c306856b0db6 0xc0417f83a11676) (w 0x2612156c8570b92 0x103c57786a51b36 0x16145148848869f 0xcd439d831b025a))) (q (q (w 0x20cc41143558452 0x100c4a2884700ce 0x187c36a86a50912 0x28cc42883550ca6) (w 0x169442c834f10a6 0xbfc18085a30b4e 0x1fe442685d10b96 0x210c0828159108a)) (q (w 0x189439e868f10ae 0x189c25589ed10fe 0x10043ec8a451652 0x15ac36d890d0c1a) (w 0x2cec42587db0336 0xcd45978a40869f 0x16a441f85c90d4a 0x258c59343558b4e)))) (q (q (q (w 0x10fc42c84e10a02 0x1bf43528ca90a16 0x1fe4426864f0c3e 0x1cf459d884b108a) (w 0x26121edc55f0ad6 0xab41ed8335149e 0xd543cb82ff0602 0x10041a784fb0742)) (q (w 0x1b6c0cd890d0c1a 0x213442b856b0d1e 0x2cec42588450ff2 0x30405e88430fb6) (w 0x10043048bea817b 0xab659d884b1182 0x212a1a7c3c91269 0xd563cc81ab092e))) (q (q (w 0x6940d086411095 0x3aa1aac3550343 0xf6e0c280a500b2 0xd561aa849d0f75) (w 0x1fea244c7150bb9 0x1d403d88030e1e 0x142e5cd809b8136 0x5862858161186d)) (q (w 0x3ac548821d0235 0x5bc4ff835706b2 0x58604d80a302c2 0x3ac0c28163186d) (w 0x26e04d816100b2 0x46c2f7821d05a5 0x1640af816301d6 0x26c05580a507b6))))) (q (q (q (q (w 0x35c03081668137 0x1d403d88030ff6 0x3484548409b8136 0xbc018880300be) (w 0x61c244805f8136 0x6843dd409b86aa 0x6743dd409b8136 0x212a075c09b0f32)) (q (w 0x26c3cc81ab162e 0x69c61a409b81d6 0x26c075c775035a 0x212c0ce8c328137) (w 0x2920afc7bb034a 0x5860af818700c2 0x36f20b1c1871735 0x11e4308885107a6))) (q (q (w 0x4ec42483c906d2 0x210c19c81630272 0x109c42985dd06c6 0x28c1388b171096) (w 0x61c0b0840107aa 0x4e60af809b10b2 0x1ee03a807b0ff5 0x940af8ab30ff5)) (q (w 0x9609c81870236 0x1240b380c114bd 0x1d402c8079009a 0x4e40af8187004a) (w 0x1ec22785dc804b 0x57c09c802501ae 0x294213828e804b 0x2042b640498146)))) (q (q (q (w 0xc2c4ec8167155a 0xda4024807b026e 0x1843b888ef0bba 0x61c227845110ae) (w 0xbbc0af809b10b2 0x960128119022a 0xf72024c25706b9 0x35c12e87fb0776)) (q (w 0x11e40b3816b1092 0x26c42c818708ea 0x36c0b3407982be 0x177403d89b301ae) (w 0x21640c38331125a 0x19203dc15f0136 0x59406b87fb0096 0x1ea025c15f030e))) (q (q (w 0x12c032c5dd0102 0x12e42b884b00f2 0x363c0b3847500c9 0x61c0258a9101b2) (w 0x1772025c85702be 0xbc0af804b1006 0x26404e809f0062 0x57c58b8451004a)) (q (w 0x19658b815e8097 0x61c2ee88031735 0x12c012802f02be 0x6b4596402580ca) (w 0x1672012c0250eea 0x194075404b8522 0x1940d5884a80cb 0xc52012c0250f32)))))) (q (q (q (q (q (w 0x210c01288590672 0x126c012860680cb 0x2902032c85700ca 0x13e4032407984f6) (w 0x2a944144065906a 0x2661dc893480f7 0x196226844f00c9 0x243a04dc48f01b5)) (q (w 0xd3c60b409d88f2 0x27e2ab84910be2 0x2af2060c2810761 0x95c2bb84910baa) (w 0x3ae2ab84910be2 0x61c0d2834b10c1 0x4563de8a3f062a 0x31cc0b983691821))) (q (q (w 0xcc44b78257062a 0x2ca433f80eb12ae 0x47c1cf4119813e 0xec408c82f719f2) (w 0xd6419882d712de 0x45404f80eb12ae 0xd641a9833105ae 0x27e04f80eb12ae)) (q (w 0x3ae0f383531331 0x155c56584271705 0x4560c3832906b2 0x36c4bf84190a35) (w 0x16c60980a88233 0x16e2ab828900ea 0x97a09bc1870651 0x16c1b1823f00c6)))) (q (q (q (w 0x1f3c1c7818706d2 0x155c08a8acb0512 0x18e24e830e80b7 0x1b4202dc13700b6) (w 0x4560f18c150502 0xc5209bc92b0fb1 0xcdc6704139866e 0x1f2c4338123102e)) (q (w 0x25f466b415f913a 0x194c30f87350e06 0xf5a0b0c2f105e6 0x5841a883150662) (w 0x176c2af88630ffa 0x298c02d85570482 0x58e01584ab13da 0xd4c2ab80c107ad))) (q (q (w 0x196c2e38163164a 0xcc418a416389aa 0x155c4ab80eb147e 0x155c1a883d682cb) (w 0x11443d3416b86a6 0x21940b5817385ea 0x16c16b816502c6 0x59619b896e82c7)) (q (w 0x5820b5cd6d0f92 0x89c44c8a250cd6 0xc6c17b81230396 0x157c19b88171492) (w 0x135402d82410bb6 0x2ca43138699053a 0x5ac25589ed14c6 0x48e04f806302c6))))) (q (q (q (q (w 0x21aa0d0c4c90f95 0x155c2f685a30cb6 0xbdc0d08160834b 0xcc41298315144a) (w 0x48c3da87c7034a 0x12ac53189ed02d6 0x157c26a8163053a 0x18c02d82410bb6)) (q (w 0x9c460a4123813e 0x58e18a80d519f2 0x255c2d18b8d0229 0xe320b5c5570bda) (w 0xbdc18a41a18c96 0xcc467f8a49097e 0x16c16b829d02d6 0x2ca4313812300c6))) (q (q (w 0x135a0b5c4ab13da 0x4542888cff085e 0x12e443041158aae 0x168c2f58475092e) (w 0x1a5c47e89690b9a 0x21b451f83750d26 0xdd20d2c57709f6 0x6920d3c5cd11fe)) (q (w 0x95c60b840102d6 0x45407589570662 0xb5c2ab805b0246 0x45617b81a681d7) (w 0x243c08a8ab502c5 0x18c02d809f05ae 0x15ec200857709f6 0x22c2031c55713ba)))) (q (q (q (w 0x15dc27d8063022a 0x25b202dc05b0aae 0x18e1e88557182e 0x16e075805b14ae) (w 0x27c075896d0231 0x155c02d82570be2 0x95c4bf89dc80b7 0x1abc2ab85eb013e)) (q (w 0x466075805b0b46 0x4642ab80630bd5 0x16e075805b0b46 0x95c22d4063892e) (w 0x16c2ab80630be2 0x27c6d080da80b7 0x16c198896d0be2 0x27c4bf80eb0aae))) (q (q (w 0x155c02d83310be2 0x32ac16f405b81d6 0x14b43ed406385c2 0x260a075c8431092) (w 0x1034509411981ea 0x23d449c89b28247 0x2e841938a6e82c7 0x10d422686ab0916)) (q (w 0xcac2cb416b8476 0x2920d2c1630476 0x29cc01182950386 0x5e406e80670896) (w 0x190c3ed802502ee 0x114425b86db0296 0x53c48483d107b2 0x1aac4d9811d028a))))))))) (q (q (q (q (q (q (q (q (w 0x12bc0b18435004a 0x5ac425849108ea 0x134a011c1a502c6 0x10d422583990772) (w 0x1f6a0a2c9350046 0x37401280fd103e 0x10d4237811d028a 0x113437d848481fb)) (q (w 0x148c2b085cc828b 0x1ad44f488fd07d6 0x20d440b868f0d26 0x215c35d884b089e) (w 0x13b42ba8853028a 0xee4423839b10a2 0x168c1e48ba10766 0x112c3dd859d0712))) (q (q (w 0x30c47380c91086 0x14407e87fb0876 0x9449a846f074e 0x8e01184c7086a) (w 0x1832025c5a30095 0x122c4258475004a 0x15244d240238046 0x3f620088c08187)) (q (w 0x12740dd805f0179 0x17e59d8455020a 0xd5c548828b0559 0x214c18785550be2) (w 0x2cec42580250812 0x14ca0a2c105093a 0x50c3fd414b850e 0x283437b814f827e)))) (q (q (q (w 0x214c3ba82870376 0x183423a86090816 0x5ae01288c10802 0x2d542c4871310a1) (w 0x1dd4423832108ce 0x1a403780390076 0x28d44d58685025a 0x696012852d00ce)) (q (w 0x183c29089810c5d 0x38406f81a50c3a 0x230429689bf08ee 0x21143fc884d0c1a) (w 0x1f6c59d884b004a 0x11443cc84f91086 0x187446d8858834f 0x211c14a806f028a))) (q (q (w 0x5dc00989e701be 0x213408e814f02f2 0x20a408288450ff2 0x212422887990fb6) (w 0x212c01288c1034e 0x18942b586db1676 0xf345ca414590fe 0x23e20e1c2870af6)) (q (w 0x214c30488470766 0xfda0e1c0250386 0x102c42383b31782 0x10040a281c30eea) (w 0x69c42484931182 0x2cec4258105004a 0x111c5a741459052 0x279c1fb83fb029e))))) (q (q (q (q (w 0x2f442381110766 0x1154414810502d6 0x2304200860d08ea 0x2cec4258025028a) (w 0x17c1fd8294817b 0x14b403388c10802 0x216427c88430fb6 0x212c05e88490e66)) (q (w 0x41601281451676 0xe9c4c086d70c1d 0x216402f81050eea 0x1ccc0d28477002e) (w 0x2f4424852d137e 0x210c0a2860d1182 0x1fe442687db09f2 0x2cec4258025108a))) (q (q (w 0x212a02fc82906d2 0x2f601288470906 0x2ca2082c9ed0955 0x26ac51a41118cfe) (w 0x53e67d88b0828b 0xdca0b5c2f706e9 0x1ffa0d2cb290d32 0x29720d3c1470292)) (q (w 0x14ec56741c395f2 0x8fe28285cc843b 0xdba120c4010ad1 0x36644c14253889e) (w 0x23c409686ca84bb 0x11c028816684bf 0x14623a890e808f 0xe3a140c36110b5)))) (q (q (q (w 0x3072023c187008e 0x1ffc26484ab053a 0x13c4147c6ff0d7e 0x75c3fd83630b36) (w 0x210c6678858855b 0x1f6c012884b1092 0xc2e37784aa85a7 0x2b42190c43d01b5)) (q (w 0x110c653432787a2 0x17f40e1831501aa 0x4241d1810a8387 0xca655889848213) (w 0xcae44084510f39 0x1c1c1f5858314b5 0xdf443f8a350d72 0x11121a5c51f06fe))) (q (q (w 0xda43ef887f00da 0xa1c3bc837f06fa 0xd8c3ef434b8696 0x21c41a583b086a3) (w 0x19c18b88728697 0x10644a3819b16a6 0xe041bf844f10ea 0x174444043538726)) (q (w 0x191c29988e311fa 0x1de4149827104e6 0x20c38c874512b6 0x157c1c2880100ce) (w 0x1e7417a83b109c2 0xd2c015885b06a6 0xd2c1c98875128e 0xa4c1d98a868527)))))) (q (q (q (q (q (w 0x64c071825f10e6 0xe041bf83530f3a 0xd2c1c9802b10b6 0xa4e1b487de84bf) (w 0x1d4a12fc3b104be 0xd2e21481bf050e 0xfb43a282f50129 0x191c32486370d6e)) (q (w 0x1de403681911202 0x247c3ce836f0696 0x18ca04ac37f06fa 0x62c1b0885b023e) (w 0x152c65f434b80da 0x1efc1a58779050e 0x25612f887b012a 0x21ec1a9c54b0af5))) (q (q (w 0x1de4143842704be 0x177a1a5c7bf0696 0xce45e88479044e 0xe04268816310e6) (w 0x3c21aac36110b6 0xdce19c8a750c7e 0x164439886990c4e 0x21dc1c18355053a)) (q (w 0xd8442d82d70702 0x97c43d809510ea 0x1a0c1308c3086ab 0x1f3a1c2c549182a) (w 0xde40b582710662 0x336c08a438d85ee 0x1f3c27d8331093a 0x19521cdc5490aee)))) (q (q (q (w 0x1ca41cd82611472 0xe14440838d0d1e 0x216c1aa88830a92 0x21ec1c0838306c2) (w 0x21d40cd834b04be 0x13442f44095812a 0xe4c1df81a88697 0xd2c14e866910e6)) (q (w 0x97c43d83810706 0x256140809510e2 0xd2e1c083831471 0xd561c0837f1669) (w 0xd4404ac0951059 0x56c0f38c4286a3 0x2543ef83690a96 0xd4412f887b09a2))) (q (q (w 0x15245e7875884bf 0x416082834a86a3 0xd8c42d425f84be 0x25604a87df04be) (w 0x97e21a84931261 0x1b420089f30ef1 0x97c43883f307d6 0xd5451188730f7e)) (q (w 0x21fc594875b0d32 0xdfc1be87d90d6e 0xd8442d83690fbe 0xe0c1be830b09f6) (w 0xa4a12fc09510f2 0x41412f430b86aa 0x41442d425f8502 0x97e12f882c820b))))) (q (q (q (q (w 0xa0617b82f50655 0x6c4291425f84be 0x1adc52284e507d6 0xdf425587d914c6) (w 0x25443c838306fe 0xde20d8c25f10f6 0x2ca434c8281035a 0x10843bc857704e2)) (q (w 0x13ec2ba841d10ea 0xdf42558a6309ca 0x1f6452285230a72 0x21e412f887b0706) (w 0x6c4438837f012a 0x21d438a879c812b 0x65c0cd81930ef2 0x1de458b88748363))) (q (q (w 0x1f7c0ae81970336 0x5160a2835484bf 0xd84416428190e6 0xd2e3ad83548657) (w 0xd8442d81630501 0xa0641682d709a6 0x270a1aac08b1251 0x11342b588750db6)) (q (w 0x248453588810ef2 0xdf4064859d0b46 0x21f443c882d0706 0x296421c8281012a) (w 0x216c0a288730872 0x1a32064c2810656 0x10d45d087f5072a 0x216c0a288730192)))) (q (q (q (w 0xa4c41682810656 0xcac08240c9905a 0x21d2064c0c9020b 0x2d144708881089a) (w 0x12ac3ec8a630d6e 0x21c41c1837f06fa 0x25443e88790192 0x5160b188728193)) (q (w 0x5ac3df83311a5d 0xda43ef81b11446 0x243a0d8c82d05ee 0x97c06a88750aca) (w 0xda41988475091a 0x6c4440896d0df6 0x1a645228a5b0a72 0xcac42d8b290fb2))) (q (q (w 0x6c604a887d105a 0x21fc42d834b0fbd 0x51212fc36106d2 0x134443f875b0616) (w 0x324082836110b6 0x21ca064c2d7105a 0x2b1c44181b104be 0x32443d87d9148a)) (q (w 0x21f41c1837f020a 0x211204ac82d012a 0x33a204ac09506ca 0x2bdc4de8a251a7e) (w 0x24cc15440c989a2 0x2ec2082c1e7054e 0x2f2c51a41458b76 0x79e19b8d768363))))))) (q (q (q (q (q (q (w 0x261a12fc0671065 0x254416428187a2 0xa4e1e98836812b 0x7f60d781fd0761) (w 0x13c40d7826b17a1 0x2f420fec1fd09a2 0x275c59042a789a2 0xa9c02988371582)) (q (w 0x6bc3b1821b09a2 0x17542cd421b83fa 0x1712154c4d105ce 0xbac17380c9020a) (w 0x1344154874b0846 0x86c0fe8763035e 0x111c064c4d117a2 0x5ec4ca82be820b))) (q (q (w 0x1a3c2e68b0283fb 0x7f4323864311fa 0x20d427d8c2906de 0xda403287ad037e) (w 0x61c1ad83651646 0xb341988323064a 0x291c26284250b46 0x37142f886fb09ce)) (q (w 0x182c1da847d020a 0x13442a7883700a6 0x11343a14053854e 0x14e02980c9088e) (w 0x326037812b02f1 0x15ea082c0db0289 0x38c40f4145884e 0x29020fec7a30fca)))) (q (q (q (w 0xde20cbc27b032e 0x238a10dc17911d2 0xa9e2e885cf0b52 0x5b61df816d1971) (w 0x542154c43714dd 0x20e20a8c4710196 0x11dc4fd42cd924a 0x3ec34e42e7812a)) (q (w 0x22cc58b878c81f7 0x1fcc6b581950322 0xc2e0ce881685d7 0x22c2192c4d10419) (w 0x2162195c64b14c2 0xcc23c814f14da 0x228c53688488067 0x15ea019c32b0066))) (q (q (w 0xcc0c384e315f6 0x152c41b860b074e 0x13ec2688bd10e96 0x792019c0530ec6) (w 0xc8c6a641e58baa 0x1d2c01985490be2 0x10ac21a832103ca 0x2f440ff802103f2)) (q (w 0x20cc3b181af0896 0x1c1cc8b8708c6 0x7d463d402189a2 0x13bc4b18c211886) (w 0x128451f85cc8067 0x189c35a88fd0636 0x6be37386db0dbe 0x12ec32586071161))))) (q (q (q (q (w 0x30ac4508331035e 0x29e5e88227014e 0x29a0d7c65b1841 0x88c08d818704da) (w 0x31ec28982250442 0x28b427d81af1886 0x2fc1c485a30066 0x112c50b82910556)) (q (w 0x10e415882af084a 0xf2c06381d308aa 0xf241da83cf077a 0x2f442a78837074e) (w 0x84268832500a6 0x29e21c87428067 0x214c46a8aa710d1 0x8dc1d840bf91ae))) (q (q (w 0x2f4401080a703a6 0x275c00640a789a2 0x252208dc4d11696 0x8e408d84f1088e) (w 0x8400582370466 0xcc05384d117a2 0x8040f18a8c8237 0x109451682ab04d6)) (q (w 0x10e415882af018a 0x84053811b03a6 0x8601984d117a2 0x172a019c4510f55) (w 0x134c0b140a78a06 0x46e5988b6e818b 0x100c0648ccb03c1 0x21fc460860d0c4a)))) (q (q (q (w 0x46c0ad41af812a 0xb844cd81768237 0x7d62288d5883cb 0x1e1a100c6610629) (w 0x63c0c588ad095a 0x62e3e687ed0312 0x207c10082db1281 0x214c100c66110d2)) (q (w 0x53408e83b106ca 0x51c09f818b0fda 0x64c4cb414d94de 0x5320c5c2f501c6) (w 0x1324465414d886e 0x223c57f88ca8443 0x6d404081848447 0x6d617a830a8103))) (q (q (w 0x1b140c88b170f0d 0x53444f802b10d2 0x1eaa112c82f0fda 0x262a112c225089e) (w 0x100411142338932 0x26c2b684c500a6 0x127c32486b70202 0x294c58b878700da)) (q (w 0x2c119888f06be 0x20bc3f6814d113e 0x1a2204dc22510a6 0x11ac34441018662) (w 0xbd4015886914a6 0x6f43d586a710a6 0x1fb40a6809b030e 0x6f4119409b905e)))))) (q (q (q (q (q (w 0x105c10c888e8447 0xdbc0c88499098a 0x1eac3c386a710a6 0x2c5c41787ed089e) (w 0x294c14e81e48323 0xbd4015822590d2 0xdbc0c881870f56 0x26c3538853089e)) (q (w 0x26e0a6882f0fda 0x646429836f103d 0x8e61d48b85189d 0x113c0c486a70321) (w 0x26c0a687ed1a1a 0x1ccc46b409b905e 0xaf41d082e68313 0x173c2e884b70e1a))) (q (q (w 0x191c32188fd0db6 0x6460bb870b03ca 0x1a04162831d10d1 0xe842ce82e70522) (w 0x173c2e884bb0b46 0x190c34288fd0db6 0x2c00386450c8e 0x11e446a84391172)) (q (w 0x53444f809b115a 0x324034841484d7 0x7841978ccb0d7a 0x2982148c09508ee) (w 0x206425d82910742 0x5e44f7889f1172 0x22b446a819104d6 0x22e40a6889f0136)))) (q (q (q (w 0x1a9c429882f0fda 0x26c30688ac8323 0x9ac54c819084d7 0x20bc3f6819b0d4e) (w 0x26da0c8c09b115a 0x1c3423a88d70202 0x5dc32186db096e 0x406019819501c6)) (q (w 0x227c35388530322 0x22b441787ed029a 0x254001409b8136 0x64604a861a8007) (w 0x1b4a135c0950c39 0x2544d042ab812a 0xac604a86a4855f 0x183a15ec095070d))) (q (q (w 0x25430942e7812a 0xc8604a89f08617 0x3292191c09512f1 0x254654432b812a) (w 0xd2e04a8cca865f 0x4d21adc0950a1d 0x25405b4135812a 0xd7e04a8cfc816f)) (q (w 0x12c21b1c09512f5 0x2544ce437d812a 0xe0604a850c86ff 0x1be2108c0950421) (w 0x2545054383812a 0xe1e04a862e870b 0x121a1cdc09511b5 0x25411a43a1812a))))) (q (q (q (q (w 0xe8e04a85f6846b 0x7821ecc0951a31 0x25420241e1812a 0xfae04a8af287b7) (w 0xb8a04ac0950211 0x21c36c4109995a 0x1e5c02586f485c7 0x87e1b0821e8097)) (q (w 0x2932090c1710241 0x9c406a418f831e 0xfde08f873a87db 0x29ec52389590be1) (w 0x13c0a183610922 0x141e08a650d4e 0x21341bf4405810e 0xa843ed8851004a))) (q (q (w 0x25044b781cd0532 0x7ac1028add040e 0xba2102c389000a 0x81e1c782c915da) (w 0x149c10283ed04dd 0x270408e8afd09aa 0x13c1038361080a 0x21c1e08a650d4e)) (q (w 0x24d2027c1430292 0xf041fd804f07a2 0x9ec683404f810e 0x2ca434c80d506ea) (w 0xf040278794840b 0x188c3ba404f810e 0x214c428884310b2 0x219c55388ce810f)))) (q (q (q (w 0xec2103c8d110a2 0x32dc6b2404f809e 0x32c02781d7009e 0x22fc1bf88d084df) (w 0x10d42374361904a 0xbac22787b08783 0xbac0cd88b285d7 0x4dc61d42eb8fe6)) (q (w 0x152c1e1854c826f 0xc0430b43c38832 0x263c06a8a410692 0x2d9a1f6c56b0d1e) (w 0xa5c1634405875a 0xccc17f85b301a2 0x197418582bd0c9e 0xda43f640d183e2))) (q (q (w 0x21a419986170696 0xc7214bc8191172 0x22b215ec31b007a 0x634599819b162e) (w 0xb6c40f418d8fda 0x27b40b042c79282 0x290426483351256 0x1c9c06a87d90956)) (q (w 0x206445c88cb0982 0xbd40718224863b 0x10a601c86648843 0x2504513852d066a) (w 0x10ee17882f3053a 0x19fc11587890701 0x2ca4513852d0d1e 0x230c18e84458ad6)))))))) (q (q (q (q (q (q (q (w 0x111e46588191172 0x7d444784450705 0x232c40c88b9088e 0xcd418a444589ae) (w 0x10843d5889f088a 0x21a4529822501ce 0x294c4b78868844b 0x1eac21089b8888b)) (q (w 0x198419c88d708a2 0x4d222dc33110d2 0xdc08580b1002a 0x5409580948163) (w 0x5dc4ad84b70976 0x18e431289690216 0x185a00ac0e3032a 0x66c3ee409585ce))) (q (q (w 0x4d60cd87f28217 0x3422098c4090261 0x28c44294177846e 0x66e36d872c832b) (w 0x8de17d80e303c9 0x8da17dc039070d 0x257c0b54237853a 0xd2c0f0446f9492)) (q (w 0x18944b480c90c0a 0x78623c8825117e 0x175a23ec8e30b99 0x1c4101428b8516) (w 0xb141ba420382f2 0x80a241c5b905fa 0x80e40f81790522 0x1c4074c30b01d1)))) (q (q (q (w 0xa46064894311e2 0x189420184090405 0x9f2101c87f0eb6 0x254c19983350412) (w 0x252a185c16b0982 0x3b408c427f84fe 0x10dc09f8a588233 0x4460888a808807)) (q (w 0x12163e984b50f99 0x1bc2243c12d0b41 0xeec5ca4489853a 0x2662498098893f) (w 0x2e82250c56b0e35 0xf5405144b1886a 0x365c45440a38156 0x42e08588608157))) (q (q (w 0xbc052807d0761 0x252c1c78061030e 0x17e203ec82f089e 0x12ee17484b5962e) (w 0x20bc03e84bf8fde 0x139e227894a80fb 0x13be41784ed8bf2 0x13c63f78b1705d1)) (q (w 0xbe41784ef005e 0x12ee227882f0975 0x28c05582710e41 0x10040c380290732) (w 0x634228858f005e 0x12ec4a587ef084e 0x1fba014c82f00fa 0x13be41784bb176e))))) (q (q (q (q (w 0x13f44c483710bc5 0x11442c7840109f3 0x252c3f78427031a 0x140e417807d0976) (w 0x12cc64283a907f1 0x9c28e84f5098e 0xd7405181e300ce 0xcf406c853b0092)) (q (w 0x10f40ab802102ce 0xe3c0178401030e 0x106c19683d508a2 0xbac4a58427031a) (w 0x17ac28180ab000a 0x1c03e83d107a6 0x1fbc07a802909de 0x1402013c82f0976))) (q (q (w 0x9c49a85a5145e 0x17ac17585030156 0xf4401484ef0856 0xf4c1e484510b1e) (w 0x1f44a587ef084e 0x172a013c82f0976 0x13d427d856b0e7a 0x1fbc228858f03f2)) (q (w 0x112c2c9882f0976 0x2448980ab0732 0xb544b385c306b2 0x3d41c780270b46) (w 0x109c0c684510b1e 0x1f425d894b0fde 0x1182004c02b105e 0xcf41d4887f0eb6)))) (q (q (q (w 0x112c215843d0526 0x1d1c27c80ab0732 0x3d4200800718ca 0x6341e484510b1e) (w 0x252c20d832d084e 0xf540c383d10012 0x12ec3f7838f00fa 0x122451f4007905e)) (q (w 0x13bc0ff842b004a 0x2ac27d839909ee 0x1dc42d284f90b96 0x17d42b582eb0e7a) (w 0x1c57289350b86 0x634004816f01b2 0x109c1e483d507a6 0x252c1e884510b1e))) (q (q (w 0x100425d87ef071e 0x61c002882f00fa 0x10dc09f846c800b 0x1c5fa825c800f) (w 0xe3c249838f000a 0x4fc09182ea8013 0x22ca013c38f086e 0xeec12e4029826a)) (q (w 0x9e0048005004e 0x124c0b482cb02a5 0x97406b8437019e 0x1fbc00281870776) (w 0x972017c5db071e 0x9c0178143027e 0x26002838f0012 0x9e00484b5089e)))))) (q (q (q (q (q (w 0x9c17484ad0591 0x51c15440098012 0x122c083808e804f 0x1262278084805f) (w 0x52409d86e5033a 0x1f6013800514de 0x69c37281650049 0x4740a4813b06ce)) (q (w 0x1f421a8027000a 0x30bc227802e80fb 0xab2017c18700fa 0x2f6c1c486d91766) (w 0x1f61b381d707e6 0x168c03e83a71729 0x10ac43f86f10d72 0x614537880700ce))) (q (q (w 0x2f1c14e83690102 0x9415a801103d2 0xd9c0d681ab02c6 0x144c181d70ffe) (w 0x240178187004e 0x6140268b948023 0x2c7a026c18701e6 0x7a439f808901ba)) (q (w 0x1f424983c080fb 0x13453e8367004a 0x46004802f0022 0x61403a8da91305) (w 0x4458e8acb01e6 0xbc0c38027000a 0x36a450840118012 0xbc00881490276)))) (q (q (q (w 0x260028009004e 0x25ba008c3391259 0x60c46e40279afa 0xd641ab800c805f) (w 0xcf422c83da801b 0x1a3c38d874f148a 0x137c2d885af0ac6 0x15ac3ec81dd0042)) (q (w 0x2843cb8a61034a 0x1fbc228858f05ee 0x1a9c012404d8672 0x13e4055804d00eb) (w 0x163c3a38029031a 0x1e5a03ec7ef08a2 0x1f403a82f71456 0xf44228858f0802))) (q (q (w 0x1fbc1e9894b084e 0x69413888ba80fb 0x59c17b83311526 0x3b40878025008a) (w 0x61c03e811301ee 0xcb4085838f0012 0xf541e884510b1e 0x11641784bb0fde)) (q (w 0x252a03ec2790c2d 0x206022882f0836 0x107c2fc82230591 0x11641780450102) (w 0xec2040c0830761 0x27ac0c64089843e 0xd5c16a859f0052 0xa1c13f8ae5001e))))) (q (q (q (q (w 0xcf426983a70062 0x23e405280a9140a 0x9741d8808314d6 0x24002818700aa) (w 0x13b4030858f0156 0x20bc227838f008a 0x3e41784ed09e2 0x2b4a02ac82f097d)) (q (w 0xa7403a408f8b4a 0x1cac19e84c90b1a 0x1d62c785a5146a 0x15fc14382891885) (w 0x172c48984fb031a 0x16944a584d5008a 0x1d3c04780750a72 0x15ac39e80290b1e))) (q (q (w 0x20bc25d810b0156 0x28630f82b080eb 0x2a541e382830151 0xec406683dd06ae) (w 0x13241d485230a72 0xcb43a38187067a 0x28e1c7894b00c2 0x1274051854f0eb1)) (q (w 0x2ac51a870700ea 0x20bc00484bb071e 0x15b203ac00f008a 0xdc460740a381da) (w 0x14e42a5818d1312 0x15ac38d83bd07ba 0x9c40d240cf8b1e 0x4743538a0d135e)))) (q (q (q (w 0x2a2423084670662 0x61c067833d0752 0x164055887f0eb6 0x1144fa842b1296) (w 0x243a3810b01b6 0x154051825d065a 0x1d40ae8005001e 0xa0c1d840ab905e)) (q (w 0x16406c810d015a 0x2a4c08980a4815b 0x16405580ad02ce 0x140c3894b04ba) (w 0x36c417815d008a 0x15403a80a30012 0x3e02a844f001e 0x20bc22684510fdd))) (q (q (w 0xa1c3ab400f801e 0xd94012804d031a 0x1360148281065a 0x36c22880110b1d) (w 0x42c01483cb0502 0x20bc0048499093a 0x1ab202ac475001e 0x11942338523087e)) (q (w 0x21fc51a875b0e0e 0xf1c1d483dd0a72 0x2c2708551067a 0xcb43a3811d015e) (w 0xd944b780248017 0xcc4085800b0762 0x5bc227811d12ba 0x61c02a806102ce))))))) (q (q (w 0x3c022882f0012 0x57441784e701ae 0x2a4c4c9400b905e 0xe3c0c38a9702de) (w 0x4406d40259296 0xf2c24e82810052 0x3c022802508ea 0x11442c780090216)) (w 0x14005825d00b2 0x20bc227894b071e 0x23 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(2,1105953),(3,990912328102027411),(4,14698364961),(5,102264850243617),(6,1139514620849135755),(7,15436562465),(8,103366576513057),(10,8701401337294232373236341236031513),(16,129208119640178),(17,120408737988662),(19,65892287042749350055206967),(20,1135030262003892257),(21,187),(22,1040418382992457758),(23,76171477274726773384159287),(25,136905304703000),(33,8596691698436079353873),(34,14027276321),(35,67707963380129261694312481),(36,1843224),(37,7748177509188844838934),(38,2810208353144760257654464326709768576628645921),(39,14698537099),(40,121502545084448),(41,129208120254578),(45,139104395567159),(46,4612194978517769216032),(47,12214755382),(49,93702598165047054264844328),(50,123707273224246),(60,62126165327889),(61,12214255646),(62,117269973917168241633230882),(64,13892722831),(66,15100739608),(67,5111761502068101385352187964997664),(68,16174932113),(71,14020088512500852424763),(73,563012079787958289),(74,247603725516224686323537100806),(76,129207314391154),(77,1080944732324888602),(78,563003285842821152),(79,1139543211574140983),(80,30226244867657875998441506),(83,1693419988130259017),(88,26127463994128974080537096271970471788561473650703),(91,34456525915544701768908806),(94,1080987069697146934),(95,792357796619945124310748626976),(96,16174686381),(97,9335174030111171895410),(98,8634112174819372351602),(99,9335174027361251868786),(100,10551947481160811274251),(101,120960977551507),(102,39216688545572549826014866463673000076),(104,4649870087176035086122671622458606651657240582),(105,4612231017211802509372),(106,4026925088),(109,121510666289266),(116,16321753051493542756696070),(117,65893320177534707198853134),(119,932325396946477086),(120,1441220604195110944),(124,76473745587108477205397618),(125,1040451924338860179),(126,14026547232),(127,544997683828817952),(128,5050914236986641284683454893776922),(130,9335174030110030938226),(132,6288304630892586417713187142393894),(133,1008908581716049953),(136,517946396499173414),(138,4464634540573118095392),(140,1008890439305085024),(141,139104396075234),(144,981886983817388059),(151,38884462676264130927647717288361721888),(152,542281209981927381692559122446),(155,517972787999858726),(156,32439351377949),(158,542278794823679445675146977338),(160,309519165923766794971609792538),(162,132506990280849),(165,1121528813869981841),(166,131956093378672),(167,9298276029017134923869),(168,66499000662538279307149450),(170,139103993290962),(173,132506923581620),(175,4746623645332425819207001845456928),(176,33801217365467661710479232388333880489371964375074),(177,1017933924792713330),(181,1441218405239021600),(182,1058470171944542343),(185,1121522757898018871),(187,1062978719373975691),(188,1288047087694594062),(189,1288047087694561294),(190,9298240003512141242424),(191,129202415288454),(192,1121528813870399654),(193,74962034730071763123576887),(196,9298239938639344394272),(197,4612203964823819771929),(199,53332421107741),(200,1823976541990764550),(202,8855274924974552252467),(203,62126165319697),(204,436899746691670033),(205,1855545175393820704),(207,37782879903088132489469969),(208,792356586808438597562869219360),(209,13651113095330338922551),(212,132505044336838),(215,2028481148238765635681188743208983),(216,63228495937586),(218,1441184320042803225),(225,2535598340524442599377111775199264),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,111234457600773039487164461),(237,14905419600110310195234),(239,8855419053355559501905),(240,583966414772609378673503750622413647503383),(242,16926990841650492131721238),(243,1414162721943052317),(248,1324087979945549830),(249,1324114368224616454),(250,1080990919330226329),(251,1044962120432017577),(253,9150404802557564420126),(254,67705675754146449611554842),(256,594267439663483196602566565914),(257,156546506101198065766588267816342144671770),(258,9150404794864540024864),(259,792357796619918102712984354848),(261,1612345298024603689),(262,139103993348315),(264,435608955238972837932116600709331397296138),(266,139104932561010),(268,355801964828868625),(269,2066251526631850197006),(270,4612203994514123972650),(272,8855491060922825105507),(273,123708950945945),(274,39881586497192807100286866479332458527),(278,1751932143837470730),(279,1342130966025822218),(280,1058466322915647630),(281,123708950970525),(282,963203790936997240536834424849),(283,299616248301339463385859964953),(284,901329760961728956335557140559),(285,124259512238194),(286,1053944578930204810),(287,13872496542763081728041),(288,1657439569421631592),(296,1032479775902164654429017956383),(297,123698749366295),(298,1121525515335147634),(300,1121528813870252205),(301,1116994972370288697),(302,8264852994036614610977),(303,15503843343),(305,71335294263840300300902575),(307,10201333784),(309,1841990940500246534),(311,8670960626971927199878),(318,277328793864097631546246447120),(320,127008425763018),(325,1085494517749325969),(327,4746653355892999837050313785360439),(328,47521746744197034613650580761506676754),(330,7600878292668978028559),(331,39880612835046621321395870992745816074),(337,11289668611578937106450),(338,11289920815357093109778),(339,62476170258213150600646983293805625378),(341,37480390175752495332655132),(343,213311967363144),(344,224307083640904),(345,837769598330101906),(350,1414163272303001611),(351,9150512881256066441231),(353,68726725247035),(355,18136064266755552825303066),(358,5111761497232397998807281349951518),(359,136904768463029),(361,5111721883151140974732571075592214),(369,72543186917134474973069424),(371,1751918947952836614),(374,12765561280206010277919),(380,11437526317883373985814),(381,23575640055607891937320966),(386,36574286196934320937377824),(387,614054529363309102598229131288),(388,9187564043223428407410),(389,435612939698086789559169020407340656230416),(390,9297870661063897899023),(391,1139543211641249949),(394,4026990624),(395,27506087995559712257204238),(396,71952335094390630085134960507564015639),(398,4868357695575536308212293714706464),(400,14942272545964605792262),(401,15089702383366206349318),(402,1139539913844940914),(403,16175136989),(404,96722920717973624549802014),(405,14942425704640249831496),(407,15053106169082507141192),(413,11585073224685896048666),(415,14020088509751536082989),(419,9298240005718076661856),(421,14351814606019314769930),(422,2515266397298923014271456770277404),(423,120960977608818),(424,76473450479741744094765171),(425,132506923434160),(426,13892968583),(429,14351832620417824284678),(431,1825612476385536330874805383479311),(432,343043508290350041451459899711208093335570),(433,307045703955184262902748815392),(439,1013393482733314071),(441,6491148537296380846006412010512416),(442,175925887434784),(443,7870515857365382719099762496520224),(444,175925618933792),(445,8892168412026620747834),(446,307042983687595643459164323846),(447,145657469609199642671983077534381105168402),(448,136122750940485778154724214206602305159174),(449,247611886318976968973818789919),(450,15053052125886106181711),(451,23575307942155871548686342),(454,96723400707168341942788128),(455,123155906789409),(456,100957333674368742474727496),(458,1058466322848276615),(459,1040445326933483655),(461,123323420671525002857275424),(462,1657386792527667271),(463,16643981342),(464,435578046205519662110949182453532078579718),(465,2535600812172690388554471153336337),(466,9297996736012726255648),(469,960749673774033640112840310822),(471,1486246156383641610),(472,174),(480,120960977158258),(481,132506923425978),(482,960738189015586722443776229393),(491,1139543212715114672),(492,309515236545922659105659748386),(496,1058466873409667279),(499,1121523314097250473),(501,279804675603064518161664852000),(502,117270416733627991049125920),(503,139104395690160),(504,30225285546889652440727562),(506,8523413689381267292328),(507,270248416054075421),(511,129207717454022),(513,1058466322848129171),(514,13355924648407215857675),(515,86446239720617418101612566),(518,1139534415481421978),(528,4868318102952823195197803130511385),(530,124258908258418),(532,32040223802813787805122575),(535,1139543212648366268),(536,1522266157712302098),(537,1522279351851835410),(538,14698569842),(540,14161174642),(541,19109802622441665846501988808920391706),(546,594277112176858300195380060191),(547,21925134060230659347520825251581982248843505516550),(556,199018853261347),(557,5050914268421442780324224185925663),(561,127008761045127),(562,1558296054712582170),(563,1558295504352788506),(564,1612398074918617126),(565,18438295717155610491609113),(567,36574249064727902658232346),(574,511804786775564539324151757568452537450530),(575,563012631691485213),(577,921124107869225121421245808665),(578,9298276037809067155484),(579,37783175028475312430604319),(591,120407060594827),(592,369),(593,563013731606028348),(594,9335169526511544615100),(595,29319845686869884500394006),(596,981871590655082529),(597,420),(598,123709756219537),(600,15906594930),(603,193520556802080),(604,1585320401323032608),(606,9335169526511208620205),(607,10604445729),(608,66524144861216),(613,194620672491619),(614,194621209395299),(615,8670987648569691291822),(616,129208120270962),(617,15705358563),(618,15436898419),(619,15705333875),(625,914318695018381448),(629,891425031574052344718489354278),(640,63779392733266),(644,792729753094307879),(651,1121528812326477993),(652,94906506713487256108621874),(661,120960977617103),(662,409860003831472142),(665,136905372786864),(672,8892344039759516262423),(673,33853944816827836330737698),(674,307042076882518938999410982946),(675,1639378441600868396),(681,9187406333115239751703),(684,16174653585),(692,1657386792527921232),(693,413),(694,1035941174060408946),(695,1657386792259289136),(696,9335137963375833579550),(697,8892371099300633428145),(704,94909974516707936260407322),(709,8855148803290304872478),(711,1117015863494377505),(714,12765628834200420999194),(716,74962256073004392680521758),(726,132502963167313),(730,13724918087124272185396),(731,4612231017208245321760),(733,139104933027954),(734,136905640812658),(735,139104664068210),(742,1693419988130267192),(744,206716307046456),(745,321),(747,1085494517749383337),(752,1711436585663037500),(753,62129386946608),(754,1711436585126035516),(755,1139547610761887925),(756,132506923581647),(765,11585118278274758623263),(766,563013732679901244),(767,68725986557981),(768,450647957179610338971116322833),(769,886437612163849164542370693178),(770,12987052816778052313120),(771,1139531660124422176),(772,62128917176352),(773,129758144512209),(774,6510313504),(778,1441218403963764753),(779,14315123789751604543522),(780,2312442301262406305528384630046738),(783,15089887040847405711394),(784,3449143),(786,3514655),(787,3547451),(788,1139539913106604205),(792,3481873),(796,3514649),(797,1441182120080048145),(798,3318043),(799,6368961373795883989433495803322417),(805,1117015865104793657),(806,355801964828901393),(807,14499591230488700059682),(808,563012083009732650),(809,14794739135668052885538),(811,3186983),(812,8634058098081557733406),(816,1080966175620202557),(817,3219787),(818,32040223802813787805122570),(822,3186995),(825,3350835),(826,4612194978516896579613),(827,3383607),(829,53330340937759),(831,3547447),(833,1121528814205984976),(834,3416379),(836,270246216292581401),(837,2515266397298923009767857142906908),(844,3547457),(845,3285329),(846,1040451924338589843),(847,3285353),(848,139104597410001),(849,17594266599438),(851,183),(856,1072108970797892674968132771862),(857,1585329197751148561),(860,3514703),(863,1035908187906162790),(864,3187027),(866,3357573164031870754841),(868,1121528813870358736),(870,1855549573440340000),(871,1657386792527716369),(875,409868250168680467),(876,1080944184179867760),(881,436892596644823057),(882,702641815480746012),(884,1116972981198831736),(889,199018785882147),(890,30790016974870),(893,1139547610761887858),(895,1053922586415644778),(898,2974017),(899,3416427),(900,132506251952285),(901,3579028655864109285398),(902,1585335794821455904),(905,58830449360938),(906,139103321661585),(910,139103993340123),(911,2312474499490454489182211777249312),(913,3579082731498653351962),(914,1139547061341659251),(915,68723436552224),(916,3383667),(917,3416435),(918,1585329197751590944),(919,139104932561077),(921,68725987041312),(923,1630431714076123171),(925,32989308600346),(928,1139547611097432272),(929,9298276035065322029170),(931,1008926173902356513),(932,16926990841650492131688462),(934,436899193714614294),(936,1040455772629491847),(938,37781108803954884980383758),(940,1139547061006073971),(941,3514715),(942,8295815047059457006195102043095072),(943,1585329197751205905),(944,931005871798895180185370263648),(946,1012672735531866478068896120864),(947,1058470171138973835),(952,68727597850680),(964,792375319070627035314632597536),(971,8121122872),(987,931042139757982528365619109949),(988,10551803340134145040406),(1003,13577366650333239713809),(1019,10551893412126692425745),(1023,837749804301860922),(1029,32438948806682),(1031,98416425255046),(1033,68725986754589),(1035,1441184320109936669),(1037,15089999657227509891106),(1038,8634112177563386011744),(1039,17594266632214),(1041,1139547061341700304),(1043,1135006073687965820),(1045,12765628834750780792858),(1047,159),(1048,277330306866190676790396420130),(1049,15503843470),(1050,136351656902713),(1053,139104932814962),(1054,2176968032515577339926),(1056,1441184319908610073),(1066,916146359274931756155043266610),(1087,428),(1096,9298167939323516395550),(1111,33853944816827836666282018),(1120,6510215200),(1122,20771621605576233810990787261303758882),(1126,708177871660773688811612012558),(1129,123708950945937),(1132,936862535235526801),(1135,68723436568618),(1137,277330306866150144393750085666),(1138,196819561537571),(1139,990912325082046578),(1141,517972787932479526),(1142,9150621011627119288416),(1144,10551947470165694996502),(1145,708176663915671796788658708502),(1147,113813010653326),(1148,113813010899089),(1149,4464634536726169583648),(1150,3449209),(1153,436899745349632029),(1154,53330005327897),(1155,8264979067335235330075),(1157,32438814507037),(1158,193520556703775),(1159,53332488618016),(1160,8486484160886587252763),(1161,66528239034471),(1162,10551785325185745502233),(1163,3088695),(1164,127558852821199),(1165,563016481593196636),(1166,86446239720617418101612558),(1167,132506251927705),(1169,3383611),(1171,72539681625892216029675560),(1173,3481959),(1174,563016481593065532),(1175,104576695564619044209549341),(1178,120960977551474),(1179,14161666190),(1180,124255217016946),(1181,3547423),(1182,1080949679992578107),(1183,96722109187342873920225336),(1184,32989308665882),(1185,10551947470165694996494),(1186,10551974509357457203214),(1187,13893157006),(1188,8338874179505261527154),(1189,123155906691105),(1190,66526963695648),(1191,1139547610090455154),(1192,1013423728900579470),(1193,1396182408629731366),(1194,28455182449),(1200,37782510797050629058805791),(1201,1139543212648366288),(1202,136354542829625),(1204,3514721),(1205,2892097),(1207,517946946456313882),(1208,76473450461721297465753744),(1209,1134987379708313724),(1210,3383643),(1211,86445058993852977741291542),(1215,127008425853042),(1217,1008886590141939808),(1219,127007553347786),(1220,66528037625912),(1222,120960977617035),(1223,1441220608355901472),(1224,14020966716625668972576),(1227,37783174879837282938126358),(1231,3416445),(1233,1139547610493157490),(1235,1441184869798633497),(1236,503678055741790088286143465109240276279323),(1237,3416411),(1238,122105197404644304371384354),(1239,1116992773749678110),(1240,139104395591825),(1241,14698102898),(1242,1085494517078286505),(1243,1139547609687883890),(1244,1139547607540146290),(1245,139104395690141),(1247,409860003831472150),(1248,138550948626493),(1249,1585329197751197713),(1250,1035930179346415677),(1251,1040445325658185842),(1252,2213825479221526577166),(1253,10551893412126692392977),(1254,13208413754460270542886),(1255,2176931990524217401358),(1256,8633787858466026315806),(1257,7674777888649368551563),(1258,1139547061341610099),(1261,132505111175335),(1263,8486340030308973068315),(1264,10551803340134145040398),(1265,3481969),(1266,1135030266030686301),(1267,120410416210055),(1270,3449203),(1275,3039543),(1276,113813010628743),(1278,15201202598604196544537),(1280,9335065932174168686707),(1281,931005871798895159290219675704),(1282,121509995208846),(1283,1139534413400637597),(1284,9298275992726473170974),(1287,1117021357562339383),(1290,15052975560844552863772),(1292,129207717552242),(1293,129207784136843),(1294,1058466322848465038),(1295,1139547610090717298),(1296,96723216208173269390852128),(1297,1441184320109928477),(1299,517946396431958042),(1306,416),(1307,136903828127768),(1309,139102919475402),(1310,1139544860908757149),(1311,1116994974383554617),(1312,3758489632),(1313,123157516910649),(1315,139104060407989),(1316,11585073225236054728730),(1317,16174686353),(1320,1139539913441747059),(1321,8855419042361449373723),(1322,9298086821201158496334),(1326,14020088508102268911676),(1328,8121024568),(1329,3449191),(1331,7600896314770914394139),(1332,1053921485226065969),(1333,129206509232273),(1335,14698561690),(1336,851282596235452572),(1338,1441220604195176480),(1339,1139531664151781490),(1340,819742001720664094),(1343,9298167939323515895838),(1344,11437499272096421175334),(1345,8043600154838469697559),(1346,8043708259925788049435),(1347,1085491219147604166),(1348,104576031409769848825667615),(1349,554663030920027897868583698464),(1351,62126433763345),(1356,1117024661197946937),(1357,9150666047629634240544),(1358,1058466322915647686),(1359,1139544861244612796),(1360,539804123671144490682269941792),(1361,1139543212379570290),(1363,11806479223651947700256),(1364,792356586586802898517040226336),(1365,12765561280205473407007),(1367,104576695564622343550132250),(1371,9298140911124588765262),(1372,10552181678238582693913),(1373,109412029908202684592807978),(1375,32989040082969),(1377,7505387856700126030729720984199195),(1378,1085491219147350155),(1379,13356005721448725102666),(1380,1121528813870252208),(1382,8855274878243026100282),(1383,517973337956999210),(1386,127007687565462),(1387,1878069771338743868),(1388,32040223802816536584192010),(1389,6368939089060312379133258705018920),(1391,8892393607397393236000),(1392,127007687565335),(1393,139103993348303),(1395,13577312604388663763017),(1396,94906506713487256041439262),(1397,108203325485551235583762470),(1400,132506252443808),(1402,13577312604388730871887),(1404,381),(1408,927827290380279867),(1410,981868287690743863),(1411,8043618185727237677083),(1412,1085497266528444587),(1413,9335137998015349252265),(1414,886396504000121950214927532104),(1415,7600896290027943182368),(1416,702645112874147868),(1417,8855446074959296151584),(1418,517946396499173398),(1419,15100780689),(1420,14020088512500852293692),(1421,96722330548268457819308080),(1426,8634112156672665083962),(1427,8634112154473641828406),(1428,432),(1435,9187564043223227007144),(1436,1013430876330262673),(1437,123707272880182),(1441,129207784677578),(1442,13208413754460270772294),(1443,15089945614031377539106),(1449,127008291553487),(1450,129206508986510),(1453,28723388447),(1463,1139543212648267957),(1470,1040455772629557383),(1482,120410080518298),(1483,139104060145821),(1486,13208413748962376736809),(1488,15906595026),(1492,136904230830104),(1493,1801502528748806162),(1494,111838108835827811588194388),(1496,139104597450972),(1497,132506923581659),(1505,136903022723096),(1508,127008761307302),(1510,13651113095330943262770),(1511,136905372786895),(1512,15772434602),(1514,8855274911783164182555),(1518,837768498281513018),(1526,810742502202261534),(1531,8265123232005697019962),(1532,1139543212648366256),(1540,1058466873409249419),(1543,13577348635934797389872),(1547,1139543210836074669),(1548,1013423729169260689),(1551,1121523315976298665),(1554,7600743167640612773912),(1556,1058472916629209118),(1557,139103993299132),(1558,8855364996965891448886),(1566,1058466322848104590),(1570,1765440743427858438),(1574,1116991675178483832),(1576,132506722107533),(1578,124806650757288),(1579,98967590600871),(1583,30225396254380090508771338),(1590,247604330274300416515931127814),(1593,11437499272096421175318),(1598,927840490828922958),(1599,981870484633411611),(1602,8265123242997524987979),(1604,67707889381477186628796509),(1610,810742502202146832),(1624,8670956117324985655441),(1625,252569993078367505851036745734),(1627,1058466873409659027),(1630,1121530463808970936),(1631,1085497267669303441),(1632,7707855447465569746147547103592506),(1633,139103993192618),(1635,132506923524266),(1638,792729752825872427),(1640,9335137998015349260457),(1641,792729752825061391),(1643,921139219441970303187357696050),(1644,10884029392041627942946),(1650,4125806661722910743014263376384913609589063714),(1651,549957784193497929607120731413282958934050),(1652,1139543212648169648),(1653,1085491220019650705),(1657,1010267275345448851108805279782),(1658,123709823328401),(1660,1116992773615460380),(1661,9298276025712023183453),(1675,76167713706561583562072155),(1685,1117005969499996217),(1686,9150404814659709632569),(1692,1121528814205984971),(1693,1139547611097522384),(1694,7018293135022669957784852675117087),(1697,708177872841491411418101317646),(1703,9298140900131283918875),(1705,1085494517749637296),(1706,124806851911818),(1708,1117024664487215311),(1715,8855139796093801996316),(1726,981871590654828571),(1731,1058470171944542355),(1734,626446022704158281875865084041),(1738,1139531116342124698),(1742,9335169515515353694236),(1743,203417369329699),(1744,1139547061341700303),(1746,2454448890835900699883448677187600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2401217 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c12e80770761 0x20bc227894b000a 0xf74525855c804b 0x16406d8021008e) (w 0x23a02ac94b071e 0xf7203ac53915f2 0x252c1c78059008e 0xf2c02683b0808f)) (q (w 0xa402a8075008e 0x44c08b8257001a 0x20cc05280a90062 0x163c02c8011004a) (w 0x252c085874704ba 0x2c2278451071e 0x20bc0048005030e 0x20bc25f800f008a))) (q (q (w 0x2be42f040058056 0x1e7c30487aa8013 0x2e00284511486 0x1bea006c4510f51) (w 0x24dc225400f8a9e 0x960d789be8023 0x2982014c0710645 0x23aa018c8c10b5a)) (q (w 0x1c4a00cc0190036 0xec201ec03d007e 0xce455f403f87ce 0x11e01b8210808b) (w 0x1f12026c3390b6d 0x134408d4055892a 0x1d6382837480b3 0x11a01ec03d02f1)))) (q (q (q (w 0x2c1431c86250d1e 0x21fc2b5881f0d46 0x11e40488991092 0x1de20082711591) (w 0x1ec2051c6c1055d 0x64432f40a58e66 0x2b648388968157 0x31cc057c36d0c7d)) (q (w 0x174448b8a80819f 0x9c401840d789f6 0x26bc07f87ec8063 0x103c46040d98fe2) (w 0x15ac347837281e7 0x70a07aca350d0a 0x224402e40f78672 0x512086c7f3020f))) (q (q (w 0xce40fd410f850e 0x1fc43aa878a8227 0x3dc429411790da 0x21343fc884310a2) (w 0x4d666c80628247 0x1bb2089c1130fe5 0x212209fc4cd04d6 0x11920a3c7bb031e)) (q (w 0x1f420a4c90f07c6 0xa743da87c70616 0x1a640a48bf708f6 0x11ba0a9cb290cfe) (w 0x217c45187c3066e 0xd940d0814702a6 0x189434c81790fee 0x21fc59483b11356))))) (q (q (q (q (w 0x5c41c7855f146a 0x51c42541538242 0x10cc54487ca828f 0x1b0c5fb847708f6) (w 0x3240d080030292 0x189434c873702f2 0x39c07289ab0e0e 0x207c51a887f1652)) (q (w 0x51c0908171071e 0x57606e802082af 0x5aa0b2c121103e 0x228c3e18699066e) (w 0x5940ab8b2910be 0x54c0b8838f028e 0x15245cb41478d4e 0x21b40188a4082a7))) (q (q (w 0x55e056812d147e 0x12741878a4718a9 0x5962a4811b1616 0x59e43181af1085) (w 0x5a645e81af10ad 0x1c4426c8239116d 0x17c1a581af030b 0x207c43f86250192)) (q (w 0xa7418541878e6e 0x2184458884b031b 0x59439b8187114e 0x157c2ed81570fee) (w 0x21fc3128a350e0e 0xd94594867f0d32 0xd2423e4165828e 0x16944c78a410c0a)))) (q (q (q (w 0x1ff451f886d02d6 0x2b40968b071a9e 0x2ca434c887f12d2 0x21620c3c56b0e7a) (w 0x5240a7847903c2 0x21fc3128179103e 0x212c55388b2831f 0x63c43088b1033b)) (q (w 0x13840b28187031f 0x1a6451a89ab0abe 0xa9a0b2c3651652 0xbdc302816b0496) (w 0x217c45188490706 0x5944048899112e 0x25a42af84e106ca 0x1cf4594869910fe))) (q (q (w 0x5961d880050ad6 0x61e4308aaf10cd 0xb9a0b3c16710c1 0x214415783a90dae) (w 0x21fc31280c9109a 0x941a58184834b 0x5a423b8605034a 0x32439b89690292)) (q (w 0x18940bc8071103e 0xcc44dd414990fe 0x524458884b02d6 0xd940ab881f02ce) (w 0x26ac2ed81470abe 0x1c1c39b8b290d32 0xec40b28059146a 0x63c1b2815680b3)))))) (q (q (q (q (q (w 0x1a6451a89ab06ca 0x141d880591652 0x130417b803080b3 0x228c3538849028f) (w 0x16444b81710e8e 0x59658b877680b3 0x5a648f836f0432 0x1fdc1b78cf50eed)) (q (w 0x125c0b4812112ee 0x21fc31283651086 0x96c3b841698762 0x33020c7c86d030b) (w 0x21bc0c7891f1382 0x21b451a899f02d2 0x1c541b7416980b2 0x69642b82bf031f))) (q (q (w 0x152414a8287197d 0x247c3e341a7871a 0xa741b781e70616 0x157c0d3873700be) (w 0xec41b2806d07be 0x19fc1d88365034a 0x2ca434786850e0e 0x15ac4df852d146a)) (q (w 0x69e0b4805907be 0x215c46e83391491 0x6b64268ad88357 0x3a20eec54100c9) (w 0xc540e682a10606 0x7744e08519004e 0x14b4038806f137e 0x6ac0b88a350d0a)))) (q (q (q (w 0x28d434283b106ca 0x1640b4812d034e 0x291c5384169800a 0x25c42aa8b171362) (w 0x2bc41b28aa30986 0x9c419883ee834f 0x210c260816b03bb 0x1c405b41e186ca)) (q (w 0xdbc351881f0dea 0x247c12d83651086 0x21bc497898f0f7a 0x1a6451a89ab03c2) (w 0x21fc31280c91652 0x14c1d8886710da 0x288a0f1c05902d2 0xa543dd8715106a))) (q (q (w 0x94c0fcc06503d3 0x10fc0018baa83ff 0xea4544882b0dae 0xd940ff82070007) (w 0x26fc29680710762 0x1cdc06481e3025a 0x26ac38386250d32 0xf7c51a887f1652)) (q (w 0x1402c816900a6 0x24fc48f8a8282d3 0x7fe48f87a083c7 0x64e0b884a90326) (w 0x212417b81e31079 0x2ca434c83b106ca 0x5a442f88a30326 0x11ba02cc17100b2))))) (q (q (q (q (w 0x97c29641698672 0x78e38a87768327 0x846449838d108d 0x8441a883cb0501) (w 0x1a9c594869900b2 0x82411583808423 0x289c54080e7066a 0x26fc296846f0982)) (q (w 0x224c44688471a56 0x2224402885d150a 0x87e594867f02e2 0x95e2b984191aa5) (w 0x1a9c108821f09ae 0x2a9c44a421180b2 0x97642e8893108e 0x21b451f877110dd))) (q (q (w 0x1a6412e819304bf 0x16410886a71652 0x185419a89ac8423 0x9fe1738191078a) (w 0xa0e1878a7718a9 0x34ac18a83311545 0xa2602c82110d4e 0x2f720fbc51303ed)) (q (w 0x2b82149c30f14ee 0x1ef4391874d0856 0x7dc149812117ee 0x25fc1c981a710c2) (w 0x31542aa8a468527 0x210c4da805b04ae 0xe4c4bf829306d6 0x95e144821102e2)))) (q (q (q (w 0x1a403582bb016d 0xc54351881f0dea 0x322448186e480d7 0x25c403f82711306) (w 0xe4c4e983fd1aa6 0xa0c0e88bc88527 0xff4149897100fe 0x25fc0d3841913a6)) (q (w 0xe4c0fb89c706ca 0x95c144821102e2 0xff41348d5280ff 0x175a0d3c3930832) (w 0x69c1b541f7850a 0x5c4144807f034f 0x1a9c695831480ff 0x16442e88950672))) (q (q (w 0xf342bc421180fe 0x9c427d84190352 0x1a6447e83790ba2 0x6a638686e70dbe) (w 0x107454383cd15bd 0x21bc51f81a910c2 0x345c55541a990da 0x2b544d580ed0232)) (q (w 0xc5c4a1842b0c8a 0xedc1d380670116 0xe4c4c383fd08aa 0x9c410d40ed8832) (w 0x113c6a98067106a 0x4b4076841d1066 0x84403f83930352 0x1a9c0b8836b0d4e))))))) (q (q (q (q (q (q (w 0x24640f580d680ff 0x5c40d340d79792 0x1fc3538059110a 0x10244a64059800a) (w 0x2174436886110d2 0x3b61a5861680ff 0xcd4199803904f2 0x202c1c1852d137e)) (q (w 0x215c46a829d1282 0x46609688bd1042 0x214c40c88b90049 0x3fa0d4c60900b2) (w 0x223c44982119a56 0x1643538b130352 0x95e13c83808353 0x39c29684c100de))) (q (q (w 0xa7423781e5066a 0x203445388b1115a 0x6a4443884b0c96 0x1a9c02c8b13025a) (w 0x9a630488968353 0x1640d48885113e 0xa260df8a068353 0x1c541b78b1712ed)) (q (w 0x246c22e881e8527 0x159c2b1834b0722 0x173430b86a90a0e 0x21bc2d283451036) (w 0x1cf43bb80c90526 0x189435c827504f2 0x13042b58315032e 0x210c51f886910fe)))) (q (q (q (w 0x218c3fe885d10da 0x1eac52888d6854f 0x2a642108169044a 0x1a9c153812d10a6) (w 0xaa627080590352 0x1e04260833504ad 0xab614a82050ede 0xad638a836f1675)) (q (w 0x209445f82570981 0x95e19a833910b2 0xad412b896f1675 0x26fc0378071055a) (w 0x464154864d0a5a 0x6a435382a7025a 0x1e7a12bc4e100b2 0x224c4238237089e))) (q (q (w 0x1a9c153812d04ae 0x8de0d4805909c2 0x229454187150ef9 0xbdc5538c73032e) (w 0x1a6433f86a71092 0x217c451889f1652 0x6a602c81a9046e 0x2ce211bc4130d99)) (q (w 0x21a212bc49b037e 0xa9e0d480590326 0x21b451f80ff10c1 0xad617b80fe8553) (w 0x20ca164c39307fd 0x65c3bb82d58106 0xa9c51f82e98762 0x6a40c981a90d4e))))) (q (q (q (q (w 0xbae0cb889e854f 0xec417582d50ef9 0xbae451884905ee 0x1640d486a7054e) (w 0x9442941a9800a 0x223c45686a7054f 0x227c45c881910d2 0x94c429430f80b2)) (q (w 0x227c18786a7137e 0x2182187c05910d2 0xccc03e43178c12 0xc54520834b066a) (w 0x2034453864b1096 0x14b44df806f0c12 0x1f618786a7062e 0x1f44498211110d))) (q (q (w 0x221203ec30f0d4e 0x1f6187807d04d2 0x2aa134c2890ef9 0x186437a806301ce) (w 0xea413a82790dae 0x28fc43384c102d6 0x1a64431886d1086 0x2ca449d80c90cfe)) (q (w 0x2ae51a87070e6e 0x215c0c181a511b9 0x21440c782068307 0x1c40c182ad0006) (w 0x4b429689bf0c9a 0x1a6406487370156 0x21fc3ad8b291276 0x9a2001ca350e0e)))) (q (q (q (w 0x65c49f88a50662 0x212417b8aa702d6 0x1a640b8885f1146 0x1f418786a71652) (w 0x65c38a877a8157 0xc6958aa104ba 0x1a9c59486990156 0x5c4187807d00a6)) (q (w 0x21a2001c1a909c2 0xc02c8a3f05d2 0x64c00140538d4e 0x22c171405380a6) (w 0x19409c87ba80fb 0x1a9c02982ea8117 0xe00280590006 0x12e2029c4cb1759))) (q (q (w 0x2f744b48b6f08ea 0xe34585809f0d2e 0x21bc2d288fa80b3 0x21742058a3f10da) (w 0x1641d840ab90c2 0x21843bb840b0156 0xc42e886d1086 0x275400140598d4e)) (q (w 0x18ac12380568157 0x18c41a5831b012e 0x1a3c34a81291246 0xce407881171392) (w 0x237414e840b139e 0x208442b878b057e 0x130442c405782e2 0x15e02b80978e4e)))))) (q (q (q (q (q (w 0x15e02b80971125 0x189409cc34b0469 0x2bc17886870c2e 0x199a0c1c27704e6) (w 0x39c0c9c22f0322 0x4940c1899712c2 0xa7413981170252 0x215c3c582bf11ba)) (q (w 0x45e0b888bd1042 0x197c67389f700c5 0x64409486e28307 0x1d2407280e70306) (w 0xa7417b827304ee 0x216441288bf0f1a 0x102c46041a589c2 0x8be353805e8353))) (q (q (w 0xce411782f70b6d 0x2ac02b8117034a 0x69628f86a700b2 0xbdc0b48175132d) (w 0x5c40d28295061a 0x1640558057022e 0x225202bc51f0d4e 0x15c444884701ea)) (q (w 0x2ac02c86a70a3e 0x22cc325804c80af 0x2ac02b81179162 0x2f7202bc6a700b2) (w 0x12445b7837b19a2 0x1b040294059813e 0x97a029c2af0dd6 0x1a9c001884300b2)))) (q (q (q (w 0x147c07a405980ae 0x27e42b88dd117a 0x1814240832b00a5 0x1ca44cf89691632) (w 0x213434786910d2e 0x93400440538b4a 0x3c453a820f04fa 0xce42d28053131e)) (q (w 0x138442687f910b2 0x2e52004c51f08ae 0x334c2c040538772 0x1f4c029811d0436) (w 0x248c4a981e703d6 0xa741bc868f0cee 0x824088416985ee 0x157c19a833304fa))) (q (q (w 0x22fc41282f70122 0x90c0c881828223 0x31cc18d801d0412 0x1a3c33b892312a6) (w 0x4a4092811102d6 0xbdc14e851f09c2 0x64a088c8bf104a 0x1a140bc858100de)) (q (w 0x2a0433e86790c4a 0x394073827d0412 0x11bc0f283350666 0x209445f81690222) (w 0xa1c048855f0a3e 0x13417b829d0762 0x275404f800905ee 0x1a9c02b809100b2))))) (q (q (q (q (w 0x2252004c0030abe 0x27c0048d2b009a 0xc353805913aa 0x1a9c02c89d5022e) (w 0x15e03f80098006 0x2bc67283330629 0x9d413c86270e56 0xa741c18b29146a)) (q (w 0x22f4410885711aa 0x1bb426581b080b3 0x10ac36c80130646 0x2f546ca84951812) (w 0x206428f8171023a 0x12546154013829a 0x4c2378331127a 0x164001819510a6))) (q (q (w 0x1824270851f0bb6 0x4e02b80090d4e 0x224c1d883650421 0x4e0048013111e) (w 0x22f442b80f511b9 0x2a6402688d680ff 0x1a9c304851f00fe 0x24600980570012)) (q (w 0xec41b280f5108d 0x4c0488889112a 0x4d2009c0570a3e 0x24619a833304f2) (w 0x192c14e816b0706 0x1a3c33f86a71096 0x22c4443856b1652 0x4c456880d114e)))) (q (q (q (w 0x26270800900ae 0x1d0a009c3250005 0x4e0018013086a 0x1c41c040098012) (w 0x1a8c13a827900de 0xa0413740578706 0x27e1df83b1072e 0x22088c4011299)) (q (w 0x331a004c003013e 0xdac211854b1612 0x1a9c0b880030012 0x1642ed807e822f) (w 0x97a02cc89310da 0x1a9c00180090e3a 0xc5467a883482d3 0x1eec4298337040a))) (q (q (w 0x60e38a876a82eb 0x2cec17b82531629 0x45c02c81690012 0x166270851f0d4e) (w 0x4a08bc29f06bd 0x1400482c900b2 0x1f4414e81e68013 0x9f2009c86d10ae)) (q (w 0x83c17882290352 0xa741c18a7511be 0x21b442b88b111ba 0x9742af88bd1042) (w 0x242b5868f040e 0x22fc0c640598d4e 0x36920b4c859104a 0x263c19f884d0ff2)))))))) (q (q (q (q (q (q (q (w 0x5a42d28aa714ea 0x15ac3a7868f0352 0x67404b84ab0c42 0x974103805904be) (w 0x1a3c2af800313aa 0x16600486a70ad6 0xcd419982090269 0x654260816b1502)) (q (w 0x206445c88531532 0x12ac310856b0d1e 0x136c26e8af4831b 0x1384304818c833b) (w 0xde414e8090834b 0x201469588470cf6 0x15ac34781a51112 0x13840c684ab0c42))) (q (q (w 0x246048816a834b 0x212c32584c1053a 0x6340d2880d114e 0x1a3c3108a9b1626) (w 0x164353856b0956 0xd2a02cc00509c2 0xabc4f087b900de 0x3ec374418d8556)) (q (w 0xc02784d716fa 0x1a7437441a58012 0xfd4172875101ba 0x24645e4851303d6) (w 0xc6a0d8c857009e 0x18840d841e58452 0x69442b84ab053a 0x2426b800310da)))) (q (q (q (w 0x2f2407d81d0834b 0x135c07dcb7d009e 0x6c600480590006 0x298412585a91061) (w 0x2304260816b0f2e 0x1ff44308843147e 0xbdc06b41d189c2 0x1a640d881d100be)) (q (w 0x135c2af81a51652 0x135c6ac80590012 0x16600280590012 0x10d407d8d5515a9) (w 0xb1c51140d7809e 0x15ac347811f066e 0x15541a7857a81f7 0x4744d941a5892a))) (q (q (w 0xce453a81b1858e 0x15ac34781a511ba 0x22f4410838304e2 0xc07d87d11126) (w 0x21b40b8858f00b2 0x163c54d86a710ae 0x26d414141a582e2 0xf020e8c49506d6)) (q (w 0x183440f8475023a 0xc21a8ad501ba 0x5c42c788b1034a 0x11d425b41a580b2) (w 0x86e2b583c10db6 0x26340ea81d70475 0x75621a849511ce 0x6a413889b10eed))))) (q (q (q (q (w 0x8ee421885d0982 0x824339810912a5 0x25a4310827d0736 0x12ac0d483450496) (w 0x21bc260867b16b6 0x1ff4431855f0476 0x69451f884310ba 0xf5a084c0590d4e)) (q (w 0x19ec13883310962 0x74211dc2f70982 0x7460b181d50732 0x298211dc23b0045) (w 0x2254412860511c6 0x92c19c833312d2 0xbdc04b867b16b6 0x39c0bd42478046))) (q (q (w 0x138411d824682f7 0x16400181090abe 0x22ca084c6a7034a 0xc543e2833903a2) (w 0x2184425864b01f6 0x16400181710212 0xaa443441098d4e 0x42411dc6a703a3)) (q (w 0x3fc0ea820084d3 0x26cc225811d0732 0xbdc21a883d01ba 0x16400182690046) (w 0x75608486a7034a 0x3fe51f80ff10d1 0x3fc01182b5048d 0x16400184e103aa)))) (q (q (q (w 0x3fe08486a7034a 0x58c0c884c70809 0x394383833303b6 0xc5413a827901ce) (w 0x22b41c18057146a 0x229c443884b0c96 0x3fc4558861101a 0x16400480030212)) (q (w 0x35c07fc0050d4e 0x34b206bc00300b2 0x17c42f785570b7e 0x2b5406e804a8213) (w 0x12e011843505ee 0x305c69685bf1761 0x42624881f70212 0x69406b804b01fd))) (q (q (w 0x207a025c00300b2 0x9aa014c6a30052 0x16601480e701ca 0xa5206bc48d1401) (w 0x33e44f084ad01f6 0xc543128a3f106a 0x1a9c025800310fe 0x2ae05589c101ff)) (q (w 0x207c3fe811710b9 0x56458a86f50d46 0x69641a836f022f 0x115c0558b3b123e) (w 0x2ae353804b0006 0x4c0eaca3f0c0d 0x12343538b290c4e 0x1daa100c0030096)))))) (q (q (q (q (q (w 0x1f1c02b8247831e 0xcdc0ba86cf0f6a 0x17c429c82011602 0x1c6c07f83310cc2) (w 0x123435380ab0ad6 0x69207fc04b0006 0x35c07f8b3b037a 0x1a9c025800308ae)) (q (w 0x5ac069885881ff 0x45a0bac9c10026 0x2cec01782f704a6 0x3fc05f820702ea) (w 0x15ac594868f0c4e 0x2400184570156 0x2782055c6a70096 0x313207fc7bb03d2))) (q (q (w 0x291c2f88adf182e 0x108c0fb85550212 0xa544f04109891a 0x20d467c81c101f6) (w 0x2bc44e08315147e 0x42443f86250916 0x1a9c025817106d6 0x2c2084c0030156)) (q (w 0x1a8c40f82670ffa 0x247c41a836f107a 0x1894084815900ca 0x115c2b5887f0c6a) (w 0xc02586a7095e 0x12340ea886c8163 0x42602586a70006 0x1f340cb82471079)))) (q (q (q (w 0x1a3c07f80fb19f2 0x3fe43f86250ad6 0x2084102836d0705 0x2a6417b8715117a) (w 0x17c208bcd2b106a 0x45c18a83310962 0x123408480ff00ca 0xc05586a70096)) (q (w 0x415240ff8162 0x195c336806303e6 0x263c1a482790c2e 0x21bc260816b0e3e) (w 0x1ff44368843147e 0x188405584e110c6 0x15ac34780bf0956 0x607f86a70162))) (q (q (w 0x1fe415c80b306fd 0x3ec0f387b9109a 0x35467c820f023e 0x21fc31289c1062a) (w 0x20f2031cb290c4e 0x19401782f704a6 0x2fc103800100c6 0x2c407f856b0d1e)) (q (w 0x6353804b0012 0x2d4a055c3b31269 0x12c0008003083a 0x2a6417b802e8163) (w 0x135c0588d58805f 0x2aa058c0090002 0x12c00180b10916 0x2182000c0050002))))) (q (q (q (q (w 0xe42f885d1a7a 0x522025c6a71085 0x21244258847160e 0x1d6c383804b0d4e) (w 0x135408d887f146a 0x12e2af85db0002 0x12a055c33707ed 0x174c1c6404b93aa)) (q (w 0x426a811a8163 0x1f0c3e3802481ff 0x289c07d8b010396 0x48400181a11492) (w 0x1d6c2b5868f05ae 0xe594862710fe 0x2e7437a82430d15 0x59c260816b1576))) (q (q (w 0x219c51f8865164a 0x218c3fe885d10da 0x15ac34782d710be 0x28d438384ab14c6) (w 0xe00181590002 0x21fc3ad812d0291 0x169c0c681988213 0x226c42a830b0c0a)) (q (w 0x42440488991146 0x15ac36d868f05ae 0x27b4310887f0c4a 0x2212084c29d0956) (w 0x1fdc1854117843e 0x2b440688a71162 0xc14e81170212 0x18942b5868f05ae)))) (q (q (q (w 0x1c1c255862110fe 0x2754001c001146a 0x157c2ed804b01fe 0x426a85e88097) (w 0xc426040ff8096 0x21843538843147e 0x1b5c1be403190da 0x14b400b87130a46)) (q (w 0x3f41fd4109937e 0x19c3838109074e 0x233c29684c9146a 0x157c00088a3118e) (w 0xe9c20c83fa82eb 0x28d403387070212 0x207444b88ab0a5a 0x4441fd418d8abe))) (q (q (w 0x28d43838109074e 0x214459380eb00ce 0x6340ba86a71092 0x157c2ed800102e2) (w 0x42601880ff0096 0x289c0338ccd0761 0x636096852d0223 0x12c2ed814702e9)) (q (w 0x51e018810901fe 0x1a3c1c08615070d 0x6407282290456 0x14b44df8a270ad6) (w 0x203445388b11152 0x51c44b80ad1156 0x12c1ef80010212 0x11c200cc03101fe))))))) (q (q (q (q (q (q (w 0xc608e811f1b3a 0x1f1200cc9d50031 0x12e08e811f1352 0x215a07fc0190475) (w 0xd9405e41098d4e 0x224a05ec0190762 0x185a08cc8a30232 0x2a14529835b033a)) (q (w 0x334c513414782e2 0x74104814702f2 0xccc19a81eb0392 0x5ac4a98271107a) (w 0xec408c84c105ee 0x6405e82d7053a 0x18942b5871b0d1e 0x2f6255862110fe))) (q (q (w 0x16a412187890cc9 0x212c3b08a270982 0x221c06483b106ca 0x225c05688a71162) (w 0x1cf43478019017a 0x188443f86250ad6 0x64a05ec0010956 0x25bc0728039066a)) (q (w 0x5c3538857144e 0x228c479812d0a5a 0x21fc31281711042 0x161c0538b0c8233) (w 0x119c40584770b12 0x1cf401d80391556 0x298c43f875b0ad6 0x198c1d741478956)))) (q (q (q (w 0xe1c03986d70c5a 0x26fc11b8017028e 0x2c1c42984fd0a5a 0x213c42687f91092) (w 0x185a039c0010ad6 0x51e096835b1132 0x8240a3811102f1 0xcd40f581c9003a)) (q (w 0x254c138883d0666 0xa7426082f702d6 0x1a3c08c86a700e6 0x188443f86250ad6) (w 0x10a200ec3df0956 0x289c2d4827504f2 0x1a9c42587610982 0x229c45888ad0a5a))) (q (q (w 0x2f400e8897015a 0x64000856b0e7a 0x5e200ec0ff0a3e 0x185c1a5835b00de) (w 0x9e407383150666 0xe0c02b80af04ea 0x224c1d8836510ae 0x23544368821117a)) (q (w 0x2ca4313887f0c4a 0x2f61b2885680e7 0x14dc0188227144e 0x21b403984cf077e) (w 0x21a2039c51f09aa 0x44600c80ff961e 0x15a43bb84011961 0x14e42b5871b046e))))) (q (q (q (q (w 0x44426783bf0a62 0x1354434886509fa 0x400c801d00e6 0x1fdc09482968223) (w 0x2a04185833503da 0x6541d8816b107a 0x230c35388531532 0x1a3c44788191172)) (q (w 0x188443f86250ad6 0x32ca08cc0010956 0x9d413c80e70666 0x130402b816b12a6) (w 0x22d4408884f053a 0x18842b5868f1116 0x182410841758956 0x1cc08c83b106ca))) (q (q (w 0x40888019003a 0x1f44fc86d88233 0x6561df804f029a 0x66626a8365099d) (w 0x289c041811d1879 0x359a0d2c84f0f06 0x8c41f08083092a 0x69427e85690802)) (q (w 0x2ac0ca82370332 0x14c429b8539044e 0x1c6c08c84cf077e 0x1cc26a81110ad6) (w 0x20e0008019003a 0x2d1c29c83850ad1 0x16a42d383310be6 0x13040b584950b46)))) (q (q (q (w 0xd9442581a10ec2 0x229c40688870762 0x7403988a909fa 0x1c6c3478019115a) (w 0x4041856b0e7a 0x1f1424a83e08223 0x89c2b480ab0802 0xefc29885370a72)) (q (w 0x15ac27e871b0222 0x20c43088a9115a 0x6400084d500e6 0xc429401d803a) (w 0x182400e80190bb6 0xe00e86a7022e 0x8ac1c3863b0701 0x39c0728a270452))) (q (q (w 0x23cc42b812d0a5a 0x22f441088a3119e 0x18942b5868f02e2 0x894429407390fe) (w 0x19c4a340839532 0x3ac5a283890223 0x298c0b8884f164e 0x74403980830956)) (q (w 0x7400183df0d4e 0x20c15a80190002 0xf7c35381d100e6 0xe00c801d0006) (w 0x1b5c173842d055d 0x32142028a890716 0x225c43f875b110e 0x444453880d1156)))))) (q (q (q (q (q (w 0x14b45758389003e 0x22c445488ad168a 0x207444b88ab10c2 0x1c1c2558a630006) (w 0x400c801d146a 0x101419a82968007 0x132441e8315173a 0x230c4658a9910a6)) (q (w 0x1c1c2558a63111e 0x1ce00083b1146a 0x9d413c801f01a1 0x10242f18b45080a) (w 0x21345938aeb0c0a 0x15ac36d8851108e 0x298c27e88e50e0e 0x1cc0ba82b50956))) (q (q (w 0x28d43538b131536 0x1ce0008019003a 0x12542c8842b0a55 0x215c00984c9053a) (w 0x12ac4f688c7119e 0x242009cb290c4e 0x213c14e84c105ee 0x1a3c46188b51022)) (q (w 0x20e25586210ad6 0x1b64048c3550761 0xec2068c04f029a 0x2d141c480fd11b2) (w 0x15ac11b8775164e 0x42558a630106 0x74400980d1056a 0x6400e80730d4e)))) (q (q (q (w 0x3332009c0030002 0xec42b7852904e2 0x1c6c44383e507d2 0x19c00880670ad6) (w 0x5e41c481eb01ba 0x2d1457588ed103e 0x22c445488ad0096 0x4c40e88ab10c2)) (q (w 0x298c4f687070006 0x21fc2558a350c4a 0xe0008019003a 0x21bc009c73310bd) (w 0x28fc11f87648033 0x16941cd86a71086 0x21b4437886510ba 0x1cf436d88630ffa))) (q (q (w 0x7600080030ad6 0x9f430b835b0fed 0xccc19a81ef0412 0x209414e816b12a6) (w 0x12e4648859117e 0x1fe4039c301115d 0xce453a898f0bc2 0x25c02585a5154e)) (q (w 0x74353825d00fe 0x15ac3a7868f0abe 0x12ac310887f0c4a 0x76000851f0006) (w 0x263c025c0730bc1 0x169419c8a750e4e 0x218440688b11166 0x1a3c3a7801d00e7))))) (q (q (q (q (w 0x157c28f80030ad6 0x228c67d8486803b 0x3d405e407f91ba 0xce403f84cf017b) (w 0x147c45e886d11ba 0x217c0cc825e80ff 0x3b2068c86f0e66 0xccc19a80390f12)) (q (w 0x25c42c816b0b02 0x20946a189bf0d4e 0x5c44528d4f117e 0x21fc312856b0d1e) (w 0x2ca431384ab0c42 0x934404854281d7 0x263c2f084a30602 0x169419c872714ea))) (q (q (w 0x15ac3a7868f01d6 0x39c1ad861681db 0x160430a82730666 0x21640b4816b019e) (w 0x89c04788bf104a 0x14c429b80970a72 0x34407683bf0332 0x1a3c28f84d500fe)) (q (w 0x12ac310856b0e9e 0x1cc0008b290c4e 0xc2b5868f0e9e 0x7600e855f0a3e) (w 0x244a039c3651095 0x21a443788650b4a 0xe540bf407f90da 0x3ac6c384cf009e)))) (q (q (q (w 0x237446b8609112a 0x422047c07f09aa 0x2a62067c8bd01ea 0xce418a80831226) (w 0x23c06786a70b4a 0x147c001800100fe 0x454039408f803a 0x169427e83390762)) (q (w 0x22c445488ad1166 0x400e808f10c2 0xe8c20a401d8006 0xcac1cd83ed121e) (w 0x19c4339866d0d36 0xb5c12f40738cde 0x163405d80730546 0x1cf44f6898f014e))) (q (q (w 0x12ac2af869912d2 0x169443f85010ad6 0x2194592807f1652 0x218c3fe886d10de) (w 0x634363843080e7 0x7ac07284410c3e 0x16442c68333066a 0x2a045ce82710dea)) (q (w 0x25c14e82f702d6 0x298c4f686a710b2 0x132425586990cfe 0x22fc41288d11652) (w 0x7403988c911ba 0x149203fc0010006 0x9f2047c2290a7e 0xbc409486170272))))))))) (q (q (q (q (q (q (q (q (w 0xec41b288570356 0x189c383820f011e 0x28d439383150c4a 0x233c43f84c91652) (w 0x157c45e8821118e 0x74039807f0672 0x12a067c0010006 0x1c9c18a874f05fe)) (q (w 0x34640a83390ad6 0x21343fc80a70141 0xbfc180833f109e 0x1cf43a7848105ee) (w 0x15ac306831501a2 0x33c35385a50672 0x74039855f00fe 0x216203fc0010006))) (q (q (w 0x237446b86a7056a 0x346573832e819f 0x2974075c75d0a76 0x208446388cf11aa) (w 0x15ac3a7871b117a 0x3f618288ca81db 0x34c46180a7124d 0x1784240824d01fa)) (q (w 0x3b42d2898f0c1a 0xce43938a75041e 0x1a3c39e874f019e 0x4039807f0ad6) (w 0x282039c01d0006 0x29c19f820f087e 0x1d3c18a892d131e 0x1c9c280868f0e7a)))) (q (q (q (w 0x22cc2d2856b0672 0x203445388b11152 0x1cc40e88ab10c2 0xe0008003003a) (w 0x335c18885470a49 0xcd430f87170e72 0x7625589ed0666 0x474096840d1145)) (q (w 0x10ac150829906fe 0x208445e85010b1a 0x1492039c4ab13da 0x4da03fc229049a) (w 0x7410980a18412 0x33e26483151482 0x34e46e87250005 0xcdc3e8849b1855))) (q (q (w 0x422076c86d0662 0x22f407680d5015e 0x147c594862710da 0x1e2c58b87d0815f) (w 0x21b40578197102e 0x642057c56b0d1e 0x5e438980170076 0xa841898311103e)) (q (w 0x187c0ed873919ae 0x21fc3128333066a 0x228a01dc4ab13da 0x2b0c17683a70062) (w 0xa842c3844306fe 0x1ce43d78cd70906 0xb043c58b470e2a 0xec06a807304f6))))) (q (q (q (q (w 0x237441088bd0416 0x21fc3ad856b0d1e 0x132425589ed14c6 0x290413c803a8063) (w 0x233c2648031062a 0x235451a8707015e 0x231c43688dd01a6 0xc00088bd1042)) (q (w 0x1f2448f87a68063 0x9c43058ce880e7 0x1294198854901aa 0x5e2057c00109aa) (w 0x37c1d0819100d2 0x185c13e823501c2 0x141453040d383b6 0x1ec41818a4101a6))) (q (q (w 0x27041998335123e 0x209445f886f0abe 0x21fc312856b0d1e 0x2ac01c8ad881bf) (w 0x1ec448f87d3119a 0x35417f83030602 0x21fc31280df062a 0x38645f886f02e2)) (q (w 0x2322076c36f18e5 0x428f80af01c2 0x2472057c0030062 0x1b648f806d13aa) (w 0x2174070c41d1045 0x189438a877700da 0x2b1411e40fd90fe 0x9f410c86b114ce)))) (q (q (q (w 0x210c5ce836f122a 0x5c43de834306ca 0x21fc3128b290abe 0x1ff443184ab14c6) (w 0x96c520824b0f36 0xd3415d86f48213 0xd944218b9d06de 0x298c25e810902b2)) (q (w 0x21943fe88630956 0x96c520824b164a 0x28fa07ec3b101fa 0xc407e83150d4e) (w 0x3f600080af0006 0x1dac03680e10f81 0x214036c91f0e2a 0xc0c000887f0c4a))) (q (q (w 0x282070c3370006 0x1f1c3c780d30a0a 0x2863e587c90f6a 0x284084c36500c9) (w 0x15ac347855f01da 0x12ac310887f0c4a 0x21fc312806d1482 0xccc19a80e10762)) (q (w 0x2bc0188003066e 0x33e2036c0fd0002 0x21340ed40a186ca 0x5c150819106ca) (w 0x79c0e582430072 0x28405587b913c2 0x2ca4313887f0c4a 0x1a3c0b580d50762)))))) (q (q (q (q (q (w 0xc5418082ff0ad6 0xec408480028143 0x3f4036816b0142 0x1b6018856b0d1e) (w 0x47c0f382a106c1 0xc043d8891f0fa6 0x37c18a82ff0606 0x21bc4648b290c4e)) (q (w 0xc00080af00da 0x93c2a2406d8062 0xbfc180836d181e 0x15ac38d89890143) (w 0x1b443487fd10c6 0x147c00088650062 0x96c13d81e2815f 0x31b206fc31501aa))) (q (q (w 0xc041b68c0f0a7a 0x15ac38d82f705fe 0x38606f87fd10c6 0x197442f829303e1) (w 0x16a43bb864f153e 0x65c13a82790b46 0x7c0708a411406 0x219c5928aeb0c06)) (q (w 0x21a406f8331015e 0xc43187fd10ca 0x15ac39e806d0062 0x12ac531887f0c4a) (w 0x2843d340af8002 0xc0c3d587a50f26 0x1eea070c51f14a2 0x126c30340fd8d4e)))) (q (q (q (w 0x188407680fd0213 0x60a07ec3370956 0x3f40848661032e 0x15ac38d833701c2) (w 0x2ac21489e081c3 0x90207ec87f0c4a 0x6fc3ac84c50a72 0x1da407e8b110936)) (q (w 0x1e9c27e827b04ea 0x15ac38d87ab0f4a 0x426180830305fe 0xe400b82a10325) (w 0x27840f381cb0486 0x21fc31280ab0f72 0x422088cb290c4e 0x38418a80d5089e))) (q (q (w 0x403680310a3e 0x122070c0af0006 0x7c62240498606 0x132432784e50213) (w 0x1f1c27e827915d6 0x19844e287cb0f6a 0x1e1c13b80d2822b 0x206445c87ab162e)) (q (w 0x262458b8782822f 0x3b408a8117032e 0x21fc312856b0d1e 0xcdc2558a630c42) (w 0x12452083350666 0x4245a240ed889e 0x1324575807f0c9e 0x1eac3d287930f4e))))) (q (q (q (q (w 0xc0c180844f0f52 0xc5406a816b05fe 0xc05780e101da 0x15ac347806d0062) (w 0x28d438384ab14c6 0x2840be40af8002 0x22fc464856b0e36 0x28628f88d7104a)) (q (w 0x2840b586a710b1 0x42b5868f0062 0x31b2050c06d015e 0x209445f82f70602) (w 0x21bc19a8333003e 0x13245a28aeb02fa 0x12ac53188c911a2 0x9d463640e191ae))) (q (q (w 0x3540b582ff0602 0x2d1400f80e1062a 0x28446884c915d6 0x232445f882511ae) (w 0x12ac3478a63015e 0x1b401880010ad6 0xc7c12180d2803f 0x189c43f8625025a)) (q (w 0x1c9c10783391652 0x15ac347884114ea 0x1e2c13980d28063 0xc4451848f19d6) (w 0x1f4448f87af1082 0x1c9c53a820f0222 0x157c45e882110da 0x21fc312856b0d1e)))) (q (q (q (w 0x1b60c2801e8063 0x270418a804b01a9 0x176c3fe806d123e 0x263c2d2874f0abe) (w 0x1a3c001851f0062 0x2392025c01f0ad6 0x1cc2bb854309f6 0x4441818539049a)) (q (w 0x29d42f08271041e 0x263c02583390e4e 0x1d3c53180310b4a 0x42b584ab0d1e) (w 0x147c001855f003e 0x83c17e80d28063 0x47c19d83068097 0x247c03187d105ae))) (q (q (w 0x1c1c03f804b0f5e 0x83c312868f0c4e 0x13245948a35062a 0xce4393887f0ad6) (w 0x2084463886d119e 0x176c0018001117a 0x12e018855f003e 0x19bc2f0853f0ca5)) (q (w 0xc0448f82a31382 0x218c2ed825b05ee 0x163405d87710ffa 0x1a3c3a789ed131e) (w 0x2c942b584ab0a02 0xc52031c5a510ce 0x12c03183390092 0x7c00080030062))))))) (q (q (q (q (q (q (w 0x22f428f80bc8063 0x1392024c86d0762 0x16ac15884ff073a 0x14ec26485fd0eba) (w 0x24ac1078049119e 0x2554393831513c6 0x231c43688d50672 0x21a2024c8bd1042)) (q (w 0x12e2d288651226 0x44424286a700c9 0xce418a82f70bb6 0x249a031c7270092) (w 0x132428080a7087e 0x934031853b1186 0x1d3c10782ff0bc2 0x1c9c18a892d0e7a))) (q (q (w 0x12c19c85a50ad6 0x401880030092 0xa641bf4003803e 0x7e40f89410166) (w 0x55a018c36314a5 0xc4257885f0d4e 0xc432886d10c6 0x96c30340318002)) (q (w 0x12624d886d123e 0xcc42f887b70bdd 0x12452980df0097 0x1cf401888610936) (w 0x21b4432856b0e36 0xc66a781210002 0x254a024c6a7160d 0x39c0a3806383da)))) (q (q (q (w 0x20f412583330626 0x202426082f702d6 0x18842b5868f025a 0x228c44d80490956) (w 0xc60008031025a 0x12625b84750781 0x1032036c0030435 0xc0368861086a)) (q (w 0x474024406d90de 0x1f12024c56b0db6 0x152039c40d1b2a 0x10d40394055891a) (w 0x47c08e80030092 0x22cc24783c080e7 0x47c03987d30092 0xc018811d00da))) (q (q (w 0x21bc0f083b08063 0x12a024c56b0d1e 0xd8c43080df092e 0x1c6c437886510c6) (w 0x124434856b0e7a 0x126000800310da 0xafc0a48549021d 0x1d6c29688930762)) (q (w 0x22c42af88a310fe 0x215c07d87d10a82 0x368446e86a7103e 0x9d41c0406d91ba) (w 0x1ce1c1806f04f2 0x1e2c40582db032d 0x2866618b55044e 0x65c034834b0631))))) (q (q (q (q (w 0x3632053c81f1652 0xd427186e91272 0x20841aa838711ee 0x1e2c0dd889300ce) (w 0x28426980a70762 0x1b446a80731126 0x39c03387d10f5e 0x3ec362870701ca)) (q (w 0x215c51a881f0a5a 0x208446e88a30d4e 0xc40018001117a 0x1c543c1406d8092) (w 0xa52050c8a90f4e 0x15241c6836b021e 0xbdc30340af82e2 0x21442ca88468177))) (q (q (w 0x252421580bb1092 0x36c2b680af09a6 0x3743ad856b0d1e 0x207c43f862502f2) (w 0x2be00080030d4e 0x2ba05dc06904fd 0x227a057c0011b42 0x182440c88b9054e)) (q (w 0x222c4448362817b 0x1e1a05ec0bd111e 0x34e42988ad031e 0x28206fc1f91095) (w 0x1c6c3fb80d30096 0x38c43f86250e7a 0x15ac347816b103e 0x223c025888a81a7)))) (q (q (q (w 0x36c06f816b01a6 0x15ac39e871b0d1e 0x2f443f862502f2 0x2bc00180010d4e) (w 0x12e018804900da 0x39401a80bb070d 0x22e4429809b0db2 0x24400b83df1032)) (q (w 0xf2c0dd80cc806b 0x1e9c19883cd079e 0x5ac20d88f70f92 0x213c3c180fb01c6) (w 0x2462b5868f02e2 0x2445a284d906c5 0x12ac53180110712 0x15ac11b80dd00ce))) (q (q (w 0x1b40578003006a 0x1a3c40f804b0092 0x21fc31281790ad6 0x24601880010d4e) (w 0x213c07180a70141 0x5e440f88b51022 0x22a050c87f0c4a 0x202a045c84b12ca)) (q (w 0x29c16e83870072 0x2d1426c808b01ca 0xf7c0088389139a 0x239400b806701ba) (w 0x18940bc803509fa 0x207c2b5868f10fe 0xd405084ab14c6 0x5e440f856b0d1e)))))) (q (q (q (q (q (w 0x1a9c048887f0c4a 0xc00080af0096 0x4603680490062 0x1cc4598af111ad) (w 0x22fc44a80db004a 0x96452852d104a 0x9420d80610151 0x2ec3d8878d0376)) (q (w 0x39407182710fa6 0x1a9c42c809701f6 0x207c03380170d1e 0x2094452852d0ad6) (w 0xc0368011117e 0x134a008c0490062 0x4421a816302aa 0x9600086a70006))) (q (q (w 0x1f4c0b1809909a5 0x94437885901f6 0x4400180010d4e 0x215c16383148023) (w 0x94436e870c804b 0x4b435380248063 0x4443683391146 0x217c39980ac804b)) (q (w 0x130c4fe879a806b 0xc82024caf1123e 0x9e438f81db03de 0xd424c804914a6) (w 0x1ff4432885f0692 0x2a9c17b816b10c6 0x263c0908b070982 0x21a201ac56b0d1e)))) (q (q (q (w 0xd2430b891f04f2 0x5ac1a5836f1382 0x217c42181670982 0x1a3c4c788630ffa) (w 0x12600885db0ad6 0x2a9c39d83010359 0x12419c809714ea 0x1a3c4c7851f00de)) (q (w 0xd40bc881f0ad6 0x21fc3128003004a 0x442ed80010d4e 0x105c04e88608093) (w 0x217c1da83fb0802 0x2cc01c80e88097 0x250439d83030ff2 0x12c19c8a75154e))) (q (q (w 0x19c00b804904ba 0x189401a881f02f2 0x1a9c2b5887f0d1e 0xc00885db0002) (w 0x18641704025804a 0x18c30b403585f2 0xd4073834b016e 0x218201ac12b024e)) (q (w 0x38c3cd8733089e 0x5ac1a48035103e 0x217c4218a3f131e 0x218c3fe886d10ca) (w 0x15ac34784ab0c42 0xc35380110002 0x2c1c0968aa8806b 0xe1c14888488093))))) (q (q (q (q (w 0x7340598039002e 0x250439d8179058e 0x40c0248601103e 0xd419c8a75106a) (w 0x1a3c103887f0c4a 0x9400885db0ad6 0x13742f040258d4e 0x26cc012403589be)) (q (w 0x12640f811d0006 0x204c49a84930f79 0x1e6c22788610772 0x58c269804901c6) (w 0x9400880030002 0x1263538a3f1086 0xce418a81b10045 0x4401286a70092))) (q (q (w 0x19c61e40038006 0x140014011823a 0x962a586828007 0x22543c68d4f0dc5) (w 0xcc421740499166 0x1865fc827101aa 0x2304024872710c1 0x18e200853304e2)) (q (w 0xc2888061004a 0x1b4213802480db 0x30462b40258006 0x15541e882170bce) (w 0xc0c085331a76 0x276c132828c80db 0x1b403182591592 0xc01284d70302)))) (q (q (q (w 0x945258ac8804b 0x9601284270006 0x18e12a84d102b5 0x16ec69d85550d41) (w 0x27944e08ad680db 0xb4458d816f0d22 0x16f416785d905de 0x2cdc28b83b080df)) (q (w 0x1b2412c81c500de 0x14e4564827118a2 0x1144288806d0d06 0xc03681710092) (w 0x21740cf886680df 0x9c4078877710be 0x243437385330d32 0x1bc200812f0092))) (q (q (w 0x94031817100da 0xc241b540498006 0x2b241458287166e 0xc012817104b2) (w 0x9602484270092 0x2304024c0ad03f9 0x80a031c05f08a2 0x294c44788191172)) (q (w 0x1b14612406d83be 0x2c4c02481df00da 0x1c4039404980be 0x1144353804880db) (w 0x126012800302e2 0x18a037c4a10339 0xc02486a702e2 0x18e13c83788093)))))))) (q (q (q (w 0x21a4429833912dd 0x21ba045ca5311ae 0x2172048c85f013a 0x1a243cf4097959a) (w 0x36c4db84510662 0x25c09681010812 0x2ea204ccc2d03be 0x212c10a83310d12)) (q (w 0x26446040a9815a 0x62204cc6a70152 0x2adc02e40a98812 0x25c054888f112a) (w 0xbcc03140a983be 0x76c0ec837680c7 0x264419082e70e02 0x1c40bd40ad824e))) (q (q (w 0x61c0ae84a680e3 0x3240318071015a 0x24ec4ba89e3133e 0x1b6c37086dd0d32) (w 0x210c23c84b90dce 0x1ff4437885d10d2 0x2142056c4e110c6 0xce423c81410042)) (w 0x2164423885301ba 0x2be096817105a6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136354945515551),(1,16644522015),(2,33),(3,990912328102027411),(4,1117021915707818015),(5,75264487717085625153167384),(6,136904902000664),(7,1139547610694778994),(8,1058466322847064079),(9,8043618154394042187808),(10,8701401337294232373236341236031513),(12,9298140900129472200736),(14,4036603680928788265304912132200573380002644002),(15,19109822904841900322993826641530314778),(16,129208119640178),(17,120408737988662),(18,596756922666759280339043221535),(19,65892287042749350055206967),(20,123615579906890551083130902),(21,187),(22,1040418382992457758),(23,623996742056138865518175526967),(24,309519467786282296511312429087),(25,136905304703000),(26,208915598712892),(29,1382809556954843590091062144868479267229663263),(30,86442144147048117584379915),(31,136904701427881),(33,8596691698436079353873),(34,562982392705581081),(35,539796868861433805451900952598),(36,571996006039452366160080928799),(37,581897712559087520612769808416),(38,4612231017208178212896),(39,14698537099),(40,121502545084448),(41,129207314391194),(42,1139532216457232412),(43,2292159897098957734867316498489366),(44,1012658830597341971164761939978),(45,139104395567159),(46,4612194978517769216032),(47,12214755382),(48,1139543212648366112),(49,1441214006856851488),(50,123707273224246),(53,282267860447734166629275320337),(54,2292159897098957734867316498489359),(55,62129185759311),(56,10551893424771143294983),(57,18777373877034661764033056755624828934),(58,199565387431968),(59,1121528813869211697),(60,62126165327889),(61,12214255646),(62,8855369496720516964464),(63,13355924648405873598509),(64,13892722831),(65,594280738806770214743078035488),(66,15100739608),(67,5111761502068101385352187964997664),(68,16174932113),(69,623994323392626722030972960799),(71,13356005718149585920045),(72,76170370253860637745037344),(73,563012079787958289),(74,247603725516224686323537100806),(75,8855364999164914704442),(76,42041886280968200493107672255134171167),(77,1080944732324888602),(78,563003285842821152),(79,129208120205519),(80,42041500771551134582631108525345202202),(81,186373932482632),(82,9297843613625395445784),(83,18777373827515850492025972285337903119),(84,623994323392716796221335412768),(85,32438411845661),(86,1544935115616939043426527568968288726596152770008776441887),(87,1544935115616939059763404332445940241998462294260915290143),(88,9335137998007966294048),(95,792357796619945124310748626976),(96,16174686381),(97,9335174030111171895410),(98,8634112174819372351602),(99,9335174027361251868786),(100,10551947481160811274251),(101,120960977551507),(103,4036603680928788265304912242890043921801691168),(104,8276134279941896886416015664881757),(106,4026925088),(107,1139534415481012339),(108,74962256073004389526405150),(109,121510666289266),(117,4103507276490611040609706100338565847858823200),(119,932325396946477086),(121,62128917127200),(122,37783175091530654948974624),(123,2535598340524442599377111708090400),(124,76473745587108477205397618),(125,265742616732360733),(126,2150183023828508639873210566041629),(127,8855364999164914516000),(130,9335174030110030938226),(131,41875225666765682281140442807092379678),(133,1008908581716049953),(134,5111721883150107646282532538023966),(137,76171477040524195503800350),(141,139104396075234),(145,4868357717036552249655011769237536),(152,542281209981927381692559122446),(154,51509653890049997393332488773183012898),(155,517972787999858726),(156,7890565455356656166736593024065546),(158,542278794823679445675146977338),(159,34458297014635613919461382),(162,132506990280849),(165,1121528813869981841),(166,131956093378672),(167,9298276029017134923869),(168,66499000662538279307149450),(169,1139543212648005789),(170,139103993290962),(173,132506923581620),(174,129208119345175),(175,4746623645332425819207001845456928),(176,33801217365467661710479232388333880489371964375074),(177,1017933924792713330),(178,1013412181276311568),(181,1441218405239021600),(182,1058470171944542343),(185,1121522757898018871),(187,1062978719373975691),(188,1288047087694594062),(192,1121528813870399654),(197,4612203964823819771929),(200,1823976541990764550),(201,32038157726939636452900870),(203,62126165319697),(205,1855545175393820704),(206,1657386792058101839),(209,13651113095330338922551),(211,8892371088853863678110),(212,53331615809553),(215,2028481148238765635681188743208983),(218,1441184320042803225),(225,2535598340524442599377111775199264),(227,80273610948643),(233,94018043199622),(235,124804368777350),(237,14905419600110310195234),(238,139104394649649),(239,8855419053355559501905),(242,11585037196439035723821),(250,1080990919330226329),(253,9150404802557564420126),(255,8892344073301466497048),(261,1612345298024603689),(262,139103993348315),(266,139104932561010),(270,4612203994514123972650),(272,8855491060922825105507),(273,123708950945945),(278,1751932143837470730),(279,942134),(281,123708950970525),(284,901329760961728956335557140559),(297,123698749366295),(298,1121525515335147634),(299,1139534414675681425),(305,71335294263840300300902575),(311,8670960626971927199878),(318,277328793864097631546246447120),(324,1139534413400613009),(327,4746653355892999837050313785360439),(331,39880612835046621321395870992745816074),(345,837769598330101906),(350,1414163272303001611),(353,68726725247035),(355,18136064266755552825303066),(358,5111761497232397998807281349951518),(362,127007485976721),(381,23575640055607891937320966),(394,4026990624),(398,4868357695575536308212293714706464),(401,15089702383366206349318),(403,16175136989),(404,96722920717973624549802014),(419,9298240005718076661856),(421,14351814606019314769930),(425,132506923434160),(429,14351832620417824284678),(439,1013393482733314071),(442,175925887434784),(444,175925618933792),(449,247611886318976968973818789919),(451,23575307942155871548686342),(458,1058466322848276615),(463,16643981342),(466,9297996736012726255648),(469,960749673774033640112840310822),(472,174),(481,132506923425978),(492,309515236545922659105659748386),(501,279804675603064518161664852000),(504,30225285546889652440727562),(513,1058466322848129171),(514,13355924648407215857675),(515,86446239720617418101612566),(530,124258908258418),(536,1522266157712302098),(538,14698569842),(540,14161174642),(541,19109802622441665846501988808920391706),(546,594277112176858300195380060191),(547,21925134060230659347520825251581982248843505516550),(556,199018853261347),(557,5050914268421442780324224185925663),(561,127008761045127),(564,1612398074918617126),(565,18438295717155610491609113),(567,36574249064727902658232346),(575,563012631691485213),(591,120407060594827),(597,420),(603,193520556802080),(616,129208120270962),(617,15705358563),(618,15436898419),(619,15705333875),(629,891425031574052344718489354278),(644,792729753094307879),(651,1121528812326477993),(662,409860003831472142),(665,136905372786864),(681,9187406333115239751703),(684,16174653585),(693,413),(696,9335137963375833579550),(704,94909974516707936260407322),(709,8855148803290304872478),(716,74962256073004392680521758),(730,13724918087124272185396),(733,139104933027954),(734,136905640812658),(752,1711436585663037500),(754,1711436585126035516),(765,11585118278274758623263),(767,68725986557981),(768,450647957179610338971116322833),(772,62128917176352),(774,6510313504),(779,14315123789751604543522),(784,3449143),(786,3514655),(787,3547451),(788,1139539913106604205),(797,1441182120080048145),(798,3318043),(808,563012083009732650),(809,14794739135668052885538),(812,8634058098081557733406),(826,4612194978516896579613),(829,53330340937759),(831,3547447),(847,3285353),(848,139104597410001),(849,17594266599438),(851,183),(857,1585329197751148561),(863,1035908187906162790),(866,3357573164031870754841),(871,1657386792527716369),(876,1080944184179867760),(889,199018785882147),(890,30790016974870),(895,1053922586415644778),(899,3416427),(900,132506251952285),(901,3579028655864109285398),(905,58830449360938),(915,68723436552224),(918,1585329197751590944),(919,139104932561077),(921,68725987041312),(923,1630431714076123171),(928,1139547611097432272),(936,1040455772629491847),(942,8295815047059457006195102043095072),(943,1585329197751205905),(947,1058470171138973835),(1003,13577366650333239713809),(1023,837749804301860922),(1031,98416425255046),(1035,1441184320109936669),(1037,15089999657227509891106),(1038,8634112177563386011744),(1039,17594266632214),(1043,1135006073687965820),(1047,159),(1049,15503843470),(1053,139104932814962),(1054,2176968032515577339926),(1066,916146359274931756155043266610),(1087,428),(1120,6510215200),(1122,20771621605576233810990787261303758882),(1129,123708950945937),(1135,68723436568618),(1144,10551947470165694996502),(1148,113813010899089),(1154,53330005327897),(1157,32438814507037),(1158,193520556703775),(1159,53332488618016),(1160,8486484160886587252763),(1166,86446239720617418101612558),(1167,132506251927705),(1169,3383611),(1178,120960977551474),(1181,3547423),(1184,32989308665882),(1185,10551947470165694996494),(1186,10551974509357457203214),(1187,13893157006),(1189,123155906691105),(1191,1139547610090455154),(1192,1013423728900579470),(1201,1139543212648366288),(1204,3514721),(1205,2892097),(1207,517946946456313882),(1209,1134987379708313724),(1217,1008886590141939808),(1220,66528037625912),(1233,1139547610493157490),(1235,1441184869798633497),(1239,1116992773749678110),(1243,1139547609687883890),(1244,1139547607540146290),(1247,409860003831472150),(1248,138550948626493),(1249,1585329197751197713),(1253,10551893412126692392977),(1256,8633787858466026315806),(1263,8486340030308973068315),(1267,120410416210055),(1270,3449203),(1282,121509995208846),(1284,9298275992726473170974),(1287,1117021357562339383),(1290,15052975560844552863772),(1292,129207717552242),(1293,129207784136843),(1294,1058466322848465038),(1295,1139547610090717298),(1296,96723216208173269390852128),(1299,517946396431958042),(1306,416),(1307,136903828127768),(1309,139102919475402),(1310,1139544860908757149),(1312,3758489632),(1313,123157516910649),(1315,139104060407989),(1316,11585073225236054728730),(1317,16174686353),(1321,8855419042361449373723),(1322,9298086821201158496334),(1329,3449191),(1332,1053921485226065969),(1333,129206509232273),(1335,14698561690),(1338,1441220604195176480),(1340,819742001720664094),(1343,9298167939323515895838),(1344,11437499272096421175334),(1345,8043600154838469697559),(1349,554663030920027897868583698464),(1351,62126433763345),(1358,1058466322915647686),(1372,10552181678238582693913),(1373,109412029908202684592807978),(1375,32989040082969),(1379,13356005721448725102666),(1383,517973337956999210),(1389,6368939089060312379133258705018920),(1393,139103993348303),(1395,13577312604388663763017),(1396,94906506713487256041439262),(1410,981868287690743863),(1411,8043618185727237677083),(1413,9335137998015349252265),(1417,8855446074959296151584),(1419,15100780689),(1426,8634112156672665083962),(1428,432),(1435,9187564043223227007144),(1441,129207784677578),(1449,127008291553487),(1450,129206508986510),(1482,120410080518298),(1486,13208413748962376736809),(1488,15906595026),(1492,136904230830104),(1497,132506923581659),(1505,136903022723096),(1510,13651113095330943262770),(1511,136905372786895),(1512,15772434602),(1518,837768498281513018),(1526,810742502202261534),(1548,1013423729169260689),(1551,1121523315976298665),(1556,1058472916629209118),(1578,124806650757288),(1583,30225396254380090508771338),(1593,11437499272096421175318),(1598,927840490828922958),(1599,981870484633411611),(1610,810742502202146832),(1627,1058466873409659027),(1630,1121530463808970936),(1633,139103993192618),(1635,132506923524266),(1643,921139219441970303187357696050),(1657,1010267275345448851108805279782),(1692,1121528814205984971),(1697,708177872841491411418101317646),(1703,9298140900131283918875),(1726,981871590654828571),(1743,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2401217 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x38c059c4510f61 0x2b4057809d137e 0x27604c80a90b8e 0x227c44c880900ad) (w 0x3dc44e40a990be 0xc2e380a902ba 0x227c42488991012 0x27444288a510be)) (q (w 0xc01280490132 0x3dc455409d8d4e 0x22cc45689bf02ba 0x218440688a7112e) (w 0x940248099013a 0x1c42012c0030b8e 0x148c11c8249045a 0x189438987070192))) (q (q (w 0x219c43f83a9146a 0x7a04cc85d164a 0x1c1c067820b003a 0x12ac51a84c914c6) (w 0x222c4448805111a 0xe9204ec0030b8e 0x132401d40a9820a 0x2be2138352815b)) (q (w 0xb7c13882270a11 0xa7421d83830b02 0x225445f88250762 0x4b4033873310b2) (w 0x189c25586210a5a 0x3d445240b79652 0x6405b88991092 0x6626a851f0236)))) (q (q (q (w 0xc429845b0889 0x25205bc0190c12 0x39419983350072 0x211c0318a49144e) (w 0x2dc444888f100a 0x26fc296812d002e 0x2ca4313856b0d1e 0x77c46040b78032)) (q (w 0x6458980b70177 0x2ba00cc6a7004a 0x6a43bb80af850e 0x1ccc3c640b790ba) (w 0x6a43be40bd8352 0x2be08280af017a 0x2f0a05ec7331129 0x2bc44288470d8a))) (q (q (w 0x1a9c0b8836b016e 0x1ca057c0190006 0x216446b88bf104a 0x26fc2968733002e) (w 0x36c00780bd817a 0x6405780bb01fe 0x26200cc6a70006 0x2662af885f0026)) (q (w 0x1ce466b84d9035d 0xa7452480590666 0x27402f80c90e6e 0x171c09689bf0e66) (w 0x12ac4f6887f0c4a 0x28d43838b290c4e 0x27604c855f0006 0x114407280470f41))))) (q (q (q (q (w 0x110436388490862 0x101442a859100b2 0x212444e829d0992 0x27444d8809110a) (w 0x1c1c25589ed0132 0x1ca023c003146a 0x292419a844700de 0x2ca4313805f0e6e)) (q (w 0x14b44df8017025a 0x18c0568a4880b3 0x223c4028847111a 0x1ccc02c888b1112) (w 0x15ac34785c7025a 0x2c4c05d8b290c4e 0xc51a8707008e 0x11e00c86a7004a))) (q (q (w 0x225445f8825035d 0x3e44df873310b2 0x16605484d301b6 0x4144528045146d) (w 0x16602c885f1092 0x134c06d80f90179 0x2292037c05901fe 0x243c07b847501f2)) (q (w 0x22640ef889f113a 0x16407f806f1012 0x171c00c84d3008e 0x6635380250006) (w 0x1a9c00c84511515 0x14ca00cc00302e2 0x2d0c238404784e2 0x17c42ad8c7c80b3)))) (q (q (q (w 0x50c24f406f8e5e 0x27602387268133 0x14ca054c0f71165 0x21740d487771496) (w 0x99429940ad8006 0xdac03084d70302 0x52c3c640618a22 0xdac04e88950352)) (q (w 0x2b4001817100c2 0x2b6228879a80c3 0x1324067807f02c1 0x12442008740815f) (w 0x642b586db121a 0x90c06a40bb8006 0xeb40f68c5f07e2 0xadc5678523026e))) (q (q (w 0x15f45ee853909f6 0xa1c28b81450ab2 0x2c941d8842710c6 0x6a45d9877710ce) (w 0x1354432885d1086 0x326178827c817b 0x29d4264808f041e 0x1e043b787850e4e)) (q (w 0x15ac347878d0f06 0x22dc07a88d0811f 0x33c1148160819b 0x232445f8acf0992) (w 0x116425589ed14c6 0x83c12180c881a7 0x1c9c53a88df006a 0x33422c80d30672)))))) (q (q (q (q (q (w 0x23c14381450a72 0x171c5d9805f053a 0x15ac3a7868f0abe 0x2f40d483b109aa) (w 0x22540c58bc2811f 0x2f404788470193 0x18451a87070176 0x18635380190006)) (q (w 0x10ac0aa408f9626 0x2ee26384d70b22 0x15ac1c1819b1171 0x1f3404c86d8817b) (w 0xc8c0bc4099829a 0x21fc312807100e6 0x118c304809881a7 0x27b414e80bb01f6))) (q (q (w 0x1ba04cc3b10956 0x1be60f8c7d06b2 0xec403785c11479 0x2ec04c87c1092a) (w 0x27b402f80fb053a 0x184353808f0956 0x2a037c0030032 0x18840e48a8105ea)) (q (w 0x2bc18e40998956 0x230c45c88cb015f 0x176c2e3820d0c12 0x1c1c25589ed14c6) (w 0x2ee00184d5146a 0x168c2158ba10bd5 0x132406ec58d0b22 0x1f0424a820d111a)))) (q (q (q (w 0xa7404c80bb1116 0x18402f808f01f6 0x1a9c00c84ab13da 0x1be001806f09aa) (w 0xbc412181250129 0x237c4b782bd05e6 0x235c05e833914ea 0x15ac34788191172)) (q (w 0x18940388b290c4e 0x209204cc29d10fe 0x72c0e788150ca2 0x23c30480988177) (w 0x184037822f011f 0x264064885c8133 0x266001806f045e 0x342047c08f00bd))) (q (q (w 0x18c07540bd8eba 0x3d402ec05d0e4e 0x21744028895111e 0x17c047888b1112) (w 0x23e2b5871b0d1e 0xc9c5d08d391269 0x1c2a064c4350a22 0x1e6c53780e3023a)) (q (w 0x8c21a809708a2 0x235c022803281a3 0x2ec0ce807281bf 0x189403880df0262) (w 0x10d42b5887f0e36 0x223206fc4d11076 0x201444a888f01ee 0x32406880df1112))))) (q (q (q (q (w 0x8c0b1883b09a2 0x26435380190b8e 0x2943d140c98006 0x1e6a052c4511506) (w 0x11440338a831286 0x2472068c0e31066 0x189406840df80ce 0x251c033887f0d46)) (q (w 0x203c21240e18726 0x10e415940e98892 0x10c2075ca1f129e 0x21542c884410146) (w 0x12ac4f6829d0992 0x2b9c0968899024a 0x28e2b5871b0a76 0x3b644d87331191))) (q (q (w 0x2945ce814f0c19 0xd2c26f82c50c2e 0x1324122822b0b1a 0x298c4b7829d144e) (w 0x207c07184ab13da 0x38e0118b06814b 0x72c01c82450325 0x5c4b78a2701ca)) (q (w 0xe60e7813e802f 0x3bc2008051196d 0x242028ca1d153a 0x18243f04091812e) (w 0x1f9430487ec812f 0x29545e640ef8fc2 0x68a078c88b1126 0x1f743f489d11412)))) (q (q (q (w 0x1f8c013847e81ef 0x1f8a013c7b30682 0xa141d840f982c6 0x40e13683b08203) (w 0xec2046c08d0761 0x23e41d8410984c2 0x44653583b0821f 0xec208acc190761)) (q (w 0x307c1d8411784c6 0x48623183b08233 0xec2093c7670761 0xe541d8412b93ce) (w 0x4c63a883b0825f 0xec209bc2970761 0x2c2c1d8413f82ee 0x1f603e83b08283))) (q (q (w 0xec20a1c2d50761 0x26243f640b7816e 0x3520a3c9af028b 0x182444a41498662) (w 0x5120a5c8d71166 0xb5c4d787e90162 0xb5c00187dd0226 0xe7a058c82f000a)) (q (w 0x2b8a058c0b10006 0x5c0bc414589aa 0x5561e88a04829f 0xcc418a84b71485) (w 0x1b6c0078475042a 0x2c416b81450ad6 0x13541068018828b 0x36a0abc14501de))))))) (q (q (q (q (q (q (w 0x5140ab800f1076 0x51641780050162 0x55e26f84d90b19 0x516058844d0289) (w 0x5660cb81110eed 0x5640b3c2f50159 0x2c443087dd0132 0x53a0acc82f10d2)) (q (w 0xccc073861706b6 0x19ec520883d0496 0x27b40ab8b291276 0x2ca0a7c29d0956) (w 0x18c0a780b385ea 0x1fcc41288b311ae 0x1a3c4f6815701ea 0x2c428f856b0956))) (q (q (w 0x5660ac829d028a 0xefc0b68b4304dd 0x14417815882d3 0x65a0acc0b1089a) (w 0x88c3bb879b05ea 0x5c40f416d91a6 0x3d43f98d431a9e 0x12ac49d89ed02ae)) (q (w 0x8ca00bc29d1652 0x4f4306416f8366 0x5141df886f025e 0x3fc0a2886f0026) (w 0x4bc4b940ff90c2 0x3ec3e9804f0806 0x44351412f8fe6 0x11a40284011858e)))) (q (q (q (w 0x443f487e50652 0xbc456d82d905b6 0x1c9c53a8035041e 0x5a4263812f0672) (w 0x15ac3a7868f0a3e 0x12ac5318b290c4e 0x29c5aa878c8023 0x235c6a18d4f00ce)) (q (w 0x5143f98825117e 0x13a2028cb291276 0xe1c2b1801b8036 0x294c4888a8f118a) (w 0x298c35182c7006e 0xce401a87270956 0x1a3c53a82f10e9e 0x41c3f240378ad6))) (q (q (w 0xb6c14d80370fda 0xbc456d81cd05b2 0x1c9c53a8035041e 0xf7c00880510672) (w 0x5640a285c70a3e 0x15ac3a7868f01fe 0x460588b290c4e 0xe1c2b1801b1115)) (q (w 0x298c04988c500ae 0x1d3c01a87270956 0xb1c09486a305e2 0xce42b5868f14ea) (w 0xa401c8cf28037 0x6c461888f00e2 0x298c49d82c70252 0xb6c16c81cd0956))))) (q (q (q (q (w 0x189c1788adb0536 0x29d4393820f1652 0x15ac3a780350d1e 0x1cb43f0401b8672) (w 0x52c00d87ed0fca 0x442b586db0a3e 0x56405881450b8e 0x56450c401181fe)) (q (w 0x88c06f804a8053 0x5b4203403786de 0x21bc594893b006e 0x59201bc869028a) (w 0x217412984071396 0x443ee8029006e 0x4201bcb291276 0x88c3d040298052))) (q (q (w 0x29d4163812d18fe 0x1a3c0288339008a 0x1ca025c0110ad6 0x235c6a1889500e2) (w 0x12c00d8825117e 0x5640a285c70a3e 0xdc0588b291276 0x2c5c194401b8052)) (q (w 0x6c3f980270672 0x15ac34780370052 0x144178011028a 0x15ea00dc3c30023) (w 0x152c20c83b5022e 0x218403087dc804f 0x4426a8bb28053 0x147c00b8028806f)))) (q (q (q (w 0x4426a80370236 0xde41780050036 0x14a025c0b710c1 0x3ec40f87c1023a) (w 0x2c400d87e10aa6 0x14e22880b080a3 0x15e39389050f61 0x1ec417a846b134d)) (q (w 0x1862b5868f0fe6 0xd6c01c82d90755 0x1c456d8129024a 0x1e4417982f1058e) (w 0x29d43d387930f4a 0x15c03080450672 0x157c2e3851f00a6 0x189c49d856b0d1e))) (q (q (w 0x1442558a631652 0x20bc061801b0096 0xe601b80b10022 0xe445980451751) (w 0xdc00d80c30096 0x29fa01cc0b10022 0x6c01c81050032 0x2c40088037105e)) (q (w 0x46058844d000a 0x1f9200dc82f0fb9 0xb5c417803781b2 0x1eca01cc0110012) (w 0xcc419b87f30512 0x1f9c0fd858b01ea 0xb5c3f88a790fba 0x20bc00880090a3e)))))) (q (q (q (q (q (w 0x72409a40398072 0x2a0419a83330412 0x2ca433f83151482 0xa7425589ed02ae) (w 0xe600280388097 0x5040a9835717d9 0x1343f9405180b6 0xb5c3f88a7900a2)) (q (w 0xc6c1138cc6809b 0x11bc3478d7d1246 0x1343d98337102e 0xa7416b87f114f2) (w 0x4400487dd000a 0x2e5201cc82f0072 0x20bc614404d8276 0x2601c80110012))) (q (q (w 0x25a01ccae300dd 0xe601c87ed15c6 0x75c62a8399007d 0x291c0a880070c52) (w 0x153c24883b9027e 0xe4003c0090022 0xb5c07080488073 0xe401fc0090022)) (q (w 0x1e4417a804a8073 0xe43ee84e108a2 0x83201cc0090022 0xe43f2803f000e) (w 0x2cdc2e086a0800f 0x16c2a4814112c6 0x4400480070a22 0x242268005105e)))) (q (q (q (w 0x286c09081d2800f 0x2f4402c8b430196 0x11ca01cc0110772 0x289c2c8811d0856) (w 0x12625589ed053a 0x14643080990fb9 0x131c113852f0091 0x14e08580508093)) (q (w 0x1ef202bc09f0021 0x21740288675009a 0x124434886110de 0x14d402b8005000e) (w 0x142024c3b90072 0x27b42c8829d105e 0x145a9842b0956 0x4402483d31742))) (q (q (w 0x14ca01cc039098e 0x2401c8cc70212 0x24443040398022 0x5e28f80168093) (w 0x12641780070092 0x44401f82cd0fc9 0x20ca01fc0070072 0x4401f804d811a)) (q (w 0xfc417894a807f 0x14024403f8222 0x2201fc039007e 0x14c008803f179e) (w 0x1c00b403f905e 0x14417803f0072 0x82003c009089a 0x1344098812701d2))))) (q (q (q (q (w 0x860088007002f 0x221a01cc0c910c1 0x203445388ad00da 0xe40ae80c90d46) (w 0x1c28f802d0042 0x24226882f0022 0x9540ad4021800a 0x2400384d10042)) (q (w 0xc01b40078022 0xecc51d400985ae 0xe9c08787768023 0x444378ac70fae) (w 0x21a443087ff086e 0x15ac38d8b2510ce 0x13c0038a350e0e 0x10dc14740218256))) (q (q (w 0x1bfa016c0070856 0x1afc36c81c700ba 0x1c6c34789731306 0x2f43d140378ad6) (w 0x11439382c30f4e 0x33403180610a76 0x55c2b5871b0d1e 0x2ec25589ed053a)) (q (w 0x4401b814d08a2 0x8414e8157005a 0x1c25589ed0256 0x372008c04f0012) (w 0x26407d8055103a 0xa7425589ed01de 0x2852010c00700a6 0xb0c0698591087e)))) (q (q (q (w 0x22cc4568887103a 0x23c07d880d068e 0xa740ab845705ae 0x3bc00384ab13da) (w 0x4600880530042 0x11443cd82f50029 0x217c43f88630ffa 0x4400488610fba)) (q (w 0x2274096843a802b 0xa740ab8815029e 0x2c12010c4ab13da 0x7c18a812d08a2) (w 0x55c2e384c90076 0x176c25589ed053a 0x7e2b5868f00c6 0x29c07280e705f5))) (q (q (w 0x24444788945144e 0x2ca449d801f1136 0x12ac4f6829d02ae 0x15ac34780630042) (w 0x117c513402d800e 0x72c6cf86f31012 0x1a3c0318021005a 0x1c1c25589ed0ad6)) (q (w 0x25ba010c007146a 0xc7452980cf06da 0x1c1c40c88c31196 0x27b414e8157146a) (w 0x22aa016c0070956 0x8440688a9003e 0x176c003802d07be 0xbd43c8401f8b8e)))))))) (q (q (q (q (q (q (q (w 0x1f8c3ea845107d6 0x2400f87e50fda 0x5414e81570022 0x353a00fc4ab13da) (w 0x2ec16b80a50146 0x225a010c0ed000e 0x22c01088b30bf6 0x2ca431382d7019a)) (q (w 0x5414e8011000e 0x4343f64021803e 0x5400f80210fca 0x6407740158022) (w 0x20bc0028011002a 0x5604188c68023 0x2d413a83330129 0x290418a81c903de))) (q (q (w 0x2ca433f8a8118e6 0x12ac4f6829d02ae 0x10142b5868f00c6 0x206405788c2803f) (w 0x55c51a870714c6 0x8625589ed053a 0x1f74016c44d0005 0x1ddc17a8078806f)) (q (w 0xdc0db81b90f36 0xde434801101ae 0xfc201cc34518bd 0xc5406a82f104ea) (w 0x87456380410072 0x21a4031803710de 0x218c4328b2510ce 0x28d4383856b0d1e)))) (q (q (q (w 0xb43f54037800e 0xe64178011000e 0x230c050822313bd 0x12c3f482f50f4e) (w 0xb5c41780390992 0x29a201cc011095e 0xe0c3e5803f962e 0x1063f5888d01f6)) (q (w 0x277c17a81bd0f4d 0x132402587e90142 0x55c25782d70082 0x73c25589ed053a) (w 0x8844614041800e 0x1ea40da87ca8093 0x12c17a87a6809f 0x6dc0d9804f0992))) (q (q (w 0x37401c80490082 0x15ac34780d7091a 0x4400384ab13da 0x1f2201cc037053a) (w 0xbd407d87a70446 0x212020c04b0fd2 0x2822027c061008a 0x113400a40538006)) (q (w 0x13a02ac2d70992 0x1542c6805308a6 0x1c25589ed019a 0xe401b829d0022) (w 0x3c4017801e806f 0x164451a870705ae 0x1c25589ed0992 0x20bc01b401f853a))))) (q (q (q (q (w 0x44016801a805f 0x1f8c12b8ae8806f 0x113416b80030b32 0x445948627105e) (w 0xe601b829d005e 0x13242c6844d00a5 0x33425589ed0082 0x1c01c8011053a)) (q (w 0x1fc201cc82f006e 0x5416b8003028e 0x4401b844d05ae 0x288401f815e8083) (w 0x15ac34782d7141e 0x262201fc44d000e 0x194c39a8cd705ee 0x15ac347806302ae))) (q (q (w 0xa7425589ed0992 0x2012027c3350666 0x14e0e588091576 0x15ac347816b073d) (w 0xb5c00a8053009e 0xfc2268a350e0e 0xbc01b80390bb6 0xbe02081710022)) (q (w 0x5ac202813718e5 0x12403f8b9d05ee 0x232c18e888f0042 0x1a3c2ed802f1186) (w 0x298c594867f0ad6 0x1c51a87070956 0x52010c039006e 0x4422682d7003e)))) (q (q (q (w 0x1c0108039019a 0x113405f4015806e 0x1a3c16b8021002a 0x3da008c0110ad6) (w 0x1400840158006 0x44000801a8023 0x20cc55c879a803f 0x135c3ee805103ea)) (q (w 0x1c594893b0022 0x7a010c82f10c2 0x26ba00fc021089a 0x12c16b8001105e) (w 0x1d7c3b4400189c2 0x20cc52187ab0102 0x1b6c16b800b03ea 0x138402582f50ad6))) (q (q (w 0x7c000800709ae 0x7c000844d0022 0x1e6a000c0050022 0x6a005c2f508a6) (w 0xb2c39740118006 0xb5c00fc94f01d6 0x2afc05640218002 0xbc1988214805f)) (q (w 0xf62017c0010022 0x171c0e1860d01e6 0x218c3fe88610022 0x1ddc0058196806f) (w 0x18c01b8869162e 0x70c4e0856b0d1e 0x218c3fe80110b8e 0x1c433800110d2)))))) (q (q (q (q (q (w 0xe63ee802f10de 0x217458b86cf0eed 0x70c4e0803902de 0x18c01b80110b8e) (w 0x42b5868f0e36 0x21bc29d88630ffa 0x1c4338869005e 0x20bc0044011800a)) (q (w 0x17ac1e6810e8013 0x14004402f893a 0x20f441d80d08013 0x134c008800105ae) (w 0x2ca449d80070042 0xd5c4e18c94806f 0x268c4dc851506b2 0x15ac36d803705de))) (q (q (w 0x1c01084d30002 0x1a5c4b489c28073 0xbc01c403f86f2 0x1e3a01cc0010b76) (w 0x3ec01b82f508a2 0x134c06480390022 0xde00480070042 0x1dfc4dc827b0291)) (q (w 0x1f1400085bb005e 0xdc004801101f6 0xbc41d8024805f 0x4003802109a6) (w 0x25ac19440258012 0x1e44198876d0d66 0x1f9422882150286 0x1d4291402f905e)))) (q (q (q (w 0x26dc29c82f50662 0x36c06386590f22 0x20ec01787e108a2 0x20bc26380250fd6) (w 0x4003802109a6 0x26c03e40258012 0x1fb441d883314a6 0x22b43f680c9105e)) (q (w 0x84269882f004a 0x140048001000e 0x9641787f28043 0x5c403084510011) (w 0x62017c0210022 0x1144030403782c6 0x8401780248073 0x23142b288c0804b))) (q (q (w 0xd439385c70176 0xcc19c856b0e9e 0x2419c831505e2 0x4401280450002) (w 0x22aa012c0070042 0x203445388ad0152 0x840088001004a 0x1400485c7000e)) (q (w 0x2c5c19b87b28003 0xc417859903f6 0x113400082d70022 0x2902000c0050002) (w 0xc4d781fb03ba 0x14417800105ae 0x4616b80c48013 0x183420084750e81))))) (q (q (q (q (w 0x2400088611182 0x230403b8a408043 0xbe05c8132804b 0x7b4067814f1155) (w 0x19fc540804b0392 0x55c51a87071652 0xce25589ed053a 0x15c401982f50019)) (q (w 0x242e3802100b6 0x1c000855f0bb6 0x1060f28160801b 0x2ca431384c90076) (w 0x27b414e815714c6 0xca01dc2f30956 0x8402d857102e6 0x157c2ed80090b8e))) (q (q (w 0x13aa024c0070002 0x335c0e487350d3e 0x3402484c90076 0x15c401982f105e6) (w 0x16c2ed855f000e 0x12ac4f68a630b8e 0x8414e80090002 0x132400e8040801b)) (q (w 0x1c1c5318b290c4e 0x27b414e8157146a 0x3200ec2f30956 0xb5c269801f105e) (w 0x32f2006c009000e 0x7ac2e08a8105de 0x135c08c84f3166e 0x290201dc51100b6)))) (q (q (q (w 0x268c1778041808e 0x1c00685110076 0x40108b290cfe 0x14004844d0012) (w 0xc41780f68013 0x1c00484ab13da 0x24ec034803c801b 0xa7c37a40219652)) (q (w 0x13ac0f781910696 0x206c0ed86170e06 0x1a3c1ba83450692 0xee2558a630ad6) (w 0x1ddc31d802102ce 0x157c3ee80290112 0x342e3856b0d1e 0x219c43187fd0002))) (q (q (w 0x21bc4328007164a 0x1fca014c82f0012 0x15ac3478a750066 0x209400e88c88067) (w 0x17fc0178590803b 0x1f943f489d10e66 0x185c13e863d0272 0xaf40e5824303b6)) (q (w 0xce439388df12de 0xcc17882f3003a 0x189c49d855f019a 0xa740ab85c71652) (w 0x33a017c4ab13da 0x1a3c53a804b104a 0x55c51a87070ad6 0xce25589ed053a))))))) (q (q (q (q (q (w 0x4014882f005d 0x1400680070012 0x18ec010803a801b 0x270438481bf0eee) (w 0x1a3c000855f06ea 0x219c43187fd0ad6 0x171c004886f000e 0x2c94432800b0006)) (q (w 0x343ee8003000e 0x2400a4021905e 0x114c3c84015800e 0x185c13e81390053) (w 0x1c9c15e81cb0486 0xbcc00e833911be 0x171c01982f105ea 0x24ec006855f002a))) (q (q (w 0x3340008b290c4e 0x27b4010829d02ae 0x20bc00380090956 0x58c009400d800a) (w 0x1c00684d305ae 0x16d2009c00910de 0x1cd42f285e10902 0x9cc2bd86530a72)) (q (w 0x15ac3a780d504e2 0x4c43040158b8e 0xdbc03587768027 0x2704384891f037e) (w 0x1a3c006800106ea 0xc00580090ad6 0x44a005c0130036 0x4e00482d70006)))) (q (q (q (w 0x2c00980090071 0x106400a87a28037 0x22422887930ed2 0xbc42b5874f006a) (w 0x134c16b803705e6 0xce4022800d0002 0x1c2b5868f14ea 0x2c009801b0016)) (q (w 0x1f9439980f8802b 0x134c16b80150fe6 0x560038009001a 0x6e030891f0fa5) (w 0x1e003800d0021 0x4b400381ff0f85 0xce40228a75058e 0x1a3c00080fb0036))) (q (q (w 0x1e00580090ad6 0x1c3f980450051 0x2c00480150026 0x1f72003c005105e) (w 0x1441780030026 0x1c01280008017 0x10441ec400d8016 0x230430680d50eee)) (q (w 0xbcc29982711496 0x218c4378861001a 0x2c00080090ffa 0x2cc025400d800e) (w 0x1384004800d013a 0x1400580070002 0x1c0208000801b 0x2c0b380118016))))) (q (q (q (q (w 0x40439388268027 0x16f429982710182 0x4c00882ef197a 0x1c000800b0012) (w 0x2a000c005001a 0x1f6a000c001089a 0x20bc00180010d4e 0x26000805e800f)) (q (w 0x554007400b8d4e 0x1c005801f09a6 0x340818cc2801b 0x1c005801f09a6) (w 0x8c0188848801b 0xce43ed884b0016 0x4421800d10b2 0x268a006c82f0d4e))) (q (q (w 0x9ec01f82ef0086 0x214c41980810eea 0x1c006800b1096 0x104c04340078002) (w 0x50c00088530eea 0x2c00b884b000e 0x403d8001001a 0x3f2003c0050d4e)) (q (w 0xc5412182790572 0xcdc05580d51282 0x2134421851f023e 0x1c03287bb10a6) (w 0x1a9c000807b0002 0x158c272400b800a 0x25441d383890a46 0x9ec3ba81150102)))) (q (q (q (w 0x28d44858a630e0e 0x1eec42784c90956 0x48c42c400d80ca 0x134c00185c7003e) (w 0x210c4298851001a 0x1ec00080070016 0x2e00286a70002 0x1c006c02d0fb5)) (q (w 0x1a9c005804d0002 0x1802005c027000f 0x2400f885901c6 0x1c00180890eea) (w 0x426988511086 0xe000807b0016 0x20bc00181a7000d 0x62001c0050d4e))) (q (q (w 0x212a003c7db0046 0xc00087db0132 0x400340098d4e 0x20bc00486a70006) (w 0xc000800c8007 0xac002882f0d4e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h23 h32 h55 h59 h61 h95 h96 h97 h102 h107 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u38 := (R u102 Z1905 102)
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2401217 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3989,(R u1 Z9 1),(R u1 Z9 1)⟩,Z964,Z2011,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z335,Z4099,Z335,Z335⟩,Z1212,Z2341,Z3582⟩,⟨(R u107 Z558 107),(R u32 Z1412 32),Z2654,Z3799⟩,⟨(R u95 Z758 95),(R u34 (R u1 Z1668 1) 34),Z2912,Z3910⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4013,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1009 82),Z2047,Z3333⟩,⟨⟨Z387,Z4130,Z387,Z387⟩,Z1254,Z2384,Z3635⟩,⟨Z622,(R (R Z1473 u31 31) u61 61),Z2719,Z3829⟩,⟨(R u32 Z791 32),(R u34 Z1811 34),(R (R Z2964 u123 123) u125 125),Z3930⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4033 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1076,(R u34 Z2125 34),Z3458⟩,⟨⟨(R u65 Z441 65),Z4153,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1303 18),(R u108 Z2474 108),Z3697⟩,⟨Z652,Z1510,Z2768,Z3860⟩,⟨Z821,Z1893,Z3004,Z3949⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4056,(R u102 Z288 102),(R u102 Z288 102)⟩,(R u95 Z1157 95),(R Z2297 u61 61),Z3506⟩,⟨Z517,(R (R Z1364 u31 31) u59 59),Z2594,Z3761⟩,⟨Z703,(R u127 (R u95 Z1594 95) 127),Z2871,Z3883⟩,⟨(R u82 Z903 82),Z1959,(R Z3199 u61 61),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z971 18),Z2019,(R u63 Z3272 63)⟩,⟨⟨Z344,Z4106,Z344,Z344⟩,Z1224,(R Z2354 u38 38),Z3596⟩,⟨(R Z588 u44 44),Z1424,Z2665,Z3805⟩,⟨Z778,Z1746,Z2932,Z3915⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4017 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1032,Z2057,Z3341⟩,⟨⟨Z403,Z4135,Z403,Z403⟩,Z1268,(R u63 Z2396 63),Z3651⟩,⟨Z632,(R u95 Z1484 95),(R (R Z2726 u55 55) u61 61),Z3833⟩,⟨Z795,Z1866,Z2969,Z3935⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4040,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1083 18),(R u108 (R u107 Z2200 107) 108),Z3464⟩,⟨⟨(R u65 Z449 65),Z4157,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1316 82),Z2499,Z3733⟩,⟨Z659,(R u32 Z1515 32),Z2781,Z3864⟩,⟨(R u18 (R u1 Z833 1) 18),(R u102 (R u98 Z1932 98) 102),Z3086,Z3955⟩⟩,⟨⟨⟨Z302,Z4061,Z302,Z302⟩,(R u95 Z1163 95),Z2320,Z3525⟩,⟨(R Z536 u43 43),(R u95 Z1379 95),(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨Z720,(R u127 (R u95 Z1599 95) 127),(R Z2880 u55 55),Z3895⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1971,Z3221,Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4005,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z982 18),Z2029,Z3318⟩,⟨⟨Z353,Z4111,Z353,Z353⟩,Z1235,(R u102 Z2363 102),Z3615⟩,⟨(R u108 Z598 108),Z1452,Z2678,Z3810⟩,⟨Z782,(R Z1770 u43 43),(R (R Z2938 u59 59) u61 61),Z3919⟩⟩,⟨⟨⟨Z184,(R Z4024 u23 23),Z184,Z184⟩,Z1053,(R Z2086 u43 43),Z3395⟩,⟨⟨(R u1 Z411 1),Z4139,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1280,Z2449,Z3668⟩,⟨Z638,Z1500,(R (R Z2747 u119 119) u125 125),Z3841⟩,⟨Z805,(R Z1877 u38 38),Z2978,Z3939⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4045,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1103 82),(R u108 (R u107 Z2259 107) 108),Z3489⟩,⟨⟨Z469,Z4161,Z469,Z469⟩,(R u82 Z1328 82),Z2525,Z3739⟩,⟨Z665,Z1533,Z2788,Z3874⟩,⟨(R u82 (R u65 Z859 65) 82),(R u102 (R u98 Z1942 98) 102),(R (R Z3096 u44 44) u59 59),Z3959⟩⟩,⟨⟨⟨Z318,Z4079,Z318,Z318⟩,Z1182,(R (R Z2326 u111 111) u125 125),Z3560⟩,⟨Z544,(R u32 Z1395 32),(R (R Z2641 u119 119) u123 123),Z3786⟩,⟨Z724,(R u32 Z1623 32),Z2901,Z3899⟩,⟨(R Z938 u23 23),(R Z1983 u55 55),(R (R Z3227 u125 125) u128 128),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4009,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z999 82),(R u102 Z2040 102),Z3324⟩,⟨⟨Z380,Z4125,Z380,Z380⟩,Z1242,(R u102 Z2370 102),Z3619⟩,⟨(R u108 Z607 108),(R Z1468 u31 31),(R (R Z2696 u100 100) u114 114),Z3823⟩,⟨Z786,(R u107 Z1792 107),(R (R Z2959 u123 123) u125 125),Z3923⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4029 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1069,(R u107 Z2106 107),Z3437⟩,⟨⟨(R u1 Z424 1),Z4145,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1290 18),Z2459,Z3686⟩,⟨Z646,(R u32 Z1504 32),Z2753,Z3849⟩,⟨Z812,(R u102 Z1886 102),Z2991,(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z275,Z4049,Z275,Z275⟩,(R u82 Z1115 82),Z2281,Z3496⟩,⟨⟨Z497,Z4165,Z497,Z497⟩,Z1343,(R u34 (R u18 Z2551 18) 34),Z3756⟩,⟨Z671,Z1546,(R u102 Z2795 102),Z3879⟩,⟨(R u18 Z890 18),(R u102 (R u98 Z1949 98) 102),(R (R Z3119 u123 123) u128 128),(R Z3963 u23 23)⟩⟩,⟨⟨⟨Z330,Z4091,Z330,Z330⟩,(R u32 Z1200 32),Z2332,Z3574⟩,⟨(R u107 Z551 107),Z1403,(R (R Z2646 u119 119) u123 123),Z3792⟩,⟨(R Z748 u31 31),(R u32 (R Z1631 u31 31) 32),(R Z2908 u119 119),Z3904⟩,⟨Z953,(R Z2006 u111 111),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3991,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z966,Z2016,(R u63 Z3269 63)⟩,⟨⟨Z336,Z4101,Z336,Z336⟩,Z1214,Z2342,Z3589⟩,⟨Z565,(R u32 Z1413 32),Z2655,Z3800⟩,⟨(R u95 Z767 95),(R u34 (R u1 Z1669 1) 34),Z2920,Z3912⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4014,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1011 82),(R u102 Z2051 102),Z3335⟩,⟨⟨Z400,Z4131,Z400,Z400⟩,Z1256,(R u63 Z2385 63),Z3639⟩,⟨Z628,(R u95 Z1475 95),(R (R Z2721 u55 55) u61 61),Z3830⟩,⟨Z792,(R u34 Z1812 34),Z2965,Z3931⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4034,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1077 18),(R u34 Z2134 34),Z3460⟩,⟨⟨(R u65 Z443 65),Z4154,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1305 18),(R u108 Z2479 108),Z3703⟩,⟨Z653,(R u32 Z1512 32),(R Z2776 u38 38),Z3861⟩,⟨(R Z826 u96 96),Z1894,(R (R Z3015 u106 106) u114 114),Z3951⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4057,(R u102 Z289 102),(R u102 Z289 102)⟩,Z1158,(R Z2299 u61 61),Z3517⟩,⟨Z518,(R (R Z1366 u31 31) u59 59),Z2597,Z3762⟩,⟨Z705,(R u127 (R u95 Z1595 95) 127),Z2872,Z3884⟩,⟨(R u82 Z906 82),Z1962,(R Z3200 u61 61),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3998,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z972 18),Z2020,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z345,Z4108,Z345,Z345⟩,Z1227,(R u102 Z2357 102),Z3602⟩,⟨(R Z590 u44 44),(R Z1442 u96 96),Z2670,Z3806⟩,⟨Z779,Z1752,(R (R Z2933 u59 59) u61 61),Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4018 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1043,Z2064,Z3372⟩,⟨⟨Z404,Z4136,Z404,Z404⟩,Z1271,(R u63 Z2398 63),Z3652⟩,⟨Z633,(R u95 Z1485 95),Z2732,Z3835⟩,⟨(R u32 Z796 32),Z1867,Z2971,Z3936⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4041,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1087 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3465⟩,⟨⟨(R u65 Z450 65),Z4158,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1319 82),Z2511,Z3735⟩,⟨Z660,(R u32 Z1516 32),(R u102 Z2782 102),Z3866⟩,⟨(R u18 (R u1 Z836 1) 18),(R u102 (R u98 Z1936 98) 102),(R (R Z3092 u44 44) u59 59),Z3956⟩⟩,⟨⟨⟨Z305,Z4062,Z305,Z305⟩,(R u95 Z1166 95),(R (R Z2323 u111 111) u125 125),Z3546⟩,⟨Z539,(R u95 Z1384 95),(R (R Z2620 u55 55) u59 59),Z3773⟩,⟨Z721,(R (R u95 Z1600 95) u96 96),(R Z2881 u55 55),Z3896⟩,⟨Z917,(R Z1979 u55 55),(R (R Z3224 u125 125) u128 128),Z3976⟩⟩⟩,⟨⟨⟨⟨Z88,Z4006,Z88,Z88⟩,(R u18 Z983 18),Z2031,Z3319⟩,⟨⟨Z361,Z4112,Z361,Z361⟩,Z1236,(R u102 Z2364 102),Z3616⟩,⟨(R u108 Z600 108),Z1453,Z2680,Z3813⟩,⟨(R u32 Z783 32),(R u107 Z1789 107),Z2946,Z3920⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z4025 u23 23),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1059,(R Z2088 u43 43),Z3424⟩,⟨⟨(R u1 Z420 1),Z4140,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1282,Z2450,Z3670⟩,⟨Z640,(R u32 Z1501 32),(R (R Z2748 u119 119) u125 125),Z3845⟩,⟨Z807,(R u102 Z1880 102),Z2981,Z3940⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4046,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1107 82),(R u108 Z2268 108),Z3491⟩,⟨⟨Z471,Z4162,Z471,Z471⟩,(R u82 Z1329 82),(R (R Z2537 u97 97) u114 114),Z3745⟩,⟨Z667,Z1535,(R u102 Z2789 102),Z3875⟩,⟨(R u82 (R u65 Z862 65) 82),(R u102 (R u98 Z1943 98) 102),(R Z3097 u44 44),Z3960⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4083,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u32 Z1196 32),(R (R Z2328 u111 111) u125 125),Z3561⟩,⟨(R u107 Z545 107),(R u32 Z1399 32),(R (R Z2642 u119 119) u123 123),Z3787⟩,⟨Z725,(R u32 (R Z1628 u31 31) 32),Z2904,(R Z3900 u23 23)⟩,⟨(R Z940 u23 23),(R Z1984 u55 55),(R Z3228 u125 125),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4010,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1000 82),(R u102 Z2041 102),Z3325⟩,⟨⟨Z383,Z4127,Z383,Z383⟩,Z1247,Z2371,Z3620⟩,⟨Z612,(R (R Z1469 u31 31) u61 61),(R (R Z2697 u100 100) u114 114),Z3826⟩,⟨(R u32 Z787 32),(R (R Z1795 u97 97) u100 100),(R (R Z2960 u123 123) u125 125),Z3924⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4030 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1070,Z2109,Z3445⟩,⟨⟨(R u1 Z426 1),Z4147,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1293 18),(R Z2460 u44 44),Z3688⟩,⟨Z648,Z1506,Z2755,Z3854⟩,⟨Z814,(R u102 Z1887 102),Z2992,Z3944⟩⟩,⟨⟨⟨Z276,Z4051,Z276,Z276⟩,(R u82 Z1119 82),Z2283,Z3498⟩,⟨⟨(R (R Z509 u66 66) u106 106),Z4166,(R (R Z509 u66 66) u106 106),(R (R Z509 u66 66) u106 106)⟩,Z1344,(R u34 (R u18 Z2557 18) 34),Z3758⟩,⟨Z694,(R Z1547 u96 96),(R u102 Z2799 102),Z3880⟩,⟨(R u18 (R Z900 u2 2) 18),(R u102 (R u98 Z1950 98) 102),Z3177,Z3964⟩⟩,⟨⟨⟨Z331,Z4093,Z331,Z331⟩,(R u32 Z1202 32),Z2333,Z3575⟩,⟨(R u107 Z554 107),Z1404,Z2647,Z3793⟩,⟨(R Z749 u31 31),(R u32 Z1632 32),(R (R Z2909 u119 119) u128 128),Z3906⟩,⟨Z961,(R (R Z2008 u111 111) u119 119),(R u63 Z3265 63),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3993,(R u65 Z24 65),(R u65 Z24 65)⟩,Z967,Z2017,(R u63 Z3270 63)⟩,⟨⟨Z341,Z4104,Z341,Z341⟩,Z1215,Z2345,Z3591⟩,⟨Z568,Z1414,Z2656,Z3801⟩,⟨(R Z772 u111 111),(R u34 Z1714 34),Z2921,Z3913⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4015,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1012 82),(R u102 Z2052 102),Z3337⟩,⟨⟨Z401,Z4132,Z401,Z401⟩,Z1260,(R u63 Z2390 63),Z3641⟩,⟨Z630,Z1478,(R (R Z2722 u55 55) u61 61),Z3831⟩,⟨(R u32 Z793 32),(R Z1824 u44 44),Z2966,Z3932⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4036,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1081 18),(R u34 Z2135 34),Z3462⟩,⟨⟨(R u65 Z446 65),Z4155,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1306 18),(R (R Z2485 u111 111) u128 128),Z3704⟩,⟨Z654,(R u32 Z1513 32),(R Z2778 u38 38),Z3862⟩,⟨(R Z828 u96 96),Z1898,(R (R Z3017 u106 106) u114 114),Z3952⟩⟩,⟨⟨⟨(R u102 Z293 102),Z4059,(R u102 Z293 102),(R u102 Z293 102)⟩,(R u95 Z1160 95),(R Z2300 u61 61),Z3521⟩,⟨Z524,(R (R Z1367 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3763⟩,⟨Z718,(R u127 (R u95 Z1597 95) 127),Z2875,Z3885⟩,⟨(R u82 Z907 82),Z1965,(R Z3201 u61 61),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3999,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z974 18),Z2021,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z346,Z4109,Z346,Z346⟩,(R Z1229 u96 96),Z2358,Z3613⟩,⟨Z593,(R Z1446 u96 96),Z2671,Z3808⟩,⟨(R u32 Z780 32),Z1765,(R (R Z2934 u59 59) u61 61),Z3917⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4020 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1044 u23 23),Z2070,Z3384⟩,⟨⟨Z405,Z4137,Z405,Z405⟩,Z1274,(R u63 Z2402 63),Z3663⟩,⟨Z634,(R u95 Z1487 95),Z2736,Z3837⟩,⟨(R u32 Z797 32),Z1868,Z2972,Z3937⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4042,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1089 18),(R u108 (R u107 Z2255 107) 108),Z3467⟩,⟨⟨(R u65 Z452 65),Z4159,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1323 82),Z2512,Z3737⟩,⟨Z663,Z1525,Z2783,Z3868⟩,⟨(R u18 (R u1 Z838 1) 18),(R u102 (R u98 Z1937 98) 102),(R Z3093 u59 59),Z3957⟩⟩,⟨⟨⟨Z309,Z4063,Z309,Z309⟩,(R u95 Z1169 95),(R Z2324 u111 111),Z3553⟩,⟨(R u107 Z542 107),(R Z1391 u123 123),Z2623,Z3774⟩,⟨Z722,(R u32 Z1617 32),(R Z2883 u55 55),Z3897⟩,⟨Z926,Z1980,(R (R Z3225 u125 125) u128 128),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4007,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z985 18),(R Z2034 u38 38),Z3321⟩,⟨⟨Z372,Z4113,Z372,Z372⟩,Z1239,Z2365,Z3617⟩,⟨(R u108 Z601 108),Z1455,Z2682,Z3816⟩,⟨Z784,(R u107 Z1790 107),Z2948,Z3921⟩⟩,⟨⟨⟨Z194,(R Z4026 u23 23),Z194,Z194⟩,Z1064,(R u107 Z2102 107),Z3432⟩,⟨⟨(R u1 Z421 1),Z4141,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1287,(R Z2456 u44 44),Z3680⟩,⟨Z643,(R u32 Z1502 32),(R (R Z2750 u119 119) u125 125),Z3847⟩,⟨Z808,(R u102 Z1881 102),Z2989,Z3941⟩⟩,⟨⟨⟨Z244,Z4047,Z244,Z244⟩,(R u82 Z1109 82),(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3493⟩,⟨⟨Z472,Z4163,Z472,Z472⟩,(R u82 Z1332 82),(R (R Z2538 u97 97) u114 114),Z3746⟩,⟨Z668,Z1536,(R u102 Z2793 102),Z3876⟩,⟨(R u82 (R u65 Z864 65) 82),(R u102 (R u98 Z1944 98) 102),(R u108 Z3111 108),Z3961⟩⟩,⟨⟨⟨Z328,Z4085,Z328,Z328⟩,(R u32 Z1197 32),Z2329,Z3564⟩,⟨(R u107 Z547 107),(R u32 Z1400 32),(R Z2644 u123 123),Z3789⟩,⟨Z735,(R u32 (R Z1629 u31 31) 32),(R (R Z2906 u119 119) u128 128),Z3901⟩,⟨Z950,Z1997,(R Z3229 u128 128),(R Z3981 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4011,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1007 82),Z2045,Z3327⟩,⟨⟨Z385,Z4128,Z385,Z385⟩,Z1248,(R u102 Z2375 102),Z3632⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),(R (R Z2699 u100 100) u114 114),Z3827⟩,⟨(R u32 Z789 32),(R u34 Z1800 34),(R (R Z2961 u123 123) u125 125),Z3926⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4031 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1074,(R (R Z2115 u97 97) u106 106),Z3447⟩,⟨⟨(R u65 Z437 65),Z4149,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1297 18),(R Z2461 u44 44),Z3691⟩,⟨Z650,Z1507,Z2757,Z3858⟩,⟨Z816,(R u102 Z1888 102),Z2995,Z3945⟩⟩,⟨⟨⟨(R u102 Z277 102),Z4053,(R u102 Z277 102),(R u102 Z277 102)⟩,(R u82 Z1120 82),Z2285,Z3500⟩,⟨⟨Z512,Z4167,Z512,Z512⟩,Z1355,(R u34 (R u18 Z2560 18) 34),Z3759⟩,⟨Z700,(R Z1548 u96 96),(R Z2801 u114 114),Z3881⟩,⟨(R u82 Z901 82),(R u102 Z1955 102),Z3194,Z3965⟩⟩,⟨⟨⟨Z332,Z4095,Z332,Z332⟩,(R Z1205 u23 23),Z2335,Z3578⟩,⟨(R u107 Z556 107),(R u32 Z1406 32),Z2652,Z3794⟩,⟨Z752,(R u34 (R u1 Z1663 1) 34),(R (R Z2910 u119 119) u128 128),Z3908⟩,⟨Z962,(R (R Z2009 u111 111) u119 119),(R u63 Z3266 63),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3994,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z2018,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z342,Z4105,Z342,Z342⟩,Z1218,(R Z2351 u38 38),Z3595⟩,⟨Z579,Z1418,Z2664,Z3803⟩,⟨Z777,(R (R u34 (R Z1729 u2 2) 34) u38 38),Z2922,Z3914⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4016,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1023,(R u102 Z2053 102),Z3339⟩,⟨⟨Z402,Z4133,Z402,Z402⟩,Z1265,(R u63 Z2392 63),Z3644⟩,⟨Z631,Z1479,(R (R Z2724 u55 55) u61 61),Z3832⟩,⟨(R u32 Z794 32),Z1852,Z2968,Z3934⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4038,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1082 18),(R u108 (R u107 Z2198 107) 108),Z3463⟩,⟨⟨(R u65 Z447 65),Z4156,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1311,Z2488,Z3706⟩,⟨Z657,(R u32 Z1514 32),(R Z2779 u38 38),Z3863⟩,⟨Z830,(R Z1904 u97 97),Z3071,Z3953⟩⟩,⟨⟨⟨Z300,Z4060,Z300,Z300⟩,Z1161,(R Z2302 u61 61),Z3524⟩,⟨Z529,(R u95 Z1378 95),(R (R Z2616 u55 55) u59 59),Z3764⟩,⟨Z719,(R u127 (R u95 Z1598 95) 127),Z2878,Z3886⟩,⟨(R u82 Z910 82),Z1969,Z3220,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z981 18),Z2028,Z3317⟩,⟨⟨Z347,Z4110,Z347,Z347⟩,(R Z1230 u96 96),Z2359,Z3614⟩,⟨(R u108 Z595 108),Z1447,Z2673,Z3809⟩,⟨Z781,(R Z1768 u43 43),(R (R Z2935 u59 59) u61 61),Z3918⟩⟩,⟨⟨⟨Z172,(R Z4022 u23 23),Z172,Z172⟩,(R Z1046 u23 23),Z2083,Z3385⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,Z1277,Z2435,Z3665⟩,⟨Z637,Z1490,Z2745,Z3840⟩,⟨Z804,(R Z1875 u38 38),Z2977,Z3938⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4044,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1094 18),(R u108 (R u107 Z2256 107) 108),Z3488⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,(R u82 Z1325 82),Z2513,Z3738⟩,⟨Z664,Z1532,(R u102 Z2787 102),Z3873⟩,⟨(R u18 (R u1 Z840 1) 18),(R u102 (R u98 Z1938 98) 102),(R (R Z3094 u44 44) u59 59),Z3958⟩⟩,⟨⟨⟨Z315,Z4064,Z315,Z315⟩,(R Z1178 u119 119),(R (R Z2325 u111 111) u125 125),Z3559⟩,⟨Z543,Z1394,Z2630,Z3784⟩,⟨Z723,(R u32 Z1618 32),(R Z2884 u55 55),Z3898⟩,⟨Z937,(R Z1982 u55 55),(R (R Z3226 u125 125) u128 128),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4008,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z997 82),(R u102 Z2039 102),Z3323⟩,⟨⟨Z377,Z4124,Z377,Z377⟩,Z1241,(R u102 Z2369 102),Z3618⟩,⟨(R u108 Z606 108),Z1464,Z2691,Z3817⟩,⟨(R u32 Z785 32),Z1791,Z2958,(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4028 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1065,(R u107 Z2103 107),Z3434⟩,⟨⟨(R u1 Z423 1),Z4143,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1288,(R Z2458 u44 44),Z3684⟩,⟨Z645,(R u32 Z1503 32),(R (R Z2752 u119 119) u125 125),Z3848⟩,⟨Z810,(R u102 Z1882 102),Z2990,Z3942⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z4048,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,(R u82 Z1113 82),Z2276,Z3495⟩,⟨⟨Z486,Z4164,Z486,Z486⟩,Z1341,(R (R Z2539 u97 97) u114 114),Z3749⟩,⟨Z670,Z1545,Z2794,Z3878⟩,⟨(R u82 (R u65 Z866 65) 82),(R u102 (R u98 Z1948 98) 102),(R u108 Z3113 108),Z3962⟩⟩,⟨⟨⟨Z329,Z4087,Z329,Z329⟩,(R u32 Z1199 32),Z2330,Z3572⟩,⟨(R u107 Z548 107),(R u32 Z1401 32),(R (R Z2645 u119 119) u123 123),Z3791⟩,⟨(R Z747 u31 31),(R u32 (R Z1630 u31 31) 32),(R (R Z2907 u119 119) u128 128),Z3902⟩,⟨Z952,(R (R Z2005 u111 111) u119 119),(R u63 Z3235 63),(R Z3982 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4012,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1008 82),Z2046,Z3328⟩,⟨⟨Z386,Z4129,Z386,Z386⟩,Z1251,(R Z2378 u106 106),Z3633⟩,⟨Z621,(R (R Z1471 u31 31) u61 61),Z2700,Z3828⟩,⟨Z790,(R u34 Z1802 34),(R Z2962 u123 123),Z3928⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4032 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1075,(R u34 Z2122 34),Z3451⟩,⟨⟨(R u65 Z440 65),Z4151,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1299 18),(R u108 Z2472 108),Z3692⟩,⟨Z651,Z1509,Z2762,Z3859⟩,⟨Z818,Z1892,Z2998,Z3947⟩⟩,⟨⟨⟨Z287,Z4055,Z287,Z287⟩,Z1126,Z2294,Z3505⟩,⟨Z513,(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3760⟩,⟨Z702,(R u127 (R u95 Z1592 95) 127),Z2859,Z3882⟩,⟨(R u82 Z902 82),Z1958,(R Z3198 u61 61),Z3967⟩⟩,⟨⟨⟨Z333,Z4097,Z333,Z333⟩,Z1211,Z2339,Z3579⟩,⟨(R u107 Z557 107),(R u32 Z1407 32),Z2653,Z3797⟩,⟨(R u95 Z753 95),(R u34 (R u1 Z1666 1) 34),(R Z2911 u128 128),Z3909⟩,⟨Z963,(R (R Z2010 u111 111) u119 119),(R u63 Z3267 63),Z3986⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
