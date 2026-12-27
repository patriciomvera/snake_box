import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126456722931776) (lf 155655) (lf 155655)) (lf 30239724216359) (lf 12175256454401242972170) (lf 16175136944)) (node (lf 9731956871) (lf 495422350444281894) (lf 5973385237) (lf 3187075)) (node (lf 3246879176145877778440) (lf 12685058227) (lf 121510733455517) (lf 9664225296)) (node (lf 10671546511) (lf 103916399665309) (lf 108807456308923179341512744) (lf 12885426211))) (node (node (node (lf 10134610055) (lf 126458199326806) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 5436448781) (lf 133605831098546)) (node (lf 6493974569610265067656) (lf 26941189365777) (lf 423386199232135190) (lf 3211569)) (node (lf 50031738724379) (lf 35737953558581) (lf 53332555800609) (lf 102264782405656)) (node (lf 35736342732817) (lf 576496490458316848) (lf 61030211084331) (lf 16241680498))) (node (node (node (lf 2885902347) (lf 128657893703776) (lf 2885902347) (lf 2885902347)) (lf 102815948431499) (lf 53331750395921) (lf 66527500640313)) (node (lf 14161207443) (lf 106114751783057) (lf 53332287234073) (lf 3195211)) (node (lf 102815008776331) (lf 106115288604825) (lf 106994141370980030466244642) (lf 102265050841116)) (node (lf 106113677893785) (lf 11953940565911115726914) (lf 7315742765) (lf 136351119769646))) (node (node (node (lf 112709673787531) (lf 133056342933606) (lf 112709673787531) (lf 112709673787531)) (lf 11879686315) (lf 120410819158163) (lf 63778922922044)) (node (lf 47832447000599) (lf 92487031319405306755432466) (lf 120410617757850) (lf 3211631)) (node (lf 121508719763613) (lf 12550758555) (lf 495453140528414790) (lf 105563719991326)) (node (lf 1400995) (lf 15503777927) (lf 7449960495) (lf 117660227125306)))) (node (node (node (node (lf 1335431) (lf 136352327729216) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 13758980235) (lf 64329148424243)) (node (lf 11745222795) (lf 97318524510375) (lf 16443416787) (lf 3326211)) (node (lf 101715094462601) (lf 12416622741) (lf 1008927827197329612) (lf 15369109520)) (node (lf 18144022470673) (lf 864795044787683500) (lf 132506789404841) (lf 14362632278))) (node (node (node (lf 13355901063) (lf 136353804124246) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 15906480331) (lf 7852679221)) (node (lf 792721505079378056) (lf 62126769446959) (lf 14430126230) (lf 3309875)) (node (lf 50029859659787) (lf 35737953558553) (lf 4722803383716721328160) (lf 123155503644696)) (node (lf 53328528744465) (lf 12953559225) (lf 495455339820105770) (lf 102266258800686))) (node (node (node (lf 10403029131) (lf 15435874405) (lf 10403029131) (lf 10403029131)) (lf 129204361715851) (lf 1728595) (lf 576527279736946744)) (node (lf 7748434236364146507923) (lf 132504104607917) (lf 423388948615282762) (lf 3293523)) (node (lf 120409073868939) (lf 864792845361676440) (lf 1089999767986790562) (lf 119857237147676)) (node (lf 123708011454621) (lf 1745101) (lf 110016382146554406048989228) (lf 14362001462))) (node (node (node (lf 112711552966797) (lf 136355146301546) (lf 112711552966797) (lf 112711552966797)) (lf 12685025453) (lf 133605092909203) (lf 8590835806)) (node (lf 87421443301523) (lf 133603213598867) (lf 53332555816989) (lf 3342709)) (node (lf 6936696433977169445004) (lf 35738222026797) (lf 128108608643271) (lf 123155906297886)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 62129856946257) (lf 15369453626)))) (node (node (node (node (lf 89070240874630) (lf 15435874371) (lf 89070240874630) (lf 89070240874630)) (lf 783718705347707014) (lf 14698504331) (lf 63228495937586)) (node (lf 6420178585566483398790) (lf 97318524477583) (lf 16443416725) (lf 3227941)) (node (lf 720660063086346376) (lf 16443154581) (lf 1008927826794610844) (lf 133050571571216)) (node (lf 35736342749209) (lf 1581215) (lf 136905372803241) (lf 1876131))) (node (node (node (lf 110511187370119) (lf 126458467762266) (lf 110511187370119) (lf 110511187370119)) (lf 15637749897) (lf 15906480269) (lf 136905641320629)) (node (lf 3422773267) (lf 35737416572945) (lf 53332287348809) (lf 3178821)) (node (lf 120407194837147) (lf 66524279136281) (lf 15101296800) (lf 128653061865496)) (node (lf 88521357631633) (lf 12953526433) (lf 130307900137643) (lf 119858445107246))) (node (node (node (lf 11476787339) (lf 16107044965) (lf 11476787339) (lf 11476787339)) (lf 8633913991695749628042) (lf 50033618214931) (lf 16712007864)) (node (lf 99516071190675) (lf 132503030800529) (lf 121510733439179) (lf 3228003)) (node (lf 8043618172539877081226) (lf 32989308665898) (lf 958565) (lf 128653330300956)) (node (lf 123708011454609) (lf 12027736542807803314182) (lf 132507057627309) (lf 1876022))) (node (node (lf 1171471) (lf 15906349229) (lf 1089990970819895442) (lf 1056833)) (node (lf 118207768879239) (lf 1482805) (lf 6510321749) (lf 83572547584016)) (node (lf 8117414155484147122316) (lf 33539064438813) (lf 127558852821190) (lf 131951999451166)) (node (lf 1417385) (lf 7047094345) (lf 4722875450107926216784) (lf 133053390143546)))) (node (node (node (node (lf 2582715319200744800263) (lf 119861129461846) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 3825541159) (lf 5436448843) (lf 133605898215603)) (node (lf 97316511015053) (lf 11745419407) (lf 52232641470487) (lf 3162407)) (node (lf 828750302635262088) (lf 30790016974870) (lf 6376087639) (lf 10200834072)) (node (lf 53330676293663) (lf 105565599940766) (lf 9150634525732254580904) (lf 15704809578))) (node (node (node (lf 900812294115631238) (lf 136354072559706) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747488267) (lf 1654926) (lf 1103514964915290292)) (node (lf 12013707411) (lf 106114751783085) (lf 66526963769429) (lf 3293509)) (node (lf 120407060603019) (lf 94300641436780481642561560) (lf 1859683) (lf 86871887822876)) (node (lf 106113677910161) (lf 581699) (lf 129758144315562) (lf 126455514972206))) (node (node (node (lf 13624500363) (lf 16643981413) (lf 13624500363) (lf 13624500363)) (lf 4094042157) (lf 120410953392339) (lf 70376529690716)) (node (lf 954862087519248530) (lf 32439284441139) (lf 120960977617098) (lf 3342697)) (node (lf 121506840682651) (lf 12685107379) (lf 2007269) (lf 10940039198)) (node (lf 352291) (lf 127008023060679) (lf 7584211051) (lf 16241279030))) (node (node (lf 87420906365067) (lf 61026184060971) (lf 6241820755) (lf 8657969249)) (node (lf 963857191810515078) (lf 3825639445) (lf 6510321693) (lf 95667175669776)) (node (lf 10805829787) (lf 35738221912093) (lf 127008761233574) (lf 11678277678)) (node (lf 1876141) (lf 13490512009) (lf 16175169768) (lf 119859653066816))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128655746220096) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540153895) (lf 12175328511995280900106) (lf 132506990739632)) (node (lf 10671497359) (lf 495422350444281870) (lf 7852499029) (lf 3260675)) (node (lf 84122774184073) (lf 12148170901) (lf 121510733389981) (lf 117657408552976)) (node (lf 720663361889681550) (lf 103916399599773) (lf 108807751488355205353373736) (lf 12886237248))) (node (node (node (lf 11208351879) (lf 128657222615126) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 7315628109) (lf 2007157)) (node (lf 720655664502898824) (lf 35737416622121) (lf 118211661586583) (lf 3244337)) (node (lf 32437673615379) (lf 31339772813337) (lf 53332555735073) (lf 105563317338136)) (node (lf 53328528777233) (lf 576496490458316832) (lf 59930564976683) (lf 16643981347))) (node (node (node (lf 5033385995) (lf 131956428636256) (lf 5033385995) (lf 5033385995)) (lf 129205167038635) (lf 62128917192777) (lf 576527280542384216)) (node (lf 12013756563) (lf 132504104607919) (lf 66526963769369) (lf 3244363)) (node (lf 120407194820747) (lf 136902151184553) (lf 133606435250403) (lf 105563585773596)) (node (lf 123705863938201) (lf 1679561) (lf 7584194637) (lf 12482723894))) (node (node (node (lf 112710479093899) (lf 136354877866086) (lf 112710479093899) (lf 112710479093899)) (lf 12684992683) (lf 133604958691475) (lf 1056879)) (node (lf 30238650327059) (lf 102816485367955) (lf 1810525) (lf 3285391)) (node (lf 103914386137229) (lf 102816351084699) (lf 495453140528414758) (lf 10603749406)) (node (lf 1466531) (lf 127008023044231) (lf 7449927727) (lf 119859250413626)))) (node (node (node (node (lf 1204363) (lf 14362001475) (lf 1204363) (lf 1204363)) (lf 127005338443943) (lf 129207314784459) (lf 63779392733266)) (node (lf 10671480967) (lf 11879702699) (lf 14295916693) (lf 3350935)) (node (lf 101715094446217) (lf 16443187381) (lf 1008927827197329564) (lf 126453501706256)) (node (lf 35736342749213) (lf 851282596235411612) (lf 136904835915977) (lf 14630469667))) (node (node (node (lf 13356032135) (lf 123159932829786) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 13758980237) (lf 8121131093)) (node (lf 792721505079361672) (lf 62125695688721) (lf 14430027926) (lf 3211577)) (node (lf 50031738740763) (lf 66524816023607) (lf 4722803383716452892704) (lf 10201374744)) (node (lf 53330676293657) (lf 12953559217) (lf 495454789460115498) (lf 105564793733166))) (node (node (node (lf 11476770955) (lf 15436914790) (lf 11476770955) (lf 11476770955)) (lf 129205167022219) (lf 50033618231379) (lf 16712106216)) (node (lf 1220629) (lf 132503030833297) (lf 423388948615282714) (lf 3318163)) (node (lf 6862900449933387776138) (lf 1116998273120764072) (lf 827491) (lf 123155772080156)) (node (lf 106113677861009) (lf 1876173) (lf 132507057873101) (lf 14630469686))) (node (node (node (lf 918820095555379338) (lf 133057014022256) (lf 918820095555379338) (lf 918820095555379338)) (lf 11879686285) (lf 133605361344659) (lf 1056889)) (node (lf 118207768879251) (lf 837768498751226002) (lf 6241869909) (lf 3252619)) (node (lf 8117288054694580748428) (lf 35738222026781) (lf 128108608643239) (lf 15369224222)) (node (lf 1384611) (lf 5973286983) (lf 62129856946225) (lf 126456320278586)))) (node (node (node (node (lf 1105927) (lf 15704342595) (lf 1105927) (lf 1105927)) (lf 1035920284480454790) (lf 15772246155) (lf 134706483716307)) (node (lf 1187857) (lf 11879702671) (lf 1098999269653364884) (lf 3260709)) (node (lf 828750302635278484) (lf 9002857885867424759956) (lf 6510338139) (lf 136349106503696)) (node (lf 53328528793625) (lf 1532079) (lf 132506789159081) (lf 15435874339))) (node (node (node (lf 92919001391241) (lf 128657491050586) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 13624729743) (lf 134706483601589)) (node (lf 5570453523) (lf 62126769446953) (lf 66526963769431) (lf 3195205)) (node (lf 102814874558611) (lf 66524816023605) (lf 15101296800) (lf 131951596797976)) (node (lf 123705863954589) (lf 12953460897) (lf 129758144512202) (lf 123156980039726))) (node (node (node (lf 13624270987) (lf 16108003440) (lf 13624270987) (lf 13624270987)) (lf 3288703019) (lf 102157552558725185994768402) (lf 136905574121656)) (node (lf 99516339658901) (lf 132504104607889) (lf 121510733439131) (lf 3309923)) (node (lf 3394345040695296950284) (lf 32989308665882) (lf 1876195) (lf 131951865233436)) (node (lf 7084274890716363292816) (lf 14430052551) (lf 1080994218402152652) (lf 15435874358))) (node (node (lf 25839664226315) (lf 15906218125) (lf 1089990970954113170) (lf 8658034801)) (node (lf 118208171532435) (lf 3825639475) (lf 53332555767837) (lf 85771570872336)) (node (lf 8117414157133615890572) (lf 4094124077) (lf 127558852821158) (lf 133051511095326)) (node (lf 1482921) (lf 5436416009) (lf 4722875450107926216752) (lf 136351925076026)))) (node (node (node (node (lf 10134560903) (lf 123159664394326) (lf 10134560903) (lf 10134560903)) (lf 3825606697) (lf 7315497035) (lf 134156727894226)) (node (lf 97316511015049) (lf 792729753094504590) (lf 423386749323591750) (lf 3211559)) (node (lf 1269787) (lf 30790016876566) (lf 6376087583) (lf 10939990040)) (node (lf 18143888220177) (lf 1581121) (lf 9150666052578913616040) (lf 16107044899))) (node (node (node (lf 900812294652502150) (lf 15033213024) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831894059) (lf 1622158) (lf 1117027413064843444)) (node (lf 14161191059) (lf 97318524526737) (lf 53332287332377) (lf 3342661)) (node (lf 120409073885339) (lf 106115288703129) (lf 63229100089443) (lf 10940022812)) (node (lf 123705863954577) (lf 614467) (lf 129207784521898) (lf 128654538260526))) (node (node (node (lf 7453250302387237781643) (lf 16644874360) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288702989) (lf 133605092925651) (lf 70376529690684)) (node (lf 1237015) (lf 32439284424723) (lf 990912328639266970) (lf 3244397)) (node (lf 86322065875085) (lf 103916399648939) (lf 1892455) (lf 95668115193886)) (node (lf 417827) (lf 118210990497927) (lf 7584211047) (lf 16643981366))) (node (node (lf 9731956875) (lf 61026184060967) (lf 7852433491) (lf 8657969217)) (node (lf 1253401) (lf 7852204085) (lf 123709890978005) (lf 9664118800)) (node (lf 10805829783) (lf 4362575917) (lf 1908841) (lf 1335350)) (node (lf 1876149) (lf 15638012041) (lf 132506990739632) (lf 123158187999296))))) (node (node (node (node (node (lf 1138823) (lf 131954281152576) (lf 1138823) (lf 1138823)) (lf 30239724199943) (lf 14698520779) (lf 1990771)) (node (lf 11745239183) (lf 495422350444249102) (lf 6241820693) (lf 3285391)) (node (lf 101715094462613) (lf 16443154611) (lf 123709890928797) (lf 119856431841296)) (node (lf 1318945) (lf 106115557138589) (lf 136905372803303) (lf 1335363))) (node (node (node (lf 13355835527) (lf 131955757547606) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 7315496973) (lf 8121131123)) (node (lf 792713258540826760) (lf 26941189333009) (lf 14430126278) (lf 3162419)) (node (lf 50029859659795) (lf 66524279136309) (lf 4722803383716721393744) (lf 117657945423896)) (node (lf 53330676293661) (lf 576496490458251296) (lf 61030076801067) (lf 16644333688))) (node (node (node (lf 5033517067) (lf 133055940280416) (lf 5033517067) (lf 5033517067)) (lf 129204227498123) (lf 53331750363153) (lf 576527280542384184)) (node (lf 14161240211) (lf 132503030849681) (lf 1794139) (lf 3342667)) (node (lf 120409073901723) (lf 136902151184537) (lf 1053968771944571042) (lf 10469531676)) (node (lf 106113677893777) (lf 1745097) (lf 7584194605) (lf 12885426230))) (node (node (node (lf 95118293082253) (lf 131957099724906) (lf 95118293082253) (lf 95118293082253)) (lf 11611234445) (lf 133605361377491) (lf 1056863)) (node (lf 30238650327047) (lf 133603213615283) (lf 53332555817037) (lf 3277173)) (node (lf 121506572181645) (lf 846779546229620890) (lf 495453140528185382) (lf 117658348077086)) (node (lf 1859747) (lf 1035945575462789254) (lf 13503521126143666995246) (lf 123157785346106)))) (node (node (node (node (lf 1335435) (lf 14630469699) (lf 1335435) (lf 1335435)) (lf 127004935774343) (lf 129206375243915) (lf 63779392733234)) (node (lf 11745222791) (lf 97318524510351) (lf 16443482325) (lf 3178789)) (node (lf 101715631349897) (lf 12685058197) (lf 1008927827197264028) (lf 128652524994576)) (node (lf 53328528793629) (lf 1581243) (lf 136904835915945) (lf 14631067738))) (node (node (node (lf 13745036271623) (lf 14630559834) (lf 13745036271623) (lf 13745036271623)) (lf 12416524425) (lf 15906611405) (lf 112434528969722038816768052)) (node (lf 1204243) (lf 35737416605713) (lf 118211594469526) (lf 3277113)) (node (lf 87421711769747) (lf 31339772715033) (lf 1843420) (lf 15369175064)) (node (lf 53330676293649) (lf 12953559201) (lf 130307900334283) (lf 11677491246))) (node (node (node (lf 13624254603) (lf 15704342629) (lf 13624254603) (lf 13624254603)) (lf 6862972516324592599178) (lf 63227757764691) (lf 136905574121656)) (node (lf 46731190542357) (lf 106114751733905) (lf 423388948615217178) (lf 3162467)) (node (lf 8043618172539944263826) (lf 1531963) (lf 860261) (lf 15369207836)) (node (lf 123705863905425) (lf 125358554317000) (lf 132507057873069) (lf 15033172022))) (node (node (node (lf 918828891648401546) (lf 136355548954736) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906250925) (lf 981902380739747986) (lf 1056881)) (node (lf 87421443301511) (lf 1089973376486105250) (lf 6241869901) (lf 3187075)) (node (lf 8117414157133615939732) (lf 4362575931) (lf 128108608413863) (lf 126454441230366)) (node (lf 1417379) (lf 7047028807) (lf 62129856716849) (lf 128655343566906)))) (node (node (node (node (lf 2617319431) (lf 16107044931) (lf 2617319431) (lf 2617319431)) (lf 1384489) (lf 129207314768011) (lf 134706483716275)) (node (lf 44531361882121) (lf 11745452199) (lf 1761367) (lf 3309861)) (node (lf 828746454143238280) (lf 31339772698647) (lf 6510338135) (lf 85772107743256)) (node (lf 35736342749201) (lf 1532063) (lf 136904835670185) (lf 15436374118))) (node (node (node (lf 110511187435657) (lf 131956025983066) (lf 110511187435657) (lf 110511187435657)) (lf 32438747504683) (lf 1654982) (lf 136905641074869)) (node (lf 10134659219) (lf 62126769446929) (lf 53332287348761) (lf 3227973)) (node (lf 120407060603027) (lf 66524816023593) (lf 1843360) (lf 133051108442136)) (node (lf 88521357598865) (lf 106115288670369) (lf 129758144512170) (lf 11677769774))) (node (node (node (lf 11476885643) (lf 16241279077) (lf 11476885643) (lf 11476885643)) (lf 3020251149) (lf 102158438002440724053245970) (lf 7852630109)) (node (lf 117108525703317) (lf 7084346957107568115856) (lf 121510733373595) (lf 3342691)) (node (lf 3394471143134332141588) (lf 32989308600346) (lf 1908965) (lf 133051376877596)) (node (lf 8265006124671624741008) (lf 15503794375) (lf 1067481769849749676) (lf 15704342582))) (node (node (lf 25839664226311) (lf 8707709976289488486540) (lf 1744981) (lf 8658034785)) (node (lf 118208171532423) (lf 4094074931) (lf 6510321741) (lf 86871082516496)) (node (lf 1302559) (lf 4094124061) (lf 1044962122311188646) (lf 136350046027806)) (node (lf 1876137) (lf 7047159881) (lf 4722875450107926020144) (lf 12885450816)))) (node (node (node (node (lf 11208302727) (lf 14362124374) (lf 11208302727) (lf 11208302727)) (lf 7046832169) (lf 6241787981) (lf 134156727894194)) (node (lf 97317584773263) (lf 1450033) (lf 423386749323591702) (lf 3244331)) (node (lf 32437673631771) (lf 30239925518358) (lf 6376054815) (lf 95667712540696)) (node (lf 35736342732825) (lf 35738222010417) (lf 1925227) (lf 16107462768))) (node (node (node (lf 1138699) (lf 15369764960) (lf 1138699) (lf 1138699)) (lf 90068884478223274941366282) (lf 13557612686) (lf 2039929)) (node (lf 10403111059) (lf 132503030849709) (lf 66526426865689) (lf 3162439)) (node (lf 102815008776339) (lf 136902151184565) (lf 106993846205060452603936802) (lf 95667980976156)) (node (lf 123708011454623) (lf 680003) (lf 1941613) (lf 131953073193006))) (node (node (node (lf 42333143965709) (lf 128658296356966) (lf 42333143965709) (lf 42333143965709)) (lf 7315267629) (lf 118211795902611) (lf 70376529559612)) (node (lf 30238650343447) (lf 63225878470707) (lf 120960977617050) (lf 3309933)) (node (lf 103914386186389) (lf 12550824107) (lf 61029942616163) (lf 10603642910)) (node (lf 811043) (lf 15503909063) (lf 7584210991) (lf 105565599039546))) (node (node (lf 87420906365063) (lf 61026049810471) (lf 6241853525) (lf 8657838145)) (node (lf 3246771085906328846344) (lf 7852236853) (lf 123709890977997) (lf 102264245534736)) (node (lf 10805829775) (lf 4362575901) (lf 66528037642343) (lf 12482723875)) (node (lf 1026919682631073954) (lf 127556839325832) (lf 132506990739632) (lf 12885729344))))) (node (node (node (node (node (lf 1204359) (lf 133053792796736) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 15772262603) (lf 64329148555315)) (node (lf 10671480971) (lf 495421800352890894) (lf 14832804051) (lf 3293443)) (node (lf 101715631349911) (lf 12685090997) (lf 123709890863261) (lf 123154966773776)) (node (lf 18144022470681) (lf 106115557073053) (lf 132506789404873) (lf 14362001443))) (node (node (node (lf 11208417415) (lf 133055269191766) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 14832738507) (lf 7852679253)) (node (lf 792721505079378060) (lf 35737416622097) (lf 118211594469526) (lf 3277107)) (node (lf 32437673615371) (lf 35737953558569) (lf 4722803383716721393696) (lf 119856968712216)) (node (lf 35736342700049) (lf 576496490189815840) (lf 495455339820105802) (lf 11677384750))) (node (node (node (lf 9597722763) (lf 136354475212896) (lf 9597722763) (lf 9597722763)) (lf 129205167055019) (lf 62128917192721) (lf 576527280542253112)) (node (lf 14161436819) (lf 106114751766673) (lf 51133398278171) (lf 3162451)) (node (lf 120409073868947) (lf 136901614182553) (lf 1089997568963535010) (lf 117658213859356)) (node (lf 123705863938193) (lf 1876169) (lf 7315497005) (lf 548918))) (node (node (node (lf 112710479126669) (lf 133056611369066) (lf 112710479126669) (lf 112710479126669)) (lf 15906218155) (lf 120410953375891) (lf 909407)) (node (lf 47832447049751) (lf 133602810945683) (lf 6510321755) (lf 3309941)) (node (lf 121508719730837) (lf 1548349) (lf 495452590436827174) (lf 119857371365406)) (node (lf 434221) (lf 1646665) (lf 1974385) (lf 12483076154)))) (node (node (node (node (lf 1335443) (lf 15033172035) (lf 1335443) (lf 1335443)) (lf 127005338427527) (lf 15772377291) (lf 63779392602162)) (node (lf 11745353871) (lf 11879702695) (lf 14832803989) (lf 3195173)) (node (lf 6789122479188201341064) (lf 16443220149) (lf 995415378645057692) (lf 131951059927056)) (node (lf 18144022437905) (lf 1581231) (lf 136905372803273) (lf 15033720928))) (node (node (node (lf 84122371432583) (lf 15369715802) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 14832738445) (lf 136905641320661)) (node (lf 1812111379) (lf 62126769446957) (lf 53332287348821) (lf 3350935)) (node (lf 87421711769739) (lf 66524279136297) (lf 15101296800) (lf 126454038577176)) (node (lf 88521357631641) (lf 12953526449) (lf 130307900334251) (lf 117659421818926))) (node (node (node (lf 10403045515) (lf 15705350250) (lf 10403045515) (lf 10403045515)) (lf 8633913990596238000266) (lf 63228026216531) (lf 16712106168)) (node (lf 86321931657363) (lf 132504104607913) (lf 423388398255423514) (lf 3195235)) (node (lf 8043618172539944263818) (lf 33539064487979) (lf 893029) (lf 126454307012636)) (node (lf 123708011454617) (lf 1630279) (lf 130307900154029) (lf 827446))) (node (node (node (lf 918828892453707914) (lf 136355683172466) (lf 918828892453707914) (lf 918828892453707914)) (lf 12684992653) (lf 1089988771796639890) (lf 1056865)) (node (lf 118208171548823) (lf 8929061900174174208146) (lf 6241869853) (lf 3219847)) (node (lf 8117414157133615939724) (lf 4094124085) (lf 127008828350631) (lf 128653464518686)) (node (lf 1482915) (lf 5973352521) (lf 62129454063665) (lf 131953878499386)))) (node (node (node (node (lf 4765048839) (lf 16643981379) (lf 4765048839) (lf 4765048839)) (lf 3288670247) (lf 1053962173263995018) (lf 134706483585203)) (node (lf 79724190736521) (lf 11745452175) (lf 48934106587207) (lf 3326245)) (node (lf 828750302635278472) (lf 30790016974886) (lf 6510338079) (lf 86871619387416)) (node (lf 53328528793617) (lf 1433759) (lf 8855486620552901755048) (lf 15704342563))) (node (node (node (lf 756688309946753158) (lf 133055537627226) (lf 756688309946753158) (lf 756688309946753158)) (lf 58827831877675) (lf 13557612686) (lf 1117027414004498644)) (node (lf 10403094675) (lf 91882494582086001678942224) (lf 66526426882073) (lf 3260741)) (node (lf 102814874558603) (lf 66524816023577) (lf 15101296800) (lf 136349643374616)) (node (lf 123705863954585) (lf 869298094524989600) (lf 1062978719843958954) (lf 15369355310))) (node (node (node (lf 13624369291) (lf 16242221170) (lf 13624369291) (lf 13624369291)) (lf 7315234859) (lf 102158438020455122562727954) (lf 7852499005)) (node (lf 117110136348821) (lf 1466419) (lf 120410684874907) (lf 3211625)) (node (lf 3394471143134332141580) (lf 32438948806682) (lf 1941733) (lf 136349911810076)) (node (lf 319523) (lf 13490512007) (lf 1080994217999302828) (lf 16107044918))) (node (node (lf 25840603766799) (lf 1433647) (lf 5973385299) (lf 8658034753)) (node (lf 711652314142883974) (lf 4094107701) (lf 53332555702301) (lf 10939924496)) (node (lf 18144022454295) (lf 4362575925) (lf 127558852591782) (lf 11677319203)) (node (lf 1482925) (lf 15638012103) (lf 132507057856689) (lf 117660629778496)))) (node (node (node (node (lf 13355786375) (lf 15369683030) (lf 13355786375) (lf 13355786375)) (lf 7046897705) (lf 7315529805) (lf 134156727763122)) (node (lf 97316510998665) (lf 35737416622125) (lf 423386749323493398) (lf 3326251)) (node (lf 50029859676187) (lf 1515577) (lf 1843297) (lf 10200989720)) (node (lf 53328528777241) (lf 35737953509409) (lf 61030211084363) (lf 16241279011))) (node (node (node (lf 2885787659) (lf 126458870415456) (lf 2885787659) (lf 2885787659)) (lf 129204361732267) (lf 62128917192781) (lf 66528305946681)) (node (lf 12013723795) (lf 132503030849705) (lf 66526963769417) (lf 3162443)) (node (lf 120407194820755) (lf 136901614280857) (lf 106994141352965631956762658) (lf 10469425180)) (node (lf 88521223381137) (lf 811075) (lf 7584194667) (lf 133052584837166))) (node (node (node (lf 86321394720907) (lf 131956831289446) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 133605361361107) (lf 70375992688700)) (node (lf 47830836387863) (lf 92487031301390908245950482) (lf 120960977551514) (lf 3342701)) (node (lf 103914386186381) (lf 12550824091) (lf 61029808365639) (lf 102265185058846)) (node (lf 1368227) (lf 14430036103) (lf 7449960551) (lf 12482797626))) (node (node (lf 96216999387271) (lf 216198623455920142) (lf 7852466261) (lf 3162371)) (node (lf 3246879176145877778452) (lf 12416622771) (lf 123709890977949) (lf 105562780467216)) (node (lf 10671579287) (lf 106115557187757) (lf 62129454243913) (lf 12483584058)) (node (lf 1368103) (lf 1663051) (lf 16175169712) (lf 15369502784))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eca438c4650949 0x1eaa439c7070556 0x1bfa43ac2ab056a 0x21d643a86f90552) (w 0x1ee243bc3cf0949 0x1ef243cc85f0bba 0x21e643c85db0bc6 0xe9a43dc0770505)) (q (w 0x81c2b3487d854e 0x2206261872e90ff 0x242441c36b0749 0x21421c488580a2) (w 0x218c440883e910f 0x222615a83a69103 0x1f92445c32b0c89 0x150c2b8488d8256))) (q (q (w 0x22462be8642911f 0x1faa449c5170a55 0xc5a44ac8310256 0x103c26c48978656) (w 0x226e112859a9133 0x4244ec0210875 0xf4c1ef83cd0812 0x228620483cc913f)) (q (w 0xa02451c3cf0935 0xaa41d348a5840e 0x20d42748752914f 0x22ae1b587529153) (w 0x22b63ad82470ebd 0x12aa457c57b0c85 0x177c42f48b181e2 0x145440c48b38bb2)))) (q (q (q (w 0x146441548b58a26 0x137a45ac8b51036 0x145c3b348b7809e 0x146c3b448b98a26) (w 0xa0a45dc8b91056 0x65438348bd8476 0xba400848bf8332 0x1bb435248c183c6)) (q (w 0x7a416f868d0d4b 0xe861b683a085bf 0x1592461c30b0c75 0xbfc17548c58afa) (w 0x23261b683a2918f 0x1fea465c66f0332 0x7f2466c1c10386 0xe3c3ad48cf8676))) (q (q (w 0x70c3b448d18722 0x23563c4801091a7 0x1d9a46bc5170a51 0x4e400848d98a32) (w 0x1dfc3f188db826a 0x1e363c6801091bb 0x237409d8133026e 0x237e3c1801091bb)) (q (w 0x42470c78f0021 0x1a2c35d477f8efe 0x10d2471c6970782 0xd0446748e587ba) (w 0x239e04787b0919f 0x2382474c0870f19 0x21c00848eb810e 0x23b647585150f12))))) (q (q (q (q (w 0xc6a477c08f0f65 0x14543fb48f1863e 0x23c3d748f38ff6 0x1eca477c8ef0a2a) (w 0x53247ac7af0a2a 0x1fda0a6c14f0016 0x420a7c7610a3a 0x23de1e687918f22)) (q (w 0x23e609f81430021 0x23ee41e8513105d 0xc7247ec2d706a5 0x1dec00848ff85ba) (w 0x1f2419588288ef7 0x12cc3ed49018fee 0x462481c7cd0f92 0xcac4234905868a))) (q (q (w 0x1a3a483c7cd0ff6 0x1aae0f486ab0dde 0x1a4c17086850d4d 0x207c3c481fc8d0b) (w 0x242635883c08f13 0x1a2e0f4868b0d2d 0xbe61e082f90d76 0x1da234bc41109bd)) (q (w 0x1872485c51d0a2a 0x10f2486c5530ab2 0x14543f0490f8946 0x21c46f49118fca) (w 0x245606180109227 0x4248bc5430b69 0x19ac4044919827e 0x113c265491b8ce2)))) (q (q (q (w 0x20942c28820923b 0x19bc3358846923f 0x19cc33c88469243 0x1f3433a87da9247) (w 0x249e0758114924b 0x362494c66d0e65 0x59e186848f02ce 0x123e3ad851d0f5d)) (q (w 0x10ec21a80530121 0x1dac28e881e9257 0x10d421383cc925b 0x127c3d7492f8a66) (w 0x236646c87649263 0x236428e851b1031 0x24ce20884d891b3 0x24d63b885d90edd))) (q (q (w 0x24de3aa836b0fe1 0x20e249cc37d0e79 0x20a249dc7750a36 0x4249ec7750a3a) (w 0x145c3b2493f8ef2 0x1db2485c90b1036 0x1dba4a0c83f0a2e 0x21024a1c7730a76)) (q (w 0x250c28b88450a76 0x1dac28b883c928b 0x1e3c28b8758928f 0x154c2ac861a8f1f) (w 0x8fc2e785b69293 0x1174254494b880e 0x8841128600929b 0x177c2ed8864929f)))))) (q (q (q (q (q (w 0x210c33a886c92a3 0x156432649239246 0x17843de49538aaa 0x17643dd495590ca) (w 0x1f024aac9550bba 0x21024abc7af0966 0xff24acc7b30bc2 0x1894323495b8b0e)) (q (w 0x257e1f0843a92bb 0xd524b0c37d0745 0x25961ba89638476 0xa1a4b3c66510f9) (w 0xd4a4b4c20700ee 0x4741ba896b85ba 0x16a24b7c7e512db 0x16f42fd49718b7e))) (q (q (w 0x25d611382d492e7 0x239c04189670e09 0x259a473c5130ff2 0x130c3234977835a) (w 0x25ee2df865892f3 0xff24bec2dd0c19 0xaac2fa497f845e 0x3cc0084981888e)) (q (w 0x155c2ea498381ea 0x261e1ba865e930b 0x1a344c4c6ed0cfd 0x19124c5c1e90006) (w 0x20c37e498d8af6 0x18943ba498f8ebe 0x183c24c83189323 0x21a419588028933)))) (q (q (q (w 0x26561ba865c9327 0x19fe340867f0005 0x197a340c33112f1 0xa421d49798b7e) (w 0x2666311865a932f 0xd424cdc6250c1d 0xcc418d499d85ba 0x268609f88e0933f)) (q (w 0xd524d1c3290635 0x6141d249a58466 0x26a60c283a2934f 0xe924d5c4870a21) (w 0x199446449ad853a 0x7fc18d49af8652 0x26ce14e83a69363 0x26d6194832b0e6d))) (q (q (w 0x26de3f9823b0f81 0x26e63d3832b0f55 0x191a4ddc2070635 0x2f400849bd8662) (w 0xb741ab49bf8042 0x270e10382869383 0x271647983290e49 0x151e0f285530a8d)) (q (w 0x271e02a80570b75 0x10f24e4c9950e95 0x14c2dd49cb881e 0x189424c49cd80a2) (w 0x273e20788b48933 0x22ea4e8c32b074d 0xdac1d149d3881e 0xc5a4ebc66513ab))))) (q (q (q (q (w 0x145c39449d985ba 0xcac3b049db8e2e 0x1f3428b875c93bb 0x278616e861093bf) (w 0xa123c7c78f0021 0x37418c49e3840e 0x279e16e831893cb 0x27a63d985170eb5)) (q (w 0x1dba4f5c14709b9 0x159a4f6c8410a2e 0xb3405049ef8cce 0x3b4074801093e3) (w 0x27d60da870293e7 0x22c475851311d1 0x1f8c28987e491d3 0x27e62de85f893ef))) (q (q (w 0x27ee41f85131061 0x1ac4363c6ed0d8d 0x1afe37686be93fb 0x27fe1e084010d62) (w 0x24fa48cc9191071 0x1382500c08b011e 0x19944444a03881e 0x1ef4153870e940b)) (q (w 0x282613b82a9140f 0x14d2503c875140d 0xcc44044a0b82fa 0x283e1ea843a941b) (w 0x14b2508c3d30955 0x28561e68a13890e 0x138250bca110952 0x13c21c4a1988ca)))) (q (q (q (w 0x287627e83cc9437 0x10e250fc3750e85 0xf4c21a4a21811e 0x244e04589129447) (w 0xf32512c4670951 0x119c2524a27880a 0x28ae22e84a69453 0x28b628984110ff1)) (q (w 0x17e42ff822b0b31 0x1fec0bc8532945f 0x10143fc814d0a26 0x28ce50b87fa9463) (w 0x1fe428c85130fee 0x28d63ff8407081e 0x1d840a785171465 0x1eaa519c7ff072e))) (q (q (w 0x109c5184a3792c6 0x28c45198a369463 0x200c08d874306ea 0x12b2518c7dd146a) (w 0x236c0a78a3387be 0x28de3c184d70262 0x1fec3b081b30a65 0x105c289851b084e)) (q (w 0x28d402b8a370ff2 0x53c51988de946b 0x15c26b8145028e 0x146c1ca8760946f) (w 0x28d45188a370ff2 0x28d626b84a89463 0x1164233889f0955 0x227e25487830ffe))))))) (q (q (q (q (q (q (w 0x19424cfc0e1133d 0x81c4cf880911e2 0x10ec1ea83f71002 0x3843ff84fb079a) (w 0x1eac3e287230a5a 0x53c0c18397036e 0x101444f87f711e6 0x2594401489f9462)) (q (w 0x1eac3a184070242 0xe5c0d98a170fba 0x1fec3b08183072a 0x1464289851b0fee) (w 0x1ffc518889f0ff2 0xf240be892e913f 0x1d8421987ff0786 0x1fdc50b889f0a36))) (q (q (w 0x23c63ff87f90a32 0x13442538a0b029d 0x14b444f843311e2 0x1d84233891291e3) (w 0x24be28985170ff2 0x23c447987fb095a 0x137244fc89f0866 0x16f432c48f1884e)) (q (w 0x28c644f8434933f 0x18e251bc4870799 0x28e632586510616 0x12a251dca11029d) (w 0x237c0a78a3d818a 0x10e4012804f11f2 0x1fe4518889f0f06 0x287627d8a1c947f)))) (q (q (q (w 0x282c21c4a418a5a 0x13f41e68a3b1487 0x1fe444f87ff09f6 0x227c3fc8a3f09be) (w 0x146c52187609477 0x138251dc89f1476 0xf7c47c8439125e 0x227c3c185170ec2)) (q (w 0x28c43fd85130ff2 0x243a44fca3b11e6 0x1e0c4c18a2d010e 0x227c3fd85170ec2) (w 0x260c516814309c2 0x1e0c3fd85170ec2 0x81c2b14783913e 0x12942688a2291f3))) (q (q (w 0x28b61e6892f87a6 0x1ffc3c184fd09f6 0x28c616e860e8f07 0x28ee44f817b0a69) (w 0x2f446f80290949 0x28fe3c1889f09ba 0x1362521c78309b9 0x1e0c51f8a4300ae)) (q (w 0x15c0278436947f 0x227c25187830d2e 0x227446f4783947e 0x28fc25180c10f06) (w 0x28ec3b04783913e 0x1fe428987fb0a36 0x15f42f947838f06 0x28fe17f83489477))))) (q (q (q (q (w 0x192c327822f0b2d 0x2916332865e9487 0x1e0c0a7817b113d 0x53e3c188f30a6a) (w 0x1ac238dc71b0021 0x1ac61e080031312 0x1e0e16c82db1315 0x4244fc30f0c75)) (q (w 0x156451c41eb83d6 0xaac14248f38c96 0x238e47181e89313 0xc72523c6230cb9) (w 0x19941d34a49840e 0x1ebc28c87b09497 0x1c9428c8726949b 0x1e9c194871c949f))) (q (q (w 0x294e277865e94a3 0x14322a2c5530a89 0x14aa285c50b0792 0x15c21e450d888e) (w 0x12a252ac0870306 0x123430d4a5788ca 0x296e22f84dd14b3 0x193a52ec40f0869)) (q (w 0xc6252fc64b045e 0x1a140f44a619372 0x23c647884e08d0b 0x19a2531c36d06a5) (w 0x299e2898a658cde 0xd52534c5430c35 0x19c44b04a6b823a 0x29b633b83a292c3)))) (q (q (q (w 0x19a22eac42d0ba9 0xb3c2fd4a6f8cf6 0x17642df85a694e3 0x7c1fc803a94e7) (w 0x180253bc22d14eb 0x4ac2664a798b0a 0xa742bd860094f7 0x29f619b83a70c92)) (q (w 0x18042fc826d0ba9 0x37c25a849e94ff 0x1bc40c487149503 0x2a161ee84ac9507) (w 0x286a543c4e70999 0x12cc24d4a1b80ae 0x2a2e43c86689513 0x17c2546c0830875))) (q (q (w 0x166a2bfc57f0886 0x18cc31781fd0b9a 0x2a46070849e951f 0xbfc549c5cd03f9) (w 0x2a563278a5f1486 0x149a54bc0e7093d 0x16242b94a9989d2 0x2a7627385269537)) (q (w 0x1cf254fc57b0ac1 0x64c38e4aa1831a 0xd9c0b8873c9547 0x2a9632c865b09de) (w 0x188c553c4e70cb1 0x1aee35d83c09553 0x2a6a555c02f021d 0x2ab60fe85d7041a)))))) (q (q (q (q (q (w 0x15c4557c02b0ae5 0x18cc55681f1151e 0x2a3e1e485430c36 0x1582448c8910f79) (w 0x1ef443c8aad8afa 0x297c5498a429563 0x231c3274a9385ca 0x12a405f8a931567)) (q (w 0x2a9a549c62f0c3e 0x1eca553c6230b7a 0x12345538ab58a5a 0x2ac655887b8956f) (w 0x2ae61b681ab0745 0x1e9a55dc8d10f55 0x1ec21c4abd94c2 0x2a740cb86f9157f))) (q (q (w 0x1ea2560c5130eb6 0xe441ca87ab1572 0x2b04077871d0662 0x2a2a560c4a90f4e) (w 0xb4c01c4ac38a26 0x142c0e08119076e 0x7cc18183010926 0x2af4467838d05d6)) (q (w 0x130c38e8ac30b9a 0x36c05f80111582 0x187c16b851f0952 0x1edc54987c1156e) (w 0x2982249c7b10ef2 0x1e9c07b8535039e 0x21c21c450b81b6 0x12a405f80110a16)))) (q (q (q (w 0x187c16b84930f66 0x1de454987c1156e 0x1ea2249c7b10f6e 0x10d2285c7ab06da) (w 0x2302249c49307ca 0x2c12648cf8496 0xdd41a94a6185d6 0x440a487a91527)) (q (w 0x1cf408d82d70186 0x123430f877911b6 0x124e24984e109b2 0x2fc46dc4130021) (w 0x2a9c30d4ab78952 0xe543ad4abd8b5a 0x123455e8ab49583 0x2af62d6861b0f62))) (q (q (w 0x2af420a891509b9 0x1de430d8621091a 0x1ee2249c4930b5a 0x4841a94abd9122) (w 0xa42544ac586ea 0xf3c21a4ac7894a 0x2b2e0958a629593 0x2b3621c80250869)) (q (w 0x28cc1ef80210879 0x23441ca850a959f 0x2b34249450b8eb6 0x2b465548ab48927) (w 0x124c2d6861b091a 0x124a569c5bd0f62 0x26f2249cad3081e 0xd8c12649bd896e))))) (q (q (q (q (w 0x2b4e46782ea86c7 0x12342de8ad10f61 0x2b4624985430c36 0x296c26c80571229) (w 0x186c310848d15a2 0x1de42498543151e 0x1edc52144938f6e 0x187c2a18a94922b)) (q (w 0x19ac3e0862f0c36 0x124e3db87790926 0x19a2547c6230cb1 0x21e43de8a958cda) (w 0x1be4041875a95a3 0x10d456683e495ab 0x2b462898ad095af 0x1edc24983cd0b96))) (q (q (w 0x144467824c95b3 0x10b456c8ab495b7 0x2b6624987b7079a 0xf3456ec42d0a59) (w 0xd8e02a836295bf 0x10a456c84d90f61 0x1edc24983cd085a 0xac4678a6095b3)) (q (w 0x18ec2c685710ae6 0x18842dd830503fa 0x173c56c85430c36 0x1de424983cd0852) (w 0xdb41a844938f6e 0x2b6609584ca94c3 0x2b5a568cad10f65 0x2b442e583cd08b6)))) (q (q (q (w 0x1322568c4930f6e 0x65c3ad4ae18a26 0x139c2644ae38df2 0x11242898ad107fe) (w 0x126a568c7b30926 0x119456b4ae58a2a 0x1ec422f83cd0852 0x2b463db849315a2)) (q (w 0x2b4256fc45b15bd 0xffc2644ae795ba 0x1cf42dd84ef15d3 0x2bb63db8a1495d7) (w 0x2b462498ad115ce 0x6140c6816b0e79 0x2bbe4ab852695cf 0x132413383ff0b75))) (q (q (w 0x1942578c3c90bae 0x88e2c685730446 0x1874327835d118d 0x1de411181fd0c62) (w 0x10a42e785bb0f6e 0x173c0fe4af3879a 0x2bd62448631079a 0x2bde2a182230c9e)) (q (w 0x173c2dd836309bd 0x117c1e68429085a 0x1ad41e043638a86 0x2b442a18af28d6b) (w 0x2bc424980c70f6e 0x144c2738aa70c3a 0x124c56885430892 0x5c45754aa78f6e)))))))) (q (q (q (q (q (q (q (w 0xd7c1ae835904e6 0xbac0fe848b090e 0x187406382ff08da 0x88c57b8a4d15ea) (w 0x131455387b315be 0x124c56885430892 0x421acc7790f6e 0x163402a8573041a)) (q (w 0x10b457a85bb09be 0xd8c1e6861d0852 0xd643d8845f08d6 0x150c24987b70ef2) (w 0x2394236435995a2 0x1314554861d018e 0x1edc1e684290a86 0x2a9e56884930b7a))) (q (q (w 0x15c42b9802b11b5 0x7c4133859b0b76 0x15cc1f0821091b7 0x2b4a554c59b0ae2) (w 0x7cc2a1857107c2 0x894451857895a7 0x1edc3bc8aa915a6 0x2b4e2a185bb0a26)) (q (w 0x834575c3e10af1 0x2aa456984130022 0x18744ab87af0892 0x2a9c231845b0912) (w 0x2b442a183590926 0x15e2553c7790f6e 0x2a9244dc5711136 0x31c05d861d0c46)))) (q (q (q (w 0x11b42168431018a 0x124c2de87b7079a 0x2a962628ad10a86 0x2b92554c12b06a9) (w 0x1ec423287af12ae 0xf3c2498449154e 0x2b442a183591136 0x1edc56f4aa78f6e)) (q (w 0x2a9c3d98aa50926 0x118c46d85d6954b 0x124c3bc8aa50792 0xd6456887b70a86) (w 0x442cd8aae91b7 0x137c31d805503e6 0x10a4216861d0b76 0x117c23583cd06c6))) (q (q (w 0xd6444d88db0f62 0x150c24987b70ef2 0x1614325435995a2 0x16ec56d843886c7) (w 0x236e2a180110826 0x15e4552c0230875 0x150c46d8aa787c2 0x122430e85cd0ef2)) (q (w 0xd642e583cd08c6 0x2b442a184930f6e 0xf34244864a86b3 0x19b43de85cb0b0a) (w 0x2b441ac866b0f82 0x2b821acc4930f6e 0x236e1ff849389ce 0x1d6a557c4e70a51))))) (q (q (q (q (w 0x260c0758aa39546 0x2aea4c1c7790022 0x12a2568c197035a 0x1de421c8a1b137e) (w 0x2b4e4b087aa937f 0x1ec4478840b137d 0x26fe3db83cd1586 0x1d6c3d8851b0cd1)) (q (w 0x14b429a817d09fa 0x26fc3d984070872 0x26fe43c87b7079a 0x2b0e3d4812b06ad) (w 0x28a56fca7b0f51 0x101c56b4ae1805e 0x1edc578c3cd15cb 0x1ef433689bf15e7))) (q (q (w 0x1ae635c83c0937f 0x186c31083050c75 0x2bde0de853495eb 0x2be62be86730c85) (w 0x7f456d86310c3d 0x17e42ff859104c2 0x101c2dc8439159a 0x64c0d58aba95b7)) (q (w 0xd643bc8ada95f7 0x2b6e4df87b7079a 0x2b560cc81ad15a9 0x130c25480eb0e39) (w 0x1edc1ac8a2e95fb 0x19a24dfcadb137e 0x27f41e04adb8ce2 0x16e41258ab293fb)))) (q (q (q (w 0x2b1c05f8ab70022 0x2452559c7790952 0xb4c37c49158c5e 0x2bfe0cc81970f56) (w 0x3541f2801f0221 0x1c7439e843b13e6 0x1eac0d581a515aa 0x61457f875b11a2)) (q (w 0xe9c3d549f38ef2 0x193c18f83af1603 0x2b5c14e841313e6 0xd6448a862f0bfe) (w 0x2c0248ac7b30cde 0x14d414e83af030a 0xc624f9c31f0bfe 0x1eac4688b0181ce))) (q (q (w 0xc7c3d389f30ce2 0x1ebc48a8a430c9e 0xb5c1ac87b71566 0x24564df862f0c3e) (w 0x1ea24f9c14909c1 0x4842664ab39582 0x2b1c55b85b29583 0x9842ff8890956f)) (q (w 0x16d4209835d049a 0x1ee43e087790b66 0x1de430a8ab712ae 0x2246311891506b2) (w 0x12941e78a2f1561 0x2af2558c7c10f6e 0x1edc5588957145e 0x188c48a87c106b2)))))) (q (q (q (q (q (w 0x2ad444886210a72 0x1372448c9bf091a 0x144c4f487b102fe 0x2ac62548ab50a3e) (w 0x2ac655888991499 0xb5c119835d1585 0x1ea42858350956b 0xb5c119835d156a)) (q (w 0x1edc5178a8a956b 0x47c0908ab2956f 0xd6448a8ab69567 0x2af60288438956f) (w 0x7dc1754ac38b72 0xd7402a80c3049a 0xd7620785b909c2 0x1c7439e819d13ad))) (q (q (w 0x3bc3d489b90a0a 0x12a41ca87ab1562 0x146c3d9875b11a2 0xd743d88a4d0a26) (w 0x1de4448861f156e 0x24543e089bf06b2 0x1de6119835086bb 0xd72448c0e70f4d)) (q (w 0xd7648a87c10cd6 0xd6e1ad82630499 0x129248ac4270a59 0x2ad43d849bf87ba) (w 0x16cc3108917081e 0xd761ae83590a86 0x132a558c5850bf1 0xca41d34ab5823e)))) (q (q (q (w 0x2bb6576835c956f 0xbba2a2c1e50a89 0x77c10842ef83c6 0x18de2ac86368423) (w 0x152231cc5590c71 0x784126454983ca 0x93e0f0824e849b 0xbb2109c1df0425)) (q (w 0x78c17542ed83c6 0x230e2ac88c285d7 0x94231dc5590c75 0x15542cb425183c2) (w 0x166e2aa859a8b2f 0x174a2ebc5570bad 0x15542cc45d38aae 0x231e0f188c68b33))) (q (q (w 0x22ea503c39b140d 0x21c50048e991d2 0x227e246889e9403 0x8f21adc1e306b5) (w 0x15342c0423d83b2 0x100e1dd84028b03 0x160a200c3bb0801 0x1544316454d8a9a)) (q (w 0xb860ed82e08b07 0x115a2e4c54f0b91 0xef42294457877a 0x11561de845488a7) (w 0xf42104c1d70411 0x77429f43d18772 0x14f60ee853c8a7f 0x242a2a0c1dd0a81))))) (q (q (q (q (w 0x23b4485462d91de 0x23be075894c91db 0x1a024a6c3d512b5 0x144c54346818cea) (w 0x24663d2891892b7 0xb7a286c6790a19 0x239c45c42df83b6 0x239e33e85269173)) (q (w 0x2a02543c5131539 0x176c2f84a818a2e 0x2c1628984ca9607 0x24c2548c4b51521) (w 0x1a1c0014931891e 0x1a2634480028d0f 0x7a2001c6830005 0x1a3c0f446838d1a))) (q (q (w 0x1a3e34881e88d1b 0x7a2348c69303d1 0x1acc1e041e98d2a 0xf0635b83c08d27) (w 0x1b322f2c6e10bc9 0x1bb435e46958dda 0x1a6637686988d67 0x1b0235bc6ef0d9d)) (q (w 0x1bbc34646bd8dde 0x1a4e37786928d1b 0x1a3a360c6eb0da1 0x1bac35a468f8dd6) (w 0xe37180028d6b 0xf02348c6e30d21 0x1b2c36443c18dc6 0x1a1e36586868d93)))) (q (q (q (w 0x1a7a35cc6cb0d71 0x1abc344469f8d5e 0x77e0ef80108d13 0x420f7c1ef0021) (w 0x78400841e583ca 0x78e0f1801083c3 0x420f6c1ed0021 0x1d6400846af8f0a)) (q (w 0x1b363ca80108d97 0x42367c7a10021 0x1cec00846d18f3a 0x1b8e3d280108dc3) (w 0x42375c7990021 0x240fe40118dee 0x3600681fc8013 0x14fa007c00f03f9))) (q (q (w 0xefc29e41fd877e 0x14fe1df85408a7b 0x14f20fec54b03f9 0x152c29f453d8a96) (w 0x15062a985488a7f 0xe822a4c559113d 0x146c53d43a18ce2 0x1bbe3378a868ddb)) (q (w 0x247237bc51d152d 0xf24579473b8a32 0x14449f475995da 0x16e456687858872) (w 0x2bb41ae8469080e 0x19c43d5479586b2 0x1e543ac47998766 0xd7448a8a148eb3))))))) (q (q (q (q (q (q (w 0xd642a185b30f6e 0x166430047598eb2 0x1e564c2826d03e2 0x151430d479d945e) (w 0x123429647a18eb2 0x284c3db83cd0f42 0x78a3d2c7b7079a 0x19a244fc00d0012)) (q (w 0x284e3dd891d8bbe 0x109c21c4a158eb2 0x146c3ad8a010a5a 0x151430e80c7142a) (w 0x1ee43d887a50eb2 0x10b42ff47a18f42 0x1c744f287a6942b 0x1eac57b81cf0eb6))) (q (q (w 0xc7c29a82d70ce2 0x187433587c10c9e 0x1e863d087590a8a 0x29ee23680c70c39) (w 0x1ea2543c3ef11c5 0xdf41ba87ab071a 0x138c283873d0cba 0x14b43d287a10c46)) (q (w 0x2bb61b683a4952f 0x1f02579c12b06a5 0x168c3304af78cd6 0x2c1e1ba8355099a) (w 0x138c283873d0242 0x1ea433286230f76 0x4ac2778b069613 0x6f40e4875b0e7a)))) (q (q (q (w 0xe343d48b090a66 0x1d643dd86710f56 0x2c1e33286230f4a 0x2a5a343c6870d51) (w 0x1aa63d887a1160e 0x12723d0c4fd0a59 0x101456b4a9781c2 0x1e943d086a8960f)) (q (w 0x1e962438a588d53 0x296630e84890c41 0x105a584c9550cd1 0x10ec21a8b0b80a6) (w 0x255453f8569161b 0x2932587c7b70cd2 0x121c3d28b0f137e 0x9b44c24b0f89f6))) (q (q (w 0x14b2588c5f90c02 0x1d643db83cd161e 0x29cc3de4b0f8d52 0x13bc2644b138f76) (w 0x2c5e1bd868a962b 0x294a58cc9390749 0x15a457a4a5386ea 0x112458485f90b0a)) (q (w 0x10d439e8ab30996 0x138c21684270a0e 0x1aa41e487b70a5a 0xe92559c759161e) (w 0x1bdc3d34b1b86fa 0x2c7e52883a6963b 0x24fa590c9b30bfd 0x2c8e006800f0012))))) (q (q (q (q (w 0x29fa592c4490c3d 0x26b43004b278b0a 0x16fc3de49ad8b0a 0x224644888d09653) (w 0x2c3c55987a10f61 0x16a402284008f43 0x46c22484dc8803 0x3cc23484ac9567)) (q (w 0x1d6c1ee843b1402 0x2cae3d88a4d0a36 0x10e426c846b1401 0x1362596c48f080a) (w 0x13f45968465080a 0x1aa458787a11656 0x19ac59387c08f43 0x1d643db866d0f7a))) (q (q (w 0x1e823acc7a10d52 0x1e643004b0f8cda 0x1f0458787bd0b0a 0x1e8435485330cd6) (w 0x24e432e46a98eb2 0x267c51747598f56 0xe344ca87a88f33 0x1d6639e84e30eb2)) (q (w 0x1d623d0cab50eb5 0xf3428287c10c4a 0x1d6635487bf0f6e 0x132a4cac32912c1) (w 0xec45694ab58c12 0x193c18f8535030a 0xf3424685050e7a 0x1e823acc7590f6e)))) (q (q (q (w 0x16f42ff47a1837a 0x2c3e09084ca95a7 0xdd432e8ab51589 0xdf432e4ab58242) (w 0x1894596c4ef1657 0x2cb43d54b2f8f82 0x3744f34b2d8c4a 0x1d663ac852c9663)) (q (w 0x16ec599c2670bad 0x12aa59bc5b3166b 0x188c3054b3981b6 0x1ae436e4b3b8a72) (w 0x2cfe12f8b3d8b92 0x2d0608f84ef0995 0x2be25a1c053127d 0x112424d4b458c4a))) (q (q (w 0x2b1c05e893e968f 0x137402b8b498952 0xc7c1d34b4b89b2 0x286c566893e969b) (w 0xcdc5024b4f89ae 0x2d4e2df865a96a3 0x170e2e285c311c5 0x29b22e2c5a10cb5)) (q (w 0x103c59b48e386da 0x2d5622484a8966f 0x2ad25abc6230c9d 0xb745624ab589de) (w 0x2c8e3db8b2296b3 0x11525adc1a511cd 0x2ba42d9445593fa 0x87e10f858093fb)))))) (q (q (q (q (q (w 0x18425aec0ef0951 0x11242644b5f8a72 0x150c22489fc96c3 0x189432c49fd86ba) (w 0x1294060847096c7 0x2d9e1ec8b658956 0x196432e825f0b91 0x2dae36d85c896d3)) (q (w 0x18325b6c5870ae1 0x1b6c5b44b6f8a72 0x9c10846db8d6a 0x2dc629e860c96d3) (w 0x17e25b9c3d90955 0xb4c3004b7587ee 0x2de62a18af496ef 0xd725bdc5430b65))) (q (q (w 0x2df63db83cd08be 0x1b5c321821f0c8d 0x102c2d9421f8d26 0xe1400646938b96) (w 0x3d40788aa28daf 0x119c49f49839306 0x2d2e2328b4a9547 0x191c2bd8b771371)) (q (w 0x12924dcc6f90c86 0xdb432e4b7f87b2 0x2e0e0cc83a29703 0x1edc5bc83c506b9) (w 0x2dfe5bf835c970b 0x137a4bdc62512f5 0x175a5c3c149082a 0x16ec1ac82670786)))) (q (q (q (w 0xbaa5c4c54316f6 0xfdc2b94b8b860a 0xc7c1d14b8d8af2 0x2e461f184aa971f) (w 0x2e4e07880eb127d 0x2e5626f80c508dd 0x137430f811b11f9 0x2e141ff8b60972f)) (q (w 0xf145b34b619712 0xf0c2c38b1096cf 0x2e661ff84de970b 0xe9a5cdc53d0c15) (w 0x163c51c4b9d940e 0xf325d0c3c5173f 0x2cca5d1c5030a02 0x2cce2d985bb085a))) (q (q (w 0x1a76347869d0479 0x28e25d2c0f50955 0x2acc3084ba787ee 0x1ea43d382dd06a6) (w 0x2ace3ad850b072a 0xffc30586550b4d 0x4c426e84df0892 0xc5a32ac4f90e7a)) (q (w 0x1e9c30381ff073e 0x2acc2b9865b0f56 0xe7e3ad850b0722 0x15cc2b8802b0421) (w 0x16ca303c2230a17 0x163c1e64ab38b96 0x2eae2c585709753 0xd8c5d6c48d1471))))) (q (q (q (q (w 0x172c2fc4baf8b0a 0x2ece31c864e9763 0x13625dac2271645 0xd143284b95972a) (w 0x2ee62c28606976f 0x1372551caa30949 0x1bc0524bbb826a 0x189e313860a977b)) (q (w 0x45a5dfc30f0c71 0x98416a4bc18066 0xf141e487589787 0x2f1e2a385b2978b) (w 0x18e25e4c5690b65 0x2f2e521859703e6 0x27f25e6c12b0eb5 0x181a4fec58b06b2))) (q (q (w 0x11ac3104bcf8a86 0x2f4e0d588e697a3 0x256a5eac36d1359 0x17445914bd78256) (w 0x2f6e547864a97b3 0x19625eec4e30cbd 0x2824fcc4e713f2 0x17345da4bdf80ca)) (q (w 0x186a5dac5f90c02 0x2ed45884a7b94f6 0x151c559887897c3 0x2e525f1c40711ca) (w 0x15a459b8b330792 0x103c56b84350b0a 0x25542c287b897cb 0x2c225f3c7bb0bbe)))) (q (q (q (w 0xf742b84be98b0a 0x27fe02289fe97d7 0x9325f6c44f0935 0xe340288bef84ce) (w 0x151c3d585bb0b66 0x2fc621c88e515aa 0xf3c3dc853b0ac1 0x24fa5f9c43511ca)) (q (w 0xf4c1ef83cd11de 0x1c742098b930956 0x2f8c2938afb17e2 0x2fd63db8a6717ce) (w 0x1824201804506ad 0x106448486db0d7e 0x1b6e09586ed0996 0x1b6c3ad80f31401))) (q (q (w 0x2f3236dc7ad0f6a 0x112422e84cb1402 0x14a41f786db0952 0xf4c1e684750872) (w 0x193a36dc7b7086a 0x1a343504bcd8c6a 0xc6c1bd8203056e 0x37404983a70cbe)) (q (w 0x2443d5871d0652 0x23bc17887a70eb6 0x24fc5918395071a 0x1442de82670f52) (w 0x16ec2d985910db6 0x151c43c83cd0bb6 0x23945f883d30f72 0x1edc21a8439159a))))))))) (q (q (q (q (q (q (q (q (w 0x2fd43df87770f6a 0x19a45f38be30b3a 0x6045c980f68d43 0x12ac21d845d0042) (w 0x26fc5b383dd079a 0x16c42ff46db8f6e 0xd9c14e836517e3 0x294405f83a3074e)) (q (w 0x2b1c5a48b9301ee 0x1eac1ca84130952 0x22742554b49871a 0x2d243d44bf587be) (w 0x3cc3ad89830dda 0x2fd449f845d0952 0x1b6c43c8ba1079a 0x2f8c35083ff0826))) (q (q (w 0x13143db866917ce 0x19a45f088788d43 0x18d424483c9137e 0x1a8432586511472) (w 0x2fac3dc46a18f6e 0x1eec2a08be70bbe 0x2d2624483cc8db7 0x16342558b690af1)) (q (w 0x24fa5b4c3dd17d6 0x1eca5f0c08100f6 0x1afc20146a18d42 0x2b5455d4be39212) (w 0x10e41e784a102ee 0x132426583ff086a 0x1ad20bbc44f0a52 0x179429e84430c4e)))) (q (q (q (w 0x100c36186bd0d82 0x132426584190086 0x113c0bb87ad0f6a 0x19a43df855b0b3a) (w 0x10e3d986a10f5e 0x1edc5d08ae915ad 0x19a443c87bf089e 0x10e35080430f5e)) (q (w 0x2f9c2ef86070f71 0x19a402187bb0a82 0x29742a08b688087 0x22620bbc7af07ba) (w 0x28e4313c48d0912 0x10d41ea8be50c96 0x2a5a350c40f0f6e 0x125435046b5896a))) (q (q (w 0x5de02187b102ee 0x2f82350cbe90c0d 0x10e45ca84d908c2 0x5dc2a086a08d7b) (w 0x119c1b084e082ef 0x10e4028893f049a 0x16cc2dd826717ea 0x2c445944361881e)) (q (w 0x28e431183c90cb2 0x1a863dd87b70c96 0x158420883cf1545 0x1b065fa853b17e6) (w 0x1b6c360857b0d41 0x149a350c7bf0f76 0xd8435046c19306 0x2e9a1b0c7b10f5e))))) (q (q (q (q (w 0x103c56b8435078a 0xd8424a8a130f6e 0x5dc3d887b90a8e 0x2d0c21d40438086) (w 0x5de1ee88e517ea 0xf94014801f0229 0x1a865d184de86c3 0x10d2361c91d0f71)) (q (w 0x30425546db9146 0x5de4df83dd02ee 0x1b6e2278ae90db5 0x1ecc0bb87af12ae) (w 0x228e3d887bf0086 0x2a2a48ec9830955 0x1adc5cd48a39146 0x112431286690bca))) (q (q (w 0x1efc2ce855b137e 0x22bc4fc45e58bce 0xf4c5b246b78c4a 0x2af42dd4983878a) (w 0x1b0254bc41313f3 0x24fc22e84a915fa 0x28bc2e583cd152e 0x151c3e087b717ea)) (q (w 0x17963e085e51306 0x228c2f289570d6d 0x10c3e087b30f62 0xf7452e45e58f7e) (w 0x1b061ea84348d6f 0x1af44688ba31541 0x2b4456a86f90f56 0x10d421c83d50a4e)))) (q (q (q (w 0x16f45b148a38f6e 0x1adc550c5470b66 0x103c3df80430f82 0x103c45146b78bca) (w 0x103c35b89571542 0x10c3e087b30bca 0x2e4c38e45e58f7e 0x2aca35bc4c30956)) (q (w 0x2fd449f4aa1880e 0x3145a74aa3952e 0x103c44c84df1567 0x2bf601182109577) (w 0x15e4594c2250876 0x15045a7cbeb07ba 0x141084b638bca 0x1b6c3d846b78d6e))) (q (q (w 0x1efc3d788a30db7 0x15e459485709147 0x2c4431288ae9653 0x1b6c45184051612) (w 0x197236dc7bf0f5e 0x255c36d48a38c4a 0x10c3e087b316c6 0x104448e40438bca)) (q (w 0x1b0c3dd46db886a 0x1a2a021c5e50086 0x10e2157c2af0566 0xf4c1ae42b387fe) (w 0x22be23183cc8bcb 0xf5449f891d86ba 0x2f825b1c7b707c2 0x223c21d858b123a)))))) (q (q (q (q (q (w 0x2e2454b840716c6 0x158248ec7b70a86 0x24745454b69879e 0x14943de84470df2) (w 0x160a48ec0430f66 0x2c225c9c6b90dce 0x2c2248ec7c1123a 0x103c5c44b6196c2)) (q (w 0x7f42008b129737 0x18ac48486950d7e 0x149432c843f0886 0x2e6c3dd89550b7e) (w 0x1ed42ad8b610f62 0x18f43de86050f5a 0x7f63d98043123a 0x2a2a200c46b17c1))) (q (q (w 0x11a455141fd83fa 0x1ec2221c54316fe 0x14965848b9b14ce 0x1ec45b189fd111d) (w 0x2e245cd84070826 0x14963e0852512aa 0xbf617e847f1725 0x10e223fc3f70869)) (q (w 0x2f8449f862b8826 0x2476317861a8d7f 0xbf432c49fd88b6 0x179425242fd8cbe) (w 0x10ec1eb86be8bcb 0x3a408846bf97c2 0x13825b0c0cf1547 0x2a2a5bfc46b028e)))) (q (q (q (w 0x14963d980430a4a 0x18f44ab84431611 0x10c0fe85251516 0x101c21c41fd8f66) (w 0x149621485f88887 0xd8c4df861317d5 0x163c5884b898b0a 0x2fd43c24ba7879a)) (q (w 0x179423483590b72 0x2f9623484a88f0b 0x2b925e7c585179d 0x18c45da4ae58786) (w 0x2f625dac64b0ca2 0x18045888631044e 0x16141b186510bf2 0x2fa63dd86c317b3))) (q (q (w 0x24fc2c784130f09 0x17942348bf5176a 0x1eec5c486c297ef 0x231a5c4c7c117ee) (w 0x2ba43d84bf7817e 0xd745be8ad70892 0x2f3c5728bb50b1e 0x10c3e08b8917d2)) (q (w 0x89c3004ae983fa 0x24fc011857896fb 0x2394585843a9713 0x116c1ae4b0b87ba) (w 0x2c325f4c7b7079a 0x2fa25fcc3c307a6 0x10d23c2c785080e 0xf4c5fa843b1686))))) (q (q (q (q (w 0x284c2f284690f0a 0x1e520bbc1770f72 0x2e2421d45e58852 0x2a5c1e68b6308c6) (w 0xd743db85431542 0x18f41ac87b7145e 0xd7618082ea86b3 0x2e8c09a827315cd)) (q (w 0x10a40678b0d130a 0xb4c0c685ff0e7a 0x2f8404187ab0eb6 0x1edc21d843515aa) (w 0xf3c448849e8f0b 0x224656889b88f2b 0x15a4292c5251621 0x10e444886230c36))) (q (q (w 0x2d1c3ca87ab15aa 0x1be438e8785079e 0x1ebc2938ad115f6 0x1e161ac863d12ae) (w 0x2b5c2f2c5e5145d 0xd6431e87b70f0a 0x1e162c48a7086b3 0x1e560bb863d15dd)) (q (w 0x1d6c3d8838d15bd 0x20c1ff840f0f56 0x1be421d843515aa 0x344551489195a2) (w 0x2bfc1688b230eb6 0xfdc5ba86010b9a 0xd40c286bf1122 0x2b4437c8afb0e3a)))) (q (q (q (w 0x10ec2008b0c8d7f 0x2c442a283f715ea 0x1c7401a894d0d7e 0x1edc5688afb0df2) (w 0xd643ca83c50786 0x7f402187b302ee 0x28da021cae90c7a 0x15fc4ff4177884e)) (q (w 0x1ed429d8b130b52 0x1ef42df89550f5a 0x16145f541fd8f76 0x15842bd8b1086b3) (w 0x10ec21c83cf080a 0x15e42c486b68803 0x10ea2bfc3dd17d6 0xf8421e46b7879e))) (q (q (w 0x138c55d8b088d7f 0x1ecc02184e70f62 0x22462718aba8f2b 0x22443d8494d8086) (w 0x22463d9804309ce 0x15ec3e086250c85 0x1eec3618beb06b2 0x15fc3e049b98f5e)) (q (w 0x1ebc4dc86c306b2 0x2ee21acc7bb0f66 0xfc410f457f8a82 0x189410fc52b0c86) (w 0x13c427a85e70ab6 0x1ed43d687b30086 0x1e54448857f0f82 0x22443dd86c30f7e))))))) (q (q (q (q (q (q (w 0x255c5dc86c287e3 0x15041ac849507e2 0x1ecc3ca88910f76 0x177c32a43598f7e) (w 0x137c20787bb0a76 0x138c27c873d0262 0x1ecc02184e70f62 0xd642718b4a87e3)) (q (w 0x1ecc02184e70f62 0x19562358bba8aff 0xf842c38aa50aed 0x101422f893f079a) (w 0x1edc26f84dd0822 0x188c32b8b968f2b 0x15dc2c287c1043e 0x1ed421d8ab30046))) (q (q (w 0x1ea42f3855b0f5a 0x4e449f83e10276 0x13d44a68b090f2a 0x1cf41ac865509e2) (w 0x1ecc27387b109f2 0x284a10fc04309c6 0x1ec410f87b9129a 0x87e02187b309ce)) (q (w 0x2f623cacb9b1611 0x139c3d88795179e 0x1eea3cac0430f66 0x1ee433485df1576) (w 0x15fc10f89570f2a 0x1ecc27387b106b2 0x26fa10fc04309c6 0xd661ee84ab0182)))) (q (q (q (w 0x19422bfc2210aed 0x1ed62c68795868e 0x842448c3d51755 0xf5c21d494d8442) (w 0x1b6e1ee86da92af 0xe7c3d783cf1639 0x17c42bd86db0ae2 0x1ef44aa85bf0bea)) (q (w 0x2aec3dd85230a42 0x10c27387b109c6 0x2eea1cfc7b3043e 0x101449f83cd08c2) (w 0xf8437c86bd0822 0x1edc36d8b2915a2 0xe7c5c28abb0a82 0x1cf42718abb0a82))) (q (q (w 0x139c3d8821f09f2 0xe7e3df87b30086 0x2f842d381351731 0x2bfc2ff84010b7a) (w 0xfc429d85df0eb6 0xe7c3dd87b903fa 0x13d427884e31576 0x1cf456886f90f7e)) (q (w 0x10c27387b109f2 0x2b8a0fec7b3043e 0x4421cfcbe11402 0x7c01483cd01aa) (w 0x1044202893f07ae 0x6143db84390876 0x19541cf8afb0e3a 0x1ec427c873d03fa))))) (q (q (q (q (w 0x87c02184e309ce 0x113c24e40438f66 0x87e096818283fb 0x10c1cfc1c70a69) (w 0xf4c23484a487e3 0x169e29680428a47 0x10a2fac38502d1 0x281c58f46bd8a6a)) (q (w 0x16c446083648db7 0x1b6c58885f90826 0x1ea4264844f0f7e 0xfdc1eb87af0dda) (w 0x10e421d83ff07a6 0x129a1ebc0430eb2 0x24ac003802108e2 0xffc56444a787a6))) (q (q (w 0x37c22784c90942 0x2f1430284a70f5e 0x129e3ad87b10086 0x1b6e1e98bf51255) (w 0xc641d1837705c1 0xc3d38a510d4e 0x132426684510252 0x24ac1ff80130dda)) (q (w 0x37c3bb87ad086a 0x1f02001c75b0e3a 0x21e458884b7176a 0xf3c1ea83f71262) (w 0x1ebc06f86690006 0xf5c25387bf0db6 0x70c3d5875b0e3a 0x7240ac81610366)))) (q (q (q (w 0x1d643d886bd030a 0x169c271850709fe 0x28e2001c3f10086 0x25ec5f987c10af6) (w 0x1ef443c85b30f76 0x2b7439e87b109de 0x109c47286050a8e 0x2f1429680030a1e)) (q (w 0x2f1a0b0c0430f6e 0x2fca1ebc8e50c0a 0x15ec1eb87bb17ce 0x23940b085f9145e) (w 0x143c2138add0786 0x1edc5e2852d0006 0x2f2451c41618086 0x18145848b2d0f82))) (q (q (w 0xf0c56b843515ba 0x2f14296850f084e 0x1af422787a10f6e 0x1ebc39e87b109de) (w 0xf5e001804302c2 0x1eac1eb8baf165d 0x1ebc56b844f0f42 0x143c1e1842702c2)) (q (w 0x1ec427786bd0a5a 0x1cf43db8043178a 0x2c220b0c6050006 0x1d621ebc435081e) (w 0xfc602184fd125e 0x1d6454583d507ad 0x10c0b0852d09fa 0x1eec5c286c287af)))))) (q (q (q (q (q (w 0xf4c21a8451881e 0x129e02184fd0eb2 0x2e822d3cb190f55 0x2dd2353c6050f6e) (w 0x18942078435133e 0x182c24b86428d7b 0x15ec2ef853b0ac2 0x1eec5c28a7f0f72)) (q (w 0x1a9c3e086250d7a 0x1d641eb84a70f5e 0x58429684e309fa 0x14b20b0c7b70086) (w 0xf0c0018bc50a1e 0x10c0b087bf0d52 0x10c29683f107af 0xf5c5cd8a8a87e3))) (q (q (w 0x125e58481610f7e 0x1edc2c78bb5174d 0x37c49844a78786 0x6f438e875b096e) (w 0xa742d387af039e 0x10d41e783f70c02 0x129c3e08451030a 0x1aa400183f1092e)) (q (w 0x14d40b087bf07ae 0x1292001c043178a 0x586232804387a6 0x14d21ebc48d0799) (w 0xec432843f18766 0x125e22784c888a3 0x1e9a2b0c66f0005 0x1ec41c687a916b2)))) (q (q (q (w 0x1eac29a81c90e7a 0x15843d980030ce2 0x1aa41e284a68b4f 0x1ef43e085a70f7e) (w 0x1ecc001866d0cd6 0xec432745618ac2 0x1a9e1a186508b4f 0x19b43de84a7173d)) (q (w 0x14b427d84fd079a 0x2bdc33787b30f6e 0x1b2001c0030ac2 0x150c44d44a78856) (w 0x18ec0fb85d68ac3 0x9c06081de8d53 0x1b0e1ef84aa8d7b 0xbe237cc4e711cd))) (q (q (w 0x86c12d84210902 0x1dea12dc15702aa 0x187c3ec42f9825a 0x120627c88e68843) (w 0x119c256843309c1 0x1d6619b87da895b 0x16ea3bbc4e90a51 0x135c21e47a18a86)) (q (w 0xbe226bca3307be 0x189421042f9825e 0xad41d244218c46 0x1eae20787ca8f53) (w 0x1a223dbc5e10cd1 0xe8a344c123024e 0x19723dcc33306ee 0x1eee1bb83a305f6))))) (q (q (q (q (w 0x1ef614f82a30d05 0x141628385050799 0x13a45ad45078a5a 0xa7c15181e88f83) (w 0x24c6203888691cf 0x29d453b82310ca1 0x3c006877a9373 0xa444a649ff8fa2)) (q (w 0x244ff42918046 0x27fe1cb875c929b 0x1362509c2a715d9 0x2532519c4df018a) (w 0x1774334494d8fa2 0x29c633e866894a3 0x2a2e1c383851299 0x2de0b780b702e5))) (q (q (w 0x1dea109c2250425 0x2cd2551c08100f6 0x2f42552cb7b0a86 0x1872559c77b1182) (w 0x2a7255dc2e50c62 0x19bc2934a9d8cde 0x5b4137806c95a3 0x4844b24ad582d6)) (q (w 0x2f450d877a95bf 0xcec1a0894c95c7 0x2ba61ea83cc95cf 0x12a2577c6650745) (w 0x2bee2338af7817a 0x1ce257fc90b1176 0x24421c4b098346 0x2c6605e878e9627)))) (q (q (q (w 0x10de1ef8081086d 0x2bdc58ec4e11175 0x2c7e48588bb08ce 0x10dc58f8abf0f1d) (w 0x20421d44379216 0x2bec3c74abf87be 0x10dc208890b157e 0x199c2004b1f9176)) (q (w 0xf3452d89450803 0x25044e98545080a 0x10ec1e98b1f07ba 0x251c45d890b086e) (w 0x2c7c21984a4963f 0x242c55f878f08ce 0x2c7e45d84370822 0xff2591c5390b55))) (q (q (w 0x2afc3c74b298af6 0x296c4a28a72965b 0x15143c783cd15f6 0xf741ef83d31282) (w 0x10141ff890b128e 0x2c7c3b888bb0822 0x2bee21b89d313da 0x1dcc2328a5b15e9)) (q (w 0x2c7e3ba84c3168a 0x10444858a291659 0x10de57d84371176 0x1382514c4a51215) (w 0x22ec3c784a9017a 0x2bee4858a2907be 0x2c72596cbad0c95 0x2c7a57dcafb1436)))))))) (q (q (q (q (q (q (q (w 0x10042ad87711486 0x13543d2848d128a 0x276c219855b0a8a 0xf4c20283cd11de) (w 0x2bec208878f128e 0x242c51483df1176 0x2bdc26e44018ed2 0x2bec208878f0802)) (q (w 0x242c51483df1176 0x13565e58a388803 0x29fa57dc9910c15 0x102450d84df153e) (w 0xf7c1e9878f079a 0x119c4a38667079e 0x1004232894508b2 0x2bea58ec90b1176))) (q (q (w 0x251c21a8405174e 0x11642248b1d1176 0x100423289450ee6 0x10d258ec90b1176) (w 0x2c0a58fc8bb080a 0x10dc37a84470cca 0x1e3a21bc5bf0ed2 0x2ca400d84350822)) (q (w 0x2c7c1e684ab086e 0x27b422c8467128e 0x242c45d8b1d0ee2 0xf4c26a44378802) (w 0x251458e8afb086e 0x112423284590ee6 0x22ec48589470802 0x2a5c3c744018ab6)))) (q (q (q (w 0x151c52e890b07be 0x22ec485846708ca 0x1d7c2de8986886f 0x1e3c02a81490b72) (w 0x2b3c33284a9017a 0x1ce44e984e109c6 0x242c25283d31746 0x10dc4a388bb1132)) (q (w 0x12aa200c55b0802 0x15e426ac4a50d7a 0x10043b683dd0a82 0x22ec20889d31216) (w 0x1db41ee88bb10e2 0x242c472890b0802 0x15e2200c4010eda 0x26fc48549b19362))) (q (q (w 0x187c1ba8a4693db 0x1e3c0a380c30fca 0x138c5d18a1b0e96 0x199420288f109b2) (w 0xf7c2008517128e 0x22ec4858a2907a6 0x52454987e4959f 0x1d2c05e82d70f1e)) (q (w 0x1404254861f0236 0x274c44c86271432 0x2b3c1e688bb07be 0x251c4858a2907a6) (w 0x1e3a549c4010a2e 0x1e9425480bf1266 0xf34549854514b2 0x27b445d8947159e))))) (q (q (q (q (w 0x242c51483d307be 0x145c4b788449527 0x268a4b7c9df0802 0xe344f4814f040e) (w 0x277c4a0896f0726 0x1404254874b01b6 0x27b454984010a2e 0xf7c3c788ef13b6)) (q (w 0x25be48588bb1452 0x13722d5c23b0b55 0x1e3c45d896f15fe 0x25be4858a2907be) (w 0x272627185011391 0x2a4c5968a1b09b5 0x25bc4a388bb0822 0x25141e78667153e))) (q (q (w 0x28a44f689411526 0x22ec33289c893b7 0x24cc31284010a2e 0x27cc3f289db108e) (w 0x211445d896f0822 0x100620085171526 0x138425480551631 0x22ec20089d30b76)) (q (w 0x151c4858a2907be 0x1e3a02ac9ed1526 0x13841ef8a1b15fe 0xf4c02a83cd080a) (w 0x242c45d89471452 0x1006333828480ab 0x2fd421c88b70f1d 0x242c45d805508ce)))) (q (q (q (w 0x24ce1948966916f 0x22dc2088bf50f1d 0x242c45d805508ce 0x22443f89e8916f) (w 0x10d421c878f079e 0x25042338667159a 0x15445b84d111ca 0x25144ef890b1176)) (q (w 0x23944a08465086e 0x22ec02a88b709a2 0xca41d140559216 0xc6221bc36b0cca) (w 0x3d4470478f8652 0x22ee05f81e2916f 0x242e3108b8b0c35 0x18824a0c9a3029d))) (q (q (w 0xc14310494588ca 0x18824a3c4650c36 0x251e232894705d6 0x2ef24b7c1ff0639) (w 0xe5c02a49a383ee 0x3d4079878c9393 0x15e4112821093a7 0xf7425545718ae2)) (q (w 0x20ca4efc8b513b7 0x14e41ff84130b56 0x274c0c08571087a 0xe543f189df01ea) (w 0x22d402a866707ba 0x12aa4e9c9c90f62 0x2a24efc43b0302 0x180438285990462)))))) (q (q (q (q (q (w 0xf34477878c93d3 0x2a4214804d1372 0x1c1421c85ff014e 0xa7415482a7106a) (w 0xf7c0a788b91496 0x4bc0c149b987a6 0x23a43c680d913db 0x44c24480bb0622)) (q (w 0x193c39380ef16ba 0x53c3e5831f0652 0x22d44ef83df0722 0x4bc3c64a2980aa) (w 0x3bc5ae8183018a 0x1c1439387490106 0x2a4e0d681ab034a 0xaa415389e91069))) (q (q (w 0x26e445c8a4b053a 0x20e245cc3d3029e 0x2a4c45c832b1452 0x1f2c0a789df07be) (w 0x22d447d80550722 0x274c4e487b11056 0x23ee1c880549173 0x44a441c1a11105)) (q (w 0x1c420049b9819e 0x1540418707054e 0x144c3d988fb029e 0x2112200c9c91172) (w 0x14e4224846913c2 0x20fc1ee8571150a 0x27243d98401040e 0x144c1ca87e50f9a)))) (q (q (q (w 0x15407980071172 0x28f40c14401916a 0x15445a80f30802 0x286c1ef88e08803) (w 0x122c08949d38876 0x1544e9818293bf 0x22e4289840111d2 0x26ec4fd49d3916a)) (q (w 0x36c4e487b307ba 0x274c07787290652 0x1f3447d814f116a 0x27a645c851300aa) (w 0x81c41f8b230ae1 0x104c420823b0636 0xca44f4843d07fe 0x3d407788e10e52))) (q (q (w 0x100447489d301b6 0x53c1ca87cd0fca 0x22e428987b311f6 0x272402a8667116a) (w 0x22e60a189a08803 0x2102474c08b12bd 0x1ecc566840f12c6 0x1d2c1b5811b1392)) (q (w 0x22e40a287e50262 0xe920a2c0550802 0x104447048b98cca 0x60c21c80ed01d2) (w 0x1d2a4b1c40100aa 0x1c1c47588831372 0x258c041808b0302 0xe8418f83290e52))))) (q (q (q (q (w 0x5143e680550cca 0x10ec4b18a7491d7 0x180404180a90462 0xaa415388430e0e) (w 0x1ecc02a88eb053a 0xe543f281451392 0x2fbc2d9414580aa 0xe443fd48eb8b76)) (q (w 0x1c6a0a2c055028a 0x15e24b1c72501e6 0x259c00849a187ba 0x22c04180871402) (w 0x60402a49d380aa 0x45c1e9803893d3 0x6b44e9831f0956 0x7ac0418011028a))) (q (q (w 0x154043808b11da 0x27ee1c8814e91db 0x1c6c4f4805511da 0x23b602a808b010e) (w 0x2bb2500c901074d 0x6b40a782a70cca 0x12b431687031222 0x4fc1c88395029e)) (q (w 0x51428a840111da 0x23b64f480550106 0x1f240a789c512ed 0x12b41c8862d0e06) (w 0x51428a8401027e 0x3ec4f480550106 0xca44e944ad91da 0x21c1c8877b029e)))) (q (q (q (w 0x440d480550116 0x20c04588ed095a 0x12b60a28055010e 0x2d74089845901b1) (w 0x18b618f83290e36 0x7bc31681a513ad 0x135c3bd877f0dc2 0x50c0988395028a)) (q (w 0xe440a784010306 0x36226bc055095a 0x44c32784910622 0xe4418f8901138a) (w 0x1f2420081830262 0x18b602a81450a2a 0x275a476c3cf0acd 0x24443a381a50c5a))) (q (q (w 0xe54098814f09ae 0x100402a81830722 0x135e25681450a2a 0x10e2316c4ad132d) (w 0x18b446a49778822 0x51428a840112ee 0x2502316c4d7095a 0x1b343bd82070722)) (q (w 0x25dc0ef81e50af2 0x10dc5d186e09283 0x53c3bf84dd0356 0x128c1c8839502fe) (w 0x258c06d894107a6 0x25dc3bd851501de 0x3d44bb893f01ea 0x50c48784e0886f))))))) (q (q (q (q (q (q (w 0x1e4421b41438822 0xf3207ac0f50286 0x3d4316414387b2 0x10044e4805509ae) (w 0x26ba07ac4ad028a 0x24443e487250356 0xe5407980e9029e 0x3d409f81830722)) (q (w 0x14542008055095a 0xf742b840f5828a 0xf660dc814e828b 0x21cc15481b90ff5) (w 0x27243d980f500aa 0x10061d2814e8373 0x1bf221bc8c9029d 0x16f42dc44ad8556))) (q (q (w 0x5ec02a44d787fe 0xaa455b462d81ea 0x1c1c28987048f23 0x1ca4289872690e7) (w 0x1ecc28987b0921f 0x15545f5884a8f67 0x144c3e5493f8aa6 0x27243d949418f9a)) (q (w 0xe441b6814e8f67 0x258e02a839513ee 0xca443981b5121d 0x19941d283a3054e) (w 0x53c3d980f5030a 0x25044b180550722 0x21ce10385648f67 0x23da487c53b0ac5)))) (q (q (q (w 0x23de25484591422 0x25dc47b84050871 0x18b436184a908ce 0xfdc255462d8f66) (w 0x23de11d83508f67 0x250601180250af1 0x18b24b1c43311d5 0x18b607a805502fa)) (q (w 0x23d631689c911e9 0x1c0a4d7c39500a9 0xf6615582a907b2 0x272631689cf0871) (w 0x53c07a81851171 0x1c943c887c89173 0x22e41b58747035e 0x26bc48888fb029e))) (q (q (w 0x154332851507b2 0x23d431680f5030a 0x19943c887cc87b3 0xf6447a80f5030a) (w 0xdac3a581af0e52 0x27ec1ec80f500aa 0xb7424c48b980aa 0x19941c884008933)) (q (w 0x6e407a818500aa 0x11ba0dcc8b907b2 0xe5448843d9890e 0x6e631680550372) (w 0x18b441285151085 0x81c41f41b98372 0xa9c4fa89c48803 0x61433283a50746))))) (q (q (q (q (w 0xe440a788f501ea 0xdb431680550f92 0xe544888391029e 0x10ea45cc62d00aa) (w 0x296a47dcb1107ee 0x199c47d83cd1646 0x6e421c840507fe 0x20f44e488410476)) (q (w 0x22d407a817902fa 0x244447a88b90a2a 0x6e63168055072a 0x5f44e488f71081) (w 0x211416e88f501ea 0x18b41ca89110372 0x15445c85150f9a 0x1ca4070878e916b))) (q (q (w 0x22d41b5874b035e 0x1f340dc884505ba 0x53c48888b90a2a 0x3d402a8391072a) (w 0x16142b940558c5a 0x6e616b835081eb 0x18b616c836f06a1 0x53c3828933149d)) (q (w 0x6140de81bb036e 0x22d629a80548f1f 0x146446c80550f1e 0x22e615383a48f1f) (w 0x1e3e28c878f0f95 0xe8247ac3f707c9 0xe5c46c48f78656 0x17e23c7c78f149a)))) (q (q (q (w 0x10a42dd49118b1e 0x1bbc3fc49338b6a 0x100620087cc935f 0x1fec3b081970dfd) (w 0x1dc408e8752938b 0x17342da49c98fde 0x1f2c58a873e939f 0x15e40ff88d9062e)) (q (w 0xb5c20981e307c2 0xe541af817107fe 0x27f43d2845f0916 0xc7c2248a43079a) (w 0x9c42dd8933139e 0x231c12185b504e6 0x297c32782ff113e 0x186c063864b0aaa))) (q (q (w 0x2cdc53d49d38c3a 0x27a633883a693af 0xd2408380ab0db5 0xe541c9838d0f66) (w 0x274c1e289d707f6 0x24cc2da827304da 0x227c4638243139e 0x155452f864f05fe)) (q (w 0x187430d80c70c96 0x3400486ce8db7 0x243bf47b390ae 0x274e00787e9001a) (w 0x11c24ebc44f0c1d 0x1b2a4fac4d3090e 0x3c3b58009001a 0x3c46f49f78ed6)))))) (q (q (q (q (w 0x27ee3ff8009001a 0x230a4fec4ef0cb1 0x182a514c61d14b2 0x2dbc2da4a4b889e) (w 0x2a4e2a18578949b 0x11b254fc5430ae5 0xc40884acf890e 0x2bfe29c857895f7)) (q (w 0x2c92581c447155d 0xf142874b158c46 0x14e42d44b198786 0x12a456380f6963b) (w 0x2c8e2be8562963f 0x2c9615f82bd13ed 0x273a594c5cd0b71 0x10745434b2f847e))) (q (q (w 0x17c412c821b05ee 0x19b42f9865b0cb2 0x105409c84de8be3 0x2cd63d2852c950f) (w 0x2d0e2f182a91475 0x164e2c9894f0ae5 0x72c5a2c0350221 0x2d2e0e88534968f)) (q (w 0x2f4a5adc5850bf5 0x2d7625a851f00aa 0x19325b1c44f0c21 0x4ec26e43438686) (w 0x147c02a86f896df 0x2e2627387668df3 0xcdc5cbc66b0c8d 0xbac00588ea9733)))) (q (q (q (w 0x233c4fb8b9b8416 0x150c30d86210c62 0x18c411189f6973f 0x150c54b4bab8a86) (w 0x2eac30e80c70d96 0x22ba5d5c3e10a86 0x9145bd86cb080e 0xf843b58bab04ce)) (q (w 0x118c365424587aa 0x16ec4998413079a 0xf842a1876b048a 0x16342b9424587aa) (w 0x173c5cf89f70b1b 0xf34499840716f6 0x91430d862f0c62 0xf541f085430ed6))) (w 0x48b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,11677712430),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(33,14430126281),(42,1835103),(91,8117414157133615882380),(122,1121528813870399654),(161,8523422700980582056135),(162,1040455773166354566),(166,981886983952629915),(167,12885680192),(176,133605361377481),(179,121508719665298),(187,1026942225236975816),(220,98410317701162),(239,91819019944070),(240,94018043199622),(241,98416089710726),(242,124804368777350),(244,14905419600110310195234),(245,92918531571846),(246,95117554827398),(247,99515601338502),(254,4243174525351855054870),(260,10847144907794660253702),(264,95668787273862),(265,128108541042822),(271,5903674262249538740366),(273,136904701657257),(286,10994736874783114616842),(290,75264598447103408348577822),(294,837765199746654346),(295,1053944578930204810),(296,1053944579064422538),(301,9135411188751258165245873797788206449078548275226),(328,11879637135),(343,123616834470152191827386402),(345,1163339),(367,282280554095039643588122443794),(368,11289920815357093109778),(373,102266662445202),(374,133053390684339),(375,1089973376486105234),(380,716158662817660982),(382,21270082103994065810871279140353933378),(417,1121530463204679849),(428,15503909011),(429,851278747542053002),(430,103916332540050),(432,69521130735134064464044180),(433,136905574195431),(463,15100780689),(464,35738087784496),(480,14794739153262386675778),(488,1468229558448218118),(491,1103507267864068296),(492,1089992620221554834),(504,15101075633),(512,1035951066040360999),(513,1486246156249423882),(528,945853786403807286),(539,7084126237287533445152),(545,15772262542),(552,136904768495777),(553,12470404365078758055954),(554,2312442308819152052944432278290450),(555,12470512453668838203410),(575,15638020297),(576,3579091737047499800605),(583,963865988372881454),(585,53332421525578),(587,4243174525901812195402),(588,36574249222369283047620663),(595,914325292021031050),(598,6862837375892594237487),(618,118210788909194),(619,129204025663563),(642,1026944424931295389),(643,125359426699421),(645,1044962122310992040),(646,4169401061505165950993),(657,133605092827283),(658,132506856521931),(670,194620672491619),(671,194621209395299),(672,16242262243),(674,15705358563),(675,16242229475),(676,136355885326525),(678,13282196226605859799080),(688,614091710584585833374241325254),(696,1040455772025503878),(703,1044962120431968425),(704,13282160193960348811304),(705,13724918087124272185396),(710,1121523315976249510),(713,1085494518957547689),(715,1080992019110232232),(716,1117020816129196200),(717,1117024664621220008),(723,136905573802145),(725,4058765635257266298927),(737,2292182186367447838471540521107490),(738,4722888961456496672811),(740,13429734148749316948012),(745,131957302051020),(746,1067481769849888940),(747,131957301805228),(754,74962293200719308780036296),(760,157909795828088391869641032558293968953378),(762,58337349238422802915295372),(771,1121523866068074670),(787,134705946779861),(789,15771746443),(790,32439284441130),(795,136355885498580),(796,134706416484532),(797,136355885252788),(810,1094495670428213395),(831,14351864145614343323654),(832,544999333096251417),(833,14315123789751604543522),(834,2312442300355490579888528234397714),(835,11326598117525976858630),(836,123615100291544634567647238),(837,15089887040847405711394),(838,14499591230488700059682),(839,14647165183078376472610),(840,14794739135668052885538),(841,1085496717980950733),(842,3187043),(843,120960977158283),(844,3186983),(846,2150183021712667094620374800023562),(847,3350827),(848,8412701696994047139994),(850,3186995),(851,136904768495785),(852,9150688574425945243852),(853,11548112178695171801122),(855,80273610948675),(856,2028448957264014187361744988487686),(857,3187015),(858,3579091736498885025817),(859,1163335),(860,14942313105852063088706),(861,15052993570294320398402),(862,116009685147786),(863,127007150162055),(864,15503802569),(865,14429634695),(867,3187027),(868,3318099),(869,711649014735487006),(870,1035908187906162790),(871,1089951383434608754),(872,1080944184179867760),(875,68915893012521213693763723),(877,1121530463943221474),(880,702641815480746012),(881,1116972981198831736),(885,1053922586415644778),(886,414381198463688735),(887,53332421574688),(891,396364600662482975),(892,436899197540114464),(909,684627416971264024),(925,517964540790104090),(940,1116928445541433369),(955,38689205319406831364472861),(956,94012271190066),(957,80273610948662),(959,837749804301860922),(961,16616688732438838669006218255830958086),(962,1085497268072095913),(964,963869287847886934),(966,981864992377716826),(967,119861129502807),(968,38689795484593007452487705),(970,136904768299161),(972,614091105752709602338929541212),(974,74962293200719308780044488),(976,1094503917571096746),(978,133605831188693),(980,4722875425365692776465),(981,129206240100406),(985,8929034874177625145458),(986,136904701190297),(987,70375925596207),(988,576527277119414304),(989,576511334200811552),(990,117269494144196338226946082),(992,3579091738698311016477),(1080,133605361377478),(1081,4058752127206894788655),(1082,864786795631353905),(1083,14430126151),(1084,131956831797359),(1085,4058499894839557218321),(1086,4722659247634904252433),(1087,4058747620858488348719),(1088,9150621011629736509529),(1089,4722659249284238778385),(1090,6420237140058287759494),(1091,13557424273),(1092,4722875425365424341009),(1093,4722911482203211309111),(1094,8264979067335235330075),(1095,1094503917638443206),(1096,136904701657289),(1097,4722803380417380745247),(1098,8486484160886587252763),(1099,544971292731129894),(1100,129207382008018),(1101,74962256293719262832951494),(1102,13288792199),(1103,8412526043962317013138),(1104,1026937276897755275),(1105,576527280475177020),(1106,4058747597217511890986),(1107,4722875425365424463904),(1108,8855419025868775497821),(1109,8855139778499468304443),(1110,8670739917045080899614),(1112,118210788794503),(1113,131956831281259),(1114,1310815),(1115,67707778714526292569571424),(1116,4722659249833927507985),(1117,98416425255046),(1118,4058765613815044628494),(1119,1008885485730537503),(1120,1094477525801844870),(1121,136355885252793),(1122,4464621033075656671270),(1123,102266997989522),(1124,576496490391207968),(1125,436884901942722591),(1126,725165861937872960),(1127,8966176068551625236614),(1128,12952387614),(1129,5940563246797531381790),(1130,963850593868234838),(1131,4722803382616404000799),(1132,119861130018911),(1133,111606940524626),(1134,707150362641645626),(1135,864771402066083904),(1136,1008886590141939808),(1137,544971292999614496),(1138,15503909066),(1139,122105197422654854925770786),(1140,15503450247),(1141,8670987639222433071242),(1142,896276805899272230),(1143,118211795427475),(1144,120410617782426),(1145,136905439903956),(1146,1049465171377447046),(1147,544971292999606320),(1148,4058752127208773836847),(1149,1085496166748594318),(1150,98410317701146),(1151,517946396431925270),(1152,1117010368217661497),(1153,1117015867252219958),(1154,9187347831406638301320),(1155,1117015865775882297),(1156,14315123807345938333762),(1157,1094498968359354514),(1158,16309330098),(1159,4243246591743059877926),(1160,136905372827849),(1161,864778549428609088),(1162,15101173963),(1163,1094504467595583658),(1164,74959267578856266007511130),(1165,16644571265),(1166,1121529913046376658),(1167,9187528005075795230806),(1168,16644833409),(1169,136355549806721),(1170,136354475286582),(1171,7932928698149116207240),(1172,131951596937240),(1173,891808394335355014),(1174,125908443971679),(1175,121510733471945),(1176,129206375014545),(1177,129207784546474),(1178,1080992564033478686),(1179,8929061886975671803965),(1180,783712101432008750),(1181,1117012564959494239),(1182,1117010365936238687),(1183,15369691238),(1184,127008760782983),(1185,8929278060856559296542),(1186,1094498968963571890),(1187,8966135553749580988562),(1188,16309330130),(1189,1058470171004756141),(1190,98967590600758),(1191,16174620839),(1192,131957099716711),(1193,16711983288),(1194,131957100232815),(1195,13490045063),(1196,1053965469784858720),(1197,53332421459994),(1198,576527280475144248),(1199,15503310983),(1200,35737886261277),(1201,71032730726999372837544074),(1202,481917598876016666),(1203,3505174138770073845777),(1204,33249260316405307319509009),(1205,517946946456313882),(1206,517946396431867933),(1207,91812912316438),(1208,508967238213845034),(1209,132506721845357),(1210,7084382987553988771984),(1211,14698004619),(1212,576522881891795004),(1213,4722911481654059819100),(1214,522480785270726711),(1215,905332389169143944),(1216,38689795687284131097862161),(1217,133055538454729),(1218,130307833036972),(1219,576520132105822237),(1220,4169459582458442948622),(1221,2028404384168011861222355525255174),(1222,1049409090042626104),(1223,837748149664858128),(1224,1116979576859156510),(1225,9150639008432972570679),(1226,292764214496567321),(1227,10134601863),(1228,134698765221948),(1229,66528171671602),(1230,517946946456313898),(1231,130300718776412),(1232,127008761372838),(1233,505134246415729269340753707144),(1234,94012271190042),(1235,725149913113395248),(1236,725149913113395256),(1237,1008927826727501980),(1238,75264524642056081158668320),(1239,8043645160598039691296),(1240,8523413684425008275478),(1241,797207507151290400),(1242,1116976274834137143),(1243,9150422825756194070571),(1244,6789122481387425939603),(1245,463901551636111382),(1246,4722911482202070376473),(1247,15503909074),(1248,517946396431958042),(1249,4058747597217444741134),(1250,8265006123021417054241),(1251,129207784136843),(1252,8855274911783164182555),(1253,129207314727054),(1254,129207784038539),(1255,1085496717980573866),(1256,4722911454162376327200),(1257,8412553066109837049914),(1258,4722659249284775673885),(1259,522480784801194034),(1260,517946396499173414),(1261,15503909014),(1262,7084261359569871495198),(1263,7859263336087452590230),(1264,517967838720778295),(1265,4058747597217511890958),(1266,252231819058208793),(1267,517946396499173398),(1268,35737886392352),(1269,990912328639144083),(1270,5903674262249538699403),(1271,463924644064837670),(1272,58336906516558436010918024),(1273,986403780672577675),(1274,1089992620019769490),(1275,810742502202261534),(1276,129207784521867),(1277,864790096045736000),(1278,576524531226337309),(1279,11744493598),(1280,614082944101024231350946103328),(1281,129207314825370),(1282,4169392038360845123601),(1283,1080959577744744497),(1284,1080943079768596527),(1285,15100797071),(1286,9150449786876590481433),(1287,15503794318),(1288,14430052502),(1289,4722659249284171694097),(1290,132505983885488),(1291,1026944424528674966),(1292,1094495120404332698),(1293,1269899),(1294,1026944424931451080),(1295,864776894657568827),(1296,13557424287),(1297,14430060745),(1298,120410952876179),(1299,1026941125792456904),(1300,1117026313418776754),(1301,968391031161798803),(1302,8412710713540157800652),(1303,9150670557827942875336),(1304,522480784196984887),(1305,120960977551507),(1306,986406529518493846),(1307,1026942225236984008),(1308,1121529363693338836),(1309,38690090848701209583083568),(1310,118207903088787),(1311,864792845294567576),(1312,125359426855112),(1313,9187577558973267345608),(1314,59380003995708),(1315,134698765090876),(1316,463901001544753174),(1317,522480785270988887),(1318,8707921642169614360626),(1319,981902376712265752),(1320,70376328249391),(1321,576520132038713373),(1322,891800697821118603),(1323,133605361377430),(1324,133605831123122),(1325,1094498968963555482),(1326,15772377286),(1327,16712106153),(1328,35738087735338),(1329,35738087735322),(1330,7382769758),(1331,7382769755),(1332,1099011915513651410),(1333,270248416054075421),(1334,544971293066723360),(1335,62129789714497),(1336,60479649857601),(1337,62129588420682),(1338,109412682498185),(1339,109413823348873),(1340,136905372786864),(1341,9003105606939157643476),(1342,72842503543248215207051289),(1343,1085496168627863773),(1344,436896997308620825),(1345,5756068777307792465944),(1346,127008023134358),(1347,1058466873409249419),(1348,4464548966684452077638),(1349,869298643206905910),(1350,13288857745),(1351,134698765221980),(1352,3579091736498079719449),(1353,1094503917571063974),(1354,7584202846),(1355,15772434571),(1356,38689205319406831901343773),(1357,1085494518957285542),(1358,436900847009071136),(1359,1094503917638443174),(1360,132506923581645),(1361,80274080784438),(1362,8966198612941531087050),(1363,15503999111),(1364,409860555399315487),(1365,55616491349509745386070151),(1366,4464621033075656900678),(1367,4722803383716654219296),(1368,136905372827879),(1369,73450582456301171074187318),(1370,4722884448509946716189),(1371,4722659247085215547417),(1372,4722803367771587936281),(1373,1121529913046163637),(1374,13557391499),(1375,14429593735),(1376,3468402267055859392541),(1377,129758144315531),(1378,50031738896413),(1379,14430126215),(1380,1654855),(1381,409863304178450463),(1382,1654919),(1383,995415378779332754),(1384,436900847076180000),(1385,16174678125),(1386,544755278406032920444406988938),(1387,126458200146120),(1388,3468402267056396263455),(1389,7382745153),(1390,15906644173),(1391,481935191867514909),(1392,5903647234054167822471),(1393,85222285688886),(1394,129208053055693),(1395,869296444452053046),(1396,1040456872476901575),(1397,127008760971399),(1398,576496490391142432),(1399,427877702755090464),(1400,8671005667916473073864),(1401,409860555399381023),(1402,9150679560628882538706),(1403,118211594117267),(1404,544999334170386520),(1405,7416311777694326096007),(1406,95668787273871),(1407,127006881923171),(1408,391843957598208031),(1409,38689795628729638957875217),(1410,436899747497394202),(1411,1035948325181432008),(1412,5829873742162616893457),(1413,1053969321029198028),(1414,128657491853510),(1415,3468402267056396263453),(1416,132506856521932),(1417,7453268318984904720518),(1418,133602609111123),(1419,123616354697178089397747746),(1420,121510666248348),(1421,576496489652813853),(1422,1022377595801264170),(1423,968389379210018962),(1424,8892393563413170028576),(1425,4464621033075656900646),(1426,8892141388779454971934),(1427,9187564044875917459677),(1428,1085496716369961130),(1429,576524530152382493),(1430,1121529363693338845),(1431,1085496717980590253),(1432,4243016880121228550169),(1433,1080993118353596618),(1434,133605831221461),(1435,1080993118353580236),(1436,14430027799),(1437,134705409056850),(1438,2271899778577775247328590166507564),(1439,2271899778577775247328590166507581),(1440,423388398255071261),(1441,38690090848700109735600175),(1442,7416311777694326096017),(1443,7416460396482029322385),(1444,1103507267192979656),(1445,15101075601),(1446,833236304170188832),(1447,127008761372846),(1448,36574175435380891769315345),(1449,576524531562012732),(1450,14429634643),(1451,16711614581),(1452,517963988886544413),(1453,1121528814205984944),(1454,436899747228819481),(1455,124802287943730),(1456,5903674262249740066952),(1457,517967839324987442),(1458,1089990971021230278),(1459,1089998118048161993),(1460,896276805966422114),(1461,14610325769466728251436),(1462,1085494518957547718),(1463,990912328639144093),(1464,13060817284972170494002),(1465,127008023060630),(1466,132506990485703),(1467,132506721984657),(1468,74962366992199753001500882),(1469,1094504467595583690),(1470,132506721919145),(1471,1094495119531794579),(1472,576524530152382523),(1473,4722803367771655045151),(1474,132506856513737),(1475,1058466873409495179),(1476,981871586695684126),(1477,134702658117778),(1478,127008761258150),(1479,833236304170287136),(1480,127008022642823),(1481,2434178864865468816033824912195636),(1482,8929215044004330766538),(1483,66528238829624),(1484,544999332492353561),(1485,4766938253468054525915433228640423),(1486,72541969292404120854396960),(1488,1121529364297318601),(1489,1026942225773822109),(1490,118210788843655),(1491,9187564044875716001996),(1492,9187564044325960188108),(1495,9187568552323835527389),(1496,132506923630797),(1497,1121529362350801076),(1499,136904768495769),(1500,1121528813870399662),(1503,134706416484541),(1504,6789163015433339715729),(1505,7084346957107501006992),(1510,136903493353653),(1511,9187573055923731357870),(1514,75264524642056081158660128),(1515,436899196600541215),(1517,1121523859154894940),(1518,121504625688636),(1519,53199119357155448965939336),(1520,783706609243250734),(1521,262473514573386303199385239562),(1522,133605092409491),(1525,127558852821207),(1526,4243174525351855054918),(1528,1085496716437094571),(1530,1761415),(1531,102266997989527),(1532,128657491943625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9c0b889fd0e71 0x1b2a2e7c46b018a 0xc3c2e748af952e 0x2ec53d86230c76) (w 0x10c457a88af08d6 0x2dec33985bd085a 0xf2455084070ee2 0x173e3ba85430ed6)) (q (w 0x23642968a890ed1 0x1e943b2844908be 0x2e6c2b948af8a86 0x99c46789f70b12) (w 0x150c5bd85bb154a 0x27f65628738919f 0x9341ad826502e2 0x17f2544c75f05ae))) (q (q (w 0x2cbc59289f70b12 0x16d22fec5b11512 0x1da427385fd133e 0x17f6209866b0a5a) (w 0x9cc13881710e71 0x267e2de85d714a6 0x7c411f859b0a15 0x1d842618b989513)) (q (w 0x2cd41c787170ed2 0x15cc1178231022a 0x2a244fb824d0416 0x1d7c2fe899f122e) (w 0x1b2c46088bb0186 0x1d9c33588cf0826 0x226431186330922 0x1e9452c88af0c36)))) (q (q (q (w 0x9143ba85cf079a 0x1dac1ee83e107aa 0x1b2a122c3cf0a86 0xbaa248c46b082a) (w 0x14b402a45cf818e 0x22be2c383cc8bfb 0xf0c55248cf8b96 0x15c24cfc8cf0b36)) (q (w 0x9142a180050492 0x31c10786ca9513 0x2aec30d861d049a 0x83c1264abb8c62) (w 0x187406382e50d96 0x18cc4cf4b258c36 0x16c44fb8abb164a 0x15e4112876b04ce))) (q (q (w 0x2a24122888f0a86 0xe344458760933f 0x188c447857b049a 0x2c943ae87750cd6) (w 0x15e454481f71576 0x5b2445c543048a 0x138c273873911a6 0x1c5c26784c90242)) (q (w 0x1d9c3b288d9137a 0x1b2c2488469018a 0x222c13b820f115a 0x2bd4224866b0eba) (w 0x188c319830f0622 0x7dc55d8b250eea 0x9142a185790ed6 0x267c5bd83ff1512))))) (q (q (q (q (w 0x222e00385708923 0x27dc11f848908da 0x15e444782250922 0x102c26a8543048a) (w 0x296431d858b079a 0x2a243b585cf0c3a 0x27dc121899f16f6 0x150c2bc82250922)) (q (w 0xbaa456c245111e 0x22b4310488b9116 0x27dc11f82431116 0x150c2bc82250922) (w 0xbaa248c245111e 0x17ca445c1f70726 0x250405286f50556 0x222c3ad85dd0ae2))) (q (q (w 0xf141fd863b0c3a 0x15e4112857b0b36 0x19b42de8245111e 0x9cc13681f70ee2) (w 0x12442da89330bae 0x18bc36d488b8a86 0x914447858b079a 0x1dac2a184911266)) (q (w 0x3844d8488b9116 0x7408a87170662 0x1d742bc8571004e 0x15c0b848ad8eca) (w 0x22b410786cb009a 0x117c3b38a530e72 0xc0c30d875f08b6 0x19ac172830105fe)))) (q (q (q (w 0x27dc3d28a590c66 0x16144e788cf0eea 0x15e4112876b1116 0x16f42dd8245111e) (w 0x1362a184910b6a 0x233c4fb82e714b1 0x15e4112876b139e 0x12442da8245111e)) (q (w 0x1582445c04d0a86 0xf322b0c3c50c5e 0x186c2b08af50b16 0x914447876b018e) (w 0x1342a184911266 0x162c354404d9116 0x13430e8a59079a 0x12442da89331116))) (q (q (w 0x1dac2a18245111e 0x15e02b8150809b 0x1fea122c40f0871 0x1c7a248c66f0ce2) (w 0x1ca22b0c7db096e 0x211a354c4b3096e 0x1aa63548737096a 0xc1430b80c705dd)) (q (w 0x222e2748b0e85df 0x22b639a84b51089 0x234e1c3838513ed 0x267e16782c913ed) (w 0x12a430d80bf1715 0x1dca544ca5908b6 0xf0c47d4abb809a 0x2c962c8860091f7)))))) (q (q (q (q (q (w 0xe2362c69f0d89 0x6b43b44b8b87f2 0x46245fc8bf0dea 0xb244a64b99813e) (w 0x63454c4b9b859e 0x2e7e11985b89533 0x16143e985e314c9 0x19e43344bab8f4e)) (q (w 0x1f345d587d70bba 0x19441d9853500aa 0x2eae1c787a7075e 0x2eb616382cd1299) (w 0x1e9a5dac4ff0a61 0x2e6c3eb867314a2 0x2eee1c78bab0fb6 0x25925dec66b0cd1))) (q (q (w 0x4741a94965823a 0x4625e3c375178b 0x1edc5f14bc981a6 0x2b1c07581ef007a) (w 0x133422484190952 0x12fc25c871f0996 0x149c29484c31206 0xe3c3d387cf0f8e)) (q (w 0xecc45a8bbb0fb6 0xfc449287cd09c6 0x188c189403d9756 0xd4c32e80cb05ae) (w 0x1cfc065c37502aa 0x1f4401e87cb1746 0xe343e183ab075e 0x138c1d988b51776)))) (q (q (q (w 0xf65d583f1124a 0x12ac49580c11545 0xf4c5fa843b094a 0x22d41c785271206) (w 0x1f3427183b30722 0x5565d583f1124a 0xf5452e403d807a 0x17843e987d50f9f)) (q (w 0x5545d14aa38bc6 0x4ac08e87cb0e7e 0xe343e187d1007a 0x1f5a01ec3910eba) (w 0x1bec0aac2d314a2 0x1f34492803d032e 0x2eac1c787a707e2 0xecc1c8875d116a))) (q (q (w 0xe3c5668b12807b 0x289c02b4a518722 0x129c0b980b701ae 0xe343e88a1b14a2) (w 0x1e9c0aa81f70722 0x22d45dd8925071e 0xecc01e85330756 0x18c52840579756)) (q (w 0x35c1e6842b00ce 0x1f4402b816d02de 0xf445a8bbb0756 0x13e406540578766) (w 0x2eec1d583af00c7 0x4745d58925116a 0x1d740c6838d0f86 0xf429987cd0722))))) (q (q (q (q (w 0x47403140cb8766 0xebc02b873f031a 0x2eec1c687c30756 0x1f341c8875d116a) (w 0xecc01e8533124a 0x2a043e440579756 0x1c7c21d83cf07a6 0x12403680991732)) (q (w 0x32c39f816d02e6 0x2eec0fb83ab075e 0x1f341c8875d116a 0xf0c1d9803d0a66) (w 0x2a8c334406380ae 0x1e9c29384e70f96 0x130c02b8925071e 0x1c7c0c98bab0fb6))) (q (q (w 0x2eec065873f01a6 0x14cc3e68063116a 0xe443ae83b3007a 0x15e2f088bc807b) (w 0x5a2031c33f1791 0x2f24088830702fe 0x3b43bd40cb81a6 0xfec08c415581d2)) (q (w 0x12543c7417f8b32 0x10ae2468bbe8757 0x1752253c0c513e9 0x2145f045d58aae) (w 0x22f645f89c48f1f 0x227a45fc67115d9 0x19ac451489f801e 0x249633689789147)))) (q (q (q (w 0x2d024bcc51903f9 0xf1c5d049c58a36 0x1ee633587b8878f 0x233a4fac51714e1) (w 0x19cc5a148cf8aae 0x29464a48af4944f 0x2ae2540c5151521 0x19ac4ae4a918cde)) (q (w 0x11561de845492bb 0x2f8a551c5511725 0x6942404ab98776 0x32e0d780ca8903) (w 0x197257ac3c3160d 0x153c2e14b078ce2 0x2d0628c84ce8b87 0x14aa3ddc6710f75))) (q (q (w 0x19dc53e4b438cea 0x2e4e289852694fb 0x2fb235ac5150d69 0x19cc4bd4b998a32) (w 0x1f0628987c092f7 0x2bb2509c6711425 0x146424b4aed8cfa 0x146633e8bd4892f)) (q (w 0x274a4d6c67d1359 0x18ec30e49d38fd2 0x103c4434ba194b2 0x2eee1be8b069757) (w 0x228a556c5db1559 0x138c26e4bcb89de 0xac2b6821297a3 0x84e1e189848057))))))) (q (q (q (q (q (q (w 0x17ea2b6c3751145 0x16624c2c5550aae 0xffc5a042138426 0x67c3a145998872) (w 0x15cc5c6859a97a7 0x16cc02c824c97ab 0x9841264bd98b6a 0x2f8648b8b7b00b2)) (q (w 0x2d024abc08b12ad 0x2344cb4b41889e 0x16d449985d697c7 0x3400786e297cf) (w 0x209a5f4c85b0012 0x2f407b4bed8c4a 0xee1fd803a97df 0x17ea5f9c0850149))) (q (q (w 0x13bc39d45af8b5e 0x189442b4bfb823e 0x18943d94bfd90b6 0x24006800f0dc6) (w 0x1ac13a4bff97fa 0x3400781e480d7 0x77a600c5530012 0x122431c4c03801e)) (q (w 0x301e312886a980b 0x30263ab84ef1071 0x165a605c6250fb5 0x23435f447f88fe) (w 0x1afe232861a8b2f 0x27ca606c465158d 0x291c3274415882a 0x291e15586f493e7)))) (q (q (q (w 0x2f42109c2130c01 0x2c5432e4bd18892 0x2b4c32d4b158996 0x30464518774981f) (w 0x2b5a609c5db0ed9 0x1343b74c15881e 0xcf46004c178ee6 0x26fa1a1c64d0686)) (q (w 0x30661ee843509a2 0x15260dca0b0875 0x1c9428e87171416 0x1c8c1be87a89417) (w 0x6ec0de87330de2 0x282c29a88fb030a 0x13fc38a8665081e 0x13f439684fb079a))) (q (q (w 0x1c9428e871700aa 0x282e1be88b88f53 0x14d40c281bd0e46 0x10e438e80830de2) (w 0x1c5433287a91442 0x147438b805509fe 0x13ec1e6892f0e4a 0x1ea602a84fd0e5a)) (q (w 0x5ec21c8427142d 0x1cb429a805502fa 0x146c38b8a4f00aa 0x2eea3d4c7a90e4e) (w 0x46c1ab492f8c4a 0x243754a4f89be 0x3076427800f001a 0x307e007800903c1))))) (q (q (q (q (w 0x30862f185e110b9 0x142a611c11d0e91 0x1dc1424c258b0a 0x308e0958c22984f) (w 0x30a607084b512f1 0x1f2251bca37158d 0x1aa615c72513ca 0x374392406b84a2)) (q (w 0x19d4334425181ce 0x3c00488e0985b 0x4ac39c4c2f801a 0x37c3e44c318242) (w 0x1c1a619c2510e3e 0x4261ac18f0326 0x20f46174c37801a 0x3c00486cc985f))) (q (q (w 0x1eca61cc84b001a 0x15433447b3801e 0x30f6073831a9877 0xe8a61fc8bb0951) (w 0x175a620c3290322 0x3c40f044318862 0xcfc07b4c4381d6 0xc6a622c00b000a)) (q (w 0x311e334835504fa 0x5b40b480670a11 0x142c55088ae8a13 0x28c62278a30915f) (w 0xc2c624c5850ca1 0x18dc2a188ae9897 0x22be1c781f31896 0x312e33185eb0cb5)))) (q (q (q (w 0x192a626c1b70a69 0x2012627c5590aaa 0xbaa43aca0910ea 0xd6e1ad8a098016) (w 0x2092628c0bf0951 0x9b40534c538bb2 0x22fc3fb4c5584e6 0x14d414e81850392)) (q (w 0x315e21a83f70c02 0x20a43fb83b50ca5 0x198433586710c46 0x315c3a383750cbe) (w 0x14b42718b750b7a 0xf341fb86010a6a 0x1d921dac81f086a 0xddc58b465380ee))) (q (q (w 0x13d427886ba86ef 0xa0611a82808cc3 0xe8a575c20f15d5 0xc943454b179202) (w 0x4cc46a4325865e 0x31661ff86ec98af 0x25f262dc05f02d1 0x257a62ec82717da)) (q (w 0x103c5194c5f8102 0x318e110850a98c3 0x2b32632c4110d79 0x150c54d4c67881e) (w 0x2a6e0ff82071042 0x2aa2634c07b12ed 0x49c33f4c6b86da 0x31be14e88be98db)))))) (q (q (q (q (q (w 0x16143264c718bfe 0x31d653087f698e7 0x16324cec99d104d 0xe8a105c5430416) (w 0x31de1b6858d8ce2 0x206463cc2970489 0x1fdc411823318d6 0x2dae3478b6a98d7)) (q (w 0x31ee3e48c410e49 0x14d2635cc6b0ec9 0x247c30049a99352 0x17644b84c7d904a) (w 0x18042b4843a92e3 0x16742a2828b052e 0x14e41198971104a 0x31fe3f08c6b0c3a))) (q (q (w 0xdb4338828b181d 0xa2c5a988248517 0x31ac3fb836d0ce2 0x267463f86230fc2) (w 0x1fdc1b687c90466 0x2f5c40c428b8fc2 0xed25ebc3ff081e 0x14d21dacad7078a)) (q (w 0x26a440d4c6b830a 0xdb43b28b831353 0x15ec4b94c7f8ce2 0x1fdc4808c7e92e7) (w 0x19c446589a898ff 0x101c2dc49a986da 0x18bc5d44c818b96 0xc7c640864f0ca2)))) (q (q (q (w 0x207c2ed88251352 0x17343c44c839042 0x193c52f833f0bfe 0xe8414e8c410e4a) (w 0x3216338836d0eca 0x188c1d0829d181d 0x303e1b68671190a 0x1734642c2bd0bfd)) (q (w 0x194431885910f12 0x303e607831f0c9e 0xcfc05580650f11 0x290c3278a5f006a) (w 0x1c940c2818b0e8e 0xad462083a30e06 0x209440f83a1053a 0x321e338836d0eca))) (q (q (w 0x19740c284e30a6d 0x206c64386230746 0x1d941b686711706 0x2bc41fb8a5c8a6f) (w 0x19443178adb11b2 0x303c29b831f0c9e 0x208c3b2881f1906 0x16f44cc86da8a6f)) (q (w 0x31fc29b89170a86 0x1fdc1b686710f92 0x2bcc40c45379046 0xdb42a385bb081e) (w 0x2cf24ccc82705ba 0x11f41fa84230bd6 0x1914451865b04ba 0x24045f683a10c8e))))) (q (q (q (q (w 0x19c440e880b1052 0x11f641387f706da 0x232c40d8baf0a59 0x2f742984af1903e) (w 0xe8c1d081850bd6 0x2bc441288cb1036 0x208c4cc836d0ce2 0x172c20585b895e3)) (q (w 0x17ac5ab865a9707 0x6646248825074a 0x14c25eec36d0ce2 0x196c27185eb134e) (w 0x193c48f86230cba 0xc7c5ee881b0ca2 0x26642ad847d15e2 0x208c3fb836d0ce2))) (q (q (w 0x103c46c447d8f92 0x1d944d487f69333 0x2bc63388c3a934f 0x188c32d85bd1499) (w 0x269c18f89010c9e 0x208c3fb836d0ce2 0x14dc3e4882705ba 0x66429a881a8a6f)) (q (w 0x2d4c48f4a4d830a 0x2d4e32786510c46 0x14b457a84fb174d 0x138c4924bdd903e) (w 0x23645ee88250a5a 0x26a44808adb00aa 0x1fdc1b688210bbe 0x1942492c59d0eca)))) (q (q (q (w 0x31dc18f8901123e 0x156c3fb85d9149a 0xc7c5a989009353 0x14dc492855b134e) (w 0x1fdc1b686710516 0x2964236428b8fc2 0xcac63b45378c42 0x197c2d184cc934f)) (q (w 0xa2e1cb828a8b47 0x13fc5a9c1c90a61 0x1d1a5eec11d0e8e 0x2f7440c4c0f978a) (w 0xcf43274bdd8256 0x19b45814c3b8c62 0xa2e1c7828a9607 0x24963b289a91249))) (q (q (w 0x19c414e8a4d0749 0x1d943f087f706da 0x280c0ac88989353 0x56620785bb0c32) (w 0x179c300891f162d 0x177c3fb836d0ce2 0x208c6298b179046 0x206463a823302b2)) (q (w 0xb5c3fb836d15e6 0xdb416b8c0f0fc2 0x1fda0acc7e10fee 0x2f8c0894c53949a) (w 0x1864501813911aa 0xbfc63a82330b76 0xdb463d82e70606 0x103c16b87f70ce2)))))))) (q (q (q (q (q (q (q (w 0x31d609a8a0297c7 0x1f845f182eb018e 0x20640ac8b170516 0x314c3fb836d15e6) (w 0x5663f0828b05ae 0x103c2a18c790b75 0x17642ed88231042 0x2bcc40c8159104a)) (q (w 0xa2c16b87f706da 0x6c07c41598fc2 0xc0c17f81131792 0x26a40ac4af385ce) (w 0x1fdc1b68c0f0eca 0x1f8414582d70eca 0x4ac5da881882b3 0x1de423e49a994c6))) (q (q (w 0xa2c16b8159124a 0x1d943f087f706da 0x11f6072867e82b3 0x31ea492c1c315e1) (w 0x303a578c36d0ce2 0xa2c16b8af1124a 0x5643b287f706da 0x2b6c3fb49258fc2)) (q (w 0x5663b281590a2e 0x206c60789a90ec9 0xdb414582d702b2 0x24943f087650fee) (w 0x145c5574159872e 0xe3c0ac428b8cde 0x9ae135816882b3 0xe9228bc67713a1)))) (q (q (q (w 0xdac5e249258cfa 0x2abe2c786009353 0x2e3a578c2a9117d 0xe6258bc36d0ce2) (w 0x31dc3f04b8f82b2 0x2354074821e978b 0x317c04184390826 0x6b43a387250e06)) (q (w 0x2f140c281a50356 0x17842f188231042 0x2404334881b0f5e 0x2e3c3fb867102b2) (w 0x16b43034bc580aa 0x1c0c0418ab10872 0x208448f89ad035a 0x17842f188251046))) (q (q (w 0x181e1b687af0bba 0x158c2b383ed0a99 0x2f143038ada87db 0x5643f080551036) (w 0x2ba22a6cb8f0fee 0x150c5508571166a 0x26b60dd85348c0f 0xf325e2c2a70e06)) (q (w 0x31343924be3885a 0x15345e283a10652 0x1ebc3e487f7171e 0x2e821d0c7e102b2) (w 0x150c52c861d115e 0xb5c16e88270a9b 0x6e42a648af8632 0x20941d087e1103e))))) (q (q (q (q (w 0x20842f088230bba 0x26740ac87af0bc6 0x1e820dcc7e10f92 0x27644134b8f97ae) (w 0x6e4119827d171e 0x208c40d87e10f92 0x1ebc2f188210bc2 0x29ac3a34bc582b2)) (q (w 0x2e3c62e4c0f8382 0x8d419286d50a7a 0x20745e281b90466 0x1d943f087c90f0e) (w 0x20842f088231036 0x20a40ac87af0bc6 0x30cc19888ae8373 0x1f2440f81c10e4a))) (q (q (w 0x178441185dd104a 0x22be41485e31042 0x1e240b98265139d 0xc62579caf301aa) (w 0xf343d28af31866 0x9fc0ff8a9b171a 0x2a843b287c9103e 0x20942f188210a86)) (q (w 0xb5c2f088230bba 0x3154025824c84ff 0x2e3c16980a70bfe 0x9fc03880770e06) (w 0x209440d881f0a9a 0x20842f088230bba 0x1d1c45783670bc6 0xe843b281b906ea)))) (q (q (q (w 0x12e3f081590f5e 0x1a2c36a853d18b9 0x178c2f08787103a 0xc5a13fc36f06e6) (w 0x209c16e827f0402 0x1ebc3e487e10096 0x12e0dc882902b2 0x150c5f085f70a15)) (q (w 0x1b54167853d18ba 0x12c18f8325076e 0x20943e48787103a 0x20842f088230bba) (w 0xdcc1b388290bc6 0x6e41ba8747115e 0x5643d783a10eca 0xcbc4c5404b8fc2))) (q (q (w 0xc744ec80e301ca 0x8e41a78b8f104e 0xdbc025823304fa 0x207440581b906e6) (w 0x1d943e487e10f0e 0x20842f088231036 0x20a40ac87af0bc6 0x6e61ba87468097)) (q (w 0x207c2a682d7062d 0x177441283a10f92 0x178c41085e11046 0x303a13fc1590f5e) (w 0x2e3a0dcc8af0372 0x15341db830106b6 0xc7c19887250372 0x1f243f0881f04fe)))))) (q (q (q (q (q (w 0x1774412881b0742 0x178c41085e11046 0x9fe41481590f5e 0x209c180c27b13b1) (w 0x1b5412e8324862f 0xd9c306853d0cb6 0xcc439281b9076e 0x2fb416e8317063e)) (q (w 0x9e413d827f104e 0x2074414804b053a 0xe843f087c90f0e 0x178c40d866f0eca) (w 0x12e0ac87af0bc2 0x208c4108bcf1339 0x20942f187c90bc2 0x2dc20dcc7af0bba))) (q (q (w 0x1a2c63986d50c46 0x1c94615832d063e 0xb741b9836f176e 0x208c4108bcf104e) (w 0x9fe40e87870f92 0x14e430686230685 0x8cc2dc85bb0b9a 0xb745eb827f0372)) (q (w 0x12c48f8bcf104e 0x178c41288231042 0x1f243f085dd0bc2 0x1d941d081590f5e) (w 0x299440d404b9036 0x31b2025c04b00aa 0x2a9c30341238246 0x72429a41b98a86)))) (q (q (q (w 0x25aa18bc74704ff 0x25b418b4343823a 0x6e44138765069f 0x178c41288231042) (w 0x1f2440f85dd0bc2 0x2f741aa41b98f5e 0x1f841d087650096 0x5640dc866886b7)) (q (w 0xe843f088290cd6 0x2ed446c454d8096 0xdd43a381c90a9a 0x12c1d087e106b6) (w 0x38e071847c86b7 0x81c1da8b231049 0x16ec4108af50a72 0x2ef446c89990f42))) (q (q (w 0xd6c119823b1046 0x6e43d787c91052 0x1f840ac83a10096 0xa741038c7c86b7) (w 0x1c0a23ec283050e 0x181e03b854d9696 0x1dc14182ab08f9 0x1d943e48b4b0e06)) (q (w 0x22be29f83ec88fb 0x31f434586d50db2 0x2074142829d054a 0x262e31e86050f0e) (w 0x8e410282010f05 0x262c2a6499d846a 0xb64334866d133a 0x1f243c3881d1016))))) (q (q (q (q (w 0xd4a11ac23b046a 0xc5a11ac23517ba 0x11f43b2823506ea 0xe8402581b906b6) (w 0x8d60ac87af0fc2 0x81c1da89891049 0x1e84381882115ea 0x8d446c89991696)) (q (w 0x8cc11d88230c0e 0x1ebc3e4835b08fa 0xe8402581b90eca 0x209a0acc7e102b2) (w 0x5643b287c9069e 0xe441d087e10096 0x30cc3b2404b8742 0x139c0958b1482b3))) (q (q (w 0x103c4fc88ea8373 0xc5e1b688a2846b 0x6e609588fd0371 0x986130826d0b71) (w 0x17fc30085d11751 0xb441658788869f 0xe8603280a686b7 0xed6459895110b9)) (q (w 0x1cfa23ec32b0745 0x1a1c170454d8656 0x1a1e27388388c0f 0x22ce1c083831299) (w 0x274247ec6ef0f95 0x178c1e84951854e 0x262e2c486009313 0x239c35c841f0cbd)))) (q (q (q (w 0xef425048e78642 0x2c430349998772 0x110435d40b183b6 0x1962303c4b1095e) (w 0xac41d349d1883e 0x13460942b1864e 0x1972026c9350ee2 0x176441a4a6589ce)) (q (w 0x2bce1fd80389537 0x149c22384b310d9 0x19b44214b238a52 0x16441688600971f) (w 0x2f1603383cc9753 0x1d664da87590e3d 0x28364da8a0d0e45 0x125461980e10e2d))) (q (q (w 0x273e12189ce97af 0x193a5eec00d183d 0x39c4bc4be1867e 0x278e2f189e2981f) (w 0x304e16582d1113d 0x229a60fc3cf1731 0x252442b48a78656 0x1ece42b87b29857)) (q (w 0x314e389832b0df5 0x20d262ac37d0ea5 0x1aea62ec753023e 0x1dd2636c4f709e6) (w 0x194223ec75d08fa 0x9f41ab4c79863e 0x39c16e8c7b863a 0xd5413c83a498fb))))))) (q (q (q (q (q (q (w 0x305c3b64c7f8256 0x19a41b68c7e9907 0x206407387ca98ff 0x181e34586069033) (w 0x196432e841f167d 0xe8616583a0967f 0x315a643c27b0635 0x1940b74137826e)) (q (w 0x322625986ee98af 0x30da645c0330141 0x227a61bc009001e 0x150c4aa4305860a) (w 0x4ac3e14c8d90f2 0x3246246816c991f 0x21a2649c0d3021d 0x34c08949b7936e))) (q (q (w 0x229e33b88a6992b 0x31fa168c2d11315 0x173413a4c7f8ce2 0x43a64bc0650486) (w 0x6b43794c998066 0x18c43274c9b834a 0xe043c44c9d867e 0x15362a68756993f)) (q (w 0x32864a6832b17d1 0x34004800f0dc1 0x2400786d09947 0xb745b14ca5801a) (w 0x329e09786ea96c7 0x5aa654c4e71065 0xf32137c38904de 0x1aac19c4cab9266)))) (q (q (q (w 0x1936318864c8d57 0x1d0a656c9790ff1 0xffc4ad4caf831a 0x32ce0c687409963) (w 0x32d644f800f0a6d 0x1bca65bc2c91801 0x2f5265cc18d032e 0x291c3b84cbb8422)) (q (w 0x32f644f8536948f 0x1fcc3ab89650ee9 0x1fbc11d886492cb 0x32e458486f4997f) (w 0x12b625687ee9613 0x1d2a65cc55717b1 0x65c54e4cc18312 0x6640c98722953b))) (q (q (w 0x6640d587169987 0x3c6008cbc998b 0x34004878c997b 0x63438a4cc7801e) (w 0x67c39c4cc98326 0x32920cfccc90e2e 0x20bc6634ca590a6 0x30de3848c36998f)) (q (w 0x1c5a664c4f90ead 0xb4c6524ccb896a 0x6a438b4ccd858e 0x64c3784ccf832e) (w 0xeda667cccf0dea 0x1eca668c1c5058e 0x103c4754cd3870a 0xe1c1c28cc699ab))))) (q (q (q (q (w 0x33461c38cd099af 0x21a236bc3870dad 0x2f1c3ab496592ca 0x31944724cd98fe6) (w 0x24fc44d89bf16ce 0x226e5ea855b07ba 0x300a125c24b0b75 0x5b25b3c00d0012)) (q (w 0xb3c4c54bd5838a 0x70436b83b69807 0x336e5e3875298cb 0x328a66ec1e10b75) (w 0x12d44124ca38e9a 0x12d43f04cdf8e66 0x8c401d4ce18e42 0x10c613984308077))) (q (q (w 0x333243ac27710e9 0x144c4454ccd859a 0x19ce3398a3a9117 0x325a51dc5131605) (w 0x153c59e4b038596 0x2dae2a78b6a967b 0x267254ec5131539 0x6fc29a499d83b6)) (q (w 0x2a662898a98992f 0x21f245cc1951171 0x19d43234ce3832a 0x33965a580548c8f) (w 0xd3a3c1c1db0f05 0x19bc532434f83f2 0x145628a8b2294cb 0x1dda0fec51303f9)))) (q (q (q (w 0x144c0dc47778a26 0x144e2ed86728373 0x2542339c3831605 0x6343bb49518cee) (w 0x6e633781b88eef 0x2f72473c67111cd 0xaac02b4b0384ce 0x2c8e12b835080af)) (q (w 0x29aa56fcadf0ecd 0x1dc02b4a6b86ea 0x2f2e1ba8bca80af 0x1c5a5eec18f0de5) (w 0x61c3a94a839506 0xe146174ce78ee2 0x33ae1c283b699d3 0x2f76541818717b9))) (q (q (w 0x1cc2676c9991015 0x20c2677c823096e 0x1f92678c74f0242 0x1dd2679c7e10966) (w 0x177c4304cd999b2 0x84c2ff4cf590ce 0x33de51986ce8427 0x2c243838cc10ed1)) (q (w 0x1fb42ef87ea9983 0x20c42ef883299f3 0x339e673873299f7 0x1bf267ec1870e95) (w 0xa3421c4a3b9476 0x170c2f84cff8b72 0x276c112889a8b87 0x13622f8cbeb1342)))))) (q (q (q (q (q (w 0x2b7c39c44d988ca 0xd5244dc75f0ede 0x66c37a4adf86ce 0x2a0e5ee8a830e72) (w 0x2f763f785db0fd5 0x2fae42185db107d 0x1e245f484b3185d 0x112427188989a03)) (q (w 0x209425988429a07 0x33cc3f94d0590da 0x30c4611876699e7 0x342616683b69a0f) (w 0x342e43685db10c5 0x1d82686c1e117cd 0x1bfa687ccc3198a 0x176c36641a98352))) (q (q (w 0x123430f4d118da2 0x103c5998a329a27 0x345e09c86a09a2b 0x18aa62dc1bf18b5) (w 0x6a43914d1980f6 0x33c0df810e8353 0x32be65787609a37 0xe9a68ec1bf02d1)) (q (w 0x347e334852b0bda 0x32bc0d281990e71 0x20040cc876c995f 0x237c0cc86ca9a43) (w 0x349601a80a29a47 0x349e40085df1005 0x1baa55ec0591579 0x2e82694c6cd0bbe)))) (q (q (q (w 0x34ae0f281ef03c6 0xf0c1e58429145d 0x4521e5cb0d086a 0x13e43a14d2d87f2) (w 0xb7e12982de9a5f 0x34c63b685df0edd 0x34ce06180c50c41 0x34d60d681ab0de1)) (q (w 0x1bfa370c1a50dc1 0x68e64d87430346 0x6e264dc03507c9 0x199458d4d3786da) (w 0x1ce43b88b1b8552 0x1d1c58d88249a73 0x208a58dcd390a3a 0x151a69cc76f0a3a))) (q (q (w 0x103c4e588eb07c2 0x16fc5134d3b800a 0x2eee5dd814e944f 0x34f6418851b0ed9) (w 0x20be3b5851b105d 0x32e62a981f91971 0x34fe365851b0f19 0x350641a851b0ee1)) (q (w 0x1ec43f180570e09 0x1d6a02bc51b1066 0x10ea3adc7b10a36 0x146c38b47b180a6) (w 0x128c21a4d438e4e 0x74402b889a9a8b 0x15e3ad80550392 0x226e25187b11a89))))) (q (q (q (q (w 0x1db26a3c45b0951 0x1dc26a4c8210a3a 0x53a6a5c8250a3a 0x2c6c2474d4d944e) (w 0x15c6a64b1b829e 0x20cc28d876e80af 0x19945fe86589a9b 0x19942f94bfd8b7e)) (q (w 0x122c08845f38cce 0x20dc28d87728917 0xf242148b949a9f 0x17942aa8524972b) (w 0x2c442aa879c8bcb 0x129444d8d3e8f3b 0x28bc216879c9137 0x22121e5c3cb07a6))) (q (q (w 0x10e43cec5ff013a 0x155c2fc4d3f9902 0x21c3154d518aaa 0x13540f289a08c57) (w 0x27aa1acc3dd06b2 0x14743af44d588ce 0x61457747e18fc2 0x2bbe0e7814e93d7)) (q (w 0x1c5a6a9c0db13cd 0x1264198832b15de 0x126628e875d00aa 0x35563ae851d0f91) (w 0x1dca6abc51d0ee5 0x12c3f0851d0932 0x2fb43128d568933 0x1c0c28e86f49aaf)))) (q (q (q (w 0xe4c1c68b1a9ab3 0x1d7428d87ca9637 0x104c5fa83589ab7 0x146c3af4d5d91ca) (w 0x2bbc6a1451b8fc6 0x356c02a83310656 0x1c926a1c64515df 0x53c0e787170a3a)) (q (w 0x355402a83310656 0x35644b3848e9aab 0xecc04e8293029e 0x5665eb81589abf) (w 0x2394585840906b1 0xa3c00e821097af 0x18042bb83fd129e 0x3544516401d8b0e))) (q (q (w 0xa3e02a84fb09fa 0x214c6278bfd109d 0x30642a38b37145a 0x13ec27e84e3051e) (w 0xf32147c0550bfa 0xa3c232894902c2 0x1542fe84fb09fa 0x1d1c28e8738851f)) (q (w 0xa3c2fe805509fe 0x12641c68bba9293 0x355c4a484e30a6a 0x126614785fd00aa) (w 0x1541478d550a69 0x250c28e804a945b 0x11fc1ff8a731636 0xf1c6a5859509fe))))))))) (q (q (q (q (q (q (q (q (w 0x162c6a48535030a 0x28e41fb8a5d1a72 0x13f41e68499127a 0x1542fe892d09f6) (w 0x134421a447f851e 0x2c442a283f714a2 0x126627d84fd170a 0x9141fb8d5f0c01)) (q (w 0x14d40c2849914ba 0x13ec27e892d079a 0x28b423f80550bfa 0x53a24cc28f127a) (w 0xdf43f0851d871a 0x25242718a4506ea 0xa3c24c8d4b0b7e 0x1f861478d390bfa))) (q (q (w 0x14e41e78aad1a91 0x103c59b8a5d154a 0x13f424c8d4b0fc2 0x24f423f80550bfa) (w 0x8b41a44499851e 0x1944325830b021a 0xf542c5845107fa 0x1f8602a810d8a6a)) (q (w 0x1264271866517b5 0xeb4035493d8bfa 0x1ae672838f071a 0xad424780851ab1) (w 0xa74035814f0552 0x1884318889f0be6 0x10ec26884110c36 0x174c29a84ff086a)))) (q (q (q (w 0x15ec23f87e10a8a 0x16fc49e859507ee 0x126469c8ba71a96 0x13ec27e892d079a) (w 0x1ae14780550bfa 0x192c22886231775 0x14d40358a5d07ee 0x24b41e689490932)) (q (w 0x15427e84fb051e 0x2c2a035c5fd09c6 0x17f41e588e5084e 0xa3e035882f11b2) (w 0x3534147897b1a81 0x17f46a7893b09c6 0x239451743cb80d6 0x1e6223fc427085a))) (q (q (w 0x236427186651aba 0x24ec2fe882f0c4a 0x350c29a448f80d6 0x15f403580550cca) (w 0x24ec3128d5d1a7a 0x260c1e5848f1a82 0xf2e0358d4f11b2 0x1d6a247c6650c89)) (q (w 0x15e0358d4d00ae 0x1d6c02b8a270a39 0x5dc0f184390112 0x188c30d861d08d2) (w 0x17f44178aef091e 0x34f42be85451a9a 0x23641e58bf517ae 0x1ac49d828f1a82))))) (q (q (q (q (w 0x23645fc80550a6a 0x81c3ad405780d6 0x22ec21c89ef0112 0x187c29c85ad079e) (w 0x12343d284a9094a 0x11fc51783cd08b6 0x34f45fa8d5b105e 0xf2c02b85fd1aba)) (q (w 0x2cca0f1c06b11b2 0xa3e3d28a5102ee 0x123e6ad866711f1 0x12660358d410afa) (w 0xe4c1c784370a35 0x14e424c84378eb6 0x357469e81e3051e 0x24ec332818515de))) (q (q (w 0x20bc02b88d90796 0x15429a806b0bfa 0x28445fa889a80af 0xf2c02b83d30a46) (w 0x2d9202bc06b11b2 0xc7c327848d16d2 0x15ec6a7853b0cce 0x20bc46c8057165a)) (q (w 0x123a0f1c5fd00d6 0x19940f1843700d6 0x353c29d8535030a 0x2cb42bd8d4d1a7a) (w 0x2fd45eb85fd105e 0x1ac46c805700aa 0xf2e333887283c7 0xf3c1e582930eb5)))) (q (q (q (w 0x10b421a84390bfe 0x15ec69e8d5b084e 0x2f5c2fe882f14fe 0xf2e03588d917ea) (w 0x2a3a21bc7a50bf9 0xf2c6a08a430b7e 0x15140f18437079a 0x138c3328bf517ae)) (q (w 0x17f441788d900ae 0x16ca0f1c06b1a9a 0x12341e68427085a 0x10e43ce85b68797) (w 0x21ca21bc427085a 0xf3424384a5079e 0x356c333875b086e 0x151c69e8bf50a6a))) (q (q (w 0x2cb42bd81e31aba 0x1ac41788d900ae 0x17fa21bc0550bfa 0x109c216848f99fe) (w 0x21416289a28933 0x2c1d881d30692 0x193c08380f70076 0xf34243848d0952)) (q (w 0x2cb42c884370932 0x20bc28385fd0a6a 0x15402b81e317ea 0x34fa01dc06b11b2) (w 0x27ba21bc427085a 0x1e942528539079e 0x81c21b83cd08b6 0x356c41785fd0eb6)))))) (q (q (q (q (q (w 0x357469e8bf50a6a 0xec03588d900aa 0x2fdc30f443783c6 0x123428dc4a90c9e) (w 0x12641c983cd08b6 0x20bc2fe803b086e 0x1ac46c805703c6 0x53c3c887a88077)) (q (w 0x22143ad81d1039a 0x10b421c85b9052e 0x290c24683cd084e 0x35745fa803b1a82) (w 0x20bc2fe866503c6 0x236429a81851ab6 0xee02a805700d6 0x3da02bc1c31631))) (q (q (w 0x284402b81e397ea 0x14d401d89830a46 0x1ac46c80550bfa 0x60a02bc3910077) (w 0x1d644b0406b810e 0xec02a8185036e 0xea24cc757086f 0x16565ce851d872e)) (q (w 0x12a22dbc0f317c9 0xec29a85bf82f6 0x11fc1e6848700aa 0x165223fc0550a5a) (w 0x61402b814f0cca 0x15401d85350376 0x15c0a7875908fe 0x15401d8535036e)))) (q (q (q (w 0x1c245028ca488ff 0x7ec0fa81f91aa2 0x6dc0dd875908fe 0x15c29a814f030a) (w 0x343223fc03b00aa 0x10dc3a3459583da 0x53c0d9847f0756 0x15401d853500ae)) (q (w 0x1f444ca874c886f 0x6dc3d48437143a 0x14d40a781850366 0xec02a80570a5a) (w 0x10de1ca804a80af 0x15401d83d31835 0xeac01d843700ae 0x11fe4d986008757))) (q (q (w 0xda2cac1e50b29 0xde30083fd0452 0x6f40a7875913d5 0x174e02a803b036e) (w 0xdf449c89670de5 0x61447d808f0ba6 0x53c3ac81bb0366 0xec02a81b7037a)) (q (w 0x2d4462a405780ae 0x6f40a781b3030a 0xdf437980550076 0x6f40a781bb0366) (w 0x19941d180550076 0x6f40a78759030a 0x174e02a803b036e 0x12622f9c17d0489))))) (q (q (q (q (w 0x1ea42f980570ba6 0x53c0db81b30756 0x14b402a803b037a 0x1d641d3405780aa) (w 0x15e02b88b48757 0x2e920a1c14310e1 0xca443e449987be 0x17f62d684348ba7)) (q (w 0x6f40a7818512c1 0x1cf230dc0550076 0x186c33286f310fa 0x53c0dd81b3030a) (w 0x6ee02a803b037a 0x193c39f86231655 0x14740dd831f0652 0x138c0a781b30cca))) (q (q (w 0xec0db81bd0f52 0x2e9a01dc05500ae 0xec29640579aa2 0xee02a853500aa) (w 0x15609e81410da1 0x14c209ec5050a61 0xe543f74141943a 0x6ee07089e6829f)) (q (w 0x36228ec3291191 0x36608881170612 0x1f1230dc03b0cd1 0xcc43984665941a) (w 0x9401084aa8ccf 0x19ac336886c8cd3 0x6540c586f28e7b 0x1d3601d8ad88de7)))) (q (q (q (w 0x1da23adcaed0ec1 0x1e466678729186a 0x200a3ccc32b1195 0x1fe23cec8410332) (w 0x6b438647a98332 0x14a601d85288fc3 0x1dba3d4c7a90ecd 0x62c3a4479d8f3a)) (q (w 0x61c3b0482f8ece 0x1c520c3c7430e46 0xec56048718322 0x22d601d8a949137) (w 0x232e40181ab0e61 0x26c2293c03b0a4d 0xec56d48d98662 0x1f863f0884091f3))) (q (q (w 0x1c1a496c63106c5 0x24e669a8729034e 0x27ca3d4c7a91055 0x1644663493b863e) (w 0x250e15589e2927b 0x252619782030635 0x20124b3c2b50e15 0x2b824bdc66d0ce2)) (q (w 0x62c43849838cd2 0x132e01d84ca90e3 0x22c24cac1cd0a69 0x155428548b187b6) (w 0x21024d1c55303ea 0x62c3b448cb9196 0x26c665787fb0e96 0x12a448580bf0c41))))))) (q (q (q (q (q (q (w 0x1fe40d2874893d7 0x24e40d487fa93df 0x22ae45588048353 0x21c438b819d0e71) (w 0x27143af4187830e 0x27ce33887f890e3 0x21c63f188710e81 0x344a502cc51163d)) (q (w 0x35445934a0d890e 0x132601d84c8944f 0x83e1f1820f0af1 0x28b642f82070fad) (w 0x5a251cc66f171d 0xec6164a43820a 0x29ce14e8516948b 0x2a3e39c81a10de9))) (q (q (w 0x2a5642381990ee9 0x2ab63e681990eb9 0x126a379c6f3151d 0xec295449b8076) (w 0x133601d84cc8a57 0x128224fc03b093d 0xec24e44a18076 0x133e01d84ce893b)) (q (w 0x2ef2286c03b0a19 0xec55a4a8f8076 0xe01d8002956b 0x2c3a240c03b0901) (w 0xec5a14ac18076 0x2b6e01d8c4695b3 0x1eda2d1c03b0b45 0xec58a47b78076)))) (q (q (q (w 0x2b4601d8ad095c3 0x29c24ccc03b1331 0xec63f4a718076 0x29be01d8a6e95df) (w 0x347a585c03b19d9 0xffc266403b8076 0xf3424685a6961f 0x215c29a8671100e)) (q (w 0x2c541d98a14962b 0x14b433888070a6a 0xe443b94b15878e 0x1a9e2c886a69637) (w 0x1d72595c33d1799 0x1fda0accc3302b2 0x19c43e24b378ce2 0x2d4633888009687))) (q (q (w 0x226a5b4c6710ffd 0x38424f489b89de 0x2e761e7849e971f 0x32d25d2c2c9069d) (w 0x32f253dca7b0c62 0x192c3288631044e 0x2abc488858f04da 0x9842ff4ba7989e)) (q (w 0x19c43b04bbb8b9a 0x17e43178be2977b 0x2c045a14bcd8c96 0x193c30f831f05ae) (w 0x109c0bb850f0c5e 0x141459b8bbd15ae 0x14b45b48bcd0b0a 0x28fc30f4bd7962a))))) (q (q (q (q (w 0x28fe31784870c9e 0x28fc1e6842715ad 0x16442c28bd7036e 0x2da42968b15179a) (w 0x28fe58a8ba70a6a 0x70c2c783d3006d 0x129201bc505038e 0x2c3a5d3c43502ee)) (q (w 0x237a587cbbd023e 0x221c04481d301d6 0xc1038b4297af 0x159422484a917ae) (w 0x198c5de811f0996 0x16dc4894bbd8e86 0x2fd429a8439177a 0x285c0bd8b0e977b))) (q (q (w 0x2d443a18bbd122a 0x16145d383cf0ce2 0xdc58c8bcd0af6 0x2c5451f853517ea) (w 0x27cc5b4852d09c6 0x9b433889fa806f 0x18c45578911044e 0x28742c7864b0ca2)) (q (w 0x14b458a8b69006e 0x1d3c1ba87ea806f 0x163c228853482f7 0x28541e64a17806e) (w 0x30043d285350766 0x1e942e68544947f 0x114428785ff0b0a 0x14d41648a150392)))) (q (q (q (w 0x1a9c50b8c3b147e 0x14b458a8037189e 0x285c627852d143a 0x254c1e38a40942f) (w 0x50251fca170c0a 0xec41d78985155e 0x47c2654141947e 0x113c2504a3f889e)) (q (w 0x113c2778ac0961f 0x2b063b387390ebe 0x1d241ba896b0f95 0x72450b8ac11846) (w 0x132258ac141037a 0x10d42718bbd87fe 0x113c25083cf0a5a 0x2c543f14bcd942e))) (q (q (w 0x271438a4b158282 0x2c542278bcd01be 0x73c0e481bd1582 0x12c06fc141142e) (w 0x5dc1c78b129583 0x11c429680070016 0x7440de864f0912 0x143a0bbc3c7189e)) (q (w 0x5da589c52d142a 0x50456084a90762 0x169a0bbca170c0a 0x50406084710912) (w 0x2b060bb8a170c0a 0x169a58ac38f0005 0x10e448a84170796 0xe3c07b800b0122)))))) (q (q (q (q (q (w 0x7440e781bd158e 0x72458c8ac102ee 0x14b45d785470282 0x12c50b86051aa2) (w 0x194c38140df81be 0x37e1c680de8283 0x23920bbc32d0635 0xa6c001432d880a)) (q (w 0x105e27388448797 0x21122d3c66906b1 0xe5c00146538a6a 0x31241858c049583) (w 0x17c0b54ac786c6 0x2f5e1c98002979b 0x201a5edc30b0691 0xe444034be3871e))) (q (q (w 0x2ff64b0875497f3 0x26e260cc07b0875 0x163c5a44c1b837e 0x1eca5a4c6510c9e) (w 0x1ac2616c3cd0c6a 0x2a12057c485015e 0x9b453c448588ce 0xdb43f8426d9562)) (q (w 0x30ce04181828d63 0x1d540d68711025a 0x6643b98185034a 0x1f403c86ce986b) (w 0x4440ad80a2988f 0x31fe2ee861a98a3 0xbc6284caf90d6 0x311c0c1812f0d9e)))) (q (q (q (w 0x1d540d68711186a 0x1dcc0d58735034a 0x28a61ac1850332 0x23dc4374c518206) (w 0x28c14e81090c9e 0x5ac0b4842b014e 0x4bc1ca87f118a2 0x3b462386cf00be)) (q (w 0x1c443ec8c3501d2 0x6b43b987350eaa 0x6140cc81ab034a 0x57c4f887b291ef) (w 0x31fa0afc387070a 0x23dc5fc49f18cf2 0x334416687b297f3 0x40c08280d30142))) (q (q (w 0xb4c4f8886a986b 0x4246324c47900e 0x1efc62380a10066 0x215c02f804f17c6) (w 0x2f8e3888735100e 0x464623c33b0f65 0x2841638c65859a 0x1946324cb5986a)) (q (w 0x311a632c75502b6 0x31941db8c478682 0x6c0af8cb500ca 0x2f45f186cf0042) (w 0x1d543888735100e 0x57e01981188037 0xedc1c281630f66 0x1eca5f1c065188e))))) (q (q (q (q (w 0x2f8c166809f1792 0x2f8e3aa8065188e 0xe143d982cd1915 0x2f8c61a8169070e) (w 0x1ec3674be38eaa 0x30d60108119016a 0x30d2632c1630231 0xedc1c287b30066)) (q (w 0x34c2fa4c35988e 0x30d404c82cd0f66 0xe1c5218cd08beb 0x6c5f185f500ca) (w 0x63439a87110eaa 0x2fe43b98193032e 0x6e47b8807030a 0x5a42fac10b0155))) (q (q (w 0x1941c38cd11487 0x2f043d94be3858e 0x2f065f18c4701a6 0x43c0b4803319a5) (w 0x2f065f18c471782 0x34c0b18d090f65 0x33ac3d94bf9988e 0x2fe40878033013e)) (q (w 0x1d545f18c471782 0x1dcc0cb818d0e22 0x23dc40381850722 0x2e7421a409f8036) (w 0x39c25986ed07fe 0x2e8c2548837104e 0x138c2538111006a 0x21bc2fa885702e6)))) (q (q (q (w 0x1941c38cd1068a 0xe343f887d9058e 0x57464c87b2894f 0x1eca0aecc47070a) (w 0x5741db82cd192a 0x1c443aa84a7188e 0x201c0c28197031a 0x2c6c04f801b11ee)) (q (w 0x2c6a00dc8f7100e 0x201c00d87350326 0x2674142401b91ee 0x6c6358844813f) (w 0x57647c88068037 0x175c218827102e5 0x17c097816a8863 0x23de0f9859a894f))) (q (q (w 0x29f258dccf50c35 0x35744134a7d896e 0x29be2ee8a6e973b 0x1d0a5e0c18f0e45) (w 0xf3c2504be397f6 0x30d616e8b0097f3 0x16ec04e828d1785 0x14b2146c40f048a)) (q (w 0xdc3028b69165a 0x2f0e248897b1236 0x27cc623c3ff092d 0x2f0c2c78a1d15ae) (w 0x2da429684e3175e 0x246c4bd80370c0a 0x16fa4f9cb370922 0x12442968535090e)))))))) (q (q (q (q (q (q (q (w 0x19c446f45bf93e6 0x2fca338c9f317ea 0x3114001806f058a 0x2d0c1a4887303ee) (w 0x41c53b85bf03a6 0x121c24684a90c9e 0x141c29a86630792 0x2cb42c8857b16a2)) (q (w 0x2da45d78ba7079e 0xdc30289f3078e 0x1244296897b1236 0x25d404781d280df) (w 0x16fe04e81f7067e 0x3c62682bd0121 0x16fe04e85bf0692 0xb54047892703a5))) (q (q (w 0x193c31c831103ee 0xe433885bf013a 0xf3448a8439013a 0x141c50e806f1626) (w 0x2cb42c88bf50a6a 0x27cc1e38b690a5a 0x246c24880370c0a 0x41c5d945bf92f6)) (q (w 0x74c16a84a903ee 0x2c043808908e2 0x245421c809d0b7e 0x164403783cd1626) (w 0x14b42838a1d165a 0x18144f983c70a6a 0x25ec48d8b69006e 0x39c58740378922)))) (q (q (q (w 0x41e3a687dc80df 0x24441e68ab115c9 0x1f1461487228923 0x18e62c88b7c8b7f) (w 0x1942338c2dd0fdd 0x95c1aa46398c72 0x1d64332425784be 0x1e52332c9e704bf)) (q (w 0x4ac26747958b22 0x21ce01b861a899f 0x2ada488c5df1081 0x1b1411e491b8322) (w 0x21f45eb44038806 0x2a2362c39b006e 0x1d9203fc07f005e 0x249e526804b072a))) (q (q (w 0x1fdc4bdc38d0095 0x840884927924e 0xbc05580a902b6 0x293601080a293e7) (w 0x56c5268b4d022d 0x293609b802f124e 0x249c5268b4d0231 0xdc0258137005e)) (q (w 0xa744f94a4d8fee 0xe340258137149a 0xe0c64f4a4d8096 0x29de0df8a4c8707) (w 0x12e431289d10d75 0x149c29482e1097e 0x1a0c34584e30d4a 0xd9c17a825902da))))) (q (q (q (q (w 0xe9c07c80ad0746 0x36c01088290632 0x464088831f068e 0x249c4058787103a) (w 0xdc10a834d0f92 0xb86025838d0fee 0x45c02f82270155 0xb8406780f903d6)) (q (w 0x325c40d803314ee 0xff45e246a5837e 0x45c113822f0156 0x3543528021004a) (w 0x206c0df881f05c2 0xb8653b8033192e 0x14aa352c0670155 0x17be32483a70bde))) (q (q (w 0x6fc08c82270151 0xff24e8c2e10066 0x45c0f583cd0052 0x89c115805f00ce) (w 0x35406780a90146 0x6fc40f82e113a2 0x12a014c4370066 0x34941e642278726)) (q (w 0x2354120805b084e 0x5a40b780d5019e 0xa41c1881f00ca 0x9060df8a4d0096) (w 0xb861d3829d0151 0xdc49380631202 0x6fc3c4838d0fee 0xff6120804b0052)))) (q (q (q (w 0x121c18981090191 0xff401a83cd091a 0x10bc02f88d505c6 0x1e24069816d02d2) (w 0xa41c1881f0482 0x9060df8a4d0096 0xc7c19d82e10fed 0x18c4148675124e)) (q (w 0x90401780650f12 0xe0c0df8a4d02d2 0x325c40d804b0052 0x5a403287891792) (w 0x293402580290706 0xb86120802f037e 0x34c3c480650145 0xbc0df802905c2))) (q (q (w 0x9ec54742418482 0x1ae4351843f056e 0x96410b81e90d1e 0x12e41d383a30636) (w 0x24042938529097e 0x18c01b87f71052 0x25c3c4838d05e2 0x5b40b484e300ca)) (q (w 0x8409b80f9019e 0x202c3c3881d01b6 0x6fc3e48093124e 0xe0c21b8c971036) (w 0x24e120804b0052 0x6fc0b480970221 0x90402580290706 0x1ec46a40298126)))))) (q (q (q (q (q (w 0x29dc01480cf0102 0x24e39280298482 0x193209bc4470a51 0x2f6c3284217867a) (w 0x249c50042418c96 0x1d1c194809284b3 0x10ec2028ae88127 0x31fc3d7427b8872)) (q (w 0x1a1215bc97b006e 0x176c30d42e185ea 0xcf62ec88b485eb 0xade0258393056d) (w 0xe0e31e89010c89 0x249c3fb890112c1 0x70c29a43fd8c7a 0x10be2bd8382884f))) (q (q (w 0x1c0a21bc32b14d9 0x262a014c02912a2 0x2c842e6878914e6 0x15042a389270656) (w 0x20944bd87f7006e 0x1c0a326c7c9056e 0x25ec3fb89270d8a 0xd6c53c46758096)) (q (w 0xadc41285470cea 0x312418f864d1052 0xadc412864d1052 0xdc217464d8a8e) (w 0x20a44808bed08fe 0xdc15b8825124e 0x24a217c97b0fee 0x249c1d283a706fa)))) (q (q (q (w 0xc2c1b140938f92 0x193421785850ca2 0xe9e15b88250a8e 0x1fda1c1cbed0705) (w 0x10be025838d11f2 0x25ec5dc82590fed 0xa7421785e31042 0x1ebc15b88250c02)) (q (w 0xe0a12cc3a7044e 0x9642c288290af6 0x9664bd82b7104a 0x20841c1c5e30c35) (w 0x96611387af04b2 0x9641d3c38d006d 0xd7c26e42598096 0x314236442f8c2e))) (q (q (w 0x133223fc48709a6 0x1d1a269c65f0b3e 0x1f2449383fd0052 0x12c1c987af0fee) (w 0xeac643861a8053 0xe4c3d7802902b2 0xe9c3e48927072a 0x24043fb88290096)) (q (w 0xe9c1c1402992f6 0xadc014891f0096 0x2292014c04b17ae 0x1edc3d743ab8bc6) (w 0x208c02583a7044e 0x20842a1850a87fb 0xff4113802904b2 0x7dc04982d48c2f))))) (q (q (q (q (w 0xa7402583a703e6 0x24e4bd87f7044e 0x81c1ca81410509 0x20941ad829d0bc6) (w 0x150c11085728283 0xa412c88210c2e 0x24c0a0425987fa 0x1f2412c804b056e)) (q (w 0x2092049c2270f5e 0x24c01482b70c02 0x24e33587748053 0x261c1aa85bd173d) (w 0x12c435d414186ea 0x228c3ed4227895e 0xade1b6865e84b3 0x54a16ac391006d))) (q (q (w 0x3f20a9c0cd08f2 0x3340a98477012a 0x3365aa84ca812b 0x1fe207ec18b13a9) (w 0x13bc3a84153905e 0x1fcc19587dc86b7 0x20d409587ee87fb 0x11e666187fa88ef)) (q (w 0xd4230bcb010ed1 0x19b417a45c58b8a 0x193625b8b8e85eb 0x2af413385b1049d) (w 0x1dc4a1424f8536 0x19d62ee88b484cf 0x1a3e1c786858006 0x1bb4271852d082d)))) (q (q (q (w 0x17644338245106e 0xffc34780370c36 0x109c49b44178872 0x12cc1d18735108a) (w 0x6c1a6832b096e 0xa6a351c807006e 0xac2c883111606 0x17fc53c83610c9e)) (q (w 0xa7418f87350c02 0xdb445f88c91882 0xe64351886f078e 0xd3442b8037100e) (w 0x10ec00d8175092a 0x81c2f185648623 0x31242bd8861069b 0x294a1b0c345176e))) (q (q (w 0x17fc3aa88370b7a 0x14b413f83b3143a 0xf1c1b088ad0a6a 0xe3c00187d910ae) (w 0x15960e7853486c3 0x12dc2598735108a 0x21ba1b0c36110de 0x19bc4228a170cd6)) (q (w 0x172c248436186c2 0x1a8e25985268923 0xe543f8801b1191 0x201c3ec832b006e) (w 0x120c2c146c58722 0x2b4c1b682b70cb6 0x232419086910dca 0x22fc14e829f0546))))))) (q (q (q (q (q (w 0xc00d879f10aa 0xdc3f887d9072e 0xe543628391100e 0xa7c578886a853f) (w 0xc1ca87f10036 0xa7e1c88807072e 0xdc00d86b10749 0x6c45f42a38736)) (q (w 0x1c440428416856f 0xa8c15482b50f7e 0xa8e3f8829f0ee6 0x10e421d802b049d) (w 0xb1404286010bfe 0xe6c01b87b68057 0x1dcc00d8aee849f 0xac00187f1053e))) (q (q (w 0x1802154c2a310d6 0x151c2b4841798de 0x1fc400d8cd514ba 0x219a241cc690056) (w 0xaa441b8483049e 0xa8c435802b0006 0xcac624886e849f 0x6c46482a9863e)) (q (w 0xdc58d839b006e 0x1fc43ec886b0736 0x9242dd44838546 0x16bc14d46918826) (w 0x15bc2b482b7053a 0xc4424f429b8a8e 0xf3c3ec839b01ce 0xade14f87730876)))) (q (q (q (w 0xf34477851d0e69 0x209c1ef83d30d9e 0xa6c5508691056e 0xdc42b87d90876) (w 0x120c151886b0736 0xa14dc01b0fe2 0x6c14d82b79426 0xa6e3f8824f0e22)) (q (w 0xade3f8801b056d 0x2cbc1e385911859 0x21bc2a386510c9e 0x232418f832b0552) (w 0xadc14b87d91902 0x93c38884830536 0xdc3f8801b10ae 0x93e151886b0736))) (q (q (w 0x21ba14dc0e70941 0x19b4335886b142e 0x3741988ada8547 0x73c53c873510de) (w 0xdd408e85350766 0x21ac430827f0eaa 0x1dcc30d85dd0bc6 0xe3c00187d9053e)) (q (w 0xa8c3f8824f100e 0xe3c6578002839f 0x201c0e788450cde 0x1b0435042a3849e) (w 0x178c4338861081e 0x1d5430d88570bc2 0x46c095811d106e 0x1bda154c29f0ee6))))) (q (q (w 0xf3c1ee882706c2 0xade3ec829f0ee6 0x178c4308cb1086a 0xc33782a90c36) (w 0x297441b42a9871e 0x219c43082b70552 0xa8c30d85e10bc6 0xc0e788450cde)) (w 0x1fc41278807071e 0x39f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,16241279009),(14,132506654941382),(20,1753174),(21,132503634829457),(27,1572993),(29,38689795628726338678358048),(30,12953460790),(33,14430126281),(37,14362820694),(38,1094506661450473502),(42,8855279415932480438384),(43,1121528814071611596),(49,9187293788211378331784),(53,720663361889681547),(55,4243161012352741466143),(63,6494042131851751071879),(73,136350046101534),(74,1724210338838841928596792335843345),(79,18278913346428877290350811951474761742),(87,16617236399593237087901235419493253126),(88,282270278373146871828672757766),(91,8117414157133615882380),(101,6678437513345541177480),(102,968356389431500826),(108,64078972100324597892792456),(111,9187564039925564448897),(113,117570471175457090184601610),(122,1121528813870399654),(126,4722659249284775665693),(131,58035301944678819339698207),(134,136904701649097),(145,117570471193471488694116358),(155,4722875442960026304529),(158,1026944423521681565),(160,71031844963476576470802458),(161,73450766964291902170104012),(162,1040455773166354566),(166,981886983952629915),(167,131952066560058),(169,8043645194137707954209),(170,716156463526002742),(172,117658348617751),(174,133053792796782),(175,6789163015433339699345),(176,133605361377481),(179,121508719665298),(187,247720522044088342),(189,1035930179346415677),(191,614088687900872197106937569428),(195,864778000343957537),(207,711654513232846881),(209,864776900026572833),(212,1008911879848984609),(220,8965554519018503102495),(221,4243142982560129671193),(231,16241868914),(239,91819019944070),(240,94018043199622),(241,968360791505035410),(242,124804368777350),(244,14905419600110310195234),(245,92918531571846),(246,95117554827398),(247,99515601338502),(254,4243188036150737166358),(260,10847144907794660253702),(261,9187573052624927580329),(263,1040455773166362759),(264,95668787273862),(265,74962293200719305290121384),(267,1121529913448865973),(271,5903674262249538740366),(273,136904701657257),(275,123314123386405015691821122),(282,1058470171944370350),(286,10994736874783114616842),(288,1121523863450353816),(290,15772377230),(293,1058470170803527819),(294,837765199746654346),(296,963853886832238615),(299,59927343505434),(300,1116955935680987190),(301,9135411188751258165245873797788206449078548275226),(303,136352327991353),(304,129206173704365),(307,4169428061659701960721),(309,56826044448500371395133588),(310,136905372786861),(311,4462605538907061055616509398958228),(317,1040456872946729102),(319,15101075613),(320,4058549434985549766694),(325,436899197002973215),(326,71032730817074664121368737),(327,614091710584585831724839837896),(328,11879637135),(333,391858252256043039),(335,16241647730),(343,123616834470152191827386402),(344,4722659247084745785361),(345,1163339),(360,132506654679185),(362,1302657),(367,2312442299146564760276648040136722),(368,2312442301262406305528384630046738),(373,102266662445202),(374,133053390684339),(375,134704335896755),(378,925799),(380,716158662817660982),(382,21270082103994065810871279140353933378),(384,34760712756848120325087279),(386,1103507265045233832),(395,544998783004975163),(402,123617129618052973334986786),(406,127008291610829),(414,925803),(417,4243021385370123362333),(422,468430990793433135),(423,1121528812594921645),(428,127008022544518),(429,1053928081825964123),(430,103916332540050),(433,136905574195431),(443,15089887047995372142626),(449,8590778415),(463,15100780689),(464,8892109854235006476430),(467,1532033),(469,463901001410535466),(474,131957100691567),(480,14794739153262386675778),(483,136905439977673),(485,792727004046802990),(488,1468229558448218118),(491,1103507267864068296),(492,1089992620221554834),(502,891353100192628361903986769958),(504,15101075633),(510,9150449853946866901047),(512,1035951066040360999),(513,32039338462682140754927626),(522,1058466323049701515),(523,1085495057907671072),(528,945853786403807286),(531,15100780697),(533,134706416558269),(535,9039999091788108751027),(536,72544293924472767756083348),(539,544971293066715168),(545,15772262542),(552,136904768495777),(553,12470404365078758055954),(554,282280555275775397087943393298),(555,12470512453668838203410),(571,8855419042361449373723),(572,8265006119717513207839),(574,74959230563730791508213790),(575,121510397894811),(576,53332220059677),(578,1040451924875460755),(581,7859263322892843270280),(583,1085497268340605103),(584,75264524660125465250005197),(585,53332421525578),(587,517964540790104138),(588,14429708423),(589,48384350765126),(590,48384350765078),(591,48384350666774),(592,47834259308566),(595,66496823753066854013345931),(598,8855274904080005603375),(612,50583642456138),(613,50583642456090),(614,50583642390554),(615,409872651033993247),(617,38689721886788240881975322),(618,990912328974688403),(619,129204025663563),(620,1094495670428688586),(642,1026944424931295389),(643,125359426699421),(644,4543799557155107736773363735101585),(645,1044962122310992040),(646,508960090112655377),(649,544997684567400496),(650,614090799757528876717321748497),(651,544971292731113504),(652,75264524642039038728429600),(653,9187577560621528006842),(657,133605092827283),(658,132506856521931),(659,576514084792107040),(660,576514084792041504),(661,576514084523606048),(667,8966135553199758000274),(670,194620672491619),(671,194621209395299),(672,16242262243),(674,15705358563),(675,16242229475),(676,136355885326525),(678,1116978473857392668),(688,1116976276444995638),(690,15101075609),(694,544998783004925981),(696,1040455772025503878),(703,1044962120431968425),(704,13282160193960348811304),(705,13724918087124272185396),(710,35738154893344),(713,1085494518957547689),(714,1080993112984207494),(715,127007150432391),(716,639561180704817178),(717,1117024664621220008),(721,38689574245281104958677018),(723,127008022585482),(725,4058765635257266298927),(731,133605092483219),(735,58034047669667897658761280),(737,10597147012494286574803678717766713693091251159074),(738,38689906372251620743798834),(740,13429734148749316948012),(743,116010960453811),(745,38688024552121536008626193),(746,130307833176236),(747,131957301805228),(754,9150670556728431042760),(759,316949224232501751111798423584),(760,9150675063626660593879),(761,129207314423967),(762,55919313131750608111542412),(766,130307900334278),(771,136129065463174158265326177157794008154129),(779,67705675501939922743779378),(781,1048686),(787,134705946779861),(789,15771885707),(790,32439284441130),(795,136355885498580),(796,136905372795049),(797,136355885252788),(803,544999333096521784),(806,544983388365709337),(809,133051645313120),(810,1094495670428213395),(816,15052993577442286829634),(818,74960485050441682538389526),(819,8633760840166997958711),(820,14429577351),(824,8855274888140710928435),(825,8892389092256384262289),(826,925743),(831,14351864145614343323654),(832,544999333096251417),(833,14315123789751604543522),(834,1425521),(835,1117012562409168989),(836,123615100291544634567647238),(837,15089887040847405711394),(838,14499591230488700059682),(839,1581169),(840,129207784300683),(841,1085496717980950733),(842,3187043),(843,120960977158283),(844,3186983),(846,2150183021712667094620374800023562),(847,3350827),(848,8412701696994047139994),(849,4722911471757045719072),(850,7563957791726800871560),(851,136905372475561),(852,1117015863091470423),(853,2434136759790973803798492227059736),(855,80273610948675),(857,3187015),(858,436896998114123801),(859,1163335),(860,14942313105852063088706),(861,15052993570294320398402),(862,116009685147786),(863,1099011914909573335),(864,15503802569),(865,14429634695),(867,3187027),(868,3318099),(869,711649014735487006),(870,1035908187906162790),(871,1089951383434608754),(872,1080944184179867760),(875,8412584596254762442891),(877,1121530463943221474),(880,47153494035810483368894497),(881,1116972981198831736),(885,1053922586415644778),(886,414381198463688735),(887,53332421574688),(889,711654512695713825),(891,396364600662482975),(892,436899197540114464),(909,684627416971264024),(925,517964540790104090),(926,16644964481),(934,414381199000559647),(940,136349642924089),(941,58034268949511095273652254),(955,4722803382066648178717),(956,94012271190066),(957,80273610948662),(959,837749804301860922),(961,2028404386284037923462673126735878),(962,1085497268072095913),(964,963869287847886934),(966,981864992377716826),(967,80274080784430),(968,1008893188151312417),(970,136905372278937),(972,4464548950739654205471),(974,8634085138376321482785),(976,1094503917571096746),(978,133605831188693),(980,8265123235304366096417),(981,129206240100406),(984,13624721547),(985,1089970077414260850),(986,136904701190297),(987,8590811183),(988,66524815990816),(989,50581897388064),(990,117269494144196338226946082),(992,436899197540114461),(999,129208120205513),(1008,8634085111984552419361),(1036,981902372550991895),(1080,8043618172539943665722),(1081,1572974),(1082,1080969473349263407),(1083,14430126151),(1084,131956831797359),(1085,4058499894839557218321),(1086,4722659247634904252433),(1087,4058747620858488348719),(1088,9150621011629736509529),(1089,4722659249284238778385),(1090,6420237140058287759494),(1091,13557424273),(1092,4722875425365424341009),(1093,436899197137412125),(1094,8264979067335235330075),(1095,1094503917638443206),(1096,136904701657289),(1097,4722803380417380745247),(1098,8486484160886587252763),(1099,544971292731129894),(1100,129207382008018),(1101,50032745603101),(1102,13288792199),(1103,1026919683100868776),(1104,1026937276897755275),(1105,66528171753532),(1107,4464621008333423632416),(1108,8855419025868775497821),(1109,8855301932278463569979),(1110,8929233021562488823895),(1111,59822440080460974918917804697818824742),(1112,118210990121095),(1113,851283145185796150),(1115,67707778714526292569571424),(1116,4722659249833927499793),(1117,98416425255046),(1118,1008911880251637793),(1119,35738087718944),(1120,1094477525801844870),(1121,136355885252793),(1122,4464621033075656671270),(1123,102266997989522),(1125,8634085138375918829601),(1126,725165861937872960),(1127,8892398125847945208020),(1128,12952387614),(1129,7121294485151041167390),(1131,4722803382616404000799),(1132,69823804902845401920643094),(1133,111606940524626),(1134,707150362641645626),(1135,864771402066083904),(1136,1008886590141939808),(1137,544971292999614496),(1138,15503909066),(1139,9135411181945610826827106039788705323514941792290),(1140,15503450247),(1141,8670987639222433071242),(1142,896276805899272230),(1143,118211795427475),(1144,120410617782426),(1145,136905439903956),(1146,1049465171377447046),(1147,1117024664621220021),(1148,901185),(1149,132506856267918),(1150,981838050986737696),(1151,517946396431925270),(1153,1117015867252219958),(1154,9187347831406638301320),(1155,1117015865775882297),(1156,14315123807345938333762),(1157,1094498968359354514),(1158,16309330098),(1159,4243246591743059877926),(1160,1053965465556934752),(1161,864778549428609088),(1162,15101173963),(1163,1094504467595583658),(1164,74959267578856266007511130),(1165,4722659247085215539225),(1166,1121529913046376658),(1168,16644833409),(1169,136355549806721),(1170,436884902009765920),(1171,14362001441),(1172,131951596937240),(1173,891808394335355014),(1174,1121529914053157045),(1175,544998783004975133),(1176,129206375014545),(1177,129207784546474),(1178,1080992564033478686),(1180,1008889889078911009),(1181,1121466682133938233),(1182,75264524651112766155096154),(1183,15369691238),(1184,127008760782983),(1186,1094498968963571890),(1187,8966135553749580988562),(1188,544992183451983894),(1189,1058470171004756141),(1190,98967590600758),(1191,16174620839),(1193,16711983288),(1194,131957100232815),(1195,13490184327),(1196,1053965469784858720),(1197,53332421459994),(1198,66528171720760),(1199,15503310983),(1200,35737886261277),(1201,71032730726999372837544074),(1202,74962034730089907481411631),(1203,8486150854381987700785),(1204,33249260316405307319509009),(1205,517946946456313882),(1206,517946396431867933),(1207,91812912316438),(1208,62129588420650),(1209,132502963200105),(1210,7084382987553988771984),(1211,14698004619),(1212,517963990832963606),(1214,522480785270726711),(1215,905332389169143944),(1216,38689795687284131097862161),(1217,7932820611757857931399),(1218,16175112368),(1219,576520132105822237),(1220,12027777075204449492998),(1221,132506654736553),(1222,1049409090042626104),(1223,837748149664858128),(1224,1116979576859156510),(1225,9150639008432972570679),(1226,15100747921),(1227,10134601863),(1228,5839020054),(1229,66528171671602),(1230,247607957310063223079140941863),(1231,8892199937224012447774),(1232,127008761372838),(1233,15504023726),(1234,94012271190042),(1235,544971292999606304),(1236,292766414727798813),(1237,1008927826727501980),(1238,15100797073),(1239,8043645160598039691296),(1240,1008911880251736097),(1241,797207507151290400),(1242,1116976274834137143),(1243,9150639005139001606187),(1244,6789122481387425939603),(1245,463901551636111382),(1246,4722911482202070376473),(1247,15503909074),(1248,517946396431958042),(1249,4058747597217444741134),(1250,50033282244637),(1251,129207784136843),(1252,8855274911783164182555),(1253,129207314727054),(1254,129207784038539),(1255,1085496717980688557),(1257,837768498281513018),(1258,4722659249284775673885),(1259,522480784801194034),(1260,517946396499173414),(1261,15503909014),(1262,7084261359569871495198),(1263,7859263336087452590230),(1264,517967838720778295),(1265,463901001410535438),(1266,252231819058208793),(1267,517946396499173398),(1268,35737886392352),(1269,1094498968695095482),(1270,5903674262249538699403),(1271,8043645193034236903457),(1272,7584096303),(1273,53198639728297634660753543),(1274,60479649619999),(1275,810742502202261534),(1276,129207784521867),(1277,864790096045736000),(1278,5829873738865827004446),(1279,11744493598),(1281,129207314825370),(1282,968389380619354264),(1283,1080959577744744497),(1284,102266662445195),(1285,4722659242686095269905),(1286,133605495578802),(1287,15503794318),(1288,14430052502),(1290,132505983885488),(1291,1121528813466951794),(1292,1094495120404332698),(1293,1269899),(1294,1026944424931451080),(1295,864776894657568827),(1296,13557424287),(1297,14430060745),(1298,120410952876179),(1299,1121528814071767261),(1300,1117026313418776754),(1301,968391031161798803),(1302,1080990361922691111),(1303,9150670557827942875336),(1304,4280162589091381600311),(1305,120960977551507),(1306,986406529518493846),(1307,8412710711340396249223),(1308,16107962497),(1309,56220363783333575288897568),(1310,118207903088787),(1311,4243165518152532746269),(1312,125359426855112),(1313,3813551096499689358700880822673548),(1314,8121073761),(1315,8855148803289835233310),(1316,463901001544753174),(1317,522480785270988887),(1319,8117553791805231087658),(1320,1117026313418997970),(1322,891800697821118603),(1323,133605361377430),(1324,133605831123122),(1325,1094498968963555482),(1326,15772377286),(1327,16712106153),(1328,35738087735338),(1329,35738087735322),(1330,63778184716348),(1331,7382769755),(1332,1099011915513651410),(1333,32438411845661),(1335,7583834159),(1336,7382769729),(1338,109412682498185),(1340,136905372786864),(1341,5050921699085469258634026959601832),(1342,8891875626916033855513),(1343,1085496168627863773),(1344,436896997308817433),(1345,711654513233231905),(1346,127008023134358),(1347,1058466873409249419),(1348,1094498968695120058),(1349,869298643206905910),(1350,13288857745),(1351,991342),(1352,436884901942722585),(1353,1094503917571063974),(1354,9150593953745940783137),(1355,15772434571),(1356,4722803382067185049629),(1357,1080983764786307162),(1358,436899197539835921),(1359,1094503917638443174),(1360,132506923581645),(1361,297140974714950986839901093940),(1362,8966198612941531087050),(1363,15503999111),(1364,409860555399315487),(1365,55616491349509745386070151),(1366,1008893182312103969),(1367,136905372541104),(1368,136905372827879),(1369,73450582456301171074187318),(1370,576523980329410589),(1372,32040223946946570214768650),(1373,1058472916629209118),(1374,1400971),(1375,14429593735),(1376,1302574),(1377,129758144315531),(1378,50031738896413),(1379,1121529364297343187),(1380,1654855),(1381,409863304178450463),(1382,1654919),(1383,995415378779332754),(1384,53332488683552),(1386,544755278406032920444406988938),(1387,126458200146120),(1388,544988887132012576),(1389,316930786121319602328380325910),(1390,15906644173),(1391,103907808591898),(1392,73448811158990298909474842),(1393,85222285688886),(1395,869296444452053046),(1397,127008761045127),(1398,436884901942657056),(1399,3357600187829664874527),(1400,508942495980576800),(1401,1049431081818857606),(1402,126458535788749),(1403,118211594117267),(1404,544999334170386520),(1405,7416311777694326096007),(1406,95668787273871),(1407,127006881923171),(1408,391843957598208031),(1409,1067478468093370536),(1410,436899747497394202),(1411,63777848959036),(1412,711654512695975969),(1413,14361845782),(1414,128657491853510),(1416,132506856521932),(1417,8892344073305158189212),(1418,1581102),(1419,101709188128800),(1420,121510666248348),(1422,1022377595801264170),(1423,968389379210018962),(1425,490925348692049965),(1426,136905372336297),(1427,9187564044875917459677),(1428,1085496716369961130),(1429,136903493427381),(1430,1121529363693338845),(1431,1085496717980590253),(1432,4243016880121228550169),(1433,1080993118353596618),(1434,133605831221461),(1436,14430027799),(1437,134705409056850),(1438,277331515939597768003812868140),(1439,21270000969403286584138252188721414210),(1440,517963990765748250),(1442,7416311777694326096017),(1443,7416460396482029322385),(1444,9187564041576040202424),(1445,15101075601),(1447,127008761372846),(1449,123709823656093),(1451,16711614581),(1452,517963988886544413),(1453,1121528814205984944),(1454,436899747228819481),(1455,124802287943730),(1456,5903674262249740066952),(1457,4243192539750297198647),(1458,1089990971021230278),(1459,1026919682631073959),(1461,277331515939561726010775109666),(1462,1085494518957547718),(1463,990912328639144093),(1464,13060817284972170494002),(1465,127008023060630),(1466,132506990485703),(1467,132506721984657),(1468,74962366992199753001500882),(1469,1094504467595583690),(1471,1094495119531794579),(1472,576524530152382523),(1473,1085496717511073962),(1474,132506856513737),(1475,1058466873409495179),(1476,981871586695684126),(1477,896308694488260742),(1478,127008761258150),(1480,127008022642823),(1481,4722803382617142657056),(1482,8929291605748087439565),(1483,66528238829624),(1484,517963990832963654),(1485,1085473625149415478),(1486,1090000317943005270),(1488,1117026313418735794),(1489,1026942225773822109),(1490,1121528812595060909),(1492,136905372278929),(1493,129207314538641),(1494,869293696008462390),(1495,9187568552323835527389),(1496,132506923630797),(1498,123709756276893),(1499,136904768495769),(1500,1121528813870399662),(1501,132506923385005),(1502,111606604980306),(1503,134706416484541),(1504,7084234306634415071249),(1507,32438948716573),(1509,544998782937817117),(1510,66496823744058005491163275),(1511,9187573055923731357870),(1512,120406858768467),(1513,7084252339176946802713),(1514,66498041368780108440174737),(1515,1531950),(1516,8707921672960638042284),(1518,1080990366889271354),(1519,53199119357155448965939336),(1520,136905573703833),(1521,58034195243617188531666975),(1522,133605092409491),(1523,1080993118353195178),(1524,1116991675178483832),(1525,1080990369439408224),(1527,711653963477475462),(1528,1085496716437094571),(1530,1761415),(1531,102266997989527),(1532,109407246106646),(1533,517963990765395997),(1534,8928926755893818097696),(1535,9150675030637351862389),(1536,124806650757288),(1537,132506654875817),(1538,134706416476340),(1539,1090003059340124272),(1540,1117012564825276509),(1541,136347294523446),(1542,133605361377415),(1543,4243161012903638130719),(1544,9150296692529155244062),(1545,8892357563211104788625),(1546,1058472370967855304),(1547,1040418382992457758),(1548,13288743051),(1549,6789108968389319221393),(1550,1053941280395296874),(1551,896279553872953431),(1552,128658296397871),(1553,981870484633411611),(1554,9187564043226314031272),(1555,4058499894839288782865),(1557,15369650290),(1559,1008905284121591904),(1560,711654509138894875),(1561,720663361889681553),(1562,4243142982560129671199),(1563,810742502202146832),(1564,1035926881885814886),(1565,136905506693301),(1566,391843957598109727),(1567,968389380619190406),(1568,4722659249834464370713),(1569,968367938397724810),(1571,914293952449568855),(1572,136905372786872),(1573,522479686631522353),(1574,15100797081),(1575,2040037),(1576,48362678168397189192204428),(1577,1116971876787626000),(1578,1080949679992610877),(1579,66497856833787026402918545),(1580,914281307998478367),(1581,56825306493165181198278795),(1582,8855419025868774957083),(1583,15503335559),(1584,129207382007955),(1585,8560329705971848167591),(1586,57128534099272615930732680),(1587,15772377223),(1588,14698029195),(1589,1843233),(1590,123314123386407213708361757),(1591,97311141617696),(1592,1085497256930926624),(1593,1121530463808970936),(1594,1058466323049455763),(1595,35738087784480),(1596,16712007737),(1597,33549868457832127775588374),(1598,284759759937130980629597642778),(1599,8590860335),(1600,132506923409578),(1601,711631420401696798),(1602,132506990272685),(1603,4095429416182511689750),(1604,544988887333396512),(1606,1094506666081501295),(1607,837719562094108699),(1608,74054565611136138632970388),(1609,55617266144289887205113992),(1611,123705595469969),(1613,69521130730605173451858054),(1614,136905506594969),(1616,9150395803062139101241),(1617,810742502202245148),(1618,1080962878159519856),(1619,70728027219221609805037674),(1620,1053962166686457949),(1621,8670996659617572389034),(1622,65893541236683935987531798),(1624,111606940524570),(1625,6862891410292029530143),(1627,8892353066758370107560),(1628,129207985717422),(1629,74962256293718159831400582),(1630,73450656238788712510881960),(1631,8855491099955487432747),(1632,1008893188419747873),(1634,711652310518341665),(1635,981883686357368922),(1636,1116978477548707933),(1637,5829855727767865974814),(1638,869293696008462448),(1640,869295894763380881),(1642,8670987648568281907338),(1643,8043649714780571410522),(1644,9150422816962517073970),(1645,8855139778499065561119),(1646,8670987639219748421766),(1647,8855401009271242760281),(1648,7896044216647773003834),(1649,4722659247634904244241),(1651,8855148809893817745441),(1652,67706967192906584519057504),(1655,8634040080387332194393),(1656,8486484144393913065499),(1657,9150593984536695742522),(1659,73148129640476875603099762),(1660,1053968769125048378),(1661,1053968771272532058),(1662,8264843959342521901081),(1663,1062978718233141423),(1664,74961665921321318558793817),(1665,129207313866835),(1666,9150666047630171045977),(1667,981871590654828571),(1669,1117024664419237999),(1671,864778000075071521),(1672,8855473063568490938479),(1674,1080993118353580179),(1675,8412701696994047139979),(1676,15771771019),(1677,55616380669045303061651592),(1678,56825306493165181198278796),(1680,8486367051903113371681),(1681,58034269170230913495998497),(1683,1053968769527701568),(1684,8634112134683976319087),(1685,1117026308049682566),(1686,7416487435122425118868),(1687,864776896872423488),(1688,1053968767246000158),(1689,133605830647955),(1691,8965554519018838646815),(1693,73148683042790293212610695),(1698,118211661611159),(1699,133605092925590),(1704,1974501),(1705,680106769611423799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73a127c40f13f1 0xa7c3b942a3871a 0xaa60df8b44853f 0x138215bc1cb0155) (w 0x227a188c4df1356 0x64c3974361857a 0x11e2241c76d107e 0x343c39487690322)) (q (w 0x149c5e8849c88f3 0x14140e385308a3b 0x16be65687f68adf 0x1d3c385837d1171) (w 0x210a358c0371002 0x31541d246c599be 0x2e243b446e5900a 0x1c962ee88428e07))) (q (q (w 0x1f8a123c2470b69 0x14423a3c7ef1476 0x19ac5f44511891a 0x1d343048a648ee7) (w 0x1e1e273812b06a6 0x1b3a3cfc0850875 0x2c0a3d7c1470292 0x12cc32347c98aae)) (q (w 0x206e60c892a8fe3 0x20861668341076d 0x1d0c3b081890dfd 0x37c01b46f38de6) (w 0x72e0e5882081bf 0x4da253c1b1094d 0x176c46241378cf2 0x20a62168b949043)))) (q (q (q (w 0x28ba417cd5114fd 0x313c59648a59aa2 0x22e62f189c2916b 0x1a7233dc67b1111) (w 0x31c254469d83b2 0x23160df89f29113 0x171240dc0051035 0xdc37245c58cc6)) (q (w 0xee33e803a8dcb 0x25233ec1bf18a1 0x19dc2f740958336 0x19de1ce88e68bdf) (w 0x23261cd80370749 0x222246ac1950cf5 0x19e44c04889817e 0xd0419d80088cf3))) (q (q (w 0x24064ee875c91cf 0x1d3248fc4490535 0x19ac3894937889e 0x254633587f29287) (w 0x1d9c3ba844f1335 0x2606336875292f7 0x13e426f88dd0e81 0x1ca246ec4c509c6)) (q (w 0x5ca4d5c19f19fa 0x1260a8814d0092 0x1fca0a6c26f02d9 0x1d7a137c721066e) (w 0x282412643378eb6 0x11a417486208eb7 0x274602781509387 0x20224eec66f0ed1))))) (q (q (q (q (w 0x24043ba49f3952a 0xff61fe87c293f3 0x1f5c402832b10d9 0x28264f1876c9403) (w 0x284e38b83291521 0x1d843b882b50de9 0x3ac68d4337866e 0xdb41be8740945f)) (q (w 0x126024816c9477 0x13821b0c2bf06c1 0x237a1ecc4df07b2 0x91454380251466) (w 0x34bc3fc8a5d081e 0x2ae2526c4e309ce 0x1f242dd4a538832 0x104468b47c98b66))) (q (q (w 0x2940df8a7494cb 0xf5c29640a5814e 0x16145d88363021a 0x20142ed880087af) (w 0x1fec0d0870694db 0x2bda0d0c1a30e96 0x88c3e441a388ca 0xafc59242238a86)) (q (w 0x29ce31886da857f 0x144c3ed4a778f92 0x104129869c8a27 0x96a020c35306a2) (w 0x1ec4511425b87de 0xe3c23c47b187a6 0x2a1e0178bde94ff 0xa548c5e310e5)))) (q (q (q (w 0x26343004a9594de 0x2ade2f18bd6931b 0xa4b3c5db12cd 0xcec1db4ad38526) (w 0x1fbc2ec87ec95cb 0x45c184811095d3 0x47c61887408613 0x1bea08fcc230fc6)) (q (w 0x1c12581c7c5032a 0x1f2a382c7f9032a 0x62c3a94b0f991e 0x37c4c04b1b8ee2) (w 0x10ec02983589643 0x149a1accbf511ca 0xe941d1852904b6 0x18141e3425b86d6))) (q (q (w 0x1ef414086828747 0x1242140c321064e 0x2abc1e643a58792 0x2cb62a18d328923) (w 0x2cde22d8c3f14b1 0x1c8a5a1cc03196d 0x2d1638a8729034a 0x1f320cec19d0e95)) (q (w 0xfcc05746178c2e 0x11a42a38aa0815f 0x2af40f08c430952 0x101c4728acd0b72) (w 0x41c3fc43f38b96 0x112422c824b0ec2 0x12a42a388df1226 0xf345268d4711de)))))) (q (q (q (q (q (w 0x41e36187ff07e6 0x14c2198a2b11bd 0xfcc1e686c3020e 0xe0c00141078ffe) (w 0x3c446f808907e7 0x200401b810701d6 0x3ac07888de820f 0x21fe2f1887e9457)) (q (w 0x16ec3e280030a72 0x1d0c4c387dd0726 0x16f4296850709c6 0xf3c3ff80370b72) (w 0x29364728801086a 0x1c414b88b90005 0x8cc47288010872 0x280a45cc7c5149a))) (q (q (w 0x2936489846b027e 0x20042f1808d0005 0x8c0128a9310e6 0x9614d87c48047) (w 0x280c027813511bd 0xf3c0124b4d8046 0x2d34224802594ba 0x1d825a6ca4d0ec2)) (q (w 0x13842248a4d004a 0x11ac501402580a6 0x96011802511be 0x226427180370281) (w 0x11ac0a387dd081e 0x9408d804f11be 0x960118b4d0e86 0x943fb84651405)))) (q (q (q (w 0x13c0d188de8283 0x943fb80230282 0xdc1c983f2804b 0x68e29185068283) (w 0xa4c2488a150299 0x1a04404862f0c62 0x1ffc0d187fb03aa 0x68e04286230e46)) (q (w 0x1104222809508a9 0x25609587771116 0x74c04a85350ff5 0x21437f81a30e86) (w 0x12543fe80370c0a 0x1fe43ee8723015a 0x29b40018761004a 0x1f140a0861b0bc6))) (q (q (w 0x28ac45d80b50c3e 0x200401b80db01e6 0x12a401188df08d2 0x25601188df08d2) (w 0x237c04a80bd17c9 0x2d60118089012b 0x20120a0ca231171 0x2d400185e30cf2)) (q (w 0x2c7a0d1c6ff1002 0x1ffc1e6845b020e 0x1fec0d18c811446 0x14c2dc85bd0282) (w 0x8c04888850016 0x1ec04a4053816a 0x3092011c02300a6 0x14e07a8b5b0442))))) (q (q (q (q (w 0x2bca04ac3831001 0x6543b840b58462 0x1d72083c8050e1e 0x109c5e041419606) (w 0x109c37841a38dfe 0x68e0d18191032a 0x60a149c6251461 0x2b621c1c07d01da)) (q (w 0xdc04a43f38966 0x2154525881c812b 0x152e2a8854b105a 0x1d9a24dc4b30935) (w 0x21e443946798e0a 0x1dde20388ea8e0b 0x1fde3f28af11085 0x265a02bcaf500ad))) (q (q (w 0x2bbc41847ff8042 0x10b40b7481d8eda 0x2b0a034c06904ea 0x2f450142758826) (w 0x10b430148558182 0x18455e805a8c07 0x16e03d8a1b0812 0xa6a030c3cf1501)) (q (w 0x8c42cd4409879e 0x19042e1423187f6 0x197a1fdc333066a 0x187a2e1c66f0bd6) (w 0x31da2a4c35d0a92 0x1e40c145eb84be 0x2e346554641825e 0x242a442c1ff0466)))) (q (q (q (w 0x200a45cc5710946 0x3d24cbc70d056a 0x15ca50acb671802 0x8cc1ab4a4b98c6) (w 0x2a061ee8358949b 0x146e22d862f0a35 0x2af62098a23079a 0x2eec2ff8cff0499)) (q (w 0x2b0e64084070b96 0x190231cc5910c71 0xe1c00746418362 0x15a44f54af3870a) (w 0x15a44e14af5894a 0x73a57ac4a515ea 0x1edc4334b038726 0x27e04f887a963f))) (q (q (w 0x2d362078c6719ed 0x31a429384e3163e 0x201c0d580370f7e 0x2d4639a84c30546) (w 0x15ec43083cf0699 0x280c5888b27094a 0x1f6426a846711e2 0x31a455f86cf0f5e)) (q (w 0x21ac43787bf10ae 0x209a1a6cb510d0a 0x201c39a834d16ba 0x2c7a1a6c1cf0546) (w 0x13563df82a3006e 0x13540e78b871699 0x5720e7c34d09c6 0x22b45ce415d8546))))))) (q (q (q (q (q (q (w 0x219c43085270a3e 0x139c0ae85e10bc6 0x1cd40d580370f7e 0x73c41b82a3100e) (w 0x9b44ba8c48839f 0x6ac2e9434d94f2 0x1efc1518037100e 0x1cd40e787110fb2)) (q (w 0x149e19487d8839f 0x1efc01b887d100e 0x201c39a8711034e 0x71c5fe45d38546) (w 0x1ebc0e786528f5f 0x201c0e788450036 0x1cd429385d30546 0x1d520e7c2a3100e))) (q (q (w 0xdc40384271416 0x14d40e687110546 0x149e3df801b039e 0x1efa2e9c1650231) (w 0x194e151803718fe 0x20da388c0eb13b5 0x1a8c37784e3169a 0x12cc151801b006e)) (q (w 0x1cd64138527108a 0x346462f86cf0e22 0xc2c32841cf839e 0x9b42c287b30c96) (w 0x1efc2f188611752 0xc2c0e7886e8617 0x17842f1886710c2 0x574329886b0f7e)))) (q (q (q (w 0x2c50d83d8839f 0x103c63388e50122 0x5742f18861048a 0x13540e781750f7e) (w 0x2394644882682bb 0xd344378837108a 0x178c43085dd10d6 0x6c0e7815d0c36)) (q (w 0xa8c3df80370a4e 0xd3439a886e8037 0x177443585e310c2 0x186c26a801b0826) (w 0x1efc1518037039e 0x186c2f188611502 0xa7c3df82a3006e 0x1a7c36f401b9606))) (q (q (w 0x1742d0823d0b92 0x55c32f8255007e 0xfc02e840282bb 0x55c1aa84cd04aa) (w 0xf7c046843c807f 0x1adc24f405d881e 0x8ae115857e839f 0x310211ec375007d)) (q (w 0x1cda12ac39b006e 0x19ac321429f8cd6 0x1cda185c6250547 0xd363978ab7151e) (w 0x14b439184e31701 0x186c2f18003071e 0x1c8439787370cd6 0x261c38a43df869a))))) (q (q (q (q (w 0x19ac45285050b7a 0x14b4271834d0e42 0x1c6a1a6c72d0e6e 0xd34201c5230f62) (w 0xf7c312801b17ea 0x2584391434d8e6e 0x100e20183c687bf 0x135638e89e30e3d)) (q (w 0xc7c0c283b107bd 0x14d4296848d0c9e 0xb0c51081d287bf 0x10e4038809d09aa) (w 0xf345898915053a 0x2904282871507be 0x14b429a8bf50806 0x2a04396872f069a))) (q (q (w 0xdb449d8c76813b 0x27417a8732869b 0x183a04eca810e5e 0xb74451896b098e) (w 0xb1430043df8c4a 0x17e42d685728807 0x15a42fb85b4898f 0xe54054824d098e)) (q (w 0xe841688a750422 0x346462f80830872 0x1cbc39884c7951a 0x17742f185e10e66) (w 0x6a26ac3970e3a 0xa044ec45279526 0x135453887288503 0x1ca4662839b168a)))) (q (q (q (w 0x6a26ac1851272 0x6e400d457f928a 0x190e28686fa8373 0x211a329c66f0e51) (w 0x1a7e3ba8713032e 0x248c3898515108d 0x1b3e18f8b008d6f 0x1b7e39980e10fad)) (q (w 0x14d2388c9791071 0x19bc420871581be 0x19ac4db471b90ca 0xdc1c682770e36) (w 0x19bc3f2471b8cda 0x1cb638d823b0e3b 0x1cd601b838d0a6a 0x1c3a3aac9bb1871))) (q (q (w 0x19b43eb47af8cda 0x1efe3378c2e8f67 0x1dc23ecc66d10a1 0x19b465f48078cda) (w 0x37c4a84827874e 0x1cd438d823b0e5a 0x19bc41f423b904e 0xdc1c6823a8e37)) (q (w 0x1cb633788408477 0xc12337c66f0f99 0xeac61c43058ab2 0x2e6c60087731772) (w 0xa7411d827705fe 0x156601b82c9059e 0x250a39ac66b0fb5 0x8ec331809310f6)))))) (q (q (q (q (q (w 0xc142ac83910c9e 0xdc16782d30592 0xfc401b4305853a 0x37404e43f19472) (w 0xc1618283f0813b 0xe441c6811f06ad 0x16f458e43f1806e 0x194c4f2866e8ab3)) (q (w 0x248416b831f068a 0x209e01b839113ba 0x2ee463986150a81 0x193c17784a88c2b) (w 0x292406d80e70052 0x9dc41386150e36 0x248451c838d05ae 0xbbe1c889dd0cde))) (q (q (w 0x179421c4615806e 0x1c438a85e591f6 0x8b41a28a748e2b 0x74405483b70876) (w 0x1cf440380770f5e 0x250a413c071006e 0x29e404980771696 0x1c5601b88270e2a)) (q (w 0xfc650e850507e1 0x261416b8b850a5a 0xe344a883910126 0x31c5284827806e) (w 0x7dc1e282ed05d6 0x151429685d507e2 0x261416b85ff104e 0xe344a883910126)))) (q (q (q (w 0xbfc17643f1806e 0x37c50b83b70c0a 0xfc601b838d07e2 0xa0e1418bc70959) (w 0x198c0e481d11642 0x1756403873d006e 0x31c2548b010051 0xedc18f88c717ee)) (q (w 0xfc43d988070baa 0xe341c886150e2a 0xb5c11d8037060a 0xa0e3318282860b) (w 0xc1401b83ad0a69 0xeb6336885e860b 0xbba1f8c3910125 0x1502177c037060a))) (q (q (w 0xc162c28bb9042e 0x14ec48789730b51 0x1cb411d86630036 0x1efa29dc66f040e) (w 0x2c9431885a9974a 0xbbc01b861d14b2 0x14ec2ad85451242 0xbbc14e83aa85df)) (q (w 0x17ea177c66f0476 0x2ee41828b430ab2 0xeae01b86630b0a 0x24841d582ef0e35) (w 0xbbe13b823b0e5a 0x1cd44a189690125 0xdc33180df037a 0x14ee33588628757))))) (q (q (q (q (w 0x72406f866b12c9 0xdc1c882ef071a 0x6a177c2ef0a6a 0x1dc40345598c42) (w 0xe443ae45d58f5e 0x21ec53584ac8c2b 0x26043d7823b0cc6 0x7440de88070392)) (q (w 0xe3401b82ef1472 0xbbc51c8535006e 0xbbe33687ee8477 0x24a20bbc20102ed) (w 0x1d32256c53501be 0x25f400d463189c6 0x24542d98b7b0a72 0x12244df471595ba))) (q (q (w 0x162c3118715079a 0xec422882ef0c9e 0xec606f8037071a 0x268c14188850639) (w 0x1e0a141c2770476 0xd542b882390026 0x11242508375079e 0xb5c04f86210542)) (q (w 0x150c36d862f0506 0x2c2c08e896d0036 0xe341d882ef0052 0x260440380dd02ee) (w 0x268c3ec87af0baa 0x74411d82770cc6 0x37c01b81bd0392 0xbba04fc4ad0a6a)))) (q (q (q (w 0xfb429f82dd071a 0xbcc34586d50db2 0xa94150831d0636 0x81c33682850f36) (w 0x175440383ad01ba 0xdc33187d90f5e 0x18f404f823b0b3a 0x37c01b81bd03a2)) (q (w 0x37c3d984ad0a6a 0x27143ab409f8a6a 0xb4c613894281bf 0x1cf401b8663053a) (w 0x14ec1e78a9282ef 0xb42b182110032 0x1e0c00d853f0026 0xe9c4a8823905ba))) (q (q (w 0x1a2c36a86010af6 0xc6c198881710b2 0xa8414381d9063a 0x1dc06e8177054a) (w 0x6f44a18093184e 0x1cd414f853503a2 0x9dc01b86630e7a 0xbc404f823b0b3a)) (q (w 0x254459880928033 0x1cd401b838d0722 0x1cd4198802d8036 0x2f620bbc09f053e) (w 0x5dc0e8c38d0a86 0x27c39a82070a76 0xdc13b823b03ee 0x8e61c6895082ef)))))))) (q (q (q (q (q (q (q (w 0x2a7c2a187a5119d 0xcc40bb852d005a 0x14ec14f823b03fe 0x27c00c8735040e) (w 0x5de5e38092805b 0x1d5c049896d0471 0xdc29a81c9037a 0x8e604f802d0e6a)) (q (w 0x2a7c2a18b35119d 0x7fc11d82390036 0x6439a82070a76 0xe345ec4239813e) (w 0x6f40bb87568507 0x1d5a0bbc0370392 0x7ec04f896d027a 0x27c39a803707e2))) (q (q (w 0xe344a882dd02ee 0x14ec0e8801b0b0e 0x9dc0fb8735040e 0x17e404f823b006e) (w 0x1cf401682390032 0x17342ff4019813e 0x1cf43b982c9005b 0x27c11d80370032)) (q (w 0x4f65a580368033 0x1cf20bbc66b10b1 0xdc04f80191806 0x1b644b688ae83a3) (w 0x1a2c3ab89510d2a 0xc8c198838d0d06 0x309c18d81d90542 0x74429d82070756)))) (q (q (q (w 0x167433185350392 0x3740bb85e7042a 0xa7c16a80930e6a 0x6401b813d1286) (w 0x159404f823b0e7a 0x151c1414019806e 0x17fa049c1f71876 0x6404987bf0592)) (q (w 0xdc35382770476 0x2cac1e6409f9892 0x27c2e685cb0f7e 0x32e400c86a70b1e) (w 0x8ec13b8037071a 0xd1400c8bb71472 0x2d242ac409f806e 0xc7c16b82dd0a72))) (q (q (w 0x81c18d831d0ac6 0x2d6c2fd871b0af6 0x32e433182c90b9a 0xe3438e823b04ee) (w 0x19bc1c889dd01ba 0x6404f8653006e 0x2cac1e383cc813f 0x27c3df413d9876)) (q (w 0x9dc11d8cb9027a 0x6401b838d0d4e 0x156c04985a8813f 0x6401b86a704ee) (w 0x8ec04f85cb0792 0x2f3c2c288f28127 0x27c1e480930e36 0x28e400c823b04ee))))) (q (q (q (q (w 0x6600c89210032 0x2c52049c09d04a1 0x186c00cc0370032 0x27663589b0806f) (w 0x27e136892d1429 0x8c42cd822f0231 0x74600c84d282ef 0x1c8a117c2bf0005)) (q (w 0x6b4008423189aa 0x644378423991be 0x65438b423b8dea 0x25aa0d3c23b034e) (w 0x18cc534423b86da 0xc84020425196f2 0x1e1a020c21b05ba 0x245c00d428386da))) (q (q (w 0xa1e232801a850b 0x6a14fc2e50035 0x18cc00d42a185ce 0xafe30e801a854b) (w 0x6a16ac61f0035 0x181431b42e58a86 0xbbe460801a85cf 0x6a178c6050a81)) (q (w 0x184c00d42f38c32 0xe9e30284708647 0x19221d5c0190a55 0x6432243ad8032) (w 0xf1e22d801a8763 0x6a1f6c45f0035 0x181423743f188c6 0x116e302847288a3)))) (q (q (q (w 0x6a22fc46b0035 0x6432c446388d2 0x11a600c865e88cb 0x14a2235c0190cb5) (w 0x6432e446f8032 0xbb630282ec88e3 0x6a239c62f0035 0x6446b42e985d2)) (q (w 0x12b650c801a8913 0x6a269c6050a8d 0x64449452994b6 0x14ee5bc801a8a57) (w 0x6a29fc60516c9 0x644de4541911e 0x151e3d2801a8a87 0x2ad22b1ca590035))) (q (q (w 0x18145d745a98032 0x184e5e7801a8bab 0xbf230ccb7b0035 0x2dfc00d42fd8032) (w 0x148e291801a8c37 0x6a0b0c1610035 0x645c9461d8caa 0x18864a3801a8c3f)) (q (w 0x6a317c6db0035 0x18145df4633954a 0x191600c88828c6f 0x22d2324cab30035) (w 0x181421546538c0a 0x195659a801a8857 0x6a32cca290035 0x303400d465b9742)))))) (q (q (q (q (q (w 0x197e35f801a8cbb 0x2ffa331c605180d 0x2a2400d466b8c0a 0x19be485801a8cdb) (w 0x6a35fc01915b5 0x642d146db94ae 0x1bc600c87b68b47 0x6a29bc5370035)) (q (w 0x6a37ac01915c2 0x82c00d47158f42 0x136026801a8417 0x2a6223ec01908f9) (w 0x6443e471b8032 0x1cb600c8b3e8e3b 0x6a158c0190561 0x6428a4735991a))) (q (q (w 0x1cf600c8ce28a2b 0x261a2f8c6050be1 0xa3c00d47738032 0x1e0e3028828851f) (w 0x34ea3d0cd2b0035 0x27ac00d47a58c0a 0x136626c801a8f5f 0x6a0a1c1430035)) (q (w 0x181456345b78b6e 0x1ede65e801a8f67 0x6a3dfc0191235 0x30ec00d47d994f6) (w 0x209e3028c04900f 0x275207ec01901f9 0x2a7c00d48298032 0x85e10b801a906f)))) (q (q (q (w 0x1a8a217c42f0035 0x6428e46a38032 0x2116486801a8a3b 0xf6242bc91d0035) (w 0x88c00d43d98c0a 0x2186539801a8447 0x6a433c0191319 0x6412d486b9386)) (q (w 0x21be69b801a84b7 0x26ca43dca770035 0x2cb400d487d8032 0x96012801a9107) (w 0x6a2a4c5490035 0x18142a54885957a 0x181645c801a8a97 0x6a28dc51b0035))) (q (q (w 0x351c00d488f966e 0x57600c815c9127 0x6a456caf50035 0x283400d40238046) (w 0x6600c834c915f 0x6a04fc09f0035 0x94400d434d993a 0x94662986fe8037)) (q (w 0x11c23fbc7f70ff5 0x168c1aa48b58c46 0x48427783750b47 0x22e619e87d68243) (w 0x230641584b31071 0xa46bc36d08d5 0x2a6c41948f38bc2 0x2dc0a8816e91f7))))) (q (q (q (q (w 0x1f542ec87d682a3 0x24361da80369217 0x243e3a8818d0edd 0x11aa48ac955006d) (w 0x13e42b649178b7a 0x246e0c686148adb 0x24763ae83910f89 0x6f60de81b704bd)) (q (w 0xada490c03d076d 0x2a2c019811902c6 0xe443ae818d0e7e 0xade0c28345076e) (w 0x2472491c4e308dd 0x55248ec1930356 0x24a60c180a300be 0x14d439f891b0f99))) (q (q (w 0x31ac3e6491b830a 0x1cfc48d87c5034a 0x174e2e9852e9237 0x554556803d0f89) (w 0x1f12496c185021e 0x56c5d68929155a 0x17c2e9892d01a6 0x246c0c280a30152)) (q (w 0x1f141c18aac9253 0x56c06783b70ef6 0x246c02f818502c6 0x24b60c2811882c7) (w 0x1f603c807d0ef5 0x13c05e80210ef5 0x24ee64b8aac9273 0x250e48d8bad0f8a)))) (q (q (q (w 0x61405585d302c5 0x250a0b1c92d1236 0x1f40b1891b01a6 0x246c494892d019e) (w 0x174e06182d482c7 0x33c0ad83830ef5 0x17c0c281550222 0x2b9c3e2893b1236)) (q (w 0xe0e0b1891b00ca 0x32c68e82690711 0x1e409780a1072a 0xe6c6358aad02aa) (w 0x4141c1891b030a 0x24e40b440cb82c6 0xd045d68a8b0142 0x41448d81850676))) (q (q (w 0xe2629a8aac8143 0x58c05080cb0f89 0xe0c05140a18706 0x1f41c440a3830a) (w 0x28408880cf0146 0x2aa051c91b030a 0xc2405187c5175a 0x2860c280a10706)) (q (w 0xf343bd805100d1 0x1f440b480d5019e 0x26e2034c91b030a 0xd2c556807d01d2) (w 0x7dc0348a8b0f8a 0x44a034c91b030a 0x1f14556807d01d2 0x34c68e8307070a))))))) (q (q (q (q (q (q (w 0x246c0c28069129a 0x10844818b9680d3 0x2a2c1db831f0952 0x1f1405e80c50186) (w 0xbe40278aad0ef6 0x246c0c287db00d2 0x26c019802f006a 0x2ab2034c0a1012e)) (q (w 0x1a415b87c50106 0x325c050809b0f9a 0x325c48d40699236 0x253413480a680fb) (w 0x26e1ae82d5061e 0x26c215864f04b1 0x17c2718ba3159e 0x3bc0aa80e9094e))) (q (q (w 0xbe40c181090206 0x2a2c45987c5155a 0x246c0c287d106ce 0x284019802f006a) (w 0x55204dc07d00d2 0xbe40c1810318b6 0x284017891b030a 0x2482051c09b00d2)) (q (w 0x28c55687c50212 0x28404d818500fa 0x2b9c16380a68197 0x2ab43e280690226) (w 0x614065807d0146 0x194573811280d3 0x1f1448d818500d2 0x32c03e80a3155a)))) (q (q (q (w 0x42c5d683b680d3 0x1a448d818501a6 0x26c0518aad0f8a 0x1f32034c0a100fa) (w 0x1f140a081ad189a 0x185203ec0690df6 0x1f42b287cd032e 0x1f32034c0690df6)) (q (w 0x1a438f8c6b123a 0x1f42f587c480fb 0x28639e8bd68137 0x26c3e140a38eba) (w 0x1bec29a81b30146 0x26e12f87c5073e 0x28e06d89db02b1 0x1e9a04dc27f0135))) (q (q (w 0xbd43eb40cb93fe 0x31bc3e141038fa6 0x1e9c04d8393155e 0x14b428280370bc6) (w 0x1f440e481c30f8a 0x14d408187d300fa 0x70c086809a8213 0x4243e885350a0e)) (q (w 0x42658b8c488137 0x5061b68c4b117d 0x1fcc3f283fd0fe1 0x58e08d896a82ab) (w 0xda12cc6230761 0x15ec1d642699842 0xbe62f18036856f 0xa1a5cb7516d9))))) (q (q (q (q (w 0x341c4b54383857a 0xeb61cb88f28713 0x462210c5c708d1 0x32215c8e7005e) (w 0x42253c33b0682 0x210a2e3c8e1032e 0x23cc01b45eb8cea 0x1e9e2ee88d08c2b)) (q (w 0x6723f8c0f3116d 0x2f4c3fd419d8356 0x1da20cec231033a 0x634415419f833e) (w 0x6943a748b38e92 0x1b6a45bc83f1002 0x1886310857f017e 0x14a447881610799))) (q (q (w 0x5863e88545050e 0x18842bf842f0cbd 0x1dec20a8160885f 0xa1c478865d0286) (w 0x1f44310857f05d2 0x52432e86488287 0x151c0a141498c42 0x280a0a1c42f0292)) (q (w 0xa1c4df854515c6 0x50e36d865d0286 0x274a0a4c6250a85 0x6b44f44161867e) (w 0x105637088de85d3 0x10be3f7888b0ea5 0x21022bfc687108d 0xec2324c5d90b86)))) (q (q (q (w 0x28ec50f465d8af6 0x176c2fc88528cbf 0x2612343c5570aaa 0x2ce418d46e1853a) (w 0x7d44fd8c4f1942 0x222e3e881f903f6 0x246e18f89531941 0x24760fc81f503f6)) (q (w 0x27ec3708c6b0a2d 0x1f440fc81fb03ea 0x24fa28bcc4f10b6 0xf3c28b88531042) (w 0x247461e881f1116 0x7e40fd81f513f6 0x145e3e88c4f10b6 0x212a370c12b12d5))) (q (q (w 0x15542a986870ae6 0x145e28b81ff006e 0x1a1c42583970a15 0xdc0fa85530aaa) (w 0x1daa28bc5170ed6 0xbe461c4687872e 0x15542a980030a16 0x1dae0fc81fb03ea)) (q (w 0xa7416282e90e11 0x7e40fd81f513f6 0x246c4c28517107a 0x7e40fd81f513f6) (w 0x21142e78c2a85d3 0xba43b545cf83f6 0xcac259803a85d3 0x7e417a8c388e13)))))) (q (q (q (q (q (w 0xba442981fb03ea 0xba43428852903f 0xc7407386868d0b 0x1f4416e893f0f12) (w 0x154c2b981ff0d0a 0x7e40fa87e90aaa 0x173c40f855b03f6 0x27dc2ec89f48aab)) (q (w 0x154c1238397109e 0x7ec0fa89fb0aae 0x214c28b883d03f2 0x27ea123c55505d2) (w 0x7e40fd81f514de 0xba442982470006 0x2a0a0fac76b071e 0x23820fcc6f30aca))) (q (q (w 0x22f403d81fb9a46 0x1ec44508434848f 0x104c36642e983ea 0x20fa28bc5e31842) (w 0x6fc5e645539222 0x155e0cc88048aab 0x1baa2b9ca071191 0x1f722e7c24511e6)) (q (w 0x3e232fc65f1476 0x1a1e06086858ffe 0x1dae1e4848715a9 0x1e2641a85db1061) (w 0x20c44318c89107d 0x1e3c28b8a668f63 0x10ec21a88e10f1a 0x30455f8a811832)))) (q (q (q (w 0x16ea3c7c6870946 0x794470878d11b6 0x1124495808903c2 0x3c43c784a30182) (w 0x1a1c251843b0d0e 0x78e34380c103c6 0x1b2a0b5c1c102d5 0x2ef42dd478f8b8e)) (q (w 0x1fa643c80368fa3 0x207e3af81930e41 0x20863b381930e4d 0x1a1c2518a5d03c5) (w 0x20f66a2868683c7 0x1ffc422cd29006d 0x104435e89a10182 0xa1c0f182f1107a))) (q (q (w 0x128c1ac46bd8d0e 0x20f649a803686b3 0x14fc1e481e31619 0x14fe35e86870946) (w 0x1a1c25183c705d1 0x227442242e98a7e 0xd640f184a30182 0x21120f1c68705d2)) (q (w 0x1a1c06080210b4e 0xba634384a30876 0x133c04883930efd 0x1e341ff8535039a) (w 0x128c2248a5d086a 0x8436580f70d0e 0x10ec06081e305d2 0x206a0e6c6870946))))) (q (q (q (q (w 0x78e34381cd0946 0x7340f180890875 0x15c20e6c6870946 0x101423641e3872e) (w 0x128401442e98792 0x112406d83cf0946 0x128617c800286b3 0x14fe0e684a3872e)) (q (w 0x116e0f2845b0a6d 0x60422d85cf006d 0xe5c29f86cd028a 0x3040f288bb039a) (w 0xd6421d41818ffe 0x6060e68181010e 0x60425240438086 0x134c4e68268839b))) (q (q (w 0x5ac2a4816886b3 0x32041e6888501aa 0x11c1ac87af0a8a 0x26fc0e08051009e) (w 0xc21c81f5071a 0x10c4df838f0fd2 0x1407c80f70302 0xc28b8036808f)) (q (w 0x6044df8047071e 0x141a023c00501f2 0x7d436b40f783ea 0xd662c8865082d7) (w 0x300407c89a10ea9 0x36c0048ae716ce 0x116e0fa833b063e 0x116c34280f103d9)))) (q (q (q (w 0x116e023838f0006 0x17442ff85cb0425 0x7d41e642138bfe 0x141e0fa853a879b) (w 0x32007c1f5001d 0x7d4004400d83ea 0x14ee0fa85d48013 0x227a29fc1f51745)) (q (w 0x7d451b459183ea 0x173e0fa86a08b4f 0x304a147c1f5051d 0x7d450e45d183ea) (w 0x14160fa85048bab 0x1f62342c1f50f6d 0x7d413d468783ea 0x15be0fa856e84f7))) (q (q (w 0x2902350c1f511cd 0x7d424846bd83ea 0xf5e0fa83d68923 0xd8236bc1f514c9) (w 0x7d41d2436183ea 0x1d560fa8a14874b 0x4f23d7c1f515e5 0x7d400d413d83ea)) (q (w 0x27e0fa809e8037 0x129a215c1f50855 0x256401b41f583ea 0xd0e1a187e4894f) (w 0x107407f80af0201 0x23cc2f18c82815f 0x341c11e40ff8006 0x2c2a11ec4ef0242))))))))) (q (q (q (q (q (q (q (q (w 0x16aa3dbc80b01ce 0xefc1dd800311e6 0x39c4cc45ab8fbe 0xe3c2d547d98ec6) (w 0x2a044054845871a 0x23cc42288729017 0xe5c2d548458726 0x16ae40587d9108a)) (q (w 0x5b23ecc3970ec5 0x1d32405c53f026a 0xe3c3fa484589ce 0x213e54087b69097) (w 0x2782429c3930fbd 0x133a42dc3bd077e 0x1d8a442c3bd0776 0x1d12445c84f072a))) (q (q (w 0x14a40b8880d1136 0xbac05c80c30a8e 0x994550865b079a 0x14c5ec81f704c6) (w 0xb941dd82850696 0x204c1cb888b0fbe 0x14e42787630b56 0x16442c4894f106d)) (q (w 0x9962e682e50cb6 0xfb440784931019 0x6c28588cf0caa 0x14c309826503e6) (w 0x1d8c1de83bb072e 0x16ac40982e5109e 0xe543ef405390b6 0x14e427876300a6)))) (q (q (q (w 0x103c44c8a230a7d 0x177c01b434b850e 0x1c040ca8c768777 0x1fd41cb87630056) (w 0xef61c987df071e 0x280c50d8af70295 0x1f62249c2870696 0x46c52645ab910a)) (q (w 0x15ec12c47018b76 0x1d1643f87ac84b3 0x20441df83b9077a 0xee443f43bd80a6) (w 0x1f660298811077e 0x1eb23fac4730c9d 0xf323ecc7d90726 0x25f4239480f88e6))) (q (q (w 0x163c1e6864f0c46 0xef418f83bf0ca2 0x212a3ecc7d90fbe 0xef43ec88170656) (w 0x172c203848e877b 0xefc1dc8745077a 0x204a1dcc0531022 0x14c40883b90776)) (q (w 0xee6172823480a7 0x14c40a86750f59 0x205417a88108777 0x16ac40643bd80a6) (w 0x118c3db43bf9406 0x220c1cb8763077e 0xb943488aeb0d5e 0x204c1de83bb10b6))))) (q (q (q (q (w 0x14c40a80370bb2 0x14e3e383bb10a6 0x19521ddc2e5154d 0xfc442b43bd85ca) (w 0x149c14c843a877f 0xeec17285710533 0x123e1ea83cc8777 0x19541dd82e51266)) (q (w 0x101c1e645ab85ca 0x18641dd86af87aa 0x142a32ac2e50caa 0x1d1617582e503e6) (w 0xef432a8add0799 0x884144850a877b 0x2e341fb86330c02 0x16c41dd82e50786))) (q (q (w 0x8861de85ab0caa 0x52a144c6350799 0x12b21ddc4df1466 0x63c3b043bd881e) (w 0x63e0d387230dfe 0x26ba0d3c6ef0f99 0x196a2d5c7fb0966 0x96415f45b185ca)) (q (w 0x2dcc1e64259906e 0x118c4478506857f 0x1d12319c2e50016 0x32ea32ac2eb11ee) (w 0x92432a865b03e6 0xf1c15f83c31266 0x18cc2ca82e50cde 0x224c15f42499722)))) (q (q (q (w 0x10a41258248857f 0xafc17285cb0b2a 0x16430c8b910c66 0x24cc5c8863303c2) (w 0x88a02cc2e5057e 0xb9415f840d10c2 0x7c43ad405980b2 0x20dc15082950422)) (q (w 0x118c43588ad0ab2 0x24cc5c8805903c2 0x1c1202cc2e5057e 0x9dc3f4422384ee) (w 0x39c4ed80288493 0x27a2125c7d701b6 0x23e412582bf990e 0x9241cd8a010fae))) (q (q (w 0x87e0d8821e8497 0x103607382bf11f1 0xfbc25785830e59 0x14c273846f0dde) (w 0x1866312846a8853 0x2e4401383e30a4d 0xf8e62a8468804f 0x55c3dd842516d5)) (q (w 0x86c62a879b07c6 0xe6c372875312c2 0xe6c37283e304ba 0xe3c4d4880482af) (w 0x1d4c09f87710437 0x51c3f782dd026a 0x265438743e38fae 0x339c0c681891086)))))) (q (q (q (q (q (w 0xd520c4c7530ee2 0x2eac387837502ba 0x1d4c0a387ef0236 0x138c42f85e310f2) (w 0xdc1da80c51132 0x57609f81350312 0xdd423585a106a9 0x220c43282d50c46)) (q (w 0x1fbc06280c30236 0x57409a8753028e 0x1f5c63e8824884b 0x46c1f18003090a) (w 0x1fbc09f8771017a 0xdc212815d028e 0x64c27f8842827f 0xf320a3c7710312))) (q (q (w 0x2fc16a848d0a46 0x4fc26e88f10db6 0xe5c4aa415d88be 0x337c28e43e39406) (w 0x574412813f0dbe 0x4fc1f18036884b 0x144432743e388be 0x272412d8805068a)) (q (w 0x138c428879b0ea6 0x144602988430fde 0xc7c1a28c771009 0x33c0df80350232) (w 0x1fbc26e85110a7e 0x148e22f813f11e2 0x201431682b103d1 0x2edc35c85a10b82)))) (q (q (q (w 0x2b442c584af05fa 0x111422085110a7e 0x280c43283b51246 0xf8c01b85230e1e) (w 0x21443cd8843084a 0x4fc26e84e311e2 0x57441287ef08be 0x1096029863d0fae)) (q (w 0x2f1c16b88b505a9 0x31341a4451186ea 0x193c52f82a10722 0x14443b888b505aa) (w 0x109427f875306ea 0x117c09f84dd09c6 0xe4440243498fde 0x201401a8904884b))) (q (q (w 0x33c0cb81990e1e 0x14fc27f87331086 0xf8c3b88189028e 0x4fc26e8349030a) (w 0x230c16a434988be 0x7141548119017e 0x147201ac035019e 0x51e3b880e7028e)) (q (w 0xd438781970a29 0x140429f81470e66 0x117c09f84dd09c6 0x341442188250ee2) (w 0x624351403582ba 0x13742718843006a 0x2094436845f027e 0x14443a9403582ba))))) (q (q (q (q (w 0x1dc43f784e309fe 0xd43cc880482bb 0x13743b8815d1086 0x21b43f7845f027e) (w 0x576351886c806b 0xd20c4c4e30d45 0xd63eb834907c6 0x15641c98735006d)) (q (w 0x2c01a82ef08be 0x1b642c04035800e 0x31c501890c838b 0x1bc44324349827e) (w 0x1ccc0e0811287c7 0x22444218d05028e 0x51e412853f09fe 0x572280ccdb0ee1))) (q (q (w 0x224442188050332 0x140429f84ff028e 0x1dc426e84e30fde 0x16320a3c8250fae) (w 0x51a0aec8051402 0xbfc1f18003072e 0x2e416b834905da 0xbc4003800b1176)) (q (w 0xd4063813f1406 0x2d7c66a40b99112 0x31e22480350016 0x280a0a3c3e30005) (w 0xb7409f8147018e 0x217a063c0350fde 0x14e42af81ff0aea 0x454308831d016a)))) (q (q (q (w 0x1c073829b079e 0x209405d8449006a 0x3041cb877108ce 0x127429686c48177) (w 0x1b3c05d4115904a 0x1dc40738449022a 0x2ee2338825072e 0x214122827b0769)) (q (w 0x1344564829a822b 0x119c41284490176 0x118408a83970ee2 0xd43f782dd006e) (w 0x297205dc3930fae 0x112448a81158812 0x119c41283950ee2 0x1f5a0a3c7d70176))) (q (q (w 0x51c05d80c7818e 0x51e1cb80c68177 0xed4448853f09b9 0x279c50080371406) (w 0x36c3f78a0305e2 0xbfe09f80bb006a 0x1ccc1a4c3291661 0x201417f80c9019e)) (q (w 0x51c3b887ef006a 0xe3c09f80bb0172 0x86c3a940b9818e 0xb740a387710172) (w 0x1f5c06387ef006a 0x2e607584a8806b 0x280c48a83930069 0x329201ac13f0176))))))) (q (q (q (q (q (q (w 0x21e205dc3410676 0x30ca063c9550442 0xc7c4dc413f836a 0x14d442181ad0e3a) (w 0xe543f786450ea6 0x4fc503870f0006 0x51e0748391100a 0x11bc19083790c0d)) (q (w 0x1c742b982b115a2 0x1c3c00188510f36 0x1d4c42188a900a6 0x51c0c281af036e) (w 0xe444028035027e 0xe5c41287d701d2 0x19fc14087ee828f 0x278c0398075072a))) (q (q (w 0x276c42f8879145a 0x21443cd80ad0b6e 0x14c3eb800301d2 0xe5c09f870f140e) (w 0x3a41c88805028e 0x25545ac888280e7 0xd441a803710f2 0x1c02a83970fde)) (q (w 0x1f5c039812d0ea6 0x1ce079805880ab 0x20943eb80610ae1 0x1cd411080731086) (w 0x1c1cb887912aa 0x1f5a03ac0550e66 0x113c02a87330d6a 0xd441a8075104a)))) (q (q (q (w 0x6d60d98534828f 0x10ba0a3c1471086 0x113c4d68843072a 0xd441a8075104a) (w 0xca441441b7828e 0x1f5c387819b084a 0x1d4c02a8733029e 0x2d7a02ac147036e)) (q (w 0x2a140a281478892 0x1fbc16e839710f2 0x15407987d7072a 0xdc02ac00700ea) (w 0x53e1c780c680eb 0x66e3f7836d04a9 0x201439983290141 0x1f5c0e3870f0392))) (q (q (w 0x1d43b885350386 0x1ccc40287d70336 0x1dc429a81c30392 0x113c31840a180ea) (w 0x70e4f387ee836f 0x14b20e3c2f10af1 0x20d439d821b89c6 0x1dc401a80a118ba)) (q (w 0x22ac4b5428180ea 0x31741c987ef071e 0xd403a87710142 0xac454088788563) (w 0xa0601b8281104a 0x1f5a0abc59d02ad 0x74443242818502 0x20d40ab880518aa))))) (q (q (q (q (w 0x274402877118ba 0x14b401a803709c6 0x55e2b280a100ea 0x9520a7c14f006d) (w 0x53c40287d718aa 0x1dc405081570e66 0x20d2050c28100ea 0x79c214414f89ce)) (q (w 0x167c36e86e70b92 0xdc20c82fd0d72 0x122425884af12b6 0x20d4428814f15a2) (w 0x14c31e88251086 0x201c0198ca4829f 0x334406783450232 0x1ccc3878753068a))) (q (q (w 0x64c0cb818d100a 0xd40a781850332 0x1d43b880a11086 0x704067815e82af) (w 0x79e54e870e82bf 0xa9428480bd0225 0x1ebc65282a10626 0x70406781e702be)) (q (w 0x55c682871b0ea6 0xd441a80a11086 0x9aa0afc0750ee2 0xe1c08983b7017a) (w 0x1d4c0e080cf02be 0x210c0ab8d050e36 0x1dc401a88350142 0x123431d415f80ea)))) (q (q (q (w 0x30c06281e785aa 0x1c3c032817302d2 0x2ec3d786ef032e 0x7040af83410676) (w 0x341438d8753019e 0x20d4050884302ae 0x2ee03a8771006a 0x31640281990ddd)) (q (w 0x1ccc0afc1930ddd 0x55c68280c50176 0x1d43b88035106a 0x133205dc0a11086) (w 0x132c24484550832 0x64c25d84c109ce 0x2b425480eb0e66 0x1d43b8883510a2))) (q (q (w 0x118c24a80a11086 0x1cca062c0350176 0x118c062815f0172 0x1dc401a88350176) (w 0x2e6050884300ea 0x1ae205dc0530781 0x14c48440c580a6 0x57e02986ba82af)) (q (w 0x2a8a135c05305f9 0x14c344428180a6 0xac60298b3c854b 0x38a17ec0530cc1) (w 0x14c09140e380a6 0xbfe029899c8247 0x19da1bcc05318d9 0x14c39643c180a6)))))) (q (q (q (q (q (w 0x2c602980b087c7 0x96a113c053044d 0x14c1fd425b80a6 0x14e02980ae87f7) (w 0x1b42057c3970fd1 0xe4c01544098112 0xe4e0ba89aa8057 0x11a08fc175023d)) (q (w 0xe4c0cf40478016 0xe4e5a18544833f 0x1bca212c3d51035 0x25da0d1c8bd0346) (w 0x22421c44298112 0x115607388fe885f 0x125649a80e71215 0x1bea25dc5d90ea1))) (q (q (w 0x4de3eb87cd026e 0x200c3f689a710d1 0x99c41f44c18faa 0x126c42187070ed2) (w 0x1802133c69f0006 0xd140fa82670592 0x10a41238791022e 0x3e4014807d030a)) (q (w 0x11241fc88f5079e 0x21c00283e50016 0x2a0a133c97700f6 0x138206cc18501b2) (w 0xfe406c8bb504ce 0x1ec20883e5078a 0x1400580f9030a 0x10d206cc977010e)))) (q (q (q (w 0x36606c82678822 0x175224dc1851769 0x137c212c429084a 0x13464bb80870822) (w 0x134466086c10dad 0x21c03d841101b2 0x8d413440d992ee 0x91c1c68a8109a6)) (q (w 0x10a4001800b000a 0x3642568977010e 0x13fc0fc40d98822 0x1ec0c280d90a66) (w 0x282206cc977010e 0x144a0fcc75d148e 0xc8c2de82ab0c96 0x16e43e986fb0fae))) (q (q (w 0x7e4486829b049e 0x1124014805100f6 0xf3c00584fb08a2 0x21c212826707ee) (w 0x10a4001897700e2 0x7e634b85d50822 0x25d41b281671a59 0xbcc1d981d30732)) (q (w 0x2c44300824f1776 0x14d413383f703f2 0x1ec214841108a2 0x13ec2ea84ff00a2) (w 0x2c07c869709fa 0x59e4bb8087000a 0xc0b38a0304d1 0x21c34b84250852))))) (q (q (q (q (w 0x1a5c2ea8a2312ee 0x93c13441678822 0x10442568a8109a6 0xa0fcc4290006) (w 0x4da123c42904d2 0x1f3456889031562 0xf5414d83cd085a 0x1ec1238435079e)) (q (w 0xa40b380d912ee 0x121c271844903f2 0x1ee20884e109be 0x10a403d80ff006d) (w 0x2c1ec8977010e 0x10d203dc41103f2 0x3fc3b6820711da 0x1f6a123c0030eba))) (q (q (w 0x45447a864b0d46 0xc8c1238029086a 0x14438a824f0a72 0x112426f84e300f6) (w 0x7e400583d909c2 0x10a44bb808701b2 0x1f32002c0050822 0x14e41238005022a)) (q (w 0x112403d824f0e2a 0x7e401484e107b2 0x25dc028808702ce 0x286c21484110016) (w 0x14645c87d4800b 0x1ee00182351841 0x7940028c6119b9 0x60a06cca33000a)))) (q (q (q (w 0x9d45614167938e 0x182418c41f98b96 0x1c9a123c32b172e 0x325c399424f9596) (w 0x41c0cc81911086 0x99e40287711636 0x2c0406d89db0095 0x70e3f782dd0386)) (q (w 0x95e1b9825708d1 0x319c13ac40f01b1 0xbce17286588557 0x3ec28f839714fd) (w 0x1dd419888668647 0xb4c03e8a791322 0x3fc3c887710906 0x178c2ee80fb08f2))) (q (q (w 0xc8c1c883b38006 0x2002212c51f0326 0x67440288cb098e 0x6ac07d8185084a) (w 0xc2f185dd11e6 0x147c0c983230766 0x10941c881a8884b 0x3ec0c983230766)) (q (w 0x65c3b843238a3e 0x324417343b38e1e 0x171c00d8313017a 0x44c02381811176) (w 0x6141c280d30676 0xd0461b42e78f22 0x19742fd43138676 0x10963ba85cd1322)))))))) (q (q (q (q (q (q (q (w 0xcec1a283af13ee 0x23cc3b78791063e 0x10a61c8838f01fe 0x320405e806d02d1) (w 0x44c023824d0d96 0xedc164899f01a6 0x1e441c681850852 0x234c1c788f30ede)) (q (w 0x1ffc08944298722 0xedc4cf80d3085b 0x1a841d7842488a3 0x10a4228831f068a) (w 0x1dbc3c8818511a6 0xe3c1c880ff11e6 0xedc1b3846a884b 0xd0435389910b7a))) (q (q (w 0x1db421282cf0f0a 0xe443c8818501fe 0x10961c780030bc6 0x1a7c1b3861904c9) (w 0xd0432885bd076e 0x7cc16785890f0a 0x1c341c88791030a 0xc2f1870b11e6)) (q (w 0xe1461b4429871e 0x10b44954451870e 0x10b62fb8bd90ad2 0x16b45db8acd05cd) (w 0x34c216850b0bf2 0x6141db82c9186e 0xc4a173c4510f22 0x10a417383af005a)))) (q (q (q (w 0x10940cb870d0e16 0x1e442ee85e30766 0xe441c6800311e6 0x2c22173c51f071e) (w 0x2b02173c2e70722 0xebe40283138bba 0xebc0d683130e1d 0xc4e28f82e7117a)) (q (w 0x2e2a1d7c3971179 0x44c08881e3045a 0x258c0f1422d85ca 0x25d430043b3872a) (w 0x109621985691776 0x10942bb80b50221 0x72108c2110226 0x1dac1e6801d87aa))) (q (q (w 0xbb412680c91902 0xecc10881f303e2 0x4b40678183045a 0x461ca801101d2) (w 0x32629c8b6305c9 0xebc479862b0e19 0x7c628f82e7117a 0x1c2c0f888e90021)) (q (w 0xc47985e30e1a 0xc8c1188185075e 0x147c17381a1117a 0x2d8c3fc40118626) (w 0x22c36187a5124e 0x8ac4c541f18fba 0x4b406781830422 0xb9429c81f103ca))))) (q (q (q (q (w 0x61452a839700fa 0x22f41ca81a1117a 0x43c114898a83e3 0x33c0c18211084a) (w 0x22f40d08397025a 0x27b2087c3e1030a 0xf8408788df1226 0x68445e818503e2)) (q (w 0x21e0438166821f 0x237c09683b30305 0x6141cb83e1010e 0x59c47481e282cf) (w 0x43e0d088bd021e 0x59e1cb85e30005 0xeb440141a19002 0x3a431588de83c7))) (q (q (w 0x6840f1810f01da 0x22f41898011035a 0xc8c28f82e70462 0x3b6172866e8023) (w 0x1d468c8c5f0da1 0x441cb80030bba 0x46c5a0888280eb 0x27bc20a80e9027e)) (q (w 0x147c19182311a32 0x10e41ff824511d2 0x2a341ee89270106 0x3a410f410f8022) (w 0x34045cc87a08343 0x7bc3c681eb0eaa 0x249c08783a10342 0x2a3412283cf07ba)))) (q (q (q (w 0x20c03a8d1911d2 0xc8c1188011030a 0x317c69140758a3e 0x155c3b8410f9a32) (w 0x4403a810e83c7 0x1f740cc875e821f 0x84660087c883e3 0x1f72114c6710fad)) (q (w 0x22f2115c7f90256 0xc22116c2bb0572 0xf3215cc0f1005e 0x32cc3af42bb81aa) (w 0xc26191803685db 0x1cba189c46718e9 0xdc00185e31502 0xda1d6c38f0612))) (q (q (w 0x17f40a243af85ce 0x20fc55f85ff07ba 0xc2ee85e31086 0x10562538037028b) (w 0x10961db8cd119d1 0xeb420ac38f0829 0x17ac0014429873e 0x10a41cf82d3085b)) (q (w 0x10b21d6c3ad071e 0xb942854429871e 0xeb45a5819e885b 0x9fc541419f8722) (w 0x67e1c8819f0f22 0xeb6078804703d5 0xcc1a08a2f022e 0x2a2228c185033e)))))) (q (q (q (q (q (w 0x119e1db80490216 0x5bc0a880b7009e 0xcec663815180ca 0x542256ccd7076e) (w 0x109419d8c2f070e 0x67c63584ad09ce 0x5462718451030a 0x5ca212c66903d9)) (q (w 0x354c08841738bea 0x18840b9809702b6 0xc7c2128c0113a6 0x4e409a83b70676) (w 0x116c51a88ea812f 0xe3c00186f10dd6 0x67c19d8c010d42 0x7b20adc139026a))) (q (q (w 0x4e404b815b150e 0x138c228807d026a 0x67c0c283b702a2 0x56e50883cc812f) (w 0x2f5403380d5020a 0x67c1db809702de 0x2e5a04bc4e3030a 0xc7c1a28be90cd6)) (q (w 0xb744cd8be8820b 0x5be22488270c9e 0x4140b7816309b9 0x274c61786210a42) (w 0xd9c1c283871802 0x1f42718151012e 0x25e2288c6b033e 0x1bc431b86270dd5)))) (q (q (q (w 0xe3c1a280030c9e 0x228c5f441058012 0x1ebc6008621020a 0xd9c1c2838702d6) (w 0x41604b8451033e 0x300437882350dd5 0x7d41c780030012 0x4141db833b08a2)) (q (w 0x2f7a0a8c19f030a 0x58e0f6802f084a 0x1940b181391485 0x4141db819f02a2) (w 0x2d1c4054151830a 0x4140a880eb019e 0x3472082c185033e 0x33c0078065147a))) (q (q (w 0x2744052400f81d6 0x121c1e680670a12 0x12425484ab0552 0x2960b280aa8093) (w 0x196c4e88c571801 0x12a41d380a508ce 0xd1402480d50216 0xedc19d800f118e)) (q (w 0xedc19d800f08b6 0x11440c2819f18d6 0x1b8437a400f820a 0x335c1ae89d30256) (w 0xe141c388d30f5e 0x25c082800f06ce 0x3e1c6845100fa 0x44a024c0f11555))))) (q (q (q (q (w 0x44a04bc0d301d6 0x12404b81ef008e 0x3332024c33b01a6 0x6140cf80490cea) (w 0x3e00782c10006 0x328c4fb818d185d 0x25e0a289588093 0x124163818d0829)) (q (w 0x67c635800f0396 0x1d4c016890e814b 0xc01b85dd0bc2 0xb1c052874b071e) (w 0x3c0cf81cb0092 0xb43b840a598d6 0xc47985dd0ede 0x29401b82c7071e))) (q (q (w 0x31ac0cf81cb0092 0x1261d4802d801e 0x193c2b488270949 0x16d42698c11176e) (w 0x29646886f10ede 0xdc082c38f01fd 0x98c13884f9014a 0x1da40168367033e)) (q (w 0x124007873918d6 0x2961c6838a8093 0x126016800f0092 0x29600780a50059) (w 0x1d2a085c90f1081 0xb1c2ff41458686 0x54601680a504e2 0x3c0c6868f0ea5)))) (q (q (q (w 0xdfc0a281510092 0x3c635807d014a 0x296024802d06ce 0x159a0a2cc6b0851) (w 0x1884143853910ee 0xc10381b91166 0xa141c788790e9e 0x42a0a8c18d00fa)) (q (w 0x98c1388151067a 0x1d4c176836718d6 0x3c0a2838b031a 0xe340528049005a) (w 0xb413885fe8093 0xe341c5804905a6 0x5fa016c00f005a 0xc3432786011502))) (q (q (w 0xb4c1db81f3061e 0xb40c2819f0676 0x1dc40c68752805b 0xdc2ee80970093) (w 0x3c635838f0006 0x1244214097805a 0xb04001802d0cea 0x3e0078c6b012e)) (q (w 0x1dc4f18a81107d 0xa7403e87690e0e 0xcec1c283b70006 0x31ac0078cc1030a) (w 0xe3c00783af033e 0x3ac023878e805b 0x31ac0078cc1033e 0x1de1a081128093))))))) (q (q (q (q (w 0x12aa04bc0f115f5 0x1dc01c40a587f2 0x3c0cf8185014a 0x1240c281110092) (w 0x3c43614039833e 0xe60cf80390093 0x2e4445882130799 0x1de07883b70682)) (q (w 0x267c61b8197185d 0x1e3a052c2cf0592 0x206a006c009001a 0xc2f1883f07ba) (w 0x42c361878e8217 0xe3c00683ad006e 0x33040cf8039019e 0x5160168c6b001e))) (q (q (w 0x1dc3c7810b006d 0x6141d78145070e 0xe3c01c80cf01aa 0x3c660802d014a) (w 0x1de31e819f18d6 0xd641db83870019 0x29403b869f068a 0xe4067802d030a)) (q (w 0x31ac0078cc1033e 0x3c1d785ea801b 0x341c7800318d6 0x118c2e9400d8722) (w 0x231c64982ea801f 0x1c2c0d6883e805b 0xf6c4bf40399002 0x19c03283cd0012)))) (q (q (q (w 0x19e0c289828013 0x19c03bc5351179 0x19e24c800d030a 0x19c052c53508f1) (w 0x19e24c800d030a 0x34052c1850149 0x59404b410b8932 0x2204bc52f0a0a)) (q (w 0xae408b811101aa 0x3c404b88bd005e 0x340c280670216 0x14d44d840098932) (w 0x126400681850012 0x19e690883e8013 0x63a04bc1f10fc9 0x1bca078c187073e))) (q (q (w 0x2892085c187132a 0x276c45b40f381e6 0x3bc1cb80030bc6 0x44601b800d033a) (w 0x20fc4ed8d190fe1 0xe5c00180370bc6 0x8c20a2c397094e 0x51400680ef0612)) (w 0xe5c25086cc828b 0x51432089db043e 0x51608880090106 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1425454),(2,1794187),(4,14429511713),(6,14429986849),(7,1098996516981465202),(8,79172287078433),(12,1121446889112690720),(13,9150643533480057020530),(14,16175128777),(17,581901339631721300074712416320),(18,8670956108524597166144),(19,1058472920454586482),(20,1753174),(21,16174669969),(22,460567799948254469769303048328),(26,131956093378672),(27,110),(28,8486511185785705512993),(29,4169401058205087760416),(30,12953460790),(31,17614137151156894483810860039812628497),(32,19109802622433807865576990167013924910),(33,14430052503),(35,869281600038428811),(36,14429659271),(37,14362820694),(38,1080950779638833182),(40,16108044342),(41,1115163859590176713656726126375146872920686598),(42,1080951331609247855),(43,75264524655622965469823188),(44,1058472920454709362),(45,13758505099),(46,1058466323385147527),(48,896269657999597593),(49,9187293788211378331784),(51,8486511185786645037089),(52,10268098593),(53,720663361889681547),(55,4243161012352741466143),(57,8671010164365583343730),(58,71032915162900064906256417),(59,864779099989737505),(61,8486520207831186391151),(62,442401),(63,6494042131851751071879),(67,8670987616130876752011),(73,1013393482733314071),(74,126456722620463),(75,8265006138415519318049),(77,15100780598),(78,105563720744993),(79,1121528813869924466),(80,131956496031856),(81,127004197453847),(82,105563720712225),(87,16108011679),(88,34456525915544701768908806),(90,128102769434758),(91,8117414157133615882380),(92,1080944732324888602),(93,1805998431794724936),(98,1824012830304206920),(99,1080987617304920175),(100,71032915320488666857955383),(101,3624255518),(102,968356389431500826),(108,1058466873409618054),(111,9150287688078612643871),(113,14351814606019314769930),(118,8671010161618616205426),(120,1013415479879073825),(121,120410952949907),(122,1121528813870399654),(123,15101132957),(126,292766415130451997),(127,783713204232380446),(129,16108011574),(130,869281597152419870),(131,8855301933380123099169),(132,9187564043215508561952),(133,1013415479879106593),(134,136904701649097),(135,71032915162892918080675873),(136,1008924524702564385),(138,8670956050796142583839),(143,981886983817388059),(144,58829979475997),(145,14351832620417824284678),(155,8855446040868127424544),(158,1121528812058190005),(159,716157013416132753),(160,4280153592885766742048),(161,120410952581174),(162,1008924524702474273),(163,124808730665010),(164,544998782669348889),(166,544751652587908354480348020884),(167,41377089701773414897772038016370728986),(169,8043645194137707954209),(170,74961665822245421532766266),(171,1747451636638908488),(172,117658348617751),(173,118211728736406),(174,9150666030031139471392),(175,1837523629186318408),(176,75262495293066586417733690),(179,10671218791),(187,74962256302711064495333524),(189,1035930179346415677),(192,1728663),(196,995362044612632608),(205,72542411870112066520211481),(208,5866771764703640297614),(209,864777999537676319),(211,1008856350216077344),(212,1008911879848984609),(218,15100797085),(219,8153978844570387439647),(220,4206294548001438785567),(221,4243142982560129671193),(222,1117016413451837497),(225,594281041185772047739929419807),(226,15053047625036465766440),(227,1053969319686619251),(229,869298093518168209),(230,14430027927),(231,78071231864854),(232,4095659120107291377690),(239,91819019944070),(240,94018043199622),(241,8855301933377975492641),(242,124804368777350),(243,9150580471538388451442),(244,14905419600110310195234),(245,92918531571846),(246,95117554827398),(247,99515601338502),(252,132506923409594),(253,67706930159792552986853409),(254,4243188036150737166358),(260,10847144907794660253702),(261,9187537021625127215218),(263,1040455773166362759),(264,1058456975187476648),(267,1121523863517569138),(269,1843293),(272,129208120254578),(273,131956831944751),(275,15052993577442018517068),(276,1080966172868739123),(277,8043645209524696244251),(278,8264938578374802260001),(279,136905372278830),(282,1058470171944370350),(284,58033826439365945212018721),(285,517949695235383322),(286,4421956529799942870716990785560593),(288,1121523863450353816),(290,15772377230),(291,36574249190841887035416598),(292,16108011567),(293,74962255757701284964335647),(294,837765199746654346),(295,65892065271962112452976664),(296,1116998270368292880),(298,292766964819157017),(299,50581494669338),(300,581901642268941527355403157560),(301,2028481148540480599765180678905882),(303,136352327991353),(304,129206173704365),(306,74962293214232856642355314),(307,1080969474289303585),(308,15705358383),(309,297140067799297413374777327688),(310,136905372786861),(311,9150422813657874776121),(314,129207382007942),(317,127008291586190),(319,15101075613),(320,36272091640008665385730100),(321,4243188036149193433119),(322,1062978720179241074),(324,1121531011081502901),(325,436899197002973215),(326,71032730817074664121368737),(327,74962256311732561495261298),(328,11879637135),(329,4464630029828477116471),(332,1058472919314063474),(333,391858252256043039),(335,102816485367922),(336,99517816004722),(337,66528238960728),(338,15089702383366206349318),(341,15772385499),(343,123616834470152191827386402),(344,33853944816845430664527916),(345,1163339),(347,128101225529400),(349,918844285683703957),(351,33550089823267360696696854),(360,132506654679185),(362,134154512908402),(367,2312442299146564760276648040136722),(368,2312442301262406305528384630046738),(370,129208120270962),(371,869273900369584161),(372,963886332492996754),(373,102266662445202),(374,6862900449929494741025),(375,842271545871089778),(376,15705333875),(377,9150643533478379274354),(378,925799),(380,843823),(382,1837523630058872904),(383,30225322453892447301099559),(384,34760712756848120325087279),(386,75264524655623513480536238),(388,6509830169),(389,66528171851864),(392,8265127745504016564378),(393,1058466323385000083),(395,544998783004975163),(401,61029405171737),(402,123617129618052973334986786),(406,127008291610829),(411,594269254159224477484390285342),(414,925803),(420,4243043903368260214809),(421,1058466323385000050),(422,136901345615986),(423,1121528812594921645),(429,1053928081825964123),(432,1085466478256726191),(433,136905574195431),(443,15089887047995372142626),(444,15052993577442286829597),(449,132503030833198),(452,65892287042749350055206967),(457,8892384610648331813041),(464,8892109854235006476430),(465,136905372541043),(466,1121528814138736845),(469,53332220182560),(472,66528238960696),(473,581901642268923509110079570054),(474,131957100691567),(476,8671010166566418759794),(477,66499000662538279307149450),(478,1058466323384975474),(479,1121520566324584562),(480,136128234594249886674055870498329279717410),(483,118211795902578),(485,792727004046802990),(486,14228750536),(488,1468229558448218118),(491,1121528814138876129),(492,8080637785666051260531),(495,4464630029826665177143),(497,287235942948317587565823270984),(502,120410819158130),(504,117112149532786),(505,544988887064903712),(509,164715941687857759844141345918672230096930),(510,1116998273186873401),(512,1035951066040360999),(513,132506721837201),(516,8855225365589321105520),(518,26296534905579585648459807),(523,1085495057907671072),(528,50582702751789),(531,15100780697),(533,58337017197027276717432967),(534,8671014676762310541426),(535,13557424267),(536,72544293924472767756083348),(539,544971293066715168),(545,15772262542),(553,12470404365078758055954),(554,4243142982560062423071),(555,12470512453668838203410),(559,120410684416114),(562,7785513052),(564,7248511036),(565,7785513020),(567,53332488618016),(568,7785381948),(569,136905641074802),(571,8855419042361449373723),(572,1008911880251703329),(574,9150296665039216836638),(575,121510397894811),(576,53332220059677),(577,8486511167094544711713),(578,1040451924875460755),(580,436899746758787103),(581,7859263322892843270280),(583,127007821758663),(584,1121528812595151024),(585,8670956121171866927218),(586,8855491084562257862679),(587,517964540790104138),(588,14429708423),(589,123709756252193),(590,48384350765078),(591,48384350666774),(592,1425511),(593,1302631),(595,128657894260832),(605,1053928082295873564),(608,9150639008438341681184),(612,50583642456138),(613,50583642456090),(614,50583642390554),(615,409872651033993247),(617,15436898419),(618,1008889883777048600),(619,129204025663563),(620,990912328974811250),(642,123709890822301),(643,9150643533480191475826),(645,1044962122310992040),(646,508960090112655377),(651,8486416584904092278831),(652,75264524642039038728429600),(653,1121514519010951282),(658,132506856521931),(659,1058472919313989746),(660,1017933926604423282),(661,436897547735531551),(667,8338910223695174844530),(669,1121528813870358643),(670,194620672491619),(671,121510733349021),(672,1058473471284658290),(673,544999332425162777),(674,15705358563),(675,124259646742642),(676,74961555222847426533671026),(677,119861129666661),(678,1116978473857392668),(681,1053968771675185248),(682,66496713050082214595928203),(684,124258908258418),(688,1116976276444995638),(689,124259109585010),(690,15101075609),(694,544998783340470301),(695,123708481183889),(696,1040455772025503878),(697,8855220860884947009568),(703,1117015867520909405),(705,13724918087124272185396),(710,35738154893344),(712,98968060395688),(713,1085494518957547689),(714,1080993112984207494),(715,127007150432391),(716,639561180704817178),(717,1117024664621220008),(721,3948017612971368210458),(723,995413728840712327),(724,63228025987101),(725,67707889543593025895661600),(727,65894353240215193989414934),(728,9150643533478043730034),(735,58034047669667897658761280),(737,4169464113549485244465),(738,4280144583487153201202),(743,986399382491603098),(744,1085466478256726161),(746,123709890977992),(747,131957301805228),(754,1117025214444388494),(757,131956428505135),(759,36574175444400737622622240),(760,9150666051479267893363),(761,129207314423967),(762,55919313131750608111542412),(769,1085495068377850032),(770,4685796232327918636607165634232434),(777,9187564045425672831090),(778,1425515),(779,8264852966545400725554),(781,986399381619105906),(782,990912325082046578),(783,436899747497443360),(784,1017933926738903154),(789,15771885707),(791,1121530463406276722),(796,16712081577),(800,716158662482206859),(801,5313171253318463701024),(802,292766414593564689),(803,544999333096521784),(804,70730425097768615562149937),(806,544983388365709337),(809,136904768725107),(815,105565599793213),(817,1080930438875078768),(818,74960485050441682538389526),(819,8633760840166997958711),(822,1017931727581429874),(823,1017928976990093426),(825,8892389092256384262289),(826,925743),(828,8043645194136902647841),(829,508942495779127313),(830,47455983803686217311174796),(832,544999333096251417),(833,14315123789751604543522),(834,8043744285425212391538),(835,616562451916671906465533198450),(837,15089887040847405711394),(838,14499591230488700059682),(840,129207784300683),(841,1085496717980950733),(842,3187043),(844,3186983),(846,262473513392659557448776220682),(849,544988887400505376),(850,7563957791726800871560),(851,136905372475561),(852,1117015863091470423),(853,2434136759790973803798492227059736),(855,1058472920253817031),(856,69520318880206195565912095),(857,3187015),(859,614090803299515423445540855840),(862,15101288648),(863,18136064262251954204524566),(864,15503802569),(865,14429634695),(866,8855446079355061403737),(867,3187027),(868,3318099),(869,711649014735487006),(870,1035908187906162790),(872,1080944184179867760),(877,120410952876146),(881,1116972981198831736),(885,1053922586415644778),(886,414381198463688735),(887,53332421574688),(888,876591),(891,396364600662482975),(892,436899197540114464),(896,8670987639220351754290),(897,1008926173902381086),(900,36574175444400187866800160),(904,74961444137018329305636886),(906,1058472919582457970),(909,436899197539835933),(914,1080987063321100335),(922,1080988716816547951),(925,517964540790104090),(926,292764765259030545),(931,72543592795042589885022240),(934,414381199000559647),(938,9187564043223227007144),(940,136349642924089),(953,59379802398749),(955,8670987640871700512906),(956,94012271190066),(957,80273610948662),(959,837749804301860922),(961,1067473522573025395),(963,4243188036148857888799),(964,1080990369036755034),(966,981864992377716826),(970,136905372278937),(974,8634085138376321482785),(975,13288988817),(976,1116972981198831730),(978,71032472414028946530689139),(979,106110456291358),(980,8265123235304366096417),(981,129206240100406),(984,74961887327307085369761824),(985,1121528813870276723),(986,136904701190297),(988,66524815990816),(990,117269494144196338226946082),(991,292764215570325529),(992,436899197540114461),(999,129208120205513),(1000,8670987621623938113618),(1008,8634085111984552419361),(1012,16108011694),(1018,136903493353586),(1019,72543814183016161840848928),(1023,1237127),(1031,1121531011081502834),(1036,981902372550991895),(1038,569518310358074453935916441632),(1039,6862900447730471485473),(1040,8043492068447883051041),(1047,132506856521949),(1051,1058473471284396146),(1054,131957100101662),(1058,436899197137412127),(1066,129207314342035),(1067,1121520566325100658),(1075,1085464275340656696),(1079,4206294548001774329887),(1080,8043618172539943665722),(1081,1572974),(1082,1080969473349263407),(1084,131956831797359),(1085,9187537018878160076914),(1086,97311141593120),(1088,9150621011629736509529),(1089,1058472916428152946),(1091,13557424273),(1094,8264979067335235330075),(1096,136904701657289),(1097,118211795402866),(1098,8486484160886587252763),(1099,544971292731129894),(1100,129207382008018),(1101,50032745603101),(1106,1117025214578606280),(1107,4464621008333423632416),(1111,121510330515570),(1115,8486511185786510819361),(1117,98416425255046),(1118,1008911880251637793),(1119,35738087718944),(1120,9150593986729276547159),(1122,6493961064309679333511),(1123,102266997989522),(1124,35738154827808),(1125,8634085138375918829601),(1126,725165861937872960),(1128,12952387614),(1130,508942495779119121),(1131,63778922700859),(1132,69823804902845401920643094),(1134,66196141946249930454310970),(1135,864771402066083904),(1136,1008886590141939808),(1137,544971292999614496),(1138,15503909066),(1140,15503450247),(1141,8670987639222433071242),(1143,118211795427475),(1145,11677851755),(1146,1049465171377447046),(1148,901185),(1149,1080992568060010586),(1150,981838050986737696),(1152,864777997994369054),(1153,1117015867252219958),(1155,1117015865775882297),(1157,131957099716662),(1158,16108044518),(1159,8633787881006215995425),(1162,16108044462),(1163,15905751100),(1164,74959267578856266007511130),(1167,950307354829053983),(1170,436884902009765920),(1171,14362001441),(1175,544998783004975133),(1176,129206375014545),(1178,1080992564033478686),(1179,4243165518152532975647),(1182,75264524651112766155096154),(1184,127008760782983),(1188,544992183451983894),(1189,1058470171004756141),(1190,98967590600758),(1194,131957100232815),(1195,13490184327),(1196,1053965469784858720),(1197,53332421459994),(1198,66528171720760),(1199,15503310983),(1200,35737886261277),(1203,8486150854382591680561),(1205,517946946456313882),(1207,91812912316438),(1208,62129588420650),(1212,517963990832963606),(1213,74961444308155115078303774),(1220,12027777075204449492998),(1221,132506654736553),(1223,837748149664858128),(1224,1116979576859156510),(1225,9150639008432972570679),(1226,15100747921),(1227,8633940996796946661425),(1232,127008761372838),(1234,94012271190042),(1235,544971292999606304),(1236,292766414727798813),(1240,1008911880251736097),(1242,1116976274834137143),(1245,463901551636111382),(1248,517946396431958042),(1250,50033282244637),(1253,129207314727054),(1255,1085496717980688557),(1257,837768498281513018),(1259,522480784801194034),(1260,517946396499173414),(1263,7859263336087452590230),(1265,463901001410535438),(1267,517946396499173398),(1268,35737886392352),(1272,7584096303),(1273,9150593972440189042721),(1276,1116998271307816990),(1277,864790096045736000),(1278,5829873738865827004446),(1280,1117024661869035577),(1281,129207314825370),(1282,968389380619354264),(1287,15503794318),(1288,14430052502),(1289,47758178121861162047299614),(1296,13557424287),(1297,14430060745),(1299,1121528814071767261),(1301,7932964726946336424000),(1304,4280162589091381600311),(1311,4243165518152532746269),(1314,8121073761),(1317,1044962122311016622),(1319,8117553791805231087658),(1321,32040223946949318993838090),(1326,15772377286),(1328,35738087735338),(1329,35738087735322),(1334,1080990367291924544),(1335,7583834159),(1340,136905372786864),(1342,8891875626916033855513),(1344,1892567),(1350,13288857745),(1352,12885745711),(1354,11677868097),(1355,15772434571),(1360,132506923581645),(1364,409860555399315487),(1367,136905372541104),(1368,136905372827879),(1372,32040223946946570214768650),(1373,1058472916629209118),(1376,1302574),(1378,50031738896413),(1380,1654855),(1381,409863304178450463),(1384,53332488683552),(1385,11879440430),(1387,126458200146120),(1388,544988887132012576),(1391,103907808591898),(1394,7121289988699447361689),(1396,1080992565912526906),(1397,127008761045127),(1398,436884901942657056),(1399,3357600187829664874527),(1400,508942495980576800),(1404,544999334170386520),(1406,95668787273871),(1407,127006881923171),(1408,391843957598208031),(1410,436899747497394202),(1411,63777848959036),(1415,981886976972283931),(1418,1581102),(1419,101709188128800),(1420,121510666248348),(1425,490925348692049965),(1428,1085496716369961130),(1431,1085496717980590253),(1433,1080993118353596618),(1437,134705409056850),(1440,517963990765748250),(1445,15101075601),(1447,127008761372846),(1449,123709823656093),(1451,16711614581),(1456,5903674262249740066952),(1457,4243192539750297198647),(1461,277331515939561726010775109666),(1463,990912328639144093),(1464,13060817284972170494002),(1467,132506721984657),(1473,1085496717511073962),(1474,132506856513737),(1478,127008761258150),(1483,66528238829624),(1492,136905372278929),(1493,129207314538641),(1499,136904768495769),(1500,1121528813870399662),(1501,132506923385005),(1507,32438948716573),(1509,544998782937817117),(1515,1531950),(1516,8707921672960638042284),(1518,1080990366889271354),(1520,136905573703833),(1521,58034195243617188531666975),(1523,1080993118353195178),(1525,1080990369439408224),(1527,711653963477475462),(1528,1085496716437094571),(1530,1761415),(1532,109407246106646),(1533,517963990765395997),(1537,132506654875817),(1540,1117012564825276509),(1541,136347294523446),(1543,4243161012903638130719),(1546,1058472370967855304),(1547,1040418382992457758),(1549,6789108968389319221393),(1550,1053941280395296874),(1551,896279553872953431),(1552,128658296397871),(1559,1008905284121591904),(1562,4243142982560129671199),(1564,1035926881885814886),(1566,391843957598109727),(1571,914293952449568855),(1572,136905372786872),(1574,15100797081),(1578,1080949679992610877),(1580,914281307998478367),(1583,15503335559),(1584,129207382007955),(1586,57128534099272615930732680),(1587,15772377223),(1589,1843233),(1592,1085497256930926624),(1595,35738087784480),(1596,16712007737),(1597,33549868457832127775588374),(1600,132506923409578),(1602,132506990272685),(1603,4095429416182511689750),(1604,544988887333396512),(1613,69521130730605173451858054),(1619,70728027219221609805037674),(1620,1053962166686457949),(1622,65893541236683935987531798),(1624,111606940524570),(1632,1008893188419747873),(1635,981883686357368922),(1636,1116978477548707933),(1637,5829855727767865974814),(1640,869295894763380881),(1643,8043649714780571410522),(1644,9150422816962517073970),(1645,8855139778499065561119),(1648,7896044216647773003834),(1655,8634040080387332194393),(1656,8486484144393913065499),(1657,9150593984536695742522),(1660,1053968769125048378),(1661,1053968771272532058),(1663,1062978718233141423),(1665,129207313866835),(1666,9150666047630171045977),(1669,1117024664419237999),(1672,8855473063568490938479),(1674,1080993118353580179),(1676,15771771019),(1678,56825306493165181198278796),(1680,8486367051903113371681),(1683,1053968769527701568),(1684,8634112134683976319087),(1687,864776896872423488),(1688,1053968767246000158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2035c12f00d5 0xc00689e31502 0x60c03880690073 0x1c1c15388e1025a) (w 0xe5c00180090ff6 0x340d480ef00d6 0x2d45b04069830a 0xe414e88750c02)) (q (w 0x8e4096818300e2 0xc035806900fa 0x3bc0048185072e 0x4440a2800d0352) (w 0x654386400998d6 0x78c4214039982e 0xf1c23982d480d3 0x1c617a884280d7))) (q (q (w 0x1da021c0431421 0xa03bc00d030a 0xac00140b5810a 0x176c2f1826701df) (w 0x31ac0338077006e 0x2f82004c00d0012 0x2a04004400d8c6a 0x34c1c081688013)) (q (w 0x9440ca89f880ef 0xc62f82688223 0x1e7440187e1072e 0x125c2a441458a3e) (w 0x34741ff84e3144e 0x255433e84390aaa 0xc00489271842 0x20cc01b818100be)))) (q (q (q (w 0x4bc3208079072e 0x1e741ca81450dd6 0x200c3f081a50ea2 0x1bac002851f1196) (w 0x4b409f405f828a 0x6943a8805f01d2 0x200c3ce88cb0fc2 0xcc055405f8a3e)) (q (w 0xe1c1c28c1d059a 0xcc632818500be 0xe141c38c1d0682 0x245203cc05f030a) (w 0xcec1db82c105a6 0x72c0c28065183a 0x3e2032c05f00f2 0x33442158113194e))) (q (q (w 0x334460e80d31a3a 0x1e40e58009030a 0x1baa055c06500be 0x347405388c5009e) (w 0x30741638065030a 0x1e40e580ab0676 0x307416385f500be 0x72c0c280ab0676)) (q (w 0x13e032805f00f2 0xd1419d873b03cd 0x347408d847f09c6 0x30c05e88330226) (w 0x33c05b8d1d026a 0x61403c8065009e 0x13e02f8009124e 0x13e02783090e61))))) (q (q (q (q (w 0x13e0278011006d 0x13c487839100bd 0x1961a28c48809f 0x2a0441184b310d2) (w 0x308458a40799842 0xe343f640a7806e 0x2de1c784a08157 0x2b4205eca8110ba)) (q (w 0x1192061c04f1952 0x219401b828b0bd2 0x193c6548c490c46 0x30c2598869068a) (w 0x208c1c8876f009e 0x30e0538833017a 0xd5c18e827d1629 0xdcc21080ba81a7))) (q (q (w 0x2ee19c86ab0d5a 0x2ec17b82fb08e1 0x2b4410c84af0962 0xb744f3831d0d46) (w 0xe6c027884d0f2e 0x1f5407387ed01f6 0x2f441183910ede 0x1f5461a87ec8177)) (q (w 0x2f441183910ede 0x127c1f483aa81d3 0x3ee27a82fd044e 0x4b63ea82051629) (w 0x25ac1b9836f0d15 0x86407d812d054a 0xb7405d80e9063a 0x13c42687970fda)))) (q (q (q (w 0x1f5405e882301ce 0x2b4205dc3910ede 0xe3405d40e9809e 0xdc4c4829a8177) (w 0x4c1f381570d66 0x104417486eb079a 0xc26e84df0892 0x5b406a80cf071e)) (q (w 0x1f5405e8823109a 0x13c427a83910ede 0x138c27c87510382 0xc408b412d8186) (w 0x104417486eb079a 0x137426f83ed0302 0x13e43a884e30c3a 0xe1c1c28c1d0682))) (q (q (w 0x1d440e080bd025a 0xc606180bb09f2 0xfa40ab86b307a1 0x178c03c852b0dee) (w 0x4c1c7800312aa 0x4e409a80370dd6 0x13d427887510062 0x208c027884d09f2)) (q (w 0xe443b787d5017a 0x1e44aa40138186 0x3a2018c0370006 0x4e1c780310026) (w 0x2ee4182839314f1 0xc01b89551842 0x195c5684031871e 0xc6c17f83550d02)))))) (q (q (q (q (q (w 0x37426183310632 0x2b4400a805280f3 0xcc4080831b15b2 0x1e5c03c81270986) (w 0xe3c001804f109a 0x1dbc06e803110d2 0x2ac00987310faa 0x31436940138722)) (q (w 0xb9403088d8802b 0x1865fd873e80a7 0x215a03cc2470939 0x7f43f140ab87da) (w 0x2f622788448177 0x203a061c0bb0fc9 0xc7c43e40c5880e 0x406446882a81d3))) (q (q (w 0x22fa020c39d0081 0x33cc0614117855e 0x4b60738078824f 0x1e62d780790e21) (w 0x170c492412f81ce 0x100a09cc4e706da 0x33cc377413f8b0a 0x1dd20a8c7e3028b)) (q (w 0x21a20abc4b3017a 0x1f520b1c8630bbe 0x10463b41658bbe 0x1843e5416b917e) (w 0x2bc40b540618136 0x25ac04d873e82d7 0x1f4a0b7c36d1796 0xda0b9c7d70bb6)))) (q (q (q (w 0x216455c417f95d2 0x63625d8752830f 0x112c2598045030d 0x1bb41aa83ef0832) (w 0x13a424484cb0e36 0x1c6038883e830f 0x21020a8c1510fc9 0x11f20c7c843067a)) (q (w 0x67e3b0819d86da 0x23242c682b504a1 0x72e25986f6834b 0x1f320f3c58f0a09) (w 0x8ec3ed41f1934e 0x109c39341f59012 0x1fe40ba81530322 0x7f609581f482a7))) (q (q (w 0x1d0a103c65f0b19 0x12a109c723084e 0x87e06d80e700b2 0x44c01780c101f1) (w 0x269c3e540c18232 0x5d40a987a881f3 0x54e540804a8233 0x133c1ff8c1f0869)) (q (w 0xcac30b4231889e 0x8c448184b305ba 0x5143f2423982ea 0x1d042138126828b) (w 0x150c07389c50e42 0x1894540804b089e 0x8e2093c7f30f86 0x1f120b7c12b02de))))) (q (q (q (q (w 0x2a04025816f0526 0x2102093c12703fa 0x5be43487d50396 0x72e2138a7d0e41) (w 0x1fcc1fe8145040e 0x262a11cc04b0fba 0x158c00d868506c2 0xa641ea83cd07e2)) (q (w 0x1a443d08aa1165e 0x241a11dc2e515d6 0x10d41ff8c7712b6 0x15fc2d142478256) (w 0x240c0d342638256 0x5bc1b68263134e 0x1fea0b7c247079e 0x5be0b788091912))) (q (q (w 0x226c01b859f08d1 0x1f5404d873f09de 0x109c60441a786da 0x264c195875903a2) (w 0xdb40d38c77006e 0x3dc3a141a78256 0x2e140d388030242 0x8ec11c804b02de)) (q (w 0x5d41cc81271502 0xdb448b8c70824f 0x3e441c416f8c4a 0x49e09387e30ff2) (w 0x200a0d3c4e30e75 0xa4c4f942398de2 0x244938175012e 0x14cc0db8720848f)))) (q (q (q (w 0x6140c88247132a 0x68c08c8009124e 0x6de093807d02ea 0x2d041ff8bf90869) (w 0x46422781b70456 0x24493807d01ce 0xa840a641b7824e 0x33c35785470ac6)) (q (w 0x1e842b888eb1106 0x317c172823b1a32 0x8ee01584a6829b 0x240c28479029a) (w 0x6dc29a8199013a 0x49c0ba81850346 0x98e0158614848f 0x91c3fd814d00be))) (q (q (w 0x6dc04e853508f2 0x49c0c280090346 0x2a04679405f82ea 0x5362598152824f) (w 0x17c3eb8a010385 0xff401d87e4836f 0x6dc0fe81c3824e 0x2a041f9804a848f)) (q (w 0x9c64838251088e 0x1c1c143c70902a5 0x9c6138867b0df6 0x2a04025844f0b31) (w 0x9c4042812b0533 0x177400181c3048e 0x1f2a123c1b7006e 0x20e441a882b050e))))))) (q (q (q (q (q (q (w 0x1fca123c05f048e 0x1bc02541fd83fa 0x21421d8a81079e 0x229c00188d50dfa) (w 0x6dc0fe87c307fa 0xad4322873e80df 0xcac128809b04e3 0x9c437d41fd83fa)) (q (w 0x2a040258c350136 0x21414c41fd83fa 0x7f401b85dd0006 0x91c0db806f0256) (w 0x2a0440c89e680df 0x1f8c41c87cb0656 0x241c61a406f80de 0x249c0ba809700fa))) (q (q (w 0x6de03780090332 0x41e08389950e65 0x7f637e89950e41 0x44603e811113cd) (w 0xc08880850b31 0x41c0fe812b0cea 0x5d4227807d01ce 0x6440ca892700be)) (q (w 0x4460db806f0012 0x44433c89950e4d 0x5d40378191036e 0x2c0431f8a3080df) (w 0xb74540804b181e 0x20243ee87f90f8a 0x70c3f7406f80de 0x446037822100be)))) (q (q (q (w 0x60437780591a09 0x17c05c88430cde 0x4ac03782e50442 0x3ac02c41958222) (w 0x70e3458226836f 0x694272850d06d2 0x1e8c42c86b70e26 0x3042ac41a5908e)) (q (w 0x153416b80cf037e 0x6941b6818706a6 0xc843ac81b70096 0x17c0ba831f064e) (w 0x884423812b0b3a 0xc57586910dc6 0x4443ed80370bba 0x44603782e5032a))) (q (q (w 0x158c38989310799 0x7fc16b82b5171a 0x44418d831913d2 0x87c01b85dd0006) (w 0x65403782e50fb6 0x111c04282508223 0x1cfa0c3c52b039e 0x36c32187c11836)) (q (w 0x6dc0258903030e 0xcac3ac89070ef6 0x4440ca8221063e 0x1bc172869115d6) (w 0x1f34481803a830f 0x7fc16b82588077 0xec10f831b1602 0x2a5201dc04b05ca))))) (q (q (q (q (w 0x444540803b030e 0xee0378221032a 0x44601d805f02fd 0x1420c3c33d10d1) (w 0x23420441958656 0x17c1b6815c834b 0x65463b415d8222 0xec088815d030e)) (q (w 0x23042f7403b80be 0x8844158a810096 0x44641c832b106a 0x1f2c08888fb11f1) (w 0xee037805f0076 0x4465408c890095 0x1fe403782210ff6 0x200a0aec03b1012))) (q (q (w 0x20140ae8187867a 0x5da01dc05f0076 0xb9441b8b8d0576 0x16e02d877682bb) (w 0x24c40ae81ff1879 0x241c01b85dd0006 0x88423c88bd1086 0x5d404e818500be)) (q (w 0x249c03e819900de 0x1e720bbc03b0012 0x6640ba8843067a 0x6440ba8106832b) (w 0xe44ca8730836f 0x6540db80370bb2 0xec02f819102ee 0x10c201cc06f02ea)))) (q (q (q (w 0xa545078285051e 0x33c498808502ba 0xdc2ee810f0006 0xb9423c88bd0ff6) (w 0x5d404e81850442 0xe402f880500de 0xe440281870076 0x19d43f7403980be)) (q (w 0x173c08d81f48077 0x1f6c16e89a90eae 0xe420786c10fe6 0x2a04096804a80bf) (w 0xaaa037c1270f86 0x1bc18b810f89c6 0x45202fc05f0072 0x1a8c025406f8892))) (q (q (w 0x117c4418a02822b 0x1c5411a8aeb03c2 0x103c002805f05ca 0x2b2437b405f8072) (w 0x1f14540804b0966 0x103c02f87fb1012 0x109c3ab405f8072 0x197c21b412d8e6e)) (q (w 0xfb444180ec82bb 0x17520bbc2e50a52 0x103c15581878d82 0x17e01c805f032b) (w 0x1b040dbc53f0555 0xbc24541f5881e 0x5d424d810a83fb 0x9601282448217)))))) (q (q (q (q (q (w 0x121406d80eb0cc9 0x144d0820f03be 0x17040e141df8fb6 0x70e2378469083e) (w 0x83e156802b0e25 0x1a2c07d81c315a1 0x21a43d18859041e 0xc84193836d01ce)) (q (w 0xdb4107c8c90fb6 0x77c02580e713ce 0x211c43487db11e6 0x17c01b82f10fe6) (w 0xff44ae41df8072 0x9460ef8247824e 0x94212ccc350fa9 0x21b20efc1df02de))) (q (q (w 0x1b42128c8690bb2 0xcac12c85d9006a 0x25540258aeb04a2 0x77c48585f115d2) (w 0x1402f82f1006e 0x98c45e41df8072 0x17c0ba879d04b3 0xcf4421426383be)) (q (w 0x1e740cc826304e3 0x77e02f817503be 0x1a8c1b8832506f1 0x1bdc29583e912d6) (w 0x98e259811d186a 0x1b415e82730bfd 0x138c0b8816d037e 0x12cc002836715a2)))) (q (q (q (w 0x98c3a180cf026a 0x1712067c7810ffa 0x247a0b8c62505ba 0x140c21a84db079e) (w 0x33c12f41bf880a 0x98c3a18135037e 0x1f143c087fd1012 0x2a0402581711602)) (q (w 0xdc4798aeb11be 0x1417887c505ba 0x200c40487dd0072 0x9640ef87fb00be) (w 0x77c02f880302ea 0x5c619e8804819f 0x17c0ef8803019e 0x89c22b849c819f))) (q (q (w 0x13cc0f4868b0d92 0x96c193823709ee 0x3f41aa82db05b2 0x39c08e836b1352) (w 0x7fc1078c3c81fb 0x1f6c1ea85870aee 0x2344af41bf86da 0x14fc30e86e303bf)) (q (w 0x1d5c01b88f3037e 0x1314540804b01fa 0x21a43f987a310b2 0xe400287db00be) (w 0x3f4128803681fb 0x17c0ba89f3108e 0x77c3bd40fd819e 0x138c27c873f0c3a))))) (q (q (q (q (w 0x1f5402588f30d46 0x73a0a1c0050286 0x1d0430e877f011a 0x39c25980050902) (w 0x6fe1958c7709c6 0x1a8c0df840d0005 0x50c1958a810096 0x33c07e805f006e)) (q (w 0x7c43f241438072 0x14207ec0fd0286 0x8ec45e414380be 0x664138819902ea) (w 0x5d402f80fd0f3a 0x237c30e8d2e81fb 0x6240e7808d15a2 0x2a0402584b301ce))) (q (q (w 0x2024067803711e6 0x1f143fd805f1006 0x33e01c800501fa 0x23cc2ec802b03c5) (w 0x1fec06788bd10e6 0x17c0ba80fd1006 0x3f65c286bc819f 0x50c067803900be)) (q (w 0x23e44d382508287 0x3f40a1817f82fe 0x50e067805f0072 0x50c40180fd02e1) (w 0x42c067805f0072 0xda01cc039019e 0x5943e940cf99f2 0x48c41686828217)))) (q (q (q (w 0x138c23441438256 0x22fc02087da82cb 0x218c3f985e318ee 0x5c62ce803910b2) (w 0x12e42f383e308dd 0xff42738647097e 0x1dfa0c4c6250fce 0x6fe002831300ba)) (q (w 0x1d020aac1550095 0x1740df88dd125e 0x6243f1840f02aa 0x1fac31285e30006) (w 0xdc0b8859d0072 0x5c414180f882ab 0x235a0c4c155006e 0x16cc2de89a71816))) (q (q (w 0x5c40aa8189081e 0x55601b803909a6 0x1f940b8c90718ed 0xfec1d8415582aa) (w 0x189457c84b9097e 0x1fbc3f58bdd0afa 0x6263f3877d0fe6 0x1f2a0dfcd0b006d)) (q (w 0xa0c416883502d6 0x319c0028d1082d7 0x6240b580371a2a 0x5542ce803909a6) (w 0x1c601c815500e2 0xe40388163006d 0xdc4d3810a82ab 0xe403880cf02aa)))))))) (q (q (q (q (q (q (q (w 0x1d3c213872e80e3 0x5ae27f827482ab 0x1fcc39b83490fb5 0x16f40b2852c8313) (w 0x1c4c322829d0bfe 0x62421389950eae 0x59603887f306da 0x9bc4f4829d10cd)) (q (w 0xff42c641898c4a 0x1c40c484270cbe 0x138c18b407182ca 0x76c0ee860c8313) (w 0x11c4211825d16d6 0x16742f388bf08d6 0xccc038836d0c4a 0x1c44718165066a))) (q (q (w 0x5bc067407182ca 0x1c601c807102ca 0x1fbc2be83fd0761 0x2daa067c6250fd6) (w 0xcac0b941658f36 0x33c01b88e3037e 0x1c601c8071037e 0x12a067ca6d006d)) (q (w 0x288c3e283cf0536 0x1d0c22485cf086a 0x8ac08e8a03081e 0xdc69387dd0236) (w 0x1a720dfc0710072 0x256c1d88045065e 0xfbc1f1404586ae 0x1120edc46f15a2)))) (q (q (q (w 0xdbc1b9860d0aba 0x1ff43e282dd06a6 0x178c2ef86250fba 0x27043e240459002) (w 0x1fe420785bb0466 0x1f7426981bf008a 0x1c401b8d271012 0x5ac3a140458072)) (q (w 0x1f74115811d18ce 0x14b40218504823b 0x1d0c227804b037f 0x18943ee85a90c16) (w 0x1c402287fb1012 0x95c20d82b083bf 0xf9c25e84650dda 0x14b407b872309c6))) (q (q (w 0x16a41518743084e 0x1f740ef855d0c4a 0x20042ed85df1012 0x349c02287fb023a) (w 0x77e03880370072 0x5ac2dd865f1349 0x77c3fc8c67081e 0x349c02287fb023a)) (q (w 0x134c03887dd006e 0x80c44b40458072 0x4760aa883e80e3 0x221a087c10f0d45) (w 0xb8418c415587fe 0x1c434141df9292 0x77c07280e30162 0x11aa038c129024a))))) (q (q (q (q (w 0x1c2058c5510a9e 0x1f8c2c687b906f6 0x1fac3e1877d0fce 0x2343bf40718fe6) (w 0x14501824508be 0xc67c811b00e2 0x77a038c7eb0bc6 0xc64265837b0166)) (q (w 0x139c06640b38b1a 0x139c05980db019b 0x2ce3f9877d0fce 0x2ce05981bf0fc9) (w 0x2cc02581cb0289 0xff403887c3040e 0xdc3f98bdd0fd6 0x3a038c039008a))) (q (q (w 0x52c46e8b070c46 0xd2c1de805d0cbe 0x12a007c40f000a 0x5d400780b3821e) (w 0x319c0b5815c801f 0x1c43f1800f0fca 0x33e42f180030f86 0x11401c87f30fd6)) (q (w 0x21bc41c400f806e 0x1c60078045108e 0x1f2a071c5e31039 0x31dc195812590de) (w 0x114007807102e2 0x51621b810a80e3 0x1d5c604803f0e25 0x95439b8427132a)))) (q (q (q (w 0xdb441c87db0256 0x1e8201fc17501c6 0x229447785ad085e 0x143c015866d03a6) (w 0x14b429a80430b4e 0x2b5a015c1f9037e 0x2c6444d804387fe 0xcac213852d0e7e)) (q (w 0xac07c8c7704be 0xc022859d007e 0xe401b800f01c6 0x22fa01fc07102ea) (w 0x2b2c1aa80b105be 0xcd41958333015a 0x2240468c771a52 0x58c67d85e50256))) (q (q (w 0xc1b68045007e 0xe401b800f01c6 0x269c0b9403f82ea 0xfc038cd0b001e) (w 0x105a01fc0370072 0x319c21a849311ea 0xfc0078039081e 0x58a01fc175008a)) (q (w 0xdc01c803f028a 0xe4038800f06da 0xacc376400f806e 0x5d4011803f89ce) (w 0x1fe43ee84e7022a 0x143c21387228047 0xf3c1e2852d0c9a 0x1332038c43515ae)))))) (q (q (q (q (q (w 0x1f1403883ff0436 0x178c001802b0096 0x8c3fd81f910e6 0xe4400880902ea) (w 0x114007822b0ff2 0x8e01c800f019e 0x8c015cd27006d 0x92011c039001e)) (q (w 0xac011800f008a 0x1e7a007c039001e 0x214054807f1936 0x178c5f58003058a) (w 0x133426b84688047 0x22f40118036804b 0xe40ba806708f2 0x3c0cc8009030a))) (q (q (w 0x8c21380f08047 0x8e0078175013a 0xa015c1fd03f5 0x3bc0d140459756) (w 0x20044398a6d0bc6 0x5d401c800f0046 0x8e31c809e801f 0xf3201cc2a502bd)) (q (w 0x25c43cb40718746 0x1cfa03fc1d903ba 0xdcc0a140858b52 0x2361c783b88113) (w 0x1f5404fc38f11e5 0x1f6c025810f006e 0x3c604f8012815b 0x3e624e8d0315a1)))) (q (q (q (w 0x184408d84491405 0x8d413e853906ae 0x3c41c781158006 0xb74025803708aa) (w 0x3f448540ad815a 0x103c0c3889881e3 0x158424e844901e2 0x5d43e685650146)) (q (w 0x3c61c789588147 0x1af20a1c66710d1 0x11540ff81c707aa 0x2b4078804b0146) (w 0xdc434640f1806e 0x4d434d896b0e96 0x5c27082090236 0x39c24e849f0892))) (q (q (w 0x2c0422a821903ae 0x13820a2c83b05ba 0x183422485390e02 0x5120a5c40f0c1e) (w 0x1442388e10c7e 0x61c16e8b0105f6 0x9dc2cb80d90296 0xb742ad8455022a)) (q (w 0x2b405180f1081e 0xada051c04b006e 0x2bf42b285770286 0x1f5424f83cf0876) (w 0x21044aa8c0310d2 0x159467740ad8026 0xe3c05680131082 0x27c3ea886901ce))))) (q (q (q (q (w 0x12c01b80a3011a 0xdc04f87ec811b 0x61c5a983ba8147 0x28c207810f0fca) (w 0x1fcc025800502ea 0xc2c3f9408d811a 0x236540808c8147 0xfa420e803906ad)) (q (w 0x2b64351827d040a 0x12742268455093e 0xe625982dd01ce 0x2b62c385930859) (w 0xc941b98b2308d5 0x1b545b840f18632 0x20e2078c2dd01e2 0x1bba08ac60d0c4a))) (q (q (w 0xc2ee88351a0a 0x22ec2ac41438a3e 0xe3c0a141458302 0x50e540808d006e) (w 0x1f0c48182310f95 0x20e20a5c04b0a3e 0x303c3c5882d0072 0xe40ab88c08073)) (q (w 0x147c0ba838f0006 0x12c01b808d0296 0xe409380ba8073 0x234025814b01ce) (w 0x99201cca810a3e 0x2c142ff84490036 0x23cc009803d09ce 0x1f2c01c8143006e)))) (q (q (q (w 0x6e1c7808d161e 0xea4463888302d9 0x60405f80ec807b 0x35401e8112817f) (w 0xb942a385630382 0xf3c4a08570807b 0xb9407386f7039e 0xe401b88f30026)) (q (w 0x1aa401e8cd881ab 0xb5c05f80d50966 0x2a8400e83cd0ac6 0x5d4479801305ca) (w 0xe40a1851f006e 0x6e025801b071e 0xe601e80bf0ac5 0xc7200dca810035))) (q (q (w 0x69c025403d84fa 0x1f2c5878a810a5a 0x189407840d58f9a 0x3c63c5882d1072) (w 0x1d344b586571461 0x39c078812b089e 0x6c06a88f30ab6 0x3c60a98037011a)) (q (w 0x524390842710e1 0x2a0402587e3089e 0x35407887f30fca 0x35600d808d02ea) (w 0xc2ee80c71085 0x1f3411087d481e3 0x106c1978b6a8227 0x1bb412b82d90d7e))))))) (q (q (q (q (q (q (w 0xd6c5e383750ee6 0x39c3a8812b0f2e 0x21a43f6804b04fe 0xd6c62c41279066) (w 0x20cc093827f11ca 0xc2ee89590fda 0xdc47980d50226 0x31ea093c08d0036)) (q (w 0x741e6856305ae 0x87c08087e51542 0x44c09382e50442 0xc47980d501e2) (w 0x6e00d808d006e 0x48437681550e19 0x5d40c6823d09de 0x6a00ec8fb04ee))) (q (q (w 0x319c0f2401b871e 0x25542ee8235006a 0xe3c046c0050006 0x2f40a940d5806e) (w 0x177442188350fde 0xdc06a838f0006 0xfac00a853c81ab 0x8a413f8cda802b)) (q (w 0xdc00185dd0fde 0x226206ac38f01aa 0x2ee2089c53b0f66 0x1f2a090c2f1071e) (w 0xd42093c7cd017a 0x80431483570112 0x18340eb827d040a 0x12c09382dd08aa)))) (q (q (q (w 0x33840ac80ba8113 0x12c0448bb70fca 0xc28585391502 0x4841c783d70226) (w 0x1a9c2c2803702ea 0x2552044c01b01aa 0x2ee1c78735046a 0x17745408477029d)) (q (w 0x22405d8003018e 0x31e1c780370036 0x2241c786130061 0x1d4a00dc01b018e) (w 0x14fa018c835158a 0x9fc08f40898f9e 0x23cc0278958818f 0x2ddc2b48a5c824f))) (q (q (w 0x14fc01e8a4e8287 0x8d436081431982 0x249c0738175081e 0xc03e82dd0012) (w 0x35400d8037024e 0x9f456f83b6807b 0x52e4f38455063e 0x331c66b8ae51041)) (q (w 0x6140ba812b0202 0x39c0c2814a829f 0x52e03e8009124e 0x17340a5814f023d) (w 0xc16882d30bfe 0x6c06a8037024e 0x7fc57f414b807a 0xa6c22a8b63079e))))) (q (q (q (q (w 0x249c008882b089e 0x6c01b807d0012 0xf61c7814b007a 0x28a032c06519e5) (w 0x1945bb8a790af6 0x207c0cb86fd05a6 0x240ba803d0fca 0x1d2201ec0d50036)) (q (w 0x31ac00d4065884e 0x210201ec03d0147 0x2ec01b404f809e 0x10cc2b840bb807a) (w 0xb9401c40d58102 0x23ac06a8a0e8073 0x16e02d8d19079a 0x3b446383030181))) (q (q (w 0x11dc05c853705d6 0x17740c982e70e66 0xc39a895501e2 0x6c004818502ea) (w 0x2ec01b838f007a 0x2b617280ac8173 0xb940bb86930799 0x47c01c88208177)) (q (w 0x2ec0ba812b0202 0x2b41728aa1079a 0xf400d8037024e 0x158c16b8c7b0172) (w 0x1f40738aa1079a 0xb940018009124e 0x6c01b8127015a 0x2e61c7803d0172)))) (q (q (q (w 0x6c06ac127006d 0xb9401c805a81e3 0x65c37e803d01e2 0x5d43f282ed103e) (w 0x28c1c780b90036 0x4e00988408037 0x1844306847b08a5 0x6c1c787e88073)) (q (w 0x4c1c78614807b 0x178c11a889480b7 0x28e26980370006 0x178c11a80cd1061) (w 0x36c073804b006e 0xe3c05184d30006 0xda05cc01b00b6 0xb7405180b918f6))) (q (q (w 0x6c1c7800300b6 0x178c1de88948147 0x2e608d801b006e 0x2254037c06f1405) (w 0x2e402580370bc6 0x28c00d80030236 0x124a05cc05b071e 0xb2461c40f182ea)) (q (w 0x146c248813d0d4e 0x3ac02386cc8203 0x6e4010888102f6 0x5d406686ef007e) (w 0x7e408080f11062 0xc05c80370bc6 0xf402d80a3071e 0x2eec10840218036)))))) (q (q (q (q (q (w 0x103c431813d0d4e 0xdbc1404047821e 0x12bc258841903b6 0x256c273828b0372) (w 0x3362f3863d0dde 0x20c40668c8910c5 0x2124010804b008e 0x2e401b85e303f2)) (q (w 0x167401e801b0146 0x861c7800300b6 0xc023c2f90fa5 0x8600d838f0042) (w 0x8402dc0b7107d 0xe3c06a40218036 0x305205cc0210147 0x2ddc44a8a5d07ee))) (q (q (w 0x2401b82e70bc6 0x8405c838f0006 0xf92066c01b007a 0x10ec05483f7005e) (w 0x120c38582d316ee 0x20c206ac009030a 0x23d452e84351962 0x178c5bb80d50102)) (q (w 0xc066803705ce 0x5d40cb80b9071e 0x84004803d0036 0x1faa010c01b00b6) (w 0x8402dc01b016e 0xf4c0e6815a8043 0x31c01040b9879a 0x2441618600818f)))) (q (q (q (w 0xaac2ea8b4b07ee 0x14633824514ba 0x2460ba8021007a 0x6c04980b70fa5) (w 0x34a049c0210aca 0x9fc04240b785ba 0x24c01b80b70f96 0x24402d80c70042)) (q (w 0xf1c50288ae810b 0x159413f852d0a1e 0x2c6402186ec8127 0x178c418852d09c6) (w 0x24c13f838f0006 0x7e402d8175006e 0x244010801b010a 0x6c0534021807a))) (q (q (w 0x2cc3ba401b8042 0xf63d387708043 0x27c00940438036 0x2162f188d080b7) (w 0x24e00d80918eda 0x82053c10f0ee9 0x10c0498a810226 0x16c00d81050036)) (q (w 0xe4400d8769006e 0x6c08887668043 0x187c5db8cca80b7 0x1dd454085850096) (w 0xf43b3809100b6 0x8401b87030036 0x861c8801b0ed2 0xf616e8b630229))))) (q (q (q (q (w 0xa02dc4f90ee5 0x2bac36840919442 0x2ce678896a8127 0xeea05bc39710f1) (w 0xda063c40f000a 0x6c042c76d010a 0x163c41740cd8722 0x31a069c6bd0a5a)) (q (w 0xa06ac40f030e 0x9dc12640eb847e 0x40613b839881e3 0xa082c2970005) (w 0x9dc4aa408f811e 0x4564a580028223 0x142a08fc2770c25 0x24c4001413d84ee))) (q (q (w 0x53e13b8bb88297 0xa0a9c2770ae1 0x9dc5ec4155965e 0x56e105800282af) (w 0x8d20aeccff0005 0x9dc3d2415f84ee 0x5b6348800282d7 0x18120b8c277169d)) (q (w 0x9dc3bb417384ee 0x5ee13b8a4a82eb 0x15ca02ec05d0005 0x2bac001419384ee) (w 0x3fe13b80fe832f 0xa03dc27700f5 0x3214001413f827e 0x6e61168002834f)))) (q (q (q (w 0xeca0dfc2770859 0x9dc1dc41c184ee 0x49e13b8126838f 0x2320d2c1a50005) (w 0x9dc056408d84ee 0x24e0498002815b 0xa0e5c5970005 0x244934003803a)) (q (w 0x7362c783cc803b 0x7e054801f11e9 0x1dc2054c14302bd 0x51c44c41438cea) (w 0x2a44bd414782be 0xdc2ee80110ee2 0x1da458a8021003a 0x33455d875f05ba))) (q (q (w 0x2240a340a98036 0x1dc42c28b76828f 0x2a401b85dd0022 0x1da458a80cd0042) (w 0xe4401080a30036 0x28c03e80208147 0x28e54080288043 0x2d4c06340a9896a)) (q (w 0x3641f089cb0116 0x31e010840f030e 0x161413682170ea9 0xe440218036839f) (w 0x75e29a80208087 0x1ce45e580c70ecd 0x8406681d70392 0x31e00d87750ebe))))))))) (q (q (q (q (q (q (q (q (w 0xdc00d809f0edd 0x31c55d8084813f 0x6e1c8801b013e 0xf5c6018121039d) (w 0x84021801b019a 0xdb41ef87668037 0x10e4fc8c768043 0x22f401b85e301dd)) (q (w 0x1dc43af876d033e 0x1db417a801b001e 0x33a042c01b001e 0x2bc042409f8036) (w 0x31e5608084815f 0x2e2066c01b10e5 0x59c06640cf9126 0x6c40080cd810a))) (q (q (w 0x59e17c87ea8243 0x31e09080c7134e 0xb42b185ad1149 0x255c3ff802f079a) (w 0x68441885170526 0x20c22182450872 0xdc00885e3116e 0x135400e818502ce)) (q (w 0x31c0908ac10356 0xb600d8085015e 0x21401684a3107d 0xb40668862805b) (w 0x1d844d3875e805b 0xb4635801b001e 0x2be0cf875e810b 0x2002042cac10109)))) (q (q (q (w 0x2142f187eb134e 0xb4635801b006e 0x20e444d8756810b 0x24412281b307fe) (w 0x1fcc016808f0a6a 0x21400d800f0eea 0xb6042886305f2 0x2163b685db0ee1)) (q (w 0x1faa047c3290375 0x362048c7ef05ea 0x31e2078c671666 0x2b2a066c5c3117d) (w 0xdc042878905ba 0x24404f84d3018e 0xa2090c2491582 0x6ae06d80e70db6))) (q (q (w 0x138c189825b0e9d 0x17426c811b03ca 0x1e4c002840f077a 0xabc07d411b9092) (w 0x163419088bf0b86 0x6ac08d80290367 0xdb42ed87931092 0x6ae0d282448237)) (q (w 0x134063811b006a 0x21bc3c4411b8242 0xdc5f5804d0236 0x9240908091013e) (w 0x2bc457788348123 0x259c05081aa813f 0x2f740488045117e 0x11601b801b14da))))) (q (q (q (q (w 0x160c235814102c9 0x13ac129868b0dd2 0x9405888bf09da 0xc9c19081d90466) (w 0x1e240958c771552 0x29b4026836d008a 0x167400d803717ba 0x924090802d0c7a)) (q (w 0x11636286ee804b 0x961248ac10049 0x29b40cc80b70109 0x9400d803717d6) (w 0x5a2012c02518d6 0x754036864f060e 0x3bc31a80d711de 0x5b41e689d30efe))) (q (q (w 0x13600d8aa102aa 0x62036c12914a5 0x16b421c401989ce 0x24628d80b8810b) (w 0x28647780490efd 0xca41038bef0099 0x2fd43bf845d0952 0xf340508721045e)) (q (w 0x6c3ee8aa102da 0xb401b87eb0bc6 0x5742ff404d804a 0x132050c5cb080e) (w 0xb401284d30746 0x2c66238ad6809b 0x69a05bc3a31829 0xe8c05840d78b9a)))) (q (q (q (w 0xa405b87e309ce 0xb401287e5009a 0x78442a84a8809b 0x103c02e84590b76) (w 0x28ac361405d800a 0xa0c36540b191be 0x2c4024878d11c2 0xd2412740b191de)) (q (w 0x1d8450987688237 0xc7c5ab81da8243 0x1c8c27380dd0632 0x6c3fe87fb0ff2) (w 0x2c409082dd0236 0xe8c1e6847500ba 0x1342f3859d0036 0x5b401680250142))) (q (q (w 0x2f43fc40b189a6 0x1de43e840bd8ff6 0x2f605e87608237 0x193c32886351279) (w 0x279c18f8acb00e2 0x1f42038c2dd01ce 0x113c08d41218466 0x55403887030ece)) (q (w 0xa405b80bd06da 0x134c00d80a10162 0x13416e802d004a 0x1ec40e88008163) (w 0x6c02680b10bc6 0x30a026c4d3006e 0xa43908ce101c2 0x2b04026407b8fca)))))) (q (q (q (q (q (w 0xd4413c8aec809b 0x200441f82dd06da 0x6c02685e30fd6 0xf14248404d806e) (w 0x7e41228c1515a6 0x1fd40e686508163 0xd1c06b89d28187 0xb4012834d0186)) (q (w 0x38467086ee81c3 0x30a070c7e50fc6 0x5063fc811b962e 0x95c37782b104d5) (w 0x122422584450882 0x1d8411586ff0e9a 0x18f42ce801b0ffa 0x7e404880290bce))) (q (q (w 0x46c273802d004a 0x24405880ef1582 0x576016802503f2 0x5040ae811b0ff5) (w 0x24400d80b101c2 0xb4012804d03f2 0x1fac08d880081c3 0x1340fc80e10bc6)) (q (w 0xb4012801b006e 0x38656088bc809b 0xbe4033411b81de 0xbc03141418036) (w 0xe840d08c390d9a 0x20c40088b709aa 0x442f183231752 0x5043158185006e)))) (q (q (q (w 0x6c012802d0236 0xbe441f4011809a 0x94026811b0022 0xa3455740118036) (w 0xbe29a822f0d7a 0x1363b089370ff1 0xe2400d82070fb9 0x197c246864f063e)) (q (w 0x14b41d180f7079a 0xbc0508535030a 0xb4012801109a6 0x902031cac10036) (w 0x1a1207bc1d303ce 0x2c407b834d01ae 0x18c560809101de 0x28411785350a5a))) (q (q (w 0x94008802d0036 0x178c071880080c7 0x57c00d8167006e 0x2ca071c06309a6) (w 0x197c0b380370bc6 0x134c0af80e3036a 0x4463580630036 0x1c463864e8167)) (q (w 0x143c1f28473115e 0x5f40da8b190876 0x14d4080852d0be6 0x18c05981f90122) (w 0xb4012801b0022 0x9602088be8023 0x1d82016cac10ebd 0x17b446440419582))))) (q (q (q (q (w 0x2ce25b8cac80c7 0x1dd2044c08918c1 0x17c05740218042 0x2e5a057c01b0022) (w 0x7425980e39322 0x1dd44808769033e 0x3dc635819c81ef 0x4402f875f0ec2)) (q (w 0x1c8a07bcac10036 0x229c3f740b38166 0x6c07b87f30fba 0x50633a88048237) (w 0x59607b815d8036 0xcac4f48301006d 0x59408d816781ee 0x46c537886c8237))) (q (q (w 0x1c9208dc0f702ca 0xec07b416580ea 0x5f620783d882d3 0x20d40cec53902bd) (w 0x177433189d70c1a 0x3dc0b482dd006e 0x21b208dc11b003a 0x46e07b811b0cea)) (q (w 0x4c40b4c6c10b9d 0x15b43fc8743081e 0x1fec54080291912 0x17c3b088090fba) (w 0x84a0cfc01b0022 0x6543fc8bcb0a86 0x67c54080290c4a 0x6c00887dd1012)))) (q (q (q (w 0x6c12387f2833f 0x4c609885ce8343 0x3c2045c08b02d5 0x15a45c1860304c2) (w 0x36448c8a5d0622 0x57c36081310116 0x4c62628005081e 0x5ae34a87bd117d)) (q (w 0xf20d3c3c108dd 0x31dc190816b0a7a 0x216454080290262 0x68405781670f46) (w 0x46c008855b0b3a 0x1c8201ec0f7033e 0x2a040148149189a 0x6c008805f0ebe))) (q (q (w 0x67c08d816f007a 0x23c562812c815f 0x2a040ca80291072 0xf405787f305ba) (w 0xda01ec011033e 0x25c3f280af80ea 0x1d43fd411b8036 0x7d4010412d8ec2)) (q (w 0x67441540219362 0x1d431282930c1a 0x4b416e801d0042 0xf407b811b006e) (w 0x8600d801100be 0x843ba8075108d 0x6c008805f006e 0x31ac01e4021807a))))))) (q (q (q (q (q (q (w 0x1cc0b940218042 0x9e172802700b2 0xf140f9859b037d 0x3b429b846d05d6) (w 0xb942ee805502be 0x6c02f8abb004e 0x8455d8ac1006e 0xf600d801100be)) (q (w 0x4f40f982eb0b61 0x2ec283858708be 0x2aec56082e502ee 0x54a039c01b00be) (w 0x1d61e688e907aa 0x2b0401385ab0051 0x1cc00d805f1576 0x2b0401381508177))) (q (q (w 0x1cc00d805f1576 0x1d6550807481ef 0xf405d89a701ed 0x232205dc0110042) (w 0x12c437740f7834e 0x1d423a8c7701ee 0x1e8c42c884706da 0x20e42bf87f31012)) (q (w 0xb9401e80730176 0x2aec56080270052 0x44010801b00be 0x1ce01080110442) (w 0x158c07688c713bd 0x7040c140bb85ca 0x61404380071106 0x23a4470411b85ca)))) (q (q (q (w 0x158c05f80870236 0x61417280af00ea 0x6c02f8abb1582 0x44010803d00e6) (w 0x8600880210442 0x31a01ec0c90f51 0x17e00880210226 0x1420780f10b71)) (q (w 0x11bc32f806280e7 0x1d7c04b806f026a 0x18e3f2801b0fba 0x194a03ac0891361) (w 0x41406c89cb0ad2 0x175c20785b90396 0x1cc008802100be 0x4401081130bae))) (q (q (w 0x16e4082843880bf 0x1e0a043c05f0816 0x4404380bf865a 0x4405f807300be) (w 0x139c24b405f80be 0x2f2039c7e50fc6 0x1cc16e801b14c2 0x2f9c1198ac10052)) (q (w 0x20640d9408780be 0x20d441687670f16 0x32405fc36d0052 0x2b2c41540c98052) (w 0xa405e80c90ed2 0x21c56080c985ba 0xffc03980110036 0x1322043c05f0052))))) (q (q (q (q (w 0x113c5a0812b0e06 0x1cc0438ac10f52 0xa402f801b07fe 0x2ae421f846e810f) (w 0xb4078c4cb0252 0x167430f84b1095e 0x1f9427387ef0fce 0x2a0401487e3089e)) (q (w 0x2b0404b411b8022 0x6c039811b012f 0x46e0088a810052 0x46c560803d0191) (w 0xa401b80870b66 0x17c008801b1502 0x1d1c3f2403d8bae 0x6c19b8768810f))) (q (q (w 0x4a654080108237 0x2fe56580bf1055 0x46c0948029017a 0x21c16e801b006e) (w 0x2b0402f803d0296 0xf400d814b01c2 0x20d45778770807b 0x46e01b85dd100a)) (q (w 0x12bc63b84b101ed 0x4ae273836d0c3e 0x214440288350146 0xec01b85dd0f36) (w 0x28e008801b0fee 0x4b601b85dd00d1 0x59401b41318036 0x4400d80a30262)))) (q (q (q (w 0xf602f803d0147 0x1ec62487b502c1 0x8401e8a8100be 0x14643b4407b8022) (w 0x17c00d80bd00e2 0x845408029074a 0x2b0403d8011007a 0x4400d813f01c2)) (q (w 0x1d52038c021007a 0x38662487b5067e 0x4c63fd85bf0ff1 0x1ca439587190255) (w 0x384098808f0e4e 0x6c540807b0052 0x44010803d00be 0x214558405f80e2))) (q (q (w 0x6a4300808302f6 0x17c2c280e108f2 0x4400d803d00e2 0x4d43a1403d8042) (w 0x10416e806f178e 0x72c0f6801b0fba 0x14008803d081e 0x18e031803680bf)) (q (w 0x17c031836d08d1 0x364014803509c6 0x16f45408ac103da 0x1420785b90396) (w 0x17e01e80eb0022 0x4a40148ac10179 0x17c031c01b0fba 0x12c425780f080df)))))) (q (q (q (q (q (w 0xa4227861f00e6 0x139c5608a810ebe 0x1f9c3f787e50fc6 0x1c602f80110b3a) (w 0x1f42039c2dd017d 0x1cc3b38703089e 0x324014803d01d6 0x4a4038806f006e)) (q (w 0x2b0400d801100be 0x28c046803680bf 0x44010826d00be 0x2240fd405f807a) (w 0x57456081cb1362 0x103c002805f0036 0x1be00880210226 0x6b40cc898f0489))) (q (q (w 0x1d40f640718fca 0x103c00281cb1582 0x6c0a389b080e7 0x1bc03882dd015e) (w 0x4401e805f00e6 0x44c03985eb0036 0xf401080110036 0x18e031806f80be)) (q (w 0x2762038c01b012d 0x7fc3e8856b18f2 0x1c0c22780b50796 0x743d488bd0372) (w 0x1ce057819901d6 0x2d4073896f0795 0x6c45e81b90ed2 0x1cc56080eb003a)))) (q (q (q (w 0x6c031807105ba 0x17c01e80210022 0x9b4051405f80de 0xf4008802100be) (w 0x4040e5403d80de 0x137c29880d902f2 0x17e00d840f030e 0x1c8421389c50e81)) (q (w 0x18e00d87dd0652 0x1bf439082b50f7d 0x18c103856f084e 0x113c00d87dd021a) (w 0x2a04014805f0fc6 0xb40088021007a 0x5414d40638fde 0x303c30884eb09da))) (q (q (w 0x1fe43b0804d089e 0x156c2ce801b0ffa 0xf402f8a810052 0x1c9a00ac2dd0022) (w 0x1365658bc700ca 0x1d9c38b842713f9 0xa400a808f009a 0x4401e805f1502)) (q (w 0x56560806305ba 0x6c08d404d8076 0x54008803d00be 0x29bc0184063809a) (w 0xb7403181b50282 0x17c00d8015009a 0xf46358011007a 0xf4010801107ae))))) (q (q (q (q (w 0x52c1df83cc802b 0x65c0b680870efe 0xb940108891018e 0x1fbc33a8011002a) (w 0x18bc062887a8063 0x1a1c08a83cc807b 0x16540a28059077e 0x31c0ad819702da)) (q (w 0x574026c2e51122 0x27c00880150042 0xb940638031009a 0x542ce8c170042) (w 0x6bc3a940318022 0x11b416b8ac50176 0x11407685370302 0xdc2ee883500aa))) (q (q (w 0x13401387f70076 0x84172801b018e 0x88401880150022 0xf32013c0150022) (w 0x2e00583bf02ea 0x7dc1e485d702ad 0x3b429b82eb08da 0x31c448804d0016)) (q (w 0x4400a800905ca 0x5401180270042 0x2434005c0110042 0x20142ec88028023) (w 0x232407d8648802b 0x17644268841022e 0xdb42c6832100fe 0x1401a80928043)))) (q (q (q (w 0x842138730804f 0x63447d80270bb2 0xa424a8bc71596 0xbc449a8a810692) (w 0x5457482dd0022 0x2b0400d800b006e 0x210c56081e28043 0x31ac013c04f0bb2)) (q (w 0x84018c0370036 0x44401b40218016 0x8600580210077 0xb600d800f0059) (w 0x1fbc005833d0fd9 0x13600d8100808b 0x6c007800b1079 0x156005803b1582))) (q (q (w 0xda02ccac10ee1 0x3c0204027804e 0x2c01d40418036 0x2c00a803680bf) (w 0x11463b80158036 0x2d43fa827a80c7 0x1944cb88be80cb 0x176400d8063063e)) (q (w 0x15400a8011006e 0x860058021008a 0xdb40058ca90199 0x5401b80210bb2) (w 0x257c3684021808a 0x15601a8005034a 0x23ec23b84e703a1 0x1141b6801100aa)))))))) (q (q (q (q (q (q (w 0x844328037002a 0x66c39940118016 0x84008805880ab 0x2c01d800b031e) (w 0x6c01d80268023 0x52008c0110016 0xa010c00b02fe 0xed408684270d7a)) (q (w 0x176412a87308007 0xdc001805506da 0x4400a8021107a 0x17c560800b008a) (w 0x2c01d800b0062 0x180400f8a8c8007 0x269c0b140118106 0x2c67c801b1a4e))) (q (q (w 0x6c63b8d26802b 0x9200fc00b19f2 0xd42010cc21109a 0x127a012c2dd0b4a) (w 0x1e1c01c80fb0386 0x1b1c1048001002e 0x6341868b0d32 0x200bc2ad117d)) (q (w 0x298a000c2dd062a 0x418e80e50246 0x1c2c01280170d06 0x842ef87931092) (w 0xc8416e836d1842 0x2b046984001864e 0x3bc00f8001002f 0x6c6938cf90006)))) (q (q (q (w 0xdc2a9800b1842 0x2b0469040018016 0xdc09385530bbe 0x2c00d8001009e) (w 0x33ec56580168003 0x6c693801501a6 0xdc67c82dd1842 0x31ac00180010016)) (q (w 0x3c00b40018002 0x2c01b8c210036 0x18840558056802b 0x2c00085450006) (w 0x21bc67d4017802a 0x6c6938cf9002e 0x5e00580370002 0x14b41c188af069d))) (q (q (w 0x1cc41a68c1d003f 0x7c61c4021845e 0x842ef872f069a 0x33ec565825505ae) (w 0x5c2a980d3045e 0x349c67c836d1842 0xc00d800b006e 0x2b02000c001002a)) (q (w 0x34c401b800b1842 0x600580370002 0x22f200ac3770389 0x49c560812701de) (w 0x6c0078042802f 0x7e5608041005a 0x2c00f85e10981 0x5c00fc01b006e))))) (q (q (q (q (w 0x6c01b80030016 0x5c635801e802f 0x14941488438802f 0xbc407a858514f2) (w 0x2c0018001002e 0x400180170046 0x1d72001c1030003 0x2e00d800f0002)) (q (w 0x4da00bc03f0f95 0x3642718245016a 0x7e028840f0396 0x7c3e58139006d) (w 0x1f143e187d70f9a 0x1f400180010036 0x184110401f8002 0x12c04d875d01aa))) (q (q (w 0x400f80031502 0xe00080511582 0xd5200bc05d002d 0x2c3c22784e70242) (w 0x5c02580b70f96 0x134c3e287c306da 0x28400083a3079a 0x5e001801b001e)) (q (w 0x4143c387ab0b75 0x1d741b684d3002e 0x1f3400d87c50f86 0x2c409240178002) (w 0x1f143e680170122 0x1d7400780a10f86 0x5e00080030036 0xbc4a6800d0a1d)))) (q (q (q (w 0x74c296822f02aa 0x3c07780a10a6a 0x26c001801b0eba 0x2532006c001002e) (w 0x34269834d01ae 0x26c117853503a6 0x1d7400780ef002e 0x2b0400080030036)) (q (w 0x1f140848002801b 0x3400087c30036 0x3e00780ca801b 0x36000801b001a) (w 0x34000810b006d 0xc084800e801b 0x43e1801b0f8a 0xe000807d001a))) (q (q (w 0x11a006caf10fad 0x1dba007c0030002 0x62406c40178de2 0x1f14001808b081e) (w 0x1f6c00587c30036 0x3c0a688fd0002 0x1f2a00fc0010fb6 0xc00f81c70df2)) (q (w 0x3c0a6801b0f8a 0x43e680010fb6 0x1f543788002803f 0x238a00fc01f0002) (w 0x1f140058535037a 0x400f87c30036 0x403e80010fb6 0x7e178814e8017)))))) (q (q (q (q (w 0x1f0a010c04d0005 0x400d87c5001a 0x16c39f400d8006 0x17fc00885bd0362) (w 0x22fc14e82a70df6 0x6600c87ca8023 0x3cc00c4025800a 0x6624c80250ef6)) (q (w 0x1f3400c85190021 0x400d87c50f86 0x2c00680210006 0xf5c00f80028023) (w 0x34005800f0022 0x2c007800d0046 0x1a8a000c00100fa 0xe40487fb1a5e))) (q (q (w 0x2005c38d0001 0xa7c000400d85c6 0x461c08000801f 0x200cc2430001) (w 0x4ec000401b85de 0x860998000803f 0x2011c3650001 0xe54000402597ae)) (q (w 0xb61af8000804f 0x2017c61b0001 0x19cc000403196de 0xfe4e780008073) (w 0x4ba000c0770001 0xa440487c50966 0x10e12480248083 0x92022c2230049)))) (w 0xfd400a404b84d2 0xcac21b83b1172e 0x2b 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6678442016945235763340),(1,74961665822228926912004128),(2,1794187),(4,1761313),(5,193),(6,12148170899),(7,12148170866),(8,12685058205),(9,128657894416490),(10,20106926473090276269406193246192025632),(11,128653464035358),(12,15772000427),(13,98415552807026),(14,704545),(15,14698127515),(16,10537361555),(17,103366039781530),(18,46),(19,159),(20,1753174),(21,2497973417874329439082499296837230035756728353),(22,1466523),(23,120410080436338),(24,120960977617053),(26,131956093378672),(27,110),(28,1085496714423672977),(29,16108044335),(30,9187537018878025859186),(31,132506923581613),(32,614084153838788831544559009823),(33,1966310),(34,16108011712),(35,15435481135),(36,14429659271),(37,1917158),(41,4766938221730504733202942062174230),(51,8486511185786645037089),(52,8855446067260836151329),(53,1121514519010885746),(54,2150183033501095955063391725543451),(60,5030577388247358108008081149845526),(62,442401),(74,126456722620463),(77,15100780598),(78,105563720744993),(82,105563720712225),(83,614089291957836502172040429598),(84,127000103297049),(86,8892389116447518769199),(89,539799891176122499246777171990),(92,14430142668),(96,529902114440249911282972655761),(97,1121528812058116210),(99,131957167767771),(103,118211191423090),(111,9150287688078612643871),(112,1121528813869957273),(113,74959230532233083786559518),(116,101716704370720),(123,1115169304772722333416861897219015936890388512),(124,71032472013161297002889238),(126,1085496168560730331),(127,711631420736790558),(131,72543851076488917170790424),(135,8670956069488847151136),(136,131957099716655),(137,9187564045425673199731),(140,981890277923102751),(142,1035883995830911000),(143,9187564045425672339503),(147,1053965465556475937),(150,8855446067260835618849),(160,131954280759343),(161,131951998918686),(167,1121528813870399535),(169,1040455772025176111),(172,117658348617751),(180,1040451924003102874),(184,127008761372719),(190,8670956120619963531379),(192,1728663),(201,8855085709465080946720),(202,129208120254683),(209,864777999537676319),(219,129207314743453),(242,124804368777350),(245,92918531571846),(247,99515601338502),(253,67706930159792552986853409),(264,1058456975187476648),(272,129208120254578),(273,131956831944751),(284,128655745876015),(290,15772377230),(293,74962255757701284964335647),(303,136352327991353),(307,1080969474289303585),(308,15705358383),(310,136905372786861),(319,15101075613),(324,1121531011081502901),(333,391858252256043039),(351,33550089823267360696696854),(360,132506654679185),(370,129208120270962),(376,15705333875),(377,9150643533478379274354),(378,925799),(380,843823),(422,136901345615986),(433,136905574195431),(465,136905372541043),(466,1121528814138736845),(472,66528238960696),(486,14228750536),(491,1121528814138876129),(512,1035951066040360999),(531,15100780697),(567,53332488618016),(572,1008911880251703329),(583,127007821758663),(612,50583642456138),(613,50583642456090),(617,15436898419),(659,1058472919313989746),(660,1017933926604423282),(667,8338910223695174844530),(671,121510733349021),(672,1058473471284658290),(673,544999332425162777),(677,119861129666661),(678,1116978473857392668),(684,124258908258418),(689,124259109585010),(690,15101075609),(712,98968060395688),(714,1080993112984207494),(728,9150643533478043730034),(744,1085466478256726161),(783,436899747497443360),(826,925743),(834,8043744285425212391538),(841,1085496717980950733),(850,7563957791726800871560),(856,69520318880206195565912095),(864,15503802569),(888,876591),(897,1008926173902381086),(926,292764765259030545),(970,136905372278937),(976,1116972981198831730),(984,74961887327307085369761824),(986,136904701190297),(991,292764215570325529),(1051,1058473471284396146),(1081,1572974),(1096,136904701657289),(1106,1117025214578606280),(1118,1008911880251637793),(1120,9150593986729276547159),(1126,725165861937872960),(1148,901185),(1155,1117015865775882297),(1184,127008760782983),(1200,35737886261277),(1212,517963990832963606),(1224,1116979576859156510),(1225,9150639008432972570679),(1226,15100747921),(1240,1008911880251736097),(1242,1116976274834137143),(1245,463901551636111382),(1250,50033282244637),(1268,35737886392352),(1272,7584096303),(1273,9150593972440189042721),(1276,1116998271307816990),(1277,864790096045736000),(1311,4243165518152532746269),(1314,8121073761),(1335,7583834159),(1340,136905372786864),(1344,1892567),(1352,12885745711),(1355,15772434571),(1360,132506923581645),(1373,1058472916629209118),(1428,1085496716369961130),(1437,134705409056850),(1501,132506923385005),(1521,58034195243617188531666975),(1528,1085496716437094571),(1532,109407246106646),(1533,517963990765395997),(1559,1008905284121591904),(1564,1035926881885814886),(1566,391843957598109727),(1572,136905372786872),(1578,1080949679992610877),(1583,15503335559),(1587,15772377223),(1589,1843233),(1596,16712007737),(1600,132506923409578),(1603,4095429416182511689750),(1604,544988887333396512),(1636,1116978477548707933),(1676,15771771019),(1680,8486367051903113371681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x92026c2f90ed9 0x64408e404f85f2 0x1464008d210316 0xcfc32783a30511) (w 0x14617c805080ab 0x3741948c870f7d 0x5410e89e880af 0x218c312832b0762)) (q (w 0x21cc02b872f00aa 0x200442487930bce 0x134c0128aa10016 0x56312801480ab) (w 0x1cbc00a879510c5 0x1e4c2f3887300ae 0x85401288011092 0xfc00580551872))) (q (q (w 0x5601282f909a6 0x9400a8a910ed9 0x2a443e940158016 0x88c0058025002a) (w 0x1f6a00ac00b004a 0x541344055821e 0x19d40124015804a 0x10f4040819280b3)) (q (w 0x79400f83e118aa 0x14063803502fa 0x1b42374035881e 0x139c25784cb0992) (w 0x16c213884280b7 0x271414d875307d6 0xd441a844f12f2 0xa407380570e66)))) (q (q (q (w 0x177442888051502 0xec012859d006e 0xd60058015004a 0xd8a02bca810029) (w 0x176227814f1676 0x1743fc8c79057d 0x39c01285850226 0x12c425780f680bb)) (q (w 0x216407c8cc906fa 0xcac483854d0f46 0x1b040db8003057e 0x39c012840f032a) (w 0xe01b802900ba 0x16c3fd8907057d 0x2304227829b07d6 0xa407380790a96))) (q (q (w 0x17e19582be80b7 0x202405988cd17c5 0x113c06f40618ff2 0xcac4da8839084e) (w 0x147c29a8061057e 0x39c02e800300b6 0x9401b80570052 0x2c00a80350b3a)) (q (w 0x200c4c982be8007 0x39c02dc0370bc2 0xd40a7805a80bb 0xbc40b8802901ce) (w 0x16e01280150006 0x3f4009c6f10025 0x16c01280150006 0x2fec3a84035806a))))) (q (q (q (q (w 0x9fc01b85e11066 0xa402d80350026 0x9400182f102e2 0x50c0124003802a) (w 0x1da201ac0030027 0x6540898765014e 0xd400180151502 0x13241ff8b2880b7)) (q (w 0x1c5c030c0e10032 0x322430f87750152 0xd400a87690e06 0x1d9c02b8765089e) (w 0x258202dc00300b6 0x1ce42b2876113f2 0x1dd42a18717084e 0x1d9402d83d71322))) (q (q (w 0xc00a803500ae 0xe0128003002e 0x5e00180590fad 0x2a04014811300a9) (w 0x18438f40358f9a 0x113c30f87db0152 0xd43e584e71912 0xd654080290f9a)) (q (w 0x1cfc3e584e3147d 0xd404d81950a5a 0x1f5201aca810052 0x5c01a80558de2) (w 0x9400a80030eba 0x5600f81688007 0xc423081810055 0x140c2853f079a)))) (q (q (q (w 0x5e23c89b1117a 0xf5462f82f102a5 0x542078405002e 0xc4d888bd004a) (w 0x5e0968024802b 0x41a00fc00b0006 0xdc2ee88050322 0x2c00f8003004a)) (q (w 0xae13680e0803f 0x34011809917e1 0xb4461780110002 0x10d421d80210072) (w 0x40cc80408003 0x7ec5fc8009030a 0x39c01b81271a32 0xac62f802500fa))) (q (q (w 0x113c0d189b108f2 0x7400f80150232 0x9400180510006 0x2c00181850a6a) (w 0x38a006c0130003 0xac3ba84b313f2 0xc00e800d08f2 0x402680010ed2)) (q (w 0xc0c28535004a 0x884000c0270016 0x20144f887fa8007 0x44447c400d804a) (w 0x27c43e64011804a 0xca415f40138fae 0x23e42ee8733002b 0x94110800d0026)))))) (q (q (q (q (q (w 0xec0008a8102b2 0x8e4012400d804a 0x178415f87d48027 0x312418f88f9003f) (w 0x4c0008025023e 0x3408f8a8102b2 0x1652006c001004a 0x4207802f18ce)) (q (w 0x7ac1084021800a 0x2eec0178c6703de 0x8e0008005081e 0x34015c0950049) (w 0x1cbc06e80148063 0xdc2f180ff0fa6 0xc40068001004a 0x5607f8036801b))) (q (q (w 0x200c02982210ff5 0x2a0401480370bc2 0x3740068809004a 0x1d8439180010f8a) (w 0xc44dd88008063 0x1d8439187c501ba 0xc6006825f004a 0x91401789410f41)) (q (w 0x1400082e5081e 0x54c2b1848e800b 0xbe00080250036 0x149c00782250b21) (w 0x1c1f085370a82 0xfc5508007805e 0xee06e82be806b 0xb940028a970069)))) (q (q (q (w 0x92c5408159003e 0x97c01280370bba 0x540008031001a 0x1cba002c001004a) (w 0xdc2f187d30076 0x14018825f004a 0x540124005801a 0x294002800d8002)) (q (w 0x158a002c00b004e 0xf3200fc529005a 0x7c0128693015a 0x8200fc00105ca) (w 0x241c61e40218046 0x22443da803c8047 0x114000800505ca 0xc60a08024805b))) (q (q (w 0x92c0188a6f0049 0x2aec01680250062 0x92016c0430002 0x17fa01ac001023e) (w 0x6c035403b8596 0x16e402480b90826 0x30e400c85cd1902 0x1e541a688730bc6)) (q (w 0xd40008005004a 0x13c3854019805a 0x1cf434285cd0076 0x30c18f8347067e) (w 0x140128019074a 0x401680350056 0x401280150042 0x2a8454b80068033))))) (q (q (q (q (w 0x94172803f02e2 0x1e01680210002 0x942f1805f10c5 0xf0c2e588a48037) (w 0xdc00d80db019e 0x9401580470002 0x6e00c8007005a 0x6c014804f0f61)) (q (w 0x1e00c8021000e 0x13c21389950d61 0x1c0028003004a 0xe0008025002a) (w 0xc012867504cd 0x17745224007806a 0x1c4f9802500d2 0xba00cc7fb0006))) (q (q (w 0x6468c8aa118be 0xc45e800105ca 0x6e17a80668033 0x27ea010c0030032) (w 0x140008795069a 0x27401080690072 0x1fea010c003117a 0x27cc01285e3148a)) (q (w 0xc00c80670042 0x5e00b80028033 0x156429b80d10181 0xb9400285b105e6) (w 0x346401740218002 0xcc3528837041a 0x3c2c885d10b12 0x5c01c801f0042)))) (q (q (q (w 0x61400282e5000e 0x22f4000809d0012 0xc00d80078006 0x1e541a68c2e8013) (w 0x1a401c80050002 0x66445e809d0012 0x100401180030032 0x9400c8199000e)) (q (w 0x54001801d00fa 0xc6358001004a 0xe01880110003 0x1942003c0010025) (w 0x1c2c28a7901d2 0x402540038006 0xa2001c003000f 0x40128a8100ba))) (q (w 0x401280550006 0x21ca001c00d000e 0xc0008025024e 0x14213809c8003) (w 0x2c01380030002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h59 h61 h62 h91 h95 h97 h103 h104 h108 h126 h143
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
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
  have u131 := (R Z3343 u209 209)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4073,(R u1 Z9 1),(R u1 Z9 1)⟩,Z922,(R Z1874 u39 39),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨(R u103 Z333 103),(R (R Z1151 u31 31) u151 151),(R u34 Z2132 34),Z3318⟩,⟨(R Z590 u140 140),(R u82 Z1319 82),Z2362,Z3904⟩,⟨(R u95 Z767 95),Z1532,Z2670,Z3987⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4118,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),(R u34 Z1918 34),(R (R Z2964 u123 123) u125 125)⟩,⟨Z400,Z1185,(R (R Z2196 u59 59) u171 171),Z3546⟩,⟨Z628,Z1395,Z2448,Z3924⟩,⟨Z791,(R (R Z1628 u31 31) u160 160),Z2704,Z4012⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4136,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1057,Z2026,Z3091⟩,⟨(R u65 Z447 65),Z1216,Z2241,Z3663⟩,⟨Z658,Z1437,Z2513,Z3945⟩,⟨Z815,(R u34 (R Z1729 u2 2) 34),(R u62 Z2762 62),Z4032⟩⟩,⟨⟨⟨Z277,Z4155,Z277,Z277⟩,(R u82 Z1103 82),Z2097,(R (R u62 (R Z3202 u61 61) 62) u190 190)⟩,⟨Z522,Z1260,(R (R Z2328 u111 111) u125 125),Z3820⟩,⟨Z713,(R u95 Z1487 95),(R (R Z2615 u59 59) u179 179),Z3966⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1791 103),(R u63 Z2821 63),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4077,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,(R u103 Z1882 103),Z2922⟩,⟨(R u103 Z342 103),Z1156,(R u98 Z2151 98),Z3327⟩,⟨Z599,(R u82 Z1328 82),(R Z2376 u126 126),Z3911⟩,⟨Z779,(R Z1548 u126 126),Z2680,Z3996⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4122,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),(R u98 Z1937 98),(R u62 Z2972 62)⟩,⟨(R Z404 u104 104),Z1191,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3560⟩,⟨Z633,Z1400,(R Z2459 u176 176),Z3931⟩,⟨Z795,(R u95 Z1633 95),(R (R Z2722 u61 61) u181 181),Z4018⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4141,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1065,Z2064,(R (R Z3096 u59 59) u188 188)⟩,⟨Z455,Z1223,(R (R Z2297 u61 61) u173 173),Z3704⟩,⟨Z664,(R Z1441 u91 91),(R Z2539 u97 97),Z3951⟩,⟨Z819,(R u98 Z1739 98),Z2776,(R Z4039 u91 91)⟩⟩,⟨⟨⟨Z293,Z4160,Z293,Z293⟩,(R u82 Z1113 82),Z2106,(R (R u63 (R (R (R Z3247 u31 31) u59 59) u61 61) 63) u191 191)⟩,⟨Z539,Z1280,Z2333,Z3849⟩,⟨Z718,Z1502,Z2623,Z3972⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),Z2862,Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4091,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z964 u91 91),(R u103 Z1893 103),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨Z347,Z1161,(R u98 Z2163 98),Z3491⟩,⟨(R Z613 u108 108),(R u82 Z1334 82),(R Z2381 u126 126),Z3915⟩,⟨Z783,(R u127 (R u95 Z1589 95) 127),Z2691,Z4004⟩⟩,⟨⟨⟨Z176,Z4127,Z176,Z176⟩,(R u82 Z1012 82),(R u98 Z1950 98),Z2995⟩,⟨(R u1 Z423 1),Z1199,Z2228,Z3632⟩,⟨Z648,Z1404,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3935⟩,⟨Z805,(R u95 Z1638 95),Z2736,Z4024⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4145,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1075,Z2077,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z488,Z1227,Z2307,Z3769⟩,⟨Z670,(R (R (R Z1469 u31 31) u61 61) u157 157),(R u34 (R u18 Z2561 18) 34),Z3956⟩,⟨Z823,(R Z1769 u39 39),Z2795,(R Z4043 u91 91)⟩⟩,⟨⟨Z300,(R u82 Z1120 82),(R Z2115 u97 97),(R u63 (R u62 Z3268 62) 63)⟩,⟨Z547,Z1288,(R u62 Z2341 62),Z3895⟩,⟨Z722,Z1508,(R (R Z2641 u119 119) u123 123),Z3977⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),(R Z2880 u184 184),Z4062⟩⟩⟩,⟨⟨⟨⟨(R Z113 u131 131),Z4114,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u18 Z972 18),(R u34 Z1906 34),Z2958⟩,⟨Z382,(R u95 Z1172 95),Z2183,Z3498⟩,⟨(R Z617 u108 108),(R (R (R Z1364 u31 31) u59 59) u155 155),(R u63 Z2394 63),Z3920⟩,⟨Z787,(R u95 (R Z1600 u91 91) 95),Z2697,Z4008⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4131,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1037,(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),(R Z3016 u126 126)⟩,⟨(R u65 Z440 65),Z1210,Z2235,Z3639⟩,⟨Z653,Z1420,Z2488,Z3940⟩,⟨Z811,(R u34 (R u1 Z1663 1) 34),(R (R Z2750 u119 119) u125 125),Z4028⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4149,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1087 18),Z2091,(R (R u62 (R Z3198 u61 61) 62) u190 190)⟩,⟨(R Z510 u66 66),Z1236,(R (R Z2323 u111 111) u125 125),Z3800⟩,⟨Z701,(R u95 Z1474 95),(R u98 (R u82 Z2587 82) 98),Z3962⟩,⟨(R u18 (R u1 Z836 1) 18),Z1780,(R u63 Z2808 63),(R Z4047 u91 91)⟩⟩,⟨⟨Z328,Z1133,(R u34 Z2122 34),(R u63 Z3272 63)⟩,⟨(R Z564 u91 91),(R u18 Z1302 18),(R u62 Z2345 62),Z3900⟩,⟨(R u95 Z753 95),Z1514,(R (R Z2646 u119 119) u123 123),Z3982⟩,⟨(R u82 Z912 82),(R u98 Z1829 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4074,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z926,(R Z1875 u39 39),(R (R Z2911 u104 104) u128 128)⟩,⟨(R u103 Z335 103),(R (R Z1153 u31 31) u151 151),(R u34 Z2134 34),Z3323⟩,⟨Z593,(R u82 Z1322 82),Z2364,Z3907⟩,⟨(R Z772 u111 111),Z1534,Z2673,Z3988⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4119,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z998 82),(R u34 Z1922 34),Z2965⟩,⟨(R Z401 u104 104),Z1187,Z2211,Z3547⟩,⟨Z630,Z1397,Z2450,Z3925⟩,⟨Z792,(R (R Z1629 u31 31) u160 160),Z2710,Z4013⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4137,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1058,Z2028,(R (R Z3092 u59 59) u188 188)⟩,⟨(R u65 Z449 65),Z1217,Z2242,Z3665⟩,⟨Z659,Z1438,Z2525,Z3946⟩,⟨Z816,(R u98 Z1735 98),(R u62 Z2767 62),(R Z4034 u91 91)⟩⟩,⟨⟨⟨Z282,Z4156,Z282,Z282⟩,(R u82 Z1107 82),Z2100,(R u63 Z3234 63)⟩,⟨Z524,Z1267,Z2329,Z3823⟩,⟨Z714,Z1490,(R (R Z2616 u59 59) u179 179),Z3967⟩,⟨(R u82 (R u65 Z864 65) 82),Z1792,(R u63 Z2824 63),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4081,(R u65 Z28 65),(R u65 Z28 65)⟩,Z950,Z1886,(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨(R u103 Z344 103),(R u95 Z1157 95),(R u98 Z2152 98),Z3328⟩,⟨Z605,(R u82 Z1329 82),(R Z2378 u126 126),Z3912⟩,⟨Z780,(R Z1551 u126 126),Z2681,Z3997⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4124,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),(R u98 Z1938 98),(R u62 Z2977 62)⟩,⟨(R Z405 u104 104),Z1192,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3582⟩,⟨Z634,Z1401,(R Z2460 u176 176),Z3932⟩,⟨Z796,(R u95 Z1634 95),(R (R Z2726 u61 61) u181 181),Z4019⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4142,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1069,Z2065,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z459,Z1224,(R (R Z2299 u61 61) u173 173),Z3756⟩,⟨Z665,(R Z1442 u91 91),(R u34 (R u18 Z2551 18) 34),Z3952⟩,⟨Z820,(R u98 Z1740 98),Z2782,(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4162,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1114 82),Z2109,(R u63 (R u62 Z3265 62) 63)⟩,⟨Z542,(R Z1282 u91 91),(R u62 Z2335 62),Z3854⟩,⟨Z719,Z1503,Z2624,Z3974⟩,⟨(R u82 Z901 82),(R u34 Z1801 34),Z2863,Z4059⟩⟩⟩,⟨⟨⟨⟨Z88,Z4093,Z88,Z88⟩,(R Z967 u91 91),(R u103 Z1894 103),Z2946⟩,⟨Z353,(R u95 Z1163 95),(R Z2166 u108 108),Z3493⟩,⟨(R Z614 u108 108),Z1337,(R u63 Z2385 63),Z3916⟩,⟨Z784,(R u127 (R u95 Z1594 95) 127),Z2692,Z4005⟩⟩,⟨⟨⟨Z184,Z4128,Z184,Z184⟩,Z1023,(R u103 Z1997 103),Z3001⟩,⟨(R u1 Z426 1),Z1200,Z2229,Z3633⟩,⟨Z650,Z1407,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3936⟩,⟨Z807,(R u95 Z1640 95),(R (R Z2747 u119 119) u125 125),Z4025⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4146,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1077 18),Z2086,(R (R Z3123 u108 108) u128 128)⟩,⟨Z497,Z1228,Z2309,Z3773⟩,⟨(R Z693 u142 142),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u98 (R u82 Z2577 82) 98),Z3957⟩,⟨Z824,(R u103 Z1777 103),(R Z2800 u126 126),(R Z4044 u91 91)⟩⟩,⟨⟨Z303,(R u82 Z1121 82),(R Z2116 u97 97),(R u63 Z3269 63)⟩,⟨Z551,(R u18 Z1290 18),Z2342,Z3896⟩,⟨Z723,(R u62 Z1509 62),(R (R Z2642 u119 119) u123 123),Z3978⟩,⟨(R u82 Z907 82),(R u34 Z1812 34),(R Z2881 u184 184),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4115,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z981 18),(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125)⟩,⟨Z385,(R Z1178 u119 119),(R (R Z2191 u59 59) u171 171),Z3500⟩,⟨Z618,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u63 Z2398 63),Z3921⟩,⟨Z788,Z1606,Z2699,Z4009⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4133,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1038,(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),(R Z3017 u126 126)⟩,⟨(R u65 Z441 65),Z1211,Z2236,Z3641⟩,⟨Z654,Z1432,Z2499,Z3942⟩,⟨Z812,(R u34 (R u1 Z1666 1) 34),(R (R Z2752 u119 119) u125 125),Z4029⟩⟩,⟨⟨⟨Z244,Z4150,Z244,Z244⟩,(R u18 Z1088 18),Z2093,(R (R u62 (R Z3199 u61 61) 62) u190 190)⟩,⟨Z512,Z1247,(R Z2324 u111 111),Z3813⟩,⟨Z702,Z1478,Z2594,Z3963⟩,⟨(R u18 (R u1 Z838 1) 18),Z1781,(R u63 Z2811 63),(R Z4048 u91 91)⟩⟩,⟨⟨(R u103 Z330 103),Z1136,(R u34 Z2125 34),(R u63 Z3273 63)⟩,⟨Z565,(R u18 Z1303 18),Z2356,(R Z3901 u91 91)⟩,⟨(R u95 Z756 95),(R u62 Z1515 62),Z2647,(R Z3984 u91 91)⟩,⟨(R u82 Z914 82),(R u98 Z1841 98),(R (R Z2907 u119 119) u128 128),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4075,(R u65 Z24 65),(R u65 Z24 65)⟩,Z934,(R u103 Z1880 103),Z2912⟩,⟨(R u103 Z336 103),(R (R Z1154 u31 31) u151 151),(R u34 Z2135 34),Z3324⟩,⟨Z594,(R u82 Z1323 82),Z2368,Z3908⟩,⟨Z777,Z1538,Z2678,Z3991⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4120,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),(R u34 Z1924 34),(R u62 Z2966 62)⟩,⟨(R Z402 u104 104),Z1188,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3553⟩,⟨Z631,Z1398,(R Z2456 u176 176),Z3929⟩,⟨Z793,(R (R Z1630 u31 31) u160 160),Z2713,Z4014⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4138,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1059,Z2029,(R (R Z3093 u59 59) u188 188)⟩,⟨(R u65 Z450 65),Z1218,Z2276,Z3670⟩,⟨Z660,Z1439,(R Z2537 u97 97),Z3947⟩,⟨Z817,(R u98 Z1736 98),(R u62 Z2768 62),(R Z4035 u91 91)⟩⟩,⟨⟨⟨Z287,Z4158,Z287,Z287⟩,(R u82 Z1108 82),Z2102,(R u63 Z3235 63)⟩,⟨Z529,Z1268,Z2331,Z3847⟩,⟨Z715,(R Z1498 u125 125),(R (R Z2619 u59 59) u179 179),Z3970⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1796 u97 97),(R Z2829 u39 39),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4083,(R u65 Z29 65),(R u65 Z29 65)⟩,Z953,Z1888,(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R u103 Z345 103),Z1158,(R u98 Z2160 98),Z3488⟩,⟨Z608,(R u82 Z1331 82),(R Z2379 u126 126),Z3913⟩,⟨Z781,(R u127 (R u95 Z1583 95) 127),Z2682,Z3998⟩⟩,⟨⟨⟨Z146,Z4125,Z146,Z146⟩,(R u82 Z1010 82),(R u98 Z1948 98),Z2989⟩,⟨Z406,Z1196,(R (R Z2222 u111 111) u123 123),Z3585⟩,⟨Z645,Z1402,(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3933⟩,⟨Z797,(R u95 Z1635 95),Z2732,Z4020⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4143,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1070,Z2067,(R (R Z3119 u123 123) u128 128)⟩,⟨Z472,Z1225,(R (R Z2300 u61 61) u173 173),Z3765⟩,⟨Z667,Z1447,(R u34 (R u18 Z2557 18) 34),Z3954⟩,⟨Z821,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2783,(R Z4041 u91 91)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4163,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1115 82),(R Z2112 u97 97),(R u63 (R u62 Z3266 62) 63)⟩,⟨Z543,(R Z1283 u91 91),(R u62 Z2337 62),Z3866⟩,⟨Z720,(R u62 Z1504 62),Z2630,Z3975⟩,⟨(R u82 Z902 82),(R u34 Z1802 34),Z2869,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4095,(R u1 Z91 1),(R u1 Z91 1)⟩,Z970,Z1898,Z2947⟩,⟨Z366,(R u95 Z1166 95),Z2170,Z3495⟩,⟨(R Z615 u108 108),Z1349,(R u63 Z2388 63),Z3918⟩,⟨Z785,(R u127 (R u95 Z1595 95) 127),Z2693,Z4006⟩⟩,⟨⟨⟨Z185,Z4129,Z185,Z185⟩,Z1025,(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3007⟩,⟨(R u65 Z434 65),Z1202,Z2230,Z3635⟩,⟨Z651,Z1412,(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),Z3937⟩,⟨Z808,Z1649,(R (R Z2748 u119 119) u125 125),Z4026⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4147,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1082 18),Z2088,(R u62 Z3194 62)⟩,⟨Z498,Z1229,Z2311,Z3774⟩,⟨(R Z694 u142 142),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u98 (R u82 Z2583 82) 98),Z3958⟩,⟨Z828,(R u103 Z1778 103),(R Z2804 u126 126),(R Z4045 u91 91)⟩⟩,⟨⟨Z306,Z1126,Z2117,(R u63 Z3270 63)⟩,⟨Z556,(R u18 Z1293 18),(R u62 Z2343 62),Z3897⟩,⟨Z724,(R u62 Z1510 62),(R Z2643 u119 119),Z3979⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),(R Z2883 u184 184),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z983 18),(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125)⟩,⟨Z387,Z1182,(R (R Z2193 u59 59) u171 171),Z3521⟩,⟨Z621,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u63 Z2401 63),Z3922⟩,⟨Z789,Z1617,Z2700,Z4010⟩⟩,⟨⟨⟨Z194,Z4134,Z194,Z194⟩,Z1046,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3071⟩,⟨(R u65 Z443 65),Z1212,Z2239,Z3642⟩,⟨Z656,Z1433,Z2511,Z3943⟩,⟨Z813,(R u34 (R u1 Z1668 1) 34),Z2753,Z4030⟩⟩,⟨⟨⟨Z262,Z4153,Z262,Z262⟩,(R u18 Z1089 18),Z2094,(R (R u62 (R Z3200 u61 61) 62) u190 190)⟩,⟨Z518,Z1248,(R (R Z2325 u111 111) u125 125),Z3816⟩,⟨Z703,(R u95 Z1484 95),Z2595,(R Z3964 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z1789 103),(R u63 Z2815 63),Z4050⟩⟩,⟨⟨Z331,Z1142,(R u34 Z2128 34),(R u63 Z3274 63)⟩,⟨(R Z587 u140 140),(R u18 Z1306 18),Z2357,Z3902⟩,⟨(R u95 Z758 95),(R u62 Z1516 62),Z2652,Z3985⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1850 u104 104) u108 108),(R (R Z2908 u104 104) u119 119),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4076,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,(R u103 Z1881 103),Z2921⟩,⟨(R u103 Z341 103),(R (R Z1155 u31 31) u151 151),(R u98 Z2148 98),Z3325⟩,⟨Z597,(R u82 Z1325 82),Z2370,Z3909⟩,⟨Z778,Z1540,Z2679,Z3995⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4121,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),(R u98 Z1936 98),(R u62 Z2971 62)⟩,⟨(R Z403 u104 104),Z1190,(R (R Z2218 u108 108) u111 111),Z3559⟩,⟨Z632,Z1399,(R Z2458 u176 176),Z3930⟩,⟨Z794,(R (R Z1631 u31 31) u160 160),(R (R Z2721 u61 61) u181 181),(R Z4017 u91 91)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4139,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1064,Z2031,(R (R Z3094 u59 59) u188 188)⟩,⟨(R u65 Z452 65),Z1222,Z2283,Z3697⟩,⟨Z663,Z1440,(R Z2538 u97 97),Z3950⟩,⟨Z818,(R u98 Z1737 98),(R u62 Z2773 62),(R Z4036 u91 91)⟩⟩,⟨⟨⟨Z288,Z4159,Z288,Z288⟩,(R u82 Z1109 82),Z2103,(R u63 Z3244 63)⟩,⟨Z531,Z1271,(R u62 Z2332 62),Z3848⟩,⟨Z716,Z1500,(R (R Z2620 u59 59) u179 179),Z3971⟩,⟨(R u18 Z894 18),Z1799,Z2859,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4085,(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,(R u103 Z1892 103),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R u103 Z346 103),(R u95 Z1160 95),(R u98 Z2161 98),Z3489⟩,⟨Z612,(R u82 Z1332 82),(R Z2380 u126 126),Z3914⟩,⟨Z782,(R u127 (R u95 Z1588 95) 127),Z2690,Z4000⟩⟩,⟨⟨⟨Z172,Z4126,Z172,Z172⟩,(R u82 Z1011 82),(R u98 Z1949 98),Z2994⟩,⟨(R u1 Z411 1),Z1197,Z2224,Z3613⟩,⟨Z646,Z1403,(R (R (R Z2483 u104 104) u108 108) u111 111),Z3934⟩,⟨Z804,(R u95 Z1637 95),Z2733,Z4023⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4144,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1074,Z2076,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z486,Z1226,(R (R Z2302 u61 61) u173 173),Z3767⟩,⟨Z668,Z1452,(R u34 (R u18 Z2560 18) 34),Z3955⟩,⟨Z822,Z1746,Z2789,(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4165,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1119 82),(R Z2114 u97 97),(R u63 (R u62 Z3267 62) 63)⟩,⟨Z545,Z1286,(R u62 Z2339 62),Z3868⟩,⟨Z721,(R u62 Z1507 62),Z2636,Z3976⟩,⟨(R u82 Z903 82),(R u34 Z1810 34),Z2878,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4099,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z971 18),(R Z1903 u97 97),Z2948⟩,⟨Z380,(R u95 Z1169 95),Z2172,Z3496⟩,⟨(R Z616 u108 108),(R (R (R Z1363 u31 31) u59 59) u155 155),(R u63 Z2392 63),Z3919⟩,⟨Z786,(R u127 (R u95 Z1599 95) 127),Z2696,Z4007⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4130,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1032,(R (R (R u103 Z2006 103) u104 104) u111 111),(R Z3012 u126 126)⟩,⟨(R u65 Z437 65),Z1205,Z2233,Z3637⟩,⟨Z652,Z1413,(R (R (R Z2487 u104 104) u108 108) u128 128),Z3938⟩,⟨Z810,(R Z1658 u128 128),(R Z2749 u119 119),Z4027⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4148,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1083 18),Z2089,(R u62 Z3196 62)⟩,⟨Z504,Z1235,Z2320,Z3794⟩,⟨(R Z695 u142 142),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u98 (R u82 Z2586 82) 98),Z3959⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z1779 103),(R Z2805 u126 126),(R Z4046 u91 91)⟩⟩,⟨⟨Z308,Z1129,(R u34 Z2119 34),(R u63 Z3271 63)⟩,⟨(R Z559 u91 91),(R u18 Z1299 18),Z2344,Z3899⟩,⟨Z725,(R u62 Z1513 62),(R (R Z2645 u119 119) u123 123),Z3981⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),Z2898,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4117,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z985 18),(R u34 Z1917 34),(R (R Z2961 u123 123) u125 125)⟩,⟨Z391,Z1184,(R (R Z2195 u59 59) u171 171),Z3525⟩,⟨Z622,Z1394,Z2435,(R Z3923 u91 91)⟩,⟨Z790,Z1623,Z2703,Z4011⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4135,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1053,Z2025,Z3087⟩,⟨(R u65 Z446 65),Z1215,Z2240,Z3661⟩,⟨Z657,Z1436,Z2512,(R Z3944 u91 91)⟩,⟨Z814,(R u34 (R u1 Z1669 1) 34),(R u62 Z2755 62),Z4031⟩⟩,⟨⟨⟨Z275,Z4154,Z275,Z275⟩,(R u18 Z1094 18),Z2096,(R (R u62 (R Z3201 u61 61) 62) u190 190)⟩,⟨Z519,Z1259,(R (R Z2326 u111 111) u125 125),Z3817⟩,⟨Z705,(R u95 Z1485 95),Z2606,Z3965⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1790 103),(R u63 Z2817 63),Z4051⟩⟩,⟨⟨Z332,(R (R Z1150 u31 31) u151 151),(R u34 Z2131 34),Z3317⟩,⟨(R Z588 u140 140),(R u82 Z1316 82),Z2359,Z3903⟩,⟨(R u95 Z762 95),Z1528,Z2653,Z3986⟩,⟨Z917,Z1852,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4072⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
