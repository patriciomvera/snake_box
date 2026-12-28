import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (lf 90119) (lf 11879702697) (lf 139103053766813) (lf 3309933)) (node (lf 86321931657363) (lf 103366643826858) (lf 129758144512202) (lf 10603487262)) (node (lf 8043492070650799079562) (lf 15638143177) (lf 70926889558109) (lf 16107044918)) (node (lf 30239724199943) (lf 7852466261) (lf 3424567) (lf 131956428636256))) (node (node (lf 10134610055) (lf 102266662445218) (lf 6376087631) (lf 3219847)) (node (lf 47832447049751) (lf 139100906021045) (lf 132507057873069) (lf 138549069316126)) (node (lf 1302559) (lf 120410416439435) (lf 139104127525053) (lf 13826023502)) (node (lf 1044936280432255142) (lf 12617996333166656897046) (lf 3260741) (lf 131957099724906))) (node (node (lf 11476885643) (lf 12685058197) (lf 106994141370980030466244642) (lf 95667712540696)) (node (lf 7969822190145161576596) (lf 12617908384) (lf 16175169768) (lf 16107044899)) (node (lf 123705863954589) (lf 113813078204559) (lf 3326211) (lf 16912449603)) (node (lf 129205167055019) (lf 1794139) (lf 3359067) (lf 129205167055019))) (node (node (lf 3422740499) (lf 12416524441) (lf 1612345298024710182) (lf 86871887822876)) (node (lf 50031738707987) (lf 1876169) (lf 16980549845) (lf 11677777966)) (node (lf 1859747) (lf 50033618231379) (lf 3440927) (lf 15704342614)) (node (lf 15906250925) (lf 53332555816989) (lf 3342691) (lf 15906250925)))) (node (node (node (lf 1204359) (lf 16174686377) (lf 123709890863261) (lf 3359091)) (node (lf 954862087519248530) (lf 1548349) (lf 129207784521898) (lf 102265185058846)) (node (lf 1286173) (lf 58829979623499) (lf 70926889361469) (lf 13087752250)) (node (lf 92370185240710) (lf 14832836821) (lf 3211577) (lf 15704342629))) (node (node (lf 13355901063) (lf 3825639475) (lf 6375989279) (lf 3359103)) (node (lf 87421443301511) (lf 16980091061) (lf 139104396091565) (lf 1335350)) (node (lf 157236471259162) (lf 8634058123378647646346) (lf 139104060407996) (lf 14631329882)) (node (lf 58827831877675) (lf 53332287348821) (lf 3211591) (lf 138554572243056))) (node (node (lf 96217938911371) (lf 30239992635415) (lf 860261) (lf 13087473688)) (node (lf 1269787) (lf 680003) (lf 64329148555315) (lf 16912449571)) (node (lf 10805813401) (lf 113813011087502) (lf 3482023) (lf 123159127523406)) (node (lf 8633913991695816810658) (lf 12765570287405265141786) (lf 3490139) (lf 8633913991695816810658))) (node (node (lf 10403094675) (lf 1531963) (lf 16175145129) (lf 102265050841116)) (node (lf 102815008792731) (lf 1026937276964864194) (lf 2007273) (lf 138550143057966)) (node (lf 1482915) (lf 50033618214931) (lf 3178789) (lf 123159932829786)) (node (lf 166029410254886) (lf 68725987057741) (lf 3457383) (lf 166029410254886)))) (node (node (node (lf 1335435) (lf 63225610018867) (lf 8265136760400524181660) (lf 3539315)) (node (lf 30238650343447) (lf 68723570860077) (lf 62129722712109) (lf 119857371365406)) (node (lf 1279072875734867994) (lf 58829979607051) (lf 14020102025498824900700) (lf 123157785346106)) (node (lf 7046766631) (lf 48934106587207) (lf 3473723) (lf 933989))) (node (node (lf 1138699) (lf 7852236853) (lf 123709890961569) (lf 3473791)) (node (lf 86871553228934) (lf 9298010295745849426076) (lf 9298226494919463764140) (lf 704547)) (node (lf 88521357615247) (lf 893005) (lf 8658067569) (lf 835651)) (node (lf 58827831861259) (lf 15101272277) (lf 3211601) (lf 58827831861259))) (node (node (lf 113810124955783) (lf 1396146124410372118) (lf 1908965) (lf 123155503644696)) (node (lf 50029859676187) (lf 1728707) (lf 1666395641519816754) (lf 11677491246)) (node (lf 1008894837821505688) (lf 794703) (lf 3391755) (lf 131955220676686)) (node (lf 1417261) (lf 120960977617050) (lf 3375457) (lf 1417261))) (node (node (lf 12013723795) (lf 1414163272303001626) (lf 1925227) (lf 119857237147676)) (node (lf 102815008776339) (lf 56630687883271) (lf 1908921) (lf 13825065014)) (node (lf 1482925) (lf 120410819158163) (lf 3162411) (lf 128657491050586)) (node (lf 97318524510351) (lf 123709890978005) (lf 3211625) (lf 97318524510351)))) (node (node (node (lf 873787397950750854) (lf 63225610002451) (lf 6510338135) (lf 3342709)) (node (lf 47830836371475) (lf 12685107373) (lf 68727060930605) (lf 10604036126)) (node (lf 121508719763613) (lf 120410416455883) (lf 14020088509751603462204) (lf 128655343566906)) (node (lf 15637749927) (lf 52232641470487) (lf 3547567) (lf 15704342630))) (node (node (lf 1197998185629564939) (lf 12148170901) (lf 15101264032) (lf 85772107743256)) (node (lf 48932092846101) (lf 12416589985) (lf 7584194665) (lf 15033172003)) (node (lf 87971601760398) (lf 15906611405) (lf 3162371) (lf 16107044931)) (node (lf 129204361732267) (lf 123709622395033) (lf 3424599) (lf 129204361732267))) (node (node (lf 927828394254614662) (lf 1405154423310975000) (lf 56631493189671) (lf 128653061865496)) (node (lf 32437673615379) (lf 1679555) (lf 68727329415253) (lf 119858445107246)) (node (lf 811043) (lf 925773) (lf 3490073) (lf 15033172054)) (node (lf 12684992683) (lf 1810525) (lf 3514795) (lf 12684992683))) (node (node (lf 14161436819) (lf 103916399648923) (lf 1630362445917470762) (lf 128653330300956)) (node (lf 120409073901723) (lf 113263121064130) (lf 15638143161) (lf 827446)) (node (lf 1368103) (lf 119860928987282) (lf 3506479) (lf 15033213024)) (node (lf 96768768655502) (lf 139103053766869) (lf 3391851) (lf 96768768655502))))) (node (node (node (node (lf 155659) (lf 132503030849705) (lf 139103322218709) (lf 3285391)) (node (lf 99516339626131) (lf 103366643826842) (lf 129758144512170) (lf 10940039198)) (node (lf 8043618172539944263826) (lf 127557845983430) (lf 70926889558077) (lf 933942)) (node (lf 56628540203047) (lf 7852499029) (lf 3473719) (lf 15033319520))) (node (node (lf 11208351879) (lf 98968060313746) (lf 6376087583) (lf 3375485)) (node (lf 47832446984199) (lf 139100906021037) (lf 139104127639757) (lf 11677319203)) (node (lf 157232243359766) (lf 129206509461643) (lf 139104597410012) (lf 704579)) (node (lf 1400875) (lf 12617996333166656798742) (lf 3293509) (lf 15704408170))) (node (node (lf 13624369291) (lf 16443220149) (lf 125359560868002) (lf 10200989720)) (node (lf 972878684850667668) (lf 12349472928) (lf 132506990739632) (lf 16107462768)) (node (lf 10805829785) (lf 13893189830) (lf 3350935) (lf 16913031292)) (node (lf 129204361715851) (lf 12765570287955625001034) (lf 3391835) (lf 129204361715851))) (node (node (lf 5570224147) (lf 1515689) (lf 1908841) (lf 10940022812)) (node (lf 50031738707979) (lf 1745101) (lf 16980549813) (lf 128654538260526)) (node (lf 10773348927599370633250) (lf 63227757764691) (lf 3473695) (lf 16107044950)) (node (lf 15906349229) (lf 51133398229021) (lf 3359079) (lf 15906349229)))) (node (node (node (lf 1335431) (lf 1080961229026328744) (lf 139103322218653) (lf 3391859)) (node (lf 954862087519273109) (lf 33539064504349) (lf 1941613) (lf 13087522846)) (node (lf 33537051025429) (lf 58829979639883) (lf 68727329366109) (lf 113262180548666)) (node (lf 95668720124038) (lf 16443449557) (lf 3359035) (lf 15705350250))) (node (node (lf 13356032135) (lf 7852171315) (lf 1843297) (lf 3383707)) (node (lf 86871620378770) (lf 12684992669) (lf 139104127393965) (lf 12483584058)) (node (lf 157236471259158) (lf 1679437) (lf 1139544861982818492) (lf 15033172035)) (node (lf 32438747488267) (lf 48934106603545) (lf 3162443) (lf 16912449650))) (node (node (lf 113810124955787) (lf 1396146674501828646) (lf 893029) (lf 113259898847256)) (node (lf 17044376608787) (lf 811075) (lf 64329148424243) (lf 16912769148)) (node (lf 123705863938201) (lf 6510207053) (lf 3514795) (lf 15369617486)) (node (lf 8633859947400709554314) (lf 121510733373595) (lf 3539291) (lf 8633859947400709554314))) (node (node (lf 12013707411) (lf 33539064422427) (lf 132506789159081) (lf 13087506460)) (node (lf 120407194837147) (lf 1630279) (lf 2007257) (lf 12482723894)) (node (lf 1417385) (lf 63227757748243) (lf 3195173) (lf 14630559834)) (node (lf 20267261994) (lf 68725987057693) (lf 3506535) (lf 20267261994)))) (node (node (node (lf 1597579) (lf 63225878454323) (lf 9298154428528259072156) (lf 3178869)) (node (lf 47830836387863) (lf 68723570860061) (lf 68726792478797) (lf 123155906297886)) (node (lf 121506840682651) (lf 99739700883462732043010058) (lf 14020102025498824900668) (lf 12483076154)) (node (lf 7046897705) (lf 48934106587159) (lf 3506491) (lf 1876082))) (node (node (lf 2885902347) (lf 7852171285) (lf 15101296856) (lf 3506559)) (node (lf 1253401) (lf 12685090993) (lf 9298240007367613317292) (lf 1335382)) (node (lf 88521357582479) (lf 14832738507) (lf 8658067553) (lf 1597542)) (node (lf 90067113590792198824411146) (lf 123709622493337) (lf 3277139) (lf 90067113590792198824411146))) (node (node (lf 113811198697607) (lf 1515577) (lf 1941733) (lf 10201374744)) (node (lf 32437539397651) (lf 1859779) (lf 1666395641519685682) (lf 13087653934)) (node (lf 319523) (lf 925775) (lf 3457291) (lf 13825359950)) (node (lf 4094009387) (lf 120960977551514) (lf 3408225) (lf 4094009387))) (node (node (lf 14161207443) (lf 1414163272302936090) (lf 59930564976683) (lf 123155772080156)) (node (lf 120407194820755) (lf 12027664488512300269574) (lf 1777849) (lf 704566)) (node (lf 1876141) (lf 119860996235458) (lf 3408175) (lf 131956025983066)) (node (lf 96218744414351) (lf 123709890977997) (lf 3309929) (lf 96218744414351)))) (node (node (node (lf 1105927) (lf 63225878437907) (lf 6510338127) (lf 3252619)) (node (lf 47832446984211) (lf 12685107357) (lf 110016382146554406048989228) (lf 128653464518686)) (node (lf 121508719730837) (lf 129206509478091) (lf 139104664527069) (lf 131953878499386)) (node (lf 12416589993) (lf 47834326425623) (lf 3178821) (lf 16107044966))) (node (node (lf 10403045515) (lf 16443154611) (lf 123709823844512) (lf 86871619387416)) (node (lf 5973155865) (lf 103366442483872) (lf 8657969257) (lf 15033720928)) (node (lf 87421510402190) (lf 1695823) (lf 3187075) (lf 16107724912)) (node (lf 102815948431499) (lf 15101272217) (lf 3473751) (lf 102815948431499))) (node (node (lf 927837190347636870) (lf 12416622745) (lf 1612345848116297798) (lf 131951596797976)) (node (lf 32437673615371) (lf 1745091) (lf 68727329415221) (lf 123156980039726)) (node (lf 1368227) (lf 925793) (lf 3391773) (lf 827478)) (node (lf 11611234445) (lf 53332555817045) (lf 3162467) (lf 11611234445))) (node (node (lf 7748434236364146507923) (lf 103916399583387) (lf 1630362445917274154) (lf 131951865233436)) (node (lf 120409073868947) (lf 109964519030918) (lf 134155989614776) (lf 1876022)) (node (lf 30239724216359) (lf 1744981) (lf 3522863) (lf 15369764960)) (node (lf 96218677297294) (lf 121510733455517) (lf 3441003) (lf 96218677297294))))) (node (node (node (node (lf 9518817198302440800262) (lf 16174686383) (lf 123709890928797) (lf 3375473)) (node (lf 954848893111279762) (lf 103366643761306) (lf 129758144315562) (lf 95668115193886)) (node (lf 8043618172539944263818) (lf 1663051) (lf 70926889492573) (lf 16912449590)) (node (lf 56628003266567) (lf 14564368595) (lf 3506487) (lf 138553498501216))) (node (node (lf 13355835527) (lf 102266595197074) (lf 6376054863) (lf 3391869)) (node (lf 84022336846697872777953286) (lf 139100906021021) (lf 139104127639725) (lf 11678277678)) (node (lf 1288081172555055126) (lf 8043708269824413548682) (lf 139104597409980) (lf 1597526)) (node (lf 32438747504683) (lf 12617996332616565440534) (lf 3342661) (lf 138554169589866))) (node (node (lf 13624500363) (lf 9002857885867424759956) (lf 1876069) (lf 102264782405656)) (node (lf 972878685320454294) (lf 581699) (lf 16175169712) (lf 933923)) (node (lf 123705863954585) (lf 13893189774) (lf 3416479) (lf 13825130574)) (node (lf 129205167022219) (lf 12765570287955625000986) (lf 3440987) (lf 129205167022219))) (node (node (lf 82814444134824463330082835) (lf 1515673) (lf 1621357445551783976) (lf 95667980976156)) (node (lf 87421711769747) (lf 1876173) (lf 16443416757) (lf 131953073193006)) (node (lf 1384611) (lf 63228026200147) (lf 3490079) (lf 933974)) (node (lf 8707709976289488486540) (lf 68725718605853) (lf 3408231) (lf 8707709976289488486540)))) (node (node (node (lf 1597575) (lf 1466419) (lf 139103053717661) (lf 3424627)) (node (lf 1237015) (lf 68723570860085) (lf 68727060930667) (lf 113260301500446)) (node (lf 1279055281468424212) (lf 50033081278475) (lf 68727329366077) (lf 12482953274)) (node (lf 1384489) (lf 16443482325) (lf 3391803) (lf 16107044965))) (node (node (lf 891803995751956615) (lf 4094107701) (lf 6510321753) (lf 3408255)) (node (lf 83573018345606) (lf 16980091053) (lf 9298240007368016167116) (lf 1597603)) (node (lf 1288081172555055126) (lf 630859) (lf 1056863) (lf 15033983072)) (node (lf 58827831894059) (lf 53332287348761) (lf 3457359) (lf 58827831894059))) (node (node (lf 113811198697611) (lf 1396146674501828630) (lf 958565) (lf 10201251864)) (node (lf 17044376608779) (lf 1630403) (lf 63228563054643) (lf 11677384750)) (node (lf 15100813469) (lf 647245) (lf 3547567) (lf 13825261646)) (node (lf 8633913990596238000266) (lf 120410684874907) (lf 3244381) (lf 8633913990596238000266))) (node (node (lf 14161191059) (lf 32439015923739) (lf 15638012073) (lf 113260167282716)) (node (lf 120407060603019) (lf 56630687948871) (lf 2007225) (lf 548918)) (node (lf 1482921) (lf 63228026183699) (lf 3309861) (lf 15369715802)) (node (lf 20267261990) (lf 68725718556701) (lf 3539303) (lf 20267261990)))) (node (node (node (lf 1335443) (lf 32439284424723) (lf 9298167940976408625308) (lf 3277173)) (node (lf 47832447000599) (lf 68723570745373) (lf 68726792478765) (lf 10604027934)) (node (lf 103914654638229) (lf 99740291179273090748661770) (lf 14020102025498824769596) (lf 15369453626)) (node (lf 11879653543) (lf 48934106488855) (lf 3522875) (lf 16912449637))) (node (node (lf 5033385995) (lf 12416622771) (lf 123709823844512) (lf 3539327)) (node (lf 48932092846103) (lf 12685090977) (lf 1974385) (lf 14630469667)) (node (lf 87971601793174) (lf 15906480331) (lf 8657969249) (lf 15704342595)) (node (lf 102816082665643) (lf 14564368537) (lf 3359063) (lf 102816082665643))) (node (node (lf 113811198828687) (lf 31339772813337) (lf 2007269) (lf 15369175064)) (node (lf 32437539397643) (lf 1459221260487196738) (lf 1666395090623021106) (lf 113261375242286)) (node (lf 352291) (lf 7584096333) (lf 3424531) (lf 138552290541646)) (node (lf 7315234859) (lf 990912328639266970) (lf 3440993) (lf 7315234859))) (node (node (lf 12013756563) (lf 1414162721943142426) (lf 58830516477995) (lf 15369207836)) (node (lf 102815008776331) (lf 12027736546106338197510) (lf 16443580633) (lf 14630469686)) (node (lf 1876149) (lf 981901281160872082) (lf 3440943) (lf 14630666330)) (node (lf 96768768688294) (lf 139103322218715) (lf 3342697) (lf 96768768688294)))) (node (node (node (lf 319495) (lf 102816485367955) (lf 6510338079) (lf 3449251)) (node (lf 30238650327047) (lf 16980091067) (lf 139104396091627) (lf 131951999451166)) (node (lf 8117288054694580748428) (lf 129207314784459) (lf 139104664527037) (lf 12483182650)) (node (lf 15637815465) (lf 52232641372183) (lf 3195205) (lf 933990))) (node (node (lf 11476787339) (lf 12685090997) (lf 63229100089443) (lf 10200834072)) (node (lf 10330573028832560988180) (lf 12617973936) (lf 1657395039200706664) (lf 1335398)) (node (lf 88521357631641) (lf 5302214727) (lf 3195139) (lf 933955)) (node (lf 129205167038635) (lf 14564270233) (lf 3490135) (lf 129205167038635))) (node (node (lf 1204243) (lf 1515701) (lf 1612345848116297766) (lf 10201481240)) (node (lf 50029859659787) (lf 1679561) (lf 13724904574675183108148) (lf 11677769774)) (node (lf 1400995) (lf 1513271053890732108) (lf 3522845) (lf 1876054)) (node (lf 15906218155) (lf 53332555817037) (lf 3260771) (lf 15906218155))) (node (node (lf 15944596496403) (lf 102816351084699) (lf 1630361895557480490) (lf 10469916700)) (node (lf 120409073868939) (lf 14564270279) (lf 2072701) (lf 835638)) (node (lf 56628003282983) (lf 6241820755) (lf 3359031) (lf 15033221216)) (node (lf 11879702701) (lf 139103053766861) (lf 3457387) (lf 11879702701))))) (node (node (node (node (lf 1138823) (lf 16174686381) (lf 139103322218701) (lf 3482023)) (node (lf 954862087250813074) (lf 102816283967642) (lf 1062978719843958954) (lf 10603642910)) (node (lf 8043618171440365453450) (lf 50033081294923) (lf 70926889492541) (lf 12482797626)) (node (lf 56628540137479) (lf 14832804051) (lf 3522871) (lf 1876070))) (node (node (lf 11208417415) (lf 1482805) (lf 6376054815) (lf 3416479)) (node (lf 87421443301523) (lf 12685058205) (lf 139104396091597) (lf 442403)) (node (lf 1288081172555055126) (lf 8634004080183119200394) (lf 139104597278908) (lf 14630469699)) (node (lf 58827026571307) (lf 1777753) (lf 3162439) (lf 16107061360))) (node (node (lf 112160656171146) (lf 31339772796967) (lf 827491) (lf 10201096216)) (node (lf 972878685320454292) (lf 614467) (lf 16175136944) (lf 1335410)) (node (lf 15100813471) (lf 13893157006) (lf 3449251) (lf 119860592590926)) (node (lf 6862972516324592599178) (lf 12765570287955624935450) (lf 3473755) (lf 6862972516324592599178))) (node (node (lf 10134659219) (lf 12416524441) (lf 16175145161) (lf 10469425180)) (node (lf 87421711769739) (lf 1876181) (lf 1135041811574325428) (lf 11677876270)) (node (lf 1417379) (lf 63228026216531) (lf 3522847) (lf 16912449622)) (node (lf 1433647) (lf 68725987057749) (lf 3424615) (lf 1433647)))) (node (node (node (lf 1204363) (lf 32439284441139) (lf 139103053652125) (lf 3506547)) (node (lf 17044108140563) (lf 33539064438813) (lf 62129722712141) (lf 10603905054)) (node (lf 1279072873654468628) (lf 58829174300683) (lf 68727329235005) (lf 119859250413626)) (node (lf 3825541159) (lf 14832803989) (lf 3440955) (lf 16108003440))) (node (node (lf 204807) (lf 7852204085) (lf 12987084341976450695256) (lf 3441023)) (node (lf 86871620378758) (lf 16980091037) (lf 8855504637150434525356) (lf 13825761358)) (node (lf 88521357615255) (lf 761933) (lf 25636634718) (lf 1876163)) (node (lf 58827026554891) (lf 53332287332377) (lf 3490127) (lf 58827026554891))) (node (node (lf 96217938911367) (lf 1396146674501730326) (lf 1876195) (lf 119856968712216)) (node (lf 32437673631771) (lf 1663171) (lf 1666395641519816786) (lf 102266258800686)) (node (lf 15100813465) (lf 7584096335) (lf 3383707) (lf 128656685744206)) (node (lf 8633913991695749628042) (lf 120960977617098) (lf 3318163) (lf 8633913991695749628042))) (node (node (lf 10403111059) (lf 1414163272303001642) (lf 1080992018976014504) (lf 10469687324)) (node (lf 120409073885339) (lf 47834057990151) (lf 1908953) (lf 1597494)) (node (lf 1876137) (lf 102158438020455122562727954) (lf 3326245) (lf 14630568026)) (node (lf 166029410254886) (lf 105181121517887267174711324) (lf 3178857) (lf 166029410254886)))) (node (node (node (lf 1597587) (lf 63225878470707) (lf 6510338139) (lf 3309941)) (node (lf 30238650327059) (lf 12685107381) (lf 68727060930637) (lf 15369224222)) (node (lf 121506840682637) (lf 99740291233316286277107722) (lf 14020102025498287898684) (lf 12483084346)) (node (lf 12416524455) (lf 52232641470535) (lf 3350935) (lf 16913309820))) (node (node (lf 5033517067) (lf 12685058227) (lf 15101296800) (lf 3309953)) (node (lf 5972893717) (lf 12685025441) (lf 70926084186217) (lf 14631067738)) (node (lf 87971601793166) (lf 13758980237) (lf 1729453183732678752) (lf 15705071722)) (node (lf 96218878664843) (lf 15101272265) (lf 3408215) (lf 96218878664843))) (node (node (lf 783713206178758790) (lf 31339772715033) (lf 57731273252903) (lf 10201382936)) (node (lf 50031738724379) (lf 1646787) (lf 2007157) (lf 11677646894)) (node (lf 417827) (lf 794701) (lf 3162391) (lf 14630469718)) (node (lf 11879686315) (lf 120410617757850) (lf 3490145) (lf 11879686315))) (node (node (lf 14161240211) (lf 103916399648939) (lf 1630362445917470794) (lf 10469818396)) (node (lf 120407194820747) (lf 113812943986823) (lf 16443449529) (lf 15033172022)) (node (lf 1026919682631073954) (lf 116562394103954) (lf 3457327) (lf 138553095848026)) (node (lf 96768768688270) (lf 123709890977949) (lf 3359083) (lf 96768768688270)))) (node (node (node (lf 4764917767) (lf 837768498751226002) (lf 6376087639) (lf 3187075)) (node (lf 47830836371463) (lf 103916399665309) (lf 132507057873101) (lf 10604134430)) (node (lf 8117414157133615939732) (lf 129207314800843) (lf 139104664395965) (lf 138550948364346)) (node (lf 15637881001) (lf 12617996333166656897094) (lf 3227973) (lf 16912449638))) (node (node (lf 13624270987) (lf 16443187381) (lf 106993846205060452603936802) (lf 10939990040)) (node (lf 828750302635278484) (lf 12617973920) (lf 132507057856689) (lf 15704809578)) (node (lf 10805829789) (lf 1504253957890457670) (lf 3293443) (lf 1597554)) (node (lf 102816082649227) (lf 1008925627771322520) (lf 3539287) (lf 102816082649227))) (node (node (lf 1812127763) (lf 12416622745) (lf 1612345848116068390) (lf 138548666662936)) (node (lf 50031738740763) (lf 1745097) (lf 13724936101521842143284) (lf 15369355310)) (node (lf 1466531) (lf 1728595) (lf 3408159) (lf 835670)) (node (lf 12685025453) (lf 68725987057755) (lf 3309923) (lf 12685025453))) (node (node (lf 46731190542357) (lf 846779546229620890) (lf 130307900137643) (lf 138548935098396)) (node (lf 6862900449933387776138) (lf 15638012103) (lf 70926889558125) (lf 15704342582)) (node (lf 56628540153895) (lf 7852433491) (lf 3408183) (lf 128657893703776)) (node (lf 132503030849709) (lf 121510733389981) (lf 3539307) (lf 132503030849709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15d22f1c62b0bc5 0x1ebe2f387ad8c3a 0x15a3d8c03d0689 0x18742ea47b3807a) (w 0x153c314852e8f6b 0x174431586288f6f 0xd6c3cd46298a5e 0x1eee1ad869c8f73)) (q (w 0x11843dec5490bd1 0x1f0618f83ce8f7f 0x1f0e16782d30901 0x18123e2c2eb0685) (w 0xd6c3d047c78c56 0x1f2e01d83448f93 0x7ea3e6c54d0acd 0x60c0f447cf8382))) (q (q (w 0x1f4e1ad87728fa3 0x1f563b983e10cf5 0x18d23ebc6330a5d 0x159e2b3852f0a9a) (w 0x1f662bb86070ac5 0x1c6a3edc2eb0691 0x60c0f647dd86b6 0x1f8605481388fbf)) (q (w 0x1d5a3f1c05503f1 0x1da23f2c4170832 0x1f963f28759083e 0x7aa3f3c0df0251) (w 0x1fae34487e9835a 0x1fb60fb803f0909 0x87a3f7c0910255 0x774292421f846a)))) (q (q (q (w 0x51c09c47f183b2 0x1fd62ba81ec8fe7 0x19e23fbc49d0981 0x1fe6338866d063e) (w 0xfd43fdc14f086d 0x1ffe12d81768ffb 0x1d12400c3b90871 0x4da401c13700aa)) (q (w 0x1acc00c480580aa 0x15437848078e4a 0x153c31148098d9a 0x175e2ec85d69017) (w 0xb0a2d6c6070b59 0x17642d7480d8412 0x1602407c5790b5f 0x107c34848118a8e))) (q (q (w 0x170631585c09027 0x163240ac54b0b25 0x20662af88178c4e 0x6240ac8150b91) (w 0x6235bc7290d6e 0x6240dc6bb0e5a 0xac2355c7090d56 0x207615f82c303be)) (q (w 0x15bc16a85430b49 0x18be317852e903f 0xecc1748407086d 0xba2410c4390772) (w 0xb02411c4070806 0xab4294882583c2 0x1ffe13087fe904f 0x20a61fe831907a5))))) (q (q (q (q (w 0x1d1a415c2170d0d 0x1d5a416c6d900aa 0x1d1a417c421084a 0x10da418c6b70096) (w 0x15242bb483387ea 0x1d2241bc1ed106b 0x6241cc81b0096 0x1c9435987450096)) (q (w 0x1d6241cc8390832 0x20e441dc41b084a 0x1d2402a86da9073 0x1d1402a86d6907b) (w 0x40a41fc83d0832 0x1d9a081c105001e 0x1d12082c6a1084e 0x3fa420c68d084e))) (q (q (w 0x1a3a421c013002e 0x21064208429084a 0x2116379841f0de9 0x211e3ae841f0ed9) (w 0x3cc424c0f70031 0x109439286b30eae 0xb441e7484b8842 0x18ac2be484d859e)) (q (w 0x213e2a585848afb 0x148a428c565049e 0x16e2429c45308aa 0x215e2b088558c3a) (w 0x18ac2da48598746 0x216e40885608b6b 0x85c2b2884f04a1 0x1bbc3548018909f)))) (q (q (q (w 0x15dc30386308d53 0x21760f685778a5e 0x7b442fc54d0af5 0xb02431c5bf10c3) (w 0x219e156886583fa 0x1892434c3fd05d1 0x152c2b2486b8c4e 0x1624310856a90db)) (q (w 0x15409d458982c6 0xa5c100817690df 0x1c343ae86b30dae 0x12c09b487183be) (w 0x1ffa43ac0f510e7 0xa6414e87970d96 0x21e60fe817690ef 0x49243dc05503ed))) (q (q (w 0x152c2bc412590b2 0x5da2a5c56503da 0xb5243ec75d0d66 0x57c140487f8b36) (w 0x1154292488182ba 0x22043ff888388a6 0x1e5c36581768fff 0x96c13087ff0d97)) (q (w 0x58c2a1856e8f2f 0x15be03983d08a87 0x4d2440c049026d 0x221e0788885814e) (w 0x222621384190d25 0xa0a43cc20110f1 0x3e409d488b853a 0x1c4420c870c911b)))))) (q (q (q (q (q (w 0x3d407886b6911f 0x12409d489181f2 0x6244ac0f51127 0xaf244bc0f501e2) (w 0x205c2bf4899840a 0x227612882711137 0x16dc44fc6270b85 0x228e42d81229143)) (q (w 0x48a452c8230865 0x8143d448a78f9a 0x16b42b148a98dd2 0x22b61b386909157) (w 0x1602457c7bd0b75 0x22c60f687ad8f5a 0x196a459c2070581 0x22245ac65f0a62))) (q (q (w 0x226120838f0236 0x46e34284270dad 0x1d7245bc2cd05f5 0x4aa45cc697084e) (w 0x1a1436b885990b2 0x19e03380889177 0x1d5a044c8130d1d 0x22604484270846)) (q (w 0x204e34584270e49 0x1a9635286d30031 0x1abe39086af0031 0x22243ac841d0d1d) (w 0x22fe21e869a917b 0x10f43bf48c18d3e 0x7b43ec812a9187 0x18ce2ec8632918b)))) (q (q (q (w 0x131a463c5670255 0xf943b448c98602 0x206a465c6730f0a 0x17da466c3470052) (w 0x29c42448cf8c56 0x50c09c81370152 0x234615c84c69093 0x83410b82830e21)) (q (w 0xc141af83d691a7 0xa1403a822291ab 0x187430648d78502 0x1d2246cc58f0c1b) (w 0x17da46dc02b068e 0x1e023e3c4bd0f8e 0x2376245848d0986 0x1312315c62b0c11))) (q (q (w 0x67c26348df8916 0x238e09e813491c3 0x2396268854d0c21 0x239e16682cf0685) (w 0x23a637a81830edd 0x23ae23b88cf0c45 0x182c476c6270afd 0x1826405860891df)) (q (w 0x85c14984d10a2a 0x3ac20a480b8a5a 0xb6416d884d07ae 0x1d8a478c2cf05a2) (w 0x114c25848f386b6 0x23de014834691eb 0x23e611a823d0505 0x1d8c36b82050985))))) (q (q (q (q (w 0x92c245848d0306 0x1514311857f0a2e 0x9c42c5858d0a9e 0x19bc149821707d6) (w 0x32407c80eb111e 0x1d6445e87e50a5a 0x9342be862291f7 0x223c14982170a2e)) (q (w 0x14b424581dd11ae 0x15f426188f28afb 0xad409f866f07d6 0x4ec09b808d0572) (w 0x1d84379887d11f6 0x1d943ac86b30ece 0x22f427882530ebe 0x1b6a2bec26304ba))) (q (q (w 0x23ee0bc818303f2 0x11dc23083050fb5 0x15142a485f90bd2 0x23ec127857f0b06) (w 0x85c44e47db91ba 0x1c440c186730526 0x235c36d80c901d6 0xacc0eb81fd026e)) (q (w 0x10f404a87db0572 0x1e0c3a4865102ee 0x1e143bf86f70efa 0x15f420c86bb0ef6) (w 0x94c132825d04c6 0x22f43f2883b09e2 0x1f6e3d6824a8afb 0x68c10688fb83de)))) (q (q (q (w 0x235e14c88d70506 0x23ea3d6c7ad03dd 0x223c47ec217035a 0x974131817711ae) (w 0x12c028801901e6 0x1d843a286f30306 0x1d7c3b2875d0d66 0x20ec41f87e504a6)) (q (w 0xe5c23048d7917a 0x152430585e909aa 0xe5e2bf85830a8a 0x7640e545e98496) (w 0x83447fc283050e 0x3cc47e87110bd2 0x60c02580511036 0x1df43c18749087a))) (q (q (w 0x106435d877f0dee 0x15f441f81e711ae 0x20ec3f288bd11e2 0x12c47f457d84a6) (w 0x22243f2874901f2 0x23fa2f4c6bb084a 0x22260258051112e 0x15a444bc61f0a71)) (q (w 0x6bc480c163000a 0x189c3054903834e 0x85c2f48710920b 0x15444445e9841a) (w 0x1acc39287450e1a 0x222620c841b117a 0x6b40f74907842e 0x242e20c86f29213))))))) (q (q (q (q (q (q (w 0x23be26888ef04a1 0x20fc0f385e90eb1 0x1e0c37b88bd1076 0x182c31385e48bd3) (w 0xe641ce84d508c2 0xe5e1cb82508733 0x1bdc0c183998732 0x1d643bf843d0bd2)) (q (w 0x1e0c45e883b107e 0x21b4091439d8efa 0x24362b981ee8bcb 0x234038890711dd) (w 0x1d140258051100e 0x23be45e84190836 0x131c10384b10981 0xd6c1a187630632))) (q (q (w 0x118422e82eb08c6 0x1d7c2ba85470bce 0x106420d87450eba 0x106c0f6883e920f) (w 0xe74483839d117a 0x20fc21e81830fca 0x10643b0875f117a 0x10643b2839d0836)) (q (w 0xe7420c86f3073a 0x14ec29c8004873b 0x14ee19083448a73 0x241e075813f026d) (w 0x72c14c81d70579 0x23dc05641cf839e 0x1d92487c28700e2 0x1eb4488c251042e)))) (q (q (q (w 0x73c487888f035a 0x15f40f3875f0306 0x14ec379808d0ec2 0x4ec41d87451092) (w 0x1f9447886b3073a 0x6640c44849917a 0x81426181f9004e 0x1acc245848d0ec6)) (q (w 0x7ec0fe81cc921f 0x814479491383f2 0xc142fb847a922b 0x1cc31183d70a9e) (w 0xa2400c89178a2e 0x7dc15e80270346 0x14b4487891503f2 0x14ec42486d70d66))) (q (q (w 0x1d143b0857d0276 0x19bc1f588f11076 0xe743f288bd120e 0x2432424c7590ece) (w 0x9cc486c58d0a8a 0x732487c1ad0306 0x24660fb82bd03b2 0x1d7c48786d7122a)) (q (w 0x3dc06486b30ec2 0x19bc3b3829301f2 0x814263490f920e 0x223c48786f2922b) (w 0x15f43ac884901f2 0x21261ce87e5117a 0x66440d88dd122d 0xa5c09d8177004e))))) (q (q (q (q (w 0x76429d81cd01f2 0x7e40fb82bd0346 0x1aec45e87e50a5a 0x20ec3a4877f0ef6) (w 0x7ec015818891bb 0xd1c182847b0346 0x188c2a785f7068a 0x8143c0848d0a2e)) (q (w 0x1aec29688dd0402 0x17de41d87490efe 0x14ec466c21d1199 0x21e407c82830276) (w 0xa2414982bd0e22 0x241c33987850ef6 0x233409d48dd8d76 0x73407c82970506))) (q (q (w 0xd1a466c6bb0a76 0x20ec46d490f8056 0x15bc09d48db8832 0x7f4466456f81e6) (w 0x9c0fc81fb10f2 0x14ec40d877b0276 0x7ea48bc56f0d76 0x21e40fe88cd11b6)) (q (w 0xf642b7881b0ef6 0x20ec3a4853b0bee 0x22f420c86bb0fca 0xf6448b80f91232) (w 0x1e142be88dd0bee 0x10643a486bb0a76 0x1f9445e883b1092 0x60c3be45f7873a)))) (q (q (q (w 0x226c12848798dee 0x2432466c21704de 0x1df446dc26f0306 0x106414981ad042e) (w 0xa1415b813691bb 0x23743c1490d81f2 0x1bdc486871111bb 0x237620c88dc921b)) (q (w 0x1064483890d0ce5 0x88a486c7e5117a 0xa1c14b813b00e2 0x1bdc46e871101f2) (w 0x1b6c0e7890d057a 0x1d24339853b0bee 0x106435d87850efe 0xe742be89071092))) (q (q (w 0xe7645e87e51076 0x15ca29dc1d70399 0x17de2c6857d8c4e 0x1b5a424c3870829) (w 0x7ea46ec75f0306 0x244c486c15b02ba 0x82415882bc9227 0xf4248bc16b02da)) (q (w 0x85c13a491981f2 0x15362a685949237 0x1d742cac4430901 0x145c2458745063e) (w 0x106c29683eb0526 0x241c33787670832 0x22f420c839d11e2 0x153c311815d0fca)))))) (q (q (q (q (q (w 0x60c3af454f8b16 0x106c41f81ef0b17 0x15cc0d188bd0832 0x153e2a7858d0a8a) (w 0x4d4483c07306ed 0xf5c1e9813f070e 0x1d14149831f0cde 0x3243f287250ece)) (q (w 0x85c2a7891b04de 0x22f420c841b073a 0xce42ca454f8346 0x4d41418119082a) (w 0xe1c1bb807300f2 0xc7c07c83d707a6 0x1d7439287450e1a 0x106420d839d0fca))) (q (q (w 0x23409d4595917a 0x5742a78594923b 0x165602a83448a9f 0x1d9420c854f0de5) (w 0x110c244454f8832 0x1182490c31f123f 0x24843a249238306 0x106c1ce875d0d66)) (q (w 0x22f4478854f0832 0x58422784428837 0x23c602881388a9f 0x122220dc41b0fc9) (w 0x1d22490c0410086 0xd22492c31f1076 0xc7c1a24927863e 0xe7441d87491253)))) (q (q (q (w 0x1d24028841b0fca 0x3cc07b881b1076 0x24ae45e87e50836 0x247a496c3530f01) (w 0xc7c3bd86bb0e5a 0x1f9441d8749073a 0x464141491f8836 0x77419c81c7082a)) (q (w 0x4d448f854f0902 0xf4c039807906e2 0xc7c025883907ae 0x22f43a4805500a2) (w 0x1aec396839d1076 0x46649587e50836 0x106c39689070275 0xf5c1e983870232))) (q (q (w 0x249445e87e51256 0x4661ce841b0fca 0xe763a484190e89 0x106e41d87e5063e) (w 0x120a483c35b0ea1 0x222c387491f893a 0x148a492c20d042e 0xe34208492b89ae)) (q (w 0x149a497c5250a52 0x92a498c4d70512 0x1274291489b9136 0x242e48586f69267) (w 0xf5c168854f0911 0x153a49ac7e50836 0x1f9420d83d705a2 0x148414181c6926f))))) (q (q (q (q (w 0x24d449b8481094a 0xf4c41c801500f2 0x12c028805507ae 0x1f9420d81190262) (w 0xfe61fc8868926b 0x21a620d89350689 0xe7249ac9070e91 0x22f4434839d9076)) (q (w 0x201c20c881a90d3 0xd241ce49378052 0x4e407b80f3126e 0x1f9420d88bd026e) (w 0x1cc09a493990d2 0x20e407983d71277 0x1f9420d839d00a2 0x106e45e893910d2))) (q (q (w 0x1a7241cc29d0509 0x23f2434c35b040a 0x8ec29348fd8306 0x24f62be860a9273) (w 0x24ae267848b1255 0x17f249fc0fb07a1 0x11f42c889418c0e 0x1c440d6891b1287)) (q (w 0x77c0fb49458f06 0x6540fb494783b2 0x65401381889293 0x7ea4a5c1f703f6) (w 0x149a4a6c9130082 0x85c138494f8552 0x254e0d6847a92a3 0x15fc4aac6270bf1)))) (q (q (q (w 0x25661a2839c92af 0xc1421e89451215 0x1b6c064877d12b2 0x3e420d877f129a) (w 0x1e0c3f288bd0276 0x15bc00c89370056 0xe7419086bb117a 0xd1c4ac82cf0fca)) (q (w 0x1b6a2b7c419073a 0xe5c0bc81831226 0x1df43c18217087a 0x23420d877f0642) (w 0x15bc1e5813b0dee 0xe743f288bd12b2 0xd1a1cbc88f0832 0x24de1418071126e))) (q (q (w 0x4641ce83210a42 0x25642b783cb0276 0x25161cb88bd0fca 0x4644adc29d0a49) (w 0x88a4a2c945072e 0x147c14180710476 0xf2c09d8397128a 0x46420c86bb0ade)) (q (w 0xe5e4ac87e5117a 0x3e409d8321126d 0xe743f288bd12b2 0x23722b7c119053a) (w 0x1aee48881791226 0x1d9246ec43d08f9 0x11f449bc75f087a 0x15fc2a285f9128b)))))))) (q (q (q (q (q (q (q (w 0x6b44a586d692bb 0x1d84182895d0346 0x1acc2b7888f0836 0x106c35d839712b2) (w 0x1bcc046856f111e 0x25643f2839d0642 0x243c4a646bb872e 0x25763b081ad0dae)) (q (w 0x16442a485fd1289 0x644ae828904e6 0xb3c19086b301e6 0x4ec06487e5073a) (w 0x15bc44788bd0d76 0xc1420d83970ec2 0x246c3b2494592b2 0x17f42a485911216))) (q (q (w 0x2514294848b08f6 0x3cc1e5801912ba 0x223c35d813b0192 0xe5c3b086b30ade) (w 0x256416783050642 0x106c08c87e5073a 0x23942bd4397917a 0xa1444781ed042e)) (q (w 0x20fc0f3841b039e 0xe5c1ce804b1076 0x11b40d041cf917a 0xadc15682a910fa) (w 0x686392875d07f2 0x6b42a285730fa1 0x1e426788890c16 0x73c0d083d106be)))) (q (q (q (w 0x235c0c588ef026a 0x1d7c3b289370306 0x1d843ac81191216 0x20ec41f81e70836) (w 0x1acc028801901e6 0x1c941cb839d0096 0x9ba0c5c8bd0fca 0x9140bb41a18a9a)) (q (w 0x148425482b90412 0xd6c3b184c1098e 0x1b40c584d705fe 0x1cc09a875d07f2) (w 0xf5c03c811907a6 0x14400c87e501e6 0x1c941ce804b0d66 0xd0c45e83970eb2))) (q (q (w 0x15f42fc418b873a 0x152623e81eb039f 0x68c0d688390e19 0x1d8441d883f0232) (w 0x14400c80f30836 0xe5c1ce804b0d66 0x46645e87e50e4a 0x8342a385810495)) (q (w 0x106c49b8760873b 0x62c18281190a92 0x20ec41f841b0ec2 0xa1a08cc8bd072e) (w 0xd6c3d3418b81f2 0xb3c16883d68a8f 0x1f440c187da8a93 0x1e0c21e83988adf))))) (q (q (q (q (w 0xe5c41f81830bd2 0x10643bf88bd084a 0x7aa1cbc41b0232 0x16aa1ccc5450ae6) (w 0xc4c2cd841b8c3e 0xe5c485454585aa 0x46608c84190efa 0x1a921cbc1470269)) (q (w 0x1aba2bdc05100aa 0x3cc2bd86d5009e 0x4e409a803b105a 0x160618f83d68afb) (w 0x23fa2d5c0510fc1 0x149a2f4c28702ba 0x123428b45f9853a 0x179e30e85e68bfb))) (q (q (w 0xba2305c3f305d1 0xfcc1e746b38712 0x1f6e0a084368d77 0xba23f0c3b705d1) (w 0x23b42e147e585fa 0xe661cc858c9077 0x1636143807907a1 0x182a41fc33307a1)) (q (w 0x834143488987e2 0x22f64958476911f 0x145a46bc1c303f5 0x7aa472c52d11d6) (w 0x78c41248eb906a 0x23b602a8348904b 0x23be35b841f100d 0x18fe324863f0031)))) (q (q (q (w 0x23fe161823d0581 0xb5400288970b35 0x83c10a89008b37 0x5960b28018842b) (w 0x1dca44bc147086d 0x107c3a2490b86a6 0x246a495c82f0e8e 0x1bc3f9491b8bee)) (q (w 0x10943a54945826e 0xa6414249598eba 0x207e40f816292bb 0x257e16181df057d) (w 0x25860d6839904e5 0x82a1c5c38b0a45 0x10943904963833a 0xfc41f982e90e4a))) (q (q (w 0x1c3420f870e92cb 0x1d5c06b866e92cf 0x1eb63d6825092d3 0x107c36c496b8306) (w 0xd4c372496d8dae 0x514443496f8daa 0x25c618f8342910f 0xf5a4b9c3f50a4d)) (q (w 0x24c093483f907e 0x189c2af4975884e 0x18a6314842e92ef 0xf0c4bcc89f0c59) (w 0x14cc1ef897b8a5e 0x20ec126497d882e 0x25fe1b38217078a 0x2606183830d0b35)))))) (q (q (q (q (q (w 0x25d44c1c81904e5 0x10c1934985819e 0x4aa4c3c3d1079e 0x12c24c4c24d10b6) (w 0x3e414144b18672 0x11f413684d49317 0x263e10484c2931b 0x49a4c8c48d08ed)) (q (w 0x52415f499381be 0x170e4bb85c2932b 0x25de06f83c71326 0x265e1b483610b35) (w 0xece1dc83b305d1 0xf1a3f0c3b10fc1 0x12c24ccc30b01a2 0x12c626384c103c2))) (q (q (w 0x266e11d82430501 0xf1a4cec0cf024d 0x25240fd499f87be 0x268602187ca9293) (w 0x1b6a4d1c4a30901 0x216c12649a586a2 0x10ba4d3c12710b7 0x4aa2dcc5b90f6a)) (q (w 0x49a3dac3a110ae 0x28409248578ace 0x17642b2812c9353 0x16962d282d48acb) (w 0xafa4d5c3510da9 0x18cc2de49ad855e 0x159c4c946338a5e 0x26be316852e8acf)))) (q (q (q (w 0x19924d8c3eb0c51 0xf7c1f086e9054a 0x26d64d286d49367 0x26524dbc3df0c51) (w 0x189c31649b98536 0x144429786258c4a 0x26ee025813a8c5b 0x16f2410c14f1041)) (q (w 0x189428b45bd8bb2 0x153431a46258a5e 0x26fe2978275137b 0x161a4e0c1430269) (w 0x93431a85878b32 0x941a149c38a5e 0xa4c1384025868a 0x271e0a782be938b))) (q (q (w 0x10e24e4c2530579 0x82415e49cb829e 0x273e2c38250939b 0xbee1a1802505f5) (w 0x2746372835b0db5 0x10ca4e9c0a1024d 0x51c34249d58672 0x175442a83a093af)) (q (w 0x167e2cf82d48bab 0xbea4ecc2430505 0x1aea4edc2e90636 0x37c1e346bb863a) (w 0x168e2d182d493bb 0x14ba4efc1470871 0x64423246318c62 0x13120c8c45b08c2))))) (q (q (q (q (w 0x17642e449e183ae 0x278e07e83d68b93 0x12124dec9bd0a5d 0x28412649e193c2) (w 0x1204022832493cb 0x26f413849e78906 0x27a618f82fa937b 0xaf24f5c3050901)) (q (w 0xe9c21c49ed8512 0x14bc4bc83c493df 0x10dc1c4843892f3 0x27ce14d828293e3) (w 0x118c26149f581d2 0x153e169854e93ef 0x139a1bac2d106e9 0xb3417c44e788aa))) (q (q (w 0x88e0af822285f3 0x7220e3c15d038d 0x5740e641c982ba 0x72e0ae81ca839b) (w 0xdca192c2cf0649 0xb441bb437385a2 0xde6168837886ef 0x8920c4c15b0311)) (q (w 0x57c110422582be 0xca616783288443 0xc9a257c453095d 0x11442374327859e) (w 0x12ce22984b288df 0x87a256c4530959 0x12c2bd421f82be 0x110e0b084428af7)))) (q (q (q (w 0xc5a29dc15d0a75 0xb1c18a4317858e 0xc4e1638312862b 0x137a224c44908c9) (w 0x113426e4465889a 0x126e225849a89bb 0x6ca1b7c2c906dd 0xb1417a41b382aa)) (q (w 0xbce16282f285eb 0x110221fc159087d 0x10743f7444182b2 0x137e2118992883b) (w 0x267a3f7c04911ad 0x21dc3cb48d7882e 0x21de486894a8f2f 0x2602481c1551205))) (q (q (w 0x105c4db42c7858e 0x252e1648996921b 0x1245dc11b1175 0x1504002453f8a7e) (w 0x1629e80048a83 0xe229ec5530071 0x155403240398aa2 0x15462b4816280cb)) (q (w 0x58a2a9c56b02c5 0x167416a41638ada 0xb562d082d48aab 0x14da297c6350a5d) (w 0x189c2ad45378c6e 0xe631380388ab7 0x14f2032c61d00c9 0x17642ac453d8c0e))))))) (q (q (q (q (q (q (w 0x15762cc855c8ab3 0x169a2b4c61f0bb5 0x187c2ab456b8c3e 0x15b630f85708aaf) (w 0x154a002c6210009 0x18842aa45538c42 0x15c630d859e8aab 0xb522ccc6030bb9)) (q (w 0x173c29f42d58c06 0x16762e785a28a7f 0x622a0c5970a81 0x5a400c415b82b6) (w 0x5860b0801882d3 0x620aec15d0031 0x59c00c415f82be 0x165e341801882cf))) (q (q (w 0x622cfc6bd0031 0x1b0c00c45a18d8e 0x169e33180188b47 0x5da00cc6bf0031) (w 0x440bb400b8016 0x5600a81768023 0x10fa0bbc6ad02ed 0xb2c220443f8596)) (q (w 0x10fe223843e8883 0x110a220c4470881 0xb4c0b0444385a6 0x5de397817682c3) (w 0x167a2cbc68b0b2d 0x1cfc2d0459f8e66 0x168e39d85a28b43 0x622d3c66b0b4d)))) (q (q (q (w 0xa743ff40198e6e 0x176621389d28b9f 0x24322edc42312ed 0x107c4bf45dd8a66) (w 0x181e457845a8c07 0x57a30dc0d71389 0x10da30ec0110016 0x35c332461f87b2)) (q (w 0x18861ec8409078a 0x25ea313c89f135d 0x2444c446358616 0x198e2ae81108c6f) (w 0x17a2341c0410395 0x4aa356c00f00ee 0x1af60a386850126 0x93235fc31905f5))) (q (q (w 0x3442ec46c38b0e 0x1ffe33286850d8f 0x4a2457c0a11311 0x1a12455c33f1156) (w 0xfc194490d8252 0x23d24bbc3470686 0x25ee26084c703c2 0x1b944c889410c61)) (q (w 0x78c257497f8dc6 0x2642a049818a4e 0x265e0958993813e 0x231a4cfc3e51331) (w 0xf40e549b78126 0x5400586a4938b 0x96c10389d38022 0x1b7c15f82c104c2))))) (q (q (q (q (w 0x27ee004810693f3 0x19944fec0d112e9 0x27fe0a7814d0c82 0x1b8c372848d0c49) (w 0x1a1404988ba9403 0xa742944a038dae 0x27b612989ec940b 0xc4a503c3350a51)) (q (w 0xd7c1e84313806e 0x282e14482c09413 0xafa506c9d70871 0x3444eb4a0f84a6) (w 0x27c44d7889f078a 0x19941ec86d706ce 0xba41f886d9080a 0x25b437386d30dbe))) (q (q (w 0x1b4c36f82e907e2 0xf0c2e485ea92db 0x17ae18582ed08b6 0x1b7c12e826313a5) (w 0x25d42e183c49423 0x53c342864101a2 0x22dc1a34a13828e 0xca450ac03f000e)) (q (w 0x186c26583c4942f 0x128426244cb8a2a 0x286e50882b91433 0x269a4b6c96d0865) (w 0xa9429349a7842e 0x287e0ee84b2943b 0x1a12510c4810912 0xe824ffc14713fe)))) (q (q (q (w 0x8c0ad4a23812a 0x289e26b84ce944b 0x1802514c905099d 0x16ea24dc49b0b3a) (w 0x10f41cf84771282 0x18061b3830b05da 0xf344d080250d49 0x126424b881e879b)) (q (w 0xafc0ef820a892f 0x3cc35244998586 0xa641604a2b81ee 0xf945094a2d840e) (w 0x25b2517c14d0cca 0x1b4c36f82e90762 0x26064c0852292db 0x2882518c4e10a45))) (q (q (w 0x12842614a21863e 0xf9406b84ca9467 0x3441f283c48997 0x28de1218528946b) (w 0x28e6064820d0505 0x120251dc60d0b89 0x1b7c4e94a3d8666 0xf644d9852893a7)) (q (w 0x103420782e89367 0xe2e1c4838a881b 0x13424c6c98d0791 0xbfc2604a3f887e) (w 0x15c42e683ee9483 0x15c62ef843e87df 0x173624f831d0901 0x10ba2efc0a10255)))))) (q (q (q (q (q (w 0xfac21745d58baa 0x291607786651487 0xa14523c2370445 0x1fda525c2871493) (w 0x1dc1bb4a4d8602 0xc7435d8a4f87a6 0x10da528c2e307e6 0xbb41cf4a53829a)) (q (w 0x26de4db868494ab 0x1a0a356c0790d59 0x12ca52bc28303ae 0x29662448481037a) (w 0xafc0628067018d 0xa640de828480cf 0x29761af84d294b7 0xf4a52fc30507a5))) (q (q (w 0x3c03b8a61864e 0x279a4c3c98706ee 0xba24f3c49d0a9e 0x287a1fdc3ff07f6) (w 0x287e24084890672 0xc14267850b08ed 0x3ac1e883d306be 0x22f2531c3eb0cca)) (q (w 0xf441e9835f060a 0x29961328640917b 0x299e1b580990749 0xba2534c2ed067d) (w 0xb0a535c3bd076a 0x2844634a6d84ca 0x1302537c6cd0dae 0x293c1e74a71893e)))) (q (q (q (w 0x29ce1578528949f 0x149a4d1c31d1345 0x88a53ac4e30542 0x29de140828500ea) (w 0x28365378a0d1349 0x6ce2a8856d0365 0x15b6317860d099d 0x20fa537c3f50865)) (q (w 0x49c1d080c906be 0xe9c44b86850126 0x21b41dd864107e6 0x1b7c3f087d70b7a) (w 0x283436b86d90da6 0x66c26349a5934a 0x29e626084a113a6 0x274a53dc24309cd))) (q (q (w 0xb8c4b64a7d89c6 0xdb42a0496d85be 0x1694367898d0362 0x1b741ee83db1366) (w 0x122c23e86a30da2 0xd9c52a498d88ee 0x1b84319c6331367 0x269450683a70dae)) (q (w 0x24409349a58dce 0xce419a83ce941b 0x29fe07c828494ab 0x1f12540c2990579) (w 0xa4c2654a83860a 0x287c1718a4e8997 0x18a436d4a859442 0xdc2a24a87874e))))) (q (q (q (q (w 0xd0c17e82fa8a8b 0x2a2e1c287c09513 0x293a2bdc57b1219 0xc6c1744a8d8632) (w 0x324515890c951f 0xbac1cf835f07ae 0x71a486c343004a 0x106c18a4a9183ba)) (q (w 0x8ac2324a9390fe 0x149254ac4cf09aa 0xeb45114a97894a 0x2a661718a8c9447) (w 0x28c61fc8a3105d1 0x29921cac395118d 0x2a4a532c629075a 0xd561e2803506aa))) (q (q (w 0xf5c0958a2b0d09 0x2a121c9c35f0726 0xd541e14a2b863e 0x26bc314889f0752) (w 0x269436886dd0dca 0x8ec4ec435586ce 0x15c27d89d301e2 0x71c3528a110412)) (q (w 0x119c250803d098e 0x12042448345004a 0x1b544ecc6d305f6 0x50c3ff4a85934a) (w 0x274a3ffc9f9132a 0x71c14b84c1033a 0x122c24184c503b2 0x9943ff82890a2e)))) (q (q (q (w 0x21543118a230c82 0x172c2e285c10f9a 0x2a1418283230786 0x1b7c22189a50daa) (w 0x11c41aa83670d9a 0x274a2e0c6e90dae 0x1fc429281c70542 0x120c27484690646)) (q (w 0x170424e87f70902 0x110c4d286d506aa 0xd5623886d70dbe 0x14e417880a30749) (w 0x864184831110fe 0x227c1d484d50786 0x26bc31488550c1a 0xd54371843d0c5e))) (q (q (w 0x1a8c36886dd06ce 0xd5636b86cd0dc2 0xa7c53c84e709f5 0xa0c2908a21082a) (w 0x71c07d83d700f2 0xbfc01e86a5149e 0xd1401282dd05be 0x77436982fb0686)) (q (w 0xa7e18f84890902 0x1b521fdc3fb07a5 0x1b7c22189a5053e 0x1b9c54383550db2) (w 0x289c27d429f8db6 0x243453283930b83 0x1f34317860d10aa 0x269436a80250a5e))))))))) (q (q (q (q (q (q (q (q (w 0x1b4c17d834305fe 0x1b5c37389a50daa 0xe4430a8a948727 0x12e41d4845b05aa) (w 0x25fc23b848f085e 0x1b4436e8393060a 0x18342f3843d0dae 0x17444d789550c5e)) (q (w 0x1b9c37186e10f6e 0x284427d43918dca 0x131c4bd851b03c2 0xb7c2338a41149e) (w 0x1b4c17d834305ba 0x136c10884d08727 0x1ba4249859d02c6 0xba4518817f06f6))) (q (q (w 0x1304231846708ba 0x11dc23e848b03aa 0xe441c983050632 0x1b4436e86df0da6) (w 0x10f44d286d50d46 0x2554317860d0bce 0x1b9c37186e1135e 0x1b341aa86d9053e)) (q (w 0x75637386db150e 0xc8c14fc7b10911 0xdee1c48a8a86ab 0xf4c1c8c0770799) (w 0x274a1c9c31f0f82 0x10421e6c2ad0552 0xa74140449385be 0x1ffe06481288d4b)))) (q (q (q (w 0x13724fcc3cd0a4d 0x1aca513c59d0c2e 0xe0451346b38666 0xbfc1a14a318462) (w 0xc8e19183449483 0x28c628b8a310a21 0x25ea532c3350981 0xba253cc2e908ce)) (q (w 0xe2e24e8a4d0716 0x137a542c043026d 0x29944bd4a878142 0x2a4e09f82c09517) (w 0x185a063c241018d 0x151423c4a958b3a 0x10f44d7897f12aa 0x12344d286d10dba))) (q (q (w 0x4a22a2c6e30dca 0x264c4634a9b81b6 0x264e1f483e70b4a 0xc6422d846312f5) (w 0x2a761a3834505d6 0x27c04c80db0b35 0x2a861ec8392953f 0x1b6c0ea83df0db2)) (q (w 0x2822551c9a50daa 0xbd4367839f148a 0x21fc0008a9b0ad6 0x1a8c36886dd1326) (w 0x1b641f483e707b2 0x269436d81d507be 0x16f443687b70ba2 0xe4c2a2842d0fae))))) (q (q (q (q (w 0xf644d286d50dae 0xf7c36c83e907ce 0x1ba437386db03aa 0x1b5455081d48003) (w 0x1ffc1e842f5934a 0x11dc28584cf06be 0x2554482890d060a 0x1f5c4d7886d0b7a)) (q (w 0x1b641ec86e1087a 0x1b5436d81d507be 0x2a8c36b86e3134a 0x6421c9c6e70dd2) (w 0x10f431785e7072a 0xe4c2ce85f30dc2 0x12d455186e30dae 0xf9c36886dd0002))) (q (q (w 0x1b9c36d81d507d2 0x241453140018dd2 0x1b8c21e89af12aa 0x199407583d3063e) (w 0xf7c36c83d907d6 0x269436a86db03aa 0x1b9c00086850dc2 0x16f430740018dd2)) (q (w 0x274424e8a728727 0x7541f0866507b2 0xe5600086d90db6 0x16944c683110a81) (w 0xe7c26a801f00c2 0x17244aa89050742 0x10f43eb89af0b7a 0x1b741ca86e30dc2)))) (q (q (q (w 0xf7400086a30da2 0xd9c36d81d507b6 0x10b436c86e70dae 0xbd41cac1d50db6) (w 0x4a4079868485eb 0x1b921f4c0c90af6 0x116c23184b90982 0x11dc1a3848b05d6)) (q (w 0x21b44aa85e707d2 0x10f43eb89af0c5e 0xf443e083050dc6 0x1b540ea83d9079e) (w 0x1b9c3708395134a 0x24141c888bc885b 0x1b8c21e89af12aa 0x7541ec842d05ea))) (q (q (w 0x269436a83950002 0xf3a000c6e70dc2 0x75618c88290722 0xe7a17ac3670741) (w 0x26dc36b439186ce 0x24c1b387b4872b 0x24c17588ba885b 0x1f8418c86d70686)) (q (w 0x1a141d386df0da6 0x151652980008973 0x10242b5c7e10871 0x1b7c00085450af7) (w 0x22841d245458da6 0x5342a245f38786 0xccc17d45458002 0x25b421b841305ba)))))) (q (q (q (q (q (w 0x1b4c4d286d50002 0xd9c50947b58a8a 0x9ca3ffc6d70f83 0x1f043da4829902a) (w 0x199437486d907ca 0x1ed62a280010dae 0x4486c3f30fc1 0x26363da86d30dbe)) (q (w 0xeec32081470971 0x10dc4d286d50002 0x12e63da8001131a 0xa124c6c3f31519) (w 0xc140d1834507d2 0xa4c4bf84790d9e 0x2804246843d0512 0x1f344aa8a2b0dc6))) (q (q (w 0x1b842a7852f135e 0x1b941ec85450cca 0x44d286d50866 0xfa637487b50972) (w 0x29e42a7831f13b1 0xfa436f86d30a8b 0x1ed425c843307e6 0x269436a800112da)) (q (w 0x10b44eb43e98dce 0x10dc36b86410973 0x1b4c36f83e91046 0x41db83bb0002) (w 0x25da3dac6e7074e 0x1ed436c496d85fa 0xbf452689768f6b 0x1f04000497f85ba)))) (q (q (q (w 0xf6421c86d90dae 0x10cc20586650dce 0x1ed61f480010f6a 0x25b616e838b12d9) (w 0x7541d983950c81 0xfa43da83f50866 0x269436a86d30dbe 0xfd421b81470002)) (q (w 0x600083e90f6a 0x11a427a83cd0a49 0x27e20eac7f7093a 0x149a1cac46909ea) (w 0x8244e983cd09c6 0xe5426084c70952 0xf3419c8524872b 0xc0423484f505d2))) (q (q (w 0xfa61c486df0da6 0x28444e984e309f5 0x130426384a90412 0x14941038a7c8f6b) (w 0xaf24c9c3cd098a 0x264c25484bf1422 0xf363da8469079a 0x1b3a4c9c51d0579)) (q (w 0x10dc15f8621052e 0x16dc3e6889f13fe 0x1b5c1b389b30b7e 0x1b7c36983a70fc2) (w 0x274c50886e70dc2 0x429886e508d2 0x429886e5040e 0xf643ff86648c43))))) (q (q (q (q (w 0x1ffe21c8433029a 0x1b8a310c6e70c42 0x1f8424f86d70c02 0x1b9436f86d3074e) (w 0x1ffc4d2c48b0a62 0x1b843738621098a 0x429886e50daa 0x1b9c4d286e08c43)) (q (w 0x53427284128fff 0x10e421984fb13aa 0x82450889d30ffe 0x188426084c7040e) (w 0x1b944da86d50db2 0x188600086e90a62 0x1ffe04a80d70c05 0x10e421b83b71045))) (q (q (w 0x10c42518522934b 0x181a27ac7e109ea 0x1b8c17689b3087a 0x130423184f50dc2) (w 0x1f8425386d70dce 0x13d636f86d3074e 0x10cc41184670f69 0x1b7c36989a509ea)) (q (w 0x18844da86d50db2 0x153413944f592de 0xba419c84c08c0f 0x1b4c4b683e90c43) (w 0x1ba41ca83890dbe 0x1ed629a86e50a66 0xf324b7c0950c05 0x14cc37286e90f6a)))) (q (q (q (w 0x1ed627a80010a6a 0x1b9c36b8367145d 0x26de1998a88936b 0x1b4c3f089b5086e) (w 0x1b6c27a86d90dbe 0x1f0433244f58f6a 0x1b643e0c6d7029a 0x13d421c843307b2)) (q (w 0x1b9c3da86db0dd2 0x1b9c25c843689eb 0xeec41186d70c82 0x1b6436f86d3076e) (w 0xe9c27a87b50db6 0x1b643e086e68973 0x1b6c1ec84b90872 0x1b6c25c84330f6a))) (q (q (w 0xbb437044b98f6a 0x51c34280931176 0xfcc36b8641086e 0x1b7c36987e10776) (w 0x1b6c25c86d5074e 0x1afc3f044f59356 0x1b4c29986db076e 0xd5c54a46d98dbe)) (q (w 0xe84268836308ca 0x11dc2fd88550c1a 0x1b3c21e8095042e 0x1b9c37086cd044e) (w 0xf2c0e589d3050a 0x122c290803f060a 0x190436b81e10412 0x232426083470686))))))) (q (q (q (q (q (q (w 0xfe41f482fd077a 0x1b940ea83950dc6 0x1b7436f86d30a6a 0x75637483a70da2) (w 0x1f841d883f51519 0x1b6437481d50db6 0x12e400086df0da6 0xf3437441d589ea)) (q (w 0xe5629a85330dca 0x150c26682571311 0xe942f882950322 0x179c2aa85a50a32) (w 0x89c1a6886b10aa 0x157c2b083ab09ae 0x1af450184fb13a6 0x128424582090126))) (q (q (w 0x1b5c36682ed1436 0x1b8425884c1098e 0x1b4436e86df0dce 0x1b9423383d90d46) (w 0x1a140a786410a62 0x1b6c37486d5028e 0xba43328001072a 0xfd41f883f707e6)) (q (w 0xe5436d84330872 0x12e400086df0da6 0x151437243cd83aa 0xfc41f986e90a62) (w 0x1b7c369843307ea 0x7541e683950db6 0x1492000c0010972 0x5c410541d583c2)))) (q (q (q (w 0x35c1e2439582da 0xfa61a886f0879b 0xd6c37b44b98dee 0x15161ad870089eb) (w 0x1c02320c0e50d51 0x68c0f5466586a6 0x1a8e1a986f08d0b 0x1c0235ec3510ded)) (q (w 0xd4440446cf89ea 0x1b560e082868da3 0xfa236cc2930a2d 0x39c32046dd8692) (w 0x1b7e0e282868c83 0x190c370c3ad0de5 0x36c2a046e9814e 0x101417447b581b2))) (q (q (w 0x102621984058812 0xa1a3e0c0f907ad 0x1aa2404c285046e 0x22ee37d80150022) (w 0x22ea4c4c20503e9 0x70414248bb8016 0x26d64c286669357 0x274607980a70275)) (q (w 0x27564a4818903f5 0xf3a305c3890c15 0x1c1203bc3d300ee 0x7340fa49d78a52) (w 0x2166049885893b3 0xd1a4fcca710fc1 0x70419349ff80aa 0x2806143883f07ae))))) (q (q (q (q (w 0x1aa2501c02b13fd 0xc92504c0f501e2 0x284e2448483066a 0x275450dca0303f5) (w 0x1bec45d4a2f80aa 0x291613082c29177 0xa9c531c25b057d 0xd1c19987e494fb)) (q (w 0xa9c15f47e5868a 0x77c0f08528951b 0x2a6e01480ac952b 0x22ea550c1990311) (w 0xa02551c299052e 0x7aa552c28500ea 0x2aa62df8aa790be 0x2aae06884230251))) (q (q (w 0x164a556c2050989 0x5e40fd45e58bca 0x1a741ad8692955f 0x2ace4ab824e9563) (w 0x57a55ac23b0445 0x17b255bc0710042 0x20f2430c46110c2 0x57a55cc1e706a6)) (q (w 0xd4c3a44abb80e2 0x292a55fc781157b 0x56c0fd4ac1837e 0xb3c4764ac382ba) (w 0x6b43bf4ac5859a 0x226c1384ac78e22 0x2b262fb826e9137 0x246c0f54acb83d6)))) (q (q (q (w 0x122454884809237 0x2b360e7847a9523 0x1182567c8b104a1 0xc7c2444ad185d6) (w 0x6140be890095a7 0x149419c841082fb 0x10f426741858a4e 0x2b5e10b84d295ab)) (q (w 0x223e12881a3111d 0x24142694ad983d2 0x2b7610b824a95b7 0x240616584471201) (w 0x29ea56fc2071501 0x235426a4a7b8a3e 0x23564aa890508fa 0x7ba570c1e30965))) (q (q (w 0xddc1eb4ac99592 0xddc1c383d295c7 0x3c05649e393c6 0xe1c1bb4ae5800e) (w 0x83c146826e95cf 0x2ba61dd8438851b 0xd1c014806f11dd 0x46449587f3026e)) (q (w 0x16c41ae48ef8112 0x51c08c4aeb8aaa 0x12ca577c08915db 0x71c2418a910636) (w 0x2b2c0d687710886 0x8243ba81e7042e 0x2240288831002a 0x107c4958847105e)))))) (q (q (q (q (q (w 0x2a3415788ef12ce 0xb0c0ef82890536 0x110e5778845057e 0x10dc4f889b70825) (w 0x20c649581190872 0x1ca441889a50231 0x107c5778443108e 0x46427984388887)) (q (w 0x22408c81470886 0x20c617e88b68887 0x24ac044804b1509 0x224221804b068a) (w 0x4e2221caef1256 0xa435b484595ca 0x4dc03783471342 0x20bc20f882d0272))) (q (q (w 0x51c49584430112 0x1302221c0890232 0xcd4244482d88ce 0xd4c38548ef8906) (w 0x26861a8878092cf 0xbe401649b78ea2 0xbe62bb81e8805b 0x19ea2bbc18310b9)) (q (w 0x2a1638d869d019e 0xa12577c4a10905 0x2b86477848315c2 0x1682578c1a10a5d) (w 0x2bce3c980110016 0x2bd610081fd0015 0x1c54008800b0d55 0x5740ad81f495ef)))) (q (q (q (w 0x2be60bb80110016 0x2bee054804f0271 0x2892442c0f31109 0x28960fb81f50076) (w 0x2bda57ec3510e15 0xf944eb4af7802a 0x2a9451249d787b2 0x2be600a8af895ff)) (q (w 0x1a3257fcaff0509 0x442cb4b0186a6 0x1a5c00a86970016 0x2c16580869c9607) (w 0x2c1e05380f10275 0x2c26024804f02d1 0xf5a585c1dd0989 0x8f41404b0d80f2))) (q (q (w 0xa8e1518a76961f 0x1d52588c35b0f1d 0xd443a94b1386a2 0x6e42528482962b) (w 0x2c66027813a962f 0x251e0da89470509 0x241a587c235161d 0xd6c33d490786a2)) (q (w 0xf7c1f0867e9637 0x3d4078881a963b 0xd4c2d14b1f8e22 0x1d1c1a787729643) (w 0x259e4b3871a9647 0x622592c2050cc9 0x7dc0fa804f032e 0x2ca64a68136964f))))) (q (q (q (q (w 0x2cae1eb883f064d 0x1dfa596cb150f05 0x1dfa597c74f06a2 0x98c0054b318f92) (w 0x241c4964b3384ba 0x88c1414935926a 0x2aec02d813a966b 0x2cd647c8b34966f)) (q (w 0x2c7433883eb0eed 0x4dc01e8284963b 0x2adc1414b3981ea 0x16e417a4ab7826e) (w 0x2cee27687f08b73 0x2ada59ec43d0df9 0xa5c15f4ab79672 0xc34183894a9673))) (q (q (w 0xc3619c84ae860f 0x2c3c29385250382 0xd443254b0f847e 0x2d0659c8b02967f) (w 0x5414b821d04fd 0x2d0e0f881fd0402 0x4e25a2c1c11425 0x7042444b47804e)) (q (w 0x2d2e1a987a09693 0x24ee007893b1655 0x2d3616e82df0825 0x232a5a7c1f10581) (w 0x2d3421b48cb963a 0x2d4613182c2969b 0x149a5a9c48d0d35 0xafa186c525061a)))) (q (q (q (w 0x2642587c297161e 0x9c0fc4b5592aa 0xa7415e4b578042 0x127451b893296b3) (w 0x28de02180fe9267 0x2d6e27182a10a49 0x131c5aec4f10579 0x18043464b5f8542)) (q (w 0x544200869112da 0xe2453582e9057e 0x1a6412e84fb074e 0x1a5c345868f0d3e) (w 0x10ac300c11909c6 0xedc12e84fa92db 0x12fc4b686931046 0x122c24e869b16be))) (q (q (w 0x29d41508b5b0672 0x2d6e34b868b09c6 0x131a5afc3510d19 0x2d8e2348b618412) (w 0x131a5b2c26316b1 0x80c2634b6788d2 0x2dae5b18b0296d3 0x98c4c94b5b96b6)) (q (w 0x264e234898f0412 0x264c5b6c26309f5 0x25cc456499388d2 0x25b4482869309aa) (w 0x93434d88c10afe 0x85c245849d094e 0x1494293863b012a 0x97c343868f0d3e)))))))) (q (q (q (q (q (q (q (w 0x1a2427d8253047a 0x1492456c4e30d32 0xa24460896d893a 0x1534306827109aa) (w 0x35c1e685cb0b8a 0x1034348866106ce 0x1a5c34583d907f2 0x103620c894f0d3e)) (q (w 0x85c20688a50d25 0x119c343868f0d3e 0x2c0c2718699115a 0x1a2434b868b1326) (w 0x2296277840d96b6 0x1802456c5210981 0x1a6c24584a70fc2 0x1a2c34b88ad0fee))) (q (q (w 0x2dac27188ad0a4a 0x2c0a206c8a5081a 0x253a300c8a516c2 0x103430088a589c6) (w 0x180618583c6881b 0x11e2456c0ef07a1 0x203c0f6494f835a 0x10f43df8630901f)) (q (w 0x264e1b385f28f7f 0x1e925adc1e30989 0xeb43a24b6b8616 0xeb432c4b6f8c96) (w 0xeb43c14b718efe 0xab415e4b738cba 0x22643dd4b7583fa 0x2de601e81f496ef)))) (q (q (q (w 0x7e23f6c1c30fd9 0xecc21c4b7996f2 0x98c12e8b028767 0xbd41c984d496f7) (w 0x6640fc439386ce 0xca41a24b7d833a 0x9944e34b7f85ba 0x4400a80189703)) (q (w 0x98c12e878b1666 0x2e1635983429707 0xb74258840112ed 0x1dfc3e48b878602) (w 0x10c439b878b170a 0x25410b8ace9713 0x1bfc3d187190306 0x72c37188390f32))) (q (q (w 0x2cc42638207040a 0xc0432c8b89082a 0x25dc1e583890642 0x1e2c1a18b8505ba) (w 0xc0621887610e6e 0x1b8e0ad8ac50d5d 0x2b3e1ec83d11195 0x2cc610482071175)) (q (w 0x1aa25c2c0930c85 0x29ea5c4c0a70152 0x52453e4a7b871a 0x2e2e015818894fb) (w 0x2772359c2cf0d65 0x5430e49dd8846 0x17f629885fc8c3b 0x266217ac41f05e9))))) (q (q (q (q (w 0x108c51a49998842 0x2e362148128946b 0x1f9a4cfc421133d 0x10844d94b8f8846) (w 0x299e2138a669367 0x24022efc4270bbd 0x1134513415982b2 0x18ce21086329203)) (q (w 0x2c3a3f2c3890fc9 0x3cc49d4a2782e2 0x1afe16e86be9277 0x279a24bc44b092d) (w 0x107c2f949e785ae 0x108e211842c8be7 0x21620bec15302f9 0x109c4cb442d884e))) (q (q (w 0x261e426898690b3 0x2ba2f5c4250bd5 0xc92055c0ab0012 0x2be2408483008a) (w 0x288a30ec1770c39 0x107c1c844198832 0x265e0078ac08723 0x279a31ac4210c69)) (q (w 0x107c4c949e785ba 0x288e0ee84ae9327 0x2b0602183cb0651 0x1da57bc71515ed) (w 0x13e42614b0f87ea 0x2e461ec83d089f3 0x27ea5c9c43d08b9 0xac55049fb800e)))) (q (q (q (w 0x2e5e1a8866c972b 0x1145ccc1dd0399 0x1542ca81f708fe 0x7d45bc8b989737) (w 0x2e76176845e9733 0x2e7e22884530985 0x2e863aa82ed0f3d 0xd1245bcb7f116d)) (q (w 0xf942fe4ba3808a 0x120402281c6974b 0x4fc4d641c78906 0x2e9e1598524935b) (w 0x165a546c13f1519 0x23da5d4c053009a 0x23bc2594bab80a6 0x545614bad8906))) (q (q (w 0x5dc57a8011175f 0x167a5d8c1fd0402 0x7f457a8011002a 0xbd43ac4bb38402) (w 0x11f25dac7830ed2 0xc7c0124bb78616 0x2eee25484c49773 0x2ef614c829715f1)) (q (w 0xa0a5dfc06f0505 0x2d7c34946838d06 0x2f0624e84c496bf 0x131a5e1c367099d) (w 0xd4c3a9446b88d6 0x120a5e3c7a7178b 0x540b04bc98382 0x2f2e227800b0022)))))) (q (q (q (q (q (w 0x2a025e6c1a30501 0xf943ba4bcf83fa 0x1f842194bd18cfa 0x2c9659286f097a7) (w 0x2f5613182010579 0x2a9414280430201 0x2906520846e8087 0x2a2654482cd0685)) (q (w 0xa0a5ebc1f10689 0x2962586c0fb161a 0x296616982cf05b2 0x32e06680cb0a81) (w 0x10a5becb7d09f5 0x7842414bd98796 0xd9c2f54bdb975a 0x2f7618283d68bd7))) (q (q (w 0x28925c8c35f1721 0xbb43464a2581f6 0x25c416682fa97bf 0x122c3124be1863e) (w 0x14cc08c8289098a 0x198414e86a107d6 0xa5c58182090536 0x189655886930532)) (q (w 0x19e0a780670869 0x145428b84db092d 0x53c16144978a62 0x13ea5f2c26117c7) (w 0x9325f3ca7b0862 0xa841414be9842e 0x4400a863e8543 0x18fe32a800b0caa)))) (q (q (q (w 0x54008800b0031 0x2c0ae4beb8f16 0x2c3574bed802a 0x2fbe3a580150022) (w 0x2fc63a681830de1 0x1abc21e82ed10c1 0xd0c2d088070306 0x127439b86a90b3e)) (q (w 0x5c00982cd001a 0x1b4e29286d3059e 0x19c2430c8350fd1 0x4a45c78bf3819e) (w 0x17ae21e85ea97eb 0x10f40f481cf129d 0x2bcc2cf81ad0306 0x2c57b8beb1176))) (q (q (w 0x89404282450022 0x6b456687e8844b 0x11dc0e781ec959b 0x1bac38b843d0306) (w 0xc041828acd0e3a 0x1b4595830187ae 0x2b36079800f048a 0x2b3403c8301166d)) (q (w 0x24007801501e6 0x8961c48001044a 0x72c007804515c5 0x5441128a7f01f2) (w 0xba417e81190822 0x2845c242258712 0x21b40958479126e 0x7ac2b9857912aa))))) (q (q (q (q (w 0x108c32243018232 0xa1438e870f0e1a 0x2cbc18081a3035a 0x44c5c3840d0002) (w 0xbf411289ad0802 0x149c08c838905d2 0x13ec1d38a6b0fc2 0x122c24e84a7097e)) (q (w 0xafc369852508a6 0xaf410389cd1132 0x134449e81e8844b 0x85c21e81830603) (w 0x1aac0d688bb0b3e 0x57448f8beb0502 0x4400589d315e6 0x2f2c30e8177002a))) (q (q (w 0x89426b845509c6 0xaf410389cd1132 0x1b4e0d68ac8844b 0x1184128839b09a9) (w 0x1ef4408860d127b 0x60c13785910b1e 0x10f44c489d3035a 0x5742cf891f17d6)) (q (w 0x5dc5e5828902b6 0xa741568af7042e 0x114c26049cd8552 0xaa400589d388a2) (w 0x42564c225055a 0x21f457989cd13a6 0x89415682a91176 0x274c00a4ac99592)))) (q (q (q (w 0x89415482ad1592 0x18342b0422596c6 0x1da2566c4d11593 0x2fca571c7490616) (w 0x60c5594b2f81be 0xa045088af7129e 0x273404a8989087a 0x21f40ad859f02ba)) (q (w 0x22ec31f817715e6 0x187400a800b17d6 0x122c24e84a90022 0x99412e825308a6) (w 0x130a254c22504c6 0x13c427684a9174e 0x255c1254225844a 0x85c21e8183129e))) (q (q (w 0x284048864c8497 0x1bac0d686fe8953 0x54005881a92af 0x7340fb481b8022) (w 0x19824c4c0070046 0x19a24e6c0d701be 0x24c3794a1181a2 0x2e3a559c4a90c86)) (q (w 0x206a5c2c1eb0fb2 0x2c2cf481b8ef6 0x2e1e3c38011002a 0x2312579c01515e5) (w 0x1c5c34480910306 0xc1423d4ba78c8a 0x60c17c4bf38916 0x2e160d68b8497ef))))))) (q (q (q (q (q (q (w 0x2fee3d18bf98d3e 0x10ca455c4291155 0x14c43184bfd8816 0x30060678a0c97ff) (w 0x23122b2c5650b09 0x8bc0b14c038232 0x1a4a602c44d031e 0x23ac2b14c039806)) (q (w 0x2b5e1b38ad691d7 0x1bfc603c1830f31 0xf1a604c1ed0fd2 0x2acc4d348299052) (w 0x51c09b49a78de6 0x30360a684389817 0x1d62607c7cd171d 0x2adc09a4c1186b6))) (q (q (w 0x304e6088762956f 0x133a4eec30513b9 0x250423c4c1586be 0x306618f8076982f) (w 0x14e260dc04f100d 0x305c5ff4c1d81b6 0x181c2974bff891a 0x210418f80888c0f)) (q (w 0x30865598126983f 0x1d5c04480df1379 0xc142ca4c238d1e 0x1d6246bc8d7184b) (w 0x201c442814506a2 0x1d14613c04f0092 0x145c23983c69853 0x30ae155887c88e7)))) (q (q (q (w 0xb0c155826110f9 0x30b60a48a7d0582 0x294a617c41d0c99 0x33c3378a5387ee) (w 0xece0a783b29863 0x30aa619c17903e9 0x30d616088ff16a2 0x53c5364c37829a)) (q (w 0x81426f8c399566 0x164c3ac876310da 0x308c13885330a62 0x30ee347875701be) (w 0x29f410081fd10f9 0x22643b14c2d985a 0x269c42b82530a62 0xa4c3378c2d1566))) (q (q (w 0x22406f8c3b0512 0x1bcc10b868f0eae 0x2636171898c9877 0xecc61ecab30245) (w 0x21044368c3f931a 0x30c413889bd0b26 0x8143b185311822 0x30ec10b87250eba)) (q (w 0x1c343b286f30d1e 0x19bc6168c2e9883 0x26f429780cf0f9a 0x85c08c87590a66) (w 0x49a617c6f30eca 0x9c42c9886d1872 0x30e461f88409873 0x30c4138859310da))))) (q (q (q (q (w 0x1c943ae8c41185e 0x1bcc3478c3b042e 0xafa617c70d0eca 0x30440a68c3984ba) (w 0x8040fe876310fa 0xa4c3378289040a 0x1d6429989c29877 0xaf40a682530232)) (q (w 0x30b45598c3b0582 0x30bc14482930cde 0x1bcc3b282170d1e 0xa9c6154c2d8e1a) (w 0x30be0a682be9857 0x4b613988190259 0x30ee06f8c310ead 0x25a44018c27026d))) (q (q (w 0x21140834c278192 0x24ac02a8c0b128a 0xd4c3a24845828e 0x201c0bc87ee987f) (w 0x2340538293113a 0x16ac09c866f0192 0x1540a18a7d1006 0x30a409b47ef8e8a)) (q (w 0x2bec19d882f1096 0x5e4046889c905f 0x1fbc02a894d0272 0x26f441787451006) (w 0x29f43378293184e 0x1fbe298870d0286 0x21f4401c25d1519 0x95c26c8496905f)))) (q (q (q (w 0x2341ec89c30a2a 0x3243118397086e 0x1ac439189bd0f6e 0xa4c0a382170a62) (w 0x153c5d644978cde 0x7c4584893b09b3 0x81427e872500aa 0x51c10081fd10fa)) (q (w 0x24ee3f084fa9097 0x9c5948927187d 0x4e44a280ad1536 0x20bc24b88451096) (w 0x1fbc3268c11028e 0x8040fe887d185a 0x1d9410b82050ec6 0x131224bc70d0de6))) (q (q (w 0x1d8c3a287ef9736 0x51c3ac8c1106a2 0x21160ec8b26905f 0xb0427e8c350562) (w 0x125c41788ff0586 0x27429c4497985a 0x7f411a887c905f 0x212e16082bf0402)) (q (w 0x2ca611b82351131 0x131a5cdc5210989 0x170c4cc4c279542 0x30a60118aa09333) (w 0xf32235c46b05d1 0xdfc2324c2d87c2 0x24e611b893886ff 0x222620c0c907a1)))))) (q (q (q (q (q (w 0x131a621c11907ea 0x85c4de4c4588ce 0x31264a88764988f 0x271a625c28f0aa1) (w 0x50c52249c784b6 0x7f4452887c948b 0x8944794c4d8402 0x125c3b388f38eb2)) (q (w 0x1bcc624870c989f 0x19bc06785e50512 0x313c5f28ab3186e 0xaa4156887d0d1e) (w 0x1c3424b8767189a 0x312640b89508bcb 0x224628c4ed12e5 0x2e041298765134e))) (q (q (w 0x1a3c06785e5057a 0x31346278c370cde 0x179638684970ece 0xb045a882ad10f9) (w 0x313c2f2814711fe 0x179624b8767189a 0x98c236c46d09f5 0xaa4156851f10fa)) (q (w 0x1d743928823076e 0x61c16387448a3f 0x24441b2836d1482 0x97427d87650ebe) (w 0x894358875b09c6 0x1d743928823076e 0xd9618283f50eae 0x2dd412989a70ec9)))) (q (q (q (w 0x20441e6836510fa 0x176c2af8561113e 0x2e043268ab31802 0x1d5c4b4851f17aa) (w 0x313c20583f50cde 0x1bcc386868f1886 0x17941ec84970ece 0x7f412e887c86cb)) (q (w 0x51c5ea82c1057e 0x17941b288f30a3e 0x2a421b2c4970ece 0x117214fc31f053e) (w 0xce417444498892 0x134224bc4c51192 0x17840b1843f09b6 0x5ec02f85410a7e))) (q (q (w 0x85c56e8be90302 0x150606c8c1c80bf 0x1542135c26b0251 0x6040bd85e58a82) (w 0x9bc14681ef0522 0x14bc2a6885f137e 0x17846028a3e851b 0x60402f87b50a7e)) (q (w 0x254406c885d0306 0x1834297854d0b0e 0x6b40d281ab0c5e 0x1a3c2998217051a) (w 0x9ac391875b0d62 0x85c3eb886d051a 0x4643ac85330eca 0x1bcc358875b0e46))))) (q (q (q (w 0x1c343b383650dae 0x25c417405f8d1e 0x6040bd821481b3 0x9d2135c1a50356) (w 0x85c3478c3b0732 0x2aca146c7650de6 0x283c5f442919702 0x19bc0a686f30522)) (q (w 0x204413882890526 0x4a42af8561102e 0x1d9410b87671876 0x1222148c68f0de6) (w 0xa4460f87b58a9e 0xa340d181ad0ec2 0xd9436b870d00be 0xa360c1825080bf))) (q (q (w 0x30ac148cc3910f9 0x20be61a8209040e 0x145c13781a50935 0x188c40b83af06ae) (w 0x1edc4d78c110c52 0x4643ad872308e2 0xebe3ac83eb0a66 0x193224dc1ad15e1)) (q (w 0x4fc0a1866f075e 0x1d64299849b0ec2 0x273c29743af8232 0x4d4046875f0306) (w 0x1d9410b80c9075e 0x26f408c87590a66 0x85c3ac85330232 0x3af8eca)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(2,14499438098204019736582),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(18,13893189767),(22,7600959369563341963399),(28,1878041729362509835),(33,65893947393870761792094364),(47,138550948642902),(50,127242468005662085500534803),(51,123709555146905),(59,120960977551507),(68,14631026783),(85,10604445847),(87,8707921672962785788108),(99,7969844721339317092505),(101,123615100178952994481725446),(108,117570471175457090184601610),(129,981886983952629915),(130,138549069316191),(140,1835103),(141,95668115595310),(146,28413003779752411055472662),(150,28411970635968100591419414),(172,29922832695026112912244742),(173,873790146729820294),(174,873792345753075846),(175,873796743799586950),(176,124804368777350),(177,14905419600110310195234),(178,873791246241448070),(179,873793445264703622),(180,873797843311214726),(187,107214464712872),(190,2089335797133173826439968242941962),(194,76473561110659443088392348),(196,11275657350),(197,986391134678106271),(200,108816532138533191588528198),(208,1950091627960090666),(217,2028384577127457100133599765872650),(227,8707921672960638042284),(228,1053944579064430763),(229,1053937981860438154),(230,1053944578930204810),(231,2973999),(234,1139544858761240749),(266,16616688732438838669006218255830958086),(271,102266997989522),(272,12483723443),(273,12081062034),(274,2072817),(293,284758853980834193189330411567),(309,2028404386284037923464322595741730),(326,11437445226701466755094),(328,846771299221241942),(335,8670987648569691291822),(336,1139513522210095258),(337,1139513522142945450),(355,247615514018881117781284241414),(362,1805998431794724930),(377,1468220762757849094),(378,12618090910408166268950),(380,576512432504389670),(381,113813011103938),(384,35063091961341453690814502),(387,247615514129579598823825883142),(390,9335151511563211866284),(393,12175256455500821782571),(394,12175328513094859710474),(395,12175328519691929477130),(401,129206508961931),(402,981897982156300426),(403,1053955576194228362),(404,1053962173263995018),(426,129207784562827),(434,12483682390),(439,12470512453668838203410),(441,14631469267),(442,119860996235410),(443,14228807826),(444,14631461010),(445,1058466323519676623),(447,1675407238955163700),(453,76473450479740094625972418),(456,12618090910408166268998),(457,284755831186615783449415794710),(458,131953543487662),(459,123705729695894),(460,21139677226),(462,1896113853172211750),(471,554645197013253405649152696367),(473,1026944423790395545),(486,104575551798932480008347677),(500,13825220662),(503,307039356319764441765379588124),(508,9335079443522806939842),(509,68916852301775236653883546),(514,8412728729037172129949),(516,8412728726288393060509),(518,1139543208419901470),(524,12618009843415447429145),(525,3187019),(526,1288082823433150489),(529,4243161012903637934105),(534,396364600662286361),(543,194620672491619),(544,194621209395299),(545,14630510679),(548,108816532138533191453835302),(562,1675407238955171892),(565,72846193301954303540723881),(566,1098997069824589993),(567,131957033337000),(569,517286689427102108695301729244003095109658),(585,8265136760399987286172),(587,72846193342493848220745904),(588,1080965077316993184),(589,38689574254271261716135983),(596,83566574952471),(598,1135039063399416012),(599,1080994218401956012),(600,9298244509318241878237),(601,1135039063399170220),(604,15034073142),(613,63145348290971402350547985950191345693),(620,1135039063264690346),(622,1675403390463148084),(623,1288079525166702614),(627,138554908508340),(634,15033311286),(636,1085497267132506288),(655,1139534415615467606),(663,28992077918),(667,1819525176280088672),(668,14351864145614343323654),(669,1053944579265749130),(670,1914070526381473803),(671,14942159955973048975366),(672,117570471193471488694116358),(673,15089887040847405711394),(674,16106922038),(675,16107061345),(676,14698438810),(677,19260629030),(678,3547451),(679,227),(680,14315123789751604543522),(681,14499591230488700059682),(682,1769969634775760962),(683,3186967),(684,3514649),(685,3416349),(686,3547421),(690,1400671163239317526),(691,4722789871266356781078),(692,3187043),(693,1026944423790395552),(694,4722888963654916227154),(695,3800281511003225972778),(696,222108463186019),(699,576517383460937775),(701,8412728729036769198237),(702,5903674258397220945966),(704,1058466323049865370),(707,3547447),(708,11548112178695171801122),(709,47282691366951),(710,8117553783566343815315),(714,113813010899103),(715,711649014735487006),(716,3285347),(717,247613398103490317664657686534),(718,1824012830304206914),(719,80273610948710),(720,80273610948722),(721,1080944184179867760),(722,1837523629186318402),(723,702641815480746012),(725,932333094467477639),(726,3481935),(727,3514703),(730,3383639),(732,2596433184796368979650289248952342),(734,3514711),(736,111834198576482082192375890),(737,2842911),(740,3514715),(742,1085496717980950733),(743,1139513522478481561),(746,316941969976585270539126980630),(747,3514721),(748,1288077325875011610),(749,3394610777814538117142),(750,68725987041368),(751,157236001693727),(753,3383655),(754,16616688732437931716369072554770653190),(755,3449191),(756,8633918497494601515146),(757,284758551638698843234070356047),(761,27808651550416138681237526),(763,2580783),(764,139104597278907),(766,14020088508102268911676),(768,104576031423286146071388186),(769,2332704912893443004169322554933270),(771,4722789854223926640666),(772,3121523),(773,68917073748282960992862402),(774,3449203),(781,11585118278274758623261),(782,1026919683100868776),(783,15100805213),(784,72846340947973834312057026),(786,1008910232930467870),(787,23287824478),(788,576514084926357592),(789,3383667),(790,4722929496601989464156),(791,28186771550),(792,28455207006),(793,38689869442725882091987023),(794,4722848418613416312911),(795,3468240117676453912601),(799,810742502202212376),(800,716158662817660982),(817,1950109220213071898),(818,16106774582),(833,70729097265498520043225259),(834,20268277807),(849,13825351734),(850,139100771729578),(852,80273610948662),(853,837749804301860922),(854,1053958323832209555),(855,927821796849270862),(857,1026942225639629000),(859,981864992377716826),(861,1058469622188753101),(862,15033032758),(863,120410416455874),(865,1950089428668399638),(867,10551947485560401289245),(869,1135006073687965820),(871,16107962422),(872,716150962343297070),(873,3947873480190435123238),(874,1058448728716075162),(876,114852675792881974466011165),(878,909835985910243382),(879,1058448728715903115),(880,53332287078425),(881,52896666536813259746492494),(884,5866744739803985289270),(971,842274846687830140),(982,2029367053930761338902),(983,2941231),(984,113813010866315),(985,783720354011013254),(986,15772237994),(987,27717009502),(988,16106963041),(989,131951999328286),(990,3481959),(991,38689869460746878073749542),(992,986403780672577695),(993,15839617219),(994,13893189703),(995,1634877041063854184),(996,131957099675745),(997,113813010735243),(998,3547423),(999,1058448728514674830),(1000,1360143716006092842),(1001,131956025860186),(1002,8855419025868775497821),(1003,28723642462),(1004,2482463),(1005,123709823377565),(1006,131953878376506),(1007,166033168457775),(1008,1026944424662892738),(1009,932341891634348191),(1010,8412710712440109154446),(1011,1288081176581857311),(1012,166033436925999),(1013,11142671176919859716126),(1014,1062978716488294539),(1015,8892262990917263548575),(1016,139104596893867),(1017,123705729663118),(1018,28186107942),(1019,139104396075240),(1020,7490080713748104462364),(1021,15101296793),(1022,139103322202265),(1023,2332704912893443004169322554957849),(1024,123708548317337),(1025,12148007069),(1026,932341340871843994),(1027,80273610948694),(1028,102816485294234),(1029,2535588437305806314868764947439645),(1030,132503500562592),(1031,22481854502),(1032,3449143),(1033,13087522911),(1034,2842939),(1035,3416379),(1036,2580767),(1037,1008905284121591904),(1038,9297996783847455588508),(1039,247613398103490327562007412770),(1040,1139536065151385753),(1041,9335079445721964413122),(1042,15906218144),(1043,139102986281120),(1044,232760536037143348928926007322),(1045,711631967002976286),(1046,16175169737),(1047,132501889851478),(1048,14564253830),(1049,139103322202272),(1050,3481903),(1051,28521652262),(1052,139100771664026),(1053,2842935),(1054,8264857495984155508782),(1055,120410617782426),(1056,13825720415),(1057,878304192523108507),(1058,6973702522562042765471),(1059,15369715807),(1060,9298167940976341516444),(1061,846775147981701206),(1062,14765744323),(1063,10588949044705714552854),(1064,1292563883072208918),(1065,16980418780),(1066,3449175),(1067,576512431430516758),(1068,123623216985055448724135946),(1069,1292563883072307222),(1071,3547439),(1072,233653402034223),(1073,23018725414),(1074,103365838479520),(1075,139099966382240),(1076,797233351916003358),(1077,3416445),(1078,3514655),(1079,932341340804694166),(1080,851277642123919406),(1081,932333094467485835),(1082,932347937941610635),(1083,96218677174414),(1084,123151745146919),(1085,932341891634380959),(1086,98967590600790),(1087,1747451636638908482),(1088,788217906391629963),(1089,16980418748),(1090,986376289995923603),(1091,1013412731167121555),(1092,8412728729038447247554),(1093,139100771729562),(1094,986391133402873998),(1095,93698650796001910482845718),(1096,842260551895662682),(1097,788217356300238987),(1098,842269348257251467),(1099,15101296799),(1100,132503769120943),(1101,18136064262251954405949466),(1102,18136064257745605194104854),(1103,3416411),(1104,2842967),(1105,170976138706966),(1106,16980345013),(1107,238046348001302),(1108,1135004421198839854),(1109,355825057190371354),(1110,990912328639144093),(1111,3468379729814993911839),(1112,20871241766),(1113,132503769030816),(1114,1135039057694302232),(1115,70730204160226477888061574),(1116,15369224287),(1117,98967590600758),(1118,7505387898412236316570225952514146),(1119,8633787858466026315806),(1120,1053929181136314398),(1121,8634085096041432768608),(1122,423364206046470166),(1123,70375052664854),(1125,1135030266030686301),(1126,34758831188952051322503190),(1127,3383659),(1128,132506721919137),(1129,67706782567808519551508531),(1130,1032508187134746197703323435050),(1131,856717075553724774155067023386),(1132,3039547),(1133,31132053730108164335329322),(1134,13355960682153647882282),(1135,16174678125),(1136,132503567728809),(1137,716158662750707862),(1138,309517654766519300482801418300),(1139,1695939),(1140,119852807610407),(1141,19260629034),(1142,932356186829086879),(1143,129207784546474),(1144,932333094467453063),(1146,1135037413930401964),(1147,113809588076679),(1148,102816753819802),(1149,2066283061725920313382),(1150,34760565381055563587575855),(1151,12148146336),(1152,4317051569790144495668),(1153,2170465435547780508135207559380998),(1154,3416435),(1155,16107815009),(1156,1360145915297783846),(1157,131956025802831),(1158,8412728729038447386818),(1159,113810661818503),(1161,8633913992245169733770),(1162,16175136943),(1163,9298244482926741102748),(1164,990912328639144095),(1165,4243016879570935955482),(1166,87421510336535),(1167,1139543212648317098),(1168,129207784136843),(1169,13208332681418425950255),(1170,76472601564659003238572083),(1171,1058466322848465038),(1172,129207314800782),(1173,14631419999),(1174,131956428505167),(1175,76473265962754263198695580),(1176,139102985822269),(1177,1139543212648267957),(1178,16107962574),(1179,7181459542),(1180,139102986346675),(1181,73753035312687004679422136),(1182,61484056675248051194533220460253298726),(1183,990912328639144083),(1184,3481963),(1185,1418692713071067178),(1186,1013397887760097422),(1187,842269349196808334),(1188,96218677321870),(1189,247615514129579597171806781446),(1190,8633913992245169840270),(1191,13355929156955920621615),(1192,11585073225236054728730),(1193,13355929156954310008879),(1194,3416427),(1195,1053944571010342955),(1196,15369617503),(1197,139104597409979),(1198,102815948423322),(1199,12349448352),(1200,481918149437284378),(1201,1080992015553249452),(1202,68917073748282960254664799),(1203,131955221282874),(1205,3800277004654618165270),(1206,1139544862318485692),(1207,2332704912893443004169322554933273),(1208,129207314800838),(1209,1139544861244612796),(1210,1288077324264357913),(1211,1053962173465329862),(1212,4722789871818260496410),(1213,1135039612953886924),(1214,563003285842837578),(1215,9335137988668561154249),(1216,9335151511563212128460),(1217,1292566082363932698),(1218,26296350451642499535708185),(1219,8634067138824843673804),(1220,70729023428980979902242951),(1221,986391685037965471),(1222,123709756661965),(1223,132506990739625),(1224,13356005721448725102666),(1225,34760011924705551143452694),(1226,103366442328217),(1227,102816082509963),(1228,86744375574962615928217629),(1229,134702725243050),(1230,10551960980964509982742),(1231,104576695564619044209549341),(1232,131956428636239),(1233,1139539913509396685),(1234,1139536065151385760),(1236,28413003779752412666126362),(1237,1058449279075868826),(1238,139100570247325),(1239,27918336094),(1240,4722929486155689426973),(1241,103367400792108542938767439),(1242,386263588607490294865870446617),(1243,131956429406320),(1244,102816686514329),(1245,932332544376094859),(1246,4722789854223926706202),(1247,4722789853673566847002),(1248,87421510426774),(1249,4722789852024635015190),(1250,1053937981860438159),(1251,123707676074137),(1252,12617908281),(1253,15101264025),(1254,711654509138894875),(1256,986375739837407374),(1257,1974501),(1258,96218677100678),(1259,8707709930654252056605),(1260,70729023428980979902234762),(1261,8670996651920655450306),(1262,12766061180315008196639),(1263,15101264031),(1264,1085497268340605101),(1265,8080583734224185606283),(1266,11437373169657520209951),(1267,9335137998014477091017),(1268,1058466322848481474),(1269,129758144512075),(1270,11811659833),(1271,15100805209),(1272,15101239456),(1273,102816283861146),(1274,102816283877533),(1275,132506990280809),(1276,72846451646456524242100418),(1277,981886983818403975),(1278,10551947485558790660121),(1279,113812742463647),(1280,542281213413427157804422217866),(1281,932341341341606023),(1282,139104060407995),(1283,1139531665762771132),(1284,842260551895662646),(1285,11812470845),(1286,10551960978765486702617),(1287,12617777209),(1288,6862891406993494630427),(1289,8670987648019868237962),(1290,113813078212747),(1291,8634058125027982270664),(1292,132506923172013),(1293,7637740269919704039559),(1294,1139544860908806301),(1295,9298240006267967611082),(1296,76171182131347190535807180),(1297,1080994218401956011),(1298,66195846802871445708161179),(1299,9335133468024087371936),(1300,1878064824006230098),(1301,9298240006267967594703),(1302,132503701921952),(1303,113811198918815),(1304,63140926257732239568896316735249547330),(1305,1085496718383251629),(1306,12765709898993713274909),(1307,7490215850328657715346),(1308,103366642786331),(1309,3039579),(1310,1062978719844114637),(1312,1080992017566744744),(1313,106390195055573523063570461),(1314,96768365944985),(1315,12685041810),(1316,842271548018737298),(1317,102815746965650),(1318,1139543212648243401),(1319,120960977633482),(1320,129207717552333),(1321,15101288605),(1322,130306826453197),(1323,70729097265498520244568235),(1324,1135039063264878779),(1325,129205167038618),(1326,1666447868389384242),(1327,120960977158219),(1328,70730278001249820706291850),(1329,103366241026201),(1330,132506722083019),(1331,12618090908207934595091),(1332,12322888963682485264458),(1333,1026940025743884441),(1334,11812470937),(1335,139103322202328),(1336,132506923630797),(1337,139104060407965),(1338,139102986395829),(1339,103366643843242),(1340,76171219020332837369381058),(1341,16443482301),(1342,12147990681),(1343,986391685037899935),(1344,102816686669997),(1345,13892149319),(1346,8855274911783164182555),(1347,10551947485560669921311),(1348,14564319434),(1349,1135039612953886923),(1350,101167217762461),(1351,71032804572534009650282690),(1352,8670987639222433071242),(1353,103365905473693),(1354,139102986313901),(1355,1139544861915447469),(1356,120960977592525),(1357,109411608748178),(1358,7261726632733512537841696343122018),(1359,16617114724943864732376984603192418327),(1360,15637733510),(1361,103916399558710),(1362,103366643761299),(1363,29058523178),(1364,23018725418),(1365,157236269932573),(1366,16175169711),(1367,96218677100583),(1368,131956429013022),(1369,10200801303),(1370,16443138194),(1371,7158183480144327598234),(1372,8264929562377440862304),(1373,873796744135131270),(1374,123159127662688),(1375,131956429406304),(1376,1053963822531436699),(1377,7158124910807975280774),(1378,113812541137055),(1379,8634085135073625366571),(1380,3039519),(1381,270248416591077418),(1382,1292596872448065586),(1383,9298167934925336166493),(1384,1612398074918617126),(1385,1058470171944542378),(1386,13651113095330943262802),(1387,111829918476942290041921591),(1388,767614105156092543089858887702),(1389,1878064824006098994),(1390,11437499272096421175334),(1391,132503702012077),(1392,76171182131347188388020378),(1393,8265123242997524987979),(1394,10201784459),(1395,14832787602),(1396,15100805273),(1397,33853612730416107753144386),(1398,10805829727),(1399,1085496717980573866),(1401,1026919682631073906),(1402,1026919682966675591),(1403,837768498281513018),(1404,8412526042313250930856),(1405,788217906391621767),(1406,113262180704314),(1407,7158183480145401471146),(1408,113260301787166),(1409,810742502202261534),(1410,131955221053470),(1411,842260551761551502),(1412,7158151948349799022735),(1413,132502963724459),(1414,986399381686542483),(1415,1139534415481356435),(1416,16108003425),(1417,138552290541665),(1418,13825359969),(1419,1139539913509036205),(1420,788217356300238983),(1421,131951865110556),(1422,1135026963334570077),(1423,8264857502583775559738),(1424,1080944184179867727),(1425,1080983771161567322),(1426,113261577363510),(1427,833262699832230047),(1428,132503299317935),(1429,8634062630277010899082),(1430,15034073202),(1431,981870484633411611),(1432,132503232192566),(1433,125356742115463),(1434,846779546699251858),(1435,510089935692546074918104678534),(1436,102816686710944),(1437,139100637470891),(1438,63229100056630),(1439,113259899002904),(1440,56524071243514544655679518),(1441,68915671597550781978534031),(1442,71032730812578761746538634),(1443,752189109372567687),(1444,1058470170803527855),(1445,131957099675727),(1446,9298172442926029996188),(1447,846772948690010255),(1448,11812544672),(1449,8633787863964255625246),(1450,15385147569556775780426),(1451,96768768532615),(1452,139100771778736),(1453,132503836164269),(1454,15637905584),(1455,123159128031262),(1456,16175136937),(1457,1974441),(1458,139100771713193),(1459,16174678185),(1460,132506721837225),(1461,9298212923638247186507),(1462,134155989614761),(1463,927825092632322126),(1464,8634085116382599127127),(1465,1008889887065841751),(1466,139100570378413),(1467,6936804530264099004446),(1468,96768768655499),(1469,101716369588254),(1470,9002983986656588406926),(1471,8634058125027780444298),(1472,15101034649),(1473,128655276998762),(1474,481935191867514911),(1475,98967590600806),(1476,716156463526002742),(1477,13356040359),(1478,157235464626202),(1479,157236270161951),(1480,120406858768467),(1481,13208386729564038815782),(1482,15637995687),(1483,113260167438364),(1484,8744810635517526139046),(1485,1139543211708489904),(1486,13208337187767973437478),(1487,16175112368),(1488,1135020364117237831),(1489,113810930253963),(1490,114852565058373786857340957),(1491,56220880467806373141733423),(1492,7637740263321761865758),(1493,113811198763143),(1494,9298240006267967209642),(1495,4624869764775942602002249773301894),(1496,1026919682966675598),(1497,1026919682966675558),(1498,12618581872587074895894),(1499,13355924648408021327914),(1500,129207314800775),(1501,139104395591853),(1502,8412566580757278351528),(1503,846779546229465235),(1504,139104396075184),(1505,13651113095330339184727),(1506,13825359985),(1507,16107815026),(1508,1062978719843836079),(1509,124806650757288),(1510,103366643826731),(1511,102816686661805),(1512,981870489063276637),(1513,1026944424864219330),(1514,12617900201),(1515,932356185419800747),(1516,547230857286301562250231775387),(1517,9298240006267967250602),(1518,120410617364555),(1519,7600770183740147687454),(1520,129207314800840),(1521,123707407597721),(1522,123706870669465),(1523,8560302681626110263457),(1524,11437499272096421175318),(1525,1053941280395296874),(1526,68915929865476964667949194),(1527,927840490828922958),(1528,113254932537383),(1529,1630433370859986986),(1530,10552519480648845975583),(1531,4722830405312002252842),(1532,5829684596479718023215),(1533,8633787857915464867887),(1534,139103322177693),(1535,4612194984015730294826),(1536,86441664356074460052430873),(1537,8264852966542716223510),(1539,1053900590612340775),(1540,166041959751727),(1541,123705729695886),(1542,15101264029),(1543,238050374803487),(1544,15033311318),(1545,16107962454),(1546,1666447868389384290),(1547,1914089222441812010),(1548,1058466873409659027),(1549,6457076578413041500246),(1552,1288113062620160026),(1553,65892286916632617570230322),(1554,113811198828619),(1555,132502963675270),(1556,15637733519),(1558,104575662488404121520398365),(1559,123707676098717),(1560,8302021168770652037147),(1561,96768768688167),(1564,12617949344),(1565,1013357199118032923),(1566,157240363573274),(1567,13825351766),(1568,120960977616923),(1570,16174882992),(1571,38689869402176441069002778),(1572,15385102504420222361626),(1573,960671695881713977011655163933),(1576,1139534415481241785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19bc09f882f1825 0x1bcc38683af0526 0x17c3b383650dae 0x10dc1f9856a875f) (w 0x15ee2bd8436905f 0xe5a42ec2930cde 0x254412880c9011a 0x15cc2ba88171022)) (q (w 0x1d9410b81830fbe 0x8402d48c98de6 0x1c3446486d691e7 0x1d7c1b2805f075e) (w 0x17c1d7814710ba 0x1c34392875d0ece 0x13441bf84d480bf 0x15a430c843f06ff))) (q (q (w 0x1bca1d7c5510a86 0x8943b185350aee 0x21761fc85268ad3 0x1b5c08c85690ebd) (w 0x15a63ac805f06ca 0x125a464cab30d1d 0x2acc12644978712 0x25442c788211022)) (q (w 0x1c943ae8c231862 0x2fa2488c68f0de6 0xa245c08ab31146 0x30ec37982171222) (w 0x21b461e48a38d1e 0x1d744a885931042 0x1a3c61d86f30e4a 0x9440c183ae9223)))) (q (q (q (w 0x241440881ad034a 0x48c2af85611236 0x19345598257042e 0x2444144822d1702) (w 0x13f4358875b1146 0x228e3478c3b0de6 0x53c5c0851f0875 0x164c4368c210776)) (q (w 0x1a3c61d86f312a2 0xeba21dc8a30a5a 0xa3c48288350fd2 0x49c337855f0ac6) (w 0xafc358875b029a 0x94c11682570306 0x2acc2b28be904a2 0x10ec1448b810c9a))) (q (q (w 0x1a3c61d88a30a5a 0x10ee379821709fa 0x269228fc4f70869 0x1d9421d8565828e) (w 0x1b5c38687250eba 0x17e2b4805f06ca 0x13521b2c1ad04dd 0x2de44ec443b887a)) (q (w 0x26bc4aa847c8ad3 0xc2c4a946b1887a 0x24464f388229147 0x134a48dc86d0bbd) (w 0xd6c3d4495386ce 0x4ac3ec81ee92d3 0x269e02981f88fb3 0x273e45d84690e01))))) (q (q (q (q (w 0x276616282c90749 0x17624f3c3a70185 0x252242dc0a110b6 0xf7c28a4a3f809a) (w 0x3016176892295e3 0x2262609c05303f5 0x1f345554c1d977a 0x2e5c1f58b12983f)) (q (w 0x2e5e14b81769627 0x18ea610c5310f01 0x2bba611cab3012a 0x445f641bd837a) (w 0x24144a94aef82ee 0x54008810092a7 0x12041678a8e97db 0x30ae4368aaa951f))) (q (q (w 0x30c60c182ed0f7d 0x2bca341c6830501 0x177c34e4af38f26 0x19ec0688772986b) (w 0x2bbc5f68286986f 0x16961d485a497db 0x30ee3ab80a10de9 0x30f600380090201)) (q (w 0x18725f6c61d17d9 0x37c3754c438476 0xc5601a8314989b 0x1dfa627c8eb0251) (w 0x60c5ce4ae395c6 0x4c00b859e973b 0x2c00a85a698a7 0x542d14c558022)))) (q (q (q (w 0x135262bc0110016 0x207a62cc21706ce 0x1ad63b586b50e4e 0x1c9e3d283df0ee1) (w 0x14fe07080e30a7d 0x2a3e17484a3151d 0x94212cc58904b1 0xf522c4c281041a)) (q (w 0xd8c2cd4c5b86be 0x31764a583a08b37 0x317e26a88d904e9 0xafa630c1e30985) (w 0x75c5774c638286 0x2e4a633c19d18cb 0x307c2e54b938306 0x1e9411287a0983f))) (q (q (w 0x1c643f3869a98d3 0xab41548bca8fcf 0x5c4154830c9797 0x14d429987a898d7) (w 0x1c6c0d687a098db 0x298e1548a6298df 0x71a624cc490abd 0x10f462f4c7188a6)) (q (w 0x1f9e3f3877098e7 0x54008800b0d6d 0x315e3c78c5698eb 0x1e6a5ddc2071775) (w 0x1db463a4c7785da 0x31e657786a498eb 0x1d9a63dc0931339 0x19fa63ec65f075a)))))) (q (q (q (q (q (w 0xeb432b4c7f9556 0x320e24e81c69903 0x321638f81ad0f49 0x2a5a0eac1d50619) (w 0x7841054a97855a 0x3226068870e990f 0x19c250cc2071431 0x1faa645c99d09be)) (q (w 0x57424447eb90be 0x315633a8c54991b 0xf5a647c2970579 0x293a424c3d31092) (w 0xc76171831d143e 0x1d8a50fc02f1205 0x1dca648c65b075a 0x2dc43b04c938bfa))) (q (q (w 0x21ce073887296e3 0x325632283ad0e19 0x325e31c83ad0cdd 0x31861038c610581) (w 0x2b02459c2ab1165 0x1545d44ac18666 0x2ece3c38bb29753 0x1afa616c4171859)) (q (w 0x1c45df46bf85b2 0x29a62128a68977f 0x6ca033c26100cd 0x109c45741b382aa) (w 0x9ae0ab826a915f 0xfea4d4c4271351 0x55c10a43fb8a92 0x85621488c682af)))) (q (q (q (w 0x30c220bc4170b71 0x2f641424425884a 0x16e620f8c5c8853 0x251254ec9291539) (w 0x14cc5784945828e 0x1086210860095e3 0x125a1c9c41f0725 0x173418e441f973e)) (q (w 0xe1c1718a60863b 0x2bba1c3cb2b06ee 0x187463c449783ba 0x29860eb81ca8c03) (w 0x10b25ecc48d0efd 0x30c6350865f1742 0x1a624f9c0ef13e5 0x83413f4bdf97be))) (q (q (w 0xec02d4c5d8192 0x1a8463f877698f3 0x1dd4555867c9933 0xa5c5794c9b8d3e) (w 0x182c21b4c9d8532 0x1dba1dcc0670772 0x182e1d182f505da 0x31e63f98c79072d)) (q (w 0x1e8a421c8430a91 0x20cc63a4c9f8fd2 0x1672651c0d71943 0x27643914ca586b2) (w 0x27660f18bac8e47 0x329e33b80d70edd 0x24d2654c5470f05 0x296457f4cab868a))))) (q (q (q (q (w 0x33c4ba4a598382 0x30c66188766995b 0x32be1038b5b0581 0x195c33b8c7b0d31) (w 0x219263dc75f0e2e 0xdc0d948658556 0x30be1538c2e8367 0x51c34e8a851719)) (q (w 0xaac0fe82bc9963 0xa4c06782709967 0x2c8659086ae996b 0x4c16780570691) (w 0x10da65bc00d059a 0x68c1374cb98816 0xb0a65ec2891977 0x2cbc3484cbf8402))) (q (q (w 0x5346584cc1939a 0x3b607683fa9963 0x169a561cac51585 0x17522d3c0f101d2) (w 0xf5c1e9835f07b2 0x330e17687528bab 0x10ea3d8c0450f61 0x330c3ce443b86ce)) (q (w 0xc9a661c2f50746 0x3232449c89310de 0xdac2cd4c8d909a 0x1a6c21387608b37) (w 0xc7c2a78a90998b 0x32e2664c007198f 0x5cc6384cb9829a 0x1545614c71889e)))) (q (q (q (w 0x201c21385969587 0x1d7c21386989997 0x1d8c213869c999b 0x3c07e89e2999f) (w 0x14443048ad481fb 0xcd452746098a5a 0xfd444b49e385c6 0x12e025832295ab)) (q (w 0xc8e38684270d11 0x2fa2386c8d912a1 0x48a46cc08d04a6 0x109c37941238a96) (w 0x109c34f454b8d0e 0x22e442687e099a3 0x10cc08c8841131a 0xc8407e498d8232))) (q (q (w 0x3346668876499a7 0x22266ac46f09f5 0x308c464498d931a 0x19bc21386609193) (w 0x109e4c6811907ee 0xd5424481f100ad 0x335e18f8929004a 0xba41fa8a79188a)) (q (w 0x26341f9854f07e2 0x46445c88411026 0x91c568834299b3 0x18ac4c884d1060a) (w 0x144431185e3119e 0x91e246843d0a5a 0xd0c18287c71321 0x135c27d846305fe))))))) (q (q (q (q (q (q (w 0x10f42968253048e 0x3ec6654247891a 0x2644182802507ae 0x188c1af8cd3119e) (w 0x202c28886090646 0x109c2a583d90a5a 0x12346668cd1087a 0x153c4208a2b198a)) (q (w 0xfd40828cd9199e 0x332a288c98d0232 0xc8c1448cd3161a 0xf6429686d90bfa) (w 0x28ac662848d084e 0x3364667854f1082 0x263408c83f5020a 0xae40fa811a8c13))) (q (q (w 0x11e40bc81830346 0x188c2f188cf08c2 0x3314246843d0872 0x3364667854f1456) (w 0xfd40828cd1199a 0x13ec17588410a96 0x1f841f882e905fe 0x4644c683f31026)) (q (w 0x46e28884d71172 0x17fc10688c90d85 0xf2c4c88283029e 0x18241918289060a) (w 0xbdc08d86d90bfa 0x123421e84390a5a 0x153c5158cc5048e 0x1f846668cd9199e)))) (q (q (q (w 0xfcc174842719a2 0x41440988b907e2 0x21042a5811907ea 0x93208dc98d07b2) (w 0xa0c0a7820d1192 0xa2414985870646 0xf2c4c888e50bfe 0x91c08d8343060a)) (q (w 0x28ac662843d091a 0x10e46668cd9199e 0xf6466887e10a9e 0x21041fa81050a96) (w 0xfc41f988b905d2 0x109c4098119131a 0x46e1038aee820b 0x222123c0430911))) (q (q (w 0x4165768089820a 0x22409b8ac10689 0xc8e003832885ef 0x207a213cae50275) (w 0x1e6a288c4910456 0x274c53c452d86a6 0x7340b58b8a8a97 0x1acc17d45e39226)) (q (w 0x110c49588470e4a 0x41421c8437076e 0x25644b244438232 0x41421c83b7086e) (w 0x5bc24c46098232 0xbdc2a5888900aa 0xfcc30484f311ce 0x27c4044844307ea))))) (q (q (q (q (w 0x41421c83b7086e 0x2f8430440898232 0x10e41db80890886 0x168a044c119020a) (w 0x2752082c0f101ea 0x2b43f94119837e 0x2b1454842f7928a 0x182624e80ae8887)) (q (w 0x172a315cc930ee1 0x22446346638cc6 0x22406f83c48d87 0x202e26f85c30f8f) (w 0x20a2313c0890c4d 0x204e04480d70526 0x2d4226ec61509b9 0x2245fb46158412))) (q (q (w 0x11a42508b029083 0x87a423c4c7098a 0x2243db48b980e2 0x231e5a9869c8f6f) (w 0x1e02467c14d0af5 0x8045a848e597b2 0x228e24688a29257 0x32fa314c0890c51)) (q (w 0xc2c4c8495984c2 0x2636299862892cb 0x21460448851024d 0x9d2249c2dd0925) (w 0xe5415e49f19032 0x2b464e6827094f3 0x31fa217c089085d 0x19fc3d286a11332)))) (q (q (q (w 0x307c51a49998eaa 0x19b451a868c95db 0x19e451a869a961b 0x2241e18b0d0616) (w 0x1d24299875496a7 0x1a6c4b2869c9717 0x23943c24bd98d42 0x2f860df815c91cb)) (q (w 0x2fde3cd81830e01 0x307e6368c210f09 0x25e2610c7df0f35 0x82408d49798112) (w 0x31fe24e8aac8237 0x4aa093c089024d 0x2241cf412b8112 0x4a60448128873f))) (q (q (w 0xf121e3c089078d 0x2241e143c58112 0xe8e04483a28787 0xe821d2c0890749) (w 0x2241e443a18112 0xcfe044833e8793 0x2672462c0891189 0x2244e1499d8112)) (q (w 0x14be044852e9387 0x26ba317c0890c5d 0x2243eb49af8112 0x18c604486308faf) (w 0x215a4dfc089137d 0x22426548578112 0x604480008997 0x1efa1e6c0890799)))))) (q (q (q (q (q (w 0x2242b647bf8112 0x28360448a0c8adb 0x2fd2316c0890c59 0x2245d34bf58112) (w 0x26f604489bc974f 0x3002414c0891051 0x2245ff4c018112 0x11ce044847297ff)) (q (w 0x4b224dc0890935 0x224358412d8112 0xbe604482f88d63 0x181a2bbc0890aed) (w 0x22431b46078112 0x311e0448c468c6f 0x313a3f3c0890fcd 0x2243ec4c4f8112))) (q (q (w 0x182e044860a8fb3 0x31ea645c0891915 0x2245214c7b8112 0x26c604489b09487) (w 0x330a391c0890e45 0x2240924c938112 0x159e0448566824b 0x1f5a044c0890ba9)) (q (w 0x8943d545d59856 0x14d429987a71857 0x330e0c188c4997f 0x53c34f88c90dce) (w 0x311421c89df040a 0x33163ce8703076e 0x34436385c3078d 0x19f44ef87750d3e)))) (q (q (q (w 0xf6420286b31112 0x332e182873f0f26 0x29963f084ef14c9 0xbec5328ccb0865) (w 0x1e4c3b28703198a 0x229c2e54a658e7e 0x4960498124914f 0xc1a662c2ed0f39)) (q (w 0x1d4c3628791005e 0xc1e42a8093074a 0xc5c233847112f5 0xf3c001888907e6) (w 0x106c183877506de 0xd3416a887f0b66 0xcfc1d2830506be 0x1cfc3c983ab198a))) (q (q (w 0x29943a9873d0f22 0x1a7c0a7865d0126 0xe42a8225028e 0x16b40018cc50859) (w 0x24c09585610ac6 0x29943a9814f0cba 0xe3b281470d3e 0x1f8419c84ef0981)) (q (w 0x1cfc3c98439086e 0x35c4b040038006 0xc1e2de83a285ab 0xc5e55988c90d0d) (w 0x204a1b7cba70dd5 0x218c1d1442d87ca 0xd922d9c0950306 0x27822fbc7e90bee))))) (q (q (q (q (w 0x35c41448138942 0x218e17683a49053 0x232633b82930e2d 0x20d428c81eb179a) (w 0x4ac2af856310d6 0x5f24f0c79f0d32 0x7ac53481d3006e 0x1bb437c851914ce)) (q (w 0x215441a85ad0e0a 0x15842b1818310d6 0xbb409588c50abe 0xe942668c04806f) (w 0x204442a85e704a2 0x1a1c0c181ed0aea 0x1a3201bc2ed006e 0x1a3a28ccbf1118a))) (q (q (w 0x146401b86f31986 0x8ec2458cd713c2 0x139c26084b1044e 0x135c21983d907e2) (w 0x153c112800309f6 0x226400082bd029a 0x2e0415f8147062e 0x314c66186a8806f)) (q (w 0x3400980170d16 0xdc23384331112 0x22640a38001062e 0x2e5a01bcb81057e) (w 0x11a4262884303c6 0x5340a38be71112 0xdc21982b7188a 0xa5c54840378872)))) (q (q (q (w 0x1acc0bb80130962 0x185463082051112 0x89416182bf086e 0x278c3f044b1876e) (w 0x12c421884c1109a 0xde2a7803709de 0x2342258c0230311 0x13cc21c803709e2)) (q (w 0x16ca01bc9d3006e 0x1640fc484385da 0x19da468c18916f2 0x278638b8699130a) (w 0x2c2c4c48b331839 0x2e7c0c4802303ee 0x97460e4a6596ce 0x7d45858af9039a))) (q (q (w 0x2e7c5b38a6516f2 0x27864f0865694cb 0xf32096cb2f0259 0xd9c1398a67902a) (w 0x4b43488661139a 0x157c44f83c4825b 0x1bac363836701a2 0x4b438786890cd2)) (q (w 0x17c18b843307b2 0x4b60d1800309de 0x1314473847f05f5 0x4b44fc84fa94d3) (w 0x90c53488d1001a 0x5340a789170562 0x22641618289028e 0x7045cf8c45044a)))))))) (q (q (q (q (q (q (q (w 0x2be2096c03714ca 0x309a534c26304ba 0x2cce0fa81f70046 0x4b65cf8a69025a) (w 0x2e5e0fa8c2903ed 0x4b425081b90986 0xd9c586412d94ca 0x1d163a287550e8e)) (q (w 0x1dbc3ab8b9d0de9 0x19bc4cf876094cb 0x26664cc8b5306ce 0xf9414986630799) (w 0x1a843448367139a 0x267e11286910cc2 0x157c40b89510de9 0x1ddc3278cad0526))) (q (q (w 0x267c59782250ce2 0x51c0a6814f0006 0x137c5084b0d806e 0x28d433b4a11824e) (w 0xd9c3a28ba105da 0xf6418283c28e8b 0xbac3a284330686 0x215417a83a5074e)) (q (w 0x28442af8561113e 0xdc4cf822506ce 0x1d160a3814d0006 0x267e01b8b0d0e1d) (w 0x51c4cf83170e89 0x4aa3a2c05f029e 0x29924cfc58510da 0x158444f85e71332)))) (q (q (q (w 0xe4a4ccc12b0abe 0xe4e34886991182 0x28d63798cc30ebd 0xbd44744a658d1e) (w 0x4ac462856110aa 0x2fb21c9ca650726 0xadc14b8b9f16ce 0x51c3a28037029a)) (q (w 0xd9c18585f2961b 0x26643488bdf0d36 0x13ec231843307b2 0x122428c8393074e) (w 0x8ec080803b068a 0x2a941428043041a 0x8940a6828114ee 0x51c0018317006e))) (q (q (w 0x1eb2021c745029e 0xf940c183c51472 0x1984343869906ce 0x21b40958c990d22) (w 0x7ac2b98579113e 0x53458680430346 0xc18b8037044a 0x1d1456f814f028e)) (q (w 0x51c18b8a650a9e 0x130a021c001029e 0x13c453b8b9f092e 0x97415c82b50727) (w 0x10e3a2804304c6 0x10e02182050259 0x4b662b85310d95 0x7d2278c26304ba))))) (q (q (q (q (w 0x2bb2258c1f70962 0x19ec34e876306ce 0x170228cc5310ee6 0x10f42af83a7120a) (w 0x1e941b38aab0846 0x197c35087670f3e 0x153c5d687770cfe 0x7d427884b10332)) (q (w 0x97453b44238a32 0x17ce5ac829d0b83 0x2134512858d1495 0xaf4258819917ce) (w 0x5340a384f10846 0x17cc0fa8043029e 0x5c414c8a768847 0x1442211c4230b1b))) (q (q (w 0x133c26a83e30706 0x241421e83c508f2 0x157c3cf889f12aa 0xd9c06889fd031a) (w 0x1d9c3d487a50d96 0x1ddc33f865f0d42 0xa5c36487410f2a 0x29a21f1c4f1057a)) (q (w 0x14465ac829d1106 0x207a1f1c51907c5 0x123c248822b0702 0x11e426784d50742) (w 0x15844aa890510aa 0x11f2115c43d0abe 0x8ac4aa835f17ba 0x63421e812b0abe)))) (q (q (q (w 0x1ea43d286cb0f3e 0x1d043ca86a10ece 0x30541eb422b8d92 0x11f423c830509fe) (w 0x4aa1c0c955120a 0x10f41c0848f8abe 0x14c434e87a10f36 0xa5c13d83e30456)) (q (w 0x6d428884f1057a 0x53421181a30382 0x53c0a383170086 0x17cc0da85108457) (w 0x1e9c29887ab0703 0x21f2115c0430456 0x2d942f9825d036a 0x1e9a1f1c76716b2))) (q (q (w 0x157a211c5310a32 0x25d41b3843d1452 0x1d9c3bb879f0f4a 0x138c3d5865f0d42) (w 0x404034824509ae 0xa0406481c1037e 0x11641d241018506 0x204442a84d504a2)) (q (w 0x27f42af8561120a 0x1c143bb879f06ce 0x19fc32f86a10ece 0x91a0dfc3170f56) (w 0x138c5f642478382 0x40222cc883061a 0x116436581bf041a 0x185a080c54f048e)))))) (q (q (q (q (q (w 0x13541bf8363194a 0x3244ba855f120a 0x123a0dfc7950e82 0xa140d1845991aa) (w 0x89c3d5820d037e 0xbac1a48ba0837f 0x11e418284b708b6 0x15844aa85e708fa)) (q (w 0x68c0f889750abe 0x6fc14182810192 0x6fe3cf87ab087a 0x6fc3d281c117b5) (w 0x22a432f86a10ece 0x51c18b81e70d96 0x8040fe82b7029e 0x138c5778a76837f))) (q (q (w 0x4040df888312e6 0x10c0a7814d028e 0x8040fe82b70572 0x442080c54f0456) (w 0x241426885030a02 0x25d421e855f0ab6 0x2f6c10680c90f42 0x14c427e8281050a)) (q (w 0x83413e8458837f 0x141c08843498346 0x156c4aa84790a0a 0xa0c06489750abe) (w 0x7043d0843d0692 0x1d8c3cd81bf0346 0x1e9c33d869d0cb6 0x153c08085310846)))) (q (q (q (w 0x51c18b8043029a 0x40611582b7029e 0x1e9a0dfc1b503c9 0xd6c3c1422b86a6) (w 0x108e06781288693 0x168222cc8eb0255 0x2bca247c0a9014e 0x7b2248c26104b6)) (q (w 0x3d436f44b784d6 0x140605088c4899f 0x25c2282c1ad137d 0x2eac0af450785fa) (w 0x1cc595451180e2 0x227c1e1451981f6 0x23bc5e945f38b6e 0xdcc045807a8d93))) (q (q (w 0x120c2508ae08117 0x12861b3897886e7 0x216a36fc1eb0001 0xf223a2c217019e) (w 0x1c3456b481f86ce 0xf240d8894a8e1b 0x170e2e183c8909b 0x22a62e587cd0251)) (q (w 0x246ac3330649 0x2c5d748eb83da 0x2f5c0e549798022 0x1ec60eb87b10652) (w 0x7240e6804d1745 0x227c06483c49333 0x99c12f8aee93fb 0x99e52084fa84bf))))) (q (q (q (q (w 0x120a514c82d13b5 0x28ec1e64a418a9e 0xc1440f4a3b95ae 0x3442e186c695db) (w 0x1b1e0388a468b87 0x2a22586c1fb0001 0xc8e4bb88310646 0x3f25a9c5c90841)) (q (w 0xc0207ec1cb008a 0x148a180c183042e 0x9425d0c4a309d6 0x16bc19f4ba3842e) (w 0x2f362a78480975f 0x722488c3f51221 0x85c31b40fd81fa 0x1c5c2bb86ea8393))) (q (q (w 0xd9c1e24bd79812 0x2fb61b383a497bb 0x1c3a60ec0a10d85 0x1d52613cc8b1422) (w 0x16f41d24c298a62 0x31860a682c098a7 0x322e3eb886d0251 0x283256dcadb135d)) (q (w 0x3c460d4ca581a2 0x9746328a769837 0x33160cd805f0eba 0x332e4008405086d) (w 0x472666c3df085d 0xa6c142411d8102 0x72c4e28426999f 0xa640fe8afe884f)))) (q (q (q (w 0xa6443e49c5836a 0x25043184aff852e 0x334e0a38c1099a3 0x2b6642f858715b1) (w 0x126266bc29d0ecd 0x1c943ac814f0772 0x2aac3ab835b0eba 0x7b42bc886d096a)) (q (w 0x1b5c53283170306 0x19ba1dcc68f0de6 0x299418b83b91372 0xafa1dcc6d700be) (w 0x15dc298814719ae 0x17c1dc835b0eb2 0xee63af86d70de6 0x1b5a4dcc0790445))) (q (q (w 0x20843ac4a35946a 0x29963ae872506b6 0x48453283171469 0x299666982c0946b) (w 0x68c553caa70a5d 0x75c2e04aab8b82 0x98c12e887d14ca 0x17c14e8a350d1e)) (q (w 0xbe436b4a358772 0x28d651a87670a62 0x7b42ba839d0501 0x17c12986f30dae) (w 0x162c379439d8772 0x28d651a858b8dae 0x28d40d1858b0739 0xad45a88afe873b))))))) (q (q (q (q (q (q (w 0xee402f839d0566 0xee61f083c6873b 0x1d643f98c1b072d 0x2e022c5c89506b6) (w 0x2e0244ac5fd0512 0xf643fd4a35853a 0x1d8451a8767112a 0x2342c583171822)) (q (w 0xe74379805f049e 0x1edc311862f1022 0x225651c82508ff7 0x19343478317141a) (w 0x21f415f89c7028e 0x9a4379820110e2 0x21f602f8bcf03ce 0xf642648a5f1321))) (q (q (w 0xf8c24685fd0a26 0x283412887570192 0x1a3c18b866f194a 0x51c0a682890c9a) (w 0x21f416182bd029e 0x1fec129835b0eb2 0x20444a0886d0c46 0x18bc31887d70f6e)) (q (w 0x1d8402f839d0de6 0x40466282be8993 0x1d9c3ac829d07c6 0x17c1ce85310a6a) (w 0x13263b284c907c7 0x27140e0829d09b1 0x271426c464d8e4a 0xe7426481c10e4a)))) (q (q (q (w 0x286a26cc05f096a 0xf2c21488d50262 0x153c4908489100e 0x212c26c89390226) (w 0x26ac1408aa514ee 0x12d426481c10c9a 0x30fa264c05f073a 0x2a9401d88071826)) (q (w 0x1f3c0fa88711356 0xe740f382690382 0xee264817900be 0x32434783e31915) (w 0xa44ff8c3e89b3 0x162c07880f5100e 0x13661ce84d900be 0xc3411d8bd515dd))) (q (q (w 0x10f43af458b836a 0x162c3b3848d08f2 0x1d941f186311282 0x136414182850346) (w 0x17c1ce84b50eba 0x33421f1c03b0ec2 0xf8c14e87670a62 0x24dc23c44d980be)) (q (w 0x1d9c24681f50346 0x5e401d8761053a 0xf8c43884d90992 0x17c134839d03ce) (w 0x5c4271830c8077 0x52e0a58cca873b 0xaf21f1c2051665 0x6d45b38a6915fe))))) (q (q (q (q (w 0x17c1f182050eba 0x1bca264c03b0ec6 0x13243af86d70aee 0x185457f82908993) (w 0x14cc3ac8043145a 0xa4411287668523 0xec3b1805f0992 0x4ac04e80ca8077)) (q (w 0x814000405f8252 0xa460a383168197 0x285a264c0cf189d 0xd0a26cc2fb0666) (w 0x33c645458b8666 0xad45be8aa28c9b 0x19be1e584d70506 0x244c5ab816b0311))) (q (q (w 0x19ba0c4c53b039a 0x1543f281890a22 0xf2c37786fb1126 0x6261998045064e) (w 0x7740eb84c50a89 0x11437b81890396 0x1b540138aba8313 0x66c63243278f9e)) (q (w 0x752288c2c1057e 0x19be0b884271652 0x19bc193849d0729 0x88c55a8b590a4a) (w 0x1c441c86ef166a 0x1b72193c29d0506 0x1c454d8327008a 0x4cc14e88390506)))) (q (q (q (w 0xc9e0a181470dee 0x5c421389ff1655 0x109c18f83e8884f 0xe8437a835f07ae) (w 0x88c54d803b082e 0x2b942da808d00e2 0x190c3708a430ba2 0x51c37b83eb0a66)) (q (w 0xc9c382813f0cce 0x622213c7030286 0xf5c48c86f1124e 0x1bd41af82eb05da) (w 0x105c1d083a30dfa 0xa0c14485150de6 0xfac099808d084e 0x174c43585d10b6a))) (q (q (w 0x50c32186e11486 0x199c0a386f70a66 0xc9c3828703027e 0xa1c36382848313) (w 0x89438241898312 0xa244c18128864f 0x62409b4417857a 0x62602a8a0910de)) (q (w 0x41a213cbab10dd 0x109c0048007027e 0x1543e78bab0272 0x16d650180551252) (w 0x1540038a031225 0x10f438145d38b6a 0xf1c2e3894108fa 0xd1419a830513ae)))))) (q (q (q (q (q (w 0x7e40d1827b0f62 0x199c01586fd1826 0x3e407486f513fe 0x3242da86ff0ba6) (w 0x2752213c055084e 0x1142f145b580aa 0x1541a383450b6a 0x16d2022c4270312)) (q (w 0x35c1dc45c7884e 0xee409f86668773 0xec1d185b7113e 0x1aa4375808d0dd2) (w 0x24ba2e9c6f505d6 0x10b441487050512 0x1bdc37a866707c2 0x21bc2e98136885b))) (q (q (w 0x1bac37b842d01ca 0x70c35481a30312 0xc144948347084e 0x1541a2847f0636) (w 0x1aa44a280450b8e 0x109c02285c70386 0x10c4181404580aa 0x11459241899046)) (q (w 0xb0c4228a688607 0x10da18dc6fb0582 0xc0c18d441f883e 0xc1e18387d68607) (w 0x51c181431b85da 0x1bdc02283e88607 0xd5c43f40458606 0xd1c17e86b28607)))) (q (q (q (w 0x1cec2bd4427868a 0x1cec486442d8f1e 0xbc429c45c78f1e 0x1dcc61b83c68ba7) (w 0x1d422f1c3d907ea 0x1c043cd8a891086 0x1d8c5a882010dca 0x13cc4af466f874e)) (q (w 0xeec32d866f18ae 0x1e3c39d87e10666 0x1e9a337c4370872 0xf6433183c506ce) (w 0x1d8c2e3877301ae 0xafc14b871b0512 0x10e421b866f04ba 0x10b63c0842d0cf6))) (q (q (w 0x171e1e78a3707a1 0xdf603f837d021d 0x24c1d0832b0b3a 0x10cc3b183a70fc2) (w 0x1ce427e85e30a6e 0x196c3c7873b0f1a 0x157c44f855b029e 0x334094856110aa)) (q (w 0x51c34e814d0cf6 0x29e2331c781085a 0x1c6c2e08a770202 0x19ec08882890526) (w 0x4043724111829a 0x1e840d881af0e36 0x1f841d0835f0d76 0xf943b98433074e))))) (q (q (q (q (w 0x1e3c39d811107b2 0x19ec0a3869d019a 0x1d8c04981a3029a 0x51c34e814f0cb6) (w 0x19bc33187a88cdf 0x15842ad803910aa 0x1a7406681290abe 0x10b40a6867b028e)) (q (w 0xcac5e940398f02 0xe82066c78f0e76 0x16741bec3ab06fa 0x178c3b18093019a) (w 0x1e3439c87a90a6e 0x53c32d814d0cf6 0x21542af889f0ab6 0x51c34e81290ac2))) (q (q (w 0x43a066c781085a 0x19ec1f6807f80fe 0x156c0a7865b029a 0x51c34e81290abe) (w 0x43c284810c8757 0x1d8c177853900fa 0x21fc2d8835d1156 0x1e3436087390aaa)) (q (w 0x53c32d814d0cf6 0x4a42af855b0072 0x3341d581470d3a 0x1e8201cc781085a) (w 0x44451581a308f6 0xf1c3b984fd0a9e 0xcbc198834d0ea2 0x227c4aa80cd0072)))) (q (q (q (w 0x1a74094855f0ab6 0xe63c0842d028e 0x15843ec8811111d 0x1e6c37285df0306) (w 0x1c040808763062e 0x53454280c9029e 0xe4066c1470d3a 0x10b201cc781085a)) (q (w 0x252a066c781019a 0xdf4575402f805e 0x1e3439c87630126 0xe4196814f0cb6) (w 0x158442a855f0ab6 0x51c34e80cd0252 0x1e04216814d0cf6 0xf6405b810e821b))) (q (q (w 0x156c09283a70866 0xcf43b181290abe 0x3340a7865b021a 0x19ec01c81470d3a) (w 0xe63c0842d029a 0x17ca05bc5c9103d 0x11f2066c39106ce 0x26a4381410d99a2)) (q (w 0x177c34f41118d3e 0x71452441258e06 0x250c1b2432d899e 0x12c410b86db035a) (w 0x1c443be843d0dee 0xa240ef81d90532 0x1e0c182877f02d6 0x118c2618c1e867b))))))))) (q (q (q (q (q (q (q (q (w 0x179c36d8b93021a 0xd3621e847d0bf6 0x434137850309a1 0xd340df8711042e) (w 0x18342ff854d0f0a 0x6fe21e847d0bf6 0x135c56088d309a1 0x1bdc0df87f10a52)) (q (w 0x76c23e85fb0c1a 0xcf418281a303ba 0x1dfc3c1877d087a 0x161c1298adc837f) (w 0x60c23e85ff057a 0x29dc36d8711035a 0x5ac0b886f70962 0xcf40df877d087a))) (q (q (w 0x6fe3bf83050f06 0x73c3e841db83fa 0x76c36d81ad08fa 0x29dc3be8711087a) (w 0xcf40df81d70dee 0x1dfc0b883050f06 0x73e0b88a76837f 0x24f20edc8610c61)) (q (w 0x15d448288110bce 0x85c3e881830ae6 0x6b437b877d0eb2 0x77c3bf81cf0e22) (w 0x1df219ec78303ae 0x1b6c19e8783087a 0x23f219ec1fd0efe 0x13b415e434d9392)))) (q (q (q (w 0x1e045ae84c286bb 0x425881a317fe 0x1bdc2928785069a 0x92a1a6c77d087a) (w 0x77425886db1392 0x1df41ae834d0916 0x1dfc19e816b0dee 0x307c4fb8b928497)) (q (w 0xd942c882ad0f7a 0x1df410b86db0936 0x78c0ec86f70962 0x1dfc0b5824b0512) (w 0x149460f41e3867a 0x29dc1c984ed03ba 0x5ac0b882991502 0x6d442086da8497))) (q (q (w 0x1f143a4434d8346 0x1b6c0c184250f7e 0x1d64125834d0962 0x1c440b586f70efa) (w 0xcf40df877f03c6 0x85c4df41bf8f06 0x300440c8cb483c7 0x14c43eb424b842e)) (q (w 0xd3624f8a28867b 0x247c64181d71781 0xdf6607852e86bb 0xe4e29880030f4d) (w 0x2caa1d5c33b1629 0xfb600780fb0d5a 0x126e103820915e5 0x2bca284c0910acd))))) (q (q (q (q (w 0xb0415f819b047e 0x26b447c8510847f 0x3a41528285027e 0x1556048812a8a6f) (w 0x1f3a092c0550249 0x159e0e081f7032a 0x14422d8c7971329 0x6122f1c2bf046a)) (q (w 0x14d434945fb8712 0x230c3be45ff8d3a 0x18a45c883a08cc7 0x2fb2337c62f10aa) (w 0x32443c046bb85da 0xd3e1a78abc8d8f 0x2e7a36bc4590d31 0x8945c546db840a))) (q (q (w 0x1b9629986a08dbb 0x15ea374c8e70e41 0x29a415e47578dde 0x1d660fb8bbd036a) (w 0x4e23aec2eb1325 0x1d9e02a880500de 0x10a23cbcb95098d 0x1a9441c89390226)) (q (w 0x51c34e4429853a 0x19ec3c0871b133a 0x1f1646585fc8f63 0x11723fdcc290ea1) (w 0xa2c56844bb8976 0x2066482881706fe 0x31aa422c3671015 0xe4c3d5484b89c6)))) (q (q (q (w 0x10dc4bf88228727 0x21864e984391066 0x2da21fec3fd1531 0x5c4151487188d2) (w 0x21f651184af0547 0x138616f84e110b9 0x125a42ec0510275 0x3d42d3449788a6)) (q (w 0x223e2998a428b4f 0x1382449c5331999 0xce44f144e185ce 0x146600785189157) (w 0xbea2d8c29b0b61 0x230e50a82fb91ce 0x25e218ec9a30639 0x21f425648d382ee))) (q (q (w 0x21f629989b0895b 0xcb22cdc2c90b35 0x1bec3ab432d801e 0x239e01488308eaf) (w 0xdca16dc2db09c1 0x330c00043738382 0x98412d800a89c3 0x24360548b1891f3)) (q (w 0x10da075c0eb11c5 0x52428848e3828a 0x53421a492f94fa 0x24f606b8672926f) (w 0x180614e88830c01 0xe24a1cb2f1911 0x14c433d497998da 0xd4c216497f8cfe)))))) (q (q (q (q (q (w 0x48e06781229307 0x18724c9cb130c51 0x22a41e249399272 0x131463384c09153) (w 0x1bd24d1c8ef093e 0x21924d4c64f0122 0x21b420e49b18292 0x26fe0dc84b0883b)) (q (w 0x1624e4c09110a1 0x199a4ebc009001e 0x2dac3bb49e381a2 0x27dc2998ae293ef) (w 0x1a4a4fbcc1f0dba 0x24442b46e58dca 0x282604886c29407 0x24d24d1c9a30c11))) (q (q (w 0xbb41cf4a159132 0xf4c57383d6873f 0x120424b8488942f 0x21ce0a088729437) (w 0x332076c32101d9 0xd141a3830505d6 0xf245418390819b 0x157c2b0889f10aa)) (q (w 0xac37143c986ce 0x1eaa015c7cf01e2 0x31dc3a846e397a2 0x5e40c18b0c9457) (w 0x18861c48620946b 0xe8437e80950cad 0x14c42bb4a37873e 0x180e4e686029487)))) (q (q (q (w 0x27341e6881512a1 0x27ac1e14a498526 0x1a6c245868f06ce 0xcf42e485fd0a2e) (w 0x1a7429887b70c46 0xc5c44a84a093d7 0x40c186870d1e 0xa245c08587048e)) (q (w 0xf64343854f13d6 0xcf42e484cb0d12 0x1a443db86230d3e 0x14c4297854d1112) (w 0x1a6441186a10d3a 0x1a5c34584050cc2 0x128462e843a848f 0x230423c81a30d1e))) (q (q (w 0xa24123869b118e 0x2414265868913d6 0x1724311854d12aa 0xcf43db852f135e) (w 0x1a441ec869d0a62 0x198441186a11112 0x1a7c34b868b080a 0x2d02123c6990a9e)) (q (w 0x1a2430a8a2d16f6 0x10c34783671492 0x1a84444869107b2 0x1a2c20286611046) (w 0x91c343869f0d2e 0x1a3e15489c6848f 0x11ba28fc51f0a55 0x317a16bc2d7044a))))) (q (q (q (q (w 0x27340d6880b1056 0x418b82a306de 0x75c0a3814f03fa 0x25dc3a6452b86ce) (w 0xf6421c852b087a 0x2a541fa84070816 0x14ac2f5852c8a57 0x208c17f846708c6)) (q (w 0x2a540b583d905ae 0xa1438c452b82e6 0x1f9a296c0c901ae 0x172c0a387cd0546) (w 0x19e421c852d078a 0x102c0eb83670a56 0x2a541ec83f503be 0x1bd461d84e08a57))) (q (q (w 0x277c270c69103fa 0x2a541fa852b0ede 0x8ac4bb87528a57 0x14ac54a83f5080e) (w 0xb5c41182ff08ce 0xec0b98a9502d6 0x1bc41b38a3a8457 0xb5e3a3870b0cda)) (q (w 0x7840eb8a410455 0x51c3e68c9a8457 0x19f406b83c70b96 0x12145fd44678eea) (w 0x1b9c2338305028e 0xf640eb89a503fa 0x5cc39f83f50eea 0x119e0f08a950816)))) (q (q (q (w 0x75c23381cf0e39 0x2b5c33241cf83be 0xd9c1e685c50c1a 0x1ffc32444679216) (w 0x1492295c7290dde 0x14b60ef81e109da 0xd9c1e688a10749 0x1714270876e8b8b)) (q (w 0x119c16b897705d6 0x2e1433042d784d2 0xc5c16b86710cf2 0x29045c08499028e) (w 0x429684fb09ae 0x75c0b5822503fa 0x8ac203840b07b2 0xfd40ef81e1039e))) (q (q (w 0xa8c33441e1952a 0xb5e0eb82a28457 0x277c34480d11151 0x8ac1b382d707b2) (w 0x8ae0eb8a950816 0x78411582a30e1d 0x2a541fa81d7039e 0x189c21041cf8076)) (q (w 0xfe01f88d483c3 0x8ae06889cd0cd1 0x102c33a866b1045 0x1c54384882285af) (w 0x2cbc115870e88cf 0xab40e782c089c3 0x171645383c48a5b 0x2844368b8d0de1))))))) (q (q (q (q (q (q (w 0x25422f5c8570fae 0x157c40b8be913da 0x2b5a313c5611022 0x241440b89511262) (w 0x1996427899c8c93 0x4a234bcc4d0de9 0x16b431847e793c6 0x1ffe05084588b5b)) (q (w 0xd9c2508a3915b5 0x20ae021897e9017 0x213e178818708c1 0xd9c17a88a10799) (w 0x228612e8b38912b 0x24c26f80df0791 0x215c51c89c28127 0xec41db89da8793))) (q (q (w 0x64c0c7845c914f 0xd36171834c88bb 0x1c5a316c5330c59 0x1bfa460c719087a) (w 0x300434f490b967a 0x27360d687d09263 0xdee1bd850705d1 0x3012202c4050fb5)) (q (w 0x210431784750bce 0x11d617685ad067e 0x60c283c0911189 0x127451e86088b5b) (w 0x26f41358606893b 0x1e445e1875a8c13 0x1d6e22684470ed6 0x1a64348843b0d35)))) (q (q (q (w 0x1f6e01088f68ed7 0x25d24f1c35b0d8d 0x1bc2c049eb8a82 0x14cc63449ed80e6) (w 0x1c02681189473 0x1c5508b788233 0x120a51dc1cd098e 0x19d44d249d993b2)) (q (w 0x24426f466b8cd6 0xa9c15580149493 0x2996640877c94bf 0x2e5a540c2b71779) (w 0x6d45344a8383b2 0x2d9c54084b11132 0x67c57c4a85973e 0x2e7c16188ff145a))) (q (q (w 0x2a162638a85033f 0x7863bf81e10e91 0x1e7254acb0b172d 0x1c0c1c98a998aee) (w 0x2b8e1578c6095a3 0x7044ec8bdb14b1 0x3272573c54f14b3 0x28c2575ca7f16ce)) (q (w 0x2634311835711be 0x126c3c8873d0f6e 0x1e0c3ba83df197e 0x126c57588390f56) (w 0x88c03880f1072e 0x26365b9876491bf 0x28c63c18cbf0c52 0x51c0a1878307c2))))) (q (q (q (q (w 0x29fc15f867d0eea 0x237c14b8235151a 0x2a360a38ab691bf 0x2a343c18cbf154d) (w 0x237c0d1827d04ee 0x29e246fc6e70e7e 0x237c5238223046a 0x1c41cb834894f3)) (q (w 0x237c3d38a7901e2 0x29e6048845891bf 0x20e432e8a8d8346 0x14c43c187ab1042) (w 0x1cfc3c98a990a6a 0x1a7c3738a998e06 0x1e0a553c8df00ea 0x11a45794aeb8006))) (q (q (w 0x197431b825315be 0x126c381814f098e 0x1c0c60e876495bf 0x1e9c56f8783197e) (w 0x1a7c10e820d154e 0x18dc32e4aa791be 0x28b416182530922 0x1c0c54c87a70936)) (q (w 0x9440c1879c8937 0x126a54cc5611022 0x1a7c10686e7154e 0x126e10e807511be) (w 0x2a9e3818a990dcd 0x237c34f80910256 0x292a56fc703041a 0x32fc297885f0d0a)))) (q (q (q (w 0x2b7c32e89c70f06 0x126c1118a470dce 0x1a7c65f8c8a95bf 0x2bfe56f80c911be) (w 0x19740488aa7024d 0x1c0c57f8783138e 0x291c46f869f041a 0x2b7c064849b0446)) (q (w 0x24454c8a0c8937 0x290c3ce48df8e06 0x32743d586150f4e 0x1b9c0a182bf053a) (w 0x1d924e3c2650e06 0x1c0c3ce81830a02 0x140637389c70d3e 0x271e3ce85770e05))) (q (q (w 0x290e32e8a090e05 0x14424e3c9c70dcd 0x29e434f4a479872 0xa740d18a47028e) (w 0x14c43c187ab0d4a 0x1c0c3c989c7197e 0x1e9c280865d0936 0xa744c54a998dce)) (q (w 0xf841f587750f56 0x209c11f85f8954f 0x209e1ec86e3053a 0x14c43c189a50f55) (w 0x2b7e39f8793197e 0x28c2521c5011485 0x1a7c0a38783154e 0x19f424d85011486)))))) (q (q (q (q (q (w 0x2a9e504869e9487 0x19743818a43027e 0x14045184a438a02 0xa6c11f8a1c9463) (w 0xf641ef88270f56 0x28b43ba87831462 0x2b42413ca991486 0x290c373873f10c2)) (q (w 0xafa413c8271532 0x185464e4a1d9556 0x1a7c5968147143a 0x1c0c37388271412) (w 0x209e54c85010cba 0x263431483eb1855 0x26362808a990f06 0x1a7a235c20908d5))) (q (q (w 0x32744c58281151a 0x126c38186e708d6 0xfcc54c85010cba 0xfc61f887930e7e) (w 0x1c0c1f88897154d 0xfc628088270cba 0x126c4f9898d0cf9 0x1a7a1f8c3f1104e)) (q (w 0x8941c9449b9406 0xfc4280ccbf0f06 0x9ac0f543f19532 0x1a7c12989c8904f) (w 0x14b40e78147057a 0x71c5c0865d0e06 0x102c3f0867d01ae 0x1cfc3c98529080e)))) (q (q (q (w 0x1e740c1854f0e3a 0x14b638186e707e2 0xafc0a385070d3d 0x974579498d8e06) (w 0x12944c682631407 0x60c5c0865d0a5a 0x14b638186e70f3a 0x51c34f80910245)) (q (w 0x1e4c4d281238e06 0x1e740c1871d0e7e 0x19f438186e707e2 0xeec033498d855e) (w 0x2bcc4c6865d143b 0x14b629682a9055a 0x1a3c156806715e5 0x2fe24c6cb810776))) (q (q (w 0x14b43d18adf028e 0x1e0c1c985010f4e 0xfc438e86e7197e 0x302c34f45018eea) (w 0x1c72296c0c901be 0x142434f4a3183b6 0x1c0c0a781470cba 0xdf43ba4a438eea)) (q (w 0x52c32e4a8d8d3e 0x1c0c39f8793012a 0x283e1448a0e9533 0x7b413586091386) (w 0x2aae297885f03d6 0x1cf45558a990ec9 0x1c7452187030f22 0x14fc12a81629533))))) (q (q (q (q (w 0x9b40c0817b1386 0x217c0f581ed034a 0x21cc247865d0a5e 0x1c0c3c8873d0d8a) (w 0x58e0648397011a 0x1cfc3c9814b15c9 0xe5c010816300b6 0x1dd454c80c90a5a)) (q (w 0xfc438e8501151a 0x18240f6414b8dce 0x1e4439e87ab0526 0x1c7433e80d70e06) (w 0x2694297885f0eea 0x1b9c521873f0f26 0x14041f8871d0296 0x1c741be869e8297))) (q (q (w 0x58e280877507e2 0x123e0a582251951 0x24040ce822715e5 0x145c26b833109f6) (w 0xafc14481df15e2 0xea40a18a6d04ca 0x177443583a716e6 0x1e0c1ef873d135e)) (q (w 0x14043ba848f0f56 0x52e3b281630296 0x53c4008889086d 0x20ba0b1c7930e7e) (w 0xeac3c1873f0f26 0x9ac46f43318296 0x1e4439e812303d6 0x158c41a80cf0e06)))) (q (q (q (w 0x19f40a3869f0846 0x12dc2644123829a 0x123e2118563106a 0x58c32e81230661) (w 0x1c7437383ab0f06 0xa7a091c14b07e2 0x20d464f81638a9e 0x1b9c048812b0ac6)) (q (w 0x1d4c1f8871d0e06 0x58a198c14b0246 0x52c091875307e2 0x51c56f81da8297) (w 0x58e3d1871d0692 0x1e8c3c18cbf1461 0x21841c981da8757 0x58c3d383ab028e))) (q (q (w 0x52c3d1871d0e7e 0x48c3a983310d3e 0xe4a091c6e707e2 0x271c65f87831042) (w 0x1cfc3c981230cba 0x52e20f84388247 0xb04433819b1405 0x58e1448123057e)) (q (w 0x58c198c1470691 0x10a451341638f4e 0xd260e08b4914ee 0xb042488b0f02a1) (w 0x14c0f884170b42 0x48c0e181a3068a 0x1c7434f867d019e 0x153c2448349162e)))))))) (q (q (q (q (q (q (q (w 0xeae3d38bc50246 0x215c0a68cbf0f05 0xf4c048823f0192 0x24bc200865d0a4e) (w 0x2c5c34f87930756 0x1c0c091854f0912 0x9741338bc6847f 0x2f543f08af309c6)) (q (w 0x1cfc3c98cbf0f06 0x2843b242678246 0x1dd406f826710ae 0x2c5c34f8703047e) (w 0x153c09184810946 0x39e0738880847f 0x1f3a133c2051509 0x19721d5c0270042))) (q (q (w 0xe4c3c143f1994a 0x1a7c326841f997e 0xd1a214c71d0cfa 0x48a248c1f90f2e) (w 0x48c3d382050fde 0xcc621483310852 0x10a419881471659 0x2bcc5408b750663)) (q (w 0x10a615a81230f26 0x9cc1448a691131 0x48c3c9855f102e 0x1406094869e896f) (w 0x1402296c14d0661 0x10e2280c12300aa 0x107c3034427884e 0x804501460989fa)))) (q (q (q (w 0xa2416082bf03fa 0x9a4091852d0c12 0x1b9e596860989fa 0x1e5e09182050a8d) (w 0x12c23e7c6090f06 0x23fc158816b03b2 0x1fbe09183310582 0x26c4549849b0cb9)) (q (w 0xaae38181230556 0x94c34f89c90cb9 0x1e4c44c8a93125e 0x1972400c7030246) (w 0x4fc0a4869f141a 0xa9c57981970586 0x7e40fb81791002 0x1fbc15584b70a02))) (q (q (w 0x1b9c27e841f04d2 0x151c3e787030246 0x30ac0cbc6090f06 0x5ac0cc85688557) (w 0x65c27187aa896f 0x48c10081fd15e6 0x8040fe8af318d6 0xaac0cb87ab0246)) (q (w 0x1e0c15585468a03 0x1dd41ec85da8ad3 0x8fc4b98527060a 0x51c27180950d3e) (w 0xaa43818adf0eca 0x8fe3d3868f0cba 0x1f5c0b1886d1261 0x197433e823f0c0e))))) (q (q (q (q (w 0x14042b4868f1972 0x7f4100870315e6 0xaac0cb87ab0246 0xb040a3849a82c7) (w 0x181a11fc70302c6 0x208432e823f0512 0x65c3d5873f0f26 0x2c3c3ba423f8ad2)) (q (w 0x168429e83050622 0x5fc3d189a702ae 0x6e40db8179030e 0x94c53484b1049e) (w 0xa2414782bd17aa 0x205c408827304ea 0x30042af85610ac6 0x19f434f865d0122))) (q (q (w 0x1c0c0a68147029e 0x8fc65f8adf0f06 0x48c3c987910e7a 0xaac3d381970f56) (w 0xaac5e3879d02c6 0x288c0b584b082af 0x5244ac4163895e 0x2a041538330832f)) (q (w 0x125c53488ff1132 0x21c42628b9703ba 0x13f41ad87a7098e 0x6de3cb81230f26) (w 0x6dc3d582250a8d 0x7e45ca8346836f 0x4960928122847f 0x38c1e384050dc5)))) (q (q (q (w 0xd841b482c71296 0xc1c1d0869f05de 0x1e4436280950a12 0x6dc3c1873f0f26) (w 0x227c31788550eea 0x23fa071c41f135e 0x53421482a90662 0x1e4c16182bd1502)) (q (w 0xaae0db87830246 0x6dc3c181010245 0x219c5a88af285df 0x1d92198c12311fe) (w 0x49629787cd024a 0x1a7a1b4c1b715d5 0x21b40a3814f07e2 0x19f43d58775067a))) (q (q (w 0x10cc20488231112 0x1e0c39f87930872 0xcf61b487a7036e 0x107c5e281250689) (w 0x1cfc3c988230d66 0xda43d381b70f06 0x107c3614125867a 0x227c178884c87e3)) (q (w 0x157c0888157060a 0x1dd4613894305f6 0x2f1c19583fd0e3a 0x1b0c3f0876505de) (w 0x197433e809107e2 0x51c0a7814d0d3e 0x1cfc3c987910d8a 0xe9c1b487a30f3a)))))) (q (q (q (q (q (w 0x1e0c0928437067a 0x51c5534111836e 0xb741d9865d0872 0x1cfc0db87830222) (w 0x44416e87e10f26 0x1e4c39f81b70f06 0xc240178764824b 0x171444f83c70622)) (q (w 0x24465280d10abe 0x1e4436281470d3e 0x2692017c1b70f06 0x1e0c1c9873f0f26) (w 0x25dc64942ef836e 0x21541d382fd0eca 0x32941ec85610866 0x19f43d183c1005e))) (q (q (w 0x51c34f8091029a 0x1e0c16e83b30cba 0xbe3c9873f036e 0x1dd41fa83b70865) (w 0x1e0c1c982ef005e 0xbe0888125036e 0x1e0c0918a590a59 0xd22088c54f036e)) (q (w 0x153c0918147053a 0x6dc3c1802f0222 0x12244ee8774824b 0x10cc0d183d907ea) (w 0x157c44f87e102ae 0x197433e8c01019e 0x51c0a7814d0d3e 0x1e4c08881250e3a)))) (q (q (q (w 0x153c0db87830e7e 0x2442092c2dd005e 0x7c417f8433068e 0x2f0448f87f7149a) (w 0x6dc296878285df 0x81423584b085fb 0xbf40e082df05ba 0x1cfc3c9812505de)) (q (w 0xbc2a781b70f06 0xedc21c41258246 0x49609281b70f06 0x53c34f8a090cb9) (w 0xbbe0db8783028e 0x19f40a38cad0d3d 0xe0457183310e3a 0x1e0c4c6865d0246))) (q (q (w 0x229457942fd836e 0x208c3b282fd0402 0x48c39f8793162e 0xbf60db87830a9e) (w 0x294432e80e30ea5 0x1f841dd88a70656 0x90c3b284fb074e 0x2bcc38e825d057e)) (q (w 0x7f4573811108de 0x1cfc3c982050402 0x1e0c092802f0246 0x6e453440e3836e) (w 0x48c3c982ab0962 0x4441778b508223 0x14bc3e682fd01c6 0x1b22071c125005e))))) (q (q (q (q (w 0x33c34f41119046 0x24dc21a867d028e 0x1f82155c1b70f06 0x1c740ab82ab1742) (w 0x208c08881a30382 0xbc09280e30726 0x1e0c091873f0f26 0x2e5a017c54f036e)) (q (w 0xbc38140e3897e 0x44628684d0805f 0x21fa091c43d12c9 0x2ada092c3db07ba) (w 0x196a0abc0e9054a 0x14cc32f8535044a 0xb4c1678b48836f 0xcec01583468557))) (q (q (w 0xd241e588d50262 0xa744d589211692 0xa74186854f0bf2 0x8141008601144e) (w 0xe04100860109c6 0xbbc0da82a285df 0x14d443c8c0285df 0x2fdc3d642fd8002)) (q (w 0xbf600082fd0e02 0xc2638085350ded 0xaf20dbc1b70ca1 0xa7415181d71676) (w 0xc4622c86908547 0xc4410682fd1015 0x54408984011116 0x41ec802f053a)))) (q (q (q (w 0x6243ae831085fb 0x1f0c18282fd07ea 0xbc112803b0902 0x418b854f07b2) (w 0x67428d84d705de 0xa8c3008b650346 0xa744418a770a22 0x3c111418989c6)) (q (w 0x29dc0c486830396 0xa8c177829d09c6 0x10c43f289348313 0x2400b84fb00ae) (w 0x66c0ce8511038a 0x180453b822316ca 0x62418682ef1106 0x716112829d0546))) (q (q (w 0x5b411a8c8716b1 0x256c17781c505fb 0x2120e2c2250312 0x912034c38f00d2) (w 0x10c40a8408584ba 0x2d940cd819d09f6 0x44c03480850c02 0x7141418281148e)) (q (w 0xa8c14e88830312 0x6741c484fa8227 0x18040c28b650336 0x1a45238085028e) (w 0x14dc14182811316 0x17ea034c29d1106 0x11fc0a384fb0f82 0x14445b2819b033a))))))) (q (q (q (w 0x14dc3008a771372 0xa74186895b1106 0x256c03482fd044a 0x160459b4069844a) (w 0x21451e8410810b 0x2400b800f0396 0xe3455a89b904fa 0x2a3c016815c830b)) (q (w 0x4bc208849305b2 0x262c26780f10262 0x51c0c282830d06 0x29dc2888b65032a) (w 0x138c28d838d0c02 0x153c089853700d2 0xa8c177829d1106 0xbe41b388e8805b))) (q (q (w 0x14d43b4406995b6 0x4c465541138ee6 0x220c2888225028e 0xa8c341847f0506) (w 0x29d453b8a0505de 0x1a4a097c29d005a 0x11643dd418588b2 0x65627584328313)) (w 0x68c2fc8189030a 0x414e8a7514ee 0xbbc0978317044a 0x12f805a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,16175079538),(2,14499438098204019736582),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(18,13893189767),(21,4766859013517517274544288597885006),(22,139103053504664),(23,114),(27,16175079643),(28,131950053294176),(29,86),(31,995415378242396303),(33,16175079585),(34,11745353782),(37,129206509101195),(47,123623216890473809235402781),(50,127242468005662085500534803),(51,123709555024025),(52,539780547034816054879483977770),(59,120960977551507),(63,10478165011763933954073),(66,39050514743878559489201293961064431750),(68,542278793643060787966204633110),(69,4422090234580950779851825938088083),(73,512541936239165140412072714265),(85,10604445847),(87,8707921672962785788108),(91,15827824379233561034778),(99,7969844721339317092505),(101,16174686254),(102,62567150558338534093815895),(108,117570471175457090184601610),(113,1085497817961980074),(115,788217906391654539),(117,986375740105891990),(118,8412701699742826209419),(126,1053962721006289067),(128,1013412732240928897),(129,981886983952629915),(130,8855279415932480438384),(134,576519582752784426),(136,111830250518345513156714546),(137,1080987070502019162),(140,113812004266123),(141,1085492866602901675),(142,66496823744058005826723980),(145,896306371617738378730550288463),(146,14315123814493904920642),(147,157232243359766),(148,19193389082),(149,19193389078),(150,9298239976027773534337),(151,139100771729560),(165,1085491218274975904),(171,9334926302439818911901),(172,29922832695026112912244742),(173,873790146729820294),(174,873792345753075846),(175,873796743799586950),(176,124804368777350),(177,8855504637148823683247),(178,873791246241448070),(179,873793445264703622),(180,873797843311214726),(187,107214464712872),(190,2089335797133173826439968242941962),(197,986391134678106271),(200,108816532138533191588528198),(202,16443515100),(203,96218610114713),(207,8892380085057330995360),(208,1950091627960090666),(217,247610677356250354299502420008),(219,123155503915032),(222,1085496717980688557),(223,128657894252640),(227,8707921672960638042284),(228,4243016880121228550169),(229,1053937981860438154),(230,1053944578930204810),(231,1139534415279825069),(234,9335151511563211866289),(237,70375925309487),(240,579423645832091459789945266202),(241,4722884429266077171738),(266,70374046031894),(271,102266997989522),(272,12483723443),(273,12081062034),(274,2072817),(277,6862900449929091866651),(287,1049452524443394190),(291,1013431425616298014),(293,37783174879836731571675161),(300,30225248653401504820248600),(303,1026922431410167961),(307,16174768303),(309,247607957310063223079140941863),(326,11437445226701466755094),(328,123705863897111),(335,8670987648569691291822),(336,1139513522210095258),(337,16980074669),(341,129205704024239),(355,247615514018881117781284241414),(362,3948013092329243402269),(363,1139534415615557660),(365,139102919499964),(375,16980074671),(377,1468220762757849094),(378,12618090910408166268950),(379,1013397337534480518),(381,13893189832),(384,287236849531992808752303956010),(385,1747451637511389250),(387,576509136654090262),(388,131956428775478),(390,9335151511563211866284),(393,12175256455500821782571),(394,12175328513094859710491),(395,10604445719),(397,4722830402015615115286),(398,129207784661197),(401,1053962174136443084),(402,981897982156300426),(403,16174252086),(404,1053962173263995018),(406,1058448727440834699),(415,183623744045126),(422,8892389114798654726338),(423,123159127662671),(426,129207784562827),(430,9335137998015013798062),(434,11585037196439035723823),(439,837756402310529071),(441,76170997623352613364146330),(442,119860996235410),(443,14228807826),(444,14631461010),(445,71032804604064704868483266),(446,70374851567647),(447,112443752373284640605503538),(448,139100771713199),(451,8634062628074497917066),(453,76473450479740094625972418),(456,12618090910408166268998),(458,131953543487662),(459,123705729695894),(460,21139677226),(462,1139542662825083061),(463,12618036865563303231567),(464,1540279456911474710),(465,1540279456911376406),(466,1540278906820018198),(469,1058448728514551943),(471,503638508409663170661393010583121042931746),(476,12765583798203610259485),(481,1558296054712647754),(482,1558296054712647706),(483,1558296054712582170),(484,56826413180662680903737366),(486,12765561280206010277917),(497,16174669994),(500,13825220662),(502,8634062628076712738963),(503,307039356319764441765379588124),(508,9335079443522806939842),(509,8412701696994047139994),(510,139102919450829),(518,1139543208419901470),(523,6789194485097944047642),(524,12618009843415447429145),(525,3187019),(526,1932097570147131417),(528,12765628834750780792858),(529,157234122448925),(530,316947410622438421332469669935),(531,8412728729037641613454),(534,131952133668960),(535,1585337444088905816),(541,111829881547431942942285874),(543,194620672491619),(544,194621209395299),(545,581900130410798836606309752970),(548,108816532138533191453835302),(556,25841342078998),(558,1612345298024603689),(562,1675407238955171892),(563,9335065932722649645114),(566,1098997069824589993),(567,131957033337000),(569,63145347830456800377835441619514777626),(570,38689574294818503111663663),(583,247607957310063223079140843549),(584,1085481321462358158),(585,1008927827197239452),(587,130304208887976),(588,1080965077316993184),(590,76473450479738995382894798),(592,4722884447410435317786),(596,83566574952471),(598,1080994218401956027),(600,96768768688296),(601,1135039063399170220),(603,8634125667475641458857),(604,15034073142),(605,13208449783257289736230),(612,265738219356938269),(613,7708172398800220013494626989596701),(620,8634071641874379636930),(622,1801504180029521972),(623,1288079525166702614),(624,8043618172539943247899),(627,138554908508340),(632,1135039059909247105),(634,15033311286),(636,1085497267132506288),(642,4722848400468722704410),(643,247723820579020825),(648,1026924081214480544),(652,8634062628076712550547),(655,76473265967258961263927456),(661,4422048136154809761599571708280861),(663,3539072),(668,14351864145614343323654),(669,1053944579265749130),(671,122407096840672632358789126),(672,117570471193471488694116358),(673,15089887040847405711394),(674,16106922038),(676,14698438810),(677,9298244509316899504322),(678,3547451),(679,227),(680,14315123789751604543522),(681,14499591230488700059682),(682,157233854013465),(683,3186967),(684,3514649),(685,3416349),(686,3547421),(690,1139536065151385759),(691,1058448728514699406),(693,1026944423790395552),(694,576524531696156754),(695,3800281511003225972778),(696,222108463186019),(699,70375656841263),(701,1026944423119028381),(702,5903674258397220945966),(704,1058466323049865370),(707,3547447),(708,93698687838172068329078806),(709,121509928083654),(710,12550774954),(714,113813010899103),(715,711649014735487006),(716,3285347),(717,284756435391235138334423597062),(718,1824012830304206914),(719,80273610948710),(721,1080944184179867760),(722,123314123386405015691821122),(723,842260551895662620),(725,932333094467477639),(726,463901001343295513),(727,3514703),(728,842267698855616636),(729,31133086873885328309346329),(730,932341341542932614),(732,56826525286097205461726639515913764870),(734,3514711),(736,103366643884202),(737,27506272499037494252396573),(738,3394610782210705539094),(739,66499000698567076326113426),(740,3514715),(742,1085496717980950733),(743,1139513522478481561),(745,963148483613934191257938182154),(746,70374851338269),(747,3514721),(748,1288077325875011610),(750,68725987041368),(751,157236001693727),(753,1026924081147371680),(754,16616688732437931716369072554770653190),(755,3449191),(756,8633918497494601515146),(757,927811897821224986),(761,1544785255830536266),(763,481918149437308975),(764,139104597278907),(766,14020088508102268911676),(767,1080987066475487262),(768,1139513522142937256),(769,26255417257404275837624191931625431062),(773,103371200875429273300230166),(774,3449203),(778,16174620832),(781,11585118278274758623261),(782,1026919683100868776),(783,15100805213),(784,72846340947973834647601346),(786,1008910232930467870),(787,86746921329209985479163926),(788,70375254491224),(789,940906974040123966614305194044),(790,563013732344275036),(791,3440768),(792,3473536),(793,38689869442725882091987023),(794,4722848418613416312911),(795,252231819058208793),(799,810742502202212376),(800,716158662817660982),(804,8458391268877788209022059355234330),(806,70372703854621),(817,1053965465825337440),(818,34758794277440158806810646),(821,1139534411521556508),(823,66194370797589734380724246),(833,8633923006042299809964),(834,20268277807),(843,981886976972283931),(849,13825351734),(850,139100771729578),(852,80273610948662),(853,837749804301860922),(854,1053958323832209555),(855,927821796849270862),(856,4722884455657577725994),(857,1026942225639629000),(858,65889777961274711371776040),(859,981864992377716826),(861,103367400792108542871592982),(862,15033032758),(863,14698537165),(865,8590188566),(867,1080987066072694873),(869,1135006073687965820),(871,16107962422),(872,716150962343297070),(873,3947873480190435123238),(874,1058448728716075162),(875,711624819372015638),(876,114852675792881974466011165),(877,16175112367),(878,1085490669324083278),(879,20268302378),(880,53332287078425),(882,1135030262003933214),(884,1597518),(902,287236849089221411937397956634),(913,22951780374),(915,9298212975316300472413),(930,34759827313132582266462237),(939,123705796829238),(940,8412557567510642491534),(941,24832065637),(947,932341340871843987),(949,916146359275120907338318757918),(982,2029367053930761338902),(983,2941231),(984,708174244883328355722165223446),(985,783720354011013254),(986,15772237994),(987,3383424),(988,16106963041),(989,131951999328286),(990,3481959),(991,4722884455657577693222),(992,986403780672577695),(993,15839617219),(994,7707939638875323974224144726057020),(995,12765561280206010277919),(996,131957099675745),(997,113813010735243),(998,3547423),(1000,1360143716006092842),(1001,131956025860186),(1002,8855419025868775497821),(1003,3506304),(1004,211692274780987414),(1005,13892771975),(1006,131953878376506),(1007,166033168457775),(1008,1026944424662892738),(1009,932341891634348191),(1011,1288115261442277407),(1012,166033436925999),(1013,15975718124231762239518),(1014,1062978716488294539),(1016,139104596893867),(1017,123705729663118),(1018,28186107942),(1020,7490080713748104462364),(1021,1135039061318180942),(1022,139103322202265),(1023,391843407305457695),(1025,12148007069),(1026,932341340871843994),(1027,80273610948694),(1028,102816485294234),(1030,132503500562592),(1031,22481854502),(1032,3449143),(1033,132506923385005),(1034,2842939),(1035,3416379),(1036,567652800330936347795163438447179476647965),(1037,1008905284121591904),(1038,9297996783847455588508),(1039,12765664862997775466522),(1040,1139536065151385753),(1042,15906218144),(1043,747746009309096012116107059239),(1044,27808651491857247890653213),(1045,9298172411586928451612),(1046,16175169737),(1047,1026944424797028512),(1048,14564253830),(1049,139103322202272),(1050,3481903),(1051,28521652262),(1052,139100771664026),(1053,2842935),(1054,8264857495984155508782),(1055,120410617782426),(1056,576517380843626538),(1057,31133086873890276111671321),(1058,34760011924705550136500246),(1059,8892389088408294899742),(1060,76170591763467142023053466),(1061,139104328958133),(1063,13208332681419566800903),(1064,2066283055127776673814),(1065,16980418780),(1066,3449175),(1067,70370824765462),(1068,123623216985055448724135946),(1069,3209985700644520189978),(1070,932332544376094855),(1071,3547439),(1073,12618036865013211848726),(1074,96218878574749),(1075,139099966382240),(1076,797233351916003358),(1077,3416445),(1078,3514655),(1079,932341340804694166),(1080,16174669993),(1082,932347937941610635),(1083,96218677174414),(1084,123151745146919),(1085,932341891634380959),(1086,68725987016733),(1087,1747451636638908482),(1088,788217906391629963),(1089,16980418748),(1090,986376289995923603),(1091,1013412731167121555),(1092,8412728729038447247554),(1093,139100771729562),(1094,986391133402873998),(1095,1585335794821431325),(1096,842260551895662682),(1097,1585335794821455960),(1098,284754017687192385712879280150),(1099,15101296799),(1100,132503769120943),(1101,18136064262251954405949466),(1102,18136064257745605194104854),(1103,3416411),(1104,12550840480),(1105,896306371543924372040243961903),(1107,8670996659068152176834),(1108,414381199000330266),(1109,15906595021),(1110,990912328639144093),(1111,391843957598208031),(1112,20871241766),(1113,132502762291357),(1114,1135039057694302232),(1115,70730204160226477888061574),(1116,102266997989527),(1117,98967590600758),(1118,7505387898412236316570225952514146),(1119,8633787858466026315806),(1120,1053944575104409658),(1121,13893173387),(1122,25841073643542),(1123,8855491084563197567006),(1124,837755300987322429),(1125,1135030266030686301),(1126,34758831188952051322503190),(1127,125359426650269),(1128,7600851288121295487110),(1129,8412526041763293757582),(1131,856717075553724774155067023386),(1132,11437814574651831443511),(1133,31132053730108164335329322),(1134,13355960682153647882282),(1136,132503567728809),(1137,123709823377561),(1138,9298240005718076661856),(1139,14564253847),(1140,119852807610407),(1141,20268302374),(1142,932356186829086879),(1143,129207784546474),(1144,932333094467453063),(1145,927837190884548746),(1146,1135037413930401964),(1147,113809588076679),(1148,1026922431410020487),(1149,2066283061725920313382),(1150,34760565381055563587575855),(1151,12148146336),(1153,2170465435547780508135207559380998),(1154,3416435),(1155,16107815009),(1156,1360145915297783846),(1157,128650578780214),(1158,788217356300263559),(1159,113810661818503),(1161,8633913992245169733770),(1162,16175136943),(1163,9298244482926741102748),(1164,990912328639144095),(1165,235851083079711),(1166,87421510336535),(1168,129207784136843),(1169,13208332681418425950255),(1170,76472601564659003238572083),(1171,1058466322848465038),(1172,129207314800782),(1173,11745435808),(1174,131956428505167),(1177,1139543212648267957),(1178,16107962574),(1179,123709823844509),(1180,9335079442970366541992),(1181,73753035312687004679422136),(1182,8264843959346414444571),(1183,990912328639144083),(1184,3481963),(1186,123705729638542),(1187,842269349196808334),(1188,96218677321870),(1190,8633913992245169840270),(1191,13355929156955920621615),(1192,11585073225236054728730),(1193,15385107038258567241778),(1194,3416427),(1195,1053944571010342955),(1196,96218610139289),(1197,139104597409979),(1198,102815948423322),(1199,12349448352),(1200,481918149437284378),(1201,1080992015553249452),(1203,131955221282874),(1204,138554572243041),(1205,3800277004654618165270),(1206,1139544862318485692),(1207,2332704912893443004169322554933273),(1208,129207314800838),(1209,1139544861244612796),(1210,1288077324264357913),(1211,1053962173465329862),(1212,138554572284016),(1213,1135039612953886924),(1214,563003285842837578),(1215,1135039057962737692),(1216,9335151511563212128460),(1217,131952133537871),(1218,26296350451642499535708185),(1219,8634067138824843673804),(1220,70729023428980979902242951),(1221,986391685037965471),(1223,132506990739625),(1224,13356005721448725102666),(1225,9298086840443350032472),(1226,103366442328217),(1227,102816082509963),(1228,1053956124741828779),(1229,134702725243050),(1230,1288061931101593622),(1231,20871110678),(1232,131956428636239),(1233,626470506330030860124707995828),(1234,1139536065151385760),(1236,981868287690530839),(1237,1058449279075868826),(1238,139100570247325),(1239,3408000),(1240,96218878550169),(1241,103367400792108542938767439),(1242,386263588607490294865870446617),(1243,131956429406320),(1244,14161445043),(1245,932332544376094859),(1246,576493741612089370),(1247,1058442681200779432),(1248,87421510426774),(1249,576491542320398358),(1250,106665178685613),(1253,15101264025),(1254,11142315362309506523183),(1255,1049437680767467574),(1256,986375739837407374),(1257,1974501),(1258,96218677100678),(1259,113260302065807),(1260,9298240006267967348906),(1261,8670996651920655450306),(1263,15101264031),(1264,460561452940104994336547504170),(1265,1080987066072571993),(1266,11437373169657520209951),(1267,828746454143238233),(1268,1058466322848481474),(1269,7890565463819542844999709053100038),(1270,1058466322848080019),(1271,15100805209),(1272,1292565532004139034),(1273,120409074057373),(1274,102816283877533),(1275,76170960720874311200546891),(1276,72846451646456524242100418),(1277,981886983818403975),(1278,1878086262939410514),(1279,113812742463647),(1280,542281213413427157804422217866),(1282,139104060407995),(1283,1139531665762771132),(1285,11812470845),(1287,10737918009),(1288,10552375365460568563734),(1289,8670987648019868237962),(1290,1008919578846625967),(1291,120410080493714),(1292,16175161517),(1293,1058470170803470504),(1294,15100879001),(1295,2170465435547780508135207559438354),(1296,76171182131347190535807180),(1298,66195846802871445708161179),(1300,72846488553455469670817986),(1301,1080977167783485511),(1302,132503701921952),(1303,113811198918815),(1305,1085496718383251629),(1306,765690008891220007),(1307,12618257541945044385871),(1308,1053913238821748833),(1309,72846414545774203305820331),(1311,932341341543014539),(1312,15839617194),(1314,96768365944985),(1315,125356943433888),(1316,10551947470167238500377),(1317,102815746965650),(1319,120960977633482),(1320,129207717552333),(1321,15101288605),(1322,130306826453197),(1323,70729097265498520244568235),(1324,9298240006267967332527),(1325,129205167038618),(1326,1666447868389384242),(1327,1026924630164873363),(1328,1053939631262097546),(1329,139100368928921),(1330,1008889886260535383),(1331,11621863147636018077725),(1332,1026922431678636204),(1333,1026940025743884441),(1334,11812470937),(1335,139103322202328),(1336,132506923630797),(1337,139104060407965),(1338,139102986395829),(1339,103366643843242),(1340,247723820847456281),(1341,16443482301),(1342,12147990681),(1343,986391685037899935),(1344,8412566580757211185313),(1345,1049442628838744237),(1347,10551947485560669921311),(1348,14564319434),(1349,1135039612953886923),(1352,8670987639222433071242),(1353,103365905473693),(1354,1085495615113519277),(1355,139104597401773),(1357,109411608748178),(1358,886441239347285044121161228386),(1359,16617114724943864732376984603192418327),(1360,15637733510),(1361,103916399558710),(1362,103366643761299),(1364,23018725418),(1365,3245502479459905051508011148984342),(1366,16175169711),(1367,96218677100583),(1368,131956429013022),(1369,10200801303),(1370,16443138194),(1372,8264929562377440862304),(1373,873796744135131270),(1374,123159127662688),(1375,131956429406304),(1376,128657693171867),(1377,7637740263871517638790),(1378,113812541137055),(1379,8634085135073625366571),(1380,3039519),(1381,270248416591077418),(1382,1292596872448065586),(1383,9298167934925336166493),(1385,1058470171944542378),(1386,139103322202271),(1387,111829918476942290041921591),(1388,130873119749151757873496086),(1389,576524531696025650),(1390,11437499272096421175334),(1392,76171182131347188388020378),(1394,10201784459),(1396,15100805273),(1398,12766061192959392145434),(1399,1026919682631098536),(1402,1026919682966675591),(1403,837768498281513018),(1404,8412526042313250930856),(1405,788217906391621767),(1406,113262180704314),(1408,113260301787166),(1409,810742502202261534),(1410,131955221053470),(1411,842260551761551502),(1412,7158151948349799022735),(1416,16108003425),(1419,1139539913509036205),(1421,131951865110556),(1422,1135026963334570077),(1423,8264857502583775559738),(1424,1080977170065604742),(1425,1080983771161567322),(1427,833262699832230047),(1428,132503299317935),(1429,8634062630277010899082),(1431,981870484633411611),(1432,132503232192566),(1433,132502963740842),(1436,102816686710944),(1437,139100637470891),(1439,113259899002904),(1441,68915671597550781978534031),(1442,71032730812578761746538634),(1443,752189109372567687),(1444,1058470170803527855),(1445,131957099675727),(1446,9298172442926029996188),(1447,846772948690010255),(1448,11812544672),(1449,15827788350986566361114),(1450,15385147569556775780426),(1451,96768768532615),(1452,139100771778736),(1453,132503836164269),(1454,15637905584),(1455,123159128031262),(1456,16175136937),(1457,1974441),(1459,16174678185),(1462,134155989614761),(1463,927825092632322126),(1464,1053965468308422745),(1466,139100570378413),(1467,6936804530264099004446),(1469,101716369588254),(1471,8634058125027780444298),(1472,15101034649),(1473,128655276998762),(1475,98967590600806),(1476,716156463526002742),(1477,1135030265225158734),(1479,157236270161951),(1481,108203104088588605979025455),(1483,128104917229738),(1484,8744810635517526139046),(1485,1139543211708489904),(1486,108202698242195238399959087),(1487,16175112368),(1489,11437499272096353927190),(1490,114852565058373786857340957),(1491,6862900447727854215215),(1492,932341339932188702),(1493,113811198763143),(1494,9298240006267967209642),(1495,235850546364486),(1496,1026919682966675598),(1497,98967926202470),(1498,12618581872587074895894),(1499,13355924648408021327914),(1500,129207314800775),(1501,16980517037),(1502,8412566580757278351528),(1503,103366643605651),(1508,1062978719843836079),(1509,139103456174248),(1510,15839617226),(1511,102816686661805),(1513,1026944424864219330),(1514,12617900201),(1515,1360215742809636911),(1516,7342856270845887489854323978526750),(1518,12765664863547799822362),(1519,927828390495969310),(1520,7158178969948368552070),(1521,123707407597721),(1522,123706870669465),(1523,8560302681626110263457),(1524,11437499272096421175318),(1525,1053941280395296874),(1527,927840490828922958),(1528,113254932537383),(1529,1630433370859986986),(1530,1288149350664855583),(1531,131948911910951),(1534,139103322177693),(1536,10551803352778528759833),(1538,108202661326189092844003375),(1539,1053900590612340775),(1540,166041959751727),(1541,123705729695886),(1542,15101264029),(1545,932341341542989959),(1546,1666447868389384290),(1547,1914089222441812010),(1548,1058466873409659027),(1551,138554573062273),(1552,1360219036377866287),(1553,711652309847171095),(1554,113811198828619),(1555,10552519497145680912406),(1558,12765583798204147130397),(1559,123707407638685),(1560,9298086841544472494168),(1561,96768768688167),(1562,10552618560941367943223),(1563,8855419025868774957083),(1566,981871590655615111),(1568,120960977616923),(1569,1103507265045233832),(1570,16174882992),(1571,4722884429816101527578),(1572,10588949045255738941466),(1573,960671695881713977011655163933),(1575,25841342079002),(1576,1139534415481241785),(1577,1932092074401251350),(1578,810742502202245148),(1579,1080962878159519856),(1580,111829881506892948957519927),(1581,990912328102002771),(1585,103366442344601),(1588,128651182866538),(1589,1139544862251368629),(1590,138554572284001),(1591,8855491099955487432747),(1592,129207985717422),(1593,284758551601710761349782781978),(1594,981883686357368922),(1596,8301962670360719704198),(1597,10552375366564443258982),(1598,1134990677303369817),(1599,139104396075183),(1602,9298212957725321977899),(1603,1080994214576505000),(1605,8590188570),(1606,581900130890490747562029564038),(1607,102816686710960),(1608,1080947480969617497),(1610,837753100084912186),(1611,702645111263797276),(1612,10552672637125332795516),(1616,76472859936200966800670810),(1617,5132006757149559357694730416922651),(1619,981870487519322139),(1621,131956429373582),(1622,10551929455767118389273),(1623,16174653600),(1624,86447051553013548121456719),(1625,101166815223965),(1627,113812541128862),(1628,16980385949),(1629,1414224295265525810),(1630,1414234198319259698),(1632,981871590654828571),(1633,463901001343295510),(1635,8670956116773820547210),(1636,8670956116773820547207),(1639,102815746990234),(1642,9003092090641509187752)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577747 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ac08989530ae5 0xbc106800100d2 0x116434340698076 0x418b86d712d6) (w 0x11fc1ea8069028e 0x26e413e800f0396 0x68c097820d156a 0x29d426b8a770a22)) (q (w 0x89401685f9140a 0xa8c177829d1106 0x68c4088588805b 0x60c09587d90ac2) (w 0x196c04a870080d3 0x194404a8bb4825f 0x298423f8caa830b 0xe5453b80410f66))) (q (q (w 0x71628d84fa8313 0xddc535847f079e 0x29dc16d88ab14c2 0x82c0ce83951106) (w 0x173c5ac82ef053a 0x3461e82a3005a 0x16c40c480070012 0x50c0a78b5909fa)) (q (w 0xa7415185cf057e 0x626112802d05de 0xba2122c0751569 0x1f0c1e583330926) (w 0xe3412286830902 0x220c0c48a050a4a 0xafc0a784fd0b62 0xbbc14e82a30b9e)))) (q (q (q (w 0x2fda0c4c54f005a 0x1ffc380424586b6 0x20e40d1800106b6 0x9f43ff86f684fb) (w 0x20e40d180011562 0x2c41c480c284fb 0x298407e80070822 0x8e44ad896d094e)) (q (w 0x46c49c823b043a 0x20e4445827d0412 0xafc0a781430312 0xb42d885cf16b2) (w 0xa7444182ef0546 0x1322016c4fd0076 0x199c37f86eb035a 0x14d4563411b8002))) (q (q (w 0x626000822518de 0x24140c183af005d 0x15442a081270abe 0x6040aa81a502f6) (w 0x6b439a878904d6 0x8ee000826912ae 0x1dfc63784d10005 0x8ec29985310a06)) (q (w 0x157c40b890504e2 0x17842a0843f024e 0x6940aa85430aa2 0x9ac0c1818102f6) (w 0x255c0d687350f12 0x28e211dc00104d2 0x10c574426b8a6a 0xea13ec26b0efe))))) (q (q (q (q (w 0xa4c44e82a3812a 0x60c2bd867901ae 0x9f43b886590f32 0x10c6348217105e) (w 0x1e2c39b86ff0006 0x9f63d0826b0efe 0x1c6217cc99f17d1 0x2e0c59c42fd84fa)) (q (w 0x10c30a8a2d17d6 0x9ac3bf87a105fa 0x18dc12a823a85fb 0x1a6c048848f118a) (w 0x5340a386590cf2 0x1e2437f81e7029e 0x1e9401687190e6a 0x9ac3bf82fd0a62))) (q (q (w 0xbf429887a5134a 0x1cdc3c5826b0efe 0x1c442998c848477 0x8ec0d681e70312) (w 0x302c57288f28313 0x1bc05642fd872e 0x1be17e89fb18f2 0x6b438487151349)) (q (w 0x2b62188c02d0476 0xbd42df85b713fa 0x60c01b8c7506ce 0x2cc431f8b87012a) (w 0xcc61ec80030c2a 0xcf621585310859 0xbc42ba88550b71 0x60c04a85b303da)))) (q (q (q (w 0x1c1401d87950f3e 0x1f84444832b0eee 0x5bc19e87430cbe 0xb0c4af8331025a) (w 0xe9c11d81af02aa 0xc441db83bb0076 0x10e421b88a109e6 0x8641088902835f)) (q (w 0x93c126817b0302 0x1c1429887008663 0xd264f782f4867b 0x287a1b4c5850b7a) (w 0x94412a82570432 0x1c4c04a8369049e 0xda60c181ad0e0e 0x1c3c1b48ae90c89))) (q (q (w 0xc3848715105e 0x1c6c01d81ad0e2e 0x6bc4ab8c850a62 0x6be11d81ad0622) (w 0xc4640d85330d95 0x28b411286151142 0xa741ce8a7686d3 0x6bc0c48369183e)) (q (w 0xb460f41af8346 0x1d0c298873a86d3 0x1e342988794871f 0x1a84298869c8727) (w 0x14c4661879e8767 0xcf41d983170072 0x51c0a7842b005a 0x2e9a1e5c1af06d2)))))) (q (q (q (q (q (w 0x255c0c4814f028e 0x6bc11d81ad0796 0xf3e21e84488797 0xf563be85330f3d) (w 0x10c46283dd8306 0xfc61e581af044a 0x10c3a085330e55 0x14cc3bc4405844a)) (q (w 0x8a42a944098f2a 0x9440c984490be2 0x1e7c0c18b93087a 0x69c0aa802f0662) (w 0x10c20484b50476 0x64e1e58225035e 0xc9a0d3c2970621 0x8a602186f70a66))) (q (q (w 0xfc4193c0a10075 0xcc60d783cb0452 0xfc60d780430795 0x107e13c85c10579) (w 0x2d9c404895d0621 0xfc40c481a3083e 0x203a20fc3cb044a 0xa640d344298306)) (q (w 0x10b6176803a834f 0x27dc2168429067d 0xf540d782291716 0x894372841f0316) (w 0xfc40c483310796 0x4c406644298346 0x69c465877704fe 0x107c5b3818b005e)))) (q (q (q (w 0x31f409f81890346 0x1b9429981af0286 0xfc419883cb044a 0x161c3de8192819b) (w 0xbc17a85bf0b76 0x62415b8a7f0eee 0x8a40db8095080a 0x1b940a18c7d0346)) (q (w 0xfc419883cb044a 0x10a20c9c533035e 0xf12066c193019a 0x94c064824f1076) (w 0xd9c15e827f10f2 0xbc0d388cb0ed2 0x62420f8b670316 0x50c0db8095027e))) (q (q (w 0xfc419882250dca 0x68c0d783cb0452 0x6c58f4193819a 0x83410c827f1206) (w 0x22c4127825104ae 0xf741888227005e 0x64c15b8209040e 0x25420484050312)) (q (w 0x8943728143036e 0xf2c11483f10662 0x68c11d81ad035e 0x1dfa00dc03b019a) (w 0x1ebc5c940cd84d6 0x14cc38241898fa2 0xe6c01d41938dee 0x241421e84d508c2))))) (q (q (q (q (w 0x204412885e70ae6 0x6be0c187d10aea 0x2543728c63036d 0xba10cc1930142) (w 0x8341ea8193035e 0x8a600d80cd044a 0x2e1a11dc4551885 0x94c11a8b310ade)) (q (w 0x81c104820d0036 0x9ac02182be84d7 0x14c432f42298452 0x20444f2803a84d7) (w 0xe5a13fc1eb0aea 0x163445c821f00ea 0x13c413f83b303ae 0x83419e82bf04a6))) (q (q (w 0x1d61148c1f0036 0xecc10fc31708b1 0x2e0403a81470663 0x1d6114801b183e) (w 0x8a40f383950441 0x88203ac075005a 0x1d415e8235005a 0xcf413f83b28453)) (q (w 0x23ea13fc1470086 0x94c13f819307ba 0x83400d82c1057a 0x87a03ac22900ea) (w 0x88210fc3b3029e 0x9fe11b8229853a 0x13c41cb8be30661 0x88c14c827900e2)))) (q (q (q (w 0xcc613f82370442 0xe563cf85310f35 0xcc603a801b0661 0x207213fc27f00e9) (w 0x1eb21cdc2370af6 0x2fc1cb8183062e 0x88c038806b072a 0x4b40b7839b04f2)) (q (w 0x77c13f833d071e 0x6c19882b70566 0x9fe03a8237041a 0x94c0c180d110a1) (w 0x2c0c5c38c75062e 0xdc1cb8aa318aa 0x1c430a8a6d0586 0x88c14d829904f2))) (q (q (w 0x1d411b80430442 0x6bc5c3427984fe 0x8245988beb0006 0x83400d827903be) (w 0x77e13f8075046e 0x313a13cc3f507a1 0x278213fc4e10036 0x14cc38f42b392d6)) (q (w 0x8a460f43318e22 0x1b4c1984229846e 0x69a1cdc289041a 0xf540c1839b16c6) (w 0x33411482250326 0x236a03ac07503be 0x6c01781df842e 0x69c19882890326))))))) (q (q (q (q (q (q (w 0x2e8a114c3d516c6 0x1a0c01d8331012a 0x6dc0b88075005e 0x20440c182bf0286) (w 0x79c1ea87d10aea 0x64c00d822904ba 0xc441038b5c8737 0xf2e1cd822908d2)) (q (w 0x125c47e85c10661 0x81c15e84c304a6 0xf540178b630622 0x334114839b0796) (w 0x177c01d42298326 0x8a437281930737 0x19fc29986728453 0x15e443682288797))) (q (q (w 0xf540c9801b0fa2 0x77c5ad88ba8453 0x8a400d800304c6 0x2bda1eec23d0512) (w 0x8f41ee826316b6 0x8f611480430586 0x15d440882a3049d 0x2a8c31f818303de)) (q (w 0xa5c14c826504c6 0x10c11e82c304a6 0x2e1a0f7c01b0452 0xa6414b80430c2a) (w 0x10c399814a847b 0xb020f7c22903de 0x7be0f782290086 0x2582151c0910c89)))) (q (q (q (w 0xafc14482a7194e 0x2e1c12e87990e2e 0x1ccc41782070412 0x8a43c381ef0086) (w 0x2e1c12e8b3907bb 0x8a402182070412 0xb5433343f183de 0xa2414b82a70dd6)) (q (w 0x20bc12e88e9057e 0x1bec37786ff1662 0x7bc02183f10306 0xd0c37842d58452) (w 0x1bd4182830b05d6 0x242c417847d08c2 0x1bec37786ff0dfa 0x2ce438c43f18006))) (q (q (w 0x9f65f58b8304fa 0x22845f78bb718e9 0x188421b4037806e 0x77c27d8709076e) (w 0xc15f82890486 0xc02202c25d02ea 0x10143658af709fe 0xc141758343006e)) (q (w 0x11f423c846108c6 0x2554001843d0312 0x7a42ba85e70ae6 0xf7411e82be8007) (w 0x9f40018b8704ba 0x15d44aa85e707e2 0x12d416a81e90ae6 0x8a402182070412))))) (q (q (q (q (w 0xe112801b03de 0x222a01bc1470581 0x79c627811b0192 0x1a9208dc0750036) (w 0x14d4388418994ae 0x14d433941ef8e36 0x155431c42298cf6 0x8f633386611702)) (q (w 0x1bac3448b810545 0x1e9429887a084fb 0x31b41a980388547 0x25e216ac0030073) (w 0xb543fd43018006 0xf76298877285ab 0x9aa1f8c4cd005d 0x9ae19e812f012a))) (q (q (w 0x206a1ccc01b0731 0x6ba202cc570a6a 0x14d43cd41af842e 0x14d43a844098efa) (w 0x6bc204441f8e92 0xc017801b03de 0x10a60f380750312 0x1f8401d852b08cd)) (q (w 0xfd420583b70cd6 0x5cc0e783d9080e 0x66c643820b0a3e 0x1a620cdc2530572) (w 0xdbc11e81af0846 0x66c15f8147029a 0x6c0f5857910da 0x1d40c48003005e)))) (q (q (q (w 0x8f62148b8103ce 0x10a600d81af0d31 0x10b6067885b0075 0x10a421681af0ced) (w 0xaf4129801b042e 0x8f4160814d006e 0x1a2413e8458885b 0x8f401b842d0036)) (q (w 0x292213ec02d005e 0x10b604880df0c4e 0x42c05e83ad037d 0x156440b826f04ea) (w 0x85c5f485850afe 0x4fc114802f012a 0x17fc17c802e8217 0x7bc01d80950216))) (q (q (w 0x9f420281b7005a 0x94c131825d04ca 0x6c11e82c1057a 0x33c4f8423d8006) (w 0xafc0c4819a84fb 0x29e434d8147006e 0xc03a801b03ce 0x3340178b810cb2)) (q (w 0x1f9c37a423d847a 0x46a17cc3f50816 0xb40cd411b8212 0x24dc1dd82c1057e) (w 0xbc08d8667029a 0x7ac2bc886d05f2 0xc184801b03ce 0x66c01741eb847a)))))) (q (q (q (q (q (w 0xdc5c082bf0312 0xc240f58687028e 0xc03a81e7047a 0x46c2b2868680eb) (w 0x1bec37783090cce 0x46e03a82af0006 0x1a6c3448429005d 0x46c03a829d028e)) (q (w 0xbc0d787868313 0xa7400d878b0e2a 0x2b2a0cdc11b00ea 0xa2400d802f042e) (w 0x19120d7c0750236 0x6c53c827f0ffa 0x1d408d82af053a 0x1cca0d7c1af0242))) (q (q (w 0x6244d2870903be 0xa74144801b035e 0x1d40cd802f0236 0x1cec29a872c8313) (w 0x85c1cc826e8337 0x6c017818903de 0x1d414e82890006 0x6c10f40758236)) (q (w 0x1d40018c1f028e 0x99403384988237 0x1d418040678776 0x29e4033865e8313) (w 0x6c0f381890a62 0xc03a8c1f067a 0x5bc2bd40678236 0x46c1c781e70932)))) (q (q (q (w 0x6260018075183e 0x62427881730af5 0x1d460f811b071e 0x46c21b41898006) (w 0x6be0018075183e 0xd0c1758aa90745 0xec444826b00de 0x79c1d383b70d66)) (q (w 0x1d460f838f0036 0xa6400dc4390006 0x307c03383b30236 0x13c40b982650312) (w 0x1be0d7800300ea 0x307c033801b0765 0x9940d784f102e6 0x46c03a80030312))) (q (q (w 0x6264c187fa8037 0x2b0407a8167004a 0x291c00d828501e2 0x13c40b981af00de) (w 0xecc08d8c6d071e 0x6e001807500ce 0xbec001807505a9 0x6c24c816f0d66)) (q (w 0x10e408d81e70006 0x1d408d8003183e 0x19c16e856a80cf 0x126460f816f071e) (w 0x46c0f380030036 0x307c08d843700ea 0x4b2001c00300ea 0x6e0ba816f02e6))))) (q (q (q (q (w 0x19e4a281071815 0x1be38d85310e3d 0xb4c00181e71521 0x291a03ac2cf0026) (w 0x28b42448177052e 0xb3c39782d30c2a 0x46c016838e8237 0x1dda03ac00300ea)) (q (w 0xfc41d2411b87ba 0x276c0c441af980a 0x10ac21c83b1076e 0x62600180750036) (w 0x7ae0c480751349 0x5cc2298601038d 0x153c0f5817502de 0x62600181e70312))) (q (q (w 0x114c00d83f50a45 0x13bc4fc41eb88aa 0xc0c489d30872 0x8b41d7407580ea) (w 0x6941268271005e 0x241440880cf091e 0x157c2b08645102e 0x14c4016817b0306)) (q (w 0xc5c22c88c50bbe 0x18ec32d88b50076 0x191c329863d0c72 0x53400184710c86) (w 0x62603a8043028e 0x1a542688ac91801 0x87e10b844d088e 0x8b61d985ad0729)))) (q (q (q (w 0x8f612988af16f5 0x148424482cf17a5 0xacc0e381a30946 0x31c40a68289055a) (w 0x153c18b803b03ce 0xdbc01782170006 0x10c0c4822d005a 0x149a13fc075028e)) (q (w 0x51c021822d032a 0x13ec4b182bc8567 0x2bc252851b047a 0xacc20383f50862) (w 0x153c01d81e704fe 0xdbc01782170006 0x10c0c4822d005a 0x71211ec075028e))) (q (q (w 0x82c21981c7033a 0x79c02182b9039e 0x2dc2c241c58006 0x60c61382510d22) (w 0x714660862718f6 0x229c14f8a91060a 0x85c11e8cb706aa 0xec18b854f005e)) (q (w 0xc0a681e718e2 0x624116802d06de 0x2de03a81470086 0x79c2a7829f0d45) (w 0xdb403241c58006 0x33c047821b00fa 0xa2c109827080cb 0x71403286f480fb)))))))) (q (q (q (q (q (q (q (w 0x69437c86ed02fa 0x7b437584c90356 0x1f437e802f0d0e 0x158c40b8835005e) (w 0x108c067855f0ac2 0x199c343802d0dd6 0x53405b8701067a 0x62403a8043028e)) (q (w 0x23e1ec864880eb 0x2de06f83671152 0x1d40c4c3bb1395 0x6ae12e840480eb) (w 0xec5c582ed035d 0x4c423f834507aa 0x85c19882831336 0x204442a85e704a2))) (q (q (w 0x1d411281930006 0x97412182bf005e 0x1ddc2998768835f 0x1b940d787f4838b) (w 0x6be1128075118a 0x73e39685330e85 0x1b92109c2071465 0x974188422d8286)) (q (w 0x262c057423d84c6 0x1b940d78a29038e 0xc4411d88c509ca 0x79c15e82190412) (w 0x153c01d8455039e 0x84c11e83d50306 0x8940c9800309d2 0x2d8418840af80ea)))) (q (q (q (w 0x13a410980af0486 0x2be112800300ea 0x2bc24f84e90981 0x17cc17a40af8006) (w 0x232c18281c506ce 0x1b941bd8a891006 0xc4442185070dba 0x6dc04a84c70412)) (q (w 0x29c4260845314d6 0x13ec1d3803b005e 0xf540c181cf0006 0x8940c980af047a) (w 0x69c03440af80ea 0x6be27780ae80d3 0x6dc37281430181 0x86404a80a10482))) (q (q (w 0x942060c193011a 0x60c1988217133e 0x1a403a819307aa 0x1b9403a83d50326) (w 0x25c40e2406980ea 0x117c06b86dd05d6 0xa243de889d173a 0x12fc12882bd0b06)) (q (w 0x79c19881c7042e 0x1d40c981830006 0x232c1e3420988c6 0x262c44f80c9038a) (w 0x7a410685730506 0x12040d183050f5a 0x69c64784bf1482 0x1a440183cb0412))))) (q (q (q (q (w 0x153c017803b0182 0x2bc2348311035e 0xc11e83d50306 0x286403a82250326) (w 0x98c0d540698006 0x30614f8934815f 0xc01681e70a9e 0x6ae0348075183e)) (q (w 0xc1454981d70909 0xf341e185ff0452 0x2b5c30785c90f8e 0xf640d5811306ce) (w 0x129426b8529005e 0xc18482ad152e 0x307c01681ef0076 0x71a0d5c06900ea))) (q (q (w 0xe9c27d854f0a36 0x6be01783d9112a 0x16dc128841910f1 0xd9c0d786490afe) (w 0x67404a802f042e 0x8a410581b701ae 0xc240f389ad0286 0xb40f7803b0006)) (q (w 0x1a40d580af183e 0x2dc2af419d80ea 0x63412c40b7950e 0x11341178155034a) (w 0x1c340ef8405012a 0xa24154889d1136 0x67411482bf01ae 0x60c05b85ff135a)))) (q (q (q (w 0x2bc01782170076 0x307c01681ef0356 0x102403a80690612 0x22720cec07500d2) (w 0x30b40db809510f2 0x164c2ff85c90286 0x85c1b38951016e 0xb0c144803b0612)) (q (w 0xaf4157822901ae 0x7bc0d580af033a 0x1d40898c1f005a 0x3020cec02f00d2) (w 0x307c016800303ce 0x153c0ce807500d2 0x206400e81588007 0x87c03285430c32))) (q (q (w 0x2544147807d0242 0x205c13a81b102aa 0x2fa40c780d10abe 0x309c2b0881104a2) (w 0x85c08483c104d2 0x743298258803b 0x9441478155031e 0x254413a807d17d2)) (q (w 0x157c2b088171022 0x42406883c1184e 0xea00ec21704d2 0xe72032c3a705ea) (w 0x180457b4069844a 0x2f5427e801d00d2 0x2e04254802f03fa 0x315200ec0030002)))))) (q (q (q (q (q (w 0x45ea806917fa 0x137c57b40698006 0xb42df87cd073a 0x12a400e806900ca) (w 0x89401781fd17aa 0x7600180011702 0x7f45ea839d1175 0x1960018001044a)) (q (w 0x19400e839d17d5 0xc00081fd17aa 0xe74202401d844a 0x40fe8bd500cb) (w 0x76112801d0006 0x4216838103dd 0xbc11283090006 0x7415e8265036e))) (q (q (w 0x2bdc59d81f480d3 0x2844428862702f2 0x9741298bd50952 0xe04115802f04ca) (w 0xb04034814d057a 0x4840018001003a 0x22ec59d84b080d3 0x7415e825d00d2)) (q (w 0x76001800117aa 0xc340ea84ab02c5 0xc00084ed0a4a 0x189c6004069844a) (w 0x26a4387864f09c2 0x314409086f50ce2 0x740fe8381005e 0xc0008cb91702)))) (q (q (q (w 0x31d427b8a6e80eb 0x745ea8075061a 0xc00082251096 0x85c4828a5c80eb) (w 0x3fc017855f04f2 0x5463a8c0109ae 0x315457b830d0022 0x2dd4300863f1176)) (q (w 0x220c4258cb900ea 0x74090822517aa 0x7600180011702 0x30040678627005d) (w 0x7bc0e4802e80eb 0x94c13281b706d2 0xc24425840516ea 0xc0008bd5003a))) (q (q (w 0x7f4202401d844a 0x45ea88031526 0x21ec49a40c18006 0xc00081fd02b3) (w 0x89400e85ff044a 0x94c085803a82c7 0x219c0a181b716ea 0x742ff80030002)) (q (w 0x58c0d182250612 0x2f54032822503de 0xda411280030002 0x1a45ba4065844a) (w 0x2c0a034c0030002 0x741128bd5073a 0x7603480030002 0x31d41ec889505ad))))) (q (q (q (q (w 0xec4b98437012a 0x22ec1d383b709ee 0x18fc3008af70872 0x51c15f825d005e) (w 0x1945c08069003a 0x76001800117aa 0x2bc0bb82b91349 0x8945ea825d14d2)) (q (w 0x19644180030002 0x2bdc2cb80b70075 0x540058c75028e 0x101430088bb0022) (w 0xbc15f888317aa 0x89403280030002 0x157405c810e80d3 0x18ec33085cb112a))) (q (q (w 0x330405b8603078a 0x13842e240b986ce 0x2e61b380b90d12 0x74c1ac807f0d69) (w 0x156c40b827512a2 0x32b43a2855f04ae 0x193c3388925165e 0x2e4348870f0ee6)) (q (w 0x1fe0818225005e 0x1a1c37a88450dd5 0xec016831700fe 0xafc5c08147029a) (w 0x1fe29383d9005e 0x1044249838919a9 0xec05b85ff0182 0xc000802f17aa)))) (q (q (q (w 0x7429284a30a4e 0x7bc11281130612 0x89c271807f005a 0x1a6032822500d2) (w 0x1fe56981f11251 0x153c0018001120e 0x1e0403f8abc8173 0x138c4b9854f0172)) (q (w 0x1940018001057a 0x1fe034801d044a 0x5341fa83770b8d 0x10143008015028e) (w 0xafc03482db00fe 0x41128bd500ca 0x11a032c8830006 0x121429481170666))) (q (q (w 0x6e425281e50fda 0x74032886703fa 0x2f3200ec0030002 0x11e00e85210666) (w 0x19600e85211799 0x1a61fa831f1269 0xd9c2e1407f844a 0xc2408982290bfe)) (q (w 0x100c055808a8173 0x57401d80b9029e 0xfc02a80530206 0x894017822100fe) (w 0xaa41578065060a 0x14843e187ed053a 0xfe0018001003a 0xc000823f17cd))))))) (q (q (q (q (q (q (w 0x8a203fc01d056a 0x1fc08981ef1052 0xabc1448305064a 0x14843f683d9053a) (w 0x11c0018001003a 0x19403482250346 0x290201fc03f044a 0xfe01f801d0a42)) (q (w 0xbc06b896f0075 0x22ec57b8c750c7e 0x29b4057883318aa 0xabc156822516a2) (w 0x741ec829d0552 0xfe01f82c304a6 0x1a34023c8a70865 0x51c34e868b06a6))) (q (q (w 0x164c43685df044a 0xa240fa81a304de 0x2be45a8802f042e 0x4156803f10a6) (w 0xec00e82a90006 0x17fc02a893480cb 0x164c43685df00ca 0xa240fa81a304de)) (q (w 0x740018001044a 0x19601782170076 0x20c40a889ff1269 0xb3c27d87e114d6) (w 0x290447784890a3a 0x19401181f30332 0x2be45a88225055e 0xfc4298a690552)))) (q (q (q (w 0xc000801d055a 0x11c38540238a9e 0x11e384871b06a6 0x89414e802303de) (w 0x8e00e803f10a6 0x23bc0cc851d1275 0x105c0d181f51482 0xc2434386eb019e)) (q (w 0xa7401186ef008a 0x29a411282a915f2 0x74156803f10a6 0x8e2a780030002) (w 0x3241e983530ff1 0x4ac05b86270ce2 0x28740a383170cc2 0x199c114867b0cd2))) (q (q (w 0x11c414e82af0046 0x214c57c8b51044a 0xc00082ad007e 0xbc01d801d0552) (w 0x17fc52281b68047 0x19450e829080cb 0xec5a880a1012a 0x1a4466804680d3)) (q (w 0x7e40bc81f70346 0xbc14e82890046 0xab401f885315f2 0x7415480030002) (w 0x1a446681ef044a 0x7e40bc829d0512 0xbc01181f70346 0xab401f885315f2))))) (q (q (q (q (w 0x4112801d0552 0x26d432140478006 0xc2434386eb143a 0x7dc0d18047008a) (w 0xabc144803b0046 0xaa457c8225053a 0x74156803f10a6 0x207a011c0030002)) (q (w 0xec06b8951102a 0x286c63a802f060a 0x22ec57b84051066 0x80415b8bcb18aa) (w 0xc0008023040a 0xaa415782ad0512 0x3282011c01d053a 0xadc01d8bb30876))) (q (q (w 0x1014017802317d6 0xc00082050402 0xfe00e82a9055a 0x18442a68ca312a1) (w 0xa240178217007e 0x10141578c55056e 0xc00082050402 0xfe00e82a9055a)) (q (w 0x68c1b380d718e5 0x12c401d8c75170e 0xabc62a822503d6 0xab457c802317d6) (w 0x4017801d0552 0xfc01782170006 0x5e4660889c808f 0x26042918b991156)))) (q (q (q (w 0xabc14480030002 0xfc011801d053a 0x1a40ca802f042e 0x7414e84b717ce) (w 0x51c13182250046 0x401f804716a2 0x26240ad40478006 0x44cc81f5147e)) (q (w 0x7414e82ad0006 0x176401d40698046 0x21ec187841e80ff 0xc40d881cd08fa) (w 0x9541bf86130a72 0x25444e8be902a6 0x19401d884f06d6 0x1354164807f0bfe))) (q (q (w 0x250443688110c1a 0x16442c9858f0f7a 0xa7414484fd12a2 0x102421e8217007e) (w 0xbc06680030002 0x11c11282ad080a 0xc6011801d0552 0xdfc0d481a10c21)) (q (w 0x61c29c86130aa2 0x63414484fd02a6 0x334204843d042e 0xaa41568405005e) (w 0xc406980d50046 0x7415782250452 0x213c29c407f808e 0x5540d485ed0aa2)))))) (q (q (q (q (q (w 0x1fc12888cd0b0e 0x10f410b818d0512 0x8c01780cd0812 0x19404a80d301aa) (w 0xabc1148031019e 0xab40238225080a 0x1fe01f801d0552 0x22e39c85350e55)) (q (w 0x2f41fc83a708d9 0x25042ac8905117a 0x2fa42c185850afe 0x113403f822f0466) (w 0x102421e819b015e 0x8c0b7802f019a 0x22c06b81130192 0xc40678065012a))) (q (q (w 0x89420282af0452 0x7415482ad008e 0x68c0ac4065807e 0xa24308854d04de) (w 0x42ff802f042e 0x8a401880cf0006 0x740238225055e 0x135c0324031807e)) (q (w 0x10f410b803109a2 0x89401780cd0812 0xc601d8023008e 0x1bca01fc2250611) (w 0x174c23040478062 0x242c03e81790aa2 0x1a401781f500ba 0x179c37e83530de2)))) (q (q (q (w 0x6a42af8561102e 0x26144ba81a30362 0x1a1c06780470c86 0x8943808b51028e) (w 0x634100803f17ca 0x1bbc37f88bb0cce 0xc435386ed0df2 0xab414480030002)) (q (w 0x8c00e82a9055e 0x5e421e84ba8063 0x1c2c4cc81f5005e 0x8c38c871706a6) (w 0xc00082010e36 0x89415482ad15ee 0x179c00e829d0062 0x51c34485df0ac2))) (q (q (w 0xc000820116a2 0x7bc15482ad15ee 0xa7401886eb044a 0x245a00ec03b003a) (w 0x67c263402391c2 0x29b45f1822c8063 0x307a01fc265003a 0x401f82050312)) (q (w 0xe201fc01d0006 0x740018001040a 0x410280550ff6 0x7ea01cc01d0006) (w 0xe43f982f7004e 0x41028c1f0766 0x9e01f801d0006 0xecc0a38b510961))))) (q (q (q (q (w 0x740018001183e 0x40138b33004e 0xf8c00040278006 0x2142023c0030073) (w 0x25fc03780cf1866 0x13c425488650532 0xb0c1608a6d04a6 0xcf401380030002)) (q (w 0x12c2032c01d008e 0x1a6001800104c6 0x5ac03ec1010561 0x1a415e84b102da) (w 0x1940a680030002 0x19600e8047183e 0x11c19e8665004d 0x30bc60f4069803a))) (q (q (w 0x740fe812d09e2 0x40328201008e 0x33c624407f8006 0xa2414b806f0846) (w 0x25fc0fe812d067a 0x74017802700fe 0xc00080650402 0x1afc08d408b808e)) (q (w 0x1bc1258c310126 0x22d404582bf0202 0xe9c3f083bb0076 0xcf41c78c1f0242) (w 0x25fc0fe84f10036 0xc000806500fe 0xbc013801d008e 0x85c566899c8117)))) (q (q (q (w 0xa8c03780a1087a 0x135c5d6899b0076 0x13c419e802709f6 0x19410081fd025a) (w 0x1fc4bf80030002 0xbc00e8047072a 0x1e92049c08b0a9e 0x18641bf843d0906)) (q (w 0x24144a8828f0a86 0x157c0a9817f102e 0x267406780690496 0x4b41138393042e) (w 0xbc1ca807f12fe 0x11bc16e84b30a9e 0x1940fe82010126 0x12a445a80030002))) (q (q (w 0x74023833d004e 0x1a6080806e804f 0x307c5c082bf004e 0x19400e81fd09e2) (w 0x9e02380030002 0x22c01382b70871 0x740238c1f00ca 0x323c03a806e804f)) (q (w 0x1f400e833d0122 0x20ac0a388b50766 0x415b814f029a 0x7642788c1f0006) (w 0x307c21c801d004e 0x9f44ce4047803a 0x19601381a3042e 0x534415802f00d2))))))))) (q (q (q (q (q (q (q (q (w 0x291c0a383b30952 0x11c5c080270036 0xcf40018001183e 0x7645344047803a) (w 0x2e7c01382c30582 0x1a60018001040a 0x94c0da81c90661 0x76444c8265036e)) (q (w 0x64c0018001004e 0xbc00e80690086 0x246c2c94075808e 0x9c0d1821704de) (w 0x7403480430326 0x1fe5b381a680fb 0xbc01d807d0662 0x1d411e82bd0512))) (q (q (w 0xc0008205003a 0x1d602380690086 0x4102801d00fd 0x1fe03480430006) (w 0x1ec5c5835f10c5 0x2c24098813300aa 0x5e42c981f90b7a 0x2334594824104de)) (q (w 0x1fc19882b1042e 0xbc1ea803b012a 0x9c0d1828903b2 0x64c0018001040a) (w 0x74372813f039e 0x10c03a803f036e 0x131203ac04700d2 0x22645ea825d092e)))) (q (q (q (w 0x4023820500ea 0x2262023c0270006 0x40ec81dd09f2 0x1d602380270006) (w 0x4044bf898500dd 0xaf41618289029a 0x9c0d180030002 0x307c1dd88b50076)) (q (w 0x19a045c01d008e 0xecc033c7f315ca 0xa5c4bf806f130a 0x9c0d18289054e) (w 0x307c1dd88b50076 0xeca049c01d008e 0x307c161808b028e 0x1f8c36e408b803a))) (q (q (w 0xe8c46682ed02f2 0x1b940db809507aa 0x16f401d807d007e 0xcc410b826f0b26) (w 0x64c15e828900fe 0x1a403a8043047a 0x68c00e80030002 0xbc02383a7004e)) (q (w 0xecc3a2897e807f 0x144401b806f029a 0x13c412e81d9036a 0x6c01d808b04a6) (w 0x401f8c1f067a 0xbc013801d0006 0x25fc03283b2806f 0xcf4017814d028e))))) (q (q (q (q (w 0x307c01d83bb04d6 0x401b8205008e 0x220201fc01d0006 0x261429d83b301ee) (w 0xa9c049897f14a2 0x1bc01f82bf0512 0x80457781f10346 0x1f840fe84f1004e)) (q (w 0x22d401d801b071e 0x8140238c1f0776 0x740018001006e 0xa5c0808a46807f) (w 0x307c00d8aef007e 0xdc102820103fa 0xc000801d004e 0x24400dc6c30007))) (q (q (w 0x9e0018c8a803b 0x28400d40378192 0x10e00185d4807f 0x10ba018c2050061) (w 0xc28b40478006 0x1a600184bc80cb 0x1452037c0030a25 0xc31440758006)) (q (w 0x1fe00189c280fb 0x14ba045c0030f6d 0xc31740938006 0x2de00189ae815f) (w 0x18c205cc0030fad 0xc31a40bd8006 0x33600188568183 0x18ca07bc0030995)))) (q (q (q (w 0xc3df41018006 0x42e001856c8207 0x11ca087c0031379 0xc35841138006) (w 0x46e0018576822f 0x1092096c0030429 0xc62341318006 0x54600186d88267)) (q (w 0x2102044c0030111 0xc25041538006 0x5660018bd682ab 0xc6a0adc00303c5) (w 0xc08641638006 0x5de001864c821b 0xc1a0c7c0030cdd 0xc4c941938006))) (q (q (w 0x6660018ada832b 0xf220cdc0030bd5 0xc282419d8006 0x686001837c833f) (w 0x11d20d2c00303c1 0xc55541a78006 0xe00181da8357 0x39a0d7c34f0f01)) (q (w 0x204405741b1827e 0xf945a980b8836f 0xa4c08982728373 0x186a089c0d707ca) (w 0x70c4ea41c594ce 0x305a024c0070092 0x253a0e1c0bd087a 0x71e34c869b117e)))))) (q (q (q (q (q (w 0x1baa0e4c14f0951 0x73e38c87171726 0x1fa0e9c3d900f9 0x85c0cf41d5842e) (w 0x75e06b8154833f 0xe9c333887d0e09 0x68c08641db8dee 0xd6c112870083bb)) (q (w 0x208444b831683bf 0xb437581d707b2 0x1bd405c85bd05ea 0x199c1d386ef0df6) (w 0x7860ef86f70076 0x7841dd82911065 0x1a1a0f1c1df0dee 0xb4375899d15aa))) (q (q (w 0x78433380b910da 0x7860f181df0dee 0x10dc06681470d0d 0xe841af83d10192) (w 0x1bec37787e107e6 0x2e42de82f50dea 0x1bda0f1c03b074e 0x199c1d381e310fa)) (q (w 0x225a0f1c1e10e0a 0x3241cb41e587e6 0x79437a83e502aa 0x76c3f083bb062e) (w 0x1bbc37d81e3011a 0xec0f087050cce 0xeec559801a83b7 0x215405741e18d0e)))) (q (q (q (w 0x5043ab41e385ea 0xa0a0a0c1db03c2 0x47c03680870472 0xa6c1c281db01de) (w 0xe9c0e981db115a 0x472043c1410dee 0xffc1fd8377066e 0x29ac1de83b5107e)) (q (w 0x1bbc37d80ef010e 0x374094408783b6 0x27c03e81250a72 0x2e443681e30132) (w 0x1bb435386f90076 0x1a1c0a086f7074e 0x21e04380998dea 0x1d5a077c1410871))) (q (q (w 0x324099411d829a 0x5ac0da84b0823f 0x74e49e8768824b 0x2fc12d82610029) (w 0x7862118666817f 0x1bec07680770d51 0x76c1ff82dd004a 0x305445640258632)) (q (w 0x45c23b89570a16 0x18344aa8a89060a 0x1f405780b707b2 0x76c1d386fd1216) (w 0xdec37f81410dee 0x9637d86ef004a 0x11da076c14109e9 0x1bf448581c30626))))) (q (q (q (q (w 0x1c0420d848d0dfe 0x1be416f854b10fe 0x1bfc27e86ef0dda 0x1a1c4f5887e83cb) (w 0x2a7422d805505e2 0x25ec23186fd1216 0x9445686cd0dd6 0xba407683850e02)) (q (w 0x1be4378837b03ca 0xf640ed86ed0d4e 0x255405785e7065e 0xec05c886d016e) (w 0x1bbc37d8a6b0c86 0x1bd403e83e709fa 0xe9c0a086f70bba 0x7960a086f706a2))) (q (q (w 0x28dc4d9836307dd 0xe9c37686f90dfa 0x29ac19781db0212 0x7a637d86ef0076) (w 0x42a0f5c3c10645 0xfbc085c3630706 0x1c041c581eb1216 0x1c140f486f101da)) (q (w 0x1bb437c803b03ca 0x76c08486fb0dde 0x1bdc1d3807d065e 0x3b605788550282) (w 0x55a084c1410d79 0x14a44558099027a 0x76c20786ef054a 0x3b417182dd077e)))) (q (q (q (w 0x8c423240998282 0x86c07084d3021e 0x3845c780a481c3 0x167443f86170aae) (w 0xd9c1c883db003e 0x183442a807d03c6 0x7e05c886d015e 0x1bd41fe81090de1)) (q (w 0x2cc04c86eb003e 0x1be41d3803b077e 0xb740a086f70dda 0x3b4382832b05c6) (w 0x1bd401283e8803f 0x50437b83a70bba 0xefa00fc01f0d9a 0x3b417182dd0282))) (q (q (w 0x9604381db0292 0xf9c1d18a9f0251 0xff41a1870505d6 0x1be41a886f10632) (w 0x1a1c19586ed0d4e 0x1f407680250dd6 0x2e443680af10aa 0x50437b83a70076)) (q (w 0x21c0d086f4810f 0x9601286eb0d0e 0x1b445c486410275 0xefc09e80e715f6) (w 0xb740a086f703b6 0x940f380ed05c6 0x8dc110401f803e 0x19141f081d6804b))))))) (q (q (q (q (q (q (w 0x21e31c86510c9e 0x94204cc0f5132d 0x2dbc3a440a5836e 0x175c02381848167) (w 0x51449a40e18b7a 0x3b61f28bdc81cf 0x4cc0aa850f0331 0x2da084c21706ce)) (q (w 0x2e1a087c5fd10d6 0x5d43bd83ad02c6 0x4f632a817302de 0x104c01681d708cd) (w 0xb843b68c0d0cea 0x5061ec82e705ca 0x264414a81b30385 0x2dc4aa810f091a))) (q (q (w 0x1b6c3c74157887a 0x45e4878b02ae 0x844127818302fe 0x1c54049807f0b0e) (w 0x113c1fb867503aa 0x1b2c5c38453088a 0xf640b9816f02ea 0x85c4f9871482ff)) (q (w 0x5fc20a807f041a 0xbc12982e705ca 0x13ec1328655012a 0x2d520bfc45508a2) (w 0x1e3c3c580b7087a 0x4f43a589d3063e 0x5d401786cb170e 0x4f6182817302de)))) (q (q (q (w 0x2c0c0ea819d0e29 0x4f421a8147056a 0x195404a817f149e 0x13ec12982e704ca) (w 0x5d4017845508a2 0x2c0a09ec17302de 0x10d40a382b5033a 0x2545f481410e2a)) (q (w 0x161c132813d0caa 0x94c37d803b0126 0xbc22a845109f6 0x4f60b9816f02ea) (w 0x1db40eb802d0e29 0x214c16b83d907ea 0xec01782e1027a 0x5060f1876c827b))) (q (q (w 0xbea0bfc3f510a5 0x123421e8477060a 0x274c510878f0f16 0x2dc0b189550e96) (w 0x2540a0817f0d96 0x4f41d383bb0caa 0xbc5c3803b0df6 0x5bc170844f02ea)) (q (w 0x2c4209ec2e502e6 0x4f609e877b13a6 0x2e20a0c48d0385 0x1f6c058416f98a6) (w 0x4ac34d40b180e6 0x5d6286826e82e7 0x230a0bfc11b0001 0x5ba0c2c37505be))))) (q (q (q (q (w 0x2b20ccc35f011a 0xdd20cec0730fb6 0xde20d0c2e30632 0xca20d9c073063e) (w 0x6cc03981a1030a 0x62c3f486aa830b 0x217c0ae8ac30002 0xb4455d80190126)) (q (w 0x2a40c283210366 0x2c6058819d00e6 0x61601d82eb0331 0xd0a0ccc1ad02a5) (w 0x562058c0b1030a 0x60c5d1418590be 0x6c34c86870d12 0x20320cec0af1022))) (q (q (w 0x26c457c41a184c2 0x4f400a41b3827a 0x4609e8010802b 0x2692005c13d0015) (w 0x4f453541b7827a 0x76e09e861c83af 0x2d0a0f2c13d15e9 0x4f45d841e9827a)) (q (w 0x7be09e8bbc83d7 0x2bba0f8c13d0af5 0x4f444441f3827a 0x82609e825e83f3) (w 0x29a2108c13d11a5 0x4f44674213827a 0x86609e8758842b 0xd3210dc13d11f1)))) (q (q (q (w 0x4f44d1421f827a 0x8ae09e84268453 0x297a116c13d1501 0x4f42f1422f827a) (w 0x8ce09e882e8463 0x291a11bc13d06f5 0x4f42b54239827a 0x2fe09e80be8477)) (q (w 0x81409ec0030001 0x312a11ec7110efe 0x34c2fb85390516 0x6040cf821701aa) (w 0x21e400040d382f6 0x217c000877f1212 0x8f459980d58126 0x1c4406a8a3b0e22))) (q (q (w 0x4e206ac1bf047a 0x25340bc824f011a 0x5ee37b80af1022 0x694478802913fd) (w 0x3e458f87691196 0x32413482ef01d2 0x5ec55c8780834b 0x2afa0bdc1a501aa)) (q (w 0x5ec40281a581aa 0x6fc01881ae837f 0x5ee0bd88050e92 0x7ec0d18c2508f5) (w 0xec04a824f02f2 0x2bc05b881112aa 0x50c32886f711ca 0x6be3bf805502f6)))))) (q (q (q (q (q (w 0x1c440dfc1d5005d 0x1bdc01d802d012a 0x5ee0bd81430ca2 0x5ec0d782050921) (w 0x99c06a417b80aa 0x24b20bdc17b126a 0x25220d7c02d01aa 0x206a0fdcbd5197a)) (q (w 0x6bc41e81fb1096 0x24c2a6802f042e 0xb45ba871101aa 0x5ec12986f703ce) (w 0x68c5578250835f 0x1534064826f123a 0x2bc04981331022 0x1bdc3888293042e))) (q (q (w 0x4fc33981af0f0a 0x232a0fdc1e7107a 0x5040ab81a314fe 0x8b4102877d0f02) (w 0x1de40fd82690432 0x19cc0d787850efe 0x194412a8257027e 0x20f40bd86f70286)) (q (w 0x28520abc02f03ce 0x94c5e7881b052e 0x6940ab833b02f6 0x2caa0abc1570676) (w 0xd9c3b480f90132 0x1d24176816f06be 0x68c47281c2834b 0x1df40d2887b16ce)))) (q (q (q (w 0xec04a82010efe 0x5ac09f8bd50562 0x1bdc0ab816d035e 0x55e01781430ca2) (w 0xc60ab803101a9 0x27fc27d88e70271 0x206c23180550486 0x8040fe8069126a)) (q (w 0x22c30282c3057e 0x55c018878111ca 0xc60bd8253035e 0x1bda00ec01d0ca1) (w 0x1a605c886d0736 0xc601881578d26 0x1a2c4e28b7b16ed 0x5b634486250d26))) (q (q (w 0x5ee10280550921 0x6ca0d2cbaf0171 0x65e102819714fa 0x118426a82490e45) (w 0x2bc42a85e70c1a 0xbc16482cb058a 0x3fa0d7c6ed0e62 0x84207fc3d300ee)) (q (w 0x7042b389471012 0x7660ec81f28367 0x25a20b5c16b137d 0x2c8a0fdc9e30bba) (w 0x24ca108c07d07c2 0xb1c19f4219893a 0x8f6532875e845b 0x77210cc2190451))))) (q (q (q (q (w 0x7760178aa5087a 0x1e0409786c70111 0x39e073812e8453 0x8fe07980370d39) (w 0x2682120c5df0e01 0x32c44d0424384f2 0x1d4405c886d057e 0x960128221046a)) (q (w 0x179211accb11269 0x944093845d030e 0x88405089e5044e 0x8343c686c10e02) (w 0x1c6c0d4843d0ec6 0x2f43de80b910da 0x1e6c08b80af1022 0x16043d083d7060a))) (q (q (w 0x4437869d035e 0x2aec3cd811718de 0x1e84004800f002e 0xf5c182802f0b02) (w 0x96012823f00f2 0x1e6c5fb85f1079d 0x1d424a84db0aa6 0x63453b828900ca)) (q (w 0x1e343608c570396 0x1ea4000808b0c46 0x19605e87bd0f42 0xa640c3c1dd0f35) (w 0x1e84017800f00ca 0x61a032c23f0b02 0x17d20c3c7a1060a 0x21b43de844900be)))) (q (q (q (w 0x1e6c21e80b9017a 0xa6c0fa867b02f2 0x634100818704ee 0x21bc4e2869d18ae) (w 0x1b04256895b00ca 0x2400780171576 0x1c0449f83d9107e 0x9410e83d7060a)) (q (w 0x1e411f85810f42 0x21202fc1af005e 0x1e4004800f002e 0x70405c886d186a) (w 0x1e40078b2b0e02 0xfc34e4065847e 0x12cc0328a40810b 0x3c595883f14b6))) (q (q (w 0x17c3b1823f00f2 0x20d436f4065804a 0xb4032418d817a 0x54c3804065804a) (w 0x68c36a80010f36 0x6a611f8065050e 0x40e08182490749 0x40c17583431455)) (q (w 0xf5c3b1835f09aa 0x4342de8905060a 0x1e6c21e80b9016e 0xbc0d487a10e02) (w 0x8fc03282870346 0x1cc43786ac8207 0xe00187a08353 0x21bc34e803f0e01)))))))) (q (q (q (q (w 0x7763b18073047e 0x2402b89290d59 0x8a2110c1dd001e 0x6a418f89c1072e) (w 0x1d8c039823f0442 0x331c00180008353 0x6a438d81dd001e 0x4637818c8007)) (q (w 0x6a611f80030b02 0x23448981790149 0x1604007886f00aa 0x85c0d4823f0006) (w 0x1c6a052c02f0e36 0x20432d8091037e 0x8fc001802500f6 0x2d42040c0a50d3a))) (q (q (w 0x315c1008bd5022a 0x20c04082531966 0x94001823f00f6 0x29405540258352) (w 0x2564117407b804a 0x94c03d8149132a 0x9404681d50352 0x1c6a012c71b005e)) (q (w 0x1a74012867b02ee 0x61a012c701014a 0x24fc2c0805f14f6 0x9411f800307ae) (w 0x24fc53d810280bf 0x8fc02f82830006 0x90c2734003804a 0x1d4411f893f071a)))) (q (q (q (w 0x87403280790006 0x1c02012c23f0506 0x1a7409687630142 0x62a02fc0030ea2) (w 0x17c05e88350d0a 0x17c500800080bf 0x17e11f8003001e 0x21b43b182410d39)) (q (w 0x39c0b7407b8172 0xc3b1835f1456 0x17c039823f026a 0x2143b1405f80f6) (w 0x19453d87011232 0x96012805f00f2 0xaea02fc43d0f41 0x26da032c1f5197a))) (q (w 0x20600180170466 0x21b400182350ea1 0x9604080250172 0x1e02040c0a71381) (w 0x941ec87d511c6 0x41c08101ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,1080984320984899696),(2,14499438098204019736582),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,1053922586415644778),(13,253974),(14,1008889885857603615),(15,14563565622),(17,9298244482926204231836),(18,131956093378672),(19,253978),(21,4766859013517517274544288597885006),(22,2072763),(23,114),(24,128657894269024),(27,1269791),(28,16174628910),(29,86),(31,5838921759),(33,6107160605),(34,11745353782),(35,193520556802136),(36,129204361617547),(37,129206509101195),(47,8855491060922825105507),(50,777481961752963220729441509426),(51,68010120971495980777275534),(52,15033171999),(55,1711436585663037500),(58,1711436585662906428),(59,120960977551507),(61,16107421808),(62,6510313560),(63,30790016974870),(64,87421510426771),(65,8855153311843842130013),(67,554663030919910800977254080536),(68,66196141802114400809312278),(69,413),(71,8458391237142673787398800298926106),(73,432),(76,102816082550923),(87,420),(88,14161666199),(89,1008919576429928526),(91,416),(92,428),(94,424),(95,6346400621419172102291),(96,481935743771099215),(99,7969844721339317092505),(101,16174686254),(102,2080587798),(105,19109822904843713711790809726998298653),(106,1085496168090648672),(108,117570471175457090184601610),(112,1062220261596219708961398120503),(113,1085497817961980074),(117,986375740105891990),(118,104576695600647841765367834),(119,123705796485174),(123,940939013525403965817992208413),(126,1053962721006289067),(127,66499000662538279307149450),(128,4243215057748501389391),(130,8855279415932480438384),(132,37783175023969513712836634),(133,517967839459205205),(134,58830449360938),(135,563012083009683516),(136,111830250518345513156714546),(137,940939013525403961419945697309),(139,517972787932512298),(140,113812004266123),(141,6912663599),(142,15100780598),(143,698121168188039223),(145,896306371617738378730550288463),(146,102816149790893),(147,157232243359766),(148,19193389082),(149,19193389078),(151,1080947480969535511),(152,34760565381070958293868591),(153,517946946456313882),(158,11677818939),(160,4612203994514123972650),(165,1085491218274975904),(168,14020088505352482938909),(169,56628540203050),(170,517964540790104090),(171,15033679968),(172,166041960792111),(173,517946396431958042),(174,873792345753075846),(175,873796743799586950),(176,124804368777350),(177,463919145969901590),(178,873791246241448070),(179,873793445264703622),(180,873797843311214726),(181,129204428857517),(182,1008902534402097182),(183,47834259308566),(185,1288158146892480534),(186,94905289052747901348233258),(189,132505044115615),(190,2089335797133173826439968242941962),(191,11677786167),(194,238059972411439),(196,1843353),(198,1425450),(199,8080367511959618904086),(200,108816532138533191588528198),(201,48384350666774),(202,1135020366264803416),(203,132502896484505),(204,481941788937347119),(205,113255536386074),(206,837756399827410966),(207,4243233054552609906714),(208,132502493855897),(210,5302206534),(211,3948067150369521066031),(213,396171038152048014044487172118),(215,67),(216,96217939026059),(217,1058448728514576526),(219,139103321997472),(220,4612167953620597448730),(222,1085496717980688557),(225,517973337956999210),(226,37782326473739374294351901),(227,896339316432751875460639875102),(228,1013398430535639063),(229,1053937981860438154),(230,1053944578930204810),(231,108207494769468566795665455),(233,8265123215508995792923),(235,119310703411353),(236,103915929821352),(237,98968060395688),(239,16979337270),(240,1288115259294793759),(241,517963990832963606),(242,98967926202503),(244,6899879516919020281999),(245,98967926202510),(247,851283145722814632),(248,123708078555293),(249,98967590625448),(252,1013431426891710658),(253,9298240000215686586459),(260,101716369694873),(264,8855419053355559485469),(265,101716638163116),(266,15101083805),(268,9335137998015014060238),(269,101716369547399),(271,1085496716705767618),(273,12081062034),(274,2072817),(277,1013431426086076558),(278,6774572423133676802713414434701318),(280,103366106898592),(281,123709756555424),(283,8670956122272788218050),(284,12617867424),(285,123708749922464),(286,123155503693913),(290,131947905277991),(291,1013431425616298014),(326,11437445226701466755094),(335,8670987648569691291822),(336,1139513522210095258),(341,129205704024239),(355,247615514018881117781284241414),(377,1468220762757849094),(382,8301962670360719736984),(385,1747451637511389250),(394,12175328513094859710491),(395,10604445719),(398,129207784661197),(403,3691241495),(404,1053962173263995018),(406,1058448727440834699),(420,103371459332523132141101078),(426,129207784562827),(430,9335137998015013798062),(434,11585037196439035723823),(441,76170997623352613364146330),(451,8634062628074497917066),(459,123705729695894),(463,12618036865563303231567),(465,1540279456911376406),(469,1058448728514551943),(476,12765583798203610259485),(481,1558296054712647754),(486,12765561280206010277917),(502,8634062628076712738963),(504,6644457523),(518,1139543208419901470),(524,12618009843415447429145),(525,3187019),(526,1932097570147131417),(528,12765628834750780792858),(541,111829881547431942942285874),(544,194621209395299),(545,581900130410798836606309752970),(596,83566574952471),(600,96768768688296),(601,1135039063399170220),(604,15034073142),(620,8634071641874379636930),(622,1801504180029521972),(624,8043618172539943247899),(652,8634062628076712550547),(671,122407096840672632358789126),(674,16106922038),(676,14698438810),(677,9298244509316899504322),(678,3547451),(679,227),(696,222108463186019),(702,5903674258397220945966),(704,1058466323049865370),(707,3547447),(709,121509928083654),(714,113813010899103),(715,711649014735487006),(716,3285347),(717,284756435391235138334423597062),(719,80273610948710),(721,1080944184179867760),(722,123314123386405015691821122),(723,842260551895662620),(725,932333094467477639),(727,3514703),(730,932341341542932614),(734,3514711),(740,3514715),(742,1085496717980950733),(747,3514721),(750,68725987041368),(751,157236001693727),(755,3449191),(756,8633918497494601515146),(763,481918149437308975),(766,14020088508102268911676),(773,103371200875429273300230166),(774,3449203),(778,16174620832),(781,11585118278274758623261),(783,15100805213),(786,1008910232930467870),(789,940906974040123966614305194044),(790,563013732344275036),(817,1053965465825337440),(843,981886976972283931),(850,139100771729578),(852,80273610948662),(853,837749804301860922),(854,1053958323832209555),(855,927821796849270862),(859,981864992377716826),(861,103367400792108542871592982),(863,14698537165),(867,1080987066072694873),(869,1135006073687965820),(871,16107962422),(874,1058448728716075162),(880,53332287078425),(884,1597518),(915,9298212975316300472413),(941,24832065637),(947,932341340871843987),(949,916146359275120907338318757918),(984,708174244883328355722165223446),(986,15772237994),(988,16106963041),(989,131951999328286),(990,3481959),(992,986403780672577695),(994,7707939638875323974224144726057020),(996,131957099675745),(997,113813010735243),(998,3547423),(1001,131956025860186),(1002,8855419025868775497821),(1005,13892771975),(1006,131953878376506),(1007,166033168457775),(1011,1288115261442277407),(1013,15975718124231762239518),(1016,139104596893867),(1025,12148007069),(1026,932341340871843994),(1027,80273610948694),(1028,102816485294234),(1032,3449143),(1033,132506923385005),(1035,3416379),(1039,12765664862997775466522),(1042,15906218144),(1043,747746009309096012116107059239),(1046,16175169737),(1049,139103322202272),(1050,3481903),(1051,28521652262),(1052,139100771664026),(1055,120410617782426),(1059,8892389088408294899742),(1060,76170591763467142023053466),(1066,3449175),(1068,123623216985055448724135946),(1070,932332544376094855),(1071,3547439),(1074,96218878574749),(1076,797233351916003358),(1077,3416445),(1078,3514655),(1079,932341340804694166),(1080,16174669993),(1082,932347937941610635),(1083,96218677174414),(1084,123151745146919),(1085,932341891634380959),(1086,68725987016733),(1088,788217906391629963),(1090,986376289995923603),(1091,1013412731167121555),(1094,986391133402873998),(1095,1585335794821431325),(1096,842260551895662682),(1097,1585335794821455960),(1099,15101296799),(1100,132503769120943),(1103,3416411),(1104,12550840480),(1105,896306371543924372040243961903),(1113,132502762291357),(1115,70730204160226477888061574),(1117,98967590600758),(1119,8633787858466026315806),(1120,1053944575104409658),(1123,8855491084563197567006),(1124,837755300987322429),(1125,1135030266030686301),(1128,7600851288121295487110),(1131,856717075553724774155067023386),(1132,11437814574651831443511),(1134,13355960682153647882282),(1140,119852807610407),(1141,20268302374),(1142,932356186829086879),(1144,932333094467453063),(1146,1135037413930401964),(1147,113809588076679),(1151,12148146336),(1156,1360145915297783846),(1157,128650578780214),(1158,788217356300263559),(1159,113810661818503),(1162,16175136943),(1164,990912328639144095),(1168,129207784136843),(1169,13208332681418425950255),(1171,1058466322848465038),(1172,129207314800782),(1173,11745435808),(1178,16107962574),(1183,990912328639144083),(1184,3481963),(1190,8633913992245169840270),(1194,3416427),(1198,102815948423322),(1203,131955221282874),(1208,129207314800838),(1211,1053962173465329862),(1214,563003285842837578),(1216,9335151511563212128460),(1219,8634067138824843673804),(1223,132506990739625),(1224,13356005721448725102666),(1227,102816082509963),(1228,1053956124741828779),(1232,131956428636239),(1236,981868287690530839),(1237,1058449279075868826),(1238,139100570247325),(1244,14161445043),(1245,932332544376094859),(1254,11142315362309506523183),(1255,1049437680767467574),(1256,986375739837407374),(1258,96218677100678),(1259,113260302065807),(1260,9298240006267967348906),(1263,15101264031),(1267,828746454143238233),(1268,1058466322848481474),(1270,1058466322848080019),(1271,15100805209),(1274,102816283877533),(1277,981886983818403975),(1279,113812742463647),(1283,1139531665762771132),(1285,11812470845),(1287,10737918009),(1289,8670987648019868237962),(1291,120410080493714),(1298,66195846802871445708161179),(1301,1080977167783485511),(1303,113811198918815),(1306,765690008891220007),(1317,102815746965650),(1320,129207717552333),(1321,15101288605),(1322,130306826453197),(1324,9298240006267967332527),(1325,129205167038618),(1329,139100368928921),(1337,139104060407965),(1339,103366643843242),(1345,1049442628838744237),(1348,14564319434),(1349,1135039612953886923),(1352,8670987639222433071242),(1354,1085495615113519277),(1357,109411608748178),(1360,15637733510),(1366,16175169711),(1368,131956429013022),(1373,873796744135131270),(1377,7637740263871517638790),(1378,113812541137055),(1383,9298167934925336166493),(1387,111829918476942290041921591),(1390,11437499272096421175334),(1392,76171182131347188388020378),(1394,10201784459),(1398,12766061192959392145434),(1405,788217906391621767),(1406,113262180704314),(1408,113260301787166),(1410,131955221053470),(1411,842260551761551502),(1419,1139539913509036205),(1421,131951865110556),(1422,1135026963334570077),(1423,8264857502583775559738),(1424,1080977170065604742),(1427,833262699832230047),(1429,8634062630277010899082),(1432,132503232192566),(1439,113259899002904),(1442,71032730812578761746538634),(1443,752189109372567687),(1444,1058470170803527855),(1445,131957099675727),(1446,9298172442926029996188),(1447,846772948690010255),(1451,96768768532615),(1453,132503836164269),(1455,123159128031262),(1459,16174678185),(1462,134155989614761),(1463,927825092632322126),(1464,1053965468308422745),(1469,101716369588254),(1471,8634058125027780444298),(1475,98967590600806),(1483,128104917229738),(1485,1139543211708489904),(1490,114852565058373786857340957),(1492,932341339932188702),(1493,113811198763143),(1494,9298240006267967209642),(1500,129207314800775),(1501,16980517037),(1503,103366643605651),(1508,1062978719843836079),(1514,12617900201),(1516,7342856270845887489854323978526750),(1518,12765664863547799822362),(1519,927828390495969310),(1520,7158178969948368552070),(1523,8560302681626110263457),(1525,1053941280395296874),(1527,927840490828922958),(1528,113254932537383),(1529,1630433370859986986),(1530,1288149350664855583),(1538,108202661326189092844003375),(1539,1053900590612340775),(1540,166041959751727),(1541,123705729695886),(1545,932341341542989959),(1548,1058466873409659027),(1552,1360219036377866287),(1553,711652309847171095),(1563,8855419025868774957083),(1568,120960977616923),(1570,16174882992),(1578,810742502202245148),(1579,1080962878159519856),(1580,111829881506892948957519927),(1581,990912328102002771),(1589,1139544862251368629),(1594,981883686357368922),(1598,1134990677303369817),(1599,139104396075183),(1606,581900130890490747562029564038),(1608,1080947480969617497),(1610,837753100084912186),(1611,702645111263797276),(1612,10552672637125332795516),(1619,981870487519322139),(1623,16174653600),(1629,1414224295265525810),(1630,1414234198319259698),(1632,981871590654828571),(1636,8670956116773820547207),(1639,102815746990234)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577747 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xba042c3670389 0x3243b9876302aa 0x20e0418081004a 0x6da048c7d5008d) (w 0xee43d840a5828e 0xd1407283050cf6 0x4437876700aa 0x20c32d80951842)) (q (w 0x1f3442f876304d2 0x1dcc05c85c90126 0x93a055c701004a 0x1c043c6824d104e) (w 0x6bc049858710be 0x8540fd878081cb 0x40728253135a 0x1dcc00b813f0ece))) (q (q (w 0x20c055808d004a 0x1e04363809081cb 0x1d9c0d5800081cf 0x19ec06b80e7028e) (w 0x234041878d01ca 0x2ac380808b0ba2 0x2ae0d780250ee6 0x2e42de8a2b0745)) (q (w 0x5c0f889a081af 0x39609f80ab0ea2 0x4bc0a389ef01ad 0x35e05580830ec6) (w 0x35c3c086c70421 0x9405580e50cf6 0x78c01740ab8106 0x1dcc3b186c7025e)))) (q (q (q (w 0xba041c083004a 0x1d8c05c85bd0692 0x1dcc0a38397011a 0x2ac38d80f1004a) (w 0x2aec1cb40258106 0x2ae0d788588107 0x5f2002c1af0009 0x6bc06c40d7835e)) (q (w 0x3960d7853e81b3 0xc0a073c1af0b49 0x6bc0694103835e 0x13602685a281a7) (w 0xdca08ac12109c1 0xac0d9412d962e 0x4be08d877c8057 0x24a0bbc11b0d31))) (q (q (w 0x1b3a0bec001030a 0x152a0c2cab10bbe 0x3c50b41878d7e 0x62e19087cb0642) (w 0x5840c58c191919 0x2e20d4c0770316 0x20dc05e41ab883a 0xa6c1188284835f)) (q (w 0x6a20dfc0e913ea 0x2b0a0d4cbb9063e 0x68c0c641c5968e 0x756374815c831b) (w 0x165c09480c90a91 0xb1a0eec0b910da 0x28440341fb8752 0x1aa40ad802e8423))))) (q (q (q (q (w 0x1f0435585490192 0x57416782d10346 0x8861a881d4843b 0x7760ae821d03b9) (w 0x201c0d2c2ed0349 0x1adc15580190616 0x7540ae818d03ba 0xa245a741d58b3e)) (q (w 0x85c064826f1816 0x8760a381a302b6 0x1aac049854d005e 0x88439681d50d52) (w 0x49a110c15d031a 0x8842cb80df0422 0x21b40ea86ab0d52 0x37e0ee86b70172))) (q (q (w 0x85c0998a0f00fd 0x1be26b806e824f 0x4ca002c0050b51 0x2eec5f541d59982) (w 0x7760a181a114c6 0x1c9c442818b0031 0x1d3c3d085ab03ba 0x50c03e835106b6)) (q (w 0xb045ad8bea8033 0x7760a181a111fe 0x2fac12d80c7057d 0x50c0d081dd040e) (w 0x663e48019074e 0x6434d803f0dfd 0x10ac5b840198ec2 0x27fc34d40c78032)))) (q (q (q (w 0x31c0c9801b05d6 0x1bfc00c8659012a 0x2543cc81630e9e 0x6432c86ff0ec2) (w 0x2a544cc40c7818e 0x5620c9c4c7172e 0x1e8411287271232 0x1a6c20c835f06b6)) (q (w 0x6ac2de885f07b2 0x1bfc05c809300fa 0x1d8406380010cb2 0x66215801916e2) (w 0xce01980350219 0x8f2063c1b50001 0xfc4128410d85da 0x1bf20acc183180a))) (q (q (w 0x6ae37886f50202 0x20dac13f037d 0x182c3a341b38366 0x2bc04a885503c6) (w 0x7f40b541ab8356 0x6fe438800082d7 0x166c09480350349 0x1f3442a832f073e)) (q (w 0x24c057807d013e 0x2d24000403582c6 0x47e144811e813f 0x23aa092c1ff0249) (w 0xea0b1c09310be 0x7dc000403f807e 0x78e2c5897683bb 0x942026c0530099)))))) (q (q (q (q (q (w 0x13449441f784da 0xc140d240038006 0x39c01a404d8076 0x260452a852281cf) (w 0x134426a84d706be 0x1d3c089866c83ff 0x8460188000840f 0x21ac44f8817040d)) (q (w 0x94c0bc8064840f 0x2bc408807f04a2 0x1dfa032c0930a9a 0x1004539407f8032) (w 0x5e45f983d282f3 0xc1408b41798802 0x1a401f8544822f 0x60c0fb815280d3))) (q (q (w 0x64e102819283ef 0x1a401f83510de2 0xc7c378422182fa 0xec18b80350112) (w 0x1a9c37c86fd0242 0x65c32186e10192 0xbc34b80cf0cce 0x9c01f80690442)) (q (w 0xec05580e6806b 0x1a5c14f86f10696 0x153c35386f901b6 0x4a437e80b910da) (w 0xfc01780b910da 0x7201ac221006a 0x19cc0bf86f7032e 0xd437b877d019e)))) (q (q (q (w 0xbca00ec02700d2 0x28404e8097000a 0xd619386ea800b 0x1e7a00ec01b003a) (w 0x294c00e40699192 0xbfc48a80568113 0x24a44b881a903f2 0x204ec18b1772)) (q (w 0x1aec38540a19132 0x8da055c7170e1e 0x1baa067c4390d7e 0xfc0f040db807e) (w 0x22406d80b910da 0x21b45fa80348113 0xd608a80b9019a 0x4ac00e83270239))) (q (q (w 0x22401a80b910da 0x1d1c1038754803b 0x8ac1a08a88806b 0x22621c843703c6) (w 0xec03280bf1845 0xbc0368205042e 0x2ee4409859700ae 0x160449480b10f76)) (q (w 0xc7c00e86890316 0x56c0d187b480af 0xbc032c31f0d12 0x15e00e80570192) (w 0x11dc2458aad0f75 0x13541af83d7060a 0x2dc4aa80af0c1a 0x2c445f86988163))))) (q (q (q (q (w 0x7434482170002 0x2fe06989088163 0x2c40d681790cc2 0x2dc4aa809310be) (w 0x1a2406486810d2a 0x122c55640b1803a 0xc144c884770d3a 0xd7c05b895507ae)) (q (w 0x183434c843d09aa 0x400e86a1015e 0x74344821700fe 0x71c21e811081a7) (w 0x1fac04940db8d32 0x1a4c05880d3003a 0x2c6064807f003a 0xba069c9cd0d31))) (q (q (w 0x7434980570162 0xa2443482c08163 0xbc0cf81330002 0x1a4c02b807f0162) (w 0x2b0a02bc01d0d12 0x1d9c4768a9b0152 0x2a619d80010afa 0x2c607989ed0269)) (q (w 0x23c40288a9b124d 0xa7c05881610b56 0xf0418f80a903ce 0x7144a640a98316) (w 0x2c640280550ece 0x62c02b80a902fa 0x23c402888f680af 0x4d446c82be80a3)))) (q (q (q (w 0x67c1b280c90512 0x23fc42340e7842e 0x41ad869d040a 0x8943dd40f3803a) (w 0x45600e86930223 0x94c05a80c50c75 0x6740c1808d15ba 0xe9c00e86890d32)) (q (w 0x3cc08a86a11126 0x24c2c380b90bae 0x7402b86910d26 0xeb401d40b5805e) (w 0x6b40a98698818b 0x740c98ab081e7 0x7408841158002 0x1fc06981148223))) (q (q (w 0x217c00e8689016a 0x9744d640b58126 0x37c0838b5703ca 0x34e02a88770092) (w 0x41e38788d70e3d 0x2c400380410b69 0x1c4408380d30083 0x32409c808d024e)) (q (w 0x172440280550ece 0xd743ee40d38172 0x7dc65341078a9e 0x149c09a82af011a) (w 0xf0c26b80c907b2 0x1f4c1b38ad7103e 0xec1aa8a91060a 0x2e42e4854f06ba))))))) (q (q (q (q (q (q (w 0x2bc30680930b0e 0x41e06981070002 0x34c083812f0001 0xec1b3897c820f) (w 0x1c7c0258a91060a 0x4d2025c54f0e1e 0x94c04682bf023e 0x45610b8add04a2)) (q (w 0x19dc4598803170d 0x23a412280f70c2a 0x12c08a81830f3e 0x15342c380b90b92) (w 0x404586230126 0x15c05a810701a6 0x316407285708097 0x60c0c0803b0212))) (q (q (w 0x1ae43b48785022a 0x11c4083804b0e22 0x2bc30680930b0e 0x15c05a80d30002) (w 0x248c22b81ec8097 0x217c46081cf0e2e 0x407380af0bce 0x1fc04985870a9a)) (q (w 0x2a2c1a140d381a6 0x1c5c491846305d6 0x34a072c8c1039e 0xbc05a80570096) (w 0x10602088048097 0x15e3b380491585 0x4e205ac01d1561 0x15402b820516ae)))) (q (q (q (w 0x24c42f8c0881a7 0x1bac0c580b10002 0x12c00e86870152 0x200c30a88ba8153) (w 0x1c1407b86671166 0x188c1ae85c90a9a 0x22c2a780b90126 0x1bd400e86870dd6)) (q (w 0x7434380d3005e 0x10409e40b18d9e 0x1a1c37580b100fe 0x12e02580a9003a) (w 0x745af40a9926a 0x81410982c28163 0xd445f840d382d6 0x24c2c38afd022a))) (q (q (w 0x41e05880d30002 0x45443c80d30001 0x41c38880930b0e 0x2c602580a90162) (w 0x161c38788e90229 0x2c9c16140d38126 0x2a0c5bd4107840a 0x81416182c1098e)) (q (w 0x406d8364823f 0x1a243508217023e 0xb0206dc225003a 0x81408388ff03b2) (w 0x40738afc823f 0x185406d80d5023e 0x161c2a6860d12aa 0x1fc04980af016e))))) (q (q (q (q (w 0x2a605480b10096 0x2c6049885f017d 0x1c2a054c0a9005d 0x12c25c4035806a) (w 0xb4c244404b8152 0x3400980df059e 0x32403240a9802e 0x19618f801d07a6)) (q (w 0x153c05fc595053d 0xc66440db863e 0x2d41ad80250b46 0xc7c05f40038316) (w 0x2461ad8090817f 0x24401d83ad010d 0x50c05c85d7010f 0x193a048c04b027e))) (q (q (w 0x325c1d68c7d010a 0xc0484085963a 0x2bb42444003816a 0x17240d1854f0076) (w 0x1da438880b902b6 0x1c4409f80db03a6 0xe02580b50006 0x732048c3eb02a1)) (q (w 0x7ac43d40db8fe2 0x2734000412180aa 0x135c63580db0242 0x24c42f843d09a2) (w 0x85c0c580af0c1a 0x2d403f87dd0f72 0x165400040db8006 0x175c06d80868243)))) (q (q (q (w 0x2d409f81430172 0x324443e40878096 0x21c58d835b0f52 0x12c05a813f0286) (w 0xc40588000810f 0x1de438886b90ce6 0x1fc05a813f010e 0x19da001c04b0006)) (q (w 0xc49a40318fbe 0x31fc1ae4003805e 0xc5dd840c810f 0x19434640b1803a) (w 0x1f41a8869107b2 0x18ec062801d0bba 0x19600e80b10d42 0x754346882d13d1))) (q (q (w 0x24414983510916 0x1a2c03281490cc2 0x2c404586230d42 0x7402580030d12) (w 0x153c0434065805e 0x232a048c003010f 0x175c02383d90352 0x2fc04240478172)) (q (w 0x11c64a82170076 0x12c032813f0286 0x2ca042c54f0122 0x214058c19506a2) (w 0x12c032813f0286 0x70a032c02f0122 0x2d9c25881a302ea 0x85c00084d1040a)))))) (q (q (q (q (q (w 0x153434c80f3117e 0x1a84057860d0126 0xc03f8689005e 0x21600e80650222) (w 0x2048c2250005 0x2bc2f380e502f6 0x17dc4e680688167 0x2cc10b817b0002)) (q (w 0x21409f800300fe 0x244049885f0096 0x12c2032c02f00ca 0x6b400082050046) (w 0x24405840238346 0x1940428143027e 0x21c06a40658096 0x4cc05f81d280d3))) (q (q (w 0x35401787110a9e 0x1c4403487850526 0x74349813f0ce6 0x68c0268488810b) (w 0xbc2a7821704de 0x2143a480930a9a 0x1df403487850526 0x4fc33980d50e22)) (q (w 0xc032801d0d26 0xb3c22140038096 0x2012026c2d30026 0x284a032c05713f6) (w 0x34009801701be 0x301c08a406985a6 0x24c2a6858701ce 0x329c2108798810b)))) (q (q (q (w 0x62c07f40878ede 0x20cc0a68b01063e 0x24600e869d07ea 0x552058c68b036d) (w 0x330401d802f011e 0x1a44058814d011f 0x7434480b70122 0x13602681b68123)) (q (w 0x20cc03480a50121 0x1360488147009a 0xbc45f821703fd 0x1a600e868907ea) (w 0x1a2c05b8215011d 0x1a6403486910d12 0x7402680af0c1a 0x191404a80aa80d3))) (q (q (w 0x2460528068811f 0x1cdc10b843b0075 0x24438487330e52 0x1a40a3802f1066) (w 0xc02680af0c1a 0x1a641284b2809b 0x168c08981b10cf5 0x9438d87730f52)) (q (w 0x2460ea802e804b 0x85c15f8cbd1759 0x5ac0178b7b0a9e 0x1a2434c811b0002) (w 0x2ae00e80930a9a 0x24633082930121 0x153c10b8cbb1759 0x46c000816b005e))))) (q (q (q (q (w 0x2ac0a686610526 0x1a6435080930a9a 0x19da055c01d0d12 0x46c38b879f01ee) (w 0x22c2e4854d0c46 0x406980b90126 0x854067802f00ca 0x8ea032c0ab028e)) (q (w 0x2c6055814714a2 0x10dc19c8333090d 0xec047821d0476 0x16f405581470312) (w 0x194049854d0172 0x259a047c54f0162 0x23c0008183022a 0x24c2c380ab028e))) (q (q (w 0x422059c02f00ca 0x62401d82fd0192 0x1c5c03280ab011e 0x2cc3cf80b10ede) (w 0x51c0344065805e 0xb6434580df090e 0x340098017059e 0x19600e806505a6)) (q (w 0x854330861f02a1 0x316a034c6a1118e 0x264426a80c9060a 0x183445f82170266) (w 0x1a6c05b8955015e 0x54434883d9005e 0x53433081130526 0x1a8434d88c700d2)))) (q (q (q (w 0x74344869d0d32 0x24c2a680b90b92 0x1a6032808b0c46 0x51c44b83f30475) (w 0x1040b1408f80d2 0x1e7c08986768157 0x60c47487170f32 0x85402080010156)) (q (w 0x24c2a680b90b92 0x51c032808b0c46 0x1dc2020c08f00d2 0x2ae3d286790c36) (w 0x19c02783530049 0x410a80351696 0x2e42e481890236 0x22c31180930a9a))) (q (q (w 0x23c0348065016e 0x24ac5c340258082 0x19dc000880310ca 0x1e643cf81131146) (w 0x1c5c3cd876f0e9a 0x51c0478041004a 0x153405c85c900d2 0x255404586230126)) (q (w 0x1c82012c065016e 0x6640008ac506a6 0x1c2439d87330e6e 0x13403280250d16) (w 0x52a012c003003a 0x222020c147040a 0x69c38c404d8466 0x664244873680cb)))))))) (q (q (q (q (q (q (q (w 0x37c0a381070002 0xb3c34587090e66 0xb4c0068013002e 0x8cc5a68246801b) (w 0x242009c1f1086e 0x5343508689013a 0x5e00e82250026 0x311409982471881)) (q (w 0x5640008205005e 0xc5c5ef816f06be 0x2442c385e70076 0x5c3468093015e) (w 0x53c0a686610526 0x1a2434c86a10026 0x8ea00bc225003a 0x17245ee4067843e))) (q (q (w 0xbf405c80d30192 0xf640c4803b00ce 0x10dc119802f0002 0x5e00b81470082) (w 0x1a6c10b802304dd 0x198414980930a9a 0xbc00e86a10d12 0x89400e8013029a)) (q (w 0x19438b4013802e 0x1d41b084dc8047 0xa4c1e6820f0b32 0x19e43b880ab0882) (w 0x6640428c050f4a 0x179c01a8023010e 0x401d854d0c46 0x22c05780b70b92)))) (q (q (q (w 0xf6405c811f0126 0x10dc02682330c2a 0x5c009814703e2 0x74012800d044a) (w 0xa409c400d8006 0x5e0e080008027 0x2011c0530001 0x79c02d4025809e)) (q (w 0x1060fa8000806b 0x72a026c2030001 0x804000404f83ce 0x15602a800080a7) (w 0x82a02dc1fd0001 0x79c356406583ce 0x1d64ea800080d3 0x2042c9ff0001))) (q (q (w 0x2bec0004087932e 0x2465a28000811f 0x204ec1e90001 0x2ea400040ab97aa) (w 0x2ce43780008163 0x205acbab0001 0x289400040b783de 0x3166098000817f)) (q (w 0x17a2067c8810001 0x234400040d383ce 0x36e0f380fc81ab 0x206fc9ab0001) (w 0x84c00040e58daa 0x3ce096800081cf 0x2022c0450001 0x12c400040f79792))))) (q (q (q (q (w 0x3fe0f383ec81fb 0x2083c90d0001 0x28bc000402b8056 0x44608c80008213) (w 0x2089ca590001 0x38c00041158756 0x4665f0800081c7 0x2092c1250001)) (q (w 0x2b0c00040498092 0x26604c8000824f 0x632096c16d0001 0x15c000412f83ce) (w 0x47e08f800080af 0x1f2000c92b0001 0x77c37b41338dc2 0xfac099413d8006))) (q (q (w 0x4fc333813d0e0a 0x1a1c02581430c86 0xe00186f7003a 0x74343814701dd) (w 0xe017800d0006 0xd1a006c05f0f35 0x1aec32b401d916e 0xa025c64b0c9e)) (q (w 0xb4001405f84d2 0xc7c2a7809e805b 0x26e4595409f8006 0xc4048287010e) (w 0x1f340c2803a81df 0x50435041338126 0x4fe14b8002827b 0xa00bc0170005)))) (q (q (q (w 0x3e400140fb81f6 0x3d607a800281f3 0xa074c0e90005 0xa0400140f181e2) (w 0x52e14280028293 0xa0a8c2830005 0x31c0014153850e 0x56614c8002818f)) (q (w 0xa0adc1bb0005 0x2244001416384f6 0x5b6443800282d7 0xa0bac95d0005) (w 0x296c001406980d2 0x5ee446800282f3 0xa0bec93f0005 0x292c001417f95c2))) (q (q (w 0x21e04380028303 0x2c7a0c1c8390005 0x2c1c001418580be 0x2460488002831b) (w 0xa04ec09d0005 0x2dc0014193977e 0x65e3128002816f 0xa0ccc2a10005)) (q (w 0x2fc001419d8d4a 0x67e2d38002817f 0xa082c1050005 0x34c00141a9836a) (w 0x6b653b800281a7 0xa06fc0df0005 0x246400140e581ca 0x3ce07980028363)))))) (q (q (q (q (q (w 0xa0dac5190005 0x3dc00141b7999e 0x3fe07f800281ef 0xa0ddc32d0005) (w 0x6f400141c18f82 0xae0158002837b 0xa088c1110005 0x45400141138226)) (q (w 0x70e4508002822b 0xa0e2c8090005 0x49400141198232 0x26604c8002824b) (w 0x4b20e3c8750005 0x6cc001405f80be 0x18c48584d48007 0x17a030c09700c2))) (q (q (w 0x60202fc03b0336 0x2fa031c00313ae 0x5c03140978196 0x4cc00b809f012e) (w 0x23d406584c480c7 0x494112818705c6 0x261a04bc13300c6 0x2e6c2618077066a)) (q (w 0x66400a804d08d2 0x2d9c06a404d82a2 0x32c04383870012 0x18e03180970266) (w 0x25c03180c900bd 0x1bf40a0870480bf 0x1de490809080c7 0x24603b80870121)))) (q (q (q (w 0x36400285ef0321 0x1e6c380800d0036 0x3741ad86c10f1a 0x44c05e87bd0676) (w 0x1f3409487d30a9e 0xb402f87bb0126 0x160ab8935005e 0x36016854f0225)) (q (w 0x120c07180cb098d 0x2462a7809080bf 0x2d9c07380b70141 0x112c31640978196) (w 0x49404b40a1889a 0x212002c005016f 0xae19d80550056 0x72065c3e102a9))) (q (q (w 0x15408880850026 0x136450383288027 0x35602a8b7f0242 0x4e009811500ad) (w 0x67c0b581b90d5d 0x15e07880f50192 0x4e02a80130271 0x32e3a380cb0cd9)) (q (w 0x25045b888dd0479 0xbc01d80bd031e 0x1d409381a313a2 0xc14046809f0316) (w 0x3e40598055068a 0x3e405980b5000a 0x6fc5d6409f800a 0x3dc1e881db0a42))))) (q (q (q (q (w 0x7142a789b901e6 0x3e400b80e501be 0x13449a40b5800a 0x1403c80f906e2) (w 0x1344f38194809b 0x106459f80eb0412 0x6d41af806d008a 0x26406381191656)) (q (w 0x16f407c803b01de 0x27c05a80050172 0x63c0868b6e808b 0xd7c046803b02de) (w 0x940838b2b02f6 0x27c05a8045000e 0x842003c00501f2 0x72003c007016a))) (q (q (w 0x2cc00180850052 0x6aa00ec0550222 0x50c59f4029875a 0x1c00e8029026a) (w 0x602022c0050076 0x23402580a70232 0x16f401d8029008a 0x14003801d0172)) (q (w 0xa40254045805e 0x4ec046802f0097 0x1142de8025020e 0x1401d801d0172) (w 0x3d406a4045800e 0x45c090404d800a 0xec0aa876f0ee2 0x232c01781090346)))) (q (q (q (w 0xac0848163009a 0x3d407480c9000e 0x32a036c005008a 0x324003803b06a2) (w 0x14036804501d2 0x58c0264045805e 0x74088802b0212 0x232c0aa404d800a)) (q (w 0x1143b4803b009a 0x1c00e80e90192 0x8b2002c02f000a 0x16bc051809b0216) (w 0x2e4331816f0182 0x1bdc04883670efe 0xbb43b486b90ef2 0x14017877d0e92))) (q (q (w 0x1601d8007008a 0x21b409580431351 0x4f434d40078172 0x5043b8401d8d32) (w 0x199a022c76f0eee 0x1143b9404d8952 0x4ac003804c808b 0x534003c0b910da)) (q (w 0x243c062404d829e 0x6040e2801480db 0x14e0ee805b00a6 0x14e029808700b1) (w 0x177c37a811d0fcd 0x16601d80b910da 0x18e37f80630e01 0x1d200ec01d0d39))))))) (q (q (q (q (q (q (w 0x4a4582406d80da 0x3203ac0b910da 0x362a7801700be 0x31c0e1800103e5) (w 0x5c0e4801a802f 0xb404b801d00c6 0x3400281a3018e 0x1045508be680bf)) (q (w 0x26e415b82b507a2 0x54c0a582330012 0x1402f8181038a 0x19dc0a086788083) (w 0x33461b80d10cfe 0x11400e80630392 0x5c016814d012e 0x7600281a3018e))) (q (q (w 0x8c04e80590b2d 0x8e088806d01fa 0x8c02981750015 0x2aa011c1c30002) (w 0xf9407e810f0512 0x1a8434e8661013a 0x1c34d86910162 0x53c01c818300da)) (q (w 0x2f62003c023029a 0x1a643468691117e 0x25040118007009a 0x740c18039017a) (w 0xbc002800d0082 0x83451a8250800f 0x52434c86870162 0x53c18b82b7019a)))) (q (q (q (w 0x3240028233017e 0x24c2c380fb00be 0x1c0648075000e 0x3b401d400d816e) (w 0x4a434886a10cc2 0xb40648005042a 0x1c05c85c910da 0x1daa003c02f001a)) (q (w 0x94056400d80b2 0x2c8200ec135026e 0x5140b6808f019e 0x39401280828047) (w 0x1c00280490006 0x3e401580768007 0x1c024854f0006 0x1402a8c0a8007))) (q (q (w 0x5d400a4025800e 0x70c0008017003a 0x1c0128023028e 0x1b2a00bc0b7000a) (w 0x2fac62b8bef0246 0xb0200ecc75170e 0xbc00e815900b6 0x47c00980bd1282)) (q (w 0xb40a381c30002 0xc00380f9000a 0x5540b54001802e 0x1609780008007) (w 0x1e0c1854f02fd 0xa32009c7c500fd 0x17f4382879f062e 0x75c061401780f6))))) (q (q (q (q (w 0x5c18b8172803b 0x5f441f83d9003a 0x22c31180b910da 0xa2400080af1022) (w 0x1834006803a802f 0x10c33d400d815e 0x65c56780130c56 0x98c00b8c99001a)) (q (w 0x1a4106806b00e2 0x6040a981db0512 0x60c0db8175035a 0x22c31180b910da) (w 0x1e0008005000e 0x1b2c63a8ba518a9 0x894003400d97d6 0x5e08d80008027))) (q (q (w 0x76000803f02ed 0x13ec245828900dd 0x2cc4131898f057a 0x6f4011c8bb139e) (w 0x960458623096a 0x1344106815902a1 0x1be40e880d709b6 0x8a015c0af0c1a)) (q (w 0x7b40158705096a 0x6c09480610066 0x2e4436801f0e0a 0x2f441a808b0c46) (w 0x242c37e80af0c1a 0x1c1400f80250dfe 0x4009801d0d0e 0x712003c0070a9e)))) (q (q (q (w 0x1e0008007025e 0x5c00380370d31 0x4c01386868027 0x6b2003c0070192) (w 0x56c06d401393b2 0x6e09f82be802f 0x60200ec15d0301 0x5c40274023825e)) (q (w 0x9606981810446 0x6ba013c1310efd 0xd40c6402b90f2 0x8c0004033801e) (w 0x401a813a8047 0x7ec1e1400f801e 0x28c080836707be 0x192c32b864f0cbe))) (q (q (w 0xa4025863d0c86 0xd605c85c90b7a 0x19443be80950d75 0xd43a486f70ed2) (w 0x2e42de854f0432 0x1bdc013877c8073 0x6ec00e40278e92 0x24011403f800e)) (q (w 0x8e3ed885c8013 0x602020c07101a5 0x11a45b64043807a 0x5420a8389071a) (w 0x64c039813f0362 0x6a40bc85cd001e 0x1e540508778801f 0x24d400780391196)))))) (q (q (q (q (q (w 0xcc01d802d0a9e 0x401f81a900ba 0x564008400f800e 0x72008c1c30296) (w 0x560008181002e 0x1abc35481a70b3d 0x185401e8010802f 0xa459f8143026e)) (q (w 0x5449a8017004e 0x1fc000803b000e 0x1a45674011801e 0x1da41b380c10352) (w 0xb401d807f0e92 0xd4000800701fe 0x17401980ff0eb6 0xec057860d0022))) (q (q (w 0x1c000800f005a 0x284c00c40098012 0x5840ce86cb00ae 0x5740b2816902ce) (w 0x3c407a818502be 0x3e003800901f2 0x32bc005821b0035 0x2e0a189350342)) (q (w 0x5543b480290c9d 0xb401d88cb0016 0x32407c80e9001e 0xc72004c0070012) (w 0xb418f88490a9e 0x11c07086f68017 0x25f2007c8cb0172 0xd9c5ee841b062a)))) (q (q (q (w 0xea41ab864f0206 0x2e42e48c7d075a 0x46057860d0eb6 0x194404a80bb049d) (w 0x161c00886f710f2 0xec19d8093001e 0x2c04088cb08e2 0x240168001007e)) (q (w 0x1c01180070352 0x50c572400b8012 0x2007c9bb038e 0x24007800b004a) (w 0x46c321400f800e 0xec03e83ad047a 0x6a40348acf0056 0x2040058001005a))) (q (q (w 0xea005c007001e 0x3a446580c90006 0xb4003800b01f2 0x3e0a185aa8007) (w 0x19c432783ad111d 0x5542e887690eee 0x232c001800f0116 0x2c06480f901d2)) (q (w 0x1c004802d0076 0x2602180248007 0xfc038800502a5 0x1c1cb8c0b0042) (w 0x2b9402040058006 0x840008005015a 0xc00383971816 0x5b401f8008800b))))) (q (q (q (q (w 0xe5c6058021000a 0x1600180070002 0xc432780ed0cbd 0xec1d3801f0356) (w 0x217c05c85c913be 0x3e406480010126 0xc016800501d2 0x6240014009800e)) (q (w 0x29400340098012 0x58c11c400b8006 0x462a78012801f 0x41400680651415) (w 0x3a407a816702ca 0x188c001814701e2 0x1407c80010116 0x240088051000e))) (q (q (w 0xc0a3800f0386 0x222000c007000a 0xc0a3800100ce 0x24003800501f2) (w 0xb44000c02f0016 0x1616680008007 0x2003c2cf0001 0xdc1eb40098152)) (q (w 0x1c00180010d16 0x360d287328017 0xec00587290616 0x439080090e6e) (w 0xc2c00687248017 0x1cdc00581c10e52 0xc00087210012 0x141a14001800e)))) (w 0x70002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h31 h55 h59 h61 h95 h96 h123 h124 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u96 Z1213 96),Z2365,Z3816⟩,⟨Z486,(R (R Z1495 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z3961⟩,⟨Z666,(R u98 Z1839 98),Z3189,(R Z4046 u91 91)⟩,⟨Z934,(R u34 Z2131 34),Z3575,Z4137⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1283 u91 91) u121 121),(R u63 Z2396 63),Z3868⟩,⟨Z531,Z1533,Z2783,Z3980⟩,⟨Z724,Z1893,Z3223,Z4080⟩,⟨(R Z1021 u68 68),(R Z2193 u59 59),Z3637,Z4158⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1331 82),Z2513,Z3922⟩,⟨Z614,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4009⟩,⟨Z807,Z1997,Z3327,Z4101⟩,⟨Z1064,Z2276,Z3733,Z1064⟩⟩,⟨⟨(R u1 Z420 1),(R u96 Z1437 96),(R (R Z2620 u55 55) u59 59),Z3940⟩,⟨Z637,(R u98 Z1737 98),(R u124 Z3003 124),(R Z4028 u115 115)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2065,Z3463,(R Z4119 u107 107)⟩,⟨(R u82 Z1115 82),Z2333,Z3774,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1226 96),Z2370,Z3833⟩,⟨(R Z510 u66 66),Z1500,(R (R Z2752 u119 119) u125 125),Z3965⟩,⟨Z671,Z1860,Z3193,Z4052⟩,⟨(R (R Z967 u91 91) u115 115),(R u98 Z2154 98),Z3582,Z4143⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1290 18),(R u63 Z2402 63),Z3880⟩,⟨Z543,(R u96 Z1539 96),Z2794,(R Z3984 u91 91)⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),Z1903,(R (R Z3227 u125 125) u128 128),Z4084⟩,⟨Z1032,Z2224,Z3644,Z4164⟩⟩,⟨⟨Z340,Z1355,(R u34 (R u18 Z2557 18) 34),Z3927⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),Z2921,Z4015⟩,⟨(R u96 Z815 96),(R (R Z2010 u111 111) u119 119),Z3335,Z4105⟩,⟨Z1071,(R Z2302 u61 61),Z3739,Z1071⟩⟩,⟨⟨(R u65 Z437 65),Z1447,(R u124 Z2691 124),Z3945⟩,⟨Z647,(R u98 (R Z1745 u66 66) 98),(R u124 (R u123 Z3099 123) 124),Z4033⟩,⟨(R u82 Z903 82),Z2077,Z3488,Z4124⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2343,Z3789,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1239,Z2377,Z3841⟩,⟨Z518,Z1509,Z2757,Z3971⟩,⟨(R (R Z695 u6 6) u16 16),Z1872,(R Z3198 u61 61),Z4056⟩,⟨(R u18 Z974 18),Z2172,Z3594,(R Z4147 u121 121)⟩⟩,⟨⟨Z194,(R u18 Z1306 18),Z2474,Z3884⟩,⟨(R (R Z564 u91 91) u107 107),Z1551,Z2804,(R Z3995 u107 107)⟩,⟨Z752,(R u40 (R u34 Z1917 34) 40),(R u63 Z3266 63),(R Z4091 u115 115)⟩,⟨Z1043,(R u124 Z2261 124),Z3690,Z1043⟩⟩,⟨⟨Z344,(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3931⟩,⟨Z622,(R u98 (R u65 Z1694 65) 98),(R (R Z2934 u59 59) u61 61),Z4020⟩,⟨(R Z825 u72 72),(R u40 (R u8 Z2020 8) 40),Z3363,Z4110⟩,⟨Z1076,(R (R Z2325 u111 111) u125 125),Z3758,Z1076⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1470 u31 31) u61 61),Z2700,Z3951⟩,⟨Z656,Z1766,(R u124 (R u123 Z3106 123) 124),(R Z4038 u91 91)⟩,⟨(R u82 Z910 82),Z2097,Z3517,Z4128⟩,⟨Z1158,Z2356,Z3794,Z1158⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1251,(R u63 Z2388 63),Z3849⟩,⟨Z525,(R u96 Z1528 96),Z2768,(R Z3975 u115 115)⟩,⟨Z713,Z1880,(R Z3202 u61 61),Z4060⟩,⟨(R u82 Z1000 82),Z2183,Z3620,(R Z4153 u115 115)⟩⟩,⟨⟨(R (R Z218 u6 6) u7 7),(R u82 Z1322 82),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3918⟩,⟨Z581,(R u96 Z1649 96),(R u40 Z2871 40),Z3999⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1948 98),Z3317,Z4095⟩,⟨Z1053,Z2267,Z3719,Z1053⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z1420 u32 32) u60 60),Z2610,Z3935⟩,⟨Z630,(R u98 Z1731 98),Z2971,Z4024⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u8 Z2027 8) 40),Z3437,(R Z4115 u107 107)⟩,⟨(R u82 Z1107 82),Z2329,Z3763,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z452 65),Z1479,(R (R Z2722 u55 55) u61 61),Z3956⟩,⟨Z660,(R (R Z1793 u107 107) u115 115),(R u124 Z3117 124),(R Z4042 u91 91)⟩,⟨Z917,(R (R Z2116 u107 107) u121 121),Z3542,Z4133⟩,⟨(R (R Z1180 u95 95) u119 119),Z2361,Z3803,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1215,Z2367,Z3823⟩,⟨Z491,(R (R Z1496 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z3962⟩,⟨Z667,(R (R Z1850 u68 68) u104 104),Z3190,(R (R Z4047 u91 91) u121 121)⟩,⟨Z935,(R u34 Z2134 34),Z3577,(R Z4138 u121 121)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1285 u91 91) u121 121),(R u63 Z2398 63),Z3873⟩,⟨Z532,Z1535,Z2787,Z3981⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z1894,(R (R Z3224 u125 125) u128 128),(R Z4081 u107 107)⟩,⟨Z1023,(R Z2195 u59 59),Z3639,(R Z4159 u121 121)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),(R (R Z2538 u115 115) u121 121),(R Z3923 u91 91)⟩,⟨(R Z615 u68 68),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z2907 u119 119) u128 128),Z4010⟩,⟨(R u96 Z809 96),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3328,Z4102⟩,⟨Z1065,(R Z2297 u61 61),Z3735,Z1065⟩⟩,⟨⟨(R u1 Z421 1),(R u124 (R u96 Z1438 96) 124),Z2647,Z3942⟩,⟨Z638,(R u98 Z1739 98),(R u124 Z3004 124),Z4029⟩,⟨(R u18 (R Z900 u2 2) 18),Z2067,Z3464,(R Z4120 u107 107)⟩,⟨(R u82 Z1120 82),Z2338,Z3784,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1231 u72 72),Z2371,Z3835⟩,⟨(R Z511 u66 66),Z1506,Z2753,Z3968⟩,⟨Z677,Z1866,Z3194,Z4053⟩,⟨(R (R Z969 u91 91) u115 115),(R u98 Z2157 98),Z3589,Z4144⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1297 18),Z2435,Z3881⟩,⟨(R (R Z561 u91 91) u107 107),(R u96 Z1540 96),Z2799,Z3986⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),Z1905,(R Z3229 u128 128),Z4085⟩,⟨Z1037,Z2227,Z3661,(R Z4166 u121 121)⟩⟩,⟨⟨Z341,(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3928⟩,⟨Z619,(R u34 (R u1 Z1669 1) 34),Z2922,Z4016⟩,⟨Z816,(R u40 Z2013 40),Z3337,Z4107⟩,⟨Z1072,Z2311,Z3741,Z1072⟩⟩,⟨⟨(R u65 Z440 65),Z1455,Z2692,Z3948⟩,⟨Z648,Z1746,(R u124 (R u123 Z3100 123) 124),(R Z4034 u91 91)⟩,⟨(R u82 Z906 82),Z2080,Z3489,Z4125⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2345,Z3791,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1242,Z2380,Z3842⟩,⟨Z519,Z1510,Z2761,Z3972⟩,⟨Z701,Z1874,(R Z3199 u61 61),Z4057⟩,⟨(R u18 Z985 18),Z2174,Z3595,(R Z4148 u121 121)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1308 18),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3885⟩,⟨Z565,(R u96 Z1643 96),Z2805,(R Z3996 u107 107)⟩,⟨Z755,(R u98 Z1936 98),(R u63 Z3267 63),(R Z4092 u115 115)⟩,⟨Z1044,Z2262,Z3703,Z1044⟩⟩,⟨⟨Z345,Z1394,(R u98 (R u82 Z2586 82) 98),Z3932⟩,⟨Z624,(R u98 (R u65 Z1695 65) 98),(R (R Z2935 u59 59) u61 61),Z4021⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u8 Z2021 8) 40),Z3366,(R Z4111 u121 121)⟩,⟨(R u18 Z1081 18),(R (R Z2326 u111 111) u125 125),Z3759,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1471 u31 31) u61 61),Z2710,Z3952⟩,⟨Z657,(R Z1768 u36 36),(R u124 (R u123 Z3107 123) 124),(R (R Z4039 u91 91) u107 107)⟩,⟨(R u82 Z912 82),(R (R Z2111 u107 107) u121 121),Z3538,Z4129⟩,⟨Z1167,Z2357,Z3799,Z1167⟩⟩⟩,⟨⟨⟨Z88,Z1254,(R u63 Z2390 63),Z3854⟩,⟨Z528,(R u96 Z1529 96),Z2776,Z3976⟩,⟨Z716,Z1881,Z3220,Z4061⟩,⟨(R u82 Z1007 82),Z2185,Z3632,(R Z4154 u115 115)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),(R (R Z2487 u104 104) u128 128),Z3919⟩,⟨(R u4 Z585 4),(R u96 (R Z1653 u95 95) 96),(R u40 Z2876 40),Z4000⟩,⟨(R (R Z776 u95 95) u111 111),Z1958,Z3318,Z4096⟩,⟨Z1057,(R u124 Z2268 124),Z3721,Z1057⟩⟩,⟨⟨(R Z349 u72 72),(R u96 Z1432 96),(R (R Z2615 u55 55) u59 59),Z3936⟩,⟨Z632,(R u98 Z1732 98),Z2972,Z4025⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 (R u8 Z2031 8) 40),Z3452,(R Z4116 u107 107)⟩,⟨(R u82 Z1108 82),Z2330,Z3765,(R u82 Z1108 82)⟩⟩,⟨⟨Z455,Z1481,(R (R Z2724 u55 55) u61 61),Z3957⟩,⟨Z663,(R (R Z1796 u107 107) u115 115),(R (R u124 Z3123 124) u128 128),(R Z4043 u91 91)⟩,⟨Z922,Z2117,Z3543,Z4134⟩,⟨(R (R Z1181 u95 95) u119 119),Z2362,Z3805,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 Z1217 96),Z2368,Z3826⟩,⟨(R Z507 u66 66),(R (R Z1497 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z3963⟩,⟨Z668,Z1852,Z3191,(R Z4049 u91 91)⟩,⟨Z936,(R u98 Z2145 98),Z3578,Z4140⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1287 u91 91) u121 121),(R u63 Z2399 63),Z3874⟩,⟨Z533,Z1536,Z2788,Z3982⟩,⟨(R (R Z746 u7 7) u16 16),Z1900,(R (R Z3225 u125 125) u128 128),(R Z4082 u107 107)⟩,⟨Z1025,(R Z2196 u59 59),Z3641,Z4161⟩⟩,⟨⟨(R u65 Z239 65),Z1337,Z2541,Z3924⟩,⟨(R Z616 u68 68),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4011 u121 121)⟩,⟨Z810,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3331,(R Z4103 u107 107)⟩,⟨Z1069,(R Z2299 u61 61),Z3737,Z1069⟩⟩,⟨⟨Z429,(R u124 (R u96 Z1439 96) 124),(R (R Z2673 u36 36) u60 60),Z3943⟩,⟨Z645,(R u98 Z1740 98),(R u124 Z3007 124),Z4030⟩,⟨(R u82 Z901 82),Z2070,Z3465,(R (R Z4121 u107 107) u121 121)⟩,⟨Z1126,Z2339,Z3786,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1235,Z2374,Z3837⟩,⟨Z512,Z1507,Z2755,Z3969⟩,⟨(R (R Z692 u6 6) u16 16),Z1867,Z3195,(R Z4054 u107 107)⟩,⟨Z970,(R u98 Z2160 98),Z3591,Z4145⟩⟩,⟨⟨(R Z139 u68 68),(R u18 Z1299 18),(R u40 Z2446 40),Z3882⟩,⟨(R (R Z562 u91 91) u107 107),(R u96 Z1541 96),Z2800,Z3992⟩,⟨(R (R Z750 u7 7) u31 31),(R u40 (R u34 Z1906 34) 40),(R u63 Z3235 63),Z4086⟩,⟨Z1038,Z2230,Z3684,Z1038⟩⟩,⟨⟨Z342,(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),(R Z3929 u107 107)⟩,⟨Z620,(R u98 (R u65 Z1689 65) 98),Z2932,(R Z4017 u91 91)⟩,⟨(R u96 Z819 96),(R u40 (R u8 Z2015 8) 40),Z3339,(R Z4108 u115 115)⟩,⟨Z1074,Z2320,Z3745,Z1074⟩⟩,⟨⟨(R u65 Z441 65),Z1464,(R u124 Z2693 124),Z3949⟩,⟨Z653,Z1763,(R u124 (R u123 Z3101 123) 124),(R Z4036 u91 91)⟩,⟨(R u82 Z907 82),Z2083,Z3495,Z4126⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2348,Z3792,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1247,Z2381,Z3847⟩,⟨Z522,Z1520,Z2762,Z3973⟩,⟨Z709,Z1875,(R Z3200 u61 61),Z4058⟩,⟨(R u82 Z997 82),Z2179,Z3596,Z4151⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1316 82),(R (R Z2484 u111 111) u128 128),Z3886⟩,⟨Z575,(R u96 Z1644 96),Z2859,Z3997⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1937 98),(R u63 Z3272 63),Z4093⟩,⟨Z1051,(R u124 Z2265 124),Z3716,Z1051⟩⟩,⟨⟨Z346,Z1397,(R u98 (R u82 Z2587 82) 98),Z3933⟩,⟨Z626,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R Z2938 u59 59) u61 61),Z4022⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2025 40),Z3405,Z4113⟩,⟨(R u18 Z1083 18),(R Z2327 u125 125),Z3760,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1473 u31 31) u61 61),Z2719,Z3954⟩,⟨Z658,(R Z1769 u36 36),(R u124 Z3111 124),(R Z4040 u91 91)⟩,⟨(R u82 Z914 82),(R Z2112 u107 107),Z3539,(R Z4130 u121 121)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2358,Z3800,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z1267,(R u63 Z2392 63),Z3861⟩,⟨Z529,(R u96 Z1530 96),Z2781,Z3977⟩,⟨Z719,Z1886,Z3221,(R Z4062 u121 121)⟩,⟨(R u82 Z1009 82),Z2188,Z3633,(R (R Z4155 u115 115) u121 121)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1325 82),Z2499,Z3920⟩,⟨(R Z588 u16 16),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2881 u24 24) u55 55),(R Z4006 u115 115)⟩,⟨Z804,(R u40 Z1959 40),Z3319,(R Z4097 u121 121)⟩,⟨Z1058,(R u124 Z2269 124),Z3722,Z1058⟩⟩,⟨⟨Z406,(R u124 (R u96 Z1433 96) 124),(R (R Z2616 u55 55) u59 59),(R Z3937 u121 121)⟩,⟨Z633,(R u98 Z1735 98),(R Z2989 u60 60),Z4026⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 (R Z2032 u36 36) 40),Z3458,(R Z4117 u107 107)⟩,⟨(R u82 Z1109 82),Z2331,Z3771,(R u82 Z1109 82)⟩⟩,⟨⟨Z460,Z1490,(R (R Z2726 u55 55) u61 61),(R Z3958 u121 121)⟩,⟨Z664,(R u98 Z1827 98),Z3177,(R (R Z4044 u91 91) u115 115)⟩,⟨Z924,(R u34 Z2122 34),Z3572,(R Z4135 u115 115)⟩,⟨(R u96 Z1210 96),Z2363,Z3806,(R u96 Z1210 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1223 96),Z2369,Z3830⟩,⟨(R Z509 u66 66),(R (R Z1499 u95 95) u125 125),(R Z2751 u125 125),(R Z3964 u91 91)⟩,⟨Z669,Z1854,Z3192,Z4051⟩,⟨Z937,(R u98 Z2148 98),Z3579,(R Z4142 u115 115)⟩⟩,⟨⟨(R u65 Z128 65),Z1288,(R u63 Z2401 63),Z3875⟩,⟨Z539,(R u96 Z1538 96),Z2793,(R Z3983 u91 91)⟩,⟨(R (R Z747 u16 16) u31 31),Z1901,(R (R Z3226 u125 125) u128 128),Z4083⟩,⟨Z1027,Z2223,Z3642,(R Z4162 u121 121)⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1343,(R u34 (R u18 Z2551 18) 34),Z3926⟩,⟨(R Z617 u68 68),(R u34 (R u1 Z1666 1) 34),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4012 u121 121)⟩,⟨(R u96 Z813 96),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3333,Z4104⟩,⟨Z1070,(R Z2300 u61 61),Z3738,Z1070⟩⟩,⟨⟨(R u65 Z434 65),(R u124 Z1440 124),(R u124 Z2690 124),(R Z3944 u91 91)⟩,⟨Z646,(R u98 Z1742 98),(R Z3016 u121 121),(R Z4031 u121 121)⟩,⟨(R u82 Z902 82),Z2076,Z3467,(R Z4123 u107 107)⟩,⟨Z1129,Z2341,Z3787,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1236,Z2375,Z3840⟩,⟨Z513,Z1508,Z2756,(R Z3970 u107 107)⟩,⟨(R (R Z693 u6 6) u16 16),Z1868,Z3196,Z4055⟩,⟨(R u18 Z972 18),(R u98 Z2161 98),Z3593,Z4146⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),(R u18 Z1303 18),(R Z2458 u16 16),Z3883⟩,⟨(R (R Z563 u91 91) u107 107),(R u96 Z1542 96),Z2802,Z3994⟩,⟨Z751,(R u40 (R u34 Z1916 34) 40),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4090⟩,⟨Z1039,Z2236,Z3686,Z1039⟩⟩,⟨⟨Z343,(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3930⟩,⟨Z621,(R u98 (R u65 Z1692 65) 98),(R (R Z2933 u59 59) u61 61),Z4018⟩,⟨(R u96 Z822 96),(R u40 Z2019 40),Z3341,Z4109⟩,⟨Z1075,(R (R Z2323 u111 111) u125 125),Z3756,Z1075⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1469 u31 31) u61 61),(R Z2696 u115 115),(R Z3950 u107 107)⟩,⟨Z654,Z1764,(R u124 (R u123 Z3105 123) 124),(R Z4037 u91 91)⟩,⟨(R u82 Z909 82),Z2089,Z3496,(R Z4127 u115 115)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2354,Z3793,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1248,(R u63 Z2385 63),Z3848⟩,⟨Z524,(R u96 Z1527 96),Z2767,Z3974⟩,⟨Z712,Z1877,(R Z3201 u61 61),(R Z4059 u115 115)⟩,⟨(R u82 Z998 82),Z2181,Z3613,Z4152⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1319 82),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3891⟩,⟨(R u4 Z580 4),(R u96 Z1646 96),Z2870,Z3998⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1938 98),(R (R Z3290 u32 32) u60 60),Z4094⟩,⟨Z1052,(R u124 Z2266 124),Z3718,Z1052⟩⟩,⟨⟨(R Z347 u72 72),Z1402,Z2604,(R Z3934 u115 115)⟩,⟨Z628,(R u98 Z1730 98),Z2965,(R Z4023 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u8 Z2026 8) 40),Z3422,(R Z4114 u107 107)⟩,⟨(R u82 Z1103 82),(R (R Z2328 u111 111) u125 125),Z3762,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z450 65),Z1478,(R (R Z2721 u55 55) u61 61),(R Z3955 u115 115)⟩,⟨Z659,Z1779,(R u124 Z3113 124),(R Z4041 u91 91)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2114 u107 107) u121 121),Z3540,Z4132⟩,⟨(R (R Z1179 u95 95) u119 119),Z2359,Z3801,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1282 u91 91),(R u63 Z2394 63),Z3866⟩,⟨Z530,Z1532,Z2782,(R Z3978 u121 121)⟩,⟨Z720,Z1892,Z3222,Z4064⟩,⟨(R u82 Z1011 82),(R Z2191 u59 59),Z3635,(R Z4157 u115 115)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1329 82),Z2511,Z3921⟩,⟨(R Z612 u68 68),(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2898,Z4008⟩,⟨(R u96 Z806 96),(R (R Z1984 u7 7) u55 55),Z3325,(R Z4098 u121 121)⟩,⟨Z1063,(R Z2271 u107 107),Z3724,Z1063⟩⟩,⟨⟨(R u1 Z417 1),(R u124 Z1436 124),(R (R Z2619 u55 55) u59 59),Z3939⟩,⟨Z634,(R u98 Z1736 98),(R Z2991 u60 60),Z4027⟩,⟨(R u82 (R u65 Z864 65) 82),Z2064,Z3462,(R (R Z4118 u107 107) u115 115)⟩,⟨(R u82 Z1113 82),Z2332,Z3773,(R u82 Z1113 82)⟩⟩,⟨⟨Z472,(R Z1494 u95 95),Z2736,Z3960⟩,⟨Z665,(R u98 Z1828 98),Z3188,(R Z4045 u91 91)⟩,⟨Z926,(R u34 Z2125 34),Z3574,Z4136⟩,⟨Z1212,Z2364,Z3809,Z1212⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
