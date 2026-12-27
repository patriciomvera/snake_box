import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (lf 155655) (lf 58827026554891) (lf 1117012018962530456) (lf 113262583201856)) (node (lf 113809185431687) (lf 102816619585683) (lf 1657386792527724592) (lf 113809185431687)) (node (lf 100615582834823) (lf 1441187618913452080) (lf 3449251) (lf 100615582834823)) (node (lf 87421577519247) (lf 1504245711217672206) (lf 3211625) (lf 87421577519247))) (node (node (lf 11208351879) (lf 11879686285) (lf 14832738461) (lf 1966192)) (node (lf 114909770817679) (lf 1499191) (lf 134706483585203) (lf 114909770817679)) (node (lf 101715094462601) (lf 56630687899719) (lf 3326245) (lf 101715094462601)) (node (lf 88521357631641) (lf 132505178546321) (lf 3383707) (lf 88521357631641))) (node (node (lf 1812062219) (lf 35737416622125) (lf 1908841) (lf 1812062219)) (node (lf 14161191059) (lf 66524279136281) (lf 2040039) (lf 14161191059)) (node (lf 10671595675) (lf 15638012103) (lf 3440961) (lf 10671595675)) (node (lf 1482921) (lf 7852433491) (lf 126454038577176) (lf 1482921))) (node (node (lf 112710479126669) (lf 132504104607917) (lf 129758144512202) (lf 112710479126669)) (node (lf 1237015) (lf 4094124083) (lf 942187) (lf 1237015)) (node (lf 121506572230805) (lf 15772246155) (lf 3244369) (lf 121506572230805)) (node (lf 1384489) (lf 14564384979) (lf 131951999451166) (lf 1384489)))) (node (node (node (lf 1204363) (lf 129205167038635) (lf 14832722075) (lf 131954281152576)) (node (lf 113810124955787) (lf 1089971177462849682) (lf 132506990739664) (lf 113810124955787)) (node (lf 100615985488007) (lf 106115288670369) (lf 3211529) (lf 100615985488007)) (node (lf 87421510402190) (lf 113813011087502) (lf 3457393) (lf 87421510402190))) (node (node (lf 13356032135) (lf 1360113478899417126) (lf 16242229475) (lf 136354877866086)) (node (lf 7674638247921714299016) (lf 1396146124410372118) (lf 1099011914909499570) (lf 7674638247921714299016)) (node (lf 7969822186296669536392) (lf 113812943986823) (lf 3506479) (lf 7969822186296669536392)) (node (lf 106113677910169) (lf 1080978823225868432) (lf 105562780467216) (lf 106113677910169))) (node (node (lf 9597722763) (lf 62125695688721) (lf 132506789404873) (lf 9597722763)) (node (lf 12013756563) (lf 101717107974297) (lf 1990871) (lf 12013756563)) (node (lf 10537361547) (lf 14027399305) (lf 3547567) (lf 10537361547)) (node (lf 56628003282983) (lf 14832804051) (lf 100066027552796) (lf 56628003282983))) (node (node (lf 25840603766799) (lf 7084346957107568115856) (lf 1941613) (lf 25840603766799)) (node (lf 47832447000599) (lf 3959840795) (lf 16376496348) (lf 47832447000599)) (node (lf 990879889489084564) (lf 7315529805) (lf 3473751) (lf 990879889489084564)) (node (lf 7046832169) (lf 14430134423) (lf 131953073193006) (lf 7046832169)))) (node (node (node (lf 2617368583) (lf 129205167022219) (lf 14765605018) (lf 126457662455886)) (node (lf 113811198697607) (lf 7852236853) (lf 1990771) (lf 113811198697607)) (node (lf 7896026202252887867526) (lf 12953452704) (lf 3359007) (lf 7896026202252887867526)) (node (lf 35736342749213) (lf 62127843434569) (lf 3342709) (lf 35736342749213))) (node (node (lf 84122371432583) (lf 97318524510375) (lf 1612345848116297798) (lf 84122371432583)) (node (lf 3422724115) (lf 12282388647) (lf 16712114419) (lf 3422724115)) (node (lf 17044376608787) (lf 118211393151111) (lf 3326259) (lf 17044376608787)) (node (lf 106113677893777) (lf 118211795902611) (lf 126453501706256) (lf 106113677893777))) (node (node (lf 13624270987) (lf 132503030849709) (lf 132506789159081) (lf 13624270987)) (node (lf 29139004497941) (lf 136902151184565) (lf 1761463) (lf 29139004497941)) (node (lf 102815008776331) (lf 8560262142083443769480) (lf 3342661) (lf 102815008776331)) (node (lf 96218610196615) (lf 16443449557) (lf 100066161770526) (lf 96218610196615))) (node (node (lf 43433863536651) (lf 1466419) (lf 15906726093) (lf 43433863536651)) (node (lf 30238650327047) (lf 12550815898) (lf 16376496348) (lf 30238650327047)) (node (lf 18144022454295) (lf 14832771277) (lf 3514795) (lf 18144022454295)) (node (lf 12416589993) (lf 66526426882133) (lf 1490998) (lf 12416589993)))) (node (node (node (lf 10134560903) (lf 4094009387) (lf 1810637) (lf 126458199326806)) (node (lf 1187857) (lf 12416622741) (lf 63228563054643) (lf 1187857)) (node (lf 84628054252200188107210760) (lf 1745097) (lf 3522847) (lf 84628054252200188107210760)) (node (lf 18143888220177) (lf 114912858316945) (lf 3449251) (lf 18143888220177))) (node (node (lf 92919001391241) (lf 96768768688270) (lf 15638257891) (lf 92919001391241)) (node (lf 5570453523) (lf 35737953558581) (lf 16712114357) (lf 5570453523)) (node (lf 32437673615371) (lf 4899528713) (lf 3506487) (lf 32437673615371)) (node (lf 864779649745649808) (lf 14430134419) (lf 100065759117336) (lf 864779649745649808))) (node (node (lf 86321394720907) (lf 106114751783057) (lf 1925227) (lf 86321394720907)) (node (lf 117108525703317) (lf 136901614182553) (lf 1693419988130136120) (lf 117108525703317)) (node (lf 12550627467) (lf 15772262603) (lf 3440975) (lf 12550627467)) (node (lf 127005338427527) (lf 1761367) (lf 117658348077086) (lf 127005338427527))) (node (node (lf 87420906365067) (lf 11289920815357093109778) (lf 1080994218401956012) (lf 87420906365067)) (node (lf 118207768879251) (lf 35738221977629) (lf 3227907) (lf 118207768879251)) (node (lf 1288047087694561294) (lf 1695823) (lf 3424615) (lf 1288047087694561294)) (node (lf 15637749897) (lf 119311441666201) (lf 1523770) (lf 15637749897))))) (node (node (node (node (lf 141838208024582) (lf 102816082665643) (lf 1117012018962432152) (lf 117660629778496)) (node (lf 96217938927759) (lf 133603213631667) (lf 1657386792259289136) (lf 96217938927759)) (node (lf 118207768879239) (lf 1441187618913452064) (lf 3482023) (lf 118207768879239)) (node (lf 87971601793174) (lf 114363102478534) (lf 3342697) (lf 87971601793174))) (node (node (lf 13355835527) (lf 15906250925) (lf 1859683) (lf 1982578)) (node (lf 97317584773257) (lf 1396146674501828646) (lf 16309313747) (lf 97317584773257)) (node (lf 6789122479188201341064) (lf 56630687948871) (lf 3359023) (lf 6789122479188201341064)) (node (lf 88521357631633) (lf 941365585509941392) (lf 85771570872336) (lf 88521357631633))) (node (node (lf 2885804043) (lf 35737416622121) (lf 66528037642343) (lf 2885804043)) (node (lf 10403111059) (lf 66524816023577) (lf 2040023) (lf 10403111059)) (node (lf 102814874558611) (lf 13490512009) (lf 3473729) (lf 102814874558611)) (node (lf 1482925) (lf 7852466261) (lf 131951596797976) (lf 1482925))) (node (node (lf 112711552966797) (lf 106114751733905) (lf 129758144512170) (lf 112711552966797)) (node (lf 17044108140563) (lf 4094124075) (lf 942139) (lf 17044108140563)) (node (lf 121506572181645) (lf 1053955576194228362) (lf 3342675) (lf 121506572181645)) (node (lf 3288670247) (lf 14564384967) (lf 136350046027806) (lf 3288670247)))) (node (node (node (lf 9799024774) (lf 102816082649227) (lf 14161633435) (lf 136352327729216)) (node (lf 113811198697611) (lf 4094074931) (lf 132506990739632) (lf 113811198697611)) (node (lf 118208171532423) (lf 106115221553312) (lf 3424537) (lf 118208171532423)) (node (lf 1318945) (lf 1712209) (lf 3482023) (lf 1318945))) (node (node (lf 7305658333200028598407) (lf 1360113478899417102) (lf 16242262243) (lf 131957099724906)) (node (lf 7674638256168252850312) (lf 101717107957927) (lf 2007157) (lf 7674638256168252850312)) (node (lf 7969822190145161576584) (lf 118210990497927) (lf 3522863) (lf 7969822190145161576584)) (node (lf 106113677910161) (lf 1728595) (lf 113259361976336) (lf 106113677910161))) (node (node (lf 13624254603) (lf 62126769446953) (lf 132506789404841) (lf 13624254603)) (node (lf 14161240211) (lf 106115288719529) (lf 1990839) (lf 14161240211)) (node (lf 12550643867) (lf 15638143177) (lf 3178821) (lf 12550643867)) (node (lf 56628540203047) (lf 16443416787) (lf 1277980) (lf 56628540203047))) (node (node (lf 43432789811215) (lf 8855301943827497320616) (lf 16175177963) (lf 43432789811215)) (node (lf 30238650327059) (lf 3959775259) (lf 1999084) (lf 30238650327059)) (node (lf 990879889489084556) (lf 14027432139) (lf 3490135) (lf 990879889489084556)) (node (lf 7046897705) (lf 14430036119) (lf 105565330604086) (lf 7046897705)))) (node (node (node (lf 4764852231) (lf 837765199746654346) (lf 120960373571738) (lf 131955220676686)) (node (lf 113811198828687) (lf 12416622771) (lf 7852679219) (lf 113811198828687)) (node (lf 7896026205551489900678) (lf 106115221553312) (lf 3440927) (lf 7896026205551489900678)) (node (lf 18144022437905) (lf 62127843434513) (lf 3252619) (lf 18144022437905))) (node (node (lf 110510650499207) (lf 96218744414351) (lf 1612345848116297766) (lf 110510650499207)) (node (lf 5570207763) (lf 12282388631) (lf 16443662549) (lf 5570207763)) (node (lf 17044376608779) (lf 127007486173319) (lf 3359031) (lf 17044376608779)) (node (lf 106113677861009) (lf 16309199059) (lf 128652524994576) (lf 106113677861009))) (node (node (lf 11476885643) (lf 106114751783081) (lf 136904835670185) (lf 11476885643)) (node (lf 86321931657363) (lf 136901614280857) (lf 1117025763931635894) (lf 86321931657363)) (node (lf 10671579275) (lf 1663051) (lf 3293511) (lf 10671579275)) (node (lf 127005338443943) (lf 14564368533) (lf 102265185058846) (lf 127005338443943))) (node (node (lf 25840603750407) (lf 63225610018867) (lf 15906726061) (lf 25840603750407)) (node (lf 47832447049751) (lf 12550750362) (lf 3162371) (lf 47832447049751)) (node (lf 18144022454287) (lf 15906513101) (lf 3309923) (lf 18144022454287)) (node (lf 11879653513) (lf 66526426882121) (lf 126456051843126) (lf 11879653513)))) (node (node (node (lf 11208302727) (lf 11879686315) (lf 14832738461) (lf 131955757547606)) (node (lf 26939175854089) (lf 16443187381) (lf 16443662563) (lf 26939175854089)) (node (lf 84122774184073) (lf 1745101) (lf 3178789) (lf 84122774184073)) (node (lf 35736342732825) (lf 132505178595529) (lf 3539321) (lf 35736342732825))) (node (node (lf 110511187435657) (lf 96768768655502) (lf 15504007335) (lf 110511187435657)) (node (lf 10134659219) (lf 35737953558569) (lf 16443416757) (lf 10134659219)) (node (lf 87421711769747) (lf 7047094345) (lf 3522871) (lf 87421711769747)) (node (lf 864779649611399312) (lf 16309182611) (lf 105563317338136) (lf 864779649611399312))) (node (node (lf 95118293049483) (lf 132504104607919) (lf 130307900334251) (lf 95118293049483)) (node (lf 954848893111279762) (lf 9150449853405433594024) (lf 1693419987324829752) (lf 954848893111279762)) (node (lf 6862900449933387776138) (lf 15772278987) (lf 3457359) (lf 6862900449933387776138)) (node (lf 1035927981531660455) (lf 1540279456911474710) (lf 1294366) (lf 1035927981531660455))) (node (node (lf 113809185431691) (lf 102816619602099) (lf 1974385) (lf 113809185431691)) (node (lf 87421443301511) (lf 35738221912093) (lf 3293443) (lf 87421443301511)) (node (lf 1288046537603203086) (lf 1504246261309063238) (lf 3457383) (lf 1288046537603203086)) (node (lf 8560118009301034123400) (lf 136903762026649) (lf 128655343566906) (lf 8560118009301034123400))))) (node (node (node (node (lf 1138823) (lf 129204361732267) (lf 14832787659) (lf 1572928)) (node (lf 113811198713999) (lf 133603213598867) (lf 132507057856689) (lf 113811198713999)) (node (lf 100615985488019) (lf 1441187618913386528) (lf 3514795) (lf 100615985488019)) (node (lf 87971601793166) (lf 114363102478478) (lf 3375473) (lf 87971601793166))) (node (node (lf 11208417415) (lf 15906218125) (lf 194621209395299) (lf 2031736)) (node (lf 6493974569610265067656) (lf 1396146674501828630) (lf 16309313715) (lf 6493974569610265067656)) (node (lf 7969714099905612644488) (lf 12027736546106405347334) (lf 3440943) (lf 7969714099905612644488)) (node (lf 106113677910173) (lf 1080978823360118928) (lf 86871082516496) (lf 106113677910173))) (node (node (lf 2885902347) (lf 35737416622097) (lf 13282160193960348811304) (lf 2885902347)) (node (lf 12013723795) (lf 66524279021593) (lf 2039991) (lf 12013723795)) (node (lf 10537361555) (lf 14564335817) (lf 3506497) (lf 10537361555)) (node (lf 12081004712) (lf 7852433429) (lf 136349643374616) (lf 12081004712))) (node (node (lf 918828892453707914) (lf 132504104607913) (lf 129758144315562) (lf 918828892453707914)) (node (lf 30238650343447) (lf 4094124059) (lf 876603) (lf 30238650343447)) (node (lf 720662262378037388) (lf 5436448843) (lf 3359063) (lf 720662262378037388)) (node (lf 3825541159) (lf 14430134471) (lf 105564793733166) (lf 3825541159)))) (node (node (node (lf 1105927) (lf 129205167055019) (lf 14765670602) (lf 117661569302606)) (node (lf 96217938911367) (lf 7852171315) (lf 132506990543024) (lf 96217938911367)) (node (lf 6715326495144419672198) (lf 12953518256) (lf 3490073) (lf 6715326495144419672198)) (node (lf 18144022470681) (lf 62127843434573) (lf 3539313) (lf 18144022470681))) (node (node (lf 22541666230281) (lf 1360113478899384334) (lf 1892455) (lf 133057014022256)) (node (lf 7674638256168252833928) (lf 12416639155) (lf 66528306159701) (lf 7674638256168252833928)) (node (lf 7969822190145161560200) (lf 127007083520135) (lf 3162419) (lf 7969822190145161560200)) (node (lf 88521223381137) (lf 1522279351851835410) (lf 117657408552976) (lf 88521223381137))) (node (node (lf 10403045515) (lf 62126769446929) (lf 136905372803273) (lf 10403045515)) (node (lf 14161436819) (lf 106115288719513) (lf 1892567) (lf 14161436819)) (node (lf 102815008776339) (lf 14564270217) (lf 3227973) (lf 102815008776339)) (node (lf 56628003266567) (lf 14295916693) (lf 126454307012636) (lf 56628003266567))) (node (node (lf 43433863553039) (lf 8855234388183685070992) (lf 132507057873101) (lf 43433863553039)) (node (lf 47830836371475) (lf 102816351084699) (lf 1999068) (lf 47830836371475)) (node (lf 990879889489035404) (lf 14832738507) (lf 3539287) (lf 990879889489035404)) (node (lf 11879653543) (lf 972895731106496662) (lf 113261912113206) (lf 11879653543)))) (node (node (node (lf 2617434119) (lf 1053944579064430763) (lf 14094516378) (lf 136353267253326)) (node (lf 6420178585566483398790) (lf 12148170901) (lf 64329148424243) (lf 6420178585566483398790)) (node (lf 7896026205551422750854) (lf 178126521466952) (lf 3473695) (lf 7896026205551422750854)) (node (lf 35736342749209) (lf 12396576851988690042896) (lf 3375481) (lf 35736342749209))) (node (node (lf 92919001325703) (lf 792729753094504590) (lf 1612345848116068390) (lf 92919001325703)) (node (lf 1812127763) (lf 828762948696850582) (lf 16443662517) (lf 1812127763)) (node (lf 32437673631771) (lf 963883583378350214) (lf 3424567) (lf 32437673631771)) (node (lf 725166411895472272) (lf 14295916691) (lf 131951059927056) (lf 725166411895472272))) (node (node (lf 13624369291) (lf 97318524493969) (lf 1117020816129196200) (lf 13624369291)) (node (lf 117108257235091) (lf 106115288604825) (lf 2039929) (lf 117108257235091)) (node (lf 12550660251) (lf 1486246156249423882) (lf 3244363) (lf 12550660251)) (node (lf 127004935774343) (lf 16443482325) (lf 105563719991326) (lf 127004935774343))) (node (node (lf 43432789794823) (lf 32439284424723) (lf 16175177933) (lf 43432789794823)) (node (lf 47832446984199) (lf 102816283967642) (lf 3187075) (lf 47832446984199)) (node (lf 1288047087694594070) (lf 15906611405) (lf 3342691) (lf 1288047087694594070)) (node (lf 15637815465) (lf 66526426882073) (lf 131953610063926) (lf 15637815465)))) (node (node (node (lf 13355786375) (lf 11611234445) (lf 1810589) (lf 1884262)) (node (lf 88520417992841) (lf 16443154581) (lf 16443662547) (lf 88520417992841)) (node (lf 101715094462613) (lf 14228750536) (lf 3195173) (lf 101715094462613)) (node (lf 35736342732817) (lf 114912858284177) (lf 3187075) (lf 35736342732817))) (node (node (lf 110512261243017) (lf 96218677297294) (lf 15503777959) (lf 110512261243017)) (node (lf 10403094675) (lf 35737953558553) (lf 1117027414004367540) (lf 10403094675)) (node (lf 87421711769739) (lf 14027399367) (lf 3350935) (lf 87421711769739)) (node (lf 160532187676712) (lf 1089988771796639890) (lf 117657945423896) (lf 160532187676712))) (node (node (lf 112710479093899) (lf 132503030849681) (lf 130307900137643) (lf 112710479093899)) (node (lf 954862087250813074) (lf 9150418326558640242840) (lf 16712114361) (lf 954862087250813074)) (node (lf 121506840682651) (lf 13893197963) (lf 3490127) (lf 121506840682651)) (node (lf 1035927981128999046) (lf 1540279456911376406) (lf 126454441230366) (lf 1035927981128999046))) (node (node (lf 87420906365063) (lf 102816485367955) (lf 1657386792527921232) (lf 87420906365063)) (node (lf 100615985504407) (lf 1581121) (lf 3326211) (lf 100615985504407)) (node (lf 88521357615255) (lf 1504246261309063182) (lf 3506535) (lf 88521357615255)) (node (lf 1400875) (lf 136903761928345) (lf 133053390143546) (lf 1400875))))) (node (node (node (node (lf 1204359) (lf 102815948431499) (lf 14832787611) (lf 126456722931776)) (node (lf 96217938911371) (lf 837769598330101906) (lf 132506789224625) (lf 96217938911371)) (node (lf 118208171532435) (lf 1441187618644951072) (lf 3547567) (lf 118208171532435)) (node (lf 87971601760398) (lf 114363102445710) (lf 3441009) (lf 87971601760398))) (node (node (lf 13355901063) (lf 1433647) (lf 15705358563) (lf 131956831289446)) (node (lf 7674566190327676371080) (lf 1396146674501730326) (lf 16309182643) (lf 7674566190327676371080)) (node (lf 7969822190145161576596) (lf 127007486189767) (lf 3457327) (lf 7969822190145161576596)) (node (lf 88521357598865) (lf 1080978823360086160) (lf 95667175669776) (lf 88521357598865))) (node (node (lf 5033385995) (lf 62126769446959) (lf 13282196222757367775272) (lf 5033385995)) (node (lf 14161207443) (lf 106115288719541) (lf 1990887) (lf 14161207443)) (node (lf 102814874558603) (lf 15638077641) (lf 3522881) (lf 102814874558603)) (node (lf 1368103) (lf 14564368595) (lf 86871887822876) (lf 1368103))) (node (node (lf 1171471) (lf 132504104607889) (lf 129207784521898) (lf 1171471)) (node (lf 47830836387863) (lf 3959840811) (lf 16443613405) (lf 47830836387863)) (node (lf 8117288054694580748428) (lf 7315497035) (lf 3424599) (lf 8117288054694580748428)) (node (lf 3288670217) (lf 118211661586583) (lf 1425454) (lf 3288670217)))) (node (node (node (lf 4764803079) (lf 129204361715851) (lf 14765670554) (lf 1687630)) (node (lf 113810124955783) (lf 4094107701) (lf 132506722107568) (lf 113810124955783)) (node (lf 7896026205551489900690) (lf 12953518240) (lf 3522841) (lf 7896026205551489900690)) (node (lf 18144022470673) (lf 44535523155985) (lf 3309941) (lf 18144022470673))) (node (node (lf 9740205152083120300038) (lf 1360112928808026126) (lf 57731273252903) (lf 136355548954736)) (node (lf 1812111379) (lf 100617327796375) (lf 1675403390463148084) (lf 1812111379)) (node (lf 1269787) (lf 127008023109831) (lf 3309875) (lf 1269787)) (node (lf 106113677893785) (lf 14430150867) (lf 1179664) (lf 106113677893785))) (node (node (lf 11476787339) (lf 106114751783085) (lf 136905372803241) (lf 11476787339)) (node (lf 7748434236364146507923) (lf 106115288703129) (lf 1892535) (lf 7748434236364146507923)) (node (lf 10671579283) (lf 15638012041) (lf 3293509) (lf 10671579283)) (node (lf 100617059377319) (lf 14832836821) (lf 136349911810076) (lf 100617059377319))) (node (node (lf 25840603750411) (lf 8855301943827363070096) (lf 132507057873069) (lf 25840603750411)) (node (lf 47832446984211) (lf 12550815914) (lf 1933532) (lf 47832446984211)) (node (lf 1302559) (lf 15906480331) (lf 3318163) (lf 1302559)) (node (lf 12416524455) (lf 1777753) (lf 117659958689846) (lf 12416524455)))) (node (node (node (lf 9597689991) (lf 1053937981860438154) (lf 1810645) (lf 1753174)) (node (lf 7600842263877932630150) (lf 16443154611) (lf 7718199347) (lf 7600842263877932630150)) (node (lf 84628054252200188107210772) (lf 1679561) (lf 3490079) (lf 84628054252200188107210772)) (node (lf 35736342749201) (lf 132505178595533) (lf 3424633) (lf 35736342749201))) (node (node (lf 110511187370119) (lf 96768768688294) (lf 1612345298024710182) (lf 110511187370119)) (node (lf 3422773267) (lf 1515577) (lf 16712114389) (lf 3422773267)) (node (lf 32437673615379) (lf 1035945575462789254) (lf 3473719) (lf 32437673615379)) (node (lf 864779649745649816) (lf 16309215443) (lf 86871619387416) (lf 864779649745649816))) (node (node (lf 13624500363) (lf 132503030849705) (lf 1117024664621220008) (lf 13624500363)) (node (lf 99516339658901) (lf 136902151184553) (lf 1693419988130267192) (lf 99516339658901)) (node (lf 12550627475) (lf 13893214411) (lf 3359055) (lf 12550627475)) (node (lf 100617059360903) (lf 14832803989) (lf 113260301500446) (lf 100617059360903))) (node (node (lf 43433863667727) (lf 63225610002451) (lf 16175177901) (lf 43433863667727)) (node (lf 87421443301523) (lf 35738222026781) (lf 3195139) (lf 87421443301523)) (node (lf 1288047087694594062) (lf 15906480269) (lf 3359079) (lf 1288047087694594062)) (node (lf 15637881001) (lf 119311441764505) (lf 136351656640566) (lf 15637881001)))) (node (node (node (lf 10134610055) (lf 15906218155) (lf 14832803997) (lf 1917034)) (node (lf 97317584773263) (lf 1098979476296319124) (lf 16443662515) (lf 97317584773263)) (node (lf 119307280507029) (lf 1630279) (lf 3309861) (lf 119307280507029)) (node (lf 35736342700049) (lf 132505178579089) (lf 3219847) (lf 35736342700049))) (node (node (lf 900812294115631238) (lf 1450033) (lf 1044962122311188646) (lf 900812294115631238)) (node (lf 12013707411) (lf 66524816023607) (lf 2040051) (lf 12013707411)) (node (lf 102815008792731) (lf 14564270279) (lf 3375425) (lf 102815008792731)) (node (lf 1417385) (lf 5973385299) (lf 1245208) (lf 1417385))) (node (node (lf 95118293082253) (lf 106114751766673) (lf 129207851638955) (lf 95118293082253)) (node (lf 954862087519248530) (lf 1531963) (lf 1121530463204868280) (lf 954862087519248530)) (node (lf 86322065875085) (lf 129206509461643) (lf 3539279) (lf 86322065875085)) (node (lf 1035927981531652230) (lf 1540278906820018198) (lf 128653464518686) (lf 1035927981531652230))) (node (node (lf 96216999387271) (lf 133603213615283) (lf 1657386792527921200) (lf 96216999387271)) (node (lf 118208171548823) (lf 35737953509409) (lf 3350935) (lf 118208171548823)) (node (lf 88521357615247) (lf 1504246261309030414) (lf 3539303) (lf 88521357615247)) (node (lf 58827026571307) (lf 1117012018962530504) (lf 136351925076026) (lf 58827026571307))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18c62d782490bcd 0x1796124824d0bc9 0x17942d382470b51 0x16a61a2831c8b4f) (w 0x17961c4833d0709 0x14422bbc5a10aed 0x18ce29f85118b42 0x1664292463582ea)) (q (w 0x189231bc5790a4b 0x14fa31cc61d0886 0x13c04a463b8b42 0x18fe06182f08c7b) (w 0x15122a3c5070a8d 0x151628b83070a0a 0x1504320c5990b2d 0x191618384d70c87))) (q (q (w 0x161e2cb85990b0d 0x148a2cbc3f90639 0x14442ca46478b42 0x192e2d085948c93) (w 0x148a326c5770b29 0x192c29945238c76 0x192e1ad840c8c77 0x16a2327c3b70819)) (q (w 0x16121b5c38706d6 0xe7418e46518b42 0x141c28c46538732 0x1956106823c8a33) (w 0x161232bc1cb0451 0x91c18346598c8e 0x149c2c585148cb7 0x197e07d81868cbb)))) (q (q (q (w 0x16ba1b5c36b0711 0xa140054661832e 0x14b62ce852c8cc7 0x11fa332c2bf0545) (w 0x5da2c3c4db0b0e 0xa4c14346678cba 0x19ae10f84ea8cd3 0x1532336c46b0911)) (q (w 0x11ac230454d8b26 0x19c616781c48cdf 0x612339c0ff030d 0x162c2ad46758126) (w 0x162e13283128ab7 0x14a42aec5710ab9 0x140628085348cef 0x19e60a281490015))) (q (q (w 0x19ee27782230621 0x1042338c2d50ce1 0x165a33ec41906ae 0x140c29343f787ee) (w 0x165e2a1822d0a4f 0x183c33fc0930bcd 0x14ce2d085328d03 0x1362341c63b054d)) (q (w 0x14cc29f46858c86 0x14e2344c2a70d0f 0x145c153868b8a0a 0x159e2cc85668d1b) (w 0x1a461ee868f8a26 0x16542b2c5a10ac9 0x1a5628085128d27 0x1a5e24185070b19))))) (q (q (q (q (w 0x1a2e28b868b0551 0x14aa34cc0c30229 0x93c18845078a0e 0x1a7620c831c8d37) (w 0x1892282c5050a2d 0x17c43028517857e 0x1a8612781c48d3f 0x14822a5c54b0629)) (q (w 0x103a27fc1bd09fe 0x3dc0c14521818e 0x1a82352c14d0d47 0x86c17746a184a6) (w 0x14c17746a7861a 0x5540c446a985e2 0x179c105800a8d57 0x1abe044800a8d5b))) (q (q (w 0x622358c20d046d 0x96c18646b38126 0x1ade0a781828d6b 0x14522d0c5a10aad) (w 0x1a8418846b98ab6 0x149629285348d43 0x5e229ac2610621 0x110c21a46bb8d22)) (q (w 0x1afe2a281788d7b 0x2f41eb816101bd 0x1b0614a80de82c3 0x1b0e116865d02f1) (w 0x1234245834708a9 0x1b1e13d82ee8d8b 0xb72364c5030b11 0x6d2365c1bf0386)))) (q (q (q (w 0x122c31046cd8296 0x6860d081828d9f 0xebc1f646d181fe 0x10541b683628da7) (w 0x1b56049836d881e 0x76a36bc1f104d1 0xfdc1f646d983de 0x1b761d7831c8db7)) (q (w 0xd42198c3310711 0xa4c17846df83ee 0x1496292822e8dc3 0xc28d859d09e5) (w 0x7fc100859d837a 0x8061e980de83ff 0xf4e11585230609 0x13ce27a84f30005))) (q (q (w 0xe1a27ac33d066d 0x14840c446e3804e 0x53c0054521829e 0xa9c31d84da8dcb) (w 0xe2427a83848dcf 0xaf415f85c489eb 0x1ba61cd831c8b8b 0x1852375c2c109b1)) (q (w 0x10da306c60d0986 0x23c0c344378396 0x1bbe28185368ddb 0x1bc6029805508cd) (w 0x1a7c16081a90b7d 0xe22379c6250542 0xd1c1d146f586b6 0x119a37bc48b091a)))))) (q (q (q (q (q (w 0x136a37cc04f00a2 0x11ac23146fb8886 0x155e32885568dfb 0x13a2281c5030a85) (w 0xa411d45438956 0x140e28185888ca3 0x10a22c4c46b09d1 0x10a237fc4c1097e)) (q (w 0x1a72380c4cb099e 0x1c0e206869d882e 0x1c160ab83b90829 0xa92383c0c70305) (w 0x13b2384c3030d0e 0x11a42a1470b852e 0x1c360ab840e8a87 0x8f2387c1ed0471))) (q (q (w 0x1bbc2bd471180a6 0x1bbe1e583bc8af7 0xe1a389c2cb0619 0x112424447158736) (w 0x196632c822a8893 0x16fa38bc3d509dd 0x234005471981d2 0x1c761ad84148e37)) (q (w 0x16d232fc08f0cbd 0x89c12385e9048a 0x1c7e160860a8bd3 0x15e2390c3b70829) (w 0xcbc1c445798b32 0x1a0e34184d6865f 0x622391c3cf0639 0x70c1374725829e)))) (q (q (q (w 0x12340fa845484df 0xd3418e44558912 0x14cc2c2472787a2 0x10d42bd82a68e53) (w 0x196632c84808af7 0xa92295c6970a55 0x19a418746978a02 0x1cae02d81648cd3)) (q (w 0xc4418781f105b9 0x1cbe03c81848e5b 0x13a2141c28305e9 0xd6420843d187a2) (w 0xd6c1c147318832 0x5d434783da8e67 0x1cde07381748e6b 0xb601682c50231))) (q (q (w 0x103c206805506c5 0xa9434a8178858b 0xa5c25084bc8e73 0x1cf60aa82f08e77) (w 0x158239fc1af061d 0xe561ca83150a9a 0x8f22a6c29705dd 0x1341c245618e1e)) (q (w 0x11c4230470f80aa 0x1d0e0d381868e83 0x119a3a2c1410309 0x1a54152474786c2) (w 0xf6c34781788e93 0x1a4634881748e97 0x844141474d81e6 0x15462a883148e9f))))) (q (q (q (q (w 0x14ea2b5c5710ad5 0x8c1c1453b8a92 0x9941864751870a 0xe0c3a883368ea7) (w 0x1d5e07981748eab 0x105218ac54f0629 0x3cc152454f82b2 0x1d6e20b84e88eb3)) (q (w 0x1d7626d86430605 0x60a3afc13f05e1 0xaf41834761818a 0x1b0605f86c08ec7) (w 0xa27dc4fb0005 0x13dc00144fd89fa 0xe27c800289ef 0x6f227cc51b0379))) (q (q (w 0x147c0de451b8a3a 0x142e2cc850a837b 0x143a286c5710a19 0x167c27b450f8a92) (w 0x146e2cf851a89ef 0x154a001c5930005 0x15bc27d451d8ade 0xc562b7831489f7)) (q (w 0x13f228fc53d0a61 0xf2c39d44fd8a7a 0xfcc1f883148a63 0x14f60298216862b) (w 0x12022a4c0cb05e1 0x14ba2a9c3050a06 0x1a4c1ed452f89f6 0xd5c3aa456f89b2)))) (q (q (q (w 0x115623a845486af 0x15c61c086b902ed 0x15d22c9c6c90901 0x13c10b457589fa) (w 0xc1c32184da8b33 0x1234244823f0882 0x15be074856e8b3f 0x190e23e855706f5)) (q (w 0x13b235cc46908c1 0x84005473b8796 0x15be160856e8ecb 0x111628d85810889) (w 0x13b228dc07d030d 0x12dc2744581896e 0xc1c28184828ecf 0x107c210831c8a07))) (q (q (w 0xf461e783d08843 0x1da61a0833d0911 0x1dae24683470915 0x11823b6c36f06c5) (w 0x13ba236c46d06b2 0x13fc2c1476f88d6 0x1dc614b84bc8b07 0xbc23b9c40905e1)) (q (w 0x12d427547758296 0xd141a5866c8eef 0x1de60a382f28697 0x1dee20880cb0779) (w 0x10422a4c0cd0a91 0x2ec06f477d86c6 0x164205dc12b025a 0xfec18e477f89fe))))))) (q (q (q (q (q (q (w 0xdc42d443fb87fa 0x1dec20643fd879e 0x1dee23984ee8b53 0x1d020a2c145081d) (w 0x12e4276474186b2 0xbcc06482888f03 0xd4c35c478385de 0xdd41b7840c8d73)) (q (w 0xdc61b8831c8f0b 0x13aa3c3c15505e5 0xf1c325478988ee 0x1e2e10f8212878f) (w 0x1e361ea83cb0c95 0xc723c7c5810639 0xbc23b3c69d0ece 0x1e460ab8415019a))) (q (q (w 0xffa3c7c69d0f1d 0xffe235834b07a2 0x16221e3c3cf078d 0x13c22c4c78d0d3a) (w 0x35406747938a62 0x1e560c5830e81ab 0x5e224ac4950549 0x6c4187479781e6)) (q (w 0xc4412f86708f33 0x55c20a479b861e 0xe5c374479d8776 0xd2c1e8831c872f) (w 0x12cc276434b88d6 0xed61da840e87a3 0x13ba0a2c3bb0289 0xdcc18e46e988ea)))) (q (q (q (w 0x1e8618d84788f3f 0x60a3d1c66305e1 0x39439c47a5820a 0x1ea625a84ec8f4f) (w 0x1eae18e83750911 0x13aa3d6c0cd0779 0xa6c27547af8446 0x10c621284308f63)) (q (w 0x17da3d9c20b05e5 0x83417a42c38586 0x1ede10882f48f6b 0x13f2291c5230455) (w 0x105209cc1370272 0x52c17947b982aa 0x1ef603f823a8f77 0x6223dfc20d05e5))) (q (q (w 0xe223e0c14f01ee 0x77411e47c38116 0xa411e47c58ac2 0x1044065840c8f8f) (w 0x1aee07386ba8197 0x1f2621384a909a5 0x12ba3e5c27f05dd 0x534005477f8efe)) (q (w 0xc6420147cd82a2 0xb5418944018802 0xc3a3e7c2630807 0x97c18847d1859e) (w 0x216042823a8fa7 0x193626d864d0869 0xfae01383eb0221 0xbba0e9c1d3046d))))) (q (q (q (q (w 0x7123eac2f30192 0xc9c18e47d785aa 0xf2c25e47d98cfa 0x163c25743cb893a) (w 0xd9c23e458f851a 0x15f42ae838d06f6 0x103a1b3c5770b0a 0xe6c1c1457d8d3a)) (q (w 0x1f7614b82888fb7 0x1f7e062801f0015 0x1f860df82510d89 0x1c92295c52b0459) (w 0x1a241834725820e 0x1f8e062800a8d13 0x105420883c906e1 0x41c35b47e5867a))) (q (q (w 0x86610c859c8d6f 0x1a221f3c3e70829 0xe642d74689857a 0x1b960a986e48733) (w 0x11823f3c41d0b95 0x60a3c5c4670f16 0x1f941c247e9820e 0x54c0c247e58712)) (q (w 0x1fb620e816a8fd7 0x16723f7c35b08cd 0x1d8a0e4c1cd0392 0x98418641cd848e) (w 0x14fc29982a28ec7 0x1fce1de84148fe3 0x1fd60a0841d0821 0x153c1de83c90821)))) (q (q (q (w 0x1400481108fef 0x1fe61e483bc8223 0x1c523fdc1cb0c39 0xecc2be47158652) (w 0x1cec2be47fd863a 0xcda39dc319082e 0x113424447ff867e 0x1b403b85a49003)) (q (w 0x175c03485aa9007 0xc8c1bf48039006 0x20163fd85f086ff 0x1afa403c0f307b5) (w 0x11bc231480981ca 0x202e079873888df 0x1752406c2470c01 0x61a407c60100ee))) (q (q (w 0x1a8a408c0fb011a 0x1343b246a3829e 0x1f543b2c239046e 0x12f240ac2f31027) (w 0x13bc40bc4eb07aa 0x1c6e043871a9033 0x180e30383230c05 0x205e23988170ef5)) (q (w 0x12f240dc1a70a35 0x19ac10f87178e2e 0x207e01b8124903b 0x118a3f0c4770fc1) (w 0x80c179482188e6 0x209614982ee9047 0x122a3e6c7cd0bf1 0x4ec3f4448b88d6)))))) (q (q (q (q (q (w 0x5360a687e8904f 0x42c3f4c08d0311 0xee436a87249053 0x82c0aa88290016) (w 0xb5c0e246d5841a 0xa24178482985a2 0x1f8c04b81889057 0x20be10382f2905b)) (q (w 0xbca415c6e11055 0x13e0a88185009e 0x1f7e0c287df05e1 0x1f7a418c4b109d5) (w 0x804091404f809e 0x80607d80350256 0x8343efc37508f1 0x2094419c4ed09d6))) (q (q (w 0x7cc09148358536 0x20e61068466906f 0xdb23e4c4c70f91 0x13b2383c0090e0e) (w 0xa6c3efc4eb0fbe 0x20d641a830e9077 0x1ef241ec4070951 0x9411d47bd83a2)) (q (w 0xf541b8483f803e 0xd840a4841086e3 0xe9418b83a687ab 0xe9e18d83a2874b) (w 0x2106123844308fd 0x13ba01dc03b0249 0x13aa1b8c4eb06e2 0xb5c18648438972)))) (q (q (q (w 0x211e34e84ec908b 0xc72424c46b09d5 0x52c207484b8742 0x213e33b822c909b) (w 0xe122b7c3f50add 0xfd42dc485186b6 0xd1c22b48538bee 0x215e1fa85be90ab)) (q (w 0x216e30b88598c4a 0x176a42ec27d05e1 0x12ec18e46618cc2 0x198633086048977) (w 0x1f3a42fc1af0fa1 0x215c30b47cf8366 0x1d6e259875a90af 0x20022c7c4930b1d))) (q (q (w 0x3ec40d48018736 0x205e0e188169037 0x80241ac1c31069 0x53c38342018382) (w 0xd5e18b83568e0f 0x44a1e8c41707a1 0x802087c10f000e 0x87c23c4113800e)) (q (w 0x6ac0d9810e8403 0x1b2e365830c90c3 0x56a3b8c49f0ee1 0x1f92431c005000e) (w 0xb1c186486586b6 0x10d2434c1c510cf 0x15c27a486b8646 0x3f607e818290db))))) (q (q (q (q (w 0x118c23080570425 0x21be0d2830e8427 0x1c52223c583088d 0x4240054583811e) (w 0xe4c3074871820a 0xd7c27a48738b5e 0x1024230435f800a 0x205243bc46b10eb)) (q (w 0x5740da4879841a 0xdde1bb806490f7 0x1b1c43ec53d05e1 0x994389487f8386) (w 0x11dc38b87889103 0x8d415582ee8e2f 0xaae13d81c4846b 0x8c636382310619))) (q (q (w 0x194604886510711 0x135a3c4c8530bdd 0x4c427e48538886 0x52c20844fd8266) (w 0x153e1b0854e9107 0x20ea442c07f0479 0x1e8425e483b8386 0x20623d0c7df1032)) (q (w 0x175a443c7a10446 0x3a437348898646 0x1f52445c2c107ea 0x72c2f6488d8406) (w 0x18dc116488f8c22 0x139427085fc8c6f 0x15c3f945fd8c3e 0x1e1c0aa82170012)))) (q (q (q (w 0x1fce1e781b50bfa 0x1fca448c4e10c45 0x130c1fd84ed083a 0x11d424284df097e) (w 0x1ad418784eb08d6 0x11d6186826104ce 0x1d4c23a84b90389 0x137a23ac30d04c2)) (q (w 0x11dc0e246b587f6 0x13ac23a82d705a2 0x17ea16bc47509ba 0x16f223ac4e309c2) (w 0x6d22dec0f301ca 0x72c2bd45fb883a 0x16e407385ee8af7 0x64c2d745bd8b7a))) (q (q (w 0x8ac33b837c8327 0x17dc0e586288bdf 0x1d4e03b83808cef 0x3cc15347f38646) (w 0x8a402182189127 0x6ac1884043845a 0x20861048820912b 0xc1244bc3230ae1)) (q (w 0x1dc3074899848e 0x91403486be9137 0x147e28f8590913b 0x17a62f485a70c11) (w 0xc42135c1f104d5 0x74411d489f84b2 0x13e02781829143 0xeec38648a3827e)))))))) (q (q (q (q (q (q (q (w 0x229e1ad80ca914b 0x1d4209ec13d0e5d 0xd741c248a986b6 0x22b609787e49157) (w 0x95c457c2510389 0x22ce225848a9163 0x1a5a45ac22102c9 0x1a5e0ba851305c2)) (q (w 0x100a45bc4b109d9 0x14c3f244038352 0xb4418746f98df2 0x210439486649173) (w 0x1bc27d47298396 0x11ac24644fb80e6 0x17662de85d89177 0x119a45ec65d0455))) (q (q (w 0xe7c42546f98df2 0x11261d084489097 0x135c26d83c3095d 0xe7e1cf87668787) (w 0x9e245fc2bf0b91 0x82c3bc452f8a5e 0x197632e822e8ef3 0x87c17948c182f2)) (q (w 0x8fc1c580a89187 0x231e048823a918b 0x1e5a05bc0b70a5d 0x1d243ab452f917a) (w 0x1a4297474981e6 0x10de19184368a5f 0x8f2442c20d1109 0xb0c2dc48c98122)))) (q (q (q (w 0x1c7c2dd42c38b8a 0x3a42db471f8b8a 0x11ba465c3d90b7a 0x1dc0bc446f8412) (w 0x16d423585b2919b 0x233e14680b68b67 0x18b243ec87d05dd 0x117410b462d89c2)) (q (w 0x14c4461841300ae 0x52c27682f109de 0x1452298c7bb083a 0x11743b645938b26) (w 0x18dc21a476d80ae 0x72c427837e886b 0x1a1e34388928c6f 0x51c427c1430015))) (q (q (w 0x234614580b69187 0x21aa292c5250551 0x9fc178486b8396 0x11ac1a3837091a7) (w 0x173a1a3c48b1176 0xafc30a448b917e 0x9c415445cf8bda 0x86c0e245ed85de)) (q (w 0x1e8413281c4917f 0x2246448861e91ab 0x174e2ef84e50ba5 0x17e22efc1c30fbd) (w 0x9b246bc61f09ca 0x196246cc1c10386 0x172a32cc1fd08d2 0xd84005418f831e))))) (q (q (q (q (w 0x2376191862691b7 0x162a44ac25f1129 0xf5c06e458b8596 0x1c5a06ec16502d6) (w 0x11ac10947178386 0xbc439d87ac8427 0x6d40a5841d109a 0x22d618488b48f5b)) (q (w 0x119a43fc27b10fd 0x1ebc3ef48df8422 0x2386111826c8f5f 0x1dba333c6670455) (w 0x71443f887790ee 0x10a43b182ab05e2 0x238e18684cf04ca 0x146a3f5c0790fd5))) (q (q (w 0x2240c448e58212 0x896112837691cf 0x232a1bbc2270bd1 0x51c41745e98542) (w 0x4f60d1813c905f 0x2272062c0c50c7d 0x102417941a3832e 0x8c616382308c7f)) (q (w 0x712028c0510fed 0xc641d3489d8d8e 0xf2418d877c874f 0x7123bec36d077a) (w 0x236444348cb843e 0x23ae46d846691d3 0x1a7427686e90975 0x23b646c88668977)))) (q (q (q (w 0xc3a477c21b042d 0x1edc00542c7858e 0x5f408481050566 0xace27185f8820b) (w 0x1c5c43f88810389 0xef422e84148f6f 0xa040aa873b0f0e 0x23840f68105056a)) (q (w 0x161c15b830d11d2 0x2164312881908d2 0x18c447686170352 0x133c31086390356) (w 0x1cf2082c6230566 0x1edc235881904f6 0x89c31181050566 0x22242ee41058996))) (q (q (w 0x1ede08285da8b0f 0x232c10f88d50e25 0xbca389c81905e6 0x8ac0bb81fd025e) (w 0x11fc2c685070a32 0x188440c863908d2 0xc34471823f11b2 0x16bc03487ad059a)) (q (w 0x416082818b044e 0x183c39980a10de9 0x1cda43fc31f0646 0x183c28c835b115a) (w 0xf7403380770ada 0x16fc073887f0d76 0x187408281b310b6 0x22443db818b099e)))))) (q (q (q (q (q (w 0x132c31182b30c2e 0x4f400540e7898a 0x4f615682ee820b 0xc3a156c2b30c45) (w 0x232c44e46bb81ce 0xab440c888708e6 0xb1c35d82cb0622 0x162c0e2447381ce)) (q (w 0x39c16384730a6a 0xe4c1bf40e7898a 0x39e26580e68727 0x6d2239c1cf0d61) (w 0x5640a5800b00fe 0x22343c3823505e6 0x83444e458b8406 0x18641fa85c08d77))) (q (q (w 0x16bc0c785da8c33 0x6360c685ca831f 0x39e26880e70bcd 0x1c4c465817f0469) (w 0xc3443382cb1032 0x8c40be82b4846b 0x94c44382ab05e2 0x5f611a8309049e)) (q (w 0x2a11ac2590f59 0x82c0be82350202 0x8c415a80c30d8e 0xaac44382f10612) (w 0x5f60738253049e 0xb34165858b0389 0x39c0be830d10ce 0x1aec129847282fb)))) (q (q (q (w 0xb1c4434231902e 0x8c4268817d0622 0x1f84434417d81ce 0x5f2118c88104b6) (w 0xab407382310996 0x94c18940e78996 0x39e26780e682fb 0x1d0a118c1a70d49)) (q (w 0xa0400542358106 0x55c00542c785e2 0x34c0d681228597 0xc4e1ad878a859b) (w 0xbd2239c20f0e8d 0x103a2c5c20d0502 0x132c31646a5883a 0x162c005462b8c56))) (q (q (w 0x115622a831c8b17 0x73e12b81cf046d 0x4a2316c7b3058d 0x180235dc33f0686) (w 0xe5c1c146038c06 0x15402684f48d8f 0x1c4e0a988e680ab 0x1cde00481590fed)) (q (w 0x16a21dac14f0769 0x165a1b7c31b06de 0x1c322cbc65b048e 0xd7439b43b98772) (w 0x17662f485d88e1b 0x146a027c155009d 0x4440c4451b8216 0x2ac11080648bd3))))) (q (q (q (q (w 0x12fc3c140a7814e 0x1d0e04781888443 0xccc37a47478216 0x4ac14c80de8667) (w 0x1c7c2f5478b824a 0x65c0c885a28e3f 0x16fc0c985da8f5b 0x16fc0cf85ae8327)) (q (w 0x5f616a817c833f 0x18142e581910bb5 0x1ede34681748f67 0x1f8606980f90249) (w 0x18123fbc46b0ed5 0xb0c1834867833e 0x9fc10181c490d3 0x22063bc87a290ff))) (q (q (w 0x21fe179887f05e1 0x222602c805f042d 0x2202368c13f0da1 0x20523bcc779109e) (w 0x72c2fa484f847e 0x1a3446648818c4e 0x1692446c0e50d1b 0xc1a2e3c5c7033a)) (q (w 0x72c446484f909e 0x22762278488911b 0x8f22e3c7ad0b8d 0xa04157800b003e) (w 0x22b611c85e68f5b 0x16f62de85d90ba1 0xf7a292c1cb0a49 0x5c1a845d98d1e)))) (q (q (q (w 0x202c2dc40238046 0x840ee45b98b6e 0x8d611a85e68d1f 0x5e2052c1b70149) (w 0x235603488bd917a 0x11400a81e50431 0x5dc116822b016a 0xa3c28c850702f2)) (q (w 0x1160f58446802b 0x151c18380150609 0x45c0578174802b 0x35c0b240af81c6) (w 0x4941fe80ac816b 0x12bc28f827881c7 0x7ae0d4818283cb 0x86628985011125))) (q (q (w 0xa3e1a2833f0e65 0x71219fc1d70ca9 0xd1610588230ac2 0x2a223c55706f9) (w 0xe7a257c10b020e 0x14436439f8742 0x1e0a1d0c2170b32 0x7c4247451f904a)) (q (w 0x113e22784df089e 0x1cda2abc0230e29 0x1f222ccc21700ae 0x1c7a39bc4a90e02) (w 0x166410a471f8586 0x15c60978570842b 0x113a2ccc7830bf9 0x14860e2852109ce))))))) (q (q (q (q (q (q (w 0x71418e84b7089d 0xd74290800b0e2a 0x113e2618357070a 0x24c290c3a10b31) (w 0x130c26284bf089e 0xed2227c46b0982 0x17f21dac31d0d3a 0xed422684df0dc2)) (q (w 0xd5c25f800b029e 0x12e423584c10986 0x2244554599889e 0x16642c188468f93) (w 0x113e3e4844f0972 0x16022c1c8010ecd 0xd5c3c745818d3a 0x95c29045998986))) (q (q (w 0x11ac26184bf038a 0x123e2478477098a 0x33e2028409019d 0x33e06787910bf9) (w 0xef4387835d0829 0x13b408780cf0016 0x137c149829905a6 0x11342ab848f0972)) (q (w 0x11ac22785990632 0x130c1ab858308ee 0x33e26084bf098a 0xe5c25b839b108d) (w 0x11ac1b840cf819e 0x33e067860e86af 0xdc607281950d11 0x5ea226c5cf0c01)))) (q (q (q (w 0xb5439f444f80ee 0x57c00f8124891f 0x57e01880ad0156 0x205225bc54502ed) (w 0x148a290c203049e 0x148e123865b00ee 0x151611c868f046d 0x147a2c1c0cd0511)) (q (w 0x20c428f4599903a 0x213a2e7c21b0446 0x76446445fd841a 0x1a3e0ac800a8d13) (w 0x1bf2387c54d09d5 0x1ec440c478f841a 0x7a60f484448f93 0x122411f84410c89))) (q (q (w 0x11ac29e4445891a 0x12263d888250dc2 0x5dc0bc80f109f9 0x17dc37d85f289fb) (w 0xe441c685508a7b 0xc3c0f888be871b 0x10ac21f43918622 0x1f543474551898e)) (q (w 0xb2a2f9c1d70c5a 0x75c31685f30416 0xac615882f48be7 0x134411e804d00a1) (w 0x82c00485f30996 0x4f609e82b480a3 0x1e82073c4c501cd 0x65c44b42f58d62))))) (q (q (q (q (w 0x4bc1a985e10c26 0x119c033808d0122 0x221c32a820d0f7e 0x9542da84290c4e) (w 0x221a0cbc1bf05ea 0x80c11b822308c6 0x134430d8197038a 0x132c2678429098a)) (q (w 0xa04005827b0be6 0x4f4073860900a2 0x83431540518be6 0x1e82028c051027b) (w 0x18d418141979076 0x8f402687ac8503 0x14417782f3055e 0x8441794051827a))) (q (q (w 0x8f624f82f0827b 0xbbc157c49f09d5 0x139427085f90c46 0xbd630f82230436) (w 0x1b122dac4910e2d 0x1eda2f9c1bf08ee 0xc3418882b70316 0x176c39480f30c0a)) (q (w 0xbcc3c38271025e 0x72c234821f05de 0xadc186869e8bef 0x17dc2a285e68c37) (w 0x17c40df84eb0cd6 0x72c44945f78c3a 0x80c2ed853b0bce 0x135c17781550b36)))) (q (q (q (w 0x17dc255849f047a 0x17cc31086390c36 0x17c4312861d0c2e 0x132c25f84c70992) (w 0x139427085f90c46 0x8a217ac61f05ea 0xcb421f4229848e 0x74e12b81d2865b)) (q (w 0xbba017c1e7005d 0x129421384eb08b6 0x33a0f3c4c70936 0xefc1d640cf8696) (w 0x195a1d6c3dd07be 0x151c283830505c6 0xe6c2c4839685c7 0xe6e1ad86f8860b))) (q (q (w 0xdb21dfc4470901 0x111e00481570a92 0x13b2252c41d1105 0x6b401d45498dde) (w 0x16263c684ec8077 0x17ce45d81f50cd9 0xef406380c10251 0xf41fd82d90986)) (q (w 0x179201ec319062e 0x1b841c840c186b6 0x4fc17981a510de 0x69615e8808827f) (w 0x83411c81ed0ca9 0xc3c14983908473 0x49c1a6872285b3 0x7f433345f78246)))))) (q (q (q (q (q (w 0x186e17882ef025e 0x186a315c14302c9 0x125c2b7461b848e 0x11c435a456f8926) (w 0xb4e16988430972 0x18b607985d90f2d 0x9ec0e788af046d 0x176c0ca860484f7)) (q (w 0x87410b46358b7e 0x2034309421d8152 0x1a3e03b85dc8c8b 0x6d2358c8730c41) (w 0x83423146b58a62 0x11619d80448d8b 0xcee0f786e10389 0x152377c0e907b9))) (q (q (w 0x18fc3854055800a 0x1b0c2ed46f985de 0x712318c6210c62 0x97c47782630a9a) (w 0x1e0a37dc2670f5e 0x106437447238386 0x1ca63f8865a8dd3 0x15f22c0c3190b01)) (q (w 0x6222bec319075e 0x1e360aa808d0212 0x1c52270c4e10c3d 0x1b543c347158102) (w 0x1eb6062800a8dab 0x1eca3d7c4cb1121 0x12fc44847f18d4a 0x227c37d83109003)))) (q (q (q (w 0x5640aa818f0f66 0x235c3ba818b05e2 0xdbe1ba836e8df7 0x8820d2c1950349) (w 0x6b40af4221898a 0x6b60e1848882bf 0x54604381510689 0x233a1a2c1c30b31)) (q (w 0x224c3ac84d90022 0x8f425443758082 0x12a604888a08913 0x7922ccc0fb0fd1) (w 0xa9414683c50162 0x3a416086eb022e 0x15b429d850f07ea 0x1872058c5650b2a))) (q (q (w 0x5040d041e5898e 0xa3639e88d68343 0xf160e584431115 0x21f425a825b0bbd) (w 0xbbc188821b0722 0x20f2287c89111ae 0x177e17884ed03ce 0x6d2375c76d0819)) (q (w 0x1bac25480850ef2 0x94c186867103de 0x13bc10f88cb10fa 0x12d4177850f051a) (w 0x21644885df093a 0x8ec43d807f0595 0x94c186867103de 0x14c146887d038a))))) (q (q (q (q (w 0x22442ef84b505de 0xbd417880850a1e 0x4bc178408591ae 0x143e079873505eb) (w 0x1bae44884bf0c49 0xc7434e878509dd 0x110422186ce8ef3 0x1a7c18384d7047e)) (q (w 0x190429f86050c3a 0x17c43ab85130a22 0x1de418b82c509ce 0xde404286fb0f5e) (w 0x4bc26384b30956 0x13541ec8737047a 0x176c46b88910dd6 0x9040f442c5851a))) (q (q (w 0x12ce17888d683d3 0x1d5a1bac3750f2d 0x1ebc2f842f585ea 0x79619181e48d9f) (w 0xf7c2b6851905e9 0xeac46b86fb03ca 0x1b3c0798891058a 0xb16263858683cb)) (q (w 0x79614681e50bb5 0xc922c3c0850c09 0x2e41ef4325885e 0xf0c13c80b9864a) (w 0x13e428e85910a5a 0xbec0f181bd09fe 0x14fc18183070516 0x144400686410ace)))) (q (q (q (w 0x1edc00585cb0a26 0x5640a587570e92 0x1a7c07984b3025e 0x1bec24887af0be2) (w 0x79426a82df010a 0x229437583f30b0e 0x1d5a042c89111ae 0x12ac09784d90c92)) (q (w 0x143c1d58737081e 0x235c1ec86fb1122 0xafc04286eb09aa 0x1ebc2f885870dd6) (w 0x146429d8374810b 0xeac40387350ada 0x124426c84ab0e6e 0xb7c1ec86fb1122))) (q (q (w 0xafc07984d511ae 0xc9637585870d9e 0xf74020801311a1 0xc0c3cb87570eb2) (w 0x151c28c853b0aca 0x1244192859b0b2a 0x235c16f86fb1122 0x161c36782bf01e6)) (q (w 0x4405b40138dd6 0x224c3ac82f90082 0x14ec18187970eae 0xbd2008c5470a32) (w 0xbd636788d70df6 0xf0c13c80010171 0x13e428e85910a5a 0xa2c17d81bd09fe))))))))) (q (q (q (q (q (q (q (q (w 0x1d64181830703c6 0x1444280853f1126 0xbd415f80f30a26 0x172c008856d0b36) (w 0x2244248801307e6 0x79446b82df0df6 0x1b3c15f8085083a 0xa342ed86eb0b0e)) (q (w 0x460dc812a8003 0x4e12280690ccd 0x21642f81af0721 0x2e62f2879f0709) (w 0x224400084c90c2d 0x37602480dc837b 0x7120c6c18d0b7d 0x7dc16d41e38e16))) (q (q (w 0x49c0d9803e83cb 0x1a2c466403f8252 0x8161028544824f 0x9e60c5816b0f65) (w 0x17d430482bf0c5d 0xa3607c82cc8517 0x176a166c3f70fc1 0x1dc30942f59136)) (q (w 0xafc38443258bc2 0x10443fc841486eb 0x12ce35281ba8787 0x1eaa26ac8dd0c25) (w 0x16ba1e7c3cf07fa 0x6762e58605033a 0x13e60c5817d0cc1 0x64a27fc4bf0559)))) (q (q (q (w 0x34c31544f989f2 0xc8c079857a8a1f 0x14b63c4853c8a3b 0x92603682490c6d) (w 0x12f626484bd09d5 0x14f609582990249 0xe422c3c69502f5 0x164617882f304fe)) (q (w 0x166e448827f0379 0x176a0cdc19b0b95 0xd2a2f2c5f10e92 0xa3c18e434b8dd2) (w 0x17cc13443c7878e 0x131c448462b9176 0x192633187b48c6f 0x62c0ce87450cc1))) (q (q (w 0x118432c84668d2b 0x1b3e1ab866c8cb3 0x192a375c0e70c09 0x21941d988630842) (w 0x4243a146fb8632 0x2244048833e8e6f 0x55439b433f8996 0x5d407681c88e6f)) (q (w 0xbec28385190452 0x154c2c6806f05f2 0x16cc2d384810c36 0x179c2d685a30b62) (w 0x7f4176801308d2 0x179c214846108ce 0x1d441c5812f08b2 0xd6c1e1814b0b8e))))) (q (q (q (q (w 0x19c06083a88027 0x91418285e10cb2 0x10a43a080130b4a 0xd6c3a8838b099e) (w 0x39c19f85e70f5e 0x4e39b84cb0dd6 0x118405c869d0b11 0xd6c26780c10852)) (q (w 0x872076c0810996 0x3b444841c991de 0x4e00380130996 0x22fc15582c90569) (w 0x87600f86e281db 0xab215ac5610bcd 0x70406f42c98996 0x134400942f98252))) (q (q (w 0x134438640138592 0x132c00982c7067f 0x4c265833f0596 0x1c72009c4cb055a) (w 0x9ba061c0c70186 0x7e422b426f8382 0x3fc0f541f9869e 0x16fc445862483d7)) (q (w 0xa5c3b942ad8be2 0xd3e38e8890867f 0xbca22bc8d90619 0x22e41c84085810a) (w 0xa6614c81648aa7 0x18aa189c39b0625 0x1be43c145618e2e 0x1626073820d1072)))) (q (q (q (w 0x19522d1c76d09dd 0xa9a012c025003e 0xfd437745a58582 0x16b6106854c8b4f) (w 0x22122d8c8791121 0x3740c245b383b2 0x135c17f848281bb 0x171e263862285ff)) (q (w 0x188a30dc4bf0c45 0x5540da462b8992 0x1efc2d684ed02ba 0x94c0e2883504b2) (w 0x16c4448825b049e 0x5fc04687a28b63 0x205417681bc811b 0x39c2f846e390f2))) (q (q (w 0x9c42dc87a70ddf 0xc440c584c90c2e 0x1c5e073830d056e 0x14e42b582c507b9) (w 0x178c2e883f5054a 0x198c46385b90e2e 0x8cc37182f104e2 0xc440c582b700ce)) (q (w 0x20a430b88150416 0x39c2de830d0a42 0x12d42ef42338992 0xcec0f782ed038a) (w 0x8ec0468232858b 0x148440a820b058a 0x14843388311061a 0x12d4419408d861a)))))) (q (q (q (q (q (w 0x94c12781c50f96 0x2a046c08d04b6 0x10a410686890e1a 0x8ee0ac87be8467) (w 0x17c431085930ead 0x19540bf86b10bb6 0x8cc11d800b03b2 0x4bc3ea85890852)) (q (w 0x1f7c23487bf041a 0x234073861709d6 0x20d40c58259047e 0x5fe12d8253038a) (w 0x5fc14b85ad0379 0x16c20bfc253038a 0x2340bf830d0ce2 0x5fc101872282ff))) (q (q (w 0x2242046c0e7011a 0x5fe07387230412 0x19ac10d84b10d95 0x173c396423381ce) (w 0x70c073830f0622 0x22dc47086ca8477 0x9660df80e709de 0x5fc0d481550b21)) (q (w 0x3cc0348586858b 0x176c2f885af0eb2 0xadc09782ef04e2 0xc3c2c887d30722) (w 0x179c0bf81c30c2e 0xcee162808d01ce 0x9c417782090379 0x62c16286170bca)))) (q (q (q (w 0x12c607382b70676 0x16bc2ed80691015 0x4bc17882710be2 0x2342f386170962) (w 0xcec0d9818b058a 0xaba162c0e7056e 0xb14353830d0446 0x1e1c0da42af82fe)) (q (w 0x1d8c12f825902ba 0xbcc11d808d061a 0x8ce0bf82af0466 0x6fc0e184bf05b9) (w 0x39c0bf82af0466 0x211413185fa82ff 0x1e0c1c8817f038a 0x8ce25c84bf01ce))) (q (q (w 0x1e0c144845d0f21 0x1f7c27580e7097e 0x8ee16b817f0466 0x96622e82ed0785) (w 0x9f412c86f908cd 0x13ac37f84bf0476 0xb5c0bf82330fbe 0xf5c05e80da8477)) (q (w 0x966168829e81b7 0x71442282630369 0x154c0ae80db04b2 0x8cc11d82f105de) (w 0x11743dc40db82fe 0x13ac07387830b06 0x23820aec2d70fbe 0xa4c186830f0356))))) (q (q (q (q (w 0x13ac39e815d0382 0x1c74416415d85ae 0xbb40038009042e 0x6ac39e87dd0b06) (w 0x57425c87830722 0x5fc04680e701b6 0x23542ed40db897e 0x1cf4366415d8b5e)) (q (w 0x39c3c1839105e2 0x7144228263097e 0x8ce0bf80db0f02 0x16bc31082490c1d) (w 0x1ac42f3861d0be2 0x85c22e84128477 0x1f742c182ed0012 0x13bc3c087830466))) (q (q (w 0x39c25f80db09da 0x115a06dc17f011a 0x8ce07387830a3e 0x144c0fe85010bd9) (w 0x9260e581791182 0xa6c14985df09a5 0x36c073830f0e5a 0x12d413f85de84b3)) (q (w 0x188422182ac8537 0xa7e31288050c3a 0x1c72156c49f09a5 0x1d0c10b800b019a) (w 0x55439e87870e26 0x185c14f85e6855f 0xb1604680db01ce 0x39c30b87190be1)))) (q (q (q (w 0x195c04d852485a3 0x21f430f827103fe 0xa6c0e28265068e 0x16bc068802d09a6) (w 0x23409f81ab0b96 0x46408b861d02fe 0x189407385f10582 0xbc32b402d8316)) (q (w 0xbcc27b81fd0a12 0x924097804100d2 0x3c01685db0f6e 0xf741ed80b30672) (w 0x14342b581170232 0xa9c29b85390a4e 0x18742f885bf0582 0x179c0c58625100a))) (q (q (w 0x36c42d8259058a 0xb4404680e70c2e 0x1e8414b87de801f 0x1e441e1402d90fa) (w 0xc7c2a8402f82aa 0xa9429c856b07ba 0x106459887d04e2 0x21f43ef849f032d)) (q (w 0x16dc2b785e28137 0x9c4178812f0eae 0x15b428c853b054a 0x116c21f831f07ba) (w 0x131c311851f0f92 0x7bc0fb80410136 0x39c131830d056e 0x2ce3a685da8137))))))) (q (q (q (q (q (q (w 0x1cd2068c7b70bb5 0x19c2ed8739092e 0x10fc42a81f90152 0x2cc18f80d1038e) (w 0x14c22d847100ca 0x1b8441287b1025e 0x6c40c582b70612 0x1be2059c1c50356)) (q (w 0x9f41e140d188ba 0x5fc0e2829b05e2 0x71c015800a822f 0x1cd428084970552) (w 0x5d43488513063e 0x45c097815902ae 0x188c42d86ef0c2e 0x5fc06d81c50536))) (q (q (w 0x13bc19f84ea822f 0x218408b40d181a2 0x2cc18680a3013e 0xa6c01680d10c46) (w 0x216c2de809b038a 0x36c00786ef0316 0x5fc0738617011a 0x28e0d585db0356)) (q (w 0x28c13381ad0619 0x216c2de809b038a 0x5fc04686170356 0x1bbc00780e701b6) (w 0x23435a409b8316 0x13aa051c0db0136 0xbc14b821508ba 0xa6c051873d0f0e)))) (q (q (q (w 0x102051c17f011a 0x112c18682b703de 0x185c05181c504ca 0x3c377817f011a) (w 0x18da020c0db10b6 0x1cf2051c2651166 0x7142cd8849052e 0x5fc02085bd0146)) (q (w 0x13aa020c00f01ce 0xbc39d845d0ee2 0x14c40da81550e7a 0x5fc046802d0466) (w 0x131c020809b01b6 0x136c312402f801e 0x71c21f86410882 0x1d5c3db831f0a26))) (q (q (w 0x16f42ed818d0e9a 0x3c30b85310e7a 0x4bc14982b70dde 0x14c18888ef08b6) (w 0x216c3d888250dc2 0xc3c06d80e70e5a 0x1182007c08d005e 0x2244017c46b01a2)) (q (w 0x76c136829b0876 0xc3407381ed038a 0x5fc338830f0366 0x12ea020c00f011a) (w 0xf3c01f409b865a 0x10fc04d86990d76 0x1c2c14a870f090a 0x134c017887d05da))))) (q (q (q (q (w 0xb5c13281c50536 0x1040d4830d01ce 0x2340bf8671061e 0xea41c2402f801e) (w 0x11c422e863d066a 0x134c0168783087e 0x199c32c85e0807f 0x23aa04dc1fd08ba)) (q (w 0x1ac4401809b0faa 0x11c404a83a9070e 0x28e09785e70de2 0x28c43e82ad0fbd) (w 0xfe01f84c7066e 0x26e35888030135 0x2f422e86bb0712 0x1bc404a800b0faa))) (q (q (w 0x179c01f831708f2 0x26a01fc699025e 0x18f4477845d09ea 0xfc260822100a6) (w 0x2364097823f0bce 0x137a01fc26d03ea 0xfec22e840d09ce 0x16041b788ef077a)) (q (w 0x7d446c84bf0442 0x23418781b304da 0x5fc0078671061a 0x1a742a487028137) (w 0x1c07384d3065a 0xf2c273840c8147 0xbb422e80a30bbe 0x26c13681f511b2)))) (q (q (q (w 0x10401f8005000e 0xc340c581b30352 0x19c4187802f01ce 0x28e007808d02fe) (w 0x119c24f863f09d9 0x39c05182ef0f06 0xc34046802f11b2 0x5fc338830f0366)) (q (w 0x127c01640a3801e 0x26c051887d0fbe 0x39c01f8005000e 0x6a40d9818b061a) (w 0x5fc338830f0082 0xb6017800f011a 0xbe064849f0fb9 0x13ac017887510f9))) (q (q (w 0x5fc073802d09de 0x3840ae402d811a 0x1b3c33683490252 0xa7446c81fd07fe) (w 0x179c27588190a9a 0x6cc0c5830d047e 0x5fc338830f0352 0x8ca017c00f011a)) (q (w 0x10e4017846b08b6 0x79c21586ff0852 0x19c418781b3005a 0xb6007808d02fe) (w 0x16bc07980690c61 0x16ba017c5f1100a 0x39c2ed85f10a5e 0xbcc0fe823f0bce)))))) (q (q (q (q (q (w 0x62c0d981a9005a 0x3c338830d061e 0x3e30b808d02fe 0x186a016c4911031) (w 0x126c311403f8932 0x1ae03583928083 0x1c0de86631121 0x130c007408d8012)) (q (w 0x1b42d7409b89fe 0x133400740a38c1e 0x28c0d582f48167 0x3461db86228147) (w 0x188a06dc4cb0c45 0x198c311411784fe 0x4fe25186228233 0x188a0aec4910511))) (q (q (w 0x12441de417f8766 0x6b61dd8622832f 0x188a0d8c4a70c45 0x124426941b58942) (w 0x79e24e8622838f 0x188a0f7c2850c45 0x124421441f78e42 0x7fe3a7862283f3)) (q (w 0x16a210ac75b0c45 0x1e7431142218922 0x9261e886228467 0x188a0a2c1450c45) (w 0x124441542598ffa 0x9fe248881684db 0x188a142c4910f05 0x21fc31142898c9e)))) (q (q (q (w 0xa763d186228537 0x1df2141c2830c45 0x12443ee42ad8922 0xb462488344858b) (w 0xf211ec23d0c45 0x1224311403d8922 0xb76248872285af 0x188a184c4910785)) (q (w 0x234c31143178f52 0xce62488560866b 0x160a19dc6490c45 0x12441a7433f8922) (w 0xd3e37d8622868b 0x6721b7c7770c45 0x83c3e2413b8276 0x5ea043c005010e))) (q (q (w 0x11423f420f8d16 0x146c08240458902 0xe1e2fe85e6870b 0x8821c8c3c709c1) (w 0x88618d83590832 0xc6e03c807d0015 0xe4e23b804109d5 0x1bf427587710001)) (q (w 0x11dc0df81c3117e 0x11dc10a86170ed6 0x13bc31583930d3a 0x13fa1c9c61b08ee) (w 0xe4c0fc84e108de 0xe4e1c985b50982 0xea60df82030a89 0xc2a12dc25b068d))))) (q (q (q (q (w 0xe4c2ed818d0ce2 0x62c3d9818f04ce 0x10740c64267883a 0x16fc0cd86048767) (w 0xaca1dbc41d0337 0xede1db83bb801e 0x146c3f586b70015 0x176c0c583b7077b)) (q (w 0x6642e543b38766 0x10741d985af0b7e 0x130c16886708767 0x138c07385f9061e) (w 0x6741d9818b0776 0x1ecc0c5879a85a3 0x572187c2d10766 0xbc40b48295017e))) (q (q (w 0xd601a8122817f 0x1aba091c37d0c1d 0x136a1d9c0c7003e 0xeee1ed83b78d26) (w 0x9c37a81b10379 0x4c0638115003e 0x7c01386f509c2 0xf0e00980c7022a)) (q (w 0x13b21e3c4e102fd 0xf0a1e5c1bd036a 0x47439f43c387d2 0xe5c10e43cf82ca) (w 0xf1c0cb83ca843b 0xfa4063840506b6 0xece1e183b30fca 0x1bd40de870b050d)))) (q (q (q (w 0x101c0c08013018e 0x6061d983c302aa 0x54c0c080270015 0x31e1e180c70766) (w 0x10520c0c1af079d 0xa1e063835d0292 0xfdc02e81af02c9 0x43408a811f0292)) (q (w 0x1cfa02ec0e7000a 0x39c002810d0242 0x4b43958670823f 0x1408681af023e) (w 0x1fb208fc05d01ce 0x60202dc1af00b6 0x58c208404b8096 0xe941f383508243))) (q (q (w 0x12c090816b0842 0x7140fa87cf0236 0x6bc08e830b01ae 0x174143811500b6) (w 0x39c002810d023e 0x14d4338404b8292 0x4340d7804b0e7e 0x1382025c0e7000a)) (q (w 0x3a42d2405b88da 0x35e11f834680bb 0xdb2086c2bf060e 0x138c315411b8362) (w 0x47e0608702823b 0x75c23982cb0b15 0x10b40fc82b30243 0x1ecc2b885da825b)))))))) (q (q (q (q (q (q (q (w 0x1fc04183230b16 0x183c1df86b10c2e 0x11a41a98067047e 0x134432a87bb046e) (w 0xacc10686c51072 0x7e423d8473025a 0x123203fc0e7085a 0x1efc270412d9096)) (q (w 0x65415e868c8293 0x60603e818882c7 0x1aac15941958216 0x32c0ad41af80ce) (w 0x102c17940cb8822 0xcac27783ed0eda 0x11f20adc4e106b6 0x15dc2c2847f118a))) (q (q (w 0x184c44784430d7a 0x176a0ebc60d0c22 0x11a423581d700ee 0x179c277880300ce) (w 0xc7c014801d0caa 0x1b7442683ed00ca 0xd6403383d902b6 0x13340fc882109a2)) (q (w 0xd6c15983b90016 0x2920adc1af09c2 0x1b640ed81ed061a 0x1c9c27640a58056) (w 0x19c2f38803014a 0x8e40f182ee83af 0x21343b6806503ae 0xfdc1f183e109de)))) (q (q (q (w 0x19c1dc800b02b6 0x13441ad8359035e 0xacc26681f91042 0x294401415b89c2) (w 0x52603381490bce 0x200c05380a3036d 0x8e40ee40a380ce 0x28c2f381b78caa)) (q (w 0xfdc1fe834d0292 0xd6c0d7806707da 0x101434e840909a2 0x20840ad841d00ca) (w 0xd6415984cd03f2 0x1a3c447414989c2 0x4a436082f083bb 0x29c05481b304d6))) (q (q (w 0x6dc2f388030146 0xd0c19e83410cda 0x1940a483e30656 0x102420e869d082e) (w 0x7e4268882102b6 0xacc0d78067099a 0x196270835b06b2 0x2c41c81d903f1)) (q (w 0xff40eb40a38caa 0x292053c4d107ee 0xfb41d780df0252 0x1dd411280a9014e) (w 0x76c0e081ed02ba 0x1d0423084d10db2 0x6bc198880303f2 0x19438280a30bce))))) (q (q (q (q (w 0xa427080670566 0x1c0a00dc4cd0036 0x1c0a014c3e50656 0xac019831d075e) (w 0x13340fc87410052 0x6bc19888030036 0x19438280a30bce 0x2c27080670566)) (q (w 0x6e15980650e0a 0x572014c2b30f5a 0xbd42f340658e16 0x9c37a810b004a) (w 0x1384033801b0052 0xbca00dc4e30bf2 0x6c159821102b2 0xec406a401b89c2))) (q (q (w 0x9e0df8204804b 0xa63ab812f0f7d 0x1c0a051c0e502c5 0x18ec26c40a586b6) (w 0x12e004804a814f 0x19a2054c18d0bb5 0x130c25e40d581ce 0x37600480dc81bf)) (q (w 0xcbc00980530f89 0x1f94045800506ba 0x1f920a4c08b06ba 0x13d43e1843d0e22) (w 0xd74002808b0292 0x3cc2ec87568117 0x179c01785da8293 0x56e1ae87e4805f)))) (q (q (q (w 0x12403d87ed031d 0x58e0c5815b0112 0x13340fc839b09c1 0x176a0c6c35d03ee) (w 0x1e2c2de88590e96 0x1f643ff83430c36 0x45430b816300ce 0x56c0448013000a)) (q (w 0xeac0c680090612 0x107434e84150792 0xba08ac35d0822 0x6e408a86c70b8e) (w 0x1ec045841d001e 0x185c0b1815b0112 0x63400483090026 0xd7420a84110792))) (q (q (w 0x4fc1cd402f91ae 0x241848415005e 0xa22017c35d031a 0xd7c0fc80b9082e) (w 0x14c1ae839b08ca 0x152029c02f009a 0xbc0ac84750c56 0x9dc154405380a6)) (q (w 0xbc0ac82b280ab 0xbc2e38052805f 0x5241d58702805f 0xbc453800a80a7) (w 0x226068840e80f7 0x8aa045c4f30a95 0x1362036c24500da 0x1d5205cc2bf092a)))))) (q (q (q (q (q (w 0x22a403d40d18fb6 0x5263428306822b 0x13e20adc23f0a05 0x2174005416384aa) (w 0x40c018853c831b 0x6de4138384835f 0x12bc024829901b9 0x5044378183030a)) (q (w 0x1cbc00540498316 0xb7c0a687cd01bb 0xef42d741418a36 0x62c02485cb0332) (w 0x4742fc40498b7e 0x5360c58310823b 0x1640b282950d51 0x98c0e288c3031a))) (q (q (w 0x9b43cc416584be 0x18ac00380e70296 0x62c0a6811d02ca 0x1240c980490152) (w 0x2a614282b28093 0x7120a6c7cf0389 0x1240c587cf0fa6 0x594167879482cb)) (q (w 0x217c02441658092 0x7120c6c165031e 0xd60818671006a 0x12407c804b0015) (w 0x63a025c165031e 0x1b4c18e41998cf2 0xfdc0928037003a 0x664081803500c6)))) (q (q (q (w 0x1240c5816902da 0x760c68165031e 0xd61fc8103103d 0x17dc18888b50ce1) (w 0x106c01a804b0332 0x63c024818b0842 0x19ea00ec01d02ca 0x123c0e2808502c2)) (q (w 0x63c0c6801d023a 0x760b2818b0092 0x71420182d5106d 0x197c0054035817a) (w 0xde0f58673009a 0x19c40e2886f0225 0x3fc01a8037012e 0xde0f58673009a))) (q (q (w 0x238406f404b8cf6 0x6fc29a841f0622 0x1f44025803705a2 0x18ac0c58049003a) (w 0x12e0be81c4806f 0x1243e880370d36 0xd400540378316 0x1f4401b851b112a)) (q (w 0x62c339804d01fe 0x76024801d03d6 0x1f400e81a10339 0x42c0c581870216) (w 0x62c28d8866806b 0x79201ac035003a 0x6bc09583510986 0xc41fc84d10656))))) (q (q (q (q (w 0x1ecc33081030842 0xd400e818b0c6a 0x18ac0a582b2806f 0x5ac01a801d0f66) (w 0xdc0c583f700c2 0xd431a86610f66 0xcac36f4037803a 0x18402f831d038a)) (q (w 0x7c426882da8093 0x36402480ad0986 0xdc0d781250256 0x1ecc33081030062) (w 0xd400e818b0c6a 0xd400e8660806f 0x12401886348093 0x14aa024c035003a))) (q (q (w 0x18140e582470036 0x110c0f887bd0bce 0x130c2f8862505b6 0x6bc1c584d10c56) (w 0x40c266861d0256 0x198431a80490316 0x13601b801d006a 0x1882031c37309dd)) (q (w 0x49406c884b009a 0x18d4024818b0206 0x7401a86610f66 0xff40314049806e) (w 0x18d4024803707ee 0x2a01ac01d006a 0x62c02f850f105e 0x1ecc31a811d006a)))) (q (q (q (w 0x47201bc01d0cc2 0x743d9814705e6 0x8442704049823a 0x126315811d0092) (w 0xe414681f101c5 0x34c05a8167038a 0x124005814301f2 0x18d408e80350316)) (q (w 0xdc00e86610f66 0x71413e80248093 0x34c01d8039063a 0xfdc166814301f2) (w 0x12402c80610016 0x18d43d98661006e 0x47401a801d0316 0x62c0a0819c804b))) (q (q (w 0xd608e8025003a 0xd436881b710cd 0x62c00e811d004a 0x3540a78760803b) (w 0x24c0638186804b 0xc2aa8354806b 0xde315800e8007 0x179a01cc2510bcd)) (q (w 0x208c2f3403b8406 0x10dc01f82a88093 0x18cc014403f8396 0x179a014c5e70bfa) (w 0x10bc30e404d8f7e 0x171c26d805d0b4e 0xb0432085010ace 0x159c05c83da80b3))))))) (q (q (q (q (q (q (w 0x179a02fc6410a02 0x93c013406180fe 0x9441d4402781ce 0x1f612e812c80c7) (w 0x1e5a03fc0f30be1 0x15d421240858432 0x3cc3158616815b 0x112434e876e816b)) (q (w 0x36615985c68173 0x37e182869d0229 0x38e193839d0705 0x172a078c0f102f1) (w 0x2d438440f98d4a 0x17c207fc48b0b92 0x185c312807f06ea 0xb2407f841d0112))) (q (q (w 0x17e409a82e905ca 0x140a044c2b3025e 0x9741a340ff849a 0x1a7c34b82808207) (w 0x1f603e85e68227 0x1fc2fc81130be1 0xb24044862b0c2e 0x11c00140898566)) (q (w 0xe1bf838106ca 0x37c182876901a1 0x11e1ad862b08d6 0x212a044c0890c09) (w 0x34623585f3042a 0x158c2ac85670759 0x5cc09b81390006 0x7430b832302e2)))) (q (q (q (w 0x10d408088048007 0x7c42f3812b00ee 0x1fc40af823f04aa 0xf741ef83ef0756) (w 0x198431a80310316 0x185c0b7861d0646 0x58c0554101803a 0x5ec22780670bce)) (q (w 0x62c080856d0a32 0x5bc33086350062 0x185c06d807e8063 0x12ac17f407f803a) (w 0x11a4320858509d2 0xdec32185590b42 0x11f42a182fe8157 0x15a42b286c90b2a))) (q (q (w 0xd4c20683ab07be 0x1fc018838b0156 0x185c30783230006 0x1394312861d003a) (w 0xf54005800d0bf2 0x3443108639028a 0x1f9c18b877b038a 0x235c33087b30322)) (q (w 0x364044816f0566 0x4540bf86528007 0x19843f380030c96 0x5bc159819111ae) (w 0xc1a001c6050112 0x3c2018c2bb0496 0x86c1a3407580ea 0x22ea03fc6fd0426))))) (q (q (q (q (w 0x227a044c46b073e 0x107418740ab8366 0x1a6c42f804a81a3 0xb9c32e404b8316) (w 0x1f12078c20f02f6 0x13b2080c3890f8e 0x1f9c07c811383ce 0x4562718135025e)) (q (w 0x44e20e81130c95 0x16bc34880ab10ad 0x4a2035c06b0646 0x16fc15b87330692) (w 0x1d3402c84db063e 0xa3c3ab85130c82 0x11a43d887d680b3 0xe2c1a4847d0252))) (q (q (w 0x1ccc33886ba8157 0x2f402c88570156 0x2c06181ad0e3a 0x1a7414780c10122) (w 0xbc1ad81130196 0x1b242ad806b0c1e 0x185c07987570a2a 0x188431286390c56)) (q (w 0x364013816f0c3a 0x138c08a85f109fe 0xbd2013c8d701ce 0x1874292806710ca) (w 0x4bc17482eb016a 0x2d202cc4e302de 0x9d4056406b89c6 0xaa4219807300de)))) (q (q (q (w 0x1884402863901e2 0x14042bc84e30c3a 0x16403581750a26 0x179c46b845901ce) (w 0x17c427f80d9004e 0x62c44f402781ce 0x64c025818e80b3 0xcda025c16f00b2)) (q (w 0x30437a831d069e 0xbd403488510732 0x179c40280f100ce 0x3cc27181150096) (w 0x9c00e86170be2 0x3640b780e711ae 0x9841b781c4804f 0x12e235834704ca))) (q (q (w 0x17e401388d709c6 0x1661db85a6804f 0x24c08f40698582 0x60a01ac35b006a) (w 0x1bd2035c14f0186 0x197c376808f07d6 0xbc073806b0016 0x1ac01281bc80d7)) (q (w 0x1cca012c0270bb6 0xc1406f846b0ed2 0x54c1b0830880d7 0x9c2ed408f8012) (w 0x10602088488127 0x1a8411d88950299 0x1a2055c0e70fa2 0xc8c05585bf10ae)))))) (q (q (q (q (q (w 0x189431c862b0c2e 0x94310861d0c1e 0xacc30d80930566 0xacc02582b30b8e) (w 0x1a601385d28097 0x1a438380d50379 0x39c2f8804b004a 0x3041d580a4804b)) (q (w 0xa7c07486810776 0xde4315861710b6 0x188431c86250b7e 0x216c19180588097) (w 0x12c307862b0c2e 0x18940d485bf01ce 0x187401385db0de6 0x13fc2e386210c72))) (q (q (w 0x9646b82b3004a 0x102013c25b00fd 0x36446b802703f2 0x89c0ed4025804a) (w 0x12e11381de804f 0x179a034c20d0bcd 0x7442f340918122 0x25e11380968127)) (q (w 0x179a04ac2270129 0x95c2f340a5846e 0x2b611382168157 0x179a05ac22704d1) (w 0x94c2f340bd8416 0x20e04185e68197 0x1b5a06ac2550bcd 0x20442f340df844e)))) (q (q (q (w 0x44e40a85e681e3 0x179a08ac7650bcd 0x20fc2f3411f8d66 0x4ae32885e6824b) (w 0x2362096c8130bcd 0x89c1894135844e 0x4e60e785e6826f 0x179a03fc22700fd)) (q (w 0x89c44441418536 0x51611383a08287 0x179a0a3c7b50bcd 0x19d42f3414d82a2) (w 0x14602885e682a3 0x179a0a9c78f0bcd 0x1e342f3415f83a6 0x58e13d85e682c3))) (q (q (w 0x179a0b2c5990bcd 0x22c42f341678952 0x5b6113833882d7 0x7220b7c33b0bcd) (w 0x16cc2f34171844e 0x5d6113823a82e7 0x179a0bcc227055d 0x21c2f3406380c6)) (q (w 0x5ee36a85e6810f 0x179a0bec71b0bcd 0xd42f341218242 0x40e08185e6806b) (w 0x185a080c1010bcd 0x99c277417f803a 0x942f8418788d6 0xc2ed402581ce))))) (q (q (q (q (w 0x943024003804a 0xe2c0ad812a831b 0x18ac1ad885109ea 0xafc15986210c72) (w 0x4ae001867f031a 0xc095818b0069 0x15fc2a38300806b 0x108c2e5843305ee)) (q (w 0x91c1ad81370fea 0x187431088050c72 0xc15082bf006a 0xd6312818d0bf2) (w 0x216c07c82f70eb9 0x2c37287c1035a 0x1ac407f85ae81f3 0x16fc42d805881ff))) (q (q (w 0x206c07c40598c2e 0xc8c07f80590106 0x183c31c862b0c2e 0x63415f85f90c3a) (w 0xacc01a82a1010e 0x4ea041c6210006 0x2c07b8183046a 0x18e4191805901e2)) (q (w 0xafc30e86210c1e 0x62c00e817f031a 0x21c01a80250106 0x16631280030542) (w 0x17e432b82e70e51 0x14fc32382470396 0xafc30e86210cb6 0x1992041c059031a)))) (q (q (q (w 0xfcc045408785c2 0x3d4038836707e2 0x10d4435864d01de 0x18e412383230af6) (w 0x187431088050c1e 0x20c0bf818d057e 0x189402c80350542 0x1661598047006b)) (q (w 0xdec1a980410cdd 0x10631586170646 0xc5422085730861 0xe2c1c7866d0b3e) (w 0x183c2d783230082 0x14fc2d085770c3a 0x63415f810d0206 0x185c235845900b2))) (q (q (w 0x10615980350c56 0x67c34a86a302f9 0x62c0c6821500fa 0xd423580250082) (w 0xe31282b30006 0x185c30e84370c1d 0x14fc2bb8059023a 0xc03f8423021a)) (q (w 0x10da012c18d006a 0x8fc30b82e30afe 0x11c30a83470c56 0x63401285ff0c52) (w 0xc03f84230566 0x21c1804025806a 0x15fc11f85470a76 0x20143078437068e)))))))))) (q (q (q (w 0xafc02c85f90c3a 0xc03f84230542 0x634012817f006a 0xe06c84ff0c4a) (w 0x442012c0e900bd 0x91c23f4035834e 0x1660a7811e8083 0x65a022c4690089)) (q (w 0x1a940b483cd01a6 0xc46b4071883a 0xc06d85f08007 0x21c402c800a8007) (w 0x38c04a4059805e 0xd6c03d869d0182 0x25c3e0407b805e 0xe159800280fb))) (q (w 0x41203fc7f30bb5 0x20e0c5886711ca 0x192043c2df0005 0xbcc17780c90812) (w 0x1a40fc84670006 0xdc00140658006 0x1bac0328605006f 0x117))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15704932439),(1,186),(7,14362878139),(8,4381475898980263973644066373107848),(9,1695927),(10,130868618266211813188427790),(13,14429347855),(14,1761313),(17,8560262142083443318919),(18,1042382087327481035551121268761),(19,1035927981128998959),(20,4766829272729370187430001906024479),(22,136355281010803),(23,1695883),(24,11806425149669825126432),(26,64684246689392452439253131),(27,1581170),(28,132503030833198),(29,102815948431406),(30,9187428918740993122419),(31,59489240974877389944358554225391034390),(32,13577312604388730609711),(33,6125438744705404038538038238920710),(34,7464513553994379998260925821222956),(35,1085496718249287794),(36,102815948292142),(37,1035927981061619759),(38,129205166882862),(39,12550668447),(40,1080966727187955758),(41,500188225372323113556076912666),(42,11437499269896189689875),(44,932345738851041326),(45,132506319429747),(46,11437526309087280939033),(47,1042382087327481035551121268758),(48,71031992785139793660796974),(49,8892366574258851520558),(50,1058472368484016174),(52,129205167022126),(53,16175161551),(54,11142189240628413808657),(56,7895927125810066169971),(58,10551893424771143294983),(61,8671010159967469617199),(62,510079356632272149642579329071),(63,100951135572867423983452207),(65,58035191565991840698220577),(66,26296202859673312393682958),(67,59),(68,1121528814138425489),(69,129208051826734),(70,15705006227),(71,1058463570847686771),(72,113809051148334),(73,92919940833326),(75,7600707155339020124207),(77,2040001),(81,23878683261842329021177881),(82,96768433111086),(83,1400686012351053880),(84,100067639115891),(85,132503030800430),(86,1053936882281431087),(87,708186330525489717430808944659),(88,849263441162063704976221536281),(89,15503728827),(90,7084346956007787855919),(91,34456525915544701768908806),(92,1085497268340842641),(93,534854176828936409132123234440),(94,102815813951534),(95,66497819980831275630149747),(96,129206509445262),(97,129206509035667),(98,12550594707),(99,14161666199),(101,106114751733806),(103,1121528814138654798),(104,121506639011873),(106,97318121644078),(107,16175161393),(109,1499250),(110,5903674260600002846854),(111,7084382987553854324783),(115,1581239),(118,3793263735438554786575352534868118),(126,824246703410593945),(128,69520872489714884996612142),(135,963870386419859607),(137,102816149749806),(138,792727003308638254),(139,102816485367922),(140,842271545871089778),(141,8634004066435935060082),(143,932332544376094766),(144,8670987630975894478894),(145,1504315530608721934),(146,96767157788718),(147,195611150781995882031524077590),(150,842269898751303726),(154,1080963428250681391),(156,1085468126920122414),(158,129205166882955),(159,15235440754),(160,842265499630714926),(161,8633846428353745231919),(162,70730646913613844368941103),(163,1058448728715903022),(164,36574286084320138245832736),(166,842272097036230702),(168,932333094467485742),(169,1085496717980688430),(174,819754100241612915),(175,1085494515199189038),(176,842273746303639598),(177,72844680538322124657705006),(178,716157013416009774),(179,932341891231440942),(181,132503232192558),(182,614091105937086966686504869935),(183,71031291678273249297186862),(184,579418808837617502599097942063),(185,8671010148971480932398),(186,72544035606993245336952879),(188,7637794314214744178735),(189,118210050646062),(191,704545),(192,716157013214765191),(195,132506923024417),(202,968361341395017863),(205,105563586494497),(206,105563586428961),(209,2398328957001978265617),(210,2398324453952106733582),(214,14161174642),(216,14161436786),(218,134704335839346),(222,1917106),(227,1117019165787865203),(230,96718234826095207838384153),(238,569514684466311547505743290383),(244,277330306866150151540777033775),(247,102816350888050),(252,15436898419),(255,8670811988389457387634),(256,1080994218401956011),(263,16624574865262352122691598),(266,15839436914),(270,1085484072321605767),(272,129206979240051),(276,11142342363015744405542),(280,842260551761551505),(281,111063224967282),(286,134702725021810),(292,1745010),(300,112163609067634),(310,6899915549564329934963),(311,1080969475833340048),(316,8117432170432412352545),(319,136355213844595),(321,842273747041992818),(325,9150666030035837517881),(334,842257801975742578),(335,74962256289190369471160367),(341,842273747646120104),(342,70730056581745549841088627),(344,842273747042099354),(346,93469830922286),(353,1116992773347090489),(354,1103481976277581939),(355,842273745968119942),(361,1121525515402256537),(363,8338874180054748971122),(364,106114885968032),(366,842273197487636595),(378,113260301246479),(380,4381525416582241217224683948228744),(388,963881381267652723),(397,87420973490319),(402,8855364983772758269967),(406,8560329705973458714759),(409,1058472919917772935),(410,102816485163122),(415,950359589014364275),(418,115462613713011),(419,16175161520),(421,16175161561),(427,132506923442376),(437,977397681265098894),(438,1053957775351300234),(440,2398324453952576544793),(443,1080969473349263407),(451,96722736381093845670412320),(454,1837530776011939919),(456,119310904819827),(457,1974445),(458,3099417838839076028432),(459,132505379938511),(463,1121528814205804689),(466,131955422773392),(467,117112015798416),(474,112163609108627),(482,36574175471421784959868953),(489,19647258394225192691040270),(507,119311441690777),(509,136903761952921),(512,136354006220952),(546,596758433233301089616807788576),(547,128656686407827),(548,1085497268072161425),(550,9150512907648506642489),(554,9150670554528199868616),(566,132506923581645),(567,1085496717980688557),(594,13557522589),(601,7748497290607488860304),(603,19647110820264355939172366),(618,8855473096552094556231),(624,1917043),(637,1823983689688825871),(638,123623216840921568749264910),(640,3449143),(642,3514655),(643,3547439),(645,3449113),(648,3383583),(651,136343804387383),(654,257522661221303457866307723295),(657,279798327561762288056119066655),(659,3481903),(662,7626800098753644282063944331755574),(665,3383607),(679,129206710657163),(683,72846340893923491622494343),(685,3481935),(686,3514703),(690,3383639),(691,3449175),(700,3449191),(701,31435871654542306642878486),(702,14430150810),(711,222109201236019),(715,34154552733070276633559054),(717,15705006261),(718,1918659564040838266886),(719,596758433233301074223644999712),(720,3383631),(721,120960105144491),(734,963870386419859479),(738,1116976274834137143),(739,1892466),(754,55011954355436876929957914),(756,64684246680382504472526987),(759,24181431311148993462222862),(761,132506923434153),(769,8486466157489234174016),(780,8486466127797655748697),(781,2039922),(789,1761394),(790,26297162157928485549760526),(794,105563720712225),(796,136354877808745),(799,121509659500714),(800,3449209),(802,8855365002462174257199),(803,3383599),(811,11142297321521979711530),(813,11806425149669892284448),(816,105563720646689),(819,14508844018487257410519054),(823,132506923581642),(827,9150620988537844391975),(830,13893214362),(833,36574286156372784414244886),(835,11843201539279130247199),(838,195611453197918226425913270294),(846,1810632),(847,136352328237113),(850,14094147738),(853,102815008735374),(854,842267148361449518),(856,131955220938833),(859,118208238706835),(860,129207783759947),(863,19647110820264355939139598),(864,116560246309013),(865,14508844000472858901004302),(868,3481969),(877,7933045819780329840790),(880,102816753819802),(882,10671579270),(883,36573843362457421347078166),(884,1974477),(890,129206509420686),(891,8892393606303452627088),(894,132506923581610),(895,2040035),(896,1859767),(903,129754922918058),(906,1085481323139833991),(910,129206710821018),(911,1116998272919207993),(914,118208171499662),(916,279794095989347741577211330592),(920,15772262554),(924,16926990841650492131688462),(925,1745050),(928,15772434637),(929,932332544376094855),(931,968387730009702535),(937,12322780866295170981919),(939,10551929453568162258970),(943,102816283877533),(947,136905037021384),(950,130305953980587),(954,12550815901),(959,4317051569788533702696),(963,12550750367),(968,13557522579),(969,1117022464725639347),(971,10551929453568162258958),(978,824246703410593939),(983,1917111),(985,105563720744993),(987,16926990787607296603275286),(988,115462278439071),(989,12550750365),(992,87421443268750),(1007,134156526633132),(1009,98416425255046),(1015,129207784562858),(1019,132506923376816),(1021,126447528566823),(1024,2040042),(1025,927828394320977935),(1026,126456051392551),(1027,12617969311018801094687),(1029,26296202859679909463449614),(1031,7600923336362504347663),(1037,87421443252359),(1056,111225640025577860217970735),(1057,16712040629),(1060,16376537323),(1061,132505379938449),(1065,13872496542763753201720),(1068,136349643120727),(1069,136353804386393),(1074,129206509060238),(1076,96723215973969593341706272),(1083,132506923581595),(1088,8855473083357954695207),(1094,255039526444008785631066185753),(1095,8486430115490425069607),(1100,11806425149670160719904),(1101,113252852031503),(1102,1121528814205796521),(1105,102815075917981),(1110,96768432914478),(1117,132506923434160),(1118,14508844018487257410486286),(1119,98967926169768),(1120,14206428078128464511811598),(1126,10551893420373096783894),(1133,129206240559238),(1135,1058470170803527819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x185c11f801b096d 0xbcc014812f025a 0x1a42fa85e10516 0xe3204ac00305fa) (w 0x13f41be8853095a 0x6c28885a10c82 0xe1c30b853f0a82 0x176c2e5869f0052)) (q (w 0xc17e87b30be2 0xd6c04a860f0c4a 0x1eec3d9846706a6 0x22c17e806903f2) (w 0x185a04ac61d0006 0x176c34f862b0052 0x1ecc00182fd0be2 0x22c17e80690f76))) (q (q (w 0x142014c003012a 0xd6c30e800300c2 0xa403481f908ce 0xa601480db0006) (w 0xa426280650c36 0x1a943b687928053 0x52c2528775083a 0xa427040658006)) (q (w 0x25613e80028117 0xa064c1170005 0x84400140d38412 0x1a6034800281b3) (w 0xa071c1190005 0x55c00140e982b2 0x3c60a5800281df 0xa07ac1550005)))) (q (q (q (w 0xbbc00140f785da 0x3fe179800281f3 0xa081c2f10005 0x2f4001403b8076) (w 0x4160f78002817b 0xa086c2070005 0x8cc001411183fe 0x4663c38002822f)) (q (w 0xa089c1130005 0x124001411d84da 0x4ae3dd80028093 0xa09bc6e10005) (w 0x153c001413b8556 0x31606280028297 0xa0a7c7910005 0x21c05b412d825a))) (q (q (w 0x55631f8002816f 0xa0abc2310005 0x5040014159858e 0x56e14e80028283) (w 0xa0b4c8df0005 0x134001417d8506 0x51e0a38002809b 0xa0a6c14d0005)) (q (w 0x1c3c001404f809e 0x1460288002831b 0xa0c7c23d0005 0x111c001415382a6) (w 0x64e15880028323 0xa09ec13d0005 0x1dd400141978f72 0x5860b080028333))))) (q (q (q (q (w 0xa0b1c1630005 0x11bc001419f8ebe 0x21e04380b08343 0xa058c2d70005) (w 0x166c00141a985ba 0x6ce19a8002835f 0xa0b7c16f0005 0x3c00140ed81da)) (q (w 0x2360468002801f 0xa0b9c1730005 0x5e400141b79146 0x6fe356800282f3) (w 0xa05fc0bf0005 0x5ec001406380c6 0x2ce059800282f7 0xa090c1210005))) (q (q (w 0x129400141c98d56 0xc20e85a28007 0x74615a81c4839f 0x1a9410081b509e1) (w 0x3c40cc841d0cfa 0xdac05d810e8333 0x6e418c83290056 0x3540f881f304b2)) (q (w 0x59c049867d0c56 0x2c0e280f70122 0x66404681af037a 0xec0458029006e) (w 0x6b405840bb817a 0x32c0b381bf01c6 0x2f401d81b3038a 0xdb40da87de8197)))) (q (q (q (w 0x2ec01d81bd01ee 0xee014808b017a 0x22b4111815509dd 0x38c048810103a2) (w 0x22c01481af037a 0x18aa048c02f0076 0x4bc07f40bb8116 0x6f4138869f0bca)) (q (w 0x2ec007861b0c2e 0xee01d808b0052 0x7400780650f65 0x3a048c0910076) (w 0x4ac3d940bb803a 0x186c01d80910176 0xa601487af0116 0x6f201dc0ab02cd))) (q (q (w 0x1a4270408b80d2 0x50401d811a8123 0x22c07b809101c6 0xee0148069017a) (w 0x22e01481f902a5 0x236c0a5813f02d1 0x29408a809302de 0x324082816b038a)) (q (w 0xa4031808b01f2 0x22e27080638076 0x6f4064816b0225 0xa401d80630116) (w 0x58c0fc81208077 0x18e034814702fa 0x4b401c813b01f1 0x18e034813900c6)))))) (q (q (q (q (q (w 0x2f41b1814f0559 0x64c052408b8dd2 0x22e03184d10116 0x2ac049c13b0205) (w 0xe606d808b0072 0xa401d80630f5d 0xee07b81bc8053 0x18e014817b038d)) (q (w 0x4940b280d50965 0x2c406480e3038a 0x47c02480cb018e 0x109c01780ff02a2) (w 0xa403180f5009a 0x6c40a6836c8093 0x12407a81bd035e 0xa403180f5009a))) (q (q (w 0x184088816e8093 0xe4028861d0f5e 0xa40b080f500b2 0x20c0cd40398092) (w 0xa407a804c8093 0xa440080388053 0xe60e7812a8053 0x1360ae82930619)) (q (w 0x1672028c52d0be9 0x1a1c181405980ea 0x171c04880fe80c3 0x3c43d940638052) (w 0x1a401d806280eb 0x3a4077800a8077 0x9bc054406980c6 0x5cc031812d0166)))) (q (q (q (w 0x138403480290076 0x11ac0c681c480c7 0xec031815f0352 0xa42e384e10052) (w 0x53a014c029099e 0xb410f80ad08ba 0x57426180090052 0xee07f8103001e)) (q (w 0x53c38e876d0059 0x18e081815d067e 0x180c2ea862d0bd5 0x1382034c617101e) (w 0x195c0ee406380c6 0x20e12382290456 0x165a031c06301fd 0x22e01482bf0ff6))) (q (q (w 0x1a74072803d0b75 0xd6c03384111182 0x1384014834510ca 0x29626186168123) (w 0x203c46080ab81e6 0x7f406981c50122 0x72c2ea84e100c6 0xa401d85eb0c0e)) (q (w 0x2ae05585ea8123 0xaa424b84c300d1 0x2ac46685130a02 0x72c04887ef0c02) (w 0xa42ea86070bd6 0x1384031803b03f2 0x1dc432860e8123 0x185c3cb80ab80ce))))) (q (q (q (q (w 0x195c29485050986 0x1702058c029048e 0x10440d2869d007a 0xd14432835b00ce) (w 0x4cc02c40bb89c2 0x199c15c82fb0262 0x148c2e6850507a6 0x18440e7852900ee)) (q (w 0x78405880bb0106 0x18c0fe80d3038a 0xa4048824709c2 0x1fa02cc5f101fe) (w 0x1c7420a85d706a6 0x16dc261803d0c2e 0x14fc39d81cd063a 0x71429486470aba))) (q (q (w 0x18c0fe80d30cae 0x24412384e10e62 0xa402c85d10bba 0xa8a01ec62101fe) (w 0x18d202cc2730572 0x740c587b300e2 0xee01d803d00c7 0xb201ec077019d)) (q (w 0x1fe270807188d6 0x1fdc1c5823f0bdd 0x7f40e2889d06a6 0x11ac067866f0ece) (w 0x2460d080290dfa 0x1fc01e84e100b6 0x7e4270805b0052 0xb4a01dc03b0bb6)))) (q (q (q (w 0xf602085c10882 0x16e08182971091 0xc3202ac0eb00a9 0x163401e407f826e) (w 0x181c2348015034a 0x189c014809b1086 0x38404f802a807b 0x22f409a832b0066)) (q (w 0x364186831d0016 0x15f404a82d903fa 0x3c08180ff026e 0x181a015c7310052) (w 0xf4314802b0116 0x189c01481c1004e 0x1dc43286108067 0xca01ec02900ce))) (q (q (w 0xce2ee803d00b6 0x189c123807f0c0d 0xa4019823f068e 0xf602d84e08067) (w 0x181418384c30d3d 0x191c079853f0c2e 0x72c11686c30056 0x9c05584e10052)) (q (w 0x176c01484e10382 0xec2708033007a 0xae1a384e0804f 0xce11f807f0c09) (w 0xa401982470c41 0x9c11f803b0056 0x2fc3d940278be2 0x740c5800f01a2))))))) (q (q (q (q (q (q (w 0xfc1ef4027804e 0x149c3fd822e8057 0x7f409781770a2a 0x14a019c0290fde) (w 0x1bd40608617063e 0xd6c01980670036 0x3e2019c12f03f2 0x8bc11f81fd009a)) (q (w 0x145429387fb045a 0xa4007801b02ee 0x118a01dc0ef025e 0x22c15c82fb008a) (w 0x196c44c824703fa 0x189c30385cd0106 0x145429386c90052 0x135201ec5110a7e))) (q (q (w 0x125c03483df048e 0xf40e5820f045a 0xec01980f10052 0x159c07981f910ee) (w 0x1d5c28a85270a26 0xfe013812f0c2e 0xc402c80550085 0x203c4478899048e)) (q (w 0xfc03b8073064a 0x144428085270a7e 0x185c3ab85130a2a 0xec019812f0052) (w 0xc60fc802710ee 0x1edc2e180e10db5 0xa4304828b0146 0xfc1238604807f)))) (q (q (q (w 0x130c3228753063e 0x7f423383530816 0xf40e5822d045e 0x5dc28a85270ab6) (w 0xa43a080310036 0xec01980f1025e 0x176c0fc802710ee 0x1ea00dc4e10be2)) (q (w 0x35c35f40278666 0x7f40c680a88063 0x149c1a3823f0456 0x133430b87970a2a) (w 0x176c00d846b0052 0x12ac222403389c2 0x1124235884906ae 0x203c4018615089a))) (q (q (w 0x2cc014803300ee 0x138423585db0036 0x6a019c01b0982 0xfcc0f4403b899a) (w 0x9cc31784d909ae 0x202c35f865b0926 0x14fc289864101e6 0x145c01ec7970a22)) (q (w 0x6c216803b0c2e 0x181401480330bb6 0x176c44d801b0166 0x130400d40338052) (w 0x1812019c033007f 0x19c01340438166 0x10e021801a808b 0x20400b83910021))))) (q (q (q (q (w 0xadc2e28003003e 0xd6c03d80270442 0xfc019842d007a 0xec30b85db0086) (w 0xa400d84e10166 0x6c2708029008a 0x1384019806b0066 0xb0405340038be2)) (q (w 0x4aa008c05d07ea 0x133c001401b80ca 0xce2688002804f 0xee06c80e901fd) (w 0x10201ec4c50005 0x157c2c687530d72 0x187430b80150646 0x91c0fc80770c72))) (q (q (w 0x39c302860f0052 0xcc01380030c42 0x5627085db007a 0x11ac04981c10059) (w 0x5400181a110ee 0x138401381f9007a 0x18a001c0030026 0x74007800300ea)) (q (w 0x7c04b40038006 0x17a2009c1850306 0x37400581a700f2 0x25c3f18188802b) (w 0x13740fd40278052 0x1db40e284eb08a6 0xcfc0cb80a901a6 0x27c08180950206)))) (q (q (q (w 0x3140c48183013a 0xa4025800b076a 0x1cc4001813d0982 0x210c0ae8102805b) (w 0x1c07f83090eda 0x3d405283d9005a 0x6ea016c00309c2 0x25c005819f0f82)) (q (w 0xa40018013004e 0x8c22981c4804f 0xfec42187670312 0xc240dd876d01f6) (w 0x3fc06980390e62 0x4f40098027000e 0xf6427080030052 0x3d401683a5014a))) (q (q (w 0x612011c4c50006 0xb603c8189006a 0x3fc0ae81c30159 0x41c0c440338206) (w 0x4f401480970016 0x33408140358006 0x4f40868144807b 0xa4261800b01fe)) (q (w 0x5e201fc4c10046 0x13843f780c301a6 0xc014803f0083 0xfe26081f90046) (w 0x10e3a180c70689 0x3d40118003007e 0x55c00540238006 0x6dc0ce819b005a)))))) (q (q (q (q (q (w 0x60c0c2801f003a 0x138200ec0030316 0x165a00fc00b027a 0x19c302871f100a) (w 0x1adc3928035034e 0xc0148191099a 0x240ab807c807f 0x17c401285be808b)) (q (w 0x216443485410c4a 0x18840118605048e 0x960148003008a 0x1884012803f0c2d) (w 0x4a2012c023003e 0x6ec1fb86c1023a 0x1cc42be8103002e 0x6540c481830036))) (q (q (w 0x138400380030216 0x38442c805e807f 0x19c2d781891036 0x1504323822b00da) (w 0x1a7c2f8865b0a7e 0xfc30b860f0c4a 0x8c3028029048e 0xc01280ff03fa)) (q (w 0xf41a240238c42 0x10c011802f0016 0xc07a80030046 0x138401d81588047) (w 0x7f408c40258046 0x48a01dc5070456 0xc241a9803b0abe 0x19c3a1800709a2)))) (q (q (q (w 0x1ac41bb81090312 0x9408487430302 0x3d401180030052 0x3d400e40238006) (w 0x12200ec0030046 0x740c587a501fa 0x76011800301ea 0x8e00487e30205)) (q (w 0x6240c1809f0111 0x9c00181910046 0x22fa011c01d0012 0x1bf41cf88430be6) (w 0x7a012c08908d6 0x4f400540238046 0x27c45d84e08077 0x2404b86b70142))) (q (q (w 0xed201ec1070312 0x9c23587310892 0x7c004801d0006 0x7401e81c709c2) (w 0xa4001801f0046 0x940dd80128013 0x1437f80290072 0x4e0018009003a)) (q (w 0x2d403381c10121 0x206c07d86f70312 0xc24236845d0026 0x1c07f80d30052) (w 0x7437f84c30012 0x70405a40138006 0x654014834700e2 0x7e00180ff01a6))))) (q (q (q (q (w 0x121c1d181d50659 0x71c05c816d016a 0x34c00e8029068e 0xc2422e845f06b2) (w 0x2400f800701fe 0xa40198013003a 0x260048007000a 0xe9c17c401389a2)) (q (w 0x1c0423180ed01be 0x9fc1a3816d0376 0xa401c846b0696 0xc0c1801d098a) (w 0x6040c480170042 0x23c0ac80070212 0x138400480030026 0x26270801d00d6))) (q (q (w 0x22009c3230055 0x1ada004c00301ea 0xec00180350356 0x5e2708009001e) (w 0x474186813502b9 0x1c0ca80e70206 0x2400180170052 0x40c16284ea803b)) (q (w 0xcc00e80e708d6 0x1400480e70052 0x240078017000e 0x102002c00301ea) (w 0xa401d80b303f2 0xc00287470012 0x3c00180f509c2 0x1630d80038012)))) (q (q (q (w 0x36a003c7390be1 0xc31540098006 0x185c2e3829e801f 0x140018029001e) (w 0x7603b8030802f 0x167a00fc0030b8d 0x16ac30a82151096 0x18142ed81a3003a)) (q (w 0x11ac00785bd10b6 0xc0148635002e 0x181a00ec0050e3e 0x17542f58601111a) (w 0x36c00e40218b76 0x4c2e0401d8006 0x159c2808029057a 0x233428985f10af2))) (q (q (w 0x1c7a009c2c30052 0xa400f80210c36 0x1a010c6350006 0x1dc009800104e2) (w 0x183c2de86170052 0x18d400e801f001e 0x1eba003c5db0042 0x2122003c007003a)) (q (w 0x3d400b8003031e 0x640b84013800e 0xb400a884b0392 0x13c08c81bb0636) (w 0x3d40c8801b0492 0xa400280170006 0x24003800f0026 0x4e14f8616800f)))))))) (q (q (q (q (q (w 0xc06d8029000a 0x182a00bc00f003e 0x17ac3048607078a 0x13ec2c740198b76) (w 0xf6c1e086bf015e 0x18640a485dd0b82 0xa9415386770396 0x1594320850b00a2)) (q (w 0x14fc2a085110a66 0x642de82470cb6 0x5a00dc6170e3e 0xc003801f008e) (w 0xf04148877e802f 0x441208243100e 0xdc403083f5010e 0x17d42e1862f1102))) (q (q (w 0x1c7c00c801b0bc2 0x185c014801f000a 0x4600180db001e 0x71407184510aad) (w 0xc1c98001035e 0x9241cb8455005e 0x7c00b80110c2e 0x3c2008003000e)) (q (w 0x2a000c635000a 0x4607a802f0e86 0x3d4017874701c5 0xa40098003037a) (w 0x36c00f80050002 0x4e00b8003000e 0x44124821d02b5 0x404680f5005e)))) (q (q (q (w 0x4c00b8003000e 0x1e00180368003 0x91c36140018002 0x181440282f50c42) (w 0x185c01480f30bb6 0x17c400f800f0bb6 0xa4403780b68023 0x1ca43db8683001a)) (q (w 0x18e40058061010a 0x181434f86250c42 0xbc01480f3100a 0x185c001835b022e) (w 0x442ed85f1001e 0x183a005c005003e 0x3cc34f88050d1a 0x1400786170052))) (q (q (w 0x1ac2f885db003e 0x2e00180db0016 0xe52006c2bf0ced 0x1b24420848306d2) (w 0x1474190853707e2 0x18e42bd82a70dce 0x91c00f861d100a 0x2640798605057e)) (q (w 0x18940bf85f10cc2 0x2c0c38621000a 0x2600485db0052 0x1dc093800d0e71) (w 0xa40de82710c1e 0x1c54310400b81e6 0x38c33e872904b2 0x6f42d7812f04e2))))) (q (q (q (w 0x201434f81a30f6e 0x3cc302800b005e 0xc014800f0c2e 0x17c4002801f0012) (w 0x1600487af0bb6 0x107413c81430255 0x243d9802901e2 0x1d0a002c0050cc2)) (q (w 0x26017815b01f6 0x22005c6e50029 0x26000800301ea 0x206c0ab800f0015) (w 0x185a000c0050002 0x4014800f02ea 0x60028009003e 0xc07a818f09d5))) (q (q (w 0x6000846b000a 0xdb40cb80570231 0x1400180f50362 0x12000c001037a) (w 0xc06d80010012 0xe 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h48 h55 h59 h61 h94 h95 h97 h109 h112 h123 h125 h126 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1039,(R Z2272 u112 112),Z4067⟩,⟨Z333,Z1273,(R (R Z2883 u55 55) u64 64),Z333⟩,⟨Z546,(R (R Z1628 u31 31) u64 64),Z3333,Z546⟩,⟨Z761,(R (R Z1984 u47 47) u55 55),Z3794,Z761⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1114 82),(R u126 Z2375 126),(R (R Z4137 u48 48) u112 112)⟩,⟨Z388,Z1341,Z2948,Z388⟩,⟨Z599,Z1754,Z3496,Z599⟩,⟨Z804,Z2056,Z3881,Z804⟩⟩,⟨⟨(R u1 Z205 1),Z1184,Z2647,(R u1 Z205 1)⟩,⟨(R u65 Z441 65),Z1404,(R u127 (R u123 Z3049 123) 127),(R u65 Z441 65)⟩,⟨(R u109 Z648 109),(R u98 Z1828 98),Z3616,(R u109 Z648 109)⟩,⟨(R u82 Z907 82),(R u34 Z2125 34),Z3934,(R u82 Z907 82)⟩⟩,⟨⟨Z288,Z1223,(R (R Z2747 u119 119) u125 125),Z288⟩,⟨Z512,(R u61 Z1454 61),(R u63 (R u61 Z3135 61) 63),Z512⟩,⟨Z704,(R u109 Z1898 109),Z3691,Z704⟩,⟨Z970,(R u123 Z2199 123),Z3977,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1058,(R u109 Z2311 109),Z4075⟩,⟨Z341,(R Z1285 u81 81),(R (R Z2906 u119 119) u128 128),Z341⟩,⟨Z555,Z1649,Z3352,Z555⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2010 u111 111) u119 119),Z3829,(R (R Z776 u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1151 u31 31) u55 55),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4156⟩,⟨Z402,(R (R Z1367 u31 31) u59 59),(R Z2963 u125 125),Z402⟩,⟨Z615,Z1779,Z3542,Z615⟩,⟨Z809,(R Z2063 u112 112),Z3903,Z809⟩⟩,⟨⟨(R u65 Z221 65),Z1192,Z2679,(R u65 Z221 65)⟩,⟨(R u65 Z449 65),Z1423,(R u127 (R u123 Z3056 123) 127),(R u65 Z449 65)⟩,⟨(R u109 Z653 109),(R u98 Z1838 98),Z3620,(R u109 Z653 109)⟩,⟨Z924,(R u98 Z2148 98),Z3944,Z924⟩⟩,⟨⟨Z308,Z1229,Z2753,Z308⟩,⟨Z522,(R u61 Z1466 61),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z522⟩,⟨(R Z720 u94 94),(R u34 Z1917 34),Z3721,(R Z720 u94 94)⟩,⟨(R u18 Z983 18),(R u123 Z2212 123),Z4030,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1069,(R (R (R u109 Z2326 109) u111 111) u125 125),Z4108⟩,⟨Z345,(R u18 Z1306 18),Z2912,Z345⟩,⟨Z562,(R (R (R Z1656 u94 94) u95 95) u128 128),Z3460,Z562⟩,⟨Z780,Z2017,Z3849,Z780⟩⟩,⟨⟨Z172,Z1156,(R (R Z2615 u55 55) u59 59),Z172⟩,⟨(R u1 Z414 1),(R u123 Z1382 123),(R u126 Z2992 126),(R u1 Z414 1)⟩,⟨Z619,Z1790,Z3561,Z619⟩,⟨Z817,Z2094,Z3912,Z817⟩⟩,⟨⟨(R u65 Z233 65),Z1212,Z2692,(R u65 Z233 65)⟩,⟨Z471,Z1433,(R u127 (R u123 Z3063 123) 127),Z471⟩,⟨Z658,Z1850,Z3641,Z658⟩,⟨Z949,(R u98 Z2157 98),Z3964,Z949⟩⟩,⟨⟨Z316,Z1235,(R u126 Z2787 126),Z316⟩,⟨Z529,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u126 (R (R Z3228 u94 94) u125 125) 126),Z529⟩,⟨Z725,(R u98 Z1942 98),Z3763,Z725⟩,⟨(R u82 Z1007 82),Z2226,(R (R Z4041 u48 48) u112 112),(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1081 18),(R u126 (R u109 Z2363 109) 126),Z4118⟩,⟨Z353,(R u82 Z1328 82),Z2932,Z353⟩,⟨Z590,(R u98 Z1736 98),Z3467,Z590⟩,⟨Z788,Z2041,Z3861,Z788⟩⟩,⟨⟨Z184,(R (R Z1179 u95 95) u119 119),(R u123 Z2622 123),Z184⟩,⟨(R u1 Z426 1),Z1395,(R u126 Z3004 126),(R u1 Z426 1)⟩,⟨Z632,(R u34 Z1803 34),Z3578,Z632⟩,⟨(R Z827 u112 112),(R u109 Z2103 109),Z3923,(R Z827 u112 112)⟩⟩,⟨⟨Z275,Z1216,Z2700,Z275⟩,⟨Z498,Z1440,(R (R Z3094 u59 59) u64 64),Z498⟩,⟨(R u109 Z664 109),(R u109 Z1886 109),Z3683,(R u109 Z664 109)⟩,⟨Z962,Z2170,Z3970,Z962⟩⟩,⟨⟨Z328,(R Z1260 u17 17),(R Z2802 u114 114),Z328⟩,⟨Z542,Z1512,Z3321,Z542⟩,⟨(R (R Z749 u31 31) u47 47),Z1958,Z3787,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1012 82),Z2258,(R (R Z4056 u48 48) u112 112),(R u82 Z1012 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1051,(R Z2274 u112 112),Z4068⟩,⟨Z334,Z1274,(R (R Z2884 u55 55) u64 64),Z334⟩,⟨Z547,(R (R Z1629 u31 31) u64 64),Z3335,Z547⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2005 u111 111) u119 119),Z3800,(R (R Z773 u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1115 82),Z2488,(R (R Z4138 u48 48) u112 112)⟩,⟨Z396,(R (R Z1363 u31 31) u59 59),(R u123 Z2952 123),Z396⟩,⟨Z612,Z1763,Z3536,Z612⟩,⟨Z805,(R Z2059 u112 112),Z3896,Z805⟩⟩,⟨⟨(R u1 Z206 1),Z1187,Z2652,(R u1 Z206 1)⟩,⟨(R u65 Z443 65),Z1413,(R u127 (R u123 Z3050 123) 127),(R u65 Z443 65)⟩,⟨Z650,(R u98 Z1829 98),Z3617,Z650⟩,⟨(R u82 Z910 82),(R u34 Z2131 34),Z3936,(R u82 Z910 82)⟩⟩,⟨⟨Z293,Z1225,(R (R Z2748 u119 119) u125 125),Z293⟩,⟨Z513,(R u61 Z1456 61),(R u63 (R u61 Z3137 61) 63),Z513⟩,⟨Z715,(R Z1901 u97 97),Z3706,Z715⟩,⟨(R u18 Z971 18),(R u123 Z2204 123),Z3979,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1063,(R u109 Z2320 109),Z4077⟩,⟨Z342,(R u18 Z1293 18),(R (R Z2907 u119 119) u128 128),Z342⟩,⟨Z556,(R (R Z1653 u94 94) u95 95),Z3434,Z556⟩,⟨Z777,Z2011,Z3830,Z777⟩⟩,⟨⟨Z139,(R (R Z1153 u31 31) u55 55),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4158⟩,⟨Z404,Z1369,Z2965,Z404⟩,⟨Z616,Z1781,Z3543,Z616⟩,⟨Z811,Z2064,Z3906,Z811⟩⟩,⟨⟨(R u65 Z227 65),Z1200,Z2680,(R u65 Z227 65)⟩,⟨(R u65 Z450 65),Z1425,(R u127 (R u123 Z3057 123) 127),(R u65 Z450 65)⟩,⟨(R u109 Z654 109),(R u98 Z1839 98),Z3632,(R u109 Z654 109)⟩,⟨Z935,(R u98 Z2151 98),(R (R Z3952 u48 48) u112 112),Z935⟩⟩,⟨⟨Z309,Z1230,(R u126 Z2781 126),Z309⟩,⟨Z524,(R u61 Z1467 61),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z524⟩,⟨(R Z721 u94 94),(R u98 Z1932 98),Z3722,(R Z721 u94 94)⟩,⟨(R u18 Z985 18),(R u123 Z2216 123),Z4035,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1070 u81 81),(R (R u109 Z2327 109) u125 125),Z4110⟩,⟨Z346,(R u82 Z1316 82),(R u61 Z2919 61),Z346⟩,⟨Z563,(R (R Z1657 u95 95) u128 128),Z3463,Z563⟩,⟨Z782,Z2021,Z3854,Z782⟩⟩,⟨⟨Z174,Z1167,(R (R Z2616 u55 55) u59 59),Z174⟩,⟨(R u1 Z415 1),(R u123 Z1383 123),(R u126 Z2997 126),(R u1 Z415 1)⟩,⟨Z620,Z1791,Z3572,Z620⟩,⟨Z820,(R u109 Z2096 109),Z3913,Z820⟩⟩,⟨⟨(R u65 Z237 65),Z1213,Z2693,(R u65 Z237 65)⟩,⟨Z486,Z1436,(R u123 Z3068 123),Z486⟩,⟨(R u109 Z659 109),Z1852,Z3649,(R u109 Z659 109)⟩,⟨Z950,(R u98 Z2158 98),Z3965,Z950⟩⟩,⟨⟨Z317,Z1239,(R u126 Z2788 126),Z317⟩,⟨Z531,(R (R (R Z1497 u94 94) u95 95) u125 125),Z3317,Z531⟩,⟨Z726,(R u98 Z1943 98),Z3773,Z726⟩,⟨(R u82 Z1008 82),Z2231,Z4044,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1103 82),(R u109 Z2364 109),Z4120⟩,⟨Z359,(R u82 Z1329 82),(R u123 Z2940 123),Z359⟩,⟨Z593,(R u98 Z1739 98),Z3488,Z593⟩,⟨Z789,Z2043,Z3864,Z789⟩⟩,⟨⟨Z185,(R (R Z1180 u95 95) u119 119),(R u123 Z2635 123),Z185⟩,⟨(R u65 Z434 65),Z1399,(R u126 Z3010 126),(R u65 Z434 65)⟩,⟨Z645,(R u34 Z1811 34),Z3579,Z645⟩,⟨(R Z829 u112 112),(R u109 Z2109 109),Z3925,(R Z829 u112 112)⟩⟩,⟨⟨Z281,Z1217,Z2733,Z281⟩,⟨(R Z507 u66 66),Z1442,(R (R Z3096 u59 59) u64 64),(R Z507 u66 66)⟩,⟨Z665,(R u109 Z1892 109),Z3684,Z665⟩,⟨(R Z965 u81 81),(R (R Z2193 u47 47) u59 59),(R (R Z3972 u48 48) u112 112),(R Z965 u81 81)⟩⟩,⟨⟨Z330,Z1262,Z2859,Z330⟩,⟨Z543,Z1514,Z3325,Z543⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1979 u47 47) u55 55),Z3789,(R (R Z750 u31 31) u47 47)⟩,⟨Z1021,Z2265,Z4060,Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1053,(R u109 Z2307 109),(R (R Z4070 u48 48) u112 112)⟩,⟨Z336,Z1280,Z2898,Z336⟩,⟨Z550,(R (R Z1630 u31 31) u64 64),Z3337,Z550⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2008 u111 111) u119 119),Z3826,(R (R Z774 u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1121 82),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z4139 u48 48) u112 112)⟩,⟨Z400,(R (R Z1364 u31 31) u59 59),(R u123 Z2953 123),Z400⟩,⟨Z613,(R Z1769 u33 33),Z3539,Z613⟩,⟨Z806,(R Z2061 u112 112),Z3897,Z806⟩⟩,⟨⟨(R u1 Z211 1),Z1190,(R Z2670 u50 50),(R u1 Z211 1)⟩,⟨(R u65 Z446 65),Z1414,(R u127 (R u123 Z3051 123) 127),(R u65 Z446 65)⟩,⟨(R u109 Z651 109),(R u98 Z1836 98),Z3618,(R u109 Z651 109)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2137 34),Z3938,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R Z298 u66 66),Z1226,(R (R Z2750 u119 119) u125 125),(R Z298 u66 66)⟩,⟨Z518,(R u61 Z1457 61),(R u63 (R u61 Z3139 61) 63),Z518⟩,⟨(R Z718 u94 94),(R u34 Z1906 34),Z3716,(R Z718 u94 94)⟩,⟨(R u18 Z972 18),(R u123 Z2210 123),Z4019,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨Z88,Z1064,(R (R (R u109 Z2323 109) u111 111) u125 125),Z4103⟩,⟨Z343,(R u18 Z1297 18),(R (R Z2909 u119 119) u128 128),Z343⟩,⟨Z559,(R (R (R Z1654 u94 94) u95 95) u128 128),Z3437,Z559⟩,⟨Z778,Z2014,Z3832,Z778⟩⟩,⟨⟨Z158,(R (R Z1154 u31 31) u55 55),Z2594,Z4162⟩,⟨Z405,(R u123 Z1371 123),Z2968,Z405⟩,⟨Z617,Z1782,Z3553,Z617⟩,⟨Z814,(R (R Z2089 u33 33) u45 45),Z3907,Z814⟩⟩,⟨⟨(R u65 Z231 65),Z1202,Z2690,(R u65 Z231 65)⟩,⟨(R u65 Z452 65),Z1426,(R u127 (R u123 Z3061 123) 127),(R u65 Z452 65)⟩,⟨Z656,(R u98 Z1840 98),Z3635,Z656⟩,⟨Z936,(R u98 Z2152 98),Z3955,Z936⟩⟩,⟨⟨Z310,Z1231,Z2782,Z310⟩,⟨Z525,Z1490,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z525⟩,⟨(R Z723 u94 94),(R u98 Z1936 98),Z3724,(R Z723 u94 94)⟩,⟨(R u82 Z997 82),(R Z2218 u111 111),Z4038,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1071 u81 81),(R (R (R u109 Z2328 109) u111 111) u125 125),Z4112⟩,⟨Z347,(R u82 Z1322 82),Z2922,Z347⟩,⟨Z564,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3464,Z564⟩,⟨Z783,(R Z2033 u48 48),Z3858,Z783⟩⟩,⟨⟨Z175,(R Z1176 u95 95),(R (R Z2619 u55 55) u59 59),Z175⟩,⟨(R u1 Z417 1),(R Z1388 u95 95),(R u126 Z2998 126),(R u1 Z417 1)⟩,⟨Z621,(R Z1794 u97 97),Z3575,Z621⟩,⟨(R Z825 u112 112),(R u109 Z2097 109),Z3914,(R Z825 u112 112)⟩⟩,⟨⟨(R u65 Z238 65),Z1214,(R Z2697 u114 114),(R u65 Z238 65)⟩,⟨Z489,Z1437,Z3071,Z489⟩,⟨(R u109 Z660 109),(R (R Z1877 u33 33) u45 45),Z3665,(R u109 Z660 109)⟩,⟨Z953,(R u98 Z2160 98),Z3966,Z953⟩⟩,⟨⟨Z318,Z1247,(R u126 Z2793 126),Z318⟩,⟨Z532,(R (R Z1499 u95 95) u125 125),Z3318,Z532⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1948 98),Z3774,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1009 82),Z2233,Z4046,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1108 82),(R u126 (R u109 Z2365 109) 126),(R (R Z4135 u48 48) u112 112)⟩,⟨Z384,(R u82 Z1334 82),(R u123 Z2941 123),Z384⟩,⟨Z594,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3489,Z594⟩,⟨Z791,Z2044,Z3866,Z791⟩⟩,⟨⟨Z187,(R (R Z1181 u95 95) u119 119),(R u123 Z2640 123),Z187⟩,⟨(R u65 Z437 65),Z1400,(R Z3015 u114 114),(R u65 Z437 65)⟩,⟨Z646,(R u98 Z1826 98),Z3613,Z646⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2114 u97 97),Z3929,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z282,Z1218,Z2736,Z282⟩,⟨(R Z509 u66 66),Z1444,(R u123 Z3101 123),(R Z509 u66 66)⟩,⟨Z701,(R u109 Z1893 109),Z3686,Z701⟩,⟨(R Z967 u81 81),(R (R Z2195 u47 47) u59 59),Z3975,(R Z967 u81 81)⟩⟩,⟨⟨Z331,Z1267,(R (R Z2880 u55 55) u64 64),Z331⟩,⟨Z544,Z1606,Z3327,Z544⟩,⟨Z751,(R (R Z1982 u47 47) u55 55),Z3791,Z751⟩,⟨Z1023,Z2269,Z4062,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1057,(R u109 Z2309 109),Z4073⟩,⟨Z340,(R Z1282 u81 81),Z2904,Z340⟩,⟨Z551,(R (R Z1631 u31 31) u64 64),Z3339,Z551⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2009 u111 111) u119 119),Z3828,(R (R Z775 u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z129 65),Z1129,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4154⟩,⟨Z401,(R (R Z1366 u31 31) u59 59),(R u123 Z2954 123),Z401⟩,⟨Z614,Z1778,Z3540,Z614⟩,⟨Z808,(R Z2062 u112 112),Z3900,Z808⟩⟩,⟨⟨(R u1 Z212 1),Z1191,(R Z2671 u50 50),(R u1 Z212 1)⟩,⟨(R u65 Z447 65),Z1421,(R u127 (R u123 Z3055 123) 127),(R u65 Z447 65)⟩,⟨Z652,(R u98 Z1837 98),Z3619,Z652⟩,⟨Z917,(R u98 Z2145 98),Z3940,Z917⟩⟩,⟨⟨Z300,Z1228,(R (R Z2752 u119 119) u125 125),Z300⟩,⟨Z519,(R u61 Z1465 61),(R u126 Z3220 126),Z519⟩,⟨Z719,(R u34 Z1911 34),Z3719,Z719⟩,⟨(R u18 Z982 18),Z2211,(R (R Z4025 u48 48) u112 112),(R u18 Z982 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1065,(R (R (R u109 Z2325 109) u111 111) u125 125),(R (R Z4105 u48 48) u112 112)⟩,⟨Z344,(R u18 Z1299 18),(R (R Z2910 u119 119) u128 128),Z344⟩,⟨Z561,(R (R (R Z1655 u94 94) u95 95) u128 128),Z3439,Z561⟩,⟨Z779,Z2015,Z3848,Z779⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1155 u31 31) u55 55),Z2604,Z4163⟩,⟨(R u1 Z411 1),Z1381,(R (R Z2990 u50 50) u62 62),(R u1 Z411 1)⟩,⟨Z618,Z1789,Z3560,Z618⟩,⟨Z815,(R u109 Z2091 109),(R (R Z3909 u48 48) u112 112),Z815⟩⟩,⟨⟨(R u65 Z232 65),Z1210,Z2691,(R u65 Z232 65)⟩,⟨Z455,Z1432,(R u127 (R u123 Z3062 123) 127),Z455⟩,⟨(R u109 Z657 109),(R u98 Z1841 98),Z3639,(R u109 Z657 109)⟩,⟨Z948,(R u98 Z2154 98),Z3959,Z948⟩⟩,⟨⟨Z314,Z1234,Z2783,Z314⟩,⟨Z528,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z528⟩,⟨Z724,(R u98 Z1937 98),Z3756,Z724⟩,⟨(R u82 Z998 82),Z2223,Z4039,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1072 u81 81),(R u126 (R u109 Z2361 109) 126),(R (R Z4115 u48 48) u112 112)⟩,⟨Z349,(R u82 Z1323 82),(R u61 Z2931 61),Z349⟩,⟨Z588,(R u98 Z1735 98),Z3465,Z588⟩,⟨Z785,Z2040,Z3860,Z785⟩⟩,⟨⟨Z176,(R (R Z1177 u95 95) u119 119),(R (R Z2620 u55 55) u59 59),Z176⟩,⟨(R u1 Z423 1),Z1394,(R u126 Z3003 126),(R u1 Z423 1)⟩,⟨Z630,(R Z1796 u97 97),Z3577,Z630⟩,⟨(R Z826 u112 112),(R u109 Z2102 109),Z3919,(R Z826 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),Z1215,(R Z2699 u114 114),(R u65 Z239 65)⟩,⟨Z497,Z1438,(R (R Z3093 u59 59) u64 64),Z497⟩,⟨(R u109 Z663 109),(R u109 Z1880 109),Z3680,(R u109 Z663 109)⟩,⟨Z960,(R u98 Z2161 98),Z3969,Z960⟩⟩,⟨⟨Z320,Z1251,(R u126 Z2794 126),Z320⟩,⟨Z539,Z1503,Z3319,Z539⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1950 98),Z3784,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1011 82),Z2253,Z4048,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1109 82),(R u126 Z2374 126),(R (R Z4136 u48 48) u112 112)⟩,⟨Z387,(R Z1337 u94 94),(R u123 Z2942 123),Z387⟩,⟨Z595,Z1746,Z3495,Z595⟩,⟨Z794,Z2053,Z3868,Z794⟩⟩,⟨⟨(R Z190 u66 66),Z1182,(R Z2643 u119 119),(R Z190 u66 66)⟩,⟨(R u65 Z440 65),Z1401,(R u127 (R u123 Z3045 123) 127),(R u65 Z440 65)⟩,⟨Z647,(R u98 Z1827 98),Z3614,Z647⟩,⟨(R u82 Z906 82),(R u34 Z2119 34),(R (R Z3931 u48 48) u112 112),(R u82 Z906 82)⟩⟩,⟨⟨Z287,Z1222,Z2745,Z287⟩,⟨(R Z510 u66 66),Z1447,(R Z3123 u128 128),(R Z510 u66 66)⟩,⟨Z702,Z1894,Z3688,Z702⟩,⟨(R Z969 u81 81),(R (R Z2196 u47 47) u59 59),Z3976,(R Z969 u81 81)⟩⟩,⟨⟨Z332,Z1268,(R (R Z2881 u55 55) u64 64),Z332⟩,⟨Z545,Z1623,Z3328,Z545⟩,⟨Z752,(R (R Z1983 u47 47) u55 55),Z3792,Z752⟩,⟨Z1027,(R Z2270 u112 112),Z4063,Z1027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
