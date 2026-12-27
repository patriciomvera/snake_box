import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2545478 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14564335817) (lf 3457327) (lf 141838208024582)) (node (lf 12550627467) (lf 12617996333166656897094) (lf 3187075) (lf 12550627467)) (node (lf 1360121175547920398) (lf 6510338135) (lf 136354475212896) (lf 1360121175547920398)) (node (lf 1531963) (lf 13724936101522781667380) (lf 1531963) (lf 1531963))) (node (node (lf 13624254603) (lf 14027432139) (lf 3506497) (lf 13624254603)) (node (lf 1843345) (lf 66526963769417) (lf 105562780467216) (lf 1843345)) (node (lf 102816485367955) (lf 196819561267238) (lf 102816485367955) (lf 102816485367955)) (node (lf 68723570860061) (lf 136905641107641) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 7674638247921714299016) (lf 663569) (lf 3473751) (lf 7674638247921714299016)) (node (lf 3825606697) (lf 120410684874907) (lf 2064508) (lf 3825606697)) (node (lf 16443187381) (lf 1859755) (lf 16443187381) (lf 16443187381)) (node (lf 9298023808194401632412) (lf 139104597278908) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 14429642899) (lf 981902380739747986) (lf 3244397) (lf 14429642899)) (node (lf 12550774955) (lf 139103053766869) (lf 138550948364346) (lf 12550774955)) (node (lf 35737953558581) (lf 63228563054643) (lf 35737953558581) (lf 35737953558581)) (node (lf 696397) (lf 3162371) (lf 696397) (lf 696397)))) (node (node (node (lf 9799024774) (lf 1663051) (lf 3424567) (lf 9799024774)) (node (lf 120409073868939) (lf 119311441748167) (lf 3416479) (lf 120409073868939)) (node (lf 4362477585) (lf 1843297) (lf 4362477585) (lf 4362477585)) (node (lf 103916399583387) (lf 139104933028053) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 13624369291) (lf 15906513101) (lf 3227973) (lf 13624369291)) (node (lf 160532187676712) (lf 136904298930391) (lf 133050571571216) (lf 160532187676712)) (node (lf 133602945163411) (lf 860201) (lf 133602945163411) (lf 133602945163411)) (node (lf 106115557187765) (lf 136905573990584) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 12013723795) (lf 114912656949392) (lf 3391835) (lf 12013723795)) (node (lf 15637749927) (lf 120410617757850) (lf 123155772080156) (lf 15637749927)) (node (lf 1499191) (lf 8389501005) (lf 1499191) (lf 1499191)) (node (lf 532543) (lf 778303) (lf 532543) (lf 532543))) (node (node (lf 14429905047) (lf 7852466261) (lf 3506545) (lf 14429905047)) (node (lf 4094009387) (lf 139103322218709) (lf 136352327729216) (lf 4094009387)) (node (lf 66524816023593) (lf 134706483585203) (lf 66524816023593) (lf 66524816023593)) (node (lf 1745101) (lf 3449251) (lf 1745101) (lf 1745101)))) (node (node (node (lf 13355835527) (lf 13758980235) (lf 3326265) (lf 13355835527)) (node (lf 12684861589) (lf 118761685926038) (lf 3441023) (lf 12684861589)) (node (lf 4362477609) (lf 12987084341976450662480) (lf 4362477609) (lf 4362477609)) (node (lf 103366643761306) (lf 1135041812513849524) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 139279) (lf 1504253957957566534) (lf 3342667) (lf 139279)) (node (lf 12081004712) (lf 1008925627905638600) (lf 1490998) (lf 12081004712)) (node (lf 1089973376486105234) (lf 136904835670185) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 103916399665309) (lf 68727329366077) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 14161436819) (lf 12470512453668838203410) (lf 3375457) (lf 14161436819)) (node (lf 12416524425) (lf 68725718605853) (lf 119858981978166) (lf 12416524425)) (node (lf 11437260579116744491030) (lf 16980484269) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 35738222010417) (lf 8658067553) (lf 35738222010417) (lf 35738222010417))) (node (node (lf 50031738707987) (lf 16443416787) (lf 3424627) (lf 50031738707987)) (node (lf 12684992683) (lf 139103053717661) (lf 133055269191766) (lf 12684992683)) (node (lf 106115288719529) (lf 134156727763122) (lf 106115288719529) (lf 106115288719529)) (node (lf 712775) (lf 3383707) (lf 712775) (lf 712775)))) (node (node (node (lf 7305658333200028598407) (lf 6241755211) (lf 3375425) (lf 7305658333200028598407)) (node (lf 1286289) (lf 53332287348821) (lf 1179664) (lf 1286289)) (node (lf 1466419) (lf 1859683) (lf 1466419) (lf 1466419)) (node (lf 35738222026797) (lf 13872528070710125199448) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 79174434898054) (lf 6510223433) (lf 3539279) (lf 79174434898054)) (node (lf 100616656707719) (lf 12765570287955625000986) (lf 1785946) (lf 100616656707719)) (node (lf 12416622771) (lf 1941675) (lf 12416622771) (lf 12416622771)) (node (lf 139101174472885) (lf 14020102025498287898684) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 1237015) (lf 133605361377491) (lf 3514795) (lf 1237015)) (node (lf 1400875) (lf 123709890978005) (lf 105565599039546) (lf 1400875)) (node (lf 101167352135830) (lf 1657395038865129520) (lf 101167352135830) (lf 101167352135830)) (node (lf 11806492703664705568816) (lf 8658034753) (lf 11806492703664705568816) (lf 11806492703664705568816))) (node (node (lf 14698127515) (lf 16443482325) (lf 3375481) (lf 14698127515)) (node (lf 15906349229) (lf 9298167940976811344028) (lf 133055537627226) (lf 15906349229)) (node (lf 136902151184553) (lf 66528306159701) (lf 136902151184553) (lf 136902151184553)) (node (lf 1646665) (lf 3309861) (lf 1646665) (lf 1646665))))) (node (node (node (node (lf 1138823) (lf 15638077641) (lf 3506479) (lf 1138823)) (node (lf 14698111115) (lf 12617996333166656897046) (lf 3219847) (lf 14698111115)) (node (lf 1360121175547887630) (lf 794719) (lf 138553498501216) (lf 1360121175547887630)) (node (lf 11584834534455804051482) (lf 139104933028083) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 11476787339) (lf 14832738507) (lf 3522881) (lf 11476787339)) (node (lf 1843393) (lf 123709622509781) (lf 117657408552976) (lf 1843393)) (node (lf 133603213615283) (lf 196819158614054) (lf 133603213615283) (lf 133603213615283)) (node (lf 68723839311925) (lf 136904835801273) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 5570224147) (lf 6510223437) (lf 3490135) (lf 5570224147)) (node (lf 7046897705) (lf 120960977617098) (lf 100066027552796) (lf 7046897705)) (node (lf 12685058197) (lf 1663147) (lf 12685058197) (lf 12685058197)) (node (lf 9298023808193998979228) (lf 139104060407996) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 118209782145171) (lf 1089988771796639890) (lf 3375473) (lf 118209782145171)) (node (lf 12550758539) (lf 139103053766861) (lf 117660629778496) (lf 12550758539)) (node (lf 35737953558569) (lf 1666395641519685682) (lf 35737953558569) (lf 35737953558569)) (node (lf 178126521466952) (lf 3293443) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 1543626759) (lf 6107537483) (lf 3506487) (lf 1543626759)) (node (lf 8043618171440365453450) (lf 119311441748119) (lf 3359103) (lf 8043618171440365453450)) (node (lf 532529) (lf 106390194929471084095537232) (lf 532529) (lf 532529)) (node (lf 102816351084699) (lf 139104933028021) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 13624500363) (lf 15906611405) (lf 3293509) (lf 13624500363)) (node (lf 1417385) (lf 136903762043081) (lf 136349106503696) (lf 1417385)) (node (lf 133603213598867) (lf 8121032777) (lf 133603213598867) (lf 133603213598867)) (node (lf 106115557187757) (lf 136904768684216) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 14161207443) (lf 1728595) (lf 3440987) (lf 14161207443)) (node (lf 12416589993) (lf 1810525) (lf 136349911810076) (lf 12416589993)) (node (lf 31339772698647) (lf 8389500973) (lf 31339772698647) (lf 31339772698647)) (node (lf 516155) (lf 210015311609918) (lf 516155) (lf 516155))) (node (node (lf 118209782145159) (lf 7852499029) (lf 3539313) (lf 118209782145159)) (node (lf 7315267629) (lf 139103322218701) (lf 138551351017536) (lf 7315267629)) (node (lf 11511308765289750364200) (lf 133605898215603) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14228750536) (lf 3482023) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 11208417415) (lf 14698504331) (lf 3359035) (lf 11208417415)) (node (lf 1269911) (lf 118761685827734) (lf 3473791) (lf 1269911)) (node (lf 4362477585) (lf 12987084341976316444752) (lf 4362477585) (lf 4362477585)) (node (lf 846779546229620890) (lf 1135043461982617780) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 122891) (lf 1504253957957566478) (lf 3359055) (lf 122891)) (node (lf 1368103) (lf 1117015867454554312) (lf 1523770) (lf 1368103)) (node (lf 4094107701) (lf 15638003880) (lf 4094107701) (lf 4094107701)) (node (lf 139100906021045) (lf 14020102025498824900700) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 7748434236364146507923) (lf 120410953392339) (lf 3408225) (lf 7748434236364146507923)) (node (lf 15637881001) (lf 68725987057749) (lf 123157516910646) (lf 15637881001)) (node (lf 101717107957911) (lf 139104127393965) (lf 101717107957911) (lf 101717107957911)) (node (lf 96718788228421268288241712) (lf 8658067521) (lf 96718788228421268288241712) (lf 96718788228421268288241712))) (node (node (lf 50031738707979) (lf 14832836821) (lf 3309941) (lf 50031738707979)) (node (lf 15906218155) (lf 139103053652125) (lf 136353804124246) (lf 15906218155)) (node (lf 136902151184567) (lf 133605831098546) (lf 136902151184567) (lf 136902151184567)) (node (lf 118210990497927) (lf 3178789) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 109962438246537) (lf 6241787981) (lf 3408193) (lf 109962438246537)) (node (lf 1581213) (lf 53332287348809) (lf 85771570872336) (lf 1581213)) (node (lf 32439284424723) (lf 23757471843) (lf 32439284424723) (lf 32439284424723)) (node (lf 35738222026781) (lf 13872528070710125199416) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 1187857) (lf 663625) (lf 3342675) (lf 1187857)) (node (lf 12215189671) (lf 12765570287955624935450) (lf 1835104) (lf 12215189671)) (node (lf 12685058227) (lf 15906660523) (lf 12685058227) (lf 12685058227)) (node (lf 139101174472877) (lf 139104127525053) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 47832446984211) (lf 120410953375891) (lf 3539297) (lf 47832446984211)) (node (lf 3959775243) (lf 123709890977997) (lf 117660227125306) (lf 3959775243)) (node (lf 101167352037526) (lf 1657395038864932912) (lf 101167352037526) (lf 101167352037526)) (node (lf 12953559225) (lf 1056865) (lf 12953559225) (lf 12953559225))) (node (node (lf 120409073885339) (lf 14832803989) (lf 3408249) (lf 120409073885339)) (node (lf 15906218125) (lf 9298167940976811278492) (lf 136354072559706) (lf 15906218125)) (node (lf 864792845495992488) (lf 66528306159669) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14027399367) (lf 3326245) (lf 14027399367) (lf 14027399367))))) (node (node (node (node (lf 1204359) (lf 15638143177) (lf 3522863) (lf 1204359)) (node (lf 14698373275) (lf 12617996333166656798742) (lf 3375485) (lf 14698373275)) (node (lf 1360121175145234446) (lf 778331) (lf 136355683172466) (lf 1360121175145234446)) (node (lf 103916399648939) (lf 136905641320629) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 13624270987) (lf 15906480331) (lf 3547567) (lf 13624270987)) (node (lf 15101075601) (lf 136903762043093) (lf 119856431841296) (lf 15101075601)) (node (lf 102816619585683) (lf 1908841) (lf 102816619585683) (lf 102816619585683)) (node (lf 68723839311917) (lf 136905574121688) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 10403094675) (lf 6510223433) (lf 3539287) (lf 10403094675)) (node (lf 11879653543) (lf 120960977617050) (lf 105563585773596) (lf 11879653543)) (node (lf 16443220149) (lf 129757540335786) (lf 16443220149) (lf 16443220149)) (node (lf 4362592315) (lf 1056863) (lf 4362592315) (lf 4362592315))) (node (node (lf 12282159239) (lf 1089990970819895442) (lf 3457393) (lf 12282159239)) (node (lf 102266125508746) (lf 121510733389981) (lf 119859653066816) (lf 102266125508746)) (node (lf 66524816023607) (lf 134706483716307) (lf 66524816023607) (lf 66524816023607)) (node (lf 1679561) (lf 3326211) (lf 1679561) (lf 1679561)))) (node (node (node (lf 10134610055) (lf 1486237360156401674) (lf 3522871) (lf 10134610055)) (node (lf 14832345243) (lf 118211661586583) (lf 3383707) (lf 14832345243)) (node (lf 401425) (lf 12987084341976450695256) (lf 401425) (lf 401425)) (node (lf 103366643826858) (lf 1135043461982863540) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 918820095555379338) (lf 14832738445) (lf 3342661) (lf 918820095555379338)) (node (lf 1482921) (lf 136904298930389) (lf 138548129792016) (lf 1482921)) (node (lf 837769598330101906) (lf 8121032745) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 106115557187741) (lf 1121530463204868280) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 12013756563) (lf 47834460741651) (lf 3490139) (lf 12013756563)) (node (lf 11879653513) (lf 68725987057755) (lf 138548935098396) (lf 11879653513)) (node (lf 11437260579666835947558) (lf 1639378441399271468) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 516151) (lf 8658067577) (lf 516151) (lf 516151))) (node (node (lf 1269787) (lf 14564368595) (lf 3359091) (lf 1269787)) (node (lf 7315365933) (lf 123709890863261) (lf 119861129461846) (lf 7315365933)) (node (lf 106115288719541) (lf 134156727894226) (lf 106115288719541) (lf 106115288719541)) (node (lf 1630279) (lf 3514795) (lf 1630279) (lf 1630279)))) (node (node (node (lf 13355901063) (lf 119860459298954) (lf 3522875) (lf 13355901063)) (node (lf 1269903) (lf 118211594469526) (lf 3506559) (lf 1269903)) (node (lf 106114751766673) (lf 15101305049) (lf 106114751766673) (lf 106114751766673)) (node (lf 102816283967642) (lf 2039929) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 9731956875) (lf 1504253957957533710) (lf 3457359) (lf 9731956875)) (node (lf 450599) (lf 1794139) (lf 1572928) (lf 450599)) (node (lf 7852204085) (lf 1941731) (lf 7852204085) (lf 7852204085)) (node (lf 139100906021037) (lf 14020102025498824900668) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 116558702747794) (lf 133605092925651) (lf 3440993) (lf 116558702747794)) (node (lf 15637749897) (lf 68725987057741) (lf 136351656640566) (lf 15637749897)) (node (lf 828762948696850582) (lf 138554371571884) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 11806492703664705601592) (lf 1056889) (lf 11806492703664705601592) (lf 11806492703664705601592))) (node (node (lf 10537361555) (lf 16443449557) (lf 3342709) (lf 10537361555)) (node (lf 12685025453) (lf 9298167940976811344076) (lf 138552827412566) (lf 12685025453)) (node (lf 136901614297257) (lf 2007157) (lf 136901614297257) (lf 136901614297257)) (node (lf 14362935495) (lf 3195173) (lf 14362935495) (lf 14362935495)))) (node (node (node (lf 2885804043) (lf 7315529805) (lf 3440961) (lf 2885804043)) (node (lf 1843357) (lf 66526963769431) (lf 100065222246416) (lf 1843357)) (node (lf 63225878470707) (lf 1982691) (lf 63225878470707) (lf 63225878470707)) (node (lf 68723839311931) (lf 13872528070710125068344) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 9731956873) (lf 794705) (lf 3359063) (lf 9731956873)) (node (lf 11275657350) (lf 121510733439179) (lf 1982578) (lf 11275657350)) (node (lf 16443154611) (lf 15906463915) (lf 16443154611) (lf 16443154611)) (node (lf 139101174472861) (lf 139104597410012) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 47832446984199) (lf 133605092909203) (lf 3342691) (lf 47832446984199)) (node (lf 1342104577746755594) (lf 139103322218715) (lf 123157785346106) (lf 1342104577746755594)) (node (lf 100617260679318) (lf 1657395038596497456) (lf 100617260679318) (lf 100617260679318)) (node (lf 12953526449) (lf 1056833) (lf 12953526449) (lf 12953526449))) (node (node (lf 12550627475) (lf 1761367) (lf 3424633) (lf 12550627475)) (node (lf 8707709976289488486540) (lf 9298154428528259072156) (lf 138553095848026) (lf 8707709976289488486540)) (node (lf 1116994424628740264) (lf 68727597867093) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 14564270279) (lf 3162411) (lf 14564270279) (lf 14564270279))))) (node (node (node (node (lf 1204363) (lf 14564270217) (lf 3359031) (lf 1204363)) (node (lf 120409073868947) (lf 12617996332616565440534) (lf 3391869) (lf 120409073868947)) (node (lf 1450033) (lf 778327) (lf 138555109113976) (lf 1450033)) (node (lf 103916399648923) (lf 139104664576213) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 11476885643) (lf 14832771277) (lf 3178821) (lf 11476885643)) (node (lf 123158188490896) (lf 123709622509769) (lf 123154966773776) (lf 123158188490896)) (node (lf 133603213631667) (lf 991337) (lf 133603213631667) (lf 133603213631667)) (node (lf 68723839311901) (lf 136905574121656) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 10403111059) (lf 6510223377) (lf 3359067) (lf 10403111059)) (node (lf 12416524455) (lf 120960977551514) (lf 119857237147676) (lf 12416524455)) (node (lf 9002857885867424759956) (lf 1941613) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 4362592311) (lf 1056831) (lf 4362592311) (lf 4362592311))) (node (node (lf 14429642887) (lf 1744981) (lf 3482023) (lf 14429642887)) (node (lf 1417261) (lf 139103053766813) (lf 123158187999296) (lf 1417261)) (node (lf 66524816023605) (lf 134706483716275) (lf 66524816023605) (lf 66524816023605)) (node (lf 1745097) (lf 3350935) (lf 1745097) (lf 1745097)))) (node (node (node (lf 11208351879) (lf 14698520779) (lf 3211577) (lf 11208351879)) (node (lf 121508719730843) (lf 118761685926086) (lf 3408255) (lf 121508719730843)) (node (lf 4362477613) (lf 12987084341976450695248) (lf 4362477613) (lf 4362477613)) (node (lf 103366643826842) (lf 1117027414004367540) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 1171471) (lf 5436432399) (lf 3162443) (lf 1171471)) (node (lf 1482925) (lf 136904298930377) (lf 1277980) (lf 1482925)) (node (lf 1089971177462849682) (lf 8121032745) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 139101174472891) (lf 2072701) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 14161240211) (lf 63228026216531) (lf 3318163) (lf 14161240211)) (node (lf 15637815465) (lf 53332555816989) (lf 105565330604086) (lf 15637815465)) (node (lf 11437260579666835849238) (lf 16980484301) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1581121) (lf 1056893) (lf 1581121) (lf 1581121))) (node (node (lf 50031738724379) (lf 14832804051) (lf 3391859) (lf 50031738724379)) (node (lf 11879686315) (lf 139103322218653) (lf 123159664394326) (lf 11879686315)) (node (lf 136901614297269) (lf 134156727894194) (lf 136901614297269) (lf 136901614297269)) (node (lf 598087) (lf 3547567) (lf 598087) (lf 598087)))) (node (node (node (lf 13356032135) (lf 1679437) (lf 3350935) (lf 13356032135)) (node (lf 10335993998) (lf 1777753) (lf 3539327) (lf 10335993998)) (node (lf 97318323159184) (lf 123709823844560) (lf 97318323159184) (lf 97318323159184)) (node (lf 1548349) (lf 66527500640313) (lf 1548349) (lf 1548349))) (node (node (lf 9731956871) (lf 663629) (lf 3490127) (lf 9731956871)) (node (lf 3691307015) (lf 12765570287955625001034) (lf 1753174) (lf 3691307015)) (node (lf 7852236853) (lf 1941707) (lf 7852236853) (lf 7852236853)) (node (lf 139100906021021) (lf 14020102025498824769596) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 116560313417877) (lf 120410819158163) (lf 3490145) (lf 116560313417877)) (node (lf 8560118009301034123400) (lf 68725987057693) (lf 138550679928886) (lf 8560118009301034123400)) (node (lf 101167352135846) (lf 1657395038865129552) (lf 101167352135846) (lf 101167352135846)) (node (lf 11806492703664705601584) (lf 8658034785) (lf 11806492703664705601584) (lf 11806492703664705601584))) (node (node (lf 12550643867) (lf 14564368533) (lf 3252619) (lf 12550643867)) (node (lf 15906250925) (lf 8265136760400524181660) (lf 123159932829786) (lf 15906250925)) (node (lf 136902151184565) (lf 68727597867123) (lf 136902151184565) (lf 136902151184565)) (node (lf 13423403142) (lf 3227941) (lf 13423403142) (lf 13423403142)))) (node (node (node (lf 5033287691) (lf 7315628109) (lf 3473729) (lf 5033287691)) (node (lf 1581201) (lf 66526963769429) (lf 102264245534736) (lf 1581201)) (node (lf 102816619602099) (lf 196819561496614) (lf 102816619602099) (lf 102816619602099)) (node (lf 68723570860085) (lf 13872528070709319761976) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 11879456911) (lf 6510223377) (lf 3424599) (lf 11879456911)) (node (lf 12215181446) (lf 121510733439131) (lf 2031736) (lf 12215181446)) (node (lf 12685090997) (lf 1859787) (lf 12685090997) (lf 12685090997)) (node (lf 9298023808194401697948) (lf 139104597409980) (lf 9298023808194401697948) (lf 9298023808194401697948))) (node (node (lf 12282159251) (lf 1089990970954121427) (lf 3424615) (lf 12282159251)) (node (lf 102815948431499) (lf 123709890977949) (lf 136351925076026) (lf 102815948431499)) (node (lf 1515577) (lf 1990771) (lf 1515577) (lf 1515577)) (node (lf 106115490054320) (lf 8657838145) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 14698111123) (lf 48934106488855) (lf 3449251) (lf 14698111123)) (node (lf 1360121175547920422) (lf 6510338139) (lf 133055940280416) (lf 1360121175547920422)) (node (lf 1116998273120764072) (lf 68727597867061) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 15638012103) (lf 3359023) (lf 15638012103) (lf 15638012103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1282284c10d094d 0x8c2285c10d0216 0xa3a286c23d0606 0xc9c280450f83da) (w 0x144e24684188a23 0x108a28ac0e30011 0x11fc23e442387de 0x76228cc41d0a2f)) (q (w 0x12341ff451b8226 0x147e23f84548a3b 0xe74188847d88fa 0x148e19383988a43) (w 0xfc61f8848b0795 0x1144292c48d0915 0x14a618885278796 0x11e2209c48d0825))) (q (q (w 0x149629183cb0a4a 0x221ffc51307fd 0x1234231452b804a 0x1182297c48b0a5b) (w 0xd341fb846188ee 0x118421443f78152 0x3fa1a6c1e3069a 0x14742314429816a)) (q (w 0x11de08581d888c3 0xd7224ac4950795 0x7641888397872e 0x14c620c845108c6) (w 0x25a299c12b0011 0x5940a6453580d2 0x14e60ce81d28a6f 0xa4a29dc1410725)))) (q (q (q (w 0x4b229ec1fb0402 0x3cc1df453f8272 0x104c20c454181e2 0x13ac0d684e08a87) (w 0x6f40db84d889c3 0x122422941bd89c2 0x7140eb44e1890e 0x151e22c84568a8b)) (q (w 0x152e18785498842 0x10da21ac4670869 0x100e201843788b2 0x10222a6c1b90161) (w 0x122420d43e987d2 0x12342234409890e 0x140a223c4510837 0xf9c216454f87a6))) (q (q (w 0xf2a2a8c3fb03c6 0xba40f544918922 0xc1c27642e985d6 0xfac20044ed860a) (w 0x155620f81030aa7 0x155e03f80830011 0x53c20c848d080d 0x101e23f843e829f)) (q (w 0x11aa21ec48d0879 0x124a235c35d07de 0x10061e5840108ce 0xfbc20244678206) (w 0x156e17181ea8ab3 0x121a2aec43d08a1 0x120c1fa44878912 0xc3a1fac0a9081e))))) (q (q (q (q (w 0x78a1f6c3ed08ae 0xf9c1fd440f884e 0xe0c1d443e78152 0x109e0d7818e87f7) (w 0x75a241c0230329 0x21404b455f8a92 0x158e12d82908ac3 0x1596040807d0011)) (q (w 0x222b3c1270979 0x15540eb4569824a 0x15b624684328ad7 0x15c611a856f88a2) (w 0x13a2224c4890891 0xe922b9c3d3079a 0xf7427445758706 0xf34280457787aa))) (q (q (w 0xf6c280457987a2 0xf5c274457b87aa 0xf64280457d89ce 0x13322bec57d07be) (w 0x122a2bfc19d0336 0x122e1e581d70a26 0xc9c1904513834e 0xfd61fa816a8b03)) (q (w 0x13da2c1c3eb08c9 0xb46264850305a2 0x161605580af02f9 0xf14084855503b1) (w 0x13409745558792 0x11c22c3c18d0322 0x1234236447188fe 0x1236092818e88db)))) (q (q (q (w 0x75205dc0c70175 0x13422c4c3b70812 0x11e41cf458b816a 0x163e03080088b1b) (w 0x4fc0c7459180ce 0x121c23d45938272 0x150c0c143b38766 0xf822a1c1d508f7)) (q (w 0x2a400083f30902 0x11be244846e87c3 0x75a244c46d08f1 0x222cac10107fe) (w 0x1666032859780be 0x12fa2cdc37706c5 0x214162459d82ca 0x168618184ba8b3f))) (q (q (w 0x222d1c13b025d 0xfbc20a45a5808e 0x10561bb83b687df 0xe7a191c0b50645) (w 0xd72189c31308fa 0xe7a23ec247021a 0x14b421945a7864e 0xfae1f5841e8867)) (q (w 0xf241e2819b0a85 0xfae1f584648a5b 0x156a232c11d0a59 0x9d41c742e185c2) (w 0x6cc0da80b08a87 0x16a615f81908ab7 0xe3a043c0870589 0x16ae1e183bd028a)))))) (q (q (q (q (q (w 0x5322d6c13d025d 0x9e41e145af816a 0x91c19383128b63 0x10be240842e8627) (w 0x16ce1e483c50a35 0x169a2dac1af0781 0xe4c1b745a7878a 0x16e60fe81f68b6f)) (q (w 0x117a2ddc2950522 0x4c40ac445f88fe 0x16f616d81ea88ff 0xa522dfc1a10989) (w 0x7aa2e0c013002e 0xa9c0f545c384e6 0x7aa2e3c2a30b8b 0xc5c149822103f6))) (q (q (w 0x172e15781ea8b93 0xd8a0bfc0ab02fd 0x7aa244c39d0912 0x5041c845cd84de) (w 0x16f22e7c3a50756 0xc941d545d185b2 0x34c19945d382be 0x10122eac3a50752)) (q (w 0x31c05e440588d6 0x175e0ae846b82b2 0xdba182c3050971 0x49c0ae45d98632) (w 0x177618384b68bb7 0x6422efc1270329 0x154405445e18356 0x178e13a83bc8aa3)))) (q (q (q (w 0x13aa2f2c3830779 0xc322f3c3d107be 0x7a417d455f8abe 0x91c18842f985f2) (w 0x17a622c846885f7 0xb1a2f5c2590521 0x17be17185ed841e 0xe9223dc47b0a89)) (q (w 0xea22f8c3310556 0xa42069c3a501a6 0x1022f9c29503fa 0xb12020c227045a) (w 0xdca116c2c90446 0x149c18645f5824e 0x17de224848e8a4f 0xa4215bc3cb056e))) (q (q (w 0xda41c745f98552 0x2140c745fb827a 0xab615685ca8bfb 0x172e15c84470619) (w 0xdba22bc5e908ad 0x65c0c845e9824e 0x18060bc80b08bff 0x10fe21f851f0619)) (q (w 0x177a28fc23d06ad 0x8e4188460381c6 0x123e24783ca8c0b 0x149a303c2d70a4d) (w 0x10b40f14609859a 0x182e0b880b0885b 0x14ca221c4590885 0xfbc24b460d81c6))))) (q (q (q (q (w 0x1036212840c87df 0x109614780150521 0x183e1ab84570615 0x184621281f7051d) (w 0xc5a309c2a90ba9 0x4c05e46158552 0x18660ab81590c2f 0x55c0ac80ad0c2d)) (q (w 0xc3a30bc53b0726 0xe0230dc2b9088e 0x8a418b4135826a 0x14bc1e5461d8456) (w 0x187e0ba80b08a5f 0x562310c1850259 0xb6c16146238742 0x3241994625841e))) (q (q (w 0x18a61ba83b68c4f 0x7c106462b8baa 0xa142ae830a8c5b 0x18be15982908abb) (w 0xb0a0f1c42b03c5 0x4f41c9442b841e 0xd321c9c36d06e6 0xaa430840eb81d6)) (q (w 0x18c62b88310869b 0xb0a226c4590899 0x224164445984e6 0xfbe1f783ca8c67) (w 0x60a31ac2a30c21 0x17dc15c43ef87de 0xba41de45f78796 0x18e60f8850c8c6f)))) (q (q (q (w 0x85231dc0490011 0x73c28540298052 0x148e1ea85228c7b 0x14da29cc1c50a71) (w 0xf6c17d4537838e 0x157e1ef855e85f7 0x1572304c2ff0c11 0xf6c307455d8602)) (q (w 0x172e17f85ca8c1f 0x14c2289c3d30a25 0xf6c189453187b2 0xf8e1f180008627) (w 0x2a2000c3e50001 0xfe405443e587e6 0xfce24b83ca8153 0xff21e5c4930795))) (q (q (w 0x113c1f143f98902 0x78e22781e287c7 0x21fec4170821 0x9c42fd4001882e) (w 0x105e1e985388823 0xe6a227c3d10c11 0x11e41ac83b503a2 0x123c1f88583090e)) (q (w 0xcb42a843b58796 0x12c2eb432b8656 0xfc420c432d800a 0xdbc13883728903) (w 0x125e03b818e8927 0x220d2c1a507cd 0x112424745398102 0x182602582608bf7))))))) (q (q (q (q (q (q (w 0x117231fc05104c1 0x12040ec445d8002 0x76428c839e8c83 0x191612583708c87) (w 0x1404546478232 0x176608c85d88c93 0x4a6094805f02b1 0xb12325c1af0785)) (q (w 0x1134234464d8496 0x193e0bb860088d3 0x194601b80350011 0xd261a583490aa1) (w 0xd72329c3890779 0x19560ec83eb87d6 0xcb21f5c3eb03ad 0x4414a432d80a2))) (q (q (w 0xbc417981ea8caf 0x178e13985e28cb3 0x3041cd465b8b56 0x992060c32f06ba) (w 0xcbe149828f0096 0xdb209ac135073d 0xe6232ec38704aa 0x8641184135826a)) (q (w 0x2c000421b8436 0xe6611a8231003e 0xa1402182510876 0x18b411840438502) (w 0x7f41594231846a 0xd7410f80ea84a3 0xb1a142c32706ae 0x6bc0c8443b8426)))) (q (q (q (w 0x197e2d181908c5b 0x7cc0f54661832a 0x199620c81d88cc7 0x105e0888169082d) (w 0x199e0ce84810a89 0xd240b4811103a5 0xee41db837f06fa 0x19a6070819083a7)) (q (w 0x7ec197466b8356 0x92c1b1466d83ce 0x19c609381568cdf 0x173a339c0670011) (w 0x10bc207467583fe 0x7cc14942318462 0xfb61f68494881f 0xee2217c17303bd))) (q (q (w 0x4e409844e189c2 0x7aa33bc15d02b6 0x39233cc2ab054a 0xa6418540e5804e) (w 0x9e42e742d385a6 0x19f61c883a88cf7 0xf0a2a2c19d0a89 0xf0233fc351036a)) (q (w 0xd12340c38b0366 0x17bc1a783c30312 0x80c2e74189841e 0x4218420383ce) (w 0x10c624680088003 0x88611082230c29 0x1a0e19980ad0721 0x2c2342c2090689))))) (q (q (q (q (w 0x188c1b74687823e 0x1a2606980b08c47 0x89611582250585 0xac2345c2e30bc9) (w 0x19e2346c1e503d2 0x7aa112c259044a 0x49c0c7468f844e 0xe1409183708d23)) (q (w 0x19e4112868a870b 0x934000820c844b 0xa0400f800b03c2 0x10f428682350086) (w 0xc2c2ae84510ada 0x6dc17b4001847a 0x2e1c185e5077e 0x7e1b6863f06dd))) (q (q (w 0xcca021c1ab03bd 0xe242ea41e1819e 0xd441df420d83ce 0xb8432981ea849b) (w 0x157622b835a8a1b 0x16ae0f5834f0b55 0xbda2a6c1bb0a99 0x4441f3463f83ce)) (q (w 0x18c148410f821e 0x97414843e784ba 0x1a2e09581948ca7 0x11ca2e6c2230b99) (w 0x115c18841e383c6 0xc421abc35708e7 0x95c1624693853a 0x1a56136826484af)))) (q (q (q (w 0xbec22bc45706b9 0x93c1414697848e 0x1a66193835c8507 0xea22d5c2e90b55) (w 0x1384186469b8716 0x9d41c844e185ae 0xbea34fc3a70d3b 0xd2217dc2470aba)) (q (w 0x148a2aec37f06fa 0x148e22a851706ee 0x25a350c06f0571 0xfe406e46a380ce) (w 0x152c2a240dd87ca 0x38c0ca43e5859a 0x151604282c887f3 0x152e0c8813b0329))) (q (q (w 0xdb203dc07b0321 0xa52352c27504da 0x9cc2de46a78b22 0x182613686088b7b) (w 0x8ca354c1230319 0x78c09a456f8ade 0x78e095818e826b 0x190e08583270c85)) (q (w 0x1aae0c8804d0319 0xe9200dc0d10035 0x1a0c2ea467b8cf6 0x156408046838b9e) (w 0x101620281028d5b 0xa4a357c13b0385 0x9bc34746958d2a 0x2c2347c2c9058e)))))) (q (q (q (q (q (w 0x53c0ea46b181e6 0x1ace07483e0829f 0xf241e2859d029d 0xc6e22e831a829f) (w 0x11fa22ec22b06a9 0x19dc05e80ad018e 0x11fe14485d4818f 0xf041df822b05ed)) (q (w 0x11be23783628d6b 0x3fa35bc55901fd 0x7fc14943ff87fe 0xcfc22c46b9840a) (w 0x1aee018810288b3 0x34c09f81db02f5 0x442dc46bd8752 0xd122dcc2950522))) (q (q (w 0x1afe10782c70456 0x63c19c8411077d 0x42c2ca46c18322 0x1fc02580968d87) (w 0x1e417382c68d8b 0x98c13782c68d8f 0x166404b46c98c66 0x55c032863a8d97)) (q (w 0x9bc13146cd82b6 0xd4e1a983c28d9f 0x88c09d86210689 0x4ee1a783bd077e) (w 0xefc15e81850689 0xeec2d442bd877a 0xf040c382c6877b 0xaf419b8339077a)))) (q (q (q (w 0x81400f83a70a7e 0x14409d81eb0cf2 0x1a941c1836f06da 0xd440da83be8277) (w 0x34c29f81390162 0xdb4028813b0752 0x1b0a09dc38306de 0x132427383cf034e)) (q (w 0x7c411a42bd8a06 0x179c11e835c866f 0x16a6120835c877b 0xac2200c4010209) (w 0x19c30482c705b6 0xaf2310c20503d6 0xaf616382db05ca 0x7c172c2a90975))) (q (q (w 0x147423183bd057a 0x7ac192850b0202 0x25c01b802f040a 0xaf61b686a50c42) (w 0x18860e481cd099d 0x6140ef8343057a 0x4ec06c818b0c1a 0x2b409680cf0746)) (q (w 0xdb402882050666 0xb3c30742bd86de 0x134426984c3047a 0xf6c11e83568747) (w 0x119e05a846686af 0xd5c2818509079e 0x70c1d1809f039a 0xf3c24541c3805e))))) (q (q (q (q (w 0xd5c285850309ce 0x70c0d680990c42 0x70e0cb8347012e 0x139c0de844f09c9) (w 0xd5e05a84d2837b 0xef41d1c241094d 0x107c2b685830466 0x142c1ee81d70832)) (q (w 0xdc3108197037a 0x6b60178181035a 0xc420dec1cd0961 0xef61ed823d0ade) (w 0x13dc16883cf056d 0xa5c0de83bd0a06 0x2400c802f035a 0x70c1a282090422))) (q (q (w 0xaa414582890b42 0x4ec35f8191003e 0x189c19282970496 0x2b409680d50156) (w 0x7ac1b780510666 0x6b61b686a5040a 0xa2404a80190a71 0x4b4352801f0516)) (q (w 0xdbc1b68051015a 0x144056812d010a 0x1322096c36f06da 0x189c09641c3834e) (w 0xaf419981ad01aa 0x17b4156412d840a 0xaa400f80850b7a 0x6b635285a1055e)))) (q (q (q (w 0x83c108c2db058d 0x14fc1568085055f 0xdbc028812d074e 0x7342d742b786da) (w 0xb4c16a8230857b 0x135c1ed823d0002 0x10d422882bd09a6 0x1114220843d081a)) (q (w 0x12dc14b81f10502 0x96415b82b103f2 0x46409d835f056a 0x6b40af86a50496) (w 0x14409683a70a7e 0x1302000c36f06da 0xa0625c81f9859a 0xade1ed823d0616))) (q (q (w 0x140c0e683cf0921 0x102c1f48547056e 0x180215bc297057a 0x12c215ec1390cd6) (w 0x400f82a9056e 0xe9c0af853f035a 0x14408c813b025a 0x6352836f06da)) (q (w 0x19ca096c2470931 0x14fc07c81910102 0x3f40d5817a835b 0x3842ea86b9035a) (w 0xea409c80b10a7e 0xdbc1b6805101a6 0x6420d6c001074a 0x3dc07a83450052)))))))) (q (q (q (q (q (q (q (w 0x8410a402981c2 0xa40d680fb068a 0x3842ea81e504b2 0xea409c80b10a7e) (w 0xdbc1b6805101a6 0xaf40bd40218002 0x14429f81390582 0x3d61ed851e8053)) (q (w 0x3e407dc0850321 0x8400f8029068a 0x2c407085d503ce 0xea4069853f0272) (w 0xdbc1b680510002 0x7e04281948003 0x642010c29d0b95 0x9bc13240298102))) (q (q (w 0x9e41c741ad857e 0x124c29d42b7877e 0x4fc0c642bd86de 0xd4415b867e8583) (w 0x93c01042b7836a 0x6d42c34021878e 0xb562d8838e85a7 0xe32160c1390581)) (q (w 0xb3c26642d585aa 0x72c259436d859a 0xe360b680b086df 0xf241e3810d05f5) (w 0xf1c11f863085f7 0xda423f438f8792 0xa5c0f6838e877b 0x1a521c7c291052a)))) (q (q (q (w 0x6a205c5c1002e 0x6e1498019040e 0x12d2103c58f012d 0x44004441f8392) (w 0x17040ae44358046 0x14d4040818b0012 0x10d60348295086a 0x1f421ec5b9012d)) (q (w 0x2221ac069086a 0x1aac04080950036 0x5cc05d80e10cd6 0xa2c14481db013e) (w 0x6e20f864f06de 0x193a05dc011012d 0xef4097428981c2 0x240f98289031a))) (q (q (w 0x24c040807d0526 0x5cc1b7801b0cd2 0x107c0ed864f02ee 0xa26097818e8037) (w 0x18ec1dec039012d 0x2ee03380ba8883 0x63c06f86a70882 0x27c327836f0322)) (q (w 0x111600d841f03b6 0x12742698031071d 0x6c2228093039a 0x107c0b9809f0146) (w 0x7a4132862e8037 0x37c0c8438f83ca 0x76c1b780090102 0x164c14440df883e))))) (q (q (q (q (w 0xe360b8838c8513 0x37e20f80df037a 0x1232222c1cd09a5 0xdbc06f81bd00fa) (w 0xaf206fc41f03b6 0xaf6093818d0682 0x170400b80850d29 0x19c002815d031e)) (q (w 0x3d423482b8889f 0x11a61e483270972 0x13ec255823f0c35 0x11a61e483c708d2) (w 0xb3c23fc2d709f9 0x131a234c4af08d2 0x11a21b6c36d08fe 0x1b40c580fd068e))) (q (q (w 0x9b405882930176 0x7741c78265005a 0x1400180a3013e 0xaf4227816d02e2) (w 0x6c04d81bd00ce 0xdbc20f81db01be 0x19ac058444f8496 0x5b40b8844f010a)) (q (w 0x113e20f836f037a 0xe7425e837b0655 0xcae0af83c7073e 0x82c19582fb0955) (w 0x106c28b83470576 0x114422a80e701fa 0x99c016830d0162 0xe3c1b6806d0972)))) (q (q (q (w 0x7f407d81910566 0x109421a8295052e 0x7741e483c7089e 0x1400180a3013e) (w 0x6f415e816d02e2 0x76c06f80670136 0x39e1b7801b083e 0x82e25683770951)) (q (w 0x46412582970911 0x2ec0c784350526 0x57c1e3808501f6 0x111415e84ff06ee) (w 0xdbc0ed80df00ce 0x39c281801b0a02 0xd8a133c41f0146 0xae408c844b08e2))) (q (q (w 0x2ec00b806d02ba 0x92c132826d0526 0xcae03380050792 0x3f41ce83470765) (w 0xcac2128435052e 0xe3c27b82d1005a 0x2c427f837704ce 0x11140b8816d057a)) (q (w 0xf1c07385010a06 0x26c00d836f02be 0x28c0ed809f03ba 0x19c0028003083e) (w 0x9cc1e0402d81be 0x176c0fe85430566 0x39e2e08425052a 0xbdc05880f30c95)))))) (q (q (q (q (q (w 0xacc09381e5031a 0x3f6002826d04ca 0x5740d684110781 0xa4c05d80170bb6) (w 0x5c40b680e701fa 0x6c0de8067000a 0x107c05181db0136 0x39e1b7802d01be)) (q (w 0x21405d86c10529 0x37c033802d01ce 0x6c20f836f03b6 0xb61c183be8037) (w 0x127205dc43f0505 0xdd432240df839a 0x7940f382fc81cf 0x6b61b682d081fb))) (q (q (w 0x89c17482e105ed 0x189a0eec2790cb2 0x89e1d383a9040a 0x9d40f386270755) (w 0xc3a133c2270722 0xc9c1ac4275847a 0x1ea15ec10b0507 0x6bc0ef407b836e)) (q (w 0xefc0ee83c285a3 0xe2c0d983be83bb 0x5e60bc82d08657 0x994197800503ed) (w 0xdb6109800886c7 0x7021bdc4030205 0x141a0dfc1bf015e 0x7062bc850307ae)))) (q (q (q (w 0xece2f3854f09cd 0x12ea201c1730755 0x922208c4bf053a 0x12da21ac1e703d2) (w 0x7fc30844118822 0x124098443f851e 0x14d2225c15b02ae 0x28c2d0444f8aca)) (q (w 0xa2e145860888d3 0x19b220ac3cd0829 0xf6c13a447f8402 0xade05782b68913) (w 0x149215ec3d50579 0xf6c293448d87aa 0x3061ea80c0898f 0xf92266c3d30b11))) (q (q (w 0x7242ca43e585fe 0x7160e2866689ff 0xed228fc1c90c85 0xc0c24443b5879a) (w 0x6261718188879b 0xf92171c303098d 0xf4c0e243e587be 0xf4e1ee851e838b)) (q (w 0x8d2142c3d50509 0xc040f8823f0062 0x122624985b68603 0x1332263c00d0cad) (w 0x3b42a8451f834e 0x14e600186488a4b 0x16140ef453b812e 0xf241e384e08a7f))))) (q (q (q (q (w 0x138611f84ac878f 0x77a2a1c23f0935 0x7dc149454f82da 0x15be006815a8aa3) (w 0x12922bcc16f0c3d 0x92418b4585859e 0x16260f381e904de 0x13d22c7c0bd02b5)) (q (w 0x63a278c4f106ee 0xbb42e34593808e 0x165619385a885db 0x18ca2d8c2590849) (w 0xc741a245b78426 0x1706093818c8b7b 0x56200ac01502b5 0x172e09386710026))) (q (q (w 0x4c05c868702b1 0xb5616a83be8027 0xa4414a81fd0b85 0x3842e082b683fb) (w 0x9cc1d441ab8356 0x3c2b742b78712 0xae407383b6801f 0x12541f8844d090a)) (q (w 0xe2634f840281cf 0x12161d3869d0755 0x1a741c882710849 0x69c08983ea8723) (w 0x13321f5c3c9078a 0x1052266c1a70b3a 0x42425f81d70812 0x12d424c867b034e)))) (q (q (q (w 0x2404b80a3006a 0xb2c0f981ff051a 0xb7c25783c9078a 0xb6c2e382d903d6) (w 0xafc2d082dd0982 0xc1412c84bd04b6 0x12d2146c307096e 0x12fc1bb80a3099a)) (q (w 0x12d2204c5a10792 0xc94051824107d6 0x28424c84090b9e 0xa3414980690962) (w 0xb7c2578259097a 0x171c16e84c105b2 0x12dc2d0830505b6 0x12d2146c2cb060e))) (q (q (w 0xdd40af80a30a3e 0x53a1f5c3a50756 0x28c25a81a7016a 0x1a425883eb0b42) (w 0xa3c14881ff00b2 0x7ac2e384c1051a 0xb6c16e84b7095e 0xc1418382df05b2)) (q (w 0x53e16583c90b42 0x632146c383074d 0x6bc1df42d9835e 0xb7e1eb852885b7) (w 0xb121f5c6b707e5 0x7f612c822d03fa 0x40c07f801d0d65 0xfbe0e583ee845b))))))) (q (q (q (q (q (q (w 0x14dc18f83750bb1 0x145c1f4845f0736 0x105607085c08813 0x542266c10b03ad) (w 0x594320411b8236 0xd140c480e48a3f 0x626093837081cb 0x6920bfc0af02fd)) (q (w 0x43c23a41a38346 0x6961508604821f 0xd2218fc0b5063d 0x124c130437182d2) (w 0x72c1f8447586e6 0x14de16786a08927 0xf022b7c3750cdd 0xb3c1f645c38706))) (q (q (w 0xa8418545cf8396 0x89c09e82668617 0x50409f83be827b 0xa3410281e08283) (w 0x81432c41e187f6 0x17661fd828d0b86 0xe6c1cf82690701 0x71608581c484d3)) (q (w 0xc8a11fc23f061d 0xdac000432383e2 0xa74255400186d2 0x1a4a11fc23f061a) (w 0x1a4a1b5c4cb0a86 0xdac16b850709c2 0x3bc2f0423f847e 0x81415840438086)))) (q (q (q (w 0xdae1d483a704e6 0x12d21c0c59d0961 0x42c245439f8b3a 0x179e1c186888b3b) (w 0x13fa297c52f06b9 0x1282084c1090062 0x115c1e645ed8062 0x152423b4457847a)) (q (w 0xdec19b4549879a 0x15b4180437b816a 0xfbe08c83ee8c03 0x764059815f02b5) (w 0x66c24d46058206 0xf64085851e8c13 0x16761ee859c8a3f 0x15aa11cc2390615))) (q (q (w 0x1cc1f1430b8392 0xb3c26243e380e2 0x1836180849e8ad7 0x183e05680af022d) (w 0xf0230dc2d70799 0x14a230fc38b06d6 0x4b41874627848e 0x18c601884988c5f)) (q (w 0x12ba319c23d0a51 0x18ba320c4c105ae 0x186c25741f983f2 0x33c33883888c37) (w 0x190e0b880ad018a 0x40a322c0310949 0x19262528645021a 0x13e2327c0770321))))) (q (q (q (q (w 0x13e627d84fd0a46 0xc06255830109e5 0x13d427984f1076d 0x1a9419882b089e3) (w 0x17d2158c28d07f6 0xcb4023868b0682 0xdac2a685c2808f 0x9ac09a44f38706)) (q (w 0xa5400b85ba826b 0x7e425c426b82b6 0x19dc00b80c683f3 0xa4414984f5865a) (w 0x81433e44fd852e 0x47c1c4833303ce 0x1632102c1730c32 0x6ec126433387e2))) (q (q (w 0xa4412882948377 0x89e1c1822684a3 0x4c2199c3270665 0x32405e8619000a) (w 0x100c1d4838b0896 0x56c06286868807 0x4d2225c2d102b2 0x123423c8243048a)) (q (w 0xc9c1f882df0a4e 0x45e07b8116826b 0x5163078145085d 0x14ba23ec32708f9) (w 0x43434b4523864e 0x8fc30084508a5f 0xc045423f895a 0x138416b85428a9b)))) (q (q (q (w 0x163630684da89c3 0x13041f884510c35 0xdbe1b7809b0c1b 0x181e29486070a85) (w 0x181e30386270959 0x5161c48145074d 0x12b21c4c52f0935 0x116435243a78a5e)) (q (w 0x94612c85b104a2 0x12a222cc0310955 0xc4251452f8062 0x2ee322852f0176) (w 0xcda0c1c1cb0305 0xbfc29b4307860e 0x126024859285ff 0x69219bc3dd08ed))) (q (q (w 0xf5414141a58606 0x11de0e4851a8507 0x11f211cc3d70471 0x9b42c4447d87aa) (w 0x119e0e684668a37 0x148228fc1cd0a3d 0xf6c34b452187ae 0xf7e1ef85488a5f)) (q (w 0xcda0e9c3dd03a5 0xf5c0d243378392 0x8e61818238834b 0x115a100c2010405) (w 0x7241ef420387b6 0x3961a780e48607 0x8fa1bdc1cd06f5 0xc3211fc4f10772)))))) (q (q (q (q (q (w 0x221ebc31109c2 0x12221efc5cb0c06 0x24c1ef44578682 0x4a609381590252) (w 0xe361c681db0829 0x1b2400441298252 0x824119436d86da 0x2ec1e38347068a)) (q (w 0x11442b68389074e 0x8f418481ad061e 0xa5c31584c08177 0xfb422984870176) (w 0x8f41b681ad061e 0x19402f831d0612 0x55c0cb818500b2 0x324198842f02b6))) (q (q (w 0x51419282050c86 0xdbc094809f0136 0x64407185968193 0xc9c05d414580ca) (w 0x24071860706da 0x19402f8145032e 0xc04094831d00b2 0x10441eb84510ada)) (q (w 0x27c1b7809b0612 0xd1c11f40bb8192 0x77c0d685bd032e 0x3141b680e3004a) (w 0x494343800f0072 0x2ec0ac809702b6 0x26c1eb8453090e 0x3242088129013e)))) (q (q (q (w 0x2ee1b7866b0612 0x106c08b86850575 0x104422884f9018a 0x62c09e81f903be) (w 0x1b40ac815b030e 0x21418e8309035a 0x27c04d80bb0126 0x1a1a05dc36f0252)) (q (w 0x82a064c18f0cd6 0x8f418085210626 0x6b418684510ada 0x27c04d80c9010a) (w 0x10440ed817102be 0xdbc09480bb02e6 0x102c22740bb8612 0x3260348095010a))) (q (q (w 0xd5411582c7071d 0x94184866b0b7a 0x14d400780090046 0x56c0ac81250192) (w 0x56c08f826700d2 0x1832007c06902b2 0xdbc04d800f0036 0x4434a400f8176)) (q (w 0xe340ac401b898e 0x2ec034800f024e 0xce416a400f86de 0x6bc316818f023e) (w 0xb3c24d4025801e 0x6ac22540bb894a 0x9600780250126 0x2c406280e30d99))))) (q (q (q (q (w 0x4a6168862d0086 0xadc17b82230b79 0x112c07b80ef0786 0x183c0948093010a) (w 0x6bc18482d1004a 0x9604f809b001e 0x128c25280210955 0x129424d82cf0952)) (q (w 0x91c2c2402185f6 0x8429385290a86 0x1ac407d819100da 0x5cc16a8411068e) (w 0x27c012817102da 0x3c0d783090136 0x434193852e8043 0x18ca012c4df093e))) (q (q (w 0x84012c0250396 0x4a61848411013e 0x153a0a2c0b302a9 0x16320aac1b90c1e) (w 0xc44228856d0926 0x27c201823d052e 0x3c09481730042 0x1f41a084748043)) (q (w 0x49c2e0818f010a 0x10440124129835e 0x84094809f0612 0xcd42f24129801e) (w 0xe0c279836b0562 0x84184812902e6 0x111c13a4021801e 0x4a625c82cf05fe)))) (q (q (q (w 0x5b60d5860b0895 0x1a404f8155004a 0x5b427e800f0042 0x84034809f02aa) (w 0x11f427d4025801e 0x9442dd4171894a 0x14ec2dd418584b2 0x4a425941ab8b72)) (q (w 0x6140d5824b095e 0xc240aa816d004a 0x26c0108069001e 0x3240214025813e) (w 0x56c0ac844b024a 0x134220404380d2 0x10c0988005000e 0x554034817302b2))) (q (q (w 0x5cc0ad8227013e 0x84034800f004a 0x862198306801f 0x16a2012c00f0975) (w 0x28c01240218042 0x10e10a85bc804b 0x1164094c241060d 0x90401041318956)) (q (w 0x136c14e84dc8043 0x13041bb84bc82ab 0x11e4193839b02db 0x5b4246417387e2) (w 0x60c32386a082db 0x18420c1c4130836 0x171c308418584aa 0xb0a0d5c2590c4a))))))))) (q (q (q (q (q (q (q (q (w 0x55426f41b984b2 0x7e6031856283b7 0xc24208841f0c65 0x9420f4205804a) (w 0x13040e284b48413 0x49c23585da844f 0x89e11384b28467 0x5cc1da813306e1)) (q (w 0x12f425a83770b3a 0xa7c15084c1064e 0x5b6104802502da 0x5b409380690bad) (w 0x94113416d840a 0x9425a416d82da 0x8161ff81d682e7 0x1492113c47306b9))) (q (q (w 0xaf4121816902ce 0x10642318531066e 0x8fe08583f10b3a 0xa7c09a83790919) (w 0x42c2918245047e 0x8240b9816d075e 0x4dc0878268826b 0x57c1cd81d503b2)) (q (w 0x2cc33b815b06be 0x1392087c3270b02 0x6dc21841378ad6 0x4d609a84be82db) (w 0x5ce0e4848108ed 0x9940f3826d0aa1 0x1c36442098b76 0xae07d84310056)))) (q (q (q (w 0x14d20a2c15f0289 0x8e01580fb0046 0x11ea015c09d0115 0x1682045c3c9078a) (w 0x18740ee423f8142 0x7762d081eb0d06 0x572122c0050ced 0x18540ee8245030e)) (q (w 0xafc129801703e6 0xaa414885b10526 0x5762d085dd00d6 0xac2d0418789da) (w 0x184a015c0050006 0x176c132824584e2 0xa4c00b81f30056 0x61c03582a90522))) (q (q (w 0xae2d0800502ba 0x7cc0f582210421 0xaa4148829304a6 0xac2d085dd00d6) (w 0x44365415d89da 0x57403582a90526 0xe00185a10056 0x109414982530cc5)) (q (w 0xa4a015c5a10b8e 0x1894015415d802e 0x22a0c3c5a104b2 0x82a045c4b30afe) (w 0x14741ce81030062 0x76420e85170832 0x82e31e83c9078a 0x82c25580310aa9))))) (q (q (q (q (w 0x22c08c815902be 0x19dc14980b3052e 0x1b4042807909ea 0x7a415786250b56) (w 0x12d431e802b03ca 0x142d0823f08d2 0x177403581870006 0x1400d4003860a)) (q (w 0x7941a786368037 0x22e0a783168057 0x96400180690b75 0x182424f40b38bba) (w 0xc120c3c1d50b66 0x1fc12b40b38166 0xb1c12d852a80ff 0x1a42ab85bb012e))) (q (q (w 0xc2d082dd0bba 0x2ac0bf858e83d3 0x31c2eb80230d5e 0x28c12d809d0012) (w 0x177403485570b76 0x7a405980030b42 0x94c33a81f68047 0x1a415485bb0526)) (q (w 0x16840f480230bba 0x61a011c0b30006 0x822063c3c9078a 0x13b403485bb065a) (w 0xe00180b30046 0x120a011c25b010d 0x21e22781270102 0xaa42e382290cb5)))) (q (q (q (w 0x169c28c80c68167 0x28c25a80a1013a 0x119426f40c78b42 0xabc04280c6830f) (w 0xa5c2d085c70b42 0x2140c38504818f 0x1894157825900da 0x31c2e284d50996)) (q (w 0x12d41c082a3013a 0xc1400185a108d2 0x61e04982c4818f 0x174406383170b41) (w 0x61c14840c78b42 0x17740638304830f 0x7a60308652818f 0xa9c045420b8012))) (q (q (w 0x10ea045c0c70b42 0x22c2ee40c78106 0x84605b83e08117 0x22c0a786150bb9) (w 0x15fc259408b8b42 0x8fe05184b48443 0x12d20fdc1fb051d 0x16c4105425188d2)) (q (w 0x6e410782130b8e 0xc140a785dd0b42 0x1b4326859a8417 0x12bc20c852d08da) (w 0xe040ce809d03aa 0x12fc2d083c9078a 0x94400184b1023a 0x82c26084b3097a)))))) (q (q (q (q (q (w 0x61a107c14f060a 0x17742d082590552 0x9461078305029e 0x61c0df825303b9) (w 0xaa42348201013a 0x9442ee85a10116 0x61e0a78305041e 0xc2d185150329)) (q (w 0x14f41a1806701f6 0xabc0f580850116 0x96c12985a1010a 0x177404282c7058a) (w 0x61c1058305029e 0xb1c10985908007 0x168400182dd0126 0x39407885bc829f))) (q (q (w 0x92434781dd0452 0x2cc29e85c90b56 0xb74050808b086a 0xc742d08003060a) (w 0x17741058305029e 0x22e1cf84ce8007 0x46008800d0525 0x1a429a829303ee)) (q (w 0x26c1d9830e8167 0xfbc07340e58006 0x22073c0030396 0x79c17a40f18022) (w 0x2d4200414f83ca 0x15340fb41878006 0x1a414980fd0166 0x39a0eec09d037f)))) (q (q (q (w 0xbe20d0c1a100de 0x84426141f78136 0xdfc0f781dd0642 0xc9c03980710696) (w 0xee41db81d304ba 0x67420b861101ce 0xb2c0d080fd098a 0x123c24383f30846)) (q (w 0x6041e7849108be 0x1c604e80030396 0x684038809d0995 0x1602038c3cf0596) (w 0x7bc1f184d3016e 0x2cc2ae80a90472 0x1ce1a5837f00da 0xedc03984170969))) (q (q (w 0xfcc21180e70772 0x12542a3848f090e 0xc0e5849108be 0xd241d880c080e7) (w 0xb8c11c80f5053e 0x67c2738327047a 0x118c23c8073033a 0x72c24a83f10a8e)) (q (w 0x53c25f83cf0006 0x28c038c2cb00e2 0xbe404d807080e7 0x18a2038c4b900e6) (w 0x3f426285d5033a 0xb2c0d0809d0596 0xc0e5848f090e 0x123c243862a80e7))))) (q (q (q (q (w 0x392054c0030396 0x2a40ce84e7047a 0x72c24a85470596 0x1c4039814f05f2) (w 0x28c038c3cf0006 0x130425c807103ee 0xf3c0d084ae80e3 0x1c416582ed0972)) (q (w 0x72c16582e280e7 0x1c403984bb052e 0x1ce018846680e3 0x1302054c2e30975) (w 0xe0419b407180e2 0x92c28785808167 0x131426786a1016a 0x1124059800309d2))) (q (q (w 0x117c1f98423091e 0x2ce00181cb0922 0x1a84265810f0989 0xa4c14881ed0496) (w 0x11e422f80b300d2 0xfc424884490846 0x72c165848f07e6 0x1c40f483af0302)) (q (w 0x12ea059c5770006 0x2cc03880b785de 0x79431f40b38972 0x12542a382748183) (w 0xc184857d0596 0x103a059c0b30396 0x17ec35040e580d6 0x39e00181cb0992)))) (q (q (q (w 0xa7c07a80eb06b9 0x8e411e82e3064e 0x118c22686a10996 0x72c1f8849508a2) (w 0xcd40a040eb8006 0x1ae4034813b02f6 0x34c1d282e901eb 0x1752087c3fb0706)) (q (w 0xe0c08781418182 0x43c07a8658821f 0xe0c1d280d307f6 0x28c059c0710166) (w 0x15ec07580e6821f 0x5c4230864881cf 0x13dc26880b5013e 0x9bc17b821701ce))) (q (q (w 0x43c06086110496 0x2cc1d781cb0596 0x39e059809b00e2 0x39c01280a30af5) (w 0x2c2012c0030166 0xfec06981770376 0x1c405980250706 0x2ce15382e8804b)) (q (w 0x2cc13980c10565 0x2dc073c071004a 0xa5c29340b780e2 0xc16581cb0afa) (w 0x9403880b705de 0xe040ec40b781ce 0x2dc04d80e681d7 0xc1ed830c816f))))))) (q (q (q (q (q (q (w 0xc037818281cf 0xb940738451095e 0x12e40cb8383052e 0xaa413982cb0d6a) (w 0x9405b80710706 0x9405b82ab0cb2 0xf64275402580e2 0x185a038c5730a0e)) (q (w 0x2205bc5e9024e 0x942594087810e 0x39e1378634804b 0x3ac27485950941) (w 0xfcc1f8842308c6 0x8ca075c0030c42 0x1a4087c5db02ba 0x28428580eb02bb))) (q (q (w 0x1c617c831500e2 0x92075c2410ca9 0x724266407180e2 0xbe405180708303) (w 0x60e05a849c80e3 0x4260d38109040a 0xc2508073099d 0x126c018818680e7)) (q (w 0x142c03981090986 0x5740df4073879e 0x188403984c08213 0x36417c80a10212) (w 0x17541b283450146 0x9742e682fd0456 0x1c4154834d01ce 0x188a038c0fd05f2)))) (q (q (q (w 0x151c1e640738516 0x3f6085820281cf 0x1ce09380730be9 0x652084c0770d45) (w 0x274038415d8a66 0x9bc1398610833b 0x6860b28408833f 0xc24883e90b5d)) (q (w 0x16ba0dfc3810962 0xfa40df84cf0116 0x6fe08c80030922 0x63c0ca81b108ad) (w 0x92c1a083928363 0x1b404782b9031a 0x74e00182cb0362 0x11240e98621037d))) (q (q (w 0x67c31081c1091e 0x53c01280710006 0x6fe038809b033a 0x17020e0c2b3021d) (w 0x2dc0d88341011e 0x49c0a78071033e 0x9bc13c8188816f 0x67405b81be8363)) (q (w 0x4408440b7804a 0xd941a280e30012 0x4630885d504ba 0xb2c00882970151) (w 0xd942ea40118c42 0x4403840a98c22 0x94111822b016e 0x6740a7819f05ea))))) (q (q (q (q (w 0xf6c1e785028023 0x1c404d80108213 0x1ac28a83448023 0x1ae08780a907ce) (w 0xd042e0808f0bbd 0x53c038806b00e6 0x6c417a82230456 0x9405b819d0022)) (q (w 0xc24840118972 0xdc01a815c80d7 0xc9c0d04071812a 0x1cc22c810280e7) (w 0x106420e851d016a 0x2841cf863d03b2 0xc420240738aee 0x1cc25a408f8482))) (q (q (w 0xe04075849c80e7 0x133c193810b0142 0x18842bb807309aa 0x107405a81a080e7) (w 0x59418183370a22 0x14041cf83028153 0x2a62be82cb0152 0x1354269832701f9)) (q (w 0x12d403982cb0152 0x2a600183f080e7 0xcd416c836705b5 0xc2fb40b78682) (w 0x9d411e857081d7 0x18c42bd84bb0006 0x1b04049829303da 0x6bc159809f0c22)))) (q (q (q (w 0x2dc32e80a30182 0x9400880730596 0x782039c0730136 0x34c07a40b78196) (w 0xaa417483fb074a 0x3d600880730706 0x3f628582030975 0x3f4020c0710081)) (q (w 0x1c6165832501aa 0xa340688041014d 0xbdc05b834100e2 0x1ad40d981b50162) (w 0x9407a80c1033e 0x1cc00883830276 0x19e405181408083 0x9402082db0456))) (q (q (w 0x10600880730706 0xd4419d82c10161 0xe0c2ec85f10276 0xbbc00581b70cb2) (w 0x1cc02082f305e2 0x172a005c011004a 0x9c2e0404182fe 0x39404340278d22)) (q (w 0x4417480b307ce 0x702038c00b004a 0x6d420a407380d2 0x1c40608072810f) (w 0x1c600580250362 0x1c40db80770d21 0x1c6008800b004a 0x15e41fd828b02b1)))))) (q (q (q (q (q (w 0xe0c0938189010e 0x440058071004a 0x18440cf83628017 0xc18840118016) (w 0x1c600182ba804b 0xa1a039c003061d 0xc11a40878006 0x34600185128167)) (q (w 0xfca06ac0030abd 0xc24740f58006 0x43e001849481fb 0xe620a0c0030795) (w 0xc10d414f8006 0x596001823082bb 0xfb20bfc0030a51 0xc24641898006))) (q (q (w 0x67e00182de833b 0x122a0d0c0030389 0xc2e741b18006 0x6fe00183ea8367) (w 0xdea0e0c00308cd 0xc31741c58006 0x776001851e83a7 0x3a0f0c0030b39)) (q (w 0xc199400f8006 0x7a6001822683cb 0x4d20b9c00302e5 0xc31941358006) (w 0x462e880108007 0x179a00ac0170029 0x93c25c4017827e 0x3400d413f810e)))) (q (q (q (w 0x1cc10f835a801b 0x6e121845108c6 0x7be002832d0b75 0x7de21185590c09) (w 0x782100c08107f1 0x69c0c041e18392 0x172c064815a8407 0x3aa064c06700fa)) (q (w 0xf7425a40eb849e 0x83e11182148417 0x22a108c6bd0781 0x10fc1d2408b8702) (w 0x85e1b1825e842b 0xe42eb804d012d 0x13602f8007000a 0x1fa10dc0a90cc9))) (q (q (w 0x106203fc1eb05c2 0x5020eac1d50152 0x160c1cb421f8b06 0x21a113c1410436) (w 0x42c10d42298886 0x3f623780fc8457 0x1ca118c051025d 0x8f40124235848e)) (q (w 0xafc0278260804b 0xa6c216423984de 0x8dc21642438532 0xb5c0c442378476) (w 0x82c0d8423b87a2 0x5fa0cdc1cf0336 0x28c10542478396 0x185415480108493))))) (q (q (q (q (w 0x804071865e8023 0x3fe08580fe849f 0x125a128c1b70c9d 0x38c0144253836e) (w 0x95613986b48053 0x3a12bc19703c1 0xd4a12fc4bb07b6 0xd72130c2eb036a)) (q (w 0x1942b44269843e 0x18b4084800e84db 0x82c20f810e801f 0x12d412b802884df) (w 0xc4284802084e3 0x3c08484ef094e 0x121404f83250146 0x49c07182710c5a))) (q (q (w 0x2040348153023e 0xb3c0c4400f84da 0x4260e184e68043 0x126a08fc23d0745) (w 0x3c0ad4127834e 0x14023823282a7 0x56e05782d2808f 0x5d40a9c15302ad)) (q (w 0x12404b40b98172 0x5d61ee818082af 0x8d20c0c1cd0851 0xf6c01241a787b6) (w 0x70e1ee8202804b 0x3fa00dc3db0035 0xf6c0f440ff8392 0x66e0e5819a83d3)))) (q (q (q (w 0x93a0e5c1c90409 0x7240fb4203800e 0x73c10581d68393 0x7961ea81e483ef) (w 0xa0c3c1cd030d 0x18c0f7400387b6 0x129c28486ba80c7 0x816051825e83df)) (q (w 0x8ce260823b095d 0x1292039c28100e5 0x127c25084ad07ca 0x2e605c80b0846b) (w 0x93e2e180f90bc9 0x8d6253823d0469 0x97e16386cf0591 0x84c14885a50589))) (q (q (w 0x6e60dc8259084a 0x6c20b2c21902c9 0x4340e242198c7a 0x1a64274426d8062) (w 0xb425e42718416 0x1284120827084eb 0x34e1c180d284e3 0xd4407080290085)) (q (w 0x19fc16e81b504c2 0x2401680408087 0x1704013804701e6 0x9e10281b50086) (w 0xce06d8033030d 0xfea020c05b0235 0x5e12785c3002e 0x5e2021c1a90d51)))))))) (q (q (q (q (q (q (q (w 0x10e02180b1016e 0xe0c1fd82ad06d5 0x2de31e821a808f 0x7a206dc1a10981) (w 0x89c0cf40f38216 0x46e08581cf083e 0x6160f382a50309 0x6f20c3c1fb0c21)) (q (w 0x6220cfc41f040a 0xfda0d0c3d1059a 0xcf41e141a9843a 0x7a611e823a837b) (w 0x9fc0a7815d0485 0x57613f80b2829f 0xd1c05484630579 0x8da0fdc4bf07aa))) (q (q (w 0x68c0ce826906fa 0xf540cb83c30982 0x108c0eb810b064e 0x42c1e9816901ea) (w 0x12fc1ea829703f6 0x107c25a800b0552 0x734086808e8347 0x2942588499016a)) (q (w 0xa9c0d581a3040a 0xaa425f832707aa 0xddc0cf819c811f 0x12fc25e85ab0982) (w 0xa8c1538297011e 0x28424c408f8552 0x6760e3823e814b 0x107a0d1c0310381)))) (q (q (q (w 0x6760ce84b1040a 0x12d4085820b0345 0x57c11541a38962 0x82c0ce81a30192) (w 0x68e03e8009096a 0x68c04b80050071 0x25c07885910076 0x2942c8808f0346)) (q (w 0x82c2ff81b08077 0x12d4085819d096a 0xee01d808101c6 0x42c04e819b095d) (w 0xec25984b5011f 0x12f204ec0a30077 0xf6c25d40a58276 0x814070815a81e3))) (q (q (w 0x3bc1c1853e8337 0x3be0d782050a82 0x192c2e181170a7d 0x67605581af040a) (w 0x3ec17b82230689 0xefc046838706ce 0xb4408a80f7033a 0x3bc0c685e10146)) (q (w 0x6ea046c1af0336 0x66c046817d0706 0x23610280af0156 0xb409d833b0085) (w 0xb604681af040a 0x660fa80190011 0x10e13d804500a9 0xeb2022c177028d))))) (q (q (q (q (w 0x5e406580cf04e6 0x11405180b10d6a 0x26c0c785fd0086 0x151412a4043835e) (w 0x33c19e80a3075a 0x161c11881790196 0xb6c04d82050162 0x27c08b4045835e)) (q (w 0x114056813905a2 0x1102021c2db0086 0x62c0028045800e 0x30400c40558b5a) (w 0x80403e80950126 0x27c02a818f0bfa 0x5e406280cd0146 0x10c1c580b10b0e))) (q (q (w 0x2340d782050136 0x9b42534019805a 0x161a021c11f09a6 0x6432586810672) (w 0x660d78205005a 0x87c25f847d0931 0x6405184bb0af6 0x180406f402d813e)) (q (w 0x1114012809f08a2 0x104410284b7005a 0x3c200cc0190146 0x27425b402d8492) (w 0xd841b984bc80ab 0x9b2046c24b0632 0xb408740958482 0x2ae0168268813b)))) (q (q (q (w 0x12f2060c0310305 0x48c25e40c584b2 0x33601681d88197 0x992067c35f025d) (w 0xe0c25e40df86be 0x3c61c384bc81df 0x12f207bc35f04c5 0xda425e410f84ba)) (q (w 0x45e0168358822b 0xd72091c12b0979 0x179425e412b805a 0x4ee1af832e825f) (w 0x3d2054c02d0151 0xb403540f5805a 0x506016814080d7 0x11fa0a3c2250979))) (q (q (w 0xb427f417786be 0x5f6016817e82f3 0x99a0bfc35f0cf5 0x78c25e418386be) (w 0x66e1af82888317 0xe420c4c02d0311 0xe1425e419d86be 0x6ae0fe84bc8347)) (q (w 0x6c20ddc35f0b79 0x170c25e41b1805a 0x7361fd84bc838f 0x6ca09ec35f0279) (w 0xb40df41b3805a 0x70601681c0837f 0xc2a0e9c02d03a5 0xd7c27a41d7805a)))))) (q (q (q (q (q (w 0x5ce016817283b3 0x72a09ac02d0269 0xd7c00641cb805a 0x78e1af8208801b) (w 0x168a005c00b0979 0x425e41f586be 0x3ae01680ea8003 0x86a0fdc35f0b0d)) (q (w 0xb40e441fd805a 0x8261af82168393 0x80a105c5750979 0xb4123420386be) (w 0x1ce0168072842f 0x3f210dc35f0cc1 0xd7c0ad40fd805a 0x8761af825e82b7))) (q (q (w 0x8620dcc1b90979 0xb40ea4219805a 0x34e06984bc83ab 0x12f2019c02d0065) (w 0xb41154047808e 0x2de01680b6843f 0x12f208dc02d0235 0x17ac25e4017802e)) (q (w 0x8961af82308447 0x820c2c1850979 0x146c06f4021805a 0x2440a18056805b) (w 0x43c148805304ee 0x14e03081230316 0x12cc167806f01d5 0x15e25784bb0972)))) (q (q (q (w 0x77a037c0310391 0x16fc27540918272 0x87c26c410f8442 0x4e6114809c8247) (w 0x43e087822109b1 0x134426182cf034d 0x1ab20a1c4d3093a 0x3060df80f50182)) (q (w 0x2bc0b7801302a5 0x2be07480dc8027 0x25a05cc0130171 0x3760338037806e) (w 0x2641de40e9810a 0x17c03a8007000a 0x73c045821e80eb 0x69e0da819082df))) (q (q (w 0x4b60cf812d0465 0x3d204ec19f0139 0x67c08140f5833e 0x4060cf81008207) (w 0x332082c19f0209 0x67c0fb40cd833e 0x5360cf814c837f 0x3420a8c19f02a1)) (q (w 0x67c06a40d1833e 0x2a60cf80a881ab 0x502035c19f00d5 0x67c0be4141833e) (w 0x6260cf818882fb 0x6c20e7c19f0459 0x67c0f241b1833e 0xe0cf800283cb))))) (q (q (q (q (w 0x7f2075c19f01d5 0x67c0f741f7833e 0x7f60cf823283df 0x86207ec19f01f9) (w 0x67c0ea4219833e 0x1060cf804083ab 0x2da10fc19f043d 0x67c05540b7833e)) (q (w 0x7a60cf81e88157 0x302010c19f0041 0x67c09c40c1833e 0x6860cf81a08273) (w 0x48a02bc19f00ad 0x67c0b74123833e 0x62e03e818a82df 0x12d20a7c05b029d))) (q (q (w 0x17cc0f5419f83ee 0x13e02780de8443 0x37e14b80030975 0x4ba113c15f0756) (w 0x7b41494229869e 0x8f400180b3052e 0x8ae04e843709ce 0x8b612d80610521)) (q (w 0xc8c0a881190119 0xa6c0b2408d816a 0x7c41e6823d0532 0x8bc03841198c72) (w 0x57c0fb40718312 0x69414f828482cb 0x69611e8003079a 0x4ac076c0ed0351)))) (q (q (q (w 0x59c0b481d10506 0x78410f812b864e 0x1134167807082cf 0x57c0f24071813a) (w 0x314111826b052e 0xa5c16581b882d3 0x3320d4c025079a 0x5a066c1630222)) (q (w 0x852088c2290cf2 0x51e06280ef028e 0x58e08f82cb0311 0x1c04182130439) (w 0x6e608c84b68107 0xa0e8c411042d 0x23409c41198232 0xcc020831b00ba))) (q (q (w 0x103405a81f10646 0xce035845f01ea 0x12da09cc23d03f9 0x69425f405780ae) (w 0x118c04e8547075e 0x2d408141a58152 0x43624d8031021a 0x92c07e83750421)) (q (w 0x81411686730522 0x151c15a81b9018e 0x12cc08e82970596 0x5f404e8437034a) (w 0x3f604f811f0312 0x4ec0f680310165 0xa5c04e8437041a 0x69407e80bb00ae))))))) (q (q (q (q (q (q (w 0x47c04d818902fa 0x12ec04d8139013e 0x10440d484b880af 0x6cc04e817d0a8e) (w 0x47c04d84b3095e 0x4ba059c057013e 0x29419a809f02c6 0x15e02b82050166)) (q (w 0x2ce04f809b0259 0x74a02bc4bb00ae 0x12c207ec5470c82 0x15e051820500ae) (w 0xa7410b4139896a 0x5f60cb81b082c7 0x12fc02b81dd0969 0xea42b7843e834b))) (q (q (w 0x51c00541a98756 0x1740e741118222 0x10605a81510082 0x7040c0801d015d) (w 0x7408e8040803b 0x784066821f0266 0x156405484190216 0x71a020c0f5081a)) (q (w 0x87c0cb815f008e 0x6a425b404783c2 0x54414b814f02be 0x2d400183cd029a) (w 0x1364273823d023a 0x1034054845100ae 0x11c404e843701ea 0x3b408b40af80d6)))) (q (q (q (w 0xebc11383250156 0x4cc08580a908c6 0x10640f080cd043e 0x1362057c0af0152) (w 0x9d2019c0570066 0x7840238197069e 0x2bc08884b70066 0x58400e4033834a)) (q (w 0x48c08581e1019a 0x2a420c805709b2 0x6a200ec0f50ab2 0x1040af84b70552) (w 0x12d40358471043e 0xcc02b801d023a 0xc9418f4041834a 0xac18c82ad0416))) (q (q (w 0x117c02080ef014a 0x6940a4803300d6 0xce11680088057 0xac02b80db0969) (w 0x684272401d803a 0xae27384eb047a 0x14e2020c01d0961 0x128403280370132)) (q (w 0x13a4273847d026a 0x51407f404780ae 0x65c0bc40af843e 0x87c2e980aa81b7) (w 0x76414840ed8216 0x1a400182970526 0x39c21041178082 0x15c0d6810f02ea))))) (q (q (q (q (w 0x76c0cc83f4823b 0x46c05580c30266 0x8f410f81e10006 0x4e40858117003a) (w 0xca41fe816a8187 0x8f400180ab0486 0x87c0f081330036 0xe5400dc10b0152)) (q (w 0x45c25b81390186 0x11a055c4bb003a 0x13a4054816908c6 0xa023c06900ae) (w 0x57c00a8293052e 0x4d40238069043e 0x35200ac0ab0082 0x1e4215810f0596))) (q (q (w 0x88c0d58221052e 0x1a402b8147018a 0x1bc07a4047830a 0x1a408e8099046a) (w 0x5402380570222 0x4e408580ab0082 0x8f40b184e8802b 0x3ca020c05709b2)) (q (w 0x11e26f8155064e 0x8f4023823d03a1 0x10600a84b70082 0xe5409c801d0035) (w 0x12ec00a84b70082 0x1640f8813e802b 0x5404784b28037 0x3ac25c40158272)))) (q (q (q (w 0xb24196821c803b 0x11e09080148083 0x5202bc0cb0029 0x38c00a406f81c2) (w 0x226044801480f3 0x52042c0850029 0x1dc00a40818102 0x1f603e801480ef)) (q (w 0x52047c18d0029 0x64c00a40ab8322 0x32e0c780148187 0x5206ac1b70029) (w 0x159c00a40e1832a 0x3ae0d7801481c7 0x52079c1250029 0x159400a410f836a))) (q (q (w 0x46e33f8014822f 0x5208ec6810029 0x3ec00a41218c5a 0x48e0cd801481f7) (w 0x52092c32b0029 0x16dc00a407b80f6 0x4e622780148267 0x52024c0490029)) (q (w 0xb6400a413f8346 0x51e2ad8014828b 0x520a4c16d0029 0x80400a414d83f6) (w 0x5462da8014829f 0x520aac59f0029 0x94400a40c98192 0x5a6101801482c7)))))) (q (q (q (q (q (w 0x52014c0290029 0x151400a40238046 0x54e0a9801482d7 0x52007c00f0029) (w 0x86c00a415782ae 0x5e6129801482db 0x520adc15b0029 0x109c00a4027804e)) (q (w 0x6600c80148303 0x520c2c54b0029 0x14c00a401f803e 0x4e009801480a7) (w 0x520c6c5690029 0x3a400a40b98172 0x63e2b0801481d3 0x520c8c1a70029))) (q (q (w 0xb9c0de40158316 0x54a0c5c0d50d8e 0x424281413d827a 0x13440d084d68213) (w 0x8340274193847a 0x62c03d404f8522 0x34606884c080f7 0x474089817d0299)) (q (w 0x47c0c482cb0176 0x760d6801c8177 0x2460fa8091019d 0x61a058c1850161) (w 0x61c12281770412 0x4ea089c2a902ee 0x18540f3817f03fe 0x4615481130022)))) (q (q (q (w 0x2c2089c1290941 0x154c08040b182b6 0x234043413b8282 0x42c06681ce810f) (w 0xbc09d408d82ea 0x3640488144819b 0x2460818105020e 0x156405484190119)) (q (w 0x1e40dd408d81ea 0x3e422e41038426 0x22403c81030156 0x83c0dd40f9818e) (w 0x2e4037811b06a2 0x40c1dd80aa820b 0x22603c80c70112 0x184a037c06f0321))) (q (q (w 0xaa400980e5033a 0x2f405681828027 0x2b610f815f02a6 0x2a423181670a01) (w 0x2402480ae817b 0x7840cb808f01b2 0x19e4019408f831a 0xf32019c4b701d2)) (q (w 0xca057c4e7026e 0xce04285ef0112 0x32c0cb81e10455 0x10f404b8051005e) (w 0x374004405180c2 0x13a030c16900a2 0x37e08b806701be 0xce25b803300c2))))) (q (q (q (q (w 0x2e41d0810f0499 0x4e40c780c9009e 0x18c03486510a6a 0xc14b80ec809f) (w 0x138c277823d00c3 0x5b2019c033009e 0x21406f404f80a2 0x30406c804f00a3)) (q (w 0x22027c50b096e 0x58c03d8079001a 0x360268535014e 0x136271806109dd) (w 0x1340068077014d 0x36019811f009e 0xce21080e706ad 0x3640df81cb0596))) (q (q (w 0x12c00f819702aa 0x126085863b0092 0x32c025c0d901b5 0xc0c1ab404d803e) (w 0xcc406b81d702be 0x42c0a680b1032e 0x5540b582cb0686 0x11c085804d044a)) (q (w 0xbc01e803f009a 0x12d40858049012e 0x5a405f800900fe 0xcc0e5403d8bde) (w 0x554165810b02ea 0x79c06580f7032e 0xcf4092850d019e 0x5b410e84b501b2)))) (q (q (q (w 0x9f42f7803d000a 0x6c01b4033801a 0x6e04e84430012 0x2ac0ab80d90199) (w 0x42c0ba803d832e 0x151c211801b015e 0x5a4019809d01ea 0x12ba019c099001a)) (q (w 0x4ec1ab858b00e2 0x42c07a855901fe 0x36430f814c807f 0x87c0cb815f007e) (w 0x3d421184b502ea 0x264019806d010a 0x29a019c00d04fa 0x30201fc44102f2))) (q (q (w 0x14023c16d01b2 0xcc2858169007e 0x36405d8136807f 0x21403b80c10312) (w 0x142c08f8043007e 0x382019c00d0066 0x1040c6803f8686 0x3c04b40418112)) (q (w 0x2ba007c14f006a 0x3d42a38559011e 0xda01ac041013a 0x9f4007803500ca) (w 0x3e04c8033001a 0x2040428105022d 0xd60a480348093 0x65c06a8219015d)))))))))) (q (q (q (q (w 0x2742a380350052 0x1bc05c40358082 0xcc024800f006a 0x139a006c00d04fa) (w 0x81a007c4eb03d2 0x782019c1690072 0xd625a810b007a 0x10dc07f811906ad)) (q (w 0x3d42ac809d0a8e 0x12dc25a801b056a 0x240b680dd01b2 0x38200dc169006a) (w 0x30406c816d008a 0x11a01ac01b0a16 0x6c01a80050a16 0x7841e681088037))) (q (q (w 0x6b4015809d0a8e 0x21401ec077006b 0x6e006801b0083 0xbc034810b0391) (w 0x1a429a802f0456 0x3e4015404581ea 0xcdc00784c48057 0x17c03a815902be)) (q (w 0x72425a400f81e6 0x24056802a808f 0x6c07a8423001e 0x44c271400f801a) (w 0xdc017850b0392 0x10dc0078065012e 0x6c04e80f5008a 0x12ba006c00d0082)))) (q (q (w 0x22007c4c10386 0x5bc25a401b82d2 0x12ea020c00d0057 0x116020800d026a) (w 0x4040cb80d901f5 0x126211855902ea 0x142c01781c901e9 0x19404b84b5006e)) (q (w 0x62201bc041008a 0x116273823d026e 0xa026c1650191 0xd41d780bd0822) (w 0x1f4004810b009a 0x1dc02280410102 0xe0068037010a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1121512317907263602),(1,15033958515),(5,121510666362994),(7,175938773155905),(8,9298280533166518886515),(9,76171514127698471303569523),(10,12617670770),(11,1139547609688113266),(12,16980295873),(13,819739804375761011),(14,76170591758937148277579802),(15,14698299562),(16,53332421509149),(17,120960977658003),(18,23623114840),(19,139103321907373),(20,1540235),(21,16644571318),(22,8302016733896340799603),(25,7932919691499348738163),(29,15101255872),(30,1135030266030981275),(31,13624557722),(33,1008906381753581655),(35,15975745159576307499022),(36,1950179039537135630),(37,851274342179667982),(38,7932924195648127377456),(40,9335174020763980357747),(41,118207835955314),(42,1843286),(43,12148170866),(53,420),(57,1585405621930041424),(59,1286299),(62,1269907),(65,120410885677171),(66,1794203),(67,108211479824619446408241174),(69,136352328237113),(70,2398324456151599693830),(72,747792255407723259190506209294),(74,5838921745),(78,428),(82,1139547610090487922),(84,413),(89,16913014881),(91,9664208952),(92,136901479989383),(96,100065222197290),(97,103366039781530),(98,120410953375858),(99,14765744267),(101,12617924762),(103,819754100241612915),(104,138542827569181),(105,1139547609419292786),(110,118207835938951),(112,11946770586),(113,12282388594),(117,16980123837),(119,139104933027954),(120,139104664330354),(122,432),(124,138553163079795),(126,1932182789077205089),(134,1360172859036983324),(136,139104932782194),(138,134704335839346),(139,1269894),(142,139104932823221),(143,15033565265),(144,139101174317210),(145,6936809037711749038195),(147,5756032738067560767504),(148,183624280449038),(149,13577362151128839987257),(150,138548935262305),(151,1139547610761887858),(152,1504338624648249431),(153,14698561675),(157,3221569550),(158,9298280510624181411955),(159,136903292002418),(161,106393737249317174048325686),(162,139101174382762),(163,16980091048),(166,846776797584769139),(167,1458315),(168,139104597278913),(174,12322825909438941159438),(177,16979935389),(180,100065894031475),(181,14698561738),(182,819748601005752435),(184,13577920650814249771098),(185,4362534929),(192,139101174382746),(196,6510313552),(199,14698070158),(201,1135026965079400502),(207,12885360688),(213,986406526230118514),(214,1135030266030686301),(216,4362567728),(226,391857151737724942),(230,1139547609419415666),(234,4362567736),(241,8043748772530420236403),(247,1360210242432663590),(252,986407080079843475),(258,1581239),(268,9664208956),(271,532536),(284,121510397894811),(299,1548353),(311,3506368),(312,13577920636520598339632),(343,123709756645530),(427,123157516910631),(478,693636815651946630),(500,3449143),(515,3449175),(529,3547457),(539,3514703),(542,118211594109078),(544,806229005359464582),(559,3449191),(644,123154966773809),(645,12886081585),(666,118209782169742),(675,3514721),(684,3547439),(712,14429642890),(716,12282159242),(739,123709622509772),(753,139104060383445),(758,105562780467215),(764,1121520016703504534),(775,12148154512),(825,118207634620554),(838,123159866687693),(845,1139547609419415733),(866,120410684416142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2545478,get4 s2545478 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2545478 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x21a006c06903c5 0x27c019403583e2 0x4b40214037840a 0x6404d809f0083) (w 0xdc0018205096e 0x2d40f740378006 0x151c0d681430312 0x47c07a8559013a)) (q (w 0x77c30780ce8087 0x81407581810246 0x27407e8508808b 0x26c06e80450276) (w 0x25c017816d01b2 0x81401b800500ce 0x6402040378006 0xdc04d8205096e))) (q (q (w 0x14401bc003013e 0x118c01081708083 0xc404840218152 0x10401084a706ae) (w 0x1dc08f8143021a 0x156404e854700fa 0x81401b808501ea 0x1dc0218003013e)) (q (w 0x27c1028037010a 0x7425b40218006 0x21403b80210032 0xe001803700da) (w 0x7601180c70011 0x8600180a10065 0x840fc80f90011 0xabc2e3801d05ba)))) (q (q (q (w 0x28401c401d8006 0xa018c6c50047 0x110401f40338142 0x6c018816b0066) (w 0x6e00e80830006 0x6c2cc8023012d 0x6e001801d0106 0x28401c80070019)) (q (w 0x3600180210a6a 0x36400ec50b0181 0x5a4019844101c2 0x12842f681288043) (w 0x65c0d8802389c6 0x27421b80090052 0x36019800d0a16 0x34003805f0779))) (q (q (w 0x1e00d80210066 0x5cc0ea81270959 0xc050801c801b 0x1c002816d01b2) (w 0x3d42858046800b 0x1940508097005e 0x160018007000a 0x1600280a30005)) (q (w 0x2542504007822e 0xc5434d401b899e 0x65c0af814d023a 0x36400d8219016e) (w 0x2e200ec01d096e 0xb42fc801d004e 0x3c00d84b6803b 0x4607a84230022))))) (q (q (q (q (w 0x340af813d02b1 0x4c13784370046 0xc049801d0022 0x1dc003808500fa) (w 0x67a006c033000a 0x3404580330a16 0x4ac09884b68023 0x9c410c80b7009a)) (q (w 0x9bc054843708c6 0x1c1d780110a16 0x1e0068033000a 0x142c25780d10969) (w 0x14019800700ee 0x30a001c0030146 0x15c09f833b0472 0x5c0a3817b077e))) (q (q (w 0x29407781cd01a6 0x101c1f48034800b 0x3602a800788be 0x14c0d581330ce5) (w 0xa2008c085018a 0x12a009c59104ae 0x25c06580e1005e 0x12d4085843d0002)) (q (w 0x12d4009803d0006 0x4e00180110222 0x2141648001003d 0x178c097816305ee) (w 0xcfc19a83410d1a 0x3a000c0a5000a 0x126404c8007083a 0x1625b84b1012a)))) (q (q (q (w 0x92007c059096a 0x12dc11e800502ba 0x42c024845b0872 0x3c0c7802f0976) (w 0xc0098001096a 0x1cc0038454800b 0x1e25d823d0326 0x12ec11e81c50325)) (q (w 0x1c02c8097005e 0x1401e84b50216 0xc00984b70002 0x1601d80018056) (w 0x16c02e814b0119 0x1ac10f800d02c2 0x425a8005096e 0x57c10f40018962))) (q (q (w 0x38c0a7859902b2 0x600084b50006 0x7cc04981150529 0x7ac09081450012) (w 0x5441a7833901e2 0x2c00a83c30052 0xc008800101d6 0x81404f8042800b)) (q (w 0xc04d8011000a 0x6405940038002 0x28c00184bb0002 0x2) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h55 h59 h61 h76 h79 h80 h95 h111 h117 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have u23 := (R (R (R Z3922 u12 12) u76 76) u87 87)
  have u39 := (R (R (R Z3928 u12 12) u76 76) u103 103)
  have u51 := (R (R (R Z3934 u12 12) u76 76) u115 115)
  have u56 := (R (R (R Z3936 u12 12) u76 76) u120 120)
  have good : Claims4 f s2545478 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1836 98),Z3540,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u79 Z658 79),(R Z2191 u59 59),Z3866,(R u79 Z658 79)⟩,⟨(R (R u23 Z1153 23) u55 55),(R u63 Z2388 63),Z4139,(R (R u23 Z1153 23) u55 55)⟩,⟨Z1447,(R Z2990 u50 50),Z1447,Z1447⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1932 98),Z3618,(R u65 Z227 65)⟩,⟨(R u80 (R u79 Z812 79) 80),Z2240,Z3903,(R u80 (R u79 Z812 79) 80)⟩,⟨Z1267,(R (R (R u51 Z2619 51) u55 55) u59 59),Z1267,Z1267⟩,⟨Z1510,Z3113,Z1510,Z1510⟩⟩,⟨⟨Z402,(R u56 (R u39 Z2021 39) 56),Z3721,Z402⟩,⟨(R u18 Z981 18),Z2320,(R (R Z3939 u12 12) u76 76),(R u18 Z981 18)⟩,⟨(R u82 Z1329 82),(R u119 (R u117 Z2739 117) 119),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1550,(R (R Z3226 u125 125) u128 128),Z1550,Z1550⟩⟩,⟨⟨(R u79 Z551 79),(R Z2112 u97 97),Z3813,(R u79 Z551 79)⟩,⟨(R u117 Z1058 117),Z2361,Z4064,(R u117 Z1058 117)⟩,⟨Z1395,Z2932,Z1395,Z1395⟩,⟨(R u34 Z1723 34),Z3317,(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1852,Z3575,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z664,Z2198,Z3875,Z664⟩,⟨(R u23 Z1190 23),Z2435,(R u23 Z1190 23),(R u23 Z1190 23)⟩,⟨Z1481,Z3003,Z1481,Z1481⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1943 98),Z3635,(R u65 Z238 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2255,Z3915,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1277,(R u56 (R u51 Z2654 51) 56),Z1277,Z1277⟩,⟨Z1527,(R (R Z3120 u123 123) u128 128),Z1527,Z1527⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2060 u103 103) u120 120),Z3735,(R u65 Z446 65)⟩,⟨(R u82 Z1000 82),(R (R Z2328 u111 111) u125 125),Z3952,(R u82 Z1000 82)⟩,⟨Z1341,(R u56 Z2767 56),Z1341,Z1341⟩,⟨(R u63 (R u23 Z1562 23) 63),(R u63 Z3246 63),(R u63 (R u23 Z1562 23) 63),(R u63 (R u23 Z1562 23) 63)⟩⟩,⟨⟨(R u79 Z557 79),(R u34 Z2131 34),Z3831,(R u79 Z557 79)⟩,⟨(R u18 Z1081 18),Z2367,Z4077,(R u18 Z1081 18)⟩,⟨Z1412,Z2948,Z1412,Z1412⟩,⟨(R u98 Z1739 98),Z3333,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u117 Z1888 117),Z3587,(R u65 Z127 65)⟩,⟨(R u80 Z709 80),(R (R Z2219 u111 111) u123 123),Z3883,(R u80 Z709 80)⟩,⟨(R u56 Z1200 56),(R Z2460 u16 16),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z3016 u114 114),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u39 (R u23 Z310 23) 39),(R (R u39 Z1979 39) u55 55),Z3670,(R u39 (R u23 Z310 23) 39)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2271 u76 76),(R (R Z3923 u12 12) u76 76),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1286 u81 81),Z2693,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z1532,Z3195,Z1532,Z1532⟩⟩,⟨⟨(R u65 Z452 65),(R Z2089 u33 33),Z3758,(R u65 Z452 65)⟩,⟨(R u82 Z1010 82),Z2339,Z4040,(R u82 Z1010 82)⟩,⟨(R Z1367 u59 59),(R u117 Z2788 117),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z1617,(R u63 Z3267 63),Z1617,Z1617⟩⟩,⟨⟨Z637,(R u98 Z2151 98),Z3837,Z637⟩,⟨(R u82 Z1107 82),Z2374,Z4121,(R u82 Z1107 82)⟩,⟨Z1425,(R (R Z2961 u123 123) u125 125),Z1425,Z1425⟩,⟨(R u51 (R u39 Z1763 39) 51),Z3341,(R u51 (R u39 Z1763 39) 51),(R u51 (R u39 Z1763 39) 51)⟩⟩⟩,⟨⟨⟨Z139,(R u34 Z1910 34),Z3614,Z139⟩,⟨(R u80 (R u79 Z805 79) 80),Z2224,(R (R Z3895 u12 12) u76 76),(R u80 (R u79 Z805 79) 80)⟩,⟨Z1235,Z2488,Z1235,Z1235⟩,⟨Z1502,(R Z3092 u59 59),Z1502,Z1502⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R u39 Z2016 39),Z3688,(R (R Z349 u87 87) u103 103)⟩,⟨Z951,(R Z2299 u61 61),(R (R Z3930 u12 12) u76 76),Z951⟩,⟨(R u82 Z1316 82),(R u119 (R u117 Z2730 117) 119),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1539,(R Z3201 u61 61),Z1539,Z1539⟩⟩,⟨⟨Z512,Z2102,Z3763,Z512⟩,⟨Z1023,Z2356,Z4050,Z1023⟩,⟨(R (R Z1390 u95 95) u123 123),(R u56 (R Z2881 u55 55) 56),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R Z1631 u16 16),(R u63 Z3271 63),(R Z1631 u16 16),(R Z1631 u16 16)⟩⟩,⟨⟨(R u79 Z648 79),(R u98 Z2160 98),Z3858,(R u79 Z648 79)⟩,⟨(R u82 Z1120 82),Z2378,Z4130,(R u82 Z1120 82)⟩,⟨Z1438,Z2968,Z1438,Z1438⟩,⟨Z1799,Z3495,Z1799,Z1799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1837 98),Z3542,(R u65 Z24 65)⟩,⟨(R u79 Z659 79),(R Z2193 u59 59),Z3868,(R u79 Z659 79)⟩,⟨(R (R u23 Z1154 23) u55 55),(R u63 (R u39 Z2390 39) 63),Z4140,(R (R u23 Z1154 23) u55 55)⟩,⟨(R Z1470 u61 61),Z2992,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1936 98),Z3619,(R u65 Z232 65)⟩,⟨(R u80 (R u79 Z813 79) 80),Z2250,Z3907,(R u80 (R u79 Z813 79) 80)⟩,⟨Z1268,(R (R (R u51 Z2620 51) u55 55) u59 59),Z1268,Z1268⟩,⟨Z1513,Z3117,Z1513,Z1513⟩⟩,⟨⟨(R u1 Z421 1),(R u56 Z2025 56),Z3722,(R u1 Z421 1)⟩,⟨(R u18 Z985 18),(R (R Z2323 u111 111) u125 125),Z3944,(R u18 Z985 18)⟩,⟨(R u82 Z1331 82),(R u119 (R u117 Z2742 117) 119),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z1552,(R (R Z3227 u125 125) u128 128),Z1552,Z1552⟩⟩,⟨⟨Z554,(R Z2114 u97 97),Z3826,Z554⟩,⟨(R u117 Z1069 117),Z2363,Z4068,(R u117 Z1069 117)⟩,⟨Z1399,(R (R Z2935 u59 59) u61 61),Z1399,Z1399⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3325,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u39 Z1854 39),Z3578,(R u1 Z99 1)⟩,⟨Z669,Z2200,Z3880,Z669⟩,⟨(R u56 (R u23 Z1191 23) 56),Z2456,(R u56 (R u23 Z1191 23) 56),(R u56 (R u23 Z1191 23) 56)⟩,⟨Z1490,Z3004,Z1490,Z1490⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1948 98),Z3639,(R u65 Z239 65)⟩,⟨(R u82 Z906 82),Z2257,Z3916,(R u82 Z906 82)⟩,⟨Z1280,(R u51 Z2655 51),Z1280,Z1280⟩,⟨Z1528,(R (R Z3122 u123 123) u128 128),Z1528,Z1528⟩⟩,⟨⟨(R u65 Z447 65),Z2064,Z3737,(R u65 Z447 65)⟩,⟨(R u82 Z1007 82),Z2329,Z3959,(R u82 Z1007 82)⟩,⟨Z1349,(R u56 Z2768 56),Z1349,Z1349⟩,⟨(R u63 (R u23 Z1568 23) 63),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u63 (R u23 Z1568 23) 63),(R u63 (R u23 Z1568 23) 63)⟩⟩,⟨⟨Z558,(R u34 Z2134 34),Z3832,Z558⟩,⟨(R u18 Z1089 18),Z2369,Z4078,(R u18 Z1089 18)⟩,⟨(R Z1418 u12 12),Z2958,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3335,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u117 Z1898 117),Z3589,(R u65 Z128 65)⟩,⟨(R u80 (R u79 Z751 79) 80),(R (R Z2221 u111 111) u123 123),Z3884,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u56 Z1202 56),(R Z2461 u16 16),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z1498 u125 125),(R Z3017 u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨(R u39 (R u23 Z316 23) 39),(R (R u39 Z1982 39) u55 55),Z3680,(R u39 (R u23 Z316 23) 39)⟩,⟨Z917,(R Z2275 u76 76),(R (R Z3924 u12 12) u76 76),Z917⟩,⟨(R u18 Z1299 18),(R (R (R Z2696 u114 114) u115 115) u120 120),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z1533,(R Z3198 u61 61),Z1533,Z1533⟩⟩,⟨⟨Z455,Z2091,Z3759,Z455⟩,⟨(R u82 Z1011 82),Z2341,Z4041,(R u82 Z1011 82)⟩,⟨Z1370,Z2799,Z1370,Z1370⟩,⟨Z1628,(R u63 Z3268 63),Z1628,Z1628⟩⟩,⟨⟨Z638,(R u98 Z2154 98),Z3848,Z638⟩,⟨(R u82 Z1109 82),Z2375,Z4122,(R u82 Z1109 82)⟩,⟨Z1427,(R (R Z2964 u123 123) u125 125),Z1427,Z1427⟩,⟨Z1781,Z3488,Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),(R u34 Z1916 34),Z3615,(R (R Z193 u66 66) u76 76)⟩,⟨(R u80 (R u79 Z806 79) 80),Z2228,Z3896,(R u80 (R u79 Z806 79) 80)⟩,⟨Z1247,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z1247,Z1247⟩,⟨Z1503,(R Z3093 u59 59),Z1503,Z1503⟩⟩,⟨⟨Z353,(R u56 (R u39 Z2017 39) 56),Z3706,Z353⟩,⟨(R (R (R Z965 u81 81) u87 87) u115 115),(R Z2300 u61 61),(R (R Z3931 u12 12) u76 76),(R (R (R Z965 u81 81) u87 87) u115 115)⟩,⟨(R u82 Z1319 82),(R u117 Z2733 117),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1541,Z3223,Z1541,Z1541⟩⟩,⟨⟨Z528,Z2103,Z3764,Z528⟩,⟨(R u23 Z1037 23),Z2357,Z4054,(R u23 Z1037 23)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u56 (R Z2883 u55 55) 56),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u80 Z1644 80),(R u63 (R u56 Z3272 56) 63),(R u80 Z1644 80),(R u80 Z1644 80)⟩⟩,⟨⟨Z654,(R u98 Z2161 98),Z3859,Z654⟩,⟨(R u82 Z1121 82),Z2379,Z4131,(R u82 Z1121 82)⟩,⟨(R Z1441 u76 76),Z2969,(R Z1441 u76 76),(R Z1441 u76 76)⟩,⟨(R u98 Z1826 98),Z3496,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1839 98),Z3543,(R u65 Z25 65)⟩,⟨(R u79 Z660 79),(R Z2195 u59 59),Z3873,(R u79 Z660 79)⟩,⟨(R (R u23 Z1155 23) u55 55),(R u63 (R u39 Z2396 39) 63),Z4165,(R (R u23 Z1155 23) u55 55)⟩,⟨Z1478,Z2995,Z1478,Z1478⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1937 98),Z3620,(R u65 Z233 65)⟩,⟨(R u80 Z823 80),Z2252,Z3908,(R u80 Z823 80)⟩,⟨Z1273,Z2647,Z1273,Z1273⟩,⟨Z1515,(R (R Z3118 u123 123) u128 128),Z1515,Z1515⟩⟩,⟨⟨(R u65 Z437 65),(R u56 Z2028 56),Z3724,(R u65 Z437 65)⟩,⟨(R u82 Z997 82),(R (R Z2325 u111 111) u125 125),Z3946,(R u82 Z997 82)⟩,⟨(R u82 Z1332 82),(R (R u117 Z2751 117) u125 125),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u63 Z1557 63),(R u63 Z3235 63),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z2115 u97 97),Z3829,(R u79 Z555 79)⟩,⟨(R (R Z1070 u81 81) u87 87),Z2364,Z4069,(R (R Z1070 u81 81) u87 87)⟩,⟨Z1401,Z2946,Z1401,Z1401⟩,⟨(R u98 Z1735 98),Z3327,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1877 u33 33) u53 53),Z3579,(R u65 Z125 65)⟩,⟨(R u80 Z701 80),Z2211,Z3881,(R u80 Z701 80)⟩,⟨(R u56 (R u23 Z1192 23) 56),(R Z2458 u16 16),(R u56 (R u23 Z1192 23) 56),(R u56 (R u23 Z1192 23) 56)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3013 u114 114),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z295 u66 66),(R u98 Z1949 98),Z3641,(R Z295 u66 66)⟩,⟨(R u82 Z907 82),Z2261,Z3917,(R u82 Z907 82)⟩,⟨(R Z1282 u81 81),(R u51 Z2656 51),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z1529,(R Z3123 u128 128),Z1529,Z1529⟩⟩,⟨⟨(R u65 Z449 65),Z2068,Z3739,(R u65 Z449 65)⟩,⟨(R u82 Z1008 82),Z2332,Z3960,(R u82 Z1008 82)⟩,⟨(R Z1363 u59 59),(R (R Z2778 u50 50) u53 53),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u63 (R u23 Z1571 23) 63),(R u63 Z3265 63),(R u63 (R u23 Z1571 23) 63),(R u63 (R u23 Z1571 23) 63)⟩⟩,⟨⟨Z618,(R u98 Z2145 98),Z3833,Z618⟩,⟨(R u18 Z1094 18),Z2370,Z4114,(R u18 Z1094 18)⟩,⟨Z1421,(R (R Z2959 u123 123) u125 125),Z1421,Z1421⟩,⟨Z1746,Z3337,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1900 u97 97) u103 103),Z3596,(R u65 Z129 65)⟩,⟨(R u80 (R u79 Z752 79) 80),(R (R Z2222 u111 111) u123 123),Z3885,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1222,(R u80 Z2474 80),Z1222,Z1222⟩,⟨(R (R Z1499 u95 95) u125 125),Z3071,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z328 79),(R (R u39 Z1983 39) u55 55),Z3684,(R u79 Z328 79)⟩,⟨(R u51 (R u23 Z935 23) 51),Z2276,(R (R Z3925 u12 12) u76 76),(R u51 (R u23 Z935 23) 51)⟩,⟨(R u18 Z1303 18),(R u119 (R u117 Z2727 117) 119),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1535,(R Z3199 u61 61),Z1535,Z1535⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z2093,Z3760,(R (R Z507 u66 66) u76 76)⟩,⟨(R u82 Z1012 82),Z2343,Z4048,(R u82 Z1012 82)⟩,⟨(R Z1388 u95 95),(R (R Z2805 u114 114) u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z1629 u16 16),(R u63 (R u56 Z3269 56) 63),(R Z1629 u16 16),(R Z1629 u16 16)⟩⟩,⟨⟨(R u79 Z645 79),(R u98 Z2157 98),Z3849,(R u79 Z645 79)⟩,⟨(R u82 Z1113 82),Z2376,Z4123,(R u82 Z1113 82)⟩,⟨Z1429,Z2965,Z1429,Z1429⟩,⟨(R (R (R Z1793 u97 97) u103 103) u115 115),Z3489,(R (R (R Z1793 u97 97) u103 103) u115 115),(R (R (R Z1793 u97 97) u103 103) u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u34 Z1917 34),Z3616,(R u1 Z206 1)⟩,⟨(R u80 (R u79 Z807 79) 80),Z2229,Z3901,(R u80 (R u79 Z807 79) 80)⟩,⟨Z1248,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115),Z1248,Z1248⟩,⟨Z1504,(R Z3094 u59 59),Z1504,Z1504⟩⟩,⟨⟨(R u80 Z384 80),(R u56 (R u39 Z2019 39) 56),Z3716,(R u80 Z384 80)⟩,⟨(R (R (R Z966 u81 81) u87 87) u115 115),Z2307,(R (R Z3937 u12 12) u76 76),(R (R (R Z966 u81 81) u87 87) u115 115)⟩,⟨(R u82 Z1323 82),(R u117 Z2736 117),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1542,(R (R Z3224 u125 125) u128 128),Z1542,Z1542⟩⟩,⟨⟨Z532,Z2106,Z3774,Z532⟩,⟨(R (R Z1048 u17 17) u53 53),Z2358,Z4056,(R (R Z1048 u17 17) u53 53)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u56 (R Z2884 u55 55) 56),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u80 Z1649 80),(R u63 (R u56 Z3273 56) 63),(R u80 Z1649 80),(R u80 Z1649 80)⟩⟩,⟨⟨(R u79 Z656 79),Z2170,Z3860,(R u79 Z656 79)⟩,⟨Z1126,Z2380,Z4132,Z1126⟩,⟨(R Z1444 u76 76),Z2977,(R Z1444 u76 76),(R Z1444 u76 76)⟩,⟨(R u98 Z1827 98),Z3517,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1840 98),Z3572,(R u65 Z28 65)⟩,⟨Z663,(R Z2196 u59 59),Z3874,Z663⟩,⟨Z1182,(R u63 (R u39 Z2399 39) 63),Z4167,Z1182⟩,⟨Z1479,Z2997,Z1479,Z1479⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1942 98),Z3632,(R u65 Z237 65)⟩,⟨(R u80 (R Z829 u76 76) 80),Z2254,Z3909,(R u80 (R Z829 u76 76) 80)⟩,⟨Z1274,(R u56 (R u51 Z2652 51) 56),Z1274,Z1274⟩,⟨Z1516,(R (R Z3119 u123 123) u128 128),Z1516,Z1516⟩⟩,⟨⟨(R u65 Z443 65),(R u56 Z2031 56),Z3733,(R u65 Z443 65)⟩,⟨(R u82 Z998 82),(R (R Z2326 u111 111) u125 125),Z3951,(R u82 Z998 82)⟩,⟨Z1337,Z2753,Z1337,Z1337⟩,⟨(R u63 Z1560 63),(R u63 Z3236 63),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R u79 Z556 79),Z2117,Z3830,(R u79 Z556 79)⟩,⟨Z1076,Z2365,Z4070,Z1076⟩,⟨Z1407,Z2947,Z1407,Z1407⟩,⟨(R u98 Z1736 98),Z3328,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u117 Z1886 117),Z3582,(R u65 Z126 65)⟩,⟨Z707,(R (R Z2217 u111 111) u123 123),Z3882,Z707⟩,⟨(R u56 Z1197 56),(R Z2459 u16 16),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3015 u114 114),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z300,(R u39 Z1962 39),Z3661,Z300⟩,⟨(R u82 Z910 82),Z2266,(R (R Z3918 u12 12) u76 76),(R u82 Z910 82)⟩,⟨(R Z1285 u81 81),(R u56 Z2665 56),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z1530,Z3177,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z450 65),Z2076,Z3756,(R u65 Z450 65)⟩,⟨(R u82 Z1009 82),Z2333,Z4035,(R u82 Z1009 82)⟩,⟨(R Z1366 u59 59),(R u117 Z2787 117),(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨Z1606,(R u63 (R u56 Z3266 56) 63),Z1606,Z1606⟩⟩,⟨⟨Z628,(R u98 Z2148 98),Z3835,Z628⟩,⟨(R u82 Z1103 82),Z2371,Z4115,(R u82 Z1103 82)⟩,⟨Z1424,(R (R Z2960 u123 123) u125 125),Z1424,Z1424⟩,⟨(R u51 (R u39 Z1752 39) 51),Z3339,(R u51 (R u39 Z1752 39) 51),(R u51 (R u39 Z1752 39) 51)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1905,Z3613,(R u65 Z130 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2223,Z3886,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z2482 u111 111) u128 128),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z1500,Z3091,Z1500,Z1500⟩⟩,⟨⟨(R u79 Z331 79),(R u56 (R u39 Z2014 39) 56),Z3686,(R u79 Z331 79)⟩,⟨(R u51 Z937 51),(R Z2297 u61 61),(R (R Z3929 u12 12) u76 76),(R u51 Z937 51)⟩,⟨(R u18 Z1306 18),(R u119 (R u117 Z2729 117) 119),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z1536,(R Z3200 u61 61),Z1536,Z1536⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z2097,Z3762,(R (R Z511 u66 66) u76 76)⟩,⟨Z1021,Z2345,Z4049,Z1021⟩,⟨(R (R Z1389 u95 95) u123 123),(R u56 (R Z2880 u55 55) 56),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R Z1630 u16 16),(R u63 Z3270 63),(R Z1630 u16 16),(R Z1630 u16 16)⟩⟩,⟨⟨(R u79 Z647 79),(R u98 Z2158 98),Z3854,(R u79 Z647 79)⟩,⟨(R u82 Z1115 82),Z2377,Z4124,(R u82 Z1115 82)⟩,⟨Z1433,Z2966,Z1433,Z1433⟩,⟨(R (R (R Z1795 u97 97) u103 103) u115 115),Z3491,(R (R (R Z1795 u97 97) u103 103) u115 115),(R (R (R Z1795 u97 97) u103 103) u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u34 Z1922 34),Z3617,(R u1 Z207 1)⟩,⟨(R u80 (R u79 Z811 79) 80),Z2235,Z3902,(R u80 (R u79 Z811 79) 80)⟩,⟨Z1262,(R (R (R u51 Z2616 51) u55 55) u59 59),Z1262,Z1262⟩,⟨Z1507,(R Z3096 u59 59),Z1507,Z1507⟩⟩,⟨⟨(R u80 Z387 80),(R u39 Z2020 39),Z3719,(R u80 Z387 80)⟩,⟨(R (R (R Z969 u81 81) u87 87) u115 115),Z2309,(R (R Z3938 u12 12) u76 76),(R (R (R Z969 u81 81) u87 87) u115 115)⟩,⟨(R u82 Z1325 82),(R u119 (R u117 Z2738 117) 119),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1549,(R (R Z3225 u125 125) u128 128),Z1549,Z1549⟩⟩,⟨⟨(R u79 Z550 79),(R Z2111 u97 97),Z3787,(R u79 Z550 79)⟩,⟨Z1057,Z2359,Z4063,Z1057⟩,⟨Z1394,Z2912,Z1394,Z1394⟩,⟨(R (R Z1654 u95 95) u128 128),(R u63 Z3274 63),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z657 79),Z2179,Z3861,(R u79 Z657 79)⟩,⟨(R (R u23 Z1151 23) u55 55),(R u63 Z2385 63),Z4138,(R (R u23 Z1151 23) u55 55)⟩,⟨(R Z1446 u76 76),Z2978,(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨(R u98 Z1828 98),Z3536,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
