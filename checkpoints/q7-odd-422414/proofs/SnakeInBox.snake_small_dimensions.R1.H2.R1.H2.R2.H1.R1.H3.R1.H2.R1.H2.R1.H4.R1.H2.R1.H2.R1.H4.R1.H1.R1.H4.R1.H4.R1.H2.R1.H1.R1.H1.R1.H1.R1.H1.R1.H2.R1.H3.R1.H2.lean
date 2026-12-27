import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2398281 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133056611369066) (lf 90119) (lf 90119)) (lf 12684992653) (lf 1135030266232520860) (lf 3211601)) (node (lf 9961593089371192508422) (lf 33539064422427) (lf 1630361895557480490) (lf 3424633)) (node (lf 84122774184073) (lf 12175328519691862294538) (lf 112434528969722038816768052) (lf 10469810204)) (node (lf 319523) (lf 133055538421906) (lf 3277079) (lf 15033172026))) (node (node (lf 9597689991) (lf 7583703087) (lf 1859683) (lf 3244381)) (node (lf 6493974569610265067656) (lf 4094009373) (lf 139104396091627) (lf 3473791)) (node (lf 10537361547) (lf 1810573) (lf 16712114361) (lf 14362632278)) (node (lf 98967590600866) (lf 118211594469526) (lf 3457321) (lf 16643981379))) (node (node (lf 1138699) (lf 63225610002451) (lf 1612345848116297766) (lf 3539303)) (node (lf 14161207443) (lf 614467) (lf 13577380161132188991536) (lf 128652524994576)) (node (lf 8117414157133615939732) (lf 113813011087502) (lf 1139544861982818492) (lf 16912769148)) (node (lf 11342766217) (lf 50033349713947) (lf 3359035) (lf 128657222615126))) (node (node (lf 13624500363) (lf 16443187381) (lf 108807456308923179341512744) (lf 3457393)) (node (lf 47832447000599) (lf 127008023109831) (lf 1666395641519685682) (lf 10201374744)) (node (lf 2214830097) (lf 63228026200147) (lf 3227907) (lf 548918)) (node (lf 90068884532266470469812234) (lf 68725718605853) (lf 3195205) (lf 131956428636256)))) (node (node (node (node (lf 1335431) (lf 136355548954736) (lf 1335431) (lf 1335431)) (lf 26941189349415) (lf 6376087639) (lf 3342675)) (node (lf 113809185431687) (lf 1414163272302936090) (lf 129758144512170) (lf 3187075)) (node (lf 6789122479188201341064) (lf 15772377291) (lf 136905641320629) (lf 133051376877596)) (node (lf 1368227) (lf 7852433429) (lf 3244315) (lf 16107044922))) (node (node (lf 11208351879) (lf 7583703057) (lf 106994141370980030466244642) (lf 3408225)) (node (lf 792721505079361672) (lf 139100905971869) (lf 139104127639725) (lf 85771570872336)) (node (lf 14698111123) (lf 44535523139655) (lf 68727329366109) (lf 15033720928)) (node (lf 56628540153895) (lf 16711950489) (lf 3359023) (lf 123159127523406))) (node (node (lf 2885902347) (lf 98968060313746) (lf 127558852821190) (lf 3359083)) (node (lf 7748434236364146507923) (lf 1459221260487163970) (lf 16175169768) (lf 138548129792016)) (node (lf 10805797007) (lf 53331750412361) (lf 8658067569) (lf 13825065006)) (node (lf 15637815465) (lf 12765570287405265141786) (lf 3506491) (lf 138552827412566))) (node (node (lf 86321394720907) (lf 170427993702438) (lf 132506789404841) (lf 3391859)) (node (lf 10256777027746147745798) (lf 117661570228358) (lf 134156727894194) (lf 133051108442136)) (node (lf 6509830161) (lf 63227757748243) (lf 3326211) (lf 15033172022)) (node (lf 4094009387) (lf 68725718556701) (lf 3342661) (lf 15435874405)))) (node (node (node (node (lf 89070240874630) (lf 138555109113976) (lf 89070240874630) (lf 89070240874630)) (lf 1360113478899417102) (lf 53332689952801) (lf 3473751)) (node (lf 927820697673220230) (lf 4094124077) (lf 1941613) (lf 3416479)) (node (lf 32437539397643) (lf 120410416439435) (lf 138554908754100) (lf 1335342)) (node (lf 434217) (lf 1540282755446358086) (lf 3244321) (lf 13825065027))) (node (node (lf 13356032135) (lf 131953275011240) (lf 133056612294818) (lf 3162467)) (node (lf 5570224147) (lf 4094042145) (lf 16175177901) (lf 9664151568)) (node (lf 51129237020685) (lf 52232104534031) (lf 14020102025498824769596) (lf 15704809578)) (node (lf 88859811084653856798556166) (lf 16644833432) (lf 3506479) (lf 131955220676686))) (node (node (lf 10403029131) (lf 4094074931) (lf 1908841) (lf 3506539)) (node (lf 86321931657363) (lf 56630687899719) (lf 132506990739632) (lf 10200924184)) (node (lf 1269911) (lf 62127843434513) (lf 8658034785) (lf 827438)) (node (lf 32438747504683) (lf 120960977617098) (lf 3375425) (lf 128657491050586))) (node (node (lf 11611119757) (lf 136901614280857) (lf 136355080093864) (lf 3539315)) (node (lf 14429659287) (lf 7047028807) (lf 68727597867123) (lf 10940022812)) (node (lf 15100813469) (lf 102158438020455122562727954) (lf 3514795) (lf 16107044918)) (node (lf 7315365933) (lf 123709890977949) (lf 3244363) (lf 16643981413)))) (node (node (node (lf 4764852231) (lf 3288719405) (lf 106390194929471084095471648) (lf 3391835)) (node (lf 97316511015053) (lf 68723570860077) (lf 68727060930605) (lf 3359103)) (node (lf 50031738707979) (lf 1810635) (lf 1693423836756607080) (lf 1335354)) (node (lf 1482915) (lf 12617996332616565440534) (lf 3260709) (lf 15435874371))) (node (node (lf 84122371432583) (lf 63225878454323) (lf 958565) (lf 3408231)) (node (lf 12013707411) (lf 1441222253529661472) (lf 62129722695729) (lf 119856431841296)) (node (lf 86322065875085) (lf 12322848423588720590862) (lf 139104597409980) (lf 16241680498)) (node (lf 7046766631) (lf 51133398278171) (lf 3408183) (lf 119861129461846))) (node (node (lf 11476787339) (lf 12685058227) (lf 66527500754985) (lf 3309933)) (node (lf 1237015) (lf 56630687883271) (lf 64329148424243) (lf 113259898847256)) (node (lf 1318945) (lf 12396716473473078771784) (lf 1056865) (lf 16241279022)) (node (lf 58827831894059) (lf 1810525) (lf 3506497) (lf 138553095848026))) (node (node (lf 25839664226311) (lf 136351858458776) (lf 58830516477995) (lf 3342709)) (node (lf 963853893275631750) (lf 50033081278475) (lf 68727329415221) (lf 113260167282716)) (node (lf 88521223381137) (lf 133605361344659) (lf 3211535) (lf 548922)) (node (lf 15906218155) (lf 16980386013) (lf 3359055) (lf 133056342933606))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136355146301546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906349229) (lf 6510338139) (lf 3162451)) (node (lf 9731956875) (lf 32439015923739) (lf 130307900334283) (lf 3449251)) (node (lf 10268893321) (lf 14698537163) (lf 112434676543674628493180980) (lf 126454307012636)) (node (lf 352291) (lf 6241820755) (lf 3293463) (lf 827450))) (node (node (lf 11208302727) (lf 62125695688721) (lf 63229100089443) (lf 3342685)) (node (lf 720655664502898824) (lf 8389107757) (lf 16175177963) (lf 3506559)) (node (lf 14698127515) (lf 1941645) (lf 16712016057) (lf 14630469667)) (node (lf 1368103) (lf 16711950551) (lf 3244331) (lf 16912449603))) (node (node (lf 1812062219) (lf 63225878437907) (lf 1612345848116068390) (lf 3211625)) (node (lf 12013756563) (lf 680003) (lf 13577380161132188794928) (lf 131951059927056)) (node (lf 8117414157133615939724) (lf 13893189774) (lf 1056863) (lf 442414)) (node (lf 15637749927) (lf 12765570287955625001034) (lf 3391803) (lf 131955757547606))) (node (node (lf 7453250302387237781643) (lf 12685058197) (lf 108807751456828358694338600) (lf 3482023)) (node (lf 47832446984211) (lf 118211393151111) (lf 1666395090623021106) (lf 126454038577176)) (node (lf 6509830173) (lf 63227623530515) (lf 3260675) (lf 13825065014)) (node (lf 94569476931722) (lf 68725987057749) (lf 3227973) (lf 133055940280416)))) (node (node (node (node (lf 1204363) (lf 138554572243056) (lf 1204363) (lf 1204363)) (lf 26941189349391) (lf 6376087631) (lf 3359063)) (node (lf 13892722831) (lf 1414162721943142426) (lf 1062978719843958954) (lf 3219847)) (node (lf 1269787) (lf 14698504331) (lf 139104664576181) (lf 136349911810076)) (node (lf 1400995) (lf 1761367) (lf 3277083) (lf 16241279034))) (node (node (lf 13355835527) (lf 132503030833297) (lf 133606435250403) (lf 3490145)) (node (lf 1204243) (lf 139100905906333) (lf 15906726061) (lf 10939924496)) (node (lf 14698111115) (lf 44535523139599) (lf 68727329235005) (lf 15435874339)) (node (lf 30239724199943) (lf 16644833494) (lf 3408175) (lf 13825253454))) (node (node (lf 5033385995) (lf 133052988022946) (lf 127558852821158) (lf 3391851)) (node (lf 15944596496403) (lf 1630279) (lf 132506990739632) (lf 85772107743256)) (node (lf 1319067) (lf 62127843434569) (lf 8658067553) (lf 14362001454)) (node (lf 15637881001) (lf 121510733439179) (lf 3522875) (lf 123159932829786))) (node (node (lf 9731940491) (lf 170427993702422) (lf 136904835915945) (lf 3424627)) (node (lf 10268893331) (lf 126457663250566) (lf 134156727763122) (lf 136349643374616)) (node (lf 10625756950164750401552) (lf 63228026183699) (lf 3350935) (lf 827446)) (node (lf 7315234859) (lf 12839492372788973043740) (lf 3162439) (lf 15704342629)))) (node (node (node (lf 1105927) (lf 1360113478899384334) (lf 53332555735073) (lf 3490135)) (node (lf 26940249612303) (lf 4094124061) (lf 68727060930667) (lf 3441021)) (node (lf 50029725442059) (lf 129206509461643) (lf 138555110105268) (lf 442403)) (node (lf 10773348927599370633250) (lf 1540282755446358038) (lf 3178789) (lf 14362001475))) (node (node (lf 13745036271623) (lf 1466419) (lf 827491) (lf 3309923)) (node (lf 5570256915) (lf 175925887369248) (lf 16980484269) (lf 9664225296)) (node (lf 85837127663781805736280084) (lf 52232104501263) (lf 14020102025498287898684) (lf 16107044899)) (node (lf 127004935774343) (lf 1794139) (lf 3522863) (lf 133054732320846))) (node (node (lf 11476770955) (lf 7852171315) (lf 66528037642343) (lf 3539307)) (node (lf 99516339626131) (lf 56630687948871) (lf 1990771) (lf 10200989720)) (node (lf 1269903) (lf 62128917192777) (lf 1056889) (lf 15435874350)) (node (lf 58827026571307) (lf 120960977617050) (lf 3408193) (lf 131956025983066))) (node (node (lf 774704907479523466) (lf 136901614182553) (lf 136355549880488) (lf 3178869)) (node (lf 118207768879239) (lf 7047094345) (lf 66528306159701) (lf 10469359644)) (node (lf 10805780625) (lf 133605361377491) (lf 3547567) (lf 16241279030)) (node (lf 90673421238059478307651596) (lf 16980353243) (lf 3260747) (lf 16912449637)))) (node (node (node (lf 2617434119) (lf 3288719401) (lf 12987084341976450596896) (lf 3440987)) (node (lf 97316511015049) (lf 68723570860061) (lf 13429734148749317144620) (lf 3383707)) (node (lf 10404224881745549475850) (lf 1941707) (lf 206716776947828) (lf 13825064995)) (node (lf 1417385) (lf 14430134471) (lf 3309861) (lf 15704342595))) (node (node (lf 92918464454791) (lf 63225475784723) (lf 1892455) (lf 3424615)) (node (lf 14161191059) (lf 175930450772000) (lf 62129722499121) (lf 123154966773776)) (node (lf 103914386186381) (lf 12322848423038629232654) (lf 139104597278908) (lf 16643981347)) (node (lf 7046832169) (lf 51133398212635) (lf 3424567) (lf 123159664394326))) (node (node (lf 13624270987) (lf 12148170901) (lf 57731273269289) (lf 3342701)) (node (lf 30238247673875) (lf 98530627489893313900199942) (lf 63228563054643) (lf 117657945423896)) (node (lf 18143888220177) (lf 1728595) (lf 3162371) (lf 16643981358)) (node (lf 58827026554891) (lf 53332555817045) (lf 3522881) (lf 15033213024))) (node (node (lf 43433863553039) (lf 136351858360472) (lf 1630362445917470794) (lf 3252619)) (node (lf 1253401) (lf 58829174300683) (lf 64329148440629) (lf 117658213859356)) (node (lf 123705863938201) (lf 133055538446547) (lf 3457297) (lf 13825065018)) (node (lf 12685025453) (lf 15101304989) (lf 3440975) (lf 136354877866086))))) (node (node (node (node (node (lf 1138823) (lf 138554169589866) (lf 1138823) (lf 1138823)) (lf 15906218125) (lf 6510338135) (lf 3277139)) (node (lf 113809185431691) (lf 1414163272303001642) (lf 129207851638955) (lf 3506553)) (node (lf 10268876937) (lf 15772278987) (lf 112434676557187076642734132) (lf 128653330300956)) (node (lf 417827) (lf 7852433491) (lf 3424537) (lf 15435874362))) (node (node (lf 13355786375) (lf 7583703085) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 792721505079378060) (lf 8389107741) (lf 132507057873069) (lf 3539327)) (node (lf 120407060603027) (lf 129757137682572) (lf 136905574121656) (lf 14631067738)) (node (lf 30239724216359) (lf 15101255833) (lf 3309867) (lf 117661569302606))) (node (node (lf 2885804043) (lf 92487031319405306755432466) (lf 1612345298024710182) (lf 3309929)) (node (lf 14161240211) (lf 811075) (lf 13577380161131920359472) (lf 133050571571216)) (node (lf 8117414157133615890572) (lf 13893157006) (lf 25636634718) (lf 475182)) (node (lf 12416589993) (lf 12765570287955625000986) (lf 3440955) (lf 133055269191766))) (node (node (lf 15944059559947) (lf 16443220149) (lf 108807751488355205353373736) (lf 3506545)) (node (lf 47832446984199) (lf 127007486173319) (lf 134706483716307) (lf 128653061865496)) (node (lf 2214797329) (lf 63228026216531) (lf 3285391) (lf 14362001462)) (node (lf 1417261) (lf 53332555767837) (lf 3260741) (lf 136354475212896)))) (node (node (node (node (lf 1335435) (lf 136355683172466) (lf 1335435) (lf 1335435)) (lf 25841409253391) (lf 6376054863) (lf 3408215)) (node (lf 13892706443) (lf 1548349) (lf 129758144315562) (lf 3375485)) (node (lf 32437539397651) (lf 15772246155) (lf 139104933028021) (lf 138548935098396)) (node (lf 1466531) (lf 52232641470487) (lf 3391773) (lf 16643981370))) (node (node (lf 11208417415) (lf 132503030800529) (lf 128658297348258) (lf 3514795)) (node (lf 1812127763) (lf 103915929829532) (lf 16980517101) (lf 9664053264)) (node (lf 981870491076804746) (lf 52232238784527) (lf 14020102025498824900700) (lf 15436374118)) (node (lf 56628540203047) (lf 15034138776) (lf 3440943) (lf 126457662455886))) (node (node (lf 5033517067) (lf 133052920774802) (lf 127558852591782) (lf 3441003)) (node (lf 29139004497941) (lf 47834058006599) (lf 16175169712) (lf 10200834072)) (node (lf 1319063) (lf 62128917192783) (lf 1056893) (lf 14630469678)) (node (lf 15637749897) (lf 121510733439131) (lf 3277117) (lf 14630559834))) (node (node (lf 95118293082253) (lf 170427993604118) (lf 136905372803241) (lf 3473779)) (node (lf 118207768879251) (lf 126458200121478) (lf 133605831098546) (lf 138548666662936)) (node (lf 10805813401) (lf 102157552558725185994768402) (lf 3449251) (lf 15435874358)) (node (lf 4094042157) (lf 15101305051) (lf 3211591) (lf 16107044965)))) (node (node (node (lf 1543626759) (lf 1360112928808026126) (lf 12987084341976450695248) (lf 3539287)) (node (lf 82209907429036952849072140) (lf 8389107771) (lf 62129722712109) (lf 3506557)) (node (lf 50031738724379) (lf 129207314768011) (lf 2039929) (lf 1335350)) (node (lf 1384611) (lf 1540278906820018198) (lf 3195173) (lf 14630469699))) (node (node (lf 22541666230281) (lf 32439284441139) (lf 860261) (lf 3342691)) (node (lf 5570453523) (lf 175930450870320) (lf 1974385) (lf 113259361976336)) (node (lf 85837127663781805736280076) (lf 12322848423588720623686) (lf 139104664395965) (lf 16107462768)) (node (lf 92370185240710) (lf 52233044189259) (lf 3277107) (lf 136353267253326))) (node (node (lf 13624254603) (lf 7852236853) (lf 62129454243881) (lf 3178861)) (node (lf 99516339658901) (lf 47834057990151) (lf 64329148555347) (lf 10201022488)) (node (lf 1237135) (lf 53331750363153) (lf 8657969249) (lf 15704342574)) (node (lf 58827831877675) (lf 120960977551514) (lf 3440961) (lf 133055537627226))) (node (node (lf 1171471) (lf 101716906541208) (lf 1925227) (lf 3277173)) (node (lf 14429642899) (lf 1663051) (lf 66528306159669) (lf 10469425180)) (node (lf 15100813465) (lf 120410953375891) (lf 3383707) (lf 16643981366)) (node (lf 11879686315) (lf 14832853149) (lf 3293515) (lf 128658296356966)))) (node (node (node (lf 4764917767) (lf 62125695688745) (lf 15101304993) (lf 3473755)) (node (lf 97317584773263) (lf 4094074909) (lf 13429788191944845590572) (lf 3408255)) (node (lf 10404368996933625331722) (lf 1663117) (lf 206716776947816) (lf 13825761358)) (node (lf 1482921) (lf 14430134423) (lf 3326245) (lf 16107044931))) (node (node (lf 92919001391241) (lf 32439284424723) (lf 57731273252903) (lf 3457383)) (node (lf 10403111059) (lf 1441222253529661472) (lf 62129454063665) (lf 9664503824)) (node (lf 6936696433977169445004) (lf 113813078204559) (lf 139104060407996) (lf 16644333688)) (node (lf 10920940892388331929608) (lf 52232909905947) (lf 3473719) (lf 14362124374))) (node (node (lf 11476885643) (lf 16443154611) (lf 66528037642313) (lf 3285391)) (node (lf 47830433718291) (lf 98531217785703672605851654) (lf 1666395641519816786) (lf 119856968712216)) (node (lf 2214830105) (lf 50033618231379) (lf 3187075) (lf 16912449582)) (node (lf 58827831861259) (lf 68725987057755) (lf 3547567) (lf 126458870415456))) (node (node (lf 43433863536651) (lf 33539064487979) (lf 1630362445917470762) (lf 3375481)) (node (lf 1261025489527685140) (lf 58829979607051) (lf 68727597867093) (lf 119857237147676)) (node (lf 123705863938193) (lf 119861130453138) (lf 3162391) (lf 14362001466)) (node (lf 11879686285) (lf 139103322218653) (lf 3457359) (lf 138553901154406))))) (node (node (node (node (node (lf 1204359) (lf 133057014022256) (lf 1204359) (lf 1204359)) (lf 8707709976289488486540) (lf 6510338127) (lf 3293523)) (node (lf 9731956871) (lf 1414163272303001626) (lf 129758144512202) (lf 3539321)) (node (lf 12416393365) (lf 13893197963) (lf 139104933028083) (lf 131951865233436)) (node (lf 811043) (lf 7852499029) (lf 3162395) (lf 15704342586))) (node (node (lf 10134610055) (lf 7583703081) (lf 106994141352965631956762658) (lf 3375457)) (node (lf 792721505079378056) (lf 95509714816837451367415836) (lf 16980484331) (lf 83572547584016)) (node (lf 120407060603019) (lf 1695823) (lf 2072701) (lf 15033172003)) (node (lf 56628003282983) (lf 16711868569) (lf 3391789) (lf 119860592590926))) (node (node (lf 5033287691) (lf 133602810945683) (lf 128108608643271) (lf 3342697)) (node (lf 14161436819) (lf 696393) (lf 132507057856689) (lf 136349106503696)) (node (lf 10805797015) (lf 113813011087502) (lf 8658067577) (lf 548910)) (node (lf 11879653513) (lf 12765570287955624935450) (lf 3473723) (lf 136353804124246))) (node (node (lf 24740957921293) (lf 30239992635415) (lf 136905372803303) (lf 3359091)) (node (lf 10256632912558071889926) (lf 127008023044231) (lf 134156727894226) (lf 131951596797976)) (node (lf 6509830169) (lf 50033618214931) (lf 3293443) (lf 14630469686)) (node (lf 3288703019) (lf 68725987057693) (lf 3293509) (lf 138553498501216)))) (node (node (node (node (lf 1335443) (lf 138554706460786) (lf 1335443) (lf 1335443)) (lf 1360113478899417126) (lf 1843297) (lf 3424599)) (node (lf 13892706439) (lf 4094124085) (lf 129207784521898) (lf 3391869)) (node (lf 50029725442067) (lf 129207314800843) (lf 136355885498548) (lf 376867)) (node (lf 1859747) (lf 47834326425623) (lf 3178785) (lf 16912449594))) (node (node (lf 13355901063) (lf 97318323159184) (lf 133056343859362) (lf 3539297)) (node (lf 3422740499) (lf 138551150149804) (lf 139104396091565) (lf 9664118800)) (node (lf 1286173) (lf 43435743043599) (lf 14020102025498824900668) (lf 15704342563)) (node (lf 56628003266567) (lf 16644751512) (lf 3457327) (lf 128656685744206))) (node (node (lf 9597722763) (lf 1482805) (lf 127008761233574) (lf 3457387)) (node (lf 46731190542357) (lf 56630151028807) (lf 16175136944) (lf 10939990040)) (node (lf 1319055) (lf 53331750412305) (lf 8658034801) (lf 15033172014)) (node (lf 1400875) (lf 120410684874907) (lf 3350935) (lf 126458467762266))) (node (node (lf 10537279629) (lf 1396146124410372118) (lf 131957033582760) (lf 3506547)) (node (lf 10268893319) (lf 5436416071) (lf 2007157) (lf 10469269532)) (node (lf 10805813393) (lf 102158438002440724053245970) (lf 3482023) (lf 15704342582)) (node (lf 7315267629) (lf 139103322218715) (lf 3342663) (lf 16241279077)))) (node (node (node (lf 2617368583) (lf 1450033) (lf 12987084341976450695200) (lf 3359067)) (node (lf 79724190736521) (lf 68723570860085) (lf 68726792478765) (lf 3539325)) (node (lf 50031738707987) (lf 1053962173398212746) (lf 1693423836756607080) (lf 475171)) (node (lf 1417379) (lf 1540282755446259734) (lf 3227941) (lf 15033172035))) (node (node (lf 40133852274697) (lf 63225610018867) (lf 893029) (lf 3359079)) (node (lf 10403094675) (lf 175930450870304) (lf 62129722695761) (lf 117657408552976)) (node (lf 103914654638235) (lf 12322848423588720623630) (lf 139104597410012) (lf 16241279011)) (node (lf 1384489) (lf 51133398278219) (lf 3359031) (lf 138552290541646))) (node (node (lf 10403045515) (lf 12416622771) (lf 66527500755017) (lf 3244397)) (node (lf 98966248267922) (lf 56630151012359) (lf 64329148555315) (lf 10201096216)) (node (lf 87971266216078) (lf 62128917192721) (lf 1056881) (lf 16107044910)) (node (lf 32438747488267) (lf 120410617757850) (lf 3473729) (lf 136354072559706))) (node (node (lf 25839664226315) (lf 136351858458792) (lf 59930564976683) (lf 3309941)) (node (lf 14429642887) (lf 58829979639883) (lf 68727329415253) (lf 10469457948)) (node (lf 15100813457) (lf 133605092909203) (lf 3162383) (lf 16912449590)) (node (lf 12684992683) (lf 139103053766813) (lf 3342667) (lf 131956831289446)))) (node (node (node (lf 4765048839) (lf 3288719377) (lf 15101296800) (lf 3490139)) (node (lf 97317584773261) (lf 8389107765) (lf 13429788193594314358828) (lf 3441023)) (node (lf 10537361555) (lf 1941725) (lf 16712114409) (lf 14362001443)) (node (lf 1482925) (lf 118211661586583) (lf 3162407) (lf 16241279043))) (node (node (lf 92369178402950) (lf 63225878470707) (lf 1612345848116297798) (lf 3506535)) (node (lf 12013723795) (lf 581699) (lf 13577380161132188991568) (lf 126453501706256)) (node (lf 8117288054694580748428) (lf 13893189830) (lf 1139544861982818492) (lf 16912449571)) (node (lf 11879653543) (lf 52232909840411) (lf 3522871) (lf 126458199326806))) (node (node (lf 13624369291) (lf 12685090997) (lf 66528037642281) (lf 3375473)) (node (lf 30238247673863) (lf 98531217821732469624815622) (lf 1666395641519816754) (lf 123155503644696)) (node (lf 53328528777241) (lf 63227757764691) (lf 3195139) (lf 475190)) (node (lf 90067113590792198824411146) (lf 53332555816989) (lf 3178821) (lf 128657893703776))) (node (node (lf 43433863536647) (lf 33539064487963) (lf 1630362445917274154) (lf 3408249)) (node (lf 1261025489527685128) (lf 12175256455500754599946) (lf 68727597867061) (lf 123155772080156)) (node (lf 123705863905425) (lf 133055269986450) (lf 3211543) (lf 14630469690)) (node (lf 15906250925) (lf 16980353181) (lf 3490127) (lf 131957099724906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204e11482210d59 0x20561a684070669 0x205e15f82c5087d 0x20660c081870881) (w 0x16b240dc69b0c6d 0x114c3f2481d8d06 0x1a6c2e8481f8fba 0x176e2b985da9043)) (q (w 0x1a0c34048238576 0x1464413c5d5104b 0xaea415c2bb1053 0x10ac224482d8452) (w 0x20c634d85a8905f 0x1512419c4530a2d 0x19f241ac5750d32 0x1a0428d48378d36))) (q (q (w 0x1a6c34c46818ada 0x20ee2a286271073 0x206c33e483d8836 0x210634d85c0907f) (w 0x1114421c56f0c79 0x20e641c867c908b 0x20842d448478a8a 0x16da424c2bb0b53)) (q (w 0xc3c1e84837906e 0x21360e184729097 0x195a427c69b0cbd 0xb2424e85e30cf6) (w 0x21460d6820e893b 0x1c1a429c2210575 0x151242ac7d307be 0x212410748578d46)))) (q (q (q (w 0x216614987069093 0x216e20184050f71 0x216c3dd84090f95 0x21760ec821090b7) (w 0x16a442fc2950569 0x14ba430c221041e 0x218e2a384ff052e 0x87610e845f0981)) (q (w 0x922427c84f0c6d 0x7e429c486584ae 0x21042e8486783ee 0x21ae25084c890d3) (w 0x18a2436c50709d5 0x42437c68f0d22 0x15d434648718e42 0x21d6316862a90e7))) (q (q (w 0x21e620c88778bb2 0x17fa2fec6630bf9 0x21ee2d885ff8c5a 0x174a2b6c56d0b75) (w 0x185a43ec68f0d22 0x2206313887f8d36 0x170a2b8c5710b91 0x15c430f48838d22)) (q (w 0x22162ac87808ae3 0x1f2a443c54d0fcd 0x1c9400848898ab2 0x222e3a080108e4b) (w 0x42394c7290021 0x47c09087198e32 0xb242b585e8911b 0xb8419f488f8b3a))))) (q (q (q (q (w 0x224e34f85449123 0xf5244ac3f9083d 0x22661f988978606 0x226e205840d0f71) (w 0x2276392808d0f4d 0x84c44fc56f0b5d 0x2343d448a18bae 0x23400848a38e52)) (q (w 0x101439087a5114b 0x10343dd48a79146 0x229e45388a9880e 0x1d2a455c8310d19) (w 0x42456c74f080a 0x16da457c1290256 0x209c28d45b78d36 0x22ce2db85d09163))) (q (q (w 0x8cc14348b584da 0x22e61f7841e916f 0x182a45dc6830c1d 0x1c5400848bd8d36) (w 0x22fe33186a08e2b 0x84c2d7c5450b5e 0x16ce2b985b29183 0x1a3a461c6150426)) (q (w 0x15942da48c58d22 0x682122c599048a 0x177c16445658e42 0x1c863a081a08b6b) (w 0x15ae0c9856b0b39 0xae22cec31107a9 0x10143be474190ee 0x220c2dc48c78f02)))) (q (q (q (w 0x232e28384e89193 0x1222466c05d0021 0x1a6c2fc48cf8856 0x1a4430c45f98c4e) (w 0xf14306c60d0c33 0x1ff4233880a91a3 0x1f0c23387be91a7 0x153c2aa87e491ab)) (q (w 0x236625684cc91af 0x236e2ac85530fc9 0x16ea46ec8430c21 0xc6419f45bb903a) (w 0x1a0c2fd481d883e 0xa54149870c91bf 0xae4410869891c3 0x238e15288218a8a))) (q (q (w 0x23963c282930e05 0x239e38482930f15 0x23a637982a50eb9 0x42475c7110021) (w 0x12c4264471d8e3a 0x6fc0e184ce91db 0x23c631686a291df 0x235c3f085511011)) (q (w 0x23ce2b7866091af 0x1bfc3f383e10f95 0x7dc101848c91eb 0x192634d864891ef) (w 0xa2247cc2e50689 0x9e247dc29b03b2 0xaea13cc27b033a 0x228415d427b843e)))))) (q (q (q (q (q (w 0xf5a47ec543043e 0x1a0c33548ff86b6 0x240e34d86669203 0x9da482c2e30689) (w 0x8ba483c19b033e 0x23f435c4909838a 0x1e9c3a6808b035a 0x242e03a84070806)) (q (w 0x2436298887d056d 0x23f2487c3e7054a 0x58c4874911835a 0x21cc333490f8a86) (w 0x19f428e48738a62 0x3dc07a80109227 0x14b4462867e922b 0x21a4143467f8a32))) (q (q (w 0x5a447e4869856e 0x8542dd8268922f 0x1f2a48cc23f03b2 0x156a48dc7a90816) (w 0xc2c9891d8d12 0x74c0ed891f8326 0x248e279851a9243 0x24963bd808b0d61)) (q (w 0x146a334c6910cd1 0x150c33385750cfa 0x9ac41b851a8ccf 0x150c33384e1071a) (w 0x8442d482b8871b 0x150c10f82950ccf 0x15742ad8002906f 0x157634086928ab7)))) (q (q (q (w 0x14ba340c02f0689 0x4a4394469389de 0x24a634885aa924f 0x7643ad45c38b86) (w 0x243c37c492b8f1a 0x1eca487c4f1080e 0x1d8a496c7e3080e 0x1ed2497c769080e)) (q (w 0x1f9a498c7e5080e 0x1e9a499c7b7080e 0x246e48d8403080e 0x172a49ac05903c5) (w 0x124429945738ae6 0x24e62108486926f 0x10ba49dc1ad0889 0x2104346442f831e))) (q (q (w 0x24fe2b785bc927b 0x250602e805f091d 0xe324a1c30f068d 0x10143d2438d89e2) (w 0x114c28e49458f52 0x25262508488928f 0x14da2b7c56f0bad 0xa4c434494b89de)) (q (w 0x15bc33048698a86 0x2536146853a8adf 0x2324134494f89de 0x254e250853692a3) (w 0x138a4aac23f10d1 0xfcc1e84957847e 0x22a6454894492b3 0x251615b88b304d5))))) (q (q (q (q (w 0x252e26e84911295 0xa124adc4ef0a75 0x198c32748c99192 0x14f4132853692bb) (w 0x24fe49f863c92bf 0xa1a4b0c44504d2 0x76423f4963847e 0x259e348864a92cb)) (q (w 0x1c724b4c4810b72 0x14f24b5c729080e 0x25be146896d8922 0x11ec33586830c99) (w 0x15cc142466b89ba 0x192e494864a92e3 0x23c45184031139 0x9a244ec91b064e))) (q (q (w 0x100c3c04929835a 0x124426449738efe 0x1f7420187ce92eb 0x1f7c20187d092ef) (w 0x1f7420387ac92f3 0x180e344860292f7 0x13bc28d497d8bbe 0x260627887b692ff)) (q (w 0x20b24c1c08f11d5 0x87c361482d8a86 0x261e11089858eae 0x251a4c2c8131309) (w 0x124c29949898a86 0x26361b983d69317 0xf524c7c6830c75 0x15c1a1499187da)))) (q (q (q (w 0x265618c83d29327 0x132426681c908e1 0x265e0a5841e88e3 0x107a4ccc2e30741) (w 0x16ec107499b82e2 0x26760a7841e8b77 0x204a4cfc14b07a9 0x53c1a149a18116)) (q (w 0x13824d2c41f1347 0x150c11f829b10e6 0x252e4a5847a90e7 0x9b24d3c5b70cbd) (w 0x9d249fc443127e 0x213c221427584ae 0x11fa427c543098a 0x22ac29949a992ba))) (q (q (w 0x150c0ec84930422 0x26ae04583409157 0x14ca367c6cf0021 0x177a2bac5750d1a) (w 0x24761648003123a 0x33c06580370066 0xce0ad80fd01fe 0x33e11a823d123d)) (q (w 0x26b63da840b0fad 0x1d8a0cac1950021 0x1b724d7c7670816 0x13a24d8c6d90816) (w 0x10243d249b38842 0x64a4dac89b0f4e 0x85c268488f911e 0x1ebc20687c0936f))))))) (q (q (q (q (q (q (w 0x1adc20686b49373 0x1d24206874a9377 0x1f0c20687b0937b 0x1df4204877e937f) (w 0x16ee2dd826e9383 0x270e3df84090f9d 0x1d322ddc1ad0b75 0x1b724e2c74b0812)) (q (w 0x14ca4e3c6db0812 0x27262a1849307c2 0x272e3e184090fa5 0x1f843b482210b75) (w 0x101c3ef45bb8e9e 0x101c3a749cd8f5e 0x1d0420b49cf8e92 0x27461ab841a8e83))) (q (q (w 0x2340ab805f068d 0x2756316866493a7 0xcfa4ebc30907a9 0x22cc15d49d9861e) (w 0x9140c948b384d6 0x276e18d8536848b 0xa224cac99507ad 0xe8c40449dd8536)) (q (w 0x277e2ac85530fc2 0x20e62a288390a35 0x20ec20b49e189e2 0x279630c869c93c7) (w 0xf744f3c5450786 0x24724f4c4030a96 0x10ac27349eb85f2 0x27be101853693db)))) (q (q (q (w 0x27c62a682a5056d 0x22c62a988b1056d 0x138a4f9c5570a89 0x185a4fac4810506) (w 0x145a30bc3c30aea 0x139c4fbc45109de 0x124c23d49f98892 0x27f6012803e93f7)) (q (w 0x24724ffc467099d 0x133a500c36706ba 0x147410b8a0388a2 0x1322503c2bb140b) (w 0x18b442b4a09863e 0x198c30e4a0b8c3e 0x193e24083c30c9e 0x8401f4a0d85ee))) (q (q (w 0xe82010c0a9014a 0xf741e34a0f85c2 0x264e02f89929423 0x121a509c4f10a35) (w 0x22c1a24a15894e 0x27564ea862a942f 0x286622f82270981 0x286e277823309d5)) (q (w 0x151c3ab84a10eb9 0xd3425f4a1d8a9e 0x106c1a68756943f 0x151447886129443) (w 0x288e34e854491e3 0x278a512c3e713c5 0x1a4434e4a2787ba 0x28a62a2869d8d1e))))) (q (q (q (q (w 0x14ba2f4c5e90591 0x10842474a2b8d1a 0x151445f863c945b 0x1d5c22988bf887e) (w 0x10fc41f851c945f 0x28c63a9875708a6 0x1d1243ec87d0a65 0x28d62998a33852a)) (q (w 0x198c51bc6a10a89 0x18b430946618cc2 0x1a6414a85749473 0x14ca2bac5450e8a) (w 0x78a34ec5450d3a 0x1a9251dc2490016 0x15141458a3d8ae6 0x24f649e85328517))) (q (q (w 0x20ca51fc711115d 0x290e3ab8a41908e 0x16fa522c5db13e1 0x9ac35285bf8bba) (w 0x29260708a478a8a 0x278a525c2cb067d 0xac19f4a4d82ce 0x20ec20a4a4f8686)) (q (w 0xb8c013834694a3 0xa6c1434a539332 0x12fc4ea841494ab 0x29660ac841e94af) (w 0x56410b80a50d59 0x1ab2049c0750126 0x10541ab8a5b8116 0x151434c869b0c4e)))) (q (q (q (w 0x29761a187570a92 0x1a6434d86270829 0x1d5c2a48a5094bf 0x2974530c749069a) (w 0x293c1764a5d8eae 0x293c4524a63867e 0x2972532c7110686 0x128c18d83dd0806)) (q (w 0x130a52ec4a70eba 0x26842604a67869a 0x10fc31b869b0cbe 0x10841d1875b08a6) (w 0x1d5c3888935091e 0xd0c53182cb0ea6 0x1d743ab8549067e 0x18b435189f28c6f))) (q (q (w 0x1d0c07083970c26 0x1d2c1d482d30da2 0x1a6c48946a38746 0x1a8a4d0c5450d32) (w 0x15244d046a38816 0x1a8c3ad84530eba 0x124431b87490816 0x1d4c3ab84ab0636)) (q (w 0x29743a784a70946 0x27ce02e81e28c6f 0xc6c31b83d10e99 0x97451d4637863e) (w 0x10ac27384ed091e 0x1c4418d84ab0c6e 0x298c1bb88a48c6f 0x29843888343149e)))))) (q (q (q (q (q (w 0x1d741ee87570c6e 0x128c3a78403094e 0x24c19c48a58636 0x197c2fd841b0986) (w 0x183c34d86830c4e 0xd3420283910c16 0xc6c531874905a6 0x1d5c253875d0a96)) (q (w 0xdcc3a587530646 0x128c248835b0e9e 0x24e31b88a50e9a 0xb4c2fdc8f10721) (w 0x15245318749137a 0x1d5c18d84a70eba 0x24c1d1874b06b6 0x24e25187530c6e))) (q (q (w 0x2682307c39b067d 0x183c3a488a58816 0x1d5c22983730e9a 0x1a242ef4a3b8ea6) (w 0x13f421482c90c62 0x12fc419843f0696 0x18b432f867d0c7e 0xe4430586130d36)) (q (w 0x1d244de82d308a6 0x1d7451d874b14c6 0x1c3c3a3831b094e 0x124423a84d30ea2) (w 0x1d5c50e863706b6 0x128c3a980930eb6 0x114c2aa89128127 0x182e229843e8bbf)))) (q (q (q (w 0x184e28484ab0341 0x12ac00581e3091d 0x1ab250ec37d0636 0x105c1ab81590152) (w 0x1a3c3488629082a 0x1a3e20183dd0a5a 0x1d341bc88cd07a9 0x6cc0e081bf0d1e)) (q (w 0xc7c191844b091e 0x184c3ae846b0636 0x124438884ef0a0e 0x706049842b0c6e) (w 0x295c228839b0891 0xc6c4488749069a 0x13a4063849106fa 0x18dc049842b0382))) (q (q (w 0x1d5c1d9840307ba 0x123c4f983d48383 0x184e18d831f0956 0x704347c74d0856) (w 0x1c44253875d0126 0x23363888a1c8383 0xe8c1d980930856 0x31c1be49f38c6e)) (q (w 0x27cc3a74a1d89d2 0x184c3a641c18382 0x24c21587110382 0x178e2f182c88383) (w 0x1ab4309c08b0685 0x28ee1a68a5093e7 0x295e225803105d1 0x29862288a5d8892))))) (q (q (q (q (w 0x2136224884d089d 0x18da534c39b0c6d 0x213453483b3119a 0x1a3c0e080930856) (w 0x24e25180930e22 0x1d742a484a30ead 0xa12049c093094e 0x141c29b41c19466)) (q (w 0x1a3e1ee8a508c6f 0x1234466c0590685 0xd5c4f94a51860a 0x1a6434d8627082a) (w 0x100c3ab83dd0a8a 0x141c43381e293e7 0x1c4452889f30eba 0x2452433c305091a))) (q (q (w 0x5a435649158e22 0x219e049886693e7 0x1d241a684030d1d 0x57c4f1468f8eae) (w 0x18dc1ec83ff0de6 0x1b44347875d14d3 0x24c2018867074e 0x1c4452988ae8d1f)) (q (w 0x73c4ee874490cf 0x18ac31685c9091a 0x1d244e7834d082a 0xfcc379875d10ce) (w 0x42c1e883d907ea 0x1a3c3a689950612 0x1a3e3ab8093081e 0x1a3e34783a30e9d)))) (q (q (q (w 0x1d743a783f90c6d 0x297a433c5490aaa 0x27761a688af880a 0x1d2452fc30514c5) (w 0x1d5c1ee854513ba 0x15124eec74b080a 0x22be3a4834d115e 0xc241e883d914c6)) (q (w 0x1d5c20289dd0e9a 0x1a8c3a949dd8e96 0x7043a246a38eae 0x297c35187488383) (w 0x219c34789dd0e9e 0xf42351c0930eae 0x1d34535c30907da 0x27743a786a314db))) (q (q (w 0x24c3ab88670d1e 0x2714457874e8d47 0xc641f983f914c6 0x1a8c3ae863707b2) (w 0x1d5c433868f0e96 0x3c41d8468f8126 0x18ec21f82cb0742 0x10842a2869f0d06)) (q (w 0x100c0498305090e 0x1d3c3ad84530a9e 0x13ac0cf85128d47 0x17400880c303c6) (w 0x1234351874d132a 0x24c388830514a6 0x179c16446a38a4e 0x18b4342851c8bcf)))))))) (q (q (q (q (q (q (q (w 0x114c2a784150c56 0xc241e8462b869a 0x18ac1ec83dd0e9a 0x1d3c3518749139e) (w 0x1a3c3ad87570ea6 0x1d5c2a78a308d0b 0x121c19f84210596 0x108427346a3860a)) (q (w 0x20cc21f88af89de 0x1a6c341867d0c76 0x114c2a786990d3e 0x13b412e85128d3f) (w 0x1a7c2a249dd89ce 0x114c2a788a48d3f 0x29b43a987570eb6 0x24c34286a30e92))) (q (q (w 0x22fa342c68f0eb6 0x102452f874905a6 0x1d5c3ad84530a9e 0x149c4ee84210ea6) (w 0x1a8e342874b0d1e 0x1d3c3a489bd0c55 0xf441ec83ed14c6 0x1a14351874d0612)) (q (w 0x1a3c3ad87570ea6 0x1a162a7869e8c57 0x1a7e3ab84030ea6 0x1a7c16580f10741) (w 0x1a3c3ad874f0762 0xd0c02781e28d3f 0xc1424688f7064a 0x102c42385168d47)))) (q (q (q (w 0x14f427786a30e92 0x1c4434f83f90a6e 0x1d6c229854f0126 0x1d743a987570d1e) (w 0xc244ac469f8c56 0xb4c342875a8d47 0x1d2c4e28a5f0e92 0x1d74351874d0d3e)) (q (w 0x1d5c34787530c56 0x13340fa89348c57 0x1a16182848d0686 0x1a3e1d38a4d0da1) (w 0x133410b885f0e89 0x1a6434d85d10a96 0x11140dc84648d33 0x1a642a241b9887e))) (q (q (w 0x1a143a4840b0a96 0x1a6638880930c56 0x122418681f503c5 0x15342a2469f890e) (w 0x10fc31e86630d42 0x1d2c169869f0842 0x132426684510746 0x1d2420586990e9e)) (q (w 0x1d4c04987110d0a 0x5a452d463d8c56 0x18ac04984708d0b 0x11b40d0463d8c7a) (w 0xc6412c88f70992 0x141c31b84eb0a72 0x1c4431e875d08e2 0x133231ec62b0126))))) (q (q (q (q (w 0x265402e81e303ea 0x1a66184848d0e22 0x1d3234fc97d0591 0x24c315863d0d32) (w 0x8cc0e781c08c57 0x18f622884c88383 0xa1a30fc62d0c3d 0x1a942ee85cb1466)) (q (w 0x15122e5c7450a8a 0x114421f45dd947a 0x1a6623887568c5b 0x1d4a350ca2f0ea5) (w 0x28cc29846a39486 0x17762ee8286908f 0x18ea452c6850685 0x14dc3ae463b91be))) (q (q (w 0x237e1ec83dd117f 0x25f62a289e50789 0x20524f2c3f90a6d 0x7dc0f14a2f85a6) (w 0xe8c28f8a5c9463 0xc1429e89dd147b 0x18451884e70632 0x18ac467842b090e)) (q (w 0x211a521c7110126 0x7042e0869b0d1a 0x1d3429e875d07ba 0x290c3a783090632) (w 0x18451884e709de 0x233c21584ed090e 0x70638880930c56 0x1d5c2e0c4670991)))) (q (q (q (w 0x14f43ae89dd0a92 0x1c440308a310632 0x10ac46784870382 0x1d6a0e0c0930c56) (w 0x10b2315c8670a9e 0x6240da442d831e 0x10c60c78430836b 0x9320f1c18b03c5)) (q (w 0x634125424d831a 0x9260c682488497 0x260a34dc18d10c9 0x155c4ef4711811a) (w 0x21960c68a30908f 0x1182419c54f1065 0x10e42814461886a 0xb7e15f82de8a07))) (q (q (w 0xbfa180c2c10601 0x60c0f042ff8582 0x118e21a846283c3 0x1412232c43508c9) (w 0x10e428045058872 0x127e21b849e8a03 0xdc224dc4370935 0xb0c1b643718586)) (q (w 0xdbe161836e86db 0x6c20efc18303bd 0xafc16e41b18302 0xb6e15f82da85bb) (w 0x1092213c187084d 0x61c2144425830e 0x219e2a8851a8853 0x8724c1c4031421)))))) (q (q (q (q (q (w 0x15544e8421d8a9e 0x24d60c5893493a3 0x2482430c55710c1 0xb044f549218306) (w 0x1d062ac874093bf 0x28024f5c403144d 0x15344714a018586 0x159e2b3800291c7)) (q (w 0xa2b4c5690005 0x1584001455f8abe 0xe2b180028ac3 0x64a2b1c5930325) (w 0x165c0c945938b2a 0x165e2cc81928b2b 0x6f20c9c59b0325 0x169c0f941bd8b42))) (q (q (w 0x16662f082c883e7 0x1512164c5e50591 0x1a442c645458d4a 0x7ce34881f28b1b) (w 0x15ea2c2c6830b09 0x198c0de457b8cc6 0x166e3448630837b 0x15da2d0c6890bd5)) (q (w 0x1a242be45778d12 0x161e34485868afb 0x157a2cfc6890b3d 0x1a2c2c9455f8d16) (w 0x166634585988b27 0x16522b0c67b0ac1 0x19ec2f145958cf6 0x178632e85f28b4f)))) (q (q (q (w 0x165a001c65d0005 0x197416445978cba 0x160e31285828593 0x181a2f1c6250be9) (w 0x18942b345e58c4a 0x179e31285e68acf 0x422b4c5cf0ad1 0x66400841898312)) (q (w 0x63e0c780108333 0x420c5c18b0021 0x65c008418d831a 0x173e3968010832f) (w 0x422f5c7390021 0x1bc400845f38e6a 0x181e39e80108beb 0x42312c7310021))) (q (q (w 0x240d040118d56 0x3600681a08013 0x109a007c00f0341 0xb1421241a1858a) (w 0x109e1628428884b 0x10920d0c4330341 0x10cc21344258866 0x10a62a6885e884f)) (q (w 0x10fa318c54b13d5 0xd6c2fd465d91ba 0x1d7233dc1c10cc7 0x147c4f286838a9a) (w 0x18ac3ab84710992 0x297c3a482d30cf6 0x1d4c04989c50e96 0x147422986988d13))))) (q (q (q (q (w 0xe8c3ad8893104a 0x2992345c0930ea6 0x1a2c2058749060a 0x11c2345c1c106ee) (w 0x18ac3ab86918746 0x1d3404986890d16 0x220c51982888c57 0x73c08587451446)) (q (w 0xc2424683ed07aa 0x13944f2875d0a9a 0xc2452f8487137a 0x704049862b06e6) (w 0x1a260cf82488c57 0xeba345c0c703c6 0x85c415469982ea 0x11244268451099a))) (q (q (w 0x28f43ad86990736 0x56434584e909de 0xc641828061083e 0x10ac24381c1119e) (w 0x1d6a352c62b0126 0x13a451e86ab8aa6 0x70418286a50d16 0x10ac24388cf00c2)) (q (w 0x2952315c62b0126 0x10b4273468b822a 0x240c646a58c56 0xfec20f46f1801a) (w 0x220c34586f30e5b 0x20743a447319446 0x1d7239ac74d0816 0x1cd43a28731112a)))) (q (q (q (w 0xdf4119874d0736 0xc641a14731818e 0xadc4a6875c8e6b 0x5640b886f313e2) (w 0xada39cc5450bb6 0x1c441a2473d8526 0x1ce420587491057 0xdf4398839b083a)) (q (w 0x18ac21684e9018e 0x266a352c6a50e9a 0x1ce6379873187f6 0x217e51188830d16) (w 0x279246ec31f0999 0x153c3ae8757095a 0xe8c1be494d8a8e 0x13a44a6875b018e))) (q (q (w 0x1a94315842d09ce 0x5dc40982ba8d4b 0x1d5c41986870bb6 0x11c24a6c1590ea6) (w 0x107c4a689eb895a 0x18ac21689dd07f2 0x2536352875b09de 0x284622b8459111d)) (q (w 0xe8c4e2885f0e89 0x1d3421684ed0466 0x2534283875d0c56 0x20d42e8485f8d4a) (w 0x198633084c2929b 0x20aa513c8390eb5 0x1d241bb882b8736 0x1d34513840b138a))))))) (q (q (q (q (q (q (w 0x289e352885f09de 0xe4c518c0e10e85 0x28f636888571472 0xe8c1d4874b138a) (w 0x217e42f835b144e 0x1aac513c5070d05 0x23aa352c6a510be 0xa34458485f860e)) (q (w 0x1d6c4ee853d1487 0x294e0ac84e709de 0xe8c3ae89bd0b95 0xc6c20f8a530a0e) (w 0xf4408582330606 0x10b44ca84e709da 0xc2c1ea45cb87da 0x1a6634c841e94a7))) (q (q (w 0xd0252ac30314c5 0xb4c3a483030e22 0x23c452dc3910596 0x299452a89bc94cb) (w 0xd6c1b983790e96 0x1a9431587530b96 0x139a532c6ab0b97 0x3841354a6d944e)) (q (w 0x289c27482330e86 0xde452d86150b7e 0x1d2c3688a6d06b6 0x150c53283a30752) (w 0x18ac21687530b96 0x18341e445cb8d4a 0x27ec4ae8a368d4b 0x922513c7550eae)))) (q (q (q (w 0xa8c2b54a5b84b2 0xb54166891c94cb 0xa542b782b894db 0x29be43e82b88adf) (w 0xdf2530c42114c1 0x10842764a718182 0x29d62b4863494e7 0x5f420f4a778342)) (q (w 0x15d253dc3fb14f3 0xaea39cc73907c2 0x124c39c4a7d929a 0x18ae31587550eae) (w 0x1ce615d88270a39 0x1334264821708a2 0x1474413842894ff 0x28242668451042e))) (q (q (w 0x5d43a2841f063e 0x29f2540c75b075e 0x282410b841f02b2 0x172c5408467099e) (w 0x19f450284289503 0x20d41d1875b0ba2 0x18ae3158a810e8a 0x34007800911d5)) (q (w 0x2a061ad84ea940b 0x68c2264a838466 0x55a542c2cb08a2 0x5d420f4a8781b2) (w 0x1d741fc86989513 0x204c53e4a8b8c56 0x1d5c20f815902ee 0x2a3631b84ad1027))))) (q (q (q (q (w 0x18ac3ae83f91516 0x8cc1ad8a729517 0x1d741fc881294e7 0x20a415b48138c56) (w 0x1324277828d08a2 0x204c25689e50a7a 0xfe43ad841f02b2 0x2a2c1d1862b0eba)) (q (w 0x204e11989b28c57 0x1d543ab84930d39 0x20a62338a088d3b 0x133c248821714dd) (w 0x19824d9c4670992 0x261441046618926 0x11a40fd822e94df 0x12b426484cd0a7a))) (q (q (w 0x2a3e1f686989517 0x23aa548c62b0e9a 0x51c09483a105ce 0xdcc4ca83d10616) (w 0xfb42e5841f1522 0x29ba0a3c62b0e9a 0x5640bb817111d2 0x42c1ad83d29523)) (q (w 0xfb4548841e9527 0x2a5e18d899e952b 0x107c54a84670992 0xfb40a38a8d07da) (w 0x51e2e5862b0e9a 0x1c4407a83770741 0x102c3a482e1068a 0x1c42315c74d138a)))) (q (q (q (w 0xc0c1a183d106f2 0xb9c1d04a8d937a 0x4a454ac8eb01ee 0xdcc4ca83d10616) (w 0x51c31583ed151a 0x18ae2ab81478b96 0x119c26484ad0d05 0x154c3ad862b0eae)) (q (w 0x277a0a3c1470b96 0x28a429845cb86d6 0x2a362ed82b68c57 0x185e24982f70c2d) (w 0x133254cc94d056d 0x2a762998a9b8922 0xaf254fc23f0e85 0xf1215ec6970bb6))) (q (q (w 0x1864298868b09b2 0x20d4511868d1106 0x12fa345c1150536 0xf2234bc5370922) (w 0x277a550c3370086 0x1912551c2d5059a 0x298428b4aa58bce 0x179c32c4a6189ba)) (q (w 0x190c2304aa78936 0x29d42124aa98b26 0x11ec4ae86109557 0xbdc16984230722) (w 0x1d41a34aad86ca 0x2a7e54f8744955f 0xf3c4c98a4f11d5 0x2ace14a82b69563)))))) (q (q (q (q (q (w 0x223a55ac8350ba2 0xa54458488f8932 0x2ae624984be956f 0x22fa55dc2f507a1) (w 0x143a45fc4ef09e2 0x240430d4abd84ca 0x50c05b80d6957f 0xac1d04ac1828a)) (q (w 0x18f631e85169587 0x2982345c68b0e89 0x1a8c4498901104a 0x14dc55e853c94c3) (w 0x16642f682de957b 0x205419b845d0032 0x215c41285ff0a2e 0xcda562c34d1126))) (q (q (w 0x261417b80a500ea 0x129c2618755042e 0x105446f84910646 0x20d42ff88750cbe) (w 0x2b1e3ab834d10ae 0x127a564c0750675 0x2b2e240847b03d6 0xaac50284690991)) (q (w 0x12b446f853d0a16 0x2b361ef86f307b2 0x85c567c1630e81 0xffc14684cd0de6) (w 0x2b4625685370a72 0x29821b7c69f06dd 0x2b42b44a61917e 0xbdc23f83c90092)))) (q (q (q (w 0x277c550856895a7 0x2b4c21284e3015e 0x17a43198a610922 0xb541ec83db0bce) (w 0xe4c20a82d3059a 0x259c2ff88750722 0x215c45d89010c32 0x1d5c1a688931446)) (q (w 0x1d2438787470ea2 0x279a4efc74b06ca 0xca420a49e785ee 0x186443a83910786) (w 0x224c51188571176 0x205400c82de94c3 0xa22550c34d066e 0x64c3a2828d03ce))) (q (q (w 0x1d4427784f50a76 0x1372569c3d90e1e 0xeec2128ad3076e 0x17b43198aa105ee) (w 0x117c22e85990bce 0x1d4425f84c308a6 0x15cc1a683db0e8e 0x17fc44989010a8a)) (q (w 0x2a8641a865f10ae 0x9a422881a30895 0x1d0c3a2823f0a3a 0x124423d84230ea6) (w 0x134c23a843105ee 0x2b5643a841495a7 0x195c56584d51071 0xbdc4f383610b4e))))) (q (q (q (q (w 0x298226aca2312ce 0xffc29e4acb86ca 0x2b6621084e295af 0xd6c24382f50785) (w 0x1d3a56dc1c10856 0x196a56ec7571476 0xe2c4ef4adf8ad6 0x1d5c3ad874f1542)) (q (w 0x124455e49df8e92 0x277e1ec84d313be 0x2b1c2ef84ef1589 0x1d743a38751106a) (w 0x24c3aa82f70eae 0x177e3ac838b0eb6 0x1d5414481cf119d 0x2b142b982f70776))) (q (q (w 0xf6c3a387510a8a 0x13bc14686a30876 0x177c46f853d0e8a 0x277c3ac83ab0716) (w 0x1d5c56e83d907b6 0x1d743a4875b0e9e 0x20944b38ad28bbf 0x15144498a230b7e)) (q (w 0x1d6c3ae84a10eaa 0x1bcc154853893bf 0x281428b816309de 0x1324116822b08a2) (w 0x10541a786ad099a 0x224c4f18875104a 0x277c550c75d10ae 0x11c24efc75b0e9e)))) (q (q (q (w 0xb2c5644ac595b6 0xd6c08583a102ae 0x1d5417b89e7078e 0x18642ff80f1158a) (w 0x2812564ca2310ae 0x12b45644ad38456 0x277c3ac83b10756 0x1d342ef875d0e92)) (q (w 0x2b26256875c93bf 0x2b6e46f84ef1071 0x1d3c2ef89df1592 0xf222efc74d0eb6) (w 0xd2426a49df93ea 0x59c15b44d5882a 0x2b761ee8a3a93eb 0xecc20783270bbd))) (q (q (w 0x56420d4add95ba 0x215c43a8add15c3 0x195c24d4add869a 0x1d742508aa08937) (w 0x14b422889749543 0x209455084f10a2e 0x2a8651188c51126 0x2a843aa89e109a9)) (q (w 0x1d1c3a8885710ea 0x135656e87570eb6 0x20942ef8159140d 0xc9c2a288930bb6) (w 0xf743ad83b3081e 0x135656e875709aa 0x1d62550c1f503c5 0x14b45644add8126))))))))) (q (q (q (q (q (q (q (q (w 0xdbc571c491070a 0xf1c20a80b30692 0x215c30c88c510ea 0x1d5417b89e71446) (w 0xe2c3a3875115ba 0x288c30c8ac495bb 0x1d5c26a875915ba 0xe1431e4ac59476)) (q (w 0x1054059834906de 0x209430c8875078e 0x279c4498a2310ae 0x2b74562875505ee) (w 0x1d6c3a387510716 0xdbe51d875709aa 0xcea562c42b13b9 0x2b7616a8397002a))) (q (q (w 0x29841ad81c10eb1 0x120416981a095cb 0x10c0248ae78676 0x16d43198add0ab6) (w 0xf1c20a83490bce 0x18644b385ff10ea 0x224c51188571176 0xd74572875505ee)) (q (w 0xdbc3a58a6106ce 0x135438787470ea2 0xdbe215848686cf 0x215c43a8ae10bbd) (w 0x103c1938757069a 0x13561b383dd0766 0x135456d83dd1591 0x20521b3c3670eb6)))) (q (q (q (w 0x147226ac391076e 0x1d1c3a882c908ae 0x27841b845df904a 0x12b43ae85df0c0a) (w 0xe441cb80b10706 0x2b2616988931176 0x1d6c29b84ef0c79 0x11c00a856895b7)) (q (w 0x18f2570c339066a 0xdc456d875d09e2 0x2c456485df0c0a 0x20941c883970706) (w 0x1d6c16988931176 0x177e3a583d906ce 0x11840c885031071 0x179c32186770a3a))) (q (q (w 0x64644988250b32 0x147231ec2170575 0x2b26267864388a2 0x20942a285db140d) (w 0x2c41b84ae59126 0x2b92574c391072e 0x1d0a572c75b0826 0xe1c41c4aeb81c6)) (q (w 0xe5c1b48ae095db 0x188c2d382cd0722 0x55a311c3eb0c42 0x2b843044aef8246) (w 0xe441cb80b106e2 0x1d5455d847a95c3 0x20941ad89f90856 0x1d3451189671126))))) (q (q (q (q (w 0x11ea4fcc2cb0eb2 0x15a4049875505f6 0x6844fc839315d6 0xb542f385e90c66) (w 0x1d443ac8ae1059a 0x22ec3a9870f0e8e 0x17fc51189671126 0xf8c4f0849110ae)) (q (w 0x1d6c57284ad0eba 0x177c3a583d906ce 0x24c23d87549577 0x180c0d08ae90652) (w 0xd242f385b50c66 0x1d6424887470ea2 0xd241668ae095cb 0x145c29582b895e3))) (q (q (w 0x13242668451042e 0x20942a285db0826 0x1d45774af39126 0xf52577c0d902b2) (w 0x2bac2b44af58246 0xbd41b7875505f6 0x27e41c98aef066e 0x2bcc20d88390a52)) (q (w 0x68457486f305aa 0x644319860307ce 0x1d442f385e90b6a 0x21d43a984b507b2) (w 0x17fc578874d0eb2 0x1c3c44988bb10ae 0x27843ae41918e8e 0xd9c3ad819115b6)))) (q (q (q (w 0x20942ef874b07b2 0x28120c8cabb1126 0xaac154844d037e 0x14f416584510996) (w 0x1bcc3ae83910a2e 0xf941f18383070e 0x22ec4128abb0322 0x1d2c1ec875b1126)) (q (w 0xf520c8c5df0ea6 0x1a7c57442d5862a 0xe441ad81c087cb 0x48c1e945df8eb2) (w 0x23aa4fcc35b0d3f 0x14a428b4abb8182 0xb2c4174aeb897e 0x22ec4f087590bbe))) (q (q (w 0x77a2efc7531126 0xbec0f3819310c6 0x27840d08a2708fa 0x177c3aa84930986) (w 0x23144b3870f0ea2 0x1d5c51b88f31446 0x179c2d184530c66 0x114422f845d0b4e)) (q (w 0x1d1c3a883e315d6 0x28dc4798893104a 0x188a0efc757069a 0x1c3c3a3875102c6) (w 0x106c2ff88931176 0x79e1a6885710ea 0xbee2d3862107d5 0x1d1c3a883eb82c6)))))) (q (q (q (q (q (w 0x177e1ad84e68b47 0x1d1c0f38af10b45 0x17fc44988bb0e1e 0xd3442b88750836) (w 0x1d2c0c881df0eae 0x1d6c57683670eb6 0x137405a836c8323 0xdcc0e040b589be)) (q (w 0x79e319842483bf 0x168e2518309090d 0xce419a80470601 0x188618e80a28603) (w 0x1bcc1ec83730d3d 0x27843ad462387ce 0x1d340c886230eb2 0x27843ac469f86ce))) (q (q (w 0x289e2568ada90c7 0x1d74449882507b2 0x11741f54adb8d3e 0x20e445f8491097e) (w 0x23cc1ec87470ea2 0x21d41a6841b146e 0x2b6c3ab892310ae 0x1a7c44988250eb6)) (q (w 0x18f426843eb86ce 0x1d7428e8451095a 0x1d6c1a684130eae 0xb2c48a83a08c7b) (w 0xbd402f863d066a 0x1d641b983d107a6 0x20942ff869f07d6 0x151444988570bb6)))) (q (q (q (w 0xd9c3a6819107b2 0x7dc18a81e28323 0x128429e84870912 0x18f62348ad287d7) (w 0x20945098a270eb9 0x28ec3ab875b1126 0x58c379469f8322 0x2094509875d07ee)) (q (w 0x1d6c34f889313c6 0x1a7e0c883670e9a 0x132245fc4911469 0x20e427e8ae50c86) (w 0x1d5c3a583670eb6 0x209445d869f1476 0x105451189671126 0x284e0c8885710ea))) (q (q (w 0xb4c41c84fd07c9 0x1d6c3a387511426 0x22ec34f874b06ce 0x21d420a83491126) (w 0x2b4234fc19110ae 0x284e3ae883909de 0x1d6c34f8a3b0eae 0x30c54a469f8322)) (q (w 0x289e1e883d30616 0x265419080570145 0x111c1d089150206 0x59c3688a271412) (w 0x10b202bc37302b2 0x139c27580570382 0x13bc278875906e6 0x1ab450989e31072))))) (q (q (q (q (w 0x215c43a8415069e 0x6443ad8a3b0eae 0x15e1b3874d0d3e 0x14c40c8c86f082d) (w 0x1a7e0df81b486cf 0x922437c09306dd 0x21c0ab4a1384ba 0x1bcc35680ef0246)) (q (w 0x59c0b181690da2 0x48c1564a2782b2 0x2a561498ace946b 0xaea567c31906dd) (w 0x3b44754ad38ba2 0x34406440f381e6 0xf54062837e95b7 0xfb41848a6b15d7))) (q (q (w 0x13ac08588b695db 0x89c2144aef87a6 0x23be47781b495e7 0x1b4257bc2951041) (w 0xb4c1c84a319462 0x2bee1ad839095f3 0x64a57ec59b0341 0x89c15a4aff844a)) (q (w 0x14c427f84fd111e 0x218c3ae4b018a66 0x15c3a781470eb6 0x15c3a7889510c7) (w 0x179c27a8afe9607 0x117449188390576 0x1d1c3a8891308be 0x209441a81590e1e)))) (q (q (q (w 0x244e2a285db1126 0x218c57fc4ad1579 0x2c144898756960b 0xfe4581875b0eb2) (w 0x51c02b874f10c6 0xada02bc0570e9e 0x15142ed8839129e 0x120c57a86f290c7)) (q (w 0x26cc52e84c907ce 0x1bca4a7ca3308ce 0x22ec1f3839113f2 0x27e6169889313c6) (w 0xc9c4fc894f0ea5 0x1d3c02b838b0eba 0x27e643a841a929f 0x1d5c57ac34d1079))) (q (q (w 0x275a4a7c74f129e 0x2aea4ebca27147e 0xcdc03a815701de 0xf4c1ea82f5062a) (w 0x59c37986d10246 0x17f455dc15902c6 0x2c0e3ab834d146e 0x253e3a789d7129d)) (q (w 0x278c0b183f50de5 0xc7c24349d787b2 0x1d3c4eb894e960b 0x1d745198a98929f) (w 0x59c1d386d09533 0x106254cc0571532 0x2a643a54b079076 0x17024a7c74f129e))))))) (q (q (q (q (q (q (w 0x85c15c4a998942 0x128429e828d099a 0x151443a85db1442 0x2a645814a2190ae) (w 0xd3455d4b0380ae 0x28dc2fe83eb0eae 0x1d345108b03085e 0x1d343a7894f07e6)) (q (w 0x112c01888ee87d7 0x118a477c4670892 0x2a4c2714463954a 0x1d143a1823f050e) (w 0x14a423d494f9466 0x2404441894e9443 0x1d4c21188931446 0xd343ab88ef1527))) (q (q (w 0x2aee3ae875500ae 0x1d0c26b81a304d1 0x28cc4a7844b0a5e 0x231447984bf08a2) (w 0x28dc2b689011106 0x1d5c24988931446 0x1d7402b88ef0eaa 0x1d743aa8a931576)) (q (w 0x10c43a7874d0eb2 0xc40da44d787d6 0x253e25685368063 0x252a549c4df09de) (w 0xf4c1ea835b05ea 0x240454f8a929297 0x23bc3a984231126 0x15c3aa834d0eae)))) (q (q (q (w 0x112c01884489527 0x1d64549883c8063 0x13bc4ed4a938862 0xf4c1ea835b09c2) (w 0x24045138a9f147e 0x135c54987591126 0x275c1f5874d0e9e 0x13221f5c74d0e9e)) (q (w 0x128c24344d78946 0x2a4e02e81e293af 0x12ae243848f0956 0xf4255dc3e30829) (w 0x23dc29e4aeb95d6 0x2a4c2474b038952 0x6ec2314a939606 0x49609283d288c7))) (q (q (w 0x2d2584c2950571 0x6e416983291442 0x114428f8696816b 0x1a5e1848a148373) (w 0x137250aca9307a9 0x18b2510c8931202 0x1d4c26882d30846 0x2a4447188ef042e)) (q (w 0x224c4c781710de6 0x107c0ac875d0eaa 0xd6c4ca462d80ae 0x2bac18d862c91c7) (w 0x1d34576843107da 0xfac02b83a30e96 0x26dc15c462d8eb2 0xa340ac817714de))))) (q (q (q (q (w 0x107c29b853d0a3e 0x17443168aeb0636 0xfac1d183ed106a 0x110a1f5c0570e9a) (w 0xaac29e462d88a2 0x21aa537c4a9136f 0x7d41174a9188a2 0x15be2b784c49527)) (q (w 0xada518c2731461 0x2c360ac8b0b851a 0x2812587c4c90ead 0x15a2588c2a90556) (w 0x1d144ef81dd06d6 0x1d1c3a883db0bd2 0x172a589c4810e1e 0x59c31845cb86c2))) (q (q (w 0x1d2c58ac3a70da2 0x1d6402b8b179596 0x1bca58cc3eb07ba 0x2c6e1ec83df14de) (w 0x12443798b110a81 0x28ec25f83d907be 0x20d43ab865f069a 0x114428f846708d6)) (q (w 0x15c58c875d07d6 0xd344358756963b 0x1b440b3883c963f 0x2c8658f8057074e) (w 0x39416681191239 0xe4c1c883c9015a 0x138c3378a390c3e 0xd94565842107b6)))) (q (q (q (w 0x1d14590874b14ba 0x1d1c3a88a9f0e86 0x1d641f583270e1e 0x2b2e58e8b190eba) (w 0x6fc40a84cf0ead 0x112422580310596 0x2b2c21888570bfe 0x19a45114acb963a)) (q (w 0x29741b2842109c6 0x1d5454f8b210e96 0xfac1938acb05ee 0x2c7458c875d0eb2) (w 0xf7458b4a9f8e9e 0x1d641f5874f00ae 0x2c5e0b384169597 0xe9c25386d111be))) (q (q (w 0xfac41a86270e9e 0x15c565875d0a3e 0x2be61b28af89633 0xb5c1678b13162d) (w 0x1d5417b8423087e 0x189c3a784511632 0x24044c7861f106a 0x1b4451189671126)) (q (w 0x28e457c874b074e 0xfac54f875310ae 0x106a58cc0570eb2 0x2b2c3ae8b1f02ce) (w 0x1b4441a86270e9e 0x28e457c874b074e 0xfac54f875310ae 0x2b2e58c80570eb2)))))) (q (q (q (q (q (w 0x20d43138b170e9d 0x1d2c58bc3a70da2 0x1d4c42b8a3915f2 0x15c3ac83eb153e) (w 0xb5c1678b129633 0x2c4a58ec42305ee 0xcec2228349002e 0x108c58c8b1d066a)) (q (w 0x259c565875505ee 0x17fc30f898f1202 0x1d4c42b88931446 0x1d641f5874f153e) (w 0xd941d48a3c953f 0x2a7c51ec3a30e96 0xfae1f5875900ae 0x702478c8f115f1))) (q (q (w 0x20bc2158a5d0736 0x24c5678636953f 0x2c661f986369597 0x2c443794b1d8126) (w 0x2c7e1ec83df0a76 0x2c8618f831b07a1 0x58c4fc4b2386e6 0xd340dc86f30cca)) (q (w 0x119c23587571622 0x1d3c58a80568373 0xd6c0e083ea8ccb 0x2b9a4fcc74f14c2) (w 0x179c02480430c66 0x2b744c183491402 0x28e430f8967082a 0x215c51186270bfe)))) (q (q (q (w 0x27e43aa82f7106a 0x19943a58a6106ba 0x1c3c3a3875107ba 0x19963a783eb09a6) (w 0xe9c36886231499 0x19943a6874f00ae 0x24e421f462387d6 0xb4c1c886111086)) (q (w 0xd6c184836f0ea6 0x24e3a681c10126 0x139a49cc34d1571 0x1d4c21682d315f6) (w 0x24e43ab846714c3 0x20d442b865f1472 0x114428f80930eaa 0xfac332874f00ae))) (q (q (w 0x2b82049c6230e96 0x28ec2ff8a3907c6 0x2ae61a682d310ae 0x2a7c3a982d30cf5) (w 0x188c3a583eb064e 0x2bc4231467b8126 0x24e455c8abb0986 0x197c313834d0926)) (q (w 0x215c51c85ff106a 0x24e659084c888c7 0x14941398a270369 0x24e40b384e50da2) (w 0x2aec57082cb089a 0x134c38787470836 0x2b8c1c849398e9a 0x2b9423d83e30652))))) (q (q (q (q (w 0x108449c84c90922 0x134c193875314ba 0x24e63aa875d0e96 0x14b255ccabb15c1) (w 0x2aee41a868d12ea 0xd2455d83e307c9 0xd6c27384ef1572 0x10ec169842d0722)) (q (w 0x259c23187571272 0x189c34685ff1472 0x1d5441a88571446 0x188c3a580930cf6) (w 0x1d1c3a8875d0cca 0xfac26985150e1e 0x1b42049c74f00ae 0x1d3c1d384a714d2))) (q (q (w 0xf961f5809300ae 0x118e2108843087d 0x31c1c884e90c22 0x1d4c1ad837d05a6) (w 0x141c2288acb0382 0x28e426a46238e96 0x1d3c42b89f90bfe 0x188c54f875305a6)) (q (w 0xfac02b80930766 0x13561f2874b064e 0x13541ec89530ead 0x24c02b850713f2) (w 0xf961f2874b07d6 0x15c1f28b1d0e99 0x1d5a1f2c3eb0126 0x141c3a78a3b15a2)))) (q (q (q (w 0x13561f5809300ae 0x2b3429d8b0d158d 0x141c3a784d507b2 0x17441f5809300ae) (w 0x6741244623906a 0xd6c1bb89e7163e 0x188c21684e709d2 0x24c02b85070e9e)) (q (w 0x19961f2875507d6 0x19943a5862314c1 0x15c28388571472 0x188e1f283eb0126) (w 0xe4a332cb231631 0x16dc45e826b1506 0x1d0c0b382b70ba2 0x28141398a310da2))) (q (q (w 0x80c0dc852504be 0xf6431b853b051a 0x1d2c283874f09aa 0x24c311874d0cca) (w 0x139a0dcc05707d6 0x1d4c21682d30cc6 0x1d34332874b0372 0x24c28383e50c46)) (q (w 0x28202bc05707d6 0x12bc29c409380da 0xf9625686368373 0x287427344d587e6) (w 0x198e05685668c47 0x15e1f5814700ad 0xe441f5c2f51495 0xf0a33dc36513d2)))))))) (q (q (q (q (q (q (q (w 0x21fc1f5c39107d6 0xc144524939917a 0x215c51c867a93f3 0x54c1eb467b8e96) (w 0x189c45e839106b6 0xd0c1658685082e 0x1d2c02b8749067e 0x28761708448940b)) (q (w 0x15c3a48b150cf5 0x1d241818a048cf7 0x19ec3a6868f00ae 0x19ee3a787590eba) (w 0x215c51c861f07d5 0xd941f5c0570e92 0x28c63ac8b170e96 0xc0c1e883751055))) (q (q (w 0x15c3a483f31057 0x29a61818aea94c3 0x1d345308a9f87e6 0x19ec02b87491462) (w 0x28c60fc81e28cf7 0x2986044808511d5 0x137427182530a09 0x2aee17a88a49573)) (q (w 0xd12563c2f50c25 0xc4c0f14acb8d0a 0x2b8e113856a95c3 0x123c0fc89350685) (w 0xf5249ac30f090e 0xc144484ae587ea 0xb72573c0570e92 0x2bc61c98391003a)))) (q (q (q (w 0x278a57dc4a71579 0x1d3c02b874913f2 0xc4c466848e93f3 0x275e18289d6961b) (w 0x2c5642583750e21 0xf54558c0c51561 0x6d258bc30f1096 0x2c8e1a28b1d8052)) (q (w 0x2874170844f0386 0x1d244fc8431164b 0xb845914b2780ae 0x13cc2cc4b238386) (w 0xb7422885ed0a2e 0xb2c177801d0892 0x186c45d83910726 0x19f421d82f50786))) (q (q (w 0x105445283651272 0x1d4449c8627082e 0xd9402b87490e8e 0x70c58e49398e9a) (w 0x1d2c5028938963b 0x1d2418187590862 0x10c43a5893900ae 0x13c429849398eb2)) (q (w 0x1d3c5938938940b 0x24e64fc867b0eb6 0x166400f85ed05b5 0x114c1a984f30882) (w 0x1d443ab86a10d46 0x263c3a980570e8e 0xd6c1d04b279126 0xbd402d83c3122a))))) (q (q (q (q (w 0x11ea48ac33f068a 0x2c9c23884911576 0x15c3a489e3082a 0x259c41a86270846) (w 0xe2c3ad87531446 0xc0c19f4abb8eb2 0x19f44a38756964f 0x24724a3c753106a)) (q (w 0x124423d847d009a 0x6c22884570992 0xe5c21f835f06d2 0x2b2c16584450722) (w 0x2aec3a589e3128e 0x1d2438787470ea2 0x215c51c842300ae 0x288c4b38893131e))) (q (q (w 0x1d643aa875b0ea6 0x19ec3a789f91272 0x8961128ae286bf 0x6a622c81a90881) (w 0x27a453082f50685 0x115e0e0835b06ee 0xd7c22b81df0e99 0x1ab402b87490eba)) (q (w 0x1d3c41d841506ae 0xc1443741df8eae 0x12dc165843e88af 0x109c3428575068a) (w 0xfac1ae85e70c66 0x11d426987470ea2 0xd4c20b80570e92 0x15d6449898f082a)))) (q (q (q (w 0x15d43a6830f1149 0x105c3ae81df0e96 0x20ec3ab84570ea6 0x15c3a4835f0e9e) (w 0x15d6519869c83bf 0x15d233dc2cb142d 0x276a0efc75d03be 0x141c04583430632)) (q (w 0x1d5c20a83570d5a 0x15d641d80570e92 0x77a2fdc2cb0bf5 0xd7c3a7875b0aea) (w 0x15d630f891483bf 0x268234ecb270e99 0x10ac426486f88a6 0xb842ba8856923b))) (q (q (w 0xb8434e80570e92 0x1d222bac0570e92 0x11ea22bc05708ae 0x68428e84b7158e) (w 0xd4c35685b50b36 0x19f44b3841506ae 0x20d4511835d0c4e 0x1d4422b875507d6)) (q (w 0x10ec3ab84d30e8e 0xfae3a580570e92 0x22c34ec3030685 0x20ec20a83570d5a) (w 0x1d242ba83eb0e9a 0x77c3ab874f00ae 0x187c1e343eb86be 0x22bc350457590ae)))))) (q (q (q (q (q (w 0xfac4a346a18d46 0x1d41a141df83be 0x1a8e189834287d7 0xd0a41dca6111d6) (w 0xc6c26448af860a 0xc1430781c09273 0x275e21589d68c1f 0x18a446288bf0991)) (q (w 0x77c233874f082e 0x132418d88a48c53 0x1d7402b87490c52 0x18a60ef84670e9e) (w 0x188a452c305067d 0xc6c52a84c90a3e 0x1d2452f842d14c6 0x1d3c314868f00ae))) (q (q (w 0x18a63ad81df06be 0x14e2347c50715a1 0x22fe25784cd03f6 0x1d3c3ad868f0c51) (w 0x1c42314c1df06be 0xc1c0798a0f06ee 0x3ce1708891068a 0xdcc30c89150e99)) (q (w 0x10b44ee8a230736 0xd7c30783b101e6 0x18a428a80570e92 0x18a428a83aa81e7) (w 0xc6c23840f381e6 0x11c4285863c8c1f 0x12b456884c9099a 0x14544f181690d5a)))) (q (q (q (w 0x1d3c0ef862901e6 0x179c33b40f386be 0xd7e11984e883bf 0x18a650e8b23089d) (w 0x2c5a31ecb15068d 0x15c3a480f307b2 0x1bcc09188968d1f 0x15c3a483d907ce)) (q (w 0x3cc3ae83dd0e9a 0xde409249158e9e 0x27e6573874a824b 0x2c44448831b0a79) (w 0x10c422784490386 0x1d341ef86f313f2 0x3cc1ec89150e9e 0x1d2c02b874905c2))) (q (q (w 0x28760df844c93f3 0x2f606280bd141d 0x20ee41d8a611209 0x1d24519c08b115d) (w 0x189c4e886ad00ae 0x29563a78757106a 0x12dc220801f087d 0x2ae41db847b1626)) (q (w 0x1d4c2938423128e 0x19a44b388570c3e 0x19dc449898f1446 0x1d443ab83530bce) (w 0x3cc3a783db0e8e 0x251c52a8754928f 0x245441a86270836 0x2b8424449478e9e))))) (q (q (q (q (w 0x29562508b1b090e 0x196c1b5801f0ad1 0x277c0ee8441087e 0x7ac3a28451093e) (w 0x12b423d84810992 0x1c3c3a3833f05ea 0x108c25a874d0a4e 0x12b426447458eaa)) (q (w 0x1d14165843f08a2 0x187c4b38669131e 0x108c42b8a231126 0x10bc4a38a550eaa) (w 0x1d343ac89f90ea6 0x1d2407989150e9e 0x147c58f474580ae 0x2a34338494788d6))) (q (q (w 0x237c14684ef09ba 0x112421084830a7a 0x2bea241c3d9128e 0x120c48a80f307b2) (w 0xd9402b8749067e 0x24543ac874d0e8a 0x2bc2241c74f01e6 0xae246fc5b50b42)) (q (w 0x17ec2414947851a 0x1d343ac874506ca 0x277e27784e08907 0x27441c8867b0d59) (w 0x20d442b86271472 0x120c2178a550eae 0x3cc48a80570e92 0x1d643a283650e9e)))) (q (q (q (w 0xd4c46f44838e9a 0x215c3138a390836 0x1d1c3a88757106a 0x1a7c26748df80ae) (w 0x119c224844b05ca 0x27e41ec8afe93f3 0x3cc1ed843b11be 0x1d341b284830862)) (q (w 0x1d3c48a87450eb2 0x15a246fc0570e92 0x2bc2f48b1305fa 0xe44271801d05a2) (w 0x187c4b386690726 0x108c42b8a231472 0x120c3aa88df0ea6 0xf6c38787470ea2))) (q (q (w 0x1d141b2874f01e6 0x18f2168c74d0eb2 0xb8407983d9061e 0x18a217ec0570e92) (w 0xb4417082fd0862 0xb4217ec0570e92 0x54c1e944838d1e 0xb4407983d906b6)) (q (w 0x18a602b8749068a 0xf4c31482e5147d 0xb4407983d906b6 0x1c42314c0570e92) (w 0x2c74224463d8252 0xd142418431089e 0x1d2c2fd80570e92 0x2c3a17ec62905fa))))))) (q (q (q (q (q (w 0xb2c21f8451096e 0x18f423d83450922 0x189c4b3898f0836 0x108c41a8a231126) (w 0xf4c42582f50eaa 0x3cc1ec874f07a2 0x1d4c16880570e92 0x2852241c75905fa)) (q (w 0x2ac44a544b7861e 0x108c51189670cd2 0x3cc1ec84b70eaa 0x15c3a482d1122a) (w 0x1d6417e8753085e 0x77c55c42d18906 0xbf622b82d083bf 0x1d5c52a84e512a5))) (q (q (w 0xddc41d86ad06ae 0x1d6a0e0c3d90382 0x276c16585070d42 0x1ab40458343068a) (w 0x15c3a4875713a2 0x3cc48a82d107b2 0x70452f44578e9e 0x1d2441a86270836)) (q (w 0xb443a780f300ae 0x7063a682fd122a 0x124425d89470a79 0xd0c0d082f508f6) (w 0x1ab42da808b0b36 0x259c20d89d106a6 0x20d451188750ba2 0x1d1c3a8875710ae)))) (q (q (q (w 0x134c1ec80570e92 0x3cc1ed891505a2 0x10ec56687550e9e 0x245416880f30382) (w 0xcfa0e0c74f0e9a 0xb8c42f42fd8636 0xb2c1c8874b06ee 0x1ab404583450686)) (q (w 0x1d5c22b89d106b6 0x1d3c02b874905a2 0x12b431b847088af 0x215c51c887508ae) (w 0x245416883d90382 0x12f415d41c181e6 0x20942e8841b0a3a 0x215c449883510ea))) (q (q (w 0x226455883d085a3 0x245407983d90606 0x70602b87490382 0xe4a22bc2e1164d) (w 0x47c0ab448386ca 0x28c0e38b10896f 0xd941c844bb814a 0xc7425d853c897b)) (q (w 0xf6404583430636 0x3cc1ef86f302b2 0x1d243a781c1122a 0x7044f9874d00ae) (w 0xc4447544bb8e9e 0x289c1ea80eb09cb 0x1b440ac812302ae 0x12ec02b874902ce))))) (q (q (q (w 0x1d3c0e080f307b2 0x1d243a781c10d0a 0x7040b186f300ae 0x13c445840f38e9e) (w 0xfec4cd80f28383 0xf8434544bb81e6 0x12ec379875d0e9a 0x17ee2b882888977)) (q (w 0x1d2407983ed1055 0xfb4534462980ae 0x15c3a480f30c52 0x1d6225dc4bb09a6) (w 0x12ee07984bb028e 0x18a61d183ed15d5 0x2bea342ca3d01e5 0x244c3ad468b87f2))) (q (q (w 0x3cc25d83f9083e 0x1d643a686850eae 0x150414688208d0b 0x13240ac82170a3e) (w 0xfe4256841f099a 0x2bfa347c0f30976 0x3cc25d86a187f2 0x3cc0a386850d1e)) (w 0xd0b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(16,6494010606654292369548),(24,127558852821160),(25,5679322296978855327616738382716938),(43,70375053058094),(73,53199119357155448965939336),(90,10215804678950112822160356924273177021203743819307332139276236253135757384),(94,1040449725315375251),(103,16616688732438838669006218255830958086),(121,123153893015598),(146,1094495670428213395),(163,16309297198),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,14056995498251604688928),(201,14905419600110310195234),(202,92918531571846),(203,95117554827398),(204,99515601338502),(208,194621209362531),(212,13208413748962376736809),(216,10847144907794660253702),(218,11275657350),(220,1139544862318100653),(222,15680200863405396246536),(224,563016481592803360),(239,61479310120983581664529046252072534082),(240,10994736881380184383498),(241,11544125578),(243,222108463186019),(249,126034501461787381667807244),(270,13577348635934796931113),(274,15089945614031377539106),(290,2312442300355490579888528234397714),(292,12081062034),(293,16241819827),(294,16241811602),(314,101716839432344),(316,16644513944),(317,1441222252657115153),(325,4722789853673566847002),(350,1715941830799261728),(356,1805998431794692162),(360,4722911480553474342944),(362,1058466873409224843),(365,12027664488512367419398),(366,12027736546106405347334),(367,12027736550504451858438),(381,307039356319764441765111152668),(382,15906496710),(383,1486237360290619402),(384,827043686533885362014318616646),(431,134156727894067),(435,316950433269001833483577294880),(438,12470404365078758055954),(439,1094504467595583690),(440,12470512453668838203410),(454,37783396492989189209907250),(498,1139547611231822044),(501,13893189647),(530,194620672491619),(531,194621209395299),(532,175930249535536),(534,15705358563),(535,16242229475),(536,16242262243),(555,127008291610831),(560,13282160193960348811304),(561,1914154643182379078),(562,13282196226605859799080),(568,136355617013990),(577,12618090912057635037206),(589,1783487032405606444),(590,307042076882518956593476288556),(591,1639378441600868396),(597,129207784521883),(603,720662262109593742),(605,138547055804462),(606,12618090912057635037254),(618,1139547611231822043),(619,16175161576),(626,8080606261017878511662),(640,13724918087124272185396),(641,13724936101522781667380),(642,13724936103172250435636),(674,28992077918),(685,14351864145614343323654),(686,209465556017268),(687,14499438098204019736582),(688,14647012050793696149510),(689,14315123789751604543522),(690,963869287847886934),(691,14942159955973048975366),(692,15089733908562725388294),(693,15089887040847405711394),(694,3449143),(695,316950433158352886539915493408),(696,2842939),(697,3547451),(698,4722789871818260430874),(699,3186959),(701,3481873),(702,3186967),(705,3318039),(706,3449113),(707,3186971),(710,3416349),(713,14499591230488700059682),(714,14647165183078376472610),(715,14794739135668052885538),(716,1769969634775728194),(717,3187043),(718,990912328437547147),(719,3186983),(720,3187015),(721,132506923581659),(723,1787984033285210178),(724,2629935),(727,20335034462),(729,3547439),(730,1747451636638875714),(731,3383607),(733,72543813782146313894576150),(735,3547447),(736,136905372827879),(737,2580783),(741,2332724719933924086383570313297926),(743,1035908187906162790),(749,3547457),(750,4722789854223926706202),(751,134156727894099),(752,3285323),(753,3318091),(754,3318099),(755,1824012830304174146),(756,1837523629186285634),(757,1089951383434608754),(761,1080944184179867760),(762,702641815480746012),(764,2892111),(765,1562782060006162458),(766,3481935),(767,3514703),(769,3187027),(771,1116972981198831736),(773,13208413754460270772294),(774,2842967),(775,136355616964811),(777,13893189777),(779,21270183513565901537836806884918157372),(780,3416411),(783,3514715),(784,914318695018381448),(785,1099011914909565142),(786,1053922586415644778),(788,1121529363223503050),(789,4722929496601049923644),(790,1612416766616059942),(792,68725987041312),(795,1139547611231781084),(797,2941263),(798,986402128250658862),(801,206723823435897),(804,3383659),(805,2973999),(807,264948790558054204299589271594),(814,1544791853705740358),(816,38690238422652149052342320),(817,122406174359336165880971270),(818,1139547611231641815),(819,38687840053155602192662542),(820,3416435),(821,35063092006408789468790858),(829,13892722759),(831,38690238458685894813352028),(832,113809588076679),(833,16912490542),(834,119855358132270),(836,12013904018),(837,1139547061408850145),(840,1085497268005249239),(841,14020628948305098670140),(843,139103993348315),(844,136354543141078),(845,12416606354),(846,14698537102),(847,11879637126),(848,1139547061408899297),(849,129206508961931),(850,12654889822963007832090),(853,16644055086),(871,684627416971264024),(888,810746350761476242),(904,113809252540462),(906,80273610948662),(908,80273610948666),(910,927821796849270862),(912,1135006073687965820),(914,981864992377716826),(916,1008886590141939808),(918,15100805277),(920,1843357),(922,14832754830),(924,576527279736619040),(926,1441222253462421533),(928,3579091739246187642912),(1033,134156726853683),(1034,12322934001327489499206),(1035,196819561537603),(1036,196819561537571),(1037,3383655),(1038,123708951281824),(1039,9150621011627119288416),(1040,576512433376854048),(1041,238052857741344),(1042,3449209),(1043,3088705),(1044,136905372786909),(1046,1441214009541132305),(1047,1094503917638443206),(1048,3383599),(1049,1693419988130340967),(1050,27717009502),(1051,309513723986488409139785637902),(1052,70376865300574),(1054,576514084926259232),(1055,3088743),(1056,3383611),(1057,3481959),(1058,1914086473058533414),(1059,16107888769),(1060,4722582681493101133856),(1061,1058466873409683663),(1062,1117024664487215302),(1063,279805884750263087619675389990),(1064,11142297321521979711530),(1065,1441222257086423072),(1066,8855419025868775497821),(1067,28723642462),(1068,1080949679992578107),(1069,123159933796447),(1070,11142315338119512449038),(1072,4612194957624028250150),(1073,9335043363591919747104),(1074,103915862712458),(1075,206716307144801),(1076,3505147113872768081946),(1077,139104396075240),(1078,1139547611231568050),(1079,576527280341049438),(1080,963850593868234838),(1081,2535588437305695620888026249879581),(1082,3514721),(1083,2892097),(1084,97021019827457707991498784),(1085,2744623),(1086,11843386224800560807996),(1087,3383643),(1088,2892123),(1089,3416379),(1090,15033442362),(1091,138553498542176),(1092,123159933100122),(1093,1134987379708313724),(1094,86322065752122),(1095,20771479616325677961960456857401491490),(1096,127008023109834),(1097,28186771550),(1098,16980385952),(1099,120960977592474),(1100,139102919450778),(1101,119861129502799),(1102,1008926173097484383),(1103,3481903),(1104,1445681871819423758),(1105,8264798949191549976654),(1106,15772278982),(1107,8265105195616082903135),(1108,123159665295455),(1109,20771479611372406942638275606601916430),(1110,123159664386094),(1111,15772278926),(1112,66528238600224),(1113,4722614208340162773014),(1114,176475307556886),(1115,1414228693312036890),(1116,139103322202272),(1117,3449175),(1118,3383639),(1119,139104597450925),(1120,4722789847626051534862),(1121,1544761063621574670),(1122,3416445),(1123,123159664386106),(1124,1400652473420890154),(1125,1139547611231699122),(1126,113813010866315),(1127,1094504467595583658),(1128,12654889823513367691290),(1129,9298280537558256320614),(1130,9187528005075795230806),(1131,136355549806721),(1132,16980517040),(1133,16644833409),(1134,16175046832),(1136,138548934582331),(1137,14698102867),(1138,126454307012669),(1139,133051376877629),(1140,138548934582318),(1141,80273610948654),(1142,16175136941),(1143,136905372786914),(1144,38689869442727531560755279),(1145,3481969),(1146,9298167939323382202461),(1147,129206173802669),(1148,127007485706375),(1149,94905289007684416478355482),(1150,3505093064080169771022),(1151,120410080493651),(1152,3449203),(1153,3383667),(1154,118211392684167),(1155,16644513965),(1156,101716705247376),(1157,65891733401726465262149664),(1158,4722929496600915443744),(1159,62265435657320881470578783),(1160,31133344984174526239744014),(1163,3579096218105326739470),(1164,34760565182894980355899406),(1165,123159933730911),(1166,9150679567226556440774),(1167,2028404384168011861222355525255174),(1168,2170465435547780508135207559380998),(1169,1693423836756598869),(1170,78620316352528),(1171,8265127718561686536288),(1172,1396172513025081391),(1173,136347495784491),(1174,1089994268951330911),(1175,123159127515190),(1176,1117015866715603039),(1177,1135030265225117791),(1178,129207784661199),(1179,14020592919508079575100),(1180,16175136971),(1181,13208332681418425950255),(1182,11622025295916046188604),(1183,3837386676579804168214),(1184,129207784136843),(1185,1058466322848465038),(1186,4722636729087212912662),(1188,1139543212648317098),(1190,21542994014),(1191,139104597450972),(1192,173176772771878),(1194,34760122461037210319953946),(1195,13651108582383788974135),(1196,139102919475402),(1197,139102986403957),(1198,3481963),(1199,139104060407989),(1200,3800470670434248310822),(1201,11585073225236054728730),(1202,13355929156954310008879),(1203,3416427),(1204,1400678314561585194),(1205,8265069166818728394847),(1206,139102986403949),(1207,139102985756733),(1208,1950091627960090666),(1209,123159932821562),(1210,16175136877),(1211,1035951074228093023),(1212,1053965472737607775),(1213,1035951073422786655),(1214,4722789871818260496410),(1215,206724628742265),(1216,9298086821201158496334),(1217,12765709902292852490266),(1218,16107307057),(1219,131951059410991),(1220,1693419987928932447),(1221,114852675792884724251983932),(1222,1094495120404332698),(1223,3449191),(1224,123709756620954),(1225,13892804747),(1226,14698561690),(1227,15101296795),(1228,968389382498336903),(1229,15101296797),(1230,15101296783),(1231,120960977551521),(1232,70376865202270),(1233,13893189793),(1234,123709823770826),(1235,3023159),(1236,1914089222441615402),(1237,113813011087505),(1238,1117012568180719711),(1239,119860592631862),(1240,981897978665754648),(1241,616566985867723449839307423776),(1242,119861130412127),(1243,1139540462862180509),(1244,1053959974374162527),(1245,963883579619401744),(1246,117661569376302),(1247,1080981572138434655),(1248,119861129502778),(1249,1035947775424774239),(1250,119861129502766),(1251,981902376712265752),(1252,940872212958198064136441004061),(1253,1080983771698561119),(1254,1053965471932301407),(1255,123159127515182),(1256,12987016787982039646225),(1257,932353985255489675),(1258,3023201),(1259,1094507216374653135),(1260,129207314800838),(1262,1135043461848514770),(1263,1666466560019677234),(1264,576529479901274206),(1265,576514084926357536),(1266,139104597410017),(1267,38689574254288856049926223),(1268,563003285842837578),(1269,139104865886438),(1270,1099011915513651410),(1271,1139544860908822701),(1272,175930249314333),(1274,1441222256012787737),(1275,1693488165703123065),(1277,13356005721448725102666),(1278,109412682498185),(1279,136905372786864),(1280,247615514129579594972783525894),(1281,16174678121),(1282,114852675792889122835365948),(1283,13873392827810083446816),(1284,16175136989),(1285,23287824478),(1286,264948790558054204299589312554),(1287,1040449725517127830),(1288,2454431560583631633385445453561890),(1289,16443138194),(1291,13893157009),(1292,13577380165530571079721),(1293,133604756594739),(1294,1044962120431968425),(1295,111225898279994892219064399),(1296,4722888963654916227154),(1297,27918336094),(1298,4722929486155688968221),(1300,25569525854),(1301,15200693646216236204092),(1302,129206173646947),(1303,100949475365906288218857546),(1304,15906201738),(1305,15772278929),(1306,986392234323968155),(1307,28455207006),(1308,3514711),(1309,4722875442960161013839),(1312,4722911482203815600222),(1313,103911969947680),(1314,238052656283677),(1315,576512433041326102),(1316,4722789869067065245721),(1317,13893189703),(1318,576514084926357529),(1319,13893189767),(1320,129758144356491),(1321,120960977158283),(1323,8560329705974331457735),(1324,15101296673),(1325,12685041810),(1326,1044962122311319758),(1327,129208053055695),(1329,126458200187082),(1330,123617277192007761833295906),(1331,111225898279994891749154864),(1332,1089992070801309903),(1333,129207717552338),(1334,2028456387322359815825276063072266),(1335,1139539913106366621),(1336,119861130453143),(1337,133597307232307),(1338,13097485548602093813766),(1339,282281160218219458583758716934),(1340,123709823361169),(1341,15100780689),(1342,70375052804128),(1343,1085497261159292960),(1344,134156727500883),(1345,134156726722611),(1346,127000640020519),(1347,87971266150423),(1348,15101296793),(1349,1139543212379832464),(1351,136354543132886),(1352,139104396075113),(1353,97318256050320),(1354,3579091739246120534045),(1355,130306893635745),(1356,1139547611097555175),(1357,16174678125),(1358,114856844986737211151712316),(1359,1139543761330290895),(1360,11879669898),(1361,2028466291749552967052931537059858),(1362,1625854446699872322),(1363,277331515939669829995897307180),(1364,2271889873848535090615370251567138),(1365,262474119589653374185372729350),(1366,284758853980834212433132970063),(1367,113813011087375),(1369,1441222257891827744),(1370,576529478088876064),(1371,563016481659904032),(1372,921139219441970303187357958226),(1374,1139547061408858332),(1375,3039579),(1376,66497856865312223794495628),(1377,968389378673074311),(1378,9298276039463637147858),(1380,1693485962854662265),(1383,1094504467595583709),(1385,226507985649696),(1386,15827882929327721644112),(1387,139104060145821),(1388,1666456664415027250),(1389,63475173277808086433841299),(1390,103375480425478231448698887),(1391,13466573562360965169186),(1394,120410080518298),(1396,846853145309238580850876645446),(1397,1089992070801309898),(1398,1090000317541212374),(1399,777500098112323837167787278395),(1400,846849518089057877544720253000),(1401,1441220607819079721),(1402,4722875442960160907296),(1403,4722929484504072847392),(1404,103367400792110192407535695),(1406,213862662848611),(1407,1139547061408899292),(1408,4237577170420660731499775367793933014593404962),(1409,1139539913106604205),(1410,129207784677578),(1411,4722803383716721328160),(1412,11806492736649853009952),(1413,175934545068064),(1414,129207784562827),(1420,1139547611231781083),(1424,15906595026),(1426,127008761372879),(1427,14698537158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2398281,get4 s2398281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2398281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf441cd863d0681 0xfbc181889915d6 0x1d2407984bb0d0a 0x15e079814700ae) (w 0x14c03940f38d06 0x129c1928b03091a 0x142c29d4053883a 0x12ee2b9828880e7)) (q (w 0x15a31ec5bf04d9 0x147c29b46838ab2 0x1d5c342c4ad0992 0x1d3c02b83f90aae) (w 0x15c35580f30d06 0x3ce2ae853080af 0x6222aec1150789 0x1c52341c02d0182))) (q (q (w 0xcf41eb468f823e 0x2c22355c3750742 0x10a2356c3dd10f2 0xa6c29946f3929a) (w 0xb8c1e783468e1f 0x117c44743cf9332 0x484347474588ba 0x86410d85628d1f)) (q (w 0x20ae1ef8a948ea3 0x64a41dc28f056d 0x1c5242fc2190436 0x1a7a43cc00f001a) (w 0x2443c469f8052 0x237e12c853a90f3 0x234625e836511a1 0x244e1ea80c507a1)))) (q (q (q (w 0x220620b88810785 0x1a961b286a515f1 0x18361e4860d0721 0xcda48ac31b0911) (w 0x71c4fe49478bf2 0x1ce24a5c0a3014a 0x110a39cc22108a6 0x51241fc51d107e)) (q (w 0x8205bc143016e 0x1332010c0a9039a 0x45447d495383f6 0x276e1f983d29333) (w 0x137a4f9c98f0881 0x16542f849f9847e 0x1bfc14d89328be3 0x285648d83f507e6))) (q (q (w 0xa4c4a2c5431289 0x28f645a82ba944f 0x139a51fc0f70e51 0x14ba509c4ed1426) (w 0x22d415b4a55892e 0xe8245ac5430526 0xdcc2764a6185d6 0x2a36119823f0fc6)) (q (w 0xdcc273825d09d9 0x2aee0f4891e9563 0xdcc558824909d9 0x2b1e24989329563) (w 0x25aa459c5431165 0x2b2e48d812b0252 0x2b3607b80f50e49 0x112422781c30369))))) (q (q (q (q (w 0x138c41186708387 0x87c11f81c30842 0xddc35c87d502d2 0xd1444e808b011e) (w 0x1f2c2a18a0f06b6 0x216c48d82e10e9a 0x6ac2b346718ece 0x9ac136885f047a)) (q (w 0x176c2df82bb1076 0x1f440ec84810ca6 0x10840b382f50626 0x70c36e8041068e) (w 0x3dc0788acd02aa 0x1d9c3bf867101b2 0x216c48d854305c2 0x1c8c3e6874d0f96))) (q (q (w 0x5a448843138f2a 0xd1403a808b0d72 0x245c35c46718ece 0xd0a411c0750116) (w 0x2b4623889178636 0x88439c8411109d 0x208c56887d308a6 0x6b42a183a70fae)) (q (w 0xc744a544118596 0x208e10f86b90686 0x8fc21084ed0fa9 0x206c13484450466) (w 0x208c15d85d10b6e 0x104436e81671216 0x6b43bf85430736 0x208e33882cb0ece)))) (q (q (q (w 0x2bc11f8a75084d 0x11140ec81d7002a 0x83c109826d04d2 0x174441885b71036) (w 0x213e0d685430576 0x1f2c42d88231235 0xc4e18989770e9a 0x83a411c1670db9)) (q (w 0x170c144490b83b2 0x114426787e08b87 0xa4c0b082b894eb 0x1b7c1bb8ada95c3) (w 0x8cc11f81650fc6 0x2b8437f826911fa 0x16b4418856d0ba2 0x1e043b485430426))) (q (q (w 0x54c03a885b01ea 0x246c04586bb043e 0x23f618984030e9e 0x283c1bb88a50861) (w 0x1f7456dc2e10386 0x1d3c48d88fd035a 0x1c18984030ed2 0x1f8247ec85b01ea)) (q (w 0xe9c2218ad1103e 0x5742e886df1036 0x1e5c2a1884f056a 0xa4c3a781ad0e4e) (w 0x245c2664ad18596 0x2b4410b82210fc2 0x3144bb86ff0742 0x23f40ab80bd023e)))))) (q (q (q (q (q (w 0x1d3c42d891b01ea 0xc4c20187810ed2 0x264c1718728817b 0x2f444e8157068a) (w 0x216c48d83130806 0x23f60b2882c85c7 0x213a568c3070685 0x252a571c21f02ca)) (q (w 0x2b8c35d834300aa 0x246c16582e112ee 0x1e043a787270f2e 0x2f407b8729113a) (w 0x216c17180f10dbe 0xd1418984030ed2 0x15648d80bd113a 0xf5205ec12b124d))) (q (q (w 0xc3c171c48d063e 0xc4e0e781d90fbe 0xa540a083f30fcd 0x1f8c11f8285051a) (w 0x227602a83790176 0x1f7c22784210901 0xf5c17a830f067a 0x174457086ff113a)) (q (w 0x16ac418888312ce 0x87c3c083130422 0x22c04786bb1146 0xc9c02a854300ea) (w 0x1da40d687dd0346 0xc4e02a869d0e9e 0x2f444ec08f11f1 0x1540d687dd0626)))) (q (q (q (w 0x29d2189c7690e9e 0x83c22182170442 0xa242e3889f1086 0xc3c16587df03b2) (w 0xc4c3a78a4f068a 0x48c37f82930216 0x23c47c87dd0f02 0x2a1a2e3c055017a)) (q (w 0x228e109826d00ea 0x1f9a493c8310b6e 0x171c02a84291132 0x3ac188872894eb) (w 0x1540ab834301de 0x29d449385d0950f 0x171c18987690e9e 0xd1454389fc8627))) (q (q (w 0x133c04580a7039a 0x88410f87e10d76 0x171c3a78313042e 0xdd44ca43138f02) (w 0x21c04187290b8f 0x10844ab49fd9152 0xf5c247892d06b6 0xc2453ac8a9131a)) (q (w 0x8440e781d90fbe 0xaec2e888311206 0x1e04497854302ca 0x27f435d821f00ea) (w 0x113c3ee4a878e9e 0x249c27181ad0842 0x24ca493c74f1206 0xa3450a8ae392b6))))) (q (q (q (q (w 0x19f415a84290a36 0x24c411f89270ba2 0xd6c1b983a7125a 0x150c014802b0742) (w 0x5543c0892f1152 0x1d3c4fe86bb043e 0x1541898a870dbe 0x2b841fa86fe924f)) (q (w 0x1d3c10f87810a86 0x29d40ec89cc950f 0x20c4481821115cf 0x1641ea8a870ba2) (w 0x87c493809100b6 0x15403a89fd0d76 0x1e04189892f0e9e 0xa542508932924f))) (q (q (w 0x29d40e782850b76 0x108c3ef8315090e 0x138c21081c312f6 0x9ac2dc88830cd2) (w 0xdcc1cf892d047e 0x25ac06c878106b6 0x24bc45480f701ea 0x220c50a82848b77)) (q (w 0x24b411f826b0b72 0x1d3c4e681d9125e 0xa4415a49fd8f02 0x8d42b3885f0326) (w 0x9ac0d281ab047a 0x194c2ed85bf04da 0x27f455884210902 0xbd418a89cd03b2)))) (q (q (q (w 0x1042dd83d707a6 0x36407b80f512d6 0x1542a1892702ae 0x1d3c39387db0f2e) (w 0x1e04189892f1152 0x217c0eb85668b77 0x176c2b982b50512 0x2584320823d046a)) (q (w 0x19060d68543088a 0x10845468951050d 0xb9c4bd81ad0c82 0x1f6c3cb83a10596) (w 0x24bc454874f0e4e 0xb9c22749278026 0x25460d181ad0fba 0x2404271842104d2))) (q (q (w 0x8fc14385c50ada 0x249c1ad8373125a 0x2b2c0a886ff0526 0x1e042dd810b0246) (w 0x22a43a78055125e 0x28c424343138626 0x192c23f45bb891e 0x192e18f848c8b8b)) (q (w 0x7644e6830905c5 0xfdc4ad42e3839e 0xa4c33486f909c2 0x199c2d587b7051a) (w 0x8fc1718211106e 0x87c1ad8373125a 0xac35a83a102d2 0x1d402a8543010e))))))) (q (q (q (q (q (q (w 0x24bc3a484050f4a 0xc4c20381530ef6 0xa4c1fb86f885c7 0x150c41b86670f6e) (w 0x192c4e64927843e 0xf540b4892703b2 0x20c02d80590d6a 0x1d402a83750e3a)) (q (w 0x1dec3a484050f4a 0xb8c189840702a6 0xb8e0a98055132a 0xb8a325c21f1165) (w 0x3d436742e382aa 0xb8422747a58db6 0x62448885cf124f 0x1c44453818f0022))) (q (q (w 0x23c045808d00ea 0x22c008831302d2 0x23438a808d011e 0x138a388c2e3011e) (w 0x76448187c1145a 0x2c2441b85d1039e 0x1f22453c21f0a86 0x1f1411f88a71132)) (q (w 0xcf41eb835b06f2 0x5a4593876500ea 0x1aac45686b7118e 0x101402a87110252) (w 0x554171808b0626 0x17ac0b1895485c7 0x1c642fa818f1562 0x19044bd46ab8e2a)))) (q (q (q (w 0xe8421082cb05ce 0x255449683731562 0x58c149892f0026 0x1c6c3a4877b0df2) (w 0x1aac1e787ab0f22 0x48c0858313080e 0xb8c02a81570256 0x19061658444879f)) (q (w 0xd1c21087bf034a 0xc3c247842b0326 0x7440eb87c10ace 0x206c14481cf03b2) (w 0x8d411e85d11082 0x255443482b70f8a 0x1bec00981630526 0x21c43a58765118e))) (q (q (w 0x22a438f87930f7a 0x42c091812b079e 0x101402a854302ae 0x1a021e7c2e30626) (w 0xd0a340c8a905c6 0x1a0443846ab8622 0x101402a88a90d56 0x1a061e782e30626)) (q (w 0x17ac136842312d1 0x63c38c8ab103b2 0x173c3128715035a 0xd1c22782f5061e) (w 0xd1e3558189031e 0x59c45a83f50be9 0x6b40a8871907a6 0xd1c170839f0b9e))))) (q (q (q (q (w 0x101407887a501b2 0x23ac07b86ab0e2a 0x50a1a3c0f70d56 0x1ad403487b707ee) (w 0x192c37c828d052a 0x2652202ca27128a 0x8fc496864b86e6 0x1b643bd8167080a)) (q (w 0x1d2438e8acb125e 0x1a0407880f7068e 0x101c02a83cf01b2 0x2652189c2e30626) (w 0xc4c09481570182 0x70a02ac05505c6 0xa6c49e40c185c2 0xb8e2a1899907c2))) (q (q (w 0xc4e29d831f0a71 0x12321a3c14b00a9 0x101617a83cf8922 0x28f2340c2cb109d) (w 0xc4438a47118442 0x2654482834306ea 0xd1c3b484030ece 0x21a633484e0909f)) (q (w 0x1ae2438c5b3041d 0x1b72453c6bb0806 0x1d32456c6df0806 0x1c6245ac74f0806) (w 0x231e482899506ea 0x24144ca83730bd5 0x16dc134823f0b8e 0x231c0ac82bb0ba2)))) (q (q (q (w 0x23ae11f8268918f 0x19c2463c6ab118d 0x1f2c3ca877f0d02 0x1744418820f0306) (w 0x1540ac85430576 0xd40de4681835a 0x15e42b1808108aa 0x157c2ad81d1046a)) (q (w 0x100c3cb87db0f02 0x9a40c180450d02 0x20c42db820f0426 0x36c06f85d10bae) (w 0x5642a187110576 0x8840d6832700aa 0x15fc074826c806b 0x75c03c823d0abe))) (q (q (w 0x21041078213050e 0x4542e888310b6e 0x1e0437f829315c2 0x150c20187970e4e) (w 0x1f2c2088670837b 0x5b40b988a7037a 0x8844638035115a 0xe2c02a8543035a)) (q (w 0xd61a3884f0876 0x26541a1837509c9 0x1d3c20189050e9a 0x1d9a01ac347006a) (w 0xd120dec7690806 0x1a744bb841185c2 0xe6c1a24035806a 0x1f8420187d289cb)))))) (q (q (q (q (q (w 0x19c62d4820e8aff 0x13340ec82171091 0xd0c182831b12f2 0x15fc02a81590a86) (w 0x25dc0d68973006a 0xd645a81bd0822 0xd1c01a84e51329 0x17442db8268806b)) (q (w 0x20c448589cc837b 0x10bc2e881ad0b46 0x85c4d98b0912f6 0x243c26683479262) (w 0xfd449988e1063e 0x101c3bd87b107e6 0x24bc4e781590a86 0xf541ec898d125a))) (q (q (w 0xd448d80550296 0x1334278834689cb 0x24cc37f831f10e6 0x150c1f98a1507ea) (w 0x273c48d805502b2 0x1e041ec892d125e 0x83c0e78ae6868f 0x273c48d88311206)) (q (w 0x15fe49780550296 0x6b4210844b12f5 0x1f82340c4e30346 0xf5c1ad84e5068e) (w 0x52c48d898d07aa 0x9a21a3c03500aa 0x17442db89030d02 0x1540ac85430576)))) (q (q (q (w 0x24bc3c0823f139e 0x2c241468ae289cb 0x19a42e8828509c2 0x83c2d588311106) (w 0x10c44e6895103b2 0x150c185830912d6 0xf2c1ad89cf02b2 0xdcc4968781047e)) (q (w 0x246c02a814b132a 0x82414245ab925e 0x16dc42082690d03 0x1c4614982b70ba2) (w 0x87c35d816f0dfe 0x150c3c0823f0b56 0x24b449789cf02b2 0x1540a5899506e6))) (q (q (w 0x1c4437c45ab9236 0x56410f86b502de 0xb9c185871c8e23 0x68c0d6897b089e) (w 0x108413489cf1236 0x2b4c2db890309c6 0x101c3bd823f0e22 0x5642a183470b56)) (q (w 0x24b41ad892f139e 0x1540a5899506e6 0x214a1a3c0351236 0x2b1c4e6471182b2) (w 0x12441ea848707e6 0xb9c260871d0616 0x25ec225844f08a2 0x108413481a3035a))))) (q (q (q (q (w 0x16dc48188f309c6 0x8fc38885d10bae 0x24bc2a184070ef6 0x26541b9892d06b6) (w 0x88448d80550296 0x1c4601a89cf068e 0x166c27181ad0849 0x16d4481857f1156)) (q (w 0x13dc2e8832d0696 0xae437f856f10e6 0xfcc50a83f51266 0x8fc1ea845107b2) (w 0x1e043d485ab09ca 0x88438887970fb6 0xd6c1b9892d068e 0x150c0a5892f132a))) (q (q (w 0x273c48d805502b2 0x4a42e3432d806a 0xd448d832d068f 0xe8401582ea806b) (w 0xa4015844e85d7 0x139619e85ba865b 0x2c2227bc1d9106d 0x53c01a456f843e)) (q (w 0xfdc1ea403580aa 0x2c07c457f8246 0x8fc1c640f9800a 0x16ae0d687dc871b) (w 0x22a2388c5d1056d 0x216c02a814f0d3a 0x85c2664035806a 0x112a34ec49100ab)))) (q (q (q (w 0x214446a474f88ce 0x212626684c9042e 0xa5e11a82970509 0x213e2a180e11479) (w 0x5d435c89c7043e 0x102401a815902ee 0x213e0b2884e90b7 0x21ce07580ef0e49)) (q (w 0x297a453c72d0069 0x8fc3ea83a9158a 0x23ec14380c50fa2 0x55c08589c1025a) (w 0x20c4420821300ea 0x58415282b90ba2 0x1f6443988a70dfa 0x150c42786dd112a))) (q (q (w 0x216c20489b5006a 0x21ce39a841e909f 0x1ae4453c0350116 0x10244da884f1153) (w 0x87c454484f90b6 0x216c20489b5109e 0x216e4398034909f 0xdbc3e8816109ed)) (q (w 0x27043eb838d0faa 0x22c35c80750752 0x270c42d881d067a 0x1f644da884f035a) (w 0xfec37e831f07f2 0xe362048035083e 0x22ac0e7848d0fa1 0x1d44e0829b106e)))))))) (q (q (q (q (q (q (q (w 0x26d404586b90446 0x56c2e088379396 0x1bf41c689c7075e 0xcf43ec83fb063e) (w 0x22c35c881d07f2 0x213c0d689c310b6 0x107c1ec8409136a 0x178417f433d806a)) (q (w 0x199c240860500ee 0x1f441ca892106e2 0x112c21582cb0842 0x13f422887d5089a) (w 0x146c28e81c109fe 0x22f420487950f9a 0x175441285d10c92 0xdc610f85430576))) (q (q (w 0x272c1c48037111d 0x149423380fd01fe 0x1c8c3e684ef04a6 0x18041ac43898f2a) (w 0x1dc04a888f0b32 0x3fc0198131006e 0xd420783e901fa 0x1e5439187cd1136)) (q (w 0x8d44e040378812 0xe2401b8530812b 0x272a01bc4090a86 0x3f622884670982) (w 0xdc29784ef0a4a 0xa941b887d7012a 0x38445984091136 0x17542c285d3118a)))) (q (q (q (w 0xaec2eb857b11e6 0x3f201bc21f0a86 0xc1402940958a86 0x112c29285070862) (w 0x5dc0b889b5012a 0x13ac3ea4053806a 0xb2c1ca835b09b2 0x14742778451089a)) (q (w 0x8cc20485430a36 0x1f5411f89c0812b 0x14c24883f90c6e 0x22cc20480950fae) (w 0x20942e888bd01c2 0xaec2eb88f30baa 0xd42a18175138e 0x8f44e0405382b2))) (q (q (w 0x22cc02987d9006e 0x1ae44e3821f01c2 0x5c40bb81750dfa 0x6944e1833d02b2) (w 0x213c0d181ad0356 0x10243b38409006a 0x14e44a8034806f 0x2563ea84f10fb1)) (q (w 0x14ca07ec4a30999 0x133c1ec89cb0e8a 0x114427f84fd083e 0x1f342a1851d0a36) (w 0x22543ec87950e46 0x17544628825006a 0xa5410f82b50ba6 0x229c48487d90d72))))) (q (q (q (q (w 0x150c3eb8907112a 0xdc20489b5006a 0x107c01a40ff9382 0x17040ae88368263) (w 0xc7c37e834314c6 0xea44e383fb0632 0x4c41ec89b5006a 0x102407f80530fb2)) (q (w 0x3fe11f8a2680a7 0x134c21883051345 0x20c410981a30896 0x5642a182bb0ba2) (w 0x10240bb86b9043e 0x148c4da8053006a 0x7644e04131806e 0x4c43ea842b0fa2))) (q (q (w 0x68c10885230896 0xaec2e888310426 0x87c01b81590a86 0x14c20481770d72) (w 0x6b43b34131806a 0x20c410981311386 0x1ae410f82bb0ba2 0x14c0ac854302ee)) (q (w 0x1d9a098c409006a 0x4c403b803301c2 0x1bf43ca87230f9a 0x16140ba89c702e2) (w 0x1ae410f82bb0baa 0x14c0ac854302ee 0x5d413c8409006a 0xde01a803700a6)))) (q (q (q (w 0x74c033849503e5 0x23456840538542 0xde4e28037136a 0x1960328067123d) (w 0x19e08780cb0265 0x31c2538a5b0a71 0x43e28384e909ce 0x4c6244831b091d)) (q (w 0x2c340e1839b05d1 0x128c23781e3000a 0x4c4124819f033a 0xc340f141f3818e) (w 0x7cc150c48704f3 0x92434d819f0a4a 0x13a427380c70262 0xc362d5876883e7))) (q (q (w 0x15541a689470835 0xd661848990867b 0x202a1b8c92900ad 0xd3419b43898aae) (w 0xe5611084c0871b 0x15121d7c555143d 0x148e14a83e992e2 0x15ee00680090bd5)) (q (w 0x3c00680090e31 0xf361e683808b33 0x5841f082bd1315 0x10ac22742bd854a) (w 0x1786215844a8b57 0x18061a783570f61 0x20761ee83df0e19 0xca41bc4a10995)))))) (q (q (q (q (q (w 0x18d40d0484f81be 0xbdc19b485b8ad6 0x226e1bb8a6090e7 0x207437e83e70fb1) (w 0x229e4c087b2903b 0x22a636484f10d89 0x1db2456c5070a71 0xbe450048b38846)) (q (w 0x22f62778a80916b 0xad240ec81d11e9 0xaac29c41bd837a 0x10661a68418918f) (w 0x95e130825709d1 0x88447ac4530981 0x241e2d0856291f7 0x138a265c4670995))) (q (q (w 0x1564526490b9202 0x246e17b83c6921f 0x14ea31dc63b087d 0x10c144491f8552) (w 0x76441888410422 0x24be0ec847c925b 0x24c60cd84730061 0x24ce174800706f9)) (q (w 0x140a43dc87b0425 0xc3c1a1493d8cf2 0x221e2ac8886928b 0x251e0b3855914f9) (w 0x21162118845146d 0x12fa2bac1150ae9 0x187c2ae44bf8cbe 0x129c29e495186b6)))) (q (q (q (w 0xfc61f8841e92ab 0x258607580ef0e29 0xda4b4c177083d 0xe7453840378716) (w 0xf3606283cc873b 0x1bc24b5c54d1611 0x151c50246f1801e 0x25ce2a4898a92e3)) (q (w 0x1062241c4090905 0x153c47d44198aaa 0x25de2ac89f491f7 0x3fa478c40b11e1) (w 0x153c52040ff82ba 0x25ee2a389e092f3 0x2b724c0c40b1419 0x155451d498b881a))) (q (q (w 0x24362a6890c931b 0x1a92447c437111d 0x100c35646a58816 0x1836204860c8d5b) (w 0x28423a2c4350e89 0x155c15e4991886a 0x26ce2a98a7e857b 0x12f24e0c553140d)) (q (w 0x101c1c644bd8812 0x10662038418871b 0xcf2415c4031055 0x15342b7433d880e) (w 0x214e2ab88528adf 0x279a4c6c4071319 0x156435649c38816 0x102620488d08d5b))))) (q (q (q (q (w 0x148a468c54d15ed 0x8a415e45238a9a 0x27162068aac857b 0x13a239cc5570e71) (w 0x9c56145138a26 0x20bc2158a56804f 0x273621184409397 0x273e3db834f0d91)) (q (w 0x109a4f0c2d30885 0xb4c3fe49e78c6a 0x11cc22549f58f6e 0x1ff4229881093fb) (w 0xa861508488940b 0x233c1b780611541 0x9961328524940f 0x283635d83510f51))) (q (q (w 0x28463fc84531019 0x28563fa84531005 0x24006800f0c0d 0x1f1427887c8943f) (w 0x28b617b8480944f 0x6e2518c36509b9 0x3c0c741b98a1e 0x62251dc009001a)) (q (w 0x13c44034a41801e 0xf843eb4a4d9016 0x165c2e64a578e16 0x32c06680648b9b) (w 0x139a032c1350266 0x28a44b840cb86e6 0x22f429840cd8a8e 0x187c3468133878a)))) (q (q (q (w 0x9aa09ac857106a 0xba40e148bd847e 0x73c2e1821085d3 0x45445586e5091a) (w 0x1a9c11186d50536 0x11c403a808b0dce 0x1b2c36888910686 0x271c18c831f07f6)) (q (w 0x22ae1ec86dd1362 0xd24b8c29b0da9 0xe8c01a4a7187da 0xd44558a71138e) (w 0xfe437648ab94e2 0x1e92455c0351156 0xad24e3c38b01ee 0x3c36748a19142))) (q (q (w 0x14ea53ac009001a 0x16a415a49ef93de 0x240c545a98422 0x6b43b14a7f801e) (w 0x171442e4a818f5a 0x141c29245c583b2 0x1ea417b87ca950f 0x11941c28aa4951b)) (q (w 0x138c26f82f10376 0x7641078441088a 0x16f4421889f0846 0x8fc13485b90cd2) (w 0x1ec3d945b9835a 0x24fe0d6893e9543 0x2a963af81d90edd 0xd43c0855113c5))))))) (q (q (q (q (q (q (w 0x3c0048728955b 0x21cc3b14ac3801a 0x3c2bd48738ede 0x21c643885448af7) (w 0x6b43fd4ac7835a 0x152451b4acb8eea 0x83c0228aba95a3 0x19c415a4abb8426)) (q (w 0x1104277881295bb 0x15b44c7851904d2 0x73c1074813904a 0x2b9e11e826e95c7) (w 0x1bc09e4af7815a 0x1bec1fb853a95f3 0x1fd257dc7c90f72 0x84c42e876f035a))) (q (q (w 0x2c3e21488049613 0x2c4621483890569 0x21f6214854d10f9 0x2022589c54d0de5) (w 0x92258ac5570aa6 0x71c1184b178016 0xce258dc0a50146 0x17ec1e34b1d85a6)) (q (w 0x8140ff80a48bf7 0x2c7e2ed8976840b 0x2992591c3e30bcd 0x209c15a4a65853e) (w 0x17a2593c51d104f 0x13bc1af4b2987c6 0x13c427f885a86bf 0x6e00d81b090b7)))) (q (q (q (w 0x6c63e28a2713f1 0x11f2044c08911f1 0x119c29248f992ba 0x126e2ca849a93f3) (w 0x2cae24988f915a1 0x123225dc4bb0a89 0x2cbe2518b2d860a 0x13b2598c1c10f89)) (q (w 0x11dc1e34b3386fa 0x18640994b358a66 0xaac2b24133918a 0x11a441b4b378552) (w 0x2cee25784cc9673 0x1ce59b80730ac9 0x158a59bc3850a09 0x464145459f8b3e))) (q (q (w 0x2cfe283853a967b 0x133a5a0c3df160d 0x1a4a46ac7c311aa 0x1a4e46781f30922) (w 0x85422281d9084d 0x15f40748015003a 0x8d411e87510b36 0x6b4134826d11d6)) (q (w 0x2d164bd87c49687 0x1ee424883dd0a65 0x1ee25a3c935099a 0xbd41ad812313d2) (w 0x3bc2dd8a1302ae 0xba40028007010e 0x1a345a2842b168e 0x8843e18217106a))))) (q (q (q (q (w 0x1b6c0ac821f0d6e 0x1efc15b81630df6 0x1eec2ed89771686 0x16fc449898f052a) (w 0x2c4c2a685450b66 0x1ef438f80350f92 0x1df43b2874b0f8e 0x68454d892e968b)) (q (w 0xa5c11f87510b36 0x2d143e081d90a46 0x8844bb87c31686 0x15cc4c78967042e) (w 0x2c4c2ed85b30b7e 0x1ef42a288931446 0x15343a587650e3e 0xd43e4877d052a))) (q (q (w 0xbc42324a9b8f76 0x2aca232c441088a 0x153455a4b458bb6 0x8f457b85dc968f) (w 0x2c4a57bc5450b7e 0x1ef45a381671686 0x15142df85b30e3e 0x15343df8893131e)) (q (w 0x85c11088d49693 0x2d2e110842891ab 0x2c4a5a6c4a30b81 0x1f245a4843b11aa) (w 0x1df401a87bb1536 0x3ca46ac74b0eca 0x2cc40ac841f07b2 0x1f242a687c7144e)))) (q (q (q (w 0x18cc21381a881e7 0x542ad85670ac6 0x83c13681d703a2 0x8f441885b71036) (w 0x22842e8823f046a 0xa542a68429037a 0x3f43e14a27835a 0x3ca54dc2170442)) (q (w 0x10ac2d140f393ae 0x18d40eb856893af 0x109414281ab015a 0x8fc47588bd12c6) (w 0x1c7c3c987c50362 0x3cc4eb89b48363 0x240c0d887bf1626 0x10a42e885b71082))) (q (q (w 0x1c7c46a8a9b144e 0x1f1c23a87930f7a 0x1d943a587c9052a 0x67428940f38efa) (w 0xa140d1823313fa 0x73c0984b31841e 0x6c421580f31662 0x20c42db88411206)) (q (w 0x10a451385d10f7e 0x1ef43c984751536 0xa543a587650e3e 0x3ce3e3877d0f92) (w 0x107a0d8c6710851 0x289e0bb867191ba 0x85c10f8b318d6e 0x6b443087c30362)))))) (q (q (q (q (q (w 0x21863e081d90f92 0x18cc24b81a1125d 0x8f42ad85670ac6 0x24b41428297047e) (w 0x6ac0d288410c92 0xa5421481b10ba2 0x2cc43e14b4983b2 0x2d2410b8221043e)) (q (w 0x1e4c07987c110c2 0x1d2c3b2871f0f7a 0x3ce3be87c911aa 0x116c16dc33305b5) (w 0x17bc2138441088a 0x159c2b485630c66 0x206c13680150ab6 0x8fc11a823d0b6e))) (q (q (w 0x22842e881d703a2 0x2c4c21481b1037a 0x1e4c0d682950a9a 0x11d43e4871f0f7a) (w 0x11ac2b243339536 0x7cc22581e50a12 0x1f142b3842b0326 0x6ac0d2823f047a)) (q (w 0xa5c14480430346 0x1e4c2d481b1050a 0x15343b2871f0f7a 0x10a42e88841052a) (w 0x1a4e21586928acb 0x64c21284f909bd 0x2b42b485670c6a 0x23ac45e81ab034a)))) (q (q (q (w 0x1a4c3e28963047e 0x15940e781d703a2 0x16dc4208903118a 0x1e4c21485d10ba6) (w 0x15343b2871f0f7a 0xccc3df8475052a 0xcce3e487651536 0xc7c190802109a1)) (q (w 0x1adc0bb841f0752 0x85c110821f0f86 0x6c40d68b488043 0xccc3e081d90042) (w 0x1ef43c988d501e6 0x1f243a587650e3e 0x232413440f38efa 0xcce0d282688363))) (q (q (w 0x33a268c1d90f81 0x7440eb81ab034a 0xfa60ec83e889f3 0x33c2b489e70351) (w 0x166c21241a9847a 0x2d0c15a45658ac6 0x16cc2df898f12ee 0x15642a288930bb6)) (q (w 0x218625084cc8d27 0x232610b82210f86 0x1a4a46ac559056a 0x1eec01a871f0f7a) (w 0x20dc3e146938eca 0x1d2c349877c906f 0x1f0425088ce8d27 0x5410a81cf03b2))))) (q (q (q (q (w 0x1f0c0c9858301d2 0x88410d8219046a 0x25dc15a826904da 0x2bdc2ed85b30b7e) (w 0x1df438f87bd0a8a 0xd4079874b0eca 0x15124bbc7bb0ab2 0x25dc3e288eb0b7e)) (q (w 0x156401a87650efa 0x12043e049778f76 0x12c2cd81a111aa 0xa2411a80cf0ea2) (w 0xad410c8209050a 0x151444189670bb6 0x1ef43c984d31446 0xd4079877d0e3e))) (q (q (w 0x6940d587bb0ab2 0xad246ac74b0eca 0x220c2ed82850412 0x1f1411f8a230a8a) (w 0x1d943be897711aa 0x1eec2ac80350e96 0x1f0a349c6930f7e 0x124410b82210996)) (q (w 0x1f040ec847d041e 0x138a46ac4210856 0x10944bbc4df166e 0x158c2b5859b0cf2) (w 0x2a6e215810e93cf 0x219c48783870a05 0x86c2b586791686 0x9a4475827d041e)))) (q (q (q (w 0x16cc2df8825131e 0x15640d685451126 0x1f0a433c28f0522 0x83c11082b11382) (w 0x112a57bc26904fa 0x27de21584e913ee 0x11c24f822110b9 0x27dc3e0848108fa)) (q (w 0x1e4c119827d019e 0xa443de856b0cb6 0x112a589c28f0e3e 0x1eec2ac842b0c86) (w 0x12c33146438f8e 0x1f040ec84810516 0x6845898a470c86 0x6940c985630b36))) (q (q (w 0x209457b81a30356 0x259c2ed85b30b7e 0x134c51185451126 0x1efc14782910ab2) (w 0x1eec34987c710ce 0x1d2c0798527006a 0x1ef438f877d0eca 0x75c59e46438f26)) (q (w 0x13cc058836d0ace 0x288c33484df09c6 0x127c23f44f38bca 0x159c0b3804b10a6) (w 0x76414580ad01d2 0x166c32d84f3084a 0x64c2b1856b0b06 0x16fc47583330356))))))))) (q (q (q (q (q (q (q (q (w 0x151452389670bb6 0x190c3e2823f1446 0x1c7c3de879310ce 0x3cc293874b0eca) (w 0xa443dd8559006a 0x1f1c3be8693051e 0x23ec4d3826889e7 0xffc59f4583835a)) (q (w 0x190c47587c48c87 0xd40d685450b7e 0x1bec14687bb0ab2 0xfdc4b6465b8526) (w 0x46402587b908fe 0x2cc4ef8afa8cc7 0xa2c3318567022e 0x19e44bb842503b2))) (q (q (w 0x64c2b1856b0b36 0x16fc47581ab034a 0x288c2a289670cd2 0x196c32187c5047e) (w 0x149c38f87bd0f26 0xa343dd8559006a 0xa4c37d828f0522 0x1df434984f30a2a)) (q (w 0x13ce079874b0eca 0x85c2288453106d 0x5400e82130886 0x190e24a892e8887) (w 0x124422884c10f85 0x10ac467844b1292 0x109427a84de8cb7 0x33a331c6330326)))) (q (q (q (w 0x31c1244693802a 0x6a4221826c8f73 0x74441885b71036 0xad456e85d103ae) (w 0x1ef43c987c11192 0x6a60d685530e3e 0x87c35b81771129 0x6a4221c1d915ba)) (q (w 0x13420d4c1ad0aa6 0x6c60de81b11192 0x154c0d8823f0351 0x29e435b41a9835a) (w 0x296415d44d1843e 0x134410788310ba2 0xff40d6855304fa 0x13460d482930df6))) (q (q (w 0x124425085830f85 0x25a435b45838a7a 0x1f040ec820f043e 0x9a42de889f0b06) (w 0xa4c37d83fd09a2 0x6a60d681a9051a 0x9b43e1845f0d25 0x16dc41289490a32)) (q (w 0x73c0eb81d109de 0x2b7427485d10baa 0x232421582b51142 0x154c38f87bd0f26) (w 0x134611f87c50466 0x154c26884430f81 0x13cc3e381a90f7e 0x1df43b2874b01e6))))) (q (q (q (q (w 0x232441389f68887 0xcc417f44d18aa6 0x17dc0d08481077e 0xa242b385690c66) (w 0x2104324892d106a 0x8fc15a85a90ba2 0x4441444331847a 0x1cc32986fb0ae6)) (q (w 0x12bc234892f07f2 0x68426684cf0922 0x1d443e180cf0b36 0xcc410b82210432) (w 0x69427c84d10f82 0x1f1422181a30356 0x1e4c119823f046a 0x1efc2a9871f0f7a))) (q (q (w 0x3cc27987c70352 0x1ce3be87650e96 0x159c331865b0f89 0x2b40e781d703a2) (w 0x23cc1358287050a 0x175c2db88411206 0x1f0446482b50ba2 0x1efc38f87bd0f26)) (q (w 0x6940d581a30352 0x22520d4c5530362 0x174415b81b182b2 0x6a40ec82851082) (w 0x13cc3e3855300e6 0x1df43b2874b01e6 0x6a61fe899a80e7 0x1df403982930df6)))) (q (q (q (w 0x1bea039c4f301e6 0xa341498b3f07fa 0x13460ba88948887 0xcc42c1ca9b0f81) (w 0x2b740d681ab0f7e 0xcc63b2871f0f26 0x111422d85ef05b5 0x1efc06785690882)) (q (w 0x228413688d501be 0xcc40eb81d109f2 0x8cc11e88cb0842 0x1d9438f87bd0f26) (w 0x192440d85b71062 0x37e15a85d1106a 0x6b40ec85830f7d 0x37c0de828505b7))) (q (q (w 0xad42e888410eca 0xcc6548844081bf 0x108446a87bf085a 0x13e4256884888b7) (w 0x1e4c11988cb08b6 0x116e3e1871f0f7a 0x116c14282db04d1 0x16dc420881b0c92)) (q (w 0x6c415985d11062 0x134436d80df0aae 0x3cc3b2877d0886 0x1d2c03984f30042) (w 0x13ec1de836c81bf 0x182421284df09c6 0x159c2b489e70c66 0x2b40ec81d703a2)))))) (q (q (q (q (q (w 0x20d445e8963050a 0x6942db88411206 0x6f42e881ad0356 0x1bea0dec23f056a) (w 0x1f0216dc2930e62 0x6b40ec87bf169a 0x16dc42088eb050a 0x1f0c0d882b30ba2)) (q (w 0x1ef43c981bd0aae 0x8428a85270e3e 0xb6c3b2823f0e96 0x3cc3be80df0f8a) (w 0x1232010c07309e6 0x1332039c1f503fe 0x76414240df8962 0x6f603680a481e7))) (q (q (w 0xb6e1ec828d0a81 0x127a1b6c07b066d 0x259c24043bd95be 0x1192212c4231446) (w 0x2342221c56b0c8e 0xbdc4b2445b8442 0x5fe0bf841e88cb 0x13ce0ec85c310b9)) (q (w 0x13e638484f10e19 0x1f5a27dc07b0421 0x133a2c1c81107ba 0x11b43b845a988d2) (w 0x173415345bd90f2 0x170e169893a854f 0x132e10181fb0995 0x180435a834d0d85)))) (q (q (q (w 0x17de1ee862a8b9b 0x1806236822d099d 0x29fa304c2211041 0x141c311462b801a) (w 0x196e2538b2c8c67 0xc2331c1ad1181 0x8b43784693837e 0x8843f046b78456)) (q (w 0x87c03d86668e3f 0x1df61108a668e97 0x10663be89d50831 0x1ae23ddc2f71305) (w 0x202a3dfc6c907ba 0x19523e0c707054a 0x270c3cd47c78ab6 0x156a413c2c30f2a))) (q (q (w 0xcac1e383c30166 0x2c72059c07f00fa 0x1772195c1ad10f6 0x45437c48378466) (w 0x10d428b48498f4e 0x82c14448678872 0x82e2ec85c90572 0x50a0dec22b0379)) (q (w 0x1bc09f487b80da 0x21ee155887a9143 0x502460c0d50211 0x200a464c0d50552) (w 0xaac45648d59256 0x88453e49038952 0x8b42d4492b8aa6 0x18262ab86088b53))))) (q (q (q (q (w 0x46a4b2c23f0bb9 0x1aa208dc5610b12 0x10522b0c16302d2 0x172c1e245898692) (w 0x6b44f045cb878e 0x25de2ac851c92db 0x260e3d784930f61 0x9ce139846b0a49)) (q (w 0x269e15582a90b31 0x1be24eac3f70a79 0xd9427149df82c6 0x8ac36349e1847e) (w 0x20141ee87d093ef 0x45c08c856694cf 0x29fe1a48a0094f3 0x18aa56ec4ad0b81))) (q (q (w 0x27320fac1c903ea 0x3c5994adf835a 0x7644014af78de2 0x6d44fe4afb8f1a) (w 0x1c2c4cc87d693fb 0x26663c688031022 0x2c4e3c481d90ffd 0x1b9a58ec68d12e5)) (q (w 0xb4c3fb4b2d82ce 0x1e9c03d86b89663 0x2cdc1118212966f 0x1e12111c7d30d72) (w 0x260c2994b3d889a 0x128415049838f6e 0x202c4bd88069687 0xb86170884c9693)))) (q (q (q (w 0x2d3e3c781d91009 0x29025a4cb491011 0x2682006c00d0012 0x14a425f4a4188a2) (w 0x114c4bc898d106a 0xd3436c44bf869a 0x2d464b987d28a53 0x192a556caad0f19)) (q (w 0x1ec3da4b538256 0x2a843624b558d8e 0x7360e6803e9543 0x23d24e3c0f1138d) (w 0x15442c448f58a9e 0x6e60cf81b88b13 0x216a553c437154d 0x10dc24d485b830e))) (q (q (w 0x127621b849c8937 0x33a1dec4370779 0x152c2fb40cf830a 0x2d5e2a589e28bef) (w 0x2ca5acc5510829 0x56c03240b38816 0x56e2ab8b0080cb 0x246a203c4070b11)) (q (w 0x10e442d45898816 0x21f614a887c90b7 0x9ea3bec5570ef9 0x154c53e491b8aa6) (w 0x19862a4866094fb 0x17da06fc22b01bd 0x155c20c44038806 0x172e20585ca8833))))))) (q (q (q (q (q (q (w 0x1ec43d688a71065 0x20ce1c080268bef 0x18aa47ac8f50fa5 0x45438241f983f2) (w 0x2c0624987de8c57 0x1bda5adc1150e19 0x28125aec77f07c2 0x1f3a5afc9a112f6)) (q (w 0x28425b0c703022a 0x1bb2508c9a116be 0x28445a44b5f89e2 0xa1c541855c9423) (w 0x29aa541c84110fe 0xdcc1e84a6b86e6 0x2d8e1f087a69693 0x23d63e788f50fad))) (q (q (w 0x4c25b2c1150b11 0x59c36a4b678316 0x1cbc3cd888e96d3 0x49e0938ae4911f) (w 0x42229fc4910a7d 0x4f25b5c0d102f2 0xfdc1e94b6d82f2 0x2dc61ef89e296df)) (q (w 0x138a5b9c94d04f5 0x23325bac185030e 0xe0453048cd80c2 0x25240fb81b896ef) (w 0x183c19f41b99686 0x25240fb8b4296f3 0x97612e88de96f7 0x1eb2320c81b0c81)))) (q (q (q (w 0x31427648df85ee 0x59c3534b7d8186 0x58c2fa4b7f82d2 0x27bc156853a8beb) (w 0x3ca5c0c50707de 0xb942174b838466 0x1418789430b76 0x2a8427b86c485cb)) (q (w 0x250e3c58801101e 0x1d643ae88e90381 0x84c03d88a891d3 0x20c447485f70a36) (w 0xaec2ea88250ba2 0x1eb22fbc9850a86 0x20ca5c2c7cf0816 0x129c4f24833800e))) (q (q (w 0x1f4c20587b0970f 0x2e2e20586b89713 0x256453840b0129 0x229e1d1839d13b9) (w 0x16725c6c3a313b9 0xc6c575459d8256 0x1fe447281c0971f 0xe8c4f54b918ffa)) (q (w 0x2e5618f84709727 0x294a5cbcb930069 0xa944584a538256 0x1f6420587b69733) (w 0x1a8e04686a29737 0xdcc1cd84311099 0x179c0e98192909b 0x1ae25cec7910f5e))))) (q (q (q (q (w 0x2e725cfc40b06a2 0x60c205892309ea 0x84c10782231542 0x117422f88670a36) (w 0x88e5c485430a3a 0x1d263a4840b0e99 0x1bf23a6cb8b0d69 0x1232205c6f90816)) (q (w 0x1a7c2664aa1839e 0x224449384110636 0x249e25184708d3f 0xb825c5c3051122) (w 0x26ca170c4310d3e 0x1a7e448831b02b2 0x2de45c6c39b1719 0xe8c34f842d172e))) (q (q (w 0x224234fc035083e 0x19fa5bccb950632 0x4a44ca467f8a86 0x11a41178197173b) (w 0xc6c1858939099a 0x5dc0e1839b07a2 0x2e8601a8431083e 0x24625d1c9b30ee9)) (q (w 0x5dc0ac894316aa 0x24663c68803006a 0xc6c5d189b30eb6 0x113c0d1814b07aa) (w 0x107c0ac8ba105ce 0x113e01a8aff0862 0x1dbc35784f70ebd 0x5dc0ac87770e86)))) (q (q (q (w 0x2e443fd44f7806a 0x113c307899e9287 0x13da227c035083e 0x1d8c357874300f6) (w 0x265227bc03502ee 0x21364268b558296 0x5642fb81ad11d1 0x17de01a817702e2)) (q (w 0x17dc3ad8acb1231 0x5c40ac84f71286 0x22c227bc84d006a 0x5c40ac8a4d0f82) (w 0x2a5c55e45f7806a 0xd420f844f09ee 0x113c1b98b54889f 0x2e62227c035083e))) (q (q (w 0x26ca04acb9b012a 0xd420f8159095a 0x68c111874889ef 0x20c411484310896) (w 0x11444c48b850ba2 0x20b42ea88250a3a 0x102c04a84f71712 0x5dc3a6815902e2)) (q (w 0x107c22789ad0a86 0x21745ae4223806a 0x27c42e88831166e 0x1f440a3840b07c2) (w 0x124410b853307c2 0xa9401a89b3099e 0x147422885d3118a 0x2e6c4f885d5104a)))))) (q (q (q (q (q (w 0x290a27bc5430816 0x12b44a7853d09de 0x5dc0b8815909ee 0x2d8a27bc035083e) (w 0x150c2618533173e 0x1d24249888e8e93 0x8a415284fd09fe 0x2bf423d47498e9a)) (q (w 0xed61c383b50b6a 0x11ea000c001109d 0x1941df811314ee 0x1ebc1da80670002) (w 0x2e7c3c8871b0f4e 0x14ec248828d0986 0x13bc3a48b9b13ca 0x146c433845f08ba))) (q (q (w 0x161447989890a3a 0x19242c688c5104a 0x17442e985d50bae 0x13dc5c48229105a) (w 0x26c43a6822309a6 0x113c4d789ad0816 0x107c0ac817102ee 0x19601a83a50a86)) (q (w 0x202c3e0815d0381 0x1e3a033c8070dce 0x5843534113854a 0xed625189b28447) (w 0x107c01a814b06b1 0x1bda1dfc065006a 0x113e38684f9156e 0x254562839b105d)))) (q (q (q (w 0x2e145c38095935a 0x146c4c4845109de 0x23f42ea88250a3a 0x102c3a683b51712) (w 0x107c0ac817102ee 0xe944d880650a86 0x1961df89ad006a 0x262422880951709)) (q (w 0x27c42ea88250a3a 0xe944d8854302ba 0x2565cd89ad006a 0xefe2a188270f21) (w 0x13de3a289730e5d 0xefc27b89b31711 0x22c427f84fd063e 0xf642e988c50a66))) (q (q (w 0x1754412851d054a 0xfec205815d13e2 0x26b42a183f91736 0xd41d288ab14e2) (w 0xed45c443bf80ca 0x26b40ae83bf012a 0x102c1fc83a51156 0x194538803507f6)) (q (w 0x19454789b480cb 0x10343db4065806a 0xed620e8034812b 0xefe0ae81650d51) (w 0x23c0c681990a25 0xddc1cd89d30682 0x224421688a713ba 0x2340ab440b806a))))) (q (q (q (q (w 0xed418c840a89ef 0x5644f8440b80ca 0xd41fc840a8b1b 0x1aa6032869f0817) (w 0x1fda3a2c14f0821 0x27223a4c7711252 0x1f3c3fa8703054a 0x13a411987490e72)) (q (w 0x2314412851b09de 0x17442e985d50b6e 0x10b40a389850576 0x1942a186a90e8a) (w 0x107c0bb817102b2 0x2812354c0350816 0x1754412851d0e8a 0x1b2434f880b105a))) (q (q (w 0x56403285430d52 0xd4205841f02ee 0x21044cc875a8d3f 0x2044385858d0ba2) (w 0x102c20f81710d3e 0xddc124469f806a 0x139c27486a984b2 0x107c3a2842d0a76)) (q (w 0x2354107474d806a 0x1d34277851b1596 0x17442ea8831104a 0x2e5c0a389850576) (w 0x5640bb869f0e8a 0xd42a1840b083e 0xaf43ea440b80ca 0x13c44548a4d1002)))) (q (q (q (w 0x114c33f44f989f2 0x1f0438287030926 0x13e627c890d054a 0x183e032860f1345) (w 0x183c2fb873911d1 0x5640b882e11722 0x17de2058065006a 0x183e4d5808b1295)) (q (w 0xc8430783bf09f1 0x1ce227cc8ab07b2 0x202c3fe875d02ba 0xfec45584f90e1a) (w 0xe941708b790632 0x19401a85f7083e 0xb8423844f98816 0x202446285330922))) (q (q (w 0xa942c682bd0ba6 0x5dc3858a570d8e 0x19401a854302e2 0x200c40887d70816) (w 0xb8c3c642bd89f2 0x202438584930eb6 0xaf420f8b7907f6 0x13e43eb88111006)) (q (w 0xd0215ec065006a 0x9ec03a85d10c82 0x150c3ab81ad1222 0xc6c55e42e38ee2) (w 0x1b0c3fb842305c6 0x5dc0ac88070ffe 0x64a171c035083e 0x248c27a85e700a6)))))))) (q (q (q (q (q (q (w 0x1fe43a9845d08be 0x1c0c3cc872b0d7e 0x146c4c488670a3a 0xaec2e985d5104a) (w 0x1d52029c543130a 0x14e02987f50e72 0x36c11b84551241 0x28f410782690882)) (q (w 0x1fec56580010846 0x2034375870b0d8e 0x1cec3d087f11006 0x16dc40d85850eea) (w 0x1754029875b1062 0xb8c4c282bb0ba2 0x5c40bb82e1172e 0xfe420f83a502b2))) (q (q (w 0x102c03280350a86 0x88c3654001857a 0x1b0c0b286e680a7 0x1d6c0b2891081b7) (w 0x88e37586c70ff6 0x20c42e883bf0575 0x261424681cf0422 0x1cb44558b79063e)) (q (w 0x1d4045814f083e 0x51c2a183050686 0xaf60328035074a 0x2e44474873900cd) (w 0xfec5bc83bf089e 0x19401a868b1156 0x22c448899d057a 0xe9403283050686)))) (q (q (q (w 0x88c3ba4067806a 0x1d444883a500ce 0xd418283430116 0xd02000c00100ca) (w 0xf441ea839b0292 0xd418183ed083e 0x82000c00100ca 0x19e0008065806e)) (q (w 0xfb400086990069 0x63a000c03500ce 0xa22033c42d113a 0x63c5b341499092) (w 0xaf609582d48447 0x1be204ac0950f91 0x1eca16ac6fb081a 0x2512170c7c5081a))) (q (q (w 0xe8c4da42e3829e 0xca1a0c001006a 0x1754070892d0b0a 0x1b643bd89b90ba2) (w 0x1eac3c8871b0ec6 0x103410f83090572 0x25401089bd054a 0xe8c1ea82d51376)) (q (w 0x42a1814b076a 0x5dc0ba817102b2 0x1d8a019c341006a 0x1b6a04ac765081a) (w 0x821a0c6d9081a 0xd401b83d18746 0x52c44b40378002 0xce0198037076a))))) (q (q (q (q (w 0x97c2608451150d 0x8a42eb8b8111e6 0x12b414689bf056e 0x2cfc4da89bb0922) (w 0x150c1da83a30c6e 0xd40bb817102b2 0x232a0a5c0330002 0x244c0338b8104b2)) (q (w 0x194171859d0606 0x52c1da83a3167e 0xd40b880010066 0x38407f877a8067) (w 0xb8404a8021081a 0x41d182d50682 0xcc01a817502e2 0x41da83a314d2))) (q (q (w 0x601b8033006a 0x4019c3ed083d 0x1e22000c037006a 0xb145554035847e) (w 0x14e1df8052806f 0x19636a815d0ded 0x2562a785471015 0x20143db85890fb1)) (q (w 0x52e5ad87d881ff 0x174407f854d056d 0xa242e488410c3e 0xb865a887d085ab) (w 0xb8e2a385491011 0xd063d481690d69 0x1b021dac1690d71 0x231459a43bf82d2)))) (q (q (q (w 0x2acc2e885d310fe 0x15341fd884905aa 0x1ebc3db87a7052a 0xb5600083d90f52) (w 0xfec36c815d0df1 0x1712205c7a9074a 0xa6c2fd440d8442 0x1c2a227c001022a)) (q (w 0x113a27cc0011342 0xa044b9444f85ee 0x187c346847f0b12 0x2b4442b883512ba) (w 0x150e00084930a92 0x18ba2c2c1670dc9 0x16360008417168a 0x1a52170c29505c1))) (q (q (w 0x1f4c170834d15aa 0x282c2ae42e18002 0x441b81348b6f 0x175e18f8ace826b) (w 0x2a0a2fbc1150269 0x2acc48685d109de 0x183e000854d0536 0x4ca320c001168d)) (q (w 0x44684133916e 0x120453983c28cff 0x210417b81d901e6 0x1a56000864910fe) (w 0x1aea1dfc3bf0fbd 0x1a665bf86df02ca 0x1edc4e7836d0d91 0x16bc10a436d8002)))))) (q (q (q (q (q (w 0x4ca2d7c001035a 0x4ce2e885d31082 0x23722e9c42113b9 0x260a34fc31900e6) (w 0xa5409a46b5852a 0x150e17b85428d73 0x14c230bc0010c2d 0x56a1afc28706be)) (q (w 0x1cbc3ff8803080e 0xb8c29984370fbe 0x17de14d85f68d83 0xc02099c0010265) (w 0x64c3e785e3059e 0x124424c84ff159e 0x56c29985310696 0x176c46285ff15e6))) (q (q (w 0xf642a28a2310ae 0x1c8c3e6879508ea 0xb8c00082950f4e 0x113a0adc7d70fa6) (w 0xc063ff87071626 0xd2e4b986950d19 0xb5224cc22100ad 0x45409942d58816)) (q (w 0x85c14a84f90852 0xf6450488dd08a2 0x124c315440b8a9a 0x884588887d0266) (w 0x15c2058301052a 0xb541d1854d07b2 0x4ce000840f0bae 0x1b7437e815d0c81)))) (q (q (q (w 0x4ce1fd83a50266 0x1c1c0ae81150c1d 0x88437942d58dce 0x1534180c00100ae) (w 0x1a441d282d50817 0x1bf40ae8ab485ab 0xf6418f82d50dba 0x4099854d074a)) (q (w 0x2904264413387f6 0x13e600087b505ab 0xf6427c8a290d69 0x4cc2eb8887063e) (w 0x217458744f98002 0x3c40ab805700ea 0x42c2f1c00102da 0x151435c85db0b66))) (q (q (w 0x10041ec8001110e 0x237410b83b10bae 0x216c240460f8266 0xbdc0ec821b1012) (w 0x1b042f18493092e 0x16cc08585310a66 0x259c46288750bb6 0x151441386b9052a)) (q (w 0x10ec4438a2310ae 0x13e4307800100ae 0xec42eb840107b2 0xb543eb44978266) (w 0x1f2c17084f98002 0xc7c1ec84970f4e 0x125e09985d7110e 0x1b6435a81670321))))) (q (q (q (w 0x64600088870f52 0x1f7a2f1cb010fc1 0x2cb21a5c7e10696 0x16362c68695163a) (w 0xd3411081670d59 0xd2c2c687ff0dca 0xb843e5434b852a 0xb841a5805685c3)) (q (w 0x125c1d388290322 0x4cc44383d90bae 0x11c435a41918002 0x44438a23118a) (w 0x1f842a187de85c3 0x1ffc25f87f48697 0xd2e1a589c30002 0x202440182950c2d))) (q (w 0xd2e44384710696 0x13a404180870319 0x14c408584ef02ae 0x23140ac83b506be) (w 0xa5451189e31106 0xddc170834b0f96 0x10b44ee835b073a 0xc6c001110e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95),(1,14794586003383372562438),(4,98967590600839),(6,98967590600871),(7,98967590600851),(8,657604719695413264),(13,10847144907794660253719),(16,1753174),(19,118211594018951),(24,127558852821160),(25,15101288608),(26,1080927140004159539),(27,32040297801453765893636102),(41,85772108693537),(42,16175169585),(43,770094),(50,85772107989025),(51,1053967121267179658),(57,129206173704365),(68,127007485730951),(73,53199119357155448965939336),(74,138554572284025),(89,64640729236572871077548868048787881999),(90,10215804678950112822160356924273177021203743819307332139276236253135757384),(91,8117414157133615882380),(94,1008926723457204320),(96,1040455773166624902),(101,1099011914909573335),(102,4612231017210527318076),(103,2028404386284037923462673126735878),(109,1080947483117223969),(111,16174653585),(121,11585037196439035723823),(124,117657945956491),(126,16175161520),(127,856730678146176996341057290266),(135,1139547611231772898),(137,138542559215645),(141,163425615864559321056148537350),(146,1094495670428213395),(147,120410080518283),(152,15772434602),(153,5111768926989545437754709089689659),(154,601677549331022881359477039130),(163,16309297198),(164,777492238729148972721857060906),(165,9298140883638609731611),(173,41210997089148330819258708022822387771),(191,123709823328401),(196,91819019944070),(197,94018043199622),(198,23021416411160016378658795429449848041024168624187),(199,124804368777350),(200,5111768928802934167176652851748923),(201,14905419600110310195234),(202,92918531571846),(203,95117554827398),(204,99515601338502),(208,194621209362531),(212,16980385949),(216,16980385825),(218,11275657350),(220,9335169527061703123170),(222,8892109854235006476430),(224,563016481592803360),(225,127008761233542),(230,128103306305670),(239,61479310120983581664529046252072534082),(240,10994736881380184383498),(241,11544125578),(243,222108463186019),(249,1121530463943221474),(250,128105185681579),(252,130304208887976),(258,1067448230181216398),(261,1059715361468388210511072935951),(270,13577348635934796931113),(273,129202415288454),(274,15089945614031377539106),(290,2312442300355490579888528234397714),(292,12081062034),(293,16241819827),(294,16241811602),(299,133605830893749),(302,139102986346675),(306,1121523863249158325),(313,1121530463137374361),(314,101716839432344),(316,129206240772267),(317,1441222252657115153),(325,4722789853673566847002),(331,11585118260682304167978),(336,129758144512172),(339,2515266397298923014271456770277404),(350,129207382007947),(356,1805998431794692162),(360,4722911480553474342944),(362,1085497261159293022),(365,1139544861981777981),(366,12027736546106405347334),(367,12027736550504451858438),(369,136355549028477),(370,8929282597998270988423),(372,1040455773099507846),(373,8486470663288824971407),(381,307039356319764441765111152668),(382,15906496710),(383,1486237360290619402),(384,70377133711419),(390,1035951066040360999),(393,16980541628),(405,2089320948200596116642836349575182),(406,127008760782983),(408,108208195993507317894889510),(409,1396146124410445865),(414,4169401053257889218574),(416,1008919575892967457),(419,14698602643),(428,129207717552282),(435,316950433269001833483577294880),(438,827020116169976890161529176111),(439,1094504467595583690),(440,1396172515642368050),(452,138554572284028),(454,12322934001327489499150),(458,13577380161132188991535),(462,14631461015),(471,13577312604388730871887),(478,37480832969646964994277410),(479,1053965467771551777),(486,133055739748507),(487,129206173646957),(488,16711950422),(498,1139547611231822044),(500,38689574254271261716135983),(501,13893189647),(504,123709756276893),(513,563013731606028348),(514,129204025663563),(515,12987052816778924777545),(516,4243165518152533065754),(517,8389533755),(518,34156139382759041467277326),(520,127008023109774),(524,34156139337732942140399648),(530,38689869460746878073782314),(531,194621209395299),(532,175930249535536),(534,15705358563),(535,16242229475),(536,16242262243),(545,487304290122605574901487157182466651111458),(551,309517351981630540618521722909),(555,127008291610831),(557,4612194976866287083552),(560,13282160193960348811304),(561,1914154643182379078),(562,109411771653779054783848495),(568,136355617013990),(577,1540294300586926102),(588,7584071729),(589,33853944816827836330737698),(590,37480722275689317920161836),(591,1639378441600868396),(597,129207784521883),(603,720662262109593742),(605,4722789854223926640666),(606,1540294300586926150),(613,1121528813870096557),(616,16980385945),(618,1139547611231822043),(619,16175161576),(626,8670987641972084301962),(633,32340979549718945017839630),(635,932333094131908747),(636,9150670557827136749658),(637,11142189231282564972561),(640,13724918087124272185396),(641,13724936101522781667380),(642,13724936103172250435636),(649,9298276039463032750258),(657,563001634427650090),(660,7600743167640612773912),(671,1139544860908814445),(674,28992077918),(685,14351864145614343323654),(686,104575551798932480008347677),(687,14499438098204019736582),(688,85771571437601),(689,14315123789751604543522),(690,262474119626695491017844785186),(691,14942159955973048975366),(692,15089733908562725388294),(693,15089887040847405711394),(694,3449143),(695,11806479189566281744401),(696,2842939),(697,3547451),(698,38689094629935189449990173),(699,3186959),(701,1089970077414260850),(702,3186967),(703,139102919409821),(705,9298276025712023183453),(706,1053925882802741281),(707,3186971),(708,12765628834750780792858),(713,14499591230488700059682),(714,14647165183078376472610),(715,14794739135668052885538),(716,98967590600762),(717,3187043),(718,120960977592459),(719,10884029392041627942946),(720,3187015),(721,132506923581659),(723,1787984033285210178),(724,132506654679185),(725,1094503917571063974),(727,4722830383870988599310),(729,3547439),(730,1747451636638875714),(731,38689094629935189986861085),(732,19940752691209069401735408180678549551),(733,129207784521866),(734,9187527986388124172342),(735,3547447),(736,136905372827879),(737,108202661326189092844003375),(738,32644945066125572801159182),(739,120410952908947),(741,57491443542417847953778846112267059206),(742,1080977169931051089),(743,1035908187906162790),(745,1135043461848383587),(747,133606435250397),(749,3547457),(750,4722789854223926706202),(751,134156727894099),(752,1094503917638443174),(753,8855491120847081283680),(754,3318099),(755,1824012830304174146),(756,1837523629186285634),(757,1089951383434608754),(760,12212194965348715659298),(761,1080944184179867760),(762,5756041752418271895585),(763,73446966471072129072193565),(764,2892111),(765,232760536037143348928926007322),(766,3481935),(767,3514703),(768,136905372278929),(769,3187027),(771,1116972981198831736),(772,508958438966288416),(773,13208413754460270772294),(774,3357699279667662995482),(777,13893189777),(779,2596457948433337581060219975884860),(780,3416411),(783,3514715),(784,914318695018381448),(785,1099011914909565142),(786,1053922586415644778),(788,1121529363223503050),(790,1612416766616059942),(792,68725987041312),(793,9335174031210079535318),(795,1139547611231781084),(797,1508763056686776390),(798,238047958712342),(800,8389091360),(801,109411956121223638827786285),(804,3383659),(805,133605361377434),(807,264948790558054204299589271594),(813,139103993192618),(814,1544791853705740358),(816,4612194984015461744688),(817,38689426680315922522431502),(818,1139547611231641815),(819,38687840053155602192662542),(820,3416435),(821,35063092006408789468790858),(824,132506252083360),(829,13892722759),(831,68723436552224),(832,94902890714777104454901799),(833,116009685147786),(834,139104932995292),(836,12013904018),(837,1139547061408850145),(839,86322065752118),(841,1044962122311016615),(842,8377236837509392865375709563412527),(843,139103993348315),(844,123155504037921),(845,12416606354),(846,16174129201),(847,132506923540653),(848,1139547061408899297),(849,15772278923),(850,34760417753075173089165338),(852,1094492921112535219),(853,120410415939723),(859,1085466478256726161),(871,684627416971264024),(888,98968060395688),(903,114852675792881974466011165),(904,226507985748000),(906,80273610948662),(908,80273610948666),(910,927821796849270862),(911,1080987062314082351),(912,1135006073687965820),(914,981864992377716826),(916,1008886590141939808),(918,15100805277),(920,1843357),(922,14832754830),(924,544997684231397408),(926,1441222253462421533),(928,3579091739246187642912),(932,11438062316061844717615),(933,38688541083473598684069905),(935,1121528813870399654),(936,14315123789751940145186),(958,13577312604388260962351),(978,5608490317826732245016),(988,14161445043),(989,104576695564622343550132250),(991,9298140877039728304144),(995,13466420430076284846086),(1033,1042418960044743255793500348454),(1034,12322934001327489499206),(1035,196819561537603),(1036,196819561537571),(1038,1135030266030686301),(1039,9150621011627119288416),(1040,576512433376854048),(1041,981868288160776225),(1042,3449209),(1044,136905372786909),(1045,436899195593818141),(1047,1094503917638443206),(1049,1089990971020664967),(1050,27717009502),(1052,70376865300574),(1053,1441222253462593568),(1054,576514084926259232),(1055,4722911475606074474534),(1057,3481959),(1058,38689869460746878073749542),(1059,16107888769),(1061,1058466873409683663),(1064,11142297321521979711530),(1065,175929444130848),(1066,8855419025868775497821),(1067,28723642462),(1068,1080949679992578107),(1069,37783396502000237560561704),(1070,11142315338119512449038),(1071,14905419600110645796898),(1072,139104396075184),(1073,9335043363591919747104),(1074,103915862712458),(1075,206716776947813),(1076,1878064824006098994),(1077,139104396075240),(1078,1139547611231568050),(1079,576527280341049438),(1080,4722789847626051567654),(1081,827014676003563426205791600654),(1082,3514721),(1083,2892097),(1084,98967590600758),(1085,76472675437228434505547921),(1087,3383643),(1088,316941969976585272188058812448),(1089,3416379),(1090,15033442362),(1091,16913268865),(1092,123159933100122),(1093,1134987379708313724),(1094,86322065752122),(1096,127008023109834),(1097,28186771550),(1098,16980385952),(1100,139102919450778),(1101,73450730012249808406995078),(1102,15503843463),(1103,3481903),(1104,8117288054694580748433),(1105,767614104159968363109610283046),(1106,15772278982),(1110,1139547611231781052),(1111,15772278926),(1113,1035891143395270710),(1114,2028466291749516073564784185065478),(1116,139103322202272),(1117,3449175),(1118,1396179110363324438),(1119,139104597450925),(1120,55617266144289887205113992),(1121,1544761063621574670),(1122,3416445),(1123,1139544861982433437),(1124,76472675473257231524511897),(1125,1139547611231699122),(1126,13892935819),(1127,1094504467595583658),(1129,9298280537558256320614),(1131,136355549806721),(1132,16980517040),(1133,16644833409),(1134,16175046832),(1135,8486430074260350001227),(1136,138548934582331),(1137,14698102867),(1138,126454307012669),(1139,133051376877629),(1141,1396179110363324454),(1142,16175136941),(1143,136905372786914),(1144,4722884453457749270607),(1145,3481969),(1146,911198831170329092483483123760),(1147,129206173802669),(1148,1914089222441812010),(1149,13577348635934797389871),(1151,120410080493651),(1152,3449203),(1153,9335174031210683146397),(1154,118211392684167),(1155,12064621012759039246370),(1156,101716705247376),(1157,1896078671618916402),(1159,53332622934041),(1161,120960977551507),(1162,129207784530090),(1163,15906496654),(1165,1441218404366417937),(1166,9150679567226556440774),(1167,1139544860908757149),(1168,2170465435547780508135207559380998),(1170,78620316352528),(1171,136355617005798),(1173,544997683627417632),(1175,13355929156955920621615),(1176,1117024664487215277),(1177,981902380672598215),(1178,129207784661199),(1179,14020592919508079575100),(1180,16175136971),(1181,13208332681418425950255),(1182,15053101674829869383732),(1183,3837386676579804241942),(1184,129207784136843),(1186,129207314800782),(1187,53332622573593),(1188,1139543212648317098),(1189,7342524800849396482188),(1190,21542994014),(1191,139104597450972),(1192,129665079103057033033113629),(1193,132506990387373),(1194,139103993299132),(1195,13651108582383788974135),(1196,139102919475402),(1197,139102986403957),(1198,3481963),(1199,139104060407989),(1200,84122774093878),(1201,11585073225236054728730),(1202,38689869402176441069002778),(1203,3416427),(1204,15101296785),(1205,1441220604195110944),(1206,108202698242195238399959087),(1207,139102985756733),(1208,684615866930929688),(1209,14020088508102268911676),(1210,16175136877),(1211,206716307046497),(1212,544999334170386526),(1213,68727597850718),(1214,4722789871818260496410),(1215,206724628742265),(1216,32342381650910976496230442),(1218,16107307057),(1219,131951059410991),(1221,12619077196526933065735),(1222,62128917282895),(1223,3449191),(1224,299613227610234528381664591906),(1225,13892804747),(1226,14698561690),(1227,15101296795),(1229,15101296797),(1230,15101296783),(1231,120960977551521),(1232,70376865202270),(1234,123709823770826),(1235,1139514620849135674),(1236,1914089222441615402),(1243,1139540462862180509),(1248,1693529397925978144),(1249,4722848418613416312911),(1250,34760602292582301121044559),(1251,118207634554904),(1253,8966176093294126874830),(1254,13208386729564038815782),(1256,12987016787982039646225),(1258,1139540462795194525),(1259,1094507216374653147),(1260,129207314800838),(1261,139102919475354),(1262,1135043461848514770),(1263,927827291655487521),(1264,111829881506892948957519927),(1265,576514084926357536),(1266,139104597410017),(1267,4125806661722910743014263376384913609589063714),(1268,563003285842837578),(1269,139104865886438),(1270,1099011915513651410),(1271,139104597278893),(1272,175930249314333),(1273,1896072624640639014),(1274,9298194954321929101383),(1275,9150670525388523765776),(1276,1121530463808970936),(1277,13356005721448725102666),(1278,9150666051479267508358),(1279,136905372786864),(1280,247615514129579594972783525894),(1281,16174678121),(1283,1094504467595583665),(1284,16175136989),(1286,8265069165717538734161),(1287,1040449725517127830),(1288,623996742129952887596410413150),(1289,133605831098514),(1290,9150639029324163661929),(1291,13893157009),(1292,13577380165530571079721),(1293,133604756594739),(1294,1044962120431968425),(1295,1116991675178483832),(1296,4722888963654916227154),(1297,27918336094),(1298,4722929486155688968221),(1299,132506252083345),(1301,15200693646216236204092),(1302,13355924648408021327914),(1303,100949475365906288218857546),(1304,13651113095330339184727),(1305,15772278929),(1306,986392234323968155),(1307,28455207006),(1308,3514711),(1309,124806650757288),(1311,8265109701964690702432),(1312,128101695561822),(1314,238052656283677),(1315,576512433041326102),(1316,4722789869067065245721),(1317,13893189703),(1319,13893189767),(1320,129758144356491),(1321,14765744267),(1322,114852675792886373519163437),(1324,15101296673),(1325,12685041810),(1326,1044962122311319758),(1327,129208053055695),(1328,8486470663288824971398),(1329,126458200187082),(1330,15089999657227509891106),(1331,9298212975316300472413),(1332,1089992070801309903),(1333,1094503917168582871),(1334,2028456387322359815825276063072266),(1335,1139539913106366621),(1338,810742502202212376),(1340,122407096840672632358789126),(1341,15100780689),(1342,66526762106912),(1343,16617317566374386972368890591663177734),(1344,1035941169227751463),(1345,68626344792006845190309010120823250970),(1346,127000640020519),(1348,15101296793),(1349,1139543212379832464),(1350,8265123242997524987979),(1352,139104396075113),(1353,97318256050320),(1354,3579091739246120534045),(1356,1139547611097555175),(1357,1139547611231772903),(1358,114856844986737211151712316),(1359,1139543761330290895),(1360,129758144315435),(1361,2028466291749552967052931537059858),(1362,128646484713515),(1363,33853944816845430396043308),(1364,2271889873848535090615370251567138),(1366,1117015859064684576),(1367,113813011087375),(1368,1094498968963571858),(1369,1441222257891827744),(1372,921139219441970303187357958226),(1373,3367548648892260790728930442054176270729756678),(1374,1139547061408858332),(1375,3039579),(1376,66497856865312223794495628),(1377,1008905284121591904),(1378,9298276039463637147858),(1379,38689426680315922522431530),(1380,1693485962854662265),(1381,1117019159478525991),(1382,981902926401323098),(1383,1094504467595583709),(1384,233104854622302),(1385,226507985649696),(1387,139104060145821),(1388,1666456664415027250),(1389,8523364149783218512006),(1390,139104932995303),(1391,108203104088588605979025455),(1392,11806492700365230940177),(1393,1360181098931675174),(1394,120410080518298),(1395,11437247068317056942099),(1396,846853145309238580850876645446),(1397,1089992070801309898),(1398,1090000317541212374),(1399,777500098112323837167787278395),(1400,846849518089057877544720253000),(1402,4722875442960160907296),(1403,73450582451812417672675496),(1404,6936696433977169445009),(1405,1117021358501781547),(1407,1139547061408899292),(1409,1139539913106604205),(1410,129207784677578),(1411,4722803383716721328160),(1412,91282533492991351870316558),(1413,175934545068064),(1414,129207784562827),(1415,11807051242930184871984),(1416,11807051246225632747568),(1417,1080992560945946667),(1418,16644964481),(1419,12081062027),(1420,1139547611231781083),(1421,8855211862487154671756),(1423,238050777464857),(1424,15906595026),(1425,122408351372412926619615298),(1426,127008761372879),(1427,576527279736717360),(1428,123315045737123898500644930),(1429,4612194984015730294826),(1430,1080947480969617441),(1431,132506923425962),(1432,8855473044873370263623),(1433,8966135553199758000274),(1435,8043708236831480209423),(1436,9335137998015349260457),(1437,139104395591853),(1438,1044943976342011962),(1439,1139547611231649980),(1440,38689205319406831364472861),(1441,1139543212648317100),(1444,1094495670428688586),(1445,1441220607819079727),(1446,136905372819687),(1447,1135035757279698987),(1449,133605361377419),(1451,563003286044246048),(1452,12987052816779059101776),(1455,9297843626821280489496),(1456,8486484144393913065499),(1458,104576031414278396255363101),(1460,83569393745953),(1461,55616380669045303061651592),(1462,56825306493165181198278796),(1463,1139531116342124698),(1464,4722803383716653826077),(1465,576512432504307729),(1466,203417369329699),(1467,599232500292500697545736077446),(1469,1139543212648317117),(1470,133605830647955),(1473,11585361481450796834863),(1475,139104597401825),(1477,1117025214511374543),(1478,9298253512118980239559),(1479,1090001416717295830),(1481,1139543212312764631),(1482,136355616964829),(1486,14698561683)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2398281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c04383770445 0x42c1a0815705d6 0x221c1ec813513c6 0x3c400082950f52) (w 0x21bc3f042e182da 0x1232175c0010fba 0x20c0f2834b83c6 0x101c0ab86c3154e)) (q (w 0x42c0b484fd0a66 0x100c3ce88c510ea 0x288c42b813513c6 0xbac0008475131a) (w 0x1f9209ac295110e 0x11c409a8809131a 0xec41ec816d01e2 0xec418c831f05c2))) (q (q (w 0x4d4238815a826b 0xc7c20083d9031a 0x2e0a09ac1910266 0x18bc02b84e90ae6) (w 0x59c1b3841709de 0x1b643d7815b852a 0x63600088870f52 0x8cc1e1857101e5)) (q (w 0x13bc27384e906b6 0xbdc34a868d0a62 0xb8600087df052a 0x1b9427785df1385) (w 0xa54000890f0806 0x221c02b842d05c2 0x644000842d031a 0xf640998135074e)))) (q (q (q (w 0x1f2c0ad87d0831b 0x221c1ec818d0dba 0x10b409a83a70266 0x18ba0adc0010322) (w 0x59c0c6c417163e 0x43d486d9052a 0x85c563876885c3 0x123446e8057039e)) (q (w 0x253458842eb8002 0xbac3f080570442 0x444387dd052a 0x73c56386d285d7) (w 0x1b8c46e848d042e 0x2634596435f8002 0x18c40b3805706be 0xbac00083a707b2))) (q (q (w 0xf6444383a705c2 0xc640c8813502b6 0x1f2a0adc133063e 0xf640ad86dd121e) (w 0x409a83a70266 0x1e9c1a687d28267 0x56e17b89fa826b 0x1754541882512fd)) (q (w 0x154c0ae82b70ba2 0x1c343ec83d911c2 0x204437680010296 0x4cc1d183a507f6) (w 0x416a88108323 0xb544c6880a85ab 0xf643f388870f6e 0xb560c88133063e))))) (q (q (q (q (w 0xb541d3890f0dd9 0x64409987e707b2 0x157438241338002 0x288c30c80011386) (w 0x441a41918002 0xb862c287de85ab 0x17ea175cb650dfd 0x2a340ec81150526)) (q (w 0xd7e00087df0dfe 0xd9e00085b70dfd 0xad21dac1630df9 0x27dc37844038442) (w 0x13b4277850b0a2e 0x1144234844709ce 0xe8446e89eb0992 0x277c0c8834f06b6))) (q (q (w 0x278c43a867d082a 0xc7c46d8857106a 0x3c41ec805706be 0x409983f90762) (w 0xd7e2eb8b948323 0xc7c1af819109f1 0x64609983f911b6 0x6421afc649125d)) (q (w 0x1ea20c8c13307fe 0xfe430c87df05d6 0x4cc00083d91446 0x26340b1870685d7) (w 0x101e00089e313be 0x1c143ff82211055 0xf6420382ea892f 0x1772175c191162a)))) (q (q (q (w 0xa4c1ad89791436 0x1f841b387dd022a 0x458a87e50dfe 0xf6417585d7080e) (w 0x4cc1fc8191162a 0x1f4c24c8a9485d7 0xfe417587cb0dfa 0x40c8813307b2)) (q (w 0x15a0c8c13307fe 0x2a3408a85fb03b2 0x41d187df0dfe 0x232c35484e685d7) (w 0x141c18985c1085a 0xd9e0c8831f0266 0x189c2b986950291 0x2cb20a4c1d90c5e))) (q (q (w 0x10544ef8407869a 0x12660008559082e 0x126402b8149092d 0xa3417583a706ce) (w 0x4cc0c885070626 0x2a0a0a4c00107b2 0x22240c642eb822a 0xf6437e815f031b)) (q (w 0x141c189828d0f96 0xe9c36e83a30266 0x6321b3c0010322 0x141c189828d07b2) (w 0x1b7437e815f0266 0xe8c0a487cb074e 0x4cc1ff80010322 0x13ac4a885c88293)))))) (q (q (q (q (q (w 0x2b0c0e782590512 0x21ac236848d11ee 0x408a828d0a0e 0x57c42382b682bf) (w 0x4540ae8a830ba2 0x141c1d186df0dfe 0x57e000828d074e 0x1740ab81590e81)) (q (w 0xe7411781e30106 0x85c51d825909d6 0x11b4243848d11ee 0xa34283886b10c2) (w 0x4175405d8002 0x8840b38740831b 0x15c0c686cb0e0e 0x57c02e84990c4e))) (q (q (w 0x414683a70a0e 0xc7c18c836700bb 0x4cc0a485070626 0x4cc1ff819107b2) (w 0x15342a988108267 0x452285448293 0xe94032415f8dee 0x4cc3c7840102be)) (q (w 0x15343ec415f8292 0x10041d1815e831b 0x8ac116859882bf 0x1e345208a088323) (w 0x57c1fd8001110e 0x1e1a175c8290266 0x27741ad877b1386 0x10b409983d90292)))) (q (q (q (w 0x2d5a175c2eb06cf 0x2da21cec7810002 0xf641ce8401874e 0x4cc1d187810f1e) (w 0x4cc3bf82eb073b 0x14b450c885a85d7 0x23cc4ae868d02b6 0xf0c151861d10fe)) (q (w 0x424982f70c2e 0x194443a8b58892f 0x56a24cc001069a 0xfec3c084990ba6) (w 0x1e243c6849706b6 0xf643bd87870f1e 0x1ffa0adc1490876 0x4cc0ad4497869a))) (q (q (w 0x125a0adc2eb02be 0x419d833905ee 0x12662f187e6892f 0x15c24984010831) (w 0x1e1c3c787890f02 0x56c1d180010ef6 0x1dfc175813307b2 0x4cc3bf83670266)) (q (w 0xbae2a6838882b7 0x57a0adc39d02b5 0x85c571415f87f6 0xc6418f88dd091a) (w 0xd9c4c6878886cf 0x1dec1ec8057035a 0x16cc00087850f02 0x175c099875f0a8a))))) (q (q (q (q (w 0x40af888702b6 0x1fdc0d6877082b7 0x108422889f282bf 0xd9c24384c90b5a) (w 0x56a1b3c319063e 0x58c556438987f2 0xffc37b439d8f02 0x2c7a1cec3d9073a)) (q (w 0xc4c36a862f051a 0x58c1ec83a7082e 0x221400087810dee 0x56c1ce83ff0a0e) (w 0x13b20adc1330712 0x277c3d443898466 0x1c1c0b187e0873b 0x1066000897c8803))) (q (q (w 0xe4225fc46d0991 0x420d43918002 0x105e00084168837 0xf121e3c001078d) (w 0x41e143c58002 0x105600084148787 0xe621cbc001072d 0x41c943998002)) (q (w 0xf2600083c88727 0xce219bc001066d 0x419a43398002 0xcee000833a866b) (w 0x274227cc00113c5 0x44bd452d8002 0x15c60008a468a87 0x20e22c2c0011491)))) (q (q (q (w 0x42a2458d8002 0x16de00088928a8b 0x215a2e4c0011445 0x451b45d38002) (w 0xa2e000828a8baf 0x15a2efc00115d1 0x432740578002 0x183e0008af08bc7)) (q (w 0xdc2315c0011079 0x429143718002 0x15d600085748a47 0x21122aec0010ab9) (w 0x4510462f8002 0x193e00089468c93 0x2c1a348c0011529 0x44bc46958002))) (q (q (w 0x1ab600088728d53 0x1772066c0010199 0x42fd45dd8002 0x1ad60008a7c8bf7) (w 0x2caa35cc00115a1 0x41f446c18002 0x1986000866087d3 0x208222dc00108b5)) (q (w 0x45a046f18002 0x109600084248de7 0x198a37cc00110e1 0x419546638002) (w 0x12ee00084ba8657 0x182237dc0011255 0x44b246098002 0x1d060008a108e47))))))) (q (q (q (q (q (q (w 0x26823a2c00110dd 0x4512474d8002 0x1d560008b728ea7 0xb423abc00115e9) (w 0x45b842d18002 0x1d7600088628eb7 0x203a000c0011101 0x170453147658a9a)) (q (w 0xfe43424795863e 0x9d23b2c7650f43 0x119c4fc84cf038a 0x24fa13ac4a3085a) (w 0x27d43bb87fd01c2 0x51c2a687c90dda 0x1ece1f283a90746 0x1eca3e0ca39072d))) (q (q (w 0x1324216845114be 0x13ac27382750b82 0x1f2213ac3a90746 0x19741c847b38a9a) (w 0x153432ec9f50ffa 0x135c52f84510f66 0x1f1621083a3085a 0xbdc0c6899707a9)) (q (w 0xe4c308895d08f6 0x1bb43bb87b701c2 0x2422308c54d100a 0x18441a1841f013a) (w 0x12c418d84cf0f66 0x119c4fc842b0922 0xe8c21087c50b82 0x9d41ad83e50752)))) (q (q (q (w 0x1a240bb822e813b 0xc6c49c84cd08da 0x107c4cf841f018e 0x274311827509d2) (w 0x15343bb409d8746 0x18462a686ec84eb 0x1dda344c54d0ff9 0x193445d839701c2)) (q (w 0x76421082cb08fa 0x6fc0a3844b089a 0x2014376878f0e42 0xea41d1854d0f66) (w 0x12441f284cf0a12 0x23b404e851f0992 0xe5a0dfc09d0a3e 0x1ddc07081ad1186))) (q (q (w 0x8b40a386c900f6 0x1bb439087b713ea 0x85c2a687b30d12 0x24e426484b114c6) (w 0x51e1d483a3099e 0x42c0a588e30721 0x23842d684f31176 0x20145a7878f0422)) (q (w 0xf940df814688fb 0x135c04e851f0a12 0x2bda04ec09d0a3e 0xcea0a3c6230a12) (w 0x1eda0dfc2d30c76 0x1cc26643e58a9a 0x2743b24073894a 0x85c23e8056813b))))) (q (q (q (q (w 0x2a4c03d848d0a9a 0x153434482d30d92 0x6b41b3447d80ae 0x37c0a3842d04ea) (w 0x11b41f2805708fa 0x1a2446e84c914c6 0xc641fd831f0b82 0xe8c04e87650f66)) (q (w 0x1e120a3c09d07da 0x51a13ac7030536 0x4fa04ec09d07f2 0x12bc4a9436780d2) (w 0x17040ff89fe88fb 0x64c14782b483ff 0x6ac0e881d70ace 0x16cc1098211034a))) (q (q (w 0x72c2bd44a58bb6 0x25c1548b6b099e 0xffc068813f0282 0x97c5b544b19676) (w 0x5040368097055e 0x2a722bdc0d1027e 0x12c4407857b07b2 0x88440382d50d1a)) (q (w 0x151425282170562 0x2ac08f815700ea 0x156439b879f0fde 0x1b143ac878b0ee6) (w 0x1ba40b1870902d2 0x17aa258c15902ce 0x189a2bdc0870106 0x28a31dc41505aa)))) (q (q (q (w 0x17ac01c868980de 0x12c42bd81570242 0x58c38481690d8a 0x12c60ac81670dd2) (w 0x28a080c1010145 0x15ec2f580690206 0x1b1425880eb01de 0x58c0b486e90e12)) (q (w 0x18ea258c15902ce 0xff420f45eb8aa2 0x12c41fc87e28c77 0x5841fd87088e43) (w 0x1cde36284b10fc6 0x1d962a285db0851 0x15343c587590442 0x2c9a3b9c721101e))) (q (q (w 0x1334264821708a2 0xa941d4880d063e 0x1c24390880f0a9a 0x1f8c3b9880714f6) (w 0x1722152c7370962 0x4140544721918a 0x1f8a082c06f027e 0x56415284b1083e)) (q (w 0x8845138806854b 0x12c43f182170eb2 0xa9437481650d8a 0x1744214878a8e6f) (w 0x203a3b9c54d05aa 0x1f8c0ac87730c76 0x1ba40ae87090962 0x4fa152c737054a)))))) (q (q (q (q (q (w 0x11ca258c0690242 0x2c2c05b4473833a 0xa2a2bdc2a50af6 0x15ec05246e983b2) (w 0x1d622bdc16f00de 0x85c2bd86c50eaa 0xf6415b82bb11ce 0xb542e882a509f2)) (q (w 0x1c262a9875c8af7 0xf22388c2d50e21 0x106239bc4e3157e 0xd941e4475986ca) (w 0x7ec10080a88ebb 0x135c2188a5c8153 0x1e7e39888868ee7 0x1e7c0a5c14b0f1d))) (q (q (w 0x94c49047c58606 0x138c02b81a701ba 0x1104240848309ba 0x210c4ae88bb1202) (w 0x183430e861b05b2 0xd9421187c50792 0x24e40c6845111a6 0xbd41828303100a)) (q (w 0xe8c3d984b5028e 0x221c0a483a90c22 0x69e17587f30f46 0x8bc292819d0a21) (w 0x119c0ff89ff1212 0x10744b481a714c6 0x5241d1814709a6 0x1e520d3c2eb110e)))) (q (q (q (w 0xe8c0d3841f0632 0x69e44382eb0292 0x17044fa814b0811 0xf641f6831f031a) (w 0x5241d187b3028e 0x69c3cf888705d6 0x7f404f822e8813 0x1324266832508da)) (q (w 0x221c1758149083e 0x2714314818c813f 0x27c24884a3100a 0x1ecc0a384d30ffa) (w 0x10240d383e50746 0x27e44382eb0292 0x134c04f84670ee5 0x5241d182eb028e))) (q (q (w 0x127a04fc1a7110e 0x7ac02284098f8e 0x259c4c5847b0902 0x18fc31c85ff1472) (w 0x197421f81bf06d2 0x201421184c908a2 0x1e8c39f84b5028e 0x27d43fe82f507ca)) (q (w 0xbac04f831b0b82 0x221c0a483a30f66 0x52c35241bf834e 0x1ff40df8aed031a) (w 0x27c17a831b0b82 0x134c3cf81a707ca 0x5241d187b3028e 0x27e2a6888705d6))))) (q (q (q (q (w 0x1f820a3c5591585 0x51a0a4c5590aae 0x16e43b4414788fa 0x1e5c3ee87df0fc6) (w 0x8ba0a5c5590fb6 0x22fc117418d88fa 0x1334264851f08da 0xe8c0a4809f095a)) (q (w 0x27ac1fc8a8a834f 0x27c0d388db162a 0x6fe2ac87dc834f 0x1f7a0f5c557100d) (w 0x257c0a3422f8ab2 0x1f8a0a3c09f0a7a 0x154c50f42eb8ab2 0xab412e84e886d3))) (q (q (w 0x4dc2598a5300ce 0x2c642838b3f170e 0xf544898aeb083e 0x69c58a814907de) (w 0xdfa09bc303013e 0xfcc4ac891309aa 0x4dc181809f034e 0x6540cc8368826f)) (q (w 0x293c2ce8913032e 0xc0c09b88db07de 0xfe44d24137813e 0xf9646d8199813e) (w 0x69c1f28add14c5 0x6640a443e5813e 0x3742ad419987ca 0x120c339807700f2)))) (q (q (q (w 0x16cc45d8ab90422 0x178c329864d070e 0x1de1b284dd0902 0x76c06e801d0811) (w 0x120424184bd03a6 0x19bc4ae8a3908f6 0x6342a040798cda 0x2364264851f08da)) (q (w 0x66206ec09f095a 0x27ac58a418d860a 0xc6406e43e5813e 0x10760cc83e501bb) (w 0x261403c8b1300ed 0x1e74399852700ae 0x7ac21187ff0d86 0x1f4c3fb86e70ffe))) (q (q (w 0xc6c31b841d0f86 0x69c04f8319031a 0x154c0cc82f5026e 0x1de1f283a90aae) (w 0xf9403b80dd0291 0x2b740a440778332 0x1e603b809f11b6 0xc6458a8a8b013d)) (q (w 0x1e2206ec0770332 0x155c38343e58aae 0xd9408a860c883b 0x12ce2ab87d288db) (w 0xf94236899b0839 0x147c22482cb0042 0x18dc29b843103d6 0x63456e831b0966)))))))) (q (q (q (q (q (q (q (w 0x1dc03c80dd0632 0x69c09b819905ea 0x155c3734077813e 0x3762ab87c280f3) (w 0x51a09bc96900ed 0x524300809f095a 0x4de09b88db00ee 0x4dc03b83190c25)) (q (w 0x1dc2ac87a880ef 0x28b40ec8056826f 0x4dc21f863912ce 0xdac1e441478846) (w 0x195432c855b14f2 0x60c0ee81d5093e 0x18e430f8967145a 0x1cda0c6c2f70c7e))) (q (q (w 0x10220ccc36b0486 0x16220d3c1dd03aa 0x187c0eac28905b6 0x28b432986510ae6) (w 0xbdc2938199034e 0x24041c384dc85b7 0x28b41b0864d1302 0x45c2ad81a70b6a)) (q (w 0x63440c82db0232 0x51c15f82cf05ae 0x12d404f8527086e 0x51e21181370292) (w 0xee455c83870cd5 0x63623d864d1202 0x7520d3c5590fb5 0x6620eac11903ba)))) (q (q (q (w 0x6341e14199822e 0x19e42f483610792 0xb3c0ea81990ad2 0x2064220843f003e) (w 0x15cc4c7861f102e 0x11ec329864d0ca2 0x1324228851f028e 0x27c2938423095a)) (q (w 0x69c46d85150292 0x253a00fc13705ee 0xbac28386230266 0x1dc04f8889003e) (w 0x15a00fc14911b6 0x135425a85150296 0x10b40df822f003e 0x7e04f88db0292))) (q (q (w 0x13ac005805d06f9 0x222412c81e3085e 0x14e4156848d090e 0xffc18c83f30d3e) (w 0x21ac342851f07b2 0x1dc04f801f0942 0x2b74442814911b6 0x7e0a488db013e)) (q (w 0x17600f86a1013d 0x7c02e87a1013d 0x27c21d89ea80bb 0x7c02e84d3013a) (w 0x4de2a987fa8267 0x4dc234847d06d1 0x7c269809d0266 0x27c02e853d12be))))) (q (q (q (q (w 0xfe404f84ad0992 0x1dc202ec01f013e 0xea403c80e10aae 0x7c58a83a301ba) (w 0x7641f2409d80ba 0x1b0a099c05d00ae 0x155c4b4898709f6 0xe4c30a85b30266)) (q (w 0xe8c06e8365013a 0x7c02e8b1507f2 0xaca04ec057013e 0x22540ac8b3f051a) (w 0x7c58a809f07f2 0x176c4b4805d130e 0x1244210847b0ca6 0x2740f586370c66))) (q (q (w 0x17458a83f90746 0xbdc1d9809f003e 0xa34279409d80ae 0xf5459f83e50216) (w 0x25a44c383a315d6 0x7c58a809f07f2 0x262c2ad413380ba 0x127c45d85ff0caa)) (q (w 0x43408885ad0b62 0x13cc2e2885d03ca 0x27c29383e5055a 0x7c58a83a301ba) (w 0x17420e879d0e66 0x266c4af853d051a 0x1ec09982f50636 0x1b0c04e84b3130e)))) (q (q (q (w 0x7c04f83f912d2 0x2762ab805700ba 0x1de03b85570f61 0x43630a85db0565) (w 0x120c088c0e10ee1 0x25a44c280db021a 0x7ac576828d0966 0x1ffc25386370a7a)) (q (w 0x1e41d180dd0aae 0x7c58a83f90752 0x17403b809d013e 0x1760488156803f) (w 0x2b4a03bc4af136d 0x198c3af407985aa 0x293a04ecb090f0a 0xd941cc409f8632))) (q (q (w 0x1a7c0fb853c81b7 0x130a06ec4af1292 0xf842fb410d8452 0x4de51c83988267) (w 0x175a0a3c8690b91 0xf7420b41499352 0x148413082768297 0x666068813e831b)) (q (w 0x175a0d3c25f04c9 0xb5451541bf92ba 0x25120eac4930a92 0xfe40bf41dd8116) (w 0x7ae057824483cb 0xf1a114c34d0835 0x1434189422f87be 0x9960dd8aa884c3)))))) (q (q (q (q (q (w 0x174a0bdc17b0e59 0xbdc0a442778bfe 0xace39085328293 0x2702167c3f91579) (w 0x1a5216dc5d10cfa 0x8ba175c54b07ce 0x7c378422f822a 0xda617a8aa086c3)) (q (w 0xf9616987c10ba5 0xe42159c2950565 0x6bc22244099402 0x6fc240441d884e) (w 0x10fe1ec82b2837f 0x83a224c23f0515 0x7c37c44698442 0xa9437d880688db))) (q (q (w 0x2094564447b80ae 0xa9435a85b7042e 0x203223dc47b003e 0x25a223dc47b0f42) (w 0x13343628491087e 0x203c33f8217043e 0x1e2c02b82a508f6 0xe1c280443f803e)) (q (w 0x1a3414a82b30a5e 0x7c2bd447b85aa 0x2d0a21fc43f0fc6 0xa9403c447d81ba) (w 0x10fc4038221003e 0x7dc24442a580ae 0x7c03c443f8a7a 0x131226ac2210967)))) (q (q (q (w 0x85c59c44c58442 0x14061a6866089e7 0x174a06dc2d301b5 0x12641ca4511803e) (w 0x14a21cac01f0fc2 0x884405449982ce 0x173450687e08a43 0x155e07083968a53)) (q (w 0x2bfa2bdc50709cd 0x1534559458987e6 0x12c60b784b08b3b 0x8a20a5c54b0295) (w 0xc7c5c742298aaa 0xf861f0844e8b5b 0x992227c5490c2d 0xea43454265886a))) (q (q (w 0x152e2a587528a93 0xb42082c1790209 0x2543a042d18ab2 0x154e2a98812812b) (w 0xae22d8c1630eb5 0x153c3a242b9803e 0xace2a682b28b73 0x2522a6c5550ead)) (q (w 0x15642d840958a2a 0x16c610c82648aab 0x63a16ec43d05b9 0x192c1d0812905ce) (w 0x295221ec37316a6 0xc6c1ea42998532 0x1bfa167c3ef059e 0x2da43c045c5822a))))) (q (q (q (q (w 0x13340fa84c88b9b 0x78a0fac1310946 0x207c28c45e3962e 0x146646b87e10fca) (w 0x3222fbc3dd0f6d 0x44c37b40ed81da 0x142c48f411391c2 0x17de2fb87a68a17)) (q (w 0xf5a306c2d30721 0x7e424743d786fe 0xc4409341f9890e 0x184659887b08623) (w 0x23da30ac3ff0559 0x101c20a46178632 0x58435d4407882e 0x1e222b0c5610dfe))) (q (q (w 0x85c348461b869a 0x12fe25184be8c3b 0x7e4311c50903e5 0x18a64c286f083f3) (w 0x105c20d83491651 0xffc256853c8c73 0x194600f89c28c9b 0x1d62329c01f0b91)) (q (w 0x7c2ba4659803e 0x197617b83368aeb 0x432335c1d90975 0x884261410d86a2) (w 0xd6c1c485dc8987 0x187c08a855d0526 0x7943f243898ba6 0x5840b186eb0d8e)))) (q (q (q (w 0xa4c25d455d82ba 0x5a4363466d822a 0x1c44d466f8fca 0x75c03e85ae8ce7) (w 0x1a7e0718ae68d23 0x2df221fc4a9087d 0xd7c2e846a58856 0xc64448815a86bf)) (q (w 0x12b429e83f30d8b 0xaec21485cc8de3 0x58c36f4721803e 0x57437f47378d96) (w 0x1e1c21187848e83 0x1d4e459876e8e8b 0x170a3abc1d910a1 0x16bc2db8479131e))) (q (q (w 0x9de16982770676 0x17aa013c373004d 0x3bc0ab475987ba 0x98c0a1475b810e) (w 0x1dce005806901ae 0x10dc0f885f105fd 0x1fbc51887bc85ff 0x17c621c84330f9a)) (q (w 0x16ea054c0a9055d 0x116c3f3478b860a 0xe4a3cac7810fc2 0xc7c0a1479f9472) (w 0xd2a038c071040e 0x2334031420791ee 0x2144c9830700d6 0x17a427e858c80c7))))))) (q (q (q (q (q (q (w 0xb542e882b514ca 0xb5432f84c108ba 0x214c43b822880d7 0x10f40948ab0810b) (w 0x20c0ab43078c96 0x22c208443d8242 0x70c1cf8a128f43 0x1ece43b859c8f4f)) (q (w 0x360068a3b0e9d 0x78a3a7ca5103c5 0x1ce597830500e6 0xe8221ec16f0879) (w 0x139c2758447017e 0x28b439740bf8a3e 0x11ea3dec183030e 0xc0223dc2250cf2))) (q (q (w 0xb8e3c684b505c6 0x18ac1ed83490bd1 0x86c03c430189f2 0xbae1a682ea80f3) (w 0x1c2219ac3b70669 0x299438847c187b2 0x1f1e17982648f8b 0x1c420e4c1c91439)) (q (w 0x132c1574711803e 0x8ec1b184e28997 0x195432b855b0b4e 0x6ec25c849f077a) (w 0xbc4023801903de 0x16cc4e682150df2 0x19a42eb88430a8a 0x6621181bf0b92)))) (q (q (q (w 0x8ee3458b5f0d51 0x175a1b1c6eb09a6 0x118e29389dd08c6 0x129c581874f0919) (w 0xa9423186ed07f2 0xe6c371845306c6 0xc1445288910596 0x1b641d186eb0a9e)) (q (w 0x27941cd82fc86c7 0x10b435484ef09ce 0x1bac36c8b930dce 0x1baa17ec6e30746) (w 0x1b9a231c3a30b72 0xe8c18d846308e2 0x2e3419f44638dc6 0x10b436c82fd08c6))) (q (q (w 0x210c525860a85fb 0x1bac36c854f0bae 0x150c37644638746 0x1bb224fc6eb13d6) (w 0x13c418c831b157a 0x127c37386a908c6 0x1b8c17e82a50846 0xbf637283a30dd6)) (q (w 0x224420883191339 0x1b9a17ec6d905fa 0x1b6417e8b8b06c6 0x296439c42fd8746) (w 0x56c1d180570dd6 0x1b8c53582fd064e 0x1bac11d82a486c7 0x8ee1d186e306c6))))) (q (q (q (q (w 0xe8c11d89270dcd 0xd8e2518a068477 0x1a1c2ed896b0da9 0x1bb427885470a2e) (w 0x5641b182a50d16 0x11441d186eb083e 0x128c266821709ae 0xb5433e43638476)) (q (w 0x151c15284f10a2e 0xfe41f686ed0d8a 0x1bac26b845106c6 0x3321b1c23b0746) (w 0x1b2c56782a512e2 0xfe41fd831f0dda 0x150c152446387b2 0x2b1224fc3a30dd6))) (q (q (w 0x149c24f891d0736 0xd8e1b1823b0746 0x121c467843f04f1 0x1bb434584a70856) (w 0x1bac11d846306c6 0xdcc577423b8746 0x11444ba86e684f3 0x75628b81d50a5e)) (q (w 0x13bc27882790549 0x1b541d186eb03aa 0x19f42a2857307da 0x8ec37282d50d1a) (w 0x276a0eac6d5052a 0x9e61d182cf06e6 0x1a9a167c66b00ad 0x12b453d86e7021a)))) (q (q (q (w 0xa4c29e86cb0922 0xb5432f82cf051a 0x8ec36a82fd0dca 0x1bb413c810b07da) (w 0x1baa0eac01f03aa 0xfe41d18a590e12 0x1b2c53d86a684f3 0xbf40ec83e10e96)) (q (w 0x1bac2a3823b0dca 0xb3e02b82950746 0x1bb40ea86dd0daa 0xd8e20f815904f2) (w 0x1b2c152829b0199 0xd8c1ec83fb0d8a 0x75436a83a30dd6 0x1b9a0eac2790dda))) (q (q (w 0x1b8c1d186eb0b72 0xe0c298427983aa 0x137c11c8991052a 0x1a3448085170532) (w 0xb542db86490cfa 0x27ac376854709e2 0x1b5c36682a50846 0x11c211cc6eb0dc6)) (q (w 0x151c14a852f0922 0x151c16a868d04f2 0xe8c37581d50daa 0x107c0ac82ce8533) (w 0x13bc06586dd02b6 0x10b419386ed0532 0x75413c86d50472 0xe8c11d86e505fa)))))) (q (q (q (q (q (w 0x9e41d181d513d6 0x7562d582a48197 0x119c37384990989 0x113422889770dd6) (w 0x197c33e86e30473 0x8e211dc2d507ca 0xac437c42398ab2 0xf6c2da42798976)) (q (w 0xb3e19a84148533 0xcec17b841d1169 0x104c2da859b0166 0x21d442182cf0692) (w 0xd9428885d70c3e 0x14442ff82d306ba 0x1b8436b86cd0da2 0xa92059c6df0ab2))) (q (q (w 0xd242098a130b96 0xb2c22282cf0842 0x1b4c08583a1035a 0x1c07b808702ae) (w 0xd6c0ac86e10d9a 0x3640d6826c85fb 0xc9c1ad8a610da6 0x15642a285bf0876)) (q (w 0x2cc36d82fd0dbe 0x144443a861f0bfe 0x156434c85d71086 0x24dc37640b38dbe) (w 0x1b942038861091a 0xedc10b82b1039e 0x84c10a82f505ee 0x1fc0d782d70676)))) (q (q (q (w 0x21d42d9868d0166 0x14442a282d50bfe 0x2ce36886df0ab2 0x252a0d7c7730961) (w 0x1a64034808302b2 0x72401f42d78e6e 0x1a416b80a3014a 0x2cc37180050106)) (q (w 0x7260ac86990e6e 0xcec15883c10bb9 0x14442a285ff094a 0x10ac2dd42d7847e) (w 0xcec17a82f70dca 0xa9417ec5110bfe 0x47c0ab807505ae 0xb2c17386cf0156))) (q (q (w 0x1b4c0e489c70742 0x1b5c36685cd0da2 0x1b7c39b85590dc2 0x2cc371835b02b2) (w 0x3e607c843c8393 0x1fc03e8a7f059d 0xa9437086cd05fa 0x17fc16a862706ca)) (q (w 0xb5e36885590ba6 0xe3c11c81a304d9 0xc9c36882d70596 0x15142df80b30dc6) (w 0x1b4c16a867d0cbe 0x72407c85590db6 0x2ce34c86df0e6e 0x46425282b10975))))) (q (q (q (q (w 0x10520e4c07d03ae 0x156c14c83c30652 0xe4c1c8801d059a 0x7243138a390c3e) (w 0x15642a282d50ba6 0x270c209865c8393 0x88437388610dca 0x1b342a284a5042e)) (q (w 0x17fc2ac86e10dae 0x1e940ab80750ba6 0x1b3436780ab0392 0x15640ac86e10dae) (w 0xb411d86da85af 0x55c06c89c7005e 0x1b4c2ac82d7010e 0xbe0ac86d1064e))) (q (q (w 0x56c152823f0ae1 0x1a407c80d90286 0x1b4c2ac802f087a 0xbe19383b302b2) (w 0x1244250877d0dcd 0xbdc372853d0da2 0x197c30f83d90792 0x156416a85d30832)) (q (w 0x100a017c02f0216 0x8ee2ac85450bb6 0x124425084650dc9 0x8ec373822d099a) (w 0xa342ac85d712ba 0x1b4415582a914ea 0x1cdc05985cd005e 0x126a017c6990dbe)))) (q (q (q (w 0xa5c11082190436 0x124424681cf0eca 0xacc2b982f50dca 0x1b342a289e91386) (w 0x173436883dd0ab2 0x1b4c059802f0dda 0x1bc4a5402f8dbe 0xa9211dc3450167)) (q (w 0x22c11d410f821e 0x1cdc01786d905af 0x1cda017c1590d32 0xb5e0ac869905ae) (w 0xb2c16982390dc5 0x1b641ad86830732 0x85c214423981b2 0xf641598491099a))) (q (q (w 0x8e45b783d30dda 0x176c32f867d1472 0x15642a282d50ba6 0x23aa11cc1230da2) (w 0xaca17ec23f0d02 0xfdc26686ed0922 0xbf4152812507b2 0x2ac25282170562)) (q (w 0x55c03a80870d9e 0x151411c85bf0ae6 0x156437086d70d9a 0x56436981230da2) (w 0xa344ea86ec824b 0x1b7c2ac82b50e42 0x176c32f877d0922 0x1b7c2ac854505aa))))))))) (q (q (q (q (q (q (q (q (w 0x173409286e70442 0x3e401786dd0da2 0x1a6436f87370db6 0x1b3a07cc2d70db2) (w 0x26540ab8375010e 0x7342674125938e 0x85c11080a10dce 0x28600286ed0eca)) (q (w 0x1a405083f7035d 0x3e42e681250106 0xbc36e81230da2 0x56434c85590e6e) (w 0x44437340a18dbe 0x4462a8841a81f3 0xf0a092c4ed0549 0x33c14241cd86ca))) (q (q (w 0x108426d81248473 0x1a4c22542d786b6 0xd8e56782a4866b 0x18da1bac86d0549) (w 0x19cc152439982b6 0x7c22e874c8783 0xad600f82b48787 0x2802112c5e9044a)) (q (w 0x4208cc3490232 0x14043c443e182d2 0x101e3c787870ef6 0x2b02201c01f0805) (w 0x1ffa0fdc1fd03f6 0x2a8c19b41fd942a 0x118e03d86b0883b 0xa9224cc42b0c45)))) (q (q (q (w 0x91c152437386e6 0x126e28482a4848f 0xa9224fc4e90549 0x13ac15244b189ce) (w 0x10ae21582a4898b 0x10c226dc4d30a1d 0x7c15d443189a6 0xe0626983808577)) (q (w 0x105a20dc01f0835 0x141c1524417803e 0x13a600f851a89cf 0xdea275c01f0a39) (w 0x134c1bf437b89a6 0xde61bc82a486ff 0x14ca1bbc3770549 0x7c26044ed803e))) (q (q (w 0x13c600f852e8983 0x14c220ac01f0829 0x134c1264507803e 0x92e269824a849b) (w 0x10ba15bc01f056d 0x7c27c442f89a6 0x14264ee82a489f3 0xa92287c01f0ae1)) (q (w 0x7c2c245178c6e 0x147656282a48a37 0xb52297c82f0549 0x7c2c642d5803e) (w 0x14ce00f85448a63 0x175a2a2c01f0b6d 0x7c1454547803e 0xdbe1b782a48517))))) (q (q (q (q (w 0x2baa2a7c6650549 0x7c478455189a6 0x15c6269868a8ab3 0x2bfa2c2c4d31579) (w 0x2474152458d89a6 0x16ae00f883a8b4f 0xa922dbc01f0ccd 0x7cc15245c99562)) (q (w 0x172e00f862a83e7 0xf322e9c01f15c1 0x7c31743cd89a6 0x17a600f86488baf) (w 0xa9212bc2570549 0x144c152460b9196 0x18ae4e582a48a27 0xa92317c01f0d29))) (q (q (w 0x284c1524637915a 0x195658c82a48c93 0xa922eec01f0bb9 0x7c1f4464b8c96) (w 0x195e59f82a487d3 0xa9232ecb330549 0x7c37946659536 0x109600f84248ccf)) (q (w 0x219a105c01f0415 0x7c13d4673803e 0x198e00f866284f7 0x1d2a25dc01f0975) (w 0x7c41f4681803e 0x1a1e00f87228d07 0xa9204ac4d30129 0x29ac152468b93da)))) (q (q (q (w 0x1a5600f874c8d27 0x1d52353c01f0e1d 0x134c0dc46a9803e 0x16b626985ac8373) (w 0x20ca2c4c4d30b11 0x134c5bb46c589a6 0xb9626982e48d97 0xa92000c01f0001)) (q (w 0x56c15246cd96fa 0x16be00f85ae82b7 0xa92367cb490549 0x154c15246d19206) (w 0x106600f84188aa7 0x4ce152801f0265 0x1292350c4d30d41 0x7c04e44a5803e))) (q (q (w 0x18ce31982a4813b 0x11222bdc57b0549 0x7c39e4449803e 0x17862f082a48daf) (w 0x6fa1f2c01f07c9 0x7c0a441bf803e 0x1b662698a688293 0x152236dc4d3153d)) (q (w 0x7c0a3454989a6 0xf5e26983d6828f 0xa92285c50b0549 0x7c31446238c46) (w 0x19b600f866c8c53 0x1ba2086c01f0219 0x7c31c46df803e 0x7c1c482a48c73)))))) (q (q (q (q (q (w 0x7e60fc82a48713 0xa92348c01f0d21 0x7c03c46e18de2 0x19ae00f866a80f3) (w 0xa92183c3070549 0x7c13b46a58d4a 0x134e26985f084ef 0xa92180c01f0601)) (q (w 0x7c26145f18f4e 0x1ae00f806a8987 0x11ea374c01f0ec9 0x2fc152447b803e) (w 0x9e01382a4817f 0x62375c01f0f89 0x275c1524019803e 0x9e600f82788ddb))) (q (q (w 0xa9200fc01f059d 0x126415242cf8732 0x5fe1f6817e854b 0x23e21ccc8590f11) (w 0x1d8a24cc5470846 0x1e12378c76f0292 0x1bf22ebc7870bae 0x208c0ae87cb0e5a)) (q (w 0x1d7a36ec6dd02b2 0x1bce3c3878515be 0x1dea017c167005d 0x1e243c086f98a9a) (w 0x1c2611f850e8dfb 0x8fc36f470f8ee2 0x1c8627785308dbf 0x150c3ba4723898a)))) (q (q (q (w 0x1dc42c487668e6f 0x1d7c14986090cda 0x1ce614987108cdb 0x1bd40b1873d8ebe) (w 0x32c0ae866c8e97 0x1d2c3b483a3074a 0x15c3bb86f5154a 0x15c61d185708cdb)) (q (w 0x13e43b883d90b19 0x454105474b8c12 0x8a419e876710ea 0x1d8c17a83090ee2) (w 0x147c32d848d10d6 0x14f429b82ad03ee 0x58c3a584a712be 0x7de3af86f50526))) (q (q (w 0x7dc105c3d909f1 0x19b42b8876902c6 0x7de3bb86f500ae 0x1bd419ec1630a95) (w 0xe8c39b457183ee 0x7de0fb85710ed2 0x1dd22b8c54d0ec5 0xf643b886850f82)) (q (w 0x8a436c87628cb7 0x1d9c1ec81f70cb6 0x189a0fbc6f507be 0x58c0fb822985aa) (w 0xfcc2a841f78dea 0x58c27c465b8612 0x1aba0fbc1f70dea 0x584369866d83ca))))) (q (q (q (q (w 0x7dc3b4873d02ba 0xcf43b441f78dea 0x27c219ec7770dea 0xb542e886f502ba) (w 0x1ddc19e83a90da6 0x7dc3bb873703ee 0xcf60b883f083ef 0x120c1f8c8bb0a89)) (q (w 0x1b6639881f68907 0x1da42a684cd0ee1 0x57437a474b8db2 0x1b4c0b3876907fa) (w 0x58433687688e9b 0x1d363a6866d82c6 0x55c051806912c1 0x1d341ff86f48e9f))) (q (q (w 0x14ec0e2818c8e9b 0x4e409d89610212 0x29c051874f00d2 0x1c5406888a08277) (w 0x4ec04180870d1e 0x21ec46488788277 0x4ec01c803d0d1e 0x6363a681590277)) (q (w 0x6360c6866d0de9 0x1d340b389690ed1 0x1da20c6c18d0da6 0x7160ac8169083e) (w 0x6360c686af0e9a 0xad4336c2d50ba1 0x1d7c36c81328e9b 0x1b4c0bf87670eee)))) (q (q (q (w 0x584357818d02ba 0x5fe37a81630ed2 0x4260ac89610211 0x1a408481390e9d) (w 0x4e60bf81590146 0x1d3e04180870e29 0x20c084475581a2 0x5fc09c87550272)) (q (w 0x2db412f80a88213 0x1312054c107023e 0x56405440c38186 0x2a6084817f031a) (w 0x564054874f0145 0xc92054c17f00de 0x34410187150616 0xf7409f81430ece))) (q (q (w 0x6343bb815907b2 0x56c09f410782fe 0x3343a7864b01a2 0x6343bb8159051a) (w 0x164038410982fe 0x56409e80d10e2a 0x4241d5405982fe 0x41c02c80718116)) (q (w 0x1c202cc7750ed2 0x3545b6813f07b2 0x5fc0ac805910f2 0xe40bf868f0eea) (w 0x2a404b809b007a 0x124c17b840c80b3 0x23dc266876f0ee2 0x113c3b740718406))))))) (q (q (q (q (q (q (w 0xd6c3b8846f06de 0x32446e831f06f6 0x21e40d38259074e 0xfd418c876700e2) (w 0x2db409f829507b2 0x3443a1875f0ec6 0x1d3c045868f01d6 0x6343bb815900b2)) (q (w 0x1d401e803902fe 0x29ec05480970136 0x40c0ab405982fe 0xe40bf81590d1e) (w 0x1aba02cc0590152 0x1da2038c059038a 0x1abc0bf816907f6 0x131202cc07100b2))) (q (q (w 0x266c0bf40718466 0x1da204dc17f07f6 0x164369809b02ce 0x26c35487428137) (w 0x18ba054ca7b0d5e 0x157438540d587ba 0x41e03a86628207 0x4262b0822b1675)) (q (w 0x4e637b81630f01 0x6c408483ff00ed 0x1e343ab87fa8213 0x636421854682ff) (w 0x86c22141a78882 0x8ae2e287ca838b 0x42426682170965 0x6c1344109895e)))) (q (q (q (w 0x16fc299401b84d6 0xdee07a8a3e8617 0x1294206c2b105f9 0x2840b387408883) (w 0x1f740b187028887 0x1724366864a889f 0xb9c184842c88df 0x1b3c23783730742)) (q (w 0x4a438a44af81ee 0x1b3c1e9805f095e 0x13bc03844af86e6 0xf6404d84f880e3) (w 0x12be25783ed0ed2 0x1c522aec4a10ca9 0xfd452783111226 0x1cda181c30303ee))) (q (q (w 0xc46218877111de 0x27fc23384310669 0x17161b2860e866b 0x1d8c2e28b250041) (w 0x17042c645c58876 0x17141a68771095a 0xf7414c87770b42 0xf6421887610ed6)) (q (w 0x13e42e585451176 0xa6604d86d90ed2 0x1dda2c4c6850b11 0x13e41ec85890622) (w 0x1da404d854d0ee2 0x17163b385a18db2 0x13842ee82550a09 0x15f40738243022e))))) (q (q (q (q (w 0xbbc2f385b50cee 0xd9425e83db003a 0x22ec2e584f90906 0x1db200ec5451202) (w 0x2a9417a84250b42 0x196c2a887630ede 0x1d7c00e87670db6 0xeac1d6851501f6)) (q (w 0x26c3b0876b0042 0xffc3a186d90ed2 0x1d8a00ec1f70eee 0xecc3a985c5164a) (w 0x137421086970842 0x1dac17d83870706 0xecc0fb812f0ec2 0x1da427c8777003a))) (q (q (w 0x1514480809b0db2 0xd4c2c4877081cf 0x1da404d85cb01ce 0x7dc3bb83ff0db2) (w 0xffc0bc813a81cf 0x45e36c83b103ee 0x1abc1ab858d0ee1 0x1da404d85cb022e)) (q (w 0x45e0fb83ff0db2 0xf6c48083b703bd 0x13e42a281bf06aa 0x1d843b587530b96) (w 0x1ab2097c76f0136 0xd3c03d841b0bf2 0x2a940978b250ec6 0x4be3a1809b0862)))) (q (q (q (w 0x21d429684bf0ee1 0xa3410f82b90bb2 0x29bc4af853d10f2 0x4bc1ff809b094e) (w 0x4be28a87770e86 0xaa443c822d0e95 0x1dc403b84ad0a7a 0x1b643b4809b069a)) (q (w 0x21e209dc1f707fe 0x12b429e86010552 0x6fa0efc3ff00ee 0x1dbc55282990ea6) (w 0x90e3a182f5060a 0x129c3b78aa50931 0x2244192876d0922 0x77c3b883530486))) (q (q (w 0x1abc037813b0ec6 0x39c3b38117025e 0x1ddc0fb83ff003a 0x172c36c87690e86) (w 0x7636c87690136 0xc0c2b840e78e6e 0x26c00e86310ece 0x1d4a08bc6d90ed2)) (q (w 0x1d9c21085a30622 0x7436c87690c62 0x4be08b87710136 0x1dbc18880b50ed9) (w 0x24044c780e70a2a 0x4bc32989670a8a 0xb243028b230c8a 0x45c18187630692)))))) (q (q (q (q (q (w 0x1dac2e586310ece 0x1da404d84f907c6 0x2d63b0801d0db2 0x2d418484a30649) (w 0x1d8c1a786af00de 0xf6408b87710606 0x18c427c85cb0ece 0x1b643b481f70136)) (q (w 0x964125401d803a 0x39e4808544816b 0x45e00881690e51 0x194a097c5830fc9) (w 0x105a09dc973118a 0x12620efc2b710ee 0xf642a041f78926 0x92e26a87888487))) (q (q (w 0xd9a09bc1370a21 0x261415c417982f2 0xb2630f83c88533 0x108c2a2823f1215) (w 0x70c31285cf0e32 0xc0e1e5837c85df 0x63c38a82ef093d 0xd6c06c813685df)) (q (w 0xd141cf80210596 0xe040ad431182aa 0xd562d9853286a7 0x9b21abc3090aa1) (w 0x3941cb436781c2 0xf1c45a83290707 0x28e420983490832 0xce21cfc5110c3e)))) (q (q (q (w 0x7640df43ad883a 0x1de416282c100ae 0xf2e10b8860876f 0xb144ab43db8576) (w 0x67c0fa441b8586 0x1e6c20ec42b0542 0xedc3cd84a3076e 0x39e073841a8847)) (q (w 0x111220dc7790846 0xafc3a381ad031a 0x106e20d8799058a 0xb1616282bf1275) (w 0x1acc3cb81771171 0x1e5c4b486b28847 0x17f419d881500f6 0xb0415f815b0a8e))) (q (q (w 0x1ec2114425864e 0x1ae419d88150f46 0xb1431f88430bfe 0x1094237842b0f32) (w 0x1e743a382c1057e 0x39c1db879b0836 0x39c3bc42c18ef2 0x151445d839081cf)) (q (w 0xb043c982c3057e 0x106e2158b248583 0x106c3cc818d0589 0x39c16087910e8e) (w 0x1e4a073c3b70f36 0xafc1f880e70722 0x139c4a740e78586 0x39e0738760831b))))) (q (q (q (q (w 0xafe2d384a30839 0xafc0f9c51f03e5 0x4c215fc52f0856 0x10ac32442c18856) (w 0xb161cd89328587 0x219409243b7857e 0xc141b183b70a7a 0x10ac253836f00c2)) (q (w 0x147c31542c18582 0xb14258851d0746 0xafe16082bf0856 0x924215819d0061) (w 0x10ac586878a8583 0x12440a442bf857e 0x13a427a826486c7 0x5a435a43b789d6))) (q (q (w 0xef21f8c8090d86 0x7be0f782210436 0x1e410c82510ad5 0x193c180850f0e22) (w 0x1b5a1dec0e702ce 0x59413d441b82ba 0x108e2158696883b 0x4ba212c6950fc9)) (q (w 0x1f5a000c0010d2a 0x621280010d2a 0x5643108a930999 0x128c1b782f50002) (w 0x114421581310b4e 0x14f2000c2bf0a5e 0x169c00084a116f6 0xd6c1b9835303e6)))) (q (q (q (w 0x7541d080230366 0xb9c19684110a5e 0x4d2000c42b000e 0x8e27c85cb07be) (w 0xb3c15080dd1261 0x108c253836f060a 0xddc28e40dd8856 0x202c2ce8788825f)) (q (w 0x92423982c08367 0x144c0ce89fc83e7 0x4097842b03e6 0x62c030836f0946) (w 0x10ac0988001025e 0x70c1cd864880c3 0x4be21580010016 0x91c0da819b0bc5))) (q (q (w 0xddc05f81250bc2 0x4030812f0316 0x18606e842b0262 0x156a05fc4d50f61) (w 0x376073807f00fa 0x37410a827d0f11 0x1ad405782510ea2 0x57c404826d04d2)) (q (w 0x13543f687330ee2 0x227c2a2856d017e 0x12da092c7110a8e 0x1e42b5412f82de) (w 0x29b203cc0e70602 0x18c0ad419b81ce 0xb417381d4836b 0xe6438840018002)))))))) (q (q (q (q (q (q (q (w 0x5b41cc8298805b 0xde45ce41d582e6 0x856323846083e7 0x1ffc123c35510b9) (w 0xfd41ab425180ae 0x1d422080568533 0xb06073815902ae 0x5b440583f70281)) (q (w 0xb42ce828d01a2 0x1e2416a85d10e22 0x1ccc05582c10252 0x220c3c485330fda) (w 0x7cc2a2856d0ca6 0xb3e3b8812901d6 0x1f0a180c9870965 0xb3c38780f90b8e))) (q (q (w 0x4a60f987890252 0x105a0f9c70f0f11 0xb3e383885502c6 0x5d444a81331015) (w 0x1f4c38382cf0fc2 0x70a167c7890252 0x198c3fb842b09ca 0x1c045898504a2)) (q (w 0x1d43c487710016 0x10ac174430580ae 0x1ec41f287f6865b 0xb2c21081c286a7) (w 0x1ffc5898497145a 0x17fc4ae8353065a 0xc143d885110a8e 0x1d402b872d0fc2)))) (q (q (q (w 0x1c167816d02ae 0x1f0c07581290fa6 0x5640ea41c383e6 0x70e11481c283ab) (w 0x5ce0b9808b02ad 0x1cb43f0816904f5 0xb542e885d30e0e 0x261436180570f12)) (q (w 0x13e20f9c0eb02e6 0x5b40ba87e110aa 0x7ce09481f302b2 0xe64167811512c5) (w 0x1dc409487d30e0e 0x4641cf42298f12 0x3940e4835d075a 0x46607385110bfe))) (q (q (w 0xadc146820b0281 0x34453d87e10232 0x24432988830452 0x7540ab878900ea) (w 0x1ec416a85d10c4e 0x2c003805703e6 0x1f4c3f687330156 0x1dc43e180eb0252)) (q (w 0x8c38341198386 0x13e41ec81048047 0x8e10b81290046 0xb04200815b0209) (w 0x85c1d287e10046 0x14cc441856d094a 0x1d404886530a8a 0x17440ea81570f12))))) (q (q (q (q (w 0x2ac005800705aa 0x3ac09487ed0e66 0x39c02b81190ee2 0x4fc19185368047) (w 0xf6442a80d102da 0x52c20b84ef1016 0x1764412887509d2 0x20240b4827b0baa)) (q (w 0x1b0c1d283a70fc2 0x46402b802302e6 0x8e07581290fa6 0xf6442a8a890fc1) (w 0x416011811f0252 0x1a3417a83cf0d4d 0xb542ba81cf1626 0x4a408587d30976))) (q (q (w 0x202c02b87890536 0x47c3838175112a 0x77a08cc1050046 0x47c200811f0732) (w 0x4643f081050046 0x41607a80608047 0x466045873512d1 0x3040b6c35b15b1)) (q (w 0x57c47540c1941e 0x1c02b80c102eb 0x19a429985bf047e 0x1c1a060c7710ca6) (w 0x107420d86c3025e 0xb542e88057060a 0x30601186e70182 0x8c373841b0e0d)))) (q (q (q (w 0x1b0a0e1c2d50ba2 0x1c3c20e8305025e 0x174401180f90dce 0x15c06087c305aa) (w 0x8ec36140c18386 0x15c20d841d0e0e 0xb542e8814d02aa 0x30601186e70182)) (q (w 0x3e41de87310fc1 0x1f4c3f687330f86 0x15c06087b10252 0x3e601186e70ee2) (w 0x55c09781590601 0x15c08f80f901ea 0x1e62d5807881f3 0x86439687e1165a))) (q (q (w 0xb5429985d1094a 0x70c07c8075029e 0x1ccc055877100ae 0x4a43e980230fda) (w 0x1e2407380c10f62 0x30614a880a8047 0xa07cc0e71241 0x39c2b3400381ce)) (q (w 0x53e0738568829b 0x179a0e1c0e705f5 0x39c2da41d581ce 0x7ce073855a83bf) (w 0x2aea114c0e70abd 0x39c067427b81ce 0xa6e073849c819f 0x46a167c0e714f1)))))) (q (q (q (q (q (w 0x39c252411b81ce 0xc06073863885f7 0x722035c0e700d5 0x39c00c41c981ce) (w 0x8e607382388033 0x14ca073c0e70449 0x1dc402b815f0c7a 0x14c4038850e844b)) (q (w 0xbe207802e80e3 0x1e1a0cfc19f03f5 0x1aaa0fdc8050b3a 0xdcc1e9408d811a) (w 0xcb610f84fa860b 0x1ce2518a5100e5 0x143c28884d90f3d 0x9aa1a9c0e10a62))) (q (q (w 0xa1a1aac4e909b2 0x158a142c2850092 0x3ac097435783e6 0x6600c849886bb) (w 0xce201ac0350ee1 0x158a1b7c497026a 0x75c26f81f30872 0xe660c1823f03a2)) (q (w 0x12ec0e881d7019d 0xa1e2998573050e 0xcce199856509bd 0x1e021cdc30d08d9) (w 0x56a123c7df048e 0x30a013c091004e 0x5a43f3409186ee 0x241c16f40c38d92)))) (q (q (q (w 0x1d34178825503d2 0x6040d286950a62 0xce433982130422 0x14cc2ff867d0b66) (w 0x4c331851105aa 0xa1c35842df80ea 0xeb610f821b0562 0x113426484a30139)) (q (w 0x1a5416f84510a52 0xa403a8013075a 0x19cc29985b30056 0x26c1a082d50cfa) (w 0x114459e42df8cde 0x8443a686950502 0xac01480750cc6 0x1a52015c5330b66))) (q (q (w 0x85c4c382819406 0x19bc1c582df0056 0x23c1d383a50136 0xe82015c057010e) (w 0xa343a642df8702 0xffc2c6853b130e 0x14c42a184ef0186 0x158402b83a70cde)) (q (w 0x1a6c46082488703 0x13bc298866e877b 0x1aea1e7c4c5074e 0x2cdc03d84190f7e) (w 0xef416283ce87a7 0x15840038159004a 0x128c10b809c858b 0x27ac23884cf07a6))))) (q (q (q (q (w 0xf3e29985b30a52 0x1afc4a785b907e1 0x1ec1e983ad0d76 0x19cc00983cf0672) (w 0x1a5422882d50cfa 0x14442ff853109de 0xf3e33783410136 0x11b410981d908c5)) (q (w 0x11341df81a3075a 0x1a5422883cf00c2 0xd6c0ad809b0026 0x19cc29985b30742) (w 0x19bc1a082d50cfa 0x68c1e98212879f 0x13bc146844d0a76 0x1a54298874d08a2))) (q (q (w 0xe841ad815b075a 0x19f433985330b66 0x1f720d1c34105aa 0x198a1e9c6bf02d2) (w 0xcbc1e443ad875a 0x68c1e983ad166e 0x187c33e8673079e 0xd6c337851105aa)) (q (w 0xe0416283a1074e 0x4c1a085610246 0x55c085809b00ae 0x56407b802b120a) (w 0x564344844e8347 0xc2c080e8858b 0xe2c1b8826d015e 0x60c0228057035a)))) (q (q (q (w 0x16fc2d9866310a2 0xb1402b809b0a66 0x56405382170026 0xe940d1803901f6) (w 0x1a2409642c58056 0x55c0038005060e 0xb141d281a30072 0x68e07b81590056)) (q (w 0x51c146895b0225 0x48c09c823f0d0e 0xd6c0d182df079a 0xe9416282e70742) (w 0xac0ab809b0216 0xae07b800702b2 0xf34091841f0885 0x1b1a0d1c15902ae))) (q (q (w 0xe8c228869502ca 0xa434c844d0196 0xe8401581a3010e 0x1c07b82e705be) (w 0x68e0ac872c8053 0xdcc0028007025a 0x3dc01482e70742 0xf2430c8652858b)) (q (w 0xb840b387cb151a 0x54c48282c50142 0x1841ad802b0216 0x3dc17383a106e6) (w 0x107c34c42c58052 0x55c043808f004e 0x140ac8029058a 0xca013c02b01ee))))))) (q (q (q (w 0x21c34c802982b2 0x4b2162c6c50056 0x1c0028a7b0066 0x1a643988052860f) (w 0x2cc16f43818056 0xe0418384430246 0x1c0ac82c502ae 0x1b72059c02b01ee)) (q (w 0x252c1d0835b0792 0x187c08582f500de 0xac22181230a22 0x3dc0438157060e) (w 0x95c29242c582b2 0x126c25184c7085a 0xec0cf80090462 0xec405180a5064a))) (q (q (w 0x48c0ad802700de 0x55c01583070886 0xb140438159120a 0x56a0cfc0f70166) (w 0x1a64059841f013e 0x27e0ac802b033e 0x1a4c1d1842d0a11 0x1a6444a809f06e6)) (w 0xac01380b3033e 0x2782b2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1058472920454586482),(1,1805962143481282566),(4,98967590600839),(6,9187564043223227007144),(7,98967590600851),(8,657604719695413264),(12,20605366676720917908702815054700265506),(13,93702598165046504173453352),(14,942134),(15,871610736541923758565917057094),(16,1753174),(17,16107331696),(19,14429511713),(20,15101288481),(22,131951865233440),(23,83569394016289),(24,127558852821160),(25,15101288608),(26,131949113770035),(27,32040297801453765893636102),(41,85772108693537),(42,16175169585),(43,46),(44,10268098593),(46,62265583361893805205831814),(48,1058472920454709362),(49,13892722827),(50,85772107989025),(51,1053967121267179658),(53,309521583996839015654233538594),(56,945822449852145686),(57,16175161551),(59,1139543211641249949),(60,53171148312544873681805985146097385504),(66,508960089508798496),(68,127007485730951),(70,14698537099),(72,1098996516981465202),(73,53199119357155448965939336),(74,1135039062928728179),(77,442401),(78,11142887389280432676878),(80,123155503128600),(84,15100780598),(90,12685041779),(91,8117414157133615882380),(94,1008926723457204320),(95,1080977165501456416),(96,1135039055009390651),(97,1135030261064368161),(101,123709487775768),(102,563016481593065532),(103,247605841542286926641138581510),(106,563003285842821152),(109,103367400792108542871592982),(110,14351922699557398528015),(111,16174653585),(115,792315780986774645906679955490),(118,64987511238522682488291475),(121,11585037196439035723823),(124,264949393471234821048244518918),(126,16175161520),(127,856730678146176996341057290266),(128,48362678168397189192204428),(129,1139547055636545569),(130,1058472920454684786),(131,644071375254192175),(132,16980517037),(134,1657386792527716369),(135,1139547610694828146),(136,1585333595798110240),(137,16912711741),(139,8264798949741574537249),(140,15101190289),(141,17530678889124769464139782),(146,9150666050928168525856),(147,120410080518283),(148,131956093378672),(151,707147614735442062),(152,15772434602),(153,563012631691485213),(154,8855419053355559501905),(155,47834259308566),(156,123155771768865),(157,563012083009683516),(163,63779392602162),(164,486447589735653418),(165,1585335794821455904),(166,1823976541990764550),(167,1841990940500246534),(173,995415378846400626),(175,1080990361922691111),(182,1666456670857748530),(185,932329795529916561),(186,767595368392132897628091768879),(188,66496713050082214595928203),(189,15100780697),(191,747790745615228557737144483887),(196,91819019944070),(197,94018043199622),(198,1139547611097432178),(199,124804368777350),(200,1085466478122246202),(201,14905419600110310195234),(202,92918531571846),(203,95117554827398),(204,66496823744058005826723980),(205,247614305093061500953086279690),(208,194621209362531),(209,15100780577),(211,57181517660198),(212,16980385949),(215,66496823744058005759598731),(216,16980385825),(217,1441290435330703392),(218,8154442783505620492402),(220,9335169526511544582259),(222,8892109854235006476430),(223,58830449360938),(224,563016481592803360),(225,37480390175752495332655132),(226,3991996744684384869592982791661288652735299618),(228,1115169304606629705935590357291068850610380818),(230,12765664863547799822410),(234,222657816199240),(238,129207314800785),(239,213311967363144),(240,10994736881380184383498),(241,11544125578),(242,139103321661585),(243,222108463186019),(245,2312442300355490579888528234397719),(247,4575283451229943226402),(249,1751918947952836614),(250,132506923581620),(251,4612203994514123972650),(252,9187537018878160076914),(253,1441290434928001056),(254,9150666053128802877545),(255,136905372786861),(258,1067448230181216398),(259,1062978718233239690),(261,14831853600),(266,15053047625036465766440),(270,13577348635934796931113),(273,129202415288454),(274,131956831289366),(276,1769933346462318598),(277,8265123215508995792923),(279,12765583798203610259485),(284,52174227224088951577941800193437548550),(285,7637672708777998164110),(289,1139544861982556253),(290,2312442300355490579888528234397714),(291,8634085085592380891150),(292,12081062034),(293,131945288032288),(294,12013682803),(296,8855491059270000443406),(302,139102986346675),(304,139104932561077),(306,277330306866150144393750085666),(313,1121530463137374361),(314,1035913684591624253),(315,32342566095827116572925966),(316,2176927492972508094490),(317,411077715827796721407849408258558233034758),(320,16174678137),(322,1414163272303001611),(323,247606143921333798935885725702),(325,32438948806682),(331,11585118260682304167978),(332,1058466323317891187),(333,4575283480919106191404),(336,129758144512172),(338,1121525515335147634),(339,2515266397298923014271456770277404),(345,68726725247035),(346,21475328048),(347,21475328032),(348,175925887369248),(349,21475229728),(350,129207382007947),(351,1058472921126355058),(352,4828538781645441308013817529345676446766735378),(353,1058472920119132274),(356,1932094273424539674),(359,14942272559708702466054),(360,66528037576736),(362,413),(363,97863179329587),(365,226515569549344),(366,98531328466168114862940166),(367,8043748798918967836787),(368,1053965468308422689),(369,136347831435377),(370,8670956116770867437683),(372,1040455773099507846),(373,4612194978516896579613),(375,604185468637425404153758269522),(381,8782530964222715566986650928168974),(382,777520040665260331767813251119),(383,2211005499581924213504224828604426),(384,123323420671525002857275424),(385,995413179554685074),(386,990912328974418034),(389,311),(390,1035951066040360999),(392,14161666199),(393,16980541628),(405,255041945181199821217651351566),(406,1360130521329647633),(408,108208195993507317894889510),(409,33800682136693030283989992985841264343405891518498),(410,1121528814071767155),(411,1504246261309063182),(412,1504246261309030414),(413,1504245711217672206),(414,15101288605),(416,1008919575892967457),(419,14698602643),(421,1062978718233100426),(425,544998782669348889),(426,113650464570099624745295894),(427,247603725516224686323537100806),(428,129207717552282),(430,707149264002883726),(431,11843296142911737389103),(432,4026925088),(433,1067411941666447402),(435,1396163716931960857),(436,129758143275051),(438,827020116169976890161529176111),(439,6774919089568719059797132448415758),(440,170431214968882),(441,120410953375858),(442,1139547609016713330),(443,118211661160562),(444,120410684416114),(445,1008924524165546080),(447,117661905338483),(449,1540278906014588935),(452,8338441782257879834653),(454,12322934001327489499150),(456,188022327492678),(457,188022327492630),(458,911200040096166724809433808943),(459,188022327394326),(460,503637012683250568798615480422418822086662),(461,8486511133002704478250),(462,1008919576698273825),(463,16617317566374386898572893903430885402),(471,13577312604388730871887),(474,981870487184031777),(475,7626485627223284985430539483054114),(478,54105334093007506828837000),(479,1053965467771551777),(480,8486470661086043594866),(481,8121098313),(482,1558296054712647706),(483,1558296054712582170),(484,1558295504352788506),(485,139104396075057),(488,16711950422),(489,1035951069262037025),(491,8080637785666051260531),(493,1441290985154633760),(496,5387097863744826122273),(498,56630687948822),(500,481918149437308975),(501,13893189647),(512,1080987066341130273),(513,175929444237359),(514,129204025663563),(515,76171182126832587603656752),(516,6936831699963000815044237310640134),(517,8389533755),(518,777520040665255825968759955489),(522,193520556802128),(525,175925820104729),(529,1139539913844940914),(531,194621209395299),(532,175930249535536),(533,129208120270962),(534,15705358563),(535,15436898419),(536,15705333875),(542,86321730297995),(543,1139539913509404845),(545,123155772538913),(548,517946396431958042),(551,1035951070067343393),(555,127008291610831),(557,563012079788089376),(560,13282160193960348811304),(562,109411771653779054783848495),(564,1360149213027319846),(566,26391433527334),(567,124259512541298),(573,20771621605576233810990787261303758882),(574,139104396075234),(577,63228026216470),(589,136905640812658),(591,134155586650226),(597,129207784521883),(599,120410952581174),(601,393248),(605,32989308600346),(608,1657386792527921200),(609,1657386792527724591),(610,134154512908402),(613,9298280541963484111028),(616,16980385945),(617,1666451723256750181),(618,7583686688),(619,16175161576),(621,136355884990579),(627,139104933027954),(628,25233924212),(629,25233924200),(630,1711436585126035516),(632,1711436585663037500),(633,9335137998015349202993),(635,932333094131908747),(636,6510313504),(640,4612194984015663063088),(641,13724936101522781667380),(643,1711436585662906428),(645,1139531664151781490),(647,3691397142),(648,428),(651,1139547610761887858),(652,113648177709826071799431264),(653,47832447205401),(654,9298276035065322029170),(656,1135039055814598703),(657,68723436568618),(660,1080987069696835665),(664,991348),(665,432),(671,1139544860908814445),(673,8389599347),(674,420),(675,424),(676,1139539913441747059),(677,68725986557981),(678,62128917176352),(679,1139547609620996210),(681,127243907139973097386860582),(682,6510305309),(683,1540278906014588953),(684,517970588104056911),(686,9335174030111171895410),(688,123155772473377),(689,14315123789751604543522),(693,15089887040847405711394),(694,3449143),(695,11806479189566281744401),(697,3547451),(699,3186959),(701,1139547610090717298),(703,139102919409821),(706,1139547061006073971),(707,3186971),(713,14499591230488700059682),(714,14647165183078376472610),(715,14794739135668052885538),(716,98967590600762),(717,3187043),(718,175930249535520),(719,10884029392041627942946),(721,132506923581659),(724,132506654679185),(726,130306826485875),(727,463901001343385614),(728,277330306866150144393750110242),(729,3547439),(731,2213825487468602064910),(732,8121098343),(733,129207784521866),(734,9187527986388124172342),(735,3547447),(736,136905372827879),(737,108202661326189092844003375),(741,6510215200),(742,123155503333409),(743,1035908187906162790),(747,8634112117636982063142),(749,3547457),(750,32989308665882),(751,103375628089504463476916294),(754,3318099),(756,63779392733266),(757,66526963794000),(760,69823804979423094368157810),(761,1080944184179867760),(762,5756041752418271895585),(763,9298140911124588765262),(765,27808651491857247890653210),(767,3514703),(769,3187027),(771,1116972981198831736),(772,62126433886240),(773,1139547610090455154),(774,1540287703248683087),(775,103375185313601849316196424),(776,8855473096552094556231),(777,13893189777),(778,1139532214444654764),(779,129207448871085),(781,1080917242319331386),(782,797190466533023773),(783,3514715),(784,914318695018381448),(785,1121525514999603314),(786,1053922586415644778),(788,131951059501088),(790,1612416766616059942),(792,68725987041312),(793,9335174021863693795442),(795,1139547610761625714),(797,139103321718941),(800,8389091360),(801,109411956121223638827786285),(806,139104395690141),(808,481935743771099215),(809,416),(811,1139547609687883890),(812,517964540790104090),(813,1139539913039593587),(814,8338910223695174844530),(816,563012083009585200),(817,463901001410535438),(818,1139547610694869106),(819,436899197002973213),(821,481918149437284378),(822,321),(823,1117015862554853409),(824,132506252083360),(825,25233924197),(829,13892722759),(831,68723436552224),(832,2914855805465093472273),(833,544992736429260838),(835,517946946456313882),(837,1099007517198532722),(840,3800385095994014294027),(842,991336),(844,123155504037921),(846,16174129201),(847,11437373171306787553299),(848,1139547061341659251),(849,15772278923),(850,1058472916428152946),(851,14020088505352482938909),(852,3154378769),(858,8120565792),(859,1085466478256726161),(864,563012083009732650),(869,569518312461471699435135221875),(870,124255217016946),(872,9335174026808475754610),(875,175925820129309),(879,4243233054552609906714),(880,9335137995815252361330),(884,8389091376),(885,15089999657226100555808),(886,1085496718316494962),(888,8634004027399043727402),(889,108207494967626950399967279),(892,927803652155326496),(893,66528037167136),(894,1080987069696131104),(900,63225878470678),(904,491552),(908,80273610948666),(910,927821796849270862),(911,1080987062314082351),(912,2007161),(913,115460667285618),(914,981864992377716826),(916,1008886590141939808),(918,15100805277),(920,1843357),(922,14832754830),(924,3959685149),(926,3624140829),(930,1053968764360220730),(932,11438062316061844717615),(934,491568),(936,14315123789751940145186),(939,91277847448039477437923375),(940,563016480385097808),(941,720660613043462279),(942,12765664862997775466522),(958,13577312604388260962351),(965,129207784562826),(970,9298240000211928080416),(976,127008023109777),(985,194072191393824),(988,14161445043),(989,104576695564622343550132250),(990,1630431714076123171),(992,139096341848096),(995,277330306866190676790396420130),(1038,1135030266030686301),(1039,9150621011627119288416),(1041,981868288160776225),(1042,3449209),(1044,136905372786909),(1061,1058466873409683663),(1064,11142297321521979711530),(1065,175929444130848),(1069,37783396502000237560561704),(1070,11142315338119512449038),(1071,14905419600110645796898),(1077,139104396075240),(1082,3514721),(1085,76472675437228434505547921),(1093,1134987379708313724),(1094,86322065752122),(1096,127008023109834),(1098,16980385952),(1100,139102919450778),(1102,15503843463),(1104,8117288054694580748433),(1105,767614104159968363109610283046),(1111,15772278926),(1116,139103322202272),(1117,3449175),(1118,1396179110363324438),(1122,3416445),(1123,1139544861982433437),(1124,76472675473257231524511897),(1132,16980517040),(1134,16175046832),(1135,8486430074260350001227),(1138,126454307012669),(1141,1396179110363324454),(1143,136905372786914),(1146,911198831170329092483483123760),(1149,13577348635934797389871),(1151,120410080493651),(1152,3449203),(1154,118211392684167),(1162,129207784530090),(1163,15906496654),(1165,1441218404366417937),(1167,1139544860908757149),(1170,78620316352528),(1175,13355929156955920621615),(1178,129207784661199),(1180,16175136971),(1181,13208332681418425950255),(1182,15053101674829869383732),(1184,129207784136843),(1186,129207314800782),(1191,139104597450972),(1194,139103993299132),(1198,3481963),(1199,139104060407989),(1201,11585073225236054728730),(1203,3416427),(1204,15101296785),(1206,108202698242195238399959087),(1207,139102985756733),(1211,206716307046497),(1219,131951059410991),(1222,62128917282895),(1223,3449191),(1226,14698561690),(1235,1139514620849135674),(1251,118207634554904),(1260,129207314800838),(1264,111829881506892948957519927),(1267,4125806661722910743014263376384913609589063714),(1268,563003285842837578),(1269,139104865886438),(1271,139104597278893),(1279,136905372786864),(1284,16175136989),(1291,13893157009),(1295,1116991675178483832),(1299,132506252083345),(1302,13355924648408021327914),(1303,100949475365906288218857546),(1305,15772278929),(1306,986392234323968155),(1308,3514711),(1309,124806650757288),(1324,15101296673),(1325,12685041810),(1326,1044962122311319758),(1327,129208053055695),(1328,8486470663288824971398),(1330,15089999657227509891106),(1331,9298212975316300472413),(1335,1139539913106366621),(1344,1035941169227751463),(1346,127000640020519),(1350,8265123242997524987979),(1352,139104396075113),(1356,1139547611097555175),(1362,128646484713515),(1367,113813011087375),(1381,1117019159478525991),(1382,981902926401323098),(1387,139104060145821),(1389,8523364149783218512006),(1390,139104932995303),(1394,120410080518298),(1404,6936696433977169445009),(1405,1117021358501781547),(1409,1139539913106604205),(1410,129207784677578),(1415,11807051242930184871984),(1417,1080992560945946667),(1421,8855211862487154671756),(1424,15906595026),(1445,1441220607819079727),(1446,136905372819687),(1447,1135035757279698987),(1456,8486484144393913065499),(1461,55616380669045303061651592),(1462,56825306493165181198278796),(1463,1139531116342124698),(1466,203417369329699),(1475,139104597401825),(1482,136355616964829)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2398281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2c2f985a305dd 0xae0c7833b071a 0x13bc01582f515c9 0xd6c28881470bfe) (w 0x55c4ca871d00ea 0x2844e3823f02e6 0x11bc04d824d0022 0x63c38c816902ce)) (q (w 0x5641a380270e52 0x16c57240118052 0xae0ac80f102ae 0x1a6421e80d90e11) (w 0x27c1fa8304813f 0x4401585cd0136 0x17d439440118052 0x158407881570106))) (q (q (w 0xd1c01380110886 0x2f2008c02902b2 0x4409581230bea 0x4601383470052) (w 0x104c267861d0e09 0xcec19c836f05ee 0x1c43854029876a 0x1604074809b02c6)) (q (w 0xa403f807d0006 0x1a9436687bd088e 0xb2c1da80c50156 0x151c4ae85110bfe) (w 0x136c12783328057 0x40c189867309de 0x60c0e8828d0226 0x112411f86df0d0e)))) (q (q (q (w 0x19f42df89010056 0x10ec16a85330a8a 0x9c1c5839d14c2 0x42c07d81390022) (w 0x3141d084430136 0x161408986868057 0x10b439a831b0d9a 0xac3d08343115e)) (q (w 0x4e40a9809b074e 0x110c078856100ae 0xae008812d0216 0x1f9434387210121) (w 0xa4c085809b074e 0x44096802b0dfe 0xf02015c4430272 0x19ac34387df00c2))) (q (q (w 0x1ca437f822b0526 0x110c0788057004e 0x104c1c4870480e3 0xcec19c844705ee) (w 0xe8408282cb0052 0xa61da83770782 0x58c37787010581 0x17fc01485730b7e)) (q (w 0x17d405585110a66 0x26c1ce807500e2 0x564015817302ae 0x158409c8011004e) (w 0x138a014c44301e2 0x6ac210839906d6 0x1c144758941034a 0x16fc4808163051e))))) (q (q (q (q (w 0x1a1c22485330a8a 0xae08586df047e 0x1a3430f84ed01fd 0xb542888113103a) (w 0x81458d84a3095a 0xd0c038c3250922 0x441da802b036a 0x42c04d80570272)) (q (w 0x20c0ab805100be 0x110c07885610052 0x6d4038402b82b2 0x26c00883430d0e) (w 0x55c028805f0216 0x3c42b080290106 0x1bfc14981590886 0x208a014c1390056))) (q (q (w 0xbc566402b805e 0x22bc312405181e2 0x15c0d6827903b2 0x4bc2e7810b111a) (w 0x56421e87a102ae 0x17e045809b004e 0x4402f806300a1 0x2940e3803e80c7)) (q (w 0x4840d7403f8146 0x20c034803e80e3 0x9c0ac80f100a2 0xae008802a80a3) (w 0xd8a048c11f0331 0xc5c312832503b2 0x62c38c871d0262 0x5640488725031e)))) (q (q (q (w 0x10f40318011004e 0x189204fc05700de 0x122c11f829507d2 0x63c0c587191116) (w 0x16fc2b982c0814b 0x1cbc3f580b38a66 0x1e1a05ec23f07d2 0x2f43bd877f0ca2)) (q (w 0x2d4076835b040e 0x47c0688b6d051a 0xffc18f80a50156 0x27c1ec831902b6) (w 0x26c013802b00ae 0x440318051087a 0x1732015c02900de 0x1460ac87190122))) (q (q (w 0x1f9c265871f0dd1 0xec413180b906ea 0xf0404880b7027e 0x1bc059815b06ee) (w 0x17c39480ab023e 0x26c0088027087a 0x15c3c087db0e4e 0x17e0ac80290056)) (q (w 0x1c411d870902b5 0x364078837b02aa 0x26c015878100be 0xae014801102b2) (w 0xf4a02fc12109ed 0x15c013866315b6 0x55c03a805900c7 0x1aec10f8729023e)))))) (q (q (q (q (q (w 0x3c402f8057004e 0x261a02cc1590d32 0x1d4031821711ba 0x26c1f0811f02ae) (w 0x56402b805f00b2 0x16634c80f1004e 0x9c0ac811f00b9 0x1a640788027022e)) (q (w 0x17042a1866e80bb 0x30c19c831f0a52 0xb2c28883ff0bfe 0x55c03a86cb05be) (w 0xd0402e800b0242 0x9c0ac805902b6 0x1d3202cc69901e2 0x80c15784ad130e))) (q (q (w 0x50c131828d00ae 0x3c40ab804f027e 0x48400880590d32 0xa40ac802b00ba) (w 0x55c027805b064a 0x4402c869901e2 0x564015805d0242 0x13344c3404f8052)) (q (w 0x41c1a1405b842e 0xc8c44883d300b6 0x26c08b8091063a 0x164027805f00ae) (w 0xa4015869901e2 0xa6008802702b2 0x5641d2872d00a5 0x594358402b8052)))) (q (q (q (w 0x5640ad841e809f 0x1c2c066870c80a7 0xf641fd811302ba 0xe8c0ac889514b2) (w 0x14e1d280cb00a6 0x9c0ac831d007d 0xe94029808b0c26 0x4601580290022)) (q (w 0x2042013c2210dd1 0xf4051402985c6 0xb542e880788057 0x85c46c888a807b) (w 0x1354259859d0be6 0x4438c82d50ba2 0xe406b405380ae 0x85c1468093028a))) (q (q (w 0x5bc00882bb056e 0x24336806d010e 0x16bc06e856280b3 0x9f410d87b70fe6) (w 0x1c4425982950522 0x16e11e8235030a 0xec2598217014d 0x56c02d850b00b2)) (q (w 0x48c00888eb04d2 0x21c0b780f702ae 0x21c482830b035a 0x2a9201dc05700a6) (w 0x12ec1b087710796 0x4431887770c12 0x164148803c80b3 0x1da43b187130ed6))))) (q (q (q (q (w 0x2414008803b0ece 0x3dc0ab81230216 0x15c029808702de 0xa3437080be8077) (w 0x2a3417b866b0bee 0x16a4004403d8022 0x153428587ff037a 0xf43ef87af14ce)) (q (w 0x15c00883c50792 0x56c288861f0216 0x5bc0ab8123120a 0xb9c1d0835b010e) (w 0x1b843ec403d81ee 0x19ac09a828d052a 0xf43e587d10b96 0x15c00882e705be))) (q (q (w 0x55c091810b120a 0xf6043816f01ee 0x19ac3fe815b12dd 0x18c436f81d90292) (w 0x1f743d687cf0fea 0x48c02b8011007a 0x24140b781570216 0x49202cc0f7010e)) (q (w 0xa3429e86570942 0x29bc00481b7050e 0x4c008815b0a16 0x73c48a85ba8013) (w 0x1ff40048449085e 0x1f743f487cf0c62 0x182004c0570022 0x16400482e705be)))) (q (q (q (w 0x55c08581230076 0x3dc043890502de 0x74030400980a6 0xec004876d007a) (w 0x145a004c05301ee 0xbdc164403b894e 0x41ad87870a22 0x3dc17382df0742)) (q (w 0x6344f5403d8efe 0x18c43c780850f12 0xf43bf815b0022 0x42c09189050ef6) (w 0x21c0b780f702ae 0x18842dd405980ae 0x10bc16580250bae 0x1e140d6805905be))) (q (q (w 0x1d7c3c0877b007a 0x55c08581230012 0x14c04380f7120a 0x2282004c05702de) (w 0xc7c09f403d8632 0x8a029c4cd00de 0x27410b80530442 0x14cc2d9803d0b76)) (q (w 0xf04530842f0176 0x47c0b7800700ae 0x3d4097808b00ea 0x18241468af8807b) (w 0x5bc02b80110046 0x1c4202cc0bb023e 0x26409e805b851a 0x4405d805900a6))))))) (q (q (q (q (q (q (w 0x3d4097811f02de 0x96409e40598012 0x14e029806f0d6e 0x27fc06f822d0019) (w 0x3606880d30762 0x5bc00680530191 0x8a006c0f5023e 0xf402c800d09aa)) (q (w 0x2600480570022 0x20c002816f007d 0x2421e80f100d2 0x36008837c8013) (w 0x299c1ba87231005 0x1fac397839f082a 0x21d43d787d10ede 0xf600880210a22))) (q (q (w 0xef4002865d00ce 0x1d6c091800d0216 0x58c38281590022 0xb8407783bf0072) (w 0x16fc4754005881e 0xfe3fa81ad0a66 0x1ebc38480e30391 0x141b2803f0112)) (q (w 0x1cbc3ad81230fa2 0x1e1c02b876f0fd6 0xb841df81630e0a 0x103c0ac80110042) (w 0xad410c80ce800b 0x9b413f81a50356 0x16fc16a85d10a1e 0x8cc01e403f8a66)))) (q (q (q (w 0x1c240e4835b0a1e 0x15c3c387d10f5e 0x1fac00880210ede 0x8f4135403d8e5e) (w 0x16fc01f803d00a7 0x15c3b787eb0a66 0x10f406c80410f0e 0x103c1df81630e0a)) (q (w 0x14cc2df8052807b 0x92412d8b6c807f 0x141c402405394b6 0xa341ec84ef0a6a) (w 0x16424184c480b3 0x2314080817916da 0x1f4401e83110ca6 0x14c21e80d90106))) (q (q (w 0x14312812100d2 0x1c140ac80110042 0x103c17083bf02c6 0x20c0808178807b) (w 0x18940908069087a 0xefc0b18705000a 0xfd4207815905c2 0x160b18705007a)) (q (w 0x3445b683210281 0x72c007403d823e 0x25c5b584cf04be 0x2374048400f8402) (w 0x8843ff803d001e 0x1d429982fb042e 0x1405580eb06ba 0x1c143b780570f0e))))) (q (q (q (q (w 0x1cbc17083bf02c6 0x160ac840f0fd6 0x3e3338329045d 0x19dc28182530a1d) (w 0x12c0df403d83aa 0x8cc16b40498092 0x12e0d685c304de 0x702029c7c109f1)) (q (w 0x1ecc0a54059852a 0x22ec1aa839280bb 0x27fa02fc8250ada 0x180c0ef4063842e) (w 0x22ec1f183490bbe 0x19e2a284f90b96 0x1a611f83650efd 0xd3430682d3003d))) (q (q (w 0x1ed43eb88090ff6 0x1d8c3b58066803f 0x6e2cf801a80db 0x1c6213814f0c69) (w 0x2b5a03cc6730fe1 0x13cc50f40878942 0xa3415482ab0572 0x1eec3c34087810e)) (q (w 0x16743db40918f02 0x150c3c740938ef6 0x142c2cc40978f1a 0x52c3c0407780ee) (w 0x27617983b68133 0x1e0204fc17d0c75 0x1692051c78d05a2 0x89c00d40a5829a)))) (q (q (q (w 0x147200dc291051e 0x2ae2158b050606 0x2d621a8437075d 0xc9200dc01b056d) (w 0x99434a40b780de 0x2ee210849e8173 0x2f60c084690e65 0xa34149864d0de9)) (q (w 0x31622d87b6817f 0x884064c21d00d5 0x1e1c3c4878f0926 0xb5432f87830f1a) (w 0x28e05187888197 0x8fc35a86fb0035 0x1fdc3f4872b0eda 0x15142b682d50ba2))) (q (q (w 0x10e421b84f08037 0xf1c20284ec819b 0x1b540f2878e81a3 0x9c429240d38d62) (w 0x186c3bd40d78936 0x3a610b80fc81bf 0xf52075c4a10a2d 0x193447240ed960a)) (q (w 0x148c3fe40f1851a 0x1cbc360873e81eb 0x91a07bc183030e 0x1b5207dc85d000a) (w 0x143ef40ff86a6 0x1c60c38070800b 0x3e200cc1f70031 0x90411b801905b2)))))) (q (q (q (q (q (w 0x1bcc13785d708aa 0x1e1438b8783035a 0x263c2b687870ebe 0x36c3bd40198a8a) (w 0x1e3206dc7850efe 0x1e14080c7890b72 0x2041148578820f 0x278208fc015022f)) (q (w 0x47a01bc0e5006e 0x1e3a090c043015a 0x1e04096c77f0c62 0x11fc277853e825f) (w 0xf641dc83bb028e 0x27a2098c65312ce 0xb3c0f3413586ca 0x24e419f413d93c2))) (q (q (w 0x1e1449d84510596 0x1e3a09fc7450de6 0x34204cc77f0132 0x9d45b08289039e) (w 0xf5a068c7cf0f0a 0x4ae005812b062a 0x1c4072804b026d 0xb4c2e186910d3e)) (q (w 0x14cc2df8475035a 0x19a025c545131e 0xf9c35340678c62 0x182c3dc857a826f) (w 0x50e275878c8283 0x36a0a2c6111275 0x25b2070c6d501c2 0x1e143c6877b08a6)))) (q (q (q (w 0x39403841478f12 0x8407f878c8293 0x52e008802081ff 0x96053802505d9) (w 0x29e2e186910291 0x212a0a4c1330e05 0x54e1fa893502da 0x55621089e10855)) (q (w 0x50c2ab8a8506cd 0x38c1ab41438daa 0x5b6217893482cb 0x14cc00d85bf06e1) (w 0x1e2200dc0a3047e 0x23d2051c7850b72 0x123c24882f50eba 0x258c0e782b10912))) (q (q (w 0x604160810b0892 0x364071826909a6 0x187c2df85731202 0x14cc2a2850f0cbe) (w 0x4421782d50a22 0x28c0bcc23f0296 0x15a00dc16d0036 0x5b616a85d110a6)) (q (w 0x9bc34f8045023d 0x8840d6866310a2 0x5b40a5816900ae 0x8fc29985b30b7e) (w 0x1f9439d88090ff6 0x6e193801b0f1a 0x2ca0bec12500ad 0x6b43f4844f0246))))) (q (q (q (q (w 0x5f40a580e300ae 0x9a40c0850f01b2 0x2ce11f85330b7e 0x28c059817902f9) (w 0x15fc00f40a38036 0x52c0818a2f05ea 0x189c2ff8a3902fa 0x20243fd82d50a22)) (q (w 0x6c05187e50f6a 0x15a00dc42f0372 0x154c2ea401f8df6 0x6b43c6845310a6) (w 0x2ce16583448147 0x28c0b489250d06 0x1e342298057035a 0x6c3c087850f12))) (q (q (w 0x1bec3f040a3864e 0x183a0bcc05700a6 0x19d42f68503070a 0xa3c0bec5970b26) (w 0x117c201872b0522 0x61e21a85b908ba 0x1d6c26281230019 0x1b0c3a485f30466)) (q (w 0x13bc0c380230802 0x14c451c85d10b7e 0x144416a85330d2a 0x52c0b48159064e) (w 0x149c006c1670142 0x16e43f0418b8d46 0x5e40c5818d8fba 0x5e6051801b00ae)))) (q (q (q (w 0x9a20c5c4d51011 0x74422a818f819e 0x11b40d385bf03ae 0x48c32e84210a66) (w 0xe43ad80ef077a 0x2841ae86070026 0x40c0b386a30116 0x62c0ac80110cde)) (q (w 0x1fec02b8acb0442 0x5e43f287f11012 0x49401cc01b0146 0xe1c14d40a380ae) (w 0x61c148877d131a 0x29a077c45d0806 0x57c3d882250d3e 0x16fc4c780ef0fee))) (q (q (w 0x14c451c85d10cbe 0xb5429985450d2a 0x149c053c1070a22 0xe402b80a30296) (w 0x1a0a077c4750036 0xc343d4881f05a6 0x52c07787dd0fc2 0x28e02b80390146)) (q (w 0x263c34f80710b85 0x1c629985450b7e 0x52c195807f00fa 0x2b2c1a68221024a) (w 0x1f943da88090ff6 0xe402b80a30f1a 0xf6a00dc01b08ea 0x6e00d80398cda)))))))) (q (q (q (q (q (q (q (w 0xeaa051ca910d29 0x6e00d80ef8022 0x1bec060c0c10e21 0x49600d8057020e) (w 0x3943ad810b050d 0x86c01182250446 0xa542148403130e 0x28404a8673001a)) (q (w 0x1a8c0a5815902ce 0x15c16a867d0ba2 0x49400d8107031a 0x1a44072814c801b) (w 0x1ec411281930d3e 0x86c39987f702be 0x10a427f84030432 0x19cc02b80a7052a))) (q (q (w 0x52c23a80950a62 0x1744083801b024a 0x14cc2df82d50cfa 0x13fc073400d801a) (w 0x14641e1829509fa 0x1c9c3ed87e10fce 0xb542e8867d001a 0x15a006c01b020e)) (q (w 0x102c40840a78806 0x6c006878d1012 0x18d4213893a801b 0xd142b588eb0596) (w 0x86c2df898f051e 0x1514388808b0432 0x6b436486b50a66 0x1cfc3f987fd0d52)))) (q (q (q (w 0x251404c40e78f1e 0x1aa449282d50c4e 0x15c0738641064e 0x1a52073c01b08ea) (w 0x189c18086eb08b2 0x1e143c7877b05aa 0x33a092c7170f06 0x9b4134802101ca)) (q (w 0x1b2434881ad0012 0xa5404987f30ffa 0x86c2e885bf0226 0xb5429987110432) (w 0x49402b86a90d6a 0x1f9a049c0e70036 0x24c3c080e78c82 0x1d42d740938036))) (q (q (w 0x496085828302ae 0x49413c827d050d 0x9a413680d901ca 0x14cc34a85bf08b2) (w 0x1e3c3f987fd035a 0x1d320abc14b02b2 0x2bc12282a30432 0x116427f826904da)) (q (w 0x1a542a185310b7e 0x1e0c3c281ad0a66 0x494143415f8e2e 0x9b406c80e502f3) (w 0x14cc2df81ad04d2 0x177a0c6c74d0436 0xbc417985e50eb2 0x634395826510be))))) (q (q (q (q (w 0x10d427e84ff0432 0x150c298874d1472 0x64e14a85110d2a 0x12d400d815702be) (w 0x24c02b814b02b2 0x63402b400d801a 0x1f6c3ee87e7052a 0x5640a5800d0f02)) (q (w 0x5e2006c01b0126 0x9a406c80e50436 0x14cc2df826d0e9a 0x55e0ac814b0127) (w 0xa5402b8acb0c82 0x1e343f888110ff6 0xb2006c01b001a 0x17441ed81a90df6))) (q (q (w 0x6e02b800d05aa 0x1b220bcca270d61 0x5e42ce8199944e 0x6cc35486b5042e) (w 0xb542e88057003e 0x107a00dc01b001a 0x2254006401f972a 0x83a0cfc01b02b2)) (q (w 0x261c080874d04fa 0x16fc0d682690b66 0x100c3d841018a66 0x9e40eb827d00e2) (w 0x40408c8147024a 0x9a413680d901ca 0x17440ac800d035a 0x263c29985bf05aa)))) (q (q (q (w 0x15c23a80950a8a 0x1c600d814b033e 0x1e143fb8b4b0ff9 0x67c16a85d100e2) (w 0x7c006407180ae 0x6e00d807102b2 0x1d3400fc2170ce1 0x40a038c7fd052a)) (q (w 0x15c11082bb0352 0xb542e88809001a 0xa54053400d8036 0xb542e8800d1022) (w 0x3600d88090f1a 0x1fec23e84210661 0xa540ab859c812b 0x17444c780951022))) (q (q (w 0x15c56582d50a8a 0x6c3fd87f10f1a 0x153c0ad400d801a 0x5d43c4401b8076) (w 0x14cc2df84d50077 0x24ec04780b2812b 0x135401187f70be6 0x25408784210d46)) (q (w 0x3402b8545131e 0x10e421984de814f 0x4060a287f68167 0x108400d802109aa) (w 0x263c0538095021e 0x29e00680570a8a 0x7a40f080af0149 0x9b402280150306)))))) (q (q (q (q (q (w 0x198c42888eb04d2 0x6944f34015835a 0x8fc14888eb051e 0x100c00a87850e56) (w 0x4452f40a58442 0x100a092c0a70233 0x11d400ac221002a 0x5143f480a4828b)) (q (w 0x149c006851508ea 0x16cc16a85d10076 0x151448085330b7e 0x5a408b403b80ae) (w 0x1c6c16c80450d3e 0x198c428877b0f52 0x16cc0d685c31276 0x15144c785330b7e))) (q (q (w 0xffc28b40458296 0x113c3d6877d0922 0x197c11080450fba 0x34087842105aa) (w 0xec08784210202 0x263c053814b024a 0x11600680570a8a 0x29204ac09500ad)) (q (w 0x2e1a052c23f0166 0x34022803b09ce 0x11626a80c08077 0x29e26a859d1015) (w 0x15c022c0450495 0x1e22080c03b0183 0x174423a8785002a 0x14cc2df85b305aa)))) (q (q (q (w 0x294405410f80ae 0x16fc2d982d50ba2 0x2962a289010a66 0x52c06c80e30581) (w 0x143c092c5730b7e 0x148c34381830216 0x8fc05980a5052a 0x14cc2a28901021e)) (q (w 0x145423a810100ae 0x492052c03b001a 0xea4371410f8216 0x202c2a687b6828b) (w 0x198c1658aae828f 0x263c3fe85211276 0x135440541578a8a 0x116c31887d282b7))) (q (q (w 0x44c388417582b6 0x1edc02583d0833f 0x69e32080570ffa 0x108422282cb13b1) (w 0x263c3c281ad126a 0x6320d7c0570a8a 0x6de0a581b582b2 0x3340db81dd07a5)) (q (w 0x10840ab81af052a 0x40401d8935061e 0x55e02b82d50d1a 0x28bc234849106d1) (w 0x1e243bd81ad0efa 0xb5432f87810f0a 0x14442ff85330b66 0x4040a58157035f))))) (q (q (q (q (w 0x12c3db41b980ae 0x3340da41bd8ffa 0x55c0dc81bd052a 0x294080814b00ae) (w 0x6d616a868d0076 0xa540da84030fed 0xec0ab81b9037a 0x1744080814b014a)) (q (w 0x22ba0abc05705aa 0xc9c3c08169124a 0x4c44541b58202 0x1a7c0eb835d022e) (w 0x198c045802f0e1a 0x15540b481ad10a2 0x1ff429080c30fb2 0x16cc0a5873f0fce))) (q (q (w 0x4e19385330b7e 0x3340db8a3307a5 0x1a343518013052a 0x40401d81b505aa) (w 0x6bc009c15700ae 0xbe02b81010296 0xd340d7c3dd0829 0x6dc3fb87cf0f5a)) (q (w 0x1a3414a80cd0c4e 0x12c3d441b585aa 0x6f40da81b98fba 0x15c0ab8013005e) (w 0x4040a580a50076 0xbe1d480648027 0xba032c1190201 0x404017c1590e5a)))) (q (q (q (w 0x51208cc00d0026 0xcf40db870302ba 0x68c009414580ae 0x5243e741578202) (w 0x3340a28157036e 0x15c08c81bd052a 0xec16a868d00ca 0x4c080814b014a)) (q (w 0x6b44754013801a 0x16fc032c7fd0077 0x4062ce80a58a66 0x1dfa08cc0730025) (w 0x4d63c0878f026a 0x5a417a89250685 0x52c1938781026a 0x474001858a828b))) (q (q (w 0x177414280e301ca 0xe29985730a1e 0x1a7c072814f0601 0x17442ce80648293) (w 0x53e29985bf05aa 0x55e009842f0b45 0xb542e881010259 0x1e042ce87e68203)) (q (w 0xb542e881570202 0x15c009842f08fa 0xcec03a835c8203 0x16ec3ad82f50e32) (w 0x1ac409582d30246 0x10bc3c281390ef6 0x55e0a5801102b2 0x104c10683371501))))))) (q (q (q (q (q (q (w 0x124409282b304de 0x73c34384890216 0x19429182950306 0x2cc09585bb05ea) (w 0x14cc2df8157047e 0x151448085110bfe 0x59c05081690022 0x46402b842f08fa)) (q (w 0x1962032c1010026 0xbe407280e30236 0x1e3c09a80db07ba 0x36e38b877b0efe) (w 0x1a1c08581251179 0x29429182950306 0x19426980db047e 0x28e429985bf02c6))) (q (q (w 0x442a289010a22 0x10bc23e81010296 0x196009811900ae 0x1943c0830d11d5) (w 0x19602b85330b7e 0xb2c1d081511329 0x11bc1b984211276 0x1ff206dc545131e)) (q (w 0x36e06d87850c82 0x85c00481130571 0x3541a780fd0d62 0x17443bd877f0f1e) (w 0x188c0fa40d585aa 0xcbc10f866281fb 0x1c34004836d0d92 0x3f4210893b001e)))) (q (q (q (w 0x17fc3db87fd0fb2 0x15144c785110c3e 0x3a433f400f8036 0x6c06d80d5001e) (w 0x15c08c80650026 0x2435d400f801a 0x1f9c099856f0dfe 0x36c00787cb0f02)) (q (w 0x46416a85d10036 0x3e02b800d00ca 0x1dec3c782d300cd 0x6e3c187810f0a) (w 0x174400d859d0379 0x19408c805705aa 0xd82007c00f0042 0x128431b828d00aa))) (q (q (w 0x1940068013001e 0x1e142e1877a801f 0x1561ff844e8037 0x15402587ab036d) (w 0x18dc210828d0036 0x263c250847d0a2e 0x52c00680130a8a 0x46402b8065001e)) (q (w 0x188c0c884ce8097 0x25b421086b108a2 0x1e143bd801b02d2 0x15144c780130f02) (w 0x194007814b001a 0x2da02ac11900ae 0x19e251830907ea 0xf74159869d0e99))))) (q (q (q (q (w 0xf4c22780670f9e 0x1a3414a80cd036e 0x1540de81b905aa 0x194007814b0096) (w 0x3e08c801300ae 0x12e0198171033d 0x8402585590efd 0x3c3c2877b0746)) (q (w 0x464217801308fa 0x11f40a7404b801a 0x15c025842f0026 0x1561fc80ea8097) (w 0x844b6845109ad 0x15144c780570746 0x4c08c87850ef6 0x69c032c00d001e))) (q (q (w 0x4c006804b00aa 0x382025c00f0232 0x19e2888a390752 0x2d8409281ad04dd) (w 0x240426985330b7e 0x42c11f80110a8a 0x148c0c1872d0d0e 0x19c11f80a5052a)) (q (w 0x464217847d00ae 0x12c0ac80330296 0x19e0068013001e 0x6f406880cd036d) (w 0x1a342b9861f00ca 0x15c16a85330a22 0x1cb420f811307b2 0x52c019806700aa)))) (q (q (q (w 0x464007804b02b2 0x1e22006c00d0026 0x3e02b878d0df6 0x16440580530fc1) (w 0x62c00780570df6 0x6a40d9400f80ae 0x1bec16a802d0ba2 0x15c0c5800f00ae)) (q (w 0x54c32c877e801f 0x8443bd84130242 0x7a4133877d0986 0x38c153827b03e2) (w 0x17c12a845f01ca 0x1a5432f85b31202 0x14cc2a2874d0a62 0x150c0b4816305aa))) (q (q (w 0x1e243c081390442 0x52c02b87170f06 0x83417d4013801e 0x42c2ee84490562) (w 0x23ac05981810582 0x15cc48080d901c6 0x14cc2a2850f0b7e 0x4c016c23f0296)) (q (w 0x25a009c00f00ae 0x3c00880ff0a92 0xbf421440138026 0xa542ed85bf0ae6) (w 0x15c01680128097 0xb43c64013801e 0x3e02b800f0026 0x172a009c039012d)))))) (q (q (q (q (q (w 0x1f9c39f84eb013a 0x1ad41ed859d0432 0x174425a80570876 0x3400982d50cfa) (w 0x21c36b870a8073 0x204202cc2d50ba2 0xe402c80658b3a 0x3400982d50ba2)) (q (w 0x85c0bc4013801e 0x15c3c686b50d52 0x66201cc013001e 0xf6c2ce891b042e) (w 0x1a8440840598d6a 0xb542e880590b3a 0x3c02b80130072 0xe60918ae48027))) (q (q (w 0x25a02cc08f05c9 0x9ba033c78d0146 0x19a043c0e50356 0x4c0078057005a) (w 0x1a8c0638194801f 0xc4345849f113a 0x13a43bd845109de 0x1754412808512ee)) (q (w 0x11f43c4878110a6 0x34007842b00ae 0x18408285f08027 0x2e2000c42b0002) (w 0x1c443998219051e 0x1a52018c4d50d6a 0xc43f085cb05e6 0x11f421d803189aa)))) (q (q (q (w 0x3400780570856 0x11f40c540138026 0x15c006800f0856 0x108c15f40138026) (w 0x4e007800d0026 0xc43c480850ef5 0xc409740618f2a 0x10ac21d8061126a)) (q (w 0x4c006800f00ae 0x202422d881080c3 0x4c02b80610f1a 0x172c3e3897680c3) (w 0xa5414787e70e7e 0x19f438882190132 0x10ec16a86b50c4e 0x18437684b500ae))) (q (q (w 0x19e009800d001e 0x1f5c3f286311021 0x4c03086ed00ce 0x16ea030c00d001e) (w 0xde405582bd0612 0x403082bf0a3a 0x3c006842b0026 0xafa009c0ef0003)) (q (w 0x3c00680131172 0x107a030c00102b2 0xafc28e83790156 0x56400880610026) (w 0x6006800f0002 0x2972007c3ff123d 0x214c3c4401388d6 0x121c18c843e80c3))))) (q (q (q (q (w 0xa82033c4a70542 0x82c29b4085894e 0x14e2047c50d094e 0x137c27785370c2a) (w 0x23c2538061047e 0xb542a285d11202 0x14e2047c4210002 0x137c27785370c2e)) (q (w 0x24042548061047e 0xb542a2808f0ba2 0x186033842100ae 0x1f82047c20b12bd) (w 0x2a6402b806109aa 0x196a030c00d0002 0xed204cc0610022 0x52c006813902aa))) (q (q (w 0x3e286800e813b 0x240426f80690bd1 0x12a446340698a8a 0x1a427782731476) (w 0x27400781670142 0x10842a289010132 0x52c006800100ce 0xb402b400f80c2)) (q (w 0x3c3c0806100cf 0x2141fc843e801f 0x216253895e80c3 0x2141ac8a3512a9) (w 0x2c0a04cc00f07de 0x3c1f780990612 0x28ec1fc80848133 0x25540d482ac810b)))) (q (q (q (w 0x184042819d07f2 0x1a40104085801e 0xfe44f784ef0746 0x1842108099010a) (w 0x3b2007c001001e 0x23fa030c3090956 0x8fc22484e30216 0x1e22034c5451202)) (q (w 0x121403440858df2 0xd2a04cc421039e 0x1ec204ec08d061e 0xe437b40a3818a) (w 0x1e043c7877b05d6 0x4e400780990f12 0x73c0f18069024e 0x184210848d013a))) (q (q (w 0x1df43bd40398612 0x24042718035047e 0x1e5416a85450cbe 0x2c84008845706b6) (w 0x15c01c84910b5a 0x184210800f001a 0xd60068001169a 0x3c3ca81750495)) (q (w 0xe401681448073 0x37c0d74069801e 0xb43c0878f0efe 0xb5431380390133) (w 0xd4007805700d2 0xd6000800d169a 0x65c094845b02b5 0x1a4046824b00b2))))))))) (q (q (q (q (q (q (q (q (w 0x7fc01a800f00ae 0xe601a800d0002 0x18a4004854b0e0d 0x51c14a805708b6) (w 0x16600780390dfa 0x8240eb814904dd 0x1ccc3f686270b7e 0xb54299867f0a46)) (q (w 0x8402b845b0146 0x8fc073814700b2 0x7fc01c800f0dfa 0xe601a800d0002) (w 0x19c00882990271 0x7fc03440598072 0xd4006800100ae 0x189c04c406980b2))) (q (q (w 0xe4007805705aa 0xd40ff806900b2 0x67a01ac00d0002 0x3e01a800f0e62) (w 0x401a8067005d 0x1994096400f801e 0x5d40068001001e 0x199449a80570f2a)) (q (w 0x3c00680010856 0x17440538084806b 0xd402b879505aa 0x34000800f0cca) (w 0x4c18481f8806b 0xd415f83a3126a 0x3c00680010856 0x2e005878a8027)))) (q (q (q (w 0x2c01ac37d0585 0x182005c42b126a 0x1c17440398856 0x2c01c842b006a) (w 0x3c00680130022 0x1c15281f4800f 0x34000800f0856 0x1b9420d87048003)) (q (w 0x2e1258056800f 0x17a2006c4d50ffd 0xe3c07c84e304a6 0x115407280e308d2) (w 0x1e2400c81ad1276 0x1e143a286f30f0e 0x263c29985b30f06 0x15c00085451202))) (q (q (w 0x1ffc00a87f4801f 0x16fc2d982d50ba2 0x4e02b80010a66 0x1b7c38480bd021d) (w 0x8fc059801303b2 0x16cc04a814b001e 0x15c2a289010a66 0x76401d80f4801f)) (q (w 0x11e401b4013847e 0x1c243ae804d01c6 0x2784288861f0892 0x24040a5836516ea) (w 0x60c05e40158a8a 0x1f4c09884f88033 0x2dba01ac10b1132 0x4c40e6403786fe))))) (q (q (q (q (w 0x8401b87d305ee 0x1ec419686c30012 0x1f843838023006a 0x42c146829309aa) (w 0x340ec86df07d2 0x144430f85330b66 0x6a43834009847e 0x341f484d50526)) (q (w 0x8fc00080570012 0x190440240098016 0x148c429880a801b 0x8fc004800d03b2) (w 0x15c16a85d10016 0x20c01540098002 0x232443d80510b32 0x1d6c09c83ff00de))) (q (q (w 0x1dea006c1590b9a 0x1dfc3ae808905ee 0x1e1c085888d0246 0x5a4358800d0057) (w 0x144430f87810272 0x3c0d880010296 0x6941ab400d8012 0x11a4147829101c6)) (q (w 0xfa401ac0430e12 0x1407d81d90dbe 0x151448080b30b66 0x14cc2df823f010e) (w 0xde110814b0002 0x24043e8813d0029 0x217200ac14b0a8a 0x76436f83e9006a)))) (q (q (q (w 0x88401b88b9002a 0x240405981590b66 0x16fc11f80870a8a 0x560a580010a66) (w 0xd636f810f0e11 0x8fc05980150ffe 0x3c21d8019001a 0x151448085330b66)) (q (w 0x36004800100ae 0x112c1ae808d0311 0x1ac4045889d028a 0x173409c8169080e) (w 0x2400784310f02 0x124c11084c108a2 0x197c3c3800d0f1e 0x1e24000805705aa))) (q (q (w 0xbc064878c801f 0x1e3c1108493001e 0x197c3c187870f12 0x64006800905aa) (w 0x15c00085330b66 0xb542e88b0e801f 0xd4007800d0002 0x14cc2d980190012)) (q (w 0x2404007823f0166 0x3c20680570a8a 0x14cc2df85730012 0x964130400980ae) (w 0x24006c60b0282 0x9a4057811e801f 0x2d3c0ed850104da 0x41c331846d001e)))))) (q (q (q (q (q (w 0x1c5c2168785035a 0x5a43c480570442 0x1e1c3c085330b7e 0xc4a00ac00b0002) (w 0x124c0354035851a 0x117c27780350f1e 0x1e344bb874d0a62 0x15c11087830e2e)) (q (w 0x1e0416a867d0f12 0x195a01ac0010f0e 0x139c13989a707fe 0xe5c06c8172806f) (w 0x285c44e82cb111a 0x5401a8037080e 0x5a435885111472 0x243c085cd0272))) (q (q (w 0x884005814b0002 0x41a00ac78900ae 0xd6000842d001e 0x197c47d802f0f19) (w 0xd43c782d50926 0x2c00087870f0a 0xd600a878900ae 0xcda01bc4d10285)) (q (w 0x43403d835108ee 0xdc01a4039865a 0x14cc2df82d50cfa 0x52c00a85111472) (w 0x54005802f0016 0xd401780ca806b 0x1c5c0058057002a 0x1a54401400b8002)))) (q (q (q (w 0x8840bf401583fa 0x14cc2d986fb002a 0x202200ac0570002 0x5600a87e100a6) (w 0x1df44c684910485 0x100c2778187051a 0xe6c0bf89770a62 0x174429380090442)) (q (w 0x16cc16a867d0cbe 0x52c2888a390a66 0x14005805703b2 0x1d5a01ac001002a) (w 0x1fdc01bc18d0562 0x1402b80350fda 0x16cc00a81590296 0x56000800b0a66))) (q (q (w 0x5b4404803100ad 0xc600a843b0016 0x22c1ff89170a6d 0x16540d08642806b) (w 0xee2c785910b36 0x372021c4650385 0x77c42e804d81c6 0xe1c02184b9007a)) (q (w 0x16cc34a853108ba 0xf632989670a66 0x1e4298845d02f9 0x28e416a867d12ee) (w 0x102417f40438a22 0x120422e82dd008e 0x17bc0d084eb125e 0x10c3ed856b0c6a))))) (q (q (q (q (w 0x259c2888a390cfa 0x694110885d0ca6 0x16cc0ec84690356 0x100c148828f0a66) (w 0x2632021c2d50ba2 0xb5432f80b5007a 0x33c28d816a807b 0x1f401e87db0076)) (q (w 0xa3c14880430072 0x21740d281ab0526 0x6411084690806 0x17440a5843b0a4e) (w 0x14cc2d982d50cbe 0x194c4b385110bfe 0x1f5a01cc00503b2 0x11c2bf8081145a))) (q (q (w 0x15dc0d0848105ea 0xa442b585630c6a 0x100c39d87f1051e 0x5a442e81a50356) (w 0x40c3f2822108d2 0x259c02b81d90072 0x14cc32985d10b66 0x5421d800b05aa)) (q (w 0x401880050012 0xd6c16683908073 0x8cc11a872304ca 0x52c158821901e6) (w 0xee29985730d2a 0x33c2b1804d0a1d 0x6941478291009b 0x11b43a6807f00fa)))) (q (q (q (w 0xd43d8803b04a2 0x2c4c2988a3909de 0x5a436180570a22 0x1fb43f084011012) (w 0x52c00280390e66 0x10ec00580010062 0x18da00ac009002a 0x1ffc497849100b6)) (q (w 0x2c329896709aa 0x5400784210012 0xad2018c00100ae 0x3cc0c2823503de) (w 0x24bc2488637051a 0x194c2e8857312ce 0xc400282d50a66 0x54007842100ae))) (q (q (w 0x2c00480010a4e 0x1ff200ac0c1001f 0xa42dc82210dd2 0x202c0c988088063) (w 0xe52018c00b0062 0x56401887e1103e 0xb5432f80150296 0xc6000800f00ae)) (q (w 0x884374803d0085 0x16cc00c814b0052 0xc421d81630a66 0x3c000800500ae) (w 0xa600a80090016 0x1240a682f10705 0x217c11e885b04ca 0x13a410c821b0cd6))))))) (q (q (q (q (q (q (w 0xa5414b852312ee 0x1fb440588090dd2 0x28e40ec814b0052 0x642b9867d0a22) (w 0x1416a80310876 0x14cc2d9800b002a 0xa602b8001001e 0x9e3f080270fcd)) (q (w 0x3c00580570052 0x11ec11a80028053 0x4ec20983dd0cc2 0x3340b180f70926) (w 0x52c16a868d052a 0x45c06c803e8007 0x2244458041087a 0xc603a835d064e))) (q (q (w 0x33c14781650a1d 0x1df403e84950472 0x6ac3fe80310f6e 0x11a407d8757034a) (w 0x202c29080c30e1a 0x197c00281d90fe6 0x16cc00c857305aa 0x3c02b814b0a66)) (q (w 0x58c0b480010016 0xc600a81670142 0x36401ac1ab04d9 0x17cc020843d0472) (w 0x100408580230eb6 0x3344c382190436 0xa5437480030cd6 0x5640b380a10062)))) (q (q (q (w 0xb54346800503b2 0x15c29985730b7e 0x2400580290a2a 0x9c00a8001001e) (w 0xe005800f00ae 0x13544c3809f0e0d 0x174438882930576 0x15c001800b05aa)) (q (w 0xa007c057008a 0xa2a001c00f0362 0x33c0f9850f015a 0x18d40d081bf008e) (w 0x5c0d2856b0ac6 0x2d3c3ab885d08d2 0x2c3c14782910fe6 0x2411084030852))) (q (q (w 0x6416a85d10016 0x400185330b66 0x39401a401580ae 0x68402480cf0047) (w 0x86410d87510b36 0xa5c291818d0cd6 0x1ffc58982950dd2 0x2400a87ed1016)) (q (w 0x15cc2df81590016 0xc29985b30032 0x15c000800f0296 0x260128a168007) (w 0x2e35a82170501 0x22c004400f8006 0x56146864c8013 0x1c2a00cc0030e22))))) (q (q (q (q (w 0x3c3c680190e72 0x6c33d86b0801f 0x1e143a281691276 0x40a5802d0f02) (w 0x3e410c846c8033 0x94c05780e5048a 0x14c422c826904da 0x1e043c28977035a)) (q (w 0xb5433e87170f06 0x632012c5330b7e 0x87c00483d30d7a 0x440ac874d042e) (w 0x9400a80278296 0xc2a2898f0032 0x400780050296 0xec3d6401580ae))) (q (q (w 0x52c0ac8079031a 0x6143a682d50cfa 0x132014c00507d2 0x5e00b807d034a) (w 0x11b439587e90f5a 0xa44147875710ba 0x16cc0a580290562 0xa600281d90a66)) (q (w 0x54158875711c9 0x640128029004e 0x151451c85b3131e 0xc25a85110a66) (w 0x400780050296 0x5cc174401580ae 0x17c01580d90eb6 0x1da012c0010862)))) (q (q (q (w 0x9400185a907fe 0x173409c81690d62 0x52c00881590f02 0x54288861f0a8a) (w 0x8cc05d4025801e 0xa3424883e9125e 0x13a2013c53b0a6e 0xa61ff802709de)) (q (w 0x9941ad82f10721 0xb5433e89770e46 0xac01d87a88057 0x8640c28233046a) (w 0x140a5874d07d2 0xb5433e80288057 0xa6002865312ce 0x1244264845109d5))) (q (q (w 0x22c1a182f508fe 0x194c4b382d50cfa 0x10ec25a802a8063 0x1c0437780168057) (w 0xa4c147885d08da 0xe7401582b10522 0xb401485610062 0x52c00a802503b2)) (q (w 0x16cc2888a39000a 0x400780030a66 0xffc285401580ae 0xb446c822d143e) (w 0x543c6866f0206 0x15c0018109001e 0x540d8800e802b 0x25a402786d4801f)))))) (q (q (q (q (q (w 0x34a00ac3fd02f6 0x5437b815d02c2 0x8dc15340158a4e 0x12cc13481ed0436) (w 0x5e29985bf0e22 0x960e9821910a1 0x12cc00b829d0389 0xc25a87450e22)) (q (w 0x1e0c38b85150a4e 0x942a2898f035a 0x1e1400785330b66 0x97200bc0010f0e) (w 0x5c30581410416 0xa60078001085a 0xa4015c0630965 0x3c001878100ae))) (q (q (w 0x1c440d680f08053 0x15c29985bf11d6 0x3401480318006 0xac0078001085a) (w 0xcd2014c00f0006 0xd6001800f0002 0x5e018801700ad 0xfe4305825d0281)) (q (w 0x3c000842d002e 0x3c0018add0052 0x263c00c8056802f 0x5200cc0170a8a) (w 0x5600b801900ce 0x50412e83f30c65 0x421680150c16 0x5600b8011001e)))) (q (q (q (w 0x28244a74017806a 0x54233801709ce 0x25c007c003001e 0x17440fd80570026) (w 0x3c29985bf05aa 0xa7c0e240158002 0xb542e882b70966 0x6b40128545131e)) (q (w 0x1e1c3a287850f1e 0xc25a87170f06 0x400785330b66 0x4c0258804802f) (w 0x145402b80170027 0x3c29985bf002a 0x4fc00d40158002 0x15144c780030e8a))) (q (q (w 0x540a580570002 0x14cc2df80570026 0x1e32009c001001e 0x56007878f02be) (w 0x9b414f821b03d5 0x174415b84b304d2 0x5e29985bf05aa 0xd0c165862d1271)) (q (w 0x9400b4019868a 0x1e143c78057035a 0x4c38b87830f0e 0x400785330b66) (w 0x1a4403f818e802f 0x263c2df80190f6e 0x6b43f980030a8a 0x20143ab821b004a))))) (q (q (q (q (w 0x1d429985b3002e 0x3c5a787fd0b5e 0x17442ce80570002 0x6200bc01705aa) (w 0xc2a2898f0116 0x24e41ea40198f0a 0x46a00dc1231412 0xf9404886510162)) (q (w 0x114400d877f07ba 0x9dc4b6807d00fe 0x58c35880190ef6 0x1e0409c81ad02d2) (w 0x1c5c02b87850f1e 0x263c288861f0006 0x140a5800f0a8a 0x1ff200cc0170002))) (q (q (w 0x52c0ac87f3006e 0x6fc46f811c8037 0x6840b180090092 0x166c2c387dd0d7e) (w 0x61411e8751036e 0xa5c3358217043e 0xa5406686e90a46 0x6402b81d90036)) (q (w 0xb543468013000a 0x3c29985730b66 0x5c00881590002 0x4e00a80568023) (w 0x1fac40282950319 0xa540668092802b 0x5640d680150036 0xb5434680710296)))) (q (q (q (w 0x4c0ac85330b66 0x5c000800f0006 0x1a009c0570022 0x1e0ac872d0752) (w 0x19ac06681b716c1 0x44c01780070036 0x1a342e8872d0066 0x3c29985b305aa)) (q (w 0x4402b80130002 0x1e32003c01702b2 0x442005c0030016 0xa4414784eb0f8e) (w 0xadc35a873f0fce 0x10ec00184b50b3a 0x19f431385d1000e 0x2c032800f05aa))) (q (q (w 0x2e00782d50ba2 0xadc008c7310225 0x3c16a85d10016 0x1a540dd846c8017) (w 0xbc42ef4013834a 0x86442f82650bca 0x5e5328214802b 0xbcc00b81a51145)) (q (w 0x543a6852b0bd6 0x16fc2d983b30246 0x25dc2888a390a66 0x19f427484fd09fe) (w 0x66c08b401585aa 0x76c07280e30812 0x694009826d0426 0xbcc2d8874d002e)))))))) (q (q (q (q (w 0x13f400a877f0eb2 0x25dc04b84e909fe 0x1e3c3c0813902d2 0x10ec25a87170f06) (w 0x16cc16a867d000e 0x144451c85330b7e 0x52c0ac800f0006 0x2c000800500ae)) (q (w 0x15ac163893c802b 0x1d3411a82190b62 0xb1c281401787d2 0x15ac323867908c2) (w 0x4c00b8291051e 0x1fcc3f3897709d2 0x76416a867d0e7e 0x12401182388027))) (q (q (w 0x15ac31a80178342 0x86c33580cd030a 0xa5429182970432 0x76401680130dd2) (w 0x1c21d84b5002a 0x15cc2df82d50d1a 0x52c00780030a66 0x2c000800500ae)) (q (w 0x19ac2cd80168027 0xb43a882190436 0x2bec3748295052e 0x1e343f888110e76) (w 0x1c21d80050026 0x3c29985730b7e 0x15c005814b0002 0x7c008874c8027)))) (w 0x2c007801302b2 0xb8006 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1925175),(1,1966135),(2,128657893703713),(3,1884215),(4,8486466158037916975249),(5,2031671),(6,139104932872306),(14,942134),(16,1753174),(19,896345062003707906889892716591),(21,136905372786720),(42,9335174030111171944562),(43,46),(46,563003285842649120),(54,4178485897820030385140889595330592),(57,16175161551),(71,1139540460244312096),(77,442401),(84,15100780598),(95,1139543200970006582),(107,1121523862712033394),(153,563012631691485213),(155,14020088505352818483229),(160,1139547610090471538),(182,925728),(200,1085466478122246202),(223,58830449360938),(347,21475328032),(362,413),(365,226515569549344),(431,11843296142911737389103),(432,4026925088),(501,13893189647),(534,15705358563),(536,15705333875),(599,120410952581174),(618,7583686688),(627,139104933027954),(651,1139547610761887858),(675,424),(686,9335174030111171895410),(731,2213825487468602064910),(734,9187527986388124172342),(736,136905372827879),(742,123155503333409),(765,27808651491857247890653210),(772,62126433886240),(773,1139547610090455154),(792,68725987041312),(795,1139547610761625714),(800,8389091360),(809,416),(824,132506252083360),(831,68723436552224),(832,2914855805465093472273),(872,9335174026808475754610),(886,1085496718316494962),(888,8634004027399043727402),(920,1843357),(926,3624140829),(1044,136905372786909),(1077,139104396075240),(1143,136905372786914),(1175,13355929156955920621615),(1180,16175136971),(1198,3481963),(1203,3416427),(1204,15101296785),(1279,136905372786864),(1284,16175136989),(1362,128646484713515)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2398281 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x3e49784910b81 0x2c003802b0005 0x1ac40c889fe8023 0x1e042e6816901ae) (w 0xc477843108ce 0x44000800b000e 0x143298967001e 0x15c47784210022)) (q (w 0x2c00380010006 0x564414841e8003 0x1c00580010022 0x13543b840018006) (w 0xe02b80010136 0xc16a82db0ee9 0x16000809b0002 0x1e000816d0ee1))) (q (q (w 0x1822005c0010039 0xfac2db400f8526 0x119c4ff82171272 0x5bc09b86f48023) (w 0x1abc26680090922 0x19fc3468217043e 0x12441af400985aa 0x282428b80bf056e)) (q (w 0x34210842d08ce 0x1dbc3af8005003a 0x1d9a006c0570002 0x1ddc00e84af00ba) (w 0x4c00880088027 0x2a940068777052a 0x43af876900e6 0x1e002800700ae)))) (q (q (q (w 0x1dc4054800f0de9 0x1c02b80010ebe 0x19c40bb86ae8013 0xa4c1b08217043e) (w 0x15c000875f0dea 0x26c00480070e62 0xfb44b440078002 0x2a9414986808013)) (q (w 0x2a43b186af0dea 0x3600380010ebe 0x1db43bb82d300d9 0x1d8c04d86ed0aba) (w 0x12bc01083b3000e 0xc00580050002 0x139c1fb8026801f 0x151c320895d0eee))) (q (q (w 0x15c007876f0136 0x1da43af800b000a 0x16f4435400f8002 0x1ddc250808f0da2) (w 0x404d84b50c62 0x1d9c002800b0006 0x9640a040118002 0x1244210860b0c6e)) (q (w 0x18c437881bf0eee 0xbdc04d800b000a 0x400387630ede 0x1d9c02b8011154a) (w 0x3e0008769001e 0x3c37a809b0e79 0x87c1b0400f8002 0x26c00480570d5e))))) (q (q (w 0x3c39886f50526 0x1dda004c0010ebe 0x1d7c00580550266 0x1400787310dea) (w 0x400487670006 0x25a41ec85fa8007 0xbdc02b800d154a 0x1d9c08a80030ede)) (q (w 0x1cc437a82930012 0x1d7c04d8763001e 0x70002 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h28 h32 h55 h59 h61 h79 h95 h97 h102 h104 h108 h114
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u38 := (R u102 Z1905 102)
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
  have u93 := (R u127 (R u95 (R u79 Z1595 79) 95) 127)
  have u91 := (R u127 (R u95 (R u79 Z1598 79) 95) 127)
  have u87 := (R u127 (R u95 (R u79 Z1599 79) 95) 127)
  have good : Claims4 f s2398281 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4159,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1119 82),(R Z2378 u106 106),Z3690⟩,⟨(R Z322 u15 15),Z1455,(R (R Z2726 u55 55) u61 61),Z3860⟩,⟨Z593,(R Z1877 u38 38),Z2989,Z3953⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2115 u97 97) u106 106),Z3427,(R Z4056 u93 93)⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1191 32),Z2488,Z3745⟩,⟨Z400,(R u32 Z1514 32),Z2781,Z3884⟩,⟨(R u79 Z646 79),(R u102 (R u98 Z1949 98) 102),(R u108 Z3113 108),Z3996⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2222 u111 111) u123 123),Z3512,Z4099⟩⟩,⟨⟨Z194,Z1251,(R (R Z2616 u55 55) u59 59),Z3792⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1666 1) 34),(R Z2881 u55 55),Z3913⟩,⟨Z720,(R (R Z2006 u104 104) u111 111),(R Z3229 u128 128),Z4016⟩,⟨(R u82 Z999 82),Z2294,Z3589,Z4119⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1329 82),Z2670,Z3829⟩,⟨Z522,Z1789,(R (R Z2935 u59 59) u61 61),Z3932⟩,⟨(R u32 Z791 32),Z2070,Z3321,(R Z4036 u91 91)⟩,⟨Z1048,Z2339,Z3633,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4163,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1130,(R u63 Z2394 63),Z3706⟩,⟨Z333,(R (R Z1471 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z3866⟩,⟨Z612,(R u102 Z1886 102),Z2995,Z3958⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2137 34),Z3445,(R Z4061 u93 93)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1202 32),Z2513,Z3759⟩,⟨(R Z405 u104 104),Z1545,Z2788,Z3896⟩,⟨(R u79 Z657 79),Z1959,Z3194,Z4000⟩,⟨Z926,(R u108 Z2268 108),Z3536,Z4105⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1282 u91 91) u93 93),(R (R Z2641 u119 119) u123 123),Z3801⟩,⟨Z455,(R (R u34 (R Z1729 u2 2) 34) u38 38),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3917⟩,⟨(R u79 Z752 79),Z2016,(R u63 Z3266 63),(R Z4022 u87 87)⟩,⟨(R u82 Z1009 82),(R Z2302 u61 61),Z3595,Z4123⟩⟩,⟨⟨Z275,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2680,Z3835⟩,⟨(R Z534 u15 15),(R (R Z1794 u97 97) u100 100),(R (R Z2960 u123 123) u125 125),Z3937⟩,⟨(R u32 Z797 32),Z2080,Z3327,(R Z4041 u91 91)⟩,⟨(R u18 Z1081 18),Z2348,Z3641,Z4141⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4167,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1153 u31 31) u55 55),Z2444,Z3721⟩,⟨(R Z349 u87 87),(R u32 Z1502 32),Z2753,Z3875⟩,⟨Z626,Z1893,(R (R Z3016 u106 106) u114 114),(R Z3982 u87 87)⟩,⟨(R u18 Z891 18),(R (R Z2191 u44 44) u59 59),Z3471,Z4079⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1230 u87 87) u96 96),(R (R Z2539 u97 97) u114 114),Z3765⟩,⟨(R u1 Z421 1),(R u32 Z1620 32),(R u102 Z2795 102),(R Z3902 u93 93)⟩,⟨Z689,Z1973,(R Z3200 u61 61),Z4008⟩,⟨Z940,(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3542,Z4110⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1293 18),Z2647,Z3808⟩,⟨Z486,Z1754,(R (R Z2911 u104 104) u128 128),(R Z3922 u87 87)⟩,⟨(R u95 (R u79 Z762 79) 95),Z2021,(R u63 Z3270 63),(R Z4026 u87 87)⟩,⟨Z1025,(R (R Z2323 u111 111) u125 125),Z3614,Z4128⟩⟩,⟨⟨(R u102 Z293 102),Z1436,(R (R Z2697 u100 100) u114 114),Z3841⟩,⟨(R u79 Z545 79),(R u34 Z1802 34),Z2966,Z3942⟩,⟨(R u79 Z807 79),Z2089,Z3337,(R Z4046 u91 91)⟩,⟨(R u18 Z1094 18),Z2359,Z3665,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1184 32),Z2459,Z3735⟩,⟨Z382,Z1509,Z2768,Z3880⟩,⟨Z638,(R u102 (R u98 Z1936 98) 102),(R (R Z3093 u28 28) u59 59),(R Z3986 u93 93)⟩,⟨(R u82 Z903 82),(R Z2196 u59 59),Z3493,Z4091⟩⟩,⟨⟨Z172,Z1242,(R u34 (R u18 Z2561 18) 34),Z3786⟩,⟨(R u65 Z440 65),(R u32 (R Z1630 u31 31) 32),Z2872,Z3908⟩,⟨Z702,(R Z1983 u55 55),(R (R Z3225 u125 125) u128 128),Z4012⟩,⟨(R u18 Z974 18),Z2283,Z3574,Z4114⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1319 82),Z2656,Z3816⟩,⟨Z512,Z1766,Z2922,Z3928⟩,⟨Z777,(R Z2032 u38 38),(R u63 (R u32 Z3274 32) 63),(R Z4031 u87 87)⟩,⟨Z1038,Z2329,Z3618,Z4132⟩⟩,⟨⟨Z306,(R (R Z1443 u91 91) u96 96),Z2719,Z3849⟩,⟨(R Z562 u91 91),Z1867,Z2972,Z3949⟩,⟨Z814,Z2109,Z3384,(R Z4051 u93 93)⟩,⟨(R u82 Z1109 82),(R u102 Z2369 102),Z3680,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4160,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1120 82),(R u63 Z2385 63),Z3697⟩,⟨(R u79 Z328 79),Z1464,Z2732,Z3861⟩,⟨(R u108 Z600 108),(R u102 Z1880 102),Z2990,Z3955⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2122 34),Z3428,(R Z4057 u93 93)⟩⟩,⟨⟨(R u65 Z117 65),Z1192,Z2499,Z3749⟩,⟨(R Z401 u104 104),(R u32 Z1515 32),(R u102 Z2782 102),Z3885⟩,⟨(R u79 Z648 79),(R u102 (R u98 Z1950 98) 102),(R u108 Z3117 108),Z3997⟩,⟨Z917,(R u108 Z2255 108),Z3521,Z4101⟩⟩,⟨⟨(R u1 Z205 1),Z1254,(R (R Z2619 u55 55) u59 59),Z3794⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1668 1) 34),(R Z2883 u55 55),Z3914⟩,⟨Z721,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u63 Z3235 63),(R (R Z4017 u87 87) u91 91)⟩,⟨(R u82 Z1000 82),(R Z2297 u61 61),Z3591,Z4120⟩⟩,⟨⟨Z244,(R u82 Z1331 82),Z2671,Z3830⟩,⟨Z528,Z1790,(R (R Z2938 u59 59) u61 61),Z3934⟩,⟨(R u32 Z793 32),Z2074,Z3323,(R Z4038 u91 91)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2341,Z3635,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4164,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1132,(R u63 Z2396 63),Z3716⟩,⟨(R u79 Z335 79),(R (R Z1473 u31 31) u61 61),(R Z2749 u119 119),Z3868⟩,⟨Z618,(R u102 Z1887 102),Z2998,Z3959⟩,⟨(R u82 (R u65 Z862 65) 82),Z2170,Z3446,(R Z4062 u93 93)⟩⟩,⟨⟨(R u65 Z127 65),Z1224,Z2525,Z3762⟩,⟨Z406,Z1546,(R u102 Z2789 102),Z3899⟩,⟨(R u79 Z659 79),Z1962,Z3196,Z4005⟩,⟨Z934,(R u108 (R (R Z2270 u100 100) u106 106) 108),Z3538,Z4106⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1283 u91 91) u93 93),(R (R Z2642 u119 119) u123 123),Z3803⟩,⟨Z460,Z1746,(R (R Z2907 u119 119) u128 128),Z3918⟩,⟨(R u95 (R u79 Z753 79) 95),Z2017,(R u63 Z3267 63),(R Z4023 u87 87)⟩,⟨(R u82 Z1011 82),Z2307,Z3596,Z4124⟩⟩,⟨⟨(R u102 Z277 102),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2682,Z3837⟩,⟨(R u79 Z539 79),(R (R Z1795 u97 97) u100 100),(R (R Z2961 u123 123) u125 125),Z3938⟩,⟨(R Z799 u15 15),Z2083,Z3328,(R Z4042 u91 91)⟩,⟨(R u18 Z1083 18),(R Z2354 u38 38),Z3642,Z4143⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1154 u31 31) u55 55),Z2450,Z3722⟩,⟨Z361,(R u32 Z1503 32),Z2755,Z3876⟩,⟨Z627,Z1894,(R (R Z3017 u106 106) u114 114),(R Z3983 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2193 u44 44) u59 59),Z3488,Z4081⟩⟩,⟨⟨Z146,Z1235,(R u34 (R u18 Z2551 18) 34),Z3773⟩,⟨(R u1 Z424 1),(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u102 Z2799 102),Z3904⟩,⟨Z694,Z1976,(R Z3201 u61 61),Z4009⟩,⟨Z953,Z2276,Z3543,Z4111⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1297 18),Z2652,Z3809⟩,⟨Z491,Z1763,Z2912,(R Z3923 u91 91)⟩,⟨(R u95 (R u79 Z764 79) 95),Z2028,(R u63 (R u32 Z3271 32) 63),(R Z4028 u87 87)⟩,⟨Z1027,(R (R Z2325 u111 111) u125 125),Z3615,Z4129⟩⟩,⟨⟨(R Z294 u66 66),Z1440,(R (R Z2699 u100 100) u114 114),Z3842⟩,⟨Z547,(R u34 Z1811 34),Z2968,(R Z3943 u87 87)⟩,⟨(R u79 Z808 79),Z2102,Z3339,(R Z4047 u91 91)⟩,⟨Z1100,(R u102 Z2363 102),Z3666,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1187 32),(R Z2460 u44 44),Z3737⟩,⟨Z385,Z1510,(R Z2776 u38 38),Z3881⟩,⟨(R Z639 u15 15),(R u102 (R u98 Z1937 98) 102),(R (R (R Z3094 u28 28) u44 44) u59 59),Z3993⟩,⟨(R u82 Z906 82),(R u108 Z2198 108),Z3495,Z4093⟩⟩,⟨⟨Z173,Z1245,Z2594,Z3787⟩,⟨(R u65 Z441 65),(R u32 (R (R Z1631 u28 28) u31 31) 32),Z2875,Z3909⟩,⟨Z705,(R Z1984 u55 55),(R (R Z3226 u125 125) u128 128),Z4013⟩,⟨(R u18 Z983 18),Z2285,Z3575,Z4115⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1322 82),Z2657,Z3817⟩,⟨Z515,Z1768,Z2932,Z3929⟩,⟨Z788,Z2064,Z3317,(R Z4032 u87 87)⟩,⟨Z1039,Z2330,Z3619,Z4133⟩⟩,⟨⟨Z310,(R (R Z1445 u91 91) u96 96),(R (R Z2721 u55 55) u61 61),Z3854⟩,⟨Z565,Z1868,Z2975,Z3950⟩,⟨Z816,(R (R Z2111 u97 97) u106 106),Z3395,(R Z4053 u93 93)⟩,⟨(R u82 Z1113 82),(R u102 Z2370 102),Z3683,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4161,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1121 82),(R u63 Z2388 63),Z3703⟩,⟨Z330,(R (R Z1469 u31 31) u61 61),Z2745,Z3863⟩,⟨(R u108 Z606 108),(R u102 Z1881 102),Z2991,Z3956⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2125 34),Z3434,(R Z4059 u93 93)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1197 32),Z2511,Z3756⟩,⟨(R Z403 u104 104),(R u32 Z1516 32),Z2783,Z3886⟩,⟨Z651,(R (R u102 Z1955 102) u104 104),(R (R Z3119 u123 123) u128 128),Z3998⟩,⟨Z922,(R u108 Z2256 108),Z3524,Z4103⟩⟩,⟨⟨(R u1 Z206 1),Z1260,(R (R Z2620 u55 55) u59 59),Z3799⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1669 1) 34),(R Z2884 u55 55),Z3915⟩,⟨Z723,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R Z4018 u87 87) u93 93)⟩,⟨(R u82 Z1007 82),(R Z2299 u61 61),Z3593,Z4121⟩⟩,⟨⟨Z249,(R u82 Z1332 82),Z2673,Z3831⟩,⟨Z532,Z1791,Z2946,Z3935⟩,⟨(R u32 Z794 32),Z2076,Z3324,(R Z4039 u91 91)⟩,⟨Z1076,Z2342,Z3637,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4165,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1141,(R u63 Z2399 63),Z3718⟩,⟨(R u79 Z341 79),Z1500,(R (R Z2750 u119 119) u125 125),Z3873⟩,⟨Z624,(R u102 Z1888 102),Z3004,Z3960⟩,⟨(R u82 (R u65 Z864 65) 82),Z2183,Z3452,(R Z4063 u93 93)⟩⟩,⟨⟨(R u65 Z128 65),Z1227,(R (R Z2537 u97 97) u114 114),Z3763⟩,⟨(R u1 Z417 1),(R (R Z1547 u93 93) u96 96),(R u102 Z2793 102),(R Z3900 u87 87)⟩,⟨(R Z669 u93 93),Z1967,(R Z3198 u61 61),Z4006⟩,⟨Z935,(R u108 (R (R Z2271 u100 100) u106 106) 108),Z3539,Z4108⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1287 u91 91) u93 93),(R (R Z2645 u119 119) u123 123),Z3805⟩,⟨Z471,Z1751,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3920⟩,⟨(R u95 (R u79 Z756 79) 95),Z2019,(R u63 (R u32 Z3268 32) 63),(R Z4024 u87 87)⟩,⟨(R u82 Z1012 82),Z2309,Z3602,Z4125⟩⟩,⟨⟨Z287,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2691,Z3839⟩,⟨Z542,(R (R Z1796 u97 97) u100 100),(R (R Z2964 u123 123) u125 125),Z3939⟩,⟨(R u79 Z804 79),Z2086,Z3333,(R Z4044 u91 91)⟩,⟨(R u18 Z1087 18),(R u102 Z2357 102),Z3644,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1155 u31 31) u55 55),(R Z2456 u44 44),Z3724⟩,⟨Z377,(R u32 Z1504 32),Z2757,Z3878⟩,⟨Z628,Z1898,Z3071,(R Z3984 u91 91)⟩,⟨(R u82 Z901 82),(R (R Z2194 u44 44) u59 59),Z3489,Z4083⟩⟩,⟨⟨Z158,Z1236,(R u34 (R u18 Z2557 18) 34),Z3774⟩,⟨(R u1 Z426 1),(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2859,Z3906⟩,⟨Z695,(R Z1979 u55 55),Z3222,Z4010⟩,⟨(R (R Z964 u87 87) u91 91),Z2278,Z3559,Z4112⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1306 18),Z2654,Z3810⟩,⟨Z497,Z1764,Z2920,(R Z3924 u93 93)⟩,⟨(R u95 (R u79 Z767 79) 95),Z2029,(R u63 Z3272 63),(R Z4029 u87 87)⟩,⟨Z1032,(R (R Z2326 u111 111) u125 125),Z3616,Z4130⟩⟩,⟨⟨Z300,(R (R Z1441 u91 91) u96 96),Z2700,Z3847⟩,⟨(R u79 Z551 79),Z1852,Z2969,(R Z3944 u91 91)⟩,⟨(R u79 Z810 79),Z2103,Z3341,(R Z4048 u91 91)⟩,⟨(R u82 Z1103 82),(R u102 Z2364 102),Z3668,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1189,(R u108 Z2474 108),Z3738⟩,⟨Z387,(R u32 Z1512 32),(R Z2778 u38 38),Z3882⟩,⟨(R Z640 u15 15),(R u102 (R u98 Z1938 98) 102),(R (R (R Z3096 u28 28) u44 44) u59 59),Z3994⟩,⟨(R u82 Z907 82),(R u108 Z2200 108),Z3496,Z4095⟩⟩,⟨⟨Z184,Z1247,Z2604,Z3789⟩,⟨(R u65 Z443 65),(R u32 (R Z1632 u28 28) 32),Z2878,Z3910⟩,⟨Z718,Z1997,(R (R Z3227 u125 125) u128 128),Z4014⟩,⟨(R Z995 u28 28),Z2289,Z3577,Z4116⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1323 82),Z2664,Z3823⟩,⟨Z516,Z1769,(R (R Z2933 u59 59) u61 61),Z3930⟩,⟨(R u32 Z789 32),Z2065,Z3318,(R Z4033 u87 87)⟩,⟨Z1043,Z2332,Z3620,Z4135⟩⟩,⟨⟨Z316,Z1452,(R (R Z2722 u55 55) u61 61),Z3858⟩,⟨(R (R Z588 u28 28) u44 44),Z1872,Z2977,Z3951⟩,⟨Z818,(R (R Z2112 u97 97) u106 106),Z3422,(R Z4054 u93 93)⟩,⟨(R u82 Z1114 82),Z2371,Z3684,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4162,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1126,(R u63 Z2390 63),Z3704⟩,⟨(R u79 Z331 79),(R (R Z1470 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z3864⟩,⟨(R u108 Z607 108),(R u102 Z1882 102),Z2992,Z3957⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2134 34),Z3441,(R Z4060 u93 93)⟩⟩,⟨⟨(R u65 Z125 65),(R u32 Z1200 32),Z2512,Z3758⟩,⟨(R Z404 u104 104),Z1525,(R u102 Z2787 102),Z3895⟩,⟨Z653,Z1958,Z3177,Z3999⟩,⟨Z924,(R u108 Z2259 108),Z3528,Z4104⟩⟩,⟨⟨(R u1 Z207 1),Z1271,Z2623,Z3800⟩,⟨(R u65 Z452 65),(R u34 Z1720 34),Z2898,Z3916⟩,⟨(R u79 Z751 79),(R (R Z2010 u111 111) u119 119),(R u63 Z3265 63),(R Z4020 u87 87)⟩,⟨(R u82 Z1008 82),(R Z2300 u61 61),Z3594,Z4122⟩⟩,⟨⟨Z261,Z1355,Z2678,Z3833⟩,⟨(R Z533 u15 15),Z1792,(R (R Z2959 u123 123) u125 125),Z3936⟩,⟨(R u32 Z796 32),Z2077,Z3325,(R Z4040 u91 91)⟩,⟨(R u18 Z1077 18),Z2345,Z3639,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4166,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1151 u31 31) u55 55),Z2435,Z3719⟩,⟨(R u79 Z344 79),(R u32 Z1501 32),(R (R Z2752 u119 119) u125 125),Z3874⟩,⟨Z625,Z1892,(R (R Z3015 u106 106) u114 114),(R Z3981 u87 87)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2185,Z3469,(R Z4064 u93 93)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1229 u87 87) u96 96),(R (R Z2538 u97 97) u114 114),Z3764⟩,⟨(R u1 Z420 1),(R (R Z1548 u93 93) u96 96),Z2794,(R Z3901 u91 91)⟩,⟨Z671,Z1971,(R Z3199 u61 61),Z4007⟩,⟨Z936,(R u108 (R (R Z2273 u100 100) u106 106) 108),Z3540,Z4109⟩⟩,⟨⟨(R u65 Z221 65),Z1288,(R (R Z2646 u119 119) u123 123),Z3806⟩,⟨Z472,Z1752,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3921⟩,⟨(R u95 (R u79 Z758 79) 95),Z2020,(R u63 Z3269 63),(R Z4025 u87 87)⟩,⟨Z1023,Z2320,Z3613,Z4127⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z1367 u31 31) u59 59),(R (R Z2696 u100 100) u114 114),Z3840⟩,⟨(R u79 Z543 79),(R u34 Z1800 34),Z2965,Z3941⟩,⟨(R u79 Z805 79),Z2088,Z3335,(R Z4045 u91 91)⟩,⟨(R u18 Z1089 18),Z2358,Z3651,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1182,(R Z2458 u44 44),Z3733⟩,⟨Z380,Z1507,Z2762,Z3879⟩,⟨Z637,(R Z1904 u97 97),(R (R Z3092 u44 44) u59 59),(R Z3985 u93 93)⟩,⟨(R u82 Z902 82),(R (R Z2195 u44 44) u59 59),Z3491,Z4085⟩⟩,⟨⟨Z159,Z1239,(R u34 (R u18 Z2560 18) 34),Z3784⟩,⟨(R u65 Z437 65),(R u32 (R (R Z1629 u28 28) u31 31) 32),Z2871,Z3907⟩,⟨Z700,(R Z1982 u55 55),(R (R Z3224 u125 125) u128 128),Z4011⟩,⟨Z970,Z2281,Z3572,Z4113⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1316 82),Z2655,Z3813⟩,⟨(R (R Z509 u66 66) u106 106),Z1765,Z2921,Z3926⟩,⟨(R (R u79 Z772 79) u111 111),Z2031,(R u63 (R u32 Z3273 32) 63),(R Z4030 u87 87)⟩,⟨Z1037,(R (R Z2328 u111 111) u125 125),Z3617,Z4131⟩⟩,⟨⟨Z303,(R (R Z1442 u91 91) u96 96),Z2710,Z3848⟩,⟨(R u79 Z556 79),Z1866,Z2971,(R Z3945 u93 93)⟩,⟨(R u79 Z812 79),Z2106,Z3382,(R Z4049 u91 91)⟩,⟨(R u82 Z1107 82),Z2365,Z3670,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1190 32),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3739⟩,⟨Z393,(R u32 Z1513 32),(R Z2779 u38 38),Z3883⟩,⟨(R u79 Z645 79),(R u102 (R u98 Z1948 98) 102),(R u108 Z3111 108),Z3995⟩,⟨(R u82 Z910 82),Z2211,Z3498,Z4097⟩⟩,⟨⟨(R (R Z191 u66 66) u100 100),Z1248,(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1663 1) 34),(R Z2880 u55 55),Z3912⟩,⟨Z719,(R (R (R Z2005 u104 104) u111 111) u119 119),(R Z3228 u125 125),Z4015⟩,⟨(R u82 Z997 82),Z2291,Z3579,Z4118⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1325 82),Z2665,Z3826⟩,⟨Z520,Z1770,(R (R Z2934 u59 59) u61 61),Z3931⟩,⟨Z790,Z2067,Z3319,(R (R Z4034 u91 91) u93 93)⟩,⟨Z1044,Z2333,Z3632,Z4136⟩⟩,⟨⟨Z319,Z1453,(R (R Z2724 u55 55) u61 61),Z3859⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1874 u38 38),Z2978,Z3952⟩,⟨Z821,(R (R Z2114 u97 97) u106 106),Z3424,(R Z4055 u93 93)⟩,⟨(R u82 Z1115 82),(R u102 Z2375 102),Z3686,Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
