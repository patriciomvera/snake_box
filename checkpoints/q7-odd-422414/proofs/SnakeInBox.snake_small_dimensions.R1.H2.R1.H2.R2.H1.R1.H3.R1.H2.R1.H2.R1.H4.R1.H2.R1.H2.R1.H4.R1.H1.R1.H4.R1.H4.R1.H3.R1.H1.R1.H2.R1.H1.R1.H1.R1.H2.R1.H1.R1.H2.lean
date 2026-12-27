import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12416589993) (lf 1080978823225868432) (lf 3178773)) (node (lf 113809185431687) (lf 92487031319405306755432466) (lf 6241869853) (lf 10469531676)) (node (lf 711652314142883974) (lf 68723839311917) (lf 130307900334251) (lf 126456320278586)) (node (lf 1302559) (lf 13490512009) (lf 2007157) (lf 16107110512))) (node (node (lf 11208351879) (lf 837764100167843978) (lf 16443416787) (lf 3342661)) (node (lf 114908697043081) (lf 12685090997) (lf 6376054815) (lf 117658348077086)) (node (lf 119307280490633) (lf 139100905906333) (lf 139104396091565) (lf 138551351017536)) (node (lf 35736342749209) (lf 128656552321162) (lf 8389615723) (lf 35736342749209))) (node (node (lf 9597722763) (lf 3288653839) (lf 119311441649815) (lf 102264245534736)) (node (lf 10403111059) (lf 66524816023607) (lf 827491) (lf 14362001443)) (node (lf 50029859659787) (lf 106115288670369) (lf 909391) (lf 133054732320846)) (node (lf 106113677893785) (lf 4058707078566841466894) (lf 4722929499900524331068) (lf 106113677893785))) (node (node (lf 112710479126669) (lf 7583703057) (lf 119311374647496) (lf 102264782405656)) (node (lf 954862087519248530) (lf 549472143847800858) (lf 1908841) (lf 548918)) (node (lf 3394471143134332141588) (lf 113812943986823) (lf 1990771) (lf 16912449626)) (node (lf 1417385) (lf 7583965261) (lf 8658067577) (lf 1417385)))) (node (node (node (lf 1204363) (lf 15637881001) (lf 133605092925651) (lf 3260709)) (node (lf 711647915559436422) (lf 133603213598867) (lf 139103053652125) (lf 126454307012636)) (node (lf 48932092911641) (lf 139101174472891) (lf 129758144512170) (lf 12483231802)) (node (lf 423355959239458830) (lf 15638143177) (lf 139104664576181) (lf 16912449656))) (node (node (lf 13356032135) (lf 11879686315) (lf 14564368533) (lf 3318163)) (node (lf 6493974569610265067656) (lf 16443220149) (lf 576512435524665376) (lf 131951999451166)) (node (lf 7969714099905612644488) (lf 1581215) (lf 1080994218401956012) (lf 15435874371)) (node (lf 4362346527) (lf 15906480331) (lf 8255332443) (lf 4362346527))) (node (node (lf 10403045515) (lf 7449403407) (lf 118761685926038) (lf 117657408552976)) (node (lf 14161240211) (lf 66524816023577) (lf 61029808136231) (lf 15435874339)) (node (lf 87421711769747) (lf 680003) (lf 4722875450107926020144) (lf 14362124374)) (node (lf 319523) (lf 114912858267791) (lf 139104127525053) (lf 319523))) (node (node (lf 1171471) (lf 106114751733905) (lf 67626206978123) (lf 10201284632)) (node (lf 47832447000599) (lf 103916399648939) (lf 128108608430249) (lf 15435874358)) (node (lf 103914386186381) (lf 127008023109831) (lf 549502933931933746) (lf 983141)) (node (lf 1368103) (lf 101553901283135817486237712) (lf 8658034801) (lf 1368103)))) (node (node (node (lf 1105927) (lf 3959791659) (lf 133055269994707) (lf 3162419)) (node (lf 1187857) (lf 1089973376418857106) (lf 778331) (lf 10469965852)) (node (lf 84122774184073) (lf 139100906021037) (lf 1941613) (lf 117660629778496)) (node (lf 10805829775) (lf 1663051) (lf 138554908754100) (lf 10805829775))) (node (node (lf 110511187370119) (lf 12685025453) (lf 9003002018649834406036) (lf 3309941)) (node (lf 7674638256168252850312) (lf 30790016974870) (lf 1859683) (lf 442403)) (node (lf 7969822190145161560200) (lf 576496490458316848) (lf 7584211047) (lf 983107)) (node (lf 35736342700049) (lf 14027432077) (lf 8255135803) (lf 35736342700049))) (node (node (lf 13624369291) (lf 60476361064462) (lf 8120901719) (lf 131951059927056)) (node (lf 10182981059645553156114) (lf 105565532881048) (lf 128108608643271) (lf 16107462768)) (node (lf 102815008776339) (lf 1745097) (lf 132507057660081) (lf 133055269191766)) (node (lf 1368227) (lf 114363102478478) (lf 139104060407996) (lf 1368227))) (node (node (lf 5301739535) (lf 864788446778294416) (lf 4501428942933745877066) (lf 133051108442136)) (node (lf 47832446984199) (lf 35738222026781) (lf 128108541313192) (lf 983094)) (node (lf 121506572181645) (lf 963883583378350214) (lf 134706483716275) (lf 133056342933606)) (node (lf 127004935774343) (lf 114912858284177) (lf 8657969217) (lf 127004935774343)))) (node (node (node (lf 10134560903) (lf 102815948431499) (lf 5973385299) (lf 3178821)) (node (lf 114908697059469) (lf 12416622771) (lf 6376087639) (lf 102265185058846)) (node (lf 119307280507017) (lf 106115557073053) (lf 132507057873069) (lf 128655746220096)) (node (lf 720663361889681550) (lf 129206375243915) (lf 576527280542384184) (lf 720663361889681550))) (node (node (lf 900812294115631238) (lf 15906349229) (lf 423386749323493398) (lf 85771570872336)) (node (lf 10134659219) (lf 35737953558581) (lf 133606435250403) (lf 12885426211)) (node (lf 32437673631771) (lf 12953559225) (lf 7449960527) (lf 13825253454)) (node (lf 88521357631641) (lf 8707854109071898132620) (lf 68727731888189) (lf 88521357631641))) (node (node (lf 112709673787531) (lf 7583703085) (lf 8120901705) (lf 85772107743256)) (node (lf 99516339658901) (lf 67623924949019) (lf 1044962122311188646) (lf 16912449571)) (node (lf 837756402579759242) (lf 56630687948871) (lf 1085497268139327664) (lf 15704342618)) (node (lf 10773348927599370633250) (lf 5436465225) (lf 1007727) (lf 10773348927599370633250))) (node (node (lf 5301854223) (lf 1080969475564830864) (lf 1810525) (lf 10940022812)) (node (lf 118208171548823) (lf 68723570860061) (lf 4501501009324950700074) (lf 113262180548666)) (node (lf 8117414157133615939732) (lf 7047028745) (lf 134156727894194) (lf 133056611369066)) (node (lf 11879653543) (lf 1080978823360118984) (lf 3285391) (lf 11879653543))))) (node (node (node (node (lf 1138823) (lf 11879653513) (lf 1728595) (lf 3277077)) (node (lf 113810124972175) (lf 102816485367955) (lf 68725718605853) (lf 113260167282716)) (node (lf 963853893275631750) (lf 68723839311901) (lf 130307900137643) (lf 128655343566906)) (node (lf 18144022421519) (lf 14564335817) (lf 68727597867123) (lf 138554572243056))) (node (node (lf 13355835527) (lf 1053936882281627786) (lf 14295916693) (lf 3162439)) (node (lf 114910844559501) (lf 12416622741) (lf 6375989279) (lf 10603937822)) (node (lf 119309428007061) (lf 9298023808194401697964) (lf 132507057627309) (lf 13825065027)) (node (lf 2214846489) (lf 1679437) (lf 8389615707) (lf 2214846489))) (node (node (lf 10403029131) (lf 7449485351) (lf 118211661586583) (lf 105562780467216)) (node (lf 12013723795) (lf 66524279136297) (lf 860261) (lf 14362632278)) (node (lf 50031738740763) (lf 869298094524989600) (lf 62129856913489) (lf 13825409102)) (node (lf 106113677893777) (lf 4058707078016750108686) (lf 139104664527069) (lf 106113677893777))) (node (node (lf 112711552966797) (lf 106114751766673) (lf 119311240331416) (lf 105563317338136)) (node (lf 1237015) (lf 549471593488007194) (lf 66528037642343) (lf 13825065014)) (node (lf 86322065875085) (lf 127008023060679) (lf 67627817787443) (lf 15435874405)) (node (lf 1482921) (lf 7583965257) (lf 8658067569) (lf 1482921)))) (node (node (node (lf 1335435) (lf 15637749897) (lf 118211795902611) (lf 3309861)) (node (lf 927828394321764490) (lf 837768498751226002) (lf 138553297895628) (lf 128653330300956)) (node (lf 3246879176145877778452) (lf 103916399665309) (lf 1062978719843958954) (lf 138550948364346)) (node (lf 423355959239426062) (lf 14564270217) (lf 134706483601589) (lf 423355959239426062))) (node (node (lf 7305658333200028598407) (lf 12684992683) (lf 16443482325) (lf 3162467)) (node (lf 7674566190327676371080) (lf 16443154581) (lf 576512435524599840) (lf 133051511095326)) (node (lf 7969822190145161576596) (lf 1532063) (lf 1135037413930401964) (lf 15704342595)) (node (lf 2214830105) (lf 13758980237) (lf 8255332411) (lf 2214830105))) (node (node (lf 11476787339) (lf 26391097950222) (lf 118761685827734) (lf 9664413712)) (node (lf 14161436819) (lf 106115288703129) (lf 495453140528414790) (lf 15436374118)) (node (lf 87421711769739) (lf 811075) (lf 4722875450107657584688) (lf 126458199326806)) (node (lf 352291) (lf 113813078204559) (lf 139104597410012) (lf 352291))) (node (node (lf 17043571204107) (lf 132504104607913) (lf 67626206978075) (lf 126454038577176)) (node (lf 30238650327059) (lf 12550758555) (lf 132506789159081) (lf 15704342582)) (node (lf 121506572230797) (lf 118211393151111) (lf 549502933931802674) (lf 16912449637)) (node (lf 3691323431) (lf 132505178595533) (lf 1056889) (lf 3691323431)))) (node (node (node (lf 2617319431) (lf 3959775243) (lf 117661972979858) (lf 3277107)) (node (lf 44532435656719) (lf 3825639475) (lf 778327) (lf 138548935098396)) (node (lf 101715094462613) (lf 139100906021021) (lf 68727060930667) (lf 12885639232)) (node (lf 10671579287) (lf 58829979639883) (lf 134706416484532) (lf 10671579287))) (node (node (lf 92919001391241) (lf 11879686285) (lf 1761367) (lf 3252619)) (node (lf 7674638256168252833928) (lf 30790016876566) (lf 63229100089443) (lf 1335350)) (node (lf 1269787) (lf 576496490458316832) (lf 7584211023) (lf 16912449603)) (node (lf 2214797329) (lf 15906611405) (lf 2072701) (lf 2214797329))) (node (node (lf 13624500363) (lf 60475958411278) (lf 5973401625) (lf 133050571571216)) (node (lf 86321931657363) (lf 105565532782744) (lf 128108608413863) (lf 16241680498)) (node (lf 102815008776331) (lf 1745101) (lf 132506789224625) (lf 14362280022)) (node (lf 1400995) (lf 114363102445710) (lf 1056891) (lf 1400995))) (node (node (lf 2080497675) (lf 1080969475564863656) (lf 4501428942933745877018) (lf 10201530392)) (node (lf 87421443301523) (lf 68723839311931) (lf 131957033337000) (lf 16912449590)) (node (lf 121508719730837) (lf 1035941177416278150) (lf 134706483585203) (lf 15436021862)) (node (lf 92370185240710) (lf 132505178595473) (lf 1056833) (lf 92370185240710)))) (node (node (node (lf 11208302727) (lf 129205167038635) (lf 7852433429) (lf 3227973)) (node (lf 97316511015049) (lf 12685058227) (lf 6376087631) (lf 105563719991326)) (node (lf 119309428007063) (lf 139101174472877) (lf 139104127639757) (lf 131954281152576)) (node (lf 1318945) (lf 129206509461643) (lf 576527280542253112) (lf 1318945))) (node (node (lf 900812294652502150) (lf 15906218125) (lf 423386199232135190) (lf 86871082516496)) (node (lf 10403094675) (lf 66524279136309) (lf 128658297348258) (lf 12886237248)) (node (lf 50029859676187) (lf 12953559217) (lf 909419) (lf 126457662455886)) (node (lf 88521357631633) (lf 1695823) (lf 4722929499901061333084) (lf 88521357631633))) (node (node (lf 95118293049483) (lf 4362477609) (lf 8120901657) (lf 86871619387416)) (node (lf 117108525703317) (lf 67623924883483) (lf 1044962122311188646) (lf 16912769148)) (node (lf 837755303000948874) (lf 98530627489893313900199942) (lf 132506990543024) (lf 16107044954)) (node (lf 1384611) (lf 7583965263) (lf 1007711) (lf 1384611))) (node (node (lf 87420906365067) (lf 1466419) (lf 6241869909) (lf 10469425180)) (node (lf 118207768879239) (lf 35738221977629) (lf 4501501009324950503466) (lf 117660227125306)) (node (lf 8117414157133615939724) (lf 14027399367) (lf 134156727763122) (lf 15704457322)) (node (lf 12416524455) (lf 941365585509941392) (lf 3293443) (lf 12416524455))))) (node (node (node (node (lf 1204359) (lf 15637815465) (lf 63228026216531) (lf 3293461)) (node (lf 113810124955787) (lf 133603213615283) (lf 8389369885) (lf 117658213859356)) (node (lf 963857191810515078) (lf 106115557187757) (lf 129207851638955) (lf 131953878499386)) (node (lf 17044242358287) (lf 15638077641) (lf 112434676543674628493180980) (lf 16241328242))) (node (node (lf 11208417415) (lf 3288703019) (lf 14832836821) (lf 3244369)) (node (lf 114910844559497) (lf 16443187381) (lf 6376005665) (lf 126454441230366)) (node (lf 119309428007049) (lf 9298010295745849426076) (lf 139104127393965) (lf 14362001475)) (node (lf 35736342749201) (lf 14027432139) (lf 8389615675) (lf 35736342749201))) (node (node (lf 11476770955) (lf 7449485327) (lf 118761685926086) (lf 9664225296)) (node (lf 14161207443) (lf 66524279136281) (lf 958565) (lf 737315)) (node (lf 50031738707987) (lf 581699) (lf 62129856716849) (lf 138552290541646)) (node (lf 106113677861009) (lf 114912858300615) (lf 139104664527037) (lf 106113677861009))) (node (node (lf 918828891648401546) (lf 132504104607917) (lf 67626206978131) (lf 113259898847256)) (node (lf 30238650343447) (lf 12685107379) (lf 132506789404873) (lf 14362001462)) (node (lf 103914386186389) (lf 118210990497927) (lf 64329148424243) (lf 16107044965)) (node (lf 1482925) (lf 5436416017) (lf 1056893) (lf 1482925)))) (node (node (node (lf 1335443) (lf 8560118009301034123400) (lf 133604958691475) (lf 3326245)) (node (lf 927828394321764486) (lf 1089973376486105250) (lf 121510263619740) (lf 131951865233436)) (node (lf 3246879176145877778440) (lf 139100906021045) (lf 129758144315562) (lf 12885450816)) (node (lf 423355409148067854) (lf 15638012041) (lf 139104664330421) (lf 423355409148067854))) (node (node (lf 84122371432583) (lf 11611234445) (lf 14832803989) (lf 3342691)) (node (lf 7674638247921714299016) (lf 9002857885867424759956) (lf 576512435256164384) (lf 10604183582)) (node (lf 7969822186296669536392) (lf 12886425758) (lf 1135039063399170220) (lf 16107044931)) (node (lf 2214830097) (lf 14832771277) (lf 8255266907) (lf 2214830097))) (node (node (lf 13624270987) (lf 60476361097254) (lf 118211594469526) (lf 126453501706256)) (node (lf 7748434236364146507923) (lf 106115288604825) (lf 495453140528414758) (lf 15704809578)) (node (lf 102814874558611) (lf 11953940565911115726914) (lf 132507057856721) (lf 128657222615126)) (node (lf 417827) (lf 114363102478534) (lf 139104597409980) (lf 417827))) (node (node (lf 2080514063) (lf 132503030800529) (lf 67626072694859) (lf 128653061865496)) (node (lf 30238650327047) (lf 846779546229620890) (lf 131957033582792) (lf 16107044918)) (node (lf 103914654638221) (lf 127007486173319) (lf 549502383035138098) (lf 128658296356966)) (node (lf 3691307015) (lf 114912858316945) (lf 8658034753) (lf 3691307015)))) (node (node (node (lf 4765048839) (lf 7181131819) (lf 133055135768722) (lf 3309875)) (node (lf 79724190736521) (lf 7852171315) (lf 778319) (lf 10940039198)) (node (lf 119307280507029) (lf 106115557138589) (lf 139104396091627) (lf 12885729344)) (node (lf 10671579279) (lf 129206509478091) (lf 138554908508340) (lf 10671579279))) (node (node (lf 110511187435657) (lf 15906250925) (lf 423386749323591750) (lf 3187075)) (node (lf 3422724115) (lf 30239925518358) (lf 106993846205060452603936802) (lf 12482723875)) (node (lf 17044376608787) (lf 576496490458251296) (lf 925807) (lf 117661569302606)) (node (lf 4362346521) (lf 14832738445) (lf 68727732084829) (lf 4362346521))) (node (node (lf 7453250302387237781643) (lf 1450033) (lf 66526426882073) (lf 9664659472)) (node (lf 117108257235091) (lf 1531963) (lf 127558852821190) (lf 983075)) (node (lf 711654513434574986) (lf 14228750536) (lf 132506990739664) (lf 138552827412566)) (node (lf 1466531) (lf 113813011087502) (lf 1056879) (lf 1466531))) (node (node (lf 43432789794827) (lf 1080961228892078224) (lf 4501428942933745811482) (lf 138548666662936)) (node (lf 118207768879251) (lf 68723570860085) (lf 1925227) (lf 105565599039546)) (node (lf 6936696433977169445004) (lf 1035945575462789254) (lf 133605898215603) (lf 138553901154406)) (node (lf 126455045701766) (lf 132505178579089) (lf 3162371) (lf 126455045701766)))) (node (node (node (lf 13355786375) (lf 129204227498123) (lf 14564368595) (lf 3260741)) (node (lf 97317584773263) (lf 12148170901) (lf 6376087583) (lf 10603749406)) (node (lf 119307817394325) (lf 139101174472861) (lf 139104127639725) (lf 133053792796736)) (node (lf 35736342749213) (lf 128656686547147) (lf 576527279736946744) (lf 35736342749213))) (node (node (lf 1138699) (lf 8707709976289488486540) (lf 119311441748167) (lf 10939924496)) (node (lf 12013707411) (lf 35737953558569) (lf 133056343859362) (lf 13825064995)) (node (lf 50031738724379) (lf 12953526449) (lf 7449927759) (lf 128656685744206)) (node (lf 88521357598865) (lf 4058707078566841499718) (lf 4722929499901061333052) (lf 88521357598865))) (node (node (lf 112710479093899) (lf 4362477585) (lf 119311441764505) (lf 10939990040)) (node (lf 117110136348821) (lf 549472143847866410) (lf 127558852591782) (lf 12482723894)) (node (lf 837756402512576650) (lf 118211393167559) (lf 132506722107568) (lf 16241279066)) (node (lf 1417379) (lf 5436465169) (lf 909407) (lf 1417379))) (node (node (lf 113809185431691) (lf 63225610018867) (lf 6241869901) (lf 102265050841116)) (node (lf 118208171532435) (lf 68723839311925) (lf 4501501008774590709802) (lf 12482986042)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 1099011914909499570) (lf 138554169589866)) (node (lf 11342766217) (lf 1080978823360118928) (lf 3326211) (lf 11342766217))))) (node (node (node (node (lf 1335431) (lf 12416524425) (lf 102158438020455122562727954) (lf 3178789)) (node (lf 113810124955783) (lf 133602810945683) (lf 139103053717661) (lf 10469720092)) (node (lf 1253401) (lf 106115557187741) (lf 129758144512202) (lf 133053390143546)) (node (lf 423355959239458838) (lf 14027399305) (lf 139104664576213) (lf 138554706460786))) (node (node (lf 13355901063) (lf 7315234859) (lf 16443449557) (lf 3342675)) (node (lf 114910844690577) (lf 12685058197) (lf 576512435524665424) (lf 128653464518686)) (node (lf 6789122479188201341064) (lf 1581243) (lf 1135039063399415980) (lf 737347)) (node (lf 2214846481) (lf 14832738507) (lf 8255332459) (lf 2214846481))) (node (node (lf 13624254603) (lf 7449436199) (lf 972895731106496662) (lf 113259361976336)) (node (lf 12013756563) (lf 66524816023605) (lf 1892455) (lf 1335386)) (node (lf 50031738707979) (lf 614467) (lf 4722875450107926216752) (lf 14362034262)) (node (lf 864779649745649816) (lf 114912858300559) (lf 139104664395965) (lf 864779649745649816))) (node (node (lf 918828892453707914) (lf 132503030833297) (lf 51133398278171) (lf 117657945423896)) (node (lf 47830836387863) (lf 12685107371) (lf 132506789404841) (lf 737334)) (node (lf 121506572230805) (lf 127007083520135) (lf 549502933931933778) (lf 16241279077)) (node (lf 98967590600866) (lf 7583965201) (lf 8658067521) (lf 98967590600866)))) (node (node (node (lf 89070240874630) (lf 1400875) (lf 133605092909203) (lf 3309867)) (node (lf 927828394254614662) (lf 1089970077883973778) (lf 1135028616360984732) (lf 133051376877596)) (node (lf 88520954929301) (lf 103916399599773) (lf 129207784521898) (lf 113262583201856)) (node (lf 10805829783) (lf 8560262142083443769480) (lf 138554908754132) (lf 10805829783))) (node (node (lf 92919001325703) (lf 15906218155) (lf 16443416725) (lf 3285391)) (node (lf 7674638256168252850316) (lf 30790016974886) (lf 576511335744536608) (lf 138549069316126)) (node (lf 7969822190145161576584) (lf 1581121) (lf 7584211051) (lf 16241279043)) (node (lf 4362346525) (lf 15906513101) (lf 8255266875) (lf 4362346525))) (node (node (lf 11476885643) (lf 60476361097230) (lf 1777753) (lf 128652524994576)) (node (lf 1220629) (lf 105565532881064) (lf 495452590436827174) (lf 16107044899)) (node (lf 102814874558603) (lf 1679561) (lf 132507057856689) (lf 131955757547606)) (node (lf 811043) (lf 936862535504150670) (lf 139104597278908) (lf 811043))) (node (node (lf 43432789811215) (lf 132504104607889) (lf 67626072629275) (lf 131951596797976)) (node (lf 47832447049751) (lf 1548349) (lf 131957033582760) (lf 16241279030)) (node (lf 103914386137229) (lf 127008023044231) (lf 134706483716307) (lf 131956831289446)) (node (lf 6912663591) (lf 132505178595529) (lf 1056881) (lf 6912663591)))) (node (node (node (lf 9597689991) (lf 90068884532266470469812234) (lf 133055269986450) (lf 3350935)) (node (lf 97316511015053) (lf 7852204085) (lf 778271) (lf 10603642910)) (node (lf 101715094462601) (lf 139101174472885) (lf 132507057873101) (lf 126456722931776)) (node (lf 10671546511) (lf 113813212455051) (lf 576527280542384216) (lf 10671546511))) (node (node (lf 110512261243017) (lf 12684992653) (lf 423386749323591702) (lf 83572547584016)) (node (lf 3422773267) (lf 1515577) (lf 106994141370980030466244642) (lf 12483584058)) (node (lf 17044376608779) (lf 576496490189815840) (lf 7449960551) (lf 13825163342)) (node (lf 4362346513) (lf 15906480269) (lf 68727732019261) (lf 4362346513))) (node (node (lf 86321394720907) (lf 4362477613) (lf 8120901717) (lf 138548129792016)) (node (lf 117108525670547) (lf 33539064487979) (lf 127558852821158) (lf 1335416)) (node (lf 837756402579759250) (lf 1630279) (lf 132506990739632) (lf 15435874394)) (node (lf 1859747) (lf 1712209) (lf 1056863) (lf 1859747))) (node (node (lf 2080497671) (lf 1080969475564863632) (lf 4501428942383386017818) (lf 86871887822876)) (node (lf 87421443301511) (lf 68723570860077) (lf 4501501009324950700106) (lf 12482797626)) (node (lf 8117288054694580748428) (lf 5973352521) (lf 134156727894226) (lf 131957099724906)) (node (lf 1384489) (lf 132505178546321) (lf 3187075) (lf 1384489)))) (node (node (node (lf 10134610055) (lf 129205167022219) (lf 14832804051) (lf 3293509)) (node (lf 97316510998665) (lf 16443154611) (lf 6376054863) (lf 113260301500446)) (node (lf 101715094446217) (lf 139100905971869) (lf 139104396091597) (lf 12885884992)) (node (lf 2214846493) (lf 113263389532298) (lf 8389615731) (lf 2214846493))) (node (node (lf 1812062219) (lf 7449485355) (lf 119311441748119) (lf 9664118800)) (node (lf 14161191059) (lf 35737953558553) (lf 133056612294818) (lf 13825761358)) (node (lf 50029859659795) (lf 12953460897) (lf 909415) (lf 131955220676686)) (node (lf 88521223381137) (lf 4058707078566841499662) (lf 4722929499901061201980) (lf 88521223381137))) (node (node (lf 95118293082253) (lf 7583834161) (lf 119311441666201) (lf 10200989720)) (node (lf 954862087250813074) (lf 549472143847866394) (lf 127008761233574) (lf 12885426230)) (node (lf 1286173) (lf 127007486189767) (lf 1085497268139327664) (lf 983130)) (node (lf 1482915) (lf 62127843434513) (lf 70376932360286) (lf 1482915))) (node (node (lf 87420906365063) (lf 63225878470707) (lf 8389369947) (lf 105563585773596)) (node (lf 118208171532423) (lf 35738221912093) (lf 130307900334283) (lf 12483076154)) (node (lf 8117414157133615890572) (lf 15638012103) (lf 133605831098546) (lf 133057014022256)) (node (lf 15637749927) (lf 1080978823360086160) (lf 3350935) (lf 15637749927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e2e130825f0c85 0xf6c29984950779 0x14c4299873a877b 0x1e3e1c183548f1b) (w 0x1e461ea837b07a1 0x1e4e29f85350edd 0xcda3cac06d049d 0x7bc267479784ba)) (q (w 0x1e6e22d866a8f33 0x19ba3cec143030d 0x2223cfc78108b6 0xfb41e847a18096) (w 0x1e6e3cd87728f47 0x118a3d2c2c10b31 0x12e426a47a78706 0x1eae22f83548f53))) (q (q (w 0x1eb60d484970959 0x1ebe3ab81430e01 0x18ea3d8c5b10bbd 0x177a3d9c6a907ce) (w 0xb0415747b58a62 0x1ee60ff84f28f6f 0x1e3a3ddc01f07a5 0x1efe1e987bd874a)) (q (w 0x1f061f683f106a9 0xd523e1c3b906a9 0x7bc12647c5872e 0x1f262b785068f8f) (w 0x1a323e5c25f066d 0x1a323e6c75b0902 0x1f041e647cf85e2 0x1f4e07d844a8fa3)))) (q (q (q (w 0x1f562d685af0df9 0x1f5e29785370edd 0x1f6624884930e8d 0xf523edc1430311) (w 0x125c35147bf8f7e 0x85412747dd8922 0x754144800e8fbf 0x184631a86108fc3)) (q (w 0x16523f1c2f30661 0xe0c22547e5854a 0x138c2ce47e786f6 0xdcc1f583548fd3) (w 0x3940c547eb86f6 0xa2a3f7c1a30fdb 0x8bc2e647f18532 0xbcc19947f38456))) (q (q (w 0x1fde28a85548feb 0x141a3fcc41d0f79 0xc1c38547fb8a2a 0xc4c37a47fd8e42) (w 0x3a3fec7fd063a 0x126435147ff8d86 0x1bf42d1870a9003 0x1b1e363800e9007)) (q (w 0x201637e814d029e 0x3a403c6db001d 0x1adc00746bb8d76 0xd342ff86208d6f) (w 0xda41e646218c1a 0x1eae22e87aa9013 0x202e36380850e6d 0x55e0ac800902ad))))) (q (q (q (q (w 0x56634f84a10e69 0x564251849f0d41 0x2036248876082b3 0x3a407c27b05bd) (w 0xb043a946b38d66 0x1bc2408c7110dca 0x16fa409c6e508a2 0x17e430948158b3e)) (q (w 0x79a2fcc6090502 0x18641a646098d86 0x186636d81e68c27 0x1b0e35485330d3d) (w 0x17fe0ec85ff0c19 0x183638780850d75 0xf4a36dc4b90a11 0x17c438f481786ba))) (q (q (w 0x17ac35648198bd2 0x207628f855a9037 0x207e2f985eb0e3d 0x382410c5eb0de1) (w 0x208e153842d02e6 0xf4c1e6804d0111 0x1c0c2d88758904b 0x200435047d58faa)) (q (w 0x128424e87469003 0x14bc35348019002 0x14f434f48278d52 0x14e435348298d4a) (w 0x1504387482b8d3e 0x10b40b380e0905b 0x1afc007482f8176 0x20c62f587728d7f)))) (q (q (q (w 0x20ce22e840b0891 0x20d60fc81ff0ab9 0x156c2ab838509e1 0x14dc2988776906f) (w 0x17bc2f587809073 0xe0c1c4855c9077 0x14d429d8776907b 0x14428684be907f)) (q (w 0xfbc272838e9083 0x8ac11c850c9087 0x211e1d7852c908b 0x21261a883530801) (w 0xcca425c36d07a5 0x78c16843038606 0x175c3cb42d185a6 0x213613f82de85a7))) (q (q (w 0x213e022804b0151 0x21460f081e5059d 0x192a429c20104e1 0x1cdc389808305a6) (w 0x1d5a42ac4950922 0xb4a42bc6e703de 0x116c2cd42d3836e 0x216e13f856890b3)) (q (w 0xf4a42ec209071d 0x9fc15a485f87ae 0x181c31a85f490c3 0x1662431c1d90002) (w 0x160c356486589c2 0x21a607282b290cf 0x1c62435c38b0071 0x1aba436c77b0582)))))) (q (q (q (q (q (w 0x17d4000486790ce 0xdec1ba45f58bee 0x12be22d84ae8bef 0x170242cc2c510b1) (w 0x9c1e9486f8a26 0x21ce2c1856a90e3 0xaca43ac27f05b9 0x17dc1e84877858a)) (q (w 0x9ec15845f787aa 0x21ee0f482b290f3 0x19ca43ec255066d 0x1c2243fc2bf0582) (w 0x125439b4881842a 0x7bc15948838922 0x221e162859a910b 0x94a444c3ef06a9))) (q (q (w 0x75c25e488b83de 0x13c028850e897b 0x156c1c283fa911b 0x134287488f8aae) (w 0xb0419b48918096 0xb4e16082d29127 0x15a244ac5150a11 0xcca44bc5cd0b02)) (q (w 0x9fc157489985e2 0x227628a85ca9137 0x227e271825f0a95 0x93a450c2c10d35) (w 0x9fc2b648a380d2 0x229e2138592914b 0xac2454c1ef04a1 0x22b616288ab81ca)))) (q (q (q (w 0x111e3d580f5088d 0xaca457c27f0561 0xaa42e548b181c6 0xfbc1e948b38ba2) (w 0x14a62a88528916b 0xcd245bc4e50aa9 0x124440548b985de 0x202e44183bb010e)) (q (w 0x1d5a45dc4910df9 0x12443ac48bd8922 0x230621585d0917f 0x1672461c5830e89) (w 0x97432848c589c2 0xb1438f48c784be 0x232e1af83d29193 0x1522466c35d0895))) (q (q (w 0xda41ea48cf8a26 0x234e02483d091a3 0xd5246ac35d06a9 0xd741e648d7884a) (w 0x1c3c043860c91b3 0x236e1be84488c1b 0x124438948dd86e6 0x1fe63fc844a91bf)) (q (w 0x15542ad820509e1 0x238e213835491c3 0x2396213838b06a9 0x16ea473c36b0899) (w 0x107c1aa48e98a22 0x9e40f0827691d7 0x9e6038824e84ef 0x151a476c1ef0999))))) (q (q (q (q (w 0x175c2a548ef89c6 0x65c1e948f18bba 0x197632e800e91e7 0x171c47ac2a90b29) (w 0x16c18c817491ef 0x76e0ed800e91f3 0x76247dc26104a1 0x109c2e546218c42)) (q (w 0x23fe0f782b491fb 0x1c82480c5d7066d 0xdc2481c5e50be6 0x1441ea490586fa) (w 0x1f4a483c0850332 0x10ac2bb47d38f56 0x236e46d844c9213 0x762485c06d0c7d))) (q (q (w 0x16c43ad45f98bf2 0x243e2ed8186921b 0x244625080e7030d 0x244e24885e50bbd) (w 0x24562d8840508e5 0x245e1c2837b09b9 0x172a48cc4b90aed 0x179c181491b8472)) (q (w 0x24762f683328607 0x155a48fc3b30a55 0xf6c1df492184d6 0xe0401d49238a66) (w 0x50c23a4925803a 0xe4c09d8474924f 0x1bc0c449298b5a 0x24b609c81869257)))) (q (q (q (w 0x24be271845b0b39 0x11d2498c3690899 0x2092499c5a308fe 0x234a49ac3d30042) (w 0x15042ef48d380a2 0x24e61038038926f 0x24ee1ca851b0a0d 0x10e249ec08307a5)) (q (w 0x4ec0c3493f81d2 0x1be037818a9283 0x10e24a1c0db024d 0x68c488494581de) (w 0x251e07781869223 0x12b24a4c4e709ad 0x11fc254494b87b2 0x253e23f85ba929b))) (q (q (w 0x49a4a8c5a50bbd 0x7c44a44953805a 0x132a4aac1e70a5a 0xf5c255495789c6) (w 0x256e23f84a692b3 0x177a4aec1a70959 0x87c3f0495f8b46 0xbe409e82de92c3)) (q (w 0x1114013844892c7 0x257e248895e92cb 0x259e1e880230799 0x221a4b4c1af0951) (w 0xdcc222496b88aa 0x259c1ba496d92ca 0xf6c2a4496f879a 0x15fc14f859492e3))))))) (q (q (q (q (q (q (w 0x25d625c89738aee 0x11c24bbc14308e5 0x67c25549798922 0x25f622a843492f7) (w 0xdc230dc61b0699 0x13544bfc4d70052 0x13543dc84de9303 0x25e623f89788f73)) (q (w 0x12444ad49838b46 0x26160a182e292b7 0x25ba4c3c02d0155 0x187c1a64989872a) (w 0x168c24e85de8c3f 0x138c2f485969317 0x263e0d184a8931b 0x12a24c8c3eb11c1))) (q (q (w 0x3bc1584993889e 0x249e2d88926932b 0x265e2d8813d08e9 0xe7a218c0db0861) (w 0x2666284850700a6 0x8824cdc4e10aad 0x11124cec2e90456 0xafc19b499f86d2)) (q (w 0x12ee0eb84ba9343 0x7d20f9c1d103e5 0x75c25f41f583a2 0xa3e0ea828e897f) (w 0x88a110c1d30441 0x754148422383a6 0xa360ea828c8523 0x1fc2145c1d50515)))) (q (q (q (w 0x202c3ee47f183aa 0x23de21588f69017 0x16124cec1d51339 0x17cc3d64585898a) (w 0x72e0e582168f5b 0x101a10bc1cd0501 0xd141ad42818692 0x101e0e784b486b7)) (q (w 0x1fba25ac1cf096d 0x3d441944b7892e 0x20ce1af88428fdf 0x1e72421c5eb10b1) (w 0x1244499479d893a 0x244e2d1891290b3 0x1f72420c1d71081 0x124c21c485590aa))) (q (q (w 0x24ce2d184708873 0x24aa4d1c5f30951 0x12444a6492b8946 0x125e24b8186934b) (w 0x24ba4d3c49108e5 0x114c49f492f8bd6 0x25560038954927f 0x22fdc5fb0001)) (q (w 0x181c0ec40018bfa 0x76630581d88bfb 0x18aa1a6c61d0699 0x18d431146078c6a) (w 0x186e319861a8c17 0x18121a6c62f0699 0x18a42fd46058c52 0x1876314861e8bf7))))) (q (q (q (q (w 0x3a000c6170001 0x77c00741d183a2 0x75e0eb800e83bf 0x3a0e9c1d3001d) (w 0x77400741d583aa 0x185e34a800e83bb 0x3a30fc6cb001d 0x1b4400746238da6)) (q (w 0x18ae33c800e8c53 0x3a317c6d7001d 0x18f400746338d9a 0x1e00381e6801f) (w 0x79a005c00b03cd 0xd2c203400d801a 0x101e1a584b483cf 0x101a0f3c4c103cd))) (q (q (w 0xebc29444078982 0x14a62f387e2896b 0x248a31ac4a1128d 0x1274493463d892a) (w 0x1a5602788408cf3 0x2692365c1a71255 0x12844a246cd8bca 0x1b4e24c89148da3)) (q (w 0xf3236bc5e51315 0xdbc20947e386ae 0x752420c0cb03aa 0xf4248ac00b000e) (w 0x16b42ef4923874e 0x25161d9855a924f 0x251e20980cb0af1 0xcd24c5c51f11c1)))) (q (q (q (w 0x50c16f49a985e6 0x26b61c984769357 0x10da4d7c5fb0c29 0x4ec31a49b181d2) (w 0x242620f89089367 0x26d62bc84210afd 0xe824dbc539124d 0xf4c1e689b9809a)) (q (w 0x26f6204899e9377 0x104a49ac93509b9 0x12c11149bf818a 0x21f643e855a9383) (w 0x56a4e1c4030af5 0x3bc0c5415b800a 0x139c1188270938b 0x147c2aa855b0ba2))) (q (q (w 0x2726177891c938f 0x16a42ef49cb8ba2 0x273e29985de939b 0x173a4e8c13d08e5) (w 0x8bc29649d38626 0x1fa24ebc50f13ab 0x16042b347e98592 0x26624edc4b113b3)) (q (w 0xadc19b49dd8a2a 0x27862d585de93bf 0x11224f1c0e70315 0xaa42e849e58806) (w 0x27a6154859293cf 0x11324f5c5a908e1 0x27a42e849ed8046 0xe9c28349e98b96)))))) (q (q (q (q (q (w 0x27c60d789a293df 0x11224f9c1e909ad 0x12241aa49f581f2 0x27e62e889f7890e) (w 0x10c24fdc4b10ad9 0x23f2218c5870812 0x27f64f488fd884a 0x112c22280c50829)) (q (w 0x1352500c36313ff 0x28161b18a0389ca 0x2662503c3630895 0x12e45024a09869e) (w 0xdfc1bd85549417 0x156c1c28556941b 0x284607c844a941f 0x141a509c26f0ab9))) (q (q (w 0xa5c2c24a158972 0x10242bb42978b3a 0xa5c2cb4a178b0e 0x28661b184dc852f) (w 0x2a50dc5890af1 0x3ec2264a1d862a 0x28861d580aa943f 0x7ca511c26f0685)) (q (w 0x7e40f94a25804a 0x28a61158220944f 0x135a515c29f0515 0x12b2516c4df06fe) (w 0xadc1994a2f87b6 0x8bc02982229463 0x14543e4889c9467 0x28541d389988f93)))) (q (q (q (w 0xdbc2254a358972 0x28e65068444946f 0x28ee1c183890fed 0x15e251cc5151472) (w 0x173251ec589050a 0x104a51fc9990ade 0x2802520c39f0012 0x147c4f44a0186a2)) (q (w 0x4c405c80e09487 0xecc4ea40b9825e 0x28da4eac5070a1e 0xf6c2554a4581fe) (w 0x135401481f2948f 0x145c283402989ae 0x292e02782209493 0x293621283ad0f1d))) (q (q (w 0xd52527c13905c1 0xc442e84a518a36 0xc842e84a538a3a 0x9c252bc51d14ab) (w 0x6d44d14a598452 0x29760a1885894b7 0x2a252fc0e3092d 0x14842e64a6180be)) (q (w 0x251e4a3857694c7 0x10d423883910fc5 0x29961b484d48fc7 0x25ba533c4050869) (w 0xd524b7c3cd06fa 0x8bc1104a69872a 0xdac3dd844a94d7 0x29b603e83d48f77))))) (q (q (q (q (w 0x26c2537c51d0b99 0x10143f149b188a6 0xd5428d89e88fc7 0xd441ae89fe93d3) (w 0x29ce02583d094e3 0x292253ac39b0a1e 0x16a43f14a49872a 0x29de01081f28fc7)) (q (w 0x205253cc0d50199 0xd4424648158b06 0x29f618e85ce94f7 0xf4253fc3a711ad) (w 0xe543d14a818736 0x133400a835a8f47 0xd6e1ca83cc802b 0x2362444c3eb1111))) (q (q (w 0x103c22448d987de 0x26261a789889507 0x145451d88fd06a9 0x20244dc83d2950b) (w 0xd4c23049b986d2 0x3bc3ce4a87869e 0xd3c1ae89ba9513 0x2a3614d828a9517)) (q (w 0x283a547c4e71241 0xe9c4754a918a2a 0x2a4e2c1859691d7 0x267a54ac41d0829) (w 0x2a5e1b4844b018a 0x289254cc1f909b9 0x289626a844b03fe 0x2a6e26a83890f71)))) (q (q (q (w 0x290a4edc9db1139 0xebc1aa4a4386a6 0x18743188296953b 0x18764c58354852f) (w 0x54265498b9516 0x132e2028436802b 0x662508c7ab1421 0xc540ba4a8b8292)) (q (w 0x2a861ae8444953f 0xd3c1be8a3b1375 0x2a9609e86d29547 0x1732553c5890b9d) (w 0x10144f54aa98b12 0xd541d9855493d7 0x2ab625884cc9557 0x192557c12302fd))) (q (q (w 0x12e43dc4ab18756 0x9406281d08f73 0x1bcc189867a9567 0x1baa55ac47f0902) (w 0x11fc4d14ab78b5a 0x2aee0a486b29573 0x1baa55ec57b0ddd 0xb243784abf8a26)) (q (w 0x2b0e24084aa9583 0xe82562c4b90a1d 0x1efa563c3d507da 0x239c1b5844b083a) (w 0x233e29788ce9593 0x2af255dc14b1575 0x1b7255ec5810b06 0x16844374acb8b4a)))))))) (q (q (q (q (q (q (q (w 0x2b3603c818890df 0xb1e16382fd0665 0x2b3e12b825b0bf9 0x4fe09f81410bf5) (w 0x2072568c48113e1 0x96c0ec481d87ea 0x2c3594ad384ae 0x11fc3734ad5801a)) (q (w 0x2b6629d86ea95af 0x289a56dc5350dd9 0x157456d4a278042 0xf4c37484dd144e) (w 0xe242a086e30706 0x269a56ec53f06fa 0x1c56a4adf8902 0x17642ea894e95ab))) (q (q (w 0x144428a86f30b06 0x2a4a4a7c6ef15b2 0x138437785d5089e 0x253e378894f0aaa) (w 0xf34549c5410dc5 0x1bcc5428a43074e 0x253e3738ad9129e 0x290e213841d0aed)) (q (w 0x2a4a570c53f0dd1 0x12e452183551492 0x2b6456e894f15c2 0x1a40c4494f95b6) (w 0x2b960a186ca95c7 0x1bcc0db825d1351 0xca444e86dd0dbe 0x18fc1aa84270656)))) (q (q (q (w 0x2b742ea83f307d6 0x1504371894f149a 0x257431f4ae795b6 0x12e4521495d87e6) (w 0x2bae3ce86dc95d3 0x2b9c34b895d15b5 0x175422785410dc6 0x2b644a783d70bba)) (q (w 0x257614d85ce929f 0x253c1ab844f14cd 0x1552573c6e50bba 0x29241f5851709a2) (w 0x2bb64a78ae115b6 0x2b9e3778ae70dcd 0x253c573836915c1 0x253c5748ae0929f))) (q (q (w 0x253e56e8aed06aa 0x2b6256ec31f0b9d 0x145c2ad494f929e 0x253e4a78a9295b3) (w 0xe824dfc41d137d 0x5340bc4ae1874a 0x17cc2ef4ae78626 0xc6418a8ad495db)) (q (w 0x5ec05d817e95df 0x8c411a85d08177 0x20403e86b295e3 0x285425c89d695e7) (w 0x2bd6118855a93af 0x5dc0bc823700c9 0xb2c1668ad4846f 0x4ec24e818895ef))))) (q (q (q (q (w 0x2bee1af835495f3 0x18c410b85a50b09 0x19da2c2c2950c2a 0x2241e84615835a) (w 0x2bf610a84f88c63 0x2bfe1b5808107a5 0xa3a580c3ef0799 0x2acc2254b03853e)) (q (w 0x21ec26f4b05888a 0x13f610a84fc90f7 0x112a583c3a507f5 0x30c0ea4b09952a) (w 0x15fc51585769617 0x2b8657083d2961b 0xdca3fcc7f907a5 0x23742264b0f86fa))) (q (q (w 0x2c462c1884291bb 0x1b1a589c1e90569 0x7ca58ac0ff01fa 0x2c5e26a84df03fe) (w 0x103c3ae827f13f6 0x10743df880b010e 0x176c498844b0806 0x1f6444183690fba)) (q (w 0x13f43ac480b8dce 0xf5425883910736 0x3fc58a8197162e 0xda419586fd1016) (w 0x220c3ee85db0bba 0xfcc32545db8fb2 0x202e12f825d0eb6 0x284433481b51341)))) (q (q (q (w 0xf541e983a51016 0x192c169875e9633 0x237c2eb8b190106 0x192a58cc6e70652) (w 0xf42169c08305a6 0x2c6e3f588e10752 0x97c3e584a511e1 0xb4c58d875b09c6)) (q (w 0x1eac22e875f0582 0xb4e1ae836b0bae 0x192c278820b0161 0x97440584a58aba) (w 0x1fa43ad890104aa 0x215415f85d70ebe 0xb4c33481b5057e 0x1b9c19488df089e))) (q (q (w 0x662169cb1906ba 0x52c36347e98296 0x3e44fa81990192 0x192c33486870106) (w 0x23c60db81b5035e 0x97440584a50eb5 0x2154480825504be 0x1d7a252c35d11be)) (q (w 0x23c4252880b8582 0x237c58c836b05a6 0x220c3ee83290dce 0xb4e2ed88bd0fb2) (w 0x112a252c1b50cd1 0x176e1b588e7083a 0x21564fa84230255 0x212a169c49105a5)))))) (q (q (q (q (q (w 0xd8c58b48f1810e 0x2c6e1d9852c9633 0x29ae2878a6b0a0d 0x197258ec38909b9) (w 0x137a58fc66701fa 0x204419b4b2186d2 0x2c961ab84ce9647 0x2c5a593c36306a9)) (q (w 0x9841264b2986d2 0x2cb625884ce9657 0x173c2e683b30919 0x2cc61308640965f) (w 0x1f74194890111bd 0x2682480c2d30336 0xeb42004b3384be 0x2cde24886e6966b))) (q (q (w 0x19a259cc4910c95 0x202c4804b3b8922 0x237c59b825f0922 0x24c2480c7dd0652) (w 0x1fe61b488d10ff2 0x10f620e843d0f7d 0x93259ec4910eb5 0x22fc2ad821504aa)) (q (w 0x1fac1e883950752 0x2cf42ee87eb86aa 0xcac45d8ac91202 0x2cdc3fc88bd03de) (w 0x1f7421e88db089a 0x15f4248875c917f 0x133c13d827f0962 0x15f60f785dd055e)))) (q (q (q (w 0xbbc17985cf1019 0x109c43f857c901b 0x11341ab88bf08ba 0xca446f8b37087a) (w 0x1fe445e832b1176 0x203446f457d8fba 0x1f7419588bb0652 0x2ce40de8b3a901b)) (q (w 0xcd4199825d057e 0x237c169819b0bae 0x107c40687dd0652 0x112c1ae87eb0842) (w 0x22f40f7857d0892 0xcac56488bb0ff2 0x2cf43ee8b370bba 0x1304431457d9202))) (q (q (w 0xda426e44c18696 0xb4c0c7857c8baf 0x23341aa457d8fba 0xe241bf844a8bbb) (w 0x15f62be88828fd7 0x11342248023161d 0x8401184de901b 0x22ee1e58a6a9107)) (q (w 0xb4c3ee81910af9 0xc00481028323 0x6460c887d885a7 0xb721b0c3611169) (w 0x3a443b457d84f6 0x1f761af8b1c8fb3 0xdd243bc25d0669 0xb0429448b586fa))))) (q (q (q (q (w 0x14241d4850e917b 0x23362f18950917f 0x237e03880790c75 0x237c34f806d0c8d) (w 0x1d1436687369203 0x2cde03c818a961f 0x28ba59cc6cd0e25 0x3bc21b4a2f8bde)) (q (w 0x2cf603080b29677 0x2cfe34d81a70c85 0x2cfa5a0c5190a11 0x2d0e0cd80b30352) (w 0x2d1635789130d45 0x2d1e38780790d35 0x2d2600580070c45 0x3400580070d6d))) (q (q (w 0x2d36202856a9697 0x185a5a7c41f0829 0x2d4600680070016 0x1c005800d0d75) (w 0x16ee24185ba96a7 0x2d562bc89b50fc9 0x155c2ae83af0a55 0x7ec14c82ce8a57)) (q (w 0x2d661ee84aa96af 0x137a5adca2d06e1 0xd643884b5d8972 0x12e426b4b5f8e2e) (w 0x2d8e20f841296c3 0x4a2460c8c10b25 0x14742844b658062 0x1646460859096cf)))) (q (q (q (w 0x23061ee83e70e7d 0x2da623f84810d25 0x19a25b5c92f0e35 0x13c25b6c75f08b6) (w 0x14542ab4b6f8fd6 0x237620788dc96e3 0x2da434384850ec1 0x230e461874096d3)) (q (w 0x2dce32b85830ca5 0x19a5bac3590dc5 0x2dde05480b10762 0x13e24e1c5811385) (w 0x25940804b798962 0xeb42464b7b8892 0x14325bec42b13ee 0x14d42a54b7f8a32))) (q (q (w 0xff41a783fe9703 0x1f4040861687fb 0x13541bd883487ff 0x2d425c1c4eb09ae) (w 0x4a25c2c26704da 0x7e41a14b87806a 0x17cc19b4b8983f6 0x2e364da83549717)) (q (w 0x279e28a89e71139 0x2df62e68b7d0ba1 0x12aa5c7c52115e9 0x99434d81b70be6) (w 0xfdc31d819107ae 0x14842e88479141e 0x2e441188a0e9723 0x126c4e64b918a42))))))) (q (q (q (q (q (q (w 0x17cc0d78ac29727 0x19dc34d81910d46 0x2e445be83210636 0x2742561c52107ae) (w 0x64452d49d18b62 0x2e562f983329723 0x26825cbc5150b99 0xfdc1aa4b998be6)) (q (w 0x2ae60c88ab89737 0x26725cec38909e5 0x2e7e36d8a1500a6 0x1ea25d0c47f0d45) (w 0x29aa5d1c38906fa 0x10d25d2c28b0012 0x16ec33b4ba78322 0x324351817d0b46))) (q (q (w 0x29d653a86168b77 0x16042ca82a90b75 0x25cc53a80bf128e 0xedc1d7851b0d5e) (w 0x28542f485110766 0xd4c52483950d52 0x10d22ddc6ad0972 0x14d42ef443588a2)) (q (w 0x2ea635485e914eb 0x1a8420188010869 0x143c4b08ba4886b 0x258c33b49618972) (w 0x8844ce822d02fa 0x258e34c85a304f6 0x11fc4b188e90a11 0x23a61cd85a30bc2)))) (q (q (q (w 0x7844b1c4f30051 0x1f8406388e8974b 0x1abc4b0839b0c2e 0x162c21785870d46) (w 0x26d421a85770b02 0x1ab42dd83551212 0x12e41b4836d06be 0x14c110442f86ae)) (q (w 0x17441a98972886b 0x10d41158a35073e 0x140c21784b90196 0x162414545bb80a6) (w 0xd4c4208973128e 0x16ec30b836f073e 0x16ee25c842f00a6 0xd4c42085d112e5))) (q (q (w 0x16ec1748a35073e 0x14c281842f0972 0xdc4002841285d3 0xdbc20786168b77) (w 0x210450485ba9083 0x14c174857f136a 0xba621784b90a06 0x11c05688df0785)) (q (w 0x7e41cf83911122 0x145428e86c316a2 0x15dc2bf8973053e 0xe0451681591482) (w 0xd5c1a8837b06c6 0x22fc284842f0d3e 0x24da0acc4b905d2 0x285c35785e10b46))))) (q (q (q (q (w 0xe7c24d800306e2 0x22fc0ac83550d46 0x10bc34f84b905d2 0x162c4b041598d5a) (w 0x12e44da84090aee 0x1b0e0f1896285d3 0x1b0c2ca828b0af1 0xba41aa85170a36)) (q (w 0xc004821f06e2 0x5642878a15085e 0x29444b946c38972 0x12e41b7884105d2) (w 0x25ca174c159142a 0x12e41aa85bb0a36 0x210614282208b77 0x143c50a822f12aa))) (q (q (w 0x237e25c89b506a6 0x108c096897d0cb5 0x13cc2bb82090806 0x2ba446f85150b0e) (w 0xdc400e80270b76 0x1b0c17486a11302 0xd5c25c86a30936 0x2854356842f0d3e)) (q (w 0x95405642e982b2 0x1504129824d1202 0x83c34f8891008a 0xe041bd81590a1e) (w 0xba451681e9085e 0x25ac32d442f8972 0x15fc55980bf025a 0x7ec34b8a6b0512)))) (q (q (q (w 0x16243548b510bd2 0x143c50a822f0a2a 0x1a5a2ddc5810972 0x4b432d8455110e) (w 0x1f942f08ab3017e 0x16042dd86af12e6 0x1a842178617128e 0xd8c1b38381145a)) (q (w 0x564174835106fa 0xa2a0acc4b90d5a 0x13941aa42e98196 0x275a217c51706cf) (w 0x162421784f3069e 0x12e40018b168b77 0x21042bc46c382b2 0x1f942c585ba8fcb))) (q (q (w 0x7fc117850316a2 0x5643d484b909be 0x1e9434d45bb8d86 0x1ea42708221064e) (w 0x1ab435785e10b02 0x7943f285890d2e 0x1e9625c81590d86 0x16523f2c005162d)) (q (w 0xba4420c579136a 0x1e945a885b30436 0x1ea425c84df03fe 0x1f9414542e982b2) (w 0x20045d486ac8fcb 0x15fc35185b1081e 0x2d4410d86990fca 0x12e426f81ff0f4a)))))) (q (q (q (q (q (w 0x156a400c1590f52 0x2cac31d48879586 0xe3430b8883015a 0x13cc4008535070a) (w 0xba435788870d52 0x8b410d87e50afe 0x16ec3d28b510452 0x7fc0f4820f0d86)) (q (w 0x5643d484b909be 0x196c16282ae85d3 0x7a458b8025025a 0xa6414e869709be) (w 0xe342c4857904f6 0x1ab42798a9b16a2 0x137c0ff85150a3a 0xba428481590f52))) (q (q (w 0x9842a345bb8972 0x2c5c44180ad0c76 0x13cc1c2838d0a6a 0x1ea426f81ff09c2) (w 0x1aa42f1851102b2 0x14b411d82350d5e 0xba428485bb117e 0x3a443d45bb8972)) (q (w 0x6c096865b058a 0x1a5c26f8b17004a 0xa742bb84090d42 0x2ba44da858b0532) (w 0x2d0421786ad16a2 0x1ea426f81ff0b76 0x12e4174850902b2 0xba6028815c82b3)))) (q (q (q (w 0x10be34c85a50d5d 0x16ee2f285eb0f11 0x13ca361c1b51731 0x114c33947a5870a) (w 0x116c33347e588a2 0x27423f2c7e50ea6 0xe4c3be48018902 0x237e2298670910f)) (q (w 0x23a618c831516a1 0x174402183b700c9 0x2d424b0c17902fe 0x28aa4b1c26b04ca) (w 0x102422485770186 0x1aaa4bec9b51486 0xe843c8498182b2 0xe0401c49d1869e))) (q (q (w 0x6a40db863a93af 0x28ae2c48adc9413 0x14d42ef85b10dcd 0x64441083270dba) (w 0x2b52520c26f0dda 0xf42528c26b04ca 0x242c05586e30756 0x1742561c06900f2)) (q (w 0x24941e94b2b8a36 0x242c56186e304d2 0x1a5c19f806900f2 0xf6c3714ac38652) (w 0xfb43714ba98dda 0x2e025d5c0791216 0xf9c5c04bad8bde 0x5ec33d4baf8c7e))))) (q (q (q (q (w 0x2eba5d8c1330272 0x98c37685ef04aa 0x2eba5d9ca5115aa 0x1bb412a8bb304d2) (w 0x27843774baf94a2 0x85428886eb0db6 0xf9c1278549041e 0x17a429a890b0c7e)) (q (w 0x98c1348ad49767 0x2ecc27186e8976b 0x1bb42f48255175e 0xc9c36e8bb514a2) (w 0x2ebe19486970de2 0x2945d9c0190071 0x12ba5dbc1310256 0x2edc32f44af8346))) (q (q (w 0x11e41a8842d095e 0x4c25dbca4d07ae 0x1f9c3724bb981b2 0x197a5ddc0e301ce) (w 0x123c1c38bb9095e 0x1bc419e8bb706aa 0x1a5c0c88baf03c6 0x208423c833f0652)) (q (w 0x123e1d68a4d07ae 0x197a257c1430dcd 0xe1c0718bbb025e 0x197c5dc867a976f) (w 0x2edc0c381a3033e 0x19ea5ddc191070e 0x12bc5dd89f712f6 0xcf41eb8a4d091e)))) (q (q (q (w 0x6445d783270dba 0x11e419f83290d2e 0x23ac1e8448f9042 0x1a403c84490dc6) (w 0x25ee0c3818901c6 0xf74376826f0c7d 0x204a5ddc4ab148e 0x1a5c0c884a912f6)) (q (w 0x123c41084790652 0x9ec2c082ac92f7 0x58416f85bf019e 0x25ea067c5a505f2) (w 0x208423c81911326 0x20940628af282c3 0x1eec1e984450896 0x113c40986e306ba))) (q (q (w 0xca40c884a91776 0x584247882108f2 0x1a5c19386dd095e 0x290431f41618652) (w 0xca434b8161034e 0x4ac5208bb282c3 0x123e0f180d91772 0x18c619489670c61)) (q (w 0x18c455880bb05d1 0x18fc36586e311a6 0x7941948697064e 0x2b0c0c442e98266) (w 0x4cc0d180dd06aa 0x1a5c0c88baf0cbe 0x163456e46cb8652 0xd5453a85a50de6))))))))) (q (q (q (q (q (q (q (q (w 0x1bb4365817f00c2 0xc9c36e82e904de 0x6445d7848f1042 0xcfc0b0833d0676) (w 0x1b9c57286e2891f 0x18402e86310c7e 0x5ec06e83550756 0x1b7419d848f02f2)) (q (w 0x1a5c0c88baf064e 0x37619f81610652 0x10a621480d908c5 0x10a40bc8a4105d1) (w 0x6445d7833b01ba 0x177a06ec33f02c2 0x121406742e98322 0xaac2e786f3019f))) (q (q (w 0x6445d7833b067a 0xc9c36e81391042 0x5841948697033e 0x67c09c80ce8853) (w 0x123e29d85de819f 0x1bbc4f485ab0dd6 0x1bcc2e785890b1a 0xcf406e867b019e)) (q (w 0x2ebc19386dd0676 0x208419486970322 0x14d417440dd82c2 0x242c13786ed0c63) (w 0x16ac0cf81390312 0x1bcc2e785890dde 0x6445d78821019e 0x58419e83290d2e)))) (q (q (q (w 0x33e19386dd0676 0xf4c1ae89110dc9 0x10c52080648d97 0x33c33d817902fe) (w 0x6445d781e50676 0x3741a7833f02c2 0x1b8c57186ca819f 0x197c0d180dd159a)) (q (w 0x2ebc214867b01b2 0xca434b80cf0322 0x1a5c19386dd095e 0xe0c5db40cf8652) (w 0x10a62c6835481bb 0x79442383af0b9e 0x17444a886f28d97 0x63406e86cb1223))) (q (q (w 0x28c37685e91762 0x1b7419d833d04de 0x6445d786f1064e 0x15040678161067e) (w 0x376194869700f2 0xca44bdc1a70d2d 0x18fc257892a93d3 0x1b7406e863f13d2)) (q (w 0x3761948697064e 0x2532257c53b0fbd 0x100c4cf86e71026 0x12e437785830ace) (w 0x253c37480290962 0x12bc37585df0a7e 0x20842e886f30b4a 0x9d44f485530aa2))))) (q (q (q (q (w 0x1b7419d82550c7e 0x7940f186f1064e 0x33c0b08191175e 0x2442257c0dd0dc6) (w 0x1bb436588210a6a 0x12bc2a8c26f07e2 0x2ebc19386dd0676 0x1b8c06781610322)) (q (w 0x154448544af81ba 0x33c06e86e3095e 0x1b740c88baf02c2 0xca4193833b0d2e) (w 0x173c1d788e2819f 0x3761c18a4d16fa 0x4a4150819302e9 0x1aca0b0c0d91772))) (q (q (w 0x4c20c9c0f301ee 0x12be2788389071a 0x26fa25ac2350969 0x3245a74551887e) (w 0x1b2e5048b3e8acf 0x26a21ffc08307fd 0x178c46747df8bce 0x238e0068914919f)) (q (w 0x20522c2c5630b09 0x178c43748158bc2 0x24462508b3a90df 0x24a2265c4990995) (w 0x117421849158936 0x127624e87da8863 0xb1a3edc3831545 0x12844e242c78bc2)))) (q (q (q (w 0x13060e784c09253 0x2bf2495c5ef148d 0x124c49f494d8b5e 0x26a60c08b42927f) (w 0x177a0b0c1b902c1 0x17bc4e749bf8bc2 0x273e2f385be938b 0x11c24f4c49908ed)) (q (w 0x124425544718932 0x128625089e29413 0x21f24f1c5eb0959 0x12442544a418bda) (w 0x22c001808c948f 0x23624384308117 0x299a218c4931361 0x125449544938932))) (q (q (w 0x253629d894c9257 0x28ba4d8c49115a1 0x17c45994a2f892a 0x26fe2cf89be94cf) (w 0x26da4e2c4951389 0x12644f5449b8936 0x27ae2f887ca936f 0xe8224cc4990fc5)) (q (w 0x67c34947e380a2 0x27b600f89ec94eb 0x25fa4abc53112ad 0x56a4bfc7a90972) (w 0xe941cf415b8006 0x2ac627084cc9547 0x2b0e1e8839113d1 0x13ca566c1ab0cfd)))))) (q (q (q (q (q (w 0x141a568c4d7145a 0x88221ac509086a 0x1b6c50a80530452 0x2b8e043836095bb) (w 0x14b24f4c40513d1 0x1e12572c509117e 0x18ba57ec77109c6 0x18be003800b001a)) (q (w 0x1d52599cb5b09bd 0xea59dc7510b06 0xedc0334b3f871a 0x2d3e24188149687) (w 0x2d6e290859114c5 0x1c005800d03ad 0x2ec600681d0975f 0x4de09b81350001))) (q (q (w 0x14325dbc1af0955 0x16442e64b1b9636 0x11341be88d69777 0x12cc27c4bbd8892) (w 0x148e291855a89f3 0x16fa5dfc2610c75 0x1ab2239c4731386 0x14c435249c3902a)) (q (w 0x2f0e1ac869e9783 0x2f1635581590d4d 0x2c7a5e3c59f0b42 0x173a58fc43301fe) (w 0x1c319491b9236 0x74a5e4c00d0016 0x1afa5e5c00d000e 0x2f36006800b000e)))) (q (q (q (w 0x2f3e39d81ef0dc5 0x2f4628f8b7d0ab5 0x23b629d84b311d9 0x2f4e29f853b0ed9) (w 0x127409cc1390d0d 0x12cc4a64bd58312 0x253603682508967 0x4e2426c5ab1099)) (q (w 0xe4c33c41398286 0x2f6618485cc97af 0x2f6e2d585a70e05 0x2f7607780e50ccd) (w 0x1925efc5eb0bbd 0x2f860bf81790086 0x2f8e09e81430ced 0x1b925f2c13b0cf9))) (q (q (w 0x2f9e5ee865f01ce 0x187a5f4c00b001d 0x2fae005800d000e 0x22a25a4c00d1691) (w 0x1904380869900da 0x1bc40f7877297db 0x2fc61f9855c97df 0xf0a5f9c4a30785)) (q (w 0x2fd629f835900f2 0x11225fbc0ef0565 0x86c5b34bf99616 0x2fee107824c96cf) (w 0x2ff631684070999 0x74a5ffc3b70a59 0x942600c0f501f6 0x163a601c54100f2))))) (q (q (q (q (w 0x1842454c05884e 0x177a603c17902ea 0x29241b34c098a7e 0x1b40c543678052) (w 0x163c44487f69817 0x2924268835a981b 0x303428a88b706aa 0xd9a607c58f1112)) (q (w 0xd9e0f18c0f0972 0x1e2e463878b0e35 0x30462a0853b0e79 0x1e02139c20104e5) (w 0xa2a609c5f10bda 0x26764ce8c158012 0xf0260bc5351151 0x11d260cc3590a7a))) (q (q (w 0x8d405744758b62 0x1b40c44c1b8476 0x1a424e4c1d8286 0x308603686a0983f) (w 0x252a611cb3b0b31 0xaec2ff494b88b2 0x5343ff42bb8586 0x309e02b8174984b)) (q (w 0x216a614ca2d06a9 0x1d542d287511676 0x212e040884a90b7 0x7bc3a584b91291) (w 0x954294494983d2 0x21d643a87508a53 0x2cee17985e70665 0x29761c88a5d0e8d)))) (q (q (q (w 0x145c615c3950a19 0x26ae4d58746985b 0x30be2bf89b50825 0x412618c2c11675) (w 0xa640958bb90032 0x17d2619c287053a 0x139c5b84c3581da 0x174450789f6986f)) (q (w 0x8cc0ba4c398a42 0x30f62f688929877 0xd5261fc5f30669 0x17c419b4c419656) (w 0x31162d582de9887 0xf42623c4270b9d 0x182259ac791166a 0x97c3ef4c498636))) (q (q (w 0x1bec59d87549897 0x1ffc0798a8a989b 0x212c04183d10736 0x1a14333864907e6) (w 0x66c0d781b5036e 0x1d343a58735189a 0x14ec29f85410e9e 0x169440885df0a6a)) (q (w 0x1d5437d87110bce 0xd52626c191065a 0x313e2ad883d0766 0x2102527c5a5149d) (w 0x12e44da857906ce 0x9ec13f875106cf 0x15f41b34c518562 0x1d3c3aa86fb0b4a))))))) (q (q (q (q (q (q (w 0x1d2c29d874d0a6a 0x21d42a087350a7e 0x1d5437d85a50dca 0x1d5452e8ac48afb) (w 0x297644d875090eb 0x15f4107824710ea 0x14ec3a686fb0dca 0x1a12629c53f0e96)) (q (w 0x216a527c1c1149e 0xaec31681e710ea 0x314c2be820f0422 0x1bec37286c10e92) (w 0x1d2c29d874d0d42 0x31422bec7530a7e 0x7043338be7058a 0x1d3429a874f0dca))) (q (q (w 0x1cd429f874b0a76 0x2d02628c7530a82 0x36c304817f045a 0x2f9c1584c339866) (w 0xd5457489091866 0x92c0f48949145a 0x12e452486a10dca 0x14d43a7853f0e96)) (q (w 0x14ec3a685410e6a 0x114110424b84f6 0xfcc057855b1836 0x1b4324887504de) (w 0x1d3c1b3824b00d2 0x1d2c29d874d0a6a 0xbbc2a087350a7e 0x15f417c868518a2)))) (q (q (q (w 0x1bec62686a10eaa 0x18b40f3885a8497 0x14ec36087490bfe 0x1d5417a82f70a7e) (w 0x17fc0f582ae8bff 0x1bec125875104fe 0x7ae2be87530dca 0x2b74125c54f0051)) (q (w 0x9ac0f3885b0972 0xadc15d83430c5a 0x1b94360874903d6 0x14ec3a685350e9e) (w 0xbbc3a9853f0e96 0xbe43428c5105ee 0x313435087550afa 0xb0c43141eb8df6))) (q (q (w 0xad444d80eb01da 0x84c16b88750ea2 0xbd40f5820f048e 0x1d24392857d05ee) (w 0x1d5437286fb0d82 0x1d2c29d874d0d42 0x1a120f5c7530a7e 0x9ec157421385f2)) (q (w 0x14d43a786e506ce 0x14ec3a685410e6a 0x293a161c53f0e96 0x84e3aa8c510426) (w 0xd0c14d899d10e9 0xb14333821306ce 0x1b9437d82c3056e 0x1d3429a874f189a))))) (q (q (q (q (w 0x1cd429f874b0a76 0x226a161c7530a82 0xbd63a882d78486 0x84c1a182ef1355) (w 0xbd415b82c50cce 0x90c161875104fe 0x1d4c0f58255047e 0x313437d85a50dca)) (q (w 0x2fc20f5c7550d42 0x17944a8421384de 0x7ac37d81910eaa 0x8fe0758c3483d7) (w 0x7aa161c459094d 0x2bb20f5cc4d0652 0x16c43a342f58a7e 0x1c440c882f505ef))) (q (q (w 0x11662f982e886cf 0x26d21b3c3670df5 0x283c4448b7d173e 0x145425c8add0ab6) (w 0x15043a7874d0e6a 0x15f60f585350a76 0x17cc0c885ff8bbe 0x216e37286fb14ba)) (q (w 0x216c2ef82430661 0xbdc3a585f30322 0x1bec388881106ce 0x1d2c2f985fe8663) (w 0xd9e0c8871105ea 0x121c4fb84e51819 0x1cd428a85d10b9a 0x14ec2a0874f0e9a)))) (q (q (q (w 0x1d2c1b385df0a6a 0x17cc0c881eb05ea 0xcc4178868505de 0x1bec17b87110df6) (w 0xcc618b8c4885eb 0x17442e6842b181d 0x1cd428a8a8f0662 0x15042be874f0e9a)) (q (w 0xbd40f585350a76 0x644604874b0bbe 0x2ff20f5c7530bd6 0x1cc2fd42bb8576) (w 0x161c2e742f580ee 0x1bec17b81ea8663 0xbde28a855a83d7 0xd9e25c85871851))) (q (q (w 0x313a2becbe70d41 0x50c23945ff884a 0x2cca3a5c5a508fe 0x203c3a5485b8972) (w 0x14323a5c5a50286 0x2e6a407c229046a 0x99c304486387ea 0x38c3ce487584da)) (q (w 0x252602f80ae9137 0x254615282a10b99 0xd9a4cec3f7116d 0xfdc2ae43678a36) (w 0x138c5c049ab89ca 0x27e64ce89f8949f 0xd5252ec0790939 0x23142ae4aed89d6)))))) (q (q (q (q (q (w 0x2cce08c80aa918b 0x1db25cdc05f02fd 0xcca3ebc7d71072 0x168c3ac48398582) (w 0x2ce43904b9f8b42 0x2ff62cf875c9673 0x1d7a4d7c9af042d 0x2b52604c78908fe)) (q (w 0x1b9a607c30b061e 0x9744494c1b8d9a 0x30ce07184ca9853 0x11ca61ac4e717e1) (w 0xd2421d44738b46 0x2dc4d74c49868a 0x5645e049af839a 0x1bb25e0c8270d52))) (q (q (w 0x168c5fe4c4d9256 0x313e495877697fb 0x20a23ccc3590f31 0x24a2628c82b02b2) (w 0x2d1c0c54c5380f2 0x14bc39f4c558d36 0xe3401c4c578a72 0x191c1ed865098b3)) (q (w 0x16a43c348c19182 0x1cea5fecbfd0ec2 0x31762a08c5b8a7e 0x24de2ef893718b5) (w 0x197a62dc06106a9 0x198a560c87f1582 0x196a464c87f1192 0x317e2198be701d2)))) (q (q (q (w 0x2d0260dcc1b0de5 0x30442ef4c618436 0x2f2e0058bca98c7 0x1de2615c51b1855) (w 0x141a632c5a90b5a 0x14fc4544c6794d2 0x2656160899498d3 0x14ec38d85150e31)) (q (w 0x14543534c6b8a6a 0x31b629a853b0d52 0x1bb2637c2c10f95 0x97c4b84c719252) (w 0x1cdc2d6873c92e3 0x264e23c899298e7 0x1cfa13cc25d04f1 0x18fa63ac5410a6a))) (q (q (w 0x97463bc6550582 0x157263cc3350666 0xf5c3d64c7b89d6 0x31fe24d86a698fb) (w 0x192a504c47f1411 0x2be2640c65708fe 0xeb41fd4c8380f2 0x2e865d086ae990b)) (q (w 0x321e346813b0eb5 0x20e2644c49b0d15 0x17645a642f185e2 0x322e5e286a4969b) (w 0x165a646c5a50ec1 0x155a262c4c50986 0x6a431a41f983f2 0x1d1c07786e6991f))))) (q (q (q (q (w 0x243e235890e9923 0x12a24a4c2671291 0x6a45c5490f921e 0x16e62dc891c9927) (w 0x32562f98245066d 0x31943ac85a70eb9 0x30960a78c2498cb 0x1b3264bc05f02f5)) (q (w 0xcc0544c9988a2 0x327663e80b29937 0x2fa6003800d17d1 0x57264fc29f11c5) (w 0x20fa650c003000a 0x2522651c7930972 0x16943824ca587e6 0x14645e94ca78f06))) (q (q (w 0x32ae0a186dc9953 0x5e2656c321192d 0x3640934caf8856 0x36418f81789963) (w 0x32362d88c8c9967 0x1572440c8810ef5 0xb046494cb589ce 0x31be2f68c6e996f)) (q (w 0x2fc261ac26d1869 0x4ba65cc26d09d6 0xcc0934cbb804a 0x32fe0f787b6997b) (w 0x33060d781b70c71 0x330e2e683b30b9d 0x1df2161c3d90585 0xf665cf87610b5a)))) (q (q (q (w 0x17cc16084510b39 0x10942168128973f 0x1ddc2d6875a998b 0x1e0c2d1875a998f) (w 0x332e52681769993 0x1d0a666c30b0c11 0x18aa667c6e30582 0x33460058007001a)) (q (w 0x2c003800d0c51 0x33560d7868299a7 0x15b613f84050ad9 0x1b3c3b2872d0c41) (w 0x335e0a586328c43 0x14ae2ab82390a55 0x33663be847f0eb1 0x17ea66dc2350151))) (q (q (w 0x19fa0a2c145028e 0x146c63341478ffa 0x67c4d945fb86aa 0x33760cf867e98cf) (w 0x19fa4c2c2151309 0x120448a4cdf8902 0x33862d586f4922b 0x2f2a42cc39110b1)) (q (w 0x33961028ce38452 0x1de2673c19f0cf9 0x2f6e5ed87070b5e 0x169e3a885a70e99) (w 0x2d6a674c0ef0569 0x67c5ea4ceb8636 0x1cdc351868700f2 0x10e2677c6fd19db)))))))) (q (q (q (q (q (q (q (w 0x2eba678c35908a2 0x1a62679c31b062e 0x18e267ac6a70b5e 0x1d7a31cc19f034e) (w 0x4a267bc77b0b5a 0x16b43ab4cf9804a 0x7cc5684cfb8eda 0x2efe5df86a899fb)) (q (w 0x1c0a67fc8e3185d 0x16843854d018b4a 0x29d43574d038b5e 0x1b742d786ea94eb) (w 0x18e430a863a9a0b 0x1be403c86988c2b 0x2cc659887048c73 0x200a683c5ab0d55))) (q (q (w 0x32362ef8803991a 0x1a8a641c19f1905 0x1862684c6990b62 0x1e1a685cb4b0b4a) (w 0x1c1a686c5ab0b4a 0x3436686870b0b3e 0x192a687cbdf0e85 0x168c3ab4d118b46)) (q (w 0x344668886569a27 0x1e7260ec1a71839 0x6d438d4d15834e 0x16c43834d178cde) (w 0x68c3314d198b52 0x16ac3ae4d1b8352 0x196a68ccd190dfa 0x198268ec1a9036a)))) (q (q (q (w 0x19c268fc6690b62 0x1b72690c6690b52 0x243a691c6e70b62 0x39e07385df08a6) (w 0x243e0068baf19fd 0x3400580070d8d 0x68c0cf865899ff 0x196c0d586769a4b)) (q (w 0x145454741ab9a4a 0x128603c84a09a4b 0x349e3af81430e11 0x34a6330845b0e11) (w 0x34ae33a84530ea9 0x34b6131826f19a5 0x196a697c92b0eb5 0x18da698c1a70366))) (q (q (w 0x34c6698863b0346 0xd0a699c92b0e35 0x2d2269ac1c304c6 0x340c6804d37862a) (w 0xc6418a8cfe9a03 0x1be43ce87369a73 0x7946754d3b966e 0x34f628a843499d7)) (q (w 0x34066818d010ef9 0x16c11e834102fd 0xe9c02a43418632 0x34d618c8d349a07) (w 0x26e440483a90ab5 0x35061f9826f1a7f 0x13c18c805b02f9 0x50c32043418682))))) (q (q (q (q (w 0x62c0c3806d0c96 0x350e1a98462830f 0x194a6a2c3191439 0x29b26a3c74107ba) (w 0x24ac3bf4a6d8736 0xc1c0e183429a93 0x35361b4844a9a97 0x2ec26a7c21f0a1d)) (q (w 0x29ba5d8c00b000e 0x16c439b4a6f8636 0x24343824d518df2 0x354e1b487be921b) (w 0xc6c28e859114dd 0x355e1c783549aab 0x24126acc1c302f1 0x9d26adc0270882))) (q (q (w 0x35141a14d5d846a 0x9845c04d5f8382 0x1a1a5c0c4e307ce 0xd0a496c92d0f3a) (w 0x1d3a6b0c3070382 0x1d0a6b1c66f08a6 0x1f8a6b2c65500e2 0x82c59f47e3874e)) (q (w 0x2d0e11d8b42967f 0x2c7a5ffc23b17fd 0x9a46964b1f81f2 0x306624f8c189a5b) (w 0x3552400c4911001 0x127c5fa4d5583ca 0x252e24a894a893f 0xb0a477c5e911dd)))) (q (q (q (w 0x14f43cc42c38bd6 0x2e062f48b808f33 0x123a5adc1e516b5 0x124460e448f8b5e) (w 0x25c62a0897097eb 0x302a13cc54104f1 0x16a42b64c0b834a 0x26162d689848adb)) (q (w 0x93a60ec5eb0b35 0x12444a04d678a82 0x128e2518b369283 0x1d2a14bc4c5052d) (w 0x17ac4a544918922 0x1d2e29888ee898b 0x25c2161c4950585 0x17b461444958be2))) (q (q (w 0x23be0cf89408be3 0x30e24a5c19f15f1 0x179424849718642 0x27b40118b088923) (w 0x2cde1178bca9613 0x192c3af8b810eb5 0x2f0c3524b818eae 0x19042d8864a9787)) (q (w 0x23ee03688fa9853 0x94217cc2f9169d 0xc541a14b4f8a6a 0x35a662487249873) (w 0x1cfa37dc4510df5 0x1e363c6876f0a7a 0x1d526b5c4510995 0x1b43274d6d88a2)))))) (q (q (q (q (q (w 0x35c607184a29adf 0x1d5a6b9c5390e75 0x15e26bac7010b62 0x35de5378baf11c6) (w 0x35e630484510c5d 0x1d3a683cd070d31 0x1c226bdc78108a2 0x12043af46fb8df6)) (q (w 0x35fe13483429afb 0x3062572c1d315c9 0xb244f54d8187b6 0x346c68e869a9b07) (w 0x6ce0d986429b0b 0x5b6058816d0159 0x361e37a81b50cc1 0x362631485310c3d))) (q (q (w 0x268a6c5c42b0af5 0x16b438945b58b6a 0x309e0df8c269b1b 0x363e3a085a90e6d) (w 0x27ac1648d1f0bbd 0x364603e8a808593 0x1b1a6c9c1b30cc5 0x49a6cac6b70b62)) (q (w 0x326cbc0d3037e 0x27dc6568179063e 0x36660698033006a 0x2a66eccdd0d35) (w 0x10242bd4d9b8066 0x367e0df81749b3b 0x15162568545066d 0x368637a85b10e25)))) (q (q (q (w 0x177a66fccdf0e25 0x6a433b45458a8a 0x337666e8da3835e 0x369638781a90d3d) (w 0x369e38b81a90d49 0x1c6438989ad0e1d 0x4ac4358126935b 0x1aec0d4861690d7)) (q (w 0x36ae0d48da09b53 0x1e226d6c0350155 0x14c5394c4b9896 0x187c29b863294e7) (w 0x262e444898a9b5f 0x36c6539879116f9 0x34f444a822b16b5 0x75444a88409b67))) (q (q (w 0x36d60eb81d303be 0x23824c8c5171321 0x26ec1e6834f0752 0x36de4d18da09377) (w 0x36e644a822b1a79 0x36ee380853d0df1 0x1c3a4aec29f12b9 0x35cc3b64dbd96be)) (q (w 0x36fe44483cc9ae7 0x35cc29b853d0e79 0x1a9429b86a69ae7 0x31c064857e8a6f) (w 0x370e1e3839e9b83 0x37160db81b50c6d 0x36426d5cdab1a11 0x6bc3154dc787e6))))) (q (q (q (q (w 0x372e484848a9b93 0x330433f81ad0c85 0x33061f983d2835b 0x3736286880f0441) (w 0x142ed841511cd 0x239e0028b088bb7 0xf4a584c5871b39 0x108c0944d9d809a)) (q (w 0xdce1bf83729b9f 0x2c82540c0851501 0xda454b8b0503ae 0x98613088a8952f) (w 0x2a5a2becc5f0af9 0x22a63dd88090736 0xe3c41a801b03e5 0x2f2a62fc4e509ba))) (q (q (w 0xe9c4dc4dd184ca 0x2140cc4dd39012 0x1bb465f876e9bab 0x2a0e07e8a82997f) (w 0x375e32881b10cdd 0x7aa572c1dd15c9 0x23c40eb4dd98656 0x76c5684ddb8976)) (q (w 0x75c5724ddd83a2 0x377e560833695cb 0x18a26f0c2bf0f2d 0xf520a8c15102a6) (w 0xdec22241538742 0x379619587049bc7 0x3825ffcbff0a19 0x386094812f0546)))) (q (q (q (w 0x1dda464c8c90dbd 0x112a6f3cc570a66 0x24b26f4c023003e 0x31fc34f492d8322) (w 0x6444bb4c7f8d46 0x6446b985de92ef 0x37b60d487189bd7 0x191a6f7c1a90e25)) (q (w 0x1c4a6f8c70f036e 0x193a6f9c64b036e 0x37bc3514df5836e 0x37e66f686a69bef) (w 0x23324cbc191132d 0x129438948cd8322 0x1c640da866c894b 0x37f60c884a89bf7))) (q (q (w 0x24aa4c9c1911325 0xb1443d4dff8352 0x192c10a82789c03 0xd4424542158e26) (w 0x6445ac4279869e 0x380e489871296b3 0x38163ac85390e6d 0x381e16a880305d1)) (q (w 0x28d425c83b31b95 0x25161d689449b97 0x3826387853d0e2d 0x382e1d683b311c1) (w 0x38361d3880f1289 0x383e6088dcb18b9 0x381a708ce0b0915 0x1cf2703ce0f0b76))))))) (q (q (q (q (q (q (w 0x18ca62bcc571bce 0x68c4954de780f6 0x261e6f489869c1f 0x177c709c8e10f19) (w 0x19944c7869e9c2b 0x385e1078794931f 0x1aa24c7c191131d 0x12a44e2866f0346)) (q (w 0x1f542ef4e198322 0x1c6a70dc19105aa 0x1f4a40cc8191826 0x207c70d4c1386ca) (w 0x2db42544e1d9822 0x296c3324e1f8322 0x1c4c0d7868694b7 0x388e40f82e89c43))) (q (q (w 0x1552712c4a51c3d 0x30c2bf4e27875a 0x4a2714c449161a 0x1b1a715c0d301ea) (w 0x2c641aa4e2d80ae 0x29141d98a171c5f 0x112a718ca350972 0x5660ac83631136)) (q (w 0xd5244dc1910f61 0x12e41d98a1702b2 0x12320acce07146a 0x28d425c83b3142e) (w 0xeb41d98e149c67 0x207c4b6841f091a 0x29ea70ac1910b62 0xbc43734a7b869e)))) (q (q (q (w 0x38543af87130d0e 0x38747198a7b103e 0x9cc05942f19c0e 0x3856097817110a2) (w 0x28345088b6d1b6d 0x354469781910a2a 0x27dc62e8e230b62 0x387416a84791c62)) (q (w 0x2db670382f10912 0x56428a8d2f0e6d 0x5667038479146a 0x36de34f83db0d51) (w 0x2a4451f82551171 0x1c4c69785151472 0x27dc62e889b0e6e 0x381c244881f08f2))) (q (q (w 0x38741788b6d02b2 0xbc6495878082b3 0x12324bbc5b112ed 0x29ec4b68e0b083e) (w 0x38825b6c515146a 0x207c7198c5d1136 0x38d67038e1d02b2 0x4c46c9cdc51b25)) (q (w 0x2ebc100820304da 0x28fc18f81730642 0x26641aa8a391522 0x121c244819b0a2a) (w 0x238c01a8bb882e7 0x36143d481ff16ae 0x14742e185790d96 0x12e4718836309be))))) (q (q (q (q (w 0x1ec251ac19b146a 0x28d43c68b57903e 0x56471a817313ee 0x38c60c88e1d1c0e) (w 0xd43f38e150251 0x12946f98df701f2 0x38d40b989f71c62 0x5640cd8e1d1c0e)) (q (w 0x12960c88cec82b3 0x1dea676cc111c35 0x17ac40d874317ae 0x11e42528ced17af) (w 0x2f5c3af44a58652 0xca470d8bd78bd6 0x33b60ac8c1108f2 0x18ba70ac5eb0e85))) (q (q (w 0x9ac1328e1b8bd6 0x22062f588809c3b 0x28b2718c5eb0ebd 0x289625c8363144a) (w 0x33ba71ac83b1135 0x2db463a8e350652 0xb54703815919da 0x28e41aa4b6d8322)) (q (w 0x1ec2677c515147e 0x38de0c88e3598ea 0x1d7c3ad89570ead 0x38a41ab84b11c6e) (w 0x33bc41d82d5088a 0x121c18e8355144a 0x381c0ac8b6d0912 0x20ec71a4e3799da)))) (q (q (q (w 0x1fc45dc4e358322 0x170c51f4e398516 0xd45568e390af2 0x138c3348b810382) (w 0x1b9c3ab8e0f03de 0x1cdc3af875b0d46 0x38dc20783291c6a 0x33bc63a8355144a)) (q (w 0x2db42448487063a 0x381c0ac8ced08f2 0x39424b415985aa 0x2db61608a40947f) (w 0x2d5a5c0ccd50e1d 0x382a5abc1911822 0x1a1a66aca7b1c66 0x33545ab871312d2))) (q (q (w 0x113c23c881f091a 0x6447038159084a 0x33b63d58e2492d3 0x122440f8a8516ae) (w 0x564703847912d2 0x2d5e0d7868c92d3 0x12a45c089c50e36 0x1f3c38d4e258322)) (q (w 0x113c23c8e248f9f 0x16c40ac89691032 0x1c4c4f886869c4b 0x56422784791c4a) (w 0x296c38749f18322 0x12a43d58d17138a 0x56423c8191089e 0x27c424489691032)))))) (q (q (q (q (q (w 0x122467685b11c0e 0x11e44b4881913e2 0x335240cc1591c0e 0x20624b4ca850912) (w 0x284c69844a5894a 0x113c23c83290952 0x109423183890f4e 0xca45eb44638322)) (q (w 0x20640ac847908c6 0x129470384890f56 0x315c3d8446382b2 0x118e23181911076) (w 0x384c0c8883b0bbd 0x12341d683b319aa 0x10947038e3314f6 0x129623185b102b2))) (q (q (w 0x20ec1948e19131d 0x12942448a850f56 0x381c23c85b108c6 0x118e40c8159089e) (w 0x67c252c3290d45 0x206422784790952 0x118c343875f0bd6 0x12923d3c19102b2)) (q (w 0x1d7c2f58e1f0346 0x1e9c24487ab0cd2 0x381c0ac881908f2 0x126c3bd415988c6) (w 0x12960c887b488c7 0x179e3b085e70e25 0x6223d3c41f1b15 0x126c38141898322)))) (q (q (q (w 0x64463147b18df2 0x244a3dac3d91206 0x1c2c37c87030a72 0x20663da832702b2) (w 0x56440c83270df9 0x83c6b347b58f6a 0x53c0a681d69033 0x12ae0c884aa9207)) (q (w 0x35824c7c1330311 0x178464649f1859a 0x372c6dd870b0e12 0x17860c881590f6a) (w 0x296e3908dff0d5d 0x2f5e20f842512d9 0x384249bc191126d 0x1ed46e5827917ae))) (q (q (w 0x1e342dd85de98c7 0x296c3a24c8d8322 0xcac64685a31992 0x1ed46e585e108f2) (w 0x17862f0832718c6 0x2514286825517f5 0x1bb252dc3a70766 0x1c125fdc76f03de)) (q (w 0x16dc19a4c639256 0x97c1958df7092a 0x296c3ad43358e26 0x1bf40f782e9066a) (w 0x2f5c24543358a7a 0x9e46e58757066a 0x1d8439b87b50bce 0xc9c2f086e702b2))))) (q (q (q (q (w 0xcd60ac85e10dfa 0x1c242f587b10df9 0x3354631453d82b2 0x19f40d786f908f2) (w 0x12322dbc159066a 0x29ec71985b717ae 0x56437a853d066a 0x282c51a8c628b6f)) (q (w 0x27dc37c84791746 0x268a2f0c33502b2 0x28340b98a111a52 0x122437a84790a2a) (w 0x64419a815913ee 0x1c141ed889e8bcf 0x1c242f586f90bce 0x17843808c5d0dea))) (q (q (w 0x361c16445e782b2 0x179c4b487ab0e0a 0x1bd438485eb065a 0x178419a848918ba) (w 0x6440ac853d0b6e 0x1a6431c894a8593 0x56433e86fd0652 0x2e8c51245b78592)) (q (w 0x179e08981748bc3 0x2cc05487e70092 0x15c12882550686 0x190401a8e2b0d6e) (w 0x117c609892b034e 0x18e470786610382 0x1c040f783290d32 0x33bc38285410bc2)))) (q (q (q (w 0x14f436e86f908f2 0x5644fb84870912 0xcd416485b7063a 0xb2603c818882b3) (w 0x1c62231c4630ebd 0x16de389853d8936 0x1fb2037c19100dd 0x6445ef47b18322)) (q (w 0xeb41d98a408f6b 0x25a660887b48fdb 0x1a9a505cc730e86 0x3224195849b1906) (w 0x28d65058159103e 0x33fc27389590ab9 0xccc12a82ef14c6 0x10ac5848285066e))) (q (q (w 0x1c4c16087ed091a 0xcac66e8a350ebe 0x207c0ac833508f2 0x31cc68747ed8322) (w 0x313a4acc19118ae 0x207c23c8a358936 0x126c0d7868a94b7 0x177a52dc81f14b6)) (q (w 0x313e0c88bdf99ee 0x1a1c3ad83db176d 0x64440f847914b6 0x1fb44ac881f0b6e) (w 0x31cc3da87428b6f 0x25660c889268fdb 0x19ec19589150d2d 0x16dc37186eb0dce)))))))))) (q (q (q (q (q (q (w 0x31cc2ef45b782b2 0x1a2c0d787188bbf 0x296e24d86ea922b 0x12341d68a7b0c39) (w 0xcd42db84bb142e 0x34bc40f8a348c3b 0x207c24d8914946b 0x18743f68a351c42)) (q (w 0x16de23c85b71ae6 0x128a30ece330669 0x27ac39f47ed81ca 0x18825dbcccf146b) (w 0x12a416182fb08ae 0x96c12b81910666 0x1e0434682c11126 0x207c5db83a308f2))) (q (q (w 0x31345db84791256 0x2f5c2468cd5176e 0x16dc30e833508f2 0xcac66e425794f6) (w 0x95e0ac82570587 0x2f5c2468cd51a65 0x1c3c53d833508f2 0x18740ac82570586)) (q (w 0x35c422542578b6e 0x9744d5883d0c76 0xb0e1b1889304aa 0x7cc25b8c130ce5) (w 0x2d6432a89ab04da 0x137416186ad00f2 0xd8c40f832b09ca 0x1dda161c4791416)))) (q (q (q (w 0x24ac254c75b0936 0x122423c8a0b0586 0xcd412b89f7103e 0x249c37542c382b2) (w 0x207c60882c30dce 0x35cc2ef42c38322 0x1fac2ae45b78322 0x128c12a80e30fce)) (q (w 0x2ca2efc6a71126 0xd42078c131c5a 0x1f9c5de8669037e 0x97407180e50c96) (w 0x1a8c44984a304aa 0x122419585df0936 0x118c19a89f7103e 0xb0c12b881f0b6e))) (q (q (w 0x31bc254446382b2 0x207c2318bb717be 0xb0e0c882c31ae6 0xb0c3738a5b0dc5) (w 0x9ec65f42c3903e 0x87c0a782ed08c7 0x19bc2078c130c52 0x128c07180e5177a)) (q (w 0xbc46268c6f0d52 0x33bc2f08bb70656 0x121c24484790586 0x95c0ac831313ee) (w 0x6a463f42c3866a 0x12a60d486ac85e3 0xbc22dbc1a90d2d 0xb0c0ac832b103e))))) (q (q (q (q (w 0x36dc44f86a885e3 0x178462e81a91b4e 0xcac25482f119de 0x121c24489f70586) (w 0x95c40f81590626 0x14f438742c3866a 0x11e46778d3285e3 0x1c3c18984870912)) (q (w 0x207c0ac82f1066a 0xbc612b82c30e26 0x224229eca250a79 0x94412a80a9155a) (w 0x1c640b9871b09c6 0x14f438b81ef12b2 0x20b435d8b4700ae 0x117c60980351c56))) (q (q (w 0x66c19586cb1b0a 0x1c7c36f89f705e2 0x122416187130e1e 0xcd412b881f02b2) (w 0x19b42d6866882e7 0xb0e55b86e684af 0x5660ac832702e5 0x23820b9c26b1ba1)) (q (w 0x1d0a178c51516fa 0x14e43be43359186 0x6440c5453d8e8a 0x12b60c884ac8317) (w 0x129a0c6c1910319 0x64421d44a78322 0x10de0c884368877 0xefa23bc19108ed)))) (q (q (q (w 0x6441e043bf8322 0xf0e0c883c28783 0x268a2efc1911265 0x6444df45e18322) (w 0x18860c889cc8c3b 0x278a31dc19113c1 0x6445ea489f8322 0x11d60c884749187)) (q (w 0x11ca247c191091d 0x64462a44738322 0x24ce0c88c48924f 0x39a4d1c1911815) (w 0x6440c340e78322 0x26fe0c88d3a830f 0x16d24e6c1911ad1 0x6444d645b58322))) (q (q (w 0x6460c88544935b 0x1aaa2a2c13308ed 0x11428649e18652 0x1a5a4f1c3990772) (w 0x1b722becbe70afa 0x120c4cb4a0b97da 0x265e07484388907 0x10da512c3570871)) (q (w 0x203c2ad4a5b8806 0xd6421d4ab78a32 0x2f56071818a976f 0x12ea5ebc94506a9) (w 0x1e745f24bdf8a32 0x1b40c54be5892e 0x2fb6610864897cf 0x239a605c5d5049d)))))) (q (q (q (q (w 0x37a454b48e7803e 0x312623c84aa9843 0x1c72626c05702ed 0x6c43cb4c558652) (w 0x318e03e83d28363 0xf022efc3910bbd 0xe941fc4c8380f2 0x32261eb84ac87f3)) (q (w 0x15041958d1905d1 0x4a2646c0830e82 0x32340cc483d907a 0x6dc32985f30292) (w 0x1aac0cd81af0d1e 0x1ec3114c8d8352 0x29340554cd580fe 0x5ae0b581670252))) (q (q (w 0x2c2676c3d7094d 0x113c15b8ced0a52 0x1c1c2f98129024e 0x33be43180aa8a53) (w 0x14a2687c0db02c6 0xa942e7452988fe 0x2ac13681691692 0x2a268bc0b11292)) (q (w 0x23f45428169096a 0x345c43183f501ba 0x4a409385290f0e 0x1dfa0b5c16b1a1e) (w 0xb468c816b0c62 0x6640a586230eba 0x17cc1958c8d19aa 0x6bc34781b70ca6)))) (q (q (q (w 0x6a435581b50ce2 0x14d422c416b8336 0x36c67744b58efe 0x218c6d645298222) (w 0xba247ec48713ee 0x33be3a08c8d8a82 0x2bc12a88bd0f09 0x22f41f98cee917b)) (q (w 0x14a40bb88fd0f0e 0xcac3838d19096a 0x335431180570296 0x1bbc0b580f301ee) (w 0x1aac338868f0ca6 0x6a40da81af036e 0x18c20b5c19b0be6 0x5ac62a44b58bde))) (q (q (w 0x34d41348b48917b 0x44408980d90152 0x335625a877e98ab 0x357a677c71d04de) (w 0x33bc0548033022e 0x15c024814f1a32 0x33be32986710e3a 0x1d02687c2cb1691)) (w 0xd17938a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(10,807170154911494033511581073480),(20,127558852821160),(55,355801964828868625),(69,113260302041231),(70,9335146994218279608473),(92,534854176828936409132123234440),(93,8117414157133615882380),(103,12953460790),(110,139102785249468),(112,534854175943384603354314457224),(115,38689684921239746686214169),(155,123615100178952994481725446),(156,85765866643483),(159,122407096840658888262115334),(162,122407096840672632358789126),(163,7084400972808057208860),(168,8855279415932480438384),(169,8634008583782410600586),(171,102265185861787),(172,133605495595214),(173,102265051635847),(176,65288672696703320975310984),(181,133048557903905),(182,62871116281940435107168392),(185,1085473625149415595),(195,837748697675849750),(196,17594266632206),(197,17594266599438),(198,17044175241230),(200,38690127742177259488215072),(201,716156463526002742),(213,86871888822305),(214,105563586428961),(216,576496490189627409),(217,864770297587572761),(229,10994736881380184383498),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(243,194620672491619),(245,14362820694),(249,11275657350),(250,15436406918),(252,1085497268139008167),(265,1085495067438227601),(266,7084198301480721702971),(267,11289920815357093109778),(272,102266125508746),(273,128654404575370),(283,544755278406032920444406988938),(287,117570471175457090184601610),(293,8892398123648451748008),(299,128653062004760),(304,4169459613245909377038),(313,1080969476101775532),(315,131954281685136),(316,16913244361),(320,12470512453668838203410),(325,102266662445202),(326,133053390684339),(327,133052988022930),(328,133053390676114),(331,21270163250965454503833656164096737346),(349,1349350271549453782985492284628224285367124002),(353,15704481846),(355,563016478237302816),(356,43432857034778),(360,12886417560),(361,117657945956491),(363,4243251068951186563121),(372,8590934126),(376,9335137998015282348220),(378,14942159955973921456143),(379,1139543212648169648),(380,4612231017210325721117),(385,562985691307573277),(408,1139544311153205436),(410,1135040160829710414),(416,584374196584054767858239045771),(422,14794739153262386675778),(429,1058460275534569670),(432,1085481323139809415),(435,76473598089726430331855014),(441,1049465170840576134),(478,62127709175878),(479,495439944778072078),(480,495439944778039310),(481,495439394686681102),(492,16913350779),(508,1080978823360110792),(510,131955422773392),(511,932325396946477086),(515,194621209395299),(532,1139545409590984885),(535,1135009371282956318),(536,47834259185689),(538,1062978719843827884),(539,48384350765078),(540,48384350666774),(541,47834259308566),(542,977399330801049742),(547,7933045819780329840787),(556,8188182593),(561,8855473081709291765825),(568,4501419935184466886730),(569,601692661014597148005957599258),(570,414381198463688730),(571,549489187821797402),(577,562999986166915101),(583,8590811195),(584,8965680619808069476383),(585,517963990832963654),(586,62129655373889),(587,17594266632214),(588,62871780089971773629202519),(589,70375925571663),(590,409860003831472142),(591,463918595677175839),(592,391856600438267929),(593,43432857034774),(594,70376932384871),(595,70374918914128),(596,86869472190497),(597,70374918848544),(598,70374650413088),(599,70428415323580756971954324),(601,517973337956999227),(602,999537),(603,30238650343438),(605,15705358563),(606,16242229475),(607,16242262243),(608,29922832695026112912244742),(610,66525755678752),(613,517963990832963606),(636,36876480744838482845556778),(638,4501501008774590709819),(657,1085481873164337325),(660,4888456902748607697545472590856332),(661,9298244509318241558704),(667,1053968767246000158),(670,1135035762783256687),(674,698125018559299658),(680,14564352151),(691,133055739748507),(694,4243192539750297198647),(702,117658348617751),(706,14905523218638552064018),(712,1103514965451964596),(723,1089999767046414422),(730,4612240025508890812448),(731,86865781112865),(732,37783470306985980824322080),(733,2064513),(747,1044962121573064870),(749,1089989321216409735),(750,7969961830324536705174),(751,914299450007707730),(752,50583440990240),(755,465521373494125413362618785932),(760,544971292730982417),(762,14351864145614343323654),(763,8486466158039661658246),(764,2312442300355490579888528234397714),(765,9335110971468507898056),(766,14315123789751604543522),(767,1085489020795486384),(770,3318037),(771,3187043),(772,963869287847886934),(773,3187015),(774,7084265876919165763648),(776,3186995),(777,14315123807345938333762),(778,86871888756769),(779,711649014735487006),(780,1135006073687965820),(781,14647165200672710262850),(782,68727597850734),(783,1035908187906162790),(784,70376462598235),(785,1089951383434608754),(788,1080944184179867760),(789,702641815480746012),(791,98967590600824),(792,8590934129),(793,1053922586415644778),(794,391843406298734618),(796,927843788423381007),(797,70376462598203),(798,62127709175822),(814,684627416971264024),(828,414381198463688735),(842,1090000867430719627),(857,80273610948662),(859,837749804301860922),(861,864771402066083904),(863,927821796849270862),(865,35737819283481),(867,80273610948698),(869,105563720646689),(870,68725584363552),(872,396364600662482975),(873,4243165518152532975642),(875,68726859456543),(877,1094504467595583658),(893,117660227149882),(933,544997684567400496),(965,131954281414705),(966,131956832059503),(967,119311240405196),(968,113813011112078),(969,16108011631),(970,495422350108647441),(971,576496490189684753),(972,463924643528040503),(973,126454038577241),(974,409860003831472150),(975,131951596798041),(976,770202407363797126),(977,1058459725644046478),(978,131957033410728),(979,133605495578802),(980,1094503917638443206),(981,119311441690777),(982,48383880863775),(983,1035930175721955355),(984,247715573772001294),(985,1080950781651853342),(986,8188272750),(987,544971292731129894),(988,8966198612941531054278),(989,972895730972352647),(990,119311240405195),(991,977397681265098894),(992,116562259992721),(993,71334740879533037279838348),(994,954876934080757899),(995,495452587550965802),(996,76473524293741835720483018),(997,576522879072927776),(998,131951865233501),(999,8855301932278463569979),(1000,954876934013632657),(1001,968386083359498375),(1002,15704998011),(1003,131957100691567),(1004,544983387358937113),(1005,1139543211440201929),(1006,1040450824827379878),(1007,562985691509030944),(1008,1094477525801844870),(1009,128657693171867),(1010,14362542169),(1011,118211527385238),(1012,5903674262249538699403),(1013,128107534688406),(1014,355814609279770649),(1015,118211795427475),(1016,102266997989522),(1017,139104596893867),(1018,4722929468561154310176),(1019,1139543212648366288),(1020,1040449725315334286),(1021,1139543212648317130),(1022,851266649557827642),(1023,963850593868234838),(1024,50033282474013),(1025,16912957563),(1026,707150362641645626),(1027,1134987379708313724),(1028,1040449725382910154),(1029,49482385793079),(1030,8486470663288824971407),(1031,129206173704365),(1032,117660629778489),(1033,14362026038),(1034,563016481593065532),(1035,968388282987126926),(1036,94013546168334),(1037,10604257310),(1038,1139543210634641553),(1039,1572993),(1040,1056822),(1041,121508719665298),(1042,7674777888648294695046),(1043,1080992564033478686),(1044,1035941174596984862),(1045,1053955573106466846),(1046,113262583472192),(1047,121508115734677),(1048,15436095590),(1049,8892371093803075444872),(1050,132505111175335),(1051,1085497268004847784),(1052,4722911454162711928864),(1053,1966209),(1054,596747853951963501626255376520),(1055,16108044399),(1056,1135040711928217778),(1057,66528238559257),(1058,129206173802669),(1059,1135039063399211180),(1060,131955691233424),(1061,1040445877024596103),(1062,517946946456313882),(1063,6494024117452704669832),(1064,12886417581),(1065,864792845160382608),(1066,534855084593230290777869066390),(1067,15435776039),(1068,111608819572762),(1069,73450914551752541345202310),(1070,65289669010057027776749704),(1071,113812742193233),(1072,517946396431925270),(1073,132505379938449),(1074,1049409090042626104),(1075,1134993975368638494),(1076,252231818252902425),(1077,455612715245090992391564951686),(1078,1053947873034969143),(1079,563012083009683516),(1080,936862532081139847),(1081,4612235524110098776114),(1082,8892294512816187121750),(1083,576496490458120209),(1084,98410049232918),(1085,8523413684425008275478),(1086,72846488431803294284185632),(1087,83567246254135),(1088,128655343755307),(1089,127008760782983),(1090,56628607377430),(1091,9298212923638247186507),(1092,132505379938511),(1093,495452587550916622),(1094,129207784136843),(1095,8892393606303452627088),(1096,129207784038539),(1097,4722911454162376327200),(1098,1139543212648317098),(1099,76473265800571894081798194),(1100,4722659249284775673885),(1101,70376126898235),(1102,1139544862318485724),(1103,66526359715872),(1104,7084261359569871495198),(1105,78622463754282),(1106,4501523521823851372599),(1107,134706416525492),(1108,8671010164919097753807),(1109,252231819058208793),(1110,544965794837291033),(1111,517946396499173398),(1112,83016886444070),(1113,139104060407989),(1114,1035947225669755014),(1115,1085497268072218825),(1116,851250702679670816),(1117,71032730763035317487394954),(1118,133051578204193),(1119,129207784546474),(1120,131955220938833),(1121,702593979610554382),(1122,72845455270019982231797816),(1123,131951059542065),(1124,105563317338169),(1125,1040445877025054862),(1126,68727060938811),(1127,563012083009585200),(1128,1040449725315760270),(1129,114363102093451),(1130,968390482010407111),(1131,121510599164104),(1132,1085485721589465289),(1133,118211594494102),(1134,73450730012249808406995078),(1135,1089954680358510679),(1136,1085497268005109960),(1137,98968060395688),(1138,134704738697353),(1139,133055336538247),(1140,7121294485151041167390),(1141,121510196502728),(1142,517972787999858743),(1143,50029859676182),(1144,1040445877024710791),(1145,936862535235395735),(1146,138554908508349),(1147,16443482301),(1148,58337054090517623562469515),(1149,508967233582784529),(1150,5132046383621863369512268780912780),(1151,56628540227606),(1152,113260302041103),(1153,1022419930287661190),(1154,977398780709625990),(1155,7637843847213575487627),(1156,133605831188693),(1157,79168461332495),(1158,131953878589552),(1159,1094492369276207272),(1160,396364601467789343),(1161,8389509211),(1162,1053947876390813729),(1163,127007620407462),(1164,1099011915513651410),(1165,139104597278893),(1166,544971293066723360),(1167,1135037413930541228),(1168,1085497268139204777),(1169,995409880751382670),(1170,109412682498185),(1171,7600923336362504224790),(1172,391843406298734606),(1173,62128581632032),(1174,702593979610554390),(1175,544997684231471129),(1176,1040449725517127830),(1177,5839020054),(1178,70126220870273081181192336),(1179,126457662668922),(1180,900821639964467334),(1181,1139539913509298381),(1182,936862535235395729),(1183,47833453879321),(1184,409845160357371926),(1185,64382089016960390979043464),(1186,132505983885488),(1187,1099011914909532372),(1188,72845455256526777952116878),(1189,50029859676174),(1190,495422349840211985),(1191,14563532854),(1192,139104060121269),(1193,55616491349509745386070151),(1194,623993417178057513059625566343),(1195,544997684231815238),(1196,70376127029339),(1197,576529477887787088),(1198,139102986346675),(1199,70377133686875),(1200,626464157735231702525732356240),(1201,8892199937224012447774),(1202,118761685926023),(1203,114363102478471),(1204,128656685875321),(1205,4722911482202070376473),(1206,8486475169637500305608),(1207,8486479672687237652682),(1208,1139543208688459933),(1209,1135040711928479954),(1210,9298253517067185193170),(1211,414381199000559647),(1212,563017029738184778),(1213,86865042743313),(1214,1094498968695120058),(1215,73450914556265487358607560),(1216,1058472916629209118),(1217,68725584314442),(1218,481935191867539487),(1219,534855084408654759800486330503),(1220,8671005660219488985293),(1221,76473450475237594376077519),(1222,544999334170386520),(1223,85214298890254),(1224,8892389115898166354120),(1225,121510598541344),(1226,4464503914743112024095),(1227,396364600662482969),(1228,1062978719843991756),(1229,132506990280809),(1230,1085497268072161425),(1231,1040450275608510671),(1232,4722659247085215547417),(1233,35736208457745),(1234,576529477887787040),(1235,549489738181656602),(1236,62871226962395530910769183),(1237,1085494517279621265),(1238,70729761370772379223457818),(1239,282270278373146871828672757766),(1240,50033685176349),(1241,3357699264821437128733),(1242,133605831123122),(1243,517964540790104138),(1244,8634116676221453066444),(1245,8892384612298606108870),(1246,8966158070098450620623),(1247,927843779967442966),(1248,128654404575375),(1249,5829734140473732726814),(1250,8188207183),(1251,626470506182420868841535438992),(1252,851246854389039136),(1253,76473265944686529046052896),(1254,14361845782),(1255,4612235521359776063548),(1256,1053956125748215946),(1257,1139544860908806301),(1258,9298240006267967611082),(1259,896308694488260742),(1260,1103448986633388114),(1261,626470506330026353220102545490),(1262,9335137998015013961932),(1263,833236304170188832),(1264,133053859905566),(1265,8707921669663579807883),(1266,118761685434451),(1267,1139543212648267957),(1268,4501523517975896342554),(1269,62126769504288),(1270,118211594018951),(1271,1062978719844114637),(1272,7121285482350571135129),(1273,127558852821031),(1274,972895731106177177),(1275,139103053611165),(1276,76473450484245341574242449),(1277,1022384193340588082),(1278,1139543762471190745),(1279,1089989871509602502),(1280,1089998117913944265),(1281,1085494518957547718),(1282,1085494518957662409),(1283,1040450275608436886),(1284,576529477887721504),(1285,69520097528284510842994736),(1286,132506990485703),(1287,132506990485680),(1288,968386083359547545),(1289,1085495067505336465),(1290,1094504467595583690),(1291,1139544311555875029),(1292,1044962121573015718),(1293,1139544311555596466),(1294,7121294487350735511691),(1295,968389381894381703),(1296,62871706699349633019265160),(1297,8892199941622528737425),(1298,109407313256470),(1299,11879637135),(1300,103916332474506),(1301,1139544311152943261),(1302,127008761258150),(1303,62128313196576),(1304,833236304170287136),(1305,130307833028779),(1306,8855364939789139116064),(1307,1040450275608019079),(1308,9335137998014275797193),(1309,1139543212648243401),(1310,1139544311555645621),(1311,247715573772009497),(1312,72846488431799445993488416),(1313,133605831155925),(1314,1040450275608092807),(1315,576511335945928736),(1316,1085496717980852429),(1317,102266125508763),(1318,14832836817),(1319,4722911480553876881456),(1320,1085473625149415478),(1321,1139539913106481325),(1322,1139540462862180509),(1323,1139539913106366621),(1324,864788446711185552),(1325,116004383023126),(1326,409871000759697439),(1327,83015275634714),(1328,53199119357155448965939336),(1329,1139544862318100653),(1330,1044962122311327951),(1331,508942495712018457),(1332,1058462474557808840),(1333,1058470170803519626),(1334,1058459725174284427),(1335,1139544861915488429),(1336,1089989871509561545),(1337,114363102224523),(1338,1134993977985957921),(1339,11275657359),(1340,64383048328715367900954771),(1341,14832705692),(1342,1139544860908855453),(1343,121510599155912),(1344,1058460275534192779),(1345,1094493471136538771),(1346,1139543212648243404),(1347,14564376781),(1348,3357699267022003896351),(1349,5903674262249538740366),(1350,103916332540050),(1351,1085497268072095913),(1352,1139543212648112304),(1353,13825335350),(1354,133055471313042),(1355,8523368657784717525126),(1356,1044962120431968425),(1357,1080990919330308294),(1358,130306356682952),(1359,58337349238422802915295372),(1360,972895731106570441),(1361,114912791191690),(1362,4243165518152532975645),(1363,1139544311153000629),(1364,1139544312226742453),(1365,8892375600151817486536),(1366,1022377595532795942),(1367,544759208448090440205664985228),(1368,1049399193229869094),(1369,116009685147786),(1370,851283140152090678),(1371,1085496716772851885),(1372,562999987106488352),(1373,716158662817660982),(1374,7748434220419281494070),(1375,1053911039865626678),(1376,10201079865),(1377,515045623493308057539496787994),(1378,1094503917571096746),(1379,70729872118832601561677962),(1380,968387729405624455),(1381,102262970998838),(1382,864776894657339417),(1383,14315123796898967068706),(1384,1080990919329906854),(1385,14905419607257672720418),(1386,98967590600758),(1387,8389369910),(1388,1085496716772876464),(1389,16107036726),(1390,8966180598543021457585),(1391,549489187821428762),(1392,8634008583232654786698),(1393,1085481323139948679),(1394,9298240006262598221958),(1395,76472675500278829288685715),(1396,1094503917571219669),(1397,6862598652675005603862),(1398,1085495617529675945),(1399,869298643206905910),(1400,139102986313901),(1401,932325396946477110),(1402,1085497266528559277),(1403,869296444452053046),(1404,409845160357371918),(1405,1040448076048335047),(1406,1089997561312190569),(1407,968388282986668167),(1408,1085481323207401670),(1409,134706416214162),(1410,972895730300936330),(1411,941365585442832528),(1412,1139544310817661106),(1413,98416425255046),(1414,1094498968359354514),(1415,1135020361701244960),(1416,563016481592762393),(1417,91812912316438),(1418,968361341193633882),(1419,127008761233542),(1420,1040455773166575750),(1421,76171182131344440615600298),(1422,1040450824424702118),(1423,968361341193633816),(1424,1040455773166624934),(1425,64684615475615000980488224),(1426,896276805899272230),(1427,1040449725651321031),(1428,1040455773166624902),(1429,1139539913106628796),(1430,1022377595465416742),(1431,1139544860371943580),(1432,1080966174814453809),(1433,537328847096122237376208683148),(1434,8855432564711244300430),(1435,130304208887976),(1436,1135012665119735840),(1437,562985691509096480),(1438,62871706577752443885592712),(1439,128103306305670),(1440,1085496717980573866),(1441,130302598029450),(1442,138549069201438),(1443,927847086958313487),(1444,1089970077414260850),(1445,837768498281513018),(1446,4280162600086766542898),(1447,62125628506126),(1448,810742502202261534),(1449,864790096045736000),(1450,1135040711928258738),(1451,1080949679992610849),(1452,576511335140163601),(1453,1139543762806472877),(1454,1094503917571063974),(1455,8486466149785069477952),(1456,1094503917638443174),(1457,121510397894802),(1458,65289410570967669760229511),(1459,1139539913509134509),(1460,16912711773),(1461,72542633271594239006277657),(1462,72846488431799445993480224),(1463,1049465171444301974),(1464,1139543212648366256),(1465,9298248963432396005392),(1466,927798153926205494),(1467,435806883542358030672054009992),(1468,8375371309099063795754),(1469,7969961829221736317074),(1470,1139540462124204220),(1471,1085496716369961130),(1472,927847086824210465),(1473,1085494518957547689),(1474,8892141388778314014750),(1475,65289410570967669760229521),(1476,869298093518282912),(1477,35737886392352),(1478,1094498967956816050),(1479,1139543210836074669),(1480,50583440990233),(1481,576523981604741199),(1482,35738154893344),(1483,1139544862318485692),(1484,292764215570333721),(1485,66497856833787026402869393),(1486,131957033476264),(1487,544992735355478071),(1488,138549069062174),(1489,1094503917571219657),(1490,1080990919330169005),(1491,48384350765126),(1492,131955220422710),(1493,941365025686413327),(1494,62129386946608),(1495,124806650757288),(1496,98967590600871),(1497,900812294585450633),(1498,869293696008462390),(1499,463918595878543382),(1500,65288783476248604570755208),(1501,1139543762470928564),(1502,995413729243398294),(1503,1080950781651591198),(1504,1094506661450473502),(1505,8486430102296889712670),(1506,1040418382992457758),(1507,1040418383730794526),(1508,1053941280395296874),(1509,98967590625448),(1510,927840490828922958),(1511,126457662259239),(1512,9335137981520594567344),(1513,15705358447),(1514,83015275634702),(1515,1085489020459876528),(1516,1139544861982597307),(1517,133056611958907),(1518,963853886832238615),(1519,1085497817761079469),(1520,544755279439118145865691332752),(1521,711654509138894875),(1522,6862891406991749799958),(1523,17594266599441),(1524,810742502202146832),(1525,1035926881885814886),(1526,963857191340261391),(1527,15436021799),(1528,1085495067438088337),(1529,4058639521273291726862),(1530,50031738740753),(1531,391843957598109727),(1532,7969961829223145488518),(1533,131956831289383),(1534,16913416315),(1535,9298240006266356580493),(1536,968367938397724810),(1537,43433930833951),(1538,138554908754137),(1539,623985859804967667872587481233),(1540,16912416861),(1541,70921721561102),(1542,74055635761024430757281999),(1543,851283145185796150),(1544,15705161839),(1545,968386083560824967),(1546,102266662445195),(1547,508963386433077262),(1548,463918595744325646),(1549,138544371122208),(1550,66528238829624),(1551,644064778452729887),(1552,8523368657784717566090),(1553,623994927707701334441653354552),(1554,7896048723000072126550),(1555,56825306493165181198278795),(1556,102264246067216),(1557,1139539912234213546),(1558,1085496716705767594),(1559,1094498968627724434),(1560,4612230989720387510304),(1561,680106771759169623),(1562,1085494517682217105),(1563,9335137998015349260457),(1564,7121271974300937879709),(1565,56826044448500371395133588),(1566,544971292731113504),(1567,35738154827808),(1568,9335110968169972957372),(1569,508942495779258400),(1570,517946946456272922),(1571,1139531666568159420),(1572,121504625459232),(1573,9297699507231668002848),(1574,66496823744058005491163275),(1575,128651451367534),(1576,1094487969752801310),(1577,391856601981779999),(1578,329425402050441039731567489663054241693810),(1579,131957100494959),(1580,1049431081818857606),(1581,954873082702602381),(1582,15436726383),(1583,8892371093803142553798),(1584,1085496717980688557),(1585,936862535235281035),(1586,16242262139),(1587,409875398537764893),(1588,56628540211214),(1589,1139541010738438208),(1590,1139541008456736798),(1591,544997681681326112),(1592,8854941606369753817102),(1593,128656685883470),(1594,16107815023),(1595,79169199742992),(1596,648588719448096800),(1597,1085481872895901865),(1598,114904871215135),(1599,1053955573106606110),(1600,138548129538064),(1601,495439944778039327),(1602,995410430440046736),(1603,1080949679992332315),(1604,114907555758112),(1605,711631420401696798),(1606,8590934095),(1607,391848905400377370),(1608,117653784223767),(1609,35737886392351),(1610,499935296524386319),(1611,66497856833787026402918545),(1612,563016479982411808),(1613,53198971783200660266270860),(1614,435803256211424802027778613279),(1615,134702188298408),(1616,102265185853575),(1617,133606770761839),(1618,72845418363038630533013646),(1619,1135039059975954544),(1620,1085497817760637039),(1621,837719562094108699),(1622,76472675437228434505547921),(1623,74054565611136138632970388),(1624,55617266144289887205113992),(1625,76472675473257231524511897),(1626,1085494517749383337),(1627,544971292731113503),(1628,1085481323140030609),(1629,65288783413198209518993543),(1630,55616823422429918951276689),(1631,8855473049822850195506),(1632,1085481322938507406),(1633,139104597156028),(1634,8154420235271450837128),(1635,131957099815024),(1636,138554572234864),(1637,65591937173778705698422924),(1638,64684505060910222651138134),(1639,113254932684857),(1640,810742502202245148),(1641,1080962878159519856),(1642,133057014087794),(1643,70728027219221609805037674),(1644,138554169442397),(1645,71635238106271946609098888),(1646,105563720744993),(1647,105563586011200),(1648,864793391291850816),(1649,98967926169768),(1650,128105185681579),(1651,837755296490463263),(1652,391843407506751519),(1653,1139543762806513837),(1654,114907555790936),(1655,40212392446790313205270241617478090768),(1656,544992185599778838),(1657,1139535513248047272),(1658,1053944577990287390),(1659,15704481912),(1660,65288156192370657376403591),(1661,128658296496230),(1662,1080990919329906822),(1663,98967590600794),(1664,138554170097787),(1665,66800715464475091397607563),(1666,128655343706166),(1667,1089973375009251358),(1668,102265185591326),(1669,9297996781647895527547),(1670,138554706968699),(1671,73147133363158017295720562),(1672,138548129783824),(1673,126452226809958),(1674,409860003764289553),(1675,1089984367709536369),(1676,16241868923),(1677,105563317084191),(1678,86871619674145),(1679,102264782938136),(1680,133051108515864),(1681,12483256374),(1682,9335137998015349399721),(1683,102262634700827),(1684,102264782659642),(1685,1135024764043100249),(1686,869293696008462448),(1688,86871620321313),(1690,869295894763380881),(1691,73147133381172415805235314),(1692,869298643206905946),(1694,9335137998015013798060),(1695,72846414748457629229113520),(1696,72846414748457629161889937),(1697,119310770569368),(1698,869298643206905995),(1699,1089984369185931345),(1700,8929305058264329347104),(1701,7121285486749087408273),(1702,1040450275608486038),(1703,1058470170803527819),(1704,113262180917326),(1705,8523373161384681005198),(1706,1139543762403860653),(1707,70125667485965818562920584),(1708,66498041368780108440174737),(1709,119310837670039),(1710,1080994214576455824),(1711,58337459990950886725853323),(1712,7121285486749087408281),(1713,1080981568514555993),(1714,113259362320399),(1715,43433930866702),(1717,544998782938046486),(1718,1135024762164027481),(1719,1053921484755689487),(1722,126456320450662),(1723,76473561196237180582133928),(1724,963869287847886937),(1725,131955757547609),(1726,8053825565),(1727,7121289990348245041297),(1728,508963388580814862),(1729,544997681681137689),(1730,105563720712225),(1731,864793393237540897),(1732,8855473063568490938479),(1734,105561371533376),(1735,133054732394574),(1736,1058460275534078091),(1737,105563317993505),(1738,837749804301860987),(1739,55616380669045303061651592),(1740,626446022704158281875865084041),(1741,6641602569793717756041),(1742,936862535571259531),(1743,56825306493165181198278796),(1744,105565599522880),(1745,86871888109601),(1746,927847086958428193),(1747,1035933478015516705),(1748,7084261373319203307553),(1749,864793393640726561),(1750,62871558931738411075223692),(1751,8634112134683976319087),(1752,626468994139621559226317521035),(1753,9335142504913780359354),(1754,8966203116535453663366),(1756,9335137998015013822650),(1758,8486466157489234174016),(1759,1085484072322023622),(1760,133605830647955),(1761,941364485930737802),(1762,83572547919905),(1763,1085496716705276043),(1764,5756041752418271633441),(1766,8707921659766498533514),(1767,65289853522512868277403784),(1769,8634116679520457720015),(1770,7637672709877644050571),(1771,8855121781696299016225),(1772,14362599510),(1773,70730536206127803474788490),(1774,8855477611149120323718),(1775,684617516466962464),(1776,4722659247084141748241),(1777,972895731106586825),(1778,131952066560058),(1779,70728027169676516144496746),(1780,118761685377159),(1781,1053968770467364986),(1782,1053947873034772511),(1783,105559156334623),(1784,927847086018904097),(1785,105562780680225),(1786,1053921484755968033),(1787,105563720204321),(1788,1053947876525031457),(1789,1053947876122378273),(1790,70374918914080),(1792,69823804902845401920643094),(1793,105561505775680),(1794,128656685785178),(1796,1035941176878686272),(1797,1085493968866222280),(1798,1085496717645291693),(1802,13825482830),(1803,770176012641361937),(1805,98967590600833),(1806,1085473625149415553),(1808,105563585986593),(1809,12885901422),(1811,1085497268139434189),(1812,8966135552100313743546),(1813,65289927079803932852248712),(1815,8523413693781327315078),(1816,1056858),(1820,534846318626551399663375892616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x343a697c32702b9 0x33bc6974d0f859a 0x33be347871d0182 0x4c4227895b0eb9) (w 0x179401980b107ae 0x5bc18e8b490f0e 0x17c6878343062a 0x34641e98d168bcb)) (q (w 0x10941aa837d064e 0x36418a8bb91ab2 0x28c04f877f1692 0x343c2f2826f04d2) (w 0x1796347805f00c2 0xc545a482691935 0x179462a81750632 0x293409845e58d1e))) (q (q (w 0x50c0c6495b82ee 0x38c6a587070eba 0x2a7a62acd0f00d2 0x25c1348b4901b2) (w 0x179c69a4a9f98aa 0x179454f805f0632 0x19c4329868f19de 0x1aac0d181a7033e)) (q (w 0x5ac38e819b117a 0x14cc68c87b48bcb 0xd543bf83f10e82 0x2cc1d68863064e) (w 0x5d4216811f0f0a 0x17c18c8d3502f6 0xfb468b45e784c6 0x218c68683550efe)))) (q (q (q (w 0x4bc059831d0706 0x9a44f880330686 0x343c06d80d91692 0xcc69b48bd8bce) (w 0x343c45e812702ea 0x35fc5a448bd8bce 0x2a7e68780d902de 0xcc04f8c391691)) (q (w 0x343c45e8a9f024e 0x67c329868f0bce 0x66c19486ab034e 0x179e2f2816b0e3a) (w 0x58c1a1809f024d 0x2bf42ce48bd82d2 0x843a884dd08a2 0x1e943118de90046))) (q (q (w 0x48c05480b30092 0x1dfc15b811f01a6 0x293405947a58f0a 0x1a40c64a9f8252) (w 0x33b409980af1873 0x11243a880ef08a2 0x11e42b38a9f024a 0x2ca62ac5eb02fe)) (q (w 0x47c06d87a510c6 0x34d43c285eb18aa 0x784131805f0632 0x32f45a447a58dde) (w 0x3156687831502ca 0x27dc5fe83d11a2d 0xd404d80a514fe 0x364093812b02fe))))) (q (q (q (q (w 0x9bc134877f1692 0x343c45e8c550686 0x67c329868f0f4a 0x5ac38e819b034e) (w 0x1c744f085e70bca 0x68c4f045e582d6 0x5ac38e85e50ce2 0x1796051817e82d7)) (q (w 0x1bba2f3c0790319 0x48405947a58582 0x52c0bb412182ee 0x274c68c48bd80ae) (w 0x1aaa4e9cbfd084e 0xcac68c49e18656 0x164c14f82ec98ab 0x263c4fe85cf0a06))) (q (q (w 0x31941cf83d300d2 0x346418987bd02d6 0xd541be8c550d56 0xc4c6328b2b13a6) (w 0x1dfa281cbfd1a32 0xc9c38e47bd9b06 0x2a143de86709937 0x2cac3c28c9b0f56)) (q (w 0x1bbc62987408f7b 0xdf43de8751079a 0x5ac59583550706 0x1aac5fe831318ca) (w 0x140e4e9850318aa 0x34623dec1e309e5 0x2c0c2e745038a06 0x2ff4189821f05da)))) (q (q (q (w 0x274e0048d19029e 0x2fca281c50318ca 0xe946e14bf380f2 0x2d2461b84bc9937) (w 0xfcc18683111332 0xbdc54883f516fa 0x97c329877f0a2a 0x31945fe825504ba)) (q (w 0xc4c3474cbd9a32 0x12ac5be848119db 0x1d42677c3d707ee 0x113c22888a99152) (w 0x17bc29a80e69a1f 0x32262278c889a2f 0x7a40f78a2d0ee1 0x1bbc38e825f049a))) (q (q (w 0x2f72697c535064e 0x38c53886ef025a 0xaac1c680690316 0x2eec3fb83d312a2) (w 0x2a144448a0d0b9a 0x1dfa538c16b0a2a 0x83c1898a711a5e 0x29c64fb84870912)) (q (w 0x1dfc1eb85ef0955 0x14141af8b01079a 0x11e40b58a71097a 0x17ac3c24a7193ee) (w 0x2b8657083d49603 0x10ea1efc3df0781 0x3f435d4bdd86ae 0x23244974d2f81fe)))))) (q (q (q (q (q (w 0x4ec0a3492f8e3e 0xe9c1cf41478286 0x2b40238b42873f 0x3a436f4b4387a2) (w 0x2b044644d338cc6 0x29562908a549193 0x1bf2560c06d0311 0x2df2496c92d17ca)) (q (w 0xe944cc4be58a2a 0x8ac2e84d378a0e 0x34ee29088951c1a 0x125a4d0c1a11341) (w 0x6760ce8073047e 0x1c3a689cd130ee9 0x12e43c64d59999e 0x178c1744d6998ae))) (q (q (w 0x35c61f9855a8bc7 0xcac35081a90955 0x12aa6b9c5f307ae 0x2fb40c44d7f835e) (w 0xcac3504bed8d42 0x7aa6c5c1a903d6 0x362c3888db7864e 0x36ee13981309b17)) (q (w 0x17826e1cc8d0e69 0x28c40934dcb88f2 0x18240178a5f1b16 0xc2c0b2881f0e22) (w 0x362c1778307061e 0x28c661281330d42 0x37643508d8b14bd 0xbd40ec4dd18266)))) (q (q (q (w 0x1d2419982c70602 0x3ac6c587250d82 0x7dc37282b70ea6 0x4cc3508189092e) (w 0x113c4d242f59b16 0x207c38882f5025e 0x30940178dd91b16 0xbd60f587471ba2)) (q (w 0xdf44fb8c4708c1 0x2fb66c58bec988f 0x2a462381630251 0x624034802b17da) (w 0x28c409986a11b16 0x7ac612802f1bb2 0x1d546e881fb0402 0x311e0f5832705ea))) (q (q (w 0x37fe3a788750165 0x362c703c0690311 0x383e6ec81330d42 0x2fb66ec813317d9) (w 0x2fb405583831539 0x58c0b385d11c1e 0x311c093812f01b6 0x374419382f50eaa)) (q (w 0x7ac5188c25005e 0x336c30442f59bb2 0xb3a5f6c0d902c6 0x1e3c0594c47854a) (w 0x58c30482350a4a 0x297c093423581b2 0x362c2138c47046a 0x11e46fe42358266))))) (q (q (q (q (w 0xb46c582350b9e 0x8d6227881f184a 0x8d4292c9a50ea9 0x1d1c3508d8b089e) (w 0x7ac17a8dd91462 0x2fb40944235903e 0x62424b806901c6 0x4a23c7c1331b16)) (q (w 0x2c40b189a5803e 0x1d3a5f6c02d0166 0x8d43c74cdb84be 0xb417a8dd90d42) (w 0x4ba11ac1eb184a 0x4cc6c58a5f13be 0x277a3c7cc25005a 0x277e388881f1b16))) (q (q (w 0x49c0b385d10a49 0x1e3c22789df1ba2 0x28c43a386a11b16 0x7ac612802d1bb2) (w 0x1e3e11a8711103e 0x58c059886319b5 0x954612802d01b6 0x311c2e6852493bf)) (q (w 0x362c2278dd1024e 0x207c612802d0e8e 0x1c4411a878f13be 0x7ac6ec8a3105ea) (w 0x8d452f8128846b 0x362c388878f13be 0xb46ec81330d42 0x7ac19381eb184a)))) (q (q (q (w 0xbd6637874e846b 0x8d2292c30f1999 0x264665478f837e 0x362c5ea812893bf) (w 0xbd2518c0690d42 0x2cc3a982f590c6 0x76c09780570402 0x1c443728d8b020a)) (q (w 0x34c06d81eb064e 0x297e0df80331462 0xbd4059838f18b5 0x4bc10082090ea6) (w 0x36c52f801f0046 0x6fc3728d8b1462 0x7ac19387110066 0x28c66c58b2285eb))) (q (q (w 0x7ac1938711103e 0x49c06d846094bf 0x15721c4c2090712 0xe24106812313be) (w 0x97c3a78033037e 0x7c0108a5f04aa 0x1e3c0f583270e22 0x1841fa80b28713)) (q (w 0x277c06d88629647 0x1d4c40888c5037e 0x1e3c0f58327103e 0x2b9a462c2f5089e) (w 0x16d43aa8dfd08f2 0x20446c581910b36 0x1040ed80d30ea6 0xc9c388881f037e))))))) (q (q (q (q (q (q (w 0xbd41c4844f03d6 0x6fc64e88c50e9e 0x7ac19387110066 0xbd635082f5089e) (w 0x297a1c4c0d302ed 0x27aa17ac2f504aa 0x166e3888d8b1022 0x2c22dac1eb064e)) (q (w 0x16d43a7887518fa 0x1c4401981e3037e 0xbd435081eb064e 0xbbc624817890eb) (w 0x80405883d70666 0x6fc6c58131056e 0xc9c388881f0066 0x113c17a878f03d6))) (q (q (w 0x166c3a748c590ea 0x36c0f5832710c6 0x9c1c7459b918a 0x18409781db06aa) (w 0x2ac100820500ae 0x36c069859b0162 0xbd443a844f118a 0xbd66ec8033037e)) (q (w 0x1f043a7892b0e69 0x2ac43ac8630b37 0x1541d38355006a 0x34c23c87ff0432) (w 0x17c0ba817b01b6 0x7ac17a85251b16 0x2c2462c1bf046a 0x204419b82551ae6)))) (q (q (q (w 0x207c0bc84791b16 0x182406c83270e22 0xbd429281bf046a 0x332495c8c503d6) (w 0x10ac20f82ad022e 0xa0c495803506aa 0x5d41da80570ffe 0x231430480d902f2)) (q (w 0x8d40f582f50a4a 0x128c39a48c5837e 0x362c25583d707a6 0x9c0718dd90d42) (w 0x23143a985eb08f2 0x14940df823502f2 0x166a495c1eb05ea 0x5ec055852908f2))) (q (q (w 0x36c06c860900be 0xbd42928d8b1256 0xb40df823503d6 0x11e443a459b918a) (w 0x182402f817b0156 0x6fc6c580db01b2 0x1d4c2f5899290eb 0x166c43a81790252)) (q (w 0x14946c588c5005a 0x6fc11a81eb05ea 0x1a846c58bd4846b 0x166e11a80691bb2) (w 0xb2c227881f1bf9 0x2543048129024e 0x5e40ba847900be 0xbd429281bf1b16))))) (q (q (q (q (w 0x166e2cd823503d6 0x21d61eb83db1bfd 0xb404087350956 0x362c25548c59b16) (w 0x26c01a8bd69257 0x24ac1ed88750e9e 0x23143ff807d0e6a 0x5ec23c8327103e)) (q (w 0x34c06c860900be 0x8d43c7859b01b6 0x7ac0df82f50a4a 0xbd65398222846b) (w 0x1d1a292c5a10bc5 0x840fa459b92b2 0x362c24084aa8bc7 0x1e3e2cf82e88e6b))) (q (q (w 0x14923ffc5a90e8d 0x204418145258a5e 0x3072181cd8b0e22 0xb0448e4875858a) (w 0x24762f88648918b 0xf5c4954235846a 0x362c50487469257 0xfbc5f2875507ae)) (q (w 0xba429d874d1b86 0x24aa4acc5b50e9e 0x1a14189875508fe 0xf5c0f587470e6a) (w 0x1cd63a887ff12b2 0x13643a3ca2707a5 0x36dc518871089b3 0x16d43a7855d04aa)))) (q (q (q (w 0x362c43e47ff8e6a 0x256629d82e89257 0x308c28a874d0b4e 0x1cd438888111256) (w 0x1d3c3ff875309c2 0x207a2d3cdb70b6a 0x7ac2d38735864e 0x21f4431891c8b4f)) (q (w 0x218c2ae47ff9b16 0x17c419b864904aa 0x19261aa84eb1b16 0x1ffa48ecdb71021) (w 0x298c2c387531022 0x1d3c37283110a42 0x1c4440f85a70b6a 0x1922495c1eb1b6e))) (q (q (w 0x1d4c40887ff0a3e 0x1b942c485870c12 0x207c2d385b50e9e 0x18264958db70e22) (w 0x192620f80c90825 0x14ec6db881f0b35 0x18242e685150e9a 0xcca2cdc5b50e9e)) (q (w 0x1c442cd82ef123a 0x166e6c58db7103e 0x1d522d0c5a112b1 0x1a12181c59b0606) (w 0x1b946c58303046a 0x2dc10b42358e22 0x2b3c30884971156 0x199c2be82c71bbe)))))) (q (q (q (q (q (w 0x1d2419586a1046a 0xb543728d8b0d82 0x1d5439a85a70ac2 0x1c443a981eb0b36) (w 0xba205bcdb71022 0x14fc3e342358a7e 0x12e41bd8b8c858f 0x14542e843038f52)) (q (w 0x1c742d4871286f7 0xe4c29c83be8b37 0x16d640a86f08b4f 0xf441e9837d14fd) (w 0x199e194881e8c13 0x269a170c2ef05c1 0x53c31446c193ca 0xb0437a46e5829a))) (q (q (w 0x50c38247358e12 0x31bc3c247498eb6 0x247a3a9c6ef0e3a 0x31a23aac2390b92) (w 0x148441b47c780d2 0x11544cb47ff83c2 0x20461c1840088ab 0x14c43bc8d0f0ee1)) (q (w 0x2bf400a491d8a5e 0x1de42038d0f0ee2 0x184c305860708a2 0xddc3b3872f08ae) (w 0xf6c3a0891d07c2 0xcb200ac3d70f0a 0x2bc59f81bd038a 0x388a1bbcbf1015a)))) (q (q (q (w 0x14fc68c837704de 0x1dc41b583d1008e 0x2c222bc3d306d2 0xd540e187ef167e) (w 0xddc1d4823b00ce 0x388c137855d1ae2 0xd741b583d10c46 0xda43b8853f1a32)) (q (w 0x8d21bbc45707a6 0xf4c1b487711a32 0x8d61bb877f0bde 0x10e421d84190501) (w 0xdde22887848503 0x5ac20cc7530efd 0x5ac4e544578652 0xca438e86ef0582))) (q (q (w 0x1a3a2f7c4570a2a 0x1c1c0b584871132 0x1bbc160881f0656 0xd52305c3290e3a) (w 0x27fc50684d11c4e 0x36cc2f784bd0c16 0x182e22b85150656 0x1d44397c4511bf9)) (q (w 0x5ac2f784790c16 0x25622f7c329103e 0x17bc305c77917b6 0x17be194881f0656) (w 0x12ac6fe83d71a1d 0x1fd43c3475382d6 0x1c1c0b585ef0ecf 0x1bbc160881f0656))))) (q (q (q (q (w 0x182a2f7c3290e3a 0x182e194881f0656 0x322452085150ecd 0x207c195870702d6) (w 0xca438e86ef0582 0x1e1430585ef08ae 0x1744115850888af 0x182e40f89588bdf)) (q (w 0x32323b3c49d0eb9 0xddc36847f59602 0x8d41e9875106ae 0x1a4036865307e6) (w 0x1d0437784570d56 0x5ac3b38cd50fea 0x346438384570d56 0xdde0208066846b))) (q (q (w 0x8d2383c3a51441 0x115c3554235864e 0x245c1af88248ecf 0x353c3c884bd00fa) (w 0x1dfc24a87410736 0x17340f985110a2a 0xbb41478b0303c6 0x31944e9821f13ee)) (q (w 0x53c19384570e3a 0x346400480030626 0x12560df8b8688af 0x247617b82050fed) (w 0x304a48fc4e1173d 0x16a467f492b869e 0x11a41df49939692 0x351c2ec85d30956)))) (q (q (q (w 0x21f21dfc5a91b1e 0xefc67787850f4a 0x1e42d48d190ba6 0x2ff463285151b1e) (w 0x11a6193859a877f 0x16a46a48d19077e 0xc9c68c43bf9b1e 0x5ac53386ee8f4b)) (q (w 0x3154355487d9a42 0xf5c2408d7e8d57 0x2d24189891d0d1e 0x174c28a8a530ba2) (w 0x1d746328bfd1a32 0x14542a4877e932f 0x2ff42ec85d30a22 0x3642c949cb98ca))) (q (q (w 0x27c6dd459381b6 0x5e40bf862317da 0xc4c0df859315ce 0x115c281865310fa) (w 0x173c28a877f07ce 0xcbc6328a530ba2 0xf5c68c8bfd0626 0x319427a801488af)) (q (w 0x174c6fe40158efe 0x115c34745038352 0x1d7400a85030902 0x279c4cb40158d56) (w 0x5600a8c6517fa 0x272c2408ced0ba1 0x2ff468c85d30956 0x1aac0d48cbd0eba)))))))) (q (q (q (q (q (q (q (w 0x5668c8469002a 0x115e3d28cbd0b35 0x2df41d388a307a1 0xefc5388a7b091a) (w 0x1d746328d190bb2 0x10ac107845708f2 0x1aac00a8bfd0b9a 0x140e3d2859a88d3)) (q (w 0x2f922c9c5d31171 0x11a2311c2f71522 0x145428184570b26 0x1e1222bcbfd18ca) (w 0x1d742e983bf0ea6 0x5444a84bd08f2 0x115c4f08c6517fa 0x140c19784191a32))) (q (q (w 0xc444c9401582d6 0xefe5fe8d19061a 0x1d6a20cc2bf055d 0xafc455445793d6) (w 0x4ac1c588d688d3 0x13464d438b824e 0x218c444808a8a07 0x1a3e0a681748b27)) (q (w 0x1792355c5d30f95 0x202c19b40a7814e 0x1e946fb859b0ba6 0x95400a85a918aa) (w 0x1d4e3e088ca8bcb 0x542d485e50dcd 0x1f2e2e987968bcb 0xbdc1fa8d711331)))) (q (q (q (w 0x1f2c32584570a2a 0x12f43af8df70582 0x31546328bfd098e 0x16a437387a50b36) (w 0x27aa22bc5e5002a 0x31546fb859b1016 0x1b9c00a85a90f4a 0x2df22cdc0150b52)) (q (w 0xbdc5488c37077e 0x1d5c2cd875b0a2a 0x16a46328bfd08ae 0x28ba00ac5e5002a) (w 0x71405943bf889e 0x166e31e874488af 0xba22d4ca4d0bfd 0x1e4c17445e5802a))) (q (q (w 0x1a940d1866a8bff 0x1e9621084148c7b 0x3132405c3990a19 0x66c66e86cb029e) (w 0xfe61c283f890fb 0x37aa451cc111c45 0x2f9c32048b99a02 0xf541d283d29197)) (q (w 0x264e2f5865491af 0xbb24cbc4510959 0x21da4e5c3110432 0x224c3bd48778ba6) (w 0x20e62e988389127 0x2bc056802d038d 0x274e51982ec838f 0x1c624f0c4511839))))) (q (q (q (q (w 0x1a2a4f2c6f50b5e 0xd0a504c67d0b5e 0x2452510c269059a 0x37e248ace210b5a) (w 0xcac513cdf70b5a 0x1f541938a318faa 0x294e19387d49467 0x288252fc1071a35)) (q (w 0x15046414a21838a 0x22f60dd88bc94e3 0xf7a573c54117e5 0x6843d843df8a66) (w 0x1f2e0d287ca95fb 0x382a580c53f1115 0x6fc5f64b03869e 0x1d4e1a88752967f))) (q (q (w 0x39a0d2c1a510ed 0x17a452740e78346 0x6462f9819090ef 0x23f2294c1bf0a51) (w 0x362417445f3837e 0x17b62f682e891fb 0x1292439c59f10e5 0x68c68b4a4f8bd2)) (q (w 0x6760ce81889693 0x2e1e16682cb000d 0x1db25c6cd8d0e31 0x16bc37b4bd58b5a) (w 0xcac3ea4bd78e56 0x2fb60f787d897b7 0x2fc6188830d175d 0x314a450c8a10d2d)))) (q (q (q (w 0x16b43514bf39466 0xfcc17a4bfd8d4e 0x27ac12a8cc712e2 0x28cc17ac5d3066e) (w 0x3bc4d1864f07b2 0xb0c1608bdb17fa 0xbb467b8a53171a 0x1a2c18986350266)) (q (w 0xf645198c731366 0x2f6c5fe82c30faa 0x2fcc5fe49718b5a 0x25c45f9c2c317b6) (w 0x268c17a864a92e3 0x18d4189813305da 0x1f541ec8a330d0e 0x33dc5298b8d0582))) (q (q (w 0xb0c5ed8bfd01de 0xbd65f98c7312e2 0xf4c2e983d7132d 0x4dc313828106ae) (w 0x31cc36280ef00ee 0x33dc4b8872717e6 0x31942b08a330586 0x2f6c5fe82f5026a)) (q (w 0x2ff4161892900d2 0x2ff431a8a3317b6 0x4de5198bdb0586 0x15842fc8241055d) (w 0x1e4639428198ca 0x62407180690ff2 0x4dc05b8a33092e 0x130426184cc85eb)))))) (q (q (q (q (q (w 0x90412d80730502 0xb0c17d82ff0bb2 0x174c19987d505aa 0x62419b8cfb1466) (w 0x28cc2e980eb01da 0x28cc24b82f50586 0x7243db86b08483 0xb0a0e4c241039a)) (q (w 0xdbc54d41cd8582 0xcac5fe4241948a 0x7260e681c90faa 0xa0634585ad0d0d) (w 0x37c087811d0891 0x23440ac817b02fa 0x75c02980450096 0x27dc3ee899e821f))) (q (q (w 0x8bc0f985d102b2 0x43c004822303c2 0x162425d890305da 0x2dc584857b0afe) (w 0x31941ec8313026e 0x5642e7410f8faa 0x47625d856f11a2 0x88e0ac879113ed)) (q (w 0x193c17ac25d0f29 0x5ec0be80df037e 0x11408e8a1b0446 0xbb44e0820f00a6) (w 0x103c319814f1396 0x2dc58485d9021e 0x1f541898c65026e 0x1f0457f411d87b2)))) (q (q (q (w 0xbec2f8864e85f7 0x2c2451982c918e6 0xb0c6328137016e 0xa042d6811d07b2) (w 0x4760e48bdb17fa 0x62419bc0691591 0x2ff451f825701f6 0x2dc51982c317b6)) (q (w 0xb2463944c1826e 0x28cc5ed8bfd0982 0x6fc17a864a8983 0x114025822302f6) (w 0x103c10786c700a6 0x1304402810f05da 0xc4c08e8a3f04ae 0xb0c5fe82d50502))) (q (q (w 0x17640e48bdb0faa 0x4dc05b83d91466 0xc9c5c6410f98ca 0x43c0e4c7d5023b) (w 0x2704468410f99ee 0x1fcc25d815913a6 0xf642bc85cf0b9a 0xbb46328137016e)) (q (w 0x88e3ea810f0266 0x267c140c44f1839 0x5642c084bb0ade 0x354c58242f598ca) (w 0x2c8444183690006 0x37a40ee44c19652 0x36c2261c9c10096 0x2df43dd45f180a6))))) (q (q (q (q (w 0x130c2f881d313a2 0xbd42bf840f0502 0x2dc1ec81590b86 0x7341768c65026e) (w 0x4cc1938b8d19ee 0x88c2c087d5021e 0x1e4454e83d08503 0x17644458cfa85eb)) (q (w 0x15bc22244c380f2 0x2dc2618b8306c6 0x95a261cc65026e 0xd5426187ab15fa) (w 0x1e44f58cc70a3e 0x2cdc4e082f518e6 0xa042e889d3045e 0x33dc0e682230b12))) (q (q (w 0xcac1078b8d17fa 0x2c2451982ed064e 0x319409b80b707b2 0xb0c3ea810f0266) (w 0x33dc0e68332821f 0x2e341778a330ba6 0x1f541ec810f0612 0x1c60388252821f)) (q (w 0x21ca0e6c317154d 0x88e35186ad080a 0x1cda117c3a50739 0x19a210ac759042a) (w 0x12ac2298d2b08fe 0x238a140c433095a 0x33942aa433392ba 0x22fc28b8d370ab6)))) (q (q (q (w 0x130e2d186f2873b 0x39437345f18dce 0x10c0bf45f98cd2 0xe20abc15d02ae) (w 0x4b6096812b038a 0x71627381f909ad 0x1a7c39b81430df1 0x189e60a822083f3)) (q (w 0x1ac620782890afd 0x572362c38f0f85 0x221c3b047918092 0x166e3a287830b36) (w 0x1b5e34f86d70e6d 0x1e560cd817b19b9 0x1ab2254c4a90e3d 0x1cd436e47c39142))) (q (q (w 0x1c6c16087808e6b 0xe744ee47dd8dda 0x1c7c5b586628fe7 0x28bc3c048058e2e) (w 0x109c2ca48738e86 0x221e63486a4884f 0x1eaa450c0f51b2d 0x1eac715497180c2)) (q (w 0x1a6c3e18c42932f 0x1e439f49c184be 0x3d406649cb8d52 0x7bc261885693a3) (w 0x168c35744c39a26 0x55c0bc49d38d46 0x7bc5908cfa82af 0x2f5442b4a3f83d2))))))) (q (q (q (q (q (q (w 0x245441c4a4583de 0xbbc1848313171a 0x20e63ea82c307b2 0x33da08ec2c10239) (w 0x47415848399072 0x33dc2b9844901c6 0xf6413d88390b9e 0x1f5400a810f0586)) (q (w 0x12ec2ba899e823b 0xecc5ec8b8c9073 0xd7467b83550582 0x38c224844b0ae6) (w 0xb0c13d82b5055e 0x56441c8a170faa 0x541ec810f023a 0x4740ac8839147e))) (q (q (w 0x47600a810f0586 0x15ce6638c6f19ed 0x12ec2b88cc31371 0xf6417280dd147e) (w 0x1f5400a810f0586 0x147c6634839823a 0xb0412b86ab0f56 0x2ff42e88cf708d2)) (q (w 0x9ec1ec832b05ca 0x4743ea810f0586 0x2e34518883902b2 0x4763ea8015064e) (w 0x33da234ca450585 0xb0c355c27b0f6e 0xc9c5c6811d021e 0x2cdc287411d8faa)))) (q (q (q (w 0x6fc49248398a0e 0x1c5a48ac0af015a 0x1a9251fc71b0a62 0x1bba522c6e901de) (w 0x1432553c6dd0b56 0x68c2504a299452 0x2b2e56586f28943 0x2aae2128a4d1555)) (q (w 0x1c3a57ec0c70fe1 0x1c1259bc71b07b6 0x169432b4b6b87b6 0x16943494bd58c82) (w 0x6f409446938cfa 0x6d468f4bd9805a 0x2dd45224bdb9b42 0x2f0c21b8ba71222))) (q (q (w 0x16c43af4a45974e 0x346ca4b758e12 0x23625f9c00b000e 0x23661ae88891b3a) (w 0x27dc1aa851f0ba1 0x1a3e069868e9827 0xa4260acc6505d1 0x14fc7114c238186)) (q (w 0x310e12a8c68984b 0xd0a432c8650ab9 0x14bc3814c498596 0x224c3754c558e0a) (w 0x2e3417448938e32 0x4bc151812898b7 0x31f629c868a98e7 0x2f8e09d8be30cf9))))) (q (q (q (q (w 0x1bf223ac39308e9 0x2c209cc13917c6 0x148445b437786ee 0x31f663e868297c7) (w 0x32d2641c82d05d1 0xafc3894c8984d6 0x32ac3734c9b8cd2 0x32ae40f8c5a993b)) (q (w 0x32f61ab87b91b79 0x2a5a661c92d0ced 0x1eec40483d3009a 0x29a61ae8a689997) (w 0x2372666c1b70ca9 0xa1408748dd800a 0x14742f74cd598ca 0x336e25c8dc08bdf))) (q (q (w 0x3396204845d0891 0xd8c5d18b051459 0x290c5fc4b058972 0xcc25fcc409136a) (w 0x20240ac4331890e 0x33b628f85d1074e 0x16242e789b902b1 0x2f8c26e8835175e)) (q (w 0x2a141b184e5140a 0x281606e8ced06aa 0x198a5c8cb911599 0x337a32cc659035e) (w 0x2e4632c8b91036a 0x150c17485631155 0x138439087f70e36 0x207c421859d0b06)))) (q (q (q (w 0x207c25683d708b6 0x1c7c3318a5f08b6 0x36fa2a1c8c90dbe 0x158e3d5845d072a) (w 0xd6a52fcd4d06d2 0x207c6414be387d6 0x33b62a0861c9907 0x33be17b891d04e1)) (q (w 0x33bc4afc95f0e41 0xe4438d83d7156e 0x207c1e183df0782 0x316c1ac80910a82) (w 0x10da048c541103e 0x316e38f83df88a2 0xbda048c0910c85 0x1c82281c7c90a06))) (q (q (w 0x1e2c28187c99c06 0x1c5c0348c6904aa 0x1fc416802116ba 0x27b4011808702b2) (w 0x2443884cef8dbe 0x1fc306871319de 0x2d7438b800500d2 0x942048c0210046)) (q (w 0x4fc30781cb044a 0x63435c870d0282 0x1b7c07781ef1602 0x4427a80690b62) (w 0x1c4438980910d36 0x8c5ae87170a7e 0x207c29f82e90042 0x840118b5d0e2e)))))) (q (q (q (q (q (w 0x89629f87168397 0x1c4c0a385a31849 0x36144b88794828f 0x1f4c46488048c1f) (w 0x27b404b80610a06 0x2ce40ac80910116 0x72c00f844b089e 0x1c46010802316ba)) (q (w 0x27446485031009 0x2ce4388817b037e 0x4ec33f81470c1e 0x27b4389869b0266) (w 0x22c00f844b089e 0x1c5c0e581590122 0x22e010802316ba 0x22c0488e070d35))) (q (q (w 0x2761898b2a8117 0x33746c287ab12be 0x112c389881f0116 0x8c5ae8225003e) (w 0x72c0ac80910042 0x4ee6d08e228117 0x8c5ae82250116 0x2a1438d408b8042)) (q (w 0x12b41eb83e706b6 0x20432186cb1672 0x72c225844f0116 0x8c048801f103e) (w 0x368461287168117 0x7bc29f84ce8123 0x72e29f8b2c828f 0x32aa1f3cd850d99)))) (q (q (q (w 0x2772281c3bb1c12 0x1c4a307c51513de 0x3162388c81f0c42 0x10144bb495f8416) (w 0x160c13f8b4c92e3 0x2ba45d1835493bb 0x2cb65f287f693df 0x33e25a6c5a30f69)) (q (w 0x116c44f4c59805a 0x33be38f80f90cc6 0x33e603f80f70331 0x15c06f82a702f5) (w 0x50c23b40df8012 0x11de20e8128854f 0x244a5d3c451174d 0x6a43544cfb8a7e))) (q (q (w 0x345e1d389669a1f 0x345a68cc39514d5 0x7c4384d17875a 0x346e44489ba90e3) (w 0x18c11e83b302f5 0x11de21184769a43 0x19d25d6c25f1759 0x1432695c6690b46)) (q (w 0x1dea6a3c39b14e6 0x29cc02a4d498bd6 0x1f4469839700b2 0x29ce1ab893e80b3) (w 0x35ce26b820915a1 0x35fe1c6820b09e5 0x2e7a6c6c5b10d0d 0xfcc4384d8f89c6))))) (q (q (q (q (w 0x2a3447b857a9b3b 0x52c03d81989b63 0x36ee04187f89b6f 0x11d638484750ef5) (w 0x36f658b84431619 0x299459085530e8d 0x94564474786d2 0x37065908b2914ee)) (q (w 0x29fa6e1c8d706a9 0xf346658dd31746 0x26f26e8c15906d2 0x5646e88889149a) (w 0xe5455b8220937b 0x25b26e8c3eb185a 0x6ec6db4dd39bc6 0x370e1b48dc29bb3))) (q (q (w 0x378e18a83190019 0x17426f5c9590ef1 0x37aa6ffc3110a42 0x18c43bf83f305ee) (w 0x1b0a6f5c235103e 0x32343a08deb04aa 0x207c38e847f0f0e 0x8d471146c3846a)) (q (w 0x237c4544787802a 0x1de43b88dfd089e 0xfcc3c3853b0a7e 0x1dfc36187f50e82) (w 0x19c40da881f0c62 0x1d7400a82350e3a 0x6d46f046318dde 0x1bbc11a881f0e3a)))) (q (q (q (w 0x18c633886310ca6 0x17d2329c1331581 0xaf42fe819d026a 0x207c29a85e4826b) (w 0x6fc090419d846a 0x1d4407786ee8243 0x1dc431880e314be 0x1de42a087410a7e)) (q (w 0x62c0ce877f0a76 0x1bba0b5c16b048a 0x1c740b58785196e 0x5ae3b38787046a) (w 0x19fa0cec2051531 0x17a42ce4235827a 0xd4446c45e989c6 0x19c61b48cca8c63))) (q (q (w 0x205442684670ad5 0x119e2d2858304fe 0x15ae2aa84ff09ad 0x15ac268854f0a11) (w 0x7cc19580b10442 0xf444a48c35124a 0x24f46e3884b0106 0x1994336856b87e6)) (q (w 0x150429d866f0cd6 0x5aa361c5350a7e 0x11f430946ef96ba 0x37c45e461388f6) (w 0x34741958bda81bf 0x1b0c22c471d865e 0x347419786590e3a 0x24f232cc19b1b8a))))))))) (q (q (q (q (q (q (q (q (w 0x1b0e3e0835506ba 0x5aa38ec5eb0ce5 0x2f9c32544918922 0x1ab40d386548e83) (w 0x1d7619486a68ea3 0x1d9e40f83271101 0x1d0c6b28c190ee5 0x1de64428bea8ee3)) (q (w 0x1b43c182610ee9 0x1dfe27088ec84c3 0x147c072838b0e39 0xcfc19985cd1036) (w 0x2084132826b0652 0xa7414f80e3103e 0xca440d43338b76 0x207c41080ef067f))) (q (q (w 0x386c14c83328e3b 0xcce40f826b04ca 0xca440d875117cd 0xccc2f5881f0caa) (w 0x302a199c81f04de 0xccc41d478584aa 0x14445bc85768667 0x32c2ea85d30b9a)) (q (w 0x23fc41845778516 0x2dc64f80ef1706 0xd5450788db0a42 0x9ec2bb85710b0e) (w 0x206c4108d490666 0x30c19487671076 0x207c193828b0196 0x1e1e1a78bd08aef)))) (q (q (q (w 0x174c1aa8b791211 0x245c41847f58baa 0x208415a88ff03d2 0x1c743f380b69103) (w 0x562440c88101c6 0x33a405b48859376 0xdfc41881ef110a 0x1fd4440855d09ca)) (q (w 0xa7c4ae85cd0a22 0xccc13d87870aee 0x20ec40d88211a92 0xa7e40f83290ece) (w 0x15742bbc77f1061 0x1dfe4108881145a 0x3bc3bf89f71259 0x7cc5de819b016e))) (q (q (w 0x140658343128a 0x308c0f1829912ba 0x5ac25f828d0522 0x20ec410881b053e) (w 0x207c19383291a92 0x32e2dd833304f6 0xb7214fc5eb0e11 0x9ec06582ef0ece)) (q (w 0x207c184829f0ba6 0xb1a065c5bb0196 0x15fc0b5433384aa 0xc5c2c685ce8aff) (w 0x148428f8e1b06aa 0x8c470d45eb903e 0x1dfe2e8855b1166 0x7342ae84bf09b1))))) (q (q (q (q (w 0x17ac70d84e506be 0x207c644877f0a42 0x17ae445883089b3 0x20843b385d509b2) (w 0x386a3bfce150b76 0x17542f547879166 0x264c03688210ece 0x2a3c3c345eb9036)) (q (w 0x36c4b04787903e 0x66c30a8d31063a 0x27cc15a47f5903e 0x3bc14f827f1103) (w 0x153453280b7064e 0x5ac25f8ceb0f0e 0x1b43bf85eb1042 0x16ec40f881b1326))) (q (q (w 0x1fd446145eb9c2a 0xa7c2e7891b063a 0x22242f583270b0e 0x206c4c9806d0efe) (w 0x17ae70a881f0b76 0x5ac25984d91061 0x14441f98d49039a 0x9bc6b88327053e)) (q (w 0x17ac40f85bb1c2a 0x2c40e18b42839b 0x386c105877f00d2 0x35c41f98521039a) (w 0x16ec2f5826f0426 0x346a0e6ce15103e 0x12ce278835106fe 0x207c18d83171c35)))) (q (q (q (w 0x207c19481cc89b3 0x9fc4c28e30839b 0xc9c14f45eb9042 0x206c6a485eb0eff) (w 0x156a2f5c81f0cce 0x170c3c3ce1b04ca 0x26d42bc8a1b1112 0x84c49a47f5903e)) (q (w 0xd5444484e506be 0x17342bd851f083e 0x22243c34885903e 0x22142e1842b0b12) (w 0x17ac0b587f50976 0x385406584d90cce 0x17ae0e6881f0b76 0x2a3c3aa85c31109))) (q (q (w 0x156a3c3c81f0652 0x1e9c2bc88890b86 0x207c13587870976 0x248454785768b87) (w 0x330a2bbc81f1042 0x66c7188329154a 0x2e244fb829f0e3a 0x135c1f780b7064e)) (q (w 0x11e42738cb514ca 0x20c214fc81f04d6 0x14443aa829f09f2 0x5ac6a485d50ba6) (w 0x7342f585c3097e 0x1d9c06585bb1c2a 0x17ac2e1816b0aee 0x32c6a48e15039a)))))) (q (q (q (q (q (w 0x283c5be41cd8b76 0x1c44c9429f8ab6 0x20840f785d510c6 0x156c2bb816b136a) (w 0x1d9c54784bb1062 0x9ac6a481cd0196 0x1e419f4071903e 0x174c27d40cb903e)) (q (w 0xe4c718433f8baa 0x35240e68767067e 0x1c60388511067f 0x73406587670f09) (w 0x136419f8511053e 0x1a5a038c5bb00e2 0x1c441d41cd8652 0xcfe5988a0a80e3))) (q (q (w 0x135e19384b90869 0x142227cc3270869 0x288c69844fb9032 0x9bc6b845778336) (w 0x143470b881a8b87 0x175451d8a7f0cce 0x9bc4c985d104aa 0x349426c85150c46)) (q (w 0x16ec40f80711076 0x3bc22580b68bd7 0x206c30a8be701c6 0x188c13789931042) (w 0x1fec2688c130bd6 0x10ac1aa83a7165a 0x349426c85d1172e 0x16ec41d8515103e)))) (q (q (q (w 0x17ae40f832900e2 0x174c2b4827f0efd 0x5ac5cb85811042 0x188c1328e1b1552) (w 0x145440f8d2509b2 0x174e41d80710b76 0x32c2e984b109f5 0x17ac2728c0d1c2a)) (q (w 0x9942158e1b1552 0x17443118b9704aa 0x145440f8d2509b2 0x32e41d80710b76) (w 0x20c441083330c45 0x20ec44a820f0196 0x36e2199c0710b76 0x1c440f83330612))) (q (q (w 0x2482184c5bb1076 0x14542ea8cf31562 0x7bc41d80710b76 0x12c440f88211062) (w 0x3872199c0cb0612 0x12f419986231552 0x16ec28a80cb0612 0x1c640f80711076)) (q (w 0x32e34b8aeb0dcd 0x313a174c07105d1 0x23740b5430980e2 0x13660388c8c8667) (w 0x13ee07486591a65 0x3a2ddc6590cc5 0x5722e9c6bb036e 0x2ec11e817b043a))))) (q (q (q (q (w 0x1c4299854a847b 0x5fc1d88be08bab 0x4aa2f5c2a30542 0x2ee406c83871766) (w 0xbcc426466783c6 0x1d5606d8be08e3b 0x1d9e4ba858b1231 0x18ea36dc6db02d5)) (q (w 0x168c3a2463b80e2 0x1e16038878e8eff 0x5aa3c3c071126d 0xa1c0b54285850a) (w 0x162e2c5816a850f 0x5aa2c4c58902d5 0x15ec0b545798af2 0x12e625c816a8af7))) (q (q (w 0x5aa2c7c5610b1d 0x158425f478f8fc2 0x15c62b8816a897f 0x5aa2bac57502d5) (w 0x1584147456f8ade 0x10562b08414851f 0x37f2256c0710959 0x161c0b547e180e2)) (q (w 0x1676038859c8b0f 0x16622cbc0710b2d 0x10240b5459980e2 0x1036206816a8813) (w 0x105a208c5610821 0x103c0b544178ac2 0x15260388548881f 0x151a2e0c0710b81)))) (q (q (q (w 0x1c42de454780e2 0x12ae03884aa8b7b 0x16fa253c071094d 0x158414845bf80e2) (w 0xa362b0828c8523 0x152a144c28902d5 0x158434a454b80e2 0x12f62b084bc8d2b)) (q (w 0x5aa3fac561114d 0x25d40b547fb92e6 0x206e2b089fe9033 0x5aa40fca1702d5) (w 0x2340b547a98f52 0x126e038849a811b 0x5aa410c07112d5 0x26d40b548319212))) (q (q (w 0x188603886209077 0x2802442ca1502d5 0x251c0b5488b8ac2 0x22a62b089fc914f) (w 0x5aa3dcc7b902d5 0x2ba40b548c39486 0x23760388a4691b3 0x164214bc071052d)) (q (w 0x15842b345918ac2 0x226e038889a8acf 0x5aa46fcba302d5 0x15845b948ed96aa) (w 0x2106420816a9213 0x2d6a492c97f02d5 0x25f40b549358ac2 0x251e50d816a926f))))))) (q (q (q (q (q (q (w 0x5aa4a4c5611775 0x28f40b5496b961a 0x25d60388b9292e7 0x5aa247c071091d) (w 0x30bc0b5497d95ba 0x1c4239816a92ff 0x2616562816a88e7 0x5aa1b3c36702d5)) (q (w 0x2f040b5499398a2 0x1e5e0388796936b 0x39a4ddcca302d5 0x15846aa40e780e2) (w 0x246648c816a93e7 0x343247ec07111f9 0x158467549fd8ac2 0x2806584816a93ff))) (q (q (w 0x239a505c5611b65 0x36d40b548e78ac2 0x176e2b085da942b 0x5aa50bc5611a0d) (w 0x1c45ac4a1b9aee 0x5660ac816a9447 0x5aa51ec0711bbd 0x1c463f4a439c52)) (q (w 0x297e541816a948f 0x5aa19ac5610669 0x1c44d0490f921e 0x6c603881b09343) (w 0x2262181c30302d5 0x1c463c489980e2 0x2a665b0816a9507 0x1cba2d0c0710b41)))) (q (q (q (w 0x1c4140472f80e2 0x2a962b08c048503 0x5254ac5611529 0x158463240158ac2) (w 0x22e603888b8958b 0x5aa3d2c5610f49 0x15845534a2b9456 0x21960388864954f)) (q (w 0x17924acc07112b1 0x5aa2f2c0710ac2 0x32f40b546b18d62 0x224e038889295bb) (w 0x5aa4dec9bd02d5 0xcc40b54a05940a 0x2ba6582816a8663 0x5aa575ccdb02d5))) (q (q (w 0x36c40b549ef93de 0x129603884a4960b 0x5aa2ffc0710bfd 0x36f40b5408b8116) (w 0x2c365fc816a9613 0x5aa596cce502d5 0x1c460a485b90b6 0x1e9c0b540718ac2)) (q (w 0x1e9e554816a8ac3 0x5aa26bc4d702d5 0x1d9c0b54aa99ad2 0x1d9e63b864282d7) (w 0x36c0bf80a10261 0xbfc09a40a1837e 0x30fc17780a10d22 0x1eb4255844f08f2))))) (q (q (q (q (w 0xfcc25487dd04be 0xae415b83d70f82 0x1da439886d510fe 0x28619787c30582) (w 0xba209ac7cf0e09 0x6d40d942ff98ea 0x1e363c682e88367 0x17023d6cc5705d1)) (q (w 0x382417445c18a22 0x2cc61eb84aa8f9f 0x17442e7851f0851 0x147e228875e8853) (w 0x1cba5a1cc1105d1 0x5740bd4b558902 0x1a442f4b598176 0x2d6e3eb82e890bf))) (q (q (w 0x1a9a5aec1b50cb1 0xba25b0c68b033e 0x2e6c57b4b73907e 0x14442de4b79863a) (w 0x2e2619386de96fb 0x350a5c9c94f05d1 0xca436f4b9b869e 0x67c0e64ba38d2e)) (q (w 0x2eee06783429767 0x348a5e0c0151725 0x11e42554bd18656 0x2e260d48b8897f3) (w 0x2e8a602c81b02b1 0xba2605c1a3036a 0x302c32f4c0d9a46 0x6bc5d986de9817)))) (q (q (q (w 0x69c0db8ba29767 0x125406986b29747 0x1ed43784c159b6e 0x17cc37685351833) (w 0x30540c9807b00ae 0x17ce1958d2313ee 0x33e407b81670929 0x64a0b3c9f70be6)) (q (w 0x17ce0cc80ab00ae 0xcac6918b9302cd 0x245c52786e882cf 0x115c2c98a770dda) (w 0x2bdc5da805f14c2 0x28845dd86f10596 0x2e2436f8d23063a 0xd40b386970b6e))) (q (q (w 0x121c4fb8ba30c7e 0x66c6058bb30cf6 0x2bcc6828b4282cf 0x47c0698a5714c2) (w 0xb2c5bc8af7176a 0x2e2436f831d1776 0x59c0cd86970b6e 0x2aec1c486b28b27)) (q (w 0x26604c807b00fe 0x1bb42998bd105d1 0x36c3e086e310c6 0x2b54100812694af) (w 0x22f418f83210326 0x2640548a5702fe 0x5a406e8bd894af 0x64c0cc8abb02c6)))))) (q (q (q (q (q (w 0x26604c8a5700ae 0x49c2e78201188d 0x15c0b181690326 0xca405880ab0be6) (w 0x36043744a578132 0x157405b84dd0dda 0x82403087ab120a 0x5dc094820103f6)) (q (w 0x32cc0698d9715aa 0x64c55d86b3195a 0x20c03d807f0dc6 0x26604c8a5700d2) (w 0x2aec6568cb315a9 0x164c04c802d0066 0x19ea04cc1670336 0x26604c81679766))) (q (q (w 0x197c19481b50dbd 0x68c34b45938132 0x26604c865f0b26 0xca404c897b0c7d) (w 0x164c0db86de8b27 0x1bca04cc0990c7e 0x10b41c545939226 0x33c36f490586a6)) (q (w 0x66c09381930b6e 0x295e2db86de92f7 0x3640b18bb50be6 0x2ac058805712f6) (w 0x16da2f9c1670336 0xd0c35986df19f2 0x66c0b7816301a6 0x1b9a4bdc16700ae)))) (q (q (q (w 0x253c579c6f1169a 0x1bcc0cd897b0262 0x2ed2051c0a30132 0x22f40c94b79862a) (w 0x29c5bc86df0b6e 0x66c0988127149a 0x2b2c60c40a782ce 0x14cc5c4c5b70656)) (q (w 0x2ed437186ed0dbe 0x36c06c87c110c6 0x17cc05180a9014e 0x29e0b380990336) (w 0x17ce03d807f0d65 0x1b8c376853315e5 0x1bcc06d87c110c6 0x1aca579c1670132))) (q (q (w 0x2e4e02480c1003e 0x28c579895b024e 0x28e05381670336 0x66c0598b791b3d) (w 0x2f042484af382ce 0x1b9c34b80990de6 0xd0c6a582ef0dba 0x16dc36f8af3012e)) (q (w 0x59c0c986b30182 0x49c00f81310146 0x562248c0a70336 0x12408281771782) (w 0x2403d805700fa 0x4c4093801f0922 0x124605381670336 0x2ca52bcbb514ad))))) (q (q (q (q (w 0x1244051819b12f6 0x59c06c8a568147 0x124406985f30146 0x5fa051c167014e) (w 0xb345da8aef153e 0x46c0b3819b0596 0x218c13940a78246 0x15ea139c0a90156)) (q (w 0x2645c44491818e 0x29a4bdc6df129e 0x59c4bd8af700be 0x33e435940a78146) (w 0x64c09480d302c6 0x59c02b80a70336 0x17c57b86df0b6e 0xc8a4bdc0a302ce))) (q (q (w 0x5846cf8a578462 0x1ec0a580a90656 0x66c19785b70326 0x25ec05381670132) (w 0x5d20b0c0a30226 0x2ed457780a91726 0x59c0cd82cb059a 0x58436f4af38226)) (q (w 0x5864bd80a315e6 0x2a8c2a4880f157d 0x1bb42db85331b6e 0x1f044318ad50dc6) (w 0x2ac12a820107ae 0x28c04c86f30152 0x4a406d8c7312f6 0x59c053819b02c2)))) (q (q (q (w 0x28c2f985b68147 0x66c0b0812901a6 0x1ed2051c167014e 0xc9c29980991596) (w 0x1b8c43186ed0de2 0x1b7c5da80b30f82 0x36c4bd8c730146 0x29c0cd81610252)) (q (w 0x2b5c37940a382ce 0x5640bb40a78132 0x1b7c2db85f301a6 0x66c1778aef102a) (w 0x5860b380990de6 0xd54359804b1a41 0x66c0ba80db01a6 0x584543497b82ce))) (q (q (w 0x4ac0bb81618716 0x17cc07980d30106 0x2bbc36f82cf0b6e 0x66c0f280a712f6) (w 0x4aa053c6f102ce 0x17cc04180f302c2 0xc5423c86df0b6e 0x3646cf81770542)) (q (w 0x59c0cd80a715aa 0x204c60e40a78de2 0xadc0928449157a 0x3240638aef0686) (w 0x16dc35986df0182 0x1bc40538abb0092 0x59c04c86f30336 0x26c019802d006a)))))))) (q (q (q (q (q (q (q (w 0xb3a053c0a3012a 0x16d458241618542 0x3cc45e847916c6 0x66408880f90326) (w 0x303c36f85b71576 0x1bcc0cd82ef15de 0xcc01681670132 0x64a2dac0a70146)) (q (w 0x2aec0cc8111184e 0x28c01681670336 0x2eea0c9c5b5014e 0x64c2db86df022e) (w 0x17ce05185b50336 0x11241eb8813094d 0x4ac57b8263015e 0x1b7c0538bc10ace))) (q (q (w 0x17cc23c81930b6e 0x66c2da816702ea 0x15ec4818afc92f7 0xeb41aa842b1062) (w 0x66c57b8263015e 0x24142304abb82ce 0x5d43248abb025a 0x248a096c19b02ce)) (q (w 0x56459683550f82 0xcc016897b025a 0x16dc36f85b5014e 0x17cc05180350326) (w 0x17c57b838a814f 0x59c0cd80a700c2 0x17cc0c985b70dbe 0x47c5da8342814f)))) (q (q (q (w 0x4b60b3819b01b2 0x17c04f8af70685 0x1b7c09680a702fe 0x28c2da81930b6e) (w 0x18fa053c1670336 0x302c053c0a71746 0x59e2c986e6825b 0x188a0c9c2c305d1)) (q (w 0x4b40c542c385de 0x120463e44618d2e 0x1f5425582e91c0a 0x22244318895035a) (w 0xc6c5c7822b07ae 0x161c2e88a551bfe 0x2e345b68cf68903 0x1dec5b687188b6b))) (q (q (w 0x6b42da82e90a76 0x338c45b889513ee 0xa7c444826704ca 0x23dc0e285890b0e) (w 0x6b42da82e88b6f 0x3044272855313ee 0x99c132860f0052 0x120447b829f0b6e)) (q (w 0x15fc2c481c511c6 0x35641ee8766838b 0xf7622889e1113e 0x150425c813705d1) (w 0x1ffa240c7430ee2 0x24a405b45f38462 0x1dc65e982e88ecf 0x1ffe38f81af0d21))))) (q (q (q (q (w 0x24d244fc0151685 0xc444a448f78642 0x13645c0492383ca 0xc8411881ad1ae2) (w 0x14844ff8015126a 0x29563f28b9092f7 0x30a255dcccd0e3d 0x89255ecda1036e)) (q (w 0xd5444482e9116e 0x2afe2e68587036e 0xba445b853f0c99 0x37c455f83551112) (w 0x14842e6858709b2 0xcac1328abd12f6 0x2afe29085d10912 0x2afc565c521053d))) (q (q (w 0x2b56132829e957f 0x2afc3654ad78a42 0x2b2a55fcad7035a 0x295255fcabf04ce) (w 0x2c142bd80c3120a 0x218c2c385cb083e 0xc6c16781ad15ea 0x25ec55f83110642)) (q (w 0x66c29081e103ca 0x16ec22d8b90920b 0x66c3d5885492f7 0x1ffc4bd886301f2) (w 0x6b466e8af507ea 0xc6c16783210a42 0x23ca167c1e103ca 0x1b2c2aa87eb141a)))) (q (q (q (w 0x161c133888911c2 0x173414f8159137a 0x2b5c29089350ba2 0xba214fc905059e) (w 0x6bc33e42cf8a7e 0x283450148558dea 0x2dc16089e091e7 0xba4482c11d171a)) (q (w 0x148419085cd0b02 0xc265e9830917a6 0xf5c44485710901 0x27e445b88f3016e) (w 0x17341988c13137a 0x120619085210ba2 0x304c45b88891685 0xcc41848481120a))) (q (q (w 0xc8447b85cd0b02 0x30f43e743098a42 0x14fc5b687168903 0x1206240888905d2) (w 0x240c387808b06c1 0x368432182ed1446 0x22e36d8481187a 0x1d0c4448ab10aa9)) (q (w 0x19545f7853f1446 0x12c42b8808b0ee6 0x338c60988950db6 0xc24311825504ce) (w 0xcc414f81e103ca 0x23dc2e685d108f2 0xc8456a85210642 0xc6c56b408b8a42)))))) (q (q (q (q (q (w 0x1bf463386988613 0x16721b0c0b70cfa 0x8d4389448189c2 0x1cd45ca86f4846b) (w 0x4f609e875e8ae3 0x24d45c783d717f1 0x16643a147cf853e 0x15042f248b79ab2)) (q (w 0x2134541823491ef 0x160447b88b71ae2 0x13842b887cf1236 0x248c17782310aae) (w 0x22c14f8521126a 0xb042cc45718612 0x1f3c09e86908f9f 0x240e3ea82e8827b))) (q (q (w 0xf5c3488d7d0955 0x1f3c66f84aa920b 0xc24045829f120a 0x156c1eb855709c2) (w 0xf7423a49058a42 0x138416a88b7042a 0x13446df42158aaa 0x99c14f82150b6e)) (q (w 0xe9c70684790612 0x23844de80b70aaa 0x12342b88a7b075a 0x8c42e885cd0856) (w 0x8560458521120a 0x138410a813d0469 0x12341d683090aaa 0x174404585cd0856)))) (q (q (q (w 0x4f629089050462 0x1c24118899b0f9d 0x8562908dff0ba2 0x8d638187d512b1) (w 0x138429d87cf0ef5 0xeb42da855505d2 0xc442e6842b091a 0x22c14f8521046a)) (q (w 0x8d609e82150612 0x107c5cb89190be5 0x8d4706848d0b0e 0x4f42b8808b042a) (w 0x1c645c68958842b 0x10ac2468e0d046b 0x1bd418885d10b9a 0xc240458521042a))) (q (q (w 0xa7c5fc408b827a 0x298c118855b07ae 0x22c2c085210b96 0x362c2278c328117) (w 0x1e9c4508bb91b2e 0xc7c01a819b12a2 0x291c24d8dec827b 0x37dc09e85151b4a)) (q (w 0x4f66c286cb13ee 0x17dc25980970ab9 0x31cc41980c102ea 0x17241d0800d0fb6) (w 0x2400285150a42 0x265c069848710c6 0x27dc65c8489006a 0x12bc4a8800c842b))))) (q (q (q (q (w 0x26746b8855504ce 0x27dc0cd8cb9042a 0x34c24386cb10c6 0x2ca09ec13d1b0a) (w 0x31ea10ac26700be 0x4f410a800d04da 0x36144fb8863006a 0x4f6243819b0d96)) (q (w 0xe34259808f0161 0x218c4d58a1309d6 0x1413786231826 0x32184c31d0012) (w 0xc461c582cb059a 0x19406981750182 0xc7414f83091a62 0x66c2438489027a))) (q (q (w 0xd422b413d8012 0xc26137886306aa 0xc9c33e89710af5 0x2c2c07a80c50d0a) (w 0xc421c6c009000a 0x10ac343838d01aa 0x2423c80670612 0xf76137881c871b)) (q (w 0xf740d5819f0719 0x337414f819b0c2a 0x132c2bd438d827a 0x2c2c07a8d8b08a2) (w 0x10ac18886a301c6 0x6ac18480d5083e 0xf74033838d0d5a 0x4f466e8615053e)))) (q (q (q (w 0x4f60cd80050012 0xc465c3802d0261 0xe3616582cd0015 0xd0c09883171b35) (w 0x10b41888617071a 0xd41bb4425884a 0x109443183550612 0xf74137813d0356)) (q (w 0x337414f819b0c2a 0x2c105813086ef 0x208c18b85a90aae 0x10961c683430b92) (w 0x2dda23ac19f0c55 0xb41848cc5003e 0x6ac212806708ea 0x9bc1ee829f06ee))) (q (q (w 0x4f40cd8cdd0c2a 0x2e1c4ac863280cf 0x9bc31183430faa 0xdde0d3800e8613) (w 0x2e1c003826b0685 0x1940ba80d906ee 0x4f40cd815d0612 0x19c193831d0912)) (q (w 0xe0440d4309853e 0x1eac318813102b2 0x2c06c838b020a 0xe34212835504d6) (w 0x4f40cd83090006 0xa7c0338489090e 0xd544d587708613 0x188c3ea8489090e))))))) (q (q (w 0xc74698832704de 0xc2618483dd80ce 0x36a404085031b49 0x2a444d480b100ae) (w 0x19c09e819b1356 0x6a43658d85006a 0x1f6c5c68968891b 0xba224dc1a91476)) (q (w 0x25445cb810f18d6 0x126c09882a50532 0x2d4c18f80d90952 0x8540d4848d04da) (w 0x19c3658d85006a 0x1b2c1aa88630336 0x19c24484870612 0x42b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(10,1007731),(20,127558852821160),(44,936862535705043083),(51,9335137990313868754977),(55,355801964828868625),(56,15704416366),(69,139104395567159),(70,9335020892325443477618),(72,126456723619904),(76,16978984993),(78,9335110968169503088797),(80,4239536162097382989363327478611974),(81,689130466707947553),(83,10268098593),(91,1753174),(92,534854176828936409132123234440),(93,8117414157133615882380),(101,837756395733647382),(103,12953460790),(110,139102785249468),(111,4462655047742924050855373231497355),(112,534854175943384603354314457224),(115,495445992628543513),(135,15704932475),(142,15705235579),(144,4462667441651053929332178511077516),(150,442401),(154,8855301948774091194429),(155,128654806835287),(156,837756402578743323),(157,105565599416384),(158,9335137990313868681249),(159,122407096840658888262115334),(162,122407096840672632358789126),(163,56631426072631),(168,8855279415932480438384),(169,8634008583782410600586),(171,544750443661998666759114227858),(172,121510464962674),(173,102265051635847),(176,105565801357480),(179,16912334902),(181,9298217486069733433458),(182,62871116281940435107168392),(185,1085473625149415595),(195,837748697675849750),(196,17594266632206),(197,17594266599438),(198,17044175241230),(200,4501514509125897617440),(201,15704375350),(206,127006882013353),(210,553978492321259537),(213,86871888822305),(214,105563586428961),(216,35737886203921),(217,105562780213273),(226,5132056293189610989033326660960311),(227,4219216619733198971018831429992583),(228,15704481856),(229,124801482539046),(230,12952453150),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(243,194620672491619),(245,14362820694),(249,11275657350),(250,15436406918),(252,927843788423544859),(265,1085495067438227601),(266,9335137990313867747359),(267,11289920815357093109778),(272,102266125508746),(273,5829734140473397100574),(274,126456723005504),(279,128656887890123),(282,15705047104),(283,544755278406032920444406988938),(286,321265604908337725892875620204651736178828),(287,117570471175457090184601610),(288,8855477611153751007367),(293,8892398123648451748008),(299,128653062004760),(304,623994323835069317036659433489),(313,4300346260868405273695998455152776),(315,131954281685136),(316,16913244361),(320,1134990674820202528),(322,102816485367922),(323,99517816004722),(324,102816350888050),(325,102266662445202),(326,102266662445171),(327,98968060182643),(328,102266595065971),(331,2515318406800537372743199611224130),(335,139104395567137),(339,4501415426636164587551),(349,1349350271549453782985492284628224285367124002),(353,1139543212647907389),(355,56628540211242),(356,43432857034778),(359,999527),(360,12886417560),(361,117657945956491),(363,4243251068951186563121),(368,851247403742085146),(372,999534),(376,9335137998015282348220),(378,1067469673812541582),(379,1139543212648169648),(380,4612231017210325721117),(381,968390482009923719),(383,16107815034),(385,71032952232056091825291378),(392,534848433988481306033139097735),(408,1139527816330846322),(409,8486470661086043594866),(410,1135020363647705166),(411,968387729405566991),(415,72544035516908058650198074),(416,584374196584054767858239045771),(422,14794739153262386675778),(429,1058460275534569670),(432,7896044219950267056183),(435,76473598062703732787036274),(441,1049465170840576134),(443,5387097863744825597983),(445,1139543212648267964),(452,66496823744058005826723980),(453,66800678634040638034854036),(454,869296444452053131),(462,8892389113699075989684),(463,121509860958346),(478,62127709175878),(479,119304595562528),(480,495439944778039310),(481,495439394686681102),(492,16913350779),(494,76473450416670454429450273),(495,66526292623382),(499,7084261376616865423448),(508,1080992017700995275),(510,131955422773392),(511,932325396946477086),(515,194621209395299),(516,118211795902578),(518,117112149532786),(519,118211661160562),(520,117661972979827),(522,116562393710707),(523,117661905338483),(524,292764215704600601),(530,42041723974640279062118177984887275659),(531,138554908549300),(532,9335137989766931775669),(535,1135009371282956318),(536,47834259185689),(538,1062978719843827884),(539,48384350765078),(540,48384350666774),(541,47834259308566),(542,977399330801049742),(547,7933045819780329840787),(554,544983388365709337),(555,62871263855890825760309384),(556,8188182593),(560,86865042653198),(561,8855473081709291765825),(563,37783396492986988374745143),(564,128658296496167),(568,4501419935184466886730),(569,53801811172330366824841242),(570,5756041752418271371295),(571,7859263322892843270280),(576,128101225529400),(577,562999986166915101),(583,876603),(584,1098993768202395762),(585,517963990832963654),(586,65289410557456870878118033),(587,17594266632214),(588,62871780089971773629202519),(590,409860003831472142),(591,463918595677175839),(592,47834057662489),(593,43432857034774),(594,8188207207),(595,6174736464),(596,105563720450081),(597,6174670880),(598,5906235424),(602,999537),(603,30238650343438),(604,129208120270962),(605,15705358563),(606,15436898419),(607,15705333875),(608,1040455773166665935),(609,138553901146151),(610,66525755678752),(613,517963990832963606),(619,8707921675709886857330),(620,999503),(636,1062978719843885228),(637,7084234319280275202071),(638,4501501008774590709819),(655,6040526935),(657,1085481873164337325),(658,8389533803),(660,596734554919356978718689050764),(661,9298244509318241558704),(667,1053968767246000158),(670,1135035762783256687),(673,8670834489342546149407),(674,698125018559299658),(675,508967238281003056),(676,508967238280806448),(677,508967238012370992),(680,14564352151),(688,121510330515570),(689,72846451578895381797847193),(691,121510196109427),(693,4888642616121620456355202832990353),(694,4243192539750297198647),(695,134705409843314),(697,8855491065317717106720),(698,124808731189362),(699,72844901921771755282825249),(700,134155586650226),(701,134154512908402),(702,117658348617751),(703,124258908258418),(706,14905523218638552064018),(707,139104664330354),(708,139104664068210),(709,134704470073458),(711,138554908508275),(712,1103511663695790195),(713,138545847820342),(715,66528238960728),(716,66528238960696),(717,9298240005716868825102),(718,66527433523256),(720,1024107),(723,481935193277063182),(724,132505983983792),(732,37783470306985980824322080),(733,105563317084184),(734,563017031416119356),(735,563017031415988284),(736,1067421839351578684),(737,1085497266461483153),(745,7084207329024163233825),(746,508963937866866736),(747,1044962121573064870),(749,968387729405567091),(750,7969961830324536705174),(751,914299450007707730),(752,50583440990240),(753,15436406927),(754,942190),(755,43432789884950),(756,544997684231733304),(757,544756790485752738703819907216),(758,67078330368065),(759,1139539913509404845),(760,16912441398),(762,14351864145614343323654),(764,83568923762711),(765,9335110971468507898056),(766,14315123789751604543522),(767,16108011642),(770,3318037),(771,3187043),(772,995414828620832910),(773,12885901419),(774,7084265876919165763648),(775,9335137998015014084814),(776,3186995),(777,14315123812294747291714),(778,86871888756769),(779,711649014735487006),(780,1135006073687965820),(781,14647165200672710262850),(782,68727597850734),(783,1035908187906162790),(784,7718420571),(785,1139543212648005808),(787,837768498751307947),(788,1080944184179867760),(791,98967590600824),(792,1085485721589457035),(793,1053922586415644778),(794,391843406298734618),(796,927843788423381007),(797,7718420539),(798,1035914785915191329),(804,121510397894811),(809,85214298890257),(812,83567246057496),(814,684627416971264024),(819,534853270134576201759936684176),(824,1040450275608494287),(828,414381198463688735),(839,56826413324833400894414988),(841,1135009371148738588),(842,1062974317032202355),(853,8633882438453697110054),(856,1017931725836279922),(857,80273610948662),(859,837749804301860922),(861,864771402066083904),(863,927821796849270862),(864,65289927034748691030958106),(865,7933054828629254725777),(866,39216931939441972540383522010923368584),(867,80273610948698),(869,105563720646689),(870,68725584363552),(872,396364600662482975),(873,4243165518152532975642),(875,927828393046425678),(877,1062978720179241074),(882,8855279414832968810608),(887,1058472919313989746),(893,117660227149882),(899,7564079388915934544008),(904,105560834687040),(910,4612203968122623287322),(919,66526628208672),(922,105565598990393),(928,648567826512338966),(931,8892371099301170503857),(932,1080966172666748955),(933,544997684567400496),(936,86871083253793),(937,1040445326866129038),(938,4462657536922256616090412386558096),(942,128655813328926),(947,963800558974787598),(952,15705358458),(956,69519876230419211627192342),(959,1135020364050161742),(962,8389550190),(963,15436726394),(965,131954281414705),(966,131956832059514),(967,842271545871089778),(968,837756402512576655),(969,16108011631),(970,66498004475292510776819745),(971,35737886261265),(972,463924643528040503),(973,126454038577241),(974,409860003831472150),(975,131951596798041),(976,770202407363797126),(977,1058459725644046478),(978,134704335569011),(980,1058473471284658290),(981,119311441690777),(982,131957100494970),(983,1035930175721955355),(984,247715573772001294),(985,1080950781651853342),(986,8188272750),(987,544971292731129894),(988,8855495628300033245298),(989,972895730972352647),(990,131957033337013),(991,977397681265098894),(992,116562259992721),(993,105563719933982),(994,954876934080757899),(995,78621994049584),(996,138551350902848),(997,553978492052824081),(998,131951865233501),(1000,954876934013632657),(1001,968386083359498375),(1002,15704998011),(1003,131957100691567),(1004,544983387358937113),(1005,1139543211440201929),(1006,131954281152569),(1007,562985691509030944),(1008,6174736416),(1009,128657693171867),(1010,14362542169),(1011,118211527385238),(1012,5903674262249538699403),(1013,128107534688406),(1014,355814609279770649),(1015,118211795427475),(1016,102266997989522),(1017,9335137998015013961908),(1018,134704738500723),(1019,1139543212648366288),(1020,1040449725315334286),(1021,1135031365140103282),(1022,851266649557827642),(1023,105563586232353),(1024,50033282474013),(1025,16912957563),(1026,8855473088858197327928),(1027,1134987379708313724),(1028,1040449725382910154),(1029,1062978718434410635),(1030,8486470663288824971407),(1031,129206173704365),(1032,1080983221607956624),(1033,14362026038),(1034,563016481593065532),(1035,968388282987126926),(1036,9298217486069867888754),(1037,972895731240714355),(1038,1139543210634641553),(1039,1139534964968824946),(1040,544999332425162777),(1041,121508719665298),(1042,7674777888648294695046),(1043,1080992564033478686),(1044,1035941174596984862),(1045,1053955573106466846),(1046,113262583472192),(1047,121508115734677),(1048,124259646742642),(1050,132505111175335),(1051,1085497268004847784),(1052,1058470170803470504),(1053,124259109585010),(1054,596747853951963501626255376520),(1055,16108044399),(1056,1135031362992357490),(1057,66528238559257),(1058,129206173802669),(1059,1135039063399211180),(1060,131955691233424),(1061,1040445877024596103),(1062,517946946456313882),(1063,6494024117452704669832),(1064,12886417581),(1065,864792845160382608),(1066,864793393505976353),(1067,15435776039),(1068,111608819572762),(1069,71032915262005098922950770),(1070,65289669010057027776749704),(1071,113812741693455),(1072,517946396431925270),(1073,132505379938449),(1074,8892267489015641309240),(1075,1134993975368638494),(1076,252231818252902425),(1077,455612715245090992391564951686),(1078,1053947873034969143),(1079,563012083009683516),(1080,114363102060679),(1081,1080977168320364576),(1082,544999332492271641),(1083,544997684231667760),(1084,98410049232918),(1085,8523413684425008275478),(1086,66498004470788910746787873),(1087,83567246254135),(1088,8560329705963659870230),(1089,127008760782983),(1090,1062978720179503218),(1091,8486213872887309516814),(1092,132505379938511),(1093,1040450275608436851),(1094,129207784136843),(1095,8892393606303452627088),(1096,129207784038539),(1097,1053947873034895392),(1098,1139543212648317098),(1099,76473265800571894081798194),(1100,292766415130460189),(1101,7382720571),(1102,1139544862318485724),(1103,15705161843),(1104,64986551913254707258335368),(1105,128656686448762),(1106,4501523521823851372599),(1107,1099002568255373426),(1108,1139540462862540915),(1109,252231819058208793),(1110,544965794837291033),(1111,517946396499173398),(1112,83016886444070),(1113,139104060407989),(1114,1035947225669755014),(1116,1135035764394541242),(1117,71032730763035317487394954),(1118,8117283551094550700171),(1119,129207784546474),(1120,131955220938833),(1121,124259378307186),(1122,544971293066715168),(1123,131951059542065),(1124,12886147129),(1125,6862837345654279495702),(1126,68727060938811),(1127,563012083009585200),(1128,1040449725315760270),(1129,114363102093451),(1130,968390482010407111),(1131,113813212414094),(1132,1058472920589443186),(1133,118211594494102),(1134,50583642505248),(1135,1058472920589344882),(1136,1085497268005109960),(1137,98968060395688),(1138,134704738697353),(1139,118207097659507),(1140,7121294485151041167390),(1141,121510196502728),(1142,1135031363327901810),(1143,50029859676182),(1144,1040445877024710791),(1145,1085497268072366281),(1146,138554908508349),(1147,942159),(1148,58337054090517623562469515),(1149,508967233582784529),(1150,8855473063568490938490),(1151,56628540227606),(1152,113260302041103),(1153,15704997998),(1155,7637843847213575487627),(1156,9297807598024261525520),(1157,79168461332495),(1158,131953878589552),(1159,963869287847886962),(1160,396364601467789343),(1161,8389509211),(1162,515043206896254627164032450700),(1163,127007620407462),(1164,1099007517198532722),(1166,1139543212648169641),(1167,1049405239469809719),(1168,1085497268139204777),(1170,71032952232058840738758770),(1171,7600923336362504224790),(1172,391843406298734606),(1173,118210990121095),(1174,837755294745616406),(1175,7084234333577147842585),(1176,1040449725517127830),(1177,5839020054),(1178,1139543209493766259),(1179,1017931727581429874),(1180,900821639964467334),(1181,1139539913509298381),(1182,936862535235395729),(1183,47833453879321),(1184,409845160357371926),(1185,64382089016960390979043464),(1186,132505983885488),(1187,1139534962686836850),(1188,1139540460714754163),(1189,50029859676174),(1190,495422349840211985),(1191,14563532854),(1192,139104060121269),(1193,55616491349509745386070151),(1194,623993417178057513059625566343),(1195,544997684231815238),(1196,999531),(1197,4239479217460481894408915371786376),(1198,139102986346675),(1199,128102769434758),(1200,626464157735231702525732356240),(1201,8892199937224012447774),(1202,118761685926023),(1203,114363102478471),(1205,1017928976990093426),(1206,8486475169637500305608),(1207,8486479672687237652682),(1208,4243165518152532975647),(1209,1139534963089514610),(1210,63229301317711),(1211,414381199000559647),(1212,563017029738184778),(1214,8707921675709417136242),(1215,1017931175476478066),(1216,1058472916629209118),(1217,68725584314442),(1218,1058472919582457970),(1219,534855084408654759800486330503),(1220,8671005660219488985293),(1221,76473450475237594376077519),(1222,544999334170386520),(1223,85214298890254),(1224,8892389115898166354120),(1225,927828392308236318),(1226,4464503914743112024095),(1227,64987289796530653948436616),(1228,1062978719843991756),(1230,1085497268072161425),(1231,1040450275608510671),(1232,292764215570325529),(1233,35736208457745),(1234,65287897906425678936473735),(1235,549489738181656602),(1237,1085494517279621265),(1238,70729761370772379223457818),(1239,282270278373146871828672757766),(1240,50033685176349),(1241,3357699264821437128733),(1242,1080950779638833182),(1243,517964540790104138),(1244,8634116676221453066444),(1245,131956629979247),(1246,1085494518622118002),(1247,927843779967442966),(1248,7084261355172361666590),(1249,5829734140473732726814),(1250,8188207183),(1251,626470506182420868841535438992),(1252,851246854389039136),(1253,1080977170870697999),(1254,14361845782),(1255,4612235521359776063548),(1256,64987511238522682488291475),(1257,138549069307934),(1258,9298240006267967611082),(1259,896308694488260742),(1260,1103448986633388114),(1261,626470506330026353220102545490),(1262,309521584070639497802768932919),(1263,537329149327595157081480634511),(1264,66528238821432),(1265,8707921669663579807883),(1266,1053947878404218944),(1267,1139543212648267957),(1268,4501523517975896342554),(1269,62126769504288),(1270,118211594018951),(1271,1058472920589369458),(1272,7121285482350571135129),(1273,1139539911294427251),(1274,972895731106177177),(1275,139103053611165),(1276,76473450484245341574242449),(1277,1022384193340588082),(1278,138550948356211),(1279,1139543209829310579),(1280,1139528917520367730),(1282,626470506182407361891413753970),(1283,1040450275608436886),(1284,1053944577856069660),(1285,9335137998015013798003),(1287,132506990485680),(1288,968386083359547545),(1290,8892389069714046894194),(1291,837756400364838942),(1292,1044962121573015718),(1293,76473561160185292946473074),(1294,7121294487350735511691),(1295,968389381894381703),(1296,869298093518168209),(1298,109407313256470),(1299,1053947876525170721),(1300,8707921659766699933834),(1301,1139531664151781490),(1302,127008761258150),(1303,62128313196576),(1304,128655746359329),(1305,15704481825),(1306,8855364939789139116064),(1307,1040450275608019079),(1308,9335137998014275797193),(1309,1139543212648243401),(1310,83567246180384),(1311,1080990367291924544),(1312,72846488431799445993488416),(1313,8338901217047823728754),(1314,8486430102296956952658),(1316,1085496717980852429),(1317,102266125508763),(1318,14832836817),(1319,67078330392679),(1320,1085473625149415478),(1321,15705055355),(1323,9298023808194401697969),(1324,864788446711185552),(1325,116004383023126),(1326,409871000759697439),(1327,972895727683526770),(1328,53199119357155448965939336),(1330,1044962122311327951),(1331,508942495712018457),(1332,8670938105125499658439),(1333,1058470170803519626),(1334,1058459725174284427),(1335,1139544861915488429),(1336,43985767284767),(1337,109407245885465),(1338,1134993977985957921),(1339,11275657359),(1340,64383048328715367900954771),(1342,1139544860908855453),(1343,121510599155912),(1344,1058460275534192779),(1346,1139543212648243404),(1347,14564376781),(1348,3357699267022003896351),(1349,5903674262249538740366),(1350,103916332540050),(1351,1085497268072095913),(1353,13825335350),(1354,119311172780147),(1355,8523368657784717525126),(1356,1058473471284396146),(1357,1080990919330308294),(1358,130306356682952),(1359,4482848325663525781442146834940040),(1360,972895731106570441),(1361,114912791191690),(1362,138554908549235),(1363,102262836715574),(1364,1080988718964031599),(1365,1085495068377948360),(1366,1022377595532795942),(1367,544759208448090440205664985228),(1369,116009685147786),(1370,851283140152090678),(1371,1085496716772851885),(1372,562999987106488352),(1373,105562780925985),(1374,864793392701202465),(1376,17594266632209),(1377,515045623493308057539496787994),(1378,15704481907),(1379,70729872118832601561677962),(1380,968387729405624455),(1382,864776894657339417),(1383,14315123796898967068706),(1384,1080990919329906854),(1385,14905419607257672720418),(1387,1139543209829433517),(1388,1085496716772876464),(1389,16107036726),(1390,4868360201379997339243058320433216),(1391,549489187821428762),(1392,1053956125546889354),(1393,1085481323139948679),(1394,9298240006262598221958),(1395,43435675926559),(1396,8671010164368401842290),(1397,1058472916428152946),(1398,1085495617529675945),(1400,139102986313901),(1403,869296444452053046),(1404,409845160357371918),(1405,1040448076048335047),(1407,968388282986668167),(1408,56628540162062),(1409,132506587996365),(1410,8154406740417701888114),(1411,941365585442832528),(1412,571996610391591617800491286642),(1413,98416425255046),(1414,8338896712343852466290),(1415,1135020361701244960),(1416,563016481592762393),(1417,91812912316438),(1418,968361341193633882),(1419,127008761233542),(1420,1040455773166575750),(1421,76171182131344440615600298),(1422,1040450824424702118),(1423,968361341193633816),(1424,1040455773166624934),(1425,72845344589573134576918664),(1426,896276805899272230),(1427,1040449725651321031),(1428,1040455773166624902),(1429,1139539913106628796),(1430,968391028141899890),(1431,1139544860371943580),(1432,14026506272),(1433,537328847096122237376208683148),(1434,8855432564711244300430),(1435,1080977173152145472),(1436,1135012665119735840),(1437,562985691509096480),(1438,62871706577752443885592712),(1439,534852967607865303783185719431),(1440,1085496717980573866),(1441,15705161850),(1442,138549069201438),(1443,927847086958313487),(1444,508956791510655001),(1445,837768498281513018),(1446,68727597809755),(1447,62125628506126),(1448,810742502202261534),(1449,864790096045736000),(1450,544985588529627165),(1451,1080949679992610849),(1452,544750443661998666759114162314),(1453,131957100691578),(1454,10201079841),(1455,8486466149785069477952),(1456,1053929184693141537),(1457,121510397894802),(1458,65289410570967669760229511),(1459,1139539913509134509),(1460,16912711773),(1461,1080966170586767418),(1463,1049465171444301974),(1464,1139543212648366256),(1465,16108044410),(1466,12483256440),(1467,435806883542358030672054009992),(1469,7969961829221736317074),(1470,1067421839351775292),(1471,1085496716369961130),(1472,927847086824210465),(1473,1085494518957547689),(1474,8892141388778314014750),(1475,869296444452053127),(1477,35737886392352),(1483,1139544862318485692),(1484,292764215570333721),(1485,14564303000),(1486,131957033476264),(1487,544992735355478071),(1488,138549069062174),(1490,1080990919330169005),(1491,66526292623430),(1492,131955220422710),(1493,941365025686413327),(1494,62129386946625),(1495,124806650757288),(1496,98967590600871),(1499,463918595878543382),(1500,65288783476248604570755208),(1502,995413729243398294),(1503,1080950781651591198),(1504,14563565622),(1505,8486430102296889712670),(1506,1040418382992457758),(1507,1040418383730794526),(1508,1053941280395296874),(1509,98967590625448),(1510,927840490828922958),(1511,126457662259239),(1513,15705358447),(1514,1135009370343432208),(1515,128655343706179),(1516,65287861012938631364616327),(1517,864793393238073377),(1518,109407246106646),(1519,1085497817761079469),(1520,544755279439118145865691332752),(1521,1085496716705767622),(1522,9335137998013873062076),(1523,17594266599441),(1524,810742502202146832),(1525,1035926881885814886),(1526,544992185599582233),(1527,15436021799),(1528,1139535512979595432),(1529,837768498281513083),(1530,50031738740753),(1531,391843957598109727),(1533,131956831289383),(1534,128653464657950),(1535,9298240006266356580493),(1536,968367938397724810),(1537,43433930833951),(1538,8154433776310862594246),(1539,623985859804967667872587481233),(1540,16912416861),(1542,12483149878),(1544,15705161839),(1547,508963386433077262),(1549,138544371122208),(1550,66528238829624),(1551,644064778452729887),(1552,8523368657784717566090),(1554,12885901415),(1556,102264246067216),(1557,1139539912234213546),(1558,1085496716705767594),(1560,4612230989720387510304),(1562,1085494517682217105),(1563,9335137998015349260457),(1564,78617161973782),(1565,56826044448500371395133588),(1566,544971292731113504),(1567,35738154827808),(1568,9335110968169972957372),(1569,97313691721742),(1570,517946946456272922),(1572,7121289988699447361689),(1573,9297699507231668002848),(1574,66496823744058005491163275),(1577,391856601981779999),(1578,1080992565912526906),(1579,131957100494959),(1580,65288156192370657376477319),(1581,864738962714394646),(1582,15436726383),(1583,8892371093803142553798),(1584,1085496717980688557),(1585,936862535235281035),(1587,409875398537764893),(1588,56628540211214),(1590,1139541008456736798),(1591,544997681681326112),(1592,8854941606369753817102),(1593,7969808679346279465096),(1594,16107815023),(1600,138548129538064),(1601,113262583562304),(1602,995410430440046736),(1603,1080949679992332315),(1605,711631420401696798),(1607,391848905400377370),(1608,117653784223767),(1609,35737886392351),(1610,499935296524386319),(1611,66497856833787026402918545),(1612,563016479982411808),(1613,864774697379110967),(1614,102258205515803),(1616,102265185853575),(1618,72845418363038630533013646),(1619,1135039059975954544),(1620,1085497817760637039),(1621,128655746252864),(1622,76472675437228434505547921),(1623,74054565611136138632970388),(1624,55617266144289887205113992),(1626,1085494517749383337),(1627,544971292731113503),(1629,65288783413198209518993543),(1631,8855473049822850195506),(1632,1085481322938507406),(1635,131957099815024),(1636,138554572234864),(1637,8523368657784785199302),(1639,113254932684857),(1640,810742502202245148),(1641,1080962878159519856),(1642,128655411290235),(1643,70728027219221609805037674),(1644,138554169442397),(1646,105563720744993),(1648,864793391291850816),(1649,98967926169768),(1651,837755296490463263),(1654,68727597850703),(1655,64986847070165981857316896),(1656,544992185599778838),(1657,1139535513248047272),(1658,1053944577990287390),(1659,15704481912),(1660,5903674260600472608903),(1661,8389451867),(1662,1080990919329906822),(1663,98967590600794),(1664,138554170097787),(1665,66800715464475091397607563),(1666,128655343706166),(1668,102265185591326),(1669,9297996781647895527547),(1671,1080950779504238625),(1672,138548129783824),(1673,138553901146214),(1674,409860003764289553),(1675,121509928083591),(1676,8670987641972487307402),(1679,102264782938136),(1681,12483256374),(1682,9335137998015349399721),(1683,102262634700827),(1684,102264782659642),(1685,138548666654744),(1686,869293696008462448),(1687,7932964730244871307328),(1688,86871620321313),(1690,869295894763380881),(1691,1062978719844016334),(1692,869298643206905946),(1693,9335137998015013953709),(1694,9335137998015013798060),(1695,72846414748457629229113520),(1696,72846414748457629161889937),(1698,869298643206905995),(1699,1062978718636040331),(1701,7121285486749087408273),(1702,1040450275608486038),(1703,1058470170803527819),(1704,113262180917326),(1705,8523373161384681005198),(1707,70125667485965818562920584),(1708,113262583201849),(1709,119310837670039),(1710,1080994214576455824),(1711,58337459990950886725853323),(1712,7121285486749087408281),(1713,1080981568514555993),(1715,43433930866702),(1717,544998782938046486),(1718,1135024762164027481),(1719,1053921484755689487),(1720,1085497266461343889),(1721,1080990919330046118),(1722,126456320450662),(1724,963869287847886937),(1725,131955757547609),(1727,16108036233),(1729,544997681681137689),(1730,105563720712225),(1731,864793393237540897),(1732,8855473063568490938479),(1733,14362001441),(1734,85770161840156),(1735,4464621029226292191287),(1736,1058460275534078091),(1737,105563317993505),(1738,837749804301860987),(1739,55616380669045303061651592),(1740,626446022704158281875865084041),(1742,1085481319784390791),(1743,56825306493165181198278796),(1744,105565599522880),(1745,86871888109601),(1746,927847086958428193),(1747,1035933478015516705),(1748,7084261373319203307553),(1749,864793393640726561),(1750,62871558931738411075223692),(1751,8634112134683976319087),(1756,9335137998015013822650),(1757,8523364149783822516369),(1759,1085484072322023622),(1760,1040455773166624936),(1761,8523364152535823220878),(1763,1085496716705276043),(1764,5756041752418271633441),(1765,121501940981792),(1766,8707921659766498533514),(1767,65289853522512868277403784),(1768,8892389103253648261258),(1769,8486475169637500330190),(1770,7637672709877644050571),(1771,8855121781696299016225),(1772,716158662482206859),(1773,70730536206127803474788490),(1774,8855477611149120323718),(1777,869298643206906003),(1778,131952066560058),(1779,70728027169676516144496746),(1780,118761685377159),(1783,105559156334623),(1784,927847086018904097),(1785,105562780680225),(1786,1053921484755968033),(1787,105563720204321),(1788,1053947876525031457),(1789,1053947876122378273),(1791,1139543211641364653),(1792,69823804902845401920643094),(1793,105561505775680),(1795,78617229123610),(1808,105563585986593),(1809,12885901422),(1815,8523413693781327315078),(1820,534846318626551399663375892616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ec3538bfd0c15 0x19c243848906aa 0x26940474309842a 0x2c40b8805707fe) (w 0x31b417443ff8166 0xa644a88b97021e 0x2e1418f8bb9054a 0x218c01a830907fe)) (q (w 0x4f40cd86cb1b0a 0x121c244821506aa 0x2094602430980ce 0x199c0188381020a) (w 0x3641658bb90716 0xc61aa826f12c6 0x10941a18b870c2d 0x1f6c41587b487ff))) (q (q (w 0x34241ff80311476 0xf7414f86ad064e 0x8541aa8309063a 0x1224243813d0336) (w 0x2ff4174403180ce 0x4f668482e880cf 0x12d210ac9b5064e 0x1aa410a8309802a)) (q (w 0xc71742158062 0xdf61be8b1c87bb 0x68c1ffc4b50cdd 0x10960c080150062) (w 0x123632d83290b75 0x132a24dc3290061 0x3a429a875b1ac6 0x126c1748d8b0132)))) (q (q (q (w 0x266212848d002a 0x22bc64d81090995 0x361c0968d8b09f6 0x42604c8425091a) (w 0x42404c832b1b09 0x42600a8c828133 0x36142dd81b30d86 0x26604c8489090e)) (q (w 0x6ce21283290429 0x6cc2dd81b50131 0x16ec0da8acc8133 0x2660d98099084b) (w 0x12d20d9c19f0d0d 0x19f4346848d8b56 0x1a2224dc327033e 0x12b2257c717035e))) (q (q (w 0x107420844b387ae 0x140e14d828c89f7 0x1cdc3a28c990e85 0x1d8430e875e8a43) (w 0x19ca074c0e90996 0x15c6332867519da 0x15043a183351041 0x2b7c34140e981d2)) (q (w 0x16de6e486ba8b6b 0xba2017c02f024d 0x13842cc452f8a5e 0x17ce68582e88b93) (w 0x36a22fbc1431099 0x1ab230ec6cb00fa 0x36fa315c6a107be 0xf3a318c6310f8a))))) (q (q (q (q (w 0x187a342c07d0f82 0x1a1e29f8bd30736 0x5da3d3c7e5086d 0x35ba3dac04700a2) (w 0x6fc62647c58a76 0x1f3e68082e8837f 0x1e22130c2610cad 0x8dc30a48219ada)) (q (w 0xd4c20f82369057 0x98613086f2846f 0x21c22a4c5110a91 0xd4c1a881050802) (w 0x20aa200c0c50826 0xd4c0ae81870336 0x20ae5b184130846 0x1d5c3b98c990ee9))) (q (q (w 0x12ae64084aa9067 0x1b2a419c2cf1065 0x20ac41988b7864e 0x227400180b701c6) (w 0x2d8c20984210802 0x9c20b80250dde 0x62a415c0c5020a 0x200c688806d116e)) (q (w 0x1084071889d1056 0x3145b184010826 0x9c00181529057 0x2cc44384153803e) (w 0x1a8c67d86ae916f 0x1bbc44e882b0d4a 0x9c012840102a6 0xd4c20b8b63020a)))) (q (q (q (w 0x54e06284130842 0x282200c0e30c55 0x7bc1288c9300e6 0x10dc6bd881304be) (w 0x2dc62d85d9016e 0x1cc1ef877280e7 0x4405b80e3064e 0x4437d84368023)) (q (w 0x2dc20180e30b62 0x9437781531b3a 0x31420b8105004e 0x9437784010bfe) (w 0xc20983530742 0x21c400f802707aa 0x100c08281531b3a 0x1d7a008c0c5082e))) (q (q (w 0x2dc071801107be 0x225427740118806 0x244c01a838f100e 0x76c0eb83550d0e) (w 0xd6c08086c703a6 0xbec3388c63079a 0x110c21f80c50f82 0x355a039c0110812)) (q (w 0x143c45f84ef078e 0x74c0ed81d7142a 0x54e40182e88143 0x1434422851d05da) (w 0x1d6c42b88fa878f 0x100635183df8c96 0x29c0d38c690c99 0x1aa2053c0690316)))))) (q (q (q (q (q (w 0x29c34b86a5182e 0xe3410640a780d2 0x2c05382550f16 0xebc1aa8385078e) (w 0x14342ba89bb03ea 0x18c4024804b079a 0x1024050839b1122 0xf1e25c8b168143)) (q (w 0xe6c1c38a9d0a19 0x28404488250f42 0x1cc20480c501c6 0x10fc22180fb078e) (w 0x357c59740a18022 0x29a1c3ccf3071a 0x357442383870f16 0x12c1e6850d0ade))) (q (q (w 0x77c1cd88910c62 0x38c05081e303ca 0xf1c0398409018a 0x286008844301f6) (w 0x226c35b865305d9 0x2b9428485790b8a 0x1b1c00783771b12 0x185c0e981d71616)) (q (w 0xf541e9839b1112 0x31407d83c70142 0x1cc00884090886 0xcfc44d84008143) (w 0x8345b38006814f 0xc9c4b9827705a2 0x22da19fc793014e 0x1004130838788fe)))) (q (q (q (w 0x9863c98d31168a 0xb441068bf10b99 0x15bc27f832704ee 0x1e4c130833f014e) (w 0x94377801900e6 0xd541c2888907aa 0x1024221801f11ae 0x31405081010f76)) (q (w 0x22da039c011087e 0x2f9c32b40a19742 0x22740508741070e 0x40469887bb1092) (w 0x107c06287a501c6 0x10fc22180731036 0xf5c25540a18022 0x5da053c82517ce))) (q (q (w 0x2cc41e642618382 0x29c5d086170736 0x1240208260814f 0x185a13bc39b07aa) (w 0x185413b82d186ee 0x212441242778d96 0x3ec13b80a7113a 0x3143d280e30142)) (q (w 0x1cc40d841f0846 0x286008843f0886 0x29e00a889d11f9 0x201c23f85df0a1d) (w 0x75c54b86c7014e 0x1e9420180fb1802 0x1cc40d841f018a 0x29e008843f0886))))) (q (q (q (q (w 0x541c384b50f05 0x9dc25a875a84ef 0x2bfc1f98073002a 0x31405381010142) (w 0x13fc2e542778022 0xf54298879b1642 0x7c256879f05d2 0xf5c1f98277002a)) (q (w 0x1e94053810115fe 0x1cc40d841f018a 0x284008843f0886 0xc745bb42779566) (w 0x7c53785cf0676 0x66c0808d850032 0x11d453e8da88033 0x6600c80fb0c2e))) (q (q (w 0xcee34c81a30cc1 0x1aa419fc5351225 0x19a21c2c5f70d5e 0x55a1c3c6a30346) (w 0x66c16a838505de 0x5e21c2c3870356 0xe1419d83070a8a 0x108c00a81ab070e)) (q (w 0xf541c88d850336 0x40457f83f3003e 0x107c0508019014e 0x9dc09680c50f4a) (w 0x1cc21f84431036 0x28453684030022 0xba200cc0110886 0x14dc17440739b5e)))) (q (q (q (w 0x28600c8011023a 0x2acc61089171b85 0x29e221843f1996 0x1024444882705d1) (w 0x10fc6658019023a 0x9de00880a10886 0x12fc59080251651 0x6400880a104ee)) (q (w 0x9459481f48143 0x9de0088019097e 0x9dc590811d0ee1 0x9de00c84bf0022) (w 0x18c400c811d16e5 0x9dc00884430812 0xf1e08e82e8870b 0xe5c0238dad06a9))) (q (q (w 0x11e3e0807d0d0a 0x10061bb80fb1a61 0x11d60c5806915c1 0x11d2277c88910e1) (w 0x110c06280e30802 0x441c280a10032 0x4413b840905f6 0x6408e80c500e6)) (q (w 0x9dc2048385014e 0x6c400740118022 0x4407f8b288033 0x38c3d380b680e7) (w 0x1a1c17440a18806 0x3fc06284bf00e6 0x1972039c0110142 0x2224318893d0032))))))) (q (q (q (q (q (q (w 0x3fc22180730812 0x6600880c50142 0x64039c879021d 0x1e5c31f401981c6) (w 0x1acc04283d307e6 0x4406280ff0886 0x114c2598870814f 0x197c05380b70206)) (q (w 0x6646480c50032 0x110c1e983d719dd 0x4406283bb0c1a 0x10c405b40a78032) (w 0x6433186df014e 0x227414040198806 0x104c438842107ae 0x31405b810316c6))) (q (q (w 0x244c40340a78032 0x75c30f88950a7e 0x3fc58a8a9703a6 0x641cd8551014e) (w 0x1aca00cc011018a 0x18a46978b1f14ce 0x29e00880ff018a 0xba2081c11d16b5)) (q (w 0x2ca425f81b19376 0x47400880ff0206 0x6600c80a70736 0x282053c3530825) (w 0x6600883290032 0x7740ed81df121d 0x3dc062839b082e 0x286008801901f2)))) (q (q (q (w 0x1d643458b550ef5 0x1ed43ea8e230a76 0x108c194832b031e 0x2d8c05b84130742) (w 0x4400c80f9014e 0xba200cc0a1018a 0x10ec05b40a19b2a 0x100c07183570886)) (q (w 0x34044ae828a814f 0x65c1ea4103821e 0x660088019014e 0x31429f832b0141) (w 0x105c4bf418f8022 0x63c30f8b2903ae 0x63e06281d71616 0x137c20b84b90741))) (q (q (w 0xf5407f8ab3018a 0x63c043802711ae 0xfcc2ff41978022 0xca41958d9317b6) (w 0x63c07b8871032e 0x1ed20c7c0190022 0xfc436188eb0846 0x235c1948d93084a)) (q (w 0xb4c22183d507a6 0x63c04280190336 0xfcc5b941978022 0xca419581ad0206) (w 0x66c1ea839b0f6a 0x2d8c21180a7010a 0x3e40c780c50826 0x6600c8011032e))))) (q (q (q (q (w 0x21400c80a707a5 0x1efa008c011031e 0x2a8200cc44108ba 0x4422240a78022) (w 0x12f44488770831f 0x2c140ba4197802a 0x30b41aa80db04c2 0x1040cb8a430976)) (q (w 0x267c0e0804b0092 0x34543264041864e 0x65e35287570e02 0xc9c0468803059e) (w 0x179429f819684ef 0xf4444483f304ee 0x1064cf83270082 0x267c13bc7930bc9))) (q (q (w 0xa0600181050022 0x3642ca8e390af5 0x5ec0ba842d0222 0xe1618e815285a7) (w 0xe12022c04517fd 0xa2c2b04385864e 0x211c06d81e502fe 0x234c027850d05ea)) (q (w 0x11416980450092 0x444cf8a430976 0x27dc0468c40808b 0x290c25d8385008a) (w 0x1043c98281064e 0x29c4cf81c101c6 0xc08281010022 0xc9c2f28a428083)))) (q (q (q (w 0x1041cd84bb0d0e 0xc0828011133e 0x1e4c2f28b048083 0x9844ad83071012) (w 0x1741cb81c102ea 0x1140248018808b 0x4643d5845d0c62 0x10422081150236)) (q (w 0xc08081050022 0x2a3447a857a8083 0x1160ac8157063a 0xeb41348a1d02ad) (w 0x17469a80ab0152 0x1e32053c14f0092 0x12fc54d4281802a 0xb4e02783b31016))) (q (q (w 0x2404426818d0d31 0xa04169815705de 0x53c09980451782 0x1eac22e81c1014e) (w 0x29e40182fe808b 0x5d4140c307063a 0x1143d5805d0382 0x10fc08a811b0232)) (q (w 0x40408280e31ab6 0xbfa022c0410006 0xd0c18e88030082 0x45c0e082031ac2) (w 0x56208ac0030202 0x15c13a4119882a 0x357c6a2817500b6 0x4040e08117022a)))))) (q (q (q (q (q (w 0x23e41c641158006 0x4040e081150262 0x56208ac0450006 0x5ec63a811b8bca) (w 0x5ea169c1c100b6 0x354217ac05d1a06 0xe3c1ab82e90782 0xff4460832706aa)) (q (w 0x17940ac817b00ba 0x28841028c751202 0x4141a182d30016 0x44c02280410382) (w 0x45406d80d90222 0xa0208ac0030202 0x2d1208ac1150082 0xcc4808c75031a))) (q (q (w 0x35140b2838d0262 0x4cc0e0831d0632 0xb4e08e87ac8503 0x26121c2c18d110d) (w 0x11841c282d30bca 0xd0c12a8c751202 0x7041668a2105a7 0x46c1a043858266)) (q (w 0x9d46ae82d30226 0x13c1c281330382 0x55a169c0e300a2 0xd06089811b8236) (w 0x7041a082d30685 0x11408a814f0502 0xc08281010082 0xb4e0208c7501c6)))) (q (q (q (w 0x34d40528bb90015 0x2a21c7c1c10686 0x29a1cbc117067a 0x36401a815713ee) (w 0x34d41c7800b0156 0x1240e082d3072e 0x13c14083850086 0x11408a8051029e)) (q (w 0xc08281010082 0xdc1aa404581c6 0x7d46e9820d0812 0xfea053c7ab0606) (w 0xd5201bc0370066 0x83406d81f51116 0x1eac05380370262 0x2484295855d0a2e))) (q (q (w 0x9ac1a1831d0006 0x4c201bc1c1059a 0x1eac1aa896d0846 0x11845808196814f) (w 0x145c1cc850d041e 0x12ec2f28840822b 0x29c5918901022a 0x139c275820b18ba)) (q (w 0xa2c1a1831d006e 0x78c166826b064e 0x1a540ac40378382 0x17458b817502fe) (w 0x356c3d5845f09e2 0xc4af854f1772 0x1740bf40a781b2 0xe45dc87ab1556))))) (q (q (q (q (w 0x111202ec0d90006 0x2f8409883810232 0x1741a7835108be 0x99400580d9014e) (w 0x35140e08d5f04de 0x2dfc608834080bb 0x16c0ba8051009e 0x174089838d064e)) (q (w 0x10402280371a8a 0xc08281010382 0xddc037403781c6 0xc9c08d404197d2) (w 0xc7418c85f2808b 0x7042a08045060e 0xdc07d86bf0596 0x8ec44740458226))) (q (q (w 0x5740ba404f80c6 0xc641938a61009e 0x114082801f170e 0x45c08981c1006e) (w 0x1c0208bcc808b 0x114137826512c6 0x106165803701c6 0x4145908c6917d5)) (q (w 0x1c5d88baf00da 0x994528896317d2 0x1de2022c25504de 0x2ec45d781051642) (w 0xadc071800715ee 0x3ec0ee404f8596 0x16e2f2896a80a3 0x1bba02ecbdf106d)))) (q (q (q (w 0x16c02e87cf0bca 0x16742c1882080b7 0x1be0c387510b32 0x11e403789b70d45) (w 0x13841d086ef02ae 0x235c05b805d09ba 0x1761ea8391194a 0x17426f8ca9106d)) (q (w 0x94013801f00b6 0x2b5c1938051020a 0x44022804f0632 0x70408982cb0082) (w 0x9e15b803701c6 0x1060e1826f1645 0xe72022c3530231 0x994291404f9492))) (q (q (w 0x3a40968c1a80a3 0x336446e405b8ae2 0x1f9402d405d8eb2 0xc54525817a80b7) (w 0xe9428683b103ca 0x1be28b834f11c2 0xdcc225812f0af9 0xc0048037022a)) (q (w 0x82419482211202 0x20dc2ab81e10416 0xe94286806f02e6 0x2c0c470888907ea) (w 0xc9c28b8353069e 0x29e2a0897480df 0x1b1c2858395179a 0x345d780070db6)))))))) (q (q (q (q (q (q (q (w 0x145c5478bcb0016 0x2514194823c81d3 0x3a4132831900c6 0x3a628b806f064e) (w 0x156c1a183f50bd5 0x45618a81e5128a 0xa428686950441 0xec41d6855302f6)) (q (w 0x79428b8a8f074a 0xeac5ac4117862a 0x278c28b82210a1a 0xc540f285170652) (w 0x206c02d80b68237 0x45c08d405b86b6 0x3a408a81e509ae 0x46e28b832700de))) (q (q (w 0x142a02dc35300b5 0x5d402d84d11496 0xc540f282cb0546 0xdc06c886a82e7) (w 0x88402d80030012 0xca427c850d09a2 0x12241da83a702e6 0x135c08b85550236)) (q (w 0x3a40f2811504de 0x145c0378a8f064e 0x14ec29f8c8a80b7 0x3a62d6872680df) (w 0x45639280ef1399 0xd2c1a3853b09f9 0x45e37b84f517ae 0x353208dc0ef1265)))) (q (q (q (w 0x45a0b9c99f0022 0x3a60748e23064e 0x95416141878a76 0x65e1608b8b118a) (w 0x70e25c8a4913dd 0xd241a580151149 0xd1c1538726847b 0x22c69e42818692)) (q (w 0x12e414085a50e66 0x8f416a81870e56 0xd1c1a28ae68503 0x1eac1f387328547) (w 0xc9c5f1844f150a 0x46c392836902e6 0x1bdc0c081870e56 0x1c8a08dc7270502))) (q (q (w 0x70a08dc11b0546 0x1a72140c173002a 0xa9e08d82a38656 0x5f439384830d01) (w 0xa2c05e80c71062 0x13c420873306aa 0x794045822b045a 0xd1c36d88f3086a)) (q (w 0x1cac15386f70972 0xf1441a404f830e 0x139c5c183711532 0x189c4718b17130a) (w 0x145425c884112aa 0x1c9a0bec5190a2e 0x13c28a87331306 0x61c3958349068e))))) (q (q (q (q (w 0x5cc28a88a8809f 0x13e11e804e830f 0x1a74027832b0ded 0xd145d3404f8236) (w 0xd140a3411b8692 0x13c0a3c7290696 0xacc0c182a2809f 0x1cb412f853504a2)) (q (w 0x3a20c1c2c1009e 0x3a6027872d0a6a 0x8f602783090e59 0x1cb41a5834512ad) (w 0x13842a342a3809e 0x1cb429a81e91532 0x1b6c2888183009e 0x13c396825f041e))) (q (q (w 0x60e39582a30e52 0xf5c04980b10c89 0x13846bf82050a96 0x7a40348a9915a2) (w 0x14d40c1824d049e 0x12e4027872d04be 0x1cac39882a30e52 0x1cc41608b8b0336)) (q (w 0x13c396870d04be 0x1bba049c23d01d2 0xd141de40e983e2 0x24a0c1c723068e) (w 0x60c3964093864e 0x2ca20c1c3bb009e 0x1c940a384b90482 0x8f439587310236)))) (q (q (q (w 0x1c8c049804f022e 0x230c260404f8306 0x51c08dc4b902e6 0x45c11e872b022a) (w 0x60c391804f0d3a 0x168c711404f8126 0x5cc52688088127 0x13e02786e0822b)) (q (w 0xa208bc9e71761 0x51e14584b903c6 0x1d603a81410311 0x128a0c1c6390311) (w 0x6843f6423d8342 0x140440f83548343 0x272c12942418a36 0xa8e5fd820f0bb2))) (q (q (w 0x1e2c151835d0fa1 0xd4400a8885065e 0xa9e20781d28547 0x1eac600892b0892) (w 0xd7419942c3869e 0x2682169c40f089a 0xb4c07e86a90546 0x140437683270e36)) (q (w 0x19bc57486b10a0a 0xa8e10f80150586 0x8f611e83270e35 0xb4e354866f0e7e) (w 0xb4c00887bf16f5 0xd4407180ff003e 0x74c1b280150586 0x62a181c21f0546)))))) (q (q (q (q (q (w 0x3940d182d3066e 0xc0c161866f0d52 0x5437682a303a6 0x21c56442a3843e) (w 0xa8e19582a28587 0x9040ac82e70ba1 0xb4e15180151992 0x1e7c2b78c010891)) (q (w 0x161c60e85fb089e 0x17343c0821f0b02 0xb9c12083270fba 0x5466482a305a6) (w 0x239c1f980888483 0x29e2151c8d11012 0xfcc57f42d38816 0xcde2288b388607))) (q (q (w 0xd5c1b486d1016d 0xd1625c88408683 0x1e41e1846f0319 0x68c35743478bb2) (w 0xd544f78a068693 0x112451b82a68697 0xdce5d28434854f 0x1ac448c8d23038a)) (q (w 0xd2c28d834f081e 0x71608e84b9103e 0x1bbc2738d3b022d 0x74c1b787a90f72) (w 0x221402983a7038a 0xd2c1a7851b117e 0x45e08e84b9103e 0x954056825d1a21)))) (q (q (q (w 0xeac2ec8b39049a 0x49c4428d370336 0x23b428b83270556 0xa145cd87b90af2) (w 0x45c401821b1796 0x354c227800315d2 0x6c0f4888311b2 0x22fc10786ef03e2)) (q (w 0xdbc25c8a3713de 0x45e26c8b0e815b 0x14628b805109ad 0x66c3838a590ab5) (w 0x221469b8051022e 0x12e445f87b90a2e 0x17441738db880a3 0x2b43dc80510a2a))) (q (q (w 0x22fc00d81f10232 0x27bc6a986ef089a 0x220c574844f11b2 0xc0028a3706de) (w 0x1fdc1b940518972 0x34ec5d240ad89a6 0x165c4394117869e 0x82c10481270336)) (q (w 0x138408b8bcb09ce 0x2f42c080ad1532 0x15fc2268919050e 0x2e6c227840f0d62) (w 0xe541cc82a703a6 0x22fc28d8885074a 0x12e440f834b069e 0x2c3440c40ad80a2))))) (q (q (q (q (w 0x2f625c8009081e 0x45e14587bd028d 0x45c42081e319f9 0x25ac204834b069e) (w 0x45e02880bd0972 0xd2c0a3c4090891 0x353c08b41c593de 0x12e428b8ae50752)) (q (w 0x221402880bd038a 0x14405e81d300a6 0x2b425c81c5117e 0x2b607187f880a7) (w 0x113c3d584b306b5 0x19bc05b8d4d06d2 0x1bb407180e501de 0xba441f8c950316))) (q (q (w 0x2f62ff832f0fba 0x1aa208bc1bb1515 0x160c2de41bb8656 0x82630789e6838b) (w 0x5ae0b585891231 0x2862104c2090fe5 0x1f046c8420b8fd6 0x86c4e58af88437)) (q (w 0x321c560824d8ca2 0xc4c153ccdd0d1a 0xcac354875b05da 0x1b9415342ab864e) (w 0xcac19386a90556 0x18a4664875b0482 0x932153c40f0812 0x1b943468cdd0f96)))) (q (q (q (w 0xc9c15587dd0e36 0x1aa4664875b1402 0x2722126c32b043e 0x30407a82ed1b0a) (w 0xcac615835511b6 0xc9c3c087dd0e36 0x18a466482411402 0xaae00a82a7049a)) (q (w 0x3d4354823d0cdd 0x1cfc19980e301fa 0x12e412686290556 0x8f600a82a70afe) (w 0xeac61f8255038d 0x694328850d1546 0x146c354871b0006 0x33742b789ed1992))) (q (q (w 0x146c45f83130b96 0x2cb41aa8cc902b2 0x68433780fb1256 0xc9c17786a90e36) (w 0x1bb412082ed0656 0x1bba0d2c73f047a 0x68433741c786de 0x5541898b2b0fa6)) (q (w 0x1400186ed0d52 0x3324193871b047a 0x5640d2873f0656 0xcac04e81548343) (w 0x28040d0836506aa 0x140018cc902b2 0x2e6204ec1a5047a 0x231c3e9866f1bae))))))) (q (q (q (q (q (q (w 0x28041b582fb1856 0xc9c38d86ed047a 0x1f4c20c866e82ab 0xdac08d8bfb1856) (w 0x9ec193871b0dda 0x111403e88108343 0x2fec59283d5079a 0x1dbc61584b10aea)) (q (w 0x7541cd89851a9e 0x17640aa82890342 0x331c12080151992 0x146c40f83dc80fb) (w 0x1e020aac6db0972 0x9ec0aa871b197e 0xc9c04e828903aa 0x331c00a824100fa))) (q (q (w 0x118c04e41559992 0x1f4193871b0f02 0x71a03eccc7002a 0x1f4012c051004a) (w 0x146663801502aa 0x14401289590eed 0x27602884d880fb 0x129a0aac3691535)) (q (w 0x67c35441a187ae 0xca438d41a58d1a 0x756213857a838f 0x1c6a11ecd7b0fc1) (w 0x6a40dd42419a1e 0x9364e58c708377 0xb2c66942898d52 0xcac48642a7859a)))) (q (q (q (w 0x2c5a155cc7505d2 0x20c0cc42fb9176 0x6dc3cb41bd837a 0xaac0de86510fba) (w 0xaae07983290e36 0xd2e15581490f99 0x297a0e3cb57038d 0x4d43f0844f109a)) (q (w 0x54438281330652 0x5240e3834b000a 0x4d6376874f0556 0x71c09a84330479) (w 0x4d61a582ab0292 0x2c5a0a8c0fd00a5 0x5443a786ed14e6 0x143c9883f1376))) (q (q (w 0x1bb20e3c1350cde 0x101409a866f0862 0x4d63ad81c70e9e 0xf443fc83950fad) (w 0x2ca420189fa847b 0x9fc2ec87931262 0x1bb463a832b0e0a 0x140e3813501fa)) (q (w 0x1d6c2d882e901fb 0x30c0ea41359bca 0xc746cb8131018a 0x7040698a210066) (w 0x69c31a41c783c6 0x2a1c47241d58ca2 0x301c0608d970256 0xa1c15685890b16))))) (q (q (q (q (w 0x7540e38de319a6 0x319c34681c101a6 0x1aa43a786ed0eb6 0x30461d41d5826a) (w 0x34d418c886b0686 0x34c00281d503c2 0x1d6c633868d0382 0x4d4354874f0dda)) (q (w 0x10ac4fb859483ab 0x2a7c2bd8035050f 0x5d406080c70192 0x1944131805f02fe) (w 0xa9c6f18635034e 0x7040ea82cd0596 0x1d6c633868d01a6 0x4d4354874f0dda))) (q (q (w 0x1bb4647871a83ab 0x19bc0d186348557 0x1aa43a782ab03aa 0xfa20eac6ed026a) (w 0x8fc312807500d6 0x13c23d86130c36 0x1e8c66382e880d7 0xf9439f8651047a)) (q (w 0x12b41eb806b098a 0x38c3ad87650d9e 0x1eac0c480690746 0x19bc20780e30892) (w 0x1aa43c0849701ca 0x1ae0ea86ed026a 0x1f82028c0511219 0x24c42ff406b80d6)))) (q (q (q (w 0x18402880bb02b2 0x11243d581a70ca2 0x19bc0ea840f01ea 0x1aa40cf868d0346) (w 0x1d6035819b026a 0xc646f182a7038d 0x19bc328868d00ea 0x68c0d3819f0e36)) (q (w 0x4d4354806b0352 0x1e7c07a844880d7 0x754207806b089e 0x1d620789d080d7) (w 0xd32000c04f0001 0x13c2fa41c7809e 0x4fe027813e83ab 0x8fa11ec04f052d))) (q (q (w 0x13c4d7423f809e 0x13e0278144852f 0x1c6a0a2c0510bfd 0x1f42ff41bb8376) (w 0x6c4594407d80a2 0x1460a2807d00a2 0x146028809d0e7d 0x4e203ec2a50fe9)) (q (w 0x2401b409d8302 0x46608c8b62806f 0xf0209cc53909ed 0x2a5449841458a66) (w 0x24e409541b182e6 0xa9620e842308ee 0x1dea153c0ef10c1 0x1bac38c87031862)))))) (q (q (q (q (q (w 0x29341e742ab8efa 0x69c217434b916a 0x2f4c038434d97aa 0xe1667a82e886e7) (w 0x98c30c8b871961 0xb403080a904d2 0x69c0d486570e42 0xe36357819b14ea)) (q (w 0x2cb4403892b06aa 0x12421c7c3490cea 0x34c0bf826111ea 0x5641d6860884c3) (w 0x195c390806104c2 0xd5453a81a70352 0xe3c20788db0892 0x19d459686af0336))) (q (q (w 0x72c3fd438f8692 0x564498877503de 0x1c8403082610de6 0x29d40d381a90cae) (w 0x236c226835506ae 0x2cb4357819b081e 0x352a130c3490cea 0x16c440187fd155e)) (q (w 0x7bc5a7825509b2 0x1e0c2cd80250eea 0x1043a281590de6 0x195c39080610102) (w 0x1eac53a81a70352 0x9844038de9002e 0x19d43b0838f00d2 0x5e357819b0692)))) (q (q (q (w 0x1061fa826f15b1 0x201c0198de30175 0x1c840cd838d0152 0x1840d186750352) (w 0x29d435781a70cae 0x1044e2878284c3 0x69c32b81a90e42 0xe3600b80150d5e)) (q (w 0x66c05783ad04c1 0x1abc0d3865700c2 0x14f4038426194ea 0xe3600b8745071a) (w 0x1e0c24683270e15 0x11221c7c72104de 0xd0c0ba81250ace 0x201c0698de30176))) (q (q (w 0x98405980810066 0x5c0cd87c1071e 0x6a4390806106a6 0x195c0d1867514ea) (w 0x5e1c686af034e 0x2fc1aa8365100d 0x1fbc403426181b6 0x12540948355003a)) (q (w 0x29d4225844904c2 0x19d400b87ab0336 0x69c32b40178692 0x66200bc6af002e) (w 0x351c6e8401d911a 0xd6a130c3eb0a2e 0x9541284349949a 0x11f42b289a6871b))))) (q (q (q (q (w 0x71c2c282170282 0x180c302861103aa 0x2d420d80d10c02 0x43408583790026) (w 0x167415982950346 0x116c07288ab1086 0x1ab416288648027 0x9bc09682f710ce)) (q (w 0x1a9c34f86a907e6 0x41c6c2806f1a62 0x2d629a85410a76 0x1c5a068c1a30652) (w 0x109438d8dfb0ad6 0x41c0cd80d1105a 0x14fc29a853b036a 0x364a068c1a3016a))) (q (q (w 0x68c05a80d10652 0x69c35440b5820e 0x32bc2c740d18ca2 0xddc0b582ad0182) (w 0x21ac01b80111616 0x66c18a80d90596 0xb345f441079a62 0x17242ab410b8596)) (q (w 0x188c086c51910ce 0xb2c19e8b510d5a 0x14ec3538d31056e 0x71e19488e900de) (w 0x30b4060806502e9 0x21ac01b82210c2e 0xd0c132896301b2 0x34c4193819b038e)))) (q (q (q (w 0x14ec35385410d3e 0xe2a032c32911d2 0x30b45f0842b09de 0x258c11080d9055a) (w 0x71e001834304ca 0xcf435689ff0219 0xa440e382b7170e 0x66c4748065000a)) (q (w 0x1a9c2a0869f1a62 0xca403783270a76 0xd0c17785bc80cb 0xb3435788670a22) (w 0x1941358c37151e 0x66c03786a70d4a 0xca4698853b0bb2 0x17640e240658a7e))) (q (q (w 0x46c0be410d8cae 0xd0c3a882ef021a 0x30dc54782cd0a22 0xc9c0cd81e304d6) (w 0x14ec32783291a62 0x1504323853f0c9a 0xc6418a8be8821b 0x12e4125897c838b)) (q (w 0x21c41c58be0838f 0x10d4268882506b6 0x2f820eac5530a9e 0xfac1f786671556) (w 0x259c083421781b2 0x85c3fb855509fe 0x2fa406c81d50052 0x34c40cd834304ca))))))))) (q (q (q (q (q (q (q (q (w 0x24242b44107838a 0x176425884b904fe 0x2d644b8883083ab 0x8b43258c81016e) (w 0x7545a08dc1043a 0x188c28c855b1112 0x41c19e810b0ea2 0x191c320810d038a)) (q (w 0x1940d3864f0c9a 0x150429a853f01a2 0xca4193853b1a62 0x1852032c12d0336) (w 0x1c6a032c0650652 0x14d432841078a6a 0x42e0328107036e 0x4a458b820713ad))) (q (q (w 0x4360e184b90256 0x15720e2c32b05f5 0xf2c2688ab710a6 0x214c2d441d58792) (w 0x584428812902f2 0x21ac0ea84dd12be 0xd7c62f420783e6 0xd5441a837d042f)) (q (w 0x33461682371112 0x78c0f0828d0442 0x66408681c5040e 0x3c079814901a6) (w 0x15b425c400f8656 0x1534440410d8962 0x4344b5850704fe 0x38c0088d8b043b)))) (q (q (q (w 0xe6c6f9819911a2 0x24042814b1502 0x14ec32781ad0336 0x1904096853f0c9a) (w 0x42c2a086470656 0x10d2116c0650d96 0x6c2a6812710a2 0x43400dc4df09aa)) (q (w 0x1f4c06d8df31b16 0xdb407b83eb1112 0x1904116800f11e2 0x191c326832b025a) (w 0x14ec2a0853f0c9e 0x1b2c05a85bb0336 0x3e0858065035a 0x362c116c56d0e25))) (q (q (w 0x2222125c6f50586 0xa3465a80cd046e 0x66410381e3033a 0x92c0eb814901a6) (w 0x241c09684b90962 0xcac0d686cb0336 0x32d211bc6cb105a 0x7541e481270406)) (q (w 0x5240698199040e 0xdb40cd86cb035a 0x1aec30687e883ab 0xeec11b836d03aa) (w 0x6b4365819b105a 0x76042801c83ab 0x1aec0a481c50331 0x760cd836d003a))))) (q (q (q (q (w 0xcac44480db0035 0x20b400e8b1711e2 0x6b4365819b03aa 0x7629d87188037) (w 0x1c4c195821d0de9 0x38c0088a810736 0x4b435d8d8b105a 0x6c07b80f301f2)) (q (w 0x3c0db8225003a 0x1942dd86cb0216 0x2e0c1b8400f816a 0x54442d8b1714ee) (w 0x26c450401b8972 0x145c6cf855b02c2 0x1fbc431835500c2 0x33200ec0d30416))) (q (q (w 0x1842088d9f0a06 0xe2a042c0d306a6 0x42e6cf817702c2 0x4a414c84fb0199) (w 0x17c04a800d024e 0x7cc00e80850216 0x277c094401d81a6 0x741368033196a)) (q (w 0x52406981170036 0x3cc2a0832b0d06 0x762a086be8037 0x20d2042cd59115d) (w 0x216c41881f310c6 0x3e437c80850972 0x14a40bb832b01c6 0x1a0c0a580571bb2)))) (q (q (q (w 0x1ec0cd812d0a82 0x16ec0cd801b003a 0x1d141798c448037 0x49c03e82a1172e) (w 0x1c13f80d918e6 0xb41368267038e 0x1c743a2401d8df2 0x2a8c1108be5130a)) (q (w 0x26ac0588a6102d2 0x1be4341801d0152 0x28c19581330a82 0x1fc07b802d19f2) (w 0x20b40d7801b0006 0x66c00780b50b76 0x7625c896a8037 0x275200dc01b18e9))) (q (q (w 0x362c45e810d090e 0x86c07c875b01b6 0x1c140968dd90736 0x27a44f7407d8656) (w 0x31646c5875b0722 0x28441ea813301b6 0xb467c87c10056 0x18a4425836d01ee)) (q (w 0x176429a813500fa 0xae0cd80830f46 0x41c015853516ad 0x6c00780b50b76) (w 0x2bac2ec89e88057 0x16dc07981bd0266 0x2d42dd8dc71c42 0x20c1e8839111e2)))))) (q (q (q (q (q (w 0xfcc49e83691b16 0x1f600d800f0056 0x2852042c0f3022d 0x1b1c0ed8d790926) (w 0x1f4652808503be 0x24f41ab83691b16 0xac6e383f311e2 0x3c0cd801b0106)) (q (w 0x1a6200dc0b50b76 0x1c82015c6f50352 0x5fa03ec6af0352 0x12a204ac05f0642) (w 0xd52051cdf7169a 0x41e07980d3107a 0x35aa085c4d90d7d 0x167c26c410d81de))) (q (q (w 0x11e42e88ba0826b 0x5a62a0891282c3 0x7163878d591715 0x19820e3c27f1159) (w 0x7563848d2910ea 0x10a20f9c8ef0025 0x31ca103c31f13ee 0x12a2105c0fb005a)) (q (w 0x339c34c421d902a 0xc1c2fb86608443 0x2d4174422585de 0x8dc1938d08846f) (w 0x19aa125c3290346 0x14ec29f866d0236 0x92c1938d1e84cf 0x15041338664852b)))) (q (q (q (w 0xa56125829505d2 0x123414cc3270675 0x196c11285770cde 0xa52150c12d0356) (w 0xfcc33242c3891a 0x19d42c180a710ca 0x9bc4ac866d0c46 0x89469882c30cde)) (q (w 0xadc09681ab0cb6 0x19cc14a80150542 0x29e14c824b0cd2 0x29a0d5cd2b05d1) (w 0x138c2ea40a78652 0x92e01b8b0a844b 0x76a14ac4b90051 0xbfa0edc0fb006e))) (q (q (w 0x18459180b307da 0xa6600a80330f56 0x200c2bc8aa905d1 0xfb44318299084e) (w 0x208c0b781210f56 0x49c0b2812f01b6 0xc74450828b03b6 0x288401982cd13e2)) (q (w 0x66c05381e304d2 0x47c3c88a608243 0x8ec04a8cad0176 0xd0c16585d11696) (w 0x1bf423f870b0ffa 0xd520b2c479065e 0x2a405880610fce 0x55c06d811f0226))))) (q (q (q (q (w 0x25400641db8686 0xd74047409581a6 0x5ec030805706aa 0x44c6f487910896) (w 0x55c0ed80db0246 0xc741a182cb012a 0xb2c02f8618811f 0x186204ac34302f6)) (q (w 0x5a089c3150632 0x8ee3c8804901ea 0x8ec02f80bb03b5 0xd0c04a82cb0c32) (w 0x29c090808f0226 0x1240ed40958336 0x17c0bd8b590176 0x34e41a182cb19fe))) (q (q (w 0x66c053809508fe 0x112204ac4790242 0x367c54f80c9024a 0x34c006805f16b2) (w 0x245211dc00901ea 0x1f040308c070f22 0x107c08c835513ee 0x55c224844b092a)) (q (w 0x4945268b3c8533 0xa660ab82990f56 0x5c408c87c10165 0x1e4464b8bae8233) (w 0x46404781db1082 0x48c08f8449082a 0x8ec3f8829901b6 0x334a047c3430596)))) (q (q (q (w 0x9c0ee8d95096a 0x8ec04780fb006e 0x66c05383430596 0x17dc23940278242) (w 0x2d2a047cb4b0286 0x23c089411992ee 0x23a46f18d39151a 0xbbc18e83150632)) (q (w 0x4840968095004e 0x3ec4a94027864e 0x2a943048158811f 0x5d424480c7055a) (w 0x27c05287ab0176 0x3d4450812b0136 0x234c0ac409581b2 0x2a94156409f949a))) (q (q (w 0x117c4fb809f0522 0x15c095817502fe 0x23c04a81df006e 0x282047c2cb01b2) (w 0x2c003800d0a6a 0x29c193808f1a5a 0x9c13181210336 0x464201857e811f)) (q (w 0x2ebc67f847f091a 0x2a340898b4b1a5a 0xc7418a88e91bc6 0x9c131808f060e) (w 0x67c5a840278242 0x373c224408f99a2 0x226c0d9409581c2 0x67c01383270cfa))))))) (q (q (q (q (q (q (w 0x28628c8d70813f 0x15043468b610d06 0x67c04f85350a76 0x29c510808f04c6) (w 0x28434f409f804e 0x14d42a086a70d52 0xc9c09e82630a76 0x9c0538a21011e)) (q (w 0x1bc174409f813e 0x10bc24289c30143 0xbbc18d830514ea 0x2960138677013e) (w 0x4c450080d51519 0x1bc09e40b98172 0x123435440d5864e 0x35401383270442))) (q (q (w 0x34f469284bc81c3 0x123c35380e10227 0xc9c192822101aa 0x27c01380a516a2) (w 0x356013849b014b 0x44c087895916c1 0x3541938325051a 0x38604f8027011e)) (q (w 0x35c40cf84d90d05 0x9c11c8263014a 0x35404f80e1002a 0x7d40018b7681ab) (w 0x386276820d0bc6 0x233208cc51b09ad 0x67c34686db0f26 0x4842978b608243)))) (q (q (q (w 0x8ac11c8a750d26 0x67c34682210636 0x46450482e88243 0x117c3d5853501c2) (w 0x9a401982cd0172 0x1a34090808f064a 0x9c053819b033e 0xc9c06a80a5013e)) (q (w 0x1114268896c814b 0x218c22e8409126e 0x35c42ab8a0f0ab6 0x9bc06a809f0472) (w 0x38605380a5064e 0xb3440e87ab0171 0x38404783250066 0x354052826f064e))) (q (q (w 0x9c053819b013e 0x218c2e0855a811f 0x15ec2048b691006 0x1ab40cf8690813f) (w 0x29d404f8b69102a 0xbbc18b82a90536 0x9c0cd826f0686 0x23e053808f0596)) (q (w 0x9c17485350349 0x16c4110408f811e 0x3424013808f0366 0x5ca013c327011e) (w 0x258200cc7f90032 0x194174834d0062 0x7940f18275064e 0x185418a834301b2))))) (q (q (q (q (w 0x66c05382cb004e 0x2e1c0178006811f 0xdc168402f81f6 0x9c30a80a701ea) (w 0x2961938ca0813f 0xb3409382030685 0x265c4eb84468173 0x32405c800d00c6)) (q (w 0x10c052809f05a2 0x29c0cd817902fe 0x10e04780270c2a 0x200c031c00f05d1) (w 0x10c183831d0173 0x2d92021c0270c2a 0x112a064c45f01f6 0x2e206ac45f0702))) (q (q (w 0x27dc16682031ac2 0x185405380d50072 0xe604f8043004e 0x293459a88d30111) (w 0xed40ba845f14fe 0x185402181290f56 0x27c01c81270672 0x2e60cd80a7004e)) (q (w 0x2e40ac801500c5 0x1eac1d98a4d0abe 0x27c01c80430252 0x2e605380270336) (w 0xb3405c855b1739 0x1eac1d98a4d024e 0x27c0cd80390252 0x49c19e8043014e)))) (q (q (q (w 0x29c0cd809f0072 0x8cc05281748073 0x66c047802f0632 0x29c01c80270c2a) (w 0x345c3d5844a813f 0x1b5a052c0fb06d6 0x5403280d1138a 0x27dc00b80a502b2)) (q (w 0x3ec00180430192 0x29c0cd86150072 0x321443240b9804e 0x2940ac85830172) (w 0x27c1a182b70ea2 0x32418c89f7002e 0xe400180fb005e 0x1854053819b0086))) (q (q (w 0x2fa2017c08f004e 0x9ac1328963034e 0x1c00582d08073 0x9c03282e88087) (w 0x9c19385b3069a 0xd0c1668042813f 0x18540cd831d053e 0x69c35740398072)) (q (w 0xe404f80438cae 0x29c01780d3011e 0x1742017c0270c2a 0x8543d98bbf0a92) (w 0xc7401780d100ca 0x9c04f80430c2a 0x19461482e8805f 0x9c01781a7064e)))))) (q (q (q (q (q (w 0x2af471140278652 0x9c6f88541005f 0x1fc04380398656 0x112c54a844c8087) (w 0x1fc4658828a810f 0x1c5c0db864c811f 0x10c5648038813f 0x203c45c403981fe)) (q (w 0x9cc054870715e2 0x11dc417816306aa 0x82c5ec812f012a 0x664002802713ea) (w 0x2b2401c802d1256 0x66c07f80430656 0x2c41d880a8812b 0xeb46e68102814b))) (q (q (w 0x29e0028003075e 0x29c055806102b5 0x1eac38380a50f0e 0xb40cc832b012a) (w 0x3fc0218ac90072 0x14c08e40398336 0x228a053c015012b 0x29c564802700a6)) (q (w 0x21c07f80430072 0x3fc002803906de 0x10e03f8d928073 0x1407f836f010d) (w 0x9c0da89ac810f 0x4cc0ca8ac90b76 0x14c2018039004e 0x21c07f836f089a)))) (q (q (q (w 0x21c0218198810f 0xe407f80270336 0x16ac1958d868087 0x3fc0138043012a) (w 0x2f6c17440438072 0x31741958039004e 0x10c07f807f1592 0xe601380391b26)) (q (w 0xd54003836510b9 0x261a021c06100be 0xe401386cb0336 0x21e01c80271b0a) (w 0x2e601c80271b09 0x4bc09480db0085 0x3ec365802d0416 0x9c0cd80870172))) (q (q (w 0xe40138cdd0072 0x369c04a82e88087 0x3ec473812d0f8e 0x36942a080b304aa) (w 0x66c01680ab0102 0x1b2c66e87ab00c2 0x361401c8043004e 0x1b2a021c039004e)) (q (w 0x3612043c039004e 0xe40138087005a 0x233c2868df8810f 0xf5c00185d1002e) (w 0x338c12a83af0e0e 0x4bc10080070462 0x24ac1aa80a50416 0x36c43182411bd2))))) (q (q (q (q (w 0x361404380fb0252 0x9c365804319ba 0xd5402280390336 0x1f04002892b12ca) (w 0x66c07d812901b6 0x1b2c66e8d85010e 0x11602180270072 0x2946d382550449)) (q (w 0xf5c0cd802306de 0x36943d584a9010e 0x117443182410f82 0x10c3658d85008a) (w 0x3612011c0270072 0x2e60138039143e 0x9042548803149d 0x3614022845d10c6))) (q (q (w 0x9c01c80430d96 0x4e41c98df68193 0x8427984db0962 0x295c19180a503c2) (w 0x5dc6fc80d90a26 0x66c20a815d00a6 0xec41c18cdd010e 0x218c12087c11b4a)) (q (w 0xc00b86cb08ba 0x172c0648da7014e 0x140218a4d075e 0x1143d580230172) (w 0x9c01c8d8501f6 0x3ec05382e88043 0x369443182410a66 0x3614022845d0f82)))) (q (q (q (w 0xe401380430d96 0x842c0898d1b4e 0x218c12084a9089e 0x1b2c6c2804508ba) (w 0x8601380390086 0x369443189c50481 0x11422e86cb0f82 0xe40138d850086)) (q (w 0xc4c00b8df70b46 0x3ec66e80030042 0x8601380391b0a 0xc2e880a3002d) (w 0x90429983af01f6 0x11743e08da510c6 0x1eac52680210d96 0xe46c280450086))) (q (q (w 0x36ec2574017804e 0x6b42a0853f1702 0xba4013842501f2 0x3e45ae8d2e8043) (w 0x102c0854023804e 0xe600b845d13ea 0x2ef40a8850302f1 0x102c06b80cd101a)) (q (w 0x2d7435d81170292 0x66c0118b430072 0xd4c0108017004e 0x10e11b85ba8073) (w 0xe46ec804581f2 0x11201cc021004e 0xb3c30f4045804e 0x21e6ec8dbb022e)))))))) (q (q (q (q (q (w 0x5c01c8083008a 0x5c04340398042 0x16436140458106 0x11602280230f82) (w 0x2ac05782030075 0x21e0a580de8077 0x122c13c83ad0075 0x15c04381590132)) (q (w 0x66c07c802300f6 0x9c0214023802e 0x10e0a483888077 0x10c043c0170215) (w 0x1146ec819b00c2 0x142c24786328147 0x2960eb81d30d6e 0x34c6cf8a291685))) (q (q (w 0xe7c1d980a50292 0x376400b803b0146 0x18401c80450046 0x157417f403b8042) (w 0x1fac05f8177012e 0x5241aa88db0fce 0x5c085819b022e 0x1140118dd9008a)) (q (w 0x25e01d80210072 0x21c0a48d99132d 0x25c0ac848b0132 0x1140118dd90076) (w 0x8e01c80210336 0x1eaa01cc14b1ba9 0xda420784bf0692 0x27c4988b2902e6)))) (q (q (q (w 0x9c6c9801718d2 0x25144af81068077 0x9543c588890aba 0x6643f780690076) (w 0xe409685d30292 0x364c07c80170336 0x13646f8403b804e 0xee013803b008b)) (q (w 0x11601180270089 0x11241ae82a506a9 0x3e400b819b1422 0x156c3c540878f56) (w 0x1f1c1e8409784aa 0xec4404809f012e 0x174c02183ab076e 0x11401c812d010e))) (q (q (w 0x8c6c980f90076 0x5c013819b0042 0x84013832c8043 0x8e20484448043) (w 0x1f1a01cc0f50665 0x44405980ab04aa 0x804097403b80ae 0x2f6a021c0330166)) (q (w 0x1b0a022c021004e 0x2152043c0830f46 0xe46ca8dd91b1a 0x36840d78abd010e) (w 0x9c5968095023a 0x11407c8021002e 0x846d58021002a 0x5640bd4021804e))))) (q (q (q (w 0x66c0a7821b00ae 0x34c03a40458042 0x5c6d4878f029a 0x9c66e8d850042) (w 0x90443b8da680eb 0x218c12a84a9068a 0x66c05580a907ae 0xec02140878d96)) (q (w 0x26142968da710c6 0x1eac043804d0a1a 0x21f409680570336 0xcc189821b02b2) (w 0x114187830b0016 0x9c66e86cb1b0a 0xee0108075043e 0x1a46d38c430165))) (q (q (w 0x143402a8985075e 0x15c0cd803b0732 0xcc0a7812d043e 0x114187830b0016) (w 0x36140108cdd00ea 0x11417280270d96 0x9c66e80750d96 0x371c58d403b8042)) (q (w 0x5d40ac830f0736 0xec06d808d10fa 0x53c6c2819b043e 0x337403a80570042) (w 0x1dc0270d96 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1841990940500246534),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,9664585761),(8,14161666199),(9,20106601902529836385319151595296096281),(10,1007731),(11,14429511713),(12,1040449725315358862),(13,8671010151721199329313),(14,8671010161618616205426),(16,14429929505),(17,972895731307823218),(18,1058472920454586482),(19,14429986849),(20,127558852821160),(21,864793393640194081),(23,864793392701095969),(24,1139543211708235809),(27,869281600038428811),(28,8486470661086244921458),(29,1058464120536186913),(32,1085496716571451537),(35,64080706283422559432220811),(39,14942272559708702466054),(40,1080982120619196528),(41,1058472920454709362),(44,936862535705043083),(45,72846451574386283672502429),(46,1135035756072075296),(49,9664675873),(50,106112536666145),(51,128653464551454),(53,1080944732324888602),(55,86869069914142),(56,15704416366),(57,1053909936528351254),(58,968360790565208097),(62,1135012669817847841),(66,5866771764703640297614),(69,139104395567159),(70,9335020892325443477618),(71,460567799948254469769303048328),(72,126456723619904),(73,105561505775707),(78,102265050619931),(79,1035933477075992609),(80,86869606809630),(86,1040449725315268631),(90,7449354265),(91,1753174),(93,8117414157133615882380),(94,72543186678424997789433887),(101,837756395733647382),(103,12953460790),(110,139102785249468),(115,495445992628543513),(116,8671010155020405497970),(126,1080951331609247855),(132,113262583504960),(134,4464630029828477083679),(135,15704932475),(137,626470506329873212144430162035),(138,1040453024387555530),(140,76473229100784165607276658),(141,1058472920455176306),(142,15705235579),(150,442401),(154,8389550159),(155,128654806835287),(157,105565599416384),(158,102265185484830),(159,14942272545964605792262),(162,508950743660150798),(163,972895731307430002),(168,8671010164365583343730),(169,16912957550),(170,8855477611153885683919),(171,544750443661998666759114227858),(172,121510464962674),(176,1062952876756410398),(178,262728895383986579546526755700281984131130),(179,16912334902),(180,8389353551),(181,1058472920119418994),(182,62871116281940435107168392),(185,127008090284239),(190,596758736461375623097618956402),(193,62266542610549451560050714),(195,626470506330044367624853905523),(196,17594266632206),(197,17594266599438),(198,17044175241230),(199,972895730905170071),(200,4501514509125897617440),(201,15704375350),(203,76473450479681260552118304),(206,127006882013353),(208,14026506328),(213,138548666548248),(216,8523364149783218503795),(217,85767947034655),(221,1080969476235460641),(222,7637668203529170501777),(223,66496713050082214595928203),(225,8892389116448593272946),(226,927847081589473312),(227,4464630012234143359001),(228,15704481856),(229,124801482539046),(230,12952453150),(232,91819019944070),(234,837753101359726647),(235,124804368777350),(236,14905419600110310195234),(243,194620672491619),(245,14362820694),(249,20106601902529836385319151595296071702),(252,927843788423544859),(259,1139543210299138205),(260,1139543212648317134),(265,1085495067438227601),(267,8892371093803142602953),(269,1058462474557333643),(270,58034269075642674118623265),(272,837756402578964513),(273,5829734140473397100574),(278,58032682534039750116335671),(279,128656887890123),(282,15705047104),(283,8187551769),(286,307045703955143722258691358792),(287,14351814606019314769930),(288,1080969474289303585),(293,7121249443657142165638),(294,72543149947066438432063519),(299,128653062004760),(304,1085496716705767610),(307,7933032280388507918360),(315,16108011635),(320,8892389116448459055227),(322,102816485367922),(323,1103503418163888285),(324,8855364983772758597664),(325,102266662445202),(327,98968060182643),(330,1058473471284412530),(331,34456525915544701768908806),(337,596756922334668345215468781683),(338,527426234951974958342899630214),(339,4243142982560062423071),(341,9298212961028018094112),(349,1349350271549453782985492284628224285367124002),(355,56628540211242),(356,43432857034778),(359,999527),(361,64987621918987124745617555),(363,4243251068951186563121),(368,851247403742085146),(372,999534),(376,9335137998015282348220),(378,507612241893141447603477659787),(379,1139543212648169648),(380,4612231017210325721117),(383,16107815034),(385,1085485721588998279),(388,942193),(392,534848433988481306033139097735),(408,1139527816330846322),(410,1135020363647705166),(411,9298023770804361625632),(413,837756402310529057),(415,8389533787),(416,8523328116583991533599),(419,4538308913134047584278),(421,569519219229659446838712975494),(429,1058460275534569670),(432,7896044219950267056183),(435,76473598062703732787036274),(441,15705358451),(445,1139543212648267964),(450,1053944577990180894),(451,86871619878945),(453,66800678634040638034854036),(454,97314161344526),(479,119304595562528),(483,15705235566),(492,16913350779),(495,8855473062467099901983),(508,1080992017700995275),(511,131951596879896),(515,194621209395299),(518,117112149532786),(531,138554908549300),(535,1135009371282956318),(538,1062978719843827884),(539,48384350765078),(540,48384350666774),(542,977399330801049742),(554,544983388365709337),(555,62871263855890825760309384),(556,8188182593),(563,37783396492986988374745143),(564,128658296496167),(568,4501419935184466886730),(571,7859263322892843270280),(576,128101225529400),(582,7718445115),(586,65289410557456870878118033),(587,17594266632214),(588,62871780089971773629202519),(590,409860003831472142),(591,463918595677175839),(592,47834057662489),(593,43432857034774),(594,8188207207),(596,105563720450081),(597,1134986276303536144),(598,5906235424),(599,1035933477881298977),(601,14026473504),(602,999537),(603,30238650343438),(604,129208120270962),(605,15705358563),(606,15436898419),(607,15705333875),(609,138553901146151),(613,517963990832963606),(620,999503),(636,1062978719843885228),(655,6040526935),(656,1135020361634136096),(658,8389533803),(660,596734554919356978718689050764),(673,8670834489342546149407),(677,508967238012370992),(689,72846451578895381797847193),(694,4243192539750297198647),(695,134705409843314),(697,8855491065317717106720),(700,134155586650226),(701,134154512908402),(702,117658348617751),(703,124258908258418),(707,139104664330354),(708,139104664068210),(712,1103511663695790195),(713,138545847820342),(716,66528238960696),(718,66527433523256),(720,1024107),(723,481935193277063182),(730,62265435643793587699302426),(732,37783470306985980824322080),(733,105563317084184),(735,563017031415988284),(737,1085497266461483153),(747,1044962121573064870),(749,968387729405567091),(750,7969961830324536705174),(752,50583440990240),(754,942190),(755,43432789884950),(756,544997684231733304),(758,67078330368065),(759,1139539913509404845),(760,16912441398),(764,83568923762711),(765,9335110971468507898056),(766,14315123789751604543522),(767,16108011642),(771,3187043),(773,12885901419),(782,62568995426430379329896481),(783,1035908187906162790),(784,7718420571),(785,1139543212648005808),(791,98967590600824),(793,1053922586415644778),(794,391843406298734618),(796,927843788423381007),(797,7718420539),(798,1035914785915191329),(804,121510397894811),(812,83567246057496),(828,414381198463688735),(835,8486434630639488647279),(839,56826413324833400894414988),(853,8633882438453697110054),(856,1017931725836279922),(863,927821796849270862),(864,65289927034748691030958106),(866,39216931939441972540383522010923368584),(869,105563720646689),(870,68725584363552),(873,4243165518152532975642),(887,1058472919313989746),(893,117660227149882),(904,105560834687040),(919,66526628208672),(922,105565598990393),(931,8892371099301170503857),(932,1080966172666748955),(933,544997684567400496),(937,1040445326866129038),(938,4462657536922256616090412386558096),(942,128655813328926),(947,963800558974787598),(952,15705358458),(959,1135020364050161742),(962,8389550190),(963,15436726394),(967,842271545871089778),(969,16108011631),(970,66498004475292510776819745),(972,463924643528040503),(974,409860003831472150),(976,770202407363797126),(977,1058459725644046478),(980,1058473471284658290),(981,119311441690777),(983,1035930175721955355),(984,247715573772001294),(987,544971292731129894),(988,8855495628300033245298),(992,116562259992721),(993,105563719933982),(994,1053921485091233807),(996,138551350902848),(997,553978492052824081),(1002,15704998011),(1004,544983387358937113),(1005,1139543211440201929),(1006,131954281152569),(1007,562985691509030944),(1009,128657693171867),(1010,14362542169),(1013,128107534688406),(1014,355814609279770649),(1015,118211795427475),(1016,102266997989522),(1019,1139543212648366288),(1020,1040449725315334286),(1021,1135031365140103282),(1022,851266649557827642),(1023,105563586232353),(1024,50033282474013),(1025,16912957563),(1026,8855473088858197327928),(1029,1062978718434410635),(1033,14362026038),(1035,968388282987126926),(1039,1139534964968824946),(1044,1035941174596984862),(1046,113262583472192),(1048,124259646742642),(1049,1135033558122553376),(1050,132505111175335),(1052,1058470170803470504),(1053,124259109585010),(1055,16108044399),(1061,1040445877024596103),(1063,6494024117452704669832),(1064,12886417581),(1065,864792845160382608),(1067,15435776039),(1068,111608819572762),(1071,113812741693455),(1073,132505379938449),(1075,1134993975368638494),(1076,252231818252902425),(1078,1053947873034969143),(1079,563012083009683516),(1080,114363102060679),(1084,98410049232918),(1085,8523413684425008275478),(1086,66498004470788910746787873),(1087,83567246254135),(1089,127008760782983),(1092,132505379938511),(1093,1040450275608436851),(1097,1053947873034895392),(1098,1139543212648317098),(1099,76473265800571894081798194),(1100,292766415130460189),(1101,7382720571),(1102,1139544862318485724),(1103,15705161843),(1104,64986551913254707258335368),(1107,1099002568255373426),(1111,517946396499173398),(1112,83016886444070),(1113,139104060407989),(1119,129207784546474),(1124,12886147129),(1125,6862837345654279495702),(1130,968390482010407111),(1134,50583642505248),(1135,1058472920589344882),(1136,1085497268005109960),(1137,98968060395688),(1139,118207097659507),(1143,50029859676182),(1144,1040445877024710791),(1147,942159),(1151,56628540227606),(1153,15704997998),(1157,79168461332495),(1158,131953878589552),(1159,963869287847886962),(1160,396364601467789343),(1161,8389509211),(1164,1099007517198532722),(1166,1139543212648169641),(1167,1049405239469809719),(1170,71032952232058840738758770),(1171,7600923336362504224790),(1172,391843406298734606),(1173,118210990121095),(1174,837755294745616406),(1175,7084234333577147842585),(1176,1040449725517127830),(1178,1139543209493766259),(1181,1139539913509298381),(1183,47833453879321),(1184,409845160357371926),(1185,64382089016960390979043464),(1187,1139534962686836850),(1188,1139540460714754163),(1189,50029859676174),(1190,495422349840211985),(1191,14563532854),(1196,999531),(1197,4239479217460481894408915371786376),(1207,8486479672687237652682),(1209,1139534963089514610),(1212,563017029738184778),(1215,1017931175476478066),(1216,1058472916629209118),(1220,8671005660219488985293),(1221,76473450475237594376077519),(1223,85214298890254),(1224,8892389115898166354120),(1225,927828392308236318),(1226,4464503914743112024095),(1227,64987289796530653948436616),(1228,1062978719843991756),(1230,1085497268072161425),(1232,292764215570325529),(1233,35736208457745),(1235,549489738181656602),(1240,50033685176349),(1241,3357699264821437128733),(1243,517964540790104138),(1244,8634116676221453066444),(1245,131956629979247),(1246,1085494518622118002),(1247,927843779967442966),(1248,7084261355172361666590),(1250,8188207183),(1251,626470506182420868841535438992),(1255,4612235521359776063548),(1257,138549069307934),(1260,1103448986633388114),(1261,626470506330026353220102545490),(1262,309521584070639497802768932919),(1264,66528238821432),(1266,1053947878404218944),(1267,1139543212648267957),(1269,62126769504288),(1271,1058472920589369458),(1273,1139539911294427251),(1275,139103053611165),(1276,76473450484245341574242449),(1278,138550948356211),(1279,1139543209829310579),(1280,1139528917520367730),(1282,626470506182407361891413753970),(1285,9335137998015013798003),(1290,8892389069714046894194),(1291,837756400364838942),(1293,76473561160185292946473074),(1296,869298093518168209),(1298,109407313256470),(1299,1053947876525170721),(1301,1139531664151781490),(1302,127008761258150),(1303,62128313196576),(1304,128655746359329),(1305,15704481825),(1306,8855364939789139116064),(1307,1040450275608019079),(1308,9335137998014275797193),(1309,1139543212648243401),(1310,83567246180384),(1311,1080990367291924544),(1312,72846488431799445993488416),(1314,8486430102296956952658),(1316,1085496717980852429),(1318,14832836817),(1321,15705055355),(1324,864788446711185552),(1325,116004383023126),(1326,409871000759697439),(1330,1044962122311327951),(1331,508942495712018457),(1332,8670938105125499658439),(1333,1058470170803519626),(1336,43985767284767),(1337,109407245885465),(1339,11275657359),(1343,121510599155912),(1346,1139543212648243404),(1347,14564376781),(1348,3357699267022003896351),(1350,103916332540050),(1353,13825335350),(1356,1058473471284396146),(1359,4482848325663525781442146834940040),(1363,102262836715574),(1366,1022377595532795942),(1370,851283140152090678),(1372,562999987106488352),(1373,105562780925985),(1377,515045623493308057539496787994),(1378,15704481907),(1379,70729872118832601561677962),(1383,14315123796898967068706),(1384,1080990919329906854),(1385,14905419607257672720418),(1388,1085496716772876464),(1389,16107036726),(1390,4868360201379997339243058320433216),(1393,1085481323139948679),(1397,1058472916428152946),(1398,1085495617529675945),(1405,1040448076048335047),(1410,8154406740417701888114),(1411,941365585442832528),(1412,571996610391591617800491286642),(1415,1135020361701244960),(1416,563016481592762393),(1417,91812912316438),(1419,127008761233542),(1420,1040455773166575750),(1424,1040455773166624934),(1425,72845344589573134576918664),(1427,1040449725651321031),(1428,1040455773166624902),(1430,968391028141899890),(1433,537328847096122237376208683148),(1435,1080977173152145472),(1436,1135012665119735840),(1437,562985691509096480),(1439,534852967607865303783185719431),(1441,15705161850),(1442,138549069201438),(1443,927847086958313487),(1444,508956791510655001),(1446,68727597809755),(1448,810742502202261534),(1449,864790096045736000),(1453,131957100691578),(1455,8486466149785069477952),(1456,1053929184693141537),(1459,1139539913509134509),(1461,1080966170586767418),(1463,1049465171444301974),(1464,1139543212648366256),(1465,16108044410),(1466,12483256440),(1470,1067421839351775292),(1472,927847086824210465),(1473,1085494518957547689),(1474,8892141388778314014750),(1477,35737886392352),(1483,1139544862318485692),(1485,14564303000),(1487,544992735355478071),(1488,138549069062174),(1492,131955220422710),(1493,941365025686413327),(1494,62129386946625),(1495,124806650757288),(1496,98967590600871),(1499,463918595878543382),(1504,14563565622),(1505,8486430102296889712670),(1506,1040418382992457758),(1507,1040418383730794526),(1508,1053941280395296874),(1509,98967590625448),(1510,927840490828922958),(1511,126457662259239),(1513,15705358447),(1518,109407246106646),(1521,1085496716705767622),(1525,1035926881885814886),(1526,544992185599582233),(1527,15436021799),(1528,1139535512979595432),(1529,837768498281513083),(1530,50031738740753),(1531,391843957598109727),(1533,131956831289383),(1537,43433930833951),(1540,16912416861),(1542,12483149878),(1544,15705161839),(1550,66528238829624),(1551,644064778452729887),(1554,12885901415),(1556,102264246067216),(1557,1139539912234213546),(1560,4612230989720387510304),(1562,1085494517682217105),(1564,78617161973782),(1566,544971292731113504),(1572,7121289988699447361689),(1573,9297699507231668002848),(1577,391856601981779999),(1578,1080992565912526906),(1579,131957100494959),(1582,15436726383),(1583,8892371093803142553798),(1584,1085496717980688557),(1588,56628540211214),(1591,544997681681326112),(1593,7969808679346279465096),(1594,16107815023),(1608,117653784223767),(1609,35737886392351),(1610,499935296524386319),(1612,563016479982411808),(1614,102258205515803),(1619,1135039059975954544),(1621,128655746252864),(1626,1085494517749383337),(1627,544971292731113503),(1629,65288783413198209518993543),(1632,1085481322938507406),(1636,138554572234864),(1639,113254932684857),(1642,128655411290235),(1643,70728027219221609805037674),(1646,105563720744993),(1648,864793391291850816),(1656,544992185599778838),(1657,1139535513248047272),(1658,1053944577990287390),(1659,15704481912),(1663,98967590600794),(1666,128655343706166),(1668,102265185591326),(1672,138548129783824),(1673,138553901146214),(1676,8670987641972487307402),(1681,12483256374),(1682,9335137998015349399721),(1683,102262634700827),(1685,138548666654744),(1690,869295894763380881),(1692,869298643206905946),(1694,9335137998015013798060),(1695,72846414748457629229113520),(1696,72846414748457629161889937),(1698,869298643206905995),(1703,1058470170803527819),(1704,113262180917326),(1708,113262583201849),(1715,43433930866702),(1720,1085497266461343889),(1721,1080990919330046118),(1722,126456320450662),(1725,131955757547609),(1727,16108036233),(1729,544997681681137689),(1730,105563720712225),(1733,14362001441),(1735,4464621029226292191287),(1739,55616380669045303061651592),(1743,56825306493165181198278796),(1745,86871888109601),(1746,927847086958428193),(1747,1035933478015516705),(1748,7084261373319203307553),(1756,9335137998015013822650),(1759,1085484072322023622),(1760,1040455773166624936),(1763,1085496716705276043),(1765,121501940981792),(1772,716158662482206859),(1773,70730536206127803474788490),(1774,8855477611149120323718),(1779,70728027169676516144496746),(1783,105559156334623),(1784,927847086018904097),(1786,1053921484755968033),(1787,105563720204321),(1788,1053947876525031457),(1789,1053947876122378273),(1791,1139543211641364653),(1792,69823804902845401920643094),(1793,105561505775680),(1795,78617229123610),(1809,12885901422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31a436283631b4d 0x95410287ab06aa 0x4b40cd80b30772 0xcc43e80db00d2) (w 0x1e54187830b0016 0x5c02a861d02b2 0x1d402b814f0012 0x1b2c6c2802119ba)) (q (w 0xf5c2d34043804e 0x37e46fb85270086 0xc3c6d280690076 0x18740ac87950626) (w 0x53c004801700aa 0x84365807500ae 0x2ca021c02719ba 0xcc021886304da))) (q (q (w 0xc3c18580db0016 0x18740ac879510fa 0x361400b819b00aa 0x15c010814f0012) (w 0x9c3658cdd00ea 0x36418581748087 0x2e84437807c808b 0x1e5403c82ef0626)) (q (w 0x1f046d281591ace 0x8040dd895b01b6 0x213c055825504da 0x864025800b0066) (w 0x11401d8df9041e 0x1d40a786cb00ae 0x840138d8519ba 0x36c4ad404b8336)))) (q (q (q (w 0x2a411782010f82 0x11a02ac0330156 0xbd40ac80db11aa 0x2c187817b02ea) (w 0x12c021804d00aa 0x53c02b803b008a 0x3614010819b00ea 0xee01386cb19ba)) (q (w 0x864021c28f05d9 0xc3c3478da9029e 0x5c0cd81e500be 0x1b2c66e8d850042) (w 0x10a025c03b004e 0x10e0cd8021008a 0x202a026c26d1645 0x160c2928df916fa))) (q (q (w 0x1340dd803b0952 0x12c0058d850066 0x9c0cd8cdd0d96 0xec00a807d0042) (w 0x11e410e404d804e 0xd74023405590fa 0x11c26c8da4808f 0x13402a80db06aa)) (q (w 0xbbc189807d002a 0x2401d86cb0086 0x361466e814f008a 0x10e0cd8021004e) (w 0x37e4023cac512b1 0x9c0108043043e 0x80454f403b8076 0x5dc00680331142))))) (q (q (q (q (w 0x53407a80d3008a 0x5c0cd803b1b52 0x1b2c66e8d850042 0xb4a01dc04b004e) (w 0xcc1aa800d0506 0x53407a80d3092a 0x1846d487ab132e 0x1b2c025803b00ae)) (q (w 0x9c0cd8d8519ba 0x841958021002e 0x112c21e844c801b 0x865198b42802f) (w 0x376c013c36d158d 0xc4bf84bb0042 0x34195808f00fe 0xb40d7868b0336))) (q (q (w 0x37e407b87191bea 0x9c425403b9bf6 0xec3b8889f0006 0x28cc38c8df500fe) (w 0x26dc58240039bf2 0x6fc6cf839108f2 0x20fc1f9852907a2 0x4402b800d1b16)) (q (w 0xa2c14e8d9e804f 0x1f04055403b951a 0x1df2021c0db0222 0x11e42c085c70b7e) (w 0x17942bd404585de 0x10c0df8d9f008a 0x1d640108011004e 0x15c01d8dd900f6)))) (q (q (q (w 0xcac00186330296 0x1a2c6fc819b1466 0x37ec38c8df5035e 0x5240de8b428007) (w 0x6bc345800301e6 0x1c646fc8dfb1bea 0x3044ad40039466 0x412010c0d31b2e)) (q (w 0x1dda00fc01f1bce 0x1f04431873d138a 0x7c09380db004f 0x28cc05480b30042) (w 0xb341348033001a 0xc18c83151792 0x132c3ac40218336 0xd5420e803b8af6))) (q (q (w 0x2a3400f816d0706 0x9a4183800d1b16 0xc18c83151792 0xea021c0e3089e) (w 0x109c02180c3018a 0x4c4093844f01c6 0xcc010816f00c2 0xc5418c8bc9059a)) (q (w 0x346c5819b063a 0x9bc5b940218006 0x17c5e482cb0686 0x845108a330336) (w 0x7c599403b8006 0xd2c1a083d2803f 0xca4016809b0d4e 0x1f8c375801f024e)))))) (q (q (q (q (q (w 0x4ac66b8104803f 0x1cf2021cd350622 0x113c526801f138a 0x1ddc6cf817f0086) (w 0xd0c5e4826f01b2 0x34519819b1a6a 0xec00180211442 0x29340928456803f)) (q (w 0x2cfc02486328087 0x11e402181a1015e 0xec0cd8d9f02fe 0x346c5877b08a2) (w 0x7c1658bc904c6 0x11600180211442 0x36c08f80270165 0xb2c5e48263008a))) (q (q (w 0x2884519819b003e 0x7e01d80030042 0x10c2bd8495050d 0xb2c3698bc904c6) (w 0x4cc32484791442 0x2a1c09540279b3e 0x3043ac80270716 0x2ec6cf8703018e)) (q (w 0xec00f80d30d1e 0x346c5819b0042 0x8dc336401f8006 0x28cc0318a33003e) (w 0x2d841948002803f 0xb3c3b64003803e 0x307c00c401f823a 0xca4353800318ae)))) (q (q (q (w 0x2fd43274021803e 0x1d6419486a71a82 0x1d640108c11003e 0xc9c08e870305d2) (w 0xc9c5448702803f 0x7c3a680030eb2 0x7e19486a70dd6 0xacc12484b70eb9)) (q (w 0x19b43bd82c505d2 0x3072010c6eb003e 0x3943ae40278b06 0x1ca010ca530042) (w 0x84336403b858a 0x157200fc6eb003e 0xf5c5c582550902 0xc0c88777095a))) (q (q (w 0x86562801f0e32 0xba2021c5430d35 0x29cc700404596ea 0x822025c4b90093) (w 0x57c009404d8972 0x1ad437f83610d32 0xb1406540558dba 0x115426487d880af)) (q (w 0x1543ce89810d4a 0x15605b80cb00ae 0xba202bcbc3127d 0x132c37e405f8392) (w 0x18e64a818a80c3 0x279c5a84073857e 0x1ee1b086dc80eb 0x2e5a03fc46b0e5d))))) (q (q (q (q (w 0xba2043c589063e 0x4316409587b2 0x1dfc39b4001880e 0x16440f18270812f) (w 0x24d43118b9713f2 0x14c0f540998a2a 0x41204dc0e301de 0x4c4095802d018a)) (q (w 0x1d0c0cb86e28147 0x29fc08a40a58e1e 0x29e0b981871476 0x237423c89d91139) (w 0x101425880150df6 0x33043e240a983d6 0x158c33a40ab80d2 0x2ce0c0832c815f))) (q (q (w 0x27dc44487db042d 0x74459040b9890e 0x2fe40986cc8177 0x1bea060c1811b49) (w 0x7aa062c44f02e6 0x31e227845102e6 0x5ca064ce070031 0x16468c40cb82aa)) (q (w 0x27f4174405987da 0x3466258780819b 0x1c22069c5b90e5d 0x226434540d58e5e) (w 0xd7c1f78c5e81af 0x38625a878081bf 0x1d0a07ccce105d1 0xd5207fc0ef176e)))) (q (q (q (w 0x262a081c7c1102e 0x2382082c4bb103e 0x51c1aa410786fe 0x5c130835d150a) (w 0x41c3fb4017820a 0x1e46a841078a2a 0x28e4470410b8312 0x29a41e941118a2a)) (q (w 0x32640f5411587a2 0x47e3d585dc822f 0x16943c44121965a 0x2dac37c41238e12) (w 0x34f41148622824b 0x1b72093cdb9112a 0x4a637386e314ba 0x2c5c2f78119164d))) (q (q (w 0x200c01284b9103e 0x4660ac82e914a6 0x4e644d84a30e6d 0x4e40a3c4a30df1) (w 0x4a408c81eb01de 0x7c45d841198bca 0x2ee0eb80ba8253 0x4e60c5885f0959)) (q (w 0x46422881498682 0x1d7c606814b81de 0x7aa0a6c1eb1136 0x5343848c0d0296) (w 0xa0446f87b88297 0xba41b4817314a6 0x46608c85e50296 0xad20a5c53b0e05))))))) (q (q (q (q (q (q (w 0xa520a6c9290492 0x1e020a7c4e51706 0x2b6c29a875b021a 0x324337415583d6) (w 0x3263a48781038e 0x2ee07a80fb0175 0x15a43b085830ebd 0x253c29a80c881eb)) (q (w 0x32608c815502e6 0x46406485350e09 0x3ee56d81188193 0x7ac29a87490c69) (w 0x56e54389ee82ab 0x349c0a180490cd1 0x3ea024c63501de 0x32a07dc11902aa))) (q (q (w 0x32408c80fb1376 0x27fc18e87548193 0x70444483eb07e6 0x11fc33d8ac30de6) (w 0x269c400806908f2 0x132c202849d0afa 0x1b7440986e7193a 0x532065c1eb0302)) (q (w 0x324065827f01de 0x3ee0f581190bb2 0x3bc07d80c500c1 0x4642ec81eb0196) (w 0x12cc69f40618192 0x5cc22784bf0e8e 0x36fc27f85c28197 0x10740048b290112)))) (q (q (q (w 0x1fe449881b10bb6 0x1d82004c36902e6 0x2263af86691622 0x302423f82c5015d) (w 0xe4404486790562 0x24b401b82a30176 0xda40c0800901c6 0x253c13f80cb014e)) (q (w 0x184064811902e6 0x75401b80ba8113 0x1c2c0718583125a 0x14ec00f80a70012) (w 0x5cc4a780c90302 0x224384811900c2 0x100c0b5817c80c3 0x11fc31f89a71ae2))) (q (q (w 0x49c06786f317ea 0x176429d801f0972 0x1b9c03080c90232 0x2bac0bc4089993a) (w 0x72065c3390fe2 0x4aa061c0110186 0x20ec0e080db0196 0x124065c4b91062)) (q (w 0x20ec06180ef125a 0x70c06f8a4906aa 0x14ec00f84b90192 0x7ac04480610232) (w 0x32c061883a8093 0x37c33083550113 0x12e40ad80551492 0x52c03d86fd0e12))))) (q (q (q (q (w 0x7ac02486dd01de 0x18406481190302 0x14ec08d801e8093 0x12608c80610092) (w 0x8242588cf3112d 0x176458785151a4a 0x1be413f8c751822 0x12408c85410dc6)) (q (w 0x55c0198d4480ab 0xa9423b841f0d7e 0x16c1aa87ef01b6 0x100c2da84490382) (w 0x113c4458a370892 0x19944df80e300aa 0x7e408681c703d6 0x1be437187430e6e))) (q (q (w 0x6042a08c751822 0xce02481190bb2 0x3044371809b137d 0x46402480330a82) (w 0x1d6c6bd84ca8067 0x4b407785e50a6a 0x126019800d1b16 0xd0a02ac53b0005)) (q (w 0xa9c15b824705c2 0x31241c3405b915e 0x6040a18cff1a72 0x66c02d40618336) (w 0x16ac0068d8b01de 0x18404e405b825a 0x9bc6b8851900b6 0x12431d8055186a)))) (q (q (q (w 0x3c31d40618066 0x7e402d407b8066 0x150403d826f00c2 0xcc024863b0302) (w 0x59424c86fc80b7 0x150437c83f3186a 0x190413786fb0bca 0x16c110833b034e)) (q (w 0x346c5819b0302 0xb8a024c0490066 0x16bc00f405b848e 0x2c5a03dc2e900c3) (w 0x222040c0810796 0x2043a940898972 0x16410d835514d6 0xc7404dc3310103))) (q (q (w 0x294c40181b30972 0x12401982e90b62 0xba40d38c288187 0x28a061c0330186) (w 0xa2c00e87f1053a 0x16403589ef12fe 0x68c032866f0e92 0x6044dd883f0a6a)) (q (w 0x124019800d0336 0x29dc05840598186 0x2b441fc82631afe 0x288441c890f052a) (w 0xe1c4538c290b12 0x6cc18e8331034e 0x12e417485b11006 0x340cd818100f6)))))) (q (q (q (q (q (w 0x31d402c80490066 0x12e40a7405980b2 0x12e4093815280d7 0x1ee02c804900f6) (w 0x50c04e8089070d 0x29241aa81c30302 0x1ec02a806b0972 0x28e02c80490066)) (q (w 0x9ec051805b0569 0x3bc52483551076 0x17640068d8b025a 0x1ec02a806b0972) (w 0x16e02480590066 0x32c28c83110495 0xd544cc883b01b6 0x19433286830082))) (q (q (w 0x16c05a815b033e 0x1542a084b900d6 0xcc006819b0302 0x10603d80590092) (w 0x16601980551205 0x168c40187fd0135 0x69c320832f05d2 0x12e401981810442)) (q (w 0x1c1429a804900b2 0x32ea02dc0410dfa 0x21ec58b8d7f056e 0x56c1ab86ef0f52) (w 0x16c37c84b5068e 0x3bc0cd87050dfa 0xcec0068d8b025a 0x12e401980410302)))) (q (q (q (w 0x20202dc04900b2 0x19625c81c30112 0x1be438485411699 0x49c38586fd00ca) (w 0x12402c84b900b6 0x88419d81a70c82 0xce02080330302 0x2020c06116b6)) (q (w 0x1e8c0814001839e 0x16601985fe8093 0x16e0c2885704a5 0x16c032c8ff1ae9) (w 0x16e2d882d905b6 0x30a2035c2c90e6d 0x624034806d0092 0x7ac2fc8b2d00d6))) (q (q (w 0x16c42d580e301de 0x1043c9805900b6 0x1e4c02d84970066 0x16469180590066) (w 0x3bc01980648083 0x104096800d1b16 0xf7a024c05905b2 0x1642d885d90066)) (q (w 0x196019875680b7 0xcc43e08a2507a5 0x200c0d9851f063a 0x63403480791aa2) (w 0x346c580ef00b6 0x16ac2d88049025a 0x7a020c04100b2 0x14fc3d7404992b2))))) (q (q (q (q (w 0x1eac360405985d2 0x1d5c335877508fe 0xba462e853f1492 0x38c07780e503d6) (w 0x16402084bd024e 0x16424b80330092 0x484133405b8066 0x7ac1748c5d04c2)) (q (w 0xcc07180ef01ca 0x166019805880d7 0x12402d806b092e 0xf2408340498082) (w 0xdea00bc0170896 0x14fc606405b863a 0x12601980490dd2 0x2c41bf802d06e9))) (q (q (w 0x9bc1f9821307a6 0x340cd863d0c9a 0xba462e853f1872 0xcc0c081a700b2) (w 0x346c580ef0082 0x16a024c049025a 0x166401809d02b2 0x2a1400b405b9922)) (q (w 0x98464880179006 0xcc071805b00d7 0x35d447f8d2280b7 0x16ac16c805b0066) (w 0x98400b405b8b62 0x38c035810a802f 0x1ae2d885ab0066 0x125a03dc5e71aa1)))) (q (q (q (w 0x124030805b00d6 0x23fc032405b8082 0x3bc02485b105b2 0x16c096800d1b16) (w 0x362c077807a80cb 0x12402d812d001a 0x14542e1406580ca 0x69c03288031852)) (q (w 0x104024806100b6 0xacc14982968083 0xfc0f78077056a 0x1261678700807f) (w 0x5402dc0410066 0x47c556893a80c3 0x1c1427185d91006 0x1c040f7805b0e12))) (q (q (w 0x19840308b2d0066 0x1b7407781eb01ca 0x112a030c0e30082 0x5141ab8065877e) (w 0x18437c81250c72 0x60407180ef03d6 0x18602086dd0e0a 0xd743d5818f023d)) (q (w 0xb140f9406b86aa 0x1c2435a86ff0cc2 0x24ec40f806a80ef 0x10dc23280d480f7) (w 0x12c403d81eb0df6 0x1bf44018077099a 0x1c040f785d9002a 0x138c030814700ef)))))))) (q (q (q (q (q (q (q (w 0x1b7402d87090e0a 0x294c01980410e02 0xadc69a406180b6 0x16042c4859917e6) (w 0x4c2040c803002a 0x13fc06c82cb12de 0x20445385cd1436 0x1f044c48355006a)) (q (w 0x200c18e83311442 0xcc380870509c6 0x3419d819b0e12 0x88400a81a70c82) (w 0x16c020818100c2 0x20667886f8806b 0x1c240198701006a 0x1b740068d8b01de))) (q (q (w 0x16c529804100c2 0x3bc00b81ea806b 0xd402086dd01c6 0x5e019805b002a) (w 0x1dc27082131195 0x16c36e8033002e 0x27f200bc0350082 0x60a030c4bd1416)) (q (w 0x3bc0f5806100b2 0x16c36e80330302 0x128c0208017006a 0x5e02080170df2) (w 0x9bc1f982f71005 0x69c07786410102 0x1c0400b800d1b16 0x16c38486dd0066)))) (q (q (q (w 0x16c52980350082 0x5c1948d08802f 0xd629a86a88067 0x14ec00f4041802e) (w 0x16629f86a4803f 0x237202dc51509f1 0x33cc0f5816108a2 0x16c25e8d25014e)) (q (w 0x5c35685150d46 0x5c020808b00de 0x2c4405d865a8083 0xbe433b8009006e) (w 0x1a8c34c81170d46 0x1abc02c86ad002e 0x1040378017006a 0x7c00b803305d2))) (q (q (w 0x734194803305d2 0x15b407a4009802e 0x1a7a00fc27f002a 0xca450b800909b2) (w 0x264c09e4033802e 0x240198329002e 0xce14585788013 0xd63bd84550cd9)) (q (w 0x362a01bc1d71bb9 0x16409e4041801a 0x12d202cc329002e 0x1644c0805b942e) (w 0x22cc5a84061802e 0x1aa428a81130062 0x260400489f300c2 0x1aba030c01700b2))))) (q (q (q (q (w 0x2402080610446 0x1644c0869904fe 0x1541c24059802e 0xca4004801700b2) (w 0x5c0968008802f 0x1aa468484a48013 0x5e00480b30d4a 0x282a027c04f03b1)) (q (w 0x18600b8059897a 0x1b2c0438b851ae1 0x65c28a869b1b46 0x4f203bc0090d36) (w 0x5c03080771052 0x5e00480b30d5a 0x1abc17984670d45 0x1de16786a480c3))) (q (q (w 0x5c00480b3085e 0x16602c8276802f 0x28fc040c0090275 0x31bc48640898012) (w 0x388a04dc0890bfe 0x17a46ba409d8f26 0x114404e890d0582 0x22404d80410012)) (q (w 0x1e045ba84b48113 0x2404840898112 0x2440cb80888123 0x1dcc5ba82ce8137) (w 0x41c1e9409b8136 0x2c61f980830147 0x2c404f853f005d 0x22404d80170012)))) (q (q (q (w 0x21c1368bcc805f 0x22c3cc8b811be2 0x12045b840878082 0x242288d75010e) (w 0x12c402082c10f0e 0x22402c802f024e 0x1d0a017c0910136 0x1dcc55d80b10f32)) (q (w 0x12c404d8041005e 0x5c0048089024e 0x1664f58ca6805f 0x122043c2cf0ee9) (w 0x24401780871862 0x238204dc02f1006 0xd54047883b09fe 0x27745718871005a))) (q (q (w 0xf4404287570d0e 0x12bc1f980830f46 0xba4007853f18ba 0x66c01780870092) (w 0x2440da86590082 0x2400b80890136 0x1dca007c02f1006 0xbc0078123059e)) (q (w 0x5e4f5890c801f 0x369c29f86211bed 0xbe03086ac805b 0x126045803100e9) (w 0x2782030c8671839 0x16c35440758b02 0x1bd4637870480b7 0x1c6a041c0090e12)))))) (q (q (q (q (q (w 0x2160418009091a 0x16ac5c582d705d1 0x21404180878582 0x21604185ab01c2) (w 0x18ea044c3090e09 0x2cc02d80890036 0x16e0428009001e 0x2ce2042c00901f1)) (q (w 0x12c41164089814e 0xcdc00486f5024e 0x20b40638089016e 0x3c38f805b010a) (w 0x65c06640858012 0x21402d863b0e12 0x29c05486fc8113 0x1c2a047c6f9024e))) (q (q (w 0x1be4062808f004e 0x23e00487090e6a 0x29c05b856d0ebd 0x49c25881970e86) (w 0x2242a0808f010a 0x1d7a048c00f00b6 0x1d0c0b9844f1572 0x2b3c3ef409b8a82)) (q (w 0x79c00f409f8c0e 0x2dc59d82b9013e 0x1b543b487890136 0x13d40478091010e) (w 0x21402d800f098e 0x179200fc0890a82 0xae004802b0036 0x21607881ed0569)))) (q (q (q (w 0x122043c01b0d35 0x6c3658da5186a 0x7c015863b0a82 0x3c00480b300b6) (w 0x21c00d802e8093 0x7c01580490c76 0x7e004800f0166 0x9402981511611)) (q (w 0xd5c58b402b8972 0x38c07b802f8872 0xb0400b82e88093 0x7c25c81270102) (w 0x13cc14a4017801e 0x104c145835103c6 0x14d407e801d12fe 0x2cc4c0802b0972))) (q (q (w 0x5c022405b8012 0x7c25c812700b6 0x2459c4017801e 0xb0402c82e8808b) (w 0xac05b8451008a 0x2cc00f898100b6 0x1160048017001e 0x11438480d10e3d)) (q (w 0x2c5a022c009002e 0x22241aa88f106be 0xac19b80b680b3 0x21e00480b31302) (w 0x24640f1840d0515 0x307427085810052 0x2dc22882c1173e 0x2405989810056))))) (q (q (q (q (w 0x7c00784b91076 0x16652480588113 0x12e40448075114d 0x2cc4c0802b016e) (w 0xb04004800f003e 0x5c007801f010e 0xb7c108804e80eb 0xaf415c808505ba)) (q (w 0x16441d827b1676 0xbcc17485410e86 0x1c7c36a87690f12 0x200c03a875f0e12) (w 0xac05b84b9008a 0x240598981002e 0xa200bc00f003e 0x12e46bf8a9903fa))) (q (q (w 0x49c02d80808053 0xae00f800f0972 0x31cc42881fb1761 0x1260248045825e) (w 0x16ec024891f1531 0x66c25c81b508a2 0x112024c0290082 0x66c00481e91162)) (q (w 0x12e40938029002e 0xca022c00f003e 0x4bc21a80f306ce 0x2b446b981e303c2) (w 0x240598981008a 0x49c01480170336 0xce007801f0972 0x2405980491301)))) (q (q (q (w 0x340ad84b9024e 0xac00f800f002e 0x36c209801c808b 0xadc097813101e6) (w 0x1ffc0da85bb0066 0x26040ad802b008a 0x340cd80090166 0x12e40938029002e)) (q (w 0xba200ec00f003e 0x2405989810036 0x3c00f8803002e 0xcfc389400f803a) (w 0x112a00bc7210e36 0x224a00dc44f06ae 0x28c200ec77704be 0x3154174800f0012))) (q (q (w 0x2dca00fc083001e 0xc00e4029801e 0x2401489e50b5e 0x2d4a001c01f001e) (w 0x2794305401d840e 0x7e004800f0e32 0x3c3538cf512b1 0x1f52014c0090166)) (q (w 0x250a015c2e9001e 0x10e41aa81b901c6 0xd5c1af80b7006a 0x214c0ce82030bae) (w 0x139c65a8835138e 0x12b45e483d7186a 0x22c01080b91456 0x31c06b877b10da))))))) (q (q (q (q (q (q (w 0x3044381886d0ef6 0x240158bd30a76 0xa400f8003001e 0xc02a802a8007) (w 0x90c5c54003801e 0x3c29d82aa803f 0x154004802b0006 0x1ba2001c02b001e)) (q (w 0x86001800f859e 0x8601080031a45 0x3032014c9590d4d 0x1bb429a802b8006) (w 0x276c09340338006 0x237420286f308f2 0x5cc0f586e70d9a 0x840638aa71782))) (q (q (w 0x1bca01ac0030de2 0x12e409386e71572 0x31c00486df006a 0xcc00186f10042) (w 0x864ac86ea8013 0x4b400480031a0a 0x204c51740098006 0x2454940338dc6)) (q (w 0xb54001c02b0006 0xae19380028013 0xa01ac2850005 0x87c0014045861a) (w 0x13e3c780028093 0xa02cc3130005 0xbac001405b8656 0x206172800280eb)))) (q (q (q (w 0xa041c2e70005 0x25cc0014085956a 0x2266a78002810f 0xa047cbf10005) (w 0x3184001409196ce 0x27e66a80028137 0xa054c6b10005 0x14400140b19bfe)) (q (w 0x4e00480128007 0x1dca004c009007d 0x204c22886ad01fe 0x1e2201fc0b7148a) (w 0x2652028c75f0b46 0x1c4a059c0b704f6 0x1b9a05ac6df1366 0x1d0a05cc6f3017e))) (q (q (w 0x2ee6378bef1806 0x2fe13e82b9055d 0x1d5c326806d1295 0x14fc1f986a50d12) (w 0x247402c82e918ba 0x225428a8bcb1292 0x1dc413b84bd0136 0x7e160801e8187)) (q (w 0x11fc2fe8301139d 0x62c05f8141047e 0x160c00f87570312 0x14fc36487630eea) (w 0x40c169861e803f 0x38c3358dc70606 0x2684326827b016e 0x1b43db8bf70566))))) (q (q (q (q (w 0x7c0348249048a 0x1c5c5f582c103ee 0x317429f8a490ee6 0x12f404d80c305d2) (w 0x3c03b802b04ee 0xfcc25540bf8ee2 0xac6d340c387ae 0x5405f80c5859e)) (q (w 0x1c5c61e8772817f 0x91400f40c78056 0x1a94063825b05d2 0x7e3b9802b0e2e) (w 0xbc452c83f71481 0x11444a85150c46 0x1c5c3b982c1003e 0x17fc05f81e3097a))) (q (q (w 0x1dc400782cf0056 0x3e00a80c5002a 0xfcc1e888590ead 0x263c034806d0c9a) (w 0x4cc26c87750e76 0x1a9200fc2cf001e 0x274015801f184a 0x225200fc0150056)) (q (w 0x3c2ff84bd00ea 0x3e1b98015003e 0x1c6400fc86d1925 0x1d6038853b048a) (w 0x220c594409d8056 0x3bc33680b70032 0x14ec608818b01ca 0x12fc007809d00e2)))) (q (q (q (w 0x1baa014cac50052 0x1ab2014c029008e 0xac34d8047832e 0xc2435440718052) (w 0x270434d407180e2 0x136401580a4813b 0xbfa052c029002a 0x1e82052c0a5002a)) (q (w 0x239c615835b07da 0xac02180190f56 0x3c0b983690052 0x12d405e40bf814a) (w 0x29c05f80c5802a 0x294038800f0052 0x1c6c29a8710814f 0x7433f40bf8056))) (q (q (w 0x190c05a8c35133a 0x22c28a818b00da 0x3c014802b017e 0x29c05b80ef014a) (w 0x314038401d80e2 0xaca05ac01d014a 0x2fe43f82e90492 0xd54022858d172d)) (q (w 0x1e8c61a899d0c5e 0x1b40cb85150caa 0x2d4045892900d2 0x29405380b7003a) (w 0x76007802900e2 0x237423c80850ba1 0x1bb428a86e71026 0x2940b980290612)))))) (q (q (q (q (q (w 0x7600e8bc1001e 0xa63578bc705d1 0xac39081350e1d 0x2b4c5c54045803a) (w 0x4fc23f89cf05fa 0x1d1435e87390e6e 0x62c0768189066a 0x17942ec8541199e)) (q (w 0xa2022c01d008a 0x1a7c2a0800f003a 0x1e143a24029808a 0x116014801d00f2) (w 0x114122802b0389 0x1362014c02900f2 0xa4357869f178e 0x1c6a014c01d001e))) (q (q (w 0x541748535017a 0x6405f8042808b 0x66034800f0052 0x11601580450051) (w 0xafc07288ef0025 0x2bc39087610f12 0x19ca009c6d90ed6 0x21fc0c580e5004e)) (q (w 0x4c5f187ab0086 0x1141b48173089e 0x1d9c007801d0052 0x3c05680188027) (w 0x1e2200cc0690052 0x1c7a013c721196e 0x1d7a021c7131932 0xe442384071996e)))) (q (q (q (w 0x1b403480c307a2 0x1b461e8c0880db 0x9c0218071080a 0x17941228019016e) (w 0xa402280150026 0x3702009c02b003a 0x665908a6503fe 0x2dc07780750315)) (q (w 0xa400984bf0032 0x3072009c02b001e 0x113c43386ad0f86 0x7400781730056) (w 0x1ab2013c0130052 0x1a8400e86af1932 0x4e00986a3004e 0x1b8c2a087850de5))) (q (q (w 0x2e2013c01d0026 0x4c0138bc102e6 0x6a007c00f003a 0x128c5178a7101c6) (w 0xe6c044401387b6 0x7602187208037 0x302013c02b0211 0x3c013832f11ee)) (q (w 0x3c25a8240804f 0x262014c02b002a 0xe444bc404380b2 0x101400a83f3079a) (w 0x1f45ee80411bde 0x3bc2f280550086 0x9c3658cdd025a 0x1040148def080a))))) (q (q (q (q (w 0xac007802d001e 0x1540218060804f 0x1ab422887c305d2 0x1040148cdd002a) (w 0x9c03b8027001e 0x28f2007c02b002a 0x16c007401584be 0x3c25c8b18801f)) (q (w 0x14c0548100804f 0x27ac40240298972 0x3c0018029005b 0xb2021cd851192) (w 0x36144648043004a 0xba016c00f0006 0xbe05b800f0972 0x232440289eb0511))) (q (q (w 0x289437740439b0a 0x21c048800703e2 0x1f9402184b9005e 0x3c01680b70afa) (w 0x14344318b06805b 0x15bc041891d1472 0x22742e88baf0b0e 0x8240ac89e70162)) (q (w 0xa2021c00f0a2a 0x39c39b4029804a 0x132022c4a30cca 0x15c34b4061801e) (w 0x18462e80450cb6 0xb402180b70afa 0x1fb4387402d9b0a 0x15e331869b0dbe)))) (q (q (q (w 0x198a036c9eb0499 0x2da038c70f0942 0xafc371406d80da 0x1b403840758cca) (w 0x2492036cd85016e 0x5ac1a8800709ce 0x296c25c809b0ff6 0x23243f2802f00da)) (q (w 0x15f405b8981005a 0x28d2003c00f0052 0x3c4c089270946 0x196c15f86968053) (w 0x15e6c28056805f 0x17e2036c0e50355 0x1b603686f31226 0x21a2038cc5d0946))) (q (q (w 0x1c433286e3179e 0x6aa038cc5d168a 0x128c2fc8593057e 0x31740388075005e) (w 0xb400380571b0a 0x1bcc0b486e6800f 0xbe60883c6805b 0x11201dc03b0bd9)) (q (w 0x304401780b70afa 0xba022cd85000e 0x1684357402f800e 0x15f401d86ac80e3) (w 0x11432d8697005e 0x16c0038c1100ae 0x198c4978716800f 0x1c007811b005f))))))))) (q (q (q (q (q (q (q (w 0x560078003002a 0x198c38d8b490e25 0x2c5a01dc0b70d36 0x17ec1af8a2d0252) (w 0x12e44a3883b0122 0x2fec3ec4045801e 0x15e376866f0f02 0x3a203ac0b713d6)) (q (w 0x24402788e306da 0x12e402280870036 0x232403a4045801e 0x5400380450076) (w 0x1c5c5f6871e802b 0x23244f586630dbe 0x443f5403b816e 0x145447087f70222))) (q (q (w 0x1d60408a008023 0x441f7888905e2 0x39a008c045001e 0x1c5c38980778a7e) (w 0x1bc2040c69b0cc6 0xbdc52082551342 0x11c34b40838a2a 0x193403b864a808f)) (q (w 0x290203bc08307e6 0x1dc339863707e6 0x145404080471346 0x44464857d016e) (w 0x560038045002a 0x198c36f80e50271 0x5cc22783690d36 0x232400189eb00ef)))) (q (q (q (w 0xba041c00f000e 0xc04188c913d6 0x1dc003402f801e 0x222403a80dc80ef) (w 0x2e6c4dc4075801e 0xbc0b98075002a 0x3c0178105000e 0x1b7a017c015000e)) (q (w 0x4da041c69b0292 0x21641f845910f2 0x197c3768d830de1 0x1f9404180850113) (w 0x232400a857d016e 0x15a042c007005e 0xbc05b80850076 0x1c2be80828077))) (q (q (w 0x192a02bc02f0fca 0x95c47180e7186a 0x18c22c8137013e 0x39a031c9a30116) (w 0x197c37386eb0a76 0x1bc033406380c6 0x5402b80630107 0x232401d857d016e)) (q (w 0xee0078007005e 0x116409b84690d55 0x39c373405797a6 0x19c5e980570cbe) (w 0x545e980b70102 0x566c2802f0076 0xbe22c8a671991 0xbe0178d2b07fd))))) (q (q (q (q (w 0x14ec33680730dd5 0x15e0378b448077 0x1c62031c5a30e25 0x18c174853b0096) (w 0x1c8438f8077016e 0x3c36f80e5002a 0x380a025c69b0cc6 0x12c38b80638a7e)) (q (w 0x252025c0150e42 0x222033c00f0236 0x20ec57d402f805e 0x13e007804f162e) (w 0x1bbc01a81ff11c5 0x141b6897f0f52 0x26c5248005809e 0x12e400d802f006b))) (q (q (w 0x19c04a800f000e 0xbe0258007002a 0x19b437580ab0f61 0x14ec007811b06d2) (w 0x12e400d803480cf 0x2f4033857d0076 0x1c01785d90a6a 0x2f12003c00f0096)) (q (w 0x3c00a800700e2 0xba426182b2800f 0x232400a8167005f 0xd600a806d000e) (w 0x1ba433580e500e5 0x1c02580350a7e 0x274c00780a0800f 0x361400a8007006b)))) (q (q (q (w 0x25a003c02b00b6 0xee3c380158946 0x3562016c02d0dc5 0x18d2025c0290946) (w 0x26077800f0012 0x18c390406784a2 0x2da036c71700c7 0x2604387801318a6)) (q (w 0x5a009c6df001e 0x4e38d8013008a 0xdc1aa8049117d 0x94054881f004e) (w 0x12a00bc00f0972 0x114007898101de 0x1140198017016e 0x3bc0144027802e))) (q (q (w 0x2dc01386ed0fba 0x3c4c08045002e 0x38c00a84b4802f 0x3c029811b0006) (w 0x12d46378050802b 0x5405c8013002e 0x9e0078981002e 0x1f7407780bd0051)) (q (w 0x2dc01386ed1992 0x26040098017002a 0x38c0324013801e 0x2cdc0a283570316) (w 0x1ea00acb470e1e 0x138c0038015155a 0x1e4c007871703de 0x2444232872e802b)))))) (q (q (q (q (q (w 0x5405b8451002f 0x1b7c38f871305d2 0x2ea00ac0130f26 0x8c035402784be) (w 0x133c3d183570f56 0x2534128865500d2 0x3c003877317de 0x9c03d84b118de)) (q (w 0x1e4c007825f000e 0x19a011c0150026 0x31bc12f877317de 0x4c3c98023016e) (w 0x2ea42a54023802a 0x250433d402784be 0x1c007806b011a 0x125c23585e08053))) (q (q (w 0x242c3d180291026 0x452014c18b00d2 0x83c12780691756 0x3c59681211856) (w 0x8f2019c0e3000e 0xf8c1f0872f08f6 0xcc05b8813175a 0x388c27180270052)) (q (w 0x8c37386e90de2 0x1e4c007801504be 0x5604e85b30026 0x1dbc05b80091251) (w 0x3c35480030dda 0x1dcc02882ce8007 0x59c0368c6f0013 0x4c00180150f26)))) (q (q (q (w 0x3c022804c8007 0xba407783468027 0x1c3c02180b716be 0x1c5c29f87130dbe) (w 0xb3a00ac0030026 0x4405b8451002e 0x1c7c38b8713002a 0x5600180130dbe)) (q (w 0x3bc1678359068d 0x1bc43b9875f0e86 0x5e0098043016e 0x2dc24f846d007d) (w 0x136437186e90086 0x5c0cb86e70dc6 0x35c432a40178026 0x28a011c25504ba))) (q (q (w 0x94432a806907e6 0x2fbc29f8023129a 0x1742011c5150ee6 0x145433d80591b96) (w 0x4440986e71362 0x5400b8023032e 0x1a6a008c0030026 0x460018011008e)) (q (w 0xea009cc5d0f91 0x2a6200ac0b701de 0x2c13d84e71626 0x2854221816b0afe) (w 0x9405480e3162e 0x3c25c809b00a6 0x3bc25185208017 0x44001800b016e))))) (q (q (q (q (w 0x12005c011005a 0x2c00c8a490036 0xc00784b90136 0x157456c8aec800b) (w 0xf400084ce8017 0x112c4958357142a 0x2cb427a87ab06aa 0x2a000c00f000e)) (q (w 0x38c596886304da 0x344400780070946 0x1562005c2c10f96 0x2dbc0008517071a) (w 0x3b459688630016 0x128c68880e301d6 0x344c04b87cb00f2 0x1c00780390986))) (q (q (w 0x388c62e80090582 0x24c379400198ba 0x400a40098dce 0xc62e80130012) (w 0x72a000c0050022 0x4845248be306ae 0x1c160802f01c6 0x344c02885d9001e)) (q (w 0x2852004c4c30be2 0x371c18181150fde 0x62c326806907e6 0x14fc00780071346) (w 0x4841a789908017 0x1c174800b01c6 0xc0368009001e 0x600080050022)))) (q (q (q (w 0x125c069807f0ec1 0x1442f880ef0582 0x405b806d1066 0x4401a8011000a) (w 0x2b7427487a88003 0x37dc25a834706ae 0x21c6d2824116a6 0x12e402280610122)) (q (w 0x104077800f001a 0x3c15d40038002 0x160f7859d0a7e 0x9643a58227058d) (w 0x1622884e3000a 0x2628a80310ba1 0x1c5400180051b4d 0x12a402084f50d72))) (q (q (w 0x337402c80090482 0x409681a90002 0x26046c786a48007 0x2412080030d36) (w 0x3c66e80590952 0xe0008041025a 0x90429a8b4d1bed 0x4254800300fa)) (q (w 0x264168b4c800b 0x371c524884b009d 0x146fb800907e6 0x1b2c00784b90952) (w 0x16000800300fa 0x400280631b4d 0x15c00081a90006 0x32aa000c00f0006))))))) (q (q (q (w 0x1162001c001107e 0x441f80030ae6 0xe000883f0326 0x43a002c0010469) (w 0x2667b811d0166 0x2e00080051686 0x34fc047826d138d 0x1eac22e8a0500ea)) (q (w 0x26f4003801902e6 0xc000800b001e 0x14ec122801e8007 0x1e077818b1c46) (w 0x140048003016e 0x14ec0c940038002 0xe00080030dd6 0x400183d91685))) (q (q (w 0xba429d805c800b 0x140b9844f07b2 0x72002c0010006 0xf6400280b7000e) (w 0xf6401080010006 0x17a001c0010006 0x16001800117a6 0x2f4c002800905d1)) (q (w 0x2f4c0c980030002 0x3c04180030002 0x451340038002 0x402a82e90006) (w 0x15805b0006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h23 h48 h59 h91 h95 h97 h109 h112 h114 h124 h136
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1007 82),(R Z2063 u112 112),Z3412⟩,⟨Z333,Z1260,(R u48 Z2333 48),Z3947⟩,⟨(R Z559 u91 91),Z1515,Z2733,Z4059⟩,⟨Z724,(R u98 Z1829 98),Z2965,(R Z4163 u124 124)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1070 u87 87),(R u98 Z2151 98),Z3641⟩,⟨Z392,(R u82 Z1325 82),(R u63 Z2401 63),Z3970⟩,⟨Z606,Z1546,Z2794,Z4078⟩,⟨Z783,(R (R Z1903 u97 97) u109 109),(R u63 Z3126 63),Z783⟩⟩,⟨⟨(R u65 Z221 65),(R u23 Z1135 23),Z2205,Z3902⟩,⟨(R u65 Z443 65),Z1401,(R u34 (R u18 Z2551 18) 34),Z3995⟩,⟨Z633,Z1649,(R u63 (R u23 Z2826 23) 63),Z4111⟩,⟨Z815,(R Z1983 u167 167),(R Z3201 u190 190),Z815⟩⟩,⟨⟨Z288,(R u23 Z1192 23),(R (R Z2270 u112 112) u124 124),Z3924⟩,⟨(R Z510 u66 66),(R (R Z1471 u31 31) u157 157),Z2647,(R Z4036 u91 91)⟩,⟨(R Z694 u142 142),Z1779,Z2912,(R Z4132 u109 109)⟩,⟨(R u82 Z906 82),(R u48 Z2025 48),(R u63 Z3265 63),(R u82 Z906 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1011 82),Z2093,Z3493⟩,⟨(R Z347 u87 87),Z1280,Z2375,Z3955⟩,⟨Z584,Z1530,(R (R Z2748 u119 119) u125 125),(R Z4063 u124 124)⟩,⟨(R (R Z748 u31 31) u143 143),(R u98 Z1839 98),Z2998,(R Z4167 u124 124)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1103 82),(R u98 Z2158 98),Z3756⟩,⟨Z400,(R u82 Z1332 82),(R (R u48 Z2458 48) u176 176),Z3977⟩,⟨Z613,(R u127 (R u95 Z1589 95) 127),(R Z2802 u114 114),Z4091⟩,⟨(R u48 Z787 48),(R u98 Z1937 98),(R u63 Z3136 63),(R u48 Z787 48)⟩⟩,⟨⟨(R u65 Z231 65),(R u23 Z1148 23),(R (R Z2219 u111 111) u123 123),Z3907⟩,⟨(R u65 Z450 65),Z1413,Z2613,Z4005⟩,⟨Z645,(R u34 (R u1 Z1668 1) 34),(R Z2883 u184 184),Z4116⟩,⟨(R u18 (R u1 Z833 1) 18),Z1991,Z3223,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z300,Z1225,Z2284,(R Z3930 u109 109)⟩,⟨Z522,Z1478,Z2683,(R Z4044 u91 91)⟩,⟨Z705,Z1789,(R (R Z2934 u59 59) u185 185),(R Z4149 u124 124)⟩,⟨Z917,Z2034,(R u63 Z3269 63),Z917⟩⟩⟩,⟨⟨⟨Z88,(R u23 Z1025 23),(R (R Z2111 u97 97) u109 109),Z3553⟩,⟨Z353,(R Z1287 u91 91),(R u63 (R u48 Z2385 48) 63),(R Z3959 u124 124)⟩,⟨Z593,Z1535,Z2753,Z4068⟩,⟨(R u95 Z758 95),Z1852,(R (R Z3013 u114 114) u124 124),(R u95 Z758 95)⟩⟩,⟨⟨Z176,(R u82 Z1113 82),Z2166,Z3848⟩,⟨Z404,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2488,(R Z3983 u91 91)⟩,⟨Z617,(R (R Z1628 u31 31) u160 160),(R u63 Z2811 63),(R Z4099 u124 124)⟩,⟨Z794,(R u98 Z1944 98),(R u63 Z3140 63),Z794⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R u23 Z1154 23) u31 31) u151 151),(R u48 Z2229 48),Z3914⟩,⟨(R Z484 u2 2),(R (R Z1443 u91 91) u124 124),Z2623,Z4010⟩,⟨Z656,(R u98 Z1736 98),Z2901,Z4121⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2008 u111 111) u119 119),(R (R Z3227 u125 125) u128 128),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u23 Z310 23),(R Z1229 u87 87),(R Z2297 u173 173),Z3937⟩,⟨Z532,Z1503,(R (R Z2697 u114 114) u124 124),(R (R Z4048 u91 91) u124 124)⟩,⟨Z715,(R Z1794 u97 97),Z2947,Z4155⟩,⟨Z953,Z2044,(R u63 Z3273 63),Z953⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1057,(R u34 Z2119 34),Z3632⟩,⟨Z383,(R u82 Z1316 82),(R u63 Z2394 63),Z3965⟩,⟨Z600,Z1540,Z2783,Z4074⟩,⟨(R Z772 u111 111),Z1888,(R (R Z3093 u59 59) u188 188),(R Z772 u111 111)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1120 82),(R (R Z2195 u59 59) u171 171),Z3896⟩,⟨(R u65 Z434 65),Z1395,Z2525,Z3987⟩,⟨Z621,(R u95 Z1633 95),(R u63 Z2820 63),Z4106⟩,⟨Z804,Z1955,Z3187,Z804⟩⟩,⟨⟨Z277,(R u23 Z1186 23),(R u48 Z2240 48),Z3918⟩,⟨Z497,Z1466,(R Z2643 u119 119),Z4015⟩,⟨(R Z668 u109 109),Z1763,(R Z2908 u119 119),(R Z4128 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 Z2016 48),(R u63 Z3238 63),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u23 Z320 23),(R Z1233 u87 87),Z2329,Z3942⟩,⟨Z545,Z1510,(R Z2722 u181 181),Z4053⟩,⟨Z720,(R u34 Z1815 34),(R (R Z2960 u123 123) u125 125),Z4159⟩,⟨(R u82 Z997 82),(R Z2058 u112 112),Z3324,(R u82 Z997 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1008 82),Z2064,Z3417⟩,⟨Z335,Z1267,Z2339,Z3949⟩,⟨(R Z562 u91 91),Z1516,Z2736,Z4060⟩,⟨Z729,(R u98 Z1836 98),Z2966,Z4164⟩⟩,⟨⟨(R u65 Z127 65),(R Z1072 u87 87),(R u98 Z2152 98),Z3642⟩,⟨Z395,(R u82 Z1328 82),(R u63 Z2402 63),(R Z3971 u109 109)⟩,⟨Z607,Z1548,Z2795,Z4079⟩,⟨(R u48 Z784 48),Z1905,(R u63 Z3127 63),(R u48 Z784 48)⟩⟩,⟨⟨(R u65 Z225 65),(R u23 Z1136 23),Z2211,Z3903⟩,⟨(R u65 Z446 65),Z1403,(R u34 (R u18 Z2557 18) 34),Z3996⟩,⟨Z634,(R Z1658 u128 128),Z2865,(R Z4112 u124 124)⟩,⟨Z817,(R Z1984 u167 167),Z3220,Z817⟩⟩,⟨⟨Z293,Z1222,(R (R Z2275 u112 112) u124 124),Z3925⟩,⟨Z512,(R (R Z1473 u31 31) u157 157),Z2652,(R Z4038 u91 91)⟩,⟨Z702,Z1780,Z2919,Z4141⟩,⟨(R u82 Z907 82),(R u48 Z2028 48),(R u63 Z3266 63),(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1012 82),Z2094,Z3495⟩,⟨(R Z350 u87 87),(R Z1282 u91 91),(R (R Z2376 u109 109) u112 112),Z3956⟩,⟨(R Z588 u140 140),Z1532,(R Z2749 u119 119),Z4064⟩,⟨(R (R Z749 u31 31) u143 143),(R u98 Z1840 98),Z3001,(R (R Z749 u31 31) u143 143)⟩⟩,⟨⟨Z139,(R u82 Z1107 82),(R u98 Z2160 98),Z3765⟩,⟨Z401,(R u82 Z1334 82),(R (R u48 Z2459 48) u176 176),Z3978⟩,⟨Z614,(R u127 (R u95 Z1595 95) 127),(R Z2804 u114 114),Z4093⟩,⟨(R u48 Z790 48),(R u98 Z1938 98),(R u63 Z3137 63),(R u48 Z790 48)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R u23 Z1150 23) u31 31) u151 151),(R (R Z2221 u111 111) u123 123),(R Z3908 u109 109)⟩,⟨(R u65 Z452 65),Z1432,(R (R Z2615 u59 59) u179 179),Z4006⟩,⟨Z646,(R u34 (R u1 Z1669 1) 34),(R Z2884 u184 184),Z4118⟩,⟨(R u18 (R u1 Z836 1) 18),Z1997,(R (R Z3224 u125 125) u128 128),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z302,Z1226,Z2286,Z3934⟩,⟨Z524,(R u95 Z1487 95),Z2692,(R Z4045 u91 91)⟩,⟨Z706,Z1790,(R (R Z2935 u59 59) u185 185),Z4151⟩,⟨(R u23 Z922 23),Z2040,(R u63 (R u48 Z3270 48) 63),(R u23 Z922 23)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u23 Z1037 23),(R (R Z2112 u97 97) u109 109),Z3559⟩,⟨Z362,(R u18 Z1290 18),(R u63 (R u48 Z2388 48) 63),Z3960⟩,⟨Z594,Z1536,Z2755,(R Z4069 u109 109)⟩,⟨(R u95 Z762 95),Z1866,(R (R Z3015 u114 114) u124 124),(R u95 Z762 95)⟩⟩,⟨⟨Z184,(R u82 Z1114 82),Z2170,Z3854⟩,⟨Z405,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2499,(R Z3984 u91 91)⟩,⟨Z618,(R (R Z1629 u31 31) u160 160),(R u63 Z2814 63),Z4101⟩,⟨(R u48 Z795 48),(R u98 Z1948 98),Z3177,(R u48 Z795 48)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R u23 Z1155 23) u31 31) u151 151),(R u48 Z2230 48),Z3915⟩,⟨Z486,(R (R Z1445 u91 91) u124 124),Z2630,Z4012⟩,⟨Z658,(R u98 Z1739 98),Z2904,(R Z4122 u124 124)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3232 63),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u23 Z314 23),(R Z1230 u87 87),(R Z2299 u173 173),(R Z3938 u124 124)⟩,⟨Z539,Z1504,(R (R Z2699 u114 114) u124 124),(R Z4049 u91 91)⟩,⟨Z716,(R Z1795 u97 97),Z2948,(R Z4156 u124 124)⟩,⟨(R (R Z964 u87 87) u91 91),Z2047,(R u63 (R u48 Z3274 48) 63),(R (R Z964 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1058,(R u34 Z2137 34),Z3635⟩,⟨Z385,(R u82 Z1319 82),(R u63 Z2396 63),Z3966⟩,⟨Z601,Z1541,Z2787,Z4075⟩,⟨Z777,Z1894,(R (R Z3094 u59 59) u188 188),Z777⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1121 82),(R (R Z2196 u59 59) u171 171),Z3897⟩,⟨(R u65 Z437 65),Z1398,(R (R Z2537 u97 97) u114 114),Z3988⟩,⟨Z622,(R u95 Z1634 95),(R u63 (R u23 Z2821 23) 63),Z4108⟩,⟨Z805,Z1958,(R Z3198 u190 190),Z805⟩⟩,⟨⟨Z281,(R u23 Z1187 23),(R u48 Z2242 48),Z3919⟩,⟨Z498,Z1467,(R Z2644 u123 123),Z4016⟩,⟨(R Z669 u109 109),Z1768,(R (R Z2909 u119 119) u128 128),(R Z4129 u109 109)⟩,⟨(R u82 Z901 82),(R u48 Z2019 48),(R u63 Z3239 63),(R u82 Z901 82)⟩⟩,⟨⟨Z328,Z1235,(R u48 Z2330 48),(R Z3944 u91 91)⟩,⟨Z547,Z1512,(R Z2724 u181 181),Z4054⟩,⟨Z721,(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),(R Z4160 u124 124)⟩,⟨(R u82 Z998 82),(R Z2059 u112 112),Z3325,(R u82 Z998 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1009 82),Z2076,Z3418⟩,⟨Z341,Z1268,(R u48 Z2345 48),Z3950⟩,⟨(R Z564 u91 91),Z1528,Z2745,Z4061⟩,⟨Z735,(R u98 Z1837 98),Z2990,(R Z4165 u124 124)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1077 18),(R u98 Z2154 98),Z3691⟩,⟨Z398,(R u82 Z1329 82),(R u48 Z2444 48),Z3975⟩,⟨Z611,Z1551,Z2799,Z4081⟩,⟨Z785,(R u98 Z1932 98),(R u63 Z3128 63),Z785⟩⟩,⟨⟨(R u65 Z226 65),(R u23 Z1139 23),(R (R Z2217 u111 111) u123 123),Z3904⟩,⟨(R u65 Z447 65),Z1404,(R u34 (R u18 Z2561 18) 34),(R Z3997 u109 109)⟩,⟨Z637,(R u34 (R u1 Z1663 1) 34),Z2869,Z4113⟩,⟨Z820,Z1985,Z3221,Z820⟩⟩,⟨⟨(R Z296 u66 66),Z1223,Z2282,Z3928⟩,⟨Z518,(R u95 Z1474 95),Z2679,(R Z4039 u91 91)⟩,⟨Z703,Z1781,Z2922,Z4145⟩,⟨(R u82 Z910 82),(R u48 Z2029 48),(R u63 (R u48 Z3267 48) 63),(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1021,Z2100,Z3496⟩,⟨(R Z351 u87 87),(R Z1283 u91 91),(R (R Z2377 u109 109) u112 112),Z3957⟩,⟨(R Z590 u140 140),Z1533,(R (R Z2750 u119 119) u125 125),Z4065⟩,⟨(R (R Z750 u31 31) u143 143),(R u98 Z1841 98),Z3010,(R (R Z750 u31 31) u143 143)⟩⟩,⟨⟨Z172,(R u82 Z1108 82),(R u98 Z2161 98),Z3774⟩,⟨Z402,Z1337,(R (R u48 Z2460 48) u176 176),(R Z3979 u124 124)⟩,⟨Z615,(R u95 (R (R Z1600 u87 87) u91 91) 95),(R Z2805 u114 114),Z4095⟩,⟨(R u48 Z792 48),(R u98 Z1942 98),(R u63 Z3138 63),(R u48 Z792 48)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R u23 Z1151 23) u31 31) u151 151),(R (R Z2222 u111 111) u123 123),Z3912⟩,⟨Z455,Z1437,(R (R Z2616 u59 59) u179 179),Z4008⟩,⟨Z650,(R u34 (R Z1729 u2 2) 34),Z2897,Z4119⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2005 u111 111) u119 119),(R (R Z3225 u125 125) u128 128),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u23 Z308 23),Z1227,Z2293,Z3935⟩,⟨Z529,(R Z1498 u125 125),(R (R Z2694 u114 114) u124 124),(R Z4046 u91 91)⟩,⟨Z711,Z1791,(R (R Z2938 u59 59) u185 185),Z4153⟩,⟨(R u23 Z934 23),Z2041,(R u63 Z3271 63),(R u23 Z934 23)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u23 Z1038 23),(R (R Z2115 u97 97) u109 109),Z3560⟩,⟨Z380,(R u18 Z1297 18),(R u63 (R u48 Z2390 48) 63),Z3962⟩,⟨Z595,Z1538,Z2781,Z4071⟩,⟨(R u95 Z764 95),Z1881,(R (R Z3017 u114 114) u124 124),(R u95 Z764 95)⟩⟩,⟨⟨Z185,(R u82 Z1115 82),(R (R Z2191 u59 59) u171 171),Z3866⟩,⟨(R u1 Z414 1),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2511,Z3985⟩,⟨Z619,(R (R Z1630 u31 31) u160 160),(R u63 (R u23 Z2815 23) 63),Z4103⟩,⟨(R u48 Z796 48),(R u98 Z1949 98),Z3183,(R u48 Z796 48)⟩⟩,⟨⟨Z244,Z1182,Z2233,(R Z3916 u124 124)⟩,⟨Z489,Z1447,(R (R Z2641 u119 119) u123 123),(R Z4013 u124 124)⟩,⟨(R Z666 u109 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2906 u119 119) u128 128),Z4123⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3234 63),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z315,(R Z1231 u87 87),(R Z2300 u173 173),Z3939⟩,⟨Z542,Z1507,Z2700,Z4050⟩,⟨Z718,(R Z1796 u97 97),Z2958,Z4157⟩,⟨(R (R Z969 u87 87) u91 91),Z2053,Z3317,(R (R Z969 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1059,(R u98 Z2145 98),Z3637⟩,⟨Z387,(R u82 Z1322 82),(R u63 Z2398 63),Z3967⟩,⟨Z604,Z1542,Z2788,Z4076⟩,⟨Z780,(R (R Z1899 u97 97) u109 109),(R (R Z3096 u59 59) u188 188),Z780⟩⟩,⟨⟨Z194,Z1126,Z2198,Z3899⟩,⟨(R u65 Z440 65),Z1399,(R (R Z2538 u97 97) u114 114),Z3993⟩,⟨Z628,(R u95 Z1637 95),(R u63 Z2823 63),Z4109⟩,⟨Z808,(R Z1979 u167 167),(R Z3199 u190 190),Z808⟩⟩,⟨⟨Z282,(R u23 Z1190 23),Z2253,Z3921⟩,⟨Z504,(R (R Z1469 u31 31) u157 157),(R (R Z2645 u119 119) u123 123),(R Z4034 u91 91)⟩,⟨(R Z670 u109 109),Z1777,(R (R Z2910 u119 119) u128 128),(R Z4130 u109 109)⟩,⟨(R u82 Z902 82),(R u48 Z2020 48),(R u63 Z3244 63),(R u82 Z902 82)⟩⟩,⟨⟨Z330,Z1239,(R u48 Z2331 48),Z3945⟩,⟨Z551,Z1513,(R Z2726 u181 181),(R Z4055 u109 109)⟩,⟨Z722,(R u98 Z1827 98),(R Z2963 u125 125),Z4161⟩,⟨(R u82 Z999 82),(R Z2061 u112 112),Z3327,(R u82 Z999 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1010 82),Z2089,Z3488⟩,⟨Z344,Z1271,Z2374,(R Z3951 u109 109)⟩,⟨Z565,Z1529,(R (R Z2747 u119 119) u125 125),Z4062⟩,⟨(R (R Z747 u31 31) u143 143),(R u98 Z1838 98),Z2997,Z4166⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1083 18),(R u98 Z2157 98),Z3706⟩,⟨Z399,(R u82 Z1331 82),(R (R u48 Z2456 48) u176 176),Z3976⟩,⟨Z612,(R u127 (R u95 Z1583 95) 127),(R Z2801 u114 114),(R Z4083 u109 109)⟩,⟨(R u48 Z786 48),(R u98 Z1936 98),(R u63 Z3135 63),(R u48 Z786 48)⟩⟩,⟨⟨(R u65 Z227 65),(R u23 Z1142 23),(R Z2218 u111 111),Z3906⟩,⟨(R u65 Z449 65),Z1407,Z2594,(R Z3998 u109 109)⟩,⟨Z638,(R u34 (R u1 Z1666 1) 34),(R Z2881 u184 184),(R Z4114 u109 109)⟩,⟨(R Z826 u112 112),Z1988,Z3222,(R Z826 u112 112)⟩⟩,⟨⟨(R Z298 u66 66),Z1224,Z2283,Z3929⟩,⟨Z519,(R u95 Z1475 95),Z2680,(R (R Z4040 u91 91) u109 109)⟩,⟨Z704,Z1782,(R (R Z2933 u59 59) u185 185),Z4147⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u48 Z2031 48),(R u63 Z3268 63),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1023,Z2106,Z3524⟩,⟨(R Z352 u87 87),(R Z1285 u91 91),(R Z2381 u112 112),Z3958⟩,⟨Z592,Z1534,(R (R Z2752 u119 119) u125 125),Z4067⟩,⟨(R u95 Z756 95),Z1850,(R (R Z3012 u114 114) u124 124),(R u95 Z756 95)⟩⟩,⟨⟨Z175,(R u82 Z1109 82),(R u98 Z2163 98),Z3823⟩,⟨Z403,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R u48 Z2461 48) u176 176),Z3980⟩,⟨Z616,Z1606,(R u63 Z2808 63),Z4097⟩,⟨(R u48 Z793 48),(R u98 Z1943 98),(R u63 Z3139 63),(R u48 Z793 48)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R u23 Z1153 23) u31 31) u151 151),Z2223,Z3913⟩,⟨Z459,(R (R Z1442 u91 91) u124 124),(R (R Z2620 u59 59) u179 179),Z4009⟩,⟨Z652,(R u98 Z1735 98),Z2898,Z4120⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2006 u111 111),(R (R Z3226 u125 125) u128 128),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z309,Z1228,Z2296,Z3936⟩,⟨Z531,Z1500,(R (R Z2695 u114 114) u124 124),(R Z4047 u91 91)⟩,⟨Z714,Z1792,Z2946,Z4154⟩,⟨(R u23 Z935 23),Z2043,(R u63 (R u48 Z3272 48) 63),(R u23 Z935 23)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1048,(R (R Z2116 u97 97) u109 109),Z3613⟩,⟨Z382,(R u18 Z1303 18),(R u63 (R u48 Z2392 48) 63),(R Z3964 u91 91)⟩,⟨Z599,Z1539,Z2782,Z4073⟩,⟨(R u95 Z767 95),Z1882,(R (R Z3092 u59 59) u188 188),(R u95 Z767 95)⟩⟩,⟨⟨Z187,(R u82 Z1119 82),(R (R Z2193 u59 59) u171 171),Z3895⟩,⟨(R u1 Z423 1),Z1394,Z2513,Z3986⟩,⟨Z620,(R (R Z1631 u31 31) u160 160),(R u63 Z2817 63),(R Z4104 u109 109)⟩,⟨(R u48 Z797 48),(R u98 Z1950 98),Z3186,(R u48 Z797 48)⟩⟩,⟨⟨Z275,(R u23 Z1184 23),(R u48 Z2235 48),Z3917⟩,⟨Z492,Z1452,(R (R Z2642 u119 119) u123 123),(R Z4014 u124 124)⟩,⟨(R Z667 u109 109),Z1746,(R (R Z2907 u119 119) u128 128),(R Z4127 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2011,(R u63 Z3235 63),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u23 Z317 23),(R Z1232 u87 87),(R Z2302 u173 173),Z3940⟩,⟨Z543,Z1509,(R Z2721 u181 181),Z4051⟩,⟨Z719,(R u34 Z1810 34),(R (R Z2959 u123 123) u125 125),Z4158⟩,⟨Z970,Z2056,Z3318,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1069,(R u98 Z2148 98),Z3639⟩,⟨Z391,(R u82 Z1323 82),(R u63 Z2399 63),Z3969⟩,⟨Z605,Z1545,Z2793,(R Z4077 u124 124)⟩,⟨(R u48 Z781 48),(R (R Z1900 u97 97) u109 109),(R u63 Z3125 63),(R u48 Z781 48)⟩⟩,⟨⟨(R u1 Z205 1),(R u23 Z1133 23),Z2200,(R Z3901 u91 91)⟩,⟨(R u65 Z441 65),Z1400,(R (R Z2539 u97 97) u114 114),Z3994⟩,⟨Z631,(R u95 Z1640 95),(R u63 (R u23 Z2824 23) 63),Z4110⟩,⟨Z814,(R Z1982 u167 167),(R Z3200 u190 190),Z814⟩⟩,⟨⟨Z287,(R u23 Z1191 23),Z2258,(R Z3923 u91 91)⟩,⟨(R Z509 u66 66),(R (R Z1470 u31 31) u157 157),(R (R Z2646 u119 119) u123 123),(R Z4035 u91 91)⟩,⟨Z671,Z1778,(R Z2911 u128 128),(R (R Z4131 u109 109) u124 124)⟩,⟨(R u82 Z903 82),Z2021,(R (R u63 (R (R Z3247 u31 31) u59 59) 63) u191 191),(R u82 Z903 82)⟩⟩,⟨⟨Z331,Z1248,(R u48 Z2332 48),Z3946⟩,⟨Z556,Z1514,Z2732,Z4057⟩,⟨Z723,(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),Z4162⟩,⟨(R u82 Z1000 82),(R Z2062 u112 112),Z3328,(R u82 Z1000 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
