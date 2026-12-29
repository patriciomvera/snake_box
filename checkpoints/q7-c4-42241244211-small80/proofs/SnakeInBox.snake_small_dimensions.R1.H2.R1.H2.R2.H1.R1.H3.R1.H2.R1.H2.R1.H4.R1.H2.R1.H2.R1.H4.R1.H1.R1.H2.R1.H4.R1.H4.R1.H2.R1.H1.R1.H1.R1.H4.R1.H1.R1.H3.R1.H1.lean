import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2577744 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136351925076026) (lf 155655) (lf 155655)) (lf 100616656707719) (lf 1712209) (lf 136905574121688)) (node (node (lf 936845489248239752) (lf 131956831289446) (lf 936845489248239752) (lf 936845489248239752)) (lf 132504104607889) (lf 118761685926086) (lf 3342661)) (node (lf 84628054252200188107210772) (lf 136901614297241) (lf 14832803997) (lf 13087408144)) (node (lf 53330676293663) (lf 1026937276964864194) (lf 7315742795) (lf 11678277678))) (node (node (node (lf 4764917767) (lf 14362894422) (lf 4764917767) (lf 4764917767)) (lf 11879653513) (lf 123709085573265) (lf 3260675)) (node (lf 12013723795) (lf 8929061900174174208146) (lf 123709622509781) (lf 3244381)) (node (lf 17044376608787) (lf 12550824091) (lf 106994141370980030466244642) (lf 105563317338136)) (node (lf 106113677910169) (lf 7896134315035445444742) (lf 131956832059566) (lf 1335402))) (node (node (node (lf 110512261243017) (lf 123159127523406) (lf 110512261243017) (lf 110512261243017)) (lf 1417387) (lf 118211795902611) (lf 3490079)) (node (lf 47830836387863) (lf 1396146674501828646) (lf 9150593986187843240136) (lf 3244397)) (node (lf 102815008776331) (lf 1482909) (lf 1612345298024710182) (lf 102265050841116)) (node (lf 8265006124671624773784) (lf 15638077641) (lf 7718330451) (lf 15369355310))) (node (node (node (lf 95118293082253) (lf 15369764960) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688721) (lf 16443416787) (lf 3473719)) (node (lf 118207768879239) (lf 35737953558569) (lf 1810525) (lf 3473785)) (node (lf 88521357615255) (lf 811075) (lf 66528037642313) (lf 100066161770526)) (node (lf 1482915) (lf 6241787981) (lf 136905641320661) (lf 12214681654)))) (node (node (node (node (lf 1335431) (lf 117660629778496) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 53331750412305) (lf 1121530463204868280)) (node (node (lf 1204243) (lf 16241279082) (lf 1204243) (lf 1204243)) (lf 8855301943827497287824) (lf 118211594469526) (lf 3359055)) (node (lf 119307817394327) (lf 106115288604825) (lf 1585320401323098144) (lf 15369109520)) (node (lf 35736342732817) (lf 47834057990151) (lf 1941613) (lf 12483584058))) (node (node (node (lf 11208417415) (lf 1876163) (lf 11208417415) (lf 11208417415)) (lf 15637749897) (lf 132506252353737) (lf 3449251)) (node (lf 14161436819) (lf 7852171285) (lf 136904298930391) (lf 3473761)) (node (lf 32437673615371) (lf 12953542837) (lf 860261) (lf 117657945423896)) (node (lf 123708011454623) (lf 1646665) (lf 1657386792527724592) (lf 16241680498))) (node (node (node (lf 221195) (lf 13825294414) (lf 221195) (lf 221195)) (lf 1417357) (lf 14430134419) (lf 3326245)) (node (lf 47832446984211) (lf 101717107957911) (lf 9150593986187843141784) (lf 3441009)) (node (lf 12550627467) (lf 35737953509409) (lf 15638257863) (lf 113260167282716)) (node (lf 352291) (lf 15638012041) (lf 134706483585203) (lf 133052584837166))) (node (node (node (lf 2080514055) (lf 133055940280416) (lf 2080514055) (lf 2080514055)) (lf 106114751783085) (lf 14564368533) (lf 3375425)) (node (lf 118209782145171) (lf 66524279136281) (lf 15101305045) (lf 3219847)) (node (lf 10738720918) (lf 1859779) (lf 136904835915977) (lf 13087522846)) (node (lf 1482925) (lf 15906480331) (lf 16712114389) (lf 105565599039546)))) (node (node (node (node (lf 1597579) (lf 126456722931776) (lf 1597579) (lf 1597579)) (lf 1384489) (lf 62128917192777) (lf 16443613405)) (node (node (lf 3422773267) (lf 136355683172466) (lf 3422773267) (lf 3422773267)) (lf 133602945179827) (lf 66526963769431) (lf 3162451)) (node (lf 119309428072601) (lf 7084382990303170461848) (lf 123709890961617) (lf 133050571571216)) (node (lf 53328528744465) (lf 118211393167559) (lf 15906480301) (lf 13825064995))) (node (node (node (lf 84122371432583) (lf 1597546) (lf 84122371432583) (lf 84122371432583)) (lf 102816082665643) (lf 8855446076609906966728) (lf 3326229)) (node (lf 86321931657363) (lf 16443154611) (lf 136903762043033) (lf 3309923)) (node (lf 10671595675) (lf 1532085) (lf 1908965) (lf 10201415704)) (node (lf 106113677893777) (lf 7047094345) (lf 16175177905) (lf 102266258800686))) (node (node (node (lf 13624254603) (lf 123159664394326) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417126) (lf 1744981) (lf 3359023)) (node (lf 47832446984199) (lf 101167352135846) (lf 14832722075) (lf 3539313)) (node (lf 10805813403) (lf 1441187618644951072) (lf 127008828350631) (lf 126454307012636)) (node (lf 1400995) (lf 12175328511995280900106) (lf 1099011914909499570) (lf 12214362166))) (node (node (node (lf 3154370571) (lf 1876074) (lf 3154370571) (lf 3154370571)) (lf 132503030849705) (lf 1761367) (lf 3506497)) (node (lf 118209782145159) (lf 106115288719541) (lf 1810645) (lf 85771570872336)) (node (lf 18144022470673) (lf 1646787) (lf 136905372803241) (lf 10604027934)) (node (lf 1368103) (lf 14027432077) (lf 1693419988130267224) (lf 117660227125306)))) (node (node (node (node (lf 1105927) (lf 136352327729216) (lf 1105927) (lf 1105927)) (lf 12416524455) (lf 114912858316945) (lf 16376496348)) (node (lf 10403094675) (lf 133602945163411) (lf 53332287332377) (lf 3424599)) (node (lf 7969822186296669536392) (lf 9150449853405299277976) (lf 123709823778976) (lf 10939990040)) (node (lf 88521357631633) (lf 127007083520135) (lf 1974447) (lf 15033720928))) (node (node (node (lf 110511187370119) (lf 16241942642) (lf 110511187370119) (lf 110511187370119)) (lf 783720904639398026) (lf 47834460741651) (lf 3391773)) (node (lf 954862087519248530) (lf 1482901) (lf 136904298930377) (lf 3457383)) (node (lf 10537361547) (lf 1581237) (lf 57731273252903) (lf 86871887822876)) (node (lf 123705863905425) (lf 14564270279) (lf 1990771) (lf 113261375242286))) (node (node (node (lf 909820593553113227) (lf 14362165334) (lf 909820593553113227) (lf 909820593553113227)) (lf 35737416622125) (lf 7852499029) (lf 3309875)) (node (lf 87421443301511) (lf 100617260679318) (lf 14765670554) (lf 3252619)) (node (lf 8117288054694580748428) (lf 1597507) (lf 66528037642343) (lf 136349911810076)) (node (lf 434217) (lf 13893197963) (lf 66528306159669) (lf 123157516910646))) (node (node (node (lf 5301985311) (lf 16242221170) (lf 5301985311) (lf 5301985311)) (lf 132503030833297) (lf 1540278906820018198) (lf 3195205)) (node (lf 7896026202252887867526) (lf 106115288719513) (lf 123709890928797) (lf 100065222246416)) (node (lf 35736342749209) (lf 1745097) (lf 9150666052579048063144) (lf 131951999451166)) (node (lf 88859811084653856798556166) (lf 5436465223) (lf 136905641238745) (lf 126456320278586))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12885450816) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 53331750412365) (lf 136905574121656)) (node (node (lf 936845490254913676) (lf 133056342933606) (lf 936845490254913676) (lf 936845490254913676)) (lf 8855301943827497320616) (lf 972895731106496662) (lf 3162439)) (node (lf 84628054252200188107210760) (lf 106115288703129) (lf 14832738461) (lf 113259361976336)) (node (lf 18143888220177) (lf 1630279) (lf 7315742763) (lf 12214255651))) (node (node (node (lf 10134560903) (lf 15033172035) (lf 10134560903) (lf 10134560903)) (lf 15637815465) (lf 132506252353741) (lf 3293443)) (node (lf 14161207443) (lf 3825639475) (lf 136903762043093) (lf 3318163)) (node (lf 17044376608779) (lf 12550758555) (lf 1035953273856082082) (lf 10201096216)) (node (lf 123705863954585) (lf 8486430125394151096454) (lf 1974385) (lf 16107044899))) (node (node (node (lf 900803498022609030) (lf 13825253454) (lf 900803498022609030) (lf 900803498022609030)) (lf 1450157) (lf 16309199059) (lf 3522847)) (node (lf 47832447000599) (lf 1396146674501828630) (lf 8265118743802991411352) (lf 3342701)) (node (lf 10671579275) (lf 1417373) (lf 15638257891) (lf 105563585773596)) (node (lf 8265006124671624773776) (lf 14027399305) (lf 7718199347) (lf 126455514972206))) (node (node (node (lf 112710479126669) (lf 126458870415456) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446957) (lf 14295916693) (lf 3506487)) (node (lf 118209782161559) (lf 35737953558553) (lf 53332555767837) (lf 3506553)) (node (lf 87971601793174) (lf 1630403) (lf 66528037642281) (lf 102265185058846)) (node (lf 1417385) (lf 7315628109) (lf 136905641320629) (lf 131953610063926)))) (node (node (node (node (lf 1597575) (lf 123158187999296) (lf 1597575) (lf 1597575)) (lf 127005875298439) (lf 62127843434513) (lf 942187)) (node (node (lf 1812111379) (lf 16643981418) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 1777753) (lf 3440975)) (node (lf 101715094462601) (lf 136902151184553) (lf 1585320401323032608) (lf 126453501706256)) (node (lf 53328528777233) (lf 98530627489893313900199942) (lf 13429720636300764741676) (lf 12885426211))) (node (node (node (lf 13355901063) (lf 15435874371) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034123400) (lf 123709085524113) (lf 3482023)) (node (lf 29139004497941) (lf 12416622771) (lf 123709622509721) (lf 3490145)) (node (lf 87421711769747) (lf 12953542829) (lf 893029) (lf 123155503644696)) (node (lf 88521223381137) (lf 5436416071) (lf 1657386792259289136) (lf 16643981347))) (node (node (node (lf 614411) (lf 131955220676686) (lf 614411) (lf 614411)) (lf 1941677) (lf 133605092909203) (lf 3211559)) (node (lf 30238650327047) (lf 101717107859607) (lf 9150593986187708924056) (lf 3457393)) (node (lf 6862900449933387776138) (lf 175926222979120) (lf 15638257831) (lf 117658213859356)) (node (lf 417827) (lf 8560262142083443769480) (lf 134156727894226) (lf 136351119769646))) (node (node (node (lf 3154370577) (lf 136354475212896) (lf 3154370577) (lf 3154370577)) (lf 97318524526737) (lf 16443482325) (lf 3408193)) (node (lf 100615985488007) (lf 66524816023605) (lf 15101305037) (lf 3416479)) (node (lf 10671571094) (lf 696393) (lf 136904835915945) (lf 113260301500446)) (node (lf 1876141) (lf 13758980237) (lf 16712114357) (lf 12482797626)))) (node (node (node (node (lf 1335443) (lf 12885770304) (lf 1335443) (lf 1335443)) (lf 3825606697) (lf 53331750363153) (lf 2007277)) (node (lf 5570256915) (lf 133603213615283) (lf 53332287348761) (lf 3277139)) (node (lf 6789122479188201341064) (lf 9150449853405433594024) (lf 123709890961569) (lf 136349106503696)) (node (lf 53330676293657) (lf 113812943986823) (lf 1080994217999302828) (lf 13825761358))) (node (node (node (lf 92918464454791) (lf 16107044931) (lf 92918464454791) (lf 92918464454791)) (lf 102815948431499) (lf 8855378520966094717072) (lf 3424537)) (node (lf 99516339658901) (lf 1515701) (lf 136904298930389) (lf 3342691)) (node (lf 102814874558611) (lf 1532077) (lf 1941733) (lf 131951596797976)) (node (lf 123705863938193) (lf 7047159881) (lf 132507057856721) (lf 105564793733166))) (node (node (node (lf 11476885643) (lf 14362124374) (lf 11476885643) (lf 11476885643)) (lf 11879702699) (lf 6241820755) (lf 3457327)) (node (lf 87421443301523) (lf 101167352135830) (lf 14161633435) (lf 3277173)) (node (lf 10537361557) (lf 12953526449) (lf 15503777959) (lf 10469851164)) (node (lf 1466531) (lf 13893214411) (lf 133605831098546) (lf 13087719478))) (node (node (node (lf 5301854219) (lf 16107044965) (lf 5301854219) (lf 5301854219)) (lf 132504104607919) (lf 1540279456911474758) (lf 3522881)) (node (lf 6715326495144419672198) (lf 101717107974297) (lf 1810637) (lf 86871082516496)) (node (lf 35736342749213) (lf 1679555) (lf 132506789159081) (lf 15369224222)) (node (lf 56628540203047) (lf 15906611405) (lf 1693419988130267192) (lf 123157785346106)))) (node (node (node (node (lf 188423) (lf 13825065027) (lf 188423) (lf 188423)) (lf 11342766217) (lf 123709085573321) (lf 3162371)) (node (lf 12013707411) (lf 133603213598867) (lf 66526963769417) (lf 3473751)) (node (lf 7969822190145161576584) (lf 1531963) (lf 123709555343520) (lf 95667712540696)) (node (lf 106113677910173) (lf 127008023109831) (lf 1892559) (lf 1876131))) (node (node (node (lf 92919001391241) (lf 16643981379) (lf 92919001391241) (lf 92919001391241)) (lf 837764100167843978) (lf 12470512450370236071954) (lf 3359007)) (node (lf 1237015) (lf 2007221) (lf 123709622395033) (lf 3506535)) (node (lf 12550643867) (lf 12953428125) (lf 1612345848116297798) (lf 10940022812)) (node (lf 123708011454617) (lf 15638012103) (lf 7852679267) (lf 117659421818926))) (node (node (node (lf 24740957888523) (lf 131955757547606) (lf 24740957888523) (lf 24740957888523)) (lf 35737416622121) (lf 7852433429) (lf 3326259)) (node (lf 100615985504407) (lf 1515577) (lf 14765605018) (lf 3375481)) (node (lf 1302559) (lf 581699) (lf 62129454243913) (lf 10603487262)) (node (lf 10773348927599370633250) (lf 927853687049044106) (lf 66528305913909) (lf 12214640694))) (node (node (node (lf 1187857) (lf 16643981413) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 119311441748119) (lf 3227973)) (node (lf 7896026205551489900678) (lf 136902151184567) (lf 15101305037) (lf 102264245534736)) (node (lf 53328528793625) (lf 1876169) (lf 8855486620552901755048) (lf 133051511095326)) (node (lf 88859811120682653817520134) (lf 1504246261309063238) (lf 136905641238713) (lf 12483117114))))) (node (node (node (node (node (lf 1138823) (lf 13087801408) (lf 1138823) (lf 1138823)) (lf 127004935774343) (lf 53331750412361) (lf 136905573990584)) (node (node (lf 936845490254913672) (lf 136354877866086) (lf 936845490254913672) (lf 936845490254913672)) (lf 8855234388183685070992) (lf 118761685926038) (lf 3211591)) (node (lf 119307280507029) (lf 136902151184565) (lf 1843297) (lf 117657408552976)) (node (lf 35736342732825) (lf 56630687899719) (lf 7181459531) (lf 12215148598))) (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (lf 12416524425) (lf 123709085556881) (lf 3326211)) (node (lf 12013756563) (lf 7852171315) (lf 119311441764505) (lf 3375457)) (node (lf 32437673631771) (lf 102816351084699) (lf 1089996469384528034) (lf 13087473688)) (node (lf 106113677910161) (lf 8486466154191170060422) (lf 1657386792527921232) (lf 16107462768))) (node (node (node (lf 900812294115631238) (lf 15369617486) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686285) (lf 14295916691) (lf 3178789)) (node (lf 30238650327059) (lf 1396146674501730326) (lf 9150593986187843240088) (lf 3285391)) (node (lf 12550660251) (lf 864793395117523100) (lf 128108608643271) (lf 10469531676)) (node (lf 8265006124671490523280) (lf 15638143177) (lf 134706483716307) (lf 11677810734))) (node (node (node (lf 774704907479523466) (lf 15033253984) (lf 774704907479523466) (lf 774704907479523466)) (lf 62126769446953) (lf 14832836821) (lf 3522871)) (node (lf 100615985488019) (lf 66524816023607) (lf 53332555702301) (lf 3539321)) (node (lf 87971601793174) (lf 1663171) (lf 108807456308923179341512744) (lf 105563719991326)) (node (lf 1482921) (lf 14027432139) (lf 16443662549) (lf 133053121708086)))) (node (node (node (node (lf 1204363) (lf 12885729344) (lf 1204363) (lf 1204363)) (lf 8486322024707362447522) (lf 62128917192781) (lf 942139)) (node (node (lf 3422724115) (lf 133057014022256) (lf 3422724115) (lf 3422724115)) (lf 92487031319405306755432466) (lf 53332287348821) (lf 3457359)) (node (lf 119307280507017) (lf 136902151184537) (lf 1585320401054597152) (lf 9664544784)) (node (lf 53330676293661) (lf 98531217785703672605851654) (lf 16175177933) (lf 12886237248))) (node (node (node (lf 13356032135) (lf 15436636262) (lf 13356032135) (lf 13356032135)) (lf 1400875) (lf 132505178546321) (lf 3514795)) (node (lf 46731190542357) (lf 1482931) (lf 136903762043081) (lf 3514795)) (node (lf 87421711769739) (lf 12953542813) (lf 958565) (lf 15369175064)) (node (lf 106113677893785) (lf 7047028807) (lf 16175177961) (lf 16644333688))) (node (node (node (lf 10403029131) (lf 133054732320846) (lf 10403029131) (lf 10403029131)) (lf 1433647) (lf 16309182611) (lf 3309863)) (node (lf 47830836371463) (lf 100617327796375) (lf 14832787659) (lf 3482023)) (node (lf 51129237069845) (lf 175926222979104) (lf 15504007367) (lf 123155772080156)) (node (lf 811043) (lf 1663051) (lf 134156727894194) (lf 102266795671606))) (node (node (node (lf 5301854225) (lf 15436914790) (lf 5301854225) (lf 5301854225)) (lf 106114751783081) (lf 14832803989) (lf 3440961)) (node (lf 118208171532423) (lf 66524816023593) (lf 1843421) (lf 3383707)) (node (lf 1318945) (lf 696397) (lf 128108608430249) (lf 117658348077086)) (node (lf 1876149) (lf 14832771277) (lf 9150688575524852891828) (lf 13087752250)))) (node (node (node (node (lf 1597587) (lf 131954281152576) (lf 1597587) (lf 1597587)) (lf 7046897705) (lf 62128917192721) (lf 2007261)) (node (lf 5570453523) (lf 102816619585683) (lf 66526426882073) (lf 3342675)) (node (lf 7969714099905612644488) (lf 9150449853405433594008) (lf 123709823844560) (lf 85772107743256)) (node (lf 53330676293649) (lf 127008023060679) (lf 1974503) (lf 14362001443))) (node (node (node (lf 110510650499207) (lf 16107724912) (lf 110510650499207) (lf 110510650499207)) (lf 102816082649227) (lf 8855446076609772716176) (lf 3490073)) (node (lf 117108525703317) (lf 12416622741) (lf 123709622493337) (lf 3359079)) (node (lf 10537361555) (lf 1532061) (lf 2007269) (lf 133051108442136)) (node (lf 123708011454621) (lf 7047028745) (lf 132507057660081) (lf 11677491246))) (node (node (node (lf 13624369291) (lf 15369683030) (lf 13624369291) (lf 13624369291)) (lf 96768768688294) (lf 7852433491) (lf 3522863)) (node (lf 100615582834835) (lf 828762948696850582) (lf 14765670602) (lf 3309941)) (node (lf 121506572181645) (lf 12953526433) (lf 1044962122311188646) (lf 131951865233436)) (node (lf 1859747) (lf 113813212455051) (lf 2007157) (lf 113261912113206))) (node (node (node (lf 3154370567) (lf 16108003440) (lf 3154370567) (lf 3154370567)) (lf 106114751766673) (lf 1540279456911474710) (lf 3547567)) (node (lf 7895918115861830975622) (lf 136901614297269) (lf 1810589) (lf 10939924496)) (node (lf 53328528793629) (lf 1745091) (lf 136904835670185) (lf 126454441230366)) (node (lf 56628540137479) (lf 8707854109071898132620) (lf 1693419988130136120) (lf 12483076154)))) (node (node (node (node (lf 319495) (lf 13826023502) (lf 319495) (lf 319495)) (lf 15637749927) (lf 114912858284177) (lf 3187075)) (node (lf 14161191059) (lf 6863008549520194945170) (lf 53332287234073) (lf 3490135)) (node (lf 7969822190145161560200) (lf 3959840795) (lf 1013430876934635680) (lf 100065759117336)) (node (lf 123705863954589) (lf 118211393151111) (lf 1892527) (lf 15436374118))) (node (node (node (lf 110511187435657) (lf 16644595832) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 14430150867) (lf 3440927)) (node (lf 17044108140563) (lf 16443154581) (lf 136904298930329) (lf 3539303)) (node (lf 102815008776339) (lf 1581229) (lf 1612345848116297766) (lf 95667980976156)) (node (lf 123708011454609) (lf 13490512009) (lf 7852679251) (lf 123156980039726))) (node (node (node (lf 86321394720907) (lf 133055269191766) (lf 86321394720907) (lf 86321394720907)) (lf 35737416622097) (lf 14564368595) (lf 3359031)) (node (lf 118208171548823) (lf 35737953558581) (lf 120960373571738) (lf 3424633)) (node (lf 2080595991) (lf 614467) (lf 66527500755017) (lf 10940039198)) (node (lf 1384611) (lf 1679437) (lf 13724904574675183108148) (lf 15369420854))) (node (node (node (lf 792721505079361672) (lf 16644874360) (lf 792721505079361672) (lf 792721505079361672)) (lf 132504104607913) (lf 119311441649815) (lf 3260741)) (node (lf 7896026205551422750854) (lf 101717107875993) (lf 123709890863261) (lf 105562780467216)) (node (lf 35736342749201) (lf 1745101) (lf 9150666052578913616040) (lf 136350046027806)) (node (lf 100617059377319) (lf 14027448523) (lf 136905641107641) (lf 131953878499386))))) (node (node (node (node (node (lf 1204359) (lf 113262583201856) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 62128917192783) (lf 136904768684216)) (node (node (lf 7674638256168252833928) (lf 16107044970) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497320592) (lf 118761685827734) (lf 3342667)) (node (lf 101715631349911) (lf 136901614280857) (lf 1585320401323098192) (lf 123154966773776)) (node (lf 53328528777241) (lf 56630687948871) (lf 7181459499) (lf 12482723875))) (node (node (node (lf 13355786375) (lf 1876035) (lf 13355786375) (lf 13355786375)) (lf 15637881001) (lf 132505178579089) (lf 3350935)) (node (lf 14161240211) (lf 7852204085) (lf 123709622509769) (lf 3440993)) (node (lf 32437673615379) (lf 102816283967642) (lf 827491) (lf 113259898847256)) (node (lf 123705863954577) (lf 8486466157489704943750) (lf 1657386792527921200) (lf 16241279011))) (node (node (node (lf 1138699) (lf 126457662455886) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 16309215443) (lf 3309861)) (node (lf 47830836371475) (lf 1396146124410372118) (lf 9150562459341049888920) (lf 3375473)) (node (lf 12550627475) (lf 1581121) (lf 128108608643239) (lf 13087506460)) (node (lf 319523) (lf 14564270217) (lf 134706483716275) (lf 131953073193006))) (node (node (node (lf 918828892453707914) (lf 131956428636256) (lf 918828892453707914) (lf 918828892453707914)) (lf 62126769446929) (lf 16443449557) (lf 3350935)) (node (lf 118208171532435) (lf 66524279136297) (lf 1567303803253391388) (lf 3187075)) (node (lf 10738720922) (lf 1728707) (lf 136905372803303) (lf 10603749406)) (node (lf 1876137) (lf 14832738507) (lf 16443662517) (lf 136351656640566)))) (node (node (node (node (lf 1335435) (lf 15369502784) (lf 1335435) (lf 1335435)) (lf 8486285992611741450374) (lf 53331750395921) (lf 876603)) (node (node (lf 5570224147) (lf 136355548954736) (lf 5570224147) (lf 5570224147)) (lf 102816619602099) (lf 53332287348809) (lf 3539279)) (node (lf 119309428007063) (lf 136901614182553) (lf 12986944727638820388896) (lf 131951059927056)) (node (lf 35736342700049) (lf 98531217821732469624815622) (lf 16175177901) (lf 1597603))) (node (node (node (lf 891803995751907463) (lf 868419) (lf 891803995751907463) (lf 891803995751907463)) (lf 58827026571307) (lf 132506252353681) (lf 3547567)) (node (lf 10182981059645284720658) (lf 12148170901) (lf 119311441666201) (lf 3539297)) (node (lf 102815008792731) (lf 1581243) (lf 1876195) (lf 126454038577176)) (node (lf 123705863938201) (lf 4899528713) (lf 16175177937) (lf 100067235512366))) (node (node (node (lf 11476770955) (lf 136353267253326) (lf 11476770955) (lf 11476770955)) (lf 3288719399) (lf 8929188018558074372242) (lf 3326247)) (node (lf 47832447049751) (lf 828762948696850582) (lf 14832787611) (lf 3506545)) (node (lf 10477894764999764770828) (lf 175926222913568) (lf 15504007335) (lf 15369207836)) (node (lf 1368227) (lf 58829174317131) (lf 134156727763122) (lf 105565330604086))) (node (node (node (lf 5301985297) (lf 868453) (lf 5301985297) (lf 5301985297)) (lf 97318524493969) (lf 16443416725) (lf 3473729)) (node (lf 118209782210711) (lf 66524816023577) (lf 15101304989) (lf 83572547584016)) (node (lf 18144022470681) (lf 11953940565911115726914) (lf 136905372803273) (lf 123155906297886)) (node (lf 1026919682631073954) (lf 15906513101) (lf 2039929) (lf 113262180548666)))) (node (node (node (node (lf 873787397950750854) (lf 133053792796736) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879653543) (lf 123709085573325) (lf 1941725)) (node (lf 10134659219) (lf 133603213631667) (lf 66526963769429) (lf 3359063)) (node (lf 7969822190145161576596) (lf 9150449853405433495704) (lf 123709823844512) (lf 86871619387416)) (node (lf 88521357631641) (lf 118210990497927) (lf 1974479) (lf 14362632278))) (node (node (node (lf 92919001325703) (lf 16241279043) (lf 92919001325703) (lf 92919001325703)) (lf 837765199746654370) (lf 1728595) (lf 3522841)) (node (lf 954862087250813074) (lf 16443187381) (lf 136903762026649) (lf 3424615)) (node (lf 102814874558603) (lf 12953493661) (lf 1892455) (lf 136349643374616)) (node (lf 106113677861009) (lf 14027399367) (lf 1085497268139327664) (lf 13087653934))) (node (node (node (lf 13624500363) (lf 126458199326806) (lf 13624500363) (lf 13624500363)) (lf 1450033) (lf 6241853525) (lf 3277107)) (node (lf 118207768879251) (lf 101167352037526) (lf 120960373571738) (lf 3342709)) (node (lf 14832345237) (lf 106115221553312) (lf 1908841) (lf 133051376877596)) (node (lf 434211) (lf 13758980235) (lf 66528306159701) (lf 117659958689846))) (node (node (node (lf 5301854215) (lf 16241279077) (lf 5301854215) (lf 5301854215)) (lf 132504104607917) (lf 1540279456911376406) (lf 3178821)) (node (lf 7896026205551489900690) (lf 106115288719529) (lf 15101305045) (lf 95667175669776)) (node (lf 18144022437905) (lf 1679561) (lf 9150666052579048063176) (lf 10604068894)) (node (lf 88858040197222780681601030) (lf 1695823) (lf 1693419987324829752) (lf 15369453626)))) (node (node (node (node (lf 581639) (lf 14362001475) (lf 581639) (lf 581639)) (lf 12416589993) (lf 132506252353743) (lf 3195139)) (node (lf 10403111059) (lf 8929043885775664726162) (lf 66526963769369) (lf 3539287)) (node (lf 1269787) (lf 12550824107) (lf 1859683) (lf 102264782405656)) (node (lf 88521357598865) (lf 127008023044231) (lf 1695919) (lf 868387))) (node (node (node (lf 110512261177481) (lf 117661569302606) (lf 110512261177481) (lf 110512261177481)) (lf 7315267629) (lf 133605092925651) (lf 3473695)) (node (lf 30238650343447) (lf 1499191) (lf 136903761928345) (lf 3342697)) (node (lf 10671579283) (lf 1581213) (lf 1612345848116068390) (lf 100066027552796)) (node (lf 7084274890716363292816) (lf 14564335817) (lf 7852679219) (lf 11677769774))) (node (node (node (lf 95117487743115) (lf 136353804124246) (lf 95117487743115) (lf 95117487743115)) (lf 62126769446959) (lf 14832804051) (lf 3424567)) (node (lf 100615582834823) (lf 66524279136309) (lf 14094516378) (lf 3449251)) (node (lf 1288047087694594070) (lf 680003) (lf 66527500754985) (lf 95668115193886)) (node (lf 1417379) (lf 6241755211) (lf 16712114419) (lf 126456051843126))) (node (node (node (lf 936836693155217544) (lf 15435907174) (lf 936836693155217544) (lf 936836693155217544)) (lf 132503030800529) (lf 118211661586583) (lf 3293509)) (node (lf 1253401) (lf 136901614297257) (lf 15101304989) (lf 9664225296)) (node (lf 53328528793617) (lf 1876181) (lf 7315742819) (lf 11677319203)) (node (lf 96218610196615) (lf 114363102478534) (lf 136904835801273) (lf 133053390143546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x162a449c4470901 0x99c3d948958a56 0x97c37e489784c2 0xfea44bc8970dee) (w 0xd8429d4899880e 0x73429e489b86b6 0xefc1c0489d838e 0x2286035870a913f)) (q (w 0x18ea35ac6ed0d69 0x57c334863b8dda 0x218c2ac886a9147 0x229e3768668914b) (w 0x223c433849f0e65 0x17cc31586e09153 0x18bc33946e18d72 0x22ae36f86dc8ce7))) (q (q (w 0x1b7c36448ad8cda 0x22be2d586c98dba 0x190c2fa862f0dc9 0x22ce25783809163) (w 0x1b6a45ac6ed0ca1 0x1b7c35348b78c76 0x22ee28688b98dba 0x60428648bd8bea)) (q (w 0x23062ac85f0917f 0x1b6a461c63b0d49 0x1b742fa48c58dda 0x1bb435246dd8c52) (w 0x232635a86da918f 0x232e3bc84150de5 0x76c33f86a30c8d 0x18ac35c48cd86de)))) (q (q (q (w 0x228645087748d73 0x1972328c8a70ca1 0x1b8429e48c5918a 0x233e16d82d28dc3) (w 0x1b1a468c3e5113d 0x10741c048d38dda 0xa6416944198832 0x235e45c85f491ab)) (q (w 0x1b02321c62f0c85 0xdbc2c5867b0db2 0x1b060f982508b17 0x99c20a88af1181) (w 0x97c1a848af8ab2 0x236e05d82d291b3 0x121a46ec0d902d1 0x5f438348df81c2))) (q (q (w 0xa6c00b48e18302 0x69c0b448e383a6 0x239e077816a91cb 0x169a474c2e50581) (w 0xa72364c5f70d92 0x6a40b448eb8556 0x23be276880a91db 0x145c28c845d11a1)) (q (w 0x181a478c4db09b2 0x177c2e748f38962 0x23de25d851a91eb 0x5a47cc0dd02d1) (w 0x44a47dc8210f2e 0x1ab435548fd85fa 0x142c480c67111ff 0x1a36366868c9207))))) (q (q (q (q (w 0x21f418684bd0c11 0xd5a366c5310a6a 0x10a428d490584fa 0x18a6314865e920f) (w 0x5a32fc8c30a15 0x1fb43c481350272 0x1e3400b49098276 0x209400b478d900a)) (q (w 0x1e2400b47998f32 0x4ac09687898fda 0x13dc20d83809217 0x243628b851b09f6) (w 0xe0427d84170a31 0x243e48684bb096a 0x244627d84f70701 0x244e27983d309b5))) (q (q (w 0x23c2459c4a51165 0x18ac329491589da 0x201c2cf87b28ca7 0x246620b8380922f) (w 0x246e00880150295 0x13523cdc79b002d 0x197248ec36506ce 0x2314162491f8dda)) (q (w 0x248e45685f49243 0xb14492c91f0cd1 0x24a63168662924f 0x1862495c641058a) (w 0x2344496c5330a6a 0x24be276851909aa 0x18f434cc6df0d31 0x1a5a499c4771263)))) (q (q (q (w 0x24de36d89358dda 0x5a49cc6290c79 0x19523c2c7d30f0a 0xb9442f462f8c5e) (w 0xb6232ac8090fae 0x13cc1c0493b8412 0x1f5c24887e6927b 0x24d4352493f8fb2)) (q (w 0x18b631686409283 0x1a5a320c4b10c09 0xb944354697914e 0x1fba453c7d91016) (w 0x250e3f687f7121e 0x7ba4a2c14102cd 0xdba3cbc8550f2e 0x189c32449478cee))) (q (q (w 0xf6426d462783b6 0x252606981648c93 0x177c302494b827a 0x253e29a85cc929b) (w 0x24041a749518a5e 0x25560a2816a92a7 0xb624abc4490909 0x5aa4acc1cf03a6)) (q (w 0xd9c244495b8282 0x3bc0b4495d86c6 0x25862ef85cc92bf 0x1a224b1c13f02c9) (w 0x259635286ed8dda 0x1dcc3bc84291221 0xe04211851492cf 0x181c2f4856f1222)))))) (q (q (q (q (q (w 0x177c30049698c0a 0x25b6346863e92d7 0x7ba4b7c6b90d35 0x181430382bb0446) (w 0x74c16849718486 0x12f43668971039e 0xbe40dd83570bde 0x11b40ab80b88d9b)) (q (w 0xd8c1d241578572 0x25c604b8156874b 0x13524b9c6df0d15 0x156429f497587b2) (w 0x1e043db801692ef 0x25744ac801692f3 0x20743c9801692b3 0xabe15780b88f27))) (q (q (w 0x25ee29785350b95 0x110625284410909 0x1d42107c1cf041d 0x1d463fc8775024a) (w 0x25f629885350c05 0x25fe06a829505a5 0x1f2a4c0c62b0d95 0xc524c1c7bb0922)) (q (w 0xd4218ac31703ca 0x65c0b2431784ba 0x5aa4c3c0dd130b 0x864106498981ba) (w 0x26361ce802e9317 0xf2a287c8b90a1d 0x39c00b498f844e 0x5140b3499181da)))) (q (q (q (w 0x265624f85f49327 0xa4cbc4690171 0x1e6230dc61d0c36 0x23142fb461d827e) (w 0xb9439b48c5858a 0x73c106499985c6 0x1ebc17287b2841b 0x26760a284d89337)) (q (w 0x17d24cfc05709bd 0xba44ca49a185d2 0x143e24f850f132b 0x15024d1c0bb02d5) (w 0x68439549a583e6 0x21ac15f88a705d2 0x26a61728350934f 0x1a224d5c5590bed))) (q (q (w 0x18ac337468991a6 0x234e2ea86188c57 0x26b610b82211319 0x5aa315c62b0d95) (w 0xb943b246cb8146 0x2014172883c935f 0x24f6278893c9363 0x249416149b389aa)) (q (w 0x120a4dbc34d136b 0x26e600a88b301ae 0x1c1a469c58911a5 0x26f63b789bb80d6) (w 0x24f24dfc14709b1 0xaec30c49c18722 0x186415d85ec9387 0x271e230844e938b))))) (q (q (q (q (w 0x164a4e4c27b00f9 0x51419345b58b6a 0xd941b384de9397 0x1a463738690939b) (w 0x6a40b246778cee 0x107e20f8514939f 0x27463e3825d0e1d 0x27424e9c24d04be)) (q (w 0xba440c49d1912e 0x275e22384de93ab 0xe024ecc6df0d6d 0x24842f949db89d6) (w 0xa401684889243 0x277e232838093bb 0x5aa4f0c02d07fd 0x1bc40349e3827e))) (q (q (w 0x119c1e3838093cb 0x27a61fe851493cf 0x27ae25084a70701 0xe024f6c39d0911) (w 0x12542fa49ef8972 0xa240f1828693e3 0xa261458326850f 0x15ea4f9c2ab0621)) (q (w 0x27d63008605044e 0x83a48cc41b1231 0xb644fbc2d30432 0x1c9438c801693f3) (w 0x27ee156829c8e33 0x5a4fec59d0a45 0x10a41c041dd83ba 0x28060a1816693ff)))) (q (q (q (w 0xb62501c51f0b99 0xfb428b4a05852e 0xddc1be84c70a36 0xb6c2ab8602940f) (w 0x146446885169413 0x283614b83269417 0x145a507c24306ad 0x1862508c519077e)) (q (w 0x16bc1c08a1388ce 0x15d43004a158846 0x28660d38166942f 0xe02291c52f0a45) (w 0xe8201fc1e7007e 0x254c28443a18772 0x287620a850c9437 0x121250fc6ad0d9d))) (q (q (w 0x22cc46f4a21888e 0x288e23585ca91bf 0x252a512c44309b2 0x124c2844a278346) (w 0x180411386049453 0x12241dc84849457 0x28be4928350945b 0x1f2c4cd8a318586)) (q (w 0x1be2519c7af0f66 0x28de3d78a3580d6 0x28e60af893108e9 0x57c51dc8c30a11) (w 0x28f626a811f09c2 0x136251fc44713ae 0x52a520c4df07ce 0x57a521c0a50642))))))) (q (q (q (q (q (q (w 0xa5c2e94a458182 0x6f42128518948f 0x292e12586189493 0x136426a805507b5) (w 0xac42e485ec949b 0x2946491834c949f 0x145428b81b30865 0x1432529c37d06f2)) (q (w 0x295e23b8a559282 0x296625d84b50701 0x27fa4f7c4b313dd 0x230c28649ff8846) (w 0x2976092815e94b7 0x156424f88bb0bed 0x30424989329177 0x5c438a4a5f948a))) (q (q (w 0x67c0b44a618dde 0x1aae50f86aa94c7 0x169250fc2970b99 0x59a2adc55b0822) (w 0x4c40b34a65825e 0x58a534c19914cf 0x25941fd4a6b833e 0x24a434e49658a1a)) (q (w 0xb0a536c2c31253 0x29be0af89399272 0x169252dca5b02bd 0x24cc0af4a71880e) (w 0x1cf2539c0cf1267 0x5ec0c3875f025a 0x29de202850c94eb 0x83a53cc27b06ad)))) (q (q (q (w 0x5d439e4a7b842e 0x29fe0bd871a94fb 0xb5a540c2db14a1 0x2a161008a8385fa) (w 0x57a340c68106dd 0x29f608f813b14fa 0x243a32ec8c70cb9 0x64c52b48c78376)) (q (w 0x1ab434e4a878186 0x2a260dc851a8d3b 0x1bdc545c06d0ebd 0x1ee428b81b90346) (w 0x2a3e0b68166951b 0x19d43324a918ebe 0x2a36546871a8ccb 0x2a4e240802b0909))) (q (q (w 0x2a562d286ab0a0d 0x28ca54bc0330101 0x2a32519c7b313a2 0xb1a546c48b092a) (w 0xe8c2404a998cca 0xbfc3034a9b9526 0x2a7e20385a8953b 0x83a550c4a90a29)) (q (w 0x2a8e16882d30052 0x57a552c1a30ebd 0xfbc28a4aa7819e 0x2a9438d4aa987e6) (w 0x1a8c36a4aa580da 0x2aae1b785dd0cfe 0x11d2556c5590a75 0xb42557c6a70d32))))) (q (q (q (q (w 0x19ec1b74ab185ee 0x2ace2b386008cf7 0x266c17481bb0e35 0x19c41a64ab58f5e) (w 0x2ae62ef8618956f 0x35c53fca7f0ebd 0x1edc3c080171322 0x264649e8ab88f03)) (q (w 0x1c6a55dc21d0af5 0x38c2654abd8182 0xdba55fc4810912 0x138430c467f8cfe) (w 0x162e11f858a9583 0xd32561c8b90be1 0x35c38d4ac59336 0x2b1e245849f090a))) (q (q (w 0x19de21d867706dd 0x1eca564c14909bd 0x33c1614acb867a 0x2b1656287b2959b) (w 0x5a2567c4f10c31 0x2ab43e34ad181b6 0x22b41a64ad38f86 0x25cc35b4ad58bee)) (q (w 0x1ade3e38ad31132 0x17944b9c4f70c31 0x2b5e168899a95a7 0x2b6628c84650a35) (w 0x2b6e05280a102c9 0x226256ec9110c31 0xe6c2404adf870e 0x2b8e49b847295c3)))) (q (q (q (w 0xd42572c2ef14a1 0x5145454ae785c6 0x2bae17d860495d3 0x148a157c09b055d) (w 0x74c150452383aa 0x17b629a85ec8543 0xe9a292c1d50a49 0x74c14f43a786c6)) (q (w 0x8de0e88236853f 0x8e211dc1d10475 0xd9c227423983a2 0xe8e1b183a2889f) (w 0x164a14ec1d30539 0xd941ed45938a66 0x23461b288d087b7 0x15da2bcc5310af1))) (q (q (w 0x14c42bd45778a62 0x15f6298857c8af7 0x2742475c1d311d5 0x73c4c549d1868e) (w 0x279e29a89e69317 0x27f24e3c367138d 0xd8c1d049fd83aa 0x293e29a8a4e8743)) (q (w 0x17722b2c5290ac9 0xd6c1c745dd8a5a 0xf461ae83d0871f 0x7da146c1cb0519) (w 0xd7c21d41f7838e 0x7ee0e381fa8877 0xe320fcc1c703f1 0xd6c1c5438d86b6)))))) (q (q (q (q (q (w 0x7360e685208717 0x16d2220c0d70881 0x37c54245218a66 0x259e3b489668b6b) (w 0x282a4fdc1d313f5 0x13e45294a0b86ca 0x28562888a1494a7 0x2a1a4b4c97d12d1)) (q (w 0x188c0014a858926 0x189631280028c47 0xa30fc61f0005 0x19140ed40038c42) (w 0x76e32381da8c43 0xdba322c67906dd 0x1bac31c436f8cfa 0x18ce36f86328c73))) (q (q (w 0x18da31ac6ad0c69 0x1b9c34146378cea 0x187e374861e8c8f 0x19ea322c6e90c89) (w 0x1b1400146758db2 0xdbe362836e8007 0x19fa311c6a30c45 0x199c31846798d46)) (q (w 0x193e333864e8c63 0x189232dc6670cb5 0x73c00b46258cce 0x7860f08016839f) (w 0x5a0eac1d5002d 0x74c00b41d183a2 0x77e0ef801683a7 0x5a333c75d002d)))) (q (q (q (w 0x1ea400b467b8f3a 0x19fe3d280168cfb 0x5a341c73b002d 0x1e8400b46a38f5a) (w 0x5e37a80168d5b 0x7ba004c00903dd 0x4c0f7400f801e 0x7be3c781ee8027)) (q (w 0x73629383610399 0x148a293c8290f35 0x14bc29246c586d2 0x1b6629789fc8a4b) (w 0x75236fc461149d 0x20a40f741d586d2 0x14861f7852083df 0x19ea333c7690ccd))) (q (q (w 0x20e433e467b905a 0x19fe41a867e8cfb 0x1a8a341c7470d05 0x20c435646a3907a) (w 0x5e38080168d5b 0x297a373c4291429 0x2b8c46046e982f6 0x293423389e88dd7)) (q (w 0x110c27485cb09aa 0x1edc29187c10702 0x96012820e8deb 0x1cee007800903a5) (w 0x16823aec06d0f71 0x23323c7c423082e 0x27e22aec55d0abe 0x8e22afc0070146))))) (q (q (q (q (w 0x1e76193879b8482 0x14523d0c00d014e 0x19cc1a747a58f1e 0xd3c31585a88f53) (w 0x196631186588f5b 0x68c3d98ae50e35 0xc840a8814b0352 0x17542e980a50f96)) (q (w 0x122c2ef816d0b96 0xf5c1f285190a2a 0x148c52085cb09aa 0x136a414c4eb0f6e) (w 0x29b423a48cd87ae 0x131c0d1875f019e 0x146428a8ab50916 0xa2c14b87af0f1e))) (q (q (w 0x10dc37a84eb06fa 0x1e3e3e584470f76 0x1ee41c38a8d0dd5 0x1f0c21184170f8e) (w 0x17d449b847493d3 0x1ebc55a80cf13fb 0x68c084875f05a6 0x145424584c70222)) (q (w 0x17342ea89e90a32 0xdf43db85230f1e 0x111c3dd843709d6 0x1e3e3e586f51052) (w 0x1e3c4f4c60f0f61 0x68c263478f8f8a 0x1e9627587a4942b 0xb8c527c32f0f65)))) (q (q (q (w 0x11d434f86650586 0xa2c14b87af0186 0x1ec42ef85cd14bf 0x122c25e871b0c1e) (w 0x111c3dd878f0f4a 0x148c3e28829086e 0xb0a37ac6f50f6e 0x117c511478f8cca)) (q (w 0x173423085d28f4b 0x288e2cd87b89053 0xe0427483f71499 0x1bd451187b70f82) (w 0x1edc3e083810886 0x2a361258592950f 0x4b40b3497392e6 0x25c15c80b695c7))) (q (q (w 0x146205bc16502b2 0x13f421281598366 0x2bb607681688573 0x22b61a888ad0bed) (w 0x3c009800912f1 0xa2c21b85ce95df 0x280e1458a0295e3 0x2bce14c80e505a5)) (q (w 0x27a22a3c54705a1 0x1ee437b87c515d2 0x10941f2841709b6 0x1d72574ca8709d6) (w 0x131c22384d507a6 0x6a40dd86f70ebe 0x145428c837d1492 0x166c3ae4af589d6)))))))) (q (q (q (q (q (q (q (w 0x68c0dc875f0dee 0x14641be86f5098e 0x2a1c57484eb0a2a 0x3a407889788deb) (w 0x2bde2ea8a508ebb 0x135417783e915ba 0x1bd425584470e36 0x5b42458af50f66)) (q (w 0x1f043db85190a2a 0x2ba43e58a8709d6 0x2ba610b82d08deb 0x13523cdc79b1419) (w 0x13ac550844707ca 0x2be60608a3895eb 0x2be43af814513d1 0x1c6c0b6811f0f8a))) (q (q (w 0x145421b848b097a 0xfbc26a84db0a32 0x2bd43dd8ab907d2 0x1bd654384eb0dea) (w 0x27f2543c6730699 0xc2c57749fd8186 0xfea57ac7c1060a 0x11d2344c5a50d12)) (q (w 0x16242d24afb8186 0x5a257fc61915fb 0xba44fe4b018176 0x2c0e543869e93fb) (w 0x5a2582c1a91515 0x182c3e24b0781d6 0x2a4c04f89789613 0x135426c8055090a)))) (q (q (q (w 0xd5c12182849617 0x2a365468618850b 0x2c243e44b0d8bd2 0x1862587c6f51613) (w 0x18ac2d54b118bd2 0x2a42af4b1386a2 0x186415d85ec8abf 0x2c5e19f87b2962b)) (q (w 0x2bba58cc5e50b95 0x63450d4aef8f82 0x2c764a084729637 0x15921c7c01f071d) (w 0x3742424565842a 0x14042818380963f 0x140e58b873c8a03 0xce41ab830915dd))) (q (q (w 0xd34339868e9643 0x2c542328a128d1f 0x2c8e0c9834c9427 0x158c2d582130be5) (w 0x64c0c385028ac7 0xc241818aee8a07 0xe3e1c783fa964b 0xe261c4801b08ed)) (q (w 0x2c9e2fb82a70bb9 0x2ca62f2843f0b95 0x1732593cb270be1 0x1cc3124b2b8bce) (w 0xf7c1fd4b2d8d02 0x6c31243df87c2 0x10ea00dc3fb0096 0x2cbe2398477011e))))) (q (q (q (q (w 0x1ecc37b82811641 0x1c6c0b6818d0316 0x6c34a4b218a06 0x11cc23b808f0876) (w 0x17c42b285f4811f 0xce413d8aee8acb 0x1bdc598c33d06ae 0x5b40c6818b0f66)) (q (w 0x19d435084e69667 0xe7c070848889cf 0x1a8614083568ceb 0x12e1fd804b07a1) (w 0x1c6a1e8c3eb00fd 0x61c59987b3164a 0x38453f4b35831a 0x162a3c0c78101da))) (q (q (w 0x15642d285ab07c6 0x29fe2238b0a8b17 0xd34585c9010a11 0x2ce654386ae966f) (w 0x59259dc20b05b1 0x2ec0b6875f028a 0x23fc23a850d117e 0x6c3434b3d8d3a)) (q (w 0xabc08c404b8096 0x2cfe553875e8d0f 0x2d0606789550ebd 0x2b5a5a1c5bd08e9) (w 0x1ecc1028a5105b6 0xccc1978a4315de 0x5d430c85d50bce 0xfa44bc873d0ebe)))) (q (q (q (w 0x52409d8145028e 0x1edc26c84d5149a 0x1f1430787b107ee 0x2ec321815e95af) (w 0x260c56b87ca968b 0x17243ce4ad79612 0xf6c26983e90c32 0x1ebc14b8b3a968f)) (q (w 0x5d451c80bb019e 0x4ec0a2873d0ebe 0x25e45a384db023e 0x10dc3e2860f0f62) (w 0xa2c5194b3b889a 0x5b40d0819f0b2a 0x59c19380bb01f2 0x6045814a3382d6))) (q (q (w 0x11d419787b31336 0x1ebc519875f019e 0x52426d8057141a 0x1eec3e58b3b000a) (w 0x1f1430787b11306 0x2b5c1fb844d086e 0x235c2834ad79612 0x1754168840705b6)) (q (w 0x16542e7854f0f8e 0x2a9a46bc297148e 0x5143af81751476 0xa341634b3b823e) (w 0x17d42b182df03f2 0x193421d84550aca 0x188c34a86bf0cae 0x4841fc86250006)))))) (q (q (q (q (q (w 0x57c23a838908ee 0x199449a89811156 0x1a9435486a70c86 0x5d406785090d5e) (w 0x340238a330ebe 0x137c1ed8057000a 0x1ed446b87af1676 0x1eec3e583f70efe)) (q (w 0x2c2429b85b91306 0x13cc270860f0f62 0x1edc3e0893d0752 0x1f1456b84f50e7a) (w 0xea602b83da8713 0x2ada2b1c6150b9d 0x101c1688b3d05b6 0x1ecc3e3854f031a))) (q (q (w 0x185419785950b9a 0x159627a873d052e 0xd4232bcaaf0a11 0x67c3d9899b13a2) (w 0x1d7c0b2816d0342 0x2ec06180cf0e36 0x1a94339893508ea 0x1f1c20385070d5e)) (q (w 0x133c2b285950f5e 0x2b5c2708389086e 0x1f2c3e2860f0f62 0xe2658489830f76) (w 0x1ec42b2c60f0f89 0x1edc2918a468d2b 0x1afc53987ae8d7f 0x51439e875f02ea)))) (q (q (q (w 0xe1c26c811f0276 0x2c241c486950f86 0x230234ac7bb1306 0x22ac047847308aa) (w 0x1a9435386ed126a 0x1afe1c384070a0e 0x28ce29186150b95 0x2c241c486950f6e)) (q (w 0x266c590834c8d2b 0xcd4197873d0f66 0x2d1c02b8a0d0666 0x136c1e68adf0f8e) (w 0x1a3434f867307ee 0x10145964aaf8d36 0x142428683df09c6 0x6453e8175018e))) (q (q (w 0x5144bc873d0ebe 0x1ec455781490276 0x1ed43df87c50c1e 0x1a7c321844d0efe) (w 0x1a64353869b0d1a 0x1f0c1c3843708e6 0x260c34a8b090f96 0x1ec21efc7bb0712)) (q (w 0x1cf42b28b210666 0x1afc28487c709ea 0x1a6435383df09c2 0xe1c34a843708e6) (w 0x2c242dc83890f86 0x1eec3e5877f0f6a 0xe7c24343899306 0x1016156829e87bf))))) (q (q (q (q (w 0xe5c2434695864e 0x148c19085d28d7f 0x132c0708489073e 0x25e4526837706fa) (w 0x1542b287b1028e 0x111c53f84d909aa 0x14141fb87b71612 0xdb45934a7d8712)) (q (w 0x189c36186d7112a 0x17dc11f8213054e 0x260445585ab1182 0x141c54a86a90d4e) (w 0x197c0af423f8ab2 0x1ebc17482c2854f 0x148a32fc28b052e 0x199432f85d30b2a))) (q (q (w 0x1c6c28185090d5e 0x120424484af0176 0x28ca361c4e10f6e 0x1b0a44ac447072a) (w 0x24f444a84810916 0x111c3e587c10f6e 0x1f0c46b87ae8d87 0x173c2ea88c10a1e)) (q (w 0x61c33288ab0cbe 0x141c38d86af0d4e 0x122424584af0176 0x143e20384e10902) (w 0x2a542c0857f0d6d 0x101c3bf87bf047e 0x8fe3e387c30ab2 0x1adc344857f0f89)))) (q (q (q (w 0x25e40a489d7079a 0x1f0c2ac823f158e 0x143c1c18397072a 0x101c49e84f50e7a) (w 0x16e422386c30f8e 0x13842b287b11612 0x1f2c3e087b714fa 0xa4c2e6423f8712)) (q (w 0x29c22743898bce 0x27fc28c450f89b6 0x197e1c384728acb 0x1e8235bc43708e5) (w 0x1dfe22786c38152 0x1e8608d89710239 0x10a628a8429161d 0x1ef42768a11161d))) (q (q (w 0x2c3c3de47bf847e 0xbbc5524895847e 0x16a4368867306a2 0x1ef43e587b3112e) (w 0x2c1437b816d047e 0x235e1ed84da8da3 0x2934227800d014e 0xddc1fb87b712e3)) (q (w 0x1b42519c89506f2 0xde43df8b150b12 0x1bdc21487c70802 0x28cc25385150856) (w 0x13b411f87bd112a 0x11d2368c23f0f7a 0x225624584bb157a 0xb42519c4ed1421))))))) (q (q (q (q (q (q (w 0x25c05c4a7d852e 0x2bba04bc11b023a 0x10dc52f4aa58666 0x136c1d4832694bf) (w 0xea2557c1450753 0x2abc3af8af9023e 0x1ec4526843714be 0x1eec38d87c50c1e)) (q (w 0x10a424584a70976 0x1bd41bb83f70f6e 0x5b411f87bd0da2 0x125452f43a98f7e) (w 0x29340d18aaf0e36 0x2a2c3db86f506ee 0x1bdc3e2860f0f62 0x1f2c1fb85150856))) (q (q (w 0x8fc3de86d10dea 0x29fc3dd44298f7e 0x16a2214c6d10852 0x22ac4c085f511a6) (w 0xbbc1a8866d0cde 0x1bdc3d988970816 0x297e0b681a70352 0xcbc55a8b030f65)) (q (w 0x136c1ed8057141a 0x10dc44a8af9023e 0x5b41bb87b7149a 0x1c6c25387bb0916) (w 0x183c3d886f50976 0x1c6c52f875f0f8a 0x1f1c214848b0976 0x1bd43e583f70752)))) (q (q (q (w 0x1efc11f87bd0da2 0x8fe11f87bd09da 0x18621d4c19902cd 0xaac15044298b1a) (w 0x2b2a368c2d905ae 0x297e59a87bf831a 0x128e25684a30701 0xe021efc0f107bd)) (q (w 0xd5a256c4bf096e 0xfb444f4a8b861a 0x143c26a489f88ca 0x2abe1598aee8a1f) (w 0x136255ac30d0c0d 0x17e457f4ab7826a 0xbd43014abd8aae 0x19c0404ac78bd6))) (q (q (w 0x2bfe14a82d895af 0x15ac54e4b0581d2 0x2cb601d811a9643 0x2a82587c379161d) (w 0x1eba59ac3e507ce 0xbfc187871b0186 0xd041a18aee9677 0x2d1e0b6807e967b)) (q (w 0x174a5a4c3bb0901 0x24042864b4b889a 0x2bbc3df873c969b 0x13523dfc2b3167a) (w 0x2ae21f9c3f307d2 0x162454a4b4f89e6 0x24f43e38ab9080e 0x1edc2ab83c50ace))))) (q (q (q (q (w 0x128a54ac48b0f82 0x14325a8c44707e6 0x1cf43678b3311fe 0x1f1c59e8407157a) (w 0x122c2ff85670ad6 0x2af61f683808d9f 0x29fc2238b491279 0x2d3a599c7c10f6e)) (q (w 0x2a925a4c4a316a2 0xa5c3d782c31676 0xaae16d828b0556 0x2ae4198859115dd) (w 0x1f043db893d0702 0x1ebc2a78a04969f 0x2d3c25f871b0186 0x117423a80bb1676))) (q (q (w 0xaac2e685cf086e 0x1abc3528665126a 0x2d243dd85df0916 0x1f1a5a7c7b70f82) (w 0x2d3c28384070b2a 0x2a54301860f0f62 0x2c242ef848b0f7a 0x11d254ac7c5047e)) (q (w 0x247c49a82c315e2 0x1ebc0c9834d0cd2 0xc3c59d82ff0e36 0xacc57a8aef0f66) (w 0x92c367860305b6 0x1ef454a84e11572 0x2d243dd85df0916 0x1edc3e0823f1612)))) (q (q (q (w 0x163444c87c68d9f 0x24f41c085851572 0x180c2ab83c50a76 0x1ae430787b10556) (w 0x1a7c34d86650d1a 0x173421b845d08e6 0x1f0c29183870b96 0x1f145a487bb0d9e)) (q (w 0x1f043db848b0bbe 0xaae3de823f1612 0x1d7a367c06100f9 0x6340c0873d14ca) (w 0x2b2c5774a9582da 0x19cc3df82b3069a 0x2b2e16d85070d5e 0xb6c3df89030699))) (q (q (w 0x124c38d830d0f66 0x101c59987bb1596 0x18043028a2b0f7a 0x8fc58482ab0bbe) (w 0x240e1598aa48f7f 0x24f41c0858d1571 0x148c2e58aa58886 0x1efc3e385670ade)) (q (w 0x177c30087c10f6e 0x1efe11f8b090556 0x138455c824b155d 0x177c51586050f7e) (w 0xaae11f8b090556 0x14523dfc00501e5 0x177c30083c109da 0x8fc58486f50972)))))) (q (q (q (q (q (w 0x88c2bd423f8556 0x29d43c081688557 0x5b40bd875f1522 0x29d61e9850e8f03) (w 0x2a461bc85e913e9 0x288a557c49315f5 0x2c341c04a23847e 0x2bbe1be8a749597)) (q (w 0x2bc649e8b110701 0xe9401580270231 0x2bee28084da95eb 0x11d423980210719) (w 0x22e645c85088043 0x189a586c1b71661 0x2c32132c26304ca 0xcbc4cd4b0d964a))) (q (q (w 0x2c4622385ca9337 0x1ee43db859b0a46 0x2c243e585df047e 0xa5c5a087ae964b) (w 0x183c23a87b10176 0x148c2e585cd086e 0x1edc35289351446 0x277a598c7c50bbe)) (q (w 0x2a545274b3387ce 0x293e284860f0f62 0x1f1459287bb1662 0x2a5658487bd0f96) (w 0xf643af8781147d 0x38c3ae80ef0e36 0x1d7605d823f0f72 0x13623c0c4010a0d)))) (q (q (q (w 0xa5c4cd4a3f814a 0x17dc3d885d50b9a 0x1a9c455860f1182 0x148c527899b8ab2) (w 0x2a5451187c30f8a 0x1f1c58487bd0f6e 0x112c0748484949f 0x17862f085ca952b)) (q (w 0x1f1430789030f61 0x1f2c2ef86051456 0x2c96527848b1612 0x1edc44989c114fd) (w 0x2c942f789830f82 0x8fc3dc8a4f0916 0x1ee42cb8b090f7a 0xdf426049c1847e))) (q (q (w 0xa6c1934a4f86ee 0x2cc619084d8964b 0x2cee2f284430ba2 0x1b52562c32f1589) (w 0x1aac2864b418cf2 0x14322d2c5a5169f 0x113455b4b518922 0x2b0e561850c956f)) (q (w 0x2d4e1be858d1629 0x15ac5aac30f0c0d 0x57c45b899496af 0x2ec3ae875f0f5e) (w 0xe444bc848901da 0x174c26585d5014a 0x166c2918b290b96 0xf4c08f88b30e36))))) (q (q (q (q (w 0x13544ba84d90f96 0x29fc223848b1692 0x13843de87c10f6e 0x8fc3dc8b091382) (w 0x287435585aa8ebb 0x92c1a246ab882a 0x2cf4183830d1206 0x2ae451586050e36)) (q (w 0x122c4c184930bbe 0xc844f449038f76 0x173412585931226 0x1f1411f87b90c32) (w 0x51459f87ae92f3 0x260e26c8a47023e 0xf64269879b1589 0x10dc375838307fe))) (q (q (w 0x100433986431306 0x23043d8850d0dca 0x177c3e5860f1336 0x165c3e389790baa) (w 0x1f0c48187c50a46 0x2c243ae87bb1446 0x1ef411f87b90f6e 0x2c5a375c9c109c2)) (q (w 0x2c3237bc6f7032a 0x1d7c0c087b3067a 0x1cf4281871b14d2 0x297c39e86f714be) (w 0x592281c7bd0dd6 0x30c16246eb81ca 0x12a4275850e8def 0x2ec4aa473d93de)))) (q (q (q (w 0x225423a875f0ebb 0x190c49a8983086e 0x183c37286db0f62 0x1f1c4bc85d51182) (w 0x166c2cb87c30a46 0x12e425387cb0f76 0x5b43e28b090dea 0x13b428a85190916)) (q (w 0x1ee42818b0f1232 0x8fe3e087b7047e 0x1802281c5eb0c09 0x2442291c619113e) (w 0x1bd628d85190972 0x13623d8c41713dd 0xc2c30347b98296 0xa405181ce8f7b))) (q (q (w 0x1f0e076816a8f83 0x7323e2c39d090d 0x1e122bfc5bb0afe 0xbbc3f345bb8256) (w 0x22561dc893c8f8f 0x1f522ddc12d0b75 0xbbc59b490380f2 0x4a43124979893e)) (q (w 0x13e41c04983824e 0x96c0ed499b89fa 0x51426f425b84b2 0x27a615683269383) (w 0x1e12511c06d0df1 0x243ee8013001e 0x29fe52c81be94bf 0x2b16233845d0b95))))))))) (q (q (q (q (q (q (q (q (w 0x22fa584c06d0fa9 0x11944ed49419282 0x136c05384d493b7 0x2c3e0ce8166961b) (w 0x13842844b17825e 0x13141bc84c8967b 0x13265a08b26898b 0xd5a52fc7dd14bd)) (q (w 0x2cfe13d8b278612 0x22b612f85591159 0x23262fb88c90a7d 0x2d2a5a0c8ab1181) (w 0x2d663e9878511c6 0x178e14985e30b99 0x297a5adc1a506ad 0x17725aec3030612))) (q (q (w 0x1ce25afc2a50daa 0xe741ff4b618316 0x2d9649e84d896c7 0x278a5b3c2b1053d) (w 0x15c26d49e381ce 0x2dae166832696d3 0x74a493c92706a1 0x117c55e4b6d8142)) (q (w 0xa7255ec4df09b6 0x2dbe2e985cb0562 0xe8a4b1c0e712c5 0x2dc624484850772) (w 0x95c12a4b738892 0x2dde22385d296eb 0x111c2e582b10ba5 0xac414e85d28563)))) (q (q (q (w 0x8d434a4b79888e 0x249e171892696f7 0x121a5bec189069d 0x2dfe1ce89ed08ba) (w 0x59230ec1430c39 0x39c38c4b8181ce 0xe541c04b838e52 0x86415082d2970b)) (q (w 0x2e1e368820f03ca 0x944163822d0511 0x2e264be887c8513 0x942573c25f15cd) (w 0xeec24346518ca2 0x247c1604b8b878a 0x1bc3834b8d8cd2 0x1b2a5c8c1a5171f))) (q (q (w 0x13d426d46cb827e 0x117c26d4b938262 0xf645cacac9089e 0x1400680f8972f) (w 0x2e6e2ea88c09733 0xb5c16880eb16d9 0x2e7e36285cc973b 0x166c2278ba18c2a)) (q (w 0xf6456484db08be 0xc9c1208239001a 0x7cc4314ba3828a 0xe042218b64974b) (w 0x2ea60f88250974f 0x24625d5c0db02d5 0xe925d6c51b09f2 0xee41d24baf8776))))) (q (q (q (q (w 0x2ece2ef8a1e9763 0x1fbc37d806d0ec5 0x2ede037870e976b 0x2ee603780790de5) (w 0x2ee43b5806b0e05 0x2ef620585aa9777 0x1dba2d2c4070b49 0x2e943ec4bbf80f2)) (q (w 0x2f060678474974b 0x202c3b2817f0df9 0x1dac09287489787 0x2eec11f4bc58fde) (w 0x1d943478ade978f 0x1db43bc87750ed6 0x2f2603c87648d1f 0x170429d4bcb900e))) (q (q (w 0xe1c49a86b508e6 0x3c004867c8a77 0x9a400445c190f2 0x9a42e04bcd84da) (w 0x9a439d4bcf84da 0x243c44bd184da 0x25225e9c7f7001e 0x167c5264949827e)) (q (w 0x2f4e0098bd297ab 0x1dcc004800f0ccd 0x1e325ebc7730026 0x203c004800f0026) (w 0x81c06f82d897b3 0x34c09e816a97b7 0x2c7c088816897bb 0x2f7e45c85f4963f)))) (q (q (q (w 0x2f8609e81410f19 0x20225f1c10702d5 0x4525f2c811070e 0x86412a4be78072) (w 0x10544254be9843e 0x4f43cc4beb8812 0x2c7a5f6c7f30282 0xa842238b1f81b6)) (q (w 0x2f6e179800717b6 0x22ea5f7c6d90b99 0x1bc3f74bf1882a 0x2fc60c88bf097e7) (w 0x2e025fac59d16e1 0x4f45c04bf78256 0x1c34135873a9703 0x29041ed4bf990e2))) (q (q (w 0x278c0e84bfb89be 0x8d40a289cd0f86 0x2ff610382d893c7 0x2ffe182830b0011) (w 0x1be2600c3e913d5 0x5143e14c0380de 0x301e037870c980b 0xc9a604c5950d89)) (q (w 0xe1c3ea4c0b853e 0x46c4cb8112981b 0xd5a4cbc0d9006e 0x2a4c0794c0f8616) (w 0x7fc12a4c11890a 0x10ac1c04c1384de 0xf1455d4c15884a 0x142a55dc6030c0a)))))) (q (q (q (q (q (w 0x1da44884c17880e 0x15642d34c198ee6 0x2f5a60ec25f1837 0x143260fc27904fe) (w 0x1540a54c2192a6 0x30962b7893c9847 0x16da613c60b0ef5 0x285c3038611043e)) (q (w 0x1da448889670972 0x259e2b885a30ee6 0x1ddc613c5df184d 0x1bda615ca2b1853) (w 0x1abc3b681f30cca 0x1424251875f0eea 0x64c2c685990b2a 0x1d9438b87610b6e))) (q (q (w 0xc2c18782ff043e 0x1dbc270857105b6 0x1dcc44f848b12ce 0x309c30146f78ed2) (w 0x15c461587770dee 0x1d7e30587768def 0x29324b3c9ff0a29 0x24d455784370b2e)) (q (w 0x1db40c9834d0cd2 0x128c3b287170ec2 0xb6c185830f05fe 0x1da430c86030b1a) (w 0x1dea613c5710ee6 0x30a4613475f8ebe 0x6fc37a46f78dee 0x16dc1978c1f066a)))) (q (q (q (w 0x27bc25e84230b1a 0x1dcc3b486f70ede 0xcc45eb8c2b0ae2 0x1bde306877a8847) (w 0x1d8c60fc60f0eed 0x180a211c423184f 0x10b41c04c298616 0x30b609d84d89857)) (q (w 0x17fc11383c50af9 0x17fe24a89fc8afb 0x1c7a4fec2fb05a1 0x1c72617c801092a) (w 0x181a618c7e7092a 0x81c0174c3385f6 0x124424a872a986b 0x1cdc249886a986f))) (q (q (w 0x127c3944c39986e 0x127c38b4c3b90a2 0x30fe17b8356987b 0xdf42194c4184da) (w 0x50c0e74c4386f2 0x30ec42f4c45827e 0x124c41f4c479872 0x256447d4c498e4e)) (q (w 0x13ac1eb84d69897 0x12041dd8a9a89af 0x21942498730989b 0x1cd42498868989f) (w 0x314e36285d298a3 0xb5c16880a10541 0x1161e1804498ab 0x241e1bb8a59120d))))) (q (q (q (q (w 0x239c0a0813d1895 0x4c3564c5781de 0xc144388bff001e 0x130c3004bff8616) (w 0xdec29a837f0a62 0x316e27084d898b3 0x238437981950edd 0x1f8c20387d491c3)) (q (w 0x317e028806698bb 0x318613a827b14bd 0x2462631c4ef11e1 0x146a632c5190942) (w 0x2c2437c4c6793d6 0x31a6203850c9613 0x1e124edc4a713b5 0x130a635c0d301b2))) (q (q (w 0x1492636c37706fa 0xda436c452586d2 0x91e12385208db3 0x2d72290c3670f81) (w 0x23845e147c185f2 0x2cfe0db8b3e91c3 0x2cca5aecc371875 0x36c6354b3386ca)) (q (w 0x2b3e2f28ace9787 0x2d7a39dc0130e75 0x3645314b5f8b7e 0x2ff60788bfc986f) (w 0x293246fc00b11bd 0xdfc5484c3b923a 0x2a961b38aa49523 0x2aea55ec9cd1579)))) (q (q (q (w 0x7944cb4abb92fa 0x2cee2788b3a932f 0x2fe22aec5290ab9 0x24744b84bf99062) (w 0x12ce259873c92e3 0x3de07b800701f5 0x2fd207dc1ef0e75 0x345bd473b8b3e)) (q (w 0x265e00389968e7b 0x2f4a4bcc19312f1 0x1c0a54b7b8fee 0x15c11d4bd3800a) (w 0x2bae4f78aea97eb 0x5aa635c3870a7d 0x4ac3754c45988a 0xb5c1048aba98df))) (q (q (w 0x31ce0c3874298e3 0x445d3893d1199 0x31de06d816498eb 0x173263cc19b14cd) (w 0x81c0e74c7b8a9e 0x102c4204c7d973a 0x15644454c7f8e0e 0x4c3514c8190fe)) (q (w 0x320e43e8009001e 0x752642c0e305a5 0x14bc004800f0026 0x322614780fa990f) (w 0x1f5a645c013039d 0x15642f94c8d9862 0x32462238a92991f 0x324e09181210c49))))))) (q (q (q (q (q (q (w 0x322264ac13b09b5 0xb4a64bc27504f6 0x326614b8a7d0052 0xa41008c8905a5) (w 0x25741dc89de9937 0x4624efc4850912 0x12f407a4c9d81be 0x9843794c9f8952)) (q (w 0x328e21b8c5a9943 0xb4c16b82031911 0x329e1c3876a994b 0x1e82047c387011d) (w 0x6ec1ab85170442 0x1e860dd83568443 0xba424a80c31189 0x30a41828c86918b))) (q (q (w 0xbfc6434c298c06 0xaec50f4ca985ea 0x14c02b89d69957 0x32b626683fe80a7) (w 0x2e0e23880ed1705 0x4c00780090d59 0x240e84caf90e2 0x243c94cb18026)) (q (w 0x32ce4228013001e 0x32d642381f30fa9 0x1fbc65bc60f1091 0x32ee3078cae9973) (w 0x14244344cbd96f6 0x18345bd4cbf8c16 0x25842e0832f1983 0x2e240098c8701f6)))) (q (q (q (w 0x330e19c833d0bde 0x2222662c5df0c05 0x1ffa663c60f0c1a 0x1ffe66387fb0c16) (w 0x15c46628cc7865e 0x2fcc37d4cc39986 0x183c03786fa97e7 0x1ba61c386e89993)) (q (w 0x332e33e860d0f11 0x144630085110c31 0x144429a85e913fd 0x15bc56e45118b6e) (w 0x7bc28885310bf6 0xc2c182833d06a6 0x18444b343539986 0x16344f786010bd2))) (q (q (w 0xd4c2c781ef0a66 0x144666183050616 0x16cc48883550a39 0x7bc4f785110ade) (w 0xd4c299858f0b1a 0xd4e661830b060a 0x25842e0860b17fd 0x321c17d832f11d6)) (q (w 0x144666183050616 0x32bc3058b1110f1 0x18041bf84c3190e 0xc341a9837b0a62) (w 0xc2c28880130a6a 0x8fa182ccc3060a 0x1bc42643538b32 0x1834441437f8e22))))) (q (q (q (q (w 0x33c05f87288a23 0xc1619e83048b67 0x3c00980090f31 0x62c0c386ee999b) (w 0x1c7406087d6999f 0x5ec38345b38b66 0x21846664cd182ee 0x4c004867a999b)) (q (w 0x1702669c86d001e 0x1ac3bb45c18026 0x7cc4424cd58e1a 0x1ac3bd4cd78fce) (w 0x277c26c4cd98e22 0x224a66dc4471482 0x224a66ec3bb078a 0x313266fc3b7077e))) (q (q (w 0x151405081d307b2 0x1e9464888930b9e 0x33741c08b3308d6 0x29044e68cdb13ae) (w 0xb12235c44709b2 0x17545014545819e 0x27642f988e90a7a 0x21023d2c8ab0c52)) (q (w 0x2e3c4204a0380f2 0x2e3e12f834e9667 0xd32670c0d902d5 0x1ef2671c2e302f2) (w 0x69459947bd8ad6 0x196e32d86d69667 0x1b5e29a85310c01 0x225e4e988971029)))) (q (q (q (w 0x32ca4e9c21f0505 0x173a672c307061e 0x26d45734ce7852e 0x28424249b585c6) (w 0x33ae36c823899d3 0x59a47bc1a311ed 0x1ac3b64ced8352 0x33c63dd8cef8e0a)) (q (w 0x33ce0b3812d11f5 0x7ea53bc49b14ed 0x1db20fdc251003a 0x2ec5024cf580f2) (w 0x33e605d815e99ef 0x33d267dc44d137d 0x159c3014cf5828a 0x33fe25e860499fb))) (q (q (w 0x146c28b84f91829 0x340615c8a5909f3 0x5cc42887050e96 0x21540b6818102fa) (w 0x340e0bc87291042 0x58a5dec2671779 0x1e5a0b1c0d30256 0xcdc1ab833b0612)) (q (w 0x9a43cb4d05835a 0x9a6682833704da 0x29d61be84eb14e9 0x186a682c1f104a9) (w 0x105c52c4d078196 0x1fc430788589a13 0x34361f78a589a17 0x343e18785710c11)))))) (q (q (q (q (q (w 0x26da688c56b0d89 0x13cc2564d1385c6 0x147268ac5df0c0a 0x345e25e85e9182a) (w 0x305268cc16d14cd 0x346e28b8519096a 0x2c9a68ec59f107d 0x101c45d4b278342)) (q (w 0x18642008afc9a3f 0x2bf624585d50a2a 0x341a690c079107d 0x1b4c2ee4d07818a) (w 0x348e0db80848da7 0x188a614c56b1851 0xa72692c07500e2 0x10bc28c4d278152))) (q (q (w 0x562695c1a71a53 0x16cc3b64159885e 0x34be24585149a5b 0x284a698c06f0e09) (w 0x13b428c85171a1a 0x34ce48885169a1b 0x34d62e5844d0539 0x2b4269bc5250aa9)) (q (w 0x109c6154d3982da 0x34ee06a88fa9857 0x253466283c50555 0x15ec1e286048557) (w 0x2caa69ecac70bd6 0x2ec08c4d3f8522 0x15a425f86069a83 0xacc1684d438602)))) (q (q (q (w 0x296428a4d45855a 0x96e692825a9a8f 0x18625a5c2991695 0x7f462a4d49938e) (w 0x346e0dc8d1a9a97 0xbec2b382731545 0x3536172834c84e7 0xa326a7c2e50e7d)) (q (w 0x9744d446598cb2 0x354e035823e9aa3 0x247c6aac6690699 0x11dc1fc850c9aaf) (w 0x35660a4832687f3 0x2026adc43719cd 0x5240e74d5d8802 0xd6c1af84789abf))) (q (q (w 0x72c04886589ac3 0x24d435b84dc8cb3 0x14344b286a5079a 0x33c49c8aa689bb) (w 0x24e603c88488d6f 0x1e411f4d63847e 0x359e1c389a49acb 0x18826b4c03b0231)) (q (w 0xc464e4d6b85ba 0x35b65e5823e993b 0x1c3a6b7c06b0de1 0x2fae5f58703080e) (w 0x142420a8491111d 0x1e44274d718a16 0xb8c06189b69ae7 0x11941e284c29aeb))))) (q (q (q (q (w 0x1d826bbc6050c06 0x1f1c38e4d799206 0x275439047c79332 0x30c38b49d59332) (w 0x1bf26bdc4710b66 0x1e43bd49e593ca 0x7bc0078cb09afb 0x17ac18386049963)) (q (w 0x1d9403586fc860f 0xec18781188bd7 0x360612f8a1a9aff 0x360e19983311999) (w 0x9e613c827f01f5 0x19626c2c06b0e19 0x25ec43c4d87854a 0x2124305884c9b13))) (q (q (w 0x17026c6c0791b17 0x363e30585c190f2 0x30826c8c0791965 0x1eb2610c25f080e) (w 0x1be26c9c25f080e 0x35426cac71305ca 0x9746ca4d979202 0x1de26ccc34f069a)) (q (w 0x13845854d9b80f2 0x182c4464d9d869a 0x1d7a6d0c8871b3f 0x97c54f4da380f2) (w 0x36960e782d0953f 0x1ab26d3c60b10e1 0x222a6d4c67d0c16 0x362a6d5c8910c16)))) (q (q (q (w 0x11bc05c4dad9b46 0x240446c40998132 0x138c3404901982e 0x1e43b14daf89ca) (w 0x1e465b4db18fde 0x307e6d88c1f196f 0x2cda6d9c06b0df5 0x1fba6dac49105ca)) (q (w 0x80c62a4db780f2 0x14b429485f09b73 0x32de65b8db68a5b 0x80c53e4dbb847e) (w 0x36fe49285449b7b 0xd426e0c06300fd 0x3a6e1c1811b7e 0x2cc0894dc58662))) (q (q (w 0x36960e98da49b8f 0x8fa6e4c21b05ad 0xbf45964d739ae6 0x372e47f8b3c965b) (w 0x1bc202ec05d00fd 0x199a6e6c18d032a 0x82c0ea4dcf81aa 0x24d40474dd18d8a)) (q (w 0x7cc6354dd38dda 0xb9424885f698d7 0x353e6a787589bab 0x375e3ea82e5109d) (w 0x376652f82e51905 0x1a0a6edc491166d 0x377600780090026 0x180a6efc18d166d)))))))) (q (q (q (q (q (q (q (w 0x2dea6f0c30f0ad6 0x29aa1a0c3430682 0x4c33f4b7b825a 0x92009c00f0012) (w 0x15c466240258436 0x37266e4811a9bc7 0x180a6f2c28b058d 0x5d43a145c78b8e)) (q (w 0x204c30588169bcf 0x37ae09b878c9bd3 0x1d026c8cd9117ad 0x182c42c4ded82ea) (w 0x1dda6f8c85d1bdf 0x182c4344df380f2 0xcf465e4df590ca 0x301e6648c069bef))) (q (q (w 0x332619e8339190d 0x37e619e83391979 0x37ee400860f1115 0x37f60ba817f0de1) (w 0x1de26cdcd9b1095 0xab45954ca19942 0x159e2b386c49bff 0x38063e6860f0fc1)) (q (w 0x2194701c60f0fe5 0x381e06d82d69c0b 0x1a1e07186871909 0x1bca350c1b70d41) (w 0x8fa5b0cdfd16c2 0x5d452e4e0980de 0x38360b8874c9c17 0x2052707c10905ad)))) (q (q (q (w 0x1c82708c7330326 0x1c5a709c18102f6 0x1bba70ac1810326 0x5d438a4e1780d6) (w 0x61c39c4e1982f6 0x2cf270cce190e2e 0x21d40094b3d8d4a 0x386e1c388808027)) (q (w 0x3876393849f109d 0x1bdc3b14e1f80f2 0x38861978c268def 0x1c12281c2f50a05) (w 0x1bc2711c7290322 0x333e66787150322 0x10ea712c5591021 0x101c45440018002))) (q (q (w 0x1414284850b1c3a 0x5fc0c887169153 0x1bcc0bd86ee9c4f 0xbdc4824e279c4e) (w 0x38a66a28c54920b 0x3ea715c079100d 0xcdc2e04e2d9712 0x38c607d89609c5f)) (q (w 0x177c52583391992 0x38d603c88469c67 0x253456285750985 0x27c3cd4e37998a) (w 0x326416980f5001a 0x33245624e39852e 0x33144a683c50986 0x221c30787fc9993))))) (q (q (q (q (w 0x22e627088b89c77 0x37e271ec59b0d89 0x113407a4e3f865e 0x2ac416985d30402) (w 0x183c43f4e4185ee 0x2b042844e438ff2 0x244c35285931583 0x28e423a811f126a)) (q (w 0x1ee2722c4370dbe 0x39142e5861512ea 0x390414c8e37067e 0x32dc2cd85970d8a) (w 0x11c40bd80ff0a0a 0xbdc0f180c10926 0x1ee619787ff1c7e 0xb5c244802d16e1))) (q (q (w 0x57c46188a89c83 0x230e26a811f09c2 0x27f4722c54f0ba5 0x171e2a185c69c8f) (w 0x152661985491125 0x17e4166847d0aa9 0x391c2e38b110a92 0x39141684549888e)) (q (w 0x230e46184de8b8f 0x39160af80791789 0xa9a723c97516d9 0x15442444e49823e) (w 0x392e1be84ca8aa3 0x752726c54f0d89 0x28f2727c0e901e2 0x1c4251eca4107ae)))) (q (q (q (w 0x2e1a728c84d0812 0x1b462af86d1005a 0x136a5c3c1e51b71 0x15f42aa4db987d2) (w 0x394e1cd84868afb 0x2ddc0e98a3d1875 0x342c07880e9088e 0x1a9428484e1123a)) (q (w 0x395605d8e450c76 0x395468584471c81 0x16546fc82f7067e 0x39561978c090b2e) (w 0x3c0f780091915 0x1ee472a87fe801f 0x387a645c32f02f6 0x3fc1828c8b0b2e))) (q (q (w 0x33242a482d69917 0x1526662856b0a96 0x230c26c805516d9 0x2ec48e84470b8e) (w 0x1a9428484e101e2 0x348419f8e450c76 0x14142a4859b0176 0xdec19e80fa8b8f)) (q (w 0x34842438b290996 0xa4410185530a9e 0x15242e382d305ae 0x2022a9c59b0a0a) (w 0x1545d389e719be 0x12042e7827500be 0x393c64388c3147a 0x111c1b4852f0a9a)))))) (q (q (q (q (q (w 0x17e05d859b16ee 0x2eea2e3c4071971 0x166c1648d2100be 0x154c17b82fb05e2) (w 0x153459484ca80bf 0x111c24284890772 0x348428282fb147b 0x3fc2cd855300be)) (q (w 0x17e64587b902f6 0x391a2a9c24d0b41 0x2ddc5888615123a 0x1b1468580f1088e) (w 0x17c64587b90aa6 0x12241dc84ca9917 0x2ca42ef8d21890a 0x1b146858b11088e))) (q (q (w 0x2aee2ef8aba9c8f 0x1ee407f85051c8d 0x348202fcc8b00be 0x37ea3dccb29088e) (w 0x37ea645c48b129a 0x17c24f8c8b05f6 0x33042e0405f8ffe 0x391e2ac88469917)) (q (w 0x393e4ba891d039d 0xcbc613832f00bd 0x143429d86a480bf 0xec4e4453b880e) (w 0x105413085aa9393 0xe741074e558ab2 0x10fc10d86869caf 0x3966071848505ae)))) (q (q (q (w 0x396e38f860f0e61 0x383c545405f80be 0xbe44a682ab1576 0x383e03687129517) (w 0x24f47194e5d909e 0x15a42a185cb06ce 0x33142ef8a8b0ad6 0x165c5dd4a8b85f2)) (q (w 0x2a2c6fd46a18d42 0x17c17c8b890d42 0x17c17c86a09cbf 0x307e2cd8c1e8d43) (w 0x6dc1ab827b1bf1 0x1ac307870d1bf3 0x1aaa730c05f05f2 0x37e437d4e6384c2))) (q (q (w 0x1fc42ac84911cc6 0xbe473087fd0ff2 0x307c3508e5f00be 0x121444a8e4e9bf3) (w 0x21c422389ed0912 0x121a44ac95d0c1e 0x38c16b8e591cae 0x24f44f68e4e9caf)) (q (w 0x12bc44a87f7088e 0x321416b82991cae 0x16846fc80e312ba 0xbe419f824d183e) (w 0x3772350c6a100be 0x283c3a7833904f6 0x5b40ba8dfd06ae 0x17c17c833f0d42))))) (q (q (q (q (w 0x330c545405f8ffe 0x17c61346a185f2 0x1fde72a877c80bf 0x17a44ac74f1bb9) (w 0xf646d2405f865e 0x124c42d4c1f86ca 0x313c42c4c858e66 0x36941058b9c989f)) (q (w 0x50c4bd8cda973b 0x4fc3754cc3888e 0x1c4c037884e9bbb 0x26615e80989bf3) (w 0x2e0a15ec24d112d 0x14c4235489781ba 0x2e0e15f8d7a88d7 0x315a1a0c3350681))) (q (q (w 0x65c0b14c5788e2 0x35ee0cc8ae282c7 0x882483c371120d 0x15c413942218612) (w 0x34060d58d0084e7 0x132257dc9cd15f5 0xdec48344c98a5a 0x25ce2f28972920f)) (q (w 0x37f607580e503a1 0x113c22f837d11ad 0x15643554e4f97f6 0x1bec130c2610d57) (w 0x39563fe87f91002 0x136a72bcad1188d 0x98443f4c1f983e 0x183c6fd870d110e)))) (q (q (q (w 0x6940b682619caa 0x17c0d08c47065e 0x1bc4244e598a0a 0x397e5f9860f0e1a) (w 0x69472c8e618b36 0x397a72cc05f065e 0x17c19781a50b2e 0x1b1471b4e599cb2)) (q (w 0xbec664c5491992 0x17c28281a11cb2 0xcbc1304e59998e 0x30fa130c32f1cc2) (w 0x85c7034c3f84f6 0xcfc1ab8285199e 0xbe419f8cce9c0f 0x141472b82611c0e))) (q (q (w 0x986126805f1cb2 0x98419e89051979 0x98672c832f0672 0x98419e8c3f1979) (w 0x98672c8339065e 0xd5c54585490555 0x98417d830512fa 0x9862828cc71cb2)) (q (w 0x68407786c50f71 0x984663850500be 0x17c0d080ef147a 0x1ee61308cc70a0a) (w 0xcbc15080a511cd 0xce407782fb05a6 0xa842a48aba8543 0x1ee417d830505ae))))))) (q (q (q (q (q (q (w 0x98407785050342 0x17c130895f00be 0x986307886480bf 0x6a4150c32f1c09) (w 0x329c3ba454980be 0x28f62cd8bba8f73 0x37d2545c5491c41 0x4946d94ca780be)) (q (w 0x17c1504d6f9ade 0x135414c8c229b67 0x2be2703c5d309b2 0xb626b7c4951ade) (w 0x153c0ea80a5013e 0x381c5e980550d8a 0x35bc21b84d909aa 0x33bc6fd84ed1cb6))) (q (q (w 0x6d40de81bb065e 0x5b45458cc71b66 0x1a8466445498a92 0x152417d897d194e) (w 0x2a2e17d8e388d43 0x136c21b811f15f1 0x309c72d8d0b07e6 0x172a653c59307d2)) (q (w 0x92c6534cc986ce 0x177c24585130c32 0x331c5458305129a 0x1b3417d816d049a) (w 0x152635081a90a92 0x131a350cd7b0f31 0x1fc2366c51b15b2 0x5dc3784a8b985e)))) (q (q (q (w 0x2986530871695b3 0x30be19583291905 0x2b66530816f15b1 0x329e28b84b50ac9) (w 0xab415d82730c05 0x358440f427385f6 0x216424a87309ac3 0x2b1451983809adf)) (q (w 0x250c486c90d140e 0x24324a1c3f70fda 0x250c3078831118e 0xcbc12686c50b42) (w 0x166c61f8bf2918f 0x17c1978e05118e 0x2436663854903ce 0x310c56e85c9125d))) (q (q (w 0x146428b8a11048e 0x2434307883109da 0x30fc0f388c70b36 0xd5c10b8ab11c0a) (w 0x152417b832f198e 0xcbc6fb48c780be 0x1462463c339118e 0x13b4496490d89da)) (q (w 0x20a427685649287 0x33340f7894301f6 0x231c19e89051812 0x331c2a4805f0672) (w 0x159614a81d28a93 0x1fc63f884910fe5 0x231e42b84950e5d 0x1dba519c59d047d))))) (q (q (q (q (w 0x2ac65b087071c1a 0x1d325b0c1bd1775 0xdd455f4bf382de 0x1b43864abf86c6) (w 0x2d860d48b609887 0x2e1a6a5c1e51a95 0x111c26a4b8785ee 0x1cd40b787569b67)) (q (w 0x35ce6b9877c9c1b 0x381a710c2f71a95 0x2ba45514e3989da 0x38e62238e3895d3) (w 0x395e02f81a91c09 0x395c72cce391c09 0x8fc2a4805f0d8a 0x395e663832f067e))) (q (q (w 0x17c4af833f1cb1 0x1b14197823f0a92 0x397e48885189cb3 0x331a17bc2f71bed) (w 0x1bca6fbce571cb2 0x2b6453087390306 0x369421b899e94c3 0x3ac23a89cd04aa)) (q (w 0x24d416b80bb02c2 0x32f4352826d03fa 0x5b45f5850d1a16 0x6846238e05034a) (w 0x2bcc19e832f0352 0x37dc3628d3f0b3e 0x50c63e4161998e 0xd5c13681ef02ce)))) (q (q (q (w 0x2bcc3628d3f02c2 0x5866fb833d198e 0xcbc0b082f105ed 0x320c2488ccc82c3) (w 0x101c52b41ef8f2e 0x1fcc3f782f1870e 0x2124178886485ef 0x32f217bc2f70c1e)) (q (w 0xbe419e82d703fa 0xbdc05d80c11cb6 0x5b46858c271c86 0x267e71d86c51a7e) (w 0x219256cc7f11001 0x37ec685860f0922 0x9524cfc99f15b2 0x7f408f84db17ea))) (q (q (w 0x10dc65e8a3904da 0x13b40608e07067a 0x5b46858c271cb6 0x1b140dd81b51a7e) (w 0x584663859f133e 0x1bba579c32f1bee 0x183c6b74bf580da 0x2bcc545ca8b1bf6)) (q (w 0x331c2cf899f0376 0x5860b08df7065e 0x32f24cfc26d06ad 0x37dc19e8c41065e) (w 0x381a0b0c1610672 0x2fac27081b1034a 0x38140b6850d0a12 0x17542f886e311fe)))))) (q (q (q (q (q (w 0x390c2238b110ab2 0x584362832f1bf6 0x38ec6fb8cc70b3e 0x310465e41b1865e) (w 0x6c4579c339067a 0x3ea0d8cdf7065e 0x33741de8bd10456 0xb341d18363067a)) (q (w 0x224c4bd84850592 0x34fc2238b771922 0x1b14663859f152a 0x6c42458df702c2) (w 0xcbc71c8cc68363 0x6d40d481610d8a 0x37dc1978af30362 0x6c602f8e0482c3))) (q (q (w 0x5860b085991bed 0x2cca579cb91177d 0x166c4208bbf0b36 0x2cce0b0823f00be) (w 0x257c3b7859b1405 0x2ccc11f805f0a92 0x28f411f4a0382c2 0x280c0b081a9037a)) (q (w 0x15244af8bba9407 0x5842cd8a03047e 0x30fc19e8d90947b 0x15242cd895f147a) (w 0x5845018339047e 0x28720b0c1610b3a 0xd9c55f454982fe 0x3a44ab495f86e2)))) (q (q (q (w 0x280e17788ac92af 0x19ec3c6867f0e32 0x384c70a8764947b 0x86e10d820e957f) (w 0x1baa599c1910df9 0x38942fb4b91827a 0x1a9c33988ab11b2 0x1c62620c50d0d5e)) (q (w 0x5045f08d918326 0x2e4455f816d02ce 0x1c7a5c8c16d157e 0x28126fbc7e90326) (w 0x16824fbc29713ee 0x6643754e0787b2 0xa5407489f88333 0x38960cf894a93f3))) (q (q (w 0x298a71cc0e31895 0x4e457d4e5781b6 0x396630a84da95f7 0xc9c3628057143e) (w 0x37161998dc49cc3 0xa5c6acc2351ab1 0x398614b8e609ccb 0x3943c68e679bd2)) (q (w 0x10741ff4e6997c2 0x137c26d847f127a 0x203c6b6841d87b2 0x156473186fd100a) (w 0x1e3407a8149047e 0x1e726b6c721093e 0x34735c295013e 0x35b64088e691ada))))) (q (q (q (q (w 0x35b4734c9f71bd1 0xa540a3879c9adb 0x59a737c00d1cdb 0x35b40b68abf17c2) (w 0x1e340a48e669adb 0x55c08c4e6781aa 0xf6448984db1166 0x399e7338e6882af)) (q (w 0x37aa6b4c2fd1ad1 0x1d940ba87430266 0x399c6b64be197c2 0xbbc3774d6d82c2) (w 0x37ae2ac88ad1cc6 0x1cd429d8b970e4d 0x22b41778729001a 0xf64423453b8ab2))) (q (q (w 0x31042038b97972a 0x398429d872f05de 0x5ac006816101de 0x228229dcd6d047e) (w 0x4420e48a19bd6 0x1c5c03c8727083b 0x310645682ef0e5a 0x1dd403c841d108d)) (q (w 0x21b64508c4110da 0x1cc2450c00d01ea 0xbbc620c7350c16 0x182c43f4deb915a) (w 0x27dc6f58e679106 0x35b411f853b1142 0x228614a879c8a77 0x8fc0b0853b147a)))) (q (q (q (w 0x5240a38a3c8a77 0x14ee11f81610a76 0x107251ec49f1c2d 0x28f403c8e1d0e5a) (w 0x311c0778a3d8e2e 0x37ae0a4849f0a0a 0xe461c889130701 0x5ac38b843d1c3e)) (q (w 0x121424f872d0e4a 0x122c2828c47090e 0x27e438c8deb0292 0x141429d849f188e) (w 0x299438a453b847e 0x5b40c68193157e 0x14ee6b681610a76 0x362c203838712c9))) (q (q (w 0x2e541e683d91be2 0x38c7308a65801a 0x1e45cb4deb8a76 0x38c7308deb0eea) (w 0x3429d8bab047e 0x23044698c1c972f 0x1a1c1eb88b291a7 0x3904270843d09b6)) (q (w 0x79c19a81571436 0x299416b820f0436 0x8fc12f88ad05b6 0x2e5c4fb800d0022) (w 0x27dc7338d6d0a76 0x1b0c33d4157972e 0x22ac4c084d911a6 0x286c336866f09c2)))))))))) (q (q (q (q (q (w 0x35b412f8157069e 0x234e0a48157847e 0x18ec532c669171d 0x27dc6d44b9782be) (w 0x5143338b970176 0x55c08f88d3028e 0x20fa0abc23f1ada 0x1db45ca807907b2)) (q (w 0x3407180db1cc2 0x2eae6d3887891a7 0x24f417e80410d0d 0x10f427a8bab1b8a) (w 0x15c5ca8ac909b6 0x70a343c00d0022 0x35a617e8dc91ad2 0xabc6b48bab1b89))) (q (q (w 0xcd46f88485087a 0x27dc0b58687064e 0x8fc282816111a6 0x55c248848b0a76) (w 0x234e0718d3a8d0f 0x19a416788b51751 0x8b4658834f05fa 0xc9c19888550666)) (q (w 0x234c625829513f2 0x8fc6b6825f0d0e 0x1a1e0ab84910a76 0x52446981471895) (w 0x14ec0ab84910d0e 0x31dc19a873882af 0x6040c6816d0a76 0x1ce229dcd6d02ae)))) (q (q (q (w 0x373a343c141026e 0x4bc34149f981b6 0x4cc3334ba9827a 0x14ec3438ba90e72) (w 0x35b40ab818d0302 0x55c7308da082af 0x1946328834e8a77 0x55c29d88a10cfd)) (q (w 0x5240a3867e8a77 0x55e0ab853b0d0f 0x14ee3f4860f1025 0x22b4450c2ef1cb5) (w 0x3bc623853b1c86 0x55c11f850502c2 0x1bf420e8bca9897 0x1c842ac849f1cc6))) (q (q (w 0x28f220ec80f1022 0x3d420e886d093e 0x3411f81611896 0x10dc2708656883b) (w 0xbda32bc4df09b6 0xf6472184910a0a 0x38c68584910cae 0x10760ab80bb083a)) (q (w 0x342a436cb4f0b55 0xe0c4eb8509163a 0xffc3ff843709c2 0x32e41ec84df09b6) (w 0x97c4368401080e 0x111c3684a3d8ab2 0x342c243c485090e 0x8fc51e848b0922))))) (q (q (q (w 0x28f62708a1a8da3 0x28f426d83d91c69 0x111c2884b1d84be 0x122c2488d0b090a) (w 0x1b443fc8775163a 0x58420e816b0a76 0x1c8220ec157047e 0x59c61345119666)) (q (w 0x10740b6853b0302 0x14ea20ec15702c2 0x2c760ab86d182c2 0x7740ef81e11975) (w 0x2cce4e680d50f12 0xb560e981cf05a9 0x2ccc16a88d50ffd 0xb6c17789cd1cb6))) (q (q (w 0x322a46ac23f115a 0x77c0f088d319b6 0x255c38c852703ba 0x124424f8d0b12be) (w 0x235628288d50916 0x122c2488a951a15 0x220c22684d9147a 0x23543fc867b0c1a)) (q (w 0x2c7412f841d02ae 0x27e40b2467b847e 0x2ada46ac7190cce 0x1ce437586f709ea) (w 0x6040c988d50dd6 0x2c7433d816d031a 0x20ec157083a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073959),(9,1080962878159519856),(11,657604719695413264),(13,8296332496021207130562548075782162),(16,846849518089030855946956030024),(18,126455515504777),(31,7822338328240803946633),(34,941344690761965702),(37,55497418957532510145617503549334413330),(41,133605092581515),(46,7674566196924947456136),(47,106115153797167),(71,465561775529117575319551556915063255744546),(75,534854176828936409132123234440),(76,134700644655253),(91,544757696257681158551681302668),(123,963870386419859607),(125,1026919683100868776),(171,5030631862444605782050013130465377),(172,1085491220019650705),(176,16644579511),(177,87421711753363),(204,6752224489640446550161),(216,1008912431886819375),(230,194621209395299),(231,873790146729820294),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(237,14905419600110310195234),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(247,74961665921321318558793817),(251,10846928735012546469894),(252,10847144907794660253702),(253,747804643539490373091471999016),(262,1035927981531660455),(263,1035923583082487942),(269,1035923583015133318),(272,1013428676367556761),(283,102266259734699),(284,95669055742090),(285,102266125508746),(287,1425454),(291,15906513073),(301,2028404388097315963414624241704978),(304,15033172027),(306,123616834470152191827386402),(308,7896075754493575372886),(313,9187564022332707479729),(316,8892357563211104788625),(322,72542670448848202592682128),(323,1080969475564880016),(324,6288294749438710112992674367979542),(326,11289920815357093109778),(334,837769598330101906),(335,1089971177462849682),(336,15033966688),(339,29319845686869884500394006),(341,9187573055373639614641),(343,116560246309013),(344,133605831139509),(348,123708816728209),(350,1080969473349263407),(362,58639691477369845068152966),(376,279805582297415733729370046486),(379,4543769838733379791797503679266838),(386,16712081601),(387,136903694655641),(394,1116998273120780440),(395,11806208971939372072977),(416,11275575354),(425,1974318),(439,14794739153262386675778),(447,1089984369185931311),(452,133605830910133),(453,12027664488512367419398),(454,12027736546106405347334),(455,827042477460455760500823244872),(456,68916704772862491877720218),(464,977398780709625990),(465,1035941177416278150),(466,1035945575462789254),(467,1035945575865442438),(468,87421711761553),(488,7674768884197953249416),(493,113263389532298),(495,1040450275608289415),(505,15906521293),(508,871613154393549479224340119574),(514,133053122240658),(524,8412670175645416308881),(526,41210936217145001308602627616278454369),(527,1085491220020134095),(529,1121528809910419486),(532,134156593627341),(541,1522279351851835410),(544,118211795427475),(551,1089988771796639890),(565,133606300901530),(579,69521204589657206820290710),(593,9187505488733838868674),(598,9187505488733100589209),(601,75264561522086766211317954),(610,1117015867454570648),(612,7626485626920758319577906935300162),(619,1013425378637856907),(622,4462511427655165534861947929411616),(627,30226576963107594317611036),(636,68917073725751215135105169),(640,1026942224498704541),(641,136903694672053),(647,1089992070465749194),(648,7084234350619175419937),(656,116009685147786),(657,75264635345095707097440450),(658,1982691),(659,125903880405126),(662,206716307021912),(669,12886425664),(674,11437373169657520111647),(675,8597223194669492920498),(676,12987016787981636984849),(680,8523418197380820164758),(681,131956832059439),(685,13577312604388663763017),(686,2454431560583041301546289728946210),(687,1035943925054292115),(689,133605495554226),(690,7158178974346951868550),(691,136905372803299),(699,1117024664621465800),(700,1117024664621465768),(701,1080992019110232232),(702,72544072590572630381633702),(703,194621410746467),(709,500915750973232424705161973518060919259202),(713,131957301805228),(722,34156139369260888915304480),(729,963870386016215063),(730,100616656593031),(733,6715331001493094449206),(736,1089970077414260850),(739,927843785403801681),(750,1675403390463148084),(752,1121529913046376658),(753,1121529913046163637),(757,864777999537930287),(758,1117027414004367540),(767,4464634531228745654297),(781,14351864145614343323654),(782,1008893738108371040),(783,14499438098204019736582),(784,14315123789751604543522),(785,14942159955973048975366),(786,15089733908562725388294),(787,15089887040847405711394),(788,3449143),(789,3023169),(790,3514655),(791,3547439),(792,3350805),(793,3449113),(794,3514649),(795,3547417),(796,3416349),(797,3383583),(800,1121530462063755417),(801,3547423),(802,14499591248083033849922),(803,3187015),(804,120960171851915),(807,3350823),(808,2398292928205697630240),(809,3481903),(810,9150548936445525671993),(811,61056435924611024069853206),(812,282270278373146871828672757766),(813,3055923),(814,2892087),(815,12618036865563303231567),(818,3547447),(819,711649014735487006),(825,3547457),(826,1040449725516685447),(827,282280555201983913344918634514),(828,14942313105852063088706),(830,1089951383434608754),(831,1080944184179867760),(832,15052993570294320398402),(833,702641815480746012),(835,1080966725309087856),(836,34156139369251542462447686),(838,3481935),(839,326709291889925485768097604504792905023518),(840,3187027),(842,8929066404872709161106),(843,2810177),(844,3449175),(846,3514711),(848,67705712670180088998838368),(849,1116972981198831736),(853,299615645461932316529529192465),(854,80273610948714),(858,3383655),(859,26296202859679909463449626),(860,3481959),(863,972895730502123655),(864,11142297321521979711530),(865,116011027513491),(866,1884387),(868,36574175493949131160223792),(869,14161272979),(870,74961702814824861019668632),(871,6494033124652764766344),(872,136351925592128),(873,1801504180029521972),(875,16711983320),(876,1859759),(878,1896081971361808440),(879,136355885244595),(880,36574286156398625823326246),(883,8892357587952666812610),(884,31133418915283601272815641),(886,3383631),(890,9187505493131415535776),(908,684627416971264024),(925,968389380350853254),(926,8929066404873044705419),(936,8486340030308973068315),(942,12550660119),(943,16241639454),(959,8929188018558074314926),(960,1585381974309830744),(962,819735405792378934),(964,837749804301860922),(966,864771402066083904),(967,1950089428668399638),(969,927821796849270862),(971,963869287847886934),(972,1008886590141939808),(973,8965959893570152513674),(974,842270998531358858),(976,1013416031379914905),(978,8539496118570289373311757392994342),(980,238048629882912),(982,4169450593402942259232),(984,75264044999737504878420162),(988,8486430102296889712670),(990,1121523315305357481),(991,6715326495144419672203),(992,869296444452053046),(993,118208171556999),(994,972895730904776839),(995,1116992773347090489),(1016,8265105217604838694970),(1019,7464540800160039567491540285898769),(1023,1982650),(1044,133605831123122),(1078,34155991763778153507848224),(1097,133605160050886),(1098,810742502202245148),(1099,968361341193633816),(1100,12322934001327489499206),(1101,196819561537603),(1102,196819561537571),(1103,1026942225639678146),(1104,837753101695328313),(1105,1445673074652561430),(1106,9150621011627119288416),(1107,9150593972441799458873),(1108,871584749913088801011032358944),(1109,3449209),(1110,299615645461891771489036132384),(1111,299616552525258935523852427281),(1112,1292599621294161976),(1113,8412692696941886718105),(1114,3383599),(1115,3088671),(1116,1697978562063826976),(1117,299615645461932312132019552281),(1118,36574286124865180886564896),(1119,12986944725439260139551),(1120,13872496542763753201752),(1121,41210936167634352093658841319609720854),(1122,4464580488031405129753),(1123,8486466127797655748697),(1124,36573843430029008950460454),(1125,8855148803293056737310),(1126,120960037634187),(1127,100617260548153),(1128,1026940026280878283),(1129,6752197464743073595478),(1131,990905181410640010),(1132,11806425149669892284448),(1133,101167352135703),(1134,87971601784967),(1135,8412683683694915035271),(1136,1008911880251637793),(1137,8965991420966902775942),(1138,123705729663121),(1139,118209782210714),(1140,11437526296992653131814),(1141,837771247731761298),(1142,123708011438230),(1143,121508920557632),(1144,8412728728487013384346),(1145,1121523864993988761),(1146,136905506832562),(1147,1013424278857834649),(1148,118208238706841),(1149,963850593868234838),(1150,55314591967526261657600136),(1151,3514721),(1152,279803768724178326555694850080),(1153,927841582420713503),(1154,1085473625350676640),(1155,1085491218744606873),(1156,86322065752122),(1157,6862904954082770862138),(1158,15101198496),(1159,8412728721340187803801),(1160,1026944424931295426),(1161,13893214362),(1162,1026944423119028378),(1163,105558351282222),(1164,8412728724089973891266),(1165,878304192523108507),(1166,1802435),(1167,3383607),(1168,36574286156372784414244886),(1169,1445722008624758840),(1170,2629943),(1171,19647073926779507122053142),(1172,2810167),(1173,1292563883072208918),(1174,1876188),(1175,8302012230850764619936),(1176,2810143),(1177,26599578080260235488083990),(1178,3383639),(1179,3088727),(1180,113256811585567),(1181,1040432131183337622),(1182,125359158264002),(1183,9150593984536427307062),(1184,12654903332112488210463),(1185,1876193),(1186,102815075917963),(1187,14315123807345938333762),(1188,87971601784979),(1189,842261101920067731),(1190,136905506881720),(1191,133606032556210),(1192,16309330098),(1193,194068164771872),(1194,12550660246),(1195,118761685704851),(1196,7932924192900087103622),(1197,102815008735371),(1198,14430003350),(1199,1117015867320197303),(1200,136905506963634),(1201,118208238706835),(1202,29319698112943136233275424),(1203,72846193360509896266252482),(1204,9187564039927108223160),(1205,136905507012824),(1206,2744607),(1207,2941271),(1208,8929215041255417430220),(1209,1094506665947603148),(1210,120960373612683),(1211,13208413754460270542886),(1212,544988887400325145),(1213,16309330130),(1214,16711983288),(1215,842274297670213779),(1216,3481969),(1217,123615100291544634567647238),(1218,716158662750707862),(1219,968361341596418201),(1220,118208171557017),(1221,1035929631336022183),(1222,7933032288087505436807),(1223,65289669010057027776749704),(1224,9187573053174482272450),(1225,12550668447),(1226,13872496542762679066649),(1227,55616823422433217888854151),(1228,1116976274834137143),(1229,8412728729037172129949),(1230,120960373448863),(1231,869295894897696928),(1232,13872496542762075086873),(1233,10671570967),(1234,13208332681418425950255),(1235,74961665682618988334882871),(1236,11806461178466844147744),(1237,13872496541113814548536),(1238,7933032294136094572679),(1239,7084261359569871495198),(1240,1116999922856960055),(1241,1026936177319018690),(1242,279794095952431733781381193750),(1243,2398328961401299927062),(1244,68916704763853643288092819),(1245,1008885487811026975),(1246,1008893187614048303),(1247,120960373448851),(1248,115462278439071),(1249,15839494325),(1250,9150675061427435962580),(1251,1103514963975757970),(1252,7121204408760111603852),(1253,102816283967647),(1254,1597594),(1255,1013416029702013078),(1256,1080959577744744497),(1257,8855301948225745174700),(1258,1116998270905163831),(1259,133605092835482),(1260,3449191),(1261,8412728729038313152706),(1262,118211594215559),(1263,8412710711340798935190),(1264,936862535503896711),(1265,968376735967305887),(1266,927847086018789423),(1267,1103501219409182857),(1268,102816485294234),(1269,8412728726839155589314),(1270,968389382498336903),(1271,9187505493132019597506),(1272,13872496542762007986201),(1273,7084382990303103352984),(1274,75264635363109006095352008),(1275,73450729886136376067539078),(1277,102266796662930),(1278,1121502422369714342),(1279,8892357587952331268290),(1280,10738720907),(1281,299615645461891771488432029721),(1282,1094477526070509718),(1283,9150598488137598763160),(1284,136905573081145),(1285,8412728728488221696160),(1286,1094477526070542490),(1287,106115221528736),(1288,123709823721632),(1289,1117025764334338265),(1290,614086269569752754112901161119),(1291,1121530462131003561),(1292,123705729695889),(1293,3579082729848245190688),(1294,12987016787981636993041),(1295,1099011914909311159),(1296,133605160050838),(1297,819734302320672799),(1298,133605831123098),(1299,1013412731167121555),(1300,12986944727638752886809),(1301,136905573990569),(1302,118211594494102),(1303,1400655221998616608),(1304,19647110851799450076315670),(1305,1892398),(1306,819734300642893855),(1307,819750799357165599),(1308,26599578134303431016529942),(1309,1292586425544015904),(1311,120960373383315),(1312,14094540954),(1313,806231205188165770),(1314,10551929440923711389721),(1315,1094498968359362743),(1316,1013430876196315281),(1317,16376365229),(1318,990907380568522946),(1319,1117015867454570701),(1320,4464634531777360625696),(1321,8855450584058294812829),(1322,1544788004408262688),(1323,29319698144468883111936022),(1324,8412728726838417309849),(1325,29319698112917294823981078),(1326,10551803340134145040406),(1327,819754099772031030),(1328,711654513233231905),(1329,87421443293329),(1330,1855545173246074912),(1331,10738720925),(1332,10671595665),(1333,716157013416132753),(1334,1544765462205054998),(1335,16926990841650492131721238),(1336,13577312604388730871887),(1337,26599578080272879938953242),(1338,1089994819244777677),(1339,12987052816778052313120),(1340,869295894494970001),(1341,1035925232752582790),(1342,1094477526137757862),(1343,37887561959358563428460754992710779024),(1344,6825840306605026451488),(1345,824251651682672790),(1346,29319661219450040407744537),(1347,238048629948448),(1348,1013428677374058641),(1349,1117010367815549017),(1350,134156526518476),(1351,10671570977),(1352,1121528264047395029),(1353,118761685926023),(1354,1094493471136735379),(1355,7674638261116055158919),(1356,1950088878576943126),(1357,69521204589670402503540930),(1358,1121523865061089449),(1359,111225344855148633803726895),(1360,1121520017039089872),(1361,8486331036855090659496),(1362,9187573055923261432008),(1363,10551929453568162258970),(1364,130307229155533),(1365,289712427268365160154757873716),(1366,13208413754460270772294),(1367,12618009843415447429145),(1368,1008893188419747873),(1369,1121530463808970968),(1370,1121523865061171353),(1371,133605428011155),(1372,136905507045596),(1373,9187573055373639614631),(1374,1026935627563204762),(1375,864778000075071521),(1376,12987606835949485096992),(1377,36574286156395326617550880),(1378,133605831155925),(1379,136904768413877),(1380,115462278439051),(1381,75264487735107721721610434),(1382,11437373169657520209951),(1383,16309387477),(1384,100616052662425),(1385,133606502310101),(1386,4464580488581832179744),(1387,515044718053547159299254468744),(1388,9150593984536695742522),(1389,98417029406867),(1390,9003074082841747325122),(1391,100949475365906288218857546),(1392,1040450275608510671),(1393,87971601817739),(1394,4464634531777360429081),(1395,96718234826095207838384153),(1396,8486331036855090684078),(1397,616567892451844588970341572791),(1398,118208238706823),(1399,1089992070465708237),(1400,9187541523577433555138),(1401,8265010628267090763823),(1402,569517707961641409315949715604),(1403,9039449580055466278944),(1404,26599578134303431016529945),(1405,1026931779137937547),(1406,111229477430235300407083097),(1407,842273746773524627),(1408,10738720791),(1409,188570606698528),(1410,968376736504135827),(1411,100616052662407),(1412,927841588460568607),(1413,1445708812874612768),(1414,14765605011),(1415,123705729720474),(1416,134156727894231),(1417,34155991687204313848217632),(1418,1117025764334338260),(1419,123707608785053),(1420,133605831123154),(1421,3579082729848245190685),(1423,7933045809333962793113),(1424,1121523315305275561),(1425,1441205211435040793),(1426,1094477525197996179),(1427,869291496448450713),(1428,133605831139541),(1429,133605830860978),(1430,65288746528717261354746001),(1431,103375628089503363965288518),(1432,120960373448883),(1434,1121520016703463627),(1435,3579082729848245256224),(1436,194068164837408),(1437,133605831123131),(1438,1855604549021794336),(1439,106114214731921),(1440,15532703509397612847192),(1441,12618099930801560543254),(1442,1950141653927059482),(1443,936828446482432033),(1444,9187573048775697686722),(1445,133605830877331),(1446,1445708812606111776),(1448,12987052816778589241376),(1449,1117025764669882573),(1450,1121523865060974745),(1451,1121523315305160857),(1452,73450582312183234219262006),(1453,869295894964723857),(1454,1008923974476701785),(1455,222109201236019),(1456,1013423178809352239),(1457,968388282987135111),(1458,1026936177184751770),(1459,1103514961828012178),(1460,120957755932811),(1461,6899906535768877908119),(1462,873796744135131270),(1463,8966135548799832473746),(1464,8486470663288824971398),(1465,8486470661086043594886),(1466,96218677297201),(1467,133605831139506),(1468,8966135551548611543186),(1469,5866771764703841624203),(1470,1441187618107924497),(1471,968391031765778567),(1472,968376734960574611),(1473,711652309847171095),(1474,69823878766432928203858114),(1475,8929264569304701395113),(1476,15369437304),(1477,128107534688406),(1478,1445686270402904102),(1479,1441214007527989280),(1480,58035339248028071444095009),(1481,13557293213),(1482,73147908202978552159813771),(1483,34154552692529633180205078),(1484,963870386017198219),(1485,13873054991866326212696),(1486,69822624248208381566926986),(1487,134156727926962),(1488,133606099624114),(1489,7896138811486837784735),(1490,8486511180284925698087),(1491,8966144552701491953818),(1492,6899798441129537486876),(1493,1982693),(1494,564568668145920500156685615261),(1495,1049465171377447046),(1496,1035947225669755014),(1497,1121529913046163639),(1498,927843788424085562),(1499,1080943082922958895),(1500,86871082917935),(1501,113260302041135),(1502,13577312602188029632529),(1503,1008893184392683567),(1504,12617969311018801094687),(1505,716156463526002742),(1506,7600896314770914394139),(1507,113261375897744),(1508,864777995175854127),(1509,927847086958313519),(1510,8412584591307564245127),(1511,73147133340642768407642226),(1512,564559297937638673671957897362),(1513,837756402579759239),(1514,990907380434223279),(1515,810742502202261534),(1516,864790096045736000),(1517,532370438769445160685529145479),(1518,102815008759955),(1519,36574286124867380446691360),(1520,58035339121917383789772833),(1521,833254452421148825),(1522,8486466149785069477952),(1523,65289410570967669760229511),(1524,101716571013289),(1525,1080977169931051089),(1526,8264857502583775559738),(1527,1099011912761753775),(1528,36574175471427282584936465),(1529,8264843959342521901081),(1530,684626313499369496),(1531,968361891486474387),(1532,445712520104100278015999426576),(1533,115462546604170),(1534,968374537145409671),(1535,1121502422503882858),(1536,71637267540893617756922050),(1537,819734302320672815),(1538,118210050646151),(1539,102264245706799),(1540,1974499),(1541,73146911988722732079726738),(1542,7600878270131204579382),(1543,1121502421899878560),(1544,65289927304997658451706002),(1545,788223404620783751),(1546,8412728724089973784721),(1547,12987016787981905813536),(1548,1013431425616298014),(1549,13577348635934797389872),(1550,111225640025577860217970735),(1551,66498557859614067449282694),(1552,34155733468823776118824992),(1553,7490215850328657715346),(1554,9187564044325960261826),(1555,12483543070),(1556,75264635322574957832405161),(1557,8892357580805304238225),(1558,120960373448861),(1559,1116998823010697336),(1560,9150404799260976144438),(1561,1121523865061171383),(1562,7305734908138126114951),(1563,87421443252359),(1564,1117015863091470423),(1565,120960373604556),(1566,5829855740962542395422),(1567,869295344739156113),(1568,16241590296),(1569,79171951386655),(1570,873790147602333830),(1571,1117015867252736089),(1572,7896134288640320413774),(1574,70428415467721786926940354),(1575,1008923974476578905),(1576,8929233021562488823895),(1577,133606099534002),(1578,8929061902373466046630),(1579,968376736504078470),(1580,1121522216330772632),(1581,14094123101),(1582,8855364996965891448886),(1583,918845935957803149),(1584,7121262966551994310710),(1585,8412728714191080497306),(1586,564568668109031520007813087392),(1587,68917073721255315042222240),(1588,12987016787981637378080),(1589,108202698242195238399959087),(1590,1008925627905581208),(1591,824246703410618515),(1592,75264635363083714307678358),(1593,7084252339176946802713),(1594,1094500067199631499),(1595,824246703410593945),(1596,12953313437),(1597,1099011915244781735),(1598,58639691477383589835980938),(1599,8265069165717538734161),(1600,1117019159009247337),(1601,1116991675178483832),(1602,8855401009271242760281),(1603,124806650757288),(1604,8412557571359201657000),(1605,1089973376486047912),(1606,9150548930945954291766),(1607,13872496542763753201720),(1608,133605160050823),(1609,123615100178952994481725446),(1610,120959836577949),(1611,68915893003520062491336849),(1612,1094477526137757831),(1613,68915671629080378624761991),(1614,65288783485251954930753671),(1615,75263934283211826116313222),(1616,8855148803289835233310),(1617,10335526995),(1618,69823878640316744065187990),(1619,72846193360509894789431449),(1620,1121521114201645228),(1621,1094498966815826101),(1622,995411530085949638),(1623,98967590600810),(1624,1026919682631098536),(1625,927840490828922958),(1626,8486430115490425069607),(1627,113262180294687),(1628,13825949774),(1630,102266662387880),(1631,106394401359084189374939168),(1632,837768498281513075),(1633,1094492917622554763),(1634,136905507012792),(1635,1982657),(1636,134156727894211),(1637,1089973374204067974),(1638,1008905284121591904),(1639,702645114417979425),(1640,1008885483583037465),(1641,1035926881885814886),(1642,86871083139119),(1643,9150620988537844391975),(1644,1089957980906864687),(1645,1094500068206264470),(1646,133606300901577),(1647,133605092892873),(1648,87421510426759),(1649,1441187618577702937),(1650,9187406391946964574286),(1651,1099011913835569335),(1652,972895731106341011),(1653,124806113878154),(1654,123708011438234),(1655,963857191340261423),(1656,963865988373282902),(1657,64683435023644910116978774),(1658,7896048721895929536559),(1659,1094477526070509591),(1660,1288112508703596570),(1661,133605428256915),(1662,1121530463808970936),(1663,1121530462734844057),(1664,8412728714190879137937),(1665,963817603619627039),(1666,96768768688167),(1667,117570471175457090184601610),(1668,68917073730263064254103705),(1669,14362820694),(1670,74962330067183107373793433),(1671,9187577559522083152025),(1672,136904835883177),(1673,2398324455051685470230),(1674,75264598415572713063514265),(1675,5050926650845589515663179785642129),(1676,10671595553),(1677,8412728728487013326993),(1678,117659488927822),(1679,299615645461932311582263738393),(1680,74961665925842512922214550),(1681,7674714826158548066440),(1682,14942159963120948469778),(1683,950361788171845811),(1684,1085491220019675281),(1685,1085491220019667089),(1686,7896026205551489368087),(1687,123709823778905),(1688,963849490866495535),(1689,8412728726288393060512),(1690,73753441132027985081565363),(1691,1089998668676251814),(1692,100615985504289),(1694,75264487744095128357609640),(1695,133605830877365),(1696,7969822186296535220247),(1697,1121523314298642585),(1698,12282405030),(1699,68917073743773313179074713),(1700,8929287102148124500114),(1701,8929061902373466005673),(1702,1441218405574565920),(1703,9150404801458388541468),(1704,96718529974000387191210001),(1705,11677196305),(1706,226503757856800),(1707,170978420654112),(1708,102816284008587),(1709,1099011912292032595),(1710,792713258406576209),(1711,7158178965549248299142),(1712,188030850195478),(1713,113261375471647),(1714,11677589535),(1715,108202661326189092844003375),(1716,37222765357876322879662716567262773396),(1717,960671696029278924051612762146),(1719,963853891262038105),(1720,871584749912597875665628561425),(1721,1117005968963780728),(1722,3210026233041166532633),(1723,75264635291046463315312792),(1724,927841589400092719),(1725,87421711687819),(1726,1089957978893312047),(1727,75263602025642968384438417),(1728,34155733486843122430631968),(1729,123157853044832),(1730,79171951124511),(1731,289712426013869455805281026054),(1732,15369650290),(1733,16242032718),(1734,133054731771935),(1735,1089970077414260843),(1736,45944568216195854194188321),(1737,34156139337725794375295008),(1738,9150404794861318774800),(1739,106692167985821077882535953),(1740,96723215973965195295186976),(1741,1080977170870698031),(1742,8153897778126350909472),(1743,133057014005867),(1744,16242311280),(1745,133051510808623),(1746,7158165463545855164550),(1748,133050705985670),(1749,16644980856),(1750,133054732681263),(1751,123314123386407213708361757),(1752,927843788423381039),(1753,133605428486346),(1754,36573585126071831024295968),(1755,927843781712404511),(1756,130306893521050),(1757,113262181335071),(1758,8966158054153451397289),(1759,11843201539279130247199),(1760,7674768860558251925640),(1761,240186664156269352916145717279),(1762,125356876300427),(1763,55617266144289887205113992),(1765,1932165742687092768),(1766,702640713217089569),(1768,1022417731935420554),(1769,68623707732133345900019043124610875426),(1770,113643491624268673533354039),(1771,9150512902143969075257),(1772,74960116241692341310070841),(1773,36573585126071831024304160),(1774,100616052662419),(1775,3579082729848245256221),(1776,1121530463137374361),(1777,1121529914052772009),(1778,1396214294466838550),(1779,7084252339176946802719),(1780,16241918016),(1782,6862891410292029530143),(1783,14362239062),(1784,16242098262),(1785,86868532781103),(1786,16242180192),(1787,7084387477404552478753),(1788,1117005966950203439),(1789,16644522104),(1790,7158160953350030549130),(1791,16309305525),(1792,12483739702),(1793,123157785436256),(1794,15033909344),(1795,1080990368030638219),(1796,11677589521),(1797,10551974491763392094230),(1798,8928926776787827171359),(1799,1116971880478793759),(1800,8855301930079440609313),(1801,864774697848676383),(1802,711652310518341665),(1804,711654513232846881),(1805,8855473044873370263623),(1806,9150512885652569923662),(1808,8929093428670369226921),(1809,7895891089862395871265),(1810,842260551761551505),(1811,711652313672720417),(1812,1089973376754573478),(1813,927847080649941023),(1814,6789212565475876470904),(1815,8929093420972781052018),(1816,75264598415575460902961320),(1817,9187573048775898833064),(1819,616567590146598210915469172888),(1820,64986515001748312434982998),(1821,16107651184),(1822,1859791),(1823,1581224),(1824,69521167673662056447795350),(1825,15436562534),(1826,5801279234161443803717103689916438),(1827,8486430081957669707854),(1828,46849454592792328503812118),(1829,9150593986187239162008),(1830,1859751),(1831,8929188015255713890442),(1832,8929151952371149709393),(1833,1040450275608486038),(1834,41210936217145906895905963693830430752),(1835,100615985504401),(1836,16443326618),(1837,12483493912),(1838,1117005966950203423),(1839,8412728721890346549408),(1840,8966153550553756680331),(1841,34155991763778151293124625),(1842,1094477526070583435),(1843,16242229350),(1845,6899906537966827364490),(1846,842273747310370954),(1847,102816619544723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577744,get4 s2577744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122c24884851a15 0x36c0c387208cf7 0x5b409681690e86 0x1bde6f387648dd7) (w 0x22b41778b970e2d 0x18ec59e84d491ab 0x309c51c815f086e 0x2ec46a80e31a16)) (q (w 0x27e6307870c91ab 0x86c0404a3d9caa 0x28f416b821b94f6 0x21b416d840111aa) (w 0x47c2ac88ad1cc6 0x50c026805504be 0x58411f81570a76 0x1360ab8e43083a))) (q (q (w 0x342c24380e31cb5 0x1342458491093e 0x183c356404d82ae 0x235604f84878f12) (w 0x1e2416a860f1061 0x314c3ff4789827e 0x28f60a580a5014e 0x4d427a891d05a9)) (q (w 0xb6c46a8789147a 0xb5611f8e43115a 0x1e2604f88d30e31 0x19ec05384471995) (w 0x124424f8d0b0f12 0x107429d804d05aa 0x1c52026c16102ae 0x1ce216ac12d01b6)))) (q (q (q (w 0xb540b447898272 0x4fc34142d58f12 0x4d439c47898262 0x64c16a87890cce) (w 0x1340b6818d0302 0x55c0b0841d0a76 0x1340ab8e3a809b 0x9bc6c78bf8809b)) (q (w 0xb340e2825500f6 0xc9c19a83310666 0x1ee00682351cc2 0x195c1ec82f71c85) (w 0x36c623807b1a16 0x5ac47381670176 0x1ee026850502c2 0x8d419382971bd1))) (q (q (w 0x8d45ba834e826b 0xb562c989c482af 0x136c26c83d7087a 0x305c24884e11be2) (w 0x55c33888ff0a1a 0x7f42cf8d8b080e 0xa5c09a8bab1b8a 0x58411a83270666)) (q (w 0xb5c16d834c826b 0xbda0abc97703e2 0x1076282865707b2 0x98c29e857f1835) (w 0x188432586b303ee 0x187c31282ed05d6 0x14b446085f70c36 0x2604455889b113a))))) (q (q (q (q (w 0x1a9435486a70d6a 0xf6465c452d8ab2 0x142420384e109b6 0x31c296457f8a1a) (w 0x15fc023841d019a 0x188622387fe883b 0x38c0ab83830912 0xbbc20e8d0b1cb6)) (q (w 0x93415f85590bee 0x1a9435a86af0ce6 0x390c2bf86a71156 0x19ea0abc53b184e) (w 0x342c72d80e30c42 0x4d40ab8491093e 0x1ee026816100f6 0x14ea09ac43f0b9d))) (q (q (w 0x167c17b41578292 0x10762e3850c85ef 0x309c06680c70a5a 0x934282859f05ee) (w 0x230a063c2bf1a16 0x111c39d80bb01c6 0x1542cf8c270ffe 0x1ec02681490286)) (q (w 0x342c24880c6819b 0x5840ab8143019a 0x13403d8149008e 0x1ee03d81491c86) (w 0xc9a063ce390e31 0x3364e681d303a2 0x7740f080ff0631 0x11c44af80c71b4a)))) (q (q (q (w 0x55e0668486818f 0x14d457f81fd1961 0xbde5238a1f0146 0x26fc27089791881) (w 0x2b5206ac0d50146 0xa5406a82cf05b6 0x32c40fe8de90922 0xccc17b8df11756)) (q (w 0xa5419383310d8a 0x1b145a587fe81ab 0x3562ac80d5059f 0x7f465882f71755) (w 0xc9c19886c50666 0xb3c074829515fe 0x182c17b88828a5b 0xcc4362887f0666))) (q (q (w 0x3547218295064e 0x1340b081570a5a 0x33dc51c40d580f6 0x291c1b38437039e) (w 0x199c6d4815783aa 0x47c47d8491028a 0x14b628280c7090e 0x7c416d851f0dc1)) (q (w 0xb6416985d30baa 0x147e2ac87ff0b9e 0x173c16985d51501 0x20443fc860d1106) (w 0x29c0a3867b0a3e 0x35429680a5013e 0x1ce203dc16100f6 0x35637b818d0302)))))) (q (q (q (q (q (w 0x147e5c88d39066a 0x1c52296c4f509b1 0x1bac096818d0326 0x604333457f9a72) (w 0x3545f081330b8f 0x171e2e3878c8267 0x4fc3c68d391b21 0x15fe0b681670afe)) (q (w 0x147c29d8181184d 0x58403d851f8afe 0x15fe14b8da080f7 0x183671d8235064e) (w 0x1b1444382f71b3d 0xa541988333064e 0x1343068e3b0cfe 0x1a1c71d404d80f6))) (q (q (w 0x36aa026c07b009a 0xc9a03dcdfb1cc2 0xcc417b460d8472 0x1b14445860b1122) (w 0xa5419382410c1a 0x37ec026807b0d46 0x524351407b809a 0x37ec03d804d028e)) (q (w 0xec040404d809a 0xa642af85d280f7 0x157e0e9879c85ef 0x1ee388807b0e69) (w 0x462306c4010b6d 0x201a310c3b9077a 0x39843ce46e197ca 0x182c38646eb852e)))) (q (q (q (w 0x16dc21686f78e22 0x185c50d825704ba 0x2eac2708dc50ae6 0x1e7414a80cc8c2f) (w 0x12140718c40819b 0x122c248849f1be2 0x37a41c080cd0c2e 0x2904278823f1756)) (q (w 0x1344e6816109b2 0x1e7c417855c8c2f 0x93c03d860b0a7e 0xbbc1a7825704b2) (w 0x2c0c33986b905d6 0x1024201869f0d36 0x114426e84730802 0x10dc6f8844f070e))) (q (q (w 0x33543058cd8849f 0x11fc23d83cb007e 0x100e4598d6884b3 0x100c0e080831775) (w 0x16bc2d685b104b2 0x10f44738381055e 0x24b44e68505049e 0x3102127cd8b1bd2)) (q (w 0x16bc2d682590806 0x10f44738381055e 0x93c248849f1be2 0xc9c36f86191cce) (w 0x1441ec8dc5066a 0x58406686c300ae 0x185c11f89cd0a0a 0x1344968b5309b6))))) (q (q (q (q (w 0x362c4738da2849f 0x3343618b950b2e 0x93c266823f009a 0x1342cc87ff0c2e) (w 0x11dc05d82d6819b 0x301c1c3842d0436 0x24d445585f505b6 0x124428486a50d4e)) (q (w 0x28ea10dce43047e 0x309c72d8e45093e 0x336c47380bb01c6 0xf6465c821b1a16) (w 0x2e9c0e985d500a2 0x174c2e584e109ea 0x1364520897b09be 0xb3c11f86c5139a))) (q (q (w 0x165c65c40518dd6 0x1a9449a8473070e 0x86e26d84e10a12 0xfe2b9803f0795) (w 0x2a8c2c786df0c31 0x131401f8cbd0632 0x1e4613816b01b6 0xe1c26e8401180e)) (q (w 0xf5c63a8cb9074e 0x34fc4e6850507b2 0x86c266892d047e 0x390c21b84471a16) (w 0x289402681610dd6 0x77465e403f8d8a 0x124401f821b83be 0xb3c02884471a16)))) (q (q (q (w 0x34fc4e6804d0dd6 0x1342cc86c5019a 0x14606388fa807f 0xfc0a381491b51) (w 0x33631083a4818f 0x174a063c0c70ffd 0x55a053c0a5014e 0x52402886670922)) (q (w 0x47c2828161028a 0x309a028c0c7007e 0x121c0a1815780f2 0xfc02685971972) (w 0x1b140538051047e 0x1342cc803f018e 0x6540c986ee807f 0x5040c68ba880a3))) (q (q (w 0x4dc09940c797c2 0x634341413381aa 0x58428f803e826f 0x1d0c0c586fc807f) (w 0x604407424f9b9a 0x106c28a42598ee6 0x114652583448807 0x27ba26ec0eb02d5)) (q (w 0xf4c1ff451f87a6 0x15ce0bc87268abb 0x5aa2d8c3d907fd 0x8d419346178286) (w 0x4d62f281348c43 0x2e52375c9c71519 0x13523c4c00d0292 0xd8c240489b87ae))))))) (q (q (q (q (q (q (w 0x50c324489d86ce 0xdf41f4850e8c93 0xb6406d83189187 0x7740e781d31b4a) (w 0x50c46641e183c2 0x3a60748b72919b 0x234e1eb814909b5 0x26fa28fc3650a3d)) (q (w 0x226c61d48d58892 0x257e12f85a69137 0x25ee1b283d313d5 0x2c4a4e2c3d90f11) (w 0x2e0c6964a3b84ce 0x105c4b98918947b 0x2c760c486ee95ff 0x298a599c9e3064d))) (q (q (w 0x110c61d4b3d81ba 0x63c3784b4f86fa 0x2c7438a4b73830a 0x2dd65cc816a963b) (w 0x14525c8c24500cd 0x22745c24b95995a 0x27cc2e64b859126 0x1c324f9c6051456)) (q (w 0x50433f4ba9977a 0xedc240413d827a 0xd9c00a8b6e876f 0xfbc55c448186d2) (w 0x2f9620d8aca97c3 0x2e25fcc1411431 0x306e08a811b056a 0x1f3a58ecb731639)))) (q (q (q (w 0x1b46ca4b7393aa 0x5f40b986f09897 0x1cac668876e8de3 0x6044094c539c4e) (w 0x332e3bb8cbb90ca 0x1d0c390816f0ec9 0x33560bc871499a3 0x201266cc0ed16d9)) (q (w 0x2fc4514cf782f2 0x1b437e4d2d99c6 0x1cac0c787069a77 0x15c454e405180a2) (w 0x35a6215851a953b 0x33524fac6d713e9 0xc244cf4cd582e6 0x2a262158a88933f))) (q (q (w 0x201c3b5817d0e05 0x363e1cb88de9adb 0x202c3a681730edd 0x24ac0af40d581aa) (w 0x2c406b81149257 0x1dac20387789b23 0x1afe07886be9b4f 0x202a6d5c25f0695)) (q (w 0x5a288c0510a22 0x6f46b44dc982e2 0x37363e383509ad3 0x1ce26e7c4071c21) (w 0x334466a8717030a 0x102e2058b1299a3 0x335638581f30df1 0x1e72674cce91821))))) (q (q (q (q (w 0x89403e4de791c6 0x4be09789869bd7 0x1c9c0c98b0b15cd 0x2104403884b0faa) (w 0x2b9e11a81d0930f 0x1f8a3d2c2e50f49 0x146a585c88103e6 0x102a70bc42b034e)) (q (w 0x18cc336440b84ce 0x1ce40c486f29c3f 0x21fc45d87308e73 0x21ac0c0877c9c4f) (w 0x1f640c087609c6b 0x391651187609c73 0x38c2155c21f0555 0x6a45dd4e31990e))) (q (q (w 0x1ce637887389cab 0x3322734c37f0f91 0x16341c08cc986d2 0x39c64968ab90bbe) (w 0x28f62d98a3d0ec1 0x11e2739c2911c59 0xe1c23c49319262 0x39de03c87689ceb)) (q (w 0x207273cc91b1399 0x39541ab4e779cee 0x126424e86809cf7 0x12763398ce28933) (w 0x155273ecb8f1465 0xe862b58b210742 0x1f1273fc3c90c0d 0x70403e47c581e2)))) (q (q (q (w 0x5245b582549d03 0x99c3884b6b846a 0x1400680f49d07 0x236470f81009d0b) (w 0x404045815e9c3f 0xf4c5b1408b817a 0x35f66be87c8817b 0x30dc0b2812b0cf9)) (q (w 0x1d5c0ca871116f6 0x1dec0c98735031a 0x19f25bdc16d0302 0x2dec06980d91af6) (w 0x1dec39a87570e22 0x6040c9818d032a 0x364069867c96f7 0x1cd4744ca011d0f))) (q (q (w 0x5b468c8757030e 0xc2418185c09d17 0x3a3e03083571d1b 0x184747827b1c5d) (w 0x27242e04e8f8eae 0x1d5c747833b066e 0x5fc0ba87350e22 0x5b4745877b02f6)) (q (w 0x17024e4cb7b102e 0xcec74680b314f2 0x44c01d8e2e94f3 0xcec7468a791c5f) (w 0x5fc0ba87110eae 0x205c0b681650ef6 0x38ba53cc9c916f6 0x1d5c19d81531d1a)))))) (q (q (q (q (q (w 0x5b40bf81750e22 0x29e44e48b7b102e 0x2dee0b4877a94f3 0x29e64e4816d14f2) (w 0x29e439a817b16f5 0x14624e4c16d1392 0x30cc0b04a7989de 0xd5c0338dea96f7)) (q (w 0xcbc645827b1402 0x21a40b684250672 0x60c388833d1392 0x38343bd87350eae) (w 0x21a40b6890d067e 0x21e46864c339392 0x2724434816d1072 0x322e619830d1866))) (q (q (w 0x39a26f5c16d141e 0xce42e08bcf04f6 0xd5c41c8879121e 0x27244348deb1d1a) (w 0x23b40b68c3301a6 0xdfa476c9c910d2 0x170220bc519082e 0x5c4388827b0672)) (q (w 0x90c476877b0eae 0x23b60b68c8b06ae 0x29643e484fd082d 0xcdc2e0822104da) (w 0xd5c12188ed1a02 0x5b441c88791916 0x88661989c910d2 0x280220bc4ef0ead)))) (q (q (q (w 0x3a1c0b448ed82da 0x1d5a5e7c16d11da 0x2f3c3bd81731a02 0x2724434883910f2) (w 0x1dea5e7c221102e 0x2f3c388817d151e 0x19f2619c221102e 0x30cc095812d11ba)) (q (w 0x1dec0b681890eae 0x205c5e7871102fa 0x385c4cd412d8442 0x61420b4bcf8a2e) (w 0x88440b812d0e6a 0x14b220bc9c910d2 0x146460a845d0262 0x1c443ab8bcf082e))) (q (q (w 0x5e40c781850ef6 0x88440b812d0e6a 0x21e40b689c910d2 0x101c5a6412d9072) (w 0x105e31d8d548443 0x225c53149c985de 0xbbc72b8734969b 0x166c4414bcf8fca)) (q (w 0x5a40cf87351406 0x10345554883825a 0x14242b084590552 0x23fc2fb85f50a1a) (w 0x387c33686711156 0x3a22154c2ef11b2 0x2ec1548735033e 0x4b441b88771106))))) (q (q (q (q (w 0xb945e7440d8f92 0x1434357867311b2 0x4b4206884d080e 0x1cd2206c7c91122) (w 0x127c42e8561967a 0x1036448840d0922 0xa362ee865b0519 0x11941be85a31519)) (q (w 0x165c61d465b88ce 0x196c446845d06fa 0xcc42e0465b88ca 0x21360a284da8f93) (w 0x10dc441c93508e9 0x27c1934bcf8db6 0x5dc3904c33852a 0x51c0518bfa9917))) (q (q (w 0x81c14a81ce9bd7 0x27c2706c2d705a6 0x69c4f24e17926e 0x38be2d785149c3f) (w 0x226a734c45d0c32 0x356a743c4ed0dd6 0x3a2623a8d5b8baa 0xffa745c2ff05a5)) (q (w 0x2d244a64e8d89a2 0x90c12480869d1f 0xfec4b68aa6810f 0x135426c83cd023e) (w 0x25b651e815e8493 0x3a4611c80570f11 0x3a4e39080c30f9d 0x25c23e3c7c716e5)))) (q (q (q (w 0x13ec5a94b7389da 0x3a5e0a883449d2b 0x3a660d38c150a31 0x145a74dc59d1ac9) (w 0x145a74ec4ff0366 0x208274fc4ff033a 0x31343004ea1913a 0x163461d4ea39566)) (q (w 0x3402b8c0a9d4b 0x3a9e30a86009817 0x3aa60088015002d 0x202a11bce91046d) (w 0x1444054e91869a 0x309430c4051999e 0x163c422881d0c02 0x309654e85031966))) (q (q (w 0x362a2fdc5fb1545 0x30962cb8c250bbe 0xa72752cea50c31 0xc1c67280a90666) (w 0x177c4f985cb0b9a 0x362c2cb8c25129a 0x27ce2ca85970d8a 0x309605f8179124d)) (q (w 0x57a672c4930cad 0x341e0b980711a0e 0x25a696c1791a59 0x201a755c911007a) (w 0x30423a4ead9bae 0x5e45224eaf892a 0x1d2c58b876c9d63 0x35ec71288fa9d67)))))))) (q (q (q (q (q (q (q (w 0x2fe447d4e25986e 0x21443b68a27186e 0x2fe61948d0a944f 0x21440b78ced0ed9) (w 0x1ca4196874b030e 0x1e5c13d83570612 0x5b4685832b17f2 0x504033807c9d6b)) (q (w 0x21443b68a071d6a 0x1d2c394818702de 0xd5c1968309044a 0x2fe43cb827b181e) (w 0x2fe60b68d0b0656 0x6340b98a270e51 0x2fe44048d0b030a 0x2c5e58b8d0a944f))) (q (q (w 0x1db2607ca270e96 0x2fe44048c0f1a06 0x2d1e0188b46981f 0x6043948e250ed9) (w 0x1d2c60788510326 0x2fe46858809144e 0x5b40b18cf2944f 0x62c3a5817f0eda)) (q (w 0x289c4288e230e0a 0x388c0bf876d11ba 0x289c382816d10a2 0x2fe60b688dc82c7) (w 0x5f4404826919e1 0x289c3828bf90eda 0x5c446e876c84d3 0x1c140b682690e96)))) (q (q (q (w 0x2c5c3b64269944e 0x1ca40c181770e96 0x58c513870504d2 0x2c5e4a288fa84d3) (w 0x60c3b687291296 0x342c196874b02e2 0x9a4513870502da 0x241c4cd8ca684d3)) (q (w 0x6240be8eb297f3 0x58c1348d0b1012 0x23f20b1ca270e0a 0x342a134c03701be) (w 0xac1e548fd866a 0x11b623680b8944f 0x1e5a5bacb750471 0x20fa194c3290656))) (q (q (w 0x342a607c0790b36 0x3a6c41f4cf3865e 0x34c2681c76d0b36 0xa2c3ce4d31833e) (w 0x5ac05d8b99136a 0x20fc0b38d310e52 0x16743dd859b028a 0x58c67988091a06)) (q (w 0x3092681cd0b0fae 0x1d744934c2584be 0x34c612f81630e52 0x2f740cf8c37162d) (w 0x19cc32a88d8962f 0x138428586af129a 0x42447d89c50c92 0x5140b5816701b2))))) (q (q (q (q (w 0x1c1420a806f107e 0xd1c6988bdd162e 0x1eec3eb81f302c6 0x199414446499a16) (w 0x9ec19442898c5e 0x1c1619788088653 0x2532324cd0b0c92 0x156c1c548fb895a)) (q (w 0x161c2c1838b8a82 0x31430f868510b2 0x1ad44c08251058a 0x19a433788b5123e) (w 0x58c40f879511b2 0x1e403a807103e6 0x7341c5455b84be 0x8bc11e86b51302))) (q (q (w 0x2e3c32886690cde 0x187c35881db0d0a 0x1d403880791a4a 0x1b144b0422f84be) (w 0x18f431482c70516 0x8bc09080c502be 0xb8416e8def10ba 0x23f43a5855b0caa)) (q (w 0x207c3ca88531012 0x1f5c0f9853702c6 0x8be3dd86490eda 0x8ba11ec32906ad) (w 0x8f2117cd0b065e 0x514676423d837a 0x8f63dd823d19de 0x2ec0d189270e51)))) (q (q (q (w 0x5140b1816b02ce 0xb86404825f19de 0x5a439480bb124d 0xca60b181a7162e) (w 0x12f442f86551159 0x10840dc851b0916 0x1e4612883f0e52 0x97c17083290eda)) (q (w 0x8bc428823d1012 0x1f5c0f981631a16 0x51448a422f8f76 0xca66818856847b) (w 0x23ec394422f845e 0x1f5c410865505c6 0x2b2a1c5c80910aa 0x1926278837d06f2))) (q (q (w 0x13842768c1710a1 0x7cc17046b182c6 0xd1c3eb8d0310ae 0x712170cd0b0f76) (w 0xcd40a2816717c6 0xd1c6858cf105c2 0xa2c4e542e1845e 0x7cc12882c1045a)) (q (w 0x22d412f87d70652 0xb6c46c8669123e 0x342c0b187bb045e 0x1d2e0dc890e8e53) (w 0xb1403c8a3d107e 0x21543eb882103e6 0xb6c46c8669123e 0xb840b187bb045e)))))) (q (q (q (q (q (w 0x2a22170c7290eda 0x346c48887958976 0xb86170832890a7 0x8bc16d855b0fad) (w 0x303c42b422f8f76 0x1db41708851045e 0x342c38287bb0e52 0x17a47558d16845f)) (q (w 0xb860dc83070c0a 0x33cc40481630699 0x2aa453888508653 0x1ac430c8a8d0b12) (w 0x17542458d1d0b46 0x22ac4c085f30bee 0x1564194866d0cde 0x2ce41178d0310ae))) (q (q (w 0xca6679880902c6 0x2a342adc3211b71 0x1ac2382c5df1572 0x167c41f87051672) (w 0x58c194885f12c2 0x340c36288090b46 0x342c1178cf31be2 0x25842798704845f)) (q (w 0x8bc16d86550716 0x168c6f88d030d8a 0x2fe2117ccf31a16 0x166442d4329835e) (w 0x378c32a438b845e 0x37c4117885b05b6 0x2da43ce45a399e6 0x173430a8cf5064e)))) (q (q (q (w 0x19a448f82c10516 0x7cc3cb85a3069a 0x302442b883f0712 0xe2c3dd85950b2e) (w 0x8bc42d87d702c6 0x33cc4048d0b1be2 0x2caa117cd0b0666 0x1a021c5c2931812)) (q (w 0x284a246c48d091e 0x26ac3ef448f93b6 0x111c14f45a38fce 0x124c28646558892) (w 0x1eee56989188e53 0x12a2ddc5bb02c9 0x374c239836d0872 0x1a9430786ed126a))) (q (q (w 0x251a025c3870a1a 0x13621b6c40f0826 0x19fa207c4d51846 0xccc00944138292) (w 0x368221cc1fd0662 0x4a21cc439140a 0x18823ebc2f305fa 0x394075867f027a)) (q (w 0x385c75746218872 0x2ddc21b85d510b6 0x182c44685d30b9a 0x221c44782db0db2) (w 0x10e416486210ef2 0x4a310c7d70e66 0x188631082f505fe 0x18823ebc8a30699))))) (q (q (q (q (w 0x215616886218666 0xc9c42a82070825 0x104e2bf84391866 0x82429086c5148d) (w 0x18846cf823514fa 0x104e20988870872 0x10e640082e50fd1 0xa0a2bfc4210a31)) (q (w 0x1d620efc1df03ba 0x2362310c81902e6 0x1f9440b889105ca 0x2176709880a90ab) (w 0x942451c61509b1 0xefc21a48fd84be 0x15ee1e2857a886b 0x115c1f183b30d01))) (q (q (w 0x142c2d485ab117e 0x18944298869080e 0x1cc03b80c50e22 0x260447f815f00da) (w 0x19bc33887350c76 0x1e9c1a78d2d0cd2 0x20e443c8877106e 0xf941e84879825a)) (q (w 0x51c3618bfa87a3 0x295423a4915801a 0x26ae27a8c94924f 0x3ac2509c0390231) (w 0x294c21849c99392 0x28c04e81188863 0x12b418788f3089e 0x15d41bc83770082)))) (q (q (q (w 0x294e0708118813b 0x284252ac3771b1d 0x28bc4744a71833a 0x2243124a2f85ca) (w 0x1036206877a9513 0x2b4e2df85c30bfd 0xb1258bc0bf1369 0x2f8e05f8b6985c6)) (q (w 0x1d44a38c931a0d 0x303e01a807e97f3 0x308e2548cff01e9 0x325614a82971b51) (w 0x217264bcc9706ad 0x2afc395876f02f2 0x5b46298c9710bb 0x31043748d8a957f))) (q (q (w 0x47c3af8e671be2 0x1ba62cb85951c9e 0x1a9451484e11661 0x35da598c15f0c76) (w 0x2cc408f84d90c2a 0x19242278df11882 0x2afc374875f12fa 0x2ec14a829712fa)) (q (w 0x3c406f82c90016 0x37d2324cc9501d6 0x317a324c649052e 0x1ec454846e987d6) (w 0x29d44f747b19232 0x16843d884ed0a2a 0xccc00447b192fa 0x2afe69b856b14eb))))))) (q (q (q (q (q (q (w 0xdf4227832117f5 0x27bc5488b729663 0x2afc3d8859f1662 0xb341478295052e) (w 0x25f401580f10016 0x1ec664a82c90c92 0xcd42db827f037d 0xccc37a85f901f6)) (q (w 0x1b9c488858d0852 0x25f44b484b913de 0x37c324832f0f62 0xa3c64a800b01d6) (w 0x78c6e245f98592 0x25f42fc84230c93 0x25f432446e78592 0x9fc03586f68c93))) (q (q (w 0x163421385b684ff 0xf1c08689e70086 0x9fc11f40438456 0x2a74301804304e2) (w 0xa5c32480fb0ae2 0x4400282cd051e 0x1b9c164897d0bf2 0x128c25680f48087)) (q (w 0x9c630a899c821b 0x37142b88603138e 0xa5c4be804301de 0x10e2fc82c9052a) (w 0x71213fcc8510cd 0x3712213c26f066a 0xb244be8e070742 0x14940218005059a)))) (q (q (q (w 0xa5c07789c50f12 0x3a1c213458d8bf2 0x16345b5824301f6 0x27141eb832f12fa) (w 0x36c0a0878902ce 0xa3c14a829701de 0x109e02185f90592 0x180c086861511a5)) (q (w 0x90c07d82230c0e 0x14147829516d6 0x25f421385f90022 0x2b222c6c23f0592) (w 0x4341f3878908f6 0x4400286150c0a 0x2c846e243e792fa 0x1446985a1021a))) (q (q (w 0x9341f3897d0022 0x109c164858d052a 0x10e02182970bf2 0x2f221f3cc230c09) (w 0x21822c6c673069e 0x31fc433425984b2 0x52460f464997d6 0x11f41d246e7800a)) (q (w 0x1641f883fe8deb 0x4341bb83d50dea 0x1b9a02cc011000a 0x164302810d8c2a) (w 0xc7c190897d0b36 0xb242fc84270086 0xaac62a4059852a 0x9d41ab42c9842e))))) (q (q (q (q (w 0xf5617f8dbc84eb 0x190c46c815f0ef1 0x18ec67c44278ce6 0x8641598cb08bf3) (w 0x1bde06184768deb 0x278416b47b18926 0x279e2cf8cb892d3 0x38140d482cf193d)) (q (w 0x2a8c1ab821d16f6 0x58417d859b14f6 0xb34014823f00be 0x38a41218e72859b) (w 0xbec2f78c3f06ae 0x6f47024a7b93fa 0x29ee0b0805f14f6 0x144c28f8bd309b5))) (q (q (w 0x6a42ef894d07ce 0x58417d897d036a 0xbec71481b10142 0x8fc166816113fa) (w 0x38a41118cc48363 0x6c41ab82850a27 0x58417d82cd14f6 0x166c55d41b1847e)) (q (w 0x6c416b82fb0ffe 0xa120d8c16105f6 0x2102166c357042e 0x8fc0d8805f1caa) (w 0xb342894a7b93ce 0x279c17d8a7b050a 0xbec73d428582c2 0x17c4208161050a)))) (q (q (q (w 0xa164f3823f0362 0xaec57584eb1491 0xd5c61f82431966 0x20744208285037a) (w 0x279c11f805f0362 0x6c60b082fb12fa 0x9dc65942858b2e 0xbec482835704e6)) (q (w 0x8fc0d8816116c2 0x17c4204273850a 0x166411f828504e6 0xb5a0d8c32f0362) (w 0x184c2db427380b2 0x173410f822704ef 0x2ba410e8276844f 0xccc659822714fa))) (q (q (w 0x17342cc85950716 0xa5c604882913fe 0x89e2cb881d108a 0x31245d98ae5109d) (w 0x210407f819316ee 0x17540d88807044e 0xa5c2cb8c090b9a 0x36940a48e60844f)) (q (w 0x89c39382fd0b6a 0xbdc40e83331966 0x16542cb8c090716 0xac50242278b32) (w 0x904619402d805a 0xa162b9876a84ef 0x3a12166c49514a1 0x321c4a742f780a6)))))) (q (q (q (q (q (w 0x283412086f50a27 0x15ce1598219052e 0x7440ea8367148d 0x20644f887208deb) (w 0x18ec4558669069a 0x33ac52349058c7a 0x3461980a304ee 0xb4c2b982d884ef)) (q (w 0x153c4fb4573852e 0xb642b980a70db2 0x9de14b800704ee 0x253e14b8e4d05b1) (w 0x173415b853514e9 0xa5c16c82d30432 0xb642b982771abe 0xa5c4a78a4706ce))) (q (q (w 0x2fbc63d820e856f 0x79415d8d451992 0x136c2768840841f 0x283424a80570552) (w 0xf540a08185109e 0x1d243c9883f0e4e 0x206c42588071966 0x16742cd823f1086)) (q (w 0x2ec13b85b90362 0x36c07782270666 0xa5c15b80eb041e 0x398437a42bb866a) (w 0x3ac15d8145141a 0x21215dc2b704ee 0x41c08580170832 0x8fc0ef8da500d6)))) (q (q (q (w 0x291c414859f06ce 0x149c33381d50f26 0x9dc07a82970362 0xaec11382b70292) (w 0x106448c89bc8217 0x399411f85a107fe 0x2ecc23f8535009a 0x4d43628a470b9a)) (q (w 0xaec113801100aa 0x77e15b810b052e 0x167c0bc8b97047d 0x19fc33387930e32) (w 0x42c07181df0f1a 0x9dc11381b1023e 0x42e15d82b70176 0x29f417f804d1379))) (q (q (w 0x314c2f5865103e2 0xffc20c8919057a 0x43207ac0f508fe 0x14d465880f505fa) (w 0x168452385cd1052 0x4411a86c5047e 0x283411686f500ae 0xccc13b81b10216)) (q (w 0x83c15d8227056e 0xbdc50640f5852e 0x5e431d815f023e 0xbf41a587270cd2) (w 0x97c1018a7d05b6 0x201c659876b0f26 0x16742cd823f1096 0xa5c0d8820f01ea))))) (q (q (q (q (w 0xadc19980bb04ee 0x3aba07ac2bb044e 0x24d4528810b9ab6 0xd2c4278669092a) (w 0x20fc12f82ff02f2 0x201c659876b0e4e 0x43616d81b11096 0x294434f847510bd)) (q (w 0x2be440441df884e 0x311c0ef87650e42 0x33441ff82ff1232 0x14d409d84d30012) (w 0x20a408f84370baa 0x1b143cd8a470b9a 0x6c411f810d0b36 0xb40058005052e))) (q (q (w 0x213a016cc9905b6 0x175417f8179059a 0x32cc3b58727107e 0x9342cf8bef122e) (w 0x3c416d82b3005a 0x3d40058c9901be 0xa5c0d883330576 0xb615b80bb044e)) (q (w 0x1cc207ac15f0ec9 0x5cc0c2877718ee 0x36143af410d82da 0xc8462d8a1a83bf) (w 0x37a42cb888d04be 0x35f40bd805f1b16 0x113c6f8886918a2 0x1d7c11f87ff052a)))) (q (q (q (w 0x100c5b9420f9882 0x89e1c084ed13de 0xb5c15780250231 0x16418084ad066a) (w 0x944aa820e804b 0x1ffc02c8bab044e 0x32245f48c70804b 0x2f5418f83330c2a)) (q (w 0x113c02c8bab0b32 0x3602107c7ff052a 0x16544b8888d09c2 0x64c6f88c510b36) (w 0xe040128d431882 0x83c11f805f1bd2 0x965d5822710d2 0x138412f8953182d))) (q (q (w 0x64c2ca8971111a 0x310411f805f1bd2 0x166c6a1859d1b16 0x2eac11388690702) (w 0x7441188008841f 0xb6412a82ff1bd6 0x150412b81f105a2 0x16042c287890b52)) (q (w 0x1ad44c08adf079a 0x305c35286a90dda 0x2eac44685a1080e 0xe1c09687ff1112) (w 0xa566f88e671b16 0x170430a82ff0c05 0xade3ff8ac70666 0x15bc1e285030529))))))))) (q (q (q (q (q (q (q (q (w 0xe044b884e1056e 0x945d5822710d2 0x15d42fd4295841e 0x7045748084856f) (w 0xadc1e584ad0bfa 0x106401a8e8d151a 0x1d7c1c9806b0e22 0x1e740a381450cfa)) (q (w 0x27142cb81b1047e 0xcd414a83f70b3e 0x1ffc5d582270702 0x2f8a012c20f004a) (w 0x331c6f482e31aae 0x310409687e503e6 0x2bba107c23f0ebe 0x165c565429589e6))) (q (q (w 0x2eac012837909e2 0x327215bc2951072 0x22b439a871105b6 0x21a42488a03115e) (w 0x167c1fe823f0a2a 0x26cc4df867d025a 0x1754237846108ce 0x20e45d5888d151a)) (q (w 0x6c46f48295138a 0x11c415b889107ee 0x1ffc2cd8e6706f2 0x30ec2308970856f) (w 0xcc43ff42bb96a6 0xd2e0a28b32859b 0x368a1eac417154d 0x1e721fece4f028a)))) (q (q (q (w 0x101602b8403880a 0x51442686c30d2a 0x1b0c2024427933a 0xa52202c4d909b6) (w 0x362c4f984ad0962 0x21a2230c3051756 0x13842768cbf0922 0xf6c02b869488df)) (q (w 0x128c7534503922a 0x158472845278ade 0x4b465f850b093e 0x2754162456190d2) (w 0x59c59e81a50176 0x1abc332837f02d6 0x1dfc29388910ac2 0x13c427685031382))) (q (q (w 0x7cc27084f3127a 0x20e45d587e5084e 0x1654733823f1112 0x1ffc0a285990b2e) (w 0x149e4f589668a07 0xaec30c865b1c5d 0xf5c43484ed16e6 0x393c0028789007e)) (q (w 0x24542ca889111ce 0x51428185990b2e 0x239c3bf45618ffe 0x196c3018615133a) (w 0x15842b88a9d05fe 0x140c19883330b82 0x140e2cc87ff028a 0x149a2b0c1490cf9))))) (q (q (q (q (w 0x140c6d1452789da 0x166411f85971b16 0x1cd46c7822e8a07 0xafc1bb80bf019e) (w 0x17ee24888c08bd7 0x14f46f4858711f9 0x181c08e8557036e 0x194c2fd8891097e)) (q (w 0x2a3431f85d50132 0x1e7432c84d1154e 0xb1c16d828b0546 0xc6c31489d9058a) (w 0x223444488370ffe 0xddc00c80050a06 0x2660f98035049a 0x1c00284030ffd))) (q (q (w 0x26645580988807 0x18f4553811f0805 0xcd442988690132 0xafc0ad812d041e) (w 0x1c43ff824d0bd6 0x10642cd8e6707fe 0x20e45d5806b0e22 0x1e46c5839306f2)) (q (w 0x266197881680e3 0x8bc6c78c41184a 0x166c73381f300e2 0x1ffc5d580791b16) (w 0xafc1bb8503111a 0x8c41298ad680e3 0x304c19987c8841f 0x19c2158e808807)))) (q (q (q (w 0x94c1188377041e 0xd4201832f1356 0x362c1ed806d0e22 0x56c1bb80050b3e) (w 0x363c3ff8071047e 0x164a01ac3771756 0xd4117420f8666 0x101c1534035857e)) (q (w 0x2dcc270811f10d2 0x167c5ea8d8b1c9e 0x4b4281888d1072 0x1c411f8377000a) (w 0xd4238844f019e 0x393a01ac379000e 0x141fb84071c92 0x16145564071800e))) (q (q (w 0xe0c1cc89651cce 0x1cd41038039005e 0x1e405d80c1047e 0x22346c5840700e2) (w 0x21a424884e10a06 0x11bc35286b509da 0xddc01288911be2 0xd43f283791072)) (q (w 0x8fa038c889025a 0x19cc038859f171e 0x2234444846f0d5e 0x22446f8812d0a06) (w 0xddc01281611bd2 0xd43f283791072 0x399c2c18c1c80e3 0x22240f8820b11fa)))))) (q (q (q (q (q (w 0x194c4c08503111a 0x1cd406f82d68733 0x100e44882db05de 0x1cd405d8039005d) (w 0x19a431d8a4502be 0x140c446840311b2 0xe643378b8e8807 0x2244281888d0806)) (q (w 0x100e2cf823e8733 0x13641c9811f0732 0x5846f4807112e2 0x20e46f8844f004a) (w 0xde41bb8007025a 0x30d2012c0350fca 0x82c2aa407181e2 0x1c411f8a031cce))) (q (q (w 0xf1c44881611bd2 0x2e2c620848b0946 0xe5c0788d8f0d7e 0x149401a87e5004a) (w 0x140c44688391756 0x1372012c377025a 0x7a414f4035828a 0x1c002879d0472)) (q (w 0x278c2cf8e4e80e3 0x51401a869500e2 0x143ff80250ef6 0x35245b24025800e) (w 0x2eac012893d000e 0xf543af42399072 0xb9411c811f028a 0x83c448832f1bd2)))) (q (q (q (w 0x24f409685031596 0x1f9441c8bab004a 0x1702107c7ff1be2 0x8e619983231826) (w 0x1d7c03687110662 0x113c6c58e4f133a 0x1ffc107837d15de 0x9449e8007000a)) (q (w 0x368a107c8391756 0x2bbc2278d8b133a 0x24f400387ff06fa 0xe6641c8bab004a) (w 0x514038c0710d29 0x1c038446f800e 0x19a4197885480e3 0x1c408f8aa70c76))) (q (q (w 0xe64565846f0ebe 0x1ffc6f8820f047e 0x24f40968503111a 0x1f9441c8bab004a) (w 0x19a42fc848280e3 0x30ec42a839d0cb6 0xe04565843d065e 0x24f40968503111a)) (q (w 0x1c441c8bab004a 0x1ffc237875f047e 0x1c4420c80bc841f 0x2eac03c806b1b16) (w 0x83c05ec37d1072 0x11bc3af823f00e2 0xe02107c11f0ffe 0x83c5b2843d017a))))) (q (q (q (q (w 0x1ffc11f846f0ebe 0x1c441c8bab004a 0x1b454b8710841f 0xf9419885c104a6) (w 0x1c34a823107d6 0x244c4f18d8b0ebe 0x24f400384db0d2a 0x1c441c8bab004a)) (q (w 0x21e2118c7ff041e 0x223408f82391d06 0x1d7c10787e50a06 0x362c6f487ff028a) (w 0x167c1978231059a 0x2f52118c20f0ffe 0x83c1188381087a 0x2eac012893d00e2))) (q (q (w 0x3c45bf40719072 0x83c15b8df0841f 0x24f42ad8b14841f 0x8c65fe883906fa) (w 0x8c417f83330b81 0x3c45fe8e0d051e 0x20e45d58025000a 0x8e2118c7ff00e2)) (q (w 0x1d7c03687111386 0x8c472788c3028a 0x9449e8007000a 0x362c3ff88391756) (w 0x10f437542318b3e 0x1c28183811876 0x20e45d58025127a 0xb5a118c2310b3e)))) (q (q (q (w 0xf7c105839f0afa 0x362c1fe80f10b42 0x1c00285030a4a 0x8c411f87ff00e2) (w 0x51405e875e8473 0x24f411c8aef1226 0x1ffc41c8bab004a 0x8e205ec231047e)) (q (w 0x1c405e8381041e 0x20e45d58025127a 0x160c12840258a06 0x2f6736867c80e3) (w 0x15c54686df064d 0x13b426c84db11a6 0x193c0fd420f8292 0x305c53b85831b5e))) (q (q (w 0x14dc2cd8d8b1b26 0x23fc1078869009a 0x2e3c3348671116a 0x222443b88371122) (w 0x140c446825f025a 0x84419a8757057e 0x93405e8bab1b8a 0x34da0fdc7ff004a)) (q (w 0x80c1d08ca508fa 0x78c590859b0ad6 0x1854515423185fe 0x271448986e70946) (w 0x7ec17f82310b42 0x2f400681491b8a 0x20e43ff8bab0a4a 0x2f612680250a06))))))) (q (q (q (q (q (q (w 0xcc42e08615142d 0x1014279893d0946 0x3434a8233046e 0x39fc08c41fb9072) (w 0x370c39a82db097e 0x37c40b5875f162e 0x13b44ef81f310d2 0x166c4df8b651cce)) (q (w 0x284361828b1226 0x19f43ce89150136 0x20e43ff8bab03f6 0x97c1268025025a) (w 0x2f43f28503111a 0x7ee0a385608137 0x26a118cb8d11b1 0x26e01287ff03f6))) (q (q (w 0x8ce49e88d31595 0x97c60e85830d81 0xdfc20688688473 0x362c126820f00f2) (w 0x260411c8e670b36 0x215433488b50cde 0x1f944488347025a 0x26c444888d017a)) (q (w 0x2452128c7ff0a06 0x94433e828f8b36 0x22d44c082391cce 0x224442a86690cde) (w 0xd1c05e87e50136 0x4b4281888d1112 0x26412687ff004a 0x16463840998ffe)))) (q (q (q (w 0xd3473e82db009a 0x21a460b86af0ce6 0x223427084ed0c2a 0x1b7c546409b825a) (w 0x2fa416b8043017b 0x362c04d889b11a6 0xc9c0fe859f1bd2 0x1cf411a8dc5065e)) (q (w 0x940fd85031756 0x10e3ff8099047e 0x1b434f849d00f5 0x1b2c3af80cf08f2) (w 0x16747338253070e 0xc9c46a8df1086e 0x17040518e8b0fca 0x26411f83330662))) (q (q (w 0x362c33e84d90152 0x10c1ed83eb07ca 0x1ffc01281fb09b6 0x136419884450bda) (w 0x940fd80430cfa 0x1a5c671407b8ffe 0x2744348c41155e 0x5ac1c082270ebe)) (q (w 0x3a2c3f2807b1226 0x10dc41c8bab0bda 0x23546f880a3088a 0x2a419983310b82) (w 0x7ec021867d09b2 0x186203dc7ff004a 0x140c03d8a8d1186 0x10c33e87ff11aa))))) (q (q (q (q (w 0x6c246407b804a 0xfec2398479079e 0x10dc35286ed126a 0x2fec1c38407182e) (w 0x16742cf8e671b16 0x222443b88370f4e 0x7ec0968503111a 0x22404c823f0ffe)) (q (w 0x138401280430cfa 0x1ec6f884ed10d2 0x167c5fd401b9bd2 0x7ec00d844900f7) (w 0x19f43ff8099047e 0x1ffc19780250086 0x9624885088037 0x271a021c27305a1))) (q (q (w 0x1b9c44d88d30946 0x180c30a8e6f1b4a 0x7f464d821d0c0e 0x20c45d582ff0086) (w 0x6c3058333195e 0x39a2021c7ff0662 0x83c5b984d90576 0x1e241eb814909da)) (q (w 0x221c1108e7c8113 0x2194248803f0b2a 0x10c4458df10112 0x1d4c0868d8b000a) (w 0x52400d860b066a 0x2263ff832f1bd2 0xfc65280ef1b45 0x10c44583331756)))) (q (q (q (w 0x1ffc00d860b000a 0x3a5421e85268133 0x2194276820f09b2 0x2eac6c580890132) (w 0x10c00d860b1062 0x2663ff8149047e 0x165c432859b0099 0x1404c86e709da)) (q (w 0x39bc021801b0c16 0x24d45a140998ffe 0x37c46b7866914a2 0x61405d80f1069a) (w 0x80462082d705de 0x20c404c81dd0b6a 0xccc657832f1bd2 0x222c19a87530662))) (q (q (w 0x39bc00d860b0086 0x5143af40998ffe 0xcbc6f4810d02e6 0x6c30583350ea6) (w 0x2714044409b8ffe 0x10f45b240898ffe 0x25e4432410d86f2 0x36b2096c4e109da)) (q (w 0x22426d83d918ae 0xbf4620812d047e 0xcc41998caf0132 0xcbc6f480431116) (w 0x524002801b0c16 0x1d743af41fb8ffe 0x16f4113ceaf08ea 0x1ffc6f88d6f13e2)))))) (q (q (q (q (q (w 0x8e6620801b0c16 0x5ac3af898d1b19 0x8e407882d90642 0x24d445581fb03ba) (w 0x6141a686690cda 0xbf411282191882 0x8fc737809905b6 0x32bc1978de91062)) (q (w 0xcd43a983310666 0x182c021888b0ffe 0x2ea46c540998036 0x399c2cf8c130ab2) (w 0x37a45fe859d063e 0x264021888b065e 0x6c3058333195e 0xb520fdc7ff0662))) (q (q (w 0x1ab40a488d3021a 0xd34337898103f6 0x20c45d582ef025a 0x10c445832f1bd2) (w 0x32bc0fe8b050136 0x221c3ff83310666 0x6c30580990b32 0x1cc40718a8283f7)) (q (w 0x32bc04c81fd03f6 0xcc400d860b0666 0x25fc0ee40998ffe 0x26441880890b6a) (w 0x182c1998caf05fa 0x2263ff83310036 0x16f43348935044d 0x35bc1778a51069a)))) (q (q (q (w 0x2646f880891882 0x1ffc1978de90136 0x6c30580431116 0x27cc5778be48087) (w 0x13b428a88311092 0xe1c2ce8e668113 0x222c2458c4f0112 0x170c569847508f2)) (q (w 0x2eac6f88d750186 0xd34334893501fe 0x61402187e105c6 0x6c30583350ea6) (w 0x2663ff832f1bd2 0xf7459a849910c9 0x324c39e84db07b6 0x2f8c69681f5023e))) (q (q (w 0x23545b3834b0ebe 0x21bc2458a2b0c2a 0xccc657882f0f3e 0xd34334891f0662) (w 0x61402187e105c6 0x6c30583350ea6 0x1674733832f1bd2 0x26e04c87ff0b3e)) (q (w 0x2d9c60a834b037d 0x145c46a8a2b1522 0x21942768aa10952 0x221c6c5809b18d2) (w 0x2eac2ce85990b3e 0xcc41998caf1062 0xd3433888ff01fe 0x61402187e105c6))))) (q (q (q (q (w 0x6c30583350ea6 0x2643ff832f1bd2 0x21944b388868137 0x26540fc848b0ab2) (w 0x16fc3258a510be6 0x26dc00e810d0c3e 0x2fc08f81230242 0xd2c3af8be31a5a)) (q (w 0x222c09688d5053e 0x2eac12680990136 0x844418882f0f3e 0x247c1988333195e) (w 0xd3433688ab0cd2 0x61402187e105c6 0x6c30583350ea6 0x2663ff832f1bd2))) (q (q (w 0x3054212843d1875 0x145421381bf0842 0x35bc24f88650a2e 0x3fc4188bab025a) (w 0xcbc6f480430132 0x6c30587ff066a 0x1094565409b8916 0x109c0df842f0856)) (q (w 0x38e27685170a2a 0x1e4733859b1091 0x109c3af8be303e6 0x26c4458a2b0c2a) (w 0xcc41998caf0916 0x19a404c823f123e 0x10c3f082e3069a 0x1d4c1978de9030a)))) (q (q (q (w 0x6c30587ff066a 0x2fc0a681008137 0x1384213875f1a5a 0xd3404c866d0c66) (w 0x61402187e105c6 0xcd43a9832f1bd2 0x26c00d860b0ffe 0x1d7c1e98d8c829b)) (q (w 0x38c21389ef0966 0x534284886509da 0x23fc07f88311756 0xd3404c823f0ce2) (w 0x61402187e105c6 0xcd43a9832f1bd2 0x26c00d860b0ffe 0x2fc213875e81c7))) (q (q (w 0x4b452885bf136e 0x26404d80e31116 0xcbc6f482e3030a 0x1f843ff83350ea6) (w 0x26600d860b0086 0x21343618c0b0abd 0x26e0a2846f133a 0x7cc733859b1b19)) (q (w 0x16fc334891f11d2 0x1d4c0b98a51069a 0x10c3f082e5066a 0xcbc6f4801b0c16) (w 0x377c43240e38ffe 0xcbc6f484e109da 0x182c3ff83350ea6 0x26c3af412d8036)))))))) (q (q (q (q (q (w 0xcc4418823f01c6 0x10c3f082e5025a 0xcbc6f4801b0c16 0x268c4db40e38ffe) (w 0xb940a28a510b7e 0x6c30580430fc2 0x5363ff832f1bd2 0x5b40c68d0d10c9)) (q (w 0x16642c941f59062 0xccc25586191552 0x2bc02d814e83f7 0x18c43138c930c4a) (w 0x22fc28483b11b5e 0x17dc11781fb10ca 0x23fc06580c5019e 0x1d7c4db86391156))) (q (q (w 0x175c335866d0ce2 0x5342ea85bf0bb2 0x38c0fa8a51069a 0x2eac44582e5025a) (w 0x37a4417879f10de 0x84419a8753065e 0x1ffc1988333195e 0x26439880430fc2)) (q (w 0x294a02dc01b0c16 0x8cc46a86ad0172 0x2a442ba82290c2a 0x23cc2ce86410b32) (w 0xc3c19a88310962 0x2be1988333195e 0x11cc3af84371381 0x259449a80cf079a)))) (q (q (q (w 0x31a420386a514ae 0x221c2cf8d8b070e 0x1f842ce85991cce 0xcd43a9818d0086) (w 0x2bc6f8832f1bd2 0x182c04c873100b6 0x3165d587ff0036 0x180c30a809b1b45)) (q (w 0x20c4230823f0086 0xccc657830f0ae2 0x26439887ff0662 0x16c065c01b0c16) (w 0x2fe46d740e3818a 0x26c286875f0822 0x138c272863b11fe 0x286c334867109c2))) (q (q (w 0x38c443825f171e 0x21bc0c680c5047e 0xcc4418882f0f3e 0xcd43a9832f1bd2) (w 0x182c02187e10ffe 0x1b404440c58036 0x1d7c035823f015e 0xb8428b870d0346)) (q (w 0x31443284ed097a 0x20c45d5805b061e 0xccc657832f066a 0x26439887ff0662) (w 0x212202dc01b0c16 0x6c30580898b3e 0x113c544848c818b 0x101c124837d07ba))))) (q (q (q (q (w 0x15d4443893d1596 0x37c41c38b550ae2 0x1e7c4378bab015e 0xccc6578831105e) (w 0x1cc402187e10662 0x1ffc02d848b0132 0x182c062807300ee 0x162c60b40af8036)) (q (w 0x166444340e3880e 0x19c44c088ff01c6 0x126c24b834d0cde 0x399c057888b05ca) (w 0xcbc6f4882f10de 0x31402d80430fc2 0x16743ff801b0c16 0x1c340368088815f))) (q (q (w 0x2eac057886510a6 0x182c04c87311062 0x3640ee40af8036 0x51439e816b17ba) (w 0x32bc41880af0ebe 0x1cc402183310666 0x1ffc00d860b0132 0x1c3418782e0815f)) (q (w 0x6340c481f510ca 0x77a062c7531062 0x20c427688530136 0x314057823f0086) (w 0x264398805b0916 0x37a41988333195e 0x182c3ff8335065e 0x2622071cbab0036)))) (q (w 0x8fc035875f028a 0x2194248822f015e 0x122c062804301c6 0x32bc04c873100b6) (w 0x182c19a83310666 0xcbc6f48bab0036 0x12d8ffe 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1522279351851835399),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073959),(9,1080962878159519856),(11,657604719695413264),(13,1982578),(16,846849518089030855946956030024),(18,12987052816778924843040),(22,133603213631566),(26,102816619421831),(31,9150620989088540336225),(33,1982647),(34,941344690761965702),(37,1271282688770091462077457424766480533688680471),(38,9150666050926625734753),(40,8265006121922442952737),(41,133605092581515),(44,1121499123834839191),(45,1982552),(46,7674566196924947456136),(47,106115153797167),(56,11142324371707046256678),(61,115460466229386),(67,936843840987472008),(68,11744919630),(69,708186330525489717430808944659),(71,465561775529117575319551556915063255744546),(75,534854176828936409132123234440),(76,1982489),(77,599229477092381831453048422559),(78,616567287988871729611703394457),(83,133605830647955),(87,16241778720),(91,544757696257681158551681302668),(94,9150666045430947217587),(98,4908907690029848337333139697836065),(99,58035339139943329654644769),(101,136905439977646),(102,569517102945257196904988704902),(106,1008911880251736097),(113,1982689),(116,8486470661088258187398),(122,86445280363774218103635990),(123,963870386419859607),(125,1026919683100868776),(133,6937185779831998100118334708375577),(134,1026938926836236442),(150,16241336337),(151,968376734893449369),(153,58035339135439730027274273),(154,133605092925618),(155,47153494035810483368894497),(158,8855279415932480438384),(171,102265185230895),(172,1085491220019650705),(176,16644579511),(177,14362001441),(204,6752224489640446550161),(216,12953509966),(230,194621209395299),(231,873790146729820294),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(237,14905419600110310195234),(238,873791246241448070),(240,614076899472173896322188918918),(247,74961665921321318558793817),(251,10846928735012546469894),(252,10847144907794660253702),(262,1035927981531660455),(263,1117024664084242571),(269,7158174469095842463878),(272,11843318655411645177888),(279,14362787926),(280,279794095989347741577211330592),(281,75264487735096725934137483),(283,1089988769246183595),(285,102266125508746),(286,8412728714192892461215),(287,1425454),(291,15906513073),(295,864776900026572833),(300,1031447472856350753),(301,2028404388097315963414624241704978),(304,15033172027),(306,123616834470152191827386402),(308,6752269527285920596103),(312,134704268796063),(314,869295894763405457),(315,133603213631635),(316,8892357563211104788625),(319,8855446079355061403737),(322,7600770210677578539041),(323,1080969475564880016),(324,1072112596985051201050039861270),(326,35365286459710967164330002),(327,127006143791251),(330,133055269953741),(334,837769598330101906),(335,1089971177462849682),(336,15033966688),(339,29319845686869884500394006),(340,1349350272047792569611518550783156927389179926),(341,9187573055373639557289),(343,116560246309013),(344,133605831139509),(348,123708816728209),(350,1080969473349263407),(356,5050914272048220563494363479810217),(359,126456320942227),(376,279805582297415733729370046486),(379,8965887822230742818955),(386,16712081601),(387,136903694655641),(394,1116998273120780440),(395,11806208971939372072977),(404,8892357587951122882713),(416,11275575354),(425,1974318),(438,117269494288329120636485649),(439,14794739153262386675778),(452,133605830910133),(453,133606837543093),(454,12027736546106405347334),(455,827042477460455760500823244872),(456,68916704772862491877720218),(465,1035941177416278150),(466,1035945575462789254),(467,1035945575865442438),(468,87421711761553),(475,972895731106586825),(488,923349534779777160),(490,26296534905579584641818650),(493,113263389532298),(499,616567892340979451651708567686),(505,15906521293),(508,871613154393549479224340119574),(513,1695790),(514,73148129496350694827188378),(517,34155991682700714220716049),(519,8117513250619136376978),(521,1080966727188471920),(523,157784281120800),(524,8412670175645416308881),(526,106393073022377395317571616),(527,1085491220020134095),(529,1121528809910419486),(531,8929215026409996927135),(532,134156593627341),(536,594276508710496062912792690845),(538,8855446081008154804368),(540,9150449853946866901047),(541,1522279351851835410),(544,118211795427475),(551,1089988771796639890),(552,9003002005453882687644),(565,133606300901530),(566,995394484165582994),(576,133603750527158),(579,102264380407942),(583,614091408205525448630606684354),(593,9187505488733838868674),(598,9187505488733100589209),(610,1117015867454570648),(612,7626485626920758319577906935300162),(619,1013425378637856907),(627,30226576963107594317611036),(636,68917073725751215135105169),(640,1026942224498704541),(647,1089992070465749194),(648,1008911879848984609),(649,8966149043105503215784),(655,9187505493132019622091),(656,116009685147786),(657,75264635345095707097440450),(662,14094147738),(669,12886425664),(674,11437373169657520111647),(675,8597223194669492920498),(676,12987016787981636984849),(680,8523418197380820164758),(681,131956832059439),(686,114363102503110),(687,58639802117304089702383750),(689,133605495554226),(690,7158178974346951868550),(691,136905372803299),(697,1094477526070411414),(699,1117024664621465800),(700,1117024664621465768),(701,1080992019110371496),(703,1013430876330262673),(710,130873304234620087685210144),(713,131957301805228),(721,931005871429744064899861381174),(722,34156139369260888915304480),(728,114363102445707),(729,963870386016215063),(730,100616656593031),(733,55012028466727876987764790),(739,58034269170230913495998497),(750,1675403390463148084),(752,1121529913046376658),(753,1121529913046163637),(765,113643491678320666228826199),(767,4464634531228745654297),(774,1085497268139065425),(779,10671538315),(781,14351864145614343323654),(782,1008893738108371040),(783,14499438098204019736582),(784,9150449837458353037343),(785,14942159955973048975366),(786,15089733908562725388294),(788,3449143),(789,3023169),(790,3514655),(791,3547439),(793,3449113),(794,3514649),(795,3547417),(797,3383583),(800,1121530462063755417),(801,3547423),(802,14499591248083033849922),(803,3187015),(804,1080987069696835665),(807,3350823),(808,2398292928205697630240),(809,3481903),(810,968389930576674995),(811,61056435924611024069853206),(812,282270278373146871828672757766),(814,2892087),(815,12618036865563303231567),(818,3547447),(819,711649014735487006),(825,3547457),(826,1040449725516685447),(827,282280555201983913344918634514),(828,14942313105852063088706),(829,7748470262960195641433),(831,1080944184179867760),(832,15052993570294320398402),(833,702641815480746012),(835,1080966725309087856),(836,34156139369251542462447686),(838,3481935),(839,326709291889925485768097604504792905023518),(840,3187027),(842,8929066404872709161106),(844,3449175),(846,3514711),(848,67705712670180088998838368),(849,1116972981198831736),(853,299615645461932316529529192465),(854,80273610948714),(856,12987503241064501395535),(858,3383655),(859,26296202859679909463449626),(860,3481959),(864,11142297321521979711530),(865,116011027513491),(866,1884387),(868,36574175493949131160223792),(870,74961702814824861019668632),(871,6494033124652764766344),(872,136351925592128),(873,1801504180029521972),(875,16711983320),(876,1859759),(878,1896081971361808440),(879,136355885244595),(880,8486466157489234174016),(884,111611974221965),(886,3383631),(888,702640711069343775),(890,73449143448125039587704966),(891,12617969311017995788313),(898,9187573055372968550579),(908,684627416971264024),(916,12986944724889504055321),(924,711654512695713825),(925,968389380350853254),(926,8929066404873044705419),(933,8412728721340187746449),(936,8486340030308973068315),(943,16241639454),(960,1585381974309830744),(962,819735405792378934),(966,864771402066083904),(967,1950089428668399638),(970,123708548259985),(971,963869287847886934),(972,1008886590141939808),(974,842270998531358858),(976,1013416031379914905),(978,1042418959786412277015595376678),(980,238048629882912),(982,4169450593402942259232),(984,12618009843414642122777),(988,8486430102296889712670),(989,73450951431735937397809346),(990,1121523315305357481),(991,6715326495144419672203),(992,869296444452053046),(993,118208171556999),(994,972895730905047175),(995,1116998272919207993),(1003,2398328948755641090070),(1016,8265105217604838694970),(1019,7464540800160039567491540285898769),(1023,1982650),(1044,133605831123122),(1062,120959836577951),(1065,1026944423118971025),(1070,1008911880251703329),(1078,34155991763778153507848224),(1089,1860035030454779926),(1097,133605160050886),(1098,810742502202245148),(1099,968361341193633816),(1100,12322934001327489499206),(1101,120960373604491),(1102,14497276099),(1103,1026942225639678146),(1104,837753101695328313),(1105,16443392154),(1106,9150621011627119288416),(1107,9150593972441799458873),(1108,871584749913088801011032358944),(1109,3449209),(1110,299615645461891771489036132384),(1112,1292599621294161976),(1113,8412692696941886718105),(1114,3383599),(1115,3088671),(1116,1697978562063826976),(1117,299615645461932312132019552281),(1118,36574286124865180886564896),(1122,4464580488031405129753),(1123,8486466127797655748697),(1124,36573843430029008950460454),(1125,8855148803293056737310),(1126,120960037675147),(1127,100617260548153),(1128,1026940026280878283),(1129,120960037904523),(1130,120960708993171),(1131,990905181410640010),(1132,11806425149669892284448),(1133,101167352135703),(1134,87971601784967),(1135,8412683683694915035271),(1136,1008911880251637793),(1137,8965991420966902775942),(1138,123705729663121),(1140,11437526296992653131814),(1141,837771247731761298),(1142,10671448097),(1143,121508920557632),(1144,8412728728487013384346),(1145,1121523864993988761),(1146,136905506832562),(1147,1013424278857834649),(1148,118208238706841),(1149,75264598415563367214678169),(1150,11142342363015744405542),(1151,3514721),(1152,279803768724178326555694850080),(1153,927841582420713503),(1154,710652543034858720026270564384),(1155,1085491218744606873),(1156,86322065752122),(1157,6862904954082770862138),(1158,15101198496),(1159,8412728721340187803801),(1160,1026944424931295426),(1161,13893214362),(1162,113262248444051),(1164,8412728724089973891266),(1165,878304192523108507),(1166,1802435),(1167,3383607),(1168,36574286156372784414244886),(1169,1445722008624758840),(1170,2629943),(1171,29319698144469983294652438),(1172,2810167),(1173,16926990787607296603275286),(1174,1876188),(1175,8302012230850764619936),(1176,1292580927314640918),(1177,26599578080260235488083990),(1178,3383639),(1179,3088727),(1180,113256811585567),(1181,1040432131183337622),(1182,125359158264002),(1183,9150593984536427307062),(1184,12654903332112488210463),(1185,1876193),(1186,102815075917963),(1187,14315123807345938333762),(1188,87971601784979),(1189,842261101920067731),(1190,136905506881720),(1192,16309330098),(1194,12550660246),(1195,118761685704851),(1196,7932924192900087103622),(1197,102815008735371),(1198,14430003350),(1199,13577312604388730609711),(1200,136905506963634),(1201,118208238706835),(1202,29319698112943136233275424),(1203,72846193360509896266252482),(1204,62871780481835524919836807),(1205,136905507012824),(1206,708166386717913395039578611738),(1207,2941271),(1208,8929215041255417430220),(1209,1094506665947603148),(1210,120960373612683),(1211,13208413754460270542886),(1212,544988887400325145),(1213,8412728726839155613899),(1216,3481969),(1217,123615100291544634567647238),(1218,716158662750707862),(1219,39881383643388025501506792008601681967),(1221,1035929631336022183),(1223,65289669010057027776749704),(1224,9187573053174482272450),(1225,12550668447),(1227,55616823422433217888854151),(1228,1116976274834137143),(1229,8412728729037172129949),(1230,120960373448863),(1231,869290946692645017),(1232,13872496542762075086873),(1234,13208332681418425950255),(1235,74961665682618988334882871),(1236,11806461178466844147744),(1237,13557522589),(1238,7933032294136094572679),(1239,7084261359569871495198),(1240,1116999922856960055),(1241,1026936177319018690),(1242,279794095952431733781381193750),(1243,2398328961401299927062),(1244,68916704763853643288092819),(1245,1008885487811026975),(1247,120960373448851),(1248,115462278439071),(1249,15839494325),(1252,36573216069562928042557465),(1253,102816283967647),(1254,1597594),(1255,1013416029702013078),(1256,1080959577744744497),(1257,8855301948225745174700),(1259,133605092835482),(1260,3449191),(1261,8412728729038313152706),(1262,118211594215559),(1263,8412710711340798935190),(1264,936862535503896711),(1266,927847086018789423),(1268,102816485294234),(1269,8412728726839155589314),(1270,968389382498336903),(1271,9187505493132019597506),(1272,13872496542762007986201),(1274,9187577558973267247304),(1276,9664159760),(1277,102266796662930),(1278,1121502422369714342),(1279,8892357587952331268290),(1280,10738720907),(1281,299615645461891771488432029721),(1282,1094477526070509718),(1283,9150598488137598763160),(1284,136905573081145),(1285,8412728728488221696160),(1286,1094477526070542490),(1287,106115221528736),(1288,123709823721632),(1289,65289410679054060817121415),(1290,614086269569752754112901161119),(1292,123705729695889),(1293,3579082729848245190688),(1294,12987016787981636993041),(1295,1099011914909311159),(1296,133605160050838),(1297,819734302320672799),(1298,133605831123098),(1299,70125667467947568205463687),(1300,12986944727638752886809),(1301,136905573990569),(1302,118211594494102),(1303,36572404367797585294180384),(1304,19647110851799450076315670),(1305,1892398),(1306,819734300642893855),(1307,819750799357165599),(1308,26599578134303431016529942),(1309,34155991687204313848086545),(1310,963870386419859479),(1311,120960373383315),(1312,14094540954),(1313,806231205188165770),(1315,1094498968359362743),(1316,1013430876196315281),(1317,16376365229),(1318,990907380568522946),(1319,1117015867454570701),(1320,4464634531777360625696),(1322,1026938926030594183),(1323,29319698144468883111936022),(1324,8412728726838417309849),(1325,29319698112917294823981078),(1326,10551803340134145040406),(1327,819754099772031030),(1328,711654513233231905),(1329,87421443293329),(1330,1855545173246074912),(1331,10738720925),(1332,10671595665),(1333,716157013416132753),(1334,1544765462205054998),(1335,16926990841650492131721238),(1336,1013430875927601309),(1337,26599578080272879938953242),(1338,1026923531458642055),(1340,123709018079389),(1342,1094477526137757862),(1343,37887561959358563428460754992710779024),(1344,6825840306605026451488),(1346,29319661219450040407744537),(1347,238048629948448),(1349,1117010367815549017),(1350,134156526518476),(1351,10671570977),(1352,1121528264047395029),(1353,118761685926023),(1354,1094493471136735379),(1356,1950088878576943126),(1357,69521204589670402503540930),(1359,111225344855148633803726895),(1362,9187573055923261432008),(1363,10551929453568162258970),(1365,289712427268365160154757873716),(1366,13208413754460270772294),(1367,12618009843415447429145),(1368,1008893188419747873),(1369,1121530463808970968),(1370,1121523865061171353),(1371,133605428011155),(1372,136905507045596),(1374,1026935627563204762),(1376,12987606835949485096992),(1377,36574286156395326617550880),(1378,133605831155925),(1380,115462278439051),(1381,75264487735107721721610434),(1382,11437373169657520209951),(1383,16309387477),(1384,100616052662425),(1386,4464580488581832179744),(1388,9150593984536695742522),(1389,98417029406867),(1390,9003074082841747325122),(1391,100949475365906288218857546),(1392,1040450275608510671),(1393,87971601817739),(1394,4464634531777360429081),(1395,7158178969948368552070),(1398,118208238706823),(1400,9187541523577433555138),(1401,8265010628267090763823),(1402,569517707961641409315949715604),(1403,9039449580055466278944),(1404,26599578134303431016529945),(1405,1026931779137937547),(1406,111229477430235300407083097),(1407,73451099005688527074222274),(1408,10738720791),(1409,188570606698528),(1411,100616052662407),(1412,927841588460568607),(1413,8855473083357954695207),(1414,14765605011),(1415,123705729720474),(1416,134156727894231),(1417,34155991687204313848217632),(1420,133605831123154),(1421,3579082729848245190685),(1422,702645114417717281),(1423,7933045809333962793113),(1425,1441205211435040793),(1426,1094477525197996179),(1427,869291496448450713),(1428,133605831139541),(1429,133605830860978),(1430,65288746528717261354746001),(1431,103375628089503363965288518),(1435,3579082729848245256224),(1436,194068164837408),(1437,133605831123131),(1438,118208171548817),(1439,106114214731921),(1440,15532703509397612847192),(1442,1950141653927059482),(1443,7674534665130150518817),(1444,9187573048775697686722),(1445,133605830877331),(1446,7932816108158230544408),(1447,133605428469966),(1448,12987052816778589241376),(1451,1121523315305160857),(1452,73450582312183234219262006),(1453,869295894964723857),(1454,1008923974476701785),(1455,222109201236019),(1457,968388282987135111),(1458,1026936177184751770),(1460,11437274089914821189654),(1462,873796744135131270),(1463,8966135548799832473746),(1464,8486470663288824971398),(1466,529893349359176874090021732504),(1467,133605831139506),(1468,8966135551548611543186),(1470,1441187618107924497),(1471,968391031765778567),(1472,968376734960574611),(1473,711652309847171095),(1474,73450766964290252902662348),(1475,8929264569304701395113),(1476,15369437304),(1479,1441214007527989280),(1480,918831641232777354),(1481,13557293213),(1482,8302007726701247324358),(1484,963870386017198219),(1485,13873054991866326212696),(1486,69822624248208381566926986),(1487,134156727926962),(1488,133606099624114),(1489,7896138811486837784735),(1490,8486511180284925698087),(1491,8966144552701491953818),(1493,1982693),(1494,564568668145920500156685615261),(1495,1049465171377447046),(1496,1035947225669755014),(1498,927843788424085562),(1499,1080943082922958895),(1500,86871082917935),(1501,113260302041135),(1502,13577312602188029632529),(1503,1008893184392683567),(1504,12617969311018801094687),(1505,716156463526002742),(1506,7600896314770914394139),(1507,113261375897744),(1508,864777995175854127),(1509,927847086958313519),(1510,8412584591307564245127),(1511,1697973063901700118),(1512,564559297937638673671957897362),(1513,837756402579759239),(1515,810742502202261534),(1516,864790096045736000),(1517,532370438769445160685529145479),(1519,36574286124867380446691360),(1520,1121529912643690701),(1523,65289410570967669760229511),(1524,101716571013289),(1525,1080977169931051089),(1526,8264857502583775559738),(1527,1099011912761753775),(1528,36574175471427282584936465),(1529,8264843959342521901081),(1530,684626313499369496),(1531,968361891486474387),(1533,115462546604170),(1535,1121502422503882858),(1536,71637267540893617756922050),(1537,819734302320672815),(1538,118210050646151),(1539,102264245706799),(1540,1974499),(1541,73147502307052189104947339),(1542,7600878270131204579382),(1543,7674750846158937096327),(1544,65289927304997658451706002),(1545,788223404620783751),(1546,8412728724089973784721),(1547,12987016787981905813536),(1548,1013431425616298014),(1549,534854175943384603354314457224),(1552,34155733468823776118824992),(1554,34154552728566677006180377),(1555,12483543070),(1556,75264635322574957832405161),(1557,8892357580805304238225),(1558,120960373448861),(1559,1116998823010697336),(1560,9150404799260976144438),(1561,842273747041968275),(1563,87421443252359),(1564,1117015863091470423),(1565,120960373604556),(1566,5829855740962542395422),(1569,79171951386655),(1570,873790147602333830),(1571,1117015867252736089),(1573,74960116079511620521762847),(1574,70428415467721786926940354),(1575,1008923974476578905),(1577,1008893188151312417),(1578,8929061902373466046630),(1579,968376736504078470),(1580,1121522216330772632),(1582,8855364996965891448886),(1584,7121262966551994310710),(1585,8412728714191080497306),(1586,564568668109031520007813087392),(1587,68917073721255315042222240),(1588,12987016787981637378080),(1589,108202698242195238399959087),(1590,1008925627905581208),(1591,824246703410618515),(1593,7084252339176946802713),(1594,1094500067199631499),(1595,824246703410593945),(1596,12953313437),(1597,1099011915244781735),(1598,58639691477383589835980938),(1600,1117019159009247337),(1601,1116991675178483832),(1603,124806650757288),(1605,7084234306634415071249),(1606,9150548930945954291766),(1607,13872496542763753201720),(1608,133605160050823),(1609,123615100178952994481725446),(1612,1094477526137757831),(1616,8855148803289835233310),(1617,10335526995),(1619,72846193360509894789431449),(1620,1121521114201645228),(1621,1094498966815826101),(1622,995411530085949638),(1623,98967590600810),(1624,1026919682631098536),(1626,8486430115490425069607),(1627,113262180294687),(1628,13825949774),(1629,1008911876761067551),(1630,102266662387880),(1632,837768498281513075),(1633,1094492917622554763),(1634,136905507012792),(1636,16376553667),(1637,1008911880251326497),(1638,1008905284121591904),(1639,702645114417979425),(1640,864778000343957537),(1641,1035926881885814886),(1642,8486322008206566809616),(1643,9150620988537844391975),(1644,7932973748439779303562),(1645,1094500068206264470),(1646,133606300901577),(1647,133605092892873),(1648,87421510426759),(1649,1441187618577702937),(1650,61056435924610470622994454),(1651,1099011913835569335),(1652,65289927304997659861041304),(1653,124806113878154),(1654,123708011438234),(1659,878307482668359705),(1661,133605428256915),(1662,1121530463808970936),(1663,1121530462734844057),(1664,8412728714190879137937),(1666,96768768688167),(1667,64639512227615910957281337215088304154),(1668,68917073730263064254103705),(1669,14362820694),(1671,9187577559522083152025),(1672,136904835883177),(1673,2398324455051685470230),(1674,75264598415572713063514265),(1676,10671595553),(1677,8412728728487013326993),(1679,299615645461932311582263738393),(1680,74961665925842512922214550),(1681,7674714826158548066440),(1682,14942159963120948469778),(1683,950361788171845811),(1684,1085491220019675281),(1685,1085491220019667089),(1686,292764214429433881),(1687,123709823778905),(1689,8412728726288393060512),(1690,73753441132027985081565363),(1692,100615985504289),(1693,864770298594459679),(1694,75264487744095128357609640),(1695,133605830877365),(1696,7969822186296535220247),(1699,68917073743773313179074713),(1701,8929061902373466005673),(1702,1441218405574565920),(1703,9150404801458388541468),(1704,96718529974000387191210001),(1705,11677196305),(1706,226503757856800),(1707,170978420654112),(1708,102816284008587),(1710,792713258406576209),(1712,188030850195478),(1713,113261375471647),(1714,11677589535),(1715,108202661326189092844003375),(1716,1013428676904624273),(1717,960671696029278924051612762146),(1718,7600923336367873310753),(1719,963853891262038105),(1720,871584749912597875665628561425),(1721,1117005968963780728),(1722,3210026233041166532633),(1723,75264635291046463315312792),(1724,927841589400092719),(1725,87421711687819),(1727,75263602025642968384438417),(1728,34155733486843122430631968),(1729,123157853044832),(1731,289712426013869455805281026054),(1732,15369650290),(1736,65289927079803932852248712),(1737,34156139337725794375295008),(1738,9150404794861318774800),(1739,106692167985821077882535953),(1740,96723215973965195295186976),(1741,1080977170870698031),(1742,8153897778126350909472),(1746,7158165463545855164550),(1747,8855364983771751915550),(1748,133050705985670),(1749,1441214007528063023),(1750,133054732681263),(1751,123314123386407213708361757),(1752,927843788423381039),(1753,133605428486346),(1754,36573585126071831024295968),(1755,927843781712404511),(1757,113262181335071),(1759,11843201539279130247199),(1760,7674768860558251925640),(1761,240186664156269352916145717279),(1763,55617266144289887205113992),(1764,44131105699797611298676765),(1765,1932165742687092768),(1766,96723215973969593341706272),(1767,72542633411202530060918817),(1768,1022417731935420554),(1770,113643491624268673533354039),(1771,9150512902143969075257),(1772,74960116241692341310070841),(1773,36573585126071831024304160),(1774,100616052662419),(1776,1121530463137374361),(1778,1396214294466838550),(1779,73449401720558119835222150),(1780,16241918016),(1781,927844337710162058),(1782,6862891410292029530143),(1785,86868532781103),(1787,7084387477404552478753),(1788,1117005966950203439),(1789,16644522104),(1790,7158160953350030549130),(1791,16309305525),(1792,12483739702),(1793,123157785436256),(1794,15033909344),(1796,11677589521),(1797,10551974491763392094230),(1799,1116971880478793759),(1800,8855301930079440609313),(1802,711652310518341665),(1804,711654513232846881),(1805,8855473044873370263623),(1806,9150512885652569923662),(1807,68009678276660909224493103),(1808,8929093428670369226921),(1811,4665330579186002438049520207462432),(1813,927847080649941023),(1814,6789212565475876470904),(1816,9187573048773214306472),(1817,9187573048775898833064),(1818,9150593953745940783137),(1819,616567590146598210915469172888),(1820,8264961087019841667105),(1821,16107651184),(1822,1859791),(1823,1581224),(1824,69521167673662056447795350),(1825,15436562534),(1826,819742003264348214),(1827,8486430081957669707854),(1829,9150593986187239162008),(1830,1859751),(1833,1040450275608486038),(1835,100615985504401),(1836,16443326618),(1837,12483493912),(1838,1117005966950203423),(1839,8412728721890346549408),(1841,34155991763778151293124625),(1845,6899906537966827364490),(1848,9187573055922724569288),(1850,12618036865013211848726),(1851,113262785183791),(1852,107214867251356),(1860,846824436014648203379881992214),(1863,9187573048775563296952),(1864,11806925119050203201568),(1865,7084369463005371957271),(1867,7084387492802749276315),(1868,68917073743775511530954897),(1869,15502794783),(1870,123709554925713),(1871,123709554942109),(1872,14497112150),(1873,616567892931419408538531381442),(1874,1099010814995218638),(1876,107212048482320),(1878,9150512907648506642489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5360a280dd14d5 0x2e4157800d0f39 0x244c1c889b8829f 0x77e08689150d86) (w 0x88c08c847f0795 0x142c2008081043e 0x302c270893d1592 0x1a543ce8405009e)) (q (w 0x4340a781df053e 0x124411780af1062 0x19c447f80e310ca 0x10c3f082e5069a) (w 0xcd402d848b018a 0xec1978de91756 0xccc657812d0e1a 0x26439887ff0662))) (q (q (w 0x142a027c01b0c16 0x13944d680671aba 0x2ec4a3884907ba 0x57c68386ad00f2) (w 0x21bc08f81470292 0x1f843a9882f0f3e 0x314057823f0086 0xcbc6f4805b0916)) (q (w 0x32bc01d8bab066a 0x1cc43ff83310666 0x13c00d860b0132 0x4b4386814d0ebe) (w 0x19a4338863b11fe 0x126c24b834d045e 0x10c3f082e50922 0x122c06280e310ca)))) (q (q (q (w 0x32bc04c873100b6 0xcbc6f483310666 0x6c30587ff066a 0x3846bf404f9756) (w 0x235435681c30172 0x185404b82330136 0x32c54885750452 0x10c41888f30c82)) (q (w 0x37a406280af01c6 0xc3c5d58335065e 0x32bc027888b16ae 0x1cc43ff83310666) (w 0x122c00d860b0132 0x51c193406780b6 0x2b2a065c0b9055e 0xdf427885e91a1e))) (q (q (w 0x24f4213410d86f2 0x45c08c81c30082 0x36b2096c30f1afe 0x24f41c0809b052a) (w 0x222c033810d047e 0x37a406280af009e 0x264398805b0916 0xcc41998caf0086)) (q (w 0x182c418832f066a 0x5365d587ff0036 0xf6420c8a271b51 0x143c4b889bf0386) (w 0x182404b86150136 0xddc2ba809d0082 0x434065812d029a 0x222c1878067046e))))) (q (q (q (q (w 0x10c41880e3009e 0x16c24580c5015e 0xccc65780990e62 0xcd41978de90662) (w 0x2eac00d860b0ffe 0x18f445589f08037 0x20401881c08087 0x39642e6404f8106)) (q (w 0x1ab2033c6c500b7 0x82473540838292 0x148452386c503aa 0x14d465840998036) (w 0x80c2a785cd1956 0x19c00d824114fa 0xb4c04c832300ae 0x19e00d8c9914fa))) (q (q (w 0x26403381491419 0x6c64c8a7d05a6 0x1e340b987d680cf 0x5243338683065e) (w 0x47c18d81451212 0x241408588188133 0x2f64390880905fe 0x18ec34c8669069a)) (q (w 0x26e16d815f0c7a 0x24d44558e890be9 0x1df4334866d092a 0x1db43b282ff069a) (w 0x334404d871717ae 0x6c16d832f0666 0x37c075813b00ce 0x30cc08f809901e2)))) (q (q (q (w 0xb6c00d8a0d0566 0xc8c04cc0bb00ce 0x276347876e8137 0x2be20388bd1c1d) (w 0x2bc4058a5110d5 0x14540278c47013a 0xddc1f583e5098e 0x136c20983cd07b6)) (q (w 0xb466885d50c2a 0x25842ce859f0b32 0xcbc19a85cd1052 0x26c3ce82530db2) (w 0x1407880df01d6 0x26403382db0036 0x8d413b86f48137 0x27604c801b0136))) (q (q (w 0xc8c04e82f70f39 0x32c204ec01b0132 0x171413840af8a26 0x1ac442d40c58036) (w 0x19c449a88ff08ea 0x195c40540cb8cd2 0x311c065834d1012 0x59c2ca84ed02da)) (q (w 0x339c21b84db005a 0x15c02d86c5018a 0x27407780e50dea 0xc8c05d82db065e) (w 0x90405782fd05fe 0x6c04c809b0566 0x29d40e7405b80ce 0x17341c483670a6a)))))) (q (q (q (q (q (w 0x5240a38dd1148e 0x16c50282190ae6 0x15ea02dc0670036 0x3314182821d0a96) (w 0x58417d89fd129a 0x6c726896080cf 0x174c5e789f08133 0x31ec2a7809b8baa)) (q (w 0x1fcc0c982a8813b 0x2be3f587f50ffa 0x2a2c68580bb0139 0x19c29d82ef01de) (w 0x37ec16980db1cb6 0x16c00d82d10132 0x26e04d85cc813b 0x2a2c177809d0d8a))) (q (q (w 0x342c72d80991bf6 0xb4c05d80ef01b6 0x6c033853b05a2 0x82c622409d80b6) (w 0x2cac66486c5018b 0x38e10c83190bce 0x27400d80670596 0xd32085c0ff0bde)) (q (w 0x14ec34f8673151e 0x2f7c130410d8286 0x59c11f816d015e 0x138427685950b3a) (w 0x10dc2e784d90baa 0x7540a1810d08ea 0x27416d853b0b72 0x3bc68580e501d6)))) (q (q (q (w 0x6c033810b05b2 0x342c04d86c500b6 0x16c08582d901de 0x26e04e82db0036) (w 0x6c03380e305b1 0x2a2c04d40af813a 0x3fc05780bb01de 0x2b6204dc5ef00b6)) (q (w 0x13b428b40af84c2 0x124405740e38346 0x2562057c5ef1a16 0x330c2238a951526) (w 0x6c24580e3015e 0x154436240e581b6 0x174a085cb77088e 0x3742086c01b1c9a))) (q (q (w 0x17d42ea85cd0c2e 0x27416d89350db6 0xb64086844d01ca 0x16c04d8e5b01b6) (w 0x31416c412d8036 0x165c4e840c581b6 0x67c339820706a2 0x5a437281cf02da)) (q (w 0x175465c85f50c2e 0x1b1472185cd070e 0x11340968473018a 0x342c0868367086e) (w 0x36c16c80e50216 0x19c29d809b1cb6 0x27416d805b0036 0x2a3c5148e908137))))) (q (q (q (q (w 0x32c23a89350d4a 0x32e44b58d0b0916 0x138426784ed0176 0x16542a18437088e) (w 0x173c52582d90b36 0x26465e8e5b0d8a 0xbd418089610bbe 0xb6c04d8dfb05fe)) (q (w 0x16c00d8067013a 0x266581847480cf 0x37ea04dc0c102f2 0x173c2ea85df14a2) (w 0x6c04d8437013b 0x16c0338c2702f2 0x342c223809c818b 0x6c29d8179018a))) (q (q (w 0x16c72d8067184e 0xbec0b0409d85b6 0xe5449e889a8197 0x14bc36281d50736) (w 0x2a546488893113a 0x39600d8b77088e 0x42e52585691279 0x25ac36b83690d8a)) (q (w 0x2a2c4b085df1952 0x32c04e848b01ca 0x1b1204ec05b0036 0x32e66289610a8e) (w 0x312086c09d0036 0x342c54580c585de 0x58429d8dfb1cb6 0x38ea096c05b021a)))) (q (q (q (w 0x19cc2ce823f11b2 0x122c2ea85f50dca 0x111c07286c50b9e 0x5e4177812d16ee) (w 0x4346fd81610a76 0x396c0338c270036 0x30245bb410d80b6 0x43400d80c51a16)) (q (w 0x2a2a062c05b1cb6 0x4b602d848b01ca 0x37ec09680c50da1 0x159c4b040c580b6) (w 0x27408680c5198a 0xc04065409d8036 0x173a062c09d0036 0xb42065c5e50886))) (q (q (w 0x380a086c6c50a9e 0x4b629d8cbb0302 0x29320a6c9f90df5 0x14542e2814f9232) (w 0x6c1bb84bb151a 0x70e276852f06d2 0x26cc52883e51a5d 0xd0c2ea85c50de2)) (q (w 0xda41c0859115ba 0x70a0e7c4ed0a5e 0x214c0e784bb12ce 0x14bc1b4801b09da) (w 0x294404f867a8387 0x17141a18b65081e 0xe042c886190baa 0x73e2978369127a))))))) (q (q (q (q (q (q (w 0x70c24580e5015d 0x14ec17e82f3197a 0x32c08682db05f2 0x2740628dfb0036) (w 0x39602d8067184e 0x3942ea8d9d1519 0x73c1bb86c50b2a 0x309c0e1812d1c0a)) (q (w 0x14ec17e82f3197a 0x43416d809d05f2 0x19c0628dfb0196 0x30ea0efc01b00b6) (w 0x2a342e281f58b36 0xddc0ef8bdf09c2 0x70c702812d039e 0x37ec16d82f90a76))) (q (q (w 0x3940338c27018a 0xbf41798cbd0b2a 0x32c362810d013a 0x25da072c01b00b6) (w 0x1b6c65c86b5070e 0x7c42ac85f30b3e 0xb6471d8e4305b6 0x37ec2cc893b05a6)) (q (w 0x342c2e685d5018a 0x16c00d80e516ee 0x16c0338156821b 0x38ea086c10d047e) (w 0x1a9463481578b2a 0x73e05d810c8387 0x243c28a811105a5 0x5320efc4ed1232)))) (q (q (q (w 0x2a0446d41fb80d6 0x77c057853b0baa 0xd9c05d81cf1972 0x32c2e685350ba6) (w 0x3945bb8dfb013a 0x16c06281610036 0x1b6c46785f4839f 0x77c0578475126a)) (q (w 0x37ec04e810d1972 0x173429a85d50196 0x342c2e9843706ce 0x16c00d80e516ee) (w 0xfa086c1cf018a 0x77e6fd8e050b36 0x13b448781090a29 0x24320efc0df03be))) (q (q (w 0x80e27685150212 0xfc23a89350385 0x32e41018e05015e 0x37c6858dfb03be) (w 0x381405789268387 0x1b40a641df9a16 0x82e48c8c151972 0x4340e1840103be)) (q (w 0x2740338c27039e 0x2ddc06580c51bf6 0xd9c2e6853500b6 0x6c07285d3086e) (w 0x5340be853a813b 0x4b2086cc1502c2 0x43448641c382c2 0xd9c04e816d0386))))) (q (q (q (q (w 0x3942e685d30a6a 0x19c61380c50196 0x82a02dc01b00b6 0x19e276892d123a) (w 0x77204ec0cb0035 0x14ec71f80c5932e 0x3822065c2db05ca 0x11cc1c38e430b3a)) (q (w 0x32c2fa86db126a 0x2b7446681310baa 0xfbc0a68c27045e 0x36cc5868437140e) (w 0xe0460a80671972 0x27448c88d1125e 0x16c700801b1bf6 0x23c428b848b1422))) (q (q (w 0x19e276892d123a 0x24b40338be113dd 0x6c2768517123a 0xfbc604859280cf) (w 0x25842ef8ab91496 0x2c9c71f40e58036 0x5fc29d8e5b184e 0x30ac0a681950322)) (q (w 0x91c1f7892d151a 0x25a086ce050c26 0xcfc72d81918612 0x5b4096817b1c7e) (w 0x10dc61d41c39c0a 0x396c66785ff0832 0x5b471f833f0322 0x6461c083c3077e)))) (q (q (q (w 0x10dc23a80bb14c5 0x1b6c20c89351876 0x6542fa8e5b029a 0x64429d82e50326) (w 0x8bc24881c3184e 0xe041df83c319be 0x24b47028e010036 0x64630c85d51386)) (q (w 0x45c01d8e3f0625 0x24d423a80bb022a 0x2e406585f50db6 0x17fc72d8b930286) (w 0x38fa065cdfb1c02 0x309c09681c30076 0x3814248816d0196 0x37ec70085ff1cb6))) (q (q (w 0xc240a180c48077 0x14ec6138e3f067e 0xec0a6819502fe 0x130421b85ff1cb6) (w 0x135458684db045e 0x6441bb83e51b66 0x4344e186190baa 0x3814700816d0036)) (q (w 0x2804243403b9bf6 0x27401d40c5986e 0x5b4033805b01ca 0x1d0430787528077) (w 0x396c4a480c48197 0x309c0c5814d030e 0xea062c16d02ea 0x31406584f5123a)))))) (q (q (q (q (q (w 0xee0b680671c0a 0xcfc0968a69184d 0x43606280cb0a0a 0x5340ca833f0a75) (w 0x31606280cb021a 0xec062890d1c09 0x264c06a403b82da 0x1bf2086c16d065e)) (q (w 0x1ce43a1876502e2 0x8f46688d1b025b 0x434276891d125a 0xec19a816d065e) (w 0x4362ef85ca8077 0x23320c8c37d12e5 0x4ac0cc41c389d6 0x3a600380e88257))) (q (q (w 0x37aa0ccc9751135 0x67c4c941cf801a 0x82e44e8a9a83bf 0x10c2108c89d1899) (w 0x17bc01f421986f2 0x8761bd8a54807f 0x862113c2f51a79 0x12ac648421986fa)) (q (w 0x8ce1cf86c48453 0x111c5bb82378912 0x2a9c0af822f0176 0x8e601d805b0036) (w 0xe3211ec4b11921 0xb1c29c81f900f2 0x1a4c323843b012a 0x36bc1b789470c9e)))) (q (q (q (w 0xeb428484e508a6 0xc241818008812b 0x17d400e8d868483 0x760248545159a) (w 0x6a123c3930701 0xddc2bb424997de 0x167c12983db0456 0x32c42ce8599109a)) (q (w 0x8d419985350c2a 0xcc402d83150492 0xa4005832f064e 0x2582124c16b0046) (w 0xccc00d824919d6 0x11c407c8327046a 0x173a124c16b00b6 0x5ac12480a31146))) (q (q (w 0x23414642498036 0x40416182a508b6 0x125406182e91342 0x1b6c34f86650c6e) (w 0x5141244251926a 0xc9c1998b748493 0x11c402d8249028a 0x335c2ca8d708493)) (q (w 0x2102129c4910e26 0x1c1c431806f0b36 0xb1423a81f304a6 0x19c448f893511fe) (w 0x195a130c34d0cd2 0x206447782718922 0x974129865084e7 0x9844d38d950cae))))) (q (q (q (q (w 0x94e6cc867111fe 0x24d4129893f08e9 0x25341398d990cd2 0x424083843709c2) (w 0x136c05d81a3033e 0x15c0b581671382 0x16c00d823f0f3a 0xcbc12484710076)) (q (w 0x15e0a28327045a 0x33840e880d302d5 0x27341938057046a 0x261202bc249028a) (w 0x3641a383450262 0x175456040d383c6 0x68c24585f51c0a 0x44c08c88ab11fe))) (q (q (w 0xd3405c866d0ce2 0xc4c65e83430496 0x1c1a3803b01a6 0x37ec172809d01b2) (w 0x34e02d80571c02 0x10a47028a1d1c75 0x24f42fa85d515ba 0x19c447f866d1156)) (q (w 0x122c07180ae8227 0x99c2cc8e3a845b 0x44c6a88351047e 0x32f40f583810b22) (w 0xe40188037029a 0x2c04e803b01a6 0x8b402d8e0105ca 0x34e23880571bf6)))) (q (q (q (w 0x30dc0a681130699 0x2432089c1ed0016 0x166c65c42498346 0x94e4568c211c86) (w 0x38141298bef047d 0x38ec08983ef0492 0xec49e83810852 0x16c70082e50016)) (q (w 0x44e00d85e703da 0x11cc1c385951c85 0x32e4238822d1606 0xddc0f485930b2e) (w 0x13b459b8e0484a7 0x6c2f3861909c2 0x9de59c8c6884c3 0x982146c67916bd))) (q (q (w 0x173c21b811304a6 0xb9411680d30bce 0xec00d8dfb013a 0x15c02d8e0108e2) (w 0x44e71e8cb881a7 0x236433888ff18d2 0x2a9425f8ab2845b 0x308408942538bbe)) (q (w 0x38ec2ce823f0076 0x173c4b086c504a6 0x44e00d89510bbe 0x321a129c4bd01c5) (w 0xc1c4b58b570216 0x94c70281130916 0x25842ef89510d8a 0x2c02b801b01a6)))))))) (q (q (q (q (q (q (q (w 0x124c116815681a7 0x8fc7008e5b05c6 0x220a085c6c50b3a 0xd3428a86690916) (w 0x42c70284ed01ca 0x25842ef85cf086e 0xb8c061803b0036 0x15c70080d31cb6)) (q (w 0x2bdc2e740e580b6 0x2c0c23a84370217 0x30c089c03b0036 0x16c7008e5b05c6) (w 0x15c0728a8b1bf6 0x1fd2069c47101a6 0x262072c86f0c1e 0x1faa0abc49105ca))) (q (q (w 0x94e417822d8c1e 0xeac1f084591555 0x11cc2fa85090a1a 0x19c449a88ab11fe) (w 0xd3424886690cda 0x94c072801b0b72 0x189402381d484c3 0xf8472186810aaa)) (q (w 0x14e41c183ab0aae 0x17dc284850d03e2 0x22ac47f82c108e6 0x176c152891f126a) (w 0x2944334866d0ce2 0x34413081d7069a 0x10dc22681570192 0xb9412980e50036)))) (q (q (q (w 0x6c248810b0922 0x37ec17280d30076 0x32602d80571c02 0x6642f3813f0435) (w 0x247400d85cf09b2 0x19c12440d189da 0x30c04c410b8346 0x10dc0858e5b1516)) (q (w 0xb940648e0501a2 0x3804238803b1bf6 0x326069805700b6 0x381472d8b03155d) (w 0x331425c84ad05b6 0x31d41bb856912d6 0x10dc22681d50286 0x12044a885cf0d8a))) (q (q (w 0x34c06489610bbe 0x16c700803b0036 0x292c61440c980ae 0x25842ef8e330d8a) (w 0xa32068c92d0036 0x17dc16184590762 0x3446fd82e90bfe 0x142428684e107c2)) (q (w 0x24d433286a50db6 0x39401d8aaf0d3e 0x30c064853b04a6 0x124c02d80571c02) (w 0xebc046867681a7 0x40c08082c30f62 0x1b6c31b8665126a 0x17d41f084530dca))))) (q (q (q (q (w 0xba42ea88bd17be 0x6c2dc8dfb0b9e 0x30c12980e50076 0x10dc249805b1c02) (w 0x34c21b88f5011b 0x3452069c0570036 0xc34068848112a2 0x38fa085c05b0036)) (q (w 0xc0c65e41d78612 0x28040ee41f18612 0x7c419f8e3f132e 0x16c00d8481067a) (w 0x32429d81a11292 0x34e02b80d31cb6 0x6a4033c0671219 0x32429d80d31c0a))) (q (q (w 0x1aac71d405780ae 0x95c13d827d029a 0x2312064c3571c7e 0x2b32069c1f30ab2) (w 0x1a7c128831d0cca 0x16e40468bc115f2 0x16c700803b0036 0x7762f78057184e)) (q (w 0x38140ee81d71cb5 0x38fa0ebc2db00ce 0x12440eb41f18616 0x19c70281f11bf6) (w 0x3440858d7683af 0x32da085c01b0bbe 0x9b4721823f0b36 0x12441ab80c91c7e)))) (q (q (q (w 0xba40ee40c9984e 0x42c0648dfa83bb 0xec0338e0503ae 0x326197805708e2) (w 0x3220ebc49117bd 0x1ac0fc41f186aa 0xb1c2f8814d0a72 0x19642ea81b70c9a)) (q (w 0xb9c2e78e5b0c46 0x10dc046801f05be 0x48c090801d0f0e 0x2a9c52e8bc108ee) (w 0x190c33289351156 0x142435786a50d4e 0x7c40858dfb0922 0x13b427a8e050196))) (q (q (w 0xec00d85b909c2 0x33c12980c908e2 0xcbc7008057184e 0x47c26c408d80b6) (w 0x404a410b954e 0xdb434885f5042a 0x11dc284850d09c6 0x1a6435285f11782)) (q (w 0x18f431d88ab0c52 0x6b40a680cb0216 0x39400d85b9036e 0x624880cf04a6) (w 0x124402d81dd1c01 0xcbc04680d11bf6 0x138c30d836c83bb 0x1a94284850d00d2)))))) (q (q (q (q (q (w 0x48c09089350f0e 0x33c51c8475024a 0x173c2ea800080d3 0x5340658069086e) (w 0x77472d81b7035a 0x32401d801b0922 0x94c072805b1c02 0x3446fd8057184e)) (q (w 0x10a000c32f011a 0x6c2e7810b0baa 0xba402b8c270076 0x470281bb1cb6) (w 0x2340688dfb0192 0x10e02d832f1c02 0x28e423a812504a1 0x2a2c0658043086e))) (q (q (w 0x38140dd81b51cb6 0x2340688dfb0002 0xcbc7008c27019e 0x6c2dc805b0192) (w 0x602b84710076 0x32e2021c4950135 0x122c28a891900da 0x396c0dc814d0132)) (q (w 0x13b4033892d0086 0x10dc22181571c0a 0x33c01d801b06ce 0x38041728057184e) (w 0x10e000853b00b6 0x135428a83e5029d 0x13b403381af1cf2 0x15c24580af1516)))) (q (q (q (w 0x10c2e785e50a6a 0x294400d85ef08e2 0xb9402185cf0baa 0x429d803b0036) (w 0x1072021c05b1c02 0x23ec7028e3b1226 0xb6c72d8cff19fa 0x19cc352834d19c6)) (q (w 0x11d408f869f126a 0x6c2ef80cf1472 0xacc1258cbc80cf 0x25ac51585691322) (w 0x10dc033848b129a 0x12044a885cf0d8a 0x10c6fd89610bbe 0x6c7008c270a76))) (q (q (w 0x402b803b00b6 0xccc1988c868087 0x25842ef8a2b00cf 0x8fa034c0430036) (w 0x166c427408d8db2 0x1b142ce823f00f2 0x15c3be801b0b9a 0x35aa04dc48b00d2)) (q (w 0xd3c1a6821304c6 0x190c55381210c36 0x11e434f80730ce6 0x16744478885070e) (w 0x1eac41d84370b32 0xcd43ac80cf10f6 0x11346ac86a30032 0x1cc2cf884e80e7))))) (q (q (q (q (w 0x134c01583fe80e7 0x14018879d0232 0x1a8c06685b08193 0x370c16d80c901fa) (w 0x1c4c429841910d6 0x97c612806b0e6e 0x166c66b8597111e 0x8fc43e836708e2)) (q (w 0x1f9c000881900e6 0xec02b877d00b6 0x113402183350172 0x179c24580690886) (w 0x3594427801b0136 0x1df43f3881900e6 0x16c00d848b00d2 0x10c00080570076))) (q (q (w 0x1cc12d823e8137 0x4841a7834d05ba 0x1a7c33983350eb2 0x21ec0678bc11472) (w 0x1f9c40c883b0f56 0xec02d801b0efa 0x10dc021800100ae 0x2c0c5e040738136)) (q (w 0x3465e589030193 0x31a45c184bd0edd 0x19c449a88ff08ea 0x1dac3bc88d90cd2) (w 0xb6c06887610eca 0x150c2cd823f198a 0x1b144b086d91812 0x26c039896100d2)))) (q (q (q (w 0xec02d801b086e 0x1df2034c00100ae 0x1b1447a80571d36 0x1ce00d80690ba6) (w 0x6c04dce3d0ba5 0x1a447a8073109e 0xdc01740698036 0x153428a84c70406)) (q (w 0x321c0ea83e5040a 0x5240a3837709aa 0xda426c8a4d0666 0x2ee411f40378d8a) (w 0x241452880f480e7 0x11c451e8c390f8e 0x29445e440f58bde 0x4862488bbe8217))) (q (q (w 0x163434f86af07f1 0x8ac08c82570176 0x48408582db114e 0x19c039803301ea) (w 0x8fc05c81d5023e 0xa3c5208c2d0332 0x16c36c854f0a86 0x1b142ea80010076)) (q (w 0xfdc2f380370982 0x17941c080570086 0x17bc23885cf0a6a 0x6c2e9836900d2) (w 0xde4d787608067 0xfdc01983771875 0x9ca019c01b0ac6 0x1dba039c7cf019e))))))) (q (q (q (q (q (q (w 0x1e407ac7651bb6 0x42e51984ed09c2 0x1f6443180cf1ce9 0x19c449a88ff004a) (w 0xd3403941218cd2 0x13842f780f50242 0x15c01d805b0216 0x133c21b80690002)) (q (w 0x1ce01984cd09da 0x15b4020854f0455 0xccc30a8a5f0b9a 0x1f7c1a782570662) (w 0x24d43e78473070e 0x1abc35280cf0ce6 0xdc24880250cae 0x1cc16d87c7114e))) (q (q (w 0x15c01d805b0036 0x1a42f780430002 0x13b426784e1086e 0x322039c033099a) (w 0x1f744078dd903de 0x7b40f381eb0ee6 0x13cc27680730702 0x15c238803b00b6)) (q (w 0xd9c03485ef0002 0x6c0198443086e 0x202c68d8d3a80e7 0x203c24a84910e42) (w 0x199436d801c8217 0x11d451c869f126a 0x6c2dc88030216 0x7e200ec0cf0636)))) (q (q (q (w 0x151423c864d070e 0x247c49a862303b2 0x19a40e580910cb2 0x12403b834d136e) (w 0x33c18d8079154e 0x346c37f4077882e 0x209c391882300da 0x32424a849100ee)) (q (w 0x401d85b9003a 0x10dc1b380690086 0x76039801b0066 0x24fc6188d1b1c89) (w 0x11ca03bc7dd08e2 0x1de2f780771606 0xfdc2ce80d1047d 0x30c44298a228123))) (q (q (w 0x17bc2388091127e 0x1dc1c387df0fba 0xec02d801d0f9e 0xd9c034800100ae) (w 0x760398033086e 0x214c03bc59d178d 0xfdc3bc82770ede 0x1ee42ca87650ee6)) (q (w 0x2e0c6aa893508e6 0x10dc1b383f70132 0x1dc3ba40918eca 0x10041338b130ab2) (w 0x214c28a87790de6 0x124438b876f12ce 0x1d94048848b092a 0x16c00e87610ee6))))) (q (q (q (q (w 0x1a400080570076 0xcc221836707ee 0x312a00ec0730036 0x1e41a940738bde) (w 0xe1c74d87de80ef 0x31a4352893508e6 0x214c3ec80770fc6 0x10dc02b803700e6)) (q (w 0x17bc3e387dd0076 0xb9401983670002 0x24fc02d8069003a 0xb943ee807310a6) (w 0x1f1c019836708e2 0x1a400e80370bde 0x1ce02d80570002 0x31a411f85991029))) (q (q (w 0x2f0449a86a500f2 0x203c429880b0922 0xdc03987cf1a76 0xd9c21b801d0f8e) (w 0x15c01d805b0066 0x7603485ef0002 0xce20f8aff0a29 0x47c390891314b1)) (q (w 0x203c5e08a3904a2 0x1ce24580cf100a 0x17941e98a7f125d 0x1cc21b85cf09aa) (w 0x16e427683350066 0xc6c02b803b0036 0x16c3e780690086 0x744038805101e)))) (q (q (q (w 0xb9c04a40738002 0x18a435285f50be2 0x6431e863b1156 0x47c3c68aa714e6) (w 0x13640cc85d50e86 0x16e421b85cf185a 0x33c40688030076 0x1a4248805b0f9e)) (q (w 0x6c000804319f6 0x15242cb88148123 0x2445e089350d4a 0x74403805b0f9e) (w 0x1cc40584910dfa 0x26a04ac0690002 0x1a9449a8bc1086e 0x25427080250133))) (q (q (w 0x6c039880b0922 0x16c3e780690076 0x1ce000801d100e 0x23bc01284910131) (w 0x1a401d801b09c2 0x74403805b0f9e 0x122c45840958002 0x214c0198aa70f8e)) (q (w 0x136440585d5023e 0x6c21b80910b9e 0x1f3c03485ef0076 0x201c402880f00b6) (w 0x2540398001003a 0x2462cf879c80e7 0x28e408f84db07b2 0x16c3e780cf0076)))))) (q (q (q (q (q (w 0x744038043012a 0x202a039c0730002 0x1cc24584910066 0x203c4028807012a) (w 0x7403480010036 0xf64048804280e7 0x47c1ea409189b6 0xcc49f88a70122)) (q (w 0x4238803b00b6 0x124424580730bde 0x24600d891d00d2 0x8fc589859d1c8d) (w 0x1c0c425806b04ce 0x214c5a7840113fe 0x21043938dd70a2a 0x12444968091103a))) (q (q (w 0x16c00d848b092a 0x7403485ef0076 0x44c034409180e6 0x16c3ea8dd7019e) (w 0x1cc00e80690bde 0x22dc55340958122 0x13642ea811f0bea 0x6c06484370b9e)) (q (w 0x24403980690076 0x26e5cd85cc8133 0x132413287a90dc9 0xf8427184110d02) (w 0x26a064c0250a1a 0x156406486a71156 0x6c2dc86c50fbe 0xcd46a782eb0076)))) (q (q (q (w 0x1e0c3e885ef0086 0xb9402d87e30fb6 0x254048859b00d2 0x166c5cf40c980e6) (w 0x32452840d18036 0x3442ea80910076 0x165c04a806900e6 0xb9404c40c9812a)) (q (w 0x25b204cc07300d2 0x13641e9811f14b2 0x2962085c91d09aa 0x11d41c185b30aba) (w 0x105c085843708e6 0x42e48e84711606 0x194068861307e9 0x29641e988d30666))) (q (q (w 0xcd408587c710a6 0x2643ec80331232 0x25448e80c9125a 0xec02d801b0122) (w 0x17bc021800100ae 0x10e039809d00d2 0x1b143ef809b0fc5 0x16c00d859b0b2e)) (q (w 0x1f6401286a71156 0xec02d87d5127e 0x7403485ef08e2 0x19602184ed09c2) (w 0x10c00d859b1741 0x2446ed88408123 0x1384276806505ca 0x1a401d80730086))))) (q (q (q (q (w 0x24944744043803a 0x841528539069a 0x1b5421b8b2f0bba 0x19e42e786470d22) (w 0x11641d885d5128e 0x14342fb85f507c2 0x1a7c35786e5004a 0x7401d801b0b72)) (q (w 0x1dc43b387650ec2 0x15c0008043006e 0x2a1c034849100b6 0x1a402180370eca) (w 0xec02d80570002 0x8fc45687788043 0x166c3ba859f0b2e 0x1dbc27680330916))) (q (q (w 0x1d9401b876b0042 0x7402187730ed2 0x15c01d805b0036 0x173a000c0690002) (w 0x762fa85d5088e 0x72010c03b0699 0x8bc010866d1156 0x7600d805b0002)) (q (w 0x752010c39f03a9 0x2d944d983d7013e 0x12143628395170a 0x2ddc6488893113a) (w 0x8bc4a88135088e 0x10e00d805b0002 0x75200ec01d0916 0x24f446988d50cea)))) (q (q (q (w 0x10c36284af1166 0x38043e9844716ee 0x8bc4a887c705ca 0x17bc00d805b0002) (w 0x4fc0104057868e 0x111c6618cdb0912 0x7602b801c8043 0x38431e87c70db9)) (q (w 0x1d943c684890472 0x26740cc88d50a9a 0x122c5bb86c50c2a 0x111c2e785d50086) (w 0x1f3c00d8001045e 0x7402d85ef065e 0x52c07681d480af 0x18540cc84d9013e))) (q (q (w 0x14ec2a68489067e 0x2ddc2e786c500ae 0x4117801d088e 0x35ca00ec01b00b6) (w 0x18542ce899d0b36 0x23d42e786c51bf6 0x4117844716ee 0x7402bc01b00b6)) (q (w 0x19cc1978e90803b 0x17d45ef86e51c0a 0x138424580570076 0x7408f84d909da) (w 0x111c2e785d50086 0x6c02d8001045e 0x38041748e5a8077 0x22cc01d87c7065e))))))))) (q (q (q (q (q (q (q (q (w 0x15c52089cd11ea 0x7408f84470086 0x16c000822f12a2 0x300426d401d8036) (w 0x145a01dc4ed091e 0xbec1644043836a 0x2e1a02bc1e502c2 0x58417d856b198a)) (q (w 0x38b400782d080b7 0x58417d85ef1712 0x15e02d8056801f 0x1411d82550b41) (w 0x315405085df07ce 0x6c41fb89fd05ae 0x3c02d81a905f6 0x1960b0833d0672))) (q (q (w 0x4241e28e8f0985 0x25346628ac505ae 0x16c71081fd0d8a 0x17bc5c4833d001e) (w 0x3322034c16105f6 0x2f1a034c0690bbe 0x6f4032800f03fa 0xce4197833d0352)) (q (w 0xfdc0b082fb06ae 0xcf400740658362 0x58402b822700e7 0x3a032c065065e) (w 0xce4197833d00b6 0x17c579405b80ca 0xbec02d8357047e 0x352a02fc1b102c2)))) (q (q (q (w 0xcf4007805f00d2 0xbec1ab8339065e 0x1ca007c05b02c2 0xcbc00780570672) (w 0x1fca007c161060a 0x2fcc39540579bee 0xbbc400405b9c32 0xa6c2e9405f8e3e)) (q (w 0xa8c32c40658896 0x3ea034c2c7058a 0x1ce4b08ab90496 0x1df2048ce351031) (w 0x10e43e64037806e 0x2054172888e812b 0xbbc45d40998fc6 0x1c8468f88148137))) (q (q (w 0x202c40388111032 0x3261748bf0813b 0x2ae2068c225005d 0x3874501410b8496) (w 0x211c4258727109e 0x48617289b68227 0x355a08ccbe90231 0x2bea091c8e905ca)) (q (w 0x4fc3c6414787b2 0x110c00d414b8286 0xb1c4948478829f 0x58670d884a82af) (w 0x6a63ef80cf0ee9 0x2c4204bc041012d 0xd120d6c93d0a5e 0x7ac62c8b89061a))))) (q (q (q (q (w 0x13d449e81ad03da 0x177c66485ef09da 0x373c28341ad8036 0x30c39741b18a12) (w 0x6f632f84750fbe 0xc2c0e5c4f50689 0x766159801b1c62 0x19c447f85091c09)) (q (w 0x14ea0eec4b90916 0x77616d81dd069a 0x1460b6808700a1 0x7641a1833d03ba) (w 0x12fc1df84b9078e 0x21e0d6837b09c2 0x19c447f8a291c09 0x14472d853b069a))) (q (q (w 0xf241e082db09c2 0x28ac718833d0686 0x13b41bd82b30bbe 0x25ac0d68cdd1a16) (w 0x34d2028c01b010e 0x76600d801d0d8a 0x1d3440581890e0d 0xc040ec41dd849e)) (q (w 0x21c4b5856900a2 0x6c0d682b30bbe 0x33141e2894c80a3 0x14600d81ad00a2) (w 0x21e40a8407100d 0x720d6c4070ff9 0x9a46d241f1855a 0xd140a3815102a6)))) (q (q (q (w 0xa742d2800f1972 0x136c58680c50aae 0x38141f48cc51c76 0x12f4256830f1ce2) (w 0x2ae42c484bf096e 0xab407d8a2b0916 0x144496810b003a 0x31600d85df1992)) (q (w 0x3c26d8e971219 0x7641f483ef1c6e 0x15c42b58acb0d8a 0x2d2455c8cc5078a) (w 0x7415680fb1456 0x3324028892d0216 0x316062801b0bbe 0xbfc4758ab70689))) (q (q (w 0xab407d80c50616 0x24b400d810b003a 0x30340d4405180a2 0x1ee423a84731782) (w 0x324468540c588e6 0x33420a3c48b0922 0x6a0a8c32f066a 0x1e5472f41538526)) (q (w 0x305421782188353 0xae463389eb0842 0x1da46e4868283b3 0x7e60058011002a) (w 0xc2452c80971221 0x13dc27f81e503ce 0x32342d1409789f6 0x1f844d4888a83cb)))))) (q (q (q (q (q (w 0xad408a41fd9026 0x177c51542058236 0x856145801c8427 0x8663a381731009) (w 0x86e3e7817d0df1 0x1d52113c2131c61 0xa1a115c77902e6 0x201a11cc24500fe)) (q (w 0x2964071423b850a 0x6c149801c8493 0x1b5c1598e308497 0x1c82127c94d0426) (w 0x96e38a872b031a 0x1e32130c1850e99 0x235a132c0d701c2 0x42c127426d8852))) (q (q (w 0x77453388e0849f 0x27bc6bb427382da 0x9de2ef88fb129a 0x2054387817d0ef1) (w 0x86e10d876084f7 0x201437e83291915 0x1c24194427d901e 0x5e40be86ef0e02)) (q (w 0x2c1c42e427d84fa 0x6a142c00f02da 0xa361fb8287805a 0x25a2147c4e11259) (w 0x2382149c3ff0056 0xa56007816d160e 0x215c4428b5110c5 0x1cdc0bc877c853f)))) (q (q (q (w 0x8e40f38282854b 0x10840dc80850e96 0x293c23482468373 0x85c1348b2d005e) (w 0x21411c828303ce 0x2c01881b901be 0xa3402841b9801e 0x91e223801a8473)) (q (w 0x237c20c83d116c5 0x964018839d0016 0x2dfc0b6800f160e 0xbcc6e3428381be) (w 0xace12186ce8553 0xbc05a83930981 0x241008269165a 0x35412c82a90566))) (q (q (w 0xa540188283160e 0x37c11c800f02da 0x2bc4568e4281bf 0x32f2100ce3b1bf6) (w 0x2c6212cc1e703d6 0x9a65d3838109a6 0x8e424587c51515 0xa0e00d801d052e)) (q (w 0x5b414287bb1219 0xa0c36488ad0b12 0x97c0058e5b05de 0x37ec2ac800f0a76) (w 0x7414b8e3b0472 0x100c141c5970036 0x79c2cd8e430b6a 0x7414b8291197a))))) (q (q (q (q (w 0x166c72142858036 0x8fc14281eb0506 0x6c00e82970b3e 0x246406f8b128507) (w 0xf2a14ac00b0802 0x802154c3930072 0xaa449e803301be 0x3c29d800b0f8a)) (q (w 0xa5c2cf823f03d6 0x15e4141801b003a 0x165c14281e30b36 0x243c06f42018472) (w 0x122c08888ad0567 0x37a15ac2db0016 0x100414a8b130322 0x7ac16d82b50402))) (q (q (w 0x167c11f825f050a 0x1564141800f0a76 0x8e46fd859b1c86 0x6c00e82971c76) (w 0x5b415940df8b2e 0x2bc43642018016 0x6c2008aff1c0a 0xa5671d853b04be)) (q (w 0xaa414983d304d1 0x2c00787c5052a 0x15e4362859f047e 0x166c721855903c6) (w 0x165c71d82391bf6 0x7ac141820101be 0x6c00e8297050a 0x172c2668a4a84d3)))) (q (q (q (w 0x17ec45c84d8852b 0x2f4c14a85d50dbe 0x5340dc819f0356 0x22cc7028d0b1cc6) (w 0x2c14983d314b2 0x390c2ac859f047e 0x165c71d82391bf6 0x7ac141820101be)) (q (w 0x122c00e8297050a 0x166c362801b04d2 0x2bfc4368e0481bf 0x9a424580df0802) (w 0x166c72185590402 0x167c11f825f0506 0x37ec71d828503d6 0x6c00e82970a76))) (q (q (w 0x165c11c800b001e 0x6e612f886c81bf 0x72100cb5d15c9 0x37c14684870532) (w 0x1b7c22842398036 0x136c09c801d0522 0xa34028800f09aa 0x166c01f413987b2)) (q (w 0x37c6fd84ed1c0a 0x6c09c828d00a2 0x5cc3a740df8472 0x1a0a09cc80f0ee6) (w 0x34ca11cc78d02e6 0x280434142698f2a 0x88611088d88507 0xa1628c8d090a2d))))))) (q (q (q (q (q (q (w 0x8409f814516f1 0x1854588413f99b6 0x204a146c44709b2 0x82a149c70d04ce) (w 0x50c0ea4295876e 0x4fc52080ed01ce 0x31ba073c52f088e 0x68c63b42b3833a)) (q (w 0x1cac462886a856b 0x6cc0ec42b78fb2 0xae6680871283b3 0xaee4838911194d) (w 0xb261c3849108ed 0x1bda165c2e90589 0x6ec14242cd892a 0x81c104803e8377))) (q (q (w 0x82627684da840f 0xb46007859d0f65 0x12a401d844716c9 0x396c01dc321094e) (w 0xb4e3968725003a 0x3bc4ad80350e31 0xb4c38e89570e3a 0x111c276899c85ab)) (q (w 0x5aa16ec1410e7a 0xb5415f82dd112e 0x1bc39342d5828a 0xb7e44b895485bb) (w 0xb8600689d70d29 0xb7617083d905b9 0xb74029c0530035 0x50450c86ef18ae)))) (q (q (q (w 0xb5438d82df000a 0x337c48841419cb6 0xb7627f851685ab 0xb7e2f983490b55) (w 0x33a2170cc1517e9 0x24640168135087e 0x504392872d07ee 0xb4c27685151cb6)) (q (w 0x33a409a82e0805b 0x50438b87250e5a 0x13b401687270a2a 0xcd40df402d85a6) (w 0xb421f81bf982a 0x50472d87250e5a 0xb4c27685150a2e 0xa5c09a81be805b))) (q (q (w 0x504392872d005a 0xb4c28b85151cb6 0x2c42016c01b09da 0xcbc01641358db2) (w 0x38520dfce5b0283 0xd1c12d872b1a32 0xb4e5bb801a84b7 0xb8612d833f0e41)) (q (w 0x280457689630e31 0x1cac0b682e11c32 0x1c4c6b8886a85c3 0x219c2ac82b685cf) (w 0xade4358ba510c6 0xbce39980c30fc5 0xa7405280a909b1 0x2a600e84ed055a))))) (q (q (q (q (w 0x50651e80bf0281 0x6a156c4ed09b1 0x13b448e42f58ba6 0xbe61458a9885ef) (w 0x300a140c28116b5 0xbee00787d518c2 0x1b6458886551145 0xf4245811885fb)) (q (w 0x2a143898a570e6e 0x320c435806d080e 0xccc10782af1032 0x289419a832f18ea) (w 0x217c07e80cf070e 0x213c43e815b05fa 0xc9c592859f110a 0x1450687e713d2))) (q (q (w 0x4662cc888f0db2 0x19a42c086ed15bd 0x2064133834f0f5a 0x684435871317d6) (w 0x217c5cc81a3033e 0xa344478885109e 0x1b642cc8a0d0b3e 0x1df44ad81671116)) (q (w 0x267c61741198232 0x2440be82b8841f 0x21f410788190c42 0x2463be816d107a) (w 0x5bc40c832d0eb1 0x1df40488737054a 0x24608c816d02ce 0x320a08ccc131cb9)))) (q (q (q (w 0x27a412a81ff0666 0x90c08c8c8283ff 0x27a43be859f03fe 0x2ec3e389b68233) (w 0x1f9c40c816b19c2 0x238c08c832f151e 0x2834193828b0122 0x6a048c01b107a)) (q (w 0x1c00e811991c6 0x2c9400d41ff801a 0x3a842558268841f 0x864134426788e2) (w 0x4e40968cd101aa 0x1da413442b982da 0x4b409c816d0572 0x6a2134c0d519a2))) (q (q (w 0x5b43b481a9982a 0x9a425a812d0272 0x6a215cccd101aa 0x9a425a82b90432) (w 0x3344096813902da 0x96c390413981aa 0x1bcc0bc86ee8353 0x63c0be87168433)) (q (w 0x320444342198432 0x1bc0d286fa84b7 0x1df2134c7ef1b62 0xa4400d42b9987a) (w 0xbf62e5801a8523 0x6a17fc5cf0035 0x177c00d43018ba2 0xc2e21f801a8607)))))) (q (q (q (q (q (w 0x6a187c5b9089d 0x172400d4315889a 0xa5e14b801a8633 0x6a14dc29b0035) (w 0x275c00d42998532 0xca655c801a8647 0x6a0c8c1910035 0x2b3c00d43319652)) (q (w 0xd16449801a8687 0x6a1a3cb490035 0x2b1400d4349954a 0xd5e59d801a8697) (w 0x6a1b6cab70035 0xac400d437996f2 0xdee2f1801a8563 0x6a1bfcba70035))) (q (q (w 0x258400d438996b2 0xe66648801a8723 0x6a1cdcb110035 0x331400d43a1943e) (w 0xeb65b7801a8757 0x6a1d7c46b0035 0x336c00d43b199be 0xefe66e801a876f)) (q (w 0x6a1e3c94d0035 0x37fc00d43cf9a7e 0xf5671b801a87a3 0x6a1ebccc30035) (w 0x29c00d43dd9696 0xf7e5a7801a814f 0x6a1f3cdb30035 0x120400d43f58f4a)))) (q (q (q (w 0xff66f3801a87f3 0x6a155c2ab0035 0x43400d4405941a 0x1036664801a821b) (w 0x6a208c96b0035 0xe2c00d44138e0a 0xce019801a8717 0x6a20bc5730035)) (q (w 0x8f400d441d8b72 0x86010801a847b 0x6a20fc9510035 0x42c00d44278bc2) (w 0x89e113801a8217 0x6a039c0730035 0x51c00d42138426 0x196032801a828f))) (q (q (w 0x6a13bc2770035 0x8a400d413f827e 0x93e127801a8453 0x6a215ca210035) (w 0xa3400d40e781ce 0xb5616a801a851b 0x1bf200dc1350035 0x91c5fd41359b2a)) (q (w 0x10e600a81fe8863 0x267400dc6150035 0x5b40b4443f848e 0x1dbc46585a882d3) (w 0x2bb435044438ef2 0x111e2038964888b 0x11263a981750eed 0x35ec61b8bc30b75))))) (q (q (q (q (w 0x11361bb8e4a8897 0x2da227c8530df1 0x2c3a05bc38107e2 0x106451a44598262) (w 0x1d843e987dd09e2 0xf9461d445b9af2 0x1cfa230c3e7048e 0x11ae0c3846989ea)) (q (w 0x1c7423584ed0fb1 0x2d6c19c8c6088d7 0x297a237c33d0f82 0x1f6404b8339067a) (w 0x1f4c23786f90316 0x1f6204bc46b02da 0x6340c4844f889e 0x113a23ec7d30fba))) (q (q (w 0x1f4c3ee817502e2 0x5c404b876082e3 0x11a4235847d0f9e 0x113e19f87ce812f) (w 0x1f4c3ee88531c72 0x1d82225c16d0896 0x11f40b887cf08de 0x3a620b8c44b0e7e)) (q (w 0x1d843ec8d2b0322 0x1f7439f816f030e 0x5c438e80970fa6 0x64c22c87d88897) (w 0x5c438e833f0f9e 0x5e422744698896 0x1c7422584690ec2 0xcfc10d417182e2)))) (q (q (q (w 0x23445c9421b82e2 0x1c7428c8e9f096a 0x1f3c0ca818f0fb2 0x5b43ee821b067e) (w 0x86e0b886f9012e 0x1e844cf82fb0f5d 0xce419e87c114be 0x1c743ec87cf0376)) (q (w 0x1cfc0c1818b0312 0x25c0b886f90436 0x25e0b687d30fba 0xd320b8c13118c5) (w 0x13e20c5c7cf0f8e 0x64460a41bb8366 0x29e43ee87d3085e 0x3194021421b8366))) (q (q (w 0x106c6334043836a 0x6d4021899b09fa 0x5c60ce81708087 0x28da0dacbad0a2d) (w 0x11643b0821b0b3e 0x11643b0821b1612 0xabc6a082c68437 0x1ec400087370516)) (q (w 0x1af435d86650d3a 0x155c1e283c918d6 0xc4c6fc842d0b6e 0xcf44278387057e) (w 0x21ac3e5888519ae 0xafc11781e303d2 0x163c2ca85990b2e 0x155c30683fa83d3)))))))) (q (q (q (q (q (w 0x1ae46b3853f0b0a 0xa2c16086610d1a 0x2e9443183870002 0xafc45388651082) (w 0x23fc3c085b685f7 0x23a446486630aae 0xccc29d431385ca 0x1384000828b0626)) (q (w 0x166411f81f30922 0x32e2189c3870b1e 0xccc72143c58666 0x8fc17d83c50626) (w 0x16642ca81e9067a 0xafc11782430b2e 0x13b427a858f0686 0xe6a0f4c1eb127a))) (q (q (w 0x7a660481e90c2a 0x4e40f989b11255 0x20b419e87b70ed2 0x16542cc89c1023e) (w 0x277c1bc83230176 0x13cc27a81eb057e 0xd9400a836706d2 0xccc4fd42fb83d2)) (q (w 0x541b383690602 0x20c430787ec8603 0x26c409c81d68627 0x1754189832f1382) (w 0x209417d822f0602 0x7a41b38365107a 0xafc27084f509da 0xeb405384d883af)))) (q (q (q (w 0xafc000822e83d3 0x30240f486df048e 0x75c15f83331496 0x15bc29185b683af) (w 0x13cc206824315e2 0x7ac0eb810b0606 0x6343f941d78b1e 0x1c920f4c7e90e82)) (q (w 0xbee4028747030a 0x42a180c6a50a15 0x171c412410b89da 0x4721a1c00b0022) (w 0x1a0a120c2410062 0x1e321e2c79902ea 0xf265fb8d7b15da 0x202a130c19304c1))) (q (q (w 0x9860d4826118e6 0x1e62206ce190edd 0x106e5768a0112c6 0xb4c05380a1076d) (w 0x9e404040a186f2 0x101c20487e30df2 0xec16942798fba 0x18f45a087e28077)) (q (w 0x1f7c61d815f0b2e 0x113426583bf0aaa 0x175404b810d0fce 0xec1a5848b0176) (w 0x47c1cd87d3068a 0x384014899d0ec2 0x28426c81490712 0xa612384890fba))))) (q (q (q (w 0x13cc3578b4513bd 0x122c01d87d90a12 0x5141c487610732 0x91c3e980970292) (w 0x47c27087dd0142 0x9e44b2428d851a 0xe043ea87d907d6 0x122c1a5803b11a2)) (q (w 0xe641cb839d004e 0xf340a483830712 0xa341f384d90052 0x25c16982b10142) (w 0x9e12387dd0fa6 0xa628283290995 0x18ec334832f0315 0x1f64254809702be))) (q (w 0x122405d80e10052 0xdf41f986c5073e 0x136408f802706ee 0x91c4ce87610732) (w 0x53 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1458263),(1,14794586003383372562438),(4,1026919682631073927),(7,1581239),(9,1080962878159519856),(11,657604719695413264),(13,14832820399),(14,178),(16,8523422707577852780694),(18,12987052816778924843040),(19,124259243835446),(20,66498853102097039879102518),(22,1013428126544494616),(25,8412728728488490164418),(26,102816619421831),(27,9150449851754554531870),(29,68917110659784407275552955),(31,1035928528602734689),(33,68917073721254764615311517),(34,941344690761965702),(37,1271282688770091462077457424766480533688680471),(38,9150666050926625734753),(39,4543774792309250200229201235247239),(40,2039994),(41,14429806731),(43,8265006138415116664865),(44,1121499123834839191),(45,8264852999535111446559),(46,7674566196924947456136),(47,9150422813657874776121),(50,124259243876499),(51,15235244200),(52,51509897194785923004818461721001803782),(56,11142324371707046256678),(57,9187505493681976541352),(59,16173883423),(61,115460466229386),(65,842258352268427370),(67,8855365002463449587776),(68,11744919630),(69,708186330525489717430808944659),(70,1859630),(71,465561775529117575319551556915063255744546),(72,74961887160650264221007992),(74,9150449853955188408377),(75,12214255649),(76,9150666030035837517881),(77,299615645461932312132623532057),(78,41210936217157393979016444960349552672),(80,1026944974284341430),(83,15167873171),(84,15101018294),(87,1008923976758403161),(91,310374076702168319229126953599075557261464),(94,9150666045430947217587),(98,846820507706706249576388157522),(99,58035339139943329654644769),(100,36574175471427282517827601),(101,12483526684),(102,569517102945257196904988704902),(104,7305743912039919829127),(105,36574175471421784959868953),(106,1008911880251736097),(111,1695927),(113,123709554942105),(114,1523813),(115,8523418197380484743327),(116,1035946125621125267),(122,4543735167950094162212433896407070),(123,963870386419859607),(125,1026919683100868776),(133,16711950509),(134,16711958738),(137,41210936217151951820151936521968410656),(140,873801144060690566),(144,4464404830053416042518),(145,4464404830053416091680),(149,824246153520504977),(150,864778000343892001),(151,968376734893449369),(153,58035339135439730027274273),(154,9150449851753615007760),(155,47153494035810483368894497),(156,105563720744993),(158,8855279415932480438384),(159,8523422700978568421526),(160,557129541675814602756499693591),(163,837743755846754393),(165,864778550032515136),(166,12483428368),(167,1745107),(168,102814941642785),(169,12550840499),(171,26297162157928486757777430),(172,1085491220019650705),(176,8855473096552094556231),(177,14362001441),(180,10671538209),(184,1026944423119020189),(200,16107970773),(204,14765670539),(212,1008911879848075288),(214,8855274878243026100282),(216,871582330290318916059782643791),(218,68917073725758364242411677),(220,279805884528870633537433624608),(221,8412728726287990104209),(222,846820506821127387566534443087),(223,123709487775768),(225,123708816744587),(229,995401083248869548),(230,194621209395299),(231,113262248255635),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(235,16174653495),(236,8412728725738234290321),(237,14905419600110310195234),(238,1008911880117420065),(239,102815008759953),(240,614076899472173896322188918918),(242,7626800098753644282063944331755574),(244,8265006138415385100321),(247,74961665921321318558793817),(248,181),(250,127008358678732),(251,10846928735012546469894),(252,878288799226003489),(253,102264245444639),(254,96723216019022085041291296),(255,13020651667),(256,554661820739554943554306703385),(257,123709018022039),(258,7969808679346279465096),(259,824254950284402785),(260,15101149338),(261,8486475169637500305608),(262,1035927981531660455),(263,102815746965651),(264,8597218685024632193230),(265,16711876777),(266,51),(268,711652313672458273),(269,123707273224246),(270,118210990121095),(272,279803768576604373966018437152),(275,1121521666037809324),(276,123709487784071),(277,8855148809891133005857),(278,12483125315),(279,14362787926),(280,279794095989347741577211330592),(281,124808999788679),(283,1022435327007178887),(284,58034195383254618657267743),(285,7600923336368410181665),(286,136903627317383),(287,1425454),(288,4624924238066569337966006432309383),(291,1761491),(292,8412728719690920353945),(293,1532085),(295,16711909592),(296,849263441162063704976221536281),(297,1523779),(300,15369453748),(301,1117024664419123305),(304,1008911880117485601),(306,7932964726946336424000),(307,68917073725762760007164049),(308,7600927855361804156975),(310,9003096596440562221194),(312,61056436032702362929070102),(313,123158188392481),(314,869295894763405457),(315,75264044981721456765845688),(317,8855301933380123099169),(318,72846082531392026856136735),(319,8855446079355061403737),(320,1085473625417703569),(321,5903674261699514384412),(322,68917073743772762751893657),(323,12550856782),(324,1072112596985051201050039861270),(327,1876061),(328,12282405043),(329,864770300876505137),(330,8486475169637500330190),(331,12550856883),(332,12282388627),(333,12550824083),(334,837769598330101906),(335,871584749544235018415329902624),(336,15033966688),(338,9150296712871999447073),(339,29319845686869884500394006),(340,70125667467950870095929479),(341,1121528264047075497),(342,15101214874),(343,116560246309013),(344,15168364725),(345,1013410532143898771),(346,1013410532143874201),(347,5030631862445970836595770831593519),(348,9150296712870456139806),(349,8892357587951122907289),(350,1080969473349263407),(356,103367622153040725921095702),(357,11437526291493953937430),(358,12618117929805699014681),(359,126456320942227),(360,127005874454574),(361,15168364722),(362,8412728729038178885826),(366,123709554950301),(367,7627097171416228316218063256559649),(368,1008924524231794712),(371,7140022271288687504652877993533472),(376,279805582297415733729370046486),(377,8855256894083166822423),(378,15168323762),(379,1843395),(380,1950157048633409558),(381,878307490923741217),(382,16376414418),(383,16376283314),(384,1855536378965262368),(385,2040053),(386,16712081601),(387,136903694655641),(389,14430150867),(391,963886882650996851),(393,1597626),(394,1728659),(395,11806208971939372072977),(396,16443400371),(401,14430060698),(404,16712040668),(408,15168364757),(416,11275575354),(417,8265019652512937033761),(418,14497276102),(419,1121521666105204930),(420,1121528813668950216),(425,1974318),(427,15168348347),(438,14765236371),(439,14794739153262386675778),(445,136904365793461),(447,1026932878649868442),(452,8338770594511855861814),(453,16174768309),(454,12027736546106405347334),(455,827042477460455760500823244872),(456,16711958706),(460,14497276039),(461,16376414423),(464,134155586724023),(465,1035941177416278150),(466,1035945575462789254),(467,1035945575865442438),(468,87421711761553),(469,16712007864),(470,1017928976990388370),(471,15638126746),(472,14430118089),(475,125358755233942),(482,67705601940171652054917151),(483,16711876792),(484,64986847074673984699244608),(487,15168102581),(488,1851573),(490,75263971208255959467368600),(491,118208171524235),(493,113263389532298),(494,15168102547),(495,14765695182),(499,14765711562),(506,127243907094936548807204902),(508,13087752374),(510,7158178969397471821958),(513,1695790),(514,102816619511962),(517,34155991682700714220716049),(518,8264852999535111446558),(519,8117513250619136376978),(520,16712007896),(521,1121528263376068787),(523,102816619380886),(524,8412670175645416308881),(525,1008924524769697888),(526,115),(527,1876146),(529,1121528809910419486),(531,136904366006482),(532,134156593627341),(533,14497276054),(536,118211325673610),(538,8855446081008154804368),(540,1532051),(541,1522279351851835410),(543,118210050777247),(544,118211795427475),(545,911196412728069753011326812190),(546,554662123266328911722218397792),(547,34155733468823776722993184),(548,711654510145839137),(550,1117015867454496920),(552,9003002005453882687644),(556,15100797085),(557,8154402232967904018479),(560,120960709173454),(566,995394484165582994),(579,102264380407942),(593,9187505488733838868674),(598,9187505488733100589209),(610,1117015867454570648),(619,1013425378637856907),(627,30226576963107594317611036),(640,1026942224498704541),(648,1008911879848984609),(655,9187505493132019622091),(656,116009685147786),(662,14094147738),(669,12886425664),(681,131956832059439),(687,58639802117304089702383750),(690,7158178974346951868550),(703,1013430876330262673),(722,34156139369260888915304480),(739,58034269170230913495998497),(765,113643491678320666228826199),(779,10671538315),(782,1008893738108371040),(783,14499438098204019736582),(785,14942159955973048975366),(788,3449143),(789,3023169),(790,3514655),(791,3547439),(793,3449113),(794,3514649),(797,3383583),(801,3547423),(802,14499591248083033849922),(804,1080987069696835665),(809,3481903),(810,968389930576674995),(811,61056435924611024069853206),(812,282270278373146871828672757766),(814,2892087),(815,12618036865563303231567),(818,3547447),(819,711649014735487006),(825,3547457),(831,1080944184179867760),(832,15052993570294320398402),(833,702641815480746012),(835,1080966725309087856),(836,34156139369251542462447686),(838,3481935),(844,3449175),(846,3514711),(849,1116972981198831736),(854,80273610948714),(858,3383655),(859,26296202859679909463449626),(860,3481959),(864,11142297321521979711530),(866,1884387),(870,74961702814824861019668632),(873,1801504180029521972),(876,1859759),(879,136355885244595),(880,8486466157489234174016),(884,111611974221965),(886,3383631),(916,12986944724889504055321),(925,968389380350853254),(936,8486340030308973068315),(962,819735405792378934),(966,864771402066083904),(967,1950089428668399638),(971,963869287847886934),(972,1008886590141939808),(974,842270998531358858),(984,12618009843414642122777),(988,8486430102296889712670),(990,1121523315305357481),(991,6715326495144419672203),(993,118208171556999),(995,1116998272919207993),(1016,8265105217604838694970),(1019,7464540800160039567491540285898769),(1062,120959836577951),(1065,1026944423118971025),(1070,1008911880251703329),(1098,810742502202245148),(1100,12322934001327489499206),(1102,14497276099),(1103,1026942225639678146),(1104,837753101695328313),(1106,9150621011627119288416),(1107,9150593972441799458873),(1108,871584749913088801011032358944),(1109,3449209),(1110,299615645461891771489036132384),(1113,8412692696941886718105),(1114,3383599),(1123,8486466127797655748697),(1128,1026940026280878283),(1129,120960037904523),(1132,11806425149669892284448),(1134,87971601784967),(1136,1008911880251637793),(1138,123705729663121),(1142,10671448097),(1147,1013424278857834649),(1148,118208238706841),(1150,11142342363015744405542),(1151,3514721),(1152,279803768724178326555694850080),(1157,6862904954082770862138),(1158,15101198496),(1160,1026944424931295426),(1161,13893214362),(1164,8412728724089973891266),(1165,878304192523108507),(1166,1802435),(1167,3383607),(1168,36574286156372784414244886),(1169,1445722008624758840),(1173,16926990787607296603275286),(1174,1876188),(1176,1292580927314640918),(1177,26599578080260235488083990),(1178,3383639),(1179,3088727),(1180,113256811585567),(1182,125359158264002),(1183,9150593984536427307062),(1184,12654903332112488210463),(1185,1876193),(1186,102815075917963),(1188,87971601784979),(1189,842261101920067731),(1194,12550660246),(1198,14430003350),(1199,13577312604388730609711),(1201,118208238706835),(1202,29319698112943136233275424),(1203,72846193360509896266252482),(1207,2941271),(1212,544988887400325145),(1213,8412728726839155613899),(1216,3481969),(1217,123615100291544634567647238),(1219,39881383643388025501506792008601681967),(1221,1035929631336022183),(1223,65289669010057027776749704),(1225,12550668447),(1228,1116976274834137143),(1229,8412728729037172129949),(1230,120960373448863),(1232,13872496542762075086873),(1234,13208332681418425950255),(1237,13557522589),(1240,1116999922856960055),(1241,1026936177319018690),(1242,279794095952431733781381193750),(1243,2398328961401299927062),(1245,1008885487811026975),(1248,115462278439071),(1252,36573216069562928042557465),(1253,102816283967647),(1254,1597594),(1255,1013416029702013078),(1257,8855301948225745174700),(1260,3449191),(1261,8412728729038313152706),(1262,118211594215559),(1263,8412710711340798935190),(1264,936862535503896711),(1266,927847086018789423),(1269,8412728726839155589314),(1270,968389382498336903),(1271,9187505493132019597506),(1274,9187577558973267247304),(1277,102266796662930),(1280,10738720907),(1284,136905573081145),(1285,8412728728488221696160),(1287,106115221528736),(1288,123709823721632),(1289,65289410679054060817121415),(1290,614086269569752754112901161119),(1292,123705729695889),(1293,3579082729848245190688),(1294,12987016787981636993041),(1302,118211594494102),(1303,36572404367797585294180384),(1304,19647110851799450076315670),(1305,1892398),(1307,819750799357165599),(1308,26599578134303431016529942),(1309,34155991687204313848086545),(1310,963870386419859479),(1311,120960373383315),(1312,14094540954),(1313,806231205188165770),(1316,1013430876196315281),(1320,4464634531777360625696),(1323,29319698144468883111936022),(1324,8412728726838417309849),(1325,29319698112917294823981078),(1328,711654513233231905),(1329,87421443293329),(1330,1855545173246074912),(1331,10738720925),(1334,1544765462205054998),(1335,16926990841650492131721238),(1336,1013430875927601309),(1350,134156526518476),(1351,10671570977),(1359,111225344855148633803726895),(1363,10551929453568162258970),(1366,13208413754460270772294),(1367,12618009843415447429145),(1368,1008893188419747873),(1370,1121523865061171353),(1374,1026935627563204762),(1377,36574286156395326617550880),(1381,75264487735107721721610434),(1382,11437373169657520209951),(1384,100616052662425),(1386,4464580488581832179744),(1388,9150593984536695742522),(1389,98417029406867),(1391,100949475365906288218857546),(1392,1040450275608510671),(1393,87971601817739),(1395,7158178969948368552070),(1398,118208238706823),(1402,569517707961641409315949715604),(1406,111229477430235300407083097),(1408,10738720791),(1409,188570606698528),(1411,100616052662407),(1413,8855473083357954695207),(1417,34155991687204313848217632),(1421,3579082729848245190685),(1422,702645114417717281),(1423,7933045809333962793113),(1425,1441205211435040793),(1436,194068164837408),(1438,118208171548817),(1439,106114214731921),(1443,7674534665130150518817),(1446,7932816108158230544408),(1448,12987052816778589241376),(1455,222109201236019),(1460,11437274089914821189654),(1462,873796744135131270),(1464,8486470663288824971398),(1470,1441187618107924497),(1472,968376734960574611),(1476,15369437304),(1479,1441214007527989280),(1480,918831641232777354),(1482,8302007726701247324358),(1484,963870386017198219),(1486,69822624248208381566926986),(1489,7896138811486837784735),(1490,8486511180284925698087),(1495,1049465171377447046),(1496,1035947225669755014),(1498,927843788424085562),(1499,1080943082922958895),(1501,113260302041135),(1502,13577312602188029632529),(1504,12617969311018801094687),(1506,7600896314770914394139),(1509,927847086958313519),(1510,8412584591307564245127),(1512,564559297937638673671957897362),(1513,837756402579759239),(1515,810742502202261534),(1516,864790096045736000),(1517,532370438769445160685529145479),(1523,65289410570967669760229511),(1526,8264857502583775559738),(1531,968361891486474387),(1533,115462546604170),(1535,1121502422503882858),(1538,118210050646151),(1539,102264245706799),(1540,1974499),(1543,7674750846158937096327),(1544,65289927304997658451706002),(1545,788223404620783751),(1546,8412728724089973784721),(1547,12987016787981905813536),(1548,1013431425616298014),(1549,534854175943384603354314457224),(1552,34155733468823776118824992),(1555,12483543070),(1557,8892357580805304238225),(1558,120960373448861),(1563,87421443252359),(1564,1117015863091470423),(1565,120960373604556),(1569,79171951386655),(1571,1117015867252736089),(1575,1008923974476578905),(1577,1008893188151312417),(1582,8855364996965891448886),(1587,68917073721255315042222240),(1588,12987016787981637378080),(1590,1008925627905581208),(1595,824246703410593945),(1596,12953313437),(1598,58639691477383589835980938),(1600,1117019159009247337),(1606,9150548930945954291766),(1607,13872496542763753201720),(1609,123615100178952994481725446),(1616,8855148803289835233310),(1617,10335526995),(1622,995411530085949638),(1623,98967590600810),(1626,8486430115490425069607),(1628,13825949774),(1632,837768498281513075),(1637,1008911880251326497),(1638,1008905284121591904),(1640,864778000343957537),(1641,1035926881885814886),(1642,8486322008206566809616),(1643,9150620988537844391975),(1644,7932973748439779303562),(1648,87421510426759),(1650,61056435924610470622994454),(1652,65289927304997659861041304),(1654,123708011438234),(1659,878307482668359705),(1664,8412728714190879137937),(1666,96768768688167),(1669,14362820694),(1672,136904835883177),(1673,2398324455051685470230),(1676,10671595553),(1680,74961665925842512922214550),(1681,7674714826158548066440),(1682,14942159963120948469778),(1683,950361788171845811),(1684,1085491220019675281),(1686,292764214429433881),(1692,100615985504289),(1693,864770298594459679),(1699,68917073743773313179074713),(1702,1441218405574565920),(1703,9150404801458388541468),(1705,11677196305),(1707,170978420654112),(1712,188030850195478),(1713,113261375471647),(1716,1013428676904624273),(1718,7600923336367873310753),(1719,963853891262038105),(1722,3210026233041166532633),(1723,75264635291046463315312792),(1724,927841589400092719),(1725,87421711687819),(1728,34155733486843122430631968),(1729,123157853044832),(1732,15369650290),(1736,65289927079803932852248712),(1737,34156139337725794375295008),(1739,106692167985821077882535953),(1740,96723215973965195295186976),(1741,1080977170870698031),(1747,8855364983771751915550),(1749,1441214007528063023),(1754,36573585126071831024295968),(1755,927843781712404511),(1757,113262181335071),(1759,11843201539279130247199),(1760,7674768860558251925640),(1765,1932165742687092768),(1766,96723215973969593341706272),(1770,113643491624268673533354039),(1772,74960116241692341310070841),(1774,100616052662419),(1776,1121530463137374361),(1778,1396214294466838550),(1782,6862891410292029530143),(1785,86868532781103),(1788,1117005966950203439),(1789,16644522104),(1790,7158160953350030549130),(1792,12483739702),(1794,15033909344),(1797,10551974491763392094230),(1800,8855301930079440609313),(1804,711654513232846881),(1807,68009678276660909224493103),(1811,4665330579186002438049520207462432),(1813,927847080649941023),(1821,16107651184),(1822,1859791),(1824,69521167673662056447795350),(1825,15436562534),(1833,1040450275608486038),(1835,100615985504401),(1837,12483493912),(1839,8412728721890346549408),(1841,34155991763778151293124625),(1851,113262785183791),(1852,107214867251356),(1865,7084369463005371957271),(1868,68917073743775511530954897),(1870,123709554925713),(1872,14497112150),(1873,616567892931419408538531381442),(1874,1099010814995218638),(1876,107212048482320),(1878,9150512907648506642489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91c01381f50d89 0x91c11b40298052 0x31a43f1418b804e 0x1b142cd87d50b2a) (w 0x86c31d87d90d4a 0x3b43b0840f02be 0x122c014818b0176 0x9c04b80070732)) (q (w 0xa612384d9023e 0xe041e9854d0745 0x10ac17f83b908ce 0x1e1404f80a50912) (w 0xf9c26c80550052 0x9c12387dd0fa6 0x1f3c5c787ae8053 0x9c362832f0b3a))) (q (q (w 0x1f6463486af0ce6 0x122c3ea87d313b6 0x38043ee8029012e 0x38f40138c090fc6) (w 0xe5449e409f804e 0x27c1a280270d8a 0x9e3e980290fba 0x1e32014c4530cbd)) (q (w 0x10fc11f409f826e 0x62e2778c2c826f 0x2b3405d89550ee5 0x17dc37286650586) (w 0x21f46ec81ef0ab2 0x7ac3cb894317b2 0x7be3ee81e703da 0x6345eb80cf0cad)))) (q (q (q (w 0x1334088874f02ca 0x43c1a083210916 0xeac20883290622 0x14cc2988cd303de) (w 0x21d44a1886117b2 0x21c400e828b0c1e 0x79c0f5839b0f2e 0x10741d087dd1b12)) (q (w 0x7b412c852f0a6a 0x8fc12f8b1a83df 0x122c2ce84e10e9e 0x14c420883290682) (w 0x7ac0f38bd90a66 0x7b443a894310c2 0x7be0f788710c1e 0x1d3c0c6828f1b69))) (q (q (w 0x21c430788610682 0x2f6443e87dd0f2e 0x7b40f782590742 0x7ac29785350736) (w 0x1dca0f7c94303ce 0x43c08880cf02ca 0x2e2439681570822 0x36d46ba838710fa)) (q (w 0xe6c2cb8797108a 0x8fc3a781f3031a 0x166419a83210fba 0x21845ec85310742) (w 0x7ac2ca8cd31286 0x107c14581ed03ce 0x24b42708d89086e 0x14d40f7841d0a5e))))) (q (q (q (q (w 0x7ac0f6892d0396 0x107c6938d88821f 0x138460b411183da 0xcbc66081108397) (w 0x7b40f5810f001e 0x13bc48e410f83ce 0xbdc42941119236 0x171c3cc41e7821e)) (q (w 0x7b649b85f683d7 0x21720f7c41907fd 0x43c0f741f58a36 0xd9c0a7891883df) (w 0xf4c6a3421b821e 0xd9c10d83ff099a 0x28c07e802b01ee 0x106211bc10f01be))) (q (q (w 0x27ec00e4259829e 0xa3619f8ab084f3 0x962139c23704e6 0x274a147c10f06ce) (w 0x118c08ec11d0482 0x472120c10f08ba 0x2f400e411d821e 0x9041c0811d097e)) (q (w 0x3f407b802302da 0x2f608783670146 0x41400482230551 0x9041c080bd0166) (w 0x13341e98b91048a 0xa3c1ff807f010a 0x3dc1b3816d04e6 0x3f40158023000a)))) (q (q (q (w 0x37c2cf85970146 0xc645464023821e 0x13341e9807f803a 0xd9c12c859707fe) (w 0x37c05180fd0056 0xc6400e40b3821e 0xce414e801c817b 0x133403f4105865e)) (q (w 0x335c144411d8b2e 0x195c0fd86af0922 0x1384267845b0a16 0x104400e8319151a) (w 0xffc20084350782 0x26ec1b38381023a 0x8fc15e859b045e 0x43c0a785970b3e))) (q (q (w 0xfb405e8618823b 0x4741e983ff07de 0x1c422140bd820a 0xb1c33089810ca6) (w 0x32840f9801d0516 0x2f43b087770eea 0x165c11f80230166 0x2ec11b859f0b36)) (q (w 0x37c05180fd0056 0x1c64a084748047 0x1a2011c2470045 0x1ac03a86ff19aa) (w 0x11c2cf823f146e 0x24645ca40478636 0x11ec0878367087a 0x23dc72f406988fe)))))) (q (q (q (q (q (w 0x28c1b380f90346 0x94440c40b3821e 0x373430787210f9e 0x5b433982bd03fa) (w 0xc3c505869f19da 0x11d426684d31d32 0x2e54245845d0a3e 0x167c1ff823f0b2e)) (q (w 0x8bc059802b01b2 0x10dc1b380bb00d2 0x43c10d80230146 0xfa4546406981be) (w 0xb0a05ec6190167 0x165c03f40fd842a 0x121a03fc4cd07a6 0x41601180a301b2))) (q (q (w 0x396a08ec0a3090d 0x3b41178e0519ca 0x1a405d8105023a 0x41603f802301be) (w 0x18046238657056d 0xffc55e889f0782 0xc64117802b01b2 0x4143ce824707fa)) (q (w 0x8c26d80690176 0x166c2cf823f0b2e 0x43c06f836700fe 0xb9c14486ae8057) (w 0x195c49f849119ae 0x41611784db09c2 0x229c43382311015 0x181408287d9174a)))) (q (q (q (w 0x41c1458319057a 0x2e8c0d0819f0212 0x1a405180bb01f2 0x8fc2cb802302ce) (w 0x37c03f859b0b3e 0xae123802b000a 0x381402882711bf5 0x2ec0158247045e)) (q (w 0xae03f80df00d2 0x51406f80a304f1 0xae015802300d3 0xac0b6806902cd) (w 0x43c0ec40238046 0x43c2518c108057 0x1fe087838080d3 0x22ca051c10f11a1))) (q (q (w 0x43c49e40f9821e 0x47608789ea820b 0x282a0ecc10f13dd 0x43c52c41fd821e) (w 0x2608780088437 0x2b2a111c10f0945 0x43c1a34237821e 0x916087889e8483)) (q (w 0x140212cc10f0691 0x43c2564271821e 0xa260878abc84e7 0xdfa07dc10f01f5) (w 0x43c4d9428f821e 0xaf60878bd08553 0x305217fc10f1799 0x43c4ef430f821e))))) (q (q (q (q (w 0xd1608783b68683 0x25ea1a3c10f1a01 0x43c4ed4349821e 0xde608789108697) (w 0x30aa1bfc10f1335 0x43c74c4381821e 0xe760878c66872b 0xca1d0c10f10a5)) (q (w 0x43c0104033821e 0xe8e08789668043 0x89a124c10f0491 0x43c0394227821e) (w 0x9de087827680e7 0xa1209fc10f027d 0x43c15d4285821e 0x99e08782668577))) (q (q (w 0x2da16ac10f05a9 0x43c0dd40b7821e 0x10e08780428377 0x6d20b8c10f02e1) (w 0x43c05041b5821e 0xee087803a8143 0xbf2087c0c30595 0x33c6b042cb8baa)) (q (w 0x8c72942fd903e 0x1e43b343b795c2 0x67c5808d608773 0xa0440143bf967a) (w 0x1bfc1df872305c6 0xb6c03c806f0ece 0x7cc2a086bb0d3a 0x20ac1ad83610f6a)))) (q (q (q (w 0x165c40d42818b2a 0x7414582c10502 0x7cc2a086bd0cca 0x165441585990f6a) (w 0x2692140c36106b6 0x36aa1dfc36106b6 0xd6c55686bd0ce6 0xb94140883306c2)) (q (w 0xc0c50482c087d3 0x742c1828b0b4e 0x18bc33286c70d82 0xfa435e86b51076) (w 0x20cc12f81f3077e 0x1c8a160c82f0502 0x2ec0b6819f136a 0x1bc0b581670dfe))) (q (q (w 0xee40a282811066 0x166c40d801d0516 0x1ed440182c11056 0x208a160c253065e) (w 0x12443b3872301c6 0x11cc17e82cd0916 0x38e40f835f06b6 0x38a17ec59f0581)) (q (w 0x38e41d8aad12de 0x33a421582950405 0x1b1400e803b048e 0xb0421f82bf06b2) (w 0x1b14181839a8407 0x2764556883b06b3 0x80c41188990d16 0x20ac1b0835d06b6))))))) (q (q (q (q (q (q (w 0xbf440d82811066 0x1bb4180420384a6 0x1d1444c8407031a 0x138427684f51046) (w 0x72180c35d06b6 0xc04071835d8826 0xd841ad832f1006 0x206c41582811066)) (q (w 0x1674129820305fa 0xa5c00e40e38582 0x20bc07187d1045a 0x65e0cb8c7681c7) (w 0x862101c26b04a9 0x8b642e8cd10056 0x94e24284651a41 0x1c8437e81770ec9))) (q (q (w 0x33dc39242198432 0x541a142818ed2 0xf5468883aa8583 0xc06524811c85fb) (w 0xaa207ec62901f9 0x2941cf81d300aa 0x91c1a28a2d0912 0x237202ac95d003a)) (q (w 0x9443343438342 0x38ea1adc4e109da 0x45a1afc01d052e 0x12ac0d78d91044a) (w 0x10e471d40b18162 0x219c13f81b0822f 0x89606b83408363 0x43a13fc4bb06fd)))) (q (q (q (w 0x9fc142410f83e6 0xa13fc1af036a 0x38c311400381c6 0xd0607184e6850b) (w 0x1a021b0c0e306dd 0x38c322436f81c6 0xee6071861e8757 0x324a1dfc0e31305)) (q (w 0x38c04743d581c6 0xfa60718d24811f 0x12a1f6c0e30cb1 0x1a1c1a2404b81c6) (w 0x14244cc8b3881c7 0x38427080690fc6 0xd1426c8a4101e2 0x122c08b8247106a))) (q (q (w 0x1a60c0815b0732 0xb6614b80f105b1 0x9ac13782b10025 0x366c02786c5047e) (w 0x1184154870f07d6 0x212c1cf806d09e6 0x38407c89ed0912 0x4ec6968733043a)) (q (w 0x20d40ad8069023e 0xe64433832f102a 0x91c4ee82d90fc6 0x4c60287788027) (w 0x38441458d128027 0x205406e89cb0e66 0x38c05d8867065e 0x19fc02984050fc6))))) (q (q (q (q (w 0x13e0098687022e 0x1de403c801b047d 0x13641ec884b009e 0x4c343867f09be) (w 0xab4009c117048e 0x266407e401b848e 0x3c431e84a90fc6 0x1a1c0af83990452)) (q (w 0x20540b9801b023e 0x4c0c58755065e 0xab200dc0bb048e 0x6c3bc80ed027a) (w 0xea00dc013048e 0x38c21584890466 0x20d412380130036 0x10340ad805a8027))) (q (q (w 0xee00789fa8037 0x4ca027c2f70491 0x56c0a04053818e 0x1a621f8bda80b7) (w 0x4b2063c00f03c1 0x1dba071c8e104fa 0x2a9a08bc7071aa6 0x1df2099c0cf1262)) (q (w 0x195a07ac03701ea 0x4f651e82b71872 0x2ebc1de84111836 0x13d426f845f1762) (w 0xffa0a0c22f09b6 0x18020b9cbb1048a 0xb9c1ff89f50776 0x62e28580250802)))) (q (q (q (w 0x24fc24880cf0ef9 0x2ebc23984790c02 0x1dd20f0c22f0706 0x8a63bc86f30fee) (w 0x33c0fd8047154d 0x116c1e086010452 0x26040f083ff0512 0x1aa43218665126a)) (q (w 0xc640c586af0d4a 0x8bc0b981170002 0x8fc002841d048e 0x138421b85970b3e) (w 0x37c008859b09b6 0xf6426f80230c2e 0x11c27a8ab0808f 0x137c011861709b6))) (q (q (w 0xf6426d84ed07b2 0xd3416187ce808f 0x11e434f86730cca 0x24fc6c087e2822f) (w 0x45c06787cf0fb2 0xabc06682db01ea 0xe0c11784370516 0x33611781c10002)) (q (w 0x50406681b70279 0x8bc27084df029e 0x13d42768323074a 0x306c00d40cd89b6) (w 0x13d420880cd02da 0xe945d783bd09da 0x53c0b9861703de 0x137c26d859b0046)))))) (q (q (q (q (q (w 0x1402385970646 0x37c1ec800d0022 0x9e2023c59f047e 0x11c0a480df001a) (w 0x33607e86a6808f 0x28207ac24709b1 0x68c15d411780ca 0x50603c823a827b)) (q (w 0x5ce05783a11add 0x5e443383470e65 0x20d4115827b0302 0x14220c5c8150ef2) (w 0x24d447f84751946 0x1d8a0e0c6690ce2 0x3ca0f0c7e90302 0x7be4ae889d0956))) (q (q (w 0x75417a83251399 0x74624381d106ce 0x39e2088c1111399 0xd420fdc91d09ea) (w 0xc410242299246 0x37b43b1422b81c2 0x92619f8e188467 0x258c63c8aed0505)) (q (w 0xb84124818702da 0x6fc39542498a0a 0x9ae5fb8444837f 0x2bb418d8bed02cd) (w 0x9240b6841a84df 0x258c0ea80a084f7 0x5b4576800f02da 0x273c4e68cd883ab)))) (q (q (q (w 0x2e040e881451396 0x9ec0b681d515da 0x14620e8c16d1402 0xa520eac39d09d6) (w 0x1094187811d0616 0x5b42ce859f03aa 0x54079873a83ab 0x3c0ea800b06ce)) (q (w 0x5dc38041d583a2 0xcfc53041778ed2 0x92415081d103aa 0x9241968e0483ab) (w 0x2c00a81ee84f7 0x744007827b0056 0x47460c8a4883df 0x306213dc769094e))) (q (q (w 0x9ee13d85171ad2 0x9ec0b7874706f1 0x6fc0b681d10036 0x35a213ec1ef0492) (w 0xc0428b4283894e 0x9ec0b7874704fa 0x7bc00d828302da 0x6e0e88249037e)) (q (w 0x6fc0bb80431775 0x6c6298a610492 0x6e0e881d5047e 0x145a021c4ab05b9) (w 0x12ac0b7c51b05aa 0x6c02181f902ef 0x6c255826702da 0x5d466641bf82da))))) (q (q (q (q (w 0xcf40bac89517ae 0xcfc0df801b0612 0x7440b6827483a3 0x756224886483a3) (w 0x6c0e88b3f02e9 0x5d619c833f037e 0x74625780e117cd 0x7be455848b0be9)) (q (w 0x23e40df81750519 0x1f200dc16d0036 0x5a203ec08507e2 0x60c3a140ed81da) (w 0x263a0b4cb1d0dfa 0x18403f8009072e 0x2382030c00b00c6 0x6c0b68b470a36))) (q (q (w 0x303c1bf406381da 0x18c42e82190a3a 0x3b4005801b02da 0x6c0b681f480c7) (w 0x5540e8417581da 0x556005851d06fe 0x46c08a80b500c1 0x55447080310456)) (q (w 0x5b4031817501c2 0x352030c0ed0036 0x6c0b680610a36 0x7843f9406181da) (w 0x23840188dc080c7 0x5b425580f901aa 0x184076800b0036 0x3344015821880c3)))) (q (q (q (w 0x6c030885d01f3 0x145a030c0ed0016 0x238409684ab06fe 0x2c00d816d0432) (w 0x55603083c301da 0xc442e802b19a1 0x3b4005801b02aa 0x2c00d80f882ab)) (q (w 0x5b4021817581da 0x10c23685168087 0x3842558205022a 0x554003816d02ea) (w 0x87c12180088087 0x1fc03e822b0236 0x38408a80b5043a 0x2c06a885d02aa))) (q (q (w 0x10c0b6801b11c2 0x28c1f3400981da 0x21740048245094a 0x2c07680610086) (w 0x5b40b740098036 0x1e32021c01b05f6 0xd2c1ca84d7163a 0x2402184a1023a)) (q (w 0x37422c82fb12c6 0x10e00d816d02ca 0x61400b8b4d0059 0x4c40a586830312) (w 0x2400d80430286 0x10e123816d12c6 0x186098809f0c39 0x11203ec0110055)))))))) (q (q (q (q (q (q (q (w 0x5b406b8d910162 0x1e32022c4ab0012 0x5e333801702fa 0x3e204fc2a51031) (w 0x6c42e80a38502 0x3d205ac0430163 0x2d4130813109ea 0x182058c01b0162)) (q (w 0x5b44b1834507ae 0x2c406e80090036 0xb7409c40438086 0x12ac021801b02da) (w 0x183c66540618162 0x6c021806100c6 0xf41d8805c8087 0x2904112827103d6))) (q (q (w 0x5b409d824701ea 0x238406a885d0012 0x176021801b0582 0x5b4220830f0a35) (w 0x2c625584711d42 0x2c433381bb0471 0x2400d84711d42 0x146a058c05d0956)) (q (w 0x2c40968017008a 0x2400d816d0956 0x17400d80a300ba 0x17407f80f8802f) (w 0x11600d80170022 0x4e402e807d002d 0x34ec6b6407d8036 0x6d400d807d0eca)))) (q (q (q (w 0xb4255807d025a 0x17400d816d008a 0x8b2022c0170022 0x5b400d804502ee) (w 0x5e02e80170022 0x374137805302c9 0x2400d816d04c2 0x260308043002e)) (q (w 0x144413581930791 0x184004812f0352 0x5b400d8043002e 0x59406c87308013) (w 0x23b40a281870d5a 0x5b414d832d0ea6 0x2b6c01d4017803a 0x740b680170037))) (q (q (w 0xcdc59f8cae802f 0x5ec38687310676 0x5c3bb81d502fe 0xdb413c40178a0a) (w 0x63453387528087 0x141400b88131996 0x2514356401782da 0x252401d40459296)) (q (w 0xee18d81a1003a 0xec3fd83430089 0x6dc621403b8342 0xedc6578849141e) (w 0xc1c01d87770f7a 0x20a022c4b1061a 0x8f41d780a1022e 0x2ad400780450d8a))))) (q (q (q (q (w 0x165c6b140458962 0x17601d87770b32 0x464030c0e113d9 0x24e403ec247008e) (w 0x1ddc041c831003a 0xf469140a38076 0x1b410582950e1a 0x21242038ac30916)) (q (w 0x91c1cd807d0baa 0x8fc00e824b057a 0x5c41880650146 0x1b14445803b0eee) (w 0x11402e825b110e 0xf600786c50142 0x3c02a80d704f1 0x20c5194045807a))) (q (q (w 0xf4022803b0eee 0xcbc0078042807b 0x28fc13c404589c2 0x138423a8437003a) (w 0x1d4c705863d0d32 0x33c19787fb008a 0x3c3f0803d10b2 0x222a022c03b0eee)) (q (w 0x1142458491049e 0x11601e885909c2 0x21fa02ec3870111 0x24d423b805d0b3a) (w 0x11400b85090d4a 0x1ddc00787e1019e 0x17601e88590076 0xe340f98de50039)))) (q (q (q (w 0xdac02e823f00f2 0xc34286930876 0x12400f80930772 0x24d4553847508ee) (w 0x1abc35286430cca 0x33c00b879f0a12 0x3c3f0803d10b2 0x11420e803b0eee)) (q (w 0x222c18683c68007 0x122c01e88590922 0x10fc07940038006 0x10ac1cc80a1022e) (w 0x313c245800f0db2 0x14200fc0030a0a 0x1a74164403b865e 0x1674161887f0cc6))) (q (q (w 0x11c424801d0516 0x2164061888b05d2 0x3c3f080030e62 0xb0c32e8c68807b) (w 0x742cc828b110e 0x1cc444582e9002e 0x11600787e10006 0x7c02280bb0855)) (q (w 0xec01e80471092 0x17605d8054807b 0x221c2038e27008a 0x222c26282e90b32) (w 0x3c3f080170a0a 0x212400f80030e62 0xee01d803d008e 0x21fc44382f11091)))))) (q (q (q (q (q (w 0x5c2ce85990b3e 0x1cc442c80c3003e 0xf600787e10006 0x277417f832504a9) (w 0x54c123859f0862 0xf400e80510232 0x96a01dc03b1062 0xb242fb88490b2e)) (q (w 0x198c48f869d0db6 0x28442c80c30586 0x222c174801f065e 0x1f8400187310076) (w 0x1b1400e828b001e 0x1d4a00fc59d10fe 0x19544f6403b867e 0x1f8405d80c310b2))) (q (q (w 0x1424270835c807b 0x198c47f8597002e 0x11c08c803d058e 0x1cc4028824b1062) (w 0x8fc43f81f30006 0x3c2cd87e1003e 0x313a01ec01d0516 0x46401e848b0732)) (q (w 0x20c400e8051008e 0x181a01ec0030a0a 0x5140b383af06aa 0x122c62786551822) (w 0x7fc125801d001e 0x181a022c0511062 0xebc195822317fe 0x195441881491482)))) (q (q (q (w 0x144125800f003a 0x20e0a28df280fb 0x7c11f807d0862 0x1f6028803d1092) (w 0x20e00f8083047d 0x181434f82db0f1d 0x10dc18c8c6d155e 0xa2c2828bfb07b6)) (q (w 0x25546f940898186 0x20c32b80891732 0x11403e88590186 0x5c282801d00a2) (w 0xc398800f0fc2 0xf4424801f047e 0x29c0a283ac803f 0x1541a282470d8a))) (q (q (w 0x30c05f88590eee 0x1cc400787e10176 0xd84369403d8006 0x2b405583b507c2) (w 0x143428489a10bee 0x23fc36d81010206 0xb0c331891f0c6a 0xba400e841d0516)) (q (w 0xec01e8045893e 0xc398801f1116 0x5c437800f0fc2 0x10442b481048007) (w 0x12c52b401f849e 0xf627a874c8077 0x109a03ec28b136d 0x5240484083829e))))) (q (q (q (q (w 0x213a044c6a3046a 0x1c82049cc17004a 0x3f433640a3859a 0x34a407140a79a9a) (w 0x1fca055c16d02b6 0x36ea056c801004a 0xd1468540b18b3a 0x1a9c05d80fc816b)) (q (w 0x2c206acc6900aa 0x23f43d140b18b36 0xd241f340d7838e 0x9fc2bf821881c7) (w 0x341411f40ed82da 0x323c57e85f681e7 0x19b433788ab1302 0x1b3207cc559069a))) (q (q (w 0xac0d9830f1422 0x1d3207fc4ff0742 0xf2080c2ad0a5a 0x81c16b403d89da) (w 0x456078803e8207 0x1fcc08a86c50141 0x47c1238345055a 0x8fc06f8db6822f)) (q (w 0x57452b411b8b32 0x2f208ec491080e 0x136c00e80bd8632 0x4743f982ad09da) (w 0x1fbc1c3811b0ffa 0x342c3fc811f01be 0x4b60588801022e 0x33c24881c11a99)))) (q (q (q (w 0x4bc05487f2825f 0x4b43e68d0b1002 0x47c0588801022e 0x4b608a8344822f) (w 0x47c1a7815d0381 0x13d418c826c825f 0x143a9801d17f6 0x494307811f007e)) (q (w 0x564603414b81be 0xf470287531092 0x166411f8dfb0296 0x52e06f81250c1e) (w 0x2f143aa83870239 0x1c208ec15b0ea2 0x7da038c40702ba 0xd3403c854105da))) (q (q (w 0x1a6c0e686730d72 0x197c359864d0d3e 0x22040b083bf050a 0x49c09480710f46) (w 0x76c131812e80e3 0xa1456a82eb05da 0x211c42187910ab2 0x14b421b80711096)) (q (w 0x51c00c8d0b023a 0x49408f803f025a 0x1c615f81270252 0x7f407c81af1141) (w 0x32c7218e3b1c0a 0xf40a784db007a 0x47c6fd80710202 0x52c06f81250c1e))))))) (q (q (q (q (q (q (w 0xf608b841d0162 0x26dc05d80cf0169 0x10a038cd4f0e7e 0xf4038804389ea) (w 0x47c08b8125063a 0x1c620a8a3a807b 0x218c39783a10e15 0xbd40cc81d2816b)) (q (w 0x3e427687f281f3 0x1b1412380f1022a 0x13b4015840e81e3 0x3fc22387f28057) (w 0xaa45e98383079a 0x28b45b884890916 0x3c419883450856 0x1ff403686fb0d8a))) (q (q (w 0x7ec12380e900ee 0x37c3f7880102b6 0x16942c0844680ef 0x3c601f814701d3) (w 0x1fcc0f389c91cb5 0x15645da87fb01e2 0x342c1c3811b0ffa 0x20043fc87ef00ee)) (q (w 0x36ea03bc0df02b6 0x2b0a078c0df0b32 0x3e60268147080e 0x175407c802b1c09) (w 0x1b140fd82470736 0x32e41af82cf1bf6 0x101c025402b81be 0x30472d81e71c0a)))) (q (q (q (w 0x342c0b983871266 0x1e7c036870d0056 0x390c1af8cb904b6 0x1dc30780f11bf6) (w 0x7ec06f803d0162 0x2202015c15b083a 0x12e24882c918d2 0xa2c17286b71a15)) (q (w 0x37ec00e8e010142 0x2c401e802b0d8a 0xf608a81028057 0x10dc68584910cbd) (w 0x1b627a852d01ea 0xb7a015c02b0a75 0x22ac36386190baa 0x1a2434586ed0b12))) (q (q (w 0x604702407787f6 0xf3403b40c18056 0x53c2ac838709aa 0x62c200809f0476) (w 0x5b448681e701fe 0x4e4277800902c6 0x4e427780ab029a 0x56c0608111016a)) (q (w 0xac0be81790302 0x44427780ed0162 0xac0ad81390182 0x6b43f7402b8a76) (w 0x27e028802a80ef 0x3a8a055c241003d 0x2d612383030482 0xc0c12082110c01))))) (q (q (q (q (w 0x183c00140c1848e 0x284421940ed9c0a 0x5c43240f18a32 0x3e600780a8802f) (w 0xfb2001c00310c9 0x1d416382c50546 0x1ea024c04903e6 0xa740068315014a)) (q (w 0x36007801d0672 0x190c332804902bd 0x138435780ac8093 0x29406784d90092) (w 0x28414e8d0b062a 0x1b1420e801d0672 0x2c43fc800d047e 0x14400780ed0f9a))) (q (q (w 0x13d41b6829c801b 0x34119801d0672 0x3b43f9815b001e 0x1d60f682cc801b) (w 0x3600780a90019 0x6c00e407b984e 0x43a052c07b0037 0x22a2056c69f0cca)) (q (w 0x39c06e8c3b09c2 0x28412386c50042 0x200406487f88043 0xea058c71f0df6) (w 0x3b405840c9870e 0x29403d81a50342 0x183c13440b19c76 0x2942ce823f0b36)))) (q (q (q (w 0x381402880b10006 0x2abc0de87268007 0x2840618d0a8163 0x37ec0658e5b008a) (w 0xc007830501ca 0x1ec0cd81a10d8a 0x38140018595014a 0x1ee21b81bc8007)) (q (w 0x8fa052c24d0419 0x9344c540e5846a 0x3fe126879c81cf 0x8fa080cc13047d) (w 0x31f411f406980d2 0x43e126855e8207 0x8fa088c24d07f9 0x2b9c11f40918122))) (q (q (w 0x45e101823e822b 0x8fa044c089047d 0x240b1403d807a 0x3407687628237) (w 0xc0b6801a801b 0x3b43e64003801a 0xe07c800f0006 0x141c08d8029011d)) (q (w 0x1bb449a88ff18d2 0x15642fb86db0dc6 0x23641fa866c801b 0xc15f80950fd2) (w 0x3e0f988010ab2 0x6e3248a3b0e0d 0x21443958c4700e9 0x1d624880c88053)))))) (q (q (q (q (q (w 0x102a047c6e10145 0x1ff43f786fb0ab2 0x10dc26a40a38ff2 0x1bec48583a881db) (w 0x15c0f4819511ba 0x5b400187f30fd2 0x5ac0cf8b9880af 0x1ff411087ee81f3)) (q (w 0x49621b84d8823b 0x15e001805700c5 0x18e0828913046d 0x23fc5a8840300ed) (w 0x2841178dd50dc6 0x1fa472186c50ab2 0x14415f8dfb0ffa 0x298c37d40778006))) (q (q (w 0x11c3538020820b 0x15405d8cd901fa 0x86028801d057e 0x1de3f98a3300ed) (w 0x1dc07ec2bf0151 0x2b642cd811c80ef 0x3c3b187f90042 0x1fb415f802b012a)) (q (w 0xc3f487fd00ee 0x72c194400f8fe6 0x364c338858911fe 0x1440074077971e) (w 0x3f402b400f81fa 0x2bc56a400f801e 0xb9412d80170142 0x1b1429d8dfb0c1e)))) (q (q (q (w 0x15e001800f057e 0x396c50e8a630299 0x29c6ba88ff0176 0xa2c71d834d0ce2) (w 0xb94010822f003a 0xafc1fc80030a76 0xb9400b8021015e 0x37ec702860f184e)) (q (w 0xac02b83f90a76 0x3e00782bf0006 0x1dbc3bc80770ed5 0x14400740218eca) (w 0x15e0cf8166801f 0x3a04ac0030a75 0x2861a9800f81fa 0x48a021c2bf0085))) (q (q (w 0x25472180a783e6 0x28600e828b0142 0x37ec0508595001d 0x10c30781e8801f) (w 0x2a400780170006 0x3804007c051057e 0x10e001809e802f 0x98204fc0df002d)) (q (w 0x10c61340a195a2 0xb6c034809c8087 0xb4440c804d007a 0x3c00187cf013e) (w 0x206201ec0510086 0x1b8401d849100a2 0xb44408803d1a16 0x1e2c40387cf010e))))) (q (q (q (q (w 0x27c00780030fd2 0x395c0a6403b883a 0x26c2ac8e5b00e2 0x32e47218dfb080e) (w 0x2c08182db013e 0x10c0268005000e 0x14451980170076 0xee0078026800f)) (q (w 0x91c00682db1c81 0x27c403878b028e 0x21c40c80031022 0x134077809f0006) (w 0xb6c1108112807b 0x10ac7208b1f0916 0xec01e80ef048e 0x27c0038043083a))) (q (q (w 0x1dc49f403d80a2 0x1f5462e87df0192 0xc3e787cd0f06 0x1c20e809f001e) (w 0x2062034c03d1a16 0x201c043881100ea 0x27c00187e90f16 0x30dc32481b880e3)) (q (w 0x44c42384910ab2 0x15640dc4075909e 0x26e40087f10ff2 0x12446238c371bf1) (w 0x6e42ac87aa81fb 0x32620380fd0192 0xa7c3578673171d 0x1d4203809b0192)))) (q (q (q (w 0x1c20e804d00e2 0x1a401e8d0b013e 0x15201ec0510086 0x10c01d806981de) (w 0x27c65c403b807a 0x17c037810480e3 0x27c40087f1023a 0xec04a80710086)) (q (w 0x185c5ce4075800e 0x20c4110829905b6 0x37ec30780af0002 0x5c03880431a16) (w 0x1c01e803b012a 0x30e4610403d80ea 0x5c038803d01b6 0x25401d8d0b0086))) (q (q (w 0x381471d8051000e 0xdf41b980b6800f 0x3c45388519056a 0xee0ce84ef0262) (w 0x1a015c02b184d 0x50c063403d8152 0x1c64728a1901d6 0x17c02781c30205)) (q (w 0x27c40080a305b6 0x1b141ee8071012a 0x13e0038043007a 0xa4c5de862b16f9) (w 0x53465c80cb1902 0x13c04f80030c1e 0xf7422c8071012a 0x1c021803d0d8a))))))))) (q (q (q (q (q (q (q (q (w 0x14471d800705ee 0x13e58380c6807b 0x17e0ce82b315c6 0x69c6ee8a01009d) (w 0xf404f8552809f 0x27c00189e4807b 0xae001802a80e3 0xf940fe8a150a29)) (q (w 0xc6461d84d506ee 0x13c148803b08a2 0x740c884ed00d2 0x27c00380030056) (w 0xc4c028803d002e 0x13430e8166800f 0x25c015816d160e 0x144201dc00f000e))) (q (q (w 0x25c0b6800315a2 0xea01ec00f000e 0x1c04b802b009e 0x2b4458e404d801e) (w 0x25c0b6805f012a 0xec003802b001e 0x116458e403b809a 0x4ac6bd80c6809b)) (q (w 0x17c00180a080bf 0x25c015816d160e 0xaa02fc00f000e 0x3c00380971a72) (w 0xac027805e80d3 0x17e0078007012e 0xf602f803d0055 0x28cc034804d00e1)))) (q (q (q (w 0xac01d805f007a 0x1c82015c051000e 0xaa01dcb1d02d2 0x2b440d4403d83f6) (w 0x20140b688250326 0x25c69c803c809b 0x3a7202fc007001e 0xdc4004805f098e)) (q (w 0xac01e804d06ea 0xc003800f012e 0x13456882fa809b 0x25c015803d02da) (w 0x1360018007001e 0x3aa40c78ad10e49 0x13202fc00b02da 0x25c01e805f00a2))) (q (q (w 0x1c0018805001e 0x42c21140078056 0x252401f86a28057 0x36c0cf8c370c2e) (w 0x185c6ee80c6807b 0x10a01fc0db033e 0x4f401d404d9a32 0xbbc581806c8077)) (q (w 0x32e46fd8e051c86 0x27c001853b1cb6 0x10c00b8131032e 0x94c2268c3a80bf) (w 0x10ac1238e41163e 0x27c021801701de 0xfe61b803e80d3 0x80427085d508a1))))) (q (q (q (q (w 0xf472d800312f2 0x38141e7806f029a 0x302429d8cb91bf6 0x5c003800306a6) (w 0x1a402f809f0086 0xe8c2ea81ee807b 0xc5c1ef84510cda 0x37ec17784ed079e)) (q (w 0x30240a68e5b0a76 0x5c4027813d06a6 0x10c00b809f0006 0x1c2ca8007007a) (w 0x98201ec04d002f 0xc01e81dd007e 0x3c00b80970086 0x5c4027803a807b))) (q (q (w 0x10c0038003007a 0x1440078017012e 0x1e18d80038626 0xa007c32f0005) (w 0x4640014017866a 0xf60a480028077 0xa01fc13b0005 0xc840014043828a)) (q (w 0x13e1938002809b 0xa028c2970005 0xc7c001405f81ca 0x1b6199800280d3) (w 0xa038c3570005 0xdec0014075841e 0x25e07f8002812b 0xa04dc3890005)))) (q (q (q (w 0x43c001409f9b06 0x28e46980028143 0xa054c1110005 0x73c00140af933a) (w 0x31e4268002816f 0xa064c9930005 0xe2c00140cb83be 0x3ae4e0800281cb)) (q (w 0xa077c2870005 0x1640014035806a 0x3c620b800280b3 0xa07ec00704a1) (w 0x544001406780ce 0x196032800281ff 0xa02dc05b0005 0x244001410383fe))) (q (q (w 0x4164e580028123 0xa029c0530005 0x454001410b92aa 0x44609b8002821f) (w 0xa089c5650005 0x4c00141159356 0xe04480028027 0xbd2003c0070091)) (q (w 0x126087803b062a 0xe42044c0690039 0x134218406980d2 0x43c30a8198821f) (w 0x100c36282470736 0xf34076410f803a 0x22141c38adf0266 0x1a94049804b09c2)))))) (q (q (q (q (q (w 0x26475686990d1a 0x1adc31e863f0c76 0x3a2025c0cf154e 0x1f8449f8559070e) (w 0x1f8c3f387df0faa 0x12440064093845e 0x1dd43be8da7006e 0x363bc875b0ed6)) (q (w 0x201c04386e112c9 0x124432b8121079a 0x12c067811f0122 0x741458093001a) (w 0x33c090400d845e 0x1f643b7886b1016 0x8bc00e828b001a 0x12e05984da801b))) (q (q (w 0x1a9428484e10652 0x89c24580c5126a 0x43421b830300da 0x3cc0ab40918d8a) (w 0x210415580cf070e 0x27c3ec876f10c6 0x43421b804d0122 0x43c117800f001a)) (q (w 0x1b140f8801d0516 0x362018089083a 0x3c048c0170271 0x14400e400d801a) (w 0x361a9800d00a3 0x12446238ce10005 0x29b204fc0430222 0x42c3e380b10176)))) (q (q (q (w 0x2fec01d843719c2 0xa2c0218111045e 0x35343708a568163 0x2ec06581c10c92) (w 0x1430b8b990006 0x3c1a980930162 0x40c04f801d0806 0x34088822f0086)) (q (w 0x6c06580288007 0xe1c1a98867114a 0x21ac40588a71082 0xc3ec88630542) (w 0x34088822f0806 0xe0068043151e 0x187200dc0fd0599 0x144001402980a6))) (q (q (w 0x42408383c68007 0xec30b8a011732 0x340018111003a 0x45c08080fa8127) (w 0x3c00b81c500d2 0x2fec290816719c2 0x10c00280950216 0x100c3628093003a)) (q (w 0x42a034c00d0006 0x44a049c05f1bfa 0x24c08280590c2e 0x340018069006a) (w 0x13a40a784d88007 0xd612382ac801b 0x2a32024c05f0091 0xab405186df06a6))))) (q (q (q (q (w 0x1d402781d309da 0x12636280030092 0xd4c025c04b0c31 0x13c36f805989da) (w 0x1240028bfb0112 0x290a024c0030806 0x7401ec03d007e 0x1341c8403f8092)) (q (w 0x23418180590093 0x16201fc03f0006 0xc00e82ad0632 0x1f8a001c03f0086) (w 0x23c40c403f83ca 0x1660d180c8809f 0xa02fcb990c2d 0x36fc1a640039466))) (q (q (w 0x1d65e5800280d3 0x1e2a044c0791d59 0x2d42046c1c901ae 0x35e4001408f810e) (w 0x27e03c80028127 0x14a4295895f10e5 0x2c671580028147 0xc0b380f90141)) (q (w 0x32d45b487268143 0x11c5b680968167 0x3f43d840978006 0x1dbc3b087b90efa) (w 0xae411040c58e2e 0xb8c3ea40cb8ede 0x2b402740d78e4e 0x26d2027c7211022)))) (q (q (q (w 0x165442540ad842a 0x1c9c3ea80bf015a 0x1ca074c003013e 0xbf46bb806780ce) (w 0x217407440738606 0x2dc3df40e980ea 0x47c05bc3450862 0x35c05f80ed9256)) (q (w 0x27c39387d5196a 0x3a403a885d0006 0x35c6ab80b281e7 0x3cc51e809f0faa) (w 0x1d442e800301d2 0x84065801281d3 0x1dac42e80030b2a 0x1c5c03a876105c6))) (q (q (w 0x355c162402181d2 0x3482065c71705c6 0xcc400e86550182 0x2ec060c6c507a2) (w 0x843ba81f30196 0x1d43b0885d0006 0x1654062402181d2 0x2b43bc81d70846)) (q (w 0x1d84010822f147a 0x217403a80e90e2e 0x3b2010c003083a 0x2b40098595196a) (w 0x27c3ea80d700b6 0x2c4010802d0006 0x35c03e8000805b 0x8bc03a809f0faa))))))) (q (q (q (q (q (q (w 0xc0a0802d147a 0x7401e80b6805b 0x16543dc801a807b 0x2b43bc802b0efa) (w 0x107401e822f147a 0x3fc3b087170006 0x144010802d0eca 0xc05585528037)) (q (w 0x272015c0b50043 0x24403801301aa 0x1c844058819093e 0x2ec0228742805b) (w 0xb42ca80c1002e 0x2401587c71032 0x202c3e78721101a 0x5b453382608057))) (q (q (w 0xb0c16d8072805b 0x40f886650516 0x1c8440587290d5e 0x417c869e807b) (w 0x204437081f30f62 0xb401e80870b2a 0x3a4c3e780030036 0x1c84405802b045e)) (q (w 0x202c066808e807b 0x13c01685951032 0x3a4c01e87c71032 0xc00d802b045e) (w 0x764127402b8f9e 0xf618184ed0852 0x32201ac0430069 0xac00d80031c3e)))) (q (q (q (w 0x13e02180f08057 0x2b2015c0510055 0x1cac3ec805b8186 0x23fc0d88c1700eb) (w 0xd342708671130e 0x84c2458c6d151a 0x7c403982db0622 0x8bc01580030606)) (q (w 0x8600d8021005a 0x1a141c783cd018d 0xf8c22b83b30756 0x2a7c6348b1309c2) (w 0x97c23884071202 0x19c447f86690dda 0x236433789810146 0x174056407d8012))) (q (q (w 0x2439587d900bb 0x1743ea40878006 0x14dc043807d0e4e 0x1f1c001802b0036) (w 0x154c00980090042 0x16c3ea405d8006 0x16e03a82210e4e 0x21cc00b80450ea9)) (q (w 0x219c39982f3111e 0xb4623805b0fc6 0x843e3805d045e 0x86015801b0006) (w 0x84c2458b030379 0x43416d8311086e 0x394604822f00e6 0x165401580b5005a))))) (q (q (q (q (w 0x2c8a022c01b0042 0x30c059891f0cd2 0x11439387d501ae 0xac05a822f0006) (w 0x432022c0210b2a 0x198c34e8479086e 0x30c1718387058a 0x21043ec8ba510c6)) (q (w 0x2d411780450e56 0xac00185951812 0x165401040458042 0xe6c30a80ae80b7) (w 0x1b1400e81f10caa 0x16e00d805b00bb 0x1ce000828b1ae9 0x1cc39b80a70e5d))) (q (q (w 0x8bc000828b0006 0x11402d802d0b2a 0x1ce00d802b0042 0x138449a807b1d49) (w 0x29444bc86690baa 0x1f643f38595069a 0xac03987d50e3a 0x311c11787c70042)) (q (w 0x6c02d802d008a 0xc0c276804a8043 0xf4010801b0086 0x2f4000402b8042) (w 0x13b410482ad045e 0x6c0218021006a 0xddc02f83da8003 0x13b410483a3098e)))) (q (q (q (w 0x4021800d006a 0x144010801b0056 0x204406988188003 0x3639087cf102a) (w 0x115404583e916bd 0x8a43ba872f08ea 0xb1466b81f3118e 0x18cc046803f0586)) (q (w 0x22d448f89351156 0x2364334866d0c76 0x1f1c0068a3d04be 0x166c000401b845e) (w 0x17da015c3590043 0x1c2ac849f0dca 0x202c4088819017e 0xc3b287210f9e))) (q (q (w 0x41fb80ef0f8e 0x2ec161402d883a 0x9c123891f1a42 0x236400e86690516) (w 0x3bc3e38003005a 0x33a2016c00107ee 0x7412384ed01c6 0x1b14198802b005a)) (q (w 0xfdc07780130042 0x165c000402b8002 0xc42015c02b005b 0x2a3413b80e701a2) (w 0xec48980630726 0xc0c1c880470092 0x1b1407b800303e2 0x41fb80ef0042)))))) (q (q (q (q (q (w 0x2c2c03440358056 0x3400d87790fc6 0xc01080350f8e 0xfdc077802b045e) (w 0x6e07f802d0002 0x1b1408680230215 0xae000801b0042 0x10c02387c30075)) (q (w 0x341178035803a 0x41fb80ef0036 0x165c00180210056 0x372c15b400d8002) (w 0xab40578663188e 0x42c05d80230586 0x8bc00e828b0086 0x1f1c00d8003006a))) (q (q (w 0xfdc07780210056 0x22b2016c02d0002 0xc3f18035191a 0x1f7c00687c70036) (w 0xac01687e70042 0x165c00083f701de 0x32400d40018002 0x6007800102da)) (q (w 0x9cc6f084f300cd 0x40f8801f0606 0x10441e08cac801b 0x89c25f82588037) (w 0x25400081d7021a 0x33c1a2822e803f 0x154c00140218176 0x2a341c9801a8057)))) (q (q (q (w 0x18c489803b097e 0xac1818001008e 0x1b141c8810d0092 0x34362801f001a) (w 0xe4073802e8037 0x26c25f8a130726 0x1f5402380630046 0x4340248077055e)) (q (w 0x1f3c00080030722 0x1f8c36280830fb2 0x15bc208401f802e 0x40868259097e) (w 0x34362801f0057 0x166c403401b8036 0x3ab200fc00300f2 0x27c518803b008e))) (q (q (w 0x15412f80bb01c2 0xa2c00080030026 0x97c0448a30805b 0xd6067801d0516) (w 0xc01a809f1095 0x74016822f0b36 0x35e200fc01b003e 0x7e00f80030b36)) (q (w 0x7a016c25f1461 0x134010401f8b2a 0x9944f6878c8043 0x404f8807008e) (w 0x32d41184035848e 0xe6001809f1d5a 0xe0407a86110b6d 0x2eec08f82570aae))))) (q (q (q (q (w 0x213c5378a311242 0xc03c8ead196a 0xa2c1cd85d50662 0xb4c01086c505a6) (w 0xe400940218d8a 0xb4c01a828b0042 0x7c00d86c500ca 0x11c030803a8027)) (q (w 0x412382d30026 0x2a9a009c01f0d8a 0xd041b7862d07aa 0x114c1c283e10cc6) (w 0x945a882c70032 0xa2c3c68bc108ee 0x40c023869f0d5e 0x12440f98007003a))) (q (q (w 0x202c40c88111c56 0x1074001878b101a 0x48c4274007819e 0x741458079196a) (w 0x247c53240198006 0xc4478cd7058e 0x8600e828b019e 0x23fc5e0835b0249)) (q (w 0x198c08f825f0d3a 0x124456686b71462 0x33c001802105ca 0x862cb801d0516) (w 0xa2c118859710cd 0x845d288a7003a 0x4c11780070032 0x1e00d801f0006)))) (q (q (q (w 0x244c14740138126 0x28e4017811f0726 0x2e3a00cc4370046 0x17ea010c0030382) (w 0x57c31e88ab0596 0x1ba2010c021023e 0x78c04080850356 0xc05289e1042e)) (q (w 0x82011c0010062 0x5c05c40198032 0x40a784c115ea 0xf4c038807e802f) (w 0xbc1c980170552 0xc401180190176 0x398c16d84010df2 0xc2ac88ad0372))) (q (q (w 0x1f9c3ec86c50002 0x9c49f822f0fbe 0x7401d810303e2 0x165c3f14017808e) (w 0x6c3e7801f002e 0xb2003c013000e 0x165402a87790176 0x1de2009c7610006)) (q (w 0xc3b582210b2a 0x4c117859b0922 0x29c3ba40138516 0xc00e828b0026) (w 0x1df401b87650ec2 0x14400d80070ede 0x13448940078122 0xc5dd80330436)))))))) (q (q (q (q (q (w 0x13b400083a1003a 0x25c4f24007800e 0x59c085819f01b2 0x1c00080030086) (w 0x406e813e8027 0x4d405d8a30802f 0xa2c037810b0df2 0x2d4200cc25f003a)) (q (w 0x1c0c42787d51b2e 0x67c32480191082 0x4c00080030192 0x1c00b822f001a) (w 0x5940cf8bb6802f 0x26442589b70176 0x400180170fc6 0x34009801d0516))) (q (q (w 0x25a006c0070086 0x10c006810b01b2 0x362ca80070002 0x10c0238ce10151) (w 0x282009c0010006 0x299c0ee8c370052 0x340b689490012 0x154a004c0070002)) (q (w 0x2400380030026 0x10c02b8000801b 0x1b140154017800e 0x17200cc009001a) (w 0x48a00dc0070012 0x279437c871319aa 0xc00480170032 0xf2a00fc01d0516)))) (q (q (q (w 0xe9c0b3816b0212 0xa3c1ed8041000a 0x186421485af0b5a 0x31c036831901f6) (w 0x7c400e8001015e 0x335c16340058086 0x19a449f8491123e 0x2ec1178d991436)) (q (w 0x138400e828b0006 0x28ba002c10b000a 0x143ec886b174a 0x34003801f04ba) (w 0x5c00c801b13ca 0x7414580030012 0x772001c0070026 0x1c00b80031a32))) (q (q (w 0xc02c80008007 0x36c0274003800e 0x3c00080070006 0x2001c3690003) (w 0xd9c00040058016 0x261b18000800f 0x2005c0110001 0xd94000400d802a)) (q (w 0x33c24488208023 0x13841e282a70176 0x247408a87d3023e 0x1c412805109be) (w 0x3400280010012 0x209420380110016 0x43b4867f103a 0x2e00680050016))))) (q (q (q (w 0x3ac00582f70001 0xd4a005c0070022 0x10c000800b1cee 0x2e003801109be) (w 0x47c02989b10d6d 0x137c007810d0516 0x406f87d3003a 0x440038003000a)) (q (w 0x47c19140038016 0x257424580bb14b6 0x4408d88211d42 0x108441280030002) (w 0x1ac1ff8ea90802 0x1400580010ed2 0x4407580110012 0x100c0054001800e))) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h7 h59 h61 h94 h95 h109 h111 h117 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577744 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4063,(R u1 Z9 1),(R u1 Z9 1)⟩,Z951,Z2011,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z402 u71 71),Z4154,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1228,(R (R Z2217 u111 111) u123 123),Z3641⟩,⟨Z588,Z1430,(R u126 Z2374 126),Z3905⟩,⟨Z787,(R u98 (R Z1745 u66 66) 98),(R u61 Z2708 61),Z3982⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4082,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1008 82),Z2046,Z3323⟩,⟨(R u65 Z446 65),Z1286,Z2250,Z3745⟩,⟨Z619,(R u94 Z1479 94),Z2513,Z3925⟩,⟨Z809,Z1794,(R u119 (R Z2855 u117 117) 119),(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z187,Z4105,Z187,Z187⟩,(R u94 (R u82 Z1107 82) 94),Z2094,Z3465⟩,⟨Z519,(R (R Z1363 u31 31) u59 59),Z2270,Z3813⟩,⟨Z658,(R u126 (R u94 Z1545 94) 126),(R (R Z2620 u55 55) u59 59),Z3945⟩,⟨Z826,(R u98 Z1837 98),(R u61 Z2929 61),Z4027⟩⟩,⟨⟨⟨Z287,Z4134,Z287,Z287⟩,Z1192,(R u98 Z2151 98),Z3577⟩,⟨Z547,Z1399,Z2329,Z3862⟩,⟨Z751,(R u34 (R u1 Z1669 1) 34),Z2664,Z3964⟩,⟨(R u82 Z903 82),(R u34 Z1916 34),Z2994,(R Z4045 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4068,(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,Z2020,(R Z3123 u128 128)⟩,⟨⟨Z406,(R Z4159 u117 117),Z406,Z406⟩,Z1233,(R (R Z2222 u111 111) u123 123),Z3680⟩,⟨Z598,Z1437,(R (R Z2458 u47 47) u64 64),Z3911⟩,⟨Z791,Z1764,Z2753,Z3986⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4090,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1012 82),Z2054,Z3333⟩,⟨(R u65 Z452 65),(R u18 Z1308 18),Z2255,Z3761⟩,⟨Z632,(R u94 Z1527 94),(R u34 (R u18 Z2557 18) 34),Z3929⟩,⟨Z813,Z1799,(R (R Z2883 u55 55) u64 64),Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4109 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u94 (R u82 Z1119 82) 94),(R u109 Z2103 109),Z3496⟩,⟨Z528,Z1370,Z2274,Z3828⟩,⟨(R u109 Z664 109),Z1623,(R u119 Z2626 119),Z3949⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),Z2948,Z4031⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4138,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1210,(R u98 Z2158 98),Z3614⟩,⟨Z554,Z1404,(R u109 Z2356 109),Z3868⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 (R u65 Z1695 65) 98),Z2681,Z3968⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),(R u126 Z3003 126),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4073,(R u65 Z30 65),(R u65 Z30 65)⟩,Z970,Z2028,(R u126 Z3220 126)⟩,⟨⟨(R u1 Z423 1),Z4165,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1265,Z2229,Z3697⟩,⟨Z610,Z1441,Z2472,Z3915⟩,⟨Z795,Z1777,(R u126 Z2799 126),Z3993⟩⟩,⟨⟨⟨Z172,(R Z4094 u117 117),Z172,Z172⟩,Z1051,Z2058,Z3420⟩,⟨Z486,(R u82 Z1323 82),Z2259,Z3773⟩,⟨(R u109 Z648 109),(R u126 (R u94 Z1533 94) 126),(R u98 (R u82 Z2583 82) 98),(R Z3935 u117 117)⟩,⟨Z817,(R u34 Z1811 34),(R u119 Z2889 119),Z4018⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4115,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1151 u31 31) u55 55),Z2117,Z3536⟩,⟨Z532,(R (R Z1389 u95 95) u123 123),(R u109 Z2311 109),Z3832⟩,⟨(R u94 Z700 94),(R (R Z1631 u31 31) u64 64),Z2636,Z3955⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1877 u45 45),(R Z2963 u125 125),Z4036⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4144 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1215,Z2170,Z3618⟩,⟨Z558,Z1421,(R u126 (R u109 Z2361 109) 126),Z3896⟩,⟨Z779,(R u98 Z1730 98),Z2691,Z3973⟩,⟨Z917,(R u98 Z1944 98),(R (R Z3092 u59 59) u64 64),Z4054⟩⟩⟩,⟨⟨⟨⟨Z88,Z4077,Z88,Z88⟩,(R u82 Z998 82),Z2041,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R u65 Z437 65),Z1277,Z2236,Z3719⟩,⟨Z615,Z1446,(R (R Z2485 u111 111) u128 128),Z3921⟩,⟨Z805,Z1782,(R u127 (R u119 Z2841 119) 127),Z4000⟩⟩,⟨⟨⟨Z176,Z4098,Z176,Z176⟩,(R Z1072 u117 117),Z2068,Z3452⟩,⟨(R Z510 u66 66),(R u94 (R u82 Z1331 82) 94),Z2266,Z3789⟩,⟨(R u109 Z653 109),(R u126 (R u94 Z1539 94) 126),Z2604,Z3940⟩,⟨Z821,(R u98 Z1827 98),Z2912,Z4022⟩⟩,⟨⟨⟨(R Z244 u71 71),(R Z4119 u117 117),(R Z244 u71 71),(R Z244 u71 71)⟩,Z1184,(R u34 Z2134 34),Z3560⟩,⟨Z543,(R (R Z1393 u95 95) u123 123),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3854⟩,⟨Z719,Z1659,Z2652,Z3959⟩,⟨(R u18 Z891 18),(R u109 Z1893 109),Z2969,Z4041⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4148,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1224,(R (R Z2196 u47 47) u59 59),Z3633⟩,⟨Z562,Z1426,Z2368,Z3901⟩,⟨Z783,(R u98 Z1736 98),Z2695,Z3977⟩,⟨Z940,(R u7 Z1965 7),Z3111,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4065,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,Z2013,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z403 u71 71),Z4155,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1230,(R Z2218 u111 111),Z3642⟩,⟨Z590,Z1432,(R u126 Z2375 126),Z3906⟩,⟨Z788,Z1746,(R u61 Z2709 61),Z3983⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4085,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1009 82),Z2051,Z3325⟩,⟨(R u65 Z447 65),(R u18 Z1290 18),Z2252,Z3756⟩,⟨Z620,(R u94 Z1481 94),(R Z2537 u117 117),Z3926⟩,⟨Z810,Z1795,Z2859,Z4009⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4106,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u94 (R u82 Z1113 82) 94),(R u109 Z2096 109),Z3467⟩,⟨Z522,(R (R Z1364 u31 31) u59 59),Z2271,Z3817⟩,⟨(R u109 Z659 109),(R u126 (R u94 Z1546 94) 126),(R u119 Z2621 119),Z3946⟩,⟨Z827,(R u98 Z1838 98),(R u61 Z2931 61),Z4028⟩⟩,⟨⟨⟨Z288,Z4135,Z288,Z288⟩,Z1197,(R u98 Z2152 98),Z3578⟩,⟨Z548,Z1400,Z2342,Z3863⟩,⟨(R (R Z771 u71 71) u95 95),(R u98 (R u65 Z1689 65) 98),Z2665,Z3965⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),Z2995,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4070,(R u65 Z27 65),(R u65 Z27 65)⟩,Z963,Z2021,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R u1 Z411 1),(R Z4160 u117 117),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1235,Z2223,Z3683⟩,⟨Z599,Z1438,(R (R Z2459 u47 47) u64 64),Z3912⟩,⟨Z792,Z1768,(R Z2778 u62 62),Z3987⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4091,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1021,Z2055,Z3335⟩,⟨Z471,(R u82 Z1316 82),Z2256,Z3762⟩,⟨Z645,(R u94 Z1528 94),(R u34 (R u18 Z2560 18) 34),Z3931⟩,⟨Z814,(R u34 Z1800 34),(R (R Z2884 u55 55) u64 64),Z4013⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4110,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u94 (R u82 Z1120 82) 94),Z2106,Z3500⟩,⟨Z529,Z1375,Z2275,Z3829⟩,⟨Z665,(R (R (R Z1628 u30 30) u31 31) u64 64),(R u119 Z2627 119),Z3950⟩,⟨(R u18 (R u1 Z838 1) 18),Z1850,(R (R Z2959 u123 123) u125 125),Z4032⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4139,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1211,(R u98 Z2160 98),Z3615⟩,⟨Z555,Z1407,(R u109 Z2357 109),Z3875⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u34 Z1720 34),Z2682,Z3969⟩,⟨(R u82 Z912 82),(R u98 Z1938 98),(R u126 Z3004 126),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4074 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z981 18),Z2029,(R u126 (R u94 Z3221 94) 126)⟩,⟨(R u1 Z424 1),Z1268,Z2230,Z3703⟩,⟨Z612,Z1442,Z2474,Z3916⟩,⟨Z796,Z1779,(R Z2802 u117 117),Z3994⟩⟩,⟨⟨⟨Z173,Z4095,Z173,Z173⟩,Z1057,Z2060,Z3434⟩,⟨Z497,(R u94 (R u82 Z1325 82) 94),Z2261,Z3774⟩,⟨Z650,(R u126 (R u94 Z1535 94) 126),(R u98 (R u82 Z2586 82) 98),Z3936⟩,⟨Z818,(R u34 Z1813 34),Z2897,Z4019⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4116,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u119 Z1159 119),(R u34 Z2122 34),Z3540⟩,⟨Z539,(R (R Z1390 u95 95) u123 123),(R u109 Z2320 109),Z3847⟩,⟨(R u94 Z703 94),(R u94 Z1643 94),(R u119 Z2639 119),(R Z3956 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z1880 109),(R (R Z2964 u123 123) u125 125),Z4037⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4145,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1217,(R (R Z2191 u47 47) u59 59),Z3619⟩,⟨Z559,Z1423,(R u126 (R u109 Z2363 109) 126),Z3897⟩,⟨Z780,(R u98 Z1731 98),Z2692,Z3974⟩,⟨Z935,(R u98 Z1948 98),(R (R Z3093 u59 59) u64 64),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4079,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z999 82),Z2042,Z3317⟩,⟨(R u65 Z440 65),Z1280,Z2240,Z3721⟩,⟨Z616,Z1447,(R (R Z2486 u111 111) u128 128),Z3922⟩,⟨Z806,Z1789,(R u127 (R u119 Z2849 119) 127),Z4004⟩⟩,⟨⟨⟨Z184,Z4099,Z184,Z184⟩,(R Z1074 u117 117),(R Z2089 u45 45),Z3460⟩,⟨Z512,(R u94 (R u82 Z1332 82) 94),Z2267,Z3791⟩,⟨(R u109 Z654 109),(R u94 Z1540 94),(R (R Z2615 u55 55) u59 59),Z3942⟩,⟨Z822,(R u98 Z1828 98),(R u61 Z2917 61),Z4023⟩⟩,⟨⟨⟨Z255,Z4120,Z255,Z255⟩,Z1187,(R u34 Z2137 34),Z3561⟩,⟨Z544,Z1394,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3858⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),Z2653,Z3961⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1901 u117 117),Z2981,Z4042⟩⟩,⟨⟨⟨Z353,Z4149,Z353,Z353⟩,Z1225,Z2200,Z3635⟩,⟨Z563,Z1427,(R u126 Z2369 126),Z3902⟩,⟨Z784,(R u98 Z1737 98),Z2696,Z3978⟩,⟨Z941,(R (R Z1979 u47 47) u55 55),Z3112,(R Z4060 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4066,(R u65 Z24 65),(R u65 Z24 65)⟩,Z953,Z2016,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z404 u71 71),Z4156,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1231,(R (R Z2219 u111 111) u123 123),Z3644⟩,⟨Z595,Z1433,Z2435,Z3907⟩,⟨Z789,Z1754,(R u61 Z2717 61),Z3984⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4086,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1010 82),Z2052,Z3327⟩,⟨(R u65 Z449 65),(R u18 Z1297 18),Z2253,Z3758⟩,⟨Z621,Z1490,(R Z2539 u117 117),Z3927⟩,⟨Z811,Z1796,(R (R Z2880 u55 55) u64 64),Z4010⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4107,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1114 82),(R u109 Z2097 109),Z3488⟩,⟨Z524,(R (R Z1366 u31 31) u59 59),Z2272,Z3823⟩,⟨(R u109 Z660 109),(R u94 Z1547 94),Z2623,Z3947⟩,⟨Z829,(R u98 Z1839 98),Z2946,(R Z4029 u117 117)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4136 u117 117),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1200,(R u98 Z2154 98),Z3579⟩,⟨Z550,Z1401,Z2344,Z3864⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 (R u65 Z1692 65) 98),Z2670,Z3966⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),(R u126 Z2997 126),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4071,(R u65 Z28 65),(R u65 Z28 65)⟩,Z965,Z2025,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u1 Z414 1),Z4162,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1260,Z2224,Z3684⟩,⟨Z600,Z1439,(R (R Z2460 u47 47) u64 64),(R Z3913 u117 117)⟩,⟨Z793,Z1769,(R u126 Z2793 126),Z3988⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4092,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1023,Z2056,Z3337⟩,⟨Z472,(R u94 (R u82 Z1319 82) 94),Z2257,Z3763⟩,⟨Z646,(R u94 Z1529 94),(R u34 (R u18 Z2561 18) 34),Z3933⟩,⟨Z815,(R u34 Z1802 34),(R u119 Z2886 119),Z4014⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4111,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1129,(R u109 Z2109 109),Z3505⟩,⟨Z530,Z1381,(R u109 Z2307 109),Z3830⟩,⟨Z678,(R (R (R Z1629 u30 30) u31 31) u64 64),(R u119 Z2632 119),Z3952⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,(R (R Z2960 u123 123) u125 125),Z4034⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4142,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1213,(R u98 Z2161 98),Z3616⟩,⟨Z556,Z1412,(R u126 (R u109 Z2358 109) 126),Z3881⟩,⟨Z777,(R u34 Z1723 34),Z2683,Z3970⟩,⟨(R u82 Z914 82),(R u98 Z1942 98),Z3015,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4075,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z985 18),Z2031,(R u126 (R u94 Z3222 94) 126)⟩,⟨(R u1 Z426 1),Z1273,Z2233,Z3706⟩,⟨Z613,Z1443,(R (R Z2482 u111 111) u128 128),Z3918⟩,⟨Z797,Z1780,(R u127 (R u119 Z2837 119) 127),Z3995⟩⟩,⟨⟨⟨Z174,Z4096,Z174,Z174⟩,Z1063,Z2063,Z3437⟩,⟨Z498,(R u82 Z1328 82),Z2262,Z3784⟩,⟨(R u109 Z651 109),(R u126 (R u94 Z1536 94) 126),(R u98 (R u82 Z2587 82) 98),Z3937⟩,⟨Z819,(R u34 Z1815 34),Z2901,Z4020⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4117,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1176 u71 71) u95 95),(R u34 Z2125 34),Z3543⟩,⟨Z541,(R Z1391 u123 123),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3848⟩,⟨Z715,(R u94 Z1644 94),(R Z2644 u123 123),Z3957⟩,⟨(R u82 (R u65 Z866 65) 82),Z1882,Z2965,Z4038⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4146,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1222,(R (R Z2193 u47 47) u59 59),Z3620⟩,⟨Z560,Z1424,(R u126 (R u109 Z2365 109) 126),Z3899⟩,⟨Z781,(R u98 Z1732 98),Z2693,Z3975⟩,⟨Z937,Z1955,(R (R Z3094 u59 59) u64 64),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4080,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1000 82),Z2044,Z3318⟩,⟨(R u65 Z441 65),Z1282,Z2241,Z3722⟩,⟨Z617,(R u61 Z1466 61),(R Z2487 u128 128),Z3923⟩,⟨Z807,Z1790,(R u127 (R u119 Z2850 119) 127),Z4006⟩⟩,⟨⟨⟨Z185,Z4100,Z185,Z185⟩,(R u18 Z1083 18),(R u109 Z2091 109),Z3463⟩,⟨Z513,(R u82 Z1334 82),Z2268,Z3792⟩,⟨Z656,(R u126 (R u94 Z1541 94) 126),(R (R Z2616 u55 55) u59 59),Z3943⟩,⟨Z823,(R u98 Z1829 98),(R u61 Z2918 61),Z4025⟩⟩,⟨⟨⟨Z275,Z4121,Z275,Z275⟩,Z1190,(R u98 Z2145 98),Z3572⟩,⟨Z545,Z1395,(R (R u109 Z2327 109) u125 125),Z3860⟩,⟨(R u7 Z735 7),(R u34 (R u1 Z1666 1) 34),Z2655,Z3962⟩,⟨(R u82 Z901 82),Z1905,(R Z2990 u62 62),Z4043⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4150,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1226,Z2205,Z3637⟩,⟨Z564,Z1428,Z2370,Z3903⟩,⟨Z785,(R u98 Z1739 98),Z2699,Z3979⟩,⟨Z948,(R u119 Z1987 119),Z3113,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4067,(R u65 Z25 65),(R u65 Z25 65)⟩,Z960,Z2019,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z405,(R Z4158 u117 117),Z405,Z405⟩,Z1232,(R (R Z2221 u111 111) u123 123),Z3670⟩,⟨Z597,Z1436,(R (R Z2456 u47 47) u64 64),Z3909⟩,⟨Z790,Z1763,(R u61 Z2718 61),Z3985⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1011 82),Z2053,Z3328⟩,⟨(R u65 Z450 65),(R u18 Z1303 18),Z2254,Z3760⟩,⟨Z630,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3928⟩,⟨Z812,Z1798,(R (R Z2881 u55 55) u64 64),Z4011⟩⟩,⟨⟨⟨Z194,Z4108,Z194,Z194⟩,(R u82 Z1115 82),(R u109 Z2102 109),Z3495⟩,⟨Z525,(R (R Z1367 u31 31) u59 59),Z2273,Z3826⟩,⟨(R u109 Z663 109),Z1606,Z2624,Z3948⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1840 98),Z2947,Z4030⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4137,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1202,(R u98 Z2157 98),Z3613⟩,⟨Z551,Z1403,(R (R Z2354 u45 45) u62 62),Z3866⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u98 (R u65 Z1694 65) 98),Z2678,Z3967⟩,⟨(R u82 Z909 82),(R u98 Z1936 98),(R u126 Z2998 126),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4072,(R u65 Z29 65),(R u65 Z29 65)⟩,Z966,Z2026,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R u1 Z421 1),Z4163,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1262,Z2228,Z3688⟩,⟨Z601,Z1440,(R Z2461 u64 64),Z3914⟩,⟨Z794,Z1770,(R u126 Z2794 126),Z3992⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4093 u117 117),(R Z139 u71 71),(R Z139 u71 71)⟩,Z1027,Z2057,Z3339⟩,⟨(R Z483 u2 2),(R u82 Z1322 82),Z2258,Z3764⟩,⟨Z647,(R u126 (R u94 Z1530 94) 126),(R u98 (R u82 Z2577 82) 98),Z3934⟩,⟨Z816,(R u34 Z1803 34),(R u119 Z2888 119),Z4017⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4112,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u7 Z1135 7),Z2114,Z3506⟩,⟨Z531,(R Z1388 u95 95),(R u109 Z2309 109),Z3831⟩,⟨(R Z692 u30 30),(R (R (R Z1630 u30 30) u31 31) u64 64),(R u119 Z2633 119),Z3954⟩,⟨(R u82 (R u65 Z859 65) 82),Z1855,(R (R Z2961 u123 123) u125 125),Z4035⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z4143 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,Z1214,(R u98 Z2163 98),Z3617⟩,⟨Z557,Z1413,(R u109 Z2359 109),Z3895⟩,⟨Z778,(R u34 (R Z1729 u2 2) 34),Z2690,Z3972⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),Z3071,Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4076,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z997 82),Z2039,(R u126 (R u94 Z3223 94) 126)⟩,⟨(R u65 Z434 65),Z1274,Z2235,Z3716⟩,⟨Z614,Z1445,(R (R Z2484 u111 111) u128 128),Z3919⟩,⟨Z804,Z1781,(R u127 (R u119 Z2840 119) 127),Z3996⟩⟩,⟨⟨⟨Z175,Z4097,Z175,Z175⟩,(R Z1071 u117 117),Z2064,Z3439⟩,⟨(R Z509 u66 66),(R u82 Z1329 82),Z2265,Z3787⟩,⟨Z652,(R u94 Z1538 94),Z2594,Z3938⟩,⟨Z820,(R u98 Z1826 98),(R Z2911 u128 128),Z4021⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4118,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1182,(R u34 Z2128 34),Z3559⟩,⟨Z542,(R (R Z1392 u95 95) u123 123),(R (R u109 Z2324 109) u111 111),Z3849⟩,⟨(R u94 Z716 94),(R (R Z1657 u95 95) u128 128),Z2647,Z3958⟩,⟨(R u18 Z887 18),(R u109 Z1887 109),Z2968,Z4039⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4147,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1223,(R (R Z2195 u47 47) u59 59),Z3632⟩,⟨Z561,Z1425,(R u126 Z2367 126),Z3900⟩,⟨Z782,(R u98 Z1735 98),Z2694,(R Z3976 u117 117)⟩,⟨Z938,Z1958,(R (R Z3096 u59 59) u64 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4081,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1007 82),Z2045,Z3319⟩,⟨(R u65 Z443 65),Z1285,Z2242,Z3724⟩,⟨Z618,(R u94 Z1478 94),Z2488,Z3924⟩,⟨Z808,Z1792,(R u127 (R u119 Z2852 119) 127),(R Z4007 u117 117)⟩⟩,⟨⟨⟨Z186,Z4103,Z186,Z186⟩,(R u18 Z1089 18),Z2093,Z3464⟩,⟨Z518,Z1341,Z2269,Z3800⟩,⟨(R u109 Z657 109),(R u126 (R u94 Z1542 94) 126),(R (R Z2619 u55 55) u59 59),Z3944⟩,⟨Z824,(R u98 Z1836 98),(R u61 Z2919 61),Z4026⟩⟩,⟨⟨⟨Z276,Z4122,Z276,Z276⟩,Z1191,(R u98 Z2148 98),Z3575⟩,⟨Z546,Z1398,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3861⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2656,Z3963⟩,⟨(R u82 Z902 82),(R u34 Z1910 34),(R u126 Z2992 126),Z4044⟩⟩,⟨⟨⟨(R Z401 u71 71),(R Z4153 u117 117),(R Z401 u71 71),(R Z401 u71 71)⟩,Z1227,Z2211,Z3639⟩,⟨Z565,Z1429,(R u126 Z2371 126),Z3904⟩,⟨Z786,(R u98 Z1742 98),(R u61 Z2705 61),Z3981⟩,⟨Z949,(R (R Z2006 u71 71) u111 111),Z3117,Z4062⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
