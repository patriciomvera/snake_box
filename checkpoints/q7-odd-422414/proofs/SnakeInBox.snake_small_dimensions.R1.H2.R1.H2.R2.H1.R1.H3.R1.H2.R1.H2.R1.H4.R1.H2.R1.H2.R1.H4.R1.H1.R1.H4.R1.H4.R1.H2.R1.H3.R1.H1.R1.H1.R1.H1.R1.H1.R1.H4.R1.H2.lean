import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1864935 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (lf 127005338427527) (lf 50033081278475) (lf 68726792478797)) (node (node (lf 918820095555379338) (lf 15369207836) (lf 918820095555379338) (lf 918820095555379338)) (lf 11745452175) (lf 8855378520966094717072) (lf 66528306159669)) (node (node (lf 10268893331) (lf 12214362166) (lf 10268893331) (lf 10268893331)) (lf 101717107859607) (lf 136904298930377) (lf 3383707)) (node (node (lf 33537051025429) (lf 131956428636256) (lf 33537051025429) (lf 33537051025429)) (lf 450591) (lf 106994141370980030466244642) (lf 3342667))) (node (node (node (lf 1543626759) (lf 3383707) (lf 1543626759) (lf 1543626759)) (lf 11342766217) (lf 7315497035) (lf 139104127393965)) (node (node (lf 113810124955787) (lf 123155906297886) (lf 113810124955787) (lf 113810124955787)) (lf 132503030833297) (lf 16309182611) (lf 9298276040563618513076)) (node (node (lf 48929945329673) (lf 119859250413626) (lf 48929945329673) (lf 48929945329673)) (lf 12416639145) (lf 1810525) (lf 3359007)) (node (node (lf 1302559) (lf 136354877866086) (lf 1302559) (lf 1302559)) (lf 696393) (lf 1612345848116297798) (lf 3391835))) (node (node (node (lf 40133852274697) (lf 131951059927056) (lf 40133852274697) (lf 40133852274697)) (lf 102816082649227) (lf 44535523139655) (lf 1080992568866095278)) (node (node (lf 10035244958226898321416) (lf 13825064995) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 133603213631667) (lf 16443449557) (lf 136905574121656)) (node (node (lf 17044376608787) (lf 15436636262) (lf 17044376608787) (lf 17044376608787)) (lf 103916399648923) (lf 139103053766869) (lf 3309867)) (node (lf 1253521) (lf 12027628456416746422278) (lf 62129454243881) (lf 3359079))) (node (node (node (lf 10403045515) (lf 128653061865496) (lf 10403045515) (lf 10403045515)) (lf 15906218155) (lf 62128917192781) (lf 1666395641519816786)) (node (node (lf 12013756563) (lf 100067235512366) (lf 12013756563) (lf 12013756563)) (lf 12685058227) (lf 66526426865689) (lf 139104597409980)) (node (node (lf 120407060603019) (lf 131955220676686) (lf 120407060603019) (lf 120407060603019)) (lf 12685107357) (lf 9298154428528259072156) (lf 3162431)) (node (lf 1482915) (lf 99135754527527676485877768) (lf 9150666052578913616040) (lf 3375473)))) (node (node (node (node (lf 9518817198302440800262) (lf 3473785) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486285992611741450374) (lf 120410282221707) (lf 62129722466349)) (node (node (lf 17043571204103) (lf 133051376877596) (lf 17043571204103) (lf 17043571204103)) (lf 62125695688745) (lf 1728595) (lf 68727597867061)) (node (node (lf 12282175639) (lf 123157516910646) (lf 12282175639) (lf 12282175639)) (lf 101167352037526) (lf 1558296054712647706) (lf 3211535)) (node (node (lf 10478020865789331144716) (lf 15436914790) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1548465) (lf 8929278099347788546210) (lf 3359055))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (lf 12416524425) (lf 7315496973) (lf 9298226494919463764140)) (node (node (lf 6420178585566483398790) (lf 128653464518686) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8855234388183685070992) (lf 5973385299) (lf 2039929)) (node (node (lf 10330573011789929414664) (lf 126456320278586) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 136901614297257) (lf 51133398229021) (lf 3522847)) (node (node (lf 10671546511) (lf 136355146301546) (lf 10671546511) (lf 10671546511)) (lf 1679555) (lf 15638257891) (lf 3539291))) (node (node (node (lf 900812294652559497) (lf 85772107743256) (lf 900812294652559497) (lf 900812294652559497)) (lf 8633859947400709554314) (lf 1504245711217672206) (lf 1657386792527921232)) (node (node (lf 10035389090457605734408) (lf 15033172003) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 8929043885775664726162) (lf 14564352199) (lf 1121530463204868280)) (node (node (lf 50029725442067) (lf 16241279043) (lf 50029725442067) (lf 50029725442067)) (lf 103366643826858) (lf 139103053766813) (lf 3522863)) (node (lf 319523) (lf 13490512007) (lf 66528037642281) (lf 3506535))) (node (node (node (lf 13624369291) (lf 138548666662936) (lf 13624369291) (lf 13624369291)) (lf 8707709976289488486540) (lf 62128917192721) (lf 134706483716307)) (node (node (lf 15944596496403) (lf 113261375242286) (lf 15944596496403) (lf 15944596496403)) (lf 12416622741) (lf 66526426767385) (lf 3162371)) (node (node (lf 102815008776331) (lf 123159932829786) (lf 102815008776331) (lf 102815008776331)) (lf 139100906021037) (lf 193520556802136) (lf 3350935)) (node (lf 1482925) (lf 13490512009) (lf 1630362445917274154) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (lf 3288670247) (lf 129207314768011) (lf 132507057873101)) (node (node (lf 43433863553039) (lf 10940039198) (lf 43433863553039) (lf 43433863553039)) (lf 11215841098488869093392) (lf 63228026183699) (lf 139104933028083)) (node (node (lf 100615985488007) (lf 128655075131446) (lf 100615985488007) (lf 100615985488007)) (lf 31339772715033) (lf 121510733373595) (lf 3522833)) (node (node (lf 10478164998020038557708) (lf 16108003440) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 614467) (lf 958565) (lf 3490127))) (node (node (node (lf 13355835527) (lf 9664225296) (lf 13355835527) (lf 13355835527)) (lf 1400875) (lf 15906480331) (lf 1974479)) (node (node (lf 7600842271574581174406) (lf 138549069316126) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 63225610002451) (lf 7852499029) (lf 1693419988130267192)) (node (node (lf 10268893321) (lf 136351925076026) (lf 10268893321) (lf 10268893321)) (lf 16711622825) (lf 68725987057741) (lf 3260709)) (node (node (lf 1302685) (lf 138554572243056) (lf 1302685) (lf 1302685)) (lf 1876169) (lf 128108608413863) (lf 3440993))) (node (node (node (lf 2885804043) (lf 100065759117336) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 13893198023) (lf 13577312604388730732592)) (node (node (lf 1204243) (lf 15704342563) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 14497235142) (lf 1711436585663037532)) (node (node (lf 85231410240267290920763402) (lf 16912449603) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1548349) (lf 123709890863261) (lf 3506485)) (node (lf 1368227) (lf 8486430125394151096454) (lf 136904835915977) (lf 3391851))) (node (node (node (lf 15944059559947) (lf 95667980976156) (lf 15944059559947) (lf 15944059559947)) (lf 3288719399) (lf 132505178595529) (lf 134156727894226)) (node (node (lf 954862087519248530) (lf 15369355310) (lf 954862087519248530) (lf 954862087519248530)) (lf 1499191) (lf 14564368537) (lf 3260675)) (node (node (lf 120409073868939) (lf 128657491050586) (lf 120409073868939) (lf 120409073868939)) (lf 12684992669) (lf 15101305049) (lf 3260741)) (node (lf 1368103) (lf 14564270217) (lf 15772442827) (lf 3391859)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (lf 7046897705) (lf 8634058124478159274122) (lf 130307900154029)) (node (node (lf 96216999387271) (lf 10603749406) (lf 96216999387271) (lf 96216999387271)) (lf 11879702673) (lf 16309199059) (lf 139104664576181)) (node (node (lf 6715326495144419672198) (lf 138550679928886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11511025036863824265240) (lf 120960977617050) (lf 3244315)) (node (node (lf 121508719730843) (lf 16913309820) (lf 121508719730843) (lf 121508719730843)) (lf 1663171) (lf 2007269) (lf 3391829))) (node (node (node (lf 7305658333200028598407) (lf 123154966773776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102816082665643) (lf 14027432077) (lf 1925295)) (node (node (lf 26939175837705) (lf 12215148598) (lf 26939175837705) (lf 26939175837705)) (lf 133602945179827) (lf 14832804051) (lf 136905641238713)) (node (node (lf 14564139161) (lf 14631329882) (lf 14564139161) (lf 14564139161)) (lf 4094124059) (lf 68725718491165) (lf 3211559)) (node (lf 1843359) (lf 1026937276964864194) (lf 1044962122311188646) (lf 3539297))) (node (node (node (lf 9597722763) (lf 119856968712216) (lf 9597722763) (lf 9597722763)) (lf 7315365933) (lf 44535523123217) (lf 16175145137)) (node (node (lf 12013707411) (lf 16241680498) (lf 12013707411) (lf 12013707411)) (lf 7852236853) (lf 14094483606) (lf 139104664527069)) (node (node (lf 120407194837147) (lf 13825253454) (lf 120407194837147) (lf 120407194837147)) (lf 68723570745373) (lf 9298167940976811344076) (lf 3522875)) (node (lf 335907) (lf 4899528713) (lf 136904835670185) (lf 3539307))) (node (node (node (lf 9887797121270329483274) (lf 13087506460) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 97318524510375) (lf 132505178579089) (lf 133605831098546)) (node (node (lf 30238247673875) (lf 133052584837166) (lf 30238247673875) (lf 30238247673875)) (lf 3691307031) (lf 16711885001) (lf 3449251)) (node (node (lf 8043618172539944263818) (lf 138553095848026) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 483383) (lf 1859683) (lf 3342663)) (node (lf 100616656707719) (lf 58829174317131) (lf 1941613) (lf 3539315))))) (node (node (node (node (node (lf 155655) (lf 3408249) (lf 155655) (lf 155655)) (lf 127005875298439) (lf 58829174300683) (lf 68726792478765)) (node (node (lf 918828891648401546) (lf 126454307012636) (lf 918828891648401546) (lf 918828891648401546)) (lf 11745419407) (lf 8855446076609906966672) (lf 68727329415253)) (node (node (lf 10671562903) (lf 13087719478) (lf 10671562903) (lf 10671562903)) (lf 100617327796375) (lf 9150593986187708924056) (lf 3408135)) (node (node (lf 51131384569883) (lf 133055940280416) (lf 51131384569883) (lf 51131384569883)) (lf 385055) (lf 133606435250403) (lf 3391821))) (node (node (node (lf 4764852231) (lf 83572547584016) (lf 4764852231) (lf 4764852231)) (lf 15637749927) (lf 5167996941) (lf 9298240007368016167116)) (node (node (lf 96217938911367) (lf 10604027934) (lf 96217938911367) (lf 96217938911367)) (lf 11879653521) (lf 133605361344659) (lf 9150688575524852891828)) (node (node (lf 48932092846101) (lf 123157785346106) (lf 48932092846101) (lf 48932092846101)) (lf 12416639129) (lf 68725987057755) (lf 3408159)) (node (node (lf 1288046537603203086) (lf 138553901154406) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 696397) (lf 1612345848116297766) (lf 3440987))) (node (node (node (lf 900803498022609030) (lf 133050571571216) (lf 900803498022609030) (lf 900803498022609030)) (lf 129205167055019) (lf 1504246261309063238) (lf 1974385)) (node (node (lf 10035389073414974177288) (lf 13825761358) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 133602945163411) (lf 14564368533) (lf 136905573990584)) (node (node (lf 17044376608779) (lf 15704342595) (lf 17044376608779) (lf 17044376608779)) (lf 103916399583387) (lf 121510733455517) (lf 3326251)) (node (lf 1843353) (lf 12027736542807803314182) (lf 66527500755017) (lf 3408231))) (node (node (node (lf 11476787339) (lf 131951596797976) (lf 11476787339) (lf 11476787339)) (lf 12685025453) (lf 62127843418129) (lf 1666395641519816754)) (node (node (lf 14161240211) (lf 102266258800686) (lf 14161240211) (lf 14161240211)) (lf 12148170901) (lf 66526963769417) (lf 139104597278908)) (node (node (lf 120409073885339) (lf 133054732320846) (lf 120409073885339) (lf 120409073885339)) (lf 16980091067) (lf 9298167940976408625308) (lf 3211583)) (node (lf 1417385) (lf 14027399367) (lf 1925227) (lf 3408241)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (lf 8486322021408760414342) (lf 129206375243915) (lf 68726792233005)) (node (node (lf 43431850270727) (lf 136349911810076) (lf 43431850270727) (lf 43431850270727)) (lf 62125695688721) (lf 63228026200147) (lf 68727329169461)) (node (node (lf 100615985488019) (lf 12214640694) (lf 100615985488019) (lf 100615985488019)) (lf 100617260679318) (lf 1558296054712582170) (lf 3375377)) (node (node (lf 10478164980977407000588) (lf 15704342629) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1515697) (lf 827491) (lf 3408207))) (node (node (node (lf 13355786375) (lf 95667175669776) (lf 13355786375) (lf 13355786375)) (lf 15637881001) (lf 100344827939109294114947084) (lf 9298240007367613317292)) (node (node (lf 7600770206283894702214) (lf 131951999451166) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1466419) (lf 7852433491) (lf 66528306077785)) (node (node (lf 10330573028832560988180) (lf 128655343566906) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12416622745) (lf 68725718605853) (lf 3178789)) (node (node (lf 87421510402190) (lf 138554169589866) (lf 87421510402190) (lf 87421510402190)) (lf 1745091) (lf 128108608643271) (lf 3318163))) (node (node (node (lf 1138699) (lf 86871619387416) (lf 1138699) (lf 1138699)) (lf 8633913990596238000266) (lf 114912858300615) (lf 1657386792527921200)) (node (node (lf 9731956877) (lf 15033720928) (lf 9731956877) (lf 9731956877)) (lf 8929061900174174208146) (lf 14564352151) (lf 2072701)) (node (node (lf 32437539397643) (lf 16241942642) (lf 32437539397643) (lf 32437539397643)) (lf 103366643826842) (lf 139103322218709) (lf 3211569)) (node (lf 352291) (lf 15503843527) (lf 62129453998121) (lf 3211625))) (node (node (node (lf 13624500363) (lf 86871887822876) (lf 13624500363) (lf 13624500363)) (lf 1433647) (lf 123709085573325) (lf 134706483716275)) (node (node (lf 29139004497941) (lf 119858445107246) (lf 29139004497941) (lf 29139004497941)) (lf 16443187381) (lf 12691792317210304249880) (lf 3187075)) (node (node (lf 120407194820747) (lf 14630559834) (lf 120407194820747) (lf 120407194820747)) (lf 139100906021021) (lf 193520556802128) (lf 3547567)) (node (lf 1876141) (lf 14564335817) (lf 1630361895557480490) (lf 3506545)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (lf 3825541159) (lf 8043708269824413548682) (lf 132507057873069)) (node (node (lf 43433863667727) (lf 95668115193886) (lf 43433863667727) (lf 43433863667727)) (lf 11879702701) (lf 12470404363979179180050) (lf 136905641320661)) (node (node (lf 10671546503) (lf 131953610063926) (lf 10671546503) (lf 10671546503)) (lf 66524279136281) (lf 120410684874907) (lf 3473689)) (node (node (lf 10537361549) (lf 16242221170) (lf 10537361549) (lf 10537361549)) (lf 680003) (lf 1876195) (lf 3162451))) (node (node (node (lf 11208417415) (lf 13087408144) (lf 11208417415) (lf 11208417415)) (lf 58826892337163) (lf 13758980237) (lf 1974447)) (node (node (lf 1187857) (lf 11677319203) (lf 1187857) (lf 1187857)) (lf 63225878437907) (lf 7852433429) (lf 1693419988130136120)) (node (node (lf 12416393367) (lf 138550948364346) (lf 12416393367) (lf 12416393367)) (lf 16711622809) (lf 53332555702301) (lf 3309861)) (node (node (lf 15100797085) (lf 136355683172466) (lf 15100797085) (lf 15100797085)) (lf 1745101) (lf 15504007367) (lf 3473761))) (node (node (node (lf 5033385995) (lf 102264782405656) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 13893165199) (lf 16175177937)) (node (node (lf 1812127763) (lf 15704809578) (lf 1812127763) (lf 1812127763)) (lf 4094107701) (lf 118761350283414) (lf 1711436585663037500)) (node (node (lf 85232590957989897410068490) (lf 16913031292) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 33539064504349) (lf 139103322218653) (lf 3522869)) (node (lf 1400995) (lf 1646665) (lf 136904835915945) (lf 3441003))) (node (node (node (lf 24740957921293) (lf 100066027552796) (lf 24740957921293) (lf 24740957921293)) (lf 3154468903) (lf 132506252353743) (lf 134156727894194)) (node (node (lf 954862087519273109) (lf 126455514972206) (lf 954862087519273109) (lf 954862087519273109)) (lf 3825655859) (lf 15101272265) (lf 3293443)) (node (node (lf 6862900449933387776138) (lf 131956025983066) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 16980091053) (lf 15101305041) (lf 3293509)) (node (lf 88858040197222780681601030) (lf 15638012041) (lf 15772442795) (lf 3424627)))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (lf 7046766601) (lf 1679437) (lf 139104396091597)) (node (node (lf 96217938927759) (lf 13087522846) (lf 96217938927759) (lf 96217938927759)) (lf 16174686383) (lf 133605361361107) (lf 139104933028053)) (node (node (lf 1253401) (lf 12482797626) (lf 1253401) (lf 1253401)) (lf 12416639157) (lf 120960977551514) (lf 3277083)) (node (node (lf 12684861581) (lf 128658296356966) (lf 12684861581) (lf 12684861581)) (lf 1728707) (lf 1892455) (lf 3424597))) (node (node (node (lf 1122313) (lf 15369109520) (lf 1122313) (lf 1122313)) (lf 96218878664843) (lf 15906611405) (lf 1892559)) (node (node (lf 44531361882121) (lf 12482723875) (lf 44531361882121) (lf 44531361882121)) (lf 102816485367955) (lf 16443416787) (lf 136905641107641)) (node (node (lf 119309428007049) (lf 15033172035) (lf 119309428007049) (lf 119309428007049)) (lf 3959840795) (lf 123709890978005) (lf 3309863)) (node (lf 1286297) (lf 1630279) (lf 1908841) (lf 3162467))) (node (node (node (lf 10403029131) (lf 123155503644696) (lf 10403029131) (lf 10403029131)) (lf 90673421238059478307651596) (lf 62128917192783) (lf 132507057660081)) (node (node (lf 10403111059) (lf 16644333688) (lf 10403111059) (lf 10403111059)) (lf 7852171285) (lf 1777753) (lf 139104664527037)) (node (node (lf 102814874558611) (lf 15369617486) (lf 102814874558611) (lf 102814874558611)) (lf 11658617006051033448476) (lf 8265136760400524181660) (lf 3244349)) (node (lf 10773348927599370633250) (lf 5973352521) (lf 9150666052579048063176) (lf 3178861))) (node (node (node (lf 95117487743115) (lf 113260167282716) (lf 95117487743115) (lf 95117487743115)) (lf 11879702699) (lf 132506252353737) (lf 2007157)) (node (node (lf 17044108140551) (lf 136351119769646) (lf 17044108140551) (lf 17044108140551)) (lf 11437233557518980268054) (lf 14564270233) (lf 3482023)) (node (node (lf 8043618171440365453450) (lf 15369764960) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 483375) (lf 63229100089443) (lf 3375433)) (node (lf 127005875314855) (lf 58829979623499) (lf 68727060930667) (lf 3309941))))) (node (node (node (node (node (lf 286727) (lf 3424633) (lf 286727) (lf 286727)) (lf 6715398561535624495238) (lf 99739700883462732043010058) (lf 68727060930637)) (node (node (lf 1171471) (lf 128653330300956) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 8855446076609906933904) (lf 68727329415221)) (node (node (lf 100615582834823) (lf 113261912113206) (lf 100615582834823) (lf 100615582834823)) (lf 101167352135846) (lf 1794139) (lf 3358987)) (node (node (lf 51131384569877) (lf 136354475212896) (lf 51131384569877) (lf 51131384569877)) (lf 1432176570965278750) (lf 8634112179769926238370) (lf 3457357))) (node (node (node (lf 4765048839) (lf 85771570872336) (lf 4765048839) (lf 4765048839)) (lf 12416589993) (lf 6241787981) (lf 9298240007368016167084)) (node (node (lf 113810124955783) (lf 15369224222) (lf 113810124955783) (lf 113810124955783)) (lf 16174686377) (lf 8929206032956583854226) (lf 9298262528114529304756)) (node (node (lf 48932092846089) (lf 12483076154) (lf 48932092846089) (lf 48932092846089)) (lf 16711622839) (lf 53332555816989) (lf 3440927)) (node (node (lf 10671579287) (lf 131957099724906) (lf 10671579287) (lf 10671579287)) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 3473755))) (node (node (node (lf 900812294115631238) (lf 136349106503696) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167022219) (lf 1504246261309063182) (lf 62129722695729)) (node (node (lf 10035389090457605750796) (lf 14630469667) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 133603213598867) (lf 16443482325) (lf 1121530463204868280)) (node (node (lf 50029859676187) (lf 15705071722) (lf 50029859676187) (lf 50029859676187)) (lf 102816351084699) (lf 139103053766861) (lf 3506477)) (node (lf 1843345) (lf 13893181639) (lf 66527500754985) (lf 3424615))) (node (node (node (lf 13624270987) (lf 133051108442136) (lf 13624270987) (lf 13624270987)) (lf 15906250925) (lf 62128917192777) (lf 1666395641519685682)) (node (node (lf 14161436819) (lf 11677491246) (lf 14161436819) (lf 14161436819)) (lf 16443154611) (lf 53332287234073) (lf 139104060407996)) (node (node (lf 102815008776339) (lf 136353267253326) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021045) (lf 1843297) (lf 3244351)) (node (lf 1482921) (lf 14564270279) (lf 1630362445917470794) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 129207314800843) (lf 110016824868412175078228012)) (node (node (lf 25840603766799) (lf 138548935098396) (lf 25840603766799) (lf 25840603766799)) (lf 62125695672337) (lf 50033483997203) (lf 112434528969722038816768052)) (node (node (lf 10671546515) (lf 15369420854) (lf 10671546515) (lf 10671546515)) (lf 1515577) (lf 1558295504352788506) (lf 3457297)) (node (node (lf 10478164998020038606868) (lf 15705350250) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12617973936) (lf 860261) (lf 3440975))) (node (node (node (lf 10134610055) (lf 100065222246416) (lf 10134610055) (lf 10134610055)) (lf 15637749897) (lf 14027432139) (lf 1974507)) (node (node (lf 7600842263877932630150) (lf 133051511095326) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 63225610018867) (lf 5704933397) (lf 66528306077753)) (node (node (lf 10330573028832560988168) (lf 131953878499386) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 16711622837) (lf 68725987057749) (lf 3195173)) (node (node (lf 10671595673) (lf 133057014022256) (lf 10671595673) (lf 10671595673)) (lf 1679561) (lf 15638257863) (lf 3375457))) (node (node (node (lf 1812045835) (lf 10939990040) (lf 1812045835) (lf 1812045835)) (lf 1417261) (lf 14027448519) (lf 1657386792527724592)) (node (node (lf 14027202705) (lf 1876131) (lf 14027202705) (lf 14027202705)) (lf 1482805) (lf 14564253847) (lf 68727329235005)) (node (node (lf 50029725442059) (lf 16643981379) (lf 50029725442059) (lf 50029725442059)) (lf 103366643761306) (lf 123709890928797) (lf 3162419)) (node (lf 417827) (lf 13893165191) (lf 108807751456828358694338600) (lf 3342697))) (node (node (node (lf 7453250302387237781643) (lf 10469269532) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288719403) (lf 132505178595533) (lf 134706483585203)) (node (node (lf 46731190542357) (lf 123156980039726) (lf 46731190542357) (lf 46731190542357)) (lf 16443220149) (lf 15101272277) (lf 3195139)) (node (node (lf 120409073901723) (lf 15369715802) (lf 120409073901723) (lf 120409073901723)) (lf 12685058205) (lf 193520556769360) (lf 3178821)) (node (lf 1876149) (lf 15638077641) (lf 15906726115) (lf 3539313)))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (lf 3825606697) (lf 8634004080183119200394) (lf 139104127639757)) (node (node (lf 81605370723245044522893318) (lf 100066161770526) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 11879702697) (lf 12470512450370236071954) (lf 136905641320629)) (node (node (lf 12282224791) (lf 133053121708086) (lf 12282224791) (lf 12282224791)) (lf 66524279119897) (lf 120960977617098) (lf 3490073)) (node (node (lf 12684861595) (lf 16644874360) (lf 12684861595) (lf 12684861595)) (lf 811075) (lf 1908965) (lf 3277139))) (node (node (node (lf 13355901063) (lf 113259361976336) (lf 13355901063) (lf 13355901063)) (lf 90067113590792198824411146) (lf 14832771277) (lf 1925351)) (node (node (lf 26939175854093) (lf 11678277678) (lf 26939175854093) (lf 26939175854093)) (lf 92484965266054652776169490) (lf 102762974726248130400632852) (lf 1693419987324829752)) (node (node (lf 14563877015) (lf 13826023502) (lf 14563877015) (lf 14563877015)) (lf 9150418326558640242840) (lf 68725987057693) (lf 3326245)) (node (node (lf 1302681) (lf 138554706460786) (lf 1302681) (lf 1302681)) (lf 1876173) (lf 15504007335) (lf 3490145))) (node (node (node (lf 5033517067) (lf 13087473688) (lf 5033517067) (lf 5033517067)) (lf 7315267629) (lf 936862535504150670) (lf 16175177905)) (node (node (lf 5570256915) (lf 16107462768) (lf 5570256915) (lf 5570256915)) (lf 3825639445) (lf 14497235094) (lf 1711436585662906428)) (node (node (lf 87421711769739) (lf 119860592590926) (lf 87421711769739) (lf 87421711769739)) (lf 68723570860061) (lf 139103053717661) (lf 3522871)) (node (lf 1466531) (lf 5436416071) (lf 136905372803273) (lf 3457387))) (node (node (node (lf 42333143965709) (lf 102265050841116) (lf 42333143965709) (lf 42333143965709)) (lf 3154436111) (lf 132506252353741) (lf 134156727763122)) (node (node (lf 1237015) (lf 128654538260526) (lf 1237015) (lf 1237015)) (lf 3825655847) (lf 16711950553) (lf 3326211)) (node (node (lf 8043492070650799079562) (lf 133055537627226) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 16980091037) (lf 15101272273) (lf 3342661)) (node (lf 100617059377319) (lf 1663051) (lf 129207851638955) (lf 3473779)))) (node (node (node (node (lf 873787397950750854) (lf 3506557) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879653543) (lf 5436448843) (lf 139104396091565)) (node (node (lf 113811198713999) (lf 113260301500446) (lf 113811198713999) (lf 113811198713999)) (lf 11879686289) (lf 16309248211) (lf 139104933028021)) (node (node (lf 48929945346069) (lf 13087752250) (lf 48929945346069) (lf 48929945346069)) (lf 101717107974297) (lf 990912328639266970) (lf 3490077)) (node (node (lf 14832607389) (lf 131956831289446) (lf 14832607389) (lf 14832607389)) (lf 1859779) (lf 57731273482311) (lf 3211609))) (node (node (node (lf 13745036271623) (lf 126453501706256) (lf 13745036271623) (lf 13745036271623)) (lf 102815948431499) (lf 8707854109071898132620) (lf 1892527)) (node (node (lf 44533509398541) (lf 12483584058) (lf 44533509398541) (lf 44533509398541)) (lf 133603213615283) (lf 14295916693) (lf 136904835801273)) (node (node (lf 7969822186296669536392) (lf 15033983072) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584825526706189451290) (lf 123709890977997) (lf 3162411)) (node (lf 1286289) (lf 56630151028807) (lf 66528037642343) (lf 3309923))) (node (node (node (lf 11476770955) (lf 15369175064) (lf 11476770955) (lf 11476770955)) (lf 11879686315) (lf 53331750412305) (lf 1085497268139327664)) (node (node (lf 12013723795) (lf 16912449571) (lf 12013723795) (lf 12013723795)) (lf 93091568025198314593337364) (lf 66526963769429) (lf 139104664395965)) (node (node (lf 120407060603027) (lf 126457662455886) (lf 120407060603027) (lf 120407060603027)) (lf 12685107381) (lf 9298167940976811344028) (lf 3277117)) (node (lf 1384611) (lf 7047159881) (lf 8855486620552901755048) (lf 3244397))) (node (node (node (lf 112711552835723) (lf 119857237147676) (lf 112711552835723) (lf 112711552835723)) (lf 11879702695) (lf 132506252353681) (lf 68727597867123)) (node (node (lf 30238247673863) (lf 138550143057966) (lf 30238247673863) (lf 30238247673863)) (lf 101717107957927) (lf 16711884953) (lf 3514795)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 483359) (lf 106993846205060452603936802) (lf 3457353)) (node (lf 100617059360903) (lf 58829040082955) (lf 62129722712141) (lf 3342709))))) (node (node (node (node (node (lf 548871) (lf 3449251) (lf 548871) (lf 548871)) (lf 8486322024707362447522) (lf 129207314784459) (lf 68727060930605)) (node (node (lf 43431850270731) (lf 131951865233436) (lf 43431850270731) (lf 43431850270731)) (lf 1450033) (lf 8855446076609772716176) (lf 68727597867093)) (node (node (lf 10268893319) (lf 119858981978166) (lf 10268893319) (lf 10268893319)) (lf 101167352135830) (lf 1558296054712647754) (lf 3326221)) (node (node (lf 51131384569869) (lf 138553498501216) (lf 51131384569869) (lf 51131384569869)) (lf 1548473) (lf 8929260084949279064226) (lf 3490125))) (node (node (node (lf 79187223900077411688054791) (lf 86871082516496) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15637815465) (lf 5436448781) (lf 8855504637150434525356)) (node (node (lf 113811198828687) (lf 126454441230366) (lf 113811198828687) (lf 113811198828687)) (lf 132503030800529) (lf 1744981) (lf 9298276040562678857908)) (node (node (lf 10330428896601853558792) (lf 15369453626) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 101717107875993) (lf 51133398294557) (lf 3473695)) (node (node (lf 10671579279) (lf 133056611369066) (lf 10671579279) (lf 10671579279)) (lf 1646787) (lf 1612345298024710182) (lf 3490139))) (node (node (node (lf 900812294652502150) (lf 138548129792016) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633913991695816810658) (lf 1504246261309030414) (lf 62129454063665)) (node (node (lf 10035389090457605750792) (lf 14631067738) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 6863008549520194945170) (lf 9003002018649834406036) (lf 136904768684216)) (node (node (lf 32437539397651) (lf 16107724912) (lf 32437539397651) (lf 32437539397651)) (lf 846779546229620890) (lf 121510733389981) (lf 3522861)) (node (lf 1008893188419813520) (lf 15503794375) (lf 66528037642313) (lf 3457383))) (node (node (node (lf 11476885643) (lf 136349643374616) (lf 11476885643) (lf 11476885643)) (lf 15906349229) (lf 62127843385361) (lf 1666395090623021106)) (node (node (lf 7748434236364146507923) (lf 13087653934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685090997) (lf 66526963769369) (lf 1139544861982818492)) (node (node (lf 120407194820755) (lf 138552290541646) (lf 120407194820755) (lf 120407194820755)) (lf 103916399599773) (lf 1585320401323098192) (lf 3277119)) (node (lf 1876137) (lf 15638012103) (lf 1630362445917470762) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 120410416439435) (lf 139104396091627)) (node (node (lf 43432789811215) (lf 10603487262) (lf 43432789811215) (lf 43432789811215)) (lf 62125695639569) (lf 63227623530515) (lf 112434676543674628493180980)) (node (node (lf 12282159251) (lf 126456051843126) (lf 12282159251) (lf 12282159251)) (lf 31339772813337) (lf 121510733439131) (lf 3490065)) (node (node (lf 10478164998020038606860) (lf 16107044965) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 581699) (lf 893029) (lf 3457359))) (node (node (node (lf 11208351879) (lf 102264245534736) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123400) (lf 14832738507) (lf 1974503)) (node (node (lf 7600842271574581174410) (lf 136350046027806) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 63225878454323) (lf 6241853525) (lf 1693419988130267224)) (node (node (lf 10330573028832560971784) (lf 133053390143546) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12416524441) (lf 53332555767837) (lf 3227941)) (node (node (lf 10671595665) (lf 136355548954736) (lf 10671595665) (lf 10671595665)) (lf 1745097) (lf 15638257831) (lf 3408225))) (node (node (node (lf 1812062219) (lf 95667712540696) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 14027448463) (lf 1657386792259289136)) (node (node (lf 7674638247921714299016) (lf 15436374118) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3825639475) (lf 14161600663) (lf 68726792364093)) (node (node (lf 50031738724379) (lf 16644595832) (lf 50031738724379) (lf 50031738724379)) (lf 102816283967642) (lf 139103322218701) (lf 3391797)) (node (lf 811043) (lf 15503777927) (lf 136905372803303) (lf 3359083))) (node (node (node (lf 1155085) (lf 10940022812) (lf 1155085) (lf 1155085)) (lf 26941189349391) (lf 123709085573321) (lf 133605898215603)) (node (node (lf 954862087250813074) (lf 11677769774) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443154581) (lf 16711885013) (lf 3227907)) (node (node (lf 120409073868947) (lf 126458467762266) (lf 120409073868947) (lf 120409073868947)) (lf 16980091061) (lf 1585320401323098192) (lf 3195205)) (node (lf 1026919682631073954) (lf 15638143177) (lf 15906726059) (lf 3359091)))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (lf 7046832169) (lf 8634058123378647646346) (lf 139104127639725)) (node (node (lf 96216999387275) (lf 102265185058846) (lf 96216999387275) (lf 96216999387275)) (lf 97318524493969) (lf 14698586323) (lf 139104664576213)) (node (node (lf 12282159239) (lf 136351656640566) (lf 12282159239) (lf 12282159239)) (lf 66524279021593) (lf 990912328639266970) (lf 3522841)) (node (node (lf 14832345243) (lf 16912449637) (lf 14832345243) (lf 14832345243)) (lf 1630403) (lf 1941733) (lf 3342675))) (node (node (node (lf 13356032135) (lf 119856431841296) (lf 13356032135) (lf 13356032135)) (lf 90068884532267570048622626) (lf 15906513101) (lf 1925327)) (node (node (lf 26939175854089) (lf 12214255651) (lf 26939175854089) (lf 26939175854089)) (lf 102816619602099) (lf 14564368595) (lf 136905641238745)) (node (node (lf 14563877013) (lf 14630469699) (lf 14563877013) (lf 14563877013)) (lf 1531963) (lf 68725718556701) (lf 3162407)) (node (node (lf 1302673) (lf 138555109113976) (lf 1302673) (lf 1302673)) (lf 1876181) (lf 15503777959) (lf 3514795))) (node (node (node (lf 80396297311661228071944203) (lf 113259898847256) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 4094009357) (lf 1712209) (lf 16175145169)) (node (node (lf 5570453523) (lf 16241279011) (lf 5570453523) (lf 5570453523)) (lf 7852204085) (lf 14497136790) (lf 1711436585126035516)) (node (node (lf 102815008792731) (lf 123159127523406) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810909) (lf 139103053652125) (lf 3211577)) (node (lf 1859747) (lf 7047028807) (lf 136905372803241) (lf 3506539))) (node (node (node (lf 42334217707533) (lf 10469531676) (lf 42334217707533) (lf 42334217707533)) (lf 11142049619144025096206) (lf 123709085556881) (lf 1099011914909499570)) (node (node (lf 17044108140563) (lf 131953073193006) (lf 17044108140563) (lf 17044108140563)) (lf 3691405335) (lf 15101272217) (lf 3350935)) (node (node (lf 8043618172539944263826) (lf 136354072559706) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 9298010295745849426076) (lf 123709823844560) (lf 3211591)) (node (lf 96218610196615) (lf 50033081294923) (lf 1062978719843958954) (lf 3506547)))) (node (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (lf 12416524455) (lf 6241755211) (lf 132507057627309)) (node (node (lf 96217938911371) (lf 119857371365406) (lf 96217938911371) (lf 96217938911371)) (lf 16174686381) (lf 14698569875) (lf 136905641074869)) (node (node (lf 48929945346057) (lf 113262180548666) (lf 48929945346057) (lf 48929945346057)) (lf 136901614297269) (lf 120410617757850) (lf 3522845)) (node (node (lf 8117414155484147122316) (lf 133056342933606) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 630857) (lf 57731273252903) (lf 3359067))) (node (node (node (lf 22541666230281) (lf 128652524994576) (lf 22541666230281) (lf 22541666230281)) (lf 129205167038635) (lf 1695823) (lf 1695919)) (node (node (lf 44533509398537) (lf 1597603) (lf 44533509398537) (lf 44533509398537)) (lf 102816619585683) (lf 14832836821) (lf 136905574121688)) (node (node (lf 1269787) (lf 1876163) (lf 1269787) (lf 1269787)) (lf 103916399648939) (lf 139103322218715) (lf 3244331)) (node (lf 1843357) (lf 56630151012359) (lf 62129454243913) (lf 3342691))) (node (node (node (lf 13624254603) (lf 126454038577176) (lf 13624254603) (lf 13624254603)) (lf 12684992683) (lf 62127843434513) (lf 1990771)) (node (node (lf 14161207443) (lf 16912769148) (lf 14161207443) (lf 14161207443)) (lf 12416622771) (lf 53332287332377) (lf 139104597410012)) (node (node (lf 102814874558603) (lf 128656685744206) (lf 102814874558603) (lf 102814874558603)) (lf 12685107373) (lf 9298167940976811278492) (lf 3309885)) (node (lf 1417379) (lf 7047028745) (lf 9150634525732254580904) (lf 3285391))) (node (node (node (lf 774704907479523466) (lf 123155772080156) (lf 774704907479523466) (lf 774704907479523466)) (lf 11745452199) (lf 8265082710607389065360) (lf 66528306159701)) (node (node (lf 100615582834835) (lf 102266795671606) (lf 100615582834835) (lf 100615582834835)) (lf 101717107957911) (lf 136904298930389) (lf 3547567)) (node (node (lf 15944730714125) (lf 128657893703776) (lf 15944730714125) (lf 15944730714125)) (lf 450607) (lf 106994141352965631956762658) (lf 3162443)) (node (lf 127005875364007) (lf 58829979639883) (lf 62129722712109) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b24dcc49d09a1 0x18324ddc8390516 0x116c22149bd8b1e 0x27061f583b8937f) (w 0x16844e1c3bb09a1 0x271e41087c0938b 0x27264be85bd1309 0x16f442fc4e710bd)) (q (w 0x260427388629397 0x18c05449cd935e 0x1f144038724939f 0x268442f897c8e4b) (w 0x2746403880490bf 0x274e40288070fc9 0xee24eac3eb0a05 0x201c3d844fb89f6))) (q (q (w 0x27662b689d7900a 0x16f435749db8d66 0x277e4e3880093bb 0x27862de89dd0b42) (w 0x76c3b987ab0e65 0x1bec3e349e3874a 0x279610f83068f8f 0x1452206c40d0a29)) (q (w 0x10b44e049e7893a 0x27ae41087e093d3 0x19e24f6c43d0771 0x1bfc39449ef81c2) (w 0x1c3e3db870e8e53 0x11a42b649f18fd6 0x754162801c93e7 0x1d36407874c93eb)))) (q (q (q (w 0x1a9a4fbc1150355 0x172432549f985d6 0xfac26b42898512 0x27ac3e049fb87c6) (w 0x16944ffc64913fb 0x192a500c5fb0b7a 0x17ec2de86b513a6 0x28162db84d69407)) (q (w 0x1b82503c2df058d 0x1b1a504c25f04c2 0xd844994a0b89fa 0x205c3d74a0d86ea) (w 0x29c4824a0f902a 0x27c00e4a1191c2 0x284e46f895311fa 0x22c250ac7011025))) (q (q (w 0x1edc3da4a1786ea 0x1e3e3f4878e9433 0x225a3c8c7b70f21 0x58400e4a1b86f2) (w 0x57c00e415d82ba 0x20843cf4a1d82b6 0x248250fc7ad0f3f 0x57648e88bd02ba)) (q (w 0x231e49c88c70039 0x5740b1815b02be 0x28863cf881282bb 0x288e46f89530039) (w 0x232e465893d0039 0x22f648e88bd0039 0x28962a7854b0771 0x255a278c4f109f5))))) (q (q (q (q (w 0x5da27dc8cb0142 0xee20bbc1790026 0x233400e417988d6 0x59c0b5801c919b) (w 0xe641cd8514944f 0x165c2cc86de9453 0x1c864f587209457 0x22e648188b90039)) (q (w 0xee23a4c6ff0e91 0x205c40a4a2d8a8a 0x28c611181ee945f 0x1bf637e87b50ad5) (w 0x237c47e829303dd 0xa5447e4a339332 0x1db41d24a339466 0x165c2cc86e0946b))) (q (q (w 0x266446f81ee946f 0x27d40b4889291bf 0x28e647088e70702 0x2254481816913e9) (w 0x28e651c838306fe 0x1bde0ed86f70e69 0x1b0a39ac40f0a35 0x9741a44a3b8d22)) (q (w 0x28c251ec35f071a 0x1b0c36385990d2a 0x16643394a3183a2 0x29061b1834a947f) (w 0x290e050809f11d1 0x29160e881d50615 0x5b40b48165118d 0x5a404f81aa948f)))) (q (q (q (w 0xe5c1cd84d89493 0x293614d838c9497 0x19ca527ca0f0add 0x28543c44a518d22) (w 0x2956410878894a7 0x29662238a578f5a 0x1c9a3d0c8170f41 0x13d43634a5b8f1e)) (q (w 0x297e0bb806c94bb 0x2986449837d11c5 0x29841c1837b112d 0x298e2de85a494c3) (w 0x299645a88e70039 0x29165258a450039 0x230e49a88c30039 0x299e456857b1151))) (q (q (w 0x25a2078c2e301e1 0x19c2534c87f028a 0x822535c5930b32 0xadc1a44a6d83a2) (w 0x1b02538c35d14df 0xc1a539c5950b32 0x1f9a07fc0ff057e 0x14ac4b446fb8df6)) (q (w 0x1f3a53ac87f130e 0x29e64008a779042 0x29ee0f181e90669 0x29f61fa84890a3d) (w 0x1f3a53fc8070fe5 0x20843f74a8193d6 0x81e10f82069507 0x1fba542ca830fc1)))))) (q (q (q (q (q (w 0x2a1e36a8a15942a 0x17a2544c9d70add 0x2062540c64d1502 0x1be640286d50df2) (w 0x2a2e089810d0039 0xd2a314c5970c51 0x200a546c2df05ce 0x2a463688a8f945e)) (q (w 0x1cac549c80f0dd1 0x1aca54ac1db0012 0x139c3594a978cfe 0x2a6e33e88ae9533) (w 0x200254ec8170fe1 0x2a863318a9f9506 0x2a8e38087ef0cc5 0x1fc63f888170f85))) (q (q (w 0x2254dca9b1161 0x179a374c6eb0dd2 0x1f8a375c7010f9e 0x59c46547cf945e) (w 0x2a9e1bb838c954b 0x78c0f28aa9854a 0x2ab60b685189557 0x1d62238c4710771)) (q (w 0xd5436a46ff8dfe 0xc4c54c47598a6a 0x2a262738a891533 0x161a557c0f50355) (w 0x1b422c3c1d70b26 0x275c35a4ab18a6a 0xa2c327456f8ade 0x27ac3c44ab388d2)))) (q (q (q (w 0x2ad633d86de93d7 0x1a8a2a0c5411459 0xa6c4554a2d8982 0x19842fc8ab4956f) (w 0x2ae63f487d4956b 0x1b9436f82ed0d45 0x1f4640b87d09577 0x2af62fc867b0dc1)) (q (w 0x189a55fc3210719 0x201c3e9465b8cb6 0x131437247f38fe6 0xe641cd851e9583) (w 0x1db440787929587 0x11a42de856e8f27 0x1db4407877e8adf 0x259a3bfc3a5080a))) (q (q (w 0x11cc2bb4ac58cfa 0x2940538a64958f 0x2b2e1b186e29593 0x8ba566c2870c99) (w 0x1b5a567c3e907ce 0x8c41a74ad18bf6 0xba426180f295a7 0x127428f40e781ce)) (q (w 0xba62fd864c81e7 0x29b23e2c8070f89 0x14f41dc49e593ca 0x13b429d857695ab) (w 0xcc01b84d895af 0x2b6e25f83b895b3 0x2b76017803708a9 0x6aa56fc03709ad))))) (q (q (q (q (w 0x13cc1dc4ae182ce 0xf3426c4ae389da 0x2b9e28083b895cb 0x1992574c2ab0615) (w 0x198254fc6b3153e 0x1a92380c7010fde 0x1fbe35f86c705d6 0xa1256ac53b15a9)) (q (w 0x2a1c3324aeb84be 0x2ad655a85e4950f 0x2bb62dd867b0d7d 0x1772577c5bb0d8d) (w 0x2bc635f86c30456 0xc2a0bcc46f02f1 0x213400e446f93ca 0x1134268484d90aa))) (q (q (w 0x2bce3f2864e90ab 0xe940048a930ed9 0x3a4020803d0edb 0x2a4e095812d01da) (w 0x2bd631e86390b09 0x2bde36e82ed0d4d 0xee20eec1dd0039 0x16643f74af988f6)) (q (w 0xb041854afb8d7e 0x2bfe2dd86c095fb 0xc12580c2c1069d 0x8260f2831b0412) (w 0x278a581c35f0699 0x1b7a582c6890d0e 0x14ac36b4b078982 0x16162c985849613)))) (q (q (q (w 0x15762ae83b30abd 0x7ba2afc7b70fd5 0xc2c173823f043e 0xb041a5834f060e) (w 0x2c3624e84d49617 0x1464587c4c50ce1 0x14fc371449b8936 0x176427c86be9623)) (q (w 0x1afc11586c29627 0x2c5e37188fc962b 0x2c6608781170039 0x2c6e28f842f0a31) (w 0x4b258ec2c10cf1 0x1db258fc03f062e 0x1052590c3f70802 0x2c8e28c851500d2))) (q (q (w 0x2c96172866d0d45 0x2254593c16d0695 0x2ca61bd838311fe 0x2cae2228a570acd) (w 0x17ec2f24b2d88b6 0x2b9e27f8ae6965f 0x142a57cc47515f1 0x1e92598c3ff028a)) (q (w 0xb1a3eac7d50fd2 0x2cce33886790d2a 0x2cd617282ed0691 0x276627389d90d69) (w 0xf2c26c4b378b7a 0x2cee291850a9673 0x142459eca1f0ad1 0x19843db87f6967f))))))) (q (q (q (q (q (q (w 0x157c3da4b418f4e 0x2d0e16086728abf 0x2d162df84650c91 0x110a5a3c49d11d5) (w 0x2d2e2b68b4994ae 0x19225a6c33103dd 0x9145804b4f88b6 0x2d4e273856896a3)) (q (w 0x21c25aac21d14d9 0x148c29288fd06d6 0xc2258bc523162e 0x2c5a193c1f9064e) (w 0x1dd41d24b178a42 0x2d5e22b85768eeb 0x19c25acc0a10355 0x2d762608b5b8bda))) (q (q (w 0x175c3604b5f89a2 0x2d8e4fe85a096c3 0x9144fa4b658c92 0x18dc1e88b5e96cf) (w 0x274c3244b5f91ce 0x23dc2de89dd16d3 0xd8c4714b6b91e6 0x1d525b6c8e106f2)) (q (w 0xd426a47558ed6 0x2d7c5ae8b6f89a2 0x23dc22d8b6a96bb 0x19242af856696bf) (w 0xd541a488e296d7 0xa941c64b7186a2 0x2d7631a8b5c96e7 0x159c2dd84db0d8d)))) (q (q (q (w 0x18dc474845b0c92 0xf442684b758662 0x1f8c5ba4b7796de 0x7bc40a88170f5e) (w 0xb9436886a7102b 0x22d433886790cf6 0x29825bac8fd11e2 0x1b1a5bcc4d9022a)) (q (w 0x17b45ba4b7b8652 0x184447b86190bf2 0xee430a88fd0a46 0x2dd647888e716ba) (w 0x16ec36082df1699 0x22d457884db16d6 0x2bc25a6c8f711e2 0x13d42bb4b7d89ea))) (q (q (w 0x2e060dc8a6096ff 0x23c41728b7f0d4d 0x10dc5ba88ed16b6 0x239c1dc86150876) (w 0x29b25adcb5d11e2 0xc141838b758066 0x2d6c2f686789707 0xe0416088e096b7)) (q (w 0x7945ba4b8594c2 0x23aa5bac305060e 0x10ec2188b5b0a2a 0x23c44738b5d0772) (w 0x2d363368b4c96b7 0x19ec34a88150da1 0x19ca40ac8f1116a 0x116c40a85ed169a))))) (q (q (q (q (w 0x2d6c2fc863711d2 0x287c2b5481591ee 0x20525aec509169b 0x185430c88fd0a46) (w 0x2e1e24c83b8902b 0x2d6c47388f1102a 0x1fa43d9856a902b 0x1f9e22d86490fce)) (q (w 0x23f4291863711d2 0x23ec2de85f90c2a 0x23cc47b88ed102a 0x2d6c47388f1170e) (w 0x20543088b86902b 0x2d1c5ad88e711e2 0x10dc2bb461196b6 0x13d41dc88158876))) (q (q (w 0x5b44494b478932 0x12ec5784b8991c6 0x18425c5c3b915ce 0x23c44738b5b168e) (w 0x1a9c59a8b80968f 0x6e44494b8d91e2 0x2e464708381171f 0x2e025c9c1c51055)) (q (w 0x19cc5cacb910582 0x2e361d98b8d172f 0x184430a85ed0bde 0x239c4788b87168e) (w 0x2c2c470461196b6 0x23c445a8a610702 0xd8c5304b479126 0x2e1e2de85a096b7)))) (q (q (q (w 0xc1a5ccc3210609 0x18d43084b9b81be 0x1a5415c86728c23 0x19243e786d0973b) (w 0x2e862e786be973f 0xd45d1c3250611 0xb045bc83d1006e 0x102c2fb4ba591ce)) (q (w 0x17da5b3c01d16ce 0x26fc0d583f5068a 0x44c26c83bb0062 0x2ccc1c0889316ce) (w 0x20843c48ba511c2 0x184447388b50f5a 0x23dc31b88e90cf2 0x3741e884d89667))) (q (q (w 0x136c2b38b33001a 0x18dc474845b16ee 0x148c33c88f711ce 0x2cce338869111fa) (w 0x6dc5b3ca931055 0x1b042dd85a305ea 0xd840f788710662 0xaf451c834d1606)) (q (w 0x238408c837911c6 0x23c447788b311ca 0x239c00e804b109e 0x2de251cc0f5116a) (w 0x19ac51c8b798582 0x1c5c3e484d90af2 0x1ed43db87b90ed6 0x298251cc5230ace)))))) (q (q (q (q (q (w 0x2dc41a488710362 0x19d433d86d506a2 0x1ed43db881d1472 0x28e620d85230ace) (w 0x19d43708b7916d9 0xf4451c88fd0d22 0x2ccc2f988f30c22 0x13f426d88f10772)) (q (w 0x23a422d88e716ee 0x21c251cc63711ee 0x10040ab81b716ce 0x26fc0d582f905ea) (w 0x13641dd80310b4e 0xde444988e31516 0x22cc47288e10702 0x2c47388ef116a))) (q (q (w 0x2a2e08b8ba285f3 0x1f2438b878905f2 0x1eb43db876b1042 0x148c2b387b50f72) (w 0x2db217ccad908b6 0x23f434886e11516 0x184451c8ad905f2 0x2ccc2bc841b11e6)) (q (w 0x23dc47488f10772 0x2ddc27e884f09b6 0x224a17cc8e70c6e 0x4343c4c8e10702) (w 0x341e884d9021e 0xbe6473863705f2 0x2e2251cc6910dbd 0x2c62599c3790702)))) (q (q (q (w 0x289c26c8a6102e2 0x2b645454a2787a2 0x22d459988e1144e 0x23ac58d863711ce) (w 0x23c447383b905f2 0x289e31b8b7685f3 0x239c17c88ed09ea 0x2a2e35d830685f3)) (q (w 0x1b425b3c2230bb9 0x27e41834b798cf6 0xb0412286751632 0x4242814b8994c2) (w 0xe925d1c4d109b2 0x1eac1de87738ee6 0x76c2bc87330b42 0x1a1c34482150ce2))) (q (q (w 0x277435a864f0cf6 0x1edc40587c90fd6 0x2dac2b386070f6a 0x14523dac45b0b7a) (w 0x148429188eb080e 0x23a45bb84db0f6a 0x22cc47288ed0c6e 0xee420d88f311de)) (q (w 0x23ec47b88f111ce 0x1a9c33a4ba585f2 0x2e245308a710582 0x22d4449838111c2) (w 0x2e2636588e711e2 0x19c433c82e50d4d 0x2e940dc8b88974f 0x9545794b8985f2))))) (q (q (q (q (w 0x1f6c402860d100e 0x19ec40786af16be 0x15e42c086710f76 0x197c47788b311ca) (w 0x116c47985bd0bc6 0x148436f460d91ee 0x19ec41087ad0ace 0x16f42d089e10f82)) (q (w 0x1f0647b845b11e6 0x13645d181030f11 0x140c30687c10776 0x18dc4748b7709b6) (w 0xee420d861111da 0xbe447d88f111ce 0x2e0217ccb8911fa 0x13641e8803715fa))) (q (q (w 0x239c5b68b5b022a 0xbe451286e50c6e 0x23f447888e70c22 0x275c35742f99712) (w 0xbe631682f88c1b 0x15aa3e0c4f516ed 0x23c3edc44514ae 0x1e4e3c983a493c3)) (q (w 0x289a579ca590ad9 0x1e9a5afc8e709de 0x2d7c17c4b6d8f6e 0x2e2625f851496bf) (w 0x289a5d1c1710a3d 0xbe42608a2791ce 0x1ed43028b6a974b 0x116c2de88eb0a46)))) (q (q (q (w 0x18b42f888f70a2a 0x23a447788b311ca 0x23ec27688ed0c6e 0x136c33888f316be) (w 0xbe425f86df11fa 0x224a17cc611174a 0xde447147b5970a 0x2e1622d856696bf)) (q (w 0x23da17cc2f9144d 0x111a513c8f3170e 0xd441c64ba5811e 0x2eae115838c9753) (w 0x13425d6ca250dbd 0x18d417c4baf8796 0x2ece0dc81749763 0x1f245dac1f10b45))) (q (q (w 0x1e9c1c387b7060a 0x4fc0b485090232 0x70c5c08349069e 0xc8418347a78016) (w 0xd7c1ae88e103de 0x224c53083810692 0x2eca5dbc8f1116a 0x2e041a4834f032a)) (q (w 0x2ec433785f30942 0xd3c50e88709767 0x22d43d38b810a56 0x16f426b800b11ce) (w 0x2e040b48b0a8f4f 0x23c445a8bb71722 0x2c2e18388e0943b 0xf443d384cb1439)))))))) (q (q (q (q (q (q (q (w 0x23ac2508bb30016 0x19bc2bc86370912 0x19a45d688fd0be6 0x18b447b86111762) (w 0x127447888e711e6 0xc9447047a79762 0x23ea5d9cb33143b 0x23c433487a716fa)) (q (w 0x2e323d3c62d1762 0x4fc1a74b8d8d96 0x201c3d18b810a1a 0x19ec33689dd100a) (w 0x136c5c688fd175a 0x10b45bf857711f6 0x18442fb83f5085e 0x18b447b88f30912))) (q (q (w 0x12641dc88eb0f4e 0x184647888e71762 0x2d1a3d3c145171d 0x6fc47081751632) (w 0x239c45a88930702 0x20165c082450372 0x184245ac3bb088d 0x12745d884a1100a)) (q (w 0x23c41546119762 0x2c6619286c2900b 0x3c22c3c39d0b0d 0x75c2c240f181b2) (w 0xb2e0ea82ca8b0b 0x832102c1d10409 0x1664351420d83a2 0x1a962cc86a48d47)))) (q (q (q (w 0xb222c4c1d70b11 0xe6c25242c983aa 0x91e0e98246894b 0x922125c1d30495) (w 0xe64209424983a6 0x82e0e8820a8827 0x1a821e8c39707a1 0x75416346a18b32)) (q (w 0x27e62cc89f8858f 0x105a353c5990d4d 0x165c31344178732 0x10561cc84148c4f) (w 0x27a220cc3990831 0x16542ed49e98732 0x17762ca85dc8bb7 0x18aa2f0c5950bc1))) (q (q (w 0x165c311462b8b2e 0x18962cb86248c47 0x281a2efc5950bbd 0x2845644a0783aa) (w 0x81e0e882069593 0x2bd2516c5991459 0x16645924af583ae 0x2bde2628af6964b)) (q (w 0x8da599c37f1665 0x164434742378396 0xf0e1c783c28d1f 0x1732202c3910809) (w 0x164434645cd8b1a 0x7360e682b48d1b 0x124a0e4c1c903e5 0xe4c24a41f38726))))) (q (q (q (q (w 0x8d60e58234856b 0x15fa1e0c38f0781 0x73c2be4493839e 0x15f60e78580892b) (w 0xc9a2bfc5970cb5 0x7841044105820a 0xc9e1c88b208413 0x222c0c6f30011)) (q (w 0x1bb4004465b8dea 0x1bbe37780088ddb 0x9a004c6f10011 0x1c1402b40278e06) (w 0x1bc639581da80af 0x76a379c72d03b5 0x1cc40ed46f58e5e 0x76e39981da8e07))) (q (q (w 0x96a382c74504b5 0x1d3c16e425b8e8e 0x1cb63a882dc8e57 0xe1216ec75305b9) (w 0x1d9c1c2472f8eca 0x1cce3b183848e63 0xe921c2c7610709 0x1dc41d247458ede)) (q (w 0x1d1e3be83e0874b 0x10aa1f0c77b07c1 0x1e1c215474f8f0a 0x10ae3c1842a8ea3) (w 0x12d23a9c7990969 0x205c39544b58f36 0x10ae40b842a8e57 0x12d23a9c8170ea5)))) (q (q (q (w 0x1fa438644b5900e 0x1d1e3f487468e1b 0x15a3a7c7e90e9d 0x1edc38a40579042) (w 0x1c763db871c8e2b 0x1c423a8c7b70ea1 0x1dac38b47118ed6 0x1c7e3b5871e8e2f)) (q (w 0xb7212dc76b04b5 0x203c3dd42dd8ed6 0x1cde40787368ec3 0xe1239ec80f0e79) (w 0x20443764385901e 0x1bce40886f28ddb 0x1bba3a2c8110e89 0x1ffc37a46ef8ffe))) (q (q (w 0x263ef80088deb 0xe92381c7df0e05 0x1eac2c043a58fbe 0x1d8e3d587728b03) (w 0x1d0a383c7690e0d 0x1da432d47438ed2 0x7460e8801c8cb7 0x720f0c1e10039)) (q (w 0x74c00e41d783ae 0x7560ea801c83a7 0x720efc1df0039 0x233c00e47659122) (w 0x1da646c801c8ecf 0x723b5c8d50039 0x236c00e476f90de 0x1dce469801c8ee3)))))) (q (q (q (q (q (w 0x7ba00ec8290039 0x540f7400f801e 0x6600c81ee802b 0x124a0f7c8bf03dd) (w 0xe5424a4493872a 0x15f61ca857c892b 0x1252249c58b0925 0x162c2be44958b16)) (q (w 0x162e49f88cc8afb 0x16223bdc39d0b09 0x164c57a45898b26 0x1e0e25d8b248efb) (w 0x75a3c2c59915ed 0x24fc0f741d7873a 0x15fe21b857e83df 0x1d9a3b2c89b0ec9))) (q (q (w 0x252c3b447679282 0x1dae4a3876a8ed3 0x1dc23b7c8790edd 0x25143b94771929e) (w 0x76419801c8ee7 0x18423c3c37f1651 0x11345bb46118c6a 0x1304262857709a2)) (q (w 0x184447385850ce2 0x239c47883b90932 0x1e6e3d0878a8f33 0x23823d5c3791439) (w 0x281a3dbc379022a 0x37426a47bb85fe 0x239c2c28b968fbf 0x3c0ea47e98c22)))) (q (q (q (w 0x18c447447ff802a 0x203e5ca8678900f 0x203a1edc3db13c5 0x203e30888e70b0a) (w 0x204623a846b0c81 0x278a40bca8f13b9 0x9222e2c5c30b8a 0x37c237482180ce)) (q (w 0x1e9c4384829801a 0xd2c03381748f4f 0x1b541a881b916e2 0x1e9c284879f1026) (w 0x289443888fd1052 0x2e442bb85210aa2 0x23ac47888e71702 0x204433684890cf6))) (q (q (w 0x18443cc87e9101e 0x2c0ba834a8f4f 0x29b41c381bf0372 0x132c183830b043e) (w 0x20465c08b911052 0x20ce1a5825f0491 0x4c071886f869e 0x19b440887a69123)) (q (w 0xc1a3d3c7e9101e 0x18c43e047e98996 0x6540dc8172901f 0x23c45d386e50682) (w 0x10b45bf867901c2 0x2c6c28a84090862 0x14f41d988e70b0a 0x1e643d38611093a))))) (q (q (q (q (w 0x1e9e25c8b0e8f33 0x204633984bb0cf1 0x23a245fc5b309a1 0x13b445f48cd975e) (w 0x1e6447388f10772 0x22fc5ca8810917f 0x126447388f10772 0x22fe47388f10772)) (q (w 0x1b5c467ca210a15 0x234e1aa852b029e 0x23562e485c713c5 0x115c23e88050889) (w 0x20162958b3088fb 0x1e3c22f808f0889 0x2cc40e287a51056 0x154443881b91126))) (q (q (w 0x2cc246cc3ff0a42 0x21c43c5852b0f42 0x224c04781bf088a 0x115c23b882b0372) (w 0x23dc1ff88d90aee 0x23d431d862f11d2 0x11de45f87990c22 0xd2246cc62f11ed)) (q (w 0x21c411888db86c2 0x1e843e888050bd2 0x117c04784450f16 0x1ed453081c51056) (w 0x24fe1ff85fb1126 0x45433a89f9060d 0x141c5c88b950912 0x250629586cb0766)))) (q (q (q (w 0x1b5c1188b9516e1 0x1e7c55c88130bd2 0x14ac27a89410f4a 0x24fc1ff85fb08ee) (w 0x23dc3cc863b11d2 0x11de30888f5117e 0x21c24a0c2030611 0x23a449f84770366)) (q (w 0x23dc3cc88f50c76 0x18c12441b38c22 0x24fe3e786d288ef 0x18ec474494b8c9a) (w 0x6cc317879895eb 0x640078a648367 0x122433a4af7802a 0xd243108820961f))) (q (q (w 0x153e2a786e50696 0x18445c08b9506c6 0x2c9608a84d69643 0x1432594c00d02f5) (w 0x2c8447e4b8d827e 0x153a0d9c8bf0366 0x153e3da8a6116b6 0x2c86161810b060d)) (q (w 0x10b45c7c53d13cd 0x15e43e885e4972b 0x12742228ba70f16 0xecc4788b8f07ea) (w 0x23a4449808f08be 0x17ec0e2882b0c76 0x23d40dc854f11fa 0x1e64308862f11ee))))))) (q (q (q (q (q (q (w 0x153e29e8b9516fe 0x2992308c3630dc9 0x23aa3ccc10f022e 0x6ce45f81b30a9e) (w 0x2c022a7c21d0609 0x1362419c2c11066 0x285436848bf879e 0x19f42bd85fb0cc2)) (q (w 0x2e563e78648971f 0x1e325cbca2f0da9 0xefc2234bad94fe 0x12441934bb78116) (w 0x2eee3cd85069773 0x1b445deca2f0f85 0x23d42bd85fb144e 0x2ddc26883bb0c6e))) (q (q (w 0x19f425c84bf0a42 0x152c47e81b311f2 0x23cc47388f10772 0x18c45bb4a2791ee) (w 0x12fc47d8a270972 0x289e47388f10772 0xffc3688a530885 0x18d447a4bbf8bf6)) (q (w 0x23a41dd8bbf1783 0x23325dfcbaf09a2 0x7145df882b08be 0x23ec29088fd0cfa) (w 0x12fc47b81b311f2 0x152c29d88eb0972 0x289c47388f10772 0x2e5e5cb8722919b)))) (q (q (q (w 0x2336513862f1199 0xee426284bf15e1 0x289e46688e711e2 0x13425dfcb6d0fd5) (w 0x12fc51386bf0b5a 0x23c41dc84c50972 0x28722d6c8cd11ce 0x12e44074a1d8702)) (q (w 0x131425f85ad1742 0x233447388f10772 0xcb41988af68b5b 0x1edc530480f91e2) (w 0x1eac47147b791c6 0x19244f584428f57 0x289e2fc8acc919b 0x2b36088810b14c9))) (q (q (w 0x16b42bb81c50901 0x278a5e1c6371743 0xc341c64bc58b92 0x2e3e2958b8e978f) (w 0x2e3c47e8b5b0dc5 0x12ec08a81bf10e2 0x23cc26884d70912 0x15dc5d0863b089a)) (q (w 0x23c41dc81b311f2 0x2e4447b85ad11ce 0x2e863d0850c971f 0x2f0c47d8b8f11e9) (w 0x2f0e2fc8648971f 0x2e3a37cc6f90d65 0x239c47883b909da 0x224c1dd8b24971f))))) (q (q (q (q (w 0x1fd43c7847d0886 0x1b7c47e867d0cc2 0xffc2bd84890976 0x194c47a88f316ee) (w 0x239c5c8862d0c5e 0x2b1c47481b311f2 0x23d223ec57708ae 0x11f41dc4b258af6)) (q (w 0x13b42d688e711e2 0x239c47883b9171e 0x1144268447d91f6 0x277453c8b2e88a3) (w 0x299253cc67d0af6 0x13545b78b8f81b6 0x145428c80691723 0x239c47883b9092e))) (q (q (w 0x13b423e88eb0b5a 0x11f647388f10772 0x278a276c5ff1529 0x198a5e4c6070c0a) (w 0x59c5324bcb8556 0x17ec3244bcd82d6 0x2f4625d87c0979f 0x120431786570d7e)) (q (w 0x23c41dc84ff0aee 0x13425e9c1c511ce 0x15dc31d844d1716 0x13fc2d68bd3158e) (w 0x11f447388f10772 0x11f633d86c2889b 0x142227fc3250d8d 0x2b1e0a285ad8a56)))) (q (q (q (w 0x1a8a414c0e51051 0x29fc3d14b8b85da 0x2d065a0850697a7 0x2f56164835d0699) (w 0x1b925ebc03109b1 0xad25c5c6df1716 0x12242684bd98742 0x2f762838bdb8776)) (q (w 0xdbc57bc8f115ed 0xad63c982b497bf 0x12243c9c3ff0a0d 0x2f8e01183c297c3) (w 0x2f962aa85570771 0x2c1e5c584bf160d 0x172432782150d61 0x2f9e2fd86d09717))) (q (q (w 0x12924dfcbdd137d 0x2fa626b84d101be 0x2f8e2228be30885 0x2fae35a82d70d1d) (w 0x13045f6c4990ce1 0x2fb634b8bec97df 0x19ca5f5cbeb0d5d 0x35c0f94bf18d32)) (q (w 0x15b20f9c6630cc2 0x45c45f4bf388b6 0x2fd61dd84d6917f 0x15a25fbc6f70f99) (w 0x2fee36a8bf9941e 0x146a5f3c67d17cd 0x4f25fec1710822 0xd8c1a64bff81e2)))))) (q (q (q (q (q (w 0x1a9c4fc8b749803 0x300e0b1834a96eb 0xb22602c3cf09ad 0x2f541a74c0785c2) (w 0x30261a086e497ab 0x914605c15f0699 0x22460728890981b 0x303e1a5825d1041)) (q (w 0x30461af823f0699 0x2fa2609c3f517c5 0x146a60ac3af07c6 0xb041824c1787ea) (w 0x296e52d84449833 0x15aa60dc1b911d9 0x150c1dc4c1d8a6a 0x19ec36045438a8e))) (q (q (w 0x307e31a88f28a8f 0x20aa610c3250719 0x283c36b4c23836e 0x14d41aa856b184b) (w 0x12241fa8ab4984f 0xb2a55ac5190a36 0x30a6185830905be 0xee2615c1110406)) (q (w 0x3012616c4f909de 0x13143f74c2f822e 0x12fc21a89c09863 0x30ce35286c29383) (w 0xcc10f83010409 0x1b02102c4d70b72 0x1cea61ac69d063e 0xda43724c378b02)))) (q (q (q (w 0xd943714c398c2e 0x3841644c3b8d3a 0x1b6c61ec349069a 0x18d42c34c3f8bde) (w 0xebc1f687ee9883 0x1bc439e82349887 0x311e2c385f6988b 0xc2a624c45b0ad5)) (q (w 0x2bb43244c4b857e 0x28bc3d986fb0da2 0xc7c3614aed8f5e 0x313e17686a4989b) (w 0x2e4628484891721 0x1b1a628c5d316f5 0xecc2264c538662 0x794352444d875e))) (q (q (w 0x1bf262bc5dd18ab 0x1db262cc81d08ae 0x122c5dc404d809a 0x316e15f8a649773) (w 0xc1c0fd82b715ed 0x91411f87990612 0x16e4266830898bb 0x287c2854c5f83f6)) (q (w 0x2a2c3394c618ad2 0x318e3cf85069517 0xc1a626c6951899 0x128c33c4c658f32) (w 0x116c2fd8b6a8947 0x29543cf89be96d7 0x1a341d085cc937f 0x10ec21885148743))))) (q (q (q (q (w 0x31a621a83b898cf 0x2f3a635c2c10695 0xdac2ad4c6d88b6 0x28e63488a390dc2) (w 0x2f0a637c61d0dc1 0xd7c1c64bc38df6 0x31ce1608b8298e3 0x31d643881b11125)) (q (w 0x1d2a63bc2270bb9 0x1a6c5784c798de6 0x173c5364c7b875e 0x185c3704c7d8bae) (w 0x131425d840c98ff 0x3206234856a881b 0x23a2641c55f0c99 0xf145f44c858c6e))) (q (q (w 0x19f436a4c87875e 0x275e4eb85689913 0x1dda645c48909b1 0xdcc5ef4c8d8e8a) (w 0x323e1d7855a97bf 0x1b12648c4f91761 0xc1c18282230996 0x1b161608c730cea)) (q (w 0x1bdc3e687fd0741 0x1924326821704a6 0x10bc56d43a185b2 0x128408784d48f9b) (w 0x126434986709927 0xb044f28afc992b 0x11b6236847093cb 0x2bda238c2ff0ced)))) (q (q (q (w 0x2cf42834c97854a 0x326617082c6967b 0x19d25bcca2f16f1 0xb141a74c9b8cf6) (w 0x327e3b187fa993b 0x1924650c55f0ad9 0x329631d88f29947 0x15b2653c4b70949)) (q (w 0x11942e3860d8c1a 0x32ae01e81289953 0x193a656c3b30c4d 0x11a44f98caf8abe) (w 0x32ce4fa834a9963 0x32d624e83c509a1 0x1b0a65bc2ab0609 0x1a743604cb98d3a))) (q (q (w 0xa7c152880f15ee 0x32f634c86e29977 0x289264bc29f192d 0x18c447b44f389e6) (w 0x11ae2358ae6997f 0x1b823fdc5810ff5 0xa1c1c64cc184ca 0xa42662c3511987)) (q (w 0x1d2c2238747016e 0x1a145e486f3077a 0x22cc47288ef0d06 0x1bec324864f04aa) (w 0x6ac02c807e816f 0x2d1c21e81b70362 0x2cfc283813f07ea 0x2ec424484cb185a))))))))) (q (q (q (q (q (q (q (q (w 0x148c36a80b711f2 0x29541f788f111ce 0x1ebc51787ad0f3e 0x19242fc8c6d11ea) (w 0x136c2b687b30df6 0x29825a3c45b0b76 0x2ec2663c1b106c2 0x2dc47c8bb1893a)) (q (w 0x21c429a86d51993 0x83c5a388eb198e 0x23cc2ee835103c6 0x23d41438635071a) (w 0x1bec5178c6d0c9e 0x1eb43d987af14aa 0x136c47b845b0ada 0x2d1e35e83ef0b76))) (q (q (w 0x332e29a8c250ad1 0xe341a88cc710e2 0x177447a82270bf6 0x333647b863b0c6e) (w 0x83c47980b711f1 0x238457b86350d8a 0x31c41ae88f50daa 0x31b41a885350702)) (q (w 0xe34438889314c2 0x6dc52a86fb145e 0x1ecc3d780cd037a 0x2d1c2b684850f5a) (w 0x23dc66688e908b6 0x16ec26d88ed11fa 0x2de35b86bd07de 0x336638835d15ed)))) (q (q (q (w 0x2f02362c7b511f1 0x1ebc51786d70bf6 0x331c43885350ad2 0x89c115838d06a2) (w 0x23f447b85db0bc2 0x176e1f784db11da 0x83c36a8cc90ab9 0x23cc2ee8351033a)) (q (w 0x23d41438635071a 0x28bc22d8b6b0c9e 0x1ebc4748a550df6 0x15a466687ad0f66) (w 0x136c47688fd11ee 0x148435e83ef0b76 0x311a05bc5db016e 0x11142edc63507ea))) (q (q (w 0xaa4449808f04ba 0x2d1e0de81b11056 0x2f2424580ed0ea5 0x1b04352867b059a) (w 0x23bc27e84ef109e 0x136c47e88b311ca 0x132c5854c4791f2 0x146c28a82e51666)) (q (w 0x13bc20386c10d4a 0x23ac47888e7185a 0x23cc2e085bf188e 0x23f42fd88f50c6a) (w 0x1a92585c8fd0a6a 0x33263608c478982 0x2c2c4388b4703ca 0x193c3d68a550f5e))))) (q (q (q (q (w 0x19342fd88f50bf2 0x136c2b687b30df6 0x23f422d838d050e 0x1ed451e4b0b91ee) (w 0x2ccc2094b4794c2 0x1ccc6088069075a 0x1bcc47185f705f2 0xd5c1aa866b0cda)) (q (w 0x21c429a86d516e2 0x9745a381a10362 0x19ec1c688b311de 0xe0418288e08e67) (w 0xbe2599c8930f6a 0x3b425a848909f2 0x14d436a83571792 0x6d40d8884f10e2))) (q (q (w 0x1ccc57b821d1666 0x19ec34a85c10b7e 0x2c2c31a86c111e6 0x17e42fd860711ea) (w 0x1bec517864f0c9a 0x15b43d987af0f62 0x239447788e908b6 0x136c47e88f71166)) (q (w 0x332217cc38d050e 0xe340de82a903d2 0x17ec2a386d0896b 0x1ebc517863711ea) (w 0x12d443885350ad2 0x2c2e26d88fd11ee 0x17ec5a3c63711e9 0x27cc3d986fb0c9a)))) (q (q (q (w 0x2c2c151882b08d2 0xa1c26d88fd11ee 0x320c4f94b0b871a 0xa7457b4b7188d2) (w 0x17ec5b8882b0546 0x1b0434a863711ea 0x136c47e88f71616 0x2382585c38d050e)) (q (w 0x29841c0824518ca 0xaa417281b71126 0x17dc12e86c115ee 0x158c31a842f0b0e) (w 0x315425f838d096a 0xeb45d844b5897e 0x2ccc0d8855d0ac6 0x17043998af7043a))) (q (q (w 0x12d431a869511e6 0x17ec30388f50d82 0x28bc327864d0bf2 0x15b43d987af0df6) (w 0x23a417c845b097e 0x23dc1c682871616 0x2dc26d88ed11fa 0x12d617686c085f3)) (q (w 0x1ebc51785470da9 0x331c43885350ad2 0x1cce26d835111fa 0x21c4585c53517f5) (w 0xbe25d8c351198e 0x2de05b88ed0e66 0xb2459f84891921 0x4fc5d9816511d6)))))) (q (q (q (q (q (w 0x136c11f834d0692 0x1eac407835f065a 0xc9447083811126 0x3f4201858085f3) (w 0x4bc0968b4b01d2 0x10aa399c3df07ae 0x1ccc3ba83f900ea 0x23cc5a287748857)) (q (w 0x239c616863b0836 0x23a447288ef11e2 0x23bc47c86830856 0x1ee438b88b311ca) (w 0x1ebc51786d10c92 0x1bec47a85fb0a6a 0x11a426d89f30f66 0x62c0a688ea8857))) (q (q (w 0x3e405c849d0b02 0x4ac097867101fa 0x1a342cd84b30b0a 0x1ff4215865f0742) (w 0xa3c1ab86f703b6 0x17ec32686d70da2 0x1bec51782f911ea 0x1ecc3d787170e3e)) (q (w 0x11a44f985350f72 0x6dc0d8882b10e2 0x22cc47288ef11ce 0x1aec18686a909b6) (w 0xccc427880f049a 0xc9447083811126 0x23b447e88f7016e 0xbe6657856c816f)))) (q (q (q (w 0x23a4479845b0b7a 0xe8626d86370c6a 0x1a1c215c35913c5 0x1b5c23084650b92) (w 0x28bc326864b0da2 0x15a43d987af0df6 0x21c457b8535059a 0x20ac15181bd053a)) (q (w 0x22cc47288ef16e2 0xe8447a4461850e 0xe3414384610bf6 0x1a0e47d84db11da) (w 0xef43df857d0b41 0x1ad410a8bc90dee 0x18d432288e911e6 0x239447783a10c6e))) (q (q (w 0x23d430384db1166 0x274436b83a18bf6 0x1ebc3d889c7145e 0x1a1c29a85690f5a) (w 0x2ec4438867d0d12 0x23b43418351198e 0x1b52341c8fb09b6 0x2f243ae852d06b6)) (q (w 0x1acc5c583150e06 0x1ec437d8a2f13a2 0x27cc1be87b30f5e 0x20ac427889308d2) (w 0x5f40de81bb0362 0x181c45988e511de 0x732296c67d1952 0x1984331848f05e6))))) (q (q (q (q (w 0x1bc43df874d092a 0x17240e6cbc90dee 0x2774359835706aa 0x28bc4e886d50d5e) (w 0x1eb43d787b11506 0x14b443885350ad2 0x2394477867d1952 0x123e30385fb1166)) (q (w 0x168a296c21d0551 0x1cce33981f10af2 0x23da3a6c7b51666 0x116c57a46838d06) (w 0x17ec3d986fb0c9a 0x179a5c5ca0311e6 0xd2447a84930462 0x1bc43da86350ec2))) (q (q (w 0x1a1c12688f90742 0x2bdc2e4867d0d12 0xc6c19086b50d66 0x23cc4e38a7713a2) (w 0x2cdc3d687b111c2 0x298423489f30702 0x6f40d8882b1126 0xc3426d88b311de)) (q (w 0xe8609c884f070e 0xff62f383fd0469 0x1cf43ba8493165e 0xd5437886f70ec2) (w 0x18d436b88f506b2 0x1a2434388f31792 0x16f42e485c70cfa 0x28bc4e886b50d66)))) (q (q (q (w 0x1eb43d787b114ee 0xe8443885350ad2 0x136c45988e511de 0x191435a43a1861a) (w 0x14c436b4bfb8dae 0x2f243ae877506b6 0x1a1c12687030dee 0x2bdc2e485c70d12)) (q (w 0xc6c19086b50d66 0x1ec44708a2f13a2 0x27cc1be83810f5e 0x6f40d8882b1126) (w 0x22cc47288ef02fa 0xe843414703861a 0x23f447b80b711f6 0x1a1c5e440b791da))) (q (q (w 0x10cc04143a18d12 0x17242e381cc8107 0x27741ac835706aa 0x2f9c36886b30d5e) (w 0x1eb4541867d0daa 0x1ec44e887af145e 0x19f424786d0839b 0x172418b86b48d07)) (q (w 0x18d41fe88f48ebb 0xff614880750e9e 0x119623285c70c9d 0x116c62acc8511e9) (w 0x3196325864f0bf6 0x1ecc37d86c70b76 0x2e3a641c2870ad2 0xd2c1838033048a))))))) (q (q (q (q (q (q (w 0x1ed459988f50692 0x1a0c23088f90bf6 0xe044708c8311f6 0x1ebc517889314c2) (w 0x193a5c7c38d0ad2 0x6dc415846915de 0x15a43d986fb171e 0x307a577c38d050e)) (q (w 0x23d457788fb0b7a 0x11a45b8864f0bf6 0xa1c5c781b71056 0x1ecc37d88f7071a) (w 0x23f447680b70ad2 0x7ec3a688f295df 0x83c1d08b330b8e 0x29841c080cd11c2))) (q (q (w 0x22cc47288ef1126 0xef4479474d8cf6 0x2e3e31b863511d2 0x1d1a60fc14f0a11) (w 0xe842e38041171e 0x213c415875d08d2 0x23e43a681b5036e 0x23d436188fb0d06)) (q (w 0x2ec436b867b0bf6 0x274457783510712 0x1ebc3d889c7145e 0x23bc2b487ad0f66) (w 0x2dc47b88b311ca 0x3192341c8fd11da 0x29b23a3c7b30df6 0xc1c18281170c76)))) (q (q (q (w 0x20ac14e8af7056e 0x15ac22d846911d2 0x1b1c2dd82270e8e 0x224c530838111c2) (w 0x16ec3274747850e 0x15ac3d986c70df6 0x1d1c0db882b08d2 0xd5c36a4747850e)) (q (w 0x19342e486ab1792 0x1ebc37d8a2f0c9e 0x20ac234856b0f66 0x213c0dd81c110e2) (w 0x23ec26e84e309ce 0x23bc1c682870e8e 0x1b523a3c8b311ca 0x2c94331447d88fa))) (q (q (w 0xc1447c82ab0c6e 0x19ec47982231666 0x238458a8c510d8e 0x224c5308381019a) (w 0x11a4474882b036e 0x2a0c50c856b08b6 0xd4423e8813103a 0x1b5a23ec7470712)) (q (w 0x1ebc51786d50742 0x11a4066856b041e 0x7040da882b14c2 0x23ec27184e7109e) (w 0x1d1c1a8838908fa 0x22cc47288ef0d06 0x23f447680b711ee 0x139c2478460819b))))) (q (q (q (q (w 0xaa411386c711f6 0xd343da825d11f2 0x29841c681630696 0x6ec0d88cc7109e) (w 0x14d44758871037a 0x23f447b80cd0a46 0x23d2066c0b711da 0x16f447986351716)) (q (w 0x11863d889d10d6a 0x118451789d117f5 0x23aa23ec7af0f62 0x4fc5d981691722) (w 0x1e7c2fd88f51822 0x11a42b587ad15da 0xe0444981b71056 0x1eac192880f11c2))) (q (q (w 0x1cf424983fc891f 0x23cc3df87750e96 0x1a1c37b86f30de2 0x19142de85c70c8e) (w 0xd5c35a86b3042e 0x27441298355039a 0x1ec4230887114ee 0x11f438187ad0f66)) (q (w 0x22cc47288ef0ad2 0xff618688fd11ee 0x11860da83230f11 0x23dc24783fd11f5) (w 0x23f447680b7019a 0x224c50e88fa87fb 0x14d443881b10e06 0x23b406688f707fa)))) (q (q (q (w 0xe0463a43fd91fa 0xc9424788e10a6a 0x213c1fe84e711f6 0x23f447b80cd08c2) (w 0x74205bc0b711da 0x2142066c03301be 0x90c1a743fd8206 0x295445a84d688fb)) (q (w 0x21cc0ac8906891f 0x245c27383fc8927 0x14d4291849287fb 0x191e302864c8927) (w 0x15362a8854d0771 0x243400c80151171 0x1a0e22e882c8aa3 0x2cfa381c1630699))) (q (q (w 0x3c2a8473d8a4a 0x1d1e2b689088aa3 0x22e23a6c2bd0691 0x11123dfc16902ca) (w 0x1f5428548b594ae 0x327c5f547d58bd6 0x15464868550943b 0x169252bc2c50695)) (q (w 0x21ca4efc6b513be 0x2bbe0d8856b0a6a 0x240c45c89f50945 0xaf434a86728947) (w 0x1e1c3c1851e964b 0xffc370890702da 0x2464222836307ea 0x244448285fb0122)))))) (q (q (q (q (q (w 0x16f448786350c76 0x295437d85f90c9e 0xa2c3d687b316e2 0x23fc48b89f308d2) (w 0x20b40dc890906f6 0x2cce1c18895036e 0xaac48c83630f0d 0x15ec33086670cfa)) (q (w 0x147c0798489122a 0xfd41ff890702da 0x1eb452a8a83088a 0x243c22e80910ada) (w 0x18b431789051222 0x20b459989130c62 0x245c0dc81b71212 0xdec47f8383112a))) (q (q (w 0xd7c1ae85508f0f 0xd3407083489667 0x284404d86829717 0x117c416468391c2) (w 0x18ec4534b8f9226 0x4ec11480489723 0x2b9401684548093 0x2a7455a413b879a)) (q (w 0x293c56842298fa2 0x30c435f4a4f88d2 0x1fbc62b8af0953b 0x2ece54286489763) (w 0x19325f5c7f10cc1 0x33426b4bfb8bf2 0x1fc43314c3189a2 0x315e198800e8fe3)))) (q (q (q (w 0x2b82632c42d08fd 0x329c26b4ae1821a 0x320e1e68ae518eb 0x31a2642c0dd03a9) (w 0x31a628f851b0972 0x19e433882e5058d 0x27be25089ee9923 0x135464fc3e507a1)) (q (w 0x27443584ca989b2 0x333e24e8678999b 0x127433882e50cf1 0x3344163867899a3) (w 0xe2c1424cd3893a 0x335e14681da99ab 0x15ba66cc24117a9 0x4344634cdb89ce))) (q (q (w 0x12dc26b4cdd8226 0x2a9266fc3cd15ca 0xf1c1dc4aa582d6 0x338e165830699c3) (w 0x30a453681e5043e 0x339e2648af099cb 0x1b8c370843b0ab5 0x33ae339834119d3)) (q (w 0x16ec33d893f0c95 0x265249fc6c70d86 0xc4c66d4ced94e6 0xe3c64683c099b7) (w 0x310e6218bb08783 0x31c2677c2e50dc1 0xf9c26b4cf1853e 0x17c45c44cf387de))))) (q (q (q (q (w 0x33de1c386c299eb 0x199a67cc6dd189d 0x327a53ec5eb14fa 0x327e26c84d50062) (w 0x33ee672802f1851 0xd2c2f787830dc1 0x1a044f14cfd869a 0x340628184d499ff)) (q (w 0x1362681c6a50d81 0x11bc0728d0588a6 0x3426290851a9a0f 0xc2418281111909) (w 0x2a3e54786d29a17 0x2a9e0f1821d154d 0xc140888a6d03ca 0x7c45744d0d860e))) (q (q (w 0x343e2fd86d295d3 0x2a5603880731529 0x34460a480e90319 0x2d0a689c57b0cc5) (w 0xcfc1634d158d22 0x1b8421782e10bee 0x30b268bc6150dbe 0x19c40728d170736)) (q (w 0x1b8268bc6910ce6 0x165c1638d1986c6 0x19c40728d1703da 0x1b8268bc6910ce6) (w 0x16543ff861706d2 0x2c5435f8a0705be 0xe6c0728d170d86 0x345e34886730ce2)))) (q (q (q (w 0x24e0488093104d 0x24c44e808d1069 0x24e22d8834811b 0xe3268dc45f0c9d) (w 0x116c6514d1d867e 0xe0c1bf88949947 0x116c45a856c9a3f 0x34861a0838c916b)) (q (w 0x348e203853d0a35 0x19c2692c23f0bed 0xdfc47b4d27893a 0x34ae1bf88e89a53) (w 0x1582696c5350ad1 0x1112697c577032e 0x2d342854d3188b6 0x6843624d338a4a))) (q (q (w 0x16043a046c58706 0x3c3b44741846a 0xd2a3b4c993002a 0x2c741608489171a) (w 0x17e42908610971b 0x4fc2f4850b1a6b 0xd8c1a4834b0462 0xa54149800e9a6f)) (q (w 0xa5414987fe9a73 0x34f612f824a9a77 0xc8c1c081c31211 0x5400788bc9a7f) (w 0x5b41a74d41924e 0x22e41bc88bc9a87 0x24841bc89069a8b 0x286e50d88949a8f)))))))) (q (q (q (q (q (q (q (w 0x82a5afc37f16bd 0x352e1428d498c7a 0x3536285879b0889 0x24ac49683ff08be) (w 0x22926a7c6390c66 0x90400a8d4b013e 0x354e0da88a49aa3 0x6d43b24d55801e)) (q (w 0x15441c08d551aa2 0x35446a980189aa3 0x1fda6a8c5510702 0x33ac4584d539432) (w 0x31b43c1849d0932 0x15ac3d986fb09aa 0x22bc2de88a108b6 0x1e0c3108b229aab))) (q (q (w 0x227c45886e30dca 0x355429085250a6a 0x227445388ab0592 0x1df45c583491152) (w 0x18e431f863d0c66 0x226c450886b069a 0x18fc5914d558472 0x30e43c186211aaf)) (q (w 0x241c48c86e30dca 0x240c29085250a6a 0x1eb26acc2390692 0x356422d856b091e) (w 0x18cc4828913011e 0x1352247c3810c7e 0x123c4164d5981c6 0x35541c08d3f10e6)))) (q (q (q (w 0x4cc0e081bb0272 0xc8c6a8835f036a 0x70c19783330656 0x6d468f84608273) (w 0x23fa09cc1390646 0x3502195c38106fa 0x6d450d432f8032 0xc8c09c84618656)) (q (w 0x123e68f87888273 0xd3209cc38b0271 0xcac50d478982d2 0x143c25c84a48657) (w 0x3c00a87649a7f 0x27ac2224d51914a 0x117c1ff82e91aab 0x229400c8d509ab7))) (q (q (w 0x1b8426286a29aa3 0xffc4678ad09abb 0x357e55086b0919f 0xb044568a671536) (w 0x1ac26b0c8af0556 0x19cc4564a8f951e 0xd44547867b1536 0x22c42fd8d610692)) (q (w 0x358e45785bd1152 0x35962fd85bd151d 0x359e339881113f1 0x34ca6b4c523119d) (w 0x142a6b5c3ff08ba 0x35aa5e9c66317a6 0x275c3594d6d829e 0xbc0538a6c93af))))) (q (q (q (q (w 0x35c61ab89e29adf 0x35ce22e83ff0fb5 0x35d63178cf30bc1 0x30e26bbc2e70691) (w 0x30e61b486171aba 0x10526aec3691879 0x35e628f8b1b014e 0x189a560cac10d45)) (q (w 0x1b84124843b0c66 0x9226bdca090dc6 0x1b9413086270c66 0x35f66bd83b3098a) (w 0x23aa6bfc5251ae5 0x360629085250a36 0x30c26bbc2df1aed 0x87c1424d83806e))) (q (q (w 0x2b043504d85844a 0x117423489609583 0x148c292888c9b0f 0x21d46b589209b13) (w 0x362e495891f105e 0x363609f816902d6 0x4fc0b281671b15 0x22f46b58a469b17)) (q (w 0x743b988c30ede 0x362e09f8d8d1b16 0x248c0b481651195 0x363e31086e09b1b) (w 0x14326c8c8bf193d 0x18fc1e84d938f3e 0x38418581ff1b2b 0x38c26c84d507ca)))) (q (q (q (w 0x15b26cbc115148a 0x3632049c9f30126 0x2dc26ccc8ed06f6 0x16dc2374d9b8516) (w 0x3841858d971b3b 0x45452280e309b2 0x327c0ff80ac9b2f 0x35be59c8d6e9b3f)) (q (w 0x234a6d0c77d0ce5 0x365453648d387fe 0x36564fd84d7140a 0x27ec6ca84b70a05) (w 0x368e2de8ca29b2b 0x222c441888710f6 0x25cc6d1896e9b4b 0x369439e897712aa))) (q (q (w 0xffc6c988009b47 0x26144b4897f0d66 0x368433d8da312ae 0x4fc0ff86330c72) (w 0x23ac39e88709b27 0x366431a8d8b06f6 0x9a42fc8d9308de 0x129428183b1002a)) (q (w 0x136c26484b708aa 0x4c09f8a4b061a 0xbf40b5805b02aa 0x1a410f8d950912) (w 0x4e408a806100ce 0x369e273873c9b2b 0x214c43a89211262 0x367426b4da986f6)))))) (q (q (q (q (q (w 0x116c4b24dab822a 0x1eb42d2856b0b7a 0x14243d2879f0f8e 0x222c27388489b5b) (w 0x36b62928dac9b5f 0x36c64bb84e710b1 0x23326d6cdaf1b5a 0x25fc4e4845f07fe)) (q (w 0x36b44ab89691072 0x17e46c9885f139a 0xec4252801504d2 0x18e431983d1075e) (w 0xeec6d581ff0c7e 0xc342448d9509ae 0x4c09f8a4b0272 0x5ac02d815500ce))) (q (q (w 0xc9417e821f03e2 0x6dc1c581b90636 0x364e08a8d97070e 0x7fc6cac63f1951) (w 0x13646ce8dab822a 0x364e08a82fd1b26 0x20ac6cecd6b11e9 0xdec475887111d2)) (q (w 0x366409f86351b16 0x21c46d3884e9b67 0x36a46d3c8fb11d6 0x36646d98ca90912) (w 0x5ac0aa813f0272 0x4546cb81b7064a 0x1a1c34485c49b53 0x1acc35a893307f6)))) (q (q (q (w 0x1e7c4e8861d0a16 0x15bc3d687b1125a 0x149412682690ad2 0x24c46a0892b09ce) (w 0x21d44908929105e 0x246c49288bb10a6 0x32fa6d9c139061a 0x23cc29284e70ade)) (q (w 0x23ac438884f1056 0x18dc6d9837b11f6 0x6e46cc8da90c76 0xc841c581b7070e) (w 0x4fc09c830d064a 0x5ac02d815500ce 0xc2c16f8d970026 0x364c66a81151b26))) (q (q (w 0x5566cb806100ce 0xc2a2b7c45f166d 0x32fe64f80e50506 0x2bca6c9ccf30bbd) (w 0x6e44914af388ba 0x36660a7873c9b2f 0x2914053863d197d 0x4540aa89f7013e)) (q (w 0x23b42738d98997f 0x23ec4758871109e 0x139c5794d9986f6 0x20bc49889231b53) (w 0x36646d9c853123e 0xb2c0ea849d0142 0x36d6244808501ca 0x20ac4768da91485))))) (q (q (q (q (w 0x36cc1bd88fb109e 0x36d423783cb015a 0x292c26a84d70776 0x36621e5c085022a) (w 0x2b2459c849f0912 0x2a5c67f4a4386f6 0x23d447c875d07f2 0x185c1eb849d11ee)) (q (w 0x1ad43598d990c3a 0x274424488fd088a 0x1ec426c8c2714aa 0x15b41dd85f90f5a) (w 0x18c22e8af304d2 0xc3405688e900b2 0x22cc47288ef010a 0x4e4427887111f6))) (q (q (w 0x9341bd88ed1056 0x33fe2348b36952f 0x290c6834db591ee 0xdec57b8a971592) (w 0xc6c19281150272 0x35fc4904a438642 0x9a4309849d1256 0x164031801519f6)) (q (w 0x2b448f8c9f0026 0x24a467f892d0c62 0x20bc4938085022a 0xeec6d94a979262) (w 0x24ca67dc4d91672 0x1d7433d83a10dc2 0x1ec42fc89d10d66 0x18bc49689f31b36)))) (q (q (q (w 0x33ec25b850307a6 0x21d44988923152e 0x22ec42988e3105e 0x136c521891b124a) (w 0xe2c0db83870796 0xc9418d83210372 0x27dc0428cbf0362 0x45409c830d02aa)) (q (w 0x16e41158d7482ab 0x22fc1e7830b0cde 0x3408a8c2b0406 0x19f438087ac8797) (w 0x11742bd89330ada 0x247c495892f0c3a 0x18c4316849d0cba 0x122425b817b13aa))) (q (q (w 0xbc56c8c310356 0x340058a4b006e 0x214c498892309ce 0x290e0488d728cdf) (w 0x18b448f85251256 0x2a5e24e86311242 0xeec65fc09115e5 0x2a5c57284d9123e)) (q (w 0x19bc614863311c6 0x20bc2738cff125a 0x6dc43a8d411246 0x6c418d81b90716) (w 0x3408a830d1b26 0x24a4498813910a6 0x140a337c1550796 0x135426c84c10792))))))) (q (q (q (q (q (q (w 0x5ec3be849d0ce2 0x2c52580a30356 0x12746cc4a97801a 0xfd45c44cfb8912) (w 0x11745a5850302f6 0x23a41dd83c90356 0x135457284d91b22 0x213c41584e719f6)) (q (w 0xdec54b88ed11f6 0x19bc0d881b9036e 0xc84614800b0272 0x2a5e0aa800d022a) (w 0x20ac4798db511d9 0x309a5c4c8fb109e 0x17e447488fd08ba 0x28b432e86310dc6))) (q (q (w 0x20ac4768b890a1e 0xdec6cc8cfb10e2 0xe2c0db838713aa 0x122425b866f0362) (w 0x2b6461881ab0372 0x2a5c0fe8037005e 0xc341e58d930636 0x2c08a8a4b0272)) (q (w 0x1220aac1550642 0xf2e26b803909f2 0x27b2337c66d19cd 0x1aec33849ed890a) (w 0xc940aa4a9789aa 0x6ac0d8817a82ab 0x3352673c00b0146 0x351404f81ab00ce)))) (q (q (q (w 0x19d266ac15519ce 0x335424e84d50d76 0x293a66ac155140e 0x21cc41683550926) (w 0x244c48889191212 0x1bac3d6449386f2 0x24bc4f9857b0bf6 0x248c496892b1266)) (q (w 0x35ec2498929105e 0x6dc1c382850462 0x2c0d581590716 0x18f40aa8ca9193e) (w 0x56631f86390c66 0x1bae051809f1a89 0x136c35d84c902b1 0x34fc37286a482b3))) (q (q (w 0x56426a8af1092e 0x18e4125826103d6 0x6e4196863d0c66 0xf241c58285070e) (w 0x1bac0d5816b1a8a 0x74c0bd83cb02aa 0x6dc14281b100ce 0x1bac66a81ab0716)) (q (w 0xde42a8415982aa 0x44c0ac4cd59a82 0xa1411d8d450022 0xcc43758cd50526) (w 0x36520acc155065a 0x341e0718ce78c7a 0x3506086800d0356 0x24144848d731059))))) (q (q (q (q (w 0x35cc4174d459222 0xde448f89231256 0x149443a4d759a8a 0x14944394d919246) (w 0x35d46c883791212 0x15441bc89269aeb 0x6e46ba4d998032 0x327c24f8d470362)) (q (w 0x29c04d863d0c72 0x5640868d41010a 0xeec57940a782aa 0x56626a84d909b6) (w 0x351c0a7852516b9 0x1a0c0ac8489093e 0x6c40dc88731212 0xde45088085021a))) (q (q (w 0x352c04d882d0d07 0x28461bc826b001a 0x1aec6168d8f0925 0x6c40db838709b6) (w 0x18e40dc81ab09ae 0x352c01980370c66 0x24340538a110dd6 0xde42a882931206)) (q (w 0x9fc0aa832d0662 0x346a44493814e 0x154158874095e7 0x2a0c2f38b2f0cce) (w 0x24cc3d685fb14ee 0x24bc37189f30af6 0x127428784db0d76 0x18cc496817b09ae)))) (q (q (q (w 0x22ec48d826b0356 0x934417838711fe 0x24a401b801f0016 0x352c56c84890402) (w 0x335413f86391256 0x6dc0dc892315e6 0x29c0d88331065a 0xcc24981550716)) (q (w 0x29c198827f1a96 0x29c14181550716 0x1eac1bd88fe814f 0x29e0aa80a716be) (w 0xa12100ca550889 0x33fc48942b195b2 0x242431e8633121e 0x23840db882d0372))) (q (q (w 0x2144053891706f6 0xc340aa83790272 0x2bce07e8a928927 0x171c174876319ad) (w 0xffc221475d8eba 0x11126a0c45f19af 0x33fc4914d4987fe 0x18cc494892d0372)) (q (w 0x4e4429830d0c7a 0x23fc5af80a71262 0x352a053c1550926 0x6dc4174d759b0a) (w 0x72053c493014e 0x26e051809b013e 0x352a249c1b70039 0x9046c7cd850716)))))) (w 0x29c08981150926 0x4938136 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(19,125730867955240634914242567),(36,977391082718494857),(38,16617053857906804222867419894030376966),(43,124824321182498850242396171),(65,914325292021031050),(70,927828394320977935),(73,12987435648587183956056),(77,788217355763310608),(83,12483764383),(91,1135039062526509102),(102,950366185211486346),(115,4401802874728299242425065558687891),(120,116560246309013),(121,133605361270938),(127,842274297670213779),(130,100616656593031),(156,1515673),(157,945870284850282631),(170,102266998022303),(172,7748308104233732939790),(174,707150362641645626),(187,981886983952629915),(188,8412728724089973891266),(217,1094498417932353582),(228,10846928735012546469894),(230,480499473734255572127530993747382554083357),(232,873790146729820294),(233,873792345753075846),(234,873796743799586950),(235,124804368777350),(237,14905419600110310195234),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(247,107214464712872),(249,111838108835827811588194388),(256,1860030631871332366),(258,70126220951342822276407470),(259,1035929631336022183),(260,8486326532155951661190),(261,1035927981128999046),(262,1035927981531652230),(276,1032518465439651539981880352866),(282,10994520702001000833034),(283,10994736881380318609451),(291,1053944579064430763),(292,1053937981860438154),(293,1053944578930204810),(301,130870204740245898366631948),(324,13577348635934796931113),(344,7748425240711105986695),(346,282280555201983913344918634514),(355,837769598330101906),(356,1089971177462849682),(357,1089973376486105234),(366,130870499888155476302905364),(372,13577366650333239574576),(380,4169432588351825379376),(403,2028466290842674116885172300431366),(405,12483739806),(407,8412553066109837049914),(450,1751932144508583966),(464,20771641895413477735266988153133924386),(466,14794739153262386675778),(480,30226244894692669781499910),(481,1468229558448218118),(485,616553988218233288327626342535),(488,1035941177416278150),(493,16617155289764583561958767352223170594),(496,124523196739434889154707464),(510,74960116147105199498666038),(514,12175256455500821782538),(518,1103511116020621519),(521,981897982156300426),(522,1053955576194228362),(523,1053962173263995018),(524,1053962173398212746),(533,170157800514327138535910292746713447022621),(550,123709353738286),(552,118761350357195),(560,12483739801),(562,13577348635934058946608),(565,75264044999737504878420162),(566,8892357580805304344770),(567,8486326530506415587462),(568,73753441132041179422449815),(571,1053937981860438159),(574,1058448728716075162),(583,12215238814),(585,6826083524628632977424),(586,194620672491619),(589,1094498968963555482),(593,601707171482019217629267410998),(594,1089990970819895442),(602,1121523863249158325),(630,153825742750172190511994113535416440274950),(632,1026940025743884441),(633,9335079445721964552386),(637,67705712620638843091812430),(639,136904768684215),(662,8855234388183685062800),(672,9335079443522806939842),(673,8412710713539151020189),(675,136904768422005),(678,8412728729037172129949),(679,828762948696940713),(680,819754099772031030),(686,1135030266232520860),(687,3023201),(695,299615645461932311582263681041),(702,194621209395299),(703,1067481768574460076),(704,14942159955973048975366),(706,128658297348290),(707,16242229475),(708,133056612294850),(709,125903880405126),(726,12765709898993713258522),(738,20106703344301110340738612848971055138),(742,13282196222757367775272),(749,1090000867967713355),(750,1080992019110232232),(751,1117020816129196200),(752,1117024664621220008),(774,4464634540575601393744),(776,139104060407995),(785,1135039063399416012),(786,1135039063399415980),(787,1080994218401956012),(788,1135037413930401964),(789,1135039063399170220),(803,13577366650331427610672),(813,15089733908562725388294),(823,5050921702712394336464850361311411),(833,460568706605680651093825404945),(838,13724918087124272185396),(839,13724936101522781667380),(848,1135043461982863540),(849,1117027414004367540),(850,1135041812513849524),(851,1135043461982617780),(866,98417968562207),(884,14351864145614343323654),(885,6863008546770073567375),(886,14499438098204019736582),(887,14647012050793696149510),(888,14315123789751604543522),(889,14499591230488700059682),(890,14647165183078376472610),(891,15089887040847405711394),(892,37783396497491139636985912),(893,3481969),(894,235851754471504),(895,3547451),(896,1860050425496748114),(897,986391685037899933),(898,129359047465727611898249228),(899,3350797),(902,3481873),(903,3514641),(904,3547409),(906,3514649),(907,3547417),(910,3514653),(911,3547421),(912,3023135),(914,2941215),(916,3547423),(917,126034796609696959604080660),(918,129359342613637189834522644),(919,1783457341900177438),(920,1801471740409659422),(921,108207863961089858591326311),(922,990912328437547147),(923,3186983),(926,3579078226249758515226),(928,1338782648789837784812605715595270),(929,3350827),(930,14499591248083033849922),(931,12987516734269519691830),(932,3547439),(934,1094478076094881962),(935,128452353245149422426865676),(936,129661279064764051601571852),(937,126034796753829742013726740),(938,3547447),(940,14020088509750864994333),(942,154695908942040670056164735454049429049322831961492369447328096273),(944,3187043),(945,14942313105852063088706),(946,711649014735487006),(947,1035908187906162790),(948,8929034874177625145458),(949,1080944184179867760),(950,2028448957264014187361744988487686),(951,702641815480746012),(952,1116972981198831736),(953,1053922586415644778),(954,15052993570294320398402),(957,15705358563),(958,15235301551),(959,2028463814962558657141726528421898),(961,136355885244595),(962,136355885326525),(963,1116992769052033071),(964,846779545692659851),(967,3481935),(968,3514703),(969,12765628834750780817487),(972,824254399454986286),(973,2842959),(975,3383643),(976,3416411),(979,133605831188693),(981,1121498574213201966),(986,1094473127419953198),(987,102266259562542),(989,837771247530205330),(991,6899902026121131114550),(992,75264118786709951224545474),(994,3449191),(995,3481959),(998,8412710712439840768194),(999,3121521),(1000,3416427),(1002,32342381650910975959056410),(1005,3579082725451138416654),(1007,118761350127763),(1011,4169450606599229636687),(1012,977397129965658290),(1015,76171514204269013838266580),(1016,1616856045618741298),(1017,3039595),(1021,13761568335255637671942),(1023,68915929865480813025755282),(1026,104576695564619044209549341),(1027,132502828728366),(1031,1121498023719174190),(1032,133605831123122),(1034,130307229155533),(1035,14056963983500848717912),(1040,1053937981860438171),(1044,1035943925054292115),(1049,73450877460088965743984778),(1062,684627416971264024),(1066,118761350373583),(1071,9150621011629736509529),(1079,8633918497494601515146),(1096,1053958323832209555),(1114,4169401058206027431950),(1116,819735405792378934),(1118,837749804301860922),(1119,127007687368839),(1121,927821796849270862),(1123,981864992377716826),(1125,1008886590141939808),(1126,34156139369251542462447686),(1127,309519165923766794971609792538),(1129,37782916841612276182507549),(1130,20106865608529699711243525526577840162),(1132,127005270868014),(1133,102816283967645),(1135,1135006073687965820),(1183,616559428347343398083389521968),(1184,1040432681274491015),(1189,37783212016548399215509552),(1244,133605361385670),(1245,8264925050529462878257),(1246,13429788191944845393964),(1247,1022603758613384357447966777418),(1248,1026942225639678146),(1249,14497235015),(1250,13208841649751252066402),(1251,3383655),(1252,9150621011627119288416),(1253,69518842983037269615321177),(1254,9150666047626010296409),(1255,6420237140058287759494),(1256,3449209),(1257,3088753),(1258,9150593986187708997784),(1259,4464634536726975152184),(1260,4464580493530641137689),(1261,4464634536726706651192),(1262,13872496542763753201752),(1263,36573843430029008950460454),(1264,29319845686895725909368849),(1265,2028448957264014187371642338213922),(1266,73450729886136376067539078),(1267,133605428519114),(1268,1026940026280878283),(1269,3023183),(1270,2676410688265589827272813925255976131308421260),(1271,133605830647955),(1272,3023121),(1273,1585329197751664657),(1274,8965991420966902775942),(1275,100615985512590),(1276,1135043461982617785),(1277,14027399318),(1278,3023207),(1279,1616854395881586768),(1280,309521583996834513706021339174),(1281,309521583996834513706558095408),(1282,127008089890966),(1283,837771247731761298),(1284,139104596893867),(1285,136904768422041),(1286,103914385932346),(1287,3121505),(1288,3772978849652703766448040351785019),(1289,76168193357941247314985006),(1290,3121523),(1291,851267201528725534),(1292,3514721),(1293,102266796490782),(1294,511805285337479959051515661745160391819330),(1295,2892123),(1296,3121499),(1297,1134987379708313724),(1298,9335079445721964413122),(1299,1657454966879428688),(1300,14765744323),(1301,16980418780),(1302,1117027414004408500),(1303,3416445),(1304,9187573042176412975271),(1305,1135006074023149614),(1306,14315123807345938333762),(1307,16980418748),(1308,5132066197314388150353245138157755),(1309,1139547611231617208),(1310,102816686686381),(1311,133606032556210),(1312,139100771729562),(1313,32342344757422828875538449),(1314,824241204979908742),(1315,842260551895662682),(1316,842269348257251467),(1317,1597590),(1318,132503769120943),(1319,309519165923789313520106438673),(1320,1139547611231699122),(1321,3121487),(1322,3383631),(1323,1094478076094660755),(1324,1589814654229069838),(1325,1292577078822649870),(1326,136904768757944),(1327,4422065477593258662771390460035211),(1328,12483674270),(1329,13208413754460270542886),(1330,783706608773414958),(1331,8929278060856559296542),(1332,8265123215508995563547),(1333,16309330130),(1334,1035923583082487942),(1335,846779546565255338),(1336,102816619602090),(1337,16711983288),(1338,9298167939323382202461),(1339,3383659),(1340,309521584070648513799190675530),(1341,1116994424628682904),(1342,7505387888133931411227947395596330),(1343,3449203),(1344,34156139382762341008801834),(1345,3383667),(1346,3039601),(1347,37783212025546802511446066),(1348,36574286124867379909812249),(1349,75264598406563314047271062),(1350,102816753819802),(1351,37783396497499936803749944),(1352,1697925786780926044),(1353,3122240455364105195389349438561857214248787978),(1354,16616688715103144019930474951534026758),(1355,9187573047675716051094),(1356,13872496542762679066649),(1357,9298275992726473170974),(1358,76171514204269013838307544),(1359,36574286205929974313451570),(1360,1697920838911410226),(1361,1860050425496748082),(1362,8265127720761850642528),(1363,76169189653278356785127580),(1364,623994624443480996675914637468),(1365,9298244482926741102748),(1366,990912328639144095),(1367,87421510336535),(1368,14020088509751603503133),(1369,13577312602189237444625),(1370,7505387898412236316570225952514146),(1371,797233351916126238),(1372,3481963),(1373,76473708765686722736128212),(1374,139100838338669),(1375,103366375375017),(1376,9150688575525389566132),(1377,14698438810),(1378,9298086821201158496334),(1379,12765709898993713274909),(1380,932332543839166510),(1381,139104597278907),(1382,6752292044734167334958),(1383,7416487435123968778406),(1384,14020088508102268911676),(1385,102816283836459),(1386,8412728729038447247554),(1387,123709756711120),(1388,14094229639),(1389,8412710712439907877058),(1390,936862535503896711),(1391,118758464209031),(1392,120407194755214),(1393,1026944424662892738),(1394,115462613680263),(1395,9187505493132019597506),(1396,100615380688935),(1397,6973661989615506342030),(1398,874060931337305936670510252112),(1399,106392187457071264389791798),(1400,75264635363109006095352008),(1401,25577393810342749760629556947743772732714110763015),(1402,127005270589486),(1403,810743601982406702),(1404,8892357587952331268290),(1405,9298280542513307254996),(1406,1094477526070509718),(1407,136905573728361),(1408,1094477526070542490),(1409,102815948423322),(1410,20771641895409547508742027653908070434),(1411,9335169527061367455961),(1412,14020088505352415838237),(1413,4612208489316382900253),(1414,133605361385622),(1415,134156727500883),(1416,1139544861244612796),(1417,136905573867689),(1418,136905573990569),(1419,73751374862455614747664430),(1420,136905573990583),(1421,120410617782426),(1422,1094498968359362743),(1423,84629271881429188815798289),(1424,1094475876803010707),(1425,70730278001252019864174786),(1426,1121529913046163637),(1427,986391685037965471),(1428,8043618171440365387911),(1429,29319845722925073020043278),(1430,34155733486843123370377230),(1431,13356005721448725102666),(1432,104576031414278396255133725),(1433,851283146125410358),(1434,134702725243050),(1435,36574175471427284195803161),(1436,127007687565462),(1437,12765709902292852490266),(1438,3579082731499056414794),(1439,3579082731499056414746),(1440,35063091961364546388115530),(1441,1099011914909311159),(1442,13577312604388663763017),(1443,113811131285550),(1444,1589814654229102662),(1445,3579064711052628934726),(1446,190771777732688),(1447,13577312604388730871887),(1448,8966176068551893532811),(1449,1585333595798208537),(1450,1035925232752582790),(1451,123709823844433),(1452,932332544376094859),(1453,139100905914526),(1454,3579082731498653745178),(1455,12483674167),(1456,1121530463808585897),(1457,1661885444017373254),(1458,34156139369264188121284678),(1459,8855486620552901755047),(1460,1697919189174255696),(1461,309519165923820841466545766479),(1462,3514715),(1463,14497235079),(1464,4169450602750334599185),(1465,132503769120937),(1466,623996742240588306150480822446),(1467,8486475166888452751554),(1468,1878135743177392220),(1469,1121523865061089449),(1470,75264635363109006095425736),(1471,136904298954960),(1472,15101018286),(1473,8486331036855090659496),(1474,12987016787981905887311),(1475,13208413754460270772294),(1476,5030631862445970800566977033601070),(1477,103366643761299),(1478,856727957767799839815839211594),(1479,8855256889683039871030),(1480,113810057510942),(1481,123706735443984),(1482,1715933587683737680),(1483,1292601820317450300),(1484,100617260703910),(1485,950360688727310483),(1486,1121529913046130869),(1487,37783212016548400826384464),(1488,1878051077896093722),(1489,986403780672577675),(1490,12322785372643577290769),(1491,76171477315282266889027794),(1492,12349472829),(1493,128105722544297),(1494,3039567),(1495,127008090243279),(1496,5111783787408652626005325860470984),(1497,1670897591410032720),(1498,1612380482799722594),(1499,12322888955985366491143),(1500,2332724719933924086383570313297926),(1501,1508756458811572298),(1502,3121511),(1503,3023195),(1504,127005270818862),(1505,1914160141344505936),(1506,164715443065075300034506988143020549177378),(1507,12617908281),(1508,20771479616325677961960456857401491490),(1509,1666430276203339874),(1510,8080457618041523453998),(1511,13577366650333239771216),(1512,616568194757086473871081144514),(1513,287236849347498364010905354266),(1514,8929066404872709161106),(1515,115458788417671),(1516,1522279351784644626),(1517,14496194631),(1518,12766119727110164136007),(1519,1139514621251878958),(1520,12766097217358431739983),(1521,100957333674368742474727496),(1522,9335079443521531822237),(1523,114852565094406983399596124),(1524,1089990971088339142),(1525,1616856045618741330),(1526,139104530219221),(1527,133605831155925),(1528,1139544311555596466),(1529,1585329197751664719),(1530,14496743495),(1531,13318999609771288756258),(1532,209463475404888),(1533,1657454962584191024),(1534,1058466873409495179),(1535,534854176828931903333271257224),(1536,139100771664026),(1537,986391685037965469),(1538,127008089751687),(1539,1089975025887764626),(1540,9335115471767922434203),(1541,846779545692643467),(1542,1058449279075721355),(1543,70729097265498520244568235),(1544,129205167038618),(1545,100957334129244399534202952),(1546,1089990971088314569),(1547,120960977158219),(1548,1094477526137757862),(1549,95668182712366),(1550,1585335794821365789),(1551,12765561280206010277917),(1552,136901815623856),(1553,95668182302736),(1554,1589839395187032124),(1555,4612172460518827057181),(1556,8929061901822569136274),(1557,73148535320217265558929543),(1558,1121521666105114818),(1559,127008090022023),(1560,972886384183664778),(1561,76171514204260216671240372),(1562,1139547610493149365),(1563,10883876259756947619846),(1564,76473708765686170228523181),(1565,1139547609687875765),(1566,8929070911221921120426),(1567,626471715514145429128184512692),(1568,16242270435),(1569,5111783787408652626005325860470993),(1570,2028384577127457100133599765872650),(1571,1135041812513890484),(1572,1585329197751697487),(1573,842273746773524627),(1574,1121529912375042229),(1575,1135041812513849533),(1576,1121523315305275561),(1577,136904768684201),(1578,95664625795118),(1579,9187505471139303751815),(1580,209470991638620),(1581,56524034381554891686461486),(1582,581901640830122520553228427310),(1583,70126220951343371092680873),(1584,3579082731499056349210),(1585,1860037229746470986),(1586,8265082710607321956496),(1587,130306826453197),(1588,68916852333301533960061082),(1589,1094478076094898330),(1590,111225787599529900205940815),(1591,1139544862318100653),(1592,102816686669997),(1593,73450729886136926427529384),(1594,8929206032405955264658),(1595,1080992019110232241),(1596,11252964273515818975266),(1597,76473745650164372365574357),(1598,9187564044322335940742),(1599,1139544861915447469),(1600,1585329197751697425),(1601,8929206030203710750855),(1602,873796744135131270),(1603,1089990971088298185),(1604,14020088512500852293692),(1605,13288783955),(1606,12064621030353373036610),(1607,8265136760399987286172),(1608,8966135548799832473746),(1609,133605159788691),(1610,136905506963669),(1611,1085466478122483758),(1612,851282596369686674),(1613,133604757094517),(1614,1094477525197996179),(1615,1035943376841785487),(1616,202866405605456),(1617,4169450606599229603919),(1618,113811131252782),(1619,1089990971155439762),(1620,1035943376841785478),(1621,84628054112583101765001223),(1622,1080994218402029740),(1623,1589832797848731696),(1624,4169432588351825117201),(1625,73449401725068866288173190),(1626,1094495120471482569),(1627,101167352037427),(1628,1139547609419415733),(1629,76473745654669068081676334),(1630,1139544311153000629),(1631,3579064710502268919825),(1632,1139544858761240749),(1633,12617973809),(1634,12348530737),(1635,12685000861),(1636,76171514204269013099806900),(1637,4612172460519363936285),(1638,1896081971361939512),(1639,133605831172274),(1640,133605831172277),(1641,8966135553747634798738),(1642,6863008549519725232274),(1643,12322906976431257542726),(1644,73146911988719982226849931),(1645,299615645461932318729022152721),(1646,981872140075745370),(1647,117111881121927),(1648,8523422699330777702594),(1649,73146875104243433853862034),(1650,599232499111764944048062873734),(1651,115460466196614),(1652,76473561110659443088392348),(1653,42041784876348427154792627861454028955),(1654,15369437304),(1655,1139540460714762419),(1656,132503702012077),(1657,15638012054),(1658,8670992152169989972178),(1659,136905573990589),(1660,1103514964445528253),(1661,614091709994181905283565158459),(1662,76473708734147778764562586),(1663,36574175471427282584936465),(1664,74961665912330613857386646),(1665,76171514204269012764262580),(1666,115462613680271),(1667,788215157008523398),(1668,120410080493661),(1669,7158165463547197513866),(1670,5111736728760132059917142681968796),(1671,14020088509751939129404),(1672,85837127803408787347546131),(1673,13651113095330943262770),(1674,9335174031210079281335),(1675,9335174031210683580598),(1676,139104597409979),(1677,13577312602188029493265),(1678,842274297401966763),(1679,12215107631),(1680,842274297401966747),(1681,1058469622188712090),(1682,8707921672961711890605),(1683,134156727894235),(1684,131953073193015),(1685,113261375242295),(1686,1585335794821431325),(1687,623989789920938291659305222299),(1688,12322934001327489499150),(1689,3579078221851175133210),(1690,139100771164253),(1691,896373169860906756741645688906),(1692,1026919682966675591),(1693,68915929865480813361356946),(1694,1053946229137170570),(1695,1089992620019769490),(1696,100949475383917387656511505),(1697,986391134678106271),(1698,4746638506658485703131974366314510),(1699,119859251167322),(1700,12322906976431257542670),(1701,55012618834602977764950150),(1702,27808651518889292021841934),(1703,3772961493101612096324547733757966),(1704,810742502202261534),(1705,3039585),(1706,1661872248267030542),(1707,70730278001252019729875119),(1708,118757658902675),(1709,309519165923762284772831928334),(1710,76473487157030168680571050),(1711,36574286205938771480215602),(1712,343045836670722195707286127110155525357598),(1713,2810231494007347251113360051500642484517011486),(1714,309521584107542001946609549368),(1715,9298276039463032791218),(1716,309519165923789312969746645018),(1717,32342344752912628822786065),(1718,32342344752912630836076561),(1719,63476243238511104717144207),(1720,170157800514327138535910292742315400511517),(1721,32342344757422828875292686),(1722,55919534564749182701256838),(1723,102816753819818),(1724,579422134822602597914417160330),(1725,9335151508261589835914),(1726,9335106460720444039306),(1727,32342344752912628822712334),(1728,61057174051084099417128989),(1729,972884183348232327),(1730,833262149740863630),(1731,1080977166776803345),(1732,1134992874514653275),(1733,4746593926611233867846538387791930),(1734,8264857502583775559738),(1735,6826115058623392628870),(1736,8264979100320718872634),(1737,1117020816128934038),(1738,1035943374761410694),(1739,102265252479034),(1740,6863008549519725232275),(1741,4169450602750334590993),(1742,4746514679707970980425155597254673),(1743,4259816103377554501211203482763398),(1744,1099011912761753775),(1745,337599989490938516194302928838338143731738),(1746,5030631862445306636691337787408412),(1747,5030577376156771912926615994482714),(1748,36573585067515687334977550),(1749,7748456765908296392838),(1750,22655706440274228442056707391087730912085389131802),(1751,9150287705671201398812),(1752,9150566928848098377817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1864935,get4 s1864935 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1864935 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36ce56c803718e9 0xffc420845b1a65 0x20fc31f88350c66 0x20dc41288390c72) (w 0x5b409f81b70372 0x26c24981ab02ae 0x39c26a409b814e 0x147c58d841481cf)) (q (w 0xe1c140834c8927 0x36d60b2810d0356 0x29f204dc0a70136 0x199a53eca771506) (w 0xfd424485eb0fe6 0x15ac290851b0a32 0x1fce2bd8a7d0f5a 0x29f608980a30355))) (q (q (w 0x74c24f8d7915c1 0x9040b68ac314fa 0xa040d54d798486 0x90453e81d3021a) (w 0x33fc4d24db7814e 0x266c4d4886112fe 0x242429a8d449b73 0x351643989071232)) (q (w 0x2594273867d13ad 0xc342918d7310ae 0x19f45444dbb8272 0x117429a8a889b7b) (w 0x17ec31989469b7f 0x17a42fc861112a6 0x14942b587ad14ee 0x6e449e855b08ba)))) (q (q (q (w 0xffc43c83a90756 0x21e649c863f126a 0x251249ac1151489 0x8c404d8db710f2) (w 0x24e60538d790486 0x315a4a2c1fd0615 0xfc40244c57865a 0x2d2a024c4d70072)) (q (w 0x122453a8b6f09b6 0x1f44285850d1a6e 0xffc221878b0f42 0x315c67f89769a6f) (w 0x21644b4896f12e6 0x26026dbc30d12da 0x370669b8d8708be 0x258462b8cff12c9))) (q (q (w 0x256c42b895712ba 0x315c6dc4dc3861a 0x36dc6e18dc1131a 0x18fc13f80490776) (w 0x4e4186863d0c66 0x36e612182390166 0x136c6e0c45d0ad9 0x122437184d314ea)) (q (w 0x2864285850d0a42 0x35ac4824dc396da 0x242443989071222 0x35e46dc809a9b8b) (w 0x21e43b94db9814e 0xd140dc8db903a6 0x4fc0d381a502ca 0x904118809b1272))))) (q (q (q (q (w 0x6c40538d790486 0x27c4fb8d8e90f3 0xa1249cc00b02d2 0x45452280a303fa) (w 0x221c39e89809b1f 0x22342918b3e9b73 0x16742214dc790fe 0x1fac3c78b2f0c92)) (q (w 0x141c6e187a50fae 0x261c53a83ff0bf6 0x371c39e897f12fa 0x62a3ebcdb908be) (w 0x1d8c07c84b3152a 0xd5c0ed82fb0da2 0x16fc38f8755145e 0x1ee43d78a4f042e))) (q (q (w 0x15b429a8b711946 0x25cc4bc85fb08ba 0x25c4483896912de 0x25ac462887d10b2) (w 0x4e418687d7126e 0x255439e887a8967 0x106c2594db992ae 0x25b46db83b9049a)) (q (w 0x1aec6758db90fae 0xcd415582c909f2 0xd2424484db096e 0x2b6401b8c311aee) (w 0x18e431f877d03e2 0x4fc0b6863d0c66 0x28c53e8d85050a 0x26c008801f0226)))) (q (q (q (w 0x363c0dc83870362 0x4e405389390716 0x69c1a6409b90f2 0xe1c6c7809b1aea) (w 0x29c43c89390716 0x26c6da80a68137 0x12ce0b6834c8137 0x1f5e03180311489)) (q (w 0xd145228ad90615 0x13643eb89f702d2 0x6bc6cf47d7822a 0x39c0d5821f1ade) (w 0x4c0b282bf1896 0x39e08a87d7001a 0xc942a8837f101d 0x7520d7c331065a))) (q (q (w 0xd240b481a70092 0x81c11f8c111716 0xe1c0db83250c6a 0x1f5e0488d448093) (w 0x33ac05b837f105a 0x18ec31785b51b72 0x12940ef83cb040e 0xc9409f8165034e)) (q (w 0x136c24481b9036e 0x132402486bb096e 0x26c0d7839b0996 0x81e0538169014e) (w 0x23b447a8d811ae5 0x20ac47588e910e2 0x282420c8d4506fe 0x2141cd81d3014a)))))) (q (q (q (q (q (w 0x6ac1a6889100c6 0x132435d8049040e 0x6bc19280a70996 0x6e41c381b70136) (w 0xc40d540498736 0x74c08984d70063 0xd3411f823d1122 0x1f5c48242078736)) (q (w 0x23d21e5c37f105a 0xf2c47588e91a6e 0x1ae4348865d08ae 0x23b23ebc3250ce6) (w 0x23ac47488711b3a 0x18441e5880f9056 0x1dec32087d71a7e 0xc9411f8261068a))) (q (q (w 0x20b21e5c13f035e 0x1f5e407837f1b8a 0x18b41a4866f0591 0xf3460283cb0fae) (w 0x135c0ef83bb0792 0x4fc0d2816902ca 0xc940538049040e 0x26c0d781eb065a)) (q (w 0x6e41c381b70716 0xb241a540498736 0x5b424f849d040f 0xcb419280a70092) (w 0x114420a4049870e 0x12cc608806b185a 0x5b4561851f1636 0x32140d543cb83d6)))) (q (q (q (w 0x11461cb83cd08a6 0x114e64280ad0355 0x114c018c1130061 0x19c2228c39708a2) (w 0x44c35d82c903ae 0x114426c84d1021a 0x29c1a6834b047a 0x26c0d7832d064a)) (q (w 0x11460248387036e 0x2424482809102b1 0x1b8405b837f105a 0x2b943eb862d0c32) (w 0x13540ef86bb185a 0x6940b481651496 0x1241e58451027e 0x29c0db83870372))) (q (q (w 0x26c0d781eb064a 0x129468040498362 0x11220acc3ad0766 0x36a44d441af9776) (w 0x6bc1ff883f10c2 0x258c6dd8966835f 0x36240d7883512be 0x8f41a641af8272)) (q (w 0x29ec08a8a4502d2 0xe1c02480a70272 0x81e54682068797 0xdfc4834451893a) (w 0x1ac0e9461991d6 0x19be561851f0966 0x1f5e190831b0029 0x21e6463896d0c32))))) (q (q (q (q (w 0x74c03189f708a1 0x21e456184b30cde 0x114604d80a7148e 0x18c26a8b010949) (w 0xec41db89f70a06 0xc6c522801502d2 0x19be0dc81150642 0x23d405b8d73100d)) (q (w 0xff43c348799056 0x6dc43c83fd86fe 0x6ac0d88d890372 0x19bc04d8063048a) (w 0x114409c80490a0a 0x29c0b483870796 0x29c1c38169069a 0x29941bf88b890f3))) (q (q (w 0x182c1ac86d6918f 0x3a401e86e90de2 0x4b458f8a9905b6 0x28bc4e88a930256) (w 0x1ee43d787b10e2e 0x23f447d84e70ad2 0x213c470882b10e2 0xff447788e51166)) (q (w 0x21e404281ab01ea 0x6dc0d8830d1b12 0x19bc46381690096 0xf2c1c384510a0a) (w 0x29c04d81390092 0x23b41bf89088c17 0xf43fd868e90f3 0x2a641d182db01d2)))) (q (q (q (w 0x2744549812b025a 0x15a43dc87b10e2e 0x21c447d8d8109ce 0x22cc42788e11056) (w 0x3d41fe88ef11ca 0x18c035865f0356 0x182c365834d040e 0x231c025816910f2)) (q (w 0xf2c22885050cde 0x26c0538139061a 0xe1c0db81b10092 0x18dc12442db8372) (w 0xd341a582bf14f6 0x1e1a1d1c0130272 0xdfc428891709ce 0x2b21fec1390797))) (q (q (w 0x59408681ab0746 0x26c05382db0026 0xb6e1c381b70092 0x127416087930c31) (w 0x1dec33886730912 0x18c431688e911ea 0x19ec33e88f90c5e 0x1ec43cf89d10d66)) (q (w 0x14d427385690f5a 0x21c447e88fb016e 0x29c09c830d109e 0x6e40d880490136) (w 0x80c2f9877a8747 0xb0457e83491ace 0xdc0b68c7488a3 0x34185834b15b2))))))) (q (q (q (q (q (q (w 0x2efc284460b8226 0x272c42c8857169e 0x11745ae466f89ce 0x19bc4b28977108a) (w 0x1a3e29a89788cdf 0x36bc4e6866f0a4a 0x1a3c43e466f9b46 0x139c65f468f9b12)) (q (w 0x216441b897712aa 0x1aac33288648f0f 0x1174422479389ce 0x16942b5879312ca) (w 0x9d43e38a7f0f5a 0x217c3d287a30f3e 0x1e1c59f8509035e 0x17e4337862d0d1e))) (q (q (w 0xc409f834504d2 0x3c60284d70776 0x129404083b7096e 0x6dc1c5813902b2) (w 0xc84006800b0372 0x114430582ab0636 0x6c41d183fd0226 0x29c1c382db0092)) (q (w 0x304420a41af8912 0xec42b1800f0a36 0xc426b8503075a 0x4e40d7816d092e) (w 0xb6c089800b0372 0xe8c1fe831b0642 0x6be05380490362 0x222c4d48d6b1089)))) (q (q (q (w 0x32fc41f460b92ca 0x2b144b1466f87fe 0x19be30586b30cde 0x25944b381cd12c1) (w 0x1e4e460895912c6 0x1a0446e85c51345 0x267a3fdc58d0cfa 0x21944d6884319fe)) (q (w 0xc3435a86b30ff6 0x366c42247fb8272 0x1e4c1fb87fb135e 0x142c337862d1b4a) (w 0x9a43cf89d10bf2 0x1eb43d88393049a 0x2042b48b3f001e 0x4fc3c383b7094e))) (q (q (w 0xeec28181590d1e 0x136c1f284b3069a 0x2dbc07384d9117e 0xe2c09c830d035e) (w 0x3400581b9036e 0xff4228831b0642 0xb6c08981b10746 0x6be0538049070e)) (q (w 0x129e423867d1085 0x1292337c67d12e9 0x29466f89f702da 0xff422881af15ca) (w 0xe1c02480a70746 0x6be16d8113001a 0xe8e24484db153d 0xd2c07384d70556))))) (q (q (q (q (w 0xc340b684b30062 0x11444c1867d0272 0xb6c089809b10f2 0x1244c280a7070e) (w 0xff60dc81af130e 0xaac3d18a7f0cc9 0xdc09f830b0a12 0x129425b84d70062)) (q (w 0x1e1e089800d0912 0x9a435985f91521 0x1e1c5b780e709b6 0x5644b48a750102) (w 0x3c4c1867d07fa 0x21e4190831b08a2 0x6bc4bd8985130e 0x26c0538139061a))) (q (q (w 0x6dc1c581b10092 0x3400581b9070e 0x1b8a073c2db0226 0xf945168503097e) (w 0x2b645b784d915fa 0x3c1308610835f 0xeb41d883490ab6 0x12dc25285030582)) (q (w 0x1e0c37143fd801a 0xdc57e830b1a7e 0x6bc1fe84d70062 0x44c00683210636) (w 0xd3467e8248835f 0xff62448da7027e 0x2dbc21d84bf0ab5 0x19ec1fe86e10dc6)))) (q (q (q (w 0x23ec273852513ae 0x18641e5884f10e2 0xc340d78a7b10f2 0x6c4024809b0272) (w 0xb6c00581b9070e 0x35ea0d7c0a701ce 0xd2c26c8cfd0f06 0x6bc0b684b30062)) (q (w 0xb6c005811301ce 0x12602480a7070e 0x231a073c6550dc1 0x18bc3bd41af926a) (w 0x244a1e5c62d05b7 0x1a4437043fd9a52 0x1e1e2bd890e88a3 0x170c2238a5507c1))) (q (q (w 0x123a1f0c4590082 0xf5c32744598092 0x1c3c52a87eb088e 0x117c02080c70e16) (w 0x1c2e048882c8b87 0x1e4e415837f1059 0x16123fdcd2b1209 0x161631b86790c76)) (q (w 0x90c45fc43b0c4d 0xbac6bb86e30dc2 0x231e14a81ee9183 0x111249ac2bb068d) (w 0xe043b2493994a6 0xe042a849599172 0x19ec58749cb9aa2 0xffc22f8a809413)))))) (q (q (q (q (q (w 0xeb41d7856094a7 0x1a3e3478a749503 0x29d645083811211 0x2a4648983811155) (w 0x22b42738a9b13ad 0x17ec4544a9f915e 0x1b8445f86e2958b 0x2c3e14a89ca917f)) (q (w 0x4625aec4e716e1 0xa125ddc4d516de 0xa5e14b81f70132 0x10d451285410ab5) (w 0x2d9a5dfc4c517ca 0x312e36086c307de 0x13041d78b670d8d 0xf6a63acc4b0d4a))) (q (q (w 0x94c10a82d3084a 0x192c36986d10c92 0xc542748bc887b7 0x168c4534cbf862e) (w 0x204c4e3863519bf 0x15f444f85230daa 0x15f6454865f093a 0x14842918bfd113d)) (q (w 0x199454188130daa 0x22a42be88ad0596 0x3c22bec0e50912 0xa409e84bd0376) (w 0x3940f8857d0eca 0x13ac08483070612 0x1d8c3de884b09b6 0x228c44c87450f3a)))) (q (q (q (w 0x120c1d684848053 0x12161d9847e8907 0x1c0a275c5bd0c95 0xd8c1c6457d86d6) (w 0x1b845df86e48e07 0x1ef603481728f3b 0x177e32e862f0bbd 0x2efe34e83650dc1)) (q (w 0x314a675c32d0d85 0xcc43814d018bae 0x34ae57c85769a53 0x34de530836f1499) (w 0x123a6a2c63314c1 0x293615b82df149a 0x142a6b7ca67114d 0x18dc4544d7387fe))) (q (q (w 0x16ec33d8b9f0bf6 0x1b1c45584570d86 0x229444d847308d6 0x2f4457c8bb088d7) (w 0xfb444d88a50d6e 0x14ac35c846b0d96 0x17ec4e18b6488d7 0x227c20688a914ce)) (q (w 0x1adc2dd845708d6 0x22c423988ab0976 0x226c0bc86930d36 0x1462206c8a7114a) (w 0x6fc435446b82c6 0x2fac2d0440d881a 0x2fa400683d088e7 0x1f0425d8bd1894a))))) (q (q (q (q (w 0x1adc1f685051136 0xfbc2f0440d881a 0x1b92115c6bd0456 0x128433c45e18a42) (w 0x2fae31e848e8d7b 0xc5c6bacb7f115d 0x192c3f68717025e 0xd5c37b803f051e)) (q (w 0x136c447818506b2 0x1dd40e1884b0aee 0x6fc435853708ce 0x209c45184251132) (w 0x36062908457038a 0x3ac09783151ae9 0xa3414780bf0dee 0x206c38b86fb0c96))) (q (q (w 0x1dd46c086d3103e 0x212c413853708ce 0x6fc0e181c510d6 0x115c212857709b6) (w 0x14844518899111e 0x1dd4020812e817f 0xa3c1c686f7061a 0xfc4f14425850e)) (q (w 0x2fa6c2c0411b03 0x1c5c064812f0432 0x61436786cd0e22 0x192a05fc03f030e) (w 0x17045c84d898432 0x32422f889d0c96 0x362409787130e1a 0x22ac01f80bf0fda)))) (q (q (q (w 0x2fe0c381850d9e 0x19442e384f5115d 0x104064870f0fd6 0x2fc37b877508ce) (w 0xd641ab84f71096 0x223c29c8537030e 0x136c45588a31132 0xc9463840bf8d9e)) (q (w 0x1946192830489ef 0x1c36318863b0bb9 0x24643f58a1915dd 0x1544234869d0c9e) (w 0xa5414d82931226 0x20b40dc8909050e 0x7242d14aef836e 0x1fd41df87c71b13))) (q (q (w 0x15ec6b681f308e6 0x24443ca87370912 0xe9451a890516ee 0x245420d863f0c72) (w 0x31ec348890f0772 0x83c2eb85d30bb2 0x240c486855106ee 0xdec470890b1202)) (q (w 0x1b1c2dd867b10e6 0xcac05386c305da 0x360a0f9c379066e 0x1bac6a582850016) (w 0x7cc0f1825f1422 0x1b1c2dd8aef071a 0x139426f80a70d86 0x6e40db8909105a)))))))) (q (q (q (q (q (q (q (w 0x238448184db0362 0xde419b832b06f6 0x139c0dc8908814f 0x214419580a7122e) (w 0xc22053c379066e 0x39416541f3822a 0x1e56172866d074b 0x15dc69583ed16cd)) (q (w 0xfb431985dc9423 0xebc1d9848095df 0x2a743f785771a97 0x59c0b581d0953b) (w 0x11a45a68c1e9b07 0x2d3644589850a4a 0x3502305c60b1309 0x25fc41c89570f22))) (q (q (w 0x7c42d28dad0f92 0x135418483bb0912 0x182c2de815509ae 0x182e26d885f139a) (w 0x26044ab88cf130d 0xffc4d547c992fe 0xc1c3ca84d490bf 0x363e1928b191a83)) (q (w 0x6dc0dc81a50c16 0x18fc09f84db0362 0x182e31e86330c72 0x35446cec2e50609) (w 0xe3414a829304fa 0x139c45783251632 0x5dc0df81951142 0xcdc26d860b1096)))) (q (q (q (w 0x25da0bbc0a706fa 0x6944b484e71b1e 0x5dc44f88590372 0x29c1be833709b6) (w 0x7f404d830882ef 0x59c0b58a45032b 0xfcc067460b834a 0x18f40fa8b6715de)) (q (w 0x71c14c82850c66 0x584033805b00c2 0x350408b810f0eca 0xc9427f8b190b32) (w 0x136c273860b115e 0x5ac0ca884c82c3 0x59e42581a502ce 0x22840d281951549))) (q (q (w 0x2e7a0b0c16702c2 0xf9c1dc41678bf6 0x2b5c287853d09a2 0xa5414241958aee) (w 0x18f45778ad783ea 0x1d940338061032a 0x13fc6a08117021e 0x229444d83251632)) (q (w 0x1f8454d8aa29b3f 0x193c4568a671622 0x16f41558cd105ca 0x22ac1828d5108be) (w 0xe2c1c48293113a 0x1dec31f8633050e 0x7144138639050a 0x6e431e88a7115e))))) (q (q (q (q (w 0x299c2d14aa395ae 0x1f844dc89c71b4b 0x17ec50086490776 0x27fa500c5bd1152) (w 0x299c55d85a30bf2 0x14fc28a849d092e 0x117c2de8a011162 0x18e4319889d1156)) (q (w 0x229c55181f10c7e 0x19c03480610c7a 0x22bc0e28827114a 0x43c6ac49ff8372) (w 0x6fc6cf89ff02e6 0x136c0bb81610372 0x586053837d066e 0x13545b7810f0ec9))) (q (q (w 0x7f408b8c2882e7 0x5cc24e849f0eca 0x15dc29f88b082e7 0x22ac22f83e31402) (w 0x18e4319889d07a2 0x7c40ff88a70c7e 0x1f0c29f822882ef 0x16f450085a31162)) (q (w 0x22a453388ab08be 0x18fc31c8633113a 0x22b40f881ff114e 0xa4c1424229893a) (w 0x10c4313806b00ca 0x18e429f8abb0a36 0x285436949ff8c66 0xd542fd86611403)))) (q (q (q (w 0x22ac4ff88b11536 0x18e431988a914ce 0x12241be88ad114a 0x356631e88a693ff) (w 0x127424b822913fe 0xcdc1be8173115e 0x14f420485168453 0x1ac0328aa293ff)) (q (w 0x8a426881770a3e 0x209c43581730016 0x139c45081c5037e 0x29c19b84db115e) (w 0x5de1be884b02c2 0x145c225863d0f81 0xf9c1dc853b0aee 0x8a627f84d113fe))) (q (q (w 0x284467c827d0719 0x125c3ca830503fe 0x226c0b98229093a 0x13fc58c8325114a) (w 0x13441f38b7682e7 0x1fd43e385a28453 0xc1433081f10897 0x12743ca88ad14ce)) (q (w 0x18f445382290912 0x19ec44d863f0c72 0xc9458c84ff0b76 0xdf419b84db02ee) (w 0x127c0e84177814e 0x29f426a8309013e 0x4540aa8a4b13ee 0x145e5de85a282ab)))))) (q (q (q (q (q (w 0x5da3e1c7c30b45 0x29c19b84db02aa 0x394522415582c2 0x29f426a8307013e) (w 0xdda0bbc11513ee 0x34ea4ffc38915d6 0xe3414a829303de 0xb94165869113fe)) (q (w 0xdcc1c64a118606 0x26c0bb4aa38526 0x26e0b080a709b6 0x2944458852302cd) (w 0x1e5425d845b094a 0x8a445488ab021e 0x18f43be8d41113a 0x16ec31f86390c66))) (q (q (w 0xc9458c84ff0cf6 0x136c45084e7115e 0x58644f884b1136 0x227445488cf1155) (w 0x59e31f86390c66 0x53c0bbc52b06aa 0xb2a528c37d10d6 0x2bae184830501ba)) (q (w 0x2bac0fa8aa31aa1 0x294445886910d3a 0x6fc44f84db1632 0xcdc053815502c2) (w 0x3542528c09b06fa 0xc125decaeb03ea 0xb941c68d9f84fa 0xdf419b8bbd05da)))) (q (q (q (w 0x2b3c5bb4da79546 0xa54182879509a2 0x354431f863d03ea 0x226c19b8da70d32) (w 0xa12567caa306fa 0xcf42228231010a 0x1ea43d286ff0f1e 0x117c1ff84890a1a)) (q (w 0x227445488ab0ce2 0x18cc3be82ab06a2 0xc141c6863f0c72 0x35445de81f5052a) (w 0x2a8c1be889b066e 0x1bfe15c8da0867b 0xecc2a586270dcd 0x15dc2bf86e68a97))) (q (q (w 0x299c5b18d1a8f53 0xf14453889d0b7a 0xeec3d48a25078e 0x229444d854b17d2) (w 0x1bfc31c82871156 0xcf469b836f071a 0x226c19b8aa3159e 0xf161be88af113e)) (q (w 0xf140bbc1771161 0x71441384db14a2 0x5840df886b029e 0x26c44f8337014e) (w 0x5da1e3c15506fa 0x227c0df886b029e 0x29c0aa809b02c2 0x14320bbc33706fa))))) (q (q (q (q (w 0x29543cf844317b6 0x192455e86b08a97 0x16f42a587e11002 0x22a4453845f07fe) (w 0x18fc31c863d113a 0x22bc0bb86331156 0xf1c1868325070e 0x6fc413886b029e)) (q (w 0x26c44f8161038a 0xdf419b84db02aa 0x4546a0409b814e 0x139c47d87ab1632) (w 0x298442781b911da 0xcdc26d80a70136 0x29e0da809b86f6 0x4c426d83e909ad))) (q (q (w 0x7f402241558136 0x4c40aa830903ea 0x26c53081c10272 0xdf405383371436) (w 0x3c425e84d48263 0x42426d8307027a 0x26c09c81bb0262 0xcdc053837d1436)) (q (w 0x21ac2348c1c8137 0x29e0e081bb104e 0x3542078c1090611 0x3542098c37106da) (w 0x35420aac2a5053e 0x29120b0c331065a 0x4544fb816902ca 0x16f45e48a8e82ef)))) (q (q (q (w 0xe040dc88a8878f 0x13441f386c68a97 0x148428c868e8dff 0xa9414f85508f53) (w 0xa7415185509137 0x294629e8ae29437 0x1df22c4c39d0b11 0x9942bf477d873a)) (q (w 0x3361cd80cc8aff 0x34fa55ec4c519f1 0x17c0414acf81c6 0x2d8e2ca8b668107) (w 0x1ffa3e6c3990f99 0x1bac19547ff8032 0x251608b89448dd7 0x30525b3cd9919a9))) (q (q (w 0x7a461c4bbd87d6 0x305627c86fe97b7 0x2e9a591ca291645 0xe4c15a4ba794d6) (w 0xe4e1db8c7a856b 0x31a260ec00d1855 0x72c3a04c2b9586 0x30e65398c4a8e83)) (q (w 0x2f22625c6391aad 0x163c1d04bc98b1e 0x163e2c685c48743 0x2c21f0c3bd07c1) (w 0x1ffa057c0af0016 0x13e464340b183de 0x1ffe0098cd88b8b 0x32ea526c2e11499))))))) (q (q (q (q (q (q (w 0x13a41f04c698536 0x31761218c5c87c3 0x189a053c1b5014d 0xd743534c7b84c2) (w 0x29ec6384c8786c6 0x1a428884169977 0xcbe493832e99ab 0x336640886a70ce5)) (q (w 0x30a25ebc02d17ad 0x1d1a67cc32b03fa 0x1d1e1bc809b0372 0x1d1a69bcd3d0509) (w 0x34f619b832b0f5a 0x246269fc6331225 0x243a3acc69d0eb2 0x1a0c3754d418c7a))) (q (q (w 0x6dc416837b11c2 0x1a0e1bc83370656 0x14bc299825913c5 0x51c074818b0312) (w 0xdec31e88e08313 0x19ec3ac418b86f2 0x243c2de89170d82 0x2d9c32785bb0316)) (q (w 0xa6c14982951226 0x24241bd88e1050e 0x1bec0d888730372 0x1d1c3d78a2f0f66) (w 0xcdc19583790092 0x77412582b08317 0x2b840b58a290912 0x15ec6a38ab50cc2)))) (q (q (q (w 0x245431c89111ada 0x2a8c34886dd16ce 0x19ec1768b0b1232 0x16ec2de89170d82) (w 0x29dc1bd88e10136 0x6dc4168d3d1506 0x6c443981b91212 0x1240c5838d06a2)) (q (w 0xde434183370656 0xeec0d28c8a8563 0x351c2d08ab50cc2 0x18e44888d6d0af6) (w 0x238434886dd122a 0x2a0c53b89c706f6 0x21cc0db882d1a7a 0x1240c5838d0362))) (q (q (w 0x242404d860d122e 0xde419b832b0372 0x35b42a08d468a67 0x92c36f8911002e) (w 0x2c4c61c82850c72 0x26c30689170a66 0x24240db882d121a 0x1a0c0d888730372)) (q (w 0x23845518b67121e 0x62c1c6836f06f6 0xcdc1bc832b0092 0xacc54a818e8a67) (w 0x2a4c3f982cf0676 0x6ac07980f5122a 0x12c033806b1a8e 0x92c2908d6d0bfa))))) (q (q (q (q (w 0xa1436f89110462 0x240404d82230c72 0x6d4428890b116e 0x6c443981b91212) (w 0x1d1c3dc871f0e2e 0x6dc4168bb706a2 0x2d9c2fc8d3d14aa 0xdbc1bd88e11546)) (q (w 0xcac024818b071a 0x334a0c5c33706f2 0x15ec6a3891515c2 0x24240db882d1ada) (w 0xcac0d888730372 0xace2bc8379066e 0xacc167c6391221 0x1bc439b81c90b46))) (q (q (w 0x1b0448b856f062a 0x2384299867b0316 0x271c48588b706f6 0x190c02481b510a2) (w 0x34f452a8bb70d06 0x1bec68d828f051a 0x6dc41687470f66 0x243c1588ca30bf2)) (q (w 0xcdc19581b91212 0xb3a0c5c09b06f2 0x62c48c853516d6 0x238404d890f0562) (w 0x21cc0dc890906f6 0xde419b832b0362 0xde41bd88e10c7a 0xde41bd88e11a7e)))) (q (q (q (w 0xac631f89048317 0xde41bd88e10316 0x6ac0058b288317 0xa6414d8b8e8567) (w 0x117c0db882c8677 0x18fc48286331226 0xcdc195837b11c2 0x24220c5c18b06f2)) (q (w 0x6dc0dc882d08d2 0x15be31f88e08a67 0x20ac476845d11d1 0x15a2341c6330c62) (w 0x1cde40585351432 0xe323a3c0250391 0x211a3acc31b06de 0xe3255ac96708ba))) (q (q (w 0x1241834ae18636 0x220c6b6896e9653 0x2e3e4cd897d107a 0x32a269ec9f70315) (w 0x1241838a4501ca 0xc8418d8af69a7f 0x35b607082ca9aaf 0x36665e6849d15b1)) (q (w 0x2c31a84891951 0x5ec4078525167e 0xb841658d9911d6 0xc1c1c6830901c2) (w 0x21c40db81a50092 0x4fc0c5809b066e 0x6c40dc837b11da 0x29b26cccd3d0c66)))))) (q (q (q (q (q (w 0x36626d3c2cb001a 0x1241c64d998c62 0x19407982ca9b53 0xb8447580ad0026) (w 0xc241838d7f005e 0x69c0d4882b11da 0xcdc1c681b70372 0x18b447a8d99010a)) (q (w 0x6c4438863111d2 0x1241bd86330316 0x366601683089aff 0x351619b8d7f1a89) (w 0x1ebc6bfca2f15a1 0x36d60ff8c389b5b 0x6ac18382e51ad9 0x36de0fd8c389adb))) (q (q (w 0x227c36983ff1271 0x1e54458851f0bf6 0xdf419b867b0d22 0x36e626586709273) (w 0x209c22f89391632 0x1d9404b806100ca 0x22ac454889d0596 0x36640d480dd05c2)) (q (w 0x1df41418309060a 0xdf419b86390c7e 0x2141a8818b064a 0x114c2bd8b468507) (w 0x23e400d80130cc6 0x2a0c33d86910596 0x7ec3d688f31872 0xdbc4f9802f0556)))) (q (q (q (w 0x20ac184830717be 0x69c0d480b711da 0x298447b8b81036e 0x26c1bd83370506) (w 0x35b2141c18b064a 0x62c1928337022a 0x24c6c388409273 0x4540c540938ada)) (q (w 0x1a3c3e48968968f 0x339a3e4c13f154a 0x2d1c1838aa58f2a 0x1a4405b89ff03fa) (w 0xdec19b82ed1272 0x6e4141818b064a 0x36d40f949398362 0x2f7c11181f299cf))) (q (q (w 0x24e43608ce7016e 0x62c192837b0372 0xb846dc82ca83e7 0x2c646da830501ba) (w 0x27b249cc3251842 0x6f40ce8c150c4a 0x1ac3488693037e 0x28443ca825f00ba)) (q (w 0x33b4182828515d6 0x308417686a9064a 0x227a4f6c017021e 0x31d42fd8ccf11a6) (w 0x35444358aa31162 0x27b40fa83030262 0x33b408781170eca 0x22a431e88ab0d52))))) (q (q (q (q (w 0xbb41be863f113a 0x298431c877d1272 0x3514192828303e6 0xa0e0c58c21066e) (w 0xc1c6da81fd1549 0x7cc53082830612 0x351419b83251842 0x36d418441f38316)) (q (w 0x2d1c02483088507 0x17fc37848d38316 0x328c2fd8a169273 0x10f24f6c8a1038e) (w 0x15c42ba8ae30db6 0x27fc0a783c5067a 0x209c4f681bf10d6 0x22a4452809b066e))) (q (q (w 0x16f431f889d0c72 0x351445581f3115e 0xc14170863d114e 0x234c44f838d0316) (w 0x53c699433d86fa 0x6f4450886b08b6 0x227c1ff833d038a 0xe3417082cb01e6)) (q (w 0x22ac0c58337060a 0x227431c88a91a8a 0x1f5c31f837d11a6 0x19c11d805d00d6) (w 0x43c08b8765002e 0x22940c582850212 0x202219ec37d11a6 0x1ad46a882691786)))) (q (q (q (w 0xc34190831b070e 0x3514455818b0136 0xf160f9837d115e 0x149c29589d11439) (w 0x11146a6878d0a52 0x227c43583ff029e 0x27b432f80f3037e 0xc141c682e10596)) (q (w 0x209c22f83e1078a 0x1840328059012e 0x424087884b0eca 0x22640c5809b066e) (w 0x227431c88a91146 0x7cc45785bd0c7e 0x234c4538d451156 0xa04042837d0c7a))) (q (q (w 0x209a02cc33d005a 0x117c19ec8a1038a 0xa4432743c588b6 0x1ecc37986fb0e96) (w 0x15b418b83150bfe 0x22844258b371946 0xdec41381c50382 0x16f4451888f0136)) (q (w 0xc623a5c37d078a 0xb5c08d86f30eae 0x346c35a89ed051e 0x1bec4e888b10dc2) (w 0x17e42ff85fb0cf6 0x328c30687b30f62 0xde404d88a10126 0x227445588a3111e))))))))) (q (q (q (q (q (q (q (q (w 0xc22049c0b306fa 0x142a02cc18b00b2 0x14fc44f83ff029e 0x17ec45886e50a42) (w 0x1e7c37d86490bf2 0xe1c35a88011012 0x6fc4358059061a 0x26c1e2874b0126)) (q (w 0x18fc44e86391152 0x22ac0f988af0b7a 0x18f446988a71a8a 0x16f44db405986fa) (w 0x18fc4ab40939346 0xb5e0dc883908be 0x18fc41a4319836e 0xc6422d84690e97))) (q (q (w 0x18fc6c34319836e 0x351418c89811082 0x36aa18cc1b70372 0x26c0a7873d0912) (w 0x34fa3abc18b03fa 0x7f4009810b0c7e 0x1f5e0c5805903fe 0x25ca469cd831a79)) (q (w 0x62c0fe88d30eae 0x1dac00b809f1302 0x7f46a288870fae 0x6c40dc818b00b2) (w 0x42c0098d3e8eaf 0xd5433e8b0a8217 0x360c4fb48d38136 0x34fc25b809f094a)))) (q (q (q (w 0x4545258ca909ae 0xeec4f6c1ff03fa 0x15b43d689c714c6 0x27fe0c581f10136) (w 0xf446c183af0949 0x45465489ed13ee 0x7f44658017013e 0x18e45c74a1183fe)) (q (w 0x5c04f89f71b06 0x7fc0fe876712ba 0x6c40dc818b00b2 0x25da50bc63f036e) (w 0x27dc3058489169a 0x211404f81151952 0x284450b89ff0ee2 0x1640ff81fd03e6))) (q (q (w 0x6dc0d881b90316 0x1f5c31f87570632 0x1f5e55180148c17 0x25e23e4c97b0f92) (w 0x25c42fd80151546 0x1f2439e8da312da 0x4fc31c838d06a2 0x12744fb84890572)) (q (w 0x12408a8ca9060e 0x7d40f98d450136 0x6e402c81ff03fa 0x182c31f87570362) (w 0x34fa305c09f0316 0x7fc0fe860b022a 0x182e31f818b00b2 0x223452282b90fad))))) (q (q (q (q (w 0x454183810b13da 0x298c1dd83bd0742 0xc3418b87ad138e 0x2cdc2b6860d1946) (w 0x220c43d887f0b7a 0x222c43b886d1092 0x1d5c31f860b1102 0x6e40d881b50632)) (q (w 0x7d40f881f30136 0x62c02c81ff03fa 0x212c5e38b368217 0x4c40df81bb1142) (w 0x229c0f988af03ea 0xf140c5805903fe 0xdf40858d451156 0xc661b78d508263))) (q (q (w 0xe844588aa3071a 0x1ad41de8215061a 0x1bec4e88a630c9e 0x1eb43d987b1138e) (w 0x26c2b6860d1946 0x223c44c81f503e2 0x229c0f988af0b7a 0xf140c5805903fe)) (q (w 0xdf40858d451156 0x182e31c8ac4842b 0x354455187579162 0x7d4183838d05c2) (w 0x8ec03e82688f93 0x1f618d83871aa2 0x1f44ef8ae317e9 0x26c2fc87c9061a)))) (q (q (q (w 0x16f445281f503e2 0x7fc45381f3115e 0x351408588ab00b2 0x1f600b818b06fa) (w 0x12744588b09113d 0xb846a882cb1546 0xc34183838d06a2 0x1f9451789d10d6a)) (q (w 0x32a403e86490fc6 0x7f40fa809b066e 0x229c0f988af0b7a 0x22ac1e2805903fe) (w 0x62c098886b1a8a 0x42c44e82151142 0x299a03ec01306fa 0x19ec33982158c72))) (q (q (w 0x27442d189dd0af2 0x26c3f087e5138e 0x7cc45785bd03e2 0x351445581ff114e) (w 0x62c181837d0216 0x12042bb47c980b2 0x12061d783b30972 0x22a218ccaa30631)) (q (w 0xc643ab47d78c72 0xc041c687c90c92 0x22bc2de81f500fa 0x1640ff88a703e6) (w 0x351445583c50316 0x1f61be810b113a 0x143460f8527064d 0x20041de83bf0f3e)))))) (q (q (q (q (q (w 0xc340a786b513be 0x39424f8307113e 0x3440878ca90912 0x7c404d807d0eca) (w 0x16f4451888f03fa 0x7fc45381f3115e 0x3514455818b00b2 0x42c44e813110d6)) (q (w 0x2e0202cc63f06fa 0x2dc02c807d866e 0x1b2c1bd80591a8a 0x4bc05c81908217) (w 0xec07a812c8263 0x2f7c0fd822f0612 0x16ec5c48049071a 0x1ec438b89d10d6a))) (q (q (w 0x213c41589f30f72 0x2e040da81b711da 0x62c04d810b11fa 0x351447b833714c2) (w 0xdec0f9805911f6 0x42e3db83088077 0xc341c68bdf03f6 0xdec19b818b0076)) (q (w 0x33ec47c431980b2 0x168c1dd857b09b2 0x45418481f114c6 0x271c0d8803b061a) (w 0x6dc41589f30f5a 0x23b453081b50136 0x16f419b818b1702 0x16447b81f311f6)))) (q (q (q (w 0x1602193c37b1a8a 0x6245db8757810e 0x108421488e9116a 0x23d44de8637073e) (w 0x1bd40ed87dd064e 0x16f4324864f04aa 0x23bc459831911e6 0x6c443886cb11ca)) (q (w 0xc341c68bdf041e 0x7cc47d803b062a 0x29543dc871f08d2 0x27cc3d986fb0f5a) (w 0x213c04d81b71056 0x351447b8a61036a 0xdec19b8b8111da 0x6e405b403b80b2))) (q (q (w 0x164530803b0313 0xee1bd83371a8a 0x2f3202cc63b101d 0x147a0f9c1a51282) (w 0x18ec47481f31826 0x3b43a9848900b2 0x2f042f185fd0eea 0x6dc3bb8871109e)) (q (w 0x1bcc37b81b1036a 0x26c19c825905a6 0x23bc459833714c2 0xc340c5859b11ca) (w 0x3b44f1405986f6 0x21c4427818d062a 0x23bc45981b1036a 0x22c06341f391ca))))) (q (q (q (q (w 0x18ec01e88e904b3 0x52c18a86f10dd2 0x21c4427882b028e 0xa1c0d881b5036e) (w 0x22cc19b8a610076 0x7cc1bd88e511de 0xcdc53085fd0bfe 0xdec3dc871f0e22)) (q (w 0x17242e386ad00b2 0xa1c3d986fb0c9a 0x1ebc3d68a550076 0x2f042b2809b0ace) (w 0xe24370414786f6 0xe8447e867b0bf2 0x19343d889d10d66 0x26c2b387b30df6))) (q (q (w 0x2394459803b050e 0x17242e3814706f6 0xd4c075872c828f 0x2fdc2e641f3855e) (w 0x1c4010876c8633 0x31c07680e90852 0x86c097812d0192 0x4a2064c1f30632)) (q (w 0x1bb401e80c70042 0x19940c680d50296 0xc643e582af05aa 0x32410c80590b9a) (w 0x23bc45982870136 0x23e433d859b11ca 0x20ac12681b110e2 0x213c01d8af7053a)))) (q (q (q (w 0x1a4457581fb036a 0x62c2dd8c350d82 0x23ec3d58643016e 0x861bd833714c2) (w 0x31c08a80851ad9 0xa74415802107be 0x1a4457581fb15ee 0x1eac36080b7186a)) (q (w 0x1bec326814711f6 0x1c5c38f8a551506 0x1ecc3d78a190e22 0x26c2b387b90f5a) (w 0xcdc530803b050e 0x190c2dd818b06f6 0x11a461140218aca 0xaa410e810a80b3))) (q (q (w 0xec19b86431aae 0x2da064c37b0316 0x32413182650bc2 0x159402c8021036e) (w 0xdec19b8a610076 0xcdc5308c1b0c86 0x861bd88d906f6 0xec14380590c9d)) (q (w 0x841bd833714c2 0x26c47b80591942 0x18bc1bd833714c2 0x1b02010c37b11da) (w 0x6e401040598b9e 0x642010c33714c2 0x196436040c9952a 0x23e446988fb0217))))))) (q (q (q (q (q (q (w 0x2c2c33d8d0d0572 0x8404d88fd06aa 0x6c4438807d11da 0xa7c6ab82a515ee) (w 0xcdc530803b0316 0x444104407d86f6 0x195437082e5060e 0x355c1528af70042)) (q (w 0xec1c4818b053e 0x1f41bd833714c2 0x4e41928b8880fb 0x841bd818b061a) (w 0x340888ce2828f 0x1a44575821d14da 0x16f447d8c350d82 0x1ecc37d864f0b76))) (q (q (w 0x20ac234814713e6 0x26c47680b7036e 0x298401d82870316 0x23dc01088f3066e) (w 0x3222010c37b00fa 0x6e4010407d902e 0x742010c33714c2 0x31820a3cd0b03fa)) (q (w 0xa643a5414b8a4a 0x8401d846908b6 0x7cc16b802083e7 0x7ce010803b0532) (w 0x86641c845f12ad 0x209c22f863f1139 0xec1be81f30532 0x18fc01041f38042)))) (q (q (q (w 0x1b0417283068437 0x1b041728d9e855f 0x18f445385bd115e 0x1ecc37d864f0b76) (w 0x7cc143809b13e6 0x354418d8299104e 0xec01082950526 0x22ba16ac18b06fa)) (q (w 0xb5e2dd85bd0d82 0x13fa193c63d0041 0x16f4457833989ea 0x22840c58327114e) (w 0xd4e2dd837d05aa 0x7c410a82b90609 0x354418d85a50b42 0xec01082950526))) (q (q (w 0x367a1aac18b06fa 0xa4c6a8831b0572 0xec01082950316 0x18243a8439f86fa) (w 0x1d145dc80770a52 0x1ce443586670de6 0xc140e481bf0556 0x2c440f88213113e)) (q (w 0x19fc54d85a306de 0xef41cf88ad042a 0x277435a867b06aa 0xde404d837b115e) (w 0xb34451888f1132 0xa541498d510636 0x1fac16a88a10316 0x1f944e88a83138e))))) (q (q (q (q (w 0x193c3f08a55176e 0xa64413828706a6 0x86c44e80210076 0x5ca03bc1f306fa) (w 0x30541f38be9159e 0x2c6462685dd0d3e 0xc6c5bf84f509fe 0x62c19b859b00ee)) (q (w 0xa541498d510c86 0xdf416a88a10042 0x13d458c40778076 0x8403b8d5882e7) (w 0x15cc371407786fa 0x1ccc182421386de 0x84c54d88ad0572 0x271c4e886af0cf6))) (q (q (w 0x16f432787e10fca 0xa1c04d8327114e 0xa4c6a8831b03e6 0x62c01d8021052a) (w 0x84e1be88af00ee 0x84c10ac2d51141 0x424425421386fa 0x209c04d89f28437)) (q (w 0xec14c837d1142 0x15d410a409b8042 0xc140ff8aef09fe 0x354418d821300ee) (w 0xec01082950526 0x26a10ac18b06fa 0x16ec2ba864f0abe 0x85417286c11632)))) (q (q (q (w 0xc6c0f982870426 0x8414a82931aa2 0x1dc0c5837d0076 0x267c2de89b280ef) (w 0x5400c87668137 0xc6c14a82931a72 0x643b841f39312 0x84e4ca800f002a)) (q (w 0x894149831b064a 0xb5637d8bfa842b 0xc22193c1151495 0x8401d818b04fa) (w 0x62c08a80770092 0xffc2f5407780ee 0x2d1c1c5830886a7 0x8401d818b04fa))) (q (q (w 0xec0108077156e 0x139c4eb402186fa 0x1de25d84d48077 0x296a0c5c6311139) (w 0x1b521aac1a307fe 0xfcc02343799442 0xe7e22e89d886f7 0x313a1f9c29f09ed)) (q (w 0x308427f86c10982 0x2c41528d290bae 0xc945398a4d0582 0x18cc530848f07e6) (w 0xf2c2658b1c8843 0x13fc36084c10d4a 0x30841ae83250e06 0x5541c18af68853)))))) (q (q (q (q (q (w 0x178606d834a8b4b 0x10a4152862f14d9 0xc1c182803318fa 0x123c53083250842) (w 0xe0c3b244218c66 0x29c41228c5d0853 0x178e247831b14c2 0x7a453888210695)) (q (w 0x10a4532460986ba 0x29b42f186088853 0x1784182803303ca 0xd74247831b060e) (w 0x178e3198a61149a 0xe32356c53f0c21 0x19f44eb830d192e 0x23b447e8b1709ce))) (q (q (w 0x23e442788fb11d6 0xc344eb46a18d42 0xe3454d84e70a46 0x212c457889f1142) (w 0xe0c0aa88ad1162 0x10843198a610d42 0x183c30841558bc6 0x1a861528abe8c1f)) (q (w 0xc1a396c4e71995 0xa942d247338212 0x16962f18633053e 0x86a39cc7990611) (w 0x22b454d8b0b09ce 0x22c4457886b1142 0x1d161c18d508437 0x178c319848f1aae)))) (q (q (q (w 0x1b845c681548e97 0x276c3d6867b0f3e 0x298422b86530ada 0x4e41868633091e) (w 0x55222bc3cb070e 0x6f45c6855b1576 0xe7c400882b0f3e 0x16ec1d683af0d6a)) (q (w 0xc34247865d0bbe 0x115c1e581eb070e 0x23b409c884f09ce 0x23d431888e907fe) (w 0x29842d2874b0c5a 0x18cc1c188fb11d6 0xb040aa439f8842 0xe7c130861d0692))) (q (q (w 0x1d2c1c38139091e 0x34ba1cfc63314c2 0x187430f8b0315c6 0x239c2268af904c2) (w 0x333222bc38303d6 0x2cc437087a30cf6 0xfbc2bb85210ac2 0x19742ef85bb075a)) (q (w 0x11344388af908ae 0x18c4474839f037e 0x239c47d88f511d6 0x10843198a610706) (w 0xe1c186862d0b4a 0x5d21cfc74b03d6 0xd2c1a48891047a 0xf2c1608b1d08af))))) (q (q (q (q (w 0x359a2b0c6e11582 0x8c43ea461f8582 0x194e1a58349027e 0x13543a8c5750cb9) (w 0x122432982ff1b26 0x299c4568a9b1682 0x227445383ff0c3e 0x22a41e586310c5e)) (q (w 0x29842b088b10a56 0x1586435889f091e 0x1e7c28583ff0315 0x22b454d86d11026) (w 0x2c0c1a4813f0582 0x98430e88b10a56 0x6fc43585610bf2 0x16942f1848f14c2))) (q (q (w 0x22a4319874b070e 0xe7c44f84210c5a 0xb0422b86748ac3 0x122409f8b3e88af) (w 0x55416086750696 0x29844eb867b18de 0x1b920aac633091e 0x148429188b10c3a)) (q (w 0x2284273889f02aa 0x15844258421115e 0x4e41c3874b073e 0x1d1457b4155861a) (w 0x29840aa8c71073f 0x5562d285e30c66 0x204c3cf8805100d 0x14ac1c1867d0daa)))) (q (q (q (w 0x33640fd877a8ac3 0x1b143a2cc190ca7 0x23f4438856111f2 0xe0c47d88f511d6) (w 0xb043a245618642 0x17ac09f8ad28e8b 0x198c1ff82ab0a16 0x229c3188a67113a)) (q (w 0x1d4e45688a903f6 0x198c533862f114d 0x2a0c24783050556 0x22b454d86d51026) (w 0x22c4435889f0a56 0x1e7c53b8a830ea6 0x22b454d86d51026 0x22c4435852b0e8a))) (q (q (w 0xd446638561113e 0x554190838d0e06 0x18cc2478a610c5a 0x5562d285e30842) (w 0x2a0c2b0ccb70cc5 0x22b454d848f1026 0xc5407582dc8ea7 0x2341f0876303b6)) (q (w 0xc1431882ab113a 0x212c41385610ff2 0x14dc45081c3038a 0x1b5430186010a6a) (w 0x2a6c53387530da6 0x22c443588ad114e 0x228c44988a9115e 0x10842478899111e)))))))) (q (q (q (q (w 0x331c1a88a610e06 0x158631985a5071a 0x113428c84cb1a55 0x1b54290853511da) (w 0xd043318a831026 0xd4418283090556 0x19f42bd88f911ce 0x23f443888f911e6)) (q (w 0x15841c188fb11ea 0x1c0c0aa8421091e 0x16941c68cc714c2 0x18bc10781e70c66) (w 0x122438088128ac3 0x17e43148c670da6 0x5c44e085188e03 0x1224183879909a2))) (q (q (w 0x198c33083bb0556 0x239c4e38a830b4e 0x23b42268af88ea7 0x1d4c40986d50a6a) (w 0x19f42bd87010cba 0x23f443888f911e6 0x1d4e47388fb11ea 0x11d457c84971645)) (q (w 0x14d451488a10eef 0x55440986d50a42 0x86a3d1c38303ce 0x122418384d10aea) (w 0x198c33083bb0556 0x1e8c4e38a830b4e 0x2a6c53387010cba 0x22c443588ad114e)))) (q (w 0x7ec31887530706 0x123c2b081f10446 0x31c438181550842 0xe34663835114c2) (w 0x15860f386330b4a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(16,59),(19,125730867955240634914242567),(20,86809606414369550256208674119389989349321659431485828642195619864),(24,109412078534791),(29,4464634536726974890009),(36,1515679),(38,16617053857906804222867419894030376966),(43,124824321182498850242396171),(44,1121530463808970936),(59,134704671662230),(62,2535600817009057893944520178597948),(65,111611974123661),(70,927828394320977935),(73,9298276032309361516649),(77,9150675058121249792105),(83,12987196947361572855838),(87,927837191354318991),(88,1026919683100868776),(91,1135039062526509102),(95,326708461183156486510954936972328768348177),(100,25942769225118331704216396750799578304220217090054),(102,116009685147786),(115,1139544862318100657),(120,101167352037529),(121,133605361270938),(127,842274297670213779),(130,100616656593031),(133,1121530463808585905),(152,386607293668238145668766643469147292467217),(156,1515673),(157,945870284850282631),(163,58639691477383589835980938),(165,3579078226249221644314),(170,16175022238),(172,614091407762758543865824854162),(174,707150362641645626),(176,1121498023584841758),(179,433326770931858273692006203418),(185,136905574064311),(187,842273746303697030),(188,8412728724089973891266),(196,1135039059170943022),(197,132501754986526),(202,576948975380726482214858539163),(215,783713756135899270),(217,1094498417932353582),(228,10846928735012546469894),(230,480499473734255572127530993747382554083357),(232,873790146729820294),(233,873792345753075846),(234,873796743799586950),(235,124804368777350),(237,14905419600110310195234),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(247,107214464712872),(249,8486335540454650929254),(256,1860030631871332366),(258,70126220951342822276407470),(259,73146948904731627220058258),(260,8486326532155951661190),(261,1035927981128999046),(262,1035927981531652230),(265,1116991675178483832),(266,833266548257185912),(268,8265069165717538734161),(269,41875712504037241222977519092970782750),(276,8597218685024296616130),(277,131957033476281),(282,10994520702001000833034),(283,10994736881380318609451),(291,1053944579064430763),(292,1053937981860438154),(293,1053944578930204810),(300,82209907568657337390530567),(301,130870204740245898366631948),(321,75264635363083714307678358),(324,13577348635934796931113),(331,788223404620783751),(343,9187523484988258820246),(344,100067302817846),(345,65893320073950822701056135),(346,34458075586179676921987090),(355,837769598330101906),(356,1089971177462849682),(357,1089973376486105234),(359,100067303047222),(362,1914160141344309296),(363,73751264109942375350853662),(365,16175153379),(366,130870499888155476302905364),(372,13577366650333239574576),(380,4169432588351825379376),(396,2434149150677748454006948261855266),(403,13087727775),(405,12483739806),(407,837768498281513018),(412,136904768757943),(413,6715412076177025261622),(414,86867861291024),(425,13355924648408021327914),(426,264946674421302464850402918414),(444,1562817797959680060),(445,1049431082355728518),(450,1751932144508583966),(457,9335174029561080512725),(463,810743601982406814),(464,2535600817311215543840439949131810),(465,65592010785092072462811186),(466,1089987120784113843),(480,30226244894692669781499910),(481,1468229558448218118),(482,711630868967972894),(483,93547158688907147978818045741793365900804588872990754),(485,1974499),(488,1035941177416278150),(493,34714767393885933500583382057903757640672481845282),(496,36573806428446221117038606),(505,1121528810917257389),(510,131953610571888),(514,12175256455500821782538),(518,41377191158391808633017165760514711582),(521,981897982156300426),(522,1053955576194228362),(523,1053962173263995018),(524,1053962173398212746),(528,16712081566),(530,1716535694394368915455423267018839577493317355556737024017),(532,783713206380085382),(533,170157800514327138535910292746713447022621),(549,1670892643272114214),(550,123709353738286),(552,1139547611231781052),(553,4178656753193337445729113929236614),(555,332155970161831553097925803421914123976860),(556,12416630958),(560,12483739801),(562,13577348635934058946608),(565,990912328639144093),(566,8892357580805304344770),(567,8486326530506415587462),(568,73753441132041179422449815),(569,35063091988392191936053318),(571,1053937981860438159),(574,1058448728716075162),(576,72543851184605551442641040),(577,1080987069898670224),(578,8265100726655300206736),(583,12215238814),(585,8634062630277010899082),(586,194620672491619),(589,1094498968963555482),(593,601707171482019217629267410998),(594,1089990970819895442),(595,9298248963432396005392),(601,986391685037899935),(602,1121523863249158325),(629,13577348635934797389872),(630,153825742750172190511994113535416440274950),(632,1026940025743884441),(633,9335079445721964552386),(635,1121499123834814637),(637,67705712620638843091812430),(639,136904768684215),(651,1715928639545819174),(662,8855234388183685062800),(665,819742550939803702),(672,9335079443522806939842),(673,8412710713539151020189),(675,136904768422005),(677,128657960812599),(678,8412728729037172129949),(679,828762948696940713),(680,819754099772031030),(686,1135030266232520860),(687,3023201),(688,8929309627840829137054),(695,113811667730478),(702,1139531114798727325),(703,130307833077937),(704,14942159955973048975366),(706,1094490172065071282),(707,16242229475),(708,16242262243),(709,125903880405126),(711,2454431560583041301546289728946210),(722,16174686366),(726,12765709898993713258522),(737,34155069318466083049578510),(738,1121529362753642697),(742,13282196222757367775272),(749,1090000867967713355),(750,1080992019110232232),(751,74962293209714411527602344),(752,846779546229465235),(753,16174719134),(772,8633918500243850543278),(773,6457072063266528534558),(774,4464634540575601393744),(775,1139543212648267963),(776,139104060407995),(780,119858982666330),(783,76171477315281164759933111),(785,1135039063399416012),(786,1135039063399415980),(787,1080994218401956012),(788,1135037413930401964),(789,1135039063399170220),(803,13577366650331427610672),(808,136901480038566),(809,5111781311830583937523975525310631),(813,15089733908562725388294),(823,8929205985121787617370),(833,1085490665162940462),(838,13724918087124272185396),(839,1135030266030686301),(848,132503769112745),(849,1117027414004367540),(850,1135041812513849524),(851,1135043461982617780),(854,1139540463198101691),(862,133605830836371),(866,98417968562207),(884,14351864145614343323654),(885,837769597994287247),(886,14499438098204019736582),(887,14647012050793696149510),(888,14315123789751604543522),(889,14499591230488700059682),(890,14647165183078376472610),(891,15089887040847405711394),(892,37783396497491139636985912),(893,3481969),(894,235851754471504),(895,1121515068565561528),(897,139100771778736),(898,129359047465727611898249228),(899,3350797),(901,6715263404610951700495),(902,128106997809320),(903,3514641),(904,3547409),(906,3514649),(907,3547417),(910,3514653),(911,3547421),(912,3023135),(914,2941215),(916,3547423),(917,126034796609696959604080660),(918,37783396461465089517789209),(919,1783457341900177438),(920,1801471740409659422),(921,101167352135833),(922,990912328437547147),(923,1697925785505693725),(924,6789226073525576613934),(926,3579078226249758515226),(928,163425616307353245215308726278),(929,3350827),(930,5111781311830583955540573393682601),(931,10847005300604660940839),(932,3547439),(933,1085469226565959838),(934,1094478076094881962),(935,128452353245149422426865676),(936,8892393620598513410224),(938,3547447),(939,1002755310541218761608228102150),(940,139100503318704),(942,154695908942040670056164735454049429049322831961492369447328096273),(944,3187043),(945,14942313105852063088706),(946,711649014735487006),(947,1035908187906162790),(948,8929034874177625145458),(949,1080944184179867760),(950,2028448957264014187361744988487686),(951,702641815480746012),(952,1116972981198831736),(953,1053922586415644778),(954,15052993570294320398402),(955,4888640139335511873919301178736834),(957,15705358563),(958,1859759),(959,2028463814962558657141726528421898),(961,136355885244595),(962,136355885326525),(963,8486321992267675230262),(964,846779545692659851),(967,3481935),(968,3514703),(969,100067236249616),(970,134704335896755),(972,824254399454986286),(973,2842959),(974,76473265980763713637466300),(975,3383643),(976,3416411),(979,133605831188693),(980,9298167934925336166493),(986,1094473127419953198),(989,837771247530205330),(990,7490215850328657715346),(991,6899902026121131114550),(992,75264118786709951224545474),(993,1873554626503786534),(994,3449191),(995,3481959),(998,1026942225639629000),(999,3121521),(1000,3416427),(1003,96217871499294),(1005,3579082725451138416654),(1007,118761350127763),(1011,4169450606599229636687),(1012,977397129965658290),(1015,76171514204269013838266580),(1016,1616856045618741298),(1017,4442229023492381101045572880973866),(1021,113261912899662),(1023,8929066404873044705419),(1026,104576695564619044209549341),(1032,133605831123122),(1034,130307229155533),(1040,1053937981860438171),(1044,1035943925054292115),(1049,73450877460088965743984778),(1062,684627416971264024),(1066,118761350373583),(1071,9298212923638247186507),(1079,8633918497494601515146),(1084,123157517549664),(1096,1053958323832209555),(1101,1085467577835462710),(1114,4169401058206027431950),(1116,819735405792378934),(1118,837749804301860922),(1119,9335151511563211866284),(1120,626470202364397343411522625708),(1121,927821796849270862),(1123,878300895263449260),(1125,1008886590141939808),(1126,34156139369251542462447686),(1127,309519165923766794971609792538),(1130,20106865608529699711243525526577840162),(1133,102816283967645),(1135,1135006073687965820),(1178,6936818044362321772691),(1180,960675626661731354803788120098),(1183,616559428347343398083389521968),(1186,100617260753031),(1189,37783212016548399215509552),(1196,819742003399049350),(1244,133605361385670),(1245,8264925050529462878257),(1247,1022603758613384357447966777418),(1248,1026942225639678146),(1249,14497235015),(1250,13208841649751252066402),(1251,3383655),(1252,9150621011627119288416),(1253,819754099772031134),(1254,9150666047626010296409),(1255,6420237140058287759494),(1256,3449209),(1257,3088753),(1258,9150593986187708997784),(1259,4464634536726975152184),(1261,4464634536726706651192),(1262,13872496542763753201752),(1264,29319845686895725909368849),(1265,2028448957264014187371642338213922),(1266,73450729886136376067539078),(1267,133605428519114),(1268,1026940026280878283),(1269,3023183),(1271,133605830647955),(1272,3023121),(1273,1585329197751664657),(1274,8965991420966902775942),(1275,100615985512590),(1276,1135043461982617785),(1277,14027399318),(1278,3023207),(1280,1670904189016703036),(1281,309521583996834513706558095408),(1282,127008089890966),(1283,837771247731761298),(1284,133602609111123),(1285,136904768422041),(1286,103914385932346),(1287,3121505),(1289,76168193357941247314985006),(1290,3121523),(1292,3514721),(1293,819754100107386934),(1294,511805285337479959051515661745160391819330),(1295,2892123),(1296,3121499),(1297,1134987379708313724),(1298,9335079445721964413122),(1299,1657454966879428688),(1300,14765744323),(1301,16980418780),(1302,1117027414004408500),(1303,3416445),(1304,9187573042176412975271),(1305,1135006074023149614),(1306,14315123807345938333762),(1307,16980418748),(1308,5132066197314388150353245138157755),(1309,1139547611231617208),(1310,102816686686381),(1311,133606032556210),(1312,139100771729562),(1313,32342344757422828875538449),(1314,824241204979908742),(1315,842260551895662682),(1316,842269348257251467),(1317,1597590),(1319,309519165923789313520106438673),(1320,8412728729038447386818),(1321,279807093823638639888784769041),(1322,3383631),(1323,1094478076094660755),(1324,1589814654229069838),(1326,136904768757944),(1327,4422065477593258662771390460035211),(1328,12483674270),(1329,13208413754460270542886),(1330,783706608773414958),(1331,8929278060856559296542),(1332,8265123215508995563547),(1333,16309330130),(1334,1035923583082487942),(1335,846779546565255338),(1336,102816619602090),(1337,16711983288),(1338,123157517418592),(1339,3383659),(1340,309521584070648513799190675530),(1341,1116994424628682904),(1342,96217939001479),(1343,3449203),(1344,1135028616763613340),(1345,3383667),(1346,3039601),(1347,37783212025546802511446066),(1348,36574286124867379909812249),(1349,75264598406563314047271062),(1350,102816753819802),(1351,37783396497499936803749944),(1352,131953610440816),(1353,3122240455364105195389349438561857214248787978),(1354,16616688715103144019930474951534026758),(1355,9187573047675716051094),(1356,13872496542762679066649),(1357,9298275992726473170974),(1358,41875732786451682386022610691887317136),(1359,5111781311525548190163159725883417),(1360,1697920838911410226),(1361,139100570378413),(1363,76169189653278356785127580),(1364,623994624443480996675914637468),(1365,9298244482926741102748),(1366,990912328639144095),(1367,87421510336535),(1368,14020088509751603503133),(1369,13577312602189237444625),(1370,9298086833846011830353),(1372,3481963),(1373,76473708765686722736128212),(1374,134706416558269),(1376,9150688575525389566132),(1377,14698438810),(1379,12765709898993713274909),(1380,932332543839166510),(1381,139104597278907),(1382,6752292044734167334958),(1383,133055739748507),(1384,14020088508102268911676),(1386,8412728729038447247554),(1387,824254950486122638),(1388,14094229639),(1389,8412710712439907877058),(1390,936862535503896711),(1391,118758464209031),(1392,103366375415984),(1393,1026944424662892738),(1394,115462613680263),(1395,9187505493132019597506),(1396,100615380688935),(1397,8929061902373466046630),(1398,874060931337305936670510252112),(1399,1049465171041706152),(1400,75264635363109006095352008),(1401,25577393810342749760629556947743772732714110763015),(1402,127005270589486),(1403,810743601982406702),(1404,8892357587952331268290),(1405,9298280542513307254996),(1406,1094477526070509718),(1407,136905573728361),(1408,1094477526070542490),(1409,102815948423322),(1410,20771641895409547508742027653908070434),(1411,9335169527061367455961),(1413,4612208489316382900253),(1414,133605361385622),(1415,6715425588081727996062),(1417,136905573867689),(1418,136905573990569),(1420,136905573990583),(1421,120410617782426),(1422,1094498968359362743),(1423,84629271881429188815798289),(1424,1094475876803010707),(1425,8634067138824709456076),(1426,1121529913046163637),(1427,986391685037965471),(1428,100617260621974),(1429,29319845722925073020043278),(1430,34155733486843123370377230),(1431,13356005721448725102666),(1432,104576031414278396255133725),(1433,851283146125410358),(1434,134702725243050),(1435,36574175471427284195803161),(1436,127007687565462),(1437,12765709902292852490266),(1438,3579082731499056414794),(1441,1099011914909311159),(1442,13577312604388663763017),(1444,1589814654229102662),(1445,3579064711052628934726),(1447,13577312604388730871887),(1448,8966176068551893532811),(1449,1585333595798208537),(1450,1035925232752582790),(1451,123709823844433),(1452,932332544376094859),(1453,139100905914526),(1454,36574175493945280184918033),(1455,12483674167),(1456,1121530463808585897),(1457,1080992019110232231),(1458,34156139369264188121284678),(1459,837769598330044584),(1460,1697919189174255696),(1461,309519165923820841466545766479),(1462,3514715),(1463,14497235079),(1464,4169450602750334599185),(1465,132503769120937),(1466,623996742240588306150480822446),(1467,8486475166888452751554),(1468,1878135743177392220),(1469,1121523865061089449),(1470,75264635363109006095425736),(1471,136904298954960),(1473,8486331036855090659496),(1474,12987016787981905887311),(1475,13208413754460270772294),(1476,5030631862445970800566977033601070),(1477,103366643761299),(1480,113810057510942),(1481,123706735443984),(1482,1715933587683737680),(1483,1292601820317450300),(1484,100617260703910),(1485,950360688727310483),(1486,1121529913046130869),(1487,37783212016548400826384464),(1488,1878051077896093722),(1489,986403780672577675),(1490,12322785372643577290769),(1491,9298276039463033012434),(1492,12349472829),(1493,128105722544297),(1494,3039567),(1495,127008090243279),(1496,5111783787408652626005325860470984),(1497,1670897591410032720),(1498,1612380482799722594),(1499,12322888955985366491143),(1500,2332724719933924086383570313297926),(1501,7969939295830436675730),(1502,133055538405577),(1503,1139547610761617589),(1506,164715443065075300034506988143020549177378),(1508,2535581007851665260734022372622370),(1509,1666430276203339874),(1511,13577366650333239771216),(1512,599232500292505204447992463560),(1513,287236849347498364010905354266),(1514,8929066404872709161106),(1515,14094033031),(1516,1522279351784644626),(1517,9335169527061300076717),(1518,12766119727110164136007),(1520,12766097217358431739983),(1521,100957333674368742474727496),(1522,9335079443521531822237),(1523,114852565094406983399596124),(1524,1089990971088339142),(1525,15503638686),(1526,139104530219221),(1527,133605831155925),(1528,1139544311555596466),(1529,1585329197751664719),(1532,209463475404888),(1534,1058466873409495179),(1535,534854176828931903333271257224),(1536,139100771664026),(1537,986391685037965469),(1538,127008089751687),(1539,1089975025887764626),(1540,9335115471767922434203),(1541,846779545692643467),(1542,1058449279075721355),(1543,70729097265498520244568235),(1544,129205167038618),(1546,136903292166328),(1547,120960977158219),(1548,1094477526137757862),(1550,8929264565456209174663),(1551,12765561280206010277917),(1552,136901815623856),(1554,1589839395187032124),(1555,4612172460518827057181),(1556,8929061901822569136274),(1557,8412701700842472407194),(1558,1121521666105114818),(1559,127008090022023),(1560,972886384183664778),(1561,76171514204260216671240372),(1562,1139547610493149365),(1563,10883876259756947619846),(1564,9187577558973266985127),(1565,1139547609687875765),(1566,8929070911221921120426),(1567,626471715514145429128184512692),(1568,16242270435),(1569,5111783787408652626005325860470993),(1570,2028384577127457100133599765872650),(1571,1135041812513890484),(1572,1585329197751697487),(1573,8117553796213009563823),(1575,1135041812513849533),(1576,1121523315305275561),(1577,136904768684201),(1578,95664625795118),(1579,1121521663957368967),(1580,209470991638620),(1581,56524034381554891686461486),(1583,70126220951343371092680873),(1585,1860037229746470986),(1586,8265082710607321956496),(1587,130306826453197),(1588,9335174030110970224686),(1589,1094478076094898330),(1590,111225787599529900205940815),(1591,1139544862318100653),(1592,102816686669997),(1593,73450729886136926427529384),(1594,5111783787408652626005323712725159),(1595,1080992019110232241),(1596,11252964273515818975266),(1597,1080994218401956011),(1599,1139544861915447469),(1600,1585329197751697425),(1601,8929206030203710750855),(1602,873796744135131270),(1603,1117027411990913211),(1604,14020088512500852293692),(1605,13288783955),(1606,12064621030353373036610),(1607,8265136760399987286172),(1608,8966135548799832473746),(1609,133605159788691),(1610,136905506963669),(1612,851282596369686674),(1613,133604757094517),(1614,1094477525197996179),(1615,1035943376841785487),(1617,4169450606599229603919),(1618,113811131252782),(1619,1089990971155439762),(1620,1035943376841785478),(1621,84628054112583101765001223),(1622,1080994218402029740),(1623,1589832797848731696),(1624,4169432588351825117201),(1625,73449401725068866288173190),(1626,1094495120471482569),(1627,101167352037427),(1628,1139547609419415733),(1629,9150427333757626589336),(1630,1139544311153000629),(1631,170161290326087664951897333753144326504473),(1632,1139544858761240749),(1633,12617973809),(1634,12348530737),(1635,12685000861),(1636,76171514204269013099806900),(1637,4612172460519363936285),(1639,133605831172274),(1640,133605831172277),(1641,8966135553747634798738),(1642,1053963822531436699),(1643,12322906976431257542726),(1644,9298276039463032750258),(1645,299615645461932318729022152721),(1646,981872140075745370),(1647,108207347069409139836108830),(1648,8523422699330777702594),(1650,599232499111764944048062873734),(1652,76473561110659443088392348),(1653,136905573990581),(1654,15369437304),(1655,1139540460714762419),(1656,132503702012077),(1657,15638012054),(1658,8670992152169989972178),(1659,136905573990589),(1660,73146875063697291298881671),(1662,76473708734147778764562586),(1663,36574175471427282584936465),(1664,136905372663977),(1665,76171514204269012764262580),(1666,115462613680271),(1667,788215157008523398),(1668,120410080493661),(1669,7158165463547197513866),(1670,5111736728760132059917142681968796),(1671,14020088509751939129404),(1672,85837127803408787347546131),(1673,13651113095330943262770),(1674,9335174031210079281335),(1675,9335174031210683580598),(1676,139104597409979),(1677,13577312602188029493265),(1678,842274297401966763),(1679,12215107631),(1680,842274297401966747),(1681,1058469622188712090),(1682,8707921672961711890605),(1683,134156727894235),(1684,1139547607473193129),(1686,1585335794821431325),(1687,623989789920938291659305222299),(1688,12322934001327489499150),(1689,3579078221851175133210),(1690,139100771164253),(1691,579413066993516285054074077322),(1692,1026919682966675591),(1693,68915929865480813361356946),(1696,100067303014454),(1697,986391134678106271),(1699,119859251167322),(1700,12322906976431257542670),(1701,1080981022584717456),(1702,27808651518889292021841934),(1703,3772961493101612096324547733757966),(1704,810742502202261534),(1705,3039585),(1706,1661872248267030542),(1707,833266548055834670),(1708,96217871466526),(1709,309519165923762284772831928334),(1710,76473487157030168680571050),(1711,36574286205938771480215602),(1712,343045836670722195707286127110155525357598),(1713,2810231494007347251113360051500642484517011486),(1714,309521584107542001946609549368),(1715,9298276039463032791218),(1716,309519165923789312969746645018),(1717,32342344752912628822786065),(1718,606663766124940578133015445646),(1719,8929278100442668883998),(1720,170157800514327138535910292742315400511517),(1721,12765628834750780792858),(1722,8302025739447133208606),(1723,102816753819818),(1724,986391134476787871),(1725,9335151508261589835914),(1726,9335106460720444039306),(1727,15385147569556775731260),(1728,136126905203972540194394063128540955680777),(1730,16617053857904990317674203731435069449),(1731,1080977166776803345),(1732,7261830578286269596016752739024902),(1733,4746593926611233867846538387791930),(1734,8264857502583775559738),(1735,1121515066954801302),(1736,8264979100320718872634),(1737,1117020816128934038),(1738,1035943374761410694),(1739,102265252479034),(1740,828762947891355783),(1741,4169450602750334590993),(1742,1103483076057931942),(1744,1099011912761753775),(1746,886438216774206814311554531358),(1747,599232499111751435999570624679),(1748,12617908383),(1750,13023964328121953124412),(1751,9150287705671201398812),(1752,9150566928848098377817),(1753,8929206008213478195335),(1754,75264635363083714307678375),(1755,75264635363083714307629223),(1756,1099011914909556887),(1758,309521584070576447957271765017),(1759,2535600817008393658009086796701713),(1760,1585320401054588945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1864935 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c06453838311e5 0x1d4e458838311f9 0x1d122b0c62d0ac1 0x108424785610c5a) (w 0x169453087030bc6 0x2984638839f0c66 0xe7e2d285e30c66 0x187c58e850f0dc9)) (q (w 0xd2c1a482610796 0x6f443545618582 0x275c22e8535104e 0xc343a98a9b13b6) (w 0x4e442588af09ce 0xc843a58561115a 0x10840aa839f070e 0x1e8e3198a61091e))) (q (q (w 0x1eae30e8ac118dd 0x15843d587a30315 0xe1c53081550bc6 0x18cc24783210e96) (w 0x163a0c5c39f0842 0x1b4c1fc84e106ae 0x200440985e50d66 0x198c3fa8a831572)) (q (w 0x35844568a671536 0x9841a482ab0582 0x223c44c824d0bf2 0x19722b0c8a9115e) (w 0x358404085bb08ea 0x2c0c1a4826902e2 0x22743a98561038a 0x18bc31687010c62)))) (q (q (q (w 0x22840df886b0b4a 0x1d2c09c884b0316 0xe7c18683870642 0x2984247842102aa) (w 0x1054615458f8c66 0x16ec32e847b08ea 0x1dda23acd61068a 0xfbc0ca447b8ae6)) (q (w 0x4423d865d0bbe 0x11d41a5816f0852 0x1d4c2b0858f047a 0x4e442581eb061a) (w 0x108431681bf10d6 0x18c444e862f0e02 0xe7c1c383210e96 0x298424785a502aa))) (q (q (w 0xe0c0c588a10c66 0x187429f86e488eb 0xe0c0c588a108ea 0xc843a5838702aa) (w 0x62e319848f073e 0x2a0c33084890451 0x15ec33e86b11002 0x14fc3a9861f11f2)) (q (w 0x23d42dd83ef0aee 0x1dec380865d0bbe 0x18bc3188af90c5a 0x29840aa85a5089a) (w 0xc843a581eb061a 0x23ec473848f073e 0x11d621086330316 0xb6a23dcc9b13ad))))) (q (q (q (q (w 0xb041a48d67047e 0x21c40de868285b7 0x19f44ed89d70a6a 0x29843a982db11f2) (w 0xc843a58387061a 0x11d447684e7091e 0x62c427842111f6 0xb6e1cf81390c66)) (q (w 0x31bc290867b13ad 0x23b427382db0dca 0x1d2c1c3830d08ea 0x108447d848f0642) (w 0x4e4319818b109e 0x14d44eb42db873e 0x1543a0447589ce 0x68c2f385e501ee))) (q (q (w 0x1fe43fa87291572 0x23a42bd808f0cc6 0x20ac31786310e02 0x7c23a88ed038a) (w 0x1b1421488710cfa 0x4fc0b181710556 0xd245c588f50ea6 0x984309861d1606)) (q (w 0x23ec42782db0bf2 0x9340c5889311ca 0x4e41c383210e96 0x10840aa839f061a) (w 0x843198a61091e 0x20541d18c6682ab 0x117c5b486b08317 0x18dc38088e90b7a)))) (q (q (q (w 0x23dc0c586230c6a 0x136c35942db8bf2 0x1b4440c84d513a2 0xb6c47584a50a56) (w 0xd245c582ab05fe 0xd7c226875302aa 0x20ac0df887114c2 0x9842fc865f038a)) (q (w 0x353216dc48f1aae 0x23d422f83ff011e 0xe7e31d863511d2 0x2f9c1fa8d2511e9) (w 0x200c3cf8a2f0a16 0x1c042de86b11002 0x14ac0a2839f0b0e 0x108653088930cbe))) (q (q (w 0x2042c384070bed 0x304413481710c6a 0x2e922b0c35f047e 0x18ec1dd88e908be) (w 0x16ec2de88f3040a 0x274435986b109b6 0x816409881914aa 0x1acc35884e91789)) (q (w 0x31408f84248b1f 0x117c04781a30186 0x192c1ef8d808187 0x15dc26d8425025e) (w 0x1bec06188e902f2 0x202439487110e2e 0x61c0c1858f101a 0x14dc29c8357030a)))))) (q (q (q (q (q (w 0x81436886d30a42 0x158447a85890bf6 0x197c16d842111d6 0x224c3a9815511ee) (w 0x239447788b311e2 0xd7c126844d11ce 0xe2c530848f1aae 0x71441581bf10e2)) (q (w 0x8fc24e8456823f 0x23e436286750692 0x224c0df811f040b 0xd7c354844d13f2) (w 0x47e530848f1aae 0x1e640fc8c5b060d 0x23d45fe82db8e72 0x148429585fb11d6))) (q (q (w 0xd7437c86d315ee 0x1acc4018a2f06a2 0x2a4c23186468843 0x1ce4184804b01ea) (w 0xe3414382a9043a 0x23bc45988f70842 0x203438b882b11ca 0x108635988090df6)) (q (w 0x14dc29c835711a9 0x115e36886d30c96 0x23a438085bd1a35 0x23d42b0c6370c6a) (w 0x31c414384570bf6 0x28bc37d8421049a 0x298435988031012 0x22cc0aa88f7091e)))) (q (q (q (w 0x108641588e511de 0x117c2de8ca511d1 0x23d42fd82e90c96 0x1d464645618ac2) (w 0x111c062803d0786 0x23a422f808f018e 0x1ac42de88f30c76 0x1f943888a5513a2)) (q (w 0x224c2b087ed0fc2 0x10a2b0c8e511de 0x16ec11785b907d2 0x23d42c485fb151e) (w 0xd440fd8c190c6a 0x14ac0b888ea8b4b 0x28bc15586d5069e 0x3ac40182450e56))) (q (q (w 0x35941e386b111ea 0x2c2d287010b7a 0xd441ae8af705b6 0xa1c147838d18e2) (w 0x108427484e10ac2 0x6fc0e288711056 0x1d4c0aa88f714c2 0x123c47288ef1166)) (q (w 0x70c427811f0236 0xf1e39081a2823f 0xb04210c6a502e5 0xc940f4844d147a) (w 0x89c60c8d028ac3 0xaa22d2c1e5043a 0x11342b085a5038a 0x11342104561864a))))) (q (q (q (q (w 0x1404518442186ba 0x13dc2108c190366 0x158619285611842 0x4fc2d187250345) (w 0x23a45a885bd011e 0x18dc06680f50e02 0xc1c0f881fb0af2 0x306466c87450cea)) (q (w 0x224c2478a610582 0x22454a45a591f6 0x1c7c0d1818f1a22 0x14ac36a881f0e52) (w 0x36c532817111d6 0x239447788b3027e 0x145c369408981ea 0xb6a28bc5fb0af6))) (q (q (w 0xc1c044834f048a 0x18ac2fb4089841e 0x32a22f1c4111a46 0xc0c53285e3094a) (w 0x22415f8341067e 0x161c0fc844d0c6e 0x16f428b88f503f6 0x23dc1a888f903e2)) (q (w 0x1d4c53081fb0e02 0x20ac47d848f1126 0x14ac5cb81a28113 0x3d42f188eb028a) (w 0xc1418482450682 0x23a4047835105b6 0x13841e042db8c6e 0x9420e845f08ce)))) (q (q (q (w 0x16842f2864913ba 0x271c53b86fb13a2 0x1b4c409881b1032 0x23d42fd857b0a2e) (w 0x1c042c385bd05b6 0x1d4c47b848f14c2 0xd4447d88ef1126 0x16ec2dc42db91f2)) (q (w 0x1bec22386490776 0x1b4c409881b14aa 0x17ec22f808f0783 0x18ec47a858911d2) (w 0x22416d841d8c6a 0x20ac42783150b4a 0x7140e1887115ee 0xd44663835d190e))) (q (q (w 0x113447b838d18e2 0x158447d811f061a 0x298424787531126 0x1074415408982aa) (w 0x2bdc10e82a31832 0x29841a8826306ba 0x123c449815511ee 0xba44f5844685b7)) (q (w 0x117c04783bb083b 0x23d42c488e90b72 0x89c60c86350c76 0xa1c4498a61043a) (w 0xf1c1744613891e 0x23d4474845f011e 0xc2407a86350c76 0x4fc247889311ee))))))) (q (q (q (q (q (q (w 0x23ac295839e878f 0xf1c101842902e2 0x29845818b8b027e 0x123c449815511ee) (w 0x71441581bf10e2 0x20ac30982a904ba 0x55447b82db038a 0x119c5e442db850e)) (q (w 0x76a1cfc64b0c9e 0x10ac36943c786b2 0x27444ee8cbf09d2 0xe7c3f187e5145e) (w 0xc542de85370a72 0x27742708cbe873f 0x1f9451789d10da2 0x17ec62a442b8fc6))) (q (q (w 0xe7c215864b1a36 0x70c438884f062e 0x239447788b3037e 0xb6c38085bd050e) (w 0x23ec08f830d0112 0x298424787530ac2 0x3062044c15511ee 0x2e4a08fcc73043a)) (q (w 0x5cc47d40898112 0x3320b9c67b0cfa 0xc1c1a4834b00ce 0x23e43628c190cea) (w 0x19ec1c5838902e6 0x30646db85a482e7 0xb6e47b848f14c2 0x23e4210867d11f5)))) (q (q (q (w 0x31c41ae8af705b6 0x714415867b071a 0x1d4c449808902e6 0x5ce0aa8a61091e) (w 0xe1c47d867d0409 0x6fc0b983251aae 0x1d4c44980890cf6 0x187a044ca61091e)) (q (w 0x26620b9c3250efa 0x8164ca89930cfa 0x1dc4511867d0ed1 0x81400780150032) (w 0x3dc201874085b7 0x2ae40d184450bce 0x1fe43fa87290f1e 0x122464f439f8042))) (q (q (w 0x15ec22f839f0cce 0x259409f82ab0bf6 0xb41a489a11352 0x18e431f8b03010a) (w 0x7c0fe82850c7a 0x8e41af8293049a 0x204134439f929a 0x8e458140818c46)) (q (w 0xa1417e83488843 0x219a2b0c0610857 0xe7e4d78845073e 0x4e40aa8a9b0cfa) (w 0x100c3b645a5864a 0x68c22280f707f2 0x1fb43f0872914aa 0xf842fd845f0c92))))) (q (q (q (q (w 0x269c4b188650d0e 0x26cc04d899f1086 0x26b4456894911ae 0x18fc055801f0b4a) (w 0x4e40aa863d0c72 0x8e421580850b22 0xc8416d829306be 0x4fc0e2831b064a)) (q (w 0xd7c11c84210ac2 0xc840b982db0526 0xfe6044831b064a 0xfc68d89f1018d) (w 0x106c3b181db051e 0x24c4d1808107c2 0x259c22f863d0c72 0x211c33f86810c7e))) (q (q (w 0x23744a889b510d2 0x2141fc89b1136e 0x71421085610856 0xa4c1af8239037e) (w 0x5542c882db049a 0xc84192831b0272 0x2a821fcc08902e6 0x268c4d586b10af6)) (q (w 0x26c44db89b50126 0x15dc1d185148b4b 0x62c13484390866 0xe7c457418b8a7a) (w 0xa4c0e281550316 0xd7c11c83490556 0x17ec22f8b688317 0x210c4d389630d62)))) (q (q (q (w 0x62c4d689b30136 0xd2404082ab0b4a 0x340ba863d0c72 0x4e418681550156) (w 0x10ac1fc8173064a 0x6fc11c84210ac2 0xd7c0448293038a 0x3592040c0890c7e)) (q (w 0x74c3b9834906a2 0x288c3b887670ed6 0x3c05880150032 0x640eb418b83de) (w 0xe7e2c9800f002a 0x168459784410c91 0x271c53b86fb0747 0x16f435888011012))) (q (q (w 0x26644c485fb0af6 0x256c4c889951326 0x18e431f818b131a 0x5cc1fc80810c7a) (w 0xc3418d83250642 0x145a040c08902aa 0x5ce0f8827d1752 0x1bec3e38ab90745)) (q (w 0xc1415586630fea 0xb6c4c9857b02e6 0x256c2de85fb1686 0x26544cc8989131a) (w 0x18f40f685991322 0x5ce3be863f0c72 0x7420c5c2b70161 0x7bc00a83a38032)))))) (q (q (q (q (q (w 0x108613f8a7107f3 0x62c18383050066 0xa4c638417382e6 0x9fc59a83f88883) (w 0xc1c18280331b6a 0x11040b98a730316 0xfe625d86a482e7 0x2a742b0c6c30452)) (q (w 0x2854333459389ea 0x26844d48ad10af6 0x16864d789b3136e 0x184e421845f12c5) (w 0x204c5cf8a830cca 0x13b2323c6d50bf6 0x1bec0d186490282 0x1fe43fa83bf0e52))) (q (q (w 0x199c18a845f08e6 0x211c4b385a50af6 0x265c4da888d10d2 0x191c45888dd12a2) (w 0x285433244738b42 0x26ac54389a689db 0x191c23989a28b4b 0x2a1c4d644738b4a)) (q (w 0x26b2239c4731362 0x2e522d2c9b10cfa 0x258c1d08ad108be 0x19f44a488d7134e) (w 0x5042fe876c8c8f 0x1e3c0d18649176e 0x1fe43fa87290df6 0x19fc2bd845f0cce)))) (q (q (q (w 0x22344b389a31356 0x22c446e8951136a 0x164425385a50c8e 0x2f9a239c5a108e6) (w 0x26c4cd867d09da 0x2a1a253c5bd0126 0x129c4d889ad0b4a 0xee41e985a108e6)) (q (w 0x2fa428d85210a7a 0x122426584cf0902 0xde4402447381ea 0x221c4d285a50a56) (w 0x26c44d7897312c2 0x2cc444143799156 0x15ec453896f12ba 0x25c40a281a28903))) (q (q (w 0x198a253c8a9110a 0x117c5cf44818902 0x120404d884312c6 0x1e7c54184a70bf6) (w 0x1b5440f88130e52 0x21941f086468903 0x26c4cf884312c6 0x514467409b9366)) (q (w 0x26a44b2888b12ee 0x120404d8a9b0cfa 0x222c29589768137 0x2d9439d87468903) (w 0x117c2fd87630a2e 0x25c41f085bd0af6 0x25bc49b896b12aa 0x14dc29c883710b2))))) (q (q (q (q (w 0x198a253c67d0a56 0x15ec22f85fb1766 0x21ec41288850b7a 0x129e33e84a71106) (w 0x129c444852b12e9 0xd5204dc09b0902 0x26ac4bc814508be 0x22c4446884712ce)) (q (w 0x11cc28f83790136 0x5c02580650b26 0x2b5c042802d0156 0xd0419f82ab01ea) (w 0x6fc0e281c306a2 0xe3460c83050612 0x79c107829503ea 0x18e431f817303ca))) (q (q (w 0xbc404481550c7a 0x1c7c40f40898102 0xd640398ad1031e 0x5ce13c838c8137) (w 0x24421bcc35d14e2 0x2a1432544738a96 0x129e2bd85bd0cc6 0xd6a267c2511889)) (q (w 0x115c276c6f50eb6 0x2a0c40986d30042 0x1fd437d864b0b92 0x21ac1c088728a97) (w 0xb94601889e8b27 0x15ac36189cb0a46 0x1fac1c68a19052a 0x22bc32684db02c2)))) (q (q (q (w 0x209c5ae846916e2 0x554548848f1096 0x6fc53a81bb037a 0x23c15845a18656) (w 0x19343f68711018a 0x16841c0882d08d2 0x164c0de81bf14ea 0x94c303835904ae)) (q (w 0x554548848f049a 0xb34164425386a2 0xd2c072849d06b6 0x1d8c0b1846b0ebe) (w 0x14842918531120e 0x27cc2b584e509be 0x242c48083510042 0x1a1418c425788d2))) (q (q (w 0x1fcc3328be707a6 0x245424485210a86 0xa3c079851f0a36 0x17a4174864907ea) (w 0x90c15589110bf6 0xd341a58ac30462 0x243448588b702c6 0xb64276431988d2)) (q (w 0x17ec17486d1051e 0x148c16782d98042 0xd442478319120e 0x29dc234890b116e) (w 0x1ecc37d87ad1506 0x214412b87af145e 0x29d40de882d0376 0x2a441298593037e)))))))) (q (q (q (q (q (q (q (w 0x1f5a12bc32b02aa 0x1ebc37d8a2f05b2 0x94c247856b0f66 0x209c23488a3111e) (w 0x29d40de82570702 0x5545488593037e 0xecc25e8c4a85b3 0x67c17180d901de)) (q (w 0x146c041c3990106 0x58c1a6834b0472 0xb642908523113e 0x6fc53a82570702) (w 0x123c2c981bd0376 0x241a06cc3510656 0xac212bc89f0702 0x20b442882d98186))) (q (q (w 0xe0448088b71216 0xd6c24e88ac86b7 0x1c4438b8a7f0cca 0x17a43ec87d30e52) (w 0x8c415583f50912 0xd341a5851b0a32 0x7140aa8a91091e 0x95a1adc32b0386)) (q (w 0x3642958399893a 0x12f62dd86c888d7 0x152c32580bf115e 0x1fd41c686fb050e) (w 0xb243328d7705ca 0xaac1a2846b115a 0xd6c0b781551522 0x60c36686cf08e6)))) (q (q (q (w 0x14e429b8185030e 0xd4412983570a42 0x223c44c852b04ae 0x29d40e288271146) (w 0x122419580d90a6a 0x76c274876288d7 0x1bec22b828f084a 0x200c4048717145e)) (q (w 0x315c457858f101a 0xd440aa8a91061a 0x14dc29c835704a6 0x229436786cd030a) (w 0x212c451888f1132 0x29d40e288270386 0xe32212c0d90a6a 0x8e421284ed84f6))) (q (q (w 0x2564247846b0692 0x11cc1ad817102de 0x1b34367853514ea 0x14dc0c281870306) (w 0x94c1ab85210a72 0x14ac12b832b06a2 0x2fc5ab446b81b2 0xe343f082870c9a)) (q (w 0x8e42f4842514ee 0x554548848f0462 0x209c367852106a2 0x36429a8a75038a) (w 0x5e420a45318656 0xb8c2bb84c7085a 0xa1c69d80bf05ca 0x9a2263c8a50a42))))) (q (q (q (q (w 0x312c21284310866 0x14c41a484c7071a 0x209c235851507ea 0x28a40e28155091e) (w 0xd6c0b8816f12b2 0x1b3c29a8a7508e6 0x6140c381830d9a 0xd5c29085390a6e)) (q (w 0x95c195835104a6 0x315a212c0d90a56 0x10c421989f904d2 0x144c20a86710766) (w 0x1df46bb82c913ce 0x5bc0b8838d0c7e 0x11ae1a48381121a 0x245c32584f50979))) (q (q (w 0x19943fa854b0df6 0x22dc48085150912 0x243a25ec9151216 0x2cbc482857b0c76) (w 0x1c4438b8ab90186 0x24043fc87f50e52 0x30e1c0890b116e 0x30c331857b1a81)) (q (w 0xb9448a84bd07ea 0xa1c1c58d3b057a 0x1b2c1a482ab08d6 0x20b40b78a2908e6) (w 0x24340e18851038a 0x1c5c16c40c38702 0x163c40687290e22 0xe341868c57122e)))) (q (q (q (w 0x2434061823904f6 0x22dc485882d10a2 0x256421283811202 0x123c1ad817102de) (w 0x94c1a881551522 0x14dc29c852106ae 0x1b340c18187030a 0x95c0e181c50d9e)) (q (w 0x29d419584730a56 0x123c31c80d90a6a 0x60e33e89168187 0x2a6c4564185922a) (w 0x123a0c2c1850702 0xcec48242d98c72 0xe041e2889c8677 0x554548848f0676))) (q (q (w 0xd6e31f848e8677 0x2dfc0c2c6cb0309 0xcc414a838c884b 0xd34034817488d7) (w 0xe0444e44bd9716 0x13145d844c7920a 0x192419d838c8a27 0x55454885bb0d72)) (q (w 0x2e2c3368bba8677 0x1a544e582390692 0x206c37d833b153a 0x18e423985fb0da2) (w 0x55454886cb09ea 0xcac0e181c50186 0x19ec247835108d6 0xe04416433b8b32)))))) (q (q (q (q (q (w 0x55454883c508be 0x17ec31c84728a63 0x14045f585dc8a87 0x11ac0aa86c30d82) (w 0x654697454b891e 0xebc1f682391606 0x17744e583a7075a 0x1afc31e832d0b2a)) (q (w 0x1b2c27a833b0d86 0xd4423581550656 0x8e461e4195891e 0xcee247832b1396) (w 0x656247863f0329 0x17f64538381121d 0xe62323c5bd0d61 0x11cc26386711662))) (q (q (w 0x1e7c31c863f0efa 0x123c2de86490fc2 0xe0448b81551522 0x1f841ff8c628733) (w 0x16f424e864904ae 0x19c41cc8489115e 0x18e43be85fd08e6 0x14c40aa8a910c7a)) (q (w 0x714247863f098e 0x30c06c867b030a 0x6540aa8a910a86 0xe044574399891e) (w 0x18f42fe85bd122e 0x131c2988399173e 0x7142a181950c7e 0x30c0aa8a91091e)))) (q (q (q (w 0xb3e2fd82ce832b 0xb3c1ccccc30c99 0xd4424781c70272 0x1bec22d80d902fa) (w 0x2a440618c490f66 0xe040ca8a7502aa 0x85c63c829088e7 0x150e22d8b4f0c9a)) (q (w 0x242c23980b3059e 0x347c2478381116e 0x1bec06c835704a6 0x2a440618c490f66) (w 0xb3e0ca8a7502aa 0x347c247860b0a85 0x1bec06c835704a6 0x2a440618c490f66))) (q (q (w 0x223c0ca8a7502aa 0x123a129c2cf1146 0xb3c0aa8a910c16 0x2cc0e381390732) (w 0x31243d986fb04a6 0xd440aa8a9108b6 0x29d406180d902fa 0x18fc26340c3832a)) (q (w 0x30e24780c301b3 0x65645483811221 0x2a4424785fb0c72 0x71453a425382aa) (w 0x111469882cf8a62 0xb3a1ccc1551522 0xb3e0aa8a9108b6 0x299c2bd83811229))))) (q (q (q (q (w 0x24fc48b4473832a 0x21445b884e709b6 0x168453a8381105a 0x55454881bb037e) (w 0xa6414382530186 0xe2424782930716 0x150e53385fc8a63 0x1934011824f0e81)) (q (w 0x1bec1cc84430bd2 0x5340a48a5514ee 0x2b4446788131036 0x2a4468f80210a56) (w 0xb3c12980c302aa 0x6541ad84c707fe 0x35a412b45a185b2 0xd3453a813f02c6))) (q (q (w 0x2a441958361037e 0xb640ca80c302aa 0x2a52305c35b098e 0x256407480eb003e) (w 0x4fc0b8818f031a 0x7e1958b8b069a 0x63407480eb1529 0x14c1cc4683831e)) (q (w 0x2438d4685809e 0x136c09446b982a6 0x3a40c880b90d8e 0x1a0c34286b901a6) (w 0x17f42de8bb7115e 0x212c00f83870c7a 0x29d40e281c3104e 0x192462482170b76)))) (q (q (q (w 0x295437d8a190c9a 0x206c40e87170e3e 0x84568881f1026 0x30c0aa8a91091e) (w 0xb3c16c819504a6 0x228c447835b098e 0x182c2c985a104ae 0x12745ea46859132)) (q (w 0xcac1a7851901ca 0x1a1429085a104ae 0x1b1644c860b0b26 0x14d453a85210849) (w 0x1b4c30585930d0a 0xb3c32487e3145e 0x554548835b098e 0x19ec69382530186))) (q (q (w 0x19243f18a2f0da6 0x94c06181551522 0x95c1ad84c7059e 0x226430585930b42) (w 0x109616c859b0ef6 0x2a4421285bd1ae9 0x14d453a852102aa 0x356430585930d0a)) (q (w 0x12745b74425891e 0x16f41898a8e8b37 0x5545488185115e 0x1b3e44a82530186) (w 0x1b2c31e85fd1886 0x166c4528155091e 0x256421285751a96 0x554362816f02e2))))))) (q (q (q (q (q (q (w 0x7142d0825706b6 0x14d453a81c31096 0x226430585930d0a 0x50432d44258656) (w 0x8d42f341438286 0xe64146859d0806 0x1bec3c7864d0c92 0x8439187270fa2)) (q (w 0xb3c0aa8a911a3e 0x245453c8916846b 0x127426d84f50806 0x3dc26c84d70cb6) (w 0x50c11a81a301ea 0xef41df87750e86 0x94c0aa8a910776 0x242c45b82d9032a))) (q (q (w 0x20b404781c310a2 0x14e41ad84c7038a 0x95c31e85fd0a6e 0x240430585930b42) (w 0x8d624784250702 0x349c48b84f51539 0x192433d85bb0b7a 0x295451787e10da6)) (q (w 0x1b2c11a84470f16 0x94c06181551522 0x20b4047890d059e 0x17f41ad84c7038a) (w 0x168412b863d0ef6 0xe04480860b0b26 0x8d616c848f084a 0x17f42de8a5d122d)))) (q (q (q (w 0x16ec00f83870c7a 0x1bec3268649051e 0x2b4440f881b0e3e 0x70c4168851046a) (w 0x554548848f038a 0xb640ca82530186 0x22dc1ad84c7059e 0x164c2d082571216)) (q (w 0x10941c089010c16 0x14d46d68c48803f 0x182c2c9801f14ea 0xb640ca835b098e) (w 0x7e06181551522 0x286411acc4901b1 0x5545488ad1103a 0x7c12181950186))) (q (q (w 0x17a216cc48f0656 0xe664098a77182e 0x2c5436182df1395 0xb7e26d84e7122e) (w 0x29dc54186fb0631 0x2dc43d687b3051a 0x1b4c33d82df0ada 0x21441a584690732)) (q (w 0x6f40dd8163105a 0x148c2c9825706c2 0x2a4416c85210a6a 0x8c412980c302aa) (w 0x7c12181950472 0x1d7216cc48f0656 0x315c48b86890d56 0x19343248287071a))))) (q (q (q (q (w 0x243448588b71202 0xc661ad84c685bf 0x2a440e2882d08be 0xd6e16c8a7502aa) (w 0xe660c780b50345 0x18fc12b83ff098d 0x18f42fe847301e6 0x17a41fa8195091e)) (q (w 0x2b444098a770bce 0x94c06181551522 0x7c12181950462 0x1fba1dfc32b091e) (w 0x127424b818509ea 0x1b4c28c890d0d96 0x19242dd80c31026 0xfd42f48a770fc2))) (q (q (w 0x14ac12b85210a36 0x29d40df8593077e 0x90c0ca823105b2 0x94c247832b003e) (w 0x6160aa8a9106b6 0x1c7c37d83990c99 0x2b4440f881b0e52 0x204c16f86d28733)) (q (w 0x1f4c53b89d10fc2 0x333c4ac84730bce 0x14ac29b825702de 0x30c0aa8a910a72) (w 0x8e4120823104a6 0x20b40df8593032a 0xd6c0e18851038a 0x1dec2fe83450686)))) (q (q (q (w 0x61416c8a750c7a 0x123c195801f0486 0x1a0c147864c85bf 0x206c07d871f0df6) (w 0xb7c5688399103e 0x21441ad8185027e 0x7140e18593105a 0x242c16c8a75037e)) (q (w 0x2a4444a8901116e 0x65412980c302aa 0x123c195801f0486 0x212c07e868281f7) (w 0x29d40df81c30b26 0x228c44788990ad6 0x333c2a141858702 0x95c28d83450c7a))) (q (q (w 0xcac00f82430a56 0x15e407d8381091e 0x58c28d42d98a42 0x29d4291825705bf) (w 0x148416c8593037e 0x19341fa828f030a 0x1bec50c85e70bd2 0x206c40e871f14ee)) (q (w 0x554548881f1026 0x65411882530186 0x123c195801f0486 0x20c1a5418581f6) (w 0x148c12b81630a36 0xd840dd81bf14ea 0xcac247801f0472 0x33dc2a540838a42)))))) (q (q (q (q (q (w 0x349c36784f502c2 0x212c31e85fd0ef6 0x14ac53a82570386 0x19ec04185930a6a) (w 0x5545488ad10da6 0x65411c82530186 0x123c195801f0486 0x362041c0fb0702)) (q (w 0x20c0c280d9878a 0x123c0aa8a910166 0x6320c2c0fb0702 0x2b4408e881f0e3e) (w 0x164c42585351996 0x7140de81c114ea 0x5545488185104e 0x90c0ca82530186))) (q (q (w 0xe04247832b003e 0x109c026418581f6 0x1c7c50c81910ad6 0x137c08e881f103a) (w 0x332c07e8ad109ca 0x29d42c9884b0a6a 0x2a440e281bd0382 0x65412980c302aa)) (q (w 0x123c195801f0486 0xe04451888f1132 0x1360c280d301f6 0x1ae408ec3ff0631) (w 0x223c44c802101fa 0x14c07d838101a6 0x20c4098a770bd2 0x6541298231009a)))) (q (q (q (w 0x123c195801f0486 0x29c53a40d3830a 0xe040aa8a910386 0x34c425418581f6) (w 0x20c40e8a19030a 0x13607d8381009a 0x1bc427a828d127d 0xc3c1898311115e)) (q (w 0x5545488a93061a 0x223c44c82530186 0x209c38a804d1146 0x46c0e380fb0702) (w 0x48c064408382fa 0x96a069c30f0622 0x48e3788a95051a 0x64405d80b90c99))) (q (q (w 0x2e638e8715024e 0x484060828f0245 0x34c05c817f01d6 0x1c3c02688a30106) (w 0x206c37d881f0e3a 0x2541fd86e9104e 0x204c53b85e907fe 0x55454880c315a2)) (q (w 0x90c0ca82530462 0x1c24247832b003e 0x347c44788990dda 0x192a041c0fb0702) (w 0x3b414787750b96 0xfec041818d0d06 0x206c37d871d1146 0x2b444098a770bd2))))) (q (q (q (q (w 0x8c40aa8a910186 0x7c121819504a6 0x196c413848f0656 0x3ec1c08899111e) (w 0x101416782e88107 0x63c3418075051e 0x196c3c080830d72 0x228c44788990042)) (q (w 0x17a440d86fb0e3a 0x30c568881314ee 0x94c11881551522 0xcac00f8243032a) (w 0x3ec1c08827091e 0x17342ce84468107 0xb3c3268649016a 0x1e041dc840507a6))) (q (q (w 0x1bdc29d853d0f96 0xc4c188851b0de6 0x4fc0398075061e 0x64405c82570022) (w 0x3a46888959031a 0x2294120808301a2 0x1c7402688a3111e 0x179c40d86fb0f22)) (q (w 0x204c53b85e907ea 0x55454880c315a2 0x90c0ca82530462 0xe04413848f003e) (w 0x5f408d81c701f6 0x1c40c740838656 0xbd4549405380a6 0x1d8c1eb83dd004e)))) (q (q (q (w 0x2f405a81db0c92 0x206c37d8a2f051e 0xba2013c075007a 0x3ac013807181b2) (w 0x63c0c6809b01da 0x134451888f1132 0x20c40d86fb0e2a 0x204c53b85e900a6)) (q (w 0x8c40aa8a9115a2 0x7c121819504a6 0xcac061871d091e 0x9e07d8381104e) (w 0x1bd438c811d02a5 0x1cc05c830f0622 0x554548802102fe 0xe04451888f032a))) (q (q (w 0x1d6001871d00a6 0x119c32485bf1721 0xffc1fd84c70ec6 0x1bd40ed871902a6) (w 0x2a44010828f051a 0x228c447889902aa 0x64407680eb00e2 0x20c001802700ea)) (q (w 0x3ec1c0882700a6 0x206c37d871d009a 0x2b444098a770bd2 0x8c40aa8a910186) (w 0x7c121819504a6 0x29d2001c48f0656 0x2a4424781c5046a 0x320453a402782aa))))))))) (q (q (q (q (q (q (q (w 0x209c0018593037e 0xe040aa8a91004e 0x5841c6400381f6 0x29d44f984e7115e) (w 0x6f40df8531104e 0x8e40aa8a9106c2 0xe04195848f003e 0xa1c49f402781f6)) (q (w 0x18fc20a4053871a 0x14c1a1851b085a 0x30c0aa8a9102c2 0x8e4121824104a6) (w 0x3ec1c0848f003e 0x349a029c5770656 0x1dec6b286cf0cf6 0x22bc189863d0bfa))) (q (q (w 0x55454884db00a6 0x7c12181950186 0xcac07d8381091e 0xa345018d5880e3) (w 0x3ac020876303b6 0xc4c58f812b025a 0x90c0ca81551522 0x2264247832b003e)) (q (w 0x3ec1c088a3111e 0x13d40294041809a 0x1c402088af009b 0x95c0e288270083) (w 0x14e4295853714ea 0x1c5400185210a6a 0x9c2c980fb0702 0x18f42de85fc8007)))) (q (q (q (w 0x13445783130d6a 0x14ac53a825700e2 0x207456885210a6a 0x9c2c980031016) (w 0x65406181551522 0x123c195801f0486 0x95a001c0fb0702 0x164c413852b0082)) (q (w 0x3ec1c081bf038a 0x17a420f87b90e2e 0x148411887ad14ee 0x2b4412986d30962) (w 0x65400187af145e 0x123c195801f0486 0x9e0aa8a910186 0x14d412b82df0b25))) (q (q (w 0x14840138a750a46 0x28bc2f48ad107ea 0xc3d687af14ee 0x94c06181551522) (w 0x7c12181950462 0x35fa001c48f0656 0x29d42c987af0a6a 0x212c0e181bb030a)) (q (w 0x65407d83810006 0x2a44061801f0486 0xe195848f02aa 0x85c14586f50e5d) (w 0x8423486490c9a 0x35440c58608803f 0x9e14c82a3053a 0xd6400f81c1104d))))) (q (q (q (q (w 0x1bec5178ad106ae 0xc17887b30f5e 0x7e2fd88a3111e 0x29a013c8a5004d) (w 0x1814014401f803e 0xe345cf835109aa 0x87426e84e30b7a 0x31d453688af1536)) (q (w 0x2c31c8635114e 0x136c09c88a50d96 0xb0445682b70556 0xc1818021112e) (w 0xa642586431152 0x29c14385bd195d 0x229c63a8c71115e 0x1d9408282030316))) (q (q (w 0x190c45286cb0052 0xb04425813901fe 0x8444b8003056e 0x116c09c800301e2) (w 0x7c4548637113a 0xc39988a11096 0xa014c84b0272 0x10642581390e66)) (q (w 0x31d2026c4111745 0xb0445286cb0c6a 0xc0108897056e 0x15a40e688af01e2) (w 0xa402082c1115a 0xc321801f1152 0x223c44c8021112e 0x212c09c88a11146)))) (q (q (q (w 0xa60aa88aa803f 0x1f3c174401f803e 0x212a029cad10083 0x7e00f886b0376) (w 0x62a038c6fb05d1 0x1d61a7834d06ce 0x2cea041cc410bed 0x4fc0b1889f0bb6)) (q (w 0x193445485f9069a 0x1ecc3cf86fb05d2 0xa2c234856b0f5a 0xd840aa88ab1126) (w 0x62a04ac021112e 0x209a04dc29d0546 0x2561608095037a 0x29e01088970006))) (q (q (w 0x7e405ac1170611 0x26c1c6835f0316 0x8444b8003114a 0x46c45080a7038e) (w 0xc9454f40a7803e 0x1b2c16080a7061a 0x228401088970006 0x236c44b40a7803e)) (q (w 0x7e418240b98042 0xd741af800f0642 0x8444b80030692 0x1d940538765114a) (w 0x2ee1b08c0a814f 0x17e41a680690105 0x1bec174864d1152 0x209c64084690f66)))))) (q (q (q (q (q (w 0x225c00182c10136 0x55445588a50042 0x46c0e340bd850e 0x225c05e83488183) (w 0xe2445080a70042 0x306060801e817b 0x18d4138857919bd 0x171c23282c10ce6)) (q (w 0xe844e386fb115a 0x1eb43d981cd0cf6 0xc27385691616 0x224c451888f1132) (w 0xd746a8820f06a2 0x22ac2fd88a906be 0x30e010889702aa 0x161c2fb840b1859))) (q (q (w 0x1b0411185d31832 0x642068c0170d86 0x1c7c075870700f2 0x137c40f8bc90eea) (w 0x19ec58586d509ca 0x22a406188af01a2 0x17e42fd86050c0e 0x228c4478899114a)) (q (w 0x83c02581551156 0xd7c1ae8d510642 0xd440018021112e 0x306431b8da480f3) (w 0x16ec1118271114e 0x13fc49f8c51113a 0x271c50c88af1892 0x204c40e84db09ce)))) (q (q (q (w 0x2cc03c86d71996 0xd7c6a883210182 0x225c001835106ba 0x55445588930042) (w 0x7c450886b014e 0x29e160834880f3 0x139c2b481cd115a 0x21ac03c8c21115e)) (q (w 0x226401088970006 0x7c45088a3111e 0x1e605e81551156 0xc03c80950171) (w 0x1e64508021112e 0x2561b0815b068d 0x2e60108b8b112d 0xc8405ec10f060d))) (q (q (w 0x30e1ae835f1aa2 0xc03c82bf0172 0x30a03cc021112e 0x8444b8003057e) (w 0x2a7c273847a8173 0xc1c1868325115e 0x38c06d80030d96 0xafc00f88a10696)) (q (w 0x2e401088970006 0x139c5fc8be68173 0x15e430f88ac8187 0x29dc51785e717ce) (w 0xc36587ad0f5e 0x17ec4578021112e 0x2b4462c80ce81a3 0xe341a883610182))))) (q (q (q (q (w 0x874110806300ba 0x182451e8d510492 0x8444b8003060a 0x228403c81551156) (w 0x136c27f40c19152 0x62c41382271b36 0x30c12e8027115e 0xb0419f88ad071a)) (q (w 0x229401088970006 0x55445588a90bf6 0x7c03c88930182 0xcc18340279142) (w 0xc1a060c2c11832 0x30e01981f90316 0x8fc3b280d3816a 0x225c0018027048a))) (q (q (w 0x1e405c88a50042 0x15a406888a8804f 0x22bc6a884e7047e 0x9c18d83250642) (w 0x55445580790462 0x228401088970006 0x157c174401f803e 0x11a403cc56b004f)) (q (w 0x1d945d1889e8173 0x45c26583f507fe 0x8444b8a770bca 0x62c18f830481a3) (w 0x227a06cc8a51aa2 0x13d445040f19ab6 0x136c2fd8b7101f7 0x3fc31a88a881ff)))) (q (q (q (w 0x3fc37088b081ff 0x19ec36183ef0bba 0x2fc43540ff9156 0x1b443698287037e) (w 0x2dc43f188a1145e 0x18d445485fb0c96 0x136c2dd86430bba 0x209c113828707de)) (q (w 0x22c40aa88ab0136 0x36413182650dc2 0x8444b88a5044e 0x3fc41340bf8d86) (w 0xa1c05f82650136 0xd7c192838d060a 0x78c0108897114a 0x36617f8cf2817f))) (q (q (w 0xb406d80610ec9 0x8444b830b069e 0x198425483da81ff 0x1f8440986af0d62) (w 0x1f4c53b89d114fe 0x226453385bd0bce 0x22a42fd88a3111e 0x2b043704105915a)) (q (w 0x47624886e88237 0x148c43581bf1141 0x200c5178be70a56 0x1902090c1551156) (w 0x161418586790b6a 0x5d400d80db1122 0x65c01d88a10a7e 0x46c33d82c11066))))))) (q (q (q (q (q (q (w 0x8f41308d7b0c22 0x4e4425830d0472 0xc94457831b02aa 0x48e010889706be) (w 0x54e3c18acf0dc5 0x136452583e515b5 0x616371817f89aa 0x46c31082ff114a)) (q (w 0x29c581834902a6 0xc6c6a8835f0246 0x6361928021112e 0x229c449828b094d) (w 0x209c6a5863b0c7e 0xec45081c50aee 0x19ec35186d9145a 0x46c15585f9031a))) (q (q (w 0x48c0538349115a 0x4e4425830d1152 0xc9445781551156 0x225c18d8d5106be) (w 0x29c5ed41238042 0x13520c6c35f047e 0xd2451682ff02a6 0x1b8c13080a71606)) (q (w 0x63409185210c22 0xc6c6a8835f064a 0x276a091c021112e 0x20541e288a109ce) (w 0x4e4425830d0c46 0x17a20c7c1551156 0x145422b83f504da 0x19940b1848910d6)))) (q (q (q (w 0x2a0c51786fb113e 0x200c404812114ee 0x228c44788991002 0x22ac2fd8021112e) (w 0x16c134412182aa 0x63c61787650716 0x29c4568a9b115e 0xc94010889706be)) (q (w 0x227409086b309b6 0x229c31e863b1126 0xc3445485891ac6 0x93445781551156) (w 0xaac5c58b031162 0x29c4568a9b0692 0xc94010889706be 0x209c1388d1a80b7))) (q (q (w 0x13641dd81c514c6 0x271c0aa88ab0b7a 0x4845f988a08243 0x13540aa88ab09b6) (w 0x1bec50c86650912 0x2004404880b1506 0x229c44e85bd0d62 0x18e431a86371126)) (q (w 0x22ac186852100b6 0xbfc15588af02aa 0x29c4568a9b0692 0xc94010889706be) (w 0x19942448120831f 0x20044048a830df6 0x229c44e85bd0d62 0x18d431b8893003e))))) (q (q (q (q (w 0x22ac186805b0c72 0xaac45888af02aa 0x22b454d834905fe 0x8444b835f014e) (w 0x140a02dc18f064a 0x136425f83e50ae2 0xbfc02d8acf09aa 0x4e40538b030692)) (q (w 0x8444b835f064a 0x227422f82e880b7 0x229c40d863b0df6 0x187c4568a6717ce) (w 0x22a445888af0af2 0x119c2318b048243 0x204c14482e90da2 0x4842f38a770fc2))) (q (q (w 0x7c0e288270516 0x225c451888f1132 0x224c19288af0042 0x22ac45888a90bf6) (w 0x9c4325412182aa 0x22820c7c5bd0b46 0x6f40e2886b0a6a 0x8d631d889c8323)) (q (w 0x63c17488a7078a 0x1f4c53b87c50fc2 0x55445585fb0bce 0xd5c4e8858e831f) (w 0xf14174894b0fca 0x2a6c453863b113a 0x15e430f88ad14ce 0x21ac29b8539031e)))) (q (q (q (w 0xa2c5ae88a1037e 0x17ec0908191104e 0x8e411f88931152 0x48c458805b0462) (w 0x22ac4578d51049a 0x22640aa83250636 0x8444b88a3111e 0x16e09c884b061a)) (q (w 0x227a07fc0ff0509 0x7f43b281710b5a 0x21ac409879f01fe 0x4fc24480e30da6) (w 0x2c741a8836704c6 0x225c16080a71602 0x22a42fd877d0042 0x3fe31988ab0c72))) (q (q (w 0x16a090c3691aa1 0x154c0ba405b8642 0x19b424e8a750dc6 0x25641678bd7166e) (w 0x18fc03085fd098e 0x2e2c14282c90c7a 0xc346bb834d0692 0xe2c24786331522)) (q (w 0x15c45dd4123870e 0x63e290803b14ea 0x274435984db16dd 0x95c1ff85e90fa6) (w 0x10c4079813b098e 0x18442fc8627086e 0xc341038959031e 0x19ec45481391096)))))) (q (q (q (q (w 0xe1c00188b1117e 0x225c02d848f0c66 0x32b4351413b8042 0x4ea0c7c8bf0236) (w 0x22bc1a28783058a 0x90c45f82410462 0xc458813914f6 0x16c2478633070e)) (q (w 0x276a09dc021112e 0x29d40c8c4e708d2 0xc340de81bf104e 0x18cc54881391096) (w 0x333a103c05b091e 0x94e24781750efa 0x94c00680db1a0d 0x81c120813b0696))) (q (q (w 0x48c12188bf0cf6 0x22c409c8a7b1096 0x123c31983870006 0x16c4578021112e) (w 0x81e175818e8277 0x48c12188bf0276 0x4e442588af14f6 0x225c1c3848f0c66)) (q (w 0x16c00188b10042 0x1840cb81748247 0x2e2c14286e31a4e 0x8e458186910efa) (w 0xcc419681610676 0xe1c1c5848f0246 0x225c02d80031162 0x2c0ba41238042)))) (q (q (q (w 0x1b8c693820b032e 0x1a443be863d1716 0x58419d82391606 0x22c41c3848f065a) (w 0x8444b805b0006 0xcd209dc123043e 0x87c09d8a7b1182 0x18cc1c388b10246)) (q (w 0x4e402d848f0006 0x1c0a02dc021112e 0xc458812384f6 0x123c010889700b6) (w 0x58628884bc8277 0x4ec59a8639117d 0x2a8c4e583630c66 0xc4588703052a))) (q (q (w 0x123c02d8021112e 0x4400b87648277 0x1a6c25f86c28417 0x1fd43e389c484a7) (w 0x96e4568a670cc6 0x209c2348caf1901 0x22ac6108287053a 0x229462885cf0316)) (q (w 0x1b1c2dd8021112e 0x229a136c13b00b6 0x1b1c2dd826d04b6 0x16c155813b014e) (w 0x12dc021112e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,12215107709),(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(15,8264925058226849546270),(16,59),(19,13023964328121953026096),(20,10604118046),(24,109412078534791),(29,4464634536726974890009),(32,14056981996249687916592),(36,1515679),(38,1058466323049701515),(41,37783101309053563100954672),(43,124824321182498850242396171),(44,1121530463808970936),(45,12416434206),(56,15680295474736128458800),(58,68915671624569631903293594),(59,134704671662230),(60,37783101309056312685494320),(62,2535600817009057893944520178597948),(64,76170628512829654730784814),(65,1090000867967975594),(68,9298172425882391789614),(70,927828394320977935),(73,9298276032309361516649),(74,842270998262947987),(77,8412557571359201697937),(83,1094478076094898346),(87,927837191354318991),(88,1026919683100868776),(90,101167352037511),(91,1135039062526509102),(92,37783101309056312685232145),(93,102815746990219),(94,101167352135827),(95,5050924178592583385006966182232094),(96,1094477526137757831),(97,68915671629080378624761991),(100,25942769225118331704216396750799578304220217090054),(102,116009685147786),(104,562182529174848199647553861162371037913118),(105,8412557571909225906311),(108,1049449226512556211),(115,1139544862318100657),(120,36224667815375500424263950592007872526),(121,133605361270938),(125,1121515614830854174),(127,4929078672638622309488131501359134),(130,40213893347567795456897036783920168990),(133,1121530463808585905),(141,9335169527061367193780),(142,963152110539021030930667094022),(143,73450729886136926427553966),(144,76471531802157255151042590),(145,1139513522411397291),(152,386607293668238145668766643469147292467217),(156,1515673),(157,12215107614),(161,123615100178952994481725446),(163,58639691477383589835980938),(165,3579078226249221644314),(169,76473708765672976156090523),(170,1974430),(172,614091407762758543865824854162),(174,707150362641645626),(176,547230857286301562250231775387),(179,433326770931858273692006203418),(185,846777896760860839),(187,842273746303697030),(188,8412728724089973891266),(191,1026942225169875094),(193,9150404784419448447030),(194,76473561128669443014492310),(196,1135039059170943022),(197,8412557571359201657000),(198,9335169523209788121261),(199,626472622208523650349258932396),(200,36574286196927721115951121),(202,128655075557482),(215,783713756135899270),(217,1094498417932353582),(228,10846928735012546469894),(230,480499473734255572127530993747382554083357),(232,873790146729820294),(233,873792345753075846),(234,873796743799586950),(235,124804368777350),(237,14905419600110310195234),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(247,107214464712872),(249,8486335540454650929254),(256,1860030631871332366),(258,1135043461781430389),(259,5132063722038993922395282962063532),(260,8486326532155951661190),(261,107212988104734),(262,1035927981531652230),(265,1116991675178483832),(266,833266548257185912),(268,8265069165717538734161),(269,41875712504037241222977519092970782750),(276,8597218685024296616130),(277,131957033476281),(282,127004196847646),(283,10994736881380318609451),(291,1053944579064430763),(292,1053937981860438154),(293,1053944578930204810),(297,1139547609755197624),(299,119858982535258),(300,82209907568657337390530567),(301,2776761317405916237252054537104452291075473438),(321,75264635363083714307678358),(331,788223404620783751),(343,9187523484988258820246),(344,100067302817846),(345,65893320073950822701056135),(346,34458075586179676921987090),(355,837769598330101906),(356,1089971177462849682),(357,1089973376486105234),(359,100066161991759),(362,1914160141344309296),(363,73751264109942375350853662),(365,76171477310752275358351477),(366,130870499888155476302905364),(372,13577366650333239574576),(380,4169432588351825379376),(403,13087727775),(405,12483739806),(407,837768498281513018),(412,136904768757943),(413,8929070908473007734942),(414,86867861291024),(425,13355924648408021327914),(426,264946674421302464850402918414),(444,6899911046516270555303),(445,1049431082355728518),(450,1751932144508583966),(457,9335174029561080512725),(463,124806650757288),(465,564559297457987292910505246854),(466,1089987120784113843),(480,314458461093017578392584524678025190014990),(481,1468229558448218118),(482,711630868967972894),(483,1000293334364073782189368819741),(485,1974499),(488,1035941177416278150),(493,34714767393885933500583382057903757640672481845282),(496,36573806428446221117038606),(505,1121528810917257389),(508,1135041812513841332),(510,131953610571888),(518,41377191158391808633017165760514711582),(521,981897982156300426),(523,1053962173263995018),(524,1053962173398212746),(526,309519165923712745178407501838),(528,564557181948496944749679534214),(532,783713206380085382),(533,465521978879489530049099808910),(544,102816686661805),(549,1670892643272114214),(550,123709353738286),(552,1139547611231781052),(553,4178656753193337445729113929236614),(556,12416630958),(560,12483739801),(565,136901815558313),(566,8892357580805304344770),(567,8486326530506415587462),(568,73753441132041179422449815),(570,37783396497493886268317721),(571,1053937981860438159),(574,1058448728716075162),(576,9150566931049000927325),(577,1080987069898670224),(578,8265100726655300206736),(583,12215238814),(585,8634062630277010899082),(586,194620672491619),(589,1094498968963555482),(593,601707171482019217629267410998),(594,1089990970819895442),(595,2454458798891753094050231674617904),(601,986391685037899935),(602,1121523863249158325),(606,65893947393870761792094364),(611,113261912768590),(615,2028392006581302911773276692037642),(629,13577348635934797389872),(630,103366442475691),(632,1026940025743884441),(633,9335079445721964552386),(635,1121499123834814637),(637,67705712620638843091812430),(639,136904768684215),(649,41875732793879927379801613684080050376),(651,2535588437306359771240771785031718),(662,8855234388183685062800),(665,819742550939803702),(672,9335079443522806939842),(675,136904768422005),(678,8412728729037172129949),(679,828762948696940713),(680,819754099772031030),(686,1135030266232520860),(688,41875732786449566691997255153627889844),(695,113811667730478),(702,1139531114798727325),(703,130307833077937),(704,14942159955973048975366),(707,16242229475),(708,16242262243),(709,125903880405126),(717,133605361385607),(722,9298249016208954138736),(737,34155069318466083049578510),(738,1121529362753642697),(742,13282196222757367775272),(750,1080992019110232232),(751,74962293209714411527602344),(752,846779546229465235),(753,41875550227429857472329841547200905355),(772,8633918500243850543278),(774,4464634540575601393744),(775,1139543212648267963),(776,139104060407995),(777,8929151952371149840465),(780,119858982666330),(783,76171477315281164759933111),(785,1135039063399416012),(786,1135039063399415980),(787,1080994218401956012),(788,1135037413930401964),(789,1135039063399170220),(803,13872496542763753201720),(808,136901480038566),(809,5111781311830583937523975525310631),(813,15089733908562725388294),(823,8929205985121787617370),(838,13724918087124272185396),(839,1135030266030686301),(848,132503769112745),(849,1117027414004367540),(850,1135041812513849524),(851,1135043461982617780),(854,1139540463198101691),(862,133605830836371),(884,14351864145614343323654),(885,837769597994287247),(886,14499438098204019736582),(887,14647012050793696149510),(888,14315123789751604543522),(890,14647165183078376472610),(891,15089887040847405711394),(893,3481969),(894,235851754471504),(895,1121515068565561528),(897,139100771778736),(898,129359047465727611898249228),(901,6715263404610951700495),(902,128106997809320),(904,3547409),(907,3547417),(911,3547421),(916,3547423),(917,126034796609696959604080660),(918,37783396461465089517789209),(920,1801471740409659422),(921,101167352135833),(922,990912328437547147),(923,1697925785505693725),(926,3579078226249758515226),(928,163425616307353245215308726278),(929,3350827),(930,5111781311830583955540573393682601),(932,3547439),(934,1094478076094881962),(935,128452353245149422426865676),(936,8892393620598513410224),(938,3547447),(939,1002755310541218761608228102150),(940,139100503318704),(944,3187043),(945,14942313105852063088706),(946,711649014735487006),(947,1035908187906162790),(948,8929034874177625145458),(949,1080944184179867760),(950,2028448957264014187361744988487686),(951,702641815480746012),(952,1116972981198831736),(953,1053922586415644778),(954,15052993570294320398402),(957,15705358563),(958,1859759),(959,2028463814962558657141726528421898),(961,136355885244595),(962,136355885326525),(963,8486321992267675230262),(964,846779545692659851),(967,3481935),(969,100067236249616),(970,134704335896755),(973,2842959),(974,76473265980763713637466300),(975,3383643),(976,3416411),(979,133605831188693),(980,9298167934925336166493),(981,76473708765689468830515373),(986,1094473127419953198),(989,837771247530205330),(990,7490215850328657715346),(991,6899902026121131114550),(992,75264118786709951224545474),(993,1873554626503786534),(995,3481959),(998,1026942225639629000),(1005,3579082725451138416654),(1007,118761350127763),(1011,4169450606599229636687),(1012,977397129965658290),(1016,1616856045618741298),(1021,113261912899662),(1023,8929066404873044705419),(1026,104576695564619044209549341),(1032,133605831123122),(1034,130307229155533),(1040,1053937981860438171),(1044,1035943925054292115),(1062,684627416971264024),(1066,118761350373583),(1071,9298212923638247186507),(1079,8633918497494601515146),(1084,123157517549664),(1096,1053958323832209555),(1101,1085467577835462710),(1114,4169401058206027431950),(1116,819735405792378934),(1118,837749804301860922),(1119,9335151511563211866284),(1121,927821796849270862),(1123,878300895263449260),(1125,1008886590141939808),(1126,34156139369251542462447686),(1135,1135006073687965820),(1178,6936818044362321772691),(1180,960675626661731354803788120098),(1186,100617260753031),(1189,37783212016548399215509552),(1244,133605361385670),(1245,8264925050529462878257),(1247,1022603758613384357447966777418),(1248,1026942225639678146),(1249,14497235015),(1251,3383655),(1252,9150621011627119288416),(1253,819754099772031134),(1254,9150666047626010296409),(1255,6420237140058287759494),(1256,3449209),(1257,3088753),(1258,9150593986187708997784),(1259,4464634536726975152184),(1262,13872496542763753201752),(1264,29319845686895725909368849),(1265,2028448957264014187371642338213922),(1266,73450729886136376067539078),(1267,133605428519114),(1268,1026940026280878283),(1271,133605830647955),(1273,1585329197751664657),(1274,8965991420966902775942),(1275,100615985512590),(1277,14027399318),(1278,3023207),(1280,1670904189016703036),(1281,309521583996834513706558095408),(1282,127008089890966),(1283,837771247731761298),(1284,133602609111123),(1285,136904768422041),(1286,103914385932346),(1287,3121505),(1289,76168193357941247314985006),(1290,3121523),(1292,3514721),(1293,819754100107386934),(1294,511805285337479959051515661745160391819330),(1295,2892123),(1296,3121499),(1297,1134987379708313724),(1298,9335079445721964413122),(1299,1657454966879428688),(1301,16980418780),(1302,1117027414004408500),(1303,3416445),(1304,9187573042176412975271),(1305,1135006074023149614),(1306,14315123807345938333762),(1307,16980418748),(1308,5132066197314388150353245138157755),(1309,1139547611231617208),(1310,102816686686381),(1311,133606032556210),(1312,139100771729562),(1313,32342344757422828875538449),(1314,824241204979908742),(1315,842260551895662682),(1316,842269348257251467),(1317,1597590),(1319,309519165923789313520106438673),(1320,8412728729038447386818),(1321,279807093823638639888784769041),(1322,3383631),(1323,1094478076094660755),(1324,1589814654229069838),(1327,4422065477593258662771390460035211),(1328,12483674270),(1329,13208413754460270542886),(1330,783706608773414958),(1331,8929278060856559296542),(1332,8265123215508995563547),(1333,16309330130),(1334,1035923583082487942),(1335,846779546565255338),(1336,102816619602090),(1337,16711983288),(1338,123157517418592),(1339,3383659),(1341,1116994424628682904),(1342,96217939001479),(1344,1135028616763613340),(1345,3383667),(1346,3039601),(1348,36574286124867379909812249),(1349,75264598406563314047271062),(1350,102816753819802),(1351,37783396497499936803749944),(1352,131953610440816),(1353,3122240455364105195389349438561857214248787978),(1354,16616688715103144019930474951534026758),(1355,9187573047675716051094),(1356,13872496542762679066649),(1357,9298275992726473170974),(1361,139100570378413),(1363,76169189653278356785127580),(1364,623994624443480996675914637468),(1365,9298244482926741102748),(1366,990912328639144095),(1367,87421510336535),(1368,14020088509751603503133),(1369,13577312602189237444625),(1370,9298086833846011830353),(1372,3481963),(1373,76473708765686722736128212),(1374,134706416558269),(1376,9150688575525389566132),(1377,14698438810),(1379,12765709898993713274909),(1380,932332543839166510),(1381,139104597278907),(1382,6752292044734167334958),(1383,133055739748507),(1384,14020088508102268911676),(1386,8412728729038447247554),(1388,14094229639),(1390,936862535503896711),(1391,118758464209031),(1392,103366375415984),(1393,1026944424662892738),(1394,115462613680263),(1395,9187505493132019597506),(1396,100615380688935),(1397,8929061902373466046630),(1398,874060931337305936670510252112),(1399,1049465171041706152),(1400,75264635363109006095352008),(1401,25577393810342749760629556947743772732714110763015),(1402,127005270589486),(1403,810743601982406702),(1404,8892357587952331268290),(1405,9298280542513307254996),(1406,1094477526070509718),(1407,136905573728361),(1408,1094477526070542490),(1409,102815948423322),(1411,9335169527061367455961),(1413,4612208489316382900253),(1414,133605361385622),(1415,6715425588081727996062),(1417,136905573867689),(1418,136905573990569),(1420,136905573990583),(1421,120410617782426),(1422,1094498968359362743),(1423,84629271881429188815798289),(1424,1094475876803010707),(1425,8634067138824709456076),(1426,1121529913046163637),(1427,986391685037965471),(1428,100617260621974),(1429,29319845722925073020043278),(1430,34155733486843123370377230),(1431,13356005721448725102666),(1432,104576031414278396255133725),(1433,851283146125410358),(1434,134702725243050),(1435,36574175471427284195803161),(1436,127007687565462),(1437,12765709902292852490266),(1438,3579082731499056414794),(1441,1099011914909311159),(1442,13577312604388663763017),(1444,1589814654229102662),(1445,3579064711052628934726),(1447,13577312604388730871887),(1448,8966176068551893532811),(1449,1585333595798208537),(1450,1035925232752582790),(1452,932332544376094859),(1453,139100905914526),(1454,36574175493945280184918033),(1455,12483674167),(1456,1121530463808585897),(1457,1080992019110232231),(1459,837769598330044584),(1461,309519165923820841466545766479),(1462,3514715),(1463,14497235079),(1464,4169450602750334599185),(1465,132503769120937),(1466,623996742240588306150480822446),(1467,8486475166888452751554),(1468,1878135743177392220),(1469,1121523865061089449),(1470,75264635363109006095425736),(1471,136904298954960),(1473,8486331036855090659496),(1474,12987016787981905887311),(1475,13208413754460270772294),(1476,5030631862445970800566977033601070),(1477,103366643761299),(1484,100617260703910),(1485,950360688727310483),(1486,1121529913046130869),(1487,37783212016548400826384464),(1488,1878051077896093722),(1489,986403780672577675),(1491,9298276039463033012434),(1492,12349472829),(1493,128105722544297),(1494,3039567),(1495,127008090243279),(1496,5111783787408652626005325860470984),(1498,1612380482799722594),(1499,12322888955985366491143),(1500,2332724719933924086383570313297926),(1501,7969939295830436675730),(1502,133055538405577),(1503,1139547610761617589),(1508,2535581007851665260734022372622370),(1509,1666430276203339874),(1511,13577366650333239771216),(1512,599232500292505204447992463560),(1513,287236849347498364010905354266),(1514,8929066404872709161106),(1515,14094033031),(1516,1522279351784644626),(1517,9335169527061300076717),(1518,12766119727110164136007),(1520,12766097217358431739983),(1521,100957333674368742474727496),(1522,9335079443521531822237),(1523,114852565094406983399596124),(1524,1089990971088339142),(1525,15503638686),(1526,139104530219221),(1527,133605831155925),(1528,1139544311555596466),(1529,1585329197751664719),(1532,209463475404888),(1535,534854176828931903333271257224),(1536,139100771664026),(1537,986391685037965469),(1538,127008089751687),(1539,1089975025887764626),(1540,9335115471767922434203),(1541,846779545692643467),(1542,1058449279075721355),(1543,70729097265498520244568235),(1544,129205167038618),(1546,136903292166328),(1548,1094477526137757862),(1550,8929264565456209174663),(1551,12765561280206010277917),(1552,136901815623856),(1554,1589839395187032124),(1555,4612172460518827057181),(1556,8929061901822569136274),(1557,8412701700842472407194),(1558,1121521666105114818),(1560,972886384183664778),(1561,76171514204260216671240372),(1562,1139547610493149365),(1563,10883876259756947619846),(1564,9187577558973266985127),(1565,1139547609687875765),(1566,8929070911221921120426),(1567,626471715514145429128184512692),(1570,2028384577127457100133599765872650),(1571,1135041812513890484),(1572,1585329197751697487),(1573,8117553796213009563823),(1575,1135041812513849533),(1576,1121523315305275561),(1577,136904768684201),(1583,70126220951343371092680873),(1586,8265082710607321956496),(1587,130306826453197),(1588,9335174030110970224686),(1589,1094478076094898330),(1590,111225787599529900205940815),(1592,102816686669997),(1593,73450729886136926427529384),(1594,5111783787408652626005323712725159),(1595,1080992019110232241),(1596,11252964273515818975266),(1597,1080994218401956011),(1599,1139544861915447469),(1600,1585329197751697425),(1601,8929206030203710750855),(1602,873796744135131270),(1604,14020088512500852293692),(1605,13288783955),(1607,8265136760399987286172),(1608,8966135548799832473746),(1609,133605159788691),(1610,136905506963669),(1612,851282596369686674),(1614,1094477525197996179),(1615,1035943376841785487),(1617,4169450606599229603919),(1619,1089990971155439762),(1620,1035943376841785478),(1621,84628054112583101765001223),(1623,1589832797848731696),(1624,4169432588351825117201),(1625,73449401725068866288173190),(1626,1094495120471482569),(1627,101167352037427),(1628,1139547609419415733),(1629,9150427333757626589336),(1630,1139544311153000629),(1632,1139544858761240749),(1634,12348530737),(1636,76171514204269013099806900),(1637,4612172460519363936285),(1639,133605831172274),(1640,133605831172277),(1641,8966135553747634798738),(1642,1053963822531436699),(1643,12322906976431257542726),(1644,9298276039463032750258),(1645,299615645461932318729022152721),(1646,981872140075745370),(1648,8523422699330777702594),(1650,599232499111764944048062873734),(1652,76473561110659443088392348),(1653,136905573990581),(1654,15369437304),(1655,1139540460714762419),(1656,132503702012077),(1657,15638012054),(1658,8670992152169989972178),(1659,136905573990589),(1660,73146875063697291298881671),(1662,76473708734147778764562586),(1663,36574175471427282584936465),(1664,136905372663977),(1666,115462613680271),(1668,120410080493661),(1669,7158165463547197513866),(1670,5111736728760132059917142681968796),(1671,14020088509751939129404),(1672,85837127803408787347546131),(1673,13651113095330943262770),(1674,9335174031210079281335),(1675,9335174031210683580598),(1676,139104597409979),(1677,13577312602188029493265),(1678,842274297401966763),(1680,842274297401966747),(1683,134156727894235),(1684,1139547607473193129),(1686,1585335794821431325),(1688,12322934001327489499150),(1689,3579078221851175133210),(1690,139100771164253),(1691,579413066993516285054074077322),(1692,1026919682966675591),(1693,68915929865480813361356946),(1696,100067303014454),(1697,986391134678106271),(1699,119859251167322),(1700,12322906976431257542670),(1701,1080981022584717456),(1703,3772961493101612096324547733757966),(1704,810742502202261534),(1705,3039585),(1706,1661872248267030542),(1709,309519165923762284772831928334),(1710,76473487157030168680571050),(1711,36574286205938771480215602),(1714,309521584107542001946609549368),(1717,32342344752912628822786065),(1718,606663766124940578133015445646),(1719,8929278100442668883998),(1720,170157800514327138535910292742315400511517),(1721,12765628834750780792858),(1723,102816753819818),(1724,986391134476787871),(1725,9335151508261589835914),(1726,9335106460720444039306),(1730,16617053857904990317674203731435069449),(1731,1080977166776803345),(1732,7261830578286269596016752739024902),(1733,4746593926611233867846538387791930),(1734,8264857502583775559738),(1735,1121515066954801302),(1736,8264979100320718872634),(1737,1117020816128934038),(1738,1035943374761410694),(1739,102265252479034),(1740,828762947891355783),(1741,4169450602750334590993),(1742,1103483076057931942),(1744,1099011912761753775),(1747,599232499111751435999570624679),(1748,12617908383),(1751,9150287705671201398812),(1752,9150566928848098377817),(1753,8929206008213478195335),(1754,75264635363083714307678375),(1756,1099011914909556887),(1758,309521584070576447957271765017),(1759,2535600817008393658009086796701713),(1760,1585320401054588945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1864935 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a0c31d8d6f0cc5 0x15a41ff87ad113a 0x22a412d84db0296 0x10ec370867b0106) (w 0xee44358161113e 0x22b44528be50a82 0x82c09f83490556 0x29c56785211716)) (q (w 0x94c0108897069a 0x13e40a5c05b0276 0xd340538acf0dfe 0x16c09d8021112e) (w 0xffc5e9414b8296 0x20c44e88a914ce 0x19ec36c88a708aa 0x1b0c1f685d107ce))) (q (q (w 0x5d428080610d8e 0x28942a9889f097a 0x14840a588a10a7e 0x29c456805b114a) (w 0x4fc1a482ab0276 0x225c5c5820b069a 0x89c381414b8042 0x225c45286210316)) (q (w 0x94e09d805b0042 0x17640c5826509ed 0x1b1c12983b904b7 0xd2409d805b114a) (w 0x1b8c34d8b8b0416 0x8444b814b0dca 0x1494297877e84a7 0x15b42b4805508b6)))) (q (q (q (w 0x28645a285e50bce 0x1fd43fb86fb1572 0x22ac4548a670cc6 0xee420d861b0c2a) (w 0x228c44c88a509f2 0x82c1a482ab115a 0x1b8c34d867b1716 0x229c0a586e50bf2)) (q (w 0x8444b813b014e 0x3ec12984db10d6 0x188406940fb84a6 0x16c0108897114a) (w 0xbc6cc40d38276 0xfb41f586c6805f 0xee412d86c684a7 0xd340af876501a6))) (q (q (w 0x22941a486e501f6 0x1b8c34d8b8b0416 0x4ec01088970296 0x82c4528c2d00b6) (w 0xd340af876501a6 0x52c37280fb1716 0x209a069c021112e 0x3084455809b1b36)) (q (w 0x228431e889302aa 0x174436384db15ce 0x8444b88a50772 0x16e207dc13b00b6) (w 0x317c628425b899a 0x18540c585890ba6 0x17e406980fb0c42 0x52c37186e50d36))))) (q (q (q (q (w 0x29c1a48b8b0416 0x225c09d805b114a 0x8444b83630042 0xc1415b8cc881a7) (w 0x16c01088971832 0x21aa07dc0d30276 0x228400f85350176 0x13d405dc021112e)) (q (w 0x1d9406988b10297 0xb0415b86a484db 0x311c07f8d5084e3 0x4ec069867b1162) (w 0x9b40fa86c1166a 0x225c02d813b01f6 0x30c18240fb8042 0x1304623827103d2))) (q (q (w 0x229407d80c10d82 0x4ec02d8021112e 0x55461c40fb81a6 0x16c35b80b50406) (w 0x1f82144c0fb0276 0x17ec22f864901a2 0x25c4548a67104e 0x177411382850c72)) (q (w 0x30641f785bb114e 0x8444b813b00b6 0x174c6a840d19156 0x227431980bf01a2) (w 0x1adc06988b10c7e 0xc24144876501f6 0x4ec02d8305056e 0x22c40a58021112e)))) (q (q (q (w 0x2fe144876501a6 0x36d2068c28904d9 0x34435b805b02aa 0x2fe05f813b01f6) (w 0x1a92068c7f10b45 0x2cd41d78d5101fe 0x1b1c36185dd0cf6 0x16c01088970c7a)) (q (w 0x55406988b10276 0x158436340fb817e 0x7d460c863d0c7e 0x8444b80fb03ca) (w 0x82c069813b00b6 0x10342bb40fb817e 0x146444f852b003e 0x21ac09d84ff1632))) (q (q (w 0xd041b08abd0976 0x30641828c210d4a 0x7946288223044e 0x22c402d8021112e) (w 0x3ec27f8b1901a6 0x1d9207fc0bf0276 0x3c4454414b822e 0x18d444e808d1646)) (q (w 0x131425d85dd0e1a 0x9c441383af0766 0x31c451e829d050e 0x22ac07f8a711aa2) (w 0x224c0aa8b1909fe 0x8444b80bf01f6 0x34c458813b00b6 0x31d40fd8d50817f)))))) (q (q (q (q (q (w 0x22940aa835f06ba 0x4ec02d8021112e 0x3c615f80bc81a7 0x16c0108897017e) (w 0x16c05e40bf8276 0x8444b813b057e 0x22c41b2812081f7 0xd1c06d830681ff)) (q (w 0xd8444b4121857e 0x17e4325426d8042 0x206c45486fb0bee 0x2a6c64485170b0e) (w 0x229c2de88b10cbe 0x346a144c0bf115e 0x15e444e85a313fa 0x22b43a28cd90c6e))) (q (q (w 0x16f4413828b0512 0x2ec0fd88a7038a 0x22c44558d510a56 0x2d6c0aa835f06ba) (w 0xd4405f88af1126 0x1a4136886b03e2 0xcc3b28171113e 0x16c09d8305060e)) (q (w 0x8444b834f01f6 0xd4429581668513 0x227c136886b027e 0xc1c019876502e2) (w 0x8444b834f01f6 0x16c09d83050512 0xc1414481f501fe 0x4ec02d8021112e)))) (q (q (q (w 0x84600889681ff 0x8444b80ff0682 0x22410d830882cf 0xb041a880bf00b6) (w 0x9ac01088970276 0x225c07f816706c2 0x17ec25340898042 0x16f431988aa84db)) (q (w 0x198c3fa87c70b46 0x7fc453863914ce 0x59c54d808903e2 0x22b415580bf115e) (w 0x225c09d80ff0582 0x28bc64440898042 0xa2c68d852b0fc6 0x178c413889d113e))) (q (q (w 0x145c45481c50c6e 0x229c2c380bb0b7a 0x7c40fc81fb0eca 0x224c07d88af0276) (w 0x2fc4568a9b1162 0x111a05dc1551156 0x298c13a8167878a 0x1abc24484db1386)) (q (w 0x271c54189d10cca 0x16f4409881914aa 0x199213ac1551156 0xfd42448445175a) (w 0xf140418519011a 0x14ac2fc889f038a 0x9d464486d30a42 0x224c45680bf115e))))) (q (q (q (q (w 0x86c44e81551156 0x16c45386370612 0x22b454d88b10276 0x86e31a886b017e) (w 0xf14413828b1295 0x22ac2fd8893038a 0x1ea400f427582aa 0x229c31d889d04ea)) (q (w 0x198c3328a670912 0x17ec36988131506 0x62c05d821b1152 0x22c454d88ab10d6) (w 0x2d6c0aa836106be 0xb041a088ad0112 0x225c45280ff0556 0xd4405f813b0042))) (q (q (w 0x2262de8516803f 0x22ac6a881fb114e 0x225c0aa835f06ba 0x7c41a8813b0042) (w 0x19f404440bb8cfa 0x22bc2de80288113 0x7c53740ff817e 0x86e01088970276)) (q (w 0x8444b801f0691 0x2f9c25783da84eb 0x99408d42898bf6 0x22c4381829d831e) (w 0x200440989dd0512 0x357c3fa8a830df6 0x22644548a670cc6 0x22bc02d88a3111e)))) (q (q (q (w 0x7c05388ad017e 0x86c01088970276 0x55445582750556 0xeec0b3428981fe) (w 0x18dc268889d011a 0x229404d8d3b1126 0x82c09d8021112e 0xe3426d88ab01f6)) (q (w 0x274433289dd0912 0x1f843f28a551506 0x22b405f88af00b6 0x225c09d801f014e) (w 0x9d4155821b0042 0x59e14481551156 0x86e00f805b0719 0x209c31b845f1139))) (q (q (w 0x86c143809b0c9e 0x4ec452828902ce 0x22ac13a8021112e 0x2d207fc0ff02aa) (w 0x3fc453805b0406 0xffc11a40b58276 0x2f9c409879f0a16 0x86c14e88b10a56)) (q (w 0x57c0b8886b113e 0xadc09f80b50eca 0x2fc4578349069a 0x3fc45388ad01f6) (w 0x4ec00f80a71152 0x18d43218021112e 0x3fc45381551156 0x108c1ec89e2816b))))))) (q (q (q (q (q (q (w 0x31c223844500e6 0x1f843888a55018a 0xb5c1e2864b0fda 0x18dc453889d011a) (w 0x62c435820f0c6a 0x209c5ed85f9032e 0xa7437086e31126 0x1c0c1438d3b0136)) (q (w 0x228c4478899114a 0x19ec07d820b00b6 0xd34457867f0d02 0x2d454d8349056e) (w 0x7c05f80a7115a 0x190c01088970276 0x36c3b2401f8052 0xd1418283070066))) (q (q (w 0x16c010889700ce 0x22ba014c01f0276 0x22c445680d30176 0x13d458588a080e7) (w 0x19cc518867b09b6 0x22a43bd80730e8a 0xc1c0198765048a 0x21ac5ad88b106a2)) (q (w 0xd746a881fb06c2 0x225c1a5825f04fe 0xc1400f80290042 0xc1c087805b0276) (w 0x14b2039c13b00b6 0x5541c6825d0136 0x52a05ac33f04fe 0xafc05a8309048a)))) (q (q (q (w 0x2294039801f00b6 0x2ee09d8021112e 0x2341dd83c50839 0x229c31d85b9113a) (w 0x8c44588a9b020a 0xa1c45580b5115a 0x34ec15482271126 0x97415f820b056e)) (q (w 0xe34452809b02aa 0x22a400f833f00b6 0xb0445780bb0b12 0x8444b813b00e6) (w 0xadc16080bb031e 0xe3412e81550276 0x225c039833f00b6 0x67a046c01f0042))) (q (q (w 0x13d461681c70aae 0x3bc0a5813500ba 0x1b042608135188e 0xaa4113808d0d8e) (w 0xe3412e8d3b0136 0xadc160802902aa 0xc2415f820b067e 0x225c00f8073016a)) (q (w 0x16c09d88a50042 0xc240fd818a803f 0x282436a4029860e 0x283c644405b8a12) (w 0x332427f40738ad2 0x1b1a05ac5d7011b 0x198a05dc6c1188e 0xca41cf40bf9402))))) (q (q (q (q (w 0x12ec5b740d3863e 0x92207dcc470d4a 0x3fe130863d0bde 0x3ca082c3650695) (w 0x21320a5c06700d6 0x3c42e80150032 0x3c3b9416790ba 0x82e4c68019002a)) (q (w 0x74a10dc2391715 0x336211ac019001e 0x9d61928321073e 0x6400a800f1185) (w 0xffc595428992b6 0x8447142d78122 0xdfc182889a85b3 0x6400a800f03a2))) (q (q (w 0x31a434e80b103de 0xa7c32c8ced0d82 0xb7e3548b73071a 0xd8c17ac021065d) (w 0xc6616f836f06e6 0x4341178d6d0419 0x13f400681c70086 0x94c1dc8479015a)) (q (w 0x197457c846d0c66 0x1b6c348869b0c5e 0x6c00986c10d8e 0x79c1ba8363001a) (w 0xc6415282df0bae 0x2b634886c08087 0xc642eb8a0b038d 0xb5a106c2df06ea)))) (q (q (q (w 0x2484417891f0a4a 0x8be49588751246 0xb5e4ab83ff12d1 0x2c03681a91951) (w 0x44c01884d886b7 0x30ac252835b03ba 0xdfc47f403183ce 0x69c6b6835b8042)) (q (w 0xea421c8031034a 0x319412382d908fe 0x18bc32e863304a6 0x18c436086db0d36) (w 0x18b41b98363041a 0x2b402182a505be 0xee2018c3190bae 0x1a6c32e825308f2))) (q (q (w 0xa940f382df0db6 0xc62106c3190bae 0x8445e424796c2 0x91c1068011002e) (w 0x10c16f83630062 0x1b1c36d87508063 0xa942eb80310d82 0x1342018c2df0632)) (q (w 0x2bda021c39b072e 0xcb430e820d8c66 0xd22123c0310662 0xdfc12342df86c6) (w 0xc94196861d0aa2 0x1542123c0310662 0xcb4198832506fe 0xcc4196820d0062)))))) (q (q (q (q (q (w 0x12419d420d8062 0xc41988325065a 0x91c106837308a2 0x6400788ca8063) (w 0x3524482420d802a 0x5400e42479222 0x8364bd820c8633 0x5400c800f0ecd)) (q (w 0x643b443679312 0xe5e0dc815486eb 0x159448f845d045d 0x5fc28c422f905e) (w 0x26e21ccc49d1636 0x26e21d0c3e707de 0x8a21dfc3e307d6 0x16ac06e81d5081e))) (q (q (w 0x1e9c2cd89b90cea 0xe841dc87cd098a 0x2c6c561839901e6 0x13521e2c49d0a32) (w 0xaf45f843d3990a 0x8fe11f80a687b3 0x7a1edc5d318a5 0x165435f43dd8706)) (q (w 0xeac5d343e38b32 0x29a1f5c39d0736 0x19d2201c35f047a 0x17cc12444058582) (w 0x90c2be440b8efa 0x103e2448660881b 0xf0a208cd530cc5 0x16a1e1c65b0ef2)))) (q (q (q (w 0x33aa02dca2f0f42 0x149460f44158d2a 0x107e34886e2883b 0x1b52211c28b00a5) (w 0x160c68b44258a46 0x10b607282c6884f 0x10c631a85890b71 0x10de61c82e518e9)) (q (w 0x28ec05683ef18ed 0x107c1f78be48873 0x1b0a228ca3b015a 0x30d434e85dd07de) (w 0x119615c8bf088af 0x11b617082e70609 0x2232239c1f515d5 0x302a23cc8890cfa))) (q (q (w 0x57c03a447b8482 0xee42ec86c680eb 0x20d422d884088ff 0xe0448c44a99b0e) (w 0x3202001c0030276 0x1b0a09dc535039a 0x11744aa44af957a 0x12c62b4856d0a46)) (q (w 0x8d60f780150469 0x2c225ec5970dc1 0x264a150c2a1054e 0x264c1ba42a794d6) (w 0x13760e8830486eb 0x138e22d8caf1891 0x13f64238523106d 0x1406443814512e5))))) (q (q (q (q (w 0x1aba28bc1fb15d5 0x1b1a296c5910b1a 0x62c5c1452f8b9e 0x2c00681748a63) (w 0x540c581048a77 0x3c00c8318820b 0x150e17280b08633 0x8fa26ec1d509b9)) (q (w 0xae4399454b86d2 0x9c4361431d863a 0x1bbc38c81508aa3 0x14222afc0d502a3) (w 0xd2a2b0c50b1772 0x17ec4b0457d857a 0x643b7458592be 0x1daa2c3c015001e))) (q (q (w 0x163e00a800f0032 0x1b021c9c39308fd 0x288436845918d2a 0x168612e82348b27) (w 0xa9405845ad844e 0x173e1b18a37031e 0x24c22e8c3730f55 0x176e494892d0c8e)) (q (w 0x178e0f4836f117d 0x1cca2fec2ed0ce5 0xaa2305c10917fe 0x123a30dc1e503d2) (w 0x55405b467f836a 0x163e4c8858e8d07 0x1a1642b84e712c9 0x208a34ac4e71261)))) (q (q (q (w 0x1a1422e884509ce 0x32e2352c5690ad6 0x8d416f46ab863e 0x1ae651b818b0d6f) (w 0x26da18cc83b0631 0x214a362c86909ce 0x14d444546958d2a 0x21ec29a89668d9f)) (q (w 0x15a42918ab48db3 0x148c36246ef8ada 0x1b3c4db46f38d4a 0x1bbe37986ee8d9f) (w 0x8741138c190119 0x2732379c32103ca 0x15a42b5868508b6 0x7344ba46858aca))) (q (q (w 0x21f44bc88c512e6 0x25720e6c93712ee 0x259441a896119fe 0x161436b46f990ae) (w 0x33b4058458592ce 0x17460f485d08dff 0x2e0a380c35f047d 0xdc65447078136)) (q (w 0x1362384c30909b2 0x13e42ee45b78b6e 0x36c4258470f8d82 0x1a9437784fd12f2) (w 0xc6c05882748963 0x1a961d9850289fb 0x194e0f286531731 0x1dea13ac31b04e9)))))))) (q (q (q (q (q (q (q (w 0xc9430f86ef8b6a 0x1c56160830715fa 0xabe19282af0119 0x339238cc0211261) (w 0x1c6e4148c29006e 0x1c7626d84d509ae 0x322a28bc1e50a2d 0xfcc29847218776)) (q (w 0x30c2391c32514e6 0xedc00580370a06 0x62c0f78a6d0762 0x2e0c6788309056e) (w 0xadc30443b18e46 0xedc2d7808c876f 0x16e2392c635064a 0x29141e78c050456))) (q (q (w 0xd3415f82fd047a 0x564311422b8696 0xebc1f78c32879f 0x2e0c15b808d0bba) (w 0x79405a4727864a 0x117410040b58642 0x27ec3ce42018f5a 0x187630e829f0cba)) (q (w 0x11be058800f08dd 0x119423783730c39 0xc46c98a4b0796 0x143c29d461d8c5e) (w 0x3c1d1450f832e 0xc221d1c01503de 0x28ec2d785a91b72 0x140a2d4c691015a)))) (q (q (q (w 0x13641f285b317da 0x330445f472f89aa 0x1a446dc8a3a8e73 0x1d1e1b98c7e8e8b) (w 0x135426c83e50a05 0x1d463488c388e97 0x27541d6841715b9 0x2c1e68c310a06)) (q (w 0x24b467f882e882f 0xe323a9c9311252 0x1d6e1828b83043a 0x1a8c31084bb1645) (w 0x1d1a3aec6e30dca 0x185e1b986171582 0x1de51680770d45 0x20a419080c103a5))) (q (q (w 0x119458e82350736 0x28dc32087010be6 0x29c160834b00ce 0x143c0e9474786c6) (w 0x1dc0c2450f8c22 0xd2460082ff02a6 0x46c381862104c2 0x1c1a0c2c29d031e)) (q (w 0x8740c542a38546 0x28dc38183070612 0xc84237470786c6 0x1d9605a87228ebf) (w 0x8fe11f877b0c3d 0xd2c13080e30a1d 0xb0420180a7163a 0x74432840e386c6))))) (q (q (q (q (w 0x99415440198032 0x186c1768c208a1f 0x89c1bb8c208ecf 0x31d4575476983c6) (w 0x16f4559477794e6 0x1e0601b8a6c8eff 0xc2424c82210c15 0x2baa110c10909aa)) (q (w 0x344a305cb831b4e 0x1e464d689a50b4a 0x33623ccc67d1a1d 0xb0460c83b70b6a) (w 0x100c1cf479d8c6a 0x194c30481d119b2 0xb0431a8c1907d6 0x161e44085868c13))) (q (q (w 0x14c23d0c1971801 0x14c61b18a3719e2 0xc8c27f81350e0d 0xbc0bd89f68f47) (w 0xc2424e8a6d0016 0x5ee59081150e12 0x18bc0d8826b0c62 0x78c55447b787ba)) (q (w 0x6c468682b90f6e 0x1ede1ee826b0c5e 0xb841c682e50215 0x6c46868aab0c16) (w 0x2d4a085c3dd04d6 0x15ec29a867d0822 0x24a443a892f1262 0x8442989331256)))) (q (q (q (w 0x6c468682ab0216 0x18b43db83dd04d6 0x6c41ee410b8c5e 0x1ede56889728823) (w 0x24b414585350171 0x24cc417892b10ea 0x18d420880b98042 0x2a9c18447c58216)) (q (w 0x343415c811502f6 0x9ac3e283dd0c6e 0x42c20880b90822 0x2343b386c08173) (w 0x24c434a813a82f7 0x8448d89251176 0x1bec32785bb02f6 0x11a41458c810f66))) (q (q (w 0x21d4497892d0a6a 0x9ac0108933105e 0x2e608580b90822 0x6d405c81b707b9) (w 0x1d4c42940b987ba 0x4ee02483dc8217 0x33d45f7417b8172 0x104624e859b0e96)) (q (w 0x2f5a3a9c0a50c81 0x77c27e47c5893a 0x162c190832507d6 0x18b408a871489fb) (w 0x1d9631787648f93 0x1f3e422809112c9 0x59c10982db0075 0x1f4e2178cd48fa3)))))) (q (q (q (q (q (w 0x1ed2116c22d06f5 0x454594437b87ba 0xf162ca83c48f6b 0xe122cac0210e61) (w 0x6bc21443858042 0x10a601885d0835f 0x17822e8c1e90c2d 0xc405a45e181ba)) (q (w 0x2061ee8080816b 0x33e230bc1e90f55 0x72c6224731801a 0x133e0e584ce8f57) (w 0xd32046c3250119 0x846c5416182c2 0x1f5e5398c748fab 0x10da3ecc0211a9d))) (q (q (w 0x25ac0e6443794e6 0x14b62968a1c839b 0xde2398c73114c1 0xebc24243798636) (w 0x10ec21a865c890b 0x1f7624b851b0ac6 0x129431484850cb9 0x77403287dd02b2)) (q (w 0xa9411187d502ee 0xc241d8870903f2 0x1ed402482bf19e2 0x6c43b2862f0c62) (w 0xc9c08a81b5036e 0x9ac2b283dd0f92 0x2c0a0eec17b0c5a 0x2ac2242cc7104ba)))) (q (q (q (w 0x237c16d85870bf6 0x2672314c20b0b1e 0x7523b2c9af0f22 0xbc32082bf0142) (w 0x2d443294791860e 0x182426e8c7302d2 0x2c8406082c107d6 0x18a40fd87908c13)) (q (w 0x28bc18481b11606 0x74403182b70f5e 0xc2418382bf005e 0x18a64fb8327022a) (w 0x18a43428d090961 0xbc0e880a100ca 0x6d40db832713ee 0x45418382bf0612))) (q (q (w 0x5b46d981768143 0x5620d3c115034e 0x20c315843b0a36 0x6d42b280a11822) (w 0xbc0e8806300ca 0xafc0d389f7064e 0x28608a8309060e 0xadc05087250fad)) (q (w 0x28608a83070612 0xafc11587531489 0xd341a5847700c6 0x2820acc9f7022a) (w 0x5ec1ee826b0092 0x59427e40a183ba 0x100c11f834b0406 0xc1c13a832506be))))) (q (q (q (q (w 0x45405082c115fa 0x1daa050c3dd02f6 0x213400e877116ba 0x776130823482f7) (w 0xa72115c0b10d6d 0x16f4658423f8c36 0x24c4417828b0c53 0x18ae010892d1252)) (q (w 0x2b8235bc62d0c6a 0x922392c36f0c36 0x2b3c0bf475384ba 0x1b8c1c6843b02b2) (w 0x1dc11f811b0b12 0xd8c51b8725022a 0x80c20b864082b3 0x35f40b68165148a))) (q (q (w 0x2bf4053834b00ce 0x4541b181590582 0x5660da81b7064e 0x2840ac81b70c55) (w 0x8fe135856507ba 0x3840728b3908a5 0x1ed420bc2cb0026 0xc9c08a823f183a)) (q (w 0x2840ac81b70e4a 0x1e46135856507ba 0x149420e8a1f0d09 0x2814185441d9b62) (w 0x135438d8c1d082e 0x4543c884db09ae 0x5640db8725064e 0x9ac2b283dd0142)))) (q (q (q (w 0x8be010822e882f 0x8fc397863b093a 0x6d40db81b1022a 0x9ac2b283dd02b2) (w 0x1a5211fc0a1082e 0x56411f84178042 0x6d4050856504d6 0x1d7c383423f87ba)) (q (w 0xd8c51b818d0e37 0x6dc39286b7031b 0x18d413583dd022a 0x63438e80a1047e) (w 0x6dc392823f0c6a 0x9ac05083dd022a 0x12742088ca88d6f 0x327c1598ca88823))) (q (q (w 0x36bc20e86948567 0x104415984890c56 0x18dc31a818d0d6e 0x15941358725047e) (w 0x6dc0d881150142 0x1c6a0c6c3dd036a 0x185a11fc363146e 0x18bc11f81e30c3a)) (q (w 0x18b41b18a37076e 0xc1c1d28708847f 0xe1c25e846e8567 0x1de03b82b30642) (w 0x2b84183865519dd 0x10a403b831b06de 0x8ba03bc23f0c62 0x18c43a5849d082e))))))) (q (q (q (q (q (q (w 0x15943bd807717da 0x18b40da81b70362 0xf7408a818d047e 0x634317826b0142) (w 0xafc0d3848480ef 0x45418483070e0e 0x27dc6828452831b 0x3400980e101ca)) (q (w 0xc1c193818d0596 0xc43928115064a 0x16a43a840e1836e 0xc94018830901c2) (w 0x454050826b00ee 0x17ec4bf407787ba 0x3140c38be681c3 0x1fb43f18711145e))) (q (q (w 0x864048864d1296 0x9ac4dd883912ae 0x1c0a0c3c5fb0cfa 0x77413085cf0642) (w 0x46c51b8c010696 0x1bbc18541a786c6 0x5d400d80db01c6 0x92413086110a7e)) (q (w 0xb04053834b00ce 0xb0c3de401b86c6 0x5d633c85190a2a 0x15ec2f382730b45) (w 0x13ac3f089c714ee 0x1045f3422f8bf6 0x98637d84ea8083 0x9ce490852b10e9)))) (q (q (q (w 0x84a04ac2bf0129 0xdd2159c35f06ba 0x62165c35f06ba 0x7bc37f800f002a) (w 0x29cc354835d0de6 0x23200cc263064a 0x47a131c1e5044e 0x32dc05f43878f3a)) (q (w 0x17ec2bd81f1074b 0x23cc208c0890cfa 0x23dc47d88f511fa 0x274c4ee441791f2) (w 0x1f44106441d89d6 0x2644136898888df 0x62c10289991326 0x6440b342058556))) (q (q (w 0x26320c8c2db0b1e 0x8d2102c18b040a 0xd3411c81911076 0x9b6010810b02c6) (w 0x237c0b384750b0d 0x2640e344bd85b6 0xd340b8816303be 0x8e410d84b30856)) (q (w 0x20bc314892283bf 0x86e010892d1252 0xb641ae835f15ed 0x1bc418b84748b53) (w 0x23bc45988ed0cfa 0xc5e1ab835911f2 0x24cc4918ccb10e9 0x14ac23c44758042))))) (q (q (q (q (w 0x1b4c33786d70da6 0x173e25e820c88f3 0x6f435a873710e9 0x248c494810b0b7a) (w 0x42e4988933125a 0x2e0a233c4670ec5 0xb0430f86330ca6 0x8ba30ec62d0ef6)) (q (w 0x26144c3897f1392 0x8be4c1898112fa 0x8bc314c1b907b9 0x2ed4182422f80ee) (w 0x129c3f082ab138e 0x19f42bd85fb0c96 0x23e447a84a78b7a 0x23dc47d88fd11e6))) (q (q (w 0x18ae143838b045e 0x6dc0dc89bb1301 0x261c3cc897e8cab 0xf72337c9831302) (w 0x8be03b822f0caa 0x105a35bc1b90101 0x2dc35b84179752 0x1992377c62b045e)) (q (w 0xaac2448d1b150a 0xc1c384867d1392 0x26044c2898712ae 0x45432a88391306) (w 0x18dc1ee81b70372 0x1bce09d80770dde 0x31c35881250d5d 0x1fb43f2871113a2)))) (q (q (q (w 0x1f2092c45f1a36 0x1f633e853709c2 0x2f243b18539173d 0x3d40d146af83b6) (w 0xaac5db83070286 0x1dd439482dd14aa 0x1ac4302880d1002 0x1abc18a80eb151e)) (q (w 0xa3c1c6835100fa 0xf840928287051a 0x21c4415845f011e 0x22cc47781bf038a) (w 0x224c33e85bd11ca 0x23e447b80b70312 0x23cc47486b711fa 0x1bcc05b88fb109e))) (q (q (w 0x33620a1c6ef0c6e 0x626160877b076e 0x14ac2de805b0f85 0x23dc47d88fd11e6) (w 0x5c41ee887111d6 0x57c1a88579027e 0x7c41c68cd916a2 0x182405e820903a2)) (q (w 0x9d40608c19070e 0xb041f581890e02 0x27c0bb405b8286 0xafc184814703fa) (w 0xc9c08a87b50092 0x84a0a3c05b0287 0x9ec5388349040a 0x11041c48295050e)))))) (q (q (q (q (q (w 0x8262fd872c8313 0x1dcc511884d0ed6 0xa1414b80970ede 0xafc102833f03ea) (w 0x8242c3427586a2 0x237c2c782dd82ce 0x9d418281f50416 0x98440d427586a2)) (q (w 0x261c4bf866f0bf6 0xd4413a898112fa 0x1dcc104884c84c3 0xa5c14280970ede) (w 0xb74105420983ea 0xafc19f820884eb 0xd4413a81f5060a 0xa443408c788413))) (q (q (w 0x116c10782550c1a 0x24c4b388df1946 0x26d446e89970d8a 0xd841ae826b0412) (w 0x273458542098166 0x8244d885a5110e 0xe92104c36106a2 0x19f42bd85fb03ea)) (q (w 0x25f44c3897f041a 0x98410489831302 0x8261b0835d06a2 0x1b3c5688a0f0d09) (w 0x26144db89af1352 0xd441b081c70412 0x51c31f8189071a 0x16a104c05b0882)))) (q (q (q (w 0x342423c41898312 0x20f212ac5fb15a2 0x1934275895d08be 0x17ec12a881b0df6) (w 0x9d62de812484c3 0x21844af883f0cfa 0x19413089a71336 0xa14042802f0156)) (q (w 0xd04102833f03ea 0x262400a420586a2 0x82c1ba84dd0112 0xc140f881f503de) (w 0x2fa00ac945017a 0x1924309867d0af6 0x2e8a05fc5fb0b7a 0x2014332896f0912))) (q (q (w 0x267c4ae88830cfa 0x1e7c54186fb017e 0x2fe12a88131036 0x3ac358872b1005) (w 0xa3414786af062a 0x16f41f0807d08be 0x257c442883f0cfa 0x250c4c5899b10c2)) (q (w 0x19405f89a711a2 0xa1408b80850156 0x262203ec01f0612 0x82c1ba818b0112) (w 0x81403e81f103ea 0x541558341067e 0x2a5200ac3510c7e 0x68c0628bb70282))))) (q (q (q (q (w 0x1a04394871114aa 0x193c09287ed0fc2 0xd5203ec08f08be 0x1cec6c440bf828a) (w 0x68c5db81410b02 0x1fd4394878f0f8e 0x2e8c24486670ff2 0x23c03280bf12f2)) (q (w 0x259c142804b08be 0xcfc07a8117190a 0xc14184863f0556 0x237c2bd820f03ea) (w 0x268c049888d108e 0x23744a889531356 0x9ac1788015136a 0x34242804015803e))) (q (q (w 0x1ca440981a30daa 0x23c3fc8a8300ca 0x25843b282850ed6 0xd0419f80f5022e) (w 0xc2431f82ab057e 0x21042c781f5060a 0x7c00a89b10b4a 0x2854568401586a2)) (q (w 0x146c24485210cce 0x19405f89771746 0x2594142845f011e 0xcfc07a8117190a) (w 0xc2431f82ab0682 0x222c2bd81f5060a 0x268415989a9108a 0x26cc4a789b7135e)))) (q (q (q (w 0xe341a8835d002a 0x8240e281bf0312 0x16c2208147003e 0x8342738a02802b) (w 0x28cc105858f02ce 0xa1c14981f3042a 0xc8418d830d04d6 0x6f413688368127)) (q (w 0x11bc25e81910a46 0xf3c1344141841a 0xd240c9816305fe 0x8e40e380951606) (w 0x140c0ef8be8812b 0xeb41d983a907a2 0x32c04c82690c46 0x8e42158095013a))) (q (q (w 0xc8418d830d0282 0x173a04cc0810126 0x259a065c35f06c2 0x25422d842b013a) (w 0x21a446f8b370472 0x2644c389b11346 0xc8418d830d0196 0x2cc204cc0810126)) (q (w 0x222c4b28685143e 0x6f404e848112ee 0x8e404a81df0856 0x26dc15989a90426) (w 0x24c04c8985129e 0x5418d83210102 0x560a3805b003e 0x306413f8a7119b1))))))))) (q (q (q (q (q (q (q (q (w 0x1dec00a861f0582 0x105a00ac05b0c72 0x1ccc160862b045e 0x34202dc0150646) (w 0x62c4c485bd0af6 0x82c1ba858f05b6 0x16c22081f50426 0xc240f882b70556)) (q (w 0xc8c39982c10212 0xf7405b405b802a 0x18e40da81c30103 0xbd200ac01500b6) (w 0x24a202dc293052a 0x24bc496892b094e 0x5414380211266 0x24a2049c0150e32))) (q (q (w 0x24bc496892b0822 0x24ca04ac3510042 0x25438c40998042 0x24c00a838d0132) (w 0x2560248a608127 0x1eaa04ec093002a 0x179c275821100aa 0x29dc37d85a30bca)) (q (w 0x200440482d1138e 0x359412685db1abe 0x19f42de85fb0af6 0x24944958929065e) (w 0x84499892f125a 0xc3400a809d04d6 0x1c6404983210636 0x1dc6cb4055802a)))) (q (q (q (w 0x24e01082d914c2 0x1a5431f8ca3123d 0x78c1bb81bf1246 0x11d42738922813b) (w 0x2482065c02110a6 0x349c13940d1817e 0x50636986d70cf6 0x117c0a3c63f123d)) (q (w 0x50440d86fb0c92 0xdc406581c5105e 0xe341a8809d065e 0x16f402a877b00b6) (w 0x84499892b0bf6 0x2b1a04ec0150126 0x19dc40984890f3e 0xdb417688750282))) (q (q (w 0x7c13e838d06a2 0x334418287b51242 0x1543bd809d0572 0x84499892b0bf6) (w 0x1bf204ec0150126 0x207429a80cb88d2 0x21d40a0882f1246 0x6ec0e081c306a2)) (q (w 0x27418e805b071a 0x24cc49585fb0126 0x15400a877b0042 0x276010892880b7) (w 0x24b202dc01500b6 0x5402d81678042 0x248c34a810a80b7 0x122423884d48217))))) (q (q (q (q (w 0x19ec6938921158e 0x1f943cf89d10d62 0x280c27584db0fc2 0x6262fd85bd061a) (w 0x64634385370da1 0x142a0c9c46308cd 0x1dd4490814507f6 0x19ec36684e91a4e)) (q (w 0x1e7c4e886b10d6a 0x64c32487e10fca 0x17ec1ab81db0dee 0xa3c45d891b124a) (w 0x5040dc88970312 0x6fc41788750322 0x16f4186810b038a 0x93419188530bf6))) (q (q (w 0x1dec190831b065e 0x15600a805b00aa 0x20bc147819303b5 0x1a242738923038a) (w 0x192435886b50d0e 0x206437d89d10c96 0x214c12680551036 0x249448d88bb065e)) (q (w 0xc8c18d830d002a 0x17ec2de805b0642 0x8449540558042 0x5404c801500aa) (w 0x540b38015013a 0xb6202ac0150e32 0x26605c805b8c72 0x248c0dc863914c1)))) (q (q (q (w 0x26600a80550132 0x26205cc3831141 0x15431c80950042 0x7942394015802a) (w 0xdc4149838c80ab 0x260c31d8186812b 0x6e40db897f10fe 0x5431a807707ba)) (q (w 0x14e41ac8d708133 0x170c020894b0a6e 0x10622f867d0bf6 0xa1c1c683510781) (w 0x17ec10781fb0082 0x102085c45f0cfa 0xe3414381250b92 0x20ac047810b0b52))) (q (q (w 0x71433e884f1126 0x239447481c30372 0x21c447c88ef1166 0x18ec04c88f5016e) (w 0x10600a86350b12 0x23f403b8629130d 0x1adc05b40418082 0x2602020c0410276)) (q (w 0x10447b80770c52 0x10604980150c7a 0x10204cc3210a2d 0x13f2020c0150c7a) (w 0x43c66c839f0806 0x194c1db879d022e 0x18d4160863d0e2a 0x18f400a80410126)))))) (q (q (q (q (q (w 0x34448f4041802a 0x202068c8751256 0x1040df810b8362 0x49601089228083) (w 0x10600a863d0081 0x1dc4c2862911f5 0x5431e804111f6 0x141a020c631002b)) (q (w 0x2db4347896905ae 0x198403287f70fba 0x22440ea81771b1a 0x30c15282230912) (w 0xc241d88709060e 0xc9c08a833719e2 0x18b44bf857b12f6 0x19f4020813b12fa))) (q (q (w 0x6d400a80771306 0x139c18b8b0a8083 0x23b442783850cfa 0x6d4020887111f2) (w 0x1dc4c3404185e2 0x68402040c391fa 0xe5c00a81550186 0x6c40aa4041802a)) (q (w 0x10600a80410187 0xb6403b81b90249 0x1040a0c01502aa 0x26141cb80148083) (w 0x18bc02088fb00ee 0x1dc0924041802a 0x5020c3c2d902ef 0x18bc02080150c3a)))) (q (q (q (w 0xc8402a4041802a 0x54319804080ab 0x28dc1db8184802b 0x5ec465404186c6) (w 0x1f20a0c1c7181a 0x224c438882b0b7a 0x23cc47c884f11d2 0x23ec47788b311ca)) (q (w 0x6fc10783dd11ee 0x46c2fc81410552 0x45c08782a30e4a 0x63438380f50212) (w 0xd8c51b82870716 0x5402086370ba2 0x2b8419086b880fb 0x1042e8807d0e06))) (q (q (w 0x56203ec01506c6 0x2c741cd80e30372 0x19c31b877b0492 0xb0405387470696) (w 0x1f600a836300fa 0x185c35c831b0a61 0x8fa0a0c3630d42 0x20a40e980e30222)) (q (w 0x19e403382490736 0xb04053877b0696 0xd8c03e81410c5a 0x9ec538407d802a) (w 0x327a071c363053a 0xb7c21582ff02a6 0xc8408d81a703ba 0x18fc071870315c2))))) (q (q (q (q (w 0x1f431c8363146e 0x2e6435c40e3802a 0x1dec5f8827f0472 0x38c31c82c1014e) (w 0x541b1807d0c66 0x5d2049c09300fb 0x153c5c140e38a7e 0x38e24e80e28223)) (q (w 0x50613e8d9d117d 0x54e14382990435 0xc3459b845b028d 0x24a4491832f1546) (w 0x2a8a0bac8531262 0x1d6419781750646 0x54010893102a6 0x54e049807d00aa))) (q (q (w 0xc6c0a0c1410eb1 0x59a0bac1e906de 0x2f820a9c07d02a6 0x1b7c33889210a42) (w 0x1eb433d879f1a4e 0x328c2b6860d0bf2 0x248c48f85bd08b6 0x8449889291256)) (q (w 0x18e40a9863f0ef6 0x59c00a807d0126 0x112c333415380fa 0xc24155848903e2) (w 0x424191873309aa 0x24ac429857b0b7a 0x139c010892f1252 0x24c31c815309b6)))) (q (q (q (w 0x5ee03e812500fa 0xeec3338ae90b4d 0x61626a84d70912 0x5ee03e817b0e31) (w 0x6ec1108aa3065d 0x139c01088530646 0x1c64092801509b6 0x312450f8d728313)) (q (w 0x6220a7c14f0a4a 0x1dec03e817b08ca 0x54c00a80930c72 0x30da0a9c07d02ce) (w 0x22f40e480e90096 0x45c0878b1f0256 0x168c0c2802501ea 0x1c5c4e38a83170e))) (q (q (w 0xbc435a880d1002 0x9645d891b0b7a 0x2a8c197836f0281 0x1541358025061a) (w 0x18e4495892f0af6 0xdcc31086e6804b 0x2b8c0ba832f145a 0x21d441780250ae2)) (q (w 0x6fc493891d10a6 0x18e402a81c50386 0x54c04e8021002a 0x1f438c807d0126) (w 0x1e344e8852c804b 0x1f6422285290a4e 0x117c04783ff07c2 0x20bc490891f028a))))))) (q (q (q (q (q (q (w 0x24ac429889710ea 0x842de863f1236 0x27438c865f0d96 0x1dec03e802501c6) (w 0x6e400a80930c72 0x54c0e281c3037e 0xf445de8576804b 0x1f6439884d70a42)) (q (w 0x2484068814501ea 0x225c48f808f10ea 0x189c1b9875c8097 0x2aec2bf88150eb2) (w 0x12c29f85771a96 0x6fc41789270c72 0x18fc48f845f0372 0x54049802509b6))) (q (q (w 0x1f40a981c5105e 0xad45d0404b8042 0x344294878b01ee 0x23c22f87d9088a) (w 0x1384274814507fe 0x21d44178921123e 0x24944958853112e 0x1c6431c80210c7e)) (q (w 0x94025865f01c6 0x6e40df81c3038a 0x24c31c877b00fa 0x1f40b38153002a) (w 0x12e08a80b8804b 0x9601286330125 0x9400a86350081 0x23b401d884e80fb)))) (q (q (q (w 0xc8c0ac83dd11f6 0x28f433d8521061a 0x3fc1248d7b0c22 0xb04053834b00ce) (w 0x9431a836300fa 0x10201dc187002a 0x5401286350036 0x298401d81bf0372)) (q (w 0x9431e803b0372 0x2f2200dc0250c5e 0x109201dc8d11286 0x1ed2020c52317f2) (w 0xda4082407d8582 0x8f40824093869a 0x55c3b740938126 0x1e6c66b409d82ca))) (q (q (w 0x5940b4877081a3 0x3de0728b9a81c7 0x3fe1f283e90279 0x18e259806313ed) (w 0x320a060c61f0181 0x9041a74105801a 0x51660a83b88283 0x13fc3288a8116c5)) (q (w 0x17645bd4153837e 0x5d616186bc82b3 0x1cd20bdc4090a29 0x5ec591418582d6) (w 0x62627a804282f7 0x2bc20c6c29f0469 0x3b43ba41918a26 0x17ec01d4193825e))))) (q (q (q (q (w 0x60008af28077 0x33820d3cd79069d 0x4aa0e1c9b90086 0x3ac6c241c981d6) (w 0x1daa0efc12b025a 0x74a0f7c16502d2 0x2940d541f3848a 0x35cc4bc40a58226)) (q (w 0x25c2102c9ab12ce 0x44c64242098f6e 0xeb41d78558841b 0x244100856a8423) (w 0x1284163420188ba 0x19e406e87ba8427 0x35ca10ac4d5182a 0x2bc210dc5fb0b26))) (q (q (w 0x16ac338422187c6 0x2602117c4d10d7e 0x6ec28140e181c2 0x8fe1ff8b2e847b) (w 0x19c2126c3ad191d 0x18f43bd8da10426 0x177c5d5865c8427 0x1dec3a2828284ab)) (q (w 0x178c109863d064a 0x1562109c6910062 0xea41d583eb0312 0x2d0c1608b7484c3) (w 0x2bf456f89e484d3 0xa460dc832a84db 0xa14bc3970ab9 0x562ae80150372)))) (q (q (q (w 0x6ce31e83dd0365 0x1f0433681530005 0xa5c0dc81b30442 0x157400a84f51502) (w 0xaf411c80b0802b 0x6ce22e89e082a7 0x32ca14bc7df1775 0x22c2af42a388f6)) (q (w 0x11142838d73009e 0x15ac3d68a550f3e 0xd2a154c3ff08ba 0x2bf20a9c34d02a6) (w 0x74a15ac203022e 0x29c635806702b6 0xb462658a8a858f 0x269216dc0c30029))) (q (q (w 0x74c1a442dd88b6 0x11ec15189f502b6 0x111c1ff82dc82b7 0x7ec18242a38892) (w 0x2c7216ec2c101a6 0xb62168c2c105a2 0xb6405082f586b6 0x6c424743159246)) (q (w 0xc541b082c7062f 0x5401081bf0c7a 0xc5415a848e858f 0x6fc31e81b10042) (w 0x248a163c2c7002a 0x1e9437d8c6d037e 0x24a41ff85bd0a0e 0x24ac499892d1262)))))) (q (q (q (q (q (w 0x5218ac521123e 0x55c53e431d837e 0x56c06080028647 0xa060c3610ef6) (w 0xc540d880c104d2 0x122416d80150042 0xb1c3bd87a7174e 0x6b45a182568183)) (q (w 0x2dac5cf8db10cf6 0x16f40df896908b6 0x25cc4bb896f0bf6 0x25544bc892112e2) (w 0x5401085210182 0x306163877b05b6 0x1b0c35f80d9140d 0x204c368867b0ce6))) (q (q (w 0x122425085070f3e 0x148427a854d042a 0x56e0d8832a81b3 0x254197819d08d5) (w 0xc945ce80a105b2 0x17ec06c892302b6 0x24ac499892d07fe 0x3663bd8927123e)) (q (w 0x54a0d6c24103a5 0x54e1b0846b032e 0xc742ac83b50216 0xb6c00a802101b2) (w 0x304163877b0f4e 0x25b40a9801481b3 0x30401080d91242 0x30616d82c70c82)))) (q (q (q (w 0x12fc5bb40d98c72 0xc5c00a410b8972 0x131420240d981b2 0x6c06c41538972) (w 0x2ddc3348220842b 0x45c0f985f684d3 0x7ce13682691926 0x17cc05381991601)) (q (w 0x84400a81f305a2 0x18b431c842f0876 0x18d406c81530ab2 0x560608215063a) (w 0x5449180a100b5 0x304010831d01b2 0x16e31c8b5e802b 0x28647f863d16bd))) (q (q (w 0x140c00681011951 0x2e12060cb771922 0x18cc0da892d0d2a 0x1e7c1958b5f0f5a) (w 0x42c06084890a0e 0xffc29080a10ef6 0x23fc48f89211256 0xa4412680211246)) (q (w 0x84c5af40a182b6 0x8447f80a1002a 0x16e01088ff00b6 0x1c82050c2970cf1) (w 0x335c28385030206 0x1eb452a879f137e 0x3061ff845b1892 0x74a06cc6f912ad))))) (q (q (q (q (w 0xb7c1a582410a76 0x4061b184a10cda 0xd8c45f87391975 0xa9414f822a8207) (w 0x156c21a843b04aa 0x1dec085864107b2 0x541b18a37144a 0x40c08080a082a7)) (q (w 0xb7c3358d188143 0x20d2080c5f30bda 0x25744b0885719b6 0x56e4ab8965120a) (w 0x216c32a82751071 0x6660db897d1302 0x7ce34284a914b1 0x6dc0f981991309))) (q (q (w 0x12a4544882c8333 0x2443e788391046 0x135c1dd815b0332 0x6dc5bb8cfd034a) (w 0x18b431c83630a06 0x6662cf890e82b7 0x2c20c6c2a50319 0x6e405041f3852a)) (q (w 0x18cc1b18a3709e6 0x48c16f42118efa 0x2ddc050866d0092 0x2fb4108824d0a06) (w 0x18f4319877d0206 0x23d2050c01500b6 0x1a5c060891106fe 0x54c317810307fa)))) (q (q (q (w 0x123c0dc8879049a 0x148405086190ff6 0x2c3a050c05b002a 0x1df43818aa307b2) (w 0x30633f8139036a 0x2e24427831311f5 0x93433d815b11c2 0x2fb40dc81b719d2)) (q (w 0x18e43168101091e 0x148406080a10c6a 0x28602d801506c6 0x20b4060c3ff0365) (w 0x30041c082431222 0x123c263801f14ea 0x6c40cb81bd04ae 0x5429080a10aa6))) (q (q (w 0x89421c40a180b6 0x14ec08c8cf28203 0x8ba08cc1b9144a 0x93467482210972) (w 0x7746008b8b0232 0x1afc58a832d0666 0x28dc21d8c2d1476 0x16c01883631a32)) (q (w 0x46600a80a10d22 0x2c4c19681dd0f41 0x28e451b8be508a2 0x155c2aa855306d6) (w 0x16c05086910232 0x19c053405b802a 0x6c02d40a198d6 0xda416e839e8233)))))))) (q (q (q (q (q (q (w 0xad40eb80a106ca 0x1a4420284a11a2a 0x34c3f48a3a8143 0x1014050877b0a96) (w 0x2863488d150582 0x18f43a286390ef5 0x248c03b82d90506 0xc940188b1909e6)) (q (w 0x46434880a1124e 0x56010801500b6 0x10c2b8823d0ab5 0x1a441d483ab074e) (w 0xe741cd82610ce2 0x42c5e84015802a 0x2b5402dc01516ee 0xcc46648d008143))) (q (q (w 0x34e01881e50bae 0x2c5208cc2b90dfd 0x13d436141238d26 0x56e257857682a7) (w 0x65e26f84e50ee9 0x6ce18f8d9d0d85 0x177200cc3630031 0x4dc077421199e6)) (q (w 0x1740cf84c305c6 0x57c009834d0696 0x11e1f8804681df 0x146a09bc1610105) (w 0x36c1a7416182da 0x18dc3e9419f857e 0x8562b9821388aa 0x1b0426d85bb16d5)))) (q (q (q (w 0x10bc20942218d86 0x8be6bb8c3c844b 0x143211ec6370ef5 0x1ac21e42558922) (w 0x5641dc405d80ba 0x72c0e785ea80d7 0x986291856882b3 0x12d2134c3610699)) (q (w 0x136c576426d85ce 0xa0e196859084eb 0xb22091cbef0245 0x1a6c0bc429181ca) (w 0x19320bcc5770dc6 0xa5e2348c811a6a 0xb940c7846b0469 0x22fa15ac239117e))) (q (q (w 0x14ba163c1e90d3a 0xd2202cc059188e 0x17f4168c34b1042 0xaf40f4862d0796) (w 0x127c24e82c885b7 0xb8e30d838c85bb 0xc561ab83590de1 0xd2417e8aa30315)) (q (w 0x3c218ec1f51322 0x90445f876b05d6 0xc741218239046a 0x3c60fe81f51322) (w 0x3c41b283690b1d 0xb9c18340f183ea 0x7d44c8818b0b1e 0xbf4220431d86be))))) (q (q (q (q (w 0xbf618e8239068e 0x62c2c7831b060d 0xbf60fa899105fa 0x6a090c1730241) (w 0x4860908173864a 0x5cc00d8437060d 0x4843b58067014e 0x7f4078831d05fa)) (q (w 0x19e0b9830903fe 0x3c618d83210b1d 0x3c411c835f0691 0x92078c06705fe) (w 0x34ec14240258c7a 0xd244c8894700c2 0x1dec58e4121869a 0x90c60c81ff019a))) (q (q (w 0x45c3b540cd8482 0x19a087c067021e 0x20144b942fd822a 0x26c41fc888702f6) (w 0x1fdc5b68c0106c2 0x18e44d2857b0cc6 0x22ac0878241133a 0xadc15589ad05fa)) (q (w 0x19ec4b083050682 0x5ee0788c19157a 0xd8409a8b7d038d 0xfbc1138285012e) (w 0x18f40bd86c30d82 0x90403389910c7e 0x3c401282fd021e 0x19c220818a80cf)))) (q (q (q (w 0x19e07883051322 0x19c12080130241 0x3c418282b7021e 0x36d459a858e80cf) (w 0x90403381f50882 0x960788025021e 0x250a033c7850a31 0x3c61c883950bca)) (q (w 0x1932087c381003d 0x7ec12d41219aaa 0x168401483db044e 0x1e220bdc32504ba) (w 0x116c59b425b848a 0xc762f081aa85fb 0xc864c38d3112cd 0x8b61168aef019d))) (q (q (w 0x19421e8c2d00d5 0x2ac31281230906 0x18e43be863f005a 0x6c40df819d050a) (w 0x2bac0de8d3b0336 0xc2406e863306ee 0x254c53980b103ea 0x147c265819080d7)) (q (w 0x176405f89790a36 0x117c506808d111a 0x22c404b8065108e 0x2140168a13190a) (w 0x254c06e80f504d6 0xd0416083371362 0x18fc4b386391356 0xb0405d8227050a)))))) (q (q (w 0x7d4184863300d6 0x232a035ca730162 0x1ea4461877316d6 0x13d40e384cb012e) (w 0x136c1b081a9026a 0x175c01286390b76 0x2ec1118309005a 0x29a4254856a811b)) (q (w 0x20743948a190346 0x7c3d486d5103e 0x25c31f8d4b0aee 0x14741b08351010a) (w 0x12380ca 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(1,16912924830),(4,14794586003383372562438),(7,1026919682631073927),(10,133605495619790),(12,1121500223614935217),(13,2031799),(14,657604719695413264),(15,1294366),(16,59),(18,1080966727188471920),(19,13023964328121953026096),(20,69823878640316744065187990),(23,101167351849095),(24,16980582641),(29,579393721486876025016562384936),(32,4612208489316584456252),(33,1769667),(35,977373488317800582),(36,1515679),(37,1008906931979157551),(38,1058466323049701515),(41,37783101309053563100954672),(42,1089973376687399081),(43,124824321182498850242396171),(44,76171514204273961841655988),(45,69521389070625237016051906),(46,8707854109071897878667),(49,66195625441946408410366091),(51,9150688562879261024410),(53,2810232854471450480391780990058692139615076476),(56,15680295474736128458800),(57,37783396492990289057349692),(58,68915671624569631903293579),(59,12281716783),(60,37783101309056312685494320),(62,133603213631647),(64,1135039062526509214),(65,1090000867967975594),(68,309521584070648513799190446118),(70,12656163645203973630234411931246431227731505920061651513630845),(73,76472970648196653763477643),(74,101166815223965),(76,1089998115900416169),(77,8412557571359201697937),(78,6899798441129537486876),(80,569521335145023207764584366274),(82,113810125045895),(83,1094478076094898346),(86,1139547611231748280),(87,927837191354318991),(88,1026919683100868776),(90,1121529364296949929),(91,1135039062526509102),(92,123155906297903),(93,9298280542513306992820),(94,101167352135827),(95,264946674421302464850604245006),(96,32342344757422828875407377),(97,1974429),(100,25942769225118331704216396750799578304220217090054),(101,1932106369059225617),(102,73449143452635238231269527),(104,12802522322347705884742),(105,136905439977641),(108,5030631862445970944682165109637176),(112,8855491120847081283680),(113,9150427321111833264248),(115,1139544862318100657),(119,8117544776917985763467),(120,199027308986435),(121,133605361270938),(123,116010826260627),(125,1135041812513587335),(127,7416487435122425118868),(128,76473745663680668939722921),(129,626472622282310626644030046360),(130,1089990970483851399),(133,8486497686535857045698),(135,1294391),(136,8486331036855090684078),(140,73449032767664997121982584),(141,9335169527061367193780),(142,963152110539021030930667094022),(143,73450729886136926427553966),(144,34156139261164601313984526),(145,12656108458902056749569079624721126318238004148559448162336790),(146,15033909344),(152,386607293668238145668766643469147292467217),(155,4908927502814793152104576526303388),(156,1515673),(157,1515567),(160,842270998598467723),(161,102816619552927),(162,75264044941186861096255672),(163,102266326073402),(165,133605361016971),(167,34156102444244244965580829),(168,1338782645162543749576811622776838),(169,136905574064312),(170,1974430),(172,199018785882147),(173,75264561508571018922795192),(174,707150362641645626),(176,990912328102273183),(179,16107651184),(185,1515703),(186,133605830877331),(187,123157786058799),(188,5132066192780510480413265766138044),(189,5050891988524526269878796354461867),(191,1026942225169875094),(193,9150404784419448447030),(194,990912328437588107),(195,123157786058926),(196,16711950531),(197,8412557571359201657000),(198,1085492866602901675),(199,626472622208523650349258932396),(200,5111783787408652626005326196048072),(201,555387347823282905212107462991795080863752),(202,128655075557482),(203,123314123386405014953541657),(204,8486321986767700803623),(207,842273747041968275),(211,8080516175283382116506),(214,7158178969948368552070),(215,95667310641286),(217,1121515066753458342),(225,73450766964291902237212876),(228,84628054252211733247762454),(230,58657297095320941465881648524662882392),(232,873790146729820294),(233,873792345753075846),(234,873796743799586950),(235,124804368777350),(237,14905419600110310195234),(238,1067478468093370536),(239,25577393810344079191474197003519500690074068238353),(240,873797843311214726),(247,8855279415932480438384),(249,8412526043962652614828),(256,3579082724901046837265),(258,856730678146176996341057290266),(259,5132063722038993922395282962063532),(260,940906974040123966614305194044),(261,1053941280395296874),(262,873796744672108682),(264,1080992019109970070),(265,8154397743114857177230),(266,8302030242499689406606),(268,8265069165717538734161),(269,309520072839559989372977274906),(272,5050924161663637098393974042493007),(274,995415378242396298),(276,8597218685024296616130),(277,9335079424828491792552),(278,38718430767252305214373520923239219334),(279,8929070911222122463402),(282,1026919682631098536),(283,10994736881380318609451),(286,15436898511),(287,109412398870107956041179215),(291,827014676003959742973000204302),(292,1053937981860438154),(293,1053944578930204810),(294,1008927827197239452),(297,136903225057464),(298,12765664862996902658067),(299,119858982535258),(300,82209907568657337390530567),(301,1058449279075737739),(304,1585335794821455960),(305,9298280542510018601129),(308,102815746990234),(310,136904768463029),(312,9298262511619103187123),(313,8043618171438351753274),(314,874060927979944469309990576208),(321,136905507012789),(324,927840490828922958),(328,1089987120515678387),(331,911230263721060706249397895185),(334,626472622208523650349258932401),(336,8892357563211104788625),(337,827016490425324027076103684110),(339,15369650290),(340,145656971797817566969107077688709412519953),(343,9298280542513306984598),(344,100067302817846),(345,1116996623987441784),(346,42041744304103997614817558432329359531),(355,9335174029561348718773),(356,1089971177462849682),(357,1089975026223218802),(359,100066161991759),(360,8633923006042299809964),(362,1914160141344309296),(363,8265123242997524987979),(364,12483674158),(365,1094507213153018030),(366,986404329086156979),(367,139100771729578),(369,8855283933277748314256),(372,13577366650333239574576),(378,12483739822),(380,4169432588351825379376),(382,36574175471427284128694297),(394,117270416639030957860732957),(395,12215238813),(396,810742502202146832),(398,6936818032266620067982),(400,827020116834338899993043746830),(401,842269348257308807),(405,12483739806),(412,136904768757943),(413,8929070908473007734942),(414,86867861291024),(425,13355924648408021327914),(435,1035926881885814886),(444,842273747780362407),(445,133602676687006),(457,42041886280970014250817021570335572137),(460,1094500068474699926),(463,124806650757288),(464,133606300934345),(465,1026919682631073959),(475,1053945129424298158),(479,133605361328329),(481,252561531298705554139634548742),(482,133606300934298),(483,1000293334364073782189368819741),(485,1974499),(489,7969939302428915613830),(494,1294383),(497,16711983320),(501,138555110088899),(505,1121528810917257389),(508,1135041812513841332),(510,131953610571888),(517,124806113878154),(518,9335110967618539217053),(519,1666447868389384290),(522,136905506881717),(524,1053962173398212746),(526,36574286196933771584536624),(527,1139547611231649980),(528,564557181948496944749679534214),(529,309519165923766788923020664849),(530,14020088509750865256508),(531,9335174031210683621558),(532,139104463233197),(534,950361788171845811),(536,1089998668676251814),(539,623997044361407791257462661287),(540,76473745663680668939780273),(544,102816686661805),(550,123709353738286),(553,4178656753193337445729113929236614),(555,626472924366146514227314466984),(556,12416630958),(560,12483739801),(565,136901815558313),(566,103916131229862),(571,1053937981860438159),(574,1058448728716075162),(575,616563056305785725889457619113),(577,1080987069898670224),(578,102816686645402),(583,12215238814),(585,8634062630277010899082),(586,194620672491619),(589,1094498968963555482),(593,601707171482019217629267410998),(594,1089990970819895442),(596,1080977169931051089),(600,871585959134110393705593700449),(601,986391685037899935),(615,247606446115881703097323814922),(622,7158165463545855164550),(625,4169432588352093806640),(630,103366442475691),(632,1026940025743884441),(635,1121499123834814637),(637,67705712620638843091812430),(639,136904768684215),(647,8855504605810728960144),(665,819742550939803702),(669,981871590655615111),(672,9335079443522806939842),(673,1103507265045233832),(675,136904768422005),(680,623997043402050974995499638963),(686,1135030266232520860),(688,57491443542417847953778846112267059206),(695,113811667730478),(702,1094478076094881946),(704,14942159955973048975366),(706,940910601039015841510602686524),(708,16242262243),(709,125903880405126),(711,1080962878159519856),(714,219905949810718),(717,133605361385607),(720,1026919682966642856),(724,103915527143470),(726,1049464069583937707),(731,127007687237782),(737,34155069318466083049578510),(738,1121529362753642697),(742,13282196222757367775272),(750,1080992019110232232),(752,103366643605651),(753,1139544862251368629),(773,599232499111769452597506064552),(774,4464634540575601393744),(775,1139543212648267963),(776,139104060407995),(780,119858982666330),(781,1080963428250927248),(785,1135039063399416012),(786,1135039063399415980),(787,1080994218401956012),(803,13872496542763753201720),(808,136901480038566),(813,15089733908562725388294),(831,12215238809),(833,1135030263077912622),(834,106394622792125097779667036),(838,13724918087124272185396),(839,1135030266030686301),(842,9150422813660022513722),(849,1117027414004367540),(850,9150593986187239162008),(851,1135043461982617780),(853,1139547609419407541),(854,1139540463198101691),(876,9298086840441269624910),(884,14351864145614343323654),(885,837769597994287247),(886,14499438098204019736582),(888,14315123789751604543522),(890,14647165183078376472610),(891,15089887040847405711394),(893,3481969),(895,6789212565475876470904),(897,139100771778736),(898,129359047465727611898249228),(899,9334894775594703487126),(901,6715263404610951700495),(902,128106997809320),(903,75264635363109005356892328),(904,3547409),(907,3547417),(911,3547421),(913,75264524637584925044097192),(915,5111783787408652625982783657197736),(924,9335151511563211866289),(926,3579078226249758515226),(928,163425616307353245215308726278),(929,3350827),(930,9335174031210079256727),(932,3547439),(933,9150593983438795243670),(934,1094478076094881962),(935,128452353245149422426865676),(937,1053939631262097546),(938,3547447),(939,1002755310541218761608228102150),(940,139100503318704),(941,8486349051803691532462),(944,3187043),(947,75264672256571311836741776),(948,623997044029123177712020955292),(949,1080944184179867760),(950,2028448957264014187361744988487686),(951,702641815480746012),(952,1116972981198831736),(953,1053922586415644778),(954,15052993570294320398402),(955,5111783787408652625982233968566452),(957,15705358563),(958,1859759),(959,111225640025575111036100625),(960,1035937327380496551),(961,136355885244595),(962,136355885326525),(963,8486321992267675230262),(967,3481935),(969,100067236249616),(970,134704335896755),(975,3383643),(977,76473745614111932826353817),(979,133605831188693),(980,9298167934925336166493),(986,12282380447),(991,6899902026121131114550),(994,133605360787591),(998,1026942225639629000),(1003,623997044361407791257462669479),(1005,3579082725451138416654),(1011,4169450606599229636687),(1023,8929066404873044705419),(1032,133605831123122),(1034,130307229155533),(1066,118761350373583),(1071,9298212923638247186507),(1079,8633918497494601515146),(1084,123157517549664),(1101,1085467577835462710),(1114,4169401058206027431950),(1116,819735405792378934),(1118,837749804301860922),(1119,9335151511563211866284),(1121,927821796849270862),(1123,878300895263449260),(1125,1008886590141939808),(1126,34156139369251542462447686),(1135,1135006073687965820),(1178,6936818044362321772691),(1180,960675626661731354803788120098),(1244,133605361385670),(1248,1026942225639678146),(1253,819754099772031134),(1255,6420237140058287759494),(1256,3449209),(1259,4464634536726975152184),(1262,13872496542763753201752),(1266,73450729886136376067539078),(1267,133605428519114),(1268,1026940026280878283),(1271,133605830647955),(1273,1585329197751664657),(1274,8965991420966902775942),(1275,100615985512590),(1289,76168193357941247314985006),(1292,3514721),(1293,819754100107386934),(1297,1134987379708313724),(1298,9335079445721964413122),(1299,1657454966879428688),(1301,16980418780),(1302,1117027414004408500),(1303,3416445),(1306,14315123807345938333762),(1307,16980418748),(1309,1139547611231617208),(1310,102816686686381),(1311,133606032556210),(1312,139100771729562),(1313,32342344757422828875538449),(1315,842260551895662682),(1316,842269348257251467),(1317,1597590),(1319,309519165923789313520106438673),(1320,8412728729038447386818),(1321,279807093823638639888784769041),(1322,3383631),(1323,1094478076094660755),(1327,4422065477593258662771390460035211),(1328,12483674270),(1330,783706608773414958),(1336,102816619602090),(1337,16711983288),(1339,3383659),(1341,1116994424628682904),(1342,96217939001479),(1345,3383667),(1350,102816753819802),(1352,131953610440816),(1353,3122240455364105195389349438561857214248787978),(1354,16616688715103144019930474951534026758),(1355,9187573047675716051094),(1356,13872496542762679066649),(1361,139100570378413),(1366,990912328639144095),(1367,87421510336535),(1372,3481963),(1374,134706416558269),(1377,14698438810),(1380,932332543839166510),(1381,139104597278907),(1382,6752292044734167334958),(1383,133055739748507),(1388,14094229639),(1393,1026944424662892738),(1394,115462613680263),(1395,9187505493132019597506),(1397,8929061902373466046630),(1402,127005270589486),(1403,810743601982406702),(1405,9298280542513307254996),(1407,136905573728361),(1408,1094477526070542490),(1409,102815948423322),(1411,9335169527061367455961),(1414,133605361385622),(1418,136905573990569),(1420,136905573990583),(1421,120410617782426),(1422,1094498968359362743),(1423,84629271881429188815798289),(1425,8634067138824709456076),(1426,1121529913046163637),(1427,986391685037965471),(1430,34155733486843123370377230),(1431,13356005721448725102666),(1432,104576031414278396255133725),(1433,851283146125410358),(1434,134702725243050),(1437,12765709902292852490266),(1438,3579082731499056414794),(1444,1589814654229102662),(1445,3579064711052628934726),(1447,13577312604388730871887),(1448,8966176068551893532811),(1450,1035925232752582790),(1452,932332544376094859),(1457,1080992019110232231),(1459,837769598330044584),(1463,14497235079),(1464,4169450602750334599185),(1467,8486475166888452751554),(1468,1878135743177392220),(1469,1121523865061089449),(1471,136904298954960),(1473,8486331036855090659496),(1487,37783212016548400826384464),(1491,9298276039463033012434),(1492,12349472829),(1495,127008090243279),(1496,5111783787408652626005325860470984),(1499,12322888955985366491143),(1501,7969939295830436675730),(1503,1139547610761617589),(1508,2535581007851665260734022372622370),(1509,1666430276203339874),(1511,13577366650333239771216),(1514,8929066404872709161106),(1516,1522279351784644626),(1518,12766119727110164136007),(1521,100957333674368742474727496),(1525,15503638686),(1527,133605831155925),(1529,1585329197751664719),(1536,139100771664026),(1537,986391685037965469),(1539,1089975025887764626),(1540,9335115471767922434203),(1542,1058449279075721355),(1543,70729097265498520244568235),(1546,136903292166328),(1552,136901815623856),(1554,1589839395187032124),(1555,4612172460518827057181),(1558,1121521666105114818),(1560,972886384183664778),(1564,9187577558973266985127),(1565,1139547609687875765),(1566,8929070911221921120426),(1567,626471715514145429128184512692),(1572,1585329197751697487),(1573,8117553796213009563823),(1575,1135041812513849533),(1576,1121523315305275561),(1587,130306826453197),(1589,1094478076094898330),(1590,111225787599529900205940815),(1592,102816686669997),(1597,1080994218401956011),(1600,1585329197751697425),(1602,873796744135131270),(1608,8966135548799832473746),(1610,136905506963669),(1612,851282596369686674),(1614,1094477525197996179),(1617,4169450606599229603919),(1619,1089990971155439762),(1620,1035943376841785478),(1621,84628054112583101765001223),(1623,1589832797848731696),(1624,4169432588351825117201),(1626,1094495120471482569),(1628,1139547609419415733),(1630,1139544311153000629),(1634,12348530737),(1637,4612172460519363936285),(1639,133605831172274),(1640,133605831172277),(1641,8966135553747634798738),(1643,12322906976431257542726),(1644,9298276039463032750258),(1646,981872140075745370),(1652,76473561110659443088392348),(1654,15369437304),(1656,132503702012077),(1659,136905573990589),(1669,7158165463547197513866),(1672,85837127803408787347546131),(1676,139104597409979),(1677,13577312602188029493265),(1678,842274297401966763),(1680,842274297401966747),(1683,134156727894235),(1684,1139547607473193129),(1686,1585335794821431325),(1688,12322934001327489499150),(1689,3579078221851175133210),(1691,579413066993516285054074077322),(1692,1026919682966675591),(1693,68915929865480813361356946),(1696,100067303014454),(1697,986391134678106271),(1699,119859251167322),(1700,12322906976431257542670),(1701,1080981022584717456),(1709,309519165923762284772831928334),(1710,76473487157030168680571050),(1717,32342344752912628822786065),(1721,12765628834750780792858),(1724,986391134476787871),(1734,8264857502583775559738),(1735,1121515066954801302),(1736,8264979100320718872634),(1738,1035943374761410694),(1739,102265252479034),(1741,4169450602750334590993),(1744,1099011912761753775),(1748,12617908383),(1758,309521584070576447957271765017),(1759,2535600817008393658009086796701713),(1760,1585320401054588945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1864935 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dfa0cdc383016d 0x2040e280af089e 0x674091806a833b 0xcfc1a083ab190a) (w 0xe340c88bb107f2 0x314411385d90e06 0xadc16081e3016a 0xbfc539802d01ea)) (q (w 0x48e58c867b09fe 0x30041fc8baf0e4d 0x26c05480af00c2 0x31c42208cf104ba) (w 0xb0458c81230162 0xbfc539802d056e 0x2a40308b02815f 0x31c4220825d0136))) (q (q (w 0x29cc01682b70162 0x1334218412385fe 0x18460041918ba6 0x34a404d89cf0152) (w 0x18427a808080c3 0x48c05a82ff14e6 0xb6160802d015e 0xd04035863f0119)) (q (w 0xa542358703067e 0x48c0f18191005a 0xadc15f82c1015e 0x1542016c30305fe) (w 0x2ec2ee83af07de 0xb2030c2b70582 0x454016406b813e 0x62403b88ca811b)))) (q (q (q (w 0x2a615f81d514ca 0x7ca057c33f09d9 0x2a405782850882 0x162c18182ff056e) (w 0x1c8a046c08d057e 0x89c28740a9816a 0x34ec68e8284815f 0x23608b808c816b)) (q (w 0xb0401880590151 0x16617f8633056e 0xc0c15b82bf0169 0x23417f8a73002e) (w 0x1292054c115005a 0x113405b41178976 0x2fc438412384e2 0x20ac0af808f08be))) (q (q (w 0x1c0c0bd809b1802 0x29cc04680f5056e 0x23a402c88f705fe 0xb042c481151126) (w 0x48c0a940bf91ea 0x48e02c82ff016e 0x5ec47581711801 0xadc1608589017e)) (q (w 0x234091870314e6 0x2fe31a82ff0152 0x13d404180af0d8d 0x303460081c700d2) (w 0x19043818363048a 0x48c381809b017e 0x16404682c10152 0x42417f8a73022a))))) (q (q (q (q (w 0xa14113806080d3 0xb0405d806b0c7a 0x16418182ff056e 0x3ba035c08d0482) (w 0x91409b40a98aae 0x4541ee8068815f 0x329c08b86c280d3 0x12a410c8980817f)) (q (w 0x56c1fc885481df 0x164040815309ea 0x45401680b500d2 0xc0c046801714e6) (w 0xadc17f82c1057e 0x89c31d80608103 0xb0405d8081071a 0xadc17f806900b2))) (q (q (w 0x93438686c68103 0x5c40e386e5026a 0x24c2d080750a1e 0x1d61b1870314e6) (w 0x1e8c61680a9038d 0x1d40f1822709fe 0xd8c3818a73002e 0x289429f85c480eb)) (q (w 0x26c03a84f502f2 0x2d404083630e06 0xadc15f82c1005a 0x16404680170606) (w 0xbfc5398069022a 0xca42eb80ba805b 0xc24014843680b3 0xb04058832900b2)))) (q (q (q (w 0x2baa014c02d056e 0x8d202cc21d0202 0x1922034c21f151a 0x1e203ac3d507ae) (w 0xa2416389670db2 0xa1c14a82930712 0x1c0a040c95f12c2 0xd446d4408d8092)) (q (w 0x15ac3d78a2f0b0a 0x247c040808d0db2 0x6dc25481b10042 0x20631c81b912ae) (w 0x2594189863d01b1 0x215c0dc81b70102 0x7c31f8633036a 0xb4415e8af68103))) (q (q (w 0x23614f8389054a 0x2da049c63107f9 0xdfc47481b90c62 0x1b1c2d68c3c8153) (w 0x1241c68a3b1972 0x23c426d84e711f6 0x6e4476867f109e 0x2c601088e306c6)) (q (w 0x15ec5418bcb05a1 0x30f447987ad04ba 0xb1c31d89f30cf6 0x23d401888f70e72) (w 0x23e401088e306c6 0x30f40c6829c816b 0x18c430d40bb86c6 0x20ac47880b50176)))))) (q (q (q (q (q (w 0x2c40dc88ed036e 0x238c1b18049071a 0x16f447d40b58042 0x23dc47984391962) (w 0xa1c05a808d0c76 0x6dc4158049071a 0x238c1b181b911da 0x18dc05480b10042)) (q (w 0xbc41bf808111d2 0x2b244fb4081803e 0x1ed401088e3057e 0x299403e8104811b) (w 0x5b40b28169159a 0x7c01088e311c2 0x1f404688e080fb 0x1f6040801f11d2))) (q (q (w 0x36340b682c10209 0xc1c0dc89571246 0x69400d83250042 0x248c15f84fa811b) (w 0x6ac0dc8307005e 0x6c192808d022a 0x2462046c0770042 0x3004299868f00f2)) (q (w 0x226c3a989130966 0x24240d8838d050e 0x9d203cc9110372 0x293c2fd8c810a66) (w 0x34c48c87a91226 0x1e41a88b3306c6 0x23fc16282bb01ca 0x20b40dc89090042)))) (q (q (q (w 0x244400981b1036e 0x2c629984228153 0x8447f80a910dd 0x2a622c86370026) (w 0xe3403c87531269 0x1e6009802111fe 0x14d40398c9d1229 0xd8c1af89190492)) (q (w 0x139c31b807906a2 0x214400980a9122e 0x21cc0dc8909036a 0x23fc48284590362) (w 0x7c04680810042 0x2c4416407980fa 0x6c44398535036e 0x246404981b91212))) (q (q (w 0x18dc488835106c6 0x1dfa054c02111fe 0x1d143d989170df6 0xb24487877b1902) (w 0xd2c31d89130c36 0x61448340b18c62 0x20b205ac5210a4a 0x8447f84590162)) (q (w 0x14cc0138c808163 0x6dc41681b91212 0xa1c05889190126 0x18dc48880a9071a) (w 0x2d45ac8459036e 0x24240d888731172 0x23448280790372 0x29400f808100fa))))) (q (q (q (q (w 0x1f40468081120a 0x12245724027803e 0x32043d6879f0a12 0x6dc41686311226) (w 0x24240d888730a4a 0x5b40d289070372 0x2414013813f0f7e 0x8403e808d11fe)) (q (w 0x18fc013c081003e 0x1f6040890500f3 0x1f403c8143123d 0x9e010801f004e) (w 0x7d422083790511 0x1e6013838311d2 0x2bdc11183390035 0x6840aa8383016e))) (q (q (w 0xd7c31f807d804e 0x1e416f8a710692 0x1f203cc3030602 0x1f61ae835f06c6) (w 0xb2c10580890565 0x3343eb88df06ce 0x940ff81f508fa 0xd0c1af835d00fa)) (q (w 0x6840aa835106c6 0xc0418181f1004e 0x2bd45aa402580f2 0x1e4012838d04f2) (w 0x9c1c180330602 0xce328801a804b 0xca03cc02d0035 0x51a012c079004a)))) (q (q (q (w 0x6840128a610042 0xac44704025804e 0x9c1c18381004a 0xe041c1856e804b) (w 0xce0138381120a 0xc1c22081f50315 0x256c0b980798612 0x1f601980250c7e)) (q (w 0x121a040c01b0065 0xbc109843504a6 0x9945aa87810c22 0x18ec242821d0136) (w 0x23c434187030e0e 0x22619283070612 0x1e04308802f0429 0x18ec581872716aa))) (q (q (w 0x16841928c7103c6 0xc940f18c710a1e 0x2343838028811b 0xdec15b8089038a) (w 0x2041928309060e 0xe0c03e88e911e2 0x684019802502aa 0x51c5304025804e)) (q (w 0x8401381a1004a 0x9e3488738804b 0xce00d84f51b1d 0x2d8a03ec69d0bc5) (w 0x1054141865107de 0x13d40d940818572 0xedc31a81108113 0x2363ac82b70636))))))) (q (q (q (q (q (q (w 0x1d6c08f826300c1 0x1082030c3251842 0xb418281f503fa 0xc94539844100f2) (w 0x24e2d88b6280f3 0x26e328802d0611 0x97c2f040a5864a 0xe7c51f40a9833e)) (q (w 0x2c0412f80690163 0x1a6173821f0582 0x37c054840b1639 0x31aa054c013033e) (w 0xb04183830b00d2 0x1df42da89e480d3 0x2a4185806913de 0x69a034c2c1001a))) (q (q (w 0x7a46ae40a982da 0x77205acc7b0c4e 0x2c411a40bb8b2e 0x3361b58c028163) (w 0x9206cc1551521 0x5a404e40df859e 0x4063488670813b 0x30c2082c63305b5)) (q (w 0x35ac01241098086 0x48e0218b76823f 0x9209ac0430451 0x170c012413794a6) (w 0x51e6ad80248287 0x188a085c3af0215 0x5a403140b5816a 0x16e021805a80c7)))) (q (q (q (w 0x2820adc3e31761 0x303405740a18086 0x60028000815f 0x42a002c2430569) (w 0xc7c22b410b8756 0x2be12d80ae82bf 0xaa2000c0070001 0x14fc29d40078182)) (q (w 0x5060b8814082e7 0x1ce29a84e700e5 0x32f20bcc63305b1 0x28dc115417b86de) (w 0xc9402c418586c6 0x26202cc1e50036 0x6c19285d3015a 0x1bfc1d183048133))) (q (q (w 0x6c19286a919da 0x16604c8058815b 0x182a049c3e70125 0x2bac0568aa30b5e) (w 0x1b1c3558a3b044e 0x62600d832509ea 0xc94575869102a5 0x2dea0c5c01b0eb2)) (q (w 0x62c0c6c22309ea 0xc220c5c373015a 0x1dec02a81f50e8a 0x2a8c31c863d015a) (w 0x57a0c8c01b064a 0x64400d81e50c7a 0x17740408768833b 0x10fc6a583ed02b6))))) (q (q (q (q (w 0x6c19286c7004a 0x68e31c892a833f 0x2dfc2908b9f0bf6 0x1b1c0cf867b0b76) (w 0x20bc22f84f51632 0xc940108a611266 0x6fc0e281b90036 0x24aa0b3c167004a)) (q (w 0x18f4530407180e2 0x2b20b3c1b902ce 0x13043b38271147a 0x7fc0fd86c109fe) (w 0x67e00d83250136 0x13dc610835d0159 0x16bc0cf41a78036 0xc940b3809b038a))) (q (q (w 0x1e4030419f8036 0x1860cf81670036 0x1841c4818d034d 0x6c19281670136) (w 0x1d64381818a80c3 0x6c03083251842 0x2b4551860a80f3 0xc9421c805902be)) (q (w 0x5cc37240598036 0x2a8c1328c0116aa 0x6e434e80ad0b42 0x26c1b18c39043a) (w 0x1aa4676807900b2 0x6c03081bf064a 0x15c42d786c680b3 0x7fc0e2850f0dca)))) (q (q (q (w 0xc9404d8363043a 0x1e602c80610036 0x1e603c818900c1 0x1c0c1b980990159) (w 0x16403c8c210eb2 0x16600d832500c2 0x6c1928703030e 0xc943ac87030322)) (q (w 0x6740c340618036 0x2b3c2db407980b2 0x300405682650c22 0xb7c0168363014e) (w 0x33b413e808d0b42 0xc9404d821d0d52 0xb603c801b00c2 0x20c05785110449))) (q (q (w 0x994308802d0c82 0x16840568c01014e 0xd8c10e827d011a 0x10fc03080790136) (w 0xc943548ced004a 0xc0c26c402d8036 0x1f5c5c187810cda 0x30e401681e903c6)) (q (w 0x10da030c01b064a 0xc943548b830232 0x49203cc02d0036 0x7e43eb88cb00d2) (w 0xc94030807903ca 0xb405b80770036 0x342c05c406180b2 0x24f400d832500c2)))))) (q (q (q (q (q (w 0xb402c80b700ee 0x6c052812480c3 0xb402c80b700ee 0xabc04984d880d3) (w 0x3dc01683030586 0x232c05e801b064a 0x1dc03080690406 0x16400d8325016e)) (q (w 0x1e631c8061805a 0x154172870f0365 0x18f401683250eee 0x6c052865100c2) (w 0x23669b8c2080ab 0x33b401780791a72 0x20405283250d52 0x6c030863d00aa))) (q (q (w 0x6c052808c805f 0x23614988c680f3 0x309c05581bd0edd 0x17ec04680790352) (w 0x22f43b5877308b6 0x18e426e88cb1446 0x37402a8081005e 0x10fc32880a50612)) (q (w 0xb400d8325004a 0xbe03080590c7a 0x1dbc22d85fb184d 0x288c3b58773117a) (w 0x25422081751196 0xc940128081015a 0x7f40fa802d0036 0x16431e877b005e)))) (q (q (q (w 0x136c0ad405580c2 0x741d385fb16e2 0x232c511876b0ee6 0xa1c14c80bd03a2) (w 0x10dc176869f071a 0x30e401680550fae 0x6c02c863d064a 0x18e4030802f03fa)) (q (w 0x1e5461c401d80c2 0x45418383091952 0x6c1928025087e 0x492017c01d0016) (w 0x3040d1405580b2 0x1dc05b89210a46 0x94016893300b2 0x16ec6364061912e))) (q (q (w 0x136c52a86c70fc2 0xc9401288b51a62 0x57443a40798036 0x141429085350a36) (w 0x8845bc87ae8103 0x1e41fa80810ad6 0x18431c892b0bf6 0x24cc4178897011e)) (q (w 0x12a405b8021125a 0x9421f805500ee 0xb402c801b064a 0xbe017801d0016) (w 0x16405b80770171 0xde40564055805a 0x26c02a844103ea 0x15600d8325005e))))) (q (q (q (q (w 0x7d41a38389034d 0xb4524824100d6 0x5a400d83250136 0x2d443204061803a) (w 0x5a403087670fae 0xbc04d8c3900aa 0x6c1928025087e 0xcf2017c01d005a)) (q (w 0xb405b80770706 0xbc0db80590166 0x7d414c81a680ab 0x6c192809b00aa) (w 0x279c52f4055805e 0x11c06789c113d2 0x9fc03d822d09fe 0xbb43bb80ad0d26))) (q (q (w 0x1aa46768c3903ea 0x15400b800b005a 0x6dc610801d012e 0xc9414c81c1037a) (w 0xdda00bc02f0036 0x5c23682850476 0xa6404b8c21037a 0xbc00e802d0036)) (q (w 0xdf419e401780aa 0x1dc49180b3036e 0xbc02a8017016e 0x2da00bc02d00b2) (w 0x18f4034402f82ee 0x7fc0174047802e 0xb402c8017008e 0xb40ff819a805f)))) (q (q (q (w 0x15600b804700b2 0x86416b80910241 0x10fc0db80631072 0x261c0708981004a) (w 0x2dc03b863512fe 0xa1c02c802d03fe 0x11c0fd81a70032 0xbc00e801b002e)) (q (w 0x6402a88a08033 0x11c0ff80b700ee 0x5e02c802d002e 0xfcc014804b060d) (w 0x1aa467680170062 0x5a00cc01b064a 0x1dc00c401d8c66 0xc1c00e81150d06))) (q (q (w 0x1aa467683f30052 0x5c00d8031064a 0x442016c1770033 0x5c00d83250c5e) (w 0x640168178805f 0xa6c0174019802e 0xc0c044402d802e 0xa9414f80ad0036)) (q (w 0xbe01680170032 0xb401780290065 0xc43548ced053e 0x5c00c801b064a) (w 0x33b41f98028805b 0x5c01883250d52 0x2845bf40298036 0x10fc32e85d509ea)))))))) (q (q (q (q (q (q (q (w 0xc9401286a919da 0x6fc014837704ce 0xb4610803105c2 0xa600d80170032) (w 0xa42ba86570d8d 0x5c00c801b064a 0x62014c0170c5e 0x54a017c01b0672)) (q (w 0xbc2eb80ad05da 0xb46108019002e 0x2e0a00cc01b064a 0x18bc00c81e3003a) (w 0x6c19280170052 0xcac5658002802f 0xb1433c4019802e 0x217c4bc401b8942))) (q (q (w 0x259c4d88321003b 0xb601186e88053 0xbe3728a270719 0xcaa019c0170005) (w 0xc4c17e4047802e 0xf1a02ac9770097 0x2b9c363405985a6 0x18e40a862680c3)) (q (w 0xfd41ff8083134d 0x1ae0dc810e80d3 0x1d0203bc0f30029 0x5340a4824f04de) (w 0x35cc2f482e90046 0x1e7c53b86fb19ae 0x31243d687b314aa 0x20c442080ef0bf6)))) (q (q (q (w 0xffc41c8535087e 0x1e452a8d4880f3 0x3bc624814f0f5a 0x20e429a843f1082) (w 0x5c319879280f3 0xe04413407980f2 0x5c41680790372 0x20445f783d280f3)) (q (w 0x24a203dc4990756 0x2442040c92b0af6 0xd742be40838f0e 0x2361ae874c8113) (w 0x8c02784910785 0x35242218d730a0e 0x13e1ff8a550f3e 0x1de43cb8bd917c5))) (q (q (w 0x2cec28380d50cb6 0x24e33d8424811f 0x324469387850699 0x19d204bc49d0a32) (w 0x48a04ccc990f0a 0x26e1d784ef0932 0x17043ba868b03b5 0x10f461640a18b7e)) (q (w 0x31448b85f900de 0x136c145877f1b36 0x135c48789130906 0x117421f86350c5a) (w 0x243448180250122 0x1b2052c01706fe 0xa2c12280c500de 0x4340898913035e))))) (q (q (q (q (w 0x29431681a50352 0xfd412384470776 0x10fc1bf82010122 0x29543dc87110aba) (w 0x15ac3d986fb0f5a 0x940db879308ba 0x21e428281b10d1e 0xbd436580330372)) (q (w 0x18043a7406d802e 0x1a2458f8a93152a 0x1b52037c3130d66 0x2a4c255831100b2) (w 0x23ec616841b0eea 0x134407a84db00de 0x12242c0865b0356 0x52404283bb077a))) (q (q (w 0x335c283813f029a 0x23d41ff8d731a92 0x1ecc5db80b70c5a 0x1e7c52a87b90e2e) (w 0x239c3d78a2f0f5a 0x22cc47288ef11e2 0x238433f884f10e2 0x15ac3d889d100da)) (q (w 0x940db879308ba 0x21e428281b10d1e 0x1b2c00b80330372 0x31b431783fc80b3) (w 0x22c047804f07ae 0x35cc6a48cd7029a 0x1e7c52a88f507fe 0x23943d986fb0f5a)))) (q (q (q (w 0x11742b588711166 0x1a3c01281b70f26 0x6e443c85050362 0x16447986cb0066) (w 0x23cc31a806d002e 0x18e402cc06d00b2 0x1b2c024803280db 0x248c6128c8080df)) (q (w 0xe340dc807906a2 0xa4c43a8273036e 0xcc0128505012a 0x17ec03780590d96) (w 0x23e010806d1256 0x2d9c23581b106ed 0xe3204ac0170066 0x32c3f540a584da))) (q (q (w 0xa1c14c82e900f2 0x24ac012845b014a 0x2540d8887500da 0xcc02c806f011e) (w 0xcc6cb80210d96 0x6c413980210d96 0x1b2c01980210a0a 0x23e319892c80df)) (q (w 0x1be02c802100de 0x9cc0dc87e71245 0x18cc49685fb0362 0x94282806f0b76) (w 0x24ac02c86cb0066 0x332a037c02100da 0xd4449188750d2a 0xe340dc81b1036a)))))) (q (q (q (q (q (w 0x1bc36580330042 0x84036892b0bf6 0x9cc6408d9680df 0xba43f58a190362) (w 0xa1c14c882f08be 0x1b2c019850500de 0x84036892b00b2 0x8402c808f004a)) (q (w 0x1be36580330092 0x1d0428380d50a15 0x1f8404580870f3e 0xba40a3813704a2) (w 0x20e449d83ff00a6 0x9ac010897f01c2 0x6c4347806d00b2 0x6dc32180ef0a0a))) (q (q (w 0xcc0dc8025087e 0x172c0c940538d96 0x1bd40cb8311007e 0x23e2c6873f0e86) (w 0x21c07c80ed0ed9 0x172c063812d025e 0x2562c68001007e 0x77c0a180f90ead)) (q (w 0x181400080250076 0x15a052c60703b6 0x2a54200814d010e 0x3b409580f90b02) (w 0x404a81db014a 0x8dc38887ad0b1a 0xa4c10582cd011e 0x20fc0da8861052a)))) (q (q (q (w 0x24444688943110a 0x1ee438b860500da 0x9ac326860709c6 0x1bec174802100b2) (w 0x1a3c029856b0f66 0x3bc14385050362 0x9421f81b70c86 0x1b2c01980170372)) (q (w 0x122c2df803a80af 0x19ec3318665092a 0x1d8414189a70d82 0xc4418986f11352) (w 0x16ec2c6838b05e6 0x181c3d68a8309c6 0x218446889110c9a 0xba410582cd036a))) (q (q (w 0x14c2b587b30df6 0xa1c28281b10d1e 0x10fc0db864301de 0xcc00b81b9004a) (w 0xa5403682930d96 0x1b1c4d4408f80b2 0x15c26d84e7014b 0x1bec1748861011e)) (q (w 0x138c2b585bb0f66 0x1b4143838b00a6 0x14140d8868f036a 0x10fc0db864301de) (w 0x1b2c01981b9004a 0x139c02480a480af 0x133a047c4db12fe 0x3540a8821706ae))))) (q (q (q (q (w 0x193436b802300a2 0x141c0ac80f10bd2 0x28bc66b8d491ae6 0x29543cf8a770df6) (w 0x843d687b30f5e 0x1b402c826b0342 0x3bc28281b10d1e 0x6e421f81b70c86)) (q (w 0xffc2c686cb0066 0x25f2052c5fb004a 0x335c11f859d0c7a 0x3bc02c878f1572) (w 0x312421f81b70c86 0x6c43478025014a 0x141436580330372 0x3f401e8126814f))) (q (q (w 0x5340c083150dd2 0x35cc28386d701aa 0x29c38987a51036 0x232449d8053051e) (w 0x312441c887f1212 0x23c1ff85fb014a 0x1b4012858d0b76 0x6e40d8868f036e)) (q (w 0x14143658033002e 0x14406a87408157 0x35cc28385e90046 0x1e7c53b828d1a92) (w 0xe3c41c805314aa 0x2f3c46687e70fc2 0x9ac01083ff0bf6 0x14140d8868f00b2)))) (q (q (q (w 0x10fc0db864301de 0x1b2c01981b9004a 0xd5c04986c280a3 0x1ebc4d4803b145e) (w 0x13943f3828f0092 0x320427184e709be 0x144442897f107e 0x1a3c0db806d004a)) (q (w 0x1b2c01981b90362 0x1b5a01dc4db0a0a 0x17ec053881b1752 0x16ec055808f061a) (w 0x6c4347806d0076 0x141436580330372 0x294028403b80ae 0x1b442d88610ad6))) (q (q (w 0x14140d8868f036a 0x10fc0db864301de 0x1b2c01981b9004a 0x1ba407e8caa811f) (w 0x5340c083150127 0x141c36b821701aa 0x232449d80531ae6 0x206c41c887f1212)) (q (w 0x29c62487130f4a 0x941ff85fb014a 0x6e40d8868f036e 0x14143658033002e) (w 0x14e2c6808f0076 0x2cf406a814d0059 0x946998b4b165a 0x1a34045811c805b))))))) (q (q (q (q (q (q (w 0x1dd41eb85c70546 0x1ff42c686430956 0x5240c08092814b 0xfdc20080a50e7a) (w 0x85c37886f7005a 0x2dc4368835906ae 0x10fc32180ef1996 0x1634047803b004a)) (q (w 0x1c5c4a188d11222 0x28bc3d68a550f72 0x20fc4428c810f5e 0x1b4029897f036e) (w 0x5c0dc81b10d1e 0xb628286cb0066 0x173201ec03d04b1 0x4bc050868907be))) (q (q (w 0xc5418780eb0082 0x160432d87cb0de2 0x1062c686ed0dd2 0x4a424683df1791) (w 0x3a407c850906ae 0x23c01d81491a22 0x1c5c4a188d11222 0x1eb43cf87b90e3e)) (q (w 0x6dc41f88851902 0x1a3c036805312fe 0xcc00b81b90362 0x24e01685050d96) (w 0x94200814d1a65 0xec04980408143 0x1c5c4a188d11222 0x191401e86050c0e)))) (q (q (q (w 0x32043dc8711005a 0x23c41f85050d1e 0x14c442897f0142 0x190c077806d0362) (w 0x6e4012843f036e 0x10600b86cb0066 0x191402083110129 0x1c4438b802d0c0a)) (q (w 0x25fc41f8c810f72 0x24444688943110a 0x6c4347806d00a6 0x6dc32180ef0a0a) (w 0x5c0dc8025087e 0x23c01d86cb0066 0xc540758130805b 0x2a4c07c86e90de2))) (q (q (w 0x18f44cd40018002 0xd4468886e9176e 0xc3418786f1071a 0x1c5c38f8a550002) (w 0x1eb43038605051e 0x328c05084e30f72 0x22144bf883f1902 0x244446889431316)) (q (w 0x23c01d802d00a2 0x10fc32180ef00ae 0x6dc0368059004a 0x5c0dc81b10d1e) (w 0x628286cb0066 0x162016c6331349 0xc3c0e4403b8c66 0x332c30186f1155e))))) (q (q (q (q (w 0x1ba401d898f062a 0x214011813f0292 0xb466b8d491ae6 0x1b402c80250142) (w 0xcc0dc81b10d1e 0x1c5c00085050d96 0x1eb43cf8a550f72 0x1e441f404184c2)) (q (w 0xcc0db806d004a 0xec48940518d96 0x14422e80010082 0x335a01dc017004a) (w 0xb4020c3ff17ba 0x1e7c52a802509b6 0xec029c56b0f5a 0x4012805108ba))) (q (q (w 0x14140dc81b10d1e 0x1b2c019805900da 0x73c1a988d08077 0x335c4a140578396) (w 0x15c01d8079871e 0x15ac3d68a5514ee 0x1b4012805108ba 0xcc0dc81b10d1e)) (q (w 0x221201dc5050d96 0x21b443b8825000e 0x2abc188812c800f 0x4fc0a480090b2a) (w 0x35246b980850046 0x7640d0802519ae 0x28401f826b005a 0x1c5c01081b7000e)))) (q (q (q (w 0x1eb43cf8a550f72 0x1a3c012845d0ad6 0x141401981b90362 0x14c3d68a5500f2) (w 0x14401d845d0ad6 0x1640128021000e 0x6c434781b700da 0x141436580330372)) (q (w 0x18cc4c040078002 0xcc0dc8059000e 0x218a003c0010d96 0x6d402c80070c66) (w 0x1e00086cb0066 0x4aa004ccaf0ad5 0x2da016c1df095a 0x24541bf806b1af2))) (q (q (w 0xcc0008975002e 0x24bc1a78643136a 0x24bc1a583630042 0xdfc47c403b8042) (w 0xcfc00b8915000a 0x8449786431326 0x844978c010076 0x3946bc8bd4807f)) (q (w 0x23e431c87ff0926 0x25d400b891506fe 0xfc4da80330002 0x24bc012843f0076) (w 0xb543d940018042 0xe346408069050e 0x210c4ba85251a66 0x5b44c180ef1112)))))) (q (q (q (q (q (w 0x43c03581b1036e 0x10fc00b8915045e 0xd1409f8643004a 0x4010892f0682) (w 0x26d412182de8077 0x25d408f8007134e 0x5b44c188891086 0x1ac0d881b711f2)) (q (w 0x5c48a837f021e 0x24bc000813f0076 0x18cc4d640018042 0x5c48a40018002) (w 0x600088f906fe 0x14641fa85210fb5 0x5c5ea403b8a3e 0x216201fc2410026))) (q (q (w 0x159a028c869000e 0x333c00040539692 0x1f843d6829680af 0x1a610388be80b3) (w 0x24244838a4311c1 0x1ae488882d120a 0x184461f85ef1669 0x243a036c0171596)) (q (w 0x11203cc8f306fe 0x134c09e80ff0056 0x23e2cc8542808b 0x2009c0130ea5) (w 0x10a416840938cf2 0x29632f811a812b 0xb7a053c3bf0001 0x9c00040ab981e)))) (q (q (q (w 0x29cc6168392804f 0x18546168cb8815b 0x2ce66c8000815f 0x1c2a05cc6730001) (w 0x2f600b89051436 0x19e69382dd00cd 0x26dc003809712ed 0x2c041a68c9d06c6)) (q (w 0x5c60340c18efa 0x3161a6800d0182 0x3944a78c851b29 0x30401f80c50ee2) (w 0x30631e803f869e 0x245a062c0a301c5 0x350a063c10f002e 0x302065c49301ca))) (q (q (w 0x24ca060c0c50502 0x1be0108d4700de 0x4e61e80130591 0x2efa05ec37f0179) (w 0xcb40f6807d015e 0x31624e8000815f 0x206ac6990001 0x19d400040e18ce2)) (q (w 0x3962c1800081c7 0x2074c65f0d45 0x197c16440eb93ea 0x3de348800081e3) (w 0x207cc66d0001 0x3cc00040fd858a 0x3fe32f8a2c81e7 0x2088c65f15f5))))) (q (q (q (q (w 0x2e9c00041158936 0x46e3d380008233 0x208ecc950001 0x197c583411f9372) (w 0x48e5f780008243 0x2092ccb50001 0x3344000412799a6 0x4ae59280008253)) (q (w 0x1ffa096c65f17a9 0x197c627412f8cbe 0x4de25180008263 0x209ec65f1579) (w 0x295c0004143952e 0x5366d08000828f 0x20a7c59b0001 0x197c19d41519a4e))) (q (q (w 0x5661f5800082a7 0x63a07dc65f01f5 0x197c14e415b8cbe 0x52e0a5800082bb) (w 0x20afc3c50001 0xe8400041678732 0x5d620f800082e7 0x20bbc4390001)) (q (w 0x197c0e64179884e 0x61e4f780008303 0x200ac0150001 0x70c000418993ce) (w 0x34e32f80d28317 0x30f20c6c65f045d 0x404000418f8cbe 0x64632f83f88203)))) (q (q (q (w 0x12082c1050001 0x197c05a40058cbe 0x2fe32f80be816b 0x329a058c0b10001) (w 0x197c08b41938cbe 0x1de03b8000822f 0x20bdc17b0001 0x224000401b8036)) (q (w 0x23604680008113 0x204cc0990001 0x2c34000407b80f6 0x66e32f8290832f) (w 0x204dc09b0001 0x1f140004097812e 0x1a632f8068833b 0x252036c65f00d9))) (q (q (w 0x19c00040958cbe 0x4e32f80128003 0x1240038703130d 0x293a033c16d12d2) (w 0xc642c788df0d1e 0x110438183510416 0x6dc0468049071a 0x29f4033816d0646)) (q (w 0x9f40fb86390c66 0x2b640c984db04fe 0x42453e816d001a 0xde0dc800b006e) (w 0x10f40078c2d08fd 0x1fc312811d0256 0x3422080bf14e6 0x1064319877d0022))))))))) (q (q (q (q (q (q (q (q (w 0x12431c800b0c7e 0x29f40b683230aba 0x6e431f86330906 0x61411c82848017) (w 0x2bc51b846b1a72 0x28c007c01106c6 0x2e00580370c66 0x4c41c6827b1669)) (q (w 0x3c27786bb01f6 0x3e0518633006e 0xa541c582110d81 0x36a2008c63d0c66) (w 0x3c00882850686 0x29f405180370226 0x50c69c8d20801f 0x3c09582a70126))) (q (q (w 0x44c53e800b16de 0xfc401c400b8efa 0x3e3a585030992 0x464b48007130d) (w 0x14c0c080070039 0xeec01280110962 0x48c08184d90d1e 0x136c00784c1096e)) (q (w 0x25ca007c01701de 0x241c42c896f00aa 0x1a143d6879f0a12 0x25fc06885088073) (w 0x34e201cc03912d2 0x28ac381811701aa 0x12401c868f0206 0xeec077800d004a)))) (q (q (q (w 0xf2402d84d50912 0x18f400b800f09ae 0xdc0dc800b036a 0x1df431986390c7e) (w 0x28c0898323027e 0x2e0db8a7d02da 0x10a007c0e919d1 0x1ec07b83a70a06)) (q (w 0x22fc0dc81b501d6 0x8e412080050ef6 0xd8c51b8a410c7a 0x18cc31c800b1802) (w 0x51c0d6834c800b 0x241c0038918806f 0x14418982fa8073 0x12c43dc87550072))) (q (q (w 0xa1407a81f10022 0x401f809f1492 0x2cc155833f01d6 0xe2431f863d0ef6) (w 0x2c0448159006e 0x6dc0028639002e 0x4bc0654001836a 0x18e400b8d79025a)) (q (w 0x3046de8028807f 0x1c5114043810a 0x6ac097810d19ba 0x12c43d68a550086) (w 0x1a3c008803900a2 0x2c31f80ef007e 0x143198639002e 0x40da81b70362))))) (q (q (q (q (w 0x331417440018372 0x10e00389730412 0x1d4188830f1271 0x1ba420d8a351526) (w 0x2abc26d8c2d0916 0x10466b85070292 0x814042808b010e 0xa44a88979003a)) (q (w 0x265c42389b1111a 0x94021895311ba 0x29cc0da80510072 0x29543dc87170092) (w 0x1ecc37d87ad0f3e 0x442b587af145e 0xfc3478639002e 0x6e40db80ef0362))) (q (q (w 0x7631980050002 0x14e4b880071355 0x1431c803f003a 0x3b418780c8803b) (w 0x1ba420d8a351526 0x2abc1a884db185a 0x335c0a4820f077a 0xdc04580870082)) (q (w 0x81446f89a31426 0x2234014895112f2 0x254c46e8997108e 0x1bec51780530086) (w 0x1c5c38f8a550f3e 0x1ee43d687b30f5e 0x4401c80510ad6 0x5c005826b0d1e)))) (q (q (q (w 0x6dc07781b50362 0x22431980050372 0x18e431e877b0036 0x11045398025003a) (w 0x512002c0010092 0x3cc062820d0812 0x1405481671586 0x18f404d804914e6)) (q (w 0xd3a000c01d0002 0x1b1c07c85d90162 0xee46168c1519ee 0x18fc000400594e6) (w 0x6e4235800e8003 0x8e40e982350756 0xd8c2c58017031e 0x460d28a4a801f))) (q (q (w 0x1c511800f03c2 0x5a40b68157148e 0x3e00081650016 0x86a008c0110001) (w 0x2e4511867b0a56 0x440d681d505be 0x230c007863303de 0x291c0eb87730c7e)) (q (w 0x4fc0b28169013a 0x600586390002 0x23aa005c0c50925 0x11a003c8fd000e) (w 0x116c5a5400f8092 0x24ac496892307fe 0x140a008c021004a 0x158c00083ad0cfe)))))) (q (q (q (q (q (w 0x6e2b884bf0066 0xb743c180e70c35 0x20b422e80910076 0xd8c38181b71482) (w 0x4024816d11c2 0x29ec034401d804a 0xa641b187030c72 0x740aa848f038e)) (q (w 0x242425f8503049a 0x244200ec01b0ae2 0x241c00f80299662 0x19fc2a280010c72) (w 0x243400d801d09e2 0x1e7c01288731206 0x15c448485690f5a 0xa200dc4db0a42))) (q (q (w 0x94247801f0c72 0x66413b401d8a42 0xbe422382310c6a 0x63c48980ef00d6) (w 0xc40db8287017a 0x124470870306c6 0x2efc483801d0002 0x2434616843b0a8a)) (q (w 0x23fc012843f1206 0x29543dc87490042 0x24242b487ad0f3e 0x21cc26d85210ae2) (w 0xd8c2358152803b 0x366c416401f8002 0xc40db85f91226 0x7c470848f0c22)))) (q (q (q (w 0x7461d84f51212 0x7601088ff09b6 0xa2c68d859f04ed 0x18b431a8913121e) (w 0x295437d845d088e 0x8c404284770e92 0x1ee43d687b3105a 0x34b40db812d0356)) (q (w 0x2384242849f0996 0x40248b1b1212 0x240c4868c2d09ea 0x23fc0b6802509b6) (w 0xe448c80330042 0x3fa00ec873003a 0x2b2c381860f0c36 0x5844838039048e))) (q (q (w 0x1eb452a844507ea 0x242422e80910ada 0x4ec0db81b9105a 0x23fc26d88e1091e) (w 0xa6012843f0042 0x1c0c143841d1a81 0x19ec07f85f905d6 0xc06c80190c22)) (q (w 0x245c00d80290002 0x136c01088ff003a 0x11ac05d818e8007 0x6e1b186111876) (w 0xa00ec3ad0d49 0x52412a4029837e 0x43c00089288063 0xde00b890f0042))))) (q (q (q (q (w 0x346437080dd0131 0x328c33d85f901c6 0x243c48285bd13ba 0x18b448986350c6e) (w 0x24342a280c502fe 0x14842b487b113a2 0x3740b3403f922e 0x1060938057030e)) (q (w 0xd3469d814b0ea5 0x24244eb830d0e06 0x2b8c48b87850232 0x4a448184db185a) (w 0x15c07e81510cf6 0x1dec08a890d0082 0x31428c85211636 0x20b415080ce8087))) (q (q (w 0x243422d845d1226 0x11c5a4856a808f 0x4cc0dc8bba80a3 0x242429f811900c2) (w 0x2414032805f00a2 0x49445c83bb07d2 0x29c021814f023e 0x2c6c1dc852107ea)) (q (w 0x57c08a851901e6 0x3f409480c51206 0x24343bd804100ae 0x319c6048b1a8087) (w 0x13d457181190a7a 0x1460918057018a 0x40400e8c4b091d 0x2ab4481811f00a2)))) (q (q (q (w 0x14640b88137020e 0x31426c890d0082 0x1040628aad0066 0x1340214053921a) (w 0x30b40a7818b1172 0x31448181671636 0x2434020805701fa 0x17e0b6803280ab)) (q (w 0x104062811900aa 0x362030c11b121a 0x27442dc890f13ba 0x1ec40b983c9122e) (w 0x1842b485410202 0x2b6426d80511212 0x5c40b68137029e 0x243402080c51206))) (q (q (w 0x18629081510cf6 0x136c2dc803f0085 0x57c0a78ad9006a 0x14fc484890d02ce) (w 0x31408d80550232 0x22e40a58096806b 0x15c07e8055006a 0x18408d890d0082)) (q (w 0x10cc0238b4a806b 0x27a41dc89051212 0xac26d812300a2 0x6740a783c9079a) (w 0xfd40b883bb026e 0xd40c4851900a6 0x240c02b81290082 0x1dea015c0c5121a))))))) (q (q (q (q (q (q (w 0x624015840717d6 0x2c8a01ac0c5155a 0x2382021c0e50c76 0x1dec31c80478706) (w 0x2ab444a802b0086 0x23fa01ac035018a 0xd601a80438042 0x1f3403b805f0085)) (q (w 0x240c48680350a82 0x22543be804680a3 0x52c600404782da 0x158c01f80470016) (w 0x242425f802b02fa 0x13e426d890314a2 0x243401a8051075a 0x24442fa8268807f))) (q (q (w 0x246407983f5165e 0xfc439854902c6 0x1eb453b802b0af2 0x240c528890917e6) (w 0x243401a84db120a 0xac1e589130086 0xfc31d823c807f 0x2ebc11e403f8056)) (q (w 0x10e01f802b018a 0x5ac47f837d1129 0x1dc06d88b9009a 0x10c2d9877b0be2) (w 0xfc0a7811f032e 0xae062802b006a 0xd600181b117d5 0x18e4306867b0205)))) (q (q (q (w 0x36406f84f10b7a 0x243c0d8848f02aa 0x240c26d8917006a 0x23fc0148909121a) (w 0xe461680030042 0x2d201ac90d1206 0x123c2a48121081a 0x240c61681b10066)) (q (w 0x23fc00180c3121a 0xa01ac0350042 0x6ec00e403f862e 0x401985570036) (w 0xa4001802111fe 0x1b4a00dc03f006a 0x31b42fd85bb0a8e 0x1ebc51787b30df6))) (q (q (w 0xa61bf8038803b 0x20bc0128dc11245 0x447840358042 0x5c48689cb06fe) (w 0xe60f681eb03ce 0x79c0f681eb16cd 0x30b401cc0170072 0xe601c8040807f)) (q (w 0x246a020c37f11c9 0x408740438042 0x2402020c0430082 0x1462020c041002e) (w 0x24b2021c4970216 0x214c49889290096 0x84012892311fe 0x13600b80d8808f))))) (q (q (q (q (w 0x552003c029000d 0xdfc42840298092 0x412028c67f109e 0x23ec57b8dbf0cfa) (w 0x14e470887111fa 0x60c041840f0075 0xdfc048802b1232 0x144012845d00a6)) (q (w 0x55400382f502da 0xe3202ac62f0c5a 0x6c59981110cb2 0x1b0202bc0170056) (w 0xe345938659011e 0x15402b837f0b52 0x1eb4541862f0086 0x11740d8843f0ada))) (q (q (w 0x6e443c81b70f26 0x5b40148cf1004a 0x5c319800705ea 0x16a4593405582aa) (w 0x15c361837f011e 0x15426d802919e2 0x55417a816d0086 0x1c3178025087e)) (q (w 0x245a021c0170c66 0x10c029805786fe 0x6dc3c981b1004a 0x139c17a802919e2) (w 0x6e443c805100aa 0x10e319801702aa 0x414073808f0129 0xd8c38181850c5a)))) (q (q (q (w 0xbd40148cf10086 0x23ea021c0170c66 0x14e43888fd00e6 0x245c48c807310e5) (w 0x6c4069805306fe 0x1440aa81b910f2 0xa941c683510e06 0x18cc17a80290086)) (q (w 0x1a9c0a84053802e 0x5b4029811503ca 0xa9438180070796 0x18cc01482f50086) (w 0x1202ac155002e 0x154079800b0812 0x18b41e58053022a 0x7946788025087e))) (q (q (w 0x1c0b68ac3071a 0xbd402182a50e06 0x55400b86330052 0x1b240398916800b) (w 0x2459385bb06a2 0xec29a81910336 0xa2c00d891910e6 0x5b4012837f0122)) (q (w 0x14417a83fd016e 0x9421f80ef0362 0x21e40db8793000a 0x2600b848f0372) (w 0x3c401d80850639 0x241b18a4105ba 0x3bc17a816d0092 0x14012843f036e)))))) (q (q (q (q (q (w 0x5c24781b910f2 0x241ae82e28013 0x123c17a8049036e 0x112004c005002e) (w 0x2a0c08386610912 0xbbc0b781d3038e 0xb7c0a080cd00b2 0x23c41689cb1482)) (q (w 0xa1c14c82950cf6 0x1345518703117e 0x18e4041801b1206 0x5c087800506c6) (w 0x2400080330c7a 0xbac00f400b8aca 0x63411c88bf00d2 0xcc1b18005002e))) (q (q (w 0x18c35640298002 0xa4551800b1212 0xcc087801b0c72 0x2400280170002) (w 0x1b6c57f8b4e8017 0x8cc382401b8bf2 0xb4549828d0bfe 0xbcc17b82ad152a)) (q (w 0x19ec330866301ae 0xbc1a8801b0dbe 0x1bec20d8545176e 0xfc38b8a551506) (w 0x1ee43d687b31432 0x22ec47f84db17e6 0xdc0d88875124a 0x94496892308b6)))) (q (q (q (w 0x24ac42981b7105e 0x1f45b3820f0102 0x140da80470c72 0x18f4010891d0372) (w 0x2455180170656 0x6e020800b001e 0x1bac142805d0495 0x1b741118135093e)) (q (w 0x2b414a846b0db6 0x2d9c00d8b150d8e 0x120c023863900fa 0x18f40dc81b7036a) (w 0x14012843f1546 0x247400b832b0012 0x6e005800f0042 0x4c41d984971895))) (q (q (w 0x740db8034805b 0x136c27a892b1246 0x24b401286c30c72 0xcac00780050042) (w 0x5c230401d802e 0x140dc8046805f 0xb201ac0170656 0x18f401a801d027a)) (q (w 0x8400d8933123a 0xd44004800b005e 0x18e403887b2803b 0x248c43a85351892) (w 0x6e40d8828701de 0x10fc00e838d036e 0xcac002892d004a 0x6c499800f002e))))) (q (q (q (q (w 0x26004800b0042 0x1ad449583d7009d 0xc4c02586350022 0x23fc49880470d2a) (w 0x10fc0db80ef1176 0x27443d681b510a6 0x6c46c88c490f62 0x1449680251a8e)) (q (w 0xcac00481b91246 0x2e0208021002e 0x18f451a83bd006d 0x1ba4268803f0836) (w 0xc41dd84890916 0xffc66b80230a0e 0x2c31c892b1a92 0x31243d68a550f3e))) (q (q (w 0x3bc4918d910142 0x6c443a81b70372 0x22ec492891d1a8e 0x8417a892d0656) (w 0x1400b8025087e 0x2aa005c0410012 0x123c02487030026 0x1400b807d003e)) (q (w 0x114a007c00b06c6 0x4fc52080f1001a 0x16fc1bf88b30ac2 0x138c01e80030b1a) (w 0xa1c02d87110f3e 0x1ee43d683a90d3a 0x33a43818793049a 0x6c412d8c490ab6)))) (q (q (q (w 0x14840858049036e 0x123c028861900f2 0x3c31c863500da 0x2c004843f06c6) (w 0xe012845b002e 0x360198001000d 0x2c0068639001d 0x21e2007c0170012)) (q (w 0x123c1fe81b90006 0x2c0068005001e 0x63a001c0170012 0x186c052815d0bde) (w 0x123c02481b70e06 0x340018363000a 0x3e00b80090016 0x8c43f08a7706a5))) (q (q (w 0x22fc1438b350c9e 0x20c220870302b6 0x18e42de8029032a 0xd8c0028025006e) (w 0x37c087804d001a 0x31c004801704ae 0xc005800f0002 0xcd2001c00f0c7a)) (q (w 0x5c0f18aa30272 0xc344e886468013 0xa5432487030fca 0x2406389cb0b7a) (w 0x5d40bd867b0bf2 0x5401b80190c22 0x37c1b1802b0c7a 0x4019804d021e)))))))) (q (q (q (q (w 0xc00b8025087e 0x2602b88fa8003 0x242de84e71961 0x124381828702ee) (w 0x14400283fd0006 0x6e443c81b70f26 0x5c0008079091e 0x2dc1bf802a8017)) (q (w 0xc0058007800e 0x5c24781b9000a 0x9c1c6400b8002 0x141b181790092) (w 0x5c000848f0006 0xc00280070016 0x400b848f0372 0x91c0158906800f))) (q (q (w 0xc1bf80910c6a 0x1eb452a800b0f26 0x1c00484e70ada 0x6e4077887900a2) (w 0x6dc0028025087e 0x3600b8001091e 0x2dc00b86350205 0x344708a990cf6)) (q (w 0x139c2b687b113a2 0x21e400580070012 0x1440db81b901de 0x10fc000848f0cfe) (w 0x60028017004a 0x5c000863d05e9 0xc3bd8038800f 0x400b806f000e)))) (w 0x400b82f50c72 0xf 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,187),(1,115),(2,241),(3,252),(11,183),(16,59),(35,74962256289213461497823384),(112,134155586912370),(123,139104933027954),(166,1098984973653106802),(378,12483739822),(405,12483739806),(534,950361788171845811),(753,1139544862251368629),(958,1859759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s1864935 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (w 0x53407085e30859 0x11c07b86390efa 0x247417a80050c7a 0x1c0da80030042) (w 0x5c000832b0372 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h55 h59 h61 h80 h95 h96 h107 h111 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1864935 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,Z962,Z1867,Z2761⟩,⟨⟨(R Z295 u66 66),Z3954,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u119 Z1171 119),Z2060,Z2969⟩,⟨⟨(R u107 Z542 107),Z4036,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1375,Z2266,Z3341⟩,⟨⟨Z677,Z4137,Z677,Z677⟩,(R u63 (R u31 Z1572 31) 63),Z2513,Z3670⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3881,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z999 82),(R u34 Z1911 34),Z2799⟩,⟨⟨Z341,Z3972,Z341,Z341⟩,Z1224,(R u107 Z2106 107),Z3013⟩,⟨⟨Z580,Z4055,Z580,Z580⟩,(R u96 Z1425 96),Z2329,Z3460⟩,⟨⟨Z724,Z4156,Z724,Z724⟩,(R u34 Z1720 34),(R (R Z2615 u55 55) u59 59),Z3735⟩⟩,⟨⟨⟨Z159,Z3914,Z159,Z159⟩,Z1063,Z1959,(R u119 Z2855 119)⟩,⟨⟨(R Z374 u16 16),Z3993,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1274,(R u98 Z2157 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z619,Z4092,Z619,Z619⟩,Z1479,Z2361,Z3524⟩,⟨(R u96 (R u80 Z820 80) 96),(R Z1768 u43 43),Z2654,Z3784⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3935,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1109 82),Z2025,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4017,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1319 82),Z2239,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z653,Z4110,Z653,Z653⟩,(R u96 Z1529 96),Z2380,Z3606⟩,⟨(R u82 Z903 82),Z1824,Z2699,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3862,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z966,Z1887,Z2769⟩,⟨⟨Z305,Z3958,Z305,Z305⟩,Z1189,Z2064,Z2978⟩,⟨⟨(R u107 Z548 107),Z4041,(R u107 Z548 107),(R u107 Z548 107)⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3384⟩,⟨⟨(R Z692 u16 16),Z4142,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u96 (R u80 Z1646 80) 96),Z2539,Z3680⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3899,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1010 82),(R u34 Z1924 34),Z2804⟩,⟨⟨Z347,Z3976,Z347,Z347⟩,Z1231,(R u34 Z2119 34),Z3071⟩,⟨⟨(R Z587 u16 16),Z4059,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1429,Z2338,Z3467⟩,⟨⟨(R u80 Z755 80),Z4160,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u98 Z1731 98),(R u119 Z2621 119),Z3741⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3918,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1072,(R (R Z1984 u47 47) u55 55),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R Z379 u16 16),Z3999,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1285,(R u107 Z2198 107),(R Z3123 u128 128)⟩,⟨⟨Z625,Z4097,Z625,Z625⟩,(R (R Z1495 u95 95) u125 125),Z2365,Z3543⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 Z1781 107),Z2665,Z3791⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3939,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1126,Z2031,Z2946⟩,⟨⟨Z460,Z4022,Z460,Z460⟩,(R u82 Z1328 82),Z2243,Z3317⟩,⟨⟨Z658,Z4124,Z658,Z658⟩,Z1535,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3613⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),(R (R Z2724 u55 55) u61 61),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z971 18),Z1898,Z2782⟩,⟨⟨Z310,Z3962,Z310,Z310⟩,(R Z1203 u32 32),Z2083,Z2992⟩,⟨⟨Z555,Z4045,Z555,Z555⟩,Z1402,Z2311,Z3399⟩,⟨⟨(R Z697 u16 16),Z4146,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3686⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3904,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,(R u98 Z1937 98),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z351,Z3980,Z351,Z351⟩,Z1251,(R u34 Z2134 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u80 Z596 80),Z4063,(R u80 Z596 80),(R u80 Z596 80)⟩,(R u96 Z1438 96),Z2343,Z3493⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4164,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,(R u98 Z1737 98),Z2630,Z3760⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3923,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),(R u119 Z1996 119),(R Z2885 u64 64)⟩,⟨⟨Z406,Z4007,Z406,Z406⟩,(R u18 Z1293 18),(R (R (R u107 Z2217 107) u111 111) u123 123),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z639,Z4101,Z639,Z639⟩,Z1500,Z2370,Z3569⟩,⟨(R u82 (R u65 Z859 65) 82),Z1795,Z2681,Z3803⟩⟩,⟨⟨⟨Z249,Z3943,Z249,Z249⟩,(R u31 Z1134 31),Z2043,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z510 u66 66),Z4027,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1341,(R u107 Z2253 107),Z3323⟩,⟨⟨Z664,Z4128,Z664,Z664⟩,(R u96 Z1540 96),(R u80 Z2474 80),Z3637⟩,⟨Z917,(R u98 Z1840 98),(R u119 Z2738 119),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z985 18),Z1904,Z2789⟩,⟨⟨Z332,Z3967,Z332,Z332⟩,(R u96 Z1216 96),(R u107 Z2093 107),Z2998⟩,⟨⟨Z559,Z4049,Z559,Z559⟩,(R Z1415 u32 32),(R (R Z2325 u111 111) u125 125),Z3445⟩,⟨⟨Z707,Z4152,Z707,Z707⟩,(R u98 (R u65 Z1692 65) 98),(R u98 (R u82 Z2587 82) 98),Z3708⟩⟩,⟨⟨⟨Z139,Z3909,Z139,Z139⟩,Z1051,(R u98 Z1944 98),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z365,Z3984,Z365,Z365⟩,Z1265,(R u98 Z2148 98),Z3112⟩,⟨⟨(R u80 Z610 80),Z4084,(R u80 Z610 80),(R u80 Z610 80)⟩,(R u31 Z1450 31),Z2349,Z3500⟩,⟨(R u96 (R u80 Z813 80) 96),(R u98 (R Z1745 u66 66) 98),(R Z2644 u123 123),Z3764⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3930,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1094 18),Z2018,(R u119 Z2892 119)⟩,⟨⟨(R u65 Z440 65),Z4012,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1306 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3220⟩,⟨⟨Z648,Z4106,Z648,Z648⟩,Z1520,Z2376,Z3596⟩,⟨(R u18 Z885 18),(R u34 Z1803 34),Z2693,Z3809⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3948,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1156,Z2053,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z515,Z4031,Z515,Z515⟩,(R u31 Z1358 31),(R u107 Z2257 107),Z3333⟩,⟨⟨Z668,Z4132,Z668,Z668⟩,(R u63 (R u31 Z1566 31) 63),Z2488,Z3651⟩,⟨Z951,Z1855,Z2753,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3859,(R u1 Z9 1),(R u1 Z9 1)⟩,Z963,Z1868,Z2762⟩,⟨⟨(R Z296 u66 66),Z3955,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u119 Z1174 119),Z2061,Z2971⟩,⟨⟨(R u107 Z545 107),Z4037,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1381,Z2275,Z3342⟩,⟨⟨Z681,Z4138,Z681,Z681⟩,(R u63 (R u31 Z1573 31) 63),Z2525,Z3672⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3895,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1000 82),(R u34 Z1912 34),Z2800⟩,⟨⟨Z343,Z3973,Z343,Z343⟩,(R u96 Z1225 96),Z2109,Z3015⟩,⟨⟨Z581,Z4056,Z581,Z581⟩,(R u96 Z1426 96),Z2332,Z3462⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4157,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,(R u34 Z1723 34),(R (R Z2616 u55 55) u59 59),Z3737⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3915,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1064,(R (R Z1979 u47 47) u55 55),Z2859⟩,⟨⟨(R Z375 u16 16),Z3994,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1277,(R u98 Z2158 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z620,Z4093,Z620,Z620⟩,Z1481,Z2362,Z3525⟩,⟨(R u96 (R u80 Z822 80) 96),(R Z1770 u43 43),Z2655,Z3786⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3936,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1113 82),Z2027,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4018,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1322 82),Z2240,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z654,Z4111,Z654,Z654⟩,(R u96 Z1530 96),Z2381,Z3608⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),Z2700,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,Z967,Z1888,Z2773⟩,⟨⟨Z307,Z3959,Z307,Z307⟩,Z1192,Z2070,Z2984⟩,⟨⟨Z550,Z4042,Z550,Z550⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3392⟩,⟨⟨(R Z693 u16 16),Z4143,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u96 (R u80 Z1649 80) 96),(R u34 (R u18 Z2551 18) 34),Z3682⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3900,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1011 82),Z1929,Z2805⟩,⟨⟨Z348,Z3977,Z348,Z348⟩,Z1235,(R u34 Z2125 34),Z3085⟩,⟨⟨(R Z588 u16 16),Z4060,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u96 Z1432 96),Z2339,Z3488⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4161,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,(R u98 Z1732 98),Z2623,Z3756⟩⟩,⟨⟨⟨Z194,Z3919,Z194,Z194⟩,Z1074,Z1985,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u80 Z381 80),Z4000,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1286,(R u107 Z2200 107),Z3177⟩,⟨⟨Z626,Z4098,Z626,Z626⟩,(R (R Z1496 u95 95) u125 125),Z2367,Z3546⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z1789 107),Z2666,Z3794⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3940,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1129,Z2039,Z2947⟩,⟨⟨Z471,Z4024,Z471,Z471⟩,(R u82 Z1329 82),(R Z2245 u43 43),Z3318⟩,⟨⟨Z659,Z4125,Z659,Z659⟩,Z1536,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3620⟩,⟨(R u82 Z912 82),(R u98 Z1836 98),(R (R Z2726 u55 55) u61 61),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z972 18),Z1900,Z2783⟩,⟨⟨Z320,Z3963,Z320,Z320⟩,(R u96 Z1210 96),(R Z2086 u43 43),Z2994⟩,⟨⟨(R u107 Z556 107),Z4046,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1404,Z2320,Z3436⟩,⟨⟨(R u80 Z699 80),Z4148,(R u80 Z699 80),(R u80 Z699 80)⟩,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3697⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3905,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1033,(R u98 Z1938 98),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z353,Z3981,Z353,Z353⟩,Z1254,(R u34 Z2137 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u80 Z597 80),Z4064,(R u80 Z597 80),(R u80 Z597 80)⟩,(R u96 Z1439 96),Z2344,Z3495⟩,⟨⟨(R u80 Z807 80),Z4165,(R u80 Z807 80),(R u80 Z807 80)⟩,(R u98 Z1739 98),(R u119 Z2632 119),Z3761⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3924,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),(R u119 Z2003 119),(R u119 Z2888 119)⟩,⟨⟨(R u1 Z417 1),Z4008,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1299 18),(R (R u107 Z2218 107) u111 111),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z644,Z4102,Z644,Z644⟩,Z1506,Z2371,Z3570⟩,⟨(R u82 (R u65 Z862 65) 82),Z1799,Z2682,Z3805⟩⟩,⟨⟨⟨Z261,Z3944,Z261,Z261⟩,(R u31 Z1140 31),Z2045,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z511 u66 66),Z4028,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u31 Z1342 31),(R u107 Z2254 107),Z3325⟩,⟨⟨Z665,Z4129,Z665,Z665⟩,(R u96 Z1541 96),(R u80 Z2476 80),Z3639⟩,⟨Z938,(R u98 Z1841 98),(R u119 Z2739 119),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z986 18),Z1905,Z2793⟩,⟨⟨Z334,Z3968,Z334,Z334⟩,(R u96 Z1217 96),Z2096,Z3003⟩,⟨⟨Z565,Z4051,Z565,Z565⟩,(R u96 Z1421 96),(R (R Z2326 u111 111) u125 125),Z3446⟩,⟨⟨(R u80 Z711 80),Z4153,(R u80 Z711 80),(R u80 Z711 80)⟩,(R u98 (R u65 Z1694 65) 98),Z2594,Z3710⟩⟩,⟨⟨⟨Z141,Z3911,Z141,Z141⟩,Z1052,(R u98 Z1948 98),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z366,Z3985,Z366,Z366⟩,Z1267,(R u98 Z2151 98),Z3113⟩,⟨⟨Z611,Z4085,Z611,Z611⟩,(R u31 Z1459 31),Z2356,Z3505⟩,⟨(R u96 (R u80 Z815 80) 96),Z1746,Z2647,Z3765⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3931,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1100,Z2019,Z2901⟩,⟨⟨(R u65 Z443 65),Z4014,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1308 18),Z2223,Z3221⟩,⟨⟨Z650,Z4107,Z650,Z650⟩,(R Z1521 u32 32),Z2377,Z3601⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1810 34),Z2694,Z3810⟩⟩,⟨⟨⟨Z276,Z3949,Z276,Z276⟩,(R u119 Z1159 119),Z2054,Z2965⟩,⟨⟨Z517,Z4032,Z517,Z517⟩,(R Z1365 u59 59),(R u107 Z2258 107),Z3335⟩,⟨⟨Z669,Z4134,Z669,Z669⟩,(R u63 (R u31 Z1568 31) 63),Z2499,Z3652⟩,⟨Z952,Z1860,Z2755,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3860,(R u1 Z10 1),(R u1 Z10 1)⟩,Z964,Z1874,Z2767⟩,⟨⟨Z300,Z3956,Z300,Z300⟩,(R Z1176 u95 95),Z2062,Z2972⟩,⟨⟨Z546,Z4038,Z546,Z546⟩,(R (R Z1389 u95 95) u123 123),Z2276,Z3361⟩,⟨⟨Z690,Z4139,Z690,Z690⟩,(R (R u31 Z1574 31) u32 32),Z2537,Z3675⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3896,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1007 82),(R u34 Z1916 34),Z2801⟩,⟨⟨Z344,Z3974,Z344,Z344⟩,(R u96 Z1226 96),Z2115,Z3016⟩,⟨⟨Z585,Z4057,Z585,Z585⟩,(R u96 Z1427 96),Z2333,Z3463⟩,⟨⟨(R u80 Z751 80),Z4158,(R u80 Z751 80),(R u80 Z751 80)⟩,(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3738⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3916,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1069,(R (R Z1982 u47 47) u55 55),Z2872⟩,⟨⟨(R Z377 u16 16),Z3997,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1280,(R u98 Z2160 98),(R Z3121 u123 123)⟩,⟨⟨Z622,Z4094,Z622,Z622⟩,Z1490,Z2363,Z3533⟩,⟨(R u96 (R u80 Z823 80) 96),(R u107 Z1777 107),Z2656,Z3787⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3937,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1115 82),Z2028,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z452 65),Z4020,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1323 82),Z2241,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z656,Z4112,Z656,Z656⟩,Z1533,Z2435,Z3609⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),(R (R Z2721 u55 55) u61 61),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,Z1892,Z2778⟩,⟨⟨Z308,Z3960,Z308,Z308⟩,Z1198,Z2071,Z2989⟩,⟨⟨(R u107 Z551 107),Z4043,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1394,(R (R Z2302 u47 47) u61 61),Z3395⟩,⟨⟨(R Z694 u16 16),Z4144,(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u34 (R u18 Z2557 18) 34),Z3683⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3901,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1012 82),(R u98 Z1932 98),(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z349,Z3978,Z349,Z349⟩,Z1239,(R u34 Z2126 34),Z3086⟩,⟨⟨(R Z590 u16 16),Z4061,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u96 Z1433 96),Z2341,Z3489⟩,⟨⟨(R u80 Z804 80),Z4162,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u98 Z1735 98),(R u119 Z2626 119),Z3758⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3921,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1076,(R u119 Z1990 119),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u80 Z399 80),Z4004,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1288,(R u107 Z2205 107),Z3196⟩,⟨⟨Z627,Z4099,Z627,Z627⟩,(R (R Z1497 u95 95) u125 125),Z2368,Z3553⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z1790 107),Z2671,Z3800⟩⟩,⟨⟨⟨Z244,Z3941,Z244,Z244⟩,(R u31 Z1131 31),Z2040,Z2948⟩,⟨⟨Z472,Z4025,Z472,Z472⟩,(R u82 Z1332 82),(R u107 Z2250 107),Z3319⟩,⟨⟨Z660,Z4126,Z660,Z660⟩,(R u96 Z1538 96),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3632⟩,⟨(R u82 Z914 82),(R u98 Z1837 98),(R u119 Z2727 119),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z981 18),Z1901,Z2787⟩,⟨⟨Z326,Z3964,Z326,Z326⟩,(R u96 Z1213 96),(R Z2088 u43 43),Z2995⟩,⟨⟨(R u107 Z557 107),Z4047,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1410,(R (R Z2323 u111 111) u125 125),Z3437⟩,⟨⟨(R u80 Z700 80),Z4150,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3703⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3906,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1044,(R u98 Z1942 98),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z356,Z3982,Z356,Z356⟩,Z1256,Z2140,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u80 Z598 80),Z4080,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1444,Z2345,Z3496⟩,⟨⟨(R u96 (R u80 Z809 80) 96),Z4166,(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,(R u98 Z1740 98),(R u119 Z2633 119),Z3762⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3927,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1089 18),(R Z2006 u111 111),(R u119 Z2889 119)⟩,⟨⟨(R u1 Z424 1),Z4010,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1302 18),(R (R (R u107 Z2219 107) u111 111) u123 123),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z646,Z4104,Z646,Z646⟩,Z1510,Z2374,Z3579⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1800 34),Z2690,Z3806⟩⟩,⟨⟨⟨Z262,Z3945,Z262,Z262⟩,(R u31 Z1146 31),Z2051,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z512,Z4029,Z512,Z512⟩,(R u31 Z1346 31),(R u107 Z2255 107),Z3327⟩,⟨⟨Z666,Z4130,Z666,Z666⟩,(R u96 Z1542 96),(R u80 Z2479 80),Z3641⟩,⟨Z948,Z1852,Z2745,Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3878,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z997 82),(R u34 Z1906 34),Z2794⟩,⟨⟨Z336,Z3969,Z336,Z336⟩,(R u96 Z1222 96),(R u107 Z2102 107),Z3004⟩,⟨⟨Z569,Z4052,Z569,Z569⟩,Z1423,(R Z2327 u125 125),Z3456⟩,⟨⟨(R u80 Z713 80),Z4154,(R u80 Z713 80),(R u80 Z713 80)⟩,(R u98 (R u65 Z1695 65) 98),Z2597,Z3726⟩⟩,⟨⟨⟨Z146,Z3912,Z146,Z146⟩,Z1057,Z1955,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z369,Z3986,Z369,Z369⟩,Z1268,(R u98 Z2152 98),Z3117⟩,⟨⟨Z615,Z4086,Z615,Z615⟩,(R Z1472 u61 61),Z2357,Z3517⟩,⟨(R u96 (R u80 Z817 80) 96),Z1752,Z2652,Z3773⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3933,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1103 82),Z2020,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z446 65),Z4015,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1311,Z2235,Z3222⟩,⟨⟨Z651,Z4108,Z651,Z651⟩,(R u96 Z1527 96),Z2378,Z3602⟩,⟨(R u82 Z901 82),(R u34 Z1813 34),Z2696,Z3813⟩⟩,⟨⟨⟨Z283,Z3951,Z283,Z283⟩,(R u119 Z1162 119),Z2057,Z2966⟩,⟨⟨Z520,Z4033,Z520,Z520⟩,Z1369,(R u107 Z2259 107),Z3337⟩,⟨⟨Z671,Z4135,Z671,Z671⟩,(R u63 (R u31 Z1569 31) 63),Z2511,Z3656⟩,⟨Z960,Z1862,Z2756,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3861,(R u1 Z11 1),(R u1 Z11 1)⟩,Z965,Z1886,Z2768⟩,⟨⟨Z304,Z3957,Z304,Z304⟩,Z1182,Z2063,Z2977⟩,⟨⟨(R u107 Z547 107),Z4040,(R u107 Z547 107),(R u107 Z547 107)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2297 u47 47) u61 61),Z3380⟩,⟨⟨Z691,Z4140,Z691,Z691⟩,(R u96 (R u80 Z1644 80) 96),Z2538,Z3677⟩⟩,⟨⟨⟨Z113,Z3897,Z113,Z113⟩,(R u82 Z1009 82),(R u34 Z1918 34),Z2802⟩,⟨⟨Z346,Z3975,Z346,Z346⟩,Z1227,Z2117,Z3017⟩,⟨⟨(R Z586 u16 16),Z4058,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1428,Z2336,Z3464⟩,⟨⟨(R u80 Z752 80),Z4159,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u98 Z1730 98),(R (R Z2620 u55 55) u59 59),Z3739⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3917,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1071,(R (R Z1983 u47 47) u55 55),Z2878⟩,⟨⟨(R Z378 u16 16),Z3998,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1282,Z2166,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z624,Z4096,Z624,Z624⟩,(R Z1494 u95 95),Z2364,Z3534⟩,⟨(R u80 Z825 80),(R u107 Z1780 107),Z2664,Z3789⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3938,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1120 82),Z2030,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z455,Z4021,Z455,Z455⟩,(R u82 Z1325 82),Z2242,(R Z3229 u128 128)⟩,⟨⟨Z657,Z4113,Z657,Z657⟩,Z1534,(R (R Z2456 u47 47) u64 64),Z3610⟩,⟨(R u82 Z909 82),(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,Z1893,Z2781⟩,⟨⟨Z309,Z3961,Z309,Z309⟩,Z1201,Z2074,Z2990⟩,⟨⟨(R u107 Z554 107),Z4044,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1397,Z2309,Z3397⟩,⟨⟨(R Z695 u16 16),Z4145,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3902,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1021,(R u98 Z1936 98),(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z350,Z3979,Z350,Z350⟩,Z1242,(R u34 Z2128 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z591 u16 16),Z4062,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u96 Z1437 96),Z2342,Z3491⟩,⟨⟨(R u80 Z805 80),Z4163,(R u80 Z805 80),(R u80 Z805 80)⟩,(R u98 Z1736 98),(R u119 Z2627 119),Z3759⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3922,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),(R u119 Z1994 119),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z402,Z4006,Z402,Z402⟩,(R u18 Z1290 18),(R u107 Z2211 107),Z3197⟩,⟨⟨Z628,Z4100,Z628,Z628⟩,(R (R Z1499 u95 95) u125 125),Z2369,Z3564⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z1792 107),Z2678,Z3801⟩⟩,⟨⟨⟨Z247,Z3942,Z247,Z247⟩,Z1132,Z2042,Z2958⟩,⟨⟨(R Z509 u66 66),Z4026,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1334 82),(R u107 Z2252 107),Z3321⟩,⟨⟨Z663,Z4127,Z663,Z663⟩,(R u96 Z1539 96),(R (R Z2461 u16 16) u64 64),Z3633⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1839 98),(R u119 Z2730 119),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z983 18),Z1903,Z2788⟩,⟨⟨Z329,Z3965,Z329,Z329⟩,Z1214,(R u107 Z2091 107),Z2997⟩,⟨⟨(R u107 Z558 107),Z4048,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1414,(R Z2324 u111 111),Z3439⟩,⟨⟨(R u80 Z701 80),Z4151,(R u80 Z701 80),(R u80 Z701 80)⟩,(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2586 82) 98),Z3706⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3908,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1045,(R u98 Z1943 98),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z359,Z3983,Z359,Z359⟩,Z1262,(R u98 Z2145 98),Z3111⟩,⟨⟨(R u80 Z604 80),Z4083,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1447,Z2348,Z3498⟩,⟨⟨(R u96 (R u80 Z811 80) 96),Z4167,(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,(R u98 Z1742 98),(R u119 Z2639 119),Z3763⟩⟩,⟨⟨⟨Z218,Z3928,Z218,Z218⟩,(R u18 Z1093 18),Z2011,(R u119 Z2891 119)⟩,⟨⟨(R u1 Z426 1),Z4011,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1303 18),(R (R (R u107 Z2221 107) u111 111) u123 123),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z647,Z4105,Z647,Z647⟩,Z1519,Z2375,Z3582⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),Z2691,Z3808⟩⟩,⟨⟨⟨Z263,Z3947,Z263,Z263⟩,(R Z1152 u55 55),Z2052,(R Z2962 u123 123)⟩,⟨⟨Z513,Z4030,Z513,Z513⟩,(R u31 Z1353 31),(R u107 Z2256 107),Z3328⟩,⟨⟨Z667,Z4131,Z667,Z667⟩,Z1551,(R (R Z2482 u111 111) u128 128),Z3644⟩,⟨Z949,Z1854,(R Z2751 u125 125),Z3840⟩⟩⟩,⟨⟨⟨⟨Z88,Z3879,Z88,Z88⟩,(R u82 Z998 82),(R u34 Z1910 34),Z2795⟩,⟨⟨Z340,Z3971,Z340,Z340⟩,(R u96 Z1223 96),(R u107 Z2103 107),Z3007⟩,⟨⟨Z574,Z4053,Z574,Z574⟩,Z1424,(R (R Z2328 u111 111) u125 125),Z3458⟩,⟨⟨Z722,Z4155,Z722,Z722⟩,(R u34 Z1719 34),Z2604,Z3733⟩⟩,⟨⟨⟨Z158,Z3913,Z158,Z158⟩,Z1058,Z1958,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z372,Z3992,Z372,Z372⟩,Z1273,(R u98 Z2154 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z618,Z4090,Z618,Z618⟩,Z1478,Z2358,Z3521⟩,⟨(R u96 (R u80 Z819 80) 96),Z1765,Z2653,Z3774⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3934,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1107 82),Z2021,Z2912⟩,⟨⟨(R u65 Z447 65),Z4016,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1316 82),Z2236,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z652,Z4109,Z652,Z652⟩,(R u96 Z1528 96),Z2379,Z3603⟩,⟨(R u82 Z902 82),(R u34 Z1815 34),Z2697,Z3823⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3952,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u119 Z1168 119),Z2059,Z2968⟩,⟨⟨Z541,Z4034,Z541,Z541⟩,Z1370,Z2261,Z3339⟩,⟨⟨Z676,Z4136,Z676,Z676⟩,(R u63 (R u31 Z1571 31) 63),Z2512,Z3661⟩,⟨Z961,Z1866,Z2757,Z3854⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
