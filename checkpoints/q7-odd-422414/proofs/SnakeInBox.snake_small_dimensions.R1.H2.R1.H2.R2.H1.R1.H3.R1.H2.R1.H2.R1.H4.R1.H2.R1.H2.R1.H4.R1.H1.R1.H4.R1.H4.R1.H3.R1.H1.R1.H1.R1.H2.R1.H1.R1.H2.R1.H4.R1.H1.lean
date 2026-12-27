import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2396493 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106115288719529) (lf 1892455) (lf 138550679928886)) (node (lf 12013723795) (lf 1745097) (lf 16443662547) (lf 133055940280416)) (node (lf 1859747) (lf 132505178595533) (lf 1007711) (lf 1859747)) (node (lf 96768768688270) (lf 119311441666201) (lf 138548666662936) (lf 96768768688270))) (node (node (lf 13355786375) (lf 4501284810151336230954) (lf 136905372803273) (lf 113262583201856)) (node (lf 10268893319) (lf 127007486173319) (lf 2040051) (lf 16241279082)) (node (lf 96218610196615) (lf 14430150867) (lf 3162371) (lf 96218610196615)) (node (lf 106114751783057) (lf 14832787611) (lf 138548935098396) (lf 106114751783057))) (node (node (lf 13624254603) (lf 139100905971869) (lf 1080994217999302828) (lf 15435874371)) (node (lf 32437539397651) (lf 1663051) (lf 576527279736946744) (lf 32437539397651)) (node (lf 15637749927) (lf 1761367) (lf 95667175669776) (lf 15637749927)) (node (lf 1089970077883973778) (lf 15101304989) (lf 16241680498) (lf 1089970077883973778))) (node (node (lf 13892722831) (lf 12953559225) (lf 4722875450107926020144) (lf 133054732320846)) (node (lf 1581213) (lf 4058707078016750108686) (lf 4722929499901061333052) (lf 1581213)) (node (lf 15906218155) (lf 118211661586583) (lf 10939990040) (lf 15906218155)) (node (lf 1499191) (lf 576514084792107088) (lf 133052584837166) (lf 1499191)))) (node (node (node (lf 1597575) (lf 136901614297257) (lf 495452590436827174) (lf 13825065018)) (node (lf 14161436819) (lf 1876181) (lf 2007157) (lf 868453)) (node (lf 1482915) (lf 123709085573265) (lf 778303) (lf 1482915)) (node (lf 26941189365777) (lf 136903762026649) (lf 10469457948) (lf 26941189365777))) (node (node (lf 11208417415) (lf 4501284809600976371738) (lf 61030211084331) (lf 126456722931776)) (node (lf 14429642899) (lf 7047094345) (lf 1990887) (lf 136355548954736)) (node (lf 100617059360903) (lf 14430134419) (lf 3326245) (lf 100617059360903)) (node (lf 132503030833297) (lf 120960373571738) (lf 1335354) (lf 132503030833297))) (node (node (lf 11476885643) (lf 4362592311) (lf 7584211023) (lf 16107044931)) (node (lf 10537361555) (lf 927853687049044106) (lf 16712016089) (lf 10537361555)) (node (lf 15637881001) (lf 52232641372183) (lf 13087408144) (lf 15637881001)) (node (lf 7852204085) (lf 139103322218709) (lf 11677417518) (lf 7852204085))) (node (node (lf 113811198697611) (lf 581699) (lf 132507057660081) (lf 15369683030)) (node (lf 1843353) (lf 113813078204559) (lf 139104664527037) (lf 1843353)) (node (lf 15906349229) (lf 1777753) (lf 105563317338136) (lf 15906349229)) (node (lf 279253416822489110) (lf 15101272273) (lf 105565330604086) (lf 279253416822489110)))) (node (node (node (lf 1335443) (lf 136901614280857) (lf 15503777959) (lf 1876026)) (node (lf 954862087519248530) (lf 98531217785703672605851654) (lf 136905641320629) (lf 16644874360)) (node (lf 1482925) (lf 132505178579089) (lf 8658067553) (lf 1482925)) (node (lf 62125695688721) (lf 136903761928345) (lf 117658213859356) (lf 62125695688721))) (node (node (lf 84122371432583) (lf 68723570860061) (lf 4501501009324950503466) (lf 136352327729216)) (node (lf 7896026202252887867526) (lf 13490512009) (lf 1892535) (lf 138555109113976)) (node (lf 8486322024707362447522) (lf 7852433491) (lf 3318163) (lf 8486322024707362447522)) (node (lf 7084346957107568115856) (lf 14094516378) (lf 14362632278) (lf 7084346957107568115856))) (node (node (lf 918828891648401546) (lf 4228309039) (lf 7449960495) (lf 16644595832)) (node (lf 8117414155484147122316) (lf 13758980237) (lf 8389615731) (lf 8117414155484147122316)) (node (lf 58827831894059) (lf 423386749323493398) (lf 15369109520) (lf 58827831894059)) (node (lf 16443154611) (lf 6510338135) (lf 113261375242286) (lf 16443154611))) (node (node (lf 13892968591) (lf 1663171) (lf 132506990543024) (lf 133055269191766)) (node (lf 12953297049) (lf 114363102445710) (lf 139104597278908) (lf 12953297049)) (node (lf 26941189349391) (lf 66526963769369) (lf 117657945423896) (lf 26941189349391)) (node (lf 828762948696850582) (lf 8929260084949279064226) (lf 117659958689846) (lf 828762948696850582)))) (node (node (node (lf 4764917767) (lf 9150449853405433594024) (lf 108807456308923179341512744) (lf 16241279034)) (node (lf 47832446984211) (lf 127008023060679) (lf 139104933028021) (lf 133056342933606)) (node (lf 1368103) (lf 8265082710607389065360) (lf 8658034753) (lf 1368103)) (node (lf 106114751783085) (lf 9150562459341049888920) (lf 10469851164) (lf 106114751783085))) (node (node (lf 900812294652502150) (lf 139101174472885) (lf 139104396091597) (lf 14362894422)) (node (lf 12416393353) (lf 15638143177) (lf 70926621122649) (lf 12416393353)) (node (lf 1384489) (lf 14832836821) (lf 3187075) (lf 1384489)) (node (lf 63225878470707) (lf 68725987057693) (lf 15436374118) (lf 63225878470707))) (node (node (lf 43433863553039) (lf 576496490592567352) (lf 1974385) (lf 15369617486)) (node (lf 10403111055) (lf 15906480269) (lf 8255332411) (lf 10403111055)) (node (lf 95668988559498) (lf 119311441748119) (lf 133050571571216) (lf 95668988559498)) (node (lf 12685058197) (lf 436900847076180048) (lf 15369355310) (lf 12685058197))) (node (node (lf 14027202705) (lf 1646787) (lf 549502933931933778) (lf 15369764960)) (node (lf 417827) (lf 53331750412305) (lf 1056879) (lf 417827)) (node (lf 4058562945234340462606) (lf 123709622509769) (lf 10201415704) (lf 4058562945234340462606)) (node (lf 66524279136281) (lf 1876195) (lf 12214681654) (lf 66524279136281))))) (node (node (node (node (lf 1138823) (lf 106115288719513) (lf 495453140528414790) (lf 12885426234)) (node (lf 14161207443) (lf 1876169) (lf 16443662515) (lf 136354475212896)) (node (lf 10773348927599370633250) (lf 123709085573321) (lf 1007679) (lf 10773348927599370633250)) (node (lf 96768768655502) (lf 136903762043033) (lf 10940022812) (lf 96768768655502))) (node (node (lf 10134610055) (lf 4501284810151336230938) (lf 136905372803241) (lf 117660629778496)) (node (lf 12282175639) (lf 8486430125394151096454) (lf 2040039) (lf 16643981418)) (node (lf 127005338443943) (lf 16309199059) (lf 3187075) (lf 127005338443943)) (node (lf 132504104607919) (lf 14832722075) (lf 11678277678) (lf 132504104607919))) (node (node (lf 10403045515) (lf 864795044384964764) (lf 1135037413527748780) (lf 15436636262)) (node (lf 32437539397643) (lf 13893214411) (lf 16712114409) (lf 32437539397643)) (node (lf 12416589993) (lf 52232775720983) (lf 100065222246416) (lf 12416589993)) (node (lf 1089971177395601554) (lf 16980353237) (lf 16644333688) (lf 1089971177395601554))) (node (node (lf 113811198713999) (lf 12953559217) (lf 4722875450107657584688) (lf 136353267253326)) (node (lf 1843357) (lf 114912858300615) (lf 4722929499901061201980) (lf 1843357)) (node (lf 12685025453) (lf 14430134423) (lf 95667712540696) (lf 12685025453)) (node (lf 279253966913945638) (lf 123709890961617) (lf 136351119769646) (lf 279253966913945638)))) (node (node (node (lf 1204363) (lf 136901614297241) (lf 15638257863) (lf 14362001466)) (node (lf 7748434236364146507923) (lf 1026937276964864194) (lf 68727597867123) (lf 1876074)) (node (lf 1417385) (lf 132505178595473) (lf 576527829895462974) (lf 1417385)) (node (lf 26941189333009) (lf 136904298930377) (lf 105563585773596) (lf 26941189333009))) (node (node (lf 13355901063) (lf 1548349) (lf 61030076801067) (lf 12885770304)) (node (lf 12282159239) (lf 14027399367) (lf 1990871) (lf 138554572243056)) (node (lf 127005875364007) (lf 16309182611) (lf 3178821) (lf 127005875364007)) (node (lf 132504104607913) (lf 14765670554) (lf 12886237248) (lf 132504104607913))) (node (node (lf 13624369291) (lf 4362592303) (lf 7584210991) (lf 16107724912)) (node (lf 1269907) (lf 14027432139) (lf 16712016057) (lf 1269907)) (node (lf 15637749897) (lf 423386749323591750) (lf 113259361976336) (lf 15637749897)) (node (lf 12416622771) (lf 139103322218701) (lf 105564793733166) (lf 12416622771))) (node (node (lf 11745222791) (lf 680003) (lf 132506789224625) (lf 126458199326806)) (node (lf 1581201) (lf 114363102478534) (lf 139104127525053) (lf 1581201)) (node (lf 15906218125) (lf 66526963769431) (lf 10201096216) (lf 15906218125)) (node (lf 12416639143) (lf 123709823844560) (lf 12214362166) (lf 12416639143)))) (node (node (node (lf 1597587) (lf 136902151184553) (lf 1044962122311188646) (lf 15435874362)) (node (lf 954862087519273109) (lf 118211393167559) (lf 139104664576213) (lf 16913309820)) (node (lf 1876141) (lf 132506252353737) (lf 8658067521) (lf 1876141)) (node (lf 35737416605713) (lf 9150593986187843240136) (lf 123155772080156) (lf 35737416605713))) (node (node (lf 92919001325703) (lf 35738221977629) (lf 4501501008774590709802) (lf 138551351017536)) (node (lf 1253401) (lf 14564335817) (lf 1761463) (lf 1253401)) (node (lf 8486285992611741450374) (lf 14564368595) (lf 3309929) (lf 8486285992611741450374)) (node (lf 8855234388183685070992) (lf 1810525) (lf 15033172003) (lf 8855234388183685070992))) (node (node (lf 918828892453707914) (lf 1581121) (lf 7449927759) (lf 16913031292)) (node (lf 1269911) (lf 14832771277) (lf 8389615723) (lf 1269911)) (node (lf 96218878664843) (lf 423386199232135190) (lf 126453501706256) (lf 96218878664843)) (node (lf 12685090997) (lf 6510338127) (lf 117659421818926) (lf 12685090997))) (node (node (lf 7600842263877932630150) (lf 1728707) (lf 132506722107568) (lf 136353804124246)) (node (lf 15101075609) (lf 113813011087502) (lf 139104060407996) (lf 15101075609)) (node (lf 4058562945784431853606) (lf 123709622509781) (lf 123155503644696) (lf 4058562945784431853606)) (node (lf 1515577) (lf 1089996469384528034) (lf 123157516910646) (lf 1515577)))) (node (node (node (lf 9597689991) (lf 9150449853405433594008) (lf 136905372803303) (lf 16643981370)) (node (lf 47832446984199) (lf 118210990497927) (lf 139104664330421) (lf 136354877866086)) (node (lf 56628540203047) (lf 8855378520966094717072) (lf 8657969249) (lf 56628540203047)) (node (lf 132503030849709) (lf 9150593986187843141784) (lf 131951865233436) (lf 132503030849709))) (node (node (lf 900812294652559497) (lf 106115557073053) (lf 139104396091565) (lf 15033172035)) (node (lf 14564139161) (lf 14564270217) (lf 576527280542384216) (lf 14564139161)) (node (lf 11879653543) (lf 16443449557) (lf 83572547584016) (lf 11879653543)) (node (lf 100617462112403) (lf 15101305045) (lf 868387) (lf 100617462112403))) (node (node (lf 9731956871) (lf 576496490592567344) (lf 62129856716849) (lf 126457662455886)) (node (lf 10335993998) (lf 1695823) (lf 8255266875) (lf 10335993998)) (node (lf 4094042157) (lf 14564384967) (lf 136349106503696) (lf 4094042157)) (node (lf 16443220149) (lf 576514084926357592) (lf 126455514972206) (lf 16443220149))) (node (node (lf 7674638247921714299016) (lf 1679555) (lf 549502933931933746) (lf 126458870415456)) (node (lf 1368227) (lf 62127843434513) (lf 1056863) (lf 1368227)) (node (lf 97318524477583) (lf 136904298930391) (lf 131951596797976) (lf 97318524477583)) (node (lf 66524816023577) (lf 1908965) (lf 131953610063926) (lf 66524816023577))))) (node (node (node (node (lf 1204359) (lf 136902151184567) (lf 495453140528414758) (lf 548922)) (node (lf 12013756563) (lf 1745101) (lf 16309182643) (lf 138553498501216)) (node (lf 1384611) (lf 132505178595529) (lf 909407) (lf 1384611)) (node (lf 96218677297294) (lf 136904298930389) (lf 95667980976156) (lf 96218677297294))) (node (node (lf 11208351879) (lf 4501284810151336165402) (lf 132506789159081) (lf 123158187999296)) (node (lf 14429659287) (lf 8486466154191170060422) (lf 2040023) (lf 16912449642)) (node (lf 100616656707719) (lf 14295916691) (lf 3350935) (lf 100616656707719)) (node (lf 132503030849681) (lf 14161633435) (lf 12215148598) (lf 132503030849681))) (node (node (lf 11476787339) (lf 1135011022027194524) (lf 7584211051) (lf 868419)) (node (lf 10537361547) (lf 13758980235) (lf 16712114393) (lf 10537361547)) (node (lf 11879653513) (lf 52232641470535) (lf 9664151568) (lf 11879653513)) (node (lf 1482805) (lf 16980353229) (lf 16912769148) (lf 1482805))) (node (node (lf 11745222795) (lf 12953526449) (lf 132507057856721) (lf 138552290541646)) (node (lf 1253521) (lf 114912858300559) (lf 4722929499900524331068) (lf 1253521)) (node (lf 11879686285) (lf 14430036119) (lf 100065759117336) (lf 11879686285)) (node (lf 279253966913945622) (lf 15101305049) (lf 138550143057966) (lf 279253966913945622)))) (node (node (node (lf 1335435) (lf 106115288703129) (lf 15638257831) (lf 15033172026)) (node (lf 810733705035423890) (lf 1630279) (lf 112434676557187076642734132) (lf 16108003440)) (node (lf 1482921) (lf 132506252353741) (lf 8658067577) (lf 1482921)) (node (lf 35737416622097) (lf 123709622395033) (lf 13087506460) (lf 35737416622097))) (node (node (lf 13356032135) (lf 35738222026781) (lf 4501501009324950700106) (lf 131954281152576)) (node (lf 14429642887) (lf 14564270279) (lf 1990839) (lf 136355683172466)) (node (lf 127005338427527) (lf 8929188018558074372242) (lf 3293509) (lf 127005338427527)) (node (lf 132503030800529) (lf 14765605018) (lf 1597603) (lf 132503030800529))) (node (node (lf 13624500363) (lf 4228341815) (lf 7449960551) (lf 16241942642)) (node (lf 1269899) (lf 14832738507) (lf 136905641238745) (lf 1269899)) (node (lf 8560118009301034123400) (lf 3468384250458863616022) (lf 117657408552976) (lf 8560118009301034123400)) (node (lf 12685058227) (lf 139103322218653) (lf 11677491246) (lf 12685058227))) (node (node (lf 13892706439) (lf 811075) (lf 132506990739664) (lf 14362165334)) (node (lf 1843345) (lf 936862535504150670) (lf 139104597410012) (lf 1843345)) (node (lf 8707709976289488486540) (lf 53332287348761) (lf 13087473688) (lf 8707709976289488486540)) (node (lf 12416639127) (lf 63229100089443) (lf 13087719478) (lf 12416639127)))) (node (node (node (lf 873787397950750854) (lf 136902151184537) (lf 1908841) (lf 868410)) (node (lf 1237015) (lf 127007486189767) (lf 139104664576181) (lf 15435907174)) (node (lf 1876149) (lf 132505178546321) (lf 8658034801) (lf 1876149)) (node (lf 35737416572945) (lf 8265118743802991411352) (lf 15369207836) (lf 35737416572945))) (node (node (lf 756688309946753158) (lf 68723839311901) (lf 1941613) (lf 13826023502)) (node (lf 48932092846103) (lf 15638077641) (lf 1117025763931635894) (lf 48932092846103)) (node (lf 8486322021408760414342) (lf 14832804051) (lf 3178869) (lf 8486322021408760414342)) (node (lf 8855301943827363070096) (lf 53332555767837) (lf 15033720928) (lf 8855301943827363070096))) (node (node (lf 918828892453732493) (lf 292768064666533936) (lf 7449927727) (lf 117661569302606)) (node (lf 1269903) (lf 15906513101) (lf 8389615675) (lf 1269903)) (node (lf 95669055742114) (lf 119311441748167) (lf 9664544784) (lf 95669055742114)) (node (lf 12416622741) (lf 6376054863) (lf 123156980039726) (lf 12416622741))) (node (node (lf 11879456911) (lf 1859779) (lf 1085497268139327664) (lf 138552827412566)) (node (lf 1008911880117485712) (lf 1712209) (lf 1139544861982818492) (lf 1008911880117485712)) (node (lf 4058562945784431853582) (lf 136903762043093) (lf 15369175064) (lf 4058562945784431853582)) (node (lf 35737953558553) (lf 860261) (lf 15369420854) (lf 35737953558553)))) (node (node (node (lf 10134560903) (lf 9150418326558640242840) (lf 132506789404873) (lf 16912449594)) (node (lf 10268893331) (lf 127008023109831) (lf 9298276040563618513076) (lf 138553901154406)) (node (lf 56628540137479) (lf 8855446076609772716176) (lf 8657969217) (lf 56628540137479)) (node (lf 106114751783081) (lf 9150593986187708924056) (lf 133051376877596) (lf 106114751783081))) (node (node (lf 1138699) (lf 139101174472877) (lf 132507057627309) (lf 15033983072)) (node (lf 7969822186296669536392) (lf 15638012041) (lf 576527280542384184) (lf 7969822186296669536392)) (node (lf 12416524455) (lf 16443482325) (lf 85771570872336) (lf 12416524455)) (node (lf 819754100241744018) (lf 15101305037) (lf 1335402) (lf 819754100241744018))) (node (node (lf 113809185431687) (lf 576496490592534576) (lf 4722875450107926216784) (lf 13825294414)) (node (lf 1286297) (lf 4058707078566841499662) (lf 2072701) (lf 1286297)) (node (lf 11879686315) (lf 119311441649815) (lf 138548129792016) (lf 11879686315)) (node (lf 16443154581) (lf 576514084926357584) (lf 11677810734) (lf 16443154581))) (node (node (lf 10134659219) (lf 1745091) (lf 549502933931802674) (lf 15033253984)) (node (lf 1400995) (lf 62128917192721) (lf 1056831) (lf 1400995)) (node (lf 792729753094504590) (lf 123709622509721) (lf 133051108442136) (lf 792729753094504590)) (node (lf 106115288719541) (lf 1941733) (lf 133053121708086) (lf 106115288719541))))) (node (node (node (node (lf 1335431) (lf 101717107875993) (lf 495453140528185382) (lf 1597498)) (node (lf 14161240211) (lf 1876173) (lf 1099011914909499570) (lf 15436914790)) (node (lf 1417379) (lf 132506252353743) (lf 909375) (lf 1417379)) (node (lf 1450033) (lf 123709622493337) (lf 100066027552796) (lf 1450033))) (node (node (lf 13355835527) (lf 4501275802401721630746) (lf 9150634525732254580904) (lf 15369502784)) (node (lf 12282159251) (lf 1646665) (lf 2039991) (lf 133057014022256)) (node (lf 127004935774343) (lf 16309215443) (lf 3178789) (lf 127004935774343)) (node (lf 132504104607917) (lf 14765670602) (lf 475171) (lf 132504104607917))) (node (node (lf 13624270987) (lf 4362592315) (lf 7584211047) (lf 1597546)) (node (lf 1286299) (lf 13893197963) (lf 16712114361) (lf 1286299)) (node (lf 15637815465) (lf 52232641470487) (lf 105562780467216) (lf 15637815465)) (node (lf 7852171315) (lf 16980353181) (lf 100067235512366) (lf 7852171315))) (node (node (lf 13892706443) (lf 106115490054320) (lf 132507057856689) (lf 123159664394326)) (node (lf 1581209) (lf 114912858267791) (lf 139104664527069) (lf 1581209)) (node (lf 15906250925) (lf 972895731106496662) (lf 10201022488) (lf 15906250925)) (node (lf 279253966913847318) (lf 15101305041) (lf 12214288438) (lf 279253966913847318)))) (node (node (node (lf 1597579) (lf 136902151184565) (lf 128108608413863) (lf 827450)) (node (lf 954848893111279762) (lf 56630687948871) (lf 139104933028083) (lf 16242221170)) (node (lf 1876137) (lf 123709085556881) (lf 8658067569) (lf 1876137)) (node (lf 62126769446959) (lf 136904298930329) (lf 113260167282716) (lf 62126769446959))) (node (node (lf 7305658333200028598407) (lf 68723839311931) (lf 4501501009324950700074) (lf 133053792796736)) (node (lf 14429905047) (lf 15638012103) (lf 1892567) (lf 138554706460786)) (node (lf 6715398561535624495238) (lf 1744981) (lf 3162439) (lf 6715398561535624495238)) (node (lf 132504104607889) (lf 120960373571738) (lf 13825761358) (lf 132504104607889))) (node (node (lf 7453250302387237781643) (lf 4228341807) (lf 7449960527) (lf 16643981379)) (node (lf 12684861595) (lf 15906480331) (lf 1121530463204868280) (lf 12684861595)) (node (lf 1400875) (lf 423386749323591702) (lf 123154966773776) (lf 1400875)) (node (lf 12148170901) (lf 9298167940976408625308) (lf 13087653934) (lf 12148170901))) (node (node (lf 113811198697607) (lf 1630403) (lf 132506990739632) (lf 131955757547606)) (node (lf 1843393) (lf 114363102478478) (lf 139104597409980) (lf 1843393)) (node (lf 1433647) (lf 66526426882073) (lf 113259898847256) (lf 1433647)) (node (lf 12282290327) (lf 1035953273856082082) (lf 113261912113206) (lf 12282290327)))) (node (node (node (lf 1105927) (lf 136901614182553) (lf 66528037642343) (lf 16107044922)) (node (lf 47832447000599) (lf 113812943986823) (lf 139104933028053) (lf 131956831289446)) (node (lf 1026919682631073954) (lf 132506252353681) (lf 8658034785) (lf 1026919682631073954)) (node (lf 62126769446929) (lf 9150593986187843240088) (lf 126454307012636) (lf 62126769446929))) (node (node (lf 900803498022609030) (lf 106115557138589) (lf 68727060930667) (lf 14362001475)) (node (lf 12416393367) (lf 14027399305) (lf 2039929) (lf 12416393367)) (node (lf 8486322024707295297670) (lf 16443416787) (lf 3342709) (lf 8486322024707295297670)) (node (lf 1466419) (lf 53332555702301) (lf 1876131) (lf 1466419))) (node (node (lf 1171471) (lf 4722659250934311747632) (lf 7449731119) (lf 123159127523406)) (node (lf 1237135) (lf 15906611405) (lf 8255332459) (lf 1237135)) (node (lf 94569476931722) (lf 14564384979) (lf 131951059927056) (lf 94569476931722)) (node (lf 16443187381) (lf 1843297) (lf 11677769774) (lf 16443187381))) (node (node (lf 14026940559) (lf 11953940565911115726914) (lf 1990771) (lf 15033213024)) (node (lf 319523) (lf 62128917192783) (lf 1056891) (lf 319523)) (node (lf 4058562945784431820814) (lf 119311441764505) (lf 126454038577176) (lf 4058562945784431820814)) (node (lf 66524816023607) (lf 958565) (lf 126456051843126) (lf 66524816023607)))) (node (node (node (lf 11208302727) (lf 9150449853405433495704) (lf 132506789404841) (lf 13087801408)) (node (lf 118207768879251) (lf 118211393151111) (lf 9150688575524852891828) (lf 16107044970)) (node (lf 100617059377319) (lf 1728595) (lf 8657838145) (lf 100617059377319)) (node (lf 132503030849705) (lf 14832787659) (lf 136349911810076) (lf 132503030849705))) (node (node (lf 11476770955) (lf 139101174472861) (lf 139104127393965) (lf 1876163)) (node (lf 1269787) (lf 8560262142083443769480) (lf 576527280542253112) (lf 1269787)) (node (lf 11342766217) (lf 9003002018649834406036) (lf 10939924496) (lf 11342766217)) (node (lf 1089971177462849698) (lf 16980386013) (lf 16107462768) (lf 1089971177462849698))) (node (node (lf 11745239183) (lf 106115557171377) (lf 4722875450107926216752) (lf 131955220676686)) (node (lf 1286289) (lf 4058707078566841466894) (lf 4722929499901061333084) (lf 1286289)) (node (lf 12684992683) (lf 14430134471) (lf 85772107743256) (lf 12684992683)) (node (lf 9002857885867424759956) (lf 576514084926324816) (lf 131953073193006) (lf 9002857885867424759956))) (node (node (lf 14161191059) (lf 1679561) (lf 549502383035138098) (lf 131956428636256)) (node (lf 1466531) (lf 123709085573325) (lf 1007727) (lf 1466531)) (node (lf 96768768688294) (lf 136903762043081) (lf 136349643374616) (lf 96768768688294)) (node (lf 101717107974297) (lf 2007269) (lf 136351656640566) (lf 101717107974297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ace0c881970b95 0x1acc2a0818f0a8d 0x1ad6159828a8d67 0x1ade17982ab05dd) (w 0x176a35cc6b308c5 0x177a35dc6970896 0x1aee35d844708aa 0x102235ec18d04b9)) (q (w 0x105c34146bf8236 0xdc42bb46c18cf6 0xdc42bd46c3882e 0x972362c6a90cfe) (w 0xacc1ce46c7832e 0xe061c0828a873b 0x171a364c4170975 0x972365c24b0492))) (q (q (w 0xbf42a946cd83f6 0x111c28546cf8d2e 0x9240fb81e28da3 0x1b5616586b48da7) (w 0xa341a546d785e2 0xb9415b802e8db3 0x1b7608d81728db7 0x97236fc2f507bd)) (q (w 0xbf41ef46e1831e 0x1b9619580148dc7 0x1b9e12382490bcd 0x1ba6222844d0d2d) (w 0x1ae236bc6d705e5 0x5440ba46b9882e 0x92c12385c88dd7 0x1bbe1b583de8ddb)))) (q (q (q (w 0x36a378c0dd0b21 0x103c21346f3815e 0x8bc12b46f5855e 0x93c0c7817284af) (w 0xe600f80388def 0x143437cc4170981 0x57c0b084ee8df7 0x1bfe11782588dfb)) (q (w 0x1c0631283bf0c65 0x1c0e31c85b10029 0x1c162e380710bdd 0x1832383c24704b5) (w 0x1a12384c6030a3e 0x194c00a470b8a26 0x16ac00a470d8b8a 0x18f400a470f8c3e))) (q (q (w 0x16a400a47118b6a 0xc0c14547138c0e 0xf241454715877a 0xb1c31047178796) (w 0xf1416183ac8e33 0xdde1bb83808e37 0xe0638880670cad 0x1c761e983d50ccd)) (q (w 0x175238fc2e906cd 0x188a390c65700e2 0x174a391c62507a2 0x1c841e8865500e2) (w 0x1c9e17f828a8e4b 0x52394c6270c42 0x33400a45b78b6e 0x9cc1d3472b8196))))) (q (q (q (q (w 0x12fc341472d84e2 0xff41ff84ec8e5f 0x127c16a84ec8e63 0x169400a47338516) (w 0x7dc33947358bda 0xa2a39bc6230be2 0xdac2ff4739878a 0x1a0a39dc5f30be2)) (q (w 0x1cf62f9862503ee 0xa2a39fc07101b5 0x66408b47418776 0x1d0e34985c50bca) (w 0x138a3a2c0710301 0x6742f2474789a2 0x16c408b47438e86 0x14ac13b47498cd2))) (q (q (w 0xff41ff84ee8a57 0x1a4c2e281168e97 0x112c22a84188e9b 0x1d3e0f781848833) (w 0x149608185250a51 0x182a294c0830755 0x1d4e306875187a2 0xca43aac0670e1d)) (q (w 0x1942e847578c42 0x19406d475980ce 0x1d563aa86208eb7 0x1c43aec2510b95) (w 0x1c123afc6210bd2 0x1d7e3af824b0492 0x523b0c1a304cd 0x143431847638196)))) (q (q (q (w 0x146433947658a26 0x199418386aa8ecf 0x145428e86308ed3 0x19bc20d866a8ed7) (w 0x144428686828edb 0x145428d86828edf 0x189428b86308ee3 0x147c28c86828ee7)) (q (w 0x145c2ff47738ee6 0x9bc15247758be6 0x1de616383a68eef 0x16823bdc12b0309) (w 0x142a3bec22f045a 0x8b42cb477f89a2 0x8b430c47818c26 0x8d42f247838b3a))) (q (q (w 0x5840bf47858b0a 0x1e1e183819b08e2 0x1e262d185cf0029 0x1e2e32a84530cd5) (w 0x1e3631a85af0029 0x1a6a3c7c3ed0cf9 0x4ca3c8c67b0a2e 0xad4213413381f6)) (q (w 0x1a7a3c9c47108de 0x60a3cac44d088e 0x1aa23cbc11f033a 0x1dc63b8867f0a2e) (w 0x1e6615982b908e5 0xbcc15982cb0639 0x11442ef479b85e2 0x11142ee479d8d3e)))))) (q (q (q (q (q (w 0x178a225c79d0896 0x19f23cec5d306d6 0x1e862ea879f88a2 0x1e8e182841d057d) (w 0x1e9614082850639 0x10dc28284fb08c1 0x1ea6360845c8f4f 0x17cc3d5c09703cd)) (q (w 0x1eb60c1811903d6 0x7cc28487a7030e 0xf541e8865700e2 0x1ec624584be8f5f) (w 0x1ea427d84a90d02 0x10dc341850509f6 0x7ac0f385f28f53 0xf440f985090232))) (q (q (w 0x50c0ae81b48f67 0x39c3d98183030a 0xdbc1a1857301ca 0xf4432b80710d06) (w 0xbc21a1c45907aa 0xbd433d87b38542 0x3343d386fb0e22 0x1c8c06d81970196)) (q (w 0x39407380b70a9e 0x99410f47a783e6 0x12c420881830286 0x7cc37d867a8f6b) (w 0x1ebc17a82f10f6a 0xd041a187a70ae6 0xf4432b80710d06 0x31c06d434387aa)))) (q (q (q (w 0x69410f80f503da 0x15cc3d681430346 0xd0c33f81f30a12 0x195c03886850cfa) (w 0x9621a1c3d107aa 0x1c8c2c987a7846a 0x13ec1a180e701ba 0x1a141a081f30a12)) (q (w 0x1af4391434387a2 0x1ebe0a882248f5b 0x31c30685930462 0x1ed62848501017e) (w 0x1a043dbc1b90c19 0x79408d867b0952 0x2540f685f303ce 0x7cc28487b501b6))) (q (q (w 0x87c086821a8f73 0x42c088821c8437 0x19f43dc8684843f 0x1ee61e883430baa) (w 0xdbc2b980e70f59 0x142427d848b097e 0xf44341834103e6 0x142427d86bc8f77)) (q (w 0x39c3d585728f7b 0x19ec08d87bd0e46 0x17cc3dd86810952 0xd041e881f30a12) (w 0xb0418f83b08f77 0x1f0621984790f7f 0x15cc3e1c36f097d 0xf440f984fb0406))))) (q (q (q (q (w 0x12b4340848b0f5a 0x1ee4030854f0f76 0x195c34283430baa 0xd041ea83d10d06) (w 0xd0e0f9850909f6 0x17cc28087b708f5 0x12bc33d83ed0966 0x199c25586810916)) (q (w 0x1a0c34283430cfa 0x1ee60dc82228f5b 0x11bc33f47bb8462 0x11bc16a84428f8b) (w 0x1f1e087814908e6 0x9fc16a842708e5 0x86408a87930886 0x1f2625784b30f8e))) (q (q (w 0x1f2e21b841708b9 0x8623e6c32106cd 0xb223e7c10b0222 0x1f461d583b1059a) (w 0x29406d47d380e2 0x1f3c0ab8049008a 0x1f5607e84b30436 0x36c0f680b70161)) (q (w 0x1f5e001800b008a 0x36c0f680b70435 0x7b4038815883db 0x60a3ebc0fd0fae) (w 0x5743e7807103d6 0x1f5c024815702b2 0xd0c07e87d50caa 0x9620acc7ad07a6)))) (q (q (q (w 0x1c8c06387530efa 0x1f560f9850909f6 0xe94179825d0c41 0x61c09a802d06ce) (w 0x13ec0c28181027a 0x12bc25981f30a12 0x1f660a181b08faf 0x197c08d81510ded)) (q (w 0x196c2e886090cba 0x1bde28286210bde 0xba3edc13d0261 0x9cc1b347dd853e) (w 0x1f743b147df84de 0x1f643e486f70fb6 0x5643d683d30fae 0x39405c87cf095e))) (q (q (w 0x86c05280bb0fbe 0x86205cc7d50966 0x2e20acc1050212 0x1f542598159019a) (w 0x1f2418e82ea8173 0x9bc138827904f6 0x1c403080150fb2 0x12cc0ac87cf00da)) (q (w 0x1f643e486f682b3 0x5643c6806b00b6 0x2e402187ad07a6 0x32c25987cf095e) (w 0x1bde036801480b7 0x16c431c86550196 0xd0c05c804300b6 0x153202dc7ad07a6))))))) (q (q (q (q (q (q (w 0x13ec39187250d7a 0xf4c1a181f30a12 0x16c0f680610f5a 0xec405d871e8173) (w 0x56410d80a90652 0x7b403380b90966 0x8d43a3405b80b6 0x122c2c780b98772)) (q (w 0x12ac10d866101ba 0x195433186650966 0x16c1e984fb0c42 0xd9a02dc7ad0686) (w 0xec416182e906ee 0x2e204fc329013e 0xdc425f40b989f6 0x56621b84de8177))) (q (q (w 0x14040f6c1b908f5 0xec406383ce8437 0x9cc13d827d0e5a 0x39c10e471f84e2) (w 0x1c7c00a81050212 0x12cc036806700b6 0xf3c19c83668ec7 0xec41d582c305d2)) (q (w 0x1f2605480cb0652 0x1d8e02d80e10ec6 0x11823e7c18702e9 0x19bc21b82fd0322) (w 0xb0c172844308e2 0x19b4334850509f6 0x1f5e3d886708fab 0x87c3ea83b10656)))) (q (q (q (w 0xf4c39281f309f6 0x15c41b880610a9a 0x32c13280e70f5a 0x1b41a187630e06) (w 0x1f5a3eac05b00ce 0x15c41b887d5095a 0x7cc27d876301ce 0x1d8e02d87ad0686)) (q (w 0xfb423d81b90c11 0x17bc32d86610916 0x197425984af0956 0xd0c28087630caa) (w 0x15ba3b1c7ad07a6 0x198424580e70176 0x7cc27d86550956 0x2a400a47d587a6))) (q (q (w 0x36c16387db815a 0x13ec25f47e18762 0x19bc25586a68fc7 0x1564255854c8fcb) (w 0xabc20584268fcf 0x1f943e3847307f6 0x102e17a82f105fa 0xc043f4c3fd0885)) (q (w 0x1a623f5c47308de 0x19c23f6c4af0956 0x1fbe3f6866b0952 0x1f2e28284fb0f95) (w 0x109c3c9827f0885 0x1fc63e387eb07f6 0x1f2c33684ab0d41 0x1fbc20087f10fca))))) (q (q (q (q (w 0x1f8c24587e70816 0x1f5a205c1f3043e 0x99420584ad0966 0x1f540f984fb01d6) (w 0xd0c3d6805b0ec6 0x1d8e11882248817 0x1f5e3d683710815 0x1fc436286c30979)) (q (w 0x15f424582650816 0x12cc25784ab043e 0x7cc27d87d70ae2 0xd0c3d6805b0faa) (w 0x1aaa205c05b01ce 0x9941b887f10df2 0x13ec073821f0b02 0x12cc1e9866503e6))) (q (q (w 0x1f22361c4af0d3a 0x1b0c33a46c581c2 0x16c3d683430816 0x1b436280148817) (w 0xd8c3f046c380ce 0xe941b346c581b6 0xa7c17987c98f36 0x32c06680d3002a)) (q (w 0x3ac13287f10d8a 0x12bc36180e7043e 0x194433186730966 0xf4c02d840b0b86) (w 0x164202dc3430f5a 0x2fc06387530f76 0x182a1a1c5090a02 0x36c04a81e50372)))) (q (q (q (w 0x19c433a85f10686 0x128425381f30a12 0x17521a1c05b094a 0x102e08c811b0306) (w 0x7a23d6c50903ce 0x183408d87bb8372 0x25c3d681990baa 0x19ec3408573022e)) (q (w 0xf442da86790be6 0x85410782130686 0x128c25381f30a12 0x9721a1c05b0942) (w 0x61c3eac50909f6 0xd2420447d783e6 0xfb43eb840b0f5a 0x19f42f9867b0d02))) (q (q (w 0x129c0f9850507a2 0xd0c39184a10946 0x1d4a1a4c05b094a 0x19d428484fb0dfe) (w 0x7cc1a187230692 0x182a1a1c05b094a 0x14140bc834982a2 0x5440bc47ad8a12)) (q (w 0x17c408d87530faf 0x1424282866b0cda 0x1c9402b84a3094e 0x1f5a3f0c4a50e3a) (w 0x18343f2c5090a0a 0x17cc33d811b0fcf 0x1c943f083d10cfa 0x129438e834300ae)))))) (q (q (q (q (q (w 0x16e02d84a70946 0x1c8a1a1c0570fcd 0x15123f3c631094a 0xf4c3f8c60900c2) (w 0x16a436187528fe7 0xf4c30486030c0e 0x1f943f987bd0feb 0x18521a1c34300ae)) (q (w 0xd0c35087f38372 0xf443d6866c8687 0x18323d6c4ab00ae 0xd0c3d6867d0fae) (w 0xd0e02b85090a0a 0x78a3d6c6c30c5d 0x1f421a1c5090686 0x1ac38880cb0652))) (q (q (w 0x175416d871d00ca 0x1f4a3e8c63d0e42 0x1ac3c680cb0652 0x158a3e9c7590ba2) (w 0x122c065809f0176 0x168c2f285e3002a 0x1c403685e10bb2 0x1294255871f0fa6)) (q (w 0x1f441e987250eb2 0xd0e27d83430fef 0xd0c08d84fb0fed 0x11f41a381e48687) (w 0x1edc3fbc5090a02 0x199c34187f98916 0x12a425784a30d02 0x1fee1a186850cf6)))) (q (q (q (w 0x176c2a986bd0c51 0x190c03880610d86 0x13ec257865b0b72 0x1bc23fec3d30a12) (w 0x15c407387230172 0x19d41e887e306e2 0x1ff433584a30ce6 0xd0c3fd83d10fde)) (q (w 0x122c25186728de3 0x1f8e3f786750cd6 0x12bc34d848b0d39 0x1fbc37887e3094a) (w 0xd0e1a187fb07a2 0x1b0c2a186bd0bd1 0x16942f7870500c2 0x142427d84b30bda))) (q (q (w 0x1f5a378c3d30686 0x6dc0f887510232 0x29c24583ed08f6 0x1c0c33986710cd6) (w 0x1b425384ad0962 0x195439285f100ce 0xf44378866d0cea 0x1424282850107a6)) (q (w 0x1bc61a1805700b6 0xd140f881190811 0x140423d8479036e 0x1fee05383458a0a) (w 0x195c033806d0e22 0x1c74333848b07da 0x12cc34186810cf6 0x17cc25384ad0962))))) (q (q (q (q (w 0xd0c37886850cfa 0x1fec25a434380b6 0x199c33e847707da 0x195c033806d0e22) (w 0x1bc625b84010e3a 0x1fee07381f90ae5 0x1a04256873d0be6 0x17ca378c4b70de2)) (q (w 0x1a0425387fd8f6e 0xfb423d87ff8942 0x1bc434184a10d02 0x11fa378c67d0a02) (w 0x46c0f48501068e 0x1a0c25387ff0be6 0x19f428483ed0916 0xd1e38e87250cce))) (q (q (w 0x1cf42f987fb0d05 0x200625684a10fff 0x78434187fb0e79 0x1a041a386f08ff7) (w 0x128c3ff43479002 0xd1e1a3867b0962 0xd1c25984a50ffd 0xd1e1a1805b0d0a)) (q (w 0x1fd2378c6350fa5 0xd1c1a181f70436 0x1b0c31947d387da 0x199432985c50cea) (w 0x196c36186288b8b 0x1fd625785b90c86 0x1cdc3ffc0e70ae1 0x7e43e987f51003)))) (q (q (q (w 0xf4c1a184b703ee 0x1f4e0f0834707a2 0x1fd634d84af0ce5 0x1fd425184a50cd5) (w 0xfb410d87508feb 0xd1c1e887d30fea 0x170c32886c29007 0xf4c40184a50cc6)) (q (w 0x27a401c7d3068e 0x1b403380150196 0x198c2e186510afe 0x5da402c6730d22) (w 0x18408d854d031a 0x201425286550e4a 0x1fd440187e703ea 0x15c28485050fa6))) (q (q (w 0xd1c1e883d30686 0x1a8c0fb862a8fa7 0x197425286c31007 0x201e32385bd0cda) (w 0x171624581f70b89 0x19440fa86c30fcd 0x171440286630b86 0x1d422e2c5c50ce6)) (q (w 0x1424282817902a2 0x12941e9872500ae 0x1fd4392811b068e 0x1f4c2e284b7094a) (w 0xd1c1e983d1100e 0x129433845c58686 0x12ac33947d38942 0x1eb2402c7d30d5a)))))))) (q (q (q (q (q (q (q (w 0x12ac2e086610c9a 0x20140fb81f91002 0xd0c0f085c50fa6 0x17161a383d107a6) (w 0x1eb62f884ad0ce1 0x1eb425984ab0bf9 0x7ec04f85648f5b 0x1b0c00a85e90196)) (q (w 0x17bc2ff806d00ce 0x12942f685f50b4a 0x6340ba46c38966 0x1d1a400c5090a0a) (w 0x3842c883b90462 0x1d4c0a888010e46 0x129c2a686730916 0x195439285f100c2))) (q (q (w 0x1eb4361866d0cea 0xd1c1e983d10b8a 0xd0e27d80570686 0xd1e29185210001) (w 0x12c42e2c2ab0eed 0xb1c05882f305de 0x52361c0030016 0x138a403c0ab014e)) (q (w 0x19d428084fb0fc6 0x202e118860a9013 0x7a40fc81b91009 0x46c3a9880d83ce) (w 0xee4284880b1012 0x15c407085910cea 0x201c2f880950cce 0x1c7432a80e70d86)))) (q (q (q (w 0x1c7c2d8834301b6 0xa40a081349013 0x19bc0d1846f0306 0x202e2d88435086e) (w 0x19bc407c2fd08c1 0x141427d81870346 0x99c11584e49023 0x13ec200880b1022)) (q (w 0x7e405d480b8a02 0x202c3f187f50177 0x15342f888090ba6 0x36c36180eb100e) (w 0x1954336805b09f6 0x16c407385710e3a 0x3842c883b90e3e 0x202633386750686))) (q (q (w 0x202e28485010f5d 0x68c3378437101d 0x203e28284fb030e 0x604133815f02ad) (w 0x202c2e9880f1023 0x16c433680eb0a9a 0x19d411880cd017e 0x138a405c0e10b22)) (q (w 0x202c3a9480f8916 0xd0c02d86671012 0x1b0e36180da9013 0x57c405c1570092) (w 0x195c2da818104ce 0x10dc27248138e3a 0x204c0d1867f102b 0x204e33e850109f6))))) (q (q (q (q (w 0x164c34282310c19 0xac178481781c2 0x16d4073880a9033 0x206e24484e09017) (w 0xb417882f508c1 0x1c7432b850509f6 0xf440d1867f030e 0x32c29480da903b)) (q (w 0x1b0e06686c28a53 0x202c21b881d0309 0x19f40d181990cfe 0x204c1d985290e22) (w 0x1c7432b80e70d86 0x16c40b881107a2 0x16d407386c30d0a 0x1c7440483d10cae))) (q (q (w 0x7e43fb480b8686 0x1a0434181b90916 0x1a12408c4a90946 0x892409c3d10f6a) (w 0x204240bc5090a02 0x62c081481187a2 0x148c29381730312 0x30406180010a42)) (q (w 0x16cc2848505102e 0x19ec20586770c76 0x71430681511022 0x17cc122822b07a2) (w 0x1a1440980db100e 0x15cc07085930cfa 0x1c4400b880b0baa 0x16d407386c30a52)))) (q (q (q (w 0xd0c38e86570e3e 0x16c075854f04ce 0x19fa000c80907a2 0x1e4c0fc836f0df6) (w 0x5e33d86790d06 0x128434081b90441 0x140440880170313 0x5e0a883d10a12)) (q (w 0x122c1b786c90cfd 0x1a0c3c986810cf6 0x17cc25384ad0962 0x42c0b4860d002e) (w 0x13ec133822b0002 0x19f4342867900b6 0x39c40585d50ae6 0x36a000c80907a2))) (q (q (w 0x19ea00bc0ab0f6a 0x5440c5c8110dba 0x61c00b85f30c1a 0x141429487110002) (w 0x15cc33e86850a12 0x39c361880b0baa 0xf441a1871d0cae 0x14140c540019012)) (q (w 0x62e0a883d10a12 0x36c0e2c0cb0e21 0x62c2f98807002e 0x1b0c2b981870c1a) (w 0xf4432b85b501ce 0x203c34040178e3a 0x13ec25384ad0d06 0x79a0c5c3d10a02)))))) (q (q (q (q (q (w 0x25c284852183f2 0x148c0c486828a47 0x544408867b0816 0x18341e885090a02) (w 0x99c115818b0be6 0x175400083b3002e 0x19f407385731016 0x16c40483d10d0a)) (q (w 0x79a000c71f0686 0x1714177401783ea 0x62e163818985e6 0x148e04e80a10e22) (w 0x17540c0814f0449 0x148c06d80bf0f6a 0x1c7432b85090a02 0x1c8c200860d045e))) (q (q (w 0x15cc0fa87aa8b67 0x1c8c284840b0b66 0x55a205c5f30cce 0x13ec38345b382ba) (w 0x1c8c11781870b8b 0x41a1840b0c1a 0x962205c67d0d0a 0x1cf43fc46778456)) (q (w 0x12a425186810d06 0x42f9840b0cf6 0x201a205c6670d0a 0xd1437dc0a30d86) (w 0x1a0433d848b07da 0x129c25684b10d06 0x19f433386570816 0xd0c02d85b50d0a)))) (q (q (q (w 0x2e21a2c71f0e3a 0x1eb433980b98916 0x102e1e881e1094e 0x1f4c3d5c73704b1) (w 0x140427d82230372 0x1ed611785f10a12 0x1fe60c285b30305 0x1d4c2c8840b0f69)) (q (w 0xf4433a80bf018e 0x102e1a280010e46 0xeb41698335079d 0x1c0c16382ef0762) (w 0x36c06e80a1013a 0x1ed60c3825a879f 0x20263f7811b0ba5 0x1bfe28484fb0dfd))) (q (q (w 0x6dc0f2480b83ea 0x20460c3825c901f 0xf3c2b8880b0c15 0x102c06d86fb0be2) (w 0xf442d886750caa 0x1c7c0008723068a 0x612000c3430e3a 0x1fe41a2c0fb01fa)) (q (w 0x18a43e5862c879f 0x12bc31587e70c66 0x7dc2bf440b8002 0x8bc11347e783ea) (w 0x2014358861b0372 0x89e25283410a02 0x1bfc30c80b90b11 0x20161f684328ff3))))) (q (q (q (q (w 0x1fe4352869d0d5e 0x140420587e7044e 0x12ac25784a50a0a 0x7ec3fc42278002) (w 0x18042ff85650bd2 0x12ac25284b3044e 0x1ea433f42278002 0x89c342867d0e7a)) (q (w 0x57c0b0879304ce 0x16c0a781570b66 0x425784a50966 0x3d40d1879a8817) (w 0x484205818100f2 0xda41ce8289079e 0xb041d282f506ce 0x5414f82f305e2))) (q (q (w 0x2fc06680cb018e 0xd0c1a286c501a6 0xe7638f8001094a 0x86a098c0fb0261) (w 0x17042d483ed0916 0x170c2de85a50b72 0xea205c70d002a 0x4c609887dd056e)) (q (w 0x4340d5824504cd 0xc2c098479b8216 0xa7c178879b015a 0x16c06680cb0816) (w 0x12ac25784a50966 0x3841ce871f0002 0x34205405b8686 0x36c36280ad0152)))) (q (q (q (w 0x129425983430263 0x1c7c00084ab095e 0xbcc07587c88f53 0x16c20580ad053e) (w 0xd0c3d480cd0196 0x12ac25784a50966 0x177a02dc71f0002 0x185a3d4c5db0f96)) (q (w 0x1ea40a886130f96 0x186c0a885e28f53 0x171c0fb85ca8f93 0x1ea63d487c88fbb) (w 0x18ac2cc80b90d45 0x129411387a90d42 0x1ea600084ab095e 0x189439e86ff0c19))) (q (q (w 0x425284b30f52 0x17940a882268dff 0x1bfc34286a50c3a 0x3d416082f50616) (w 0x102c14f82f305e2 0x2fc06680cb018e 0x12bc25284b30686 0xe7438f80010956)) (q (w 0x12cc1a1813100b6 0x425584af094a 0x2e4349405b8e3e 0x19e434885950d1e) (w 0xe941b383770c4e 0x102c14f82f30586 0x36c06680cb018e 0xd0c02d80e7014a))))))) (q (q (q (q (q (q (w 0x12ac25784a50966 0x198202dc71f0002 0x17ba05cc68107a6 0x198a098c5f307a6) (w 0x1a12113c68307a6 0x86a1a1c66507a6 0x19ec306839d87da 0xe74304440b8cfa)) (q (w 0x102c1e9865d0cb6 0x122c2598131095e 0x12ac05c84a5044e 0x1bfe02683b08817) (w 0x402d840b0685 0x16e08d81e68003 0x8a21a1c3050515 0x102e28485010372))) (q (q (w 0x1cba3d4c11b02f1 0x12cc3fe472f86de 0xc623fcc4ab0d02 0x1ff62378471056a) (w 0x204e33f86c10979 0x195240bc48b0fed 0x97240ec65707a2 0x46c0f1481f83ee)) (q (w 0x11ea411c5d51043 0x122427648258912 0x4640a78184904f 0x14040f182291053) (w 0x8b412c482b8a12 0x208a416c50909f6 0x208e28481b91056 0x1a0a417c1b903c5)))) (q (q (q (w 0x17c2418c5f3094e 0x17fa419c4a7094a 0xf4441986730966 0x6e423f48359062) (w 0x20e621a8460906f 0xfc625684b107e1 0x19bc41dc19102e9 0x1ce61e18738907b)) (q (w 0x1cac1d8483f874e 0x210e1af829b1083 0x21161d0836301b5 0x211e31e83d30c69) (w 0x1ea240ec71d1039 0x1c42424c5090a0a 0xd94015870307a2 0x213619d849e9097))) (q (q (w 0x5da427c44109dd 0x6e40f248518236 0x215608d87e490a7 0x209a42bc1d109e1) (w 0x1de2413c479086a 0xbcc1af82930e72 0x1ce242cc00f058e 0xbcc1d3826f0526)) (q (w 0x102e0a8840a90b7 0x13b242ec6810c1a 0x60242fc4f303b6 0x602430c16102ce) (w 0x13cc431c15f02c6 0x4ec0c0486590c2 0x4d2434c13510cf 0x6040c2813b0052))))) (q (q (q (q (w 0x32c2db885a90d7 0x36c1af826f019a 0x6122dbc29f06ca 0x175442dc3cf0092) (w 0x21be08c811b10db 0xa2a2dbc5b70001 0x16d433c88439086 0x1964421487184de)) (q (w 0xf1443883d30b5e 0x42db83a70786 0x127a2d7c35f04de 0xb3c27984ed03b6) (w 0xb2432c83a3050a 0x12c25584a50002 0x168c1f686be8b6f 0x16942dc85c1068a))) (q (q (w 0x16dc14f80150b7a 0x12bc259850507a6 0x12c065828d0956 0xd9406d826f0b5e) (w 0xb442e886c8d7f 0x1afc33e85f30e22 0x2fc2d7804b0196 0x12ac259836501b6)) (q (w 0x18343fd88228b5f 0x12cc2f9867b0d02 0x2fc25584af094a 0x208e21a842c8d7f) (w 0xd9c36a833b09da 0x141428080ad1087 0x16dc17880010e62 0xe8c1d286bf07a6)))) (q (q (q (w 0x1e22436c5af0582 0x21b4438c015068a 0x210a436c04b0196 0x21b420585a90fb6) (w 0x1cc405f85050a02 0xf4c2db82f10002 0x12c1d183a50d7e 0x1772439c5af0582)) (q (w 0x55c234811b0302 0x7e40b4844103c6 0xcec2bc84f109da 0x6e41b383770daa) (w 0x1a8c43ac6150fb6 0x129428488730b7a 0xbc416180010e62 0xe9435f83d30b6e))) (q (q (w 0x21ce2d7804b0746 0x1a54309840b10d9 0x102e05f84af10e6 0x88a436c1510861) (w 0x1b5419d84f10456 0x184c3ed81b906ce 0x142428083ed0b72 0x439880bf095e)) (q (w 0x1afc1e985b705e2 0x16bc02583a3074a 0x21d434a42238816 0x142411185bd0d46) (w 0x439884af094a 0xf4c2db82f10586 0x12c1d183a50d7e 0x21b42f042238b5e)))))) (q (q (q (q (q (w 0x11040ab84690302 0x13c4276843502d2 0x1f6c1b386d50676 0x140435085c10c32) (w 0x439884ab0a0a 0xf4c2db82f10586 0x12c1d183a50d7e 0x210a205c5af0582)) (q (w 0x16942fb87db07da 0xbc420582230bf2 0x1cc435f83d30b6e 0x140402583a3074a) (w 0x12bc25980010a0a 0x4c2111c2c10b5e 0x102e25985a50d8a 0x15bc2e881f900b5))) (q (q (w 0xf4c36282270cb6 0x29404a84a50a12 0x54026886b0816 0x88c06d80ad0152) (w 0x79202dc4b3095e 0x16c3fc85b78ff6 0x36c04a84a50a12 0x203202dc2230816)) (q (w 0x15843c485a90236 0x16c00685b9068a 0x2a405280ad0816 0x142411180db012a) (w 0xec202dc4af0682 0x1e32111c0db06c6 0x78a205c71107a6 0xaec0fc802f0232)))) (q (q (q (w 0xf141bb828b0ade 0x14241d383670672 0x6e417983d30cb2 0xaec18f847e8577) (w 0x196c30483ed0372 0x428083d30cba 0x89c2598131095e 0x2b425580b9094a)) (q (w 0x88c06680cb0816 0x89e2d7805b05e6 0x18340dc886f03c5 0x88c113867b0ff6) (w 0x16c17981310172 0x12bc25284b30a12 0x211a02dc5af0956 0x16bc02d827105e6))) (q (q (w 0x1cdc0fc87fe80b7 0xc8c1d340b983c2 0x120427642238786 0xa2c1e282d5074e) (w 0x1ebc2e942238446 0x13c4016822b10b6 0x33419b87030ea6 0x14a41d6832d017e)) (q (w 0x19a41118739074e 0x428485010cda 0xbcc17782ab04de 0x1752113c05b103a) (w 0x8ac42d82bb8f5e 0x543a984f1005a 0xcb405f80cd066e 0x1ce41d38529075a))))) (q (q (q (q (w 0x16d433c867d0446 0x9bc155822707a2 0x142428082f305de 0x88e02d881d0002) (w 0x89e28285011009 0x54433d82230582 0x1d4c33e885b0baa 0x6f21bbc05b01b6)) (q (w 0x102e2788487039a 0x1a0425685af8926 0xfbc14583a506ee 0xb4150829701b6) (w 0x19e416180011096 0xb1c2da8529002a 0x88c138805b103a 0xe942d7828a86ef))) (q (q (w 0x5416180db0db6 0xbc413882c70a52 0x14842b945af895a 0x46c2d780950a46) (w 0x428483cf0baa 0x17cc1bb881d058e 0xfbc2508683095a 0x88c13885b50cf2)) (q (w 0x16c1e884a90cf6 0x102e256840a8b5f 0x124c14583051025 0xe943fd840b0912) (w 0x13ec2d7802901b6 0x14a400a82c30002 0x20741bb82f1058e 0x1a0c25685f300b6)))) (q (q (q (w 0x16d433c83ef0942 0xf44254822304e2 0x16be43685d48817 0x110423486bf8302) (w 0x13b421a816902ae 0x4282850109e2 0x88c16382c30582 0xbc433e86790b6a)) (q (w 0x16c3a9881d06ee 0x1b5619b832c8d8b 0x1afa36dc20104cd 0x10d421d846902ae) (w 0xb0400085050a02 0x16d440e8223058e 0x1afe02d87530cfa 0x52c25a86fb005d))) (q (q (w 0x6ac237841f0282 0x1fda0a5c1170486 0x17cc39e87af8372 0x58c11e87930962) (w 0x1afc279814b0216 0x31c24487530cf2 0x125c24d86d50756 0x541bb82f10d8a)) (q (w 0x9c416385b50a52 0x1a0402d881d0446 0x52e1e880010816 0x142428088650575) (w 0xaee115867d0002 0x1d4c15d80eb0485 0x21842d742bb80b6 0xaec27984350882))))))))) (q (q (q (q (q (q (q (q (w 0xa0424d814b063a 0x19e416085050a02 0x31c05f87530cfa 0xbc436286d50756) (w 0x440e82c306ee 0x9c4294840b07a2 0x20c20a5c05b0446 0x127c2ea84b710ba)) (q (w 0xb0c220811110c2 0x19e402d881d0446 0xe7433d42bb8cfa 0x127c25b84a31062) (w 0xc1415d84f303b6 0xeac05f814b0516 0x1d4c36284890daa 0xddc178840b0d02))) (q (q (w 0xb0c13880010a52 0x19e402d881d0446 0x17520a5c3d10cfa 0x1cbc2b942bb879e) (w 0x1a0c24484fb0a46 0x36c37d85f30ff6 0xe8c40e82710b6a 0xf4402d82230296)) (q (w 0x12a43d7868086ef 0x1bec2f987fb06ee 0x16d40a583a301b6 0xf4440e822304e2) (w 0xdde244805b0ea6 0xaee08c811b0575 0x128433d839d0d01 0x19f424483770946)))) (q (q (q (w 0xe8c06d86fb0be6 0x88c13885b50296 0x16c3a983d1103a 0x6e415d81e886ef) (w 0x128c250867b0d02 0x17cc04a82c70a12 0x52c1d180db0df6 0x207411182710b6a)) (q (w 0xaee02d875307a2 0x4440e68305109d 0x20442581bd05e2 0x19e439c82c70586) (w 0xe8c06d86fb0002 0x9c41e885b50296 0xddc02d881d0446 0x12a41f78486873b))) (q (q (w 0x102c42986808817 0xddc15d87fb073a 0x19e41cf85090ea6 0x36c37d85f3012a) (w 0x9c42da814b0746 0xf4402d881d0446 0xaee18282f08297 0x521bbc4690881)) (q (w 0x20221cec0a1013a 0x79408c81b9079e 0x2543a98509101a 0xe742b886fb0be2) (w 0x9c440e82c70b62 0x148e0a5805b0446 0x46408d83cf0ba5 0x148c0fc87f5101a))))) (q (q (q (q (w 0x17c404a87530a12 0x16c41ce85710df6 0x88c138881d058e 0x13ca291c05b0296) (w 0x894218822b086a 0x16be28485050a02 0xbc408b837710bd 0x21940c0802d0242)) (q (w 0x53c0a885d310b6 0x16bc2d886690cda 0x2fc06583a3002a 0x16c43a9852301b6) (w 0xb0c163814b0cda 0x207411182710582 0x19ca02dc00100b6 0x2ea0a5c05b0fc2))) (q (q (w 0x52e0a5866709f6 0x54428285010f81 0x12c4335875307da 0x19b40a587ad0be2) (w 0x54065871d0e4a 0x18e403385b100da 0x104a0a5c05b103a 0x11043f2841d0232)) (q (w 0xc940b487510516 0x15c1d584f109da 0x1c6c38e805b0e4a 0x88e40e80010196) (w 0x107401a813f0825 0xbf41f045238f46 0xe5c291866f07c3 0x88c1d983c30e72)))) (q (q (q (w 0x54336800109f6 0x1534059806700da 0x122402d881d00c2 0x199c1b8814b0946) (w 0x18e433484a907e6 0x88e3fa866b0b62 0xba414a87390759 0x19a4000866b0446)) (q (w 0x16c403680150196 0x18e402d881d00ce 0x1424282883a8447 0x6ac0ef81168a47) (w 0x11cc275843b04ca 0xabc291866f08da 0x12242a6805705ce 0x19a439c807f0296))) (q (q (w 0x41d683c701ea 0x1d440a880b300c2 0x5406583b10112 0x207403385b100da) (w 0x1c9433686670c72 0x20f2059c71d00b6 0x54405982eb060a 0x14141d687390ea2)) (q (w 0x1c9402b80010a12 0x32c334866d0e3a 0x19c2d8806d002a 0x1842a686670c72) (w 0x10ca059c05b103a 0x1c920a5c5050a02 0x16c336871d0692 0xfb442487ac85cf)))))) (q (q (q (q (q (w 0x19b438e872500ae 0x52c173822300b6 0x19b405982c105ce 0x142428281748167) (w 0x39c391818d00ae 0x1842a6871d0e4a 0x2cc2b8805b103a 0x1c74392866d0692)) (q (w 0x12bc30940b380b6 0x185c3cc83668447 0xeac0c882e90e72 0x18443f883290762) (w 0x4c02d80010c12 0xf4c0c380b30152 0x46c0bb860d0196 0x16c02b85090a0a))) (q (q (w 0x12cc2f380b30446 0x19c37b42238166 0x4c62f685a50262 0x19c30483d30c19) (w 0x1822173c05b002a 0x183417383d300da 0xb9e2d4805b0c0e 0x20ba111c1510446)) (q (w 0x27c2bc861503f2 0x19c03680150196 0x1a841e9811b0cba 0x1a2c2fc86a30d2a) (w 0x88c33e86470b7a 0x1294259805b0a12 0x88e05984ab095e 0x15c2fc88490d29)))) (q (q (q (w 0xd2625784b300b6 0x16c11180571091 0x64423986968a47 0x1ce415c8175030e) (w 0x142428286870aa6 0x154e02d80570002 0x154c29182270f59 0x1841608223095e)) (q (w 0xb24174836705ca 0x2c00983ab059a 0xca405483b100b6 0x88c05983490166) (w 0xcf427942278196 0x54036865c8693 0x148e33e864707a6 0x154e13882730761))) (q (q (w 0x169633d83d30cb5 0x15c00a88550c85 0xb9c2598131095e 0x16922d4c05b0a46) (w 0x148c2d4806d10aa 0x12cc09884af00ae 0x1692173c05b05ce 0x16c02b80671092)) (q (w 0x21242dc4523895e 0x89c098852305ce 0x12cc02d80570446 0x11b2098c0b3095e) (w 0xae41f085df1046 0xecc39c837106ce 0x158c16082e505d2 0xfb404f83b10756))))) (q (q (q (q (w 0x15043ed80cb0652 0x176c3c485dd0bb2 0x168c2e785e10bc6 0x1d64036807100c2) (w 0x4c43e883d30de2 0x2cc25284af0956 0x4282850109f6 0x21543a9409f80b6)) (q (w 0x1c941e8867d00ae 0x27c1ea805b0682 0xec4160814a8167 0x1a041f680cb063e) (w 0x17cc3a98151095a 0x19c03680150166 0x19f431e85b5103a 0x16c1a0872507a2))) (q (q (w 0x11fa098c09f07aa 0x12b434083ed0a02 0xf4433e80b30be6 0x45a098c131013e) (w 0x8040fe87930876 0x6340f8867f0e46 0x5d408c81870322 0x4284850502f2)) (q (w 0x1842a7867900ae 0x201c41a84b70802 0x2cc2f9875302a2 0x18f42da881d00ce) (w 0xd0439283d10cfa 0x6dc04f83d500b6 0x25c0f240018262 0x1edc07385730167)))) (q (q (q (w 0x14140ba818d0e46 0xf5439280570a12 0x12a434080610a9e 0x16c40e84a30ff6) (w 0x19ec25885f30682 0x604f83d10002 0x1c9433e81510ea5 0xf441a0805b07aa)) (q (w 0x1c52000c001013e 0xc1c1f5405b8776 0x1b40388788813f 0x64606587128263) (w 0x88e28484fb0d8d 0x155a113c0710b95 0x1302173c5df031a 0x1acc17343e186de))) (q (q (w 0x148e27d86f885cf 0x25c31884a50c45 0x14240f181e903f2 0x21c066870e83c7) (w 0xbaa2d1c3a7075a 0xeec1de828b0606 0x1c8c313861f0b46 0x169631183d50c42)) (q (w 0xbca2d4c15102e5 0xf5431085a500da 0x1acc23045a58c46 0x10dc236862c8b5f) (w 0x1b2431645b1886a 0x18c43f5848b06de 0x129c085813b0c5e 0x1d5409b81330656))))))) (q (q (q (q (q (q (w 0x1c041d884fb00e2 0x18a415783bf07a2 0xa2c0748569052a 0x1cac1d683bb077a) (w 0x187c2d585a5005a 0x188c1ea86210c4e 0xa2c18182ef0e46 0x1cac1d683bb077a)) (q (w 0xf543108723005a 0x16ac30f85a50c46 0x1acc0bb45a58c4e 0x172c35985a882ef) (w 0x45a2d4c5090a0a 0x219427684f303b6 0x189c21a84370c66 0x6d40c045b58b56))) (q (q (w 0x7e431846bf82ae 0xcfc118881a8d8b 0x444432808d0c66 0x16a409085b50d7e) (w 0xc1c1f4828b0c5a 0x140427d82f10606 0x4642d586270c3e 0x188416182c70c56)) (q (w 0xe8c016800507aa 0x162c07685a5074a 0x188c06d8603018e 0x236391802901d2) (w 0x4d4435810b02ad 0xf9c1788411026e 0x36c04180a70756 0x187c046872b002a)))) (q (q (q (w 0x169416387230b56 0x23631183d50c42 0x4ec23981770c59 0x141409b812f081a) (w 0x15c08c85ab0a12 0x89c030806d00e2 0xf54310808d05ca 0x52a0bbc5a50c46)) (q (w 0x18a430183ed02a2 0x5dc25684b10c5e 0x169411382c10c56 0x188c1ea8621011a) (w 0x1b401480da811b 0xde4161828a8297 0xb1c387417786e6 0x16a61d280da8b4b))) (q (q (w 0x11822dac4b30119 0x1d5c1d84461886e 0xbca35fc72b01b6 0xc0c39446c7853a) (w 0xa2a378c6210c3e 0xeec1f546f7877a 0xef41d346fb86e6 0x1c76118858a8e2b)) (q (w 0xb6c37883bb074d 0x1ca619c828a8e4b 0xbba392c7250001 0x1c54145472f80e2) (w 0x187c17582930df6 0x23439280010c4e 0xd9c1f283a68df7 0x18944208029005a))))) (q (q (q (q (w 0x187c37d862107a6 0xbaa37dc08d0b56 0x1b43aa47158526 0x6e40f147258c42) (w 0x18bc07486030ad2 0x23408c83270ea3 0x437d85b50bd2 0x1d4e06580da8df7)) (q (w 0x13400a87558fb6 0x2342d5861f0302 0x4dc09a813b0df6 0x16d404685ab053a) (w 0x1cac06d4757805a 0x1d6630f85ab005a 0xeaa3d1c869026d 0x1e8c14c828b0776))) (q (q (w 0xd843ed804d058a 0xf4c312872b0eb2 0x189c30f87570c42 0x1bec2da808d0b56) (w 0x9fc1644299805a 0xb402382e90546 0x23430f8299095e 0x12bc04642998df6)) (q (w 0xd9c1f283aa8eaf 0xf4c31283290196 0x4dc3ed80710c42 0x187c02380150eae) (w 0x1bec2da808d0b56 0x1d5404647578532 0x187c2d580150eae 0x13425787a28eab)))) (q (q (q (w 0x16d43ab86fb0eaa 0x1f3237dc5ab011a 0xa6404686f106e6 0x416d86fb0052) (w 0x1bec012829905e2 0x189425587508533 0x17a414c862107a6 0x23608c808d0b6a)) (q (w 0x78c08d882b0b95 0x15a430181f90372 0x406d80e9017e 0x12ac31784b30bd2) (w 0x12bc31484a50c62 0x13cc230863283c7 0x43435984410486 0xc1c01d862d0216))) (q (q (w 0xbc401782f50606 0x234313850509f6 0x51c213403b8c56 0x1d8a0a3c46d08e2) (w 0x10c214cc5090a02 0xa6431984ed086a 0xb8c14583eb0676 0x172c0a8803b052e)) (q (w 0xb0c301862b079e 0x1cac1d180ed0b16 0x3a431080bf0096 0x188c1ea80db01c6) (w 0x1414280800103c6 0x2342d586270c3e 0xde4145403b8582 0xe2c14541e386e6)))))) (q (q (q (q (q (w 0x1bee0f183668b6b 0x7c431781b90bd1 0x24c0ee81d50816 0x8c411081b70116) (w 0x187c284850102a2 0x18ac04685ab0c4e 0x3a4301858b0e02 0xeec1eb83a30782)) (q (w 0xec1cf8725044e 0x2014314409385b6 0xfcc14582b90826 0xeac37283250c5e) (w 0x2342d585050a02 0x18ac17480470582 0x35416d872500da 0x187c31382c307d6))) (q (q (w 0x24e01d82e50126 0x180a0eec0890755 0x18ac113809302a2 0xeaa049c0010076) (w 0x10d426f4227859a 0x12f420b862d08da 0x1c042b4848b03f2 0xaac15780e90766)) (q (w 0x9c39582a30756 0x187c28084fb06be 0xf4c312803b0b56 0x12ac31784b30bd2) (w 0x12bc31484a50c62 0x24c31083d50c46 0xb341cf86fa8547 0x102c06a83aa8817)))) (q (q (q (w 0xc4c35c862c89bf 0xb2c03b806b0516 0xca41f5870f05ea 0x102c26f83570642) (w 0x12bc31886290546 0xf543128623094a 0x11c049862107a6 0x187c28284fb0076)) (q (w 0x354017403b8c4e 0xfac1d682b70b46 0x189c30f81e30516 0x215203bc03b011a) (w 0x180c1e785cb00b2 0x151c31580d5019a 0x17a431486f1061e 0x12bc1ab83eb075a))) (q (q (w 0xec190808d0966 0xec1d3832100ee 0x1bc4192872480ef 0x24e31082eb05e6) (w 0x1dc31183d5074e 0x1bea03bc0010076 0x189c30f86f1066a 0xbac03b800105a6)) (q (w 0x18aa151c03b0c42 0x18a4245847907da 0x1294257862f0c62 0xef437d831f064e) (w 0xa8c1e986250e02 0x1dc313861f0a02 0xeec37882ea8547 0x188c39183d50c42))))) (q (q (q (q (w 0x1de01d80770546 0x1bda14cc1510531 0x8c430142a38776 0x18ac21b862c861f) (w 0xc3c272843508da 0xef42c5828b055e 0x13ec38080e30776 0xf5c313861f0a02)) (q (w 0x168a205c0770766 0xf5431082ef004e 0x102c1f5835b0c46 0x172a1adc0770076) (w 0x234315885b0532 0x110214cc603017e 0x102e27684f102d2 0xc1c19b82990c66))) (q (q (w 0x1bc4392858b05fe 0x188c1ea80c70c42 0xe9c1d6835f010e 0xd6c03b803b0c4e) (w 0xa6416987408533 0x189c30f835b0556 0xa7c35f429980ee 0x188401d861f0b56)) (q (w 0x1c8c03b862507a6 0x46c202403b8532 0x16ac30f87da80ef 0xd6e413842c8533) (w 0x117a1afc415080d 0x86c301445f882e 0x41eb87010916 0x129431884b30bd2)))) (q (q (q (w 0x18bc257862907da 0x2b439583ab0956 0xd8c2d5861f0c56 0x34c01d421b8076) (w 0xc3c2d884e489bf 0x13ec06b82f1055e 0xecc01d862b0a02 0xa2c37883d10e02)) (q (w 0xf5431082c30776 0xf042c586270c3e 0x188c26f83ab0e46 0xf3c2d7430f8436) (w 0xc24183862d086e 0x141427d82f105ea 0x1c943158723011a 0xc3c04180b10056))) (q (q (w 0x18841638807073a 0x187c2d5862307aa 0x102a046c03b0436 0x1bc41838633066e) (w 0x1c9401582f1011a 0xc3c041839f0162 0xb0c163839d100e 0xec2d586270c3e)) (q (w 0x188c1ea86210e46 0xac049408d8436 0xf5404685a3074e 0xec10d87230c46) (w 0x20c39282ee8127 0x24c1dd86f10076 0x188c1ea86210e46 0xbb2187c08d0436)))))))) (q (q (q (q (q (q (w 0xe7639580d90056 0x1bc41ce830f0761 0x16ac30f80930776 0xf5431087230076) (w 0xee046821b0c46 0xbca046c3030e4d 0x24e13783b101b2 0x86e28485050dd5)) (q (w 0xbaa187c07105e5 0x158400a439d860e 0x122425f440b8ada 0x416082801489bf) (w 0x118a2b0c3130515 0xf5432c45a3882e 0xf5438145ab8cd2 0xcec27645af8f1a))) (q (q (w 0x18e41ea86348b63 0x15341ea854a8d7f 0x17441ea85d28dcb 0x19bc1ea865e8de3) (w 0x1c8e24784ec8df7 0x24e13882730125 0x18ca1f7c3f907dd 0x1c1a392c5110a3e)) (q (w 0xefc2784727845a 0x89e11383b08e57 0xb223a8c5110a15 0x1d561d583a70096) (w 0x9623abc5130f4d 0xb5c22147598a32 0x1d8e12785e68887 0x11ca3d1c1ab08dd)))) (q (q (q (w 0xe1c14547a78836 0xe142da438d871a 0x158618685608b6b 0x11cc23681670885) (w 0x105c1b884c08f5f 0x1f0643381848f6f 0x1f36025804305dd 0xd423e8c06105e1)) (q (w 0x2541a847db812e 0x1f961b883da8fc3 0xf7a3f5c4150805 0xecc1ed47f185f2) (w 0x1ffe09d81328ff3 0x142a402c3b907b5 0x19c06d480789aa 0x203617a83dc9013))) (q (q (w 0xbaa409c0e90161 0xc1c40dc2ef004e 0x208e3c28758903b 0xa92413c1ab04cd) (w 0xfaa152c2eb1036 0x3bc2e5482b86f6 0xe9a41dc6ed106b 0xfaa41ec2d7059e)) (q (w 0xf6a420c2d705aa 0x3cc2b148438f3a 0x1f762e387dd03f2 0x1c8a423c24d0b91) (w 0x146c2f285d50e2e 0x21262e785d90a1e 0x12ea13bc52d04ed 0x11b2296c4170a2a))))) (q (q (q (q (w 0xa3c20147eb8fd6 0x213e1e184ec9097 0x13b242ac14f0441 0xecc1ee485d8792) (w 0x21a638b84ec90cf 0x1d62436c41b08d9 0x7d412e486f83f6 0x212428a85e290e7)) (q (w 0xe609f80389093 0x70209fc10107dd 0x3ec09741c181fe 0x4de07d8136825f) (w 0xfca1f7c3ff093d 0x3f40aa43f38202 0x55e07e815682ab 0x4d2196c2730659))) (q (q (w 0x3fc0e1413581f6 0x127e1fd86f48387 0x6fa24ec3ff0939 0x3fc0de41bf81fe) (w 0x11061fe8440837b 0x109a164c2710591 0x94c173442787f6 0x4c6033813085cf)) (q (w 0x213236ac2730da9 0x3f42d946f587fe 0x40608083f08b67 0x12321f8c251108d) (w 0x9a4148448d87ee 0xfd61fa84188523 0xdda05dc5170175 0x146c371437787fa)))) (q (q (q (w 0x95e12382568833 0x21aa05cc0b90ce5 0x19c3614345868a 0x1ae622386b88d87) (w 0xd42423c24d03d1 0x147c1ed484d87a2 0x21d61e983de90d7 0x1eda43bc5130efd)) (q (w 0xdb43ed47b78a2e 0x1cce39887328fb7 0x14ba081c5270205 0x14c413b45278a72) (w 0x3ee07d801484ef 0x52084c1090029 0x3fc00a40fd81fa 0x41e083801481ff))) (q (q (w 0x52297c5b90029 0x16fc00a45318b82 0x160e2c180148a73 0x522dcc5c30029) (w 0x14fc00a45bd8b7a 0x1e0038116802b 0x45a006c00d022d 0x16b408b40118022)) (q (w 0x14fe13a813e822f 0x127a1f9c3f907e5 0x9d4080449f8282 0x45e31f81168203) (w 0x14ba1bbc2d506ed 0x1934298452f8c86 0x14e632585388a63 0x16e22c1c58d0b05)))))) (q (q (q (q (w 0x191c2de458d8ca2 0x562a480148b5b 0x1d8a12bc51304ad 0x145435c454984a2) (w 0x16f636588348b73 0x10d421b88690bc9 0x17642e7841708ba 0x142a2dfc5dd089a)) (q (w 0x109c23945c1889a 0x170e3f481670216 0x16fc2ef46b9828e 0x3400380fe8b7f) (w 0xbd418685be8ec7 0x21a60fd882c8b7f 0xe6243cc22f0e0d 0x21f61f5887b81d2))) (q (q (w 0x177a43fc097069d 0x212616a830d1092 0x16e2440c2c30549 0xc1c18485df01de) (w 0x12842f185db05ea 0x121c04b880e9107 0x1f741c3833b0ac6 0x174c09f888307d6)) (q (w 0x1d5425085e30956 0xa2c1dd832307e2 0x12b42e385cf0bb2 0x203e21c81468fbb) (w 0x143428a85e50bbe 0x12842f185d91092 0x12042df48498fba 0x12842f182cb074e)))) (q (q (q (w 0x21241de887d077a 0x12ac25087dd050a 0x112c28545bf8bb6 0x2126227850a8fbb) (w 0x11b423981670fd1 0x13c40b484409107 0x1772443c85d110b 0x1c3c448899092)) (q (w 0x11ca445c00d0022 0x142a446c41b0f6a 0x1722447c5c909b6 0x22460fd8259045e) (w 0x4c2449c2cb074d 0x147441a48958656 0x16fe25485be912f 0x222a44cc3ed08f1))) (q (q (w 0x226e2ec820f0426 0xbc244ec44d1095 0x227e02380030eee 0x1d062e785d90e81) (w 0x228605580a70f11 0x3ea451c33709e1 0x122c29648a5804a 0x229e18f834a8a5b)) (w 0x1f72454c3ed0859 0x22ae2f085dd09ae 0x8ad8b7e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1835103),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,2398355982998258786326),(28,109962371203209),(29,12885680192),(45,8412728729037776216258),(59,4058752127208773836847),(70,8412728724089973891266),(73,13893132439),(79,1085491220020134095),(89,3210012722792375926809),(92,1117010361103884343),(93,544999333096251417),(125,873790146729820294),(126,873792345753075846),(127,873796743799586950),(128,15302680759),(129,14315123789751604543522),(130,873791246241448070),(131,873793445264703622),(132,873797843311214726),(139,107214464712872),(151,819750800968704134),(152,113809252540462),(153,1035923583082487942),(154,1035927981128999046),(155,1035927981531652230),(159,15436898498),(163,74962293209726508034818248),(165,113810661916807),(170,11678351531),(171,11544125578),(172,38690238463189494776291420),(187,68917073730266362789060802),(196,8486466158039661658246),(197,8486466158035635101830),(200,85221413273658),(222,100067639189650),(223,133053122248883),(224,133052988022930),(225,133053122240658),(226,1008891537944264800),(238,120958292803731),(241,8412728726839155589314),(246,4501528034770401321015),(269,3948031106177258872846),(271,1116994424628682904),(273,508958989057720337),(275,14094540954),(299,562985691509096496),(315,14942313105852063088706),(328,12027736546106405347334),(332,968379483135492160),(337,1026944424931295426),(338,69521130771167260737863874),(349,1085481323140268174),(356,113263389532298),(371,1080959577744744497),(391,113813011087535),(406,1089988771796639890),(417,72846193301957053192437954),(418,8486322025257252348046),(419,14351864145614343323654),(420,1139545411738575036),(429,5131994360217638929417542675611722),(431,1049399193229639718),(443,130306155094188),(448,8264798949191549976654),(454,8412728726838417309849),(462,1085491219147604166),(487,96218408665226),(496,4722911475605000618009),(503,1117027414004367540),(504,11677458487),(505,16242204866),(506,13282155690358707970088),(517,684627416971264024),(524,508960090515767313),(531,1117020816129196200),(544,131957301805228),(545,1135037413527888044),(549,16107552879),(559,38690090848701209583083568),(560,38690238422653799192199216),(582,13724936103172250435636),(590,1135043461982863540),(591,136355079839911),(623,1103452285570842680),(656,4464391319253728567318),(657,4464621029226829250616),(658,15089887040847405711394),(659,3187015),(660,14765154446),(661,14315123807345938333762),(662,4612231017211802476632),(663,1035908187906162790),(664,1089951383434608754),(668,1080944184179867760),(671,1884387),(676,12214329391),(681,1597594),(688,8892357587952331268290),(705,702641815480746012),(710,1116972981198831736),(721,38690090848701209247350832),(722,7637866382803025838144),(724,116012101058702),(725,125908444364895),(726,80273610948714),(727,7896134285344537362527),(728,1139540462862541013),(729,11879669898),(730,9187505493132019597506),(731,74961665389831683490332694),(732,58034859457024725688836176),(734,1013409983393947694),(735,1094498417932353582),(736,4722915980854969483326),(737,623996742093045888655478587592),(738,427877702755115056),(827,851250702679785528),(857,864786795631353905),(858,8412692695292954902722),(859,113813011112078),(860,623996742093014362358575366344),(861,131956831797359),(862,4722659250934043238417),(863,117661570195551),(864,9150621011627119288416),(865,117661636952203),(866,9150449786876590481433),(867,1040449725315760270),(868,4722911482203815600216),(869,100067235602495),(870,4722911454162846089241),(871,8855473062466563088465),(872,4722915984153504366654),(873,544971292731129894),(874,1103514963975757970),(875,68916778559838786648817806),(876,896268008799526994),(877,869298094457880745),(878,33249260347934903160397866),(879,941322697374941272),(880,4722875425365827190831),(881,4722875442960160981009),(882,963883579619401744),(883,12214345791),(884,131956831281259),(885,33249407921889691860066318),(886,11677474879),(887,4722911471757179936848),(888,963883581632667694),(889,118209782169742),(890,1117027414004408500),(891,8412728729037977485506),(892,4722911480553876947000),(893,1080981572138434655),(894,139104596893867),(895,115460197793931),(896,995401079087431744),(897,963850593868234838),(898,819733752497750062),(899,576496490458341424),(900,123158188269626),(901,1135030260057505857),(902,1134987379708313724),(903,864771402066083904),(904,1008886590141939808),(905,80273610948666),(906,968388282987135177),(907,9335079445721964413122),(908,914336286801248320),(909,139102114128026),(910,7084252354570109820987),(911,16913268931),(912,1008884938055467054),(913,1139547611231781084),(914,138551351058529),(915,576496490391142429),(916,8412710712439907877058),(917,139104597319868),(918,1802435),(919,114363102478511),(920,16980418780),(921,5132063721131487774830535204421812),(922,819735405792378934),(923,9150548936445525671993),(924,1139536064882999490),(925,9150593984536427307062),(926,9150593972441799458873),(927,113811198787734),(928,8302030240850556338222),(929,9298028306845622304814),(930,113811266068650),(931,4722929496602459209788),(932,963869287847886934),(933,16980418748),(934,1135006073687965820),(935,824254950485975182),(936,4612235518061576962110),(937,10067533966),(938,990907380568522946),(939,562985691710423069),(940,544971293200973880),(941,96217603424395),(942,864786790262235191),(943,864791193610469439),(944,1085473625686343855),(945,68915929865480813025755282),(946,136352327803005),(947,1117010363989803073),(948,9298172437973059895374),(949,136352327802993),(950,9187528005075795230806),(951,136354475286653),(952,136355549806721),(953,136354475802753),(954,1117015865105063990),(955,1035945575462789254),(956,120960373612683),(957,1040432130981970062),(958,1134992872366907451),(959,4722929496052367867966),(960,1035913683047817277),(961,1089956879381569597),(962,9297942725251046023214),(963,8892344067255361183910),(964,783706608773414958),(965,1035945575864721494),(966,927821796849270862),(967,1008869545362612320),(968,1117019166458519654),(969,74962293209726508034556072),(970,16107036775),(971,869295345141883022),(972,132505715417264),(973,9298244486775031799964),(974,9150548926544216793134),(975,123152752181295),(976,123156980162656),(977,1085497268139204777),(978,1080987070167130256),(979,1121528813870252208),(980,33249260347934903093248014),(981,5030567478077582940749641472786492),(982,7651115062),(983,9298244508218461757648),(984,4722929499351238246456),(985,1040445877024571527),(986,797207507151339580),(987,4464621029226963206169),(988,36876480528639309231087642),(989,4243030392569378160662),(990,427877702486581265),(991,10335445067),(992,96218677321870),(993,4722911482202070384665),(994,8707908161061572706400),(995,9298244482376448442537),(996,1116988373153439787),(997,37783396483988588099002448),(998,114363102093451),(999,6530642832140206948366),(1000,114363102445713),(1001,16711041110),(1002,52231164854320),(1003,33249407921889691792883726),(1004,7084382987553988771984),(1005,3579091736498079719449),(1006,8855220852092679471166),(1007,118761685803158),(1008,680095226685743174),(1009,1135024761694109782),(1010,4722911471757179977753),(1011,1116976274834137143),(1012,138554371571884),(1013,72846488431793401230016582),(1014,14429339750),(1015,7651246166),(1016,4722803383716452884497),(1017,63229032587315),(1018,8053899350),(1019,35063091947850996377903154),(1020,995365892903387224),(1021,1117015859333111863),(1022,72846488503903778604712080),(1023,1035925232752582790),(1024,3505174133821935853582),(1025,1116998267818156087),(1026,4722929486155689426973),(1027,4722929493302514794555),(1028,113809789468811),(1029,4612113896130075877401),(1030,941322697374941276),(1031,626472622171585122908373622984),(1032,797207507151339576),(1033,8301998703555248275590),(1034,38690238463187845106073660),(1035,309521584070567438007627341874),(1036,936862532081139847),(1037,114363102478471),(1038,1085491219147604103),(1039,4722911454162846146608),(1040,3800308533151081578543),(1041,623974373828914017208839372846),(1042,1103448986633388082),(1043,1085473625686343849),(1044,96216797241383),(1045,1121520017039089872),(1046,427877702687981597),(1047,4243030392569445408806),(1048,123153356161078),(1049,16710811702),(1050,123706735591470),(1051,4501523521823851372599),(1052,8744333213820420489264),(1053,123706735583278),(1054,15906521293),(1055,9335079437474352136386),(1056,130307229155533),(1057,614082943436941450746662715438),(1058,121510465003662),(1059,265742617940377622),(1060,4722915980854365380670),(1061,4058752127208774099023),(1062,436897548205604886),(1063,139104597410005),(1064,33249260347934903160397838),(1065,4243030392569445408790),(1066,6309335946452093329458),(1067,1139531664621740211),(1068,9335079440223466274955),(1069,96218408771726),(1070,1139544861982859477),(1071,139104060407989),(1072,130303873360014),(1073,103915594293390),(1074,1139531663749259406),(1075,995365892903387216),(1076,4464539943540399251481),(1077,436900847076180033),(1078,1121528814205984976),(1079,544971293200973849),(1080,7157994304219489812526),(1081,4722659250933976137753),(1082,576514084523606095),(1083,4612203992863983804478),(1084,576529476142719024),(1085,9150598489787470610632),(1086,74961702841849758124474568),(1087,3468384250458863493145),(1088,69521130771167260939190466),(1089,1135039612819472588),(1090,9335151511563413455052),(1091,76473561182720885954093260),(1092,52592996069210075632746542),(1093,8412526041213537943598),(1094,616566985868083739456952582204),(1095,52592996015174027936514094),(1096,430841823909770993519074590745),(1097,120960373629133),(1098,1094490721820467246),(1099,1013405582327947310),(1100,4501528034771005661266),(1101,9187347845151943131182),(1102,3948071662766516789327),(1103,69521130771167260804972683),(1104,824254399454986286),(1105,1139531666299707580),(1106,873790146729861258),(1107,950311204327972934),(1108,36876480744838482845556810),(1109,73148867307537155869884462),(1110,594279228313817181036692881454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2396493,get4 s2396493 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2396493 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1774457c4d70a15 0x22ce02b82f29163 0xe943e6881b0f11 0x22b641d88ac916b) (w 0x17842ee84d71091 0x1d0404f85d10b7e 0x142a424c83b115a 0x19dc39548ad89b2)) (q (w 0x7ec44885e5116f 0xcec2b180ef0b96 0xa2c41d8849070e 0xe1e2f185cf0bb2) (w 0x158c2e588690b91 0x38c07480ef0b0a 0x21a60fd82229093 0xe1e2f18849070d))) (q (q (w 0x1e22424c48b0bc9 0x21ba448c0cd0196 0x129c2de48b9846a 0x221427645bd870e) (w 0x13b245dc497110b 0x114c45848bd892e 0x22c625185db0ba2 0x1aec3bf88bb0bc9)) (q (w 0x16f425188b1013e 0xe143a085bf0bc2 0x173c2ec828b070e 0x1aee25286f08b7b) (w 0x158c2e581f50445 0x129c2e380e901de 0x27c18485df0a82 0xe142de83eb0d76)))) (q (q (q (w 0x173c1458741070e 0x76c1f743878bb2 0x222a2dec4ed09e6 0xbe41ec46bb8bb2) (w 0x16c619c85b087b3 0x12bc0a347418b7a 0x11c415a846e9117 0x22fe0d784729163)) (q (w 0x230627683370b79 0x56201ec03d068d 0xbdc1ef41598916 0x177426d85c89187) (w 0x134c2ee48899112 0x231e0fc87b6918b 0x23261d680870659 0x220a465c2b91105))) (q (q (w 0xeb2466c27f083a 0xcb400580870592 0x7cc26048cf8eaa 0x234e173825c91a3) (w 0x223246ac3b907b9 0x814133480d901a 0x235e21c84ec911b 0xeb418f82c106b5)) (q (w 0x1084145435b8756 0xdfc1ba828a91b3 0xe441c4828a86eb 0xce416986b491b7) (w 0x232646483a68d6b 0x2322064c0c90755 0x129446748dd894a 0x238624c86ba91bf))))) (q (q (q (q (w 0x238e1408285070d 0x85c2b180970b8d 0x8bc40642098412 0x20360b484f0842f) (w 0x13ba472c2d30515 0x10e439148e78876 0x1c8e19187390516 0x1612474c3bf07d5)) (q (w 0x106c2ed48eb81c2 0x23b62ee844d0896 0x23be17582ad0549 0x1232478c2c31191) (w 0x23ce23c847f038e 0x149247ac4970515 0xdb443f4525832a 0x22ee45d828a90ff))) (q (q (w 0xa2a47bc28511e1 0xf7245ec739117a 0x135c2e048f985fa 0x23f62ed85dd11f7) (w 0xa4247fc5e10946 0x661a7834b0032 0x22d2148c04505dd 0x122c3a348b5810e)) (q (w 0x24062e085da8e8f 0x240e11e82390d75 0x23f62f084af11f9 0x210a482c90309e1) (w 0x23f62ea88ff11fa 0x11b2394c2cd0e51 0xc041a148ff859e 0xc1421088828687)))) (q (q (q (w 0xc1438a49078516 0x170e16785c28e2b 0x220a484c1cd0379 0x170c0a348ff91fe) (w 0x170e20f87a2828f 0x23f425584a11085 0x23b428548438baa 0x1dfe225877e91db)) (q (w 0xeaa25dc48b0975 0x128c3ce48fd864a 0x32619580c88f3b 0x6629585270031) (w 0x16f223ec48908f9 0x4c2293c2850872 0x1b7c178452b8196 0x175429588910542))) (q (q (w 0x210c1d9831f0756 0x62448c8890ba2 0x161415383b7076a 0x4c419280dd0516) (w 0x14ac43f83ab0ac6 0x17342eb85d90b9e 0x4ba00cc5d10766 0x642e342a78276)) (q (w 0xbc417582c30962 0x174420088430baa 0x224425785d31112 0x224425785d30db2) (w 0x12bc3ce85d50dbe 0xa1422040198baa 0x1c6c45a83a68b9b 0x10642a045d78586)))))) (q (q (q (q (q (w 0x113444785dc8db3 0x6600c85db0bba 0xbbc1aa852b0751 0x78c1de82c305d6) (w 0x174400c88e3011a 0x1b7e2e785d91112 0xe1a3bfc77f0bc9 0x1764471808d1196)) (q (w 0xef4478479d8b9e 0x1b7c3bf879d1087 0x22242e8801911c6 0x233448046df88ee) (w 0xe1c3bf879d8bba 0x23436f83eb077a 0x22242e8801911c6 0x179426885cf0bb2))) (q (q (w 0x16fc3ce87dc8dbf 0x238c04686df0bc2 0x22242e885cf0bb2 0x1b7e2f288c50032) (w 0x16d41bd83bd1191 0x10e4476846c8eff 0x1764471808d0b6a 0x174400c86df0b9e)) (q (w 0x104c2ed479d9112 0x6c4285813b089a 0x1e64178807501de 0xe1c21d82b9055a) (w 0x22ac3ce85d70b7a 0xfac2f083f309ae 0x23436f83bf0bba 0x642e785d911c6)))) (q (q (q (w 0xeaa03ac8890ba2 0xab4178852b112a 0xefc1f580750b7e 0x64471808d0dbe) (w 0x173c2ec88890ba2 0x108c26689048033 0x240c24c84f080eb 0x11cc21d81ab0d76)) (q (w 0x13ba03ac07508da 0x1334145890305ae 0x17642e782b90846 0x10e447a413b8672) (w 0x108c48184f309e2 0x14ae2ec85cf0842 0x226c35d8499099d 0x11b4239843b0356))) (q (q (w 0x13bc0d388e08baf 0x99a36fc90308e2 0x1b7c21d84671136 0x175e2eb84231206) (w 0x1b7e27987a31205 0xb4c277833d0515 0x1194211852b1206 0x14ae2ec85cf056a)) (q (w 0x240c35d849909dd 0x1e7623787a3034e 0x133a3eec4c509d9 0x13c2444c4e71136) (w 0x84c481488f892a 0x224629584f1099e 0x150244ac1b9108d 0x172c1b488bf07b2))))) (q (q (q (q (w 0x4ec28d85df0a3e 0x147c2e580750766 0x146c2ef85170bc6 0x1d521ecc5110bca) (w 0x10e4455c28b0666 0x1ad4295879d116b 0x177c2f283d90566 0x146c28885cb0bc6)) (q (w 0x17642e7851f0a2e 0x20d21ecc5d10032 0x38c12148bf8a26 0x14742ef847502c6) (w 0x126426680ef0b96 0x232416784f309da 0x16d41bd83850b7e 0xefc2ec85cf0716))) (q (q (w 0x175400c88bf0bca 0x22d43a048c587b2 0xefc2ec85cf0b7e 0x178c28c8834916b) (w 0x641ec85d5118a 0xe1416588c8918b 0x177a465c5b506f6 0x232c2f188b50a2a)) (q (w 0xefc46282b30b7e 0xf642ea88bf0bca 0xf6600c85d90b9e 0x16d41bd84a31101) (w 0x173c28885d50716 0x22a42ed48b58bb2 0xb0425084a30bc2 0x11b41758435118b)))) (q (q (q (w 0x177439c813b055a 0x146c2e585df00ea 0x13dc2ec85cf0a3e 0x23c203ac5e509f2) (w 0xdec1c283bf0b7e 0x1d42ea838b0b6a 0x17642e788b50bca 0x16d203ac3d90032)) (q (w 0x23141d3413b85fe 0xa2c21a85dd0666 0x177c2f28301117a 0x4ec2ea851b0a22) (w 0x173c03a82b30d6a 0x6427c84f70bb2 0x20d42ea407587b2 0x178c28b85190277))) (q (q (w 0x1d600c807507b3 0x178c2ef85d70bc9 0x145c28d85110b96 0x22fc2f245bf8a3e) (w 0x16fc2ea83eb077e 0x4ea2ebc0750032 0x642f285110a26 0x1b7c21c88de8277)) (q (w 0x173c448848f092e 0x10ec44446df8a56 0x177c29586df0f3a 0x175428f851b0b96) (w 0x4ec2eb80750032 0x6444b85de8a57 0x8241a946df8a56 0xa3c18f81d30d76))))))) (q (q (q (q (q (q (w 0x11942ed8755099e 0x128c39585d30876 0xc4c24b84a5117a 0xefc36f8561061a) (w 0x17642e7813b0a56 0xf642eb85d100ea 0x125c448413b8032 0xc0418287390516)) (q (w 0x16fc2e585df0bca 0x173c28f851b0a22 0x241c2ef42098bb2 0xeec1de85e50a1e) (w 0x17642e783eb077e 0x17921ecc2090baa 0xeec2ef850f1176 0xbfc0468303060e))) (q (q (w 0x173c10485d507b2 0xefc04f42098bb2 0x17542f285df07b3 0x178c28b850d0a2a) (w 0x6403a813b0412 0x13b4266846c8033 0x59c27740758872 0x82627e83de8277)) (q (w 0x1d1a295c4fd0f61 0x53c21745bf89fa 0x14616880508baf 0xf6a168c8f90a81) (w 0x3ac16846df89fa 0x17542ef801909fa 0xb441dc88ea85a3 0xeb2168c5d50bca)))) (q (q (q (w 0x113c2f7479d8ff2 0xee443548898bf2 0x225e0fd85fe9123 0x118245ac3df0be5) (w 0xf441ef4461888a 0x65c12d48bf86da 0x20562698814918b 0x1cd23dac7b50301)) (q (w 0x232e2fa8011001a 0xa9a466c2f90a85 0x1492153c02502f6 0x68c0bf41938326) (w 0x232e00388ca8a4b 0x60246fc40d02fd 0x63443c48e1834a 0x32c04e80da91c7))) (q (q (w 0x17ec22285f891d7 0x1f0409a818491db 0x23d60e684f091e3 0xeaa47cc02d0309) (w 0x10a427049018196 0x138619c86f68853 0x1bde1d68087074d 0x60a482c15702fd)) (q (w 0xccc1d5490b834a 0x1c4178490d8672 0x89c16483b0921f 0x4fc24384b49223) (w 0x21d617c8874827f 0xe5e1cb82810735 0x232a1cdc1a50f31 0x12bc39d48cb8bea))))) (q (q (q (q (w 0x20cc2ff49138946 0x4d2419c37106da 0xd9405849158822 0x50409a49178056) (w 0x150c17c85f29233 0x24760b184709237 0x171c382805f1199 0x120419b83ee919b)) (q (w 0x142427d8258923f 0x248e0a8842e9243 0x10ca492c7390755 0x66c3c9492782a2) (w 0x1b0423149298216 0x24b60a888009257 0x1d4a497c2cb0631 0x7d412c49318152))) (q (q (w 0x8b428484fb1267 0x24de0fa81e4926b 0x3fa49cc0ad0e21 0xcd4472493b8102) (w 0x239615583b1075a 0x23c409a810b02ad 0x23c4024893d879e 0x10261f68408927f)) (q (w 0x21e249bc509126d 0x4a41e74879832e 0x13ec3f382589283 0x4640f449438a12) (w 0x3f407d8184928b 0x9bc138830e928f 0x252e0d180f49293 0x13409a829d061d)))) (q (q (q (w 0x1c40c18181027a 0x2536239867e853b 0x101a4a7c1510cf9 0x6343934407851a) (w 0x254e160843292a3 0x18320e2c0cd0389 0x2a4205494f929e 0x1ef400a49558ae2)) (q (w 0x54436e49578262 0xbcc47282ee92b3 0x205611a881491cb 0x21ca383c18f0e0d) (w 0xb4c18e418f831e 0x10161f68404863b 0x11fa4adc1510441 0x2f23dfc4330f7e))) (q (q (w 0x24b434f495d828a 0x24b630b85570bbe 0x257e065808301b5 0x258606383c70759) (w 0x258e05580a70e05 0x2596001800b0161 0xcb240bc1b9102d 0x46c33d4967866a)) (q (w 0x25ae11a875892d3 0xbc24b6c2970575 0x25be1828883055e 0xa041e188a31249) (w 0x25c49b48a38aa6 0x25c61828776926f 0x1eca290c0970a41 0x63412d47b380da)))))) (q (q (q (q (q (w 0x25ce280889884b7 0x1dda1f0c4fb07c1 0xab43bb4975855e 0x7d4284875692ef) (w 0x142427d86cc92f3 0x25ee1f6847a8d9b 0x201a4bec42108d9 0xa3c16f497f8a1e)) (q (w 0x260e17b854a9303 0x17a2231c2fb08c5 0x17ca365c6cb0eba 0x146c461475d92d2) (w 0x25a628e86aa9187 0x14c222ec50f08b9 0x2616347800d000e 0x184400680070e25))) (q (q (w 0x1cd41268712930f 0x3f407d817e9313 0x262e08b800d000e 0x6040bf80431149) (w 0x262e008898a914b 0x13cc277833d07dd 0x263e27e84bc931b 0x1c00680110e1d)) (q (w 0x1ac38749918c4e 0x11cc16a87e89327 0x934301499588de 0x1ac08449978bd2) (w 0x1944c9499980ca 0x54c03580fc9327 0x266e0cd817f0306 0x4ca4cec99301b5)))) (q (q (q (w 0x188a4cfc02500e2 0x93c30149a186d6 0xa3c31149a38b96 0x4f40bf49a58c52) (w 0x216c4ce49a78286 0xbe4377499d9326 0x12cc31180e90c4a 0x1c402f86210a8e)) (q (w 0x13f44ce800b079e 0x82c31880a30a12 0x39c301824f0b96 0x1c4164420b83d6) (w 0x265a377c3b1044e 0xfba105c0e70416 0x203427643498692 0xa3c17c82de901b))) (q (q (w 0x184c2a2860d0c12 0x1c428485070c16 0x36c02b84b10966 0x91c07280e90dda) (w 0x10ec494499d8416 0x26ae03580da9353 0x91c124899d0bcd 0x82a05bc0b70416)) (q (w 0xd2424e499d8dce 0xbe417e865e8693 0x26740948184893b 0x26be0668190935b) (w 0x2dc1058247135a 0x1c4c06580b6935b 0x91c4d6806b00ca 0x26b610586ed0416))))) (q (q (q (q (w 0x261e4c386110021 0x1ac0c149b1848e 0x26c40ae86ed0252 0x82c4ce81ff040e) (w 0x91c0c841ff935a 0x26b410580b70092 0x260c1ef40b783fe 0x7fe28484fd0832)) (q (w 0x151430b85090831 0x82e37689a2840f 0xb7a4c1c56108e5 0x13f43f8499d85f6) (w 0x106430b49a38a12 0x1fc63f88608935b 0x1832373c6e7132d 0x243a4cbc545135a))) (q (q (w 0x11cc0c185ef093e 0x171c17a88cd05f2 0x17dc3db85fb07be 0x150c2f98371095e) (w 0x17fc13280eb01de 0x13f4126824f0aca 0x1b9c05b81f30a12 0x4d2132c4a50966)) (q (w 0x6040bf806b027a 0x13f403887f08f6f 0x1fc61b883f10a12 0x4f409a800302ad) (w 0x12bc3db87f10306 0x12cc2f383f1043e 0x9942b384a50c36 0x68c4d647f1816e)))) (q (q (q (w 0xfc437385090fe2 0x186c1b884b30bce 0x2dc1328567094a 0x12cc07786e6816f) (w 0x2de13280b70c1a 0x15121f8c04902ad 0x1b9c13280b701d6 0x1cc06d40b78966)) (q (w 0x9442f940739276 0xee43f242658baa 0x157424585588fcb 0x14ae1b8852a8fe3) (w 0x1b7a4d6c05905bd 0xb5c22046df8a12 0x60a4d8c4f109de 0xecc36f49b3827a))) (q (q (w 0x26d6254813e8dbf 0x1f924dbc0971099 0x60a3f2c50909fa 0xa40c149b9825a) (w 0x1ce427949bb8046 0x60c0228156937b 0x4f408589a7137f 0x106c23749c18286)) (q (w 0x271619b87549387 0x271e1eb800110d5 0x13b24e4c56107d5 0xc5414549cb88ca) (w 0x1a1428b86b0939b 0x1c2c312476f8ede 0xdbc2b3470b8e4a 0xdbc2e947258c36)))))))) (q (q (q (q (q (q (q (w 0x158c25384b30bc6 0x12cc2b849cf8b8e 0x3bc33349d18aca 0x12cc311867306e2) (w 0x275607785f293a7 0x274c2f488339066 0xdbc2b249d193a2 0x3bc31849d38bfe)) (q (w 0x27441b6836f0d06 0x15ca4ebc24d048e 0x15a42bf836b01de 0x93412389d113ae) (w 0x17a4419856493a3 0x93412389d1094e 0xdac1b785729067 0x15fc1b6868293a3))) (q (q (w 0xdc42b849d193a2 0x260431049d78cce 0xa04142831a93b3 0x276e18786208637) (w 0x277606580cd01f5 0x275e4e889d70ce5 0x277e33e836d0af1 0x27860cc823d04cd)) (q (w 0x18c24f1c04502fd 0x189425384b31342 0x20cc12380e70dce 0x60a419c83301d2) (w 0x9fc4b749a193c6 0x278e211899492df 0x1ca635a872905d5 0x434f851b07b5)))) (q (q (q (w 0x25c3dd49e58cfa 0x18543ddc11b04a2 0x128434a85f90d42 0x68c2ee84a3094e) (w 0x15e41d989e508e6 0x1ad439482b906d2 0xe5c33686470d16 0x21ac315439787ca)) (q (w 0x41b483b3072e 0x262a1cbc3e50cfa 0x14fe1fc853f0246 0x142a204c28f0811) (w 0x126c145472988a2 0x1bae22886ea90d7 0xf542f8837909c1 0x279600085f50bda))) (q (q (w 0x279e04e80a10e69 0x4021f9c27507e5 0x59c1bb410187f2 0xfe6077800086ef) (w 0x110a028c04100a1 0x2bc4b1444387fa 0x2456016891492c7 0x279a489c4b11225)) (q (w 0x124c42749e78146 0x11862878460909f 0x25f23b1c0110ec5 0x14343a349e9860a) (w 0x26a608989a88e8f 0x118a168c00105a1 0x136c49144638892 0x27ae39687549247))))) (q (q (q (q (w 0x222a3edc3d10fb5 0x9cc391488b894a 0xa76001829c8e47 0x63a43cc51d10f1) (w 0xa24451418f8492 0x278e08589e29147 0x2202286c50d0a15 0x144c271488184fe)) (q (w 0x27b6125817489c7 0x201a439c24910e5 0xf541a54807848e 0x27c628b83de93df) (w 0x1dfa467c72d119d 0x92c370477f870a 0x85e12382168dc3 0x1d8a1adc4d706b5))) (q (q (w 0xf4443f4763822e 0x248e228892290ff 0x238a1e9c3d31185 0x44c49448c38a26) (w 0x63e28e818e91c7 0x2352286c4d10a19 0x144c40348d58a22 0x1b8628e86e0900f)) (q (w 0x26b210bc51f042d 0x24a61e8828f05f2 0x26b6309844d0c29 0x18744f9c23509c5) (w 0x13f407788b493eb 0x22d612688330a12 0x9ec16987330489 0x22c4238810d050a)))) (q (q (q (w 0xb4e3c988e30ffa 0x1b0a399c21f04cd 0x22d437347fd90b2 0x17ec17e89d490b3) (w 0x22d60d081a30a86 0x93c2e386e70306 0x246a4fbc859049a 0x93437380eb01de)) (q (w 0x103c48c491b90b2 0xbf42f949f9805a 0x17ec07580ef0a86 0xbc44fc86e708e6) (w 0x246c2f7885905ea 0x1b9c45a89f7049a 0x2164126824f0b8e 0x171c46689d48b8f))) (q (q (w 0x93412786e710b2 0x81426085e28b8f 0x20cc12784fd03e6 0x13f440248598b8e) (w 0xb0421648b58a12 0xfb439682a51237 0x12b425985db0bc2 0x240c25885dd084a)) (q (w 0x99c45a85e509d6 0x161417c85d110b2 0x141c28185410baa 0x105407085c71066) (w 0x3bc238843508e6 0x216617a824f01d6 0x1e5c08f80651209 0x7f411c82669207)))))) (q (q (q (q (q (w 0x240c4eac98b120b 0x15724fbc43b1207 0x163a4fdc66505f2 0x27ec45a853d05f2) (w 0x5840ab49fb9066 0x6044ffc04d13fb 0x20c2500c0710e5e 0x13f425686810976)) (q (w 0x1a142e3824d1066 0x27ec17a8473082a 0xfec42c89f71402 0x3bc070847308e2) (w 0x93617a85c701d6 0x27f225dc8331169 0x262a42cc17f1342 0x1fa24fdc20103fa))) (q (q (w 0x4c38749fd84fe 0x1c041d64a03801e 0x55c164818101aa 0xf5c12384dd0416) (w 0x1240f780da8e03 0x82c2e380650302 0x10ec50084390e02 0x82c17a847110b2)) (q (w 0x39401c4701849a 0xfc03d82bd0073 0x151c02f818102ae 0x1884380862505f2) (w 0x11cc50088590876 0x82c17a824708e2 0x9fc01c42bd849a 0x55c01f87e900f6)))) (q (q (q (w 0x216402f818102c2 0x4ac25384268073 0x171c105811f007f 0x18bc11887468e03) (w 0x38c1d984ad0b16 0xae421089c90c62 0xbe431287010502 0x4a450180390a8e)) (q (w 0x11c450088590c42 0x189c17a85c708e6 0x91c15e86330416 0x1c44ec4039849a) (w 0x141c04380db00ae 0x18a4053820b0a12 0x171c25986230962 0x1bbc06d4087848e))) (q (q (w 0x82c01c80870196 0x21e2e380a70016 0x142414787e101b5 0x188c09586291066) (w 0x4a438780490de6 0x264c2e381810306 0x936123820b010e 0xaf63978971061d)) (q (w 0x1bcc15e824d0c41 0x4a43878049009a 0x264c0c181810256 0x171c123820b010e) (w 0x9362848350810f 0x36c2e381ef0305 0x218c44687928b17 0x1e5c0c0811302c2))))) (q (q (q (q (w 0x1752377c1830256 0x3ac07785411346 0x21c419824f0b16 0x195c25d858e8a83) (w 0x8e407780e10cca 0x1bbc4fd898b04ce 0x15042e886590f2e 0x12ee04385c7049e)) (q (w 0x164433388d50ce9 0x60437783f08a83 0xfc625d80870b8e 0x12ee10081fd0d75) (w 0x82641985090411 0x93c2c5c5d50072 0xfc604383f101de 0x93c04380ef0b15))) (q (q (w 0x127c232890e8b17 0x4542538793132a 0x4ac3778797048a 0x11ba2e8c18301c2) (w 0x1742380c3fb07fa 0x27ec4c582670472 0x162c3cb86ef0e02 0xfc604385c707e2)) (q (w 0x1c8433d828f13dd 0x424045831f0412 0x1ac419824f0e3e 0x15042e384b100ca) (w 0x8e40e681d90966 0x3bc07080d501ae 0x171c28481fd04ce 0x174604383f10072)))) (q (q (q (w 0x5fc23788b1007d 0x262c2e3815f02d2 0x238a01fc7010ba2 0xa3c34e46ef8962) (w 0x260433d471f8cca 0x216409582090e42 0x81437789f70a82 0x99c07780e1016e)) (q (w 0x141c2e8898b007e 0xe42e3824f0a12 0xfc4043870100ae 0x12b425382d28073) (w 0x38412289f70962 0x42c100826701de 0x1c402f8039021a 0x21c38083f10b8e))) (q (q (w 0x47c3c940398b16 0x26fc0bf403f8256 0x2de4fe8426810f 0x188a169c4a70b8d) (w 0xa3c4ce43f19302 0x162e02681888a83 0x174607586d90ba9 0x12742ab46d99076)) (q (w 0x142427e83df03fe 0x1bbe50189dc83ff 0x4a40248a0301fd 0x2144c981830302) (w 0x82c09486ee81ff 0x7c2377c2470b8e 0x18a420b86ef11a2 0x18c441984fd0962))))))) (q (q (q (q (q (q (w 0xb4c01c862d01fe 0x3fe12385c70416 0x1c3c377c0491149 0x3fc05580a71406) (w 0x3fe123820b0b8e 0x934146828f13b5 0x604095804d0c52 0x188c4c9870f0306)) (q (w 0x25405580af014e 0x91c10585c71066 0x1e5e07f80db0e8f 0xfc23f0c4b10b8d) (w 0x142428386290966 0x1cfc31082fb0b8e 0x151c3f082470416 0x1d1c3cb805700be))) (q (q (w 0x91c316820b01fe 0x268c33f40ff8072 0x1c842a086668417 0x93c28485070a9e) (w 0x20cc0ff83f180ae 0xf4c33d41ff8072 0x7fe41981ff0cb6 0x7fc2ab820b0cbd)) (q (w 0x12cc02f807101de 0xe42e388330306 0x268a0ffc7e101fe 0x101c487420b9066) (w 0x153c17d86570a83 0xb4c28386c10cf6 0x171c0ff812b0232 0xbd407f80eb01de)))) (q (q (q (w 0x152c20b85408e43 0x1b3c17b82fd0ab6 0xb4c01c85070e42 0x171c0ff812b0232) (w 0xb4e17a80ff01d6 0x29c2a0c0cb0e7d 0x1cbc0c0804d0a72 0x19fc2ab849d00e2)) (q (w 0x4a401c82f505a6 0x3ac07785c703fe 0xf7c33f42d381fe 0x20cc01c80ff01de) (w 0x1b3e169850909fa 0xbcc35b86f30eed 0x1d4a390c04d0092 0x60439080fb014e))) (q (q (w 0x4ac09480711292 0x199a390c5c703fe 0x3bc2e382090966 0x36a3a3c2d301fe) (w 0xa3c1268095038a 0x82433d865707e2 0x4ac41987470682 0xb4c2e381ff0252)) (q (w 0x3bc07587210d9e 0x142436c41ff81fe 0xe42ef80ff1066 0x13ba01cc24f03fe) (w 0x91c41a40ff84be 0x1b44b641ff849e 0x97e0dd81f08413 0x228410481330212))))) (q (q (q (q (w 0xb4e25985cf0d86 0x7fc2ea88330dbd 0xb4c14546cf849e 0x12cc24d8439119e) (w 0x176427884f3095a 0x6ac35d84bb0b9e 0x98c2e387e1034e 0x91c2e580e70072)) (q (w 0x1792169c6cf049e 0x142427e82d3100a 0x16140ff85d51066 0x93c12385cb01c2) (w 0x20cc28485d083ff 0x7fc2ef82470b96 0x91c2e580ef049e 0x4a44a341ff849e))) (q (q (w 0x1cfc1d1852910b6 0x7fc4a4805f049f 0x2ac4a342d38b8e 0x171c1698585814e) (w 0xb4e0ff894900be 0x1f34026874f0e7d 0x17c39782d30ba3 0x171c12385470c42)) (q (w 0x1c42e842d383fe 0x161412745d18e5e 0x252403885c70ba2 0x6842a581ff0e5e) (w 0xe417e82f705a6 0x188a127c2f503fe 0x1cfc3798095049a 0x188448787cd051a)))) (q (q (q (w 0x1894076854705f6 0xbd42e382471066 0xb4e0ff8065049e 0x17662a782fb0cad) (w 0x174416981a101de 0xbd40ff80390b8e 0x4a442d42d3849e 0x161439f81c50ba3)) (q (w 0x19ec1f885d91292 0x7fc01c81a101de 0x171c25984b1049e 0x7040f841c585a6) (w 0x264c4a0870e87e3 0xbec2a086208d9f 0x1b3c05380ed0a8e 0x91c16981c50c4a))) (q (q (w 0x71612781ff0b8e 0x2062127c40705e1 0x13f449542d380de 0x71401c81870a0e) (w 0xf7c2e384a70962 0x714419850909fa 0x18a42d1863085f7 0x150612184f0880f)) (q (w 0x91c28384fd080d 0x12c40e28039030e 0x251a0e2c5c7094e 0x3bc17d44078022) (w 0x442c641c5838a 0xbee3488007001a 0x21322d1c2c711c9 0x122c33a46cf851a)))))) (q (q (q (q (q (w 0x20cc12646d98ce2 0x171c3798623051e 0x93612387e10c52 0x93436fc09501b5) (w 0x7fc15e8621049b 0x1bcc3f081c50c5a 0x1c62390c2470b8e 0x1c8406d8585049a)) (q (w 0x91c50181ff0b8e 0x7fc0658946849b 0x33412682471406 0x229c045424d849a) (w 0x188c0ea828f0196 0x6ec259862103e2 0x264c038817b014e 0x171c4198509049a))) (q (q (w 0x66c4c887e10c52 0x7fc0e2862d033e 0x2502045c2470072 0x22c0ff806b0006) (w 0x250429c408b8b8e 0x68c03880cd0196 0x171c01c81ff038a 0x62c2c2417b8116)) (q (w 0x5ec37980db0156 0x1f842e380711292 0x3bc33f417b83fe 0x197c0d085570416) (w 0x7fc04581a302f6 0x11c201cc1c50072 0xdac45a408b90b2 0x6ee39c84f082f7)))) (q (q (q (w 0xbc2029c2d900a5 0x7c20e2c183093e 0x6ac36d41d58266 0x10ec1a488e683ff) (w 0x91e20b84628417 0x1a44347848b0d25 0x1c342458984849b 0x1c00680110b1a)) (q (w 0x4407d42d9849a 0x1aac24586a688c7 0x84c0ce8266893f 0x1b6e4e985f08b8f) (w 0x1bce477826f05d5 0xfaa38cc9d707b5 0x17341f747218732 0x26c22e6c9b1131a))) (q (q (w 0x59c4c647478932 0x2dc4ca45cd8b9a 0x27b40a88566816f 0x14ec0778569031a) (w 0x15c03880610ac6 0x1862bc80010a0a 0x14ec2b482351189 0x25bc07680ef0af6)) (q (w 0x157c28484fb00c2 0x15d41dd828b0782 0xefc2c083bd0ada 0x27cc2af40618002) (w 0x15f42b480e30916 0x428084ab01de 0xf9c000456d8afe 0x15c4252856c8e9f))))) (q (q (q (q (w 0x1d4e11a89428adb 0xf541df856d0b01 0xecc00080610ade 0xd04056895480c3) (w 0x29c055840a8adb 0x71603881c48f2f 0x4400680070b59 0x1c07e47e18d16)) (q (w 0x1c3c647e98022 0x20ce32c8011001a 0x11bc23984390631 0x89601c8224906b) (w 0x1de22883ed00ed 0x1c0c08d84090f19 0x129429782eb0a62 0x128c22887350942))) (q (q (w 0x241bb8647094e 0x9c4009800f04de 0x1a52204c4ef0b9e 0x17223c6c45508a2) (w 0x218e00c883b8072 0x2562446c3ed1139 0x1f84465852f08a2 0x77c0068007130e)) (q (w 0x23e0e1808f0a92 0x186430984d71151 0x15c22886eb113b 0xec406d83970582) (w 0x77c03f807d1222 0x1f6065800b0a92 0x1baa0efc4511139 0xb040ef85498072)))) (q (q (q (w 0x36c1d8839700ae 0x1f4040808900e6 0x1400580110196 0x419c8863011e) (w 0xf1c19c828b055a 0x129c46d85b509e2 0x133c25184a1094a 0xff421a843908ce)) (q (w 0x209c3b0840909de 0x99c0d381af030e 0x1f61f6892280e7 0x232c29781b912f5) (w 0x135c38984a70946 0x3400389850fc2 0xffc24784990022 0x69c41380730912))) (q (q (w 0x256c35d407384ce 0x3ec07e87e10a4a 0x136401c81170456 0x8e411e89870372) (w 0xe5e1318700811f 0x1cc11e8239000e 0x23c1cb800c8813 0x129c46584a1130a)) (q (w 0x1024039823d0472 0x23c1cb8010811f 0x23e0398239047a 0x53409b80711279) (w 0x2c0028835006e 0x4dc18589ea826f 0xfa446d828b0666 0x10e427584cf0f32))))))))) (q (q (q (q (q (q (q (q (w 0x128c237847309d2 0x1cc211810f094e 0x4de009808f0356 0x136c0a884510861) (w 0x17e43dd8578872f 0xe5c35086950cda 0x10240ef86148813 0xb040ab88a510c6)) (q (w 0xccc1d387790756 0x129c252839504fa 0x13a427584a3099e 0x11cc182846f086a) (w 0x42508137047a 0x6ac039842301ce 0x1e6441a4137811e 0x13643dc41df899e))) (q (q (w 0x77c27487a2872b 0x108c0d58073026e 0xccc4f54137811e 0x4de075813683bf) (w 0x11cc27483e9099d 0x6ac211813708de 0x261a039c073011e 0x14941f6889b1246)) (q (w 0x261407d852f01fa 0x4400387e1022e 0xff421a843b001a 0x12840398213041e) (w 0x3fc237408f8946 0x1cc26584c7011e 0x94408d882e80e7 0x136426b8614811f)))) (q (q (q (w 0x3fe28b850a81fb 0x3400880070e21 0x84e01c882e826f 0xc01281570301) (w 0x4da292c1350813 0x1c29741378cf2 0x1aee343800d0022 0x1a6a375c0111309)) (q (w 0x142a3dcc5ff0236 0xe44bf47bb8002 0x1c2c24c8772904f 0x147428c86a8905f) (w 0x226e0748000906b 0x2276147845305bd 0x228633684450cdd 0x135433886d903d9))) (q (q (w 0x53c4a946d98cea 0x209e2228826914f 0xbba45ac06f079d 0x12843d548c5858e) (w 0x234601c82588f57 0x2652471c22f0a26 0x11c2473c9c302c2 0xe428548ef8686)) (q (w 0x24f601682f29257 0x6e4110842b0db1 0x19ac25487ef0fea 0x17c401c866d089a) (w 0x188c11784d509ba 0x15c444d88068857 0x17c430588e303ea 0x7dc47146d98c46))))) (q (q (q (q (w 0x182c21586d88fdf 0x1b66226866c8857 0x1e9a4a1c2ff1101 0x68c4504955860e) (w 0x210e14288429143 0x256600087510ccd 0x215601c88550301 0x19544b8c44f0cd9)) (q (w 0x111c254866a92f7 0x19cc4eb89f092ff 0x12fa4c0c6670002 0x2284215498593ae) (w 0x3bc28787ba9143 0x68c33784d50072 0x2286450860b0856 0x1e2e03884a90f15))) (q (q (w 0x1e2c0c184a90a49 0x1db24c6c10d0222 0x19b4237821d089a 0x1d240af81610ec2) (w 0x9143b0476d8cde 0x60c3b6810b027a 0x19bc070878b0302 0x13744c680e712fe)) (q (w 0x1f8c05d42458856 0x1c432a84530fea 0x16442b8823110aa 0x3bc07080e70cce) (w 0x19c40dc84d509ba 0x10ac2f8860b048a 0x3bc4ac40bb9142 0x2ec30584d50072)))) (q (q (q (w 0x24cc2b840bb8856 0x10ae26d866c848b 0x1ce23b6c34308e5 0x10ac495478b9162) (w 0x215601289188fc7 0x48c36cc6d90cd5 0xcc6198848c9143 0x1492246c4d91255)) (q (w 0x22860c188a10946 0x91248cc4211305 0x17c4305803901ba 0x38c33342458c46) (w 0x188c12289598a3e 0x256401c8810848b 0x26124bfc57103ea 0x1224247867301c6))) (q (q (w 0x260e05d867509e2 0x60c4c6c1190425 0x7d44b8865500e2 0x7d44c186710ae2) (w 0x914115897f0ae2 0x17c4311895901ba 0x38c3dd49718c16 0x19c44b884d90072)) (q (w 0x3742b881f51306 0x91411589590be2 0x1c9a122c60b0c46 0x3a4333851f030e) (w 0x9142c886230c16 0xe5601c83948f77 0x25662b881f504a9 0x17c401c81870f76)))))) (q (q (q (q (q (w 0x182c1228591045a 0xe43d547bb8c46 0x182c1228591045a 0x43409a47ab8c46) (w 0x5a442c84090486 0x1c443288a092e3 0x19d4468873712f6 0x9142c8822d0176)) (q (w 0x228630587bb0c46 0x7d42b8889b0919 0x1eac33888a111a2 0x9142c8822d0be2) (w 0x11ba3d5c6230c16 0x13b2261c4e90986 0x130e25184c312e2 0x13c424b84c51391))) (q (q (w 0x199c339866f0986 0x19a428f85190a3a 0x188c05d86750c72 0x9163d587bb048a) (w 0x91405d83c70ce9 0x131611688d08987 0x188c30584c30b22 0x170433644c38e6e)) (q (w 0x1f4c3fa84d90b83 0x130c25b860b0072 0x2ec33a83bf0002 0x61c4ac44c3848a) (w 0x164448c80e9045a 0x19bc1e687170792 0x146428e86670ce6 0x18e433484c30a3e)))) (q (q (q (w 0x19d42f8860b0072 0x91612286230176 0xbba1e6c9d70831 0x261218ec6b7063a) (w 0x13c424480e70172 0x8e433985150987 0x433382fd10ce 0x15340cc819d0e92)) (q (w 0x68c33785150342 0x19d42f880ef0ce6 0x13c2334c2450176 0x136c495473783ae) (w 0x8e439b82668f57 0x11cc17a89808e6f 0x19d427688590282 0x2e44eb84df0176))) (q (q (w 0x19cc333851701ce 0x91439b823d0e92 0x2e62f880bb0cea 0x3ac07383cd0a99) (w 0x2e433786670002 0x145c26182450cd2 0x2ec33a85f10cce 0x9140778673048a)) (q (w 0x145c07387188173 0x19cc12280010cce 0x2e41df80b90766 0x1fd205cc0bb0cea) (w 0x1cc33784b7088e 0x1cc337851b0fc6 0x91405c80010cce 0x3bc30580bb0cea))))) (q (q (q (q (w 0x114433640b9848a 0x2e401c850b0ba6 0x182c311851309aa 0xa2a05dc0010cea) (w 0x916238879905ae 0x63416bc0ed0a99 0x7d40748570879b 0x2ec1e682570987)) (q (w 0x2e42e985f10c46 0x88205dc60b0cea 0x95e0dc82218072 0x1ca226fc4d50449) (w 0x1c6633686698072 0x135400086670a22 0x19d405c85d30c16 0x1cde17a84608e53))) (q (q (w 0x2ee05d80ef0e51 0x11fa394c4970685 0x182a198c47b0662 0x405c85d30e32) (w 0x10ac333851f0e33 0x1c623ddc6230c16 0x1f4e33386730a2e 0x1c623f1c4351245)) (q (w 0x1f4c039866f0a36 0x10ac33387bb0176 0xce412240bb8c16 0x10ae1838472848b) (w 0x1c6611680e30b21 0x174c1e6803904a9 0x182c31184c30e32 0x2e605d80b90be2)))) (q (q (q (w 0x2e21e6c22b0729 0x1b6205cc0bb01de 0x10f446c40bb8962 0x273221ec47108e6) (w 0x10f621e84c38622 0x2e236cc7070cdd 0x74c27740bb8176 0x22b43d6470783ae)) (q (w 0x78430580390176 0x199c28f80010177 0x13ca38cc6230172 0x170433547bb8ff2) (w 0x19d428984d50072 0x2e425886230c16 0x7ec44d85708b83 0x8bc289803904b2))) (q (q (w 0x19cc311860b0cea 0x8bc26f45c18b82 0x2e425385c089bf 0x146405d80b88b83) (w 0x2e425386230ce6 0x16f404f89c48177 0xefc3a084ed0a4e 0x2e425687190c72)) (q (w 0x17c172831a8fa7 0xe9c067824310ca 0xfac0ed83370756 0x1d0427984ed0b7a) (w 0x2e425687d3077e 0x1d523e9c5c10e32 0x1d04293891f013e 0x76c05c8639095a))))))) (q (q (q (q (q (q (w 0x1b641df84f309da 0x174c1df84f30456 0x1c64311860b0fa6 0x76e05d84fb0b82) (w 0x27c36cc91b0de5 0x266406d47d3860e 0x90c09481ef13ba 0xfac23480e310b2)) (q (w 0xc9419b83330e56 0xfb43e98755119e 0x18e421c843b0cda 0x76c21a85010a0a) (w 0x12b43388719077e 0x170405d84b10cd6 0x65c16b45c18172 0x19ac2e0866f08be))) (q (q (w 0x1c6431180b90962 0x19cc05d850509f6 0x19aa05dc1db086a 0x12b4258867100fa) (w 0x10d405c860b0cda 0x129c05d85d303b6 0x1e5434a40bb8172 0x113c33041db8dd2)) (q (w 0x63440f42d78d42 0x174e47d86a28b83 0x26e231cc06f0305 0x58c4e1471980de) (w 0x1bc0c2479582d2 0x113c222865e8fa7 0x152c17b855690cf 0xdac354449d893a)))) (q (q (q (w 0x155e1ee83db05fa 0x19fa450c4d30cf9 0x6b423948ad8a1e 0x15920d6c30b0846) (w 0x15a22b2c7e7112e 0x1fa2362c7e70d8a 0x21423f4c117001a 0x135c330485188aa)) (q (w 0x1a3c37546618cba 0x188402c85468dd7 0x1ab42e9869a912f 0x189412585d48ba7) (w 0x1e24125870e91a3 0x166c11a86aa8f13 0x199c28f862291b3 0x248e458892e9237))) (q (q (w 0x185a0b6c22b02d9 0x1a8a4acc6ab09aa 0x8b429e47c98f92 0x25ee08d86d292e3) (w 0x147c0fb836b0981 0x1c008853892ff 0x5a44ca4981801a 0xc7c1d7498388de)) (q (w 0x26160ae87e8875f 0x264e4c384db0fc1 0x3f430c84db0d41 0x26fe11e820a933b) (w 0x1a8a4e2c7cf04cd 0x2736352869f00e6 0x274e30989290a89 0x276630484db0cb9))))) (q (q (q (q (w 0x276e30d84db0d45 0x27be11e823905f5 0x27de3f08669130d 0x18724fdc4d50c29) (w 0x1aaa4fec4db09a6 0x17e2500c51b0a22 0x1a7a501c5e709b6 0x6ca502c61702a2)) (q (w 0x1aba0d9c10d0222 0x1862503c4d909aa 0x281e503861d09a2 0x99a504c30108e1) (w 0x1a344c04a0b834e 0x15bc1b886629303 0x159c1b8861a941b 0x28461dc859e941f))) (q (q (w 0x284e2c0836d0ce9 0x27ea508ca110d61 0x136c30b49fb93fa 0x4444df4a158d3e) (w 0x27f44fd86a4937f 0x184c26d869493f7 0x18740a886a493fb 0x12cc2538672942f)) (q (w 0x282e11e8a0a9433 0x3408b800708c5 0x118e11c8856822f 0x13c209dc13b1361) (w 0xcdc4f547f98ff2 0x13c427983ef087e 0x215e503850a887f 0x26c62b384db0af1)))) (q (q (q (w 0x186a268c4d10e99 0x159c30e85890fca 0x24ac4c347e58072 0x1f943c688569437) (w 0x12b425884a701c2 0x14f417e859a8fcb 0x277e4ef866c90af 0x274e30589d30c11)) (q (w 0x28762b3836d0c15 0x215e1ef880510ad 0x215c2ae86e30d55 0x1f9607387e48dc7) (w 0x187430c852b0c35 0x14a295c0390ace 0x2942b6405382d6 0x15b6051879682d7))) (q (q (w 0x2272114c0390451 0x1cc4df479787aa 0x220613d888090af 0x117a44ec4571251) (w 0x9ec4a1445f8a2a 0x1af612586bc84f7 0x1e4a494c4db12b5 0xf2444347938e02)) (q (w 0x82e088820a8793 0x19a23fec0670ff9 0xa0448c466989b6 0x170612585c0910f) (w 0x12fa428c25110a1 0x115c0ba44bf8a2e 0x207e124881e9233 0x155a21ec1130879)))))) (q (q (q (q (q (w 0x11443eb43d187a2 0x1f5e01c88528aaf 0x24a2223c44708bd 0x124c1e4445f8072) (w 0x214e13c88868793 0x207a2e0c5190b81 0x1c04122481f8a32 0x6a60d4843c848b)) (q (w 0x14e438681590a61 0x1fa20acc58d0b5a 0x6cc2e6443d82c2 0x17361f787f88367) (w 0x7523f4c0a704bd 0x233c1968209014e 0xf6c1d983ab08c6 0x4543dd84390516))) (q (q (w 0x6ac45185530b9a 0x3ac0b781b30962 0x99c1eb80e713ae 0xfbc27841b38fca) (w 0x7561ed88a30766 0x127438d84411181 0xf6c1d983ab07be 0xf0c27588ee87df)) (q (w 0xfb42a989d306b6 0x43c30a86190c26 0x1e3449584b10f1a 0xfbc4ce82630962) (w 0x39c4eb81b3047a 0x27dc3f280eb07ae 0x6cc11e8239133a 0xe410341b38fca)))) (q (q (q (w 0xd6e1058986840f 0x7521f7c4b10f19 0x1f940d981fd04c2 0x6ce1eb80e713ae) (w 0x112c0eac2070a15 0x275c075816f133a 0x1cb2103c3d701ce 0x4943d189dd09d6)) (q (w 0x32c0e081f10282 0x34c08681ab04ce 0x118e3f282070366 0x4cc1d98731000d) (w 0x4ce0e081f107b6 0x1ce4278852710d5 0x82446741c1822a 0x149c08481c10936))) (q (q (w 0xf6c1d9872d09e2 0x32c25881330472 0xf5c07389d7019a 0x282c0b781b301a6) (w 0x4ce23187e5040e 0x7f4130892b06b5 0x26741f781330402 0x12b425387e5040e)) (q (w 0x10dc33e41338966 0x1154246860c8367 0x3bc34084b10cf6 0x1a12103c4ad0266) (w 0x10dc223435b9142 0x111e392860a87df 0x118e11b823b05f5 0x1736336836f0af1))))) (q (q (q (q (w 0x176a3ddc3bf0e61 0x177c2f185dd07de 0x4340c3819d0e86 0x1d0e08f80868bbb) (w 0x12c42ee810b05a2 0x273c29645dd840e 0x177c2f185e50bb6 0x3bc2ee45db8bc2)) (q (w 0x19cc1e8855a8bbb 0xfbc33d43d18d06 0x177e342867f0cfa 0x177c0ed8a0703a9) (w 0x7560d089d7030e 0x3c413381a10dc5 0x105c17e845c8bbf 0x19b4335854d086e))) (q (q (w 0x177c1b586750cde 0x183413381a103b6 0x281c0ea892b05a2 0x81c168826703b6) (w 0x106407889d083ab 0x1aa42ad83d11422 0x6840ea86830ce6 0x75610382d104ce)) (q (w 0x76c503852b0a15 0x263a101c20303e6 0x19fc245850d0d82 0x76c10186850d02) (w 0x123430d420383e6 0x76c0ea82030d5a 0xe44cb41d58962 0x182c1b5860c8407)))) (q (q (q (w 0x80e01c820305a3 0x187430b83ef0c25 0x1c9429643d18c2a 0x187430c86170c26) (w 0xfbe28580390c16 0x75222ec92b0c35 0x5ec2c441d581de 0xe4305861d0c1a)) (q (w 0x5ee0ed8a070a16 0x5ec11b823b1435 0x13920bdc1db140e 0x118c35886831422) (w 0x1ac435486a3086e 0x12c41158a0702f6 0xfba0bdc1d50bba 0x76c22e81db140e))) (q (q (w 0x5ec07984b1140e 0xe4295860c82f7 0x1a9447d869c83ab 0x281c28582d70f62) (w 0x275c4cf81d50ba6 0x1a84226869883ab 0x1a94226869c87df 0x5fc0ea818088bb)) (q (w 0x1e4c380898b02c2 0x1d840d181f303fa 0x5ec07381ff10c6 0x1e4a0eac4b1040e) (w 0x1e4c0b480b7816e 0x754130879b04c6 0x1d0c4c5426182f6 0x98411b823b08c7)))))))) (q (q (q (q (q (q (q (w 0x218c25882630e02 0x3bc0bd81d5040e 0x11342cc417b895a 0x105c35d41d58b2e) (w 0x81e4c082d9097a 0x19f20bdc4b302f5 0x113c32d42378cd2 0x8de11b860c8477)) (q (w 0x142c01c82030c35 0x26740ed80ef01d6 0xdac09b4203895a 0x185a130c74905f6) (w 0xb4430d42d989b2 0x276c26d85cc85a3 0x12cc101452b888e 0x153626d867c8407))) (q (q (w 0x4cc11b45cd8c1a 0x240a11bc0ef10c6 0x8dc0d189a90e02 0xe9a0bdc17b0406) (w 0x12c40bd4203877e 0x8de08f89a082f7 0x14e420581fb0dc1 0x3341d645d38e1e)) (q (w 0x25244a345dd858e 0x182e02f80f48bbf 0x155234cc4db0c55 0x1a6430146c189b6) (w 0xf7c22d825c8d33 0x1c4c26d85ac88b7 0x116e22d850a8dc7 0x1cfa068c1cf01a1)))) (q (q (q (w 0xc0402a41cf814e 0x18a4226862a8e4b 0xa4602682908e87 0x1ec6297844d0b59) (w 0x8da3f2c80f0515 0xc043f24237833e 0x47c0bf47f9850a 0x13ac3c5411f833e)) (q (w 0xa2414081468f17 0x7460e888f4901f 0xac615682b10179 0x1a52435c9a50c41) (w 0x4144c9423b8476 0xd0c1754887820e 0x64601c81909143 0x8ec22684530cb9))) (q (q (w 0x12c02181888477 0x180c03e862e9183 0x90a477c62b0c52 0x3b400048f583a6) (w 0x24a616185b49207 0x21ba4a1c4fb12a1 0x18242c7856f045a 0xec05d83d50cc6)) (q (w 0x142407780e901c6 0x1712437c4a70002 0x1b342bc45c58efa 0x1b342b349518d46) (w 0x16024c7c61b12b7 0x167a4cbc6b10d9a 0x157a4cfc4fb0e4e 0x267c366853b1286))))) (q (q (q (q (w 0x1b342b1455f931e 0x157e173855f0bc6 0x90c0e681d303e1 0x203c2d8872b02d2) (w 0xfac01683990676 0x207418383a305e2 0x240c253855f0412 0x36c01d80e301d2)) (q (w 0x12c4055806d01de 0x1b44a0886f0002 0x22d22afc00310de 0x6344cf45638252) (w 0x21be2ad861b0bc6 0x1f522afc4b30abd 0x27d42c4490385ce 0x230c30d49418a02))) (q (q (w 0x2022461c55b0d62 0x1c42ef4943819a 0x25043be84e28bbf 0x263e38b83ea9283) (w 0x96411189710a89 0xf860fd83e092e3 0xec41d683bb0659 0x5a421f499f8002)) (q (w 0xc842de84410222 0x10fe00083bf0eaa 0x2502162c2c5074d 0xda429649418a02) (w 0x9bc13882ea8a5b 0x13ec12686c8934b 0x5a437a872a8d93 0x1bd61df87410222)))) (q (q (q (w 0x210c1df87410882 0x14a44a349cf8002 0x157c36185b900e2 0x1cb407680ef01d2) (w 0x12b44e783eb05ea 0x23f22dcc001077e 0x1b0c29748fd8196 0x23f4074855f0b72)) (q (w 0x12b44e783eb011a 0x41df87310e5a 0x23447e858d0a72 0x12b42af89cf07d6) (w 0x177425987310e5a 0x16e62538001077e 0x273e14282cf1191 0x1bdc4cf80cd0b5d))) (q (q (w 0x1b36366856e93a7 0x1d0437a89cf0881 0x273e2568001077e 0xc6c0cb88390b79) (w 0x3bc076803b0dca 0x13ec4e783eb05ea 0xefc2dc86fb0a0a 0x12cc25384ad0002)) (q (w 0x14bc29685308b73 0x14b638685390b1a 0x176c41cc15113d9 0x1acc43783d112a2) (w 0x3b402b803b125a 0x73c07780e901c6 0x141429680cb0a52 0x16e42af81e10002)))))) (q (q (q (q (q (w 0x14ba296c5dd095a 0x14e42c685ad0f96 0xb9429445db8e1a 0xfac17a85db0dee) (w 0x157c00085dd0a5a 0x13ec0ac452d8b72 0x20e441141598a02 0x141428481fb07a2)) (q (w 0x178c10d861a87a3 0x184173895107a2 0x3a407680570076 0x32c0e780db01de) (w 0x14b41e085b9014e 0xb1c4cf40a78002 0x157c0538159019a 0x14b41d984ad0b72))) (q (q (w 0xb2c39040a78966 0x198a0acc00104fe 0x195210dc3d50d9a 0x86c3358673048e) (w 0x3b401d86e5032e 0x427d80ef01d2 0x129c25980a70df6 0x86e3c08758814f)) (q (w 0x91e28484fb12e1 0xf461b983790fc9 0x51e0a383fb11fd 0x14b644183fb0d71) (w 0xf46183837b07a1 0x1e643ff87d903e1 0x243419680890732 0x243c06a80d70756)))) (q (q (q (w 0x25dc37a80ef05e2 0x27c076872d071a 0x157c1df8731094e 0x4256827b060e) (w 0xae447f4089814e 0x25020a3c6f3028e 0x163438685310916 0x1f2440085e28b73)) (q (w 0x15c05d83e10ab6 0x10544ba896f121e 0x9ec2af87af0a5a 0x27c074806101da) (w 0x129c0a380ef0076 0x29c00083070112 0x9ec183888307f6 0x12cc04480a70002))) (q (q (w 0xfec1fe846c8113 0x1d5419988ce87c3 0x1cb425384ad0a4e 0x22400080a7077e) (w 0x176c40788ce8bb7 0x157c25689d3094e 0x5622edc089014e 0x274c07485db050a)) (q (w 0x425384ad0abe 0x56600083e50112 0x198c2b788b90b1d 0xec05d83d50cca) (w 0x142407480e301de 0x4c2d743e58002 0x129c1f245db801e 0x5641f583bf07cb))))) (q (q (q (q (w 0x1bc20acc0890002 0x7bc115818504b6 0x13406680db1146 0x23f44e985af008e) (w 0xc5c372850909f6 0x15841dd80ef0076 0x157c2ed85ab02b2 0x22400080a7095a)) (q (w 0x25ca044c08907ca 0x12cc04440a7863e 0xb1c3e683a88113 0xb1c3e683ac82b3) (w 0x96e138892883df 0x1d02162c2c513d5 0xf961bd81e305aa 0x2222afc3210119))) (q (q (w 0x224c3aa40898962 0x16f4420843e8b5f 0xd5c41e443f8002 0x129400081e30e82) (w 0x10fe2b0843e8bb7 0x1a320bbc27102ed 0x226232ac6870d92 0x1a5c34f86a7093e)) (q (w 0x1944145449f8a02 0x19ae1bd83790d22 0x19ce2d089350c39 0x43c08982070d21) (w 0x8ac1104207822a 0x86e10d869a8d67 0x165e2cb896b0d39 0x1ae62a188790bcd)))) (q (q (q (w 0x1d62364c5fb0c02 0xec071850911b2 0x148e291800101de 0x148c2cf882d0c35) (w 0x142436486c50436 0xec07680e30112 0x165a10dc00101de 0x222c10d45238a46)) (q (w 0x27ac143883d0bb6 0x12bc255837d06d2 0x86e1ab872d0002 0xa1e04489e50bdd) (w 0x1424349896b0b29 0x194c4b5858286af 0x1384004800f0026 0xf041df850906ae))) (q (q (w 0xfe401d43578002 0x1840fc83570b07 0xdcc1de866b06fa 0x86e10d82870002) (w 0x22400080e90ac9 0x14f2143c3f90076 0x154a1abc59b0446 0x81c14587df01a6)) (q (w 0xefc1de83bb0a5a 0xa1c25584af07d6 0x86c103c00109f6 0xa1e47480008437) (w 0xdf6142832313d5 0x16ac35f82a310f9 0x1822296c0010436 0xf543324553926a))))))) (q (q (q (q (q (w 0x14b414281de8b2f 0x16ac35f82a307d6 0x157210dc0010436 0x7dc00080ed0446) (w 0x1d5a296c0890c02 0x428480e90aca 0x1ac42cf85ab8112 0xd7449f873e8d7f)) (q (w 0x224038890f053e 0x1544434803a86bb 0x3a407680ef0aea 0x27cc29e45518002) (w 0x15d628087f10aba 0x1b2614f80ad06cd 0xeb41aa80d505d9 0x40bb84e1074e))) (q (q (w 0x5de103821b134a 0x15440d884730d19 0x12bc089810f06ba 0x407780ed07f6) (w 0x86c10381770d22 0x173c1ce85d282ef 0x4c13889490ca2 0x4004826f001e)) (q (w 0x25e42ca42078436 0x81c15185f50d26 0x38c0748061050e 0x41fc83eb0076) (w 0x256c46142078112 0x216c1c382e70b8a 0x12a43bb802d028e 0x13ec1d580d505e2)))) (q (q (q (w 0x3bc01d80ed01c6 0xe64199821b050a 0x81c0bb800101d2 0x42440b898685cf) (w 0x41c38181050e1a 0x1ecc47e85310e6a 0x224077803b0aca 0x3a41cc833302b2)) (q (w 0xa8c173820702ee 0x566000821b134a 0x14240ac81470a45 0x81c0bb80e306d2) (w 0x3a4077803b0aca 0x51e000821b0112 0x15fc2cf89350c35 0x3bc01d81470bfe))) (q (q (w 0x22400080e301d2 0x424150813e828f 0x35412182f1039a 0x221449284f10876) (w 0x16c4199833b11fa 0x3a40778399050a 0xefc39685dd01c6 0x86c0448001028e)) (q (w 0x21ea0a3c20702ee 0x410381470512 0x21242f0414782ee 0x3a42b287d482b3) (w 0x138a0bbc0890002 0x6342f2878502b2 0xec4026834502ee 0xd8c06980d70b72))))) (q (q (q (w 0x15d428080a9015a 0x407180ed0112 0x19403585b882ef 0x81e00083b301c6) (w 0x3a42b287bd02b1 0x81c25e80890002 0x5dc1b38329108a 0xecc07684fb0aea)) (q (w 0x38c04480e90aca 0x12ac15786bf0002 0x40718379082a 0x1bfc2dc4159895e) (w 0xd8c06980d7068a 0x38c04480a9015a 0x3ea0bbc4ab0002 0xd9c066885b0536))) (q (q (w 0x9e4498884501b6 0x244207dc00106f2 0x35403282070652 0x12ac1d9817701f6) (w 0xa0c0ac87af1206 0x3a42b280ed050e 0x12bc04483f90076 0x51c000837907d6)) (w 0x1f7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1835103),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,2398355982998258786326),(12,95663820357678),(28,516155),(29,12885680192),(30,14352192925980401221638),(31,614091105974070521880817033383),(40,111611974123661),(41,130302598029450),(45,8412728729037776216258),(48,121506236194840),(57,139104932995265),(58,76473745654662473696542925),(59,4243233079294842822703),(62,4243237584543737667631),(67,96768768704678),(68,1499231),(69,1085481871218172070),(70,8412728724089973891266),(71,4243215040154167599151),(73,13893132439),(79,1085491220020134095),(83,7785048479891305848927),(89,3210012722792375926809),(91,76171477306276163790143656),(92,14362787926),(93,14362869846),(100,133605428011155),(104,66497856869826268782346380),(125,1117010919048200287),(126,1007731),(127,4501550550019692281918),(128,1859767),(129,14315123789751604543522),(130,873791246241448070),(131,873793445264703622),(132,873797843311214726),(139,1026919682631073959),(143,1085468127255675049),(151,819750800968704134),(152,113809252540462),(153,7121267441558950232111),(154,1035927981128999046),(155,1008905284121591904),(157,1139544862250991793),(159,614092012447011268418015248562),(163,136353402126431),(165,113810661916807),(170,11678351531),(171,11544125578),(181,118207634554904),(182,8707655931444491026493),(189,1116998822741934174),(196,8486466158039661658246),(197,8486466158035635101830),(199,508942495712141337),(200,85221413273663),(201,123616354697173141394046993),(212,9187564032778806075537),(214,1121528812259319953),(217,1008875043591921760),(221,9335151504963860447420),(222,100067639189650),(223,133053122248883),(224,626472622208528135257591349429),(225,133053122240658),(226,9150634513636217192623),(231,932345739924947091),(232,139102986346675),(234,126454307086364),(237,16108011631),(238,120958292803731),(239,990911229328998604),(241,8412728726839155589314),(246,4501528034770401321015),(247,120960239394955),(255,1085473625686335657),(257,139103322128586),(260,132505044328583),(261,9335169527061702738093),(265,517946396499173414),(267,5050916748228279694519476251271227),(271,1116994424628682904),(272,549472143847866410),(273,508958989057720337),(274,549472143847800858),(275,14094540954),(276,549471593488007194),(283,1085468127255666827),(285,15436726383),(290,8892326058356624605360),(291,5756032731472504299576),(294,1135043461781430389),(295,62871780211578860045393958),(299,4501523500931586908202),(301,9187505493132019622091),(303,6789226077373867409555),(304,74961665921321318558793817),(306,1008906383766847551),(315,14942313105852063088706),(317,1035951623716331725),(328,114363102224523),(332,968379483135492160),(334,64987400589598832329089163),(337,1026944424931295426),(338,69521130771167260737863874),(339,100067437764751),(344,7416487435122425118868),(349,1085481323140268174),(350,72846267097939447437975686),(354,120960373604491),(356,113263389532298),(360,1117015867252219962),(361,936862533691826311),(363,133054732320879),(364,131949650665584),(381,1116991675178483832),(391,113813011087535),(397,1080981022584717456),(398,72543814313632103021019278),(406,1089988771796639890),(408,921064870430277027198275059762),(417,8892357580805304344770),(418,8486322025257252348046),(419,14351864145614343323654),(420,9150688575525389566132),(427,72541305209599325368680476),(429,138553498493024),(431,1049399193229639718),(442,9187505488733838868674),(443,15906513073),(446,133605428469966),(448,8264798949191549976654),(454,8412728726838417309849),(458,517946946456313882),(459,486447588594638895),(461,1085486820698218641),(462,1085491219147604166),(471,120959836307539),(484,9335147007962980720844),(486,851243555451494426),(487,96218408665226),(488,5132046386344455527119172654457026),(489,62128917250127),(492,1139543211977146575),(496,16175112400),(498,5132048861619960485089967471206594),(503,133056342933615),(504,73146801312761889181319314),(505,1982691),(506,13282155690358707970088),(508,1581151),(514,4243246591743059877926),(515,4624869764775942602002249773301894),(516,792729753228730503),(517,684627416971264024),(524,508960090515767313),(531,1117020816129196200),(532,316950433490448340107867422763),(533,1085495068646301872),(542,1067478468093370536),(543,23112760262130738932800539310155138869097282420831),(544,131957301805228),(545,138554371711148),(547,1117010365533331514),(549,16107552879),(557,2596450520792732942902645236416568),(558,138553901154415),(559,481918149437308975),(560,563012083009585200),(561,8412539555311223431340),(574,1103448986633257010),(582,576523981604765755),(590,1080977169931051089),(591,623994928667391393437078773842),(605,7121276478999942758446),(607,544999333096521784),(609,8892357580805304238225),(610,576496490391207965),(616,9297969755651815989363),(623,562985691508981786),(625,4612235521359776063548),(646,4612231017211601076286),(656,4464503913093844484121),(658,69519950035413761051132071),(659,9335169527061703000269),(660,14765154446),(661,1117010365533610073),(662,9297717526031445516353),(663,1035908187906162790),(664,1089951383434608754),(668,1080944184179867760),(671,8375632554165831827623),(672,76473561092630748780134556),(676,481917598943272974),(678,123153557487675),(680,125902202478687),(681,62263184942843916066201625),(683,3947882487389488463886),(687,68917073721256964645314754),(688,8892357587952331268290),(689,932345739924816007),(690,1116992773347090489),(694,100615448510488),(705,778304),(706,7158160955548516860042),(709,69521130766643865874161798),(710,1116972981198831736),(715,1135020364117303383),(721,8412647649397385052299),(722,7637866382803025838144),(724,116012101058702),(725,1116961433440493597),(726,80273610948714),(727,990907380769865922),(728,139104060383445),(729,11879669898),(730,9187505493132019597506),(731,74961665389831683490332694),(734,9335169527061367455956),(735,4612231017210392862780),(736,544971292731105297),(737,1085497268072095913),(739,1121502422705234089),(742,15033393248),(744,824254949479268487),(747,6309335972843594014818),(748,8265069165717538734161),(749,626470808303195313005045235807),(750,14765645963),(751,932341339932147846),(773,8265006132368071917711),(796,932341891634348167),(810,5111781311528574055245319441735768),(816,133054732394574),(820,576519582484226095),(821,8302012232500166361208),(825,76168082578371220345380889),(827,851250702679785528),(844,12885909568),(857,851247403742150698),(858,1026942225639678146),(859,113813011112078),(860,6715263429903678709814),(861,1035926881885814886),(862,576496490189807633),(864,79173092073488),(865,117661636952203),(866,1116998270905163831),(867,1040449725315760270),(868,972895731106570375),(869,105565331505215),(871,896269658066968598),(872,4722915984153504366654),(873,544971292731129894),(874,1103514963975757970),(875,68916778559838786648817806),(876,38219706691601532352730714061180592226),(877,9150548930945954291766),(878,33249260347934903160397866),(879,10335928343),(880,62126769504303),(881,80273610948731),(883,12886392895),(884,131956831281259),(885,1089970077414260850),(886,11677474879),(887,7158129430351393734795),(889,8486479672687237652682),(891,14765605011),(892,4722911480553876947000),(894,139104596893867),(896,16175112368),(898,819733752497750062),(899,139104060121269),(900,123158188269626),(901,138553499058305),(903,864771402066083904),(904,1008886590141939808),(905,80273610948666),(906,1085485721589465289),(907,9335079445721964413122),(908,1040445325188653191),(909,139102114128026),(910,7084252354570109820987),(911,9298194954321929101383),(913,76473745663681218561597640),(914,72845492303143909704466573),(915,576496490391142429),(916,626472924550663518751311913154),(917,139104597319868),(918,1802435),(919,114363102478511),(920,16980418780),(921,74960522106096258035064984),(922,819735405792378934),(923,941321049181347888),(924,1139536064882999490),(925,9150593984536427307062),(926,9150593972441799458873),(927,113811198787734),(929,126456723005504),(930,113811266068650),(931,9335174029558261653676),(932,963869287847886934),(933,16980418748),(934,1135006073687965820),(935,14832771167),(936,4612235518061576962110),(937,74959009189307601121632285),(938,990907380568522946),(939,562985691710423069),(940,544971293200973880),(941,96217603424395),(942,8486511180284925698087),(943,864791193610469439),(944,1085473625686343855),(945,1026919683100868776),(946,136352327803005),(947,1117010363989803073),(948,9298172437973059895374),(949,136352327802993),(950,72846340947968886174138544),(951,138555109933185),(952,136355549806721),(953,136354475802753),(954,1117015865105063990),(955,1035945575462789254),(956,120960373612683),(957,1040432130981970062),(958,1134992872366907451),(959,75264561522086766211317954),(961,1089956879381569597),(962,9297942725251046023214),(963,8892344067255361183910),(964,7084333430913241235519),(965,76473450448211047400054960),(966,15435948079),(967,1008869545362612320),(968,1117019166458519654),(969,9150670557827942449320),(970,1121528813870096557),(971,463918595744325646),(972,132505715417264),(973,9298244486775031799964),(974,7453178230496528416856),(975,123152752181295),(976,123156980162656),(977,1085497268139204777),(978,1080987070167130256),(979,1121528813870252208),(980,33249260347934903093248014),(981,576521232624369723),(982,7651115062),(983,9298244508218461757648),(984,1035908187906162799),(985,127007553347719),(986,52896777140706607834316860),(987,8486335539904828006570),(988,9150620988537844391975),(989,16980418785),(990,427877702486581265),(991,381322408580641962601415589930),(992,96218677321870),(993,4722911482202070384665),(994,8707908161061572706400),(995,9298244482376448442537),(996,136351119769643),(998,114363102093451),(999,6530642832140206948366),(1000,114363102445713),(1001,932341341542989959),(1003,517946396499173398),(1005,436896997308817433),(1006,1139547610761887961),(1007,118761685803158),(1008,98967590600810),(1009,1067411942136045615),(1011,1116976274834137143),(1012,828762948898177171),(1013,72846488431793401230016582),(1014,14429339750),(1015,563016478237351991),(1017,63229032587315),(1018,8053899350),(1019,35063091947850996377903154),(1020,5132063720829625326864846963671234),(1021,1117015859333111863),(1022,1139536063943082123),(1023,1035925232752582790),(1025,1116998267818156087),(1026,4722929486155689426973),(1027,563010432869605435),(1028,113809789468811),(1029,4612113896130075877401),(1030,139104597278893),(1032,797207507151339576),(1033,8301998703555248275590),(1034,38690238422652148918001693),(1036,936862532081139847),(1037,114363102478471),(1038,1085491219147604103),(1039,66524816007216),(1040,3800308533151081578543),(1042,1103448986633388082),(1043,563012083009699899),(1044,96216797241383),(1045,1121520017039089872),(1047,1103505066894467201),(1048,123153356161078),(1049,927840490828922958),(1050,136355549028417),(1051,4501523521823851372599),(1053,11677458478),(1055,9335079437474352136386),(1057,1089994819244777677),(1059,265742617940377622),(1061,4058752127208774099023),(1062,436897548205604886),(1063,139104530301141),(1064,463901001410535438),(1065,9187564041576979701936),(1066,1049465169229701263),(1067,1139543762806513837),(1068,130303940485286),(1069,96218408771726),(1070,1139544861982859477),(1071,139104060407989),(1072,130303873360014),(1073,11677712430),(1074,1139531663749259406),(1075,131955220668523),(1076,4464621024826768957457),(1077,8486466157489234174016),(1078,1121528814205984976),(1080,7157994304219489812526),(1081,576496490122706969),(1082,576514084523597841),(1083,4612203992863983804478),(1084,563012080190840849),(1087,436896998114123801),(1088,1035945575999725773),(1090,1139544862251253964),(1091,7158147428805843665019),(1092,113261912383542),(1094,4243233079294843084879),(1095,1139544311153000629),(1096,4612122919274195460125),(1098,517946396431925270),(1099,7600923328665922953231),(1100,4501528034771005661266),(1101,1253471),(1102,3800466176182080364561),(1103,69521130771167260804972683),(1104,72846193301955953345216706),(1105,139102516641946),(1106,7158129430352400441490),(1107,7490148276539950456930),(1108,36876480744838482845556810),(1109,68916889262820677689868482),(1110,1080987064529297504),(1111,4722884457307113766974),(1112,132506990485680),(1113,113813011087375),(1114,932341341274325127),(1115,76473561115113554826477624),(1117,626472924366137526820678467778),(1118,76473745632148872733720770),(1119,576514084456497177),(1120,8486466158036507517062),(1122,114363101986955),(1123,4464621029226963197977),(1124,1089992070465749194),(1125,819754099772031030),(1126,6715258910908740976686),(1127,8929215041255417430220),(1128,1008911881324986431),(1129,72541969292404120854446136),(1130,563003286044147741),(1131,1139544862318362829),(1132,9298239962829606625341),(1133,9187505488733100589209),(1134,1121529362887901386),(1135,1049465718582927530),(1136,1085463728873414798),(1137,68723839295544),(1138,8412647653798116016270),(1139,76171514199765414411894955),(1140,139103322177744),(1141,10268860558),(1142,131953610055734),(1143,8929260065150082744367),(1144,8486322025257252274310),(1145,921064870430277027198275321938),(1146,864795044720509084),(1147,1089992070465708237),(1148,896312544523829383),(1149,4722884455657577889854),(1150,14765695123),(1151,1135039612819472587),(1152,14765670547),(1153,8855220860886960316472),(1154,1139516820879220912),(1155,623997044324460250020454170818),(1156,103916064104594),(1157,1085463728604979342),(1159,114363102445743),(1160,115462546604170),(1161,127008626122806),(1162,109413622153383),(1163,896316391606640786),(1164,2914864813214439653390),(1165,1008923977161121878),(1166,1085497266528559277),(1167,136355885244596),(1168,52231164887096),(1169,596758433823993266230007300240),(1170,9335079437474217869466),(1171,36876296263881447094837295),(1173,576527829895462971),(1175,8265082710607321956496),(1176,14429610126),(1177,4722659250934311739417),(1179,3505273222910215340057),(1180,8265109701964690702432),(1181,873796744135131270),(1182,932356184748441735),(1185,13892763787),(1186,752135226322731030),(1187,7158124910807975280774),(1188,13893132463),(1189,72846045570359781437407376),(1190,8560298170878784307296),(1191,123151745146923),(1193,7489927593560938135594),(1194,9187564043226247192752),(1195,4198820309973973005299505013727288),(1196,138554572234864),(1198,65288783458239153595138196),(1199,14161174670),(1200,16980197533),(1201,100615448510550),(1202,963870386017198219),(1203,1089992620221554834),(1204,1135039056150757441),(1206,1085481323139809415),(1207,1135039611141693582),(1211,1035947225669755014),(1212,4612113896129807228953),(1213,4464575972337149952047),(1214,1121528814205796553),(1215,4464580493531110973495),(1216,1080962878159519856),(1217,1135039612819316912),(1218,1026919682966642856),(1219,98967590600762),(1220,819735405792378943),(1221,8412526042313250930856),(1222,752164363649351735),(1223,76472970819351584230146242),(1224,864790096045736000),(1225,98967590600827),(1226,1135039612819210412),(1227,76171476905397517401202736),(1228,873797845257437327),(1229,8892204438074592379026),(1230,1982587),(1232,96768768655499),(1233,436897547668676625),(1234,13960339651),(1235,101716571013289),(1236,9335169526511208620205),(1237,96217603424391),(1238,15435948090),(1239,10402971706),(1240,10201554968),(1241,833262699832221838),(1242,614092012926626614334463590578),(1243,3579064714900315496473),(1244,1040428282691043463),(1245,96768768532615),(1246,9335115476166841483452),(1247,9335169527061702779053),(1248,12416573609),(1249,1121528814205984944),(1250,477901681466575922854413811726),(1251,53332488683585),(1252,72846193360509896266252482),(1253,9335151512112900833489),(1254,869262905857409130),(1256,1117015863091470423),(1258,626466575771387920914379538600),(1259,1117015867252736089),(1260,13825433678),(1261,16644006008),(1262,106663836344454),(1263,1008923974476578905),(1264,1139516820946280621),(1265,1135044011469701289),(1267,84122774093878),(1268,1121528814205788361),(1269,120960373604556),(1271,9335169500120178032760),(1272,544988887534731344),(1273,4612235521359776063517),(1276,128106460790951),(1277,2064507),(1278,15436046438),(1279,15906463915),(1280,138554572284001),(1281,12214820918),(1282,131948911910955),(1283,16913416315),(1284,1085497266461581488),(1286,9150512885652569923662),(1287,1116976276981882938),(1289,9298122867041077305433),(1290,16107135088),(1291,138546786983979),(1292,12281905238),(1294,963853889651286074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2396493 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11cc15f81450069 0x5162cb8674806b 0x5662c883d50b1d 0x3ec0a280e30b56) (w 0x5de00080ef0076 0x13ec4f58481116d 0x41df827f0a12 0x3a4077803b0aca)) (q (w 0x9fc46780010112 0x5dc00083bf0502 0x1d6207dc0fb028e 0x16ac1ab41778a12) (w 0x86e3de85e4840f 0xd9c143c39f07d5 0xde417582f101ae 0x51c07d82930002))) (q (q (w 0xec2b289208513 0x4074808901de 0x1e143de853c8527 0x25bc0388293046a) (w 0xec2b280ed01c6 0xefc04480e901de 0xa4e0a380fb0002 0xa4c038821b0ab9)) (q (w 0x3b407d814712de 0x3a4077803b0aca 0x86e00083bf0112 0x3bc01d856502ed) (w 0x5de00080e90112 0xec071886911b1 0x8d429e800101de 0x3bc01d80ed01c6)))) (q (q (q (w 0x3a403081770002 0x5de00083bf0436 0x15743558197132d 0x3b4074821b02ee) (w 0x41df80ef0076 0x1ac43a9859e82ef 0x38c1df81770bfe 0x407480ef0076)) (q (w 0xcac4ab41778112 0x1b5c03680d50756 0x5dc2ee83eb055a 0x51c141828104f2) (w 0xec2b280ed01f6 0x22400080e901de 0xa9c3cc88d28437 0x3b428484fb0826))) (q (q (w 0x3a4077803b0aca 0xfcc15c80890002 0xa0c14082ad0dae 0xab448784b504f2) (w 0x51c10d817707d6 0x224000828901f6 0x51e11a893281f7 0x2242f883d50bdd)) (q (w 0x15bc1ea857082ef 0xa260fa87568437 0x5da149c4a101f5 0x12940ac8145028e) (w 0x142427d8061077e 0xec07480e301f6 0x154a0a3c00101de 0x5dc04480b907aa))))) (q (q (q (q (w 0xa860ac821b0537 0x38c07d81471056 0x4077803b01d2 0xabe1f08906828f) (w 0xf3c0ab810b1229 0x243c14b88f105cf 0x1294361808900e2 0x3ec251800101d2)) (q (w 0x24dc01d4297828e 0x240a175c00101de 0xef41dd89a5055e 0x3b407d8147077e) (w 0xca600080ef0076 0x17e42c388150bf5 0x13ec19481f50c02 0x3bc01d80e30112))) (q (q (w 0xabc07480610766 0xefc1de83bb134a 0x18607d8001028e 0x1ddc1d1802b0e7d) (w 0x184487872f052e 0x3ec25184a5028e 0x1d3421b88a880c3 0x1a3c39886870d1a)) (q (w 0x43c08983e10d16 0x2324160825b022a 0xa4c28085050946 0xfac1c2882b028e) (w 0x18607d800100c2 0x19aa07dc50113e5 0xda41b981e30caa 0x418384af05fe)))) (q (q (q (w 0x1cc4046414780c2 0x18418382ff0792 0x24c3ef42938002 0x65c39b80608127) (w 0xf0407d8594852f 0x1aa207dc0010766 0xc7c1908561093e 0x41f3872d0b5e)) (q (w 0xabe25784ab00c2 0x1a1c07d80a70b5d 0x1a2c349868f049a 0x12ac25782af0c7e) (w 0x3bc01d40a780c2 0x29e00080a701f7 0x9362ac88790c31 0x38c0448565040d))) (q (q (w 0x116400080ed01d2 0x1ac2103c583014e 0x160c05382070a5a 0xc841f2843e814f) (w 0x1cb439885af064e 0x18400080a7077e 0xf8c04982a2814f 0x24e03080010606)) (q (w 0x1b242ee88fd0a71 0x192c14581e30642 0x4181830705fe 0x52103c09300c2) (w 0xec36485650446 0xc24044814707f2 0x226c2ee84ab040e 0x1cb414588fd0642)))))) (q (q (q (q (q (w 0x184000830305fe 0xd9a0a3c0a70126 0xb8c0a385db01a6 0xa2c19083a70756) (w 0xbfc04984ab0e5a 0x18400080a70606 0x1a442a8868c8127 0x405383070126)) (q (w 0xa242bd409380c2 0x142435585fb0b36 0x202c2a240a78112 0x129404941478a76) (w 0x1a34325828a8127 0x88e3a78060840f 0xec07180e90541 0xa26049800107f2))) (q (q (w 0x166c2bd89790075 0x17ec07180e901de 0x43b483070112 0xa8614482db00c2) (w 0x7e401d80f30af5 0x418385fb03ee 0x185a079c08900c2 0x1a9c24487f70372)) (q (w 0xa84149888501e6 0x19bc354864b0bf6 0xbfc11180930112 0x1840008289060e) (w 0x88e2b2824681e7 0x14ea123c0970fad 0x3a41114293852e 0x3cc1fc803b01c6)))) (q (q (q (w 0x22400082890612 0x38c05340f380c2 0xa4c2bc40a78002 0xa5c3f982ea8447) (w 0x24c05c8223028e 0x22412686b90112 0x18043398580828f 0x22407180a7028e)) (q (w 0x5144058608814f 0x2e41ea81770436 0x3ca044c0890126 0xc1c05341458942) (w 0x51403080010612 0x22600080fb0112 0x3bc0ac829b0075 0x24c10d800101c6))) (q (q (w 0x24e18188ba8077 0x1cc403082ff060e 0x41df872d01e6 0x407480890076) (w 0x17a201dc50b0003 0x112434f40618d8a 0x41ed408990ce 0x1884227862a814f)) (q (w 0x3ee000892a81e7 0x19720a2c0010ea1 0x18b2044c8670112 0x19fa0a3c50f0a26) (w 0x146433141598366 0x20d431641778c42 0x113c33e41b38ed6 0x147c316421b8cae))))) (q (q (q (q (w 0x145c33142238a36 0x145c17d424d8cae 0x145c33e4289826e 0x443181510f92) (w 0x1ac428c86328527 0x144433242978eca 0x564342429b8cae 0xa8600083dc82b3)) (q (w 0x18ca078c0f10439 0x1a120a3c14712d2 0x3fa10eca01115a 0x61c43940ff8002) (w 0xb8e30580da855f 0xbae331844f0d45 0xbfe332844f0d49 0xf7a181c0010695))) (q (q (w 0x420c43298002 0xd4600083508697 0xd3a1a9c00106a5 0x41a6434f8002) (w 0xb7600082dc869b 0xb8216fc00105bd 0x443b42e18002 0xd5e000850c86ab)) (q (w 0x235210bc001042d 0x4246435d8002 0x66000801886cf 0x22421b9c001100d) (w 0x447d43798002 0xeee00089f0870f 0x1eaa1dec001115d 0x443143c18002)))) (q (q (q (w 0xf5600088268793 0x4ca1edc0010cd1 0x436841338002 0xf7e000880487bb) (w 0x116a0bdc00102f5 0x43ce43e38002 0x1a9c03986ae8003 0x16d21f2c51b0a22)) (q (w 0x3bc31743f980ea 0x23a220cc6af0a26 0x19344c744378716 0x10dc38b83f90d1e) (w 0xfe620c864d0d1e 0x10ec21bc8f5099d 0x1cc27684f108ca 0x1640c08018887f))) (q (q (w 0x125c21f444980ae 0x15841c283130e2e 0xfe4071864d0d1e 0x100c31443f98832) (w 0x188a201c4f910d6 0xd3a21fc6750a26 0xf8412d4459812e 0x116e1bd83070de6)) (q (w 0x120630085130bd1 0x12362b485130b01 0x127e34e85130c51 0x12f638081a30031) (w 0x138634985130c4d 0x13ee32985130c3d 0xd42280c09706a1 0xc7c1a74505851a))))))) (q (q (q (q (q (q (w 0x199402c855c8a13 0x2722285c8970a26 0x144c310450d8e5a 0x12841fc45238cca) (w 0x14b628986a487f3 0x6e013801b057d 0x960c080250269 0xfaa013c28f0a01)) (q (w 0xa8c04f45018546 0xc1c4aa89a508b6 0x21540c0453d90a6 0x13dc3df455182fe) (w 0xa3416f455389f2 0x15661dc82a085bf 0x22f22aec3b30541 0x24722b0c313061a))) (q (q (w 0x274298456f8876 0x111401d45718142 0x160e00586ee8aeb 0xf9628b83e50d59) (w 0x13a2c8c3ed12a5 0x180a2cac2ef0e4a 0xb0417045978072 0x16ae17a83ba85c3)) (q (w 0xa5a23cc4f708f1 0x96e38584e104b6 0xdec12d84a30549 0x13ec2da830d0716) (w 0x51c38584e1052e 0x16be23b877e84b7 0x138414b84fb07f2 0x1faa2dcc70b028e)))) (q (q (q (w 0xfe427c86a507da 0xb3c436871f0d3a 0x13ec2da830d0b72 0xdec21f814709c2) (w 0x96e12d870b052e 0x22522dcc95f0659 0x46409485e9012e 0x33406583cf0e1e)) (q (w 0xea628986030752 0xea447f84150805 0x15c28585cb0b72 0xdec21f838508ee) (w 0xa8c076838f091a 0x13ec2da830d0716 0x18ac31483ed09c2 0x51c1fc825b0a26))) (q (q (w 0xb821c7c70b052e 0x148c1fc85af09f2 0xe3c27084fb028e 0x1c2c14b837b10d6) (w 0xa5c251825b0a26 0x13ec1bd85b51086 0x51c1fc847709c2 0x27a12dc70b052e)) (q (w 0x96c18384e10f5e 0xa8a1c7c70b028e 0x13ec04f838f0842 0x1c2c14b814709c2) (w 0x3a4246409f84b6 0x12041a9870b012e 0x7c48a82be871f 0x14b431542bf826a))))) (q (q (q (q (w 0x10fc3d78415111a 0x128c24f809f0a46 0x1c2c1fc84e107d6 0x96e14b814704b6) (w 0x360068007080d 0x27ac18f84a7071d 0x27c21f82970546 0x138427d8313061a)) (q (w 0x51e385814704b6 0x51c14784a3093d 0x27c291843f052e 0x14a04fc297094a) (w 0x106177807b0082 0x14e4c8851f026d 0x88c33f851d0c49 0x18bc04785e880f7))) (q (q (w 0x23c2f941478c52 0x51a111c67b0d02 0x640a3c2230a3e 0x43c08980528447) (w 0x147c30f425b822a 0xf441ec42978c7a 0x6cc18383e1134a 0x27c25784a50ee6)) (q (w 0x186c28c86028627 0x18bc28c86ac871f 0x1dcc1ec81b28753 0x1a42c543d1813e) (w 0x100e0aa81570006 0x101e33d851f0c51 0x10fe1f0830704b5 0x120633e851f0c55)))) (q (q (q (w 0x129c25081470e11 0x940bf448d83e6 0x12343db8018804b 0x11ca24fc4fd094e) (w 0x14a0a1c4230286 0x138604f856f03a6 0x23bc1f6851f0d01 0x101c27c84f7085e)) (q (w 0x10be384848102a2 0x13ee2f9851f0bd1 0x14a285c42f0031 0x27c279885f0ade) (w 0x1cb439880928a27 0x1ec1df83eb04f6 0xf4418984a3013e 0x1c244e082228127))) (q (q (w 0x14c111c1f309fa 0x119426781d304f7 0x13c425184a1094e 0xa1414088bd101a) (w 0xf4424b843f052e 0x148e04f809307b2 0x108e2118143099d 0x119c20185510a15)) (q (w 0x148c21184e1099e 0x22f4278880d086a 0x13f41408285092e 0xc4c25084a3094e) (w 0xf6414b843f07a2 0x133a285c09f0126 0x2572291c82f0422 0x11cc29180530286)))))) (q (q (q (q (q (w 0xd417485b88a5b 0x1fc00280830a5a 0x10841a183ab065a 0xb0c14589e90876) (w 0x10fc18984a11192 0xf441ec82970a16 0x18ba03fc093013e 0x25b2296c6810a3e)) (q (w 0x414029401b8036 0x1fc065801b0212 0xa2c4f484210876 0x23241a182c3058e) (w 0x10fc1e884a10a16 0x27c04983d9052e 0x1a4027407f8626 0x13e16387cd0522))) (q (q (w 0x108c239872f0361 0x10844f4843b09ce 0x1fc39c830507a2 0x10fc04f83d9052e) (w 0xba41e740698126 0x84401a804f00d2 0x133c02982bf0362 0x11cc00d80550846)) (q (w 0xc14210843b09ce 0x1ce41e283c713d2 0x10fc1ec829700fe 0xf4425384a30126) (w 0xe2c03d401b813e 0x247c2a040358366 0x1c41d581b1021a 0xa0436b879901aa)))) (q (q (q (w 0x11b421d82790506 0xe2c15680350572 0x6c04f83bf0566 0x1a8c28c862a809f) (w 0xbec28c899080ab 0x13e071804e80d3 0x14b425188a9080d 0xb0421a84f909ee)) (q (w 0x11b402787730902 0x6c15c80350566 0x13e02787730942 0x1fe3b9814309c1) (w 0xab401a804f1141 0x6c13c82810506 0x1c408281b0809f 0xbc423988fd00da))) (q (q (w 0x16c421d8739058e 0x9c4027828b013e 0x24e00d843f0586 0x100c1cb88a50031) (w 0xb0427e88fd0e12 0x24c234848104e2 0x16c421d84350626 0xccc2518385124a)) (q (w 0x10fc145809f0e72 0x6c138804f0586 0xbc2049c01b0992 0x24c3b9830701aa) (w 0xb0c1458333124a 0x27c027843f0036 0xb41e7409384e2 0x90c1cb81090032))))) (q (q (q (q (w 0x15406788fd071e 0x13c42d8843509fa 0x62067c09f0676 0x1c240ab8397030a) (w 0x25dc016848109fa 0xba406783850946 0x10d421d89250126 0x1ce414585b10666)) (q (w 0x13c00d8313087e 0xb0c13882c1013e 0x1cc42da4093858e 0x24c0d9807b077e) (w 0x27c00d82710586 0x33e25088c88127 0x1ec06ac3bf070a 0x27c00d83130366))) (q (q (w 0x1c8c19641438126 0x1ce441f86f70666 0x6c18980d5052e 0x10fc049809f009e) (w 0x424034401b8286 0x7bc37b8107020a 0xc1c1df881d134a 0x24c0a1801b0ee6)) (q (w 0x1464387401b813e 0x187c145404f8b1a 0x24e103851d0c4e 0x6a06ac3ed08f1) (w 0xdd436c414381da 0xa5c39884f909ee 0x14b41f68439086a 0x128c20384810942)))) (q (q (q (w 0x1ec0d6809f0a26 0x6c60a187730036 0x174020802105e1 0xcfc44f83250212) (w 0x119c252828b054a 0x128c0d884cf0842 0x13c403f824103b2 0x10ec21c8053105e)) (q (w 0x1ec14b81ad0a26 0x1cc400d81430ee6 0xc2403d4021813e 0x62020c01b0616) (w 0x139c0d284cf091a 0x10844f484a308e6 0x6c04f84fd0e72 0xa5c12d87730082))) (q (q (w 0x176020802100f6 0x1b5c02b85490e11 0x10e41458481055a 0xce40c3825b013e) (w 0x17412281a50032 0x6c0208021052e 0x11b200dc4fd00f6 0x1ec02e801b0992)) (q (w 0x188a00dc0410ee6 0xefc00d405d8ece 0x6e020809f0042 0x6c310851f0cad) (w 0x1ce403a88aa8043 0x1ec1cd80f48083 0x6c46783c70722 0x6404f828104fe)))))))) (q (q (q (q (q (q (q (w 0x13f43b9837f085e 0x1284020897d086a 0x1ec3b9801b013e 0x233a020c29704b6) (w 0x10203fc48f09ce 0x77a020c7730946 0x13dc0f641438672 0x225c28f854e835b)) (q (w 0x6c6010801b00b2 0xa5c35a84690fb9 0x1dcc03d809f04b6 0xc440ef41ed8082) (w 0x1ad403d801b0986 0x77e12d82970082 0x120418f84891131 0x24bc27b83a709da))) (q (q (w 0x1284296831905aa 0x101c3b9809f0036 0x77c18c82d51386 0x1ec3b9801b03da) (w 0xacc12d82970d6a 0x15c16e40418082 0x1a6c32185b483bf 0x7b602086290a32)) (q (w 0x240078013009d 0x7be1f48040809f 0x40624381011369 0x50e00d82850285) (w 0x150c2a3881f0ab5 0x1862b28060840f 0x78c108c3bf119d 0x13c00d8041013e)))) (q (q (q (w 0x43c08980688483 0xf2c2934069822a 0x17fc28c85e8848b 0x1a4122824084f3) (w 0x9060208143013e 0x50c00d8211013d 0x846020824106f6 0x27c1e581ef00e9)) (q (w 0x1d602082410422 0xfe40a184ab0731 0xae4020807508ee 0x18a20a1c04101d2) (w 0x11b2108c69b0a32 0x7b20a1c1ef0286 0x5dc1b480270952 0x78c02e82790036))) (q (q (w 0x11dc1fc804f00d2 0x15fc013c04100ea 0xfe40278069071a 0x12b4020807508ee) (w 0x1d404f81430872 0x15a4256802683c7 0x1a41c681e30a32 0x10423b83f9009e)) (q (w 0x1d404f81430872 0xf2c16787dc804f 0x1041c280350126 0x33c013809f0366) (w 0xe1404983cb06f6 0x9c02080350366 0x12840d94027813e 0x188428e865e806b))))) (q (q (q (q (w 0x33416440418036 0xefc1f5801b0596 0x1d604f802700f6 0x13e425281df0b71) (w 0x1284160831b05ea 0x9c1f5801b01da 0xefc03a83ab0366 0x237203ac09f00f6)) (q (w 0x3b418d8075006a 0x6c04f83bf07d6 0xd603d81b3004e 0xe9c1f582cb13d5) (w 0x6c04f8773077e 0xf9c3aa4075804e 0xd418f801b061a 0x1ee04f802711d2))) (q (q (w 0x27c03d82710405 0x6a4491407b863e 0x125c121856f02c6 0x27c276885f09e6) (w 0x27aa049c2970036 0x31c04980cf8872 0x27c00d83a70756 0x50e0d887968127)) (q (w 0x27c4178707099d 0x50c20341a9804e 0x6425284a31236 0x50e01a84fd033e) (w 0x128c20383ed0359 0x12240d6c52d0902 0x14c0b181b389de 0x13ec17a83150286)))) (q (q (q (w 0x50e253897d1162 0x10840d484a10e12 0xa5c12d80930e72 0xc7c03a807b013e) (w 0xd1400c41df806a 0x134023848d01b6 0x6c27e83a30592 0x78e253809f078a)) (q (w 0x266423482bf0309 0x51c029849f0032 0x334384822302ae 0x7cc0f183b10196) (w 0x139c25184cf094e 0x108425081df0876 0x96c14b80930e72 0x13f418f807500f6))) (q (q (w 0x1ee01a8027013e 0x14c15f8999079d 0x129c111801908d2 0x128c267848d093e) (w 0x13f421d84e702ae 0x9c21084a1052e 0x50a0a3c09f0ee6 0x108425081470352)) (q (w 0xa5c12d80930e72 0x32c04f8773006a 0x50e1d88709019a 0xc540c381b11231) (w 0x1c240a8897d1162 0x1dcc049873909fa 0x27c14b825b006a 0x67c00641478902)))))) (q (q (q (q (q (w 0x51c45880190336 0x1ce421084fd0352 0xb24023829704b6 0xd43b98093078a) (w 0x360a1801b013e 0x139c25181e3099d 0x1ce42108143001a 0xd4013809f0126)) (q (w 0x3614b825b0ee6 0x128414084a50659 0x10e4164800b0ee6 0x9ea049c01b013e) (w 0x228c26781d3094e 0x24c14584970946 0x10ec14b825b074a 0x1dcc01384a10872))) (q (q (w 0x10dc2784093813e 0x9c1458739092e 0x258414b825b0ee6 0x148c1714143813e) (w 0x88c24680530032 0x233c19683a10106 0x128c26784a7094a 0x9c250801b09fa)) (q (w 0x50c14089610ee6 0x14e04f843b0872 0xa0402984a500fd 0x1dcc00d80930286) (w 0x14e04f84390876 0x14b41f6884b1235 0xa2c39184070642 0x14c20a84210836)))) (q (q (q (w 0xd427c84390902 0x27c14b825b0ee6 0x22642404053801a 0x101c46b852d0912) (w 0x106c45e87390e46 0x96c3b984f70842 0x11ba03fc09f052e 0x6b427d409382c6)) (q (w 0x24c2778489094e 0x1c2404f87730942 0xf1c12181b28127 0x24c25384fb0e12) (w 0x1dcc04f81a90942 0x24c23e84ec8127 0x1c2425384fb0372 0x1fc250852d09ee))) (q (q (w 0xd403d800d00a6 0x23a2006c09f0ee6 0x10dc395405388ca 0xefc39689c9092e) (w 0x38c1fe843b00a6 0xd4006809f004e 0x1fe24b885c80a7 0x1fc27683ff0a19)) (q (w 0x34013809f077e 0x62029c053006a 0x11240c0820702e2 0x10c416e814f00ae) (w 0x13f427c84f70962 0x1fe006805301da 0x2d429b819304a9 0x18c42bf855b11e6))))) (q (q (q (q (w 0x11fc25c80f9038e 0x3541fb83530606 0x13f427b828f07da 0x3a4076807b09ba) (w 0x1ee006809f00a6 0xeb405f8395071d 0x12c403f82790582 0x10d4234807b0422)) (q (w 0x13b402e822b00aa 0xcbc19b83210e56 0x1d41f589c905ea 0x14c034804f077e) (w 0x3404f8027006a 0x6c1be89c880ab 0x9c01a8069009e 0x14c02a83a9001a))) (q (q (w 0x36006809f077e 0x133a01ac9b31315 0x13c40e9804f9396 0x36a029c49907d6) (w 0x15841f54055810a 0x9c04f86590c6a 0x10400d81770042 0x270400c405d801a)) (q (w 0x952034c1f3011e 0x175c4d34075831a 0x133c0f980750032 0x10d421d84651066) (w 0x197411583ed00ba 0x128c2a584f10cb6 0x27240298317092e 0x13f427c84f707d6)))) (q (q (q (w 0x19640bb83f90c42 0x104010801b0c6a 0x6e04f8027001a 0x3400d83bf0041) (w 0x1e3401d400d813e 0x3401d401b8792 0x1d7c038801a8043 0x139c2114027801a)) (q (w 0x461f080110a52 0x14c429783870b59 0xa2c24b84228083 0x1e1f0896d000e) (w 0x1c4a387890081 0x3417782c70022 0x1e25288810942 0x1cd400a818d10a1))) (q (q (w 0x9a008c52f0e1e 0x129c2508007133a 0x1ce447e40078946 0x23c400d40418516) (w 0x1b9c0ab899d004e 0x128c25384a1001a 0x9e03388c48037 0x76401585a9067d)) (q (w 0xa2c39c81bb05e2 0x6c104881b00da 0x22041f080070932 0x1e2518027094a) (w 0x1a00dc9e91179 0x1294440801b0876 0x1e4d283e10946 0x19e200dc3ff0e51))))))) (q (q (q (q (q (q (w 0x14e00687310aba 0x17617a800d0541 0xc1402e863d0e71 0x17617a830700a6) (w 0x4203ac44d0cf9 0x3c00982711166 0x25242e7800904de 0xc2c25384f10036)) (q (w 0x1e344ce80208023 0x129c0b784a10d96 0x1fe365801880f7 0x13b421d84690069) (w 0x6c02781d3098e 0x1fa00dc94900e2 0x46008801b00f6 0xc1c253805300ba))) (q (q (w 0x104082401b85ea 0x6c1d98010806b 0xc1c17a84a700a6 0xea003c4a3000e) (w 0x33c27640118476 0x1884124803a8037 0x3400384a70bde 0x13e25180070476)) (q (w 0x1c02784a10cc1 0x13e287803a800f 0x11ca029c30b08e1 0xbf4150405d883e) (w 0x24e24484be80f7 0x1f4a04fc0ef0019 0x4443a340b5825a 0x3e64f18024819f)))) (q (q (q (w 0xbc20a1c1f70eb1 0xea0a3c413054e 0x115401d417188a2 0x63622a86dc82ef) (w 0x1dd20c9c20d0ec1 0x280c01d419f813e 0x29a0d4c5f9089e 0xecc2f984a3033e)) (q (w 0x29c2f941ad9226 0x12bc28280b88363 0xbc41f381b08367 0x2544f386db0366) (w 0x12bc1d183b301b6 0xb3416484a3033e 0x1b2c1aa86008363 0x6b407783bf0bd2))) (q (q (w 0x6c4038870508a2 0x17f416682c905b6 0x29a0d6c5f90952 0x259407485f31226) (w 0xecc0d6804701b6 0x128c0cf84af0746 0x17ec0398600808f 0x23920cfc511033e)) (q (w 0x6b62f685f5008e 0x6c625483f30825 0x1c40d9c14b079d 0xddc42f41bb8006) (w 0x48443288cb0812 0x17a20e3c003079e 0x3bc2a185fb10f2 0x5142f980ed060e))))) (q (q (q (q (w 0x11341d181c70c02 0xb42fb82f3121e 0xf3c5018039025a 0x1c40dd80030bce) (w 0x10440c240ed8bf2 0xb9a0ddc07111e2 0xbc417781bb009a 0x244c42641c780e2)) (q (w 0x100c05c80e90be6 0x54c04a8365122e 0xb9c00580491012 0x3b4038828d0376) (w 0x14a40d6813482a7 0x1cd41e7810b13ba 0xbcc2f6804d02ae 0x6b6076807102a6))) (q (q (w 0xb1c39a80470a51 0x54c17981ad11e2 0x6a2023c0ed00e2 0x3402385ef0dce) (w 0x94c01040ed81de 0x6a6229803a82a7 0x146c0cf41ad8bee 0xd9c2f3419f801a)) (q (w 0x17bc48985f708a6 0x3b42f9819f008e 0x11c43a85ee8377 0x6ec07685f3033e) (w 0x18426285868377 0x128c0d641d38bd2 0x179c37384d903a6 0x150c07280eb01be)))) (q (q (q (w 0x67c02385ef0376 0xeea0d6c0ed0be6 0x4641af41bb85f2 0x17ec0d2818308e6) (w 0x233417c82f70a86 0x3b42f9816f05ea 0x12a42fb828f08a6 0x1eb402385ef0bfa)) (q (w 0x67c1944047835a 0x12ac250873b0be6 0x11c07681ad0bfa 0x8bc26a84e4808f) (w 0x67e253817a81db 0x6b630d81f70c05 0x110a076c3b301d9 0xea0e9c16909d6))) (q (q (w 0x5840ecc7930ee2 0x1134250810b02ba 0x136c01c84a90cf6 0xf04306415d8cfa) (w 0x19f4254867b089a 0x10ec0d3879283bf 0x42c006876f0ee2 0x77c0f1c4a90942)) (q (w 0x111446f87c483bf 0x17520f6c67d0f42 0x20c401281b908be 0x76425b84a703df) (w 0xe426b867b089a 0x80e01c83bc83b3 0x80c006823d0edd 0x18340ec84a303da)))))) (q (q (q (q (q (w 0x8ac0b1816902be 0x77c340867d0216 0x13bc3b78202840f 0x1a0433e834903da) (w 0x1dc2106c60d0946 0x846006876f10ae 0x218446f82e51299 0x80c00c821b088a)) (q (w 0x84433e820d07b6 0x81c30680390946 0x8360ef86810222 0x18942c980f104cd) (w 0x42c088822f0462 0x884078c4b10946 0x1bf4342860d0372 0x8340a781610692))) (q (q (w 0x44425184b10be6 0x19f40ef868109ae 0x135c453420d840e 0x83433d83ed089a) (w 0x88e33e81df0d02 0x942ea89270c19 0x113426b810b094e 0x562120c67b07da)) (q (w 0x10d401f834909de 0x64216802502fe 0x44401c843302a2 0x113426b81130216) (w 0x88c120867b07da 0xb043408207041a 0xfe30681df0cfa 0x5440ac819b0031)))) (q (q (q (w 0xe433e8433085a 0x183401c835682ff 0x59c1a484ef0d0a 0x81c01f86830d02) (w 0x19fa106c11103be 0x19f43d084450336 0x5fc412813a8447 0xfb426b82c10336)) (q (w 0x6e433e84a30cf6 0x12dc41882070c1a 0x1a0401f8223041a 0x249c2ea417f83be) (w 0x19ec30683ed02fe 0xfc111820d0946 0xb040ef868109ae 0x8441b3403f8cfa))) (q (q (w 0x5fe11184770c1a 0x128c418818d0cf5 0x18340a8817f096e 0xea0bfc1870cfa) (w 0x88c0bf868103c6 0x9940cf88d082ff 0xd5c34241df89fa 0x128c341834909de)) (q (w 0x44423b83ed0cf6 0x77c0bf85d4840f 0x83626d860c82ff 0x12b4341881f0be5) (w 0x66431281870942 0x90633e820d02fe 0xd24277804f0d09 0x564076404f8072))))) (q (q (q (q (w 0xc7c27783a70d0a 0x6e423d847f0912 0x81c02784b71062 0x904340860d0072) (w 0x66433f800d0c4a 0x88c106817f0336 0x19f4088816302ce 0x132c133403f807e)) (q (w 0xdcc33f862508de 0x1134277868507aa 0x1752027c4a30cf6 0x10d40b0802500fa) (w 0x6e41f68825009e 0x129c25188310cf6 0x3ea027c10b096e 0x19f401f804f0422))) (q (q (w 0x10a411040ed88ee 0x1a140dc848b01e2 0x19fc258820b0be6 0x3b422684450cf6) (w 0x19f402786830422 0x80a027c477007e 0x8440ec867d03da 0x11dc01f867d0216)) (q (w 0x13c0af81690456 0x129c25181ee81db 0x8ac0af80ed096e 0xfc33e810b009e) (w 0x3b60ef803a809f 0x1832027c04f0c19 0x3c6027868102ba 0x42c078802501d9)))) (q (q (q (w 0x113425681e3007e 0x1a04254867d0cf6 0x10ec3c9403f809e 0x83401f404f8216) (w 0x22fc2b3403f8cfa 0xdac05340ed8c1a 0x56625186ac81e3 0x59e12e815d83ee)) (q (w 0x15d20bfc2d70075 0x76601c86a1133a 0x1e3c33d41df8c32 0x7be1b6853a83db) (w 0xec101c24b0b2d 0x176433f4207801a 0x145c099420d893a 0x7f409b82fb0976))) (q (q (w 0x27ec00842118402 0x19f402c85568023 0x1832111c60d0a9e 0x9063e482930a2e) (w 0x91612680730535 0x60c07581a30639 0x18441518713005a 0xec41d380cd0196)) (q (w 0x1adc18789490072 0x28744db424b80e2 0x3bc073860d0ace 0x334389829f0172) (w 0x78401c861111ca 0x257c14682490b2e 0x165c18789490496 0x1872125c0710492))))))))) (q (q (q (q (q (q (q (q (w 0xb0c22084f308c2 0x3bc131860d05fa 0x68c30b8199030e 0x165c30a81a10a8a) (w 0xca2126c0390492 0x32c39f80a9143a 0x3bc03d860c84ab 0x15140d1861709fa)) (q (w 0xe412485970342 0x187203dc24d0766 0xbd42c484f30ab2 0x3bc48780e10c1a) (w 0xb40b0815f0746 0xe438981570296 0x60c124859709fa 0x1c403d8181009a))) (q (q (w 0x9364fc84728297 0xbd417e82f10c2e 0x3ac073854504aa 0x60c0a580ef0c1a) (w 0xe4038824b00f6 0x9242cb81e109fa 0x1ec01c860880f7 0x1ee01c82510b92)) (q (w 0x179c10184fd033d 0x52e03d80391076 0x1ee0a5807b008d 0x64639f85630321) (w 0x1adc3bd84b30eed 0xc0258049061e 0x12e038873f0322 0x161405584b10315)))) (q (q (q (w 0x12c05780711292 0xc3a025c14b00f6 0xc460407b8d9e 0x1243bd88c08297) (w 0xe402586088093 0xbbc1bb89bc8097 0x12c01d41918d6e 0x4ee247813a8407)) (q (w 0x872125c1b708bd 0x3bc3b8421d81de 0x96e253819f04ab 0x67c132c0ef0edd) (w 0x1dbc0cf4279894e 0x156a141c4a704f7 0x1f22142c54f0a2e 0x27bc4e2429180e6))) (q (q (w 0xa4e039817b09f2 0x12c40c885910f21 0x194434884f909ee 0x15c039817b0d46) (w 0x145c4f782670526 0x1cc0bd84ad07ca 0x5043f1846e8323 0x741f8429387da)) (q (w 0x5341828037000a 0x760d5810d08e6 0xd201bc24b0c35 0xdc0f880ab0ffa) (w 0xa4c00e84250ff2 0x186c1f280eb01ce 0x12c435186510d22 0x12b40ff822b0356))))) (q (q (q (q (w 0x1e44039817b0a2e 0x145c14881910962 0x1cc108817b0032 0x49405583f0803b) (w 0x62201ac10d000a 0x10201bc4b312a6 0x11c42398439084a 0x1e2c37b412585ca)) (q (w 0xd401b8381024a 0x7fc0d584b103da 0x1cc0bd84f909ee 0x96c25686810cf2) (w 0xe0201ac67d0c7a 0x52a01bc0d704be 0x1652092c0db0966 0x42409280d312a6))) (q (q (w 0x18f43ff80370fd2 0x12b410481c0806f 0xda069c23900e6 0x12c433e868103da) (w 0x4dc48281af01a6 0x55400e863d006a 0x13e427b84ad0422 0x5ec120804b01c2)) (q (w 0x215c12d827900e6 0x3bc12d8279095a 0x195c1228132803b 0x12c00c801d01de) (w 0x9140cf401d84b6 0x1e1a01ac0ef04b6 0x7f4100898b03d6 0x26fa01bc1a30e02)))) (q (q (q (w 0x262c01b876f095a 0x7f4102820102f6 0x275201bc1a30e02 0x1c0414180d393c2) (w 0x118a092c1a3006e 0x1c04092810d0216 0x43423141258346 0x2da099c1a30e02)) (q (w 0x5a409980d30a7a 0x12c4092830708e2 0x1c0401a80370ec2 0x7612d801d0346) (w 0xf8201ac771033d 0xf1447b4037860e 0x34e33b84f4816f 0x10f2092c4ad1339))) (q (q (w 0x1534168413387fa 0x52e25b80bb06d6 0x15120aac369069d 0x12ac08041698d82) (w 0x27ec4ce84930646 0x162426d85988323 0x7061f2800c833f 0x32003c073000d)) (q (w 0xf1429341eb848a 0x7c6007858283db 0x1ec20c6c2510319 0x268c02541fd8012) (w 0x8463bc82c4840b 0x26f2122c3e10f5d 0x11543d4424b8e96 0x10e021804884b7)))))) (q (q (q (q (q (w 0xf7a024c5150981 0x147c1f1425f8a2e 0xa0e28c803a84f3 0x7f2034c03900d1) (w 0x14541ee41fd801e 0x946128825a8523 0x82021c0030085 0x1224080425b8b2e)) (q (w 0x26aa149c31f0f86 0x12844ce42978142 0x140c27b88108537 0xa8e2e08168853f) (w 0x486035812102f9 0x5a409085c10031 0x42c0ab829f01ca 0x276c0fb80030a06))) (q (q (w 0xa8a090c1251406 0x28520bec9db01ca 0x4b44fe89a90df2 0x2f41c982b1005e) (w 0x37407480910296 0x141a084f700d6 0x62017c9db0142 0x8644c9802f02fa)) (q (w 0x94c4fd85030242 0x276c0fb80090322 0x52a017c1251406 0x266c50a409181d2) (w 0x170412e8019032e 0xc401981691326 0x140c27b802f003e 0x280c0fb8009000a)))) (q (q (q (w 0x34a00fc9db024a 0x267424a850309ee 0xbe08a80090e72 0x6407281b51149) (w 0xbc16783ad0dc2 0x1ce414588d7142a 0x2400282530a06 0x4340928a0303ee)) (q (w 0x27ec4ce8495022a 0x16001811102ae 0xc0c14784a913f9 0x26741a082530122) (w 0x444220820913b2 0x29c2e6402f84fe 0x13dc27683b3077e 0x14017899d092a))) (q (q (w 0x7c24a8101063e 0x26744ed81910122 0x24129834113f6 0xd3a002c99d0942) (w 0x25c4ce84f70526 0x49450189b103ea 0xa6c295800913b6 0x40a002c341000a)) (q (w 0x169c389801f807a 0x16ec00f85ac805f 0x5a200fc02f09b6 0x67a017c19501ca) (w 0x183a018c23301ba 0xd3a019c68909b6 0x136c302403d86d6 0xbc00f40918c8a))))) (q (q (q (q (w 0x13dc12c825d02b6 0x7e04880330a06 0x26c400f803104b1 0xf404b80990136) (w 0x140c27b831f0656 0x121a00fc1f7133a 0x24c017c10104ea 0xd044ce836b003e)) (q (w 0x280c4ed81f7000a 0x32c443401f824a 0xbc1d58211092a 0x27ec1df872d133a) (w 0x26c429584588063 0x1734018831f01d2 0x4945018341003e 0x164ce84a1000a))) (q (q (w 0x7e092887f1405 0x276c01781f90125 0x4945018341133a 0x7c250831f06da) (w 0x39c4d8401f933a 0x7e0028699003e 0x1a6400f80ef0b99 0x12ac05c4005800a)) (q (w 0x164ce8125000a 0x19f406a84b90605 0x1a04333867b051e 0x7418f84ad0a2e) (w 0x27ac25984b102f6 0x1dc400e82db03da 0x7e13d817b095a 0x262c11b8157023d)))) (q (q (q (w 0x12c40d189a9120a 0x227450c403184f6 0xc42f184b10d36 0x156c00e86830d22) (w 0x5d2019c03501d6 0x1640c384f90482 0x9ec48281af0a9e 0x19e40188019003a)) (q (w 0x5ec27e80330a2e 0xfc09b403d806a 0xf4019817b0a2e 0x53408c8222807b) (w 0x109423a82b70986 0x6ac0e983c30e72 0x6401e820103fe 0x145c33c863d0062))) (q (q (w 0xd40bd827b09fa 0x7600e8033003e 0x7200fc1610f25 0x8e4447401d81de) (w 0x76253801c8063 0xce19481451425 0x186a01ac1d10ec5 0x179a01ec56703f6)) (q (w 0x27bc2784093835a 0x125435840998d62 0x8d430e409b8922 0xec205ec77d0b12) (w 0x1c3a069c3ad12ce 0x1b1a06ac0cd0196 0x1c405680a90b4a 0x3962cb80190e7e))))))) (q (q (q (q (q (q (w 0x4061b584a30c61 0x40e14b88eb0e1d 0x39431181010651 0xbd4006825b0e86) (w 0x1f6c31140e589a6 0xb4c146870f1262 0x249431980e5121e 0x5bc313861f0e7e)) (q (w 0x219431940e580e2 0xe8c03c81450812 0xb43a1830f05e2 0x1a641e780f5025a) (w 0x1c42cb80c701aa 0x15a431580e50c4a 0x188a016c2810c4a 0xb418f832110fe))) (q (q (w 0x1c3a016c6250ad2 0x1e6038895f0366 0x3961d2893d079d 0x1c44af870f00f2) (w 0x4063a1803a80f3 0x3434c83cf025a 0x71a086c0710b2e 0x189c30f83ab00b6)) (q (w 0xaec316405b81aa 0xa2c3a18445052a 0x16c01682270076 0x20431585e9000a) (w 0x1c3c39f8103039e 0x165c006810d01aa 0xb603886270c3e 0x394016405b80f2)))) (q (q (q (w 0xb603880d5019a 0x187c01685a300b5 0x1c9a016c0710c4e 0x7405c405b89f2) (w 0xf1c12140798176 0x12620b80488177 0x70a06ac99d0075 0x116c28040e58102)) (q (w 0x185c22286148207 0x47e0d5805c821b 0xea090c13d04cd 0xdac2d5413d81e6) (w 0x52e03589b8828b 0x12b44ce84b10201 0x7400682db0096 0xd639880348203))) (q (q (w 0x15da0a6c0231031 0x56e03c836d02ee 0x97412c818702d9 0x5b6001856282d3) (w 0x3428b85111399 0x5ee222859882ef 0x3460de890901a1 0x111a0bec4a70b19)) (q (w 0x7c2a8419181d2 0x65601c8618803f 0xea0d6c0ef0d01 0x114435041af832a) (w 0x26740d741b38bc2 0x1a040e081b38366 0x70406a41b581de 0x7040d641c7832a))))) (q (q (q (q (w 0x6d400681b2839f 0x60c485894a8367 0x5fe0ca817e836b 0x534209846b0d4d) (w 0xfcc16b83ef088a 0x26ec014802b0d42 0x103c47f41ff8366 0x1064340420185de)) (q (w 0x80417842098382 0xee4340830707de 0x6cc038859d0d5e 0x8940a787b48403) (w 0x8460d98231032a 0xc2c17789ff00a5 0x6cc03888e1034a 0x19c41b5837880a7))) (q (q (w 0x3d410b80a50d5a 0x85e129859d0d02 0xc1c215841b0389 0x85c074857d055e) (w 0x1cfc1f7812b0bfa 0x8040298211017e 0x18642ce8a070412 0x1a9c0d980710d5e)) (q (w 0x60c0c3805a80a7 0x1c42ce861900a6 0x93417840538366 0x1a0410082a105ea) (w 0x740d180ef0306 0x1c410480530c5e 0x65401d86a70366 0x1a82029ca070412)))) (q (q (q (w 0x14c10481af088a 0x8240bf4053940e 0x6ca02dca0700a6 0x38402d417f80e2) (w 0x16e26f862f09ba 0x11cc045840d07dd 0x25c338408b8366 0x374257857d035f)) (q (w 0x4ac2fe815d03ce 0xfbc0bf81830232 0x1e0c0d9819505ae 0x79c25781ae82bb) (w 0x60c07381190afa 0x742fe819502fe 0xb5c1f7876103e6 0x8ac0ae862f0366))) (q (q (w 0x12c40b385fc82bb 0x61c0d1862f07de 0x6cc0ca822502ba 0x320b3c0fb02bb) (w 0x21a0b3c167039e 0x59a0a0c10b0282 0x7643534167933a 0x3ea0d7c00d02ce)) (q (w 0x267424c86ad0a2a 0x59c35386a1088a 0x664375805b0d5e 0x1cac0d781b3033a) (w 0x6740cc86eb0472 0x16c35781af0366 0x1a040e081de80b7 0x16e0b386a700b6)))))) (q (q (q (q (q (w 0x239a0acc36b02b1 0x27e417841998836 0x14a4298419d8306 0x5644e383b30bba) (w 0x68c257862f0ce2 0x111403880b50d4e 0x6cc35082d707de 0x21cc31740b5838e)) (q (w 0x1a9c3bd81a30bfa 0xb5c1f7844500e2 0x71c0e081b30d42 0x2d20d7c57d030e) (w 0x1ea02dc05b029e 0x12bc3388159058e 0x7fc04a83ef0a62 0x16c05f82d70e7e))) (q (q (w 0x1ee0e381b30c32 0x2c04e85b3035d 0x6cc16b873f00f6 0x186402d80bf038e) (w 0x1fb402080b080b7 0x14c045871b060a 0x1a3c0b380bf0e7e 0x6cc3a2814f0c9a)) (q (w 0x1ee0ce847280a7 0x1b7c07080170c5d 0x18640b38053017e 0x1c6409586a70bfa) (w 0x1a841f78445089a 0x1c40a781830232 0x71c0d981950e8a 0x71c16b857d00b6)))) (q (q (q (w 0x1a9c0a7815c802f 0x1a8416b84450e8a 0x71c27f81c10366 0x14e05f861900b6) (w 0x1cfc2b8804d11c9 0x14c16b874500e2 0x1934347805b002e 0x67200bc1c70366)) (q (w 0x10ac18384b102fe 0x14e00b86810366 0xb5c4ce819502a5 0x15d4353405380a6) (w 0x1a844ce819500a6 0x6b2029c253001a 0x14c317805b802e 0x61c393861880a7))) (q (q (w 0x16c317800d00a6 0x5c34080e30b3a 0x65402d8020802f 0x5e00b83ef133a) (w 0x2652010c451040d 0x740d189830e66 0x15fc039857a80a7 0x14442c085170a36)) (q (w 0x17ec28d85f280b7 0x16e02d85728117 0x253a05ac4a91339 0x9040398a050a36) (w 0x2140ee412b8792 0x141df81d1037a 0x54e28d8176810b 0x5660a9809f0cf9))))) (q (q (q (q (w 0x4ac3068511142d 0x5640a8816f001a 0x4dc288874c8257 0x19ec288869c82b3) (w 0x59e254801682bb 0x4aa0bbc82102b9 0x16c006412b813e 0x1de20a807680b7)) (q (w 0x18020a9c1530cf9 0x3400e85f30a22 0x656073805a82ff 0x128c0ae818d02fd) (w 0x5ca0cec1870ede 0x5ce0c384fd09f2 0x5cc08d84af0f21 0x4ac0ce80730eea))) (q (q (w 0x6520b9c00d003a 0x3400e8775012e 0x1cc00e81730172 0x5ce006812b033a) (w 0x12a40e180e500a9 0x5d4006801d00ae 0x7427e84f90f72 0x7a202ac00d00e6)) (q (w 0x1cc3ba805509fa 0x4ac0db800d003a 0x15428b85b680ab 0x1dd40c381b709fa) (w 0x4ac0ce8073003a 0x15604f8173001a 0x154072c21d0019 0x4ec06781be82e7)))) (q (q (q (w 0x3400e809f0ee2 0x1e4202ac17300aa 0x740df407780ee 0x16a09dc1cb001a) (w 0x1dd427e80e70166 0x3400e80b903e6 0x6dc039813b0956 0x2ce02a800d04ce)) (q (w 0x4ee0df84a10ee1 0x99c0e5801d0166 0x340778055001a 0x5fc27e81768167) (w 0x15413381f3013e 0x128c05981b7001a 0x156059809f0ede 0x2ce27e84f902f1))) (q (q (w 0x5ce30685170c35 0x5d630685110c39 0x734006801d0275 0x1cc11081728277) (w 0x3411581b709ee 0x13dc110817482ef 0x278a0cec22b036e 0x5dc0ce41ad8356)) (q (w 0x4ac02a809f0276 0x340d6876e80ab 0x5de250876e8277 0x13dc0bb8257002d) (w 0x5d40bf822b0256 0x67627b825682ef 0x61c251818d02b9 0x5dc3b7820f04ce)))))))) (q (q (q (q (q (q (w 0x6b60bf812b001a 0x99c0f9808f02e9 0x5c09d8159034e 0x6b425184a102ba) (w 0x1dbc0bf800d02ee 0x13f427c87a8811f 0x23e04f808e8277 0x9bc138839d0c69)) (q (w 0x8e424d84f082b3 0x10ec21c82890516 0x576398800d00e6 0x11c442f81630511) (w 0x5de006807309e6 0xc423983f3028d 0x574144841d052a 0x7408f81770876))) (q (q (w 0x5de4d2800d00e6 0x5dc0d6c7a90f21 0x1dd409584fd09f2 0x3400e808f00e6) (w 0xa220d7c09f03d6 0x13e40d641b390be 0x743ba812b09fa 0x1cc2e181b2835b)) (q (w 0x93a0d9c15d001a 0x1e4408d81af00ae 0x13e4239811f082a 0x7404780730eea) (w 0x340d5809f03d6 0x6be27c8404823f 0x6fe31e85170ca1 0x6bc00b849309d9)))) (q (q (q (w 0x107c23287910eba 0x3400e8073082a 0x275c18f8458835f 0x12ac0e0c02f0172) (w 0x13a40b9807d002e 0x1cc3ba815300aa 0x16c006801d011e 0x5a0e1c435013e)) (q (w 0x13c40b9849300fa 0x10d407387910386 0xa2c28b81af08de 0xc043988073037e) (w 0x23c0a9811f060a 0x340d5809f03d6 0x6c409381048387 0xd4414680410ffa))) (q (q (w 0x2e44eb80970083 0x145c0d781c3095e 0x16c00e877502a6 0x1cc0df828b01ce) (w 0xc040478731001a 0x27c0f5811f060a 0x100402087f4824f 0x6be35982668083)) (q (w 0x1fd44eb80970081 0x1dd4200841f095e 0x1cc403981bf003a 0x10600680e700b6) (w 0x13dc0dc8069035d 0x702034c00d0356 0x1a400b84ab0926 0x1cc02d801d0eea))))) (q (q (q (q (w 0x1043c88173001a 0xc04182828b024e 0x15409580e7023e 0x1cc04f81bf03d6) (w 0x106006808f0e62 0x1f4144809b002d 0x26427984350876 0x3403989ef09ba)) (q (w 0x1040b981530f22 0x340478073013e 0x13cc182815c80d3 0x6fc4f7806902ee) (w 0x7ac006808f00e6 0x1e42034c041013e 0x5c182807d02ee 0x217c018843502ba))) (q (q (w 0x6fc0a9803f0512 0x7ac006808f00e6 0x1a428b8041013e 0x10611c8288807f) (w 0x102034c0e70019 0x5ca020c00d047a 0x23c039809f007e 0xe8c2a9403f801a)) (q (w 0xa2c3c8871507da 0xf0c0f6874b095e 0xfc0df81530256 0x6e423b81eb0082) (w 0x23c039809f0eea 0x12d204cc00d003a 0x23c039809908ee 0x104a04dc00d003a)))) (q (q (q (w 0x1ecc20e8295025e 0x2dc3a583430516 0xfcc04c809b0786 0x7ac0b7801d08ee) (w 0x1cc020803f037e 0x266047809f001a 0xa2424a8509027d 0x2e44eb81e3012e)) (q (w 0x1dd402a84a90956 0x3403981bf003a 0x27c047806900b6 0x5c04c817280d3) (w 0x34039809f00d2 0x51c2394069811e 0x1ce41a1841d052a 0x1db204cc01d0786))) (q (q (w 0x99c09f8149066a 0x1cc00e81d309ce 0x26e00681ab021e 0xd0c19e8335027d) (w 0x12ac254809b08e2 0x43c03981bf003a 0x1da04dc00d0356 0x743ba87a30b86)) (q (w 0x1e4203bc00d00e6 0x10d40b9807d0132 0x1cc0df815300ee 0xfcc00b800d021e) (w 0x7ac01f80690136 0xfe02a808f013e 0xa1202ac8b10495 0x5e402cc05901d6)))))) (q (q (q (w 0xfc09584fd09f2 0x23c03987750236 0x32034c00d003a 0x12a43c8405980b2) (w 0x34047807300d2 0x8ac12b817280d3 0x74039877509ee 0x4840d84077801a)) (q (w 0x13e416f407d801a 0x107c02e807d05ea 0x1dc02c813b0f22 0x4ac0d58069002e) (w 0x23c0398775007e 0x57202ec00d003a 0x1d2c0df824b0e72 0x1a600680730082))) (q (q (w 0x1e440d881190165 0xaac00e87750276 0x34039812b00d2 0x1a415a808f00ba) (w 0x6b2034c08f00ba 0x1de047800d00e6 0x13e420e87cf08e5 0x1dc034812b09fa)) (q (w 0x1ce442b81b280fb 0x23c03981bf08ee 0xf8403e805d001a 0x1dc0b3806900ee) (w 0x34047807300b2 0xfe00680ef007e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,909811795714908248),(2,1458299),(3,1139547611097399374),(6,1572993),(8,1135033563760033854),(10,657604719695413264),(11,1982578),(12,11677450286),(13,9335151512112028336334),(14,1581239),(15,5030634339232965133009376467329192),(16,105561304424495),(18,8486322025807343861928),(19,13960339595),(22,113812339810368),(23,9150684072474041794738),(24,1139544311153041589),(25,5111697104400939150930776622235710),(26,1139531664017686696),(27,132506520920271),(28,516155),(29,70376932360254),(30,1116976274834145337),(31,16174293039),(32,9335169517162608263297),(33,7896138809287613046923),(35,12215246902),(36,544997684231733304),(37,639039),(39,9335169526511208628397),(40,111611974123661),(41,76171477306277264442646680),(42,9335137998562622144688),(45,123155503915032),(48,1116998272919207993),(57,139104932995265),(58,123152752238688),(60,1753174),(61,72845455409661261185933454),(63,105565331505198),(66,139103321899131),(67,96768768704678),(68,16107815023),(69,1080987068086100022),(70,8412728724089973891266),(72,1007683),(73,1116998272918437945),(79,1843329),(83,70375254491224),(90,1892475),(91,1139543760994689229),(92,14362787926),(93,9335047902380483313836),(94,138548934615101),(100,133605428011155),(103,1139547611030061237),(104,66497635499878090183688332),(105,1089988771125084306),(106,133049497796670),(114,16913399937),(118,8264825962539822743610),(120,576527279267217495),(121,113262583472192),(124,623997044324469240724953882794),(125,70376932360251),(126,1007731),(127,549505682375450686),(128,13893034048),(129,5050916747929848845418435310059714),(130,873791246241448070),(131,873793445264703622),(132,873797843311214726),(134,16107036730),(139,1026919682631073959),(146,1499259),(149,8657428523),(152,113809252540462),(153,130304208887976),(154,1035927981128999046),(155,1008905284121591904),(158,7600923319873722384446),(160,128104917229737),(161,544971293200973879),(162,114907086069847),(165,127005405601927),(166,114363102060679),(169,15033442410),(170,119302850756630),(171,11544125578),(172,132506252238926),(173,4665484093120602401596789731344431),(179,1892466),(180,584359990856921381846378856504),(181,118207634554904),(182,113811735830663),(184,576527829693874223),(185,136354475286586),(186,138553498542138),(189,85769491177500),(190,824239005419749496),(191,138553498542134),(196,8486466158039661658246),(197,8486466158035635101830),(198,463901001410535466),(199,508942495712141337),(200,1117016417008033850),(201,8892199941622327533721),(202,123158255378456),(204,9298280541963484004523),(206,4759777917963520630826),(207,10469990428),(212,576527829425578046),(218,72846045561347634380341390),(221,544988887132004369),(222,100067639189650),(223,136354475827329),(233,15906611389),(234,126454307086364),(237,16108011631),(247,5608458770086332391440),(248,96768768565387),(254,126456924618863),(257,70376932360270),(258,53332220043281),(259,105561304449071),(261,9335169527061702738093),(262,1080987069696835665),(265,517946396499173414),(269,123159127646304),(270,138554572808321),(271,1116994424628682904),(276,549471593488007194),(285,15436726383),(290,1135039612819579088),(291,4243142982560129671193),(296,463901001343385614),(298,136355549552769),(299,4501523500931586908202),(303,563016480385073181),(304,74961665921321318558793817),(306,138555109679233),(315,14942313105852063088706),(316,36876406899304394916347960),(321,549505682375188542),(323,1013428677575835851),(324,9150593965844059193473),(328,549505682576826430),(331,96217603448967),(332,968379483135492160),(333,2039931),(334,64987400589598832329089163),(336,70375254491216),(350,72846267097939447437975686),(360,1117015867252219962),(364,131949650665584),(368,914291202797912078),(373,136353267253359),(383,138552290541679),(385,48384350765126),(404,70375254458448),(406,1089988771796639890),(408,921064870430277027198275059762),(417,8892357580805304344770),(419,14351864145614343323654),(421,62128917250065),(422,396364601467912214),(423,48384350765078),(424,48384350666774),(429,138553498493024),(430,68725986951197),(435,70376462598203),(443,15906513073),(448,8264798949191549976654),(451,576523981403512894),(458,517946946456313882),(471,120959836307539),(477,66526963761232),(480,70376127029307),(484,1425454),(486,851243555451494426),(487,96218408665226),(489,62128917250127),(493,70375925309487),(506,13282155690358707970088),(513,1035945575932330155),(516,792729753228730503),(517,684627416971264024),(531,1117020816129196200),(549,16107552879),(557,9187564042676491460815),(558,138553901154415),(606,1085493417230188590),(607,544999333096521784),(610,576496490391207965),(616,9297969755651815989363),(625,4612235521359776063548),(644,116004383023126),(656,4464503913093844484121),(658,69519950035413761051132071),(663,1035908187906162790),(668,1080944184179867760),(671,8375632554165831827623),(680,8597218666330316988586),(687,68917073721256964645314754),(694,100615448510488),(695,1139543210836074669),(706,7158160955548516860042),(715,12885426239),(721,8412647649397385052299),(725,114907086069848),(726,80273610948714),(730,9187505493132019597506),(734,9335169527061367455956),(735,4612231017210392862780),(739,1121502422705234089),(742,15033393248),(744,824254949479268487),(751,932341339932147846),(796,932341891634348167),(844,12885909568),(858,1026942225639678146),(861,1035926881885814886),(862,576496490189807633),(873,544971292731129894),(874,1103514963975757970),(879,10335928343),(881,80273610948731),(883,12886392895),(884,131956831281259),(886,11677474879),(891,14765605011),(896,16175112368),(898,819733752497750062),(904,1008886590141939808),(905,80273610948666),(910,7084252354570109820987),(919,114363102478511),(920,16980418780),(922,819735405792378934),(924,1139536064882999490),(926,9150593972441799458873),(927,113811198787734),(929,126456723005504),(930,113811266068650),(932,963869287847886934),(934,1135006073687965820),(940,544971293200973880),(941,96217603424395),(944,1085473625686343855),(952,136355549806721),(954,1117015865105063990),(966,15435948079),(968,1117019166458519654),(970,1121528813870096557),(973,9298244486775031799964),(975,123152752181295),(976,123156980162656),(978,1080987070167130256),(979,1121528813870252208),(984,1035908187906162799),(989,16980418785),(992,96218677321870),(995,9298244482376448442537),(1000,114363102445713),(1003,517946396499173398),(1008,98967590600810),(1011,1116976274834137143),(1015,563016478237351991),(1021,1117015859333111863),(1025,1116998267818156087),(1030,139104597278893),(1033,8301998703555248275590),(1044,96216797241383),(1051,4501523521823851372599),(1059,265742617940377622),(1063,139104530301141),(1067,1139543762806513837),(1068,130303940485286),(1069,96218408771726),(1080,7157994304219489812526),(1081,576496490122706969),(1082,576514084523597841),(1087,436896998114123801),(1088,1035945575999725773),(1090,1139544862251253964),(1092,113261912383542),(1112,132506990485680),(1114,932341341274325127),(1123,4464621029226963197977),(1133,9187505488733100589209),(1137,68723839295544),(1138,8412647653798116016270),(1141,10268860558),(1142,131953610055734),(1144,8486322025257252274310),(1148,896312544523829383),(1151,1135039612819472587),(1152,14765670547),(1157,1085463728604979342),(1159,114363102445743),(1160,115462546604170),(1162,109413622153383),(1170,9335079437474217869466),(1180,8265109701964690702432),(1181,873796744135131270),(1185,13892763787),(1186,752135226322731030),(1187,7158124910807975280774),(1188,13893132463),(1196,138554572234864),(1200,16980197533),(1201,100615448510550),(1202,963870386017198219),(1207,1135039611141693582),(1213,4464575972337149952047),(1215,4464580493531110973495),(1216,1080962878159519856),(1218,1026919682966642856),(1219,98967590600762),(1220,819735405792378943),(1222,752164363649351735),(1232,96768768655499),(1238,15435948090),(1239,10402971706),(1240,10201554968),(1248,12416573609),(1256,1117015863091470423),(1259,1117015867252736089),(1261,16644006008),(1262,106663836344454),(1263,1008923974476578905),(1264,1139516820946280621),(1265,1135044011469701289),(1267,84122774093878),(1276,128106460790951),(1277,2064507),(1278,15436046438),(1281,12214820918),(1284,1085497266461581488),(1286,9150512885652569923662),(1287,1116976276981882938),(1290,16107135088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2396493 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x16630b851b0c19 0x1762cd851b0b25 0x1a64c0851b026d 0x1a5a03bc25700b1) (w 0x128c03ec67b0a36 0xfc0c3812b031a 0x128400b408f813e 0x129405c82470133)) (q (w 0x27c02d80590137 0x23c13381f3042a 0x23e01f800d003a 0x23c059c0ef0115) (w 0x23e01f800d003a 0x3401f801d0165 0x5c04f80768167 0xfc09584f70942))) (q (q (w 0x954059808f0456 0x1ce201fc03f001a 0x6fc02a4077837e 0xfc00c87710346) (w 0x1da02ac00d09fa 0x6400681a30e02 0x1de3b884fd007e 0xc7c48889650eb5)) (q (w 0x25c20489dd069e 0x12bc05c89d710b2 0x1dc20e8473060a 0x68c0df801d0eea) (w 0x10ec144819300b6 0xfc00c800d00aa 0x75c278877109fa 0x15421d82890ec2)))) (q (q (q (w 0x13f401f8019001a 0x149442c40778ee2 0x13f401f8019003a 0x340d18077001a) (w 0x10ec27e803f0032 0x1d844e0877100aa 0x13f401f80190ee2 0x2e202ac09f001a)) (q (w 0x7cc04d4077894a 0x64073805b13c2 0x1cc04584fd007e 0x164006801d00aa) (w 0x23e006805500e6 0x171c04780cf00d1 0x1cc27e803f0032 0x34077800d00aa))) (q (q (w 0x1a60ca800c80ab 0x23e006826300a9 0xeba04dc3cd00a9 0x2fc216847f0582) (w 0x13dc0dc83ed0136 0x74c21a815309f2 0x11bc42c81230f22 0x6404787710282)) (q (w 0x15402084fd007e 0x1424243409b813e 0x275c04b8847036e 0x46427480e700b6) (w 0x50423788590a7e 0x8f404782390082 0x5c25580b900aa 0x6404f87710136))))) (q (q (q (q (w 0x3400e84fd007e 0x12841e680168083 0xcc202dc0550082 0x3dc08e83470a6a) (w 0x6e425b84dd09ee 0x54c251807d07da 0x30406184a1002e 0x104039805d00b6)) (q (w 0x27c0068055047e 0x5c27e81b903d2 0x10403480970942 0x146c31d4055813e) (w 0x7243eb405b8c92 0x16c250801700aa 0x1040398069012e 0x13dc23d800d013e))) (q (q (w 0x128c03e83ed0372 0x1cc250801702a6 0x1dc0068041013e 0x106006801d0082) (w 0x743ba80730115 0x3402080ef001a 0x1cc07780588083 0x5ca02ac00d0082)) (q (w 0x34020805501de 0x104132800c8083 0x640d1821c80ab 0x10400684fd007e) (w 0x16e02080e480b3 0x16c07c84a300a9 0xfc00c801d00b2 0x154020800d09fa)))) (q (q (q (w 0x176250805480b3 0x17400b819d02e9 0x5fc02c814f0456 0x11ba020c09f0082) (w 0x83c099805d8996 0x68c02087610b8e 0xfc00c800d00b6 0x3602c805509fa)) (q (w 0x1134351403b8076 0x17c06d403f8d36 0x156006813c8083 0x80a02cc00d06cd) (w 0xc9c00b405b801a 0x1de256801680d3 0x97203ec4ab002d 0x34194408b801a))) (q (q (w 0x26e00680a6811f 0x130204fc48f002d 0xc8c00b40a7801a 0x30623b832c8167) (w 0x5a061c32b002d 0x3415040cf890a 0x3de241801681cb 0x1b5207cc00d04b1)) (q (w 0x11dc2de411b88ee 0x3ee00680fa823b 0x5a08fc84f002d 0x3443940c98192) (w 0x49e00683868243 0x82a095c00d0781 0x341ed412f88ee 0x4de00686bc8267)))))) (q (q (q (q (q (w 0x209dc47710ad 0xbc00b4001801a 0x3b600680ec805f 0x6a209ec00d0989) (w 0x34078413f801a 0xce006803281e3 0x4205bc477016d 0x11dc0694011801a)) (q (w 0x5e018801681a7 0x5c2018c00d02b5 0x340b44147801a 0x53e00688748293) (w 0x3623b800d01a9 0x165a03ac0750cf5 0x54e01d80d58492 0x1520adc10b0f8d))) (q (q (w 0x18cc26a86e7005a 0x3143ad40558c06 0x18242278614818b 0x141c228801882bb) (w 0x5c61d9809a82d3 0xea0b9c3d30c19 0x3a403041758896 0xb6c02d417781de)) (q (w 0x5e622685f880b7 0xea0bfc21b0075 0x1cf40a4418d8f42 0x3c406a81e10c4a) (w 0x5a4095861a8293 0x26140b281490d46 0x42c08881a70336 0xefc1d9843b0226)))) (q (q (q (w 0x5961d980f08293 0x78405c81491161 0x1f408987390876 0x136c0fe80fe8293) (w 0x24303898902ce 0x19443238013001e 0x7841df81490c7a 0x58c0b3804e8013)) (q (w 0x26421d800909e6 0x7f426b803a8013 0x3e00984a30c8e 0x3f4004813b02a5) (w 0x115c00340138012 0x11b40cd86b500fe 0x1ce421080131162 0x10ec08981e1001e))) (q (q (w 0x3e004813b01aa 0x11bc16d84cd000d 0x2fc1ca40138476 0xa6c009803a809f) (w 0x13cc406879502c6 0x4ec06a843b001e 0x39431e400f8012 0x4e1d983bf0e72)) (q (w 0x9f419b804f1249 0x44c009880d023a 0x58c21d88b10456 0x3c097856f05ea) (w 0x24c3ac40138012 0x784009861b0c06 0x4bc115813b01aa 0xea004c009001e))))) (q (q (q (q (w 0x1054053400f8f1a 0x1fe0b4803a8027 0x11ca07fc4391411 0x19ec04782f50992) (w 0x190c34380ff0b6a 0x113c00383690476 0x129c2fb40ff8d2a 0x76c039862903ea)) (q (w 0x3fc0c385070116 0x3fe0ed80730c52 0x236c1c183431101 0x1c07f85770712) (w 0x76c11d86430d0e 0x24e207fc695089e 0xbd404740a98152 0x4be109815c823b))) (q (q (w 0x83209dc1ef0a9d 0xea0a4c2f50f4e 0x6ec2a24153888a 0x58e07780eb0c1a) (w 0x64e05e871d0c65 0x1a2a0cac4450d15 0x1d3401d819b89a6 0x454089810f033b)) (q (w 0x66c3a641a7832a 0x66e08a8113021e 0x196401d844f0d15 0x66c0d3868d006e) (w 0x66e01c8610806f 0x12f201bc7bb006e 0x44c35d81db08aa 0x26a0d3c115021e)))) (q (q (q (w 0x45404c807d04c2 0xdc33c8113021e 0x1a4407887488353 0x1640d384a3095e) (w 0x44c08781150352 0x1cc41d980370cf2 0x44c08a80bb0c22 0x1cc41fe83ff09de)) (q (w 0x1aec226868a80b3 0x2ee08a810f0226 0x16404c84d10076 0x45408781130946) (w 0x43c02c819c834f 0x1a3202cc1150226 0x9841dd4195832a 0xbd40878113022a))) (q (q (w 0xff41fd819508da 0xde01b86790d22 0xda05dc0bb00b1 0x69c02c80bb095e) (w 0x4cc00c40378336 0x7dc1b5827880b3 0x258c1b680008177 0x9444f387350816)) (q (w 0x4c4033802300ae 0x12bc06981668003 0x16b40a880010d76 0x41c0848105130e) (w 0xb6c03381310702 0xe7c04182730046 0x8e092805a8003 0xd3a02dc00f0031))))))) (q (q (q (q (q (q (w 0x2f430140d393ae 0x1ec401d40bd8326 0xdc1a1814c821f 0x45614382ec8227) (w 0xdc1398321011a 0xdc139855e8263 0x259401483ce8267 0x4cc03880e90162)) (q (w 0x2cc04641338106 0x32046c03704e6 0x4cc18381518896 0x23604682db0096) (w 0x4c2099c0831025 0x4c61ac836101ae 0x1b401581550229 0x25409880b90266))) (q (q (w 0x1da046c08d063e 0xfac19a81158182 0x4c604680af0106 0x20c09883330229) (w 0x8a08ac08d015e 0x2bc03c41318896 0x4c618381308267 0x12c4139818b128d)) (q (w 0x2bc08a80d70262 0x236041808d0156 0x10c01b82730b45 0x35e4e8834c8087) (w 0xd3208ac1fb02f9 0xdb418f8095051a 0x52098c56d0266 0x6409887d1026e)))) (q (q (q (w 0x45416d804b0bbe 0x20c055856d0202 0x4cc2b6836d023a 0x275c2518030802b) (w 0xb6c02582f5011e 0x23a018c027024a 0x40617a830b0276 0xbca06bc4a301ad)) (q (w 0x10c00c4115858e 0x23416d804b0062 0x2bc00a80670146 0x25406b8188802b) (w 0xb6c1c08133063e 0x23405580150146 0x1c42018c083015e 0x2ac0418015058e))) (q (q (w 0x4541468031011a 0x2ac00a83810e22 0x56046808305b6 0xc7c04a89d1069d) (w 0xccc00388848063 0xb6c06080b7073e 0x44c19980068087 0x10a033c27305b6)) (q (w 0xb3c44240438236 0x19c021809f09da 0x20c1cf808d0d0a 0xb6c025815280cf) (w 0x2cc3eb860c813f 0x19f404f867f0226 0x17cc139809506b6 0x19c26e8015011a))))) (q (q (q (q (w 0x20c1a080b10062 0x542f9862503ea 0x2a2018c08d0ae6 0x23401880b9058e) (w 0x34c05c4031802a 0x54046831f012a 0x4dc45a801880cf 0x2594014814d0202)) (q (w 0x12c1b180b90162 0x54046808305b6 0x18e402d409f8062 0x133c059846b01fa) (w 0x53419983370946 0x12c05880290226 0x54041827305b6 0x27c0f9806106c6))) (q (q (w 0xb1c14c405b802a 0x21fc05c409f80b6 0x16c2b485e9013e 0x16e0188015063e) (w 0x177c39a818f0031 0x12c29c829902d6 0x2b400a808305b6 0x19a04fc05b058e)) (q (w 0xca051c09f0946 0xbd404c80fd0086 0xb6c02582f100ce 0x2c4015806d0062) (w 0x76c04f8083002a 0x3a018c05b0146 0x6d400c80670946 0xa404682db0096)))) (q (q (q (w 0x20c00a80b100da 0x243c0ba400f81fa 0x2cc07e800f0f4a 0xac04682db0096) (w 0x3e04180150162 0x3c060809900cd 0xc404180e101d6 0x3f4257810e801f)) (q (w 0xb6c0258069058e 0x3e00780ad0106 0x24ec2d6800500fd 0x3c05082c70bbe) (w 0x20c13982db0096 0x3c13988e4801f 0x2341d68001006e 0x3c1794001801e))) (q (q (w 0x1f82007c00101b2 0x41408486e300fe 0x3c01585df020e 0xb6c0258001019a) (w 0x236a000c08304e6 0xdc1a1400f806e 0x6601b8116802b 0x632014c0370205)) (q (w 0x183401c85cd0346 0xe402c867c8057 0x19ec0cc87448063 0x87c07d844d0436) (w 0x742f9867d0012 0xa7405840338062 0x102400581f10eb6 0x1c43a2818302ae)))))) (q (q (q (q (q (w 0x39c019817f006f 0x1834018801d0072 0x5fa019c02b0b9a 0xc4021c0390e8a) (w 0x1662e6860d0056 0x1cc4f181990269 0x1fec0f3405b803a 0x11436f811900b6)) (q (w 0x55c00181f11342 0x742f9803900b2 0x116015860d0062 0x99c022815f0085) (w 0x173401580310066 0x173401d402b8c1a 0x1114018c60d0072 0xce33e802b0cfe))) (q (q (w 0x9ac136883702cd 0xea021c6050122 0xe422780458122 0x11202cc6450c0a) (w 0x191422680590096 0xc0a021c0430c82 0x193a022c26b04d2 0x17ac022836b094e)) (q (w 0x12cc31b40458086 0x18ec02185eb008a 0xdbc181404581d2 0x12cc31b80450ad6) (w 0x10c2f5826b04d2 0x129c2f540458c9e 0x185a021c0450086 0x159c30d8613118e)))) (q (q (q (w 0x11601c860d0bce 0x185a02cc16f02e9 0x58c02540678072 0x1cc0738a0f0c36) (w 0x3bc01c860d0072 0x162417c835c80d3 0x183407580e10a8a 0xe4034861d01de)) (q (w 0x129402240698096 0x1a425780ef01ce 0x8340764045803a 0x12c16d80eb01de) (w 0x7401c80b900d2 0xd42022c0e7008a 0x4a44d74069812a 0x179c02f890b0082))) (q (q (w 0x165c37680d50072 0x8142a24041808a 0x18341a880950082 0x12c01c8613051e) (w 0x187405e85be8083 0x36c2e889ae80bf 0x1bb401c80d50bce 0xa3c03480450b2e)) (q (w 0x1a601c804b0c26 0xe406a84a70bcd 0xefc02f406d808a 0x17e02280390766) (w 0x186c02f82e10ded 0x1ac032871300da 0x104071806900ae 0xa3c2cb86ed0a0e))))) (q (q (q (q (w 0x11401c804b0c26 0x186c01e80488083 0x1b402285970072 0x104033861301d2) (w 0x10403381730072 0x179a01ec0390096 0x11406a80390966 0xe40c882d08083)) (q (w 0x10403c803d094e 0x11406a80390bce 0x35401c85e700ee 0xe42f384b1008a) (w 0x4fc01cc04501aa 0x10601c803a807b 0xe40f240458476 0x12e22a80408093))) (q (q (w 0x15e01c82d90075 0x30c06581650755 0x1f433f86a90cde 0xeac1df805f8132) (w 0xba032c0c30196 0x112c044873f0102 0x8bc271803b0912 0x18b403286ab12b2)) (q (w 0x30c06583ab0766 0xbe01c807d0c2e 0x26401780ef00bd 0xee4a283ce805f) (w 0x1a7c25881270d2d 0xba02fc039005e 0xea032c03902a2 0x2c39f8071012a)))) (q (q (q (w 0x185c0dc80650196 0x102005c039005e 0x17c2fd403b83b6 0x15c017400b8016) (w 0x4f2005c00b0112 0xe40a1402f83ea 0x17e01c808a80af 0x1d62032c03901f1)) (q (w 0x10c13b40678072 0x1a601c85208087 0x9e2036c0390521 0xe4141407f8072) (w 0x4601c80108103 0x32041c039028d 0xe405d400d8072 0xe601c80588117))) (q (q (w 0x12202cc0890081 0x1024043408d836e 0x1560f080548123 0x3344a180010761) (w 0x42c09a4001858e 0x28e2228040813f 0x18ac30a87ef0d45 0x102054c6a50bf2)) (q (w 0x56c3cd40ab93f6 0x2be14d8040815b 0x17a058c01308e5 0x5ec2cd40b3830e) (w 0x113c0ac864a8177 0x27c1e740c1888a 0x20a4114409f82ae 0x8bc03340c38da6)))))))) (q (q (q (q (q (q (q (w 0x34e1e783c8819b 0xf2206ac44d0081 0x12944ef40d7834a 0x15e41b886a307ae) (w 0x53c2aa40d981ce 0x432e80d901d6 0x236046800481b7 0x68434f834b0aa9)) (q (w 0x1743b040ed8346 0x1760ab815f02c2 0x76c03989e3004a 0x26425180ed001a) (w 0x9606d80d9003a 0x1b434f85ab08e5 0x9435180ed0d2a 0x1a8c0fc801301b2))) (q (q (w 0x742fc80e70af2 0x4e25780d9004a 0x17e4073887f0af1 0x1ac42d40f9803a) (w 0xeac48085ad025a 0x19b406d80f9063e 0x1ae06c81710026 0x15440a0801f0805)) (q (w 0x216408c8068803f 0x1a7c32e801f08de 0x1a54076806d007a 0x364009866d00d6) (w 0x39c2bc80250d46 0x122009c01d0bf2 0x15e40fc866d012e 0x6dc00e85f901ce)))) (q (q (q (w 0x94351807d000a 0x1e32009c01301fa 0xf2414d80410946 0x3842cc401f8026) (w 0xf624584be804b 0x1041e484af0f19 0x17e404b866d0026 0x1260738579003a)) (q (w 0x19b402480fd00f9 0x15e400e85f9012e 0x7e4046404981ce 0x14cc1fa804080d3) (w 0xaa404740438086 0x1f8409c80a70086 0x4c1e48489101a 0x124034837103f2))) (q (q (w 0x39c2bc801f0d46 0xed4344801d0bf2 0x1a941d98017076e 0x7e425f80250772) (w 0x15e400f86a306e2 0x26c00e85f901ce 0x15e400f86a306e2 0x1f5c30a401381ce)) (q (w 0x1a8c0fc80490026 0x17e40738579003e 0x61c0584013803a 0x1a7c04782f500be) (w 0x3f4009862b00fe 0x7e4ed8040802f 0xf22012c10d0081 0x12bc16840438302))))) (q (q (q (q (w 0xdac25780788093 0x17e0cb805e80d7 0x183203fc0a30c55 0xf3a046c61b01e2) (w 0x1aa2037c06f025a 0x10204dc6a3088a 0x3542fc40a38d32 0x5e42fb40a78bee)) (q (w 0x5600a82f08163 0x27ea06ac16d0791 0x4ac0094085810a 0x51403d40318062) (w 0x17e447681690346 0x4c33e40d9803a 0xbcc47c88f08027 0xc2c031807a81b7))) (q (q (w 0x2361d9808c80c7 0xf22076c1a30295 0x1bc29c40f18e5e 0x1114005800101f3) (w 0x4c020844b0dd2 0x275c04740fb81fa 0x3f407d8058811f 0x186c463861280b3)) (q (w 0x39c0ed80310ace 0x3ec50a804081f7 0x26402c816703b6 0x6d2019c03300b2) (w 0x3ee1e4805980e2 0x1ea080c1a30e89 0x1ee00e81a300e2 0x2440808001013d)))) (q (q (q (w 0x340b481a300e2 0xcc0048013003a 0x10404b80688123 0xcc03985670c36) (w 0x100c08081690062 0x24048807d00f2 0xc607380330026 0x14c056896f084d)) (q (w 0x2aa029c1a300e2 0xc02e40918062 0x164080805300b6 0xc404881690346) (w 0x4c01980e701c2 0x1e2018c0450007 0x26c4034807d012e 0x1cc01880fd13b6))) (q (q (w 0xc00880e70066 0x7cc01b812e8007 0x48c00c82390ec2 0x5a40d180870232) (w 0x7407381670082 0xcc00480030026 0xc05a80408023 0x66417a808e8033)) (q (w 0x44080807b095e 0x5a40d180e7016a 0xc01980130032 0x283412f82ea8063) (w 0x5241ae403785fe 0xc417f858f006e 0x6422781690346 0x4407380eb01c2)))))) (q (q (q (q (q (w 0xcc0098003016a 0x912001c0330056 0x116c01483eb0842 0x68c1e44011860e) (w 0xa60c283c88033 0xf22015c0710791 0x23c41e440318f82 0xde4a483c88067)) (q (w 0xf22029c73f0791 0x243c1e440598b0a 0x1a615e83c880bb 0xf22023c0470791) (w 0xb41e44071852e 0x15602a83c8805b 0xf22039c5df0791 0x216c1e44079818a))) (q (q (w 0x21e04383c880f7 0xf22031c0630791 0x3e41e4408f8202 0x1be03783c88123) (w 0xf2204bc0db0791 0x30c1e4409f81da 0x30e09585e6815b 0x316009801d0006)) (q (w 0x2e402d80d90bfd 0x3ec0478019013e 0x2c422884af0e0a 0x17cc16d80c511da) (w 0x7400180e701c2 0x222406140198026 0x7400180190026 0x304323400381de)))) (q (q (q (w 0x6650180a68027 0x14a00ec97f0171 0x1f5c0568095017e 0x23e001820680b7) (w 0x27e0fb813d0b41 0x482031c0d700c5 0x259403c40a7830e 0x19e05e806680f3)) (q (w 0x1662056c0cb00a5 0xea058c579005e 0x1fc31640bd81fa 0x19f203fc0fd0006) (w 0x1e2045c4450116 0x404840bf81ba 0x26c07e808b0016 0x2f404484af0172))) (q (q (w 0x38c05d408b83c2 0x2ea04dc579005e 0x15ec048802f00f2 0x3a404d84450016) (w 0x2f40f084af0116 0x34086808900fe 0x3f401c80bd0946 0x72017c0990017)) (q (w 0x2c4fe841700fa 0x7844ed86170c06 0x940b380030536 0x184a00ec00b0c1a) (w 0x21430d816700da 0x185c005802f03c2 0x37c0cf401d803a 0x17c2aa8065045a))))) (q (q (q (q (w 0x276c50a84db03ee 0xc00e803b0d32 0x740058166803b 0x6f408880508017) (w 0x258406480df01a2 0x2a00ec3c7018e 0x1ec029400b805e 0xc05140258056)) (q (w 0xbc01680f2805f 0x18ac34c80210006 0x1bc03940218006 0xb6015800111d6) (w 0xbe0ab80a70085 0xac01685670002 0x2400689ad02ba 0x16a01cc0210016))) (q (q (w 0xee01581f70372 0x3f4010803f0476 0x21a028c00d0072 0xe40058009131a) (w 0x7dc059802103ee 0x2fc2cf405b8042 0x1842bf813d005e 0xbac01584af005a)) (q (w 0x784001805100b6 0xe4010800b0012 0xe8c038402f801a 0x3d40198097006a) (w 0xac03184030062 0x2c00481e10006 0xd4046801a806b 0x1407b80cf003a)))) (q (q (q (w 0x59c010861b0102 0x2c017807d0172 0xddc08f401b83c2 0xa448a805d002a) (w 0xdc20180430062 0x59c00481e10056 0x12004c00b00fa 0xbc02081e1003a)) (q (w 0x67c1168056802b 0x6c00a801f0082 0x59c004823b0042 0x240224015805e) (w 0x54042802f02ce 0x56047800983c2 0x24010897b13f9 0x5405a8005036e))) (q (q (w 0x5c0b34005803e 0x1a8c03586a31006 0x143c684510f3e 0x2c200ac0090006) (w 0x114430a80e901c6 0x540048021000a 0x92004c0af000b 0x84c3eb8119012a)) (q (w 0x26411d89ad0f1a 0x2dc0074015800a 0x540fa85790706 0x113400386470132) (w 0x1d0c07f823b08a6 0x24002800b0006 0x1c2518004800f 0xfa003c0ab000b))))))) (q (q (q (q (w 0x1d0c002845d0fde 0x1172004c9ad0006 0xc3a1800511c6 0x9c069400f935a) (w 0x3c402e88ff13f2 0x7541dc80e505ea 0xac0fa857901ba 0x1d0c00581e1001e)) (q (w 0x1e34002845d0006 0x13c02940158476 0xcc026852e802f 0x294050809d00d2) (w 0x542268577002e 0x8bc00781f50056 0x1d0c3c689ad0476 0xc003845d00ea))) (q (q (w 0x3e002800b03c2 0x4c00280110011 0x2c00780070476 0x2600480068017) (w 0x26004800b0131 0x24c30680490079 0x140f0861d0c36 0x1ac2005c0030012)) (q (w 0xbaa007c2ff0076 0x238c0fb87e7005a 0x2400289fb001e 0x3e0058021000e) (w 0x1a9435188030199 0x84005800f08a2 0x2e00380050006 0x2e00581670011)))) (q (q (q (w 0x19a007c4510151 0x180c30d809301c6 0x2c001800503c2 0x1ac4071809e8023) (w 0x2c00180050c66 0x1402a40138022 0x5dc47140158006 0x7840088013002a)) (q (w 0xc0f0800f0016 0x242518005000e 0x16405688708007 0x601b802b0002) (w 0x2002c003008d 0x17da000c00501aa 0x1600080030096 0x8c00280031405))) (q (q (w 0x2002c0010f1a 0xc50185f90106 0x32000c0050962 0x32002c0010476) (w 0x600080031112 0x600084b10009 0x403b80030031 0xc00081668007)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h79 h80 h93 h95 h109 h111 h117 h123 h125 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2396493 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1425,Z2594,Z4049⟩,⟨(R u65 Z446 65),(R u98 Z1736 98),(R u123 Z2941 123),Z4138⟩,⟨(R u82 (R u65 Z866 65) 82),Z2040,(R u63 Z3239 63),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2258,Z3939,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1469 u157 157),Z2690,Z4067⟩,⟨(R u79 Z543 79),Z1791,(R u127 (R u123 Z3045 123) 127),(R Z4159 u117 117)⟩,⟨Z949,(R u109 Z2091 109),Z3317,Z949⟩,⟨Z1216,(R u109 Z2309 109),Z3960,Z1216⟩⟩,⟨⟨(R u65 Z227 65),Z1545,(R Z2802 u117 117),Z4091⟩,⟨Z624,Z1852,(R (R Z3096 u59 59) u188 188),Z624⟩,⟨(R u82 Z1000 82),Z2170,Z3900,(R u82 Z1000 82)⟩,⟨(R Z1286 u93 93),(R u109 Z2359 109),Z4012,(R Z1286 u93 93)⟩⟩,⟨⟨(R u79 Z335 79),(R u80 Z1644 80),(R Z2883 u184 184),Z4111⟩,⟨(R u80 (R u79 Z806 79) 80),(R Z1984 u167 167),(R Z3199 u190 190),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u82 Z1109 82),Z2211,Z3921,(R u82 Z1109 82)⟩,⟨Z1341,(R (R Z2461 u16 16) u176 176),Z4031,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1429,(R (R Z2620 u59 59) u179 179),(R Z4053 u93 93)⟩,⟨(R u65 Z452 65),(R u98 Z1742 98),Z2965,(R Z4143 u117 117)⟩,⟨(R u82 Z903 82),Z2046,(R u63 Z3246 63),(R u82 Z903 82)⟩,⟨Z1185,Z2265,(R Z3945 u93 93),Z1185⟩⟩,⟨⟨(R u65 Z128 65),(R Z1473 u157 157),Z2704,Z4073⟩,⟨(R u79 Z551 79),(R u34 Z1811 34),(R u127 (R u123 Z3055 123) 127),Z4163⟩,⟨Z960,(R u109 Z2103 109),Z3496,Z960⟩,⟨Z1224,(R (R u109 Z2324 109) u111 111),(R Z3986 u93 93),Z1224⟩⟩,⟨⟨(R u65 Z237 65),(R u63 Z1560 63),(R u63 Z2814 63),Z4095⟩,⟨(R u109 Z651 109),(R Z1901 u117 117),(R u123 Z3105 123),(R u109 Z651 109)⟩,⟨(R u82 Z1011 82),Z2188,Z3905,(R u82 Z1011 82)⟩,⟨(R u18 Z1303 18),Z2367,(R Z4018 u93 93),(R u18 Z1303 18)⟩⟩,⟨⟨Z342,(R u34 (R u1 Z1663 1) 34),Z2901,Z4117⟩,⟨(R u80 (R u79 Z810 79) 80),Z1997,Z3221,(R u80 (R u79 Z810 79) 80)⟩,⟨(R u82 Z1120 82),Z2223,Z3925,(R u82 Z1120 82)⟩,⟨(R (R Z1367 u59 59) u155 155),(R u80 Z2479 80),Z4035,(R (R Z1367 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1436,(R u123 Z2640 123),(R Z4058 u93 93)⟩,⟨(R Z510 u66 66),Z1769,Z2995,Z4150⟩,⟨(R u82 Z910 82),Z2053,(R u63 Z3267 63),(R u82 Z910 82)⟩,⟨Z1192,Z2269,Z3950,Z1192⟩⟩,⟨⟨Z172,Z1510,(R Z2724 u181 181),Z4077⟩,⟨Z562,(R u98 Z1829 98),(R u127 (R u123 Z3062 123) 127),Z4167⟩,⟨Z965,(R u34 Z2125 34),Z3756,Z965⟩,⟨Z1229,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3996,Z1229⟩⟩,⟨⟨(R Z296 u66 66),(R u63 Z1571 63),(R u63 Z2821 63),Z4100⟩,⟨Z722,(R u98 Z1938 98),(R u63 Z3125 63),Z722⟩,⟨Z1038,(R (R Z2195 u59 59) u171 171),Z3911,Z1038⟩,⟨(R u82 Z1323 82),(R u63 Z2388 63),Z4022,(R u82 Z1323 82)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 (R u65 Z1692 65) 98),(R (R Z2909 u119 119) u128 128),Z4121⟩,⟨(R u80 Z815 80),(R (R Z2009 u111 111) u119 119),(R (R Z3226 u125 125) u128 128),(R u80 Z815 80)⟩,⟨Z1132,Z2242,Z3929,Z1132⟩,⟨(R Z1388 u95 95),Z2538,Z4039,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1442,Z2670,(R Z4062 u93 93)⟩,⟨Z528,Z1780,Z3004,Z4155⟩,⟨Z917,Z2059,(R u63 Z3271 63),Z917⟩,⟨Z1210,Z2273,(R Z3956 u117 117),Z1210⟩⟩,⟨⟨(R Z191 u66 66),Z1539,Z2793,Z4082⟩,⟨(R u80 Z608 80),(R u98 Z1839 98),Z3083,(R u80 Z608 80)⟩,⟨Z970,(R u98 Z2154 98),Z3866,Z970⟩,⟨Z1248,Z2345,Z4006,Z1248⟩⟩,⟨⟨Z310,(R (R Z1629 u16 16) u160 160),Z2859,Z4107⟩,⟨(R u79 Z761 79),(R u98 Z1950 98),(R u63 Z3137 63),(R u79 Z761 79)⟩,⟨(R (R Z1075 u93 93) u117 117),Z2200,Z3915,(R (R Z1075 u93 93) u117 117)⟩,⟨(R u82 Z1331 82),(R (R Z2457 u16 16) u176 176),Z4027,(R u82 Z1331 82)⟩⟩,⟨⟨(R u80 Z399 80),(R u98 Z1730 98),(R (R Z2933 u59 59) u185 185),Z4134⟩,⟨(R u18 (R u1 Z838 1) 18),Z2020,(R u63 Z3234 63),(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1155 u151 151),Z2254,(R Z3935 u117 117),(R Z1155 u151 151)⟩,⟨Z1404,(R u98 (R u82 Z2577 82) 98),(R Z4045 u117 117),Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1426,(R (R Z2615 u59 59) u179 179),(R Z4050 u93 93)⟩,⟨(R u65 Z447 65),(R u98 Z1737 98),(R u123 Z2942 123),Z4139⟩,⟨(R u18 (R Z900 u2 2) 18),Z2042,(R u63 Z3240 63),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2259,Z3942,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1470 u157 157),Z2691,Z4068⟩,⟨(R u79 Z544 79),Z1795,(R u127 (R u123 Z3049 123) 127),(R Z4160 u117 117)⟩,⟨Z950,(R u109 Z2096 109),Z3318,Z950⟩,⟨Z1217,(R u109 Z2311 109),Z3982,Z1217⟩⟩,⟨⟨(R u65 Z231 65),(R Z1547 u93 93),(R Z2804 u117 117),Z4092⟩,⟨Z626,(R u109 Z1880 109),(R u123 Z3099 123),Z626⟩,⟨(R u82 Z1007 82),Z2177,Z3901,(R u82 Z1007 82)⟩,⟨(R Z1287 u93 93),(R u109 Z2361 109),Z4014,(R Z1287 u93 93)⟩⟩,⟨⟨Z336,(R u80 Z1646 80),(R Z2884 u184 184),Z4112⟩,⟨(R u80 (R u79 Z807 79) 80),Z1985,(R Z3200 u190 190),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u82 Z1113 82),(R u123 Z2212 123),Z3922,(R u82 Z1113 82)⟩,⟨(R (R Z1363 u59 59) u155 155),Z2472,Z4032,(R (R Z1363 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1430,(R u123 Z2628 123),(R Z4054 u93 93)⟩,⟨Z455,(R u98 (R Z1745 u66 66) 98),Z2966,(R Z4144 u117 117)⟩,⟨(R u82 Z906 82),Z2047,(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u82 Z906 82)⟩,⟨Z1188,Z2266,Z3946,Z1188⟩⟩,⟨⟨(R u65 Z129 65),Z1500,Z2713,(R Z4074 u117 117)⟩,⟨(R u79 Z555 79),(R u98 Z1826 98),(R u127 (R u123 Z3056 123) 127),Z4164⟩,⟨Z961,(R u109 Z2109 109),Z3632,Z961⟩,⟨Z1226,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3988,Z1226⟩⟩,⟨⟨(R u65 Z238 65),(R u63 Z1562 63),(R u63 Z2815 63),Z4096⟩,⟨(R u109 (R u79 Z657 79) 109),(R u98 Z1932 98),(R u123 Z3106 123),(R u109 (R u79 Z657 79) 109)⟩,⟨(R u82 Z1012 82),(R (R Z2191 u59 59) u171 171),Z3906,(R u82 Z1012 82)⟩,⟨(R u82 Z1316 82),Z2369,Z4019,(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z343 79),(R u34 (R u1 Z1668 1) 34),Z2904,Z4118⟩,⟨(R u80 (R u79 Z811 79) 80),(R (R Z2005 u111 111) u119 119),Z3223,(R u80 (R u79 Z811 79) 80)⟩,⟨(R u82 Z1121 82),Z2229,Z3926,(R u82 Z1121 82)⟩,⟨(R u123 Z1376 123),(R (R Z2482 u111 111) u128 128),Z4036,(R u123 Z1376 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1438,(R Z2643 u119 119),(R Z4059 u93 93)⟩,⟨(R Z511 u66 66),Z1777,Z2997,Z4152⟩,⟨(R u82 Z912 82),Z2054,(R u63 Z3268 63),(R u82 Z912 82)⟩,⟨Z1196,Z2270,Z3952,Z1196⟩⟩,⟨⟨Z175,Z1512,(R Z2726 u181 181),Z4078⟩,⟨Z565,(R u98 Z1836 98),(R u127 (R u123 Z3063 123) 127),Z565⟩,⟨Z966,(R u98 Z2145 98),Z3799,Z966⟩,⟨Z1231,Z2329,Z3999,Z1231⟩⟩,⟨⟨(R Z298 u66 66),Z1606,(R u63 Z2823 63),Z4102⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1942 98),(R u63 Z3126 63),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1052,(R (R Z2196 u59 59) u171 171),Z3912,Z1052⟩,⟨(R u82 Z1325 82),(R u63 Z2390 63),Z4023,(R u82 Z1325 82)⟩⟩,⟨⟨Z349,(R u98 (R u65 Z1694 65) 98),(R (R Z2910 u119 119) u128 128),Z4122⟩,⟨(R u80 Z822 80),(R (R Z2010 u111 111) u119 119),(R (R Z3227 u125 125) u128 128),(R u80 Z822 80)⟩,⟨(R Z1151 u151 151),Z2250,Z3931,(R Z1151 u151 151)⟩,⟨Z1394,(R Z2539 u117 117),Z4041,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1443,Z2678,(R Z4063 u93 93)⟩,⟨Z532,Z1781,Z3010,Z4156⟩,⟨Z935,Z2060,(R u63 Z3272 63),Z935⟩,⟨Z1212,Z2274,Z3957,Z1212⟩⟩,⟨⟨(R Z193 u66 66),Z1540,Z2794,Z4085⟩,⟨(R u80 Z610 80),(R u98 Z1840 98),(R (R Z3092 u59 59) u188 188),(R u80 Z610 80)⟩,⟨(R u82 Z997 82),(R u98 Z2157 98),Z3895,(R u82 Z997 82)⟩,⟨Z1264,(R u109 Z2356 109),(R Z4007 u117 117),Z1264⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1630 u16 16) u160 160),Z2869,Z4108⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1958,(R u63 Z3139 63),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u18 Z1087 18),(R u123 Z2204 123),Z3916,(R u18 Z1087 18)⟩,⟨(R u82 Z1332 82),(R (R Z2458 u16 16) u176 176),Z4028,(R u82 Z1332 82)⟩⟩,⟨⟨Z402,(R u98 Z1731 98),(R (R Z2934 u59 59) u185 185),Z4135⟩,⟨(R u82 (R u65 Z859 65) 82),Z2021,(R u63 Z3235 63),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1161,Z2255,Z3936,Z1161⟩,⟨Z1413,(R u98 (R u82 Z2583 82) 98),Z4046,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1427,(R (R Z2616 u59 59) u179 179),(R Z4051 u93 93)⟩,⟨(R u65 Z449 65),(R u98 Z1739 98),(R u123 Z2954 123),Z4140⟩,⟨(R u82 Z901 82),Z2043,(R u63 Z3244 63),(R u82 Z901 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2261,Z3943,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1471 u157 157),Z2692,Z4070⟩,⟨(R u79 Z545 79),Z1796,(R u127 (R u123 Z3050 123) 127),(R Z4161 u117 117)⟩,⟨Z951,(R u109 Z2097 109),Z3328,Z951⟩,⟨Z1218,(R u109 Z2320 109),Z3984,Z1218⟩⟩,⟨⟨(R u65 Z232 65),(R Z1551 u93 93),(R u63 Z2808 63),(R Z4093 u117 117)⟩,⟨(R u79 Z646 79),(R u109 Z1887 109),(R u123 Z3100 123),(R u79 Z646 79)⟩,⟨(R u82 Z1008 82),Z2181,(R Z3902 u93 93),(R u82 Z1008 82)⟩,⟨Z1288,(R u109 Z2363 109),Z4016,Z1288⟩⟩,⟨⟨(R u79 Z340 79),(R u80 Z1649 80),Z2897,Z4113⟩,⟨(R u80 (R u79 Z808 79) 80),Z1988,(R Z3201 u190 190),(R u80 (R u79 Z808 79) 80)⟩,⟨(R u82 Z1114 82),(R u123 Z2216 123),Z3923,(R u82 Z1114 82)⟩,⟨(R (R Z1364 u59 59) u155 155),(R u80 Z2474 80),Z4033,(R (R Z1364 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1432,(R u123 Z2629 123),(R Z4056 u93 93)⟩,⟨(R Z506 u66 66),Z1746,Z2991,Z4146⟩,⟨(R u82 Z907 82),Z2051,(R u63 Z3265 63),(R u82 Z907 82)⟩,⟨Z1190,Z2267,Z3948,Z1190⟩⟩,⟨⟨(R u65 Z130 65),Z1503,(R Z2721 u181 181),Z4075⟩,⟨(R u79 Z556 79),(R u98 Z1827 98),(R u127 (R u123 Z3057 123) 127),Z4165⟩,⟨Z962,Z2114,Z3639,Z962⟩,⟨Z1227,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3992,Z1227⟩⟩,⟨⟨(R u65 Z239 65),(R u63 Z1566 63),(R u63 Z2817 63),Z4098⟩,⟨(R u109 (R u79 Z659 79) 109),(R u98 Z1936 98),Z3111,(R u109 (R u79 Z659 79) 109)⟩,⟨Z1021,(R Z2192 u171 171),Z3907,Z1021⟩,⟨(R u82 Z1319 82),Z2371,Z4020,(R u82 Z1319 82)⟩⟩,⟨⟨(R u79 Z344 79),(R u34 (R u1 Z1669 1) 34),(R (R Z2906 u119 119) u128 128),(R Z4119 u117 117)⟩,⟨(R u80 (R u79 Z812 79) 80),(R Z2006 u111 111),(R (R Z3224 u125 125) u128 128),(R u80 (R u79 Z812 79) 80)⟩,⟨Z1126,Z2230,Z3927,Z1126⟩,⟨(R u123 Z1377 123),Z2499,Z4037,(R u123 Z1377 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1439,Z2647,(R (R Z4060 u93 93) u117 117)⟩,⟨Z512,Z1778,Z2998,(R Z4153 u117 117)⟩,⟨(R u82 Z914 82),Z2056,(R u63 Z3269 63),(R u82 Z914 82)⟩,⟨Z1199,Z2271,Z3954,Z1199⟩⟩,⟨⟨(R Z188 u66 66),Z1516,Z2753,Z4080⟩,⟨Z575,(R u98 Z1837 98),(R u123 Z3068 123),Z575⟩,⟨Z967,(R u98 Z2148 98),Z3842,Z967⟩,⟨Z1234,Z2342,Z4000,Z1234⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1627 u16 16) u160 160),(R u63 Z2824 63),Z4103⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1943 98),(R u63 Z3128 63),(R u80 (R u79 Z752 79) 80)⟩,⟨(R (R Z1071 u93 93) u117 117),Z2198,(R Z3913 u117 117),(R (R Z1071 u93 93) u117 117)⟩,⟨(R u82 Z1328 82),(R u63 Z2399 63),Z4025,(R u82 Z1328 82)⟩⟩,⟨⟨(R u80 Z387 80),(R u98 (R u65 Z1695 65) 98),(R Z2911 u128 128),Z4123⟩,⟨(R u80 Z829 80),Z2011,(R Z3228 u125 125),(R u80 Z829 80)⟩,⟨(R Z1153 u151 151),Z2252,Z3933,(R Z1153 u151 151)⟩,⟨Z1400,(R u34 (R u18 Z2557 18) 34),Z4043,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1444,Z2679,(R Z4064 u93 93)⟩,⟨(R u79 Z539 79),Z1789,Z3013,Z4157⟩,⟨Z937,Z2063,(R u63 Z3273 63),Z937⟩,⟨Z1213,Z2275,Z3958,Z1213⟩⟩,⟨⟨Z194,Z1541,Z2795,Z4086⟩,⟨Z615,(R u98 Z1841 98),(R (R Z3093 u59 59) u188 188),Z615⟩,⟨(R u82 Z998 82),(R u98 Z2160 98),Z3896,(R u82 Z998 82)⟩,⟨(R Z1282 u93 93),(R u109 Z2357 109),(R Z4008 u117 117),(R Z1282 u93 93)⟩⟩,⟨⟨Z333,(R (R Z1631 u16 16) u160 160),(R Z2880 u184 184),(R Z4109 u117 117)⟩,⟨(R u80 (R u79 Z804 79) 80),(R Z1982 u167 167),Z3177,(R u80 (R u79 Z804 79) 80)⟩,⟨(R u82 Z1103 82),Z2205,Z3917,(R u82 Z1103 82)⟩,⟨(R u82 Z1334 82),(R (R Z2459 u16 16) u176 176),(R Z4029 u117 117),(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1732 98),(R (R Z2935 u59 59) u185 185),(R Z4136 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2031,(R u63 Z3236 63),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1176 u95 95),Z2256,Z3937,(R Z1176 u95 95)⟩,⟨Z1421,(R u98 (R u82 Z2586 82) 98),Z4047,Z1421⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1428,(R (R Z2619 u59 59) u179 179),(R Z4052 u93 93)⟩,⟨(R u65 Z450 65),(R u98 Z1740 98),(R Z2963 u125 125),Z4142⟩,⟨(R u82 Z902 82),Z2045,(R u63 Z3245 63),(R u82 Z902 82)⟩,⟨Z1182,Z2262,Z3944,Z1182⟩⟩,⟨⟨(R u65 Z127 65),(R Z1472 u157 157),Z2697,Z4072⟩,⟨(R u79 Z550 79),Z1799,(R u127 (R u123 Z3051 123) 127),Z4162⟩,⟨Z953,(R u109 Z2102 109),Z3488,Z953⟩,⟨Z1223,(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3985 u93 93),Z1223⟩⟩,⟨⟨(R u65 Z233 65),(R u63 Z1557 63),(R u63 Z2811 63),(R Z4094 u117 117)⟩,⟨(R u109 (R u79 Z648 79) 109),(R u109 Z1893 109),(R u123 Z3101 123),(R u109 (R u79 Z648 79) 109)⟩,⟨(R u82 Z1009 82),Z2183,Z3903,(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),(R u109 Z2365 109),Z4017,(R u18 Z1297 18)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1654 u95 95) u128 128),Z2898,Z4115⟩,⟨(R u80 (R u79 Z809 79) 80),Z1991,Z3220,(R u80 (R u79 Z809 79) 80)⟩,⟨(R u82 Z1115 82),(R Z2218 u111 111),(R Z3924 u93 93),(R u82 Z1115 82)⟩,⟨(R (R Z1366 u59 59) u155 155),(R u80 Z2476 80),(R Z4034 u93 93),(R (R Z1366 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1433,Z2630,(R Z4057 u93 93)⟩,⟨(R Z507 u66 66),Z1763,Z2992,Z4148⟩,⟨(R u82 Z909 82),Z2052,(R u63 Z3266 63),(R u82 Z909 82)⟩,⟨Z1191,Z2268,Z3949,Z1191⟩⟩,⟨⟨Z139,Z1504,(R Z2722 u181 181),Z4076⟩,⟨(R u79 Z557 79),(R u98 Z1828 98),(R u127 (R u123 Z3061 123) 127),Z4166⟩,⟨Z964,Z2117,Z3642,Z964⟩,⟨Z1228,(R (R u109 Z2327 109) u125 125),Z3994,Z1228⟩⟩,⟨⟨Z244,(R u63 Z1568 63),(R u63 Z2820 63),Z4099⟩,⟨(R u80 Z700 80),(R u98 Z1937 98),(R Z3123 u128 128),(R u80 Z700 80)⟩,⟨Z1023,(R (R Z2193 u59 59) u171 171),Z3909,Z1023⟩,⟨(R u82 Z1322 82),Z2381,Z4021,(R u82 Z1322 82)⟩⟩,⟨⟨Z345,(R u98 (R u65 Z1689 65) 98),(R (R Z2907 u119 119) u128 128),Z4120⟩,⟨(R u80 (R u79 Z813 79) 80),(R (R Z2008 u111 111) u119 119),(R (R Z3225 u125 125) u128 128),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1129,Z2233,Z3928,Z1129⟩,⟨(R u123 Z1387 123),(R Z2537 u117 117),Z4038,(R u123 Z1387 123)⟩⟩⟩,⟨⟨⟨Z88,Z1440,Z2652,(R Z4061 u93 93)⟩,⟨Z522,Z1779,Z3003,Z4154⟩,⟨(R u82 (R Z916 u66 66) 82),Z2057,(R u63 Z3270 63),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1202,Z2272,Z3955,Z1202⟩⟩,⟨⟨(R Z189 u66 66),Z1538,Z2755,Z4081⟩,⟨(R u80 Z597 80),(R u98 Z1838 98),Z3071,(R u80 Z597 80)⟩,⟨Z969,(R u98 Z2151 98),Z3849,Z969⟩,⟨Z1235,Z2344,Z4004,Z1235⟩⟩,⟨⟨Z300,(R Z1628 u160 160),(R u63 Z2826 63),Z4105⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1948 98),(R u63 Z3135 63),(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1074 u93 93) u117 117),(R u123 Z2199 123),Z3914,(R (R Z1074 u93 93) u117 117)⟩,⟨(R u82 Z1329 82),Z2435,Z4026,(R u82 Z1329 82)⟩⟩,⟨⟨(R u80 Z388 80),(R u34 (R Z1729 u2 2) 34),Z2912,Z4133⟩,⟨(R u18 (R u1 Z833 1) 18),Z2019,(R u63 Z3232 63),(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1154 u151 151),Z2253,Z3934,(R Z1154 u151 151)⟩,⟨Z1401,(R u34 (R u18 Z2561 18) 34),Z4044,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1445,Z2680,Z4066⟩,⟨Z542,Z1790,Z3015,(R Z4158 u117 117)⟩,⟨Z948,Z2064,(R u63 Z3274 63),Z948⟩,⟨Z1215,(R u109 Z2307 109),Z3959,Z1215⟩⟩,⟨⟨(R u65 Z226 65),Z1542,Z2799,Z4090⟩,⟨Z618,Z1850,(R (R Z3094 u59 59) u188 188),Z618⟩,⟨(R u82 Z999 82),Z2166,Z3899,(R u82 Z999 82)⟩,⟨(R Z1283 u93 93),(R u109 Z2358 109),Z4010,(R Z1283 u93 93)⟩⟩,⟨⟨(R u79 Z334 79),Z1643,(R Z2881 u184 184),Z4110⟩,⟨(R u80 (R u79 Z805 79) 80),(R Z1983 u167 167),(R Z3198 u190 190),(R u80 (R u79 Z805 79) 80)⟩,⟨(R u82 Z1107 82),(R u123 Z2210 123),Z3918,(R u82 Z1107 82)⟩,⟨Z1337,(R (R Z2460 u16 16) u176 176),Z4030,Z1337⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1735 98),(R (R Z2938 u59 59) u185 185),Z4137⟩,⟨(R u82 (R u65 Z864 65) 82),Z2039,(R u63 Z3238 63),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2257,Z3938,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1423,(R u98 (R u82 Z2587 82) 98),Z4048,Z1423⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
