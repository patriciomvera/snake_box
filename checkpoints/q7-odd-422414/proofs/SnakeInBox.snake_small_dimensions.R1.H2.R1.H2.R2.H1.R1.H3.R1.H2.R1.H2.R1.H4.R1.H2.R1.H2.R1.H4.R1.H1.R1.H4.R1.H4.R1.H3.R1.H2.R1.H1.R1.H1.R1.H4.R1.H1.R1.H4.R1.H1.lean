import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2565329 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1089973376486105234) (lf 1908841) (lf 1138823)) (node (lf 7674566190327676371080) (lf 1745097) (lf 16712114357) (lf 7674566190327676371080)) (node (lf 10671579283) (lf 123709085556881) (lf 83572547584016) (lf 10671579283)) (node (lf 11879653543) (lf 136903761928345) (lf 136354475212896) (lf 11879653543))) (node (node (lf 84122371432583) (lf 12416639155) (lf 129758144512202) (lf 84122371432583)) (node (lf 99516339658901) (lf 14027399367) (lf 576527280542253112) (lf 99516339658901)) (node (lf 88521357615247) (lf 1744981) (lf 136349643374616) (lf 88521357615247)) (node (lf 129205167055019) (lf 15101305037) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 13624369291) (lf 136901614182553) (lf 7449960551) (lf 13624369291)) (node (lf 118207768879239) (lf 1663115) (lf 134156258083004) (lf 118207768879239)) (node (lf 53328528744465) (lf 423386749323493398) (lf 133052584837166) (lf 53328528744465)) (node (lf 4058562945784431853606) (lf 6376054815) (lf 4058562945784431853606) (lf 4058562945784431853606))) (node (node (lf 9731956871) (lf 33539064438813) (lf 132506722107568) (lf 9731956871)) (node (lf 7969822190145161576596) (lf 114362766901390) (lf 3326245) (lf 7969822190145161576596)) (node (lf 1482925) (lf 66526963769369) (lf 136351925076026) (lf 1482925)) (node (lf 97318524493969) (lf 194621209395299) (lf 97318524493969) (lf 97318524493969)))) (node (node (node (lf 1105927) (lf 12148170901) (lf 132506789404841) (lf 1105927)) (node (lf 5570453523) (lf 1468229558448218118) (lf 2040039) (lf 5570453523)) (node (lf 12550627475) (lf 132505178546321) (lf 1179664) (lf 12550627475)) (node (lf 12416589993) (lf 9150593986187843141784) (lf 136354877866086) (lf 12416589993))) (node (node (lf 110511187435657) (lf 12282388631) (lf 1941613) (lf 110511187435657)) (node (lf 954862087519248530) (lf 14564335817) (lf 1121530463204868280) (lf 954862087519248530)) (node (lf 87971601793166) (lf 14832804051) (lf 1294366) (lf 87971601793166)) (node (lf 1053944579064430763) (lf 14832803997) (lf 1053944579064430763) (lf 1053944579064430763))) (node (node (lf 95118293082253) (lf 4501284810151336230938) (lf 62129722695729) (lf 95118293082253)) (node (lf 100615985488007) (lf 14027432139) (lf 1056831) (lf 100615985488007)) (node (lf 123705863954577) (lf 119311441748119) (lf 117659958689846) (lf 123705863954577)) (node (lf 97318524510351) (lf 4722803383716452892704) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 96217938911371) (lf 12685107357) (lf 16443662547) (lf 96217938911371)) (node (lf 1269787) (lf 1712209) (lf 3342661) (lf 1269787)) (node (lf 100617059377319) (lf 123709622509769) (lf 1917034) (lf 100617059377319)) (node (lf 132503030800529) (lf 16242262243) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 13355786375) (lf 16443220149) (lf 1117020816129196200) (lf 13355786375)) (node (lf 10403111059) (lf 118210990497927) (lf 1990871) (lf 10403111059)) (node (lf 121508719763613) (lf 1522279351851835410) (lf 86871619387416) (lf 121508719763613)) (node (lf 1400875) (lf 14765670602) (lf 136355683172466) (lf 1400875))) (node (node (lf 900812294652502150) (lf 66524279136309) (lf 15906726061) (lf 900812294652502150)) (node (lf 47832447000599) (lf 14564270217) (lf 16443613405) (lf 47832447000599)) (node (lf 18144022470681) (lf 16443449557) (lf 128653464518686) (lf 18144022470681)) (node (lf 11879686315) (lf 123709890928797) (lf 11879686315) (lf 11879686315))) (node (node (lf 918828892453732493) (lf 103916399583387) (lf 4722875450107657584688) (lf 918828892453732493)) (node (lf 7896026205551489900690) (lf 15906513101) (lf 909407) (lf 7896026205551489900690)) (node (lf 123705863905425) (lf 118211661586583) (lf 133053121708086) (lf 123705863905425)) (node (lf 96768768688294) (lf 123709622460577) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 10671480967) (lf 4228341815) (lf 16309182643) (lf 10671480967)) (node (lf 102815008792731) (lf 14027432081) (lf 3277139) (lf 102815008792731)) (node (lf 127005875364007) (lf 119311441666201) (lf 123159664394326) (lf 127005875364007)) (node (lf 63225878470707) (lf 61029808365639) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 11208417415) (lf 279253966913945622) (lf 4501501009324950700074) (lf 11208417415)) (node (lf 14161240211) (lf 1035945575462789254) (lf 1761463) (lf 14161240211)) (node (lf 8117414157133615939724) (lf 16309215443) (lf 117657945423896) (lf 8117414157133615939724)) (node (lf 129204361732267) (lf 1810525) (lf 129204361732267) (lf 129204361732267))) (node (node (lf 10403045515) (lf 136901614297269) (lf 1080994218401956012) (lf 10403045515)) (node (lf 118207768879251) (lf 15772262603) (lf 16376496348) (lf 118207768879251)) (node (lf 53328528793625) (lf 9003002018649834406036) (lf 123156980039726) (lf 53328528793625)) (node (lf 15906250925) (lf 14832803997) (lf 15906250925) (lf 15906250925))) (node (node (lf 96216999387275) (lf 103366643826842) (lf 132506789224625) (lf 96216999387275)) (node (lf 1253401) (lf 14027415695) (lf 8658034801) (lf 1253401)) (node (lf 1008894837687255184) (lf 1777753) (lf 126456320278586) (lf 1008894837687255184)) (node (lf 1450033) (lf 123709555343520) (lf 1450033) (lf 1450033))) (node (node (lf 97317584773263) (lf 4228309023) (lf 16712114419) (lf 97317584773263)) (node (lf 102814874558603) (lf 16175079633) (lf 3285391) (lf 102814874558603)) (node (lf 1035927981128999046) (lf 136903762026649) (lf 136353804124246) (lf 1035927981128999046)) (node (lf 102816619585683) (lf 128108608413863) (lf 102816619585683) (lf 102816619585683))))) (node (node (node (node (lf 1204359) (lf 7852171315) (lf 66528037642343) (lf 1204359)) (node (lf 7674638247921714299016) (lf 1745101) (lf 16443416757) (lf 7674638247921714299016)) (node (lf 102815008776331) (lf 132505178579089) (lf 85771570872336) (lf 102815008776331)) (node (lf 12416524455) (lf 9150593986187843240136) (lf 128658296356966) (lf 12416524455))) (node (node (lf 92918464454791) (lf 12416639143) (lf 129758144512170) (lf 92918464454791)) (node (lf 117108525703317) (lf 14564270279) (lf 576527279736946744) (lf 117108525703317)) (node (lf 88521357582479) (lf 6241820755) (lf 1277980) (lf 88521357582479)) (node (lf 129204361715851) (lf 1843421) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 13624500363) (lf 1116994424628740264) (lf 7449960495) (lf 13624500363)) (node (lf 118209782161559) (lf 15772246155) (lf 1056891) (lf 118209782161559)) (node (lf 123705863954589) (lf 423386199232135190) (lf 136351119769646) (lf 123705863954589)) (node (lf 4058562945784431853582) (lf 1843297) (lf 4058562945784431853582) (lf 4058562945784431853582))) (node (node (lf 96217938927759) (lf 103916399665309) (lf 1990771) (lf 96217938927759)) (node (lf 7969822186296669536392) (lf 13960298638) (lf 3178821) (lf 7969822186296669536392)) (node (lf 12081004712) (lf 123709622509781) (lf 1753174) (lf 12081004712)) (node (lf 132503030849705) (lf 133606435250403) (lf 132503030849705) (lf 132503030849705)))) (node (node (node (lf 4764917767) (lf 12685090997) (lf 136905372803273) (lf 4764917767)) (node (lf 10134659219) (lf 14430052551) (lf 2040023) (lf 10134659219)) (node (lf 12550627467) (lf 132506252353681) (lf 126453501706256) (lf 12550627467)) (node (lf 11879653513) (lf 14832787659) (lf 131957099724906) (lf 11879653513))) (node (node (lf 110512261177481) (lf 12282290327) (lf 16175177963) (lf 110512261177481)) (node (lf 1237015) (lf 15638077641) (lf 8255332459) (lf 1237015)) (node (lf 87971601760398) (lf 16443416787) (lf 117658348077086) (lf 87971601760398)) (node (lf 1053937981860438154) (lf 1810637) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 112710479126669) (lf 4501284809600976371738) (lf 4722875450107926216784) (lf 112710479126669)) (node (lf 118208171532423) (lf 14832738507) (lf 1007727) (lf 118208171532423)) (node (lf 88521223381137) (lf 14564384967) (lf 123157516910646) (lf 88521223381137)) (node (lf 97318524477583) (lf 4722803382616941264928) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 10671480971) (lf 12685058205) (lf 16443662515) (lf 10671480971)) (node (lf 32437673631771) (lf 62128917192721) (lf 3162439) (lf 32437673631771)) (node (lf 96218610196615) (lf 136904298930391) (lf 1966192) (lf 96218610196615)) (node (lf 797232803100295312) (lf 1892455) (lf 797232803100295312) (lf 797232803100295312)))) (node (node (node (lf 10134610055) (lf 16443154581) (lf 1117024664621220008) (lf 10134610055)) (node (lf 12013723795) (lf 15503909063) (lf 1990839) (lf 12013723795)) (node (lf 121506572181645) (lf 14430150867) (lf 95667712540696) (lf 121506572181645)) (node (lf 58827026571307) (lf 14765670554) (lf 58827026571307) (lf 58827026571307))) (node (node (lf 900812294652559497) (lf 66524279136297) (lf 16175177933) (lf 900812294652559497)) (node (lf 47832447049751) (lf 8560262142083443769480) (lf 16443613373) (lf 47832447049751)) (node (lf 18144022470673) (lf 16443482325) (lf 131951999451166) (lf 18144022470673)) (node (lf 12684992683) (lf 15101305037) (lf 12684992683) (lf 12684992683))) (node (node (lf 1171471) (lf 102816351084699) (lf 132507057856721) (lf 1171471)) (node (lf 7896026202252887867526) (lf 15906611405) (lf 909375) (lf 7896026202252887867526)) (node (lf 725166411895472272) (lf 14430134423) (lf 1523770) (lf 725166411895472272)) (node (lf 96768768688270) (lf 123709823844560) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 11745222791) (lf 4228341807) (lf 1099011914909499570) (lf 11745222791)) (node (lf 10671595675) (lf 15101206729) (lf 3318163) (lf 10671595675)) (node (lf 127005338427527) (lf 136903762043033) (lf 126458199326806) (lf 127005338427527)) (node (lf 102816619602099) (lf 495453140528414758) (lf 102816619602099) (lf 102816619602099)))) (node (node (node (lf 13355901063) (lf 279253966913847318) (lf 4501501009324950503466) (lf 13355901063)) (node (lf 14161436819) (lf 1646665) (lf 1117025763931635894) (lf 14161436819)) (node (lf 8117414155484147122316) (lf 14430134419) (lf 123155503644696) (lf 8117414155484147122316)) (node (lf 102815948431499) (lf 53332555767837) (lf 102815948431499) (lf 102815948431499))) (node (node (lf 11476787339) (lf 101717107875993) (lf 7584211051) (lf 11476787339)) (node (lf 87421443301511) (lf 15772262603) (lf 16376496316) (lf 87421443301511)) (node (lf 53328528793617) (lf 1761367) (lf 126455514972206) (lf 53328528793617)) (node (lf 15906349229) (lf 14832738461) (lf 15906349229) (lf 15906349229))) (node (node (lf 9731956875) (lf 103366643761306) (lf 132506990739664) (lf 9731956875)) (node (lf 101715631349909) (lf 14027382927) (lf 8658034785) (lf 101715631349909)) (node (lf 160532187676712) (lf 66526963769431) (lf 128655343566906) (lf 160532187676712)) (node (lf 62125695688749) (lf 1013430876934635680) (lf 62125695688749) (lf 62125695688749))) (node (node (lf 114910844559501) (lf 4228243487) (lf 16443662549) (lf 114910844559501)) (node (lf 10537361547) (lf 15101206673) (lf 3342709) (lf 10537361547)) (node (lf 1035927981531652230) (lf 136904298930377) (lf 126458870415456) (lf 1035927981531652230)) (node (lf 133603213631667) (lf 15504007367) (lf 133603213631667) (lf 133603213631667))))) (node (node (node (node (lf 1204363) (lf 12416622771) (lf 13282160193960348811304) (lf 1204363)) (node (lf 7674638256168252850316) (lf 14228750536) (lf 1117027414004367540) (lf 7674638256168252850316)) (node (lf 10671579275) (lf 132506252353737) (lf 95667175669776) (lf 10671579275)) (node (lf 11342766217) (lf 9150593986187843240088) (lf 131956831289446) (lf 11342766217))) (node (node (lf 110511187370119) (lf 12416639127) (lf 129758144315562) (lf 110511187370119)) (node (lf 810733705035423890) (lf 15638012103) (lf 16712114361) (lf 810733705035423890)) (node (lf 87421577519247) (lf 7852499029) (lf 100066161770526) (lf 87421577519247)) (node (lf 129205167022219) (lf 15101304989) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 7453250302387237781643) (lf 1116994424494424216) (lf 7449927727) (lf 7453250302387237781643)) (node (lf 100615985488019) (lf 15772246155) (lf 1056879) (lf 100615985488019)) (node (lf 88521357598865) (lf 119311441748167) (lf 102266795671606) (lf 88521357598865)) (node (lf 4058562945784431820814) (lf 4722803383716721393696) (lf 4058562945784431820814) (lf 4058562945784431820814))) (node (node (lf 10671497359) (lf 12685107381) (lf 549502933931933778) (lf 10671497359)) (node (lf 7969822190145161576584) (lf 13960265870) (lf 3195205) (lf 7969822190145161576584)) (node (lf 1368103) (lf 136903762043093) (lf 1835104) (lf 1368103)) (node (lf 132503030849681) (lf 15705358563) (lf 132503030849681) (lf 132503030849681)))) (node (node (node (lf 9597689991) (lf 12416622741) (lf 136905372803241) (lf 9597689991)) (node (lf 10403094675) (lf 15503794375) (lf 2039991) (lf 10403094675)) (node (lf 6862900449933387776138) (lf 8855446076609772716176) (lf 133050571571216) (lf 6862900449933387776138)) (node (lf 15637815465) (lf 14832722075) (lf 133056611369066) (lf 15637815465))) (node (node (lf 756688309946753158) (lf 828762948696850582) (lf 132507057873101) (lf 756688309946753158)) (node (lf 30238650343447) (lf 14027399305) (lf 8255332411) (lf 30238650343447)) (node (lf 87421510402190) (lf 14295916693) (lf 123155906297886) (lf 87421510402190)) (node (lf 1053944578930204810) (lf 1810589) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 918828891648401546) (lf 103916399648939) (lf 4722875450107926216752) (lf 918828891648401546)) (node (lf 118209782210711) (lf 13758980237) (lf 1007711) (lf 118209782210711)) (node (lf 123705863938201) (lf 14564384919) (lf 126456051843126) (lf 123705863938201)) (node (lf 96218744414351) (lf 123709890961569) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 11745222795) (lf 12684992669) (lf 134706483585203) (lf 11745222795)) (node (lf 87421711769747) (lf 15101206733) (lf 3211591) (lf 87421711769747)) (node (lf 127005338443943) (lf 123709622509721) (lf 1982578) (lf 127005338443943)) (node (lf 1080961228892078224) (lf 61029942616135) (lf 1080961228892078224) (lf 1080961228892078224)))) (node (node (node (lf 11208351879) (lf 1499191) (lf 1925227) (lf 11208351879)) (node (lf 14161207443) (lf 14430036103) (lf 1892567) (lf 14161207443)) (node (lf 8117288054694580748428) (lf 16309199059) (lf 100065759117336) (lf 8117288054694580748428)) (node (lf 58827831894059) (lf 14765605018) (lf 58827831894059) (lf 58827831894059))) (node (node (lf 11476770955) (lf 66524279136281) (lf 16175177901) (lf 11476770955)) (node (lf 87421443301523) (lf 1663051) (lf 16443482301) (lf 87421443301523)) (node (lf 53328528793629) (lf 14832803989) (lf 133051511095326) (lf 53328528793629)) (node (lf 15906218155) (lf 123709890863261) (lf 15906218155) (lf 15906218155))) (node (node (lf 25840603766799) (lf 846779546229620890) (lf 132507057856689) (lf 25840603766799)) (node (lf 7896026205551489900678) (lf 15906480269) (lf 778303) (lf 7896026205551489900678)) (node (lf 1008894837821505680) (lf 14430036119) (lf 117660227125306) (lf 1008894837821505680)) (node (lf 96768768655502) (lf 123709823844512) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 11745353871) (lf 4228341791) (lf 2007157) (lf 11745353871)) (node (lf 102814874558611) (lf 16174948553) (lf 3342691) (lf 102814874558611)) (node (lf 127005875298439) (lf 136904298930389) (lf 128657222615126) (lf 127005875298439)) (node (lf 102816485367955) (lf 495452590436827174) (lf 102816485367955) (lf 102816485367955)))) (node (node (node (lf 13356032135) (lf 279253416822489110) (lf 4501501008774590709802) (lf 13356032135)) (node (lf 7748434236364146507923) (lf 5436416071) (lf 2039929) (lf 7748434236364146507923)) (node (lf 1302559) (lf 16309182611) (lf 128653061865496) (lf 1302559)) (node (lf 129205167038635) (lf 53332555702301) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 13624270987) (lf 136901614297241) (lf 7584211047) (lf 13624270987)) (node (lf 100615985504407) (lf 13758980235) (lf 16376365244) (lf 100615985504407)) (node (lf 53328528777241) (lf 423386749323591750) (lf 128654538260526) (lf 53328528777241)) (node (lf 15906218125) (lf 6510338135) (lf 15906218125) (lf 15906218125))) (node (node (lf 87420906365063) (lf 102816283967642) (lf 132506990739632) (lf 87420906365063)) (node (lf 6789122479188201341064) (lf 13624729743) (lf 8657969249) (lf 6789122479188201341064)) (node (lf 1417385) (lf 53332287348761) (lf 131953878499386) (lf 1417385)) (node (lf 62125695688721) (lf 1859683) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 114910844690577) (lf 178126521466952) (lf 134706483601589) (lf 114910844690577)) (node (lf 12550643867) (lf 16174948497) (lf 3187075) (lf 12550643867)) (node (lf 1384489) (lf 123709622395033) (lf 128657893703776) (lf 1384489)) (node (lf 133603213598867) (lf 15503777959) (lf 133603213598867) (lf 133603213598867))))) (node (node (node (node (lf 9799024774) (lf 12685058227) (lf 132506789404873) (lf 9799024774)) (node (lf 7674638256168252833928) (lf 1630279) (lf 2040051) (lf 7674638256168252833928)) (node (lf 12550660251) (lf 123709085524113) (lf 102264245534736) (lf 12550660251)) (node (lf 15637749927) (lf 9150562459341049888920) (lf 133056342933606) (lf 15637749927))) (node (node (lf 92919001391241) (lf 12282388647) (lf 129207784521898) (lf 92919001391241)) (node (lf 954862087250813074) (lf 13490512009) (lf 16712016089) (lf 954862087250813074)) (node (lf 87971601793174) (lf 14564368595) (lf 102265185058846) (lf 87971601793174)) (node (lf 837765199746654346) (lf 1810645) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 86321394720907) (lf 1531963) (lf 1974385) (lf 86321394720907)) (node (lf 118208171532435) (lf 6241787981) (lf 1056863) (lf 118208171532435)) (node (lf 123705863954585) (lf 14564384979) (lf 1490998) (lf 123705863954585)) (node (lf 4058562945234340462606) (lf 4722803383716721328160) (lf 4058562945234340462606) (lf 4058562945234340462606))) (node (node (lf 11745239183) (lf 12685107373) (lf 549502383035138098) (lf 11745239183)) (node (lf 7969822190145161560200) (lf 13557612686) (lf 3260741) (lf 7969822190145161560200)) (node (lf 56628540203047) (lf 119311441764505) (lf 1884262) (lf 56628540203047)) (node (lf 132503030833297) (lf 16242229475) (lf 132503030833297) (lf 132503030833297)))) (node (node (node (lf 11208302727) (lf 12685058197) (lf 132506789159081) (lf 11208302727)) (node (lf 14161191059) (lf 13490512007) (lf 1990887) (lf 14161191059)) (node (lf 103914654638235) (lf 1728595) (lf 85772107743256) (lf 103914654638235)) (node (lf 15637881001) (lf 14161633435) (lf 136355146301546) (lf 15637881001))) (node (node (lf 900812294115631238) (lf 1515577) (lf 15906726093) (lf 900812294115631238)) (node (lf 47830836387863) (lf 15638143177) (lf 8255266875) (lf 47830836387863)) (node (lf 1318945) (lf 14832836821) (lf 126454441230366) (lf 1318945)) (node (lf 7315234859) (lf 15101305045) (lf 7315234859) (lf 7315234859))) (node (node (lf 918828892453707914) (lf 103916399648923) (lf 4722875450107926020144) (lf 918828892453707914)) (node (lf 7895918115861830975622) (lf 14832771277) (lf 1007679) (lf 7895918115861830975622)) (node (lf 123705863938193) (lf 14430134471) (lf 128655075131446) (lf 123705863938193)) (node (lf 792729753094504590) (lf 123709890896033) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 96217938911367) (lf 851282596235411612) (lf 16309313747) (lf 96217938911367)) (node (lf 87421711769739) (lf 16174948557) (lf 3293511) (lf 87421711769739)) (node (lf 100617059360903) (lf 136903762043081) (lf 2031736) (lf 100617059360903)) (node (lf 1466419) (lf 57731273252903) (lf 1466419) (lf 1466419)))) (node (node (node (lf 13355835527) (lf 279253966913945638) (lf 4501501009324950700106) (lf 13355835527)) (node (lf 12013756563) (lf 15503777927) (lf 1892535) (lf 12013756563)) (node (lf 8117414157133615939732) (lf 14295916691) (lf 1245208) (lf 8117414157133615939732)) (node (lf 102816082665643) (lf 14094516378) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 13624254603) (lf 101717107974297) (lf 132507057627309) (lf 13624254603)) (node (lf 100615582834835) (lf 1679563) (lf 15906611389) (lf 100615582834835)) (node (lf 18144022437905) (lf 16443416725) (lf 1425454) (lf 18144022437905)) (node (lf 12685025453) (lf 15101304989) (lf 12685025453) (lf 12685025453))) (node (node (lf 87420906365067) (lf 103366643826858) (lf 132507057660081) (lf 87420906365067)) (node (lf 7896026205551422750854) (lf 14027415751) (lf 576527829895462974) (lf 7896026205551422750854)) (node (lf 1008894837821472912) (lf 972895731106496662) (lf 123157785346106) (lf 1008894837821472912)) (node (lf 96218677297294) (lf 123709823778976) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 6420178585566483398790) (lf 4228309039) (lf 1675405039931916340) (lf 6420178585566483398790)) (node (lf 10537361555) (lf 14027399313) (lf 3309929) (lf 10537361555)) (node (lf 819750800968704134) (lf 123709622493337) (lf 133055269191766) (lf 819750800968704134)) (node (lf 133603213615283) (lf 15638257831) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 7305658333200028598407) (lf 101717107957927) (lf 130307900137643) (lf 7305658333200028598407)) (node (lf 86321931657363) (lf 7047028807) (lf 576527280542384216) (lf 86321931657363)) (node (lf 88521357615255) (lf 1089988771796639890) (lf 133051108442136) (lf 88521357615255)) (node (lf 102816082649227) (lf 15101305045) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 11476885643) (lf 136901614280857) (lf 7584210991) (lf 11476885643)) (node (lf 100615582834823) (lf 1925323) (lf 15839494332) (lf 100615582834823)) (node (lf 53328528777233) (lf 423386749323591702) (lf 131953073193006) (lf 53328528777233)) (node (lf 1433647) (lf 6510338079) (lf 1433647) (lf 1433647))) (node (node (lf 96216999387271) (lf 1548349) (lf 132506990543024) (lf 96216999387271)) (node (lf 7969714099905612644488) (lf 13960298694) (lf 3350935) (lf 7969714099905612644488)) (node (lf 1482921) (lf 66526426882073) (lf 133053390143546) (lf 1482921)) (node (lf 132503030849709) (lf 63229100089443) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 6493974569610265067656) (lf 1679561) (lf 16712114389) (lf 6493974569610265067656)) (node (lf 102815008776339) (lf 132506252353741) (lf 3219847) (lf 102815008776339)) (node (lf 7046897705) (lf 136904298930329) (lf 133055940280416) (lf 7046897705)) (node (lf 1089971177462849682) (lf 1044962122311188646) (lf 1089971177462849682) (lf 1089971177462849682))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164e28481dd0a6d 0xb8a2cac2a90509 0x14ea2cbc2e70542 0x14fa2ccc585087e) (w 0x16662cc843d088a 0xa122cdc2f105c5 0xefc1e4459d86e2 0x168621e84d68b3f)) (q (w 0x16522d1c2bf0721 0x169e17285a58592 0xbc617882f70509 0x7022d4c1a103ad) (w 0x9cc29b45ab82ce 0x16be13c85288b5b 0xc7400345b18a8e 0x10ec22085848b67))) (q (q (w 0x169e2d382e68b6b 0x1a2dbc1950385 0x33409645b983fa 0x16f620184a28b77) (w 0x116a2dfc3a30ac9 0xc9c2d245c18856 0xe541c983d507ae 0x171621584208b87)) (q (w 0x4a22e3c37d07b1 0xc141ec45c980ea 0x3dc07d80068b97 0xebc17982848b9b) (w 0xf541ec85cf8766 0x174e18d80068ba3 0xa141d982ed07ad 0x17562e8837d06ee)))) (q (q (q (w 0xecc2ebc3af0509 0xeac15b83948bb3 0x16761b3859c8bb7 0x1a2eec3a30b85) (w 0x1d429c45df80d6 0x174e2e983968bc3 0x178e2b283bd0ac5 0x158a2f2c2ed0509)) (q (w 0x1a2f3c5290782 0x17ae08085e9820a 0xe8c1eb85a50721 0x9d613a85288bdb) (w 0x4b22f7c3ab0509 0x138c13e45f180ea 0x8ae11581d689c7 0x56e0ad84df09c1))) (q (q (w 0xe4a26fc2c10729 0x1a409444e1812a 0x1c13b81030a6e 0x49a2f9c5530a8e) (w 0x17cc2fac0ff016a 0x9dc29b45f38aa6 0x17e62a380750bef 0x17ee08180ff000d)) (q (w 0x15ba2fec101024d 0x136c2b745ff89b2 0xb041c846018aca 0x14a413d85368c07) (w 0x117415584108c0b 0x10f42c5460788be 0xabc23046098882 0x110c29f460b8552))))) (q (q (q (q (w 0x10ec29e458b8b16 0x15f22c5c58b087e 0xc3229cc5390886 0x86a306c2810506) (w 0xa5c172460f8162 0x96c04b81fe8c23 0x7c4124461384ae 0xd401d807e8c2b)) (q (w 0x185e0c481ea806b 0xd5a30cc071000d 0xe5c15b82dd0b3a 0xb9a05cc31b0172) (w 0xaca30dc007052a 0x31c003461d831e 0x4b4160861f8196 0x32c2f44621872e))) (q (q (w 0x188e09581290122 0x1896102820b04b1 0x188609683530c41 0x6aa313c191038d) (w 0x18a612c825d0366 0x141a315c10700d6 0x177a316c52700ca 0x7e4315462f80e2)) (q (w 0xbe158802e8c57 0x18c62a484930aed 0x18c424c84910aa1 0x18ce15082988c63) (w 0x34c17382e3092e 0x18d600080050582 0x18de06480c5000d 0xb9231ac6350259)))) (q (q (q (w 0x138409646398036 0x41431a44e18202 0x18ee11a821a8c6b 0x18ea31ec101000d) (w 0x18cc171463b89aa 0x6c40d6463385ce 0x18fe0eb81d50363 0xe4a320c3df0839)) (q (w 0xbd41424643820e 0x4c04880068c8b 0x13340f8824a8c8f 0x59c0e3424b89aa) (w 0xafc03885d28c93 0x192e038812a8ba7 0x193601f8041084d 0x109a327c2bf05cd))) (q (q (w 0x108a328c03b007a 0x11d425c46538856 0x195e00e81d48cab 0x12e232cc1f1042d) (w 0x1ac2e9465b8856 0x48430d45d38c42 0xefc294465d8202 0x41432e465f8aca)) (q (w 0x197c15f85e30ba6 0x197625b84208ba7 0x69c330c06f000d 0x187c09381070202) (w 0x108421886230076 0x124424a83e7084e 0x174e15f85d30ac6 0x69c25b803f0729)))))) (q (q (q (q (q (w 0x197a311c4270842 0xf9a2e9c3bd0ba6 0xf9a331c489090e 0x199e2498665892e) (w 0x17ba2e9c5d30ac9 0x19a61c885ef874e 0x1922335c31b072d 0xa12336c4d509a2)) (q (w 0xa2c2178391074e 0xf9c1738421069e 0x1a337c4950922 0x59c0e246718036) (w 0xe9c1d585948ce7 0x99413381628b2b 0x119421486548ceb 0x96c13281fe8cab))) (q (q (w 0x19e608483928cef 0xe5a33dc295000d 0xa2c2f7467d8582 0x12e233fc2e70722) (w 0x74a340c4bf0422 0x74a341c1b50372 0x12fc342c1b3036e 0x6040e946838d06)) (q (w 0x5e2344c1790d0f 0x74c0eb81810032 0x19fe1a7867e8d17 0x18fc346c03f03ad) (w 0x12e410884848d1f 0x40433d4691897e 0xd54096867f0082 0x10a420b467b8cbe)))) (q (q (q (w 0x169419884b90cff 0x1334065869386ae 0xe3c172865f09a2 0x1c33d82b5071a) (w 0x1a5632f80410202 0x115c0b381d30a79 0x6ec21c8217035a 0x147425e84b9046a)) (q (w 0xd5c2ce85a50662 0x85e2ad861f03e2 0x174c26a86950b1e 0xadc32f81070916) (w 0x1041c6838f05ca 0x1a542c146978cf6 0x1a5624a85d30d2e 0x92234bc1950835))) (q (q (w 0x169419884bd04be 0x156430f81f106ae 0x125426a84cd07be 0xb9432f810701d2) (w 0x19ec020838d071e 0x85c2c142498d2a 0x174c26a82490b1e 0x197c08384950916)) (q (w 0xe341c782e5056e 0x150210bc67b0082 0x6b422b81d30d2e 0x12e421481bb0872) (w 0xd5c2d28331097a 0x13342c6855f0c3e 0x41c24885d309a2 0xe3c17282b70cbe))))) (q (q (q (q (w 0x19ec15a8041071a 0x187c1ef86928493 0x92410b854f0a9a 0x1041c6838f05ca) (w 0x197c2e984d1099a 0xad433d84950932 0x92621484b8842f 0x85e32f82170c41)) (q (w 0xb9a12fc30f08cd 0xe4210bc67b042e 0x133432045a5862a 0xef42b2462189a2) (w 0x1a4e195831e8cf7 0x10e234ac2f505c9 0x2d4003469788ae 0x85c2f146998176))) (q (q (w 0x1a6e203845a842f 0x10721e5c2eb0795 0x56234ec4d1099a 0x9a405c812700ca) (w 0x85c2ac810704b6 0x1a7e32f80c7092a 0x194350c0b902b1 0x178c0638127042e)) (q (w 0x1a8e12d82690cbe 0x17bc2ae860b06ad 0xe5c1c981dd05ba 0x474351862d0636) (w 0x178c32f80c7042e 0x71432f810103b2 0x14c26a84d102ce 0x15762f1869f042e)))) (q (q (q (w 0x96c13486a1024d 0x15742a280650bf6 0x85c32f8003018e 0x197a2aec5e30932) (w 0x197c03882170bbe 0x6440ca855d042e 0x156c11a86588abb 0x40405c86a30a3a)) (q (w 0x59c0358071000e 0x153c2c785830b1a 0x174c26a81910aba 0x122c24c82170cbe) (w 0x15762f18491092a 0x14c2a7866d0b05 0x174c24a8499042e 0x1574029866c8c5b))) (q (q (w 0x11842c2466d842e 0xabc0e181d903ba 0x1354268850b0bde 0x18c20eec21700a6) (w 0x12540ee866d0c42 0xb6403282b50aba 0x85c1c982dd06ae 0xc6c32f80c7072e)) (q (w 0x15742f1862d0bc6 0x12fa0eec65f0202 0x774317455d8666 0x116a0eec2170cbe) (w 0xabc1e5853f0cfe 0xe642f7836106ae 0x144c15a82d905ba 0x2e41cb8393025e))))))) (q (q (q (q (q (q (w 0x40418d83df024e 0x1c29e85050c3e 0x1942a085430a76 0x1784035807100ea) (w 0x122c24a849103ba 0x134426684c70bc6 0x19ec10b865f0ba6 0x77617c83d28173)) (q (w 0x14da10bc2bf072d 0x131e2f383cb80ea 0xe441ca80990bd1 0x144e00e83a30a0b) (w 0x14ee15f85e70bc6 0xbcc17685d70a09 0x14ec17382df00e2 0x14ee2f385e3057e))) (q (q (w 0xe8414282f305bd 0x178c282853d873e 0x6540e0453f8bce 0x14fc03882e68383) (w 0x179c2f185130bce 0x14fe2c981c48a27 0x134429b85930381 0x7b40e941c189aa)) (q (w 0x8d42b74541835a 0x5ac34185408a87 0xb9417c856b0382 0xb0429d856902ca) (w 0x524289838d003a 0x4ac09681070aa6 0x15062f385e30032 0x2542c2c3a30725)))) (q (q (q (w 0x15042f58007025a 0x144c16085e70bc6 0x118429f856a8a83 0x5ec0bb83f70302) (w 0x14c0b284d509a2 0x179c032807100ea 0x144c2a082d9098e 0xf7c0ca869c8a7f)) (q (w 0x18ac2b685670aa6 0x15a429f8493092e 0x131c03a82b50a76 0x150428980710bbe) (w 0x6409645138bce 0xe3c096453b80e2 0x150618c83968a7f 0x17922e9c29305cd))) (q (q (w 0xe841e945df85e6 0xc4c1458345050a 0xd1618985df05be 0x17861b1839f07a5) (w 0x144a2f2c3a10721 0xe7c1c845e98932 0xb8a310c0b90bbe 0x1794142462b80ea)) (q (w 0x2e416f828b0bc2 0xb9a310c5130c42 0xd14289462d803a 0x15b21a2c0b90c42) (w 0x154c248824b8496 0x187c09680e90bf6 0x144c0e981910086 0x18861a285e90a8e))))) (q (q (q (q (w 0x178615b85e10509 0x188429483bf0aca 0xa2c0bd81790302 0x17a4289829305ae) (w 0x5ea310c01d068a 0xc6c2c246318d12 0xd1416e86208cbf 0x19b624a85128c43)) (q (w 0x2e41b482d90565 0x61c1a286210a26 0x17a43368179030a 0x159416c85e0830b) (w 0x17861a28513077e 0x6142f080750a51 0x5ee2f4866d02f6 0x187c0c2c1010259))) (q (q (w 0x1786003817b0a26 0xe7c1ab80910725 0xc6c17285df06c6 0x178429483bf0aca) (w 0x1c0bd86210a26 0x10c24a86308bc3 0x17a40bd83450bc2 0xc4c1ab417b8a26)) (q (w 0x188428985df06c6 0xb9405c817b0032 0x5ee0bd80150c42 0xb5c14585d707a5) (w 0x177a145c2b70696 0xa2c1ab82e506c6 0xc4c2ef428b8172 0xa2c1a780b905ca)))) (q (q (q (w 0x10e413784be8517 0xbe4019815d02be 0x5ec172801f05e6 0x117c0c68410868b) (w 0x10a420d441188b6 0xa141e983310972 0x6541a2828f05ae 0x154c2b4863f0a6e)) (q (w 0x41c0a482bf056e 0x51c02085eb071a 0x179c096812b0286 0x134426680b90516) (w 0xa12145c2b502f6 0x9ba1a2c36306d2 0x50c1eb4513836e 0x17a61bd82848bc3))) (q (q (w 0x159a310c34506ad 0xabc1ff86318c82 0xc5c2b683e9050a 0x134426683930b66) (w 0xb7401e82b502f6 0x18bc03882bf0ad2 0xf4c1a285e70242 0xb641d183d7056e)) (q (w 0x26c1c944cd8516 0x6440ca855304ba 0x131c3178121099a 0xf5c1e983450bce) (w 0xafc15b85690746 0x18ba145c28b05b2 0x131e1df85290636 0x912145c28b0171)))))) (q (q (q (q (q (w 0xb2c1c944cd82ba 0x13462df83928597 0xc4c1a385df07a5 0x18ba1a3c28b0722) (w 0xb7c17385df062e 0xd1c2f383910b67 0x18821a3c0b90516 0x2e416785df0652)) (q (w 0x188614582df068e 0xd1c310853d0bc5 0x9642a943478516 0x18861e185be8a7b) (w 0x179c17180170a09 0xa2c31083d30696 0x7b40ea434b868e 0x9bc21c815f0c46))) (q (q (w 0xf9c25c84bd0376 0xbec17c832b062a 0x177c317829705da 0x179c282810701e6) (w 0xe441ca834f0132 0xd2c1a3828b02f6 0xd3c16785d6869f 0xd2e1a3834b0542)) (q (w 0x17ac09684c7072d 0xa2c1df8529052a 0xd2c2f183470aca 0xd1e32a84168517) (w 0x18ea1a5c4030899 0x188405c434f82ce 0xd3c0608516898f 0x131c1c98091000e)))) (q (q (q (w 0xa2c1a980ab0582 0x122c2b784990a8e 0xb7a1a7c4950ace 0x17441a78391079e) (w 0xd341a983550172 0xfc1cb434f8516 0x187c034868b0086 0x125424c828b06a6)) (q (w 0x191a2ebc34f0a6e 0x1886173839700da 0x1c07e80c102a5 0xbec16c80910d1e) (w 0xb0426383d30726 0x175c2e88621057e 0xd4c1a6834f0a6e 0xa2c0bd80b906aa))) (q (q (w 0x159c247824a8173 0x70429b8167032a 0xafc2b4817b0d1e 0x3a416086370a8e) (w 0x41c2a9828b024a 0xbe42b582fb0bce 0x49417280b90bc6 0x2e42f385eb0036)) (q (w 0xef42df40e98516 0x2e42b180e90726 0x12f40dd843881d3 0xcac0e0c4b902f7) (w 0xd362ef82f90497 0x34c317801b05ca 0x18dc07480950716 0xafc15b82c10d32))))) (q (q (q (q (w 0x2e42f385e30516 0xe4400d85b281d3 0x178c2f380e90a0a 0xb8a1a7c28b0172) (w 0x177c14580950c5e 0x179c2f1834f073e 0xb821aac0e90172 0x131e2f581250036)) (q (w 0x177c2638355072d 0x178c145834f073e 0x2e607480b90bce 0xa12074c07505cd) (w 0x15c094428b860a 0xd3e2018450860b 0xf521aac1fb04b9 0x12e2228c3d70552))) (q (q (w 0x11e425c44c78662 0xae01582848a0b 0xb7a2d9c2eb0791 0xe8c25e45d1857e) (w 0x178e1cc83c48baf 0xf9a165c2cb072d 0x9622f3c491092a 0xddc1424621820e)) (q (w 0xdd42f4462386fa 0xa2e17f828a8bd3 0xbfe20183610945 0x18ee057835d0681) (w 0xb8a323c68703ad 0x108232ac0410072 0xd02336c2b9085e 0xd841e2467b8166)))) (q (q (q (w 0x13a6274827c8d0f 0xb7a344c06b0259 0xb7a345c28705d2 0xbe434cc2e3002e) (w 0xb7c34c82988d3b 0x1a8605783408d3f 0x127a2f2c2bb0bc9 0xe5a351c40309b2)) (q (w 0xebc25c46a58216 0x18d603586348d4f 0x16c22d9c4dd0b65 0x9e410c45f38be6) (w 0xefe1df863a84f3 0xbfa225c4dd0895 0x139413e42ff89b6 0x9f6273827c89cb))) (q (q (w 0x1392273c4fd09d5 0x13e413e44e589fe 0x13ae27984ee84fb 0x19ea277c2d10d2d) (w 0x26431444f38782 0xadc34f44f9800a 0x13fe219841089fb 0x1a9a13cc0b304f1)) (q (w 0x53c1eb417b82f6 0x6aa31dc3b50602 0xa64172467b8076 0x12f234bc03d0002) (w 0x5400346a78656 0x17602e812a8d53 0x1a355c3df082d 0x1ab61c786550d32)))))))) (q (q (q (q (q (q (q (w 0x12e2357c47f0381 0x84425f46b188fe 0x5fe0bf84048d67 0xee61dc83bb0509) (w 0x1a441ddc32f098d 0xa94150845a880b 0x117c155845c898f 0x127c0bf84a08d6b)) (q (w 0x10b415d842082ff 0x1ade07e82588577 0x97235cc20703fd 0xabc2e046bb8cee) (w 0x3e412d46bd8552 0xe5404c831e81f3 0x1b0614583d68d7f 0xf5227cc09b09f1))) (q (q (w 0x1a42361c6c106c6 0x8bc25146c58866 0x39c04580a88d8f 0xad41a3408b81ca) (w 0x39e1c98395061e 0xa121a3c40b0509 0xa121b2c36f06ca 0xe421b7c38106f2)) (q (w 0x99c25f43798d7e 0x99425e43818862 0x6ec25e46bf8902 0x1b2616782848377) (w 0x1412365c4350975 0xc542f782850866 0x1b3603281288a0b 0x1b3e16f82a30d3d)))) (q (q (q (w 0xde2368c3270b45 0x6d40d346d3856e 0x119c10184768dab 0xcac2d1447788ca) (w 0x1abc14246d78666 0x1b6614186d28d5f 0x1ac62f786b10509 0xa6400d801101c5)) (q (w 0xcf400582888db7 0xcbc368400b867e 0x1b7614682de8da3 0x168c1ca80990d59) (w 0x4241cb46ad857e 0xae42cd46df863a 0x191617786448b37 0x1af4370c3bb0509))) (q (q (w 0x7f412e46e38856 0x1b9e14b82e68dcb 0x1b12374c3170725 0x6040bb46c58506) (w 0x606168828482ef 0xb92375c2830871 0x31409346ed851e 0xe861d086d28ddf)) (q (w 0x772369c09b063d 0x6e425d46f18746 0x1bd61ee83f28de7 0xe52026c2cd0099) (w 0x67c12d42cd8bc6 0xafc18e83968def 0x1bee0d0825c8df3 0x109a37ec03f000d))))) (q (q (q (q (w 0xef41e446ff87c6 0x69412e43bd86ba 0xed41d882848e03 0x96c103825c8763) (w 0x540e58176840f 0x72e253845a82ef 0x12fa253c62302a5 0x17c0ea470384d2)) (q (w 0x1c1e0f281d28e0b 0x752384c1a104b5 0x2d4096470b88b2 0xfdc385470d8202) (w 0x1c2e03682e687ef 0x1c3e323817903ad 0x75a388c3fd03ad 0x2641c84713803a))) (q (q (w 0x7940ea4099872a 0xcbc19383928e2b 0x1c6603a82e48e2f 0x1c6e1f284730935) (w 0xe161c282810711 0x5e21c4c06703a9 0x61c0bc471d87fa 0x1c860b681d08e3f)) (q (w 0x1c8e12d809704ad 0xa12392c1b708bd 0x1212393c5db051a 0x1062394c4690656) (w 0x184172472b832a 0x17bc1c9472d852a 0x1cc617a82de8e5f 0x1a0c9c19302b5)))) (q (q (q (w 0x181a399c0930026 0x61239ac15d03be 0x24c0034185818e 0xe5419486c88e6f) (w 0xa861508739872e 0x17f239dc3df07e9 0x67c35d45fd818e 0x107615a841c8e7b)) (q (w 0x1b54210473f85ce 0x31c09346d5884e 0x1d0615380de818f 0xb8a3a1c1950b55) (w 0x109a150c2e70542 0xb3c1864745857e 0x59c1ef83f2859f 0x1d260c580e28e8f))) (q (q (w 0x1d2e08080950259 0x3cc3a6c3ad0729 0xc7c19483948e9f 0x1d4e16087518d4a) (w 0x1d56000800501a5 0x1a523abc329063d 0xc543974695851e 0x1a9c3974759850a)) (q (w 0xa62353c281074e 0xa8c14c475b85ea 0x1d76205845a8533 0xcfa2fbc5f70a8d) (w 0x4ec284475f8166 0x1aa209dc5650a52 0x1aa60e981d10072 0x1d8625d83330909)))))) (q (q (q (q (q (w 0x88412b4763897e 0x1d9e11181d08ecb 0x1d943b4c19702c5 0x154c30282370476) (w 0x1d9a3b5c5b104ea 0x1da40b1876b036e 0x16c411b823b0aa6 0x19820dbc2750c0a)) (q (w 0x1d9e096866180d2 0x14f23b5c35b0ac5 0x90c13882050416 0x87c121453d8a8e) (w 0xe5a3b6c183040a 0x16b42a9476f8136 0x1dce14b801e8ee3 0x664342825b0aa5))) (q (q (w 0x9042a3816304e2 0x151a3bac23d047e 0x154c0b18271046e 0x6840cc81890eef) (w 0x1bd23bcc1d703aa 0x6e42b584230806 0x6643bb46f583be 0x1dd429e47778342)) (q (w 0x7fa29ec7790306 0x6e412b84bb08f2 0x1dd611f816304ce 0x90c3bdc20b04ad) (w 0x14f407f87750eda 0x6dc2a382710aa6 0x1de40c1877703a6 0x15bc37a85668a7b)))) (q (q (q (w 0x8dc11e817102c6 0x60c3bb81d30a7a 0x1d4269877902ca 0x60c0e8453d836e) (w 0x1d841c046f58312 0x95c0fd82670862 0x154c0b1819d04ce 0x9cc11b823d0476)) (q (w 0x7ee29e85370bee 0x121202ec14500b9 0x12fc25d83330926 0x8ec0b18267047a) (w 0x6d43b2423d846e 0x8ec0b18267047a 0x1a3c3b3423d846e 0x1d431f453d8cc2))) (q (q (w 0x2f40fd853d000a 0x154c1398537036e 0x1da20fdc223047a 0x8f60eb81d50312) (w 0x1da4139c2670c25 0x14f611e818302c6 0x99c23c86f303a5 0x60c0b182430ed2)) (q (w 0x7f43308479847a 0x36c04e46f3840a 0x19842f980b5063a 0x964105847900de) (w 0x6dc08385f70de6 0x7ec2a382710aa6 0x82c2fc853c81b7 0x9c42a981b70bee))))) (q (q (q (q (w 0x11e606d81fb0a8e 0x96410280750a79 0x154c08380db08f2 0x7ec2fb854704e2) (w 0x157424240db836e 0x7ee01280de836f 0x18fa0ddc1bb0971 0x1cd20ccc1d70332)) (q (w 0x1bc0964479886a 0x65c342825a8a7b 0x17ce2fc812c8abb 0x73a2fcc2050ef5) (w 0x75a0e7c1890306 0x51c095468582de 0x1d862de856a8de7 0x151a3b2c28b08c1))) (q (q (w 0x1db62a9876784e2 0x31a3bac42b08b9 0x32c29e40c781fe 0x1c03a81848eef) (w 0x1dde0cf81070eee 0x12823bcc10704b5 0xec12d44a186b2 0x9623bdc1030252)) (q (w 0x1cce3bd81290e66 0x95a3bdc2d30871 0x19842fb477d84ca 0x9560fa82548eff) (w 0x4a23c0c0ff0251 0x1e0e08385f70cc2 0x1c6a3c2c1a1084d 0x1e043c14787891e)))) (q (q (q (w 0x1a1a3c0c5f700ea 0x12f2343c4d50992 0x1c123bdc4bb0ef6 0x1e042d8470582d6) (w 0xc0418382848f03 0x4c00c81d48603 0x1e260ef81628f07 0xccc364478b83c6)) (q (w 0xb1407d83948667 0x75401d81ac8d93 0x6240c1815d0dea 0x10ac359865a8f1b) (w 0x12ec19984be8d67 0xa2e14583d28667 0xe4a25dc3090509 0xafc171478f81fa))) (q (q (w 0x1e4e06d80e08f23 0x151c3cac4990ac5 0x1e5c1af856e8f2f 0x151a3cbc51704e2) (w 0x9c61388797091a 0x146a3cbc2ab0825 0x160228dc35b06be 0x146e28d852106ba)) (q (w 0x15e42b883610a31 0xd742bf43618a36 0xec0e8451f8a3e 0x12643b5856e8a43) (w 0x1db42b28571891a 0x2343304579848e 0x2f43798793024e 0x15e43b881470eda))))))) (q (q (q (q (q (q (w 0x9d4138824706b2 0x148629081d484e3 0x15e613f86230b95 0x7522c0c48f0a69) (w 0xfd20c3c18d030e 0x67c39b43f589a6 0x170a379c25904b6 0xd141ec45c3874a)) (q (w 0x120e24182848ed7 0x13ba2dbc4430b6d 0xdc02644ef8372 0x1c7600e871c809b) (w 0x1d7a3aec2f50eb9 0x2ec02e475f8782 0x1cae257872a80bb 0x1a8227ec27f09f9))) (q (q (w 0x110439d43c18782 0x39e25580e68d43 0x346068800301a9 0x1caa06ac77f0b61) (w 0x1439e472b8886 0x6d60da84388e77 0x43600080030219 0xa8221cc3990725)) (q (w 0xfe438f473d857e 0xad420b43f9803a 0x1dfe215845e8edb 0x1dc43c9c1010be1) (w 0x1d9c13a80c5048e 0x18ac3ad80e88f33 0xfc02185bb0eb7 0x74c0b8816f000e)))) (q (q (q (w 0x1dc43cc866103aa 0x5c63b3824704ea 0x1bba26ac4d50681 0x10c319479981da) (w 0x1e7624687668f37 0x7540e9816f0df9 0x17aa37ec0970cc2 0x9d4123877102de)) (q (w 0x1b1c116479f8ece 0x159c201879f0d8f 0x15bc13884c9092e 0x1e740b8856b0dfa) (w 0x1d9c13a82470ee2 0x1bf609e852282e3 0x314003803f0d51 0x9d43b381710192))) (q (q (w 0x3a20b8c2470ee2 0x74c02184d5050e 0x3142b18661000e 0x9c405580c9019a) (w 0x91c3b882750ece 0x1e7e24b87668f3b 0x9d412385f10ee1 0x49a0b8c1710f3a)) (q (w 0x10c0d3479d817a 0x1a52211c4230842 0x5bc00347a180e2 0xe3415f84e10d1e) (w 0x16b403182470be2 0x1d9c31b876704ea 0x8ac2f8468f84ea 0x18ac34786550086))))) (q (q (q (q (w 0x1d9c13a850900c6 0x1a3e17482eb0b5a 0x16ec05584d50ac5 0x1c6432a82870be2) (w 0x1a4174876704e2 0x80411640698b5a 0x5240f6815f0312 0x5bc06481990256)) (q (w 0x1e4a100c661000e 0x1a42b28201018a 0x5c43b382470926 0x9d434784470b5a) (w 0x1cc036800680d3 0x9c603986388403 0x15ba26ac2bf0b2d 0x12f21a7c567069e))) (q (q (w 0x13241a7468f84de 0x1a40b881d909a6 0x1a63b3848d092e 0x18ca3c9c5b30af5) (w 0x1e9600087a38586 0x4b23d3c2c10541 0x1e4c28547a9818a 0x15ac3ad85ac8a17)) (q (w 0x1d9c2dd879f00d2 0x18dc021822a8b77 0x16b43b385bb025a 0x18de249856c8b77) (w 0x16ec082863d0b75 0x10822ddc5ad00ea 0x58c359842b071a 0x1a42b581e303be)))) (q (q (q (w 0x199c123863f02e2 0x1bc000816f025a 0x1d9c2dd80c90b5a 0x1be22b842080d3) (w 0x13a034c06904e9 0x19c041404f85aa 0x10d40db86ca82e3 0x91e1da8344836f)) (q (w 0xb9a13ac1f302c5 0x1b3a16ac0730cae 0x1dbc12c43b587a2 0x1cc37345ad8212) (w 0x18f607e83948b77 0x1a9232bc2c3084d 0xf341c246cb858a 0x1d8c3758484870b))) (q (q (w 0x24412e46e78ef6 0x80610081d68dd7 0x10e2226c4290899 0x10c1714439861e) (w 0x424354403b8076 0x12d41e684a88eb7 0x8d611a860e879b 0x1c8a307c26504b1)) (q (w 0x110c3a34763832e 0x111422185828e8f 0x1dbe03485b68ecf 0x106a395c3df0e55) (w 0x106e25781950886 0x1dee03482770a89 0xa1230ac4ad0c29 0x59c32c47938606)))))) (q (q (q (q (q (w 0x12ac2ad465984ee 0x2b428c455b895a 0x4f428045198166 0x6b40e94501827e) (w 0x15223cfc001002a 0x145628c8515015e 0x155c2be87430af5 0x14663b3877b0a96)) (q (w 0x8d22a4c2fd08c1 0x1204300454b82ce 0x164e2c9856a8e87 0x16dc2a781670b05) (w 0x51c2e345b7838a 0x13360b084cc8b8f 0x49a3bdc16b03a9 0x56a078c0f10e66))) (q (q (w 0x9620adc2330462 0xc7433c40f581ea 0x8ce03086108463 0x18fa399c2bf0131) (w 0xafc34c47ab80e6 0x1ebe16082e28f5b 0x17e412247b180b6 0xafc34e42458dea)) (q (w 0x1ece03484d68deb 0xe823dac2ed09f9 0x3c01743a18506 0x82c10780e101ba) (w 0x1ad635a85ee8f6f 0x188a38fc0150e3d 0x11ac25e47b985a2 0x185603486148f77)))) (q (q (q (w 0xf541eb83770601 0x165c16782e28603 0x1ef62568576859f 0x117c30582d30509) (w 0x13d41f083f285a7 0xc2c1eb43e182b6 0x13d628a852a8617 0x1012169c32f05a5)) (q (w 0xe8c1eb83d50f72 0x14ae17c8460880b 0x109c328803f0541 0x118421b83468f73) (w 0xc0c25d434788be 0xafc2104303868e 0xc2423043478856 0x188c1e94309880e))) (q (q (w 0x12ee2078284886f 0xc023b6c76d0d9d 0x18242c1430182a2 0x67c07c45b58b6a) (w 0x1526204854881f3 0x1d7a304c07303a9 0x1b432347bf86b2 0x1f0e01380e28f83)) (q (w 0x11823e2c07303ad 0x1f1e17e840d03d2 0x14422a1c5430a2d 0x144619d85150162) (w 0x19ca3e4c76709ad 0x103c2304673888a 0x23419b80a8881f 0xe741cd84e8866f))))) (q (q (q (q (w 0x13a62c0852e8737 0x2fc03081750ee5 0x12408c41758042 0x58c13a860e8233) (w 0x16641f1858a8b03 0x466136811887c7 0x9b61d480a30229 0x3d21d4c1e90a91)) (q (w 0x9ac0b140f583f2 0x1dce09a85228a93 0x16323e5c4ad0aa5 0x157e2ad855f095e) (w 0x15d62bb84ab0ae9 0x15de29884af0a4d 0x1f362a284af0a9d 0x109a29ac4ad0a69))) (q (q (w 0xb1400346278c4e 0x4e609c85168f9f 0x140428781410a05 0x140e15f86d48a03) (w 0x108a287c4970b31 0x19443d244238856 0x1b5624b87668ca3 0x1e3c12c86a70da5)) (q (w 0x169a353c0fd075a 0xf7c07342938526 0x1b4e08086ee81cf 0xcda027c1bd009d) (w 0x6fc2c941bd8426 0xcde10a85108427 0x1eda1a5c4d90695 0xebc0bd44d982be)))) (q (q (q (w 0x6de0b081b682f7 0x16da1d7c2770ce5 0x9a4353451180d2 0x16de1c6825a8b27) (w 0xd2a320c4410c81 0x11ec0bd434b887a 0x14463b3851082f7 0x19020f3c1e70605)) (q (w 0xf43a843038956 0x19ce15a867e8c83 0x17bc25e86c50905 0x143425685068907) (w 0x1436064864a8a0f 0xdde1ea83770d81 0x1a33fc3a307ad 0xd6c2ab46a783f2))) (q (q (w 0x11042c345558aaa 0x724171458d8b1a 0xc641c846c1884a 0x14d629a85268633) (w 0x155e2ab84ad0afd 0x1582285c43d0a15 0x15522b0c591095a 0x155c2b0835b0f7a)) (q (w 0x155e1d187328aab 0x148217fc22f05fd 0x4e4294452182d2 0x15fe2f186788ac3) (w 0x15ac2c8c5b30a11 0x1ef60a085088f6f 0x1bba2bfc0950afd 0x8a412e47d181fe))))))))) (q (q (q (q (q (q (q (q (w 0x19842fd81288453 0x15843e88561025e 0x198409547d1825e 0x17d2330c12f017a) (w 0x17d433047d3828a 0xd6c3ca45f5825e 0x142402b80068cc3 0x31431a80068fab)) (q (w 0x19409646358932 0x18d630287b70c6a 0x50409486ef0fa9 0x17ec28b8635025e) (w 0x5143db41418c0a 0x17ec0a0879d025e 0x58a0a0c5710c0a 0x994133819f0f82))) (q (q (w 0x17ec06286f3000e 0x96c13385808c6b 0xe4c1cc86868de7 0x18d40678091012a) (w 0x18d624c87d10a2e 0x1f0431980410de5 0x8b2343c19f00da 0x1da217fc16905fe)) (q (w 0x4243dbc25d0c1e 0x1c0fc82ff0fab 0x145c24c86350d0e 0x1a1c00342ff8ace) (w 0x1bca061c0c3016e 0x18d60cf81690216 0x18d40eb80590b21 0x5a43ea4591833e)))) (q (q (q (w 0x164400381f9045a 0x1a061c0db0186 0x3d613480f901ea 0x14a2061c0c305fd) (w 0xbfc06185f5026a 0x50407a85230ae2 0x30e2b580690aa6 0x3e615f865d0131)) (q (w 0x1f0a09ac109000d 0x66c2c041418476 0x9a4078423b8de6 0x1264002875281e3) (w 0x9622c0c49305ff 0x12643a845918d4e 0x18a433380f88c6b 0x160400381f90b22))) (q (q (w 0x1606085813481f3 0xe6426f40f981f2 0x145a343c661078a 0x4bc3ce83050f7a) (w 0x4642a48116860b 0x1bce01380290772 0x52e04f814b01b9 0x135c3a9c4ad0c6d)) (q (w 0x4f428b479d8aa6 0x3bc0958523017a 0x1e7205ec039025e 0x1dcc29440ef8b32) (w 0x3e406180ee827b 0x3e63d185b481df 0x114217807b0619 0x1b40e982e30b2e))))) (q (q (q (q (w 0x16d40d182c3084a 0xb0e3a9855280f7 0x135a0d1c1a30cad 0x126407c442f8186) (w 0x124c2af40f98072 0x195c22684248caf 0x1420186a903b2 0x10bc085803f0082)) (q (w 0x159c077868701f2 0x6840fc825c884b 0xa84033850a889b 0x19842da83c3057e) (w 0x15b2217c0ef085e 0x1b1a285c5690956 0x5a41ad81f90afe 0x99c249857502c6))) (q (q (w 0x7e422685910c1e 0x141c175844a8aeb 0x18cc21080670852 0xbae1f384cb057e) (w 0x100c2ba86570926 0x141e24985868897 0x15d622685830956 0x141e2ac84ad0a0d)) (q (w 0x1c24c844b0aea 0x10be21280ef085e 0x112e06185a10acd 0x157a2bac1a10e89) (w 0x100c249849905d6 0x112c00381090a0e 0xbae0778425085e 0x1f442fa80f50279)))) (q (q (q (w 0x15a41ef856c81eb 0x10be1d68392884b 0x1c1e1807b09ad 0x112e134859080f7) (w 0x16f411786f30295 0x126404f856306b6 0x2dc09e83c30276 0x159c09786ef0ac2)) (q (w 0xbac07780c300f6 0x2de07c84d680f7 0x1404070802f01b9 0x8b4095816900c6) (w 0x25c048808d0f32 0xd6c2de822f000e 0xbac03d80b7025e 0x1e542b380c301de))) (q (q (w 0x10942188548805f 0xee41f983bb097a 0xa424981650706 0x52c11680e1004e) (w 0x1a8c11784750932 0x4bc21e84030b7a 0x4f41e1813b0ac2 0x24404686610ace)) (q (w 0x2dc0178007012e 0x9e17580c300f6 0x1a017c0f50585 0xbc013406381ee) (w 0x9e2b580ef05d6 0x15ba017c0c50be1 0x11042b44027804e 0x164383407b8ace)))))) (q (q (q (q (q (w 0x2de2268006812f 0x159c2b686a10ad1 0x37627f82848187 0x6da070c1e30a41) (w 0x3be21186530366 0x3d60f1816903a1 0x1d4207cc6f70b21 0x52e22680b7058a)) (q (w 0xbfc0d9c6a70c51 0x15a2162c3e7068e 0xb1401340e781ce 0xbae25b86b4858b) (w 0xc5c1428645081d 0x1c17583930d8a 0x9940b181e301c2 0x9c162847901f2))) (q (q (w 0x1dc407787c881c3 0x3841f380270a6e 0x196c3598728858b 0xbfe034855285d7) (w 0x39c2b6438381c2 0xe0c26b40e78ace 0x19c0aa84d88707 0x19140b182e504d6)) (q (w 0x12f4116831701ea 0x8bc28e8007035a 0x2bc160847503de 0x14c423284670946) (w 0x158c22083f107da 0xa1c055830f0932 0x12642b1833f067a 0xb04003802f061e)))) (q (q (q (w 0x5fa1f6c393072a 0x13ac27284f7064a 0xa6c187800b09da 0xb040038317050a) (w 0xf141e482c707da 0xd6c22383c30b1a 0xe541c984990ac6 0x3841c986c505d6)) (q (w 0xe0c01382c508f2 0x12642b1835b0bc6 0xafc285400b8926 0x5fe00580e1872e) (w 0xbac1ca82c10365 0x18d214dc17f004e 0xa6c1c581b309f2 0xa6c1c585c502fe))) (q (q (w 0x5fe1f3802702fe 0x9c0bf80ef0abd 0x11820bfc3e70016 0x142c00541b383c6) (w 0x178c17583928537 0x126414d814b0aaa 0x2c01383c302fe 0x191416f400b8926)) (q (w 0x5fe2c0800a8297 0x5fc2af82ff09ad 0x10401c86328537 0xa6e03d829a858b) (w 0x15b2163c4ef0971 0x15a42b385530e56 0x12fc07b826e85d7 0x1cd41c680070d66))))) (q (q (q (q (w 0x10ac077864d0842 0x9c1f3817f0536 0x272005c4930016 0x1a0bfc1f909f2) (w 0xa6e09786ef060a 0x1b4c14d80bd000d 0xc7c21740bd825e 0x1584023826d0932)) (q (w 0x4ec003813d025e 0xa6e00583c3017a 0x2f409e80050895 0xeb407780e685ff) (w 0x14dc2b3844507ce 0xa6c17f80bd027a 0x173424980270016 0x39e00580bd027a))) (q (q (w 0x3be291813f0a11 0x9b404280290f25 0x25c0238059006a 0xbf4172403583ca) (w 0x158c19e828700ce 0x15c4217830f0636 0x4ec09e8035000e 0x9c09785610786)) (q (w 0x173400580e7017a 0x2e00580bd027a 0x17a2013c2fd0f61 0x10741504035856e) (w 0x109c12885d680b3 0x5bc3d54085857e 0x2f607e811a812f 0x972073c1050d11)))) (q (q (q (w 0x42c3a8413f833e 0x404374426d800a 0xd8c1b480dc8537 0xe5206ec2f906d6) (w 0xd1217fc2c10caa 0xb041364305856e 0xcde19b84f4864b 0xbb6176817b0bbd)) (q (w 0x1ddc12e433d85f2 0xda63aa812c86c7 0x1184159818b0059 0xe0e1c583d2805b) (w 0x18fc0d6815d0e39 0xfc61b683d487db 0x1c3a207c14707a9 0x1c4096441d833e))) (q (q (w 0x193a212c0cb0847 0x8340544447852e 0x135a225c0df01ca 0x150c2a3444d8172) (w 0x15141d7855888f3 0xf1e05c83c689af 0x148c28b81310a51 0xf1605c83c48263)) (q (w 0x1eca26cc0cb0e6d 0x5441ec44e58172 0x17fc2b54307860e 0x4f609e856489d7) (w 0x15aa276c15f04dd 0x7dc3b444dd89ba 0x18a227ac25b04b2 0x67c00344f78b72))))))) (q (q (q (q (q (q (w 0x10ac199841089ff 0xf2605c83c88a03 0xd0a1a0c0b90681 0x2e419f43438172) (w 0x141e05c85b2867f 0xb32005c0b90015 0x4c34240b98172 0x145419b8524859b)) (q (w 0xbe401a86ce866f 0xc3c1a1403586d6 0x5c00682b28a2b 0x74c00a81788a3b) (w 0x74438f81d2802b 0x150e1cc83c68a43 0xb922a4c2d1097d 0xb04003455580b6))) (q (q (w 0x15c6047811a8ab3 0x1c922bfc2e90791 0xd641e44581886a 0x161e1db83d48b07) (w 0xc2081c1030e01 0xa8c2e840318562 0xd642bf42b18552 0x58c13a877c8b1b)) (q (w 0x16ce08383948b43 0x145c2dec35d0789 0x16a60b785a88b9b 0x178e11784c90ec1) (w 0xd041438225003d 0x42400386950066 0x7540cf81e50c4a 0x8e42b785e303ae)))) (q (q (q (w 0x18142b385b102be 0x145c05780690aa6 0x154c11e852901b6 0x8f2019c60500d2) (w 0xcc1af856f0472 0x16c430280690aa6 0x15aa019c0db0a2e 0x7e437540af8a0e)) (q (w 0x8e609b8516844b 0x1c0fc82250459 0x18140b487c50f82 0xd0603485530b62) (w 0x94c003807300b1 0x134c267822d03f2 0x67c0c885b102d2 0x16630280690aa6))) (q (q (w 0x12342b7800b0b7d 0x42404a8393092e 0x16c4264801b000e 0x159a283c0690aa6) (w 0x141c24b805907be 0x67c2d884930ada 0x16630280690aa6 0x134c26780730e7d)) (q (w 0x25426845078c0a 0x141c003800b0212 0x154c0cf81910992 0x12342b7860500d2) (w 0x62c00f44d18b62 0x7e400380730ef6 0x159c1ef84d1045a 0x15a42b68059092e))))) (q (q (q (q (w 0x67c2d881690926 0xd0430280690aa6 0x1640d0834080b3 0x16630280690aa6) (w 0x1a42a9867504ad 0x1a4085855282d3 0x154c02c85b10476 0xad4318423b80d2)) (q (w 0x6c0c882e7092e 0x133c0b787c500e6 0x124c2b4856d09a6 0x154a1a0c6050b62) (w 0x181402c80690f6e 0xd0400387370122 0x89416680068683 0x1a42a983410342))) (q (q (w 0x15ba112c5b10c0a 0x1b411542cd8016 0x1a42a98225033e 0x1f12112c5b10c0a) (w 0x5a40fc8007044e 0x154c302823b00b2 0x19e2113c5b100d2 0xb942e785df062e)) (q (w 0x2c2b283f5050e 0x5940b781cd000e 0x15a413a83df045a 0x15b411381a1032e) (w 0x8ec24684930ade 0x16411284970ace 0x181403485530992 0x14ac3b040598b62)))) (q (q (q (w 0x4243128163031e 0xd7c266822f0992 0x36c28b848d0ade 0x12642b180330392) (w 0x154c30280590446 0x16c424b856700d2 0x63c0058564831f 0x15bc24b84c90006)) (q (w 0x36c2d8848d048a 0x1a42a9860500b2 0x36c039800681b7 0x126411185630066) (w 0x1642d88605092e 0xe4110825c8067 0x1643028033033e 0x36e03485530b62))) (q (q (w 0x16c40eb821f02d1 0x67c02c80db039e 0x181403485530066 0x60c0c481d48067) (w 0x3fc12e86250ed2 0x1e0409185f70126 0xcc0348553018a 0xf34152871880b3)) (q (w 0x159206dc5cf0bb2 0xcc26480db0b7a 0x36e1cc812f0a2e 0x1c6c1c483fd0565) (w 0x61c01581e105ee 0xe8c3db83a702b2 0x12d406d83850e5e 0x97412c81110342)))))) (q (q (q (q (q (w 0x3fc19d86790596 0x2d42fb80950126 0x154c06287810246 0xae02c803300d2) (w 0x7dc323855d02c5 0x1a541dc405984ba 0x98c12c82090236 0x1a42a9816303da)) (q (w 0x78c0574093809a 0x3542ae87830126 0x47c39d8007025e 0xcc03485530f02) (w 0x2ec0ac85090bee 0x1e0408f873b000e 0xcc2fb80690aa6 0x1f438c40938aca))) (q (q (w 0xd7405c87830126 0x6c09784c90aca 0x1cec00380bb0a2e 0x1a42a98781023e) (w 0x24e019802b0bee 0xf3c2ef824b0c85 0x1c13883a105f2 0x154c3c0811f0e76)) (q (w 0x24c2fb803300d2 0x190a049c02b0676 0xcc1e785df062a 0x1592057c0690aa6) (w 0x9c417480af077a 0x1e0409785f70992 0x145c04980690aa6 0xcc01580070176)))) (q (q (q (w 0x2bc0cf8058815f 0xac06a85f70126 0x1a42a98781023e 0x7dc0b140598066) (w 0x1bec2ae86470d72 0x47c02c81a10e12 0x154c2fb878101aa 0x166015803300d2)) (q (w 0xcec13640938926 0x16401580c9000e 0x24c01980690aa6 0x24c02182288127) (w 0xac06480070bf6 0xcc034855300b2 0x154c08384230057 0x1a02cc03300d2))) (q (q (w 0x17c40bf40938c82 0xa6c0478691083e 0x15941d185b30c86 0x7e412e848d059a) (w 0xcec26480590126 0x154c083802b025a 0x124c24b803300d2 0x1a42a981070be6)) (q (w 0x15b2015c02b0066 0x123c2b34059890e 0x2be1e285648127 0x1e0206ac4910ac5) (w 0xac3ca40db8932 0x47c248873a81ff 0x1a42a984d901b6 0x158c01980cd0bee))))) (q (q (q (q (w 0x150c1ca40db8056 0x36c07f85f28223 0x154c01981070066 0xd8c2fb40db80d2) (w 0xac2b180db0932 0x41c03485530066 0xae03485530066 0x12f2019c1f104f1)) (q (w 0x1d2c18f40698416 0x3c38e82b281b7 0xdc027400f82f2 0x5c2041c2e30106) (w 0x13742b240ff83ca 0x15b432c85468237 0x5c629b81698ace 0x180427580dd0de1))) (q (q (w 0x13aa0bcc4950916 0x46a0bfc6010de2 0x1b43cd418f8bbe 0x6a60d481ad0002) (w 0x6ac33d80010f35 0x57c0f682d4839b 0x15b40198546839f 0x154c2fc86128413)) (q (w 0x8bc246848702d2 0x5600a81d082d3 0x87e206818908c1 0x8862c0820b02c5) (w 0x78c111c2eb0a6d 0x1204259861302c6 0x1154254848d0912 0x121c21484350856)))) (q (q (q (w 0x1a042c08162844b 0x73c1374227897e 0x2140878007034e 0x12f41ca8099084e) (w 0x11fc32882bf0862 0xbcc0c786af0d62 0xe8c1e983d50f6a 0x5e433184890236)) (q (w 0x64c27d408582fe 0x11dc23384190406 0xcfc28f83df08ca 0x16cc3ad83370a6e) (w 0x158c26284c304a2 0x154c3c68170831f 0xc3c0c74171845e 0xce20c7c6690e72))) (q (q (w 0x296084838f014a 0x1cbc31483170d71 0x63c16c81d5014a 0x60c0b88593064a) (w 0x82c0b1817d0482 0x127422984570952 0x12242b38487091a 0x6ec25e832102f2)) (q (w 0xa0c14086b10852 0x5fc23f865b0ad2 0x12a2052c0850de2 0xd0a0b8c40d043e) (w 0xb940948287066e 0x6a4290822282fb 0x58c25486bf08aa 0x10a405281710442)))))))) (q (q (q (q (q (q (q (w 0x1ac425e81bb0cb6 0x1234140828308fe 0x5fc0bc84870912 0x8fc25440a5810a) (w 0x1d220c7c7430307 0x11840c78163043e 0x36c0ab817c831f 0x2540c7802d05ba)) (q (w 0xc3c18f808f0006 0x19142b1848d0726 0xa143ae84350816 0x5e42438379056e) (w 0x2140bf86f1014a 0x8941178208811f 0x4042a981b10a52 0x147434a40db8cf2))) (q (q (w 0xe3c06d800702af 0x1d742058461011e 0xadc16082bf050a 0x123405283790c8a) (w 0x2142b1817f090e 0x1b4022408f82f2 0xee16086550076 0x16b429482090aa5)) (q (w 0x121c2b1848d0c56 0x1c254822f096e 0x14423081eb0076 0x5c40bc83ad0756) (w 0x55c3ae84350962 0x17bc17a817f0816 0x18fa022c085011e 0x1141c682dd0c4a)))) (q (q (q (w 0x7ac11f802d0076 0x5c42548163001e 0x10ac230815700a2 0xbd420584350962) (w 0x17bc1d583ad0eba 0x12342448085011e 0xdec08d400f82fe 0x13e4347402d89d6)) (q (w 0x7ac0af80070e52 0x1e8409080750726 0xa042d3860b02a6 0xb4157845b086a) (w 0xf5c1bd82a30ba2 0x3c1be83a30552 0x154c13480bc8077 0x57c00180a70ede))) (q (q (w 0x76429b81eb00ee 0x15c41c9404580a6 0x58c135800701ee 0x15a402281e300e6) (w 0xe8c1be803b0bc2 0x174414085a70c16 0x10d402682c10546 0xb415482af08b6)) (q (w 0x1aac2b3403b801e 0x1314261856d0912 0x17442b482b50852 0x116c01d86010546) (w 0x3c157802d0552 0xee01d8601090e 0x116300821f0441 0xa8c016803b0295))))) (q (q (q (q (w 0x162016c00f0502 0x15a42b3841707be 0xad426284c30912 0xa141dd8429057e) (w 0xee007802d056e 0xb94087812102a5 0x180417c83d70c46 0x17bc19884bd0076)) (q (w 0xadc14283270e5e 0x18fa01dc02d001e 0x106c0038537003a 0x54c14d86430aa6) (w 0x15a41eb8623021e 0xeec21483270c02 0x14da026c331097a 0x154c0d6841b03ae))) (q (q (w 0x145a028c5690c86 0x7402885290782 0xdbc2b184890532 0xa1c16b82dd009a) (w 0x10a421a872f0076 0x17bc14283bb064e 0xb4007835902f2 0xafc16082b7056a)) (q (w 0x13ac2f4811a8077 0xee00782b70076 0xe8c1ba848706f1 0x3c0bc84eb0236) (w 0x141418f404d8076 0x17bc3348099064e 0xec016800f02f2 0x264003400f809a)))) (q (q (q (w 0xbe41d1869d05fe 0xec026800f0c02 0xa1c15b82de801f 0x14a428b85630782) (w 0xf4c1ac836b0bd2 0x3c1eb81510292 0xe1c03c8292805b 0x9fc141843308be)) (q (w 0x13634d86e08077 0xa8c028c0790b4d 0x14da03cc2850612 0x13c15a841b01fe) (w 0x9e21480270722 0xc9c25e82650aa6 0x10d40b180790662 0xec3718569009a))) (q (q (w 0xb427583a90062 0x5440a783d30466 0xc2016c00f07ae 0x9bc086802702be) (w 0x5440a781490aa6 0x15a41dd8435001e 0xf5c3978331097a 0xc9c14082830dc6)) (q (w 0x20a013c4eb07a6 0x58c030802303d2 0x9c33c8265000e 0xeec34b84bd086a) (w 0x53c1408331064e 0x13ac06e83b5001e 0x8e01683d707a6 0xe1c15180510c15)))))) (q (q (q (q (q (w 0xf4c27580dd0046 0xb400783d702a2 0xdd43da82848047 0xb4011836b06f6) (w 0xd943b6402387a6 0x10cc21484c50986 0x15a4243856d07be 0x89c24485670856)) (q (w 0x1804007811b0f8e 0x4417240278046 0xc5c00380610106 0xa1434f83390d2e) (w 0x12a420584550916 0x9ac1078489004e 0x58c3a184bd008a 0x1f1c11384350866))) (q (q (w 0x3c01186010236 0xbf417d811a8047 0x7340b44027801e 0x12c40f284a90a6e) (w 0x122423085c1096e 0xe9c205875d03ce 0x1804013800f0bde 0x122c01380230236)) (q (w 0x9542a9402d8c02 0x18433d80070ede 0x169c2aa838d00a6 0xa142b482a30296) (w 0x764219842b096e 0x1f1c19781e702c6 0xb4c0f285370c02 0x3c0138023005a)))) (q (q (q (w 0x46c01681cb0236 0x8c1d180270c02 0x199c3c3400f804e 0xecc362402388e6) (w 0xedc0a183d4804f 0xc61d1828a805b 0x12a201dc40b08c1 0x114c0b1848100d2)) (q (w 0x13628884d6808b 0x1132027c7670899 0x14dc3b386130abe 0x1484027853680a3) (w 0x1a62f784bc809f 0x3c03cc07b0899 0x12cc391804c8107 0x14dc30b84a9000e))) (q (q (w 0x1d4035807100ca 0x5c2026c1d900a6 0x2160b184e10962 0x58c142847f02e1) (w 0xb0404280070d2a 0x21624584fd05c6 0x58c206804d08c1 0x12340428075039a)) (q (w 0x21621584890916 0x23e14285ef0535 0x14dc09785cd0a31 0xe64026870f0252) (w 0x189425e8563035a 0x12a40ec820b047e 0x404047840b08c2 0x1bc4246800f000e))))) (q (q (q (q (w 0x10ac244848b09fa 0x1eba026c0850902 0x14fc19c408f80d6 0x1a4172820f0036) (w 0x1a6403882850bde 0x214240804d0f42 0x1224047848b09fa 0x2163ae86b0809b)) (q (w 0x157c2548455009d 0x58c35f820b035a 0x12f42d8842b001e 0xb0421a847f02e2) (w 0x121c34f82850bde 0x122c27e8085091a 0x12cc0b88162809f 0x734028408f886a))) (q (q (w 0x3c047816303c6 0x16c4215848b090e 0x1462308435091a 0x23e1c5838d0139) (w 0x23c2d6855f0105 0xc7c32a867c8107 0x12f40688083000e 0x814106820b047e)) (q (w 0x55c02884810952 0x16c402782810816 0x21421a842b009a 0x121c246848b09fa) (w 0x12dc022404d8912 0xbbc17a86b1086a 0x10d41994045809a 0x134022816305ea)))) (q (q (q (w 0x13e007844c808b 0x1dd403d80518a16 0x121c23f84a90312 0x134022840d0c8a) (w 0x1ac2022c02b0912 0xbd410584a908a6 0x1204034848105de 0x11602682f5008a)) (q (w 0x1132026c4410af9 0xdda041c00f0056 0xf12042c5790762 0xcd4054408f801e) (w 0x6ac33d8368813b 0x29e0a385d4814b 0x7fa05ec1070bb9 0xdf418340db8136))) (q (q (w 0x1f1206ec3010bb2 0xb6c1ff40ff82e6 0x194a087c1d508c2 0x534042411b8342) (w 0xffc0bb82e4810b 0x536039877a8243 0x7720a8c4450b55 0xfa41ff4157868a)) (q (w 0x3c2724169891e 0x1d4388870e82e3 0x5dc02183ec82ef 0x5de03a82e505c6) (w 0x20a0bcc00f0791 0x4e42b2417d8b6a 0x40c0d286768273 0x5fe25a83928207))))))) (q (q (q (q (q (q (w 0x63e235846904b2 0x64e0ae84350c0d 0x1120d2c1e30e41 0xd6c1e241a78dc6) (w 0x6b605983428353 0x19142f786d70cb5 0xafc3dc41b185ea 0x9601280e28377)) (q (w 0x6363bf818d0b81 0xb4a0e5c7cb0ad9 0x1e240e841cf8b2a 0x14b20ebc1f301ea) (w 0xcfa0f3c5610272 0xb920f4c3c50872 0x16bc22642038afe 0x13b42eb4205823a))) (q (q (w 0x82e00082c48413 0x83e17382c905c9 0xb9210fc2f90cfd 0xd6c1e4422180ce) (w 0x8961d586d88447 0x9ca113c2510eb5 0x12ec3b2422982c2 0x8b606484228457)) (q (w 0x1a2117c4990649 0x6a2034c28108fe 0xa541ab423b8732 0x9062558568847f) (w 0x9162a984af0ad1 0x142a125c42f0279 0x121c28542558926 0x9ae13486b684c7)))) (q (q (q (w 0x9b6097867f0ac9 0x97409485c90cf5 0x4bc133813d020e 0x964083813c84e7) (w 0xf0c135827304eb 0x1422136c24504da 0x4ce29185290266 0xe8c05e81310602)) (q (w 0x2f6135812f04e6 0x175c25f847b0301 0x2f413a83a308a2 0x9b4097850b04d6) (w 0x36409c40bd848a 0x4e6141817a81b3 0x5420bdc3ab0d89 0x136c005415184ee))) (q (q (w 0x60613d81c28017 0x1922136c27b038d 0x140814273888a 0x2e24e800a8207) (w 0xa22139c27704e5 0xc44044821d07de 0x9f427184f109ce 0xa7c1e2839d0646)) (q (w 0x9d60c784728113 0xf4a13bc0bb0a79 0xd841d184b909de 0xcec0ea833f06b2) (w 0x142c0c78023061e 0x4b400c80ab0676 0xcec069850b090e 0x8a0c7c12d04aa))))) (q (q (q (q (w 0x4b40c7809502fe 0x96428584870676 0x2920bfc10700ea 0x41c310825d04ce) (w 0x29619d825502fe 0x15bc2df835b0171 0x18a40218395090e 0x97405e850b0986)) (q (w 0x2d42f84043820e 0x10c0cf8277000e 0x914052810704ba 0x296131856e8087) (w 0x151a05ac10b027d 0x121c2b740b98ebe 0x5fe18781ac827f 0x63e0ee82ed07a5))) (q (q (w 0x11ec15b84a70bd9 0x1efc18780230722 0x142c1d1826b031e 0x127412280430676) (w 0x96612a8547014a 0x13cc0048089093d 0x180c23a8523000e 0x130c18780230f1e)) (q (w 0xcec05e8463099e 0x9542a380b3093a 0x91411880a506b6 0x151c3af80098a16) (w 0x9642b2835b04aa 0x9642b2823b014a 0x22605280bd0986 0x130c1cc81a90b7d)))) (q (q (q (w 0x128205ec0a5017a 0x11d406e818f08f2 0xc3c00480230aca 0x127419d850b0986) (w 0x2f40448255014a 0x2412a80b88013 0xd6c0c785648013 0x142c05e800906b2)) (q (w 0x3540218529014a 0xf439c40098a16 0x1d5c1cb40238072 0x173c2d24043872a) (w 0x2262e882bf0bbe 0xe642e783c70ac9 0x9dc3868006814b 0x1f4341879e8173))) (q (q (w 0x7407482e5071a 0x3cc2f5863f02b2 0x14fa05ec075020e 0x8c603a82e304e2) (w 0x13bc1c5870302b1 0x1e0c31f80e900fa 0x8c42f8853b0036 0x8ee03a874b000e)) (q (w 0x41c1c7862d0c7d 0x1d43a580070476 0x173c21781588477 0x1e0c31f807d0c86) (w 0x2e410b853b04e2 0x95603a85f10b92 0x86c0f8805908f1 0x8fc2b180b1043a)))))) (q (q (q (w 0x154c28b80bd07a2 0x741728165023e 0x1d431f816f0a8e 0x2c60158255020e) (w 0xc3425281bd0049 0xd6c2b780450382 0xf241ac83570ac6 0x2c402e81470aca)) (q (w 0xb94107838d05d2 0x3c31f801d01d2 0x4bc079810700ea 0x292012c255023e) (w 0x943c885a305d2 0x9603a800f025e 0x6400d864f0c7d 0x41c012864b014b))) (q (w 0x7a2012c07504aa 0x3c058c56506ba 0x2e428b812f0156 0x1d42f881850ac6) (w 0x942f585c9000e 0x9400386790746 0x17b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15704932475),(5,1035928528602734689),(7,129),(10,8486322025807343861928),(17,114912388046987),(18,945852139686674567),(19,1117025764669923533),(21,63),(22,123709554942109),(23,824254949747802259),(24,132506252411092),(25,4243142982560129671199),(26,1121528813803282649),(29,1121528812326690992),(33,1089988771125084306),(34,16712081624),(38,1053965465556934752),(39,8188182590),(40,133056611336254),(44,2039922),(46,87421443252359),(49,86322065784966),(52,16711852220),(55,8892389113699277291697),(60,1053968765232824382),(61,15705358447),(65,999534),(66,132506251927705),(68,133606435201222),(69,534854176828936409132123234440),(71,53332488683552),(73,1990758),(75,8633913996643820191879),(76,14765605011),(78,995394484165582994),(82,6862977008377401524359),(83,15100797081),(87,1008876691449905184),(88,67705528072102519532363798),(90,102816284008587),(91,71031291808897980798419078),(92,6457076582811759132810),(94,945858737830355082),(97,1089999768119722022),(99,968376734960574611),(104,963870386419859607),(106,1990742),(108,123147517157401),(109,1089987120515678387),(110,15100747921),(112,133055001084027),(115,10671538315),(116,111063963394207),(119,85771571437601),(120,102815075917981),(122,1085468127255675049),(124,6936818045462168944774),(127,127005338452103),(129,73148682898672905106964619),(134,837756402579759239),(135,72846340961487379557114022),(136,7453178230496528302112),(140,8117346603139205382289),(141,1085496717980688559),(144,70126220951338424229871793),(152,86871888822305),(153,86871888756769),(154,102814740201606),(156,1094506666551681237),(157,123155906691105),(158,123155906789409),(159,1990776),(160,65288746528713412862705809),(165,132505379881158),(166,96768768680071),(168,463901001410535466),(171,1085491220020125900),(173,1842038771873669164),(180,1053969871657287846),(184,8188182587),(186,1040432129505370247),(187,70729835130760067888177286),(188,53332220182560),(189,136355684163789),(190,131957100691578),(191,950307354829053983),(192,4058499894839557218318),(193,9187577554574280925337),(194,118208171499662),(195,128104850071694),(198,132506923434153),(199,1094503367412777176),(201,1117025214175510701),(204,6862977020473640075402),(209,129207784300683),(210,1085494515534741673),(211,136905372819660),(212,4722911471757045719072),(214,391858252256043039),(216,16175161553),(217,1085495067505189033),(218,1080994218401956011),(219,1117025764669620397),(221,15772434571),(224,1099010266179010764),(229,16241868923),(230,8634112172069787893931),(231,132505983983792),(235,72844680538322124993282214),(238,132506252443864),(243,123155906756641),(253,65289410570967669760229511),(256,96218677297298),(257,7305550234711323508768),(258,576527829895143455),(259,102816485294234),(260,9003024520152545042588),(261,126458199761035),(263,13758939278),(265,131951059410991),(267,15772303514),(271,16175079584),(272,114362498277521),(273,4722911471756710117408),(274,16242098381),(275,851283145722814619),(276,1089973926376087722),(277,8892344070006086434985),(278,100615985512583),(279,133053457817739),(280,950373882329817223),(281,127007552839815),(282,4464503913093844484121),(284,83565098557457),(285,579423646016770605448151892106),(286,6899915548466227757198),(288,15704481907),(290,15704998011),(291,1013431426757615773),(292,16376365165),(293,1008921775856369697),(303,950326599302791218),(309,12550815901),(310,4058495388490882342926),(313,463901001343385614),(314,8966135548799899549850),(332,1035947225669755014),(336,13557252238),(344,15772360905),(349,132506923581645),(353,12483747963),(355,1099006966704513201),(359,8855446083206707806350),(376,14228791441),(385,517972787932512298),(386,123709622509771),(389,1085491220019675281),(396,133605428486346),(402,133055269789835),(411,963870386419859479),(414,133606368092369),(415,48384350765078),(418,123709622509772),(419,16175161570),(421,544997684567400496),(422,8634089657372669255884),(423,74961886894903797318549552),(426,1094477526070542490),(432,1117015867252736089),(439,136903761952921),(444,1089992070465749194),(448,129207381745837),(449,1013428677575835851),(461,1837521980522823709),(471,463901001410535438),(472,123709890822301),(476,14832697501),(477,15839469781),(478,4722803379867624931353),(479,436896997308620825),(482,576514084792107040),(483,576514084792041504),(484,576514084523606048),(485,10671480878),(496,20106885903320517882488529357302497318),(497,1094506666081501295),(504,1013430876867133593),(507,8892380109248801398926),(508,128106460790951),(514,1117025763595649177),(519,1013430876934234265),(520,9150670557827942711496),(526,69520134529876093897367686),(529,87421510402183),(530,118208171556999),(535,14094147738),(539,1013430876397731993),(547,129208119574663),(549,534854175943384603354314457224),(550,70376932360254),(572,136351656902713),(577,9150675064174335721653),(611,132506990485703),(618,15772229774),(623,14765211787),(626,70376932360251),(628,86869069840414),(633,396364600662482975),(634,8965964399368870363290),(635,73450877460084016599351430),(638,126458200195277),(639,842269349062525062),(640,9150670557278186832060),(641,1058470169729679498),(645,16242262139),(646,100616052662407),(647,131953677680751),(649,851282596235452572),(650,116004315774998),(653,1117015863091470423),(656,8597218666330316988586),(661,132506722246832),(666,1089973375009251358),(668,1053965469784858720),(672,133605092835482),(676,120960306487484),(677,36573806464468972835561497),(683,15772426387),(684,13624295558),(685,128655343706227),(698,129207784399023),(699,1053944577990287390),(704,132505111339181),(705,977351494393790496),(706,15101214874),(707,123709554950301),(709,131957100232815),(710,977396026695229472),(712,6936818045460759527558),(714,14832836817),(715,13557637262),(716,131956831797359),(717,129206374768782),(718,119311441690777),(719,4722803380417380745247),(720,842273747176341672),(721,15772385490),(723,119311240315022),(724,8670811988390866698375),(726,111063292403859),(730,131957100691567),(731,995407130697097386),(732,1094477525801844870),(733,127007150432391),(735,1810528),(736,132506923630800),(737,123705796829338),(738,132506923581642),(739,1013424278857834649),(740,96218006151322),(741,1085491219751575712),(743,15101305041),(744,15772287174),(745,127008023068814),(746,15100805273),(748,15101305032),(749,1679514),(751,15101231313),(754,129207717478605),(755,1859799),(756,136904298930380),(757,10671579270),(759,1810632),(760,96217939001494),(765,102815008776326),(766,118208238706835),(769,14765670539),(772,96768768655495),(774,1080987070167130256),(775,102816485359770),(776,127007552815239),(778,517946946456313882),(780,87420973473930),(781,968384980358119562),(782,65289669010057027776749704),(783,118208171532426),(784,103366643826847),(785,123709622419609),(787,581900130225916991576643780622),(788,8633918497494601515146),(791,10671505551),(793,1035945575596540038),(795,1499250),(796,114359343890567),(797,123708816728209),(798,120959836577949),(799,8633913992245169733770),(802,16174973137),(803,96218677321870),(805,87971601760391),(806,129207784136843),(807,15772205198),(809,132506923581610),(814,1058470172078719165),(815,123709487792275),(818,16242204855),(819,1859767),(820,14094516424),(821,118211057238163),(822,15772434637),(823,129207046324366),(824,109411541598346),(825,8744670988740275822690),(826,12685107368),(828,120960373448851),(831,15101198496),(837,13556654151),(838,788221204657979531),(841,1103514963975757970),(842,132504641192071),(844,13960298631),(847,1035945575999684808),(848,517972787932479526),(850,115462278439051),(851,842273747645841542),(852,792729753094414482),(854,15772385488),(856,136905037021384),(857,132506923532469),(861,8929066404872709161106),(862,132506923507913),(864,8707921663066107158703),(865,1085491220020125856),(868,129207381500043),(869,129206710657163),(870,87971601793169),(872,15772360917),(874,128655142281263),(875,16443597013),(877,569517707961641409315949715604),(878,127007553306825),(879,133604220297363),(881,132506923507916),(882,1094477525197996179),(883,74962330121231250302075052),(886,114362699333767),(887,824246703410593939),(888,16175079640),(890,132506923573383),(892,133606434619539),(893,1058448728716075162),(894,85768416796697),(895,1094503917571096746),(898,792729753027223687),(901,111063963394187),(903,8486322025257252274310),(905,896312544523829383),(906,1085463728604979342),(907,14564368538),(915,127007821717658),(918,118211459817607),(920,132504708784326),(921,15772385427),(923,98416425255046),(926,15771844750),(928,65289410746611903719719060),(930,15772434602),(931,4243233079294842822703),(933,116009148244110),(934,13557276826),(935,13557293213),(938,963870386017198219),(940,133604354621594),(941,842269899086971035),(945,846779546028318867),(947,128658296397871),(949,1013428127618662560),(956,103366643761311),(959,132506923434160),(962,1058470170803527855),(965,132503232192687),(968,15772287118),(971,1117024664621293736),(978,1058472370631721099),(979,10335928459),(980,824246153319178382),(981,8633913992245169700999),(982,15772287111),(986,126458938441933),(988,129207784521867),(989,133605428265139),(997,12483256435),(998,1053944579600900150),(999,129206240559238),(1001,842260551761551505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2565329,get4 s2565329 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2565329 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85c1c985cf02ed 0x158c05e80b10bd6 0x614055812f0a2e 0x17c42e480b9005e) (w 0x3c01285eb000e 0xd3411d402580ea 0x3a4107864f0716 0x8c42f880b90036)) (q (w 0x9403a874b000e 0x7b41958208805f 0x1b6a058c6f50bbe 0x57c0c480a90b06) (w 0xba4007860d03da 0xc541f340a98aca 0x2a422b86450842 0x66403e80b102b2))) (q (q (w 0xa5c00e81d50c7e 0x8c42cb82e7052a 0x17ac0828025071e 0x1d4083810101e6) (w 0x1e9c0174025825e 0x292012c075004a 0x4ac08385eb020a 0x9603a80250252)) (q (w 0x1992017c44309c9 0x10f42b3407d88c6 0xb5c03740a58ad6 0x1514256855080df) (w 0x2c607785648153 0x4bc05d800d0255 0x2f624381ca8173 0x1132074c0fd0b85)))) (q (q (q (w 0xbec3b540ef8a16 0x111404140f38c76 0x3c1a7856a82b3 0x39410680de82ef) (w 0x6662858082830b 0x125c2da41bd8702 0xe0425f8435037a 0x6f624983a304ce)) (q (w 0x7a628581f70011 0xee14286450075 0x7b636882b10509 0x14da104c5e7084d) (w 0x6340f541c98392 0x6a409f418d8efe 0xd6c19f413f801e 0x836238800883d7))) (q (q (w 0x241c9824f0f75 0x4fa106c20d048a 0xe8c1d6862f027a 0x158c10683990b7e) (w 0xe401e80050a82 0xc740808216827f 0x124c2a3420d8c5e 0x8c6001862e8437)) (q (w 0x111411dc0730a6d 0x16342e8423f8ace 0xba415f8110849f 0x3c04485650ba2) (w 0x55418a844a8223 0x2f41cc863d0b46 0x20c2b78517078e 0x158c1e4835b06ba))))) (q (q (q (q (w 0x1594174824f0922 0xafc04480610ba2 0x340098003001e 0x5c247823f0462) (w 0x86e0d6821a801b 0x4ea11fc17f0a8d 0x8c400b808900c2 0x8dc0b1400d801a)) (q (w 0x18e01c8062802f 0x85a118c5b90df5 0x86a11bc00d00c6 0x4ec088c111050e) (w 0x1c36483a500b6 0x18c11b830f063a 0x18e1068529001a 0x14a402d81330221))) (q (q (w 0xe5c1878063041a 0x1be40034111807a 0x15ba088c00d0222 0x176210dc5bf0352) (w 0x2242f286230e82 0x168c097813d0262 0x3c05e821a8113 0x1142b7421b8732)) (q (w 0x3c1e281a906b2 0x86c22680a50b7e 0x2442d183990112 0x1c18e8109011a) (w 0x3c03181110072 0xfac106800d0056 0x84a006c0d50126 0x159a031c2fb05f2)))) (q (q (q (w 0x1cf2044c49502b2 0x3c226850b020e 0x159c22284910056 0xd14057408d892a) (w 0xb741ab839906b2 0x19ac18d8679056e 0x187c2fd80c7025e 0x23403580710c5e)) (q (w 0xafc313408d801e 0x179c01580890a16 0x159c0b384450922 0x14c24c8547092a) (w 0x24e0e5844c8113 0x15a42b584030e8d 0xa54396864f05fa 0xb9417e856a815f))) (q (q (w 0x1a843a382870806 0x12442b6848b0ade 0x151c24a856702ce 0x4d428140c78932) (w 0x31c2b4873d0c9a 0x122c2b785e7015e 0x12642a384950ace 0x2be0df84910ada)) (q (w 0x142c063c2bf0cdd 0x19cc22e40d58922 0x1d1c143840105ce 0x1d142b480c307be) (w 0xebc0c881d90426 0x2bc284805504e6 0x12442b685e701aa 0x12542b38167088a)))))) (q (q (q (q (q (w 0x22429484990a8e 0x22404680928113 0x159c015800f088a 0x8e2044c491092a) (w 0x167a046c509010a 0x2fc28b81e706ba 0x24e2b2811d001e 0x2be00780d90779)) (q (w 0x10a422486b102ed 0xf7c0b2841707e6 0x5d40108567003e 0xad425580af0a2e) (w 0x1842b580930aca 0x24c15f85688127 0x125c05240938ada 0xbf417b82fb0126))) (q (q (w 0x83c17382e505d2 0x14da049c00700c2 0x159c05284450e2a 0x30e0308790815f) (w 0x10c40718141002d 0x7b43348421065a 0x15941df8517050a 0x166c06182fb05ae)) (q (w 0x6c03083e70ac6 0xa1c14b828f0022 0xa5c00e80af01de 0x184007802b0126) (w 0xc0a008c563000e 0xba40ca8699056a 0x154c28183c90ad2 0x3c01281070a6e)))) (q (q (q (w 0xa5c2b383e70ada 0x158c02e851706ba 0x145c2b2835d0406 0x174211812f0292) (w 0x4429480c90a1a 0x158c0038061001e 0x15a4122802e8023 0x761dc85a2802f)) (q (w 0x5a008c4930021 0x43200bc553001e 0xa0439e8315003a 0x5c04b8536803b) (w 0x199c0374017800e 0x193c14b844d014a 0x754007802b0f22 0x5c003807302de))) (q (q (w 0x199c281405d8586 0x16a200bc01700ba 0x10ac109405d80e6 0x108421381910386) (w 0x125c2b383e7088a 0x10c083852900aa 0x17429b82bf0926 0x5c28480070056)) (q (w 0x125c03c40118022 0xac00884930a16 0xc9c06f4011801e 0x1762498198802f) (w 0x1be00180010021 0x15cc2c482230af5 0x1e62cc808280e7 0x5a049c0130c71))))) (q (q (q (q (w 0x12640374017865a 0x1644333865c812f 0x25c15f822f072a 0x8bc09a84930a16) (w 0x124c0e580970926 0x2540488216815f 0x4036841c8123 0x3260a780f28187)) (q (w 0x6da06ac1bb0a05 0x43a06cc18d0b02 0x38e204816d03c6 0x12fa077c43b009d) (w 0xfe417240f3871a 0xc2086c46103aa 0x20a018c2810d7a 0x12442b6410f8886))) (q (q (w 0x1af41dd83868223 0x123c2b641418856 0x1c04d8216829f 0x1de407384230356) (w 0x145a073c1070c42 0x118c24d40ad815a 0x486090846082cb 0xc00485b90a15)) (q (w 0x1b942b6416d800a 0x4c406e813282eb 0x8120cac13d031b 0x68c06a4199801e) (w 0x72e0fb856c836f 0x15b20eac47d0ad9 0x118c24241ed88e6 0x80e2dc856c83ef)))) (q (q (q (w 0x15b2102c46307d1 0x118c0ff420d88de 0x86e00784a283ff 0xc7a111c3150ad9) (w 0xc742b6422f88c6 0x8e6238856c846f 0x113a127c46d0ad9 0x7f42b64255801e)) (q (w 0x9662a0856c83fb 0xf9a131c4630d25 0x3c2cf427188c6 0x4e609c856c84e7) (w 0x15b213bc46306f1 0x1d642b642798dbe 0x9f623186e684f7 0x15b213fc4630809))) (q (q (w 0xf8c2b642838dfe 0xa2e23184828513 0x14d20bdc46302f5 0x118c192429388c6) (w 0xa7e18c856c8537 0x15b2154c4f50ad9 0x118c01342af89ee 0xac61aa856c804f)) (q (w 0x6a2081c4630205 0x63c2b641a9801e 0x8962318224831f 0x15b2159c4630d75) (w 0x118c114427584ea 0x10e23180428453 0xba054c4630151 0x342b6402f801e))))))) (q (q (q (q (q (q (w 0x3e0078072801b 0x362039c13f0ad9 0x8c42b640d988c6 0x36e23180da827f) (w 0x382118c33d0ad9 0x742b640e188c6 0x1462318050803b 0x2c20a8c1af02a1)) (q (w 0x4ac093806501da 0x110c29b4065825e 0x4ae2da804e81db 0x13a0d7c399011d) (w 0x10fc02742c38b16 0x5740cb8014858b 0x5761d6813c802b 0x662164c0ed0105))) (q (q (w 0x1bf42b24199887e 0x162c02842cb8a2e 0x92e2c2824a859b 0x18ba169c2e902f1) (w 0xa6c31b42d5812a 0x136026857a8537 0x33a16dc3d903cd 0x33e1a9809500de)) (q (w 0x1a175c0af02b1 0x2fe04a80cf017e 0x452067c361067d 0x14e201bc0370082) (w 0x162c2c781dd03d6 0xca4246808301da 0x2ac31b822f064e 0xb0438580af061e)))) (q (q (q (w 0xd4c04a80bf0ac6 0x10c144804e8083 0x6dc011803905ea 0x1c2c020864f0ba2) (w 0xd4c05f82c10536 0x8e05780950056 0x2ac2b182870a29 0x24a011c02306a2)) (q (w 0x6c32785b505f2 0x14411140418026 0x10da028c02b0bbe 0x2fe170838b056e) (w 0x6c32780d100a2 0x25406b80410026 0x61c16140518046 0xbe42098241022b))) (q (q (w 0x18440b4814f05e6 0x193c00c802b00a2 0x25406b80130036 0x10402740518046) (w 0x177c11182410912 0x3440158051017e 0x35c009801b0c9e 0x18fa020c023012a)) (q (w 0x1462548183047a 0x193c05fc2410105 0x25406b801b0026 0x116430441838046) (w 0x60c3b3853700a2 0x193c00c8001061a 0x3441b780930082 0x35c00d8013041e))))) (q (q (q (q (w 0x8bc14082630046 0xbf40954051812a 0x193c015824100a2 0x35c00d80130126) (w 0x14602c8023012a 0xac11c8009009d 0x24c11186450b6a 0x35c009801b0c9e)) (q (w 0x8c0b28023012a 0x7ac2be404f80a2 0x4543cb40518b1e 0x456120802b05fa) (w 0x45418683f70591 0xaac244856300a2 0x13c0b4814f0482 0xc3c0558093041e))) (q (q (w 0x4c00d864f0032 0x104011809501ae 0xdc09e402386a6 0xe0c1704037825e) (w 0x1822020c3130bbe 0x34c39e8019058e 0xcac1ea840f023e 0x1d42ef8329064e)) (q (w 0x6604a83530046 0x53c2cc805902ed 0x6429b806305d2 0x48c39e404f85f2) (w 0xbe41668023023e 0xf54027802b0032 0x662ef83270652 0x51c2e385d907ad)))) (q (q (q (w 0xb92027c09501a6 0xd241a883d90246 0x8c00c8093009e 0x13e11786368033) (w 0x33404a83d30652 0x13a028c0230032 0x33404a8051064e 0x20a027c0230032)) (q (w 0x2bc0be4051815e 0x47c24b873d0127 0xc9c19483d50246 0x6402785df05f2) (w 0x146c19f40198046 0xc9c02281c0809f 0x8bc112838b057e 0x33c2b140cd84c6))) (q (q (w 0x6600c830f0156 0x25400c80cd00b1 0x2ec2ac401986a6 0x6601180950032) (w 0x2ae01182d50542 0x8c092801905cd 0x2ac08286710156 0x90200cc023012a)) (q (w 0x111427440238576 0x15d412040958a6e 0x68c09a80b68157 0x14c06340b782de) (w 0x4dc29440cd8482 0x1e2067c5170a12 0x2f40414079837e 0x456015821881a7)))))) (q (q (q (q (q (w 0x20a08fc0090105 0xac2a540e181c2 0x49601581c48247 0x71a095c02b0385) (w 0xac10e41358056 0x51e0158234826f 0x3ba0b7c02b0589 0x234099402b8056)) (q (w 0x1d9c041408d8276 0xb04002804281df 0x82a0bbc6370932 0x5de0bb8499092e) (w 0x174c000803f0e1d 0xa840bb806d0582 0xa820c1c06d0582 0x18cc38583fd0d1a))) (q (q (w 0xb04000806d0306 0x60e10681ba80db 0x2fa0d1c3a309bd 0x9c40dd81b78ece) (w 0x14dc1608259092a 0xcdc02741c180da 0xa6415380590896 0x35c2b181a30e4e)) (q (w 0x1e9c03581770002 0xc3c0e080050086 0xeb42f783970652 0x20a027c2c1072a) (w 0x52c0a7859900e6 0x1b41d68155009e 0x68c3d3806b00b6 0xca40e080050086)))) (q (q (q (w 0x60c1608397072a 0x7040028043072e 0x8243d240058582 0x1401c803f0582) (w 0x16e2ad8082809f 0x42c02d81110415 0x14dc0278767000a 0x15dc0b8404f80da)) (q (w 0x1ce0a7804e80b7 0x6ec1ee825f0cd1 0xa4c01781f10a62 0x14942cb806d0a6e) (w 0x149c01c82c102ee 0xbe002810b020a 0xbc141809500b5 0x42c01f806d0a4e))) (q (q (w 0xb04002804f020a 0x15140768170805f 0x19a418781ad0a9e 0xb9c143859700da) (w 0x13c2e98563005e 0x156c0bb80390582 0xbe002810b00e6 0xb9c01783fb0375)) (q (w 0xb040028039009e 0x143998006800b 0xe6398869e805f 0x1aca01fc7cb0105) (w 0x9429b404f8746 0x16e2b5843f004b 0x612036c05304d9 0x7ea039c0c10042))))) (q (q (q (q (w 0x192a04ac3710182 0x1872065c0cb025e 0x12414281630522 0x126412140498096) (w 0x394043848b0312 0x304097802100e6 0x35c1ec813a81af 0x4bc16d80cb025e)) (q (w 0x4bc16d40d78196 0x44c04a41058196 0x12204ac3db0762 0x1cc07280df0146) (w 0x30404a813b0042 0x32c09780d7020a 0x1241ec813c8093 0x151a024c0cb025e))) (q (q (w 0x125424c8567075e 0x14c02f81d90a6e 0x840258081010e 0xdb42ce813d0276) (w 0x12602480cb025e 0x4c4025c0c9019d 0x32c02481e700bf 0xdb41d883d48093)) (q (w 0x4bc067813b0266 0x20602482ad0196 0x840f380c90261 0x17a040c0cb0102) (w 0xdb42c3405f8196 0xf52043c12f00be 0x61406f8087013a 0x4bc02f80c106da)))) (q (q (q (w 0x14da02fc0810006 0x90c0c487050112 0x39403984990916 0x79c040812f0182) (w 0x1ce065805f0276 0x167416885950971 0x12402f81e700e6 0x7dc08840818196)) (q (w 0xd9c1b980810422 0x32c02f81e700e6 0x1242ce85950a92 0x32c02f81e700e6) (w 0xc6c07b824a8093 0x3ec3a6405f827a 0x4f4024805f000e 0x6241a980e480e7))) (q (q (w 0xa140b1802900fe 0x28405181190b3a 0x3ec01e82bd0c06 0x1c1d68047006e) (w 0x79c024812f00be 0xa6039813b027a 0xa41d2812f07e1 0xa40c680290096)) (q (w 0x17f402480068053 0xa60028029025e 0x14da01bc2f105c5 0x5cc3d5404783ca) (w 0x12e0ef85368093 0x14da02fc1970a6d 0x13404140738f0a 0x1624220858e80ff)))))))) (q (q (q (q (q (q (q (w 0x560ef80148103 0x15a2043c1d30a6d 0x2b408a4095821e 0xb4c356409d88f2) (w 0x6c42f786ac8143 0xd6c1cc80a08147 0xd6c0d787328143 0x15bc24a85630022)) (q (w 0x13ca056c0050aca 0x158c1ad82730d16 0x15bc0568547092a 0x1b72056c2bf0aca) (w 0xfa060c5d90b9e 0x15ac29b8223087e 0x1ab437a85bb0bbe 0x30404c8391000e))) (q (q (w 0x26605682bf000a 0x2b614682f705bd 0x9dc00c8021002d 0x2b41dc85a3005e) (w 0xc2c0464021857e 0x14da046c12f023a 0x4bc01040c18332 0x4ec0f381950052)) (q (w 0x860a7811d0132 0xbc2a385bb0181 0x15ac3e582bf092e 0x4740ca83a5011a) (w 0x860a780990042 0x101c090408d817e 0xc5c32282850e4e 0x2fa04cc0f7085e)))) (q (q (q (w 0x56c1cd40c18876 0xa7430a81a904c2 0x3ac01984f304e6 0x5ec04c403386b6) (w 0x158c01985230133 0x3b40248007092a 0x81424b8547011a 0x15a42b78553000a)) (q (w 0x262019c5650042 0xbf41198007092e 0x474019813d0276 0xce0108005040a) (w 0x15a401980c10ad5 0x20a019c14f0042 0x8c433f4049848a 0x1bc4311809c811b))) (q (q (w 0x151c2a981f102f6 0x15aa019c033092e 0x914019802b8056 0xce0a780210ad2) (w 0x2fa015c02b0ad1 0x1b8c37840998b6a 0x144c0c9826e813b 0xc6018804f0a02)) (q (w 0x9c401f834700f5 0x294041403f8066 0xcc3e5803f009f 0x17041528410807f) (w 0x2840d440c18856 0x6c426380388143 0xafc088842b0146 0x7408886328073))))) (q (q (q (q (w 0x8fa00ec00d057e 0x1ccc2d185630022 0x191417882cf053e 0x193c3c88287003a) (w 0x3408e8005057e 0x177a008c033007e 0x440068791003a 0x4601f8033023a)) (q (w 0xcc008807b0091 0x7605082408023 0xce17387130e1d 0xfe17e80670219) (w 0x1742024c1590a99 0x6c4051842b098e 0x35403a80c680cf 0xec203ac27102ca))) (q (q (w 0x28e36182470b96 0x14da063c1a10a6d 0x5ac29b40c982e6 0x1de0df80768197) (w 0x14da06ac1d10a6d 0x6fc0d540d783c6 0x3960cf853681bf 0x14da075c1bf0b31)) (q (w 0x191c29b40ed83c2 0x3ee1fb853681ef 0x14da082c6a90a6d 0x61c29b41138be2) (w 0x4663b18536822b 0x14da08ec75b0a6d 0x3d429b41218d82 0x3e607c853681eb)))) (q (q (q (w 0x18a2099c2a90a6d 0x6fc157414b837e 0x56e290853682b3 0x14da0b5c1bf0399) (w 0x46c29b41718df6 0x5ce0d285368237 0x14da07fc0ff0a6d 0x89c29b40b5816a)) (q (w 0x5ee0eb853682ef 0x14da0a6c14d0a6d 0x1e2c29b41838402 0x38e0718536830b) (w 0x14da06cc1bf01b1 0x30c29b413f827e 0x43608685368187 0x14da073c1bf01cd))) (q (q (w 0x5429b418789fe 0x2ae0558536802b 0x14da05bc0b70a6d 0x6fc287418d8366) (w 0xfe01f85368327 0x14da0cbc2210a6d 0xcc29b41998b76 0x67e01485628067)) (q (w 0x14a2035c06b0f49 0x2842b141a18022 0x68410a80748347 0x68e08881a280eb) (w 0x19a400d8017006d 0xb9c31980b10172 0xafc006874f0b2e 0xa40cf81470a2e)))))) (q (q (q (q (q (w 0x940b381a3025e 0x1d42b3856f0aca 0x304172400d8342 0x4bc2c38194802f) (w 0x28c04281408037 0x294018802d0286 0xb60d0800d0106 0x145a018c0250341)) (q (w 0x4442b18147014e 0xc42b387cb02ce 0x15bc006802d0342 0x3405e804e801b) (w 0x33c31d8130805b 0x6e00d837f0bd2 0x117a03ac66d034d 0x10b417782b90242))) (q (q (w 0xb41388074810b 0x360068059001a 0x69a016c047007d 0x40439e403f810a) (w 0x66429483cb000e 0x340108005057e 0x14cc149816e808f 0x1f2c02d808280eb)) (q (w 0x34010804700ea 0x10e15f80428043 0x362010c0670041 0x11e17c821f0292) (w 0x53a02dc1450ea9 0x34244800d0042 0x15ac21d8568801b 0xcb404f822e8043)))) (q (q (q (w 0x1d61d6842f022e 0x15a4122810f0061 0xb409d4085801a 0x28e2218568813f) (w 0x1ea052c0d30109 0x212006c0a5001a 0xe4a006c00d0912 0x342a340858446)) (q (w 0x132053c48d014b 0xc205cc08302f2 0x1e2018c0a5091a 0x2f601880a5015e) (w 0x3429282eb0a5d 0x122008c0110062 0xe2024c031001a 0x12400687cd0152))) (q (q (w 0x1260288039817a 0x2c2bd80470c6d 0xc402484450b12 0x2a60088039017a) (w 0xc405487670091 0x1264174800e8153 0x1bd40188049088a 0x5c05e80a90072)) (q (w 0x2f400880a900e2 0xe4057803101de 0x1c0628064802f 0x1ac10f812f0a1a) (w 0xa409780bd0022 0x3bc00680170a8e 0x342a380af0062 0x1da006c0a5092e))))) (q (q (q (q (w 0xbc2f784d5015a 0x32008c005057e 0x8ec003400d814e 0x30c15f803304f2) (w 0x9c431b800d018e 0x5e00682bf00e6 0xe6418181a90b1d 0x16b404d8679056a)) (q (w 0x5c04c402f801a 0xe60f9800c8063 0x32024c1f50019 0x99400640658396) (w 0x1ce0ce800c80e3 0x3203bc0c70019 0x42c00640998406 0x29e084800c814b))) (q (q (w 0x32054c0fd0019 0x94c00640ad820e 0x2f612b800c815f 0x32060c25b0019) (w 0x97400640c384d2 0x17e02f800c818b 0x32063c0e50019 0x7e400640cf83fa)) (q (w 0x366126800c81a7 0x32072c19b0019 0x94400640fd84ce 0x41e13c800c8203) (w 0x32084c6790019 0x1a94006410b82ea 0x45e365800c821f 0x32090c5ad0019)))) (q (q (q (w 0x46400641418c1e 0x47608e800c8233 0x320a1c5b70019 0x1f4c00640f981f2) (w 0x4ce099800c828b 0x320a3c14b0019 0xac4006414b82b2 0x5be0b8800c82b3)) (q (w 0x3208dc11b0019 0x2d400641038206 0x5c6135800c816b 0x320bac6750019) (w 0x5ec006417782ee 0x5ee159800c82f3 0x320ccc2750019 0x6f4006419b8452))) (q (q (w 0x6860f4800c833b 0x32074c0e90019 0x5b4006413f827e 0x68e103800c82db) (w 0x32078c0f10019 0x61c00640e781ce 0x5600a800c830f 0x32055c0ab0019)) (q (w 0x1a9c00640b7816e 0x362d0800c834b 0x130207bc0f702c5 0x176c21781b5049e) (w 0x2a40618171075a 0x6a600b817c82e3 0x7c2d3808b01a1 0x9ec0aa8281051e))))))) (q (q (q (q (q (q (w 0x44407681890316 0x8ec0a680cb0bb6 0x240038163015e 0x5c40d4816d0342) (w 0x31c02f8031002e 0x26411b8198803f 0x50c25f408b830e 0x3dc04380fd0372)) (q (w 0x2404c823b0066 0x5c2da80830342 0x24c002801f0062 0x1dc08f401f802e) (w 0x532019c07700f6 0xa2c0b1407b81ae 0x5411d807b0d2a 0xa12049c007003e))) (q (q (w 0x8ec322869509fa 0x88c0ea81ec81a3 0x44403d80d102c6 0x50e053800701db) (w 0xd5c16e82d70219 0xbc2c4410d839e 0x4241cc808f06b6 0x43403f85630136)) (q (w 0x1240908109030a 0x7c0c387370136 0xcc06c80c70322 0xa2a017c0770482) (w 0xc0ff80d90d2a 0x7c019802f0476 0x26403d8132805f 0xcc05780d9005e)))) (q (q (q (w 0x46a017c01f018e 0x5d2019c01f04e2 0x2f4062817701ae 0x45c10687b880f7) (w 0x414065813f0f9e 0x33c0c2816301aa 0x54019807b00ca 0x632019c02f003e)) (q (w 0x3dc1cb815b05b2 0x31404d818502c6 0x1ee00a817b0346 0x1c403fc0d702c5) (w 0xbc03d811d002a 0x2940538093003e 0x23e017801f00f6 0x5406280b50285))) (q (q (w 0x8e4087409387ca 0x21c0658007007a 0x33c0c2816301aa 0xcc047809300ca) (w 0x27c00f8015005e 0xfc00f402f803e 0xa641724033805e 0xec06886450392)) (q (w 0x122c2ed80450e2e 0x7c017805900f6 0x1c11d82e48077 0x13cc14380b905d2) (w 0x14a402283590a8e 0x158c01d80a70482 0x7c02c80330916 0xb409d8005005e))))) (q (q (q (q (w 0x9c405b402d803e 0x1dc0b7815902f2 0x474025800c805f 0x3603b80f5005e) (w 0x2fc040800b0099 0x3424680970c6e 0x58a006c01f005a 0x1c0c180fd0196)) (q (w 0x7e08581a30182 0xb605785b5023d 0xbe0b180fd0231 0x197c006c0250019) (w 0x5f2012c18702ca 0x2ac00b802500f6 0x173c1c9402584e2 0xc1414a82e50082))) (q (q (w 0x9411d81650542 0x1bb41424025801a 0xe7c04240338bbe 0x1ed411d80328077) (w 0x7c1f281110116 0x3401d8005002e 0x56c295401f804a 0xce06c827c804b)) (q (w 0x59201dc0a7030d 0xe8c0be802702ae 0x9e00b8241001a 0xb600b802d003d) (w 0x17c05380ed030d 0x9c00f802d015e 0x54a016c01707ca 0x63c31182a3032e)))) (q (q (q (w 0x8c41d1808d050a 0x2a408887b50272 0x5c013801f001a 0x1fc0328092803f) (w 0xb400f8015004a 0x56013800d002e 0x5401880350de1 0x5600a8059001a)) (q (w 0x3408980190b09 0x5600a80ad002a 0x5e00b85b500ba 0xbc18b80d70455) (w 0x1ed40c3858500e2 0x3e40d28499018a 0x3400a8097000a 0x25c0c3401f802e))) (q (q (w 0x9600a801f014e 0x67405e807102c5 0x3400b802501ea 0x614082400d802a) (w 0x5c006803901a6 0x3600f8015004a 0x5bc010816f023d 0xaac08a8412802b)) (q (w 0xa5c11d82e507fe 0x1e5c0b440178192 0xa5c11d861102be 0x340c381ff0192) (w 0x1dc019401f80ee 0x17c00a801f0092 0x85a00fc00d029e 0x5400f81a301b6)))))) (q (q (q (q (q (w 0x54120802a802b 0x66c0d18162802b 0x3400a814e803f 0xffc07d82e4802b) (w 0x8606482970476 0x34071814102c5 0x17c00a8077040a 0x58c01081870092)) (q (w 0x17c00a800d01c6 0x7a012c077040a 0x94006801502e6 0xea00ac00d029e) (w 0x5403b8205002e 0x840c34017801a 0x81400a800d014e 0x340a7801700ee))) (q (q (w 0x29c0528006802f 0x5c00a800d01fe 0x34244800d092e 0x340448164801b) (w 0x34036873c802b 0x14a407581910482 0x342a3856702ce 0x13c12082710e8a)) (q (w 0x7e0618074802f 0x4bc00d813d03ce 0x19c00b40218052 0x69a012c00d01de) (w 0x9c400a82410046 0x3ca00ac017004a 0x194c21585c50202 0xafc30d401784e2)))) (q (q (q (w 0x1e2011c64d014e 0x5e00a800d002e 0x8c0348167001d 0x18c0308037026a) (w 0xafc2e281810426 0x1eb417481010322 0x2940538745000e 0x5fc334400f801a)) (q (w 0x193c26a8563050e 0xafc0078053019a 0x5400b84cb04e2 0x340db85470a52) (w 0x3405180be801f 0x5e2238010802b 0x3a011c495001d 0x1b5c12440258912))) (q (q (w 0xba410985df04aa 0x1eb403085650b7e 0x10fc00880170142 0x19c2b7800d0ad6) (w 0x158c012800f002a 0x4624b800f8046 0x3a00ac499001d 0x1440074017891a)) (q (w 0x8c0c9800e8047 0x2742bd4025801a 0x9c42c482bb0016 0x8c22280170022) (w 0x540378025001a 0x3401186d5001e 0x2a409e400b801e 0x7a007c01b0042))))) (q (q (q (q (w 0x3a409840118152 0x56005812f04fe 0x5409e801103cd 0x3c0058029025e) (w 0x16c094400b8016 0x37a007c057025a 0x51c0bd81ff02c2 0x40c072816a8023)) (q (w 0x34245800702f6 0x39a00ac4890016 0x1cc15f87330cba 0x20c12087450122) (w 0x9c4005800d002a 0x6407040158912 0x2b400580150846 0x3aa00ac0510016))) (q (q (w 0x5600680150912 0xb2c0078145000d 0x4c01480f10162 0x2c09781270252) (w 0x4e044800c801f 0x4c2b1801d0105 0x562b280150ade 0x3400a843f0ad5)) (q (w 0x54056800e802b 0x1bbc317400f8016 0x2b4007812f0252 0x1a007c0150016) (w 0x3a00ac00b0206 0x5e05f800f80ce 0x5c221800f0ad1 0x524366400f801a)))) (q (q (q (w 0x542ab800e802f 0x6603e81ba802b 0x11c10981930255 0x3143d4819100a6) (w 0x123400c81a5000e 0x2c0068017002a 0x28c05f8007801e 0x2a003c007001a)) (q (w 0x10a007c007084a 0x4400780070006 0x1c0018001001a 0x2b40058007045a) (w 0xe02c80018016 0x53a003c0010c6d 0x48c2b7400b8002 0xc28b85470ace))) (q (q (w 0x18dc00680130ac6 0x1862007c00b0002 0x2b415f873d020e 0x7bc09b40118002) (w 0x1594050856e802b 0x5e00180130ac6 0x76410980630efd 0x3742848055024a)) (q (w 0x11140b3800f001a 0x53c00685470ace 0x18dc29480170002 0x41f040178002) (w 0x340b3821b088a 0x76c0a8834a8033 0x341ad84030032 0x10ac0ae84be8033))))))))) (q (q (q (w 0x2c00c85668037 0x15bc0cf84150aca 0x30c00d856b0006 0xe2a38017032a) (w 0xc007812f0ba9 0x32001c017000e 0x540044007812a 0x342b3800702ce)) (q (w 0xc00985630166 0x18dc29485470016 0x2ec21140038002 0x3405680050296) (w 0x42000c00f0002 0xc005801300d6 0x30002 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h95 h96 h97 h103 h109 h123 h125 h126 h128 h143
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u45 := (R u109 Z2276 109)
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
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
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2565329 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z1286 u81 81),Z2647,(R u65 Z24 65)⟩,⟨Z401,(R u98 Z1736 98),(R u126 Z3004 126),Z401⟩,⟨(R u109 Z657 109),Z2052,Z3895,(R u109 Z657 109)⟩,⟨(R u82 Z997 82),Z2269,Z4139,(R u82 Z997 82)⟩⟩,⟨⟨Z172,(R u123 Z1371 123),(R (R Z2747 u119 119) u125 125),Z172⟩,⟨Z497,(R u98 Z1826 98),(R (R Z3094 u59 59) u188 188),Z497⟩,⟨Z752,Z2117,Z3938,Z752⟩,⟨Z1064,(R u109 Z2357 109),Z1064,Z1064⟩⟩,⟨⟨(R u65 Z238 65),Z1440,(R u63 Z2817 63),(R u65 Z238 65)⟩,⟨Z547,(R u109 (R u103 Z1893 103) 109),(R (R u126 Z3229 126) u128 128),Z547⟩,⟨Z795,(R (R Z2195 u59 59) u171 171),Z4031,Z795⟩,⟨(R Z1151 u151 151),(R u63 Z2401 63),(R Z1151 u151 151),(R Z1151 u151 151)⟩⟩,⟨⟨(R u103 Z333 103),Z1508,(R (R Z2910 u119 119) u128 128),(R u103 Z333 103)⟩,⟨Z614,(R (R u103 Z2006 103) u111 111),Z3496,Z614⟩,⟨(R u82 Z910 82),Z2242,Z4063,(R u82 Z910 82)⟩,⟨Z1214,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1214,Z1214⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1322 82),Z2680,Z88⟩,⟨(R u1 Z426 1),(R (R Z1769 u33 33) u39 39),(R u127 (R u123 Z3049 123) 127),(R u1 Z426 1)⟩,⟨(R u109 Z663 109),Z2056,(R (R Z3903 u32 32) u96 96),(R u109 Z663 109)⟩,⟨(R u82 Z1007 82),Z2274,Z4156,(R u82 Z1007 82)⟩⟩,⟨⟨Z185,(R u123 Z1383 123),Z2753,Z185⟩,⟨(R Z510 u66 66),(R u98 Z1836 98),(R Z3123 u128 128),(R Z510 u66 66)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z2148 98),(R (R Z3966 u32 32) u96 96),(R (R Z774 u95 95) u111 111)⟩,⟨(R Z1071 u81 81),(R u109 Z2362 109),(R Z1071 u81 81),(R Z1071 u81 81)⟩⟩,⟨⟨Z287,(R Z1470 u157 157),Z2872,Z287⟩,⟨Z555,(R u98 Z1932 98),(R u63 Z3236 63),Z555⟩,⟨Z812,Z2200,Z4039,Z812⟩,⟨Z1158,(R Z2460 u176 176),Z1158,Z1158⟩⟩,⟨⟨Z340,(R u126 Z1536 126),(R u123 Z2941 123),Z340⟩,⟨Z618,Z2011,Z3641,Z618⟩,⟨Z948,Z2254,(R (R Z4074 u32 32) u96 96),Z948⟩,⟨Z1227,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1332 82),(R Z2697 u114 114),(R u65 Z118 65)⟩,⟨(R u65 Z443 65),Z1781,(R u127 (R u123 Z3056 123) 127),(R u65 Z443 65)⟩,⟨Z713,(R (R Z2089 u33 33) u45 45),Z3919,Z713⟩,⟨Z1023,(R (R (R u109 Z2323 109) u111 111) u125 125),Z4165,Z1023⟩⟩,⟨⟨(R Z191 u66 66),Z1398,(R u126 Z2788 126),(R Z191 u66 66)⟩,⟨Z522,(R u98 Z1840 98),(R u126 Z3220 126),Z522⟩,⟨Z778,(R u98 Z2157 98),Z3976,Z778⟩,⟨(R u82 Z1103 82),Z2368,(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z299 u66 66),Z1481,(R Z2884 u184 184),(R Z299 u66 66)⟩,⟨Z561,(R u98 Z1943 98),(R u63 Z3244 63),Z561⟩,⟨Z821,Z2211,Z4047,Z821⟩,⟨(R (R Z1177 u95 95) u119 119),Z2479,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u103 Z344 103),(R u63 Z1566 63),(R u123 Z2954 123),(R u103 Z344 103)⟩,⟨Z647,(R u103 Z2041 103),Z3703,Z647⟩,⟨Z961,Z2258,Z4115,Z961⟩,⟨Z1248,Z2606,Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1364 u59 59) u155 155),(R Z2722 u181 181),(R u65 Z128 65)⟩,⟨(R u65 Z450 65),(R Z1796 u97 97),(R u127 (R u123 Z3063 123) 127),(R u65 Z450 65)⟩,⟨Z721,(R u109 Z2102 109),Z3929,Z721⟩,⟨Z1053,Z2329,Z1053,Z1053⟩⟩,⟨⟨(R u65 Z231 65),Z1424,(R Z2802 u114 114),(R u65 Z231 65)⟩,⟨Z542,(R u103 Z1881 103),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z542⟩,⟨Z784,Z2166,Z4025,Z784⟩,⟨(R u82 Z1115 82),(R u126 Z2374 126),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z329,(R (R Z1496 u95 95) u125 125),Z2904,Z329⟩,⟨Z565,(R u103 Z1988 103),(R u63 Z3269 63),Z565⟩,⟨(R Z829 u96 96),Z2223,Z4059,(R Z829 u96 96)⟩,⟨Z1182,(R (R Z2486 u111 111) u128 128),Z1182,Z1182⟩⟩,⟨⟨Z387,(R u63 Z1572 63),(R u126 Z2992 126),Z387⟩,⟨Z652,(R u103 Z2045 103),Z3823,Z652⟩,⟨(R Z967 u81 81),Z2265,Z4122,(R Z967 u81 81)⟩,⟨Z1273,Z2630,Z1273,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1297 18),Z2652,(R u65 Z25 65)⟩,⟨Z402,(R u98 Z1739 98),(R u126 Z3010 126),Z402⟩,⟨Z658,Z2053,Z3896,Z658⟩,⟨(R u82 Z998 82),Z2270,Z4153,(R u82 Z998 82)⟩⟩,⟨⟨Z173,(R u123 Z1376 123),(R (R Z2748 u119 119) u125 125),Z173⟩,⟨Z498,(R u98 Z1827 98),(R (R Z3096 u59 59) u188 188),Z498⟩,⟨Z755,(R u34 Z2122 34),(R (R Z3946 u32 32) u96 96),Z755⟩,⟨Z1065,(R u126 (R u109 Z2358 109) 126),Z1065,Z1065⟩⟩,⟨⟨(R u65 Z239 65),(R Z1442 u96 96),(R u63 Z2821 63),(R u65 Z239 65)⟩,⟨Z548,(R u103 Z1894 103),(R u63 Z3232 63),Z548⟩,⟨Z807,(R (R Z2196 u59 59) u171 171),Z4032,Z807⟩,⟨(R Z1153 u151 151),Z2435,(R Z1153 u151 151),(R Z1153 u151 151)⟩⟩,⟨⟨Z334,Z1532,Z2912,Z334⟩,⟨Z615,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3632,Z615⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2250,(R (R Z4068 u32 32) u96 96),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1215,Z2525,Z1215,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1325 82),Z2690,(R u1 Z103 1)⟩,⟨(R u65 Z434 65),(R u103 Z1777 103),(R u127 (R u123 Z3050 123) 127),(R u65 Z434 65)⟩,⟨(R u109 Z664 109),Z2057,Z3912,(R u109 Z664 109)⟩,⟨(R u82 Z1008 82),(R u109 Z2307 109),Z4158,(R u82 Z1008 82)⟩⟩,⟨⟨Z186,(R u123 Z1387 123),(R u126 Z2781 126),Z186⟩,⟨Z512,(R u98 Z1837 98),(R u63 Z3135 63),Z512⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z2151 98),Z3970,(R (R Z775 u95 95) u111 111)⟩,⟨(R Z1072 u81 81),(R u126 (R u109 Z2363 109) 126),(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨Z288,(R Z1473 u157 157),(R Z2880 u184 184),Z288⟩,⟨Z556,(R u98 Z1936 98),(R u63 Z3238 63),Z556⟩,⟨Z814,(R u123 Z2204 123),Z4041,Z814⟩,⟨Z1161,(R Z2461 u176 176),Z1161,Z1161⟩⟩,⟨⟨(R u103 Z341 103),(R u126 Z1545 126),(R u123 Z2942 123),(R u103 Z341 103)⟩,⟨Z621,Z2031,Z3642,Z621⟩,⟨Z949,Z2255,(R (R Z4075 u32 32) u96 96),Z949⟩,⟨(R Z1229 u96 96),Z2594,(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1334 82),(R Z2699 u114 114),(R u65 Z125 65)⟩,⟨(R u65 Z446 65),(R u103 Z1789 103),(R u127 (R u123 Z3057 123) 127),(R u65 Z446 65)⟩,⟨Z715,(R u109 Z2091 109),Z3922,Z715⟩,⟨Z1027,(R (R (R u109 Z2325 109) u111 111) u125 125),Z1027,Z1027⟩⟩,⟨⟨(R Z193 u66 66),Z1403,(R u126 Z2793 126),(R Z193 u66 66)⟩,⟨Z531,Z1850,(R u126 Z3221 126),Z531⟩,⟨Z779,(R u98 Z2160 98),Z3977,Z779⟩,⟨(R u82 Z1107 82),(R u126 Z2369 126),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z300,Z1490,Z2897,Z300⟩,⟨Z562,(R u98 Z1948 98),(R u63 Z3245 63),Z562⟩,⟨(R Z824 u96 96),(R u123 Z2212 123),(R (R Z4050 u32 32) u96 96),(R Z824 u96 96)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2482 u111 111) u128 128),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u103 Z345 103),(R u63 Z1568 63),(R Z2963 u125 125),(R u103 Z345 103)⟩,⟨(R u109 Z648 109),(R u103 Z2042 103),Z3756,(R u109 Z648 109)⟩,⟨Z962,Z2259,Z4118,Z962⟩,⟨Z1262,(R (R Z2616 u59 59) u179 179),Z1262,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1366 u59 59) u155 155),(R Z2724 u181 181),(R u65 Z129 65)⟩,⟨(R u65 Z452 65),Z1799,(R u123 Z3068 123),(R u65 Z452 65)⟩,⟨Z722,(R u109 Z2103 109),Z3931,Z722⟩,⟨Z1057,Z2342,Z1057,Z1057⟩⟩,⟨⟨(R u65 Z232 65),Z1428,(R u63 Z2808 63),(R u65 Z232 65)⟩,⟨Z543,(R u109 Z1886 109),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z543⟩,⟨Z786,Z2170,Z4028,Z786⟩,⟨(R u82 Z1120 82),(R u126 Z2375 126),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z1497 u95 95) u125 125),(R (R Z2906 u119 119) u128 128),(R u103 Z330 103)⟩,⟨Z603,(R u103 Z1991 103),(R u63 Z3270 63),Z603⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2229,Z4060,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1186,(R Z2487 u128 128),Z1186,Z1186⟩⟩,⟨⟨Z395,(R u63 Z1573 63),(R u126 Z2997 126),Z395⟩,⟨(R u109 Z653 109),(R u103 Z2046 103),Z3849,(R u109 Z653 109)⟩,⟨(R Z969 u81 81),Z2266,Z4135,(R Z969 u81 81)⟩,⟨Z1274,(R u123 Z2634 123),Z1274,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1316 82),(R Z2670 u50 50),(R u65 Z28 65)⟩,⟨Z403,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3015 u114 114),Z403⟩,⟨(R u109 Z659 109),Z2054,Z3900,(R u109 Z659 109)⟩,⟨(R u82 Z999 82),Z2272,Z4154,(R u82 Z999 82)⟩⟩,⟨⟨Z176,(R u123 Z1377 123),(R (R Z2750 u119 119) u125 125),Z176⟩,⟨(R Z506 u66 66),(R u98 Z1828 98),(R u123 Z3101 123),(R Z506 u66 66)⟩,⟨Z761,(R u34 Z2134 34),Z3964,Z761⟩,⟨Z1069,(R u109 Z2359 109),Z1069,Z1069⟩⟩,⟨⟨Z244,(R Z1446 u96 96),(R u63 Z2824 63),Z244⟩,⟨Z550,(R u109 Z1898 109),(R u63 Z3234 63),Z550⟩,⟨Z808,Z2198,Z4034,Z808⟩,⟨(R Z1154 u151 151),(R Z2458 u176 176),(R Z1154 u151 151),(R Z1154 u151 151)⟩⟩,⟨⟨(R u103 Z335 103),(R u126 Z1533 126),(R (R Z2933 u59 59) u185 185),(R u103 Z335 103)⟩,⟨Z616,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3633,Z616⟩,⟨Z917,Z2252,(R (R Z4070 u32 32) u96 96),Z917⟩,⟨Z1218,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1218,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1328 82),Z2691,(R u65 Z115 65)⟩,⟨(R u65 Z437 65),(R u103 Z1778 103),(R u127 (R u123 Z3051 123) 127),(R u65 Z437 65)⟩,⟨Z665,Z2063,Z3915,Z665⟩,⟨(R u82 Z1009 82),(R u109 Z2311 109),Z4159,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z188 u66 66),(R Z1388 u95 95),Z2782,(R Z188 u66 66)⟩,⟨Z518,(R u98 Z1838 98),(R u63 Z3137 63),Z518⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z2152 98),Z3972,(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1074 u81 81),(R u126 (R u109 Z2365 109) 126),(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),Z1478,(R Z2881 u184 184),(R Z296 u66 66)⟩,⟨Z557,(R u98 Z1938 98),(R u63 Z3239 63),Z557⟩,⟨Z816,(R u123 Z2206 123),Z4044,Z816⟩,⟨Z1167,Z2474,Z1167,Z1167⟩⟩,⟨⟨(R u103 Z342 103),(R u126 Z1546 126),Z2948,(R u103 Z342 103)⟩,⟨Z645,(R u103 Z2039 103),Z3644,Z645⟩,⟨Z950,Z2256,(R (R Z4076 u32 32) u96 96),Z950⟩,⟨(R Z1234 u96 96),Z2600,(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1341,Z2700,(R u65 Z126 65)⟩,⟨(R u65 Z447 65),(R u103 Z1790 103),(R u127 (R u123 Z3061 123) 127),(R u65 Z447 65)⟩,⟨Z719,(R u109 Z2096 109),Z3923,Z719⟩,⟨Z1038,(R (R (R u109 Z2326 109) u111 111) u125 125),Z1038,Z1038⟩⟩,⟨⟨(R u65 Z226 65),Z1404,(R u126 Z2794 126),(R u65 Z226 65)⟩,⟨Z539,Z1852,(R u126 Z3222 126),Z539⟩,⟨Z781,(R u98 Z2161 98),Z3978,Z781⟩,⟨(R u82 Z1109 82),Z2370,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨Z308,(R Z1494 u95 95),Z2898,Z308⟩,⟨Z563,(R u98 Z1950 98),(R u63 Z3246 63),Z563⟩,⟨(R Z827 u96 96),(R u123 Z2216 123),Z4054,(R Z827 u96 96)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2484 u111 111) u128 128),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u103 Z346 103),(R u63 Z1569 63),Z2965,(R u103 Z346 103)⟩,⟨Z650,(R u103 Z2043 103),Z3774,Z650⟩,⟨Z963,Z2261,Z4119,Z963⟩,⟨Z1267,(R (R Z2620 u59 59) u179 179),Z1267,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1367 u59 59) u155 155),(R Z2726 u181 181),(R u65 Z130 65)⟩,⟨Z455,(R u34 Z1800 34),Z3071,Z455⟩,⟨Z724,(R u109 Z2109 109),Z3935,Z724⟩,⟨Z1058,Z2344,Z1058,Z1058⟩⟩,⟨⟨(R u65 Z233 65),Z1430,(R u63 Z2811 63),(R u65 Z233 65)⟩,⟨Z544,(R u109 Z1887 109),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z544⟩,⟨Z790,(R (R Z2191 u59 59) u171 171),Z4029,Z790⟩,⟨(R u82 Z1121 82),(R u63 Z2388 63),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z331,(R (R Z1499 u95 95) u125 125),(R (R Z2907 u119 119) u128 128),Z331⟩,⟨Z612,(R u103 Z1997 103),(R u63 Z3272 63),Z612⟩,⟨(R u82 Z906 82),Z2230,Z4061,(R u82 Z906 82)⟩,⟨Z1192,Z2488,Z1192,Z1192⟩⟩,⟨⟨Z399,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3001,Z399⟩,⟨(R u109 Z654 109),(R u103 Z2047 103),Z3866,(R u109 Z654 109)⟩,⟨Z970,Z2267,Z4136,Z970⟩,⟨Z1280,(R u123 Z2640 123),Z1280,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1319 82),Z2679,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z405,Z1746,(R u127 (R u123 Z3045 123) 127),Z405⟩,⟨(R u109 Z660 109),Z2055,Z3902,(R u109 Z660 109)⟩,⟨(R u82 Z1000 82),Z2273,Z4155,(R u82 Z1000 82)⟩⟩,⟨⟨Z184,(R u123 Z1382 123),(R (R Z2752 u119 119) u125 125),Z184⟩,⟨(R Z509 u66 66),(R u98 Z1829 98),(R u123 Z3105 123),(R Z509 u66 66)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z2145 98),Z3965,(R (R Z773 u95 95) u111 111)⟩,⟨(R Z1070 u81 81),(R u126 (R u109 Z2361 109) 126),(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨Z275,Z1447,Z2859,Z275⟩,⟨Z551,(R u34 Z1916 34),(R u63 Z3235 63),Z551⟩,⟨Z810,(R u123 Z2199 123),(R (R Z4035 u32 32) u96 96),Z810⟩,⟨(R Z1155 u151 151),(R Z2459 u176 176),(R Z1155 u151 151),(R Z1155 u151 151)⟩⟩,⟨⟨(R u103 Z336 103),(R u126 Z1535 126),(R (R Z2938 u59 59) u185 185),(R u103 Z336 103)⟩,⟨Z617,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3637,Z617⟩,⟨Z935,Z2253,(R (R Z4073 u32 32) u96 96),Z935⟩,⟨Z1224,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1224,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1331 82),Z2692,(R u65 Z117 65)⟩,⟨(R u65 Z441 65),(R u103 Z1779 103),(R u127 (R u123 Z3055 123) 127),(R u65 Z441 65)⟩,⟨Z700,Z2064,Z3918,Z700⟩,⟨(R u82 Z1011 82),(R u109 Z2320 109),Z4160,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1394,(R u126 Z2787 126),(R Z190 u66 66)⟩,⟨Z519,(R u98 Z1839 98),(R u63 Z3139 63),Z519⟩,⟨Z777,(R u98 Z2154 98),Z3975,Z777⟩,⟨(R u18 Z1083 18),(R u126 Z2367 126),(R u18 Z1083 18),(R u18 Z1083 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1479,(R Z2883 u184 184),(R Z298 u66 66)⟩,⟨Z560,(R u98 Z1942 98),(R u63 Z3240 63),Z560⟩,⟨Z818,(R u123 Z2210 123),Z4045,Z818⟩,⟨(R Z1176 u95 95),Z2476,(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨Z343,(R Z1547 u96 96),(R u123 Z2952 123),Z343⟩,⟨Z646,(R u103 Z2040 103),Z3649,Z646⟩,⟨Z960,Z2257,(R (R Z4077 u32 32) u96 96),Z960⟩,⟨Z1235,Z2604,Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1363 u59 59) u155 155),(R Z2721 u181 181),(R u65 Z127 65)⟩,⟨(R u65 Z449 65),(R u103 Z1791 103),(R u127 (R u123 Z3062 123) 127),(R u65 Z449 65)⟩,⟨Z720,(R u109 Z2097 109),(R (R Z3925 u32 32) u96 96),Z720⟩,⟨Z1051,(R (R (R u109 Z2328 109) u111 111) u125 125),Z1051,Z1051⟩⟩,⟨⟨(R u65 Z227 65),Z1423,Z2795,(R u65 Z227 65)⟩,⟨Z541,(R u109 (R u103 Z1880 103) 109),(R u126 Z3223 126),Z541⟩,⟨Z782,(R u98 Z2163 98),(R (R Z4019 u32 32) u96 96),Z782⟩,⟨(R u82 Z1113 82),(R u126 Z2371 126),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨Z328,(R (R Z1495 u95 95) u125 125),Z2901,Z328⟩,⟨Z564,(R u103 Z1985 103),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z564⟩,⟨(R Z828 u96 96),(R Z2218 u111 111),Z4056,(R Z828 u96 96)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2485 u111 111) u128 128),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z347,(R u63 Z1571 63),(R (R Z2991 u50 50) u62 62),Z347⟩,⟨(R u109 Z651 109),(R u103 Z2044 103),Z3799,(R u109 Z651 109)⟩,⟨(R Z964 u81 81),Z2262,Z4121,(R Z964 u81 81)⟩,⟨Z1268,(R u123 Z2629 123),Z1268,Z1268⟩⟩⟩,⟨⟨⟨Z139,Z1369,Z2736,Z139⟩,⟨Z486,(R u34 Z1802 34),(R (R Z3092 u59 59) u188 188),Z486⟩,⟨Z751,(R Z2114 u97 97),Z3937,Z751⟩,⟨Z1063,(R u109 Z2356 109),Z1063,Z1063⟩⟩,⟨⟨(R u65 Z237 65),Z1436,(R u63 Z2815 63),(R u65 Z237 65)⟩,⟨Z546,(R u109 (R u103 Z1892 103) 109),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z546⟩,⟨Z792,(R (R Z2193 u59 59) u171 171),Z4030,Z792⟩,⟨Z1129,(R u63 Z2392 63),Z1129,Z1129⟩⟩,⟨⟨Z332,Z1500,(R (R Z2909 u119 119) u128 128),Z332⟩,⟨Z613,(R (R (R u103 Z2005 103) u111 111) u119 119),Z3328,Z613⟩,⟨(R u82 Z907 82),Z2233,Z4062,(R u82 Z907 82)⟩,⟨Z1212,Z2499,Z1212,Z1212⟩⟩,⟨⟨Z400,(R u98 Z1735 98),(R u126 Z3003 126),Z400⟩,⟨Z656,Z2051,Z3868,Z656⟩,⟨(R u18 Z985 18),Z2268,Z4138,(R u18 Z985 18)⟩,⟨(R Z1285 u81 81),(R Z2643 u119 119),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
