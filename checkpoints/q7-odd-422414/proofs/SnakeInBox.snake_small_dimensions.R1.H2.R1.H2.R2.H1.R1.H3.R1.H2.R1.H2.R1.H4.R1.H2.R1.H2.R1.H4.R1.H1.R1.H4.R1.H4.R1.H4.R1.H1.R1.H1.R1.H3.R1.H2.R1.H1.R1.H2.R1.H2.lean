import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2574888 : Store4 := (node (node (node (node (node (lf 155655) (lf 12148170901) (lf 134706483716275) (lf 12483231802)) (node (lf 82209907429036952849072136) (lf 1728707) (lf 3473695) (lf 983152)) (node (lf 102814874558611) (lf 120410953392339) (lf 3457387) (lf 102814874558611)) (node (lf 12282306727) (lf 53332555817045) (lf 133051376877596) (lf 12282306727))) (node (node (lf 4764917767) (lf 1515577) (lf 991319) (lf 14631329882)) (node (lf 12013723795) (lf 118210990497927) (lf 3473717) (lf 12013723795)) (node (lf 720662262378037388) (lf 7852433429) (lf 3219847) (lf 720662262378037388)) (node (lf 58827831861259) (lf 995415378645057692) (lf 868387) (lf 58827831861259))) (node (node (lf 1006739467) (lf 1414162721943142426) (lf 1711436585663037532) (lf 14362165334)) (node (lf 84023517546404981246148614) (lf 7181393995) (lf 3293509) (lf 84023517546404981246148614)) (node (lf 6509830169) (lf 118211661586583) (lf 9664544784) (lf 6509830169)) (node (lf 1360113478899384334) (lf 1876195) (lf 786478) (lf 1360113478899384334))) (node (node (lf 95118293049483) (lf 1441187618913452064) (lf 3482023) (lf 16241279072)) (node (lf 119309428007049) (lf 14832738445) (lf 3490139) (lf 119309428007049)) (node (lf 1400995) (lf 119311441666201) (lf 15369175064) (lf 1400995)) (node (lf 102816619602099) (lf 1630362445917470794) (lf 15369420854) (lf 102816619602099)))) (node (node (node (lf 1335431) (lf 1499191) (lf 134156727894194) (lf 117660629778496)) (node (lf 7674638247921714299016) (lf 1646787) (lf 3195173) (lf 16912449656)) (node (lf 120409073885339) (lf 133605361377491) (lf 3408241) (lf 120409073885339)) (node (lf 3825541159) (lf 68725718605853) (lf 1335342) (lf 3825541159))) (node (node (lf 10134610055) (lf 106115288719541) (lf 712759) (lf 868419)) (node (lf 14161436819) (lf 5973352521) (lf 3506491) (lf 14161436819)) (node (lf 990878240020267148) (lf 14295916693) (lf 3473789) (lf 990878240020267148)) (node (lf 3288703019) (lf 53332555800657) (lf 16241279011) (lf 3288703019))) (node (node (lf 5033385995) (lf 102816283967642) (lf 16980541676) (lf 138552827412566)) (node (lf 118209782161559) (lf 1679437) (lf 3342663) (lf 118209782161559)) (node (lf 53330676293661) (lf 118761685827734) (lf 138548129792016) (lf 53330676293661)) (node (lf 62125695688749) (lf 15638225095) (lf 917550) (lf 62125695688749))) (node (node (lf 112711552966797) (lf 106115221553312) (lf 3244301) (lf 917605)) (node (lf 7969822190145161576584) (lf 183623811121166) (lf 3408225) (lf 7969822190145161576584)) (node (lf 1384611) (lf 1558296054712647754) (lf 10201530392) (lf 1384611)) (node (lf 133603213631667) (lf 1941613) (lf 12214796342) (lf 133603213631667)))) (node (node (node (lf 1597579) (lf 101717107957927) (lf 68727597867123) (lf 12885770304)) (node (lf 1812111379) (lf 1876169) (lf 3211559) (lf 1812111379)) (node (lf 981870491076804746) (lf 8043744303020015894674) (lf 3539313) (lf 981870491076804746)) (node (lf 7046897705) (lf 139103053766869) (lf 12886237248) (lf 7046897705))) (node (node (lf 13355901063) (lf 106115288703129) (lf 8121131065) (lf 16241279043)) (node (lf 117108525703317) (lf 15638012103) (lf 3408193) (lf 117108525703317)) (node (lf 157232310435854) (lf 16443482325) (lf 85771570872336) (lf 157232310435854)) (node (lf 7315234829) (lf 1585320401054597152) (lf 16912769148) (lf 7315234829))) (node (node (lf 13624270987) (lf 68723839311931) (lf 139104597410012) (lf 14630649946)) (node (lf 1253401) (lf 14027432139) (lf 3490127) (lf 1253401)) (node (lf 106113677893777) (lf 53332287348761) (lf 10200924184) (lf 106113677893777)) (node (lf 62125695688721) (lf 1630375) (lf 102266795671606) (lf 62125695688721))) (node (node (lf 3154255887) (lf 106115221553312) (lf 3522841) (lf 983141)) (node (lf 50031738724379) (lf 6510223433) (lf 3539297) (lf 50031738724379)) (node (lf 1482921) (lf 121510733439179) (lf 102265050841116) (lf 1482921)) (node (lf 8929061900174174208146) (lf 130307430383788) (lf 13087752250) (lf 8929061900174174208146)))) (node (node (node (lf 1006706695) (lf 101167352135830) (lf 1135041812513980596) (lf 138551351017536)) (node (lf 5570256915) (lf 1026937276964864194) (lf 3457327) (lf 5570256915)) (node (lf 51131384569877) (lf 7852433491) (lf 3309943) (lf 51131384569877)) (node (lf 12416524425) (lf 139103053766813) (lf 14362632278) (lf 12416524425))) (node (node (lf 110511187435657) (lf 1531963) (lf 66528306077785) (lf 16912449603)) (node (lf 1677910035) (lf 14564270217) (lf 3547567) (lf 1677910035)) (node (lf 4362346525) (lf 5973401623) (lf 105562780467216) (lf 4362346525)) (node (lf 11879686285) (lf 827491) (lf 548910) (lf 11879686285))) (node (node (lf 7453250302387237781643) (lf 68723570860061) (lf 3227907) (lf 827488)) (node (lf 119307280507029) (lf 14832771277) (lf 3342675) (lf 119307280507029)) (node (lf 352291) (lf 66526963769417) (lf 13087473688) (lf 352291)) (node (lf 106114751733905) (lf 66528037642281) (lf 117659958689846) (lf 106114751733905))) (node (node (lf 9664848010) (lf 680003) (lf 3522845) (lf 16241279082)) (node (lf 6107389979) (lf 62128917192777) (lf 3309929) (lf 6107389979)) (node (lf 1876149) (lf 120960977617050) (lf 119857237147676) (lf 1876149)) (node (lf 7852204085) (lf 1657386792527724592) (lf 15369453626) (lf 7852204085))))) (node (node (node (node (lf 9518817198302440800262) (lf 16443154611) (lf 134706483585203) (lf 138550948364346)) (node (lf 114908697043081) (lf 1859779) (lf 3490079) (lf 16912449648)) (node (lf 120407060603027) (lf 133605092925651) (lf 3506539) (lf 120407060603027)) (node (lf 12282290311) (lf 53332555817037) (lf 10469965852) (lf 12282290311))) (node (node (lf 9597689991) (lf 35737953558553) (lf 991287) (lf 786499)) (node (lf 14161207443) (lf 14430036103) (lf 3359035) (lf 14161207443)) (node (lf 8117288054694580748428) (lf 14564368595) (lf 3375485) (lf 8117288054694580748428)) (node (lf 102815948431499) (lf 1135028616763703452) (lf 1335402) (lf 102815948431499))) (node (node (lf 2885787659) (lf 12550815914) (lf 1711436585663037500) (lf 14362214486)) (node (lf 100615582834835) (lf 7181262859) (lf 3342661) (lf 100615582834835)) (node (lf 4362346513) (lf 118761685926086) (lf 9664593936) (lf 4362346513)) (node (lf 1360112928808026126) (lf 1908965) (lf 827438) (lf 1360112928808026126))) (node (node (lf 112710479093899) (lf 1441187618913386528) (lf 3514795) (lf 983136)) (node (lf 7969714099905612644488) (lf 8707854109071898132620) (lf 3539291) (lf 7969714099905612644488)) (node (lf 1466531) (lf 119311374647496) (lf 10201415704) (lf 1466531)) (node (lf 133602945179827) (lf 1630362445917470762) (lf 12214681654) (lf 133602945179827)))) (node (node (node (lf 1597575) (lf 3825655847) (lf 134156727763122) (lf 119859653066816)) (node (lf 7674638256168252850316) (lf 1745091) (lf 3260709) (lf 7674638256168252850316)) (node (lf 120409073868947) (lf 120410953375891) (lf 3457393) (lf 120409073868947)) (node (lf 3825606697) (lf 68725987057749) (lf 12214255651) (lf 3825606697))) (node (node (lf 11208351879) (lf 106115288719529) (lf 1684412238985347126) (lf 1597546)) (node (lf 7748434236364146507923) (lf 7047159881) (lf 3522875) (lf 7748434236364146507923)) (node (lf 990879889489035404) (lf 14832836821) (lf 3506557) (lf 990879889489035404)) (node (lf 4094009387) (lf 1585320401323098192) (lf 16241680498) (lf 4094009387))) (node (node (lf 10403029131) (lf 35738222026805) (lf 16980541660) (lf 14630518874)) (node (lf 118209782145171) (lf 6241755211) (lf 3359055) (lf 118209782145171)) (node (lf 53330676293657) (lf 118211594469526) (lf 85772107743256) (lf 53330676293657)) (node (lf 35737416622121) (lf 1859783) (lf 16241279022) (lf 35737416622121))) (node (node (lf 1171471) (lf 12953518256) (lf 3522833) (lf 1876080)) (node (lf 1269787) (lf 183623408467982) (lf 3473761) (lf 1269787)) (node (lf 1417379) (lf 1558296054712647706) (lf 138548666662936) (lf 1417379)) (node (lf 133602945163411) (lf 68727060930667) (lf 138550679928886) (lf 133602945163411)))) (node (node (node (lf 1335443) (lf 101717107957911) (lf 68727597867061) (lf 12885819456)) (node (lf 1812127763) (lf 1745101) (lf 3309863) (lf 1812127763)) (node (lf 981886983818403986) (lf 8929206032956583854226) (lf 3162487) (lf 981886983818403986)) (node (lf 11879653543) (lf 121510733455517) (lf 1335363) (lf 11879653543))) (node (node (lf 13356032135) (lf 106115288604825) (lf 8121032793) (lf 16241942642)) (node (lf 954862087250813074) (lf 13490512009) (lf 3473729) (lf 954862087250813074)) (node (lf 1318945) (lf 1761367) (lf 9664053264) (lf 1318945)) (node (lf 11879686315) (lf 1859683) (lf 12214255662) (lf 11879686315))) (node (node (lf 11476885643) (lf 33539064504349) (lf 3162371) (lf 133055537627226)) (node (lf 48929945346057) (lf 14832738507) (lf 3539279) (lf 48929945346057)) (node (lf 106113677861009) (lf 66526426882073) (lf 100065759117336) (lf 106113677861009)) (node (lf 62126769446957) (lf 127558517047462) (lf 105565330604086) (lf 62126769446957))) (node (node (lf 122891) (lf 1597507) (lf 3244315) (lf 1876088)) (node (lf 3959644179) (lf 7584096337) (lf 3195235) (lf 3959644179)) (node (lf 1876137) (lf 121510733439131) (lf 105563585773596) (lf 1876137)) (node (lf 4094074931) (lf 62129722499121) (lf 117660227125306) (lf 4094074931)))) (node (node (node (lf 1543626759) (lf 828762948696850582) (lf 1103514964915290292) (lf 14362001475)) (node (lf 10403094675) (lf 1630279) (lf 3506479) (lf 10403094675)) (node (lf 85837127663781805736280084) (lf 6241853525) (lf 3424633) (lf 85837127663781805736280084)) (node (lf 15637881001) (lf 139103053717661) (lf 14631067738) (lf 15637881001))) (node (node (lf 900812294115631238) (lf 33539064422427) (lf 66527500640313) (lf 119861129461846)) (node (lf 1677910023) (lf 8560262142083443769480) (lf 3178821) (lf 1677910023)) (node (lf 6509830173) (lf 5839052823) (lf 117657408552976) (lf 6509830173)) (node (lf 15906250925) (lf 860261) (lf 1597486) (lf 15906250925))) (node (node (lf 9887797121270329483274) (lf 68723839311925) (lf 3293443) (lf 1876064)) (node (lf 119307280490633) (lf 15906513101) (lf 3359067) (lf 119307280490633)) (node (lf 417827) (lf 53332287234073) (lf 117657945423896) (lf 417827)) (node (lf 97318323159184) (lf 13282196222757233557544) (lf 119858981978166) (lf 97318323159184))) (node (node (lf 9664848006) (lf 811075) (lf 3359007) (lf 983146)) (node (lf 50031738707987) (lf 62128917192721) (lf 3342697) (lf 50031738707987)) (node (lf 1026919682631073954) (lf 120960977551514) (lf 10469769244) (lf 1026919682631073954)) (node (lf 4094074901) (lf 1657386792259289136) (lf 12483117114) (lf 4094074901))))) (node (node (node (node (lf 1138823) (lf 12416622741) (lf 133605898215603) (lf 12885450816)) (node (lf 6493974569610265067656) (lf 696393) (lf 3522847) (lf 16241328242)) (node (lf 102814874558603) (lf 118211795902611) (lf 3285391) (lf 102814874558603)) (node (lf 819747502366670982) (lf 68725987057755) (lf 138548935098396) (lf 819747502366670982))) (node (node (lf 10134560903) (lf 66524816023607) (lf 942167) (lf 1597536)) (node (lf 12013756563) (lf 1646665) (lf 3391803) (lf 12013756563)) (node (lf 990879889489084564) (lf 14832804051) (lf 3391869) (lf 990879889489084564)) (node (lf 94569476931722) (lf 1135028616763637916) (lf 917539) (lf 94569476931722))) (node (node (lf 1812062219) (lf 12550815898) (lf 1711436585662906428) (lf 133055269191766)) (node (lf 118207768879251) (lf 120410282221707) (lf 3211591) (lf 118207768879251)) (node (lf 6509830161) (lf 118761685926038) (lf 133050571571216) (lf 6509830161)) (node (lf 1450033) (lf 1941733) (lf 1876014) (lf 1450033))) (node (node (lf 95118293082253) (lf 1441187618644951072) (lf 3547567) (lf 16912449632)) (node (lf 7969822190145161576596) (lf 183623811153990) (lf 3318163) (lf 7969822190145161576596)) (node (lf 1859747) (lf 119311240331416) (lf 10201464856) (lf 1859747)) (node (lf 133603213615283) (lf 1630362445917274154) (lf 12214730806) (lf 133603213615283)))) (node (node (node (lf 1204363) (lf 3825655831) (lf 133605831098546) (lf 12885688384)) (node (lf 7674638256168252833928) (lf 1679561) (lf 3309861) (lf 7674638256168252833928)) (node (lf 120409073868939) (lf 133605092909203) (lf 3482023) (lf 120409073868939)) (node (lf 3288670217) (lf 68725987057741) (lf 12215148598) (lf 3288670217))) (node (node (lf 13355835527) (lf 106115288719513) (lf 8121131113) (lf 917571)) (node (lf 86321931657363) (lf 14027399367) (lf 3350935) (lf 86321931657363)) (node (lf 157232310468630) (lf 16443449557) (lf 3383707) (lf 157232310468630)) (node (lf 4094042157) (lf 1585320401323098144) (lf 983075) (lf 4094042157))) (node (node (lf 11476770955) (lf 35738222026797) (lf 16980476124) (lf 15369715802)) (node (lf 118209782145159) (lf 5436448781) (lf 3408207) (lf 118209782145159)) (node (lf 88521223381137) (lf 1777753) (lf 10200834072) (lf 88521223381137)) (node (lf 62125695688745) (lf 1859751) (lf 983086) (lf 62125695688745))) (node (node (lf 3154255887) (lf 12953518240) (lf 3211543) (lf 16241279077)) (node (lf 3959660571) (lf 1712209) (lf 3490145) (lf 3959660571)) (node (lf 1482915) (lf 1558296054712582170) (lf 10469359644) (lf 1482915)) (node (lf 133603213598867) (lf 62129722712141) (lf 105565599039546) (lf 133603213598867)))) (node (node (node (lf 1597587) (lf 101717107859607) (lf 139104664576213) (lf 133053792796736)) (node (lf 3422740499) (lf 1876173) (lf 3359023) (lf 3422740499)) (node (lf 981886983818403978) (lf 1744981) (lf 3252619) (lf 981886983818403978)) (node (lf 12416524455) (lf 139103053766861) (lf 1597603) (lf 12416524455))) (node (node (lf 84122371432583) (lf 833265998702641304) (lf 8121032761) (lf 983107)) (node (lf 954862087519248530) (lf 14564335817) (lf 3506497) (lf 954862087519248530)) (node (lf 2214830105) (lf 5973401683) (lf 100065222246416) (lf 2214830105)) (node (lf 11611234445) (lf 13060808269526108487714) (lf 12482723886) (lf 11611234445))) (node (node (lf 13624369291) (lf 68723570860085) (lf 3187075) (lf 14630715482)) (node (lf 84628054252200188107210772) (lf 15906480331) (lf 3162451) (lf 84628054252200188107210772)) (node (lf 88521156264080) (lf 66526963769429) (lf 102264782405656) (lf 88521156264080)) (node (lf 62126769446953) (lf 1908841) (lf 12214362166) (lf 62126769446953))) (node (node (lf 122887) (lf 581699) (lf 3391773) (lf 16913309820)) (node (lf 3959644171) (lf 6510223377) (lf 3309923) (lf 3959644171)) (node (lf 1482925) (lf 120960977617098) (lf 10469531676) (lf 1482925)) (node (lf 4094107701) (lf 1657386792527921232) (lf 119859250413626) (lf 4094107701)))) (node (node (node (lf 4764852231) (lf 101167352037526) (lf 1135041811574325428) (lf 14362894422)) (node (lf 12013707411) (lf 12027664485213765386246) (lf 3522863) (lf 12013707411)) (node (lf 85837127663781805736280076) (lf 5973385237) (lf 3449251) (lf 85837127663781805736280076)) (node (lf 1400875) (lf 139103053652125) (lf 1335392) (lf 1400875))) (node (node (lf 900812294652502150) (lf 1414163272303001626) (lf 13872496542763149099064) (lf 14362083414)) (node (lf 3691192343) (lf 1663051) (lf 3195205) (lf 3691192343)) (node (lf 2214797329) (lf 119311441748119) (lf 119856431841296) (lf 2214797329)) (node (lf 15906218125) (lf 893029) (lf 14362001454) (lf 15906218125))) (node (node (lf 86321394720907) (lf 68723839311917) (lf 3326211) (lf 868448)) (node (lf 119309428007061) (lf 14027432077) (lf 3391835) (lf 119309428007061)) (node (lf 811043) (lf 66526963769369) (lf 119856968712216) (lf 811043)) (node (lf 1466419) (lf 128108407095464) (lf 12214599734) (lf 1466419))) (node (node (lf 9597698182) (lf 1630403) (lf 3408159) (lf 16912449642)) (node (lf 50031738707979) (lf 1728595) (lf 3359083) (lf 50031738707979)) (node (lf 1368103) (lf 120410617757850) (lf 10469851164) (lf 1368103)) (node (lf 93091568025198314593337364) (lf 1990771) (lf 12483166266) (lf 93091568025198314593337364))))) (node (node (node (node (lf 1204359) (lf 16443187381) (lf 134156727894226) (lf 13087801408)) (node (lf 7674566190327676371080) (lf 11953940565911115726914) (lf 3178789) (lf 138554706460786)) (node (lf 120407060603019) (lf 133605361361107) (lf 3375473) (lf 120407060603019)) (node (lf 3288670247) (lf 53332555816989) (lf 376867) (lf 3288670247))) (node (node (lf 13355786375) (lf 66524816023577) (lf 942135) (lf 1876163)) (node (lf 14161240211) (lf 7047028807) (lf 3473723) (lf 14161240211)) (node (lf 990879889489084556) (lf 16443416787) (lf 3416479) (lf 990879889489084556)) (node (lf 102266058326154) (lf 1135028616360984732) (lf 1335408) (lf 102266058326154))) (node (node (lf 2885902347) (lf 12550750362) (lf 1711436585126035516) (lf 14362280022)) (node (lf 118207768879239) (lf 112163810721930) (lf 3293511) (lf 118207768879239)) (node (lf 6510092321) (lf 972895731106496662) (lf 9664659472) (lf 6510092321)) (node (lf 35737416622125) (lf 2007269) (lf 868398) (lf 35737416622125))) (node (node (lf 112710479126669) (lf 106115288670369) (lf 3383707) (lf 1876074)) (node (lf 7969822186296669536392) (lf 183623811153934) (lf 3375457) (lf 7969822186296669536392)) (node (lf 10773348927599370633250) (lf 1794139) (lf 133051108442136) (lf 10773348927599370633250)) (node (lf 102816619585683) (lf 1630361895557480490) (lf 133053121708086) (lf 102816619585683)))) (node (node (node (lf 1335435) (lf 3691307031) (lf 2007157) (lf 15369502784)) (node (lf 1543675923) (lf 1745097) (lf 3326245) (lf 1543675923)) (node (lf 837755303000948874) (lf 133605361344659) (lf 3506545) (lf 837755303000948874)) (node (lf 7046832169) (lf 68725987057693) (lf 12483584058) (lf 7046832169))) (node (node (lf 11208417415) (lf 101717107875993) (lf 8121131097) (lf 1597552)) (node (lf 99516339658901) (lf 14564270279) (lf 3375425) (lf 99516339658901)) (node (lf 157232310468622) (lf 14564368533) (lf 83572547584016) (lf 157232310468622)) (node (lf 3288702989) (lf 1585320401323032608) (lf 1335416) (lf 3288702989))) (node (node (lf 10403045515) (lf 35738222026781) (lf 139104597410012) (lf 14630600794)) (node (lf 819738705199775878) (lf 7315496973) (lf 3457359) (lf 819738705199775878)) (node (lf 106113677893785) (lf 66526963769431) (lf 10939990040) (lf 106113677893785)) (node (lf 62126769446959) (lf 15235342503) (lf 16912449582) (lf 62126769446959))) (node (node (lf 139279) (lf 12953452704) (lf 3424537) (lf 16242221170)) (node (lf 6107144219) (lf 6510223437) (lf 3514795) (lf 6107144219)) (node (lf 1417385) (lf 1558295504352788506) (lf 100066027552796) (lf 1417385)) (node (lf 6863008549520194945170) (lf 139104127393965) (lf 12482797626) (lf 6863008549520194945170)))) (node (node (node (lf 873787397950750854) (lf 101167352135846) (lf 139104664576181) (lf 12885884992)) (node (lf 5570224147) (lf 1876181) (lf 3408175) (lf 5570224147)) (node (lf 981886983751221386) (lf 5973385299) (lf 3277175) (lf 981886983751221386)) (node (lf 12416589993) (lf 121510733389981) (lf 14362001443) (lf 12416589993))) (node (node (lf 92919001391241) (lf 864792845361676440) (lf 8120901689) (lf 1597560)) (node (lf 1237015) (lf 15638143177) (lf 3522881) (lf 1237015)) (node (lf 2214830097) (lf 5973401671) (lf 102264245534736) (lf 2214830097)) (node (lf 15906218155) (lf 1089996469384528034) (lf 12885426222) (lf 15906218155))) (node (node (lf 13624500363) (lf 68723570860077) (lf 3195139) (lf 138553095848026)) (node (lf 84628054252200188107210760) (lf 13758980237) (lf 3277139) (lf 84628054252200188107210760)) (node (lf 319523) (lf 53332287332377) (lf 105563317338136) (lf 319523)) (node (lf 106114751766673) (lf 66528037642313) (lf 13087719478) (lf 106114751766673))) (node (node (lf 385039) (lf 614467) (lf 3490077) (lf 917610)) (node (lf 6107127819) (lf 7583965201) (lf 3342691) (lf 6107127819)) (node (lf 1876141) (lf 990912328639266970) (lf 117658213859356) (lf 1876141)) (node (lf 3825639445) (lf 1657386792527921200) (lf 12483035194) (lf 3825639445)))) (node (node (node (lf 2617434119) (lf 100617260679318) (lf 991347) (lf 14630469699)) (node (lf 10403111059) (lf 14430052551) (lf 3162419) (lf 10403111059)) (node (lf 121506840682651) (lf 6241820693) (lf 3187075) (lf 121506840682651)) (node (lf 58827831894059) (lf 1135028616763703500) (lf 1876131) (lf 58827831894059))) (node (node (lf 1138699) (lf 1414163272302936090) (lf 2072701) (lf 15369683030)) (node (lf 5838675991) (lf 7181279307) (lf 3260741) (lf 5838675991)) (node (lf 4362346521) (lf 119311441649815) (lf 9664462864) (lf 4362346521)) (node (lf 1360113478899417102) (lf 958565) (lf 14630469678) (lf 1360113478899417102))) (node (node (lf 95117487743115) (lf 1581121) (lf 3350935) (lf 917600)) (node (lf 119309428072601) (lf 15906611405) (lf 3473755) (lf 119309428072601)) (node (lf 1368227) (lf 119311441764505) (lf 10201333784) (lf 1368227)) (node (lf 92487031301390908245950482) (lf 58830516477995) (lf 12214640694) (lf 92487031301390908245950482))) (node (node (lf 1187857) (lf 1663171) (lf 3440927) (lf 16241279088)) (node (lf 85232590957988797898440714) (lf 102158438002440724053245970) (lf 3391851) (lf 85232590957988797898440714)) (node (lf 10846928731713944436742) (lf 1810525) (lf 10469900316) (lf 10846928731713944436742)) (node (lf 12416622771) (lf 134706483716307) (lf 133053390143546) (lf 12416622771))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1702345c3090685 0xb92346c53f03a2 0xad414c468f85e6 0x11ee296847a8d23) (w 0x1a560968693895e 0x1a0432f835d0ac9 0x1a6607c812c8d2f 0x12d225bc465096d)) (q (w 0x1a6e241826508c6 0xd9228dc51d0a35 0xd8414c469d856a 0x125629684948d3f) (w 0x139a350c1470761 0x1a9609886a388f6 0x862251c52d0945 0xc241ba46a78442))) (q (q (w 0x1aae16886908d53 0x1212356c52d0a0d 0x1254283448588ca 0x1ac60e782648d5f) (w 0x1ace32883870afd 0x1ad624c850d0901 0xd2235bc24f0afd 0x3e409746b9818e)) (q (w 0x173421085bc8d77 0x108421485e88d7b 0x191c21185d88d7f 0x67c0df45d98d7e) (w 0x51c0a1853e8d83 0xec421d83fa8d87 0x12bc273850704ca 0x58c0f680168877)))) (q (q (q (w 0x121c28f849e8d8b 0x10720efc16703be 0xad41a44207840e 0xf441a4449f855a) (w 0x1b2635a812e8d8f 0x1b2e0a080bd0261 0x5ea366c1b70891 0x149c27446cf8462)) (q (w 0x166400b46d18a4a 0x13bc27646d38c3a 0x133a36bc4b50dab 0x13bc26846d98a1a) (w 0x1a8c1d744d18936 0x149429384b08db7 0x40c08380168963 0x1b7e29684da8dbb))) (q (q (w 0x118c25446e189ce 0x1b9629384a48dc7 0x17d2371c6e309c1 0x1b762f8858f0dba) (w 0x166e310859b002d 0x1b740848101020a 0x1b7636f85228c43 0x16463038591002d)) (q (w 0x16762ce8625002d 0x163e2f8858f002d 0x1b9e22681bb04dd 0x1a7a367c2330d9d) (w 0x1b5c131469f86be 0x126623084988dd3 0x1bae1e283c70891 0x44e08a800d0225))))) (q (q (q (q (w 0x4560088015021d 0xdd22cfc59f002d 0x8f2376c27f0502 0x119428846ef83ba) (w 0x163400b46f187f6 0x119424e458d8bae 0x1bd61ca82988de7 0x120a37bc5270a49)) (q (w 0x1084331446388c6 0x16640bd44838c7a 0x12ec14345998c7e 0x5840b182428c7f) (w 0x1be437586ce8df3 0x19d42d8817a8d9f 0x8c411986cf0b63 0x17cc21086008ceb))) (q (q (w 0x59c22f848e8df3 0xa1c0fb84c308bf 0x9ac0d9824283ef 0x1bee24a84e6891f) (w 0x58c10f46fd8382 0xa041a546ff82be 0x108c30b470184fa 0x108c33147038ba6)) (q (w 0x132a383c5dd0e0b 0x1c2e27387098a5a 0x149c26e470d85d2 0x1c4636c84808e1f) (w 0x4c2389c13105d2 0x133c174469b8d36 0x16ec00b44cf88c2 0x1bfc00b45898b12)))) (q (q (q (w 0x80405a46ff8e02 0xf041e384068e2b 0x70435a81308e2f 0xd7c18283448e33) (w 0x1c6e0f08242860b 0x30e06181e70431 0x173238ec4610a15 0x192a38fc5bd069e)) (q (w 0xe262bd86650712 0x8fa27ec52d09f9 0x8d2296c259033e 0x982390c16f02ea) (w 0x66c15d44b18962 0x1c8e0ff82448577 0x121c392c51f08a5 0xa243c1670006))) (q (q (w 0x1422229c45508a6 0x149c24b44558dee 0x15a2252c4a5092f 0x1732112c223044a) (w 0x12aa284c601033e 0x128c291446588ca 0x132e35684ca8957 0x118628584610965)) (q (w 0x106a1c8c3910de9 0x1434280450b865a 0xf92253c4a70d5b 0x129c11f46f5833e) (w 0x149c27f44a787ca 0x1abe35781be8e4f 0x113224bc49709fd 0xa041be44ff8662)))))) (q (q (q (q (q (w 0x147c26a472984fe 0xfac22344d58976 0x1cb6184837c8e57 0xd2a397c3eb07f1) (w 0xa62398c02f0066 0x127c1a287338656 0xae414c449f85b2 0xc9414c4735865a)) (q (w 0x1276378849c8e6f 0x153e2ac854f002d 0x119e2338523088d 0xa1c00187250975) (w 0x5a60b480168977 0x9bc13681970469 0x1bc60f4821e832f 0xeb2392c1e90491))) (q (q (w 0xa4c1d246e98dd2 0xbec1d843a38746 0x1ce6277850e874b 0xd1239dc1e90489) (w 0x1a7c35c473d8612 0x1cfe19884068d73 0xd123a0c30706f2 0x2223a1c34b055e)) (q (w 0xeb23a2c2d905c2 0xdfc09687478d46 0x1cb43a4c37501d6 0xb4c1bc474b8612) (w 0x7a4206474d86fa 0x1d46293847c8e9f 0xde41ba8055058d 0x80c201841a8ea7)))) (q (q (q (w 0xda423384da8eab 0xb9c38583aa88cf 0xfac1f044db85e6 0x9c159803c8eaf) (w 0x53c13640278332 0x13763a884dc8333 0x1d4607c836d0d32 0x1d6616080ef06d9)) (q (w 0x1406280850d09bd 0x4bc286c6a30761 0x1d7603782f50eb7 0xf23afc0ed0259) (w 0x8e046808b0046 0xdac046c6e10759 0x13b639c84ec8ec3 0x10221fbc1d507ed))) (q (q (w 0xf641fb473983d2 0x1d8e17983ae87ef 0x1d961d8870b05c9 0xfd23b3c50d0259) (w 0xbc41d8476985e6 0x1db61ae83ac8ed7 0x8723b7c1410aa1 0x130c143422f845e)) (q (w 0x1dc6351812c8987 0x1dce1a180310689 0x1dd61fa84ed0755 0x4ba3bbc4cb07e9) (w 0x80c20e47798d46 0xeba3bdc407081a 0x8ac10b477d8dc2 0x13a417983aa8eff))))) (q (q (q (q (w 0x1102292c5250a4e 0x11542204781885a 0x1156219842f07ea 0x9023c1c4e70755) (w 0xd4043478581f2 0x1e2607c836c8f0f 0xd0c1a580c906c9 0x130626082868f17)) (q (w 0xb9c3c6c70b075d 0xa1a3c8c06f0f1f 0x1c341d844d589aa 0x138627784e08f27) (w 0x1c523cac29b05d1 0x58c0f8409d813a 0x6160af818483e3 0x106a188c2810621))) (q (q (w 0x5941db441b878e 0xc4e1408312876f 0x10620d2c1610349 0x58c0f74419878e) (w 0x81e1e3820683df 0x69a20ec3c70839 0xf141f841a782c2 0xb1e13f82c6878b)) (q (w 0xf721f8c27f0d55 0xf1c39a43dd8786 0x142e1e3850a8d57 0xa7238ac3c70ea9) (w 0xeec1ed429d84ea 0xbfe13c82fe87b7 0xed20bfc15702fd 0x31418243b582ba)))) (q (q (q (w 0x77e0ad81de860b 0xa24fc701093d 0x1174001445b88b6 0x115e22b800288bb) (w 0x59a001c4590005 0x122c0b344598912 0x59e24681668913 0xa1a0fec4a103f9)) (q (w 0x12fc143448b897a 0x123628b842a850f 0x10aa250c5190855 0x149c23a442b8a26) (w 0x11be28e846e88eb 0x11aa23bc4ef08ed 0x12e4238446b8972 0x11e625c847888e3))) (q (q (w 0x13ca215c51f0855 0x148422b44b98a42 0x1166290845888af 0xa245c5210915) (w 0x141424440038a2a 0xa1e28282868913 0x116a25ec4e5098d 0x1394260445b89ca)) (q (w 0x1176256845c897f 0x5a0afc15f002d 0x59400b416d82da 0x5860b0801682cb) (w 0x5a0b1c163002d 0x164c00b416b82d6 0x13062d58016895b 0x5a263c5a7002d))))))) (q (q (q (q (q (q (w 0x168c00b44e58b5e 0x26004817a802f 0x5ea007c00f02f5 0x16540bd40138026) (w 0xee413d83b482f7 0x13be313859e876b 0x1c521dbc3c1076d 0xa0c0b244f3864e)) (q (w 0x9ce13984ac82cb 0x13020bdc62702f5 0x18bc26344ad8c66 0x131e31b84e48983) (w 0x1d7200bc62b002d 0xa8c18844e5828a 0x58a188c0a902c6 0xdba282c00f0012))) (q (q (w 0xb043a845138582 0x145e02981a48a2b 0xf9228cc0a70489 0xc9439f423b8476) (w 0x1024193840c8a3b 0x1486388812e8a3f 0x102a293c45d09b1 0x1484173459385fa)) (q (w 0x1be03782f70a43 0xf822cac1dd0d4d 0x3241a243e18e4e 0x168e186834a8b3f) (w 0x9ba2d3c2a30695 0xa6c17245ab838a 0x189e20f85cc8b5f 0x119a1f0c3e10999)))) (q (q (q (w 0x982233c3eb0582 0xb92315c12d0d26 0xd22265c3f50996 0x27c2c44633816e) (w 0x1622349c3450ee6 0xdd41bc809f00aa 0xfd2353c3450ee6 0x11841fd471587d6)) (q (w 0x8b40cc473584ca 0x1d4614d834a8e7f 0x112a3aac02d0695 0x171414c841506fe) (w 0x74293475d8b76 0xb9c0d0809905fe 0xb942da836906da 0xecc0f482c107ce))) (q (q (w 0xc0c203840b0b8e 0x108c35e84210b66 0x139c38486df09fa 0xc5420a875d0756) (w 0x16e42e285bb0532 0xbcc2e585cd0b0e 0x8b413641a18b92 0x51c0a085b70aa2)) (q (w 0x3243b78764862b 0xbcc1a183450536 0x3ac03181268a4f 0x1b7c066836f0b12) (w 0xec414d84e70692 0xbf418683150eca 0x15b421185b30a4e 0x1724179837f070e))))) (q (q (q (q (w 0x18e2df82c10b9a 0x136414e828505fd 0x11404c845d0992 0x1a3c1b4836d003a) (w 0x139c38486df050b 0xb0403183ab09b6 0xbcc2e585870b72 0xccc2df81a10b92)) (q (w 0x1132031c6bd0b8e 0x52437441a186fe 0x135626a82fe89b3 0xa72031c0630b9d) (w 0xb9c3478527803a 0x107c03146e985e6 0xa62031c5cd0b82 0x11343b7c39b073a))) (q (q (w 0x16ec09d87978ada 0x3bc3cb47998b8a 0x1e5e1b685c50b76 0x1b7c1a382fd06d1) (w 0x132c06485070536 0x108c21985b307ea 0x15441f485c70582 0x1e5a1a3c2f306ba)) (q (w 0xeba265c5c70582 0x132c38784e90f32 0x17242df82f3068e 0xd1e2e785cd0e3e) (w 0xb0421987770dd1 0xd3c1ac83e90b8e 0xea41bf85c9089a 0x170c1c1848b098a)))) (q (q (q (w 0xd561ac83550b72 0xea6173852705c9 0x17040318355068d 0x18e2e785bf0b9a) (w 0x74264809908b9 0x1a3c1b4836d008e 0xb041f284db0dd2 0xfa43ba85c707ae)) (q (w 0x132c17985870b72 0x13f436f87090842 0xd3417983ab09ce 0x173c2e685c90b82) (w 0x1ba41da83e08133 0x122c25f84c509ea 0x1b5418a83b0868f 0xd1c1eb83f50a1e))) (q (q (w 0x171c16084230b66 0x17342dc85c307d2 0xf8619985c905e6 0x1132117c181045d) (w 0x1d74149836307c2 0xe0c1c086270b96 0x173c2e0809906fe 0xcac2254099869a)) (q (w 0x16fc04c806286c7 0x2660a5826080c7 0xd0a1f0c41f0b95 0x1a3c1b4829b05fa) (w 0xebc09983148917 0x16cc1fa850f0daa 0xbcc1f484230866 0x132c099877c862b)))))) (q (q (q (q (q (w 0x132e2e7836700c6 0x132c27ac29f0691 0xc5421185b30192 0xd742a8871f069a) (w 0xc562e482f30b9a 0xc5422a83eb0b8d 0xc562e482f30b9a 0x171c160828509b5)) (q (w 0x108427387090dbe 0x161c2dc82f30756 0x172418a86270b9a 0xc5616085c6850b) (w 0x17341c283550b9d 0xc0c2034355850a 0x3241a444cb882a 0x170c1a385c68a4f))) (q (q (w 0xfa415283150b72 0xec40998062862b 0xf5c1fa850f0daa 0xc542e382c1068e) (w 0xd9c2dc85c307d2 0xe141c083830c4e 0x17342108355050a 0x173a031c5c905e6)) (q (w 0xa1403183850342 0x68616a82c680c7 0x21a142c15104dd 0x3342d3431585ae) (w 0x37c0708086868f 0x1d4c1b2821b05ae 0xabc1e7853307e2 0x10341a584e5065a)))) (q (q (q (w 0x294065807d0816 0x15434983470b12 0xc241ba837901d6 0x108c20f85b30b96) (w 0xdfc2e685c50b76 0x1f603185bf0d7a 0xd341f083090d4d 0x17341bf86bd00fa)) (q (w 0x13ea03ec0630b7e 0xa7c1a140df88be 0x111436883ac81c3 0x98436b83ac8437) (w 0xfac3c083f485af 0x13a438e86f70b8e 0x172417983ab09d6 0x1e2a1aac5cd00fa))) (q (q (w 0xa3414982bd0b5e 0x1c921b3c75306ea 0x1d2c07585b500ae 0x16240a0812d0ebe) (w 0x1a7c05b80cb0aa2 0xa7c2b683430696 0xd9c1c883950732 0x13c427384850e12)) (q (w 0x173c2e482f30756 0x172c184834706aa 0x1af4211841f0b66 0x16fc2e685c50b76) (w 0x1cf203ec07d00c6 0x107c2d985cb0192 0x1c7c1ae85510846 0x18c2df807d069a))))) (q (q (q (q (w 0x27407340638b9a 0xd5615e82e680fb 0xd9e05b84850259 0x13621e7c1090489) (w 0xa8c1a443d7849e 0x136636d812c87c3 0x1702272c0a90a31 0x7a410b406380c6)) (q (w 0x143e38882e689f7 0x14661cb83930531 0x9641d786d1088d 0x7fc0f84533871e) (w 0xf820ffc21f043a 0xb643484551819a 0x34c098456d8656 0x40c1bc40818102))) (q (q (w 0x161e128826281a7 0xbc0ca82150309 0xdb20c2c34907a6 0x12c422241958dc2) (w 0x12c6187840c842b 0x122e38486df0915 0x2f4096458989ce 0xb7c16a83748b5f)) (q (w 0x16d6179871485ab 0xfe22dcc005019d 0x13cc22745bb89da 0x74c0ea845e889f) (w 0x7560a8826c83a7 0x19d22dfc2d30e65 0x1706136826f03ae 0x170e18680cb0689)))) (q (q (q (w 0x1716187810b06f9 0x171e1fa84ed0761 0xc4a069c30f01a5 0xa4c1e245c98646) (w 0x13b627683fa8b9f 0x8fa313c6c50489 0x105c22546758dc6 0x1a4e0dd84488d23)) (q (w 0xe92353c1c504d5 0xec22ddc2fb0b76 0x28c0af44ed89da 0xc740fb46bd805e) (w 0x46c0c581af059a 0xb041b641af823a 0xd7411382d683ef 0x3cc07a845c863b))) (q (q (w 0x9840fc844481e7 0xe1c1eb40f584b6 0x71c0e5816683f3 0x4c007858c82cf) (w 0x42412341c78bc2 0x71e00481c68397 0x96e1968323080d 0x65607c81950755)) (q (w 0xc8e1d686e106d1 0x71a368c70b05cd 0x8cc13841c78bc2 0x8c413646e383b2) (w 0x1c2e0eb826e8dd3 0x4aa38fc1ed0489 0x12c204dc1270136 0x12c62eb858d0d8a)))))))) (q (q (q (q (q (q (q (w 0x14b221cc4390881 0x8cc0e3472581e2 0x3bc097473d8462 0x14b4255872a8e97) (w 0xe441bc44ab84b2 0x1cbc0cf86ae8ebb 0xa6419583788d5f 0x17262e483488eeb)) (q (w 0x7ba3bbc0a102c5 0x1e0620684070406 0x10323cbc3090819 0x1e6618484070406) (w 0x10320d5c1ab090d 0x7be184879903de 0x15723bac74d0ee9 0x125c1f247998296))) (q (q (w 0x112416f83a087cb 0xac41a444978896 0x11a402d479b856e 0x6f402c405b8006) (w 0xa7c3ba4469836e 0x1dd6380834b068a 0xf123cec3650689 0x1e7e13584490376)) (q (w 0x1d7614c83070eb9 0x1e8622b849102fd 0x14fa2e3c2f30b8d 0x1b441d842f785ee) (w 0x51429c46d185e6 0x3b42bf47a38c1a 0xbcc17347a58bfa 0x3c00484ac8f4f)))) (q (q (q (w 0x242c744ad8cde 0x163e00985f9001e 0x1ea61b983250625 0x2400780130b21) (w 0x147c10347ab8c1e 0x1d3416347ad8812 0x106a3d7c37d058f 0x1b340d244ff89fe)) (q (w 0x106627f84188d9b 0x13fe1c283870b09 0x15722c2c2f30761 0xb9a3d8c65506ba) (w 0x13dc1da47b38e12 0xb04172445f88be 0x13de16082e685cb 0x1e723dac2f50761))) (q (q (w 0x1e7614682930626 0x13fc2bc838f0cad 0x1ede16f83c489ff 0xe222c9c40f0b25) (w 0x1edc225438989fe 0x1dcc06744ff8892 0x41c1bd47b7868a 0x1eee01c80e28f73)) (q (w 0xf72087c055021d 0xf8a0cdc19b056e 0x147c20e43e3833e 0x15408b451f8812) (w 0xd3c1a9855e8f7b 0x15a41a8866286a7 0xd742ad435386a6 0x8ac13847bf8c7a))))) (q (q (q (q (w 0x100c05481f08f83 0x1efc32347c38406 0x1bfc369435386a6 0x85c05081f08dff) (w 0xf1422847bf843a 0x16be09a85ae8f8b 0x3a401982b30075 0xbcc2f242b38692)) (q (w 0x1f2603b81308f8f 0x13c42428077025d 0xede14183b68f97 0x1ea235ec2810d79) (w 0x8b439e47a9814e 0x1b0e36187a28e7b 0x14122dfc27f0b7d 0xa0418845058026))) (q (q (w 0x1ae600586b88623 0x1dea3a9c6ed0ea5 0x9e426a477b8e2e 0x1e4002807a89ab) (w 0x1ee0bd850480f3 0x9aa18ec14b0639 0x17e42c745058e42 0x1c8601487548b1f)) (q (w 0x9aa3aac6d50759 0xbd42a447a38452 0x18f429986488f9b 0x5ec0af45338aee) (w 0x37c1ed47cf801e 0x3c00984c681bf 0x1f4e33987d18012 0x143a3eac3270689)))) (q (q (q (w 0x27c122450f8582 0x145e28b82448faf 0x86238dc1750e36 0x7a43d647d98192) (w 0x140628083e68fb7 0x13ea3d9c2c10f65 0x4c0b247dd8302 0x1f7e1e08009001e)) (q (w 0x1dca3f0c1e100f5 0x4241bd47e38612 0x167e17e859e8fcb 0x1f9e0eb81d90fc1) (w 0x8623f4c1e90485 0x1fae0f484fb005e 0x11223f6c15103b5 0x1ea422544198832))) (q (q (w 0xabc39944f389e6 0x1cce1a2834b0e02 0x13fc20c85cf0835 0x173c0dd84188b9f) (w 0x8740c087e08fdf 0x164c22247f18432 0x6dc0d2459386d6 0x14c02b872c8fe7)) (q (w 0x3c009854e8feb 0x15862b080090ac2 0x5a19dc33b0261 0x199c009800f0012) (w 0x4c0048160802f 0x8ac3ef851e8fef 0x1fee07685788ff3 0x1b023fec12f0d76)))))) (q (q (q (q (q (w 0x129a1f2c19f07ca 0xb0432544a7833e 0x1fee07c87fa8fff 0x1cde00587370ee5) (w 0x3c00980090b39 0x200e21385e89003 0x198a402c41f0acd 0x20263308807883e)) (q (w 0x194c405c41f0ca9 0x4f40a0853e8ca7 0x6fc35a86ba901b 0x200632d8800901f) (w 0x198237dc6fb037d 0x4c2564811883e 0x6fc26882e6895b 0x205620f86009027))) (q (q (w 0x160240bc06d101d 0xc243ba4819883e 0xac415b868a9037 0xab415a868a8563) (w 0x14741e4868a856b 0x1cb415882990b7e 0xc241bc874d0e52 0x207603b86a48793)) (q (w 0x1dc0e0481f8ec6 0x88c09f82609043 0x31406381609047 0x209e03b8718904b) (w 0xa0c140828b0ef5 0x20ae0d187e89053 0xdb2416c0a10689 0x1b4097436d8cea)))) (q (q (q (w 0x67c40b467581f2 0xe2e1c584be902f 0x1cba04cc2270131 0xd643b5482f85e6) (w 0xe2e1c6838a8ed7 0xe36208841308bd 0xec2208c7410531 0xbe617c83f50556)) (q (w 0x104e259871d105d 0x98a21cc4390755 0xd3435044138826 0x12ce075877888bf) (w 0x132414e46a1875e 0x10bc222445d88ba 0x14ac21b87548e83 0xb5a10ac445042a))) (q (q (w 0x85610a8431085e 0x18f216bc0ed0aed 0x1c3c2c94431828e 0xaa425d452b8dee) (w 0x104190808f0036 0xeb41d78445059a 0x47408d812f025a 0x11dc23186d50a46)) (q (w 0xe3c11e84a90946 0x1d6200dc25901da 0xa1429d404189ba 0xa1601280848237) (w 0x6fa166c3b707a5 0x3e429543218d6a 0x107c3234477870a 0x1bbc23b44bb8c8a))))) (q (q (q (q (w 0xb043c4447781f2 0xa1e143848c8a57 0x104a246c0bb01e5 0x1d8a209c251039e) (w 0x1dc3604593870a 0xbcc21d84950be6 0x191c2de8643039e 0x51c304863d0c82)) (q (w 0x1aea2dec6090c7a 0xb0437a463d80ee 0x1b04252823e8ddf 0x19409544a5833e) (w 0x10c0d8805a8deb 0x111c05c80bb059e 0x1bdc3af811d047e 0x13a4242847908ca))) (q (q (w 0x10e076825909e2 0x16e21084250d09 0x91a08ec6a50761 0x108430b41b18366) (w 0x111e3b18680859f 0xe001847301fd 0x3fe09886b50385 0xba2239c7cb0759)) (q (w 0x139c24287090676 0xcdc389433b89e2 0xcde19d83b10672 0x150a164c2c90531) (w 0x9aa19cc2f505e6 0x3ac3b841b18362 0x2fe05f87c88677 0x19ca23cc8050ad1)))) (q (q (q (w 0x3c3fb46b5883e 0x3c088417b82f6 0x145c12147138026 0x12b633784ac8a2f) (w 0x85a02bc0570341 0xbcc30941a182be 0x15241c2853c8eab 0x125410781c08ebf)) (q (w 0x3bc328420f895e 0x1b5c35847718afe 0x108c2a346d78ec6 0x195421185da8f97) (w 0x1a2421185ea8fef 0x4bc1c38040905f 0x1dc4328867700ee 0x1c4c12440418afe))) (q (q (w 0x108c2c1424982f6 0x1dc61bf83ae8e27 0x1d2a418c41f0a89 0x6043df4833890a) (w 0x1f2e3e585348f7f 0x11de372825108ed 0x442389c7130add 0x922088c005000e)) (q (w 0x1c08b424980f6 0x26c3de4835800a 0x2c409142e385c6 0x58c0d043938726) (w 0x1426284867a8343 0x82e105820d104d 0x302106c20f0d35 0x55c0e140c188da))))))) (q (q (q (q (q (q (w 0x174043420f82b2 0xb8e171812688db 0x11323dec05b0975 0x4c26048278732) (w 0x133a41bc00f0012 0x4ec2b944cf8536 0x1e160cf87849073 0x1e223acc3870eb1)) (q (w 0x200a280c19f0a02 0x3b40974803883e 0x138a41ec13b1077 0x1dc3ac813b1066) (w 0xb04077806e8eb3 0x17ec33a854080df 0x15f403b883c81df 0x4ec3fe46758bf6))) (q (q (w 0x1ff62fa857900ee 0x8cc39e84230fa5 0x1b6c3a542318462 0x5d427f46db870e) (w 0x20f60a9826e9067 0x1a242c187250ca9 0x14b2392c6010cf6 0x1804344858301da)) (q (w 0x1d2e3a587fc907f 0x21062fe819f0ced 0x15042a486af0a85 0x1c435748438a6e) (w 0x1f6229fc53f05ee 0x207a03ec0c900fa 0x19242bb8845871e 0x211e05b80c90c86)))) (q (q (q (w 0x120424c86a70d81 0x1b6e17986da9093 0x7023a5c74b0ae1 0x108c300484b8d4e) (w 0x54c371484d8ba2 0xb5e16b85f28dc7 0x155a077c0ef0c9d 0x1552427c1470282)) (q (w 0x1a02428c55d0c7a 0x166a429c5e50846 0x166e009800f0012 0x50429781d70ac1) (w 0x4ec2a54855828a 0x19ac41b48578282 0x2fc179850c906f 0x216e210868090b3))) (q (q (w 0x1dc17980ed0eb5 0x21762a585650aaa 0x12143fe82c10ce9 0xbcc36883b109e2) (w 0xbcc35940418082 0x139c1d683b10ceb 0x1dc36d485f88f6 0x191c42c86808db7)) (q (w 0x90a42cc3530ad2 0x544385417b82f6 0x14dc31e853c90c3 0xf640ab87a090c7) (w 0x55e0e883fb0382 0xf662fe863d0ca1 0x1e8632a80f90c01 0x18022cdc64d0b35))))) (q (q (q (q (w 0x214431e886586ba 0xd7429748518f62 0xeb41d782f50a8e 0x1214235808090cf) (w 0x1bac3f0817a8103 0x15ac1ae868882f7 0x1d2e03b874a88d7 0x160a3f0c8650aa9)) (q (w 0xe143e64865871e 0x15fa3e6c3b1075a 0x11aa434c683071e 0x1f363e68867070a) (w 0x18f2432c8650d11 0x107c25647478e8e 0x7640a88270895b 0xebc179869684e3))) (q (q (w 0x504297486b875a 0x1c429e486d828a 0x1c40e881c080e3 0x190a038c6510a7a) (w 0x61c0bf453d90b6 0x7da42dc1bf0386 0x207a26ec12f09ba 0x75c19c486f816e)) (q (w 0xccc210885890e3 0x19cc03d485981a2 0x21660a0885890e7 0x21d603b83390239) (w 0x75c0dd882702a9 0x1bc2413c26d04d6 0x5c43df48778052 0x4b4351886a8f7f)))) (q (q (q (w 0x1a8e1ba80eb06fe 0x1dc17986a70d5d 0x19242f986410c86 0x21ee1e6840c90f3) (w 0x21f610e83d10695 0xdf243dc87b042d 0xcac1d346a38d46 0xe9e1a6887502a2)) (q (w 0x1a2c14f83cb0821 0xb1402a8753074e 0x21ec3bb826d0d46 0x1c5c43e80b71052) (w 0xe9e43c8309068e 0xe9a208c81d10d5 0xe9e068814110b2 0x14cc0e281d10235))) (q (q (w 0xbcc32083eb0d5e 0x19242f9864300ee 0x81c196868a8237 0xc243d6840b0796) (w 0xf2c12d83648a67 0x84c1a58345053e 0x46c1848533103b 0xa4c19887528237)) (q (w 0x46c1d34207840e 0x46e42c814101a2 0x1b417d81d10d5d 0x1c3c0fb86408663) (w 0x3e41c2863d08fa 0xe9e31d86490be6 0x12143a586990ff9 0x6e409446af89e2)))))) (q (q (q (q (q (w 0x75c13541b984d6 0x6e60dc815490f3 0x1ec1368879073e 0xd241b2828d0522) (w 0x20d4066821d0066 0xe24357886a8067 0x218c0e883d88d5f 0x13c437984850382)) (q (w 0xec43e687b087b3 0xce4097847b09ce 0x4ac075815100ee 0x1ec43da48358252) (w 0x1d7e43387cd0ebe 0x1b94273876d0e49 0x1c961c4847d08f6 0x1d2c3fe80f90ec1))) (q (q (w 0x3441c4872510a2 0x1fb413647258282 0xf3428f81750f46 0xd743b0474b842e) (w 0x21cc3b6c38501f2 0x5042cd85b10b1e 0x47c16980588f6b 0x20d403c81b3073e)) (q (w 0x9b4030815104d6 0x2cc01981630f6a 0x20a4068874b03c6 0xbf43928303061a) (w 0x46c0a08859074e 0x1ac0eb87448067 0x1214428813110ea 0x21ac14684f1007a)))) (q (q (q (w 0x18441a837f073e 0x87c05b80cd02d6 0x20a43d687f9079a 0x1f4a02cc2290166) (w 0x166c2d8858f0eda 0x1e541e940798282 0x20d41cf828d07ba 0x139c384833900ee)) (q (w 0x1e6c1e942d38ebe 0x18414c831107bb 0x8a034c17700d2 0xa3416981d702a2) (w 0x1a441a839f05b2 0x1014108821300f2 0xcc11480b300b2 0xc0c186882901a2))) (q (q (w 0x21641d382fd0e4a 0x210a019c11b0282 0x21d40e284f10102 0x9ac03b83390ebe) (w 0x2dc357826d02a2 0x21641d380d110fa 0x166019811b0282 0x1a6114807b0ff1)) (q (w 0xf2c20e832d0685 0x8a440e87ad0816 0x21641d380d100b2 0xce019811b0282) (w 0x16603b86a50ebd 0x1e603b833905d1 0x20603b86a70e31 0x2dc02c82710d5d))))) (q (q (q (q (w 0x1661158181043a 0x9c603b83d90ebd 0x50406880590065 0xcc42a340338236) (w 0x11ac1ae86970cf6 0x18409440598fc2 0x9c15c834880c3 0xa4c1b24027807a)) (q (w 0x46e0c0877e807b 0x139c32183530b09 0x4b40b2847b019a 0x20ac12280eb013e) (w 0x1c6c05b851f0fbe 0xf343ed412983d2 0xae60f482190de2 0x3340b241298252))) (q (q (w 0x46c09442d38196 0x504068803303d2 0x76c3d1403390b2 0x21142be431182ea) (w 0x12aa1d3c67d0cee 0x1d221ecc38f01da 0x1f4a20ec74d058a 0x1a9643084ad895a)) (q (w 0x202353c83f0cf5 0x2060be80b70282 0xec420f82f30cfd 0x11ec37284e70d4e) (w 0x19ba353c7c908fa 0x20fa357c673083e 0x1a9c23e835d0dca 0x85a1d3c3a70f92)))) (q (q (q (w 0x34402c40818102 0x2dc0a0887500b3 0x1a9635286a68e33 0x1f4440f886110c9) (w 0x1a941ae86970ce6 0x8a438c814101a2 0x20605b80330102 0x1a961d882f310d1)) (q (w 0xc440a88141074d 0x28410981f104da 0x20601980b70102 0x1dc19c870d0ebd) (w 0x1a2400d8582874f 0x180431a85ad0ce2 0xa5c43c807a8037 0xd2c1a2829f06ca))) (q (q (w 0x1a9e10c81f10152 0xeb2386c41f0cfd 0x208424d86d50d4a 0x9b41358151038a) (w 0x2192352c2290622 0x1c661d685850e1a 0x1a2443280430b05 0x50430086350b5a)) (q (w 0x1d1603b86d08e4b 0x7c403c80a90ea1 0x1dd2188c2190622 0x1d260ff821f0152) (w 0x142413a81571061 0x70c03c8841008e 0x12b40bb874902fa 0x4bc07583110452))))))))) (q (q (q (q (q (q (q (q (w 0x1bcc24287090e3a 0x2ec27884e709d6 0xce443a83b10172 0x1ef4104805900ee) (w 0x1660a080330102 0x1a941ae81d50035 0x8740ee817d0d4e 0xcc04087bd0432)) (q (w 0x1d2200dc0d10282 0x1e60ff821f014a 0x1a1c2c0838f0085 0x107c31885ff0b52) (w 0x2192021c1410e4a 0x10c435871906ba 0x6c11484ad10c2 0xcc068814100fe))) (q (q (w 0x87c054834a8037 0xe9c0be829b03fe 0x1ef400d805904e2 0x3440a080330102) (w 0x19ec19886808037 0x10e30086890a8e 0x166301819f0cf9 0x132428c82a50539)) (q (w 0x3b4079837b0b06 0xba405d865501d6 0x1c24098863d025e 0xaf427884e7090a) (w 0x1dc17987450762 0x16b433986350282 0x7fc0c186fe80ff 0x180403f86808103)))) (q (q (q (w 0x6c11587be80ff 0xbcc08e401b8066 0x47632180f380ee 0x9aa0abc1e10e35) (w 0x123c3e741e18fce 0x1abc0ab81e1042e 0x91419d8718842f 0x8a410984ad10c2)) (q (w 0x47406680cb042e 0x50442c80b710ea 0x212a10bc0330036 0xce41d884f10de6) (w 0x1abc0f0427180ee 0x86410e817d04e2 0xf840cd83d284e3 0x8440d186ff0546))) (q (q (w 0x3ac122824703ce 0x13c4242819b825e 0xedc03b83390762 0x1dc0cd41e78976) (w 0x218438c84f1090a 0x8a425d84ad03ce 0x6c1db821704e2 0x66e0a088590066)) (q (w 0x1a020f3c70d0d01 0x3cc0f34217883e 0x5bc3f88271816e 0x6c0cd822b02e6) (w 0xdea019c0330282 0x1ec431086d906aa 0xdfc1c288650902 0x11ac11c881f0262))))) (q (q (q (q (w 0x1bfa0cdc2f300ee 0xc3d8803f0616 0x4bc435838f070a 0x134c384848509ce) (w 0xd141a4829b05d2 0x66c05b80b90176 0x1a042a8807705e6 0x11ac1a986350b5a)) (q (w 0x6c11c814101a2 0x2164019835d069a 0x47c1b981108007 0xce31b807e8037) (w 0x1a8c1bc80550eed 0x2dc376830910f6 0xec41bf8675019a 0x1f2423d84e7075a))) (q (q (w 0x2dc08e887503aa 0x446413859880ff 0x4440cdc30910f9 0x8740c0821903c6) (w 0x78e16087448223 0xa7632186410c76 0x1f0c1b2828d0f3d 0xa741a4887d0996)) (q (w 0x8741e883cd0222 0x22203fc07f0432 0x1443ae86ab056a 0x102c0eb805f00aa) (w 0x1f7c351841d0686 0xa0c1e083cb05a6 0x17e05b87970612 0x1f7c430885f0f91)))) (q (q (q (w 0xf540c2411190ea 0x103c19e8341087a 0x884088844b081a 0xeb41bf847f0a36) (w 0x2dc3e4847b09ce 0x84c08e887500be 0x1fc1158229016e 0x1bcc249885a80bf)) (q (w 0xec416184f108b6 0x67c03b82f30e8a 0x17cc32080b90176 0x165c30d8643023a) (w 0x132c1b241118282 0xd141a582af0796 0xec42598060823b 0x18619c815500ee))) (q (q (w 0x2184044806b0081 0x113413381bd00c2 0x13dc07740418dce 0x1bcc242870900e2) (w 0x13c4273833900ee 0xdfc1d083ad10c2 0xf1c146800f0082 0x9c20483650d3a)) (q (w 0x60c1e6815f0d8e 0x1c04115821f02fa 0x8a418180b30612 0xf72013c11d061a) (w 0x112416f8299053e 0x1f0c27f81770896 0xc0c0138211080a 0x17c0888701023a)))))) (q (q (q (q (q (w 0x344104807f0066 0x9e00188590282 0x160a020c69309fd 0x17e34086550db6) (w 0xd141a582af06c9 0x1b6415f83a880c3 0x1284240863f097a 0x872038c1310856)) (q (w 0xbcc03880b70d8e 0x18d4338867b00ee 0xff4104869706a6 0xb2431f40b3869a) (w 0xd242298303053e 0x2dc05c80bb023a 0xbcc0b58071007e 0x1f4c2a885c300ee))) (q (q (w 0x18d42d686710cf6 0x1a5c1a986730c6e 0x82405982290456 0xd341fe814101a2) (w 0x9c1ae835b06ae 0x9c2013c00310b2 0x114201fc0270282 0xc4c0ba83c5064a)) (q (w 0x2a43e181f10f3a 0x2ce0ba87c480e3 0x1a9c05281b904d9 0xcac05981f100f6) (w 0xa5c149832d065e 0x8643df834500c2 0x7c402087a280f7 0x86403d80a90f86)))) (q (q (q (w 0x44401f802701a2 0x1ee10488590006 0x17fc0e183df07c5 0x1bcc27e87450cf2) (w 0x139c0f3841f00d6 0xfa41d6846909e2 0x11241bf87a906e2 0xd94148800f0896)) (q (w 0x20420d817d0d8e 0x1ae185830103fe 0x1841e8829700f1 0x17fa035c06b0696) (w 0x194c20f876101f2 0x1b1c285844b06fe 0x1c617e8071043e 0xd14030850b06c5))) (q (q (w 0x8ac019806b00e2 0x824088807b0452 0x9c42c814101a2 0x4ba019c03f0006) (w 0x118c2618131091a 0x1b04409849b057e 0x1dc179826b038a 0x16b433885090cf6)) (q (w 0x34434b87e10c6a 0xd741ad83570282 0x1ec42878850807f 0xc9c3a9406b80ee) (w 0x112c226841b07de 0x1e614f863280e3 0x1c41bf8391103e 0x18dc33d82f300d6))))) (q (q (q (q (w 0x1f4c34b83530ce6 0x34401f82290456 0xcc1ae834d0282 0x106a013c0270006) (w 0x11ca019c50b0faa 0x3ac3f9844d06fe 0x1fa40f4824500a6 0x170c2a884c6807f)) (q (w 0xfc1a6835d06a6 0x914029814101a2 0x58201fc7e903d2 0x6e226826f0036) (w 0xfe001803f004d 0x1ef401987330895 0x90c123821309e6 0x106413583ef036e))) (q (q (w 0x55c37587ef0b9e 0xfc00180270067 0x9e21684428007 0x6a01fc13304d9) (w 0x9140d981b7014e 0x7a441587e90e9e 0x96403684a48037 0x19dc3d2857f0a86)) (q (w 0xe92038c6830bfa 0x1504076806d0ef2 0x14c203dc5fb0afa 0xfac2dd853707b2) (w 0x1b437d83a48103 0x2043018549033e 0x152a038c07100f6 0xcc41ec852f02a2)))) (q (q (q (w 0x15ac2b1826d0aca 0x1c203dc0030aaa 0x9b41358153038a 0x1c601f807b0332) (w 0x1b41d281d10df9 0x2ce0dd81da8103 0x160a05dc14f04d1 0x3be340867b07b2)) (q (w 0x44634080810a8d 0x107c0f380810a89 0x32415940818222 0xec10080e6830b) (w 0xca404e40e783e2 0x3243ec834501ca 0x192419885f2813b 0x158c198852e81cb))) (q (q (w 0x6e62aa856b0aca 0x190429d80e50c85 0x53c01d807c81cb 0xc0c0c08185053e) (w 0x15441a2821d0692 0xd3c0dc80e50192 0x180201dc34d0086 0x17ca03ec68901de)) (q (w 0x190c2bb864907b2 0x27403e834f0c82 0x1ec03ec1530332 0x1c41a680030076) (w 0xa7c05480e68077 0x1f642a88349068a 0x6e41a780e50192 0x10e3df834d0086))))))) (q (q (q (q (q (q (w 0xec021807d08f1 0xee0018071069a 0x8a42b088610371 0xc01d822d0456) (w 0x148c3a083ac8087 0x14b425484a30daa 0x3b42b18259071e 0x15a402188570a96)) (q (w 0xec11685550ad6 0x1274360403b8006 0x108403f85630866 0x71413681330aaa) (w 0x14bc17d806d04d6 0xc2b4856503aa 0x1cfc23c803b0e7e 0xe6435440438006))) (q (q (w 0x205c409855d057a 0x10842ad8563033e 0xbec20f856700da 0x2184297814503a2) (w 0x8a411585690ac2 0x1cfc2aa85650086 0x1a2a021c03b0006 0x4bc0358481099e)) (q (w 0x21741a6807705e6 0x215c210855b0ac6 0x1554021854b01da 0x201400185690aca) (w 0x66a035c0030ad2 0xbcc19b86470192 0x1a04116805f00ee 0x1ac02185830276)))) (q (q (q (w 0x1dc424812e80bf 0x125a038c64105ae 0x21f418187c30612 0x1ee11680c90fb2) (w 0x8b403d80710df1 0x108401d806b0086 0x1ac116803f00be 0x1f0c020826a807f)) (q (w 0x10e06487d910fa 0x1ac01f822d0f7a 0x8b4021403b8076 0x10e0018568807f) (w 0x55c43d800f0d79 0x7a410c8673091e 0x1b1a02fc4fb0302 0x5f40f08111069a))) (q (q (w 0x1ef406487d9043a 0x17c01d822d0ce6 0x10e01d8043045a 0x15a411681990b05) (w 0x10e00180430276 0x10842b387dd0251 0xc021803b083e 0x2014210812880bf)) (q (w 0xec02f822b0086 0xa4142405f8006 0x153c03281830de2 0x41408088550ac2) (w 0x7a412281570236 0x215c0a2852f0266 0xec001805f100a 0xf3428f405f8086))))) (q (q (q (q (w 0x1ae0f484fb02ae 0x1b1c0f0834d0101 0x211c3ec821d02fa 0x107c21087bd0cde) (w 0x17c116806b0332 0x1f7a038c03b0086 0x1c6c0af851f1056 0x7a427d88290236)) (q (w 0x1f636481be80f7 0x8b43f580c300f5 0x4ec39f881880f7 0x17c038804300f6) (w 0xdfc35040438076 0x1dc0d9844d048e 0x9ac0ed80b30672 0xec021826d0266))) (q (q (w 0x13ec0b887ee80bf 0xec02f826b0326 0x1dc03e405f8086 0x90c122819d01d6) (w 0x714099805f0fce 0xec375826b04da 0x74403e405f8086 0x9140ce856501d6)) (q (w 0x201403681e90fd2 0x8b401d8569028a 0x1bc2036c00300be 0x11341e6837f10de) (w 0x1fa400d81b70aca 0x218442b88050ab2 0x15842b4806d0a5e 0x17c114822d0456)))) (q (q (q (w 0xe01d80030086 0x1c8201dc72b0ca1 0x5ac03440438612 0x17e277822b1052) (w 0x1f5a034c3c30791 0xeec06f406d8142 0x1ee0ae838c80e3 0x1ea037c13700dd)) (q (w 0xb42e4407b877e 0x6cc0d2407f8e42 0x2760ec87c08103 0x1972054c22904d9) (w 0xc24140b38a7e 0x9bc0d9817a8187 0x18a06fc0a90fd2 0xa2c3c540e58186))) (q (q (w 0xa6c31940e784fa 0x446001881081df 0x20ac02f412980c6 0x334065851f0fbe) (w 0xae408d815700d6 0x2cc2fb405f83d2 0xe2415e86a880d7 0xfac25584a706fe)) (q (w 0x17dc32e825901da 0x17c03180030af6 0xc32f80e50252 0x18c001866500c6) (w 0x55e1e5834a8237 0x14cc1038213080e 0xc404415d8612 0x39402f812882bf)))))) (q (q (q (q (q (w 0x197c34680b280bf 0x46c0a885f70cca 0x2ce02f80630006 0x152432b813d101d) (w 0x16630180590ad6 0x1aa070c0e10531 0x1ae2d580630006 0x1ac2a481d100b1)) (q (w 0x9b40ae8077045a 0x205a02cc06301ca 0x194409e826f038a 0x17f433b85650a86) (w 0x9b4116815d00b2 0xf9202cc0e500c6 0xfac03b82c10b56 0x20dc2d880170b36))) (q (q (w 0x9b4114815d0b1e 0x4a402c809d10c2 0x39402f80630166 0xc33140178236) (w 0x1dea00bc0170b9a 0x40bf40598a3a 0x56c22c81df0922 0xee41de83e28003)) (q (w 0x6b40f981870002 0x1b043c2823f0386 0x1b943938499033e 0x17e07c847d0902) (w 0x7da035c1dd0f09 0x3c41c387630dc2 0x151c03786548167 0x5a08dc67b0b06)))) (q (q (q (w 0xffc1a540338066 0x189400d83cb05a6 0x1b3407280630006 0x1fa41228053034a) (w 0x6e00b803303d2 0x18f2019c15f00c5 0x202fc07700be 0x3b411f824104a6)) (q (w 0x1a340e481510af6 0x1b9424c81bf039a 0x4c407f847d0902 0x192c184811d016e) (w 0xff401f807700be 0x17dc32c819f0066 0xc061865f0cba 0x824099801b00c6))) (q (q (w 0x8ac06f4001802e 0x2a4137826d0fde 0x2dc184811c8037 0xff402f81310c96) (w 0x2184400403380ee 0x203409a809d0af6 0x1b0424d84630066 0xfc2af80770b56)) (q (w 0x19742fb86630222 0x6c03180030186 0x5c10480010152 0xa2414080e68003) (w 0x17b40a58554802f 0xce06486fe8037 0x13c421a84b70d61 0xfe0e783b109da))))) (q (q (q (q (w 0x118435840c385e6 0x73c219843707f6 0x99421a83fa81bf 0xce019854e81cb) (w 0x5a40b680d1046d 0xccc00b80330342 0xce0a38838802f 0x182a068c39906f1)) (q (w 0x1642073c6110a26 0x93c18e40ed828e 0x5e00b86d281ff 0x29605280a70819) (w 0x8f2088c1470c1d 0x12d425482610b2a 0x1fe003807e8253 0x52e0f5830d0819))) (q (q (w 0x38a0a8c2c506e9 0x9f41a1415b8652 0xb4c2d1415d8502 0x1d4a0afc3b702ca) (w 0x2dc2d3415182a2 0xa4c183875282d3 0x19ac317829882d7 0xa0400a878082e3)) (q (w 0x81405a417b8506 0x195a05ac0e301d2 0x193a0bfc67d03ee 0x67c409403b8076) (w 0x62c24441818582 0x3d40d483bf09ae 0x111418c82ff0b0e 0xa41a440f584c2)))) (q (q (q (w 0x1dc031402d805a 0x50c09c8530830b 0x62e2118672830f 0xdaa0c9c4230cf5) (w 0x64c2f1419b81f2 0x6860a387028327 0x6a632e81470c21 0x1caa0dbc1470c15)) (q (w 0x1ffc12887890dba 0x183432f864b0cba 0x2dc27081288373 0x148c3958852837b) (w 0x4d42ab41c38dbe 0x4fc2a541358ae6 0x746000882e8393 0xea0eac7990c15))) (q (q (w 0x149401dc60b04a2 0x1b7c29541d98ca2 0x3d20edc3ad09ce 0x66c128823f012e) (w 0x168430880f90d32 0x119436f86f703b6 0x139c27484b7090a 0x65207ac3ad09e2)) (q (w 0xb040a3861305e6 0x3d60ec80f50352 0x7da0cac0010325 0x13f436f82c10476) (w 0x786211858c83bf 0x79e41180bd0d29 0x7ae146828f073d 0x7da0f8c1b70c95)))))))) (q (q (q (q (q (q (q (w 0x19743838515037a 0xecc02c41bd81f2 0x38638b80e083e7 0xd0c384829b05c9) (w 0x119c39582fd0a46 0x1c1c429819305e6 0x64c0e1852a83ff 0x85427484468387)) (q (w 0x9440dc8477028e 0x115407a420186fe 0x185c30882f307d6 0xccc100860d0c26) (w 0x16d2100c3fd06fe 0x764294871d0866 0x194401d86550c9e 0xee1bf82010c96))) (q (q (w 0x63c21c85ad00e1 0xeac1fa872f0556 0x77c27385070a46 0x95412b82f307d6) (w 0x7fc38388530326 0x63e01d837f0002 0x18a0ecc0010fed 0x63c0ec41ff8006)) (q (w 0x1ac204403b8076 0x140427183b308ca 0x1ae07c82c103ee 0x63e0a080bd103d) (w 0x1e22100c02d0f0d 0xb9a103c1470efa 0xb0426f86d9030a 0xbcc32b867d02fe)))) (q (q (q (w 0x195c341866501f2 0x72201dc37f0076 0x3d40dc417f8272 0xd341fe837f0666) (w 0x438340f58076 0xbcc0ef87828373 0x214c0c981c307d6 0xd3407a81b90002)) (q (w 0x43fb837f0076 0xbcc32840f581ea 0x72616087568387 0xb040a3808d0f11) (w 0x186433286570cfa 0x3d401d834d06fe 0xec07a81d08077 0x23615086b88077))) (q (q (w 0x1c4c0c980b30e0d 0x93c1b640f590a6 0x15ec3ff819f01e2 0x37c01f40f18cba) (w 0x15cc0598612807f 0x16243b140b38c22 0x214c0c987070582 0x15ec12781bc83a3)) (q (w 0x3fc2b141bd8c1a 0x1b7c0fb857d0cf6 0x98207fc86b09ce 0x15fc340824f086e) (w 0x1b7c25b84e70ec6 0xbf41b5876109c6 0x2cc07f80c9068a 0x2ce07c80f5037a))))) (q (q (q (q (w 0xcc30681390af5 0x1fda059c0b30067 0x136436a80b70252 0x93c3fd82f30ec6) (w 0x182c2bc864b0ca2 0x2ce1bf80330166 0x19743b780790a29 0x5c203cc37f0cb6)) (q (w 0x21ac3b180c909ea 0x7440cd86df09ce 0xe6c07082fd00f2 0x1e61bf803b073a) (w 0x4fc14f85270abd 0x196c383860d0ede 0xd2406481a081eb 0x444427876f053e))) (q (q (w 0x2cc01d807901ea 0x2ce0e7806280f3 0x13ac25b871d01ca 0x6dc179876309e2) (w 0x1954305864b0ca2 0x38a03cc37f00f2 0x652072c0ad018a 0x902035c7f700d6)) (q (w 0xdfc03540f5833e 0x1ae03c80630002 0x1c1c0e8813b0e25 0x1e41bf80010fee) (w 0x6fc1f982e681ff 0x18c0cf86ef00ee 0x1ab40ca88530582 0x138c26f86f30db2)))) (q (q (q (w 0xbf43fb80f906d6 0x105403c837f01c2 0x1ac01d80ff073a 0x1c4a035c0790002) (w 0x1e638381930eb2 0x139a070c0630fee 0x3c430640ff8f66 0x7e2078c37f00c6)) (q (w 0x18442be8677039e 0x5c635b86128253 0x18c094803303b5 0x1ac1a6837f01e2) (w 0x194405983d681e3 0x3c4305864b0af2 0x2ce035834d06fe 0x108c031813f00bd))) (q (q (w 0x198c2af83fd0cba 0x1ac32d860d0d3e 0x3c601d80b3073a 0x115c1da815907cd) (w 0x131407e80fb0972 0xea40fb8275003a 0x1c2436f84fd0d1e 0xbcc26d83ab09ce)) (q (w 0x760c988530582 0x3ee1bf81470e8d 0x184c160807709b5 0xdfc03180fb0c22) (w 0x3c6078806b069a 0x3ee11386d700c5 0x194434f81d50aba 0x193432a860b0c96)))))) (q (q (q (q (q (w 0xdfc059839d01e2 0x18a059c06b0076 0x3f610480f180be 0x18a094c1b90165) (w 0x1e6059800100f2 0xa9400083fd0039 0xccc03c86eb0ede 0x2cc035834d06fe)) (q (w 0x2ca00ec1290076 0x5ea00ec01d03b2 0xa0413e828b0f16 0x7611c801d0512) (w 0x16201dc17f0269 0x1e4202cc3430796 0x20b43db406b85ea 0x2ce06383e080f3))) (q (q (w 0x1ac094c2c10325 0x692035c7070f96 0x1bc209ac05d00ca 0x5820acc183019a) (w 0x1fa439d80530202 0x1fdc0bfc15902f7 0x51c2fb419b8bea 0x68438341b78bda)) (q (w 0x11041fb807a8343 0x1c7435685230392 0xda412e84df0dbe 0x1ee1f582c108ce) (w 0x141c29184390b69 0xfac28184fd0daa 0x7cc0e441bd85e6 0x1ec17e85f7037a)))) (q (q (q (w 0x180c2f685fd0c02 0x1aa03dc37f0bf6 0x6cc011406b8d86 0x694412806b02de) (w 0x9141218105023e 0xe7c16c82e106fe 0xf2c19284050692 0xe8c03d81eb00b2)) (q (w 0xb043684023803a 0x51c03b819310a6 0x8c1a687070e06 0xe8c03d817f00c6) (w 0xbcc33b4023803a 0x1c0c0a381d080b3 0x4a4191406b8e0e 0xd343838703028e))) (q (q (w 0x1dec17e817f00d6 0xdfc03d80230a3a 0x90a011c3a3003a 0x1ae362810102c2) (w 0x90c12381050d89 0xba4160805880f7 0x13440df405985d6 0x1e4122405980b2)) (q (w 0x1ae082806a8253 0x8c0cd417f8c4e 0x65a011c3a3003a 0x91c39181a30462) (w 0x64e136806b0c4e 0x21320c5c18b0bc1 0x66e2fb80630006 0x2ec0e2807700b1))))) (q (q (q (q (w 0x4a41a182330536 0x4a60318247033a 0xd2c03b829b00b1 0x48405d80d9038a) (w 0xcac1b2814f0466 0x91420287070252 0x1660318247033a 0x64a05dc13303a1)) (q (w 0xd9405d40d982f6 0x16428e80d9029e 0x5fc123804d06fe 0x71a026c17b00d6) (w 0x5ec02687d30846 0x7940bf82470346 0x7ac0cd806b048a 0x1361d18023003a))) (q (q (w 0x940e8808710d9 0xf8401682d9018e 0xdfc38381eb0e6e 0xcac0638364804b) (w 0x8c2016c7730696 0x66413783ab10e2 0x1b7c1a6836509ce 0x3ac08f836b004a)) (q (w 0xbf41bf81590e0e 0xb4192839f05c2 0x8d2012c1eb0546 0x6cc13781b1029e) (w 0x9140d281e502de 0x5640028025048e 0xe7c14a801d0336 0xe8c0f5802d064a)))) (q (q (q (w 0x76402682a30046 0x7442640238046 0x73c10586d6804b 0xdfc38284230d02) (w 0x37c3a2402d80c6 0x178c16085e505e6 0xb42ed85e90bba 0x51c331402d80c6)) (q (w 0x1660a385dc809b 0x1c0c016804d0846 0x13fc0208504805b 0xadc39883d28083) (w 0x100c08e8079019e 0x47c38f82450802 0xa7c0208417032e 0x1b3c0d9807a80d7))) (q (q (w 0x53c0cc808d04de 0x1bac3b7839d00d6 0x94011802d01c2 0xb603b82e8804b) (w 0x15c42fd875900c5 0x1ae00e85f50bee 0xebc14f85270035 0x1e6179848b09ce)) (q (w 0xd842aa801b01f5 0x17b430085fd00f2 0x1dbc2fd82c10bee 0xdfc2fc85f500d6) (w 0x6e0128023003a 0x8e39d80530fd1 0x6c1998159002e 0xf2c0af4017804a))))))) (q (q (q (q (q (q (w 0x5c003800d0296 0x5e0128001004a 0x4400a874f03c1 0x18dc14182810016) (w 0x5e00e80170be2 0x6e21184270d09 0x1fa00ec1150e51 0x83435840258052)) (q (w 0x1dc0e7820b039e 0x4c407782e88053 0x1ae23d870900a7 0x179c00181cf0c29) (w 0x1352001c6610036 0x179a03cc317066a 0x1854330801b03fe 0x1fe38887a680f7))) (q (q (w 0x2dc064884f0d35 0x97c330801b0bce 0xc84098408d80f6 0x1ec0a386608177) (w 0x37e02d864481b3 0xa1a070c0770b95 0xd741ad80ef86ae 0xb9c1d883af0596)) (q (w 0x3be1ae80ee81f7 0x23406a81fb02cd 0x16a425082270132 0x11fc23785cb00f6) (w 0xbc417780ef095e 0x1b6423d84e701f6 0x38405b81310902 0x179c064856701b2)))) (q (q (q (w 0x6c33080df0666 0x1a12046c66d0c62 0x12fc18f80d5044e 0xbbc07783ad011a) (w 0x18c433680fb05e2 0x159c199807b0cc2 0x6c2f380df0192 0x120436c847f08de)) (q (w 0x384098847b09ce 0x6aa00dc0d9016e 0x24c023801f0312 0x4c409781c1037e) (w 0x7e0fa84850de6 0xb4132826309a6 0xd24035829b095e 0x1ec2d486310cda))) (q (q (w 0x16c322834d0036 0x1c200dc5cb00ee 0x30c34240478322 0x172c33f807b0cc2) (w 0x1984179801a80b7 0x16c2e5867f0006 0x99400f82628007 0x244096401b896e)) (q (w 0xa00fc0b901aa 0xe330807b028e 0x1eba02dc2f30f25 0x1872035c10b0146) (w 0x4fc0f3407182ba 0x2360e7873480f7 0x1c2c04e80a90b31 0x4aa048c5d90266))))) (q (q (q (q (w 0x10c4304409980ce 0x1cfc2ec40918122 0x24429d81430c12 0x27409b8576813b) (w 0x156a04ec0910a76 0x24429d809d027a 0x6b40fd84868123 0x7c06a818d0032)) (q (w 0x6609880d704ca 0x7e1ba810f06f1 0x27608081050981 0x130200cc01904c1) (w 0x1832051c0cb019a 0x92c0e940a9909e 0x30e16883148173 0x3408584e50f5d))) (q (q (w 0x35e0a687ba8197 0x213c2af813f0151 0x2240da81a48153 0x366088865a8113) (w 0x37e19c82f70cbd 0x21609980850d85 0x1d3a015c02b10ed 0x3860b081650502)) (q (w 0x14e2036c7e900da 0x3be0c38573026e 0x1aa036c02300d9 0x1fc098406b801a) (w 0x3ee123878080ff 0x45c089804b0255 0x43e21185528097 0x1032088c0f90a25)))) (q (q (q (w 0x45a089c30d03da 0x49c019404f809e 0x13430b41158266 0x47634f80e4809b) (w 0x492055c0c50155 0x42ec404b8096 0x6ba090c5bd023f 0x40cb41298552)) (q (w 0x14d403785e28263 0x38a037c5e50ade 0x15fa09bc0e9040a 0x73c1fc41398272) (w 0xebc09483ac827b 0x12bc273826304c2 0x93c23e847b08ea 0x4fe39680168253))) (q (q (w 0x50e181835f0689 0x49a0a5c41f0c2d 0x3e41b7414d80ba 0x206040808882bb) (w 0x3ea044c41f0005 0xe643f240fb8612 0xaf41bf878e82bf 0xdd20b3c37d06f2)) (q (w 0x11ec15e84e70ee2 0x59c075812f0a42 0x5be00085b682cf 0x222020c0010081) (w 0x4087417b802e 0x29c1a2410f8ad2 0x5fe0a3855e814f 0x155a0c3c7970005)))))) (q (q (q (q (q (w 0x198a087c17f021e 0x176a0bfc547028a 0xc24001406f80de 0x63620580028313) (w 0xa0c9c6c50005 0xff418941978802 0x67620a80028337 0xa0d1c30f0005)) (q (w 0x7a400141a5861a 0x6b60f680028357 0xa0d7c72d0005 0x1bc400141b18ef6) (w 0x6d628e80028367 0xa0dec68b0005 0x171400141c78b86 0x74612d80028393))) (q (q (w 0xa069c0d30005 0x12c400141d583de 0x76e28f800283b3 0xa0efc7e30005) (w 0x1ce400141e18fd6 0x79e27d800283cb 0xa0f4c8290005 0x1a400141eb8fea)) (q (w 0x7b615a800280d3 0xa0f7c81b0005 0xff401241f38562 0x2960528002804b) (w 0xa00bc0170005 0x5ac001415982b2 0x7de354800282d7 0xb32011c0230005)))) (q (q (q (w 0x1cec00141f987fa 0x386070800283f7 0xa036c06d0005 0x4fc001402b8056) (w 0x7fe3488002827f 0xa089c1130005 0x3ec00141438286 0xe021800281f7)) (q (w 0x17f2021c3fd0111 0x6243d7408982e2 0x81617e811082e3 0x26c08bc117024d) (w 0x82e17987648137 0x21a01ec28d0079 0xd44286420d81b6 0x5042ee40bf817e))) (q (q (w 0x4ec2ee42118aa6 0x5160a285dc8427 0x174c13688610e79 0x15bc0a2853500b2) (w 0x16609982110426 0x18920a2c1dd0319 0x636005801101da 0x24208ec0150239)) (q (w 0x10fc2e042118842 0x29405081ee8427 0xf4a050c1d5030e 0x6f40e8836503e6) (w 0x4340ec80c7005e 0xd2c2f080a106f2 0x6240d8402f8312 0xd9c39940a5836a))))) (q (q (q (w 0x2941d6839509e2 0x7640ef834d0bba 0x2840c48059021a 0xf4a052c37f0bc2) (w 0x7bc03487310062 0x3ea018c1890bc2 0x6b4018858d03d6 0xc62f080a1030e)) (q (w 0xc601880eb0149 0xd342ee87c70ec9 0x43414d81d903be 0x7dc1bc802f057a) (w 0x178402c80a10062 0x1d5c2f2402f8312 0xc422685ea8063 0x164096847d0e4e))) (w 0x178c151834b016e 0xaf401783b305aa 0x6241bc80eb03ee 0x63)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1581239),(1,986406525491798130),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,121510666362994),(12,29233222134314316329596799643072931738253458063370),(13,8782530966338704686193726175051790),(14,120409610993820),(15,8117553796211801292946),(17,102816619257970),(18,981902925864427635),(19,14020088512500382638140),(20,508942495712141344),(21,842273745229897842),(22,183623811121199),(23,8338914727844826202166),(24,544759813907214511586266726454),(25,12886179873),(29,105563586494497),(30,14564303000),(31,36574175444396339576037408),(32,139104597057688),(33,991347),(35,36271648728984866989113378),(37,66498963696978244131782802),(38,12885884961),(39,981886983751221391),(41,100955858448327420332474382),(43,15906463915),(44,12214255649),(45,4169401058205423108110),(47,34458333872108710631170080),(48,968390482211307670),(49,46),(53,120409073836179),(54,842273745766760562),(55,981884784795058230),(56,14497112150),(60,34458075608697675058839570),(61,292766964819116057),(62,1771099123350495248398),(63,4169401050506291494926),(64,7674615729923577430152),(66,7084342435913606955041),(68,864793393506418749),(70,34155991687204313848209440),(72,14362001441),(76,8117490718327281189009),(77,66498963696978244131717258),(78,842259452384034928),(81,968374535333167216),(83,972895727415115923),(84,12886147105),(85,64987511238522682488291475),(89,118761685459079),(90,534854175943384603354314457224),(92,1012669107979486760398422941730),(93,1771099123350495215630),(95,3579060207450853736473),(96,118477903405421912725274630),(97,7564079388915934544008),(101,14698373267),(104,1139531116342124698),(105,990912325082046578),(107,65289410557456870878118033),(108,15369502753),(111,1179729),(112,56524034345510701504708722),(114,65289927079803932852248712),(115,12766128789284396204058),(118,7084207325725359611937),(119,105563586428961),(120,4206339583997645340704),(121,4169401058203879604246),(122,11585037195888675905562),(126,6752021800165195604000),(127,1589829498441433102),(135,10200817688),(136,1558304301049856059),(137,1017931725836279922),(138,990897481473687585),(139,544759510605645775927430447242),(141,981870490338394225),(142,564565645203929936007949082760),(143,1753281),(144,14362820694),(148,390660774542806199975480254115423709274138),(152,106114952986776),(154,94018781454477),(155,7969808679346279465096),(156,85769423691809),(158,13577312604387119996975),(159,995413728706117746),(161,968391028141899890),(162,134154512384051),(165,12885844032),(166,8117288054694580723851),(168,120960977617035),(171,124808999878806),(172,968376736503881842),(173,65289853522512868277403784),(174,1558295504352788539),(175,1139531115805499549),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(179,8080619713538214330382),(180,118211593953303),(181,120960977641586),(182,873797843311214726),(183,12281446446),(184,986406526230020210),(189,121510666363001),(191,9664659489),(192,32342123342433154566053902),(194,15),(195,1017933926738837618),(196,120410953375858),(197,1876150),(198,107215269806113),(199,4169401060403439853593),(201,7158178972145177116786),(202,1581162),(203,134705409581170),(204,106115221397657),(205,981901281160478835),(206,139104664330354),(208,12886392865),(209,120410684416114),(210,118211661160562),(211,12483649674),(212,12885770273),(213,102816619585650),(215,986406529451376754),(216,1135031365140103282),(217,842273746773524594),(219,105565598990369),(220,1581152),(222,986407080079966322),(225,119853277724753),(227,972895729294139506),(228,986399381619105906),(229,120409073991837),(233,123616834470152191827386402),(237,1135031362992357490),(239,986407080079450226),(240,842274297670066290),(241,34156102444244245569462304),(242,1099002566443196530),(243,842274297670320242),(244,16913031282),(245,986406527370879090),(246,986406529921523826),(247,8412701704137785655410),(248,119859653066785),(251,990912328974811250),(252,127556637737075),(253,102816619380850),(254,128150416794022560659816468),(255,139102986346610),(256,534855084408654759800486330503),(258,1558361476728315963),(259,29319845736435871566536763),(261,4169401058205691854880),(262,537328847096122236276697055372),(263,166029410197518),(264,14362288161),(265,9334921798840191492241),(267,942192),(269,37783211944482009621430304),(274,83567246254135),(279,100616656593046),(280,106115288629401),(292,68916815340722098231640220),(313,80273610948675),(349,65289669010057027776749704),(355,986403780739416202),(359,12885614656),(369,4787193425973211725244649044156556),(370,1504261105521393734),(380,111234162421339913628229664),(386,118211795427475),(419,118211594346631),(453,122408351372412926619615298),(456,9335079443522806939842),(457,66196547657538609962229900),(487,120409074057373),(493,1621361843598065704),(504,1026940026280878283),(520,5608247098152247885846),(521,309519165923789298674753200160),(541,1020099166546597742856454406176),(551,1139540462862491827),(555,14499438098204019736582),(558,212947450041573385342862573574),(559,1585386372356243521),(561,3514655),(562,3547451),(566,62870046285209169762017416),(567,3449113),(568,3547417),(573,3383583),(577,1753184),(578,3547423),(586,3383599),(588,3481903),(591,8412710711340798976150),(595,32644945066126123295170586),(603,3547457),(607,14942313105852063088706),(608,80273610948720),(609,15052993570294320398402),(620,3579082725447983906838),(622,3948017612969488891918),(635,1504261105521393678),(644,12483231787),(651,12550815916),(652,8412710713539151020189),(656,360328654267564046),(659,972895730301067417),(670,1753200),(694,1026942225639678146),(706,1585329197751664672),(710,819735405792378934),(713,12987070839973862924320),(718,80273610948704),(719,972895729294188627),(723,118211594076295),(727,1288059731944095769),(728,1135006073687965820),(730,13577366650333239771233),(732,819738705199775883),(735,1026942225639629000),(739,4169450606599229603872),(748,1753270),(789,2398346976348357214230),(839,1504264404458881094),(844,1288079525166710806),(846,119311240405144),(847,8412692696941886718105),(853,1103501219409182857),(856,11806425149669892284448),(857,981870488190722141),(858,1876083),(861,1288079525166710798),(863,1491031),(865,12886081569),(869,1288082823433101326),(871,9334921798841869369497),(876,3481935),(879,3383643),(881,106114214731921),(883,1139531664957218976),(884,106115020095641),(885,2072805),(886,14765744323),(889,3547439),(890,8117346603139205333137),(891,3416445),(892,14362820666),(897,12886392896),(899,1491040),(900,3383631),(901,106114483224721),(903,3416411),(905,12215091228),(906,13577366650333239771216),(910,3481969),(912,118211594018951),(915,3416427),(920,118211594215559),(921,8412710711340798935190),(922,34155991687204313848217632),(929,118211594494102),(930,4169401058205691666464),(934,120410617782426),(937,120960977617100),(938,105559626489920),(939,13356005721448725102666),(941,3579064711049474424846),(947,3579064711049474424854),(948,1657386792527921249),(949,1585333595798052896),(954,8412701704141543784598),(966,1508759207657734176),(976,119859250659355),(978,102265051283483),(981,864790096045736000),(983,120410617364618),(987,7969961829223346929810),(988,990912328102027403),(995,100062068351030),(996,157233317150742),(1004,968375087236792473),(1010,990912328102273181),(1019,14631223386),(1025,1491059),(1027,942176),(1029,14630674522),(1034,12483190842),(1047,16912924796),(1049,16980541621),(1053,1288061931168702478),(1054,106114684493969),(1056,102262097961003),(1062,12483739706),(1065,1491056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574888,get4 s2574888 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574888 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xc601881890ea5 0xc42c6809f02ad 0x6240fb837900aa 0x103c0a24031805e) (w 0x174412c821b047a 0x136202ac5eb00b2 0x724086816502d2 0x15bc09f80eb00aa)) (q (w 0x62428c83910b7e 0x1194179837f005e 0xc42ee858509e2 0x1641a685d70bc2) (w 0x16407985b280ab 0x27e0f5824680d3 0x2dc1a680690bb9 0xc402a828d0e66))) (q (q (w 0xc62f285e10312 0xbc01883cb0379 0x18c06c8412805f 0x17e437585b10cce) (w 0x5dc0bc81730f56 0x792018c66b0cb6 0xc41e383c10d6a 0x40c540318316)) (q (w 0x3b42ce40318062 0x1a60cd801680ab 0x1a2050c0011005 0xa62034c293072e) (w 0xc41f840a58062 0x3b6018869e81b3 0x4a07dc031093d 0xc400740138062)))) (q (q (q (w 0x260188008801f 0x14620a2c0310ad9 0xc43ba41578062 0x5ce018873282d3) (w 0x9220bbc03103dd 0xc408e41798062 0x47620f86348063 0x57613c827702b9)) (q (w 0x1e320c5c4230c69 0x15d434782f30292 0x9d41bf83990c46 0x108431a414984ee) (w 0x117c0e341ad8c36 0x18e40a4815104e6 0x430286290eae 0x139c266872705e6))) (q (q (w 0x188c34783470e12 0x9ec316827504ee 0x6b40c4818b0baa 0x6b6210861a8293) (w 0x62c2ea80cd00d9 0x6ca0dac635035a 0x8c13941c7879a 0x6cc0c181c70226)) (q (w 0x6b40c585d5036a 0x1a3c31140238c6a 0x57426f86d90c5a 0x8c2f781490c3e) (w 0x8e08e827704ea 0x1ce03980f7025d 0x84153804908b9 0x3cc02d875b0126))))) (q (q (q (q (w 0x8c17980770e8a 0x12600a818c8043 0x214a02dc4210241 0x434260409382b2) (w 0x1dc41d40f38216 0x210411f84a908c6 0x2242bf85fd01d6 0x40c30981390216)) (q (w 0x4429408980c6 0x1eba044c08901ef 0x42e044800d0346 0x190c18580a302d1) (w 0x342f2810b084a 0xb1c0d740a38112 0x10a421386430346 0x36044800d0146))) (q (q (w 0x2aa044c0c502e5 0x8c25f40a3834a 0x42e01184c28157 0xe2a089c02308ad) (w 0x8c00d411d8046 0x6601180188037 0x4b2011c0230251 0x11c400c86cb008a)) (q (w 0x89427884b7090a 0xdfc2f28565075a 0xde405b80cd018e 0x6242d2866902ee) (w 0x660a381df069a 0x139c06a81190759 0x16bc23f847b08de 0x51c11180bd00f6)))) (q (q (q (w 0x6ac066821e808b 0x33606385a680f7 0x4242bf80450aca 0x3dc309801901d6) (w 0x17940ef834d0cbe 0x660c4873100f6 0x64079809f0981 0x51c3094019801a)) (q (w 0x1acc26e40458cbe 0x3ac04e867700ee 0x24c42981fb00c6 0x11432f80190ca2) (w 0x50405f401981ee 0x24e0c4837880f7 0x86204ec0350185 0x1b60d581e100da))) (q (q (w 0x27e1ed80ab09f1 0x132055c1470c31 0x10c31b40bf883e 0x10e0b081a701c2) (w 0x584061c4230c6d 0x59a021c0430b1a 0xe6400e40d585e6 0xaac023401d8dda)) (q (w 0x98c132858503ea 0x17b2023c4af09ce 0x302070c60b01f2 0x1aec34c80750226) (w 0xd409b407380e6 0x5040874075818e 0x3ce21180588183 0x4a060c0c10371)))))) (q (q (q (q (q (w 0x302009c0ad0dea 0x8c40cc40f7907a 0x30607b81d70182 0x2d605a815b0689) (w 0x6e409d80010e25 0x108c0bf40c18182 0x166060800100b2 0x3060b2816303b5)) (q (w 0x2a4361809d01d9 0x2c02c813303ee 0x2a204ec00303be 0x77c04e815706c2) (w 0x2fc00580590066 0xa8415d409d80b2 0x19c03280a50012 0x4cc10040098016))) (q (q (w 0x16405480590d86 0x3de02c80a880cb 0x3a407180b10011 0x31c361803500ea) (w 0x164099806501ee 0x31c01a80b48013 0x4cc004803b01de 0x45a004c00700b2)) (q (w 0x21c00380050056 0x1b0c01980670266 0x1c84012806901e6 0x21c026809d000e) (w 0x3b40338133006a 0x16436180330016 0x2602c80a90012 0x9602c80b30151)))) (q (q (q (w 0x3ca015c41f03ed 0xa8c1a5819b00da 0x13406380070fca 0x4ac06e835f01b2) (w 0x3b416e8133028a 0x9401980090016 0x26a003c0590152 0x36416e80070056)) (q (w 0x5141af80ed009a 0x240548033004a 0x16409980050016 0xc2c0818376800b) (w 0x1c3dc8054800f 0x1e02c8033000a 0x15408380bf027d 0x1c02c8033000a))) (q (q (w 0x55c07680d68013 0x2400a80c5015a 0xcc0548007072e 0x1992003c0590d86) (w 0xdc41a140098156 0xe404382ad029a 0xb141c980ed014a 0x2a4099805d00a2)) (q (w 0x9fc02c86c30066 0x55c01c8030804b 0x1540568125072e 0x2a40028133004a) (w 0x9fc02c86c30066 0x41c0818054804b 0x1640198007004a 0x1c3c0884007800a))))) (q (q (q (q (w 0xbb40d482e5099a 0xa6c00381f1036e 0x18a012c2fd00b2 0x3743ec81dd01ea) (w 0x4cc08a804b01d6 0xb740db8033000e 0xae02c80a901da 0x1141f580270e29)) (q (w 0x9e026800904a2 0x8bc01581ff0025 0x119437b8507004e 0x134c2668709083e) (w 0xcc176813305ca 0xa6c00381f1036e 0x13413e86c301f6 0x2a40648025068a))) (q (q (w 0x68402c81a900b2 0x129c031401380b2 0x6a416083eb01f2 0x11402c800903e2) (w 0x113402c800904a2 0x2a407682db028a 0x1640db800700b2 0x2a429381a08013)) (q (w 0x4c02c80490012 0xb6405381228013 0x39406b8083014a 0x4e05680c50266) (w 0x3b416e81450255 0x2a405681330092 0x2a400980590066 0x16402486c30066)))) (q (q (q (w 0x9602c814a8027 0x18c03b81810351 0x36c0278085038a 0x2a4099804b022a) (w 0xcc02e81f1036e 0x15400382ed0d86 0x1240a280050026 0x167c381401380b2)) (q (w 0xb94266870f01ce 0x2a4176829b0352 0x2400380e103e2 0x1c0a013c01300b2) (w 0x16405485270012 0x1c0a009c0270026 0x4c01281430192 0x2602c80a90012))) (q (q (w 0x1c02c80bf002d 0x961b080d68027 0x9405280130131 0xc1406280150266) (w 0xcc02c86c3015a 0x16405f402580b2 0x1c099804a804f 0x4c02c8033004a)) (q (w 0x2940dd82e28057 0x22c01b8039001e 0x2c408a804f010e 0x174009802b015e) (w 0x1c401986c300aa 0x1402c81330666 0x3e0128009000e 0x454095804f0419))))))) (q (q (q (q (q (q (w 0x5ec36180330266 0x17402680070012 0xcc002802500aa 0x2a402c800f0d86) (w 0x144236400780b2 0x55c02a803903da 0x24c0d7874d0112 0x1409981090312)) (q (w 0x12436180330152 0x49a004c00700b2 0x4cc082805d002e 0x2b4051400f800e) (w 0x1402a81930202 0x12401980a9000e 0x24007400580b2 0x16401980050d86))) (q (q (w 0x5b40604005804e 0x261268262800f 0x19ec17981cf0301 0x18c03b841f042e) (w 0x52c40a880b100e 0x3c0788676801f 0x1a0421186510bfa 0x9601f80628027)) (q (w 0x18042fb802b85e6 0xbcc02383fa8063 0xd607e867a8067 0xac031805f0cb9) (w 0xae01880350412 0xc62f4802900c5 0x10ec31580b90215 0xe041c1843706b2)))) (q (q (q (w 0x1a6426c876708f6 0x25c03c403581f2 0x139c08885850ed6 0xde23e847b0e1e) (w 0x1a3c12586d903f9 0xa6c04a808f03a6 0xd2439a80730216 0x10bc21b835d06b2)) (q (w 0x2dc211834d0866 0x81c1c18381006a 0x8141a5403985e6 0x82c273829b0dbe) (w 0xe0c01b80390b0a 0x2dc2f182c1040e 0x108c2ef858b006a 0x1afc42682f30062))) (q (q (w 0xae01587070bb2 0x195432581c30049 0x4e009800f0056 0x8240b7805f0c21) (w 0x3c38185ed0c16 0x14241400f8026 0xb3c0078013828e 0x3e00780050122)) (q (w 0x12bc00485070065 0x9600285d88013 0x6fa015c0050421 0x1dc0e78009092a) (w 0x180433186810a12 0x107c004c0630b5a 0xeec1de87688063 0x52c01380308067))))) (q (q (q (q (w 0x2602680088063 0x1be40c4818502cd 0xc42fb85fd05e6 0x5940d84035801e) (w 0xde0b580d302a2 0x7c41d837f0045 0x19a4006857f0f4a 0x1dc0b382f30b4a)) (q (w 0x58c0b28186801b 0x6241cc80d302a2 0x740c48347001a 0x76007806300b6) (w 0x1d0c05b80c90821 0x3401b837f02ae 0x10840908189068e 0x3c00e81e900c6))) (q (q (w 0x3601a80090062 0x120c05b80eb02ed 0x67c0e780bb00fa 0x197432f806300ee) (w 0xc40078035001a 0x108c017400d8026 0x4c00685d88027 0x340048031001e)) (q (w 0x3600985d88013 0x482009c02f0bb1 0x1d5416781670312 0x1dc306800f0062) (w 0x185c015800902de 0x2600487030012 0x3e34080d50cc5 0x6e379820f0035)))) (q (q (q (w 0x1c24278848500a5 0x3c42f1401d89ce 0xb040c28520803f 0x214c3d082f30cf6) (w 0x40dc84230fee 0x174400f85da8047 0x7e05080010046 0x342ec8189001d)) (q (w 0x109c000806300ee 0x284009400d803e 0x36000801f001a 0x32007c29b03f1) (w 0x242006c001004a 0x5f40074005800a 0x352007c1c105d2 0x842e340138312))) (q (q (w 0x1f1c01f85e8803f 0x2600680088043 0xe640688057089d 0x24084815f079e) (w 0x8e0c98008801b 0x22015c10d0011 0x4040044031820a 0xde1218008806b)) (q (w 0x2201cc2470011 0x72c004403b8d9e 0x11e0f38008808b 0x22024c1790011) (w 0x145c004404b80d6 0x1460fd8008809f 0x22029c0cb0011 0x6400440558426)))))) (q (q (q (q (q (w 0x13c10188328013 0x54c02a401982ea 0x1254384800e809f 0x1ac404684af07aa) (w 0x742c9400f839e 0x36006804480ab 0x27a022c0010295 0xc6c1f681910556)) (q (w 0xec41d7813d07f6 0xbcc2788511001e 0x19ec33886630036 0x1140e78077083e) (w 0x9c10b80631006 0x4bc0758050801f 0x6e0318077001e 0x18342ab875500f5))) (q (q (w 0xd340de860a804f 0xb41d884f70536 0xfa016c00f00c6 0x8438340458f8e) (w 0x3c00480630052 0x8638180a90bb2 0x5dc0b8804b0b71 0x1dc3aa802c8097)) (q (w 0x139c24086d900c6 0x1822016c01b08f6 0x1834308802d004e 0x9e054802100c6) (w 0x704110817d008d 0x3c03181cf0d62 0x14f40078008808f 0x12bc013804700a3)))) (q (q (q (w 0x1dc240847b0932 0x2a401080630036 0x126425780468043 0x6c03b848108f6) (w 0x65c01b401b80c6 0xc398808107a6 0xcfc35582b7019e 0x18401e83650d3a)) (q (w 0x62401587b702aa 0x40258053001a 0x1040ce80190262 0xe0078021023e) (w 0xb042b480bd00fd 0x6e421187f700ee 0x7a006c1950002 0x154c2f485dd06ba))) (q (q (w 0x11341f4800d0b16 0x18c0048003002e 0x47c199800f0002 0x108c03740038042) (w 0x7341ed400d8236 0xbe408e83f909f2 0x63c01982f30b6a 0x11ec27384810e3a)) (q (w 0x661f580bd0f92 0x742c980130ab9 0x3c199801f069a 0xbcc03180770a9a) (w 0xd3402a85da8027 0x1ec2ec801f005e 0x162c007806305e6 0x20bc2118018803b))))) (q (q (q (q (w 0x4a00cc0010372 0x642b5855f07d6 0x840ca800f0012 0xc00085d900c6) (w 0x742ee40138042 0x17ac2f185e507d6 0x400980770aa6 0x9401080630006)) (q (w 0x214a001c0210002 0x4e03187030052 0x17742f480450bc9 0x4e03180130ba6) (w 0x1844210802d0c11 0x14200cc60d0c2e 0x4e00980190036 0x4c00284210099))) (q (q (w 0x10c0118036800b 0x7ac01c4013801e 0x1408f800f0056 0x6406680128033) (w 0x3c00180530312 0xea009c005023e 0x14001826d0dce 0x640a7800c8033)) (q (w 0x40048013002e 0x47c0078003009e 0x47c002400d800a 0x1c2c37480488033) (w 0xc00281530dc6 0x4d4093401b8026 0x1400181530072 0xd340f187f6803b)))) (q (q (q (w 0xc401a80070166 0xc0048017003a 0x3c03180050002 0x3400981950bb2) (w 0x6e400d80050002 0x140008025000a 0x1fdc07f85928007 0x6400481b9105e)) (q (w 0x4c0068001001e 0x18c03b8005032a 0x1402c800301be 0xa002c00b0007) (w 0x5400140078022 0x2e06180028013 0x634303803f0c6d 0xbcc00585d70002))) (q (w 0x2400184c10c4a 0x318005000e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h39 h59 h79 h94 h95 h112 h115 h119 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u51 := (R u115 Z2594 115)
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have good : Claims4 f s2574888 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1322 82),Z2947,(R Z4063 u124 124)⟩,⟨Z378,(R u98 (R u65 Z1694 65) 98),Z3464,(R (R Z4163 u120 120) u124 124)⟩,⟨Z650,Z2091,Z3806,Z650⟩,⟨(R u115 Z952 115),Z2330,Z3958,(R u115 Z952 115)⟩⟩,⟨⟨(R u1 Z103 1),Z1394,(R u63 (R u59 Z3024 59) 63),Z4084⟩,⟨(R u65 Z446 65),Z1781,Z3568,(R u65 Z446 65)⟩,⟨(R Z718 u94 94),(R u34 Z2137 34),Z3868,(R Z718 u94 94)⟩,⟨Z1043,(R Z2377 u112 112),(R Z4007 u117 117),Z1043⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1473 u31 31) u61 61),(R (R Z3198 u61 61) u64 64),(R Z4119 u117 117)⟩,⟨Z536,(R u39 Z1866 39),Z3639,Z536⟩,⟨(R u15 Z784 15),Z2211,(R Z3913 u117 117),(R u15 Z784 15)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 (R u82 Z2577 82) 98),(R (R Z4025 u87 87) u112 112),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z281,(R (R Z1629 u31 31) u64 64),Z3335,(R Z4138 u112 112)⟩,⟨Z611,(R u98 Z1949 98),Z3739,Z611⟩,⟨(R u82 (R u65 Z862 65) 82),Z2258,Z3933,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1262,(R (R Z2721 u55 55) u61 61),Z4043,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1341,(R (R Z2960 u123 123) u125 125),Z4068⟩,⟨Z402,(R u98 Z1730 98),Z3489,(R Z4167 u124 124)⟩,⟨Z654,Z2102,Z3827,Z654⟩,⟨(R u18 Z972 18),Z2339,(R Z3982 u87 87),(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1421,(R u63 (R u59 Z3037 59) 63),(R Z4093 u117 117)⟩,⟨(R u65 Z452 65),(R u34 Z1810 34),Z3595,(R u65 Z452 65)⟩,⟨(R Z722 u94 94),(R u98 Z2152 98),Z3877,(R Z722 u94 94)⟩,⟨(R u18 Z1077 18),Z2446,Z4011,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1499 u95 95) u125 125),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4123⟩,⟨Z548,Z1905,Z3651,Z548⟩,⟨Z793,(R (R Z2221 u111 111) u123 123),Z3917,Z793⟩,⟨Z1186,(R u115 Z2623 115),(R (R Z4030 u87 87) u120 120),Z1186⟩⟩,⟨⟨Z293,(R (R Z1653 u94 94) u95 95),Z3375,(R Z4145 u120 120)⟩,⟨Z616,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3759,Z616⟩,⟨(R u82 Z901 82),(R (R Z2297 u47 47) u61 61),(R Z3938 u124 124),(R u82 Z901 82)⟩,⟨Z1274,Z2753,(R Z4048 u124 124),Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1369,Z2966,(R Z4074 u117 117)⟩,⟨(R u1 Z411 1),(R u98 Z1737 98),Z3500,(R u1 Z411 1)⟩,⟨(R Z666 u79 79),Z2112,Z3832,(R Z666 u79 79)⟩,⟨(R u18 Z985 18),Z2361,Z3988,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1432,(R u59 Z3075 59),Z4097⟩,⟨Z498,(R u98 Z1828 98),Z3615,Z498⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z2160 98),Z3896,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u18 Z1095 18),(R (R Z2460 u47 47) u64 64),Z4016,(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1504,(R (R Z3229 u94 94) u128 128),(R Z4129 u120 120)⟩,⟨Z565,(R u98 Z1932 98),Z3686,Z565⟩,⟨Z817,Z2230,(R Z3922 u87 87),Z817⟩,⟨Z1192,(R u119 (R u115 Z2639 115) 119),Z4034,Z1192⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1657 u95 95) u128 128),Z3439,(R Z4149 u124 124)⟩,⟨Z628,(R u39 Z2016 39),Z3764,Z628⟩,⟨(R u82 Z907 82),Z2307,Z3945,(R u82 Z907 82)⟩,⟨Z1286,(R (R Z2802 u117 117) u120 120),Z4052,Z1286⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1390 u95 95) u123 123),(R Z3013 u124 124),Z4078⟩,⟨(R u1 Z424 1),(R u98 (R Z1745 u66 66) 98),Z3540,(R u1 Z424 1)⟩,⟨Z690,(R u34 Z2125 34),Z3856,Z690⟩,⟨(R u82 Z1010 82),Z2365,Z3996,(R u82 Z1010 82)⟩⟩,⟨⟨Z185,Z1447,Z3085,Z4101⟩,⟨(R u15 Z513 15),(R u98 Z1840 98),Z3620,(R u15 Z513 15)⟩,⟨(R u15 Z780 15),(R u59 Z2180 59),Z3903,(R u15 Z780 15)⟩,⟨(R u82 Z1114 82),(R u34 (R u18 Z2551 18) 34),(R Z4020 u87 87),(R u82 Z1114 82)⟩⟩,⟨⟨Z244,Z1510,Z3321,(R Z4133 u112 112)⟩,⟨Z595,(R u98 Z1942 98),Z3706,Z595⟩,⟨(R u18 (R u1 Z836 1) 18),Z2240,Z3927,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1225,Z2665,Z4039,Z1225⟩⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),(R u34 (R u1 Z1668 1) 34),Z3458,(R Z4159 u117 117)⟩,⟨(R u15 Z634 15),Z2028,Z3799,(R u15 Z634 15)⟩,⟨(R u82 Z914 82),(R (R Z2325 u111 111) u125 125),Z3951,(R u82 Z914 82)⟩,⟨(R u18 Z1303 18),(R (R Z2883 u55 55) u64 64),Z4058,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1323 82),Z2948,Z4064⟩,⟨Z392,(R u98 (R u65 Z1695 65) 98),Z3465,(R Z4164 u120 120)⟩,⟨Z651,Z2093,Z3808,Z651⟩,⟨(R u115 Z963 115),Z2331,(R Z3959 u124 124),(R u115 Z963 115)⟩⟩,⟨⟨(R u65 Z115 65),Z1400,(R u63 (R u59 Z3025 59) 63),(R Z4085 u112 112)⟩,⟨(R u65 Z447 65),(R u115 Z1792 115),Z3589,(R u65 Z447 65)⟩,⟨Z719,(R u98 Z2145 98),Z3873,Z719⟩,⟨Z1057,(R Z2378 u112 112),(R Z4008 u117 117),Z1057⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z3199 u61 61) u64 64),(R Z4120 u120 120)⟩,⟨Z541,(R u39 Z1868 39),Z3641,Z541⟩,⟨(R u15 Z785 15),(R (R Z2217 u111 111) u123 123),(R Z3914 u120 120),(R u15 Z785 15)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 (R u82 Z2583 82) 98),(R Z4026 u87 87),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z282,(R (R Z1630 u31 31) u64 64),Z3337,(R (R Z4139 u112 112) u124 124)⟩,⟨Z613,Z1955,Z3741,Z613⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2270 u112 112) u124 124),(R Z3935 u117 117),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1265,(R (R Z2722 u55 55) u61 61),(R Z4045 u117 117),Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u59 Z1350 59),(R (R Z2961 u123 123) u125 125),Z4069⟩,⟨Z403,(R u98 Z1732 98),Z3493,Z403⟩,⟨Z663,Z2103,Z3829,Z663⟩,⟨(R u18 Z981 18),Z2341,Z3983,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1425,(R u59 (R Z3042 u51 51) 59),(R Z4094 u117 117)⟩,⟨Z455,(R u34 Z1813 34),Z3596,Z455⟩,⟨(R Z723 u94 94),(R u98 Z2154 98),Z3878,(R Z723 u94 94)⟩,⟨(R u18 Z1081 18),(R (R Z2456 u47 47) u64 64),Z4012,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1501,(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z4124 u112 112)⟩,⟨Z554,(R u34 Z1910 34),Z3680,Z554⟩,⟨Z796,(R (R Z2222 u111 111) u123 123),Z3918,Z796⟩,⟨Z1187,(R u119 (R u115 Z2632 115) 119),(R Z4031 u87 87),Z1187⟩⟩,⟨⟨Z300,(R (R (R Z1654 u94 94) u95 95) u128 128),Z3399,(R Z4146 u120 120)⟩,⟨Z618,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3761,Z618⟩,⟨(R u82 Z902 82),(R (R Z2299 u47 47) u61 61),Z3939,(R u82 Z902 82)⟩,⟨Z1277,Z2755,Z4049,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1370,Z2978,(R Z4075 u120 120)⟩,⟨(R u1 Z417 1),(R u98 Z1739 98),Z3505,(R u1 Z417 1)⟩,⟨(R Z667 u79 79),Z2115,Z3850,(R Z667 u79 79)⟩,⟨(R u82 Z997 82),Z2362,Z3991,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1437,(R u59 Z3079 59),Z4098⟩,⟨(R Z509 u66 66),(R u98 Z1829 98),Z3617,(R Z509 u66 66)⟩,⟨Z777,Z2170,(R Z3900 u87 87),Z777⟩,⟨(R u82 Z1103 82),Z2488,(R Z4017 u87 87),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1506,Z3317,Z4130⟩,⟨Z574,(R u98 Z1936 98),Z3688,Z574⟩,⟨Z820,Z2233,Z3923,Z820⟩,⟨Z1197,(R (R u115 Z2644 115) u123 123),Z4035,Z1197⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1659,Z3445,(R Z4150 u124 124)⟩,⟨(R u15 Z630 15),(R u39 Z2019 39),Z3767,(R u15 Z630 15)⟩,⟨(R u82 Z909 82),Z2309,Z3946,(R u82 Z909 82)⟩,⟨(R u18 Z1293 18),Z2875,Z4054,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1391 u123 123),(R Z3015 u124 124),Z4081⟩,⟨(R u65 Z437 65),Z1746,Z3542,(R u65 Z437 65)⟩,⟨Z694,(R u34 Z2128 34),Z3860,Z694⟩,⟨(R u82 Z1011 82),Z2374,Z3998,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1455,Z3091,Z4114⟩,⟨(R u15 Z517 15),Z1850,Z3632,(R u15 Z517 15)⟩,⟨(R u15 Z781 15),(R u59 Z2190 59),Z3907,(R u15 Z781 15)⟩,⟨(R u82 Z1115 82),(R u34 (R u18 Z2557 18) 34),(R Z4021 u87 87),(R u82 Z1115 82)⟩⟩,⟨⟨(R Z270 u2 2),Z1513,Z3325,(R Z4134 u112 112)⟩,⟨Z606,(R u98 Z1943 98),Z3733,Z606⟩,⟨(R u18 (R u1 Z838 1) 18),Z2241,Z3929,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1231 u87 87) u120 120),(R Z2671 u51 51),Z4040,(R (R Z1231 u87 87) u120 120)⟩⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),(R u34 (R u1 Z1669 1) 34),Z3460,(R (R Z4160 u117 117) u124 124)⟩,⟨Z637,Z2031,Z3800,Z637⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2326 u111 111) u125 125),(R Z3952 u112 112),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1305 18),(R (R Z2884 u55 55) u64 64),(R Z4060 u117 117),(R u18 Z1305 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1328 82),Z2958,Z4065⟩,⟨Z400,(R u34 Z1720 34),Z3467,(R Z4165 u124 124)⟩,⟨Z652,Z2094,Z3823,Z652⟩,⟨(R Z964 u87 87),Z2332,Z3960,(R Z964 u87 87)⟩⟩,⟨⟨(R u65 Z116 65),Z1401,(R u63 (R u59 Z3030 59) 63),(R Z4086 u112 112)⟩,⟨(R u65 Z449 65),Z1799,Z3591,(R u65 Z449 65)⟩,⟨(R Z720 u94 94),(R u98 Z2148 98),Z3874,(R Z720 u94 94)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z2379 u112 112),(R Z4009 u120 120),(R (R Z1072 u87 87) u117 117)⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z3200 u61 61) u64 64),Z4121⟩,⟨Z542,Z1887,Z3644,Z542⟩,⟨(R u15 Z786 15),(R (R Z2219 u111 111) u123 123),Z3915,(R u15 Z786 15)⟩,⟨Z1182,(R u98 (R u82 Z2586 82) 98),(R Z4027 u87 87),Z1182⟩⟩,⟨⟨Z287,(R (R Z1631 u31 31) u64 64),Z3339,(R Z4140 u112 112)⟩,⟨Z614,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3756,Z614⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2275 u112 112) u124 124),(R Z3936 u120 120),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1268,(R (R Z2724 u55 55) u61 61),(R Z4046 u120 120),Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u59 Z1351 59),(R (R Z2964 u123 123) u125 125),(R Z4070 u112 112)⟩,⟨Z405,(R u98 Z1735 98),Z3495,Z405⟩,⟨Z664,Z2106,Z3830,Z664⟩,⟨(R u18 Z982 18),Z2343,Z3984,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1426,(R u59 Z3073 59),(R Z4095 u120 120)⟩,⟨Z486,(R u98 Z1826 98),Z3613,Z486⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z2157 98),Z3881,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u18 Z1087 18),(R (R Z2458 u47 47) u64 64),(R Z4013 u124 124),(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1502,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4126⟩,⟨Z558,(R u34 Z1918 34),Z3682,Z558⟩,⟨Z814,Z2223,Z3920,Z814⟩,⟨Z1189,(R u119 (R u115 Z2633 115) 119),(R (R Z4032 u87 87) u124 124),Z1189⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z1655 u94 94) u95 95) u128 128),Z3424,Z4147⟩,⟨(R u15 Z621 15),Z2011,Z3762,(R u15 Z621 15)⟩,⟨(R u82 Z903 82),(R (R Z2300 u47 47) u61 61),(R Z3943 u87 87),(R u82 Z903 82)⟩,⟨Z1280,Z2756,Z4050,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1375,Z2997,Z4076⟩,⟨(R u1 Z420 1),(R u98 Z1740 98),Z3536,(R u1 Z420 1)⟩,⟨(R Z668 u79 79),Z2117,Z3854,(R Z668 u79 79)⟩,⟨(R u82 Z998 82),Z2363,Z3992,(R u82 Z998 82)⟩⟩,⟨⟨Z172,(R Z1444 u124 124),(R u59 Z3080 59),(R Z4099 u124 124)⟩,⟨(R Z510 u66 66),(R u98 Z1836 98),Z3618,(R Z510 u66 66)⟩,⟨(R u15 Z778 15),(R u59 Z2173 59),Z3901,(R u15 Z778 15)⟩,⟨(R u82 Z1108 82),(R Z2512 u51 51),(R Z4018 u87 87),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1507,Z3318,(R Z4131 u124 124)⟩,⟨Z588,(R u98 Z1937 98),Z3697,Z588⟩,⟨(R (R Z825 u79 79) u112 112),Z2235,Z3924,(R (R Z825 u79 79) u112 112)⟩,⟨Z1200,Z2647,Z4036,Z1200⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u34 (R u1 Z1663 1) 34),Z3452,Z4152⟩,⟨(R u15 Z632 15),(R u39 Z2020 39),Z3773,(R u15 Z632 15)⟩,⟨(R u82 Z910 82),(R (R Z2323 u111 111) u125 125),Z3947,(R u82 Z910 82)⟩,⟨(R u18 Z1299 18),(R (R Z2880 u55 55) u64 64),Z4055,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1392 u95 95) u123 123),(R Z3017 u124 124),Z4082⟩,⟨(R u65 Z440 65),(R Z1770 u51 51),Z3543,(R u65 Z440 65)⟩,⟨Z695,(R u34 Z2132 34),Z3861,Z695⟩,⟨Z1023,Z2375,(R Z4000 u112 112),Z1023⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1470 u31 31) u61 61),(R Z3097 u64 64),(R Z4115 u112 112)⟩,⟨(R u15 Z518 15),Z1852,Z3633,(R u15 Z518 15)⟩,⟨(R u15 Z782 15),Z2200,Z3908,(R u15 Z782 15)⟩,⟨(R u82 Z1121 82),(R u34 (R u18 Z2560 18) 34),(R Z4023 u87 87),(R u82 Z1121 82)⟩⟩,⟨⟨Z275,Z1515,Z3327,(R (R Z4136 u112 112) u117 117)⟩,⟨Z607,(R u98 Z1944 98),Z3735,Z607⟩,⟨(R u18 (R u1 Z840 1) 18),Z2242,Z3930,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1235,(R (R Z2699 u120 120) u124 124),(R Z4041 u112 112),Z1235⟩⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R u98 (R u65 Z1689 65) 98),Z3462,(R Z4161 u117 117)⟩,⟨Z638,Z2064,Z3801,Z638⟩,⟨Z917,(R (R Z2328 u111 111) u125 125),(R Z3956 u117 117),Z917⟩,⟨Z1311,Z2912,(R Z4061 u120 120),Z1311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1329 82),(R (R Z2959 u123 123) u125 125),Z4066⟩,⟨Z401,(R u34 (R Z1729 u2 2) 34),Z3488,Z4166⟩,⟨Z653,Z2096,Z3826,Z653⟩,⟨(R u18 Z971 18),Z2333,(R Z3981 u87 87),(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z118 65),Z1413,(R u63 (R u59 Z3031 59) 63),Z4090⟩,⟨(R u65 Z450 65),(R u34 Z1802 34),Z3594,(R u65 Z450 65)⟩,⟨(R Z721 u94 94),(R u98 Z2151 98),Z3875,(R Z721 u94 94)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z2381 u112 112),(R Z4010 u120 120),(R (R Z1075 u87 87) u117 117)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z3201 u61 61) u64 64),(R Z4122 u124 124)⟩,⟨Z547,(R (R Z1901 u103 103) u117 117),Z3649,Z547⟩,⟨(R u15 Z787 15),(R Z2220 u123 123),(R Z3916 u124 124),(R u15 Z787 15)⟩,⟨Z1184,(R u98 (R u82 Z2587 82) 98),(R (R Z4029 u87 87) u117 117),Z1184⟩⟩,⟨⟨Z288,Z1649,Z3341,(R Z4144 u117 117)⟩,⟨Z615,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3758,Z615⟩,⟨(R u18 (R Z900 u2 2) 18),Z2276,Z3937,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1273,(R (R Z2726 u55 55) u61 61),Z4047,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u59 Z1361 59),Z2965,Z4072⟩,⟨(R u1 Z408 1),(R u98 Z1736 98),Z3496,(R u1 Z408 1)⟩,⟨(R Z665 u79 79),Z2109,Z3831,(R Z665 u79 79)⟩,⟨(R u18 Z983 18),Z2345,Z3986,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1428,(R u59 Z3074 59),(R Z4096 u120 120)⟩,⟨Z497,(R u98 Z1827 98),Z3614,Z497⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z2158 98),Z3895,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u18 Z1088 18),(R (R Z2459 u47 47) u64 64),(R Z4014 u124 124),(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1503,(R (R Z3228 u94 94) u125 125),(R Z4128 u117 117)⟩,⟨(R Z559 u79 79),(R u34 Z1924 34),Z3684,(R Z559 u79 79)⟩,⟨Z815,Z2229,Z3921,Z815⟩,⟨Z1191,(R u115 Z2636 115),(R Z4033 u87 87),Z1191⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R (R Z1656 u94 94) u95 95) u128 128),Z3434,Z4148⟩,⟨(R u15 Z622 15),(R u39 Z2013 39),Z3763,(R u15 Z622 15)⟩,⟨(R u82 Z906 82),(R (R Z2302 u47 47) u61 61),Z3944,(R u82 Z906 82)⟩,⟨Z1282,Z2799,Z4051,Z1282⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1389 u95 95) u123 123),Z2998,(R Z4077 u124 124)⟩,⟨(R u1 Z421 1),(R u98 Z1742 98),Z3538,(R u1 Z421 1)⟩,⟨(R Z670 u79 79),(R u34 Z2119 34),Z3855,(R Z670 u79 79)⟩,⟨(R u82 Z1007 82),Z2364,Z3995,(R u82 Z1007 82)⟩⟩,⟨⟨Z184,(R Z1446 u124 124),(R u59 Z3081 59),(R Z4100 u124 124)⟩,⟨Z512,(R u98 Z1839 98),Z3619,Z512⟩,⟨(R u15 Z779 15),(R u59 Z2178 59),Z3902,(R u15 Z779 15)⟩,⟨(R u82 Z1109 82),(R Z2539 u117 117),(R Z4019 u87 87),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1509,Z3319,Z4132⟩,⟨Z590,(R u98 Z1938 98),Z3703,Z590⟩,⟨(R u18 (R u1 Z833 1) 18),Z2236,Z3925,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1222,Z2664,Z4037,Z1222⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u34 (R u1 Z1666 1) 34),Z3456,(R (R Z4158 u117 117) u120 120)⟩,⟨(R u15 Z633 15),(R u39 Z2021 39),Z3774,(R u15 Z633 15)⟩,⟨(R u82 Z912 82),(R Z2324 u111 111),Z3950,(R u82 Z912 82)⟩,⟨(R u18 Z1302 18),(R (R Z2881 u55 55) u64 64),(R Z4056 u112 112),(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1393 u95 95) u123 123),(R u63 (R u59 Z3019 59) 63),Z4083⟩,⟨(R u65 Z443 65),(R u115 Z1780 115),Z3553,(R u65 Z443 65)⟩,⟨Z701,(R u34 Z2135 34),Z3866,Z701⟩,⟨Z1038,(R Z2376 u112 112),Z4004,Z1038⟩⟩,⟨⟨Z194,(R (R Z1471 u31 31) u61 61),Z3177,Z4117⟩,⟨(R u15 Z519 15),(R u39 Z1855 39),Z3637,(R u15 Z519 15)⟩,⟨(R u15 Z783 15),Z2205,(R Z3909 u112 112),(R u15 Z783 15)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 (R u18 Z2561 18) 34),(R Z4024 u87 87),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z276,Z1606,Z3328,(R (R Z4137 u112 112) u120 120)⟩,⟨Z610,(R u98 Z1948 98),Z3738,Z610⟩,⟨(R u82 (R u65 Z859 65) 82),Z2253,(R Z3931 u112 112),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1259,Z2719,Z4042,Z1259⟩⟩,⟨⟨Z353,(R u98 (R u65 Z1692 65) 98),Z3463,(R Z4162 u120 120)⟩,⟨Z643,Z2088,Z3803,Z643⟩,⟨(R Z941 u51 51),Z2329,(R Z3957 u120 120),(R Z941 u51 51)⟩,⟨(R u82 Z1316 82),Z2946,Z4062,(R u82 Z1316 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
