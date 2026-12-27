import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2575931 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1597564) (lf 155659) (lf 155659)) (lf 6715398561535624495238) (lf 6510206993) (lf 3514795)) (node (lf 25840603766799) (lf 62126769446929) (lf 123709622509769) (lf 3457359)) (node (lf 100615582834835) (lf 31339772813337) (lf 57731273252903) (lf 133050571571216)) (node (lf 1318945) (lf 1646787) (lf 132507124990184) (lf 16107044899))) (node (node (node (lf 4764803079) (lf 136353804124246) (lf 4764803079) (lf 4764803079)) (lf 15637881001) (lf 1744981) (lf 3473695)) (node (lf 927820697673220230) (lf 132504104607889) (lf 51133398278171) (lf 3473761)) (node (lf 119307280507029) (lf 136902151184567) (lf 108807751488355205353373736) (lf 10201563160)) (node (lf 53330676293661) (lf 113812943986823) (lf 2007157) (lf 105565330604086))) (node (node (node (lf 110512261111943) (lf 16643981413) (lf 110512261111943) (lf 110512261111943)) (lf 4094009387) (lf 1540279456911474710) (lf 3506479)) (node (lf 5570224147) (lf 6863008549520194945170) (lf 68725987057693) (lf 3457393)) (node (lf 1269787) (lf 102816351084699) (lf 15906463915) (lf 136349911810076)) (node (lf 1008911880453062800) (lf 15638143177) (lf 136905641238713) (lf 12482986042))) (node (node (lf 13624254603) (lf 1360113478899384334) (lf 999917328870719638) (lf 3408193)) (node (lf 99516339626131) (lf 31339772698647) (lf 123710025179297) (lf 9663922192)) (node (lf 85837127663781805736280076) (lf 1441187618644951072) (lf 131957301805228) (lf 11678277678)) (node (lf 1482921) (lf 14832738445) (lf 8389369917) (lf 13825065027)))) (node (node (node (node (lf 1138823) (lf 13825253454) (lf 1138823) (lf 1138823)) (lf 3825541159) (lf 6510157841) (lf 3490065)) (node (lf 43432789794827) (lf 106114751783081) (lf 119311441666201) (lf 3342675)) (node (lf 118209782161559) (lf 31339772715033) (lf 1612345298024710182) (lf 10200793112)) (node (lf 53328528793629) (lf 1745097) (lf 132506990739632) (lf 16643981347))) (node (node (node (lf 11208302727) (lf 15435874394) (lf 11208302727) (lf 11208302727)) (lf 10994520700901422022666) (lf 7852433429) (lf 3195173)) (node (lf 82208726765350394861289480) (lf 1466419) (lf 6107521051) (lf 3162467)) (node (lf 119307280507017) (lf 106115288703129) (lf 136904835915977) (lf 100066027552796)) (node (lf 53330676293649) (lf 127007486173319) (lf 136905641320661) (lf 117659958689846))) (node (node (node (lf 756688309946753158) (lf 15436054630) (lf 756688309946753158) (lf 756688309946753158)) (lf 11879686315) (lf 119311441748167) (lf 3326259)) (node (lf 10134659219) (lf 4094074931) (lf 123160135106764) (lf 3252619)) (node (lf 50029859676187) (lf 12550750362) (lf 130857723248810) (lf 12482723870)) (node (lf 417827) (lf 1663051) (lf 136905573990584) (lf 12483264570))) (node (node (lf 11476885643) (lf 1071953480082866342) (lf 66526963769431) (lf 3522881)) (node (lf 954862087519248530) (lf 1396146674501730326) (lf 123709958095008) (lf 100065222246416)) (node (lf 121506572181645) (lf 12953518240) (lf 16175194287) (lf 12885426211)) (node (lf 30239724216359) (lf 1504245711217672206) (lf 1949918) (lf 737347)))) (node (node (node (node (lf 1204363) (lf 136353267253326) (lf 1204363) (lf 1204363)) (lf 7046897705) (lf 63228026216531) (lf 3522841)) (node (lf 96216999387275) (lf 132504104607919) (lf 136903762026649) (lf 3490135)) (node (lf 963853893275631750) (lf 66524816023593) (lf 1071984270166999238) (lf 13087473688)) (node (lf 35736342749201) (lf 56630151028807) (lf 134706483716307) (lf 100067235512366))) (node (node (node (lf 13355835527) (lf 1015898) (lf 13355835527) (lf 13355835527)) (lf 12550774955) (lf 14295916693) (lf 3326245)) (node (lf 792713258540826760) (lf 133602945179827) (lf 53332555817037) (lf 3457383)) (node (lf 119307817394313) (lf 136902151184553) (lf 132506789159081) (lf 113260167282716)) (node (lf 106113677893777) (lf 8486466154191170060422) (lf 136355885252788) (lf 126456051843126))) (node (node (node (lf 1138699) (lf 136355683172466) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 122609976631495) (lf 3506487)) (node (lf 10403111059) (lf 4094074901) (lf 15101321431) (lf 3539321)) (node (lf 85232590957988797898440714) (lf 35738221912093) (lf 1941613) (lf 14362001438)) (node (lf 1466531) (lf 1679437) (lf 1024059) (lf 12885639232))) (node (node (lf 95118293049483) (lf 1450033) (lf 53332287332377) (lf 3227973)) (node (lf 47830836387863) (lf 101717107859607) (lf 13060808269526108487714) (lf 13087408144)) (node (lf 990879889489084556) (lf 680003) (lf 16040911055) (lf 13825761358)) (node (lf 96218610196615) (lf 1071978770998051014) (lf 3227907) (lf 15436636262)))) (node (node (node (node (lf 1597587) (lf 14362124374) (lf 1597587) (lf 1597587)) (lf 15637749927) (lf 133604958691475) (lf 3522845)) (node (lf 113811198713999) (lf 132503030833297) (lf 136903761928345) (lf 3244381)) (node (lf 1253401) (lf 101717107974297) (lf 1071983720075411622) (lf 123155503644696)) (node (lf 35736342732825) (lf 98531217785703672605851654) (lf 134156727894226) (lf 123156980039726))) (node (node (node (lf 7305658333200028598407) (lf 136354475212896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12550758539) (lf 14832803989) (lf 3359023)) (node (lf 1204243) (lf 102816619585683) (lf 68725987057749) (lf 3342697)) (node (lf 7969822190145161576596) (lf 9150449853405433594024) (lf 1117020816129196200) (lf 10469810204)) (node (lf 123705863905425) (lf 729161) (lf 1693419988130267192) (lf 12214829110))) (node (node (lf 2885902347) (lf 26941189316623) (lf 999917878962176198) (lf 3277117)) (node (lf 14161240211) (lf 16443154611) (lf 1843297) (lf 3416479)) (node (lf 102264984453258) (lf 1581121) (lf 16175177933) (lf 16107044894)) (node (lf 1384611) (lf 14832738507) (lf 8389566573) (lf 131954281152576))) (node (node (lf 112711552966797) (lf 62126769446959) (lf 103972048137830297449857048) (lf 3227975)) (node (lf 30238650327047) (lf 101167352037526) (lf 860261) (lf 123154966773776)) (node (lf 1288047087694594070) (lf 1728707) (lf 7584194609) (lf 1335386)) (node (lf 100617059360903) (lf 1071978770998018190) (lf 3326211) (lf 16241942642))))) (node (node (node (node (node (lf 286731) (lf 117661569302606) (lf 286731) (lf 286731)) (lf 8486322024707362447522) (lf 7583948817) (lf 3547567)) (node (lf 43432789811215) (lf 106114751783085) (lf 136904298930391) (lf 3490127)) (node (lf 118207768879251) (lf 35737953558569) (lf 1612345848116297798) (lf 136349106503696)) (node (lf 18144022470681) (lf 1679555) (lf 1085498367919587504) (lf 16107462768))) (node (node (node (lf 2617368583) (lf 14362312790) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 5973385299) (lf 3490079)) (node (lf 927837190414786698) (lf 7084346957107568115856) (lf 6241869851) (lf 3490145)) (node (lf 101715631349911) (lf 101717107875993) (lf 136905372803303) (lf 10469228572)) (node (lf 35736342700049) (lf 127008023060679) (lf 68727597867123) (lf 12214362166))) (node (node (node (lf 92919001391241) (lf 1015909) (lf 92919001391241) (lf 92919001391241)) (lf 4094042157) (lf 1540279456911376406) (lf 3522863)) (node (lf 3422773267) (lf 8929043885775664726162) (lf 105181121517887267174711324) (lf 3482023)) (node (lf 17044376608787) (lf 102816283967642) (lf 16040878251) (lf 10469998620)) (node (lf 1008911880453030032) (lf 14564270217) (lf 136905641107641) (lf 123157785346106))) (node (node (lf 10403045515) (lf 1360112928808026126) (lf 1777753) (lf 3440961)) (node (lf 99516339658901) (lf 11437233557518980268054) (lf 123709890961569) (lf 9663963152)) (node (lf 88521223397525) (lf 106115288670369) (lf 1974511) (lf 12214255651)) (node (lf 1482925) (lf 15906480269) (lf 68727329235005) (lf 13826023502)))) (node (node (node (node (lf 1204359) (lf 126457662455886) (lf 1204359) (lf 1204359)) (lf 3288670217) (lf 7584096273) (lf 3211543)) (node (lf 25840603750407) (lf 97318524493969) (lf 136903762043033) (lf 3359063)) (node (lf 118209782145171) (lf 66524279136281) (lf 128108608643271) (lf 10939990040)) (node (lf 18144022437905) (lf 1745101) (lf 1990771) (lf 16644333688))) (node (node (node (lf 13355786375) (lf 16107044954) (lf 13355786375) (lf 13355786375)) (lf 102816082665643) (lf 14564368595) (lf 3227941)) (node (lf 97316511015049) (lf 30240126951443) (lf 12765561280206010400794) (lf 3309923)) (node (lf 101715631349909) (lf 136902151184565) (lf 136904835915945) (lf 105563585773596)) (node (lf 88521223381137) (lf 127008023044231) (lf 136905641320629) (lf 12214550582))) (node (node (node (lf 900812294115631238) (lf 133057014022256) (lf 900812294115631238) (lf 900812294115631238)) (lf 11611234445) (lf 119311441748119) (lf 3359031)) (node (lf 10403094675) (lf 7852171315) (lf 123160135106716) (lf 3375481)) (node (lf 50029859659795) (lf 102816283967642) (lf 130857723052202) (lf 12885426206)) (node (lf 811043) (lf 13893214411) (lf 136904768684216) (lf 13087801408))) (node (node (lf 13624369291) (lf 1071953480082866318) (lf 53332287348761) (lf 3547567)) (node (lf 1237015) (lf 1396146124410372118) (lf 123709958062240) (lf 102264245534736)) (node (lf 720662262378037388) (lf 12953452704) (lf 1958119) (lf 12886237248)) (node (lf 30239724199943) (lf 122609439695047) (lf 3162371) (lf 1597530)))) (node (node (node (node (lf 1335435) (lf 13825441870) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 50033618214931) (lf 3244315)) (node (lf 113809185431691) (lf 132503030849681) (lf 136904298930377) (lf 3539287)) (node (lf 963870386017198226) (lf 66524816023577) (lf 1071984270166999206) (lf 113259898847256)) (node (lf 53328528793617) (lf 56630687899719) (lf 134706483716275) (lf 105564793733166))) (node (node (node (lf 11208417415) (lf 126458870415456) (lf 11208417415) (lf 11208417415)) (lf 102816082649227) (lf 14832836821) (lf 3244331)) (node (lf 792721505079378060) (lf 102816485367955) (lf 68725987057755) (lf 3506535)) (node (lf 119309428007049) (lf 136902151184537) (lf 136904835670185) (lf 117658213859356)) (node (lf 123705863938193) (lf 598087) (lf 2039929) (lf 131953610063926))) (node (node (node (lf 1006739467) (lf 16241361010) (lf 1006739467) (lf 1006739467)) (lf 15906218125) (lf 122609976631447) (lf 3522871)) (node (lf 12013723795) (lf 7852236853) (lf 15101321423) (lf 3187075)) (node (lf 102814874558611) (lf 68723839311917) (lf 68727060930637) (lf 737310)) (node (lf 1859747) (lf 761933) (lf 942171) (lf 123158187999296))) (node (node (lf 112710479093899) (lf 35737416622125) (lf 66526963769417) (lf 3293509)) (node (lf 47832447000599) (lf 100617327796375) (lf 16309346531) (lf 113259361976336)) (node (lf 990878240020267148) (lf 811075) (lf 16040911023) (lf 14362001443)) (node (lf 127005338443943) (lf 999912930287337614) (lf 3260675) (lf 16107044931)))) (node (node (node (node (lf 873787397950750854) (lf 126458199326806) (lf 873787397950750854) (lf 873787397950750854)) (lf 12416589993) (lf 133605092909203) (lf 3359007)) (node (lf 113811198697611) (lf 106114751733905) (lf 8265118743802991411352) (lf 3318163)) (node (lf 84628054252200188107210772) (lf 136901614297269) (lf 1908841) (lf 126454038577176)) (node (lf 53328528777241) (lf 98531217821732469624815622) (lf 134156727894194) (lf 131953073193006))) (node (node (node (lf 9740205152083657170950) (lf 15033401440) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 6862972516324592599178) (lf 16443416725) (lf 3408175)) (node (lf 1812111379) (lf 133603213631667) (lf 53332555767837) (lf 3244397)) (node (lf 7969822186296669536392) (lf 9150418326558640242840) (lf 1117024664621220008) (lf 126454307012636)) (node (lf 123708011454617) (lf 860233) (lf 1693419988130136120) (lf 105565599039546))) (node (node (lf 5033385995) (lf 11142049619144025096206) (lf 999917878962176150) (lf 3309885)) (node (lf 14161436819) (lf 12416622741) (lf 6510321753) (lf 3383707)) (node (lf 1286173) (lf 35738222010417) (lf 16175177901) (lf 16241279006)) (node (lf 1417379) (lf 15906480331) (lf 8389566557) (lf 133053792796736))) (node (node (lf 1171471) (lf 62125695688721) (lf 123709622509781) (lf 3342663)) (node (lf 47830836371463) (lf 100617260679318) (lf 893029) (lf 9664503824)) (node (lf 1288047087694594062) (lf 1859779) (lf 7584161841) (lf 15033720928)) (node (lf 127005875364007) (lf 6510207053) (lf 3350935) (lf 16643981379))))) (node (node (node (node (node (lf 286739) (lf 13825163342) (lf 286739) (lf 286739)) (lf 8486285992611741450374) (lf 7584096333) (lf 3383707)) (node (lf 43433863553039) (lf 97318524526737) (lf 123709622509721) (lf 3539279)) (node (lf 100615582834823) (lf 35737953558553) (lf 1612345848116297766) (lf 9664692240)) (node (lf 18144022470673) (lf 1745091) (lf 132507124990128) (lf 16241279011))) (node (node (node (lf 2617434119) (lf 15033172058) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 6241820755) (lf 3522847)) (node (lf 927837190414786694) (lf 8855301943827497320616) (lf 6107586635) (lf 3514795)) (node (lf 119307817394327) (lf 136901614297257) (lf 132506789404873) (lf 10469269532)) (node (lf 53328528744465) (lf 118210990497927) (lf 112434528969722038816768052) (lf 13087719478))) (node (node (node (lf 110511187435657) (lf 131956831289446) (lf 110511187435657) (lf 110511187435657)) (lf 3288702989) (lf 1540278906820018198) (lf 3277107)) (node (lf 5570256915) (lf 1482805) (lf 123709890928797) (lf 3309941)) (node (lf 17044376608779) (lf 12550815914) (lf 15235375275) (lf 1335326)) (node (lf 319523) (lf 15638012041) (lf 136905574121688) (lf 131953878499386))) (node (node (lf 11476787339) (lf 97318524510375) (lf 53332287348821) (lf 3473729)) (node (lf 117108525703317) (lf 1396146674501828646) (lf 123709958095064) (lf 10939924496)) (node (lf 121506840682651) (lf 106115221553312) (lf 16175194343) (lf 12215148598)) (node (lf 98967590600866) (lf 1695823) (lf 14020088509751603462204) (lf 14362001475)))) (node (node (node (node (lf 1335431) (lf 131955220676686) (lf 1335431) (lf 1335431)) (lf 7046832169) (lf 1728595) (lf 3424537)) (node (lf 43432789794823) (lf 132503030849705) (lf 136904298930389) (lf 3424599)) (node (lf 118209782145159) (lf 35737953542169) (lf 128108608413863) (lf 100065759117336)) (node (lf 35736342749209) (lf 116561924391106) (lf 7852679251) (lf 1015843))) (node (node (node (lf 10134610055) (lf 16241279066) (lf 10134610055) (lf 10134610055)) (lf 11745468587) (lf 14832804051) (lf 3260709)) (node (lf 97316510998665) (lf 92487031319405306755432466) (lf 1810525) (lf 3342691)) (node (lf 119307817394325) (lf 136901614280857) (lf 136905372803273) (lf 10469531676)) (node (lf 106113677893785) (lf 7896134315035445444742) (lf 134706483601589) (lf 123157516910646))) (node (node (node (lf 900812294652502150) (lf 136355548954736) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218155) (lf 122610110881991) (lf 3424567)) (node (lf 12013707411) (lf 4094107701) (lf 123160135041180) (lf 3424633)) (node (lf 50029859659787) (lf 35738221977629) (lf 129757540335786) (lf 1597470)) (node (lf 1368227) (lf 13893197963) (lf 1024115) (lf 113262583201856))) (node (node (lf 13624500363) (lf 1071953480082833550) (lf 66526426882073) (lf 3178821)) (node (lf 17044108140563) (lf 101717107957927) (lf 123709823844512) (lf 105562780467216)) (node (lf 8117288054694580748428) (lf 106115221553312) (lf 1958095) (lf 1597603)) (node (lf 56628540203047) (lf 122609439694991) (lf 3187075) (lf 15033983072)))) (node (node (node (node (lf 1597579) (lf 14362034262) (lf 1597579) (lf 1597579)) (lf 12416524455) (lf 102158438020455122562727954) (lf 3326235)) (node (lf 96216999387271) (lf 106114751766673) (lf 123709622395033) (lf 3277145)) (node (lf 963870386017198214) (lf 94300641405253634983526424) (lf 1044962122311188646) (lf 117657945423896)) (node (lf 53330676293663) (lf 56630687948871) (lf 134706483585203) (lf 13087653934))) (node (node (node (lf 13355901063) (lf 131956428636256) (lf 13355901063) (lf 13355901063)) (lf 12550791339) (lf 16443449557) (lf 3309867)) (node (lf 792721505079378056) (lf 133603213615283) (lf 53332555816989) (lf 3539303)) (node (lf 6789122479188201341064) (lf 136901614182553) (lf 1117024664621465768) (lf 10469720092)) (node (lf 123708011454621) (lf 5973286983) (lf 66527500640313) (lf 133053121708086))) (node (node (node (lf 1812062219) (lf 16644014200) (lf 1812062219) (lf 1812062219)) (lf 1062946280693907596) (lf 118211661586583) (lf 3211577)) (node (lf 14161207443) (lf 12416622771) (lf 14967038159) (lf 3219847)) (node (lf 102814874558603) (lf 68723839311901) (lf 68727060930605) (lf 15033171998)) (node (lf 368681) (lf 893005) (lf 942139) (lf 12885729344))) (node (node (lf 95118293082253) (lf 35737416622121) (lf 53332287234073) (lf 3342661)) (node (lf 30238650327059) (lf 101167352135846) (lf 1089997568896155810) (lf 117657408552976)) (node (lf 990879889489035404) (lf 1630403) (lf 16040714415) (lf 14362632278)) (node (lf 100616656707719) (lf 1071970524325265550) (lf 3285391) (lf 16107724912)))) (node (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 963886882651390098) (lf 3408159)) (node (lf 113811198697607) (lf 132504104607913) (lf 9150593986187708924056) (lf 3375457)) (node (lf 84628054252200188107210760) (lf 106115288719529) (lf 66528037642343) (lf 131951596797976)) (node (lf 35736342732817) (lf 118211393167559) (lf 134156727763122) (lf 136351119769646))) (node (node (node (lf 84122371432583) (lf 16107044965) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 1761367) (lf 3440943)) (node (lf 3422724115) (lf 133602945163411) (lf 68725987057741) (lf 3309933)) (node (lf 7969822190145161576584) (lf 9150449853405299277976) (lf 15906660555) (lf 131951865233436)) (node (lf 123708011454609) (lf 14564270279) (lf 1693419987324829752) (lf 13087752250))) (node (node (lf 10403029131) (lf 1360113478899417126) (lf 972895731106496662) (lf 3350935)) (node (lf 7748434236364146507923) (lf 16443187381) (lf 1585320401323098144) (lf 83572547584016)) (node (lf 33537051025421) (lf 1441187618913452064) (lf 15906480301) (lf 16643981342)) (node (lf 1482915) (lf 13758980237) (lf 8389566525) (lf 136352327729216))) (node (node (lf 17043571204107) (lf 35737416605713) (lf 136903762043093) (lf 3359055)) (node (lf 47832447049751) (lf 1515577) (lf 958565) (lf 126453501706256)) (node (lf 1288047087694561294) (lf 827465) (lf 1657386792527921200) (lf 1335397)) (node (lf 127005338427527) (lf 6510207049) (lf 3449251) (lf 16644595832))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123159127523406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486322021408760414342) (lf 6510190609) (lf 3211529)) (node (lf 25840603750411) (lf 132503030849709) (lf 136903762043081) (lf 3162451)) (node (lf 118207768879239) (lf 66524816023607) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 35736342749213) (lf 1679561) (lf 132507124957360) (lf 16241680498))) (node (node (node (lf 9597689991) (lf 827482) (lf 9597689991) (lf 9597689991)) (lf 1400875) (lf 7852499029) (lf 3178789)) (node (lf 927837190347636870) (lf 8855234388183685070992) (lf 6107586587) (lf 3539297)) (node (lf 101715094462601) (lf 136901614297241) (lf 132506789404841) (lf 10940022812)) (node (lf 53330676293657) (lf 118211393151111) (lf 112434676543674628493180980) (lf 113261912113206))) (node (node (node (lf 110512261177481) (lf 136354877866086) (lf 110512261177481) (lf 110512261177481)) (lf 7315267629) (lf 122610110882003) (lf 3309875)) (node (lf 5570453523) (lf 3825639475) (lf 123709890863261) (lf 3342709)) (node (lf 32437673631771) (lf 12550815898) (lf 130857723248842) (lf 12214255646)) (node (lf 352291) (lf 1044953874296258696) (lf 136905574121656) (lf 133053390143546))) (node (node (lf 13624270987) (lf 792729753094504590) (lf 53332287348809) (lf 3506497)) (node (lf 954862087250813074) (lf 1396146674501828630) (lf 1013431976714764448) (lf 95667175669776)) (node (lf 121506572230805) (lf 12953518256) (lf 16175194319) (lf 12483584058)) (node (lf 1368103) (lf 5302214727) (lf 1958111) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 133054732320846) (lf 1597575) (lf 1597575)) (lf 3825541129) (lf 50033618231379) (lf 3490073)) (node (lf 43433863667727) (lf 106114751783057) (lf 123709622493337) (lf 3473751)) (node (lf 819738705199775878) (lf 66524816023605) (lf 131407143526567) (lf 105563317338136)) (node (lf 53328528793625) (lf 1630279) (lf 7718330419) (lf 1335420))) (node (node (node (lf 11208351879) (lf 16643981402) (lf 11208351879) (lf 11208351879)) (lf 102815948431499) (lf 16443416787) (lf 3309861)) (node (lf 720655664502898824) (lf 102816619602099) (lf 53332555817045) (lf 3424615)) (node (lf 101715631349897) (lf 106115288604825) (lf 136905372803241) (lf 13087506460)) (node (lf 123705863938201) (lf 8486430125394151096454) (lf 134706416484532) (lf 12214640694))) (node (node (node (lf 900812294652559497) (lf 16107143280) (lf 900812294652559497) (lf 900812294652559497)) (lf 11879686285) (lf 122610110881943) (lf 3473719)) (node (lf 14161191059) (lf 7852204085) (lf 121510263619740) (lf 3449251)) (node (lf 50031738740763) (lf 68723839311925) (lf 130857051963562) (lf 13825064990)) (node (lf 1400995) (lf 927853687049044106) (lf 1024091) (lf 117660629778496))) (node (node (lf 86321394720907) (lf 1071952929991475342) (lf 66526963769429) (lf 3195205)) (node (lf 30238650343447) (lf 101717107957911) (lf 1859683) (lf 9664225296)) (node (lf 990879889489084564) (lf 581699) (lf 1958063) (lf 13825064995)) (node (lf 100617059377319) (lf 122609439662223) (lf 3195139) (lf 1597541)))) (node (node (node (node (lf 1335443) (lf 123159664394326) (lf 1335443) (lf 1335443)) (lf 11342766217) (lf 133605092925651) (lf 3391773)) (node (lf 113809185431687) (lf 132504104607917) (lf 136904298930329) (lf 3391835)) (node (lf 963870385950048390) (lf 106115288719541) (lf 1071984270166769830) (lf 10201284632)) (node (lf 18143888220177) (lf 56630687883271) (lf 133605898215603) (lf 11677679662))) (node (node (node (lf 13356032135) (lf 133055940280416) (lf 13356032135) (lf 13356032135)) (lf 11745452171) (lf 16443482325) (lf 3326251)) (node (lf 792721505079361672) (lf 133602810945683) (lf 68725718605853) (lf 3309929)) (node (lf 7969714099905612644488) (lf 7084382990303170461848) (lf 1080992019110232232) (lf 123155772080156)) (node (lf 106113677861009) (lf 7047028807) (lf 1693419988130267224) (lf 136351656640566))) (node (node (lf 2885804043) (lf 1433647) (lf 122609976533143) (lf 3309881)) (node (lf 12013756563) (lf 12148170901) (lf 123160269340878) (lf 3391869)) (node (lf 85772310036618) (lf 95509714816837451367415836) (lf 13429734148748914294828) (lf 15435874334)) (node (lf 10773348927599370633250) (lf 630797) (lf 745531) (lf 126456722931776))) (node (node (lf 112710479126669) (lf 35737416622097) (lf 66526963769369) (lf 3211591)) (node (lf 47830836371475) (lf 101167352135830) (lf 827491) (lf 9664413712)) (node (lf 10551681742394114621454) (lf 1663171) (lf 1974385) (lf 737315)) (node (lf 127004935774343) (lf 1071978770998050958) (lf 3293443) (lf 16241279043)))) (node (node (node (node (lf 1006706695) (lf 133055269191766) (lf 1006706695) (lf 1006706695)) (lf 15637815465) (lf 1089987672217763986) (lf 3440927)) (node (lf 783705509597364358) (lf 132503030800529) (lf 6241869907) (lf 3440993)) (node (lf 101715094462613) (lf 106115288719513) (lf 108807751456828358694338600) (lf 136349643374616)) (node (lf 53328528777233) (lf 127007486189767) (lf 133605831098546) (lf 11677958190))) (node (node (node (lf 110511187370119) (lf 16241279077) (lf 110511187370119) (lf 110511187370119)) (lf 3288703019) (lf 1540279456911474758) (lf 3457327)) (node (lf 1812127763) (lf 133603213598867) (lf 53332555702301) (lf 3285391)) (node (lf 7969822190145161560200) (lf 1531963) (lf 15906660523) (lf 133051376877596)) (node (lf 1008894837687255184) (lf 15638012103) (lf 136905641238745) (lf 113262180548666))) (node (node (lf 11476770955) (lf 1360113478899417102) (lf 999917878962077846) (lf 3375425)) (node (lf 86321931657363) (lf 1499191) (lf 123710025212121) (lf 85771570872336)) (node (lf 51131384569883) (lf 1441187618913386528) (lf 132507057627309) (lf 1015838)) (node (lf 1417385) (lf 15906611405) (lf 8389500989) (lf 12885917760))) (node (node (lf 17043571204103) (lf 35737416572945) (lf 119311441764505) (lf 3440975)) (node (lf 84023517546404981246148614) (lf 35737953558581) (lf 1892455) (lf 131951059927056)) (node (lf 1288046537603203086) (lf 11953940565911115726914) (lf 132507057856689) (lf 15436374118)) (node (lf 127005875298439) (lf 7584096335) (lf 3482023) (lf 1015875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4e13d82810f25 0x1e4c37382790dd9 0x1e4e040825e8dcf 0x197c42bc6db0c35) (w 0x18f242dc17910b3 0x217e357885d8d9e 0x197a430c06507ed 0x11dc38e48638db6)) (q (w 0xfda432c84d106a 0x180c33448678132 0x1abc367861e8cd3 0xd84300866690d3) (w 0x5041a3486b8c46 0x21be36786cc90db 0xb41fc48718cc6 0x21d6279851090e7))) (q (q (w 0x18e243bc4890719 0x215c36548798db6 0x1a7a43ec17d10f7 0x1a72366c6cd0d9e) (w 0x22060be887f90ae 0x1a72441c6db0d95 0x102c37048858db6 0x1a6c31748878eb2)) (q (w 0x22261bf81d70ce6 0xbda445c5ff0d61 0x18e2446c2fb042a 0x220c325486390c6) (w 0x223e10c853a9107 0xfda448c6cd0b75 0xf2c1fb489380c6 0x225e3018624912b)))) (q (q (q (w 0x182244cc09707f1 0x8d413746098d4a 0x22760f6825c9137 0x50444fc2270691) (w 0x186c31c817b04be 0x7e417c46058c0a 0x5041a4461b820a 0x228613c83608c73)) (q (w 0x228e31f86c30c41 0x1be2452c10708bd 0x6a453c1950322 0xb92454c1d1057e) (w 0xb742d848ab860e 0x22be451817a915b 0x17fc310886d02f5 0x3bc0be48b18c7e))) (q (q (w 0xb5416048b3831e 0x22de24585ca916b 0x22e61af885902f9 0x6a45dc32903c9) (w 0x1a8a3f3c7e70eea 0x22f633386a38d4a 0xdb2340c6c30d01 0x1a9434146c3853a)) (q (w 0x17f62fe864c8d07 0x22fe3e085cf0f91 0x230640085cf0fd5 0x1de63f587790035) (w 0x230e3e0815302aa 0x23163c788010035 0x1dae3e5876b0035 0x1dee3bd87ed0035))))) (q (q (q (q (w 0x1d9e3de87670035 0x21da3dec32f1175 0x17fc31f487788fe 0x22ee33282610c7f) (w 0x16ea463c6db0c95 0x231c32f48c990e2 0x1942466c2e91197 0x188c17488cf8c02)) (q (w 0x1a36367868c91a3 0x235622188d38c3e 0x187a46bc6db0d15 0x233c17548d98bfa) (w 0x1d9400d48db8c46 0x180c32147658f4a 0x190e141836a8c07 0x1f3c3d483071041))) (q (q (w 0x1ea423487b68f4b 0x1b6436b48dd8f5a 0x180630086228daf 0x20e2311c21903c9) (w 0x237e3d687d3060e 0x75c32a86d50c51 0xab42fa86448c53 0x1dd40f245f58c5a)) (q (w 0x1956336837e8c8b 0x1ef40e781d10689 0x1e3e3c781e48eeb 0x17ee0eb85fb0c61) (w 0x6c318c06304dd 0xd241a280d705da 0x13442f447bd8456 0xd9c124834491c3)))) (q (q (q (w 0x172c2d5862291c7 0xd12311c1cd0b92 0xd7a472c34700d2 0x74417d48e7917a) (w 0x8d413448e9839a 0xdd41bc846091d7 0x23be11a854a91db 0x17a2478c4f30a91)) (q (w 0x1b6c33e48f389a6 0x1a5e36c86968cfb 0x23d64248523109d 0x23de40e85231035) (w 0x23e60f985270a2d 0xdaa326c85d0c99 0x6ec1b4485d852e 0xfc4033809e91f7))) (q (q (w 0xf641c6409f87f2 0x23f627483f106ee 0x146247fc8d502f9 0x5f2480c37506f6) (w 0x18a418a486b90d6 0x8cc31883488c53 0x1e5400d46318bce 0x23a400d47618ec2)) (q (w 0x1dc400d479591da 0xb5c07447718fc6 0x1cdc0a488248fc7 0x26c119826a91d3) (w 0x984451817c9207 0x8160e68204920b 0xbda483c2af0689 0x161a484c1010572)))))) (q (q (q (q (q (w 0x17fc360490b8782 0x2436035854a8d83 0x1cdc41d84b71049 0x243e28d8586896f) (w 0x9dc1b049118b7a 0x243e48785b89227 0xa8a48ac2210b0d 0x102c37b49178436)) (q (w 0x1eac0f688289233 0x247615483449237 0x8841e3491f844e 0x248e205881c9243) (w 0xd1a492c03507f1 0x8ac135492785aa 0x98c32682e49253 0x24b636985ea9257))) (q (q (w 0x24be0eb80070c4e 0x1612498c51b0b71 0x218c1af493384e2 0x17ac003486384be) (w 0xdc1fc45eb8bda 0xba444185bc8bdb 0x17b62f6826e9107 0x24d618283070e3d)) (q (w 0xd9a101c1cd0405 0x7b41314937853a 0x24ee18585ba9273 0x13d249ec1ed0a11) (w 0x17fc32744f583a6 0x1a4035854e8bff 0x194033854e927f 0x2506183836080cf)))) (q (q (q (w 0x9aa4a1c40b1019 0x102c3ac4945846a 0x248e49186f4928f 0x25263e583070ff9) (w 0x252e1ae88cb05cd 0x1ac24a6c21304d5 0x9c42c345ff8bfe 0x1a1e36986868d63)) (q (w 0x2da4a7c51b0b79 0x161c3ac49518786 0x1e6c13b86fe92a7 0x255612b82790f37) (w 0x1f723cdc6e70f35 0xe7c28849578616 0x256e1ce845e92b3 0xe32357c6cf0d5d))) (q (q (w 0x87c29c495d8866 0xe324afc5810b0a 0xe32240c47b0902 0x77c19e44938926) (w 0x258e216838c92c3 0xba24b2c46d0b75 0x14da2ffc5070bfe 0x259e2e285c90442)) (q (w 0x8124b4c21f0b95 0x25b617b896b842a 0x1c2c00d496f85f6 0x24b4336470b8e22) (w 0x5aa496c37f000e 0x76400d407180e2 0xda410d833a83b3 0x13bc2cd497186d6))))) (q (q (q (q (w 0x25d615d82fa92e7 0xe324bbc2bb0695 0x239c26e4047808e 0x132c1c584cc91cf) (w 0x133643b88a48997 0xd22452c4370b31 0x8842e449798472 0x204374497b8b8a)) (q (w 0x17d40eb47918f22 0x23c62b588f08beb 0x25f60bc88d30881 0x5e44bfc87f09b9) (w 0x260e07881789303 0x13a24c2c2bb0b3d 0x13cc2cc4987837a 0xb9c46c817c9313))) (q (q (w 0x26361aa835c9317 0x161a464c8c906b9 0x26462f3898f8a46 0x24b24c9c1ad06d1) (w 0xe324cac413081e 0x124a247c495091e 0xb641a24493891a 0x1b740c28706932f)) (q (w 0x2cc013804c9333 0x25341374027816e 0x224a4cdc575129b 0xaec2cd489380d6) (w 0x167c16c85b0933b 0x173c3cf499f8b32 0x233c34849a18f2e 0x268e46c82e6919f)))) (q (q (q (w 0x1a2c0bc84a70881 0x1a7433586db0c4a 0x1a2e07e86258d4e 0x1b6e22088d302f9) (w 0x269626a83b107e9 0x235607e88d502f1 0x144a4bbc23912ed 0x179c1fa49a78a4e)) (q (w 0x26a615d834487eb 0x26ae0fa832305f1 0xdfa345c68b09b9 0xf409a46758cea) (w 0x15840fb89a6935b 0xdc28949a783ca 0x26c6277854e935f 0x192a4d9c56d0bd1))) (q (q (w 0x192e17384dd110a 0x22a2348c6a50d21 0x6e427548858472 0x26de43f8178936b) (w 0x26e635386691319 0x116a329c66b0ca5 0xfc24ddc459006a 0xd9a4dec3f70062)) (q (w 0xbaa48ac29d122a 0xebc22c49bf8ca6 0x26f41d849c19376 0x179c4d243b187e2) (w 0x26f624184e4934b 0xbdc4e1c0330409 0x7844e149c585ea 0x5e24e1c2f505ee))))))) (q (q (q (q (q (q (w 0x1b4c33649c781fa 0x1b12336c37f0d52 0xdfc2d386730d36 0x272e28e85029393) (w 0x1a3422049cd89de 0x35417b49cf8d3e 0x274e2b585e893a3 0x14ac28982150b95)) (q (w 0x16ac158859a93ab 0x19c6338837e93af 0x14624ecc3a90a31 0x1712447c511111e) (w 0x21842a549db8a46 0x170e2e182f690c3 0xec62b683cb0761 0x16724eec2190a6d))) (q (q (w 0x12724efc5ab0562 0x118622c84610212 0x2702339c67306fd 0x158c2f449e18906) (w 0x152c124858493c7 0x279e07e82e693cb 0x27024f4c56312bd 0x26e426e447b88f6)) (q (w 0x151c03683ce9373 0xf3443049eb8a92 0x27b626984e490c3 0xd2a4f7c5230b01) (w 0xc141b049f18282 0xbdc01982f493e7 0x27de19085c893eb 0x1f8a27ac37b09e9)))) (q (q (q (w 0x73410040cd819a 0x10761bc841c8403 0xb0a1d6c3750759 0xde420f42c383a2) (w 0x8ee0e7823a883f 0x81a1e7c377079d 0xdd41d74207839a 0xb060e882c0875f)) (q (w 0x1e6a3f1c1d11169 0x13444de479b86b2 0x169e27e85a6916b 0x8a21cdc36f0735) (w 0x13e428f4229838e 0x148627c85208a3f 0xab22d2c4fd0b49 0x13ec2ab42ad8392))) (q (q (w 0x10561b884148aaf 0x13c21ccc36f0731 0x15d448141cb8396 0x240e08289aa89e3) (w 0x26524d5c4d309d5 0x76c3de499586e2 0x23f61c388fc8f7b 0x1a4d3c00d134d)) (q (w 0x17e400345f78bee 0x17be2f780068bf3 0x1a2f8c5f1000d 0x189c0eb40078be6) (w 0x189e31581d68be7 0x75a315c62d03ad 0x19bc1bf41d78c5e 0x185e36c861686ff))))) (q (q (q (q (w 0x183a306c6cf0c19 0x19ac308460f8d4a 0x186633586188c23 0x17ba316c6d30d51) (w 0x1b541bf45ef8daa 0x18be364867886ff 0x189a2f8c6c90be1 0x1b2433846278d92)) (q (w 0x1e35f80068cd7 0x17da315c6bf0c55 0x1a6c33945f78d36 0x185632e86148cdf) (w 0x192231bc65d0c6d 0x19742fc46498cba 0x7360e6801a8bf3 0x6a0eec1dd0035))) (q (q (w 0x73c00d41d383a6 0x7460e8801a839f 0x6a0edc1db0035 0x1d1400d465d8efa) (w 0x19ce3bf801a8ce3 0x6a33cc7870035 0x1c9c00d469b8f06 0x1aa63c5801a8d4b)) (q (w 0x79200dc6e50035 0x4c0f2400d801a 0x5e00b81e48027 0x72a0f2c76d03c9) (w 0x74a0e5c4f706e6 0x1fbc32e41d386f6 0x13de3a6867086e7 0x19e232ec7f10ce5)))) (q (q (q (w 0x1fd434d46718ff2 0x19e639786a48ce7 0x6a34dc7fd0d51 0xeac20e401b8de2) (w 0x742352c0db03a2 0x1612354c013001a 0x55c1a346bf87be 0x1b3e06c83468d93)) (q (w 0x16f2323c5f70c8d 0x5244e346d390de 0x1b6621688a48dab 0x1b962cd842f0b3d) (w 0x17e2393c5710bd1 0x1d160be80fb01ee 0x276a3b6c3530bf5 0x35420e477d8b52))) (q (q (w 0x1e0e06d841c8eff 0x1e1e26381b309d1 0x1e2e1b088710b79 0x17a23f7c5f90d11) (w 0x343b047f98aca 0x25ca438c013002e 0x3f443548a58552 0x26f610982f492e7)) (q (w 0x25f24fcc2bb068d 0x12343be49fb81e2 0x27f62ad85848efb 0x15820bbc8d302ed) (w 0x28062a789ff849a 0x1af2501c02f0399 0x139235ec5570cde 0x154c4444a0589a2)))))) (q (q (q (q (q (w 0x134c4d945538aaa 0x281e0a081788aab 0xd1a504c141138d 0x28360a08a0b8552) (w 0x39a507c31f1325 0x28460ba81710196 0xd1a2abc6bb0aad 0xa841b546bb85b2)) (q (w 0x28561d185109427 0x21d250bc35303ad 0xa842c348758ad6 0x286e279899e9433) (w 0x15ac50ec4f30a8d 0x16f416785a6943f 0x30420a42cf8b6e 0xdaa060c43f0886))) (q (q (w 0x1a64261443f8362 0xa841b644c38cd6 0x1a662fd86b88cd7 0x1372510c3a308b1) (w 0x288e1ae88bd917a 0x289628c83bf0a25 0x270a4e7c9cf09b9 0x27aa4e1c5b1115a)) (q (w 0x27ae2798a1d07b2 0xb9a513c3ab08bd 0x5541a44a298616 0x1582516c2391457) (w 0x28be2a785470462 0x13aa518c2310691 0xaec17a4a3389a2 0x4fc06480e8946b)))) (q (q (q (w 0xf7c4ff40e9827a 0x117a4ffc5470a9e 0xc841b34a37874a 0x144401b82009473) (w 0x15642c04a3b8a26 0x28fe2ac8546947b 0xe32520c52d0719 0x1442521c48708fa)) (q (w 0x14a450a4a458a52 0x1264248838c942b 0x291e4b189c08923 0x802524c3330b95) (w 0x1454019821505e2 0x86c2c342f188be 0x292e15c82fa8a2b 0xd1a526c31b0b91))) (q (q (w 0xc942e54a4f855e 0x294e1ec88b494a3 0x166a52ac44d0a21 0x16ac52645c38b86) (w 0x295e1188344949b 0x5e252cc9d51475 0xad42ce4a5b81de 0x19b40e54a5d8b56)) (q (w 0x16643c1859a8cdb 0x297e15d89c48f07 0xfc2530c2d50689 0xf2c1c643f18796) (w 0x2996126823a94c7 0x21ce1d3887308bd 0x156c533c2990b09 0x172c1938a5894d3))))) (q (q (q (q (w 0x5ec0a2874494b3 0x15b41e58a3e94d7 0x914029892e947f 0x1b3636684dc848b) (w 0x5f2536c14102f5 0xc841b44a6f81fa 0x19bc36285a494e3 0x25761ec895c94e7)) (q (w 0x1dd253ac51b0a2d 0x29de1b4836b052a 0x116a1fbc3cd07ed 0x166253cc41b0216) (w 0x29f620b8a7b8b52 0x25621d8c3870761 0xadc2ce49598a4a 0x258e1ec896294ff))) (q (q (w 0x179c279852314b1 0x1b1633786c494b3 0x2a0629583350b95 0x29162b8839f1489) (w 0x1102541c2410bf5 0x168c46444118822 0x2a1e4548346950b 0x5f2544c0f305d1)) (q (w 0x3bc4c54a8b81e2 0x171c21a85ae951b 0x2a46279888e951f 0x2a4e01980d50399) (w 0x1eb254ac5cf0f55 0x26e254bc7b307fe 0x130447349b98982 0xc4c3db4a9986aa)))) (q (q (q (w 0x2a7611a834a9537 0x73a54fc2810f65 0x13cc2a74aa180d2 0x11dc1898a229547) (w 0x2a9623788889447 0x2a9e187834f06b9 0x17ce13982750be5 0x2aa60a5814d0bed)) (q (w 0x2aae26384c50719 0x2ab6139827503ad 0x3400b80130ec9 0x10d42158598955f) (w 0x2ace04a826c9563 0x2ac255ac2350691 0x10ac20e4ab789e6 0x266c103826e9573))) (q (q (w 0x2af626a85e89577 0x124a47fc0f111fd 0x7cc2894a3d947a 0x1dfe215877e957f) (w 0xf3a560c2b50689 0x2b0e2a7854907b6 0xdb2167c6c5059d 0xda2362c29b065e)) (q (w 0xa541b54ac58652 0x2b2615f8346958f 0x1eac565c5cf0f71 0x3840a9816e959b) (w 0x9e428e878a81c3 0x5c406581748f17 0x88c1e28026959f 0x8641034ad1816e)))))))) (q (q (q (q (q (q (q (w 0x28742798a0095a7 0xad42d5859a9403 0x2b560f98268943b 0x2b5e1a480d70689) (w 0x20da56cc14902f5 0x17442e687c30576 0x67e0cf8722906f 0x98244cc3a71131)) (q (w 0x1abc2824adb83ce 0x1164549845e95bb 0x146c0f388829527 0x161256fc5110a32) (w 0x180c12f4ae1850e 0x23341b04ae3844e 0x2b9606981d0919b 0x167c2cc82d90581))) (q (q (w 0x2ba620186f895cf 0x9ba575c241125d 0x2332576c1cf039a 0x86410048cd860a) (w 0x20ba100c5110a32 0xeac28c4aef8a3a 0x2bce0f6826095e3 0x29962a78a650a8d)) (q (w 0xfda57ac38f0a11 0x9e446643f78ada 0x27ce13c89f295ef 0x2be61e083bf08bd) (w 0x2bee32f88c705c9 0x2bf601780310a31 0x144a57fc1ed1065 0xd4c4444b018a46)))) (q (q (q (w 0x2c0e29685809113 0xf6e2a483db0a9d 0x1f32582c4030dd5 0x1b82583c7d307fe) (w 0x1bca042c085011e 0x216042874f0102 0x20ec584c5cf1049 0x2012586c3ff1617)) (q (w 0x1bca587c8130b9e 0x20aa588c40b07fe 0x2c34589c84f0b9e 0xffc3ec4b0d961e) (w 0x2c5e2e787d0962b 0xffc57fcaff0f59 0x2c4c5888ae89633 0xe5447f4b1b961e))) (q (q (w 0x2c7e07e8440963b 0x2da590c1ed1199 0x2c1c3ec4b2380ee 0x1d2c0c986ec960f) (w 0xffc3aa4b258fa6 0xffc5894b278e9e 0x2cae2e788129653 0x2c3254bca970f4d)) (q (w 0x1e0c24184471366 0x15f2596cab10b32 0x130426e4b2f8d82 0x2cce22387829663) (w 0x278a59ac0ef10d5 0x16645588b2d1666 0x158c2ad8548965b 0x23dc4e387589667))))) (q (q (q (q (w 0x215c360857d0f66 0x1e6c1b0865f0cca 0x2c5c3ef48f78a36 0x60417e88f7166f) (w 0x2ce623589fa91ef 0x173c38b8753102a 0x1c8459c875e9677 0xccc5858b3b1046)) (q (w 0x5d4058818111ee 0x9ac28c81570052 0xf3c57e85550752 0xd240a0806b03a2) (w 0x94c2a8854f081a 0x259c27f854904a2 0x10c436c8a7d1666 0x1aa411883db071a))) (q (q (w 0x17243f1897b05aa 0x17141bc859b01b6 0x1d6247bc599165a 0x229c5924b27964e) (w 0x262a59cc181016e 0x2c443e94b3b81fa 0x1e6c4354b118fb2 0x1d4a588cb391622)) (q (w 0x2cf63af8b398b9e 0x135459fc06b079d 0xe243c185e90692 0x8c41ed854f11ee) (w 0x172416a86a90fc6 0xde406d8b2d12f6 0x2c4247bc59b0b32 0x18c19980b1010a)))) (q (q (q (w 0x3ac17e81db021e 0x262c54b4b119342 0x2c40ba80850302 0x1334016815701ce) (w 0xbf44d08b110012 0x2a5e59e84c901d6 0x13942758165099d 0xb541548a969623)) (q (w 0x15bc3f183491622 0xefc1c483870ada 0x15ac4b38af9078a 0x1aa43f182311666) (w 0x36c4bd85c905aa 0x17142cd859906f2 0x2a5e47b85e7165a 0x9442a68b3f0691))) (q (q (w 0x1841e74af98462 0x2be454b82530a9a 0x15ac4b383870ada 0x1f8c1188b3311ee) (w 0x25ec2e482d50d52 0x166c2cc837901b6 0xffc3a74a97965a 0x2a5c3c14af98eb2)) (q (w 0x23dc2b589670712 0xb5435482311666 0x2cb42e4897b0fc6 0x166c2cc80db06f2) (w 0x1f34047874a8fc7 0x4c006867091ef 0xa24141800c952f 0x4c00687669623)))))) (q (q (q (q (q (w 0x99c2b982068ecf 0x7341344b2d84d6 0x794009800d039e 0x2d061ff8672967f) (w 0x18c5014b438ee2 0x1baa501c26b04d2 0x1d9a5a2c7bf0802 0x7940e74767802e)) (q (w 0x2d2656b8a02968f 0xd2259fc017167d 0x2d2e1158b499692 0x13da5a6c74d167e) (w 0x2d3e00b800d0026 0x3400980170ed5 0x15a41438a0296a3 0x2d562b48ae096a7))) (q (q (w 0x2d5e2cd86e51159 0x161a5acc56904d1 0x1b342dd4b5b8ad2 0x2d7620086ec8d9b) (w 0x85416a82ed0671 0x2d8651283ac96bf 0x1f3a5b1c4f30a31 0x144a5b2c7d7072a)) (q (w 0x8541344b6789e6 0x10b420e4b698436 0xfe01f813696d7 0x250a5b6c22b0691) (w 0x12d43a149438802 0x10043b84b6f8966 0xffc4154b718036 0x1c5a5bac80516e7)))) (q (q (q (w 0x161a5bbc82f08ee 0x12042754b798ace 0x2df61ff86fe96f7 0x145a5bfc56f1585) (w 0x100437b4b818ad6 0x1cd426088309707 0x10044024b8596de 0x1c142d18700970f)) (q (w 0x26402180b48e03 0x2dfe11a8b7e9713 0x153a44dc56f1135 0x2ba441a4b8b846a) (w 0x20125c6c80715d3 0x2e3e37b882b0806 0x250e4a18b7d0de5 0x2df61c38389099d))) (q (q (w 0x13a225bcb85096d 0x8d45b44b9196fa 0x2e4e198836c96d3 0x43a5cac4d10839) (w 0x9b24ddc45b1376 0x7c45594b9783fa 0x7c404a82669567 0xcc13642678516)) (q (w 0x2b945ccc5e7005a 0x1d22572c2f905ea 0x2cca3a4c5d10462 0xf044ee4b9b845a) (w 0x13aa4eec5c70b92 0x1a41a34b9d8302 0x9a25cfc2d9132e 0x2e862f3824d04a2))))) (q (q (q (q (w 0x13d25d1c51d0af9 0x6f42754ba58b26 0x148c2b28582974f 0x2eae20086e09753) (w 0x14bc2c34bad8e9e 0x2ec61468586975f 0x27825d9c44f05f1 0x12cc3a949e189a2)) (q (w 0xef443a4bb589ba 0x14ac28943bd8782 0x2ee62e7875e976f 0x2eee1d6800b0839) (w 0xe325dec2f90581 0xe32292c5590a4a 0x134c4334bbf8a52 0xfce1fa83f290cf))) (q (q (w 0xfd63db846d0e19 0x1c625e0c3210b95 0x20e25e1c46908da 0x2f0e5e1871f08d6) (w 0x2f1640b84770e29 0xa245e3c31d06d9 0x2f0c5e288209793 0x1c4c23588029787)) (q (w 0x1e563ca87e6978b 0x9a23f3c28306cd 0x15bc2f4406580ca 0x196032826c9797) (w 0x2d3a5e6c48f09d5 0x2d3a5e7c29d052e 0x9b25e8c3310656 0x296a5e9c21f0432)))) (q (q (q (w 0xccc47d4a5b8306 0x2f5e159834697ab 0xda25ecc5730bd1 0x6a43aa4bdb8666) (w 0x265a0d4c8a70dc2 0x131c5e648a7846a 0x2f7e071813e97bb 0x1dfa5f0c08f0f4d)) (q (w 0x15bc477477f8896 0x27be2b289ee91df 0x2b120d4c1a91649 0x6dc3624b25835a) (w 0x25761bb895c8d8b 0x219a4b1c37912c5 0x6b45ed48678aea 0x23e62b288f897c7))) (q (q (w 0x22621f8c56d07e1 0x5c354489989aa 0x2b562b98ad48d53 0x21ca352c3790d49) (w 0xe2c47e487389aa 0x133600784cc91fb 0x28f2539c4fd14e5 0x29644f14a3d8ac6)) (q (w 0x2aee2ba8aba94b3 0x154a54cc1a11531 0x15a42f444fb89f6 0x28c00480a48aa7) (w 0x44c00581148147 0x152403683ce814b 0x79435441138a8e 0x1aa626988fc822b))))))) (q (q (q (q (q (q (w 0x27aa47ec56b1401 0x69c51149eb8ad6 0x288e2b58a909403 0x2a4637285b10b35) (w 0x21d427989af0759 0xdc2868ad2935f 0x2f9e200870497cb 0xe542834be99026)) (q (w 0x1ec0f3826c97d7 0xc7418b887097db 0x204c1ca884890e3 0x144c512853a97df) (w 0x1d540de86e097e3 0x2fd64ae84e897e7 0x2fde424851d10a9 0x147a5fcc6d90f05))) (q (q (w 0x10ec073451f8d32 0x27404d84f68d33 0x15241ed856097f7 0x2ffe00b8aec97fb) (w 0xa240f28b110026 0x5c34d4b118506 0x1462600c00d0026 0x3c27b4b6196c2)) (q (w 0x2d2456b826b00c6 0x55a601c2350692 0xf140264c0581a2 0x301e0688346809b) (w 0x1612604c10905ed 0xaec5ab4c0b8ac6 0x3036298858696af 0x28d2607c4c70901)))) (q (q (q (w 0x2a5a52fca5f0426 0x5c34d88c50b46 0x74a608c00d0026 0x304e0068013002e) (w 0x73260ac2af0229 0x18ac32c4c17802e 0x196614483668c57 0x1ac0ab4c198662)) (q (w 0x1ea260dcad70692 0x15bc5a443f587ea 0xe0c5174c1d846a 0x17b2517c37b06ee) (w 0x50c2fc45ed813a 0x186c27b4c1f828a 0xa6c60a4c219212 0xcc17b4c23852a))) (q (q (w 0xbda612c2bb146a 0x309e01981f5182a 0x1042614c2dd0b35 0xb417c4c2b88da) (w 0xe841f94c2d805e 0xaec15785ae8743 0x30c62b7854e985f 0x30ce5fe82510a91)) (q (w 0x305261ac27b0dc1 0x7e461682f517a6 0x30b608582f697a7 0xbe261bca8f1781) (w 0x149c2c34c39821a 0x30f61448ad49877 0x30f261fc3950e9d 0x6ec1b64c3d846a))))) (q (q (q (q (w 0x220a621c32f1883 0x220e185846d01e6 0x311618d83251825 0x1c2a623c3370b91) (w 0x31260068013002e 0x312e19181ef05f1 0x73a626c22b15ad 0x2a42627c017001a)) (q (w 0xc8418e8c519826 0x315626a880498a7 0x5c009800d0ee1 0x202c0f687a698af) (w 0x316e42f826098b3 0x28ea62ec1470e69 0x53c62e4c5f8a46 0x3f40778714829f))) (q (q (w 0x17fe0f685fe8e2b 0x4c00b800d0ef5 0x1c3407887a898bb 0x63c37c47158e2a) (w 0x4c00d4c618316 0x319600b8a9698c7 0x211a633c1ed1209 0xfa2423c7b703da)) (q (w 0xba2634c395011e 0x15c5754c6b81fa 0x2292575c26104ba 0x16e445585050b42) (w 0x229643785fd0d5e 0x271a636c2311351 0x89c12e4c6f90b2 0x31be637835e98e3)))) (q (q (q (w 0xd72639c27906bd 0xbe263ac305031a 0xf8c2b04c77984e 0x31ee047880698f3) (w 0x31aa63ec08f1209 0x2044354c7f8ca6 0x19243634c8184ee 0x255437387d88c93)) (q (w 0x255600882c08dcf 0x2cc057821d0549 0x1c6c0c68756854b 0x3216147836a9907) (w 0x321e1a282ed04d1 0xdec1bc8385133d 0x322e15d859c9913 0x9b24b0c1e312c1))) (q (q (w 0x2040bd4c8d83e2 0x324625c866e991f 0x19b23b6c34f0ed9 0x1014337466d880a) (w 0x15e02b82289927 0x325625e84b90ce9 0x15e12e805704c1 0x276212ec4bd1921)) (q (w 0x7b428249d983fa 0x325e11b826a9923 0x171a64cc08f02f5 0x125c2e44c9b8a46) (w 0x13cc0f98bb6993b 0x189c2ab4bb78ade 0x327e29285848aaf 0x32862ac83cb0a95)))))) (q (q (q (q (q (w 0x161a570c55b15c1 0x1e1c5e64ca395a6 0x167c372841c994b 0x32a62008816994f) (w 0xdaa655c1e705d5 0x1ec1364cad835a 0x16ac19585c8995f 0x32ce07c85ea9963)) (q (w 0x1bd221fc28f087d 0x24c2654c8031952 0x123c27649318b42 0x32de2378674996b) (w 0xe32569c02f15a5 0x14b42c34c0d981a 0x32ee19488fa9973 0x141428483b70a41))) (q (q (w 0x242c1ef838c876f 0x2b442c4490b8b0a 0x5f22c4c3df07c2 0x3d465942e185c2) (w 0x32ce0e5850495a3 0x1ab435c81cb076d 0xa5c4fe4cbd8bf6 0x33060f682ea997f)) (q (w 0x141a661c32b06d1 0x124c2754cc58af6 0x17da663c4e9098e 0x1d42664c08b010e) (w 0x10cc4854ccb8e2a 0x3336451825e9217 0x152a5b0c4f316c1 0x2902667c24904a2)))) (q (q (q (w 0x157e2c285870abe 0x3ac43c8adb05f1 0x29061af88b90cbe 0x2b6e14f82990c89) (w 0x2b92059c0750165 0x8842c14ae580ca 0x79c07582f899a3 0x6e42744cd382fa)) (q (w 0x148c14889c499ab 0xc1c1ae4cd78642 0x239a66cc7df0f72 0x17344164cdb84ee) (w 0x214a66fc5cf19bb 0x338e4188ce18ba6 0x173c4174ce599be 0x3392674c85519cf))) (q (q (w 0x191c1564ceb8576 0x33b6259882e8c8f 0x300a464c5db1191 0x225c03d8a9514de) (w 0x2cea601c4dd0d4e 0x1d4c677c3071416 0x300c25987d10f56 0x146c4a94c0380f6)) (q (w 0xc1c1b085bd0502 0x1ee4677875e92a7 0x300e03d8c030fbe 0x215c34e8ced09b9) (w 0x21543db875d14de 0x33be259897e99db 0x230c3b28cf194de 0x135c04e8bfb118a))))) (q (q (q (q (w 0x33b4601815502a6 0x2fee03d833f087a 0x2fec601c46919d1 0x2fee0e08181128a) (w 0x215c3518a6f1769 0x25025dac65f0cce 0x33c43e8494184ee 0x33c65da89410e96)) (q (w 0x33ce3a38081152a 0x1d2c25988bd1281 0x33cc67880810ea6 0xc1c0408972917b) (w 0x1f7c3dc875f04ee 0x20467648bd917a 0x222245ec8bd0eba 0x22e420382ff0606))) (q (q (w 0x9dc04080fd10d6 0x1e243ee88550eba 0x119446e87fb1082 0x268445e846908ce) (w 0x22260c0843d17f6 0x2c7c30a80c502a1 0x1d4c33a807d138e 0x12f425984090fd2)) (q (w 0x16ec26e84f9084e 0x235c43786a30b7a 0x198c3338bb510ae 0x2c5c18383610cbe) (w 0x9c40ad833f152a 0x1374250883080fb 0x235c35189c7163e 0xd8432f866710ae)))) (q (q (q (w 0x1f7c3dc875f060e 0x52c07d892e884f 0x5ec0be8311029a 0xd3c334889706c2) (w 0x137466d86a706a6 0x109a250c0810966 0x75a03ec27100fa 0xd844e383031552)) (q (w 0xd4c1a78669112e 0x12cc26e88e70d4e 0x1d74676807f105e 0x1e243ee88550f6e) (w 0x9c403e87fb1082 0x7040c088891806 0xd241158c1480fb 0x50407582f71896))) (q (q (w 0x2f4a03fc17b02fa 0x16142c381f91742 0x102c259882b0ef2 0x1fc42b869d09ba) (w 0x96a03fc90909e2 0xd2417c822703ce 0x5ec0be814101d6 0x16da12dc603112e)) (q (w 0x20ac2c3851b0bb6 0x1b4426e840b0966 0x268413b825b0d4e 0x13c4610488980fe) (w 0x2e862e7877892e7 0x2684278826d03f2 0x2ce4444807b0102 0x2c5c484843d09ae))))))))) (q (q (q (q (q (q (q (q (w 0x268413b825a9113 0x7e434d407f80fe 0x2043ce84f104da 0x1374353807f00f6) (w 0x242426b882f0966 0x10f444487dd0eba 0x3c0fc8ae480ff 0x22261198a2a8f3b)) (q (w 0x1e763ce8bb5918a 0x20c425785d3059d 0x10241e985870a36 0x1b4426e840b109e) (w 0x20413b825b0d4e 0x21543af879d1342 0x1fc3ff88430fbe 0x22245d0407f9212))) (q (q (w 0x186c5da861b1212 0x309466e42cf9212 0x2a9c1888a168f3b 0x215c32f836106be) (w 0x1e743bc80510e8a 0x1ddc4178c9504ba 0x9c448488270fd2 0x9241a447458966)) (q (w 0x1d1250bc2a30f3b 0x96c35384dd0812 0x2ce44d082710102 0x33823a2c07f059e) (w 0x3ac2084aa7984a 0x84c51a82f910a6 0x2a9c4628155142e 0x20412d86931062)))) (q (q (q (w 0x9c448487450ebe 0x1fe03f82cf1342 0x2cda167c5cd0fb5 0x11a4673407f80fe) (w 0x1d16601807e8823 0x1f6e0c081c100fa 0x16ec1ae85e309b9 0x21bc32f869d0bc7)) (q (w 0x178a5d0c61f10ae 0x231c351865f0d96 0x2fb463545e38ca2 0x28341734bb594de) (w 0x3f45e9c9c7141b 0xc1c5d085e30dc2 0x1bb438281810dd2 0x173c37b4bed88d2))) (q (q (w 0x1f6c601c70517f7 0x308646c8c6a8fb7 0x1f45f6cbed0e05 0x8ac04e8b4680fb) (w 0x13c4525826904da 0x2d1e176834689e3 0x100462b4c4b89e2 0x312c5a382690456)) (q (w 0x8ac0f28aec968f 0x1ec278826b03f2 0x5540a9817b09ae 0xbf45d08b470282) (w 0x2a5c143884a89e3 0xd2a576ca4b12ea 0xbb40fc82651186 0x102c2d184b315da))))) (q (q (q (q (w 0x21bc35185bb09ba 0x9c41b086630cce 0x2d322d1c2fd067e 0x13c60c085a309e2) (w 0x1a8c2dd85db09b9 0xd84331866710de 0x60427889a104ee 0x321a278c1c105fa)) (q (w 0x176e59f85a38456 0x3400981cd05f5 0x2bb660a81e5002e 0x176c143840b109d) (w 0x213c50b85868bb7 0x16f420581410a36 0x198c42b886f02f6 0x9dc04083610cbe))) (q (q (w 0x1d7c57685db1342 0x60421e846909e2 0x27426b44f185fa 0x8ac3de81f904de) (w 0xd2412581728bb7 0x5ec50bc1410f7b 0x2041b0865f10ae 0x30042ed89a104ee)) (q (w 0x10f427887fd0eba 0x2d1e0e082fd0302 0x22242ed800f0ed5 0x33bc3e845db989a) (w 0x2043de814102f6 0x2d4423485db1342 0x2d1c3a587df0fba 0x48c0c0843d0382)))) (q (q (q (w 0x1f418c83230256 0x1d9203ecc030fb6 0x9ac56b82670122 0x1c8a133c28b046a) (w 0xc1c5d089c71372 0x11a455a814104ce 0x13740af835c84cf 0x1804351865f138e)) (q (w 0x8920afc651118e 0x187c0f3886f129e 0xc1c0af8bb518d6 0x99c3dc87430ebe) (w 0x99e234828b0086 0xc1c5d085e317a5 0x11a45a78aaf01fa 0x26604c84d68bb7))) (q (q (w 0x1f6e142822b04d6 0x9124a7c2b51539 0x5e40b080fb01ee 0x1ed44a7814102f6) (w 0x1a9c44b86190b9a 0x13041aa8a9909ba 0x1d8c3d187290e8e 0x11a418383110f5e)) (q (w 0x2a143da4245858a 0x18663948355129e 0x31ac03d81e71135 0x178c5d0861914de) (w 0x1c8c3948a0908d2 0x176c1228ba11372 0x916234843d0fb6 0x15ec1388587109d)))))) (q (q (q (q (q (w 0x197c2de83610a36 0x5e430f885710de 0x18660a488308bb7 0x1d7c18380fd0bb6) (w 0x9143edc7b90e86 0x2512122c46904ce 0x1a9c44b8a6f00f6 0x1edc54c84dd04e2)) (q (w 0x20ba133c8550982 0x2644a2494f8daa 0x10145394945887a 0x13ec36b85e50b9a) (w 0xa4c1af884d0cc2 0x13ee3c487fb04e2 0xbfc27d894500f9 0xd5426087b70606))) (q (q (w 0x99c232846710aa 0x6ac12287410eba 0x253a133c18100fa 0x99c4c6865f10ae) (w 0x21543a087b70eba 0x1f40d58181048a 0x225c36a87d0848b 0x11a426084dd0d4e)) (q (w 0x1f7c3ee872b0f42 0x184c0a842678e96 0x30c2e784fb8be2 0x1cb439281eb010e) (w 0x31ac173817d02f2 0x3f45d085e31372 0x178e2348a95060e 0x1d1c39183071371)))) (q (q (q (w 0x11a43ed84690bc6 0x50c66445e3867e 0x2ab444b8a6f138e 0x26e426e82ff0d4e) (w 0x1692309c4c11532 0x1b1c1ea85e50b9a 0xbfc55685fb0cde 0x26342d2c2730606)) (q (w 0x215c36b865f06be 0x119c232894f0c3a 0x1d7426083550c26 0x1e2442a87410f6e) (w 0x26842f187fb1082 0x6ac0c08267048a 0x173c39a424580fa 0x28d4032867084cf))) (q (q (w 0xaec5b68a968d8f 0x9aa3edca4f068e 0x3ac03d82f70682 0x25160a0817902f6) (w 0x1f6c4a2897309ad 0x225c2e686c703de 0x2a6426e82710d4e 0x186c48482670982)) (q (w 0xa1460a83448d8f 0x244137826b03de 0x11a436388c50466 0x1b1e30d8909087a) (w 0x215c3edc0eb140d 0x305432f82f70696 0x7bc138828506be 0x8cc048826f04d6))))) (q (q (q (q (w 0x1d043ae869b06aa 0x242430d86c710aa 0x5f445182628c37 0x19c2451c2270d8f) (w 0x30524a2c90312f2 0xaec425894513fa 0x2ab24a2c3471212 0x1e1441f87f70bee)) (q (w 0x3ac07b82f70576 0x5ec0bc80870116 0x17344a281411672 0x9e418786a7112e) (w 0x2a644dc84dd04e2 0x186c4d082670982 0x9341a4461b88d2 0x30524a2c5850fef))) (q (q (w 0x25e446289031462 0x25ce30d8909068e 0xbdc503c2bb19c5 0x1a9c44b817901d6) (w 0x25cc0a084b709ba 0x186e234861b0ebe 0x33a2428c5cd10a1 0x186e0d581810c36)) (q (w 0xd1a167c2bb059d 0x225c16782f70fb6 0x130423484dd0d4e 0x1d2c3ee87df0e56) (w 0x6ac0c082450c36 0x17742dd424580fa 0x1a7c334886f06ba 0x1372167c2fd0d4e)))) (q (q (q (w 0x11a4167861b896e 0x28342ed42cf962e 0x11a417e80fd02be 0x1e7a3edc7430fbe) (w 0x1ec0eb8cc91252 0x16f41a68271041a 0x21bc1ae836102f6 0x1a9c34f8669112e)) (q (w 0x8f43c688430ffe 0x5042ed80f70c36 0xc8c18c8aed1462 0x1d0c3af87db0f72) (w 0xbf423482cf0fbe 0xb3e4a787b6841b 0x3dc1eb80531259 0x5e40bd816101f6))) (q (q (w 0x214415d83470282 0x119442b8617059e 0x26e432f866108ce 0x1d744c684c106aa) (w 0x1e243ee88550e82 0x48c10687fb1082 0x1f40d5824505fa 0x20448240538302)) (q (w 0x5ea07bc27700fb 0x14c585416190b2 0x54430a868880a7 0x542106c0c5082a) (w 0x75c30a8003000a 0x12e425e825d0cea 0xdc422240038966 0x8d44d0415186de))))))) (q (q (q (q (q (q (w 0x96413689a0848b 0x966138807b03ce 0xb3e0e480c30c8d 0x26843c8827710c5) (w 0xdc611386e9046a 0x9141ebc0810ded 0xdc42e78a6f0983 0x8d413b89a086e3)) (q (w 0x2ab412245db8df6 0x19543438415000a 0x12f425c83b304ba 0x54426e8b1f0886) (w 0x176c1ae82ff01fa 0xf5435e400586be 0x9162f282470af2 0x141348baf0f35))) (q (q (w 0xd7c13885cd0b9e 0x14bc475879a800b 0x9c400284630b96 0x1a74175835f03ce) (w 0x215c2fe868d0cbe 0x2682002c0fd0c3e 0x29bc03d83d7129a 0xaa408a800506e2)) (q (w 0x2a5451880058b9e 0xad44164247868e 0x14bc2be882a86e3 0xd6c23185cb0a36) (w 0x1b0434e82e709ba 0x187c31088570bfa 0x1eac07e8a6f07ab 0x15e66668a6e897b)))) (q (q (q (w 0x130425e82310229 0x91c2f085df0692 0xaa42e785cd06e2 0x2745cb4371868e) (w 0x6ac0c083708bb7 0x9dc130437180a6 0x8d441489a103da 0x329c1a284f30982)) (q (w 0x177c1ea46158dee 0x3f400680050bc2 0x2682002c2a90b9e 0xf5613882771406) (w 0x119c23284070ce9 0xd7c2f084dd0c2f 0xbfc11e85fb07aa 0xbac17380050412))) (q (q (w 0x20b430a82a90682 0x230c37b88270eee 0x10f446085cf0b9a 0x18fc2fe8153067e) (w 0x215c34e865f0c42 0x271c30f868d02a2 0x3252002c0fd0282 0xd8230dc4dd0812)) (q (w 0x185213fc30304fe 0x173c2e6882d056a 0x271c310863f000a 0x5040d58181087a) (w 0x14c1b88a9502a6 0x268c4e340059672 0x244c4d0437181fa 0x3442b822b0cbe))))) (q (q (q (q (w 0x24743d58779138e 0x173c3d586f706e2 0x6040a0815502a6 0x5cc12581148c2b) (w 0x2ce430a83470692 0xbf419683350256 0x160d58053000a 0x2ff2095c62b06ad)) (q (w 0x17242e585930a5e 0x18ae24f897c8c2b 0x45430a846309ba 0x8f42e98853056a) (w 0xf5417f835f0256 0xcfc154834106e2 0x3c07e878d1086 0x215c32f827f0d3a))) (q (q (w 0xf563dc8141138e 0x8d44d082770f25 0x18fc1ea8345044e 0x1ee40a089c70c42) (w 0x9f4164812a87ab 0xbf41b8836106ba 0x215c32f827f07aa 0x54c4e388c51062)) (q (w 0x60419f814102aa 0x1c143c6884302b6 0x9f63dc875f0356 0x9fe13b80810af1) (w 0x89c1eac2351342 0x6ac38281810692 0x1413e87b90ebe 0xaec66e400580a6)))) (q (q (q (w 0x173c461427d8b9e 0xcfc13e82f7020a 0x26c4cd427d864e 0x8643de8c148af3) (w 0x171c092812d05f2 0x32096c3270b92 0x5ca30ac9030f7a 0x74402fc34900be)) (q (w 0x30bc1c280e50c2a 0xc9c48482af025a 0x14029827d068e 0x2314553883084fb) (w 0x191e193890902aa 0x2312330c0811171 0x30bc072861500be 0xc9c48482af025a))) (q (q (w 0x1413e8647068e 0x16a4066400580a6 0x152a02fc5c90276 0x35c0ab412d8aba) (w 0x17f466089a084fb 0x2a8c30f8abb1052 0x173c3d580fd138e 0xb0c00482a90302)) (q (w 0x326c2858c328c2b 0x4c44d283f30162 0xb642e485c70932 0x1ac02e84d70c2a) (w 0x9f4004801500c6 0x50421e834101ae 0x17602980050382 0x184c02184630275)))))) (q (q (q (q (q (w 0x8d411889a1002e 0x1eac41387770fd2 0x34406585cf0e6a 0x24f2098c06902ae) (w 0xa7c5d7427d872a 0x4c609883448933 0x337c52e80d91571 0x142e21e89970b92)) (q (w 0x55c06c8a5d19bd 0x1692285c50b00d2 0x142c09845a588ca 0x704029818100ba) (w 0xf444ca405d800a 0xefc0f58445071a 0x18c41f989a1071e 0x5402880630b52))) (q (q (w 0x306c0ab82c303ce 0xd0406b82d905d6 0x10c09d41318552 0x55c3c780d10196) (w 0x16ac1a280690462 0x172c0988ce10b92 0x137423184670b92 0x10f425b84d71062)) (q (w 0x17f407e878d1086 0x215c34e861f0d1a 0x4c60a087b9138e 0x14642df803500bd) (w 0x4c202fc5930a26 0x704029818100ba 0x2634133405d800a 0x2a544e388570cbe)))) (q (q (q (w 0x2ea4424450b8282 0x268413c81ed109e 0x9c41a2822b049a 0x17f432f8c6b06c2) (w 0xdc430f88570552 0x142c3dc878f138e 0x17417e832d066a 0x140a080530302)) (q (w 0x9141af405d967a 0x173c39a882706aa 0x119c23285c90b42 0x1a740a884dd08c6) (w 0x215c36b868d0cbe 0x3f44e3861d0c3e 0x118c4e74245896e 0x16ac52e85c9081a))) (q (q (w 0x14cc1e8838c8a17 0x17242e586550b52 0x184c231846708ca 0x4541a482351342) (w 0x17ac2fb81d7047a 0x3c00e830305fe 0x5140a187791296 0x1ddc3f4897906aa)) (q (w 0xafc2e78735104e 0x3f428583470552 0x7666f8245096e 0x14c002805d0302) (w 0x16542cb87e2848b 0x9161228a948bd7 0x17de1a38a310229 0x14c122832d066a))))) (q (q (q (q (w 0xdc2122cb3900ba 0x7b442446158c32 0x8d402f86199342 0x23141a481e7007a) (w 0xaa415f85c905d6 0x13741a3897908c6 0x215c42985fd0d3a 0x1d0c36a85d30c3e)) (q (w 0x25fc537405f81fa 0x12dc02f88308c8f 0xd1c154861480bf 0x6040e0805f05fa) (w 0x17412287b90e86 0x9143af8053000a 0x91603489a880bb 0xc9c4848157105a))) (q (q (w 0x20b230ac5cd0b9e 0x173c2e6861513f2 0x41403488c48c2b 0xc9c48482f7068a) (w 0x1a2630a8a070c2a 0x338a35ec2310259 0x17430a868913f2 0x142a002c053000a)) (q (w 0x1459b4053865a 0x17604e826e800b 0x198230ac5fd1955 0x14585466184ee) (w 0x18c430a861e800b 0x50406b815702f2 0x306408a46158552 0x164c2894689856a)))) (q (q (q (w 0x213c42488f51936 0x1e4e5e789468a27 0x20bc1eb84690c8d 0x11a44bf86d48c8f) (w 0x137443f8ad88f7b 0x237439487910f56 0x1f6e23487028f23 0x20c242cc29d175d)) (q (w 0x21543a187b90f7a 0x20a452c882a8f7b 0x13740f6840b08c6 0x215c2fe869d05d6) (w 0x26840408a6f0c3e 0x1f9c344487f81fa 0x1eac37b882d10fe 0xaa419985cf0b9a))) (q (q (w 0x26845cd81148d13 0x17240f6852f0b26 0x79c23185131492 0x102c17584dd109e) (w 0x215c15a85fd0d3a 0x174c36a88530c3e 0x1ee4382883101fa 0xccc25b86890e86)) (q (w 0x72c64845138552 0x2964355851b1052 0x1194415866f1492 0x102c203840908c6) (w 0x215c357869d09ba 0x26841eb8a6f0c3e 0x20b43f488270dee 0x1a2611a834487af)))))))) (q (q (q (q (q (q (q (w 0x173c2e687ab07ae 0x213a1ebc1b70302 0x142c205878f10b2 0x20c407e85d310a6) (w 0x12dc1eb87b90e0a 0x6b40db851311c6 0x27c21ebc3330302 0x144e53789c70982)) (q (w 0xd221ebc3d71679 0x3f44d082350c2a 0x6042e787ab0c8e 0x144c234897e8c2b) (w 0x173c30a882f0f56 0x2cf40c084b70f7a 0xf5e0db81ad07ae 0x4a289c79d06cd))) (q (q (w 0x33ac1eb4615973e 0x1734338482d800a 0x188c10c8615118a 0x4940828a4913ee) (w 0x20b417b82f511c6 0x141eb831f1212 0x13740a089b6905b 0x20bc3bc846912ee)) (q (w 0x3ac25b8ce50b9e 0x260243fcceb05ee 0x20c423489298292 0x12dc43f874310aa) (w 0x33ac17b80eb020a 0x24240d68181105a 0x20b600283d7063e 0x2a823c9c2af0f25)))) (q (q (q (w 0xbdc1a38345020a 0x1d3437083670f26 0xc7c48481b7105a 0x26c2002c00507ae) (w 0x98c28483c9044e 0xf260f6839518d2 0x12f2002c0051615 0xaa408a82470bbe)) (q (w 0x3392123c5cf0982 0x8c412383d7856a 0xf543824247895a 0x60459b82470f72) (w 0x7040b28349044e 0x9645374247800a 0xf56203892c84b3 0x3f423483070c95))) (q (q (w 0x12f63ef87b910aa 0x192e26e8469105d 0x237411a88bd1341 0x192c353889714de) (w 0xd2421e85cf0982 0x91c25e81c102ca 0x60400284ad0552 0x132a123c24717da)) (q (w 0x1412384bd8356 0x5941a34247967a 0x91c416c4cb0983 0x16143cd4247800a) (w 0x9c408a822b049a 0xb9c463865f06c2 0x2aba43fc2a901fa 0x5941a4887f0462))))) (q (q (q (q (w 0x140c081c1166e 0x91c19a832d05fa 0x144168005097a 0x137404087da897b) (w 0x194413686a31342 0x3f459d82e700f6 0x2d6c54f83608fb7 0x22f435389a10cd2)) (q (w 0x1e8437488dd09ba 0x60421e81ab0fb6 0xaa417e8005095a 0xce4110821b16be) (w 0x132c12384bd05aa 0x21bc4a94339800a 0x1374353869f0cd2 0xcd410d875d08d2))) (q (q (w 0xd243708749169e 0x12b40c081ab02ca 0x1d1c265874b0ebe 0x91c41682d50672) (w 0x10dc6174247800a 0x8641188c148673 0x17242e3812505f2 0xd241238339064e)) (q (w 0x1fa092c00502ca 0x1fc5fd433988d2 0x10440d582470302 0x1c1419c885480ff) (w 0x6ac123818100fe 0xce615d885080ff 0x13c426e87011121 0x12b40c0833908d2)))) (q (q (q (w 0xbf400281ab055e 0xaec03f83230246 0x2d4219cc247024a 0xd2415783390462) (w 0x1fc191800502ca 0x215219cc247024a 0xce43ef870509e2 0x49403f81230646)) (q (w 0x132c12382af0356 0x1fe002882d000a 0x1fc091c1ad0995 0x9fc3cc407f800a) (w 0xd2437c8227046a 0x1f4c0c081ab02ca 0x496002807f0eaa 0x49609284cb0009))) (q (q (w 0x20ec09288370f59 0x48c002882d00fe 0x12cc5c34005800a 0xf0424d407f89ba) (w 0x8ac142826a8247 0x213c1ff8812824b 0x9fe5f08746848f 0xce649a8a9b0e19)) (q (w 0x104649a89570e1d 0x1c2225ec77709f5 0x13c621e871501e6 0x1c0638b85cf0e41) (w 0x13ea3ccc5cf0e2d 0x173c5c140c5818a 0x20b6047817c8fb7 0x7bc136483781e2)))))) (q (q (q (q (q (w 0x4c62748518516 0x174c3da487f83ca 0x22462e9873e8f6b 0x22f636a84b512fd) (w 0x55a46ec97b1825 0x298a49ac0170026 0x1249ec54706ee 0x174c42549478bce)) (q (w 0x174c5168670929b 0x253e47286c88ce3 0x20544a9c5cf1045 0x25ce4a384d512af) (w 0x97a4bcc94712ad 0x25fe095863f0482 0xc44187835103ad 0x11a445e430f86be))) (q (q (w 0x96c17e8912932b 0xd8212dc2770cd2 0x179c334889704b2 0x16f41c78a7484b3) (w 0x96434986d10886 0x31ac0f381ed1052 0x3f4234830702be 0x20bc3d587d10e6a)) (q (w 0x2bb20afc5e70ea6 0x96617b83230632 0xf52494c4b51251 0x13740a6846f08e6) (w 0x3d442b86a302f6 0x320432f866701f2 0x98a1eac0811282 0xa7c2c149419162)))) (q (q (q (w 0x15224cbc5e70a5e 0x268e2f38c1310fe 0x9244d2c5851285 0x174c40749b18692) (w 0x1c0c18386e8901f 0x273e0e682f4936f 0x31da4f8c00d0026 0x135a503c327020a)) (q (w 0x203c4024a09887a 0x9242af8536901f 0x16542c883450a32 0xac22e842f0b5e) (w 0xf14025800f0052 0x77c0f185e70276 0x135c24585c9116e 0x41c5b8877a8057))) (q (q (w 0x54c0b184d70056 0x22e2015c1c102aa 0x2cac62a416386aa 0xb0c2c9854e878b) (w 0x179c1a28ad71836 0x17240f181ab0462 0x25cc01584d70916 0x213c259882a8057)) (q (w 0x1c1425986f68587 0x16be2f389a4885f 0xd24124824d1616 0x3324d2c02b12e6) (w 0x299c5944a0d8876 0x135c58585e7078a 0x29d656d858494e7 0xac4d287f714e5))))) (q (q (q (q (w 0x10842af402b92e6 0xfec3b6800f0cea 0x1bec382801b07fa 0x9c413a86ef0dc6) (w 0x197c1b0891306ba 0x5ec5d544218bce 0x250c5ae842110ae 0x2140a0815502a6)) (q (w 0x1fdc4d844219342 0x10ba210c5e70842 0x10841e2455f8802 0x25cc0c08b0b09ae) (w 0x10860e0802b05fa 0x50440e87f714e9 0x197c42b817b07fe 0x1d44399808f131a))) (q (q (w 0x179c3e788031046 0x23c59e46e383c6 0x1cf41aa884e8ddf 0x207603181568df7) (w 0x94c56b80b18162 0x9c437d8585049a 0x197c1ae88a106c2 0x5ec59e49a58bce)) (q (w 0x5044d289b190ae 0x1bea4d2c6ef166e 0xd7445083611266 0x20aa37dc5e70cbe) (w 0x299a499c73d0292 0x5ea533c7f70bce 0x299c3ac8a739266 0x1bbc37d885707fe)))) (q (q (q (w 0x1b8c1e289a50fee 0x2c52377c1811342 0xf144d286ef14ce 0x1b8e4d081810dc6) (w 0x23a404781611319 0x1d543e988070e6e 0x10840d586e31076 0x60401582fd025e)) (q (w 0xae4d0894712e6 0x135c1e287db17d1 0x9820b0c973025f 0x180c44b891305c2) (w 0x2c2a170c2770cd2 0xebc22e416182c2 0x2c08180d90843 0x4541a346e382ae))) (q (q (w 0x185437186bb0ddf 0x2ca4297852d0a46 0x185624588b70b92 0xcd4371c9350ddd) (w 0x135c1e28615065a 0x5840d58b0b0c2b 0xf52015c9730056 0x1bcc2598161860e)) (q (w 0x20443f0876f1012 0x204c3a787a70f9a 0x58438243d598aa 0x1e3442a88310f72) (w 0x2cf43ed87ff1086 0x2c2c1ea8b5d0abe 0x24b21eac1811952 0x50c0a280f907f6))))))) (q (q (q (q (q (q (w 0x11cc42b817b02fa 0x26344dc865f08de 0x1e94399808f0abf 0x1ea441187511042) (w 0x20643b987cf1006 0xc1c2af46ef8fca 0x209c3bb87e90e6a 0x2a5404785cf105e)) (q (w 0xd341fd8aa48abf 0x137413982750df7 0x1a741b08cd907fa 0xc1c56c88570cbe) (w 0x215441887b90e86 0x157c3ff88430f1a 0xf1459b8b3d011e 0x2c2c2afc6ef096e))) (q (q (w 0x60401583d50356 0xae4d0894712e6 0x197a1eac8270985 0x253441544c38c0a) (w 0x130e26183608c0b 0x137460f83fb196d 0x215c351817b07fa 0x19d2377c65f0cce)) (q (w 0x137225dc4bf0976 0x9d41ae83fd0df6 0x130c32f869d04e6 0x5ec25a830710ae) (w 0x20ac3c0883d109a 0x1cf43d987f31266 0x21ec56c44bf811e 0x13f427c88270b72)))) (q (q (q (w 0x98c32688aa89fb 0x1ea60e381c50df7 0x13741fd846f0ca9 0x1cd40a684a315a2) (w 0xff439687390e4a 0x17e425d86ee8f9f 0x2b640a287770fd2 0x2fc07c87cf09fa)) (q (w 0x1a8c0bd817d07fa 0xd7432f866710ae 0x107c22e44fd860e 0xfec337441f8a1a) (w 0x98a286c46f08e6 0x22c411386ef83ce 0x42415d89a912ea 0x2cf404787cf99ca))) (q (q (w 0x305412c47db878a 0x25cc0c087da84b3 0xae01589791342 0x1f6e41285d70f85) (w 0x1f862eb85d11061 0xae01587f3917e 0x141a426c5d70ded 0x179c1e4450798b6)) (q (w 0x1a0431f861f0d5e 0xf260478a6f0c42 0x20bc37b83071901 0x1eec2eb87d090f7) (w 0x22ae23286748f77 0xd341a882090c51 0x199c1af836104c2 0x9dc25046298c82))))) (q (q (q (q (w 0x87c15144a188d2 0x3ac44084dc8547 0x79c2fd82f90976 0xd341a882fd0622) (w 0xc461af836104c2 0x1a1c337836f0181 0xbe2060c5f3155a 0x9841b081e705fa)) (q (w 0x188442b863f0cbe 0x220647281d28ccf 0x22c615d8c25194e 0x101c20488ab0c35) (w 0x209c3f485fb0256 0x197c1af869d102a 0x4aa30dc19510ae 0x186c2e788ab9086))) (q (q (w 0x7141048241059a 0x98412f891306be 0x188442b863f0cbe 0x20413b815b032a) (w 0x205407e87aa8413 0x7542e783568c37 0x65426182cd062a 0x227c4314315867e)) (q (w 0x2aa432b865b062a 0x3f407d87630f46 0x254c0a0815b032a 0x186c0bd82770b66) (w 0x46419f820902fa 0x130a104c081032a 0x173c382431585fa 0x26841048c0286af)))) (q (q (q (w 0x199c5368a308413 0x1de4082c105140e 0xc9c4848195145a 0x290232bc08104ee) (w 0x196e0408277032a 0x24240ca81050ce1 0x2044588657064e 0x300c193890904ee)) (q (w 0x21ea082c9a10412 0x8260ca87ab0c36 0x65442a8469084d 0x130a213c5cf04ee) (w 0x9dc04084270f4a 0xd5e1048357032a 0xc540ca85e70e89 0xd5c0408277032a))) (q (q (w 0x242445843159342 0x207c26182fd084f 0x20418a88150ba6 0x26841ab819504ee) (w 0xd5e636800c862b 0x41608283151805 0x197c394885715b1 0x654640891301fa)) (q (w 0x58c41843158102 0x58e0ca87350c36 0x12ec337846509b9 0x17ec0eb84070812) (w 0x1a9c1a683510606 0x186c17086611902 0x1ddc3f487350f56 0x75e0408195104e)))))) (q (q (q (q (q (w 0x104c1be83990889 0x18cc31785f10c4e 0x2b5c0ab80510452 0x97c11382410692) (w 0x7b40f5863f02a2 0x24143108693038a 0xb8418182ff0cc2 0xcfc0ca80fd14de)) (q (w 0x2b62028c08104ee 0x1ca40f5c6290c02 0x1440ca87af0ec6 0x9dc04081d7062a) (w 0x16cc08289a10232 0xd5441140519806 0x2b6442b865f06be 0x205439982770102))) (q (q (w 0x6544d080510dea 0x12d43c84051820a 0x17ec30b41d78e52 0x1e243a08351117a) (w 0xbfc33087fb1082 0xc5407e83070606 0x12d40b042e1832a 0x20643b988210e66)) (q (w 0x5860ca82e10fca 0x1bd438189950dbd 0x14410481d702c2 0x14608281951342) (w 0x181c204820f0075 0x51407d85ef0152 0x5f4261814302ba 0x196c304860102f6)))) (q (q (q (w 0x1ddc3f487350c52 0xb7c0ca8119104e 0x16cc4d0808104ee 0x20fc0f5403b864e) (w 0x22c42e987850e7e 0x9dc16f81190076 0x16cc0ca89a10102 0x1cca01dc3271212)) (q (w 0x20643b9881503d6 0xb7c08c85b30076 0x6544d0808104ee 0x18fc32f83108077) (w 0x12ec535862110ae 0x20bc32584690812 0x209c3bb87e90e6a 0x26840408277032a))) (q (q (w 0x1d0425087428153 0x65439687390e4a 0x1e2431440fb9342 0x137430084691082) (w 0x2a407d84b515b2 0x1a9c13b82df0232 0x6544d0808104b6 0x19bc18789128153)) (q (w 0x11cc23784070cbe 0x12d456c84dd10ae 0x1dcc40a88210e66 0xec05487e51032) (w 0x9dc040825b0d4e 0x14460181951342 0x29842e5403b820a 0xdec29f878f0922))))) (q (q (q (q (w 0x317c2c0855b0ab2 0x213c47a88490932 0xdd428840518bce 0xd4c02b40a986f6) (w 0x1ad4334860306be 0x1aac31a81cb0a0a 0x119c13c8c9301f7 0x232c635410588ca)) (q (w 0x2cba0aec1951142 0x137447386a10bbe 0xbf42e5851b020a 0x65413c85cd02ba) (w 0x1de2082c1ed067e 0xf441c6800f002a 0x209c664866f0172 0x1ad205cc7e90eee))) (q (q (w 0x2ab428282ff18fe 0x2e435580fb0396 0x65466f85cd0b52 0x119c0f68777104e) (w 0x31458f40b988ca 0x1a7444b88d7138e 0x2e2062c4dd0d4e 0x172c2e4851b0a5a)) (q (w 0x5042fb40b99056 0x31ac3288601138e 0x126405c82fd065a 0x179c0f681051056) (w 0x1fa4413833f032a 0x1dc2ae82a48173 0x29142d4838d127a 0x179c51784f30fc6)))) (q (q (w 0x15dc0b0ccdf020b 0x304a0ebc8291062 0x26442e58299065a 0x75c4158c5f0a46) (w 0x179c05c88291502 0x22c04380c500f6 0x1ddc3f487ab1342 0x20c40ca833f02b6)) (w 0x22c04380c508c6 0x56c19f81951342 0x75e3d587e90eee 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1393932703973708212999927379366507891405324315),(2,71939351412820989820739671),(3,14794586003383372562438),(6,98967590600839),(9,98967590600843),(11,98967590600851),(13,657604719695413264),(14,22747117168986197959538942429546091448040083947551),(19,60452784991338113027678348),(21,8265145753303577272473),(29,2497987029667466841893979108822399775045853215),(31,65289410570967669760229511),(35,7822338328240803946633),(38,1049431082355728518),(40,41376744809191708104316291544811176038),(41,41377150457383478131254385018067484694),(43,91284893901607603404111910),(46,8781582520427289559175),(47,1526543671909052190213362858974452081034459673031243726879),(50,1071953480082833547),(51,130857051480203),(56,6383294111765882896523),(62,14508844000472858901004305),(63,106393072747649021350510609),(66,113259361722383),(76,8265145765398272155791),(79,71939277553793149130899590),(81,113261375783055),(82,117659959230615),(84,130857454854339),(88,53198492145332897390362760),(89,6494033124652764766350),(92,839220087742112540760051543368419414077867280108635255637997691068431),(96,255925197017516183474325656392508998290675364243300386),(98,72592421954469943005174923240525698369972088825004038),(102,116560246309013),(112,8117409665079062012051),(116,534854176828936409132123234440),(123,19646778733835032893505553),(125,549917076444122913744027468063673285918752),(130,186346119972562996111160631259241655036272385478238350),(137,1071986468854546636),(138,98968060395688),(145,8597191663976556691608),(146,8781492448434943303822),(149,2515266397298923014271456770277404),(150,1071969424813433002),(151,1008928925903093857),(152,1526533195773971949972383774129915231346950915562085285919),(167,85765866643483),(168,188022327369750),(174,2292152471876795027258955473928223),(175,41210591322097993348722099939537444896),(176,186345845840641751478973953805795594315599167632818301),(177,4340886312507443387825316335706126),(187,12654610566797003505678),(207,702614870398582801),(212,123158188392481),(229,23757471843),(230,873790146729820294),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(235,839220087290191891168228617787947169741122379242552624973311836938255),(236,873791246241448070),(237,873793445264703622),(238,873797843311214726),(242,107214464712872),(256,71939609680754869359984774),(257,1035927981531660455),(258,1035923583082487942),(259,1035927981128999046),(262,282277532887434866873424109578),(276,1342104577746755594),(285,837765199746654346),(290,1094477526070419595),(291,131955220775009),(300,6899906536868456636566),(302,122408351372412926619615298),(307,10470006812),(318,108202661326189092844003375),(319,927841582420713487),(337,8597047526795563597968),(338,594269253716565678909459382412),(342,11289920815357093109778),(352,837769598330101906),(353,131948912320605),(359,282270278373146871828672757766),(376,4706091024657837519533771406647470),(412,1116992773347090489),(427,8965959893570555281543),(440,26296202859679909463449626),(441,80273610948709),(447,14499591248083033849922),(461,12027736550504451858438),(464,932356187030143111),(470,963883583378350214),(471,1035941177416278150),(472,8486502190685307379906),(475,891425031574052344718489354278),(478,133606166700233),(482,122609976590414),(484,552152390571223962742006480927),(487,113263389532298),(490,307037240588872625725987373084),(491,12550840499),(493,130857051988138),(504,122059683897542),(505,113813011087502),(506,9150548930945954291766),(507,122059683381387),(520,1116998270905163831),(522,12470512453668838203410),(526,117661972979858),(527,4908920073965447274378494494294162),(528,569517707998579937309006938246),(531,8966081492959786098841),(535,79171347521552),(543,106114617417873),(560,5030592245946530158944270576828599),(573,4665511348960878666577369881968834),(576,1013429227600052418),(583,1013429226861772953),(584,1121515617918664857),(585,1121520016837673154),(588,1121528814339694737),(603,15033663581),(606,222849156487340519047714390022),(607,2765619106764437556766772797587205550927773727),(608,995398333932773533),(609,463009221803552495414615990286),(613,15034196124),(614,8191322754810400415879),(632,819738700904062999),(634,16242229475),(635,80273610948638),(637,1825580289944514897476308764278790),(638,25922400329552147678393673348104314894),(643,31435871654537908059422734),(645,41377150457384385858636764117683404822),(646,122408203798460336674824258),(649,869297544769151130),(650,1085498367650767017),(655,2434149150677748454006948261855266),(656,13282196226605859799080),(658,8892398124748299206850),(681,16175055023),(682,1843407),(683,277331515718200797126260490274),(687,337597330892940364345771657343402009550880),(700,932341341543014539),(708,72845935015996678770720913),(721,71937986182620551457398957),(722,156329210782922658046323534126500896414882581244807974706989096994),(723,13724936101522781667380),(727,8707867618769321984097),(737,75264598406563314047271062),(749,8781690624410935222407),(753,39548326135854456952649891615110193184),(757,1121529912039489715),(758,8781650092014221738119),(759,14499438098204019736582),(761,117269494144196338226946082),(762,2312442300355490579888528234397714),(764,15089733908562725388294),(765,15089887040847405711394),(766,3449143),(767,31435871654542306642878486),(768,3514655),(769,3547439),(770,16242311280),(774,3449113),(775,3514649),(776,3547417),(777,11419096710951787217634185689855802423732439605277),(778,5050874655852081130267663991513185),(780,1035923580128780327),(781,963870381855465495),(785,9187573042176412975271),(786,106691061284777037918363670),(787,14647165183078376472610),(789,230284353616495751679690620950),(790,3187043),(792,1004405532986228875),(795,3350827),(796,12550750235),(799,3481903),(801,106114617548960),(802,963869287847886934),(803,41208988776503494136579753749348876319),(804,3055923),(806,2548015),(809,3547447),(810,14315123807345938333762),(812,106115221545129),(814,1035908187906162790),(820,3547457),(821,1085473625417711761),(822,282284484801265540388157456450),(825,1080944184179867760),(826,15052993570294320398402),(828,702641815480746012),(830,3383631),(832,3481935),(833,3514703),(835,3187027),(836,12550815919),(837,240188176272918695816242397215),(838,3449175),(840,3514711),(843,3416411),(844,1103480874954039442),(845,1116972981198831736),(849,3514721),(850,8523350641186648252554),(852,8781663602815117344928),(855,3449191),(856,132507124957233),(861,134702725243034),(862,1071969424813547693),(863,1085498366912733360),(864,3481969),(865,1085473625417785504),(866,106114214731921),(867,14206428078128464511811598),(868,842270997323333770),(870,36574286124867380446691360),(871,116011027546259),(873,1896081970556502072),(874,86441553801710807428620317),(875,3416445),(876,133605831188693),(877,26599578134303431016497166),(881,842272097908883612),(882,133605831123122),(883,8855301942176215605295),(887,1360178899841269774),(893,299601136580997818180438376462),(896,1245208),(901,684627416971264024),(906,963870386016215063),(915,15503966415),(932,95119232442398),(944,783706608773414958),(946,819735405792378934),(947,837768498281513018),(949,864771402066083904),(950,123617277192009961460531234),(952,927821796849270862),(954,869297544836251801),(956,80273610948698),(957,1008886590141939808),(958,9187573055923462873301),(959,14564352151),(961,1099011914909532372),(963,1013431975707648145),(965,299615645461891771489036132384),(967,98967590600828),(969,477901379198538342649263538193),(970,67102135172563114608607318),(972,10201571352),(973,1080959577744744497),(974,102816216883354),(980,36572404367797585227046926),(986,133053121519670),(989,12886425664),(990,5030488239032596337959546611040287),(999,532370740926977909681895497742),(1005,15033909344),(1008,59),(1009,1121530463943147702),(1011,106115221545133),(1015,12507189738243388162054),(1017,186),(1019,130304678666394),(1020,16175128798),(1031,16242032718),(1038,85772310036623),(1046,10551893420373096783894),(1051,86441406191725022686732313),(1059,9150620988537844391975),(1062,9664159760),(1064,8781474434036165386382),(1067,3383583),(1068,1121528814339891369),(1069,1445673074652561430),(1070,132504104575136),(1071,2941231),(1072,1071986468586119307),(1073,19647258394225192691040270),(1074,9150666047626010296409),(1075,1013423729169260689),(1076,2941215),(1077,19647110820264355939139598),(1078,12550815771),(1079,3449209),(1080,7121276478999942758446),(1081,1071975473000079495),(1082,133606233923782),(1083,977399330331181209),(1084,3383599),(1086,1697874653785276430),(1087,98967590625448),(1088,1022419931696873606),(1089,4464580488031405129753),(1090,8965991420966903046278),(1091,131951059804190),(1092,102816082534539),(1093,3481959),(1094,100617260703894),(1095,74962256325246109491986630),(1096,133051376689180),(1097,1071978770997665931),(1098,1071978770998075534),(1099,3547423),(1100,1071974922706886791),(1101,102816082608270),(1102,11142297321521979711530),(1104,11806425149669892284448),(1105,51683312953622706023219214),(1106,8539496118570289373311757392994342),(1107,134702725243055),(1108,8965991420966902775942),(1109,307027568001579955192768774172),(1110,136355885252793),(1111,1364608281359892494),(1113,10551974489564368805902),(1114,136904298954967),(1115,1121523864993988761),(1116,19647258394216945615552526),(1117,1445681871819423758),(1119,1523770),(1120,195),(1121,707150362641645626),(1122,80273610948732),(1123,3383607),(1124,309521583258879161472656015392),(1125,2629943),(1126,19647073926779507122053142),(1127,2810167),(1128,1292563883072208918),(1129,2810143),(1130,26599578080272879938953242),(1131,3383639),(1132,2547999),(1133,1292563332980850710),(1134,9187577551825501847724),(1135,9150593972441799458873),(1136,15973753047),(1137,869297544769192109),(1138,12550815883),(1139,29319845722916825407553568),(1140,1008892084880662555),(1141,1071959527463968934),(1142,122060220686486),(1143,129755929600175),(1144,133606502359210),(1145,15973753039),(1146,1121524408642306150),(1147,927847080649941007),(1148,1085494517078286505),(1149,123708011643033),(1150,1094506666350182602),(1151,26599578080260235488075790),(1152,130857387450534),(1153,100616656593031),(1154,14508844000472858901004302),(1155,102816619602090),(1156,842274297670213779),(1157,8892402621749917139120),(1158,1071986465096032395),(1159,113647919446372146884804664),(1160,113647919446372146884575288),(1161,11806208971939372072977),(1162,132507124637865),(1163,7084382987553988771984),(1164,79172421296218),(1165,1035927975893524519),(1166,12550750259),(1167,12549775403),(1168,7969898772231695442056),(1169,1080981567977562198),(1170,8781650092012610896007),(1171,102816753819802),(1172,29319808829410534100279318),(1173,16926990841658739207225358),(1175,2028404384168011861222355525255174),(1176,1693488165703065656),(1179,132504104665257),(1180,11142297321521912561678),(1181,13872496542762075086873),(1183,130857051578507),(1184,463043373625888188816462962702),(1185,131955220938849),(1186,8892402603055467831450),(1188,1116999922856960055),(1189,19647258430258388293386262),(1191,102816283852946),(1192,8006792248282808721548),(1194,837769598330101899),(1195,1753174),(1196,8892402627248079364297),(1197,8191327264457946112150),(1198,121510599155912),(1199,9150670558927857172680),(1200,1116998273120706712),(1201,121510196502728),(1202,13872496542762007986201),(1203,9187577558973267247304),(1204,1121515066820534441),(1205,1035929630799093894),(1206,69519986937908557633470598),(1207,8486326530506415587462),(1208,9150454355355659141272),(1210,1094477526070509718),(1211,1094477526070411403),(1213,136905573990569),(1214,26599578134303431016529942),(1215,4739077151358337520968251493794736331573919758),(1216,29319845722898681519357974),(1217,10551929440923711389721),(1218,1094498968359362743),(1219,1013431976714576017),(1220,134156727935186),(1221,16926990841650492131688462),(1222,11806479192865420607517),(1223,1121528814340202672),(1224,1121528813870375088),(1225,106115221397657),(1227,9187564045974891733137),(1228,5756068777307792465944),(1229,932341341543014542),(1230,1099011914909311159),(1231,1117026313418997970),(1232,1425454),(1233,1062972119686938792),(1235,589331096078066865362450088071),(1236,133603213631658),(1237,123709555335328),(1238,55616491349509745386070151),(1239,73451025236729929615917256),(1240,227051298832398),(1241,1818831),(1242,1013431976445812881),(1243,9150404794861318774800),(1244,37782510927659966457446429),(1245,67103352950441142543122578),(1246,828762948696940713),(1247,1950088878576943126),(1248,569519521424225367597751271618),(1249,74962440756647601322213550),(1250,8486331036855090659496),(1251,10551929453568162258970),(1252,2515308503280075497729613917339700),(1253,13208413754460270772294),(1254,13208891140419489685574),(1255,58639691477385238230941830),(1256,950360688727310483),(1257,1892574),(1258,9187550532427432263849),(1259,1121529913046130869),(1260,8781690634858376061063),(1261,1121530463808970968),(1262,9187577558973266985127),(1263,1121529911972389045),(1264,616563661100750440629039333570),(1265,1974494),(1266,1085498367919341741),(1267,11437373169657520209951),(1268,1117025214578606280),(1269,8966180596343327277250),(1270,123709823844559),(1271,136905372827879),(1272,480376352582748896381598236818),(1273,96718234826095207838384153),(1274,101167352135815),(1275,1121530462130938039),(1276,133603213631642),(1277,26599578134303431016529945),(1278,132507124498605),(1279,1080994767621038282),(1280,4464548965583463874585),(1281,71938244396500788295458962),(1282,123709823844567),(1284,123160269275223),(1285,12550619187),(1286,134702188167317),(1287,106115154288793),(1288,66498742309027761852973196),(1289,132504104468625),(1290,9187550532427432255689),(1291,8117409660680814100507),(1292,1085498367650832529),(1293,1117026313754542290),(1294,1121529913046163637),(1295,133606502359242),(1296,8523395679932775022793),(1297,9150679567226287751366),(1298,1071983720075436198),(1299,8523395679932774531207),(1300,11437526291494759243798),(1301,102815746990219),(1302,12550643851),(1303,131957368840379),(1304,12550774938),(1305,123709555400864),(1306,1094477526137757862),(1307,8191327264457543041159),(1308,136902151168176),(1309,71939646596776408078729384),(1310,9187564043776003088578),(1311,132506319446221),(1313,1121515618656944322),(1314,1121523315976560841),(1315,4665503921018448401885210709917890),(1316,1121523865061171353),(1317,842273746773524627),(1318,1121529912375042229),(1319,102816619602074),(1320,1121523865061089449),(1321,1121520016703463627),(1322,71939646596776410830545111),(1323,12550815917),(1324,75264598474125007253782681),(1325,10551785325185745502233),(1326,1121529911972421813),(1327,73450729886136926427553966),(1328,102816753819818),(1329,954876934080757954),(1330,8781668103664690380938),(1332,132507124474001),(1334,1288114707726852110),(1335,10551929453568162258958),(1336,136902151168160),(1337,86447051242224483244957710),(1339,869297543158374545),(1340,8966117537701804040339),(1341,1121529913046376658),(1342,1121529913046393045),(1343,1099011913835520147),(1345,123616354679158742481960994),(1347,8965991420965225054342),(1348,11437373169657520111641),(1349,10551929440923711381518),(1350,16926990841650492131713038),(1351,9187568547375093317812),(1352,1117026313418735794),(1353,67103352950434546278785162),(1354,12214837302),(1358,102816284008602),(1361,1094505566838538410),(1364,122407096840658888262115334),(1365,1013431425616593053),(1366,122105197422654854925770786),(1367,819754099772031030),(1368,133605831155925),(1369,8781442908838773792903),(1370,12550791322),(1371,133606166700245),(1372,119311374639250),(1373,69520872399639044158505094),(1374,15973671119),(1375,8781695141208057569449),(1376,133603213615274),(1377,1071980969953935498),(1378,106115020095641),(1379,106114483224721),(1380,133603213394067),(1381,12214558774),(1382,1490998),(1383,990879889489027212),(1385,1049465169229701263),(1386,1040428282691272873),(1387,12550750355),(1388,10551947455322220896270),(1390,1896072624640639014),(1391,4827785482278861670450123736801302),(1392,132507124490413),(1393,1950152650117210126),(1394,589326863472449989976341733542),(1395,8966135548799832473746),(1396,1080987065535692879),(1397,3367548648892260790728930442054176270729756678),(1398,6899906541266771706006),(1399,1116954837042126938),(1400,8781690634858912858247),(1401,11142297321521979711502),(1402,1612398074918617126),(1403,279794095952418218034696757270),(1404,131955220553758),(1405,1445686270402904102),(1406,1071983720074961031),(1407,8486511180284925698087),(1408,9187564047074940698790),(1409,1121528814340243657),(1410,837748703112060986),(1411,1080987069697228864),(1412,15033409632),(1413,1835104),(1414,16107962574),(1415,1687630),(1416,8781519472781755277454),(1417,1966192),(1420,69521499588903459315114023),(1421,131956429406352),(1422,255042247670909129261354000398),(1423,12617969311018801094687),(1424,255035295166715121084143968278),(1425,7563957791726800871560),(1426,106115020071065),(1427,131956429406238),(1428,16106922063),(1430,55012618834602977764950150),(1432,12987070831177165439005),(1433,132506319167658),(1434,160949132097932079029763121166),(1435,1572928),(1438,30),(1439,8781460923787441963176),(1440,8855094756801476567119),(1441,8855364977177434046561),(1442,927843787484176442),(1444,8781523980229606236330),(1445,8781523980229606236333),(1446,71937986160098704962682910),(1447,98967590600734),(1449,72844938756707061037490322),(1450,132506990272685),(1451,9150679559526753444023),(1452,1085464278964977830),(1455,1116998273120755879),(1456,73451025232216983602512006),(1457,1094505566838505638),(1458,8486466149785069477952),(1459,1094505566905884838),(1460,1071959528067948713),(1461,121510397894802),(1463,85768417288283),(1465,131947905630287),(1466,131955220553818),(1467,1116976276981891161),(1468,132506722099376),(1469,8302034750497766260896),(1470,14832705692),(1471,1017926778034184330),(1472,127558852591782),(1473,79171347497039),(1474,10469777501),(1476,62568405207193859814269073),(1477,1071980969685639343),(1478,1080987069696835680),(1479,131955220938842),(1480,1013431975439237276),(1481,1121502421899878560),(1482,1013432525933666450),(1484,1004399485672153223),(1485,132506319184045),(1486,123709958062113),(1489,13577348635934797389872),(1490,134705611301043),(1491,1013431976446140561),(1494,113259362131998),(1496,1085498367650685097),(1497,8228225256203448934566),(1499,1121529913381609641),(1500,745502),(1501,7896161342680993431751),(1502,56221839824645732097507474),(1503,9187528014428355788994),(1504,1121523865061171383),(1505,1117015867252736089),(1506,7896134288640320413774),(1507,869295345208991904),(1508,869295345141883040),(1509,1818799),(1510,8302034744449780940953),(1511,1085473625149415454),(1512,1121502422503882782),(1514,136904298733721),(1515,102816485163155),(1516,15503966383),(1517,136902150979737),(1518,68010268703093799133618329),(1519,65288783476248604570755208),(1521,136902150955161),(1522,128106460790951),(1523,79173159493711),(1524,113259362353249),(1525,13208337187767973437478),(1527,1035941172315086919),(1528,74962256325246109491724454),(1529,869283245211238416),(1530,8302034751597210828960),(1531,1117019159747502185),(1532,1099011914909589718),(1534,1080994767620636842),(1535,4827693860812459306241722286162054),(1536,1116991675178483832),(1537,1179664),(1538,85772310077578),(1539,102816283811987),(1540,968375087236792473),(1541,16175169712),(1542,72846562236835777731756201),(1543,8302030247998388715677),(1544,9150675030637351862389),(1545,124806650757288),(1546,842273747646120104),(1547,58639543853887556504600710),(1549,111612980969628),(1550,106665178693807),(1552,10588822942266880737311),(1553,7121285486199533084817),(1554,1094477526137757831),(1555,6899911046515666509959),(1556,1094498966681591986),(1557,103367622207080622914215958),(1558,968375087236792467),(1559,1103498469489172659),(1560,124258371362986),(1561,1080994767620677802),(1562,648580472037040158),(1563,75264561540083570320007348),(1564,968375087236694151),(1565,1085498367583584425),(1566,1040437629345456297),(1567,927798153926205470),(1568,1013416031379914905),(1569,1013416030842986649),(1570,1121521114201645228),(1571,616567892008974100318041473176),(1572,810742502202212376),(1574,102816082665619),(1576,9150679534237381918888),(1577,73449364818067722708861100),(1578,122609975640142),(1579,927840490828922958),(1580,8486430115490425069607),(1581,1616818657659502606),(1582,1008905284121591904),(1583,616566986126441793164238241960),(1584,1008885483583037465),(1585,54408008319304680359378960),(1586,1089970077414260850),(1587,255032272593907155633241767950),(1589,11437373169657520111647),(1590,133603213631661),(1591,215421214094081918771614965786),(1592,1360181098931675174),(1593,11806425149670160719904),(1594,11806208974138932191257),(1596,131957301543053),(1597,8265069139324829949967),(1598,23878056036510077672480790),(1600,19647110815760756311769105),(1601,1035911484024561697),(1602,106114617442449),(1604,16644989123),(1605,1099011913835569335),(1606,8781442908838773768327),(1607,10551749296938616569873),(1610,123315045737123898500644930),(1611,1071953480082636939),(1612,10551893420373096783898),(1613,1121530463808970936),(1614,1121530462734844057),(1615,72846562331426214521618608),(1616,1085498365973209258),(1617,72846562317888475188486278),(1618,68010268581477917295583377),(1619,1094498968627724434),(1622,106114684526745),(1623,1071953480082833423),(1624,1121529912375124149),(1625,13209463093723271061542),(1626,8302025737250526199961),(1628,1121528814339956912),(1629,123708011618457),(1630,487304290163192677936265786562576057155618),(1631,132507124637869),(1633,136902151151776),(1634,13208377720163478675494),(1635,9187491980682326179997),(1637,963870386016665623),(1638,1292559484488859662),(1639,130855441146029),(1640,8892402629994106716329),(1641,86444985328445285539766286),(1642,1013431976714248337),(1643,616566985941803192001534238888),(1646,16241369178),(1647,1982589),(1650,242),(1652,2031736),(1653,12550856883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575931,get4 s2575931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f4131891f05d5 0x29bc310863f0c3e 0x2a0c33a41eb832a 0x101445c825f05fe) (w 0x8260ca82791142 0x172c13882fd10d5 0x82441585231322 0x7ac0f481ed1052)) (q (w 0x1374231846708ca 0x215c31f865f0d3a 0x26840eb8a6f0c42 0x1fa43bb8827032a) (w 0x2baa0ebc61b0f56 0xd7c4e382eb0186 0x19a430188970ca6 0xc0c17f8279032a))) (q (q (w 0x83463741eb82ba 0xf4c1ea85cd0bc2 0x2c7c22184250726 0x9e40f5869309b6) (w 0x1fa43bb8827032a 0x75402b420983da 0x3ec32f852110f2 0x252a02bc6b706be)) (q (w 0x15c55682ff0556 0x178412e86370bf2 0x20c40f685cd192a 0x16cc19f846700af) (w 0x1eac3f48777104e 0x30c4df869281f7 0x30e46a844309f6 0x3ec061839300ad)))) (q (q (q (w 0x65404580870412 0x209c0ad85b3067e 0x1eac0f687e90eee 0x18b42c781ca80af) (w 0xbfc28d85f30a0a 0x20ac63582eb16f2 0x9c413c85fd0d5e 0x15c53789050c3e)) (q (w 0x1ddc413819503da 0x58441840578f56 0x30e2bb882900f6 0x7a42f082ff12fd) (w 0x241445c886b0c42 0x65413c80c314de 0x1ddc413815b067e 0x30e4d080570f56))) (q (q (w 0x172c0ba80770921 0xa64609832d01c6 0x317c291899106f6 0x20a4061882b0932) (w 0x186c0eb84ad00ae 0x141202bc9a10bce 0x7b40f586b50cda 0x119c23285cb0a36)) (q (w 0x7ac35384dd08c6 0x174c42187ff0f1a 0x7b40ae82fd0b9e 0x30e0458acb032a) (w 0x127c25184db12f9 0x1ee2061c0c3032a 0x30c48285cf03da 0x2b2a061c279032a))))) (q (q (q (q (w 0x30e06180fb81fa 0x1e3a059c2990165 0x339424c80b300a6 0x6542e785e7109e) (w 0x17242d5878e80a7 0x339417e84990166 0x118c2fe8c6b109e 0x127c4e3897d0c3e)) (q (w 0x7b402984b30946 0x14e03d81950bce 0x1ee20aec50b0f69 0x2abc196815d0966) (w 0x14c3d984990166 0x30c0ca85e700f6 0xb1c4218cbc80a7 0x31ac13982750392))) (q (q (w 0x16cc0f6890505d6 0x5f430f86af0bfa 0x14c2e785d30f72 0x14e07d80c3032a) (w 0x2ce424810519c9 0x1a2c061c4a30c55 0x14c2e780b2820b 0x2ce2bb807b1342)) (q (w 0x14c0aec5cf00a1 0x2ce02b80b31342 0xc0c0e282411155 0x241445c825f05fe) (w 0x56c19f82791142 0x215c32f86210c7e 0x2684028819502fa 0x2cc2e787b90b9e)))) (q (q (q (w 0x3ec4d0805700a6 0x20c2029c95700ae 0x215c32f835f06aa 0x9e439a8195138e) (w 0xbf400e883080af 0x282c173401d832a 0x74450865f118e 0x26840a080fd032a)) (q (w 0x2e200ec9a100ae 0x2e14418861308c6 0x1fa43bb8827032a 0x118c52c40578e6a) (w 0x339402b86131052 0x1cd400e882b1062 0x268441387770fd2 0x4c402f401d832a))) (q (q (w 0xbf402bc1950bce 0x173c32f88a100bf 0x2ce0ca89c710ae 0x2e60a485cf0e85) (w 0x31aa07dc9a10166 0x187c2e785fd00be 0x17e05c8195138e 0x3ec02f81ed02b9)) (q (w 0x7656689a1003a 0xd544c684670b49 0x2e140b1883109ba 0x1a7432f861d0dae) (w 0x209c0ca8a6f10ae 0x16cc4d087350eee 0x29bc30f868d02a2 0x2ca02fc19501fa)))))) (q (q (q (q (q (w 0x9e412f82270c72 0x65453786210c7e 0xbf40f68c6a8167 0x2cc4d0805700a2) (w 0x187c2fe805f0b9e 0x65400e89a114de 0x2b3401d802b00a6 0x1784464401d92ae)) (q (w 0xc1c06288310077 0x1ddc3f4882f08d2 0x1460ad833f032a 0x11a4029c5cf10a9) (w 0x22c0438051020a 0x14607e81951342 0x16341e982cb0181 0x21ac2dd83bb084a))) (q (q (w 0x16f458f84dd1316 0x1ddc4178469060e 0x1a3443780fd104e 0x29bc42b869d0c3e) (w 0x127c26e4057832a 0x173c42a8469163e 0x215c346869d00ae 0x26840288a6f0c3e)) (q (w 0x30c26e4051832a 0x14456640578c4a 0x14a028c957003a 0x26840af85e70bc6) (w 0x740288957032a 0x74c653401d89ae 0x3392028c2bb184a 0x3392029c327084e)))) (q (q (q (w 0x14c00e405f93f2 0xc8c18c835680a7 0xaec653805103a6 0x17c672815302aa) (w 0x24005815680a3 0x292c279896a8167 0x2d5c12281570202 0x1440598ce5084e)) (q (w 0x72028c01d00a6 0x250a00ec05100be 0x92c0b5405187ca 0x177436640538692) (w 0x22a205cc35b0bc2 0x318a060c347145a 0x452061c00d002e 0xf9426b40c585b2))) (q (q (w 0x1674672401d803a 0x213c2e887c481f7 0x1602098c3ff020b 0x5462f385850546) (w 0x273a0aec11513e1 0x743f9415f83a2 0x5862e687c6803b 0xf120b1c86f1221)) (q (w 0x75e00e81d589aa 0x72c0f68c5b076d 0x296435686b91052 0xffc181882b0eda) (w 0x268404781950986 0x1ddc4138cdf0b9a 0x2bcc41441e98b9e 0x20ac32f8a5910f2))))) (q (q (q (q (w 0x1eac0f483ff06be 0x23c0ca85cf19be 0x14bc45b41e99342 0x2b6409541eb866a) (w 0x1e3c320823d0c02 0x7b429785ab04c2 0x1e34421884f19ca 0xffc3dc830311ea)) (q (w 0xbf416688b70b92 0x122c19f81950986 0x7b407f4209811e 0x17bc33d860b0736) (w 0xfa41da836f0bf2 0x128c254802511ce 0x5ec130814d0296 0x71c42b88790cfa))) (q (q (w 0xd7c43188b90cbe 0x4640f488310412 0x23c245843d032a 0xecc1cd40259342) (w 0x16c13183e903da 0xd2425e867b044e 0xcfc21e83550eda 0x5043f48777104e)) (q (w 0x5f40bd80f501f2 0x1acc30188970d06 0x1ae40e583b70d6a 0x209c047876d0d5a) (w 0x32ca07fc1ed0eee 0x22dc2f9851b0c5a 0x197c1ae82fd05fe 0x7b430f88570d5e)))) (q (q (q (w 0x7a62f38944838f 0x172400185a10bc9 0xfec17e82ff0aae 0x197c1f4835d0722) (w 0x190443c86d70d06 0x16402d82630c76 0x9d4139827909f6 0x7a430a400383da)) (q (w 0x3e40a0800302b6 0x71c0be817b01ea 0x337c52c882901fe 0xcfc26a81950b9a) (w 0x9d4138808f0916 0x1eac3f48777104e 0x75c01282791056 0xe41889a1003a))) (q (q (w 0x18fc172891f04c5 0x3d630f86210bfa 0xd2416482271255 0x5ec56c81410256) (w 0x296442481ed01ea 0x1ee43c6884319ca 0xd6c2e7833f1342 0x9cc047848b032a)) (q (w 0x98a07fc9a104ea 0x72c11483b710be 0x2aa435586350d6e 0x5f40bd80f9029a) (w 0x296442481ed038e 0x1e3442187ff19ca 0x9cc13c848b0f72 0x174c2e789a104ea))))))) (q (q (q (q (q (q (w 0xc2e7884f01fe 0xcfc0ca802504f2 0x26840eb808f003a 0x10ec20f82048007) (w 0x4e410c80290576 0x242445b85c9027a 0x42419382f905ee 0x74015848b0006)) (q (w 0x654261400399d2 0xae183808f004b 0xd3c05c850d1559 0x1fa43bb8827032a) (w 0x7543d588310056 0xae00e80031342 0x146c1bf846f0b79 0xfec41485170cee))) (q (q (w 0x79c0f6838f0736 0x16402d826307d2 0xff405f80f909f6 0x19f4437817b02fa) (w 0x197c331885710f2 0xac27e835d02b6 0x1ddc3f487ab060e 0x10f40ca85e7104e)) (q (w 0xc0ea808f067e 0x2b2a015c9a1003a 0x23c0ca84c3060e 0x146c5b340599342) (w 0x79c0f685b9108a 0x179c30f80f510de 0x2e62798af080b7 0x1bec0f381ed108a)))) (q (q (q (w 0xd2456482270ce6 0xb2402d817b0282 0x56c0958a2d05a6 0x12fc41e87811096) (w 0x16cc19f81950bce 0x21bc487405b811e 0x2e0205fc5e70c3e 0x7b442485270756)) (q (w 0x8c443f86fb03ce 0x5041a480c1044e 0xb4c16480bf02f6 0x56c644812b058a) (w 0x6542af8ce51086 0x16cc19f84d5087a 0x174c02d85cf011e 0x9cc13a835b0b9e))) (q (q (w 0xac02c827104f2 0xc4d0801d03aa 0x16e0e487a880b3 0xc0ea808f00b2) (w 0xac56589a1003a 0x8a449c839a80b3 0x2aa42fc86350cf6 0x16c1b7814b029a)) (q (w 0x3e41f4802504e6 0x5ec0be83fd0952 0x197c42b88790cfa 0xcfc0ca830706ba) (w 0xac02c8acb011e 0x7400181d5087a 0x1f3c4d040039342 0x740ea8003011e))))) (q (q (q (q (w 0x3022001c1951342 0x1fca00ec3190562 0xff464a40038006 0x23944fa81ce804b) (w 0x179c534402b868a 0x5540a9877a80b3 0xe0018b0a80b7 0x1d4118855b04a9)) (q (w 0x30661785c8817f 0x1d7c2e780030ea5 0x179c56140038006 0x3fe1ff87c481eb) (w 0xcb4095c5ab0b91 0x5360f68bea8297 0xd120adc2b5068d 0x9e458941c7822a))) (q (q (w 0x72e0d089b88393 0x75e3d383071021 0x4c00680170cf1 0x3fe07f87be83d3) (w 0x4c00680170ce5 0x167c3678ca6840b 0xe0018b368413 0x171a106c2a905d5)) (q (w 0x8341a2420f8b56 0x95644283da847b 0x1f7a12dc3871445 0x624395425d8b9e) (w 0xaae124887e8547 0x5ec5d642c5843e 0x5c65342c98282 0x64c36f42d3822a)))) (q (q (q (w 0x30d43ac42e18312 0x180c44b826102f6 0xbfe0db836a85cb 0x4e2181c115194d) (w 0x2d02187c453088e 0xc4600b800d0026 0x57218ac11518a1 0x19aa0aec1e5002e)) (q (w 0x67c3704327836e 0x9ec379419f85c2 0x17443c742e1901a 0xda4001434f8ece) (w 0x2d142e88be886a3 0x1f6c0018351036e 0x17542e8885286a3 0xd4c0b087c886a7))) (q (q (w 0x179c4fe834e82c3 0xc1a88329065e 0xd4c14b834e86a7 0xc1a88329065e) (w 0xd6e17f800286a7 0xd6e1ad83531635 0x213c1b7c4030e09 0xc4462e437d9026)) (q (w 0x250c188c29518ae 0xd44197832906b6 0xc445c683530006 0xd6c19783530652) (w 0x284a188c3510006 0xc585812f036e 0x304c43f80f4825f 0x8c460d8cce86a3)))))) (q (q (q (q (q (w 0xda41b381b7054e 0xc4400185e71326 0x173c4144353825e 0xdfe14a8b1a86b7) (w 0x4bc1a98cad0eea 0x2c6a1c8c0030622 0x306c667836b036e 0xe443ba82310bce)) (q (w 0x4bc188800306a6 0xc443628b1a8623 0x1cda097c003025e 0x84c1b34311830a) (w 0x1bdc0c9864686a7 0x1449143918f56 0xa544434399836e 0xc54672439b969e))) (q (q (w 0x6b45f1885d062b 0x217437143b5964a 0x144ab43b7958a 0x4bc26a85e7076e) (w 0xe42002c0030fe6 0x12dc59e87bd0b9e 0xed40024391833e 0xdc456640058006)) (q (w 0xd1460182a90326 0x28c411882950282 0x2c94002839b062a 0x264c17e8be3195a) (w 0x13544ab80030fe6 0x179c1cc439b825e 0xe4456383148733 0x141cc8bdb158a)))) (q (q (q (w 0x1fcc1cd84d51342 0x13544ab8003025e 0x24da18acb0b025e 0x102c6014391865e) (w 0x1b141c8839b9626 0xc565858003062a 0x143f9839906d1 0xc18a831f09aa)) (q (w 0x33ac3f94005825e 0xc7c1b3821305ea 0x2c2c0018315000a 0x6540c7870e8007) (w 0x6540d38708800b 0x179c52a89d4825f 0x3c42358056834f 0xa6c18b8c0080af))) (q (q (w 0x6c41b58369052a 0x5c6098302862b 0x4c00687788607 0xa54624431f802e) (w 0xe460c9818f0dba 0xd1c4728c0505ed 0xd9c1b481bf1846 0x63c0c487068733)) (q (w 0x1c240cd8722876b 0x11dc408419b876a 0x21941ff83b58e26 0xf460b2885c876f) (w 0x9821e9c1b1158d 0xf56301889719a6 0x100438184770db9 0xd121fec4dd076a))))) (q (q (q (q (w 0x93450f440790fe 0xf4c3c744099546 0x1374200842f0966 0x315c26a8644883f) (w 0x1c8423b8854884b 0xc5423b8c48884f 0xc56190831707a6 0x1bda232cc551005)) (q (w 0x2fa2233c31f07a6 0x572237c4dd0966 0x2f0414b8cd705b2 0x118c4a1847393ee) (w 0x2e0c232447788de 0x10bc20582c28923 0x282424842c389ba 0x6c41cc449189b2))) (q (q (w 0x95c00184910933 0x127e1b487f309b2 0x12861fe84b3084d 0x95c001846f08ee) (w 0xc24f849909b2 0xda43f984d904ae 0x54c015447786ce 0xc7c24fcc15149e)) (q (w 0x11ac0d882c3052e 0x1fac38b88150732 0x128e1b3836909b2 0x127e400849f0f1d) (w 0x137423184731785 0x136414b849f0966 0x11ac411447386ce 0x12d62e7849f8e42)))) (q (q (q (w 0xda40df84730586 0x1fcc23b84d50946 0x126426c82570006 0x136412b800306d2) (w 0xa8410244738fe6 0xdac62b83ff040b 0x81223bc1b107a6 0x11dc5c24205852a)) (q (w 0xc5bb84dd0922 0xc8418b84d904ae 0x1284237449188e6 0x12cc20f881288df) (w 0x2c220fc4dd16de 0x94c0598ad7009a 0x161437187f7049a 0xffc43282051432))) (q (q (w 0x11bc20f8315076a 0x95c00185e70922 0xc8418b87f309b2 0xa5c0b1404d88e6) (w 0x2040be82c30c3e 0x20bc40a80f107a6 0x179c38b831f08ce 0xc5e184dd096e)) (q (w 0x208a058c4d904ae 0x2c4259872100ae 0x135459e8bc309ba 0xbf418b8321009a) (w 0x136412b800308e6 0x6c40018398809b 0x241a058c25706d2 0xf545e7416395c6)))))))) (q (q (q (q (q (q (q (w 0x30e40e8420584e2 0xae40aa874d03ce 0x238c28983d504c2 0x135c0b18205054e) (w 0xc0588085037e 0x9c41b4860304ae 0x27d408840b186ce 0x293c157815305ee)) (q (w 0x81614b815c82c7 0x5ec4c180810db9 0x1bd464787508587 0xb0c3c986e0862b) (w 0x238c2898141062a 0x6fc0b18205054e 0x126426c82570006 0xda41b380b109aa))) (q (q (w 0x225c26c82570006 0xaec66e88308163 0x3ac5764163868e 0x16ba0dfcb4f02fa) (w 0xb241a487f70492 0x2c418b8897037e 0x2143f9804d0d4e 0x2c418b8476837f)) (q (w 0x6fc3f9804d0d4e 0x1c4c0788464837f 0x8160bd8179011e 0x17343ad87491351) (w 0x58c0a082050ebe 0x136412b8003063e 0x1a9c0588317112e 0x22420b1c7f3009a)))) (q (q (q (w 0x2b640a083470576 0x23c1e2420582f6 0x58c26b8bb9040a 0x1a9c44b84d9037e) (w 0x25920b1c7f3009a 0x30042128b571822 0x6fe17e8c491826 0x6fc102cc6d19c9)) (q (w 0xc5c190816307ca 0x1a9c34f886f0162 0x136412b8003009a 0x28d4672404d8fe6) (w 0xc741b382130163 0x1b82026c7f3009a 0x1c245a781a5052a 0xdac18b831d0722))) (q (q (w 0xc026818106d2 0x2e4a026c4d904ae 0xdb20b1c29b0362 0x92614d81bf8362) (w 0x1d0c409808f15b1 0x2ddc2e78426854f 0x13641db84dc8587 0x64c0d287088593)) (q (w 0x1b840c786dc834b 0xc7436141a5834a 0xc7c2e7878e862b 0x1360268b368733) (w 0x25d21dbc1b11425 0x23c58e43c5805a 0x20c45bb807e87ab 0x1fe1fe846f085e))))) (q (q (q (q (w 0xff618b811518a5 0x314a20fc09307f1 0x297c1b34425862e 0xaec636842513a6) (w 0x42c08681d2885f 0x95c21787f288cb 0x278a217c359009a 0x203a233c359009a)) (q (w 0x119c217860507fe 0xd6402689b2885f 0x8e42a74359885e 0x7940068c16885f) (w 0xd4c4e244678026 0x5243e0435385ea 0x11ce2918bc088df 0x116c09c84310199))) (q (q (w 0x45223bc1091812 0x8bc51544918562 0x1286457825e8933 0x57a251c1ad06c9) (w 0x94c63c44bb8472 0x12f612b86e684a7 0x13c225fc56b1545 0x15ac20444c385be)) (q (w 0x136e2b688948813 0x172278c56d1941 0x14ac0d3405d8aea 0xec61c183b0834f) (w 0x301a27ec56b135d 0x14bc66b450b81a6 0x144e2f38ae48a1b 0x1205fc299017d)))) (q (q (q (w 0x13e428f43918722 0x147e0d58ca489f3 0x30da290c1911901 0x62449445578642) (w 0x12ee51784ba8abb 0x2f1a2afc24d10fd 0xc5c1b4458d8536 0x169661f87568b1f)) (q (w 0x1d3a2d7c84d0dd5 0x173637084030ada 0x1662239ca3d08e5 0x62c38b45d386f2) (w 0x1b7a2eac7530dee 0x266438445df8316 0x1d640c1873c8bc7 0x178c0c185de8bcb))) (q (q (w 0x78410f85568bbf 0x17be4e98a5e8aaf 0x9e2758951004d 0x23aa0bbc14902ed) (w 0x2fc22f8c1ef0ade 0x2d222f9c1fb0ae6 0x17de2b78235145e 0x204c5f7808311fd)) (q (w 0x208c3af87050e42 0x1be418887548bf3 0x15bc2a4419f833e 0x15262f2871c8623) (w 0x1d622f2c1830e6d 0x9ec60145cd8b9a 0x2142e689051626 0x6041ac8b0b037a)))))) (q (q (q (q (q (w 0x79c1b680eb1342 0x109451a85ef05ee 0x17a415d89b318da 0xe1423045cd99ca) (w 0x2f2c2e6446186ea 0x17be0da84ea8b9b 0x1fca302c22d04d5 0x28841c645cd8b9a)) (q (w 0x17364f185cc8c0f 0x1b82304c9bd1389 0x177c2f18723032e 0x5de0bb8c2a832f) (w 0x30b22efc28906d9 0x9941a245e38572 0xde4230460b85ea 0x305430543818702))) (q (q (w 0x182e15e8c2c88c3 0x2ff2309c091192d 0x1d405b4615839e 0x1896189878a8c2f) (w 0x18a6002812f0e95 0x18ae15d896d12e9 0x42e15c810b12dd 0x57a084c1090f29)) (q (w 0x18b664481d316ae 0xfda122c24512ed 0x25b452543f78126 0x6ac09a462f8572) (w 0xa8c3a5463581be 0x426084870a8547 0x7640ee81190679 0x10f41c0810902be)))) (q (q (q (w 0x6840ca87228213 0x6543ab415f8546 0x65427b41a18fae 0x15bc30942a38ed6) (w 0x10f60e081368703 0x2a42084c10b0211 0x42e0e981dd03a2 0x9a2309c5cf1189)) (q (w 0x18de2b4828d03de 0x274231cc55b16a9 0x25dc316463b81b6 0x191e5b287cc8c5b) (w 0x192e2988047078d 0x195e06b80d90b3d 0x1c2232dc6d90991 0x1c4a330c7590c4a))) (q (q (w 0xdc22f4667831a 0xaf420d859e8cd7 0xde41ba84588cdb 0x228413c88ba8cdf) (w 0x19ce20186f68ce3 0x332a33bc60304c5 0x120c33744c38986 0x267c4b189fe8cf3)) (q (w 0x76c30a467b8db2 0x87402441db83a6 0x2aea024c587078e 0xaa451446158466) (w 0xde400c8ae68cfb 0x8e40e7468386f6 0x1a7e2ca87e28d17 0x1e82208c4110f41))))) (q (q (q (q (w 0x1d2c47b87d718ce 0xc4016845e8d43 0x6440c386de8d57 0x1ace0d98b048d5b) (w 0x69438c8c610ea9 0x1ade0ca87d0834b 0x1ae63e9818d0e31 0x20ea35bc6b70ea5)) (q (w 0x61c39a4247848e 0x60c3a546c38ea6 0x1c1a367c72b0e1e 0x20c45946d7831a) (w 0x1bae0c687ca8dcf 0x13cc1ef86d9099d 0x3bc42d46f393d6 0xe2426446fb98ea))) (q (q (w 0x16ac4ed4725870e 0x25415e81ce8e5b 0x1cfe35b88248e73 0x27ac27983df0cb5) (w 0x1d161ef89e88cb7 0x1d261ec8ccf0d7d 0xa5c1b1812b1825 0xf7c35f8547053a)) (q (w 0x330c62e412b8ac6 0x2c069842086c7 0x1d462978a508843 0x13142638bbf0b89) (w 0x1d8e0da8cc68eb7 0x1dce19889691725 0x172c17885731429 0x1dd61ff883a85e3)))) (q (q (q (w 0x1b5a3c2c1b309d5 0xa245c946d7830e 0x177e19785de8f13 0x1f4c39b81870ea9) (w 0x23440bc415f82be 0x1e460868a368f17 0x1b1a1f3c3e71399 0xcc100479381de)) (q (w 0x13cc1d18a2508be 0x3bc3c5445f8ad6 0x1e8e14d8b928f2b 0x322426484d10cf1) (w 0x270a1c1c383070a 0x1c8a1c2c99d0576 0x1b3c36b87090332 0x1d142408a468333))) (q (q (w 0x1214275448189a2 0x1344216847a8cf3 0x25d4335862a88f7 0x1b3e2018c028cd7) (w 0x1abc2a683e70955 0x187430f82270d2e 0x52404782a70942 0x1f7c4248279167a)) (q (w 0x2c4c409874310aa 0x138c4e0840d0b9e 0x120426884ad0302 0xf643f988ef1342) (w 0x1bcc23d84cf07be 0x28cc153cb7d0996 0x189439043e78996 0x21242758463090a))))))) (q (q (q (q (q (q (w 0x173c58988550fbe 0x23bc4d0848109a2 0x133c1ef83d90fe6 0x2df426586f308f6) (w 0x61c3ef42a7854e 0x12141f344ab8e86 0xa9e26582a70332 0x1c5a1f3c1870ea5)) (q (w 0x1bdc2dc81b90626 0x1b045d184030bb2 0x31cc331866510de 0x138e13c851d0302) (w 0xc4c3d584770e2d 0x16e423182fd060e 0x1b045d185d90b6e 0x31cc331866510de))) (q (q (w 0x268413c84e307ce 0x14741ef83d911de 0x11ec414882b099e 0x1f441aa86f30902) (w 0x20c43e0882f0e6a 0x2df43f082a7100a 0x296a153c4cb09a2 0x6f436743e78292)) (q (w 0xc2c3ca44779626 0x13ac24287210306 0x1ee40a481ed08ee 0x204c3a188551092) (w 0x23bc4d085cf167a 0x133c1ec83df0fe6 0x2df424085cd08f6 0x1bcc15384cb09a2)))) (q (q (q (w 0x3bc43e85bc88ef 0x121438b81830616 0x2e3c0de84eb08c6 0x14744d08753011e) (w 0x20a441587ab11de 0x20143e0882f0e6a 0x17341ef83d908ee 0x1bcc240847b099e)) (q (w 0x13445be87e1054e 0xc143d942a78996 0x13444f144778e3a 0x1ba2271c4cb0903) (w 0x1b222dbc6fd03da 0x15343f088bf0472 0x138c4b385950b22 0x106c4b184cf07be))) (q (q (w 0x120c37989e108f6 0xa9e5be84cb054e 0x11ee15a822b0229 0x132e0b284c10692) (w 0x2a1a271c5651875 0x11ec1a345959112 0x54c0e7447b8692 0x16e64d489f900d2)) (q (w 0x17ba2e1c77f0b85 0x74a2ecc4d10906 0xe8c178461d82a6 0x181c2c88aab0a52) (w 0x131426384830eb6 0x7f428c42f189a2 0xd12303c5730756 0x16544548153039e))))) (q (q (q (q (w 0x55430e45959112 0x199624c80128c3b 0x261234bc0ef1059 0x128a2e1c2bb0b86) (w 0x9c45a444a3865e 0x1b3e2b788e08d93 0x1b5e1ef83d911dd 0xa345ac81f11945)) (q (w 0x7c62b78639022a 0x7542e787751625 0x270415a81f10de7 0x10dc2198c8b0b3a) (w 0x196c36b84c9085a 0x1fcc11a86cf0e4a 0x19ec607845e8eb7 0x117e268856b09e6))) (q (q (w 0x228233dc3071149 0xc1c33d8663173a 0x1ee442a8bf703da 0x173c58987df1092) (w 0x120422f84d11342 0x17bc1538c0f0eb6 0x117e15384d1181e 0x29e43c8861d0c59)) (q (w 0x274c1c28c0f1556 0xa9c26884c508be 0x270222fc75b0fe6 0x1322240c42d0866) (w 0x196c39284810e8a 0x23c54645ef88be 0x1d7c3908339025e 0x173c3ef883b0f72)))) (q (q (q (w 0x10dc2ce82a903aa 0xc3a284c9085a 0x1c943ad89a10bde 0x27a22f7c45f0cb6) (w 0x25c40b283490a7e 0x10dc36c859d056a 0x1d1400184c9085a 0x1fcc15385ef13c6)) (q (w 0x117c32d87250eb6 0x91e2e782468bdf 0x300a2f7c45f0bde 0x74609462d8326) (w 0x19ac4ba849d03ea 0x152c11c810908ca 0x150c4d441098d7a 0xf7c1ec8109093b))) (q (q (w 0x1c9424084c9070a 0x10dc64541098cb6 0xb243aa4385885a 0x21417284a10d4e) (w 0xa940a081a9097a 0x25d40f3802f13f2 0x152c22982270c56 0x13044d087450d7a)) (q (w 0x12b408485e70006 0xf841ef8725054e 0x270c64584c907b2 0x42615d865b070a) (w 0x42463684250055 0xe144e18c8b0836 0x117c32d85ef0576 0x245a152c7f30eb6)))))) (q (q (q (q (q (w 0x32e42e581b30ab6 0x158c29684eb1606 0x150c34f89ba8593 0x6bc1a48ac9068e) (w 0x13442f4848302ca 0xa943f984d1198e 0x154c1644165854e 0x1f143598cc685cb)) (q (w 0xa9c55587bf05ca 0x1f8426882a50906 0x5943c887630b72 0xa9c26884831556) (w 0x9c46384165854a 0xf7c2b186bf0a96 0x7b43d942e587b2 0x16444b34425908a))) (q (q (w 0x278c123445f9382 0x2d4c029424782ca 0x25ec15f84cb1826 0x10dc36c8a5d0b3a) (w 0x1324521842d0872 0x311a029c2350dae 0x10b421b8a5d12f6 0x12b615a886c8873)) (q (w 0x5442a5899710fd 0x111c35e83df14ba 0x5462f3895d1486 0x4bc0f680ef1199) (w 0x1ee43af872104e2 0x1afc3ef88491076 0x54421c84c90b9e 0xa9c02980031342)))) (q (q (q (w 0x91c2f387f30e4a 0x4be15281650cb6 0x290c0a8c43712cd 0x1bca25ec7250992) (w 0x4be1238165025e 0x4ac14e8cc31825 0xf6435f85470d7a 0xf44518412b87be)) (q (w 0x1b6452e88dc87a3 0x4ac264842d086e 0x297414e89a28257 0x290c223890b07be) (w 0x4ae2f383d10256 0x91c09787f30de6 0x4be0b282a5054e 0x2792123c5630e91))) (q (q (w 0x11741d78009079e 0x10dc2e4859d05de 0x156c12384c9085a 0x1c9452687510ece) (w 0x304a177c5630fc2 0x16044ef85470a5e 0x290c22383df048e 0x158c4f182ef12ba)) (q (w 0x4bc32d8725054a 0x1f843e180ff02ca 0x311452f40ff82ca 0x158c35f82470a8e) (w 0x91e36b83d907be 0x29e4086868b0a99 0x170a177c66b08be 0x1c942f482ef093a))))) (q (q (q (q (w 0x91c36b83d907be 0x196c09783850992 0x12ea177c2a502ca 0x1af46228c250bc6) (w 0xbbc2f385470a96 0x13241ef83d9048e 0x196c15280ff070a 0x148207fc12f02ca)) (q (w 0x1d4c38b86f701de 0x1e5c27581af0366 0xa9c2688c0f0d9e 0x3fc3d587d1060e) (w 0x13243a28b72825f 0x196c39288050902 0x7c20b2c0ff104a 0x2a3438b41f1846a))) (q (q (w 0x7c43cb8003011e 0x10dc2ce82a9056a 0x20143a284c9085a 0x2dcc32d87250f56) (w 0x20940b287530d6e 0x20143e88307025e 0x20bc3d587e10f82 0x2e9c5c7412f81fe)) (q (w 0xa9c2688c0f13c6 0xbf4546416581fe 0xd9c38b808f0302 0xa74251879706d6) (w 0xaa415a811503e2 0x132421684370b3a 0x1eac402874507a2 0x20945b9865b0e4a)))) (q (q (q (w 0xa9c097875302ca 0x3fc3f087c1100a 0x6bc4f98716825f 0x21e432f8cc70302) (w 0x1d4c13c808f04c2 0x1e5c16481ed1056 0xbc455586cf1052 0x201415384d10906)) (q (w 0x3fc3e8812f0f56 0x13bc28d8adc82cb 0xb942a385810c7a 0x20ac1ec83df0ac6) (w 0x1b5c3cb81ed07fe 0x14c00141f18f82 0x290c24084bd0872 0x209441481f10992))) (q (q (w 0xa9c0b287250cb6 0x1eac3f087c1100a 0x4ba029c12f01fe 0x59615380530bb2) (w 0xffc415812b13c5 0x4bc0298165104a 0x3fc3e08805054e 0x25dc3bc40538fc2)) (q (w 0x2aac53c87911186 0x4ae3e084d1181e 0x4241ff82471055 0x1b5c402865b104a) (w 0xe14153812b0992 0x3fc3f087c100a6 0x132436b879706b2 0x14c1c2812b104a))))))))) (q (q (q (q (q (q (q (q (w 0x1f8415380ff0f82 0x3fe468882c80a7 0x3fa084c0651151 0x674370412b81de) (w 0x1b241b0412f8e46 0x20e40ca875c82cb 0x7c60f6812a833b 0x14a123c30b01fd)) (q (w 0x1ab409740538706 0x305453082f6825f 0xdec2e942a595da 0x1c542618746854f) (w 0xb9604788fe8593 0xb4e3c185ab05a5 0x1112177c55b13c9 0xbc10342f191a6))) (q (q (w 0x2d64569826a840f 0x20540a687aa8707 0x20c0be43859052 0x8d460d8c30875f) (w 0x5b6037816c87a3 0xffe23884750ce9 0x13b2216c08d0fdd 0x120c51944379556)) (q (w 0x117e26886788873 0x108621084d508b5 0x5f2238c54507e5 0x12060408475999a) (w 0x27bc1288565131d 0x84610884f8893b 0x3b408d80bb02f1 0x3b65ee84e88177)))) (q (q (q (w 0xab62d386490559 0x226a251c1b91969 0x24409244bb83f2 0x17404d81d0897b) (w 0xae4068834a8983 0xd2e2b985188573 0x1f4a261c32505ed 0x22241e8404d809a)) (q (w 0x5fa1e8c4d316fe 0x14542e544c985e2 0x161227cca430997 0xf3a28ac581043e) (w 0x345ff452d87b2 0x1594054454d8026 0xce420845238a46 0x10461438b4a8673))) (q (q (w 0x63446645538ad2 0x29842e4459181de 0x170e0c686fa8b4f 0x5921adc35b1091) (w 0x4cc21b45d3846a 0x4ce03a80b7008a 0x2c3a21bc1bd06d9 0x75c3e645d989a6)) (q (w 0x11b4078844083af 0xf4627983d08bc7 0x260a2f7c29b086d 0x225c4368649831a) (w 0x196618e86588cb7 0x1f9c32c846106cd 0x19660da858e88c3 0xeba335c08f02fd))))) (q (q (q (q (w 0x6ec36f870701e2 0x135a33ac181037a 0x174c4d0467991f6 0x12cc26e45d39226) (w 0x1a2e19789928967 0x2d2234fc85b06c1 0x83a356c22b0506 0xc24d420f8656)) (q (w 0x1ace15a82088937 0x9a235bc2510bed 0x1642103c26b040e 0x12544da459184f2) (w 0x8d42b781648d7f 0x1b3e0fe805c8d93 0xaaa076c1af01d9 0xdac1b486d78436))) (q (q (w 0x13ac48584e88de7 0x90c168892e8df7 0x2ec08d820b003e 0x82e0be811d06c2) (w 0xd72121c4f301e9 0x216c1ae420b8416 0x1c5654785ca85a3 0x2fd2361c6c30fa1)) (q (w 0x1c8e4d584d3092a 0xec4392ca1f19c9 0x123c1ef84850e46 0xec62698cd51356) (w 0x1f4a391ccbb0dc5 0xc5c2304005800a 0x1f9c14185a28e8b 0x108c20a45a38bce)))) (q (q (q (w 0x30c2211c443088a 0x5ca3a4c3cd046e 0xc1459a47518862 0x9ac109889a8eb7) (w 0x20723b3c2350ade 0x89c25040d781ae 0x9e41a383450282 0xc8c18c831e8943)) (q (w 0x63c5bb89808647 0x17fe28e85fe8eeb 0x7b40478c5b04f9 0x1e4618282e88eff) (w 0xbc607e82f114dd 0x14dc1c483c10181 0x30615782bb0e2a 0xb92157c56f1715))) (q (q (w 0x1c6a172c395031e 0xf063ab8833031e 0x1d54002c18d0009 0x1c6a38ac6290e32) (w 0x1d5c40d883300ae 0x159458047959052 0x6a40aa816c8acb 0x1bf20b6c18102be)) (q (w 0xd223d2c7570902 0x179c11c87a9927e 0xc4611a83108f5f 0x5763a281ef02b9) (w 0x142c3bd83590ec1 0xbdc4fa815d11ca 0xd64585474591c6 0x1d1417a47619342)))))) (q (q (q (q (q (w 0x168c203474599d6 0x21c2203c31d062e 0xc7418b8c5d06b2 0x1d14675840714ae) (w 0x179c55e805286b3 0x168e0bc875c880f 0x1f021acc3590fe5 0x2a2c38b47458ba2)) (q (w 0x1ed626a8753102a 0x4923dec2851341 0x20c4d086e90ae6 0x842092c07b011e) (w 0x130c16942118776 0x1b9406a863b115a 0xaec4ce8985194e 0xeee079844285a7))) (q (q (w 0xd6231dc4930b95 0x3023dfc5cd0bb2 0x28e41a98a5f0aae 0xc8423040c18642) (w 0xdc01a897486a7 0xbe01783c488c3 0x197a1e2c6670e9d 0xd7459b45579362)) (q (w 0xde44c245578aae 0x142c333c1cf03a6 0x143c31547c19352 0xbec4fc86570ade) (w 0x142e15d800b0a16 0x150c5308c6d1825 0xbec17b82150bd2 0x8541ab450f8576)))) (q (q (q (w 0xbdc2cd82dd05f6 0x9140e643578576 0xbec2f4850b06ae 0xaec287898506f2) (w 0xaec2a1820886af 0x150c61442099352 0x434104450b867a 0x17a41ab82450f82)) (q (w 0x15a42978bb08413 0x128604784a086af 0x2c2287cafb1141 0xf1a3e1c1f5064a) (w 0x9143e047c5874a 0x1f4436182d0848b 0x61437642d18ea6 0x4be097872b0e96))) (q (q (w 0x12395c56b16cd 0x8c459940058232 0x1f1e2038bf88f83 0x2afa2b8c5710bb5) (w 0x19bc54945db8ae6 0x18be005862e8f9f 0xec2177c56305dd 0x6343ad43b18372)) (q (w 0xc4635b83108eb7 0xff235bc5230aa5 0x15a41c143fd863a 0x15360f2854c8707) (w 0x2dea06dc0db0841 0x63c02b442189a2 0x5de078817680af 0x1dd2325c3890c95))))) (q (q (q (q (w 0xf043ca47758232 0x8d42b7826a8f2b 0xc463e083108fcb 0x5da069c0d301b5) (w 0x6ac09940db8306 0x13ec02a8a6e8267 0x15d404e8c8c82ef 0x1fbe2a185e88357)) (q (w 0xb2c21480bd0559 0xc2c49d811b05ce 0x194c308846d01e6 0x2f646b86cb0d26) (w 0x4fa08dc4690d99 0x8c16742ad8382 0x31ac4f3834d00aa 0x194c1ae8a6f138e))) (q (q (w 0x253a011c669112e 0x9c4657434d8836 0x1fde2ba8abc8853 0x1fee59281ad0de5) (w 0x1cca1acc3590b99 0x2b6426881b50cea 0x228c4d046758302 0x3ac0f3815d0572)) (q (w 0x27d417b82f50222 0x31b415d808307fa 0x1efc67287f31806 0x2cf40de81bb0302) (w 0x5761ac85cd09a2 0x1ec04786051341 0x7a406d8c488573 0x300206dc645063e)))) (q (q (q (w 0x1c5a18ec317063a 0x6040be867501e2 0x36c63243fd8376 0x30c0418b4e81b7) (w 0x2144d08bc90b1e 0x190c0ae87bf07ca 0x1efc1f280851342 0x57464280c382ba)) (q (w 0x19160ae858e8c0b 0x16343228ac7169d 0x2684047815d0186 0xbea061c7bf0c0a) (w 0x119c00681150222 0x2172088c4d1002e 0xb4c06d460582ba 0xc5c18e8bcf1826))) (q (q (w 0xc54061836b06d2 0xd64268860502ba 0xe62061c5cd0fe6 0x181418a80c3158a) (w 0x4c1a840c382ba 0x283c08885cc81b7 0xc5430280c30cb2 0x3392061c15d06b2)) (q (w 0x163c37981119352 0x2b1c18142d382ba 0xd64268815d0b1a 0x53e0a7846e862b) (w 0xb4c06184030209 0x30e16985af0f7e 0x3394061858f0629 0x28e4061c5cd02ba))))))) (q (q (q (q (q (q (w 0x20c0c08a7282bb 0x1d643df81bd0dfe 0xc5653880c285a7 0x6f43df85d106dd) (w 0x6f43df8b05062a 0x300a082c105062a 0xb4a18bc315037a 0x98432086010806)) (q (w 0x21418b81e7036a 0x41405881fb1342 0xc540de80c30642 0x57413887bf07ca) (w 0x30c1a980c0836b 0x1efa060c1b5020a 0xf940608b8d00a2 0x3043b040518f7e))) (q (q (w 0x304147815c8183 0xa74248405180a2 0x11ca060c051052e 0xc84304850d0a46) (w 0x14414883590186 0x304675816080a3 0x1460618a3900a2 0x3060cd85e50e31)) (q (w 0x30ca061c0670ecd 0x19c4788b2d0a4a 0x7440fd81f3046e 0x166c30388750696) (w 0x13cc20d8451082e 0x41615385e71312 0x176a061c0c316fd 0x5765cd80db0a4e)))) (q (q (q (w 0xc4412189551521 0x57406d85f3045a 0x1584089415d89e6 0x6d6619826a82c3) (w 0x15642c282c50b01 0x84c27141d187b6 0x149c162c72b052f 0x1354089855b01b6)) (q (w 0x1fca169c5e70716 0x23f41e783158f5e 0xb4e1c584d505a6 0x1584126831501e9) (w 0x179c1c584d50226 0x1b9415d87f2862b 0x6040b78198862f 0x23c4c58acc863b))) (q (q (w 0x1c5c07787aa8643 0x1c8407787b88697 0xc841a8c34b0b9e 0xaa41a0831d167a) (w 0x1ea407a431d8672 0x245418e43418bce 0x30c4d080030682 0x179c089855b01b6)) (q (w 0xc5418b81d515ce 0x134426a82d301a6 0x2ac41c58389080e 0x166421d8a7d0dca) (w 0x6b432140d3882e 0x6044b8862885a7 0x11440828200862b 0x34c2f3899f0b62))))) (q (q (q (q (w 0x240408441058576 0x4260f985db043e 0x117212ac5e704a9 0xdd405482a70b7e) (w 0xe32153c5e706f2 0x2854153825584aa 0x34c2f3810f020a 0x10f2082c2bf0576)) (q (w 0x283425e82a78096 0x292445484570cca 0x134400180a90a22 0x45424585e7142a) (w 0x12c15640a9834e 0x179c33284bd141a 0x2d0c08a80030fce 0x13542cc80a90b82))) (q (q (w 0x122c2f38a15057e 0xc0d381150d6e 0xa9a025c4d1020a 0x1ab433284bd019a) (w 0x12c1bc84531152 0x69c50a848b022a 0x41400180d30bce 0xc3c4cf404b89a2)) (q (w 0x1ab406681c116be 0x543328631097a 0x134400180d30bce 0x322445440a9822a) (w 0x42402581050152 0x13442f381050006 0x176c10f8ad48097 0x1adc25e8ae8819b)))) (q (q (q (w 0x8cc06681150152 0x135440385e70006 0xafc268804b0ef6 0x1f4c18281648153) (w 0x952082c7ed0d5a 0x197c08282010746 0x23a4060817910ae 0x179c08a8665045e)) (q (w 0xafc3bd87ed01a6 0x1eb4054871901de 0x134402587550576 0x6044b8816c820b) (w 0x101c26889a1105a 0x42411980cc8213 0xc2c17386510c02 0x3bc08281a71072))) (q (q (w 0x1dec054871901ce 0x12c3aa88070f5a 0xaa406984d109aa 0x12025c2bf0576) (w 0x20b439b81a507a6 0x1d5438c80ef07ce 0x9c41b387d2800b 0xb8c13082fd060a)) (q (w 0x187c31085fd0c7e 0x1c6404780ef000a 0x1d5441288070f5a 0xaa446d882c800b) (w 0x5ca054c0ef031e 0x214398814100ea 0x180445983e702f2 0x2a4402820d0ca2)))))) (q (q (q (q (q (w 0x79c20384d501de 0x2a60c785e70a32 0x18fc13182270485 0x285c39440cd8c42) (w 0x4940668ad902f6 0x63c05487a70f56 0x79c15d840709aa 0xd22054c5e70a32)) (q (w 0x1d412581a514da 0x5040c0817a820b 0x416082817302ea 0x4140cd8ad90e0d) (w 0x1c5c389808f019a 0x39c00484070152 0x45400282bf01a6 0xeac28c81e703ee))) (q (q (w 0x181c00189a10bce 0x134415482bb0096 0x90a002cb3d09aa 0xd1c2f3893f0462) (w 0x144428c821908ce 0x179c002859f08a2 0x8b4121400589aa 0x1600287f28097)) (q (w 0x36c054c22d040d 0xf742a340cd8bce 0x752082c5e707c6 0x134458581099652) (w 0x5b649f8158824b 0x267433387c30b61 0x1043e241a78cda 0x34c007838d1486)))) (q (q (q (w 0x44c2ad80db0a5e 0x135409285e703a2 0x23c0c787928383 0x1dc427b870b03da) (w 0x8363b2877b0cba 0x8be20d82bf0b3d 0x1a9c01c86030ddd 0xc5403f80a3010a)) (q (w 0x111c2298b0b0c96 0xe344cf8041074a 0x8bc106800f0382 0x3d411d8227034e) (w 0x156c06d800501a6 0x13542f381d10226 0x4944d084d10006 0x11443258048800b))) (q (q (w 0x14c42688003088e 0x36c0698015071a 0x13540e881130ab6 0x1400485e7024a) (w 0x10427c899e8083 0x1400a838d0a62 0x44c2ad80db01a6 0x135409285e703a2)) (q (w 0x1406187f2800b 0x744089855b01b6 0x162f3812509aa 0xd9a020c1490e51) (w 0xb1c167404986fe 0x49600181a481a7 0x2a320cec19d0fb9 0x69e3d0870f11ee))))) (q (q (q (q (w 0xc543aa83150d71 0x746330875c8383 0x70e07381c302e9 0xa145c684d51285) (w 0x13542f38ae11696 0x14609837b09a2 0x75442b8c98841b 0xce458383610cbe)) (q (w 0x8ce2688b3d09aa 0x39c0ba81810092 0x306c1c3838b13d2 0x93c667806b079e) (w 0x13542f3827104a2 0x12626883490282 0x2cf411981c9034d 0x7044fe833909aa))) (q (q (w 0x268419d804906ce 0x13442f3820d0006 0xaec15f82a91826 0xd240a08407000a) (w 0x70a024c00509e6 0x14dc1ee8c1b00b2 0x290c23e8487025a 0x179c19b85c90b8e)) (q (w 0x113401c405989a2 0x259c051804f089e 0x306c0e9838707a6 0xd2426a806b079e) (w 0x2cf201cc4d10006 0x117407581d50642 0x259c17e8181077e 0x290c1b3836b0b8a)))) (q (q (q (w 0x32fc01c86bd199e 0x179c279820300b2 0x165c1548c1306f6 0xc02482bb057e) (w 0x164c10689a109a2 0x304c1188407000a 0x146098a57000a 0x12621a85b08073)) (q (w 0x49201cc0390fe5 0x13e0c083d30c86 0x1bda02cc75b0e31 0x23c04182b90f7a) (w 0xbec39c826880d7 0x179c0f7885108ca 0xe4145800506f6 0xa2c2f38ab28107))) (q (q (w 0x49608186348147 0xe414585f70fe5 0x161c29f8382825b 0x4b40d3c5e71816) (w 0xe04002808309e6 0x28d2041c0390516 0x4b60f785f10436 0x134404184d51635)) (q (w 0x144c29f8cd08107 0xdec2f381ef0c6e 0x20c14681a7051a 0x20e00284f30072) (w 0x1a9c33485d31805 0x2bfc09541c180fe 0x4ae40387ad0e32 0x1429f89a90fe5)))))))) (q (q (q (q (q (q (q (w 0x74e2f385148387 0x1c540ea891d0641 0xd4459e833909a2 0x26842978b3d0fe6) (w 0x14fc26880830006 0xe40e981c3000a 0x10040e086ec83df 0x1c5419c8b3d0256)) (q (w 0x4ac52185ca8257 0x86c14f81d50fe6 0x15640e181ef0b0e 0xdec26a85e703a6) (w 0x268400284f30072 0x4ae26880830006 0x20d413c80590f59 0x75459487550fa6))) (q (q (w 0x31ec3aa405989a2 0x2be404781d48383 0x134426a80590382 0x20441da862480b3) (w 0x70e405880d0e26 0x20c00180591341 0x2eca02cc12b09a2 0x188a0e9c97b13ba)) (q (w 0x164c26182f5089e 0x77c0028c4503a6 0x8e448641d38072 0xe2c2b087f312ee) (w 0x114c232859d0b62 0x74c01c81df0bce 0x14279812b00b2 0x7be02c8039111a)))) (q (q (q (w 0xaec3ed81310385 0x16402681d303de 0xc4d087150256 0x134426a84f30106) (w 0x23c4064005800a 0x1ec3b340598eb2 0xe2041c17d1342 0x42400285e7122a)) (q (w 0x2c2a002c4d11616 0x16ac42a403989a2 0x1c140d887428213 0xda407784010aba) (w 0x204c231848b0e42 0xcac3af88310f72 0xe400284d51962 0x8d430c878a8257))) (q (q (w 0x166c1a2814109e6 0x175c3e482b5068e 0x1d7c0c7830b01de 0x6dc64241319062) (w 0x1c8400184010e0a 0x21543dc88130262 0x1426884d50256 0x6dc5f3412b8072)) (q (w 0x2fa40d884b68263 0x1c84213830b0d9a 0x204c1b481810262 0x16ac16e81090f72) (w 0x134426a812b0b42 0x1fca084c039000a 0x12b43f9412b914e 0x284c5b941318eea))))) (q (q (q (q (w 0x173c09884b70362 0x4c654a879901de 0x1eac38b86e70ded 0x1fc35388970b9e) (w 0x2cf45878131034a 0x111c52e87f280ff 0x134426a807f1962 0x1fe0848039000a)) (q (w 0x10045ba83270ded 0xca401c84d5100a 0x1fc08485cf000a 0xad41a6859c80ff) (w 0x1409587f3000a 0x372084c4d10006 0x106c53f40dd8206 0x23c536412b800a))) (q (q (w 0x225c36489a1068e 0x137459b86a70cd2 0x1fcc0ea82c3056a 0x2cf40af8039000a) (w 0x12dc084807f0672 0x253a01ccc8909a2 0x16ac09587f3056a 0x246a01cc0050072)) (q (w 0x4261ad81ed1596 0x18fc13181e70172 0x2cf4047817b0c42 0x77400189a10e2a) (w 0x54c4608227046a 0x23941a383450282 0x13442f387f303aa 0xad401c807f000a)))) (q (q (q (w 0x2c3a01cc0050fe6 0x268459e8941011e 0xa942dc822703f2 0x1c540f181e109aa) (w 0xde42688051003a 0xac422982fb03ce 0x763f980050072 0x106c00e894f0fe5)) (q (w 0x7601c80050562 0x3224305802b0fe5 0x742ce89df05ba 0x1600280390562) (w 0x153a00ec4c104dd 0x542015c5470abe 0x177c0d440398866 0x275c3f1407f8302))) (q (q (w 0x4ae01580b98b56 0x692012c02509b9 0xf5c1a2407f80fe 0x335435f895c8263) (w 0x54626988671356 0x30320d8c7870841 0x10c59184a3098a 0x14e0298ce48087)) (q (w 0x4da0e1c78319c9 0xd120e9c13d05b6 0x79206bc34901ae 0x20dc04141d58d8a) (w 0x7962c58ce48107 0x20a441783951395 0x7e6028897083df 0x80e38b83050fa1)))))) (q (q (q (q (q (w 0x8363e881910ded 0x3f430d804102f5 0x1060478957105a 0x5ee1f484a505e1) (w 0x61e3ac81870e79 0x1a3422284a702fd 0x8ce342867f112e 0x8e61a285930681)) (q (w 0x116a125c3c50f99 0x93e002841708fe 0xe8c1de87cf1449 0x9562b584f3000a) (w 0x2d8a131c2270ced 0x12a426442a58ad6 0xab64548a9c854f 0x1d6215ac00519c9))) (q (q (w 0xae63ec86ff0322 0xafe55b83bd0719 0x13602884d30099 0x3392161c0510f75) (w 0x268402682e38412 0x27425d404d8586 0xb0c3b5804d05e3 0xd5439d404d80a2)) (q (w 0x1440d442c39092 0x8361068752861f 0x1be218ac02d1249 0x1bdc37086dd00ae) (w 0xa9467243178dea 0xc760ff83a9054b 0x2c418d82050019 0x31b423342058f86)))) (q (q (q (w 0x33943e18c250636 0x12040e84205840a 0x160c3cd87a5062e 0x2f0c4d082270a7e) (w 0xcf444680eb1352 0x2c15d8ca70bce 0xc1028961122e 0x29820e8cc2500a2)) (q (w 0x118465381d108e2 0xc740178c250576 0xb8c269830f05e2 0x136004800b009a) (w 0x14d42c2853d0741 0x88448b8ca70a72 0x309415d804d12c2 0xc741028ce5005e))) (q (q (w 0x179c26982f10006 0x136005805105c6 0x25c1f985451351 0x2c15d8ca708c2) (w 0x6343ae404d809a 0x13467241d18e3e 0x8166128ce4809b 0x1fca110c99d19c9)) (q (w 0x13544d942f1809a 0x27e2178c2f1061f 0xaec4c28ca701b2 0x344344862e862f) (w 0x1418b84f30576 0x20bc02b875c81a3 0x82406889f8863b 0xaec00283171102))))) (q (q (q (q (w 0x1fcc67282f10412 0x8262b6886081a3 0xbc6004809b0c29 0xc8624284d11739) (w 0xc9e2338c130ac9 0x329a195c52f0995 0x1ec3f243378562 0x6d456084f48677)) (q (w 0x15bc3f282911622 0x220c41c41b5846a 0xbaa148c7ad0e32 0x26c34d433d9196) (w 0x6c60d981b08683 0x8d42b78c330bed 0xd4e2348b30869b 0x226a1a1c7fb0685))) (q (q (w 0xba2016c033005a 0x11b41dd43598616 0xde644b808286df 0x179c13583ed0a9d) (w 0xdfe0dd8bcc84d7 0x2d821c0c18b075d 0x5dc0bc43838ad6 0xf4c6618c4882ef)) (q (w 0xddc157439982c6 0x17f411e43a186f6 0x1b1c30f8227047b 0xa421d7c1ed02fa) (w 0x2bfc41988350a3a 0x15c3d542919072 0x1cac67243b58e8e 0xf1607787008777)))) (q (q (q (w 0x33921eec1490f15 0x103427783e38b3e 0x10064f58ce487e7 0xeba14ec29d1885) (w 0x54438143af811e 0x6240c2871f1072 0x6163a081810306 0x15d444985ed0d35)) (q (w 0x168c11e861e880f 0x50406887b703ce 0xd04137423d8692 0x15d456b823d00ba) (w 0x27456b869a847b 0x20821a0c99b0af2 0x8f420380fd09aa 0xa3c381423d95ae))) (q (q (w 0x1c7c0e8818b0fba 0x1a6c0198029026a 0x8f40c081851112 0x305416a82d70f6e) (w 0x7450183411802 0x1ff42ba8349068a 0x4443db401d95ae 0x1f743818191047a)) (q (w 0x280c00e86ad050a 0x1ff42ba8ad70692 0x1cb4193401d8eba 0x173c3614029893a) (w 0x135a0c2cb3d0956 0x21a4284423d81a2 0x28d407581e702f2 0x1c5a147c2bb05ee))))))) (q (q (q (w 0xb4403580f10646 0x13bc14782fd0aae 0x2cf42f38185062e 0x20140028815072a) (w 0xc1c168406b89a6 0x1fca147c7ab0c36 0x2cdc002828f00d6 0x10b40be406b967a)) (q (w 0x197c34988570846 0x186c183898d0046 0x5140a189f90f56 0x1ac0a08147029e) (w 0x2014414882f072a 0x173c3f48777102a 0x140c2858b06aa 0x99c59e84d3166e))) (w 0x47 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123160269013145),(2,16309280983),(3,14794586003383372562438),(6,98967590600839),(9,98967590600843),(11,98967590600851),(13,657604719695413264),(14,9150517408498885935224),(17,614091710215605911503313797245),(18,8276094665860160089353458796740640),(19,557140119555420342278094463116),(20,9187573055923462799528),(21,1071980969685581992),(22,102816082485383),(23,1094477526070321287),(28,9187559539076595622088),(29,37783396393906147640672288),(31,65289410570967669760229511),(32,708166386717904347709156098079),(33,40047821143637916843475630610585952401),(35,7822338328240803946633),(36,136355885293748),(37,73450766941766754522996874),(38,963884132261617799),(39,8265145753853265944609),(40,1581239),(41,14832820430),(43,436899197472727065),(44,1080977167783157775),(45,8264983604474263158880),(46,932341341542989959),(47,12550856858),(50,1071953480082833547),(51,130857051480203),(56,6383294111765882896523),(62,14508844000472858901004305),(63,1008902535140999201),(65,5801232187299396441460599062470678),(66,113259361722383),(76,8265145765398272155791),(79,71939277553793149130899590),(81,1004398935513636999),(82,117659959230615),(84,71939572589096243238903976),(88,102816686727334),(89,10470252679),(92,136905506963637),(93,708186330525489717430808944659),(94,6957173539756478022558477596229657),(95,1085470326144606353),(96,1008892088638775327),(97,8781668105863780753577),(98,134702188298408),(102,569519823286596754498462802088),(104,1695927),(105,282270278373169389826809610246),(107,102815746982031),(109,1004415978682286248),(110,64987511238522682488291475),(112,8117409665079062012051),(116,534854176828936409132123234440),(118,1013431974969450649),(122,1017936125158047882),(123,19646778733835032893505553),(125,16376283314),(127,195611453197918226425913270294),(130,124259780894861),(132,126456051392551),(133,9150679541931815551110),(136,12550856874),(137,1071986468854546636),(138,98968060395688),(141,36574286124867380379582496),(145,8597191663976556691608),(146,64986551913254707258335368),(149,9187573054273859698856),(150,1094477526070583465),(151,105563586428961),(152,12550840490),(153,557131657406760469144823603345),(165,1121529912375025817),(166,108202698242195238399959087),(167,837755294678491163),(168,8301967174510170022033),(173,133603213615258),(174,614091710252490383104824172712),(175,123158188490785),(176,8855509136350538989740),(177,1121502421430018193),(178,6490960391267036498490452380942368),(182,1071980968611635346),(187,26125345419253054536899987026500122338348176130054),(189,6774550139003859338272456862588942),(194,12886179873),(195,1080949679992610849),(203,85772108693537),(204,105563586494497),(205,85772108308513),(206,1117015865776078881),(207,123155772473377),(208,1035933474257379361),(210,123155504037921),(211,72846267156495037344645295),(212,123158188392481),(213,932341891634372743),(216,8302034750497094869137),(218,1035934029718085774),(223,869295894964707473),(224,1008919572671488015),(225,134155586945236),(227,842272097908900008),(228,131945757810735),(229,4612122915974116999197),(230,873790146729820294),(231,873792345753075846),(232,1116976278525190177),(233,7969808679346279465096),(234,7195099482442398113937),(235,9150512907648506642489),(236,873791246241448070),(237,8855509118754325872774),(238,873797843311214726),(242,115),(244,810742502202245148),(245,1121528812796190873),(247,886440030015159618383001608271),(248,255039526444008785631066185753),(252,1116998822540869784),(256,71939609680754869359984774),(257,864774697379110967),(258,102816686727303),(259,71939572589096243238879400),(260,129757271941259),(261,239478555724302879372056982676053456799775627191435274),(262,105562780680225),(263,1121529913448865973),(264,36271648864092855810228258),(272,134155586724023),(276,1342104577746755594),(279,1094498968694907027),(281,101250895091998261088796686),(284,9039999093436503777450),(285,837765199746654346),(286,123160269340855),(289,8966158073946136985738),(290,1094477526070386822),(291,2454367173192523396179511424000022),(292,869295894494945425),(293,927847086555775009),(295,1094492921246458006),(297,16108069005),(298,1094501717474091146),(300,6899906536868456636566),(301,9150679567226287792326),(302,12885647424),(305,1950152650050027534),(307,10470006812),(309,8338932737844887019690),(318,108202661326189092844003375),(319,927841582420713487),(328,5030631862445970836595770831593519),(331,132506654679207),(334,1085491218207809689),(337,7084207325725359611937),(338,15503769766),(339,225331384312119664761597247502),(341,98967926169768),(342,73449401720558669591036038),(343,124258371461295),(346,1827031),(348,1080969473349779489),(351,1094501717608333506),(352,837769598330101906),(353,1035913683047817277),(354,1094507216173326505),(356,117659959230487),(359,282270278373146871828672757766),(360,58034195131010153336487958),(361,869290946961055897),(368,8855364976073895190575),(369,14899699895),(370,255044967790932804961032200217),(375,16174891181),(376,8486434621845811880075),(383,106114684493969),(385,1094492369276207272),(391,1761487),(392,124257364730029),(394,1071978770997633159),(395,1094498968627798199),(398,1116958684795822105),(399,98967590600794),(400,123709487783969),(405,1121528814340079785),(411,8966135550998654394514),(412,1116998272919207993),(413,102816149790735),(414,1445685720311447574),(417,7121285483449277431961),(421,819738701105192983),(422,131956563468463),(423,102266662387880),(424,100065758928919),(425,106390084357094681826557981),(427,136905372328105),(428,11437526291493953937430),(429,1884262),(433,75263897281644985362677856),(439,12618117929805699014681),(440,26296202859679909463449626),(441,80273610948709),(444,8782746399036191993780845001515030),(446,131955220938876),(447,8302034744449781211289),(448,10551893411576533925905),(449,8966158068998334627974),(450,886434589258986293865833160751),(456,54408192786748712834834463),(460,75262753434885380256178200),(461,16107307105),(464,13087760559),(470,963883583378350214),(471,463020707447420586979806666774),(472,1013423728632209553),(474,819708464334290969),(475,132504104444049),(477,15571148966),(478,133606166700233),(480,1035951069798907937),(482,83566574952471),(484,552152390571223962742006480927),(487,113263389532298),(488,8966158075046789603503),(489,106114483200145),(490,255042247670909137507758366745),(491,12550840499),(493,130857051988138),(494,225322014140726817328243908630),(497,15168323762),(499,10551947467966604615705),(504,122059683897542),(505,11946188883),(506,9150548930945954291766),(507,122059683405963),(510,5801326287066791774228020914806798),(511,123314123386405014953541657),(512,1062976520485191874),(516,133606166577325),(520,8892402606904496742573),(522,12470512453668838203410),(526,117661972979858),(527,8781650092015765037195),(528,1013428127350145184),(530,8855473083357954695207),(532,1071952929722081295),(535,1071980969685639307),(539,1013416031379914897),(540,136904298913952),(543,106114617417873),(559,123709487841433),(570,14508844018487257410486286),(571,8855256894083166642233),(573,1094477525533655194),(583,1013429226861772953),(585,1121520016837673154),(588,102815948316811),(589,67708074123674889355853998),(590,136905372786861),(591,963853891463290969),(592,463043376061025054576750100511),(601,12987070831177367224352),(602,963853889651302489),(607,133606166577322),(614,8191322754810400415879),(621,122059683897486),(632,132505044361386),(637,1825580289944514897476308764278790),(638,8966162581944348033224),(643,31435871654537908059422734),(645,5030639292805109064914716025225368),(647,279794095989347741577211330592),(655,8302034738949739716753),(656,2398328957001978265617),(662,121509860958346),(676,1080949682677350433),(678,8781460923237484789902),(681,1085474175374975149),(682,1843407),(696,1040445325188653191),(708,72845935015996678770720913),(712,34154552728566677006180377),(714,8965991420966634496134),(722,1035941169831927838),(723,9187577545776241746090),(731,8486322008206566809616),(737,2398346975798534291481),(746,83572548124705),(748,15101321294),(751,869290946692645017),(753,12618117929806504124441),(757,1121529912039489715),(759,1013416031379857553),(762,2312442300355490579888528234397714),(764,569517103203367493799298924576),(765,15089887040847405711394),(766,3449143),(767,299615645461810701747874029590),(768,3514655),(774,3449113),(775,3514649),(776,3547417),(777,80273610948699),(779,6494033124652764766344),(781,963870381855465495),(782,1022419930287661190),(785,9187573042176412975271),(787,14647165183078376472610),(789,73450729886136376067539078),(790,79171347030047),(796,16174669997),(797,9187523507529656582328),(799,3481903),(803,8486466157489234174016),(804,10551929459065653248025),(806,2548015),(809,3547447),(810,14315123807345938333762),(811,133605830647955),(813,130873119857255742324334617),(818,842272097640358027),(819,73449143448125039587704966),(820,3547457),(821,10551893420373029634070),(823,122060287959235),(824,34154552733070276633559054),(825,79172421238863),(828,8228211740457368486041),(829,1042418959786412277015595376678),(830,11437787536557365993494),(832,3481935),(833,133603750527158),(835,3187027),(836,12550815919),(837,106114214764697),(838,3449175),(840,3514711),(843,86441110935733452277014553),(844,1103480874954039442),(847,19647110820264355939172374),(848,4665464298171224018782924482805782),(849,3514721),(850,8523350641186648252554),(852,8781663602815117344928),(853,999917878961627271),(854,8781523983528879317165),(855,3449191),(856,132507124957233),(857,1094498968627798197),(861,134702725243034),(864,3481969),(866,106114214731921),(867,14206428078128464511811598),(868,96721223748140275230769184),(871,1040445325121503367),(873,1896081970556502072),(874,86441553801710807428620317),(875,101716906614955),(876,133605831188693),(877,26599578134303431016497166),(881,842272097908883612),(882,133605831123122),(885,878307482668359705),(893,72846562295392468492222624),(896,1245208),(906,123158188458017),(913,68009198638803042557984921),(914,15839584458),(915,15503966415),(927,123158187950113),(930,12483272794),(932,124258706907275),(936,8117526775161846710412),(945,9187491980682326450333),(946,819735405792378934),(947,102816082632846),(950,123617277192009961460531234),(953,1121515067424448672),(956,80273610948698),(957,1008886590141939808),(958,9187573055923462873301),(959,255045269985458178479815516191),(961,1099011914909532372),(962,1013431976445845649),(964,1121502421832769696),(965,16926990787607296603275286),(967,98967590600828),(968,11437274089914821189654),(970,1035951073960067174),(972,10201571352),(974,102816216883354),(977,1121502421430042769),(983,124259780747403),(986,86446424282631552240975886),(992,132506319282349),(993,1121499123834757255),(995,1099011914909606109),(1005,15033909344),(1008,59),(1009,1121530463943147702),(1011,106115221545133),(1015,15235530923),(1017,186),(1019,14430101679),(1020,16175128798),(1046,10551893420373096783894),(1051,86441406191725022686732313),(1059,9150620988537844391975),(1067,3383583),(1068,1121528814339891369),(1070,132504104575136),(1076,2941215),(1077,19647110820264355939139598),(1079,3449209),(1081,1071975473000079495),(1082,133606233923782),(1083,977399330331181209),(1087,98967590625448),(1093,3481959),(1095,74962256325246109491986630),(1099,3547423),(1100,1071974922706886791),(1102,11142297321521979711530),(1104,11806425149669892284448),(1107,134702725243055),(1108,8965991420966902775942),(1114,136904298954967),(1116,19647258394216945615552526),(1120,195),(1121,707150362641645626),(1122,80273610948732),(1123,3383607),(1126,19647073926779507122053142),(1127,2810167),(1129,2810143),(1130,26599578080272879938953242),(1132,2547999),(1133,1292563332980850710),(1135,9150593972441799458873),(1141,1071959527463968934),(1142,122060220686486),(1144,133606502359210),(1145,15973753039),(1147,927847080649941007),(1148,1085494517078286505),(1150,1094506666350182602),(1153,100616656593031),(1154,14508844000472858901004302),(1164,79172421296218),(1165,1035927975893524519),(1166,12550750259),(1168,7969898772231695442056),(1171,102816753819802),(1176,1693488165703065656),(1181,13872496542762075086873),(1183,130857051578507),(1188,1116999922856960055),(1195,1753174),(1196,8892402627248079364297),(1197,8191327264457946112150),(1199,9150670558927857172680),(1202,13872496542762007986201),(1203,9187577558973267247304),(1210,1094477526070509718),(1213,136905573990569),(1217,10551929440923711389721),(1219,1013431976714576017),(1220,134156727935186),(1225,106115221397657),(1231,1117026313418997970),(1232,1425454),(1235,589331096078066865362450088071),(1236,133603213631658),(1238,55616491349509745386070151),(1241,1818831),(1243,9150404794861318774800),(1249,74962440756647601322213550),(1251,10551929453568162258970),(1252,2515308503280075497729613917339700),(1253,13208413754460270772294),(1257,1892574),(1258,9187550532427432263849),(1260,8781690634858376061063),(1265,1974494),(1267,11437373169657520209951),(1268,1117025214578606280),(1270,123709823844559),(1276,133603213631642),(1277,26599578134303431016529945),(1280,4464548965583463874585),(1282,123709823844567),(1288,66498742309027761852973196),(1289,132504104468625),(1293,1117026313754542290),(1294,1121529913046163637),(1297,9150679567226287751366),(1298,1071983720075436198),(1299,8523395679932774531207),(1303,131957368840379),(1304,12550774938),(1309,71939646596776408078729384),(1310,9187564043776003088578),(1311,132506319446221),(1314,1121523315976560841),(1321,1121520016703463627),(1326,1121529911972421813),(1327,73450729886136926427553966),(1329,954876934080757954),(1330,8781668103664690380938),(1335,10551929453568162258958),(1339,869297543158374545),(1341,1121529913046376658),(1348,11437373169657520111641),(1352,1117026313418735794),(1358,102816284008602),(1365,1013431425616593053),(1368,133605831155925),(1370,12550791322),(1372,119311374639250),(1378,106115020095641),(1379,106114483224721),(1381,12214558774),(1382,1490998),(1383,990879889489027212),(1391,4827785482278861670450123736801302),(1395,8966135548799832473746),(1399,1116954837042126938),(1402,1612398074918617126),(1403,279794095952418218034696757270),(1404,131955220553758),(1406,1071983720074961031),(1407,8486511180284925698087),(1411,1080987069697228864),(1412,15033409632),(1413,1835104),(1414,16107962574),(1415,1687630),(1417,1966192),(1420,69521499588903459315114023),(1421,131956429406352),(1422,255042247670909129261354000398),(1424,255035295166715121084143968278),(1426,106115020071065),(1427,131956429406238),(1430,55012618834602977764950150),(1432,12987070831177165439005),(1433,132506319167658),(1435,1572928),(1438,30),(1439,8781460923787441963176),(1446,71937986160098704962682910),(1447,98967590600734),(1460,1071959528067948713),(1461,121510397894802),(1476,62568405207193859814269073),(1480,1013431975439237276),(1482,1013432525933666450),(1484,1004399485672153223),(1490,134705611301043),(1491,1013431976446140561),(1499,1121529913381609641),(1501,7896161342680993431751),(1502,56221839824645732097507474),(1505,1117015867252736089),(1506,7896134288640320413774),(1509,1818799),(1512,1121502422503882782),(1514,136904298733721),(1515,102816485163155),(1516,15503966383),(1519,65288783476248604570755208),(1521,136902150955161),(1522,128106460790951),(1527,1035941172315086919),(1528,74962256325246109491724454),(1529,869283245211238416),(1537,1179664),(1538,85772310077578),(1550,106665178693807),(1552,10588822942266880737311),(1555,6899911046515666509959),(1566,1040437629345456297),(1568,1013416031379914905),(1574,102816082665619),(1579,927840490828922958),(1580,8486430115490425069607),(1582,1008905284121591904),(1589,11437373169657520111647),(1598,23878056036510077672480790),(1601,1035911484024561697),(1604,16644989123),(1605,1099011913835569335),(1613,1121530463808970936),(1614,1121530462734844057),(1615,72846562331426214521618608),(1619,1094498968627724434),(1622,106114684526745),(1624,1121529912375124149),(1629,123708011618457),(1633,136902151151776),(1634,13208377720163478675494),(1635,9187491980682326179997),(1639,130855441146029),(1650,242),(1652,2031736),(1653,12550856883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x268427780c30199 0x146c13883850a06 0x197c2e5814b06be 0x118c3f982fd0d5e) (w 0xb4438b861f10ae 0x6142e189c711aa 0x1eac2698b370bce 0x20a41ca8b3d0c36)) (q (w 0x2682035c00512ae 0x53c4148ab5075e 0x1eac30d806b0282 0x2cdc0c283550b9e) (w 0x99c0028023167a 0xc1c18284788047 0x1c1dc86c90d2a 0x23c044808d1342))) (q (q (w 0x11140bd8413081e 0x1fcc34686810cbe 0x235430f862110ae 0x2fbc0a480fd0daa) (w 0x1ffc3a188310f72 0x614011878d1002 0x2cf426984d9166e 0x134c587800512ae)) (q (w 0x1c11a89a8800f 0x8c122862a8047 0x1fcc00389f90166 0x1418b87f2800f) (w 0x2cb2011c00709e6 0x19c44781130afe 0x7741c4838b046e 0x57416c82b70f06)))) (q (q (q (w 0x2f940f984f30bce 0x582033c0050706 0x1ae27985e704b6 0x1acc3e085270605) (w 0x97a044c4f3000a 0x1884113863f0392 0x1ebc04780410486 0x268427980050bb2)) (q (w 0xc0a020c4d307a2 0x1043e08089058a 0x13cc00287f30d66 0x61459e80070046) (w 0x2f441b44005966e 0x13c1cc818f000f 0x13640c0819b034a 0x10604c80028047))) (q (q (w 0x179c14582850a99 0x1bf40c887d68133 0x134c11882388167 0x1b840c686dc8287) (w 0x68c0c88708828b 0x7bc40a4145828a 0x21545f789ca828f 0xd6c0a385cf1046)) (q (w 0x286c2d68988828f 0x53e4788ce48293 0x33920aec4f30171 0xadc67241618562) (w 0x68e2d58ce482f7 0x33920e4c59b19c9 0x13cc67241ef8b32 0x8e64548ce4846f))))) (q (q (q (q (w 0x3392121c59319c9 0x10646724245882e 0x97e20d8ce484b7 0x3392133c5a919c9) (w 0x188c672428f857a 0xade4cf8ce48563 0x339215dc97519c9 0x1df467242bd9436)) (q (w 0xb4643a8ce4858b 0x339216bc6d919c9 0x288c67242f78dca 0xc9e5588ce48647) (w 0x33921a0c7e319c9 0x2874672434991fa 0xe161de8ce486ab 0x33921ccca9119c9))) (q (q (w 0x297c67243b989fa 0x101e6448ce4877b 0x3392207cc8b19c9 0x2b9c672441394ba) (w 0x10666538ce4882f 0x339220dc4bf19c9 0x10246724423976e 0x42e0858ce48813)) (q (w 0x3392213c65719c9 0x11ec672442d8b2a 0x10d633d8ce48867 0x339221dc68319c9) (w 0xc0c672443d8bd6 0x111e6588ce48607 0x3392226c6b319c9 0x83c67243d187a2)))) (q (q (q (w 0x113e3e38ce4841f 0x3392228c50b19c9 0xbc67244538cce 0x115e53d8ce4805f) (w 0x3392025c04b19c9 0x8bc67240b98172 0x4b60968ce4845f 0x3392095c12b19c9)) (q (w 0x56c672425584aa 0xcde19b8ce482b7 0x339215fc2bf19c9 0x93c67242ad855a) (w 0xc5e18b8ce4849f 0x33921c1c38319c9 0x52c67240298052 0x19e0338ce48297))) (q (q (w 0x3392035c06b19c9 0x1467240898112 0x50e0a18ce4800b 0x33920a4c14919c9) (w 0x26dc376415d82ba 0x846108857c88bb 0x1b145638ac50dc5 0x120c02984e488c3)) (q (w 0xd3451d446589a2 0x11be11b834c88cf 0x77c2b4822b040d 0x5415187ec88e3) (w 0xa6430b4473801e 0xca4197801288f3 0x86c16d801288f7 0x1d5216dc36b06d2)))))) (q (q (q (q (q (w 0x33c1f1419b8336 0x11f65e28806819f 0x307223fc57313b1 0xa8c3bd43a18742) (w 0x24e0d480930903 0x1c52241c4eb0351 0x9ec03e448789d6 0x15b426983148923)) (q (w 0x128e06880d5022e 0xc54001802d0fe5 0x45c052856d0946 0x1de2052c0d501a2) (w 0x35444c841f0c26 0x2942b6845509aa 0x246c0c98490862b 0x107e3a986f71056))) (q (q (w 0x15b426a87f7013d 0x29422a8107062a 0x27c439810e813f 0x29422580d101aa) (w 0x2c84390409f8ada 0x2963dc88490fbe 0x4e1e98b250025 0x144004830f022d)) (q (w 0x18c03980ae81ab 0x21dc24281ad1636 0x21dc039816b002a 0x45c00a81210252) (w 0x144004810f035a 0x49c4c9407381aa 0x4860288009021e 0x48409f807108f5)))) (q (q (q (w 0x144004810f035a 0x1344001407180e6 0x49e2738b1a8243 0x264a094c12100a6) (w 0x240878071023e 0x59c093407180a2 0x874144813f0242 0x6b419786c506ca)) (q (w 0xa0c23d8992823f 0x4a40048051165a 0x1a408f8063035a 0x43c06a807300e2) (w 0x4c0288009022e 0x3540398071023e 0x1440048117021e 0x264c42e847a8027))) (q (q (w 0x2408781ad0026 0x3cc1ac401380a2 0xc6c61380b080c7 0xad426b406983c6) (w 0x1ffc2e787e880e3 0x35614b83ba80e7 0x274a08bc2670719 0xa34136411f856a)) (q (w 0x49e19381c28243 0x225c1b0842902f9 0xad45e541298cd2 0x1a43e1887e835b) (w 0x3140a182c080d3 0x224532421d85b2 0xe241c58323079e 0xad420c821d0386))))) (q (q (q (q (w 0x8dc2b585550bd2 0x7f40ff82d10432 0x7f6004800b054a 0xf64272821d0831) (w 0x99c2df838d14a6 0x7f41a085290256 0xb4410c82370ad6 0xa940ff800f0016)) (q (w 0x8dc5ec82008257 0xad40fec12b0ad6 0x106421e806683ff 0x19e21d8237082e) (w 0x57417b8c9f00d5 0x3d406d826502f6 0x10ec03380110096 0x7fc0fe84d307a2))) (q (q (w 0x86411b856b0402 0x12e09582a505a2 0xa3c21380cf02e5 0xf3c29681cf020a) (w 0xc5c53280f506ee 0x2dac3a84067856a 0x6bc34c406b972a 0x16c2067c17102e6)) (q (w 0x33c16b8aab0a52 0xac030806b03de 0x54008893f066e 0xad4269800500ce) (w 0xb4410c82370ad6 0x12c0fd80510256 0xaf2015c9d3054a 0xe3451282ed0c76)))) (q (q (q (w 0x12e11b856b07b6 0xaf44ea802908cd 0x106420e804b082e 0xefc1d183cf0022) (w 0xafc20d838d073e 0xdd411b856b07b6 0x5cc00240298056 0x94c028816d0bd2)) (q (w 0x96c21e84310442 0x53c162845704ce 0xa416b82f70ad6 0xf341dc404b846e) (w 0x2fc429d8037039a 0x8dc2b5856103be 0x241d6406186ea 0x106c12289ed079e))) (q (q (w 0xdd42b583db057e 0xa416b83890056 0x28141d64067846e 0x53c59989ed134e) (w 0xdd42b583db057e 0xa416b83890056 0x12c0338149046e 0xbcc233841680d7)) (q (w 0xad422d8bf10a76 0x1ac2b0806103be 0xf6c15f841b029e 0xe2401583750ad6) (w 0x12c11b802905ee 0x27b41e7404b80ce 0xafc20d804b0022 0xac1ba856b07b6))))))) (q (q (q (q (q (q (w 0xa611b802905ae 0x298a025c4491775 0xee2030c375073e 0x7bc15e88b50b7e) (w 0x12e01582370096 0xdc01a85c11779 0xee40a183e30016 0xc0c0e18bbb075a)) (q (w 0x2e44ea88b509ca 0x12c01582370ad6 0xeac12f81dc806b 0xaf43528bbb0732) (w 0x44c2008387006a 0xdd411b856b00c2 0xa4392806d0056 0xb5c4f6811280c3))) (q (q (w 0x15ac030838b064e 0x9b45324061846e 0x2bf401b857f0112 0xad41d683b90012) (w 0xe24015856b09ca 0x15041c5834913da 0xc9c16b802900c2 0x28145dd4037846e)) (q (w 0xf7c0258035057a 0x1840158375071a 0x4411d4035806e 0x31451d8419062e) (w 0x161c0e1821304ca 0x28941df83a30692 0xac11b856b070e 0xa4030824d0a82)))) (q (q (q (w 0x23cc01a4029806e 0x482014c56b0052 0x6c2015c57303e6 0x184c461403589a2) (w 0xde0aa8153067e 0x34403887ef062d 0x7d422885e88097 0x12c030c10d05f6)) (q (w 0x81467580d100e2 0x144118845300d2 0x33ac15a80608097 0x1441188069040a) (w 0x5fc078895680c3 0x23c0a386b5112e 0x3ea033c5d91626 0x27a41c4841d1386))) (q (q (w 0x17a459e870100ce 0xc5c277853f0a86 0x504025802900c2 0x114c0348ceb01a2) (w 0x12e11a89a10462 0x12c481831910fd 0x4442298231040a 0x200a025c15502a6)) (q (w 0x3fa030c7130c92 0x2262033c18d060a 0x8b459f40698ace 0x108c11b815d04d6) (w 0x77c054406b8bce 0x22612d838c80db 0x20144d084a10ea5 0x344675812d0fa2))))) (q (q (q (q (w 0x1c5a054c7f300a2 0x110c24b869306f2 0x20541f2839509ae 0x22c06940b988c6) (w 0x29bc1758c6b010e 0x2a7444b86531342 0x235422181410d26 0x34a062c073067e)) (q (w 0x29bc1758c6b00aa 0x1cc44b8653138e 0x31c19e835e819f 0x1a1c28284150af6) (w 0x92432a84ef0fa2 0x300c25c85e107c6 0x13742068735080a 0x1ad42208b310816))) (q (q (w 0xe5c06786930d4e 0x176441280c50726 0x209c3a9861b0172 0x1fcc19f82b5102a) (w 0x172c231883103ce 0x85405487ab0432 0x125c00140c580e6 0xd9c3e8850f0406)) (q (w 0xaa45d2834d1342 0x1fcc2bb8829018a 0x171c2e5821303ce 0x85405487ab0432) (w 0xa41c2849a818b 0x171c13380c508de 0xad410c82150b96 0xeea062c7f30aee)))) (q (q (q (w 0xa6c20f40c78a56 0x89413888cd166e 0x246c38b83c301e6 0x20544d080030936) (w 0x34641287ab0aee 0x8d4134828b1231 0xad42f3882501a2 0x1d4c1e280b881a3)) (q (w 0x2e63d585d9092e 0x171c05c826701a1 0x20a43f982b50152 0x2da205cc0c5018e) (w 0x246c57b40d18bce 0x3444d080d38f56 0x1f443d5871701e6 0x3461988325066a))) (q (q (w 0x31c06880b90b95 0xad440a87f3018a 0x36e2f388ea8173 0x225c067808b14dd) (w 0x1d4c39a8b310d4e 0x102c3e886f7037e 0x1c5c079846b01a6 0xad440a88250006)) (q (w 0x268448d87ab067e 0x186c434817c81a7 0x17643a9808f029a 0x36c4d0883101a6) (w 0x2e43d5851b043e 0x31c41480d10152 0xad440a87f3018a 0x179c51e832a8153)))))) (q (q (q (q (q (w 0x1ac446640b98a5e 0x179c3d5891b01e6 0x1d12062c7170fa2 0xc944188587077a) (w 0x14bc15a8815018a 0x179c054882b10b2 0x14bc06a40c58f2e 0x2e400180c4818f)) (q (w 0x31c3f580a91056 0x20ac1ab80a91056 0x6343a940a98152 0x2aaa062c7d10e2e) (w 0x125c2e584ed0a66 0x1cfc063c335000a 0x6043f58789018a 0x1dcc06340d18152))) (q (q (w 0x1752069c003092e 0x314198836d0536 0x2a40c080d101a6 0xcc41b440a98fd6) (w 0x62c3a540d18302 0x34e0a2870f0dda 0x35612e818d1679 0x1bc05340f58e02)) (q (w 0xf1c05a80b70062 0x131c55580470a66 0x134c4bd84ed04ce 0x34407a80a88063) (w 0x1d343758710808f 0x10404980a0814f 0xc032826d1732 0x64400d40658bce)))) (q (q (q (w 0x3c00a87cb016e 0x13b40638b3d02d2 0x3a409e80c900ca 0x99c111821f027e) (w 0x25ec3b982b10b96 0x6040ef81e1056a 0x11ca00ac047066a 0xa2c5c4401b8032)) (q (w 0xc0c0807100fe 0x560238015092e 0x11e00183a10fe5 0x8d41a682430689) (w 0xa3410f85c70fe6 0x11e19a8003008e 0x6bc06385cf1001 0x172c10f8c41000a))) (q (q (w 0x2a419a8047092e 0x3ac17c82c8808f 0x39c0b6816e80cb 0xbd41478ceb174a) (w 0xa402381e10bce 0x13842e38213000a 0x87c2e5848d09be 0xa2c4d0407f8436)) (q (w 0x1fc2e785f9014a 0x87c03285cb08c6 0x2a413882130436 0xad42698047002a) (w 0xcec01840658052 0x129460183e90366 0x110c222840308c6 0x187c310868d0d02))))) (q (q (q (q (w 0x3c405c80831626 0x2004411881317de 0x1fcc2e78701167a 0x134c02380150152) (w 0x1940028029056a 0x300c2018b12802b 0x17bc42c85d90063 0x562f380150662)) (q (w 0x173c38080571075 0x42454487b880cb 0x49a03fc5cf0e02 0x15c3af4083856a) (w 0x5441d80a90127 0xad441180470e42 0x2722023c0a90b9e 0x28603984b1095e))) (q (q (w 0xe62052c2370731 0x20c2054c8550cfa 0x20ec05ac8230126 0x11c1a0878f0286) (w 0x1fcc0f2844d0152 0x2a641180f305be 0x1f7c182818d0251 0x1d0c60181e7087e)) (q (w 0x222c1f383810a12 0x20c4349868f112e 0xa141be40b98bce 0x11c3c780cd050e) (w 0xdbc20688550826 0x1fcc0f280b9088a 0x204c42480f305be 0x225c1fe40b997de)))) (q (q (q (w 0x9c435a87df06da 0x23c13e806705fa 0x1e7c084807f0efe 0x134c3af88130172) (w 0x2a427780b51076 0x3cc16f88310232 0x1e7a033c8491046 0x1d7c40980b904fa)) (q (w 0x20ec32784d31116 0x8dc05a884900ce 0x19e15a882309de 0xc0c3b383ed0185) (w 0x11342f382af0622 0x129c222407f856a 0x1d7c4098bef0cd6 0x2d441d84d30052))) (q (q (w 0x1804348807f0f3e 0x3cc03380a90ca2 0x1fcc41882b51046 0xfa425282a680cf) (w 0x722054c08f0466 0x79c11b83bb1262 0x21bc17382e90552 0x1fe419140b58bfa)) (q (w 0x1fcc118887f06aa 0xa940fb800904aa 0x23b451382bf07b6 0xad41d5856b046e) (w 0x8b4128814e8173 0x97c22d406b80d6 0x30e081848b056a 0x31e4e381411569)))))))) (q (q (q (q (q (q (q (w 0x2e401983ab0549 0x18e0f680628067 0x28205cc2b50479 0x16ec26e84b30596) (w 0x215c1d9886f0d3a 0x271c46a83710c3e 0x32612f80dc8143 0xb3a066c07309f5)) (q (w 0x1cc1ff40d180e6 0x39e039820a81bb 0x5da012c0730049 0xad4226407380e6) (w 0x46008801281d3 0x1b2009c0c10335 0x11ac172406d8ade 0x3d61f281468183))) (q (q (w 0x57c09781510331 0x225c06341058302 0x43607e84430d26 0x14242a582630d69) (w 0x12c002411389de 0x12e3f9805100be 0x63441a851f0e39 0x1fd40c382b9032a)) (q (w 0x1ca02fc7d90eb2 0x47405d84430042 0x194430786010d22 0x332010c0ef13ce) (w 0x15408e80bb003e 0x19bc242810e803f 0x9b2039c2b511da 0xa0c0d440998132)))) (q (q (q (w 0xf40e9410f850a 0x284c57c4119820e 0x63c26c81a50302 0xf4c003411d861e) (w 0x47608e8700800f 0x48616e82d501f5 0x49e3a6818b0de1 0x1ca094c18106d5)) (q (w 0x14401a800f0032 0x1bc16d816a8033 0x1cc5eb877a80e7 0xa5414d8c5d00b6) (w 0x227432682e88257 0xcc4198aff025f 0xc2c0958131044e 0x9c40288cc31072))) (q (q (w 0x6462e875501de 0xa5414d87011342 0x60409480190fb6 0x6b408e8051159a) (w 0x16f42318ba68033 0x147417488c70d96 0x1d044e9873b03da 0x2b3415a818301de)) (q (w 0x64009870100a2 0xce59e81ad1342 0xca08ec2b5130d 0x2b3421c87410616) (w 0x60459e818300a2 0xce38080190026 0x152415085890841 0x60c397811d0066))))) (q (q (q (q (w 0x60400c8013167a 0x131c21040198e02 0x65c38081270302 0x6942748019034a) (w 0x660c082b50032 0x752019c18108be 0x6208ecb2507a6 0xbfc00c41278d8a)) (q (w 0xa5415581c68253 0x4fe08389ac8257 0x4fc0ee815500e5 0x474095832901c6) (w 0x4a414a81270302 0xacc1a140738032 0x640398153002e 0x5e0948295024e))) (q (q (w 0x2b3c039c4db00a5 0x4e405580ad10ee 0x38c15a8103024a 0x21dc15a8072815b) (w 0x4e409a81750156 0x2b40ee801100de 0xd3c19480e3027e 0x60400c811d002e)) (q (w 0x460948295024e 0x7a45a7818918b9 0x6043628017958e 0x4600880330032) (w 0x44194818106d1 0x41c01f40118032 0x64c3af40198912 0x2cf2039c83b0e0a)))) (q (q (q (w 0xcc58480110c5a 0x46019801100e6 0xe3400683a51241 0xce007807700ea) (w 0xad401e86ab015d 0x60415a84830302 0x60415a84870022 0xad424340738022)) (q (w 0x6203ac0110302 0x3c2768aab02d2 0x4dc07280328033 0x6a401e8119027a) (w 0x1cc03a81070032 0x57a00cc0110302 0x60415a801909d6 0x68441940198022))) (q (q (w 0x3407181748067 0xf405b8479053e 0x3c43b80770302 0x6424281a902be) (w 0x5640b840738022 0x2bc0058009005e 0x6a40af80770302 0x98421a863c8013)) (q (w 0x1ec28e81ed166e 0x2c08f80328017 0x1cc02f8009159a 0x122c0ce82b500a6) (w 0x2544d080b704e2 0x60401e80af012e 0x57c007887700ee 0x6424280110352)))))) (q (q (q (q (q (w 0x66401a80d28013 0x4400487150017 0x1b5c1374009801e 0x27c22c400f84da) (w 0xbe0e887dc8033 0x5c2005c0a70015 0x5541fb806f00a6 0xce3f98181056a)) (q (w 0x8e40a980df0191 0x1c543f980090902 0x26008801b02be 0x57c00480330351) (w 0x2c19080098022 0x145a004c0090022 0xc0a005c213043e 0x4615a8299053e))) (q (q (w 0x1e6415a849f0e31 0xad425a88148037 0x6e585801b08d6 0xce49386bb0b91) (w 0xd611a88a70b4d 0x33a201ec2b512ad 0x1ee202fc03d08da 0x12c037c5cf00ce)) (q (w 0x18e401a831e80e7 0x20ac142867280eb 0xd403a82070606 0xd6c1d789a1046a) (w 0x1cc3d588050052 0x134c15a85e701e2 0xd60258015007a 0x9f417582a907e5)))) (q (q (q (w 0xd459e407383da 0x6c231805f0fe6 0xc0a03ac70103ca 0x175439a844707a6) (w 0x1d423182b5018a 0x1bc0f2801b002a 0x6c02f804b0306 0x6e3808b3d00ea)) (q (w 0x103a02fc82d1341 0x178c4b285a1081a 0x33ac32d86930da2 0x177408d40758626) (w 0xee189803b1402 0x1de2f3823715bd 0xc7401d80670769 0x2e415a89570036))) (q (q (w 0x29421782388077 0x1dc07483a907d6 0x24ea033c5e7046e 0x21bc20680fb0b42) (w 0x27430f86db0472 0xbc40da80c700f6 0x7a04ac2b512ae 0x180435187b506a6)) (q (w 0x18c3c586510c1e 0x1e5404a89a10212 0x1fac3e8883100ce 0xc2c59e80570eee) (w 0x1c4164831d076a 0xad405c89570036 0x7e01d87f3067e 0x1e2c30f85010da5))))) (q (q (q (q (w 0x1dc4198755138e 0xdbc220838f094e 0x20942eb85cf017a 0x20e43d680f30616) (w 0x255c0f2801b003e 0x17a00fc2b50172 0x63c59e403b818e 0x1eaa00fcb0b003e)) (q (w 0x1d459e405f80de 0x17c0288b370fe6 0xdba033c03d19d2 0x20141ca803b11a6) (w 0x1fcc0378b3d06b6 0x33a407982df09a6 0x7c01e80670052 0x1d606a80c480cf))) (q (q (w 0x31203bc06700a2 0x17fc4d0409580de 0x1cd41db843f1626 0x17544028183072a) (w 0x134c0378b3d06b6 0xc2c15a82c912ae 0x33a403b8095159a 0x1c0400f80670052)) (q (w 0x12e02580b8803f 0x249c21581230b8d 0x10344fd81410066 0x6c15a87f30826) (w 0x2ae2019c01f0346 0x104c26f84e101c2 0xcc00287f3006a 0xf40f2801f056a)))) (q (q (q (w 0x72c48e802080cf 0x20943d588310406 0x19411887770fa2 0xf400d87f3067e) (w 0x12c03382b50606 0x8600f81e5008e 0x284403c88c10925 0xd426f84e1091a)) (q (w 0xc0c01080050fe6 0x7c15a804700ce 0xe54086402183ca 0xf2c08b40359342) (w 0x57400f403d948a 0x860108b3c80cf 0x8203bc06f0ea5 0x173c049402180ea))) (q (q (w 0x1e615a895700eb 0x8dc204803d0681 0x19c18180790fd6 0x14426b81e5008e) (w 0xf615a801f0042 0x19641280650ea9 0xf615a8957007a 0x260c154891b11b5)) (q (w 0x1ab40a083451342 0xc7c3f98a310462 0x1d43a987eb0066 0xb244ab85e7076a) (w 0x7940238051056a 0x194010803d003e 0xa4019c2b512ae 0x20141ea8034807b))))))) (q (q (q (q (q (q (w 0x1dc3f9806f06b6 0xcc269803d00be 0x8402889570036 0x58c1b1401b856a) (w 0x8c00981a5009e 0x6c0c08021003e 0x84661801e8047 0xc0a019c01b0302)) (q (w 0x2b1c601403590ba 0x1dc0c580330606 0x6040f28023002a 0xad401080510036) (w 0x256200ac701003e 0x54c5eb401b8bce 0x861438470803f 0x255c0478a6f1599))) (q (q (w 0x58417a4023856a 0xce00a81fb0632 0x5419681a31935 0x6c04481dc807b) (w 0x5243a48a3f08fe 0xfbc47c401b846e 0x1274181402b8056 0x79402382b5007a)) (q (w 0x13e142806c807b 0xad459282d30605 0x26c229405f802a 0xaec00783450202) (w 0xcc675804d0162 0x5415a85e703f6 0x1c4203801a801f 0x1b8a00dc0150006)))) (q (q (q (w 0xac203801b0822 0x1fcc00a80030bce 0x10404c401b80e2 0x5400182b50bce) (w 0x1fcc00d846e8067 0x3a200dc0150006 0x282020c7f3046e 0x1d9423481411292)) (q (w 0x2d3415183730ef2 0x742198553189a 0xc0c11582870d9e 0x179c01580410cca) (w 0x794038800f12ae 0xad400a80030fe6 0x2c0d5401b8036 0x2e21685e70752))) (q (q (w 0x54001801b08dd 0x784219401b8fe6 0x7c55c814a803b 0x13600a82b50826) (w 0x54001803d08dd 0xbc200dc01b0fe6 0x36404f815704b2 0xf5c4538a9d01f6)) (q (w 0xf600a81e103c6 0x55a032c22b0221 0xbc4103879d189a 0x179c181822b00ca) (w 0x1d9a033c03d056a 0x1c4033823501ae 0x1b63f980150006 0xf5c344406f8036))))) (q (q (q (q (w 0xc033807080eb 0xe6a033c7f3002a 0x1941038021050a 0xad4181822b0bce) (w 0x54001801b00ea 0x187415640778fe6 0xdec3b3809d00f3 0x22609682f100fe)) (q (w 0x6c037807100ee 0x6e00a80030fe6 0x8ac0b2806b11bd 0x3c3f687d30bce) (w 0x6c00a80030fe6 0xd8414086f880d7 0xac46f8033106a 0x1ac371804703e6))) (q (q (w 0x1b5442b865f0082 0xad440b8737020a 0x1eb43aa88250fa6 0x1fcc0f28071001e) (w 0xae00d80150006 0x9c414981a90d3d 0x50446f846f0ae2 0x1f4c00e804d085a)) (q (w 0x3c3d680fd0fda 0x5400187f300e2 0x6c3aa82b5102e 0x8ac367400f8056) (w 0x3c2198c5d00b6 0x6c3f980150006 0xac005802b00e2 0x1fb43f980150006)))) (q (q (q (w 0x1b4005c0710036 0x3f446d89c6801f 0x1eb408781e70552 0x194103805d068a) (w 0x31740a0805b0456 0x1d5403885e70866 0x1fcc03a82b5102e 0x3c04480150006)) (q (w 0x5400180710016 0x101a005c01b0fe6 0x179c3f386ad0666 0x30f4181400f802a) (w 0x54001800f0082 0x6e15a87f30016 0x7600a868b00bd 0x85c07d80490275))) (q (q (w 0x36c60280d90196 0x6ac0ec8239153a 0x11c1978289080e 0x6c1788067007a) (w 0x7402881e500e2 0x5400187f30016 0x2e6108a6e8007 0xc0a00dc0290005)) (q (w 0xad401081a7051a 0x176407a8b128043 0x13bc30f86af0042 0xad44ab807f018e) (w 0xc03a804b159a 0xfa010c01b0fe6 0xdc0b3838d005a 0x10cc26284c71182)))))) (q (q (q (q (q (w 0x8424b804709da 0xc0028015035e 0x2c3a010c7f303ca 0x255c269835b0792) (w 0xad4001804b159a 0x8601089a10036 0x177c00e800f0e45 0x3e00180150376)) (q (w 0x6ec15a829d0069 0x331200ec003002a 0xd6c5898261072a 0x1884357863f0212) (w 0x1764011808f0c3e 0x6c00789a1003a 0x1440dd8957158a 0xc00a82b50042))) (q (q (w 0x257a010cb3d0fe6 0x101c24785e70ab2 0x8e00a8003092a 0xc26285b1089d) (w 0x13b402480828057 0x6443ef402b8056 0x841068c030b9e 0x28c0488078805b)) (q (w 0xb402783030ece 0x101c02582b500fe 0x1fcc001800500ea 0xe54054402d8036) (w 0x2b3407e820d0166 0xad401089570096 0x4402183028067 0xc00a82b50bce)))) (q (q (q (w 0x482008c0210302 0x4400f8bdf16d6 0x2fc2768aab008a 0x60400a82b50046) (w 0x4600184070042 0x9e428380a915dd 0x4241ad8b13072a 0x3f40478011166e)) (q (w 0x12c56682b512ae 0xcc00180050fe6 0x4600d802d1342 0x60400180e90055) (w 0x442ec401f8042 0xcc4d040118006 0x28bc64e83a10266 0x179c0a182ef199e))) (q (q (w 0x199429682b50606 0x143f9804d008e 0x125c27684d303ca 0x840c080150022) (w 0xc2ec801b0006 0x11840184005967a 0x54562801d0bb2 0xc00280210302)) (q (w 0x13bc3bf835a8023 0x44656801f04e2 0x255c0288acd0036 0x176400789a1056a) (w 0xc00280150fe6 0xccc33c400f967a 0xc2698005001e 0x2f2c001c2b5002a))))) (q (q (q (q (w 0x3e00189d2800b 0x92008c36f0e1d 0xc342fd801581ba 0x144d0401b87f6) (w 0x7607c817c800b 0x1c9a00fc00309c9 0xc1fc40218006 0x9600189e28047)) (q (w 0xae43b895b0719 0x2e9a00ec08d0039 0x7b457a402d8006 0xba416380d08063) (w 0x1540f6808b05d6 0x64001802a8067 0xc1c6839d10ee 0x5e4019817c8033))) (q (q (w 0x1ba2015c8970ca6 0xb62018463005a 0x18a019c0031365 0xdba01ac6930ca6) (w 0x13aa01bc063119e 0xc22d403d8006 0x10600184cc807f 0xfc2021c003130d)) (q (w 0xc5c840458006 0x12600184da808f 0x9a025c003198d 0xc1fb40278006) (w 0x13e00180ec809b 0xb8a02ac0030ec5 0xc104405b8006 0x17e00186fa80bb)))) (q (q (q (w 0x1e12031c00306fd 0xa5401340038006 0x133c10783e10606 0x11c02980390a6e) (w 0x2f5402580430f46 0xe6138805e804f 0x255a021c2570401 0x9458d40478012)) (q (w 0x196127801880bf 0xe2008c6470021 0xe9c02040398fe2 0x19e2a882108083) (w 0x5200fc053003d 0x8c43f9401587f6 0x1ae11c87f280a7 0x1fca036c1550fe5))) (q (q (w 0xd143f9406f82a6 0x1d61a387f280e3 0x33203bc7e10451 0x1b8c3f940798fc2) (w 0x16e02d87f280ff 0x1fca041c7e10be9 0x8bc3f940898f82 0x2460ad87f2811b)) (q (w 0x1fca049c1310fe5 0x1f84067409594ee 0xee01d87f2812f 0xaa04cc4990fe5) (w 0x740eb402b8fc2 0x3f43298c6b012e 0x25e1338966803b 0x2a008c0110fb9))))))))) (q (q (q (q (q (q (w 0x158c011409b860e 0x2b1c62b402380f6 0x1cc222409d8f46 0x2560db809480e7) (w 0xd7204eccc30139 0x9cc13a801b0eda 0x5632f869d002a 0x67a001c4630005)) (q (w 0x317200bc181002e 0xdac0d282950722 0x604661801717c6 0x27e0c087a30037) (w 0xcc40cf89930349 0x5a00dc01b013e 0x604661819f0f46 0x1c5f181a4802f))) (q (q (w 0x1c4a003c181002e 0x1ca00bcc590f22 0x9fc0be4073872a 0x110c3498897003a) (w 0xe0c02181e7071e 0x142b58237167a 0x1f5a00ec95703ca 0x1d2c3d087cd03e2)) (q (w 0x1a5c62c85908087 0x10e021870e813f 0x231c13f808f002d 0x228413c865f10d6) (w 0x2ec0e58078802f 0x11f4409805700c2 0x215c306876f0e26 0x21c045808f0382)))) (q (q (q (w 0x2284435865f0cc6 0x15e164895704f2 0x29bc43588570029 0x20f43c0884f0f66) (w 0x16441a880d0e3a 0x56164895700ae 0xb343608067029d 0x18840e282270482)) (q (w 0x20b463e84751172 0x1413c84ff011e 0x1c4c18287a680af 0x16402b847680b3) (w 0x2cf40028b07002a 0x9438a811f0592 0x5458340578b66 0x2d430f40158e2a))) (q (q (w 0x1e843e687dd0076 0x149c1dc4061967a 0xadc0a48389001a 0x1c4a033c2370112) (w 0x1844404876f01ce 0x21c0478669112e 0x103422086db0d26 0x7400a806100ce)) (q (w 0x1c5402b83391786 0xb244ab8b3d000a 0x19c200ac029023e 0x1e9a00ec08f1632) (w 0x215c00e8713013e 0x10c59388a10cbe 0x2c4c38a8005002a 0x1458c8c7c803b))))) (q (q (q (q (w 0xd2c1828aca80af 0x1413c80570e02 0x1d1a02bc0591626 0x2c1c02b8709060a) (w 0x9438a8015003a 0x20c0008076803b 0x17f431382eb0c66 0x1a8430f86c7047e)) (q (w 0xf14180869703da 0x23dc3eb80430612 0x1f543d087cd0e1e 0x140f2874b0ed2) (w 0xb0c0d980388003 0x10940f685b70ac6 0x197c1ae8acd01fe 0x5c290886b10ae))) (q (q (w 0x141a8808f105a 0x5400e8001161e 0xc143804017967a 0x540008017159a) (w 0x1f5c01a80108003 0xc22140118e1e 0xe5417486510d22 0xbc0088c8303da)) (q (w 0x92c164804b0672 0x11c0c28acd01a6 0x7400081810012 0xcc02d8005002a) (w 0x13bc01880228003 0x42c300808d02fa 0x13403486b50ca2 0x424601802b05d2)))) (q (q (q (w 0x79402d800506b6 0x2c32001c0050a42 0x91c6744011804a 0x140778109161e) (w 0x5e2328010802b 0x2b3402880151679 0x40288701002e 0x1cc0024017801e)) (q (w 0x1a34357835b003b 0x1441b861f0bfa 0xb8417e84368047 0xbe482800b04e2) (w 0xbc04281bd0139 0x72017c05118b2 0x1c6c2fe868d0d5e 0xbc01d80230c3e))) (q (q (w 0xb244ab8011000a 0x940078051002e 0x2fcc01340238002 0x1d3c3ac84030dc2) (w 0x4426c800f0046 0xf52011c001004a 0x1c343d887b3005a 0x9401187470f4e)) (q (w 0x5c4ab8011000a 0x46007800100a2 0x3c0008051002a 0x110c2da814c802b) (w 0xac00586930d6a 0x1c6c04781ed072a 0x1400a87130e3e 0x5c164895703ca)))))) (q (q (q (q (q (w 0x44007800100a2 0x1d5c01b875c8017 0x1400587090b4a 0x4400b8957001e) (w 0x1ec41fa8b1c8017 0x1d1c13f87a70e1a 0x5c4ab80110016 0x40288005001e)) (q (w 0x6c003400b8066 0x1c040608b0e800f 0x3c1e08291167a 0xedc0288047000a) (w 0x2c00981a5000e 0x63c38040118002 0x140108291167a 0x6941db8051008e))) (q (q (w 0x2c00080070026 0x1540cb40078022 0x3c2aa8025004e 0x4003800b0302) (w 0x89c17e812e800f 0xdac049836904e2 0x7b400482c90302 0x4028800b159a)) (q (w 0x3c0fc835b000a 0x1c000800b0302 0x1e1c480968003 0x76a004c0331619) (w 0x94004400b809a 0x1041e687788013 0x14c2ad84f10a96 0x3e2b18001063e)))) (q (q (q (w 0x152c02083cd1189 0x1e3c029855b09e2 0x158c061800f0b9e 0x4245814b03d6) (w 0x1ec1c78112801f 0x28fc02480450796 0xc07580650ab2 0x158c0008005060e)) (q (w 0x424566835b19d2 0x1740ed4003800a 0x27b4439801907be 0x1c06184650ada) (w 0x1e0148001092e 0x1f460181b90079 0x9e4003895701fa 0x424b81091626))) (q (q (w 0x1192003c029000a 0x236400e400f801e 0xac35a8693105a 0x460f2800501fa) (w 0x2c3c1d880f71805 0x3c4ab80fd0022 0xd6c0028109000e 0x2cdc56680010052)) (q (w 0x121400f40078012 0x23c04d400f8002 0x255c0848ce9161e 0x240148005001e) (w 0x3e5668b37000e 0x21ac4828307108d 0x11741ee86de8023 0x42009c6f70b6e))))) (q (q (q (q (w 0x46009808104ee 0x412f8103007d 0x15b444c800a8027 0x2e00084850026) (w 0x33a408483070ce1 0x2c4c0058c030102 0xa40018029000a 0x240038b37001e)) (q (w 0x13c1d880108007 0x14001895701fa 0x2401480070002 0x2cf4566800f166e) (w 0x654585400380b6 0x1e59e8003166e 0x614003804f0001 0x25402f40038006))) (q (q (w 0x1e01980010006 0x1b145638ac500fd 0x260008003036e 0x340018ac50001) (w 0xc0db86c5158e 0x45403a400b8002 0x3603680990122 0x1d4038806f039d)) (q (w 0x1b14006800b00d6 0x2600080030012 0x13c14e885d00fd 0xc0038cbb0376) (w 0x15b4354400b8002 0x100c1c78b0f00c6 0x33a413d851d0a0e 0xd6c08480811626)))) (q (w 0x140148b3d1806 0x2f5402881bb0012 0xc00380010016 0x1182) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h59 h61 h79 h94 h95 h109 h114 h117 h123 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575931 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4102 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,Z964,(R u40 Z2020 40),Z3337⟩,⟨Z308,Z1202,Z2254,Z3684⟩,⟨Z541,Z1397,Z2604,Z3915⟩,⟨Z777,(R u98 Z1730 98),(R (R Z2906 u104 104) u128 128),Z4009⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4122,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1011 82),Z2117,Z3464⟩,⟨(R Z348 u79 79),Z1228,Z2283,Z3761⟩,⟨Z595,Z1427,Z2673,(R Z3939 u126 126)⟩,⟨Z793,Z1779,Z2965,Z4035⟩⟩,⟨⟨⟨Z177,Z4149,Z177,Z177⟩,(R u18 Z1081 18),(R (R Z2193 u47 47) u59 59),Z3542⟩,⟨(R u1 Z421 1),Z1282,Z2345,Z3829⟩,⟨Z618,Z1490,(R u117 Z2736 117),Z3959⟩,⟨(R Z827 u79 79),(R u98 Z1839 98),Z3112,(R Z4055 u109 109)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1154 u31 31) u55 55),(R Z2222 u123 123),Z3615⟩,⟨Z491,Z1349,Z2468,(R Z3897 u79 79)⟩,⟨Z695,(R (R Z1631 u31 31) u64 64),(R (R Z2805 u114 114) u126 126),Z3982⟩,⟨(R u82 Z907 82),(R u98 Z1949 98),(R u61 Z3187 61),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4106,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z972 18),(R u40 Z2029 40),Z3397⟩,⟨Z315,Z1213,Z2258,Z3706⟩,⟨Z548,Z1402,(R (R Z2620 u55 55) u59 59),(R Z3919 u79 79)⟩,⟨Z781,(R u98 Z1736 98),(R (R Z2911 u104 104) u128 128),Z4013⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4127 u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1048 u53 53),(R u34 Z2137 34),Z3489⟩,⟨Z374,Z1235,(R u61 Z2296 61),Z3765⟩,⟨Z600,Z1432,Z2681,Z3944⟩,⟨Z797,Z1791,Z2994,Z4039⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4157 u126 126),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1103 82),Z2198,Z3561⟩,⟨(R u65 Z434 65),(R u18 Z1293 18),(R (R Z2376 u109 109) u126 126),Z3854⟩,⟨Z622,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R u117 Z2748 117) u125 125),(R Z3965 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,(R (R Z3120 u123 123) u128 128),(R Z4064 u126 126)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1177 u95 95),Z2229,Z3619⟩,⟨(R Z510 u66 66),(R (R Z1366 u31 31) u59 59),(R (R Z2485 u104 104) u128 128),Z3901⟩,⟨Z715,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u127 Z2841 127),Z3987⟩,⟨Z922,(R (R Z1984 u47 47) u55 55),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4112,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z985 18),Z2076,Z3439⟩,⟨Z329,Z1217,Z2265,Z3722⟩,⟨(R Z560 u79 79),Z1412,(R Z2641 u123 123),Z3927⟩,⟨Z785,Z1752,Z2946,Z4017⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4132 u109 109) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u117 Z1058 117),(R u98 Z2152 98),Z3496⟩,⟨(R Z402 u104 104),Z1265,Z2331,Z3789⟩,⟨Z609,Z1438,Z2692,Z3949⟩,⟨Z817,Z1796,(R (R Z3017 u114 114) u126 126),Z4044⟩⟩,⟨⟨⟨Z194,Z4165,Z194,Z194⟩,(R u82 Z1115 82),Z2207,Z3578⟩,⟨(R u65 Z443 65),(R u18 Z1305 18),(R u127 Z2414 127),Z3864⟩,⟨Z643,Z1514,Z2753,(R Z3970 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,(R u63 (R u61 Z3128 61) 63),(R Z4069 u109 109)⟩⟩,⟨⟨Z281,Z1182,Z2236,Z3635⟩,⟨Z519,Z1375,(R Z2513 u53 53),Z3905⟩,⟨(R Z721 u94 94),(R u34 (R u1 Z1668 1) 34),(R u127 Z2849 127),Z3994⟩,⟨Z949,(R Z2005 u104 104),Z3321,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4116,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1000 82),Z2100,Z3458⟩,⟨Z336,Z1224,Z2269,Z3745⟩,⟨Z565,Z1423,(R Z2646 u123 123),Z3931⟩,⟨Z789,Z1769,(R (R Z2959 u123 123) u125 125),Z4025⟩⟩,⟨⟨⟨Z139,Z4139,Z139,Z139⟩,(R u117 Z1069 117),(R u98 Z2161 98),Z3536⟩,⟨Z406,Z1273,Z2341,Z3800⟩,⟨Z614,Z1442,(R Z2697 u114 114),Z3953⟩,⟨Z821,(R u40 (R u34 Z1810 34) 40),(R (R Z3093 u59 59) u64 64),(R Z4049 u126 126)⟩⟩,⟨⟨(R u1 Z211 1),Z1135,(R Z2217 u123 123),Z3602⟩,⟨(R u65 Z450 65),(R u82 Z1323 82),Z2435,Z3875⟩,⟨(R (R Z670 u79 79) u109 109),Z1606,(R u117 Z2782 117),(R Z3977 u79 79)⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),(R u61 Z3182 61),Z4075⟩⟩,⟨⟨Z293,Z1191,Z2249,Z3645⟩,⟨Z529,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3909⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 (R u65 Z1694 65) 98),(R u40 Z2875 40),(R Z3998 u109 109)⟩,⟨Z960,(R Z2009 u104 104),Z3327,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4103,(R u1 Z13 1),(R u1 Z13 1)⟩,Z965,(R u40 Z2021 40),Z3339⟩,⟨Z309,Z1210,Z2255,Z3686⟩,⟨Z542,Z1399,(R (R Z2615 u55 55) u59 59),Z3916⟩,⟨Z778,(R u98 Z1731 98),(R Z2907 u128 128),Z4010⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4123 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),(R u34 Z2119 34),Z3465⟩,⟨(R Z350 u79 79),Z1229,(R u61 Z2286 61),Z3762⟩,⟨Z597,Z1428,Z2678,(R Z3940 u79 79)⟩,⟨Z794,Z1780,Z2966,Z4036⟩⟩,⟨⟨⟨Z184,(R Z4151 u126 126),Z184,Z184⟩,(R u18 Z1087 18),(R (R Z2195 u47 47) u59 59),Z3543⟩,⟨(R u1 Z423 1),Z1285,Z2354,Z3830⟩,⟨Z619,(R (R Z1494 u94 94) u95 95),(R u117 Z2739 117),(R Z3960 u126 126)⟩,⟨(R Z828 u79 79),(R u98 Z1840 98),Z3113,Z4056⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1155 u31 31) u55 55),Z2223,Z3616⟩,⟨Z497,(R Z1362 u31 31),Z2474,Z3898⟩,⟨Z698,Z1649,(R u127 (R u117 Z2834 117) 127),Z3983⟩,⟨(R u82 Z910 82),(R u98 Z1950 98),Z3196,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4108,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z982 18),(R u40 Z2031 40),Z3424⟩,⟨Z317,Z1214,Z2259,Z3716⟩,⟨Z554,Z1404,Z2623,Z3921⟩,⟨Z782,(R u98 Z1739 98),Z2912,Z4014⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4129 u109 109),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1051,(R u98 Z2145 98),Z3491⟩,⟨Z385,Z1238,(R Z2298 u47 47),Z3773⟩,⟨Z603,Z1433,Z2682,Z3946⟩,⟨Z814,Z1792,Z2995,(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4162,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1108 82),Z2200,Z3572⟩,⟨(R u65 Z437 65),(R u18 Z1297 18),(R (R Z2378 u109 109) u126 126),Z3858⟩,⟨Z631,(R (R Z1499 u95 95) u125 125),(R (R u117 Z2750 117) u125 125),(R Z3966 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u117 Z1881 117),(R (R Z3122 u123 123) u128 128),Z4066⟩⟩,⟨⟨(R u65 Z238 65),(R Z1179 u95 95),Z2230,Z3620⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),(R (R Z2486 u104 104) u128 128),Z3902⟩,⟨(R Z718 u94 94),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u127 (R u117 Z2843 117) 127),Z3988⟩,⟨Z934,Z1995,Z3317,(R Z4084 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4113 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),Z2077,Z3445⟩,⟨Z330,Z1218,Z2266,Z3724⟩,⟨(R Z561 u79 79),Z1413,(R Z2642 u123 123),Z3928⟩,⟨Z786,Z1754,Z2947,Z4019⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4135,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1063,(R u98 Z2154 98),Z3521⟩,⟨(R Z403 u104 104),Z1267,Z2332,Z3791⟩,⟨Z611,Z1439,Z2693,Z3950⟩,⟨Z818,(R u40 (R u34 Z1800 34) 40),Z3071,Z4046⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4166 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1121 82),Z2209,Z3579⟩,⟨(R u65 Z446 65),(R u18 Z1306 18),(R u127 Z2416 127),Z3866⟩,⟨Z650,Z1515,Z2767,(R (R Z3971 u79 79) u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 (R u34 Z1916 34) 40),(R u63 (R u61 Z3136 61) 63),Z4070⟩⟩,⟨⟨Z282,Z1184,Z2240,Z3639⟩,⟨Z522,Z1381,(R u117 Z2525 117),Z3906⟩,⟨(R Z722 u94 94),(R u34 (R u1 Z1669 1) 34),(R u127 Z2850 127),Z3995⟩,⟨Z950,(R Z2006 u104 104),Z3323,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4118,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1007 82),Z2106,Z3460⟩,⟨Z342,Z1225,Z2271,Z3756⟩,⟨Z588,Z1424,Z2647,Z3934⟩,⟨Z790,Z1770,(R (R Z2960 u123 123) u125 125),Z4030⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4140 u126 126),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1070,(R u98 Z2163 98),Z3538⟩,⟨(R u1 Z411 1),Z1274,Z2342,Z3813⟩,⟨Z615,Z1444,(R Z2699 u114 114),Z3955⟩,⟨Z822,(R u40 (R u34 Z1811 34) 40),(R (R Z3094 u59 59) u64 64),Z4050⟩⟩,⟨⟨(R u1 Z212 1),(R Z1150 u31 31),(R Z2219 u123 123),Z3603⟩,⟨(R u65 Z452 65),(R u82 Z1328 82),(R u40 Z2446 40),Z3881⟩,⟨Z671,Z1617,(R u117 Z2783 117),(R Z3978 u79 79)⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),(R u61 Z3183 61),Z4076⟩⟩,⟨⟨Z300,Z1192,Z2250,Z3651⟩,⟨Z530,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3910⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 (R u65 Z1695 65) 98),(R u40 Z2878 40),Z4000⟩,⟨Z961,(R u40 Z2013 40),Z3328,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4104 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,Z966,(R u40 Z2025 40),Z3341⟩,⟨Z310,Z1211,Z2256,Z3688⟩,⟨Z546,Z1400,(R (R Z2616 u55 55) u59 59),(R Z3917 u126 126)⟩,⟨Z779,(R u98 Z1732 98),(R (R Z2909 u104 104) u128 128),Z4011⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4124 u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,(R u34 Z2122 34),Z3467⟩,⟨(R Z351 u79 79),Z1230,(R u61 Z2293 61),Z3763⟩,⟨Z598,Z1429,Z2679,Z3941⟩,⟨Z795,Z1781,Z2989,Z4037⟩⟩,⟨⟨⟨Z185,Z4154,Z185,Z185⟩,(R u18 Z1088 18),(R (R Z2196 u47 47) u59 59),Z3559⟩,⟨(R u1 Z424 1),Z1288,Z2368,Z3848⟩,⟨Z620,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u117 Z2745 117),(R Z3962 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),(R (R Z3118 u123 123) u128 128),Z4061⟩⟩,⟨⟨(R u65 Z232 65),Z1156,Z2224,Z3617⟩,⟨Z498,(R (R Z1363 u31 31) u59 59),(R (R Z2482 u104 104) u128 128),Z3899⟩,⟨Z701,(R (R Z1653 u94 94) u95 95),(R u127 Z2837 127),Z3984⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1958,(R Z3203 u64 64),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4110,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z983 18),Z2064,Z3434⟩,⟨Z318,Z1215,Z2261,Z3719⟩,⟨Z558,Z1406,Z2630,Z3923⟩,⟨Z783,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u61 Z2918 61),(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4130 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u117 Z1053 117),(R u98 Z2148 98),Z3493⟩,⟨Z391,Z1260,Z2329,Z3774⟩,⟨Z604,Z1436,Z2690,Z3947⟩,⟨Z815,Z1794,Z3001,Z4041⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4163,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1109 82),Z2201,Z3575⟩,⟨(R u65 Z440 65),(R u18 Z1299 18),(R (R Z2379 u109 109) u126 126),Z3860⟩,⟨Z633,Z1512,(R (R u117 Z2751 117) u125 125),(R Z3968 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u117 Z1894 117),(R u63 (R u61 Z3125 61) 63),Z4067⟩⟩,⟨⟨(R u65 Z239 65),(R Z1180 u95 95),Z2233,Z3632⟩,⟨Z513,Z1369,(R (R Z2487 u104 104) u128 128),Z3903⟩,⟨Z719,(R (R Z1657 u95 95) u128 128),(R u127 (R u117 Z2846 117) 127),Z3992⟩,⟨Z935,Z1999,Z3318,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4114 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z998 82),Z2089,Z3449⟩,⟨Z332,Z1222,Z2267,Z3729⟩,⟨(R Z563 u79 79),Z1418,(R Z2644 u123 123),Z3929⟩,⟨Z787,Z1763,Z2948,Z4021⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4137,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u117 Z1064 117),(R u98 Z2157 98),Z3524⟩,⟨(R Z404 u104 104),Z1268,Z2333,Z3792⟩,⟨Z612,Z1440,(R Z2695 u114 114),(R Z3951 u109 109)⟩,⟨Z819,(R u34 Z1801 34),Z3091,Z4047⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4167 u126 126),(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1126 u94 94),Z2211,Z3582⟩,⟨(R u65 Z447 65),(R u82 Z1316 82),(R u127 Z2425 127),Z3868⟩,⟨Z652,Z1516,Z2768,(R Z3972 u79 79)⟩,⟨(R u18 Z890 18),(R u40 (R u34 Z1917 34) 40),(R u63 (R u61 Z3137 61) 63),Z4071⟩⟩,⟨⟨Z287,Z1187,Z2241,Z3641⟩,⟨Z524,(R (R Z1389 u95 95) u123 123),(R Z2538 u114 114),Z3907⟩,⟨(R Z723 u94 94),(R u98 (R u65 Z1689 65) 98),(R u127 Z2852 127),Z3996⟩,⟨Z951,(R Z2007 u104 104),Z3324,Z4096⟩⟩⟩,⟨⟨⟨⟨Z88,Z4120,Z88,Z88⟩,(R u82 Z1008 82),(R Z2112 u109 109),Z3462⟩,⟨Z345,Z1226,Z2275,Z3758⟩,⟨Z590,Z1425,Z2652,Z3936⟩,⟨Z791,Z1777,(R (R Z2961 u123 123) u125 125),Z4032⟩⟩,⟨⟨⟨Z172,Z4145,Z172,Z172⟩,Z1076,Z2170,Z3539⟩,⟨(R u1 Z414 1),Z1277,Z2343,Z3816⟩,⟨Z616,Z1446,(R u117 Z2732 117),Z3957⟩,⟨Z823,(R u98 Z1827 98),(R (R Z3096 u59 59) u64 64),Z4052⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1151 u31 31) u55 55),(R Z2220 u123 123),Z3613⟩,⟨Z455,(R u82 Z1329 82),(R (R Z2458 u47 47) u64 64),Z3895⟩,⟨Z679,(R (R Z1629 u31 31) u64 64),(R u117 Z2789 117),(R Z3979 u79 79)⟩,⟨(R u82 Z903 82),(R u98 Z1938 98),(R u61 Z3184 61),Z4077⟩⟩,⟨⟨Z302,Z1196,Z2252,Z3680⟩,⟨Z531,Z1394,(R u34 (R u18 Z2561 18) 34),Z3912⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1721 34),(R (R Z2881 u55 55) u64 64),Z4003⟩,⟨Z962,(R u40 Z2016 40),Z3333,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4105,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z967,(R u40 Z2026 40),Z3352⟩,⟨Z314,Z1212,Z2257,Z3697⟩,⟨Z547,Z1401,(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨Z780,(R u98 Z1735 98),(R (R Z2910 u104 104) u128 128),Z4012⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4125 u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1023,(R u34 Z2134 34),Z3488⟩,⟨(R Z352 u79 79),Z1231,(R u61 Z2295 61),Z3764⟩,⟨Z599,Z1430,Z2680,Z3942⟩,⟨Z796,Z1790,Z2990,Z4038⟩⟩,⟨⟨⟨Z186,Z4156,Z186,Z186⟩,(R u18 Z1089 18),Z2197,Z3560⟩,⟨(R u1 Z426 1),(R u18 Z1290 18),Z2370,Z3849⟩,⟨Z621,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R u117 Z2747 117) u125 125),(R Z3964 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1850 u104 104),(R (R Z3119 u123 123) u128 128),Z4062⟩⟩,⟨⟨(R u65 Z233 65),(R Z1176 u95 95),Z2228,Z3618⟩,⟨(R Z509 u66 66),(R (R Z1364 u31 31) u59 59),(R Z2484 u128 128),Z3900⟩,⟨Z704,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u127 Z2840 127),Z3986⟩,⟨Z917,(R u40 Z1959 40),(R u127 Z3260 127),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4111,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z984 18),Z2065,Z3437⟩,⟨Z320,Z1216,Z2262,Z3721⟩,⟨(R Z559 u79 79),Z1407,Z2633,Z3925⟩,⟨Z784,Z1746,(R u61 Z2930 61),(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4131 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1057,(R u98 Z2151 98),Z3495⟩,⟨(R Z401 u104 104),Z1262,Z2330,Z3787⟩,⟨Z608,Z1437,Z2691,Z3948⟩,⟨Z816,Z1795,(R (R Z3016 u114 114) u126 126),Z4042⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4164 u126 126),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1114 82),Z2203,Z3577⟩,⟨(R u65 Z441 65),(R u18 Z1303 18),(R (R Z2380 u109 109) u126 126),Z3861⟩,⟨Z634,Z1513,(R (R u117 Z2752 117) u125 125),(R Z3969 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1900 u109 109),(R u63 (R u61 Z3127 61) 63),Z4068⟩⟩,⟨⟨Z275,(R Z1181 u95 95),Z2235,Z3633⟩,⟨Z518,Z1370,Z2488,Z3904⟩,⟨(R Z720 u94 94),(R u34 (R u1 Z1663 1) 34),(R u127 (R u117 Z2847 117) 127),Z3993⟩,⟨Z948,Z2002,Z3319,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4115,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z999 82),Z2093,Z3452⟩,⟨Z333,Z1223,Z2268,Z3735⟩,⟨(R Z564 u79 79),Z1421,(R Z2645 u123 123),(R Z3930 u109 109)⟩,⟨Z788,Z1766,Z2958,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4138,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u117 Z1065 117),(R u98 Z2160 98),Z3525⟩,⟨(R Z405 u104 104),Z1271,Z2339,Z3799⟩,⟨Z613,Z1441,(R Z2696 u114 114),Z3952⟩,⟨Z820,(R u34 Z1802 34),(R (R Z3092 u59 59) u64 64),Z4048⟩⟩,⟨⟨(R u1 Z206 1),Z1129,Z2214,Z3586⟩,⟨(R u65 Z449 65),(R u82 Z1322 82),(R (R Z2430 u79 79) u109 109),Z3874⟩,⟨(R (R Z666 u79 79) u109 109),Z1525,(R Z2776 u53 53),(R Z3975 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u34 Z1918 34) 40),(R u63 (R u61 Z3140 61) 63),Z4073⟩⟩,⟨⟨Z288,Z1190,Z2242,Z3644⟩,⟨Z525,(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),(R Z3908 u109 109)⟩,⟨(R Z746 u47 47),(R u98 (R u65 Z1692 65) 98),Z2859,(R Z3997 u109 109)⟩,⟨Z953,(R Z2008 u104 104),Z3325,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4121,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1009 82),(R Z2115 u109 109),Z3463⟩,⟨(R Z347 u79 79),Z1227,(R u61 Z2282 61),Z3760⟩,⟨Z594,Z1426,Z2671,Z3938⟩,⟨Z792,Z1778,(R (R Z2964 u123 123) u125 125),(R Z4033 u126 126)⟩⟩,⟨⟨⟨Z176,Z4147,Z176,Z176⟩,(R u18 Z1077 18),(R (R Z2191 u47 47) u59 59),Z3540⟩,⟨(R u1 Z417 1),Z1280,Z2344,Z3823⟩,⟨Z617,Z1447,(R u117 Z2733 117),Z3958⟩,⟨(R Z825 u79 79),(R u98 Z1828 98),Z3111,Z4053⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1153 u31 31) u55 55),(R Z2221 u123 123),Z3614⟩,⟨Z486,Z1341,Z2462,Z3896⟩,⟨Z681,(R (R Z1630 u31 31) u64 64),Z2795,(R (R Z3980 u79 79) u126 126)⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),(R u61 Z3186 61),(R Z4078 u126 126)⟩⟩,⟨⟨Z305,Z1199,Z2253,Z3683⟩,⟨Z536,Z1395,Z2594,Z3914⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2898,Z4006⟩,⟨Z963,(R u40 Z2019 40),Z3335,(R Z4101 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
