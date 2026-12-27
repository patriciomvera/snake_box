import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2521581 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816351084699) (lf 203416228479026) (lf 141838208024582)) (node (lf 7674638247921714299016) (lf 1053955576194228362) (lf 3342661) (lf 7674638247921714299016)) (node (lf 1288081172555022350) (lf 14832836821) (lf 138548129792016) (lf 1288081172555022350)) (node (lf 12684992683) (lf 6376087631) (lf 12684992683) (lf 12684992683))) (node (node (lf 7305658333200028598407) (lf 16980091061) (lf 14020102025498824769596) (lf 7305658333200028598407)) (node (lf 7748434236364146507923) (lf 44535523106831) (lf 3490139) (lf 7748434236364146507923)) (node (lf 1843345) (lf 53332287234073) (lf 128653330300956) (lf 1843345)) (node (lf 96768768655502) (lf 196819561496646) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 918820095555379338) (lf 647239) (lf 3187075) (lf 918820095555379338)) (node (lf 50029859676187) (lf 62127843434513) (lf 3457387) (lf 50029859676187)) (node (lf 7046832169) (lf 120960977617050) (lf 1966192) (lf 7046832169)) (node (lf 1466419) (lf 15839617194) (lf 1466419) (lf 1466419))) (node (node (lf 96217938911371) (lf 15638012041) (lf 3178789) (lf 96217938911371)) (node (lf 102815008776331) (lf 132506252353681) (lf 3359103) (lf 102815008776331)) (node (lf 129204361732267) (lf 139103053766869) (lf 138553498501216) (lf 129204361732267)) (node (lf 12685058197) (lf 1974385) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 9799024774) (lf 103366643761306) (lf 16980549845) (lf 9799024774)) (node (lf 5570256915) (lf 7315497035) (lf 3457359) (lf 5570256915)) (node (lf 10671546511) (lf 14832803989) (lf 102264782405656) (lf 10671546511)) (node (lf 15906349229) (lf 6375989279) (lf 15906349229) (lf 15906349229))) (node (node (lf 1812062219) (lf 12685090993) (lf 139104664527037) (lf 1812062219)) (node (lf 17044108140563) (lf 12322848423038629232654) (lf 3375457) (lf 17044108140563)) (node (lf 1482921) (lf 15101272217) (lf 113260301500446) (lf 1482921)) (node (lf 11879702701) (lf 1908841) (lf 11879702701) (lf 11879702701))) (node (node (lf 17043571204107) (lf 1646665) (lf 3482023) (lf 17043571204107)) (node (lf 32437673615379) (lf 62128917192721) (lf 3506545) (lf 32437673615379)) (node (lf 12416589993) (lf 1810525) (lf 128655343566906) (lf 12416589993)) (node (lf 102816485367955) (lf 68727060930667) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 113811198697607) (lf 58829979639883) (lf 3506479) (lf 113811198697607)) (node (lf 8043492070650799079562) (lf 696403) (lf 3473791) (lf 8043492070650799079562)) (node (lf 129204361715851) (lf 139103053766813) (lf 129204361715851) (lf 129204361715851)) (node (lf 1515701) (lf 13577380161131920359472) (lf 1515701) (lf 1515701)))) (node (node (node (lf 4764917767) (lf 68723570860061) (lf 2007257) (lf 4764917767)) (node (lf 12013707411) (lf 14832738507) (lf 3408215) (lf 12013707411)) (node (lf 1302681) (lf 1540282755513466902) (lf 131951596797976) (lf 1302681)) (node (lf 26941189349391) (lf 12987084341976450695248) (lf 26941189349391) (lf 26941189349391))) (node (node (lf 5033517067) (lf 12617973936) (lf 139104597409980) (lf 5033517067)) (node (lf 2080563207) (lf 114363102478478) (lf 3514795) (lf 2080563207)) (node (lf 3154452519) (lf 51133398278171) (lf 131951999451166) (lf 3154452519)) (node (lf 11879702673) (lf 16175145129) (lf 11879702673) (lf 11879702673))) (node (node (lf 25840603750411) (lf 5973352521) (lf 3244303) (lf 25840603750411)) (node (lf 87421711769747) (lf 123709085573321) (lf 3178869) (lf 87421711769747)) (node (lf 8560118009301034123400) (lf 68725718605853) (lf 131955220676686) (lf 8560118009301034123400)) (node (lf 1482805) (lf 132507057873069) (lf 1482805) (lf 1482805))) (node (node (lf 7600842263877932630150) (lf 120410416455883) (lf 3473723) (lf 7600842263877932630150)) (node (lf 1286173) (lf 120410819158163) (lf 85771570872336) (lf 1286173)) (node (lf 1053937981860438154) (lf 139103053652125) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1531963) (lf 132506789224625) (lf 1531963) (lf 1531963)))) (node (node (node (lf 13355835527) (lf 12685107357) (lf 134155989614776) (lf 13355835527)) (node (lf 14161207443) (lf 15906611405) (lf 3539287) (lf 14161207443)) (node (lf 1286289) (lf 6510288981) (lf 102265050841116) (lf 1286289)) (node (lf 1360112928808026126) (lf 15101272273) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 13624270987) (lf 1745101) (lf 8658067569) (lf 13624270987)) (node (lf 86871553228934) (lf 53331750412365) (lf 3539303) (lf 86871553228934)) (node (lf 11275657350) (lf 12765570287405265141786) (lf 1687630) (lf 11275657350)) (node (lf 11879653521) (lf 1630362445917274154) (lf 11879653521) (lf 11879653521))) (node (node (lf 43433863667727) (lf 14564335817) (lf 3440927) (lf 43433863667727)) (node (lf 120407060603019) (lf 132506252353741) (lf 3187075) (lf 120407060603019)) (node (lf 32438747488267) (lf 105181121517887267174711324) (lf 131956025983066) (lf 32438747488267)) (node (lf 12685058227) (lf 139104396091565) (lf 12685058227) (lf 12685058227))) (node (node (lf 11879456911) (lf 120410416439435) (lf 3350935) (lf 11879456911)) (node (lf 1302559) (lf 7852499029) (lf 119856431841296) (lf 1302559)) (node (lf 4094009387) (lf 794719) (lf 4094009387) (lf 4094009387)) (node (lf 1414163272302936090) (lf 132506722107568) (lf 1414163272302936090) (lf 1414163272302936090))))) (node (node (node (node (lf 1138823) (lf 846779546229620890) (lf 2007157) (lf 1138823)) (node (lf 1204243) (lf 1053962173263995018) (lf 3162443) (lf 1204243)) (node (lf 10551960965571011592206) (lf 16443449557) (lf 85772107743256) (lf 10551960965571011592206)) (node (lf 15906218155) (lf 6376087583) (lf 15906218155) (lf 15906218155))) (node (node (lf 900803498022609030) (lf 16980091053) (lf 14020102025498287898684) (lf 900803498022609030)) (node (lf 15944596496403) (lf 12322848423588720623686) (lf 3539291) (lf 15944596496403)) (node (lf 1008893188419813520) (lf 15101272277) (lf 131951865233436) (lf 1008893188419813520)) (node (lf 96218677297294) (lf 196819561496614) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 918828891648401546) (lf 581639) (lf 3227907) (lf 918828891648401546)) (node (lf 50029725442067) (lf 53331750395921) (lf 3375473) (lf 50029725442067)) (node (lf 11879653543) (lf 120960977551514) (lf 2064508) (lf 11879653543)) (node (lf 3959857203) (lf 129758144315562) (lf 3959857203) (lf 3959857203))) (node (node (lf 113810124955787) (lf 8560262142083443769480) (lf 3359023) (lf 113810124955787)) (node (lf 120409073901723) (lf 8265082710607389065360) (lf 3383707) (lf 120409073901723)) (node (lf 129205167038635) (lf 121510733455517) (lf 138554169589866) (lf 129205167038635)) (node (lf 16443220149) (lf 13577380161132188991568) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 1105927) (lf 102816283967642) (lf 16980549813) (lf 1105927)) (node (lf 82814444134824463330082835) (lf 6241787981) (lf 3490127) (lf 82814444134824463330082835)) (node (lf 87421510402190) (lf 9003002018649834406036) (lf 113259898847256) (lf 87421510402190)) (node (lf 15906218125) (lf 1843297) (lf 15906218125) (lf 15906218125))) (node (node (lf 5033287691) (lf 1548473) (lf 139104664395965) (lf 5033287691)) (node (lf 17044108140551) (lf 114912858300559) (lf 3408225) (lf 17044108140551)) (node (lf 1482925) (lf 14564270233) (lf 119857371365406) (lf 1482925)) (node (lf 132503030849709) (lf 7584161833) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 25840603766799) (lf 5436416071) (lf 3514795) (lf 25840603766799)) (node (lf 50029859659795) (lf 123709085573325) (lf 3391859) (lf 50029859659795)) (node (lf 11879653513) (lf 53332555817037) (lf 119860592590926) (lf 11879653513)) (node (lf 12483723443) (lf 62129722712141) (lf 12483723443) (lf 12483723443))) (node (node (lf 113811198828687) (lf 12175256455500821782538) (lf 3522863) (lf 113811198828687)) (node (lf 8043618172539944263826) (lf 745555) (lf 3506559) (lf 8043618172539944263826)) (node (lf 129205167022219) (lf 139103322218709) (lf 129205167022219) (lf 129205167022219)) (node (lf 12416524441) (lf 132507057856721) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 11208302727) (lf 11658900734476825231388) (lf 2007225) (lf 11208302727)) (node (lf 14161191059) (lf 15906480331) (lf 3424599) (lf 14161191059)) (node (lf 1302673) (lf 1540282755513368598) (lf 138548666662936) (lf 1302673)) (node (lf 25841409253391) (lf 12987084341976450662480) (lf 25841409253391) (lf 25841409253391))) (node (node (lf 13624254603) (lf 178126521466952) (lf 139104597278908) (lf 13624254603)) (node (lf 86871620378770) (lf 114363102445710) (lf 3424615) (lf 86871620378770)) (node (lf 3154436103) (lf 12765570287955625001034) (lf 138549069316126) (lf 3154436103)) (node (lf 16174686383) (lf 1925227) (lf 16174686383) (lf 16174686383))) (node (node (lf 43432789794827) (lf 7047094345) (lf 3424531) (lf 43432789794827)) (node (lf 87421711769739) (lf 132505178595529) (lf 3309941) (lf 87421711769739)) (node (lf 1400875) (lf 68725987057749) (lf 138552290541646) (lf 1400875)) (node (lf 7852171315) (lf 139104127639757) (lf 7852171315) (lf 7852171315))) (node (node (lf 7600842271574581174410) (lf 129206509478091) (lf 3506491) (lf 7600842271574581174410)) (node (lf 14832345243) (lf 14228807826) (lf 86871082516496) (lf 14832345243)) (node (lf 1053944578930204810) (lf 8265136760400524181660) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 33539064422427) (lf 132506990739664) (lf 33539064422427) (lf 33539064422427)))) (node (node (node (lf 11208417415) (lf 16980091067) (lf 2072701) (lf 11208417415)) (node (lf 12013756563) (lf 15906480269) (lf 3359067) (lf 12013756563)) (node (lf 1843357) (lf 6510288969) (lf 113260167282716) (lf 1843357)) (node (lf 97318524510351) (lf 123709823844560) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 11476885643) (lf 14228750536) (lf 8658067553) (lf 11476885643)) (node (lf 7969822186296669536392) (lf 53331750412361) (lf 3342697) (lf 7969822186296669536392)) (node (lf 11678310534) (lf 121510733373595) (lf 1785946) (lf 11678310534)) (node (lf 16174686377) (lf 1630361895557480490) (lf 16174686377) (lf 16174686377))) (node (node (lf 81605370723237347941498886) (lf 15638077641) (lf 3473695) (lf 81605370723237347941498886)) (node (lf 120409073885339) (lf 132505178579089) (lf 3375485) (lf 120409073885339)) (node (lf 58827831894059) (lf 123709890978005) (lf 138553095848026) (lf 58827831894059)) (node (lf 12148170901) (lf 1080994218401956012) (lf 12148170901) (lf 12148170901))) (node (node (lf 14026940559) (lf 129206509461643) (lf 3178821) (lf 14026940559)) (node (lf 1288046537603203086) (lf 14564368595) (lf 123154966773776) (lf 1288046537603203086)) (node (lf 7315234859) (lf 6510338127) (lf 7315234859) (lf 7315234859)) (node (lf 1414162721943142426) (lf 203417436569682) (lf 1414162721943142426) (lf 1414162721943142426))))) (node (node (node (node (lf 1204359) (lf 103366643826858) (lf 8389566517) (lf 1204359)) (node (lf 3422740499) (lf 5436448843) (lf 3342667) (lf 3422740499)) (node (lf 10671579287) (lf 14564368533) (lf 86871619387416) (lf 10671579287)) (node (lf 12685025453) (lf 778319) (lf 12685025453) (lf 12685025453))) (node (node (lf 900812294115631238) (lf 16980091037) (lf 14020088509751603462204) (lf 900812294115631238)) (node (lf 954848893111279762) (lf 12322848423588720623630) (lf 3244381) (lf 954848893111279762)) (node (lf 160532187676712) (lf 14564368537) (lf 138548935098396) (lf 160532187676712)) (node (lf 1450033) (lf 196819561267238) (lf 1450033) (lf 1450033))) (node (node (lf 918828892453707914) (lf 13826064583) (lf 3293443) (lf 918828892453707914)) (node (lf 50029725442059) (lf 62128917192777) (lf 3457393) (lf 50029725442059)) (node (lf 12416524455) (lf 990912328639266970) (lf 113262180548666) (lf 12416524455)) (node (lf 3959840787) (lf 15772237994) (lf 3959840787) (lf 3959840787))) (node (node (lf 113811198697611) (lf 1663051) (lf 3408175) (lf 113811198697611)) (node (lf 120409073868947) (lf 8855446076609772716176) (lf 3408255) (lf 120409073868947)) (node (lf 102816082649227) (lf 139103053766861) (lf 138554572243056) (lf 102816082649227)) (node (lf 9002857885867424759956) (lf 13577312604388730732592) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 1543626759) (lf 1548349) (lf 16443416757) (lf 1543626759)) (node (lf 10134659219) (lf 7315529805) (lf 3539279) (lf 10134659219)) (node (lf 10671595665) (lf 5973270551) (lf 119856968712216) (lf 10671595665)) (node (lf 8707709976289488486540) (lf 12986944728738600517712) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 2885902347) (lf 1548465) (lf 139104127525053) (lf 2885902347)) (node (lf 2080579607) (lf 114363102478534) (lf 3440993) (lf 2080579607)) (node (lf 12081004712) (lf 1008925627771322520) (lf 123155906297886) (lf 12081004712)) (node (lf 11879702697) (lf 1621357445551554600) (lf 11879702697) (lf 11879702697))) (node (node (lf 43432789811215) (lf 5973286983) (lf 3547567) (lf 43432789811215)) (node (lf 32437673615371) (lf 132505178595533) (lf 3424627) (lf 32437673615371)) (node (lf 15637815465) (lf 68725987057755) (lf 123159127523406) (lf 15637815465)) (node (lf 12081062034) (lf 139104396091627) (lf 12081062034) (lf 12081062034))) (node (node (lf 6420178585566483398790) (lf 12175328513094859710474) (lf 3162419) (lf 6420178585566483398790)) (node (lf 8043618172539944263818) (lf 679955) (lf 3539327) (lf 8043618172539944263818)) (node (lf 837765199746654346) (lf 139103322218701) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1515689) (lf 132507057856689) (lf 1515689) (lf 1515689)))) (node (node (node (lf 10134610055) (lf 12685107381) (lf 1908953) (lf 10134610055)) (node (lf 10403111059) (lf 14832771277) (lf 3473751) (lf 10403111059)) (node (lf 1843359) (lf 1540282755110715414) (lf 86871887822876) (lf 1843359)) (node (lf 1360113478899417102) (lf 15101305049) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 10403045515) (lf 1679561) (lf 139104060407996) (lf 10403045515)) (node (lf 83573018345606) (lf 113813011087502) (lf 3457383) (lf 83573018345606)) (node (lf 96218610196615) (lf 12765570287955625000986) (lf 1425454) (lf 96218610196615)) (node (lf 132503030849681) (lf 1630362445917470794) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 25840603750407) (lf 14027399367) (lf 3359007) (lf 25840603750407)) (node (lf 102815008792731) (lf 132506252353743) (lf 3252619) (lf 102815008792731)) (node (lf 32438747504683) (lf 68725987057741) (lf 123159932829786) (lf 32438747504683)) (node (lf 7852236853) (lf 139104127639725) (lf 7852236853) (lf 7852236853))) (node (node (lf 7600842271574581174406) (lf 129207314784459) (lf 3522875) (lf 7600842271574581174406)) (node (lf 14832345229) (lf 5973385299) (lf 1179664) (lf 14832345229)) (node (lf 1053944579064422538) (lf 9298167940976408625308) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 32439015923739) (lf 132506990739632) (lf 32439015923739) (lf 32439015923739)))) (node (node (node (lf 13355901063) (lf 139100906021045) (lf 68727329366109) (lf 13355901063)) (node (lf 14161240211) (lf 1695823) (lf 3391835) (lf 14161240211)) (node (lf 1253521) (lf 6510288921) (lf 119857237147676) (lf 1253521)) (node (lf 96768768688294) (lf 876643) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 13624369291) (lf 1630279) (lf 8657969249) (lf 13624369291)) (node (lf 1269787) (lf 62128917192783) (lf 3359083) (lf 1269787)) (node (lf 1384489) (lf 120410684874907) (lf 1835104) (lf 1384489)) (node (lf 16174686353) (lf 130307900137643) (lf 16174686353) (lf 16174686353))) (node (node (lf 113810124972175) (lf 14027399305) (lf 3490079) (lf 113810124972175)) (node (lf 102815008776339) (lf 132506252353737) (lf 3391869) (lf 102815008776339)) (node (lf 58827831861259) (lf 123709890977997) (lf 128657893703776) (lf 58827831861259)) (node (lf 16443154611) (lf 1135037413930401964) (lf 16443154611) (lf 16443154611))) (node (node (lf 11879456905) (lf 129207314768011) (lf 3227973) (lf 11879456905)) (node (lf 1288081172555055126) (lf 14832804051) (lf 128652524994576) (lf 1288081172555055126)) (node (lf 7315365933) (lf 6510338079) (lf 7315365933) (lf 7315365933)) (node (lf 103916399648939) (lf 203417436569650) (lf 103916399648939) (lf 103916399648939))))) (node (node (node (node (lf 1204363) (lf 103366643826842) (lf 1675407238955171892) (lf 1204363)) (node (lf 5570224147) (lf 6241755211) (lf 3359055) (lf 5570224147)) (node (lf 10671579279) (lf 16443482325) (lf 1245208) (lf 10671579279)) (node (lf 15906250925) (lf 778271) (lf 15906250925) (lf 15906250925))) (node (node (lf 900812294652559497) (lf 9298010295745849426076) (lf 139104664527069) (lf 900812294652559497)) (node (lf 1237015) (lf 12322848423588720590862) (lf 3318163) (lf 1237015)) (node (lf 1417385) (lf 15101272265) (lf 1294366) (lf 1417385)) (node (lf 62125695688721) (lf 196819158614054) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 1171471) (lf 13423403142) (lf 3326211) (lf 1171471)) (node (lf 50031738724379) (lf 53331750363153) (lf 3482023) (lf 50031738724379)) (node (lf 15637749927) (lf 120410617757850) (lf 119859250413626) (lf 15637749927)) (node (lf 1378133375302656018) (lf 1941613) (lf 1378133375302656018) (lf 1378133375302656018))) (node (node (lf 113810124955783) (lf 58829979623499) (lf 3457327) (lf 113810124955783)) (node (lf 120409073868939) (lf 1728595) (lf 3441023) (lf 120409073868939)) (node (lf 129205167055019) (lf 121510733389981) (lf 129205167055019) (lf 129205167055019)) (node (lf 12416622745) (lf 13577380161132188794928) (lf 12416622745) (lf 12416622745)))) (node (node (node (lf 4764852231) (lf 33539064504349) (lf 138554908508340) (lf 4764852231)) (node (lf 10403094675) (lf 14027432139) (lf 3359063) (lf 10403094675)) (node (lf 1302685) (lf 1540282755513466950) (lf 128653061865496) (lf 1302685)) (node (lf 1433647) (lf 12987084341976450695256) (lf 1433647) (lf 1433647))) (node (node (lf 5033385995) (lf 1515697) (lf 139104597410012) (lf 5033385995)) (node (lf 2080563219) (lf 936862535504150670) (lf 3490145) (lf 2080563219)) (node (lf 1368103) (lf 1794139) (lf 128653464518686) (lf 1368103)) (node (lf 132503030849705) (lf 16175145161) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 43433863553039) (lf 7047028807) (lf 3383707) (lf 43433863553039)) (node (lf 50031738740763) (lf 114912858316945) (lf 3506547) (lf 50031738740763)) (node (lf 15637749897) (lf 53332555816989) (lf 128656685744206) (lf 15637749897)) (node (lf 12483715218) (lf 132507057873101) (lf 12483715218) (lf 12483715218))) (node (node (lf 7600770206283894702214) (lf 12175328519691929477130) (lf 3391803) (lf 7600770206283894702214)) (node (lf 8043618171440365453450) (lf 6107586579) (lf 83572547584016) (lf 8043618171440365453450)) (node (lf 1053944579064430763) (lf 139103053717661) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1515673) (lf 132507057660081) (lf 1515673) (lf 1515673)))) (node (node (node (lf 11208351879) (lf 12685107373) (lf 1908921) (lf 11208351879)) (node (lf 12013723795) (lf 15906513101) (lf 3490135) (lf 12013723795)) (node (lf 1286297) (lf 1777753) (lf 1277980) (lf 1286297)) (node (lf 1360113478899384334) (lf 15101305041) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 11476787339) (lf 1745097) (lf 25636634718) (lf 11476787339)) (node (lf 86871620378758) (lf 1712209) (lf 3506535) (lf 86871620378758)) (node (lf 11678318759) (lf 12765570287955624935450) (lf 1523770) (lf 11678318759)) (node (lf 16174686381) (lf 1630362445917470762) (lf 16174686381) (lf 16174686381))) (node (node (lf 43432789794823) (lf 14564270279) (lf 3408159) (lf 43432789794823)) (node (lf 120407194837147) (lf 132505178595473) (lf 3449251) (lf 120407194837147)) (node (lf 58827831877675) (lf 68725987057693) (lf 128657491050586) (lf 58827831877675)) (node (lf 12416622771) (lf 139104396091597) (lf 12416622771) (lf 12416622771))) (node (node (lf 9731956877) (lf 129207314800843) (lf 3309885) (lf 9731956877)) (node (lf 8117414155484147122316) (lf 6241820755) (lf 113259361976336) (lf 8117414155484147122316)) (node (lf 1417261) (lf 6510338139) (lf 1417261) (lf 1417261)) (node (lf 1414163272303001626) (lf 132506990543024) (lf 1414163272303001626) (lf 1414163272303001626)))) (node (node (node (lf 13356032135) (lf 139100906021037) (lf 14020102025498824900668) (lf 13356032135)) (node (lf 14161436819) (lf 44535523139655) (lf 3473755) (lf 14161436819)) (node (lf 1843353) (lf 53332287332377) (lf 123155772080156) (lf 1843353)) (node (lf 96768768688270) (lf 7047012391) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 13624500363) (lf 598087) (lf 3162371) (lf 13624500363)) (node (lf 32437673631771) (lf 53331750412305) (lf 3391851) (lf 32437673631771)) (node (lf 3288670247) (lf 120960977617098) (lf 1917034) (lf 3288670247)) (node (lf 8855234388183685070992) (lf 15839617226) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 113811198713999) (lf 15638143177) (lf 3522847) (lf 113811198713999)) (node (lf 120407194820755) (lf 132505178546321) (lf 3416479) (lf 120407194820755)) (node (lf 102816082665643) (lf 139103322218715) (lf 131956428636256) (lf 102816082665643)) (node (lf 12685090997) (lf 1135039063399170220) (lf 12685090997) (lf 12685090997))) (node (node (lf 14027202705) (lf 981897982156300426) (lf 3293509) (lf 14027202705)) (node (lf 1288081172555055118) (lf 16443416787) (lf 131951059927056) (lf 1288081172555055118)) (node (lf 11879686315) (lf 778331) (lf 11879686315) (lf 11879686315)) (node (lf 103916399583387) (lf 203417436438578) (lf 103916399583387) (lf 103916399583387))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159e15e837b0545 0xac22b4c2590475 0xe822b5c2b504aa 0x12c0ca456d847a) (w 0x115627184548adf 0x81a2b8c03700d9 0xb3c1584095812a 0x118e2718462859f)) (q (w 0x12a22b9c4d70959 0x13ac21b445588aa 0x15d622e844b09d7 0x138421b45778202) (w 0x138c2704579889e 0xe4c270c4370952 0x12d622484b48af7 0x9dc19f457d874e))) (q (q (w 0x117e226845e8aff 0x130a2c0c1670345 0x131c22d458388c6 0xb241c9458588ce) (w 0x162606780fe8b0f 0x11b22c5c15b0329 0xe41e1446d89b2 0x161407f458d833e)) (q (w 0x6040c184308b1f 0x164e1e683f28b23 0x116c2248467032d 0x79c09645958202) (w 0x137426f84aa83cf 0x12c425745978722 0x122626384888b33 0xe42245c4b10915)))) (q (q (q (w 0x138c24d459b88aa 0x11ce22584728937 0x115c2cec4df08dd 0x11ce23984a08b3f) (w 0x8ea273c4e7086d 0x79a1b5c36d06d6 0x112423341e783d6 0x3b400380ea83d7)) (q (w 0x3b6165823a81d7 0x1164165c4d70925 0x123a233c31306db 0x1134235448f89c6) (w 0xd961b2823a88d7 0x11722d0c4df09b9 0x1ac085444b8896 0x168e23d823288bb))) (q (q (w 0xe422d2c21b040d 0x18408545a789c2 0x16a60d9823080c3 0xe422d5c1c1040d) (w 0x138c24345ad86f2 0x138e26f849c890f 0x122422d44918922 0xcfa2d8c2a70b5f)) (q (w 0xe7429745b384f2 0x147c06085548b6b 0x96412f83f88b6f 0x112622484c48b73) (w 0x147c2b083510aa9 0x8dc11c82e4898b 0x8440ad81f88a3f 0x133626b84cc8b77))))) (q (q (q (q (w 0x4da2dec3c707e9 0x77c1034145828a 0x6040b841df83ae 0x10fa2dfc2070416) (w 0x423085c189b2 0x137c26545c3824a 0x6660ad81988997 0x10fe220843f0001)) (q (w 0x2d2220c255048d 0x5ca2e2c003000e 0x171e0d081a30352 0x42a25ec4bd0771) (w 0x113c25e45c98b8a 0x12f600e82b2889f 0x110615a84410561 0x11922e5c17f02e5))) (q (q (w 0xbf41ba45cd89be 0x6ec11382308b9f 0xd022e8c1270252 0xb4c11d45d381c6) (w 0x113622684748bab 0x11d601d803d0789 0xf122ebc2770569 0xf022ecc0370072)) (q (w 0xc1c1b945db879a 0x59c0cf45dd886a 0x178610d82048bbf 0x14f22eec5dd0861) (w 0xd841b2437986f2 0xd960ee843286c3 0x13022f1c0e50681 0x11c623884c1898e)))) (q (q (q (w 0x131e21a81e3085d 0x17960c18187033d 0x6160c08185033d 0x67a2f2c5e5086a) (w 0x11c40fc45e78286 0x12fa238c15b0772 0x86c21945e989be 0x17b610d84308bd7)) (q (w 0xeea1f7c3ef07b5 0x160c0ca45ef873a 0x12fe2e684be8b07 0x120a2e6c21b0411) (w 0xb541cd448389b2 0x17c613b834689b3 0x42a2f9c3c90845 0x12ca2fac0670036))) (q (q (w 0xd415844b389ae 0x17e61ae823a8bef 0x8ea2fdc2910681 0x95c11d4327864e) (w 0x17e61ad85f88bfb 0xf9a076c2d101d9 0xb5415642d18b06 0x42e0847a8b07)) (q (w 0xb7411d447b8466 0x170610b820885bb 0x1322181c303085d 0x9dc15644c98962) (w 0x18061af84328bff 0x14d4301c04b09e9 0x17ee2fd83468c0b 0x181e1c380ad01f9)))))) (q (q (q (q (q (w 0xe3a304c4df08ad 0x138c27244e189c2 0xd3421b83330c17 0x7e2306c3770876) (w 0x2fc303860f8b3e 0xcfc01e82808c23 0xa641ee46138682 0x185e07182068c2b)) (q (w 0xed230cc1bb07e9 0x33c07e461b8792 0x1276304849c8c3b 0xb72193c323064d) (w 0x30419b42dd85b2 0x61c30a460984d2 0x81230ac3f907e6 0x3f230fc1dd03c6))) (q (q (w 0xc742334621817e 0xcda233c607015a 0x179c0d14623869a 0x17de01e85f68bcf) (w 0x9b422384790909 0xf4c1df46258002 0x12be26484ae8c4f 0xe3a264c57501f9)) (q (w 0x402249c4930ae6 0x13221b6c31106da 0x139421b4573819e 0x18a61ab84e08aeb) (w 0x1392315c34d09c1 0x8ca26ec4dd09be 0x18c08544818902 0x13a6274843689cb)))) (q (q (q (w 0x108a24bc4b1092d 0x3ba26ec43709ba 0x64156462d821e 0x18be16a80198562) (w 0x8c226fc4df0ae9 0xaf41c846318376 0xab400c82468c67 0x165e2cb84228c6b)) (q (w 0x12b625682cb0621 0x11ba23ec47d0465 0x18aa237c1f909be 0x33c0fd44df86ee) (w 0x18ae067833683f7 0x1282119c47f0465 0x39c1a3447f8962 0x10dc30583348943))) (q (q (w 0x182e10c82068963 0x3fa31bc04d01fd 0x18722d8c04d0b62 0xddc311461d8706) (w 0x161e21e85868c47 0x16c21bec37d08cd 0x111400044678712 0x111e2238000888b)) (q (w 0x22a000c4430001 0x1184092408b88a6 0x10de2768436824b 0x2045c4d70115) (w 0x135423e400189aa 0x111625384448887 0x111a119c4a70465 0xa5c1f7444788f2))))) (q (q (q (q (w 0x114e21d84de87df 0x16fa230c03b02e1 0x18d223cc007013a 0x16bc07f447d84e2) (w 0x13562488338894f 0xacc15680390505 0xfe40c383dc89af 0x2bc22344df87e6)) (q (w 0x5c2276c1010162 0x129c15245af806e 0x181a253c04d0582 0x86c21a45b18182) (w 0x18ee018826a8c73 0x18f60f481ed0259 0xf1431fc18307bd 0x5c0044641877e))) (q (q (w 0xed426084948c87 0x9a4120839d061e 0x64004464585d6 0x189219ec33d0bee) (w 0x9dc32045f78512 0x3041a883348c8f 0x16ae05e85aa8c93 0x8ea325c291077d)) (q (w 0xc0a1b7c36f06e2 0x96c1fa43038602 0x6f41fc425b87ee 0xa2c14382a286e3) (w 0xac00684468c9b 0xd62327c2a70546 0x15ea1acc443094a 0x9d41df4443857a)))) (q (q (q (w 0xac13744a5879e 0xd0a137c2a70546 0xe3a13ec0e704fa 0xd5c1c742a3895a) (w 0x19460ec81cc895b 0x164a329c20b0412 0xbca2c9c25904be 0xc3a32ac343013a)) (q (w 0x27c23c46578482 0x1966132834288f3 0x27432dc2810685 0x197630982f3000e) (w 0x8ea32fc3570721 0x18fa1b1c36706c6 0x18fe1df83c50532 0x165e1ab82110b2d))) (q (q (w 0x198617680af0629 0xc9619583250475 0x15a618082950ad1 0xcfa1e7c3cf07e5) (w 0x89421a46558caa 0x189e13a86268cc7 0x1996205821d0865 0x814104809b0399)) (q (w 0x15c22384848ccf 0x1984153826f00a6 0x13341fd426f8482 0x78c207466989ce) (w 0x19b6205812c8cd7 0xf3a32bc2eb0cad 0xa5411d43cf85ba 0x19c607182088cdf))))))) (q (q (q (q (q (q (w 0x1952339c2170461 0x191e323863f0472 0xab615682570c69 0x195233ac2fb0afd) (w 0x9cc11d467784e2 0x19ee0c1816c8cf3 0x101a33ec2b70b4d 0x19fe1fd840103a6)) (q (w 0x191a33bc2390ced 0x12bc1f3464784ee 0xd8e1b183428d03 0x9ec1e280370561) (w 0x19d6180867484f7 0x15fc1a1809d0679 0x884096433d84ee 0x8dc1b9457f8446))) (q (q (w 0x1a1613282b08d07 0xfca167c273059d 0xb342ea46878526 0xb4c1d784de8bab) (w 0xc0c11d46898476 0x137a181c3cd0b26 0xea426f45938d0e 0xac411e82710742)) (q (w 0x125c267468b8566 0x161c25783e8899f 0xbac18843e98592 0x1a36175830e895f) (w 0xdb605682eb06d9 0x124619984910629 0x8c2347c47303f1 0x90423346918c7a)))) (q (q (q (w 0xf661ec863c8d27 0x161a34ac1870861 0xcd2340c2c90d02 0x3440044697818e) (w 0x1a6e0b3820a8d33 0x82a069c0d30d31 0x334223469982d6 0x38c1a3469d8192)) (q (w 0x8240ec820a8d3f 0x1a8e06d82088d43 0x822352c1b30339 0x184428b46a782ce) (w 0x179c09c81a28d53 0x189601586248d57 0xcfa356c01f0345 0xc9a04ec343013a))) (q (q (w 0xaca191c323079e 0xa3c14143cf80d6 0x1ac61e782b50d5f 0x135617584d50cad) (w 0x1ace07080dd0011 0xf141e0829304fd 0xacc14885fc8d6b 0x7405a45fd8562)) (q (w 0x1ade0a38138816b 0x1ae610b82150259 0x1aee104809b0409 0x1af6060838301fd) (w 0x65235fc1dd0399 0x25c00446c188d6 0xd0c17e866e8d87 0x95612a866f868e))))) (q (q (q (q (w 0x1aac09c812702e5 0x1abc15946c58b8e 0x1b1e0b286528d5f 0x19ee1e2867b077d) (w 0xac225fc4bf0771 0x170a12ac2b504aa 0xdca098c1330262 0x170e21984310532)) (q (w 0xb92364c3c70785 0x132c1ff46cb852a 0x1b3e0db86728d9b 0xf7a215c42b0cd5) (w 0xbcc1a3466b8312 0x37c04c810a8da3 0xbcc17e83428133 0xbf417944a18942))) (q (q (w 0x91e12b82468da7 0x1b561e082930789 0x13ca233c2c108cd 0x13da36bc04f00b2) (w 0x1b5e36b85290096 0x15da36cc241054d 0x2fc28d46db80b2 0xf0236ec5450a52)) (q (w 0xaf415246df87a2 0xf0433582088dc3 0xd2431c466b8daa 0x6a409646e3878e) (w 0xd432146e5835a 0x150a321c19f033a 0x1b9e1a48351086a 0x1ba610486bb0c85)))) (q (q (q (w 0xfd41fc829707b9 0x1bae04f8346852f 0x82210fc21f0ccd 0x1542376c15f030a) (w 0x14922a8c2bf0592 0xfe2377c34d069e 0xd3c28b46f185ba 0x121e24382a48de7)) (q (w 0xa0237ac3cd07e9 0x81a37bc3470bf6 0x1c408546f9839a 0x77c37c40718d86) (w 0x14741ab855a8df3 0x124c25746ef8dde 0x1bee20985908927 0x80a1edc29907b5))) (q (q (w 0x6b409682150392 0x1ad2101c19b0352 0x59c1e246b582ce 0x131637784c48dfb) (w 0x10ca377c3c90a5d 0xa5a1edc43107b6 0x68237fc19d02ce 0xdca00ac0150036)) (q (w 0xdbc14a836b06c2 0x86c1184295860e 0x10c414a843486df 0x1c060f6836e852b) (w 0x10c216ec2dd0735 0xb7c11d4703879a 0x36e06d834085bf 0xac2382c34d0a55)))))) (q (q (q (q (q (w 0x11541c6470784ee 0x13a222ac34f0b62 0x12422bec39d0afa 0x45429e45b185d6) (w 0x1c2e18e850a8e13 0x197a386c0370339 0x45c27985150592 0x5a42c6465f823a)) (q (w 0x1c3638681a08b1b 0x1c3e0dd81b70259 0xb8616a82e10dad 0xbac25784cf0801) (w 0x5340a381a0899f 0x8d4141856a8e23 0x1c561d882968e27 0x8d430a836909ad))) (q (q (w 0xe7c0cb471784be 0xe3415f84fc873f 0x195c24784a906e2 0x131212fc25f062e) (w 0x14e21c6c3490682 0x14e238cc541057a 0x2b4283471b80b2 0x8d411c832c8e3b)) (q (w 0xfba38fc5c50506 0xc1c21543ef830e 0x1c8600f81388857 0x17ca315c3830c55) (w 0xdfc25745f38872 0x18261c08608895f 0x18da324c3830c91 0xe0c2c446378712)))) (q (q (q (w 0x195e1c086568b13 0x18ca330c3870cc1 0xc042fe4633887a 0x1c5609387148bfb) (w 0x129a23ec23508f9 0xe0426a44a78712 0x135621e86808703 0xdb2248c37f0921)) (q (w 0xe1c276436d8706 0x13b621e865e8707 0x1d2137c38904dd 0x2da039c0730006) (w 0x9fa03ac0b3000a 0x2ce1df83c1007e 0x1b8205bc37f0d19 0xdec319465f86f6))) (q (q (w 0x15a62b485fc86f7 0x165a2fec0070d8d 0x1ac35845978876 0x16c61bf85b08c67) (w 0x13b2322c3850c89 0x47403a44ed8222 0x114402d46818226 0xe741d1468d8002)) (q (w 0x1ac613b82548747 0x1402363c01f0d6d 0x146a370c553057e 0x1102391c4f1057e) (w 0xfc0b64725807e 0x10c20b6c3c1077e 0xb042a642298452 0x194004472789f6))))) (q (q (q (q (w 0x1a425e472980d2 0x1cae13b856a897b 0xf7e1e086d507bd 0x48a396c4af0aa9) (w 0x112397c2d705aa 0x118410340458536 0x118639783f88537 0x19ca398c1670781)) (q (w 0x6b411846738352 0xf4074473383da 0x81a39ac6bb0412 0x111a375c0e50dd6) (w 0x1c4420c40ab8156 0x1cde0da819e8e23 0xf0239cc33b0e69 0x13ca39dc3df030e))) (q (q (w 0xfc158473d834e 0x3943214037806e 0x1d0612085288e7f 0xd5c21d83790cf9) (w 0x86428a821b0a66 0xf1c26e467d8a5a 0xde4106867d07ee 0x86c29983570876)) (q (w 0x4b40dd82190a2a 0x13762968217042a 0x13b233ec43b09c1 0xc742bc85050952) (w 0xd5c1bc843b0cfa 0x145410d85330a5a 0x137626e85310432 0x13b621583950831)))) (q (q (q (w 0xb8a10ec21d040d 0xb8e1fa83f907ae 0x4b233ec0bf0a39 0x73e0e780a503ca) (w 0x14dc0ad84bf0b15 0x42c29f8265008e 0x24c04684bf868e 0x12fa046c0df03ca)) (q (w 0x37c0468097013e 0xc0429a81cf025a 0x1c01f86d0811b 0x23433880e302e2) (w 0x23618083730246 0x11a4225871d0201 0x153a049c379032a 0xde42ae855704be))) (q (q (w 0x151c1b68508839f 0x24c0a9815b0412 0x149c29a86d7039e 0x43c1b480f30e2e) (w 0xc0411d8257011a 0xc9419384330692 0xfbc1f68419062e 0x10c41e383cd07ae)) (q (w 0x6f40d286310b52 0x18c43368231036e 0x15fc046c231036e 0x4ec03586c48127) (w 0xb8c091802302a2 0x8e00380050dea 0x1a0430980eb0141 0xbec01182d70226)))))))) (q (q (q (q (q (q (q (w 0xe64192823b060a 0xf5c21684190b72 0xfd41fc81cb0852 0x1bd411082250436) (w 0x24c0dd808d0762 0x106419582e28047 0x3ae21486188143 0x6ec1d881230142)) (q (w 0x28604682250126 0xfd421483250831 0x48c05083f9059a 0xec40dd808d044a) (w 0x2d415a40a18126 0x2407780670216 0xc031844080cf 0x1c7c085406380ce))) (q (q (w 0x18c141803d0556 0x14dc238853e807b 0x5cc05e86430a6a 0xcfc2d9834104ca) (w 0x106419682fb007a 0xfd41e38429085a 0x8341fc82cd05a6 0x1bd411282230436)) (q (w 0xec405081110046 0x8e04981bb011a 0x3ac20c85b905c5 0xec40dd808d0046) (w 0x3ac04640238126 0xdf201ec0930762 0x11842a780638482 0x1524290850f017e)))) (q (q (q (w 0x1bd4112821b0aba 0x8c0898527023a 0x23404981bb0762 0x1434134838080cf) (w 0x18c32285548143 0x115428540638142 0x18c2a6854b0a36 0x33c33e406386f2)) (q (w 0x1512031c0630143 0x184c03185470c8a 0x10b415b832d05f6 0x16e423083c707ae) (w 0x106418b83f507f2 0x47437a82250436 0xec401181130a4e 0x19c04680930376))) (q (q (w 0xe6420c4023807a 0x8c1fa83f90852 0x23404981bb0762 0xfd201ec3d90047) (w 0x105c209803d0452 0x56c29f40238046 0x5cc0cf403d8a6e 0x1452031c003002e)) (q (w 0x1462033c0c7019e 0x9941dc408d8182 0xb5c1fc4093878e 0x4ee21c84e881d7) (w 0xaa20a8c43b0a79 0x1cb20dbc24100b2 0x1a3c19b41cf892e 0x97e09a81a08453))))) (q (q (q (q (w 0x1202169c1890dd1 0xfea171c35506a6 0x13041db430585ce 0xdb61a683908657) (w 0x4ea1bec0cd087d 0x16f209dc3c90656 0x167c08143818752 0xb241b6410383f2)) (q (w 0xc9c20c436d8872 0x7640eb85a8876f 0x98412e83f88773 0xf6624e860884bb) (w 0x1ada209c25b06c1 0x3b41cd4455802e 0xd960ec836488c3 0xac2238c3af0de1))) (q (q (w 0x3aa25fc56b0d96 0x3241be40eb837a 0x14261e683f686fb 0x652287c2d507f1) (w 0xec12a45198b0a 0xb7a12ac3c50bb2 0xe7420042db85b6 0x152620583da85bf)) (q (w 0xe742ba85e90775 0x15ae0af82968abb 0x6821ffc2eb07fd 0xec42a0457f80d2) (w 0x8f41574585825a 0x162e03285e6855f 0x920d1c0690345 0xaf427f426184c2)))) (q (q (q (w 0x192227bc55109ee 0x10e42af455185d6 0x16e638d85268b67 0xffa2dec1630dbd) (w 0x19e41df43ff8996 0x125c19883108997 0xcc627584e10992 0x13e214dc29b0409)) (q (w 0x14ca2f3c501069a 0x112c35e46098e0a 0x138c14283368c63 0xd2e1a585750b4e) (w 0x190e001800501d1 0x9b2322c0cf0a6d 0xf4c265426d805e 0xb9c1a244cb8476))) (q (q (w 0x19e6174847a8ce3 0x1af20fdc15b03f5 0x1cf4298467d80b2 0x10f421d85648d03) (w 0x4a409581be8d1f 0x54c1e382d08d8b 0xc74056833085a3 0x144e18e85128663)) (q (w 0x154a365c72f07ed 0x19ea33ec5250cfa 0xf340b6467b84ee 0x12a415f84868da3) (w 0x1a5634a83da890f 0x6520c3c187037d 0x173c1a3458f8b1e 0x18fc32a45cf8686)))))) (q (q (q (q (q (w 0x1c8a13ac23904ea 0x1442370c6e106ae 0x17cc2ac4511863a 0x1bd618e85028de3) (w 0x1b62022c18b0089 0x25c04a418b870a 0x6de1c281b6812b 0x11c21b6c37706d9)) (q (w 0x10f41f44385846e 0xe261c486da87d3 0x8221bbc3770925 0x1c1c34544718e72) (w 0xdfe1bf84ce8927 0x196a13ac4a504e9 0x1bdc17982fd0472 0x12960c1812c85fb))) (q (q (w 0x1842267c17f02e1 0x12c35e465b8422 0x14cc280855b0a4a 0x1a8e10c86a28d17) (w 0xf7a160c2c10315 0x59c37443df8312 0x1b6605f86068d7b 0x179a12ec25d0049)) (q (w 0x66c15845e78592 0xabe15b82ae8db7 0xa8a06cc0d906c5 0xd1c1a182e70692) (w 0xd8e1b483408547 0x1b4216fc2eb05bd 0x104a374c5db0302 0x11741404413885a)))) (q (q (q (w 0xaac13f406180c2 0xbb61768678885b 0x1282131c39504c5 0x1952250c00701ce) (w 0x3ea33cc2390526 0x151436e85bb0b3e 0x149a07dc5290a36 0x66c0364387870e)) (q (w 0xe1a0cdc27b078a 0xa0a13dc379022a 0x49c39043798006 0x1aaa1c3c5c702e6) (w 0x1bc42ab416582ca 0x9ec06783348aaf 0x8a224ec61d093a 0x167e13d80c70422))) (q (q (w 0xafc02784870721 0x166c31b439184f6 0x14c2243c27b057e 0x9ec2d3459b8dde) (w 0x138613d84e08b4f 0x15e22ddc2690c35 0x6d40d0457984f6 0x96e1e6825a8dbb)) (q (w 0xe3a341c2350d05 0xf6433e438f84f6 0x154c29285630a66 0x146c324852887b3) (w 0x1484324852e8a4b 0x9ec199852504d2 0x14bc2dd85308a43 0x114c29e45638a66))))) (q (q (q (q (w 0x16cc2b045bb8a86 0x9ec27345618d1e 0x12c613d84b089cf 0x40207ec27b01f9) (w 0x9ec187410184f6 0xe4e13d8392861f 0x161a07fc27b01fd 0x9ec19b458784f6)) (q (w 0xcd613d8334866f 0xc4a199c27b0665 0x9ec18a431384f6 0xc4613d8310862b) (w 0xa9219cc27b0671 0x9ec15342a584f6 0xaa613d82a8854f 0x16522bbc27b0aed))) (q (q (w 0x9ec310459584f6 0x10de13d84368b67 0x13aa2bac27b0ae9 0x9ec27444eb84f6) (w 0x188613d864e89d3 0x1932264c27b0991 0x9ec2cb464984f6 0x135613d84d48b2f)) (q (w 0x1a5a2bdc27b0af5 0x9ec2be464d84f6 0x193e13d86688afb 0x8a21f4c27b07d1) (w 0x9ec09d422984f6 0x40e13d81028277 0xd2a2aec27b0ab9 0x9ec237434b84f6)))) (q (q (q (w 0xcc613d833088df 0x12b22c7c27b0b1d 0x9ec31444ad84f6 0x110e13d84428c53) (w 0xa8a2b9c27b0ae5 0x18c4275427b84f6 0x10be208842e8547 0xb5419384150d0d)) (q (w 0x19a624b83128c63 0x167a33ec71d0a4d 0x68429a459f86a2 0xe9402382e1025e) (w 0xadc24484b50316 0x31c11446878482 0x3ee07d854e8453 0x153e16e840d0e1d))) (q (q (w 0x6dc0bc80310261 0x150c2128661032a 0x168416581eb0912 0x165422b845908b6) (w 0x14e429382410202 0x18bc0cd40318dae 0xf1c01882770e0e 0x103c1f9861503a2)) (q (w 0x153c1a4835b072e 0x48401184190806 0x16a429a8231034a 0xc608f81150cfa) (w 0xebc1f885f90735 0x17e2018c2310062 0x149a0bcc22d070a 0x123422f819b8202))))))) (q (q (q (q (q (q (w 0x149c3498538836f 0xbfc1a080bd09ea 0x1b3c09683b10832 0x90424a831483a3) (w 0x3ec2a942ff8d0e 0xb9c1adc2ff01f7 0x1b7c1fa86130752 0x74411381810312)) (q (w 0x8e433e822d0046 0xb741cd82b70dae 0x46c08f812102f2 0xd6a0c4c031022a) (w 0xea41f582e702da 0x78410a84190616 0x1b5c0c4812b081a 0x48408d8023031e))) (q (q (w 0x47c08a867d045a 0xc40bc839b05ba 0x6260db818a82db 0xc2c1d482e705fd) (w 0x4b420681e10832 0x17440c48047030a 0xadc16e811b0046 0x5e41cd816d0a6a)) (q (w 0x454116811f0cfa 0x4d403741858062 0x1c5437f85df04fa 0x8c33986b90762) (w 0x6dc0c28538836f 0x48408a816d0a6a 0x13640188179045a 0xc9a018c03102f2)))) (q (q (q (w 0xe641ca83f30cf2 0x62a018c031082a 0x62407d416d8912 0x8c170863d07a2) (w 0x7bc08a867d0236 0xfe415b850f07ea 0x4e207dc417045e 0x1a940cf8179802e)) (q (w 0x1aec0738008830b 0x18f407d80210b82 0x61429a8073028a 0x143c01384a5048a) (w 0x8bc03a838507ea 0x7b408a81210456 0xc420b81e903de 0x1c3403781a0804f))) (q (q (w 0x196c2a240318272 0x154c28d85290a16 0x8c420b83f480e7 0x16a2073c1810306) (w 0x18c31e80fb8d72 0x4e400b819f01ce 0x3ea0a2c0230e2a 0x39c096817303d2)) (q (w 0x1c540a2870d033a 0xfac05940e78046 0x28408140b385b2 0x7e4239864c8143) (w 0x14ac28a806705d6 0xe6c1a485370142 0x54c20a867d0166 0x1b2c1de863480cf))))) (q (q (q (q (w 0xc8c20c40a185aa 0x14ac36c85468167 0xc54175851d0a1a 0x12e425b845f092e) (w 0x11c0d0812f074a 0x2cc12083a900ce 0x78c33e80a100e6 0x45408d811f044e)) (q (w 0xe1401185a9041a 0x9c073816702a6 0x143c2ec86b480cf 0x5c09c86b70ba2) (w 0x19c08d819d033e 0x9c07380230c7a 0x67422a819e802f 0xf440b083f500cf))) (q (q (w 0x149200bc0e7002e 0x1ce2a9854b05d6 0x2861ec82eb0a41 0x232059c0270a75) (w 0x1ca046c0fd0c3a 0x99419940738482 0x1cc26c85830692 0x12bc18a8317047a)) (q (w 0x115c22c84e30596 0x149c01182eb011a 0x19f408a811b004e 0x1ce08f81150166) (w 0x115c27180a10a75 0x16d41bf408d8202 0x12bc29d40a18a56 0x28408084590596)))) (q (q (q (w 0x116c0b685388143 0x1b5c15b85270202 0x4b41d8850f07f2 0x19f4090822d042a) (w 0x2ce08f811500e6 0x14bc17582690921 0xd24046852b0e82 0xc5c20c83f10736)) (q (w 0xf1436b85390142 0x3a432180350882 0x82439a81c103ba 0x46c10286670d76) (w 0x19f401380230242 0x1cc118811f022a 0x11a4225819a811b 0x12c29540a1832a))) (q (q (w 0x13641a485b109f2 0xac411e82650c62 0x11c36b82e10566 0x69404681530142) (w 0x9c09080b30462 0x1b3c08f81150cfa 0xfd2013c53500e6 0x8ac20b8667094a)) (q (w 0x9c0f681e9045e 0x6cc00b402780e6 0x5e40ce4017804e 0x7a43334027833e) (w 0x1502039c36f0436 0x18f41b7408d8872 0xf6a039c07302be 0x12c08040b38cda)))))) (q (q (q (q (q (w 0xc7c190848081cf 0x3ee05f80fe81d3 0x402081c0a9088d 0x11ea0a2c04b0a32) (w 0x10da044c2f70112 0x38434c416d88be 0x5e6147842c81c3 0x60612c82570bfd)) (q (w 0x15ba0c2c43d0661 0x1abc15a4189834e 0x66e17584b08317 0xbca0dbc2eb0671) (w 0xa4413f40998132 0x204019804483a3 0x1b6c0b840338562 0xde0bf80370506))) (q (q (w 0x5cc00180650e49 0x25c328404582de 0x91c1bc82ac8103 0xfc25041e389ae) (w 0x5ec0fc41ef82e2 0x7bc0b7417b82fa 0x5f602580fe82df 0x10ca0f7c2eb0669)) (q (w 0xbac18a420586c2 0x91e1e68294845f 0x3fa12bc23f0741 0x16602c84eb0896) (w 0xfda12cc6cd0ae9 0x864104426985ae 0x5c42d785c88433 0x9fe26084e884fb)))) (q (q (q (w 0x16b2141c09f0399 0x47433e428f8592 0x10cc20480ec85ab 0x43433e40ed8736) (w 0xa3c37183e6821b 0xb941e742d98592 0xb86095854885bb 0xb4e1fa82d3052d)) (q (w 0xaca17bc1e90461 0x6cc29a42ff80ba 0xc5608a867c8617 0x15ac169431f823e) (w 0xbd4015847a85a7 0xd2c326862b010e 0x112c07f800d08fe 0x94405f84c909d6))) (q (q (w 0x1202128c5a709c2 0x1ae217ac3190636 0x100c103822b0e22 0x49c09c43218676) (w 0x5cc2e380150273 0x5442ae43238b96 0x541f784310a86 0xc840fe86c3097a)) (q (w 0x18403585690646 0x14fc19d82650806 0xa4401f828102a6 0xf2422784a880c3) (w 0x13d41fb8541051e 0x10ec085805d0556 0x16440e68543012e 0x16fc095818302fe))))) (q (q (q (q (w 0x100c030817502e2 0xcec132853d0692 0xfc14081530a7e 0x4442e2405d8522) (w 0x1a6c00d86c280c3 0xee434a401b8b02 0x1b120a8c12b04fa 0x10c40a8801b079a)) (q (w 0x1be40e686bf06de 0x86c10380970b9a 0x44408981090b8a 0x1bdc1dc82dc82a3) (w 0x5d62fd812b04fa 0x9dc29a83910a71 0xdd411b81750036 0xd1c2fd85d304ca))) (q (q (w 0xddc188853b05ce 0x29c04b81cd016a 0x123c08984f50212 0xc7425684a90b8a) (w 0x14f41ab843b0a0e 0x150c0878517022a 0x17200dc11102a2 0xd1c2e985390bae)) (q (w 0x14ec173823d0482 0x10841bb83110626 0x29c00d8207041a 0x12a424783570212) (w 0xc7425684ab0b42 0x14f421d81110a0e 0x150c0878517022a 0x204104401b82a2)))) (q (q (q (w 0xcda00dc01b0416 0x175c132853b018e 0x126c189823d056a 0x150a02ec537091e) (w 0x31e2a080818046 0xe3c2c381518876 0x9041894175863a 0x14e20c1c507063a)) (q (w 0x424053818300ba 0x6c18e810f0a2e 0x141c0ba84a9091e 0x13d408a853d0222) (w 0x183c07f405d8226 0x1172084c231041a 0x5d6359801b8036 0x8b402e86e70a2d))) (q (q (w 0x175c1de853b021e 0x68c15a801b0b8e 0x11742fa801d002a 0x18b200ac00300d6) (w 0x160400a80050006 0x26419f401b80d6 0x6cc08a84bf0a3e 0x6c13b870700fe)) (q (w 0x1cea00dc06b0342 0x147c30f83730bd6 0x59c2ef81b30dca 0x43c08a811301de) (w 0x175c13980050006 0x6c00f82b5079e 0x169a00dc06b002a 0x131a00ec43b06ae))))))))) (q (q (q (q (q (q (q (q (w 0x1794096806307de 0x26600185c7026a 0x3be2a1801d0e11 0xadc06b85170132) (w 0xad41e7818b0676 0x5400185c7003e 0x3ba04cc01b00d6 0x1c4c15b83ef052a)) (q (w 0x1ac0d080d50a2e 0x18cc00f81a303fe 0x26400d800301c6 0x13042f740d7802a) (w 0x9943738337093e 0x35c01b82b10526 0x68c0d0815303fe 0x14ec3198517003e))) (q (q (w 0x14fc04c80e301aa 0xc00a80bd0036 0x1ac355401580d6 0x139408880b48037) (w 0x6c1c380070076 0xde00a817500d6 0x2660b981390b8d 0x1ac01b82b5007e)) (q (w 0x1ac355801502ea 0x5400d4037802a 0x84421e80c68037 0x113425481f90b5a) (w 0x14ec1a784a30936 0x14dc29d834f03de 0x5d406f80bd02a6 0x5a400480d30a2e)))) (q (q (q (w 0x1c2400a80370036 0x1bcc02e403f856e 0x1ac402ec53b021e 0xfc22e81150a7a) (w 0x17201fc03700d6 0x8342ee405d820a 0xd3c2cf82290a86 0x2d629e853b0a2e)) (q (w 0x2d4068805d08b9 0x54c0ba85370a7a 0x1c1c00a81690012 0xac41de827304ca) (w 0xdc00d806b007e 0x98c1b54015822a 0x19a4275401b872e 0x54201fc241006f))) (q (q (w 0x444283405d887a 0x15ec08a853d063a 0x45429e805d057e 0x13d200ac0150a72) (w 0x168a00ac0150226 0x10fa02ec2c3058e 0x9fc1dd40b58486 0x6540808680818f)) (q (w 0x1622068c46b08be 0x9dc12a40d382da 0x37e025858e81af 0x59c0cf81430b01) (w 0xe601c817881df 0x153209ac3010b85 0x13ba09cc52d0712 0x14442af4151863a))))) (q (q (q (q (w 0x5b6304852c82d3 0x5ce27b87270abd 0x4020b6c16d0b4d 0x57c3484175815a) (w 0x16c20bcc19f0d72 0x7c0c54183847a 0xd9407984708317 0x7e610d85e10b9a)) (q (w 0x5d20fec4c50be5 0x145427885030096 0x7fe175849c82eb 0x87a06fc0bf01bd) (w 0x102410242118256 0x10ec2564205846e 0x8a621e828e843f 0x9d212ac2990cf1))) (q (q (w 0x10ec31442638c4e 0x9d621e844284e7 0x165a12fc06904bd 0x1bd213ec2bd0792) (w 0x762bd8513003a 0x9fe2bd86e109c1 0xc74289834d0a19 0x4b2140c3930b5a)) (q (w 0x1cec0cf428f86ca 0x2ec08e8024852b 0xa660b08026804b 0x1be002800700dd) (w 0x14b2128c34f04a1 0x904187416d82da 0xd0c3698346858f 0x36613c80d885bb)))) (q (q (q (w 0x160406e801f0011 0x40602b8100861f 0xa9e36b839f054d 0x112c29c863709e9) (w 0x56c237431389d6 0xc8e322853a8643 0x8be2958741045d 0xbac0cd85ab04b1)) (q (w 0xa1414683b4866b 0xa361ce853e850b 0x60633a81810475 0xaa219bc4bb0759) (w 0xb441e242a98916 0x53c13042d1877e 0xd1e15f857a84c3 0xce21adc3a90ad9))) (q (q (w 0x14ba19cc2eb019e 0x14c21b0c52b05be 0x73a025c4ff0096 0x181a0e7c4eb0af6) (w 0x1940b2436b86fa 0xf7c1e040658006 0x986130841882cb 0x59c2ef81b30529)) (q (w 0x49c0af8026852b 0x59439d86bc86eb 0x69c0a2416582ce 0x35e06b867a86ef) (w 0xde61a486590cbd 0x199a1bec2650c45 0xdfe0b386fd03f2 0x3a2123c25b048d)))))) (q (q (q (q (q (w 0x1b1c15941038206 0x91c284425b8342 0x96e12d83f8848f 0xe1608a821b06fd) (w 0x19fa1c3c3ed00cd 0x304286439189a6 0x130c25482d88183 0x14321cbc57905b3)) (q (w 0x12a4071849b03de 0x13bc1c582290246 0x13429c438b817a 0xc3c159439989ea) (w 0x74408385c30a3e 0xe1437e837f0676 0x86c35380f308ea 0x6c410d83db0bd6))) (q (q (w 0x6b4096840b0366 0x57c108407380e6 0x10f429e407380e6 0x1bec11841b18a82) (w 0x74610d821102fe 0x14ac2ac837709f1 0x8440d883348423 0xd2410d812306d2)) (q (w 0x60c108430f8a6a 0x994187835f0036 0x19f41a48023077e 0x109c20180730a6a) (w 0x6e40a9814b029a 0x199c0e8812d0e02 0x73200dc40b0436 0x6c14d8171000e)))) (q (q (q (w 0x1cc10d840b0cce 0x5cc0e7401b83a2 0xe542b486eb0362 0x6e420c806d062e) (w 0x5341de816b000a 0x199c0e687010292 0x17b433e8073025a 0x86c0e8801b07b6)) (q (w 0x84004406d8046 0xac43418021848a 0xef40b5820105ba 0x7e41e2407580ea) (w 0x1e403e813700ea 0x61c090811900fe 0x4a40eb81c906de 0xf6c2f6807300da))) (q (q (w 0x8c10d81d10036 0xc2404780a480db 0x1e60f481e480eb 0x6e420c83950245) (w 0x4b43808149029a 0x81c079807500f2 0x74410d801b00da 0x53418084188037)) (q (w 0x4b42e187010292 0x185c03a8079022a 0x1b610d810f040e 0x45420c869f0269) (w 0x1c040a4814d077a 0x43c09686670506 0x8c10d83db0bda 0xdbc089818680eb))))) (q (q (q (q (w 0x1b403a812903ae 0x1c2036c0230bda 0x192c1b940718be2 0x14003817100e2) (w 0xc1c35f82830402 0x1a0c265802080e3 0x38406e8107020a 0x1c4103829b0c2e)) (q (w 0x50c0a581150226 0xc1c09686670e02 0x43c036840b084e 0x744039821b0036) (w 0x964175853a8037 0x156421e85548043 0x14341a7838a80db 0x1c60b4831d0dea))) (q (q (w 0x1c42a084d509e9 0x45430b853d078e 0x6e40d28023021e 0x744103812d0e02) (w 0x86c00d86650c72 0x13ec0a2852c80e3 0x14c418e84d480eb 0x13ca03cc1450a0a)) (q (w 0x1e427784ff030a 0x126411740798422 0x3b436b858f01a2 0x17ac03c80750822) (w 0x2f40a98639078e 0x14d410d86650cce 0x1c433e86550046 0x1cc103829b077a)))) (q (q (q (w 0x199c2f584090c72 0x1c040dc81a50436 0x74400d8665025a 0x1b41ff846480e3) (w 0x11c29a8021032a 0x8609181c10216 0x118433e86d70141 0x8408a8535064e)) (q (w 0xf4c1a2804301ee 0x2540488171077a 0x1afc1418201000e 0x54c0d281b900e2) (w 0x102409686670e02 0x17ac31c86650806 0x1cc10d80230036 0xb44298401b83a2))) (q (q (w 0x860a983bd0b1e 0x842c7843d0a61 0x11040b986d70a7a 0xec2b884cf077a) (w 0x69429a866702a6 0x1062010c6c5017a 0xc941de833f084e 0x81412a84cf05e6)) (q (w 0x6fc0a686c50cce 0xdbc039821b023a 0x190c0e8801b03ce 0x45c0108003000a) (w 0x44408e811f06de 0x1cc10d81d103ce 0x1afa010c0230036 0x1a0c11d403b8136))))))) (q (q (q (q (q (q (w 0xa6c1df833b0522 0x18e421883070076 0x74408f81170042 0x8600d80730436) (w 0x10f40c4846305b1 0x14b421e83968077 0x13d2021c4f30a62 0x17340a985350076)) (q (w 0x694021853d0a82 0x2e418080248077 0x5bc00183730d06 0x17b438183d7099e) (w 0xa3c0ee81c903b6 0x169401d81bb0e1e 0x47408880210b9a 0x45c0f3836f023e))) (q (q (w 0x86c03981d10036 0x14dc0ad80de8037 0x14d428b84f50a7e 0x140421c84fe8043) (w 0xee0468542804b 0x10e29984390a61 0x1b601e801b0075 0x1c629e843b0101)) (q (w 0x1b60368073802e 0x150a03ac2650569 0x51203cc53d0876 0x48402180250cfa) (w 0x1b42b0811f022a 0x133a012c073034a 0xb8433386bf000e 0xb840e540438d2a)))) (q (q (q (w 0x94039818f0086 0x75c00d81ca804b 0xea012c0250462 0x960128079002e) (w 0x764021c21b0395 0x1f600b80250076 0x158203cc02300f2 0x1f403c81d90086)) (q (w 0xea40754025804a 0x8405e85a48087 0x150427a81a70b1e 0x1cc012806d031e) (w 0x9608a85268043 0x63c30280f10041 0x8408d85168043 0x9403981b10242))) (q (q (w 0x1cc01d80730362 0x99436483e48043 0x129c233829f054e 0x840c780d70a72) (w 0x69c06f8153017e 0x8629b852709ea 0x71405182ef0115 0x7da036c0bf0152)) (q (w 0x14ea03cc20f0386 0x554098802100da 0x65c29b80df02b2 0x63c30284f5034e) (w 0x7ac24480790a4e 0x116422d859d0892 0x14dc07d80bf08ae 0x145c29386050036))))) (q (q (q (q (w 0x4840c785410076 0x141c00b81150236 0x6f41344017823e 0x1b600b80708043) (w 0x5e03680170361 0x8c0d487330165 0x9a036c0170a6a 0x8c40f4812d0df6)) (q (w 0x5c29a873300da 0x1c601181b080db 0x5c29a87330259 0x14ec0ff853680fb) (w 0x45400d867d0a4e 0x1c42198349023e 0x6c203ec07d0816 0x1f4011840b0c02))) (q (q (w 0x5c29a8733025a 0x1dc148804080fb 0x16341e1843501ea 0x5841ea819f031a) (w 0x14d4036807d0352 0x10a41db4041802e 0x6741e086d5028e 0x14dc05f810902a6)) (q (w 0x86c00a81b10a4e 0x18f40118221025a 0x5c29a80410446 0x1041128517008e) (w 0x13602682c080db 0x14dc08f86a90a0d 0x54c00a81b10a4e 0x894106806d033e)))) (q (q (q (w 0x14d402080230436 0x1b6020822d002e 0x6742c580630011 0x88c00b8535008a) (w 0x11603680410436 0x4bc09280b5074d 0x674041828d00f2 0x12240268539008a)) (q (w 0x116422d859d0966 0x54c0ae815708ae 0x2fc28386110c0e 0x48408a84f50a4e) (w 0x1c408f80230a82 0x4b428b813d035a 0x83400b85350a7e 0x10411082250446))) (q (q (w 0x10410d853700da 0x10dc00bc0730076 0x10600b85768077 0x14e2022c01700b1) (w 0xe4a026c4f5009e 0x5c1c7404f802e 0x18e00b83e680b3 0x108a036c01707c5)) (q (w 0x5c20f4071802e 0x1de00b85ac80e7 0x15e203cc01709c1 0x5c273407d802e) (w 0x20600b857480ff 0x13a2041c01709d5 0x5c264408b802e 0x23e00b857a811b)))))) (q (q (q (q (q (w 0x193a04ac0170af9 0x5c2d340a1802e 0x29600b855c8147 0xd2a059c0170711) (w 0x5c23740b5802e 0x34600b83308173 0x9ea06ec0170ae5 0x5c24340df802e)) (q (w 0x3b600b819a81c3 0xa8a01fc017007d 0x5c06340f3802e 0x3d600b8250818f) (w 0xa0201bc017006d 0x5c09c40f7802e 0x7600b801c820b 0x962083c01704fd))) (q (q (w 0x5c1894109802e 0x34e00b80d28217 0xc82091c01702d9 0x5c1a34129802e) (w 0x5e00b81ce826b 0x136a09bc07d0951 0xe74195413980fa 0x9cc2a1413d8116)) (q (w 0x50e29e83170a2e 0x15020a2c31700f1 0x1c74046414784ea 0x44c2938325017e) (w 0x161c29c84f50cee 0xd3c29d834904ea 0x6c29b83170a2e 0x52e01185408293)))) (q (q (q (w 0x4de0a281370292 0x20c24b831f095d 0x4dc29e83170a76 0xc9c12a842e828b) (w 0x4dc29e814506be 0x2f40468024826f 0xd7418882e70682 0x125c257853b064e)) (q (w 0x14f20a2c3170106 0x145c18b814504e6 0xc520a2c1370a86 0x4dc0a281430652) (w 0x1fa0a1c11b026f 0x28a0a2c4af0596 0x12d40454149869a 0x14ec0698526829b))) (q (q (w 0x27400440d38a6e 0x9c4166801901b2 0x6609b823506ce 0xf420e830501b5) (w 0xab413280a5076a 0x2041a484cd0bd2 0xc5c146807900fe 0x14fc0a1853d026e)) (q (w 0x23a00cc0190302 0x150400c80d9856e 0x660a1853d062e 0x50c29e831701b1) (w 0xed40ae826a81b3 0x36c29b828d027a 0xcbc09b823b05f6 0xd240c0853f0792))))) (q (q (q (q (w 0x168c24180810bd2 0x1e41458353058a 0x14f414e8317011e 0x18ec1da41558286) (w 0xf2429f828d027a 0x1a242d185410906 0x14e420d82370492 0xdac2d141598a7e)) (q (w 0x1ac11f82430a4e 0xea414684930742 0x36c29a853709be 0x55417d85410032) (w 0x14e40c081590476 0xa2c1a480d9026e 0x17a403f84b3011e 0x141c041844b0102))) (q (q (w 0x1e41a9841b064a 0x50c29e84530a76 0x43401f4019862e 0x23c15f84f5026e) (w 0xc940a1853d062e 0xba41ac40198032 0xc5c15d82c70cae 0x50c29e813701e2)) (q (w 0x8f417f406b8516 0x14ec06880b70a4e 0xc9428380d90302 0xb2c00c806b0a72) (w 0x14f403c808f00fe 0x78a05bc3170286 0xbe405040d1865e 0xbac1c840a185d2)))) (q (q (q (w 0xa3405083590466 0xb1416484f5016e 0x1e4145813701e2 0x50c29e8317011e) (w 0x2de00c807f099a 0x2841ac825304ad 0x150418180d1051a 0x150c0358539016e)) (q (w 0x36409b80f10032 0xc5c04780790516 0x12cc16581430a7a 0x50c196401980fe) (w 0x45c00c8239046a 0x51c29e4019826e 0x1c2c2a6406b8a72 0x2de0a884fa8143))) (q (q (w 0x17ca068c35103dd 0xf2409e40d98272 0x14bc07384fc81b7 0xec02686c081cf) (w 0x2a605480aa809b 0x732055c2db07ed 0x1a84096410d86ca 0x3be0b380ef0dda)) (q (w 0xc42093c1270531 0x179c2b241378112 0x12a4027845300f2 0xb2405b404f80fa) (w 0x12a402780f702d2 0x6c0b2404f80fa 0x41c15f80b681ef 0xa84047401d803a)))))))) (q (q (q (q (q (q (q (w 0x8a427a4139806e 0x1a220a1c5410a7a 0xb720a3c5d508fa 0x1102003c279000e) (w 0x1c01a82790006 0x112c30280fe8007 0x5341d140078106 0x92c1458088806b)) (q (w 0x90415480828113 0xa9414380a2829b 0x546041848b0572 0x14d2039c40300e5) (w 0xbc063405f80be 0xc34310402d805a 0x57c29a4155815e 0x4e609c804082b3))) (q (q (w 0x4da077c0ef0a69 0x92c00780290516 0x2340208079092e 0x5c2aa8083006e) (w 0x2240474017828a 0x104014800f00f2 0x20c24b8311011a 0x6a4093400f806e)) (q (w 0x3fc017814c8053 0xaec16382ed00a6 0x117c16584890c92 0x22c03c808f0162) (w 0x90401f803b00fe 0xde37e8534805f 0xaf4120864904dd 0xd24338403f86f6)))) (q (q (q (w 0x2260d5837480a7 0x4bc09e83810069 0x154428b412782a6 0x2aa09bc11b0a76) (w 0x9f42a040ab836a 0x14e429b85170a7e 0x5360aa82f4828b 0x14dc28b80f50a75)) (q (w 0xd5403b40f58a7a 0x1a7417a80778572 0x1f404680570952 0x189209cc0410272) (w 0x3b419c80af050e 0xf2c0364155801a 0x2ac29a406d850a 0x57e15b833c8157))) (q (q (w 0x33434e80a90201 0x40631f83428153 0x176c368817f048d 0xbd401741618dd2) (w 0x4e403b814c82d3 0x14dc2a1806b0e32 0x122c03e84a90a72 0x47428340778106)) (q (w 0xf409d85428273 0xf6146853f0a82 0x141a09dc3690cc5 0x4ec08e85170db2) (w 0x4f40c483c709ea 0x20c225815b0a82 0x14fc01e803b08d6 0x84c2228476829b))))) (q (q (q (q (w 0x15402880850386 0x3740fd812902f6 0xc8c069813d01e2 0x56c07c80f50a76) (w 0x106c0a6803b089a 0xf629a853f007a 0xda409d80930685 0x100402985f280a3)) (q (w 0x186c0fa81f304ca 0x14fc05e828d01b6 0x133403e84db0a82 0x150c04085e900fe) (w 0xad435686aa80a7 0xe6408c814480ab 0x186c0a9826500aa 0x14f429f828d01b6))) (q (q (w 0x2042f48541007a 0x150c02980ff008e 0x422029c0830896 0x10cc17381f50806) (w 0xda4112836300a2 0x17a405e80bf0a2e 0xbd403c40518102 0xac21a84470692)) (q (w 0x2941e38289041a 0x101a02ac13d0172 0x10041fe82e903aa 0xfa4346409383ee) (w 0x1b409f816905ea 0x70c09283ab006a 0x10fc22384d10126 0x2bc02a815d02ae)))) (q (q (q (w 0x1fc266807d0986 0x2042f4803b089a 0x112c07f800d0836 0x63c146808d0106) (w 0x14f429f805300a2 0x141a01ec541007a 0x161c0248103022e 0x12a4006811909ea)) (q (w 0x3d406980dd016a 0x150429e80f900fa 0xf4191800d8a76 0xdec114805a807b) (w 0x4223845105c6 0x197c02b8567049a 0x99413b853900d6 0x150419185430202))) (q (q (w 0x1f404184a90916 0x33405e803d031e 0xe6415240018192 0x99413b82c90a72) (w 0xda408c834309ea 0x2fc05e85410a2e 0xf400080830916 0x629e80cf0a76)) (q (w 0x12601e864700ed 0x47439582e50e0d 0x189c01f867d0a72 0x3fc02385410092) (w 0x12a4225848b092e 0x3e403e8083011a 0xcbc000803d0766 0x4006403f8a7a)))))) (q (q (q (q (q (w 0xde41bd4001807e 0xc8c06b85390b72 0x3629a80f9017a 0x14e406b81550a75) (w 0x34022808d01fe 0x12a4225848b08fe 0x14d41d9807d0106 0xf4000853d0a82)) (q (w 0x4d405480e88003 0x13d429c839902a2 0x31a006c0830896 0x2640a9801f00ea) (w 0x104023819f0342 0x141c0068003015a 0x2fc1918517022e 0x23a006c28d0366))) (q (q (w 0x4bc15b8095061a 0x11c1cc81a104b6 0x112c006808d01fe 0x40d9853f0106) (w 0x1b740938736801b 0x46428b80fb008e 0x340d980830896 0x1812006c53f0002)) (q (w 0x6641d185b90086 0x9aa00fc53501f2 0x33434e848502d2 0x56c09e8289019e) (w 0x1c0108538807b 0x7c099803d008a 0x31c1e384b308d6 0xa3409e807f0076)))) (q (q (q (w 0x14fc006853502b6 0x9dc29c40078002 0x3e433e802f01be 0x45c283831d017a) (w 0x1c19180bf0a2e 0x974009857e801b 0x78407080bb0a72 0x150c2e8822706ae)) (q (w 0x16a408b85170366 0x19f40f3811d09ea 0x8c04680f9014e 0x1c01480010032) (w 0xe0c0b4400d801a 0x35c29c85b902a2 0x112c07c80cd0646 0xac2009c5350106))) (q (q (w 0x35c16b853b06fa 0x3fc29c84f5008e 0x11fc009804502fa 0x58404185430896) (w 0x1c000800d0a6a 0x46c000c5370a7a 0x362d48534800f 0x47c28b867d0b65)) (q (w 0x4041844b01f2 0x13d2000c0070a6e 0xdb429940078312 0x4e29584f30a62) (w 0x23c1a4815f0989 0x7e041859900b2 0x76083801d0141 0x14d2010c1670a69))))) (q (q (q (q (w 0x63c2b8402980d2 0xf60ce8534805f 0x5c201fc1af0a69 0x63c23c4043831e) (w 0x14635585348093 0x14d2029c5fd0a69 0x1ccc29a40558406 0x166394853480af)) (q (w 0x14d202dc73f0a69 0x63c2df40698346 0x19e033853480d7 0x14d2018c0310a69) (w 0x1cc429a4015802a 0x9e013853480db 0x14d203ac2d30a69 0x97c29a407782f2))) (q (q (w 0x1960328534811f 0x14d2049c1650a69 0xe1c29a4099852a 0x2260448534814b) (w 0x1e2053c0f70a69 0x161c0a540a9863a 0x44c27a853d063a 0x429381110a0e)) (q (w 0x2a2056c07d0952 0x2b42a180a986ae 0x444283810f0a2e 0x9429e80010a4e) (w 0x164c15840018002 0x150c0a4853a804b 0x2e60f88000815b 0x178404d833b0219)))) (q (q (q (w 0x204dc0010b9a 0x9dc01b40bf8036 0x26c1e240378002 0x26e00080210126) (w 0x150a063c6a30001 0x26c29f80c981b6 0x26e2a080010036 0xd5c18e81390285)) (q (w 0x31c2a18517043e 0x12a400d809b02a6 0x6e000853d00fa 0x204dc2150001) (w 0x5ac00040c782c6 0x860108000819b 0x2067c0e50001 0x35400040d381c6))) (q (q (w 0x35e104800081ab 0x206dc2070001 0x2e40e340dd8416 0x37e0ac80008173) (w 0x2070c2170001 0x12400040e383be 0x3962f180008093 0x2074c66b0001)) (q (w 0x14c00040f18ca6 0x3d62e6800080a7 0x207bc5c10001 0x1ae4000405580aa) (w 0x3ee26e800081f3 0x2080c21d0001 0x1ac000405b80b6 0x40e333800080d7))))))) (q (q (q (q (q (q (w 0x2083c2190001 0x1b400041098c16 0x1d603a800080db 0x203bc0770001) (w 0x194000410d8b7a 0x24e049800080cb 0x204cc0990001 0x22400041258d42)) (q (w 0x3be07780008113 0x1002000c0a70001 0x2160428087051a 0x149c07e82d50215) (w 0x23a043c03b08be 0x1ec1b8408f807e 0x1be07780f100de 0x1ba02dc30b00b5))) (q (q (w 0xf04052805b0042 0xde00d8021006e 0xfdc33782ab00ed 0x8e41ee830b0e2a) (w 0x2240118147046e 0x1da02dc01b006e 0x24185808f0052 0x16c06780030036)) (q (w 0x274149865c8007 0xfc1d8841307ea 0xa606d8101025a 0xebc05582550475) (w 0x1438a80750062 0x1bdc04f82f10052 0xc2c044805305fa 0x6e01b80030036)))) (q (q (q (w 0xc00d80bd010d 0x6e38c80ac8007 0x20c23f81b70a75 0x2d417a85868053) (w 0x2c42a0868d088e 0x3fc015853b015e 0xec22f802901fa 0x168a015c07d0952)) (q (w 0x74c05c826708da 0x186c1fd831b0632 0xa342a185bb05be 0xbac06585410a7e) (w 0x130414e853b0056 0x24c03f84cd0116 0xed402f86848057 0x166c00985b5056e))) (q (q (w 0x12a429981230a5e 0x24c04584c100fa 0x6c05f80030056 0x4e29e8003017e) (w 0xfe200dc0210bb5 0x29418580990072 0x8400d83c1078a 0x4a001c0030026)) (q (w 0x19c14b401b8046 0x3e4006402b8112 0x3618587150c7a 0x4c04480030036) (w 0x941ad82b28007 0xa00dc39d0027 0x98405d4003802a 0xc6033850e804b))))) (q (q (q (q (w 0xde28b80f30a75 0xda01cc18b00d1 0xfe090811b0732 0xae07a830b0055) (w 0x14e29f80c90a81 0xe6032803900a1 0xc2c052803100dd 0xc010800100da)) (q (w 0x2fc00680528003 0x4006c15301be 0xf435b84ec8043 0xa0c116822b0682) (w 0x49406e80d7000a 0x86001802101e2 0x9c06c820d00ad 0x14c428a805506a2))) (q (q (w 0x14bc29580590a66 0x3d401c8047006e 0x158a013c11b0056 0xfc294852b0b6a) (w 0xac04584c1004e 0x4010800d01ea 0x23429340018006 0x2f4001811f0cfa)) (q (w 0x1502000c0150002 0x7ac0268681000e 0xc7406040038116 0x5c04685b70dea) (w 0x19f4118812101f6 0x7b408c811d0372 0x16642628142800f 0x30c2fb400d8106)))) (q (q (q (w 0x3441998071018a 0x5d410882eb06a2 0x1a2c006811f0cfa 0x36c084800b041a) (w 0xecc0a981cd0012 0x11fc225829d019a 0x1c03e84db0106 0x31c09680bf0c8e)) (q (w 0x13c29e40098002 0x45c08d867d0422 0xd44199400b8002 0x19f40ba821105d6) (w 0x2c345800d023e 0x14017844104ca 0x112c23f80070012 0x54c00086470106))) (q (q (w 0x1e063812d017e 0x41405980a1001d 0x8c407d811d0cfa 0xc09081ed0372) (w 0x4063812d000e 0x54c05f805302a6 0x1e07a80e88007 0x150a004c1fd0a7d)) (q (w 0xe34005c5410be6 0x1f426d81210a7e 0x92006c049041a 0x19f4073400f864a) (w 0xd24215800f0016 0x20c22580e50bf6 0x834000807d09b6 0x4dc1b04005800a)))))) (q (q (q (q (q (w 0x1fc266808308fe 0x12c07985228017 0x3ec1c680090aae 0x34002868b0016) (w 0x704048809703da 0x374096820d0092 0x41c07b810301e2 0x136c041844b01ea)) (q (w 0x4001800700fa 0xca002c0230007 0x8340394007829e 0x18641188419078e) (w 0x4b42c2870f03da 0x136c1f0810d0013 0x38406d400b80fa 0x4c420283fd0382))) (q (q (w 0x3603f84cd02ee 0x262a183e10011 0x93c0a08447066d 0x25401a81970022) (w 0x3c0068008801f 0x10407f8085005a 0x112c00c854307c2 0x7ac03e84db0106)) (q (w 0xa3403f84cd0116 0xb5c00d40098a7e 0x2402385b90c06 0x22c25a800b0a7e) (w 0x1429385430032 0x145a001c0030002 0x464283853d0152 0x2fc2a1811d0242)))) (q (q (q (w 0x4940a9818909ea 0x149c2a0808b03d6 0x652002c0010006 0xbda004c1bd0c06) (w 0x24118400b8136 0x26c06b80e302a6 0x2604581eb0a4e 0x69404d80e30461)) (q (w 0x2e0de800a801b 0x4002800d0011 0x2c27a40038006 0x149c041844b02fa) (w 0x1600180bd0002 0x46416b800704d1 0x1c3c29c84f501d6 0x5f407f8047025a))) (q (q (w 0x43400180bd008a 0x4041844b000a 0x99401440058a4e 0x13d432382cf0c82) (w 0x5f407f80470a72 0x112c00180bd008a 0x149c00080050106 0xabc1d34005817e)) (q (w 0x64c0c8806304ca 0x150402983c90c36 0x1fc259807d0986 0x14fc14680810bd2) (w 0x4a003c543008e 0x11c05f800705ae 0x11407f84f50a72 0x12cc146852702fa))))) (q (q (q (w 0x2f401d807f08be 0xe0008003000a 0x3c40e6812b0085 0x7429e400580d6) (w 0x44c08880bf021e 0x98c2e740078006 0x14f2004c0bf04ee 0x9b4306400b803e)) (q (w 0x17417581ef0906 0xc7418c82c30a1a 0x20c23f80a30a26 0xa7400580b70a7a) (w 0x2408884c50766 0x43c0038113017e 0x18427240098006 0x2400280008017))) (w 0x1600180070016 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,46),(1,158),(2,15033647250),(4,15772418202),(36,128657021624367),(60,6510313560),(62,413),(95,253),(105,14698143899),(106,10671595675),(118,6174760986),(271,1585335794821431325),(454,9298167934925336166493),(610,1135030266030686301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2521581,get4 s2521581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2521581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (w 0x14f403c831d0a0d 0x2fc0878049071a 0x1408880090002 0xc7410f40018006) (w 0x15542ad851d0a1a 0x44403e80ed0952 0x2f406980d5098a 0x45400180bf0002)) (w 0x6 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h31 h55 h59 h61 h80 h95 h96 h123 h124 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u43 := (R (R (R Z4039 u27 27) u91 91) u107 107)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u51 := (R (R (R Z4044 u27 27) u91 91) u115 115)
  have u57 := (R (R (R Z4047 u27 27) u91 91) u121 121)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2521581 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1490,(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z402,(R Z1901 u97 97),Z3641,Z402⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z2154 98),Z3917,(R (R Z749 u16 16) u31 31)⟩,⟨(R u82 Z1107 82),(R u63 Z2396 63),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z139,(R u96 Z1539 96),(R Z3200 u61 61),Z139⟩,⟨Z455,Z1965,Z3739,Z455⟩,⟨(R u96 (R u80 Z823 80) 96),Z2241,Z3956,(R u96 (R u80 Z823 80) 96)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R u51 Z2615 51) u55 55) u59 59),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z295 u66 66),(R u51 (R u43 Z1763 43) 51),Z3318,(R Z295 u66 66)⟩,⟨Z622,Z2021,Z3806,Z622⟩,⟨(R u18 Z983 18),(R (R Z2325 u111 111) u125 125),(R (R Z4046 u27 27) u91 91),(R u18 Z983 18)⟩,⟨Z1235,(R (R (R Z2748 u113 113) u119 119) u125 125),Z1235,Z1235⟩⟩,⟨⟨Z340,(R u98 Z1841 98),Z3488,Z340⟩,⟨Z658,Z2057,Z3880,Z658⟩,⟨Z1053,Z2361,Z4140,Z1053⟩,⟨(R u82 Z1331 82),Z2859,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1497 u95 95) u125 125),(R u124 Z3003 124),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z424 1),(R u34 Z1911 34),Z3684,(R u1 Z424 1)⟩,⟨(R u80 Z755 80),(R u98 Z2161 98),Z3924,(R u80 Z755 80)⟩,⟨(R u82 Z1120 82),(R u63 Z2402 63),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1643 96),Z3221,(R u1 Z205 1)⟩,⟨Z513,(R Z1984 u55 55),Z3758,Z513⟩,⟨(R u82 Z907 82),(R u124 Z2268 124),Z3969,(R u82 Z907 82)⟩,⟨(R u96 Z1210 96),Z2647,(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨Z302,Z1799,Z3335,Z302⟩,⟨Z630,Z2031,Z3831,Z630⟩,⟨(R u82 Z1007 82),Z2329,Z4060,(R u82 Z1007 82)⟩,⟨Z1267,Z2755,Z1267,Z1267⟩⟩,⟨⟨Z345,Z1866,Z3542,Z345⟩,⟨Z666,(R u57 (R u43 Z2067 43) 57),Z3884,Z666⟩,⟨Z1065,Z2365,Z1065,Z1065⟩,⟨(R u124 (R u96 Z1433 96) 124),(R Z2884 u55 55),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1510,(R u124 (R u123 Z3100 123) 124),(R u1 Z103 1)⟩,⟨(R u65 Z440 65),(R u98 Z1936 98),Z3718,(R u65 Z440 65)⟩,⟨(R u96 (R u80 Z809 80) 96),(R (R u43 Z2193 43) u59 59),Z3936,(R u96 (R u80 Z809 80) 96)⟩,⟨Z1132,(R Z2459 u16 16),Z1132,Z1132⟩⟩,⟨⟨(R u1 Z213 1),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z3225 u125 125) u128 128),(R u1 Z213 1)⟩,⟨(R u43 Z530 43),(R (R Z2008 u111 111) u119 119),Z3763,(R u43 Z530 43)⟩,⟨(R u51 Z924 51),Z2283,Z3977,(R u51 Z924 51)⟩,⟨(R u96 Z1216 96),(R u124 Z2691 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨Z314,(R u34 Z1810 34),Z3385,Z314⟩,⟨Z645,Z2042,Z3842,Z645⟩,⟨Z1021,Z2339,Z4110,Z1021⟩,⟨Z1288,Z2783,Z1288,Z1288⟩⟩,⟨⟨Z349,Z1880,Z3594,Z349⟩,⟨Z671,Z2097,Z3896,Z671⟩,⟨(R Z1072 u81 81),Z2375,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1447,Z2904,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1529 96),(R (R u124 Z3123 124) u128 128),(R u65 Z127 65)⟩,⟨(R u65 Z447 65),(R u98 Z1948 98),Z3724,(R u65 Z447 65)⟩,⟨(R u96 (R u80 Z817 80) 96),(R u43 Z2224 43),Z3945,(R u96 (R u80 Z817 80) 96)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u80 Z2479 80),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1739 98),(R u63 Z3266 63),(R u65 Z233 65)⟩,⟨(R (R Z564 u91 91) u107 107),Z2013,Z3792,(R (R Z564 u91 91) u107 107)⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),(R Z2302 u61 61),(R (R Z4038 u27 27) u91 91),(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨(R u96 Z1225 96),(R (R Z2724 u55 55) u61 61),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨Z320,(R u98 Z1836 98),Z3463,Z320⟩,⟨Z653,Z2051,Z3866,Z653⟩,⟨Z1037,Z2354,Z4129,Z1037⟩,⟨(R u82 Z1319 82),Z2794,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u80 Z387 80),Z1893,Z3613,(R u80 Z387 80)⟩,⟨Z724,(R u34 Z2134 34),Z3908,Z724⟩,⟨(R u18 Z1081 18),(R u63 (R u43 Z2388 43) 63),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z2910 u119 119) u128 128),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1494 u95 95),Z2965,(R u65 Z24 65)⟩,⟨Z406,(R Z1903 u97 97),Z3661,Z406⟩,⟨(R Z750 u31 31),(R u98 Z2157 98),Z3918,(R Z750 u31 31)⟩,⟨(R u82 Z1109 82),(R u63 Z2398 63),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R Z189 u66 66),(R u96 Z1541 96),(R Z3201 u61 61),(R Z189 u66 66)⟩,⟨Z460,(R Z1979 u55 55),Z3741,Z460⟩,⟨(R u80 Z825 80),(R u124 Z2261 124),Z3957,(R u80 Z825 80)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R u51 Z2616 51) u55 55) u59 59),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z296 u66 66),(R u51 (R u43 Z1766 43) 51),Z3321,(R Z296 u66 66)⟩,⟨Z625,Z2026,Z3826,Z625⟩,⟨(R u82 Z997 82),(R (R Z2326 u111 111) u125 125),(R (R Z4049 u27 27) u91 91),(R u82 Z997 82)⟩,⟨(R u57 Z1242 57),(R (R Z2750 u119 119) u125 125),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z341,Z1850,Z3536,Z341⟩,⟨Z660,Z2059,Z3881,Z660⟩,⟨Z1058,Z2362,Z4161,Z1058⟩,⟨(R u82 Z1332 82),(R Z2880 u55 55),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1499 u95 95) u125 125),(R u124 Z3004 124),Z88⟩,⟨Z429,(R u34 Z1916 34),Z3686,Z429⟩,⟨(R (R Z776 u95 95) u111 111),Z2166,Z3928,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1121 82),Z2435,(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 (R u80 Z1644 80) 96),Z3222,(R u1 Z207 1)⟩,⟨Z517,Z1988,Z3759,Z517⟩,⟨(R u82 Z910 82),(R u124 Z2269 124),Z3971,(R u82 Z910 82)⟩,⟨Z1212,(R u51 Z2654 51),Z1212,Z1212⟩⟩,⟨⟨Z308,(R u34 Z1800 34),Z3337,Z308⟩,⟨Z631,Z2039,Z3835,Z631⟩,⟨(R u82 Z1008 82),Z2331,Z4104,(R u82 Z1008 82)⟩,⟨(R (R (R Z1283 u81 81) u91 91) u121 121),Z2756,(R (R (R Z1283 u81 81) u91 91) u121 121),(R (R (R Z1283 u81 81) u91 91) u121 121)⟩⟩,⟨⟨Z346,(R Z1874 u33 33),Z3543,Z346⟩,⟨Z667,(R u57 (R u43 Z2076 43) 57),Z3885,Z667⟩,⟨Z1069,Z2367,Z1069,Z1069⟩,⟨(R u96 Z1437 96),Z2897,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1526 u32 32),(R u124 (R u123 Z3101 123) 124),(R u65 Z117 65)⟩,⟨(R u65 Z441 65),(R u98 Z1937 98),Z3719,(R u65 Z441 65)⟩,⟨(R u96 (R u80 Z811 80) 96),(R (R u43 Z2195 43) u59 59),Z3939,(R u96 (R u80 Z811 80) 96)⟩,⟨Z1141,(R Z2460 u16 16),Z1141,Z1141⟩⟩,⟨⟨(R u65 Z227 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3226 u125 125) u128 128),(R u65 Z227 65)⟩,⟨(R (R Z561 u91 91) u107 107),(R (R Z2009 u111 111) u119 119),Z3787,(R (R Z561 u91 91) u107 107)⟩,⟨(R u51 Z936 51),(R Z2297 u61 61),Z3980,(R u51 Z936 51)⟩,⟨(R u96 Z1217 96),Z2700,(R u96 Z1217 96),(R u96 Z1217 96)⟩⟩,⟨⟨Z315,(R u34 Z1811 34),Z3405,Z315⟩,⟨Z646,Z2043,Z3848,Z646⟩,⟨Z1023,Z2341,Z4113,Z1023⟩,⟨(R u18 Z1297 18),Z2787,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z350,Z1881,Z3595,Z350⟩,⟨(R u80 Z701 80),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3897,(R u80 Z701 80)⟩,⟨(R Z1074 u81 81),Z2377,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1455,(R (R Z2906 u119 119) u128 128),Z1455,Z1455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u96 Z1530 96),Z3177,(R u65 Z128 65)⟩,⟨(R u65 Z449 65),(R u98 Z1950 98),Z3733,(R u65 Z449 65)⟩,⟨(R u96 (R u80 Z819 80) 96),(R u43 Z2228 43),Z3949,(R u96 (R u80 Z819 80) 96)⟩,⟨Z1158,(R (R Z2482 u111 111) u128 128),Z1158,Z1158⟩⟩,⟨⟨(R u65 Z237 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3267 63),(R u65 Z237 65)⟩,⟨Z615,Z2016,Z3800,Z615⟩,⟨(R (R (R Z969 u81 81) u91 91) u115 115),Z2311,(R (R Z4040 u27 27) u91 91),(R (R (R Z969 u81 81) u91 91) u115 115)⟩,⟨(R u96 Z1226 96),(R (R Z2726 u55 55) u61 61),(R u96 Z1226 96),(R u96 Z1226 96)⟩⟩,⟨⟨Z323,(R u98 Z1837 98),Z3464,Z323⟩,⟨Z654,Z2053,Z3873,Z654⟩,⟨Z1038,Z2356,Z4132,Z1038⟩,⟨(R u82 Z1322 82),(R Z2802 u114 114),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u80 Z388 80),Z1894,Z3632,(R u80 Z388 80)⟩,⟨(R (R Z745 u16 16) u31 31),(R u98 Z2145 98),Z3909,(R (R Z745 u16 16) u31 31)⟩,⟨(R u18 Z1083 18),(R u63 Z2390 63),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1495 u95 95) u125 125),(R u57 Z2972 57),(R u65 Z25 65)⟩,⟨(R u1 Z420 1),(R u34 Z1906 34),Z3670,(R u1 Z420 1)⟩,⟨(R u80 Z751 80),(R u98 Z2158 98),Z3919,(R u80 Z751 80)⟩,⟨(R u82 Z1113 82),(R u63 (R u43 Z2399 43) 63),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1542 96),(R Z3202 u61 61),(R Z190 u66 66)⟩,⟨(R Z507 u66 66),(R Z1982 u55 55),Z3745,(R Z507 u66 66)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u124 Z2265 124),Z3960,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,(R (R (R u51 Z2619 51) u55 55) u59 59),Z1182,Z1182⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1793 u97 97) u107 107) u115 115),Z3325,(R Z298 u66 66)⟩,⟨Z627,Z2028,Z3829,Z627⟩,⟨(R u82 Z998 82),(R Z2327 u125 125),Z4053,(R u82 Z998 82)⟩,⟨(R u57 Z1254 57),(R (R (R Z2752 u113 113) u119 119) u125 125),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨Z342,Z1852,Z3538,Z342⟩,⟨Z663,Z2063,Z3882,Z663⟩,⟨Z1063,Z2363,Z4164,Z1063⟩,⟨Z1337,(R Z2882 u55 55),Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1500,(R u124 Z3007 124),(R u1 Z99 1)⟩,⟨(R u65 Z434 65),(R u34 Z1917 34),Z3688,(R u65 Z434 65)⟩,⟨(R u80 Z805 80),(R u43 Z2179 43),Z3930,(R u80 Z805 80)⟩,⟨Z1126,(R Z2457 u16 16),Z1126,Z1126⟩⟩,⟨⟨(R u1 Z211 1),(R u96 (R u80 Z1646 80) 96),Z3223,(R u1 Z211 1)⟩,⟨(R u43 Z519 43),(R (R Z2005 u111 111) u119 119),Z3760,(R u43 Z519 43)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2271 u107 107),Z3972,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1213 96),(R (R Z2673 u50 50) u60 60),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨Z309,(R u34 Z1801 34),Z3339,Z309⟩,⟨Z632,Z2040,Z3837,Z632⟩,⟨(R u82 Z1009 82),Z2332,Z4105,(R u82 Z1009 82)⟩,⟨(R (R (R Z1285 u81 81) u91 91) u121 121),Z2781,(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R (R Z1285 u81 81) u91 91) u121 121)⟩⟩,⟨⟨Z347,(R Z1875 u33 33),Z3553,Z347⟩,⟨Z668,(R u57 (R u43 Z2080 43) 57),Z3886,Z668⟩,⟨(R Z1070 u81 81),Z2369,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z2898,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z1527 96),(R u124 (R u123 Z3105 123) 124),(R u65 Z125 65)⟩,⟨(R u65 Z443 65),(R u98 Z1942 98),Z3721,(R u65 Z443 65)⟩,⟨(R u96 (R u80 Z813 80) 96),(R (R u43 Z2196 43) u59 59),Z3940,(R u96 (R u80 Z813 80) 96)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u80 Z2474 80),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1735 98),(R (R Z3227 u125 125) u128 128),(R u65 Z231 65)⟩,⟨(R (R Z562 u91 91) u107 107),(R (R Z2010 u111 111) u119 119),Z3789,(R (R Z562 u91 91) u107 107)⟩,⟨Z949,(R Z2299 u61 61),(R (R Z4017 u27 27) u91 91),Z949⟩,⟨Z1218,(R (R Z2721 u55 55) u61 61),Z1218,Z1218⟩⟩,⟨⟨Z317,(R u98 Z1826 98),Z3460,Z317⟩,⟨Z647,Z2045,Z3854,Z647⟩,⟨Z1025,Z2343,Z4124,Z1025⟩,⟨(R u18 Z1306 18),Z2788,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨Z351,Z1886,Z3596,Z351⟩,⟨(R u80 Z712 80),(R u34 Z2119 34),(R (R Z3901 u27 27) u91 91),(R u80 Z712 80)⟩,⟨(R Z1075 u81 81),Z2381,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1464,(R (R Z2907 u119 119) u128 128),Z1464,Z1464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1533,Z3194,(R u65 Z129 65)⟩,⟨(R u65 Z450 65),Z1958,Z3735,(R u65 Z450 65)⟩,⟨(R u96 (R u80 Z820 80) 96),(R u43 Z2230 43),Z3951,(R u96 (R u80 Z820 80) 96)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u57 (R u51 Z2499 51) 57),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1746,(R u63 Z3272 63),(R u65 Z238 65)⟩,⟨Z618,Z2019,Z3801,Z618⟩,⟨Z970,Z2320,(R (R Z4041 u27 27) u91 91),Z970⟩,⟨(R u96 Z1228 96),Z2736,(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩,⟨⟨Z335,(R u98 Z1838 98),Z3465,Z335⟩,⟨Z656,Z2054,Z3874,Z656⟩,⟨Z1043,Z2357,Z4136,Z1043⟩,⟨(R u82 Z1323 82),(R Z2804 u114 114),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u80 Z396 80),Z1898,Z3635,(R u80 Z396 80)⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z2148 98),Z3913,(R (R Z747 u16 16) u31 31)⟩,⟨(R u18 Z1094 18),(R u63 Z2392 63),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1478,(R (R (R u57 Z2934 57) u59 59) u61 61),Z1478,Z1478⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1496 u95 95) u125 125),(R (R Z2991 u50 50) u60 60),(R u65 Z28 65)⟩,⟨(R u1 Z421 1),(R u34 Z1910 34),Z3680,(R u1 Z421 1)⟩,⟨(R u80 Z752 80),(R u98 Z2160 98),(R (R Z3923 u27 27) u91 91),(R u80 Z752 80)⟩,⟨(R u82 Z1115 82),(R u63 (R u43 Z2401 43) 63),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1551,Z3220,(R Z193 u66 66)⟩,⟨Z512,(R Z1983 u55 55),Z3756,Z512⟩,⟨(R u82 Z906 82),(R u124 Z2266 124),(R (R Z3964 u27 27) u91 91),(R u82 Z906 82)⟩,⟨Z1192,(R (R (R u51 Z2620 51) u55 55) u59 59),Z1192,Z1192⟩⟩,⟨⟨Z300,(R (R (R Z1796 u97 97) u107 107) u115 115),Z3327,Z300⟩,⟨Z628,Z2029,Z3830,Z628⟩,⟨(R u82 Z1000 82),(R (R Z2328 u111 111) u125 125),Z4055,(R u82 Z1000 82)⟩,⟨(R (R Z1256 u17 17) u27 27),Z2753,(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨Z344,Z1860,Z3540,Z344⟩,⟨Z664,Z2064,Z3883,Z664⟩,⟨Z1064,Z2364,Z1064,Z1064⟩,⟨(R u96 Z1432 96),(R Z2883 u55 55),(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1506,(R (R Z3016 u114 114) u121 121),(R u1 Z101 1)⟩,⟨(R u65 Z437 65),(R u98 Z1932 98),Z3716,(R u65 Z437 65)⟩,⟨(R u96 (R u80 Z806 80) 96),(R (R u43 Z2191 43) u59 59),Z3935,(R u96 (R u80 Z806 80) 96)⟩,⟨Z1129,(R Z2458 u16 16),Z1129,Z1129⟩⟩,⟨⟨(R u1 Z212 1),(R u96 (R u80 Z1649 80) 96),(R (R Z3224 u125 125) u128 128),(R u1 Z212 1)⟩,⟨(R u43 Z525 43),(R Z2006 u111 111),Z3762,(R u43 Z525 43)⟩,⟨Z917,Z2276,Z3976,Z917⟩,⟨Z1215,(R u124 Z2690 124),Z1215,Z1215⟩⟩,⟨⟨Z310,(R u34 Z1802 34),Z3341,Z310⟩,⟨Z634,Z2041,Z3840,Z634⟩,⟨(R u82 Z1012 82),Z2333,Z4109,(R u82 Z1012 82)⟩,⟨(R (R (R Z1287 u81 81) u91 91) u121 121),Z2782,(R (R (R Z1287 u81 81) u91 91) u121 121),(R (R (R Z1287 u81 81) u91 91) u121 121)⟩⟩,⟨⟨Z348,(R Z1877 u33 33),Z3591,Z348⟩,⟨Z669,(R u57 Z2083 57),Z3895,Z669⟩,⟨(R Z1071 u81 81),Z2374,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z2901,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 Z1528 96),(R u124 (R u123 Z3106 123) 124),(R u65 Z126 65)⟩,⟨(R u65 Z446 65),(R u98 Z1943 98),Z3722,(R u65 Z446 65)⟩,⟨(R u96 (R u80 Z815 80) 96),Z2223,(R (R Z3944 u27 27) u91 91),(R u96 (R u80 Z815 80) 96)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u80 Z2476 80),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1736 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u65 Z232 65)⟩,⟨(R (R Z563 u91 91) u107 107),Z2011,Z3791,(R (R Z563 u91 91) u107 107)⟩,⟨(R (R (R Z965 u81 81) u91 91) u115 115),(R Z2300 u61 61),(R (R Z4034 u27 27) u91 91),(R (R (R Z965 u81 81) u91 91) u115 115)⟩,⟨(R u96 Z1223 96),(R (R Z2722 u55 55) u61 61),(R u96 Z1223 96),(R u96 Z1223 96)⟩⟩,⟨⟨Z318,(R u98 Z1827 98),Z3462,Z318⟩,⟨Z648,Z2047,Z3861,Z648⟩,⟨Z1032,Z2345,Z4128,Z1032⟩,⟨(R u82 Z1316 82),Z2793,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u80 Z381 80),Z1892,Z3603,(R u80 Z381 80)⟩,⟨Z722,(R u34 Z2122 34),Z3906,Z722⟩,⟨Z1076,(R u63 Z2385 63),Z1076,Z1076⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z2909 u119 119) u128 128),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1535,(R Z3199 u61 61),(R u65 Z130 65)⟩,⟨(R u65 Z452 65),Z1959,Z3738,(R u65 Z452 65)⟩,⟨(R u96 (R u80 Z822 80) 96),Z2236,Z3952,(R u96 (R u80 Z822 80) 96)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u51 Z2604 51),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),(R u51 (R u43 Z1754 43) 51),Z3317,(R u65 Z239 65)⟩,⟨Z621,Z2020,Z3803,Z621⟩,⟨(R u18 Z971 18),(R (R Z2323 u111 111) u125 125),(R (R Z4045 u27 27) u91 91),(R u18 Z971 18)⟩,⟨Z1231,(R (R (R Z2747 u113 113) u119 119) u125 125),Z1231,Z1231⟩⟩,⟨⟨Z336,(R u98 Z1839 98),Z3467,Z336⟩,⟨Z657,Z2056,Z3875,Z657⟩,⟨Z1051,Z2358,Z4137,Z1051⟩,⟨(R u82 Z1325 82),(R Z2805 u114 114),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u80 Z399 80),(R Z1900 u97 97),Z3639,(R u80 Z399 80)⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z2151 98),Z3914,(R (R Z748 u16 16) u31 31)⟩,⟨(R u82 Z1103 82),(R u63 (R u43 Z2394 43) 63),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1481,(R (R (R u57 Z2935 57) u59 59) u61 61),Z1481,Z1481⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
