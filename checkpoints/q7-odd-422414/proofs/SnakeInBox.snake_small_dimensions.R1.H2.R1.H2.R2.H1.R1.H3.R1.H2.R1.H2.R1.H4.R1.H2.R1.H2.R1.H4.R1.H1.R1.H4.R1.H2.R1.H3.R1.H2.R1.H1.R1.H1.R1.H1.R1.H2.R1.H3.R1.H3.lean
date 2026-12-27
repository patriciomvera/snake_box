import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2048910 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12214550582) (lf 90119) (lf 90119)) (lf 97318524510351) (lf 16443416787) (lf 3383707)) (node (node (lf 11745239183) (lf 16242221170) (lf 11745239183) (lf 11745239183)) (lf 34638441930775) (lf 1089999767986790562) (lf 3342667)) (node (lf 10537361547) (lf 16980091053) (lf 68726792478797) (lf 3424627)) (node (lf 8486285992611741450374) (lf 129206375243915) (lf 112434676557187076642734132) (lf 16643981336))) (node (node (node (lf 2617434119) (lf 128655343566906) (lf 2617434119) (lf 2617434119)) (lf 11215841098488869093392) (lf 66526426882073) (lf 3195173)) (node (node (lf 7674638256168252850312) (lf 138554572243056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 31339772813337) (lf 128108608643239) (lf 3473751)) (node (lf 1319067) (lf 103366442483872) (lf 132507057627309) (lf 3375485)) (node (lf 15637881001) (lf 15906611405) (lf 13872528070710125068344) (lf 136349911810076))) (node (node (node (lf 1138699) (lf 737358) (lf 1138699) (lf 1138699)) (lf 132503030800529) (lf 1810525) (lf 3162419)) (node (lf 15944596496403) (lf 34638710399003) (lf 62129453998121) (lf 3162467)) (node (lf 319523) (lf 56630151028807) (lf 132506990739664) (lf 10939924496)) (node (lf 129204361715851) (lf 62127843434513) (lf 14020102025498824900668) (lf 1335397))) (node (node (node (lf 42333143965709) (lf 16643981398) (lf 42333143965709) (lf 42333143965709)) (lf 1089973376620322978) (lf 6241787937) (lf 3277117)) (node (lf 48930482233367) (lf 102816283967642) (lf 59930565173323) (lf 3506539)) (node (lf 56628540153895) (lf 99135754527527676485877768) (lf 134156727894194) (lf 10469212184)) (node (lf 12685025453) (lf 50033618214931) (lf 1056893) (lf 11677491246)))) (node (node (node (node (lf 1138823) (lf 128655075131446) (lf 1138823) (lf 1138823)) (lf 96768768688294) (lf 16443482325) (lf 3326223)) (node (node (lf 26939175854093) (lf 16913309820) (lf 26939175854093) (lf 26939175854093)) (lf 11437233557518980268054) (lf 893029) (lf 3408207)) (node (lf 12550627475) (lf 4228341815) (lf 68726792233005) (lf 3178869)) (node (lf 3825606697) (lf 7315497035) (lf 139104933028053) (lf 95667980976156))) (node (node (node (lf 10134610055) (lf 138550948364346) (lf 10134610055) (lf 10134610055)) (lf 132503030849709) (lf 5973286937) (lf 3326245)) (node (lf 3422740499) (lf 66524279136281) (lf 1044962122311188646) (lf 3391835)) (node (lf 1269911) (lf 811075) (lf 9298240007367613317292) (lf 3473789)) (node (lf 58827831877675) (lf 44535523139599) (lf 136905641107641) (lf 12214255651))) (node (node (node (lf 2885902347) (lf 15704342606) (lf 2885902347) (lf 2885902347)) (lf 32439284441139) (lf 6241869853) (lf 3408183)) (node (lf 30238247673875) (lf 32439015923739) (lf 136905372803303) (lf 3408231)) (node (lf 1368227) (lf 56630151012359) (lf 132506722107568) (lf 9664225296)) (node (lf 8633913990596238000266) (lf 5436416017) (lf 139104664527037) (lf 15704342563))) (node (node (node (lf 25839664226315) (lf 15704342618) (lf 25839664226315) (lf 25839664226315)) (lf 4094074931) (lf 1585337443753328672) (lf 3350935)) (node (lf 84628054252200188107210772) (lf 33539064438813) (lf 1630361895557480490) (lf 3309933)) (node (lf 88858040197222780681601030) (lf 14564335817) (lf 133605831098546) (lf 12214255640)) (node (lf 8707709976289488486540) (lf 102158438002440724053245970) (lf 3162371) (lf 11677769774)))) (node (node (node (node (lf 1335435) (lf 138550679928886) (lf 1335435) (lf 1335435)) (lf 1450033) (lf 1540279456911474710) (lf 3277079)) (node (node (lf 82209907429036952849072140) (lf 136354877866086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 101717107957911) (lf 1941733) (lf 3162451)) (node (lf 33537051025429) (lf 12685090993) (lf 139104396091627) (lf 3252619)) (node (lf 11879653543) (lf 7315496973) (lf 1135043461982748884) (lf 10469621788))) (node (node (node (lf 13355901063) (lf 1876035) (lf 13355901063) (lf 13355901063)) (lf 11879702673) (lf 14564360392) (lf 3359023)) (node (lf 5570453523) (lf 11511308765289616048152) (lf 66528037642343) (lf 3318163)) (node (lf 1318945) (lf 1745097) (lf 62129454063665) (lf 3408255)) (node (lf 90067113590792198824411146) (lf 1504246261309030414) (lf 136905573990584) (lf 1335363))) (node (node (node (lf 13624270987) (lf 16912449614) (lf 13624270987) (lf 13624270987)) (lf 63225878470707) (lf 8389369933) (lf 3522871)) (node (lf 47832447000599) (lf 11584834533905444192282) (lf 136904835915945) (lf 3539303)) (node (lf 335907) (lf 13423403142) (lf 64329148424243) (lf 9664503824)) (node (lf 7315234859) (lf 131955422757064) (lf 139104597409980) (lf 16241279011))) (node (node (node (lf 43433863553039) (lf 16912449626) (lf 43433863553039) (lf 43433863553039)) (lf 7852204085) (lf 1859683) (lf 3227973)) (node (lf 32437539397651) (lf 68723570745373) (lf 129758144512170) (lf 3408241)) (node (lf 100616656707719) (lf 50033081294923) (lf 66528306159669) (lf 704536)) (node (lf 25841409253391) (lf 7852433491) (lf 3260675) (lf 131953073193006)))) (node (node (node (node (lf 1543577607) (lf 12482986042) (lf 1543577607) (lf 1543577607)) (lf 62125695688745) (lf 5973401685) (lf 3244315)) (node (node (lf 114910844559497) (lf 136355146301546) (lf 114910844559497) (lf 114910844559497)) (lf 101167352135830) (lf 1612345848116297798) (lf 3424597)) (node (lf 85837127663781805736230924) (lf 12617973936) (lf 139104127639725) (lf 3449251)) (node (lf 12416589993) (lf 15906480331) (lf 70926621024313) (lf 126454307012636))) (node (node (node (lf 22541666230281) (lf 16241279043) (lf 22541666230281) (lf 22541666230281)) (lf 16174686381) (lf 1558296054712647754) (lf 3506479)) (node (lf 14161207443) (lf 16711622825) (lf 66527500754985) (lf 3473761)) (node (lf 2214797329) (lf 1876181) (lf 13577380161131920359472) (lf 3539327)) (node (lf 129205167038635) (lf 62127843434573) (lf 68727329366109) (lf 1335382))) (node (node (node (lf 7453250302387237781643) (lf 15435874390) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133603213631667) (lf 139103053652125) (lf 3440955)) (node (lf 12282159251) (lf 102816351084699) (lf 8855486620552901755048) (lf 3359083)) (node (lf 1876141) (lf 4899528713) (lf 1666395090623021106) (lf 131951059927056)) (node (lf 7315234829) (lf 63228026200147) (lf 1056831) (lf 16912449571))) (node (node (node (lf 9961593089371192508422) (lf 15705350250) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 34638441930803) (lf 106994141370980030466244642) (lf 3162439)) (node (lf 50031738724379) (lf 16980091067) (lf 1941613) (lf 3506545)) (node (lf 127005875364007) (lf 58829979639883) (lf 68727597867061) (lf 15435874328)) (node (lf 11142112670088899674126) (lf 7852433429) (lf 3449251) (lf 102266795671606))))) (node (node (node (node (node (lf 286727) (lf 12214640694) (lf 286727) (lf 286727)) (lf 97318524477583) (lf 14295916693) (lf 3424519)) (node (node (lf 11745222795) (lf 16643981413) (lf 11745222795) (lf 11745222795)) (lf 34638307581975) (lf 1876069) (lf 3391821)) (node (lf 12550643867) (lf 16980091037) (lf 68726792478765) (lf 3473779)) (node (lf 8486322021408760414342) (lf 13691871370) (lf 139104933028083) (lf 16912449560))) (node (node (node (lf 4764917767) (lf 131953878499386) (lf 4764917767) (lf 4764917767)) (lf 11216124826914660876304) (lf 8120901717) (lf 3227941)) (node (node (lf 7674638256168252833928) (lf 136355683172466) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 66524279136309) (lf 127558852821190) (lf 3490135)) (node (lf 10805764239) (lf 581699) (lf 139104127393965) (lf 3391869)) (node (lf 15637749897) (lf 14832738445) (lf 13872528070709319761976) (lf 138548935098396))) (node (node (node (lf 1812062219) (lf 827470) (lf 1812062219) (lf 1812062219)) (lf 16174686353) (lf 6241869909) (lf 3326259)) (node (lf 29139004497941) (lf 33539064487979) (lf 108807456308923179341512744) (lf 3309923)) (node (lf 352291) (lf 56630687899719) (lf 132506990739632) (lf 95667175669776)) (node (lf 129205167022219) (lf 7583965261) (lf 14020102025498824769596) (lf 1876131))) (node (node (node (lf 86321394720907) (lf 16912449622) (lf 86321394720907) (lf 86321394720907)) (lf 1089971177395601554) (lf 5973352481) (lf 3162431)) (node (lf 48929945346057) (lf 1548349) (lf 1630362445917470794) (lf 3539307)) (node (lf 30239724199943) (lf 14027399367) (lf 134156727763122) (lf 286744)) (node (lf 15906250925) (lf 63227757748243) (lf 8658034801) (lf 11677581358)))) (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (lf 96768768688270) (lf 48934106587207) (lf 3490065)) (node (node (lf 26939175854089) (lf 128658296356966) (lf 26939175854089) (lf 26939175854089)) (lf 11437260579666835849238) (lf 958565) (lf 3440975)) (node (lf 12550627467) (lf 4228341807) (lf 110016382146554406048989228) (lf 3277173)) (node (lf 7046832169) (lf 6241787981) (lf 1135043461982863588) (lf 100066027552796))) (node (node (node (lf 11208351879) (lf 639043) (lf 11208351879) (lf 11208351879)) (lf 11879702697) (lf 8120901657) (lf 3211559)) (node (lf 5570224147) (lf 66524279119897) (lf 127558852591782) (lf 3440987)) (node (lf 1269903) (lf 827469) (lf 1974385) (lf 3506557)) (node (lf 32438747488267) (lf 44535523106831) (lf 136904835801273) (lf 12215148598))) (node (node (node (lf 5033385995) (lf 16107044942) (lf 5033385995) (lf 5033385995)) (lf 63225610018867) (lf 68725718605853) (lf 3424567)) (node (lf 47830433718291) (lf 11584834534455804051498) (lf 132506789404873) (lf 3424615)) (node (lf 1400995) (lf 56630687883271) (lf 1085497268139327664) (lf 9664315408)) (node (lf 1417261) (lf 7583965201) (lf 139104664395965) (lf 15704809578))) (node (node (node (lf 43431850270731) (lf 16107044954) (lf 43431850270731) (lf 43431850270731)) (lf 7852171315) (lf 1585337443753263136) (lf 3547567)) (node (lf 84628054252200188107210760) (lf 68723570860077) (lf 130307900334283) (lf 3342701)) (node (lf 100617059377319) (lf 15638077641) (lf 2007157) (lf 12482723864)) (node (lf 1433647) (lf 102158438020455122562727954) (lf 3187075) (lf 15369355310)))) (node (node (node (node (lf 1335443) (lf 12482797626) (lf 1335443) (lf 1335443)) (lf 26941189365777) (lf 1540279456911376406) (lf 3293463)) (node (node (lf 82209907429036952849072136) (lf 138553901154406) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 101717107859607) (lf 2007269) (lf 3293523)) (node (lf 85835946946058649289785356) (lf 12685090977) (lf 132507057873101) (lf 3375481)) (node (lf 12416524455) (lf 100344827939109294114947084) (lf 2039929) (lf 10469687324))) (node (node (node (lf 13356032135) (lf 15435874371) (lf 13356032135) (lf 13356032135)) (lf 16174686383) (lf 51133398278219) (lf 3408175)) (node (lf 12013707411) (lf 12416639145) (lf 62129454243913) (lf 3375457)) (node (lf 18143888220177) (lf 1876169) (lf 13577380161132188991568) (lf 3441023)) (node (lf 102816082665643) (lf 1504245711217672206) (lf 136904768684216) (lf 639011))) (node (node (node (lf 11476885643) (lf 737366) (lf 11476885643) (lf 11476885643)) (lf 92484965266054652776169490) (lf 6241755165) (lf 3211577)) (node (lf 47832446984211) (lf 103916399648939) (lf 136905372803273) (lf 3211625)) (node (lf 10773348927599370633250) (lf 1646665) (lf 1666395641519816786) (lf 15369109520)) (node (lf 4094042157) (lf 114912656949392) (lf 139104597278908) (lf 16241680498))) (node (node (node (lf 43433863536651) (lf 15435874405) (lf 43433863536651) (lf 43433863536651)) (lf 7852236853) (lf 63229100089443) (lf 3260741)) (node (lf 50029725442067) (lf 11658900734476825231388) (lf 129758144315562) (lf 3441009)) (node (lf 127005875314855) (lf 58829174317131) (lf 68727329415253) (lf 737304)) (node (lf 34637770711055) (lf 5704933397) (lf 3293443) (lf 133052584837166)))) (node (node (node (node (lf 1543626759) (lf 12483076154) (lf 1543626759) (lf 1543626759)) (lf 62125695688721) (lf 5973401673) (lf 3490077)) (node (node (lf 6493974569610265067656) (lf 138554169589866) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101167352037526) (lf 1612345848116297766) (lf 3359063)) (node (lf 8117414157133615939732) (lf 12617973920) (lf 130307900154029) (lf 3506553)) (node (lf 11879653513) (lf 14832771277) (lf 66527500640313) (lf 128653330300956))) (node (node (node (lf 40133852274697) (lf 16643981379) (lf 40133852274697) (lf 40133852274697)) (lf 132503030833297) (lf 1558296054712647706) (lf 3522863)) (node (lf 12013756563) (lf 136351858475176) (lf 57731273269289) (lf 3490145)) (node (lf 1319069) (lf 125358554317000) (lf 132507057856721) (lf 9663873040)) (node (lf 129204227498123) (lf 5436465225) (lf 68727329366077) (lf 737315))) (node (node (node (lf 1155085) (lf 15704342614) (lf 1155085) (lf 1155085)) (lf 133602945163411) (lf 121510263619740) (lf 3473723)) (node (lf 12282159239) (lf 103366643826858) (lf 9150634525732254580904) (lf 3391851)) (node (lf 125355869667490) (lf 5973352521) (lf 134706483716307) (lf 133050571571216)) (node (lf 11879686315) (lf 50033483997203) (lf 25636634686) (lf 16912769148))) (node (node (node (lf 9731956875) (lf 16107044965) (lf 9731956875) (lf 9731956875)) (lf 31339772796967) (lf 133606435250403) (lf 3342663)) (node (lf 50031738707987) (lf 139100906021037) (lf 68727060930667) (lf 3539313)) (node (lf 127005338427527) (lf 50033081278475) (lf 68727329169461) (lf 15704342552)) (node (lf 11142112670088899641358) (lf 102762974726248130400632852) (lf 3482023) (lf 12214362166))))) (node (node (node (node (node (lf 548871) (lf 15369420854) (lf 548871) (lf 548871)) (lf 96218744414351) (lf 14832836821) (lf 3326217)) (node (node (lf 11745222791) (lf 16644874360) (lf 11745222791) (lf 11745222791)) (lf 11437260579666835947558) (lf 827491) (lf 3457357)) (node (lf 102814874558611) (lf 139100905906333) (lf 68727060930637) (lf 3506547)) (node (lf 1384489) (lf 1679437) (lf 136905641320661) (lf 10469269532))) (node (node (node (lf 79187223900077411688054791) (lf 133053390143546) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11879702701) (lf 5973385241) (lf 3260709)) (node (node (lf 1204243) (lf 138554706460786) (lf 1204243) (lf 1204243)) (lf 31339772715033) (lf 127558852821158) (lf 3539287)) (node (lf 1319063) (lf 614467) (lf 8855504637150434525356) (lf 3416479)) (node (lf 1400875) (lf 15906480269) (lf 136905641238745) (lf 11677319203))) (node (node (node (lf 2885804043) (lf 1876046) (lf 2885804043) (lf 2885804043)) (lf 8855234388183685070992) (lf 6241869901) (lf 3506485)) (node (lf 46731190542357) (lf 33539064487963) (lf 108807751456828358694338600) (lf 3342691)) (node (lf 417827) (lf 56630687948871) (lf 1085497268139327664) (lf 100065222246416)) (node (lf 6862972516324592599178) (lf 5436448785) (lf 14020102025498287898684) (lf 15435874339))) (node (node (node (lf 918828891648401546) (lf 1876058) (lf 918828891648401546) (lf 918828891648401546)) (lf 1089973376418857106) (lf 1585337443753328720) (lf 3211583)) (node (lf 48932092911641) (lf 33539064504349) (lf 1630362445917470762) (lf 3178861)) (node (lf 56628540203047) (lf 14564270279) (lf 1099011914909499570) (lf 1335320)) (node (lf 12684992653) (lf 63228026183699) (lf 1056889) (lf 11677646894)))) (node (node (node (node (lf 1335431) (lf 133053121708086) (lf 1335431) (lf 1335431)) (lf 96768768655502) (lf 47834326425623) (lf 3522833)) (node (node (lf 26940249612303) (lf 131956831289446) (lf 26940249612303) (lf 26940249612303)) (lf 11437260579116744491030) (lf 1876195) (lf 3457359)) (node (lf 1286173) (lf 4228309039) (lf 110016824868412175078228012) (lf 3309941)) (node (lf 7046897705) (lf 7315529805) (lf 1117027414004498644) (lf 102265050841116))) (node (node (node (lf 13355835527) (lf 704579) (lf 13355835527) (lf 13355835527)) (lf 97318524493969) (lf 66526426767385) (lf 3162411)) (node (lf 3422773267) (lf 66524279021593) (lf 127008761233574) (lf 3473755)) (node (lf 1237135) (lf 11953940565911115726914) (lf 70926084186217) (lf 3359103)) (node (lf 58827831894059) (lf 1504246261309063238) (lf 136905574121688) (lf 12482723875))) (node (node (node (lf 10403045515) (lf 16241279054) (lf 10403045515) (lf 10403045515)) (lf 63225878454323) (lf 8389369941) (lf 3473719)) (node (lf 30238247673863) (lf 11584834534455804051482) (lf 132506789404841) (lf 3457383)) (node (lf 1466531) (lf 98530627489893313900199942) (lf 1990771) (lf 9664380944)) (node (lf 3288703019) (lf 132505178579089) (lf 139104127525053) (lf 16107044899))) (node (node (node (lf 25839664226311) (lf 16241279066) (lf 25839664226311) (lf 25839664226311)) (lf 4094107701) (lf 1585337443484827680) (lf 3178821)) (node (lf 84628054252200188107194376) (lf 68723570860061) (lf 130307900334251) (lf 3285391)) (node (lf 96218610196615) (lf 15638143177) (lf 68727597867123) (lf 548888)) (node (lf 26941189349415) (lf 14228807826) (lf 3195139) (lf 126455514972206)))) (node (node (node (node (lf 89070240874630) (lf 12482887738) (lf 89070240874630) (lf 89070240874630)) (lf 62125695688749) (lf 1540278906820018198) (lf 3490073)) (node (node (lf 82209907429036952849055752) (lf 131957099724906) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 100617327796375) (lf 1892455) (lf 3342675)) (node (lf 85837127537679366701088780) (lf 12685025441) (lf 132507057873069) (lf 3408249)) (node (lf 11342766217) (lf 14027432139) (lf 70926621122617) (lf 10469720092))) (node (node (node (lf 7305658333200028598407) (lf 15704342595) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849681) (lf 51133398278171) (lf 3440943)) (node (lf 10403111059) (lf 16711622839) (lf 62129454243881) (lf 3408225)) (node (lf 2214830105) (lf 1745101) (lf 13577380161132188991536) (lf 3473791)) (node (lf 96218878664843) (lf 1712209) (lf 1121530463204868280) (lf 1335374))) (node (node (node (lf 13624369291) (lf 827478) (lf 13624369291) (lf 13624369291)) (lf 92487031301390908245950482) (lf 8389369885) (lf 3277113)) (node (lf 47832446984199) (lf 103916399648923) (lf 136905372803241) (lf 3309929)) (node (lf 1417385) (lf 5973286983) (lf 1666395641519816754) (lf 126453501706256)) (node (lf 7315267629) (lf 1728595) (lf 139104060407996) (lf 16643981347))) (node (node (node (lf 43433863536647) (lf 15436914790) (lf 43433863536647) (lf 43433863536647)) (lf 93091568025198314593337364) (lf 106993846205060452603936802) (lf 3293509)) (node (lf 32437539397643) (lf 12685107373) (lf 1062978719843958954) (lf 3457393)) (node (lf 127004935774343) (lf 43435877294091) (lf 68727329415221) (lf 827416)) (node (lf 11142112670088899674150) (lf 6241853525) (lf 3326211) (lf 136351119769646)))) (node (node (node (node (lf 2617368583) (lf 15369453626) (lf 2617368583) (lf 2617368583)) (lf 62125695672337) (lf 8120901719) (lf 3522845)) (node (node (lf 7674566190327676371080) (lf 133057014022256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 100617260679318) (lf 1612345848116068390) (lf 3408215)) (node (lf 8117414155484147122316) (lf 12617908384) (lf 139104396091597) (lf 3187075)) (node (lf 15637815465) (lf 15906513101) (lf 13872528070710125199448) (lf 131951865233436))) (node (node (node (lf 9740205152083657170950) (lf 16912449603) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879653521) (lf 1558296054712582170) (lf 3211569)) (node (lf 14161240211) (lf 1531963) (lf 66528037642313) (lf 3514795)) (node (lf 1319057) (lf 1630279) (lf 132507057856689) (lf 85771570872336)) (node (lf 102816082649227) (lf 7583965263) (lf 68726792364093) (lf 1335386))) (node (node (node (lf 15944059559947) (lf 16107044950) (lf 15944059559947) (lf 15944059559947)) (lf 133603213598867) (lf 6241853521) (lf 3506491)) (node (lf 100065692762246) (lf 103366643826842) (lf 9150666052578913616040) (lf 3441003)) (node (lf 1368103) (lf 7047094345) (lf 134706483716275) (lf 136349106503696)) (node (lf 12684992683) (lf 63227623530515) (lf 8658067577) (lf 100067235512366))) (node (node (node (lf 96216999387275) (lf 16108003440) (lf 96216999387275) (lf 96216999387275)) (lf 31339772796951) (lf 1053968771944571042) (lf 3424585)) (node (lf 50031738707979) (lf 139100906021021) (lf 62129722712141) (lf 3359091)) (node (lf 127005875298439) (lf 58829174300683) (lf 112434528969722038816768052) (lf 16107044888)) (node (lf 11142112669538808283150) (lf 14564368595) (lf 3514795) (lf 12214452278))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126456051843126) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 792729753094504590) (lf 16443449557) (lf 3211535)) (node (node (lf 783705509597364358) (lf 16912449637) (lf 783705509597364358) (lf 783705509597364358)) (lf 11437260579666835947542) (lf 860261) (lf 3359055)) (node (lf 102814874558603) (lf 1135011022429847708) (lf 68727060930605) (lf 3539315)) (node (lf 3825541159) (lf 5436448843) (lf 139104664576213) (lf 10940022812))) (node (node (node (lf 11208302727) (lf 136351925076026) (lf 11208302727) (lf 11208302727)) (lf 97318524526737) (lf 8120901705) (lf 3309861)) (node (node (lf 1812127763) (lf 138555109113976) (lf 1812127763) (lf 1812127763)) (lf 66524279136297) (lf 1044962122311188646) (lf 3359067)) (node (lf 1319055) (lf 680003) (lf 9298226494919463764140) (lf 3441021)) (node (lf 32438747504683) (lf 44535523139655) (lf 136905641238713) (lf 11678277678))) (node (node (node (lf 5033287691) (lf 15435874382) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 8389369947) (lf 3359031)) (node (lf 1237015) (lf 33539064422427) (lf 108807751488355205353373736) (lf 3359079)) (node (lf 811043) (lf 47834057990151) (lf 132506990543024) (lf 102264245534736)) (node (lf 8633859947400709554314) (lf 7583965257) (lf 139104664527069) (lf 15436374118))) (node (node (node (lf 1171471) (lf 15435874394) (lf 1171471) (lf 1171471)) (lf 3825639475) (lf 1585317652275527712) (lf 3277119)) (node (lf 84628054144109948558278664) (lf 68723570860085) (lf 1630362445917274154) (lf 3244397)) (node (lf 56628540137479) (lf 15638012103) (lf 1099011914909499570) (lf 11677319192)) (node (lf 15906349229) (lf 102157552558725185994768402) (lf 1056881) (lf 11677679662)))) (node (node (node (node (lf 1204363) (lf 136351656640566) (lf 1204363) (lf 1204363)) (lf 96218677297294) (lf 1540279456911474758) (lf 3162391)) (node (node (lf 26939175837705) (lf 133056342933606) (lf 26939175837705) (lf 26939175837705)) (lf 101717107957927) (lf 1908965) (lf 3490127)) (node (lf 33537319477275) (lf 1432179320012849198) (lf 110016824881924623227781164) (lf 3342709)) (node (lf 7046766601) (lf 7315628109) (lf 1135041812513980628) (lf 10469531676))) (node (node (node (lf 11208417415) (lf 737347) (lf 11208417415) (lf 11208417415)) (lf 132503030849705) (lf 136354006204616) (lf 3309867)) (node (lf 5570256915) (lf 11511025036863824265240) (lf 1908841) (lf 3490139)) (node (lf 87971266216078) (lf 1679561) (lf 62129722695729) (lf 3383707)) (node (lf 58827831861259) (lf 1504246261309063182) (lf 136905574121656) (lf 12483584058))) (node (node (node (lf 11476787339) (lf 16643981390) (lf 11476787339) (lf 11476787339)) (lf 32439284424723) (lf 6241820701) (lf 3506487)) (node (lf 47830433718279) (lf 11584834534455803985946) (lf 136904835915977) (lf 3506535)) (node (lf 1859747) (lf 98531217821732469624815622) (lf 64329148555347) (lf 9664413712)) (node (lf 4094009387) (lf 132505178546321) (lf 139104597410012) (lf 16107462768))) (node (node (node (lf 43431850270727) (lf 16643981402) (lf 43431850270727) (lf 43431850270727)) (lf 3825639445) (lf 12987084339227268874272) (lf 3195205)) (node (lf 1269787) (lf 68723570810909) (lf 129758144512202) (lf 3375473)) (node (lf 127005338443943) (lf 1663051) (lf 66528306159701) (lf 639000)) (node (lf 26941189349391) (lf 1744981) (lf 3227907) (lf 128654538260526)))) (node (node (node (node (lf 1105927) (lf 12482953274) (lf 1105927) (lf 1105927)) (lf 26941189333009) (lf 1777753) (lf 3522841)) (node (node (lf 114909770817679) (lf 133056611369066) (lf 114909770817679) (lf 114909770817679)) (lf 101167352135846) (lf 57731273482279) (lf 3391829)) (node (lf 85837127663781805736280084) (lf 12416589985) (lf 139104127639757) (lf 3424633)) (node (lf 15637749927) (lf 14832738507) (lf 66528306077753) (lf 15369207836))) (node (node (node (lf 13745036271623) (lf 16107044931) (lf 13745036271623) (lf 13745036271623)) (lf 11879686289) (lf 50033349713947) (lf 3457327)) (node (lf 12013723795) (lf 136901614297257) (lf 66527500755017) (lf 3440993)) (node (lf 2214830097) (lf 1876173) (lf 13577380161132188794928) (lf 3506559)) (node (lf 129204361732267) (lf 5436465229) (lf 2072701) (lf 704547))) (node (node (node (lf 13624500363) (lf 1876054) (lf 13624500363) (lf 13624500363)) (lf 102816619585683) (lf 139103053717661) (lf 3391803)) (node (lf 10256777027746147745798) (lf 103916399583387) (lf 136904835670185) (lf 3342697)) (node (lf 1876137) (lf 7047028807) (lf 1666395641519685682) (lf 128652524994576)) (node (lf 7315365933) (lf 50033618231379) (lf 1139544861982818492) (lf 16644333688))) (node (node (node (lf 9961448974183116652550) (lf 15704342629) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1499191) (lf 106994141352965631956762658) (lf 3342661)) (node (lf 50029725442059) (lf 12685107357) (lf 129207784521898) (lf 3482023)) (node (lf 100617059360903) (lf 58829040082955) (lf 68727597867093) (lf 1875992)) (node (lf 11142049619144025096206) (lf 7852499029) (lf 3350935) (lf 138550143057966)))) (node (node (node (node (lf 4764852231) (lf 126456320278586) (lf 4764852231) (lf 4764852231)) (lf 62125695639569) (lf 5973401625) (lf 3178789)) (node (node (lf 7674638256168252850316) (lf 136355548954736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1515577) (lf 1612345298024710182) (lf 3424599)) (node (lf 10805797007) (lf 12349472928) (lf 139104396091565) (lf 3219847)) (node (lf 12416524425) (lf 14027432077) (lf 13872528070710125199416) (lf 133051376877596))) (node (node (node (lf 109962438189190) (lf 704590) (lf 109962438189190) (lf 109962438189190)) (lf 16174686377) (lf 1558295504352788506) (lf 3244337)) (node (lf 14161436819) (lf 34638710399027) (lf 66528037642281) (lf 3539297)) (node (lf 10805813393) (lf 47834058006599) (lf 132507057660081) (lf 9663963152)) (node (lf 129205167055019) (lf 5436465169) (lf 14020102025498824900700) (lf 1876003))) (node (node (node (lf 24740957921293) (lf 16241279062) (lf 24740957921293) (lf 24740957921293)) (lf 837769598262853778) (lf 6241853473) (lf 3522875)) (node (lf 31338296188951) (lf 103366643761306) (lf 1925227) (lf 3457387)) (node (lf 30239724216359) (lf 7047028745) (lf 134156727894226) (lf 138548129792016)) (node (lf 15906218155) (lf 63228026216531) (lf 8658067569) (lf 102266258800686))) (node (node (node (lf 9731956871) (lf 16241279077) (lf 9731956871) (lf 9731956871)) (lf 34638441930791) (lf 1089997568963535010) (lf 3457353)) (node (lf 10404224881745549475850) (lf 12684992669) (lf 62129722712109) (lf 3391859)) (node (lf 6715398561535624495238) (lf 99740291179273090748661770) (lf 112434676543674628493180980) (lf 16241279000)) (node (lf 97318524510375) (lf 14832804051) (lf 3547567) (lf 12214517814))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb2454c4890a19 0xca424c48ab877a 0x51c24d48ad8646 0xda419d48af8282) (w 0x22ce39786c69163 0x1b2c45ac7190c69 0x227c215877c916f 0x22ee38c87169173)) (q (w 0x22f638b87190de5 0x18c245fc47b0945 0x1c6435b46318e5e 0x11b4461c7171183) (w 0x1672463c5a1118b 0x1cb42ed48c98962 0x1cbc35948cb8c02 0x233e397872c919b))) (q (q (w 0x11b4468c5db0d66 0x1264459871291a7 0x1b3246ac4b11192 0x233c38948d78bf6) (w 0x232446cc5db119f 0x2376215877091b7 0x1bba46fc19709b9 0x238e39688e18e5e)) (q (w 0x1c6a472c5db0a72 0x1c4437348e78bfa 0x23a6196850d0ce2 0x83a305c6bd0c15) (w 0x5940fa48eb837e 0x23be12c82da91db 0x23c643584490f39 0x11b2479c7370bb5)))) (q (q (q (w 0x7e247ac3cb0272 0x107446e48f7835a 0x23ee098846d11f3 0x23f60a6825d0029) (w 0x1702320c71d0c81 0x23fe2ee857905ce 0x86610c84bf0a69 0x240629988e10d8d)) (q (w 0x240e105805109e5 0x24160db82290a2a 0x241e0ee81df0ba1 0x1292484c5110a81) (w 0x160c2b1490b82f2 0x243e28884ee921b 0x244639187250d69 0x52489c7b90029))) (q (q (w 0x24563ed87f70106 0x1aea300c6010e41 0x1bdc34649178d7a 0x246e11f831e9233) (w 0x18e4347c6bd0d1d 0x247e2fc864a923b 0x1acc490c72f0d4d 0x17f62fe865c9247)) (q (w 0x1aba492c7250cad 0x1ef400a45fd8bfa 0x249e49087208f7b 0x52494c6b508d5) (w 0x1ebc00a492b8fb6 0xc7c0f083068f5f 0x17dc33b492d8636 0x176a497c629065a))))) (q (q (q (q (w 0x78c18e49318e66 0x24d618085d51267 0x5231bc5fb0c6d 0x24de19d87c38f86) (w 0x1682323c72f0c8d 0x124c2e748e791ce 0x1c6434f49398922 0x24f6397869a9277)) (q (w 0x17fc37d493f8e26 0x1eac00a46fb8a72 0x250e2ff863a9283 0x1a2a473c8e70d45) (w 0xec420989459276 0x2526112831c928f 0x1074407494b8602 0x253e49e86b2929b))) (q (q (w 0x56a4a8c7250e45 0x1c7c3104953832e 0x56a4aac1530ca6 0x1eac3ee89578456) (w 0x1f923d5c1e1100a 0x78442b87b912ae 0x1fdc112815a92af 0x1fda4acc8890fb6)) (q (w 0x56a4acc9590456 0xcb23dcc8570f72 0x124c2e8495b8cda 0x1f6c0ad495d8922) (w 0xc344ac47db9112 0x42c47e495f9022 0x54c2fb862892c3 0x18a6026820e8bef)))) (q (q (q (w 0xb6a4b1c5830b61 0x259617a831903b6 0x16c42d9849312a5 0x124c2b049538292) (w 0xb724b4c48d12cf 0x14c16d496b85f2 0x20c3f1496d85ba 0x42c08487bc92df)) (q (w 0x42c084801492e3 0x25d6119831892e7 0xb344bbc9250c91 0x24442374979851a) (w 0x25f62c1856092f7 0x1a1a4bfc47b09e1 0x260e35989818e5e 0x261e23589858762))) (q (q (w 0x1a744c4c7250d51 0x217426488589317 0x5bc26684aa931b 0x26462f2880e931f) (w 0xc72325c8b50c95 0x264e18088b58472 0x265644783df10cd 0xb7a4cbc4b10939)) (q (w 0x52314c1bd0c52 0x1ed400a49998f4e 0x266e2f288908f6b 0x267624684930abd) (w 0x6024cfc1bd0415 0xdac26d41818292 0x8324d0c5470a86 0x1cda4d1c16b0456)))))) (q (q (q (q (q (w 0x179444f49a58d7a 0x124c2d749a78bce 0x95c14c49a9891e 0xda41b685489357) (w 0x17ee2fd86f4935b 0x1bd63f2841d0fe9 0x26be0ee81e709e5 0x168a4d8c72f0db1)) (q (w 0x55415d49b3917a 0x1c0638c8700936b 0x26e62aa89b78cb2 0x1bf236cc8e10db1) (w 0xe7429349bb8e5e 0x55c0d085490a86 0x26fe3928648937b 0x168a300c6010df9))) (q (q (w 0x1b6427346fd8e26 0x17e439346d98a6e 0x149a2fcc7170b86 0x192c14245278922) (w 0x1c742f4464b83fa 0x54c003861f0e4f 0x270e257859e9383 0x1bfa4e2c42b0b41)) (q (w 0xb8c2e049c78e4a 0x17ac2f480069393 0x36c06c80148bd3 0x272e4a886f08bd7) (w 0x155a4e6c56b0b81 0x1c9431949cf8ada 0xc624e9c65713a3 0x6b43fa49d5860e)))) (q (q (q (w 0x4ec18d49d7904e 0x17fe2ff865e93b3 0x271232fc56d0b85 0x59424f49c58552) (w 0x53c246847e93b7 0x277622a85be88ff 0x150c2a3836b07a5 0x13c02884f693bf)) (q (w 0x278646185a280a3 0x13c24f1c4b10df9 0x238434349e58a22 0x15ac17185d291c3) (w 0x26ce4d9853893cf 0x173a4f4c9770509 0xaa43b849eb8a22 0x1bfe4e886fe93db))) (q (q (w 0x27be220856b0ba5 0x196c36fc6f70dbd 0x7740f0820a93e3 0x27d60c8820a93e7) (w 0x139a4fbc2510599 0x1c9436d49f9835a 0xc624fec64913f7 0x13e42ea49ff8566)) (q (w 0x280e2ff82ca9403 0x1b6a265c4cb0a81 0x13e42a046db93a2 0x281620485d493a3) (w 0x174a348c71d0d21 0x13ec2e24a0785f2 0x282e49e86ee9413 0x1b2a506c4fb0a6d))))) (q (q (q (q (w 0x67426d4a0f8e32 0x1aa2508c5410a8e 0x163c2d646a9937e 0x284e21085a0937f) (w 0x15ac2d64a158ada 0x12bc2d94a17895e 0x16c40d084d89433 0x6742d94a1b8b5a)) (q (w 0x18ee37d863a943b 0x14e237dc7650029 0xfc04e47658de6 0x287e03d809f047a) (w 0xcb400387270cd9 0x30401d80370cdb 0x4cc07480eb018a 0x92412789c08e4f))) (q (q (w 0x288e0cc815a9443 0xc7418d81990575 0x289e12c829c944b 0xb7a514c25905c1) (w 0x24bc0a94a2b85ea 0xc7c0f0831a925f 0x28be2c185ce945b 0x28c642980f90f25)) (q (w 0xd4223ec48d08f9 0xf2c2364a3386ca 0x28de35e86f8946b 0x16c251cc4090abd) (w 0x1fda51dc5ad0342 0x7644974a3d8ba6 0x28fe12c856883b3 0x233e2ed88cf0b41)))) (q (q (q (w 0x23442344a418ada 0x29164c487309487 0x111c523c5db0872 0xab40754a498bc2) (w 0x1aa41434a4b8072 0xc241ef82510876 0xdc41bd866c8d53 0xdac1b184aa949b)) (q (w 0x173c0f3815a949f 0xb242ac4a519476 0xf7c3ff4a5389d2 0x8fc2a14a559002) (w 0x29664c1846494af 0x138a52dc3bd075e 0x13242a44a5d89f6 0x104c4a7846c94bf))) (q (q (w 0x288e51185b294c3 0x298e1f083d70cd9 0x231621588c50b45 0x111c21e4a658962) (w 0x27d64fa820e94cf 0x29a621d892308d1 0x1abc2a986bd0e09 0x17d4334868094d7)) (q (w 0x1aea1bfc00706fe 0x9642b04681946e 0x15242e48528946f 0x97c0aa819105be) (w 0x14642c84a6d82fe 0xa3c0ad85b314df 0x157c2b48a6d02e6 0xd9c1b183ed094a))))))) (q (q (q (q (q (q (w 0x13c41a88a330662 0x145426e4a6d88f6 0x29ce2c2815b14e3 0xa3c0ad85b114e1) (w 0x29cc2af856107fa 0x56a538c1970676 0x133c1f6855f14de 0x65c0bf8a710662)) (q (w 0x1fac3d384a3095a 0xe0402a8a6d08f6 0x1fac3d384f709e2 0x97a536c00f08f6) (w 0x11ec53685690386 0x158a537c00f0f4e 0x26bc0ad4a71848e 0x260c1d64a758636))) (q (q (w 0xf4253cc46d14ef 0x26e04d809d0a7e 0x17143ef82e305bd 0xa1c3fb8309088e) (w 0x1fc427682470a22 0x15ac258855f0ac6 0x1c8432789c50b46 0x1a8c39786bd0e26)) (q (w 0x108406884130d36 0x1d9c15487e5068a 0x1f7453787ed09f2 0xf4628887f6813b) (w 0x1f8a53dc4470fed 0x56a04ec7e7013a 0x29f651d8a1b0a2a 0x26bc53fc2b902b5)))) (q (q (q (w 0x12bc2d7825f05be 0x1a8c35e86cf0932 0x2a063f587a70826 0x2a04541c0d10ecd) (w 0x29f420b87e5068a 0x157c2b1847109da 0x1f743f587a70b0a 0xf443f84a818fda)) (q (w 0x2a162f185dd07a3 0x230634f88c108d1 0x2a043fa8a850139 0x276537800f0fc6) (w 0xfc0d1819f0b5d 0x179c2f083d08347 0x2a261de8532950f 0x16142b1896104bd))) (q (q (w 0x4043c449618f4e 0xc242ed4a8b826a 0x1af439b89730fbe 0x1bd454184130d46) (w 0xd144b087e50f4e 0x2743ee800f0fca 0x1cde53787ed0fc6 0x1cdc54289610fe9)) (q (w 0x129204ec00f013a 0x14a40b98737899a 0x157c0dd858702b6 0x1fac3d3847b14da) (w 0x10ac23441bb866a 0x29be545876692c3 0x29d4546c23d063d 0x11b41de87f094eb))))) (q (q (q (q (w 0x1cbc3fb86b30a22 0x176c521872d088e 0xeec0678a62951f 0x11b4209840f088a) (w 0x1bdc35986a108d2 0x126436386cd0e5e 0x1f8415a85af095e 0x2a461a287e90f4a)) (q (w 0x1e2403d80630135 0x4c409c81350e86 0x1d9c0d187e71522 0x157c2388a7d082e) (w 0xcd43f587a70b0a 0x1f8c3f287ed0082 0x4ba0d1c09d0376 0x126203dc07b027a))) (q (q (w 0x1b0c23c8a4d096e 0x32c00385f30d62 0x1b3c3b38345019e 0x11b453c86bb0d7a) (w 0x31c03d8743077e 0x1043f487a50fc2 0x29ec23440cf868a 0x1cbc3f886b30a22)) (q (w 0x104c530869b077a 0x1f8c1a284df019e 0x1bd43f380cf8fca 0x29ee2a687f507de) (w 0x1d9a549c1910301 0x1ec3a18a958272 0x67c04c831e952f 0x18c04d8a1f007e)))) (q (q (q (w 0x4e409a87430f12 0x4c454b812d0ece 0x1262031c335007f 0x29ea04cc6c308f2) (w 0x6ec3f681a300c6 0x2a443f34063813a 0x29f420b87671516 0x1043f587a70b0a)) (q (w 0x293204dc1bb0fda 0x104c21e8021096e 0x1a6c353849f0932 0xf8435e872f0d9e) (w 0x11a453486bb0d66 0x4043f387890892 0x1fa43d287e10dea 0x1f943f1834501de))) (q (q (w 0x13dc23883ef0fea 0x29bc0dd87ed00a6 0x13dc23887e30136 0x2743f2806300a6) (w 0xfc0674063950e 0x1fb41f783350dea 0x157c2c287f5150a 0x15427587e714da)) (q (w 0xfe2a6806300ae 0x18e2ed89a50d45 0x1f8c04dc3450826 0x105c184876701a2) (w 0x23f453e87ed0fbe 0x157c2b187e508f6 0x1e9c01f87eb0b0a 0x15a427682e0813b)))))) (q (q (q (q (q (w 0x2a3c3f340cf91fa 0xecc1dd8a4c8203 0x35409780670762 0x1a7c3468413018e) (w 0x1ccc39a87190dee 0x4c43f383090bb6 0x1e943f086f50202 0xc243f283ef0fd2)) (q (w 0x1f7c3f183450fc6 0x1e9c00a80a5019e 0x176a067c7e50fda 0x1c9418481018e62) (w 0x16fc4b987230fbe 0x290a096c7a7088e 0x4b43f341a388aa 0x158c2b585870fee))) (q (q (w 0x5427c80cf0176 0x27604e87a7007e 0x13dc47e81df0389 0x2a4c2a440cf8ad2) (w 0x1fc425783b5052e 0x23242ce8465053e 0x1c9438a86b50b42 0x1fb422385bf0e46)) (q (w 0x1fdc3fa86f50fce 0x158c2b585850b0e 0x2a1c04e87dd04b6 0x5427c80cf08f6) (w 0xcd41c187a7007e 0xbf43c4403f807e 0x27622384490fee 0x282067c447147a)))) (q (q (q (w 0xac013853d027a 0xa6c2d787f10e86 0xad41da83bd077e 0xd14548837b14f2) (w 0x9e3d380090bd6 0x4e43a182b514e9 0x4b63f587a70262 0x1f9c3f180270fc9)) (q (w 0x9e2af8471025a 0xae4090893302b5 0x12bc2d7825f05aa 0x1a8c35e86cf0932) (w 0x1f7454080d10826 0x1d9c3f18345004e 0x1f942388a7d082e 0x1e9c2c2855f0ac6))) (q (q (w 0x1fb401f800b0fd6 0x4b62238a42804f 0x1d9a067c441019d 0x1c9439841bb8856) (w 0x16fc275c5db0e46 0x19de33b832c9267 0x11a420980df0ecd 0x1c5435a869d0b42)) (q (w 0x111c2df87230e4a 0x25ce2b585870fee 0xa6c28a82b302b5 0x127c258815d0fe2) (w 0x26963f587a70932 0x11b422383bd07a1 0x118421e43d188d2 0x4bc52680ef075a))))) (q (q (q (q (w 0x1d0c2d1807f096e 0x1e943f0813901be 0x1d9c09880170fd2 0x103c20983e107a2) (w 0x1c4c35086ad0d16 0x1cbc37b87190d66 0x269436386cd0d96 0x17ac4b9855f08e2)) (q (w 0xfbc27c87a70fce 0x1f8c3f283450012 0x2a0c20940df8fba 0xd1447986bd0d46) (w 0x127c14184128bd7 0x1af439786cf0d36 0xc7a366c6bb0d66 0x1fc0ad80a1033e))) (q (q (w 0x1fc43a185150486 0x4c41da83bd077e 0x17ac36683d108ca 0x25cc3f587a7019e) (w 0x11c412f84f9068a 0x1f9c4b9855f0ac6 0xd1400584f90f4e 0x37c13b87e30fca)) (q (w 0xfc01387f50dea 0xcd41c140278fda 0x9e01f8009004e 0x56c29481750e6d) (w 0x128c01984a48143 0x161c050815514e6 0x28619a847b0abe 0xfc0508a87004d)))) (q (q (q (w 0x1262013c7eb0f4e 0x14ec2d6403f9202 0x1cb446684648143 0x5d620f876681bf) (w 0xfe25883bd007d 0x23f20cfc6bd0d45 0x3c0e245eb8386 0xed41d646a384be)) (q (w 0xb442ff87388d9b 0x22f429947378bb6 0x1fb43f884b11192 0x19463358650917b) (w 0x23362ed82870e72 0x1f92480c0d10552 0xbb416649a582ea 0x1fc41de88bc943f))) (q (q (w 0x14cc3408464917b 0x29b61e98548947b 0x176a537c29f063d 0x29ce37b87358e6a) (w 0x1aec35e872b0b89 0x29ee11f831894eb 0x16ca540c5e10fed 0x14cc23284af082e)) (q (w 0x1d0a543c7e3077a 0x2340988211013e 0xadc2d9408d80ce 0x8441de85369517) (w 0xae416983190fc6 0x1bc42ed83090fbe 0x56c39187250e62 0x13dc2b585bf0b22)))))))) (q (q (q (q (q (q (q (w 0x177c3f587a70abe 0x16ba398c7dd0fee 0x105c51e84af14fe 0x1fc43f587a71436) (w 0x12c437a8a3c951f 0xef45478a918fea 0x177c398855d0fc6 0x1fdc22387ed0fe2)) (q (w 0x1ad43788a868e63 0x16fc15b87230e4a 0x177c2af856b0b22 0x1fac3d3815b0fee) (w 0x105c2578a3c950f 0x2a4450d82b70b5e 0x2a1c2ae87e3077a 0x13e43d3873102b6))) (q (q (w 0x1fc42ef851b0732 0x1fdc22385130fda 0x1fac013833b0a2e 0x1fd453f85b28e63) (w 0x14cc20b84af0962 0x1bc43f183bd08ca 0x16fc39187250d6a 0x111c39885630ad6)) (q (w 0x177c28d84f90f4e 0x1fdc28987ed0fe2 0x1fac013833b0a2e 0x17ac35146f18fce) (w 0x128c252803302e6 0x13dc0ad859109a2 0x1bc423d855f0ad2 0xcec1cc85170a36)))) (q (q (q (w 0x9e3f587a7004e 0x11aa2f5c41708c9 0x282c20746a39246 0x179c1de83450a66) (w 0x43c08d87888de3 0x10ec09882e301de 0x1c8435583d10b8a 0x1a7c39787190d66)) (q (w 0x1f8c1a2840f0d36 0x14dc04683b0821f 0x1acc377868b08da 0x1a6c34f872f0e32) (w 0xd140ba83bd081e 0x238c2ed408d8fc6 0xe741d2808c8237 0x1fb401383d509f2))) (q (q (w 0x2363f287f10bce 0x1bd425886f10fc5 0xff42008a1b0fea 0x1fac3f2808d0676) (w 0x1fb401383d509f2 0x66414d408d8fe2 0xff43d38a7c87a3 0x234289833b0802)) (q (w 0x1042345c0270fd6 0x43a355c6b71276 0x13e4223868b0dea 0x1f9c1ff840307aa) (w 0xcec3f285110fee 0x9c3f5808d0a26 0x29f43fa410f8fda 0xff4200810f150a))))) (q (q (q (q (w 0x1e9c04685130676 0x16ca046c0270fd6 0x43e26884a50326 0x100419d851b02b5) (w 0x13440b984a48807 0xffc52885d28d17 0x145c2c1833b07fa 0x4c405187428de3)) (q (w 0x1ad423284690796 0x111c2df87230e4a 0x19c6338832c8147 0x12940ca81910145) (w 0xcec268839d074a 0x13e42b584010806 0x1bc43fb808d08f6 0x28e3d387eb004e))) (q (q (w 0x11940cac3bd0fc5 0x1a9c39786b3074b 0x77c27b836f0872 0x2fc1f683350a52) (w 0x11ec1ea80a30ac2 0x1fdc22387f1011a 0x1e9c3f580270de2 0xd42051c7e7134a)) (q (w 0x128c201c4a50066 0x128c46f84ac8d4f 0xef425785328e63 0x1cbc37787e30d4e) (w 0x1f9437a840f0d36 0x1fc401383d509f2 0x11ec0518731067a 0x402051c7eb011a)))) (q (q (q (w 0xb3c32bc6570e4a 0x237e26485ac8e63 0x11ec35384cd02b5 0x1fac3d380a30a2a) (w 0x1bc4540408d811a 0x1e9c0468a850fea 0x13ca013c0270fd6 0x1192046c1a506de)) (q (w 0x1cb439786b302ea 0x262051c3bd0bb6 0x17cc25980998d62 0xf8400d800714c6) (w 0xec4207841306f6 0x1b3c343869b1156 0x1aec35986bd0e5e 0x1bc61de834508ca))) (q (q (w 0x1bc2471c19709b1 0x1bc43f14a0b82ea 0x1f842238a0a94a3 0x1fc43f687e90f4a) (w 0x1534505c7e30fca 0x1fac19d838509be 0x119253ec7f10bce 0x1f9a53fc413129e)) (q (w 0x29443f34a7d94fa 0x28bc50d8441082e 0x1f9453e87f70b06 0x1fa43d287e10bce) (w 0x1fb401384df0a9a 0x1fc43f5833b070a 0x29f633a832c94a3 0x189c24c86b10682)))))) (q (q (q (q (q (w 0x6242af815308e2 0x14e42b585770af2 0x1b3c37c88c90b46 0x141c35d86bd0e36) (w 0x12c42f18a3d08ca 0x11c42af4a81877a 0x2a1e2c8855e950b 0x143438c81d50ec9)) (q (w 0x167445e86e50e2e 0x157c360856b0e3a 0x1e943f0847108f2 0x178c26f854d0fd2) (w 0x1fc41de87ed0962 0x119422085ce8a1b 0x1b1c2b5872f0d66 0x12c42f1849911aa))) (q (q (w 0x1b1e3f883bd0fda 0x14363f183450a1a 0x167238bc1d511d1 0x2a043f147659186) (w 0x1fa43d287e1088e 0x22f63fa83850fda 0x1bd445e850d0fed 0x1fd43f883850fda)) (q (w 0x1fac19d8a510fca 0x176a286c7e7004e 0x13540ad40df81be 0xe5c1cd89af0a82) (w 0x22f62c18a2f0ba2 0x23a61d7898308d5 0xcb425780990ce9 0xed41dd83d70a82)))) (q (q (q (w 0x1a7c3658465081e 0x1ccc39787190d66 0xa6a04cc3450e5a 0xa0c2af87dd0b4e) (w 0x104c238815d018e 0x1b3c34d8499093a 0x1aec35986bd0e5e 0x8ec0ad4283895e)) (q (w 0xa0c23283bf0e86 0x1e9c2a0854709aa 0x288a34fc3450fd6 0xa0c2a181db0862) (w 0xed41ca846509e6 0x1f8404c85db0d3e 0x137c2a687e90f4a 0x1fdc22385e1070a))) (q (q (w 0x1fac013833b117a 0x5d43f283450f4e 0x14343f687e30fca 0xf841eb8a4c8133) (w 0xeb420784b70042 0x1a1c34d8499093e 0x1acc35e872f0d9e 0x17942328a7f0d76)) (q (w 0xc0c2ea44b7868a 0x1fdc34dc7890d0f 0x1bd425b84470892 0x1f8c27784710fca) (w 0x28441da83950736 0x1e943f080990fea 0xcec3f680270fd2 0x11b204cc50d0fd6))))) (q (q (q (q (w 0x2643f3450d930a 0x1abe35e86ae8133 0xef41b88a591155 0x105c3f18a0b068a) (w 0x15343f587f11436 0x111c3f285850fda 0x16b41da85ea8d77 0x1b2c24c84af0a82)) (q (w 0x1ccc39787190d66 0x76c0ad45eb8e5a 0x119414185430482 0x1e9c34f83b507a6) (w 0x5d43f183450fd6 0x1f8c1a285eb0bb6 0x111c3f6855f08e2 0xed453b84648507))) (q (q (w 0x176c0ba83450d3e 0xdbc3f183450bd6 0x137c35d828309e6 0x157c2388335004e) (w 0x1fb43f280990b0a 0xc040ad4283888e 0x28bc2e884051476 0x1e9c14185eb8fee)) (q (w 0x2642c280270fd6 0x1e9c2f085ea8507 0x1f9a2f5c5850fd6 0x26401385eb0506) (w 0x17ae46d87f08507 0x1a7e22385050de1 0x28f22f5c5eb0fd9 0xc243ef46bb8a0a)))) (q (q (q (w 0x1cb602b83828d97 0x1672397c4f109de 0x151439284af0e2a 0x56c2e182410e46) (w 0x1ba428581cb03ae 0xcb43a186750d62 0xed41dd83b7077e 0x1a7c23887f1096e)) (q (w 0x1e943f087e30e5e 0x137c3f587e90f4e 0x195c1664545888e 0x2a041de86ba8ceb) (w 0x16e446a469f8962 0xfe1a2869f007e 0x1fc401f86c70fed 0x17943f487a50fc2))) (q (q (w 0x1fb41a2855f08e2 0x111c2e787f6807f 0x1f8425b85b98882 0x1f9c25bc7e90f4a) (w 0x1bd401f8a11076a 0x1fd43f687eb0fc6 0xa0c2af84710fca 0x15144b9403f804e)) (q (w 0x17941f783350a9a 0xd142c387f70ad6 0x1bd43f687e70fc6 0x2643fa87e5007e) (w 0x11aa01fc283004e 0xa0e220809991a2 0x10ea2a2ca730d19 0xb72346c5db148a))))))) (q (q (q (q (q (q (w 0x150a34fc10305ee 0x2a0c3ee46bb895e 0x1c561da80de8d8f 0xeb2391c44108c9) (w 0x7740e24733868a 0x12bc2ce48bd85a6 0x23563fa86a70dea 0x13bc4bf83350e59)) (q (w 0x1cb601f802708f6 0x169c0ad81db0631 0x1a9c3f587a709a2 0x22f42af85d5150e) (w 0x1e9c4bf856900ae 0x1fac396833b072e 0xfc013847b09de 0x1cb62648540807f))) (q (q (w 0xec23d3c10b05c1 0xbc14b48db867a 0xb3c3ef49738532 0x282e15a85b0930b) (w 0x99223ec14f08f9 0x5240bf4265829a 0x1636249858c82ff 0x12022c7c4930b1d)) (q (w 0x5341314481829e 0x7160a581c484c7 0x71a0e4c14b0391 0x5240c141c78296) (w 0x162e249858a8307 0x97a130c14d04c1 0x124c2c8425f829a 0x149624885248b23)))) (q (q (q (w 0x137226cc48f09b1 0x124429444dd891e 0x136e24784da8a53 0x232245ec14d1179) (w 0x121c26148c98bc6 0x15fe245857e8987 0x13121a7c323069d 0x121c26344c5890e)) (q (w 0x16062458580898f 0x9522bec48b0af9 0x5141294255828a 0x5a60a0816884a7) (w 0x142a287c4890a1d 0xc9c1f5450b8912 0xf9e19383e687d7 0x6c21f4c32707d1))) (q (q (w 0xc8c1a641b18286 0x11de0a38476869b 0x11e223ac14708e9 0x17944e24479828e) (w 0x23d62f388f4938b 0x218210cc5e30431 0x179c51a4a2393da 0x29162f38a5a946b)) (q (w 0x25e21bfc32506fd 0xc9452649798612 0x29461938a62949b 0x299251ec5e71479) (w 0x17cc0034a5b8bca 0x17d62fa80068be7 0x1a2f6c5ed000d 0x17c400345ef8bde))))) (q (q (q (q (w 0x963018024800f 0x54a2f8c61f02a5 0x188c0a946038c42 0x188631281528c3f) (w 0x9d20a9c62702a5 0x199c18742758c8a 0x1896332830e8c47 0xcb2187c663061d)) (q (w 0x19cc19646278cde 0x191633f8360865b 0xe4a1b0c67d06c1 0x1a0c1c946638d0a) (w 0x199634b83fa8727 0x176a1fdc69907f5 0x1c941c945db8e72 0x199639286648727))) (q (q (w 0xd82012c7190049 0x1c641fd43618e32 0x191637b864487f7 0x1852331c6f70cc5) (w 0x1af430d46158d7a 0x1836335860c8c37 0x187230bc66b0c2d 0x1c74360461d8cd6)) (q (w 0x19ae38e86788ccf 0x18b2307c71d0c1d 0x1c74187462d8e3a 0x17b638f85ec861f) (w 0x189a301c71f0c05 0x1c442f746278e3e 0x187e388861e8bdf 0x1a337c7110ce1)))) (q (q (q (w 0x1bb431040078dda 0xcb6376832c8c43 0x1a4a309c6b10c25 0x1ac42f946718d62) (w 0x19ce3588a7c8be7 0x1822302c6690c09 0x19a432146098cd2 0x17d633485f48c87)) (q (w 0x520a4c1490029 0x52c00a414f829e 0x5360a680148297 0x52334c7b10029) (w 0x1f1c00a46798f82 0x19fe3e980148cfb 0x52341c7cf0029 0x1f5c00a46858f0e))) (q (q (w 0x1a5e3e580148d27 0x56a00ac7410029 0x440ad400d801a 0x4e009815a8023) (w 0x11d20adc32908ed 0xca423c44758652 0x56e242815a88ef 0x11da23ac48508e9)) (q (w 0x12342404477890a 0x12062f288fa88f3 0x1cca096c5e10259 0xad43ee469986f2) (w 0x3e450f46b18612 0x1b0605f85608d7b 0x1bb6008800d0299 0x1b062af86c107d9)))))) (q (q (q (q (q (w 0x151a37bc379148d 0x14c0e347118742 0x46e08d85368e33 0x1c762d0893f0821) (w 0x28e238fc04314a1 0x10042b4472587fe 0x3ec0d844018ac2 0x15240f185268e73)) (q (w 0x1b7c39a47418a82 0x18bc39c85e88f0f 0x7441c7867312b6 0x10fc0228347067e) (w 0xeb427184e90872 0x246436f86af075e 0x1f843f4873511e6 0x149239cc3790f4a))) (q (q (w 0x1f062e987b183ce 0x3e42e289270879 0x237a3e3c2ed0896 0xcfc33647cb8b0a) (w 0xbfc18e47cf868e 0x1f5e23885688fa7 0x56c47dc5f50d89 0x15162a283ae943f)) (q (w 0x272e29b89cb0b81 0x44009800d1331 0x298e1ea85629473 0x1f5a532c33f14a1) (w 0x36414c47d787aa 0x29de15a8a7384b6 0x46a53ec2f90ba9 0xb8c18e411b89f6)))) (q (q (q (w 0xd241d84a818422 0xcf41d6434980de 0x2a3e4a886c89507 0x2a4621d898b0821) (w 0x1c72549c4eb0b85 0xa7c18d471d81a2 0xb6c0848262952f 0xae451c4a9985be)) (q (w 0x8445374a9b8fd6 0x1ac635887de94df 0x2a7606d80d91331 0x104254fc29f0631) (w 0xac0a44aa181a2 0xebc021843e9547 0x1c76154871c954b 0x154a2fcc5f90b41))) (q (q (w 0x19cc36a4aa78ad6 0x2aae288872e9553 0x142e28586730dd1 0x1fda47dc8fb08e9) (w 0x14144974aad8ada 0x84429c4aaf8a0e 0x168c14f8597063e 0x1c4c2ce86ef0e26)) (q (w 0x8e417a831c9563 0x2ad627d85329567 0x173a55bc3df0fc9 0x2ae62c487c18f82) (w 0x150a55dc4c90d4d 0x29ac21c4abd8a2a 0x2afe2c685ce94d7 0x16e42e980270f61))))) (q (q (q (q (w 0x1fac19d85870882 0x1fc41de87f301be 0xd1c0228a508f63 0x1ce427488ab075e) (w 0xef43d287e906f2 0x23cc347810113f6 0x1fbc23d88d48e73 0x19cc361815b0e72)) (q (w 0x167423284bd0886 0x24c447988bb122e 0x1fd43f087e90fca 0x12543f183bd0fe6) (w 0xe143f887f50bd6 0x17ae3f187e70f62 0x11242e983030f11 0x245c23287b18882))) (q (q (w 0x2b063f883bd11e6 0x2b02561c39709dd 0x1f9c3f185eb0ad6 0x1104224869a8bd7) (w 0x2b0628e87e70d37 0x2b0423283b50a81 0x2b0647989170a3a 0x1b4c23e84950985)) (q (w 0xedc1ea86270abe 0x1ec4232843906ba 0x2b0419d83ef0b0e 0x245c2ce84af031a) (w 0x23cc46788bb1312 0x1fbc1bc89310202 0x1f8c3f087e90fd6 0x1ec629587f30fce)))) (q (q (q (w 0x27418281c509e1 0x16e42ea87890ab6 0x291a560c4410892 0xed425b4a4786de) (w 0x11ec2ad87ed1422 0x9c3fa87eb08e2 0x2b0452344b7807e 0x12dc39784ef0702)) (q (w 0x1ec4013803f07aa 0x1fcc3f387e30fea 0x3ec3e743818fca 0x91c1ea82cd081e) (w 0x6bc23884010abe 0xb8c27384e30676 0x174c27c851d0fbe 0x11141fb85b9019e))) (q (q (w 0x1f843f487eb0882 0x33e1bc856b0f4a 0x13a427181d10a1d 0x19bc23886e70b73) (w 0xf5c1dd83b70abe 0x33c21c846507aa 0x24ec4c489fb122e 0x24c408088f30bfe)) (q (w 0x1f843f483790bb6 0x33e2b5852b0fee 0x12dc4f58ac30e5d 0x15ac06787ef004e) (w 0x1f9c3f187e50702 0x28e21c0c7f30fee 0x1ec60f084b78fd6 0xe063fb83810bd5))))))))) (q (q (q (q (q (q (q (q (w 0x276220809d0ba9 0x10fc02480a70be9 0x17d22f5c37909ce 0x15640548a4d154a) (w 0x1a1c27c85eb08ea 0x19cc33b87890d86 0x110422284430892 0x11941a2833f068e)) (q (w 0x1a3c48b840f0822 0x24ec380898913f6 0xef4498810111e6 0x1e943f087e90fe2) (w 0x28463f283df0fc6 0xd1c22285eb0ced 0x103c2088439067e 0x40449d898913f6))) (q (q (w 0x1fbc1f783791262 0x13e428e85110676 0x1e943f087e90fd6 0x1a6e3f183df0d36) (w 0x103c21c83a708c9 0x23cc49d8989122e 0x1a6c51cc9310202 0x1f8c3f283df1422)) (q (w 0x22ac00f834e8d37 0x37a1a7c3bd075e 0x6342614a11877a 0x11cc2a788cf0b3a) (w 0x1b9c2dc89311176 0xf64313866f0da6 0x4044fd83790dee 0x16e634d87f68987)))) (q (q (q (w 0xe02313c3df1471 0x19ea1c0c7e70b72 0xf94021801f0bea 0x10f445583af069e) (w 0xcea1a7c3bd0872 0x10e222bc45708b2 0xdbc21c45b987aa 0x11ec1ea866f89de)) (q (w 0x6ec1c0467b807e 0x17dc37543818fea 0x291e55b86f68d37 0x151c120823b096d) (w 0x11941da83bf0e86 0x138a11dc8f3122e 0xde408089fb150a 0x294e529843e8483))) (q (q (w 0x11941dd83b70985 0x14e40c4859e8987 0x12c423a4a85897e 0x9a413685550b3e) (w 0x19cc3618a8502a6 0x16fc2e185070a0a 0x25442fd84270846 0x1cd450887011176)) (q (w 0xef42b689310202 0x2a9627d85be84d3 0x2544223856d04d2 0x6ec50842698202) (w 0x9a41c04ac18fea 0x1fa43f087a50fea 0x4c40dd846c958b 0x2b1e181831c8377))))) (q (q (q (q (w 0x2afc27c85370422 0xcc439a85fb0a9a 0x23cc48b81bb158a 0x11243c48441077a) (w 0x1fd413487f71582 0x6ee3f487e10f4a 0x8ee3fb85110475 0x16742df84af13a1)) (q (w 0x24c445d823b0ada 0x11941da810112a2 0x54a11dc8f3122e 0x170c136818d0a06) (w 0x2904339859d0b7e 0x1bdc26183d90ada 0xeec1db823b0fde 0x22ec4a886f508ca))) (q (q (w 0x23cc4988101122e 0x1fd43d287e10fd2 0xc7211dc1bb0fe2 0x17ac3f742698486) (w 0x1e943f084f90a22 0xe041988abe87b3 0xd1c19f867707b2 0x1f941ef8411081e)) (q (w 0x4040cf86af13f6 0x15343f087e911e6 0x1fdc22184450882 0x6ec3f8823b088e) (w 0xcbc39741bb8dea 0x151c1b585428477 0x11ec11d867a8703 0xf6612185488477)))) (q (q (q (w 0xeca261c47b150d 0x29342f4843d0086 0x11dc209849f0042 0xedc339895b0d86) (w 0x2624347891708ca 0x404479893b141e 0x28e41eb83e11262 0x19ee3f685eb868a)) (q (w 0x9c19883530986 0x1fa43f584df0a22 0x6ec3f987a50fc2 0x28e41ea8ac10fe2) (w 0xeca543c6f50fca 0x2afe1a384130036 0x1241dd83b714a2 0x245c21e84e708ca))) (q (q (w 0x24ec4c489fb0d1e 0xde4498810111e6 0x1fa427c8a870fde 0x1bd43f28a390f4a) (w 0x17ac23d87ec950f 0xfc19783530e5e 0x1e943f087e909be 0x17ae51c83d50fe6)) (q (w 0xecc274834502b5 0x17a402180491583 0x19cc4ad86c3157e 0x10f423283bb076e) (w 0x26244fd868f122e 0x24c408088f31276 0x2a1c2f587ef06f2 0x1f9451c83e107ae)))))) (q (q (q (q (q (w 0x6ec3d287e10fd2 0x22fc3f745eb8dea 0x2b1623d84ee950f 0x16742d182710afd) (w 0x103c21988aa9593 0x56c39c8a869597 0x19cc36187f30fda 0x12bc1a287e10fd2)) (q (w 0xcfc196870b1592 0x22ec3478acb067a 0x1fa449888f31276 0x110c22384450fc2) (w 0xd4c06788d4865b 0x11c40ad86c30ce6 0x14443f7837909c6 0x11143f087e909f2))) (q (q (w 0x1fcc22387f70886 0x1f9419687f10fda 0x1fd40dd85eb0dea 0x4044fd89311176) (w 0x11243c484410d0e 0x33e2f584470fee 0x13e428884e70fdd 0x27417189848e73)) (q (w 0x294402287390baa 0x2afc1d683b30776 0x1a3c2078433086a 0x23cc2ff893b13f6) (w 0xd142ed89310202 0x1f9419687f1019e 0x11043fa87a50fd2 0x17ac22387f7088a)))) (q (q (q (w 0x127a067c6f50376 0x6c2fa416982d2 0x6ee1d883ad008e 0x104c05583eb0d2a) (w 0x4fc18e432d881e 0x14dc0e985c087d7 0x10d609a87668867 0xc7a2f5c30313b1)) (q (w 0x1c5a34ac13f0486 0x1c5e2998539071e 0x1f9a39cc5f70dad 0x244423440cf819e) (w 0xfa488c5c311ab 0x130e3f584c30662 0x1e224c2c56d1549 0xcbc2944a87886a))) (q (q (w 0x2b1427b802703be 0xd9c2524aa588f6 0xbe416f4367895a 0x1aae35584689593) (w 0x11ec56283970e5d 0x2b3e13182e0959b 0x167a568c0bb0531 0xdbc2dc4ad38a5e)) (q (w 0x152a261caa50986 0xd1420745b989f2 0x2b5e1ea840e95ab 0x2b6616e81db0e31) (w 0x1fb256dc66702b5 0x6e416f4add917e 0x14142994adf85ea 0x96414b43b98772))))) (q (q (q (q (w 0x2b8e0c584c495c3 0x1fc2572c17508d9 0x15ac2d740a38146 0x2ba655484c495cf) (w 0x11aa575c2b50631 0x2bb622a82ed14ea 0x1294251803302fd 0x2bbe269833a8067)) (q (w 0x2bc625183650d4d 0x22c6202839b1161 0x26fe19884d3137d 0x16cc0f08199096d) (w 0x144426485d50a86 0x2bd611c84b695e7 0x2ba257bc3810332 0xbec2ea4ae98316))) (q (q (w 0x18b40d84af98a32 0x1c042a94afb8be2 0x5d43134afd9262 0x1f9c3fb84470fe6) (w 0x2bfe12b829c82eb 0xd1c1de81bb0829 0x2b446f8a4d0fe2 0x11d42a985590ad6)) (q (w 0x19dc1ef87a5092a 0x1fa41b886730d86 0x285c29940ad8fc2 0x254435c85fb0b7e) (w 0x5d43f24a178d6a 0x2c0608784b682eb 0x2c0e28c83050ba9 0x11c4279836f14d5)))) (q (q (q (w 0xe6c25b872f03b6 0x16cc484856b0332 0x132446f85430882 0x237e1ef851115e6) (w 0x1b0c2d68475154d 0xcfc38b8673095e 0x110c572845f1596 0x137c3f087e9088a)) (q (w 0xef41ef84950b6e 0x2b222fc8df0fe2 0x10ec21c841b0832 0x1abc380845f0c4e) (w 0x1acc377868f033e 0xf7c46588f31262 0x137c3f987e7019e 0x28ec25b40ad82ea))) (q (q (w 0x2b605687e488bf 0x2a42ab856b08bd 0x117420d86770376 0xf7c1a2840f082a) (w 0x11143d287e10fd2 0x1e2458187e50886 0x5d406784410892 0x1c04479819f0d1e)) (q (w 0x1fb43f987e71262 0x12bc484445d815a 0xed41de849d0fe2 0x19dc52681bb0042) (w 0x106c20c80a706e2 0x189c21d8439082a 0x1f843f483df068a 0x1abc0cf868f0f4a))))))) (q (q (q (q (q (q (w 0x1f9c4988a0f11e6 0x1fb422e87e50fe6 0x1fca056c175015a 0x111c0bac7ef148e) (w 0x117605687f70fce 0x175422fc305096d 0x1c5e22084490f12 0x28441ef8355069d)) (q (w 0x14cc27c87170dee 0x13443f883bd1156 0x1e943f084950992 0x12bc22e8379019e) (w 0x1abc34788cb0dde 0x1f9c05687ef11e6 0xd143f2434f8fe6 0xd3c3f684730932))) (q (q (w 0x1fbc3f98931141e 0x2c021a7c4af015a 0xd5c57443558a3e 0xef445585370a66) (w 0x1fa427c83550fe2 0xd5624a85930fc2 0x150425183b51505 0x1c5c0c984a891bf)) (q (w 0x237c3f888ab067a 0x110c22285b306aa 0x1f7c55b8a5286ab 0x11cc27184f9013a) (w 0x1c044fd83550fda 0x404377868f0d5e 0x1fcc46588f31262 0x2b43f7837908f2)))) (q (q (q (w 0xd3c067845d0fce 0x1f9c0568174813b 0x189c3f2409d813a 0x111c04e84170fe6) (w 0x2c0c3c440ad8fce 0x175a0bac4410892 0x112427c878908be 0xef450885330882)) (q (w 0x134446587f10dde 0x1f9c25785a50992 0x2b43fb809d082e 0x24243f8434f819e) (w 0x28ca1aac3b5077a 0x5cc255829b0062 0x189c0ba84b7056e 0x105c3f987e70fca))) (q (q (w 0x2b43fb834f013a 0x11e45784175819e 0xd3c04e817508bb 0x31c077812e82eb) (w 0x104421f813100ce 0x67c357846d075e 0x232c47986b30d1e 0x110428886868baf)) (q (w 0x2932343c4490f12 0x10441a3833f01a6 0x175c347819f1596 0x110c34387f111e6) (w 0xd543f283df0c4e 0x1fcc3f387a50fd2 0x2b43fb809d082e 0x11740ba87dd069e))))) (q (q (q (q (w 0x2b52056c09d069e 0x67c3f2817587be 0x105c05687ed11e6 0x27604e87f30fce) (w 0x2bc2031c06302e9 0xed42a340ad88f6 0x9c5668a2e869f 0x13ec51e4027899e)) (q (w 0x117c3c44355877a 0x110e22084490ba6 0x11aa22ec1e70ba5 0x13e42e8445f8d02) (w 0x175e18084b6899f 0x1b82313c3fd0861 0xcd42184687922e 0x96416e4717865e))) (q (q (w 0xeec1db871e91bf 0x119455f8a670766 0x67c357834506f2 0x1fb43f786b30d1e) (w 0x132401f88cb11e6 0x33c3d287e906da 0xf5450887f1013a 0x105c22387e51472)) (q (w 0x2b41a9867a8e3f 0x1f843f484df007e 0xf5404e854d0f4a 0x2b0233dc4171472) (w 0x19cc02480430d86 0x299c1dd83b714a2 0x1abc4fd8465157e 0x404359868f033e)))) (q (q (q (w 0x1fbc1bc88cb11e6 0x28e41eb871f0cf6 0x1f843f484470fca 0x105c04e854d0f4a) (w 0x1c7e1de8ab48093 0x11f41a28ad70abd 0x1243f34a338fda 0x4d452140498fee)) (q (w 0x11c446b84989473 0x2fc20785610d42 0xf541fe83ed068a 0xdb4013803f0fda) (w 0x1f942c18417095e 0x1a3c0cf8aca804f 0xd1420b88f30cf6 0x12401380ad0fda))) (q (q (w 0x28f63f2809d019e 0x28f422089eb0fe1 0x33c2c180270cf6 0x1f9c3f2809d0092) (w 0x1fc42218a10804f 0x160c20b84c909a2 0x19ee04e8049019e 0x902221c2b90885)) (q (w 0xf541da87f113a2 0x105c37b84651422 0x27402480cf0b06 0x9c3f788cb0d66) (w 0x19ec2d784430cf6 0x27402480cf0b06 0x23cc0cf87e51466 0x1240678583082e)))))) (q (q (q (q (q (w 0x9e3f38027013a 0x11942df83b513a1 0x12622386b30e42 0x14cc3f784f90475) (w 0x1bbc35783bd0e3e 0x132446588f30fe2 0x111c04e80cf095e 0x84409883208483)) (q (w 0xb8c1de853908d6 0xf542ad866e8643 0x111c57b8443807e 0xdc4339455b813a) (w 0x103c21c841b0832 0x11dc2af86c307aa 0x19be238854d09be 0xedc021801d0cd9))) (q (q (w 0xecc1eb83e10776 0xde437b869914ce 0x23cc357868f088e 0x134c221401d868a) (w 0x110c19087f08887 0x169c2df85c309f2 0x743f7866f0ad6 0x283c1a28499093a)) (q (w 0x1bbc390819f0d5e 0x23cc49887ed0d66 0x1fa425782411196 0x33c04e87a50fc2) (w 0x16b4067401d888e 0x156c0514241804e 0x13e401380cf0b66 0x74120856b0b7e)))) (q (q (q (w 0x1abc22388cb0e42 0x102c36640a391e6 0x16fc27c80490a82 0x13ec3f884470e42) (w 0x28c3f783790dee 0x1a3c120856b0b7e 0x111c46588f30e42 0x763fb87e5003a)) (q (w 0x12619e834515b9 0x133a00ec01d0fcd 0x232c37785330bae 0x16b42578a3b077a) (w 0x7404e80270b06 0x147c2e840a3819e 0x1fc454d85d70483 0x160c2d88a3b0146))) (q (q (w 0x33c04e8027003a 0x9e17a8318803b 0x136204ec13b0f11 0x144c19d40a3833a) (w 0xc862c4833a819f 0x2a82221c5190ba1 0x2ae419d44cf883e 0xf2c09b846a8ab7)) (q (w 0x19ee34085368cdf 0x11a2366c1370e85 0xcc422d48c39186 0x12e40b0849a93a3) (w 0x28ce17c831a82c3 0x15f251ec2b50635 0xa12523c6730e1a 0xff401f4a53853e))))) (q (q (q (q (w 0x2a0e11f84b694d7 0xc72217ca6b085d 0x29ae11c854703ce 0x295a550c13b0639) (w 0x9741704aa7899a 0x236646c85a2956b 0x11b200ec01d0fc5 0x11b255cc5330d02)) (q (w 0x6bc2744ac1883a 0x1d963b2846c9597 0x1c12566c3c7097a 0xdc0734ad7833e) (w 0x2b9619a852495bb 0x1042574c6810a71 0xf7c2074af387be 0x15b41ef871c95ef))) (q (q (w 0x278e46589e28e3b 0x2a0a2fec5fd059d 0x2c062a085490a3e 0x17542e9851d0641) (w 0x1fac26984d50bae 0x2c1657a85468643 0x147c29e8a9b0631 0x2c0426a85d7160a)) (q (w 0x1fc42f287f51603 0x2c162f087f70bce 0x2c1e2ea8a570bad 0xcec54d84070b5d) (w 0xc84583851d0a3e 0x1fd43f583691162 0x1fdc2f387f10bca 0xcea458cb050bc2)))) (q (q (q (w 0x175c1cd85d10812 0xdac29d84d50642 0x295c57a43218fd6 0x172418c436b8a86) (w 0x14fc28f8a9b0b6a 0x2c14458832106d6 0x179c3f885e50fea 0x2a0a1b5c5e10fee)) (q (w 0x1a3c370453f8472 0x16d415c85d69163 0x1aa2190c3210ba6 0xae42d946a981a2) (w 0x761b5801c9507 0xc621b5c1e30ba1 0x22c1104af58422 0xd0431e83b10c8a))) (q (q (w 0x15cc2ba8aaf0c06 0x7543d287e10fd2 0x17642fd85330a72 0x29d4234408b803a) (w 0x6743d8464588aa 0x12da3d8c31f0636 0x2adc5344b05804e 0x2ade2ec87df01f2)) (q (w 0x614268808b0fd9 0x1acc4c08ab7160a 0x4ec3c484550b86 0xc6417186b512a2) (w 0x1ae42fd85390422 0xef43d8813108da 0x22e00e84af0bb2 0x1fb4378c6f10fc9)))))))) (q (q (q (q (q (q (q (w 0x1fa404587f30476 0x1acc49087a50fc2 0x13e438f87ef0772 0x4ec3c484550a66) (w 0x4c423686b90bf6 0x12bc2ec87e3077a 0x7420b85ab0f62 0x22e3fb87f10fce)) (q (w 0x15b43f7842f0fe5 0x25442e285c309f6 0x1e2422a84690d6a 0xc6409882e30276) (w 0x13740ce81a1063e 0x1fc400e85d90fea 0x22c1b684170fee 0x8ee203858e8117))) (q (q (w 0x19ec51a43b98b5e 0x364132467b8796 0x24423d8c2970536 0x4ec3c48ab788aa) (w 0xb8c00e85d90262 0x12409c8a60960b 0xa6c06387e50ece 0x2c1e2ec83090fba)) (q (w 0x2c2622a81371221 0x17ca4e5c5d91395 0x29e406080cd06fa 0xd7c1ab80ed01d6) (w 0x1841c94b0b8bb2 0xdce585867706e6 0x2b43f686f10fcd 0x1f843f486f18fc6)))) (q (q (q (w 0x141426f84170f4a 0x15342b585d90b7e 0x11a435a89510b1e 0x4c44ec878908aa) (w 0x1fc400e85d90636 0x16bc20384170fee 0x2c1c17b87de9617 0xf2c58487e30f12)) (q (w 0x12dc0c8823d0e86 0x2c142c7831f03c2 0x742ec8b0b05c6 0x15ac20b87f70fe2) (w 0x16fa585c5af080e 0x4c43c4845511aa 0x742ec831b13b2 0x16bc2b584170fee))) (q (q (w 0xf2c11e8742961b 0x7844e58b0f896e 0xb8c582831f0422 0x2c2c3f784fb161a) (w 0x1fc400e85af0ad6 0x1fca4e5c4170fee 0xf541ef828914e2 0x24f425584cf02ba)) (q (w 0x1afc35987ed0ca2 0x29fc232833d068a 0x1f8c22380d1077a 0x1f743b387e70fca) (w 0x272c14f85a9056a 0x1fdc3f8801d0bb2 0x12da144c08b082e 0x19ec3a1823d046e))))) (q (q (q (q (w 0x4c4108801d0bb2 0x6443d887dc9397 0xbdc3ef84b70612 0x10d42344a7183c2) (w 0x1d0c54a867a886b 0x742ec84b7047a 0x94a54ac1e10422 0x154c2aa83dd04f2)) (q (w 0x17c4362864108ea 0x12fc129caaf0bee 0x23242d082ef05da 0x254445d85c30b3a) (w 0x1acc35a86b71376 0x4ec3c4845508d2 0x1f843f4856d159a 0x4c400e85d90f4a))) (q (q (w 0x1d9a1eec50709f6 0x19061e38aaf055a 0x168c29c85790aee 0x2b43f684b11192) (w 0x1ae435b85fb1176 0x4ec3c4845508d2 0x13ec3f783dd0fe6 0xc6c10881311396)) (q (w 0x1e943f087e90632 0x105c3f8801d0bb2 0x1cac48b83a4815b 0x15b43c484550b86) (w 0x742ec87f314e2 0xef458349cb85c6 0x8f43f787e30e86 0x1f7c25b84fb0322)))) (q (q (q (w 0x78400e82f7152a 0x1d0c11e84b694e3 0xb8c00e85d91612 0xd4c5574a9583c2) (w 0x1d0c09b867b085e 0x15dc25b8185047a 0x1f843f48a950af2 0x84400e85d90f4a)) (q (w 0x105c3fa89cb03c2 0x6560ca8536885f 0x13ec2e287290bf6 0x1e2422a842f0fde) (w 0x176410889cb14e2 0xb8c3fa8417003a 0x141437887ee885f 0x1ad44a885c509f6))) (q (q (w 0x15b422a87f308d2 0x4c409d8b050f12 0x2b4171842f063e 0x17643d287e10fd2) (w 0x1fd420b87f1003a 0x1d0c47a8766815b 0x66420b84b7046e 0xacc3ee442f863a)) (q (w 0xbfc3ef84b70612 0x15b42fc46f185ee 0xddc0d847298bb2 0x2abc0ca437789ca) (w 0x12fc25e85790aee 0x17ec45d85a30b42 0x1f843f486b90d6e 0x65600e85d90f4a)))))) (q (q (q (q (q (w 0x1fc414f8417085e 0xe92217c31d0422 0x168a4e5c01d0bb2 0x22ec0ca85c50a5e) (w 0x29c635a86b712a2 0x1bc43c484551396 0xa7c00e85d905c6 0x1f8c1b987ee952b)) (q (w 0x198c1b78aa50c4a 0x18f433b822100c2 0xbb430185f702a6 0x6542e2853103a6) (w 0x15dc3f687f3155e 0x12fc25e856d0af2 0x22ec2d185a10962 0x1ad435b861712a2))) (q (q (w 0x11544e586bf0d72 0x4c43b3813b0f12 0x2b414f8a95085e 0x1fa404582890fea) (w 0x742ec87a50fc2 0x22e20b87f70fe2 0x2b62bc8577155d 0xbb425f84bd04a5)) (q (w 0x167446482f105de 0x170c4c285bf0b42 0x1acc4dd85d90ada 0x1adc45d86b512a2) (w 0x14d432085a284a7 0x1e943f087e90a72 0x12fc2d181890bb2 0xf742df42898bb2)))) (q (q (q (w 0xdce00e85d90ada 0x176425f82ad0b45 0x2a941bb87ee87bb 0x884030866306de) (w 0xf1c25e853886ef 0xa24056442f8bb2 0x1fd42bc8577085e 0x170c2e2856b0b62)) (q (w 0x1adc2fd89511176 0x1f843f486b90d6a 0xc7c10885d90f4a 0xa2600e831b05c6) (w 0x17641448b0f08c9 0x7418d831f03c2 0x10be22387e68513 0xc7c0f08a1d096d))) (q (q (w 0x10bc14486f50636 0x286429c42898fe2 0x17ec09e87430796 0x176409884690d72) (w 0x189600e83190422 0x1fcc3f684c30fcd 0x18943fa83730962 0x19ec29c84fb0fde)) (q (w 0x84409e87430796 0x1acc49087f10632 0x1ad44a886b90bf6 0x4c400e85d908d2) (w 0x130e3fb808b0512 0x1f9c312c0f90875 0x168c1ea82a9061e 0x17c41a984bd007e))))) (q (q (q (q (w 0x1fcc3b383dd015a 0x16c43fa83730af2 0x15ac27d85070fde 0x4ec58285c50f12) (w 0x254445d84c305c6 0x1acc35a86b71242 0x1e943f087e908d2 0x4c43f8801d0bb2)) (q (w 0x26943fb808b0512 0x27622a809c861f 0x22c3fb8289061e 0x16b42ae84f48513) (w 0x1f9c131843d06de 0x12bc16d80ef0212 0x17ec3f7853915be 0x1acc35c84fb1242))) (q (q (w 0x4e41e588f50cf6 0x8dc0ed87670e86 0x1ac415a8a9b03c6 0xc3e108801d0bb2) (w 0xc3c3fa81950749 0x742ec831d0422 0xbd454d430f853e 0x176453843738d62)) (q (w 0x1fd421a83a5803a 0xb8c378878906e6 0xa7c00e85d9061e 0xc3e4d287f1085e) (w 0x13ec3f7812115bd 0x11ac50b8a9b0d62 0x176409e87430796 0xdda1b9c131003a)))) (q (q (q (w 0x19dc31e862d02b6 0x180c2f887ed0d8a 0x12f429885770bee 0x1fcc0c5852f0962) (w 0x94c17785a30b42 0x26c445d81d305da 0x1ae435b81950f12 0x11a41d2813b0d66)) (q (w 0x17643d287e10fd2 0xa7c3fb87f1003a 0x1fc41b987f50262 0x1fdc0458289061e) (w 0x22c144830f013a 0x2741b941958fee 0x1d9c0ca842b0fea 0x1fdc3f88289061e))) (q (q (w 0xbf43c5408b8116 0x27622384491022 0xb820cac1bd05bd 0x4d43b44289837e) (w 0xdce16c8568861f 0xdde25e84bf155d 0x1da41d2c41f0ffd 0x10d62158a42885f)) (q (w 0x201400980111281 0x13d62b685528987 0x822298c3bf0e89 0x112453445538466) (w 0x130e00684c28c5b 0xff620383fd0abd 0x82a320c4710945 0x6fc16f46f1846a))))))) (q (q (q (q (w 0x272e114820a8deb 0x167250bc2350419 0x24f437e4a199176 0x29c60358a508dfb) (w 0x2a5623489230871 0x2a9608581091281 0x13dc27883990705 0x260e4c183ae959b)) (q (w 0x4e423683610d6d 0x20142614b058076 0x1f4e11b87d28987 0x130a583c25d05b9) (w 0x65c0c14b0b85fe 0x2c3e09e831e961b 0x130a588c16f0411 0x2ec16d4b1385ea))) (q (q (w 0x2042984b1585be 0x1ff2298c7dd0ffa 0xf043a24b17877a 0x5740fd4b199016) (w 0xf2c4bd8a089637 0x2c76128855492f7 0x2c7e05b80290299 0x2682590c1df0415)) (q (w 0x7ea591c1550452 0xe541e9463b8c76 0x2c9e14a82e0964b 0x15a2594c0b70299) (w 0x73c4e04b2b84be 0x2b3e0de8ace965b 0x83a597c1790535 0x5fa598c14b0292)))) (q (w 0x5fe25184ad032e 0xb2a4f4c9e90599 0xf2c3a649d393a6 0x2834340846e9667) (w 0x8df 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,125355869667463),(8,125355869667467),(9,125355869667475),(10,657604719695413264),(14,11677450286),(18,127242025229758921382625287),(19,102816686669997),(25,8560329705972183711912),(31,8966176081197418266670),(36,601709892044670097435440767022),(40,129207784038539),(49,316947410474810426097557692478),(61,84672462856331),(69,138554572652590),(70,129758143275051),(76,576511335207518240),(77,38689426653311919024750614),(78,6973711533054328791094),(80,9187577559523492823249),(81,1080992019110232241),(86,20771641895413477735266988153133924386),(103,8892398125847609508040),(111,576511335744536638),(128,27918336062),(135,1121523315976634537),(141,38690238422652148112670768),(150,562999987106463776),(164,91819019944070),(165,94018043199622),(166,98416089710726),(167,124804368777350),(169,14905419600110310195234),(173,194621209362531),(176,13208413748962376736809),(180,7261830577983853547571568783458310),(186,103367400792108542938767439),(191,8523413684433464967302),(192,1035923583082487942),(193,1035927981128999046),(202,846779546028163211),(207,3514711),(209,4722929481205739159581),(216,10994520702001000833034),(221,8296332496021207130562548075782162),(226,837765199746654346),(227,1053937981860438154),(228,1053944578930204810),(236,18112759891526742782501742838389424141),(268,13577348635934796931113),(285,138554908754137),(288,1139544862318100653),(297,3936251688831021646868733900778557884997058589),(298,11289920813158069854226),(303,102266796662930),(304,133053390700723),(305,133053122240658),(306,133053390676114),(308,132503768924305),(314,129359342613637189834522644),(321,995365891762274336),(324,1058448728716075162),(391,100059182276637),(400,5132066197616804054682141304668206),(406,3813882065134267505692918882532686877061300258),(420,12322888955985366491143),(422,12027664488512367419398),(423,132506990280785),(426,37783101309060160976257103),(432,127243279833567804797796360),(435,127008761258150),(437,1139544858761240749),(441,8966135548799899492507),(443,20771641885508748347590385332159676450),(447,262466865186225991416331452422),(448,132506990485680),(457,126034501605920164077453324),(466,100061531258905),(476,9298280542513307263160),(488,824256049930616982),(492,132506722107537),(494,113643491664796120766554137),(499,12470404365078758055954),(500,12470512451469814947858),(501,103365905457297),(509,127243722573444371188432916),(510,133605831155925),(512,133605831123122),(513,1044962122311205063),(535,12214542390),(537,7708226811946787237148528652976173),(538,4722911469006252933145),(545,1139544861915447469),(555,1139536064882999453),(558,1139544862049927341),(559,1661898637418561568),(567,2596457948433337581058570573971488),(570,194620672491619),(571,194621209395299),(572,16242262243),(574,15705358563),(575,16242229475),(576,193524852006992),(603,95669055717422),(609,100067102228534),(610,13282196222757367775272),(611,13282196226605859799080),(613,1085497268072218825),(615,1540278906819895321),(620,1080992019110232232),(621,1117020816129196200),(622,1117024664621220008),(629,25569525822),(634,13651153631026661310546),(645,2271899778577775247328590166507564),(646,38688873214956512068501518),(647,13429788193594314162220),(658,1080994218401956012),(659,1135037413930401964),(660,1135039063399170220),(664,819733752699076654),(671,132503030841390),(674,4722726814275510714382),(681,132502896591014),(685,626472924366164552817562976456),(702,13724918087124272185396),(703,13724936101522781667380),(704,13724936103172250435636),(709,138555110105330),(710,136355885498580),(711,138554908754132),(712,138555110105300),(732,1085495067505197165),(747,1139514621251878958),(749,28992077886),(756,14351864145614343323654),(757,16980050077),(758,14499438098204019736582),(759,14647012050793696149510),(760,14315123789751604543522),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,316950433453554841513812787256),(765,3481969),(766,12802319643320634392602),(767,3547451),(768,3121523),(769,14499591230488700059682),(770,3350793),(772,3350799),(773,3514641),(774,3547409),(775,3186967),(777,3318039),(778,3514649),(779,3547417),(781,3514653),(782,3547421),(783,14647165183078376472610),(784,14794739135668052885538),(785,1801474489457229870),(786,12765561280206010277917),(787,14564352200),(788,846779546028261515),(790,38688983931451398062055450),(792,3383599),(795,3481903),(797,2596428235151315378489095767769102),(800,127558852591715),(801,3350835),(802,38690238400123703272931357),(803,3383607),(805,153521491862228812826698629134),(808,3547447),(811,21140340798),(815,114852675792889122835365948),(817,128452353245149422426865676),(818,126034796753829742013726740),(819,3187043),(820,80273610948675),(821,3187015),(822,2028448957264014187361744988487686),(823,12987084350772408983569),(824,3318099),(825,14942313105852063088706),(826,4722645739035850850330),(827,15052993570294320398402),(828,80273610948709),(829,38689795678265933438386193),(830,1035908187906162790),(831,1089951383434608754),(832,3023201),(833,1080944184179867760),(834,702641815480746012),(835,2974049),(837,1121523315976364201),(838,4722780864068645797914),(839,3514703),(840,3187027),(841,1116972981198831736),(842,132503500464273),(843,1053922586415644778),(844,100949254004974105169363023),(845,13466573562360965169186),(847,12550815901),(849,1562819445616410656),(851,127558852821192),(852,2332704912893443004169322554933273),(853,38689020824942297615695894),(855,3514715),(856,9187316319954550644782),(861,132506990280809),(862,94905288935628472513347613),(864,134156727894228),(867,819750795531894807),(869,837765192430837806),(870,783705503086944285),(876,316946806196440112715184603178),(877,2973999),(879,3481963),(886,1026919132875260050),(888,1085463728873414798),(890,1058449279075868826),(891,38689574245281106435366974),(893,80273610948632),(894,12655042961844489355320),(895,3039535),(896,3449203),(904,1085489020191482032),(906,941322697039347774),(907,1777869),(908,1053937981860438171),(910,2596457950851484363689409118658585),(911,111225898334040836727963727),(913,1585388573459939408),(914,133605831188693),(915,3122240455364105195389349438561857214248787978),(916,309521584070553927758970847288),(918,1121528814205984976),(919,129758144512204),(920,4722645739035850784794),(921,12322888959833724805194),(922,28455206974),(923,4722645738485490991130),(924,13318999609771288756258),(928,9298244509318241714380),(946,38690090862208708587946016),(963,24361566270),(979,102816283967627),(981,851280397009862702),(983,837749804301860922),(984,1089973376754573478),(986,80273610948686),(988,11544100950),(990,80273610948698),(992,9335151511563212128460),(993,125903880405126),(995,38690238400125353480118301),(997,9187573055923462799573),(999,16617114724944771795730637837180223498),(1001,95118494507153),(1003,133602608963667),(1005,138550009200764),(1108,13429788191944845393964),(1109,1504264403250921542),(1110,196819561537603),(1111,196819561537571),(1112,2974031),(1113,3383655),(1114,132503769030816),(1115,2941231),(1116,136355548889177),(1117,3449209),(1118,851278747542053002),(1119,1094503917638443206),(1120,1544805047106994208),(1121,1697927434437591072),(1122,38690090808152316772089881),(1123,38690090862199911957856288),(1124,13872496542763753201752),(1125,27717009470),(1126,4722645736836559159318),(1127,4722911482202137542712),(1128,23690477630),(1129,576509136184262688),(1130,1715941832947073056),(1131,3481959),(1132,4722911475605067776056),(1133,1504311682318065678),(1134,8120901718),(1135,1094478076094898330),(1136,3023183),(1137,8855486620552901755047),(1138,4722875446807511941168),(1139,12655042961845294661688),(1140,38689020788909102013349902),(1141,1058448728514674830),(1142,91277699689437103546294314),(1143,1094478076094898346),(1144,131951865233501),(1145,28723642430),(1146,1585329197147168785),(1147,91277847263391892245962766),(1148,991321),(1149,262474119589653374185372729350),(1150,1094477525801844870),(1151,14020088512500382261301),(1152,38690090731581227435180057),(1153,8707921645472109117579),(1154,1085496714558021771),(1155,139104596893867),(1156,1139543212648366288),(1157,1044962122311065775),(1158,1139547611231568050),(1159,1139543212648317130),(1160,38690238436154701194428448),(1161,80273610948694),(1162,9297816617319285096494),(1163,3514721),(1164,3481935),(1165,132503500562592),(1166,2744623),(1167,3449143),(1168,3383643),(1169,2892123),(1170,3416379),(1171,3121499),(1172,1873567819904974880),(1173,1134987379708313724),(1174,1135009373028090012),(1175,2028448957264014187371642338213922),(1176,28186771518),(1177,4722929496601989447742),(1178,139102986281120),(1179,7822338331537795268742),(1180,16980418780),(1181,3449175),(1182,3383639),(1183,3088727),(1184,819735405792378934),(1185,3547439),(1186,2810191),(1187,26599578125322072902254606),(1188,103365838479520),(1189,139099966382240),(1190,1116992769119412278),(1191,2892119),(1192,3416445),(1193,1121515066820493479),(1194,11548112178695171801122),(1195,103915727798318),(1196,138550344384558),(1197,14315123807345938333762),(1198,16980418748),(1199,1135007173534777407),(1200,12987084355170455519257),(1201,1139547611231617208),(1202,102816686686381),(1203,133606032556210),(1204,16309330098),(1205,139100771729562),(1206,103366643826827),(1207,78624410157102),(1208,102814740168794),(1209,101167352135815),(1210,132503769120943),(1211,2580791),(1212,18136064257745605194104854),(1213,2596457948433337581058569231663121),(1214,1139547611231699122),(1215,1094504467595583658),(1216,3383631),(1217,1589814654229102606),(1218,940873120095347694268727517276),(1219,38689020788909101744914446),(1220,3416411),(1221,2842967),(1222,1121524407836917846),(1223,1085494517078286505),(1224,136351656714294),(1225,139104395567264),(1226,1089997560506671187),(1227,13208413754460270542886),(1228,783706608773414958),(1229,136354877939814),(1230,16309330130),(1231,842269899086741643),(1232,74962293209726508034556072),(1233,100617059377294),(1234,11677671470),(1235,16644964481),(1236,16711983288),(1237,842274297670189203),(1238,132505715417264),(1239,129206173802669),(1240,3383659),(1241,316949224232533276310196650032),(1242,136351858475181),(1243,3039547),(1244,1418697662014439474),(1245,3383667),(1246,76171219020309195453202601),(1247,76171514204273961640591561),(1248,2028404384168011861222355525255174),(1249,13873000952519625441336),(1250,1693419988129865753),(1251,3416435),(1252,14020376746725965987948),(1253,1085463729074946190),(1254,14020628948305098670140),(1255,13651153631026661179442),(1256,121509726724252),(1257,11179006164834193915946),(1258,9297996783847187251356),(1259,9150422825756194070571),(1260,12617973917),(1261,13208332681418425950255),(1262,14020102025498824900637),(1263,1085497266260017296),(1264,13023977843318680387640),(1265,38690090848697359949873208),(1266,1139543212648317098),(1267,139102985822269),(1268,153522700935649406041897353242),(1269,1139544862318485724),(1270,66526225309751),(1271,139100838338653),(1272,2974011),(1273,103915594293390),(1274,96218677321870),(1275,94904919870141509616984090),(1276,13355929156954310008879),(1277,3416427),(1278,2974007),(1279,103366375375017),(1280,139102986403949),(1281,15975159623998677336106),(1282,1139545411738575036),(1283,139104597278907),(1284,114852675792884724251983932),(1285,136905573990583),(1286,111225898334040836727767088),(1287,3449191),(1288,4722875440210979184702),(1289,113643749955257344492765209),(1290,930969599781064652067789275161),(1291,1085463728604979342),(1292,15532735037343984844888),(1293,75264635363109006095352008),(1294,1121515066820534441),(1295,282281160218219458583758716934),(1296,16616688732438838669006218255830958086),(1297,136345213673527),(1298,136352059801760),(1299,1094477526070509718),(1300,1094477526070542490),(1301,102815948423322),(1302,12349448352),(1303,1139547611231781084),(1304,85767678812187),(1305,139100771778720),(1306,1585329197147226129),(1307,1099011914909311159),(1308,4722780862418035908633),(1309,136905573990569),(1310,136901815623840),(1311,1094498968359362743),(1312,38690238458685343715016760),(1313,576511335744389152),(1314,4169378540207890579470),(1315,2434178864865468816033824912195636),(1316,562999986703908926),(1317,693282995252667918627511648273),(1318,2028466290842674116885172300431366),(1319,127007620407462),(1320,2028466291749516060052333485178886),(1321,11437814525719537401894),(1322,100063276326966),(1323,132506990739625),(1324,1508776250088030288),(1325,36574175471417936736157721),(1326,13356005721448725102666),(1327,1121528813870252208),(1328,38688873246482259215908886),(1329,134156727500883),(1330,16617195862012035674647215093927985158),(1331,1558314196654440474),(1332,38689020838453646253621274),(1333,132505111208096),(1334,8892375590805163081872),(1335,10737885233),(1336,136128068501602596246709990553058151620614),(1337,133603012305043),(1338,13023977845517972111420),(1339,136905506611347),(1340,38688873214956512337248288),(1341,132503769120937),(1342,139104060407995),(1343,38689020824942297481789462),(1344,10737918001),(1345,136904768684201),(1346,931042135440921994812029796393),(1347,95667980976161),(1348,13577380161132188991567),(1349,1121523865061089449),(1350,101166412464273),(1351,3121511),(1352,27808651554922487624187926),(1353,4722929496600915460156),(1354,38689020838453646253965344),(1355,12617777209),(1356,1089974476467519658),(1357,1121498023719174190),(1358,824254399454986286),(1359,12617908281),(1360,12617908381),(1361,91819019985034),(1362,842273196279382070),(1363,132506990731433),(1364,13318999627365622546498),(1365,1139543212648317132),(1366,9297942706013082640430),(1367,20771479616325677961960456857401491490),(1368,1020110954126849412237810663504),(1369,132503701921952),(1370,1094477525197996179),(1371,38690238436152500291895325),(1372,38689795678274732216156192),(1373,1121528813870399688),(1374,1085496718383251629),(1375,103375480398456633684475911),(1376,12987084355170120368160),(1377,1062978719844114637),(1378,1094504467595583690),(1379,139100033384605),(1380,139100771664026),(1381,13355924648406880313355),(1382,129207784259722),(1383,73146911988719982226849931),(1384,828762947153215635),(1385,930969599633468180381940777009),(1386,12618036865563303231567),(1387,3039575),(1388,70729097265498520244568235),(1389,213862662848611),(1390,693273019548548698589418889223),(1391,129205167038618),(1392,1094477526137757862),(1393,13282196222757367775281),(1394,1080994218402029740),(1395,136904768422005),(1396,13023977838920633810992),(1397,136901815623856),(1398,38690238400119305159311389),(1399,9187564044325960188108),(1400,127558852821209),(1401,12618090910408166268950),(1402,12617973809),(1403,12618090910408166268998),(1404,1139539913106481325),(1405,2028384577127457100133599765872650),(1406,4722888963654916128830),(1407,842273746773524627),(1408,9335174030109359587374),(1409,1139539913106366621),(1410,316944085375354615812661125137),(1411,1094478076094660755),(1412,38690238436152500291870737),(1413,851280396406726710),(1414,1049465169229701254),(1415,12349472913),(1416,1040428282691272873),(1417,851283146125410358),(1418,103366643761299),(1419,100063142092854),(1420,8855256889683039871030),(1421,11142585555746422120462),(1422,13651113095330338922551),(1423,98416425296010),(1424,1067449880455520398),(1425,74962293209726508034547885),(1426,114912589840528),(1427,6899906535768877908119),(1428,98416425255046),(1429,8966135548799832473746),(1430,16616688737389691836617105506075492358),(1431,1040432681274695830),(1432,788210208669253766),(1433,79172421206097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2048910,get4 s2048910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2048910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174c2e883a108b5 0x2cde1288556966b 0x155a59cc9a91109 0x250c0fa4b3b938e) (w 0x2cfe1288284967b 0x2d0619484851381 0x1b225a1c239004d 0x172c2c74b4593f6)) (q (w 0x2d260f38528968f 0x12b24e9c9d303f9 0x14d25a5c02b005a 0x36c5944b4d895e) (w 0x12925a7c29b052e 0xb9c1654b518992 0x17525a9c3090492 0x26b406745238a46))) (q (q (w 0x17402f89c0819f 0x3cc060811680bf 0x2d562398554935b 0x2d5e1fe85830d81) (w 0x1bb428c82fb0ba1 0x28ec2d6825f091e 0x15842af80bf16ae 0xe6427b4b578b06)) (q (w 0xff4360439989e2 0x2d6e096884096b3 0x1d2a5aec3450761 0xef455c4b5f877a) (w 0x11542344ab98bce 0x2d8e28a84f096c3 0x13dc16f80550705 0x6e41cc84f103ce)))) (q (q (q (w 0x2fc12f8a3b0dda 0x2d642d6848f0ac2 0x177c29940558abe 0x2d961de83ae96b3) (w 0xb7a544c5e71511 0x2d261cc84f11692 0x10f2501ca030bb5 0x1a8e2ec84490d46)) (q (w 0x6c60d885f30c5d 0x19fa317c2310eb5 0x2d9e4408011001a 0x2da611582250019) (w 0x2074008800d0f5d 0x250418487ae96d7 0x2064184880096db 0x1b2e18686ca96df))) (q (q (w 0x340a581490411 0x245c3824b718022 0x8240268aa296e7 0xf7c534404d8416) (w 0xbd418684b69547 0x4c5b54b759626 0x124c19c86c096ef 0x1bb41318b79891a)) (q (w 0x2c540264b7b85ba 0x2dc60098b7096fb 0x6cc5becb7d05bd 0x283447083ae96ff) (w 0x1632470c3c106f2 0x17545c0c5d10812 0x23862ec88e09707 0x16462b084010b21))))) (q (q (q (q (w 0x150c2a4839d0a4d 0xde41df86a2970b 0x2e26042814a970f 0x16825c5c0f9170d) (w 0x4dc5c348c39186 0xefc1bc88e8971b 0xd9c1a848e98bb2 0x2e4623d84ac971f)) (q (w 0x8225c9c47b0949 0x2be25cac1990326 0x2be617d85191702 0xfb25c0c2fb1531) (w 0x28142c64b9787fe 0x117622e85ce940b 0x226c5ccc44911d1 0x2e6e43887a310a2))) (q (q (w 0x6dc5cec51909e1 0x6cc4f982de973f 0x162e502858a9743 0x28161df83cb1095) (w 0x2e8e22384490f45 0x1d1c3c68b871031 0x42c5d2c821102a 0x4245d24ba781de)) (q (w 0x2e1c4b84ba581de 0x1a5c3da86850f5e 0x3bc5d38ba5002a 0x28d45af846c974b) (w 0x17643164b5f8bb2 0x21bc2158772974f 0x2eae5c387ee9753 0x14362ec83bf0a19)))) (q (q (q (w 0x1d9c21580f9174d 0xc2c3fa87e70f12 0x2ebe1e58a5a975b 0x1fb43f88bb18272) (w 0x2ece3fa87670e86 0x2ed6042808316d9 0x2ede5b583090985 0x20243fe88e90e89)) (q (w 0x208447487469773 0x2eee5dc8309102a 0x20725dec4490f19 0x2efe00984c30612) (w 0x150a5e0c981075d 0x64c0c14bc38a22 0x2f161058209010a 0x56a5e3c0cd0e4d))) (q (q (w 0x2f2e2fb8bc98d8a 0xeba5e6c3790759 0x20c00a4bcf86f2 0xb825e8c0850102) (w 0x1a1c2744205840a 0x1764224837908d2 0x260452683ae8d0f 0x204422a8bb897a7)) (q (w 0x1e5a5dcc78b1002 0xae40064b87970e 0x2f5e223881097ab 0x2a6a5b9cb730aad) (w 0xae415a84c3061a 0x1f8c5d5878897b3 0xb725d5c7430fce 0xc344004bdb84c6)))))) (q (q (q (q (q (w 0xc344a04bdd8fce 0x115443849419332 0x1d6a5efcba30f2a 0x230a5f0c75f0ada) (w 0x112c3944be38bb2 0x1e243fb87f50fe6 0x10842ec871c97cb 0x202c18687f08e3b)) (q (w 0x1ffc18687e497cf 0x6640ed84b697d3 0x160c2e84beb863a 0xf04038894697db) (w 0x23045794947868a 0x2fbe1a288069183 0x13e41bb8a5717cd 0x254445d85c50b46))) (q (q (w 0x4d423486b50d6e 0x17e43c585790aee 0x66418e82e305ee 0x176415d880f0342) (w 0x200c3d487fb053e 0x2fc65f48769083e 0x2fce18e81db05bd 0x2c4e15c8bd91626)) (q (w 0xbe404e8bf11021 0x2c4c15d8199063a 0xdcc27b409d9002 0x7cc24f880708f6) (w 0xcfc36283b108ee 0x293440485f50776 0x10f41b7837906f6 0x20344c089211166)))) (q (q (q (w 0xf841eb83df0d66 0x11245d3846907aa 0x40c00b878b026a 0x107c04e80ef154a) (w 0x1ea440188010ffa 0x17643b487dd0ff6 0x29343f1409d97d2 0x3ac209843d06b2)) (q (w 0x1acc30b893d1242 0x11a41f083d70d7e 0x176420f8a871522 0x3443d287e9053e) (w 0x40c0778be90ece 0x42c4cc801717ba 0x1124084809d061a 0xc340818bdd0f12))) (q (q (w 0x12453f4017813a 0xe7429387f3076a 0x66452b871d0a92 0x2a6c25b87f50342) (w 0x1fdc04584471566 0x1d9c20f80d10bb2 0x2fac5644049861a 0x2fa43f1804905f2)) (q (w 0x1f9c00b809d061a 0x1ca200bc09d061a 0x1aaa024c2a90842 0x8f45ba409d8bb2) (w 0x21e18f831b010e 0xe241bd834714c9 0x19ec522850d013a 0x1ff4217813500e2))))) (q (q (q (q (w 0x200c3c587690e8a 0x2f9c045830d0f52 0x2dd411f823d1746 0x31c10882f705f2) (w 0x1764097831f0636 0x21c5f48bdd002e 0x4dc4c34087802e 0x1d143fe8b17068a)) (q (w 0x12ac18688070f16 0x8fc0ce8be70116 0xbdc17c8b751746 0xac18f831b17d2) (w 0x4bc033802d00fe 0x7ce5ee80170bb2 0x1ff43b4841f128d 0x12ac18688070e8a))) (q (q (w 0x8f40ce8be70116 0xc6c17c8b75047e 0xc40178be9063e 0x7ce00b81f3018e) (w 0x98c23d8bef0761 0x1acc1708b491302 0xf2c404846b0386 0x1ff403888e1026e)) (q (w 0x2e8c186878b0e8a 0x3c2ec808b17d2 0x8f45f382f905ee 0xc7c108895f047e) (w 0x7cc0438bdd002e 0x5c18d8b7505f2 0x4dc1e58986810f 0x1e2c3a287fd00e2)))) (q (q (q (w 0xd45d1830d067a 0x176409581290116 0x1c43a2403597ce 0x1d0c186874483e7) (w 0x8fc11e803486b3 0x5c18f81910336 0x42c08489410206 0x2dd404382f917ba)) (q (w 0x2da200bc0170636 0xb5c10340358eee 0xdc45284087863a 0xd400b419b86f6) (w 0xdce16b831c806b 0x82c106802f025e 0xd600b8035010a 0x1bb21d0c3a10a49))) (q (q (w 0x82c107819116f2 0x6f456782e11742 0x4a217c0170216 0x23a2292c2250456) (w 0x4dc5cc46ab826e 0x6fc3bd87730e3b 0x4243b7806705c2 0x2f12394c0810e76)) (q (w 0xbd416980131622 0x149418f8729063a 0x1ddc00b80830df6 0x832394c0350ec2) (w 0x8ac18f88e18326 0x25060848ba10026 0x1ca401a842f0df5 0x5c3bb87291282))))))) (q (q (q (q (q (q (w 0x8ac05b8b7a806b 0x4bc18e82dd1742 0x149418e442f802e 0x10bc04280830df6) (w 0x5c3bb810305ee 0xd142864035806a 0xc7410082de8e53 0x40c17b842f128f)) (q (w 0x6fc566495f802e 0x11243558697130f 0x1a143da814f0f7a 0x19c042808317a2) (w 0x11ba355c95f002e 0x115420e8135077e 0x1d4c43e8879108a 0x2da40df87971672))) (q (q (w 0x8cc188895712b2 0x83410782110462 0x10bc17c80dd005e 0x7ac2ec86ab025e) (w 0x3764af8035002e 0x8945b4899d16cd 0x7fc18e442f809a 0xb5e0b6842f05ae)) (q (w 0x21c475887916d1 0x6fc27b408785ae 0xdbc043814f0d2e 0xf7c3598921087a) (w 0x107c534846907aa 0x132043c0ef026a 0x1e6c16bc1bf16d2 0x244a217c7970d0a)))) (q (q (q (w 0xb5e42b885b05ae 0x2da42468acd10f1 0x112404346ab809a 0x21a40df86aa810f) (w 0x10bc16b808712e2 0x298a043c10b0256 0x176404342d78ad6 0x3744af8035002e)) (q (w 0xde41e086d8810f 0x2da400b442f8bb2 0x1d4c5c388448d57 0x1e5c3a988650266) (w 0x257c01a82310d56 0x5c04380dd01de 0x21c1b9804c810f 0x2cc2043c01701ba))) (q (q (w 0x42c04380170256 0x2e545b8408781ba 0x123c35340dd85ea 0x60c24683738666) (w 0x2c18f81930026 0x5c5d0820d0d57 0x10ba36cc0870212 0x21e4432884509f6)) (q (w 0x25644a0875310fa 0x1b6410882310466 0x69416e81eb05f2 0x4bc05b82e1037e) (w 0x10be00b80870212 0xbe456482010639 0x250608489468db3 0xd14435898f10cd))))) (q (q (q (q (w 0x107c530897b067a 0x4cc00983bf01a2 0x21c43a7880110a6 0x1e5443288691082) (w 0x2e1442549478bb2 0x4c20f81a112f6 0x17644748845107e 0xd1c5e9495f8272)) (q (w 0x14341eb86b3067e 0x107c1df809d08d2 0x21243e4887701a2 0x2e6c5dc895f10b6) (w 0x257e05285d90272 0x29140d08b850eb1 0x1d341bc8013083e 0x257c3ab87530e96))) (q (q (w 0x2040338035128e 0xbdc17a82e30db2 0x21c08481bf1282 0x5c2178201063e) (w 0xbdc08486d917be 0x5c043842f1282 0xbd43558208928f 0x251c00b842f1282)) (q (w 0x12444046ab810e 0x1eac4ac85251672 0x2f7c355831112ae 0xb8c17b8947156a) (w 0x5c0f586d91282 0x10bc0438109006a 0xd615c831e802f 0x12658380bd0ac5)))) (q (q (q (w 0x21e2e883a10ba5 0xe8621581390cf5 0x2ca4014802f0419 0x116a217c29b052e) (w 0x102422b85258736 0x1b660db8b628d57 0x16bc2d8836d11c5 0xcc447185b28f57)) (q (w 0x163e3d5858f080e 0x822471c33507a5 0x11aa4a0c1df03c6 0x13c0e44947877a) (w 0x5545ca8957841a 0xeb24afc1990326 0xc624c7c40f128a 0x1aac2ea4a6385f2))) (q (q (w 0x13242a146ab8ba2 0x15161bc854494cb 0x26ba548c0670415 0xae45314aa586de) (w 0x2b3e28885d0956b 0xcea589c3790879 0x6b427243cf879e 0x2ca626884a4962f)) (q (w 0x2dd6252819d0419 0x175248ec91d03f5 0xe44974b798882 0x13244da4b7b8076) (w 0x9a5c3c543063e 0x17944534b99856a 0xad414b4b9b8bc2 0x1da418483a49773)))))) (q (q (q (q (q (w 0xad42d943a58612 0x4c0a48b4e978b 0xc7c0f08b690022 0x2f4e15a89a90636) (w 0x2f6620e841f0f01 0x23765ec88dd10c1 0xc7a5e9c3a517a6 0x2f4c5ecc22b0566)) (q (w 0xad446e4bd3874a 0x2fbe1bc889a97d7 0x2fc63b7841f107d 0x126a300c6010b81) (w 0x107c3bd4a8f951e 0x2fde20f877e97eb 0x2fe611283010631 0x254c11289f30631))) (q (q (w 0x237409381250536 0x2f4c1d2841717d6 0x254e0278208874b 0xe9618583a51349) (w 0x832481c1c11205 0x101c067495392a6 0x33e2d98b850b5e 0xf7c5798ad70ab1)) (q (w 0x6740cb820c934b 0x2fae26a8b8497a7 0x2f5400880130d2d 0x26aa5fdc2b910f2) (w 0x20c4cf49ab81b2 0x2ff60858194933f 0x2ffe18c81ff05bd 0x212a600c34514c1)))) (q (q (q (w 0x2124428874b12f6 0x218c4bd885c9807 0x2652602c85b0e9a 0xf542b48413068a) (w 0x300c60280d10822 0x176423486b3127a 0x105c2d988dc9807 0x1df44bd8782980b)) (q (w 0x2042603c77b0e76 0x20243a2880b12f6 0x2c346028c071806 0xdcc5b84c038bb2) (w 0x2e14601437382de 0x2dc2601c373161a 0x301e246847d02de 0x2f7c0df82d31806))) (q (q (w 0xc5417a82f90416 0x4c409d813d05c6 0x4244d5812f17fe 0xc544cf4bff8292) (w 0x300e0858bfd025e 0x6fc0c1847906e5 0xb7416f828f11fa 0xdce0c981211742)) (q (w 0xdca604c1090291 0x300c5ff83170626 0xdcc604812e86e7 0x10c42d643739806) (w 0xccc2498339091e 0x1104500853697ff 0xef44658a110dde 0x8fc11c84c29403))))) (q (q (q (q (w 0x8dc11e84c29807 0x2d1e2048b469813 0x1bb2506c5df1419 0x177432f46ed8026) (w 0x28262ef8a088cbf 0x26fa5dbcbbf176d 0x51c5a049bf8666 0x251e2f389469683)) (q (w 0x1c7a523c48b148d 0x50c0d8471f8bce 0x17e62ec85f88363 0x2e2a3d5c9a90f55) (w 0x5545f54b8b826e 0x29062ee8a40977f 0x2a12508c5e71421 0x12245574a858bc6))) (q (q (w 0x19ee2f3867a955f 0x2c221bbc48706ed 0x12240564b098bc2 0xf261e48b04815b) (w 0x11ba4bdc5e712f5 0x17943b2446f8bbe 0xe862f283a08ecb 0x122558c5e31561)) (q (w 0x178c4c2404984ba 0x2c160ac8b22930b 0xf22576c5e115d9 0xc8458043c98852) (w 0x28062f38a008643 0xd141df80710761 0x2c8e4da80269603 0x239a5bbc81d16ed)))) (q (q (q (w 0x11b2473caf70ada 0x2fae1d285d90262 0x2f5a605c5ab0a85 0x8c418e88010606) (w 0x4e409a87450f16 0x2fac232846d0ed2 0x1f741d285d90d66 0x2eda5ebc3090616)) (q (w 0x303e1128c0d8456 0xc2415e830b0fba 0x23844f98bb69823 0x1f74608831f063a) (w 0x238618482bd0616 0xcf40d081930955 0xec43ff8345100e 0x30461848bd71302))) (q (q (w 0x2022609c3df174d 0x202c57684fb135e 0xc043c58b871022 0x30445db8b0b03ce) (w 0x1ffc09c8345100e 0xec418f831d0ed2 0xdbc3ee80810e8a 0x2f5c4c08067075e)) (q (w 0x238415e830b0ffa 0x1f7415e8c0f0612 0xec2470c3090616 0x5a25c3c06f068e) (w 0x10f20b4c8070976 0x3e453484bb8336 0xe942ec88010892 0x4c449088030f52)))))))) (q (q (q (q (q (q (q (w 0x1d145c3813b0f16 0x260418488e1027a 0x11ec2014c1197ae 0x203423b8169117e) (w 0xc2c5c58af71012 0x4ec3c588b3127a 0x1adc1b084af06a6 0x6ec362803b17d6)) (q (w 0x143403585ed0c56 0x260409e8745170e 0x32c3d487fb17ae 0xe94608833f14c2) (w 0x23843b481310bb2 0xee15e8b6f0612 0x24ba0b4c39d07a5 0x44c227845303ae))) (q (q (w 0x44e07880c1022a 0xee184803b0ffd 0xe942ec80f91545 0xd86239849a822b) (w 0x1ff2201c9b50631 0x2c6201dc3090076 0xea227c2310466 0x2f4c5db462b877a)) (q (w 0x151c2a4820b03be 0x1f74227862b1016 0xed418482bd0616 0x14c418487fd0076) (w 0xee184830b0076 0x123c0f38b71096d 0xacc227c5490a8e 0xec185831f063a)))) (q (q (q (w 0xefc3f14531876a 0x19162ec86448c57 0x14c409e862b0e85 0xefc3af462b8616) (w 0xefc3c848e190a2 0x77c0e44aa38e7a 0x2f4c0ef8b709633 0x18ac093848f0416)) (q (w 0x14c41da85490a8e 0x8244a98b188a63 0x2c661598b708c57 0x12725ebc32f0a4d) (w 0x5741064beb868a 0x1b1423b4c1180ce 0x6ec0ba849f182b 0x1acc4c0893d1166))) (q (q (w 0x6ee2ec846514fe 0xc7a60bc3950705 0x8341498c19824a 0x2e2c4334c1b8076) (w 0x307644587550f32 0xccc19b848f14d9 0x6d460d807b16e2 0x1ee01d89a30416)) (q (w 0x6d619b84910e5d 0x7245b88a6d891a 0x27cc57589a09837 0x268c105815903be) (w 0x306c60fc20d02f2 0xaf410589a300f6 0xd4c01f407b8076 0xdec1ea8a510fe6))))) (q (q (q (q (w 0x29a408a8b8706e2 0x26044908bab087a 0x1e2435980f90892 0x4ec23687e70e86) (w 0x17640978131027a 0x1f943f487a5074a 0xb5c2fc403f8616 0x2f7c5438bad17ca)) (q (w 0x175c3fa82ff0fee 0xad414882e30022 0xc7c18e829f0566 0x1fac1d281250fce) (w 0x17e6185803b153a 0x12ee07c84490975 0x14c403d85f9007d 0x268c60f8b7080f7))) (q (q (w 0xc2c03d87e3108a 0x14c60d407b8076 0xaf410589a3183e 0x1fd22fcc07b0076) (w 0x2a7614f82b50b46 0x13e428f8aed0fed 0x2f9615984b6975b 0x1adc45d86bb0b45)) (q (w 0x2a1c3fa846d0d77 0xa7c15a8be503ce 0xe942ec831f063a 0x48418585310076) (w 0xc7417f8be49837 0x306c60fc13b063e 0xec185807b0bf2 0x11b45d686ba80f7)))) (q (q (q (w 0xad45f28a870fea 0xec1d285d9053e 0x14c618587890a62 0x17e624784910a85) (w 0xad435dc127063d 0x150c1c0817909b6 0xec0ee81e70412 0x2eb62fc8b7100f6)) (q (w 0x306e42883451125 0x2eb4610c1270639 0x48c14d4bad80f6 0xacc0b5831f0247) (w 0x2eb603d803b175a 0x307c03d85310d75 0x1ee1858bad0076 0x14c60bc816b1341))) (q (q (w 0x2ada26dcbd709b5 0x2c2448a4ab78bb2 0x22c4f98bd1010a 0xaf4086830714ee) (w 0x1ec01d83a50616 0x24562c1856b05c6 0x27cc04280830d09 0xc7c09d808b060e)) (q (w 0x160c48a82b514ee 0x1ec01d830b057a 0x29de0bc87aa922b 0x48e53b81230419) (w 0x65c53bc1250535 0xc7c091808b0bae 0xc2c48a82b50b5e 0xec575803b00f6)))))) (q (q (q (q (q (w 0x7744d180128247 0xfa45ec00f117a 0x1d0c01fc7e30782 0x99445e820b0fe2) (w 0x4f409081250532 0x1ec01d830b057a 0x164c59c8aeb0246 0x49c01d82b5063e)) (q (w 0x48e01d82b5063e 0x1f9c08ac4490229 0xc2c3c487f30fca 0x22f6502875884cb) (w 0x24562ec846d16be 0x1376252836709b9 0x6dc23c825b1711 0xacc26e848d1632))) (q (q (w 0x48c03d829b053a 0x8344a982090076 0x2d7e06c814a9347 0x8244a989a30052) (w 0xa5a4d1c03b041a 0x6dc58c829b163e 0x824106848d08fa 0x254c2174b1f92a6)) (q (w 0xa7405c8568885f 0x8241068b8904b6 0xec4d18b1f12a6 0x8340ee8c20963f) (w 0x2ec43a94b898412 0x21f443a88850102 0xa7c5c48b190eee 0x268c091807b0076)))) (q (q (q (w 0xaf458f87b1041a 0x1ca43ae49a38076 0x104a394c84f10c2 0x17641a284b10dfa) (w 0x2c7e2ec8c008dfb 0x2f444f94b89877a 0x1f0c37d8b711762 0x2eb6341867d0d26)) (q (w 0x20c1058053025d 0x2e8a029c31d175a 0x1ee4429830105fe 0xc0417f87a2975b) (w 0x21045b88135088e 0x2eb41a288450ede 0x245c24e846508da 0x168c558871b1166))) (q (q (w 0x2ac618e85d90962 0x2f7c60e8aa51489 0xc0417f80670102 0x21d44238b7113e6) (w 0x268c0bc816b074a 0x4d43944aa58076 0xbfc03380810f42 0x22143c08b7113e6)) (q (w 0x48c1d28aa51562 0x5ac18f829f02ba 0x2a9618e803b1346 0x1e743ac8b8b0375) (w 0xc0417f808117be 0x21ac5b8834513e6 0x21f4425888d10ba 0xc7455287cd106e))))) (q (q (q (q (w 0x14c052815d074a 0x5e418f829f0526 0x268c01d816b02ee 0xc72552c07b0246) (w 0x27e040809f03ca 0x212c00983bf0eb2 0x4a0f2c3b510fa 0xf2c422874b013e)) (q (w 0x5dc02981e5077a 0x5e40b5829f076a 0xec4d1831f0526 0x14e03d8123154a) (w 0x1d2a04fc4490e9d 0x14c09e83bd0796 0x14c09e807b117a 0x21741a281ba83cb))) (q (q (w 0x5741d28b8b0892 0x5e444688370f9a 0xf8442e41bb8076 0x21ac07c8ba70376) (w 0x1d6409883a51096 0x4ec4d1807b0f3a 0x6ee0f28053027a 0x24f420789971329)) (q (w 0x176423686b31166 0x22f608a88668527 0x4544204aa5911e 0xa4c5528345109a) (w 0x5d44374293874a 0xa4c448884f1146 0x6ec23686b3127a 0x268c0ae803b02f2)))) (q (q (q (w 0x4c42ec83a50246 0x127a149c1e500a6 0x213c1a2840f0fae 0x2e9a3ebc3a51122) (w 0x2e1c43380f90976 0x12f43e288470eaa 0x1f5c2d184870962 0xa4c539825b053e)) (q (w 0x248449e8981027a 0x1adc45d86b31166 0xec0bc81bb08da 0xe9409189a302ba) (w 0x79402981310bb2 0xebc1ba88a884b7 0x217c03586eb08e6 0x2b45398b410bee))) (q (q (w 0x14cc14f82ab03aa 0xd041a4849b0a72 0x2324258899714b6 0x20fc430874d07ba) (w 0x20b442a877110b2 0x17ec45d825b0f6e 0x1ae435b89811166 0x1764052846d0d66)) (q (w 0x5e40ae8123074a 0x4f4098803b1346 0x2960dd81e500a6 0x17cc33b83910225) (w 0x244c42f80410ade 0x20fc1a083490916 0x18f43298221055e 0x9c40a985f70c06))))))) (q (q (q (q (q (q (w 0x14cc2d181d50312 0x265c45688af0a72 0x260445985fb1176 0x1ae435b848b0c3a) (w 0x11b43b286bf0d66 0xc241d2830b0bb2 0x12c401d817702ba 0x268c0bc88588443)) (q (w 0x884430425b8076 0x4c44d1812304b6 0x2940dd81e500a6 0x228c08a886e8443) (w 0x17cc0658410822b 0x1ed40a9854f0082 0x624138876f109a 0xd141a5848b03aa))) (q (q (w 0x14cc2d188ad115e 0x265c464849b0a72 0x22cc49e85d90962 0x22ec35c85fb0d66) (w 0x17642368aa50d6e 0x5e40bb815d074a 0x48c11081150076 0x6ec0f289a30262)) (q (w 0x1b0208ac0a500a6 0x21442e782218e4a 0x11c40c484f9015a 0x168c1a183450ad6) (w 0x22bc24d85390a66 0x12c44cb88c9115a 0x12ec31242938bb2 0x21cc43382af8892)))) (q (q (q (w 0xcfc1e443098f8a 0x1d545c38309097a 0x22ec1498779108e 0x260449088b30bf6) (w 0x11b435986b90d6e 0x4c40ae83a50bb2 0x4f408a81bb03ca 0xec4d1817900a6)) (q (w 0x2bb45fc88a68527 0x11dc14784e10022 0x22cc36187d7093e 0x32c35985f3127a) (w 0x2c7c236801b14f2 0x213c3948041068a 0x221444886930f02 0x176414987d51076))) (q (q (w 0x5ac0ae8123074a 0xec4d1817902ee 0x794029813d0262 0xa4e08a854d014a) (w 0x11dc04484e1075d 0x17dc5a086c50226 0x126c29c834103aa 0x22cc2fd8349132e)) (q (w 0xab4155861d1302 0x296c35f86b30d72 0x20fc3a6846d1572 0x1edc41688550ee2) (w 0x5741d285d90082 0x2184258854d03ca 0x14c098813d022a 0xa4c12d81231346))))) (q (q (q (q (w 0x29414989130376 0x22601d89a302ee 0x22cc4cb83450f25 0x1e643c8846d0d66) (w 0x7940dd80890f42 0x48c1d285d90276 0xec4d1817902ba 0x22a029c0530262)) (q (w 0x16dc185805300f6 0x13941ee8bca8113 0x1acc35b89b11176 0xc741808be4814b) (w 0x23c08c4113863e 0x49c01f408f81da 0x1ec3f88121024a 0x14c185813d0e86))) (q (q (w 0xec04487f70226 0x71201fc30b00a6 0x14e27884ef00ae 0x2b1402b81db0389) (w 0x15543f9805792fe 0x9b42f8866708ea 0x141c2e187ef057e 0x1fa43d282bd141a)) (q (w 0x14dc27c84950616 0x1ee2ec803f0422 0x22a41c4843d0fcd 0x22426f8baa8113) (w 0x4c409d813d0dce 0x75c136831b0c3e 0x1fa43d282e30582 0x24ba044c30b053e)))) (q (q (q (w 0x45c1558113818a 0x4c409d87890ece 0x4563f087e90f4a 0x45c3b3826f0225) (w 0x1e2411e8743026e 0x45418d83030bae 0xa7c3f087e90f4a 0x45603780928227)) (q (w 0xde455f8a510871 0x1f943f187e701fa 0x1e9427e84ff0226 0x24f435f861d0fd2) (w 0x1ec044830b0fee 0x12f42cb89bb12a2 0x1ae42fd8537097e 0x2604490803f0422))) (q (q (w 0x176423286b50d66 0x2b143f94113874a 0x189421e83df06de 0x1f9c2f5878901f2) (w 0x1fdc08987ef0fca 0xc2c14f859700f6 0x254435989bb1242 0x17ec29b84f90d6a)) (q (w 0x8441d284650d72 0x1ee25f85d9007e 0xabc11e8b870e85 0x1f943f187e70bae) (w 0x1fa43d2803f0ba2 0xc442e841138616 0x260408987888247 0x15ac27c86b31242)))))) (q (q (q (q (q (w 0x22ec2d080ad0fee 0x1ae42fd85370d6e 0xfc10883a508ca 0xc2c3f087a50bb2) (w 0x44c18185d08227 0x16842b580ad0fee 0x1e9425f84bd00f6 0x1adc45d830b0fc2)) (q (w 0x1ae42fd853709f2 0xfc10883a508ca 0x30c13a407b8bb2 0x1312089c24d05ca) (w 0x6c33641bb8e72 0x314060839100ba 0x3b407580950126 0x17608981bb031e))) (q (q (w 0xdc049801b01cd 0x45c05780f50bda 0x1b4c126826f0aae 0x63404484c50376) (w 0x1e9410883a500ba 0x15ac24a87e10fd2 0x17ac3c487f30b6e 0x8dc3a181310396)) (q (w 0xc6c3b3803f096e 0x160c3d881730bae 0x22c01d84af0b5e 0xaf43fa86b10a56) (w 0xd4c218405d8616 0x2f142d7840700ba 0x14dc03d87f50d62 0x187449089bb0bf6)))) (q (q (q (w 0x1ae448b860d0c2e 0x176423286bf0d66 0xaf401f8211074a 0x176257803b0616) (w 0x175c03dcbe50635 0x22c09e823d046e 0x14ac1e587430113 0x15742e7808a812b)) (q (w 0x298427c833d0952 0x1f943b381390cf6 0x1ec414d8297018e 0x17645f282450322) (w 0x2542958211074a 0x1d0c01d803f057a 0x2de404541138616 0x22408981e103c6))) (q (q (w 0xec04a805d0882 0x14ac257830b007e 0x17429f87f080bb 0x14e202ec30b007e) (w 0x84401d85d9012a 0x44e02e830b007e 0xec1d285d91539 0x22436641bb8616)) (q (w 0x44c37c891708da 0xe942ec87f1012a 0x14fc185803f0076 0x2261858789007e) (w 0x17ac37988bb0375 0x22402e808b0226 0xfc29f830b0fe2 0x14fc01f405d8616))))) (q (q (q (q (w 0xd0c52840898616 0x1a8c53f83890696 0xf2c2248a690cf6 0xfc10883a50bb2) (w 0x1743f687e90f4a 0x1d9c09980f90616 0x2d3c06380410fca 0x8f40c887430536)) (q (w 0xfc04487e70fe2 0x10618587890076 0x12c43fa8bed04c9 0x28d435c85fb0a72) (w 0x1d0c098808b0796 0x78411b81e30636 0xe942ec8041096e 0x2243f887ed0422))) (q (q (w 0x106185803f00ba 0x22402085eb0115 0x8dc5d940418616 0x10414f82b517ca) (w 0x22402e803f0076 0x5dc0a440418616 0x8c43a5405d969e 0x10401f83cb077a)) (q (w 0x256009805c8113 0x14a2089ca190de5 0x228a0ddc4f10732 0x2cc20f2c88f0962) (w 0x2da4008824d8026 0x14e212dc2250456 0x8441d285d90226 0x19f2089c089007e)))) (q (q (q (w 0x8945b480110026 0x17644d942658456 0x22401f8211074a 0x99643a826484df) (w 0x3400880130d25 0x89415a8275910a 0x245c47a42938332 0x2e3c25642ab8df2)) (q (w 0xfc149803a855b 0x36456842938082 0xafe4428094855f 0xec15f89a90129) (w 0x10411582250526 0x26a40084095807e 0x10411582250526 0x42149c095007e))) (q (q (w 0x2541128293110a 0x25601f80410456 0x79442c88bd0f31 0x1ae42fd85390962) (w 0xfc10885d90902 0x4c404a85930112 0x111c2e7895883cb 0x1be448b84650882)) (q (w 0x21d4258853910ca 0xe9418585d9165e 0x25404482110076 0x89400884910926) (w 0xa4e020803f0456 0x9bc25886a710e9 0xccc2478293053e 0x89404a8011091a))))))))) (q (q (q (q (q (q (q (q (w 0xa4e01f80410456 0xa74252848d0dd9 0x12bc258826502f2 0x25401d829f04de) (w 0xfc020822b044a 0x4bc09d81e4857f 0x1741018a73055e 0xec15f8b2f0536)) (q (w 0x796149803f0082 0x11c42a785651099 0xa540ae83450936 0x10441ea88b30076) (w 0x31c377893d0826 0x44c2b583a503ca 0x23d43bc4113812a 0x8c408982938eaa))) (q (q (w 0xec020803f02f2 0x44e1d286f9122e 0x245c08984b10525 0x8c404a83a50df2) (w 0xec020803f02f2 0x12c443a825a8227 0x8442ec81130a72 0x5e410180950112)) (q (w 0x44e01d8041007e 0x216425882ab0a71 0x5e4089874d0ee2 0x22410883a50bb2) (w 0x104118803b012a 0x15b44314113807e 0xd14422420390be 0x1bb43dc88750826)))) (q (q (q (w 0x8940f280c7074a 0x1bbc49e80410456 0x22401f82110a72 0x9bc14f82970bb2) (w 0x226089803b012a 0x174149c48d0021 0x164c295808909ba 0x8ac11281e501b2)) (q (w 0x9bc14f803f0082 0x226089803b012a 0x8ac11288750021 0x36406d867d007e) (w 0x12c401d804103ca 0x53a044c0950112 0x22426e848d0022 0x36c112822b0226))) (q (q (w 0x2542c981e501b2 0x10401f803b0a56 0x21f45b486828077 0x21f400880130466) (w 0x22611982250456 0xfa04ac37909d1 0xee01d80410112 0x1a0a01fc3bf163d)) (q (w 0x6fc5be40418026 0x17641df88c48113 0x79617a8b708227 0x213c437817510c1) (w 0x22ec2d188911146 0x176435986b7127a 0xaae11c8b9884df 0xb72157c0b505b9))))) (q (q (q (q (w 0x144453e42bf8e32 0xc2611f89fe8583 0x1492185c42b156d 0x16421a0c5470b0e) (w 0x162c120434384b2 0x11545f143538a3e 0x2a3c2e043758856 0xe462ec84fb08e6)) (q (w 0x2214440856d1111 0x24ac2b68b66874b 0x3400880130d26 0x2c5434943c9874a) (w 0x44009814e87bb 0x522240c48d001a 0x89401344a98026 0x1e7c225886c8977))) (q (q (w 0x73e0e78afa897f 0xae4270c22b0631 0x14a6258859e8a4b 0xb8229fc5d90cdd) (w 0xa622b2c299016a 0x165e12c8ae1005e 0xbc0b886ed0531 0xf961f285e8805f)) (q (w 0x2be22ebc5d912c1 0x180e17a81b911de 0x21c5c18ae50b19 0x18f61e588c68b1b) (w 0x16c2329c5d90856 0x254a337c589080a 0x95c2b246b183c2 0x1b364a8865e8acb)))) (q (q (q (w 0xe462b684b10721 0x1b9e2c681e31705 0x1bce0dd81e309e1 0xa5a26dc4db1709) (w 0x5cc376471982f2 0x197a394c2990536 0x170a39cc5dd09d6 0x1d0e21d82d785ae)) (q (w 0x23cc46586af0e42 0x1fc61dc8bc48faf 0xcb2456c22b1621 0x8ec2d9432d868a) (w 0xae4268823b8b5e 0x22b60df88ac9167 0xa1a45ec2b90b5d 0x18042aa48c584a2))) (q (q (w 0x22f645e84808c03 0x1daa464c2b70901 0x1bea47ac03b002e 0x343bb80110026) (w 0x3434b46fb8eee 0x1a5e43c80130022 0x52a495c1b31629 0x1642497c013001a)) (q (w 0x343da49598902 0x258642280130022 0x265e42381650ff9 0x59424d8b45162d) (w 0xde44c184669347 0xec3ef498380e2 0x14f42d749b3803a 0x300a4ffc3190ba2)))))) (q (q (q (q (q (w 0x13240194a19852e 0x155437f81f494b7 0x19f423981650dff 0x286413b825114b6) (w 0x6b40a484810422 0x1ebc01d8239096e 0x52c4f2869705b6 0x4c008800d16ce)) (q (w 0x124c2c184810dda 0x29ec4ba89ff0ad6 0x2b9a4ffc3190472 0x1c0424d8555095e) (w 0x1964239816511ae 0x296c165867d0cb6 0x9dc01d81eb035a 0x154c25b4a1984a2))) (q (q (w 0x279434b8a190aa7 0x52c17c8b7705c6 0x1204376897d16ce 0x4c008800d0292) (w 0x27fc18085931672 0x286414b84c29433 0x1bb4009800d0292 0xc042c98b390022)) (q (w 0x172452b4a1993fe 0x28644ff84d50b5e 0x28662c185ae93ff 0x1d1c40a84491305) (w 0x260e410878d1032 0x29ee01d830d0ff1 0xb6c19089a316ed 0x52c27c831316e2)))) (q (q (q (w 0x14f425782b50986 0x19f423985ab0b4e 0x4c006867f0992 0x1244376897d0022) (w 0x144428f86970902 0xa12190c9ff0572 0x16ae0b28b1713fa 0x2edc5bb844f04a2)) (q (w 0x130c27c829f05f2 0x11cc29d853d056a 0x3433f84c90cfa 0x1bb44be80110026) (w 0x147c34b84810922 0x113e4ff82b90a22 0x113c29e83210639 0x2c5c4f882d08643))) (q (q (w 0x3e45b88a9b035a 0xc8422b87bd0d0a 0xb6c5db8b7704a2 0x132433e8473089e) (w 0x130c27c853d09a6 0x144434b814b056a 0x44009800d0cfe 0x120424886ed12fa)) (q (w 0xc864ff82b90a3e 0x340a581490aa5 0x124428f80130022 0x16aa227c9ff0572) (w 0x14ee128830d08e6 0x2ddc2a9c2f905b5 0x7ac019867d0a76 0x19fc0a58321089e))))) (q (q (q (q (w 0x4c006869712fa 0x130c24080110dda 0x124427c85110a3e 0x27fc15c82b5053e) (w 0xe241f88aa88643 0x15541ab818b098e 0x126c24f84e90ab2 0x11cc0d6853b03ea)) (q (w 0x193436f88d70c6e 0x9441428649138e 0x2fea227c30d02ca 0x2ddc29dc44f13ca) (w 0x19f44be8b670aa6 0x5340a586790cd2 0x130c14f85930a56 0x27fc15c8481056a))) (q (q (w 0x25f429d8b668b57 0x14ac15e825f038a 0xad4261829f0b26 0x7ac4ff82b90902) (w 0x19a617c85d08a77 0x20c443a853b103a 0x16ac00684930906 0x14ee19089ff0572)) (q (w 0x113c5fd81231785 0x2ddc12f897d16ce 0x123c41888750cd2 0x14ec00884930906) (w 0xc8414f85930a56 0xae424082b50986 0x2ffc009412393fe 0x296c4ff82b90246)))) (q (q (q (w 0xae424082b503d6 0x17e45b8412393fe 0x48c25b84c38466 0x119a091c9ff0572) (w 0x34420f8af3129e 0x150c2d382408a77 0x48c180823913fe 0x1c442641238642)) (q (w 0x16ae2f280988643 0x19e63bf85e50869 0x3434284490f79 0x1cea33fc0110026) (w 0x234a4d1c137026a 0xec59f49f18bca 0x2a3e32885da93fb 0x2a6e4048bcf0ff9))) (q (q (w 0x19f200ac0110029 0x21d40088013001a 0x2a760098b668cfb 0x260a552cb3d0bb5) (w 0x1d1c09b8815077e 0x177c39a41378f1a 0x11459649838076 0xc72554c1fb03ea)) (q (w 0xec33a4ab1827a 0x2b460dc8b9c8ceb 0xec053824f0519 0x2b9e2688a8295cb) (w 0x27f2576c3df166d 0x1c4c328859f092e 0x125e01d88cb0bb6 0x9542be86430e1d))))))) (q (q (q (q (q (q (w 0x123c2d6425584d6 0xde444546438926 0x2bee1d883af068a 0xc72596c4fb162d) (w 0xa3c1044b2f8462 0x5c40a4b3785b6 0x26ac02e4b3d8076 0x204378405d933e)) (q (w 0x26ae11b831c8de3 0x2cfe2ef83c10235 0x8322fec5fd0879 0x79c5be4b4582da) (w 0x2d9e46e85a2969f 0x1146228844d0ced 0x14d41e181d11151 0xa8c2fb41d18a72))) (q (q (w 0x41448948a9854e 0x217c1018b1c820b 0x14dc2de846a96d3 0x2de60e0820a8b7b) (w 0xab25c5c9c50ee1 0x23745084b4b9696 0x282422a8792971f 0x290a5ccc2e305ee)) (q (w 0x4d43224b9d91ba 0x2eb604289129757 0x2ca25d9c03b1195 0x8a43dc4b2982de) (w 0x105c3e54bc5845e 0x15a420083ec8f97 0x292439082d687db 0x26216bc4471196)))) (q (q (q (w 0x1d0a200c455077e 0x1ee23a1c9511312 0x255c5884bd785fe 0xfe45234c0182de) (w 0x45c2e1838d06b6 0x115423485c508d6 0xd6e0ae8208822f 0xe3618e803517ad)) (q (w 0x16f21fcc9f3060d 0x23cc1e585fb122e 0x16f62ef803b1306 0xc1c14281dd06b5) (w 0x291e18e831f053e 0x307643088dd13e1 0x26231ec8dd0c79 0x177c1e58c1f88aa))) (q (q (w 0x308e11287b89843 0xefc4944c258456 0x214c518883f0e86 0x1e4c17684550bc2) (w 0x4f409d87438e9a 0x309e1df8c1c9253 0x30a6040874d107e 0x2f5c0c982b9041a)) (q (w 0x30ae18e831f0076 0xc1c4f980810e85 0x24a418e85b71856 0x20fa3a1cc25102e) (w 0x178422a8099077e 0x4f409d874d0f26 0x214a494c8170076 0x1e4c32489250d7a))))) (q (q (q (q (w 0x16dc01d8c2b148e 0x24a440b885f04a2 0x1af63ff8c250e86 0x1af43a1c1390ee1) (w 0x1d32523c2310e9a 0x4e43a647438e86 0x2f5c0c9820d0102 0x1dc4098831d063e)) (q (w 0x27cc040874c9857 0x30ac3c983070266 0x291c18e85b70ee2 0xfaa35ec6bd0262) (w 0x309418e43eb8462 0x309e613874c948f 0x2dc05d8c29025d 0x2f5c12f822b006a))) (q (q (w 0x205c01d813b148e 0x17842004c298d7a 0x82c040883f0e9a 0x291c183822503ba) (w 0x205c2db803b1252 0x1d0a200cc290f26 0x2dc05d812f0102 0x1af4200813104be)) (q (w 0x17541c084568177 0x15ac4e144018a3e 0x24a60158b0c8d7b 0x270e01d82c51199) (w 0x167a1adc1a506b5 0x11243124c298316 0x30b61f885809857 0x4ba617c51f0f71)))) (q (q (q (w 0x3f439b4c31818e 0x27de01d89f69867 0x257a61ac5830ba5 0x30bc61bc1a11786) (w 0x15241da8c1c985f 0x173c4f5862b032e 0xc7c09888170076 0x307605d8863186e)) (q (w 0x15ac2e4834f118d 0x4c451188dd183a 0x21842f28c37063e 0x2ec43183010f72) (w 0x178c294434f8ffe 0x307611587b88a53 0x1e4c42e8449171d 0x309401d8303069e))) (q (q (w 0x214c41f80bb10c6 0x18f442e434f902e 0x288c2b58c2f0e9a 0x174c2ea8ab10262) (w 0x17941a7831d0632 0x218c61288610ffe 0x237451c434f8176 0x110418187930ee2)) (q (w 0x309a31ec8610bca 0x18f418e8ab10262 0xd3c612803b107e 0xd3e40b80bb10c6) (w 0x26231ec3cb0131 0xa3251cc03b0892 0x2c44066885902ce 0x3d407881a50bea)))))) (q (q (q (q (q (w 0x217c12889f70596 0x109422989630cee 0x249448f84170852 0x40449888d30132) (w 0xec3db8855105a 0x4f43b8874d0796 0x1e4c01a82b90262 0xb8c18083030f72)) (q (w 0x3d6091885d0bce 0x1ee40938b210ba9 0x1ffc07a831d0a4a 0x2ec431834f184a) (w 0xc043dc4453902e 0xc0460e80f49643 0x2e3e2928c2281eb 0x2ac4098863d0e99))) (q (q (w 0x179c07a8b8f063a 0x1104091885d0076 0x2ec431834f08a6 0x2c5a05dc7ff102e) (w 0x13e44e640f588e2 0x19d21a7c97f00aa 0x176c328824f15ca 0x11ec1a744538076)) (q (w 0x15c29e8032869f 0x57c142405788f6 0x27362f882a7854e 0x2882572c4770935) (w 0x69c0d5816302be 0x4ec018812e971f 0x12b45188351005a 0xc6077847b06ce)))) (q (q (q (w 0x17c417185030b89 0x3ec09d85e9063a 0x214c518844701fa 0x17843db8855105a) (w 0xd9e108803110b6 0xbb418e813b0f25 0x21641b382cf05c6 0x5740b2816302be)) (q (w 0xec0fc81fd0422 0x23740d1436796a6 0x1784098813b0f26 0x293421384648347) (w 0x91c2bb82d70752 0x23cc48b82cb0b86 0x17840808951124a 0x27321d4c4470076))) (q (q (w 0x17a41d482eb058a 0x20fc429807501f6 0x1edc42a882d0086 0x24945a985db0ca2) (w 0xea601d85e10202 0x57c53380471441 0x8440fa885302c6 0xb3c17182eb063a)) (q (w 0x20b41b383a905a2 0x23cc35787b710aa 0x250c0808951124a 0xd9e01d85e10bb6) (w 0xdbc34883e90871 0x15dc2bc84f30be2 0x3ec2e285c309f2 0xb1c1538853088e))))) (q (q (q (q (w 0x15343db88550592 0x4044a888f30d5e 0xec2f085db0ca2 0x6b442d81a7034a) (w 0x178422387d68753 0x19d4123885307d3 0x1bca348c03b0bc2 0x59442c847b00ae)) (q (w 0xc6c108819903f6 0x1ffc34882e3063a 0x218c2f085db1286 0x6b442d81a50076) (w 0x15e05d87e5102e 0xfa2348c9ed0515 0x178401d8675048e 0xb0c529831a87d3))) (q (q (w 0x7c442983e905c6 0xd9c1d4805780ae 0xec2ed86510346 0x205c05d87e50ffe) (w 0x68e43088630bc2 0x1e4c46e82ed1611 0xd9e09e813b0e9a 0x7d4466816301ad)) (q (w 0x17c4108829f0c1e 0xb8c175831d0636 0x4044928b530596 0xea601d85db1286) (w 0x1ce41f4c44710a5 0x215405783a9058e 0x176c32882a70f6e 0xea601d82510bc2)))) (q (q (q (w 0xa7c333849708e9 0xb8c173831b0be2 0x1cdc4fb81ad034e 0x155c15389c50752) (w 0x271c328871316d2 0x4042ed88cb124a 0x217c101825106ce 0x1edc42a88610346)) (q (w 0x2ec3f287ff0076 0x68e43185e1102e 0x2882173c13b1461 0x7d40c5801f03aa) (w 0x59424d849f03fa 0x2b1402a885908e2 0x17141b7856b09f2 0x111c07e82d70b86))) (q (q (w 0x1ffc3db8855105a 0x283c2ed894312a2 0x249416582471262 0x214c01d85e10202) (w 0xb5e11c87b883ab 0xea61c68367847e 0x28c42238a0910ba 0x25440ea885b10a6)) (q (w 0x75601d85e10202 0x57c02180a71381 0x7d40fc88cd02c6 0xc7418d8211053e) (w 0x75417182eb058a 0x1edc42a882d16a6 0x250c08089250ffe 0x75601d85e10bb6)))))))) (q (q (q (q (q (q (w 0x31c0fd8067025d 0x5941c6828d0422 0x216c1a788591462 0x6940d682c70592) (w 0x1ffc07782e703aa 0x19444a1810112a2 0x75601d85e10bb6 0x8dc51080690e99)) (q (w 0x7e43dc816302be 0xc6c10882b903ea 0xbac3c9813b071a 0x1cdc16782e305da) (w 0x24943db8855105a 0xec2ed89430202 0x19d413585c28593 0x1e4c1768455022e))) (q (q (w 0x186c41681310276 0x4044a888f3122e 0xb2402b803b0bc2 0xec2ed865103aa) (w 0x218c2f088170ffe 0x1f942a681a30b26 0x111c2e140578176 0xb2c0d3850a822f)) (q (w 0x10a421283c50b8a 0x290c04c8721124a 0x137c46581011842 0x178401d8855105a) (w 0x6b450141d588aa 0x7543b842c98076 0x4f409d874d0f26 0x1784164885b0262)))) (q (q (q (w 0xa340338c3083ab 0x57c4e042eb83f6 0x170c2ba82eb02c6 0x176c31b89510ca2) (w 0xea442e89830202 0x84432b82cb034e 0x111c07e80fb071a 0x215441688531462)) (q (w 0x9442f0803b0f6e 0x217c12881d501de 0x217c12885e10cea 0x1d3409c85bc83ab) (w 0xae43dc8771046e 0xc7418d885d0422 0xbb43c9813b0752 0x68c02b81d505c6))) (q (q (w 0x2ec3f287ff102e 0xec4f4405790c6 0x17d460a81608347 0x11d20b0c24f1442) (w 0x16ec29b41d58cce 0x232c38086ef0aaa 0xb22175c5df1262 0x25f442d834f848e)) (q (w 0x12bc24d847116ae 0x283c0b285830b5e 0xe3601d87ff1262 0x214a1d4cbc310b9) (w 0x30b42ac43c581fa 0x1c3c23a84258aaa 0x17c42fb86670853 0x142e23d8b56892f))))) (q (q (q (q (w 0x11ec2b086bd0949 0x17cc0d58c328aeb 0x15642b780ab07ce 0xec08089c70aaa) (w 0x4f43a643e78ce2 0x6c0b08213025e 0x1edc42a882d018e 0x1a44021806701de)) (q (w 0xec16781f503fa 0x12c41d445bb82ca 0x7ec24e8211095e 0x2f0a1d4c01b0046) (w 0x7c42e81fb0422 0x126c24f84af0962 0xa2c45486c508ee 0x6ac0d381610752))) (q (q (w 0x2154416885b0b76 0x5860b2803b0f6e 0x3bc06382e7025d 0x7f434882e780ce) (w 0x11de01d81ad059e 0x69c15183a91381 0xa9c142828d0356 0x1edc42a882d0596)) (q (w 0x5821d4c1650076 0x11dc42d83a904a2 0x24944a18651141e 0x4042ed893108a6) (w 0x2e2a0b0c03b02ca 0x22ec12385610ad6 0x11dc42d847b1262 0x194408089251286)))) (q (q (q (w 0x58442c803b0bb6 0x27b414243a98bca 0x17942ed86510752 0x293c26543a98076) (w 0x13fc2ea885d08ae 0x1b0c0ad8b1709f2 0xc0c1e285f31442 0x15d4167885b1462)) (q (w 0x91c127827b171e 0x1edc42b8855105a 0x57442c854d0076 0x2172229c15f02c6) (w 0x279427c84af0a6a 0x115e23d897f094a 0xb2c42d81a503da 0xea40ae84530592))) (q (q (w 0x27ec492816110b2 0x1bbc49888bb0202 0xea62f2803b1196 0x1552229c9ed13f9) (w 0x1b0c0a984750ae2 0x132e14f85ea88ef 0x3c40538793119a 0x114c0b184770be6)) (q (w 0xb2c15381ab034e 0x217c12889f70592 0x24944e386510752 0x20b40b081010bb6) (w 0x205c01d87b710aa 0x15c05d87e50ffe 0x2f0a0b0c8610bca 0x12bc258885d047e)))))) (q (q (q (w 0x8e45e142a78f72 0x12bc25882a710ba 0xea6558874c854f 0x2fb44be851908f9) (w 0xa1459087b9048e 0x12541c6829f0572 0x1ffc2ed865102ca 0xc0c558438d8076)) (q (w 0x84410d874d1462 0x114e14682e703f6 0xe3442f825113ee 0x176c49289430ca2) (w 0x1ffc01d81650202 0xe36091885d0bce 0x2c8427fc4d11179 0x13e45f645bb8602))) (q (q (w 0x160c23885bb162e 0xcd4392855a8b7b 0x1b7c2de86c10662 0x215c12382cb0cb6) (w 0x6b42c181230076 0x205c02b850b10b6 0x16f22adc0bb0fca 0x216c2ad897d0f0e)) (q (w 0x21742f3803b0a16 0x15c1c688590246 0x58440b80bb0fca 0x250c22986748ab7) (w 0xec2f385db0ca2 0x45384a2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,125355869667463),(8,125355869667467),(9,125355869667475),(10,68915118154680230455853072),(11,102816552321087),(14,11677450286),(18,127242025229758921382625287),(19,102816686669997),(23,8412544060559849742471),(24,73450914551726145012195355),(25,8560329705972183711912),(26,136901010202784),(29,516155),(31,255042247670909146303851315217),(32,72543961666886866184487024),(36,1099011912359174291),(38,792729753094414482),(40,129207784038539),(41,8707921672960638042284),(42,9187577560622870315190),(43,138550948839510),(46,842274297670402223),(47,16616688715103144019930474951534026758),(49,316947410474810426097557692478),(61,6936800026115655860270),(67,9335151511563211866284),(68,1058449279075877039),(69,138554572652590),(70,129758143275051),(71,3167086949730206889318536343312767618132377617),(74,13355924648408021327914),(76,576511335207518240),(77,38689426653311919024750614),(78,27808540869951695685419030),(79,79171078561808),(80,9187577559523492823249),(81,1080992019110232241),(82,2163974257066530297205737832770177852619148126386273927193),(86,2535600817311215543840439949131810),(93,102266796630102),(103,5111783787106310499644423416447148),(110,68915745429568572125208746),(111,576511335744536638),(122,13356465085861937504303),(128,27918336062),(130,6899789433930282745942),(135,1121523315976634537),(137,299612924493241328095237185553),(138,673463562802440916150167601159),(139,14020102025498824761404),(141,38690238422652148112670768),(145,16980582641),(150,562999987106463776),(155,70729023338891939286564911),(164,91819019944070),(165,94018043199622),(166,98416089710726),(167,124804368777350),(169,14905419600110310195234),(173,194621209362531),(176,1116994974383783996),(180,130306155282576),(186,103367400792108542938767439),(191,8523413684433464967302),(192,1035923583082487942),(193,1035927981128999046),(202,846779546028163211),(205,2028466291749516073564784185065478),(207,3514711),(209,18136064262251954405949466),(216,163425616307353245215308726278),(218,15772459234),(221,9298240006267967209642),(226,837765199746654346),(227,1053937981860438154),(228,1053944578930204810),(231,2028392006581302911773276692037642),(232,7464827993182616002016167583940651),(234,213862125977699),(236,18112759891526742782501742838389424141),(242,8412566580757278351528),(249,6715263404610951700495),(257,1135040155125456982),(258,6899884020519520125071),(268,13577348635934796931113),(272,134156727894237),(285,1135044011537268920),(288,1139544862318100653),(294,68915228853171165716365446),(297,3936251688831021646868733900778557884997058589),(298,36272091640008663909163026),(301,125356205269134),(303,102266796662930),(304,133053390700723),(305,133053122240658),(306,126455716896870),(308,132503768924305),(311,874060630065554597857842421816),(314,136350985945208),(321,995365891762274336),(324,1058448728716075162),(329,124806113853579),(339,9335110913736965939286),(341,1121528810917257389),(342,127008760971398),(343,846779546229465235),(351,70729097265498520043225259),(352,1139543212648267963),(356,4722848401019082522671),(363,132503030792278),(371,387342005359009807),(373,2535585960821264766730413611040816),(388,132503769112745),(389,309521584107316796121952788505),(391,100059182276637),(400,1089933785140699151),(406,3813882065134531181969828853543102339344777250),(416,626471715551056932226150563996),(417,9298276039463032807607),(420,12322888955985366491143),(422,12027664488512367419398),(423,6604510897968222003247),(425,9335169527061702738093),(426,37783101309060160976257103),(428,819750799357239312),(429,96768767647783),(432,13208386729564038815782),(435,16174686294),(437,1139544858761240749),(441,56523739179593322934091839),(442,309521584107316793922929532953),(443,2535600816102142132265419658395682),(447,262466865186225991416331452422),(448,132506990485680),(454,626472922225752190640005275695),(456,2535600816706752625042968336105510),(457,126034501605920164077453324),(460,129207784546474),(464,4464621031972453687313),(466,1135043461781430389),(468,103365904875536),(476,9298280542513307263160),(482,47282959638539),(484,9298276038909652959349),(487,8892357580805304320145),(488,824256049930616982),(492,132506722107537),(494,74960337634145321691955320),(498,963152110539021030930667094022),(499,36995687607346961306974541890120417255659078344710),(500,8389369942),(501,103365838348433),(502,133605830836370),(508,9298010295745513750670),(509,127243722573444371188432916),(510,133605831155925),(512,76473450448192904250106013),(513,1116996073896149165),(530,921139219441970303187357696050),(532,67798133153083089578344858618671038514),(535,828762948562706598),(537,7708226811946787237148528652976173),(538,4722911469006252933145),(545,1139544861915447469),(551,163354646046384696539016463816118745096239),(552,15053106169082238533698),(553,5131734390088235769064250528882726),(555,61149619857445746033951021750981148720),(558,139104597278893),(559,1661898637418561568),(567,309519165923766793322409361440),(570,194620672491619),(571,549957784193497929607120731413282958934050),(572,16242262243),(574,15705358563),(575,16242229475),(576,15235121320),(587,4125806661722910743014263376384913609589063714),(596,8412490009117648306310),(603,95669055717422),(605,102816686661805),(607,1089956880120168541),(609,132502896607400),(610,13282196222757367775272),(611,13282196226605859799080),(613,16979828793),(615,1540278906819895321),(620,1080992019110232232),(621,5111781311226231937892171847663784),(622,9150666051479267508390),(624,103366442475689),(629,25569525822),(634,13651153631026661310546),(639,9187577554025263235241),(645,9335174031210683621558),(646,26599282932372098632523790),(647,13429788193594314162220),(657,1139531665762648237),(658,136901815558313),(659,1135037413930401964),(660,13872496542763753201720),(664,614091105974070521880817033383),(669,284754017687187878264692801561),(671,12987016785231180177425),(674,38689574240771459292577806),(681,139100771729578),(685,1094476976246931516),(690,842274297670353043),(698,7626787720865035874071287012728888),(702,13724918087124272185396),(703,13724936101522781667380),(704,13724936103172250435636),(709,1117027414004564156),(710,76473708765688922161774764),(711,623997044361407791260415492263),(712,1135043461848514738),(715,1094477526137757831),(725,544986137815924768),(732,1085495067505197165),(733,76473745668179320563540054),(734,60152698875464757452593631753258098735),(747,12987052814028199165977),(749,28992077886),(756,14351864145614343323654),(757,16980050077),(758,14499438098204019736582),(759,14647012050793696149510),(760,14315123789751604543522),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,16175112368),(765,3481969),(766,227808473021303582470382632986),(767,3547451),(768,316950433269082905973854011442),(769,9335169523209788121261),(770,3350793),(772,3350799),(773,3514641),(774,3547409),(777,3318039),(778,3514649),(779,3547417),(782,3547421),(783,14647165183078376472610),(784,14794739135668052885538),(785,1801474489457229870),(786,12765561280206010277917),(787,14564352200),(788,846779546028261515),(789,8744810635517526139046),(790,38688983931451398062055450),(791,1089968428347703312),(792,3383599),(795,3481903),(797,2596428235151315378489095767769102),(798,4722875440209233969169),(800,127558852591715),(801,16711983320),(802,37782916756028488824389661),(803,3383607),(805,153521491862228812826698629134),(808,3547447),(809,299616552525078768995010813969),(815,14020088512500852293692),(817,128452353245149422426865676),(818,126034796753829742013726740),(819,3187043),(820,139104597409979),(821,3187015),(822,2028448957264014187361744988487686),(823,1139547609755197624),(825,14942313105852063088706),(826,576493741612089370),(827,15052993570294320398402),(828,8928769129908672118816),(829,4169450597799847788561),(830,126455381295206),(831,1026915284316029021),(832,3023201),(833,1080944184179867760),(834,702641815480746012),(835,2170460491344738048905030718980125),(837,1121523315976364201),(838,4722780864068645797914),(839,3514703),(841,1116972981198831736),(842,132503500464273),(843,128654404550762),(844,100949254004974105169363023),(845,13466573562360965169186),(847,12550815901),(849,27506014208585616442236954),(851,127558852821192),(852,2332704912893443004169322554933273),(853,9335115476167445512380),(855,3514715),(856,851276548451647627),(861,12349472911),(864,134156727894228),(867,819750795531894807),(869,102266258841655),(870,15385147573955359113276),(876,1085496717980590253),(877,2973999),(879,3481963),(883,76473708765688922161774769),(886,125356339462312),(888,132502896590993),(889,9298240006267967250602),(890,1058449279075868826),(891,38689574245281106435366974),(893,11544100888),(894,2454451367623817491130021256298518),(895,2353044269853599608671035514503206),(896,3449203),(904,1085489020191482032),(906,941322697039347774),(907,1777869),(908,1040432681274720431),(910,32342123337931752686624782),(911,13577366650333239771215),(913,1585388573459939408),(915,3122240455364105195389349438561857214248787978),(916,8523422683936205406358),(918,1121528814205984976),(919,129758144512204),(920,4722645739035850784794),(921,12322888959833724805194),(922,28455206974),(923,4722645738485490991130),(928,9298244509318241714380),(929,9664380961),(946,4464634540574997348384),(979,102816283967627),(981,9187577558973266985127),(983,837749804301860922),(984,1089973376754573478),(986,80273610948686),(988,11544100950),(990,80273610948698),(992,9335151511563212128460),(993,125903880405126),(995,38690238400125353480118301),(997,9187573055923462774873),(999,16617114724944771795730637837180223498),(1001,95118494507153),(1003,4929066279031579836464804787617818),(1005,138550009200764),(1016,9298280542513306992823),(1108,123617129618052973334986786),(1109,1504264403250921542),(1110,1058472918575866025),(1111,196819561537571),(1112,2974031),(1113,1135044011537260713),(1114,132503769030816),(1115,2941231),(1116,136355548889177),(1117,3449209),(1118,1121530463204958380),(1119,1094503917638443206),(1120,316947410068982056475947171862),(1121,38690090862202111517982752),(1122,93695994050526330485137430),(1123,38690090862199911957856288),(1124,1121521114201645228),(1125,27717009470),(1126,4722645736836559159318),(1127,4722911482202137542712),(1128,23690477630),(1129,576509136184262688),(1130,1715941832947073056),(1131,3481959),(1132,4722911475605067776056),(1133,1504311682318065678),(1134,2031705),(1135,1094478076094898330),(1136,138548129792081),(1137,117112015749264),(1138,4722875446807511941168),(1139,2596457950851484363689409118781496),(1140,264946977058585755721895387150),(1141,1058448728514674830),(1142,91277699689437103546294314),(1143,1094478076094898346),(1144,131951865233501),(1145,28723642430),(1146,100066296061976),(1147,91277847263391892245962766),(1148,991321),(1149,262474119589653374185372729350),(1150,1094477525801844870),(1151,14020088512500382261301),(1152,38690090731581227435180057),(1153,1062978716488294539),(1154,1085496714558021771),(1155,139104596893867),(1156,1139543212648366288),(1157,1044962122311065775),(1158,1139547611231568050),(1159,1139543212648317130),(1160,38690238436154701194428448),(1161,80273610948694),(1162,12987588770972836552736),(1163,3514721),(1164,3481935),(1165,132503500562592),(1166,12359597778953730048014),(1167,3449143),(1168,3383643),(1169,2892123),(1170,3416379),(1171,3121499),(1172,1049465169229701263),(1173,846779546028318867),(1174,1135009373028090012),(1175,1026915284517453962),(1176,28186771518),(1177,4722929496601989447742),(1178,139102986281120),(1179,7822338331537795268742),(1180,16980418780),(1181,3449175),(1182,3383639),(1183,3088727),(1184,130303873360038),(1185,3547439),(1186,2810191),(1187,1585329197416046624),(1188,103365838479520),(1189,139099966382240),(1190,1116992769119412278),(1191,2892119),(1192,3416445),(1193,96768768655499),(1194,11548112178695171801122),(1195,70729023428980979902275750),(1196,9298276039459811459240),(1197,14315123807345938333762),(1198,16980418748),(1199,1053944579802652841),(1200,11544100942),(1201,1139547611231617208),(1202,102816686686381),(1203,133606032556210),(1204,16309330098),(1205,139100771729562),(1206,103366643826827),(1207,78624410157102),(1208,102814740168794),(1209,101167352135815),(1210,132503769120943),(1211,2580791),(1212,18136064257745605194104854),(1213,309519165923766793321067053073),(1214,1139547611231699122),(1215,1094504467595583658),(1216,3383631),(1217,233104854622267),(1218,114852565094406983399596124),(1219,1058470169796796554),(1220,3416411),(1221,2842967),(1222,1121524407836917846),(1223,26599578134329822517215302),(1224,136351656714294),(1225,139104395567264),(1226,1089997560506671187),(1227,1035927975088218151),(1228,783706608773414958),(1229,136354877939814),(1230,16309330130),(1231,102816149790859),(1232,74962293209726508034556072),(1233,9663946781),(1234,34760233285634986286137366),(1235,16644964481),(1236,16711983288),(1237,103365704155281),(1238,703177750965524787600633831443),(1239,129206173802669),(1240,3383659),(1241,12483674158),(1242,136351858475181),(1243,3039547),(1244,1418697662014439474),(1245,3383667),(1246,76171219020309195453202601),(1247,9298280542513911234761),(1248,2028404384168011861222355525255174),(1249,38687876996188294187540502),(1250,1693419988129865753),(1251,3416435),(1252,14020376746725965987948),(1253,1085463729074946190),(1255,13651153631026661179442),(1256,121509726724252),(1257,153522700935622380045549748238),(1258,9297996783847187251356),(1259,9150422825756194070571),(1260,12617973917),(1261,13208332681418425950255),(1262,14020102025498824900637),(1263,1085497266260017296),(1264,13023977843318680387640),(1265,38690090848697359949873208),(1266,1139543212648317098),(1267,139102985822269),(1269,1139544862318485724),(1270,66526225309751),(1271,139100838338653),(1272,544983938792669216),(1273,103915594293390),(1274,96218677321870),(1275,11585073225236054728730),(1276,13355929156954310008879),(1277,3416427),(1278,11437499272096421175334),(1279,139104932995256),(1280,76471494575352151798169648),(1282,16106790929),(1283,139104597278907),(1284,14020088508102268911676),(1285,136905573990583),(1286,13577366650333239574576),(1287,3449191),(1288,508957341333971006),(1289,113643749955257344492765209),(1290,930969599781064652067789275161),(1291,1085463728604979342),(1292,1139547611231748280),(1293,75264635363109006095352008),(1294,1121515066820534441),(1295,282281160218219458583758716934),(1296,16616688732438838669006218255830958086),(1297,136345213673527),(1298,136352059801760),(1299,1094477526070509718),(1300,1094477526070542490),(1301,102815948423322),(1302,12349448352),(1303,1139547611231781084),(1305,139100771778720),(1306,1585329197147226129),(1307,1099011914909311159),(1308,4722776354420160725021),(1309,136905573990569),(1310,136901815623840),(1311,1094498968359362743),(1312,4612231017210124419128),(1313,576511335744389152),(1314,4169378540207890579470),(1315,103365838372950),(1316,562999986703908926),(1317,693282995252667918627511648273),(1318,2028466290842674116885172300431366),(1319,127007620407462),(1320,2028466291749516060052333485178886),(1322,100063276326966),(1323,132506990739625),(1324,1508776250088030288),(1325,75264524642109965081100456),(1326,13356005721448725102666),(1327,1121528813870252208),(1328,38688873246482259215908886),(1329,139100771778736),(1330,1121528814205984944),(1331,1558314196654440474),(1332,38689020838453646253621274),(1333,132505111208096),(1334,1925349),(1335,10737885233),(1336,136128068501602596246709990553058151620614),(1337,133603012305043),(1338,13023977845517972111420),(1339,101167352037537),(1340,38688873214956512337248288),(1341,102266795712559),(1342,139104060407995),(1343,38689020824942297481789462),(1344,10737918001),(1345,136904768684201),(1346,113652604392412726822567977),(1347,95667980976161),(1348,1657386792527921231),(1349,1121523865061089449),(1350,101166412464273),(1351,20871905342),(1352,96768768688143),(1353,4722929496600915460156),(1354,38689020838453646253965344),(1355,12617777209),(1356,1089974476467519658),(1357,100953939833753197487767566),(1358,1089996465693327474),(1359,12617908281),(1360,12617908381),(1361,85771571306524),(1362,4722645732437975711782),(1363,132506990731433),(1364,27586958531725566733702461551460960173513735553030),(1365,1139543212648317132),(1366,9297942706013082640430),(1367,2535581007851665260734022372622370),(1368,12617908369),(1369,132503701921952),(1370,1139547607473193129),(1371,37783211903933668177215517),(1372,4169450606598625550368),(1373,1121528813870399688),(1374,1085496718383251629),(1375,103375480398456633684475911),(1376,12987084355170120368160),(1377,1062978719844114637),(1379,139100033384605),(1380,139100771664026),(1381,13355924648406880313355),(1382,129207784259722),(1383,1139544862318485692),(1384,1139539913509134509),(1385,930969599633468180381940777009),(1386,12618036865563303231567),(1387,3039575),(1388,70729097265498520244568235),(1389,213862662848611),(1390,693273019548548698589418889223),(1391,129205167038618),(1392,1094477526137757862),(1393,13282196222757367775281),(1394,108211921663782136115421222),(1395,136904701575337),(1396,13023977838920633810992),(1397,136901815623856),(1398,111829918476942290041921591),(1399,9187564044325960188108),(1400,127558852821209),(1401,12618090910408166268950),(1402,12617973809),(1403,12618090910408166268998),(1404,9335169527061300076717),(1405,827014676888993628745944915982),(1406,4722888963654916128830),(1407,842273746773524627),(1408,12322888959833657434129),(1409,1139539913106366621),(1410,9150670557827942441133),(1411,1094478076094660755),(1413,851280396406726710),(1414,1049465169229701254),(1415,12349472913),(1416,1040428282691272873),(1417,12765628834750780792858),(1418,103366643761299),(1419,13355929156955920621615),(1420,8412548564159745613996),(1421,11142585555746422120462),(1422,13651113095330338922551),(1423,255042247670913658701652164630),(1425,1116995524140335277),(1426,114912589840528),(1427,6899906535768877908119),(1428,1121523315976298665),(1429,8966135548799832473746),(1430,109412398870107956040917039),(1431,103365838373009),(1432,788210208669253766),(1433,79172421206097),(1434,1139544860371943580),(1435,56826413437437686773571754),(1436,15369437304),(1437,1878064824006098994),(1438,100066296184895),(1439,37783101309046415067316241),(1440,29922832695026112912244742),(1441,132503702012077),(1442,792729753027199111),(1443,134706416558269),(1444,76171182131347188388020378),(1445,127008760971407),(1446,13577853047339735679024),(1447,8744598960837414461610),(1448,1121528813870399654),(1449,11585118260682304167978),(1450,13651113095330943262770),(1451,9335174031210683580598),(1452,13577366650333306880080),(1453,562998337167933472),(1454,12322888959833724805134),(1455,824252750187544710),(1456,12987084357369210339357),(1457,1085496717980573866),(1458,1504264403250921486),(1459,13873068506514035900472),(1461,837764099966386234),(1462,6863008530825745580095),(1463,102266795933759),(1464,1026917483809177768),(1465,1589834447854387250),(1466,8523413671788208767118),(1467,102266125484090),(1468,1058442681200525451),(1469,16617053857904990317674203731435069449),(1470,846779546095444138),(1471,846779546095444141),(1472,9335142475223409205418),(1473,1139547061408858300),(1474,9298244509318241452204),(1475,12322816898391328563207),(1476,279805581965369832403850493974),(1478,32342123337931752686698513),(1479,2028404386284037923464322595741730),(1480,1094503917571063974),(1481,1094503917638443174),(1482,101716571013289),(1483,14832787602),(1484,114854926574891491186794582),(1485,16913465473),(1486,1116963082506584096),(1487,1139539913509036205),(1488,842269349196808334),(1489,138548934844507),(1490,579403092211662194058413424672),(1491,27506309392519592814026778),(1492,16643735641),(1493,37782916756028488824365081),(1494,788210208736362582),(1495,36574175471404740985954321),(1496,4464621029224211488785),(1497,27717009467),(1498,6863008546769201127487),(1499,837769597793140799),(1500,136901480038566),(1501,4746544415960542909805972800405518),(1502,837755298839748666),(1503,9298280541963685331113),(1504,1860030631871332366),(1505,1139543212648366256),(1506,132503030849622),(1507,25577393810342749760629556947743772732714110763015),(1508,224308023312483),(1509,282281160255261575416230772770),(1510,12322906976431257542726),(1511,12322906976431257542670),(1512,96217066496016),(1513,128104850071694),(1514,1121521663957368967),(1515,103915124400214),(1516,100617059377312),(1517,8929070911221920907410),(1518,100067235807295),(1519,16912711773),(1520,9298248963432396005392),(1521,36574286102347181608861728),(1522,833266548055834670),(1523,1080963977804906559),(1524,100067235774527),(1525,13208337187767973437478),(1526,1139547611231781052),(1527,9298212923638247186507),(1528,729166),(1529,846779545893994650),(1530,128649974718551),(1531,133048558100567),(1532,139100570378413),(1533,1121524962492252266),(1534,103366643802251),(1535,2040037),(1536,70730683680984159992774825),(1537,132503366410294),(1538,15570763865),(1539,8634098640380251963559),(1540,100067437584438),(1541,9187564045974489211056),(1542,6863008547870659149887),(1543,837769598128742463),(1544,96768767614991),(1545,284753715345052500817749450778),(1547,14027415690),(1548,12349472919),(1549,1135033558256771143),(1550,97318524518486),(1551,4722929476807692648477),(1554,11879702614),(1556,113643749955257342412333097),(1557,1558295504352665629),(1560,87971266150423),(1562,1139547611231649980),(1563,76473450259040070633119913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2048910 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14640e884af1179 0x16ec2f985d10dd2 0x15542ac856b015e 0x16dc3db882d08e2) (w 0x216c091885d0bce 0x129427c8b4c8b77 0x58c0f685bb09e2 0x6940d5845302ba)) (q (w 0x271c377885b0596 0x232c1648675124a 0x156c42f82510202 0x205c01d838d10b2) (w 0x179c05d87e50ffe 0x15c0b0812310ba 0x74c0d381f482c3 0x17945b342c98076))) (q (q (w 0x1a4111438d90c2 0x12e430f8a210c7e 0xa2c00d838d0962 0xec3db8855105a) (w 0x2a7c124886102ca 0xb0c0fe81f50422 0xb2445d82e30076 0xa9c572422382ca)) (q (w 0x7f2153c54d09be 0x6b41c6c73705ce 0x22a436282a710b6 0xb241118285051a) (w 0x24c44a18651141e 0x215443085e50bb6 0x88e0b2803b0f6e 0x12bc50c82b90f71)))) (q (q (q (w 0x2d5c28c84710936 0x114e05f825e854f 0x11f425cc97d0abe 0x179c4988a0f054e) (w 0x48c2c18bed10ba 0x15c40b803b0446 0x59424a816105c6 0x88e05d87e50ffe)) (q (w 0xec2ed89430719 0x194451189fc854f 0xec43085e50bb6 0x1b94335834c871b) (w 0x14e40e883bd078e 0xac20e8c5e7093a 0x188455486550192 0x7ec00d81d1096a))) (q (q (w 0x6b457a826d02ca 0x27f4146829f054e 0x194450786ef0592 0x176c49888cb1286) (w 0x164c091885d0bce 0x88c42f8251071a 0x1edc42a882d02ca 0x1f943ff88170076)) (q (w 0xb8c02b85b70176 0x11c21f41d182c2 0x167c0c58a2110a6 0x15842b4856b07aa) (w 0x1edc42a882d08f6 0x24c445d88f30d5e 0xa2c00d81f5048e 0x1f940fe87ff0ca2))))) (q (q (q (q (w 0xec2ed89430176 0x15ac6144223902e 0x13e402385d11442 0x35a1a6cb1709d2) (w 0x15ac30983c7938a 0x11c40ad85610d86 0x6c111885b069a 0x7d41088a9f0516)) (q (w 0x93c16282c303fa 0x1edc42a882d048e 0x194408089fb05c6 0x250c16489311176) (w 0xec43085e50bb6 0x74442c838d10be 0x1ffc05d87e502c2 0xa12111c057102e))) (q (q (w 0x19443ff82231446 0xec43085e50bb6 0x11c50f4223902e 0x75c47b84e7162e) (w 0x2b4a162c03b03a6 0x174428788f70ad6 0x13a427c8389008e 0x199c375815b162e)) (q (w 0xb1451085f10bee 0xb0c13d857510b6 0x20b41238249049e 0x16dc01d87b710aa) (w 0x58c0ae885905c6 0x143a023c54d02be 0x15ac375859f0a5e 0xe2402585d10bea)))) (q (q (q (w 0x16dc58b84e909f2 0x23dc16285f51792 0x20b414382e7014e 0xb8c1e2803b0f6e) (w 0x198407882f282b7 0x216c4f6815a8493 0x27ec42c87370062 0x176c32889430202)) (q (w 0x153401d89311176 0x7b422b885a8063 0x11c01881a5035a 0x250c08089fb10b2) (w 0x1bbc49888bb0bb6 0x58c0ae803b1196 0x17dc13989c48063 0xf9c23a86c501ae))) (q (q (w 0x7e40e984770c26 0x215441682e7014e 0x250c08089c70f6e 0x1cdc49888bb0bb6) (w 0x11e2f2803b04a2 0x137c02389ed1385 0x179401d82510e6e 0x17c413983c6808f)) (q (w 0x1c2f481d30c22 0x231417380a711ee 0x250c3db8855105a 0x24c445d85db0ca2) (w 0xf144f6803b0bca 0x179439b804710b6 0x11e42f82510076 0x155c36285710bed)))))) (q (q (q (q (q (w 0x11dc1f380ab08ea 0x29e01d8101138e 0x17cc0538a231199 0x6b40d581a708ee) (w 0xc442f8251008e 0x271c111816302be 0x20b443085e50202 0x205c01d87b710aa)) (q (w 0x15c05d87e50ffe 0x216a018c1d102c2 0x217c285897d0b7a 0x11e3ff824704a2) (w 0x160c42d85bd0971 0x2ec3f288170a16 0x74442c803100ae 0x35e3628428814f))) (q (q (w 0xef41e5801b00f1 0x6240c681fb0a72 0x6ac06b86090bee 0xa3413682a7035a) (w 0x1edc42a82c9050a 0x19444a18101138e 0xec46586ef0bb6 0x86c1d440798bce)) (q (w 0xb9c0fc80d78422 0x17ac3c9415b8076 0x1edc42a85f705d2 0x14d41ae84c48313) (w 0x6360e981d70a6e 0x63431082491681 0x1b5c3878425078a 0x270c14f826d0312)))) (q (q (q (w 0x1edc42a873702b6 0x164c17185b70ffe 0x250c4e3812310ba 0x11c46586ef0bb6) (w 0x216401d810113f6 0x9b405588c482b7 0x155c23a86c50bea 0x69c24b82730aaa)) (q (w 0x57c0ad81ad0356 0x29c42f807902c6 0x27ec4e38651008e 0x215441681010bb6) (w 0x1ffc40b803b0f6e 0x164c42c81610b6e 0x179c05d87e503a2 0x15c018812310ba))) (q (q (w 0x11e28885468063 0x13ca02bc47b0559 0x2bba03cc1db03c6 0x29e2a385490a42) (w 0xa6a05dc3cd079d 0x8bc61b415b9636 0x58e239855882c3 0x28a0c4c9030705)) (q (w 0x28e4b18a1906da 0x143a046c08d0879 0x7744bf418d8d36 0x7461b284308357) (w 0x13a20e9c4b111c9 0x27e20ebc10113f6 0x33c2a141ed86f2 0x2f5c4d587b8819f))))) (q (q (q (q (w 0x2f5a111c0310566 0x88c18d831f047a 0x92609688008447 0x1bb2127c1b31709) (w 0x52414e42738366 0x1bb4009800d0022 0x10741df884e84f7 0xb7a153c46908d6)) (q (w 0xb160f382c383be 0x276a164c51b09e5 0x135406742e7868a 0x2e8c22a879485d3) (w 0x79c0f08a6485e7 0x106c1dd8a60869b 0x10743ae4383867e 0x2b02153c2a708d2))) (q (q (w 0x2b021c6c7a11546 0xe3422a88a711c2 0x8fc17442a7854e 0x1d2c1de875885d3) (w 0x76c515438d940a 0x94c29f4027804e 0x134425543a988aa 0xf1e1df8840878b)) (q (w 0xf36234846d088e 0x2fc21e7c4470131 0xf9e04c8a43077e 0x16bc202836d0861) (w 0x135c19d44298b62 0x115e2238a92887f 0x2042113c2270415 0x6e45b142498492)))) (q (q (q (w 0x234c1df874e88eb 0x83223bcb5b025a 0x24ba1e8c16b07a2 0x64401944b98022) (w 0x146e4ce88808a1f 0x2a7215fc2bf05b5 0xbec16145219102 0x233c4f78a428587)) (q (w 0x440a482968a6b 0xb0c5c1455b801a 0x257416e86ed04b2 0xce422d89388587) (w 0xbec1614571866e 0x1a04544457582aa 0x2ba44a3459f928e 0x111c3a745bb877a))) (q (q (w 0x12e417045bd8ebe 0x110423546098dda 0x59448e8b5c8c1f 0x184e4c08b008c23) (w 0x1ec230dc2470ce9 0x121c2ce461f82e6 0x102c233463f8916 0x1a3c48b8c2b0762)) (q (w 0x112431986391312 0x195e0d281fc8cab 0x9642cb814f07d9 0x1986224879e8b2f) (w 0x52082c1070209 0x182200ac00d0026 0x1164291410785f6 0x65c3d84459860a))))))) (q (q (q (q (q (q (w 0x156a291c5b312c6 0x275c44c455b8dda 0x6840c984a48c13 0x181e2f686068ccf) (w 0x3fe2f7861901fd 0x2c0444845ef815e 0x11f40be814e8c33 0xb744b6810907da)) (q (w 0x2faa0a7c259144e 0x13ec425466b82ca 0x120456646719092 0x1a12340c4b90022) (w 0x1a16008800d0026 0x102348c30516ed 0x1562020c011001a 0x110a34dc25107be))) (q (q (w 0x79c5c246bd8ad6 0x111c43446c38a86 0x77402946c59136 0x114c2b046d789e2) (w 0x11ec39746e58abe 0x1bae1db8a508dd3 0x1d41db83bb14a1 0xecc1d6843900e6)) (q (w 0xac64aa82b08e4b 0x1ce636083310d4d 0x12e23c3c1e70a85 0x23de0ce88bd83b6) (w 0xd4a481c16506c1 0xbd425c491d8602 0x2dda497c2dd05c2 0x48c44c4955847a)))) (q (q (q (w 0xfb24cec89b112a 0x233a4e1c6ed0026 0x1c43aa49cd883a 0x222c580875693af) (w 0x207c580874693b7 0x27b611c848093d3 0x27324f7c3010901 0x14e43ac49cd8ad6)) (q (w 0x27e618082748a73 0x1a5c2c8834f16ed 0x1784450434f85c6 0x12041a74a038bce) (w 0x6b444a434f85fe 0xf4c3a04a059046 0x1d061998337091e 0x25624e1c4811385))) (q (q (w 0x4c2ad49598dda 0x183e30785d48ab7 0x274a50fc1910535 0x124436b49d3835a) (w 0x12e2513c6810902 0x120436b81bb0922 0x1a0424880529463 0x6d425c4a538902)) (q (w 0x251a0dac481159a 0x273413a4a9388aa 0xbfc51849cd810e 0x2a7e17a89aa9463) (w 0xc62554c3010ab5 0x10a42e94ac18472 0x4400687bc958b 0x28643d847bd8026))))) (q (q (q (q (w 0x2a9a569c17309a2 0x21f40204ae58a22 0x1dbc215884e8083 0x2bbe14f853495d3) (w 0x26aa57ac3bd11a5 0x21943de49ab827e 0x147c11c89de8f7b 0x116618184591356)) (q (w 0x183a4efc42b104d 0x1164307c1e3071a 0x10ac39d4b098606 0x11ac57483bf0eba) (w 0x1b9c18e4b1788d2 0x180c0948121029e 0xd042ea41298586 0x147c120823906a6))) (q (q (w 0x8dc558414f8602 0x494108815a8483 0xc720adc31b0632 0xc04120813b1612) (w 0x53c1c6846c8683 0x183c575435391ba 0xd041a982b513fe 0x9d21a0c3010482)) (q (w 0x48c2ad830315de 0x112402089390d0a 0x11b423483bd0882 0x1bec3de87b9083e) (w 0xd021a9c8d10682 0xd061a9896111a2 0x162c46388ef104d 0x78c0ed85d10ad6)))) (q (q (q (w 0x4ec22c831d071a 0xd4e18082410076 0x2ef409b86bd17c5 0x4a401d8819104e) (w 0xad446e8353029e 0x4a61808241053e 0x116c09b83970591 0x205c3b58409083e)) (q (w 0x76c01385d50ba2 0xc6c18c812103c6 0xc0412081290bd6 0x12e42a941298076) (w 0xbe40a7c95d0dda 0xec0948b770593 0xc640928a1e8253 0x2a321a9c2b30636))) (q (q (w 0x11241f34397827a 0xf9e42087910e96 0x11b41df809f1545 0x17ac1f388d1162e) (w 0x27e1a082b3072e 0x27c4ff838d11a5 0x27e1a082b3072e 0x27c20b852311b9)) (q (w 0xd04159835305f2 0xd0623d87b0813f 0xd1440f8173095a 0x107c09b850d067a) (w 0x205440b876b00e2 0x17ac1cb82f90e8e 0xec09482b306a6 0x1c8c49a409f813e)))))) (q (q (q (q (q (w 0x52094c245071a 0x1bec09c80158ea6 0x2374468812908b2 0xc0c18e81eb056a) (w 0x294c4e641298262 0x4a411b82430446 0xc7415a829f03d6 0x4a604f81310606)) (q (w 0x4a4161c1030585 0x1cf2094c2b50606 0xf9e4d187610272 0x116637d81350d09) (w 0x1164301c3010481 0x4a4307c57107ce 0x15c45544129813e 0x4a435ec5eb0636))) (q (q (w 0xf9a094c09f0262 0xacc2f58723872e 0x26ac09c87469347 0xc0c1618b770ed6) (w 0x268c30782b51346 0x268c094803b0d7a 0x1f6a04fc09f0262 0xefc2de84471356)) (q (w 0x4a6468846d08d2 0xb0e3c1842b114d 0x1daa307cbdf1485 0x26ac3a746bd93be) (w 0x115442848d18f7a 0x111c47049a38f22 0x156a4e6c46d08d2 0xb0a4efc9a90472)))) (q (q (q (w 0x218a161cb17088e 0x1024ffc783083e 0x273250fc2370486 0x2a4c3be42c38586) (w 0x2f7c4a349cd8ec2 0x27fc4e6841f10ba 0x8f409f8034939b 0x8f409f831e951b)) (q (w 0x67457087f09527 0xba23f8c2b30322 0x2aa6159815702aa 0x11ac57483bd1171) (w 0xbfc2ad48b988d2 0x4ec15a89a90636 0x289c3a0855a95df 0xc7c17b82ff143e))) (q (q (w 0x2c26295813b0636 0x210417f83bf11a1 0x234646e88d30f7a 0x21443ed82ff0251) (w 0x4a44b04b1b91ba 0x4a646e831d0472 0x170c513834f0791 0x254409482e305fe)) (q (w 0x2c6c22384690d6a 0x7ac46e813b11a2 0x1f6c50f84768253 0x4a417b8ab3063a) (w 0x14ac09d8aef11ba 0xd3e159891a8253 0x11ba094c13b0252 0x25841de8697088e))))) (q (q (q (q (w 0x28c410887db0f7a 0xc7c17b82ff0082 0x2c6a237c13b0636 0x2bbc46e88d1025a) (w 0x67460288d288ef 0xacc1cb831f071a 0x4a609d812908ee 0xc7c2a3813d07a5)) (q (w 0x10c419a830703c2 0x13e450585af06da 0xad42e185c50ad6 0x4a4307447785c6) (w 0x246e20f877891a3 0x277c57584eb08ed 0x4a45ef88d113fe 0xaac2ad49df856a))) (q (q (w 0x2e7415a89a913be 0xfb2155c12917be 0x9642cb89650526 0x48416e429394e6) (w 0x2104038874e8b2f 0x1c41c6853893bf 0x2bac0ad813d0422 0x25442e182e30636)) (q (w 0x1ae435a89430bf6 0x12bc4e6856b0d7e 0x30145f889ff1416 0x4a45ef88d1082e) (w 0x1ca20adc2b50556 0xaae0928121004e 0x2e7229cc2f50ab5 0x56e0948bdf02b6)))) (q (q (q (w 0xa6c14c82590b1d 0x1fc401a81250556 0x234615981571552 0x5541a98307173a) (w 0x4a60948bdf02b6 0x4c415a8aef1259 0x111c508415b8252 0x1ef43ed89610082)) (q (w 0x1e424e6cb09125b 0xc1a50fc76f026a 0xc6c18f81e1139a 0x56c46e81290262) (w 0x256454e49cd83d6 0x9d43a089599482 0x90c11c8a530fb6 0x1e0a513c1eb11ba))) (q (q (w 0x16f409c8773088e 0x294e1c680df1463 0x289c496824111ba 0x289e46e8131063a) (w 0x9d254eca410a41 0x151a4acc7db12b2 0xbfc0f38bdf0e2a 0x289c46e85f912b2)) (q (w 0x1df409a879c8e2b 0x2aa650f8a1112b3 0x1c5449682ff17be 0x273414f8a270622) (w 0x56e094815b11ba 0xad44d485390635 0x9d41a18a9c8a73 0x1c5614f87db0902)))))))) (q (q (q (q (q (q (q (w 0x76c1f3810305bd 0xc6c18e87150482 0x4d43cb47158262 0xbd422cc4590df6) (w 0x237438a892d85ee 0x4a4098815b0a72 0xe3460280de82b7 0xc7c518823f033a)) (q (w 0x4c40ad82b3072e 0x4c3d741298252 0x69402d805900f2 0xebc0fb809106de) (w 0x5740be83bf00e2 0xa6c09b874713d2 0x48402cc13d0422 0xc6c5758125024e))) (q (q (w 0x205457782b51352 0x16e40b876b083e 0x1b5c26c84a10681 0x282c2d7882106da) (w 0x208c2b584f909f6 0xb8c23b8ab71756 0x18344c0895100b6 0x1afc35986b51286)) (q (w 0x205c3c6841f08d2 0xec0f588290ed6 0x4a45778bdf056a 0x9c017818080b7) (w 0x49409082ab0536 0x56e15a89a90a72 0x1dac3c6813500b5 0xec0f58aef02b6)))) (q (q (q (w 0x4ec02c405b8252 0xc6409281270242 0x205c40a881d0636 0x56e584846e80b3) (w 0x4dc4f4847b0dad 0x2dac0f0831f027a 0x13e44128a7302b6 0x16417185c50cbe)) (q (w 0x250c40b881511ba 0x1acc4c086bf0c1a 0x111c2eb86b512a2 0x7ac3b588191052) (w 0x16c094803b104e 0x23a423d882080b3 0x1d1c4f480710e72 0xec40c8817102a))) (q (q (w 0x150c1bb8822826f 0x8dc17181e70b8a 0x12bc41281370482 0x15ac2b685770af2) (w 0xa7c50985a316ee 0x26044a888bb00b2 0x175c35986b50d6e 0x205c40c8827088e)) (q (w 0x20a43b587ad1026 0x4a402d88dd0076 0x1244397874080b3 0x9143768481066e) (w 0x48409e8299004e 0x4de18d8319024a 0x111c5f183430791 0x1ef43ed82750902))))) (q (q (q (q (w 0x40c5f9415b853e 0x2bdc451417d8276 0xcf42d1886f10c2 0x268423c84ad095e) (w 0x2b7c14782590a86 0x8e409082dd058a 0x6060ac829f1566 0x10f442089df075d)) (q (w 0x2104609884c83ef 0x21b2162c83f0f22 0x21c43dd886b04a6 0x216a129c86f0f2a) (w 0xb14129837913b6 0x11e426e826f090e 0x7dc192836f00f2 0xb6c16f828f01de))) (q (q (w 0x56c14f81db11de 0x1acc490898117be 0x20bc12941f7871a 0x212c5d8884684a7) (w 0xb163b7884f0e96 0xd063ae861910c1 0x2f84101807115f5 0x94c162834117c6)) (q (w 0x11e426e826f090e 0xb7456f828f04b2 0xe340fb831d0242 0x260449e88bb0302) (w 0x2f7c23486b30d6e 0xa7c0ad824102fa 0x7ac02d88dd026e 0x14820c0c0590252)))) (q (q (q (w 0x175c14986b50d9a 0x1bec13a815b17be 0xb8c17a82f70fb6 0x16c46e80590302) (w 0x26ac5bb40598252 0x16c17f8b7680b7 0x4d409c878d0e8e 0x1fc49b405b8ed6)) (q (w 0xcdc19c8753009e 0x95c376812f0666 0x40c34f82df0522 0x4c437d84590272) (w 0x9040be83e6809f 0x16c4968137009e 0x4a401d81eb00b2 0xd14255881e809f))) (q (q (w 0x14340c8819d067a 0x4ec09c8071063e 0x205c1838747083e 0x55401d876b102a) (w 0x214460d872480b3 0x1f64443887110c6 0x13dc27c836f0b8a 0x171202dcb850a86)) (q (w 0x275a03fc8510ce2 0x4de4ed8afb0d32 0x218c42e8b9910b5 0xd0431f8253026e) (w 0x16c1c681bb00fe 0x65c169825908fe 0x494155829b0532 0xb8c0ab8155062a)))))) (q (q (q (q (q (w 0x254435989211302 0x11a435b88bb0d6a 0xf9c46888dd17be 0xe5c1a9805905ee) (w 0x16e094804f0566 0x218c43082030b85 0x6ec58f807e826f 0xcf4255847f132a)) (q (w 0xb4c09b809d14c2 0xa6c14b8ae1018e 0x8fc0c8819d071a 0x1ad44a8805b063e) (w 0x23745ef83e708d2 0xb8c02c88d105ee 0x5541598353072e 0x13e04f8129009e))) (q (q (w 0x16611b82390719 0x1ef202dcb390dd9 0x4fc134409f85fe 0x56e376897c8253) (w 0x258c1fe84d70861 0x144402941819432 0x94e30f847e83ef 0xf32111c13f0445)) (q (w 0xb0c2de88711752 0x11f42c8426f962e 0x4fe09f87d28527 0xaae42683bf0eb5) (w 0xb0e41481ad1135 0xd0635983bf1781 0x12a21a1c3011581 0x21a1e6c011001a)))) (q (q (q (w 0xc04221436b86d6 0x110e2c187aa87fb 0xc0428c858b07f9 0x11de5de881888df) (w 0x8fc254c4cd1709 0x78c12244d782aa 0x14e627d893289b3 0x1a122ebc19d0949)) (q (w 0x184c35946198f2e 0x1df420f885c8c27 0x197e5fa885a8c3f 0x1a163b5841f102d) (w 0x1b363b0841f0f25 0x290a38ac41f0ee5 0x1e1c18e47259552 0xbfc45a47398472))) (q (q (w 0x149e293854a8e83 0x152e3ae8071109d 0x1a42190c3210eb5 0xec166469185fa) (w 0xb3e01d82ce859b 0xb2a168c03b05a1 0xec31142cb8076 0xbce2db82f28c47)) (q (w 0x24720bec2ff02f9 0x2dc15747878246 0x1ebe2f089dc855f 0x73a3ddc5f91341) (w 0x4d41ba41cf8286 0x44e09c811286eb 0x194a2fec03b0bf9 0x5145c746538272))))) (q (q (q (q (w 0x148e15b85228fa7 0x63245ac2b715a5 0xec39b418d8912 0x1cde2f288c68913) (w 0x29a463c1451441 0x178422b40a782b2 0x1cc601d873088af 0x163a474c03b1749)) (q (w 0x564200458f9352 0xba609182e88803 0x157a067c5f9019d 0xec462491d88f6) (w 0x45e2f08116918b 0x239a2ddc5e70b75 0x177c08d48e78bba 0x100618284008237))) (q (q (w 0x1842174c15705d1 0xefc1d74611861a 0x4660618118925b 0x2d7a198c33111c5) (w 0x2bdc41648e381b6 0x1cf249bc3231072 0x12e24b1c74f0892 0x3e431649a183be)) (q (w 0x1d1c09c876a8c5b 0x27360ed81c69357 0x9024ebc5ff0599 0x3e43d149db85ea) (w 0x2064225878c93bb 0x27a617a852093bf 0x4400981491771 0x164c3f8805b001a)))) (q (q (q (w 0x1fc60f082b51352 0x104c579834510cd 0x23fc2428bca9417 0x86627d8b2d0432) (w 0x4400981490559 0x76c0a74485801a 0x53e17c88ef063a 0x532477c13b060d)) (q (w 0x5e426e48ff84ae 0x10b62168aae9443 0x289e4d982f5096d 0x1ea26dc4db0f75) (w 0x1ee1a784c3144e 0x1802261c2ff1291 0x16f2300c56d08e6 0x89418c49498796))) (q (q (w 0x1bb42b04a2785fe 0xff42e884810922 0x255e4ab8208953b 0x2aa63dc841d04e9) (w 0x2c4a55bc44910dd 0x3e422489471246 0x1b9c159814e9247 0x53e17c831d0636)) (q (w 0x1b9e14b81ff05b5 0x1f0c560c1b30971 0x95c14789530412 0x2b4e37686e68f87) (w 0x45a577c07d16f1 0x52a08bc44711aa 0x235616f82dd04ae 0x2bde08581090d05))))))) (q (q (q (q (q (q (w 0xb8257dc449128d 0x1a4a584c1bf04ae 0x2132349c1090216 0xf7c0b14b17868a) (w 0x104c58b888e82c7 0x5ac1044b1795e6 0x2c12590c22f1637 0x7740fb4b058a2a)) (q (w 0x65446a41f793ca 0xf1e1e3874e832b 0x83410781991581 0x2cb60de82e091ab) (w 0x2f1a4dbc9b713ed 0x2ab43f940018002 0x2d360c9831e955b 0x2dea5adc0c301d1))) (q (q (w 0x2d7e07480eb0186 0x13242528191177d 0x92c4e04a5b94b6 0x2da64af82ba96cf) (w 0x2dae246849109dd 0x21c25bcc6431109 0x2dee44d88511626 0x28224eec9dd10e1)) (q (w 0x4e43bd4a819502 0xbb42fe4b8b8eae 0x28222fec37901f2 0x1c842738b13058e) (w 0x23cc46586df0d5e 0x13ec2ef803b1306 0x2a0450642c786f2 0xec30d87d69307)))) (q (q (q (w 0xd061a0846a8c37 0xd2540c3bf00e2 0xe6c3884b8f847e 0x1c465d48a428737) (w 0x186e17680f90c35 0x2c4a50dc6431435 0xd2493ca09124e 0xd250ec2b9143a)) (q (w 0xef44354b9d8456 0x123c0194ba39082 0xe025d2c48d02ae 0xcbc4e84ba98a22) (w 0x275e4eb86be93a3 0x9d25dec5e5109d 0x2f1e11c8bc18bca 0x17943044bc9847e))) (q (q (w 0x2f5e2f2886e9797 0x16fa5f0c4ff08f9 0x2f8e338884b0bbe 0x2fae3aa81650e89) (w 0x12a25f9c3791501 0x1bc2f744a982aa 0xebc21c8b130086 0x11ac35989811242)) (q (w 0xb72021c379077e 0x2142139c2df04e6 0xef444a45ef8bc2 0xf160b783c4982b) (w 0xecc1d883791829 0x23240b98296982b 0x8ac5bb48c984b2 0x21c1b58b229843))))) (q (q (q (q (w 0x8ac3764b2385f2 0x25740df855316fa 0x6640514c2385f2 0x56e240815a984f) (w 0x9ec0b58b950535 0x534014820e84f7 0x18a2014c257052a 0x1f0c170414d8d62)) (q (w 0x5ac105812b00ba 0x229202ec20902ee 0x179c2f0889d0246 0x18a626a8a828257) (w 0x48c26a82b90772 0x16c17a825e8773 0x8e405346b18632 0x2dec4ee88288f87))) (q (q (w 0x2a0e015818293bb 0x82a5bdc2b916e1 0x2a62494c2091252 0x6cc3dc4c2985f2) (w 0x30b64318ab51852 0x2ad4614895d1581 0x2fdc42f4ac185f2 0x11ac1c78536985f)) (q (w 0xe3e1e186b30dde 0x297a1e1c3cb0125 0x1192396c72d03c6 0x107406f4c33922e) (w 0x4e43bf40df8bca 0x1e7c09a877e986f 0xec00b88249873 0x30f61bb85c49877)))) (q (q (q (w 0x122261fc1bf13e9 0x4ac4514c41835a 0x2b1c3cf4c438bca 0x31161718a08958f) (w 0x6f45d089f50021 0x312615b8298988f 0xd062ec83bf0681 0x5d65ae894502e9)) (q (w 0x83a4a2c17b06e5 0x5a625c29d05b2 0x14545a44c4d824e 0xf7c3464b4989e2) (w 0x272e03389ca989f 0x9324dbc9b715d9 0x1bfa126c011001a 0x1bfe2ec816504a2))) (q (q (w 0x1052628c3df0875 0x14443554c5387be 0x13bc1ca872e98ab 0x2dfe1148b7e89df) (w 0x315e35383630945 0x2dd230dc44b0c35 0x89a5a5c4dd1696 0x96c1064227836e)) (q (w 0x10560cf841496eb 0x402275c4eb0b81 0xacc2704b3b9676 0x1384569831889c3) (w 0x51c2744ad38976 0xbdc1f54c598286 0x2df406e831e87d7 0x1ee206ec1bf0466)))))) (q (q (q (q (q (w 0x82458884a1157a 0x1dc2250c1bf178a 0x88c5e2c793026a 0xc7417b8bc48447) (w 0x88c54f87b9047a 0x11a2111c7430262 0x13342a44743888e 0xbd41128b7c978b)) (q (w 0xb41a84c5b8366 0x2b9c5ba8365005b 0x316c3dc816f078a 0xae41cb435190ae) (w 0x3176090831a86cb 0x43a62fc2f50f71 0xc2087c4d115e2 0x79c0d54c6186a2))) (q (q (w 0x6ae23d810f0f72 0x15ac27d85df09d5 0xae417c85af10c6 0xbd43dc84d105c6) (w 0x31845f481ab10b6 0x11ec08741ab8062 0x1d3459f883e821f 0x218c108823d10b6)) (q (w 0x286418c8be9021e 0xc426882b906a2 0x9043a6410f8356 0x35c275c11b0796) (w 0x18f259fc7e517d2 0x11044ed874d0bce 0x216c59f8863186a 0x1ee40d580310446)))) (q (q (q (w 0x1ac231ecbe9021e 0xb6c58a86f30b4e 0x142c0dc80550066 0x14ac018863d08f6) (w 0x43c3dc81ab0b26 0x2dd2087c03106a2 0x2fa40928127128a 0x6ae0188857002e)) (q (w 0x12aa1a8c12716e9 0x83c0ce806711b6 0x2bd231ec16f1622 0x178c111883f11ba) (w 0x43e08781ab10c2 0x6ae0f381e30111 0x175e0b785d71621 0xc40df8c230375))) (q (q (w 0x2145ba46b18a56 0xc640de81931226 0x2e6442b803116fa 0x177c01888cb0e42) (w 0x267c5a28b3091b7 0x97446d8017024e 0x976431822b0062 0x4f448a8bd31809)) (q (w 0x1cac4658917024e 0x15ac17185c10e42 0x15845bd8525006a 0x13ec2ef825d0b22) (w 0x14ac42b822310c6 0x554358885b0456 0x64c1a8831c84bb 0x215c0188a6305f2))))) (q (q (q (q (w 0x1ac6221820886a3 0x976115835104b9 0xd461058a830411 0xc412e8c5b0f71) (w 0x1ee462d803084bb 0x112c3eb48db8456 0xb8c14480ef10a6 0x1cd23ebc1bf16fa)) (q (w 0x177c489c49b11ae 0x1f5c0828792922b 0x21843d5855d0512 0x14ac2ef89150962) (w 0x8240ae847110b2 0x218a082c47d037e 0x5b40c981051846 0x236c1a881550412))) (q (q (w 0xc412e847d037e 0x236c1058c4d021e 0xc412e847d037e 0x317c18d4105821e) (w 0x1d3412ec13d072e 0x1f94018883f00e2 0x97612e80308faf 0x18ec0c7835f0079)) (q (w 0x18e430583cb0786 0xf62f3821b03f6 0xfd401e86050ced 0x11ac00c835f01c6) (w 0xe3c1e18a350c76 0x20b442a85e70796 0x18e448b860b0446 0x1d3410d81fb0c62)))) (q (q (q (w 0x76200cc7e502ca 0x2440c7835f07ea 0x28d431d853708d6 0x179c1e5838f0786) (w 0x1bbc31c89170c16 0x99c10d81fb0c62 0x247c00c828b051a 0x1d3410d81fb0c6a)) (q (w 0x21540b287d704ba 0x1ffc111882d0f6e 0xc200cc7e517d2 0x13e41d0403d9466) (w 0x742048c8611706 0x2b9c2d784ab080e 0x22f40c8819d0122 0x1d343b882111532))) (q (q (w 0x215c09e8a6305f2 0xc400c8859021e 0x111c4a34019807a 0x1acc111883f10a6) (w 0x179c00c88631196 0xf2c235401997d2 0x4f45d7874c807b 0x43c42c8a250446)) (q (w 0x1dc401882f9053e 0x2443a640e390c2 0x22f2048c2f91562 0x2a64048818f8332) (w 0x1dc400c885701c6 0x1f9401882f901ae 0x78c5f68a988123 0xa0c53e40e383b6))))))))) (q (q (q (q (q (q (q (q (w 0x286a0ecc0310446 0x43c61a858313a2 0x77c33d8c29082e 0x179c1e581d909f2) (w 0x276c3a680e31542 0x35c04882b90f72 0x14ac111803105f2 0x24600c87e517d2)) (q (w 0x2a920ecca8f0509 0x177c3f28be901ae 0x290212ec09110c6 0x6414f826791f2) (w 0x2fa442c810f10be 0x1f92141c09110c6 0x13ac42d40d781ae 0x218415c84b90372))) (q (q (w 0x43c06b8a990506 0x215c3ff816510b2 0x218c00c87e517d2 0x97406bc0310122) (w 0xb6c12381d884bb 0x6414f8be90ffe 0xc404888630bbe 0x35e12e81a501ae)) (q (w 0x7662ef88f913c5 0x92c2e083f50859 0x217c10181371482 0xa140ec8859021e) (w 0x176c46586510e42 0x2fa43ff882d0f6e 0x24443185df053e 0xd4430818505c6)))) (q (q (q (w 0x1dc41888c5f0626 0x4de00c803101ae 0x2164087826710bd 0xd4430813702ca) (w 0x35c188831318be 0x1f945f487ff0062 0x2444318019053e 0x24634f80308033)) (q (w 0x88c41f8afb10a5 0x43e224885281af 0x91c04880d70f25 0x24c448f87ff050a) (w 0x298a048c8f3122e 0x35e14f84bb183a 0x8441188b331419 0x35c4318b990632))) (q (q (w 0x1c84048829f10b6 0x6439a88cb0bf6 0x6cc54c40918062 0x261443085250f72) (w 0x115401e86b512a2 0x642a685e70446 0x15ac32940d78062 0x218c61688611646)) (q (w 0x14ac18c829f01ae 0x1dc409d879310b6 0x5c612813d0e9a 0x35e01880190a9a) (w 0x115439589170079 0x4de17c88631732 0x4f43c9874d01ae 0x179c04880170276))))) (q (q (q (q (w 0x24642d82230062 0x217a09bc223026d 0x92e00c81d9820a 0x179c111810f0131) (w 0x6404881d8821f 0x41608280188123 0x317c0dd88ad08fd 0x76662d81bf05f2)) (q (w 0x291c12ec1210de9 0xa0e4a2820e84cf 0x24408281d904cd 0x246018852b0032) (w 0x6fc62d8c1d0411 0x2440ae80310032 0x4ec08787928123 0x291c09e874d0796))) (q (q (w 0x35c12540198032 0x12e200cc0910032 0x35e0d9858d0a4a 0x5c09e81370e99) (w 0xbdc3c9809110b6 0x6417c88630bbe 0x1c845cc41058062 0x218c2ef81051196)) (q (w 0x24442d801905f2 0x6fc4f240198062 0x20fc34388528123 0x40409d88f90f26) (w 0x216423984e513f6 0x41642d885f0446 0x44c2578c570a91 0x1dc418e813d0e9a)))) (q (q (q (w 0xbe418c883f053e 0xde4429410f8466 0x43c39a86df09ce 0x694048885b107e) (w 0x8cc5c184f916fa 0x13e4082859305f2 0xc745be81a51706 0x2174048823305f2)) (q (w 0x17942c980310032 0x129c1b1802c8123 0x13340b78bc5041a 0x64091885c805b) (w 0x1522048c09110c2 0x41600c885d0466 0xc429e8c5f16f9 0x412087c01910ba))) (q (q (w 0x236c588810f18ae 0x41601881bf09e2 0x43e2a18b4f1709 0x236c5be8b1118bd) (w 0x12a43dc41378062 0x41409b81b311b6 0x24400c885d0062 0x68435d8bd2820b)) (q (w 0x6fc0d984db170a 0x1aea09bc2330b26 0x8cc1a8820b172a 0x6442e8031026e) (w 0xc6209bc1050122 0x6cc5df8b7b18be 0x7661198857037e 0xebc34489510f5d)))))) (q (q (q (q (q (w 0xed41b78793107e 0x19c27b82f709f2 0x2efc2928a570a92 0x7641a889290416) (w 0xc409b88610466 0x244431801910ba 0xda45924137820a 0x15242da84f7012e)) (q (w 0x82c5df80350572 0x8cc0ec83511252 0x218400c885d0062 0x41409b856b0ada) (w 0x24642f809110c6 0x24423c84a108fd 0x24600c885d0062 0x2a6204bc2a9119d))) (q (q (w 0x48c46e410589da 0x4dc1f48862826f 0x2174111809911a6 0x2441da8be90032) (w 0x7661f48098826f 0x218418c82031391 0x218c3dc84d50342 0x1ee2101c4f90a7a)) (q (w 0xd9c42e424b847e 0x77c54c42678032 0x15242a3820303ce 0x4dc00c885d04ce) (w 0x2445f488cb0e42 0x68415d40918062 0x92c091854914c6 0x217401880910f0e)))) (q (q (q (w 0x2182048c1370032 0x178443181230bca 0x246048801910ba 0x1cdc2b580491759) (w 0xed4430822311ba 0x48c10689530a92 0xc640c981a1053e 0x14d209bc2f9047e)) (q (w 0x4dc5f488dd0bca 0x1ee411f8319053e 0xc417c80910446 0x6442e812310c2) (w 0x80e4da8342826f 0x6442e824b8246 0x158c0248b9686cf 0xd9c09b4049940e))) (q (q (w 0x88c46e8b60826f 0x13543c988cb0d66 0x218c2f08c5f05ee 0xc400c885d026e) (w 0x288c089883e86cf 0x13543a6877110c2 0xd9c00b8c5f027a 0x6442e80310ffe)) (q (w 0x4841394367895e 0x5c5f489750342 0xc400c885d10ae 0x27845b0438f86ce) (w 0x4ec46e87930787 0xc6414f88610446 0x4dc43185e1063a 0x7a21f4c367095e))))) (q (q (q (q (w 0x6e428a80a7073e 0x215c2c287b90676 0x1542388912814f 0x218c2f08091014e) (w 0xd9c2578031026e 0x217426984d5071e 0xfa44c687ff02ca 0xa7c5a140a78032)) (q (w 0x1ffc2b08247050a 0x24401887b9071e 0xe7e00c885d09aa 0x19441cf85a71685) (w 0x29c23e85db0f72 0x218c2f087ff02ca 0x13541c78031026e 0xfa44c6885d0992))) (q (q (w 0x2dfc3dc40a78032 0xfa426a80a7003a 0xd9c018801910ba 0x67416b40a7871e) (w 0x29e00c885d014e 0x88c2a483b503b1 0x217409b88630bc2 0xc3413380a70032)) (q (w 0x93c08741d98ffe 0x136084804c821f 0x134144899f11f9 0x6fc104820b0056) (w 0x24409b80a7021e 0x1f94133801910ba 0x1fe200cc03103b2 0xc6a015c03b002e)))) (q (q (q (w 0x2bca018c31d031e 0x24620f846d129e 0x60a053c5e1183d 0x1a6209bc20f13ea) (w 0x15b4499418f94b2 0x93e528840e83b3 0x17c2133c47b1599 0x10216bc2ef05e2)) (q (w 0x77402e436782d6 0x65202ec36703c2 0x5dc57b805d02ee 0x1020cac29b00bb) (w 0x1741048b9503c2 0x6565fe8195037a 0x2bfc341808511a9 0x65402e887d0536))) (q (q (w 0x10bc62d8b1880bb 0x6361c4818c832b 0x36c3418af71659 0xa21b3c05d01b2) (w 0xd9c14a820f0106 0x6f4471402980ba 0x1222014c05d0052 0xaa43ae405d84a2)) (q (w 0x1fc418f42958e76 0x2c421b3c2b5147a 0x5ac0ca438f845e 0x6563a98c5b16e2) (w 0x8940d982f5166d 0x8ac0ca439f8976 0x2420cac39f002a 0x20643b5882501a2))))))) (q (q (q (q (q (q (w 0xca4271883487d3 0x8fc29043f5864a 0x664290440f8472 0x2422216c31d0636) (w 0xc2244c047033a 0x40c17e82df0276 0x128609c862e85fb 0x1f4588847f130d)) (q (w 0x1f661f81bf045a 0x1cea275cb6510a1 0xd146294535883e 0x170606d88fe8a7b) (w 0x177e4368b5510d1 0x42c14880270dd9 0xbe41a945c18b82 0xa444d485c111a2))) (q (q (w 0x155c1ef85de8523 0x177e50588408b83 0x8ea302c5e7009d 0x163a11dc2b709aa) (w 0xadc11d829b0e52 0x8ee14882590dda 0x9a2c7c121004d 0x230a013c2f518ba)) (q (w 0x13c54387f5155a 0x2e6c0be88dd17be 0x964013829f056a 0x4840a74027873e) (w 0x53e3c38af90aea 0x53c15a858f1479 0x9e12c82f5004e 0xbe44ae83530dd9)))) (q (q (q (w 0x2e6c027414f804e 0x1d922bac14f02fb 0xf2c43a84b11552 0x22141d280151442) (w 0x8c41158029091a 0x9642ba808b15a6 0xc6c098814f004e 0x13c25b44b18632)) (q (w 0xc6425883090466 0xc260a78b9b004e 0x1e243fa8aad0615 0x743fb8767150e) (w 0xb8c0a782590aea 0x17e40f2430b85ee 0xb4c18582331642 0x1a5c27d86008617))) (q (q (w 0x16c51081bb10ea 0x1bb43ed85210902 0x8ac58d405b848e 0xa612c802900b6) (w 0xc2c014804f0115 0x9c18482e305a6 0x13c2014c14f1736 0x11cc43c805b837e)) (q (w 0x168438989bb0aaa 0x13c215887517ca 0x1bec2478491094a 0x148424082750792) (w 0xa7c14782b30dda 0x9641238b9b0052 0x8ea014c14f004e 0x22e2c982b51672))))) (q (q (q (q (w 0x9e013814f0052 0xd9a014c16b0ab5 0xad40138299024a 0x1a0c3028998829f) (w 0xbe4091896d055e 0xa644b98029029e 0xad45dc8b3912ca 0x13a014c0270b26)) (q (w 0x64460c414f8bca 0xa6414b89650ab6 0xe4429c423b804e 0x7fc26d869710fa) (w 0x57405a85651612 0x28dc29088890792 0x22140ab8493091a 0x6f43d340b590ea))) (q (q (w 0x1e5c22a80b50292 0xa6414b82e305ee 0x19a4444896512e6 0x1fac38c84930922) (w 0x2d644285e5009e 0x1fac05a86e70631 0x8ec44285e5009e 0x17e205ac029004e)) (q (w 0xfac3cb41498466 0x2ec44f1819506ea 0x242c43a814910fa 0x10ac1e4888917ca) (w 0x28dc33485e5009e 0x123c24888850eee 0xa4246849302b2 0x52605a82b3053e)))) (q (q (q (w 0x2dc425c831105b5 0x2f920cac2b3073e 0x7fe1598275029e 0xb6c11dc1210061) (w 0x24bc0ca81ff05ea 0xa405a82b30292 0xe342d54027804e 0x2d65fc855a8053)) (q (w 0xa7c2b585e51185 0x252c4e140b5816a 0x162c46e80b50262 0x13842e885d50882) (w 0xacc21740b592ba 0x156a0a4c22b02d6 0x15c40b5cb710622 0x2d418083030292))) (q (q (w 0xc040a4816a816b 0xe8437d416b8922 0x8cc1188041002a 0x21aa00acb710422) (w 0x124400a41959182 0x2d40b584e109f2 0x5ae093820a802b 0xabe4a5822503be)) (q (w 0x1e8200ac0b5002a 0xef4550886f1472 0x209c4d3889f109e 0x252c0988225004e) (w 0x116a05ac301002a 0x102405a84010736 0xc0415785d10baa 0x5244fc40b5844a)))))) (q (q (q (q (q (w 0xabc2708274855f 0x9d200ac015016a 0x2d609d8bd90986 0x2c41f8855104a9) (w 0xbb4223862d1222 0x9dc46e8b6113ae 0x3e445382ed1736 0x2c601388270f42)) (q (w 0x1e8405881350f01 0x2c600a886f016a 0xf9c04083f9165d 0x28444b040b58262) (w 0x130c22386fb0856 0x2ddc01d813117b2 0x130c03d80410fb6 0x26cc0988bd9016a))) (q (q (w 0xec21a86fa80f7 0x5245bb87db088e 0x545cd80b100f6 0x1af212ac0271366) (w 0x49c4f942af804e 0xace112831f0632 0x5e414781b70525 0x8940ac8b750416)) (q (w 0xb8c61e88228527 0xa4c093831d0e72 0x20942bb8579095e 0xa7c50a8a130b46) (w 0x22ec40b876b0566 0x11a435a86b712a2 0x204c3d68447055e 0x2c403d8b9b1052)))) (q (q (q (w 0x26cc12a8225002a 0x2040144293804e 0x79c4f982090a62 0x130c18e8bdf03ba) (w 0x183a014c22502b2 0x2e6c47c80290276 0xa4c01d80150162 0x2c400a807b04aa)) (q (w 0x290a014c0271366 0x23740ee831d0262 0x1ee11281790412 0xa7c43588dd13c5) (w 0x8944a0842f0f76 0x1644436417990ce 0x2c1427c847d03b2 0x23744f1886b0a62))) (q (q (w 0x8940ac829f051e 0xacc03d886710e2 0x206401d807b02f2 0x130c05a407b8292) (w 0x2e6c03d40b58262 0x1ee01380150162 0x2c600a8b9b11e5 0x187c0bcc3bd17e1)) (q (w 0x95615a82b283b3 0x2e6c5ef813f04dd 0x1ec0588917016a 0x7ac0148027002a) (w 0xa440c401584aa 0x5401d81eb004e 0x2ffc2ad401584aa 0x1ef203dc015056a))))) (q (q (q (q (w 0x540f580290292 0x540a4807a802b 0x9c4778318802b 0xc541a94029856a) (w 0x164c59c855b0052 0x280c0274029856a 0x9c4d98029069e 0x164c59c855b002a)) (q (w 0x309c3d84029856a 0xc7a03dc8b50322 0x156c091807b14ee 0xad401385931672) (w 0xad460c40b18052 0xb2c23989b8816b 0x208c4468a05112a 0x91c02785e70256))) (q (q (w 0x544d980b51892 0xc6417188b50246 0x94c36b8027056a 0x1eac221856b0b92) (w 0x22d403d83190162 0x542ad80290246 0xad42c98b39004e 0x1ee11b8b0e8053)) (q (w 0x1c40ae865503f5 0x164425829b0422 0x1d643ce885d10d6 0x180c2f5812515d6) (w 0x181450188230602 0x13c51681310bb2 0xad401380151366 0x224c30984668163)))) (q (q (q (w 0x2f7c42888e10ebe 0x4ec1a689ff10c6 0x8e41a1831900f6 0x178451681310162) (w 0x26cc15a8029009e 0x26ca014c015004e 0x1ee013801502fa 0x151c2ea839b07a5)) (q (w 0x2ac403d851f0702 0xc0403d40b18472 0x152c0ba407b8162 0x27c4621886110de) (w 0x13c2ec899b177a 0x17241da83310d82 0x2f0c52b854908fa 0x49414d819702e6))) (q (q (w 0x8fc1a783970262 0x5f42f585710ab6 0x7fc46e80271366 0x2c6014801500f6) (w 0x2c41a9814f04e9 0x9c00a89b300f6 0x269c027407b8052 0x9c00a89b300f6)) (q (w 0x48c2f740158052 0x64c25c4027977a 0x107c06884128053 0x6cc5bd831880f7) (w 0x2eaa058c20b03ca 0xb8c428867117e2 0x2c42928ab5187e 0x1dbc01d8815108a)))))))) (q (q (q (q (q (q (w 0x268c22f8a0c816b 0x8944b0412b90a2 0x26845be41498456 0xbe45608ab517da) (w 0x14ec2be414f84ee 0x6426783f11082 0x2f8c17786210e16 0x1ad449e895100fe)) (q (w 0x11ac10f821d0d66 0x53c42889a30256 0x210c2ec88490292 0x1ecc01d8815108a) (w 0x4ec3c8874b0262 0x4f41c6884b0ede 0x1fe2c98277167a 0x4ec3c881270169))) (q (q (w 0x2d418a825c816b 0x205413b8b3d00fe 0x2514475407f8076 0x22b462d8960816b) (w 0x2920a4c03b102a 0x84410e8b7d034a 0x4ac27d83a90af2 0x20544218b2310a2)) (q (w 0x1e443d9882b0076 0x212c5d885d908da 0x1dbc15487370ad6 0x9dc59e8131109e) (w 0x3112052c84915d2 0x2c8c05288511346 0x15ac4a881491092 0x11b439b82c50d6a)))) (q (q (q (w 0x1fc4278ae90552 0x20542ec884b071a 0x1d2c09d81310076 0x9dc59e876f027a) (w 0x2e1425783c280ff 0xbe417a80a590a2 0x4ae01d88150bb2 0x2582052c5d90149)) (q (w 0x15ac59a41498342 0x15241da83310e6e 0x25d44da80a50292 0x213c57482a90256) (w 0x4ec3c8813d0262 0x8cc13b8b3d0ede 0x24ac5bd40a580fe 0x79404289750f6a))) (q (q (w 0x2940918bbf0162 0x2054119899f108a 0x5aa052c07f0076 0x1fc11980a5037e) (w 0x9dc01d8b3d102a 0x1d9c20f8be880ff 0xc3403f87e2814b 0x40c609878880ff)) (q (w 0x4ae01d87df01de 0x1f8c3fe85d9009d 0x1fc3fe404f80fe 0x2cc40bb8c4a80ff) (w 0x1fc01d88150212 0x2e844b04149809e 0x1fc027814907a2 0x13a0a4c03b102a))))) (q (q (q (q (w 0xa7401d8815040a 0x2143da810904ae 0x13c01d88150292 0x53413d414980fe) (w 0x244b781bd06e6 0x1fc02781eb0292 0x52601d8815108a 0xec40a81bd041d)) (q (w 0x36c06c87b512de 0x13c0f5807f0292 0x1ed408581bd164e 0x20540a480db01b2) (w 0x13e01d804f00fe 0x1d7203fc58306d5 0xa4414d40d98bca 0xa424089668293))) (q (q (w 0x64c12c8a2903ba 0x96414c829d11be 0x5260a48296829b 0x26820a7c171056e) (w 0x4d43bd41718922 0x5d62c1855e82e7 0x23b20bbcb87009d 0x179c01e417d861a)) (q (w 0x7fe2f08742807b 0x13a102cb8d009d 0x1434027420f8e3a 0x44e089804e843b) (w 0x45a129c03b13a5 0x112c2fe41178bc2 0x95e1a0804e84ab 0x1aaa0d5c1ab00b5)))) (q (q (q (w 0x2c7c027425d92ba 0xa4637e804e851f 0x13a149c2b905d1 0x78407142979712) (w 0x74e2f181d281c7 0xf0a085c10b188d 0x8bc016429b8bca 0x60018000805b)) (q (w 0x2d7a001c1bf01ad 0x6fc10540d78266 0x296052801c845f 0x278a149c1550525) (w 0x2324345429d8bc6 0xace2f38af4855f 0x2d22085c0830215 0x1400042b5837e))) (q (q (w 0x2140b682068003 0x12617c8048800b 0x7f2103c56b140d 0x1d72162c4e70db6) (w 0xc72174c75f0bba 0x42184c22513e6 0x1e6a008c1b514da 0x6d643488210c36)) (q (w 0x1b32185c0710eb1 0xc4646989ff014e 0x2cec4e385c11329 0xd0e20f812c8683) (w 0x107c4ff84470ee5 0x421a7c46d08d6 0x13ca1a9c6d9005a 0x24141148547182e)))))) (q (q (q (q (q (w 0x82a114c515036e 0x15021b3c0510de6 0x144c277854711ee 0x6dc1a843758732) (w 0xd9e1b38acc8723 0x56451582f50061 0xe7e5f788708733 0xe8650180270bc2)) (q (w 0x2144450839f09d5 0xea600f85e8873f 0xf4a1bac3751555 0x152428e80bb06c6) (w 0x79c51743638a86 0x22c41d743c3986a 0x21421e8c4e30793 0xdfa1fcc841088e))) (q (q (w 0x8c1c3804b074e 0x10e421d89cf0152 0x24f449089bb0822 0x12e20e844707be) (w 0x1de2054c13911a5 0x12fc452437f81a2 0x100600a8018870f 0x2b54208837f100d)) (q (w 0x1d54308874a86ff 0x13ec5ac441d8e8a 0x10d62c18a3a885f 0x2f1222fc16f1695) (w 0x279c57644b1847e 0x12de4e3892513ee 0x12fe00a83031449 0x1e2a26dc43502b5)))) (q (q (q (w 0x127a270c2a9002a 0x18920b3c34b02ce 0xd2e1ef8af31316 0x234c5518449078d) (w 0x4f455143c79486 0x7bc0d844eb8276 0x7c07b80f3039a 0x2f3458984e7141a)) (q (w 0x260449089b10bf6 0x13ec4a386b30d72 0x11543a48759071a 0x15344df41b186f2) (w 0x7be20f874c839b 0x1cec22a85e11486 0x6c44c08bce89df 0xe344a389230d66))) (q (q (w 0x13ba0d8c4550eb2 0x181c03b44f18262 0x26041d78bcd003e 0x11ac07b80f30d66) (w 0x2f4203bc3790d46 0xb8c105875b160e 0x171407781a50a9e 0x2c4c27184e70b7e)) (q (w 0x24844d889510872 0x14361bc86b30d6a 0x13e428681ef08d1 0x1cec03b83b50a8e) (w 0xc341ac87470466 0x543a284f10076 0x11542f0873f0e92 0xb7a03bc1310362))))) (q (q (q (q (w 0xf9c27741b18062 0x5403b8017021a 0x1f1c26482e880ef 0x151c2a484f91252) (w 0x82c0338bcf076a 0x1d6435682331232 0x6b44938b13003a 0x95417680f9034a)) (q (w 0x5403b87470076 0x1de22583790b6e 0x436532839d14bd 0x7120f7c4d713d9) (w 0x23f414441c58402 0x95600a87688403 0xa2633a87d30e61 0x1243768c271569))) (q (q (w 0x111c06f40498b06 0x2a61df80a885d3 0x402176c70f0b01 0x13c46943418682) (w 0x13be0cf84108897 0xfb405e80b90299 0x267205cc259147e 0x254a05ec5e50bc2)) (q (w 0x7240678009161a 0x8cc5df835103ba 0x108c508414d92ea 0x10cc45441c9889a) (w 0x28440e4845106ee 0x1c8437782a3077a 0x232c389859d097a 0x6ae0d581ba86ef)))) (q (q (q (w 0x6ee1e6848116a1 0xa0a1f6c2ff1541 0xa0e0df8127024a 0x12d433b857b02a5) (w 0x6dc5bb41538966 0x5c365802a8847 0x113653d89b28867 0x15cc406847b0d81)) (q (w 0xfbc06286650ad6 0x29445d380f3149a 0x107c0bb833f100e 0x1ea440186b5068a) (w 0xdec1b8878b0ed2 0x1c454d83b11502 0x11ac3598981061a 0x4c42ec813b17be))) (q (q (w 0x13c09e8359077e 0x6400a85b70866 0x140433143ef802a 0x15e4525872700be) (w 0x17e2ec82a90b42 0x13e428086e90fdd 0x29441c280610cc6 0x1fb40cd86a301ee)) (q (w 0x14ec1a2833f0fe6 0x10040bb807b099e 0x1fa43d287670f12 0x260449e83ef0fba) (w 0xefc23586b30d72 0x4ec09e8bdf06b2 0x16dc2ec84330262 0xbbc015009e)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46525008311332839289758298351077564423),(1,626470808745953183626295632043),(2,792729753094529159),(3,14794586003383372562438),(6,125355869667463),(8,15771992232),(9,125355869667475),(10,183),(11,102816552321087),(12,1491030),(14,11677450286),(18,127242025229758921382625287),(19,16174293070),(20,1026922431410167975),(21,100066296062006),(22,1085494518957334697),(23,8412544060559849742471),(24,125356943433888),(25,8560329705972183711912),(26,136901010202784),(29,516155),(30,1585329197415661585),(31,255042247670909146303851315217),(32,131952939434096),(33,174242352154171129044871674471803426930705),(35,1139543212648169648),(36,626472924476872039957632868524),(37,68623930883212988432957599034452271138),(38,842269899086971035),(39,639039),(40,129207784038539),(41,8707921672960638042284),(42,9187577560622870315190),(43,1094503917570801798),(44,11879686225),(45,1062978719843836079),(46,4722884429266077171738),(47,52846300977187576485174061707362786277766853595527526119032789979181578335446386996232198),(49,316947410474810426097557692478),(59,43525941674080270886871056),(60,129206173704365),(61,1540278906014588953),(62,8929282580403937681553),(63,76473745663680669208248497),(67,9335151511563211866284),(68,1058449279075877039),(69,9298280512273448853676),(70,104580791318264710594650138),(71,3167086949730206889318536343312767618132377617),(72,316947410032070549528281030678),(74,13355924648408021327914),(75,38690090862199910749888537),(76,576511335207518240),(77,38689426653311919024750614),(78,27808540869951695685419030),(79,103915124400218),(80,9187577559523492823249),(81,76473745663680668939780273),(82,100067235799086),(83,562993938047434781),(84,4722762843071724068881),(86,2535600817311215543840439949131810),(88,75264044828578176767950990),(90,71032915140390865480040511),(92,133605830910135),(93,1085492868750647441),(94,128651518410858),(103,76171514199765411257778348),(107,25577393810344079191474197003519500690074068238353),(108,136349106577424),(110,8892389114797312303264),(111,544986138285834302),(113,9335174000420800831661),(122,13356465085861937504303),(127,163425615864559321056148537350),(128,27918336062),(130,73148756901846723017007286),(131,9335079425928473149594),(133,125356876357771),(134,1121528813870227632),(135,76171219020335034714685615),(137,4464580474837332598801),(138,673463562802440916150167601159),(139,4612208486017848016928),(140,703177749821795129833250037772),(141,4612194984014522073136),(145,16980582641),(148,132503768899729),(149,3529523067207544139358644556120096),(150,562999987106463776),(155,8486322025257252274310),(159,11611119761),(164,1121499123901980838),(165,94018043199622),(166,5111783787106199810149692160262319),(167,1121499123834757255),(169,4549901937576752113299368082287969705744760866),(173,9335174031210213376168),(176,9335137971074227364009),(177,111829881547431942942285874),(179,13208332681419566800903),(180,130306155282576),(181,96768768688289),(184,15906201768),(185,128649974259741),(186,1139547611231699154),(187,95665900970047),(188,7584030801),(190,11142297321521979711530),(191,8523413684433464967302),(192,9335174031210079256745),(193,1035927981128999046),(196,8707921660867151003823),(198,307042983687451524422865059874),(199,2596413379569055351506290824839247),(202,4868095252287207758070364265250838),(205,2028466291749516073564784185065478),(207,3514711),(209,18136064262251954405949466),(213,76171182131347188388061354),(216,1026924081684152474),(218,73450877455570519622393962),(221,9187564043226448232616),(226,6862986027123474555018),(227,1053937981860438154),(228,4612231016110411604030),(230,9298280541962477576307),(231,247606446115881703097323814922),(232,14564360391),(233,4464621029225822404656),(234,213862125977699),(235,4722848421910810181674),(236,16106856529),(242,8412566580757278351528),(246,109411771653779054783848495),(247,9298244509318174761137),(249,6715263404610951700495),(251,76473450479738993235148974),(255,1585335794418778144),(256,73450914353572713774268550),(257,1139547061341307053),(258,3948013093976497405969),(259,139102986395765),(263,3948013093976497332238),(268,34714767716475112885402438281566097306805923577890),(270,3246942243583560917006),(272,134156727894237),(273,704545),(275,1058442131310518414),(276,132506923163821),(279,1058448728581857422),(285,125356943433883),(288,12617883793),(292,9297978716664468258848),(293,139104395641005),(294,1026916933852004494),(295,465522895143708307142464802077541291606022),(297,32340979549720044529565710),(298,442392),(299,3394534210571746811918),(301,125356205269134),(302,1139540462124204220),(303,102266796662930),(304,133053390700723),(305,133053122240658),(306,126455716896870),(307,1094503917570834570),(308,132503768924305),(311,12987642871346728271904),(313,8412562077157583814810),(314,136350985945208),(317,8412539552562175885462),(321,8671010148973494411327),(324,2596396037224760788993072257359898),(327,31133086873890826404233238),(328,299615645461891783584133873686),(329,16712081577),(330,1116971876250738704),(331,34155954829757058545614870),(333,37783396443445742937571357),(334,4464621029226359275576),(339,871585959133831136442225188896),(341,133050571571281),(342,127008760971398),(343,75264598429064819509657769),(344,297135834677144667480610062360),(345,508955141706596384),(346,76170997623352613364146330),(351,8633923006042299809964),(352,1139543212648267963),(353,9298212957725321977899),(354,267427389981714202635886968846),(355,37783101309053563839307835),(356,139100771680424),(357,1414163272303001642),(358,1414163272303001626),(359,1414163272302936090),(360,1414162721943142426),(363,117270416639030957860732957),(371,108202661326189092844003375),(372,4612231004015917924414),(373,2535585960821264766730413611040816),(374,15053101676479338151988),(377,10470006877),(382,139103523266717),(388,96218878574734),(389,8855085735304879267855),(391,100059182276637),(392,9297861645065597206560),(400,1089950282311655439),(406,3813882065134531181969828853543102339344777250),(408,14295900304),(416,4908922549540047317368719324725298),(417,4612095893826395439129),(420,12322888955985366491143),(421,284754017687192385712879280150),(422,1121528813870096557),(423,12987642805372205006880),(424,8486322025807343861928),(425,1085496718316552367),(426,37783101309060160976257103),(428,819750799357239312),(429,96768767647783),(432,13208386729564038815782),(433,76473450466229295408275632),(434,16711491729),(435,9298240006267967234218),(437,9335151511563211866289),(441,56523739179593322934091839),(442,1139543212648333538),(443,11693407059938073197408822060331468197362728886306),(447,103371643899028217363316815),(448,132506990485680),(449,4722758339472834953238),(451,1135040157474242653),(454,16107307089),(455,1085494515534741673),(456,71032878224385271357874344),(457,126034501605920164077453324),(459,12349415569),(460,102815948341402),(461,132505983885488),(463,12323560080301177667598),(464,138554169630795),(466,1135043461781430389),(468,117570655692437422308712458),(476,136905439977641),(481,1139547611231649965),(482,1121523314097250473),(483,5756032739718371721248),(484,1634850650502807566),(486,125355869667495),(487,4722929482856214806560),(488,32644945174223510810738702),(492,132506722107537),(494,74960337634145321691955320),(498,963152110539021030930667094022),(499,10470162465),(500,599219198787494473329384284192),(501,102816082534545),(502,11812577437),(506,199027308986435),(508,16912195662),(509,127243722573444371188432916),(510,139104597401773),(512,86),(513,1116996073896149165),(519,133057081647218),(522,1932092074401251350),(526,4665404862538723675837768451358734),(529,8670807480392924594234),(530,921139219441970303187357696050),(532,136905574031544),(534,1089974475460706418),(535,13577366650333239771216),(537,100067236380735),(538,1139547611231617193),(543,9187528012779088347305),(545,76473745663680668939780263),(549,576509136184393760),(550,102266796621887),(551,163354646046384696539016463816118745096239),(553,116010960470195),(555,563013731203137596),(556,94569275555873),(558,139104597278893),(559,9150666051479267565737),(567,1139547061408850093),(570,1085496717980688557),(571,102265051127866),(572,16242262243),(574,15705358563),(575,16242229475),(576,15235121320),(578,1040456873416163496),(580,1139543212648169641),(587,4125806661722910743014263376384913609589063714),(592,8929021365024385671193),(596,9298244509318174343337),(600,132506654998697),(603,8458391268877788209022059355234330),(604,125355869692072),(605,102816686661805),(607,139104865222813),(609,96218878574749),(610,13282196222757367775272),(611,13282196226605859799080),(613,16979828793),(615,1540278906819895321),(619,1135039612953878697),(620,8855504605810728960144),(621,9335174031210213736620),(622,9150666051479267508390),(624,702628066148712473),(629,10805190684),(631,1932092624492707862),(634,13651153631026661310546),(639,9187577554025263235241),(645,9335174031210683621558),(647,70126220951324129169359015),(653,15369650290),(656,133052451061874),(657,9335174016363987919017),(658,136901815558313),(659,623994626214584615929455706284),(660,13872496542763753201720),(666,79170810601488),(669,284754017687187878264692801561),(670,103367400792108542871592982),(671,12987016785231180177425),(674,38689574240771459292577806),(677,1116971880478531599),(681,139100771729578),(696,16980418716),(702,13724918087124272185396),(703,13724936101522781667380),(710,76473708765688922161774764),(715,103366643826849),(719,4169450606598893985824),(732,1085495067505197165),(733,4169432585602442068000),(734,138548129538064),(747,1040455770481967273),(749,28992077886),(751,103371643597288141908271126),(756,14351864145614343323654),(757,16980050077),(758,14499438098204019736582),(759,16912490574),(760,14315123789751604543522),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,16175112368),(765,3481969),(767,3547451),(769,16979959953),(772,9150639005139001606187),(774,3547409),(778,3514649),(779,3547417),(780,94569275555868),(781,8965694149300729634845),(782,3547421),(783,16107044953),(785,219906553856046),(786,12765561280206010277917),(787,14564352200),(788,136905372663977),(789,8744810635517526139046),(795,3481903),(798,100953829121806994521063503),(799,1693423836756484184),(800,127558852591715),(801,16711983320),(802,37782916756028488824389661),(803,3383607),(805,153521491862228812826698629134),(808,3547447),(811,11142603570144864419854),(815,15704342617),(816,1089956879381799003),(817,128452353245149422426865676),(819,127008761127081),(820,139104597409979),(821,108202698242195238399959087),(822,2028448957264014187361744988487686),(823,1139547609755197624),(825,14942313105852063088706),(827,15052993570294320398402),(828,8928769129908672118816),(829,4169450597799847788561),(830,126455381295206),(831,1026915284316029021),(832,129207918493864),(834,12482977850),(838,4722780864068645797914),(839,3514703),(840,1139514620849135674),(841,1116995522328051832),(842,132503500464273),(843,128654404550762),(845,111829881506892948957519927),(847,12550815901),(849,27506014208585616442236954),(851,127558852821192),(852,2332704912893443004169322554933273),(855,3514715),(856,5132066197314535751308738464964778),(861,12349472911),(862,136351924822074),(865,9298244509318241558704),(866,138554169442397),(867,819750795531894807),(870,10469711900),(875,8707921672960839467182),(877,2973999),(879,3481963),(882,1099011914909302966),(885,16617195862012035748447702737404116998),(886,125356339462312),(888,132502896590993),(891,38689574245281106435366974),(893,11544100888),(895,21436154476303134535663187721095340074),(896,3449203),(904,9150161571895816208416),(906,6040526935),(907,1777869),(911,13577366650333239771215),(913,101166412431393),(914,8855139787297373487166),(915,3122240455364105195389349438561857214248787978),(918,1121528813870252205),(919,129758144512204),(921,12322888959833724805194),(922,28455206974),(924,132506721820832),(928,132502762291357),(963,139104463233197),(990,11544100954),(992,9335151511563212128460),(993,1121528812595183789),(997,9187573055923462774873),(999,16617114724944771795730637837180223498),(1001,247607957310063223079140941863),(1005,138550009200764),(1109,1504264403250921542),(1110,1058472918575866025),(1111,196819561537571),(1113,1135044011537260713),(1115,2941231),(1116,12987624852549098242080),(1117,3449209),(1119,1094503917638443206),(1122,11437499272096421175318),(1123,2028404386284037923462673126735878),(1125,27717009470),(1126,4722645736836559159318),(1127,4722911482202137542712),(1129,576509136184262688),(1131,3481959),(1132,4722911475605067776056),(1134,2031705),(1138,4722875446807511941168),(1139,309521584070549424160954171448),(1140,70727916529743920173146144),(1143,1135011022429847713),(1144,131951865233501),(1145,28723642430),(1146,100066296061976),(1148,991321),(1149,262474119589653374185372729350),(1150,1094477525801844870),(1152,38690090731581227435180057),(1153,108203104088588605979025455),(1155,139104596893867),(1158,1139547611231568050),(1159,1139543212648317130),(1163,3514721),(1164,3481935),(1165,126450683027543),(1166,1099011915513651410),(1167,3449143),(1168,3383643),(1170,3416379),(1172,8597218666330316988586),(1174,1504245711217238030),(1176,28186771518),(1178,139102986281120),(1179,1540364119575298115),(1180,16980418780),(1181,3449175),(1182,3383639),(1183,3088727),(1185,3547439),(1186,69822365953250156289835071),(1187,1585329197416046624),(1188,1134986278518628433),(1189,139099966382240),(1190,1116992769119412278),(1192,3416445),(1194,837766849013882938),(1195,8633913992795529773222),(1196,131951865233441),(1197,14315123807345938333762),(1198,16980418748),(1199,1053944579802652841),(1200,11544100942),(1201,85771571404816),(1204,16309330098),(1205,139100771729562),(1208,102814740168794),(1210,132503769120943),(1211,2580791),(1212,18136064257745605194104854),(1213,309519165923766793321067053073),(1214,1139547611231699122),(1215,1094504467595583658),(1216,3383631),(1217,940945656935814670477473579088),(1219,1058470169796796554),(1220,3416411),(1223,26599578134329822517215302),(1224,136351656714294),(1225,139104395567264),(1227,1035927975088218151),(1229,136354877939814),(1231,102816149790859),(1234,34760233285634986286137366),(1235,16644964481),(1237,102264245534753),(1238,703177750965524787600633831443),(1239,129206173802669),(1240,3383659),(1241,12483674158),(1242,136351858475181),(1243,287236849089221411937397956634),(1246,76171219020309195453202601),(1248,2028404384168011861222355525255174),(1249,133605965004968),(1250,1693419988129865753),(1251,3416435),(1253,1085463729074946063),(1254,1053939631262097546),(1255,13651153631026661179442),(1256,14832705692),(1258,9297996783847187251356),(1260,12617973917),(1261,12550774929),(1262,104581381609623151082176604),(1263,837755300987248698),(1266,1139543212648317098),(1268,1089975026223218802),(1269,1139544862318485724),(1271,139103456174248),(1273,103915594293390),(1274,96218677321870),(1275,11585073225236054728730),(1277,3416427),(1278,11437499272096421175334),(1279,16912449625),(1280,76471494575352151798169648),(1281,16913399937),(1282,8855491099955487432747),(1283,139104597278907),(1284,14020088508102268911676),(1285,103371643597287042329468950),(1286,13577366650333239574576),(1287,3449191),(1288,508957341333971006),(1291,1085463728604979342),(1292,1139547611231748280),(1294,136903694557344),(1295,10469621793),(1298,136352059801760),(1299,101166815223965),(1301,102815948423322),(1304,138548129538081),(1306,1585329197147226129),(1309,136905573990569),(1312,4612231017210124419128),(1313,576511335744389152),(1314,4169378540207890579470),(1316,562999986703908926),(1318,2028466290842674116885172300431366),(1319,127007620407462),(1320,2028466291749516060052333485178886),(1321,76171181721465739582881825),(1322,100063276326966),(1323,132506990739625),(1325,623997044324487282064853745838),(1326,13356005721448725102666),(1328,38688873246482259215908886),(1329,139100771778736),(1330,1121528814205984944),(1331,1558314196654440474),(1332,38689020838453646253621274),(1333,132505111208096),(1334,1925349),(1335,10737885233),(1336,136128068501602596246709990553058151620614),(1337,133603012305043),(1338,13023977845517972111420),(1340,38688873214956512337248288),(1341,102266795712559),(1342,139104060407995),(1343,38689020824942297481789462),(1346,113652604392412726822567977),(1348,1657386792527921231),(1349,1121523865061089449),(1350,136900540342417),(1351,20871905342),(1352,96768768688143),(1353,101166412439697),(1354,38689020838453646253965344),(1355,12617777209),(1356,1089974476467519658),(1357,100953939833753197487767566),(1358,9335151513212546416808),(1359,102815948341393),(1360,12617908381),(1362,4722645732437975711782),(1363,132506990731433),(1367,2535581007851665260734022372622370),(1368,12617908369),(1369,132503701921952),(1370,1139547607473193129),(1371,136347495669789),(1372,4169450606598625550368),(1373,1121528813870399688),(1374,1085496718383251629),(1375,103375480398456633684475911),(1377,1062978719844114637),(1378,1139547611298496696),(1379,9335142469174618374172),(1380,139100771664026),(1381,13355924648406880313355),(1383,1139544862318485692),(1384,1139539913509134509),(1387,3039575),(1388,70729097265498520244568235),(1389,213862662848611),(1390,693273019548548698589418889223),(1391,129205167038618),(1392,1094477526137757862),(1393,13282196222757367775281),(1394,1139543212648358057),(1395,136904701575337),(1398,111829918476942290041921591),(1399,1058442681200550027),(1400,127558852821209),(1401,12618090910408166268950),(1406,4722888963654916128830),(1408,12322888959833657434129),(1409,1139539913106366621),(1413,851280396406726710),(1415,12349472913),(1417,12765628834750780792858),(1419,103372086837060417840930838),(1422,13651113095330338922551),(1426,114912589840528),(1427,6899906535768877908119),(1428,1121523315976298665),(1429,8966135548799832473746),(1431,103365838373009),(1434,1139544860371943580),(1437,4722888963653842223154),(1440,29922832695026112912244742),(1441,132503702012077),(1442,792729753027199111),(1443,134706416558269),(1445,9150666051479267565734),(1446,96768366010528),(1449,11585118260682304167978),(1451,9335174031210683580598),(1453,693273020434118520415205924886),(1454,12322888959833724805134),(1457,1085496717980573866),(1458,1504264403250921486),(1459,156546505472354227302322950545310788698118),(1460,9150639005139740311727),(1461,15772459210),(1462,6863008530825745580095),(1463,102266795933759),(1464,1026917483809177768),(1465,1589834447854387250),(1467,102266125484090),(1468,15369699448),(1469,9187505471139035340972),(1470,846779546095444138),(1472,9335142475223409205418),(1473,1139547061408858300),(1474,9298244509318241452204),(1477,128652524994593),(1479,136905372278944),(1480,1094503917571063974),(1481,1094503917638443174),(1485,16913465473),(1486,136900943093920),(1487,1139539913509036205),(1488,842269349196808334),(1489,16106864721),(1490,127008962429102),(1491,27506309392519592814026778),(1492,1139543212648112304),(1493,37782916756028488824365081),(1497,27717009467),(1498,6863008546769201127487),(1499,837769597793140799),(1501,4746544415960542909805972800405518),(1502,16644055118),(1503,9298280541963685331113),(1504,136350985945217),(1505,1139543212648366256),(1506,1085494517749383337),(1507,1117025210618675329),(1508,136355616530561),(1509,9150639005139001679915),(1510,12322906976431257542726),(1511,12322906976431257542670),(1513,128104850071694),(1514,1121521663957368967),(1515,16644055130),(1517,8929070911221920907410),(1518,100067235807295),(1519,16912711773),(1520,9187577555674530676905),(1523,1080963977804906559),(1525,8486322008206566809616),(1526,1139547611231781052),(1528,729166),(1529,316944992217342822267111079953),(1530,128649974718551),(1531,133048558100567),(1532,139100570378413),(1533,1121524962492252266),(1535,2040037),(1536,70730683680984159992774825),(1537,132503366410294),(1538,15570763865),(1539,8634098640380251963559),(1540,100067437584438),(1541,9187564045974489211056),(1542,6863008547870659149887),(1543,837769598128742463),(1544,96768767614991),(1546,100954161428869262558674958),(1549,1135033558256771143),(1552,837766849215430714),(1557,1558295504352665629),(1559,16241279065),(1560,87971266150423),(1561,1932114615060856912),(1562,1139547611231649980),(1563,133048557641745),(1564,133051376877601),(1565,1089971176120139839),(1567,1058448728514699406),(1568,4722848400468722704410),(1569,16241401970),(1574,102816552181823),(1575,38689869393186286123597850),(1576,12765664863547799822362),(1578,76473450479740094089068732),(1579,127558852821201),(1580,199018785882147),(1581,12550791341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2048910 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5bc02d842312fd 0xcf42df8b9109f2 0x254448e807b0ad6 0x1acc35a83d5127a) (w 0x107c0688469013a 0x11ec2ec803b026a 0xfbe01d876a80b7 0xfba141c283002d)) (q (w 0xec14187f900b6 0x16e2238177002a 0x4d420f80d10139 0x108e1ef876b07df) (w 0x5401d87f9104a 0x541414451888e 0xc5618a81e48967 0x5402d828308a1))) (q (q (w 0x19c117405b82ee 0xd1c0cd826504ae 0x3441f7838314c2 0x1d543bc83bf083e) (w 0x21cc00b8131027a 0xec02d8807103e 0x5dc00a804f0bb2 0x99600a8019088e)) (q (w 0x9943e2805b0031 0xa0c3cc405b802a 0x99600a80170276 0x9e45798ad7139d) (w 0x30ca13cc3df0502 0x239c389871b0096 0x1af42b682790b42 0x6422385d9104e)))) (q (q (q (w 0xec00a87f90f5a 0x9e62618b768097 0xec412804b1166 0x12e2db813b02ee) (w 0x9e609d8b2904f1 0x130c5bb835308bd 0x12c23d82790276 0xec132878d103e)) (q (w 0x12e02d817709be 0x4f41068b4d0305 0x2c00a82310102 0x1a140688a7e80b7) (w 0xefc2ec803b0ed6 0x5dc02d87470307 0xec3fc8495088e 0x12c00a8019068a))) (q (q (w 0x111c0c1405b809e 0x641a2803b0ff2 0x60e00a804f0096 0x8345b6816d16ed) (w 0x1d1c118822715de 0xec02d8bb50306 0x8ba02dc177002a 0x47c100416d84b6)) (q (w 0x20c042898708fe 0x16c00b8a6d02da 0x5dc00a804b092a 0x7741a689288097) (w 0x1e341df807680b7 0x207c5508ab1031e 0xd5441184c900b6 0x208402785d9095e))))) (q (q (q (q (w 0x2edc11280190096 0x111c0bb80150572 0x2eea02dc03b0d0a 0x4c409e81df1396) (w 0x89400a87390a86 0x26c43208a5c82db 0x63c19e86b3103e 0x208c1de8a7f08ca)) (q (w 0x111c342805b02da 0x643b58bb701a2 0x1fe40bb85d90572 0x12c4108379002a) (w 0x14fa02dc04f0076 0xc6403b82e314ea 0x8943c689df161e 0x5dc02785d9144e))) (q (q (w 0x12c41084fb00b6 0x23bc18f416d8076 0x545db822b0a4a 0x5dc2db816d82da) (w 0x1b0c4ba418380b6 0x16dc0c188230466 0x16c02581770076 0x54264814c8307)) (q (w 0x5340b68822829b 0x5dc2db805b0306 0x191202dc03b0096 0x4ec171878d0d7a) (w 0xec18f83190262 0x208427d805b029b 0x2dda0b6c03b0096 0x5dc0b6822b044a)))) (q (q (q (w 0x12bc089416d8076 0x1dac2a181838552 0x2c3c0a6874709f2 0x5dc0b688230466) (w 0x16c41380150ff2 0x12c5b4414d8076 0x53402d801502ee 0x324062866c80b7)) (q (w 0x24c07580ed00d6 0x121c00080390982 0x8ac112869680d7 0x17ec50681770096) (w 0x4ec5ef846b0d72 0xe3410881310bb2 0x16c00b813d0a56 0x73a049c5b7002a))) (q (q (w 0x2bc07f818b05de 0x14dc2e2801f008a 0x10e462c83f509ce 0x25445e68bcf1626) (w 0x260449089b10bf6 0xec35986b90d6a 0x12c0bb81eb0bb2 0x14ac1c6813b17be)) (q (w 0x5402d8017027a 0x13c1bc84870b6e 0x3fe4a3804589f6 0x4c4025804f0cbe) (w 0x16c00b813b17be 0x167a0a6c5b7002a 0x4ec5ef813109f6 0x5402d8017009e)))))) (q (q (q (q (q (w 0x12c32f816d8b6e 0x1140b6414d829a 0x12c2ec877b08d6 0xe3409d8bdf0262) (w 0x16c00b813d0a56 0x2b72022c5b7002a 0x13a066c5e9019a 0x4ec5ef813101fe)) (q (w 0x16dc00a805b002e 0x2bc07b83a881ff 0x1a8c53c8a45152a 0xf92057c04f0bb2) (w 0x12f460a857d00de 0x14ac1f8867706ae 0x3320e7c70f090e 0x73c5d380f30222))) (q (q (w 0x17dc057837106f6 0xbc4177818b0be2 0x1764322867b0b7e 0x13c295838d0262) (w 0x20242438045029a 0x1afc30b88350f92 0x1ad44a886b31302 0x4f43ab879b0a7e)) (q (w 0x4ec5ef804b01fe 0x16dc00a805b002e 0x33601b8114815f 0x54c2bc835f0989) (w 0xa84061811701da 0x17d436985f105ae 0x121c2f685e90be6 0xf6c1af8aae81db)))) (q (q (q (w 0x32421d82ef01ce 0x4c407989ad0182 0x1f244048045029a 0x1afc30e8617106a) (w 0x1e6c29f86b31242 0x12c07f813d0eae 0x16c00b813b17be 0x30605785b7002a)) (q (w 0x13c1bd80f70d45 0x53406080ec81cf 0x185c41a87c91012 0x14bc06685050a0e) (w 0x14fc35f860d015e 0x39c022875717be 0x12c09d80ff0f36 0x13c09e852b071a))) (q (q (w 0x16c00b81310b6e 0xa9403540c1802a 0x2bc282852f0182 0x14fc35f860d0c2e) (w 0x1f2441a879b0eae 0x4c402580ff1012 0x14ac1c6813b17be 0x16c00b804f027a)) (q (w 0x1140a685b7002a 0xb5c061808e80d7 0x1c9c06485e90be2 0xcf41e240018002) (w 0x1bc1a480251116 0x1a5c4d685e9006e 0x226418c84bb05c6 0xa0415082a90be2))))) (q (q (q (q (w 0x2604000829f04fe 0x141410f86170c3a 0x1afc35986b70a0e 0x14fc55c80e70b76) (w 0x20d443b879b0eae 0x1ac0b688090f92 0xe340498045029a 0x12c0bb804f0a56)) (q (w 0x4ec5ef813d0262 0x16dc00a805b002e 0x22645df83148003 0x21e414f82a912ea) (w 0x34400c40258466 0x22540128727006f 0x5c09e88770eae 0x2f4c1264045802a))) (q (q (w 0x82c0d98b8500d7 0x5dc2db82330bf2 0x2d6a047c05b0096 0x140c2f880370542) (w 0x23c43d82d71756 0x19c00f80f30bd2 0x1145e68bcf1626 0x12c0bb804f01ce)) (q (w 0x42db813b17be 0x24844c086bf0c2e 0x5c09881ff0d66 0x1d5a049c01500b6) (w 0x4f4025804f00ee 0x1de00a805b002e 0x202c54d8067011d 0x7fc35989810126)))) (q (q (q (w 0x1dc1df80010096 0x16c00b8131009e 0x107c00c408f802a 0xb5c08c4093802a) (w 0x7c28485e90be2 0x29e412b866301e6 0xcac1b880610d46 0x187435c80e7011e)) (q (w 0x4c42ec846b0d7e 0x13c03b83bf0126 0x5400b813b17be 0x1f22047c5b700b6) (w 0x2560a18147012a 0x2be1918bcd1069 0x26044d88095011e 0x1dc1df846b0d66))) (q (q (w 0x4c4025804f0bb2 0x16c00b813b17be 0x1e6a047c5b7002a 0x1e143c7873d0086) (w 0xdc15280ea8087 0x7c07980070c46 0x13c5e68bcf1626 0x19c058400782a2)) (q (w 0x44c1b8889904ae 0x225401280450466 0x7ac003880910f2 0x39c01c8151030a) (w 0x185c01d813d0086 0x1acc49089810d7e 0x2f7c02783bf08d6 0x5c09885d90276))))))) (q (q (q (q (q (q (w 0x1acc4c080af002a 0x23c1df846b0126 0x176401d804300ee 0x4c40258177009e) (w 0x5c09d8bdf027a 0x42db801500b6 0xa7c47c829a803f 0xc5405889750f02)) (q (w 0x82c0d98b8517a6 0x1d84107823300ce 0x1ddc3bd873b0efa 0x4c40258177003e) (w 0x16c00b813d0276 0x7e00085b7002a 0xaec2b583690141 0x55425d85bf07a6))) (q (q (w 0x15245c284f9073a 0x9600a85b70a86 0x17c2638039000d 0xd5c2f680370da6) (w 0x2f34049806f01e6 0x1df41bc820f040a 0x7ac41b88951016 0x7c243800102ee)) (q (w 0x1afc30b86b901ce 0x1adc45d89211302 0x11ac35989b1012a 0x4f40218077077e) (w 0x16dc09d8bdf0076 0x16c00b81310bb2 0x1e027804b002a 0x254400382330049)))) (q (q (q (w 0x1dc1df846b0d6a 0x13c2ec803b0086 0x4f4098804b02ee 0x16c00b813b17be) (w 0x7c25785b7002a 0x7e119810e800f 0xc7c55981a116e1 0x178418840258bf2)) (q (w 0xf3a01cc0070b6e 0xc7a021c0070bc2 0x694105812716d2 0x8ac13a40458c12) (w 0x543048045044a 0x50c0a384e4808b 0x35c1f980e88097 0x1be0df81aa80bf))) (q (q (w 0x6452800110d9 0xec41282dd05f2 0xc18687f280ef 0x22041698015101a) (w 0x1dc01d88250a56 0x401d88251592 0xb6400a8a988003 0x401d882505aa)) (q (w 0x22940df85528007 0x21b41028007112e 0x4f43f9879f0eb6 0x203461d830d0276) (w 0x40778003002a 0x225a000c03b104a 0x47c436822f040a 0x1e7c01d882501de))))) (q (q (q (q (w 0x30ec09e875b0276 0x203418687f30466 0xe000889d002a 0x1de452800710d9) (w 0xec412800312d6 0x256068828e811f 0xb442f88dd111e 0x25d423c852116f6)) (q (w 0x220416981bf0366 0x1dfc04782330262 0x4f401d88250556 0x227400a8c3b101a) (w 0x2b2403b40018002 0xc01d88250002 0xc3400a880c8003 0x228a000c0010fe6))) (q (q (w 0x2fdc09640038cf2 0x2294000886d10be 0x2a2016c1091592 0x213442f875b17ee) (w 0x4097813d0efe 0x4d43cf40779886 0xc7417b8c38811f 0x103c131802d0262)) (q (w 0x49c03b402d802a 0xb6400a8bdb016e 0x220401682d30062 0x28600a8262805b) (w 0xd1c19f8a51099d 0x1dfc436837b06e2 0x217c1de8b650762 0x203443f87d1109a)))) (q (q (q (w 0x42403b8067002a 0x310c479868f033e 0xb444e80a1016e 0x251c426402d8002) (w 0x1de00088f3122e 0x1dc436869f0cc1 0x1de621889d005a 0x1dc047c69f011d)) (q (w 0x10b203bc77f005a 0x11041c382f9126a 0x2be17b81288143 0x2292047c08f0efd) (w 0x110422388970582 0xc84155846b179e 0xae400140b7909a 0x2ac458780a113d2))) (q (q (w 0x2dc12180af027a 0x23cc3478917011e 0xb43f9800110da 0x2a5a001cc4300ee) (w 0x1f4c14488cd05c6 0x176c4a181f903f6 0xa7c144828a805b 0x84418e831f05c6)) (q (w 0xb62ed8651005a 0xb41d780fd0dd5 0xb60cd88f30d1e 0xeac528844508c9) (w 0xcfc1a3802d00e6 0x2fdc068807b099e 0x20e43e881310efe 0x67c00a880d10fe)))))) (q (q (q (q (q (w 0x217c00088f3122e 0x20944368c43109a 0xb203bc7f30006 0xd1c22483ab09d6) (w 0x133c52188d30706 0x1dfc5fb80d100f6 0x203443f88390fa2 0x4479819f002a)) (q (w 0x310c426807710be 0xc41287f310da 0xb6119820c8007 0x151a03bcba918a9) (w 0x255a047c38104ba 0x234a050c155032e 0xefc6218001185e 0x2292057cc37109a))) (q (q (w 0x112409884a1158e 0x450882b3088e 0x1dfc436884d0006 0x1482000c85f17ee) (w 0x4f41848b0f0326 0x1d6c0408a17046a 0x444e8003015e 0xe040820c8003)) (q (w 0x12aa023c077008d 0xab203bc19d0322 0x1c3b940af8012 0x100c5c240b78f06) (w 0x30600a82330d86 0xb2a061c17105bd 0x19442ff89fd06b6 0xedc23240cd84a2)))) (q (q (q (w 0x48c3be40d7888a 0x3a62f285e70f02 0x1dca075c5e10f06 0xf4359892118a2) (w 0x3bc098873b0002 0x21447e896a807b 0x257401440ed823e 0x3b4106402985f2)) (q (w 0x316c5be81bd0052 0xa617c831d0632 0xa411582250591 0x3b611582c88053) (w 0x2dc40c981270419 0x25740768319063a 0x6cc5c040ed85f2 0xa600a802901da))) (q (q (w 0x119a076c5e71015 0x193c48b80e9083e 0x3ce00a80ed050e 0x3b407980d101d5) (w 0x2dca079c0150bb2 0xd045ee846b07be 0x276c1c6803301e6 0x40aa896b048e)) (q (w 0x15ac23c87870032 0x11044ae80310262 0xc6414f8b830b4e 0x77c53e82f903b6) (w 0x545c081b9120e 0x2fcc3ee40f38052 0x20243a287fd1002 0x2f7429d803c81ff))))) (q (q (q (q (w 0x4c4000809917ce 0xe34098801901fe 0x179c29d886a807b 0xe3401e80ed01d2) (w 0x4014801913b6 0x110409881b90f0e 0xbe44ae803101e6 0x545c081df14fa)) (q (w 0x76c2c18402807b 0x3ce17c8015120e 0x5418e80e31449 0x48451540ff85f2) (w 0xf601e80f301fe 0x160c043850b0091 0xf417c895d002a 0x41433440498246))) (q (q (w 0x12423c82f9002a 0x1dc0e88ae681e7 0x3cc20482c9156a 0x1de024803d08fe) (w 0x6640ce84050b69 0xbf41648b35156a 0x116a079c2f912ba 0x98c00781c71586)) (q (w 0x2a6401885970812 0x1dc17e80f30b8e 0xa417c895d002a 0x21aa03bc049007a) (w 0x4ac00e40f38bce 0x29600a87e7014a 0x3fe39d867b0ef9 0x2a6416e895d0475)))) (q (q (q (w 0x41617c8049002a 0x202c43588f10a75 0x112c1ac8a008213 0x3fc08485e70cf6) (w 0x640008c05071a 0x145c032811d0262 0xb6400780b3038e 0x84411e810504c6)) (q (w 0xc455a8199033a 0x29f427c82c91532 0x54091804900ee 0xf401482f912ba) (w 0x19600a8a248093 0x202a03bc04905f2 0x201a059c77d01a2 0xa3a07fc7ed061a))) (q (q (w 0x8741df80710d8e 0x3fc09e834506b2 0x3fe0988015009e 0x3fc074813111a5) (w 0x6402488dd00ee 0x1dba074c029002a 0x4f439d80e9077e 0xefc3fe40e980ee)) (q (w 0x26443a288d3002a 0x3fc09880e901a2 0xa400c804911ba 0x3a603b8015027a) (w 0x24641458b010529 0x104c35286a10ca2 0x213a082c165068a 0x110410341118552)))))))) (q (q (q (q (q (q (q (w 0x2ef442784690b42 0x193c32389170e26 0x59408281110516 0x237407f801d0262) (w 0xa400a80190092 0x44603b813d01d2 0x266c3aa80a9108d 0x1dc07f813d0222)) (q (w 0x5400c804911ba 0x4143b741118052 0x4443bc80e9027a 0x237403b80ff003a) (w 0xa400a80190092 0xd141df8a6081ff 0x4f43a287fd020b 0x3a407f8991100e))) (q (q (w 0x6446e80770262 0x1ff2074c0150092 0x15bc1fd40ff802a 0x32c2068a4d018a) (w 0x270a062c347067e 0x445f8b91032e 0x112454d8411018a 0xcfc1a388010336)) (q (w 0x24f449683b1067a 0x11b435986b71302 0xbf43c58991077e 0x3a401e82f912ba) (w 0x644a688030f52 0x1c43b48049101e 0x3fc01480150fba 0x543a28a250262)))) (q (q (q (w 0x1da062c04905f2 0xf4a062c0c5027a 0xe740c980cb949e 0x8fc2588aa70632) (w 0x4f401e82f90592 0x258c23440ff81d2 0x11a44788111946a 0xc344794113922e)) (q (w 0x4c417c82dd014a 0x2cc4788194814b 0x4565ee87108167 0x1d8c3b080f711f5) (w 0x29a42ac80d501a6 0xf7c5798937099e 0x446e8019022a 0x1dcc4e2886e81ef))) (q (q (w 0x281c2b5855707be 0x1acc49e80f70882 0x137c07484950222 0xbe4014803d0b1a) (w 0x4f408987050e36 0x269c00080b3018a 0x4c407f804911ba 0x29412380150032)) (q (w 0x257400c82fd0226 0x31400a802905f2 0x269c46e813d0262 0x12600080ff0092) (w 0x298c0c8819d1725 0x2ba052c47b0cce 0x2b2453181c70322 0xf401481210cce))))) (q (q (q (q (w 0x29415f80870aba 0xa417c80490592 0x1dc07f80e9007a 0x48c2f38a048053) (w 0x2f201ec9b31796 0x178416140498bce 0x1f6a01ec1eb007a 0x48c5c780778bc2)) (q (w 0x66416440879566 0x2e6c17c831b063a 0x2a62043cab3010e 0x269c17c831d00fe) (w 0x5401e80871406 0xa45014087834a 0x224a057c03d014b 0x178441e40b38bc2))) (q (q (w 0x178444340bd8246 0x3a62f0875e818b 0x3de01e80291735 0x149a088ca2b00ed) (w 0x101c218832f06d2 0xc4c26a86290b5e 0x48c16f8a2b0222 0x21c01e81a50242)) (q (w 0x1da01ec0af01ee 0x8e403b408785ea 0x3dc0918111847e 0xa3201ec03d015e) (w 0x22dc48140af806e 0x178440840f782fa 0x12bc2d74115802a 0x8fc03b411781ee)))) (q (q (q (w 0x4440918bc08233 0x1bb2088c23f0472 0x444501411d8926 0x98c00789cc823f) (w 0x1fc00a800f9532 0x544d3807f04c2 0x44608f811103d6 0x129c4cd8345004d)) (q (w 0x13942098471067a 0x193c27c86df033e 0x64c14385430c9a 0xaec46e80d10342) (w 0xa7c4c885d901d6 0xf409180150032 0x1240888319048e 0x194401b82868253))) (q (q (w 0x5d423884e50dc6 0x13e4052825f017e 0xa7c12385d917da 0x3ac00a80ed0092) (w 0xa4130412b934e 0xf400a81290256 0x17ba094c1110632 0x4f4074812b80e2)) (q (w 0x51e0948111063a 0x32a0a6c5d90c95 0x594059872d021a 0x4f40a3814d02ba) (w 0x2e6c08a82b900ee 0xc7418c829f1406 0x4a40888247007a 0x4462f288268197)))))) (q (q (q (q (q (w 0x1202094c5e11051 0x160c0ba847d09fe 0xc0412f8261017e 0x544d38a0305f2) (w 0x172407a86e4817f 0xbe400a8aa709f2 0x266c0b280ae81eb 0x196436f891f01ea)) (q (w 0x44416580eb0cb6 0x48c1308bc11322 0x542ec82f90602 0x3aa057c2e3048e) (w 0x542ec828d006e 0x135c1a6807681eb 0x25dc07a41479736 0xb8c12381290596))) (q (q (w 0x8fc5df40f5822a 0x59407a8087029b 0x2e6c08a81470166 0x32c02480bf015e) (w 0x5345cd40af807a 0x18d449d84ce8197 0x4ac0b285d903fa 0x542b483d50032)) (q (w 0x11f408a80af007a 0x3ac09e80e9092a 0x944095825281eb 0x4f407480f50002) (w 0x4540b282e30092 0x3d606580870252 0x247c0be8a6f13f9 0xb2c32d86590c6e)))) (q (q (q (w 0xa2a0a6c16504a2 0x169c3614151806e 0x2e6c18f80150dca 0x534000849508fa) (w 0x32c043812901ea 0x21e01e811505c6 0x32c04381e100ed 0x21c0a380b2810f)) (q (w 0x3d60578560810f 0x1a4064814516cd 0xa2c142814580da 0x1b444a1865103fa) (w 0x407b8903042e 0xa7c2d380eb01ea 0x90418c80e9017a 0x1dc0b281cb0472))) (q (q (w 0x132426a847d0166 0x12401e85d9095e 0x21c08a80c51736 0x1241d084e881eb) (w 0xa1410b8144828f 0x19440be81fd0516 0x3ac0a386e31286 0xc6407480bd053e)) (q (w 0x8e4120816508e6 0x296c03b80b30396 0x17642a684790772 0x12401e81eb002a) (w 0x21c5cd8115018a 0x45400a8036828b 0x18dc09581fc82a7 0x3ac0a9828b0c9a))))) (q (q (q (q (w 0x90418c80e9053e 0x59406580770472 0x21c08a803d0bb2 0xcec3e584128197) (w 0x5742558a4f067a 0x344328893b0516 0xa7c07586e30dba 0x43418c8019028e)) (q (w 0x7bc2fc854908e2 0x406580b314b6 0x7ac00a85d9028a 0x21c08a8b9b007a) (w 0x17843d1408781ea 0x3d6004817e8197 0x2f02086c51f1781 0x2d7400c412b8602))) (q (q (w 0x1c40fe86390d1e 0x17641da80bb01b2 0x51600a899102ca 0x51418f813d0661) (w 0x55c52b85470342 0x9c553899b047e 0x51e0438123007a 0x27ec0a9c1ed17ad)) (q (w 0x1524257866b0d92 0x8fc09180151322 0x5d61bc8bd682db 0x159c46e83d5131e) (w 0x5b41da81450b0e 0xf400a8019068a 0x1240138123015e 0x21c0a384f902ae)))) (q (q (q (w 0x3620a2c49508fa 0xb120b6c0711562 0xf42ec816d02ea 0x13e411f8049004e) (w 0x48c4c88165028e 0x4420bbc015010e 0x48c0bb82f9028a 0x48c0ba4145810e)) (q (w 0x12ac0c98b0e82ef 0xeb4038833d01b2 0x1b84347817707a2 0x17242b0847109ca) (w 0x12401380af007a 0xed4266814709f2 0x5144cd823f178a 0x139a0bbc0870246))) (q (q (w 0xf40b681750792 0x51c27c8049004e 0x5144cd8bc5076a 0x5dc11f80870246) (w 0x196c36f8152828b 0xbe408882510596 0x54091899105c6 0xd8c558833082a7)) (q (w 0x13920bac23f02ae 0x59423981fd0db6 0x5d425141778bb2 0x5dc4cd84cd178a) (w 0x423c815302da 0x8fc0a384f9028a 0x26440248027007a 0x51600a80870246))))))) (q (q (q (q (q (q (w 0x540a282031781 0x2702043c0870246 0x154a078c0f105ca 0x179c411414595b2) (w 0x54e2f3879c828f 0xb2a0b6c07f0001 0x179c0204175918e 0x5fe11b823d02ef)) (q (w 0x1bfc14f856b022d 0x1394192852d089e 0x18cc24389fb09d2 0x164c0be847301ee) (w 0x45e2f3888c81ef 0x212a0c5c50f0949 0x3e407941958bce 0xdac2d389d88357))) (q (q (w 0x5140a381ab02a6 0x6f604381eb015e 0xcf4075807b0031 0x67c0fa815d095a) (w 0xb4432d865d0c6e 0x3dc08b818b037a 0x542ec814704a2 0x11e40008211007a)) (q (w 0x2bc0a2808700fe 0x6ac168414583d6 0x9444628649124a 0xffc59a41bd81a2) (w 0x42c1890d186a 0x6409d8153037a 0x3ac0148147037b 0x51418e8319053e)))) (q (q (q (w 0x21c057803d002a 0x21c00a80ed0092 0x21c00a80ec828b 0x3dc5d28874838f) (w 0x1d4c4be821b0002 0x123443c887d103a 0x2bc01e81eb002a 0x71c0a282f9010e)) (q (w 0x160c5f0815a839f 0x1a45a0415b92fa 0x84c150801b0192 0x27f414681fd0aaa) (w 0x16bc0ae856b03ea 0xf42ec84d1094a 0x6e15c818504a2 0x139410982a10319))) (q (q (w 0x11cc07b844f09d2 0x20dc3ac801b022e 0x21c01e87cd10f6 0x179c0c280490b26) (w 0x1b7c48f870101d6 0xb2c32d86590c6e 0x11e40a3817704a2 0xf40e7815b0002)) (q (w 0xb8c2db8087015e 0x71c0a282f90602 0x5fc15c8b0e8037 0x514180808702ee) (w 0x280c04389a70036 0xf54277401b810e 0x11fc36b8318807b 0x161411c85151686))))) (q (q (q (q (w 0x169c26a833b00ee 0x6c0f584d30992 0x2af2043c4930246 0x14ec43840af8472) (w 0x3de15c80768193 0x6c04380af0b66 0x46406740878246 0x21c2d485a5015e)) (q (w 0x1da043c1230036 0x26bc18c41198246 0x2bc3e185a7072a 0x295a0a2c3350472) (w 0x144c0a2811909aa 0x16ba043c01b010e 0x466091808701ee 0x48c0a2c4d500ed))) (q (q (w 0x7745b141198232 0x46411c801b0632 0x1a3c39985ee82ff 0x11c424d86cf0032) (w 0x774279836f02fe 0x2bc25780150632 0x2cc0b28547076a 0x46428a823914ca)) (q (w 0x5fe09181150036 0x126c368865102a1 0x54600a85d908e2 0x193446b866b004d) (w 0x5402a800113fa 0x54423a8129010e 0x12bc059816501d6 0x145411c8a65015e)))) (q (q (q (w 0x48c08c801b022a 0x5400c817f053e 0x21e15c817680ab 0x21c2d9819d02ed) (w 0x2a840ed84f2815f 0x189421c815306de 0xf7c57687050d5e 0x1754000844101e6)) (q (w 0xff428c856b0b06 0x6400d80ed0602 0x280c0148147002a 0x30141a5411980aa) (w 0x54650c80010882 0x12dc34e8c0515e5 0x34450c800102a2 0x91407580f9033a))) (q (q (w 0x7ac2f5813d02a6 0x51c00a801901da 0x4640438a030052 0x142c051415180aa) (w 0x69c0c282b08147 0x34424582710286 0x68c4db814d02ee 0xc6c07c82e312f2)) (q (w 0x5942f5815102a6 0x412880190b26 0x6c08c80870146 0x3b45018029028e) (w 0x62a0a6c01500aa 0x3440ce89a508e2 0x2bc20b80eb02ee 0x4128814d022e)))))) (q (q (q (q (q (w 0x6c07681eb0146 0xa40a380150032 0x15408c80871406 0x19743578c2a815f) (w 0x6407683df13ee 0x54c07c82e3002a 0x21c05783190606 0x280c01481470232)) (q (w 0x158a0a6c05501e6 0x17fc16682470c4e 0xdb40b2849b0da2 0x286408b8471095e) (w 0x142c5ab858309b6 0x3e40ab814d0002 0xb8c181815302ee 0x3b407980af0632))) (q (q (w 0xa40a380150036 0x15408c80871406 0x25745e3804680ab 0x6c4d38ae50256) (w 0x2f5a057c0551736 0x25ac4c480ef087a 0x5f408e80530c66 0x11041088239047e)) (q (w 0x25742ea8047159e 0x144400a899103d6 0x27940d280af1336 0x2e6c4d3890f06de) (w 0x7da029c01b00aa 0x6c0f5805305f2 0x14e02a8b9b134e 0x46602a85e50f41)))) (q (q (q (w 0x2f5c07c808d059d 0xb8c01481110882 0x1b3c35786d10bfe 0x27bc52b84af0936) (w 0x5944d3801b0a22 0x14c23880151322 0xc0c08c80af1336 0x13ca046c0551736)) (q (w 0x9c59280710cae 0x27ac2c380bb01b2 0x126c3688943011a 0x122452b8ba9095e) (w 0x14442ec89ef047e 0x5944d3801b1736 0x5402a89911336 0x14c23f848d08e2))) (q (q (w 0x2f240234027815e 0x2e6c029848d004e 0x6e00d8055134e 0x744d38233011d) (w 0x269c08685d90036 0x9c0148160804f 0x6c00e89a712ea 0x5ac4a540278bb2)) (q (w 0x176400d801d044a 0x2fe414f81bc80a7 0x6c00e894b01d6 0x9c09180ed0bb2) (w 0x5c45f68261002a 0x742928053034a 0x51c00a85d90036 0x14940bb80270246))))) (q (q (q (q (w 0x48c2ec801b003a 0x9c09180a5004e 0x14e0918086804f 0x16bc02ac12717a5) (w 0xcdc1cd8b71134e 0x176400d801d0602 0x21e01383130b96 0x2362d7866f087d)) (q (w 0x7401385cd0311 0x23e04385d90036 0xc045b5808d16e1 0x176400d801d0b96) (w 0x23c04380270626 0x269c5e98bc2810f 0x7401383011782 0x21c046c5d90036))) (q (q (w 0xc040294087824e 0x14e043831f004e 0x14c5e08161134d 0x6c00e8087063e) (w 0x9c17c83010bb2 0x269c0b086ba80a7 0x24e45b882f9011a 0x6c00e830100a6)) (q (w 0x2c5a043c0270bb2 0xdc0b78c051432 0x64079820d17a6 0xd40cf80eb024e) (w 0x6c00e801501da 0x1ac2046c1230bb2 0xb3c00081a50a16 0x6ac046865d13ee)))) (q (q (q (w 0x2dec076814702a6 0x24e45b880870246 0xc04171801500a6 0x7401382f90606) (w 0x5da029c5d90036 0x14c043c2330456 0xc042ec801b003a 0x21c00e4053804e)) (q (w 0x9c18085d90036 0x2ac13889c0810f 0x121c01181af0352 0x12c1fa85590aaa) (w 0x1c041b0849f09ca 0x196c32c88d70dbe 0xb8c4fb81a312f2 0x9440ae84f9030a))) (q (q (w 0x5bc4cd804908e6 0x269c05085430c56 0x74043805305f2 0x9c09585d90036) (w 0x13942cc80448047 0xbe446b86df06c2 0x1162398053004e 0x165413885f705d9)) (q (w 0x50c0d483f10916 0x1c0c16585590aaa 0xb8c2db80450cb6 0x2f5a022c473004e) (w 0x1c1c2718559086e 0x8c02280cd0dc6 0x124171825108e6 0x266c0ae84f9030a))))))))) (q (q (q (q (q (q (q (q (w 0x2842a1862b02de 0x21c02982f9134e 0x4ac2ec801b003a 0x1b940004023804e) (w 0x301c2e48023008b 0x4ac05085430c56 0x741808087134e 0xbe402985d90036)) (q (w 0x652011c027002a 0x17a40d784e906fa 0x50415084250e12 0xf8c0688979118a) (w 0xc9c075801902ce 0x1b7c48f87010ab2 0x27dc32d865911ae 0x164c17185b7002a))) (q (q (w 0x2ca408b847304a2 0x176400d801d08f2 0x55c0ad80010092 0x48c05f830102ee) (w 0x6ac02980270046 0xc0c011812302a6 0x48c0764023804e 0x8e01180151322)) (q (w 0xbe40118123028d 0xbe40118111004e 0x943614023804e 0x8c5cd4025863a) (w 0x12e011811e804f 0xd42029c0231405 0xc745c78b7b069a 0x17e40138015063e)))) (q (q (q (w 0x6c00e80530096 0x12c10581270bb2 0x21e2ec801b003a 0xc7c18e81dd16f5) (w 0x8cc2fc8087004e 0x2362ec801b003a 0x9c011862900ed 0x1de04381dd00a6)) (q (w 0x1564205838900bd 0x22bc24c84e909ca 0x235c36f8615138e 0xa1c326864f0c92) (w 0x2f409881a501a2 0x4ec06580eb018a 0x72c14f813d01d2 0x4a41288543095e))) (q (q (w 0x2cc23981150366 0x8cc292817114ca 0x25d407b81b70092 0x6c00e802300ee) (w 0x14c04680870bb2 0x11400a8019004e 0x540d985430b4e 0x8c07b81b708fa)) (q (w 0x14944ba817114ca 0x74119808700ee 0x9c02985d90036 0x77c6058974808b) (w 0x176400d801d03ba 0x6e0228087004e 0x6c07b8145019d 0x8c50180270046))))) (q (q (q (q (w 0x30240f9401b8096 0x176a011c0150ffa 0x221408540278036 0x22642a2886e808b) (w 0x2144f940498036 0x12c4fa82748097 0xb7c02288fd010a 0x12c13d404585c2)) (q (w 0x114442826301b6 0x2e1ee82df0016 0x4448816310c1 0x91c4988701008a) (w 0x261c44c886f0036 0x21ba022c04508fe 0x11417c88a7000e 0xb84442810b0016))) (q (q (w 0xb7c17d82748017 0x12e62d8274808b 0xf04479868f0c79 0x1f41c7875d113e) (w 0x213c437804b000e 0x6c45381bf0016 0xad40df800b08f6 0x1160df804504ea)) (q (w 0x6fc02288ad0015 0x2c04286928017 0x11600a8c4c8017 0x11403383bf0091) (w 0x2043ae800b109e 0x1160db83668017 0x11ec23a84cd1385 0x12e0c88bc48093)))) (q (q (q (w 0x270c17b82b90e45 0x299c07783990362 0x1dcc47983790d5e 0x5c3bd87830ede) (w 0x6c5ff813104b2 0x1c945c789c280a7 0xf9c3d182f313b6 0x2ffc0988259002e)) (q (w 0xbdc0d8405f8036 0x2ffc098805f0206 0x14c09a8223083e 0x276c1b289c280a7) (w 0x14c4b4869f07ce 0x2a3420b8a5280a7 0x6c0988b8f143a 0x187c163877280bf))) (q (q (w 0x107c5f8865f13fe 0xe3446586b308ca 0x4fc3a089ab1462 0x2ffc111805f1386) (w 0x14c09880150866 0xd3423e40778036 0x28242b589590dca 0x6c17181b50b86)) (q (w 0x23cc39086af13ba 0x6c5ef80531196 0x1f61f380150482 0x2fec231898313fd) (w 0x9a418d872512b2 0x1bbc390807d060e 0x1dc1f38bdf1196 0x14c09880150866)))))) (q (q (q (q (q (w 0x17c4e140778036 0x17e5ff81310986 0xf9c03e8307165d 0x14c03b813100be) (w 0x16e02d882880bf 0x17c03bc03b16de 0x11e202fc053002a 0x1f655d8a650a2a)) (q (w 0x23ca040c1dd0061 0x30c446640858036 0xec02e825101de 0x1fc25f405d8036) (w 0x4ec011805d0002 0x17ac1818aa1053e 0x8f43a3405d80ce 0xc0440a8b7700e2))) (q (q (w 0x196032807f85f2 0x2054038813d0e8d 0x9044aa40878052 0x1fc40a80710e8e) (w 0xb240718064811b 0x21c046831b0332 0x265a032c01500fe 0x11aa03fcbeb00e2)) (q (w 0xc6c098838d17be 0x25fc03f8285053e 0x8dc08181e3002a 0x76c17a82db048e) (w 0x24c448f88cb0d66 0x21e00d830d0472 0x46a046c30b1095 0x1943af808f871a)))) (q (q (q (w 0x8e40468211057a 0x8dc3ab8023061a 0x174078873c8143 0x31041c68a0d0ebe) (w 0x2a940af88c702ea 0x176c0d686ef0bfe 0x1d5c05087471196 0x1d439f87510e92)) (q (w 0x72c108807100e6 0xc3411b8239011a 0x1e42050c01b0046 0x2834428805d01e2) (w 0x231c0ba8c41071a 0x2a9437785ff02be 0x20540d688cb0bb6 0x210c415830d011a))) (q (q (w 0x1a403688490f66 0x214202ec01b0e96 0x17415e8065011e 0x72c10880a11092) (w 0xc3411b8239011a 0x25fc000405d8046 0x8c0438ade80cb 0x29c39e408780ba)) (q (w 0xa7c18d81310276 0x21c3a388c7050a 0x24c4472891f096a 0x7840e582110b6e) (w 0x1cc1868239011a 0x8c3a4875100ea 0x25fc3aa801500fe 0x1c40f1805d03b6))))) (q (q (q (q (w 0x152a043c01b046e 0x21c3af8bed03a6 0x8e404681e10422 0x25fc3aa8023061a) (w 0x1c40f1805d03b6 0x8dc11c838d046e 0x17c40ea82ea810f 0x5940f88b5302ea)) (q (w 0x176c2ff825102be 0x1cea047c01b061a 0x1cfc047828d006e 0x247c12887490ea2) (w 0x28600d830d1262 0x1cec07280e11189 0x175450084410132 0x247c1c680a10ebe))) (q (q (w 0x454c87471262 0x1c40398075010e 0x78c0e58211002a 0x8e404681e103b6) (w 0x137c11b8023061a 0x125a038c01b00ba 0x2144136846f0b26 0x5940f8808f02ea)) (q (w 0x61c38085ff071a 0x231449885db051a 0x454c881504a2 0xc3404681cb002a) (w 0x1ecc421882b09be 0x6c3a5806900da 0x231c152876e80e7 0xa2c12382db102a)))) (q (q (q (w 0x1cc4bf807f051a 0x20ac18681cb002a 0x1d2c034806d1086 0x8c1868a8e80d3) (w 0x3443b7406d8036 0x8440368069107e 0x8c0f081db03c6 0x8dc038805d0472)) (q (w 0x1762b180008047 0x2034c5670001 0x23f4000406d88f6 0x1ce2a6847880e3) (w 0x11a203ac01b08d9 0x160c000407f8036 0x23600d85a2810f 0x14da047c01b0b39))) (q (q (w 0x6c29940a18036 0x29e00d85c4814b 0x11fa055c01b08c9 0x6c53040af8a9a) (w 0x2ee00d8a428167 0x240205ec01b1199 0x6c53f40bf8036 0x32e45f8000818b)) (q (w 0x233a066c01b1195 0x6c49840cf8036 0x36e00d810081b3 0x1bda070c01b0e69) (w 0x29cc00040e38036 0x18e00d806281d3 0x234a075c01b1765 0x15345a340ed8036))))))) (q (q (q (q (q (q (w 0x3ce00d8afc81e3 0xe9204cc01b0131 0x2b8400040f78a9a 0x42e2a688b28203) (w 0x2086ca190001 0x142c00041119656 0x45e00d863e822b 0xa9a08cc01b0705)) (q (w 0x6c45c411b8036 0x47e4e18000823b 0x9ba094c54d0f0d 0x604000412b8036) (w 0x50e22180008283 0x1c920a2c01b11b1 0x2a7400041478036 0x54600d868c829b))) (q (q (w 0x54e000801b0c35 0x313a0adc2af0001 0x99c000415f8036 0x6c2a683e882c7) (w 0x5ae5c9800082cf 0x26a048c01b0121 0x6c0c7409b8036 0x5de00d81d682eb)) (q (w 0x20bec01b069d 0x6c59d417f8442 0x61e4b480008303 0xf1a0c4c3c30001) (w 0x6c04b418d8036 0x63e21a8000812f 0x2a20c8c01b06ed 0x2e400040a98036)))) (q (q (q (w 0x15e02b80008173 0x41206bc01b01ad 0x6c08941058036 0x28e05180008037) (w 0x2024c0490001 0x17c000405380a6 0x17e2a6807c8003 0x92007c54d001d)) (q (w 0x5544de40258466 0x2004003881080fb 0x21a4003889a8227 0x20c0e08136832b) (w 0x1c3f340098012 0x2062041c7f7003a 0x2ea02dc03b00b6 0x3e40af4137861e))) (q (q (w 0xec01487f88347 0xacc40541a78226 0x1e2c22488008353 0x1e2c20b81368357) (w 0x36209bc1ab034e 0x2ac20d3caf31276 0xa0d5ca8d1616 0x1e2a001c16f045a)) (q (w 0x302418e41af826a 0x4d43a2878b0606 0x6c63b481310272 0x2aa0d7c1af0ed1) (w 0x91c02e41b38d66 0x118410a8a0c80bb 0x2b440480a70432 0x1c8436f816b097a))))) (q (q (q (q (w 0x29040a280cf0dde 0xc3ee80cd01c2 0x1fec3d4829d100e 0x203c46e88110056) (w 0x6840c9829f05c6 0x1fe45858185063e 0x30240d58a2505ee 0x1da409881390e8a)) (q (w 0xcb2056c1b1035e 0x152440383b505d2 0x67c2bb807d02d6 0x1ea404280cf0d1e) (w 0x64408802b0ff6 0x64c14f880f11ba 0x2b440587fd0362 0x2894585831f0342))) (q (q (w 0x4e43a28c090356 0x29043b481af0262 0xc7c46e880f053e 0x4e43a28c090356) (w 0x6c440881310056 0x1ba056c769035e 0xf7c0c0406f80da 0x64e46b80e0830b)) (q (w 0x11a0d5c2770495 0xa440f40478466 0x1a6c3b541af8076 0x1440e241b58ee6) (w 0x11c41b584f707fa 0x10e40da812f06de 0x1c0407780c70ad6 0x57c05e81810d5e)))) (q (q (q (w 0x1dcc1ef808501b2 0x94400a88f5063a 0x31e14f80518ed6 0x66406389930df5) (w 0xc0c2f5831d0362 0x4c43bb82fd002a 0x69c1288818818f 0x2cbc4d5412f817a)) (q (w 0x54098803b0866 0x132c20f812e8333 0xa40d880d10332 0x88c06380150606) (w 0x4e43a940c78882 0x3941a541bd8eee 0x39607c80d10d52 0x1d1a07cc0d1025d))) (q (q (w 0x6c4111802901ca 0x2c3a072c133002a 0x1164462823d053e 0x1e3457986a50ca2) (w 0x88c01486cd01a2 0x540d881350f2a 0x68a097c0c70c06 0x1dac3b9801511ea)) (q (w 0x4bc3b082230052 0xf9c06384410262 0x15ac02e40c7818e 0x4be257842e80bb) (w 0x5c03b83030331 0x20425c41338262 0x258455c80408103 0x12bc268841709f2)))))) (q (q (q (q (q (w 0x16bc2d885cf08ba 0x113404c40418852 0x11040b8820b0333 0xc4c15c85d30ba2) (w 0x4c400a8041062e 0x662020c1230052 0x120403981e9036e 0x171c22d86a70746)) (q (w 0x1ca0d8c44113a2 0x82c01984810a32 0xae40d885d502e2 0x5418b83130b4e) (w 0x1042c480290262 0xc6412d84d88363 0x27bc24241b78b92 0x6de0db85d50602))) (q (q (w 0x59c23887051639 0x105c09b8af10036 0x5400c8ae709a2 0x96c0cc401b871a) (w 0x6dc22080f10632 0x1042b581b10036 0x4c400a8123071a 0x4ec2b88127027a)) (q (w 0x4c40c6401b8052 0x10646e813b027a 0x1e3423b84230ff1 0x6c020803b16de) (w 0x4ec00a80190052 0x10603b818c8037 0x4f409d8131002a 0x1cc0168b4a81e3)))) (q (q (q (w 0x49409380b5128a 0x4ec09880f1031a 0x102016c01b027a 0x2ffc085825b0162) (w 0x4ec0988015005a 0xb600d8127027a 0x2994020c38d0131 0x2e84105807702e2)) (q (w 0x190c573824d04b6 0x54016841711ba 0x484093813d0262 0xb609d801b17be) (w 0x17a020cbdf0081 0x42c0dd81cd0472 0x2c6186811280bf 0x8e42a1836902d1))) (q (q (w 0x6ec264872d00be 0x4ec098810b0082 0x20c0588ba5027a 0x17e00a801b005a) (w 0x2c402f88dd0319 0x4f400d802d0106 0x6e00a81310276 0x1cec3b983bf0071)) (q (w 0x63420f89ff17e2 0xb61f380150032 0x12c406683b50365 0x90c58789b508b2) (w 0x5446e8a1112b2 0x1dca02fca1f17be 0x107c36686850346 0x2a7c1a689591422))))) (q (q (q (q (w 0x17c08584590482 0x6c00a8019143e 0x2ea02fc02d17be 0x1b0a05ac09903b2) (w 0x42c264834d0d02 0x237405d40f197fe 0x2d4134824301e2 0x17c0168bdf0036)) (q (w 0x17e00b805a805b 0xb600a801b005a 0x3c605681a90ff9 0x21c443782a91481) (w 0x6020b4c0d1034e 0x69c2b68a4104fa 0x1dcc3c1878107be 0x2b412441818ed2))) (q (q (w 0x6446e818102d2 0x20041a1881082d3 0x9043a74181815a 0x210404f87bd0152) (w 0x107c00a8019034e 0x5a4085818101a2 0x6c02f8019005a 0x1e43bd409f802a)) (q (w 0xbfc071836f1542 0x1bec1ef84471492 0x27c3b787730f06 0x17c01681690216) (w 0xb600d80150032 0x95449a844100a1 0x17ac14f82b90df6 0xa400a80190606)))) (q (q (q (w 0x31c05a40518246 0x68a03cc9350882 0x18643de8b770cfe 0x62c23881b4813f) (w 0xd426881370456 0x1e404f801515ce 0x6c09180510ae2 0x364380802d0052)) (q (w 0x68a028c0150032 0x1d843b9876b0892 0x5400c8051097e 0x14601680290036) (w 0x67460283e70319 0xc042b8809f072e 0xa418d831f0bd6 0x3c203cc0150032))) (q (q (w 0x2b94039409f81f2 0x27c09182bb0cce 0x6c03c829f083e 0x64028802d0052) (w 0x39408e4051802a 0x584001878d08ee 0x10cc4a58b77097e 0xac267893d0d66)) (q (w 0x645b783df0036 0xa4028803b002a 0xae45bb4003805a 0x252c01d80290006) (w 0x6c00a80510866 0x308418f4003805a 0xc3b5402b9296 0x14401d84330056)))))))) (q (q (q (q (w 0x5400d802d0052 0x34c06a8a4c8007 0xae48b807e8037 0x1d2016c4150109) (w 0x1d1c02789ab077e 0x1a442e840518076 0x219400388890ae2 0xec248849302ae)) (q (w 0x61c229851a80f3 0x24e4181845a80ff 0x27e19c833712ba 0x2894008800f00a5) (w 0xbdc34f83eb1542 0x540ac815708b2 0x2de2007c13d013e 0x3c05d84170856))) (q (q (w 0x27c3ed84470eee 0x2112007c15902ae 0x14e06686b3128e 0x111c029800f0379) (w 0x5640ab809f0fb6 0x3e03c887d10ca 0x1efc24181911481 0x2edc3ed88051062)) (q (w 0x3dc442815702b2 0x3c03f809f17fe 0x14e43e8845002a 0xa8c2cd8aaf1511) (w 0x72440288310f7e 0x55c0ac8bb70fb6 0x3ac3778713150a 0x1fc04f80f7103a)))) (q (q (q (w 0x21141de8015001e 0x2214029842710fa 0x574252405397fe 0x14c29489fd10ea) (w 0x3ac01387130ca2 0x1fc5ff888501ee 0x21f4007881d176e 0x123c0ac8157091a)) (q (w 0x3e04f8015100a 0x15042fc824307a5 0x124424783370666 0x24fc046400f801e) (w 0x3c00940538822 0x36007800c8027 0xba03cc00f17a9 0x3c0f2402f801e))) (w 0x236007810680ff 0x9ca04fc00f023d 0xb5801e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1135044010999431201),(1,1892467),(2,792729753094529159),(3,8389353535),(4,1058472368484507787),(5,1116995523670302840),(6,11544100999),(7,229),(8,15771992232),(9,11544101011),(10,183),(11,102816552321087),(12,1491030),(13,16617195862012337906097615702759587863),(14,11677450286),(15,9298244509318241542319),(17,97318389276687),(18,9298244509315221545120),(19,3539006),(20,2072763),(21,235851418894368),(22,391858252256100374),(23,828762948294205575),(24,125356943433888),(25,8560329705972183711912),(26,136901010202784),(27,100059249319959),(28,702630267454095392),(29,516155),(30,1932160244524965910),(31,255042247670909146303851315217),(32,9298239962831754084384),(33,68725584298016),(34,9298240006267967234221),(35,9335137998015148032175),(36,72846451650961773337993330),(37,1085494517749325991),(38,842269899086971035),(39,639039),(40,1585369333080195135),(41,36573843362474465589395478),(42,128104850071713),(43,1058472917166243954),(44,11879686225),(45,16912957503),(46,115456573587507),(47,138550680223807),(49,34760417753075723381891134),(50,1062978720179241074),(52,1099002567986659442),(53,1049464069248352398),(54,129208120270962),(55,76171182131349937167130738),(56,842271545871089778),(57,15705333875),(58,193519952724000),(59,138550948839487),(60,136901614207111),(61,1540278906014588953),(62,9298244509315087335593),(63,851283145722814632),(64,125355802558624),(65,16912859182),(66,3506238),(67,139104933027954),(68,1058449279075877039),(69,9298280512273448853676),(70,1139514622124294298),(71,1693419988130267224),(72,34759975013199154105229334),(73,729113),(74,255042247670913649905022271513),(75,4464634531777159290905),(76,50582904094752),(77,3800425643785434152982),(78,27808540869951695685419030),(79,11544100978),(80,1657386792527724592),(81,626472924366169032225384177778),(82,1657386792527921232),(83,1711436585126035516),(84,396360202078855185),(85,193520221225040),(86,12214255649),(87,15436898419),(88,138550679429167),(89,3247018814125625311254),(90,846779546028277914),(91,16911949848),(92,124257364795506),(93,50583440965664),(94,279253966913945622),(95,4464503913093844582425),(96,9298276038364058419375),(97,1067456478330552474),(98,3394597274163891191830),(99,139103052914721),(100,5111474264009975627830185374777369),(101,1058473471284658290),(102,3383358),(103,544999332492329016),(107,1585317102519705677),(108,3440702),(109,3407934),(110,8892389114797312303264),(111,544986138285834302),(112,3473470),(113,3948017612972844769342),(115,3357667744022092029963),(116,101167351881842),(118,48383880839200),(120,1080963972033134646),(121,522480785270915134),(122,8523413684433464967307),(127,139104395681953),(128,842274297670320242),(130,31133086873890274567962641),(132,4868228962203051000725886990549017),(134,1139547610493157490),(135,76171219020335034714685615),(136,8338874179505261527154),(137,138550679429174),(138,9335174026812368273522),(139,206716307021912),(140,391856603189739542),(141,106394770402078996147396640),(145,16980582641),(148,139104395567219),(149,1585405623943692320),(150,562999987106463776),(151,13577853045690468229200),(153,100066094735393),(159,11611119761),(160,9335174021861411725426),(161,76473745650164369412382834),(162,544992735422562360),(163,1080949678650622014),(164,1121499123901980838),(165,94018043199622),(166,9335151508811345625202),(167,1121499123834757255),(168,414381199000584218),(169,563012631691485213),(173,75264155509046467114639474),(175,4243165518152533000218),(176,9335137971074227364009),(177,1058472917434712178),(179,56219293755074361759817760),(181,1058473471284396146),(182,76473745650166568704155762),(184,15906201768),(185,128649974259741),(186,264950301641537241042660229199),(187,481939041164967978),(188,7584030801),(190,1585405613138640928),(191,134155587002482),(193,8596727708541870350353),(194,4280162589091381624882),(196,1139547609687761010),(198,702640712613085216),(199,1139547609419292786),(201,2940990),(202,138554169442367),(205,2028466291749516073564784185065478),(207,3514711),(213,139104395567159),(215,139103656788031),(236,16106856529),(247,9298244509318174761137),(273,704545),(276,132506923163821),(279,1058448728581857422),(288,12617883793),(295,465522895143708307142464802077541291606022),(327,31133086873890826404233238),(328,299615645461891783584133873686),(329,16712081577),(331,34155954829757058545614870),(345,508955141706596384),(371,108202661326189092844003375),(377,10470006877),(394,8412566580757211185313),(425,1085496718316552367),(434,16711491729),(441,56523739179593322934091839),(442,1139543212648333538),(447,103371643899028217363316815),(454,16107307089),(456,71032878224385271357874344),(457,126034501605920164077453324),(459,12349415569),(463,12323560080301177667598),(486,125355869667495),(492,132506722107537),(499,10470162465),(502,11812577437),(503,27808503953935104232103961),(508,16912195662),(510,139104597401773),(512,86),(526,4665404862538723675837768451358734),(532,136905574031544),(537,100067236380735),(550,102266796621887),(555,563013731203137596),(558,139104597278893),(570,1085496717980688557),(571,102265051127866),(574,15705358563),(576,15235121320),(596,9298244509318174343337),(601,1058472918575865919),(607,139104865222813),(609,96218878574749),(615,1540278906819895321),(619,1135039612953878697),(622,9150666051479267508390),(624,702628066148712473),(629,10805190684),(631,1932092624492707862),(634,13651153631026661310546),(657,9335174016363987919017),(658,136901815558313),(666,79170810601488),(670,103367400792108542871592982),(703,13724936101522781667380),(732,1085495067505197165),(734,138548129538064),(747,1040455770481967273),(751,103371643597288141908271126),(757,16980050077),(765,3481969),(769,16979959953),(783,16107044953),(808,3547447),(815,15704342617),(819,127008761127081),(825,14942313105852063088706),(830,126455381295206),(834,12482977850),(839,3514703),(842,132503500464273),(855,3514715),(861,12349472911),(862,136351924822074),(866,138554169442397),(870,10469711900),(888,132502896590993),(893,11544100888),(896,3449203),(906,6040526935),(907,1777869),(911,13577366650333239771215),(919,129758144512204),(924,132506721820832),(928,132502762291357),(990,11544100954),(992,9335151511563212128460),(999,16617114724944771795730637837180223498),(1109,1504264403250921542),(1117,3449209),(1131,3481959),(1134,2031705),(1140,70727916529743920173146144),(1143,1135011022429847713),(1148,991321),(1163,3514721),(1164,3481935),(1165,126450683027543),(1172,8597218666330316988586),(1178,139102986281120),(1181,3449175),(1182,3383639),(1188,1134986278518628433),(1189,139099966382240),(1195,8633913992795529773222),(1197,14315123807345938333762),(1199,1053944579802652841),(1208,102814740168794),(1210,132503769120943),(1213,309519165923766793321067053073),(1216,3383631),(1219,1058470169796796554),(1231,102816149790859),(1241,12483674158),(1258,9297996783847187251356),(1260,12617973917),(1261,12550774929),(1271,139103456174248),(1277,3416427),(1279,16912449625),(1285,103371643597287042329468950),(1287,3449191),(1288,508957341333971006),(1294,136903694557344),(1301,102815948423322),(1304,138548129538081),(1309,136905573990569),(1316,562999986703908926),(1318,2028466290842674116885172300431366),(1320,2028466291749516060052333485178886),(1322,100063276326966),(1325,623997044324487282064853745838),(1329,139100771778736),(1330,1121528814205984944),(1333,132505111208096),(1336,136128068501602596246709990553058151620614),(1341,102266795712559),(1349,1121523865061089449),(1352,96768768688143),(1353,101166412439697),(1369,132503701921952),(1371,136347495669789),(1372,4169450606598625550368),(1375,103375480398456633684475911),(1378,1139547611298496696),(1381,13355924648406880313355),(1384,1139539913509134509),(1389,213862662848611),(1393,13282196222757367775281),(1401,12618090910408166268950),(1408,12322888959833657434129),(1409,1139539913106366621),(1415,12349472913),(1427,6899906535768877908119),(1428,1121523315976298665),(1441,132503702012077),(1442,792729753027199111),(1463,102266795933759),(1469,9187505471139035340972),(1477,128652524994593),(1479,136905372278944),(1486,136900943093920),(1487,1139539913509036205),(1489,16106864721),(1499,837769597793140799),(1505,1139543212648366256),(1513,128104850071694),(1518,100067235807295),(1519,16912711773),(1530,128649974718551),(1532,139100570378413),(1533,1121524962492252266),(1536,70730683680984159992774825),(1537,132503366410294),(1538,15570763865),(1542,6863008547870659149887),(1543,837769598128742463),(1544,96768767614991),(1549,1135033558256771143),(1567,1058448728514699406),(1579,127558852821201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2048910 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x372069c00f16f5 0x3c1e640dd801e 0x3ae007837481cb 0xc207bc00f0629) (w 0x3c0244031801e 0x11e00780468093 0x202035c00f00d5 0xbe4012400f801e)) (q (w 0x104a012c233063a 0x10f40cd83a701aa 0x67c23083bb02a2 0x2992040c0850d5e) (w 0x13d206aca5b03de 0x2d0a07cc3270652 0x204c07c809f0576 0x3640bb8701035a))) (q (q (w 0xca419285b709ae 0x137c2c9830d04ee 0x344210805281f3 0x25d43b684af053e) (w 0x1f84119807f021e 0x20b441e84d701f2 0x14e26f83270052 0x5c451581211565)) (q (w 0x7c01980d50902 0x20ec09184c909ae 0x7e26f827700a6 0xc944d981ad02ed) (w 0xce409803b0652 0x82c03383b31055 0x2140bb868f034a 0xec19483250646)))) (q (q (q (w 0x7c40980330466 0x69454883b2803f 0xc8c04281770d1e 0x1db2019c329064a) (w 0x12c0b5405381a2 0x11d4024801118ae 0x12600f883500da 0x20bc0758a491079)) (q (w 0x1b402488130076 0x7c41a8327064a 0xc8c016401f8006 0x20b4029882d064e) (w 0x260048986805b 0x1260b28193093d 0x246424f8c110765 0xc8c06c80e1141e))) (q (q (w 0xfa025c329064a 0x1d243b680d1083e 0x6fc3788131105a 0xc3440987e101ba) (w 0x20cc016803b009e 0x11541f7402d803e 0x20b441e876d0f1e 0xfe19380290276)) (q (w 0x7c41980250096 0xca012c233005a 0x8cc01288130076 0x96415802d106a) (w 0x943f0830d0091 0xca4191801f1066 0x9dc01f8016803f 0x175c07284dc804b))))) (q (q (q (q (w 0x1bc0df811515a2 0x94409402d80da 0x20aa012c0850076 0x20dc19283231156) (w 0x7e012868f003e 0x7e00f80150ff5 0x2fec03c80570cf9 0x53c00640258572)) (q (w 0x6e4017814a801b 0x5541c8402f8386 0xec01488188067 0x63c20b88410566) (w 0x3a40178b26807f 0x40414c897108fa 0x56c00680b9056e 0x21a2006c1550116))) (q (q (w 0xb8c117841f12f6 0x49c3b982f30e9e 0x4ec1cb822b0a4a 0x345ee805f0572) (w 0x36438885300b6 0x210400687150565 0x21aa006c03f10a6 0x1d3a006c00d0526)) (q (w 0xae418f823d0272 0x3600681310ee6 0x115c4288a111141 0x10cc17184171462) (w 0x16bc2b58131002a 0xc6c5ce819d021a 0x2e3c50e831f047a 0xbe098800d0572)))) (q (q (q (w 0x4b405d89491141 0xfe06686b300ea 0x2c41cb813b0319 0xe44ff4049802a) (w 0xe5c09d8049071a 0xae4017800d063e 0x2c401f40498526 0x1240ce823d180a)) (q (w 0x5415c802f001a 0xe5c0c640498526 0x298c181841714f6 0x63c0438ac50146) (w 0xae400a802f0092 0x13b410440498526 0x298c21489b30b9e 0x50408a81430146))) (q (q (w 0xa4c15c8015010e 0x2e740aa88ee8097 0x12402580830a4a 0x14c0938c3e80a7) (w 0x1240258083173a 0xd9401780408093 0x5404180b10526 0x10417b89d88083)) (q (w 0xdcc0a340418572 0x2f4c1068b45180a 0xbdc5ef8125024e 0x1041158b9d0a4a) (w 0x14d2020c2930572 0xfc0be861f0796 0x5400c80cd0d66 0x275201fc05b0526)))))) (q (q (q (q (q (w 0x10401f823d1526 0xae4017800d02aa 0x1c5c21487c0801b 0x124006818f010e) (w 0x4b2006c2b90526 0xe4435402f800e 0x4f409d88a1071a 0x208c00b80290262)) (q (w 0x1c417040398076 0x6fc07b8005009a 0x1600b899f0112 0x48c5e18183104d) (w 0x5bc0d7403f8076 0x2edc410895702ea 0x6ac01f80190d0a 0x1fe403b8b6f08ee))) (q (q (w 0xc7c1df813b0ed6 0xec1198b0f0e8e 0x5845db403f809e 0xec3fc81ab007e) (w 0x30201fc05b002a 0xc057800900aa 0x1a2004c029002a 0x23c1bf856b07aa)) (q (w 0xb4c005893d1176 0x2f4c23e86b30d6e 0x12a408d84af1252 0x237400480050182) (w 0x8cc02789750526 0x4ec09e81310052 0x5401f8019002e 0xc4c044807c800b)))) (q (q (q (w 0x5400b8233000a 0x2d2002c03f0052 0x5c00280f70242 0x20a002c015007e) (w 0x10cc07f80098162 0x1600a8005089a 0x2fe400a8c0d063d 0xaa406882908017)) (q (w 0xc0d7876b0d7a 0x144118019104e 0x5401d80290ff2 0xe3420f8094807f) (w 0x2c3c09880418ed6 0xcc5db80d3006a 0x1fe400c8005035e 0x54014844d0076))) (q (q (w 0x1245cf8c0c8093 0x113401f8003015e 0x113201fc0150052 0x6ba024c015181e) (w 0x2ca4098813d0082 0x113400c8005006a 0x5401d80290ff2 0x4c41e08166806b)) (q (w 0xc04120894b0e8e 0x640278035176e 0x1fe40028823089a 0xfc03980150076) (w 0x2fe201ac0290092 0x10600a81550576 0x3441488c01035d 0x2edc3b586bd0552))))) (q (q (q (q (w 0x12401a88270082 0x14411844d0032 0x5401d80290ff2 0xfe02d8035807e) (w 0x1cc0ca812f0945 0x219c37c833d0966 0xac064828f018a 0x34420f80910212)) (q (w 0x2408980b717be 0x4c409e813b071a 0x6401a803f002e 0x2d2015c005002a) (w 0xd60bd80f711d2 0x21c43af84fd14e1 0x2ae43ec8887073e 0x5bc01a403f8e3e))) (q (q (w 0xb409d813d0262 0x5400b80050056 0x34420f80c4806b 0x10608980b717be) (w 0xa409d84ab067a 0x1400c813d071a 0xd601a8015002e 0x26042fd803f0071)) (q (w 0x1ae419f8347013a 0x10420f80d10d66 0x2dc5ef819502fa 0xb401a84af0226) (w 0xa409d81310056 0x4f4002804f071a 0xb600a8019002e 0xd1460d800710cd)))) (q (q (q (w 0x5400c8029009e 0xa409d8041005a 0x5c09e8005071a 0x22003c0150032) (w 0x1e00380150052 0xec09e868500a1 0x1c03b4009800e 0x1b43974017802a)) (q (w 0xe4c27c84fd1042 0x66c528838500c2 0x39c08c81af068e 0x1ad408280b3013a) (w 0x1a145b78477006e 0xe343c680190012 0x4c409e813b0e8e 0x1fe40028823009e))) (q (q (w 0x1dac015881b0f5a 0xec0038015002e 0x1b433380108013 0x31409984768023) (w 0x640688345052e 0x208c1de876b0ff2 0xec342804f000a 0x2eda002c007002a)) (q (w 0x140d7801112be 0x24005894b0056 0x54003844d002e 0x1e0018778800b) (w 0x1b41a98045013d 0x2162004c00d022a 0x14042400b9236 0x5e00280268023))))))) (q (q (q (q (q (q (w 0x522013c00501d9 0xae15b8a8b032e 0x332016c01f0f9d 0x1405e4035800a) (w 0xe6002828a806f 0x292201dc0050175 0x1405f403f800a 0x11600280ce8083)) (q (w 0x362024c0051421 0x1406d404b800a 0x13e00280e0809b 0x19ca028c00501c5) (w 0x7c4ad4053803e 0x1560028062803f 0x3ca00ec0050039 0x1404c4057800a))) (q (q (w 0x17e002814480b7 0xaca030c005028d 0x140af4063800a 0x1a600280de80cf) (w 0x25a037c0050135 0x140544071800a 0x1d600280f080e7 0x61203bc0050101)) (q (w 0x110401d4005800a 0x11402e803680f3 0x1f600a8c0280bb 0x13a004c0030011) (w 0x1544277404f91ae 0x34403880370022 0xdf456540378552 0xbdc01882de80e3)))) (q (q (q (w 0x6842dc40318206 0xc7417182bb014e 0xefc39d8243063e 0x245c39080ab076a) (w 0x1243be8011006a 0x1e0c3b984470262 0x206036811080ff 0x1e6a015c02b0a45)) (q (w 0x1b14024408382e6 0x197c2f58695112a 0x9444c40859092 0x222c001813f00ba) (w 0x202414f803902ba 0x21400a80170ca2 0x34432f884900de 0x440cf84cf07aa))) (q (q (w 0x1dec00a88090446 0x16a00bc0831716 0x21c0bc8441018e 0x4c449a402591ba) (w 0x28457180a48073 0xd402b86ef08e6 0x1b545fa85d509f2 0x1d840298b03060a)) (q (w 0xf7c02d8449088a 0x10643ba88f90ee6 0x21c0bc87710836 0x9401c856b11ba) (w 0x4a430f402593fe 0x27fc46e8087004a 0x1dc41288004804b 0xa434240058ee6))))) (q (q (q (q (w 0x23740158769000a 0x21c01286fb082e 0x164ff88dd0ad6 0xd1424e80210a79) (w 0xc3b7800b149a 0x10643b1877501f6 0x863b880670836 0x1a1404680c30ba1)) (q (w 0x1abc50784390042 0x4402580ef033e 0x12bc51d89ff00ce 0x105c46e80050b5a) (w 0x863b8877307be 0x9651d845d0df5 0x1401284410041 0x8620b88dd13fe))) (q (q (w 0x110402d812303b1 0x105c4ff8005004a 0x5340b6402b91ba 0x4c409189ef063a) (w 0xac012817f1476 0x27fc00284170042 0x6c29e400591ba 0x1dd4001876f0016)) (q (w 0x1dc420d84190ec6 0x440cf80150ed2 0x1dc41ef8005007e 0x1641f6401b8ee6) (w 0x54c021809f0ec2 0x6c0068773000a 0x276c39d402191ba 0x1a14021809f077e)))) (q (q (q (w 0x1dcc002876f0042 0x8646e801b001a 0x2c040f180650015 0x130c29a831d003a) (w 0x43b8813f05fe 0x3c04f80050b6e 0x1dbc098801b001a 0x1a12005c02111ba)) (q (w 0x1b341f3815313b6 0x1dcc008868f0016 0x2374006809f000a 0x1604980210036) (w 0x34400a8a5506fd 0x67c00280031416 0x1ff2005c4010022 0x2c00a884f006e))) (q (q (w 0x177a005c401000a 0x86002801b95e6 0x1ff44008055100d 0x940688020804b) (w 0x1400a80190006 0x12fa010c011033e 0x229c55b87a109d6 0x21bc017803b004e)) (q (w 0x17ac270402b800a 0x200401784491022 0x152201bc29f0552 0x9ac020807500fa) (w 0x4ac1ec8ba28073 0xe42bf85b7005e 0xd741fb80530e1a 0xdc02f8045095e)))))) (q (q (q (q (q (w 0xed448b8713022e 0x9c00880350716 0x6400580050076 0x1aea015c02b002a) (w 0x2f0c4f7806b0342 0x8cc11480eb008e 0x4401e805c806f 0x65c00940398552)) (q (w 0xf5425680cb0102 0x1ec267806d067a 0x44037819f1122 0x1e84018813f109e) (w 0x4c400580050eba 0x5400c80ad01a2 0xe401581350272 0x2b4068800b000a))) (q (q (w 0x4e01580150032 0x294400f8adb00e1 0x35c55f833f07ae 0xde4037807b099e) (w 0x67c48b89fb104e 0x134018884f0d1e 0x220c3ea87a10022 0x4c4005800510de)) (q (w 0x5400c80ad01a2 0xac0098017026a 0x34400580050072 0x5400c802b015a) (w 0x1402a80068017 0x1e3b9876f0ee2 0x743bc804f05cd 0x3ac01b847100da)))) (q (q (q (w 0x18c00380138efa 0x543b48771000a 0x5e005876f0016 0x7e22484bf0ec1) (w 0x1c00f80490025 0x1da43b880050ee6 0x5c098800b002a 0xba009c00b0ede)) (q (w 0x54002877300fe 0x1dbc00580130f06 0x13ac00f40138016 0x9c01d87830892) (w 0x2c0028773005e 0x2afc016824e802f 0x1dc1db83bb01fa 0x1a3c0cf83d707c2))) (q (q (w 0x4402880690ed6 0x1fc1bc801f0052 0x5c098876f0ee6 0x4c3bd80150ed2) (w 0x1dd43b187710f02 0x622005c0050016 0x4e005800500f2 0x204442880d100dd)) (q (w 0xe3200bc0191126 0x48c013809f0c06 0x2c001800d000a 0x27c09f85bc803f) (w 0xec5ef83f900e6 0x2c001800d000a 0x24ec00d4003803e 0x6e012804b01a2))))) (q (q (q (q (w 0x7e0068189013d 0x18c43587410f79 0x2f7c1fc802f0276 0xec220801f002e) (w 0x64001801b001a 0xe0058005002a 0x27a00bc2250065 0x6e00684c90e72)) (q (w 0x1b400480f502c5 0xc040b6831c8013 0x3c00480018002 0x24ec209833d013e) (w 0x2b406880050096 0x6c00a800d0032 0x2c00181310042 0x245c1da80aa8013))) (q (q (w 0x2f7c0f380110a8e 0x48c11c8741063a 0xc098809f000a 0x3e0058021001a) (w 0xff2008c015002d 0x4e420e4017810e 0x8440118237071a 0x18200dc01d002a)) (q (w 0x6c18e82ff17be 0x4c40028011002e 0x2400a80190006 0x84005800d013e) (w 0x4c40078001001e 0x2c006809f0006 0xe00380018042 0xbc3c180130df5)))) (q (q (w 0xc0058005001a 0x1e0a003c0010ee6 0xc2208447003e 0x2600580010ee6) (w 0x2ac1da8a6b0df5 0x12401a877d0d66 0x1c098876f0012 0x40058005001a)) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h48 h55 h59 h61 h76 h79 h90 h95 h96 h97 h111 h125 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2048910 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4040 u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1158,(R u98 Z2151 98),Z3341⟩,⟨⟨(R u79 Z334 79),Z4148,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1347,(R Z2539 u97 97),Z3670⟩,⟨(R u79 Z646 79),(R u96 Z1541 96),Z2761,Z3837⟩,⟨Z966,Z1888,Z2991,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4060,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1203 u32 32),Z2233,Z3489⟩,⟨⟨Z404,Z4164,Z404,Z404⟩,Z1397,Z2624,Z3721⟩,⟨(R u111 (R u79 Z754 79) 111),(R (R u96 Z1658 96) u128 128),Z2795,Z3873⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),(R Z3094 u59 59),Z3959⟩⟩,⟨⟨⟨Z194,(R (R Z4104 u103 103) u109 109),Z194,Z194⟩,Z1227,Z2329,Z3553⟩,⟨Z460,Z1450,Z2666,Z3765⟩,⟨(R u18 (R u1 Z833 1) 18),Z1752,(R (R Z2906 u119 119) u128 128),Z3899⟩,⟨Z1065,Z2021,(R Z3199 u61 61),Z4003⟩⟩,⟨⟨⟨Z262,(R Z4122 u107 107),Z262,Z262⟩,(R Z1283 u90 90),(R u48 Z2450 48),Z3602⟩,⟨Z572,(R (R Z1499 u95 95) u125 125),Z2706,Z3808⟩,⟨Z926,Z1824,(R (R Z2960 u123 123) u125 125),(R Z3918 u76 76)⟩,⟨(R u82 Z1113 82),Z2077,(R u63 (R u48 Z3267 48) 63),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4045,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3390⟩,⟨⟨Z356,Z4152,Z356,Z356⟩,(R Z1365 u59 59),(R u34 (R u18 Z2560 18) 34),Z3682⟩,⟨(R u79 Z656 79),(R u63 Z1566 63),Z2773,Z3842⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),Z3003,Z3943⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4064,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1212,(R u48 Z2241 48),Z3496⟩,⟨(R u1 Z420 1),Z1404,(R Z2644 u123 123),Z3735⟩,⟨(R u111 (R u79 Z763 79) 111),(R u34 (R u1 Z1669 1) 34),Z2805,Z3877⟩,⟨Z1032,Z1962,Z3113,Z3983⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4109 u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1236,(R u48 Z2333 48),Z3574⟩,⟨Z515,Z1464,Z2678,Z3786⟩,⟨(R u82 (R u65 Z859 65) 82),Z1765,(R (R Z2910 u119 119) u128 128),Z3904⟩,⟨Z1074,(R u48 Z2029 48),Z3221,Z4007⟩⟩,⟨⟨⟨Z303,(R Z4128 u109 109),Z303,Z303⟩,(R u18 Z1293 18),(R u48 (R Z2458 u47 47) 48),Z3613⟩,⟨Z588,Z1508,(R (R Z2726 u55 55) u61 61),Z3816⟩,⟨Z938,(R u98 Z1836 98),(R (R Z2964 u123 123) u125 125),(R Z3923 u76 76)⟩,⟨Z1126,Z2088,Z3317,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4049,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1182,(R (R Z2193 u47 47) u59 59),Z3427⟩,⟨⟨Z377,Z4156,Z377,Z377⟩,Z1370,(R u98 (R u82 Z2586 82) 98),Z3697⟩,⟨Z677,(R u96 Z1643 96),Z2781,Z3854⟩,⟨(R u82 Z997 82),(R u34 Z1924 34),(R Z3017 u90 90),(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4088,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1216 96),(R (R (R Z2271 u76 76) u107 107) u112 112),Z3536⟩,⟨(R u1 Z426 1),(R Z1420 u32 32),Z2652,Z3756⟩,⟨Z777,(R u98 Z1736 98),Z2878,Z3882⟩,⟨Z1044,(R (R Z1983 u47 47) u55 55),(R (R Z3120 u123 123) u128 128),Z3991⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4113 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1248,(R u48 Z2343 48),Z3579⟩,⟨Z522,(R Z1473 u61 61),Z2682,Z3792⟩,⟨(R u18 Z885 18),(R (R (R Z1794 u97 97) u103 103) u107 107),Z2922,Z3910⟩,⟨(R u18 Z1083 18),(R (R Z2058 u103 103) u112 112),(R (R Z3225 u125 125) u128 128),Z4011⟩⟩,⟨⟨⟨Z310,(R Z4132 u109 109),Z310,Z310⟩,(R u18 Z1303 18),Z2488,Z3635⟩,⟨Z624,Z1520,(R (R Z2748 u119 119) u125 125),Z3827⟩,⟨Z951,Z1854,Z2969,(R (R Z3929 u76 76) u107 107)⟩,⟨Z1141,(R u34 Z2125 34),Z3323,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4055 u109 109),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1189,(R u48 Z2224 48),Z3445⟩,⟨⟨Z398,Z4160,Z398,Z398⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3710⟩,⟨Z697,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2788,Z3861⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),Z3089,Z3955⟩⟩,⟨⟨⟨Z158,Z4097,Z158,Z158⟩,(R u96 Z1223 96),(R (R Z2297 u47 47) u61 61),Z3542⟩,⟨(R u65 Z447 65),(R u96 Z1438 96),Z2656,Z3761⟩,⟨(R u48 Z795 48),(R u98 Z1742 98),(R Z2884 u55 55),Z3886⟩,⟨Z1058,Z2014,Z3194,(R Z3996 u107 107)⟩⟩,⟨⟨⟨Z244,(R Z4118 u107 107),Z244,Z244⟩,Z1274,Z2375,Z3593⟩,⟨(R u79 Z550 79),Z1490,Z2696,Z3801⟩,⟨(R u82 Z912 82),(R u34 Z1803 34),(R (R Z2938 u59 59) u61 61),Z3914⟩,⟨(R u18 Z1095 18),Z2070,(R u63 Z3236 63),Z4015⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4144,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1342,Z2513,Z3642⟩,⟨Z628,(R u96 Z1530 96),Z2753,Z3831⟩,⟨Z961,Z1866,Z2978,(R Z3934 u76 76)⟩,⟨(R Z1153 u55 55),(R u34 Z2137 34),Z3333,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4042,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1161,(R u98 Z2152 98),Z3343⟩,⟨⟨(R u79 Z340 79),Z4149,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1358,Z2541,Z3672⟩,⟨(R u79 Z647 79),(R u96 Z1542 96),Z2762,Z3839⟩,⟨Z967,(R (R (R Z1900 u97 97) u103 103) u109 109),Z2992,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4061,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1208 u32 32),(R u48 Z2235 48),Z3491⟩,⟨⟨Z405,Z4165,Z405,Z405⟩,Z1398,(R (R Z2641 u119 119) u123 123),Z3722⟩,⟨(R u79 Z755 79),(R u34 (R u1 Z1663 1) 34),Z2799,Z3874⟩,⟨(R u82 Z1012 82),(R u98 Z1949 98),(R Z3096 u59 59),Z3960⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4106 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1228 96),(R u48 Z2330 48),Z3561⟩,⟨Z471,Z1452,Z2670,Z3773⟩,⟨(R u18 (R u1 Z836 1) 18),Z1754,(R (R Z2907 u119 119) u128 128),Z3900⟩,⟨Z1069,(R u48 Z2025 48),(R Z3200 u61 61),Z4004⟩⟩,⟨⟨⟨Z275,(R Z4123 u107 107),Z275,Z275⟩,(R Z1285 u90 90),(R u48 Z2453 48),Z3606⟩,⟨Z574,Z1500,(R (R Z2721 u55 55) u61 61),Z3809⟩,⟨Z934,(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),(R Z3920 u76 76)⟩,⟨(R u82 Z1115 82),Z2080,(R u63 Z3269 63),(R Z4022 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4046,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1179 u95 95) u119 119),Z2172,Z3397⟩,⟨⟨Z359,Z4153,Z359,Z359⟩,(R Z1366 u59 59),(R u34 (R u18 Z2561 18) 34),Z3683⟩,⟨(R u79 Z658 79),(R u63 Z1568 63),Z2776,Z3847⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),(R Z3013 u90 90),Z3944⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4079 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1213 96),(R u48 Z2242 48),Z3500⟩,⟨(R u1 Z421 1),Z1410,(R (R Z2645 u119 119) u123 123),Z3737⟩,⟨(R u111 (R u79 Z765 79) 111),(R u34 Z1724 34),Z2859,Z3878⟩,⟨Z1037,Z1965,Z3117,Z3984⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4110 u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1239,Z2339,Z3575⟩,⟨Z516,(R Z1469 u61 61),Z2679,Z3787⟩,⟨(R u82 (R u65 Z862 65) 82),Z1766,(R Z2911 u128 128),(R Z3906 u103 103)⟩,⟨Z1076,(R u48 Z2031 48),Z3222,Z4008⟩⟩,⟨⟨⟨Z304,(R Z4129 u109 109),Z304,Z304⟩,(R u18 Z1297 18),(R u48 (R Z2459 u47 47) 48),Z3620⟩,⟨Z590,Z1509,Z2732,Z3817⟩,⟨Z948,(R u98 Z1837 98),Z2965,(R Z3924 u76 76)⟩,⟨Z1129,Z2089,Z3318,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4051,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1185,(R (R Z2195 u47 47) u59 59),Z3428⟩,⟨⟨Z378,Z4157,Z378,Z378⟩,Z1375,(R u98 (R u82 Z2587 82) 98),Z3704⟩,⟨Z692,(R u96 Z1644 96),Z2782,Z3858⟩,⟨(R u82 Z998 82),Z1929,Z3071,(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4091,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1217 96),Z2281,Z3538⟩,⟨(R u65 Z440 65),(R u96 Z1425 96),Z2653,Z3758⟩,⟨Z788,(R u98 Z1737 98),(R Z2880 u55 55),Z3883⟩,⟨Z1051,(R (R Z1984 u47 47) u55 55),(R (R Z3122 u123 123) u128 128),(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4114 u107 107) u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1256,(R u48 Z2344 48),Z3582⟩,⟨Z528,Z1478,Z2690,Z3794⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R (R Z2933 u59 59) u61 61),Z3911⟩,⟨(R u18 Z1087 18),(R (R Z2059 u103 103) u112 112),(R (R Z3226 u125 125) u128 128),Z4012⟩⟩,⟨⟨⟨Z316,Z4141,Z316,Z316⟩,(R u18 Z1306 18),Z2499,Z3637⟩,⟨Z625,(R Z1526 u32 32),(R (R Z2750 u119 119) u125 125),Z3828⟩,⟨Z952,Z1855,Z2971,(R (R Z3930 u76 76) u109 109)⟩,⟨Z1146,(R u34 Z2126 34),Z3325,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4057,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1192,(R u48 Z2228 48),Z3456⟩,⟨⟨Z400,Z4161,Z400,Z400⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3716⟩,⟨Z720,(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2789,Z3863⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),Z3091,Z3956⟩⟩,⟨⟨⟨Z159,Z4099,Z159,Z159⟩,Z1224,(R (R Z2299 u47 47) u61 61),Z3543⟩,⟨(R u65 Z449 65),(R (R Z1444 u76 76) u90 90),Z2657,Z3762⟩,⟨(R u96 (R u79 Z806 79) 96),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2897,(R Z3895 u76 76)⟩,⟨Z1059,(R u48 Z2016 48),Z3195,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z247,(R Z4119 u107 107),Z247,Z247⟩,Z1277,(R (R Z2377 u109 109) u112 112),Z3594⟩,⟨(R u79 Z555 79),(R (R Z1495 u95 95) u125 125),Z2697,Z3803⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u34 Z1810 34),Z2946,Z3915⟩,⟨(R u82 Z1103 82),Z2071,(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),Z4016⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4145,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1343,Z2525,Z3651⟩,⟨Z637,Z1535,Z2755,Z3832⟩,⟨Z962,Z1867,Z2984,(R Z3935 u76 76)⟩,⟨(R Z1154 u55 55),Z2140,Z3335,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4043,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1167,(R u98 Z2154 98),Z3359⟩,⟨⟨(R u79 Z343 79),Z4150,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1363 u59 59),(R u34 (R u18 Z2551 18) 34),Z3675⟩,⟨Z650,Z1546,Z2767,Z3840⟩,⟨Z970,Z1905,Z2994,Z3941⟩⟩,⟨⟨⟨Z113,Z4062,Z113,Z113⟩,(R u96 Z1210 96),(R u48 Z2236 48),Z3493⟩,⟨⟨Z406,Z4166,Z406,Z406⟩,Z1402,(R (R Z2642 u119 119) u123 123),Z3724⟩,⟨(R u111 (R u79 Z757 79) 111),(R u34 (R u1 Z1666 1) 34),Z2802,Z3875⟩,⟨Z1023,(R u98 Z1950 98),Z3111,Z3981⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4107 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1231,(R u48 Z2331 48),Z3569⟩,⟨Z472,Z1453,Z2671,Z3774⟩,⟨(R u18 (R u1 Z838 1) 18),Z1763,(R Z2908 u119 119),Z3901⟩,⟨Z1070,(R u48 Z2026 48),(R Z3201 u61 61),Z4005⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4126 u109 109),(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1286 u90 90),(R u48 (R Z2456 u47 47) 48),Z3608⟩,⟨Z584,Z1506,(R (R Z2722 u55 55) u61 61),Z3810⟩,⟨Z935,(R u98 Z1827 98),(R Z2962 u123 123),(R Z3921 u76 76)⟩,⟨(R u82 Z1119 82),Z2083,(R u63 (R u48 Z3270 48) 63),(R Z4023 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4047,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1180 u95 95) u119 119),Z2185,Z3399⟩,⟨⟨Z361,Z4154,Z361,Z361⟩,(R Z1367 u59 59),(R u98 (R u82 Z2577 82) 98),Z3684⟩,⟨Z671,(R u63 Z1571 63),Z2778,Z3848⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),(R Z3015 u90 90),Z3945⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4081 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1214,Z2243,Z3517⟩,⟨(R u1 Z423 1),Z1414,(R (R Z2646 u119 119) u123 123),Z3738⟩,⟨(R u111 (R u79 Z768 79) 111),(R u34 (R Z1729 u2 2) 34),Z2870,Z3880⟩,⟨Z1038,(R (R Z1979 u47 47) u55 55),(R (R Z3118 u123 123) u128 128),Z3985⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4111 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1242,(R u48 Z2341 48),Z3577⟩,⟨Z520,(R Z1470 u61 61),Z2680,Z3789⟩,⟨(R u82 (R u65 Z864 65) 82),Z1768,Z2912,(R Z3907 u107 107)⟩,⟨(R u18 Z1077 18),Z2053,Z3223,Z4009⟩⟩,⟨⟨⟨Z306,(R Z4130 u109 109),Z306,Z306⟩,(R u18 Z1299 18),(R u48 (R Z2460 u47 47) 48),Z3632⟩,⟨Z591,Z1510,Z2733,Z3823⟩,⟨Z949,(R u98 Z1839 98),Z2966,(R Z3926 u76 76)⟩,⟨Z1130,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3319,Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4053 u103 103),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1186,(R (R Z2196 u47 47) u59 59),Z3437⟩,⟨⟨Z379,Z4158,Z379,Z379⟩,Z1381,Z2594,Z3706⟩,⟨Z693,(R u96 Z1646 96),Z2783,Z3859⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),Z3084,(R Z3951 u109 109)⟩⟩,⟨⟨⟨Z139,Z4093,Z139,Z139⟩,Z1218,Z2283,Z3539⟩,⟨(R u65 Z443 65),(R u96 Z1427 96),Z2654,Z3759⟩,⟨(R u48 Z790 48),(R u98 Z1739 98),(R Z2881 u55 55),Z3884⟩,⟨Z1052,Z2011,(R Z3123 u128 128),(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4116 u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1259,(R u48 Z2345 48),Z3585⟩,⟨Z532,Z1479,Z2691,Z3799⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),(R (R Z2934 u59 59) u61 61),Z3912⟩,⟨(R u18 Z1089 18),Z2064,(R (R Z3227 u125 125) u128 128),Z4013⟩⟩,⟨⟨⟨Z319,Z4142,Z319,Z319⟩,Z1311,Z2511,Z3639⟩,⟨Z626,(R u96 Z1528 96),(R Z2751 u125 125),Z3829⟩,⟨Z953,Z1856,Z2972,(R Z3932 u76 76)⟩,⟨(R Z1151 u55 55),(R u34 Z2128 34),Z3327,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4058,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1198,(R u48 Z2229 48),Z3458⟩,⟨⟨Z401,Z4162,Z401,Z401⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3718⟩,⟨Z722,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2793,Z3866⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),(R Z3092 u59 59),Z3957⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4101,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u96 Z1225 96),(R (R Z2300 u47 47) u61 61),Z3546⟩,⟨(R u65 Z450 65),Z1447,Z2664,Z3763⟩,⟨(R u96 (R u79 Z811 79) 96),Z1746,Z2898,Z3896⟩,⟨Z1063,(R u48 Z2019 48),Z3197,(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z249,(R Z4120 u107 107),Z249,Z249⟩,Z1280,(R u48 Z2446 48),Z3595⟩,⟨(R (R Z562 u76 76) u107 107),(R (R Z1496 u95 95) u125 125),Z2699,Z3805⟩,⟨Z917,(R u34 Z1811 34),Z2947,Z3916⟩,⟨(R u82 Z1107 82),Z2074,(R u63 Z3265 63),Z4017⟩⟩,⟨⟨⟨Z329,Z4146,Z329,Z329⟩,Z1344,(R Z2537 u97 97),Z3654⟩,⟨Z638,Z1536,Z2756,Z3833⟩,⟨Z963,Z1868,Z2989,(R Z3936 u76 76)⟩,⟨(R Z1155 u55 55),(R u98 Z2145 98),Z3337,(R Z4038 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4044,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1176 u95 95),(R u98 Z2157 98),Z3384⟩,⟨⟨(R Z349 u103 103),Z4151,(R Z349 u103 103),(R Z349 u103 103)⟩,(R Z1364 u59 59),(R u34 (R u18 Z2557 18) 34),Z3680⟩,⟨Z652,(R Z1551 u90 90),Z2768,Z3841⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),Z2997,Z3942⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1211,(R u48 Z2240 48),Z3495⟩,⟨⟨(R u1 Z417 1),Z4167,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1403,(R Z2643 u119 119),Z3733⟩,⟨(R u111 (R u79 Z759 79) 111),(R u34 (R u1 Z1668 1) 34),Z2804,Z3876⟩,⟨Z1025,Z1959,Z3112,Z3982⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4108 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,(R u48 Z2332 48),Z3572⟩,⟨Z512,Z1455,Z2673,Z3784⟩,⟨(R u18 (R u1 Z840 1) 18),Z1764,(R (R Z2909 u119 119) u128 128),Z3902⟩,⟨Z1072,(R u48 Z2028 48),Z3220,Z4006⟩⟩,⟨⟨⟨Z300,(R Z4127 u109 109),Z300,Z300⟩,(R u18 Z1290 18),(R u48 (R Z2457 u47 47) 48),Z3610⟩,⟨Z587,Z1507,(R (R Z2724 u55 55) u61 61),Z3813⟩,⟨Z937,(R u98 Z1828 98),(R Z2963 u125 125),(R Z3922 u76 76)⟩,⟨(R u82 Z1120 82),Z2086,(R u63 (R u48 Z3272 48) 63),(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4048,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3422⟩,⟨⟨Z365,Z4155,Z365,Z365⟩,Z1369,(R u98 (R u82 Z2583 82) 98),Z3686⟩,⟨Z674,(R (R Z1574 u15 15) u32 32),Z2779,Z3849⟩,⟨(R u18 Z986 18),(R u34 Z1922 34),(R Z3016 u90 90),Z3947⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4083 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1215,(R (R Z2270 u107 107) u112 112),Z3524⟩,⟨(R u1 Z424 1),(R Z1415 u32 32),Z2647,Z3739⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z1735 98),Z2872,Z3881⟩,⟨Z1043,(R (R Z1982 u47 47) u55 55),(R (R Z3119 u123 123) u128 128),Z3986⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4112 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1247,(R u48 Z2342 48),Z3578⟩,⟨Z521,(R Z1471 u61 61),Z2681,Z3791⟩,⟨(R u82 (R u65 Z866 65) 82),Z1770,Z2920,(R Z3908 u109 109)⟩,⟨(R u18 Z1081 18),Z2056,(R (R Z3224 u125 125) u128 128),Z4010⟩⟩,⟨⟨⟨Z307,(R Z4131 u109 109),Z307,Z307⟩,(R u18 Z1302 18),(R u48 Z2461 48),Z3633⟩,⟨Z618,Z1519,(R (R Z2747 u119 119) u125 125),Z3826⟩,⟨Z950,Z1852,Z2968,(R (R Z3928 u76 76) u103 103)⟩,⟨Z1132,Z2117,Z3321,Z4029⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4054 u107 107),Z88,Z88⟩,Z1188,Z2223,Z3439⟩,⟨⟨Z388,Z4159,Z388,Z388⟩,(R (R Z1389 u95 95) u123 123),Z2598,Z3708⟩,⟨Z694,(R u96 Z1649 96),Z2787,Z3860⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),Z3086,Z3954⟩⟩,⟨⟨⟨Z146,Z4095,Z146,Z146⟩,(R u96 Z1222 96),Z2294,Z3540⟩,⟨(R u65 Z446 65),Z1429,Z2655,Z3760⟩,⟨(R u48 Z792 48),(R u98 Z1740 98),(R Z2883 u55 55),Z3885⟩,⟨Z1053,(R u48 Z2013 48),Z3177,(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4117 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1273,Z2374,Z3591⟩,⟨(R Z534 u15 15),Z1481,Z2693,Z3800⟩,⟨(R u82 Z909 82),(R u34 Z1802 34),(R (R Z2935 u59 59) u61 61),Z3913⟩,⟨(R u18 Z1094 18),Z2065,(R Z3229 u128 128),Z4014⟩⟩,⟨⟨⟨(R Z321 u15 15),Z4143,(R Z321 u15 15),(R Z321 u15 15)⟩,Z1341,Z2512,Z3641⟩,⟨Z627,(R u96 Z1529 96),(R (R Z2752 u119 119) u125 125),Z3830⟩,⟨Z960,Z1862,Z2977,(R Z3933 u76 76)⟩,⟨(R Z1152 u55 55),(R u34 Z2134 34),Z3328,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4059,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1201,(R u48 Z2230 48),Z3488⟩,⟨⟨Z403,Z4163,Z403,Z403⟩,Z1394,(R (R Z2620 u55 55) u59 59),Z3719⟩,⟨(R u79 Z752 79),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2794,Z3868⟩,⟨(R u82 Z1010 82),(R u98 Z1944 98),(R Z3093 u59 59),Z3958⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z4103 u103 103) u107 107),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u96 Z1226 96),(R (R Z2302 u47 47) u61 61),Z3547⟩,⟨(R u65 Z452 65),Z1448,Z2665,Z3764⟩,⟨(R u96 Z817 96),Z1751,Z2901,Z3898⟩,⟨Z1064,(R u48 Z2020 48),(R Z3198 u61 61),Z4002⟩⟩,⟨⟨⟨Z261,(R Z4121 u107 107),Z261,Z261⟩,(R Z1282 u90 90),(R u48 Z2448 48),Z3596⟩,⟨Z571,(R (R Z1497 u95 95) u125 125),Z2700,Z3806⟩,⟨Z922,(R u34 Z1815 34),(R (R Z2959 u123 123) u125 125),Z3917⟩,⟨(R u82 Z1109 82),Z2076,(R u63 Z3266 63),Z4018⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4147,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1346,(R Z2538 u97 97),Z3656⟩,⟨(R Z639 u15 15),(R u96 Z1540 96),Z2757,Z3835⟩,⟨Z964,Z1875,Z2990,(R Z3937 u76 76)⟩,⟨Z1156,(R u98 Z2148 98),Z3339,(R Z4039 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
